"""Python interface to the native NewfoundJSON interpreter and checked plans."""
from __future__ import annotations

import subprocess
import threading
import weakref
from dataclasses import dataclass
from typing import Any

from . import _checker as _c
from . import _depth

__all__ = [
    "evaluate", "format_nfj", "from_tabs", "paste_tabs", "reindent_tabs", "infer_depth",
    "analyze", "compile", "check_size", "Plan", "Bounds", "Receipt",
    "NewfoundJSONError", "Uncertified", "BudgetExceeded", "EvaluationError", "InputError",
]


class NewfoundJSONError(ValueError):
    """The program, schema or input could not be processed."""


class Uncertified(NewfoundJSONError):
    """Static checking did not establish a bound."""


class EvaluationError(NewfoundJSONError):
    """The native evaluator reported a language error or returned non-JSON."""


class InputError(NewfoundJSONError):
    """The submitted value violates the input contract."""


@dataclass(frozen=True)
class Bounds:
    output_bytes: int
    work: int
    output_formula: str
    work_formula: str
    bytes_admitted: bool
    work_admitted: bool

    @property
    def admitted(self) -> bool:
        return self.bytes_admitted and self.work_admitted


class BudgetExceeded(Uncertified):
    """A bound was obtained but exceeds at least one requested quota."""

    def __init__(self, bounds: Bounds):
        self.bounds = bounds
        super().__init__(f"budget exceeded by static estimate "
                         f"({bounds.output_bytes} bytes, {bounds.work} work units)")


def _value(raw: bytes | str) -> Any:
    try:
        return _c.decode(raw)
    except ValueError as exc:
        raise EvaluationError("expected a JSON result from the native evaluator") from exc


@dataclass(frozen=True)
class Receipt:
    """The compact native payload and the actual evaluator charge."""
    raw: bytes
    work: int

    @property
    def output_bytes(self) -> int:
        return len(self.raw)

    @property
    def value(self) -> Any:
        return _value(self.raw)


def _depth_reply(program: str, max_depth: int, *, infer: bool) -> dict:
    reply = _depth.request(program, max_depth, infer=infer)
    if reply.get("rejected") is True:
        raise Uncertified(f"no duplication-depth certificate up to depth {max_depth}")
    return reply


def infer_depth(program: str, *, max_depth: int = 6) -> int:
    """Find the minimum certified depth without running a self-contained program.

    Raise Uncertified if the Lean checker cannot certify it within max_depth.
    Certification does not guarantee successful evaluation or a JSON result.
    """
    depth = _depth_reply(program, max_depth, infer=True).get("minimum")
    if type(depth) is not int or not 0 <= depth <= max_depth:
        raise RuntimeError("invalid nfj-depth minimum")
    return depth


def format_nfj(source: str) -> str:
    """Format ordinary braced `.nfj` source according to the `4 * depth` stratum rule."""
    proc = subprocess.run([_c.NATIVE, "--fmt"], input=source.encode(), capture_output=True)
    if proc.returncode:
        raise NewfoundJSONError(proc.stderr.decode().strip() or f"nfj exited with {proc.returncode}")
    return proc.stdout.decode()


def from_tabs(source: str) -> str:
    """Translate tab layout to ordinary source, without evaluation or name resolution.

    Use the result with evaluate, infer_depth or compile. An external INPUT
    can be supplied later by the schema checker.
    """
    proc = subprocess.run([_c.NATIVE, "--to-nfj"], input=source.encode(), capture_output=True)
    if proc.returncode:
        raise NewfoundJSONError(proc.stderr.decode().strip() or f"nfj exited with {proc.returncode}")
    return proc.stdout.decode().removesuffix("\n")


def _tab_shift_flag(flag: str, source: str, col: int) -> str:
    if type(col) is not int or col < 0:
        raise ValueError("col must be a nonnegative integer")
    proc = subprocess.run([_c.NATIVE, flag, str(col)], input=source.encode(), capture_output=True)
    if proc.returncode:
        raise NewfoundJSONError(proc.stderr.decode().strip() or f"nfj exited with {proc.returncode}")
    return proc.stdout.decode()


def paste_tabs(source: str, col: int = 0) -> str:
    """Convert or shift a `.nfj` or `.nfjt` snippet to target tab column `col`."""
    return _tab_shift_flag("--paste-tabs", source, col)


def reindent_tabs(source: str, col: int = 0) -> str:
    """Shift leading tabs of a `.nfjt` snippet so its base column becomes `col`."""
    return _tab_shift_flag("--reindent-tabs", source, col)


def evaluate(program: str, *, max_depth: int | None = None) -> Any:
    """Run a self-contained program. By default, trust the source.

    Supply max_depth to require Lean certification and run the checked parse
    in the same process. Refused programs raise Uncertified without evaluation.
    """
    if max_depth is not None:
        reply = _depth_reply(program, max_depth, infer=False)
        if isinstance(reply.get("error"), str):
            raise EvaluationError(reply["error"])
        if not isinstance(reply.get("value"), str):
            raise RuntimeError("invalid nfj-depth evaluation result")
        return _value(reply["value"])
    p = subprocess.run([_c.NATIVE], input=program.encode(), capture_output=True)
    if p.returncode:
        raise EvaluationError(p.stderr.decode().strip() or f"nfj exited with {p.returncode}")
    return _value(p.stdout)


def check_size(program: str, schema: dict, *, fuel: int = 256) -> int:
    """Return just the byte bound, including for some unmeterable programs."""
    try:
        report, _ = _c.check(program, schema, fuel=fuel)
        return report["bound"]
    except ValueError as exc:
        raise Uncertified(str(exc)) from exc


def _close(worker):
    try:
        worker.stdin.close()
    except BrokenPipeError:
        pass
    try:
        worker.wait(timeout=2)
    except subprocess.TimeoutExpired:
        worker.kill()
        worker.wait()
    worker.stdout.close()
    worker.stderr.close()


def _read(worker) -> bytes:
    line = worker.stdout.readline()
    if not line.endswith(b"\n"):
        msg = worker.stderr.read().decode(errors="replace").strip()
        raise RuntimeError(msg or "native checker closed the session")
    return line[:-1]


def _bounds(report) -> Bounds:
    size, cost = report["formula"], _c.simplify_cost(report["workFormula"])
    b = Bounds(report["bound"], report["workBound"], _c.display(size), _c.display(cost),
               report["bytesAdmitted"], report["workAdmitted"])
    if (b.admitted != report["admitted"] or _c.evaluate(size) != b.output_bytes
            or _c.evaluate(cost) != b.work):
        raise RuntimeError("inconsistent response from the native checker")
    return b


class Plan:
    """One checked program per native worker. Use as a context manager."""

    def __init__(self, program: str, schema: dict, *, max_output_bytes: int | None = None,
                 max_work: int | None = None, fuel: int = 256):
        # Snapshot the contract so mutation by the caller cannot change validation.
        try:
            self._schema = _c.decode(_c.wire(schema))
            request = _c.header(program, _c.lower(self._schema), max_output_bytes,
                                fuel, True, max_work, session=True)
        except (ValueError, TypeError) as exc:
            raise Uncertified(str(exc)) from exc
        self._lock = threading.Lock()
        self._worker = p = subprocess.Popen([_c.CORE], stdin=subprocess.PIPE,
                                            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self._finish = weakref.finalize(self, _close, p)
        try:
            p.stdin.write(request)
            p.stdin.flush()
            try:
                report = _c.decode(_read(p))
            except RuntimeError as exc:
                if p.wait() == 2:
                    raise Uncertified(str(exc)) from exc
                raise
            self.bounds = _bounds(report)
            if not self.bounds.admitted:
                raise BudgetExceeded(self.bounds)
        except BaseException:
            self.close()
            raise

    def close(self) -> None:
        """Release the worker. Repeated close calls are harmless."""
        with self._lock:
            self._finish()

    def __enter__(self) -> Plan:
        return self

    def __exit__(self, *args):
        self.close()

    def measure(self, data: Any) -> Receipt:
        """Run one request. A rejected input or language error leaves the plan usable."""
        try:
            request = _c.wire(_c.conform(self._schema, data)).encode() + b"\n"
        except (ValueError, TypeError) as exc:
            raise InputError(str(exc)) from exc
        with self._lock:
            if not self._finish.alive:
                raise RuntimeError("plan is closed")
            try:
                self._worker.stdin.write(request)
                self._worker.stdin.flush()
                line = _read(self._worker)
            except BaseException:
                self._finish()
                raise
        if line.startswith(b"!"):
            message = _c.decode(line[1:])
            if message.startswith("input violates"):
                raise InputError(message)
            raise EvaluationError(message)
        units, raw = line.split(b"\t", 1)
        return Receipt(raw, int(units))

    def run(self, data: Any) -> Any:
        """Return a decoded JSON value."""
        return self.measure(data).value


def compile(program: str, schema: dict, *, max_output_bytes: int | None = None,
            max_work: int | None = None, fuel: int = 256) -> Plan:
    """Check both quotas before accepting data and return a reusable worker."""
    return Plan(program, schema, max_output_bytes=max_output_bytes, max_work=max_work, fuel=fuel)


def analyze(program: str, schema: dict, *, max_output_bytes: int | None = None,
            max_work: int | None = None, fuel: int = 256) -> Bounds:
    """Inspect both bounds even if a quota would refuse execution."""
    try:
        with compile(program, schema, max_output_bytes=max_output_bytes,
                     max_work=max_work, fuel=fuel) as plan:
            return plan.bounds
    except BudgetExceeded as exc:
        return exc.bounds
