"""Bundle the interpreter and both Lean checkers in a platform wheel."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import shutil
import subprocess

from setuptools import setup
from setuptools.command.bdist_wheel import bdist_wheel
from setuptools.command.build_py import build_py


class BuildNative(build_py):
    def run(self):
        super().run()
        out = Path(self.build_lib, "newfoundjson", "bin")
        out.mkdir(parents=True, exist_ok=True)
        builds = [
            ("research/duplication-depth/native-transfer", ".build/nfj-depth",
             ["verify.sh", "--build-only"]),
            ("native", "nfj", ["build.sh"]),
            ("research/output-size", "nfj-size-core", ["build.sh"]),
        ]

        def build(spec):
            folder, binary, args = spec
            subprocess.run(["bash", *args], cwd=folder, check=True)
            shutil.copy2(Path(folder, binary), out)

        # Each script works in its own directory, with its own LEAN_PATH.
        with ThreadPoolExecutor(max_workers=2) as pool:
            list(pool.map(build, builds))
        prefix = subprocess.check_output(["lean", "--print-prefix"], cwd="native", text=True)
        for name in ["LICENSE", "LICENSES"]:
            shutil.copyfile(Path(prefix.strip(), name), out / ("Lean-" + name))


class PlatformWheel(bdist_wheel):
    def finalize_options(self):
        super().finalize_options()
        self.root_is_pure = False

    def get_tag(self):
        # Subprocesses use the host OS and architecture, but no Python ABI.
        return "py3", "none", super().get_tag()[2]


setup(cmdclass={"build_py": BuildNative, "bdist_wheel": PlatformWheel})
