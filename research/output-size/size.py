#!/usr/bin/env python3
"""Run the packaged checker directly from a source checkout."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from newfoundjson._checker import (  # noqa: E402, F401
    CORE, check, conform, decode, display, evaluate, field, lower, main, natural,
    run_core, simplify_cost, suggestions, unique, variables, wire,
)

if __name__ == "__main__":
    raise SystemExit(main())
