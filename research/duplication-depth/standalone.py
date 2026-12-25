"""Write a single, dependency-free (beyond Lean itself) theorem file to stdout."""
from pathlib import Path

print("""/-
NewfoundJSON: soundness of the certificate-checking duplication-depth analyser.
Lean 4.19.0. Check with lean --trust=0 -DwarningAsError=true on this file.

Main theorem: Depth.certified_sound, for every candidate generator.
Depth.check_sound additionally proves preservation of the result port.
Depth.Four.accepted, Depth.Cells.accepted and Depth.Filtered.accepted are kernel-reduced concrete examples.
Depth.Witness exhibits executions for all three programs.

The theorem starts at a named AST. It bounds reductions and live size in
the specified cost semantics, not the running time of a host binary.
Generated with standalone.py from the modular sources.
-/
import Std
""")
for mod in ('Accounting Model Copy Fill Binding Mapping Filtering Merge Dispatch '
            'Steps Theorem Integers Wire Meter Queries PatternAudit Audit Named Size Certified Examples Witness').split():
    print(f'\n/-! ## {mod} -/\n')
    for line in Path(mod+'.lean').read_text().splitlines():
        if not line.startswith('import '):
            print(line)
