"""Fail closed on missing or nonfoundational transitive Lean axiom receipts."""
import re
import sys
from pathlib import Path

EXPECTED = {
    "SAdic.cell_retention", "SAdic.partition_retention", "SAdic.valid_of_length",
    "SAdic.schedule_retention", "SAdic.uniform_retention", "SAdic.ar_retention",
    "SAdic.parikh_append", "SAdic.dot_add", "SAdic.witness_aligned",
    "SAdic.constant_run_no_match", "SAdic.binary_common_tail",
    "SAdic.binary_defect_two", "SAdic.binary_directive_defect",
    "SAdicDual.half_open_exists", "SAdicDual.locate_of_prefix",
    "SAdicDual.unique_ordinal", "SAdicDual.locate_total",
    "SAdicDual.ancestor_in_slab", "SAdicDual.cube_radius_numerator",
    "SAdicDual.nested_prefix_interval", "SAdicDual.composite_coordinate",
    "SAdicDual.locate_append_suffix", "SAdicDual.swap23_involutive",
    "SAdicDual.swap23_arImage", "SAdicDual.swap23_blocks",
    "SAdicDual.swap23_expand", "SAdicDual.descent_append",
    "SAdicDual.relabel_dot", "SAdicDual.relabel_slab", "SAdicDual.relabel_cube",
    "SAdicDual.swap23_eq", "SAdicDual.relabel_sum", "SAdicDual.relabel_replace",
    "SAdicDual.relabel_arCoord", "SAdicDual.relabel_dualStep",
    "SAdicDual.descend_windows", "SAdicDual.descend_relabel", "SAdicDual.relabel_nextRow",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main(path):
    text = Path(path).read_text()
    seen = {}
    for match in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text):
        name, raw = match.groups()
        if name in seen:
            raise ValueError(f"duplicate receipt: {name}")
        deps = {x.strip() for x in (raw or "").split(",") if x.strip()}
        if not deps <= ALLOWED:
            raise ValueError(f"unapproved axioms in {name}: {deps - ALLOWED}")
        seen[name] = deps
    if set(seen) != EXPECTED:
        raise ValueError(f"receipt mismatch: missing {EXPECTED - set(seen)}, extra {set(seen) - EXPECTED}")
    print(f"Verified {len(seen)} Lean endpoint axiom receipts")


if __name__ == "__main__":
    main(sys.argv[1])
