"""Fail closed on missing or nonfoundational transitive Lean axiom receipts."""
import re
import sys
from pathlib import Path

EXPECTED = {
    "SAdicQuotient.masses_nonnegative",
    "SAdicQuotient.within_mono",
    "SAdicQuotient.choices_iff",
    "SAdicQuotient.generate_iff",
    "SAdicQuotient.vector_support",
    "SAdicQuotient.faces_iff",
    "SAdicQuotient.block_relabel",
    "SAdicQuotient.parikh_relabel",
    "SAdicQuotient.outgoing_iff",
    "SAdicQuotient.literal_quotient_edge",
    "SAdicQuotient.checkVertex_sound",
    "SAdicQuotient.checkEdge_sound",
    "SAdicQuotient.checked_capture",
    "SAdicQuotient.int_sum_perm",
    "SAdicQuotient.matrixOn_relabel",
    "SAdicQuotient.ancestor_get",
    "SAdicQuotient.ancestor_length",
    "SAdicQuotient.sorted_perm",
    "SAdicQuotient.rest_relabel",
    "SAdicQuotient.orbitOn_relabel",
    "SAdicQuotient.raw_orbit_eq",
    "SAdicQuotient.ancestor_relabel_coord",
    "SAdicQuotient.vector_values",
    "SAdicQuotient.vector_perm",
    "SAdicQuotient.mass_perm",
    "SAdicQuotient.supported_relabel",
    "SAdicQuotient.raw_orbit_relabel",
    "SAdicQuotient.relabeled_edge_coverage",

    "SAdicARRank.sum_signed",
    "SAdicARRank.vector_mass_set",
    "SAdicARRank.first_other",
    "SAdicARRank.first_label",
    "SAdicARRank.second_child",
    "SAdicARRank.phase_eq_of_rank_eq",
    "SAdicARRank.step_nonincrease",
    "SAdicARRank.protected_exists",
    "SAdicARRank.protected_step",
    "SAdicARRank.complete_trace_drop",
    "SAdicARRank.zero_iff_coordinates",
    "SAdicARRank.zero_step",
    "SAdicARRank.enough_windows_zero",
    "SAdicARRank.slab_admissible",
    "SAdicARRank.dot_first",
    "SAdicARRank.dot_second",
    "SAdicARRank.select_step",
    "SAdicARRank.select_slab",
    "SAdicARRank.descend_valid",
    "SAdicARRank.descendBlocks_trace",
    "SAdicARRank.cube_rank_bound",
    "SAdicARRank.complete_prefix_cube",
    "SAdicARRank.act_parikh",
    "SAdicARRank.step_occurrence",
    "SAdicARRank.literal_descent",
    "SAdicARRank.literal_origin_cover",
    "SAdicARRank.complete_windows_exist",
    "SAdicARRank.eventual_origin_cover",
    "SAdicARRank.actWord_unit",
    "SAdicARRank.pairing_actWord",
    "SAdicARRank.row_image_length",
    "SAdicARRank.brun_rank_control",
    "SAdicARRank.unact_act",
    "SAdicARRank.act_unact",
    "SAdicARRank.unactWord_actWord",
    "SAdicARRank.actWord_unactWord",
    "SAdicARRank.eventual_dual_origin_cover",
    "SAdicARRank.actWord_literal_matrix",

    "SAdicCarrier.selected_ordinal",
    "SAdicCarrier.occurrence_complete",
    "SAdicCarrier.occurrence_sound",
    "SAdicCarrier.prefix_budget",
    "SAdicCarrier.coordinate_interval",
    "SAdicCarrier.four_decrease",
    "SAdicCarrier.five_decrease",
    "SAdicCarrier.absorb",
    "SAdicCarrier.eventually_absorbed",
    "SAdicCarrier.origin_prefix",
    "SAdicCarrier.rank_or_origin",
    "SAdicCarrier.bounded_rank_capture",
    "SAdicCarrier.elementary_common_final",
    "SAdicCarrier.expanded_common_final",
    "SAdicCarrier.selected_edge",
    "SAdicCarrier.segment_strict",
    "SAdicCarrier.zero_persists",
    "SAdicCarrier.erosion_capture",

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
    "SAdicMass.cancel_partition",
    "SAdicMass.unmatched_nonexpanding",
    "SAdicMass.unmatched_with_common",
    "SAdicMass.mass_append",
    "SAdicMass.atom_free",
    "SAdicMass.first_active_swap",
    "SAdicMass.shared_survives",
    "SAdicMass.ar_raw_sum",
    "SAdicMass.projected_redistribution",
    "SAdicMass.ratio_coordinate",
    "SAdicMass.ratio_dot",
    "SAdicMass.slab_filter_nonnegative",
    "SAdicMass.slab_filter_strict",
    "SAdicMass.strict_path_shorten",
    "SAdicMass.survives_of_path",
    "SAdicMass.empty_erosion_excludes",
    "SAdicMass.four_mass_invariant",
    "SAdicMass.literal_relabel",
    "SAdicMass.expand_relabel",
    "SAdicMass.five_mass_invariant",
    "SAdicMass.signed_budget_filter",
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
