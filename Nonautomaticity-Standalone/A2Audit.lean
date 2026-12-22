import SubdivisionStages

open Automaticity Automaticity.Line

#check gapRadius
#check gapRadius_zero
#check gapRadius_pos
#check gapRadius_succ
#check gapRadius_strictAnti
#check gapRadius_le_half
#check exists_gapRadius_lt
#check lower_band
#check upper_band
#check GapIndex
#check GapIndex.cell
#check GapIndex.next
#check GapIndex.prev
#check GapIndex.next_prev
#check GapIndex.prev_next
#check GapIndex.cell_depth
#check GapIndex.lower_left
#check GapIndex.lower_right
#check GapIndex.upper_left
#check GapIndex.upper_right
#check GapIndex.left_pos
#check GapIndex.right_lt_one
#check GapIndex.closed_inside_unit
#check GapIndex.closed_subset_unit
#check GapIndex.disjoint
#check GapIndex.halfOpen_cover
#check GapIndex.base_lower_succ
#check GapIndex.base_lower_zero
#check GapIndex.base_upper
#check GapIndex.base_carries
#check GapIndex.base_inv_carries
#check GapIndex.right_eq_next_left
#check refineCell
#check refineCell_left
#check refineCell_right
#check childCell
#check childCell_left
#check childCell_right
#check childCell_depth
#check childCell_closed_inside
#check childCell_closed_subset
#check childCell_inside_subset
#check childCell_disjoint
#check childCell_halfOpen_cover
#check chart_carries_child
#check carries_child
#check bump_carries_child_next
#check bump_carries_child_prev
#check childCell_right_next
#check childCell_left_not_inside
#check child_midpoint
#check bump_pow_midpoint_upper
#check bump_inv_pow_midpoint_lower
#check midpointOrbit
#check midpointOrbit_eq_child_left
#check midpointOrbit_eq_radii
#check childCell_gap
#check midpointOrbit_iff_not_child_interior
#check bump_carries_other_child
#check carries_bump_conj
#check bump_commute_of_disjoint
#check bump_fixes_left
#check bump_left_exponent
#check refineCells
#check stageCells
#check PairwiseCellInteriors
#check units_pairwise
#check refineCells_pairwise
#check stageCells_pairwise
#check stageCell_depth
#check stage_exposure_or_interior
#check exists_stage_left
#check cellPreservers
#check carries_of_mem_cellPreservers
#check cellPreservers_refinement
#check cellPreservers_stage_succ
#check bump_mem_refinement_preservers
#check stage_bump_mem_preservers
#check carries_unit_translation
#check shift_mem_stage_zero
#check stage_bump_conj
#check stage_bumps_commute
#check exists_stage_fixer

#print axioms gapRadius
#print axioms gapRadius_zero
#print axioms gapRadius_pos
#print axioms gapRadius_succ
#print axioms gapRadius_strictAnti
#print axioms gapRadius_le_half
#print axioms exists_gapRadius_lt
#print axioms lower_band
#print axioms upper_band
#print axioms GapIndex
#print axioms GapIndex.cell
#print axioms GapIndex.next
#print axioms GapIndex.prev
#print axioms GapIndex.next_prev
#print axioms GapIndex.prev_next
#print axioms GapIndex.cell_depth
#print axioms GapIndex.lower_left
#print axioms GapIndex.lower_right
#print axioms GapIndex.upper_left
#print axioms GapIndex.upper_right
#print axioms GapIndex.left_pos
#print axioms GapIndex.right_lt_one
#print axioms GapIndex.closed_inside_unit
#print axioms GapIndex.closed_subset_unit
#print axioms GapIndex.disjoint
#print axioms GapIndex.halfOpen_cover
#print axioms GapIndex.base_lower_succ
#print axioms GapIndex.base_lower_zero
#print axioms GapIndex.base_upper
#print axioms GapIndex.base_carries
#print axioms GapIndex.base_inv_carries
#print axioms GapIndex.right_eq_next_left
#print axioms refineCell
#print axioms refineCell_left
#print axioms refineCell_right
#print axioms childCell
#print axioms childCell_left
#print axioms childCell_right
#print axioms childCell_depth
#print axioms childCell_closed_inside
#print axioms childCell_closed_subset
#print axioms childCell_inside_subset
#print axioms childCell_disjoint
#print axioms childCell_halfOpen_cover
#print axioms chart_carries_child
#print axioms carries_child
#print axioms bump_carries_child_next
#print axioms bump_carries_child_prev
#print axioms childCell_right_next
#print axioms childCell_left_not_inside
#print axioms child_midpoint
#print axioms bump_pow_midpoint_upper
#print axioms bump_inv_pow_midpoint_lower
#print axioms midpointOrbit
#print axioms midpointOrbit_eq_child_left
#print axioms midpointOrbit_eq_radii
#print axioms childCell_gap
#print axioms midpointOrbit_iff_not_child_interior
#print axioms bump_carries_other_child
#print axioms carries_bump_conj
#print axioms bump_commute_of_disjoint
#print axioms bump_fixes_left
#print axioms bump_left_exponent
#print axioms refineCells
#print axioms stageCells
#print axioms PairwiseCellInteriors
#print axioms units_pairwise
#print axioms refineCells_pairwise
#print axioms stageCells_pairwise
#print axioms stageCell_depth
#print axioms stage_exposure_or_interior
#print axioms exists_stage_left
#print axioms cellPreservers
#print axioms carries_of_mem_cellPreservers
#print axioms cellPreservers_refinement
#print axioms cellPreservers_stage_succ
#print axioms bump_mem_refinement_preservers
#print axioms stage_bump_mem_preservers
#print axioms carries_unit_translation
#print axioms shift_mem_stage_zero
#print axioms stage_bump_conj
#print axioms stage_bumps_commute
#print axioms exists_stage_fixer
