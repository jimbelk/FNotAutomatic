import GapRestrictions

open Automaticity Automaticity.Line FReal Set Filter MulOpposite

#check Automaticity.Line.repeated_minimum
#check Automaticity.Line.depth_return_start
#check Automaticity.Line.ray_vertex_at
#check Automaticity.Line.ray_position_at
#check Automaticity.Line.ray_tile
#check Automaticity.Line.ray_transfer

#print Automaticity.Line.RecurrentGap
#print Automaticity.Line.GapChart
#check Automaticity.Line.GapChart.no_recurrent_interior
#check Automaticity.Line.endpoints_at_return
#check Automaticity.Line.bracket_nonrecurrent
#check Automaticity.Line.RecurrentGap.unique
#check Automaticity.Line.RecurrentGap.chart
#check Automaticity.Line.recurrentInputs_unbounded

#print Automaticity.Line.rayRestriction
#print Automaticity.Line.FiniteRestrictions
#check Automaticity.Line.GapChart.formula
#check Automaticity.Line.finite_gap_restrictions
#check Automaticity.Line.recurrent_gaps

-- Restriction is to the whole closed interval, including both endpoints.
example {w : ℕ → S}
    (fin : ∀ t : ℝ, Dyadic t → (range fun i => run (ev (rayPrefix w i)) t).Finite) :
    ¬ BddBelow (recurrentInputs w) ∧ ¬ BddAbove (recurrentInputs w) ∧
    ∀ a c, a ∈ recurrentInputs w → c ∈ recurrentInputs w → a < c →
      (∀ x ∈ Ioo a c, x ∉ recurrentInputs w) →
      (range fun i => fun x : Icc a c => run (ev (rayPrefix w i)) x.val).Finite :=
  ⟨(recurrentInputs_unbounded fin).1,(recurrentInputs_unbounded fin).2,
    fun _ _ ha hc h e => finite_gap_restrictions fin ⟨ha,hc,h,e⟩⟩

#print axioms Automaticity.Line.repeated_minimum
#print axioms Automaticity.Line.depth_return_start
#print axioms Automaticity.Line.ray_vertex_at
#print axioms Automaticity.Line.ray_position_at
#print axioms Automaticity.Line.ray_tile
#print axioms Automaticity.Line.ray_transfer
#print axioms Automaticity.Line.RecurrentGap
#print axioms Automaticity.Line.GapChart
#print axioms Automaticity.Line.GapChart.no_recurrent_interior
#print axioms Automaticity.Line.endpoints_at_return
#print axioms Automaticity.Line.bracket_nonrecurrent
#print axioms Automaticity.Line.RecurrentGap.unique
#print axioms Automaticity.Line.RecurrentGap.chart
#print axioms Automaticity.Line.recurrentInputs_unbounded
#print axioms Automaticity.Line.rayRestriction
#print axioms Automaticity.Line.FiniteRestrictions
#print axioms Automaticity.Line.GapChart.formula
#print axioms Automaticity.Line.finite_gap_restrictions
#print axioms Automaticity.Line.recurrent_gaps
