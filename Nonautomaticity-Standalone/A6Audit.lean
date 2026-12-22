import RecurrentInputs

open Automaticity Automaticity.Line FReal Set Filter MulOpposite

#print Automaticity.Line.rayElement
#print Automaticity.Line.rayValue
#print Automaticity.Line.SegmentBounds
#print Automaticity.Line.FiniteDyadicTrajectories
#print Automaticity.Line.recurrentInputs
#print Automaticity.Line.frequentInputs
#check Automaticity.Line.rayElement_succ
#check Automaticity.Line.rayValue_succ
#check Automaticity.Line.rayValue_dyadic
#check Automaticity.Line.rayValue_strictMono
#check Automaticity.Line.int_dyadic
#check Automaticity.Line.finite_of_eventual_injection
#check Automaticity.Line.scarce_inputs
#check Automaticity.Line.scarce_integers
#check Automaticity.Line.interval_image_bounds
#check Automaticity.Line.recurrentInputs_locally_finite

example {w : ℕ → S} {N : ℕ}
    (bounds : ∀ a b, Excursion N ((rayPrefix w b).drop a))
    (fin : ∀ t : ℝ, Dyadic t → (range fun i => run (ev (rayPrefix w i)) t).Finite) :
    (∀ Z : Set ℤ, Z.Finite →
      {t | Dyadic t ∧ ∃ᶠ i in atTop, ∃ z ∈ Z, run (ev (rayPrefix w i)) t = (z : ℝ)}.Finite) ∧
    ∀ a c : ℝ, (recurrentInputs w ∩ Icc a c).Finite :=
  ⟨fun _ h => scarce_integers bounds h, recurrentInputs_locally_finite bounds fin⟩

#print axioms Automaticity.Line.rayElement
#print axioms Automaticity.Line.rayValue
#print axioms Automaticity.Line.SegmentBounds
#print axioms Automaticity.Line.FiniteDyadicTrajectories
#print axioms Automaticity.Line.recurrentInputs
#print axioms Automaticity.Line.frequentInputs
#print axioms Automaticity.Line.rayElement_succ
#print axioms Automaticity.Line.rayValue_succ
#print axioms Automaticity.Line.rayValue_dyadic
#print axioms Automaticity.Line.rayValue_strictMono
#print axioms Automaticity.Line.int_dyadic
#print axioms Automaticity.Line.finite_of_eventual_injection
#print axioms Automaticity.Line.scarce_inputs
#print axioms Automaticity.Line.scarce_integers
#print axioms Automaticity.Line.interval_image_bounds
#print axioms Automaticity.Line.recurrentInputs_locally_finite
