import FixerDerivative
import SimultaneousRecurrence
import FinitePrefixRange

open Automaticity Automaticity.Line FReal Set Filter MulOpposite

#check Automaticity.Line.finite_restrictions_join
#check Automaticity.Line.finite_restrictions_of_cuts
#check Automaticity.Line.finite_interval_restrictions

#check Automaticity.Line.tail_integral_step
#check Automaticity.Line.stays_outside
#check Automaticity.Line.outer_barriers
#check Automaticity.Line.exterior_translations

#check Automaticity.Line.finite_range_of_tail_determined
#check Automaticity.Line.eventual_restriction_determines
#check Automaticity.Line.finite_prefix_range

-- Match the hypotheses on the ray exposed by regular_recurrent_ray.
-- This audit deliberately stops at Section 4.
#check Automaticity.Line.regular_recurrent_ray
example {w : ℕ → S} {N : ℕ}
    (bounds : ∀ a b, Excursion N ((rayPrefix w b).drop a))
    (fin : ∀ t : ℝ, Dyadic t → (range fun i => run (val letter (rayPrefix w i)) t).Finite) :
    (range fun i => val letter (rayPrefix w i)).Finite :=
  finite_prefix_range bounds fin

-- The same finite range in FReal.F, respecting the right-action convention.
example {w : ℕ → S} {N : ℕ}
    (bounds : ∀ a b, Excursion N ((rayPrefix w b).drop a))
    (fin : ∀ t : ℝ, Dyadic t → (range fun i => run (ev (rayPrefix w i)) t).Finite) :
    (range fun i => unop (ev (rayPrefix w i))).Finite := by
  apply ((finite_prefix_range bounds fin).image unop).subset
  rintro _ ⟨i,rfl⟩
  exact ⟨_,mem_range_self i,rfl⟩

#print axioms Automaticity.Line.finite_restrictions_join
#print axioms Automaticity.Line.finite_restrictions_of_cuts
#print axioms Automaticity.Line.finite_interval_restrictions
#print axioms Automaticity.Line.tail_integral_step
#print axioms Automaticity.Line.stays_outside
#print axioms Automaticity.Line.outer_barriers
#print axioms Automaticity.Line.exterior_translations
#print axioms Automaticity.Line.finite_range_of_tail_determined
#print axioms Automaticity.Line.eventual_restriction_determines
#print axioms Automaticity.Line.finite_prefix_range
