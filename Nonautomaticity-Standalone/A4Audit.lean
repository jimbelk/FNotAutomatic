import EscapeDynamics

open Automaticity Automaticity.Line FReal Set Filter MulOpposite

#print Automaticity.Line.pathVertex
#print Automaticity.Line.pathPoint
#check Automaticity.Line.pathVertex_succ
#check Automaticity.Line.pathPoint_dyadic
#print Automaticity.Line.Related
#check Automaticity.Line.related_right
#check Automaticity.Line.related_left
#check Automaticity.Line.Related.reverse
#check Automaticity.Line.related_eventually_left
#check Automaticity.Line.related_eventually_right
#check Automaticity.Line.Related.point

#print Automaticity.Line.Escapes
#print Automaticity.Line.Stabilizes
#print Automaticity.Line.EscapeSlice
#check Automaticity.Line.escapes_iff
#check Automaticity.Line.Escapes.shift
#check Automaticity.Line.shift_escapes_iff
#check Automaticity.Line.Escapes.stabilizes
#check Automaticity.Line.Stabilizes.unique
#check Automaticity.Line.Related.cocycle_eq
#check Automaticity.Line.Escapes.eventually_no_correction
#check Automaticity.Line.EscapeSlice.shift
#check Automaticity.Line.shift_escapeSlice_iff

-- Exact action, radius and sign used in the invariant-measure proof.
example {N : ℕ} {K : G → ℕ} {x : Family G S} {h : G} {t : ℝ} (ht : Dyadic t)
    (hx : PathProperties letter (Excursion N) K x)
    (hy : PathProperties letter (Excursion N) K (Automaticity.shift h x))
    (hf : run h t = t) (hs : exponent (unop h) t = 1) :
    (∀ i, ∃ j, Related x h (K h) i j) ∧ (∀ j, ∃ i, Related x h (K h) i j) ∧
    (Escapes (Automaticity.shift h x) t ↔ Escapes x t) ∧
    (Escapes x t → ∃ z, Stabilizes x t z) ∧
    (∀ z, EscapeSlice (Automaticity.shift h x) t (z - 1) ↔ EscapeSlice x t z) :=
  ⟨related_right hx h, related_left hx h, shift_escapes_iff hx hy hf,
    fun e => e.stabilizes ht, shift_escapeSlice_iff ht hx hy hf hs⟩

#print axioms Automaticity.Line.pathVertex
#print axioms Automaticity.Line.pathPoint
#print axioms Automaticity.Line.pathVertex_succ
#print axioms Automaticity.Line.pathPoint_dyadic
#print axioms Automaticity.Line.Related
#print axioms Automaticity.Line.related_right
#print axioms Automaticity.Line.related_left
#print axioms Automaticity.Line.Related.reverse
#print axioms Automaticity.Line.related_eventually_left
#print axioms Automaticity.Line.related_eventually_right
#print axioms Automaticity.Line.Related.point
#print axioms Automaticity.Line.Escapes
#print axioms Automaticity.Line.Stabilizes
#print axioms Automaticity.Line.EscapeSlice
#print axioms Automaticity.Line.escapes_iff
#print axioms Automaticity.Line.Escapes.shift
#print axioms Automaticity.Line.shift_escapes_iff
#print axioms Automaticity.Line.Escapes.stabilizes
#print axioms Automaticity.Line.Stabilizes.unique
#print axioms Automaticity.Line.Related.cocycle_eq
#print axioms Automaticity.Line.Escapes.eventually_no_correction
#print axioms Automaticity.Line.EscapeSlice.shift
#print axioms Automaticity.Line.shift_escapeSlice_iff
