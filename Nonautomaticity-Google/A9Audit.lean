import FixerDerivative
import ObstructionF

open Automaticity Automaticity.Line FReal Set Filter MulOpposite

#check Automaticity.Line.obstruction
#check Automaticity.Line.no_prefix_hausdorff_bound
#check Automaticity.Line.directedBound_empty_prefix
#check Automaticity.Line.prefix_bound_exists
#print Automaticity.Line.prefixHausdorff
#check Automaticity.Line.prefixHausdorff_le_iff
#check Automaticity.Line.theorem_two

#print Automaticity.Line.standardLetter
#print Automaticity.Line.toRight
#check Automaticity.Line.flipWord_involutive
#check Automaticity.Line.ev_flipWord
#check Automaticity.Line.prefixSet_flipWord
#check Automaticity.Line.directedBound_toRight
#check Automaticity.Line.hausdorffLE_flipWord
#print Automaticity.Line.flippedLanguage
#check Automaticity.Line.regularNormal_flipWord
#check Automaticity.Line.obstruction_F

-- Verify the meanings of the paper-level abbreviations and the two inputs.
#print FReal.Letter
#print Automaticity.Line.S
#print Automaticity.Line.G
#print Automaticity.Line.letter
#print Automaticity.val
#print Automaticity.vertex
#print Automaticity.prefixSet
#print Automaticity.wordBall
#print Automaticity.directedBound
#print Automaticity.hausdorffLE
#print Automaticity.Normal
#print Automaticity.RegularNormal
#print Automaticity.Line.Compared
#check regular_recurrent_ray
#check finite_prefix_range
#print Automaticity.Line.obstruction

-- The exact universal closure requested in the handoff.
example : ∀ L : Language S, RegularNormal letter L → ¬ ∃ K : G → ℕ, Compared L K :=
  obstruction

-- Numerical form with no hidden assumption on the language or K.
example (L : Language S) (reg : L.IsRegular)
    (normal : ∀ g : G, ∃! w : List S, w ∈ L ∧ ev w = g) :
    ¬ ∃ K : G → ℕ, ∀ u ∈ L, ∀ v ∈ L, prefixHausdorff u v ≤ K ((ev u)⁻¹ * ev v) :=
  theorem_two L reg normal

-- Direct multiplication in F. Spell out all prefix indices, short words,
-- and the two directions using the same ordered-pair radius.
example (L : Language S) (reg : L.IsRegular)
    (normal : ∀ g : F, ∃! w : List S, w ∈ L ∧ (w.map (fun s => s.val)).prod = g) :
    ¬ ∃ K : F → ℕ, ∀ u ∈ L, ∀ v ∈ L,
      let k := K ((u.map (fun s => s.val)).prod⁻¹ * (v.map (fun s => s.val)).prod)
      (∀ i ≤ u.length, ∃ j ≤ v.length, ∃ d : List S, d.length ≤ k ∧
        (d.map (fun s => s.val)).prod =
          ((u.take i).map (fun s => s.val)).prod⁻¹ * ((v.take j).map (fun s => s.val)).prod) ∧
      (∀ j ≤ v.length, ∃ i ≤ u.length, ∃ d : List S, d.length ≤ k ∧
        (d.map (fun s => s.val)).prod =
          ((v.take j).map (fun s => s.val)).prod⁻¹ * ((u.take i).map (fun s => s.val)).prod) := by
  rintro ⟨K,h⟩
  apply obstruction_F L ⟨reg,normal⟩
  refine ⟨K,?_⟩
  intro u hu v hv
  obtain ⟨a,b⟩ := h u hu v hv
  exact ⟨(tracks_iff standardLetter u v _).mp a,(tracks_iff standardLetter v u _).mp b⟩

#print axioms Automaticity.Line.obstruction
#print axioms Automaticity.Line.no_prefix_hausdorff_bound
#print axioms Automaticity.Line.directedBound_empty_prefix
#print axioms Automaticity.Line.prefix_bound_exists
#print axioms Automaticity.Line.prefixHausdorff
#print axioms Automaticity.Line.prefixHausdorff_le_iff
#print axioms Automaticity.Line.theorem_two
#print axioms Automaticity.Line.standardLetter
#print axioms Automaticity.Line.toRight
#print axioms Automaticity.Line.flipWord_involutive
#print axioms Automaticity.Line.ev_flipWord
#print axioms Automaticity.Line.prefixSet_flipWord
#print axioms Automaticity.Line.directedBound_toRight
#print axioms Automaticity.Line.hausdorffLE_flipWord
#print axioms Automaticity.Line.flippedLanguage
#print axioms Automaticity.Line.regularNormal_flipWord
#print axioms Automaticity.Line.obstruction_F
