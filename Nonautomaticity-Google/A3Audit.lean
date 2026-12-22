import FixerDerivative

open Automaticity.Line

-- Verify the definitions and the actual statements in the assembled environment.
#print Automaticity.Line.stageBumps
#print Automaticity.Line.bumpGroup
#print Automaticity.Line.fixerStage
#print Automaticity.Line.fixerGroup
#check Automaticity.Line.bump_mem_bumpGroup
#check Automaticity.Line.bumpGroup_abelian
#check Automaticity.Line.fixerStage_zero_abelian
#check Automaticity.Line.fixerStage_mono
#check Automaticity.Line.bumpGroup_le_stage
#check Automaticity.Line.fixerStage_le_group
#check Automaticity.Line.mem_fixerGroup_iff
#check Automaticity.Line.bumpGroup_preserves_next
#check Automaticity.Line.fixerStage_preserves
#check Automaticity.Line.fixerStage_normalizes
#check Automaticity.Line.bumpGroup_normal
#check Automaticity.Line.stage_quotient_image
#check Automaticity.Line.fixerStage_solvable
#check Automaticity.Line.fg_le_fixerStage
#check Automaticity.Line.fixerGroup_locally_solvable
#check Automaticity.Line.fixerGroup_fixes

#check Automaticity.Line.amenable_of_commuting_mul
#print Automaticity.Line.fixerDiscreteSpace
#print Automaticity.Line.fixerDiscreteTopology
#check Automaticity.Line.bumpGroup_amenable
#check Automaticity.Line.fixerStage_amenable
#check Automaticity.Line.fixerGroup_amenable
#check Automaticity.Line.fixerGroup_foelner
#check Automaticity.Line.exists_amenable_fixers
#check Automaticity.Line.fixerGroup_unop_foelner
#check Automaticity.Line.exists_amenable_fixers_F

#check Automaticity.Line.act_hasDerivWithinAt_right
#check Automaticity.Line.act_right_derivative
#check Automaticity.Line.amenable_fixer_lemma

-- These type checks also pin down data hidden in abbreviated #check output.
section
open FReal Set TauCeti
local instance : TopologicalSpace F := ⊥
local instance : DiscreteTopology F := discreteTopology_bot F

example : ∃ H : Subgroup F, Amenable H ∧ ∀ t : ℝ, Dyadic t →
    ∃ h ∈ H, act h t = t ∧ derivWithin (⇑(act h)) (Ici t) t = 2 :=
  amenable_fixer_lemma

example (n : ℕ) :
    letI := bumpGroup_normal n
    ∃ f : fixerStage n →* (fixerStage (n+1) ⧸ (bumpGroup n).subgroupOf (fixerStage (n+1))),
      Function.Surjective f :=
  stage_quotient_image n
end

section
open FReal TauCeti
local instance : TopologicalSpace G := ⊥
local instance : DiscreteTopology G := discreteTopology_bot G

example : Amenable fixerGroup ∧ ∀ t : ℝ, Dyadic t →
    ∃ h ∈ fixerGroup, run h t = t ∧ exponent (MulOpposite.unop h) t = 1 :=
  ⟨amenable_iff_hasFoelnerSets.mpr fixerGroup_foelner, fun _ ht => fixerGroup_fixes ht⟩
end

#print axioms Automaticity.Line.stageBumps
#print axioms Automaticity.Line.bumpGroup
#print axioms Automaticity.Line.fixerStage
#print axioms Automaticity.Line.fixerGroup
#print axioms Automaticity.Line.bump_mem_bumpGroup
#print axioms Automaticity.Line.bumpGroup_abelian
#print axioms Automaticity.Line.fixerStage_zero_abelian
#print axioms Automaticity.Line.fixerStage_mono
#print axioms Automaticity.Line.bumpGroup_le_stage
#print axioms Automaticity.Line.fixerStage_le_group
#print axioms Automaticity.Line.mem_fixerGroup_iff
#print axioms Automaticity.Line.bumpGroup_preserves_next
#print axioms Automaticity.Line.fixerStage_preserves
#print axioms Automaticity.Line.fixerStage_normalizes
#print axioms Automaticity.Line.bumpGroup_normal
#print axioms Automaticity.Line.stage_quotient_image
#print axioms Automaticity.Line.fixerStage_solvable
#print axioms Automaticity.Line.fg_le_fixerStage
#print axioms Automaticity.Line.fixerGroup_locally_solvable
#print axioms Automaticity.Line.fixerGroup_fixes
#print axioms Automaticity.Line.amenable_of_commuting_mul
#print axioms Automaticity.Line.fixerDiscreteSpace
#print axioms Automaticity.Line.fixerDiscreteTopology
#print axioms Automaticity.Line.bumpGroup_amenable
#print axioms Automaticity.Line.fixerStage_amenable
#print axioms Automaticity.Line.fixerGroup_amenable
#print axioms Automaticity.Line.fixerGroup_foelner
#print axioms Automaticity.Line.exists_amenable_fixers
#print axioms Automaticity.Line.fixerGroup_unop_foelner
#print axioms Automaticity.Line.exists_amenable_fixers_F
#print axioms Automaticity.Line.act_hasDerivWithinAt_right
#print axioms Automaticity.Line.act_right_derivative
#print axioms Automaticity.Line.amenable_fixer_lemma
