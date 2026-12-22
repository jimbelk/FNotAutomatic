import FixerTower
import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.GroupTheory.Amenable.Extension
import TauCeti.GroupTheory.Amenable.DirectedUnion

/-! Section 3, Lemma `p123-amen`. All stages are amenable by extensions,
and their union supplies a common amenable subgroup for all dyadic inputs.
The final statements specify the discrete topology explicitly. -/
noncomputable section
namespace Automaticity.Line
open FReal MulOpposite TauCeti

theorem amenable_of_commuting_mul {A : Type*} [Group A] [TopologicalSpace A]
    [DiscreteTopology A] (h : IsMulCommutative A) : Amenable A := by
  let : CommGroup A := { ‹Group A› with mul_comm := isMulCommutative_iff.mp h }
  exact Amenable.of_commGroup

section Discrete
local instance fixerDiscreteSpace : TopologicalSpace G := ⊥
local instance fixerDiscreteTopology : DiscreteTopology G := discreteTopology_bot G

theorem bumpGroup_amenable (n : ℕ) : Amenable (bumpGroup n) :=
  amenable_of_commuting_mul (bumpGroup_abelian n)

theorem fixerStage_amenable (n : ℕ) : Amenable (fixerStage n) := by
  induction n with
  | zero => exact amenable_of_commuting_mul fixerStage_zero_abelian
  | succ n ih =>
    let := bumpGroup_normal n
    let N := (bumpGroup n).subgroupOf (fixerStage (n+1))
    have := bumpGroup_amenable n
    let e := (Subgroup.subgroupOfEquivOfLe (bumpGroup_le_stage n)).symm
    have : Amenable N := Amenable.of_surjective e.toMonoidHom e.surjective
    obtain ⟨f,hf⟩ := stage_quotient_image n
    have : Amenable (fixerStage (n+1) ⧸ N) := Amenable.of_surjective f hf
    exact Amenable.of_subgroup_quotient N

/-- Amenability of the one group obtained by taking all the stages. -/
theorem fixerGroup_amenable : Amenable fixerGroup := by
  have : ∀ n, Amenable (fixerStage n) := fixerStage_amenable
  exact amenable_iSup_of_directed fixerStage_mono.directed_le

end Discrete

/-- This formulation has no topology parameters and characterizes
amenability of the abstract group via the Følner condition. -/
theorem fixerGroup_foelner : HasFoelnerSets fixerGroup := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := discreteTopology_bot G
  exact amenable_iff_hasFoelnerSets.mp fixerGroup_amenable

/-- The paper's amenable subgroup lemma, with the right-action convention.
The subgroup H is chosen before the dyadic t. -/
theorem exists_amenable_fixers :
    letI : TopologicalSpace G := ⊥
    letI : DiscreteTopology G := discreteTopology_bot G
    ∃ H : Subgroup G, Amenable H ∧
      ∀ t : ℝ, Dyadic t → ∃ h ∈ H, run h t = t ∧ exponent (unop h) t = 1 := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := discreteTopology_bot G
  exact ⟨fixerGroup,fixerGroup_amenable,fun _ ht => fixerGroup_fixes ht⟩

/-- Passage back to FReal's composition convention preserves amenability.
The equivalence is inversion followed by passage to the opposite group. -/
theorem fixerGroup_unop_foelner : HasFoelnerSets fixerGroup.unop := by
  let : TopologicalSpace fixerGroup := ⊥
  have : DiscreteTopology fixerGroup := discreteTopology_bot _
  let : TopologicalSpace fixerGroup.unop := ⊥
  have : DiscreteTopology fixerGroup.unop := discreteTopology_bot _
  have : Amenable fixerGroup := amenable_iff_hasFoelnerSets.mpr fixerGroup_foelner
  let e : fixerGroup.unop ≃* fixerGroup :=
    (MulEquiv.inv' fixerGroup.unop).trans (Subgroup.mopMulEquivOp fixerGroup.unop)
  exact amenable_iff_hasFoelnerSets.mp (Amenable.of_surjective e.symm.toMonoidHom e.symm.surjective)

/-- The same lemma for the original group FReal.F. The slope is witnessed
on a whole right neighbourhood, giving the explicit slope-two formula. -/
theorem exists_amenable_fixers_F :
    letI : TopologicalSpace F := ⊥
    letI : DiscreteTopology F := discreteTopology_bot F
    ∃ H : Subgroup F, Amenable H ∧ ∀ t : ℝ, Dyadic t →
      ∃ h ∈ H, act h t = t ∧ exponent h t = 1 ∧
        ∃ ε > (0:ℝ), ∀ u ∈ Set.Icc (0:ℝ) ε, act h (t+u) = t + 2*u := by
  let : TopologicalSpace F := ⊥
  have : DiscreteTopology F := discreteTopology_bot F
  refine ⟨fixerGroup.unop,amenable_iff_hasFoelnerSets.mpr fixerGroup_unop_foelner,?_⟩
  intro t ht
  obtain ⟨h,hh,fix,exp⟩ := fixerGroup_fixes ht
  change act (unop h) t = t at fix
  obtain ⟨ε,hε,formula⟩ := slope_eps (unop h) t
  refine ⟨unop h,hh,fix,exp,ε,hε,?_⟩
  intro u hu
  rw [formula u hu,fix,exp,zpow_one]

end Automaticity.Line
