import SubdivisionStages
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Finiteness

/-! Section 3, the ascending union in Lemma `p123-amen`.
The group G acts on the right, so the geometric conjugation formula
is used with the inverse of the normalizing element. -/
noncomputable section
namespace Automaticity.Line
open FReal Set MulOpposite

def stageBumps (n : ℕ) : Set G := (fun I : Cell => op I.bump) '' stageCells n

def bumpGroup (n : ℕ) : Subgroup G := Subgroup.closure (stageBumps n)

def fixerStage : ℕ → Subgroup G
  | 0 => Subgroup.closure {op x₀}
  | n+1 => fixerStage n ⊔ bumpGroup n

def fixerGroup : Subgroup G := ⨆ n, fixerStage n

theorem bump_mem_bumpGroup {n : ℕ} {I : Cell} (hi : I ∈ stageCells n) :
    op I.bump ∈ bumpGroup n :=
  Subgroup.subset_closure (show op I.bump ∈ stageBumps n from ⟨I,hi,rfl⟩)

theorem bumpGroup_abelian (n : ℕ) : IsMulCommutative (bumpGroup n) := by
  apply Subgroup.isMulCommutative_closure
  rintro _ ⟨I,hI,rfl⟩ _ ⟨J,hJ,rfl⟩ _
  exact stage_bumps_commute hI hJ

theorem fixerStage_zero_abelian : IsMulCommutative (fixerStage 0) := by
  apply Subgroup.isMulCommutative_closure
  simp

theorem fixerStage_mono : Monotone fixerStage :=
  monotone_nat_of_le_succ (fun _ => le_sup_left)

theorem bumpGroup_le_stage (n : ℕ) : bumpGroup n ≤ fixerStage (n+1) := le_sup_right

theorem fixerStage_le_group (n : ℕ) : fixerStage n ≤ fixerGroup := le_iSup fixerStage n

theorem mem_fixerGroup_iff {g : G} : g ∈ fixerGroup ↔ ∃ n, g ∈ fixerStage n :=
  Subgroup.mem_iSup_of_directed fixerStage_mono.directed_le

theorem bumpGroup_preserves_next (n : ℕ) :
    bumpGroup n ≤ cellPreservers (stageCells (n+1)) := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨I,hI,rfl⟩
  exact stage_bump_mem_preservers hI

theorem fixerStage_preserves (n : ℕ) : fixerStage n ≤ cellPreservers (stageCells n) := by
  induction n with
  | zero =>
    exact (Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr shift_mem_stage_zero)
  | succ n ih =>
    exact sup_le (ih.trans (cellPreservers_stage_succ n)) (bumpGroup_preserves_next n)

theorem fixerStage_normalizes (n : ℕ) :
    fixerStage n ≤ Subgroup.normalizer (bumpGroup n : Set G) := by
  apply Subgroup.le_normalizer_closure_iff.mpr
  rintro g hg _ ⟨I,hI,rfl⟩
  obtain ⟨J,hJ,e⟩ := stage_bump_conj
    (fixerStage_preserves n ((fixerStage n).inv_mem hg)) hI
  rw [inv_inv] at e
  change g * op I.bump * g⁻¹ ∈ bumpGroup n
  rw [e]
  exact bump_mem_bumpGroup hJ

theorem bumpGroup_normal (n : ℕ) :
    ((bumpGroup n).subgroupOf (fixerStage (n+1))).Normal :=
  Subgroup.normal_subgroupOf_sup_of_le_normalizer (fixerStage_normalizes n)

/-- In the step H ↦ H ⊔ B, the quotient by B is an image of H.
The map uses the second isomorphism theorem and the quotient by H ∩ B. -/
theorem stage_quotient_image (n : ℕ) :
    letI := bumpGroup_normal n
    ∃ f : fixerStage n →* (fixerStage (n+1) ⧸ (bumpGroup n).subgroupOf (fixerStage (n+1))),
      Function.Surjective f := by
  let := Subgroup.normal_subgroupOf_sup_of_le_normalizer (fixerStage_normalizes n)
  let := Subgroup.normal_subgroupOf_of_le_normalizer (fixerStage_normalizes n)
  let e := QuotientGroup.quotientInfEquivProdNormalizerQuotient
    (fixerStage n) (bumpGroup n) (fixerStage_normalizes n)
  let q := QuotientGroup.mk' ((bumpGroup n).subgroupOf (fixerStage n))
  exact ⟨e.toMonoidHom.comp q, e.surjective.comp (QuotientGroup.mk'_surjective _)⟩

theorem fixerStage_solvable (n : ℕ) : Group.IsSolvable (fixerStage n) := by
  induction n with
  | zero =>
    let := fixerStage_zero_abelian
    infer_instance
  | succ n ih =>
    let := bumpGroup_normal n
    let := bumpGroup_abelian n
    let N := (bumpGroup n).subgroupOf (fixerStage (n+1))
    have : Group.IsSolvable N :=
      Group.isSolvable_of_isSolvable_injective
        (f := (Subgroup.subgroupOfEquivOfLe (bumpGroup_le_stage n)).toMonoidHom)
        (Subgroup.subgroupOfEquivOfLe (bumpGroup_le_stage n)).injective
    obtain ⟨f,hf⟩ := stage_quotient_image n
    have : Group.IsSolvable (fixerStage (n+1) ⧸ N) :=
      Group.isSolvable_of_surjective (f := f) hf
    exact Group.isSolvable_of_subgroup_quotient N

/-- Every finite generating set lies in one stage, which then contains
the whole subgroup that it generates. -/
theorem fg_le_fixerStage {K : Subgroup fixerGroup} (hK : K.FG) :
    ∃ n, K ≤ (fixerStage n).subgroupOf fixerGroup := by
  classical
  obtain ⟨S,hs,hfin⟩ := (Subgroup.fg_iff K).mp hK
  let C : ℕ → Set fixerGroup := fun n => {x | x.val ∈ fixerStage n}
  have hd : Directed (· ⊆ ·) C := by
    intro i j
    exact ⟨max i j,fun _ h => fixerStage_mono (le_max_left _ _) h,
      fun _ h => fixerStage_mono (le_max_right _ _) h⟩
  have cover : (hfin.toFinset : Set fixerGroup) ⊆ ⋃ n, C n := by
    intro x _
    exact mem_iUnion.mpr (mem_fixerGroup_iff.mp x.property)
  obtain ⟨n,hn⟩ := hd.exists_mem_subset_of_finset_subset_biUnion cover
  rw [hfin.coe_toFinset] at hn
  exact ⟨n,hs ▸ (Subgroup.closure_le _).mpr hn⟩

theorem fixerGroup_locally_solvable (K : Subgroup fixerGroup) (hK : K.FG) :
    Group.IsSolvable K := by
  obtain ⟨n,hn⟩ := fg_le_fixerStage hK
  have := fixerStage_solvable n
  let e := Subgroup.subgroupOfEquivOfLe (fixerStage_le_group n)
  exact Group.isSolvable_of_isSolvable_injective
    (f := e.toMonoidHom.comp (Subgroup.inclusion hn))
    (e.injective.comp (Subgroup.inclusion_injective hn))

/-- All the geometrically constructed fixers belong to this single union. -/
theorem fixerGroup_fixes {t : ℝ} (ht : Dyadic t) :
    ∃ h ∈ fixerGroup, run h t = t ∧ exponent (unop h) t = 1 := by
  obtain ⟨n,_,I,hI,_,fix,exp⟩ := exists_stage_fixer ht
  exact ⟨op I.bump,fixerStage_le_group (n+1)
    (bumpGroup_le_stage n (bump_mem_bumpGroup hI)),fix,exp⟩

end Automaticity.Line
