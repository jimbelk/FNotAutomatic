import PaperLib.GroupTheory.Thompson.ArityNormalForm
import PaperLib.GroupTheory.Thompson.ArityPiecewiseLinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
open ThompsonGroupVn PaperLib PaperLib.ArityTree
namespace FReal

abbrev F := thompsonFn (Fin 2)
def x₀ : F := xGen (Fin 2) 0
def x₁ : F := xGen (Fin 2) 1
abbrev unitAction := intervalHomeomorph (n := 2) le_rfl

theorem generates : Subgroup.closure ({x₀, x₁} : Set F) = ⊤ := by
  rw [← closure_finiteGenSetFn_eq_top (Fin 2)]
  congr 1
  ext g
  rw [finiteGenSetFn_def]
  constructor
  · rintro (rfl | h)
    · exact ⟨⟨0, by simp⟩, rfl⟩
    · have : g = x₁ := h
      exact ⟨⟨1, by simp⟩, this.symm⟩
  · rintro ⟨⟨i, hi⟩, rfl⟩
    simp only [Fintype.card_fin] at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [x₀, x₁]

private def evalWord (w : List (Fin 2)) (t : ℝ) :=
  adicLower 2 w + ((2 : ℝ) ^ w.length)⁻¹ * t

private theorem prefixPair (i : ℕ) (u : unitInterval) :
    ∃ a b : List (Fin 2), ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      (a,b) ∈ List.zip (((allRightTree (Fin 2) (i / (Fintype.card (Fin 2) - 1) + 1)).splitLeaf
        ⟨i, lt_numLeaves_allRightTree_div i⟩).leaves)
        (allRightTree (Fin 2) (i / (Fintype.card (Fin 2) - 1) + 2)).leaves ∧
      (u : ℝ) = evalWord a t ∧ (unitAction (xGen (Fin 2) i) u : ℝ) = evalWord b t := by
  obtain ⟨z, rfl⟩ := surjective_cantorToUnit (n := 2) le_rfl u
  let D := (allRightTree (Fin 2) (i / (Fintype.card (Fin 2) - 1) + 1)).splitLeaf
    ⟨i, lt_numLeaves_allRightTree_div i⟩
  let R := allRightTree (Fin 2) (i / (Fintype.card (Fin 2) - 1) + 2)
  let σ : Fin D.numLeaves ≃ Fin R.numLeaves :=
    finCongr (numLeaves_splitLeaf_allRightTree _ (lt_numLeaves_allRightTree_div i))
  let j := D.leafIdx z
  let w := D.leafTail z
  have hz : PiNat.prependWord (D.leafAddr j) w = z := D.prependWord_leafAddr_leafTail z
  refine ⟨D.leafAddr j, R.leafAddr (σ j), cantorToUnitReal 2 w,
    cantorToUnitReal_nonneg _ _, cantorToUnitReal_le_one le_rfl _, ?_, ?_, ?_⟩
  · change _ ∈ D.leaves.zip R.leaves
    have h : j.val < (D.leaves.zip R.leaves).length := by
      rw [List.length_zip, length_leaves, length_leaves]
      exact lt_min j.isLt (σ j).isLt
    have hm := List.getElem_mem (l := D.leaves.zip R.leaves) h
    rw [List.getElem_zip] at hm
    exact hm
  · change cantorToUnitReal 2 z = _
    rw [← hz, cantorToUnitReal_prependWord le_rfl]
    norm_num [evalWord]
  · rw [unitAction, intervalHomeomorph_cantorToUnit]
    change cantorToUnitReal 2 (mkTreePair D R σ • z) = _
    rw [← hz, mkTreePair_smul_prependWord, cantorToUnitReal_prependWord le_rfl]
    norm_num [evalWord]

private theorem max2 : maxBranch (Fin 2) = 1 :=
  le_antisymm (Fin.le_last _) (le_maxBranch _)

private theorem alphabet : orderedAlphabet (Fin 2) = [0,1] := by
  rw [orderedAlphabet_fin]; rfl

private theorem vine (k : ℕ) :
    (allRightTree (Fin 2) (k+1)).leaves =
    [[0]] ++ (allRightTree (Fin 2) k).leaves.map (1 :: ·) := by
  rw [allRightTree, leaves_node, alphabet, max2]
  simp

theorem pair0 (u : unitInterval) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      ((u.val = t/4 ∧ (unitAction x₀ u : ℝ) = t/2) ∨
       (u.val = 1/4+t/4 ∧ (unitAction x₀ u : ℝ) = 1/2+t/4) ∨
       (u.val = 1/2+t/2 ∧ (unitAction x₀ u : ℝ) = 3/4+t/4)) := by
  obtain ⟨a,b,t,h,k,m,p,q⟩ := prefixPair 0 u
  rw [leaves_splitLeaf, leafAddr_def, alphabet] at m
  simp only [Fintype.card_fin, Nat.reduceSub, Nat.div_one, Nat.reduceAdd, vine,
    allRightTree_zero, leaves_leaf] at m
  change (a,b) ∈ [([0,0],[0]),([0,1],[1,0]),([1],[1,1])] at m
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
  refine ⟨t,h,k,?_⟩
  unfold x₀
  rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    norm_num [evalWord, adicLower_cons] at p q <;> first
    | left; constructor <;> linarith
    | right; left; constructor <;> linarith
    | right; right; constructor <;> linarith

theorem pair1 (u : unitInterval) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      ((u.val = t/2 ∧ (unitAction x₁ u : ℝ) = t/2) ∨
       (u.val = 1/2+t/8 ∧ (unitAction x₁ u : ℝ) = 1/2+t/4) ∨
       (u.val = 5/8+t/8 ∧ (unitAction x₁ u : ℝ) = 3/4+t/8) ∨
       (u.val = 3/4+t/4 ∧ (unitAction x₁ u : ℝ) = 7/8+t/8)) := by
  obtain ⟨a,b,t,h,k,m,p,q⟩ := prefixPair 1 u
  rw [leaves_splitLeaf, leafAddr_def, alphabet] at m
  simp only [Fintype.card_fin, Nat.reduceSub, Nat.div_one, Nat.reduceAdd, vine,
    allRightTree_zero, leaves_leaf] at m
  change (a,b) ∈ [([0],[0]),([1,0,0],[1,0]),([1,0,1],[1,1,0]),([1,1],[1,1,1])] at m
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
  refine ⟨t,h,k,?_⟩
  unfold x₁
  rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    norm_num [evalWord, adicLower_cons] at p q <;> first
    | left; constructor <;> linarith
    | right; left; constructor <;> linarith
    | right; right; left; constructor <;> linarith
    | right; right; right; constructor <;> linarith

end FReal
