import CellSubdivision

/-! The iterated geometric subdivision and its affine symmetries.
The amenable group construction itself is left to A3. -/
noncomputable section
namespace Automaticity.Line
open FReal Set MulOpposite

def refineCells (C : Set Cell) : Set Cell := {J | ∃ I ∈ C, ∃ i : GapIndex, J = childCell I i}

def stageCells : ℕ → Set Cell
  | 0 => range unitCell
  | n+1 => refineCells (stageCells n)

def PairwiseCellInteriors (C : Set Cell) : Prop :=
  ∀ ⦃I J : Cell⦄, I ∈ C → J ∈ C → I ≠ J → Disjoint I.inside J.inside

theorem units_pairwise : PairwiseCellInteriors (range unitCell) := by
  intro I J hi hj hne
  obtain ⟨a,rfl⟩ := hi
  obtain ⟨b,rfl⟩ := hj
  have h : a ≠ b := fun e => hne (congrArg unitCell e)
  rw [Set.disjoint_left]
  intro x hx hy
  rw [unit_inside] at hx hy
  rcases lt_or_gt_of_ne h with h|h
  · have e : (a:ℝ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
    exact (not_lt_of_ge e) (hy.1.trans hx.2)
  · have e : (b:ℝ)+1 ≤ a := by exact_mod_cast (show b+1 ≤ a by omega)
    exact (not_lt_of_ge e) (hx.1.trans hy.2)

theorem refineCells_pairwise {C : Set Cell} (hp : PairwiseCellInteriors C) :
    PairwiseCellInteriors (refineCells C) := by
  intro I J hi hj hne
  obtain ⟨P,hP,i,rfl⟩ := hi
  obtain ⟨Q,hQ,j,rfl⟩ := hj
  by_cases e : P = Q
  · subst Q
    exact childCell_disjoint P (fun eq => hne (congrArg (childCell P) eq))
  · exact (hp hP hQ e).mono (childCell_inside_subset P i) (childCell_inside_subset Q j)

theorem stageCells_pairwise (n : ℕ) : PairwiseCellInteriors (stageCells n) := by
  induction n with
  | zero => exact units_pairwise
  | succ n ih => exact refineCells_pairwise ih

theorem stageCell_depth {n : ℕ} {I : Cell} (hI : I ∈ stageCells n) : 2*n ≤ I.n := by
  induction n generalizing I with
  | zero => omega
  | succ n ih =>
    obtain ⟨J,hJ,i,rfl⟩ := hI
    have h := ih hJ
    have h' := childCell_depth J i
    omega

/-- At each stage, an individual real point either has already been
exposed as a left endpoint or is inside a cell at the current stage.
The proof keeps earlier endpoints instead of requiring them to survive
as endpoints in every later subdivision. -/
theorem stage_exposure_or_interior (n : ℕ) (t : ℝ) :
    (∃ k ≤ n, ∃ I ∈ stageCells k, I.left = t) ∨ ∃ I ∈ stageCells n, t ∈ I.inside := by
  induction n with
  | zero =>
    let m : ℤ := ⌊t⌋
    have hI : unitCell m ∈ stageCells 0 := ⟨m,rfl⟩
    have l : (unitCell m).left ≤ t := by rw [unit_left]; exact Int.floor_le t
    have r : t < (unitCell m).right := by rw [unit_right]; exact Int.lt_floor_add_one t
    by_cases eq : (unitCell m).left = t
    · exact Or.inl ⟨0,le_rfl,unitCell m,hI,eq⟩
    · exact Or.inr ⟨unitCell m,hI,lt_of_le_of_ne l eq,r⟩
  | succ n ih =>
    rcases ih with ⟨k,hk,I,hI,eq⟩|⟨I,hI,ht⟩
    · exact Or.inl ⟨k,by omega,I,hI,eq⟩
    · obtain ⟨i,hl,hr⟩ := childCell_halfOpen_cover I ht
      have hJ : childCell I i ∈ stageCells (n+1) := ⟨I,hI,i,rfl⟩
      by_cases eq : (childCell I i).left = t
      · exact Or.inl ⟨n+1,le_rfl,_,hJ,eq⟩
      · exact Or.inr ⟨_,hJ,lt_of_le_of_ne hl eq,hr⟩

/-- Every dyadic is a left endpoint at some stage of the subdivision,
with a stage bound depending only on its depth. -/
theorem exists_stage_left {t : ℝ} (ht : Dyadic t) :
    ∃ n ≤ depth t, ∃ I ∈ stageCells n, I.left = t := by
  rcases stage_exposure_or_interior (depth t) t with h|⟨I,hI,hi⟩
  · exact h
  · have h := stageCell_depth hI
    have e := I.lt_depth hi ht
    omega

/-- The groups of all affine permutations of a given cell family, with
both directions included so that no surjectivity is assumed implicitly.
This is geometric infrastructure, not the amenable subgroup of A3. -/
def cellPreservers (C : Set Cell) : Subgroup G where
  carrier := {g | (∀ I ∈ C, ∃ J ∈ C, Carries g I J) ∧
    (∀ I ∈ C, ∃ J ∈ C, Carries g⁻¹ I J)}
  one_mem' := by
    constructor
    · intro I hI; exact ⟨I,hI,Carries.one I⟩
    · intro I hI; exact ⟨I,hI,by simpa using Carries.one I⟩
  mul_mem' := by
    intro g h hg hh
    constructor
    · intro I hI
      obtain ⟨J,hJ,p⟩ := hg.1 I hI
      obtain ⟨K,hK,q⟩ := hh.1 J hJ
      exact ⟨K,hK,p.mul q⟩
    · intro I hI
      obtain ⟨J,hJ,p⟩ := hh.2 I hI
      obtain ⟨K,hK,q⟩ := hg.2 J hJ
      exact ⟨K,hK,by simpa only [mul_inv_rev] using p.mul q⟩
  inv_mem' := by
    intro g hg
    exact ⟨hg.2,by simpa only [inv_inv] using hg.1⟩

theorem carries_of_mem_cellPreservers {C : Set Cell} {g : G} (hg : g ∈ cellPreservers C)
    {I : Cell} (hI : I ∈ C) : ∃ J ∈ C, Carries g I J := hg.1 I hI

/-- The old affine symmetries preserve the newly subdivided family. -/
theorem cellPreservers_refinement (C : Set Cell) : cellPreservers C ≤ cellPreservers (refineCells C) := by
  intro g hg
  constructor
  · intro I hI
    obtain ⟨P,hP,i,rfl⟩ := hI
    obtain ⟨Q,hQ,p⟩ := hg.1 P hP
    exact ⟨_,⟨Q,hQ,i,rfl⟩,carries_child p i⟩
  · intro I hI
    obtain ⟨P,hP,i,rfl⟩ := hI
    obtain ⟨Q,hQ,p⟩ := hg.2 P hP
    exact ⟨_,⟨Q,hQ,i,rfl⟩,carries_child p i⟩

theorem cellPreservers_stage_succ (n : ℕ) :
    cellPreservers (stageCells n) ≤ cellPreservers (stageCells (n+1)) :=
  cellPreservers_refinement _

/-- The new bumps also preserve the refined family. For another parent
the bump is the identity on the closed child; for its own parent it
shifts the gap index bijectively. -/
theorem bump_mem_refinement_preservers {C : Set Cell} (hp : PairwiseCellInteriors C)
    {I : Cell} (hI : I ∈ C) : op I.bump ∈ cellPreservers (refineCells C) := by
  constructor
  · intro J hJ
    obtain ⟨P,hP,i,rfl⟩ := hJ
    by_cases e : P = I
    · subst P
      exact ⟨_,⟨I,hI,i.next,rfl⟩,bump_carries_child_next I i⟩
    · exact ⟨_,⟨P,hP,i,rfl⟩,bump_carries_other_child (hp hI hP (fun eq => e eq.symm)) i⟩
  · intro J hJ
    obtain ⟨P,hP,i,rfl⟩ := hJ
    by_cases e : P = I
    · subst P
      exact ⟨_,⟨I,hI,i.prev,rfl⟩,bump_carries_child_prev I i⟩
    · exact ⟨_,⟨P,hP,i,rfl⟩,(bump_carries_other_child (hp hI hP (fun eq => e eq.symm)) i).inv⟩

theorem stage_bump_mem_preservers {n : ℕ} {I : Cell} (hI : I ∈ stageCells n) :
    op I.bump ∈ cellPreservers (stageCells (n+1)) :=
  bump_mem_refinement_preservers (stageCells_pairwise n) hI

theorem carries_unit_translation {g : G} (a : ℤ) (ht : ∀ t, run g t = t+a) (m : ℤ) :
    Carries g (unitCell m) (unitCell (m+a)) := by
  refine ⟨⟨1,a,one_pos,?_⟩,?_,?_⟩
  · intro x hx; rw [ht,one_mul]
  · rw [ht,unit_left,unit_left,Int.cast_add]
  · rw [ht,unit_right,unit_right,Int.cast_add]; ring

theorem shift_mem_stage_zero : op x₀ ∈ cellPreservers (stageCells 0) := by
  constructor
  · intro I hI
    obtain ⟨m,rfl⟩ := hI
    exact ⟨_,⟨m+1,rfl⟩,carries_unit_translation 1 (fun t => by simp [run]) m⟩
  · intro I hI
    obtain ⟨m,rfl⟩ := hI
    exact ⟨_,⟨m+(-1),rfl⟩,carries_unit_translation (-1) (fun t => by
      simp [run,sub_eq_add_neg]) m⟩

/-- The old affine permutation acts on the set of parent bumps by
conjugation. This is the normality interface for A3. -/
theorem stage_bump_conj {n : ℕ} {g : G} (hg : g ∈ cellPreservers (stageCells n))
    {I : Cell} (hI : I ∈ stageCells n) :
    ∃ J ∈ stageCells n, g⁻¹ * op I.bump * g = op J.bump := by
  obtain ⟨J,hJ,p⟩ := carries_of_mem_cellPreservers hg hI
  exact ⟨J,hJ,carries_bump_conj p⟩

theorem stage_bumps_commute {n : ℕ} {I J : Cell}
    (hI : I ∈ stageCells n) (hJ : J ∈ stageCells n) : Commute (op I.bump) (op J.bump) := by
  by_cases e : I = J
  · subst J; exact Commute.refl _
  · exact bump_commute_of_disjoint (stageCells_pairwise n hI hJ e)

/-- The geometric existence of a fixing bump of slope two at every dyadic.
A3 must place all these bumps in one amenable subgroup. -/
theorem exists_stage_fixer {t : ℝ} (ht : Dyadic t) :
    ∃ n ≤ depth t, ∃ I ∈ stageCells n, I.left = t ∧
      run (op I.bump) t = t ∧ exponent (unop (op I.bump)) t = 1 := by
  obtain ⟨n,hn,I,hI,eq⟩ := exists_stage_left ht
  refine ⟨n,hn,I,hI,eq,?_,?_⟩
  · rw [← eq]; exact bump_fixes_left I
  · rw [← eq]; exact bump_left_exponent I

end Automaticity.Line
