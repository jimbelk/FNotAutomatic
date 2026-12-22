import EscapeDynamics

/-! Section 3, conversion of repeated visits to a finite trajectory.
The bounds on a return interval are recorded with their original constants. -/
noncomputable section
namespace Automaticity.Line
open Set Filter FReal

def FiniteTrajectory (x : Family G S) (t : ℝ) : Prop :=
  (range (pathPoint x t)).Finite

theorem take_rayPrefix (w : ℕ → S) {i j : ℕ} (h : i ≤ j) :
    (rayPrefix w j).take i = rayPrefix w i := by
  apply List.ext_getElem
  · simp [rayPrefix,min_eq_left h]
  · intro l hl hl'
    simp [rayPrefix]

theorem pathPoint_segment (x : Family G S) (t : ℝ) {a i b : ℕ}
    (hai : a ≤ i) (hib : i ≤ b) :
    pos ((rayPrefix (x 1) b).drop a) (pathPoint x t a) (i-a) = pathPoint x t i := by
  have p := pos_segment (rayPrefix (x 1) b) t hai
  unfold pos vertex at p
  rw [take_rayPrefix _ (hai.trans hib),take_rayPrefix _ hib] at p
  exact p

theorem pathPoint_excursion {x : Family G S} {N : ℕ}
    (seg : ∀ a b, Excursion N ((rayPrefix (x 1) b).drop a))
    {t : ℝ} (ht : Dyadic t) {a i b : ℕ} (hai : a ≤ i) (hib : i ≤ b) :
    depth (pathPoint x t i) ≤ max (depth (pathPoint x t a)) (depth (pathPoint x t b)) + N ∧
    |pathPoint x t i| ≤ max |pathPoint x t a| |pathPoint x t b| + (N:ℝ) + 4 := by
  have len : ((rayPrefix (x 1) b).drop a).length = b-a := by simp [rayPrefix]
  have e := pathPoint_segment x t (hai.trans hib) (le_refl b)
  rw [← len,pos_end] at e
  have p := seg a b _ (pathPoint_dyadic x ht a) (i-a)
    (by rw [len]; exact Nat.sub_le_sub_right hib a)
  rwa [pathPoint_segment x t hai hib,e] at p

variable {N : ℕ} {x : Family G S} {t y : ℝ}

theorem not_escapes_iff_frequent (ht : Dyadic t) :
    ¬ Escapes x t ↔ ∃ y, Dyadic y ∧ ∃ᶠ i in atTop, pathPoint x t i = y := by
  rw [escapes_iff ht]
  simp only [not_forall,exists_prop,Filter.Frequently,ne_eq]

theorem return_bounds (seg : ∀ a b, Excursion N ((rayPrefix (x 1) b).drop a))
    (ht : Dyadic t) (visits : ∃ᶠ i in atTop, pathPoint x t i = y) :
    ∀ᶠ i in atTop, depth (pathPoint x t i) ≤ depth y + N ∧
      |pathPoint x t i| ≤ |y| + (N:ℝ) + 4 := by
  obtain ⟨a,_,ha⟩ := frequently_atTop.mp visits 0
  filter_upwards [eventually_ge_atTop a] with i hi
  obtain ⟨b,hb,eq⟩ := frequently_atTop.mp visits i
  simpa only [ha,eq,max_self] using pathPoint_excursion seg ht hi hb

theorem finiteTrajectory_of_frequent
    (seg : ∀ a b, Excursion N ((rayPrefix (x 1) b).drop a))
    (ht : Dyadic t) (visits : ∃ᶠ i in atTop, pathPoint x t i = y) :
    FiniteTrajectory x t := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (return_bounds seg ht visits)
  let R := |y| + (N:ℝ) + 4
  apply (((finite_Iio m).image (pathPoint x t)).union
    (finite_grid (depth y + N) (-R) R)).subset
  rintro _ ⟨i,rfl⟩
  rcases lt_or_ge i m with hi|hi
  · exact Or.inl ⟨i,hi,rfl⟩
  · obtain ⟨hd,hp⟩ := hm i hi
    exact Or.inr ⟨abs_le.mp hp,(pathPoint_dyadic x ht i).depth_le.mp hd⟩

theorem finiteTrajectory_iff_not_escapes
    (seg : ∀ a b, Excursion N ((rayPrefix (x 1) b).drop a)) (ht : Dyadic t) :
    FiniteTrajectory x t ↔ ¬ Escapes x t := by
  constructor
  · intro f e
    obtain ⟨i,hi⟩ := (e _ f).exists
    exact hi ⟨i,rfl⟩
  · intro h
    obtain ⟨_,_,visits⟩ := (not_escapes_iff_frequent ht).mp h
    exact finiteTrajectory_of_frequent seg ht visits

end Automaticity.Line
