import AmenableFixers

/-! Section 3, matching along the two rays. No choice of a monotone
matching or of a measurable matching function is needed. -/
noncomputable section
namespace Automaticity.Line
open Set Filter FReal
open Automaticity (shift)

def pathVertex (x : Family G S) (i : ℕ) : G := ev (rayPrefix (x 1) i)

def pathPoint (x : Family G S) (t : ℝ) (i : ℕ) : ℝ := run (pathVertex x i) t

theorem pathVertex_succ (x : Family G S) (i : ℕ) :
    pathVertex x (i+1) = pathVertex x i * letter (x 1 i) := by
  have e : rayPrefix (x 1) (i+1) = rayPrefix (x 1) i ++ [x 1 i] := by
    unfold rayPrefix
    rw [List.ofFn_succ',List.concat_eq_append]
    rfl
  unfold pathVertex
  rw [e,ev,val_append]
  exact congrArg _ (ev_single _)

theorem pathPoint_dyadic (x : Family G S) {t : ℝ} (ht : Dyadic t) (i : ℕ) :
    Dyadic (pathPoint x t i) := run_dyadic ht _

def Related (x : Family G S) (h : G) (k i j : ℕ) : Prop :=
  ∃ δ, wordBall letter δ k ∧ h * pathVertex (Automaticity.shift h x) j = pathVertex x i * δ

variable {N : ℕ} {K : G → ℕ} {x : Family G S} {h : G} {k i j : ℕ}

theorem related_right (hx : PathProperties letter (Excursion N) K x) (h : G) (i : ℕ) :
    ∃ j, Related x h (K h) i j := by
  obtain ⟨_,⟨_,⟨j,rfl⟩,rfl⟩,hb⟩ := (hx.2.2 h).1 (pathVertex x i) ⟨i,rfl⟩
  exact ⟨j,_,hb,(mul_inv_cancel_left _ _).symm⟩

theorem related_left (hx : PathProperties letter (Excursion N) K x) (h : G) (j : ℕ) :
    ∃ i, Related x h (K h) i j := by
  obtain ⟨_,⟨i,rfl⟩,hb⟩ := (hx.2.2 h).2 (h * pathVertex (Automaticity.shift h x) j)
    ⟨_,⟨j,rfl⟩,rfl⟩
  have hd := wordBall_symm letter flipLetter flip_value _ _ hb
  rw [mul_inv_rev,inv_inv] at hd
  exact ⟨i,_,hd,(mul_inv_cancel_left _ _).symm⟩

theorem Related.reverse (r : Related x h k i j) :
    Related (Automaticity.shift h x) h⁻¹ k j i := by
  obtain ⟨δ,hd,e⟩ := r
  refine ⟨δ⁻¹,wordBall_symm letter flipLetter flip_value _ _ hd,?_⟩
  rw [shift_mul,mul_inv_cancel,shift_one]
  have z : pathVertex x i = h * pathVertex (Automaticity.shift h x) j * δ⁻¹ := by
    rw [e,mul_inv_cancel_right]
  rw [z,mul_assoc,inv_mul_cancel_left]

/-- Every sufficiently late index on the shifted side has only late partners. -/
theorem related_eventually_left
    (hy : PathProperties letter (Excursion N) K (Automaticity.shift h x))
    (k : ℕ) {P : ℕ → Prop} (hp : ∀ᶠ i in atTop, P i) :
    ∀ᶠ j in atTop, ∀ i, Related x h k i j → P i := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp hp
  have fin := Set.Finite.image2 (fun (i : ℕ) (δ : G) => h⁻¹ * (pathVertex x i * δ))
    (finite_Iio m) (wordBall_finite letter k)
  filter_upwards [hy.1 _ fin] with j hj
  rintro i ⟨δ,hd,e⟩
  apply hm
  by_contra! hi
  exact hj (mem_image2.mpr ⟨i,hi,δ,hd,by rw [← e,inv_mul_cancel_left]; rfl⟩)

/-- The converse uses the inverse shift and the same radius. -/
theorem related_eventually_right (hx : PathProperties letter (Excursion N) K x)
    (h : G) (k : ℕ) {P : ℕ → Prop} (hp : ∀ᶠ j in atTop, P j) :
    ∀ᶠ i in atTop, ∀ j, Related x h k i j → P j := by
  have hz : PathProperties letter (Excursion N) K
      (Automaticity.shift h⁻¹ (Automaticity.shift h x)) := by
    rwa [shift_mul,mul_inv_cancel,shift_one]
  filter_upwards [related_eventually_left hz k hp] with i hi j r
  exact hi j r.reverse

theorem Related.point {t : ℝ} (r : Related x h k i j) (fix : run h t = t) :
    ∃ δ, wordBall letter δ k ∧ pathPoint (Automaticity.shift h x) t j =
      run δ (pathPoint x t i) := by
  obtain ⟨δ,hd,e⟩ := r
  have z := congrArg (fun g => run g t) e
  simp only [run_mul,fix] at z
  exact ⟨δ,hd,z⟩

end Automaticity.Line
