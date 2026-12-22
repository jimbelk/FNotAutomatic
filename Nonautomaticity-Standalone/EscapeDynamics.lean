import RayMatching

/-! Escape and the eventual value of the depth-and-slope cocycle.
The integer slices avoid any measurable choice of a stabilization time. -/
noncomputable section
namespace Automaticity.Line
open Set Filter FReal MulOpposite

def Escapes (x : Family G S) (t : ℝ) : Prop :=
  ∀ E : Set ℝ, E.Finite → ∀ᶠ i in atTop, pathPoint x t i ∉ E

def Stabilizes (x : Family G S) (t : ℝ) (z : ℤ) : Prop :=
  ∀ᶠ i in atTop, cocycle (pathVertex x i) t = z

def EscapeSlice (x : Family G S) (t : ℝ) (z : ℤ) : Prop :=
  Escapes x t ∧ Stabilizes x t z

variable {N : ℕ} {K : G → ℕ} {x : Family G S} {h : G} {t : ℝ} {z z' : ℤ}

theorem escapes_iff (ht : Dyadic t) :
    Escapes x t ↔ ∀ y : ℝ, Dyadic y → ∀ᶠ i in atTop, pathPoint x t i ≠ y := by
  constructor
  · intro e y _
    exact e {y} (finite_singleton y)
  · intro a E hE
    have b : ∀ᶠ i in atTop, ∀ y ∈ E, pathPoint x t i ≠ y := by
      apply hE.eventually_all.mpr
      intro y _
      by_cases hy : Dyadic y
      · exact a y hy
      · exact Eventually.of_forall fun i eq => hy (eq ▸ pathPoint_dyadic x ht i)
    filter_upwards [b] with i hi he
    exact hi _ he rfl

theorem Escapes.shift (e : Escapes x t)
    (hx : PathProperties letter (Excursion N) K x)
    (hy : PathProperties letter (Excursion N) K (Automaticity.shift h x))
    (fix : run h t = t) : Escapes (Automaticity.shift h x) t := by
  intro E hE
  have fin := Set.Finite.image2 (fun (δ : G) (y : ℝ) => run δ⁻¹ y)
    (wordBall_finite letter (K h)) hE
  filter_upwards [related_eventually_left hy (K h) (e _ fin)] with j hj
  obtain ⟨i,r⟩ := related_left hx h j
  obtain ⟨δ,hd,p⟩ := r.point fix
  intro he
  exact hj i r (mem_image2.mpr ⟨δ,hd,_,he,by rw [p,run_cancel]⟩)

theorem shift_escapes_iff (hx : PathProperties letter (Excursion N) K x)
    (hy : PathProperties letter (Excursion N) K (Automaticity.shift h x))
    (fix : run h t = t) :
    Escapes (Automaticity.shift h x) t ↔ Escapes x t := by
  refine ⟨fun e => ?_, fun e => e.shift hx hy fix⟩
  have hf : run h⁻¹ t = t := by simpa only [fix] using run_cancel h t
  have hback : PathProperties letter (Excursion N) K
      (Automaticity.shift h⁻¹ (Automaticity.shift h x)) := by
    rwa [shift_mul,mul_inv_cancel,shift_one]
  simpa only [shift_mul,mul_inv_cancel,shift_one] using e.shift hy hback hf

theorem Escapes.stabilizes (e : Escapes x t) (ht : Dyadic t) :
    ∃ z, Stabilizes x t z := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (e {0} (finite_singleton _))
  refine ⟨cocycle (pathVertex x m) t,eventually_atTop.mpr ⟨m,?_⟩⟩
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    have zero := cocycle_letter_zero (x 1 i) (pathPoint_dyadic x ht i) (hm i hi)
    unfold pathPoint at zero
    rw [pathVertex_succ,cocycle_mul,zero,add_zero,ih]

theorem Stabilizes.unique (a : Stabilizes x t z) (b : Stabilizes x t z') : z = z' := by
  obtain ⟨_,ha,hb⟩ := (Filter.Eventually.and a b).exists
  exact ha.symm.trans hb

theorem Related.cocycle_eq {i j k : ℕ} (r : Related x h k i j)
    (fix : run h t = t) (slope : exponent (unop h) t = 1) :
    ∃ δ, wordBall letter δ k ∧ cocycle (pathVertex (Automaticity.shift h x) j) t =
      -1 + cocycle (pathVertex x i) t + cocycle δ (pathPoint x t i) := by
  obtain ⟨δ,hd,e⟩ := r
  have he : pathVertex (Automaticity.shift h x) j = h⁻¹ * (pathVertex x i * δ) := by
    rw [← e,inv_mul_cancel_left]
  have hf : run h⁻¹ t = t := by simpa only [fix] using run_cancel h t
  refine ⟨δ,hd,?_⟩
  rw [he,cocycle_mul,cocycle_inv_of_fixer fix slope,hf,cocycle_mul,add_assoc]
  rfl

theorem Escapes.eventually_no_correction (e : Escapes x t) (ht : Dyadic t) (k : ℕ) :
    ∀ᶠ i in atTop, ∀ δ, wordBall letter δ k → cocycle δ (pathPoint x t i) = 0 := by
  filter_upwards [e _ (cocycle_finite_exception_set (wordBall_finite letter k))] with i hi δ hd
  by_contra hn
  exact hi ⟨pathPoint_dyadic x ht i,δ,hd,hn⟩

theorem EscapeSlice.shift (a : EscapeSlice x t z) (ht : Dyadic t)
    (hx : PathProperties letter (Excursion N) K x)
    (hy : PathProperties letter (Excursion N) K (Automaticity.shift h x))
    (fix : run h t = t) (slope : exponent (unop h) t = 1) :
    EscapeSlice (Automaticity.shift h x) t (z-1) := by
  refine ⟨a.1.shift hx hy fix,?_⟩
  have tail := Filter.Eventually.and a.2 (a.1.eventually_no_correction ht (K h))
  filter_upwards [related_eventually_left hy (K h) tail] with j hj
  obtain ⟨i,r⟩ := related_left hx h j
  obtain ⟨δ,hd,hc⟩ := r.cocycle_eq fix slope
  obtain ⟨hz,hδ⟩ := hj _ r
  rw [hc,hz,hδ δ hd]
  omega

theorem shift_escapeSlice_iff (ht : Dyadic t)
    (hx : PathProperties letter (Excursion N) K x)
    (hy : PathProperties letter (Excursion N) K (Automaticity.shift h x))
    (fix : run h t = t) (slope : exponent (unop h) t = 1) (z : ℤ) :
    EscapeSlice (Automaticity.shift h x) t (z-1) ↔ EscapeSlice x t z := by
  refine ⟨fun a => ?_, fun b => b.shift ht hx hy fix slope⟩
  have e := (shift_escapes_iff hx hy fix).mp a.1
  obtain ⟨w,hw⟩ := e.stabilizes ht
  have b : EscapeSlice x t w := ⟨e,hw⟩
  have eq := Stabilizes.unique (b.shift ht hx hy fix slope).2 a.2
  exact (show w = z by omega) ▸ b

end Automaticity.Line
