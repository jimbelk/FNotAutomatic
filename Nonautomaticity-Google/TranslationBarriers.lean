import IntervalRestrictions

/-! Section 4. After the last central integer visit, a recurrent input
stays integral and outside the central interval. Monotonicity relative
to the image of zero locates each of the two barriers on its own side. -/
noncomputable section
namespace Automaticity.Line
open Set Filter FReal

variable {w : ℕ → S} {a c R : ℝ} {N : ℕ}

/-- A generator maps each sufficiently distant integer to an integer. -/
theorem tail_integral_step (s : S) {x : ℝ} (far : 2 ≤ |x|)
    (hx : ∃ m : ℤ, x = m) : ∃ k : ℤ, act s.val x = k := by
  obtain ⟨m,rfl⟩ := hx
  rcases le_total (m : ℝ) 0 with neg|pos
  · obtain ⟨z,tr⟩ := tail_letter (show Sign (-1) from Or.inr rfl) s
    rw [abs_of_nonpos neg] at far
    have e := tr (m:ℝ) (by linarith)
    exact ⟨m-z,by push_cast; linarith⟩
  · obtain ⟨z,tr⟩ := tail_letter (show Sign 1 from Or.inl rfl) s
    rw [abs_of_nonneg pos] at far
    have e := tr (m:ℝ) (by linarith)
    exact ⟨m+z,by push_cast; linarith⟩

theorem stays_outside (r : 2 ≤ R) (ha : a ∈ recurrentInputs w)
    (rare : a ∉ frequentInputs w {y | y ∈ Icc (-R) R ∧ Grid 0 y}) :
    ∀ᶠ i in atTop, R < |rayValue w a i| ∧ ∃ z : ℤ, rayValue w a i = z := by
  have final : ∀ᶠ i in atTop, (∃ z : ℤ, rayValue w a i = z) → R < |rayValue w a i| := by
    have stop : ¬ ∃ᶠ i in atTop, rayValue w a i ∈ {y | y ∈ Icc (-R) R ∧ Grid 0 y} :=
      fun visits => rare ⟨ha.1,visits⟩
    filter_upwards [not_frequently.mp stop] with i hi h
    obtain ⟨z,hz⟩ := h
    exact lt_of_not_ge fun le => hi ⟨abs_le.mp le,hz.symm ▸ grid_int z 0⟩
  obtain ⟨m,hm⟩ := eventually_atTop.mp final
  obtain ⟨n,hn,at_n⟩ := frequently_atTop.mp ha.2 m
  refine eventually_atTop.mpr ⟨n,?_⟩
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact ⟨hm n hn at_n,at_n⟩
  | succ i hi ih =>
    have next : ∃ z : ℤ, rayValue w a (i+1) = z := by
      rw [rayValue_succ]
      exact tail_integral_step (w i) (r.trans ih.1.le) ih.2
    exact ⟨hm _ (by omega) next,next⟩

theorem outer_barriers (seg : SegmentBounds w N) (fin : FiniteDyadicTrajectories w) :
    ∃ a c, a ∈ recurrentInputs w ∧ c ∈ recurrentInputs w ∧ a < 0 ∧ 0 < c ∧
      ∀ᶠ i in atTop, rayValue w a i < -2 ∧ 2 < rayValue w c i := by
  have zero : Dyadic 0 := by simpa using int_dyadic 0
  obtain ⟨M,hM⟩ := ((fin 0 zero).image abs).bddAbove
  let R : ℝ := max 3 M + 1
  have r : 2 ≤ R := by unfold R; linarith [le_max_left (3:ℝ) M]
  have center : ∀ i, |rayValue w 0 i| < R := by
    intro i
    have h : |rayValue w 0 i| ≤ M := hM ⟨_,mem_range_self i,rfl⟩
    unfold R
    linarith [le_max_right (3:ℝ) M]
  have small := scarce_inputs seg (finite_grid 0 (-R) R)
  obtain ⟨L,hL⟩ := small.bddBelow
  obtain ⟨U,hU⟩ := small.bddAbove
  obtain ⟨below,above⟩ := recurrentInputs_unbounded fin
  obtain ⟨a,ha,al⟩ := not_bddBelow_iff.mp below (min L 0)
  obtain ⟨c,hc,cu⟩ := not_bddAbove_iff.mp above (max U 0)
  obtain ⟨al',an⟩ := lt_min_iff.mp al
  obtain ⟨cu',cp⟩ := max_lt_iff.mp cu
  refine ⟨a,c,ha,hc,an,cp,?_⟩
  have left := stays_outside r ha (fun h => al'.not_ge (hL h))
  have right := stays_outside r hc (fun h => cu'.not_ge (hU h))
  filter_upwards [left,right] with i hi hj
  obtain ⟨lo,up⟩ := abs_lt.mp (center i)
  have l := rayValue_strictMono w i an
  have u := rayValue_strictMono w i cp
  constructor
  · by_contra! h
    exact hi.1.not_ge (abs_le.mpr ⟨by linarith, l.le.trans up.le⟩)
  · by_contra! h
    exact hj.1.not_ge (abs_le.mpr ⟨lo.le.trans u.le,by linarith⟩)

/-- A common starting time works on both closed exterior rays. -/
theorem exterior_translations (seg : SegmentBounds w N) (fin : FiniteDyadicTrajectories w) :
    ∃ (a c : ℝ) (n : ℕ), a ∈ recurrentInputs w ∧ c ∈ recurrentInputs w ∧ a < c ∧
      ∀ i ≥ n,
        (∀ x ≤ a, rayValue w x i = rayValue w x n + (rayValue w a i - rayValue w a n)) ∧
        (∀ x ≥ c, rayValue w x i = rayValue w x n + (rayValue w c i - rayValue w c n)) := by
  obtain ⟨a,c,ha,hc,an,cp,late⟩ := outer_barriers seg fin
  obtain ⟨n,hn⟩ := eventually_atTop.mp late
  refine ⟨a,c,n,ha,hc,an.trans cp,?_⟩
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    obtain ⟨lo,up⟩ := hn i hi
    constructor
    · intro x hx
      obtain ⟨z,tr⟩ := tail_letter (show Sign (-1) from Or.inr rfl) (w i)
      have h := (rayValue_strictMono w i).monotone hx
      have ex := tr (rayValue w x i) (by linarith)
      have ea := tr (rayValue w a i) (by linarith)
      rw [rayValue_succ,rayValue_succ w a]
      linarith [ih.1 x hx]
    · intro x hx
      obtain ⟨z,tr⟩ := tail_letter (show Sign 1 from Or.inl rfl) (w i)
      have h := (rayValue_strictMono w i).monotone hx
      have ex := tr (rayValue w x i) (by linarith)
      have ec := tr (rayValue w c i) (by linarith)
      rw [rayValue_succ,rayValue_succ w c]
      linarith [ih.2 x hx]

end Automaticity.Line
