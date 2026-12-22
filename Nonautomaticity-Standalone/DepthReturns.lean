import RecurrentInputs

/-! Section 4. A minimum which is attained cofinally in a finite range
of depths gives a starting index for the finite-word tile theorem. -/
noncomputable section
namespace Automaticity.Line
open Set Filter FReal

theorem repeated_minimum {d : ℕ → ℕ} (f : (range d).Finite) :
    ∃ n, (∀ i ≥ n, d n ≤ d i) ∧ ∃ᶠ i in atTop, d i = d n := by
  classical
  have someValue : ∃ᶠ i in atTop, ∃ r ∈ range d, d i = r :=
    (Eventually.of_forall fun i => ⟨d i,mem_range_self i,rfl⟩).frequently
  obtain ⟨r,_,hr⟩ := f.frequently_exists.mp someValue
  have ex : ∃ k, ∃ᶠ i in atTop, d i = k := ⟨r,hr⟩
  let k := Nat.find ex
  have fk : ∃ᶠ i in atTop, d i = k := Nat.find_spec ex
  have low : ∀ᶠ i in atTop, ∀ j ∈ Iio k, d i ≠ j := by
    apply (finite_Iio k).eventually_all.mpr
    exact fun j hj => not_frequently.mp (Nat.find_min ex hj)
  obtain ⟨m,hm⟩ := eventually_atTop.mp low
  obtain ⟨n,hn,dn⟩ := frequently_atTop.mp fk m
  refine ⟨n,?_,by rwa [dn]⟩
  intro i hi
  rw [dn]
  exact le_of_not_gt fun h => hm i (hn.trans hi) _ h rfl

variable {w : ℕ → S} {t : ℝ} {n i : ℕ}

theorem depth_return_start (fin : FiniteDyadicTrajectories w)
    (ht : Dyadic t) (nr : t ∉ recurrentInputs w) :
    ∃ n, 0 < depth (rayValue w t n) ∧
      (∀ i ≥ n, depth (rayValue w t n) ≤ depth (rayValue w t i)) ∧
      ∃ᶠ i in atTop, depth (rayValue w t i) = depth (rayValue w t n) := by
  have fd : (range fun i => depth (rayValue w t i)).Finite := by
    apply ((fin t ht).image depth).subset
    rintro _ ⟨i,rfl⟩
    exact ⟨_,mem_range_self i,rfl⟩
  obtain ⟨m,lower,back⟩ := repeated_minimum fd
  refine ⟨m,Nat.pos_of_ne_zero ?_,lower,back⟩
  intro zero
  exact nr ⟨ht,back.mono fun j eq => (rayValue_dyadic w ht j).depth_zero.mp (eq.trans zero)⟩

theorem ray_vertex_at (w : ℕ → S) (h : n ≤ i) :
    vertex letter (rayPrefix w i) n = rayElement w n := by
  rw [vertex,take_rayPrefix w h]
  rfl

theorem ray_position_at (w : ℕ → S) (t : ℝ) (h : n ≤ i) :
    pos (rayPrefix w i) t n = rayValue w t n := by
  rw [pos,ray_vertex_at w h]
  rfl

theorem ray_tile (ht : Dyadic t) (m : ℤ)
    (start : rayValue w t n ∈ (unitCell m).inside)
    (lower : ∀ j ≥ n, depth (rayValue w t n) ≤ depth (rayValue w t j))
    (hi : n ≤ i) :
    ∃ J, Carries ((rayElement w n)⁻¹ * rayElement w i) (unitCell m) J ∧
      depth (rayValue w t i) = depth (rayValue w t n) + J.n := by
  have h := trajectory (rayPrefix w i) ht hi (by simp [rayPrefix]) m
    (by rwa [ray_position_at w t hi]) (by
      intro j hj hji
      rw [ray_position_at w t hi,ray_position_at w t hji]
      exact lower j hj)
  rw [ev,segment_val letter hi,ray_vertex_at w hi,ray_vertex_at w le_rfl,
    ray_position_at w t le_rfl,ray_position_at w t hi] at h
  exact h

theorem ray_transfer (w : ℕ → S) (t : ℝ) (n i : ℕ) :
    run ((rayElement w n)⁻¹ * rayElement w i) (rayValue w t n) = rayValue w t i := by
  rw [rayValue,run_mul,run_cancel]
  rfl

end Automaticity.Line
