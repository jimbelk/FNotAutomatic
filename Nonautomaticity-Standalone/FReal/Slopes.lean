import FReal.Generators

noncomputable section
namespace FReal
def Slope (g : F) (x : ℝ) (n : ℤ) : Prop :=
  ∃ b > x, ∀ y ∈ Set.Icc x b, act g y = act g x + (2:ℝ)^n * (y-x)

variable {g h : F} {x : ℝ} {m n : ℤ}
theorem Slope.unique (p : Slope g x m) (q : Slope g x n) : m = n := by
  obtain ⟨a,ha,p⟩ := p
  obtain ⟨b,hb,q⟩ := q
  let c := min a b
  have hc : x < c := lt_min ha hb
  have e := (p c ⟨hc.le,min_le_left _ _⟩).symm.trans (q c ⟨hc.le,min_le_right _ _⟩)
  exact (zpow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective
    (mul_right_cancel₀ (sub_ne_zero.mpr hc.ne') (add_left_cancel e))

theorem Slope.mul (p : Slope g (act h x) m) (q : Slope h x n) : Slope (g*h) x (m+n) := by
  obtain ⟨a,ha,p⟩ := p
  obtain ⟨b,hb,q⟩ := q
  have hc : x < act h⁻¹ a := by
    rw [← (act h).lt_iff_lt,act_cancel]
    exact ha
  refine ⟨min b (act h⁻¹ a),lt_min hb hc,?_⟩
  rintro y ⟨hy,hz⟩
  obtain ⟨u,v⟩ := le_min_iff.mp hz
  have w := (act h).monotone v
  rw [act_cancel] at w
  rw [act_mul,act_mul,p _ ⟨(act h).monotone hy,w⟩,q _ ⟨hy,u⟩,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  ring

theorem Slope.inv (p : Slope g x n) : Slope g⁻¹ (act g x) (-n) := by
  obtain ⟨b,hb,p⟩ := p
  refine ⟨act g b,(act g).strictMono hb,?_⟩
  intro y hy
  obtain ⟨z,rfl⟩ := (act g).surjective y
  rw [act_inv,act_inv,p z ⟨(act g).le_iff_le.mp hy.1,(act g).le_iff_le.mp hy.2⟩,zpow_neg,
    add_sub_cancel_left,inv_mul_cancel_left₀ (by positivity : (2:ℝ)^n ≠ 0)]
  ring

theorem slope_x₀ (x : ℝ) : Slope x₀ x 0 := by
  refine ⟨x+1,by linarith,fun y _ => ?_⟩
  rw [act_x₀,act_x₀,zpow_zero]; ring

theorem slope_x₁ (x : ℝ) : Slope x₁ x (if 0 ≤ x ∧ x < 1 then 1 else 0) := by
  by_cases a : x < 0
  · rw [ite_eq_right (fun h => a.not_ge h.1)]
    refine ⟨0,a,fun y hy => ?_⟩
    rw [act_x₁,act_x₁,X,X,zpow_zero,ite_eq_left hy.2,ite_eq_left a.le]; ring
  by_cases b : x < 1
  · rw [ite_eq_left (And.intro (le_of_not_gt a) b)]
    refine ⟨1,b,?_⟩
    rintro y ⟨u,v⟩
    rw [act_x₁,act_x₁,X,X,zpow_one]; split_ifs <;> linarith
  rw [ite_eq_right (fun h => b h.2)]
  refine ⟨x+1,by linarith,?_⟩
  rintro y ⟨u,v⟩
  rw [act_x₁,act_x₁,X,X,zpow_zero]; split_ifs <;> linarith

theorem slope_exists (g : F) (x : ℝ) : ∃ n, Slope g x n := by
  induction g using FReal.induction generalizing x with
  | a => exact ⟨_,slope_x₀ x⟩
  | b => exact ⟨_,slope_x₁ x⟩
  | e => exact ⟨0,x+1,by linarith,fun y _ => by rw [act_one,act_one,zpow_zero]; ring⟩
  | mul g h p q =>
    obtain ⟨m,a⟩ := p (act h x)
    obtain ⟨n,b⟩ := q x
    exact ⟨_,a.mul b⟩
  | inv g p =>
    obtain ⟨n,h⟩ := p (act g⁻¹ x)
    have a := h.inv
    rw [act_cancel] at a
    exact ⟨_,a⟩

def exponent (g : F) (x : ℝ) := (slope_exists g x).choose
theorem slope_spec (g : F) (x : ℝ) : Slope g x (exponent g x) := (slope_exists g x).choose_spec
theorem Slope.eq (p : Slope g x n) : exponent g x = n := (slope_spec g x).unique p
theorem exponent_mul (g h : F) (x : ℝ) :
    exponent (g*h) x = exponent g (act h x) + exponent h x :=
  ((slope_spec g _).mul (slope_spec h x)).eq
theorem exponent_inv (g : F) (x : ℝ) : exponent g⁻¹ x = -exponent g (act g⁻¹ x) := by
  have h := (slope_spec g (act g⁻¹ x)).inv.eq
  rw [act_cancel] at h
  exact h
@[simp] theorem exponent_x₀ (x : ℝ) : exponent x₀ x = 0 := (slope_x₀ x).eq
@[simp] theorem exponent_x₀_inv (x : ℝ) : exponent x₀⁻¹ x = 0 := by simp [exponent_inv]
@[simp] theorem exponent_x₁ (x : ℝ) :
    exponent x₁ x = if 0 ≤ x ∧ x < 1 then 1 else 0 := (slope_x₁ x).eq
@[simp] theorem exponent_x₁_inv (x : ℝ) :
    exponent x₁⁻¹ x = if 0 ≤ x ∧ x < 2 then -1 else 0 := by
  rw [exponent_inv,exponent_x₁,act_x₁_inv,Y]
  split_ifs <;> grind
end FReal
