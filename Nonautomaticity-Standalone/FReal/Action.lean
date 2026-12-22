import FReal.Coordinates
import FReal.Binary

noncomputable section
open ThompsonGroupVn PaperLib.Thompson.RealLine
namespace FReal

def X (t : ℝ) := if t ≤ 0 then t else if t ≤ 1 then 2*t else t+1
def Y (t : ℝ) := if t ≤ 0 then t else if t ≤ 2 then t/2 else t-1

theorem X_Y (t : ℝ) : X (Y t) = t := by
  unfold X Y
  split_ifs <;> linarith
theorem Y_X (t : ℝ) : Y (X t) = t := by
  unfold X Y
  split_ifs <;> linarith

def chart (x : ℝ) : unitInterval :=
  ⟨coord x, (coord_mem x).1.le, (coord_mem x).2.le⟩

theorem chart_inj : Function.Injective chart := fun _ _ h =>
  coord_strictMono.injective (congrArg Subtype.val h)

private theorem unit0 (u : unitInterval) : (unitAction x₀ u : ℝ) = intervalX₀ u := by
  obtain ⟨t,h,k,H⟩ := pair0 u
  unfold intervalX₀
  rcases H with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;> split_ifs <;> linarith

private def U (u : ℝ) := if u ≤ 1/2 then u else if u ≤ 5/8 then 2*u-1/2
  else if u ≤ 3/4 then u+1/8 else (u+1)/2

private theorem unit1 (u : unitInterval) : (unitAction x₁ u : ℝ) = U u := by
  obtain ⟨t,h,k,H⟩ := pair1 u
  unfold U
  rcases H with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;> split_ifs <;> linarith

private theorem c0 {x : ℝ} (h : 0 ≤ x) (k : x ≤ 1) : coord x = 1/2+x/4 := by
  rw [coord_cell (k := 0) (by simpa) (by simpa)]
  norm_num [knot]
  ring

private theorem c1 {x : ℝ} (h : 1 ≤ x) (k : x ≤ 2) : coord x = 3/4+(x-1)/8 := by
  rw [coord_cell (k := 1) (by simpa) (by norm_num; linarith)]
  norm_num [knot]
  ring

theorem chart0 (x : ℝ) : unitAction x₀ (chart x) = chart (x+1) := by
  apply Subtype.ext
  rw [unit0]
  exact (coord_add_one x).symm

theorem chart1 (x : ℝ) : unitAction x₁ (chart x) = chart (X x) := by
  apply Subtype.ext
  rw [unit1]
  change U (coord x) = coord (X x)
  unfold X U
  split
  next h =>
    have hx : x ≤ 0 := coord_strictMono.le_iff_le.mp
      (by linarith [c0 (x := 0) le_rfl (by norm_num)])
    rw [ite_eq_left hx]
  next h =>
    have hx : 0 < x := coord_strictMono.lt_iff_lt.mp
      (by linarith [c0 (x := 0) le_rfl (by norm_num)])
    rw [ite_eq_right hx.not_ge]
    by_cases k : x ≤ 1
    · rw [ite_eq_left k, c0 hx.le k]
      rcases le_total (2*x) 1 with a|a
      · rw [c0 (by linarith) a]
        split_ifs <;> linarith
      · rw [c1 a (by linarith)]
        split_ifs <;> linarith
    · rw [ite_eq_right k]
      have h₁ := coord_strictMono (lt_of_not_ge k)
      have h₂ := coord_add_one_right hx.le
      have h₃ := c0 (x := 1) (by norm_num) le_rfl
      split_ifs <;> linarith

theorem induction {P : F → Prop} (a : P x₀) (b : P x₁) (e : P 1)
    (mul : ∀ g h, P g → P h → P (g*h)) (inv : ∀ g, P g → P g⁻¹) (g : F) : P g := by
  have h : g ∈ Subgroup.closure ({x₀,x₁} : Set F) := by rw [generates]; trivial
  induction h using Subgroup.closure_induction with
  | mem y hy =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl|rfl
    · exact a
    · exact b
  | one => exact e
  | mul g h _ _ i j => exact mul g h i j
  | inv g _ i => exact inv g i

private def Represents (g : F) : Prop :=
  unitAction g 0 = 0 ∧ unitAction g 1 = 1 ∧
    ∃ f : ℝ ≃o ℝ, ∀ x, unitAction g (chart x) = chart (f x)

private theorem represents (g : F) : Represents g := by
  refine FReal.induction (P := Represents) ?_ ?_ ?_ ?_ ?_ g
  · refine ⟨Subtype.ext ?_, Subtype.ext ?_, OrderIso.addRight (1:ℝ), chart0⟩ <;>
      rw [unit0] <;> norm_num [intervalX₀]
  · have hm : StrictMono X := by
      intro x y h
      unfold X
      split_ifs <;> linarith
    refine ⟨Subtype.ext ?_, Subtype.ext ?_,
      hm.orderIsoOfSurjective X (fun t => ⟨Y t, X_Y t⟩), chart1⟩ <;>
      rw [unit1] <;> norm_num [U]
  · exact ⟨by simp, by simp, OrderIso.refl ℝ, by intro x; simp⟩
  · rintro g h ⟨a,b,f,p⟩ ⟨c,d,k,q⟩
    exact ⟨by simp [c,a], by simp [d,b], k.trans f, fun x => by simp [q,p]⟩
  · rintro g ⟨a,b,f,p⟩
    refine ⟨?_,?_,f.symm,fun x => ?_⟩ <;> apply (unitAction g).injective
    · simpa using a.symm
    · simpa using b.symm
    · simp [p]

def act (g : F) : ℝ ≃o ℝ := (represents g).2.2.choose

theorem intertwine (g : F) (x : ℝ) : unitAction g (chart x) = chart (act g x) :=
  (represents g).2.2.choose_spec x

@[simp] theorem act_one (x : ℝ) : act 1 x = x := chart_inj (by rw [← intertwine]; simp)
@[simp] theorem act_mul (g h : F) (x : ℝ) : act (g*h) x = act g (act h x) := by
  apply chart_inj
  rw [← intertwine, ← intertwine, ← intertwine, map_mul, Homeomorph.mul_apply]

@[simp] theorem act_inv (g : F) (x : ℝ) : act g⁻¹ (act g x) = x := by
  rw [← act_mul, inv_mul_cancel, act_one]
@[simp] theorem act_cancel (g : F) (x : ℝ) : act g (act g⁻¹ x) = x := by
  rw [← act_mul, mul_inv_cancel, act_one]

theorem act_ext {g h : F} (he : ∀ x, act g x = act h x) : g = h := by
  apply intervalHomeomorph_injective (n := 2) le_rfl
  apply Homeomorph.ext
  intro u
  change unitAction g u = unitAction h u
  rcases u.property.1.eq_or_lt with a|a
  · rw [show u = 0 from Subtype.ext a.symm, (represents g).1, (represents h).1]
  rcases u.property.2.eq_or_lt with b|b
  · rw [show u = 1 from Subtype.ext b, (represents g).2.1, (represents h).2.1]
  obtain ⟨x,hx⟩ := exists_coord (y := u.val) ⟨a,b⟩
  rw [show u = chart x from Subtype.ext hx.symm, intertwine, intertwine, he]

@[simp] theorem act_x₀ (x : ℝ) : act x₀ x = x+1 :=
  chart_inj ((intertwine _ _).symm.trans (chart0 x))
@[simp] theorem act_x₁ (x : ℝ) : act x₁ x = X x :=
  chart_inj ((intertwine _ _).symm.trans (chart1 x))
@[simp] theorem act_x₀_inv (x : ℝ) : act x₀⁻¹ x = x-1 := by
  apply (act x₀).injective
  rw [act_cancel, act_x₀, sub_add_cancel]
@[simp] theorem act_x₁_inv (x : ℝ) : act x₁⁻¹ x = Y x := by
  apply (act x₁).injective
  rw [act_cancel, act_x₁, X_Y]

end FReal
