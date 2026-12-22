import FReal.Action
import FReal.Affine

noncomputable section
namespace FReal

def action : F →* (ℝ ≃ₜ ℝ) where
  toFun g := (act g).toHomeomorph
  map_one' := Homeomorph.ext act_one
  map_mul' g h := Homeomorph.ext (act_mul g h)

def realGroup := action.range
def realEquiv : F ≃* ↥realGroup :=
  MulEquiv.ofBijective action.rangeRestrict
    ⟨fun _ _ h => act_ext fun x => congrArg (fun p : ℝ ≃ₜ ℝ => p x) (congrArg Subtype.val h),
      fun ⟨_,g,h⟩ => ⟨g,Subtype.ext h⟩⟩

def Letter (g : F) := g = x₀ ∨ g = x₀⁻¹ ∨ g = x₁ ∨ g = x₁⁻¹
variable {g h : F} {x : ℝ}

theorem Letter.inv (s : Letter g) : Letter g⁻¹ := by
  rcases s with rfl|rfl|rfl|rfl <;> simp [Letter]

theorem by_letters {P : F → Prop} (one : P 1) (letter : ∀ s, Letter s → P s)
    (mul : ∀ g h, P g → P h → P (g*h)) (g : F) : P g := by
  suffices P g ∧ P g⁻¹ from this.1
  refine FReal.induction (P := fun h => P h ∧ P h⁻¹)
    ⟨letter _ (by simp [Letter]),letter _ (by simp [Letter])⟩
    ⟨letter _ (by simp [Letter]),letter _ (by simp [Letter])⟩
    ⟨one,by simpa⟩ ?_ ?_ g
  · rintro a b ⟨p,q⟩ ⟨r,s⟩
    exact ⟨mul _ _ p r,by rw [mul_inv_rev]; exact mul _ _ s q⟩
  · rintro a ⟨p,q⟩
    exact ⟨q,by simpa⟩

theorem Letter.displacement (s : Letter g) (x : ℝ) : |act g x - x| ≤ 1 := by
  rw [abs_le]
  rcases s with rfl|rfl|rfl|rfl <;> simp only [act_x₀,act_x₀_inv,act_x₁,act_x₁_inv,X,Y] <;>
    (try split_ifs) <;> constructor <;> linarith

theorem Letter.on_unit (s : Letter g) (m : ℤ) :
    (∃ z : ℤ, ∀ x ∈ Set.Icc (m:ℝ) (m+1), act g x = x+z) ∨
    (∀ x ∈ Set.Icc (m:ℝ) (m+1), act g x = 2*x) ∨
    (∀ x ∈ Set.Icc (m:ℝ) (m+1), act g x = x/2) := by
  rcases s with rfl|rfl|rfl|rfl
  · exact .inl ⟨1,by simp⟩
  · exact .inl ⟨-1,by simp [sub_eq_add_neg]⟩
  · rcases lt_trichotomy m 0 with h|h|h
    · have hm : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      left; refine ⟨0,?_⟩; rintro x ⟨a,b⟩; rw [act_x₁,X]; split_ifs <;> push_cast <;> linarith
    · subst m; right; left; rintro x ⟨a,b⟩; rw [act_x₁,X]; norm_num at *; split_ifs <;> linarith
    · have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      left; refine ⟨1,?_⟩; rintro x ⟨a,b⟩; rw [act_x₁,X]; split_ifs <;> push_cast <;> linarith
  · by_cases h : m < 0
    · have hm : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      left; refine ⟨0,?_⟩; rintro x ⟨a,b⟩; rw [act_x₁_inv,Y]; split_ifs <;> push_cast <;> linarith
    by_cases k : m ≥ 2
    · have hm : (2:ℝ) ≤ m := by exact_mod_cast k
      left; refine ⟨-1,?_⟩; rintro x ⟨a,b⟩; rw [act_x₁_inv,Y]; split_ifs <;> push_cast <;> linarith
    have a : (0:ℝ) ≤ m := by exact_mod_cast (show 0 ≤ m by omega)
    have b : (m:ℝ) ≤ 1 := by exact_mod_cast (show m ≤ 1 by omega)
    right; right; rintro x ⟨c,d⟩; rw [act_x₁_inv,Y]; split_ifs <;> linarith

theorem Letter.affine (s : Letter g) (m : ℤ) : AffOn (act g) (Set.Icc (m:ℝ) (m+1)) := by
  rcases s.on_unit m with ⟨z,h⟩|h|h
  · exact ⟨1,z,one_pos,by simpa using h⟩
  · exact ⟨2,0,by norm_num,by simpa using h⟩
  · exact ⟨1/2,0,by norm_num,fun x hx => by rw [h x hx]; ring⟩

theorem Dyadic.act_mem (hx : Dyadic x) (g : F) : Dyadic (act g x) := by
  suffices ∀ y, Dyadic y → Dyadic (act g y) from this x hx
  refine by_letters (P := fun f => ∀ y, Dyadic y → Dyadic (act f y)) (by simp) ?_ ?_ g
  · intro s hs y hy
    have m : y ∈ Set.Icc (⌊y⌋:ℝ) (↑⌊y⌋+1) := ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩
    rcases hs.on_unit ⌊y⌋ with ⟨z,h⟩|h|h <;> rw [h y m]
    · exact hy.add (dyadic_int _)
    · exact hy.double
    · exact hy.half
  · intro a b ha hb y hy
    rw [act_mul]
    exact ha _ (hb _ hy)

theorem dyadic_iff (g : F) : Dyadic (act g x) ↔ Dyadic x :=
  ⟨fun h => by simpa using h.act_mem g⁻¹,fun h => h.act_mem g⟩

theorem Letter.depth_le (s : Letter g) (h : Dyadic x) : depth (act g x) ≤ depth x + 1 := by
  have m : x ∈ Set.Icc (⌊x⌋:ℝ) (↑⌊x⌋+1) := ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩
  rcases s.on_unit ⌊x⌋ with ⟨z,k⟩|k|k <;> rw [k x m]
  · rw [h.depth_translate]; omega
  · rw [h.depth_double]; omega
  · exact h.half.depth_le.mpr (grid_double.mp (by rw [show 2*(x/2)=x by ring]; exact h.grid))

theorem Letter.depth_bound (s : Letter g) (h : Dyadic x) :
    |(depth (act g x) : ℤ) - depth x| ≤ 1 := by
  have a := s.depth_le h
  have b := s.inv.depth_le (h.act_mem g)
  rw [act_inv] at b
  rw [abs_le]; omega

theorem depth_x₁ (h : Dyadic x) : depth (act x₁ x) =
    if 0 < x ∧ x < 1 then depth x - 1 else depth x := by
  have ht : depth (x+1) = depth x := by simpa using h.depth_translate 1
  rw [act_x₁,X]
  by_cases e : x = 1
  · rw [e] at ht ⊢
    norm_num
    rw [show (2:ℝ) = 1+1 by norm_num]
    exact ht
  by_cases p : x ≤ 0
  · rw [ite_eq_left p, ite_eq_right (fun k => p.not_gt k.1)]
  by_cases q : x ≤ 1
  · rw [ite_eq_right p, ite_eq_left q, ite_eq_left (And.intro (lt_of_not_ge p) (lt_of_le_of_ne q e))]
    exact h.depth_double
  rw [ite_eq_right p, ite_eq_right q, ite_eq_right (fun k => q k.2.le)]
  exact ht

theorem depth_x₁_inv (h : Dyadic x) : depth (act x₁⁻¹ x) =
    if 0 < x ∧ x < 2 then depth x + 1 else depth x := by
  have hy := h.act_mem x₁⁻¹
  have a := depth_x₁ hy
  rw [act_cancel] at a
  rw [act_x₁_inv,Y] at a hy ⊢
  by_cases k : 0 < x ∧ x < 2
  · have hp : 0 < depth (x/2) := by
      rw [ite_eq_right (by linarith : ¬ x ≤ 0), ite_eq_left (by linarith : x ≤ 2)] at hy
      apply Nat.pos_of_ne_zero
      intro he
      obtain ⟨z,hz⟩ := hy.depth_zero.mp he
      have u : (0:ℝ) < z := by linarith
      have v : (z:ℝ) < 1 := by linarith
      have : (0:ℤ) < z := by exact_mod_cast u
      have : z < 1 := by exact_mod_cast v
      omega
    rw [ite_eq_left k]
    rw [ite_eq_right (by linarith : ¬ x ≤ 0), ite_eq_left (by linarith : x ≤ 2)] at a ⊢
    rw [ite_eq_left (by constructor <;> linarith : 0 < x/2 ∧ x/2 < 1)] at a
    omega
  rw [ite_eq_right k]
  suffices ¬(0 < Y x ∧ Y x < 1) by
    change depth x = if 0 < Y x ∧ Y x < 1 then depth (Y x) - 1 else depth (Y x) at a
    rw [ite_eq_right this] at a
    exact a.symm
  unfold Y
  split_ifs <;> rintro ⟨u,v⟩ <;> apply k <;> constructor <;> linarith

end FReal
