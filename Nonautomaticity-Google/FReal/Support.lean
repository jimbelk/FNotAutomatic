import FReal.Action

noncomputable section
namespace FReal
def support (g : F) := {x : ℝ | act g x ≠ x}
def Supported (g : F) (s : Set ℝ) := support g ⊆ s

variable {g h : F} {s : Set ℝ} {x : ℝ}
theorem Supported.fix (p : Supported g s) (hx : x ∉ s) : act g x = x :=
  by_contra fun k => hx (p k)

theorem support_stable (p : x ∈ support g) : act g x ∈ support g :=
  fun k => p ((act g).injective k)

theorem commute_disjoint (d : Disjoint (support g) (support h)) : Commute g h := by
  apply act_ext
  intro x
  rw [act_mul, act_mul]
  have dis := Set.disjoint_left.mp d
  by_cases a : act g x = x
  · rw [a]
    by_cases b : act h x = x
    · rw [b,a]
    exact Classical.byContradiction fun k => dis k (support_stable (g := h) b)
  · have b : act h x = x := Classical.byContradiction fun k => dis a k
    rw [b]
    exact (show act h (act g x) = act g x from
      Classical.byContradiction fun k => dis (support_stable (g := g) a) k).symm

theorem conj_apply (g h : F) (x : ℝ) :
    act (g*h*g⁻¹) (act g x) = act g (act h x) := by rw [act_mul, act_inv, act_mul]

theorem support_conj (g h : F) : support (g*h*g⁻¹) = act g '' support h := by
  ext x
  obtain ⟨y,rfl⟩ := (act g).surjective x
  simp only [Set.mem_image, (act g).injective.eq_iff, exists_eq_right]
  simp only [support, Set.mem_ofPred_eq, conj_apply, ne_eq, (act g).injective.eq_iff]

theorem moved (h : g ≠ 1) : ∃ x, act g x ≠ x := by
  by_contra! k
  exact h (act_ext fun x => (k x).trans (act_one x).symm)

theorem pow_ne_one (h : g ≠ 1) {n : ℕ} (hn : 0 < n) : g^n ≠ 1 := by
  obtain ⟨x,hx⟩ := moved h
  intro eq
  have p : act (g^n) x = x := by rw [eq,act_one]
  clear eq
  rcases lt_or_gt_of_ne hx with a|a
  · suffices act (g^n) x < x from this.ne p
    clear p
    induction n with
    | zero => omega
    | succ n ih =>
      rw [pow_succ',act_mul]
      by_cases k : n = 0
      · simpa [k] using a
      exact ((act g).strictMono (ih (by omega))).trans a
  · suffices x < act (g^n) x from this.ne' p
    clear p
    induction n with
    | zero => omega
    | succ n ih =>
      rw [pow_succ',act_mul]
      by_cases k : n = 0
      · simpa [k] using a
      exact a.trans ((act g).strictMono (ih (by omega)))

theorem tails (g : F) : ∃ a b : ℝ, ∃ m n : ℤ,
    (∀ x ≤ a, act g x = x+m) ∧ (∀ x ≥ b, act g x = x+n) := by
  induction g using FReal.induction with
  | a => exact ⟨0,0,1,1,by simp,by simp⟩
  | b =>
    refine ⟨0,1,0,1,?_,?_⟩ <;> intro x h <;> rw [act_x₁,X] <;>
      split_ifs <;> push_cast <;> linarith
  | e => exact ⟨0,0,0,0,by simp,by simp⟩
  | mul g h p q =>
    obtain ⟨a,b,m,n,l,r⟩ := p
    obtain ⟨c,d,i,j,u,v⟩ := q
    refine ⟨min c (a-i),max d (b-j),i+m,j+n,?_,?_⟩
    · intro x hx
      obtain ⟨s,t⟩ := le_min_iff.mp hx
      rw [act_mul,u x s,l _ (by linarith),Int.cast_add,add_assoc]
    · intro x hx
      obtain ⟨s,t⟩ := max_le_iff.mp hx
      rw [act_mul,v x s,r _ (by linarith),Int.cast_add,add_assoc]
  | inv g p =>
    obtain ⟨a,b,m,n,l,r⟩ := p
    refine ⟨a+m,b+n,-m,-n,?_,?_⟩ <;> intro x hx <;> apply (act g).injective <;>
      rw [act_cancel,Int.cast_neg]
    · rw [l _ (by linarith)]; ring
    · rw [r _ (by linarith)]; ring
end FReal
