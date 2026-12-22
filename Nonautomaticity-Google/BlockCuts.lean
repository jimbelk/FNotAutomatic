import WordBalls
import Pumping

/-! Locating a comparison partner near a boundary of the pumped blocks. -/
namespace Automaticity
variable {A G : Type} [Group G] (v : A → G)

theorem vertex_append_left (u w : List A) {i : ℕ} (le : i ≤ u.length) :
    vertex v (u ++ w) i = vertex v u i := by
  simp [vertex,List.take_append_of_le_length le]

theorem vertex_append_right (u w : List A) {i : ℕ} (le : u.length ≤ i) :
    vertex v (u ++ w) i = val v u * vertex v w (i-u.length) := by
  unfold vertex
  rw [List.take_append, List.take_of_length_le le,val_append]

theorem prefix_boundary (u w : List A) : val v u ∈ prefixSet v (u ++ w) := by
  refine ⟨u.length,by simp,?_⟩
  rw [vertex_append_left v u w le_rfl]
  simp [vertex]

/-- Prefixes of an appended word split at its boundary. -/
theorem cut_append {u w : List A} {g : G} (h : g ∈ prefixSet v (u ++ w)) :
    g ∈ prefixSet v u ∨ ∃ f ∈ prefixSet v w, g = val v u * f := by
  obtain ⟨i,hi,rfl⟩ := h
  rcases le_total i u.length with le|le
  · exact Or.inl ⟨i,le,(vertex_append_left v u w le).symm⟩
  · rw [List.length_append] at hi
    exact Or.inr ⟨_,⟨i-u.length,by omega,rfl⟩,vertex_append_right v u w le⟩

theorem cut_ball {g : G} {w : List A} (h : g ∈ prefixSet v w) : wordBall v g w.length := by
  obtain ⟨i,hi,rfl⟩ := h
  exact ⟨w.take i,by simp,rfl⟩

theorem cut_repeat {g : G} {u : List A} {n : ℕ} (h : g ∈ prefixSet v (copies u n)) :
    ∃ j ≤ n, ∃ t, wordBall v t u.length ∧ g = val v (copies u j) * t := by
  induction n with
  | zero =>
    obtain ⟨i,hi,rfl⟩ := h
    exact ⟨0,le_rfl,1,⟨[],Nat.zero_le _,rfl⟩,by simp [copies,vertex]⟩
  | succ n ih =>
    rw [copies] at h
    rcases cut_append v h with z|⟨t,ht,rfl⟩
    · obtain ⟨j,hj,t,b,e⟩ := ih z
      exact ⟨j,by omega,t,b,e⟩
    · exact ⟨n,by omega,t,cut_ball v ht,rfl⟩

def Boundary (u b w : List A) (n : ℕ) (g : G) :=
  (∃ j ≤ n, g = val v (copies u j)) ∨
  (∃ j ≤ n, g = val v (copies u n) * val v b * val v (copies w j))

def overhead (a u b w z : List A) := a.length + u.length + b.length + w.length + z.length

theorem cut_pumped (ι : A → A) (hiInv : ∀ s, v (ι s) = (v s)⁻¹) {a u b w z : List A} {n : ℕ} {g : G}
    (h : g ∈ prefixSet v (a ++ copies u n ++ b ++ copies w n ++ z)) :
    ∃ c t, Boundary v u b w n c ∧ wordBall v t (overhead a u b w z) ∧
      g = val v a * c * t := by
  unfold overhead
  rcases cut_append v h with h|⟨t,ht,rfl⟩
  case inr =>
    refine ⟨_,t,Or.inr ⟨n,le_rfl,rfl⟩,wordBall_mono v (cut_ball v ht) (by omega),?_⟩
    simp only [val_append,mul_assoc]
  rcases cut_append v h with h|⟨f,hf,rfl⟩
  case inr =>
    obtain ⟨j,hj,t,bt,rfl⟩ := cut_repeat v hf
    refine ⟨_,t,Or.inr ⟨j,hj,rfl⟩,wordBall_mono v bt (by omega),?_⟩
    simp only [val_append,mul_assoc]
  rcases cut_append v h with h|⟨t,ht,rfl⟩
  case inr =>
    refine ⟨_,t,Or.inl ⟨n,le_rfl,rfl⟩,wordBall_mono v (cut_ball v ht) (by omega),?_⟩
    rw [val_append]
  rcases cut_append v h with h|⟨f,hf,rfl⟩
  · refine ⟨_,(val v a)⁻¹ * g,Or.inl ⟨0,Nat.zero_le _,rfl⟩,?_,?_⟩
    · obtain ⟨i,hi,rfl⟩ := h
      have t : val v a = vertex v a i * val v (a.drop i) := by
        rw [vertex,← val_append,List.take_append_drop]
      rw [t,mul_inv_rev, mul_assoc, inv_mul_cancel,mul_one]
      -- An inverse suffix is bounded when letters admit inverses.
      apply wordBall_symm v ι hiInv
      exact ⟨a.drop i,by rw [List.length_drop]; omega,rfl⟩
    · simp [copies]
  · obtain ⟨j,hj,t,bt,rfl⟩ := cut_repeat v hf
    exact ⟨_,t,Or.inl ⟨j,hj,rfl⟩,wordBall_mono v bt (by omega),(mul_assoc _ _ _).symm⟩

end Automaticity
