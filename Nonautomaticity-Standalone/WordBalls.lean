import ReversePaths
import Mathlib.Data.Set.Finite.List

namespace Automaticity
variable {A G : Type} [Group G] (v : A → G)

/-- Membership in the closed word ball, expressed by a spelling. -/
def wordBall (g : G) (k : ℕ) := ∃ w : List A, w.length ≤ k ∧ val v w = g

theorem wordBall_finite [Finite A] (k : ℕ) : {g | wordBall v g k}.Finite := by
  apply ((List.finite_length_le A k).image (val v)).subset
  rintro g ⟨w,h,e⟩
  exact ⟨w,h,e⟩

theorem wordBall_symm (ι : A → A) (hi : ∀ a, v (ι a) = (v a)⁻¹)
    (g : G) (k : ℕ) (h : wordBall v g k) : wordBall v g⁻¹ k := by
  obtain ⟨w,hw,rfl⟩ := h
  exact ⟨invWord ι w, by rw [inv_length]; exact hw, val_invWord v ι hi w⟩

theorem wordBall_mono {g : G} {k n : ℕ} (h : wordBall v g k) (le : k ≤ n) :
    wordBall v g n := by
  obtain ⟨w,hw,e⟩ := h
  exact ⟨w,hw.trans le,e⟩

theorem wordBall_mul {g h : G} {k n : ℕ} (p : wordBall v g k) (q : wordBall v h n) :
    wordBall v (g*h) (k+n) := by
  obtain ⟨u,hu,rfl⟩ := p
  obtain ⟨w,hw,rfl⟩ := q
  exact ⟨u ++ w, by simpa using Nat.add_le_add hu hw, val_append v _ _⟩

def prefixSet (w : List A) : Set G := {g | ∃ i ≤ w.length, vertex v w i = g}

def directedBound (U V : Set G) (k : ℕ) :=
  ∀ g ∈ U, ∃ h ∈ V, wordBall v (g⁻¹ * h) k

def hausdorffLE (U V : Set G) (k : ℕ) :=
  directedBound v U V k ∧ directedBound v V U k

theorem tracks_iff (u w : List A) (k : ℕ) :
    Tracks v (wordBall v) u w k ↔ directedBound v (prefixSet v u) (prefixSet v w) k := by
  constructor
  · rintro ht _ ⟨i,hi,rfl⟩
    obtain ⟨j,hj,b⟩ := ht i hi
    exact ⟨_,⟨j,hj,rfl⟩,b⟩
  · intro h i hi
    obtain ⟨_,⟨j,hj,rfl⟩,b⟩ := h _ ⟨i,hi,rfl⟩
    exact ⟨j,hj,b⟩

theorem directed_trans {U V W : Set G} {k n : ℕ}
    (p : directedBound v U V k) (q : directedBound v V W n) :
    directedBound v U W (k+n) := by
  intro g hg
  obtain ⟨h,hh,b⟩ := p g hg
  obtain ⟨z,hz,c⟩ := q h hh
  exact ⟨z,hz,by simpa [mul_assoc] using wordBall_mul v b c⟩

theorem hausdorff_triangle {U V W : Set G} {k n : ℕ}
    (p : hausdorffLE v U V k) (q : hausdorffLE v V W n) :
    hausdorffLE v U W (k+n) :=
  ⟨directed_trans v p.1 q.1, by rw [Nat.add_comm]; exact directed_trans v q.2 p.2⟩
end Automaticity
