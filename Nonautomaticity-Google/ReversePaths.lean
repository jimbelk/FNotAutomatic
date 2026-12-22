import Words

namespace Automaticity
variable {A G Q : Type} [Group G] (v : A → G)

def rayPrefix (x : ℕ → A) (i : ℕ) : List A := List.ofFn fun j : Fin i => x j.val

def pad (a : A) (w : List A) (i : ℕ) := w[i]?.getD a

theorem rayPrefix_pad (a : A) (w : List A) {i : ℕ} (hi : i ≤ w.length) :
    rayPrefix (pad a w) i = w.take i := by
  apply List.ext_getElem
  · simp [rayPrefix, Nat.min_eq_left hi]
  · intro j hj hj'
    have ji : j < i := by simpa [rayPrefix] using hj
    simp [rayPrefix, pad, List.getElem?_eq_getElem (ji.trans_le hi)]

theorem rayPrefix_eq {x z : ℕ → A} {n i : ℕ} (h : ∀ j < n, z j = x j) (hi : i ≤ n) :
    rayPrefix z i = rayPrefix x i := by
  unfold rayPrefix
  congr 1
  funext j
  exact h _ (j.isLt.trans_le hi)

variable (ι : A → A) (hi : ∀ a, v (ι a) = (v a)⁻¹)

@[simp] theorem inv_length (w : List A) : (invWord ι w).length = w.length := by
  simp [invWord]

theorem inv_take (w : List A) (i : ℕ) :
    (invWord ι w).take i = invWord ι (w.drop (w.length-i)) := by
  simp [invWord, List.take_reverse]

include hi in
theorem reverse_vertex (w : List A) (i : ℕ) :
    val v w * vertex v (invWord ι w) i = vertex v w (w.length-i) := by
  unfold vertex
  rw [inv_take, val_invWord v ι hi]
  apply mul_inv_eq_iff_eq_mul.mpr
  rw [← val_append, List.take_append_drop]

include hi in
theorem reverse_departure (M : DFA A Q) [Fintype Q] (hn : Normal v M.accepts)
    {S : Set G} (hs : S.Finite) :
    ∃ D : ℕ, ∀ w ∈ M.accepts, ∀ i ≤ w.length,
      vertex v (invWord ι w) i ∈ S → i ≤ D := by
  obtain ⟨D,hd⟩ := departure v M hn (hs.image fun g => g⁻¹)
  refine ⟨D, ?_⟩
  intro w hw i iw h
  have h' := hd (w.take (w.length-i)) (w.drop (w.length-i)) []
    (by simpa using hw) ⟨_,h,by simp only [vertex, inv_take, val_invWord v ι hi, inv_inv]⟩
  rw [List.length_drop] at h'
  omega

include hi in
theorem reverse_tracks {B : G → ℕ → Prop} {k : ℕ} {u w : List A}
    (ht : Tracks v B u w k) {i : ℕ} (_iu : i ≤ u.length) :
    ∃ j ≤ w.length, B ((vertex v (invWord ι u) i)⁻¹ *
      ((val v u)⁻¹ * val v w) * vertex v (invWord ι w) j) k := by
  obtain ⟨b,hb,he⟩ := ht (u.length-i) (Nat.sub_le _ _)
  refine ⟨w.length-b, Nat.sub_le _ _, ?_⟩
  have e := reverse_vertex v ι hi w (w.length-b)
  rw [show w.length - (w.length-b) = b by omega] at e
  rw [← reverse_vertex v ι hi u i, ← e, mul_inv_rev] at he
  simpa only [mul_assoc] using he

/-- Departure stated using the two vertices of an arbitrary forward segment. -/
theorem segment_departure (M : DFA A Q) [Fintype Q] (hn : Normal v M.accepts)
    {S : Set G} (hs : S.Finite) :
    ∃ D : ℕ, ∀ w ∈ M.accepts, ∀ i j, i ≤ j → j ≤ w.length →
      (vertex v w i)⁻¹ * vertex v w j ∈ S → j-i ≤ D := by
  obtain ⟨D,hd⟩ := departure v M hn hs
  refine ⟨D, ?_⟩
  intro w hw i j ij jw h
  have e := hd (w.take i) (segment w i j) (w.drop j)
    (by rwa [split ij, List.take_append_drop]) (by rwa [segment_val v ij])
  simp only [segment, List.length_take, List.length_drop] at e
  omega
end Automaticity

