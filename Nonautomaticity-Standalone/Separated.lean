import LineWords

/-! Simultaneously choosing disjoint cells, including for repeated intervals. -/
noncomputable section
namespace Automaticity.Line
open FReal Set

theorem small_radius (t : Finset ℝ) (x : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ y ∈ t, y ≠ x → 3*d ≤ |x-y| := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert y t _ ih =>
    obtain ⟨d,hd,h⟩ := ih
    by_cases e : y = x
    · subst y
      exact ⟨d,hd,by simpa using h⟩
    · have p := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm e))
      refine ⟨min d (|x-y|/3),lt_min hd (by linarith),?_⟩
      intro z hz ne
      rcases Finset.mem_insert.mp hz with rfl|mem
      · linarith [min_le_right d (|x-z|/3)]
      · linarith [min_le_left d (|x-y|/3),h z mem ne]

theorem fresh_point (t : Finset ℝ) {a b : ℝ} (lt : a < b) :
    ∃ x ∈ Ioo a b, x ∉ t := by
  obtain ⟨d,p,h⟩ := small_radius t a
  obtain ⟨x,l,r⟩ := exists_between (lt_min lt (show a < a+d by linarith))
  obtain ⟨u,v⟩ := lt_min_iff.mp r
  refine ⟨x,⟨l,u⟩,?_⟩
  intro mem
  have k := h x mem l.ne'
  rw [abs_of_neg (sub_neg.mpr l)] at k
  linarith

variable {ι : Type} (l r : ι → ℝ)

theorem choose_points (lt : ∀ i, l i < r i) (t : Finset ι) :
    ∃ x : ι → ℝ, (∀ i ∈ t, x i ∈ Ioo (l i) (r i)) ∧ InjOn x (t : Set ι) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | @insert i t hi ih =>
    obtain ⟨x,mem,inj⟩ := ih
    obtain ⟨z,hz,fresh⟩ := fresh_point (t.image x) (lt i)
    let y := Function.update x i z
    have yi : y i = z := by simp [y]
    have old (j : ι) (hj : j ∈ t) : y j = x j := by
      have ne : j ≠ i := by rintro rfl; contradiction
      simp [y,ne]
    refine ⟨y,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with e|h
      · rwa [e,yi]
      · rw [old _ h]
        exact mem _ h
    · intro j hj k hk eq
      rcases Finset.mem_insert.mp hj with e|a <;> rcases Finset.mem_insert.mp hk with f|b
      · exact e.trans f.symm
      · rw [e,yi,old _ b] at eq
        exact False.elim (fresh (Finset.mem_image.mpr ⟨k,b,eq.symm⟩))
      · rw [f,yi,old _ a] at eq
        exact False.elim (fresh (Finset.mem_image.mpr ⟨j,a,eq⟩))
      · rw [old _ a,old _ b] at eq
        exact inj a b eq

theorem disjoint_cells [Fintype ι] (lt : ∀ i, l i < r i) :
    ∃ C : ι → Cell, (∀ i, (C i).inside ⊆ Ioo (l i) (r i)) ∧
      ∀ i j, i ≠ j → Disjoint (C i).inside (C j).inside := by
  classical
  obtain ⟨x,mem,inj⟩ := choose_points l r lt Finset.univ
  choose d pos sep using fun i => small_radius (Finset.univ.image x) (x i)
  have gap (i : ι) : max (l i) (x i - d i) < min (r i) (x i + d i) := by
    have h := mem i (Finset.mem_univ _)
    exact lt_trans (max_lt h.1 (by linarith [pos i])) (lt_min h.2 (by linarith [pos i]))
  choose C a b using fun i => Cell.within (gap i)
  refine ⟨C,?_,?_⟩
  · intro i z hz
    exact ⟨((max_lt_iff.mp (a i)).1.trans hz.1),hz.2.trans (lt_min_iff.mp (b i)).1⟩
  · intro i j ne
    rw [Set.disjoint_left]
    intro z hi hj
    have neq : x i ≠ x j := fun eq => ne (inj (Finset.mem_univ _) (Finset.mem_univ _) eq)
    have pi := sep i (x j) (Finset.mem_image_of_mem _ (Finset.mem_univ j)) neq.symm
    have pj := sep j (x i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) neq
    rw [abs_sub_comm] at pj
    have il := (max_lt_iff.mp (a i)).2.trans hi.1
    have ir := hi.2.trans (lt_min_iff.mp (b i)).2
    have jl := (max_lt_iff.mp (a j)).2.trans hj.1
    have jr := hj.2.trans (lt_min_iff.mp (b j)).2
    rcases le_total (x i) (x j) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at pi pj
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at pi pj
      linarith
end Automaticity.Line
