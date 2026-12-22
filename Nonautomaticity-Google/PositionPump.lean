import RayTranslation

noncomputable section
namespace Automaticity.Line
open FReal Set

theorem position_pump {e x : ℝ} (s : Sign e) {w : Word} {c i j r k : ℕ} {l h : ℤ}
    (hl : 2 ≤ l) (lh : l < h)
    (o : Component (level e w x) w.length c l i k)
    (t : Component (level e w x) w.length c h j r) :
    ∃ a, Pump (signedCell e l) (ev (segment w i j)) (ev (segment w j r))
      (ev (segment w r k)) a := by
  obtain ⟨ij,rk⟩ := o.nested t lh
  have jr := t.before.trans t.after
  have kw := o.right
  have p : Translates e (ev (segment w i j)) l (h-l) := by
    have u := ray_segment (w := w) (x := x) (l := l) s ij.le (by omega)
      (fun a ia aj => hl.trans (o.inside a ia (by omega)))
      (fun a ia aj => by
        have := o.inside a ia (by omega)
        have := o.entry
        omega)
    rwa [t.entry,o.entry] at u
  have q : Translates e (ev (segment w j r)) l 0 := by
    have u := ray_segment (w := w) (x := x) (l := l) s jr (by omega)
      (fun a ja ar => hl.trans (lh.le.trans (t.inside a ja ar)))
      (fun a ja ar => by
        have := t.inside a ja ar
        have := t.entry
        omega)
    rwa [t.entry,t.exitHeight,sub_self] at u
  have f : Translates e (ev (segment w r k)) h (l-h) := by
    have u := ray_segment (w := w) (x := x) (l := h) s rk.le kw.le
      (fun a ra ak => hl.trans (o.inside a (by omega) ak))
      (fun a ra ak => by
        have := o.inside a (by omega) ak
        have := t.exitHeight
        omega)
    rwa [t.exitHeight,o.exitHeight] at u
  refine ⟨(h-l).toNat,translation_pump s (by omega) (by omega) p q ?_⟩
  rwa [show l+(h-l) = h by omega,neg_sub]

theorem signed_peak {w : Word} {x : ℝ} {c N : ℕ}
    (bad : max |x| |run (ev w) x| + (N : ℝ) + 4 < |pos w x c|) :
    ∃ e : ℝ, ∃ l : ℤ, Sign e ∧ 2 ≤ l ∧ level e w x 0 < l ∧
      level e w x w.length < l ∧ l + ↑N ≤ level e w x c := by
  obtain ⟨e,s,eq⟩ : ∃ e, Sign e ∧ e * pos w x c = |pos w x c| := by
    rcases le_total 0 (pos w x c) with h|h
    · exact ⟨1,Or.inl rfl,by rw [one_mul,abs_of_nonneg h]⟩
    · exact ⟨-1,Or.inr rfl,by rw [neg_one_mul,abs_of_nonpos h]⟩
  let m := max |x| |run (ev w) x|
  have a : |x| ≤ m := le_max_left _ _
  have b : |run (ev w) x| ≤ m := le_max_right _ _
  have f := Int.floor_le m
  have g := Int.lt_floor_add_one m
  have nn : 0 ≤ ⌊m⌋ := Int.floor_nonneg.mpr ((abs_nonneg _).trans a)
  refine ⟨e,⌊m⌋+3,s,by omega,?_,?_,?_⟩
  · rw [level,pos_zero,Int.floor_lt]
    push_cast
    linarith [s.abs x]
  · rw [level,pos_end,Int.floor_lt]
    push_cast
    linarith [s.abs (run (ev w) x)]
  · rw [level,eq,Int.le_floor]
    push_cast
    change m + (N:ℝ) + 4 < _ at bad
    linarith

end Automaticity.Line
