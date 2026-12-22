import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Range

/-! The two cuts at each integer level around a high point.
Signed positions can be floored before applying the theorem. -/
namespace Automaticity

structure Component (y : ℕ → ℤ) (m c : ℕ) (l : ℤ) (i k : ℕ) : Prop where
  left : 0 < i
  before : i ≤ c
  after : c ≤ k
  right : k < m
  entry : y i = l
  exitHeight : y k = l
  inside : ∀ j, i ≤ j → j ≤ k → l ≤ y j
  prev : y (i-1) < l
  next : y (k+1) < l

variable {y : ℕ → ℤ} {m c : ℕ} {l h : ℤ}

theorem component_exists (step : ∀ j < m, y (j+1) ≤ y j + 1 ∧ y j ≤ y (j+1) + 1)
    (hc : c ≤ m) (h0 : y 0 < l) (hm : y m < l) (peak : l ≤ y c) :
    ∃ i k, Component y m c l i k := by
  let L := (Finset.range (c+1)).filter fun j => y j < l
  let R := (Finset.range (m+1)).filter fun j => c ≤ j ∧ y j < l
  have hl : L.Nonempty := ⟨0, by simp [L, h0]⟩
  have hr : R.Nonempty := ⟨m, by simp [R, hc, hm]⟩
  let a := L.max' hl
  let b := R.min' hr
  have ha : a < c+1 ∧ y a < l := by
    simpa [L, a] using L.max'_mem hl
  have hb : b < m+1 ∧ c ≤ b ∧ y b < l := by
    simpa [R, b] using R.min'_mem hr
  have ac : a < c := by
    have : a ≠ c := fun e => (not_lt_of_ge peak) (e ▸ ha.2)
    omega
  have cb : c < b := by
    have : b ≠ c := fun e => (not_lt_of_ge peak) (e ▸ hb.2.2)
    omega
  have mid : ∀ j, a+1 ≤ j → j ≤ b-1 → l ≤ y j := by
    intro j u v
    by_contra! bad
    by_cases jc : j ≤ c
    · have : j ≤ a := Finset.le_max' L j (by simp [L, bad]; omega)
      omega
    · have : b ≤ j := Finset.min'_le R j (by
        simp only [R, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by omega, bad⟩)
      omega
  refine ⟨a+1, b-1, by omega, by omega, by omega, by omega, ?_, ?_, mid,
    by simpa using ha.2, by simpa [Nat.sub_add_cancel (show 1 ≤ b by omega)] using hb.2.2⟩
  · have := mid (a+1) le_rfl (by omega)
    have := (step a (by omega)).1
    omega
  · have := mid (b-1) (by omega) le_rfl
    have s := (step (b-1) (by omega)).2
    rw [Nat.sub_add_cancel (by omega)] at s
    omega

theorem Component.nested {i k j r : ℕ} (outer : Component y m c l i k)
    (inner : Component y m c h j r) (lt : l < h) : i < j ∧ r < k := by
  constructor
  · by_contra! e
    have := inner.inside i e (outer.before.trans inner.after)
    have := outer.entry
    omega
  · by_contra! e
    have := inner.inside k (inner.before.trans outer.after) e
    have := outer.exitHeight
    omega

theorem paired_cuts {Q : Type} [Fintype Q] (state : ℕ → Q)
    (step : ∀ j < m, y (j+1) ≤ y j + 1 ∧ y j ≤ y (j+1) + 1)
    (hc : c ≤ m) (h0 : y 0 < l) (hm : y m < l)
    (peak : l + ↑(Fintype.card Q ^ 2) ≤ y c) :
    ∃ a b : ℤ, ∃ i j r k : ℕ, l ≤ a ∧ a < b ∧ b ≤ y c ∧
      Component y m c a i k ∧ Component y m c b j r ∧
      i < j ∧ j ≤ r ∧ r < k ∧ state i = state j ∧ state r = state k := by
  let N := Fintype.card Q ^ 2
  let level (s : Fin (N+1)) : ℤ := l + s.val
  have bounds (s : Fin (N+1)) : l ≤ level s ∧ level s ≤ y c := by
    unfold level
    change l + ↑N ≤ y c at peak
    omega
  have ex (s : Fin (N+1)) := component_exists step hc
    (h0.trans_le (bounds s).1) (hm.trans_le (bounds s).1) (bounds s).2
  choose i k C using ex
  let pair (s : Fin (N+1)) := (state (i s), state (k s))
  have card : Fintype.card (Q × Q) < Fintype.card (Fin (N+1)) := by
    simp [N, pow_two]
  obtain ⟨s,t,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt pair card
  obtain ⟨u,v,uv,eq⟩ : ∃ u v, u < v ∧ pair u = pair v := by
    rcases lt_or_gt_of_ne ne with st | ts
    · exact ⟨s,t,st,e⟩
    · exact ⟨t,s,ts,e.symm⟩
  have lt : level u < level v := by unfold level; omega
  obtain ⟨p,q⟩ := (C u).nested (C v) lt
  exact ⟨level u, level v, i u, i v, k v, k u, (bounds u).1, lt, (bounds v).2,
    C u, C v, p, (C v).before.trans (C v).after, q, congrArg Prod.fst eq,
    congrArg Prod.snd eq.symm⟩
end Automaticity

