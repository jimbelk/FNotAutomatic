import Tiles

/-! A common interface for compression inside a cell and translation on a ray. -/
noncomputable section
namespace Automaticity.Line
open FReal Set

/-- The geometric conclusions of Lemma 2.2. The image endpoint data are
kept explicitly in order to transport interior breakpoints later. -/
structure Pump (I : Cell) (u b v : G) (a : ℕ) : Prop where
  unit : I.n = 0
  positive : 0 < a
  affine : ∀ n : ℕ, AffOn (run (u^n)) I.closed
  back : ∀ n k : ℕ, k ≤ n → ∀ x ∈ I.closed,
    run (u^n * b * v^k) x = run (u^(n-k)) x
  escape :
    (∀ n : ℕ, ∃ J : Cell, Carries (u^n) I J ∧ J.n = a*n) ∨
    (∀ n : ℕ, ∀ x ∈ I.closed, (↑(a*n) : ℝ) ≤ |run (u^n) x|)

variable {I : Cell} {u b v : G} {a : ℕ}

theorem Pump.fixes (p : Pump I u b v a) (n : ℕ) {x : ℝ} (hx : x ∈ I.closed) :
    run (u^n * b * v^n) x = x := by simpa using p.back n n le_rfl x hx

theorem Pump.back_affine (p : Pump I u b v a) {n k : ℕ} (le : k ≤ n) :
    AffOn (run (u^n * b * v^k)) I.closed := by
  obtain ⟨c,d,h,e⟩ := p.affine (n-k)
  exact ⟨c,d,h,fun x hx => (p.back n k le x hx).trans (e x hx)⟩

theorem Pump.escapes (p : Pump I u b v a) (n : ℕ) {x : ℝ} (hx : x ∈ I.inside)
    (dx : Dyadic x) :
    n < depth (run (u^n) x) ∨ (n : ℝ) ≤ |run (u^n) x| := by
  have le : n ≤ a*n := Nat.le_mul_of_pos_left n p.positive
  rcases p.escape with d | t
  · obtain ⟨J,c,e⟩ := d n
    exact Or.inl (lt_of_le_of_lt (le.trans e.ge)
      (J.lt_depth (c.interior hx) (run_dyadic dx _)))
  · exact Or.inr ((Nat.cast_le.mpr le).trans (t n x (Ioo_subset_Icc_self hx)))

/-- A forward invariant domain suffices for arbitrary partial returns.
For a position excursion this domain is larger than the initial cell. -/
theorem partial_returns {D : Set ℝ} (sub : I.closed ⊆ D)
    (stable : MapsTo (run u) D D) (middle : ∀ x ∈ D, run b x = x)
    (undo : ∀ x ∈ D, run v (run u x) = x) (n k : ℕ) (kn : k ≤ n)
    (x : ℝ) (hx : x ∈ I.closed) :
    run (u^n * b * v^k) x = run (u^(n-k)) x := by
  have inside (j : ℕ) : run (u^j) x ∈ D := by
    induction j with
    | zero => simpa using sub hx
    | succ j ih => rw [pow_succ,run_mul]; exact stable ih
  induction k with
  | zero => rw [pow_zero,mul_one,Nat.sub_zero,run_mul,middle _ (inside n)]
  | succ k ih =>
    rw [pow_succ v,← mul_assoc,run_mul,ih (by omega)]
    rw [show n-k = n-(k+1)+1 by omega,pow_succ,run_mul]
    exact undo _ (inside _)

/-- Restrict a chart on the unit cell to an aligned subcell. -/
def subcell (J K : Cell) : Cell := ⟨J.a * 2^K.n + K.a, J.n + K.n⟩

theorem scale_unit (J : Cell) (x : ℝ) :
    U.scale J x = ((J.a : ℝ)+x)/2^J.n := by
  simp [Cell.scale,Cell.left,Cell.len,U,unitCell]
  ring

theorem subcell_ends (J K : Cell) :
    U.scale J K.left = (subcell J K).left ∧ U.scale J K.right = (subcell J K).right := by
  rw [scale_unit,scale_unit]
  simp only [Cell.left,Cell.right,subcell,Int.cast_add,Int.cast_mul,Int.cast_pow,
    Int.cast_ofNat,pow_add]
  constructor <;> field_simp; ring

theorem unit_iterate {J : Cell} (p : Carries u U J) (sub : J.closed ⊆ U.closed)
    (n : ℕ) : ∃ K, Carries (u^n) U K ∧ K.n = J.n*n ∧ K.closed ⊆ U.closed := by
  induction n with
  | zero => exact ⟨U,by rw [pow_zero]; exact Carries.one _,by simp [U,unitCell],Subset.rfl⟩
  | succ n ih =>
    obtain ⟨K,c,e,k⟩ := ih
    have l := subcell_ends J K
    have m : Carries u K (subcell J K) :=
      ⟨p.affine.restrict k,(p.formula (k (left_mem_Icc.mpr K.lt.le))).trans l.1,
        (p.formula (k (right_mem_Icc.mpr K.lt.le))).trans l.2⟩
    refine ⟨subcell J K,by rw [pow_succ]; exact c.mul m,?_,?_⟩
    · change J.n + K.n = J.n * (n+1)
      rw [e,Nat.mul_succ,Nat.add_comm]
    · apply Set.Icc_subset_Icc
      · rw [← m.left]
        exact (sub (p.maps (k (left_mem_Icc.mpr K.lt.le)))).1
      · rw [← m.right]
        exact (sub (p.maps (k (right_mem_Icc.mpr K.lt.le)))).2

theorem compression {J : Cell} (p : Carries u U J) (sub : J.closed ⊆ U.closed)
    (posJ : 0 < J.n) (inner : Carries b U U) (outer : Carries (u*b*v) U U) :
    Pump U u b v J.n := by
  have stable : MapsTo (run u) U.closed U.closed := fun _ hx => sub (p.maps hx)
  refine ⟨rfl,posJ,?_,partial_returns (Subset.rfl : U.closed ⊆ U.closed)
    stable (fun _ hx => inner.fixed hx) ?_,Or.inl ?_⟩
  · intro n
    obtain ⟨_,c,_⟩ := unit_iterate p sub n
    exact c.affine
  · intro x hx
    have e := outer.fixed hx
    rwa [run_mul,run_mul,inner.fixed (stable hx)] at e
  · intro n
    obtain ⟨K,c,e,_⟩ := unit_iterate p sub n
    exact ⟨K,c,e⟩

end Automaticity.Line

