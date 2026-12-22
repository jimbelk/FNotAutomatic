import PumpGeometry

/-! Excursions far out on either ray, in signed coordinates. -/
noncomputable section
namespace Automaticity.Line
open FReal Set

def Sign (e : ℝ) := e = 1 ∨ e = -1
variable {e : ℝ}

theorem Sign.sq (s : Sign e) : e*e = 1 := by rcases s with rfl|rfl <;> norm_num
theorem Sign.abs (s : Sign e) (x : ℝ) : e*x ≤ |x| := by
  rcases s with rfl|rfl
  · simpa using le_abs_self x
  · simpa using neg_le_abs x

/-- A single integer translation works throughout the signed ray. -/
theorem tail_letter (s : Sign e) (g : S) :
    ∃ z : ℤ, ∀ t : ℝ, 2 ≤ e*t → e * act g.val t = e*t + z := by
  obtain ⟨g,hg⟩ := g
  change ∃ z : ℤ, ∀ t : ℝ, 2 ≤ e*t → e * act g t = e*t + z
  rcases s with rfl|rfl
  · rcases hg with rfl|rfl|rfl|rfl
    · exact ⟨1,by simp⟩
    · exact ⟨-1,by simp [sub_eq_add_neg]⟩
    · refine ⟨1,fun t ht => ?_⟩
      simp only [act_x₁,X,Int.cast_one]
      split_ifs <;> linarith
    · refine ⟨-1,fun t ht => ?_⟩
      simp only [act_x₁_inv,Y,Int.cast_neg,Int.cast_one]
      split_ifs <;> linarith
  · rcases hg with rfl|rfl|rfl|rfl
    · exact ⟨-1,by simp [add_comm]⟩
    · refine ⟨1,fun t _ => ?_⟩
      simp only [act_x₀_inv,Int.cast_one]
      ring
    · refine ⟨0,fun t ht => ?_⟩
      rw [act_x₁,X,ite_eq_left (by linarith : t ≤ 0)]
      simp
    · refine ⟨0,fun t ht => ?_⟩
      rw [act_x₁_inv,Y,ite_eq_left (by linarith : t ≤ 0)]
      simp

def level (e : ℝ) (w : Word) (x : ℝ) (j : ℕ) : ℤ := ⌊e * pos w x j⌋

theorem level_step (s : Sign e) (w : Word) (x : ℝ) (j : ℕ) (hj : j < w.length) :
    level e w x (j+1) ≤ level e w x j + 1 ∧ level e w x j ≤ level e w x (j+1) + 1 := by
  have d := abs_le.mp (pos_displacement w x hj)
  have a : e*pos w x (j+1) ≤ e*pos w x j + 1 := by
    rcases s with rfl|rfl <;> linarith
  have b : e*pos w x j ≤ e*pos w x (j+1) + 1 := by
    rcases s with rfl|rfl <;> linarith
  exact ⟨by simpa [level] using Int.floor_mono a,by simpa [level] using Int.floor_mono b⟩

def Translates (e : ℝ) (g : G) (l d : ℤ) : Prop :=
  ∀ t : ℝ, (l : ℝ) ≤ e*t → e*run g t = e*t + (d : ℝ)

variable {w : Word} {x : ℝ} {i j k : ℕ} {l d : ℤ}

/-- Start at level l. The marker may have a different fractional part.
Only the lower bound on partial integer displacements is relevant. -/
theorem ray_segment (s : Sign e) (ij : i ≤ j) (jw : j ≤ w.length)
    (high : ∀ r, i ≤ r → r ≤ j → 2 ≤ level e w x r)
    (room : ∀ r, i ≤ r → r ≤ j → 2 ≤ l + (level e w x r - level e w x i)) :
    Translates e (ev (segment w i j)) l (level e w x j - level e w x i) := by
  induction j, ij using Nat.le_induction with
  | base => intro t _; simp
  | succ j ij ih =>
    have prev := ih (by omega) (fun r u v => high r u (by omega))
      (fun r u v => room r u (by omega))
    obtain ⟨z,hz⟩ := tail_letter s w[j]
    have far : (2:ℝ) ≤ e*pos w x j := by
      have f : (2:ℝ) ≤ (level e w x j : ℝ) := by exact_mod_cast high j ij (by omega)
      exact f.trans (Int.floor_le _)
    have changeLevel : level e w x (j+1) = level e w x j + z := by
      unfold level
      rw [pos_step w x jw,hz _ far,Int.floor_add_intCast]
    intro t ht
    have ft : (2:ℝ) ≤ e * run (ev (segment w i j)) t := by
      rw [prev _ ht]
      have aux : (2:ℝ) ≤ (l:ℝ) + ((level e w x j - level e w x i : ℤ) : ℝ) := by
        exact_mod_cast room j ij (by omega)
      linarith
    rw [seg_step w ij jw,run_mul,changeLevel]
    change e * act w[j].val _ = _
    rw [hz _ ft,prev _ ht]
    push_cast
    ring

def signedCell (e : ℝ) (l : ℤ) := unitCell (if e = 1 then l else -l-1)

theorem signed_lower (s : Sign e) (l : ℤ) {t : ℝ} (ht : t ∈ (signedCell e l).closed) :
    (l:ℝ) ≤ e*t := by
  rcases s with rfl|rfl
  · simp [signedCell] at ht; simpa using ht.1
  · norm_num [signedCell] at ht ⊢
    linarith [ht.2]

theorem Translates.affine {g : G} (s : Sign e) (p : Translates e g l d) :
    AffOn (run g) (signedCell e l).closed := by
  refine ⟨1,e*d,one_pos,fun t ht => ?_⟩
  have z := p t (signed_lower s l ht)
  rcases s with rfl|rfl <;> linarith

theorem Translates.powers {g : G} (p : Translates e g l d) (hd : 0 ≤ d) (n : ℕ) :
    Translates e (g^n) l (d*n) := by
  intro t ht
  induction n with
  | zero => simp
  | succ n ih =>
    have a : (0:ℝ) ≤ ((d*n : ℤ) : ℝ) := by positivity
    rw [pow_succ,run_mul,p _ (by linarith),ih]
    push_cast
    ring

theorem translation_pump {u b v : G} (s : Sign e) (hl : 0 ≤ l) (hd : 0 < d)
    (p : Translates e u l d) (q : Translates e b l 0) (r : Translates e v (l+d) (-d)) :
    Pump (signedCell e l) u b v d.toNat := by
  have stable : MapsTo (run u) {x | (l:ℝ) ≤ e*x} {x | (l:ℝ) ≤ e*x} := by
    intro t ht
    change (l : ℝ) ≤ e*t at ht
    change (l : ℝ) ≤ e*run u t
    rw [p _ ht]
    exact ht.trans (le_add_of_nonneg_right (by positivity))
  refine ⟨rfl,by omega,fun n => (p.powers hd.le n).affine s,
    partial_returns (fun _ h => signed_lower s l h) stable ?_ ?_,Or.inr ?_⟩
  · intro t ht
    have z := q t ht
    rw [Int.cast_zero,add_zero] at z
    exact mul_left_cancel₀ (by rcases s with rfl|rfl <;> norm_num : e ≠ 0) z
  · intro t ht
    change (l:ℝ) ≤ e*t at ht
    have z := p t ht
    have f := r (run u t) (by push_cast; linarith)
    apply mul_left_cancel₀ (by rcases s with rfl|rfl <;> norm_num : e ≠ 0)
    rw [f,z,Int.cast_neg]
    ring
  · intro n t ht
    have h := signed_lower s l ht
    apply le_trans _ (s.abs _)
    rw [p.powers hd.le n t h]
    have dd : (d.toNat : ℝ) = d := by exact_mod_cast Int.toNat_of_nonneg hd.le
    have ll : (0:ℝ) ≤ l := by exact_mod_cast hl
    push_cast
    rw [dd]
    linarith
end Automaticity.Line

