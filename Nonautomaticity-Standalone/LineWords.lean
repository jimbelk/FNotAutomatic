import FReal
import Proposition
import Trim

/-! Right-action conventions for the automaticity argument. -/
noncomputable section
namespace Automaticity.Line
open FReal Set MulOpposite

abbrev G := Fᵐᵒᵖ
abbrev S := {g : F // Letter g}
abbrev Word := List S

instance : Finite S := by
  have h : {g : F | Letter g} ⊆ ({x₀,x₀⁻¹,x₁,x₁⁻¹} : Set F) := by
    intro g hg
    simpa [Letter] using hg
  exact (Set.toFinite _ |>.subset h).to_subtype

instance : Nonempty S := ⟨⟨x₀,Or.inl rfl⟩⟩

def letter (s : S) : G := op s.val
def flipLetter (s : S) : S := ⟨s.val⁻¹,s.property.inv⟩
@[simp] theorem flip_value (s : S) : letter (flipLetter s) = (letter s)⁻¹ := rfl
@[simp] theorem flip_flip (s : S) : flipLetter (flipLetter s) = s :=
  Subtype.ext (inv_inv s.val)

abbrev ev := val letter
def run (g : G) := act (unop g)
def pos (w : Word) (x : ℝ) (i : ℕ) := run (vertex letter w i) x

@[simp] theorem run_one (x : ℝ) : run 1 x = x := act_one x
theorem run_mul (g h : G) (x : ℝ) : run (g*h) x = run h (run g x) :=
  act_mul _ _ _
@[simp] theorem run_cancel (g : G) (x : ℝ) : run g⁻¹ (run g x) = x :=
  act_inv _ _
@[simp] theorem run_cancel' (g : G) (x : ℝ) : run g (run g⁻¹ x) = x :=
  act_cancel _ _

theorem run_ext {g h : G} (p : ∀ x, run g x = run h x) : g = h :=
  unop_injective (act_ext p)

theorem run_dyadic {x : ℝ} (hx : Dyadic x) (g : G) : Dyadic (run g x) :=
  hx.act_mem _

@[simp] theorem ev_single (s : S) : ev [s] = letter s := by simp [ev,val]
theorem ev_surjective : Function.Surjective ev := by
  intro g
  suffices ∀ f : F, ∃ w, ev w = op f from this (unop g)
  apply by_letters
  · exact ⟨[],rfl⟩
  · exact fun s hs => ⟨[⟨s,hs⟩],ev_single _⟩
  · rintro f h ⟨u,e⟩ ⟨v,d⟩
    exact ⟨v ++ u, (val_append letter v u).trans (congrArg₂ (· * ·) d e)⟩

@[simp] theorem pos_zero (w : Word) (x : ℝ) : pos w x 0 = x := by
  simp [pos,vertex]
@[simp] theorem pos_end (w : Word) (x : ℝ) : pos w x w.length = run (ev w) x := by
  simp [pos,vertex,ev]
theorem pos_dyadic (w : Word) {x : ℝ} (hx : Dyadic x) (i : ℕ) : Dyadic (pos w x i) :=
  run_dyadic hx _

theorem vertex_step (w : Word) {i : ℕ} (h : i < w.length) :
    vertex letter w (i+1) = vertex letter w i * letter w[i] := by
  unfold vertex
  rw [List.take_succ_eq_append_getElem h, val_append]
  exact congrArg _ (ev_single _)

theorem pos_step (w : Word) (x : ℝ) {i : ℕ} (h : i < w.length) :
    pos w x (i+1) = act w[i].val (pos w x i) := by
  rw [pos,vertex_step w h,run_mul]
  rfl

theorem pos_segment (w : Word) (x : ℝ) {i j : ℕ} (h : i ≤ j) :
    run (ev (segment w i j)) (pos w x i) = pos w x j := by
  rw [ev,segment_val letter h,run_mul]
  simp [pos]

theorem seg_step (w : Word) {i j : ℕ} (ij : i ≤ j) (jw : j < w.length) :
    ev (segment w i (j+1)) = ev (segment w i j) * letter w[j] := by
  rw [ev,segment_val letter (by omega : i ≤ j+1),segment_val letter ij,
    vertex_step w jw,mul_assoc]

theorem seg_comp (w : Word) {i j k : ℕ} (ij : i ≤ j) (jk : j ≤ k) :
    ev (segment w i j) * ev (segment w j k) = ev (segment w i k) := by
  simp only [ev,segment_val letter ij,segment_val letter jk,segment_val letter (ij.trans jk)]
  group

@[simp] theorem seg_self (w : Word) (i : ℕ) : ev (segment w i i) = 1 := by
  simp [segment,ev]

theorem ev_copies (u : Word) (n : ℕ) : ev (copies u n) = ev u ^ n := by
  induction n with
  | zero => simp [copies,ev]
  | succ n ih => rw [copies,ev,val_append]; exact congrArg (· * ev u) ih |>.trans (pow_succ _ _).symm

theorem depth_step (w : Word) {x : ℝ} (hx : Dyadic x) (j : ℕ) (hj : j < w.length) :
    (depth (pos w x (j+1)) : ℤ) ≤ depth (pos w x j) + 1 ∧
    (depth (pos w x j) : ℤ) ≤ depth (pos w x (j+1)) + 1 := by
  rw [pos_step w x hj]
  have h := abs_le.mp (w[j].property.depth_bound (pos_dyadic w hx j))
  omega

theorem pos_displacement (w : Word) (x : ℝ) {j : ℕ} (hj : j < w.length) :
    |pos w x (j+1) - pos w x j| ≤ 1 := by
  rw [pos_step w x hj]
  exact w[j].property.displacement _

end Automaticity.Line

