import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Computability.DFA
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Group

/-! Regular unique representatives and departure, for any alphabet valued in a group.
We retain the total DFA and restrict attention to paths admitting accepting contexts. -/
namespace Automaticity
variable {A G Q : Type} [Group G] (v : A → G)

def val (w : List A) : G := (w.map v).prod

@[simp] theorem val_nil : val v [] = 1 := rfl
@[simp] theorem val_append (u w : List A) :
    val v (u ++ w) = val v u * val v w := by simp [val]

def invWord (ι : A → A) (w : List A) := w.reverse.map ι

theorem val_invWord (ι : A → A) (hi : ∀ a, v (ι a) = (v a)⁻¹) (w : List A) :
    val v (invWord ι w) = (val v w)⁻¹ := by
  induction w with
  | nil => simp [invWord]
  | cons a w ih =>
    rw [show invWord ι (a :: w) = invWord ι w ++ [ι a] by simp [invWord],
      val_append, ih]
    simp [val, hi]

def vertex (w : List A) (i : ℕ) := val v (w.take i)

def segment (w : List A) (i j : ℕ) := (w.drop i).take (j-i)

theorem split {w : List A} {i j : ℕ} (h : i ≤ j) :
    w.take i ++ segment w i j = w.take j := by
  simpa [List.take_take, min_eq_left h, segment, List.take_drop, Nat.add_sub_of_le h] using List.take_append_drop i (w.take j)

theorem segment_val {w : List A} {i j : ℕ} (h : i ≤ j) :
    val v (segment w i j) = (vertex v w i)⁻¹ * vertex v w j := by
  unfold vertex
  rw [← split (w := w) h, val_append, inv_mul_cancel_left]

def Normal (L : Language A) : Prop :=
  ∀ g : G, ∃! w : List A, w ∈ L ∧ val v w = g

def RegularNormal (L : Language A) := L.IsRegular ∧ Normal v L

/-- Directed prefix comparison. With both orders of words this expresses Hausdorff control. -/
def Tracks (B : G → ℕ → Prop) (u w : List A) (k : ℕ) : Prop :=
  ∀ i ≤ u.length, ∃ j ≤ w.length, B ((vertex v u i)⁻¹ * vertex v w j) k

def Comparison (L : Language A) (B : G → ℕ → Prop) (K : G → ℕ) : Prop :=
  ∀ u ∈ L, ∀ w ∈ L, Tracks v B u w (K ((val v u)⁻¹ * val v w))

variable (M : DFA A Q)

theorem run_append (q : Q) (u w : List A) :
    M.evalFrom q (u ++ w) = M.evalFrom (M.evalFrom q u) w :=
  List.foldl_append

def Live (q : Q) := ∃ w, M.evalFrom q w ∈ M.accept
def Reach (q : Q) := ∃ w, M.eval w = q

theorem unique_path (hn : Normal v M.accepts) {q r : Q} (hq : Reach M q)
    (hr : Live M r) {u w : List A} (hu : M.evalFrom q u = r)
    (hw : M.evalFrom q w = r) (he : val v u = val v w) : u = w := by
  obtain ⟨a, ha⟩ := hq
  obtain ⟨b, hb⟩ := hr
  unfold DFA.eval at ha
  have acc : ∀ z, M.evalFrom q z = r → a ++ z ++ b ∈ M.accepts := by
    intro z hz
    change M.evalFrom M.start _ ∈ M.accept
    rw [run_append, run_append, ha, hz]
    exact hb
  have e := (hn (val v (a ++ w ++ b))).unique
    ⟨acc u hu, by simp [he]⟩ ⟨acc w hw, rfl⟩
  exact List.append_cancel_left (List.append_cancel_right e)

/-- A bound for all factors, uniform in both states and both accepting contexts. -/
theorem departure [Fintype Q] (hn : Normal v M.accepts) {S : Set G} (hs : S.Finite) :
    ∃ D : ℕ, ∀ a u b : List A, a ++ u ++ b ∈ M.accepts → val v u ∈ S → u.length ≤ D := by
  classical
  let := hs.fintype
  let P : Q × Q × S → List A → Prop := fun x u =>
    Reach M x.1 ∧ Live M x.2.1 ∧ M.evalFrom x.1 u = x.2.1 ∧ val v u = x.2.2.val
  let f (x : Q × Q × S) := if h : ∃ u, P x u then Classical.choose h else []
  let D := Finset.univ.sup (fun x => (f x).length)
  refine ⟨D, ?_⟩
  intro a u b hab hu
  let x : Q × Q × S := (M.eval a, M.eval (a ++ u), ⟨val v u, hu⟩)
  have px : P x u := by
    refine ⟨⟨a, rfl⟩, ⟨b, ?_⟩, (run_append M M.start a u).symm, rfl⟩
    change M.evalFrom M.start ((a ++ u) ++ b) ∈ M.accept at hab
    rw [run_append] at hab
    exact hab
  have pf : P x (f x) := by
    have hx : ∃ w, P x w := ⟨u, px⟩
    simpa only [f, dite_eq_left hx] using Classical.choose_spec hx
  have eq := unique_path v M hn px.1 px.2.1 px.2.2.1 pf.2.2.1
    (px.2.2.2.trans pf.2.2.2.symm)
  exact (congrArg List.length eq).le.trans (Finset.le_sup (f := fun z => (f z).length) (Finset.mem_univ x))

end Automaticity


