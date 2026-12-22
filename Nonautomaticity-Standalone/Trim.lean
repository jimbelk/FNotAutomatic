import Avoidance
import Pumping

/-! The trim part of a total DFA as a labelled path relation.
It has the same accepted language, with every retained state accessible
and coaccessible. No sink state or completion of the trim part is needed. -/
namespace Automaticity
variable {A Q : Type} (M : DFA A Q)

def TrimState (q : Q) : Prop := Reach M q ∧ Live M q

def TrimPath (q : Q) (u : List A) (r : Q) : Prop :=
  Reach M q ∧ M.evalFrom q u = r ∧ Live M r

theorem trim_iff_context (q : Q) (u : List A) (r : Q) :
    TrimPath M q u r ↔ ∃ a b, M.eval a = q ∧ M.eval (a ++ u) = r ∧
      a ++ u ++ b ∈ M.accepts := by
  constructor
  · rintro ⟨⟨a,rfl⟩,rfl,⟨b,hb⟩⟩
    refine ⟨a,b,rfl,run_append M _ _ _,?_⟩
    change M.evalFrom M.start ((a ++ u) ++ b) ∈ M.accept
    rw [run_append, run_append]
    exact hb
  · rintro ⟨a,b,rfl,rfl,h⟩
    change M.evalFrom M.start ((a ++ u) ++ b) ∈ M.accept at h
    rw [run_append] at h
    exact ⟨⟨a,rfl⟩,(run_append M _ _ _).symm,⟨b,h⟩⟩

theorem trim_cut {q r : Q} {u w : List A} (h : TrimPath M q (u ++ w) r) :
    TrimPath M q u (M.evalFrom q u) ∧ TrimPath M (M.evalFrom q u) w r := by
  obtain ⟨⟨a,rfl⟩,e,⟨b,hb⟩⟩ := h
  rw [run_append] at e
  refine ⟨⟨⟨a,rfl⟩,rfl,⟨w ++ b,?_⟩⟩,⟨⟨a ++ u,run_append M _ _ _⟩,e,⟨b,hb⟩⟩⟩
  rw [run_append, e]
  exact hb

theorem trim_accepts (u : List A) :
    u ∈ M.accepts ↔ ∃ r ∈ M.accept, TrimPath M M.start u r := by
  constructor
  · intro hu
    exact ⟨M.eval u,hu,⟨[],rfl⟩,rfl,⟨[],hu⟩⟩
  · rintro ⟨r,hr,_,e,_⟩
    change M.evalFrom M.start u ∈ M.accept
    rwa [e]

theorem trim_state_iff (q : Q) :
    TrimState M q ↔ ∃ a b, M.eval a = q ∧ a ++ b ∈ M.accepts := by
  constructor
  · rintro ⟨⟨a,rfl⟩,⟨b,h⟩⟩
    refine ⟨a,b,rfl,?_⟩
    change M.evalFrom M.start (a ++ b) ∈ M.accept
    rwa [run_append]
  · rintro ⟨a,b,rfl,h⟩
    change M.evalFrom M.start (a ++ b) ∈ M.accept at h
    rw [run_append] at h
    exact ⟨⟨a,rfl⟩,⟨b,h⟩⟩

theorem exceptional_iff_trim (P : List A → Prop) {q : Q} (hq : Reach M q) :
    Exceptional M P q ↔ ∃ u r, TrimPath M q u r ∧ ¬ P u := by
  constructor
  · rintro ⟨u,b,h,bad⟩
    rw [run_append] at h
    exact ⟨u,_,⟨hq,rfl,⟨b,h⟩⟩,bad⟩
  · rintro ⟨u,r,⟨_,e,⟨b,hb⟩⟩,bad⟩
    exact ⟨u,b,by rwa [run_append, e],bad⟩

theorem pump_in_context (a w b : List A) (hw : a ++ w ++ b ∈ M.accepts)
    {i j r k : ℕ} (ij : i < j) (jr : j ≤ r) (rk : r < k) (kw : k ≤ w.length)
    (e : atCut M (M.eval a) w i = atCut M (M.eval a) w j)
    (d : atCut M (M.eval a) w r = atCut M (M.eval a) w k) (n m : ℕ) :
    a ++ (w.take i ++ copies (segment w i j) n ++ segment w j r ++
      copies (segment w r k) m ++ w.drop k) ++ b ∈ M.accepts := by
  have p := (pump_cuts M (M.eval a) w ij jr rk kw e d).2.2.2 n m
  unfold DFA.eval at p
  change M.evalFrom M.start ((a ++ w) ++ b) ∈ M.accept at hw
  change M.evalFrom M.start _ ∈ M.accept
  rw [run_append, run_append] at hw ⊢
  rwa [p]
end Automaticity
