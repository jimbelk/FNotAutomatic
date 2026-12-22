import Words
import PaperLib.Computability.Automata.KleeneClosure
import PaperLib.GroupTheory.GeometricGroupTheory.Biautomatic
import Mathlib.Data.Set.Finite.List

/-! Regular languages under arbitrary word substitutions, including erasure.
The forward construction labels each DFA edge by its entire output word. -/
namespace Automaticity.Async
variable {A B Q : Type} {L : Language A}

def coded (f : A → List B) (L : Language A) : Language B :=
  {u | ∃ w ∈ L, w.flatMap f = u}

theorem regular_coded [Finite A] (f : A → List B) (h : L.IsRegular) :
    (coded f L).IsRegular := by
  obtain ⟨Q,inst,D,rfl⟩ := h
  let M : Language.WordFSA B Q :=
    ⟨fun a b => {u | ∃ c, f c = u ∧ D.step a c = b}, D.start, D.accept⟩
  have edges (a b : Q) : (M.edgeLabel a b).Finite :=
    (Set.finite_range f).subset fun _ ⟨c,e,_⟩ => ⟨c,e⟩
  have forward (a : Q) (w : List A) : M.AcceptsFrom a (D.evalFrom a w) (w.flatMap f) := by
    induction w generalizing a with
    | nil => exact .nil a
    | cons c w ih =>
      rw [List.flatMap_cons, DFA.evalFrom_cons]
      exact .cons ⟨c,rfl,rfl⟩ (ih (D.step a c))
  have backward {a b : Q} {u} (hu : M.AcceptsFrom a b u) :
      ∃ w, D.evalFrom a w = b ∧ w.flatMap f = u := by
    induction hu with
    | nil _ => exact ⟨[],rfl,rfl⟩
    | cons he _ ih =>
      obtain ⟨c,rfl,rfl⟩ := he
      obtain ⟨w,hw,rfl⟩ := ih
      exact ⟨c::w, by rw [DFA.evalFrom_cons,hw],List.flatMap_cons⟩
  suffices M.accepts = coded f D.accepts from this ▸ M.isRegular_accepts edges
  ext u
  constructor
  · rintro ⟨b,hb,path⟩
    obtain ⟨w,hw,rfl⟩ := backward path
    exact ⟨w,D.mem_accepts.mpr (show D.evalFrom D.start w ∈ D.accept from hw.symm ▸ hb),rfl⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨D.eval w,D.mem_accepts.mp hw,forward _ _⟩

theorem regular_pull (f : B → List A) (h : L.IsRegular) :
    Language.IsRegular {z | z.flatMap f ∈ L} := by
  obtain ⟨Q,inst,D,rfl⟩ := h
  let M : DFA B Q := ⟨fun q a => D.evalFrom q (f a),D.start,D.accept⟩
  have run (q : Q) (z : List B) : M.evalFrom q z = D.evalFrom q (z.flatMap f) := by
    induction z generalizing q with
    | nil => rfl
    | cons a z ih => rw [DFA.evalFrom_cons,ih,List.flatMap_cons,run_append]
  refine ⟨Q,inst,M,?_⟩
  ext z
  exact show M.evalFrom M.start z ∈ D.accept ↔ D.evalFrom D.start (z.flatMap f) ∈ D.accept by
    rw [run]

theorem regular_congr {T : Language A} (h : L.IsRegular) (e : ∀ u, u ∈ L ↔ u ∈ T) :
    T.IsRegular := by
  have he : L = T := by ext u; exact e u
  exact he ▸ h

theorem regular_union {I : Type} {s : Set I} (hs : s.Finite)
    (T : I → Language A) (h : ∀ i ∈ s, (T i).IsRegular) :
    Language.IsRegular {w | ∃ i ∈ s, w ∈ T i} := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    apply regular_congr (Language.isRegular_zero (α := A))
    intro w
    change False ↔ ∃ i ∈ (∅ : Set I), w ∈ T i
    simp
  | @insert i s hi hs ih =>
    apply regular_congr ((h i (Set.mem_insert _ _)).add (ih fun j hj => h j (Set.mem_insert_of_mem _ hj)))
    intro w
    change (w ∈ T i ∨ ∃ j ∈ s, w ∈ T j) ↔ ∃ j ∈ insert i s, w ∈ T j
    simp

theorem regular_word (w : List A) : Language.IsRegular {w} := by
  induction w with
  | nil => exact Language.isRegular_one
  | cons a w ih =>
    apply regular_congr ((Language.isRegular_singleton_char a).mul ih)
    intro x
    rw [Language.mem_mul]
    change (∃ u, u = [a] ∧ ∃ v, v = w ∧ u ++ v = x) ↔ x = a :: w
    simp [eq_comm]

theorem regular_all : Language.IsRegular (⊤ : Language A) := by
  exact ⟨Unit,inferInstance,⟨fun _ _ => (),(),Set.univ⟩,rfl⟩

theorem regular_tail (p : List A) (h : L.IsRegular) :
    Language.IsRegular {s | p ++ s ∈ L} := by
  obtain ⟨Q,inst,D,rfl⟩ := h
  refine ⟨Q,inst,{D with start := D.eval p},?_⟩
  ext s
  change D.evalFrom (D.evalFrom D.start p) s ∈ D.accept ↔ D.evalFrom D.start (p ++ s) ∈ D.accept
  rw [run_append]

theorem regular_prefix [Fintype Q] (D : DFA A Q) (q : Q) :
    Language.IsRegular {p | D.eval p = q} :=
  ⟨Q,inferInstance,{D with accept := {q}},rfl⟩


/-- A suffix test may depend on the prefix through its DFA state. -/
theorem regular_split [Fintype Q] (D : DFA A Q) (T : List A → Language A)
    (ht : ∀ p, (T p).IsRegular)
    (he : ∀ p r, D.eval p = D.eval r → ∀ s, s ∈ T p ↔ s ∈ T r) :
    Language.IsRegular {w | ∃ p s, p ++ s = w ∧ s ∈ T p} := by
  let I := Set.range D.eval
  let rep (i : I) := Classical.choose i.property
  have rep_eq (i : I) : D.eval (rep i) = i.val := Classical.choose_spec i.property
  let P (i : I) : Language A := {p | D.eval p = i.val}
  let U (i : I) : Language A := P i * T (rep i)
  apply regular_congr (regular_union (Set.finite_univ (α := I)) U
    (fun i _ => (regular_prefix D i.val).mul (ht (rep i))))
  intro w
  constructor
  · rintro ⟨i,_,h⟩
    obtain ⟨p,hp,s,hs,e⟩ := Language.mem_mul.mp h
    exact ⟨p,s,e,(he (rep i) p ((rep_eq i).trans (Eq.symm hp)) s).mp hs⟩
  · rintro ⟨p,s,e,hs⟩
    let i : I := ⟨D.eval p,p,rfl⟩
    exact ⟨i,Set.mem_univ _, Language.mem_mul.mpr
      ⟨p,rfl,s,(he (rep i) p (rep_eq i) s).mpr hs,e⟩⟩

end Automaticity.Async
