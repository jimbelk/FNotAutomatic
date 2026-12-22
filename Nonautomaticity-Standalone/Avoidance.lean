import ReversePaths

namespace Automaticity
variable {A G Q : Type} [Group G]

/-- A state is exceptional if an extendible path from it violates the test.
On the live part of a DFA this is the trim-automaton definition. -/
def Exceptional (M : DFA A Q) (P : List A → Prop) (q : Q) :=
  ∃ u b : List A, M.evalFrom q (u ++ b) ∈ M.accept ∧ ¬ P u

def Safe (M : DFA A Q) (P : List A → Prop) (w : List A) (n : ℕ) :=
  n < w.length ∧ ∀ a t : List A, w = a ++ t → t.length ≤ n →
    ¬ Exceptional M P (M.eval a)

theorem safe_mono {M : DFA A Q} {P : List A → Prop} {w : List A} {n m : ℕ}
    (nm : n ≤ m) (s : Safe M P w m) : Safe M P w n :=
  ⟨nm.trans_lt s.1, fun a t e ht => s.2 a t e (ht.trans nm)⟩

theorem safe_reverse {M : DFA A Q} {P : List A → Prop} {w : List A} {n : ℕ}
    (ι : A → A) (rev : ∀ u, P u → P (invWord ι u))
    (hw : w ∈ M.accepts) (s : Safe M P w n) (i : ℕ) :
    P (((invWord ι w).take n).drop i) := by
  rw [inv_take]
  let t := w.drop (w.length-n)
  let a := w.take (w.length-n)
  have e : w = a ++ t := (List.take_append_drop _ _).symm
  have ht : t.length ≤ n := by
    unfold t
    rw [List.length_drop]
    omega
  have nt := s.2 a t e ht
  have p : P (t.take (t.length-i)) := by
    by_contra bad
    apply nt
    refine ⟨_, t.drop (t.length-i), ?_, bad⟩
    rw [List.take_append_drop]
    change M.evalFrom (M.evalFrom M.start a) t ∈ M.accept
    rw [← run_append, ← e]
    exact hw
  simpa only [invWord, ← List.map_drop, List.drop_reverse, t] using rev _ p

structure Data (A G Q : Type) [Group G] where
  v : A → G
  inv : A → A
  inverse : ∀ a, v (inv a) = (v a)⁻¹
  M : DFA A Q
  normal : Normal v M.accepts
  test : List A → Prop
  reverseTest : ∀ u, test u → test (invWord inv u)
  avoid : ∀ (E : Finset G) n, ∃ g, ∀ f ∈ E, ∀ w ∈ M.accepts,
    val v w = g*f → Safe M test w n
  ball : G → ℕ → Prop
  finiteBall : ∀ k, {g | ball g k}.Finite
  symm : ∀ g k, ball g k → ball (g⁻¹) k
  K : G → ℕ
  comparison : Comparison v M.accepts ball K

namespace Data
variable (d : Data A G Q)

noncomputable def nf (g : G) := Classical.choose (d.normal g).exists

theorem accepted (g : G) : d.nf g ∈ d.M.accepts :=
  (Classical.choose_spec (d.normal g).exists).1

@[simp] theorem represents (g : G) : val d.v (d.nf g) = g :=
  (Classical.choose_spec (d.normal g).exists).2

def good (g : G) := Safe d.M d.test (d.nf g)

noncomputable def base (a : A) (g : G) := pad a (invWord d.inv (d.nf g))

theorem base_prefix (a : A) {g : G} {n i : ℕ} (hg : d.good g n) (le : i ≤ n) :
    rayPrefix (d.base a g) i = (invWord d.inv (d.nf g)).take i :=
  rayPrefix_pad _ _ (by rw [inv_length]; exact le.trans hg.1.le)

end Data
end Automaticity

