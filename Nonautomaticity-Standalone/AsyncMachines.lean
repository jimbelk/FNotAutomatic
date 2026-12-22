import Endmarkers

/-! Deterministic two-tape automata. Each state specifies which head
reads the next symbol. Both input words must be consumed completely,
including their individual endmarkers. A rejecting sink allows total steps. -/
namespace Automaticity.Async
variable {A Q G : Type} [Group G]

structure Reader (A Q : Type) where
  start : Q
  accept : Set Q
  left : Q → Bool
  step : Q → Option A → Q

inductive Reads (M : Reader A Q) : Q → List (Option A) → List (Option A) → Prop
  | done {q} (h : q ∈ M.accept) : Reads M q [] []
  | first {q a x y} (h : M.left q = true) (next : Reads M (M.step q a) x y) :
      Reads M q (a :: x) y
  | second {q a x y} (h : M.left q = false) (next : Reads M (M.step q a) x y) :
      Reads M q x (a :: y)

def machineRelation (R : List A → List A → Prop) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : Reader A Q),
    ∀ u w, R u w ↔ Reads M M.start (marked u) (marked w)

def AsynchronouslyAutomatic (G : Type) [Group G] : Prop :=
  ∃ (A : Type) (_ : Finite A) (v : A → G) (L : Language A),
    L.IsRegular ∧ covers v L ∧ ∀ g ∈ generators v, machineRelation (multRel v L g)

def schedule (M : Reader A Q) : DFA (Option A ⊕ Option A) (Option Q) where
  start := some M.start
  accept := {x | ∃ q ∈ M.accept, x = some q}
  step
    | none, _ => none
    | some q, .inl a => if M.left q then some (M.step q a) else none
    | some q, .inr a => if M.left q then none else some (M.step q a)

theorem dead_schedule (M : Reader A Q) (z : List (Option A ⊕ Option A)) :
    (schedule M).evalFrom none z ∉ (schedule M).accept := by
  induction z with
  | nil => rintro ⟨_,_,h⟩; cases h
  | cons c z ih => rw [DFA.evalFrom_cons]; exact ih

theorem reads_schedule (M : Reader A Q) (q : Q) (x y : List (Option A)) :
    Reads M q x y ↔ ∃ z, (schedule M).evalFrom (some q) z ∈ (schedule M).accept ∧
      tape₁ z = x ∧ tape₂ z = y := by
  constructor
  · intro h
    induction h with
    | @done q ha => exact ⟨[],⟨q,ha,rfl⟩,rfl,rfl⟩
    | @first q a x y h _ ih =>
      obtain ⟨z,hz,rfl,rfl⟩ := ih
      exact ⟨Sum.inl a :: z,by rw [DFA.evalFrom_cons]; simpa [schedule,h] using hz,
        by simp [tape₁,fstOut],by simp [tape₂,sndOut]⟩
    | @second q a x y h _ ih =>
      obtain ⟨z,hz,rfl,rfl⟩ := ih
      exact ⟨Sum.inr a :: z,by rw [DFA.evalFrom_cons]; simpa [schedule,h] using hz,
        by simp [tape₁,fstOut],by simp [tape₂,sndOut]⟩
  · rintro ⟨z,hz,rfl,rfl⟩
    induction z generalizing q with
    | nil =>
      obtain ⟨r,hr,e⟩ := hz
      change some q = some r at e
      exact .done ((Option.some.inj e).symm ▸ hr)
    | cons c z ih =>
      rw [DFA.evalFrom_cons] at hz
      cases c with
      | inl a =>
        by_cases h : M.left q = true
        · exact .first h (ih _ (by simpa [schedule,h] using hz))
        · exact (dead_schedule M z (by simpa [schedule,h] using hz)).elim
      | inr a =>
        by_cases h : M.left q = false
        · exact .second h (ih _ (by simpa [schedule,h] using hz))
        · exact (dead_schedule M z (by simpa [schedule,h] using hz)).elim

theorem machine_marked {R : List A → List A → Prop} (h : machineRelation R) :
    MarkedRelation R := by
  obtain ⟨Q,inst,M,spec⟩ := h
  exact ⟨(schedule M).accepts,⟨Option Q,inferInstance,schedule M,rfl⟩,
    fun u w => (spec u w).trans (reads_schedule M _ _ _)⟩

theorem async_quasi (h : AsynchronouslyAutomatic G) : QuasiAutomatic G := by
  obtain ⟨A,inst,v,L,hl,hc,hm⟩ := h
  exact ⟨A,inst,v,L,hl,hc,fun g hg => marked_rational (machine_marked (hm g hg))⟩

end Automaticity.Async
