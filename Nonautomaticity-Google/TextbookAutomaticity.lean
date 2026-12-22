import AsyncMachines

/-! Equivalence with the five-part, partial two-tape automata of
Word Processing in Groups, Chapter 7. The positive control allows
arbitrarily long runs on one tape. The independent nondeterministic
test only prescribes the behavior of multipliers on accepted words. -/
open Automaticity Automaticity.Async
namespace SemanticAudit

variable {A Q H : Type} [Group H]

-- Allow all partial machines with a five-way partition, even if they
-- violate some of the standard restrictions on the targets of edges.
inductive Phase
  | left | right | onlyLeft | onlyRight | final

structure Book (A Q : Type) where
  start : Q
  phase : Q → Phase
  step : Q → Option A → Option Q

def CanL (p : Phase) := p = .left ∨ p = .onlyLeft
def CanR (p : Phase) := p = .right ∨ p = .onlyRight

inductive Runs (M : Book A Q) : Q → List (Option A) → List (Option A) → Prop
  | halt {q} (hq : M.phase q = .final) : Runs M q [] []
  | first {q r x y a} (hq : CanL (M.phase q)) (edge : M.step q a = some r)
      (tail : Runs M r x y) : Runs M q (a :: x) y
  | second {q r x y a} (hq : CanR (M.phase q)) (edge : M.step q a = some r)
      (tail : Runs M r x y) : Runs M q x (a :: y)

def headLeft : Phase → Bool
  | .left | .onlyLeft => true
  | _ => false

def advance (M : Book A Q) (q : Q) (a : Option A) : Option Q :=
  match M.phase q with
  | .final => none
  | _ => M.step q a

def completedReader (M : Book A Q) : Reader A (Option Q) where
  start := some M.start
  accept := {x | ∃ q, x = some q ∧ M.phase q = .final}
  left := fun x => x.elim false (fun q => headLeft (M.phase q))
  step := fun x a => x.bind (fun q => advance M q a)

theorem toReader {M : Book A Q} {q x y} (h : Runs M q x y) :
    Reads (completedReader M) (some q) x y := by
  induction h with
  | halt hq => exact .done ⟨_,rfl,hq⟩
  | @first q r x y a hq edge _ ih =>
    apply Reads.first
    · rcases hq with h|h <;> simp [completedReader,h,headLeft]
    · change Reads _ (advance M q a) _ _
      rcases hq with h|h <;> simpa [advance,h,edge] using ih
  | @second q r x y a hq edge _ ih =>
    apply Reads.second
    · rcases hq with h|h <;> simp [completedReader,h,headLeft]
    · change Reads _ (advance M q a) _ _
      rcases hq with h|h <;> simpa [advance,h,edge] using ih

theorem fromReader {M : Book A Q} {q x y} (h : Reads (completedReader M) q x y) :
    ∃ r, q = some r ∧ Runs M r x y := by
  induction h with
  | done hq =>
    obtain ⟨r,e,h⟩ := hq
    exact ⟨r,e,.halt h⟩
  | @first q a x y b _ ih =>
    obtain ⟨r,e,h⟩ := ih
    cases q with
    | none => cases e
    | some q =>
      change headLeft (M.phase q) = true at b
      change advance M q a = some r at e
      refine ⟨q,rfl,Runs.first (r:=r) ?_ ?_ h⟩ <;>
        cases hh : M.phase q <;> simp_all [CanL,headLeft,advance]
  | @second q a x y b _ ih =>
    obtain ⟨r,e,h⟩ := ih
    cases q with
    | none => cases e
    | some q =>
      change headLeft (M.phase q) = false at b
      change advance M q a = some r at e
      refine ⟨q,rfl,Runs.second (r:=r) ?_ ?_ h⟩ <;>
        cases hh : M.phase q <;> simp_all [CanR,headLeft,advance]

theorem complete_iff (M : Book A Q) (q : Q) (x y : List (Option A)) :
    Runs M q x y ↔ Reads (completedReader M) (some q) x y := by
  refine ⟨toReader,?_⟩
  intro h
  obtain ⟨r,e,t⟩ := fromReader h
  exact (Option.some.inj e).symm ▸ t

-- The partition and arrow table of the sorted two-tape automaton.
def Sorted (M : Book A Q) : Prop :=
  (M.phase M.start = .left ∨ M.phase M.start = .right) ∧
  (∃! q, M.phase q = .final) ∧
  ∀ q a r, M.step q a = some r →
    match M.phase q, a with
    | .left, some _ | .right, some _ => M.phase r = .left ∨ M.phase r = .right
    | .left, none => M.phase r = .onlyRight
    | .right, none => M.phase r = .onlyLeft
    | .onlyLeft, some _ => M.phase r = .onlyLeft
    | .onlyRight, some _ => M.phase r = .onlyRight
    | .onlyLeft, none | .onlyRight, none => M.phase r = .final
    | .final, _ => False

inductive Zone (Q : Type)
  | both (q : Q)
  | onlyL (q : Q)
  | onlyR (q : Q)
  | stop
  deriving Fintype

def part (M : Reader A Q) : Zone Q → Phase
  | .both q => if M.left q then .left else .right
  | .onlyL _ => .onlyLeft
  | .onlyR _ => .onlyRight
  | .stop => .final

noncomputable def edge (M : Reader A Q) : Zone Q → Option A → Option (Zone Q) := by
  classical
  exact fun z a =>
    match z, a with
    | .both q, some b => some (.both (M.step q (some b)))
    | .both q, none => if M.left q then some (.onlyR (M.step q none))
        else some (.onlyL (M.step q none))
    | .onlyL q, some b => if M.left q then some (.onlyL (M.step q (some b))) else none
    | .onlyR q, some b => if M.left q then none else some (.onlyR (M.step q (some b)))
    | .onlyL q, none => if M.left q = true ∧ M.step q none ∈ M.accept then some .stop else none
    | .onlyR q, none => if M.left q = false ∧ M.step q none ∈ M.accept then some .stop else none
    | .stop, _ => none

noncomputable def sortReader (M : Reader A Q) : Book A (Zone Q) :=
  ⟨.both M.start,part M,edge M⟩

theorem sorted_ok (M : Reader A Q) : Sorted (sortReader M) := by
  classical
  refine ⟨?_,⟨.stop,rfl,?_⟩,?_⟩
  · cases h : M.left M.start <;> simp [sortReader,part,h]
  · intro z hz
    cases z <;> simp [sortReader,part] at hz ⊢
    split at hz <;> cases hz
  · intro z a r h
    change edge M z a = some r at h
    cases z with
    | stop => cases a <;> cases h
    | both q =>
      cases a with
      | none =>
        cases b : M.left q <;> simp [edge,b] at h <;> subst r <;> simp [sortReader,part,b]
      | some x =>
        have e : Zone.both (M.step q (some x)) = r := Option.some.inj h
        subst r
        cases b : M.left q <;> cases c : M.left (M.step q (some x)) <;>
          simp [sortReader,part,b,c]
    | onlyL q =>
      cases a <;> unfold edge at h <;> dsimp only at h <;>
        split at h <;> cases h <;> rfl
    | onlyR q =>
      cases a <;> unfold edge at h <;> dsimp only at h <;>
        split at h <;> cases h <;> rfl

theorem phases_exclusive {p} (l : CanL p) (r : CanR p) : False := by
  rcases l with h|h <;> rcases r with k|k <;> cases h <;> cases k

theorem peelL {M : Book A Q} {q a x y} (b : CanL (M.phase q)) :
    Runs M q (a::x) y ↔ ∃ r, M.step q a = some r ∧ Runs M r x y := by
  constructor
  · intro h
    cases h with
    | first _ e t => exact ⟨_,e,t⟩
    | second c _ _ => exact (phases_exclusive b c).elim
  · rintro ⟨r,e,t⟩
    exact .first b e t

theorem peelR {M : Book A Q} {q a x y} (b : CanR (M.phase q)) :
    Runs M q x (a::y) ↔ ∃ r, M.step q a = some r ∧ Runs M r x y := by
  constructor
  · intro h
    cases h with
    | first c _ _ => exact (phases_exclusive c b).elim
    | second _ e t => exact ⟨_,e,t⟩
  · rintro ⟨r,e,t⟩
    exact .second b e t

theorem readsL {M : Reader A Q} {q a x y} (b : M.left q = true) :
    Reads M q (a::x) y ↔ Reads M (M.step q a) x y := by
  refine ⟨?_,fun h => .first b h⟩
  intro h
  cases h with
  | first _ t => exact t
  | second c _ => simp [b] at c

theorem readsR {M : Reader A Q} {q a x y} (b : M.left q = false) :
    Reads M q x (a::y) ↔ Reads M (M.step q a) x y := by
  refine ⟨?_,fun h => .second b h⟩
  intro h
  cases h with
  | first c _ => simp [b] at c
  | second _ t => exact t

theorem stop_iff (M : Reader A Q) (q : Q) : Reads M q [] [] ↔ q ∈ M.accept :=
  ⟨by intro h; cases h; assumption,Reads.done⟩

theorem step_eq (M : Reader A Q) (z : Zone Q) (a : Option A) :
    (sortReader M).step z a = edge M z a := rfl

theorem finishGood (M : Reader A Q) : Runs (sortReader M) .stop [] [] :=
  .halt rfl

theorem onlyL_iff (M : Reader A Q) (q : Q) (u : List A) :
    Runs (sortReader M) (.onlyL q) (marked u) [] ↔ Reads M q (marked u) [] := by
  classical
  have b (r : Q) : CanL ((sortReader M).phase (.onlyL r)) := Or.inr rfl
  induction u generalizing q with
  | nil =>
    change Runs _ _ [none] [] ↔ Reads _ _ [none] []
    rw [peelL (b q),step_eq]
    cases c : M.left q with
    | false =>
      suffices ¬ Reads M q [none] [] by simp [edge,c,this]
      intro h
      cases h with
      | first d _ => simp [c] at d
    | true =>
      rw [readsL c,stop_iff]
      by_cases h : M.step q none ∈ M.accept <;> simp [edge,c,h,finishGood]
  | cons a u ih =>
    change Runs _ _ (some a :: marked u) [] ↔ Reads _ _ (some a :: marked u) []
    rw [peelL (b q),step_eq]
    cases c : M.left q with
    | false =>
      suffices ¬ Reads M q (some a :: marked u) [] by simp [edge,c,this]
      intro h
      cases h with
      | first d _ => simp [c] at d
    | true => rw [readsL c]; simp [edge,c,ih]

theorem onlyR_iff (M : Reader A Q) (q : Q) (w : List A) :
    Runs (sortReader M) (.onlyR q) [] (marked w) ↔ Reads M q [] (marked w) := by
  classical
  have b (r : Q) : CanR ((sortReader M).phase (.onlyR r)) := Or.inr rfl
  induction w generalizing q with
  | nil =>
    change Runs _ _ [] [none] ↔ Reads _ _ [] [none]
    rw [peelR (b q),step_eq]
    cases c : M.left q with
    | true =>
      suffices ¬ Reads M q [] [none] by simp [edge,c,this]
      intro h
      cases h with
      | second d _ => simp [c] at d
    | false =>
      rw [readsR c,stop_iff]
      by_cases h : M.step q none ∈ M.accept <;> simp [edge,c,h,finishGood]
  | cons a w ih =>
    change Runs _ _ [] (some a :: marked w) ↔ Reads _ _ [] (some a :: marked w)
    rw [peelR (b q),step_eq]
    cases c : M.left q with
    | true =>
      suffices ¬ Reads M q [] (some a :: marked w) by simp [edge,c,this]
      intro h
      cases h with
      | second d _ => simp [c] at d
    | false => rw [readsR c]; simp [edge,c,ih]

theorem both_iff (M : Reader A Q) (q : Q) (u w : List A) :
    Runs (sortReader M) (.both q) (marked u) (marked w) ↔
      Reads M q (marked u) (marked w) := by
  classical
  suffices ∀ n : ℕ, ∀ q : Q, ∀ u w : List A, u.length + w.length < n →
      (Runs (sortReader M) (.both q) (marked u) (marked w) ↔
        Reads M q (marked u) (marked w)) from this _ q u w (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro q u w h; omega
  | succ n ih =>
    intro q u w h
    cases c : M.left q with
    | true =>
      have b : CanL ((sortReader M).phase (.both q)) := Or.inl (by simp [sortReader,part,c])
      cases u with
      | nil =>
        change Runs _ _ [none] _ ↔ Reads _ _ [none] _
        rw [peelL b,step_eq,readsL c]
        simp [edge,c,onlyR_iff]
      | cons a u =>
        change Runs _ _ (some a :: marked u) _ ↔ Reads _ _ (some a :: marked u) _
        rw [peelL b,step_eq,readsL c]
        simp [edge]
        exact ih _ u w (by simp only [List.length_cons] at h; omega)
    | false =>
      have b : CanR ((sortReader M).phase (.both q)) := Or.inl (by simp [sortReader,part,c])
      cases w with
      | nil =>
        change Runs _ _ _ [none] ↔ Reads _ _ _ [none]
        rw [peelR b,step_eq,readsR c]
        simp [edge,c,onlyL_iff]
      | cons a w =>
        change Runs _ _ _ (some a :: marked w) ↔ Reads _ _ _ (some a :: marked w)
        rw [peelR b,step_eq,readsR c]
        simp [edge]
        exact ih _ u w (by simp only [List.length_cons] at h; omega)

def SortedRelation (R : List A → List A → Prop) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : Book A Q), Sorted M ∧
    ∀ u w, R u w ↔ Runs M M.start (u.map some ++ [none]) (w.map some ++ [none])

theorem sorted_iff (R : List A → List A → Prop) :
    SortedRelation R ↔ machineRelation R := by
  constructor
  · rintro ⟨Q,fQ,M,_,spec⟩
    exact ⟨Option Q,inferInstance,completedReader M,
      fun u w => (spec u w).trans (complete_iff M _ _ _)⟩
  · rintro ⟨Q,fQ,M,spec⟩
    exact ⟨Zone Q,inferInstance,sortReader M,sorted_ok M,
      fun u w => (spec u w).trans (both_iff M M.start u w).symm⟩


-- The ordinary group definition in generator-indexed, append-one-letter form.
def Textbook (H : Type) [Group H] : Prop :=
  ∃ (A : Type) (_ : Finite A) (v : A → H)
    (P : Type) (_ : Fintype P) (D : DFA A P),
    (∀ g, ∃ u ∈ D.accepts, (u.map v).prod = g) ∧
    ∀ a : Option A, SortedRelation (fun u w =>
      u ∈ D.accepts ∧ w ∈ D.accepts ∧
      ((u ++ a.toList).map v).prod = (w.map v).prod)

theorem append_rel (v : A → H) (L : Language A) (a : Option A) :
    multRel v L (a.toList.map v).prod =
      (fun u w => u ∈ L ∧ w ∈ L ∧ ((u ++ a.toList).map v).prod = (w.map v).prod) := by
  funext u w
  simp only [multRel,val,List.map_append,List.prod_append]

theorem textbook_iff (H : Type) [Group H] :
    Textbook H ↔ AsynchronouslyAutomatic H := by
  constructor
  · rintro ⟨A,inst,v,P,fP,D,cover,hM⟩
    refine ⟨A,inst,v,D.accepts,⟨P,fP,D,rfl⟩,cover,?_⟩
    intro g hg
    have ex : ∃ a : Option A, (a.toList.map v).prod = g := by
      rcases hg with h | ⟨b,rfl⟩
      · exact ⟨none,h.symm⟩
      · exact ⟨some b,by simp⟩
    obtain ⟨a,rfl⟩ := ex
    rw [append_rel v D.accepts a]
    exact (sorted_iff _).mp (hM a)
  · rintro ⟨A,inst,v,_,⟨P,fP,D,rfl⟩,cover,hM⟩
    refine ⟨A,inst,v,P,fP,D,cover,?_⟩
    intro a
    have hg : (a.toList.map v).prod ∈ generators v := by
      cases a with
      | none => exact Set.mem_insert _ _
      | some b =>
        rw [show ((some b).toList.map v).prod = v b by simp]
        exact Set.mem_insert_of_mem _ ⟨b,rfl⟩
    apply (sorted_iff _).mpr
    rw [← append_rel v D.accepts a]
    exact hM _ hg

theorem transportTextbook {K : Type} [Group K] (e : H ≃* K) (h : Textbook H) :
    Textbook K := by
  obtain ⟨A,inst,v,P,fP,D,cover,hM⟩ := h
  have word (u : List A) : (u.map (e ∘ v)).prod = e ((u.map v).prod) := by
    rw [map_list_prod,List.map_map]
  refine ⟨A,inst,e ∘ v,P,fP,D,?_,?_⟩
  · intro g
    obtain ⟨u,hu,eq⟩ := cover (e.symm g)
    exact ⟨u,hu,by rw [word,eq,e.apply_symm_apply]⟩
  · intro a
    simpa only [word,e.injective.eq_iff] using hM a

-- Positive control. Each tape is read in its entirety, left before
-- right, and both alphabets contain one generator representing 1.
def control : Reader Unit (Option Bool) where
  start := some true
  accept := {none}
  left q := q.getD false
  step q a := match q,a with
    | some true, none => some false
    | some false, none => none
    | _,_ => q

theorem all_pairs (u w : List Unit) :
    Reads control control.start (marked u) (marked w) := by
  have right : Reads control (some false) [] (marked w) := by
    induction w with
    | nil => exact .second rfl (.done rfl)
    | cons a w ih => exact .second rfl ih
  induction u with
  | nil => exact .first rfl right
  | cons a u ih => exact .first rfl ih

theorem control_group : AsynchronouslyAutomatic Unit := by
  refine ⟨Unit,inferInstance,fun _ => (),⊤,regular_all,?_,?_⟩
  · intro g
    exact ⟨[],trivial,Subsingleton.elim _ _⟩
  · intro g _
    refine ⟨Option Bool,inferInstance,control,?_⟩
    exact fun u w => ⟨fun _ => all_pairs u w,fun _ => ⟨trivial,trivial,Subsingleton.elim _ _⟩⟩



-- One edge reads one symbol on one tape. Both endpoints, both directions
-- and all target states may be nondeterministic.
abbrev Machine (A Q : Type) := NFA (Option A ⊕ Option A) Q

inductive Walk (M : Machine A Q) : Q → List (Option A) → List (Option A) → Prop
  | halt {q} (hq : q ∈ M.accept) : Walk M q [] []
  | l {q r x y a} (edge : r ∈ M.step q (.inl a)) (tail : Walk M r x y) :
      Walk M q (a :: x) y
  | r {q r x y a} (edge : r ∈ M.step q (.inr a)) (tail : Walk M r x y) :
      Walk M q x (a :: y)

def acceptsPair (M : Machine A Q) (u w : List A) : Prop :=
  ∃ q ∈ M.start, Walk M q (u.map some ++ [none]) (w.map some ++ [none])

theorem leftToPath {M : Machine A Q} {q x y} (h : Walk M q x y) :
    ∃ z t, t ∈ M.accept ∧ Nonempty (M.Path q t z) ∧ tape₁ z = x ∧ tape₂ z = y := by
  induction h with
  | @halt q hq => exact ⟨[],q,hq,⟨.nil _⟩,rfl,rfl⟩
  | @l q r x y a he _ ih =>
    obtain ⟨z,t,ht,⟨p⟩,rfl,rfl⟩ := ih
    exact ⟨.inl a :: z,t,ht,⟨.cons r q t _ z he p⟩,rfl,rfl⟩
  | @r q r x y a he _ ih =>
    obtain ⟨z,t,ht,⟨p⟩,rfl,rfl⟩ := ih
    exact ⟨.inr a :: z,t,ht,⟨.cons r q t _ z he p⟩,rfl,rfl⟩

theorem pathToLeft {M : Machine A Q} {q t z} (p : M.Path q t z) (ht : t ∈ M.accept) :
    Walk M q (tape₁ z) (tape₂ z) := by
  induction p with
  | nil _ => exact .halt ht
  | cons r q t a z e _ ih =>
    cases a with
    | inl a => exact .l e (ih ht)
    | inr a => exact .r e (ih ht)

theorem nfaMarked [Fintype Q] (M : Machine A Q) : MarkedRelation (acceptsPair M) := by
  classical
  refine ⟨M.accepts,⟨Set Q,inferInstance,M.toDFA,NFA.toDFA_correct⟩,?_⟩
  intro u w
  constructor
  · rintro ⟨q,hq,h⟩
    obtain ⟨z,t,ht,p,e,f⟩ := leftToPath h
    exact ⟨z,NFA.accepts_iff_exists_path.mpr ⟨q,hq,t,ht,p⟩,e,f⟩
  · rintro ⟨z,hz,e,f⟩
    obtain ⟨q,hq,t,ht,⟨p⟩⟩ := NFA.accepts_iff_exists_path.mp hz
    refine ⟨q,hq,?_⟩
    change Walk M q (marked u) (marked w)
    rw [← e,← f]
    exact pathToLeft p ht

-- Read only pairs in the word acceptor, allowing arbitrary behavior outside.
def Test (H : Type) [Group H] : Prop :=
  ∃ (A : Type) (_ : Finite A) (v : A → H)
    (P : Type) (_ : Fintype P) (D : DFA A P),
    (∀ g, ∃ u ∈ D.accepts, (u.map v).prod = g) ∧
    ∀ a : Option A, ∃ (Q : Type) (_ : Fintype Q) (M : Machine A Q),
      ∀ u ∈ D.accepts, ∀ w ∈ D.accepts,
      acceptsPair M u w ↔ (u.map v).prod * (a.map v).getD 1 = (w.map v).prod

theorem restrict_pair [Finite A] {L : Language A} (hl : L.IsRegular)
    {R : List A → List A → Prop} (hr : Rational R) :
    Rational (fun u w => u ∈ L ∧ w ∈ L ∧ R u w) := by
  obtain ⟨T,ht,spec⟩ := hr
  refine ⟨_,ht.inf ((regular_pull fstOut hl).inf (regular_pull sndOut hl)),?_⟩
  intro u w
  constructor
  · rintro ⟨hu,hw,h⟩
    obtain ⟨z,hz,rfl,rfl⟩ := (spec _ _).mp h
    exact ⟨z,⟨hz,hu,hw⟩,rfl,rfl⟩
  · rintro ⟨z,⟨hz,hu,hw⟩,rfl,rfl⟩
    exact ⟨hu,hw,(spec _ _).mpr ⟨z,hz,rfl,rfl⟩⟩

theorem checkTest (h : Test H) : QuasiAutomatic H := by
  obtain ⟨A,inst,v,P,fP,D,cover,hM⟩ := h
  have hl : D.accepts.IsRegular := ⟨P,fP,D,rfl⟩
  refine ⟨A,inst,v,D.accepts,hl,cover,?_⟩
  intro g hg
  have ex : ∃ a : Option A, (a.map v).getD 1 = g := by
    rcases hg with h | ⟨b,rfl⟩
    · exact ⟨none,h.symm⟩
    · exact ⟨some b,rfl⟩
  obtain ⟨a,rfl⟩ := ex
  obtain ⟨Q,fQ,M,spec⟩ := hM a
  have e : multRel v D.accepts ((a.map v).getD 1) =
      fun u w => u ∈ D.accepts ∧ w ∈ D.accepts ∧ acceptsPair M u w := by
    funext u w
    apply propext
    exact ⟨fun ⟨hu,hw,eq⟩ => ⟨hu,hw,(spec u hu w hw).mpr eq⟩,
      fun ⟨hu,hw,h⟩ => ⟨hu,hw,(spec u hu w hw).mp h⟩⟩
  rw [e]
  exact restrict_pair hl (marked_rational (nfaMarked M))

theorem transportTest {K : Type} [Group K] (e : H ≃* K) (h : Test H) : Test K := by
  obtain ⟨A,inst,v,P,fP,D,cover,hM⟩ := h
  have word (u : List A) : (u.map (e ∘ v)).prod = e ((u.map v).prod) := by
    rw [map_list_prod,List.map_map]
  have entry (a : Option A) : (a.map (e ∘ v)).getD 1 = e ((a.map v).getD 1) := by
    cases a with
    | none => exact (map_one e).symm
    | some _ => rfl
  refine ⟨A,inst,e ∘ v,P,fP,D,?_,?_⟩
  · intro g
    obtain ⟨u,hu,eq⟩ := cover (e.symm g)
    exact ⟨u,hu,by rw [word,eq,e.apply_symm_apply]⟩
  · intro a
    obtain ⟨Q,fQ,M,spec⟩ := hM a
    refine ⟨Q,fQ,M,?_⟩
    intro u hu w hw
    rw [spec u hu w hw,word,word,entry,← map_mul,e.injective.eq_iff]

end SemanticAudit
