import TwoTapes

/-! Explicit endmarkers for asynchronous machines. The two projections of
a legal run are the inputs with exactly one terminal marker on each tape.
Filtering for legality is necessary before erasing the markers. -/
namespace Automaticity.Async
variable {A Q : Type}

def marked (u : List A) : List (Option A) := u.map some ++ [none]

def legal (A : Type) : Language (Option A) := {w | ∃ u, marked u = w}

def eraseMark : Option A → List A
  | none => []
  | some a => [a]

theorem erase_marked (u : List A) : (marked u).flatMap eraseMark = u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change (some a :: marked u).flatMap eraseMark = a :: u
    rw [List.flatMap_cons,ih]
    rfl

theorem regular_legal [Finite A] : (legal A).IsRegular := by
  have h (u : List A) : u.flatMap (fun a => [some a]) = u.map some := by
    induction u <;> simp_all
  apply regular_congr ((regular_coded (fun a : A => [some a]) regular_all).mul
    (regular_word [none]))
  intro w
  rw [Language.mem_mul]
  constructor
  · rintro ⟨_,⟨u,_,rfl⟩,s,hs,rfl⟩
    change s = [none] at hs
    exact ⟨u,by rw [hs,h]; rfl⟩
  · rintro ⟨u,rfl⟩
    exact ⟨_,⟨u,trivial,h u⟩,[none],rfl,rfl⟩

/-- An automaton reading interleaved tagged input, with a final marker
on each side. No restrictions on invalid input streams are necessary. -/
def MarkedRelation (R : List A → List A → Prop) : Prop :=
  ∃ T : Language (Option A ⊕ Option A), T.IsRegular ∧
    ∀ u w, R u w ↔ ∃ z ∈ T, tape₁ z = marked u ∧ tape₂ z = marked w

theorem marked_rational [Finite A] {R : List A → List A → Prop} (h : MarkedRelation R) :
    Rational R := by
  obtain ⟨T,ht,spec⟩ := h
  have hr := ht.inf ((regular_pull fstOut (regular_legal (A := A))).inf
    (regular_pull sndOut (regular_legal (A := A))))
  apply rational_runs _ hr (fun c => (fstOut c).flatMap eraseMark)
    (fun c => (sndOut c).flatMap eraseMark)
  intro x y
  simp only [← List.flatMap_assoc]
  rw [spec]
  constructor
  · rintro ⟨z,hz,hx,hy⟩
    refine ⟨z,⟨hz,⟨x,hx.symm⟩,⟨y,hy.symm⟩⟩,?_,?_⟩
    · exact (congrArg (List.flatMap eraseMark) hx).trans (erase_marked x)
    · exact (congrArg (List.flatMap eraseMark) hy).trans (erase_marked y)
  · rintro ⟨z,⟨hz,⟨u,eu⟩,⟨w,ew⟩⟩,rfl,rfl⟩
    change marked u = z.flatMap fstOut at eu
    change marked w = z.flatMap sndOut at ew
    exact ⟨z,hz,by rw [← eu,erase_marked]; exact eu.symm,
      by rw [← ew,erase_marked]; exact ew.symm⟩

end Automaticity.Async
