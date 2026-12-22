import Endmarkers

/-! Synchronous automaticity with the usual right-padded convolution.
Padding (none) occurs only after the shorter word has ended. -/
namespace Automaticity.Async
variable {A G : Type} [Group G]

def convolution : List A → List A → List (Option A × Option A)
  | [], [] => []
  | a::u, [] => (some a,none) :: convolution u []
  | [], b::w => (none,some b) :: convolution [] w
  | a::u, b::w => (some a,some b) :: convolution u w

theorem convolution_tapes (u w : List A) :
    (convolution u w).flatMap (fun x => eraseMark x.1) = u ∧
    (convolution u w).flatMap (fun x => eraseMark x.2) = w := by
  induction u generalizing w with
  | nil =>
    induction w with
    | nil => simp [convolution]
    | cons b w ih =>
      rw [convolution,List.flatMap_cons,List.flatMap_cons,ih.1,ih.2]
      exact ⟨rfl,rfl⟩
  | cons a u ih =>
    cases w <;> rw [convolution,List.flatMap_cons,List.flatMap_cons,(ih _).1,(ih _).2] <;>
      exact ⟨rfl,rfl⟩

def padded (R : List A → List A → Prop) : Language (Option A × Option A) :=
  {z | ∃ u w, R u w ∧ convolution u w = z}

def Automatic (G : Type) [Group G] : Prop :=
  ∃ (A : Type) (_ : Finite A) (v : A → G) (L : Language A),
    L.IsRegular ∧ covers v L ∧ ∀ g ∈ generators v, (padded (multRel v L g)).IsRegular

theorem padded_rational [Finite A] {R : List A → List A → Prop}
    (h : (padded R).IsRegular) : Rational R := by
  apply rational_runs _ h (fun x => eraseMark x.1) (fun x => eraseMark x.2)
  intro x y
  constructor
  · intro hr
    exact ⟨_,⟨x,y,hr,rfl⟩,convolution_tapes x y⟩
  · rintro ⟨_,⟨u,w,hr,rfl⟩,rfl,rfl⟩
    rw [(convolution_tapes u w).1,(convolution_tapes u w).2]
    exact hr

theorem automatic_quasi (h : Automatic G) : QuasiAutomatic G := by
  obtain ⟨A,inst,v,L,hl,hc,hm⟩ := h
  exact ⟨A,inst,v,L,hl,hc,fun g hg => padded_rational (hm g hg)⟩

end Automaticity.Async
