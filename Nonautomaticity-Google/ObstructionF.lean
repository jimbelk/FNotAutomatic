import Obstruction

/-! Theorem 2 with FReal.F's usual multiplication. Inversion into the
opposite group is multiplicative. It relabels each letter by its inverse
without changing the order of the letters or the prefix indices. -/
noncomputable section
namespace Automaticity.Line
open FReal Set

abbrev standardLetter (s : S) : F := s.val

def toRight : F ≃* G := MulEquiv.inv' F

theorem flipWord_involutive : Function.Involutive (List.map flipLetter) := by
  intro w
  rw [List.map_map,show flipLetter ∘ flipLetter = id from funext flip_flip,List.map_id]

theorem ev_flipWord (w : Word) :
    ev (w.map flipLetter) = toRight (val standardLetter w) := by
  unfold ev val
  rw [map_list_prod,List.map_map,List.map_map]
  rfl

theorem prefixSet_flipWord (w : Word) :
    prefixSet letter (w.map flipLetter) = toRight '' prefixSet standardLetter w := by
  have eq (i : ℕ) :
      vertex letter (w.map flipLetter) i = toRight (vertex standardLetter w i) := by
    rw [vertex,← List.map_take,vertex]
    exact ev_flipWord _
  ext g
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [List.length_map] at hi
    exact ⟨_,⟨i,hi,rfl⟩,(eq i).symm⟩
  · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
    exact ⟨i,by rwa [List.length_map],eq i⟩

theorem directedBound_toRight {U V : Set F} {k : ℕ}
    (h : directedBound standardLetter U V k) :
    directedBound letter (toRight '' U) (toRight '' V) k := by
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨f,hf,w,hw,e⟩ := h g hg
  refine ⟨_,⟨f,hf,rfl⟩,w.map flipLetter,by rwa [List.length_map],?_⟩
  change ev (w.map flipLetter) = _
  rw [ev_flipWord,e,map_mul,map_inv]

theorem hausdorffLE_flipWord {u v : Word} {k : ℕ}
    (h : hausdorffLE standardLetter (prefixSet standardLetter u) (prefixSet standardLetter v) k) :
    hausdorffLE letter (prefixSet letter (u.map flipLetter)) (prefixSet letter (v.map flipLetter)) k := by
  rw [prefixSet_flipWord,prefixSet_flipWord]
  exact ⟨directedBound_toRight h.1,directedBound_toRight h.2⟩

def flippedLanguage (L : Language S) : Language S := List.map flipLetter ⁻¹' L

theorem regularNormal_flipWord {L : Language S} (hn : RegularNormal standardLetter L) :
    RegularNormal letter (flippedLanguage L) := by
  obtain ⟨⟨Q,inst,M,rfl⟩,normal⟩ := hn
  refine ⟨⟨Q,inst,M.comap flipLetter,M.accepts_comap flipLetter⟩,?_⟩
  intro g
  obtain ⟨u,⟨hu,eu⟩,unique⟩ := normal (toRight.symm g)
  refine ⟨u.map flipLetter,⟨?_,?_⟩,?_⟩
  · change (u.map flipLetter).map flipLetter ∈ M.accepts
    rwa [flipWord_involutive u]
  · change ev (u.map flipLetter) = g
    rw [ev_flipWord,eu,MulEquiv.apply_symm_apply]
  · rintro v ⟨hv,evg⟩
    have e : val standardLetter (v.map flipLetter) = toRight.symm g := by
      apply toRight.injective
      rw [← ev_flipWord,flipWord_involutive v,MulEquiv.apply_symm_apply]
      exact evg
    apply flipWord_involutive.injective
    rw [flipWord_involutive u]
    exact unique _ ⟨hv,e⟩

/-- Theorem 2 for the standard alphabet with products evaluated directly
in FReal.F. The relative element is computed in that group throughout. -/
theorem obstruction_F (L : Language S) (hn : RegularNormal standardLetter L) :
    ¬ ∃ K : F → ℕ, ∀ u ∈ L, ∀ v ∈ L,
      hausdorffLE standardLetter (prefixSet standardLetter u) (prefixSet standardLetter v)
        (K ((val standardLetter u)⁻¹ * val standardLetter v)) := by
  rintro ⟨K,hK⟩
  apply obstruction (flippedLanguage L) (regularNormal_flipWord hn)
  refine ⟨fun g => K (toRight.symm g),?_⟩
  intro u hu v hv
  have h := hausdorffLE_flipWord (hK (u.map flipLetter) hu (v.map flipLetter) hv)
  rw [flipWord_involutive u,flipWord_involutive v] at h
  have e (w : Word) : toRight.symm (ev w) = val standardLetter (w.map flipLetter) := by
    apply toRight.injective
    rw [MulEquiv.apply_symm_apply,← ev_flipWord,flipWord_involutive w]
  simpa only [map_mul,map_inv,e u,e v] using h

end Automaticity.Line
