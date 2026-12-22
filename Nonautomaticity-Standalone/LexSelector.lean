import FiniteNames

/-! Regular choice for the fibres of a rational equality relation.
After pruning, each fibre is finite. To detect a lexicographic competitor
we split at the first difference. For each reachable state of the
pruned language one fixed prefix suffices, by left cancellation. -/
namespace Automaticity.Async
variable {A G : Type} [Group G] {v : A → G} {L U : Language A}

def starts (a : A) : Language A := {w | ∃ t, w = a :: t}

theorem regular_starts (a : A) : (starts a).IsRegular := by
  apply regular_congr ((Language.isRegular_singleton_char a).mul regular_all)
  intro w
  rw [Language.mem_mul]
  constructor
  · rintro ⟨x,hx,y,_,rfl⟩
    change x = [a] at hx
    exact ⟨y,by rw [hx]; rfl⟩
  · rintro ⟨t,rfl⟩
    exact ⟨[a],rfl,t,trivial,rfl⟩

section Ordered
variable [LinearOrder A]

def earlier (a : A) : Language A := {w | w = [] ∨ ∃ b, b < a ∧ w ∈ starts b}

theorem regular_earlier [Finite A] (a : A) : (earlier a).IsRegular := by
  have hf : {b | b < a}.Finite := Set.toFinite _
  exact Language.isRegular_one.add (regular_union hf starts (fun b _ => regular_starts b))

theorem lex_split (u w : List A) :
    w < u ↔ ∃ a p s t, p ++ s = u ∧ p ++ t = w ∧ s ∈ starts a ∧ t ∈ earlier a := by
  constructor
  · induction u generalizing w with
    | nil => exact fun h => (List.not_lt_nil w h).elim
    | cons a u ih =>
      cases w with
      | nil => exact fun _ => ⟨a,[],_,[],rfl,rfl,⟨u,rfl⟩,Or.inl rfl⟩
      | cons b w =>
        intro hlt
        rcases List.cons_lt_cons_iff.mp hlt with h | ⟨rfl,h⟩
        · exact ⟨a,[],_,_,rfl,rfl,⟨u,rfl⟩,Or.inr ⟨b,h,w,rfl⟩⟩
        · obtain ⟨c,p,s,t,rfl,rfl,hs,ht⟩ := ih w h
          exact ⟨c,b::p,s,t,rfl,rfl,hs,ht⟩
  · rintro ⟨a,p,s,t,rfl,rfl,⟨r,rfl⟩,ht⟩
    induction p with
    | nil =>
      rcases ht with rfl | ⟨b,hb,y,rfl⟩
      · exact List.nil_lt_cons _ _
      · exact List.cons_lt_cons_iff.mpr (Or.inl hb)
    | cons c p ih => exact List.cons_lt_cons_self.mpr ih

def badSuffix (v : A → G) (U : Language A) (a : A) (p : List A) : Language A :=
  {s | s ∈ starts a ∧ p ++ s ∈ U ∧
    ∃ t ∈ earlier a, p ++ t ∈ U ∧ val v s = val v t}

theorem regular_badSuffix [Finite A] (he : Rational (multRel v L 1))
    (hu : U.IsRegular) (sub : ∀ w ∈ U, w ∈ L) (a : A) (p : List A) :
    (badSuffix v U a p).IsRegular := by
  have proj := regular_projection he (hu.inf ((regular_word p).mul (regular_earlier a)))
  apply regular_congr ((regular_starts a).inf (regular_tail p (hu.inf proj)))
  intro s
  constructor
  · rintro ⟨hs,hps,w,⟨hw,hwt⟩,_,_,e⟩
    obtain ⟨x,hx,t,ht,rfl⟩ := Language.mem_mul.mp hwt
    change x = p at hx
    subst x
    rw [mul_one,val_append,val_append] at e
    exact ⟨hs,hps,t,ht,hw,mul_left_cancel e⟩
  · rintro ⟨hs,hps,t,ht,hpt,e⟩
    exact ⟨hs,hps,p ++ t,⟨hpt,Language.mem_mul.mpr ⟨p,rfl,t,ht,rfl⟩⟩,
      sub _ hps,sub _ hpt,by rw [mul_one,val_append,val_append,e]⟩

def dominated (v : A → G) (U : Language A) : Language A :=
  {u | u ∈ U ∧ ∃ w ∈ U, val v u = val v w ∧ w < u}

theorem regular_dominated [Finite A] (he : Rational (multRel v L 1))
    (hu : U.IsRegular) (sub : ∀ w ∈ U, w ∈ L) :
    (dominated v U).IsRegular := by
  let T (a : A) : Language A := {u | ∃ p s, p ++ s = u ∧ s ∈ badSuffix v U a p}
  have ht (a : A) : (T a).IsRegular := by
    obtain ⟨Q,inst,D,e⟩ := hu
    apply regular_split D _ (regular_badSuffix he ⟨Q,inst,D,e⟩ sub a)
    intro p r h s
    change (s ∈ starts a ∧ p ++ s ∈ U ∧ ∃ t ∈ earlier a, p ++ t ∈ U ∧ val v s = val v t) ↔
      (s ∈ starts a ∧ r ++ s ∈ U ∧ ∃ t ∈ earlier a, r ++ t ∈ U ∧ val v s = val v t)
    simp only [← e,same_state D h]
  apply regular_congr (regular_union Set.finite_univ T (fun a _ => ht a))
  intro u
  constructor
  · rintro ⟨a,_,p,s,rfl,hs,hps,t,ht,hpt,e⟩
    exact ⟨hps,p ++ t,hpt,by rw [val_append,val_append,e],
      (lex_split _ _).mpr ⟨a,p,s,t,rfl,rfl,hs,ht⟩⟩
  · rintro ⟨hu,w,hw,e,hlt⟩
    obtain ⟨a,p,s,t,rfl,rfl,hs,ht'⟩ := (lex_split _ _).mp hlt
    rw [val_append,val_append] at e
    exact ⟨a,Set.mem_univ _,p,s,rfl,hs,hu,t,ht',hw,mul_left_cancel e⟩

end Ordered

/-- No normal-form assumption is needed on the input language. -/
theorem regular_selector [Finite A] (hl : L.IsRegular) (hc : covers v L)
    (he : Rational (multRel v L 1)) :
    ∃ N : Language A, RegularNormal v N ∧ ∀ w ∈ N, w ∈ L := by
  classical
  let := Fintype.ofFinite A
  let := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  obtain ⟨_,⟨Q,inst,D,rfl⟩,spec⟩ := he
  let U := pruned v L (Fintype.card Q)
  have hu : U.IsRegular := regular_pruned v hl _
  have sub : ∀ w ∈ U, w ∈ L := fun _ h => h.1
  have hd := regular_dominated (v := v) ⟨_,⟨Q,inst,D,rfl⟩,spec⟩ hu sub
  refine ⟨U ⊓ (dominated v U)ᶜ,⟨hu.inf hd.compl,?_⟩,fun w h => sub w h.1⟩
  intro g
  obtain ⟨w,hw,ew⟩ := covers_pruned hc (Fintype.card Q) g
  obtain ⟨u,⟨hu',eu⟩,hmin⟩ := (finite_names D spec hc g).exists_minimal ⟨w,hw,ew⟩
  refine ⟨u,⟨⟨hu',?_⟩,eu⟩,?_⟩
  · rintro ⟨_,t,ht,e,lt⟩
    exact lt.not_ge (hmin ⟨ht,e.symm.trans eu⟩ lt.le)
  · rintro t ⟨⟨ht,hnd⟩,et⟩
    have le : t ≤ u := le_of_not_gt fun h => hnd ⟨ht,u,hu',et.trans eu.symm,h⟩
    exact le_antisymm le (hmin ⟨ht,et⟩ le)

end Automaticity.Async
