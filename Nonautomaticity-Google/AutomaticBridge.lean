import LexSelector
import MultiplierCoding
import MultiplierBounds

/-! A direct route to the obstruction, avoiding both bounded-delay
normalization and the change-of-generators theorem for automatic groups.
We only translate the multiplier relations of the original generators. -/
namespace Automaticity.Async
variable {A B G : Type} [Group G]

theorem normal_comparison [Finite B] (d : B → G)
    (surj : Function.Surjective (val d)) (h : QuasiAutomatic G) :
    ∃ L : Language B, RegularNormal d L ∧ ∃ K : G → ℕ, ∀ u ∈ L, ∀ w ∈ L,
      hausdorffLE d (prefixSet d u) (prefixSet d w) (K ((val d u)⁻¹ * val d w)) := by
  obtain ⟨A,inst,v,L,hl,hc,hm⟩ := h
  choose f ef using fun a => surj (v a)
  have hc' := covers_coded ef hc
  have hr (g) (hg : g ∈ generators v) := rational_coded ef (hm g hg)
  obtain ⟨N,hn,sub⟩ := regular_selector (regular_coded f hl) hc' (hr 1 (Set.mem_insert _ _))
  have gen : Function.Surjective (val v) := by
    intro g
    obtain ⟨w,_,e⟩ := hc g
    exact ⟨w,e⟩
  have hb := all_bounded hc' gen (fun g hg => rational_bounded surj (hr g hg))
  unfold bounded at hb
  choose K hK using hb
  exact ⟨N,hn,K,fun u hu w hw => hK _ u w ⟨sub u hu,sub w hw,by rw [mul_inv_cancel_left]⟩⟩

end Automaticity.Async
