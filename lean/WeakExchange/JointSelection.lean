-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-! # Choosing a preimage in a compact parameter space

A compact metric space can be parametrized by the Cantor set. The
least parameter in a nonempty fiber is measurable because each
sublevel set is the inverse image of a compact set.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open Set

theorem measurable_compact_lift {X K Y : Type*} [MeasurableSpace X]
    [MetricSpace K] [CompactSpace K] [Nonempty K] [MeasurableSpace K] [BorelSpace K]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (p : K → Y) (hp : Continuous p) (f : X → Y) (hf : Measurable f)
    (h : ∀ x, ∃ k, p k = f x) :
    ∃ g : X → K, Measurable g ∧ ∀ x, p (g x) = f x := by
  have : CompactSpace ↥cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  obtain ⟨u,hu,hs⟩ := exists_nat_bool_continuous_surjective_of_compact K
  let q := u ∘ cantorSetHomeomorphNatToBool
  have hq : Continuous q := hu.comp cantorSetHomeomorphNatToBool.continuous
  have hqs : Function.Surjective q := hs.comp cantorSetHomeomorphNatToBool.surjective
  let r := p ∘ q
  have hr : Continuous r := hp.comp hq
  have he (x : X) : ∃ z : ↥cantorSet, r z = f x ∧ ∀ w, r w = f x → z.val ≤ w.val := by
    have hc : IsCompact {z | r z = f x} := (isClosed_eq hr continuous_const).isCompact
    have hn : {z | r z = f x}.Nonempty := by
      obtain ⟨k,hk⟩ := h x
      obtain ⟨z,hz⟩ := hqs k
      exact ⟨z,show p (q z) = f x by rw [hz,hk]⟩
    obtain ⟨z,hz,hm⟩ := hc.exists_isMinOn hn (continuous_subtype_val.continuousOn)
    exact ⟨z,hz,fun w hw => hm hw⟩
  choose z hz hzmin using he
  have hm : Measurable (fun x => (z x).val) := by
    refine measurable_of_Iic fun t => ?_
    have hc : IsCompact {w : ↥cantorSet | w.val ≤ t} :=
      (isClosed_le continuous_subtype_val continuous_const).isCompact
    have hset : (fun x => (z x).val) ⁻¹' Iic t = f ⁻¹' (r '' {w : ↥cantorSet | w.val ≤ t}) := by
      ext x
      constructor
      · intro hxt
        exact ⟨z x,hxt,hz x⟩
      · rintro ⟨w,hw,heq⟩
        exact (hzmin x w heq).trans hw
    rw [hset]
    exact hf (hc.image hr).isClosed.measurableSet
  have hz' : Measurable z := hm.subtype_mk
  exact ⟨q ∘ z,hq.measurable.comp hz',hz⟩

end WeakExchange.JointState
