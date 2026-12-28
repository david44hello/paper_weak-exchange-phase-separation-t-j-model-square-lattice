-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Crude55HopOne
import Mathlib

/-!
# The labels of the far cells integrate out (`SquareTJ.CrudeLocalAmp`)

For cells `A₀ ⊆ A` the amplitude with the labels of `A` is the component of the amplitude with the
labels of `A₀` on the product vector of the other cells. The product vectors of the other cells
resolve the identity.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeLocal

open HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory WeakExchange WeakExchange.Wall SquareTJ.Crude55
open scoped BigOperators Matrix ComplexConjugate

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- The component on a product vector is taken in two steps. -/
lemma partialInner_two {T₀ T₁ : Finset V} (hd : Disjoint T₀ T₁) (ρ₀ ρ₁ Ψ : Cfg V → ℂ)
    (h₁ : ∀ σ τ : Cfg V, (∀ z ∈ T₁, σ z = τ z) → ρ₁ σ = ρ₁ τ) :
    partialInner (T₀ ∪ T₁) (fun σ => ρ₀ σ * ρ₁ σ) Ψ =
      partialInner T₁ ρ₁ (partialInner T₀ ρ₀ Ψ) := by
  funext τ
  unfold partialInner
  by_cases hτ₁ : ∀ z ∈ T₁, τ z = 0
  swap
  · rw [ite_eq_right hτ₁, ite_eq_right fun h => hτ₁ fun z hz => h z (Finset.mem_union_right _ hz)]
  rw [ite_eq_left hτ₁]
  by_cases hτ₀ : ∀ z ∈ T₀, τ z = 0
  swap
  · rw [ite_eq_right fun h => hτ₀ fun z hz => h z (Finset.mem_union_left _ hz)]
    symm
    refine Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with hσ h0
    · refine absurd (fun z hz => ?_) hτ₀
      rw [← hσ z (Finset.disjoint_left.mp hd hz)]
      exact h0 z hz
    · rw [mul_zero]
    · rfl
  rw [ite_eq_left fun z hz => (Finset.mem_union.mp hz).elim (hτ₀ z) (hτ₁ z)]
  have hterm : ∀ σ : Cfg V, (if ∀ y, y ∉ T₁ → σ y = τ y then conj (ρ₁ σ) *
      (if ∀ y ∈ T₀, σ y = 0 then ∑ σ' : Cfg V,
        if ∀ y, y ∉ T₀ → σ' y = σ y then conj (ρ₀ σ') * Ψ σ' else 0 else 0) else 0) =
      ∑ σ' : Cfg V, if σ = (fun z => if z ∈ T₀ then 0 else σ' z) then
        (if ∀ y, y ∉ T₀ ∪ T₁ → σ' y = τ y then conj (ρ₀ σ' * ρ₁ σ') * Ψ σ' else 0) else 0 := by
    intro σ
    by_cases h1 : ∀ y, y ∉ T₁ → σ y = τ y
    · have h0 : ∀ y ∈ T₀, σ y = 0 := fun y hy => by
        rw [h1 y (Finset.disjoint_left.mp hd hy)]
        exact hτ₀ y hy
      rw [ite_eq_left h1, ite_eq_left h0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ' _ => ?_
      have hiff : (∀ y, y ∉ T₀ → σ' y = σ y) ↔ σ = (fun z => if z ∈ T₀ then 0 else σ' z) := by
        constructor
        · intro h
          funext z
          by_cases hz : z ∈ T₀
          · simp only [hz, ite_true]
            exact h0 z hz
          · simp only [hz, ite_false]
            exact (h z hz).symm
        · intro h y hy
          rw [h]
          simp only [hy, ite_false]
      by_cases h2 : ∀ y, y ∉ T₀ → σ' y = σ y
      · rw [ite_eq_left h2, ite_eq_left (hiff.mp h2)]
        have h3 : ∀ y, y ∉ T₀ ∪ T₁ → σ' y = τ y := fun y hy => by
          rw [Finset.mem_union, not_or] at hy
          rw [h2 y hy.1, h1 y hy.2]
        have h4 : ρ₁ σ = ρ₁ σ' := h₁ σ σ' fun z hz =>
          (h2 z (Finset.disjoint_right.mp hd hz)).symm
        rw [ite_eq_left h3, h4, map_mul]
        ring
      · rw [ite_eq_right h2, ite_eq_right fun h => h2 (hiff.mpr h), mul_zero]
    · rw [ite_eq_right h1]
      symm
      refine Finset.sum_eq_zero fun σ' _ => ?_
      split_ifs with h2 h3
      · refine absurd (fun y hy => ?_) h1
        rw [h2]
        by_cases hy0 : y ∈ T₀
        · simp only [hy0, ite_true]
          exact (hτ₀ y hy0).symm
        · simp only [hy0, ite_false]
          exact h3 y (by rw [Finset.mem_union, not_or]; exact ⟨hy0, hy⟩)
      · rfl
      · rfl
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ' _ => ?_
  rw [Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)]

lemma partialInner_add (T : Finset V) (ρ Ψ Φ : Cfg V → ℂ) :
    partialInner T ρ (fun σ => Ψ σ + Φ σ) =
      fun τ => partialInner T ρ Ψ τ + partialInner T ρ Φ τ := by
  funext τ
  unfold partialInner
  split_ifs
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs
    · ring
    · ring
  · ring

lemma partialInner_sum {α : Type*} (T : Finset V) (ρ : Cfg V → ℂ) (S : Finset α) (c : α → ℂ)
    (Ψ : α → Cfg V → ℂ) :
    partialInner T ρ (fun σ => ∑ z ∈ S, c z * Ψ z σ) =
      fun τ => ∑ z ∈ S, c z * partialInner T ρ (Ψ z) τ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact partialInner_zero_right T ρ
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    rw [partialInner_add T ρ (fun σ => c a * Ψ a σ), ih]
    funext τ
    have h := congrFun (partialInner_smul_right T ρ (c a) (Ψ a)) τ
    have h2 : partialInner T ρ (fun σ => c a * Ψ a σ) τ = c a * partialInner T ρ (Ψ a) τ := h
    rw [h2]

/-- A spin outside of the sites `T` can be put in before or after. -/
lemma partialInner_tensor {T : Finset V} {x : V} (hx : x ∉ T) {ρ : Cfg V → ℂ}
    (hρ : ∀ σ τ : Cfg V, (∀ z ∈ T, σ z = τ z) → ρ σ = ρ τ) (ξ : Fin 2 → ℂ) (Ψ : Cfg V → ℂ) :
    partialInner T ρ (tensorSpinAt x ξ Ψ) = tensorSpinAt x ξ (partialInner T ρ Ψ) := by
  funext τ
  unfold tensorSpinAt partialInner
  have hne : ∀ z ∈ T, z ≠ x := fun z hz h => hx (h ▸ hz)
  have hiff : (∀ y ∈ T, Function.update τ x 0 y = 0) ↔ ∀ y ∈ T, τ y = 0 :=
    forall₂_congr fun y hy => by rw [Function.update_of_ne (hne y hy)]
  rw [if_congr hiff rfl rfl]
  split_ifs with h0
  swap
  · rw [mul_zero]
  rw [Finset.mul_sum]
  rw [← Finset.sum_filter]
  have hr : ∀ σ : Cfg V, ξ (τ x) * (if ∀ y, y ∉ T → σ y = Function.update τ x 0 y then
      conj (ρ σ) * Ψ σ else 0) = if ∀ y, y ∉ T → σ y = Function.update τ x 0 y then
      ξ (τ x) * (conj (ρ σ) * Ψ σ) else 0 := fun σ => by split_ifs <;> simp
  simp_rw [hr]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (i := fun σ => Function.update σ x 0)
    (j := fun σ => Function.update σ x (τ x)) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    have h1 := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy => ?_⟩
    by_cases hyx : y = x
    · subst hyx
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hyx, Function.update_of_ne hyx, h1 y hy]
  · intro σ hσ
    have h1 := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy => ?_⟩
    by_cases hyx : y = x
    · subst hyx
      rw [Function.update_self]
    · rw [Function.update_of_ne hyx, h1 y hy, Function.update_of_ne hyx]
  · intro σ hσ
    have h1 := (Finset.mem_filter.mp hσ).2 x hx
    rw [Function.update_idem, ← h1, Function.update_eq_self]
  · intro σ hσ
    have h1 := (Finset.mem_filter.mp hσ).2 x hx
    rw [Function.update_self] at h1
    rw [Function.update_idem, ← h1, Function.update_eq_self]
  · intro σ hσ
    have h1 := (Finset.mem_filter.mp hσ).2 x hx
    have h2 : ρ σ = ρ (Function.update σ x 0) := hρ _ _ fun z hz => by
      rw [Function.update_of_ne (hne z hz)]
    rw [← h2, h1]
    ring

/-! ### Near and far cells -/

section Split
variable {A₀ A : Finset ι} (h : A₀ ⊆ A)

/-- The cells of `A`, first those of `A₀`. -/
def idx : ↥A₀ ⊕ ↥(A \ A₀) ≃ ↥A :=
  Equiv.ofBijective (Sum.elim (fun i => ⟨i.1, h i.2⟩)
    (fun i => ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩)) (by
      constructor
      · rintro (i | i) (j | j) hij
        · exact congrArg Sum.inl (Subtype.ext (congrArg (fun q : ↥A => q.1) hij))
        · have h1 : i.1 = j.1 := congrArg Subtype.val hij
          exact absurd (h1 ▸ i.2) (Finset.mem_sdiff.mp j.2).2
        · have h1 : i.1 = j.1 := congrArg Subtype.val hij
          exact absurd (h1 ▸ j.2) (Finset.mem_sdiff.mp i.2).2
        · exact congrArg Sum.inr (Subtype.ext (congrArg (fun q : ↥A => q.1) hij))
      · intro i
        by_cases hi : i.1 ∈ A₀
        · exact ⟨Sum.inl ⟨i.1, hi⟩, Subtype.ext rfl⟩
        · exact ⟨Sum.inr ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩, Subtype.ext rfl⟩)

/-- The labels of `A` from the labels of the near and of the far cells. -/
def joinL : (ExtLabel V A₀ × ExtLabel V (A \ A₀)) ≃ᵐ ExtLabel V A :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : ↥A₀ ⊕ ↥(A \ A₀) => Label V)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : ↥A => Label V) (idx h))

omit [Fintype V] [DecidableEq V] [Fintype ι] in
lemma joinL_near (ω : ExtLabel V A₀) (b : ExtLabel V (A \ A₀)) (i : ↥A₀) :
    joinL h (ω, b) ⟨i.1, h i.2⟩ = ω i := by
  change joinL h (ω, b) (idx h (.inl i)) = _
  simp only [joinL, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_apply]
  rfl

omit [Fintype V] [DecidableEq V] [Fintype ι] in
lemma joinL_far (ω : ExtLabel V A₀) (b : ExtLabel V (A \ A₀)) (i : ↥(A \ A₀)) :
    joinL h (ω, b) ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = b i := by
  change joinL h (ω, b) (idx h (.inr i)) = _
  simp only [joinL, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_apply]
  rfl

omit [Fintype ι] in
lemma joinL_preserving : MeasurePreserving (joinL (V := V) h)
    ((extLabelMeasure V A₀).prod (extLabelMeasure V (A \ A₀))) (extLabelMeasure V A) := by
  haveI : IsFiniteMeasure (labelMeasure V) := labelMeasure_finite
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : ↥A => Label V) (idx h))
      (allMeasure V (↥A₀ ⊕ ↥(A \ A₀))) (allMeasure V ↥A) :=
    ⟨(MeasurableEquiv.piCongrLeft _ _).measurable,
      Measure.pi_map_piCongrLeft (idx h) (fun _ : ↥A => labelMeasure V)⟩
  exact h1.comp (measurePreserving_sumPiEquivProdPi
    (fun _ : ↥A₀ ⊕ ↥(A \ A₀) => labelMeasure V)).symm

/-- **The amplitude for near and far labels.** -/
theorem partAmpl_join (cell : V → ι) (Y : Finset V) {z : V} (hz : cell z ∉ A \ A₀)
    (ω : ExtLabel V A₀) (b : ExtLabel V (A \ A₀)) (Ψ : Cfg V → ℂ) :
    partAmpl cell A (insert z Y) (joinL h (ω, b)) Ψ =
      partAmpl cell (A \ A₀) Y b (partAmpl cell A₀ (insert z Y) ω Ψ) := by
  have hsites : ∀ k : ↥(A \ A₀), cellSites cell (insert z Y) k.1 = cellSites cell Y k.1 := by
    intro k
    ext u
    simp only [cellSites, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
    constructor
    · rintro ⟨h1, _, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun he => hz (he ▸ h1 ▸ k.2), h2⟩
  have hT : extSpinSites cell (A \ A₀) (insert z Y) = extSpinSites cell (A \ A₀) Y := by
    rw [extSpinSites_eq_biUnion, extSpinSites_eq_biUnion]
    exact Finset.biUnion_congr rfl fun k _ => hsites k
  have hU : extSpinSites cell A (insert z Y) =
      extSpinSites cell A₀ (insert z Y) ∪ extSpinSites cell (A \ A₀) Y := by
    rw [← hT]
    ext u
    simp only [Finset.mem_union, mem_extSpinSites_iff, Finset.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : cell u ∈ A₀
      · exact Or.inl ⟨h3, h2⟩
      · exact Or.inr ⟨⟨h1, h3⟩, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, _⟩, h2⟩)
      · exact ⟨h h1, h2⟩
      · exact ⟨h1, h2⟩
  have hdisj : Disjoint (extSpinSites cell A₀ (insert z Y)) (extSpinSites cell (A \ A₀) Y) := by
    refine Finset.disjoint_left.mpr fun u h1 h2 => ?_
    exact (Finset.mem_sdiff.mp (mem_extSpinSites_iff.mp h2).1).2 (mem_extSpinSites_iff.mp h1).1
  have hprod : extProdVec cell A (insert z Y) (joinL h (ω, b)) =
      fun σ => extProdVec cell A₀ (insert z Y) ω σ * extProdVec cell (A \ A₀) Y b σ := by
    funext σ
    unfold extProdVec
    rw [← Equiv.prod_comp (idx h), Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      have h1 : idx h (Sum.inl i) = ⟨i.1, h i.2⟩ := rfl
      rw [h1, joinL_near]
    · refine Finset.prod_congr rfl fun i _ => ?_
      have h1 : idx h (Sum.inr i) = ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ := rfl
      rw [h1, joinL_far, ← hsites i]
  unfold partAmpl
  rw [hU, hprod, partialInner_two hdisj]
  intro σ τ hst
  unfold extProdVec
  refine Finset.prod_congr rfl fun k _ => cellVec_congr _ _ _ _ fun u hu => hst u ?_
  rw [extSpinSites_eq_biUnion]
  exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hu⟩

/-- **The labels of the far cells integrate out.** -/
theorem integral_far {α : Type*} (cell : V → ι) (Y : Finset V) (H : ExtLabel V A → ℝ)
    (hH : Integrable H (extLabelMeasure V A)) (S : Finset α)
    (Θ : α → ExtLabel V A₀ → Cfg V → ℂ)
    (heq : ∀ ω b, H (joinL h (ω, b)) =
      ∑ a ∈ S, sqn (partAmpl cell (A \ A₀) Y b (Θ a ω))) :
    ∫ ω, H ω ∂extLabelMeasure V A = ∫ ω, ∑ a ∈ S, sqn (Θ a ω) ∂extLabelMeasure V A₀ := by
  have hpres := joinL_preserving (V := V) h
  rw [← hpres.integral_comp' H]
  have hint : Integrable (fun p => H (joinL h p))
      ((extLabelMeasure V A₀).prod (extLabelMeasure V (A \ A₀))) :=
    hpres.integrable_comp_of_integrable hH
  rw [integral_prod _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  simp_rw [heq]
  rw [integral_finsetSum _ fun a _ => (integral_sqn_partAmpl cell (A \ A₀) Y (Θ a ω)).1]
  exact Finset.sum_congr rfl fun a _ => (integral_sqn_partAmpl cell (A \ A₀) Y (Θ a ω)).2

end Split

end SquareTJ.CrudeLocal
