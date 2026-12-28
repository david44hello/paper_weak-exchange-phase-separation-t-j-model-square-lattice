-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Local
public import HubbardDoping.Spin.OneCell
public import HubbardDoping.Main.Bridge
import Mathlib

/-!
# Coherent spin labels outside a surface (Section 8.3)

For a pairwise-disjoint family `cellsE` of cells `D ⊆ E` outside an interior region `I`,
this module formalizes the partial-region coherent spin label projection `f_ω(X)` of
equation (8.2),

`f_ω(X) = ⟨⨂_{D ∈ cellsE} b_{χ_D, B_D}, f(X)⟩`,

leaving the spins outside `E` untouched (setting dummy spins `0` on `⋃_{D ∈ cellsE} (D \ X)`),
together with its product measure `partialLabelMeasure V cellsE`, the spinor-valued hole
amplitude `F_ω(X̂; x) = χ̄_D ⊗ f_ω(X̂; x)`, automatic vanishing at holes `x ∈ X̂` and flipped
sites `x ∈ B_D`, and the exact resolution of the identity

`∫ ω, sqn (partialLabelVec cellsE X ω Ψ) ∂partialLabelMeasure V cellsE = sqn Ψ`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Reading

open MeasureTheory Classical
open HubbardCoexistence.Phys
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators ComplexConjugate Matrix

section PartialLabels

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Product measure `dω` for coherent spin labels `ω = (χ_D, B_D)_{D ∈ cellsE}` on a family
`cellsE` of cells. -/
def partialLabelMeasure (V : Type) [Fintype V] [DecidableEq V]
    (cellsE : Finset (Finset V)) : Measure (↥cellsE → Label V) :=
  Measure.pi fun _ : ↥cellsE => labelMeasure V

/-- Active spin sites `⋃_{D ∈ cellsE} (D \ X)` projected by the labels of `cellsE` at hole set `X`. -/
def activeLabelSites (cellsE : Finset (Finset V)) (X : Finset V) : Finset V :=
  cellsE.attach.biUnion fun D => D.1 \ X

/-- Partial-region coherent spin projection `f_ω(X) = ⟨⨂_{D ∈ cellsE} b_{χ_D, B_D}, Ψ⟩` of
equation (8.2), taking the inner product over spins in `⋃_{D ∈ cellsE} (D \ X)` and placing
dummy spins `0` there while keeping all remaining spins intact. -/
def partialLabelVec (cellsE : Finset (Finset V)) (X : Finset V)
    (ω : ↥cellsE → Label V) (Ψ : Cfg V → ℂ) (τ : Cfg V) : ℂ :=
  if ∀ y ∈ activeLabelSites cellsE X, τ y = 0 then
    ∑ σ : Cfg V,
      if ∀ y, y ∉ activeLabelSites cellsE X → σ y = τ y then
        conj (∏ D : ↥cellsE, cellVec (D.1 \ X) (ω D) σ) * Ψ σ
      else 0
  else 0

lemma sqn_partialLabelVec (cellsE : Finset (Finset V)) (X : Finset V)
    (ω : ↥cellsE → Label V) (Ψ : Cfg V → ℂ) :
    sqn (partialLabelVec cellsE X ω Ψ) =
      partNorm (activeLabelSites cellsE X)
        (fun σ => ∏ D : ↥cellsE, cellVec (D.1 \ X) (ω D) σ) Ψ := by
  unfold sqn partialLabelVec partNorm
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases h : ∀ y ∈ activeLabelSites cellsE X, τ y = 0
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]; simp

/-- If `Ψ` has dummy spins `0` on `X`, then `partialLabelVec cellsE X ω Ψ` has dummy spins `0`
on `X ∪ ⋃_{D ∈ cellsE} D` (so it depends only on spins in `I \ X` where `I = V \ ⋃_{D ∈ cellsE} D`). -/
theorem partialLabelVec_dummy (cellsE : Finset (Finset V)) (X : Finset V)
    (ω : ↥cellsE → Label V) {Ψ : Cfg V → ℂ} (hΨ : Dummy X Ψ) :
    Dummy (X ∪ cellsE.biUnion id) (partialLabelVec cellsE X ω Ψ) := by
  rintro τ ⟨z, hz, hne⟩
  unfold partialLabelVec
  by_cases hact : ∀ y ∈ activeLabelSites cellsE X, τ y = 0
  · rw [ite_eq_left hact]
    have hzX : z ∈ X := by
      rcases Finset.mem_union.mp hz with hzX | hzE
      · exact hzX
      · by_contra hnotX
        rcases Finset.mem_biUnion.mp hzE with ⟨D, hD, hzD⟩
        have hmem : z ∈ activeLabelSites cellsE X :=
          Finset.mem_biUnion.mpr ⟨⟨D, hD⟩, Finset.mem_attach _ _,
            Finset.mem_sdiff.mpr ⟨hzD, hnotX⟩⟩
        exact hne (hact z hmem)
    have hz_not_act : z ∉ activeLabelSites cellsE X := by
      intro hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨D, _, hzD⟩
      exact (Finset.mem_sdiff.mp hzD).2 hzX
    refine Finset.sum_eq_zero fun σ _ => ?_
    by_cases hσ : ∀ y, y ∉ activeLabelSites cellsE X → σ y = τ y
    · rw [ite_eq_left hσ]
      have hσz : σ z ≠ 0 := by rwa [hσ z hz_not_act]
      rw [hΨ σ ⟨z, hzX, hσz⟩, mul_zero]
    · rw [ite_eq_right hσ]
  · rw [ite_eq_right hact]

/-- Vanishing of `partialLabelVec` unless `B_D ⊆ D \ X` and `2 |B_D| ≤ |D \ X|` for every
`D ∈ cellsE`, matching equation (8.2). -/
theorem partialLabelVec_eq_zero_of_invalid (cellsE : Finset (Finset V)) (X : Finset V)
    (ω : ↥cellsE → Label V) (Ψ : Cfg V → ℂ)
    (hbad : ∃ D : ↥cellsE, ¬((ω D).2 ⊆ D.1 \ X ∧ 2 * (ω D).2.card ≤ (D.1 \ X).card)) :
    partialLabelVec cellsE X ω Ψ = 0 := by
  rcases hbad with ⟨D₀, hD₀⟩
  funext τ
  unfold partialLabelVec
  by_cases hact : ∀ y ∈ activeLabelSites cellsE X, τ y = 0
  · rw [ite_eq_left hact]
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hcv : cellVec (D₀.1 \ X) (ω D₀) σ = 0 := by simp [cellVec, hD₀]
    have hprod : (∏ D : ↥cellsE, cellVec (D.1 \ X) (ω D) σ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ D₀) hcv
    rw [hprod, map_zero, zero_mul, ite_self]
  · rw [ite_eq_right hact]; rfl

/-! ### Private tensor-factor integration helpers (adapted to partial cell families) -/

omit [Fintype V] in
private lemma prodVec_agrees' (A : Finset V) (χ : Fin 2 → ℂ) (B : Finset V)
    (σ τ : Cfg V) (h : ∀ y ∈ A, σ y = τ y) :
    prodVec A χ B σ = prodVec A χ B τ :=
  Finset.prod_congr rfl fun y hy => by rw [h y hy]

omit [Fintype V] in
private lemma prodVec_update_of_notMem' (A : Finset V) (χ : Fin 2 → ℂ)
    (B : Finset V) (x : V) (hx : x ∉ A) (σ : Cfg V) (b : Fin 2) :
    prodVec A χ B (Function.update σ x b) = prodVec A χ B σ :=
  prodVec_agrees' A χ B _ _ fun y hy =>
    Function.update_of_ne (fun h : y = x => hx (h ▸ hy)) b σ

private lemma totSq_siteOp_commute' (A : Finset V) (x : V) (hx : x ∉ A)
    (m : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (totSq A) (siteOp x m) := by
  have hsa : ∀ a : Fin 3, Commute (spinA A a) (siteOp x m) := fun a =>
    Commute.sum_left _ _ _ fun y hy => siteOp_commute (fun h : y = x => hx (h ▸ hy)) _ _
  exact Commute.sum_left _ _ _ fun a _ => (hsa a).mul_left (hsa a)

private lemma siteOp_reset_mulVec' (x : V) (b : Fin 2) (f : Cfg V → ℂ) (σ : Cfg V) :
    (siteOp x (fun _ j => if j = b then (1 : ℂ) else 0) *ᵥ f) σ =
      f (Function.update σ x b) := by
  have hm (τ : Cfg V) :
      siteOp x (fun _ j => if j = b then (1 : ℂ) else 0) σ τ =
        if τ = Function.update σ x b then 1 else 0 := by
    change (if ∀ y, y ≠ x → σ y = τ y then
      (if τ x = b then (1 : ℂ) else 0) else 0) = _
    by_cases hτ : τ = Function.update σ x b
    · subst hτ
      have he : ∀ y, y ≠ x → σ y = Function.update σ x b y := fun y hy =>
        (Function.update_of_ne hy b σ).symm
      rw [ite_eq_left he]
      simp
    · by_cases ho : ∀ y, y ≠ x → σ y = τ y
      · have hb : τ x ≠ b := fun hb => hτ <| funext fun y => by
          by_cases hy : y = x
          · subst hy; simpa using hb
          · simpa [Function.update_of_ne hy] using (ho y hy).symm
        simp [hb, hτ]
      · simp [ho, hτ]
  change (∑ τ : Cfg V, siteOp x (fun _ j => if j = b then (1 : ℂ) else 0) σ τ * f τ) = _
  simp_rw [hm]
  simp

private lemma cellVec_update_of_notMem' (A : Finset V) (p : Label V)
    (x : V) (hx : x ∉ A) (σ : Cfg V) (b : Fin 2) :
    cellVec A p (Function.update σ x b) = cellVec A p σ := by
  by_cases hp : p.2 ⊆ A ∧ 2 * p.2.card ≤ A.card
  · have he : cellVec A p =
        ((Real.sqrt ((A.card - 2 * p.2.card : ℕ) + 1) : ℝ) : ℂ) •
          (spinProj A (A.card - 2 * p.2.card) *ᵥ prodVec A (dirVec p.1) p.2) :=
      ite_eq_left hp
    simp only [he, Pi.smul_apply, smul_eq_mul]
    congr 1
    let P : Op V := spinProj A (A.card - 2 * p.2.card)
    let f : Cfg V → ℂ := prodVec A (dirVec p.1) p.2
    let R : Op V := siteOp x (fun _ j => if j = b then (1 : ℂ) else 0)
    have hc : Commute P R :=
      spinProj_commute A (A.card - 2 * p.2.card) R (totSq_siteOp_commute' A x hx _)
    have hf : R *ᵥ f = f := funext fun τ => by
      dsimp [R, f]
      rw [siteOp_reset_mulVec']
      exact prodVec_update_of_notMem' A (dirVec p.1) p.2 x hx τ b
    calc
      (P *ᵥ f) (Function.update σ x b) = (R *ᵥ (P *ᵥ f)) σ :=
        (siteOp_reset_mulVec' x b (P *ᵥ f) σ).symm
      _ = ((R * P) *ᵥ f) σ := by rw [Matrix.mulVec_mulVec]
      _ = ((P * R) *ᵥ f) σ := by rw [← hc.eq]
      _ = (P *ᵥ (R *ᵥ f)) σ := by rw [Matrix.mulVec_mulVec]
      _ = (P *ᵥ f) σ := by rw [hf]
  · simp [cellVec, hp]

private lemma cellVec_agrees' (A : Finset V) (p : Label V)
    (σ τ : Cfg V) (hστ : ∀ y ∈ A, σ y = τ y) :
    cellVec A p σ = cellVec A p τ := by
  have haux (S : Finset V) :
      cellVec A p (fun y => if y ∈ S then τ y else σ y) = cellVec A p σ := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x S hx ih =>
      have heq : (fun y => if y ∈ insert x S then τ y else σ y) =
          Function.update (fun y => if y ∈ S then τ y else σ y) x (τ x) := by
        funext y
        by_cases hy : y = x
        · subst y; simp
        · simp [hy]
      rw [heq]
      by_cases hxA : x ∈ A
      · have hu : Function.update (fun y => if y ∈ S then τ y else σ y) x (τ x) =
            (fun y => if y ∈ S then τ y else σ y) := by
          funext y
          by_cases hy : y = x
          · subst y; simpa [hx] using (hστ x hxA).symm
          · simp [hy]
        rw [hu]; exact ih
      · rw [cellVec_update_of_notMem' A p x hxA]; exact ih
  simpa using (haux Finset.univ).symm

private def clearCfg' (T : Finset V) (σ : Cfg V) : Cfg V :=
  fun y => if y ∈ T then 0 else σ y

private def partialVec' (T : Finset V) (ρ Ψ : Cfg V → ℂ) (τ : Cfg V) : ℂ :=
  if ∀ y ∈ T, τ y = 0 then
    ∑ σ : Cfg V, if ∀ y, y ∉ T → σ y = τ y then conj (ρ σ) * Ψ σ else 0
  else 0

private lemma sqn_partialVec' (T : Finset V) (ρ Ψ : Cfg V → ℂ) :
    sqn (partialVec' T ρ Ψ) = partNorm T ρ Ψ := by
  unfold sqn partialVec' partNorm
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases h : ∀ y ∈ T, τ y = 0
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]; simp

private lemma sum_cfg_glue' (A T : Finset V) (hAT : Disjoint A T)
    (σ τ : Cfg V) (f : Cfg V → ℂ) :
    (∑ η : Cfg V,
      if (∀ y, y ∉ A → η y = τ y) ∧ (∀ y ∈ T, η y = 0) ∧ (∀ y, y ∉ T → σ y = η y)
      then f η else 0) =
      if (∀ y ∈ T, τ y = 0) ∧ (∀ y, y ∉ (T ∪ A) → σ y = τ y) then
        f (clearCfg' T σ) else 0 := by
  have hcond (η : Cfg V) :
      ((∀ y, y ∉ A → η y = τ y) ∧ (∀ y ∈ T, η y = 0) ∧ (∀ y, y ∉ T → σ y = η y)) ↔
      η = clearCfg' T σ ∧ ((∀ y ∈ T, τ y = 0) ∧ (∀ y, y ∉ (T ∪ A) → σ y = τ y)) := by
    constructor
    · rintro ⟨hA, hT, hστ⟩
      refine ⟨funext fun y => ?_, fun y hyT => ?_, fun y hy => ?_⟩
      · by_cases hy : y ∈ T
        · simpa [clearCfg', hy] using hT y hy
        · simpa [clearCfg', hy] using (hστ y hy).symm
      · exact (hA y (fun hyA => Finset.disjoint_left.mp hAT hyA hyT)).symm.trans (hT y hyT)
      · exact (hστ y (fun hyT => hy (Finset.mem_union_left A hyT))).trans
          (hA y (fun hyA => hy (Finset.mem_union_right T hyA)))
    · rintro ⟨rfl, hτ, hστ⟩
      refine ⟨fun y hyA => ?_, fun y hyT => by simp [clearCfg', hyT],
        fun y hyT => by simp [clearCfg', hyT]⟩
      by_cases hyT : y ∈ T
      · simpa [clearCfg', hyT] using (hτ y hyT).symm
      · have hy : y ∉ (T ∪ A) := fun h => (Finset.mem_union.mp h).elim hyT hyA
        simpa [clearCfg', hyT] using hστ y hy
  simp_rw [hcond]
  by_cases h : (∀ y ∈ T, τ y = 0) ∧ (∀ y, y ∉ (T ∪ A) → σ y = τ y)
  · rw [ite_eq_left h, Finset.sum_eq_single (clearCfg' T σ)]
    · rw [ite_eq_left ⟨rfl, h⟩]
    · intro η _ hne; exact ite_eq_right fun hh => hne hh.1
    · intro hh; exact (hh (Finset.mem_univ _)).elim
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun η _ => ite_eq_right fun hh => h hh.2

private lemma partialVec_union' (A T : Finset V) (hAT : Disjoint A T)
    (ρ b Ψ : Cfg V → ℂ)
    (hb : ∀ σ τ : Cfg V, (∀ y ∈ A, σ y = τ y) → b σ = b τ) :
    partialVec' A b (partialVec' T ρ Ψ) =
      partialVec' (T ∪ A) (fun σ => ρ σ * b σ) Ψ := by
  funext τ
  by_cases hzA : ∀ y ∈ A, τ y = 0
  · have hz : (∀ y ∈ T ∪ A, τ y = 0) ↔ ∀ y ∈ T, τ y = 0 :=
      ⟨fun h y hy => h y (Finset.mem_union_left A hy),
       fun h y hy => (Finset.mem_union.mp hy).elim (h y) (hzA y)⟩
    have hinner :
        (∑ η : Cfg V, if ∀ y, y ∉ A → η y = τ y then conj (b η) * partialVec' T ρ Ψ η else 0) =
        if ∀ y ∈ T, τ y = 0 then
          ∑ σ : Cfg V, if ∀ y, y ∉ (T ∪ A) → σ y = τ y then conj (ρ σ * b σ) * Ψ σ else 0
        else 0 := by
      calc
        (∑ η : Cfg V, if ∀ y, y ∉ A → η y = τ y then conj (b η) * partialVec' T ρ Ψ η else 0)
            = ∑ η : Cfg V, ∑ σ : Cfg V,
                if (∀ y, y ∉ A → η y = τ y) ∧ (∀ y ∈ T, η y = 0) ∧ (∀ y, y ∉ T → σ y = η y)
                then conj (b η) * (conj (ρ σ) * Ψ σ) else 0 := by
              refine Finset.sum_congr rfl fun η _ => ?_
              by_cases hA : ∀ y, y ∉ A → η y = τ y
              · rw [ite_eq_left hA]
                by_cases hT : ∀ y ∈ T, η y = 0
                · unfold partialVec'
                  rw [ite_eq_left hT, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun σ _ => ?_
                  by_cases hs : ∀ y, y ∉ T → σ y = η y
                  · rw [ite_eq_left hs, ite_eq_left ⟨hA, hT, hs⟩]
                  · rw [ite_eq_right hs, ite_eq_right (fun hh => hs hh.2.2), mul_zero]
                · unfold partialVec'
                  rw [ite_eq_right hT, mul_zero]
                  exact (Finset.sum_eq_zero fun σ _ => ite_eq_right fun hh => hT hh.2.1).symm
              · rw [ite_eq_right hA]
                exact (Finset.sum_eq_zero fun σ _ => ite_eq_right fun hh => hA hh.1).symm
        _ = ∑ σ : Cfg V, ∑ η : Cfg V,
                if (∀ y, y ∉ A → η y = τ y) ∧ (∀ y ∈ T, η y = 0) ∧ (∀ y, y ∉ T → σ y = η y)
                then conj (b η) * (conj (ρ σ) * Ψ σ) else 0 := Finset.sum_comm
        _ = ∑ σ : Cfg V,
                if (∀ y ∈ T, τ y = 0) ∧ (∀ y, y ∉ (T ∪ A) → σ y = τ y)
                then conj (b (clearCfg' T σ)) * (conj (ρ σ) * Ψ σ) else 0 :=
              Finset.sum_congr rfl fun σ _ =>
                sum_cfg_glue' A T hAT σ τ (fun η => conj (b η) * (conj (ρ σ) * Ψ σ))
        _ = if ∀ y ∈ T, τ y = 0 then
              ∑ σ : Cfg V, if ∀ y, y ∉ (T ∪ A) → σ y = τ y then conj (ρ σ * b σ) * Ψ σ else 0
            else 0 := by
              by_cases hT : ∀ y ∈ T, τ y = 0
              · rw [ite_eq_left hT]
                refine Finset.sum_congr rfl fun σ _ => ?_
                have hbσ : b (clearCfg' T σ) = b σ :=
                  hb _ _ fun y hyA => by
                    have hyT : y ∉ T := fun hyT => Finset.disjoint_left.mp hAT hyA hyT
                    simp [clearCfg', hyT]
                rw [hbσ]
                by_cases hs : ∀ y, y ∉ (T ∪ A) → σ y = τ y
                · rw [ite_eq_left ⟨hT, hs⟩, ite_eq_left hs, map_mul]; ring
                · rw [ite_eq_right (fun hh => hs hh.2), ite_eq_right hs]
              · rw [ite_eq_right hT]
                exact Finset.sum_eq_zero fun σ _ => ite_eq_right fun hh => hT hh.1
    change (if ∀ y ∈ A, τ y = 0 then
        ∑ η : Cfg V, if ∀ y, y ∉ A → η y = τ y then conj (b η) * partialVec' T ρ Ψ η else 0
      else 0) =
      if ∀ y ∈ T ∪ A, τ y = 0 then
        ∑ σ : Cfg V, if ∀ y, y ∉ (T ∪ A) → σ y = τ y then conj (ρ σ * b σ) * Ψ σ else 0
      else 0
    rw [ite_eq_left hzA, hinner]
    by_cases hT : ∀ y ∈ T, τ y = 0
    · rw [ite_eq_left hT, ite_eq_left (hz.mpr hT)]
    · rw [ite_eq_right hT, ite_eq_right (fun h => hT (hz.mp h))]
  · have hz : ¬∀ y ∈ T ∪ A, τ y = 0 := fun h => hzA fun y hy => h y (Finset.mem_union_right T hy)
    unfold partialVec'
    rw [ite_eq_right hzA, ite_eq_right hz]

private lemma integrate_cell' (A T : Finset V) (hAT : Disjoint A T) (ρ Ψ : Cfg V → ℂ) :
    Integrable (fun p : Label V =>
      partNorm (T ∪ A) (fun σ => ρ σ * cellVec A p σ) Ψ) (labelMeasure V) ∧
    (∫ p : Label V, partNorm (T ∪ A) (fun σ => ρ σ * cellVec A p σ) Ψ ∂labelMeasure V) =
      partNorm T ρ Ψ := by
  have hfun : (fun p : Label V => partNorm (T ∪ A) (fun σ => ρ σ * cellVec A p σ) Ψ) =
      (fun p : Label V => partNorm A (cellVec A p) (partialVec' T ρ Ψ)) := by
    funext p
    rw [← sqn_partialVec', ← sqn_partialVec',
      partialVec_union' A T hAT ρ (cellVec A p) Ψ (cellVec_agrees' A p)]
  rw [hfun]
  refine ⟨(integrable_partNorm_cellVec A (partialVec' T ρ Ψ)).2, ?_⟩
  rw [lemma_3_1_resolution, sqn_partialVec']

omit [Fintype V] in
private lemma measurable_flipVec_entry' (y : V) (j : Fin 2) :
    Measurable (fun p : Label V => flipVec (dirVec p.1) p.2 y j) := by
  have hd (k : Fin 2) : Measurable (fun p : Label V => dirVec p.1 k) :=
    ((measurable_pi_apply k).comp measurable_dirVec).comp measurable_fst
  have hp (k : Fin 2) : Measurable (fun p : Label V => perp (dirVec p.1) k) := by
    fin_cases k
    · exact (Complex.continuous_conj.measurable.comp (hd 1)).neg
    · exact Complex.continuous_conj.measurable.comp (hd 0)
  have hmem : MeasurableSet {p : Label V | y ∈ p.2} :=
    (show MeasurableSet {B : Finset V | y ∈ B} from by trivial).preimage measurable_snd
  simpa only [flipVec, ite_apply] using Measurable.ite hmem (hp j) (hd j)

private lemma measurable_cellVec_entry' (A : Finset V) (σ : Cfg V) :
    Measurable (fun p : Label V => cellVec A p σ) := by
  have hfin : ∀ {α : Type} [MeasurableSpace α] (f : Finset V → α), Measurable f :=
    fun _ _ _ => trivial
  have hgood : MeasurableSet {p : Label V | p.2 ⊆ A ∧ 2 * p.2.card ≤ A.card} :=
    (show MeasurableSet {B : Finset V | B ⊆ A ∧ 2 * B.card ≤ A.card} from by trivial).preimage
      measurable_snd
  have hc : Measurable (fun p : Label V =>
      ((Real.sqrt ((A.card - 2 * p.2.card : ℕ) + 1) : ℝ) : ℂ)) :=
    (hfin fun B : Finset V => ((Real.sqrt ((A.card - 2 * B.card : ℕ) + 1) : ℝ) : ℂ)).comp
      measurable_snd
  have hv : Measurable (fun p : Label V =>
      (spinProj A (A.card - 2 * p.2.card) *ᵥ prodVec A (dirVec p.1) p.2) σ) := by
    change Measurable (fun p : Label V =>
      ∑ τ : Cfg V, spinProj A (A.card - 2 * p.2.card) σ τ * prodVec A (dirVec p.1) p.2 τ)
    refine Finset.measurable_sum _ fun τ _ => ?_
    refine ((hfin fun B : Finset V => spinProj A (A.card - 2 * B.card) σ τ).comp
      measurable_snd).mul ?_
    exact Finset.measurable_prod _ fun y _ => measurable_flipVec_entry' y (τ y)
  have hmul : Measurable (fun p : Label V =>
      ((Real.sqrt ((A.card - 2 * p.2.card : ℕ) + 1) : ℝ) : ℂ) *
        (spinProj A (A.card - 2 * p.2.card) *ᵥ prodVec A (dirVec p.1) p.2) σ) :=
    Measurable.mul hc hv
  have hite : Measurable (fun p : Label V =>
      if p.2 ⊆ A ∧ 2 * p.2.card ≤ A.card then
        ((Real.sqrt ((A.card - 2 * p.2.card : ℕ) + 1) : ℝ) : ℂ) *
          (spinProj A (A.card - 2 * p.2.card) *ᵥ prodVec A (dirVec p.1) p.2) σ
      else 0) :=
    Measurable.ite hgood hmul measurable_const
  simpa only [cellVec, ite_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hite

private lemma measurable_partNorm' {Ω : Type*} [MeasurableSpace Ω] (T : Finset V)
    (f : Ω → Cfg V → ℂ) (hf : ∀ σ, Measurable fun ω => f ω σ) (Ψ : Cfg V → ℂ) :
    Measurable fun ω => partNorm T (f ω) Ψ := by
  unfold partNorm
  refine Finset.measurable_sum _ fun τ _ => ?_
  by_cases hτ : ∀ y ∈ T, τ y = 0
  · simp only [ite_eq_left hτ]
    refine Measurable.pow_const (Measurable.norm ?_) 2
    refine Finset.measurable_sum _ fun σ _ => ?_
    by_cases hσ : ∀ y, y ∉ T → σ y = τ y
    · simp only [ite_eq_left hσ]
      exact (Complex.continuous_conj.measurable.comp (hf σ)).mul measurable_const
    · simp only [ite_eq_right hσ]; exact measurable_const
  · simp only [ite_eq_right hτ]; exact measurable_const

private lemma partNorm_nonneg'' (T : Finset V) (ρ Ψ : Cfg V → ℂ) : 0 ≤ partNorm T ρ Ψ := by
  unfold partNorm
  refine Finset.sum_nonneg fun τ _ => ?_
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

private lemma lmarginal_partial_cells (cellsE : Finset (Finset V))
    (hdisj : (cellsE : Set (Finset V)).PairwiseDisjoint id)
    (X T : Finset V) (S : Finset ↥cellsE)
    (hT : ∀ D ∈ S, Disjoint (D.1 \ X) T) (ρ Ψ : Cfg V → ℂ) :
    lmarginal (fun _ : ↥cellsE => labelMeasure V) S (fun ω => ENNReal.ofReal
      (partNorm (T ∪ S.biUnion (fun D => D.1 \ X))
        (fun σ => ρ σ * ∏ D ∈ S, cellVec (D.1 \ X) (ω D) σ) Ψ)) =
      fun _ => ENNReal.ofReal (partNorm T ρ Ψ) := by
  have : SigmaFinite (labelMeasure V) := by unfold labelMeasure; infer_instance
  induction S using Finset.induction_on with
  | empty => simp
  | @insert D₀ S hD₀ ih =>
    have hmeas : Measurable (fun ω : ↥cellsE → Label V => ENNReal.ofReal
        (partNorm (T ∪ (insert D₀ S).biUnion (fun D => D.1 \ X))
          (fun σ => ρ σ * ∏ D ∈ insert D₀ S, cellVec (D.1 \ X) (ω D) σ) Ψ)) := by
      refine ENNReal.measurable_ofReal.comp
        (measurable_partNorm' _ _ (fun σ => measurable_const.mul ?_) Ψ)
      exact Finset.measurable_prod _ fun D _ =>
        (measurable_cellVec_entry' (D.1 \ X) σ).comp (measurable_pi_apply D)
    rw [lmarginal_insert' _ hmeas hD₀]
    refine Eq.trans ?_ (ih fun D hD => hT D (Finset.mem_insert_of_mem hD))
    refine congrArg (lmarginal (fun _ : ↥cellsE => labelMeasure V) S) ?_
    funext ω
    have hd : Disjoint (D₀.1 \ X) (T ∪ S.biUnion (fun D => D.1 \ X)) := by
      rw [Finset.disjoint_union_right, Finset.disjoint_biUnion_right]
      refine ⟨hT D₀ (Finset.mem_insert_self _ _), fun D hD => ?_⟩
      have hne : D₀.1 ≠ D.1 := fun e => hD₀ (Subtype.ext e ▸ hD)
      exact (hdisj D₀.2 D.2 hne).mono sdiff_le sdiff_le
    obtain ⟨hi, he⟩ := integrate_cell' (D₀.1 \ X) (T ∪ S.biUnion (fun D => D.1 \ X)) hd
      (fun σ => ρ σ * ∏ D ∈ S, cellVec (D.1 \ X) (ω D) σ) Ψ
    have hlint : ∫⁻ p : Label V, ENNReal.ofReal
        (partNorm ((T ∪ S.biUnion (fun D => D.1 \ X)) ∪ (D₀.1 \ X))
          (fun σ => (ρ σ * ∏ D ∈ S, cellVec (D.1 \ X) (ω D) σ) *
            cellVec (D₀.1 \ X) p σ) Ψ) ∂labelMeasure V =
        ENNReal.ofReal (partNorm (T ∪ S.biUnion (fun D => D.1 \ X))
          (fun σ => ρ σ * ∏ D ∈ S, cellVec (D.1 \ X) (ω D) σ) Ψ) := by
      rw [← he, ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall fun _ => partNorm_nonneg'' _ _ _)]
    rw [← hlint]
    refine lintegral_congr fun p => ?_
    have hU : T ∪ (insert D₀ S).biUnion (fun D => D.1 \ X) =
        (T ∪ S.biUnion (fun D => D.1 \ X)) ∪ (D₀.1 \ X) := by
      rw [Finset.biUnion_insert, Finset.union_comm (D₀.1 \ X), Finset.union_assoc]
    have hv : (fun σ => ρ σ * ∏ D ∈ insert D₀ S,
          cellVec (D.1 \ X) (Function.update ω D₀ p D) σ) =
        fun σ => (ρ σ * ∏ D ∈ S, cellVec (D.1 \ X) (ω D) σ) *
          cellVec (D₀.1 \ X) p σ := by
      funext σ
      have hp : ∏ D ∈ S, cellVec (D.1 \ X) (Function.update ω D₀ p D) σ =
          ∏ D ∈ S, cellVec (D.1 \ X) (ω D) σ :=
        Finset.prod_congr rfl fun D hD => by
          rw [Function.update_of_ne (fun e : D = D₀ => hD₀ (e ▸ hD))]
      rw [Finset.prod_insert hD₀, Function.update_self, hp]
      ring
    rw [hU, hv]

private lemma real_prod_le_prod' {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    (∏ a ∈ s, f a) ≤ ∏ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfs : ∀ b ∈ s, 0 ≤ f b := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hfgs : ∀ b ∈ s, f b ≤ g b := fun b hb => hfg b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s)) (ih hfs hfgs)
      (Finset.prod_nonneg hfs) ((hf a (Finset.mem_insert_self a s)).trans
        (hfg a (Finset.mem_insert_self a s)))

private lemma dirVec_norm_sq_sum (z : Dir) : (∑ k : Fin 2, ‖dirVec z k‖ ^ 2) = 1 := by
  have h := congrArg Complex.re (dirVec_unit z)
  unfold ip dotProduct at h
  rw [Fin.sum_univ_two] at h ⊢
  have hc : ∀ w : ℂ, (star w * w).re = ‖w‖ ^ 2 := fun w => by
    rw [Complex.star_def, Complex.conj_mul' w, ← Complex.ofReal_pow, Complex.ofReal_re]
  simpa only [Pi.star_apply, Complex.add_re, Complex.one_re, hc] using h

private lemma norm_dirVec_entry_le_one' (z : Dir) (j : Fin 2) : ‖dirVec z j‖ ≤ 1 := by
  have hj : ‖dirVec z j‖ ^ 2 ≤ 1 :=
    (Finset.single_le_sum (fun k _ => sq_nonneg ‖dirVec z k‖) (Finset.mem_univ j)).trans_eq
      (dirVec_norm_sq_sum z)
  nlinarith [norm_nonneg (dirVec z j)]

private lemma norm_perp_dirVec_entry_le_one' (z : Dir) (j : Fin 2) :
    ‖perp (dirVec z) j‖ ≤ 1 := by
  fin_cases j
  · simpa [perp] using norm_dirVec_entry_le_one' z 1
  · simpa [perp] using norm_dirVec_entry_le_one' z 0

private lemma cellVec_uniform_bound' (A : Finset V) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (p : Label V) (σ : Cfg V), ‖cellVec A p σ‖ ≤ M := by
  let C : Finset V → Cfg V → ℝ := fun B σ =>
    ‖((Real.sqrt ((A.card - 2 * B.card : ℕ) + 1) : ℝ) : ℂ)‖ *
      ∑ τ : Cfg V, ‖spinProj A (A.card - 2 * B.card) σ τ‖
  let M : ℝ := ∑ B : Finset V, ∑ σ : Cfg V, C B σ
  have hC : ∀ B σ, 0 ≤ C B σ := fun B σ =>
    mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hM : 0 ≤ M := Finset.sum_nonneg fun B _ => Finset.sum_nonneg fun σ _ => hC B σ
  refine ⟨M, hM, fun p σ => ?_⟩
  by_cases hp : p.2 ⊆ A ∧ 2 * p.2.card ≤ A.card
  · have hprod_le : ∀ τ : Cfg V, ‖prodVec A (dirVec p.1) p.2 τ‖ ≤ 1 := by
      intro τ
      rw [prodVec, norm_prod]
      refine (real_prod_le_prod' A _ (fun _ => (1 : ℝ)) (fun _ _ => norm_nonneg _)
        fun y _ => ?_).trans_eq (by simp)
      unfold flipVec
      split_ifs
      · exact norm_perp_dirVec_entry_le_one' p.1 (τ y)
      · exact norm_dirVec_entry_le_one' p.1 (τ y)
    have hv : ‖(spinProj A (A.card - 2 * p.2.card) *ᵥ prodVec A (dirVec p.1) p.2) σ‖ ≤
        ∑ τ : Cfg V, ‖spinProj A (A.card - 2 * p.2.card) σ τ‖ := by
      change ‖∑ τ : Cfg V, spinProj A (A.card - 2 * p.2.card) σ τ *
        prodVec A (dirVec p.1) p.2 τ‖ ≤ _
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hprod_le τ)
    calc
      ‖cellVec A p σ‖ =
          ‖((Real.sqrt ((A.card - 2 * p.2.card : ℕ) + 1) : ℝ) : ℂ)‖ *
            ‖(spinProj A (A.card - 2 * p.2.card) *ᵥ prodVec A (dirVec p.1) p.2) σ‖ := by
        simp [cellVec, hp]
      _ ≤ C p.2 σ := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ ≤ ∑ τ : Cfg V, C p.2 τ := Finset.single_le_sum (fun τ _ => hC p.2 τ) (Finset.mem_univ σ)
      _ ≤ M := Finset.single_le_sum (fun B _ => Finset.sum_nonneg fun τ _ => hC B τ)
          (Finset.mem_univ p.2)
  · simpa [cellVec, hp] using hM

/-- Integrability of `ω ↦ sqn (partialLabelVec cellsE X ω Ψ)` with respect to
`partialLabelMeasure V cellsE`. -/
theorem integrable_sqn_partialLabelVec (cellsE : Finset (Finset V)) (X : Finset V)
    (Ψ : Cfg V → ℂ) :
    Integrable (fun ω => sqn (partialLabelVec cellsE X ω Ψ))
      (partialLabelMeasure V cellsE) := by
  have : IsFiniteMeasure (labelMeasure V) := by unfold labelMeasure; infer_instance
  have : IsFiniteMeasure (partialLabelMeasure V cellsE) := by
    unfold partialLabelMeasure; infer_instance
  have hmeas : Measurable (fun ω : ↥cellsE → Label V =>
      sqn (partialLabelVec cellsE X ω Ψ)) := by
    simp_rw [sqn_partialLabelVec]
    exact measurable_partNorm' _ _ (fun σ => Finset.measurable_prod _ fun D _ =>
      (measurable_cellVec_entry' (D.1 \ X) σ).comp (measurable_pi_apply D)) Ψ
  choose M hM0 hM using fun D : ↥cellsE => cellVec_uniform_bound' (D.1 \ X)
  let P : ℝ := ∏ D : ↥cellsE, M D
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun D _ => hM0 D
  let B : ℝ := ∑ τ : Cfg V, (∑ σ : Cfg V, P * ‖Ψ σ‖) ^ 2
  refine (integrable_const B).mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    sqn_partialLabelVec]
  unfold partNorm
  refine Finset.sum_le_sum fun τ _ => ?_
  split_ifs
  · have hsum_le : ‖∑ σ : Cfg V,
        if ∀ y, y ∉ activeLabelSites cellsE X → σ y = τ y then
          conj (∏ D : ↥cellsE, cellVec (D.1 \ X) (ω D) σ) * Ψ σ else 0‖ ≤
        ∑ σ : Cfg V, P * ‖Ψ σ‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
      split_ifs
      · rw [norm_mul, Complex.norm_conj, norm_prod]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact real_prod_le_prod' Finset.univ _ M (fun D _ => norm_nonneg _)
          fun D _ => hM D (ω D) σ
      · rw [norm_zero]; exact mul_nonneg hP0 (norm_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
  · positivity

/-- **Section 8.3 partial-region coherent spin resolution of identity**:
for any pairwise-disjoint family `cellsE` of cells `D ⊆ E`,
`∫ ω, ‖f_ω(X)‖² dω = ‖f(X)‖²`. -/
theorem integral_sqn_partialLabelVec (cellsE : Finset (Finset V))
    (hdisj : (cellsE : Set (Finset V)).PairwiseDisjoint id)
    (X : Finset V) (Ψ : Cfg V → ℂ) :
    ∫ ω, sqn (partialLabelVec cellsE X ω Ψ) ∂partialLabelMeasure V cellsE = sqn Ψ := by
  have : SigmaFinite (labelMeasure V) := by unfold labelMeasure; infer_instance
  have hint := integrable_sqn_partialLabelVec cellsE X Ψ
  have hnn : ∀ ω, 0 ≤ sqn (partialLabelVec cellsE X ω Ψ) :=
    fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hofReal : ENNReal.ofReal
      (∫ ω, sqn (partialLabelVec cellsE X ω Ψ) ∂partialLabelMeasure V cellsE) =
      ENNReal.ofReal (sqn Ψ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)]
    let ω₀ : ↥cellsE → Label V := fun _ => (0, ∅)
    unfold partialLabelMeasure
    rw [lintegral_eq_lmarginal_univ ω₀]
    have hact : activeLabelSites cellsE X =
        (Finset.univ : Finset ↥cellsE).biUnion (fun D => D.1 \ X) := by
      ext y
      simp [activeLabelSites]
    have hl := congrFun (lmarginal_partial_cells cellsE hdisj X ∅ Finset.univ
      (fun _ _ => Finset.disjoint_empty_right _) (fun _ => 1) Ψ) ω₀
    have hfun : (fun ω : ↥cellsE → Label V =>
        ENNReal.ofReal (sqn (partialLabelVec cellsE X ω Ψ))) =
        (fun ω : ↥cellsE → Label V =>
          ENNReal.ofReal (partNorm (∅ ∪ (Finset.univ : Finset ↥cellsE).biUnion (fun D => D.1 \ X))
            (fun σ => (1 : ℂ) * ∏ D ∈ (Finset.univ : Finset ↥cellsE),
              cellVec (D.1 \ X) (ω D) σ) Ψ)) := by
      funext ω
      rw [sqn_partialLabelVec, Finset.empty_union, hact]
      simp only [one_mul]
    rw [hfun, hl]
    have hp0 : partNorm ∅ (fun _ : Cfg V => (1 : ℂ)) Ψ = sqn Ψ := by
      unfold partNorm sqn
      refine Finset.sum_congr rfl fun τ _ => ?_
      have h0 : ∀ y ∈ (∅ : Finset V), τ y = 0 := fun _ h => (Finset.notMem_empty _ h).elim
      rw [ite_eq_left h0, Finset.sum_eq_single τ]
      · simp
      · intro σ _ hne
        have hn : ¬(∀ y, y ∉ (∅ : Finset V) → σ y = τ y) :=
          fun h => hne (funext fun y => h y (Finset.notMem_empty y))
        rw [ite_eq_right hn]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hp0]
  have hsqn_nn : 0 ≤ sqn Ψ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← ENNReal.toReal_ofReal (integral_nonneg hnn), hofReal, ENNReal.toReal_ofReal hsqn_nn]

/-! ### Spinor-valued hole amplitudes `F_ω(X̂; x) = χ̄_D ⊗ f_ω(X̂; x)` of Section 8.3 -/

/-- Labeled single-hole amplitude `f_ω(X̂; x)` for a spin-sector state `f : Finset V → Cfg V → ℂ`. -/
def labeledHoleAmp (sg : V → V → ℝ) (cellsE : Finset (Finset V))
    (f : Finset V → Cfg V → ℂ) (Y : Finset V) (x : V) (ω : ↥cellsE → Label V) :
    Cfg V → ℂ :=
  partialLabelVec cellsE (insert x Y) ω (amp sg f Y x)

/-- Tensor spinor amplitude `F_ω(X̂; x) = χ̄_D ⊗ f_ω(X̂; x)` of Section 8.3, valued in
`Fin 2 → Cfg V → ℂ`. -/
def labeledHoleSpinor (sg : V → V → ℝ) (cellsE : Finset (Finset V))
    (f : Finset V → Cfg V → ℂ) (Y : Finset V) (D : ↥cellsE) (x : V)
    (ω : ↥cellsE → Label V) (i : Fin 2) (τ : Cfg V) : ℂ :=
  conj (dirVec (ω D).1 i) * labeledHoleAmp sg cellsE f Y x ω τ

/-- As noted after equation (8.2), `F_ω(X̂; x)` vanishes automatically when `x ∈ X̂`. -/
theorem labeledHoleSpinor_eq_zero_of_mem_holes (sg : V → V → ℝ) (cellsE : Finset (Finset V))
    (f : Finset V → Cfg V → ℂ) {Y : Finset V} (D : ↥cellsE) {x : V} (hx : x ∈ Y)
    (ω : ↥cellsE → Label V) :
    labeledHoleSpinor sg cellsE f Y D x ω = 0 := by
  funext i τ
  unfold labeledHoleSpinor labeledHoleAmp
  rw [amp_mem sg f hx]
  simp [partialLabelVec]

/-- As noted after equation (8.2), `F_ω(X̂; x)` vanishes automatically when `x ∈ B_D = (ω D).2`. -/
theorem labeledHoleSpinor_eq_zero_of_mem_flips (sg : V → V → ℝ) (cellsE : Finset (Finset V))
    (f : Finset V → Cfg V → ℂ) (Y : Finset V) (D : ↥cellsE) {x : V}
    (ω : ↥cellsE → Label V) (hx : x ∈ (ω D).2) :
    labeledHoleSpinor sg cellsE f Y D x ω = 0 := by
  funext i τ
  unfold labeledHoleSpinor labeledHoleAmp
  have hbad : ¬((ω D).2 ⊆ D.1 \ insert x Y ∧ 2 * (ω D).2.card ≤ (D.1 \ insert x Y).card) := by
    intro h
    have hx' := h.1 hx
    exact (Finset.mem_sdiff.mp hx').2 (Finset.mem_insert_self x Y)
  rw [partialLabelVec_eq_zero_of_invalid cellsE (insert x Y) ω _ ⟨D, hbad⟩]
  simp

/-- Unit-spinor norm identity `∑_{i ∈ Fin 2} ‖(F_ω(X̂; x))_i‖² = ‖f_ω(X̂; x)‖²`. -/
theorem sum_sqn_labeledHoleSpinor (sg : V → V → ℝ) (cellsE : Finset (Finset V))
    (f : Finset V → Cfg V → ℂ) (Y : Finset V) (D : ↥cellsE) (x : V)
    (ω : ↥cellsE → Label V) :
    (∑ i : Fin 2, sqn (labeledHoleSpinor sg cellsE f Y D x ω i)) =
      sqn (labeledHoleAmp sg cellsE f Y x ω) := by
  have hunit : (∑ i : Fin 2, ‖dirVec (ω D).1 i‖ ^ 2) = 1 :=
    dirVec_norm_sq_sum (ω D).1
  unfold sqn labeledHoleSpinor
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp_rw [norm_mul, Complex.norm_conj, mul_pow, ← Finset.sum_mul, hunit, one_mul]

end PartialLabels

end WeakExchange.Reading
