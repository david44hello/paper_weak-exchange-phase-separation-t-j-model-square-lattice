-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradDefs
public import WeakExchange.FlexPad
public import HubbardTexture.Angle.Parts
import Mathlib

/-!
# The labels in `I` resolve the identity (`CrudeGradLongCellFull`)

Start of the proof of Lemma 5.2: for two sites in `E` the integral over the labels of the cells in
`E` is the integral over the labels of all cells. So `diffAt P I f x y` does not depend on `I`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad.Full

open MeasureTheory
open HubbardDoping.Spin HubbardDoping.Body
open WeakExchange WeakExchange.Wall WeakExchange.Flex
open scoped Classical ComplexConjugate Matrix BigOperators

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- The cells without a label. -/
abbrev Rest (A : Finset ι) : Type := Pad.Extra (Subtype.val : ↥A → ι)

omit [Fintype ι] [DecidableEq ι] in
lemma val_inj (A : Finset ι) : Function.Injective (Subtype.val : ↥A → ι) := Subtype.val_injective

omit [Fintype ι] [DecidableEq ι] in
lemma rest_not_mem {A : Finset ι} (k : Rest A) : k.1 ∉ A := fun h => k.2 ⟨⟨k.1, h⟩, rfl⟩

/-- All labels from the labels in `E` and the others. -/
abbrev both (A : Finset ι) (a : ExtLabel V A) (b : Rest A → Label V) : ι → Label V :=
  Pad.join (val_inj A) (a, b)

/-- The amplitude of a vector for the labels of the other cells. -/
def restAmp (cell : V → ι) (A : Finset ι) (X : Finset V) (b : Rest A → Label V)
    (Φ : Cfg V → ℂ) : ℂ :=
  ∑ τ : Cfg V, conj (∏ k : Rest A, cellVec (cellSites cell X k.1) (b k) τ) * Φ τ

lemma restAmp_sub (cell : V → ι) (A : Finset ι) (X : Finset V) (b : Rest A → Label V)
    (u u' : ℂ) (Φ Φ' : Cfg V → ℂ) :
    restAmp cell A X b (fun τ => u * Φ τ - u' * Φ' τ) =
      u * restAmp cell A X b Φ - u' * restAmp cell A X b Φ' := by
  unfold restAmp
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun τ _ => by ring

omit [Fintype V] [DecidableEq V] in
/-- A product over all cells is a product over the two kinds of cells. -/
lemma prod_both (A : Finset ι) (g : ι → Label V → ℂ) (a : ExtLabel V A) (b : Rest A → Label V) :
    ∏ i, g i (both A a b i) = (∏ i : ↥A, g i.1 (a i)) * ∏ k : Rest A, g k.1 (b k) := by
  rw [← (Pad.indices (val_inj A)).prod_comp, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    change g i.1 (Pad.join (val_inj A) (a, b) i.1) = _
    rw [Pad.join_left]
  · refine Finset.prod_congr rfl fun k _ => ?_
    change g k.1 (Pad.join (val_inj A) (a, b) k.1) = _
    rw [Pad.join_right]

/-- The full amplitude in two steps. -/
theorem ampl_split (cell : V → ι) (A : Finset ι) (X : Finset V) (Ψ : Cfg V → ℂ)
    (a : ExtLabel V A) (b : Rest A → Label V) :
    ampl cell X (both A a b) Ψ = restAmp cell A X b (partAmpl cell A X a Ψ) := by
  set T := extSpinSites cell A X with hT
  let clear : Cfg V → Cfg V := fun σ y => if y ∈ T then 0 else σ y
  have hclear0 : ∀ σ, ∀ y ∈ T, clear σ y = 0 := fun σ y hy => by simp [clear, hy]
  have hclear1 : ∀ σ, ∀ y, y ∉ T → σ y = clear σ y := fun σ y hy => by simp [clear, hy]
  have hrest : ∀ σ τ : Cfg V, (∀ y, y ∉ T → σ y = τ y) →
      ∏ k : Rest A, cellVec (cellSites cell X k.1) (b k) τ =
        ∏ k : Rest A, cellVec (cellSites cell X k.1) (b k) σ := by
    intro σ τ h
    refine Finset.prod_congr rfl fun k _ => ?_
    refine HubbardTexture.cellVec_congr _ _ _ _ fun y hy => (h y fun hyT => ?_).symm
    have h1 : cell y = k.1 := (Finset.mem_filter.mp hy).2.1
    have h2 : cell y ∈ A := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hyT).1).2
    exact rest_not_mem k (h1 ▸ h2)
  unfold ampl restAmp partAmpl partialInner
  rw [← hT]
  have hR : ∀ τ : Cfg V, conj (∏ k : Rest A, cellVec (cellSites cell X k.1) (b k) τ) *
      (if ∀ y ∈ T, τ y = 0 then
        ∑ σ : Cfg V, if ∀ y, y ∉ T → σ y = τ y then conj (extProdVec cell A X a σ) * Ψ σ else 0
      else 0) =
      ∑ σ : Cfg V, if (∀ y ∈ T, τ y = 0) ∧ (∀ y, y ∉ T → σ y = τ y) then
        conj (∏ i, cellVec (cellSites cell X i) (both A a b i) σ) * Ψ σ else 0 := by
    intro τ
    by_cases h : ∀ y ∈ T, τ y = 0
    · rw [ite_eq_left h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases h' : ∀ y, y ∉ T → σ y = τ y
      · rw [ite_eq_left h', ite_eq_left ⟨h, h'⟩, hrest σ τ h',
          prod_both A (fun i p => cellVec (cellSites cell X i) p σ), map_mul]
        unfold extProdVec
        ring
      · rw [ite_eq_right h', ite_eq_right fun hc => h' hc.2, mul_zero]
    · rw [ite_eq_right h, mul_zero]
      exact (Finset.sum_eq_zero fun σ _ => ite_eq_right fun hc => h hc.1).symm
  rw [Finset.sum_congr rfl fun τ _ => hR τ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single (clear σ)]
  · rw [ite_eq_left ⟨hclear0 σ, hclear1 σ⟩]
  · intro τ _ hne
    refine ite_eq_right fun hc => hne (funext fun y => ?_)
    by_cases hy : y ∈ T
    · rw [hc.1 y hy, hclear0 σ y hy]
    · rw [← hc.2 y hy, hclear1 σ y hy]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The labels of the other cells resolve the identity. -/
theorem rest_integral (cell : V → ι) (A : Finset ι) (X : Finset V) (Φ : Cfg V → ℂ)
    (hΦ : Dummy (extRegion cell A ∪ X) Φ) :
    Integrable (fun b => ‖restAmp cell A X b Φ‖ ^ 2) (allMeasure V (Rest A)) ∧
      ∫ b, ‖restAmp cell A X b Φ‖ ^ 2 ∂allMeasure V (Rest A) = sqn Φ := by
  have h := integral_ampl cell (extRegion cell A ∪ X) Φ hΦ
  have he : Function.Injective (Subtype.val : Rest A → ι) := Subtype.val_injective
  have ht := Pad.transport (V := V) he
    (fun ω => ‖ampl cell (extRegion cell A ∪ X) ω Φ‖ ^ 2) (fun b => ‖restAmp cell A X b Φ‖ ^ 2) (by
      intro b c
      have hk : ∀ k : Rest A, cellSites cell (extRegion cell A ∪ X) k.1 = cellSites cell X k.1 := by
        intro k
        ext y
        simp only [cellSites, extRegion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, not_or]
        constructor
        · exact fun h => ⟨h.1, h.2.2⟩
        · exact fun h => ⟨h.1, fun hy => rest_not_mem k (h.1 ▸ hy), h.2⟩
      have hz : ∀ k : Pad.Extra (Subtype.val : Rest A → ι),
          cellSites cell (extRegion cell A ∪ X) k.1 = ∅ := by
        intro k
        have hkA : k.1 ∈ A := by
          by_contra hc
          exact k.2 ⟨⟨k.1, fun ⟨i, hi⟩ => hc (hi ▸ i.2)⟩, rfl⟩
        ext y
        simp only [cellSites, extRegion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, not_or, Finset.notMem_empty, iff_false]
        exact fun h => h.2.1 (h.1 ▸ hkA)
      have hprod : ∀ σ : Cfg V, ∏ i, cellVec (cellSites cell (extRegion cell A ∪ X) i)
          (Pad.join he (b, c) i) σ =
          (∏ k : Rest A, cellVec (cellSites cell X k.1) (b k) σ) *
            ∏ k : Pad.Extra (Subtype.val : Rest A → ι), if (c k).2 = ∅ then (1 : ℂ) else 0 := by
        intro σ
        rw [← (Pad.indices he).prod_comp, Fintype.prod_sum_type]
        congr 1
        · refine Finset.prod_congr rfl fun k _ => ?_
          change cellVec (cellSites cell (extRegion cell A ∪ X) k.1) (Pad.join he (b, c) k.1) σ = _
          rw [hk, Pad.join_left]
        · refine Finset.prod_congr rfl fun k _ => ?_
          change cellVec (cellSites cell (extRegion cell A ∪ X) k.1) (Pad.join he (b, c) k.1) σ = _
          rw [hz, Pad.join_right, Pad.cellVec_empty]
      by_cases hg : Pad.Good c
      · simp [ampl, restAmp, hprod, hg, hg _]
      · have hz' : (∏ k : Pad.Extra (Subtype.val : Rest A → ι),
            if (c k).2 = ∅ then (1 : ℂ) else 0) = 0 := by
          obtain ⟨k, hk'⟩ := not_forall.mp hg
          exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk')
        simp [ampl, hprod, hg, hz'])
  exact ⟨ht.1.mp h.1, ht.2.symm.trans h.2⟩

/-- Fubini for the two kinds of labels. -/
lemma integral_both (A : Finset ι) {F : (ι → Label V) → ℝ} (hF : Integrable F (allMeasure V ι)) :
    ∫ ω, F ω ∂allMeasure V ι =
      ∫ a, ∫ b, F (both A a b) ∂allMeasure V (Rest A) ∂extLabelMeasure V A := by
  have mp := Pad.join_preserving (V := V) (val_inj A)
  rw [← mp.integral_comp' F]
  have h := integral_prod (F ∘ Pad.join (val_inj A))
    ((mp.integrable_comp_emb (Pad.join (val_inj A)).measurableEmbedding).mpr hF)
  convert h <;> rfl

/-- The labels in `E` of a full label. -/
def toExt (A : Finset ι) (ω : ι → Label V) : ExtLabel V A := fun i => ω i.1

omit [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] in
lemma toExt_both (A : Finset ι) (a : ExtLabel V A) (b : Rest A → Label V) :
    toExt A (both A a b) = a :=
  funext fun i => Pad.join_left (val_inj A) a b i

/-- The main step: differences of two amplitudes with coefficients that depend on labels in `E`. -/
theorem integral_diff (cell : V → ι) (A : Finset ι) {x y : V} (hx : cell x ∈ A) (hy : cell y ∈ A)
    (Y : Finset V) {Ψ Ψ' : Cfg V → ℂ} (hΨ : Dummy (insert x Y) Ψ) (hΨ' : Dummy (insert y Y) Ψ')
    {J : Type} [Fintype J] (u u' : J → ExtLabel V A → ℂ)
    (hint : Integrable (fun ω => ∑ j, ‖u j (toExt A ω) * ampl cell (insert x Y) ω Ψ -
      u' j (toExt A ω) * ampl cell (insert y Y) ω Ψ'‖ ^ 2) (allMeasure V ι)) :
    ∫ ω, ∑ j, ‖u j (toExt A ω) * ampl cell (insert x Y) ω Ψ -
      u' j (toExt A ω) * ampl cell (insert y Y) ω Ψ'‖ ^ 2 ∂allMeasure V ι =
    ∫ a, ∑ j, sqn (fun τ => u j a * partAmpl cell A (insert x Y) a Ψ τ -
      u' j a * partAmpl cell A (insert y Y) a Ψ' τ) ∂extLabelMeasure V A := by
  rw [integral_both A hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  dsimp only
  have hsites : ∀ z, cell z ∈ A → ∀ b Φ, restAmp cell A (insert z Y) b Φ = restAmp cell A Y b Φ := by
    intro z hz b Φ
    unfold restAmp
    refine Finset.sum_congr rfl fun τ _ => ?_
    congr 2
    refine Finset.prod_congr rfl fun k _ => ?_
    congr 1
    ext w
    simp only [cellSites, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, fun hw => rest_not_mem k (h.1 ▸ hw ▸ hz), h.2⟩
  have hdum : ∀ j, Dummy (extRegion cell A ∪ Y)
      (fun τ => u j a * partAmpl cell A (insert x Y) a Ψ τ -
        u' j a * partAmpl cell A (insert y Y) a Ψ' τ) := by
    intro j τ ⟨w, hw, hw0⟩
    have h1 : ∀ z, extRegion cell A ∪ Y ⊆ extRegion cell A ∪ insert z Y := fun z =>
      Finset.union_subset_union_right (Finset.subset_insert z Y)
    dsimp only
    rw [dummy_partAmpl hΨ τ ⟨w, h1 x hw, hw0⟩, dummy_partAmpl hΨ' τ ⟨w, h1 y hw, hw0⟩]
    ring
  have hpt : ∀ b, ∑ j, ‖u j (toExt A (both A a b)) * ampl cell (insert x Y) (both A a b) Ψ -
      u' j (toExt A (both A a b)) * ampl cell (insert y Y) (both A a b) Ψ'‖ ^ 2 =
      ∑ j, ‖restAmp cell A Y b (fun τ => u j a * partAmpl cell A (insert x Y) a Ψ τ -
        u' j a * partAmpl cell A (insert y Y) a Ψ' τ)‖ ^ 2 := by
    intro b
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [toExt_both, ampl_split, ampl_split, hsites x hx, hsites y hy, restAmp_sub]
  rw [funext hpt, integral_finsetSum _ fun j _ => (rest_integral cell A Y _ (hdum j)).1]
  exact Finset.sum_congr rfl fun j _ => (rest_integral cell A Y _ (hdum j)).2

end SquareTJ.CrudeGrad.Full
