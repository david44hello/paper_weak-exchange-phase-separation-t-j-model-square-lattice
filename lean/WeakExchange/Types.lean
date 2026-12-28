-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.LabelTrace
public import WeakExchange.TypesSpin
import Mathlib

/-!
# Cell types in `E`, Lemma 12.1, and conditional spin-measurement comparisons

This module proves Lemma 12.1 and Remark 12.2 (Section 12.2), comparing `E`-localized
cell types (`eFull`, `eEmpty`, `eBad`, and `Pair.full` on `B' = B_K ∩ E`) against
complete-label cell types (`fullAt`, `emptyAt`, `badAt`, and `WeakExchange.OneBody`'s
`Pair.full`, `Pair.empty`, `Pair.bad`), keeping the `1 + localTrace` particle-count
weights throughout:

1. **Pauli entry/trace bounds and measurability of cell types**:
   * `Pair.norm_Γ_entry_le_one` (`‖Γ i j‖ ≤ 1`) and `Pair.localTrace_le_card`
     (`localTrace Y ≤ |Y|`) from the finite Pauli density-matrix inequality `0 ≤ Γ ≤ P`;
   * compactness of the unit spinor sphere `{χ : Spinor | ∑ i, ‖χ i‖² = 1}`, proving via
     `isClosedMap_fst_of_compactSpace` and `continuous_matTraceNorm` that `fullAt`,
     `emptyAt`, `badAt`, `eFull`, `eEmpty`, `eBad` cut out genuine Borel measurable sets
     on any measurable family of pairs (including continuous coherent-spin label spaces).
2. **Fiberwise conditional-measurement analysis and Lemma 12.1**:
   * `ConditionalCellMeasurement`: general conditional-measurement setup covering Remark 12.2
     (arbitrary refinements on `I = Λ \ E` preserving `Ω_σ ∩ B'`, `n_σ` on `B'`, and the
     conditional expectation identity for `1_{B'} Γ_σ 1_{B'}`);
   * full `{ẑ ≤ η}` dichotomy into full-dominant fibers (`eFull`, `¬eEmpty`, `¬eBad`,
     using `Pair.ballKernel`, trace-norm Jensen `matTraceNorm_matrixIntegral_le`, and
     direction sensitivity `matTraceNorm_block_ballKernel_sub_le`) and empty-dominant
     fibers (`eEmpty`, `¬eBad`, conditional empty probability `≥ 1 / 2`), combined with
     the `{ẑ > η}` Markov estimate keeping `1 + Tr Γ'_{\sigma'}`;
   * `lemma_12_1_conditional` and `lemma_12_1_conditional_oneBody`.
3. **Finite discrete `Law` and geometric `Cells` / `ThickBoxes` specializations**:
   * `Law.pushforward`, `lemma_12_1_law`, `lemma_12_1_cells`, and
     `Cells.not_eFull_and_eEmpty_of_near`.
4. **End-to-end quantum `t-J` spin and exchange measurement theorems**:
   * `SpinMeasurementSetup.measurablePairFamily_full`, `measurablePairFamily_loc`, and
     `SpinMeasurementSetup.conditionalCellMeasurement`;
   * `lemma_12_1_spin_measurement`, `lemma_12_1_spin_measurement_normalized`,
     `lemma_12_1_spin_measurement_cells`, and the combined Section 12.2 + Section 4.3
     support-truncation bridge `lemma_12_1_spin_measurement_truncated` directly targeting
     `WeakExchange.OneBody`'s `Pair.bad` and `Pair.empty` on `1_{Ω_σ} Γ_σ 1_{Ω_σ}`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface
open HubbardCoexistence.Phys
open HubbardCoexistence.Phys.Measurement
open HubbardDoping
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

/-! ## Section 1: Pauli bounds on `Pair` and Borel measurability of cell-type events -/

namespace Pair

section PauliBounds

variable {d : Dim} {L : ℕ} [NeZero L] (p : Pair d L)

/-- By the Pauli density-matrix cap `0 ≤ p.Γ ≤ spinProjection p.Ω p.χ`, the local trace on any
region `Y` is at most the site count `Y.card`. -/
lemma localTrace_le_card (Y : Region d L) :
    p.localTrace Y ≤ (Y.card : ℝ) := by
  calc
    p.localTrace Y = ∑ x ∈ Y, ∑ i : Fin 2, (p.Γ (x, i) (x, i)).re := rfl
    _ ≤ ∑ _x ∈ Y, (1 : ℝ) := Finset.sum_le_sum fun x _ => p.row_mass x
    _ = (Y.card : ℝ) := by simp

/-- Every matrix entry of `p.Γ` has norm at most `1` by `0 ≤ p.Γ ≤ P`. -/
lemma norm_Γ_entry_le_one (i j : Orb d L) :
    ‖p.Γ i j‖ ≤ 1 := by
  have hrow_le : ∀ q : Orb d L, (∑ k : Orb d L, ‖p.F q k‖ ^ 2) ≤ 1 := fun q => by
    have h1 : (∑ k : Orb d L, ‖p.F q k‖ ^ 2) ≤
        ∑ a : Fin 2, ∑ k : Orb d L, ‖p.F (q.1, a) k‖ ^ 2 :=
      Finset.single_le_sum (f := fun a : Fin 2 => ∑ k : Orb d L, ‖p.F (q.1, a) k‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ q.2)
    have h2 : (∑ a : Fin 2, ∑ k : Orb d L, ‖p.F (q.1, a) k‖ ^ 2) =
        ∑ k : Orb d L, HubbardTexture.sq2 (fun a => p.F (q.1, a) k) := by
      rw [Finset.sum_comm]; rfl
    exact h1.trans ((le_of_eq h2).trans ((p.row_identity q.1).le.trans (p.row_mass q.1)))
  have hnorm : ‖p.Γ i j‖ ≤ ∑ k : Orb d L, ‖p.F i k‖ * ‖p.F j k‖ := by
    change ‖∑ k : Orb d L, p.F i k * star (p.F j k)‖ ≤ _
    calc
      ‖∑ k : Orb d L, p.F i k * star (p.F j k)‖
        ≤ ∑ k : Orb d L, ‖p.F i k * star (p.F j k)‖ := norm_sum_le _ _
      _ = ∑ k : Orb d L, ‖p.F i k‖ * ‖p.F j k‖ :=
        Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_star]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k : Orb d L => ‖p.F i k‖) (fun k : Orb d L => ‖p.F j k‖)
  have hsum_nn : 0 ≤ ∑ k : Orb d L, ‖p.F i k‖ * ‖p.F j k‖ :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsq : (∑ k : Orb d L, ‖p.F i k‖ * ‖p.F j k‖) ^ 2 ≤ 1 :=
    hcs.trans (by
      nlinarith [hrow_le i, hrow_le j,
        Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => sq_nonneg ‖p.F i k‖,
        Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => sq_nonneg ‖p.F j k‖])
  have hle1 : (∑ k : Orb d L, ‖p.F i k‖ * ‖p.F j k‖) ≤ 1 := by
    nlinarith
  exact hnorm.trans hle1

/-- If `p.emptyAt Ω R η B` holds and `Ω ⊆ p.Ω`, then `(p.restrictSupport Ω).empty R η B`
(`WeakExchange.OneBody`'s `Pair.empty`) holds at the same threshold `η`. -/
lemma empty_restrictSupport_of_emptyAt {Ω B : Region d L} {R η : ℝ}
    (hΩ : Ω ⊆ p.Ω) (he : p.emptyAt Ω R η B) :
    (p.restrictSupport Ω).empty R η B := by
  refine ⟨?_, ?_⟩
  · rw [p.restrictSupport_Ω hΩ]
    exact he.1
  · rw [p.restrictSupport_localTrace Ω B]
    exact (p.localTrace_mono Finset.inter_subset_left).trans he.2

end PauliBounds

end Pair

section Measurability

/-- The unit sphere `{χ : Spinor | ∑ i, ‖χ i‖² = 1}` in `ℂ²`. -/
def unitSpinorSet : Set Spinor :=
  {χ : Spinor | ∑ i : Fin 2, ‖χ i‖ ^ 2 = 1}

lemma isClosed_unitSpinorSet : IsClosed unitSpinorSet :=
  isClosed_eq
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).norm.pow 2))
    continuous_const

/-- Compactness of the unit spinor sphere in `ℂ²`. -/
theorem isCompact_unitSpinors : IsCompact unitSpinorSet := by
  refine (isCompact_closedBall (0 : Spinor) 1).of_isClosed_subset isClosed_unitSpinorSet ?_
  intro χ hχ
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hi : ‖χ i‖ ^ 2 ≤ 1 := by
    rw [← hχ]
    exact Finset.single_le_sum (f := fun j : Fin 2 => ‖χ j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [norm_nonneg (χ i)]

lemma continuous_blochVec_apply (a : Fin 3) :
    Continuous (fun χ : Spinor => blochVec χ a) := by
  unfold blochVec
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def]
  exact Complex.continuous_re.comp <|
    continuous_finsetSum _ fun i _ =>
      (Complex.continuous_conj.comp (continuous_apply i)).mul <|
        continuous_finsetSum _ fun j _ =>
          continuous_const.mul (continuous_apply j)

lemma continuous_ballKernel_entry {d : Dim} {L : ℕ} [NeZero L] (R : ℝ) (i j : Orb d L) :
    Continuous (fun χ : Spinor => Pair.ballKernel d L R χ i j) := by
  simp only [Pair.ballKernel, rankOneProj, Matrix.of_apply, RCLike.star_def]
  exact (((continuous_apply i.2).mul
    (Complex.continuous_conj.comp (continuous_apply j.2))).mul continuous_const).div_const _

/-- Closedness of the `(χ_field, Γ)` locus admitting a unit spinor witness `χ` whose Bloch
variation and `ballKernel` trace-norm discrepancy on `Y₀` are both at most `η`. -/
theorem isClosed_exists_unitSpinor_ballKernel {d : Dim} {L : ℕ} [NeZero L]
    (R η : ℝ) (Y₀ : Region d L) :
    IsClosed {q : (Sites d L → Spinor) × (Orb d L → Orb d L → ℂ) |
      ∃ χ : Spinor, (∑ i, ‖χ i‖ ^ 2) = 1 ∧
        (∑ x ∈ Y₀, ∑ j : Fin 3, (blochVec (q.1 x) j - blochVec χ j) ^ 2) / R ^ d.toNat ≤ η ∧
        Holes.matTraceNorm (Pair.block Y₀ (Matrix.of q.2 - Pair.ballKernel d L R χ)) ≤ η} := by
  let X := (Sites d L → Spinor) × (Orb d L → Orb d L → ℂ)
  let U := {χ : Spinor // χ ∈ unitSpinorSet}
  have : CompactSpace U := isCompact_iff_compactSpace.mp isCompact_unitSpinors
  let f₁ : X × U → ℝ := fun p =>
    (∑ x ∈ Y₀, ∑ j : Fin 3, (blochVec (p.1.1 x) j - blochVec p.2.1 j) ^ 2) / R ^ d.toNat
  let f₂ : X × U → ℝ := fun p =>
    Holes.matTraceNorm (Pair.block Y₀ (Matrix.of p.1.2 - Pair.ballKernel d L R p.2.1))
  have hf₁ : Continuous f₁ := by
    refine (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun j _ => ?_).div_const _
    have h_px : Continuous (fun p : X × U => p.1.1 x) :=
      (continuous_apply x).comp (continuous_fst.comp (continuous_fst : Continuous (Prod.fst : X × U → X)))
    have h_u : Continuous (fun p : X × U => p.2.1) :=
      continuous_subtype_val.comp (continuous_snd : Continuous (Prod.snd : X × U → U))
    exact (((continuous_blochVec_apply j).comp h_px).sub
      ((continuous_blochVec_apply j).comp h_u)).pow 2
  have hf₂ : Continuous f₂ := by
    have hmat : Continuous (fun p : X × U =>
        Pair.block Y₀ (Matrix.of p.1.2 - Pair.ballKernel d L R p.2.1)) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [Pair.block, Matrix.of_apply, Matrix.sub_apply]
      by_cases hij : i.1 ∈ Y₀ ∧ j.1 ∈ Y₀
      · simp only [hij, and_self, ↓reduceIte]
        have h_pij : Continuous (fun p : X × U => p.1.2 i j) :=
          (continuous_apply j).comp ((continuous_apply i).comp
            (continuous_snd.comp (continuous_fst : Continuous (Prod.fst : X × U → X))))
        have h_bij : Continuous (fun p : X × U => Pair.ballKernel d L R p.2.1 i j) :=
          (continuous_ballKernel_entry R i j).comp
            (continuous_subtype_val.comp (continuous_snd : Continuous (Prod.snd : X × U → U)))
        exact h_pij.sub h_bij
      · simp only [hij, ↓reduceIte]
        exact continuous_const
    exact continuous_matTraceNorm.comp hmat
  let S : Set (X × U) := {p : X × U | f₁ p ≤ η ∧ f₂ p ≤ η}
  have hS : IsClosed S :=
    (isClosed_le hf₁ continuous_const).inter (isClosed_le hf₂ continuous_const)
  have himg : IsClosed (Prod.fst '' S) := isClosedMap_fst_of_compactSpace S hS
  convert himg using 1
  ext q
  constructor
  · rintro ⟨χ, hχ, h1, h2⟩
    exact ⟨(q, ⟨χ, hχ⟩), ⟨h1, h2⟩, rfl⟩
  · rintro ⟨⟨_, ⟨χ, hχ⟩⟩, ⟨h1, h2⟩, rfl⟩
    exact ⟨χ, hχ, h1, h2⟩

/-- Entrywise measurability of a family of one-body pairs `p : α₀ → Pair d L` and low-exchange
regions `Ω : α₀ → Region d L`. -/
structure MeasurablePairFamily {α₀ : Type*} [MeasurableSpace α₀]
    {d : Dim} {L : ℕ} [NeZero L] (p : α₀ → Pair d L) (Ω : α₀ → Region d L) : Prop where
  measurable_χ : ∀ (x : Sites d L) (i : Fin 2), Measurable fun σ => (p σ).χ x i
  measurable_Γ : ∀ i j : Orb d L, Measurable fun σ => (p σ).Γ i j
  measurable_mem_Ω : ∀ x : Sites d L, MeasurableSet {σ | x ∈ Ω σ}

namespace MeasurablePairFamily

section Basic

variable {α₀ : Type*} [MeasurableSpace α₀] {d : Dim} {L : ℕ} [NeZero L]
  {p : α₀ → Pair d L} {Ω : α₀ → Region d L}

lemma comp {α₁ : Type*} [MeasurableSpace α₁]
    (h : MeasurablePairFamily p Ω) {g : α₁ → α₀} (hg : Measurable g) :
    MeasurablePairFamily (fun τ => p (g τ)) (fun τ => Ω (g τ)) where
  measurable_χ x i := (h.measurable_χ x i).comp hg
  measurable_Γ i j := (h.measurable_Γ i j).comp hg
  measurable_mem_Ω x := hg (h.measurable_mem_Ω x)

lemma measurable_fields (h : MeasurablePairFamily p Ω) :
    Measurable (fun σ : α₀ => ((p σ).χ, fun i j : Orb d L => (p σ).Γ i j)) :=
  (Measurable.of_eval fun x => Measurable.of_eval fun i => h.measurable_χ x i).prodMk
    (Measurable.of_eval fun i => Measurable.of_eval fun j => h.measurable_Γ i j)

lemma measurable_localTrace (h : MeasurablePairFamily p Ω) (Y : Region d L) :
    Measurable (fun σ : α₀ => (p σ).localTrace Y) := by
  unfold Pair.localTrace
  exact Finset.measurable_sum Y fun x _ =>
    Finset.measurable_sum Finset.univ fun i _ =>
      Complex.continuous_re.measurable.comp (h.measurable_Γ (x, i) (x, i))

lemma measurable_card_sdiff (h : MeasurablePairFamily p Ω) (B : Region d L) :
    Measurable (fun σ : α₀ => ((B \ Ω σ).card : ℝ)) := by
  have heq : (fun σ : α₀ => ((B \ Ω σ).card : ℝ)) =
      fun σ => ∑ x ∈ B, if x ∈ Ω σ then (0 : ℝ) else 1 := by
    funext σ
    have h1 : B \ Ω σ = B.filter (fun x => x ∉ Ω σ) := by
      ext x; simp [Finset.mem_sdiff]
    calc
      ((B \ Ω σ).card : ℝ) = ((B.filter fun x => x ∉ Ω σ).card : ℝ) := by rw [h1]
      _ = (((∑ x ∈ B, if x ∉ Ω σ then (1 : ℕ) else 0) : ℕ) : ℝ) := by rw [Finset.card_filter]
      _ = ∑ x ∈ B, if x ∈ Ω σ then (0 : ℝ) else 1 := by
        push_cast
        exact Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ Ω σ <;> simp [hx]
  rw [heq]
  exact Finset.measurable_sum B fun x _ =>
    Measurable.ite (h.measurable_mem_Ω x) measurable_const measurable_const

lemma measurable_card_inter (h : MeasurablePairFamily p Ω) (B : Region d L) :
    Measurable (fun σ : α₀ => ((B ∩ Ω σ).card : ℝ)) := by
  have heq : (fun σ : α₀ => ((B ∩ Ω σ).card : ℝ)) =
      fun σ => ∑ x ∈ B, if x ∈ Ω σ then (1 : ℝ) else 0 := by
    funext σ
    have h1 : B ∩ Ω σ = B.filter (fun x => x ∈ Ω σ) := Finset.filter_mem_eq_inter.symm
    calc
      ((B ∩ Ω σ).card : ℝ) = ((B.filter fun x => x ∈ Ω σ).card : ℝ) := by rw [h1]
      _ = (((∑ x ∈ B, if x ∈ Ω σ then (1 : ℕ) else 0) : ℕ) : ℝ) := by rw [Finset.card_filter]
      _ = ∑ x ∈ B, if x ∈ Ω σ then (1 : ℝ) else 0 := by
        push_cast
        exact Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ Ω σ <;> simp [hx]
  rw [heq]
  exact Finset.measurable_sum B fun x _ =>
    Measurable.ite (h.measurable_mem_Ω x) measurable_const measurable_const

lemma measurableSet_fullAt (h : MeasurablePairFamily p Ω) (R η : ℝ) (B : Region d L) :
    MeasurableSet {σ : α₀ | (p σ).fullAt (Ω σ) R η B} := by
  have h1 : MeasurableSet {σ : α₀ | ((B \ Ω σ).card : ℝ) / R ^ d.toNat ≤ η} :=
    measurableSet_le ((h.measurable_card_sdiff B).div_const _) measurable_const
  have h2 : MeasurableSet {σ : α₀ |
      ∃ χ : Spinor, (∑ i, ‖χ i‖ ^ 2) = 1 ∧
        (∑ x ∈ B, ∑ j : Fin 3, (blochVec ((p σ).χ x) j - blochVec χ j) ^ 2) / R ^ d.toNat ≤ η ∧
        Holes.matTraceNorm (Pair.block B ((p σ).Γ - Pair.ballKernel d L R χ)) ≤ η} :=
    h.measurable_fields (isClosed_exists_unitSpinor_ballKernel R η B).measurableSet
  exact h1.inter h2

lemma measurableSet_emptyAt (h : MeasurablePairFamily p Ω) (R η : ℝ) (B : Region d L) :
    MeasurableSet {σ : α₀ | (p σ).emptyAt (Ω σ) R η B} :=
  (measurableSet_le ((h.measurable_card_inter B).div_const _) measurable_const).inter
    (measurableSet_le (h.measurable_localTrace B) measurable_const)

lemma measurableSet_badAt (h : MeasurablePairFamily p Ω) (R η : ℝ) (B : Region d L) :
    MeasurableSet {σ : α₀ | (p σ).badAt (Ω σ) R η B} :=
  (h.measurableSet_fullAt R η B).compl.inter (h.measurableSet_emptyAt R η B).compl

lemma measurableSet_eFull (h : MeasurablePairFamily p Ω) (R η' : ℝ) (E B : Region d L) :
    MeasurableSet {σ : α₀ | (p σ).eFull R η' E B} :=
  h.measurable_fields (isClosed_exists_unitSpinor_ballKernel R η' (B ∩ E)).measurableSet

lemma measurableSet_eEmpty (h : MeasurablePairFamily p Ω) (η' : ℝ) (E B : Region d L) :
    MeasurableSet {σ : α₀ | (p σ).eEmpty η' E B} :=
  measurableSet_le (h.measurable_localTrace (B ∩ E)) measurable_const

lemma measurableSet_eBad (h : MeasurablePairFamily p Ω) (R η' : ℝ) (E B : Region d L) :
    MeasurableSet {σ : α₀ | (p σ).eBad R η' E B} :=
  (h.measurableSet_eFull R η' E B).compl.inter (h.measurableSet_eEmpty η' E B).compl

lemma measurable_restrictSupport (h : MeasurablePairFamily p Ω) :
    MeasurablePairFamily (fun σ => (p σ).restrictSupport (Ω σ)) Ω where
  measurable_χ x i := h.measurable_χ x i
  measurable_Γ i j := by
    have heq : (fun σ : α₀ => ((p σ).restrictSupport (Ω σ)).Γ i j) =
        fun σ => if i.1 ∈ Ω σ then (if j.1 ∈ Ω σ then (p σ).Γ i j else 0) else 0 := by
      funext σ
      rw [Pair.restrictSupport_Γ]
      simp only [Pair.block, Matrix.of_apply]
      by_cases hi : i.1 ∈ Ω σ <;> by_cases hj : j.1 ∈ Ω σ <;> simp [hi, hj]
    rw [heq]
    exact Measurable.ite (h.measurable_mem_Ω i.1)
      (Measurable.ite (h.measurable_mem_Ω j.1) (h.measurable_Γ i j) measurable_const)
      measurable_const
  measurable_mem_Ω x := h.measurable_mem_Ω x

end Basic

end MeasurablePairFamily

/-- On any countable discrete measurable space (`MeasurableSingletonClass`), every family of pairs
and regions is measurable. -/
lemma measurablePairFamily_of_countable {α₀ : Type*} [MeasurableSpace α₀]
    [Countable α₀] [MeasurableSingletonClass α₀]
    {d : Dim} {L : ℕ} [NeZero L] (p : α₀ → Pair d L) (Ω : α₀ → Region d L) :
    MeasurablePairFamily p Ω where
  measurable_χ _ _ := measurable_of_countable _
  measurable_Γ _ _ := measurable_of_countable _
  measurable_mem_Ω x := Set.Countable.measurableSet (Set.to_countable {σ | x ∈ Ω σ})

end Measurability

/-! ## Section 2: Explicit constants and conditional-measurement proof of Lemma 12.1 -/

/-- Upper bound `C'_w = ρ_* V_B + 1 ≥ 1` on `localTrace B` of full/empty cells and on the
trace norm of `1_B Γ_p 1_B` when `vol d R B ≤ V_B` and `η ≤ 1`. -/
def cellTraceCap (d : Dim) (V_B : ℝ) : ℝ :=
  rhoStarConst d * V_B + 1

/-- Threshold `η₀(d, V_B, η') > 0` of Lemma 12.1 below which `η ≤ η₀` guarantees that `{ẑ ≤ η}`
fibers are exclusively `E`-full or `E`-empty at threshold `η'`. -/
def typesEta0 (d : Dim) (V_B η' : ℝ) : ℝ :=
  min (1 / 4) (min (η' / 4) ((η' / (8 * cellTraceCap d V_B)) ^ 2))

/-- Constant `C_w(d, V_B, η) > 0` on the right-hand side of both inequalities in Lemma 12.1. -/
def typesConst (d : Dim) (V_B η : ℝ) : ℝ :=
  ((1 + cellTraceCap d V_B) / η + 1) * cellTraceCap d V_B

/-- Cell-scale threshold `η₀(d, w, η')` depending only on `(d, w, η')` for `Cells d L R w`. -/
def cellsEta0 (d : Dim) (w η' : ℝ) : ℝ :=
  typesEta0 d ((41 * w) ^ d.toNat) η'

/-- Cell-scale constant `C_w(d, w, η)` depending only on `(d, w, η)` for `Cells d L R w`. -/
def cellsTypesConst (d : Dim) (w η : ℝ) : ℝ :=
  typesConst d ((41 * w) ^ d.toNat) η

/-- Canonical `E`-type threshold `η' = ρ_* / 4` satisfying `0 < η'` and `2 η' < ρ_*`. -/
def defaultEtaPrime (d : Dim) : ℝ :=
  rhoStarConst d / 4

lemma one_le_cellTraceCap (d : Dim) {V_B : ℝ} (hV : 0 ≤ V_B) :
    1 ≤ cellTraceCap d V_B := by
  unfold cellTraceCap
  have := Sec1.rhoStarConst_pos d
  linarith [mul_nonneg this.le hV]

lemma cellTraceCap_pos (d : Dim) {V_B : ℝ} (hV : 0 ≤ V_B) :
    0 < cellTraceCap d V_B :=
  zero_lt_one.trans_le (one_le_cellTraceCap d hV)

lemma typesEta0_pos (d : Dim) {V_B η' : ℝ} (hV : 0 ≤ V_B) (hη' : 0 < η') :
    0 < typesEta0 d V_B η' := by
  unfold typesEta0
  have := cellTraceCap_pos d hV
  positivity

lemma typesConst_pos (d : Dim) {V_B η : ℝ} (hV : 0 ≤ V_B) (hη : 0 < η) :
    0 < typesConst d V_B η := by
  unfold typesConst
  have := cellTraceCap_pos d hV
  positivity

lemma cellsEta0_pos (d : Dim) {w η' : ℝ} (hw : 0 ≤ w) (hη' : 0 < η') :
    0 < cellsEta0 d w η' :=
  typesEta0_pos d (by positivity) hη'

lemma cellsTypesConst_pos (d : Dim) {w η : ℝ} (hw : 0 ≤ w) (hη : 0 < η) :
    0 < cellsTypesConst d w η :=
  typesConst_pos d (by positivity) hη

lemma defaultEtaPrime_pos (d : Dim) : 0 < defaultEtaPrime d := by
  unfold defaultEtaPrime
  have := Sec1.rhoStarConst_pos d
  positivity

lemma two_mul_defaultEtaPrime_lt (d : Dim) : 2 * defaultEtaPrime d < rhoStarConst d := by
  unfold defaultEtaPrime
  have := Sec1.rhoStarConst_pos d
  linarith

/-- Conditional measurement relationship between complete labels `σ ∈ α` decomposed as
`join σ' σ''` (`σ' ∈ α'`, `σ'' ∈ α''`) and `E`-localized labels `σ' ∈ α'` on `B' = B ∩ E`.
Captures both the concrete Section 12.1--12.2 spin-exchange measurement and any admissible
refinement on `I = Λ \ E` described in Remark 12.2 (`\label{g:rem:coarse}`). -/
structure ConditionalCellMeasurement
    {d : Dim} {L : ℕ} [NeZero L]
    {α α' α'' : Type*} [MeasurableSpace α] [MeasurableSpace α'] [MeasurableSpace α'']
    (μ : Measure α) (μ' : Measure α') (μ'' : Measure α'')
    (join : α' → α'' → α)
    (w : α → ℝ) (w' : α' → ℝ)
    (p : α → Pair d L) (Ω : α → Region d L)
    (p' : α' → Pair d L) (Ω' : α' → Region d L)
    (E B : Region d L) : Prop where
  weight_nonneg : ∀ σ, 0 ≤ w σ
  measurable_weight : Measurable w
  marginal_integrable : ∀ σ', Integrable (fun σ'' => w (join σ' σ'')) μ''
  marginal_eq : ∀ σ', (∫ σ'', w (join σ' σ'') ∂μ'') = w' σ'
  locWeight_integrable : Integrable w' μ'
  measurable_locWeight : Measurable w'
  measurable_join_right : ∀ σ', Measurable (join σ')
  measurable_full : MeasurablePairFamily p Ω
  measurable_loc : MeasurablePairFamily p' Ω'
  tower_of_bound : ∀ (G : α → ℝ) (K : ℝ),
    Measurable G → (∀ σ, ‖G σ‖ ≤ K * w σ) →
    Integrable G μ ∧
      Integrable (fun σ' => ∫ σ'', G (join σ' σ'') ∂μ'') μ' ∧
      (∫ σ', (∫ σ'', G (join σ' σ'') ∂μ'') ∂μ') = ∫ σ, G σ ∂μ
  bloch_determined : ∀ σ' σ'', 0 < w (join σ' σ'') →
    ∀ x ∈ B ∩ E, blochVec ((p (join σ' σ'')).χ x) = blochVec ((p' σ').χ x)
  omega_determined : ∀ σ' σ'', 0 < w (join σ' σ'') →
    Ω (join σ' σ'') ∩ (B ∩ E) = Ω' σ' ∩ (B ∩ E)
  cond_block_eq : ∀ σ',
    matrixIntegral μ'' (fun σ'' =>
      ((w (join σ' σ'') : ℝ) : ℂ) • Pair.block (B ∩ E) (p (join σ' σ'')).Γ) =
    ((w' σ' : ℝ) : ℂ) • Pair.block (B ∩ E) (p' σ').Γ

namespace ConditionalCellMeasurement

section FiberProof

variable {d : Dim} {L : ℕ} [NeZero L]
  {α α' α'' : Type*} [MeasurableSpace α] [MeasurableSpace α'] [MeasurableSpace α'']
  {μ : Measure α} {μ' : Measure α'} {μ'' : Measure α''}
  {join : α' → α'' → α}
  {w : α → ℝ} {w' : α' → ℝ}
  {p : α → Pair d L} {Ω : α → Region d L}
  {p' : α' → Pair d L} {Ω' : α' → Region d L}
  {E B : Region d L}

/-- Product-measure constructor for `ConditionalCellMeasurement` on `α = α' × α''`. -/
lemma ofProd [SFinite μ'] [SFinite μ'']
    {w : α' × α'' → ℝ} {w' : α' → ℝ}
    {p : α' × α'' → Pair d L} {Ω : α' × α'' → Region d L}
    {p' : α' → Pair d L} {Ω' : α' → Region d L}
    (hw_nn : ∀ q, 0 ≤ w q)
    (hw_meas : Measurable w)
    (hw_int : Integrable w (μ'.prod μ''))
    (hmarg_int : ∀ σ', Integrable (fun σ'' => w (σ', σ'')) μ'')
    (hmarg_eq : ∀ σ', (∫ σ'', w (σ', σ'') ∂μ'') = w' σ')
    (hw'_meas : Measurable w')
    (hfull_meas : MeasurablePairFamily p Ω)
    (hloc_meas : MeasurablePairFamily p' Ω')
    (hbloch : ∀ σ' σ'', 0 < w (σ', σ'') →
      ∀ x ∈ B ∩ E, blochVec ((p (σ', σ'')).χ x) = blochVec ((p' σ').χ x))
    (homega : ∀ σ' σ'', 0 < w (σ', σ'') →
      Ω (σ', σ'') ∩ (B ∩ E) = Ω' σ' ∩ (B ∩ E))
    (hblock : ∀ σ',
      matrixIntegral μ'' (fun σ'' =>
        ((w (σ', σ'') : ℝ) : ℂ) • Pair.block (B ∩ E) (p (σ', σ'')).Γ) =
      ((w' σ' : ℝ) : ℂ) • Pair.block (B ∩ E) (p' σ').Γ) :
    ConditionalCellMeasurement (μ'.prod μ'') μ' μ'' Prod.mk w w' p Ω p' Ω' E B where
  weight_nonneg := hw_nn
  measurable_weight := hw_meas
  marginal_integrable := hmarg_int
  marginal_eq := hmarg_eq
  locWeight_integrable := by
    have h1 := hw_int.integral_prod_left
    simpa only [hmarg_eq] using h1
  measurable_locWeight := hw'_meas
  measurable_join_right σ' := measurable_const.prodMk measurable_id
  measurable_full := hfull_meas
  measurable_loc := hloc_meas
  tower_of_bound G K hG_meas hG_bnd := by
    have hK : Integrable (fun q => K * w q) (μ'.prod μ'') := hw_int.const_mul K
    have hG_int : Integrable G (μ'.prod μ'') :=
      hK.mono' hG_meas.aestronglyMeasurable (Filter.Eventually.of_forall hG_bnd)
    exact ⟨hG_int, hG_int.integral_prod_left, (integral_prod G hG_int).symm⟩
  bloch_determined := hbloch
  omega_determined := homega
  cond_block_eq := hblock

lemma locWeight_nonneg
    (C : ConditionalCellMeasurement μ μ' μ'' join w w' p Ω p' Ω' E B) (σ' : α') :
    0 ≤ w' σ' := by
  rw [← C.marginal_eq σ']
  exact integral_nonneg fun σ'' => C.weight_nonneg (join σ' σ'')

lemma measurable_fiber
    (C : ConditionalCellMeasurement μ μ' μ'' join w w' p Ω p' Ω' E B) (σ' : α') :
    MeasurablePairFamily (fun σ'' => p (join σ' σ'')) (fun σ'' => Ω (join σ' σ'')) :=
  C.measurable_full.comp (C.measurable_join_right σ')

lemma cond_block_integrable
    (C : ConditionalCellMeasurement μ μ' μ'' join w w' p Ω p' Ω' E B)
    (σ' : α') (i j : Orb d L) :
    Integrable (fun σ'' =>
      (((w (join σ' σ'') : ℝ) : ℂ) • Pair.block (B ∩ E) (p (join σ' σ'')).Γ) i j) μ'' := by
  have hfib := C.measurable_fiber σ'
  have hm : Measurable (fun σ'' =>
      (((w (join σ' σ'') : ℝ) : ℂ) • Pair.block (B ∩ E) (p (join σ' σ'')).Γ) i j) := by
    by_cases hij : i.1 ∈ B ∩ E ∧ j.1 ∈ B ∩ E
    · have heq : (fun σ'' =>
          (((w (join σ' σ'') : ℝ) : ℂ) • Pair.block (B ∩ E) (p (join σ' σ'')).Γ) i j) =
          fun σ'' => ((w (join σ' σ'') : ℝ) : ℂ) * (p (join σ' σ'')).Γ i j := by
        funext σ''
        simp only [Pair.block, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        rw [ite_eq_left hij]
      rw [heq]
      exact (Complex.continuous_ofReal.measurable.comp
        (C.measurable_weight.comp (C.measurable_join_right σ'))).mul (hfib.measurable_Γ i j)
    · have heq : (fun σ'' =>
          (((w (join σ' σ'') : ℝ) : ℂ) • Pair.block (B ∩ E) (p (join σ' σ'')).Γ) i j) =
          fun _ => 0 := by
        funext σ''
        simp only [Pair.block, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        rw [ite_eq_right hij, mul_zero]
      rw [heq]
      exact measurable_const
  refine (C.marginal_integrable σ').mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun σ'' => ?_)
  simp only [Pair.block, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  by_cases hij : i.1 ∈ B ∩ E ∧ j.1 ∈ B ∩ E
  · rw [ite_eq_left hij, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (C.weight_nonneg _)]
    exact mul_le_of_le_one_right (C.weight_nonneg _) ((p _).norm_Γ_entry_le_one i j)
  · rw [ite_eq_right hij, mul_zero, norm_zero]
    exact C.weight_nonneg _

/-- Auxiliary bad-cell random variable `z_σ = 1(K is bad) (C'_w + Tr Γ^B_σ)` of Lemma 12.1. -/
def badAux (V_B R η : ℝ) (p : Pair d L) (Ω B : Region d L) : ℝ :=
  open Classical in
  if p.badAt Ω R η B then cellTraceCap d V_B + p.localTrace B else 0

lemma badAux_nonneg {V_B R η : ℝ} (hV : 0 ≤ V_B) (p : Pair d L) (Ω B : Region d L) :
    0 ≤ badAux V_B R η p Ω B := by
  classical
  unfold badAux
  split_ifs
  · exact add_nonneg (cellTraceCap_pos d hV).le (p.localTrace_nonneg B)
  · exact le_rfl

lemma badAux_le_cap_mul {V_B R η : ℝ} (hV : 0 ≤ V_B) (p : Pair d L) (Ω B : Region d L) :
    open Classical in
    badAux V_B R η p Ω B ≤
      cellTraceCap d V_B * (if p.badAt Ω R η B then 1 + p.localTrace B else 0) := by
  classical
  unfold badAux
  have h1 : 1 ≤ cellTraceCap d V_B := one_le_cellTraceCap d hV
  have ht : 0 ≤ p.localTrace B := p.localTrace_nonneg B
  split_ifs
  · nlinarith
  · simp

lemma integrable_fiber_mul_of_bound
    (C : ConditionalCellMeasurement μ μ' μ'' join w w' p Ω p' Ω' E B)
    (σ' : α') {f : α → ℝ} (K : ℝ)
    (hf_meas : Measurable f) (hf_bnd : ∀ σ, ‖f σ‖ ≤ K) :
    Integrable (fun σ'' => w (join σ' σ'') * f (join σ' σ'')) μ'' := by
  have hm : Measurable (fun σ'' => w (join σ' σ'') * f (join σ' σ'')) :=
    (C.measurable_weight.comp (C.measurable_join_right σ')).mul
      (hf_meas.comp (C.measurable_join_right σ'))
  refine ((C.marginal_integrable σ').const_mul (max K 0)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun σ'' => ?_)
  rw [norm_mul, Real.norm_of_nonneg (C.weight_nonneg _), mul_comm (max K 0)]
  exact mul_le_mul_of_nonneg_left ((hf_bnd _).trans (le_max_left K 0)) (C.weight_nonneg _)

lemma measurable_badAux (C : ConditionalCellMeasurement μ μ' μ'' join w w' p Ω p' Ω' E B)
    (V_B R η : ℝ) :
    Measurable (fun σ : α => badAux V_B R η (p σ) (Ω σ) B) := by
  classical
  unfold badAux
  exact Measurable.ite (C.measurable_full.measurableSet_badAt R η B)
    (measurable_const.add (C.measurable_full.measurable_localTrace B)) measurable_const

lemma measurable_badInd_one_add_trace
    (C : ConditionalCellMeasurement μ μ' μ'' join w w' p Ω p' Ω' E B) (R η : ℝ) :
    open Classical in
    Measurable (fun σ : α =>
      if (p σ).badAt (Ω σ) R η B then 1 + (p σ).localTrace B else 0) := by
  classical
  exact Measurable.ite (C.measurable_full.measurableSet_badAt R η B)
    (measurable_const.add (C.measurable_full.measurable_localTrace B)) measurable_const

lemma measurable_emptyInd
    (C : ConditionalCellMeasurement μ μ' μ'' join w w' p Ω p' Ω' E B) (R η : ℝ) :
    open Classical in
    Measurable (fun σ : α => if (p σ).emptyAt (Ω σ) R η B then (1 : ℝ) else 0) := by
  classical
  exact Measurable.ite (C.measurable_full.measurableSet_emptyAt R η B)
    measurable_const measurable_const

lemma measurable_fullInd
    (C : ConditionalCellMeasurement μ μ' μ'' join w w' p Ω p' Ω' E B) (R η : ℝ) :
    open Classical in
    Measurable (fun σ : α => if (p σ).fullAt (Ω σ) R η B then (1 : ℝ) else 0) := by
  classical
  exact Measurable.ite (C.measurable_full.measurableSet_fullAt R η B)
    measurable_const measurable_const

lemma integrable_fiber_badAux
    (C : ConditionalCellMeasurement μ μ' μ'' join w w' p Ω p' Ω' E B)
    (σ' : α') {V_B R η : ℝ} (hV : 0 ≤ V_B) :
    Integrable (fun σ'' =>
      w (join σ' σ'') * badAux V_B R η (p (join σ' σ'')) (Ω (join σ' σ'')) B) μ'' := by
  classical
  refine C.integrable_fiber_mul_of_bound σ' (cellTraceCap d V_B + (B.card : ℝ))
    (C.measurable_badAux V_B R η) fun σ => ?_
  rw [Real.norm_of_nonneg (badAux_nonneg hV _ _ _)]
  unfold badAux
  split_ifs
  · linarith [(p σ).localTrace_le_card B]
  · have := cellTraceCap_pos d hV; positivity

lemma integrable_fiber_badInd
    (C : ConditionalCellMeasurement μ μ' μ'' join w w' p Ω p' Ω' E B)
    (σ' : α') (R η : ℝ) :
    open Classical in
    Integrable (fun σ'' =>
      w (join σ' σ'') *
        (if (p (join σ' σ'')).badAt (Ω (join σ' σ'')) R η B then
          1 + (p (join σ' σ'')).localTrace B else 0)) μ'' := by
  classical
  refine C.integrable_fiber_mul_of_bound σ' (1 + (B.card : ℝ))
    (C.measurable_badInd_one_add_trace R η) fun σ => ?_
  split_ifs
  · rw [Real.norm_of_nonneg (add_nonneg zero_le_one ((p σ).localTrace_nonneg B))]
    linarith [(p σ).localTrace_le_card B]
  · rw [norm_zero]; positivity

lemma integrable_fiber_emptyInd
    (C : ConditionalCellMeasurement μ μ' μ'' join w w' p Ω p' Ω' E B)
    (σ' : α') (R η : ℝ) :
    open Classical in
    Integrable (fun σ'' =>
      w (join σ' σ'') *
        (if (p (join σ' σ'')).emptyAt (Ω (join σ' σ'')) R η B then (1 : ℝ) else 0)) μ'' := by
  classical
  refine C.integrable_fiber_mul_of_bound σ' 1 (C.measurable_emptyInd R η) fun _ => ?_
  split_ifs <;> norm_num

lemma integrable_fiber_fullInd
    (C : ConditionalCellMeasurement μ μ' μ'' join w w' p Ω p' Ω' E B)
    (σ' : α') (R η : ℝ) :
    open Classical in
    Integrable (fun σ'' =>
      w (join σ' σ'') *
        (if (p (join σ' σ'')).fullAt (Ω (join σ' σ'')) R η B then (1 : ℝ) else 0)) μ'' := by
  classical
  refine C.integrable_fiber_mul_of_bound σ' 1 (C.measurable_fullInd R η) fun _ => ?_
  split_ifs <;> norm_num

/-- Exact conditional-trace identity:
`w' σ' * (p' σ').localTrace (B ∩ E) = ∫ σ'', w (join σ' σ'') * (p (join σ' σ'')).localTrace (B ∩ E)`. -/
lemma cond_localTrace_eq
    (C : ConditionalCellMeasurement μ μ' μ'' join w w' p Ω p' Ω' E B) (σ' : α') :
    w' σ' * (p' σ').localTrace (B ∩ E) =
      ∫ σ'', w (join σ' σ'') * (p (join σ' σ'')).localTrace (B ∩ E) ∂μ'' := by
  have hblk := congrArg (fun M : Kernel d L => M.trace.re) (C.cond_block_eq σ')
  have hrhs : (((w' σ' : ℝ) : ℂ) • Pair.block (B ∩ E) (p' σ').Γ).trace.re =
      w' σ' * (p' σ').localTrace (B ∩ E) := by
    rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      ← (p' σ').localTrace_eq_re_trace_block (B ∩ E)]
  rw [hrhs] at hblk
  rw [← hblk]
  rw [Matrix.trace, Complex.re_sum]
  have hint_diag : ∀ k : Orb d L,
      Integrable (fun σ'' =>
        ((((w (join σ' σ'') : ℝ) : ℂ) •
          Pair.block (B ∩ E) (p (join σ' σ'')).Γ) k k).re) μ'' :=
    fun k => Complex.reCLM.integrable_comp (C.cond_block_integrable σ' k k)
  have hdiag : ∀ k : Orb d L,
      ((matrixIntegral μ'' (fun σ'' =>
        ((w (join σ' σ'') : ℝ) : ℂ) • Pair.block (B ∩ E) (p (join σ' σ'')).Γ)).diag k).re =
      ∫ σ'', ((((w (join σ' σ'') : ℝ) : ℂ) •
        Pair.block (B ∩ E) (p (join σ' σ'')).Γ) k k).re ∂μ'' := fun k => by
    dsimp only [Matrix.diag_apply, matrixIntegral, Matrix.of_apply]
    exact (Complex.reCLM.integral_comp_comm (C.cond_block_integrable σ' k k)).symm
  simp_rw [hdiag]
  rw [← integral_finsetSum _ fun k _ => hint_diag k]
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ'' => ?_)
  dsimp only
  have hpt : (∑ k : Orb d L,
      ((((w (join σ' σ'') : ℝ) : ℂ) •
        Pair.block (B ∩ E) (p (join σ' σ'')).Γ) k k).re) =
      (((w (join σ' σ'') : ℝ) : ℂ) • Pair.block (B ∩ E) (p (join σ' σ'')).Γ).trace.re := by
    rw [Matrix.trace, Complex.re_sum]; rfl
  rw [hpt, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
    ← (p (join σ' σ'')).localTrace_eq_re_trace_block (B ∩ E)]

/-- Conditional particle-count upper bound `Tr Γ'_{\sigma'} ≤ C'_w + ẑ` (weighted by `w' σ'`). -/
theorem cond_localTrace_le
    (C : ConditionalCellMeasurement μ μ' μ'' join w w' p Ω p' Ω' E B)
    {V_B R η : ℝ} (hR : 0 < R) (hη : η ≤ 1) (hVB : vol d R B ≤ V_B) (σ' : α') :
    w' σ' * (p' σ').localTrace (B ∩ E) ≤
      w' σ' * cellTraceCap d V_B +
        ∫ σ'', w (join σ' σ'') * badAux V_B R η (p (join σ' σ'')) (Ω (join σ' σ'')) B ∂μ'' := by
  classical
  have hV_nn : 0 ≤ V_B := (show 0 ≤ vol d R B by unfold vol; positivity).trans hVB
  have hint_tr := C.integrable_fiber_mul_of_bound σ' ((B ∩ E).card : ℝ)
    (C.measurable_full.measurable_localTrace (B ∩ E))
    (fun σ => by
      rw [Real.norm_of_nonneg ((p σ).localTrace_nonneg _)]
      exact (p σ).localTrace_le_card _)
  have hint_cap : Integrable (fun σ'' => w (join σ' σ'') * cellTraceCap d V_B) μ'' :=
    (C.marginal_integrable σ').mul_const _
  have hint_z := C.integrable_fiber_badAux σ' (R := R) (η := η) hV_nn
  rw [C.cond_localTrace_eq σ', ← C.marginal_eq σ', ← integral_mul_const,
    ← integral_add hint_cap hint_z]
  refine integral_mono hint_tr (hint_cap.add hint_z) fun σ'' => ?_
  dsimp only
  have hmono : (p (join σ' σ'')).localTrace (B ∩ E) ≤ (p (join σ' σ'')).localTrace B :=
    (p (join σ' σ'')).localTrace_mono Finset.inter_subset_left
  have hw_nn := C.weight_nonneg (join σ' σ'')
  unfold badAux
  by_cases hb : (p (join σ' σ'')).badAt (Ω (join σ' σ'')) R η B
  · rw [ite_eq_left hb]
    have hC := cellTraceCap_pos d hV_nn
    nlinarith
  · rw [ite_eq_right hb, mul_zero, add_zero]
    have hnb := (p (join σ' σ'')).localTrace_le_of_not_badAt hR hη hb
    have hρ := Sec1.rhoStarConst_pos d
    have hle : (p (join σ' σ'')).localTrace B ≤ cellTraceCap d V_B := by
      unfold cellTraceCap
      linarith [mul_le_mul_of_nonneg_left hVB hρ.le]
    exact mul_le_mul_of_nonneg_left (hmono.trans hle) hw_nn

/-- Full and empty outcomes cannot both appear with positive weight in the same fiber `σ'`
when `1 ≤ vol d R (B ∩ E)` and `η ≤ 1 / 4`. -/
theorem not_fullAt_and_emptyAt_in_fiber
    (C : ConditionalCellMeasurement μ μ' μ'' join w w' p Ω p' Ω' E B)
    {R η : ℝ} (hR : 0 < R) (hvol : 1 ≤ vol d R (B ∩ E)) (hη : η ≤ 1 / 4)
    (σ' : α') {σ''₁ σ''₂ : α''}
    (hw₁ : 0 < w (join σ' σ''₁))
    (hf₁ : (p (join σ' σ''₁)).fullAt (Ω (join σ' σ''₁)) R η B)
    (hw₂ : 0 < w (join σ' σ''₂))
    (he₂ : (p (join σ' σ''₂)).emptyAt (Ω (join σ' σ''₂)) R η B) : False := by
  let B' := B ∩ E
  have hsub₁ : B' \ Ω' σ' ⊆ B \ Ω (join σ' σ''₁) := by
    intro x hx
    obtain ⟨hxB', hxnot⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hxB').1, fun hxΩ₁ => hxnot ?_⟩
    have hmem : x ∈ Ω (join σ' σ''₁) ∩ (B ∩ E) := Finset.mem_inter.mpr ⟨hxΩ₁, hxB'⟩
    rw [C.omega_determined σ' σ''₁ hw₁] at hmem
    exact (Finset.mem_inter.mp hmem).1
  have hsub₂ : B' ∩ Ω' σ' ⊆ B ∩ Ω (join σ' σ''₂) := by
    intro x hx
    obtain ⟨hxB', hxΩ'⟩ := Finset.mem_inter.mp hx
    have hmem : x ∈ Ω' σ' ∩ (B ∩ E) := Finset.mem_inter.mpr ⟨hxΩ', hxB'⟩
    rw [← C.omega_determined σ' σ''₂ hw₂] at hmem
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxB').1, (Finset.mem_inter.mp hmem).1⟩
  have hv₁ : ((B' \ Ω' σ').card : ℝ) / R ^ d.toNat ≤ η :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub₁))
      (by positivity)).trans hf₁.1
  have hv₂ : ((B' ∩ Ω' σ').card : ℝ) / R ^ d.toNat ≤ η :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub₂))
      (by positivity)).trans he₂.1
  have hpart : (B'.card : ℝ) = ((B' ∩ Ω' σ').card : ℝ) + ((B' \ Ω' σ').card : ℝ) := by
    have hd : Disjoint (B' ∩ Ω' σ') (B' \ Ω' σ') := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hu : (B' ∩ Ω' σ') ∪ (B' \ Ω' σ') = B' := by
      ext x; by_cases hx : x ∈ Ω' σ' <;> simp [hx]
    have hc : (B' ∩ Ω' σ').card + (B' \ Ω' σ').card = B'.card := by
      rw [← Finset.card_union_of_disjoint hd, hu]
    exact_mod_cast hc.symm
  have hvol_eq : vol d R B' =
      ((B' ∩ Ω' σ').card : ℝ) / R ^ d.toNat + ((B' \ Ω' σ').card : ℝ) / R ^ d.toNat := by
    unfold vol; rw [hpart, add_div]
  linarith

/-- Full-dominant fiber theorem in `{ẑ ≤ η}`: if at least one positive-weight point in the fiber
`σ'` is `fullAt`, then `K` is `E`-full at `(p' σ')`, is neither `E`-empty nor `E`-bad, and has
conditional `fullAt` probability at least `1 - η / C'_w`. -/
theorem eFull_of_cond_bad_le_of_exists_fullAt
    (C : ConditionalCellMeasurement μ μ' μ'' join w w' p Ω p' Ω' E B)
    {V_B R η η' : ℝ}
    (hR : 0 < R) (hB : HasLatticeLift B)
    (hvol : 1 ≤ vol d R (B ∩ E)) (hVB : vol d R B ≤ V_B)
    (hη'0 : 0 < η') (hη'1 : 2 * η' < rhoStarConst d)
    (hη0 : 0 ≤ η) (hη_le : η ≤ typesEta0 d V_B η')
    {σ' : α'} (hw' : 0 < w' σ')
    (hz : (∫ σ'', w (join σ' σ'') *
        badAux V_B R η (p (join σ' σ'')) (Ω (join σ' σ'')) B ∂μ'') ≤ η * w' σ')
    (hex : ∃ σ''₀ : α'', 0 < w (join σ' σ''₀) ∧
      (p (join σ' σ''₀)).fullAt (Ω (join σ' σ''₀)) R η B) :
    open Classical in
    (1 - η / cellTraceCap d V_B) * w' σ' ≤
        (∫ σ'', w (join σ' σ'') *
          (if (p (join σ' σ'')).fullAt (Ω (join σ' σ'')) R η B then 1 else 0) ∂μ'') ∧
      (p' σ').eFull R η' E B ∧
      ¬(p' σ').eEmpty η' E B ∧
      ¬(p' σ').eBad R η' E B := by
  classical
  have hV_nn : 0 ≤ V_B := (show 0 ≤ vol d R B by unfold vol; positivity).trans hVB
  have hC_ge1 : 1 ≤ cellTraceCap d V_B := one_le_cellTraceCap d hV_nn
  have hC_pos : 0 < cellTraceCap d V_B := zero_lt_one.trans_le hC_ge1
  have hη_quarter : η ≤ 1 / 4 := hη_le.trans (min_le_left _ _)
  have hη_eta'4 : η ≤ η' / 4 := hη_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη_sq : η ≤ (η' / (8 * cellTraceCap d V_B)) ^ 2 :=
    hη_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨σ''₀, hw₀, hfull₀⟩ := hex
  have hno_emp : ∀ σ'' : α'', 0 < w (join σ' σ'') →
      ¬(p (join σ' σ'')).emptyAt (Ω (join σ' σ'')) R η B :=
    fun σ'' hw'' hemp => C.not_fullAt_and_emptyAt_in_fiber hR hvol hη_quarter σ' hw₀ hfull₀ hw'' hemp
  -- First conclusion: conditional probability of `fullAt` is at least `1 - η / C'_w`.
  have hprob_full :
      (1 - η / cellTraceCap d V_B) * w' σ' ≤
        ∫ σ'', w (join σ' σ'') *
          (if (p (join σ' σ'')).fullAt (Ω (join σ' σ'')) R η B then 1 else 0) ∂μ'' := by
    have hint_f := C.integrable_fiber_fullInd σ' R η
    have hint_z := C.integrable_fiber_badAux σ' (R := R) (η := η) hV_nn
    have hint_zc : Integrable (fun σ'' =>
        (w (join σ' σ'') * badAux V_B R η (p (join σ' σ'')) (Ω (join σ' σ'')) B) /
          cellTraceCap d V_B) μ'' := hint_z.div_const _
    have hsum_ge : w' σ' ≤
        (∫ σ'', w (join σ' σ'') *
          (if (p (join σ' σ'')).fullAt (Ω (join σ' σ'')) R η B then 1 else 0) ∂μ'') +
        (∫ σ'', w (join σ' σ'') *
          badAux V_B R η (p (join σ' σ'')) (Ω (join σ' σ'')) B ∂μ'') / cellTraceCap d V_B := by
      rw [← C.marginal_eq σ', ← integral_div, ← integral_add hint_f hint_zc]
      refine integral_mono (C.marginal_integrable σ') (hint_f.add hint_zc) fun σ'' => ?_
      dsimp only
      rcases (C.weight_nonneg (join σ' σ'')).eq_or_lt with hw0 | hw_pos
      · simp [← hw0]
      by_cases hf : (p (join σ' σ'')).fullAt (Ω (join σ' σ'')) R η B
      · rw [ite_eq_left hf, mul_one]
        have hnn : 0 ≤ w (join σ' σ'') *
            badAux V_B R η (p (join σ' σ'')) (Ω (join σ' σ'')) B / cellTraceCap d V_B :=
          div_nonneg (mul_nonneg hw_pos.le (badAux_nonneg hV_nn _ _ _)) hC_pos.le
        linarith
      · have he : ¬(p (join σ' σ'')).emptyAt (Ω (join σ' σ'')) R η B := hno_emp σ'' hw_pos
        have hb : (p (join σ' σ'')).badAt (Ω (join σ' σ'')) R η B := ⟨hf, he⟩
        rw [ite_eq_right hf, mul_zero, zero_add]
        unfold badAux
        rw [ite_eq_left hb]
        have h1 : cellTraceCap d V_B ≤ cellTraceCap d V_B + (p (join σ' σ'')).localTrace B :=
          le_add_of_nonneg_right ((p _).localTrace_nonneg B)
        rw [le_div_iff₀ hC_pos]
        exact mul_le_mul_of_nonneg_left h1 hw_pos.le
    have hdiv : (∫ σ'', w (join σ' σ'') *
        badAux V_B R η (p (join σ' σ'')) (Ω (join σ' σ'')) B ∂μ'') / cellTraceCap d V_B ≤
        (η / cellTraceCap d V_B) * w' σ' := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hz hC_pos.le
    linarith
  -- Second conclusion: `(p' σ').eFull R η' E B` witnessed by `χ₀` from `σ''₀`.
  have heFull : (p' σ').eFull R η' E B := by
    obtain ⟨_, χ₀, hχ₀, hdir₀, htn₀⟩ := hfull₀
    have hdir_loc :
        (∑ x ∈ B ∩ E, ∑ j : Fin 3, (blochVec ((p' σ').χ x) j - blochVec χ₀ j) ^ 2) /
          R ^ d.toNat ≤ η := by
      have heq_sum :
          (∑ x ∈ B ∩ E, ∑ j : Fin 3, (blochVec ((p' σ').χ x) j - blochVec χ₀ j) ^ 2) =
          ∑ x ∈ B ∩ E, ∑ j : Fin 3, (blochVec ((p (join σ' σ''₀)).χ x) j - blochVec χ₀ j) ^ 2 :=
        Finset.sum_congr rfl fun x hx => by rw [C.bloch_determined σ' σ''₀ hw₀ x hx]
      rw [heq_sum]
      refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans hdir₀
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
        fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hdir_loc' :
        (∑ x ∈ B ∩ E, ∑ j : Fin 3, (blochVec ((p' σ').χ x) j - blochVec χ₀ j) ^ 2) /
          R ^ d.toNat ≤ η' :=
      hdir_loc.trans (by linarith)
    -- Pointwise trace-norm bound across the fiber `σ'`.
    have hpt_tn : ∀ σ'' : α'',
        w (join σ' σ'') *
          Holes.matTraceNorm (Pair.block (B ∩ E)
            ((p (join σ' σ'')).Γ - Pair.ballKernel d L R χ₀)) ≤
        w (join σ' σ'') * (η + 4 * cellTraceCap d V_B * Real.sqrt η) +
          w (join σ' σ'') * badAux V_B R η (p (join σ' σ'')) (Ω (join σ' σ'')) B := by
      intro σ''
      rcases (C.weight_nonneg (join σ' σ'')).eq_or_lt with hw0 | hw_pos
      · simp [← hw0]
      by_cases hf : (p (join σ' σ'')).fullAt (Ω (join σ' σ'')) R η B
      · obtain ⟨_, χ₁, hχ₁, hdir₁, htn₁⟩ := hf
        have hdir₁_loc :
            (∑ x ∈ B ∩ E, ∑ j : Fin 3, (blochVec ((p' σ').χ x) j - blochVec χ₁ j) ^ 2) /
              R ^ d.toNat ≤ η := by
          have heq_sum :
              (∑ x ∈ B ∩ E, ∑ j : Fin 3, (blochVec ((p' σ').χ x) j - blochVec χ₁ j) ^ 2) =
              ∑ x ∈ B ∩ E, ∑ j : Fin 3,
                (blochVec ((p (join σ' σ'')).χ x) j - blochVec χ₁ j) ^ 2 :=
            Finset.sum_congr rfl fun x hx => by rw [C.bloch_determined σ' σ'' hw_pos x hx]
          rw [heq_sum]
          refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans hdir₁
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
            fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        let D : ℝ := ∑ j : Fin 3, (blochVec χ₁ j - blochVec χ₀ j) ^ 2
        have hD_nn : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hD_le : D ≤ 4 * η := by
          have hpt_x : ∀ x ∈ B ∩ E,
              D ≤ 2 * (∑ j : Fin 3, (blochVec ((p' σ').χ x) j - blochVec χ₁ j) ^ 2) +
                2 * (∑ j : Fin 3, (blochVec ((p' σ').χ x) j - blochVec χ₀ j) ^ 2) := by
            intro x _
            dsimp [D]
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun j _ => ?_
            nlinarith [sq_nonneg ((blochVec ((p' σ').χ x) j - blochVec χ₁ j) +
              (blochVec ((p' σ').χ x) j - blochVec χ₀ j))]
          have hsum_D : ((B ∩ E).card : ℝ) * D ≤
              2 * (∑ x ∈ B ∩ E, ∑ j : Fin 3, (blochVec ((p' σ').χ x) j - blochVec χ₁ j) ^ 2) +
              2 * (∑ x ∈ B ∩ E, ∑ j : Fin 3, (blochVec ((p' σ').χ x) j - blochVec χ₀ j) ^ 2) := by
            have h1 := Finset.sum_le_sum hpt_x
            rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum] at h1
            exact h1
          have hvol_D : vol d R (B ∩ E) * D ≤ 4 * η := by
            have hdiv := div_le_div_of_nonneg_right hsum_D (by positivity : (0 : ℝ) ≤ R ^ d.toNat)
            unfold vol
            rw [mul_div_right_comm] at hdiv
            rw [add_div, mul_div_assoc, mul_div_assoc] at hdiv
            linarith [hdir₁_loc, hdir_loc]
          have h1D : 1 * D ≤ vol d R (B ∩ E) * D := mul_le_mul_of_nonneg_right hvol hD_nn
          linarith
        have hsqrt_D : Real.sqrt D ≤ 2 * Real.sqrt η := by
          calc
            Real.sqrt D ≤ Real.sqrt (4 * η) := Real.sqrt_le_sqrt hD_le
            _ = Real.sqrt 4 * Real.sqrt η := Real.sqrt_mul (by norm_num) η
            _ = 2 * Real.sqrt η := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hball_diff :
            Holes.matTraceNorm
              (Pair.block (B ∩ E) (Pair.ballKernel d L R χ₁ - Pair.ballKernel d L R χ₀)) ≤
            4 * cellTraceCap d V_B * Real.sqrt η := by
          have h1 := (matTraceNorm_block_le (Finset.inter_subset_left : B ∩ E ⊆ B) _).trans
            (matTraceNorm_block_ballKernel_sub_le hB hR hχ₁ hχ₀)
          have hsqrt2 : Real.sqrt 2 ≤ 2 :=
            Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          have hρ := Sec1.rhoStarConst_pos d
          have hM_le : rhoStarConst d * vol d R B ≤ cellTraceCap d V_B := by
            unfold cellTraceCap
            linarith [mul_le_mul_of_nonneg_left hVB hρ.le]
          have hM_nn : 0 ≤ rhoStarConst d * vol d R B := by
            unfold vol; positivity
          calc
            Holes.matTraceNorm
                (Pair.block (B ∩ E) (Pair.ballKernel d L R χ₁ - Pair.ballKernel d L R χ₀))
              ≤ Real.sqrt 2 * Real.sqrt D * (rhoStarConst d * vol d R B) := h1
            _ ≤ 2 * (2 * Real.sqrt η) * cellTraceCap d V_B := by
                have ha : Real.sqrt 2 * Real.sqrt D ≤ 2 * (2 * Real.sqrt η) :=
                  mul_le_mul hsqrt2 hsqrt_D (Real.sqrt_nonneg _) (by norm_num)
                exact mul_le_mul ha hM_le hM_nn (by positivity)
            _ = 4 * cellTraceCap d V_B * Real.sqrt η := by ring
        have htri :
            Holes.matTraceNorm
              (Pair.block (B ∩ E) ((p (join σ' σ'')).Γ - Pair.ballKernel d L R χ₀)) ≤
            η + 4 * cellTraceCap d V_B * Real.sqrt η := by
          have hsplit :
              Pair.block (B ∩ E) ((p (join σ' σ'')).Γ - Pair.ballKernel d L R χ₀) =
                Pair.block (B ∩ E) ((p (join σ' σ'')).Γ - Pair.ballKernel d L R χ₁) +
                  Pair.block (B ∩ E) (Pair.ballKernel d L R χ₁ - Pair.ballKernel d L R χ₀) := by
            ext i j
            simp only [Pair.block, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply]
            split_ifs <;> abel
          rw [hsplit]
          refine (Holes.matTraceNorm_add_le _ _).trans ?_
          have h1 : Holes.matTraceNorm
              (Pair.block (B ∩ E) ((p (join σ' σ'')).Γ - Pair.ballKernel d L R χ₁)) ≤ η :=
            (matTraceNorm_block_le Finset.inter_subset_left _).trans htn₁
          linarith
        have hnn_z : 0 ≤ w (join σ' σ'') *
            badAux V_B R η (p (join σ' σ'')) (Ω (join σ' σ'')) B :=
          mul_nonneg hw_pos.le (badAux_nonneg hV_nn _ _ _)
        nlinarith [mul_le_mul_of_nonneg_left htri hw_pos.le]
      · have he : ¬(p (join σ' σ'')).emptyAt (Ω (join σ' σ'')) R η B := hno_emp σ'' hw_pos
        have hb : (p (join σ' σ'')).badAt (Ω (join σ' σ'')) R η B := ⟨hf, he⟩
        have htri_bad :
            Holes.matTraceNorm
              (Pair.block (B ∩ E) ((p (join σ' σ'')).Γ - Pair.ballKernel d L R χ₀)) ≤
            badAux V_B R η (p (join σ' σ'')) (Ω (join σ' σ'')) B := by
          unfold badAux
          rw [ite_eq_left hb]
          have hsplit :
              Pair.block (B ∩ E) ((p (join σ' σ'')).Γ - Pair.ballKernel d L R χ₀) =
                Pair.block (B ∩ E) (p (join σ' σ'')).Γ -
                  Pair.block (B ∩ E) (Pair.ballKernel d L R χ₀) := by
            ext i j
            simp only [Pair.block, Matrix.of_apply, Matrix.sub_apply]
            split_ifs <;> simp
          rw [hsplit]
          refine (matTraceNorm_sub_le _ _).trans ?_
          rw [(p (join σ' σ'')).matTraceNorm_block_gamma (B ∩ E)]
          have h1 : (p (join σ' σ'')).localTrace (B ∩ E) ≤ (p (join σ' σ'')).localTrace B :=
            (p (join σ' σ'')).localTrace_mono Finset.inter_subset_left
          have h2 : Holes.matTraceNorm (Pair.block (B ∩ E) (Pair.ballKernel d L R χ₀)) ≤
              cellTraceCap d V_B := by
            refine (matTraceNorm_block_le (Finset.inter_subset_left : B ∩ E ⊆ B) _).trans ?_
            rw [matTraceNorm_block_ballKernel hB hR hχ₀]
            unfold cellTraceCap
            have hρ := Sec1.rhoStarConst_pos d
            linarith [mul_le_mul_of_nonneg_left hVB hρ.le]
          linarith
        have hnn_1 : 0 ≤ w (join σ' σ'') * (η + 4 * cellTraceCap d V_B * Real.sqrt η) :=
          mul_nonneg hw_pos.le (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left htri_bad hw_pos.le]
    -- Apply matrix trace-norm Jensen inequality over `μ''`.
    let Mfam : α'' → Kernel d L := fun σ'' =>
      ((w (join σ' σ'') : ℝ) : ℂ) •
        Pair.block (B ∩ E) ((p (join σ' σ'')).Γ - Pair.ballKernel d L R χ₀)
    have hMfam_int : ∀ i j : Orb d L, Integrable (fun σ'' => Mfam σ'' i j) μ'' := by
      intro i j
      have hconst : Integrable (fun σ'' =>
          (((w (join σ' σ'') : ℝ) : ℂ) •
            Pair.block (B ∩ E) (Pair.ballKernel d L R χ₀)) i j) μ'' :=
        (Complex.ofRealCLM.integrable_comp (C.marginal_integrable σ')).mul_const _
      refine ((C.cond_block_integrable σ' i j).sub hconst).congr
        (Filter.Eventually.of_forall fun σ'' => ?_)
      simp only [Mfam, Pi.sub_apply, Pair.block, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.of_apply, smul_eq_mul]
      split_ifs <;> ring
    have hMfam_eq :
        matrixIntegral μ'' Mfam =
          ((w' σ' : ℝ) : ℂ) • Pair.block (B ∩ E) ((p' σ').Γ - Pair.ballKernel d L R χ₀) := by
      ext i j
      have hcond_ij := congrFun (congrFun (C.cond_block_eq σ') i) j
      simp only [matrixIntegral, Mfam, Pair.block, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.of_apply, smul_eq_mul] at hcond_ij ⊢
      by_cases hij : i.1 ∈ B ∩ E ∧ j.1 ∈ B ∩ E
      · simp_rw [ite_eq_left hij] at hcond_ij ⊢
        have heq_fn : (fun σ'' =>
            ((w (join σ' σ'') : ℝ) : ℂ) *
              ((p (join σ' σ'')).Γ i j - Pair.ballKernel d L R χ₀ i j)) =
            fun σ'' =>
              ((w (join σ' σ'') : ℝ) : ℂ) * (p (join σ' σ'')).Γ i j -
                ((w (join σ' σ'') : ℝ) : ℂ) * Pair.ballKernel d L R χ₀ i j := by
          funext σ''; ring
        rw [heq_fn]
        have hi1 : Integrable (fun σ'' =>
            ((w (join σ' σ'') : ℝ) : ℂ) * (p (join σ' σ'')).Γ i j) μ'' := by
          refine (C.cond_block_integrable σ' i j).congr (Filter.Eventually.of_forall fun σ'' => ?_)
          simp only [Pair.block, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
          rw [ite_eq_left hij]
        have hi2 : Integrable (fun σ'' =>
            ((w (join σ' σ'') : ℝ) : ℂ) * Pair.ballKernel d L R χ₀ i j) μ'' :=
          (Complex.ofRealCLM.integrable_comp (C.marginal_integrable σ')).mul_const _
        have hofr : (∫ a, ((w (join σ' a) : ℝ) : ℂ) ∂μ'') =
            ((∫ a, w (join σ' a) ∂μ'' : ℝ) : ℂ) :=
          Complex.ofRealCLM.integral_comp_comm (C.marginal_integrable σ')
        rw [integral_sub hi1 hi2, hcond_ij, integral_mul_const, hofr, C.marginal_eq σ']
        ring
      · simp_rw [ite_eq_right hij, mul_zero]
        exact integral_zero _ _
    have hjensen := matTraceNorm_matrixIntegral_le hMfam_int
    rw [hMfam_eq, matTraceNorm_smul, Complex.norm_real, Real.norm_of_nonneg hw'.le] at hjensen
    have hint_Mfam_tn : Integrable (fun σ'' => Holes.matTraceNorm (Mfam σ'')) μ'' :=
      integrable_matTraceNorm_of_entries hMfam_int
    have hMfam_tn_eq : ∀ σ'',
        Holes.matTraceNorm (Mfam σ'') =
          w (join σ' σ'') *
            Holes.matTraceNorm (Pair.block (B ∩ E)
              ((p (join σ' σ'')).Γ - Pair.ballKernel d L R χ₀)) := fun σ'' => by
      dsimp only [Mfam]
      rw [matTraceNorm_smul, Complex.norm_real,
        Real.norm_of_nonneg (C.weight_nonneg (join σ' σ''))]
    have hint_rhs1 : Integrable (fun σ'' =>
        w (join σ' σ'') * (η + 4 * cellTraceCap d V_B * Real.sqrt η)) μ'' :=
      (C.marginal_integrable σ').mul_const _
    have hint_rhs2 := C.integrable_fiber_badAux σ' (R := R) (η := η) hV_nn
    have hint_rhs12 : Integrable (fun σ'' =>
        w (join σ' σ'') * (η + 4 * cellTraceCap d V_B * Real.sqrt η) +
          w (join σ' σ'') * badAux V_B R η (p (join σ' σ'')) (Ω (join σ' σ'')) B) μ'' :=
      hint_rhs1.add hint_rhs2
    have hint_le :
        (∫ σ'', Holes.matTraceNorm (Mfam σ'') ∂μ'') ≤
          w' σ' * (2 * η + 4 * cellTraceCap d V_B * Real.sqrt η) := by
      have h1 := integral_mono hint_Mfam_tn hint_rhs12
        (fun σ'' => by dsimp only; rw [hMfam_tn_eq σ'']; exact hpt_tn σ'')
      rw [integral_add hint_rhs1 hint_rhs2, integral_mul_const, C.marginal_eq σ'] at h1
      linarith
    have htn_loc :
        Holes.matTraceNorm (Pair.block (B ∩ E) ((p' σ').Γ - Pair.ballKernel d L R χ₀)) ≤
          2 * η + 4 * cellTraceCap d V_B * Real.sqrt η :=
      le_of_mul_le_mul_left (hjensen.trans hint_le) hw'
    have hsqrt_le : Real.sqrt η ≤ η' / (8 * cellTraceCap d V_B) := by
      have hpos_rhs : 0 ≤ η' / (8 * cellTraceCap d V_B) := by positivity
      calc
        Real.sqrt η ≤ Real.sqrt ((η' / (8 * cellTraceCap d V_B)) ^ 2) :=
          Real.sqrt_le_sqrt hη_sq
        _ = η' / (8 * cellTraceCap d V_B) := Real.sqrt_sq hpos_rhs
    have h4sqrt : 4 * cellTraceCap d V_B * Real.sqrt η ≤ η' / 2 := by
      calc
        4 * cellTraceCap d V_B * Real.sqrt η
          ≤ 4 * cellTraceCap d V_B * (η' / (8 * cellTraceCap d V_B)) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ = η' / 2 := by field_simp [hC_pos.ne']; ring
    exact ⟨χ₀, hχ₀, hdir_loc', htn_loc.trans (by linarith)⟩
  have hnot_eEmpty : ¬(p' σ').eEmpty η' E B :=
    fun hemp => (p' σ').not_eFull_and_eEmpty hvol hη'1 ⟨heFull, hemp⟩
  have hnot_eBad : ¬(p' σ').eBad R η' E B :=
    fun hbad => hbad.1 heFull
  exact ⟨hprob_full, heFull, hnot_eEmpty, hnot_eBad⟩

/-- Empty-dominant fiber theorem in `{ẑ ≤ η}`: if no positive-weight point in the fiber `σ'` is
`fullAt`, then `K` is `E`-empty at `(p' σ')`, is not `E`-bad, and has conditional `emptyAt`
probability at least `1 / 2` (`w' σ' ≤ 2 * ∫ w * 1_{emptyAt}`). -/
theorem eEmpty_of_cond_bad_le_of_forall_not_fullAt
    (C : ConditionalCellMeasurement μ μ' μ'' join w w' p Ω p' Ω' E B)
    {V_B R η η' : ℝ}
    (hVB : 0 ≤ V_B) (hη0 : 0 ≤ η) (hη_le : η ≤ typesEta0 d V_B η')
    {σ' : α'} (hw' : 0 < w' σ')
    (hz : (∫ σ'', w (join σ' σ'') *
        badAux V_B R η (p (join σ' σ'')) (Ω (join σ' σ'')) B ∂μ'') ≤ η * w' σ')
    (hno_full : ∀ σ'' : α'', 0 < w (join σ' σ'') →
      ¬(p (join σ' σ'')).fullAt (Ω (join σ' σ'')) R η B) :
    open Classical in
    w' σ' ≤ 2 * (∫ σ'', w (join σ' σ'') *
        (if (p (join σ' σ'')).emptyAt (Ω (join σ' σ'')) R η B then 1 else 0) ∂μ'') ∧
      (p' σ').eEmpty η' E B ∧
      ¬(p' σ').eBad R η' E B := by
  classical
  have hC_ge1 : 1 ≤ cellTraceCap d V_B := one_le_cellTraceCap d hVB
  have hC_pos : 0 < cellTraceCap d V_B := zero_lt_one.trans_le hC_ge1
  have hη_quarter : η ≤ 1 / 4 := hη_le.trans (min_le_left _ _)
  have hη_eta'4 : η ≤ η' / 4 := hη_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hint_e := C.integrable_fiber_emptyInd σ' R η
  have hint_z := C.integrable_fiber_badAux σ' (R := R) (η := η) hVB
  have hint_zc : Integrable (fun σ'' =>
      (w (join σ' σ'') * badAux V_B R η (p (join σ' σ'')) (Ω (join σ' σ'')) B) /
        cellTraceCap d V_B) μ'' := hint_z.div_const _
  -- Conditional probability of `emptyAt` is at least `1 - η / C'_w ≥ 3 / 4 ≥ 1 / 2`.
  have hprob_emp :
      w' σ' ≤ 2 * (∫ σ'', w (join σ' σ'') *
        (if (p (join σ' σ'')).emptyAt (Ω (join σ' σ'')) R η B then 1 else 0) ∂μ'') := by
    have hsum_ge : w' σ' ≤
        (∫ σ'', w (join σ' σ'') *
          (if (p (join σ' σ'')).emptyAt (Ω (join σ' σ'')) R η B then 1 else 0) ∂μ'') +
        (∫ σ'', w (join σ' σ'') *
          badAux V_B R η (p (join σ' σ'')) (Ω (join σ' σ'')) B ∂μ'') / cellTraceCap d V_B := by
      rw [← C.marginal_eq σ', ← integral_div, ← integral_add hint_e hint_zc]
      refine integral_mono (C.marginal_integrable σ') (hint_e.add hint_zc) fun σ'' => ?_
      dsimp only
      rcases (C.weight_nonneg (join σ' σ'')).eq_or_lt with hw0 | hw_pos
      · simp [← hw0]
      by_cases he : (p (join σ' σ'')).emptyAt (Ω (join σ' σ'')) R η B
      · rw [ite_eq_left he, mul_one]
        have hnn : 0 ≤ w (join σ' σ'') *
            badAux V_B R η (p (join σ' σ'')) (Ω (join σ' σ'')) B / cellTraceCap d V_B :=
          div_nonneg (mul_nonneg hw_pos.le (badAux_nonneg hVB _ _ _)) hC_pos.le
        linarith
      · have hf : ¬(p (join σ' σ'')).fullAt (Ω (join σ' σ'')) R η B := hno_full σ'' hw_pos
        have hb : (p (join σ' σ'')).badAt (Ω (join σ' σ'')) R η B := ⟨hf, he⟩
        rw [ite_eq_right he, mul_zero, zero_add]
        unfold badAux
        rw [ite_eq_left hb, le_div_iff₀ hC_pos]
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right ((p _).localTrace_nonneg B)) hw_pos.le
    have hdiv : (∫ σ'', w (join σ' σ'') *
        badAux V_B R η (p (join σ' σ'')) (Ω (join σ' σ'')) B ∂μ'') / cellTraceCap d V_B ≤
        (1 / 2) * w' σ' := by
      calc
        (∫ σ'', w (join σ' σ'') *
            badAux V_B R η (p (join σ' σ'')) (Ω (join σ' σ'')) B ∂μ'') / cellTraceCap d V_B
          ≤ (η * w' σ') / cellTraceCap d V_B :=
            div_le_div_of_nonneg_right hz hC_pos.le
        _ = (η / cellTraceCap d V_B) * w' σ' := (div_mul_eq_mul_div _ _ _).symm
        _ ≤ (1 / 2) * w' σ' := by
            refine mul_le_mul_of_nonneg_right ?_ hw'.le
            rw [div_le_iff₀ hC_pos]
            linarith
    linarith
  -- Bound `(p' σ').localTrace (B ∩ E) ≤ η + ẑ ≤ 2 η ≤ η'`.
  have heEmpty : (p' σ').eEmpty η' E B := by
    unfold Pair.eEmpty
    have hint_tr := C.integrable_fiber_mul_of_bound σ' ((B ∩ E).card : ℝ)
      (C.measurable_full.measurable_localTrace (B ∩ E))
      (fun σ => by
        rw [Real.norm_of_nonneg ((p σ).localTrace_nonneg _)]
        exact (p σ).localTrace_le_card _)
    have hint_η : Integrable (fun σ'' => w (join σ' σ'') * η) μ'' :=
      (C.marginal_integrable σ').mul_const _
    have htr_w : w' σ' * (p' σ').localTrace (B ∩ E) ≤ w' σ' * (2 * η) := by
      have h1 : (∫ σ'', w (join σ' σ'') * (p (join σ' σ'')).localTrace (B ∩ E) ∂μ'') ≤
          (∫ σ'', (w (join σ' σ'') * η +
            w (join σ' σ'') * badAux V_B R η (p (join σ' σ'')) (Ω (join σ' σ'')) B) ∂μ'') := by
        refine integral_mono hint_tr (hint_η.add hint_z) fun σ'' => ?_
        dsimp only
        rcases (C.weight_nonneg (join σ' σ'')).eq_or_lt with hw0 | hw_pos
        · simp [← hw0]
        have hmono : (p (join σ' σ'')).localTrace (B ∩ E) ≤ (p (join σ' σ'')).localTrace B :=
          (p (join σ' σ'')).localTrace_mono Finset.inter_subset_left
        by_cases he : (p (join σ' σ'')).emptyAt (Ω (join σ' σ'')) R η B
        · have hle_η : (p (join σ' σ'')).localTrace (B ∩ E) ≤ η := hmono.trans he.2
          have hnn : 0 ≤ w (join σ' σ'') *
              badAux V_B R η (p (join σ' σ'')) (Ω (join σ' σ'')) B :=
            mul_nonneg hw_pos.le (badAux_nonneg hVB _ _ _)
          nlinarith [mul_le_mul_of_nonneg_left hle_η hw_pos.le]
        · have hf : ¬(p (join σ' σ'')).fullAt (Ω (join σ' σ'')) R η B := hno_full σ'' hw_pos
          have hb : (p (join σ' σ'')).badAt (Ω (join σ' σ'')) R η B := ⟨hf, he⟩
          unfold badAux
          rw [ite_eq_left hb]
          have hle_z : (p (join σ' σ'')).localTrace (B ∩ E) ≤
              cellTraceCap d V_B + (p (join σ' σ'')).localTrace B :=
            hmono.trans (le_add_of_nonneg_left hC_pos.le)
          nlinarith [mul_le_mul_of_nonneg_left hle_z hw_pos.le]
      rw [C.cond_localTrace_eq σ']
      rw [integral_add hint_η hint_z, integral_mul_const, C.marginal_eq σ'] at h1
      linarith
    exact (le_of_mul_le_mul_left htr_w hw').trans (by linarith)
  exact ⟨hprob_emp, heEmpty, fun hbad => hbad.2 heEmpty⟩

/-- Fiberwise form of the first inequality of Lemma 12.1 (`E`-bad with `1 + Tr Γ'_{\sigma'}`). -/
theorem fiber_eBad_le
    (C : ConditionalCellMeasurement μ μ' μ'' join w w' p Ω p' Ω' E B)
    {V_B R η η' : ℝ}
    (hR : 0 < R) (hB : HasLatticeLift B)
    (hvol : 1 ≤ vol d R (B ∩ E)) (hVB : vol d R B ≤ V_B)
    (hη'0 : 0 < η') (hη'1 : 2 * η' < rhoStarConst d)
    (hη0 : 0 < η) (hη_le : η ≤ typesEta0 d V_B η')
    (σ' : α') :
    open Classical in
    w' σ' * (if (p' σ').eBad R η' E B then 1 + (p' σ').localTrace (B ∩ E) else 0) ≤
      typesConst d V_B η *
        ∫ σ'', w (join σ' σ'') *
          (if (p (join σ' σ'')).badAt (Ω (join σ' σ'')) R η B then
            1 + (p (join σ' σ'')).localTrace B else 0) ∂μ'' := by
  classical
  have hV_nn : 0 ≤ V_B := (show 0 ≤ vol d R B by unfold vol; positivity).trans hVB
  have hC_pos : 0 < cellTraceCap d V_B := cellTraceCap_pos d hV_nn
  have hCw_pos : 0 < typesConst d V_B η := typesConst_pos d hV_nn hη0
  have hint_bad := C.integrable_fiber_badInd σ' R η
  have hrhs_nn : 0 ≤ typesConst d V_B η *
      ∫ σ'', w (join σ' σ'') *
        (if (p (join σ' σ'')).badAt (Ω (join σ' σ'')) R η B then
          1 + (p (join σ' σ'')).localTrace B else 0) ∂μ'' :=
    mul_nonneg hCw_pos.le (integral_nonneg fun σ'' => mul_nonneg (C.weight_nonneg _)
      (by split_ifs <;> [exact add_nonneg zero_le_one ((p _).localTrace_nonneg B); exact le_rfl]))
  rcases (C.locWeight_nonneg σ').eq_or_lt with hw'0 | hw'_pos
  · rw [← hw'0, zero_mul]; exact hrhs_nn
  by_cases hebad : (p' σ').eBad R η' E B
  swap
  · rw [ite_eq_right hebad, mul_zero]; exact hrhs_nn
  rw [ite_eq_left hebad]
  let Z : ℝ := ∫ σ'', w (join σ' σ'') *
    badAux V_B R η (p (join σ' σ'')) (Ω (join σ' σ'')) B ∂μ''
  have hZ_gt : η * w' σ' < Z := by
    by_contra hle
    push Not at hle
    by_cases hex : ∃ σ''₀ : α'', 0 < w (join σ' σ''₀) ∧
        (p (join σ' σ''₀)).fullAt (Ω (join σ' σ''₀)) R η B
    · exact (C.eFull_of_cond_bad_le_of_exists_fullAt hR hB hvol hVB hη'0 hη'1 hη0.le hη_le
        hw'_pos hle hex).2.2.2 hebad
    · push Not at hex
      exact (C.eEmpty_of_cond_bad_le_of_forall_not_fullAt hV_nn hη0.le hη_le hw'_pos hle hex).2.2
        hebad
  have hw'_le : w' σ' ≤ Z / η := (le_div_iff₀ hη0).mpr (by linarith)
  have hη_le1 : η ≤ 1 := (hη_le.trans (min_le_left _ _)).trans (by norm_num)
  have htr_le := C.cond_localTrace_le (η := η) hR hη_le1 hVB σ'
  change w' σ' * (p' σ').localTrace (B ∩ E) ≤ w' σ' * cellTraceCap d V_B + Z at htr_le
  have hlhs_le_Z : w' σ' * (1 + (p' σ').localTrace (B ∩ E)) ≤
      ((1 + cellTraceCap d V_B) / η + 1) * Z := by
    have h1 : w' σ' * (1 + (p' σ').localTrace (B ∩ E)) ≤
        w' σ' * (1 + cellTraceCap d V_B) + Z := by linarith
    have h2 : w' σ' * (1 + cellTraceCap d V_B) ≤ (Z / η) * (1 + cellTraceCap d V_B) :=
      mul_le_mul_of_nonneg_right hw'_le (by positivity)
    have h3 : (Z / η) * (1 + cellTraceCap d V_B) + Z =
        ((1 + cellTraceCap d V_B) / η + 1) * Z := by ring
    linarith
  have hint_z := C.integrable_fiber_badAux σ' (R := R) (η := η) hV_nn
  have hZ_le : Z ≤ cellTraceCap d V_B *
      ∫ σ'', w (join σ' σ'') *
        (if (p (join σ' σ'')).badAt (Ω (join σ' σ'')) R η B then
          1 + (p (join σ' σ'')).localTrace B else 0) ∂μ'' := by
    rw [← integral_const_mul]
    refine integral_mono hint_z (hint_bad.const_mul _) fun σ'' => ?_
    dsimp only
    rw [← mul_assoc, mul_comm (cellTraceCap d V_B), mul_assoc]
    exact mul_le_mul_of_nonneg_left (badAux_le_cap_mul hV_nn _ _ _) (C.weight_nonneg _)
  refine hlhs_le_Z.trans ?_
  unfold typesConst
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hZ_le (by positivity)

/-- Fiberwise form of the second inequality of Lemma 12.1 (`E`-empty probability). -/
theorem fiber_eEmpty_le
    (C : ConditionalCellMeasurement μ μ' μ'' join w w' p Ω p' Ω' E B)
    {V_B R η η' : ℝ}
    (hR : 0 < R) (hB : HasLatticeLift B)
    (hvol : 1 ≤ vol d R (B ∩ E)) (hVB : vol d R B ≤ V_B)
    (hη'0 : 0 < η') (hη'1 : 2 * η' < rhoStarConst d)
    (hη0 : 0 < η) (hη_le : η ≤ typesEta0 d V_B η')
    (σ' : α') :
    open Classical in
    w' σ' * (if (p' σ').eEmpty η' E B then (1 : ℝ) else 0) ≤
      2 * (∫ σ'', w (join σ' σ'') *
        (if (p (join σ' σ'')).emptyAt (Ω (join σ' σ'')) R η B then 1 else 0) ∂μ'') +
      typesConst d V_B η *
        (∫ σ'', w (join σ' σ'') *
          (if (p (join σ' σ'')).badAt (Ω (join σ' σ'')) R η B then
            1 + (p (join σ' σ'')).localTrace B else 0) ∂μ'') := by
  classical
  have hV_nn : 0 ≤ V_B := (show 0 ≤ vol d R B by unfold vol; positivity).trans hVB
  have hC_pos : 0 < cellTraceCap d V_B := cellTraceCap_pos d hV_nn
  have hCw_pos : 0 < typesConst d V_B η := typesConst_pos d hV_nn hη0
  have he_nn : 0 ≤ ∫ σ'', w (join σ' σ'') *
      (if (p (join σ' σ'')).emptyAt (Ω (join σ' σ'')) R η B then (1 : ℝ) else 0) ∂μ'' :=
    integral_nonneg fun σ'' => mul_nonneg (C.weight_nonneg _)
      (by split_ifs <;> norm_num)
  have hb_nn : 0 ≤ ∫ σ'', w (join σ' σ'') *
      (if (p (join σ' σ'')).badAt (Ω (join σ' σ'')) R η B then
        1 + (p (join σ' σ'')).localTrace B else 0) ∂μ'' :=
    integral_nonneg fun σ'' => mul_nonneg (C.weight_nonneg _)
      (by split_ifs <;> [exact add_nonneg zero_le_one ((p _).localTrace_nonneg B); exact le_rfl])
  rcases (C.locWeight_nonneg σ').eq_or_lt with hw'0 | hw'_pos
  · rw [← hw'0, zero_mul]; positivity
  by_cases heemp : (p' σ').eEmpty η' E B
  swap
  · rw [ite_eq_right heemp, mul_zero]; positivity
  rw [ite_eq_left heemp, mul_one]
  let Z : ℝ := ∫ σ'', w (join σ' σ'') *
    badAux V_B R η (p (join σ' σ'')) (Ω (join σ' σ'')) B ∂μ''
  by_cases hZ : Z ≤ η * w' σ'
  · by_cases hex : ∃ σ''₀ : α'', 0 < w (join σ' σ''₀) ∧
        (p (join σ' σ''₀)).fullAt (Ω (join σ' σ''₀)) R η B
    · exact False.elim
        ((C.eFull_of_cond_bad_le_of_exists_fullAt hR hB hvol hVB hη'0 hη'1 hη0.le hη_le
          hw'_pos hZ hex).2.2.1 heemp)
    · push Not at hex
      have h2 := (C.eEmpty_of_cond_bad_le_of_forall_not_fullAt hV_nn hη0.le hη_le hw'_pos hZ hex).1
      linarith [mul_nonneg hCw_pos.le hb_nn]
  · push Not at hZ
    have hw'_le : w' σ' ≤ Z / η := (le_div_iff₀ hη0).mpr (by linarith)
    have hZ_nn : 0 ≤ Z := integral_nonneg fun σ'' =>
      mul_nonneg (C.weight_nonneg _) (badAux_nonneg hV_nn _ _ _)
    have h1 : Z / η ≤ ((1 + cellTraceCap d V_B) / η + 1) * Z := by
      have hcoef : 1 / η ≤ (1 + cellTraceCap d V_B) / η + 1 := by
        have : 1 / η ≤ (1 + cellTraceCap d V_B) / η :=
          div_le_div_of_nonneg_right (by linarith) hη0.le
        linarith
      simpa [div_eq_inv_mul, mul_comm] using mul_le_mul_of_nonneg_right hcoef hZ_nn
    have hint_bad := C.integrable_fiber_badInd σ' R η
    have hint_z := C.integrable_fiber_badAux σ' (R := R) (η := η) hV_nn
    have hZ_le : Z ≤ cellTraceCap d V_B *
        ∫ σ'', w (join σ' σ'') *
          (if (p (join σ' σ'')).badAt (Ω (join σ' σ'')) R η B then
            1 + (p (join σ' σ'')).localTrace B else 0) ∂μ'' := by
      rw [← integral_const_mul]
      refine integral_mono hint_z (hint_bad.const_mul _) fun σ'' => ?_
      dsimp only
      rw [← mul_assoc, mul_comm (cellTraceCap d V_B), mul_assoc]
      exact mul_le_mul_of_nonneg_left (badAux_le_cap_mul hV_nn _ _ _) (C.weight_nonneg _)
    have hmarkov : w' σ' ≤ typesConst d V_B η *
        ∫ σ'', w (join σ' σ'') *
          (if (p (join σ' σ'')).badAt (Ω (join σ' σ'')) R η B then
            1 + (p (join σ' σ'')).localTrace B else 0) ∂μ'' := by
      refine (hw'_le.trans h1).trans ?_
      unfold typesConst
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hZ_le (by positivity)
    linarith

end FiberProof

end ConditionalCellMeasurement

/-- **Lemma 12.1** (`\label{g:lem:types}`, Section 12.2, and Remark 12.2 `\label{g:rem:coarse}`):
for any conditional cell measurement localized to `E` on `B' = B ∩ E` with `1 ≤ vol d R (B ∩ E)`,
`vol d R B ≤ V_B`, `0 < η'`, `2 η' < ρ_*`, and `0 < η ≤ typesEta0 d V_B η'`, both the `E`-bad
`1 + Tr Γ'_{\sigma'}` expectation and the `E`-empty probability are controlled by the complete-label
cell statistics with constant `typesConst d V_B η`. -/
theorem lemma_12_1_conditional
    {d : Dim} {L : ℕ} [NeZero L]
    {α α' α'' : Type*} [MeasurableSpace α] [MeasurableSpace α'] [MeasurableSpace α'']
    {μ : Measure α} {μ' : Measure α'} {μ'' : Measure α''}
    {join : α' → α'' → α}
    {w : α → ℝ} {w' : α' → ℝ}
    {p : α → Pair d L} {Ω : α → Region d L}
    {p' : α' → Pair d L} {Ω' : α' → Region d L}
    {E B : Region d L}
    (C : ConditionalCellMeasurement μ μ' μ'' join w w' p Ω p' Ω' E B)
    {V_B R η η' : ℝ}
    (hR : 0 < R) (hB : HasLatticeLift B)
    (hvol : 1 ≤ vol d R (B ∩ E)) (hVB : vol d R B ≤ V_B)
    (hη'0 : 0 < η') (hη'1 : 2 * η' < rhoStarConst d)
    (hη0 : 0 < η) (hη_le : η ≤ typesEta0 d V_B η') :
    open Classical in
    let fBadLoc : α' → ℝ := fun σ' =>
      w' σ' * (if (p' σ').eBad R η' E B then 1 + (p' σ').localTrace (B ∩ E) else 0)
    let fEmpLoc : α' → ℝ := fun σ' =>
      w' σ' * (if (p' σ').eEmpty η' E B then 1 else 0)
    let fBadFull : α → ℝ := fun σ =>
      w σ * (if (p σ).badAt (Ω σ) R η B then 1 + (p σ).localTrace B else 0)
    let fEmpFull : α → ℝ := fun σ =>
      w σ * (if (p σ).emptyAt (Ω σ) R η B then 1 else 0)
    Integrable fBadLoc μ' ∧ Integrable fEmpLoc μ' ∧
      Integrable fBadFull μ ∧ Integrable fEmpFull μ ∧
      (∫ σ', fBadLoc σ' ∂μ') ≤ typesConst d V_B η * (∫ σ, fBadFull σ ∂μ) ∧
      (∫ σ', fEmpLoc σ' ∂μ') ≤
        2 * (∫ σ, fEmpFull σ ∂μ) + typesConst d V_B η * (∫ σ, fBadFull σ ∂μ) := by
  classical
  intro fBadLoc fEmpLoc fBadFull fEmpFull
  have hm_badLoc : Measurable fBadLoc :=
    C.measurable_locWeight.mul <|
      Measurable.ite (C.measurable_loc.measurableSet_eBad R η' E B)
        (measurable_const.add (C.measurable_loc.measurable_localTrace (B ∩ E))) measurable_const
  have hm_empLoc : Measurable fEmpLoc :=
    C.measurable_locWeight.mul <|
      Measurable.ite (C.measurable_loc.measurableSet_eEmpty η' E B)
        measurable_const measurable_const
  have hint_badLoc : Integrable fBadLoc μ' := by
    refine (C.locWeight_integrable.const_mul (1 + ((B ∩ E).card : ℝ))).mono'
      hm_badLoc.aestronglyMeasurable (Filter.Eventually.of_forall fun σ' => ?_)
    dsimp only [fBadLoc]
    rw [norm_mul, Real.norm_of_nonneg (C.locWeight_nonneg σ'), mul_comm (1 + _)]
    refine mul_le_mul_of_nonneg_left ?_ (C.locWeight_nonneg σ')
    split_ifs
    · rw [Real.norm_of_nonneg (add_nonneg zero_le_one ((p' σ').localTrace_nonneg _))]
      linarith [(p' σ').localTrace_le_card (B ∩ E)]
    · rw [norm_zero]; positivity
  have hint_empLoc : Integrable fEmpLoc μ' := by
    refine C.locWeight_integrable.mono' hm_empLoc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun σ' => ?_)
    dsimp only [fEmpLoc]
    rw [norm_mul, Real.norm_of_nonneg (C.locWeight_nonneg σ')]
    split_ifs <;> simp [C.locWeight_nonneg σ']
  have hm_badFull : Measurable fBadFull :=
    C.measurable_weight.mul (C.measurable_badInd_one_add_trace R η)
  have hm_empFull : Measurable fEmpFull :=
    C.measurable_weight.mul (C.measurable_emptyInd R η)
  have htow_bad := C.tower_of_bound fBadFull (1 + (B.card : ℝ)) hm_badFull fun σ => by
    dsimp only [fBadFull]
    rw [norm_mul, Real.norm_of_nonneg (C.weight_nonneg σ), mul_comm (1 + _)]
    refine mul_le_mul_of_nonneg_left ?_ (C.weight_nonneg σ)
    split_ifs
    · rw [Real.norm_of_nonneg (add_nonneg zero_le_one ((p σ).localTrace_nonneg B))]
      linarith [(p σ).localTrace_le_card B]
    · rw [norm_zero]; positivity
  have htow_emp := C.tower_of_bound fEmpFull 1 hm_empFull fun σ => by
    dsimp only [fEmpFull]
    rw [norm_mul, Real.norm_of_nonneg (C.weight_nonneg σ), one_mul]
    split_ifs <;> simp [C.weight_nonneg σ]
  refine ⟨hint_badLoc, hint_empLoc, htow_bad.1, htow_emp.1, ?_, ?_⟩
  · calc
      (∫ σ', fBadLoc σ' ∂μ')
        ≤ ∫ σ', typesConst d V_B η * (∫ σ'', fBadFull (join σ' σ'') ∂μ'') ∂μ' :=
          integral_mono hint_badLoc (htow_bad.2.1.const_mul _)
            (fun σ' => C.fiber_eBad_le hR hB hvol hVB hη'0 hη'1 hη0 hη_le σ')
      _ = typesConst d V_B η * ∫ σ', (∫ σ'', fBadFull (join σ' σ'') ∂μ'') ∂μ' :=
          integral_const_mul _ _
      _ = typesConst d V_B η * ∫ σ, fBadFull σ ∂μ := by rw [htow_bad.2.2]
  · calc
      (∫ σ', fEmpLoc σ' ∂μ')
        ≤ ∫ σ', (2 * (∫ σ'', fEmpFull (join σ' σ'') ∂μ'') +
            typesConst d V_B η * (∫ σ'', fBadFull (join σ' σ'') ∂μ'')) ∂μ' :=
          integral_mono hint_empLoc
            ((htow_emp.2.1.const_mul 2).add (htow_bad.2.1.const_mul _))
            (fun σ' => C.fiber_eEmpty_le hR hB hvol hVB hη'0 hη'1 hη0 hη_le σ')
      _ = 2 * (∫ σ', (∫ σ'', fEmpFull (join σ' σ'') ∂μ'') ∂μ') +
            typesConst d V_B η * (∫ σ', (∫ σ'', fBadFull (join σ' σ'') ∂μ'') ∂μ') := by
          rw [integral_add (htow_emp.2.1.const_mul 2) (htow_bad.2.1.const_mul _),
            integral_const_mul, integral_const_mul]
      _ = 2 * (∫ σ, fEmpFull σ ∂μ) + typesConst d V_B η * (∫ σ, fBadFull σ ∂μ) := by
          rw [htow_emp.2.2, htow_bad.2.2]

/-- `WeakExchange.OneBody` form of Lemma 12.1: when `Ω σ = (p σ).Ω` on complete labels and
`B ∩ E ⊆ (p' σ').Ω` on localized labels (`(p' σ').eFull R η' E B ↔ (p' σ').full R η' (B ∩ E)`),
the `E`-bad predicate is literally `¬(p' σ').full R η' (B ∩ E) ∧ ¬(p' σ').eEmpty η' E B`, and the
right-hand side uses `(p σ).bad R η B` and `(p σ).empty R η B` directly from `WeakExchange.OneBody`. -/
theorem lemma_12_1_conditional_oneBody
    {d : Dim} {L : ℕ} [NeZero L]
    {α α' α'' : Type*} [MeasurableSpace α] [MeasurableSpace α'] [MeasurableSpace α'']
    {μ : Measure α} {μ' : Measure α'} {μ'' : Measure α''}
    {join : α' → α'' → α}
    {w : α → ℝ} {w' : α' → ℝ}
    {p : α → Pair d L} {p' : α' → Pair d L} {Ω' : α' → Region d L}
    {E B : Region d L}
    (C : ConditionalCellMeasurement μ μ' μ'' join w w' p (fun σ => (p σ).Ω) p' Ω' E B)
    (hΩ' : ∀ σ', B ∩ E ⊆ (p' σ').Ω)
    {V_B R η η' : ℝ}
    (hR : 0 < R) (hB : HasLatticeLift B)
    (hvol : 1 ≤ vol d R (B ∩ E)) (hVB : vol d R B ≤ V_B)
    (hη'0 : 0 < η') (hη'1 : 2 * η' < rhoStarConst d)
    (hη0 : 0 < η) (hη_le : η ≤ typesEta0 d V_B η') :
    open Classical in
    (∫ σ', w' σ' *
        (if ¬(p' σ').full R η' (B ∩ E) ∧ ¬(p' σ').eEmpty η' E B then
          1 + (p' σ').localTrace (B ∩ E) else 0) ∂μ') ≤
      typesConst d V_B η *
        (∫ σ, w σ * (if (p σ).bad R η B then 1 + (p σ).localTrace B else 0) ∂μ) ∧
    (∫ σ', w' σ' * (if (p' σ').eEmpty η' E B then 1 else 0) ∂μ') ≤
      2 * (∫ σ, w σ * (if (p σ).empty R η B then 1 else 0) ∂μ) +
      typesConst d V_B η *
        (∫ σ, w σ * (if (p σ).bad R η B then 1 + (p σ).localTrace B else 0) ∂μ) := by
  classical
  have hmain := lemma_12_1_conditional C hR hB hvol hVB hη'0 hη'1 hη0 hη_le
  have hlhs_eq :
      (fun σ' : α' => w' σ' *
        (if ¬(p' σ').full R η' (B ∩ E) ∧ ¬(p' σ').eEmpty η' E B then
          1 + (p' σ').localTrace (B ∩ E) else 0)) =
      fun σ' => w' σ' *
        (if (p' σ').eBad R η' E B then 1 + (p' σ').localTrace (B ∩ E) else 0) := by
    funext σ'
    have hiff : (p' σ').eBad R η' E B ↔
        (¬(p' σ').full R η' (B ∩ E) ∧ ¬(p' σ').eEmpty η' E B) := by
      unfold Pair.eBad
      rw [(p' σ').eFull_iff_full (hΩ' σ') hη'0.le]
    by_cases h : (p' σ').eBad R η' E B
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  rw [hlhs_eq]
  simpa only [Pair.badAt_self, Pair.emptyAt_self] using ⟨hmain.2.2.2.2.1, hmain.2.2.2.2.2⟩

/-! ## Section 3: Finite discrete `Law` and geometric `Cells` / `ThickBoxes` theorems -/

/-- Pushforward of a finite discrete probability law `π : Law α` along a coarse-graining map
`proj : α → α'` (Remark 12.2). -/
def Law.pushforward {α α' : Type} [Fintype α] [Fintype α'] [DecidableEq α']
    (π : Law α) (proj : α → α') : Law α' where
  weight σ' := ∑ σ : α, if proj σ = σ' then π.weight σ else 0
  nonnegative σ' := Finset.sum_nonneg fun σ _ => by
    split_ifs <;> [exact π.nonnegative σ; exact le_rfl]
  total := by
    rw [Finset.sum_comm]
    calc
      (∑ σ : α, ∑ σ' : α', if proj σ = σ' then π.weight σ else 0)
        = ∑ σ : α, π.weight σ := Finset.sum_congr rfl fun σ _ => by simp
      _ = 1 := π.total

/-- Lemma 12.1 and Remark 12.2 for any finite discrete `Law α` and coarse-graining map
`proj : α → α'`, expressed directly in terms of `(π.pushforward proj).mean` and `π.mean`. -/
theorem lemma_12_1_law
    {d : Dim} {L : ℕ} [NeZero L]
    {α α' : Type} [Fintype α] [Fintype α'] [DecidableEq α']
    (π : Law α) (proj : α → α')
    (p : α → Pair d L) (Ω : α → Region d L)
    (p' : α' → Pair d L) (Ω' : α' → Region d L)
    (E B : Region d L)
    (hbloch : ∀ σ : α, 0 < π.weight σ →
      ∀ x ∈ B ∩ E, blochVec ((p σ).χ x) = blochVec ((p' (proj σ)).χ x))
    (homega : ∀ σ : α, 0 < π.weight σ →
      Ω σ ∩ (B ∩ E) = Ω' (proj σ) ∩ (B ∩ E))
    (hblock : ∀ σ' : α',
      (∑ σ : α, (((if proj σ = σ' then π.weight σ else 0 : ℝ) : ℂ) •
        Pair.block (B ∩ E) (p σ).Γ)) =
      (((π.pushforward proj).weight σ' : ℝ) : ℂ) • Pair.block (B ∩ E) (p' σ').Γ)
    {V_B R η η' : ℝ}
    (hR : 0 < R) (hB : HasLatticeLift B)
    (hvol : 1 ≤ vol d R (B ∩ E)) (hVB : vol d R B ≤ V_B)
    (hη'0 : 0 < η') (hη'1 : 2 * η' < rhoStarConst d)
    (hη0 : 0 < η) (hη_le : η ≤ typesEta0 d V_B η') :
    open Classical in
    let π' := π.pushforward proj
    π'.mean (fun σ' =>
        if (p' σ').eBad R η' E B then 1 + (p' σ').localTrace (B ∩ E) else 0) ≤
      typesConst d V_B η *
        π.mean (fun σ =>
          if (p σ).badAt (Ω σ) R η B then 1 + (p σ).localTrace B else 0) ∧
    π'.mean (fun σ' => if (p' σ').eEmpty η' E B then 1 else 0) ≤
      2 * π.mean (fun σ => if (p σ).emptyAt (Ω σ) R η B then 1 else 0) +
      typesConst d V_B η *
        π.mean (fun σ =>
          if (p σ).badAt (Ω σ) R η B then 1 + (p σ).localTrace B else 0) := by
  classical
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace α' := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  have : MeasurableSingletonClass α' := ⟨fun _ => trivial⟩
  let μ' : Measure α' := Measure.count
  let μ'' : Measure α := Measure.count
  let w_prod : α' × α → ℝ := fun q => if proj q.2 = q.1 then π.weight q.2 else 0
  let w' : α' → ℝ := (π.pushforward proj).weight
  have hw_int : Integrable w_prod (μ'.prod μ'') :=
    Integrable.of_finite
  have hmarg_int : ∀ σ' : α', Integrable (fun σ => w_prod (σ', σ)) μ'' :=
    fun _ => Integrable.of_finite
  have hmarg_eq : ∀ σ' : α', (∫ σ, w_prod (σ', σ) ∂μ'') = w' σ' := fun σ' => by
    dsimp only [μ'']
    rw [integral_count]
    rfl
  have hC : ConditionalCellMeasurement (μ'.prod μ'') μ' μ'' Prod.mk
      w_prod w' (fun q => p q.2) (fun q => Ω q.2) p' Ω' E B :=
    ConditionalCellMeasurement.ofProd
      (hw_nn := fun q => by dsimp [w_prod]; split_ifs <;> [exact π.nonnegative q.2; exact le_rfl])
      (hw_meas := measurable_of_countable _)
      (hw_int := hw_int)
      (hmarg_int := hmarg_int)
      (hmarg_eq := hmarg_eq)
      (hw'_meas := measurable_of_countable _)
      (hfull_meas := measurablePairFamily_of_countable _ _)
      (hloc_meas := measurablePairFamily_of_countable _ _)
      (hbloch := fun σ' σ hw => by
        dsimp [w_prod] at hw
        by_cases h : proj σ = σ'
        · rw [ite_eq_left h] at hw
          subst h; exact hbloch σ hw
        · rw [ite_eq_right h] at hw; exact absurd hw (lt_irrefl 0))
      (homega := fun σ' σ hw => by
        dsimp [w_prod] at hw
        by_cases h : proj σ = σ'
        · rw [ite_eq_left h] at hw
          subst h; exact homega σ hw
        · rw [ite_eq_right h] at hw; exact absurd hw (lt_irrefl 0))
      (hblock := fun σ' => by
        rw [← hblock σ']
        ext i j
        simp only [matrixIntegral, Matrix.of_apply, Matrix.sum_apply, μ'']
        rw [integral_count])
  have hres := lemma_12_1_conditional hC hR hB hvol hVB hη'0 hη'1 hη0 hη_le
  have hmean_loc : ∀ g : α' → ℝ,
      (∫ σ', w' σ' * g σ' ∂μ') = (π.pushforward proj).mean g := fun g => by
    dsimp only [μ']
    rw [integral_count]
    rfl
  have hmean_full : ∀ g : α → ℝ,
      (∫ q : α' × α, w_prod q * g q.2 ∂(μ'.prod μ'')) = π.mean g := fun g => by
    rw [integral_prod _ Integrable.of_finite]
    dsimp only [μ', μ'']
    rw [integral_count]
    calc
      (∑ σ' : α', ∫ σ : α, w_prod (σ', σ) * g σ ∂Measure.count)
        = ∑ σ' : α', ∑ σ : α, (if proj σ = σ' then π.weight σ else 0) * g σ :=
          Finset.sum_congr rfl fun σ' _ => by rw [integral_count]
      _ = ∑ σ : α, ∑ σ' : α', (if proj σ = σ' then π.weight σ else 0) * g σ := Finset.sum_comm
      _ = ∑ σ : α, π.weight σ * g σ := Finset.sum_congr rfl fun σ _ => by
          simp [ite_mul]
      _ = π.mean g := rfl
  obtain ⟨_, _, _, _, hb1, hb2⟩ := hres
  have hbad_eq := hmean_full fun a =>
    if (p a).badAt (Ω a) R η B then 1 + (p a).localTrace B else 0
  have hemp_eq := hmean_full fun a =>
    if (p a).emptyAt (Ω a) R η B then 1 else 0
  dsimp only at hb1 hb2 hbad_eq hemp_eq
  rw [hmean_loc, hbad_eq] at hb1
  rw [hmean_loc, hemp_eq, hbad_eq] at hb2
  exact ⟨hb1, hb2⟩

/-- Geometric `Cells` + `ThickBoxes` version of Lemma 12.1 for any conditional measurement:
for every cell `z` meeting `E` (`(K.box z ∩ E).Nonempty`), the thresholds `cellsEta0 d w η'` and
`cellsTypesConst d w η` depend **only on `(d, w, η', η)`** (uniformly in `L`, `R`, `q`, `E`, `z`). -/
theorem lemma_12_1_cells
    {d : Dim} {L : ℕ} [NeZero L] {R w_cell : ℝ} (K : Cells d L R w_cell)
    {q : ℕ} {E : Region d L}
    (hw : 1 ≤ w_cell) (hR : 1 ≤ R) (hL : 80 * w_cell * R ≤ (L : ℝ))
    (hq : 40 * w_cell * R ≤ (q : ℝ)) (hE : ThickBoxes d q E)
    {z : Sites d L} (hmeet : (K.box z ∩ E).Nonempty)
    {α α' α'' : Type*} [MeasurableSpace α] [MeasurableSpace α'] [MeasurableSpace α'']
    {μ : Measure α} {μ' : Measure α'} {μ'' : Measure α''}
    {join : α' → α'' → α}
    {wt : α → ℝ} {wt' : α' → ℝ}
    {p : α → Pair d L} {Ω : α → Region d L}
    {p' : α' → Pair d L} {Ω' : α' → Region d L}
    (C : ConditionalCellMeasurement μ μ' μ'' join wt wt' p Ω p' Ω' E (K.large z))
    {η η' : ℝ}
    (hη'0 : 0 < η') (hη'1 : 2 * η' < rhoStarConst d)
    (hη0 : 0 < η) (hη_le : η ≤ cellsEta0 d w_cell η') :
    open Classical in
    (∫ σ', wt' σ' *
        (if (p' σ').eBad R η' E (K.large z) then
          1 + (p' σ').localTrace (K.large z ∩ E) else 0) ∂μ') ≤
      cellsTypesConst d w_cell η *
        (∫ σ, wt σ *
          (if (p σ).badAt (Ω σ) R η (K.large z) then
            1 + (p σ).localTrace (K.large z) else 0) ∂μ) ∧
    (∫ σ', wt' σ' * (if (p' σ').eEmpty η' E (K.large z) then 1 else 0) ∂μ') ≤
      2 * (∫ σ, wt σ * (if (p σ).emptyAt (Ω σ) R η (K.large z) then 1 else 0) ∂μ) +
      cellsTypesConst d w_cell η *
        (∫ σ, wt σ *
          (if (p σ).badAt (Ω σ) R η (K.large z) then
            1 + (p σ).localTrace (K.large z) else 0) ∂μ) := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hlift : HasLatticeLift (K.large z) := K.large_hasLatticeLift z hL
  have hvol_in : 1 ≤ vol d R (K.large z ∩ E) :=
    K.one_le_vol_large_inter_of_thickBoxes hw hR hq hE hmeet
  have hvol_B : vol d R (K.large z) ≤ (41 * w_cell) ^ d.toNat :=
    K.vol_large_le hw hR z
  have hres := lemma_12_1_conditional C hR_pos hlift hvol_in hvol_B hη'0 hη'1 hη0 hη_le
  exact ⟨hres.2.2.2.2.1, hres.2.2.2.2.2⟩

/-- Section 12.2 separation of `E`-full and `E`-empty cells: two cells meeting `E` at distance at
most `5 w` cannot have one `E`-full and the other `E`-empty when `2 η' < ρ_*`. -/
theorem Cells.not_eFull_and_eEmpty_of_near
    {d : Dim} {L : ℕ} [NeZero L] {R w : ℝ} (K : Cells d L R w)
    {q : ℕ} {E : Region d L} (p' : Pair d L) {η' : ℝ}
    (hw : 1 ≤ w) (hR : 1 ≤ R) (hq : 40 * w * R ≤ (q : ℝ)) (hE : ThickBoxes d q E)
    {z₁ z₂ : Sites d L} (hmeet : (K.box z₁ ∩ E).Nonempty)
    (hdist : ∃ x₁ ∈ K.box z₁, ∃ x₂ ∈ K.box z₂, (torusMaxDist x₁ x₂ : ℝ) ≤ 5 * w * R)
    (hη' : 2 * η' < rhoStarConst d) :
    ¬(p'.eFull R η' E (K.large z₁) ∧ p'.eEmpty η' E (K.large z₂)) := by
  have h1 : (1 : ℝ) ≤ w ^ d.toNat := one_le_pow₀ hw
  have hvol : 1 ≤ vol d R (K.large z₁ ∩ K.large z₂ ∩ E) :=
    h1.trans (K.w_pow_le_vol_large_inter_large_of_thickBoxes hw hR hq hE hmeet hdist)
  exact p'.not_eFull_and_eEmpty_of_inter hvol hη'

/-! ## Section 4: End-to-end quantum `t-J` spin and exchange measurement theorems -/

section SpinMeasurability

private lemma measurable_zmod_prod {N : ℕ} [NeZero N] {I : Type*} [Fintype I] [DecidableEq I]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {β : Type*} [MeasurableSpace β]
    {g : (I → ZMod N) × Ω₀ → β}
    (hg : ∀ s : I → ZMod N, Measurable fun ω => g (s, ω)) :
    Measurable g := by
  have : Countable I := Finite.to_countable
  have : Countable (I → ZMod N) := Finite.to_countable
  have hsingle : ∀ a : I → ZMod N, MeasurableSet ({a} : Set (I → ZMod N)) := fun a => by
    have heq : ({a} : Set (I → ZMod N)) =
        ⋂ i : I, (fun s : I → ZMod N => s i) ⁻¹' {a i} := by
      ext s; simp [funext_iff]
    rw [heq]
    exact MeasurableSet.iInter fun i =>
      (measurable_pi_apply i) (show MeasurableSet ({a i} : Set (ZMod N)) from trivial)
  intro U hU
  have heq : g ⁻¹' U =
      ⋃ a : I → ZMod N, ({a} : Set (I → ZMod N)) ×ˢ ((fun ω => g (a, ω)) ⁻¹' U) := by
    ext ⟨s, ω⟩; simp
  rw [heq]
  exact MeasurableSet.iUnion fun a => (hsingle a).prod (hg a hU)

lemma measurable_dirVec_apply (i : Fin 2) :
    Measurable (fun z : Spin.Dir => Spin.dirVec z i) := by
  have heq : (fun z : Spin.Dir => Spin.dirVec z i) =
      fun z => if z = 0 then (![1, 0] : Fin 2 → ℂ) i else ((‖z‖⁻¹ : ℝ) : ℂ) * z i := by
    funext z; unfold Spin.dirVec; split_ifs <;> rfl
  rw [heq]
  exact Measurable.ite isClosed_singleton.measurableSet measurable_const
    ((Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable.inv)).mul
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) i).measurable)

lemma measurable_conjDirVec_apply (i : Fin 2) :
    Measurable (fun z : Spin.Dir => conjDirVec z i) :=
  Complex.continuous_conj.measurable.comp (measurable_dirVec_apply i)

lemma measurable_flipVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (B : Finset V) (y : V) (b : Fin 2) :
    Measurable (fun z : Spin.Dir => Spin.flipVec (Spin.dirVec z) B y b) := by
  unfold Spin.flipVec
  by_cases hy : y ∈ B
  · simp only [hy, ↓reduceIte, Spin.perp]
    fin_cases b
    · change Measurable fun z : Spin.Dir => -conj (Spin.dirVec z 1)
      exact (Complex.continuous_conj.measurable.comp (measurable_dirVec_apply 1)).neg
    · change Measurable fun z : Spin.Dir => conj (Spin.dirVec z 0)
      exact Complex.continuous_conj.measurable.comp (measurable_dirVec_apply 0)
  · simp only [hy, ↓reduceIte]
    exact measurable_dirVec_apply b

lemma measurable_cellVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) (τ : Spin.Cfg V) :
    Measurable (fun p : Spin.Label V => Spin.cellVec A p τ) := by
  have : Countable (Finset V) := Finite.to_countable
  have hslice : ∀ B : Finset V,
      Measurable (fun z : Spin.Dir => Spin.cellVec A (z, B) τ) := fun B => by
    unfold Spin.cellVec
    by_cases hB : B ⊆ A ∧ 2 * B.card ≤ A.card
    · simp only [hB, and_self, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct, Spin.prodVec]
      refine measurable_const.mul <|
        Finset.measurable_sum Finset.univ fun σ _ =>
          measurable_const.mul <|
            Finset.measurable_prod A fun y _ => measurable_flipVec_apply B y (σ y)
    · simp only [hB, ↓reduceIte, Pi.zero_apply]
      exact measurable_const
  intro U hU
  have heq : (fun p : Spin.Label V => Spin.cellVec A p τ) ⁻¹' U =
      ⋃ B : Finset V, ((fun z : Spin.Dir => Spin.cellVec A (z, B) τ) ⁻¹' U) ×ˢ ({B} : Set (Finset V)) := by
    ext ⟨z, B⟩; simp
  rw [heq]
  exact MeasurableSet.iUnion fun B =>
    (hslice B hU).prod (show MeasurableSet ({B} : Set (Finset V)) from trivial)

lemma measurable_fullHoleAmp {V ι : Type} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (cell : V → ι) (φ : Amp V) (X : Finset V) :
    Measurable (fun ω : ι → Spin.Label V => fullHoleAmp cell ω φ X) := by
  unfold fullHoleAmp Body.ampl
  refine Finset.measurable_sum Finset.univ fun σ _ =>
    (Complex.continuous_conj.measurable.comp <|
      Finset.measurable_prod Finset.univ fun i _ =>
        (measurable_cellVec_apply (Body.cellSites cell X i) σ).comp
          (measurable_pi_apply i)).mul measurable_const

private lemma measurable_eval_label {J V : Type*} [Fintype V] (c : J) :
    Measurable (fun ω : J → Spin.Label V => ω c) :=
  measurable_pi_apply c

lemma measurable_locHoleAmp {V ι : Type} [Fintype V] [DecidableEq V]
    [DecidableEq ι] (cell : V → ι) (E : Finset V) (cellsE : Finset ι)
    (φ : Amp V) (τ_I : Spin.Cfg V) (X : Finset V) :
    Measurable (fun ω_E : {c : ι // c ∈ cellsE} → Spin.Label V =>
      locHoleAmp cell E cellsE ω_E φ τ_I X) := by
  by_cases h0 : ∀ z ∈ E, τ_I z = 0
  · have heq : (fun ω_E : {c : ι // c ∈ cellsE} → Spin.Label V =>
        locHoleAmp cell E cellsE ω_E φ τ_I X) =
        fun ω_E => ∑ σ : Spin.Cfg V,
          if ∀ z, z ∉ E → σ z = τ_I z then
            conj (vecE cell cellsE X ω_E σ) * toHoleCfg X φ σ
          else 0 := by
      funext ω_E; unfold locHoleAmp; exact ite_eq_left h0
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun σ _ => ?_
    by_cases hσ : ∀ z, z ∉ E → σ z = τ_I z
    · have heq2 : (fun ω_E : {c : ι // c ∈ cellsE} → Spin.Label V =>
          if ∀ z, z ∉ E → σ z = τ_I z then
            conj (vecE cell cellsE X ω_E σ) * toHoleCfg X φ σ
          else 0) =
          fun ω_E => conj (vecE cell cellsE X ω_E σ) * toHoleCfg X φ σ := by
        funext ω_E; exact ite_eq_left hσ
      rw [heq2]
      unfold vecE
      exact (Complex.continuous_conj.measurable.comp <|
        Finset.measurable_prod Finset.univ fun c _ =>
          (measurable_cellVec_apply (Body.cellSites cell X c.1) σ).comp
            (measurable_eval_label c)).mul measurable_const
    · have heq2 : (fun ω_E : {c : ι // c ∈ cellsE} → Spin.Label V =>
          if ∀ z, z ∉ E → σ z = τ_I z then
            conj (vecE cell cellsE X ω_E σ) * toHoleCfg X φ σ
          else 0) = fun _ => 0 := by
        funext ω_E; exact ite_eq_right hσ
      rw [heq2]; exact measurable_const
  · have heq : (fun ω_E : {c : ι // c ∈ cellsE} → Spin.Label V =>
        locHoleAmp cell E cellsE ω_E φ τ_I X) = fun _ => 0 := by
      funext ω_E; unfold locHoleAmp; exact ite_eq_right h0
    rw [heq]; exact measurable_const

lemma measurable_pauliPair_Γ {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {d : Dim} {L : ℕ} [NeZero L]
    (s : SignRule (Sites d L)) (E : Region d L)
    {χ : Ω₀ → Sites d L → Spinor}
    (hχ_unit : ∀ ω x, ∑ i, ‖χ ω x i‖ ^ 2 = 1)
    (hχ_meas : ∀ (x : Sites d L) (i : Fin 2), Measurable fun ω => χ ω x i)
    {α : Type*} [Fintype α] {F : Ω₀ → α → Finset (Sites d L) → ℂ}
    (hF_meas : ∀ (r : α) (X : Finset (Sites d L)), Measurable fun ω => F ω r X)
    (i j : Orb d L) :
    Measurable (fun ω => (pauliPair s E (χ ω) (hχ_unit ω) (F ω)).Γ i j) := by
  have hw_meas : Measurable (fun ω => holeWeight (F ω)) :=
    Finset.measurable_sum Finset.univ fun r _ =>
      Finset.measurable_sum Finset.univ fun X _ =>
        ((continuous_norm.pow 2).measurable.comp (hF_meas r X))
  have hamp_meas : ∀ (r : α) (Xhat : Finset (Sites d L)) (x : Sites d L),
      Measurable (fun ω => Body.amp s.sgn (F ω r) Xhat x) := fun r Xhat x => by
    unfold Body.amp
    by_cases hx : x ∈ Xhat
    · simp only [hx, ↓reduceIte]; exact measurable_const
    · simp only [hx, ↓reduceIte, smul_eq_mul]
      exact measurable_const.mul (hF_meas r (insert x Xhat))
  have hunnorm_meas : Measurable (fun ω => unnormHoleGamma s E (χ ω) (F ω) i j) := by
    simp only [unnormHoleGamma, Matrix.of_apply]
    by_cases hij : i.1 ∈ E ∧ j.1 ∈ E
    · simp only [hij, and_self, ↓reduceIte]
      refine (Finset.measurable_sum Finset.univ fun r _ =>
        Finset.measurable_sum Finset.univ fun Xhat _ =>
          (hamp_meas r Xhat i.1).mul
            (Complex.continuous_conj.measurable.comp (hamp_meas r Xhat j.1))).mul ?_
      exact (hχ_meas i.1 i.2).mul (Complex.continuous_conj.measurable.comp (hχ_meas j.1 j.2))
    · simp only [hij, ↓reduceIte]; exact measurable_const
  have heq : (fun ω => (pauliPair s E (χ ω) (hχ_unit ω) (F ω)).Γ i j) =
      fun ω => if holeWeight (F ω) = 0 then 0
        else (((holeWeight (F ω))⁻¹ : ℝ) : ℂ) * unnormHoleGamma s E (χ ω) (F ω) i j := by
    funext ω
    rw [pauliPair_Γ]
    unfold normHoleGamma
    by_cases h0 : holeWeight (F ω) = 0 <;> simp [h0]
  rw [heq]
  exact Measurable.ite (hw_meas isClosed_singleton.measurableSet) measurable_const
    ((Complex.continuous_ofReal.measurable.comp hw_meas.inv).mul hunnorm_meas)

end SpinMeasurability

namespace SpinMeasurementSetup

variable {d : Dim} {L : ℕ} [NeZero L] (M : SpinMeasurementSetup d L)

lemma fullWeight_nonneg (σ : M.FullLabel) : 0 ≤ M.fullWeight σ :=
  holeWeight_nonneg _

lemma locWeight_nonneg (σ' : M.LocLabel) : 0 ≤ M.locWeight σ' :=
  holeWeight_nonneg _

lemma measurable_fullWeight : Measurable M.fullWeight := by
  refine measurable_zmod_prod fun s => ?_
  unfold fullWeight holeWeight fullAmp
  exact Finset.measurable_sum Finset.univ fun r _ =>
    Finset.measurable_sum Finset.univ fun X _ =>
      (continuous_norm.pow 2).measurable.comp
        (measurable_fullHoleAmp M.cell (M.postRead s r) X)

lemma measurable_locWeight : Measurable M.locWeight := by
  refine measurable_zmod_prod fun s_E => ?_
  unfold locWeight holeWeight locAmp
  exact Finset.measurable_sum Finset.univ fun p _ =>
    Finset.measurable_sum Finset.univ fun X _ =>
      (continuous_norm.pow 2).measurable.comp
        (measurable_locHoleAmp M.cell M.E M.cellsE (M.postReadE s_E p.1) p.2 X)

lemma measurable_join_right (σ' : M.LocLabel) :
    Measurable (M.join σ') := by
  refine measurable_zmod_prod fun s_I => ?_
  unfold join
  dsimp only
  exact measurable_const.prodMk
    (((MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : M.ι => Spin.Label (Sites d L)) (· ∈ M.cellsE)).symm.measurable).comp
      (measurable_const.prodMk measurable_id))

/-- The complete Section 12.1 spin-exchange measurement pair family `(M.fullPair, M.fullOmega)`
is Borel measurable on `M.FullLabel`. -/
theorem measurablePairFamily_full :
    MeasurablePairFamily M.fullPair (fun σ => M.fullOmega σ.1) := by
  have hχ_full : ∀ (x : Sites d L) (a : Fin 2),
      Measurable (fun ω : M.ι → Spin.Label (Sites d L) => M.fullSpinor ω x a) := fun x a =>
    (measurable_conjDirVec_apply a).comp
      (measurable_fst.comp (measurable_eval_label (M.cell x)))
  refine ⟨fun x i => measurable_zmod_prod fun _s => hχ_full x i, fun i j => ?_, fun x => ?_⟩
  · exact measurable_zmod_prod fun s =>
      measurable_pauliPair_Γ M.sign Finset.univ
        (fun ω => M.fullSpinor_unit ω) hχ_full
        (fun r X => measurable_fullHoleAmp M.cell (M.postRead s r) X) i j
  · have hm : Measurable (fun σ : M.FullLabel => decide (x ∈ M.fullOmega σ.1)) :=
      measurable_zmod_prod fun s =>
        (measurable_const : Measurable fun _ : M.ι → Spin.Label (Sites d L) =>
          decide (x ∈ M.fullOmega s))
    have heq : {σ : M.FullLabel | x ∈ M.fullOmega σ.1} =
        (fun σ : M.FullLabel => decide (x ∈ M.fullOmega σ.1)) ⁻¹' {true} := by
      ext σ; simp
    rw [heq]
    exact hm (show MeasurableSet ({true} : Set Bool) from trivial)

/-- The `E`-localized Section 12.2 spin-exchange measurement pair family `(M.locPair, M.locOmega)`
is Borel measurable on `M.LocLabel`. -/
theorem measurablePairFamily_loc :
    MeasurablePairFamily M.locPair (fun σ' => M.locOmega σ'.1) := by
  have hχ_loc : ∀ (x : Sites d L) (a : Fin 2),
      Measurable (fun ω_E : M.CellsE → Spin.Label (Sites d L) => M.locSpinor ω_E x a) := by
    intro x a
    unfold locSpinor
    by_cases hx : M.cell x ∈ M.cellsE
    · simp only [hx, ↓reduceDIte]
      exact (measurable_conjDirVec_apply a).comp
        (measurable_fst.comp (measurable_eval_label (⟨M.cell x, hx⟩ : M.CellsE)))
    · simp only [hx, ↓reduceDIte]
      exact measurable_const
  refine ⟨fun x i => measurable_zmod_prod fun _s_E => hχ_loc x i, fun i j => ?_, fun x => ?_⟩
  · refine measurable_zmod_prod fun s_E => ?_
    unfold locPair
    exact measurable_pauliPair_Γ M.sign M.E
      (χ := fun ω_E => M.locSpinor ω_E)
      (fun ω_E => M.locSpinor_unit ω_E) hχ_loc
      (F := fun ω_E => M.locAmp (s_E, ω_E))
      (fun p X => measurable_locHoleAmp M.cell M.E M.cellsE (M.postReadE s_E p.1) p.2 X) i j
  · have hm : Measurable (fun σ' : M.LocLabel => decide (x ∈ M.locOmega σ'.1)) :=
      measurable_zmod_prod fun s_E =>
        (measurable_const : Measurable fun _ : M.CellsE → Spin.Label (Sites d L) =>
          decide (x ∈ M.locOmega s_E))
    have heq : {σ' : M.LocLabel | x ∈ M.locOmega σ'.1} =
        (fun σ' : M.LocLabel => decide (x ∈ M.locOmega σ'.1)) ⁻¹' {true} := by
      ext σ'; simp
    rw [heq]
    exact hm (show MeasurableSet ({true} : Set Bool) from trivial)

/-- Total probability mass of `fullWeight` over `fullMeasure` equals `∑ r, ‖ψ r‖²`. -/
theorem integral_fullWeight :
    Integrable M.fullWeight M.fullMeasure ∧
      (∫ σ : M.FullLabel, M.fullWeight σ ∂M.fullMeasure) = ∑ r : M.κ, ‖M.ψ r‖ ^ 2 := by
  have hslice : ∀ s : M.P₀ → ZMod M.N,
      Integrable (fun ω => M.fullWeight (s, ω)) (Body.allMeasure (Sites d L) M.ι) := by
    intro s
    unfold fullWeight holeWeight fullAmp
    refine integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun X _ => ?_
    exact (Body.integral_ampl M.cell X (toHoleCfg X (M.postRead s r))
      (dummy_toHoleCfg X (M.postRead s r))).1
  have htow := M.integral_fullMeasure_eq_iterated hslice
  refine ⟨htow.1, ?_⟩
  rw [← htow.2.2]
  have heq : (fun σ' : M.LocLabel => ∫ σ'', M.fullWeight (M.join σ' σ'') ∂M.compMeasure) =
      M.locWeight := funext fun σ' => (M.marginal_weight σ').2
  rw [heq]
  exact M.integral_locWeight.2

/-- Particle-count identity for `1 + (M.locPair σ').localTrace (B ∩ M.E)`:
multiplying by `M.locWeight σ'` recovers the exact sum of `1 + |X ∩ (B ∩ E)|` over all
hole configurations `X`. -/
theorem locWeight_mul_one_add_localTrace (σ' : M.LocLabel) (B : Region d L) :
    M.locWeight σ' * (1 + (M.locPair σ').localTrace (B ∩ M.E)) =
      ∑ p : M.κ × Spin.Cfg (Sites d L), ∑ X : Finset (Sites d L),
        (1 + ((X ∩ (B ∩ M.E)).card : ℝ)) * ‖M.locAmp σ' p X‖ ^ 2 := by
  rw [mul_add, mul_one]
  have htr := holeWeight_mul_pauliPair_localTrace M.sign M.E
    (M.locSpinor σ'.2) (M.locSpinor_unit σ'.2) (M.locAmp σ') (B ∩ M.E)
  have hinter : (B ∩ M.E) ∩ M.E = B ∩ M.E := by
    ext x; simp only [Finset.mem_inter]; tauto
  rw [hinter] at htr
  change holeWeight (M.locAmp σ') +
      holeWeight (M.locAmp σ') *
        (pauliPair M.sign M.E (M.locSpinor σ'.2) (M.locSpinor_unit σ'.2) (M.locAmp σ')).localTrace
          (B ∩ M.E) = _
  rw [htr]
  unfold holeWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun X _ => by ring

/-- Particle-count identity for `1 + (M.fullPair σ).localTrace B`:
multiplying by `M.fullWeight σ` recovers the exact sum of `1 + |X ∩ B|` over all
hole configurations `X`. -/
theorem fullWeight_mul_one_add_localTrace (σ : M.FullLabel) (B : Region d L) :
    M.fullWeight σ * (1 + (M.fullPair σ).localTrace B) =
      ∑ r : M.κ, ∑ X : Finset (Sites d L),
        (1 + ((X ∩ B).card : ℝ)) * ‖M.fullAmp σ r X‖ ^ 2 := by
  rw [mul_add, mul_one]
  have htr := holeWeight_mul_pauliPair_localTrace M.sign Finset.univ
    (M.fullSpinor σ.2) (M.fullSpinor_unit σ.2) (M.fullAmp σ) B
  rw [Finset.inter_univ] at htr
  change holeWeight (M.fullAmp σ) +
      holeWeight (M.fullAmp σ) *
        (pauliPair M.sign Finset.univ (M.fullSpinor σ.2) (M.fullSpinor_unit σ.2)
          (M.fullAmp σ)).localTrace B = _
  rw [htr]
  unfold holeWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun X _ => by ring

/-- Every `SpinMeasurementSetup` canonically satisfies `ConditionalCellMeasurement` on `B' = B ∩ E`
via the Pauli density-matrix cap, coherent-spin resolution `Spin.cellVec`, and commuting cell
exchange measurements on complementary regions. -/
theorem conditionalCellMeasurement (B : Region d L) :
    ConditionalCellMeasurement M.fullMeasure M.locMeasure M.compMeasure M.join
      M.fullWeight M.locWeight M.fullPair (fun σ => M.fullOmega σ.1)
      M.locPair (fun σ' => M.locOmega σ'.1) M.E B where
  weight_nonneg := M.fullWeight_nonneg
  measurable_weight := M.measurable_fullWeight
  marginal_integrable σ' := (M.marginal_weight σ').1
  marginal_eq σ' := (M.marginal_weight σ').2
  locWeight_integrable := M.integral_locWeight.1
  measurable_locWeight := M.measurable_locWeight
  measurable_join_right := M.measurable_join_right
  measurable_full := M.measurablePairFamily_full
  measurable_loc := M.measurablePairFamily_loc
  tower_of_bound G K hG_meas hG_bnd := by
    have hslice : ∀ s : M.P₀ → ZMod M.N,
        Integrable (fun ω => M.fullWeight (s, ω)) (Body.allMeasure (Sites d L) M.ι) := by
      intro s
      unfold fullWeight holeWeight fullAmp
      refine integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun X _ => ?_
      exact (Body.integral_ampl M.cell X (toHoleCfg X (M.postRead s r))
        (dummy_toHoleCfg X (M.postRead s r))).1
    refine M.integral_fullMeasure_eq_iterated fun s => ?_
    have hm : Measurable (fun ω => G (s, ω)) :=
      hG_meas.comp (measurable_const.prodMk measurable_id)
    exact ((hslice s).const_mul K).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => hG_bnd (s, ω))
  bloch_determined σ' σ'' _ x hx := by
    rw [M.spinor_agree_on_E σ' σ'' (Finset.mem_inter.mp hx).2]
  omega_determined σ' σ'' _ := by
    have h1 := M.fullOmega_inter_E σ' σ''
    have hsub : M.locOmega σ'.1 ⊆ M.E := Finset.filter_subset _ _
    ext x
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hxΩ, hxB, hxE⟩
      have hxloc : x ∈ M.locOmega σ'.1 := by
        rw [← h1]; exact Finset.mem_inter.mpr ⟨hxΩ, hxE⟩
      exact ⟨hxloc, hxB, hxE⟩
    · rintro ⟨hxloc, hxB, hxE⟩
      have hxfull : x ∈ M.fullOmega (M.join σ' σ'').1 := by
        have hm : x ∈ M.fullOmega (M.join σ' σ'').1 ∩ M.E := by rwa [h1]
        exact (Finset.mem_inter.mp hm).1
      exact ⟨hxfull, hxB, hsub hxloc⟩
  cond_block_eq σ' := (M.conditional_block_gamma σ' B).2

end SpinMeasurementSetup

/-- **End-to-end Lemma 12.1 for quantum spin and exchange measurements** (`SpinMeasurementSetup`):
compares the `E`-localized cell types `(M.locPair σ').eBad R η' M.E B` (weighted by
`1 + (M.locPair σ').localTrace (B ∩ M.E)`) and `(M.locPair σ').eEmpty η' M.E B` under
`(M.locMeasure, M.locWeight)` against `(M.fullPair σ).badAt (M.fullOmega σ.1) R η B` (weighted by
`1 + (M.fullPair σ).localTrace B`) and `(M.fullPair σ).emptyAt (M.fullOmega σ.1) R η B` under
`(M.fullMeasure, M.fullWeight)`. -/
theorem lemma_12_1_spin_measurement
    {d : Dim} {L : ℕ} [NeZero L] (M : SpinMeasurementSetup d L)
    {B : Region d L} {V_B R η η' : ℝ}
    (hR : 0 < R) (hB : HasLatticeLift B)
    (hvol : 1 ≤ vol d R (B ∩ M.E)) (hVB : vol d R B ≤ V_B)
    (hη'0 : 0 < η') (hη'1 : 2 * η' < rhoStarConst d)
    (hη0 : 0 < η) (hη_le : η ≤ typesEta0 d V_B η') :
    open Classical in
    (∫ σ' : M.LocLabel, M.locWeight σ' *
        (if (M.locPair σ').eBad R η' M.E B then
          1 + (M.locPair σ').localTrace (B ∩ M.E) else 0) ∂M.locMeasure) ≤
      typesConst d V_B η *
        (∫ σ : M.FullLabel, M.fullWeight σ *
          (if (M.fullPair σ).badAt (M.fullOmega σ.1) R η B then
            1 + (M.fullPair σ).localTrace B else 0) ∂M.fullMeasure) ∧
    (∫ σ' : M.LocLabel, M.locWeight σ' *
        (if (M.locPair σ').eEmpty η' M.E B then 1 else 0) ∂M.locMeasure) ≤
      2 * (∫ σ : M.FullLabel, M.fullWeight σ *
        (if (M.fullPair σ).emptyAt (M.fullOmega σ.1) R η B then 1 else 0) ∂M.fullMeasure) +
      typesConst d V_B η *
        (∫ σ : M.FullLabel, M.fullWeight σ *
          (if (M.fullPair σ).badAt (M.fullOmega σ.1) R η B then
            1 + (M.fullPair σ).localTrace B else 0) ∂M.fullMeasure) := by
  have hres := lemma_12_1_conditional (M.conditionalCellMeasurement B)
    hR hB hvol hVB hη'0 hη'1 hη0 hη_le
  exact ⟨hres.2.2.2.2.1, hres.2.2.2.2.2⟩

/-- Normalized expectation and probability form of `lemma_12_1_spin_measurement` for any nonzero
quantum state / ensemble (`0 < W`, where `W = ∑ r, ‖M.ψ r‖² = ∫ M.locWeight = ∫ M.fullWeight`). -/
theorem lemma_12_1_spin_measurement_normalized
    {d : Dim} {L : ℕ} [NeZero L] (M : SpinMeasurementSetup d L)
    (hψ : 0 < ∑ r : M.κ, ‖M.ψ r‖ ^ 2)
    {B : Region d L} {V_B R η η' : ℝ}
    (hR : 0 < R) (hB : HasLatticeLift B)
    (hvol : 1 ≤ vol d R (B ∩ M.E)) (hVB : vol d R B ≤ V_B)
    (hη'0 : 0 < η') (hη'1 : 2 * η' < rhoStarConst d)
    (hη0 : 0 < η) (hη_le : η ≤ typesEta0 d V_B η') :
    open Classical in
    let W := ∑ r : M.κ, ‖M.ψ r‖ ^ 2
    (∫ σ' : M.LocLabel, M.locWeight σ' *
        (if (M.locPair σ').eBad R η' M.E B then
          1 + (M.locPair σ').localTrace (B ∩ M.E) else 0) ∂M.locMeasure) / W ≤
      typesConst d V_B η *
        ((∫ σ : M.FullLabel, M.fullWeight σ *
          (if (M.fullPair σ).badAt (M.fullOmega σ.1) R η B then
            1 + (M.fullPair σ).localTrace B else 0) ∂M.fullMeasure) / W) ∧
    (∫ σ' : M.LocLabel, M.locWeight σ' *
        (if (M.locPair σ').eEmpty η' M.E B then 1 else 0) ∂M.locMeasure) / W ≤
      2 * ((∫ σ : M.FullLabel, M.fullWeight σ *
        (if (M.fullPair σ).emptyAt (M.fullOmega σ.1) R η B then 1 else 0) ∂M.fullMeasure) / W) +
      typesConst d V_B η *
        ((∫ σ : M.FullLabel, M.fullWeight σ *
          (if (M.fullPair σ).badAt (M.fullOmega σ.1) R η B then
            1 + (M.fullPair σ).localTrace B else 0) ∂M.fullMeasure) / W) := by
  intro W
  obtain ⟨hb1, hb2⟩ := lemma_12_1_spin_measurement M hR hB hvol hVB hη'0 hη'1 hη0 hη_le
  refine ⟨?_, ?_⟩
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hb1 hψ.le
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right hb2 hψ.le

/-- Geometric `Cells d L R w` + `ThickBoxes d q M.E` specialization of Lemma 12.1 for
`M : SpinMeasurementSetup d L`: valid for every cell `z` meeting `M.E` with constants
`cellsEta0 d w η'` and `cellsTypesConst d w η` depending only on `(d, w, η', η)`. -/
theorem lemma_12_1_spin_measurement_cells
    {d : Dim} {L : ℕ} [NeZero L] (M : SpinMeasurementSetup d L)
    {R w : ℝ} (K : Cells d L R w) {q : ℕ}
    (hw : 1 ≤ w) (hR : 1 ≤ R) (hL : 80 * w * R ≤ (L : ℝ))
    (hq : 40 * w * R ≤ (q : ℝ)) (hE : ThickBoxes d q M.E)
    {z : Sites d L} (hmeet : (K.box z ∩ M.E).Nonempty)
    {η η' : ℝ}
    (hη'0 : 0 < η') (hη'1 : 2 * η' < rhoStarConst d)
    (hη0 : 0 < η) (hη_le : η ≤ cellsEta0 d w η') :
    open Classical in
    (∫ σ' : M.LocLabel, M.locWeight σ' *
        (if (M.locPair σ').eBad R η' M.E (K.large z) then
          1 + (M.locPair σ').localTrace (K.large z ∩ M.E) else 0) ∂M.locMeasure) ≤
      cellsTypesConst d w η *
        (∫ σ : M.FullLabel, M.fullWeight σ *
          (if (M.fullPair σ).badAt (M.fullOmega σ.1) R η (K.large z) then
            1 + (M.fullPair σ).localTrace (K.large z) else 0) ∂M.fullMeasure) ∧
    (∫ σ' : M.LocLabel, M.locWeight σ' *
        (if (M.locPair σ').eEmpty η' M.E (K.large z) then 1 else 0) ∂M.locMeasure) ≤
      2 * (∫ σ : M.FullLabel, M.fullWeight σ *
        (if (M.fullPair σ).emptyAt (M.fullOmega σ.1) R η (K.large z) then 1 else 0)
          ∂M.fullMeasure) +
      cellsTypesConst d w η *
        (∫ σ : M.FullLabel, M.fullWeight σ *
          (if (M.fullPair σ).badAt (M.fullOmega σ.1) R η (K.large z) then
            1 + (M.fullPair σ).localTrace (K.large z) else 0) ∂M.fullMeasure) :=
  lemma_12_1_cells K hw hR hL hq hE hmeet (M.conditionalCellMeasurement (K.large z))
    hη'0 hη'1 hη0 hη_le

/-- Combined Section 12.2 + Section 4.3 theorem: bounds the `E`-localized cell types
(with `(M.locPair σ').eFull R η' M.E B ↔ (M.locPair σ').full R η' (B ∩ M.E)` directly in
`WeakExchange.OneBody`) in terms of `WeakExchange.OneBody`'s `Pair.bad R (η / 2) B` and
`Pair.empty R η B` on the support-truncated pair `(M.fullPair σ).restrictSupport (Ω σ)`
(`1_{Ω_σ} Γ_σ 1_{Ω_σ}`) plus the high-exchange hole leakage `(M.fullPair σ).localTrace (B \ Ω_σ)`. -/
theorem lemma_12_1_truncated_of_mask
    {d : Dim} {L : ℕ} [NeZero L] (M : SpinMeasurementSetup d L)
    {B : Region d L} {V_B R η η' : ℝ}
    {Ω : M.FullLabel → Region d L} {Ω' : M.LocLabel → Region d L}
    (hC : ConditionalCellMeasurement M.fullMeasure M.locMeasure M.compMeasure M.join
      M.fullWeight M.locWeight M.fullPair Ω M.locPair Ω' M.E B)
    (hR : 0 < R) (hB : HasLatticeLift B)
    (hvol : 1 ≤ vol d R (B ∩ M.E)) (hVB : vol d R B ≤ V_B)
    (hη'0 : 0 < η') (hη'1 : 2 * η' < rhoStarConst d)
    (hη0 : 0 < η) (hη_le : η ≤ typesEta0 d V_B η') :
    open Classical in
    let pTrunc : M.FullLabel → Pair d L :=
      fun σ => (M.fullPair σ).restrictSupport (Ω σ)
    let badTruncInt : ℝ :=
      ∫ σ : M.FullLabel, M.fullWeight σ *
        (if (pTrunc σ).bad R (η / 2) B then 1 + (pTrunc σ).localTrace B else 0) ∂M.fullMeasure
    let leakInt : ℝ :=
      ∫ σ : M.FullLabel, M.fullWeight σ *
        (M.fullPair σ).localTrace (B \ Ω σ) ∂M.fullMeasure
    let empTruncInt : ℝ :=
      ∫ σ : M.FullLabel, M.fullWeight σ *
        (if (pTrunc σ).empty R η B then 1 else 0) ∂M.fullMeasure
    (∫ σ' : M.LocLabel, M.locWeight σ' *
        (if ¬(M.locPair σ').full R η' (B ∩ M.E) ∧ ¬(M.locPair σ').eEmpty η' M.E B then
          1 + (M.locPair σ').localTrace (B ∩ M.E) else 0) ∂M.locMeasure) ≤
      typesConst d V_B η *
        (badTruncInt + Pair.truncBadConst d R η B * leakInt) ∧
    (∫ σ' : M.LocLabel, M.locWeight σ' *
        (if (M.locPair σ').eEmpty η' M.E B then 1 else 0) ∂M.locMeasure) ≤
      2 * empTruncInt +
      typesConst d V_B η *
        (badTruncInt + Pair.truncBadConst d R η B * leakInt) := by
  classical
  intro pTrunc badTruncInt leakInt empTruncInt
  have hV_nn : 0 ≤ V_B := (show 0 ≤ vol d R B by unfold vol; positivity).trans hVB
  have hCw_pos : 0 < typesConst d V_B η := typesConst_pos d hV_nn hη0
  have hη_le1 : η ≤ 1 := (hη_le.trans (min_le_left _ _)).trans (by norm_num)
  have hmain := lemma_12_1_conditional hC hR hB hvol hVB hη'0 hη'1 hη0 hη_le
  -- Rewrite LHS `eBad` using `(M.locPair σ').eFull_iff_full`.
  have hlhs_eq :
      (fun σ' : M.LocLabel => M.locWeight σ' *
        (if ¬(M.locPair σ').full R η' (B ∩ M.E) ∧ ¬(M.locPair σ').eEmpty η' M.E B then
          1 + (M.locPair σ').localTrace (B ∩ M.E) else 0)) =
      fun σ' => M.locWeight σ' *
        (if (M.locPair σ').eBad R η' M.E B then
          1 + (M.locPair σ').localTrace (B ∩ M.E) else 0) := by
    funext σ'
    have hsub : B ∩ M.E ⊆ (M.locPair σ').Ω := by
      rw [M.locPair_Ω]; exact Finset.inter_subset_right
    have hiff : (M.locPair σ').eBad R η' M.E B ↔
        (¬(M.locPair σ').full R η' (B ∩ M.E) ∧ ¬(M.locPair σ').eEmpty η' M.E B) := by
      unfold Pair.eBad
      rw [(M.locPair σ').eFull_iff_full hsub hη'0.le]
    by_cases h : (M.locPair σ').eBad R η' M.E B
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  -- Integrability of the three truncated RHS observables on `M.fullMeasure`.
  have hm_trunc : MeasurablePairFamily pTrunc (fun σ => (pTrunc σ).Ω) := by
    have hm0 := hC.measurable_full.measurable_restrictSupport
    refine ⟨hm0.measurable_χ, hm0.measurable_Γ, fun x => ?_⟩
    have heq : ∀ σ : M.FullLabel, (pTrunc σ).Ω = Ω σ :=
      fun σ => (M.fullPair σ).restrictSupport_Ω (by rw [M.fullPair_Ω]; exact Finset.subset_univ _)
    simpa only [heq] using hm0.measurable_mem_Ω x
  have hint_badTrunc : Integrable (fun σ : M.FullLabel =>
      M.fullWeight σ *
        (if (pTrunc σ).bad R (η / 2) B then 1 + (pTrunc σ).localTrace B else 0))
      M.fullMeasure := by
    have hm : Measurable (fun σ : M.FullLabel =>
        M.fullWeight σ *
          (if (pTrunc σ).bad R (η / 2) B then 1 + (pTrunc σ).localTrace B else 0)) :=
      M.measurable_fullWeight.mul
        (Measurable.ite (hm_trunc.measurableSet_badAt R (η / 2) B)
          (measurable_const.add (hm_trunc.measurable_localTrace B)) measurable_const)
    exact (hC.tower_of_bound _ (1 + (B.card : ℝ)) hm fun σ => by
      rw [norm_mul, Real.norm_of_nonneg (M.fullWeight_nonneg σ), mul_comm (1 + _)]
      refine mul_le_mul_of_nonneg_left ?_ (M.fullWeight_nonneg σ)
      split_ifs
      · rw [Real.norm_of_nonneg (add_nonneg zero_le_one ((pTrunc σ).localTrace_nonneg B))]
        linarith [(pTrunc σ).localTrace_le_card B]
      · rw [norm_zero]; positivity).1
  have hint_leak : Integrable (fun σ : M.FullLabel =>
      M.fullWeight σ * (M.fullPair σ).localTrace (B \ Ω σ)) M.fullMeasure := by
    have hm : Measurable (fun σ : M.FullLabel =>
        M.fullWeight σ * (M.fullPair σ).localTrace (B \ Ω σ)) := by
      refine M.measurable_fullWeight.mul ?_
      have heq : (fun σ : M.FullLabel => (M.fullPair σ).localTrace (B \ Ω σ)) =
          fun σ => ∑ x ∈ B, if x ∈ Ω σ then 0
            else ∑ i : Fin 2, ((M.fullPair σ).Γ (x, i) (x, i)).re := by
        funext σ
        unfold Pair.localTrace
        have h1 : B \ Ω σ = B.filter (fun x => x ∉ Ω σ) := by
          ext x; simp [Finset.mem_sdiff]
        rw [h1, Finset.sum_filter]
        exact Finset.sum_congr rfl fun x _ => by
          by_cases hx : x ∈ Ω σ <;> simp [hx]
      rw [heq]
      exact Finset.measurable_sum B fun x _ =>
        Measurable.ite (hC.measurable_full.measurable_mem_Ω x) measurable_const
          (Finset.measurable_sum Finset.univ fun i _ =>
            Complex.continuous_re.measurable.comp
              (hC.measurable_full.measurable_Γ (x, i) (x, i)))
    exact (hC.tower_of_bound _ (B.card : ℝ) hm fun σ => by
      rw [norm_mul, Real.norm_of_nonneg (M.fullWeight_nonneg σ),
        Real.norm_of_nonneg ((M.fullPair σ).localTrace_nonneg _), mul_comm (B.card : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (M.fullWeight_nonneg σ)
      exact ((M.fullPair σ).localTrace_mono Finset.sdiff_subset).trans
        ((M.fullPair σ).localTrace_le_card B)).1
  have hint_empTrunc : Integrable (fun σ : M.FullLabel =>
      M.fullWeight σ * (if (pTrunc σ).empty R η B then 1 else 0)) M.fullMeasure := by
    have hm : Measurable (fun σ : M.FullLabel =>
        M.fullWeight σ * (if (pTrunc σ).empty R η B then (1 : ℝ) else 0)) :=
      M.measurable_fullWeight.mul
        (Measurable.ite (hm_trunc.measurableSet_emptyAt R η B) measurable_const measurable_const)
    exact (hC.tower_of_bound _ 1 hm fun σ => by
      rw [norm_mul, Real.norm_of_nonneg (M.fullWeight_nonneg σ), one_mul]
      split_ifs <;> simp [M.fullWeight_nonneg σ]).1
  -- Compare `badAt` integral with `badTruncInt + truncBadConst * leakInt`.
  have hbad_cmp :
      (∫ σ : M.FullLabel, M.fullWeight σ *
        (if (M.fullPair σ).badAt (Ω σ) R η B then
          1 + (M.fullPair σ).localTrace B else 0) ∂M.fullMeasure) ≤
      badTruncInt + Pair.truncBadConst d R η B * leakInt := by
    dsimp [badTruncInt, leakInt]
    rw [← integral_const_mul, ← integral_add hint_badTrunc (hint_leak.const_mul _)]
    refine integral_mono hmain.2.2.1 (hint_badTrunc.add (hint_leak.const_mul _)) fun σ => ?_
    dsimp only
    have hpt := (M.fullPair σ).badAt_compare_restrictSupport
      (Ω := Ω σ) (B := B) (R := R) (η := η)
      (by rw [M.fullPair_Ω]; exact Finset.subset_univ _) hR hη0 hη_le1
    have hm := mul_le_mul_of_nonneg_left hpt (M.fullWeight_nonneg σ)
    linarith
  -- Compare `emptyAt` integral with `empTruncInt`.
  have hemp_cmp :
      (∫ σ : M.FullLabel, M.fullWeight σ *
        (if (M.fullPair σ).emptyAt (Ω σ) R η B then 1 else 0) ∂M.fullMeasure) ≤
      empTruncInt := by
    dsimp [empTruncInt]
    refine integral_mono hmain.2.2.2.1 hint_empTrunc fun σ => ?_
    dsimp only
    by_cases he : (M.fullPair σ).emptyAt (Ω σ) R η B
    · have he' : (pTrunc σ).empty R η B :=
        (M.fullPair σ).empty_restrictSupport_of_emptyAt
          (by rw [M.fullPair_Ω]; exact Finset.subset_univ _) he
      rw [ite_eq_left he, ite_eq_left he']
    · rw [ite_eq_right he, mul_zero]
      exact mul_nonneg (M.fullWeight_nonneg σ) (by split_ifs <;> norm_num)
  rw [hlhs_eq]
  refine ⟨hmain.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left hbad_cmp hCw_pos.le), ?_⟩
  refine hmain.2.2.2.2.2.trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left hemp_cmp zero_le_two)
    (mul_le_mul_of_nonneg_left hbad_cmp hCw_pos.le)

/-- The truncation comparison specialized to the union of low-reading cells. -/
theorem lemma_12_1_spin_measurement_truncated
    {d : Dim} {L : ℕ} [NeZero L] (M : SpinMeasurementSetup d L)
    {B : Region d L} {V_B R η η' : ℝ}
    (hR : 0 < R) (hB : HasLatticeLift B)
    (hvol : 1 ≤ vol d R (B ∩ M.E)) (hVB : vol d R B ≤ V_B)
    (hη'0 : 0 < η') (hη'1 : 2 * η' < rhoStarConst d)
    (hη0 : 0 < η) (hη_le : η ≤ typesEta0 d V_B η') :
    open Classical in
    let pTrunc : M.FullLabel → Pair d L :=
      fun σ => (M.fullPair σ).restrictSupport (M.fullOmega σ.1)
    let badTruncInt : ℝ :=
      ∫ σ : M.FullLabel, M.fullWeight σ *
        (if (pTrunc σ).bad R (η / 2) B then 1 + (pTrunc σ).localTrace B else 0) ∂M.fullMeasure
    let leakInt : ℝ :=
      ∫ σ : M.FullLabel, M.fullWeight σ *
        (M.fullPair σ).localTrace (B \ M.fullOmega σ.1) ∂M.fullMeasure
    let empTruncInt : ℝ :=
      ∫ σ : M.FullLabel, M.fullWeight σ *
        (if (pTrunc σ).empty R η B then 1 else 0) ∂M.fullMeasure
    (∫ σ' : M.LocLabel, M.locWeight σ' *
        (if ¬(M.locPair σ').full R η' (B ∩ M.E) ∧ ¬(M.locPair σ').eEmpty η' M.E B then
          1 + (M.locPair σ').localTrace (B ∩ M.E) else 0) ∂M.locMeasure) ≤
      typesConst d V_B η *
        (badTruncInt + Pair.truncBadConst d R η B * leakInt) ∧
    (∫ σ' : M.LocLabel, M.locWeight σ' *
        (if (M.locPair σ').eEmpty η' M.E B then 1 else 0) ∂M.locMeasure) ≤
      2 * empTruncInt +
      typesConst d V_B η *
        (badTruncInt + Pair.truncBadConst d R η B * leakInt) := by
  exact lemma_12_1_truncated_of_mask M (M.conditionalCellMeasurement B)
    hR hB hvol hVB hη'0 hη'1 hη0 hη_le

end WeakExchange
