-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradLongDefs
public import SquareTJ.CrudeGradShift
import Mathlib

/-!
# One dyadic layer with the shift and the partition separated (`CrudeGradLongLayer`)

`layer_box` bounds the layer `M ≤ r(x) ≤ 2M` for one draw by differences in boxes. `cutDiff_four`
is the triangle inequality for four steps, for the amplitude with the cut-off.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Spin HubbardDoping.Body
open scoped BigOperators

variable {L : ℕ} [NeZero L] {p l : ℕ} [NeZero p]

/-- The sum over a box around `x`. -/
def boxSum (D : Sites .d2 L → Sites .d2 L → ℝ) (ρ : ℕ) (x : Sites .d2 L) : ℝ :=
  ∑ z ∈ Finset.univ.filter (fun z : Sites .d2 L => (torusMaxDist x z : ℝ) < ρ),
    ∑ z' ∈ Finset.univ.filter (fun z : Sites .d2 L => (torusMaxDist x z : ℝ) < ρ), D z z'

/-- One layer of one draw by the differences in boxes. -/
theorem layer_box {ς M : ℝ} {kc : ℕ} (hς : 0 < ς) (hς1 : 1280 * ς ≤ 1) (hu1 : 1 ≤ ς * M)
    (hMkc : ς * M ≤ 8 * ((2 ^ kc : ℕ) : ℝ)) (hkc : 2 ^ kc ∣ L) (hp : CellParams L p l)
    (h2l : 2 * l ≤ L) (P : PartDraw .d2 L p l) (I : Region .d2 L) (hIa : CellAdapted P I)
    (Y : Region .d2 L) (f : Wave .d2 L) :
    ∑ e ∈ layerBonds I Y M, gradAt P I ς kc f e.1 e.2 ≤
      4 * (16384 / (ς * M / 8) ^ 6) *
        ∑ x ∈ layerSites I Y M, boxSum (diffAt P I f) (layerStep ς M) x := by
  have hE := mem_ext_iff hp h2l hIa
  have hM0 : 0 < M := by
    by_contra h
    push Not at h
    nlinarith
  have hM : 1280 ≤ M := by nlinarith
  set u : ℝ := ς * M with hu
  set ρ : ℕ := layerStep ς M with hρ
  have hρ1 : 16 * u ≤ ρ := Nat.le_ceil _
  set X := layerSites I Y M with hX
  have hnn (x : Sites .d2 L) : 0 ≤ boxSum (diffAt P I f) ρ x :=
    Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun z' _ => diffAt_nonneg P I f z z'
  have hdir (a : Fin Dim.d2.toNat) :
      ∑ x ∈ X.filter (fun x => x + axis a 1 ∈ Iᶜ), gradAt P I ς kc f x (x + axis a 1) ≤
        16384 / (u / 8) ^ 6 * ∑ x ∈ X, boxSum (diffAt P I f) ρ x := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun x hx => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun x _ _ => mul_nonneg (by positivity) (hnn x))
    obtain ⟨hxX, hx'⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxI, -, h1, h2⟩ := Finset.mem_filter.mp hxX
    have hIne : I.Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      have : Whitney.torusDist I x = 0 := by simp [h0, Whitney.torusDist]
      rw [this] at h1
      norm_num at h1
      linarith
    have hmain := gradAt_le_box P I f hE hς (by linarith) hkc hIne hxI a hx'
    set b := Whitney.whitneyScale ς kc I x with hb
    have hb1 : u / 8 ≤ b := by
      refine le_trans (le_min ?_ ?_) (le_max_right _ _)
      · have := mul_le_mul_of_nonneg_left h1 hς.le
        have h' : ς * (M / 2) = u / 2 := by rw [hu]; ring
        linarith
      · linarith
    have hb2 : 4 * b ≤ ρ := by
      have h3 : b ≤ 3 * u := by
        refine max_le (by linarith) ((min_le_left _ _).trans ?_)
        have := mul_le_mul_of_nonneg_left h2 hς.le
        have h' : ς * (3 * M) = 3 * u := by rw [hu]; ring
        linarith
      linarith
    have hb0 : 0 < b := by linarith [Whitney.whitneyScale_pos ς kc I x]
    refine hmain.trans ?_
    refine mul_le_mul ?_ ?_ (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun z' _ =>
      diffAt_nonneg P I f z z') (by positivity)
    · exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by positivity) hb1 6)
    · have s1 : Finset.univ.filter (fun z : Sites .d2 L => (torusMaxDist x z : ℝ) < b) ⊆
          Finset.univ.filter (fun z : Sites .d2 L => (torusMaxDist x z : ℝ) < ρ) :=
        Finset.monotone_filter_right _ fun z _ hz => lt_of_lt_of_le hz (by linarith)
      have s2 : Finset.univ.filter (fun z : Sites .d2 L => (torusMaxDist x z : ℝ) < 4 * b) ⊆
          Finset.univ.filter (fun z : Sites .d2 L => (torusMaxDist x z : ℝ) < ρ) :=
        Finset.monotone_filter_right _ fun z _ hz => lt_of_lt_of_le hz hb2
      refine (Finset.sum_le_sum fun z _ => Finset.sum_le_sum_of_subset_of_nonneg s2
        fun z' _ _ => diffAt_nonneg P I f z z').trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg s1 fun z _ _ =>
        Finset.sum_nonneg fun z' _ => diffAt_nonneg P I f z z'
  have hgs (x y : Sites .d2 L) : gradAt P I ς kc f x y = gradAt P I ς kc f y x := by
    unfold gradAt CrudeApply.whit
    simp only [norm_sub_rev]
  refine (bond_sum_le (by linarith) (gradAt_nonneg P I ς kc f) hgs).trans ?_
  have hcard (B : ℝ) : ∑ _a : Fin Dim.d2.toNat, B = 2 * B := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [Dim.toNat]
  refine (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun a _ => hdir a).trans (hcard _).le)
    (by norm_num)).trans (le_of_eq ?_)
  ring

lemma cutSector_valid (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) (Y : Region .d2 L) :
    IsHoleFamily Y (cutSector χ f Y) := by
  obtain ⟨h1, h2⟩ := CrudeApply.sector_valid (waveToComplex f) Y
  refine ⟨fun x hx => ?_, fun x σ hσ => ?_⟩
  · simp only [cutSector, h1 x hx, smul_zero]
  · simp only [cutSector, Pi.smul_apply, h2 x σ hσ, smul_zero]

lemma cutDiff_symm (P : PartDraw .d2 L p l) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L)
    (x y : Sites .d2 L) : cutDiff P χ f x y = cutDiff P χ f y x := by
  unfold cutDiff
  simp only [norm_sub_rev]

lemma norm_four (a₀ a₁ a₂ a₃ a₄ : ℂ) : ‖a₀ - a₄‖ ^ 2 ≤
    4 * (‖a₀ - a₁‖ ^ 2 + ‖a₁ - a₂‖ ^ 2 + ‖a₂ - a₃‖ ^ 2 + ‖a₃ - a₄‖ ^ 2) := by
  have ht : ‖a₀ - a₄‖ ≤ ‖a₀ - a₁‖ + ‖a₁ - a₂‖ + ‖a₂ - a₃‖ + ‖a₃ - a₄‖ := by
    have e : a₀ - a₄ = (a₀ - a₁) + (a₁ - a₂) + (a₂ - a₃) + (a₃ - a₄) := by ring
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
  nlinarith [sq_nonneg (‖a₀ - a₁‖ - ‖a₁ - a₂‖), sq_nonneg (‖a₀ - a₁‖ - ‖a₂ - a₃‖),
    sq_nonneg (‖a₀ - a₁‖ - ‖a₃ - a₄‖), sq_nonneg (‖a₁ - a₂‖ - ‖a₂ - a₃‖),
    sq_nonneg (‖a₁ - a₂‖ - ‖a₃ - a₄‖), sq_nonneg (‖a₂ - a₃‖ - ‖a₃ - a₄‖)]

lemma integral_four {α : Type*} [MeasurableSpace α] {ν : Measure α} {F A B C D : α → ℝ}
    (hF : Integrable F ν) (hA : Integrable A ν) (hB : Integrable B ν) (hC : Integrable C ν)
    (hD : Integrable D ν) (h : ∀ ω, F ω ≤ 4 * (A ω + B ω + C ω + D ω)) :
    ∫ ω, F ω ∂ν ≤ 4 * (∫ ω, A ω ∂ν + ∫ ω, B ω ∂ν + ∫ ω, C ω ∂ν + ∫ ω, D ω ∂ν) := by
  have h1 := integral_mono hF ((((hA.add hB).add hC).add hD).const_mul 4) h
  rw [integral_const_mul, integral_add' ((hA.add hB).add hC) hD, integral_add' (hA.add hB) hC,
    integral_add' hA hB] at h1
  exact h1

lemma cutDiff_four (P : PartDraw .d2 L p l) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L)
    (z₀ z₁ z₂ z₃ z₄ : Sites .d2 L) :
    cutDiff P χ f z₀ z₄ ≤ 4 * (cutDiff P χ f z₀ z₁ + cutDiff P χ f z₁ z₂ + cutDiff P χ f z₂ z₃ +
      cutDiff P χ f z₃ z₄) := by
  unfold cutDiff
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun Y _ => ?_
  have hi (x y : Sites .d2 L) := integrable_fullDiff P Y (cutSector_valid χ f Y) x y
  refine integral_four (hi z₀ z₄) (hi z₀ z₁) (hi z₁ z₂) (hi z₂ z₃) (hi z₃ z₄) fun ω => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => norm_four _ _ _ _ _

end SquareTJ.CrudeGrad
