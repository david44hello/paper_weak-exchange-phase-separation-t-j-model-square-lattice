-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainForm
public import SquareTJ.Theorem31Coeff
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.Absorb WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbar T2 ee)
open scoped BigOperators ComplexConjugate Classical

variable {L p l : ℕ} [NeZero L] [NeZero p]
open Filter Topology

/-- Sufficient estimate in lattice units for each rectangular mesh.
The window and the amplitude family are fixed across the translations. -/
def TranslationBound (β : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (c₁ : ℝ), 0 < c₁ →
    ∀ (C_lip : ℝ), 0 < C_lip →
    ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 4 →
      ∃ b₀ : ℕ, 2 ≤ b₀ ∧
      ∀ (b_iso : ℕ), b₀ ≤ b_iso →
        ∀ᶠ R : ℝ in atTop,
          ∀ (n₀ s₀ l q : ℕ), 1 ≤ δ ^ 3 * (n₀ : ℝ) → 1 ≤ l → 1 ≤ q →
            R ^ ((1 : ℝ) / 3 + c₁) ≤ (l : ℝ) → (l : ℝ) ≤ R ^ (1 - c₁) →
            R ≤ (q : ℝ) →
          ∀ (W : Window), W.n = n₀ → W.s = s₀ → W.α = alphaMin2D → W.δ = 1 / 16 →
          ∀ (L : ℕ) [NeZero L], IsEvenTorusSize L → Eq31Pointwise c₁ R n₀ s₀ L →
          ∀ [Mesh], 2*l ≤ L →
          ∀ (χ : Sites .d2 L → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1),
            (∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ C_lip / (q : ℝ)) →
          ∀ (φ : Wave .d2 L),
            let F := CrudeGrad.cutSector χ φ
            let nχ := occupation .d2 (thicken .d2 R (Finset.univ.filter fun x => χ x ≠ 0)) φ
            ∑ v : T2 L, (meshQ W l v F + β * meshX l b_iso v F) ≤
              (L : ℝ)^2 * (kinG F + C * δ * (kinG F + holeG F / R^2 + nχ / (q:ℝ)^2))

private lemma scale_back {k Q X C δ β R q N n : ℝ} (hR : 0 < R)
    (h : Q + β * X ≤ k + C * δ * (k + N / R^2 + n / q^2)) :
    β * R^2 * X - C * δ * (R^2 * k + N + (q/R)⁻¹ ^2 * n) ≤ R^2 * (k - Q) := by
  have he : R^2 * (k + N / R^2 + n / q^2) = R^2 * k + N + (q/R)⁻¹ ^2 * n := by
    rw [mul_add, mul_add, mul_div_cancel₀ _ (pow_ne_zero 2 hR.ne'), inv_div, div_pow]
    ring
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg R)]

theorem gain_of_translations {β : ℝ} (h : TranslationBound β) :
    Theorem_3_1_Coeff alphaMin2D β := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun c₁ hc₁ A hA δ hδ hd => ?_⟩
  obtain ⟨b₀,hb,hb'⟩ := h c₁ hc₁ A hA δ hδ hd
  refine ⟨b₀,hb,fun b hble => ?_⟩
  filter_upwards [hb' b hble, eventually_ge_atTop (1 : ℝ)] with R hR hR1
  intro n s l q hn hl hq hll hlu hrq W hWn hWs hWa hWd L _ hev hs p _ hp χ hχ hLip φ
  have hls : l ≤ s := by
    have hh : (l : ℝ) ≤ s := hlu.trans ((Real.rpow_le_rpow_of_exponent_le hR1 (by linarith :
      (1:ℝ) - c₁ ≤ 1 - c₁ / 2)).trans hs.lower)
    exact_mod_cast hh
  have h4 : 4 * s ≤ L := (Nat.mul_le_mul_right s (show 4 ≤ 2^(n+3) by
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^(n+3) := Nat.pow_le_pow_right (by norm_num) (by omega))).trans hs.torus_size
  have hL : 3 ≤ L := by omega
  have h2 : 2*l ≤ L := by omega
  let F : Fam L := CrudeGrad.cutSector χ φ
  let N := occupation .d2 (thicken .d2 R (Finset.univ.filter fun x => χ x ≠ 0)) φ
  let B := kinG F + C * δ * (kinG F + holeG F / R^2 + N / (q:ℝ)^2)
  have hmean := draw_mean_le hp (fun M v =>
      @meshQ L _ M W l v F + β * @meshX L _ M l b v F) B
    (fun M => @hR n s l q hn hl hq hll hlu hrq W hWn hWs hWa hWd L _ hev hs M h2 χ hχ hLip φ)
  rw [Law.mean_add, Law.mean_scale] at hmean
  have hh := scale_back (by linarith : 0 < R) hmean
  erw [D_mesh hL hp h2 W hWa R χ hχ φ, X_mesh hL hp h2 b χ φ]
  unfold Absorb.weightedKinetic
  erw [← CrudeGrad.kinG_cut hL χ φ, ← CrudeGrad.holeG_cut χ φ]
  exact hh

end SquareTJ.Large31
