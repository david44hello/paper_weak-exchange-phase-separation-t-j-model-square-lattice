-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainInner
public import SquareTJ.CrudeGradLongLayer
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbar T2 ee)
open scoped BigOperators ComplexConjugate Classical

variable {L p l : ℕ} [NeZero L] [NeZero p]
open Filter Topology

/-- Upper comparison of the measured quadratic form with the adjusted free
and regular terms in the energy. This estimate is still needed. -/
def InternalBound : Prop :=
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
          ∀ [Mesh], 2*l ≤ L → 8*b_iso+4 ≤ L →
          ∀ (χ : Sites .d2 L → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1),
            (∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ C_lip / (q : ℝ)) →
          ∀ (φ : Wave .d2 L),
            let F := CrudeGrad.cutSector χ φ
            let nχ := occupation .d2 (thicken .d2 R (Finset.univ.filter fun x => χ x ≠ 0)) φ
            ∑ v : T2 L, (meshQ W l v F - internal l v F b_iso δ) ≤
              (L : ℝ)^2 * (C * δ * (kinG F + holeG F / R^2 + nχ / (q:ℝ)^2))

private lemma gain_sum {V : Type} [Fintype V] (q t X : V → ℝ) (k e : ℝ)
    (ht : ∀ v, t v + 1/2000 * X v ≤ k)
    (hq : ∑ v, (q v - t v) ≤ (Fintype.card V : ℝ) * e) :
    ∑ v, (q v + 1/2000 * X v) ≤ (Fintype.card V : ℝ) * (k + e) := by
  have ha : ∑ v, (q v + 1/2000 * X v) ≤ ∑ v, (k + (q v - t v)) :=
    Finset.sum_le_sum fun v _ => by linarith only [ht v]
  conv at ha => rhs; rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_add]
  exact ha.trans (add_le_add le_rfl hq)

theorem translations_of_internal (h : InternalBound) : TranslationBound (1 / 2000) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun c₁ hc₁ A hA δ hδ hd => ?_⟩
  obtain ⟨b₀,hb,hb'⟩ := h c₁ hc₁ A hA δ hδ hd
  refine ⟨b₀,hb,fun b hble => ?_⟩
  have hbig : ∀ᶠ R : ℝ in atTop,
      ((8*b+4:ℕ):ℝ) ≤ R ^ ((1:ℝ)/3+c₁) :=
    (tendsto_rpow_atTop (by linarith : (0:ℝ) < 1/3+c₁)).eventually
      (eventually_ge_atTop _)
  filter_upwards [hb' b hble,hbig] with R hR hR'
  intro n s l q hn hl hq hll hlu hrq W hWn hWs hWa hWd L _ hev hs M h2 χ hχ hLip φ
  have hL : 8*b+4 ≤ L := by
    have h0 : 8*b+4 ≤ l := by exact_mod_cast hR'.trans hll
    omega
  have hh := @hR n s l q hn hl hq hll hlu hrq W hWn hWs hWa hWd L _ hev hs M h2 hL χ hχ hLip φ
  let F : Fam L := CrudeGrad.cutSector χ φ
  let N := occupation .d2 (thicken .d2 R (Finset.univ.filter fun x => χ x ≠ 0)) φ
  let E := C * δ * (kinG F + holeG F / R^2 + N / (q:ℝ)^2)
  have hc : (Fintype.card (T2 L) : ℝ) = (L:ℝ)^2 := by simp [ZMod.card]
  have ht (v : T2 L) := internal_keeps_X l v F b δ hl (by omega) hL
    (CrudeGrad.cutSector_valid χ φ) hδ hd
  have ht' := gain_sum (fun v => meshQ W l v F) (fun v => internal l v F b δ)
    (fun v => meshX l b v F) (kinG F) E ht
  rw [hc] at ht'
  exact ht' hh

theorem gain_of_internal (h : InternalBound) : Theorem_3_1_Coeff alphaMin2D (1 / 2000) :=
  gain_of_translations (translations_of_internal h)

end SquareTJ.Large31
