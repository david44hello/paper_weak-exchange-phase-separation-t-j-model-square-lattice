-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CollarRegularTerms2D
import Mathlib

/-! # Uniform regular-cell cancellation in the one-body construction -/

@[expose] public section
noncomputable section
namespace SquareTJ.Collar2D.TruncatedPair
open WeakExchange WeakExchange.TruncatedPair
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState
open HubbardTexture (sq2)
open scoped BigOperators

variable {L q : ℕ} [NeZero L] {R w ζ : ℝ} {I N : Region .d2 L}

private lemma combine_regular {w t a ρ D C F J P E M Y Z S : ℝ} (hw : 0 < w)
    (ht : 0 < t) (ha : 0 ≤ a) (hr : 0 ≤ ρ) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hf : F ≤ J+1) (hj : J ≤ (-a*P + ρ*Y*(2*(2/w)^2))/t)
    (he : E ≤ P+S) (hm : M ≤ 2*Z*(C/w^2))
    (hy : Y/t ≤ w^2) (hz : Z/t ≤ w^2) (hs : S/t ≤ 20) :
    F + (a*E/t + D/t*(9*M)) ≤ 1 + 8*ρ + 20*a + 18*D*C := by
  have h₁ : ρ*Y*(2*(2/w)^2)/t ≤ 8*ρ := by
    calc
      _ = (8*ρ/w^2)*(Y/t) := by ring
      _ ≤ (8*ρ/w^2)*w^2 := mul_le_mul_of_nonneg_left hy (by positivity)
      _ = _ := by field_simp
  have h₂ : a*E/t ≤ a*P/t + 20*a := by
    calc
      _ ≤ a*(P+S)/t := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he ha) ht.le
      _ = a*P/t + a*(S/t) := by ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hs ha]
  have h₃ : D/t*(9*M) ≤ 18*D*C := by
    calc
      _ ≤ D/t*(9*(2*Z*(C/w^2))) := by gcongr
      _ = (18*D*C/w^2)*(Z/t) := by ring
      _ ≤ (18*D*C/w^2)*w^2 := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = _ := by field_simp
  rw [add_div,neg_mul,neg_div] at hj
  linarith only [hf,hj,h₁,h₂,h₃]

def regularFactor : ℝ :=
  1 + 8*rhoStarConst .d2 + 20*exchangeDensity 2 + 18*densityCap .d2*edgeCap .d2

lemma regularFactor_pos : 0 < regularFactor := by
  have hρ := Sec1.rhoStarConst_pos .d2
  have ha : 0 < exchangeDensity 2 := Sec1.exchangeDensity_pos .d2
  have hd := densityCap_pos .d2
  have hc := edgeCap_pos .d2
  unfold regularFactor
  positivity

/-- A regular full cell pays at most a uniform constant when the
kept and sea weights form a partition on the far part. -/
theorem regular_balance (K : Cells .d2 L R w) (z : Sites .d2 L)
    (φ : Sites .d2 L → ℝ) (n : Sites .d2 L → Fin 3 → ℝ) (u : Spinor) (F : ℝ)
    (hr : 0 < R) (hw : 0 < w)
    (hf : F ≤ targetBulkEnergy .d2 R φ (farBox K I ζ z) + 1)
    (hg : ∀ x ∈ farBox K I ζ z, ∀ a : Fin Dim.d2.toNat,
      |R*(φ (x + Pi.single a 1) - φ x)| ≤ 2/w)
    (he : ∀ x ∈ farBox K I ζ z, φ x ^ 2 + (seaWeightOne R w (blochVec u) I N n x)^2 = 1)
    (hc : ∀ x ∈ slice I K z, ∀ a : Fin Dim.d2.toNat,
      sideBond R w u I N n x (x + Pi.single a 1) ≤ edgeCap .d2/w^2)
    (hs : vol .d2 R (slice I K z \ farBox K I ζ z) ≤ 20) :
    F + localSea K I N u n z ≤ regularFactor := by
  have hv := partition_volume (U := collarOmegaE R w I N) (farBox_subset K I ζ z)
    (fun x => seaWeightOne_mem_Icc R w (blochVec u) I N n x) he
  exact combine_regular hw (by positivity : 0 < R^2) (Sec1.exchangeDensity_pos .d2).le
    (Sec1.rhoStarConst_pos .d2).le (densityCap_pos .d2).le (edgeCap_pos .d2).le
    hf (gradient_cap φ hr hg) hv (all_edges_cap u n _ hc)
    (box_mass K (z := z) hr Finset.inter_subset_left)
    (box_mass K (z := z) hr Finset.inter_subset_left) hs

end SquareTJ.Collar2D.TruncatedPair
