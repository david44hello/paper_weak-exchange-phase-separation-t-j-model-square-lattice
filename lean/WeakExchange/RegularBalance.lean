-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.RegularTerms
import Mathlib

/-! # Uniform regular-cell cancellation in the one-body construction -/

@[expose] public section
noncomputable section
namespace WeakExchange.TruncatedPair
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState
open HubbardTexture (sq2)
open scoped BigOperators

variable {L q : ℕ} [NeZero L] {R w ζ : ℝ} {I N : Region .d3 L}

private lemma combine_regular {w t a ρ D C F J P E M Y Z S : ℝ} (hw : 0 < w)
    (ht : 0 < t) (ha : 0 ≤ a) (hr : 0 ≤ ρ) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hf : F ≤ J+w) (hj : J ≤ (-a*P + ρ*Y*(3*(2/w)^2))/t)
    (he : E ≤ P+S) (hm : M ≤ 3*Z*(C/w^2))
    (hy : Y/t ≤ w^3) (hz : Z/t ≤ w^3) (hs : S/t ≤ 8100*w) :
    F + (a*E/t + D/t*(9*M)) ≤ (1 + 12*ρ + 8100*a + 27*D*C)*w := by
  have h₁ : ρ*Y*(3*(2/w)^2)/t ≤ 12*ρ*w := by
    calc
      _ = (12*ρ/w^2)*(Y/t) := by ring
      _ ≤ (12*ρ/w^2)*w^3 := mul_le_mul_of_nonneg_left hy (by positivity)
      _ = _ := by field_simp
  have h₂ : a*E/t ≤ a*P/t + 8100*a*w := by
    calc
      _ ≤ a*(P+S)/t := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he ha) ht.le
      _ = a*P/t + a*(S/t) := by ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hs ha]
  have h₃ : D/t*(9*M) ≤ 27*D*C*w := by
    calc
      _ ≤ D/t*(9*(3*Z*(C/w^2))) := by gcongr
      _ = (27*D*C/w^2)*(Z/t) := by ring
      _ ≤ (27*D*C/w^2)*w^3 := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = _ := by field_simp
  rw [add_div,neg_mul,neg_div] at hj
  linarith only [hf,hj,h₁,h₂,h₃]

def regularFactor : ℝ :=
  1 + 12*rhoStarConst .d3 + 8100*exchangeDensity 3 + 27*densityCap .d3*edgeCap .d3

lemma regularFactor_pos : 0 < regularFactor := by
  have hρ := Sec1.rhoStarConst_pos .d3
  have ha : 0 < exchangeDensity 3 := Sec1.exchangeDensity_pos .d3
  have hd := densityCap_pos .d3
  have hc := edgeCap_pos .d3
  unfold regularFactor
  positivity

/-- A regular full cell pays at most a uniform multiple of w when the
kept and sea weights form a partition on the far part. -/
theorem regular_balance (K : Cells .d3 L R w) (z : Sites .d3 L)
    (φ : Sites .d3 L → ℝ) (n : Sites .d3 L → Fin 3 → ℝ) (u : Spinor) (F : ℝ)
    (hr : 0 < R) (hw : 0 < w)
    (hf : F ≤ targetBulkEnergy .d3 R φ (farBox K I ζ z) + w)
    (hg : ∀ x ∈ farBox K I ζ z, ∀ a : Fin Dim.d3.toNat,
      |R*(φ (x + Pi.single a 1) - φ x)| ≤ 2/w)
    (he : ∀ x ∈ farBox K I ζ z, φ x ^ 2 + (seaWeightOne R w (blochVec u) I N n x)^2 = 1)
    (hc : ∀ x ∈ slice I K z, ∀ a : Fin Dim.d3.toNat,
      sideBond R w u I N n x (x + Pi.single a 1) ≤ edgeCap .d3/w^2)
    (hs : vol .d3 R (slice I K z \ farBox K I ζ z) ≤ 8100*w) :
    F + localSea K I N u n z ≤ regularFactor*w := by
  have hv := partition_volume (U := collarOmegaE R w I N) (farBox_subset K I ζ z)
    (fun x => seaWeightOne_mem_Icc R w (blochVec u) I N n x) he
  exact combine_regular hw (by positivity : 0 < R^3) (Sec1.exchangeDensity_pos .d3).le
    (Sec1.rhoStarConst_pos .d3).le (densityCap_pos .d3).le (edgeCap_pos .d3).le
    hf (gradient_cap φ hr hg) hv (all_edges_cap u n _ hc)
    (box_mass K (z := z) hr Finset.inter_subset_left)
    (box_mass K (z := z) hr Finset.inter_subset_left) hs

end WeakExchange.TruncatedPair
