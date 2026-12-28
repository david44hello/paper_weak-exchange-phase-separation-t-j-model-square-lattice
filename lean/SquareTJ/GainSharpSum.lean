-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainSharp
public import SquareTJ.Large31MeanClose
import all HubbardDoping.Body.Bonds
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31.Mean

open MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators

variable {L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι]


set_option maxHeartbeats 700000 in
/-- The bad-label bound at a threshold proportional to the area. -/
theorem sharp_sum : ∃ C : ℝ, 0 < C ∧ ∀ (l L : ℕ) [NeZero L], 3 ≤ l → 4000*l ≤ L →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (cell : Sites .d2 L → ι), CellShape l cell →
    ∀ (κ : ℝ), 0 < κ → κ ≤ 1/4 → ∀ (χ : Sites .d2 L → ℝ) (f : Wave .d2 L),
    badWt l (κ^2*(l:ℝ)^2) κ cell χ f ≤ closeWt (5*l) χ f +
      C / κ^4 * ((l:ℝ)^2 * kinWt χ f + occWt χ f / (l:ℝ)^4) := by
  classical
  obtain ⟨B,hB,hs⟩ := sharp_site
  have hlc := loopConst_nonneg
  refine ⟨B * (366025 * HubbardDoping.Loops.loopConst 2 + 1), by positivity, ?_⟩
  intro l L _ hl hL ι _ _ cell hc κ hκ hκ1 χ f
  have hl0 : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  let t := κ^2 * (l:ℝ)^2
  let c := 1 / (κ ^ 4 * (l : ℝ) ^ 4)
  have hc0 : 0 ≤ c := by unfold c; positivity
  set P : Finset (Sites .d2 L) → Sites .d2 L → ℝ := fun Y x =>
    HubbardDoping.Spin.pairSum (boxAt (5 * l) x \ insert x Y) (holeAmp f Y x) with hP
  have hP0 : ∀ Y x, 0 ≤ P Y x := fun Y x => Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
    Finset.sum_nonneg fun _ _ => by positivity
  have hsq : ∀ Y x, 0 ≤ sqn (holeAmp f Y x) := fun Y x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hfam : ∀ Y x, Dummy (insert x Y) (holeAmp f Y x) := fun Y x =>
    (Wall.isHoleFamily_amp_holeVec (d := .d2) (stdSign (Sites .d2 L)) (waveToComplex f) Y).2 x
  have hone : ∀ Y x, (∫ ω, (if BadAt l t κ cell Y ω x then ‖ampl cell (insert x Y) ω (holeAmp f Y x)‖ ^ 2 else 0)
      ∂allMeasure (Sites .d2 L) ι) ≤
      (if ∃ z ∈ Y, torusMaxDist x z ≤ 5 * l then sqn (holeAmp f Y x) else 0) +
        B * (c * P Y x + sqn (holeAmp f Y x) / (κ ^ 4 * (l : ℝ) ^ 4)) := by
    intro Y x
    have hr : 0 ≤ B * (c * P Y x + sqn (holeAmp f Y x) / (κ ^ 4 * (l : ℝ) ^ 4)) := by
      have := hP0 Y x; have := hsq Y x; positivity
    by_cases hclose : ∃ z ∈ Y, torusMaxDist x z ≤ 5 * l
    · rw [ite_eq_left hclose]
      obtain ⟨h1, h2⟩ := integral_ampl cell (insert x Y) (holeAmp f Y x) (hfam Y x)
      have h3 := integral_mono_of_nonneg (μ := allMeasure (Sites .d2 L) ι)
        (f := fun ω => if BadAt l t κ cell Y ω x then ‖ampl cell (insert x Y) ω (holeAmp f Y x)‖ ^ 2 else 0)
        (Filter.Eventually.of_forall fun ω => by dsimp only; split_ifs <;> positivity) h1
        (Filter.Eventually.of_forall fun ω => by
          dsimp only; split_ifs <;> [exact le_rfl; positivity])
      rw [h2] at h3
      linarith
    · rw [ite_eq_right hclose, zero_add]
      push Not at hclose
      refine (hs L ι l κ cell x Y (holeAmp f Y x) hl hκ hκ1 hc
        (fun z hz => not_le.mpr (hclose z hz)) (hfam Y x)).trans_eq ?_
      change B / _ * (P Y x + _) = _
      unfold c
      ring
  have hsum : badWt l t κ cell χ f ≤ closeWt (5 * l) χ f + B *
      (c * ∑ x, χ x ^ 2 * ∑ p ∈ boxAt (5 * l) x, ∑ q ∈ (boxAt (5 * l) x).erase p,
        singletIn p q (fun η => η x = none) f + occWt χ f / (κ ^ 4 * (l : ℝ) ^ 4)) := by
    have hx : ∀ x : Sites .d2 L, ∑ Y : Finset (Sites .d2 L), χ x ^ 2 *
        ∫ ω, (if BadAt l t κ cell Y ω x then ‖ampl cell (insert x Y) ω (holeAmp f Y x)‖ ^ 2 else 0)
          ∂allMeasure (Sites .d2 L) ι ≤
        χ x ^ 2 * (Crude.closeHoleWt .d2 (5 * l) x f + B *
          (c * ∑ p ∈ boxAt (5 * l) x, ∑ q ∈ (boxAt (5 * l) x).erase p, singletIn p q (fun η => η x = none) f +
            Exclusion.siteWt f x / (κ ^ 4 * (l : ℝ) ^ 4))) := by
      intro x
      have hs1 : ∑ Y : Finset (Sites .d2 L),
          (if ∃ z ∈ Y, torusMaxDist x z ≤ 5 * l then sqn (holeAmp f Y x) else 0) =
          Crude.closeHoleWt .d2 (5 * l) x f := by
        rw [← closeHoleWt_real, ← Wall.sum_close_site (d := .d2) (stdSign (Sites .d2 L))]
        exact Finset.sum_congr rfl fun Y _ => if_congr Iff.rfl rfl rfl
      have hs2 : ∑ Y : Finset (Sites .d2 L), sqn (holeAmp f Y x) = Exclusion.siteWt f x := by
        rw [← siteWt_real, ← Wall.sum_sqn_site (d := .d2) (stdSign (Sites .d2 L))]
        rfl
      have hs3 : ∑ Y : Finset (Sites .d2 L), P Y x = _ := sum_pairSum_box f (5 * l) x
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun Y _ => hone Y x).trans (le_of_eq ?_)) (sq_nonneg _)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
        hs1, hs2, hs3]
    have hcomm : badWt l t κ cell χ f = ∑ x : Sites .d2 L, ∑ Y : Finset (Sites .d2 L), χ x ^ 2 *
        ∫ ω, (if BadAt l t κ cell Y ω x then ‖ampl cell (insert x Y) ω (holeAmp f Y x)‖ ^ 2 else 0)
          ∂allMeasure (Sites .d2 L) ι := by
      unfold badWt; rw [Finset.sum_comm]
    have hall := Finset.sum_le_sum fun (x : Sites .d2 L) (_ : x ∈ Finset.univ) => hx x
    rw [hcomm]
    refine hall.trans (le_of_eq ?_)
    unfold closeWt occWt
    exact sum_split Finset.univ (fun x => χ x ^ 2) (fun x => Crude.closeHoleWt .d2 (5 * l) x f)
      (fun x => ∑ p ∈ boxAt (5 * l) x, ∑ q ∈ (boxAt (5 * l) x).erase p, singletIn p q (fun η => η x = none) f)
      (fun x => Exclusion.siteWt f x) B c (κ ^ 4 * (l : ℝ) ^ 4)
  refine hsum.trans (add_le_add le_rfl ?_)
  have hbox := box_singlets (L := L) (b := 5 * l) (by omega) (by omega) χ f
  have hk := kinWt_nonneg χ f
  have hocc : 0 ≤ occWt χ f := Finset.sum_nonneg fun x _ =>
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  have hpow : ((2 * (5 * l) + 1 : ℕ) : ℝ) ^ 4 * (HubbardDoping.Loops.loopConst 2 * ((5 * l : ℕ) : ℝ) ^ 2 * kinWt χ f) ≤
      366025 * HubbardDoping.Loops.loopConst 2 * ((l : ℝ) ^ 6 * kinWt χ f) := by
    have h1 : ((2 * (5 * l) + 1 : ℕ) : ℝ) ≤ 11 * (l : ℝ) := by push_cast; linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 4
    have h3 : 0 ≤ HubbardDoping.Loops.loopConst 2 * ((5 * l : ℕ) : ℝ) ^ 2 * kinWt χ f := by positivity
    refine (mul_le_mul_of_nonneg_right h2 h3).trans (le_of_eq ?_)
    push_cast; ring
  have h4 := mul_le_mul_of_nonneg_left (hbox.trans hpow) hc0
  refine (mul_le_mul_of_nonneg_left (add_le_add h4 le_rfl) hB.le).trans ?_
  set K := kinWt χ f
  set N := occWt χ f
  set D := 366025 * HubbardDoping.Loops.loopConst 2
  have hD : 0 ≤ D := by positivity
  have hf₁ : 0 ≤ B / κ^4 * ((l:ℝ)^2 * K) := by positivity
  have hf₂ : 0 ≤ B / κ^4 * D * (N/(l:ℝ)^4) := by positivity
  have he : B * (c * (D * ((l:ℝ)^6 * K)) + N / (κ^4 * (l:ℝ)^4)) =
      B/κ^4 * D * ((l:ℝ)^2*K) + B/κ^4 * (N/(l:ℝ)^4) := by
    unfold c; field_simp
  rw [he, show B * (D + 1) / κ^4 = (B/κ^4)*(D+1) by ring]
  linarith only [hf₁,hf₂]

end SquareTJ.Large31.Mean
