-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ExteriorSlope
import Mathlib

/-! # Cell sides dividing every prescribed correct period -/

@[expose] public section
noncomputable section
namespace WeakExchange.Exterior
open CellSurface Absorb HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open scoped BigOperators

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w A C₂ : ℝ}
  {u : Sites d L → Kind} {f : Wave d L}

open Filter

/-- Divide the base side q by a power of two. Since q/R is bounded above,
the divisor needed is bounded independently of R, and thus is available
in the prescribed Whitney period as R tends to infinity. -/
theorem aligned_cells (d : Dim) {L q : ℕ} [NeZero L] {R w S ρ : ℝ}
    (hR : 0 < R) (hw : 0 < w) (hlo : w ≤ (q:ℝ)/R) (hhi : (q:ℝ)/R ≤ S)
    (hbig : 8*S/w ≤ ρ*R) (hp : CorrectPeriod R ρ q) (hL : q ∣ L) :
    ∃ K : Cells d L R w, K.k ∣ q ∧ K.offset = 0 := by
  have hwr := mul_pos hw hR
  have hl := (le_div_iff₀ hR).mp hlo
  have hq : 0 < q := Nat.cast_pos.mp (hwr.trans_le hl)
  have h1 : 1 ≤ 4*(q:ℝ)/(w*R) := (le_div_iff₀ hwr).mpr (by linarith)
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near h1 (by norm_num : (1:ℝ)<2)
  have hupper : (2:ℝ)^(j+1) ≤ 8*S/w := by
    rw [pow_succ]
    have h := (le_div_iff₀ hwr).mp hj
    rw [le_div_iff₀ hw]
    apply le_of_mul_le_mul_right _ hR
    linarith [(div_le_iff₀ hR).mp hhi]
  obtain ⟨k,_,hk,hdiv⟩ := hp
  have hjk : j+1 ≤ k+1 := by
    by_contra! hn
    exact ((hupper.trans hbig).trans_lt hk).not_ge (pow_le_pow_right₀ (by norm_num) hn.le)
  have hd := (pow_dvd_pow (2:ℕ) hjk).trans hdiv
  obtain ⟨z,hz⟩ := hd
  have hz' : (q:ℝ) = 2^(j+1)*(z:ℝ) := by exact_mod_cast hz
  have hz0 : 0 < z := Nat.pos_of_ne_zero fun h => by simp [h,hq.ne'] at hz
  have hdvd : z ∣ q := ⟨_,hz.trans (Nat.mul_comm _ _)⟩
  have hleft := (div_lt_iff₀ hwr).mp hj'
  have hright := (le_div_iff₀ hwr).mp hj
  rw [pow_succ] at hz' hleft
  have ht : (0:ℝ) < 2^j := by positivity
  refine ⟨⟨z,hz0,hdvd.trans hL,⟨?_,?_⟩,0⟩,hdvd,rfl⟩
  · apply le_of_mul_le_mul_left _ ht
    linarith
  · apply le_of_mul_le_mul_left _ ht
    linarith

theorem aligned_eventually {w ρ : ℝ} (hw : 0 < w) (hρ : 0 < ρ) (S : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ {L q : ℕ} [NeZero L], w ≤ (q:ℝ)/R → (q:ℝ)/R ≤ S →
      CorrectPeriod R ρ q → q ∣ L →
      ∃ K : Cells .d3 L R w, K.k ∣ q ∧ K.offset = 0 := by
  filter_upwards [eventually_ge_atTop (8*S/w/ρ), eventually_gt_atTop (0:ℝ)] with R h hr
  intro L q _ hlo hhi hp hl
  exact aligned_cells .d3 hr hw hlo hhi (by rw [mul_comm ρ]; exact (div_le_iff₀ hρ).mp h) hp hl

end WeakExchange.Exterior
