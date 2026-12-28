-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.NearSurfaceShift
import Mathlib

/-! # Uniform near-surface estimate for every region at one common period -/

@[expose] public section
noncomputable section
namespace WeakExchange.NearSurface
open HubbardCoexistence HubbardFerro HubbardSurface

variable {d : Dim} {L : ℕ} [NeZero L]

theorem lemma_15_3_uniform {R w A ς ζ : ℝ} {q : ℕ} {O : Region d L}
    {π : Law (Region d L)} (hLaw : SurfaceLaw d R w A q O π)
    (W : Window) (hR : 1 ≤ R) (hς : 0 < ς) (hs : ς ≤ 1/32)
    (hζ : 0 < ζ) (hz : ζ ≤ 1/200) (hq : 5 ≤ (q:ℝ)/R)
    (hper : CorrectPeriod R (ς*ζ) q) (hqL : q ∣ L) (hstop : (W.stop:ℝ)/R ≤ ς*ζ) :
    ∃ kc : ℕ, 2^(kc+1) ∣ L ∧ ((2^kc:ℕ):ℝ) ≤ ς*ζ*R ∧ ς*ζ*R < ((2^(kc+1):ℕ):ℝ) ∧
      ∀ (p : Pair d L) (Y : Region d L),
      π.mean (fun I => tildeQGen WeakExchange.textureCutoff W ς kc ζ R p I Y) ≤
        (nearSurfaceConst d 16 2304 * A / ((q:ℝ)/R)) *
          (ζ + ς⁻¹ * ((W.stop:ℝ)/R)) *
          (p.q W R (thicken d (ζ*R) Y) + p.localTrace (thicken d (ζ*R) Y)) := by
  have hr : 0 < R := by linarith
  obtain ⟨kc,hlo,hhi,hd⟩ := hper.torus hqL
  have hl : ((2^kc:ℕ):ℝ) ≤ ς*ζ*R := by push_cast; exact hlo
  have hu : ς*ζ*R < ((2^(kc+1):ℕ):ℝ) := by push_cast; exact hhi
  refine ⟨kc,hd,hl,hu,fun p Y => ?_⟩
  have ht : (W.stop:ℝ) ≤ ς*ζ*R := (div_le_iff₀ hr).mp hstop
  have hw : ς*ζ*R ≤ (1/32)*(ζ*R) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  have hq' : 20*ζ*R+4 ≤ (q:ℝ) := by
    linarith [(le_div_iff₀ hr).mp hq,mul_le_mul_of_nonneg_right hz hr.le]
  rw [pow_succ',Nat.cast_mul,Nat.cast_ofNat] at hu
  exact lemma_15_3_smooth hLaw W p hr hς (by linarith) hζ hq'
    ((Nat.pow_dvd_pow 2 (Nat.le_succ kc)).trans hd) (by linarith) hl (by linarith) Y

end WeakExchange.NearSurface
