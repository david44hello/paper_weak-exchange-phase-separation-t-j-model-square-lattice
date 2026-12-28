-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.NearCharge
import Mathlib

/-! # The capped kinetic contribution at one common Whitney scale -/

@[expose] public section
noncomputable section
namespace WeakExchange.NearSurface
open HubbardCoexistence HubbardFerro HubbardSurface
open scoped BigOperators

variable {d : Dim} {L q : ℕ} [NeZero L] {R w ς ζ C₂ : ℝ}

private lemma charge_arithmetic {a s ζ x t C K w : ℝ} {D : ℕ}
    (hd : 1 ≤ D) (hs : 0 < s) (ha : 0 ≤ a) (hζ : 0 ≤ ζ)
    (hx : x ≤ ζ) (ht : 0 ≤ t) (ht' : t ≤ C*s^D + 36865*K)
    (hc : 2*a*ζ*C ≤ 1/w) :
    a/s * (ζ+x) * t ≤ 1/w*s^(D-1) + (2*a*ζ*36865)/s*K := by
  have hdim : s^D = s^(D-1)*s := by
    simpa only [Nat.sub_add_cancel hd] using pow_succ s (D-1)
  calc
    a/s * (ζ+x) * t ≤ a/s * (ζ+ζ) * t := by gcongr
    _ ≤ a/s * (ζ+ζ) * (C*s^D + 36865*K) :=
      mul_le_mul_of_nonneg_left ht' (by positivity)
    _ = (2*a*ζ*C)*s^(D-1) + (2*a*ζ*36865)/s*K := by
      rw [hdim]
      field_simp
      ring
    _ ≤ _ := by gcongr

/-- Specialization of Lemma 15.3 to the surface-cube price. The same
dyadic period applies to all inputs, all cubes and all draws. -/
theorem cube_mean {O : Region d L} {π : Law (Region d L)}
    (hπ : SurfaceLaw d R w 10 q O π) (W : Window)
    (hR : 2 ≤ R) (hς : 0 < ς) (hs : ς ≤ 1/32)
    (hζ : 0 < ζ) (hz : ζ ≤ 1/200) (hq : 5 ≤ (q:ℝ)/R)
    (hper : CorrectPeriod R (ς*ζ) q) (hd : q ∣ L) (hstop : (W.stop:ℝ)/R ≤ ς*ζ)
    (hc : 2 * areaFactor d * ζ * capFactor d C₂ ≤ 1/w) :
    ∃ kc : ℕ, 2^(kc+1) ∣ L ∧ ((2^kc:ℕ):ℝ) ≤ ς*ζ*R ∧ ς*ζ*R < ((2^(kc+1):ℕ):ℝ) ∧
      ∀ (p : Pair d L) (z : Sites d L), z ∈ surfaceCubes d q O →
      let s := (q:ℝ)/R
      π.mean (fun I => cubeCost W ς kc ζ R q p I z) ≤
        1/w * s^(d.toNat-1) + (2 * areaFactor d * ζ * 36865)/s *
          max 0 (p.q W R (enlarged d L q z) - C₂ * s^d.toNat) := by
  have hr : 0 < R := by linarith
  have hrq : R ≤ (q:ℝ) := by linarith [(le_div_iff₀ hr).mp hq]
  have hq0 : 0 < q := by exact_mod_cast hr.trans_le hrq
  have hstop' : 4*(W.stop:ℝ)+1 ≤ R := by
    have hm : ς * ζ ≤ 1/8 := by
      exact (mul_le_mul hs hz hζ.le (by norm_num)).trans (by norm_num)
    linarith [(div_le_iff₀ hr).mp (hstop.trans hm)]
  have he : ς⁻¹*((W.stop:ℝ)/R) ≤ ζ := by
    rwa [inv_mul_le_iff₀ hς]
  obtain ⟨kc,hkc,hlo,hhi,hcost⟩ :=
    lemma_15_3_uniform hπ W (by linarith) hς hs hζ hz hq hper hd hstop
  refine ⟨kc,hkc,hlo,hhi,?_⟩
  intro p z hz' s
  have ht := q_trace_price W p hr hq0 hd hrq hstop' (Finset.mem_filter.mp hz').1
    (show ζ ≤ 1 by linarith) C₂
  exact (hcost p (cube q z)).trans
    (charge_arithmetic (by cases d <;> decide : 1 ≤ d.toNat)
      (show 0 < s from lt_of_lt_of_le (by norm_num) hq) (areaFactor_pos d).le
      hζ.le he (add_nonneg (ShiftBounds.q_nonneg _ _ _ _) (localTrace_nonneg _ _)) ht hc)

end WeakExchange.NearSurface
