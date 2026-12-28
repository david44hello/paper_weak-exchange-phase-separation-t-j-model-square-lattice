-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointSlow
public import WeakExchange.Crude
import Mathlib

/-! # Choice of spin tolerance and Whitney cutoff for the patch comparison -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

open MeasureTheory Whitney Reading
local instance instDecidableEqSitesJScale {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

open Crude

theorem spinScales_large (d : Dim) {w ς ζ : ℝ} (hw : 24 ≤ w) (hς : 0 < ς)
    (hs : ς < 1) (hζ : 0 < ζ) (hz : ζ ≤ 1/2) :
    ∃ η₀ R₀ : ℝ, 0 < η₀ ∧ 1 ≤ R₀ ∧ ∀ {R η : ℝ}, R₀ ≤ R → η ≤ η₀ →
      64 ≤ w*R ∧ ∀ {L : ℕ}, 2^dyadicCutoff ς ζ R ∣ L →
        SpinScales d L R w ς ζ η (dyadicCutoff ς ζ R) := by
  let M := spinOscFactor d ς ζ
  have hM : 0 ≤ M := spinOscFactor_nonneg _ _ _
  have hw' : 0 < w := by linarith
  let η₀ := ((w^3)⁻¹/(M+1))^2
  have hp : 0 < η₀ := by unfold η₀; positivity
  refine ⟨η₀,max 3 (1/(ς*ζ)),hp,by linarith [le_max_left (3:ℝ) (1/(ς*ζ))],?_⟩
  intro R η hR hη
  obtain ⟨hR₁,hR₂⟩ := max_le_iff.mp hR
  have hR' : 0 < R := by linarith
  have hr : 1 ≤ ς*ζ*R := by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hR₂
  have hle : ς*ζ*R ≤ ζ*R := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left hζ.le hs.le) hR'.le
  obtain ⟨hlo,hhi⟩ := dyadicCutoff_spec hr
  rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat] at hhi
  refine ⟨by nlinarith,?_⟩
  intro L hL
  refine ⟨by linarith,hw,hς,hs,hζ,by linarith,hr.trans hle,hL,by linarith,hlo,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right hz hR'.le]
  · have hsq : Real.sqrt (max 0 η) ≤ (w^3)⁻¹/(M+1) := by
      refine (Real.sqrt_le_sqrt (max_le hp.le hη)).trans_eq ?_
      exact Real.sqrt_sq (by positivity)
    change M * _ ≤ _
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.sqrt_nonneg _)).trans ((le_div_iff₀' (by positivity : 0 < M+1)).mp hsq)

end WeakExchange.JointState
