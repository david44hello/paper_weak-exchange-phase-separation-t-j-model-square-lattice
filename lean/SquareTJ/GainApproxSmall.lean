-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31EndJump
public import SquareTJ.GainApproxCost
public import SquareTJ.GainSizeLimit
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

open SquareTJ.CrudeGrad (Covers Labels RowFn cutSector)
open HubbardPlane (alpha0)

variable {L : ℕ} [NeZero L]


open Filter Topology

private lemma shrink_error {T k l s d C : ℝ} (ht : 0 ≤ T) (hk : k ≤ T)
    (hl : 0 ≤ l) (hd : 0 < d) (hc : 0 ≤ C) (h : 2*C/d*l ≤ s) :
    C*l^2*k + 4*(d/8*s*l*T) ≤ d*s*l*T := by
  rw [div_mul_eq_mul_div,div_le_iff₀ hd] at h
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ l*T by positivity),
    mul_le_mul_of_nonneg_left hk (show 0 ≤ C*l^2 by positivity)]

/-- For an arbitrary positive exponent c, and any fixed target fraction d
of the error budget, the line approximation obeys the required estimate. -/
theorem approximation_small {c d B : ℝ} (hc : 0 < c) (hd : 0 < d) (hB : 0 < B) (b : ℕ) :
    ∀ᶠ R : ℝ in atTop, ∀ (s l q : ℕ),
      R^((1:ℝ)/3+c) ≤ l → (l:ℝ) ≤ R^(1-c) → R^(1-c/2) ≤ s → (s:ℝ) ≤ R → R ≤ q →
      ∀ [Mesh] (L : ℕ) [NeZero L], s ≤ L →
      ∀ (K : ℕ) (θ κ : ℝ), ManyLines b l K θ κ L → θ ≤ 1 → κ = wallK l →
      ∀ χ : Sites .d2 L → ℝ, (∀ x, χ x ∈ Set.Icc (0:ℝ) 1) →
      (∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ B/q) →
      ∀ φ : Wave .d2 L,
      Covers (amount (bothAt b l K θ κ (cutSector χ φ)) Bill.error)
        (d*s*l*totalCost R q χ φ) := by
  obtain ⟨C,hC,hu⟩ := approximation_cost
  obtain ⟨P,hP,hp⟩ := endpoint_jump_mean
  obtain ⟨Q,hQ,hq⟩ := boundary_var_mean
  let E := approxConst P Q C
  have he : 0 < E := approx_positive hP hQ hC
  let U := 4000+C+P+Q+2*E/d
  have hU : 0 < U := by unfold U; positivity
  filter_upwards [large_sizes hc U hU.le 5,
    wall_small hc (show 0 < 24*(d/8) by positivity) 1 B zero_le_one hB.le (8*b+4)]
    with R hsz hw
  intro s l q hlo hhi hstep hsr hrq M L _ hsL K θ κ h ht hκ χ hχ hLip φ
  subst κ
  have hsl : (s:ℝ) ≤ L := by exact_mod_cast hsL
  have hl := h.big
  have hlr : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hm := (hsz l s hlo hhi hstep).2.2.2.2.1
  have hsr' : (0:ℝ) < s := (mul_pos hU hlr).trans_le hm
  have hD : 0 < 2*E/d := by positivity
  have bound (A : ℝ) (ha : A ≤ U) : A*l ≤ L :=
    (mul_le_mul_of_nonneg_right ha hlr.le).trans (hm.trans hsl)
  have hL : 4000*l ≤ L := by exact_mod_cast bound 4000 (by unfold U; linarith)
  have hu' := hu L b l K θ (wallK l) P Q (d/8*s*l*totalCost R q χ φ) χ φ
    h ht hL (bound C (by unfold U; linarith)) hP
  have hf := CrudeGrad.cutSector_valid χ φ
  have hx := wall_small_unscaled hsr' hlr
    (@hw M l L _ s q hlo hhi hstep hsr hsl hrq χ hχ hLip φ)
  have hh := hu' (fun a r =>
    hp L b l K θ a r _ hl (bound P (by unfold U; linarith)) h.dyadic h.top h.good hf)
    (fun a r => hq L b l K θ (wallK l) a r _ hl
      (bound Q (by unfold U; linarith)) h.pos h.small hf) hx
  exact hh.weaken (fun _ _ _ => le_rfl) (shrink_error (totalCost_nn ..)
    (kinetic_le_cost ..) hlr.le hd he.le
    ((mul_le_mul_of_nonneg_right (show 2*E/d ≤ U by unfold U; linarith) hlr.le).trans hm))

end SquareTJ.Large31
