-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeApplyStripCover
import Mathlib

/-! # The actual gluing cube test under the finite surface law -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply.Strip

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney JointState Reading
open scoped ComplexConjugate Matrix

open WeakExchange.Geometry

section Actual
variable {d : Dim} {L : ℕ} [NeZero L] {W : Region d L}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {τ : ℝ} {P : Finset (Region d L)}
    (s : Side W τ P ι κ)

/-- The companion bad-cell expectation for the measured side. -/
def badCharge {R w : ℝ} (K : Cells d L R w) (η : ℝ) (q : ℕ) :=
  HotCubes.cubeB (readMeasure W τ P ι) s.mass K η q W s.pair

lemma badCharge_nn {R w : ℝ} (K : Cells d L R w) (η : ℝ) (q : ℕ) (z : Sites d L) :
    0 ≤ badCharge s K η q z :=
  HotCubes.cubeB_nonneg _ (fun ω => nsqSide_nonneg (s.f ω)) K η q W s.pair z

end Actual

variable {L m l q h : ℕ} [NeZero L] {κ : Type} [Fintype κ] {M ς w C₂ : ℝ}
variable {w₃ : Fin Dim.d3.toNat → Fin q → ℝ} {R ζ τ Cang : ℝ} {z : Sites .d3 L}
    {G : PlaneGrid Dim.d3.toNat L} {O : Region .d3 L} {ψ : State .d3 L κ}

/-- The Fock-space price for one snapped surface agrees with the price
to which Proposition 11.1 was applied. -/
theorem primary_q_eq (hp : ValidCellParams L m l) (hu : nsq ψ = 1)
    (a : Sample .d3 L q m l) (hi : (inside O a).Nonempty)
    (hl : 5 ≤ l) (hL : 2*l ≤ L)
    (hd : 2 ^ dyadicCutoff ς ζ R ∣ L) (hς : 0 < ς) (hs : ς < 1)
    (τ : ℝ) (z : Sites .d3 L) :
    R^2 * qCube (primary hp O a τ hu hi) R ζ ς (dyadicCutoff ς ζ R) q z =
      price hp O z ς ζ R τ ψ a := by
  exact congrArg (R^2 * ·) (qCube_eq (primary hp O a τ hu hi)
    (primary_cell hp a τ hu hi) (exterior hp O a) _ hl (partition hp _ hL _) hd hς hs ζ R q z)

/-- Expected untruncated R² q_Q at a single original grid cube. -/
theorem cube_cap
    (hp : ValidCellParams L m l)
    (hgap : G.HasMinGap h) (hqh : q ≤ 2*h) (hlq : 8*l ≤ q) (hO : G.IsBoxUnion O)
    (hw : IsBoundedShiftLaw Dim.d3.toNat q M w₃)
    (ha : 0 ≤ Cang) (hτ : 0 < τ)
    (hq : 0 < q) (hqL : q ∣ L) (hz : z ∈ corners .d3 L q)
    (hς : 0 < ς) (hpath : pathConst .d3 * ς ≤ 1/2)
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1) (hzq : ζ * R ≤ (q:ℝ))
    (hR : 3 ≤ R) (hl : 5 ≤ l) (hcut : 1 ≤ ς * ζ * R)
    (hd : 2 ^ dyadicCutoff ς ζ R ∣ L)
    (hlR : sigmaRadius .d3 * (l:ℝ) + 2 ≤ 1/2 * ζ * R)
    (hL : 96 * (3*l) + 8*l + 6 < L)
    (hocc : occR .d3 ≤ R) (hs : 1 ≤ (q:ℝ)/R) (hu : nsq ψ = 1)
    (h₂ : 0 ≤ C₂) (hw' : 1 ≤ w)
    (he : ζ + (1 + readBondConst .d3 1 τ) * crudeErr .d3 R l ≤ 1 / w)
    (hang : AngleMean (draw L m l hw) (inside O) (fun a => boxAt hp a.2)
      (boxes O) (boxes O) (cube q z) Cang ς ζ ((q:ℝ)/R) R (dyadicCutoff ς ζ R) l τ ψ)
    (hi : ∀ a : Sample .d3 L q m l, (inside O a).Nonempty) :
    (draw L m l hw).mean (fun a => R^2 *
      qCube (primary hp O a τ hu (hi a)) R ζ ς (dyadicCutoff ς ζ R) q z) ≤
      budget M Cang ς R τ C₂ w q z ψ := by
  have hs' : ς < 1 := by
    linarith [mul_le_mul_of_nonneg_right (three_le_pathConst .d3) hς.le]
  have heq (a) := primary_q_eq hp hu a (hi a) hl (by omega) hd hς hs' τ z
  simp_rw [heq]
  exact snapped_cap hp hgap hqh hlq hO hw ha hτ hq hqL hz hς hpath hζ hζ'
    hzq hR hl hcut hd hlR hL hocc hs hu h₂ hw' he hang

/-- Capped cost at a cold cube and cost of declaring a cube hot.
Both use the actual sets built by `HotCubes`. -/
theorem cold_hot_cap
    (hp : ValidCellParams L m l)
    (hgap : G.HasMinGap h) (hqh : q ≤ 2*h) (hlq : 8*l ≤ q) (hO : G.IsBoxUnion O)
    (hw : IsBoundedShiftLaw Dim.d3.toNat q M w₃)
    (ha : 0 ≤ Cang) (hτ : 0 < τ)
    (hq : 0 < q) (hqL : q ∣ L) (hz : z ∈ corners .d3 L q)
    (hς : 0 < ς) (hpath : pathConst .d3 * ς ≤ 1/2)
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1) (hzq : ζ * R ≤ (q:ℝ))
    (hR : 3 ≤ R) (hl : 5 ≤ l) (hcut : 1 ≤ ς * ζ * R)
    (hd : 2 ^ dyadicCutoff ς ζ R ∣ L)
    (hlR : sigmaRadius .d3 * (l:ℝ) + 2 ≤ 1/2 * ζ * R)
    (hL : 96 * (3*l) + 8*l + 6 < L)
    (hocc : occR .d3 ≤ R) (hs : 1 ≤ (q:ℝ)/R) (hu : nsq ψ = 1)
    (h₂ : 0 ≤ C₂) (hw' : 1 ≤ w)
    (he : ζ + (1 + readBondConst .d3 1 τ) * crudeErr .d3 R l ≤ 1 / w)
    (hang : AngleMean (draw L m l hw) (inside O) (fun a => boxAt hp a.2)
      (boxes O) (boxes O) (cube q z) Cang ς ζ ((q:ℝ)/R) R (dyadicCutoff ς ζ R) l τ ψ)
    (hi : ∀ a : Sample .d3 L q m l, (inside O a).Nonempty)
    (K : Cells .d3 L R w) (η : ℝ) :
    let s₁ := (q:ℝ)/R
    let π := draw L m l hw
    let D := budget M Cang ς R τ C₂ w q z ψ
    let Q := fun a => qCube (primary hp O a τ hu (hi a)) R ζ ς (dyadicCutoff ς ζ R) q
    let B := fun a => badCharge (primary hp O a τ hu (hi a)) K η q
    π.mean (fun a => min (R^2 * Q a z) (s₁^2)) ≤ min D (s₁^2) ∧
    π.mean (fun a => if z ∈ HotCubes.coldCubes .d3 q R O (Q a) (B a)
      then R^2 * Q a z else 0) ≤ min D (s₁^2) ∧
    π.mean (fun a => if z ∈ HotCubes.hotCubes .d3 q R O (Q a) (B a)
      then s₁^2 else 0) ≤ min D (s₁^2) + π.mean (fun a => min (B a z) (s₁^2)) := by
  classical
  intro s₁ π D Q B
  have hh := cube_cap hp hgap hqh hlq hO hw ha hτ hq hqL hz hς hpath hζ hζ'
    hzq hR hl hcut hd hlR hL hocc hs hu h₂ hw' he hang hi
  have hn (a) : 0 ≤ R^2 * Q a z := mul_nonneg (sq_nonneg _) (qCube_nn ..)
  have hb (a) : 0 ≤ B a z := badCharge_nn ..
  have hd' := capped hh (s₁^2)
  refine ⟨hd', (π.mean_le ?_).trans hd', (π.mean_le ?_).trans
    (hot_capped (sq_nonneg s₁) hn hb hh)⟩
  · intro a _
    split
    · rename_i ha
      have hc : ¬ s₁^2 < R^2 * Q a z + B a z := (Finset.mem_filter.mp ha).2
      exact le_min le_rfl ((le_add_of_nonneg_right (hb a)).trans (le_of_not_gt hc))
    · exact le_min (hn a) (sq_nonneg _)
  · intro a _
    split
    · rename_i ha
      have hc : s₁^2 < R^2 * Q a z + B a z := (Finset.mem_filter.mp ha).2
      rw [ite_eq_left hc]
    · split <;> positivity

end WeakExchange.CrudeApply.Strip
