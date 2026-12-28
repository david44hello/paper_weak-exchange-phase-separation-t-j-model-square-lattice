-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.DrawLocalized
import Mathlib

/-! # The exterior draw with no retained interior -/

@[expose] public section
noncomputable section
namespace WeakExchange.TruncatedPair
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState
open HubbardTexture (sq2)
open scoped BigOperators

open HotCubes HotNearQ
open scoped Classical

variable {ζ ς η μ : ℝ} {q kc : ℕ}
variable {d : Dim} {L : ℕ} [NeZero L] {R w : ℝ} {I N : Region d L}
  {S : Sites d L → Sites d L → ℝ} {p : Pair d L} {u : Spinor}

theorem empty_draw (W : Window) (K : Cells d L R w) (μ η ς ζ : ℝ) (kc q : ℕ)
    (O : Region d L) (p : Pair d L) {c b : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b)
    (v : Region d L → Sites d L → Fin 3 → ℝ) (i : SpinGrid.Index w)
    (hR : 0 < R) (hw : 24 ≤ w) (hwR : 64 ≤ w*R) :
    ExteriorDraw W K μ η ς ζ kc q O p c b v i ∅ := by
  let I : Region d L := ∅
  let S := kernel ς kc I
  let Q := NearSurface.cubeCost W ς kc ζ R q p I
  let B := badCost K η q p I
  let H := hotSet q R O Q B
  let S₀ := hotBoundary d R q Iᶜ H
  let u := SpinGrid.spin w i
  have hu : sq2 u = 1 := SpinGrid.spin_unit w i
  have hshot : S₀ ⊆ Iᶜ := hotBoundary_subset_I R q Iᶜ H
  have hslow : SlowOn R w I Finset.univ (collarTexDir I S p u) :=
    fun x _ hx => (hx (Finset.mem_univ x)).elim
  let C := patchCollar hR hw hwR I Finset.univ hshot WeakExchange.textureCutoff S p hu hslow
  refine ⟨C,rfl,?_⟩
  have hwp : 0 < w := by linarith
  have hdeep (x : Sites d L) : x ∈ away d (5*w*R) I := by simp [away,I]
  have hψ (x) : C.ψ x = 1 := C.hsea_ψ x (hdeep x)
  have hF : C.factorTilde = 0 := by
    ext ⟨x,j⟩ k
    have hx : x ∈ Iᶜ := by simp [I]
    rw [CollarDatum.factorTilde,retainedFactor_apply_of_mem_exterior _ _ _ _ _ _ hx,
      C.hsea_φ x (hdeep x)]
    simp
  have hξ (x) : C.ξ_E x = u := by
    apply collarSpinorE_eq_base hwp I S p hu
    simp only [scaledIntDist,I,Finset.not_nonempty_empty,ite_false]
    linarith
  have hθ (k) (x y : Sites d L) : C.θ k y = C.θ k x := by
    have he (z : Sites d L) : seaExtTheta R w I z = 1 := by
      apply seaExtTheta_one hwp
      simp only [scaledIntDist,I,Finset.not_nonempty_empty,ite_false]
      linarith
    change seaCombinedTheta R w I (baseTheta ⌊w*R/32⌋₊) k y =
      seaCombinedTheta R w I (baseTheta ⌊w*R/32⌋₊) k x
    cases k <;> simp [seaCombinedTheta,he]
  have hθ' (k) (x y : Sites d L) : C.θ k y - C.θ k x = 0 := sub_eq_zero.mpr (hθ k x y)
  have hzero : exteriorPrice W μ C = 0 := by
    simp [exteriorPrice,hF,exteriorTouchQ,factorDelta,sq2,factorTrace,scaleAvg,hψ,
      seaMultiscaleGrad,hξ,hθ']
  rw [hzero]
  unfold drawPrice
  refine Finset.sum_nonneg fun z _ => ?_
  have hQ : 0 ≤ Q z := NearSurface.cubeCost_nonneg ..
  have hB : 0 ≤ B z := badCost_nonneg ..
  have hV : 0 ≤ emptyCost K η q p I z :=
    Finset.sum_nonneg fun _ _ => by split <;> positivity
  have hZ : 0 ≤ directionCost K q v i I z := directionCost_nonneg K hwp.le v i I z
  change 0 ≤ if ((q:ℝ)/R)^(d.toNat-1) < Q z + B z then
    c * ((q:ℝ)/R)^(d.toNat-1) + c * emptyCost K η q p I z + c * directionCost K q v i I z
    else c*Q z + b*B z + c * emptyCost K η q p I z + c * directionCost K q v i I z +
      c/w*((q:ℝ)/R)^(d.toNat-1)
  split <;> positivity

end WeakExchange.TruncatedPair
