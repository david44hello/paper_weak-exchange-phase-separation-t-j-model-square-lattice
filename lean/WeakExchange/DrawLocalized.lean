-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.DrawCells
import Mathlib

/-! # From a bound on active cells to the individual exterior draw -/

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

def CellBound (W : Window) (K : Cells d L R w) (μ η ς ζ : ℝ) (kc q : ℕ)
    (O : Region d L) (p : Pair d L) (c b : ℝ)
    (v : Region d L → Sites d L → Fin 3 → ℝ) (i : SpinGrid.Index w) (I N : Region d L) :=
  let Q := NearSurface.cubeCost W ς kc ζ R q p I
  let B := badCost K η q p I
  let H := hotSet q R O Q B
  let S₀ := hotBoundary d R q Iᶜ H
  (∑ z ∈ activeBoxes K I, cellPrice K μ ς ζ kc I N S₀ p (SpinGrid.spin w i) z) ≤
    cellBudget R w q O H B (emptyCost K η q p I) (directionCost K q v i I) c b

private lemma add_cells {T M V E D F G A B : ℝ}
    (hr : T-M ≤ D+F) (hs : V+E ≤ G) (hc : F+G ≤ A) (hf : D+A ≤ B) :
    T-M+V+E ≤ B := by linarith only [hr,hs,hc,hf]

set_option maxHeartbeats 1300000 in
theorem draw_of_cells (W : Window) (K : Cells d L R w) {O : Region d L}
    (hi : I.Nonempty) (hR : 1 ≤ R) (hw : 24 ≤ w) (hwR : 64 ≤ w*R) (hwL : w*R ≤ 32*L)
    (hμ : 0 ≤ μ) (hζ : 0 < ζ) (hς : 0 < ς) (hs : ς ≤ 1)
    (hL : 2^kc ∣ L) (hkc : ((2^kc:ℕ):ℝ) ≤ ς*ζ*R)
    (hstop : (W.stop:ℝ) ≤ ζ*R/2) (hζW : 4*ζ*R + (W.stop:ℝ) ≤ R)
    (hq : 0 < q)
    (hloc : ∀ z ∈ corners d L q,
      ((cube q z) ∩ thicken d (10*w*R) (rim d I ∪ rim d Iᶜ)).Nonempty →
        z ∈ surfaceCubes d q O)
    (hρ : ((fermiModes d L W μ).card:ℝ)/(torusSites d L:ℝ) ≤ densityCap d / R^d.toNat)
    (p : Pair d L) {c b : ℝ} (hc : hotNearFactorConst d ≤ c)
    (v : Region d L → Sites d L → Fin 3 → ℝ) (i : SpinGrid.Index w)
    (hslow : SlowOn R w I N (collarTexDir I (kernel ς kc I) p (SpinGrid.spin w i)))
    (hcell : CellBound W K μ η ς ζ kc q O p c b v i I N) :
    ExteriorDraw W K μ η ς ζ kc q O p c b v i I := by
  let Q := NearSurface.cubeCost W ς kc ζ R q p I
  let B := badCost K η q p I
  let V := emptyCost K η q p I
  let Z := directionCost K q v i I
  let H := hotSet q R O Q B
  let S₀ := hotBoundary d R q Iᶜ H
  have hshot : S₀ ⊆ Iᶜ := hotBoundary_subset_I R q Iᶜ H
  have hr := zero_lt_one.trans_le hR
  have hu := SpinGrid.spin_unit w i
  let C := patchCollar hr hw hwR I N hshot WeakExchange.textureCutoff (kernel ς kc I) p hu hslow
  refine ⟨C,rfl,?_⟩
  have hret := retained_price W K p hi hR (by linarith) hμ hζ hς hs hL hkc hstop hζW hq hloc N H
  have hsea := patch_local hr hw hwR hshot WeakExchange.textureCutoff hu hslow hi hR hwL K W
    (by positivity) hρ
  have hsum := add_near_price R w q O Q B V Z (b := b)
    (fun z => NearSurface.cubeCost_nonneg _ _ _ _ _ _ _ _ z) hc
  unfold CellBound at hcell
  dsimp only [cellPrice] at hcell
  rw [Finset.sum_add_distrib] at hcell
  exact add_cells hret hsea hcell hsum

end WeakExchange.TruncatedPair
