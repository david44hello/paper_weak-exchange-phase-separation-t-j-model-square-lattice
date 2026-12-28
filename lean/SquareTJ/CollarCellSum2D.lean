-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.EmptyDraw
public import WeakExchange.PatchSlowBridge
public import SquareTJ.CollarDrawInput2D
import Mathlib

/-! # The remaining finite cell inequality in the replacement argument -/

@[expose] public section
noncomputable section
namespace SquareTJ.Collar2D.TruncatedPair
open WeakExchange WeakExchange.TruncatedPair
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState
open HubbardTexture (sq2)
open scoped BigOperators

open HotCubes HotNearQ
open scoped Classical

variable {ζ ς η μ : ℝ} {q kc : ℕ}
variable {d : Dim} {L : ℕ} [NeZero L] {R w : ℝ} {I N : Region d L}
  {S : Sites d L → Sites d L → ℝ} {p : Pair d L} {u : Spinor}

/-- This price no longer involves the multiscale form or any random law.
The same reference direction is used for all choices of the sea spin.
The family H is allowed to be an arbitrary subset of boundary cubes. -/
def SpatialPrice (K : Cells d L R w) (μ η ς ζ : ℝ) (kc q : ℕ)
    (O I H : Region d L) (p : Pair d L) (c b : ℝ)
    (v : Sites d L → Fin 3 → ℝ) (i : SpinGrid.Index w) :=
  let N := hotNonFullRegion K q I (PatchSlow.fullNonfullRegion K η I p) H
  let S₀ := hotBoundary d R q Iᶜ H
  (∑ z ∈ activeBoxes K I, cellPrice K μ ς ζ kc I N S₀ p (SpinGrid.spin w i) z) ≤
    cellBudget R w q O H (badCost K η q p I) (emptyCost K η q p I)
      (directionCost K q (fun _ => v) i I) c b

def CellEstimate : Prop :=
  ∃ c : ℝ, 24 ≤ c ∧ hotNearFactorConst .d2 ≤ c ∧ ∀ w : ℝ, c ≤ w →
    ∀ ζ : ℝ, 0 < ζ → ζ*w ≤ 1/100 → ζ ≤ 1/200 →
    ∃ η₀ δ : ℝ, 0 < η₀ ∧ 0 < δ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ b R₀ : ℝ, 0 ≤ b ∧ 1 ≤ R₀ ∧
    ∀ {R μ : ℝ} {L q kc : ℕ} [NeZero L], R₀ ≤ R → 2/ζ ≤ R → 64 ≤ w*R →
      1000*w*R ≤ q → q ∣ L → 2*q < L →
      0 < μ → |R^2*μ - kappaConst .d2| ≤ δ → SpinScales .d2 L R w (1/32) ζ η kc →
    ∀ (K : Cells .d2 L R w), K.k ∣ q → K.offset = 0 →
    ∀ (O I H : Region .d2 L), I.Nonempty → H ⊆ surfaceCubes .d2 q O →
      (∀ z : Sites .d2 L, ∀ j, ((planes .d2 I (cube q z) j).card:ℝ) ≤ 10) →
      (∀ z ∈ corners .d2 L q,
        (cube q z ∩ thicken .d2 (10*w*R) (rim .d2 I ∪ rim .d2 Iᶜ)).Nonempty →
          z ∈ surfaceCubes .d2 q O) →
    ∀ p : Pair .d2 L, ∃ v : Sites .d2 L → Fin 3 → ℝ,
      ∀ i : SpinGrid.Index w, SpatialPrice K μ η (1/32) ζ kc q O I H p c b v i

lemma unique_cutoff (hl : ((2^kc:ℕ):ℝ) ≤ ς*ζ*R)
    (hu : ς*ζ*R < ((2^(kc+1):ℕ):ℝ)) : kc = Crude.dyadicCutoff ς ζ R := by
  obtain ⟨h₁,h₂⟩ := Crude.dyadicCutoff_spec
    ((by exact_mod_cast (one_le_pow₀ (by decide : (1:ℕ) ≤ 2) (n := kc)) :
      (1:ℝ) ≤ ((2^kc:ℕ):ℝ)).trans hl)
  have hlt : ∀ i j : ℕ, ((2^i:ℕ):ℝ) < ((2^j:ℕ):ℝ) → i < j := by
    intro i j hij
    by_contra! hji
    exact hij.not_ge (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hji))
  exact Nat.le_antisymm (Nat.le_of_lt_succ (hlt _ _ (hl.trans_lt h₂)))
    (Nat.le_of_lt_succ (hlt _ _ (h₁.trans_lt hu)))

theorem draw_at_surface (W : Window) (K : Cells d L R w) (p : Pair d L)
    (hsc : SpinScales d L R w ς ζ η kc) (hwR : 64 ≤ w*R) (hwL : w*R ≤ 32*L)
    (hμ : 0 < μ) (hstop : (W.stop:ℝ) ≤ ζ*R/2) (hζW : 4*ζ*R + (W.stop:ℝ) ≤ R)
    (hq : 0 < q) {O : Region d L}
    (hloc : ∀ z ∈ corners d L q,
      (cube q z ∩ thicken d (10*w*R) (rim d I ∪ rim d Iᶜ)).Nonempty →
        z ∈ surfaceCubes d q O)
    (hρ : ((fermiModes d L W μ).card:ℝ)/(torusSites d L:ℝ) ≤ densityCap d / R^d.toNat)
    {c b : ℝ} (hc : hotNearFactorConst d ≤ c) (hb : 0 ≤ b)
    (hcell : I.Nonempty → ∀ H ⊆ surfaceCubes d q O,
      ∃ v, ∀ i, SpatialPrice K μ η ς ζ kc q O I H p c b v i) :
    ∃ v : Sites d L → Fin 3 → ℝ, ∀ i,
      ExteriorDraw W K μ η ς ζ kc q O p c b (fun _ => v) i I := by
  by_cases hi : I.Nonempty
  · let H := hotSet q R O (NearSurface.cubeCost W ς kc ζ R q p I) (badCost K η q p I)
    obtain ⟨v,hv⟩ := hcell hi H (Finset.filter_subset _ _)
    refine ⟨v,fun i => ?_⟩
    have hs := PatchSlow.slowOn_hotFullNonfullRegion hsc K q I p (SpinGrid.spin w i) H
    exact draw_of_cells W K hi hsc.hR hsc.hw hwR hwL hμ.le hsc.hζ hsc.hς hsc.small.le
      hsc.divides hsc.upper hstop hζW hq hloc hρ p hc (fun _ => v) i hs (hv i)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hi]
    exact ⟨0,fun i => empty_draw W K μ η ς ζ kc q O p ((hotNearFactorConst_nonneg d).trans hc)
      hb _ i (zero_lt_one.trans_le hsc.hR) hsc.hw hwR⟩

end SquareTJ.Collar2D.TruncatedPair
