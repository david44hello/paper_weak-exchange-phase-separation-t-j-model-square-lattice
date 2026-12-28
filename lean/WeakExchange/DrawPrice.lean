-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.HotInteriorUniform
public import WeakExchange.DirectionPrice
public import WeakExchange.TruncatedPatch
public import WeakExchange.TruncatedSmooth
import Mathlib

/-! # The exterior part of a single draw in Proposition 15.1 -/

@[expose] public section
noncomputable section
namespace WeakExchange.TruncatedPair
open HotCubes HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators Classical

variable {d : Dim} {L q : ℕ} [NeZero L] {R w ς ζ μ : ℝ} {O I : Region d L}

/-- The near energy here already includes the factor R². -/
def hotSet (q : ℕ) (R : ℝ) (O : Region d L) (Q B : Sites d L → ℝ) :=
  (surfaceCubes d q O).filter fun z => ((q:ℝ)/R)^(d.toNat-1) < Q z + B z

def drawPrice (q : ℕ) (R w : ℝ) (O : Region d L) (Q B V Z : Sites d L → ℝ)
    (h c b : ℝ) :=
  let H := ((q:ℝ)/R)^(d.toNat-1)
  ∑ z ∈ surfaceCubes d q O,
    if H < Q z + B z then h*H + c*V z + c*Z z
    else c*Q z + b*B z + c*V z + c*Z z + c/w*H

/-- Charge the loss of interior energy only on the selected hot cubes. -/
lemma drawPrice_add (q : ℕ) (R w : ℝ) (O : Region d L) (Q B V Z : Sites d L → ℝ)
    (h c b a : ℝ) :
    drawPrice q R w O Q B V Z (h+a) c b =
      drawPrice q R w O Q B V Z h c b +
      a * (((q:ℝ)/R)^(d.toNat-1) * (hotSet q R O Q B).card) := by
  let H := ((q:ℝ)/R)^(d.toNat-1)
  have he : a*(H*((hotSet q R O Q B).card:ℝ)) =
      ∑ z ∈ surfaceCubes d q O, if H < Q z + B z then a*H else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    unfold hotSet H
    ring
  rw [he]
  unfold drawPrice
  dsimp only
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold H
  split <;> ring

def kernel (ς : ℝ) (kc : ℕ) (I : Region d L) :=
  Whitney.whitneyKernel d L ς kc Iᶜ

abbrev SmoothDraw (w ς : ℝ) (kc : ℕ) (R : ℝ) (p : Pair d L) (I : Region d L) :=
  CollarDatum (ι := Option (Sites d L)) d L R w I WeakExchange.textureCutoff (kernel ς kc I) p

def exteriorPrice (W : Window) (μ : ℝ) {p : Pair d L} {kc : ℕ} (C : SmoothDraw w ς kc R p I) :=
  let ρ := ((fermiModes d L W μ).card:ℝ) / (torusSites d L:ℝ)
  exteriorTouchQ W R C.factorTilde Iᶜ - R^2*μ*factorTrace C.factorTilde Iᶜ +
    exchangeDensity d.toNat * (∑ x ∈ C.Ω_E, (1-(C.ψ x)^2)) / R^d.toNat +
    ρ * seaMultiscaleGrad W R C.K_patch C.ψ C.ξ_E C.θ

/-- A per-draw estimate with no interior, bulk defect, surface expectation
or optimizing choice of direction left in its conclusion. -/
def ExteriorDraw (W : Window) (K : Cells d L R w) (μ η ς ζ : ℝ) (kc q : ℕ)
    (O : Region d L) (p : Pair d L) (c b : ℝ)
    (v : Region d L → Sites d L → Fin 3 → ℝ) (i : SpinGrid.Index w) (I : Region d L) :=
  let Q := NearSurface.cubeCost W ς kc ζ R q p I
  let B := badCost K η q p I
  let S := hotBoundary d R q Iᶜ (hotSet q R O Q B)
  ∃ C : SmoothDraw w ς kc R p I, C.χ_S = interiorCutoff R S ∧
    exteriorPrice W μ C ≤
      drawPrice q R w O Q B (emptyCost K η q p I) (directionCost K q v i I) c c b

lemma interior_eq_of_cutoff {p : Pair d L} {kc : ℕ} (C : SmoothDraw w ς kc R p I)
    {S : Region d L} (he : C.χ_S = interiorCutoff R S) :
    truncateKeep p C.χ_S C.hχ_S =
      truncateKeep p (interiorCutoff R S) (interiorCutoff_mem_Icc R S) := by
  have hfun : ∀ (f g : Sites d L → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
      (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1), f = g → truncateKeep p f hf = truncateKeep p g hg := by
    intro f g hf hg e
    subst g
    rfl
  exact hfun _ _ _ _ he

end WeakExchange.TruncatedPair
