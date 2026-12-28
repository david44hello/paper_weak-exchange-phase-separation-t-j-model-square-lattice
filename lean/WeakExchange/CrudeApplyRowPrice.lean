-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeApplyPrimary
import Mathlib

/-! # The three measured terms written directly with Side.spin and Side.T -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney JointState Reading
open scoped ComplexConjugate

variable {d : Dim} {L kc l : ℕ} [NeZero L] {ς : ℝ} {I : Region d L}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]


variable {A : Finset ι} {τ : ℝ} {P : Finset (Region d L)}
    (s : Side I τ P ↥A κ) (c : Sites d L → ι)

/-- Action on the remaining spin vector for a fixed other-hole sector.
All sites needed for term (i) are exterior. -/
def rowG (ς : ℝ) (kc : ℕ) (ω : ReadSpace I τ P ↥A)
    (X : Region d L) (g : Sector d L) (x : Sites d L) :
    SpinorVec (EuclideanSpace ℂ (Cfg (Sites d L))) :=
  if hx : x ∈ Iᶜ then
    embedSpinor (star (s.spin ς kc ω x))
      (∑ y : ↥Iᶜ, s.T Iᶜ ς kc ω ⟨x,hx⟩ y • partialVec c A X g (liftLabels Iᶜ ω.2) y.val)
  else 0

def sectors (ω : ReadSpace I τ P ↥A) (f : Region d L → Sector d L → ℝ) : ℝ :=
  ∑ r : κ, ∑ X : Region d L, f X (sector (fun η => readWave d τ P ω.1 s.wave η r) X)

/-- Gradient, crossing and hole terms on a single sample of the first side.
The sums use the ambient-site convention for the dummy spins of Section 8. -/
def rowQ (Y : Region d L) (ς ζ R : ℝ) (kc : ℕ) (ω : ReadSpace I τ P ↥A) : ℝ :=
  let p := liftLabels Iᶜ ω.2
  (∑ e ∈ nearSurfaceBonds d L I Y (4 * ζ * R), sectors s ω fun X g =>
    ‖rowG s c ς kc ω X g e.1 - rowG s c ς kc ω X g e.2‖ ^ 2) +
  (∑ e ∈ boundaryBondsIn d L I Y, sectors s ω fun X g =>
    sqn (fun σ => partAmpl c A (insert e.2 X) p (g e.2) σ -
      tensorSpinAt e.1 (s.spin ς kc ω e.2) (partAmpl c A (insert e.1 X) p (g e.1)) σ)) +
  (∑ x ∈ crudeLayer d I Y (5 * ζ * R), sectors s ω fun X g =>
    sqn (partAmpl c A (insert x X) p (g x))) / R ^ 2

variable (hc : ∀ x : ↥Iᶜ, (s.cell x).val = c x.val) (hE : ∀ x, x ∈ Iᶜ ↔ c x ∈ A)

omit [Fintype ι] in
include hc hE in
lemma rowG_eq (hς : 0 < ς) (kc : ℕ) (ω : ReadSpace I τ P ↥A)
    (X : Region d L) (g : Sector d L) {x : Sites d L} (hx : x ∈ Iᶜ) :
    let p := liftLabels Iᶜ ω.2
    rowG s c ς kc ω X g x =
      textureGM Iᶜ (kernel I ς kc) (chi c A p) (field c A X g p) x := by
  rw [rowG,dite_eq_left hx]
  exact (texture_side s hc hE hς kc ω X g (U := Iᶜ) ⟨x,hx⟩ hx).symm

include hc hE in
theorem rowQ_eq (hς : 0 < ς) (hs : ς < 1) (Y : Region d L) (ζ R : ℝ) (kc : ℕ)
    (ω : ReadSpace I τ P ↥A) :
    rowQ s c Y ς ζ R kc ω = sideQ s c Y ς ζ R kc ω := by
  unfold rowQ sideQ readQ measured
  dsimp only
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg (· / R^2) ?_)
  · refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun X _ => ?_
    dsimp only
    rw [rowG_eq s c hc hE hς kc ω _ _ hx, rowG_eq s c hc hE hς kc ω _ _ hy]
    rfl
  · refine Finset.sum_congr rfl fun e he => ?_
    rw [face_spin s hc hE hς hs kc ω (Finset.mem_filter.mp he).1]
    rfl
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := (hE x).mp (crudeLayer_subset_compl I Y _ hx)
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun X _ => ?_
    exact (field_sq c A X _ _ x hx').symm

include hc hE in
theorem rowQ_integral (hl : 5 ≤ l) (hp : IsCellPartition d l c A)
    (hd : 2^kc ∣ L) (hς : 0 < ς) (hs : ς < 1) (Y : Region d L) (ζ R : ℝ) :
    Integrable (rowQ s c Y ς ζ R kc) (readMeasure I τ P ↥A) ∧
    (∫ ω, rowQ s c Y ς ζ R kc ω ∂readMeasure I τ P ↥A) =
      qOn I c A Y ς ζ R kc τ P s.wave := by
  rw [funext (rowQ_eq s c hc hE hς hs Y ζ R kc)]
  exact sideQ_integral s hE hl hp hd Y ς ζ R

end WeakExchange.CrudeApply
