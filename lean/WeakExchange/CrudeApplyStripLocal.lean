-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeApplyStripRows
import Mathlib

/-! # Pointwise identification of all three local terms with gluing observables -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply.Strip

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney JointState Reading
open scoped ComplexConjugate Matrix

section Local
variable {d : Dim} {L : ℕ} [NeZero L] {W : Region d L}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {τ : ℝ} {P : Finset (Region d L)}
    (s : Side W τ P ι κ)

/-- Contribution of an oriented boundary edge, before any hot attenuation. -/
def crossing (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) (e : Sites d L × Sites d L) :=
  if he : e.1 ∈ W ∧ e.2 ∈ Wᶜ then
    boundaryEdgeCost (s.f ω) (s.spin ς kc ω) e.1 e.2 he.1 he.2 else 0

/-- Exterior site occupation before applying the Whitney rows. -/
def vacancy (ω : ReadSpace W τ P ι) (x : Sites d L) : ℝ :=
  if hx : x ∈ Wᶜ then
    ∑ a, ∑ i, ‖annihilate ⟨x,hx⟩ (s.f ω i a)‖^2
  else 0

def localStrip (R ζ ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) (Y : Region d L) :=
  (∑ e ∈ nearSurfaceBonds d L W Y (4*ζ*R), s.bond ς kc ω (fun _ => 1) e.1 e.2) +
  ∑ e ∈ boundaryBondsIn d L W Y, crossing s ς kc ω e

def localQ (R ζ ς : ℝ) (kc : ℕ) (Y : Region d L) (ω : ReadSpace W τ P ι) :=
  localStrip s R ζ ς kc ω Y + (∑ x ∈ crudeLayer d W Y (5*ζ*R), vacancy s ω x) / R^2

lemma localStrip_univ (R ζ ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) :
    localStrip s R ζ ς kc ω Finset.univ = s.strip R ζ ς kc ω := by
  simp [localStrip, Side.strip, boundaryBondsIn, crossing, boundarySum]

lemma crossing_nn (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) (e : Sites d L × Sites d L) :
    0 ≤ crossing s ς kc ω e := by
  unfold crossing
  split
  · unfold boundaryEdgeCost
    refine Finset.sum_nonneg fun a _ => ?_
    split
    · refine add_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun T _ => ?_)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      split
      · exact sq_nonneg _
      · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · exact le_rfl
  · exact le_rfl

lemma vacancy_nn (ω : ReadSpace W τ P ι) (x : Sites d L) : 0 ≤ vacancy s ω x := by
  unfold vacancy
  split
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact le_rfl

lemma localStrip_nn (R ζ ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) (Y : Region d L) :
    0 ≤ localStrip s R ζ ς kc ω Y :=
  add_nonneg (Finset.sum_nonneg fun _ _ => s.bond_nn ..)
    (Finset.sum_nonneg fun _ _ => crossing_nn ..)

lemma strip_le_localQ (R ζ ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) (Y : Region d L) :
    localStrip s R ζ ς kc ω Y ≤ localQ s R ζ ς kc Y ω :=
  le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun _ _ => vacancy_nn ..)
    (sq_nonneg R))

lemma localQ_nn (R ζ ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) (Y : Region d L) :
    0 ≤ localQ s R ζ ς kc Y ω :=
  (localStrip_nn ..).trans (strip_le_localQ ..)

end Local

open HubbardTexture (sq2)

variable {d : Dim} {L : ℕ} [NeZero L] {W : Region d L}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {c : Sites d L → ι} {A : Finset ι}
    {τ : ℝ} {P : Finset (Region d L)}
    (s : Side W τ P ↥A κ) (hc : ∀ y : ↥Wᶜ, (s.cell y).val = c y.val)
    (hE : ∀ x, x ∈ Wᶜ ↔ c x ∈ A)
    {ς : ℝ} (kc : ℕ) (ω : ReadSpace W τ P ↥A)

include hc hE in
lemma site_eq {x : Sites d L} (hx : x ∈ Wᶜ) :
    sectors s ω (fun X g =>
      sqn (partAmpl c A (insert x X) (liftLabels Wᶜ ω.2) (g x))) = vacancy s ω x := by
  rw [vacancy,dite_eq_left hx,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [PiLp.norm_sq_eq_of_L2]
  exact site_sum hc hE ω.2 (stateAt s ω) i ⟨x,hx⟩

include hc hE in
lemma crossing_eq (hς : 0 < ς) {e : Sites d L × Sites d L} (he : e ∈ boundary d L W) :
    sectors s ω (fun X g =>
      sqn (fun σ => partAmpl c A (insert e.2 X) (liftLabels Wᶜ ω.2) (g e.2) σ -
        tensorSpinAt e.1 (s.spin ς kc ω e.2)
          (partAmpl c A (insert e.1 X) (liftLabels Wᶜ ω.2) (g e.1)) σ)) =
      crossing s ς kc ω e := by
  have hm := Finset.mem_product.mp (Finset.mem_filter.mp he).1
  rw [crossing,dite_eq_left hm]
  exact edge_sum hc hE ω.2 (stateAt s ω) ⟨_,hm.1⟩ ⟨_,hm.2⟩ (s.spin ς kc ω)
    ((whitneySpin_spec s.nonempty hς kc s.cell ω.2).unit e.2)

include hc hE in
theorem rowQ_eq_localQ (hς : 0 < ς) (Y : Region d L) (ζ R : ℝ) :
    rowQ s c Y ς ζ R kc ω = localQ s R ζ ς kc Y ω := by
  unfold rowQ localQ localStrip
  dsimp only
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg (· / R^2) ?_)
  · refine Finset.sum_congr rfl fun e he => ?_
    have hm := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
    exact bond_eq s hc hE kc ω hς ⟨_,hm.1⟩ ⟨_,hm.2⟩
  · exact Finset.sum_congr rfl fun e he =>
      crossing_eq s hc hE kc ω hς (Finset.mem_filter.mp he).1
  · exact Finset.sum_congr rfl fun x hx =>
      site_eq s hc hE ω (crudeLayer_subset_compl W Y _ hx)

include hc hE in
theorem strip_identity (hς : 0 < ς) (ζ R : ℝ) :
    rowQ s c Finset.univ ς ζ R kc ω =
      s.strip R ζ ς kc ω + (∑ x ∈ crudeLayer d W Finset.univ (5*ζ*R), vacancy s ω x) / R^2 := by
  rw [rowQ_eq_localQ s hc hE kc ω hς,localQ,localStrip_univ]

include hc hE in
theorem integral_localQ {l : ℕ} (hl : 5 ≤ l) (hp : IsCellPartition d l c A)
    (hd : 2^kc ∣ L) (hς : 0 < ς) (hs : ς < 1) (Y : Region d L) (ζ R : ℝ) :
    Integrable (localQ s R ζ ς kc Y) (readMeasure W τ P ↥A) ∧
    (∫ ω, localQ s R ζ ς kc Y ω ∂readMeasure W τ P ↥A) =
      qOn W c A Y ς ζ R kc τ P s.wave := by
  rw [← funext (fun ω => rowQ_eq_localQ s hc hE kc ω hς Y ζ R)]
  exact rowQ_integral s c hc hE hl hp hd hς hs Y ζ R

end WeakExchange.CrudeApply.Strip
