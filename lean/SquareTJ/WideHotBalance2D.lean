-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideHotEdge2D
import Mathlib

/-!
# Balance of kinetic energy and hole number of the hot trial state (`SquareTJ.WideHotBalance2D`)

The kinetic energy and the hole number of the trial state in the layer split into the price of the
first side, the unchanged price of the second side and the price of the sea. The bonds close to the
first surface and through it are kept apart.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Wide.Hot

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.HotCubes WeakExchange.Crude
open WeakExchange.JointHotCut (removed keep Output edge hops nearHops mass_eq pair_eq remainder
  remainder_int separate)
open SquareTJ SquareTJ.Statements2D SquareTJ.WideJoin2D SquareTJ.WideCells2D SquareTJ.WideFull2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesWideHotBalance2D {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L] {R w ς ζ τ : ℝ} {kc : ℕ} {I J : Region .d2 L}
    {P P' : Finset (Region .d2 L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']
    {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}

/-- Kinetic energy of the retained first amplitude on all exterior bonds. -/
def firstGrad (s : Side I τ P ι κ) (R w ς ζ : ℝ) (kc : ℕ) (S : Region .d2 L)
    (ω : ReadSpace I τ P ι) : ℝ :=
  wideExteriorEnergy I ς kc (wideRadius2D ς ζ R I) (labelSpinor Iᶜ s.cell ω.2)
    (keep s R w S ω) (s.f ω)

/-- The part of `firstGrad` on the bonds that start close to the first surface. -/
def firstNear (s : Side I τ P ι κ) (R w ς ζ : ℝ) (kc : ℕ) (S : Region .d2 L)
    (ω : ReadSpace I τ P ι) : ℝ :=
  ∑ e ∈ nearSurfaceBonds .d2 L I Finset.univ (4 * ζ * R),
    wideExteriorPair I ς kc (wideRadius2D ς ζ R I) (labelSpinor Iᶜ s.cell ω.2)
      (keep s R w S ω) (s.f ω) e.1 e.2

/-- Price of the first side without the bonds close to its surface and through it. -/
def leftPrice (s : Side I τ P ι κ) (J : Region .d2 L) (R w ς ζ μ : ℝ) (kc : ℕ)
    (S : Region .d2 L) (ω : ReadSpace I τ P ι) : ℝ :=
  R ^ 2 * (firstGrad s R w ς ζ kc S ω - firstNear s R w ς ζ kc S ω) -
    μ * sideWideMeasuredMass s ς ζ R kc ω (layer I J) (keep s R w S ω)

variable {K H : Type} [Fintype H] (G : WideGluing R w ς ζ kc s r K H) (S : Region .d2 L) (σ : Fin 2)
  (ω : ReadPair I J τ P P' ι ι')

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
lemma spin_agrees (x : Sites .d2 L) (hx : x ∈ layer I J) (h : keep s R w S ω.1 x ≠ 0) :
    G.spin ω x = wideSpin Iᶜ (wideRadius2D ς ζ R I) (labelSpinor Iᶜ s.cell ω.1.2) x :=
  G.first ω x hx (lt_of_not_ge fun ht =>
    h (by rw [keep, show s.keep R w ω.1 x = 0 from retained_zero G.pos _ ht, zero_mul]))

omit [Fintype ι'] [DecidableEq ι'] in
theorem first_grad_eq :
    layerPairs (channelPair (keep s R w S ω.1) (sideWideT s (layer I J) ς ζ R kc ω.1)
      (G.spin ω) ((removed s R S σ).f ω.1)) = firstGrad s R w ς ζ kc S ω.1 := by
  have hz (e) (he : e ∈ bonds .d2 L Iᶜ) (hn : e ∉ bonds .d2 L (layer I J)) :
      keep s R w S ω.1 e.1 = 0 ∧ keep s R w S ω.1 e.2 = 0 := by
    obtain ⟨ha, hb⟩ := G.wide.zero_bonds G.hw G.hR (s.g ω.1) e he hn
    simp only [keep, Side.keep, ha, hb, zero_mul, and_self]
  refine (wideChannel_energy_eq_exterior (I := I) (J := J) Finset.inter_subset_left ς kc
    (wideRadius2D ς ζ R I) (labelSpinor Iᶜ s.cell ω.1.2) (keep s R w S ω.1)
    (spin_agrees G S ω) hz ((removed s R S σ).f ω.1)).trans ?_
  unfold firstGrad wideExteriorEnergy
  exact congrArg (· / 2) (Finset.sum_congr rfl fun e _ =>
    exteriorPair_removed s R S σ ω.1 ς ζ R kc _ e.1 e.2)

omit [Fintype ι'] [DecidableEq ι'] in
theorem first_count_eq :
    (∑ z : ↥(layer I J), ∑ a, ∑ i, ∑ Y,
      sq2 (modTexVec (keep s R w S ω.1) (sideWideT s (layer I J) ς ζ R kc ω.1)
        (G.spin ω) ((removed s R S σ).f ω.1 i a) Y z)) =
    sideWideMeasuredMass s ς ζ R kc ω.1 (layer I J) (keep s R w S ω.1) := by
  let t := removed s R S σ
  let φ := keep s R w S ω.1
  have hn : sideWideNormalized t ς ζ R kc ω.1 = sideWideNormalized s ς ζ R kc ω.1 := by
    unfold sideWideNormalized
    rw [show t.pair ω.1 = s.pair ω.1 from pair_eq s R S σ ω.1]
    rfl
  have he : sideWideMeasuredMass t ς ζ R kc ω.1 (layer I J) φ =
      sideWideMeasuredMass s ς ζ R kc ω.1 (layer I J) φ := by
    rw [sideWideMeasuredMass_eq, sideWideMeasuredMass_eq, hn,
      show t.mass ω.1 = s.mass ω.1 from mass_eq s R S σ ω.1]
  refine Eq.trans ?_ he
  unfold sideWideMeasuredMass
  rw [← Finset.sum_coe_sort (layer I J)]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun Y _ => ?_
  exact congrArg sq2 (modTexVec_wide_eq_wideWeightedG (I := I) (J := J) Finset.inter_subset_left
    ς kc (wideRadius2D ς ζ R I) (labelSpinor Iᶜ s.cell ω.1.2) φ (spin_agrees G S ω)
    (t.f ω.1 i a) Y x)

omit [Fintype ι] [DecidableEq ι] in
lemma second_count_eq :
    sideWideChannelCount r ω.2 (G.spin ω) I J R w ς ζ kc = sideWideCount r I J R w ς ζ kc ω.2 := by
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun Y _ => ?_
  by_cases hz : depth R J z.val < 2 * w
  · simp only [modTexVec, G.second ω z.val z.property hz]
  · have he : r.keep R w ω.2 z.val = 0 := retained_zero G.pos _ (le_of_not_gt hz)
    simp [modTexVec, he]

set_option maxHeartbeats 800000 in
theorem count_at (hs : SectorMixture r.wave) :
    occupation .d2 (layer I J) (trial G S σ ω) =
      r.mass ω.2 * sideWideMeasuredMass s ς ζ R kc ω.1 (layer I J) (keep s R w S ω.1) +
      s.mass ω.1 * sideWideCount r I J R w ς ζ kc ω.2 + G.seaCount ω := by
  refine (jointWaveFixed_occupation_layer G.hd ((removed s R S σ).f ω.1)
    (readFock_mixture J r.cell r.wave hs ω.2)
    (sideWideT_contraction s (X := layer I J) Finset.inter_subset_left ς ζ R G.divides ω.1)
    (sideWideT_contraction r (X := layer I J) Finset.inter_subset_right ς ζ R G.divides ω.2)
    (keep s R w S ω.1) (r.keep R w ω.2) (G.weight ω) (fun z _ => budget G S ω z)
    (G.positive ω) (G.bounded ω) (G.subset ω) (vanish G S ω) (G.unit ω)
    (fun z hz _ => G.norm ω z hz)).trans ?_
  rw [← first_count_eq G S σ ω, ← second_count_eq G ω, WideGluing.seaCount,
    ← mass_eq s R S σ ω.1]
  rfl

set_option maxHeartbeats 800000 in
theorem kinetic_at (hs : SectorMixture r.wave) :
    let f := trial G S σ ω
    kinetic .d2 Finset.univ f - kinetic .d2 I f - kinetic .d2 J f =
      hops (boundary .d2 L I) f + r.mass ω.2 * firstGrad s R w ς ζ kc S ω.1 +
      s.mass ω.1 * sideWideCharge r R w ς ζ kc ω.2 + G.seaEnergy ω := by
  intro f
  have hL := jointWaveFixed_layer_energy G.hd ((removed s R S σ).f ω.1)
    (readFock_mixture J r.cell r.wave hs ω.2)
    (sideWideT_contraction s (X := layer I J) Finset.inter_subset_left ς ζ R G.divides ω.1)
    (sideWideT_contraction r (X := layer I J) Finset.inter_subset_right ς ζ R G.divides ω.2)
    (keep s R w S ω.1) (r.keep R w ω.2) (G.weight ω) (fun z _ => budget G S ω z)
    (G.positive ω) (G.bounded ω) (G.subset ω) (vanish G S ω) (G.unit ω) (G.norm ω)
  rw [kinetic_compl_eq_layer_add_boundaries G.hd G.separated]
  change kinetic .d2 (layer I J) f + hops (boundary .d2 L I) f + hops (boundary .d2 L J) f = _
  unfold f
  rw [second_trial, ← G.charge_second ω, ← first_grad_eq G S σ ω, WideGluing.seaEnergy]
  have hm : nsqSide ((removed s R S σ).f ω.1) = s.mass ω.1 := mass_eq s R S σ ω.1
  dsimp only at hL
  rw [hm] at hL
  unfold trial
  rw [hL]
  unfold Side.mass
  ring

theorem remainder_at (hz : 4 * ζ + 1 / R ≤ 1) (μ : ℝ) (hs : SectorMixture r.wave) :
    remainder R ζ μ I J (trial G S σ ω) =
      r.mass ω.2 * leftPrice s J R w ς ζ μ kc S ω.1 +
      s.mass ω.1 * sideWidePrice r I J R w ς ζ μ kc ω.2 + G.seaPrice μ ω := by
  have hn : nearHops R ζ I (trial G S σ ω) = r.mass ω.2 * firstNear s R w ς ζ kc S ω.1 := by
    rw [firstNear, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ he => trial_near G S σ ω hs hz he
  rw [remainder, kinetic_at G S σ ω hs, count_at G S σ ω hs, hn, leftPrice, sideWidePrice,
    WideGluing.seaPrice]
  ring

/-- Averaged balance of the trial state. -/
theorem balance (hz : 4 * ζ + 1 / R ≤ 1) (μ : ℝ) (hτ : 0 < τ) (hs : SectorMixture r.wave)
    {new : Output .d2 L}
    (hnew : Resolves (Gluing.productMeasure I J τ P P' ι ι') (trial G S σ) new)
    (hi : Integrable (sideWidePrice r I J R w ς ζ μ kc) (readMeasure J τ P' ι'))
    (hj : Integrable (G.seaPrice μ) ((readMeasure I τ P ι).prod (readMeasure J τ P' ι'))) :
    let ν := readMeasure I τ P ι
    let ρ := readMeasure J τ P' ι'
    Integrable (leftPrice s J R w ς ζ μ kc S) ν ∧
    remainder R ζ μ I J new =
      (∫ ω, leftPrice s J R w ς ζ μ kc S ω ∂ν) +
      (∫ ω, sideWidePrice r I J R w ς ζ μ kc ω ∂ρ) + (∫ ω, G.seaPrice μ ω ∂ν.prod ρ) := by
  intro ν ρ
  have := readMeasure_sigma I τ P ι
  have := readMeasure_sigma J τ P' ι'
  obtain ⟨ht, hT⟩ := remainder_int hnew R ζ μ I J
  obtain ⟨ha, h⟩ := separate (a := leftPrice s J R w ς ζ μ kc S)
    (s.normal hτ).1 (s.normal hτ).2 (r.normal hτ).2 ht hi hj
    (fun ω => remainder_at G S σ ω hz μ hs)
  exact ⟨ha, hT.symm.trans h⟩

end SquareTJ.Wide.Hot
