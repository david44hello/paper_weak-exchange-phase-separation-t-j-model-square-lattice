-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideHotEdge2D
public import SquareTJ.WideNearCold2D
public import SquareTJ.WideNearMean2D
import Mathlib

/-!
# The strip and the surface bonds of the hot trial cost only cold cubes (`SquareTJ.WideNear2D`)

`wide_near_le` is the estimate for any joined wave of the wide window whose first side has a mean
local price `Q`. `wide_near_le_crude` is the case of a real wave without readings, where the price
of a cube is `crudeQ2D`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Wide.Near

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.HotCubes WeakExchange.Crude
open WeakExchange.JointHotCut (removed keep Output edge hops nearHops hops_int edge_integral)
open WeakExchange.CrudeApply.Strip (nearConst nearConst_nn)
open WeakExchange.CellSurface (CellParams PartDraw CellIndex partCell)
open SquareTJ SquareTJ.Statements2D SquareTJ.WideJoin2D SquareTJ.WideCells2D SquareTJ.WideFull2D
open SquareTJ.WideStrip2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesWideNear2D {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L] {R w ς ζ τ : ℝ} {kc q : ℕ} {I J O : Region .d2 L}
    {P P' : Finset (Region .d2 L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']
    {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}

section Joined

variable {K₀ H₀ : Type} [Fintype H₀] (G : WideGluing R w ς ζ kc s r K₀ H₀) (S : Region .d2 L)
    (σ : Fin 2)

/-- At fixed labels the strip of the joined wave is the strip of the first side. -/
lemma trial_near_sum (hs : SectorMixture r.wave) (hzR : 4 * ζ + 1 / R ≤ 1)
    (ω : ReadPair I J τ P P' ι ι') :
    nearHops R ζ I (Hot.trial G S σ ω) = r.mass ω.2 *
      ∑ e ∈ nearSurfaceBonds .d2 L I Finset.univ (4 * ζ * R),
        nearPair s ω.1 ς ζ R kc (fun x => s.keep R w ω.1 x * globalChiS R S x) e.1 e.2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e he => Hot.trial_near G S σ ω hs hzR he

/-- At fixed labels the surface bonds of the joined wave are those of the first side. -/
lemma trial_cross_sum (ω : ReadPair I J τ P P' ι ι') :
    hops (boundary .d2 L I) (Hot.trial G S σ ω) = r.mass ω.2 *
      ∑ e ∈ boundary .d2 L I, cutCross s ω.1 ς ζ R S e := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hm := Finset.mem_product.mp (Finset.mem_filter.mp he).1
  refine (Hot.trial_edge G S σ ω he).trans ?_
  unfold cutCross
  rw [dite_eq_left (show e.1 ∈ I ∧ e.2 ∈ Iᶜ from hm)]
  rfl

end Joined

/-- **Strip and surface bonds of the hot trial.** The trial is any joined wave of the wide window
with the holes of the first side removed near the hot cubes. If the local price of every cold cube
has a mean of at most `Q`, both energies together are at most `2 * nearConst .d2 * ∑ Q` over the
cold cubes. -/
theorem wide_near_le {K₀ H₀ : Type} [Fintype H₀] (G : WideGluing R w ς ζ kc s r K₀ H₀) (σ : Fin 2)
    (hτ : 0 < τ) (hs : SectorMixture r.wave)
    (hq : 0 < q) (hd : q ∣ L) (hR : 2 ≤ R) (hz : 0 < ζ) (hz' : ζ ≤ 1 / 100)
    (hzR : 4 * ζ + 1 / R ≤ 1) (hzL : 1 ≤ 5 * ζ * R) (hac : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hloc : ∀ z ∈ corners .d2 L q,
      ((cube q z) ∩ thicken .d2 (10 * w * R) (rim .d2 I ∪ rim .d2 Iᶜ)).Nonempty →
        z ∈ surfaceCubes .d2 q O)
    (K : Cells .d2 L R w) (Q B : Sites .d2 L → ℝ)
    (hint : ∀ z ∈ coldCubes .d2 q R O Q B,
      Integrable (fun ω => wideLocal s ω ς ζ R kc (cube q z)) (readMeasure I τ P ι))
    (hQ : ∀ z ∈ coldCubes .d2 q R O Q B,
      (∫ ω, wideLocal s ω ς ζ R kc (cube q z) ∂readMeasure I τ P ι) ≤ Q z)
    {new : Output .d2 L}
    (hnew : Resolves (Gluing.productMeasure I J τ P P' ι ι')
      (Hot.trial G (hotBoundary .d2 R q I (hotCubes .d2 q R O Q B)) σ) new) :
    nearHops R ζ I new + hops (boundary .d2 L I) new ≤
      2 * nearConst .d2 * ∑ z ∈ coldCubes .d2 q R O Q B, Q z := by
  let S := hotBoundary .d2 R q I (hotCubes .d2 q R O Q B)
  let U := coldCubes .d2 q R O Q B
  let ν := readMeasure I τ P ι
  let ρ := readMeasure J τ P' ι'
  have : SigmaFinite ν := readMeasure_sigma I τ P ι
  have : SigmaFinite ρ := readMeasure_sigma J τ P' ι'
  obtain ⟨hr, hn⟩ := r.normal hτ
  obtain ⟨h₁, h₁'⟩ := hops_int hnew (nearSurfaceBonds .d2 L I Finset.univ (4 * ζ * R))
  obtain ⟨h₂, h₂'⟩ := hops_int hnew (boundary .d2 L I)
  have hsum : Integrable (fun ω => ∑ z ∈ U, wideLocal s ω ς ζ R kc (cube q z)) ν :=
    integrable_finsetSum _ hint
  have hprod : Integrable (fun ω : ReadPair I J τ P P' ι ι' =>
      (2 * nearConst .d2 * ∑ z ∈ U, wideLocal s ω.1 ς ζ R kc (cube q z)) * r.mass ω.2)
      (ν.prod ρ) := (hsum.const_mul (2 * nearConst .d2)).mul_prod hr
  have hpt : ∀ ω : ReadPair I J τ P P' ι ι',
      hops (nearSurfaceBonds .d2 L I Finset.univ (4 * ζ * R)) (Hot.trial G S σ ω) +
        hops (boundary .d2 L I) (Hot.trial G S σ ω) ≤
      (2 * nearConst .d2 * ∑ z ∈ U, wideLocal s ω.1 ς ζ R kc (cube q z)) * r.mass ω.2 := by
    intro ω
    have hN := trial_near_sum G S σ hs hzR ω
    have hB := trial_cross_sum G S σ ω
    have hc := near_cross_cold (ς := ς) s ω.1 hq hd hR G.hw hz hz' hzR G.hς G.small.le G.divides hac
      hloc K Q B hzL
    have hm : 0 ≤ r.mass ω.2 := nsqSide_nonneg _
    change nearHops R ζ I (Hot.trial G S σ ω) + _ ≤ _
    rw [hN, hB, ← mul_add, mul_comm (r.mass ω.2)]
    exact mul_le_mul_of_nonneg_right hc hm
  have hle := integral_mono (h₁.add h₂) hprod hpt
  have hleft : (∫ ω, (hops (nearSurfaceBonds .d2 L I Finset.univ (4 * ζ * R)) (Hot.trial G S σ ω) +
      hops (boundary .d2 L I) (Hot.trial G S σ ω)) ∂(ν.prod ρ)) =
      nearHops R ζ I new + hops (boundary .d2 L I) new :=
    (integral_add h₁ h₂).trans (congrArg₂ (· + ·) h₁' h₂')
  have hright : (∫ ω : ReadPair I J τ P P' ι ι',
      (2 * nearConst .d2 * ∑ z ∈ U, wideLocal s ω.1 ς ζ R kc (cube q z)) * r.mass ω.2 ∂(ν.prod ρ)) =
      2 * nearConst .d2 * ∑ z ∈ U, ∫ ω, wideLocal s ω ς ζ R kc (cube q z) ∂ν := by
    rw [integral_prod_mul (fun ω => 2 * nearConst .d2 * ∑ z ∈ U, wideLocal s ω ς ζ R kc (cube q z))
      r.mass, hn, mul_one, integral_const_mul, integral_finsetSum U hint]
  have hle' : nearHops R ζ I new + hops (boundary .d2 L I) new ≤
      2 * nearConst .d2 * ∑ z ∈ U, ∫ ω, wideLocal s ω ς ζ R kc (cube q z) ∂ν := by
    rw [← hleft, ← hright]; exact hle
  exact hle'.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hQ)
    (mul_nonneg zero_le_two (nearConst_nn .d2)))

section RealWave

variable {p l : ℕ} [NeZero p] (hp : CellParams L p l) (h2l : 2 * l ≤ L) (P₁ : PartDraw .d2 L p l)
  (hI_ne : I.Nonempty) (hI_cells : ∀ D : CellIndex .d2 p, partCell P₁ D ⊆ I ∨ partCell P₁ D ⊆ Iᶜ)
  {f : Wave .d2 L} (hf : nsq f = 1)

/-- The case of a real wave without readings. The first side may carry any measured cutoffs `N`, as
the left side of a collar does, because the local price does not see them. The hot cubes are chosen
with the crude price of the realization. -/
theorem wide_near_le_crude {r : Side J 1 P' ι' κ'} (w' ς' ζ' : ℝ) (u : Spinor)
    (N : ReadSpace I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P₁ hI_ne hI_cells).family → Region .d2 L)
    (hN : ∀ z, MeasurableSet {ω | z ∈ N ω})
    {K₀ H₀ : Type} [Fintype H₀]
    (G : WideGluing R w ς ζ kc
      (sideWideWithCutoffs (realSide hp h2l P₁ hI_ne hI_cells hf) R w' ς' ζ' u N hN) r K₀ H₀)
    (σ : Fin 2) (hs : SectorMixture r.wave)
    (hq : 0 < q) (hd : q ∣ L) (hR : 2 ≤ R) (hz : 0 < ζ) (hz' : ζ ≤ 1 / 100)
    (hzR : 4 * ζ + 1 / R ≤ 1) (hzL : 1 ≤ 5 * ζ * R) (hac : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hloc : ∀ z ∈ corners .d2 L q,
      ((cube q z) ∩ thicken .d2 (10 * w * R) (rim .d2 I ∪ rim .d2 Iᶜ)).Nonempty →
        z ∈ surfaceCubes .d2 q O)
    (K : Cells .d2 L R w) (B : Sites .d2 L → ℝ) {new : Output .d2 L}
    (hnew : Resolves (Gluing.productMeasure I J 1 ∅ P'
        ↥(exteriorBoxesOfPartDraw hp h2l P₁ hI_ne hI_cells).family ι')
      (Hot.trial G (hotBoundary .d2 R q I (hotCubes .d2 q R O
        (fun z => crudeQ2D ς ζ R kc P₁ I (cube q z) f) B)) σ) new) :
    nearHops R ζ I new + hops (boundary .d2 L I) new ≤
      2 * nearConst .d2 *
        ∑ z ∈ coldCubes .d2 q R O (fun z => crudeQ2D ς ζ R kc P₁ I (cube q z) f) B,
          crudeQ2D ς ζ R kc P₁ I (cube q z) f :=
  wide_near_le G σ zero_lt_one hs hq hd hR hz hz' hzR hzL hac hloc K
    (fun z => crudeQ2D ς ζ R kc P₁ I (cube q z) f) B
    (fun z _ => (real_local_le_crude hp h2l P₁ hI_ne hI_cells hf G.hς G.small ζ R kc (cube q z)).1)
    (fun z _ => (real_local_le_crude hp h2l P₁ hI_ne hI_cells hf G.hς G.small ζ R kc (cube q z)).2)
    hnew

end RealWave

end SquareTJ.Wide.Near
