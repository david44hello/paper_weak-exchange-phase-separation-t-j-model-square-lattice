-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointStateCore
public import WeakExchange.JointLabelInner
import Mathlib

/-! # Exterior label amplitudes and the real parts of reduced matrix entries -/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace JointState

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (holeVec holeVec_dummy mkConf holes_mkConf sum_sqn_holeVec)
open HubbardDoping.Body (allMeasure ampl integral_ampl)
open HubbardDoping.Spin (Cfg Label sqn)
open HubbardTexture (sq2)
open MeasureTheory
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

local instance instDecidableEqSitesData {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

/-! ## Partial-region coherent spin label representation on `Wᶜ` -/

section PartialCoherentLabels

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Measure space of coherent spin labels on the exterior `↥Wᶜ` partitioned into cells `ι_E`. -/
def partialLabelMeasure (W : Region d L) (ι_E : Type) [Fintype ι_E] :
    Measure (ι_E → Label ↥Wᶜ) :=
  allMeasure ↥Wᶜ ι_E

/-- Complex exterior slice of a `EuclideanSpace ℂ κ`-valued wave on `Wᶜ` in the glued sign
gauge `regionGauge W`, for fixed `(i, ζ)`. -/
def partialSliceWave (W : Region d L) {κ : Type}
    (f : TJConf (Sites d L) → EuclideanSpace ℂ κ)
    (i : κ) (ζ : TJConf ↥W) (η₂ : TJConf ↥Wᶜ) : ℂ :=
  (regionGauge W (Tensor.joinT (regionEquiv W) ζ η₂) : ℂ) *
    f (Tensor.joinT (regionEquiv W) ζ η₂) i

/-- Exterior-Fock amplitude `ψ_W(ω)(i, ζ) ∈ Fock ↥Wᶜ` obtained by projecting the exterior spins
of `partialSliceWave W f i ζ` against the product of cell coherent spin states for label `ω`. -/
def partialLabelFock (W : Region d L) {ι_E : Type} [Fintype ι_E] [DecidableEq ι_E]
    (cell : ↥Wᶜ → ι_E) (ω : ι_E → Label ↥Wᶜ)
    {κ : Type} (f : TJConf (Sites d L) → EuclideanSpace ℂ κ)
    (i : κ) (ζ : TJConf ↥W) : Fock ↥Wᶜ :=
  WithLp.toLp 2 fun Y : Finset ↥Wᶜ =>
    ampl cell Y ω (holeVec (partialSliceWave W f i ζ) Y)

/-- A mixture over hole counts. Each purification coordinate has a
definite count, which may be different for different coordinates. -/
def SectorMixture {V κ : Type} [Fintype V]
    (f : TJConf V → EuclideanSpace ℂ κ) : Prop :=
  ∀ i, ∃ h : ℕ, ∀ η, (holes η).card ≠ h → f η i = 0

lemma sectorMixture_of_fixed {V κ : Type} [Fintype V] [Fintype κ]
    {f : TJConf V → EuclideanSpace ℂ κ} {h : ℕ}
    (hs : SuppOn (fun η => (holes η).card = h) f) : SectorMixture f := by
  intro i
  exact ⟨h,fun η hn => by simp [hs η hn]⟩

lemma partialLabelFock_mixture (W : Region d L)
    {ι_E : Type} [Fintype ι_E] [DecidableEq ι_E]
    (cell : ↥Wᶜ → ι_E) (ω : ι_E → Label ↥Wᶜ)
    {κ : Type} [Fintype κ] {f : TJConf (Sites d L) → EuclideanSpace ℂ κ}
    (hsupp : SectorMixture f) :
    HasFixedHoleSector (partialLabelFock W cell ω f) := by
  intro i
  obtain ⟨h,hs⟩ := hsupp i
  refine ⟨h, fun ζ Y hne => ?_⟩
  have hex : ∃ σ : Cfg ↥Wᶜ, holeVec (partialSliceWave W f i ζ) Y σ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    change ampl cell Y ω (holeVec (partialSliceWave W f i ζ) Y) = 0
    unfold ampl
    exact Finset.sum_eq_zero fun σ _ => by rw [hall σ, mul_zero]
  obtain ⟨σ, hσ⟩ := hex
  have hdum : ∀ y ∈ Y, σ y = 0 := by
    by_contra hnot
    rw [HubbardDoping.holeVec_eq, ite_eq_right hnot] at hσ
    exact hσ rfl
  rw [HubbardDoping.holeVec_eq, ite_eq_left hdum] at hσ
  unfold partialSliceWave at hσ
  have hfi : f (Tensor.joinT (regionEquiv W) ζ (mkConf Y σ)) i ≠ 0 :=
    fun h0 => hσ (by rw [h0, mul_zero])
  have hcard : (holes (Tensor.joinT (regionEquiv W) ζ (mkConf Y σ))).card = h := by
    by_contra hne_card
    exact hfi (hs _ hne_card)
  rw [Tensor.holes_joinT, Tensor.card_joinS, holes_mkConf] at hcard
  exact hcard

/-- If `f` is supported on a fixed total hole count `h`, then `partialLabelFock W cell ω f`
satisfies `HasFixedHoleSector` for every label `ω`. -/
lemma partialLabelFock_hasFixedHoleSector (W : Region d L)
    {ι_E : Type} [Fintype ι_E] [DecidableEq ι_E]
    (cell : ↥Wᶜ → ι_E) (ω : ι_E → Label ↥Wᶜ)
    {κ : Type} [Fintype κ] {f : TJConf (Sites d L) → EuclideanSpace ℂ κ}
    {h : ℕ} (hsupp : SuppOn (fun η => (holes η).card = h) f) :
    HasFixedHoleSector (partialLabelFock W cell ω f) :=
  partialLabelFock_mixture W cell ω (sectorMixture_of_fixed hsupp)

/-- Exact norm resolution of identity for `partialLabelFock` over `partialLabelMeasure W ι_E`. -/
theorem integral_nsqSide_partialLabelFock (W : Region d L)
    {ι_E : Type} [Fintype ι_E] [DecidableEq ι_E] (cell : ↥Wᶜ → ι_E)
    {κ : Type} [Fintype κ] (f : TJConf (Sites d L) → EuclideanSpace ℂ κ) :
    Integrable (fun ω => nsqSide (partialLabelFock W cell ω f))
      (partialLabelMeasure W ι_E) ∧
    (∫ ω, nsqSide (partialLabelFock W cell ω f) ∂partialLabelMeasure W ι_E) = nsq f := by
  have hh := fun ζ i => exteriorAmp_norm cell (partialSliceWave W f i ζ)
  have hi (ζ) (i) : Integrable (fun ω => ‖partialLabelFock W cell ω f i ζ‖^2)
      (partialLabelMeasure W ι_E) := (hh ζ i).1
  refine ⟨integrable_finsetSum _ (fun ζ _ => integrable_finsetSum _ (fun i _ => hi ζ i)),?_⟩
  unfold nsqSide
  rw [integral_finsetSum _ (fun ζ _ => integrable_finsetSum _ (fun i _ => hi ζ i)),
    nsq_eq_sum_reducedDensity W f]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  rw [integral_finsetSum _ (fun i _ => hi ζ i)]
  refine Eq.trans (Finset.sum_congr rfl (fun i _ =>
    show (∫ ω, ‖partialLabelFock W cell ω f i ζ‖^2 ∂partialLabelMeasure W ι_E) =
      nsq (partialSliceWave W f i ζ) from (hh ζ i).2)) ?_
  rw [reducedDensity_diag]
  unfold nsq partialSliceWave
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η₂ _ => ?_
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq, regionGauge_sq, one_mul]

end PartialCoherentLabels

section PartialOffDiagonal
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Coherent exterior measurements preserve the real part of the fermionic
reduced matrix on W after integration, including its off-diagonal entries. -/
theorem integral_sideReducedDensity (W : Region d L)
    {ι : Type} [Fintype ι] [DecidableEq ι] (cell : ↥Wᶜ → ι)
    {κ : Type} [Fintype κ] (f : TJConf (Sites d L) → EuclideanSpace ℂ κ)
    (x y : TJConf ↥W) :
    Integrable (fun ω => sideReducedDensity (partialLabelFock W cell ω f) x y)
      (partialLabelMeasure W ι) ∧
    (∫ ω, sideReducedDensity (partialLabelFock W cell ω f) x y ∂partialLabelMeasure W ι) =
      reducedDensity W f x y :=
  exteriorAmp_matrix cell (fun η => f (Tensor.joinT (regionEquiv W) x η))
    (fun η => f (Tensor.joinT (regionEquiv W) y η))
    (fun η => regionGauge W (Tensor.joinT (regionEquiv W) x η))
    (fun η => regionGauge W (Tensor.joinT (regionEquiv W) y η))

end PartialOffDiagonal

end JointState
end WeakExchange
