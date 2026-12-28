-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointHotCutLayer
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.JointHotCut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open JointState HotCubes
open HubbardTexture (sq2)
open MeasureTheory
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesPrice {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L] {I J : Region d L}
    {τ R : ℝ} {P : Finset (Region d L)} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {w ς : ℝ} {kc : ℕ} {P' : Finset (Region d L)} {ι' κ' : Type}
    [Fintype ι'] [DecidableEq ι'] [Fintype κ'] {K H : Type} [Fintype H]
    {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}
    (G : Gluing R w ς kc s r K H) (S : Region d L) (σ : Fin 2)

open Crude CrudeApply.Strip

abbrev Edges (d : Dim) (L : ℕ) := Finset (Sites d L × Sites d L)

def hops (E : Edges d L) {α : Type} [Fintype α] (f : TJConf (Sites d L) → EuclideanSpace ℂ α) :=
  ∑ e ∈ E, edge f e.1 e.2

lemma hops_int {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {F : Ω → TJConf (Sites d L) → EuclideanSpace ℂ κ}
    {Ξ : TJConf (Sites d L) → EuclideanSpace ℂ κ'} (h : Resolves ν F Ξ) (E : Edges d L) :
    Integrable (fun ω => hops E (F ω)) ν ∧ (∫ ω, hops E (F ω) ∂ν) = hops E Ξ := by
  have hi (e : Sites d L × Sites d L) (_ : e ∈ E) := (edge_integral h e.1 e.2).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold hops
  rw [integral_finsetSum E hi]
  exact Finset.sum_congr rfl fun e _ => (edge_integral h e.1 e.2).2

def priceAt (s : Side I τ P ι κ) (r : Side J τ P' ι' κ') (R ζ ς : ℝ) (kc : ℕ)
    (Y : Region d L) (ω : ReadPair I J τ P P' ι ι') :=
  r.mass ω.2 * localQ s R ζ ς kc Y ω.1

def countAt (s : Side I τ P ι κ) (r : Side J τ P' ι' κ') (Y : Region d L)
    (ω : ReadPair I J τ P P' ι ι') :=
  ∑ x ∈ Y, density s ω.1 x * r.mass ω.2

lemma count_int (s : Side I τ P ι κ) (r : Side J τ P' ι' κ') (hτ : 0 < τ)
    {Y : Region d L} (hY : Y ⊆ Iᶜ) :
    let ν := Gluing.productMeasure I J τ P P' ι ι'
    Integrable (countAt s r Y) ν ∧ (∫ ω, countAt s r Y ω ∂ν) = ∑ x ∈ Y, Exclusion.siteWt s.wave x := by
  intro ν
  have := readMeasure_sigma I τ P ι
  have := readMeasure_sigma J τ P' ι'
  obtain ⟨hr,hn⟩ := r.normal hτ
  have hi (x) (hx : x ∈ Y) := (integral_density s hτ (hY hx)).1.mul_prod hr
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold countAt
  rw [integral_finsetSum Y hi]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [integral_prod_mul (fun ω => density s ω x) r.mass,(integral_density s hτ (hY hx)).2,
    hn,mul_one]

variable {ζ : ℝ} (hs : SectorMixture r.wave) (hz : 4*ζ+1/R ≤ 1)

include hs hz in
theorem price_at (Y : Region d L) (ω : ReadPair I J τ P P' ι ι') :
    priceAt s r R ζ ς kc Y ω =
      hops (nearSurfaceBonds d L I Y (4*ζ*R)) (G.wave ω) +
      hops (boundaryBondsIn d L I Y) (G.wave ω) +
      countAt s r (crudeLayer d I Y (5*ζ*R)) ω / R^2 := by
  rw [priceAt,localQ,localStrip,mul_add,mul_add,← mul_div_assoc]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e he => (old_near G ω hs hz he).symm
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e he => (old_crossing G ω (Finset.mem_filter.mp he).1).symm
  · rw [Finset.mul_sum]
    refine congrArg (· / R^2) (Finset.sum_congr rfl fun x _ => ?_)
    rw [vacancy_eq,mul_comm]

def physicalQ (R ζ : ℝ) (I Y : Region d L)
    (f : TJConf (Sites d L) → EuclideanSpace ℂ κ) (old : Output d L) :=
  hops (nearSurfaceBonds d L I Y (4*ζ*R)) old +
    hops (boundaryBondsIn d L I Y) old +
    (∑ x ∈ crudeLayer d I Y (5*ζ*R), Exclusion.siteWt f x) / R^2

variable {old : Output d L}
    (ho : Resolves (Gluing.productMeasure I J τ P P' ι ι') G.wave old)

include hs hz ho in
/-- On the product read space the exact Section 11 price is integrable and
its integral consists of two physical sums and the unfiltered count. -/
theorem price_int (hτ : 0 < τ) (Y : Region d L) :
    let ν := Gluing.productMeasure I J τ P P' ι ι'
    Integrable (priceAt s r R ζ ς kc Y) ν ∧
      (∫ ω, priceAt s r R ζ ς kc Y ω ∂ν) = physicalQ R ζ I Y s.wave old := by
  intro ν
  obtain ⟨hi,hi'⟩ := hops_int ho (nearSurfaceBonds d L I Y (4*ζ*R))
  obtain ⟨hj,hj'⟩ := hops_int ho (boundaryBondsIn d L I Y)
  obtain ⟨hk,hk'⟩ := count_int s r hτ (crudeLayer_subset_compl I Y (5*ζ*R))
  refine ⟨((hi.add hj).add (hk.div_const (R^2))).congr
    (ae_of_all _ fun ω => (price_at G hs hz Y ω).symm),?_⟩
  simp_rw [price_at G hs hz Y]
  have hij : Integrable (fun ω => hops (nearSurfaceBonds d L I Y (4*ζ*R)) (G.wave ω) +
      hops (boundaryBondsIn d L I Y) (G.wave ω)) ν := hi.add hj
  rw [integral_add hij (hk.div_const (R^2)),integral_add hi hj,integral_div,hi',hj',hk']
  rfl

theorem price_cube (s : Side I τ P ι κ) (r : Side J τ P' ι' κ') (hτ : 0 < τ)
    (R ζ ς : ℝ) (kc q : ℕ) (z : Sites d L) :
    (∫ ω, priceAt s r R ζ ς kc (cube q z) ω ∂Gluing.productMeasure I J τ P P' ι ι') =
      qCube s R ζ ς kc q z := by
  have := readMeasure_sigma I τ P ι
  have := readMeasure_sigma J τ P' ι'
  unfold Gluing.productMeasure priceAt qCube
  simp_rw [mul_comm (r.mass _)]
  rw [integral_prod_mul (localQ s R ζ ς kc (cube q z)) r.mass,(r.normal hτ).2,mul_one]

include hs hz ho in
theorem qCube_eq (hτ : 0 < τ) (q : ℕ) (z : Sites d L) :
    qCube s R ζ ς kc q z = physicalQ R ζ I (cube q z) s.wave old :=
  (price_cube s r hτ R ζ ς kc q z).symm.trans (price_int G hs hz ho hτ _).2

end WeakExchange.JointHotCut
