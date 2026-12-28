-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointSlater
public import WeakExchange.JointStateWeights
public import WeakExchange.RegionExchange
public import HubbardDoping.Main.Bridge
public import HubbardCoexistence.Phys.PinnedLocal.Register
import Mathlib

/-!
# Fermionic reduced states, finite-matrix purification, and the fixed-label joint state

This module builds the core projected `t-J` state constructions and exact finite-matrix
identities underlying Lemma 13.1:

1. Real parts of the fermionic reduced density matrices `reducedDensity Y f` and `SameReducedState Y f₁ f₂`,
   with exact preservation of `nsq`, `occupation`, `singlets`, `kinetic`, `localGrand`,
   and `surfaceEnergy` on every subregion `Z ⊆ Y`.
2. Finite-matrix purification `purifyFamily` over arbitrary measure spaces `(Ω, μ)` via
   spectral square-root factorization of the correlation matrix on `TJConf V`, yielding
   exact integral linearity of all real quadratic forms and local observables.
3. Three-region partition `(I, I', layer I I')`, the three-channel layer contraction and
   defect isometry `layerDefectIso`, and the fixed-label joint wave `jointWaveFixed`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace JointState

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (holeVec mkConf holes_mkConf mkConf_holes getD_mkConf holeVec_eq sum_conf bond_eq)
open HubbardDoping.Body (amp Dummy)
open HubbardDoping.Spin (Cfg swapCfg sqn ip)
open HubbardTexture (sq2)
open MeasureTheory
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

local instance instDecidableEqSites {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

/-! ## Section 1: Pair gauges, fermionic reduced density matrices, and `SameReducedState` -/

section PairGaugeAndReducedState

/-- Canonical diagonal `±1` pair gauge on hole sets transforming `s` into `s'`. -/
def pairGauge {V : Type*} [DecidableEq V] (s s' : SignRule V) : Finset V → ℝ :=
  (exists_pairGauge (fun k l => s.sgn k l * s'.sgn k l)
    (fun a b hab => by rw [s.anti a b hab, s'.anti a b hab]; ring)
    (fun a b => by
      linear_combination (s'.sgn a b * s'.sgn a b) * s.sq_one a b + s'.sq_one a b)).choose

lemma pairGauge_sq {V : Type*} [DecidableEq V] (s s' : SignRule V) (X : Finset V) :
    pairGauge s s' X * pairGauge s s' X = 1 :=
  (exists_pairGauge (fun k l => s.sgn k l * s'.sgn k l)
    (fun a b hab => by rw [s.anti a b hab, s'.anti a b hab]; ring)
    (fun a b => by
      linear_combination (s'.sgn a b * s'.sgn a b) * s.sq_one a b + s'.sq_one a b)).choose_spec.1 X

lemma pairGauge_insert {V : Type*} [DecidableEq V] (s s' : SignRule V)
    {a : V} {X : Finset V} (ha : a ∉ X) :
    pairGauge s s' (insert a X) =
      pairGauge s s' X * ∏ k ∈ X, s.sgn k a * s'.sgn k a :=
  (exists_pairGauge (fun k l => s.sgn k l * s'.sgn k l)
    (fun a b hab => by rw [s.anti a b hab, s'.anti a b hab]; ring)
    (fun a b => by
      linear_combination (s'.sgn a b * s'.sgn a b) * s.sq_one a b + s'.sq_one a b)).choose_spec.2
    a X ha

lemma pairGauge_hopAmp {V : Type*} [DecidableEq V] (s s' : SignRule V)
    {a b : V} {X : Finset V} (hb : b ∈ X) (ha : a ∉ X) :
    hopAmp s' a b X =
      pairGauge s s' (hopTo a b X) * pairGauge s s' X * hopAmp s a b X := by
  have h1 : pairGauge s s' (hopTo a b X) =
      pairGauge s s' (X.erase b) * ∏ k ∈ X.erase b, s.sgn k a * s'.sgn k a :=
    pairGauge_insert s s' fun h => ha (Finset.mem_of_mem_erase h)
  have h2 : pairGauge s s' X =
      pairGauge s s' (X.erase b) * ∏ k ∈ X.erase b, s.sgn k b * s'.sgn k b := by
    rw [← pairGauge_insert s s' (Finset.notMem_erase _ _), Finset.insert_erase hb]
  have h3 : (∏ k ∈ X.erase b, s.sgn k a * s'.sgn k a) *
      (∏ k ∈ X.erase b, s.sgn k b * s'.sgn k b) * hopAmp s a b X = hopAmp s' a b X := by
    unfold hopAmp
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    linear_combination (s'.sgn k a * s'.sgn k b * (s.sgn k b * s.sgn k b)) * s.sq_one k a +
      (s'.sgn k a * s'.sgn k b) * s.sq_one k b
  rw [h1, h2]
  linear_combination (-hopAmp s' a b X) * pairGauge_sq s s' (X.erase b) -
    (pairGauge s s' (X.erase b) * pairGauge s s' (X.erase b)) * h3

lemma pairGauge_holeSign {V : Type*} [Fintype V] [DecidableEq V] (s s' : SignRule V)
    {x y : V} {η : TJConf V} (hx : η x = none) (hy : η y ≠ none) :
    holeSign s' x y η =
      pairGauge s s' (holes (swapAt x y η)) * pairGauge s s' (holes η) * holeSign s x y η := by
  have hx' : x ∈ holes η := by simp [holes, hx]
  have hy' : y ∉ holes η := by simp [holes, hy]
  have hsw : holes (swapAt x y η) = hopTo y x (holes η) := by
    ext z
    simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and, hopTo,
      Finset.mem_insert, Finset.mem_erase]
    have hxy : x ≠ y := fun h => hy (h ▸ hx)
    by_cases hzx : z = x
    · subst hzx
      simp [Crossover.swapAt_fst, hy, hxy]
    · by_cases hzy : z = y
      · subst hzy
        simp [Crossover.swapAt_snd, hx]
      · simp [Crossover.swapAt_of_ne hzx hzy, hzy, hzx]
  have heq : ∀ t : SignRule V, holeSign t x y η = hopAmp t y x (holes η) := by
    intro t
    unfold holeSign hopAmp
    exact Finset.prod_congr rfl fun z _ => mul_comm _ _
  rw [heq s', heq s, hsw]
  exact pairGauge_hopAmp s s' hx' hy'

/-- Action of `pairGauge s s'` on hole amplitudes `amp`. -/
lemma amp_pairGauge {V : Type} [DecidableEq V] (s s' : SignRule V)
    (F : Finset V → Cfg V → ℂ) (Y : Finset V) (a : V) (σ : Cfg V) :
    amp s'.sgn (fun X τ => (pairGauge s s' X : ℂ) * F X τ) Y a σ =
      (pairGauge s s' Y : ℂ) * amp s.sgn F Y a σ := by
  unfold amp
  by_cases ha : a ∈ Y
  · simp [ha]
  · simp only [ite_eq_right ha, Pi.smul_apply, smul_eq_mul]
    rw [pairGauge_insert s s' ha]
    have hprod : (∏ z ∈ Y, s'.sgn z a) * (∏ k ∈ Y, s.sgn k a * s'.sgn k a) =
        ∏ z ∈ Y, s.sgn z a := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun z _ => ?_
      linear_combination (s.sgn z a) * s'.sq_one z a
    have hprodC : ((∏ z ∈ Y, s'.sgn z a : ℝ) : ℂ) *
        ((∏ k ∈ Y, s.sgn k a * s'.sgn k a : ℝ) : ℂ) =
        ((∏ z ∈ Y, s.sgn z a : ℝ) : ℂ) := by
      exact_mod_cast hprod
    push_cast at hprodC ⊢
    linear_combination ((pairGauge s s' Y : ℂ) * F (insert a Y) σ) * hprodC

/-- Gauge invariance of `ordCost` under `pairGauge s s'`. -/
lemma ordCost_pairGauge {V : Type*} [Fintype V] [DecidableEq V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (s s' : SignRule V) (x y : V) (f : TJConf V → H) :
    ordCost s x y (fun η => pairGauge s' s (holes η) • f η) = ordCost s' x y f := by
  unfold ordCost
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases hx : η x = none
  · rw [ite_eq_left hx, ite_eq_left hx]
    by_cases hy : η y = none
    · rw [ite_eq_left hy, ite_eq_left hy, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, sq, pairGauge_sq, one_mul]
    · rw [ite_eq_right hy, ite_eq_right hy]
      congr 1
      let g₁ := pairGauge s' s (holes (swapAt x y η))
      let g₀ := pairGauge s' s (holes η)
      have hg₁ : g₁ * g₁ = 1 := pairGauge_sq s' s _
      have hg₀ : g₀ * g₀ = 1 := pairGauge_sq s' s _
      have hhs : holeSign s x y η * g₀ = g₁ * holeSign s' x y η := by
        have h := pairGauge_holeSign s' s hx hy
        change holeSign s x y η = g₁ * g₀ * holeSign s' x y η at h
        rw [h]
        linear_combination (g₁ * holeSign s' x y η) * hg₀
      have hvec : g₁ • f (swapAt x y η) - holeSign s x y η • (g₀ • f η) =
          g₁ • (f (swapAt x y η) - holeSign s' x y η • f η) := by
        rw [smul_smul, hhs, ← smul_smul, smul_sub]
      change ‖g₁ • f (swapAt x y η) - holeSign s x y η • (g₀ • f η)‖ ^ 2 = _
      rw [hvec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sq, hg₁, one_mul]
  · rw [ite_eq_right hx, ite_eq_right hx]

/-- Site partition equivalence `↥Y ⊕ ↥Yᶜ ≃ V` attached to a region `Y : Finset V`. -/
def regionEquiv {V : Type*} [Fintype V] [DecidableEq V] (Y : Finset V) : ↥Y ⊕ ↥Yᶜ ≃ V where
  toFun s :=
    match s with
    | Sum.inl a => a.1
    | Sum.inr b => b.1
  invFun x :=
    if hx : x ∈ Y then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
  left_inv s := by
    rcases s with ⟨x, hx⟩ | ⟨x, hx⟩
    · simp [hx]
    · simp [Finset.mem_compl.mp hx]
  right_inv x := by
    by_cases hx : x ∈ Y <;> simp [hx]

@[simp] lemma regionEquiv_inl {V : Type*} [Fintype V] [DecidableEq V] (Y : Finset V) (a : ↥Y) :
    regionEquiv Y (Sum.inl a) = a.1 := rfl

@[simp] lemma regionEquiv_inr {V : Type*} [Fintype V] [DecidableEq V] (Y : Finset V) (b : ↥Yᶜ) :
    regionEquiv Y (Sum.inr b) = b.1 := rfl

@[simp] lemma joinT_regionEquiv_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    (Y : Finset V) (η₁ : TJConf ↥Y) (η₂ : TJConf ↥Yᶜ) {x : V} (hx : x ∈ Y) :
    Tensor.joinT (regionEquiv Y) η₁ η₂ x = η₁ ⟨x, hx⟩ :=
  Tensor.joinT_inl (regionEquiv Y) η₁ η₂ ⟨x, hx⟩

/-- Glued sign rule placing `Y` before `Yᶜ` with `stdSign` inside each part. -/
def regionGlueSign {V : Type*} [Fintype V] [DecidableEq V] (Y : Finset V) : SignRule V :=
  Tensor.glue (regionEquiv Y) (stdSign ↥Y) (stdSign ↥Yᶜ)

/-- Canonical `±1` vacancy gauge transforming `stdSign V` into `regionGlueSign Y`. -/
def regionGauge {V : Type*} [Fintype V] [DecidableEq V] (Y : Finset V) (η : TJConf V) : ℝ :=
  pairGauge (stdSign V) (regionGlueSign Y) (holes η)

lemma regionGauge_sq {V : Type*} [Fintype V] [DecidableEq V] (Y : Finset V) (η : TJConf V) :
    regionGauge Y η * regionGauge Y η = 1 :=
  pairGauge_sq _ _ _

lemma regionGauge_holes {V : Type*} [Fintype V] [DecidableEq V] (Y : Finset V)
    {η η' : TJConf V} (h : holes η = holes η') :
    regionGauge Y η = regionGauge Y η' :=
  congrArg (pairGauge (stdSign V) (regionGlueSign Y)) h

lemma regionGauge_holeSign {V : Type*} [Fintype V] [DecidableEq V] (Y : Finset V)
    {x y : V} {η : TJConf V} (hx : η x = none) (hy : η y ≠ none) :
    holeSign (regionGlueSign Y) x y η =
      regionGauge Y (swapAt x y η) * regionGauge Y η * holeSign (stdSign V) x y η :=
  pairGauge_holeSign (stdSign V) (regionGlueSign Y) hx hy

/-- Real part of the fermionic reduced density matrix of a wave `f : TJConf V → H` on `Y`,
tracing out `Yᶜ` in the glued vacancy gauge `regionGauge Y`. -/
def reducedDensity {V : Type*} [Fintype V] [DecidableEq V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Y : Finset V) (f : TJConf V → H) (η₁ η₁' : TJConf ↥Y) : ℝ :=
  ∑ η₂ : TJConf ↥Yᶜ,
    regionGauge Y (Tensor.joinT (regionEquiv Y) η₁ η₂) *
      regionGauge Y (Tensor.joinT (regionEquiv Y) η₁' η₂) *
      ⟪f (Tensor.joinT (regionEquiv Y) η₁ η₂),
        f (Tensor.joinT (regionEquiv Y) η₁' η₂)⟫_ℝ

/-- Equality of the real parts of fermionic reduced matrices on `Y` between waves `f₁` and `f₂` (possibly valued
in different Hilbert spaces `H₁` and `H₂`). -/
def SameReducedState {V : Type*} [Fintype V] [DecidableEq V]
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (Y : Finset V) (f₁ : TJConf V → H₁) (f₂ : TJConf V → H₂) : Prop :=
  reducedDensity Y f₁ = reducedDensity Y f₂

lemma reducedDensity_diag {V : Type*} [Fintype V] [DecidableEq V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Y : Finset V) (f : TJConf V → H) (η₁ : TJConf ↥Y) :
    reducedDensity Y f η₁ η₁ =
      ∑ η₂ : TJConf ↥Yᶜ, ‖f (Tensor.joinT (regionEquiv Y) η₁ η₂)‖ ^ 2 := by
  unfold reducedDensity
  refine Finset.sum_congr rfl fun η₂ _ => ?_
  rw [regionGauge_sq, one_mul, real_inner_self_eq_norm_sq]

lemma nsq_eq_sum_reducedDensity {V : Type*} [Fintype V] [DecidableEq V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Y : Finset V) (f : TJConf V → H) :
    nsq f = ∑ η₁ : TJConf ↥Y, reducedDensity Y f η₁ η₁ := by
  unfold nsq
  rw [Pinned.sum_joinT (regionEquiv Y)]
  exact Finset.sum_congr rfl fun η₁ _ => (reducedDensity_diag Y f η₁).symm

lemma SameReducedState.symm {V : Type*} [Fintype V] [DecidableEq V]
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {Y : Finset V} {f₁ : TJConf V → H₁} {f₂ : TJConf V → H₂}
    (h : SameReducedState Y f₁ f₂) : SameReducedState Y f₂ f₁ :=
  Eq.symm h

lemma SameReducedState.nsq_eq {V : Type*} [Fintype V] [DecidableEq V]
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {Y : Finset V} {f₁ : TJConf V → H₁} {f₂ : TJConf V → H₂}
    (h : SameReducedState Y f₁ f₂) : nsq f₁ = nsq f₂ := by
  rw [nsq_eq_sum_reducedDensity Y f₁, nsq_eq_sum_reducedDensity Y f₂, h]

lemma occupation_eq_of_subset_reducedDensity {d : Dim} {L : ℕ} [NeZero L]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Y Z : Region d L} (hZY : Z ⊆ Y) (f : TJConf (Sites d L) → H) :
    occupation d Z f =
      ∑ η₁ : TJConf ↥Y,
        (((holes η₁).filter fun a : ↥Y => a.1 ∈ Z).card : ℝ) * reducedDensity Y f η₁ η₁ := by
  unfold occupation
  rw [Pinned.sum_joinT (regionEquiv Y)]
  refine Finset.sum_congr rfl fun η₁ _ => ?_
  rw [reducedDensity_diag, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η₂ _ => ?_
  congr 2
  have himg : ((holes η₁).filter fun a : ↥Y => a.1 ∈ Z).image Subtype.val =
      holes (Tensor.joinT (regionEquiv Y) η₁ η₂) ∩ Z := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter, holes]
    constructor
    · rintro ⟨a, ⟨ha, haZ⟩, rfl⟩
      exact ⟨by simpa [joinT_regionEquiv_of_mem Y η₁ η₂ a.2] using ha, haZ⟩
    · rintro ⟨hx, hxZ⟩
      refine ⟨⟨x, hZY hxZ⟩, ⟨?_, hxZ⟩, rfl⟩
      simpa [joinT_regionEquiv_of_mem Y η₁ η₂ (hZY hxZ)] using hx
  rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]

lemma SameReducedState.occupation_eq {d : Dim} {L : ℕ} [NeZero L]
    {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {Y Z : Region d L} {f₁ : TJConf (Sites d L) → H₁} {f₂ : TJConf (Sites d L) → H₂}
    (h : SameReducedState Y f₁ f₂) (hZY : Z ⊆ Y) :
    occupation d Z f₁ = occupation d Z f₂ := by
  rw [occupation_eq_of_subset_reducedDensity hZY f₁,
    occupation_eq_of_subset_reducedDensity hZY f₂, h]

lemma qf_singletMat_eq_reducedDensity {V : Type*} [Fintype V] [DecidableEq V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Y : Finset V} {x y : V} (hx : x ∈ Y) (hy : y ∈ Y) (f : TJConf V → H) :
    qf (singletMat x y) f =
      ∑ η₁ : TJConf ↥Y,
        if η₁ ⟨x, hx⟩ ≠ none ∧ η₁ ⟨y, hy⟩ ≠ none then
          (reducedDensity Y f (swapAt ⟨x, hx⟩ ⟨y, hy⟩ η₁) (swapAt ⟨x, hx⟩ ⟨y, hy⟩ η₁) +
            reducedDensity Y f η₁ η₁ -
            2 * reducedDensity Y f (swapAt ⟨x, hx⟩ ⟨y, hy⟩ η₁) η₁) / 4
        else 0 := by
  let e := regionEquiv Y
  let x' : ↥Y := ⟨x, hx⟩
  let y' : ↥Y := ⟨y, hy⟩
  rw [Crossover.qf_singletMat]
  unfold Crossover.sngl
  rw [Pinned.sum_joinT e]
  refine Finset.sum_congr rfl fun η₁ _ => ?_
  have hx_eq : ∀ η₂, Tensor.joinT e η₁ η₂ x = η₁ x' := fun η₂ => Tensor.joinT_inl e η₁ η₂ x'
  have hy_eq : ∀ η₂, Tensor.joinT e η₁ η₂ y = η₁ y' := fun η₂ => Tensor.joinT_inl e η₁ η₂ y'
  by_cases hocc : η₁ x' ≠ none ∧ η₁ y' ≠ none
  · rw [ite_eq_left hocc]
    rw [reducedDensity_diag, reducedDensity_diag, reducedDensity, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun η₂ _ => ?_
    have hocc' : Tensor.joinT e η₁ η₂ x ≠ none ∧ Tensor.joinT e η₁ η₂ y ≠ none := by
      rwa [hx_eq η₂, hy_eq η₂]
    rw [ite_eq_left hocc']
    have hsw : swapAt x y (Tensor.joinT e η₁ η₂) = Tensor.joinT e (swapAt x' y' η₁) η₂ :=
      Tensor.swapAt_left e x' y' η₁ η₂
    have hholes : holes (swapAt x y (Tensor.joinT e η₁ η₂)) = holes (Tensor.joinT e η₁ η₂) :=
      Crossover.holes_swapAt hocc'.1 hocc'.2
    have hgauge : regionGauge Y (Tensor.joinT e (swapAt x' y' η₁) η₂) =
        regionGauge Y (Tensor.joinT e η₁ η₂) := by
      rw [← hsw]
      exact regionGauge_holes Y hholes
    rw [hsw, norm_sub_sq_real, hgauge, regionGauge_sq, one_mul]
    ring
  · rw [ite_eq_right hocc]
    refine Finset.sum_eq_zero fun η₂ _ => ?_
    have hocc' : ¬(Tensor.joinT e η₁ η₂ x ≠ none ∧ Tensor.joinT e η₁ η₂ y ≠ none) := by
      rwa [hx_eq η₂, hy_eq η₂]
    exact ite_eq_right hocc'

lemma SameReducedState.qf_singletMat_eq {V : Type*} [Fintype V] [DecidableEq V]
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {Y : Finset V} {f₁ : TJConf V → H₁} {f₂ : TJConf V → H₂}
    (h : SameReducedState Y f₁ f₂) {x y : V} (hx : x ∈ Y) (hy : y ∈ Y) :
    qf (singletMat x y) f₁ = qf (singletMat x y) f₂ := by
  rw [qf_singletMat_eq_reducedDensity hx hy f₁, qf_singletMat_eq_reducedDensity hx hy f₂, h]

lemma SameReducedState.singlets_eq {d : Dim} {L : ℕ} [NeZero L]
    {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {Y Z : Region d L} {f₁ : TJConf (Sites d L) → H₁} {f₂ : TJConf (Sites d L) → H₂}
    (h : SameReducedState Y f₁ f₂) (hZY : Z ⊆ Y) :
    singlets d Z f₁ = singlets d Z f₂ := by
  unfold singlets
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  have hmem := (Finset.mem_product.mp (Finset.mem_filter.mp he).1)
  exact h.qf_singletMat_eq (hZY hmem.1) (hZY hmem.2)

lemma ordCost_eq_reducedDensity {V : Type*} [Fintype V] [DecidableEq V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Y : Finset V} {x y : V} (hx : x ∈ Y) (hy : y ∈ Y) (f : TJConf V → H) :
    ordCost (stdSign V) x y f =
      ∑ η₁ : TJConf ↥Y,
        if η₁ ⟨x, hx⟩ = none then
          if η₁ ⟨y, hy⟩ = none then reducedDensity Y f η₁ η₁
          else (1 / 2) *
            (reducedDensity Y f (swapAt ⟨x, hx⟩ ⟨y, hy⟩ η₁) (swapAt ⟨x, hx⟩ ⟨y, hy⟩ η₁) +
              reducedDensity Y f η₁ η₁ -
              2 * holeSign (stdSign ↥Y) ⟨x, hx⟩ ⟨y, hy⟩ η₁ *
                reducedDensity Y f (swapAt ⟨x, hx⟩ ⟨y, hy⟩ η₁) η₁)
        else 0 := by
  let e := regionEquiv Y
  let x' : ↥Y := ⟨x, hx⟩
  let y' : ↥Y := ⟨y, hy⟩
  unfold ordCost
  rw [Pinned.sum_joinT e]
  refine Finset.sum_congr rfl fun η₁ _ => ?_
  by_cases hx1 : η₁ x' = none
  · rw [ite_eq_left hx1]
    by_cases hy1 : η₁ y' = none
    · rw [ite_eq_left hy1, reducedDensity_diag]
      refine Finset.sum_congr rfl fun η₂ _ => ?_
      have hx2 : Tensor.joinT e η₁ η₂ x = none := (Tensor.joinT_inl e η₁ η₂ x').trans hx1
      have hy2 : Tensor.joinT e η₁ η₂ y = none := (Tensor.joinT_inl e η₁ η₂ y').trans hy1
      rw [ite_eq_left hx2, ite_eq_left hy2]
    · rw [ite_eq_right hy1, reducedDensity_diag, reducedDensity_diag, reducedDensity,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun η₂ _ => ?_
      let η := Tensor.joinT e η₁ η₂
      have hx2 : η x = none := (Tensor.joinT_inl e η₁ η₂ x').trans hx1
      have hy2 : η y ≠ none := fun h => hy1 ((Tensor.joinT_inl e η₁ η₂ y').symm.trans h)
      rw [ite_eq_left hx2, ite_eq_right hy2]
      congr 1
      have hsw : swapAt x y η = Tensor.joinT e (swapAt x' y' η₁) η₂ :=
        Tensor.swapAt_left e x' y' η₁ η₂
      have hhs_glue : holeSign (regionGlueSign Y) x y η =
          holeSign (stdSign ↥Y) x' y' η₁ :=
        Tensor.holeSign_left e (stdSign ↥Y) (stdSign ↥Yᶜ) x' y' η₁ η₂
      have hhs_std : holeSign (stdSign V) x y η =
          regionGauge Y (swapAt x y η) * regionGauge Y η *
            holeSign (stdSign ↥Y) x' y' η₁ := by
        have h := regionGauge_holeSign Y hx2 hy2
        rw [hhs_glue] at h
        calc holeSign (stdSign V) x y η
            = (regionGauge Y (swapAt x y η) * regionGauge Y (swapAt x y η)) *
                (regionGauge Y η * regionGauge Y η) * holeSign (stdSign V) x y η := by
              rw [regionGauge_sq, regionGauge_sq, one_mul, one_mul]
          _ = regionGauge Y (swapAt x y η) * regionGauge Y η *
                (regionGauge Y (swapAt x y η) * regionGauge Y η * holeSign (stdSign V) x y η) := by
              ring
          _ = regionGauge Y (swapAt x y η) * regionGauge Y η *
                holeSign (stdSign ↥Y) x' y' η₁ := by
              rw [← h]
      have hs1_sq : holeSign (stdSign ↥Y) x' y' η₁ * holeSign (stdSign ↥Y) x' y' η₁ = 1 :=
        prod_mul_self_eq_one _ _ fun z => by
          linear_combination ((stdSign ↥Y).sgn z y' * (stdSign ↥Y).sgn z y') *
            (stdSign ↥Y).sq_one z x' + (stdSign ↥Y).sq_one z y'
      have hc_sq : (holeSign (stdSign V) x y η) ^ 2 = 1 := by
        rw [hhs_std]
        linear_combination
          ((regionGauge Y η * regionGauge Y η) *
            (holeSign (stdSign ↥Y) x' y' η₁ * holeSign (stdSign ↥Y) x' y' η₁)) *
            regionGauge_sq Y (swapAt x y η) +
          (holeSign (stdSign ↥Y) x' y' η₁ * holeSign (stdSign ↥Y) x' y' η₁) *
            regionGauge_sq Y η + hs1_sq
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, hc_sq, one_mul]
      dsimp only [η] at hsw hhs_std ⊢
      rw [hhs_std, hsw]
      ring
  · rw [ite_eq_right hx1]
    refine Finset.sum_eq_zero fun η₂ _ => ?_
    have hx2 : Tensor.joinT e η₁ η₂ x ≠ none := fun h => hx1 ((Tensor.joinT_inl e η₁ η₂ x').symm.trans h)
    exact ite_eq_right hx2

lemma SameReducedState.ordCost_eq {V : Type*} [Fintype V] [DecidableEq V]
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {Y : Finset V} {f₁ : TJConf V → H₁} {f₂ : TJConf V → H₂}
    (h : SameReducedState Y f₁ f₂) {x y : V} (hx : x ∈ Y) (hy : y ∈ Y) :
    ordCost (stdSign V) x y f₁ = ordCost (stdSign V) x y f₂ := by
  rw [ordCost_eq_reducedDensity hx hy f₁, ordCost_eq_reducedDensity hx hy f₂, h]

lemma SameReducedState.kinetic_eq {d : Dim} {L : ℕ} [NeZero L]
    {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {Y Z : Region d L} {f₁ : TJConf (Sites d L) → H₁} {f₂ : TJConf (Sites d L) → H₂}
    (h : SameReducedState Y f₁ f₂) (hZY : Z ⊆ Y) :
    kinetic d Z f₁ = kinetic d Z f₂ := by
  unfold kinetic
  refine Finset.sum_congr rfl fun e he => ?_
  have hmem := Finset.mem_product.mp (Finset.mem_filter.mp he).1
  exact h.ordCost_eq (hZY hmem.1) (hZY hmem.2)

lemma SameReducedState.localGrand_eq {d : Dim} {L : ℕ} [NeZero L]
    {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (R m : ℝ) {Y Z : Region d L}
    {f₁ : TJConf (Sites d L) → H₁} {f₂ : TJConf (Sites d L) → H₂}
    (h : SameReducedState Y f₁ f₂) (hZY : Z ⊆ Y) :
    localGrand d R m Z f₁ = localGrand d R m Z f₂ := by
  unfold localGrand
  rw [h.kinetic_eq hZY, h.nsq_eq, h.singlets_eq hZY, h.occupation_eq hZY]

lemma SameReducedState.surfaceEnergy_eq {d : Dim} {L : ℕ} [NeZero L]
    {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (R m : ℝ) {Y Z : Region d L}
    {f₁ : TJConf (Sites d L) → H₁} {f₂ : TJConf (Sites d L) → H₂}
    (h : SameReducedState Y f₁ f₂) (hZY : Z ⊆ Y) :
    surfaceEnergy d R m Z f₁ = surfaceEnergy d R m Z f₂ := by
  unfold surfaceEnergy
  rw [h.kinetic_eq hZY, h.occupation_eq hZY, h.nsq_eq, h.singlets_eq hZY]

end PairGaugeAndReducedState

/-! ## Section 2: Finite-matrix purification over arbitrary measure spaces (`purifyFamily`) -/

section Purification

lemma euclid_inner_real_eq_re {κ : Type*} [Fintype κ] (u v : EuclideanSpace ℂ κ) :
    ⟪u, v⟫_ℝ = (⟪u, v⟫_ℂ).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.inner, RCLike.inner_apply]

lemma ordCost_euclid {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ]
    (s : SignRule V) (x y : V) (Ξ : TJConf V → EuclideanSpace ℂ κ) :
    ordCost s x y Ξ = ∑ i : κ, ordCost s x y (fun η => Ξ η i) := by
  unfold ordCost
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases hx : η x = none
  · rw [ite_eq_left hx]
    by_cases hy : η y = none
    · rw [ite_eq_left hy, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ite_eq_left hx, ite_eq_left hy]
    · rw [ite_eq_right hy, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ite_eq_left hx, ite_eq_right hy]
      rfl
  · rw [ite_eq_right hx]
    exact (Finset.sum_eq_zero fun _ _ => ite_eq_right hx).symm

/-- Finite correlation matrix `M(η', η) = ∫ ω, ⟪F ω η, F ω η'⟫_ℂ ∂μ` of a measurable family
of `EuclideanSpace ℂ κ₀`-valued waves. -/
def corrMat {C κ₀ : Type*} [Fintype κ₀] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Ω → C → EuclideanSpace ℂ κ₀) : Matrix C C ℂ :=
  Matrix.of fun η' η => ∫ ω, ⟪F ω η, F ω η'⟫_ℂ ∂μ

lemma corrMat_posSemidef {C κ₀ : Type*} [Fintype C] [Fintype κ₀]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → C → EuclideanSpace ℂ κ₀)
    (hInt : ∀ η η' : C, Integrable (fun ω => ⟪F ω η, F ω η'⟫_ℂ) μ) :
    (corrMat μ F).PosSemidef := by
  refine ⟨?_, ?_⟩
  · ext η' η
    simp only [corrMat, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def]
    rw [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    exact inner_conj_symm (F ω η) (F ω η')
  · intro x
    have hfinsupp : (x.sum fun η' xi => x.sum fun η xj =>
          star xi * corrMat μ F η' η * xj) =
        ∑ η' : C, ∑ η : C, conj (x η') * x η * ∫ ω, ⟪F ω η, F ω η'⟫_ℂ ∂μ := by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      refine Finset.sum_congr rfl fun η' _ => ?_
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      refine Finset.sum_congr rfl fun η _ => ?_
      simp only [corrMat, Matrix.of_apply, RCLike.star_def]
      ring
    rw [hfinsupp]
    have hpull : (∑ η' : C, ∑ η : C, conj (x η') * x η * ∫ ω, ⟪F ω η, F ω η'⟫_ℂ ∂μ) =
        ∫ ω, (∑ η' : C, ∑ η : C, conj (x η') * x η * ⟪F ω η, F ω η'⟫_ℂ) ∂μ := by
      have h1 : ∀ η' : C,
          (∑ η : C, conj (x η') * x η * ∫ ω, ⟪F ω η, F ω η'⟫_ℂ ∂μ) =
            ∫ ω, (∑ η : C, conj (x η') * x η * ⟪F ω η, F ω η'⟫_ℂ) ∂μ := by
        intro η'
        rw [integral_finsetSum _ (fun η _ => (hInt η η').const_mul _)]
        exact Finset.sum_congr rfl fun η _ => (integral_const_mul _ _).symm
      simp_rw [h1]
      exact (integral_finsetSum _ fun η' _ =>
        integrable_finsetSum _ fun η _ => (hInt η η').const_mul _).symm
    rw [hpull]
    have hint_sum : Integrable
        (fun ω => ∑ η' : C, ∑ η : C, conj (x η') * x η * ⟪F ω η, F ω η'⟫_ℂ) μ :=
      integrable_finsetSum _ fun η' _ =>
        integrable_finsetSum _ fun η _ => (hInt η η').const_mul _
    have hnorm_eq : ∀ ω : Ω,
        (∑ η' : C, ∑ η : C, conj (x η') * x η * ⟪F ω η, F ω η'⟫_ℂ) =
          ((‖∑ η : C, conj (x η) • F ω η‖ ^ 2 : ℝ) : ℂ) := by
      intro ω
      have hcomb : ⟪∑ η : C, conj (x η) • F ω η, ∑ η' : C, conj (x η') • F ω η'⟫_ℂ =
          ∑ η' : C, ∑ η : C, conj (x η') * x η * ⟪F ω η, F ω η'⟫_ℂ := by
        rw [sum_inner]
        simp_rw [inner_smul_left, inner_sum, inner_smul_right, Complex.conj_conj,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun η' _ => Finset.sum_congr rfl fun η _ => by ring
      rw [← hcomb, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
      exact (Complex.ofReal_pow _ 2).symm
    have hint_norm : Integrable
        (fun ω => ((‖∑ η : C, conj (x η) • F ω η‖ ^ 2 : ℝ) : ℂ)) μ :=
      hint_sum.congr (ae_of_all _ hnorm_eq)
    simp_rw [hnorm_eq]
    rw [Complex.nonneg_iff]
    refine ⟨?_, ?_⟩
    · have hre := (Complex.reCLM.integral_comp_comm hint_norm).symm
      dsimp only [Function.comp_def, Complex.reCLM_apply] at hre
      simp only [Complex.ofReal_re] at hre
      rw [hre]
      exact integral_nonneg fun _ => sq_nonneg _
    · have him := (Complex.imCLM.integral_comp_comm hint_norm).symm
      dsimp only [Function.comp_def, Complex.imCLM_apply] at him
      simp only [Complex.ofReal_im, integral_zero] at him
      exact him.symm

/-- **Finite-matrix purification**: compresses any measurable square-integrable family
`F : Ω → C → EuclideanSpace ℂ κ₀` over `(Ω, μ)` into a single finite-dimensional wave
`C → EuclideanSpace ℂ C` with identical two-point inner products. -/
def purifyFamily {C κ₀ : Type} [Fintype C] [DecidableEq C] [Fintype κ₀]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → C → EuclideanSpace ℂ κ₀)
    (hInt : ∀ η η' : C, Integrable (fun ω => ⟪F ω η, F ω η'⟫_ℂ) μ) :
    C → EuclideanSpace ℂ C :=
  let B := posSemidefFactor (corrMat_posSemidef μ F hInt)
  fun η => WithLp.toLp 2 (fun ζ : C => B η ζ)

theorem purifyFamily_inner_complex {C κ₀ : Type} [Fintype C] [DecidableEq C] [Fintype κ₀]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → C → EuclideanSpace ℂ κ₀)
    (hInt : ∀ η η' : C, Integrable (fun ω => ⟪F ω η, F ω η'⟫_ℂ) μ)
    (η η' : C) :
    ⟪purifyFamily μ F hInt η, purifyFamily μ F hInt η'⟫_ℂ =
      ∫ ω, ⟪F ω η, F ω η'⟫_ℂ ∂μ := by
  let hM := corrMat_posSemidef μ F hInt
  let B := posSemidefFactor hM
  have hBB := congrFun (congrFun (posSemidefFactor_mul_conjTranspose hM) η') η
  rw [PiLp.inner_apply]
  change (∑ ζ : C, B η' ζ * conj (B η ζ)) = ∫ ω, ⟪F ω η, F ω η'⟫_ℂ ∂μ
  simpa [B, corrMat, Matrix.mul_apply, Matrix.conjTranspose_apply] using hBB

theorem purifyFamily_inner_real {C κ₀ : Type} [Fintype C] [DecidableEq C] [Fintype κ₀]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → C → EuclideanSpace ℂ κ₀)
    (hInt : ∀ η η' : C, Integrable (fun ω => ⟪F ω η, F ω η'⟫_ℂ) μ)
    (η η' : C) :
    ⟪purifyFamily μ F hInt η, purifyFamily μ F hInt η'⟫_ℝ =
      ∫ ω, ⟪F ω η, F ω η'⟫_ℝ ∂μ := by
  rw [euclid_inner_real_eq_re, purifyFamily_inner_complex]
  have hre := RCLike.re_eq_complex_re
  have hint_re : (∫ ω, ⟪F ω η, F ω η'⟫_ℂ ∂μ).re =
      ∫ ω, (⟪F ω η, F ω η'⟫_ℂ).re ∂μ := by
    simpa using (Complex.reCLM.integral_comp_comm (hInt η η')).symm
  rw [hint_re]
  exact integral_congr_ae (ae_of_all _ fun ω => (euclid_inner_real_eq_re _ _).symm)

lemma integrable_inner_real_of_complex {C κ₀ : Type} [Fintype κ₀]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → C → EuclideanSpace ℂ κ₀}
    (hInt : ∀ η η' : C, Integrable (fun ω => ⟪F ω η, F ω η'⟫_ℂ) μ)
    (η η' : C) :
    Integrable (fun ω => ⟪F ω η, F ω η'⟫_ℝ) μ := by
  have h := Complex.reCLM.integrable_comp (hInt η η')
  refine h.congr (ae_of_all _ fun ω => ?_)
  exact (euclid_inner_real_eq_re (F ω η) (F ω η')).symm

lemma purifyFamily_norm_sq {C κ₀ : Type} [Fintype C] [DecidableEq C] [Fintype κ₀]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → C → EuclideanSpace ℂ κ₀)
    (hInt : ∀ η η' : C, Integrable (fun ω => ⟪F ω η, F ω η'⟫_ℂ) μ)
    (η : C) :
    ‖purifyFamily μ F hInt η‖ ^ 2 = ∫ ω, ‖F ω η‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, purifyFamily_inner_real]
  exact integral_congr_ae (ae_of_all _ fun ω => real_inner_self_eq_norm_sq (F ω η))

lemma purifyFamily_nsq {C κ₀ : Type} [Fintype C] [DecidableEq C] [Fintype κ₀]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → C → EuclideanSpace ℂ κ₀)
    (hInt : ∀ η η' : C, Integrable (fun ω => ⟪F ω η, F ω η'⟫_ℂ) μ) :
    nsq (purifyFamily μ F hInt) = ∫ ω, nsq (F ω) ∂μ := by
  unfold nsq
  simp_rw [purifyFamily_norm_sq]
  rw [← integral_finsetSum]
  intro η _
  simpa [real_inner_self_eq_norm_sq] using integrable_inner_real_of_complex hInt η η

lemma purifyFamily_qf {C κ₀ : Type} [Fintype C] [DecidableEq C] [Fintype κ₀]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : C → C → ℝ)
    (F : Ω → C → EuclideanSpace ℂ κ₀)
    (hInt : ∀ η η' : C, Integrable (fun ω => ⟪F ω η, F ω η'⟫_ℂ) μ) :
    qf A (purifyFamily μ F hInt) = ∫ ω, qf A (F ω) ∂μ := by
  unfold qf
  simp_rw [purifyFamily_inner_real, ← integral_const_mul]
  have hinner : ∀ s : C,
      (∑ t : C, ∫ ω, A s t * ⟪F ω s, F ω t⟫_ℝ ∂μ) =
        ∫ ω, (∑ t : C, A s t * ⟪F ω s, F ω t⟫_ℝ) ∂μ := fun s =>
    (integral_finsetSum _ fun t _ =>
      (integrable_inner_real_of_complex hInt s t).const_mul (A s t)).symm
  simp_rw [hinner]
  exact (integral_finsetSum _ fun s _ =>
    integrable_finsetSum _ fun t _ =>
      (integrable_inner_real_of_complex hInt s t).const_mul (A s t)).symm

lemma purifyFamily_reducedDensity {V : Type} [Fintype V] [DecidableEq V]
    {κ₀ : Type} [Fintype κ₀]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : Finset V)
    (F : Ω → TJConf V → EuclideanSpace ℂ κ₀)
    (hInt : ∀ η η' : TJConf V, Integrable (fun ω => ⟪F ω η, F ω η'⟫_ℂ) μ)
    (η₁ η₁' : TJConf ↥Y) :
    reducedDensity Y (purifyFamily μ F hInt) η₁ η₁' =
      ∫ ω, reducedDensity Y (F ω) η₁ η₁' ∂μ := by
  unfold reducedDensity
  simp_rw [purifyFamily_inner_real, ← integral_const_mul]
  exact (integral_finsetSum _ fun η₂ _ =>
    (integrable_inner_real_of_complex hInt _ _).const_mul _).symm

lemma purifyFamily_ordCost {V : Type} [Fintype V] [DecidableEq V]
    {κ₀ : Type} [Fintype κ₀]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : SignRule V) (x y : V)
    (F : Ω → TJConf V → EuclideanSpace ℂ κ₀)
    (hInt : ∀ η η' : TJConf V, Integrable (fun ω => ⟪F ω η, F ω η'⟫_ℂ) μ) :
    ordCost s x y (purifyFamily μ F hInt) =
      ∫ ω, ordCost s x y (F ω) ∂μ := by
  let Ξ := purifyFamily μ F hInt
  have hterm : ∀ η : TJConf V,
      Integrable (fun ω =>
        if η x = none then
          if η y = none then ‖F ω η‖ ^ 2
          else (1 / 2) * ‖F ω (swapAt x y η) - holeSign s x y η • F ω η‖ ^ 2
        else 0) μ ∧
      (if η x = none then
          if η y = none then ‖Ξ η‖ ^ 2
          else (1 / 2) * ‖Ξ (swapAt x y η) - holeSign s x y η • Ξ η‖ ^ 2
        else 0) =
      ∫ ω, (if η x = none then
          if η y = none then ‖F ω η‖ ^ 2
          else (1 / 2) * ‖F ω (swapAt x y η) - holeSign s x y η • F ω η‖ ^ 2
        else 0) ∂μ := by
    intro η
    by_cases hx : η x = none
    · simp only [ite_eq_left hx]
      by_cases hy : η y = none
      · simp only [ite_eq_left hy]
        refine ⟨?_, purifyFamily_norm_sq μ F hInt η⟩
        simpa [real_inner_self_eq_norm_sq] using integrable_inner_real_of_complex hInt η η
      · simp only [ite_eq_right hy]
        let c := holeSign s x y η
        have hexp : ∀ {κ : Type} [Fintype κ] (g : TJConf V → EuclideanSpace ℂ κ),
            (1 / 2 : ℝ) * ‖g (swapAt x y η) - c • g η‖ ^ 2 =
              (1 / 2 : ℝ) * (⟪g (swapAt x y η), g (swapAt x y η)⟫_ℝ -
                2 * c * ⟪g (swapAt x y η), g η⟫_ℝ +
                c ^ 2 * ⟪g η, g η⟫_ℝ) := by
          intro κ _ g
          rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
            mul_pow, sq_abs, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
          ring
        have hi1 := integrable_inner_real_of_complex hInt (swapAt x y η) (swapAt x y η)
        have hi2 := (integrable_inner_real_of_complex hInt (swapAt x y η) η).const_mul (2 * c)
        have hi3 := (integrable_inner_real_of_complex hInt η η).const_mul (c ^ 2)
        refine ⟨((hi1.sub hi2).add hi3).const_mul (1 / 2 : ℝ) |>.congr
          (ae_of_all _ fun ω => (hexp (F ω)).symm), ?_⟩
        rw [hexp Ξ]
        unfold Ξ
        refine Eq.trans ?_ (integral_congr_ae (ae_of_all μ (fun ω => (hexp (F ω)).symm)))
        have hi12 : Integrable (fun ω => ⟪F ω (swapAt x y η), F ω (swapAt x y η)⟫_ℝ -
            2 * c * ⟪F ω (swapAt x y η), F ω η⟫_ℝ) μ := hi1.sub hi2
        rw [integral_const_mul, integral_add hi12 hi3,
          integral_sub hi1 hi2, integral_const_mul, integral_const_mul,
          purifyFamily_inner_real, purifyFamily_inner_real, purifyFamily_inner_real]
    · simp only [ite_eq_right hx]
      exact ⟨integrable_zero _ _ _, (integral_zero Ω ℝ).symm⟩
  unfold ordCost
  change (∑ η : TJConf V, _) = _
  rw [Finset.sum_congr rfl fun η _ => (hterm η).2,
    ← integral_finsetSum _ fun η _ => (hterm η).1]

lemma purifyFamily_kinetic {d : Dim} {L : ℕ} [NeZero L]
    {κ₀ : Type} [Fintype κ₀]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : Region d L)
    (F : Ω → TJConf (Sites d L) → EuclideanSpace ℂ κ₀)
    (hInt : ∀ η η' : TJConf (Sites d L), Integrable (fun ω => ⟪F ω η, F ω η'⟫_ℂ) μ) :
    kinetic d Y (purifyFamily μ F hInt) =
      ∫ ω, kinetic d Y (F ω) ∂μ := by
  unfold kinetic
  simp_rw [purifyFamily_ordCost]
  rw [← integral_finsetSum]
  intro e _
  let ηx := e.1
  let ηy := e.2
  have hterm : ∀ η : TJConf (Sites d L),
      Integrable (fun ω =>
        if η ηx = none then
          if η ηy = none then ‖F ω η‖ ^ 2
          else (1 / 2) * ‖F ω (swapAt ηx ηy η) - holeSign (stdSign _) ηx ηy η • F ω η‖ ^ 2
        else 0) μ := by
    intro η
    by_cases hx : η ηx = none
    · simp only [ite_eq_left hx]
      by_cases hy : η ηy = none
      · simp only [ite_eq_left hy]
        simpa [real_inner_self_eq_norm_sq] using integrable_inner_real_of_complex hInt η η
      · simp only [ite_eq_right hy]
        let c := holeSign (stdSign _) ηx ηy η
        have hi1 := integrable_inner_real_of_complex hInt (swapAt ηx ηy η) (swapAt ηx ηy η)
        have hi2 := (integrable_inner_real_of_complex hInt (swapAt ηx ηy η) η).const_mul (2 * c)
        have hi3 := (integrable_inner_real_of_complex hInt η η).const_mul (c ^ 2)
        refine (((hi1.sub hi2).add hi3).const_mul (1 / 2 : ℝ)).congr (ae_of_all _ fun ω => ?_)
        dsimp only [Pi.add_apply, Pi.sub_apply]
        symm
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        ring
    · simp only [ite_eq_right hx]
      exact integrable_zero _ _ _
  exact integrable_finsetSum _ fun η _ => hterm η

lemma purifyFamily_singlets {d : Dim} {L : ℕ} [NeZero L]
    {κ₀ : Type} [Fintype κ₀]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : Region d L)
    (F : Ω → TJConf (Sites d L) → EuclideanSpace ℂ κ₀)
    (hInt : ∀ η η' : TJConf (Sites d L), Integrable (fun ω => ⟪F ω η, F ω η'⟫_ℂ) μ) :
    singlets d Y (purifyFamily μ F hInt) =
      ∫ ω, singlets d Y (F ω) ∂μ := by
  unfold singlets
  simp_rw [purifyFamily_qf]
  rw [← integral_finsetSum, ← integral_div]
  intro e _
  unfold qf
  exact integrable_finsetSum _ fun s _ =>
    integrable_finsetSum _ fun t _ =>
      (integrable_inner_real_of_complex hInt s t).const_mul _

lemma purifyFamily_occupation {d : Dim} {L : ℕ} [NeZero L]
    {κ₀ : Type} [Fintype κ₀]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : Region d L)
    (F : Ω → TJConf (Sites d L) → EuclideanSpace ℂ κ₀)
    (hInt : ∀ η η' : TJConf (Sites d L), Integrable (fun ω => ⟪F ω η, F ω η'⟫_ℂ) μ) :
    occupation d Y (purifyFamily μ F hInt) =
      ∫ ω, occupation d Y (F ω) ∂μ := by
  unfold occupation
  simp_rw [purifyFamily_norm_sq, ← integral_const_mul]
  rw [← integral_finsetSum]
  intro ξ _
  refine ((integrable_inner_real_of_complex hInt ξ ξ).const_mul
    ((holes ξ ∩ Y).card : ℝ)).congr (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [real_inner_self_eq_norm_sq]

end Purification

/-! ## Section 3: Three-region partition, layer defect isometry, and `jointWaveFixed` -/

section FixedJointConstruction

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Restriction of a configuration `η : TJConf V` to a region `Y : Finset V`. -/
def restrConf {V : Type*} (Y : Finset V) (η : TJConf V) : TJConf ↥Y :=
  fun z => η z.1

/-- Restriction of a hole set `X : Finset V` to `↥Y`. -/
def restrSet {V : Type*} [Fintype V] [DecidableEq V] (Y : Finset V) (X : Finset V) : Finset ↥Y :=
  Finset.univ.filter fun z : ↥Y => z.1 ∈ X

/-- Restriction of a spin configuration `σ : Cfg V` to `↥Y`. -/
def restrCfg {V : Type*} (Y : Finset V) (σ : Cfg V) : Cfg ↥Y :=
  fun z => σ z.1

@[simp] lemma holes_restrConf {V : Type*} [Fintype V] [DecidableEq V]
    (Y : Finset V) (η : TJConf V) :
    holes (restrConf Y η) = restrSet Y (holes η) := by
  ext z
  change z ∈ (Finset.univ : Finset ↥Y).filter (fun x => η x.1 = none) ↔
    z ∈ (Finset.univ : Finset ↥Y).filter (fun x => x.1 ∈ holes η)
  simp [holes]

lemma restrConf_mkConf {V : Type} [Fintype V] [DecidableEq V]
    (Y : Finset V) (X : Finset V) (σ : Cfg V) :
    restrConf Y (mkConf X σ) = mkConf (restrSet Y X) (restrCfg Y σ) := by
  funext z
  by_cases hz : z.1 ∈ X <;> simp [restrConf, mkConf, restrSet, restrCfg, hz]

/-- Three-region equivalence `(↥I ⊕ ↥I') ⊕ ↥(layer I I') ≃ Sites d L` for disjoint `I, I'`. -/
def triEquiv {I I' : Region d L} (hdisj : Disjoint I I') :
    (↥I ⊕ ↥I') ⊕ ↥(layer I I') ≃ Sites d L where
  toFun s :=
    match s with
    | Sum.inl (Sum.inl x) => x.1
    | Sum.inl (Sum.inr x) => x.1
    | Sum.inr z => z.1
  invFun x :=
    if hxI : x ∈ I then Sum.inl (Sum.inl ⟨x, hxI⟩)
    else if hxI' : x ∈ I' then Sum.inl (Sum.inr ⟨x, hxI'⟩)
    else Sum.inr ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hxI, Finset.mem_compl.mpr hxI'⟩⟩
  left_inv s := by
    rcases s with (⟨x, hx⟩ | ⟨x, hx⟩) | ⟨x, hx⟩
    · simp [hx]
    · simp [Finset.disjoint_right.mp hdisj hx, hx]
    · obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
      simp [Finset.mem_compl.mp h1, Finset.mem_compl.mp h2]
  right_inv x := by
    by_cases hxI : x ∈ I
    · simp [hxI]
    · by_cases hxI' : x ∈ I' <;> simp [hxI, hxI']

/-- Three-block glued sign rule placing `I` before `I'` before `layer I I'`. -/
def triSign {I I' : Region d L} (hdisj : Disjoint I I') : SignRule (Sites d L) :=
  Tensor.glue (triEquiv hdisj)
    (Tensor.glue (Equiv.refl (↥I ⊕ ↥I')) (stdSign ↥I) (stdSign ↥I'))
    (stdSign ↥(layer I I'))

/-- Canonical `±1` vacancy gauge transforming `stdSign (Sites d L)` into `triSign hdisj`. -/
def triGauge {I I' : Region d L} (hdisj : Disjoint I I') (η : TJConf (Sites d L)) : ℝ :=
  pairGauge (stdSign (Sites d L)) (triSign hdisj) (holes η)

lemma triGauge_sq {I I' : Region d L} (hdisj : Disjoint I I') (η : TJConf (Sites d L)) :
    triGauge hdisj η * triGauge hdisj η = 1 :=
  pairGauge_sq _ _ _

/-- Three-block configuration assembly on `(I, I', layer I I')`. -/
def triJoinT {I I' : Region d L} (hdisj : Disjoint I I')
    (η₁ : TJConf ↥I) (η₂ : TJConf ↥I') (η₃ : TJConf ↥(layer I I')) :
    TJConf (Sites d L) :=
  Tensor.joinT (triEquiv hdisj) (Tensor.joinT (Equiv.refl _) η₁ η₂) η₃

/-- Three-block hole-set assembly on `(I, I', layer I I')`. -/
def triJoinS {I I' : Region d L} (hdisj : Disjoint I I')
    (X₁ : Finset ↥I) (X₂ : Finset ↥I') (X₃ : Finset ↥(layer I I')) :
    Finset (Sites d L) :=
  Tensor.joinS (triEquiv hdisj) (Tensor.joinS (Equiv.refl _) X₁ X₂) X₃

@[simp] lemma restrConf_I_triJoinT {I I' : Region d L} (hdisj : Disjoint I I')
    (η₁ : TJConf ↥I) (η₂ : TJConf ↥I') (η₃ : TJConf ↥(layer I I')) :
    restrConf I (triJoinT hdisj η₁ η₂ η₃) = η₁ := by
  funext x
  exact Tensor.joinT_inl (triEquiv hdisj) _ η₃ (Sum.inl x)

@[simp] lemma restrConf_I'_triJoinT {I I' : Region d L} (hdisj : Disjoint I I')
    (η₁ : TJConf ↥I) (η₂ : TJConf ↥I') (η₃ : TJConf ↥(layer I I')) :
    restrConf I' (triJoinT hdisj η₁ η₂ η₃) = η₂ := by
  funext x
  exact Tensor.joinT_inl (triEquiv hdisj) _ η₃ (Sum.inr x)

@[simp] lemma restrConf_layer_triJoinT {I I' : Region d L} (hdisj : Disjoint I I')
    (η₁ : TJConf ↥I) (η₂ : TJConf ↥I') (η₃ : TJConf ↥(layer I I')) :
    restrConf (layer I I') (triJoinT hdisj η₁ η₂ η₃) = η₃ := by
  funext z
  exact Tensor.joinT_inr (triEquiv hdisj) _ η₃ z

@[simp] lemma triJoinT_of_mem_layer {I I' : Region d L} (hdisj : Disjoint I I')
    (η₁ : TJConf ↥I) (η₂ : TJConf ↥I') (η₃ : TJConf ↥(layer I I'))
    {z : Sites d L} (hz : z ∈ layer I I') :
    triJoinT hdisj η₁ η₂ η₃ z = η₃ ⟨z, hz⟩ :=
  Tensor.joinT_inr (triEquiv hdisj) _ η₃ ⟨z, hz⟩

lemma triJoinT_restrConf {I I' : Region d L} (hdisj : Disjoint I I')
    (η : TJConf (Sites d L)) :
    triJoinT hdisj (restrConf I η) (restrConf I' η) (restrConf (layer I I') η) = η := by
  funext x
  by_cases hxI : x ∈ I
  · exact Tensor.joinT_inl (triEquiv hdisj) _ _ (Sum.inl ⟨x, hxI⟩)
  · by_cases hxI' : x ∈ I'
    · exact Tensor.joinT_inl (triEquiv hdisj) _ _ (Sum.inr ⟨x, hxI'⟩)
    · have hxL : x ∈ layer I I' :=
        Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hxI, Finset.mem_compl.mpr hxI'⟩
      exact Tensor.joinT_inr (triEquiv hdisj) _ _ ⟨x, hxL⟩

lemma holes_triJoinT {I I' : Region d L} (hdisj : Disjoint I I')
    (η₁ : TJConf ↥I) (η₂ : TJConf ↥I') (η₃ : TJConf ↥(layer I I')) :
    holes (triJoinT hdisj η₁ η₂ η₃) =
      triJoinS hdisj (holes η₁) (holes η₂) (holes η₃) := by
  unfold triJoinT triJoinS
  rw [Tensor.holes_joinT, Tensor.holes_joinT]

@[simp] lemma restrSet_I_triJoinS {I I' : Region d L} (hdisj : Disjoint I I')
    (X₁ : Finset ↥I) (X₂ : Finset ↥I') (X₃ : Finset ↥(layer I I')) :
    restrSet I (triJoinS hdisj X₁ X₂ X₃) = X₁ := by
  ext x
  unfold restrSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (triEquiv hdisj) (Sum.inl (Sum.inl x)) ∈ triJoinS hdisj X₁ X₂ X₃ ↔ x ∈ X₁
  unfold triJoinS
  rw [Tensor.inl_mem_joinS]
  exact Tensor.inl_mem_joinS (Equiv.refl _)

@[simp] lemma restrSet_I'_triJoinS {I I' : Region d L} (hdisj : Disjoint I I')
    (X₁ : Finset ↥I) (X₂ : Finset ↥I') (X₃ : Finset ↥(layer I I')) :
    restrSet I' (triJoinS hdisj X₁ X₂ X₃) = X₂ := by
  ext x
  unfold restrSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (triEquiv hdisj) (Sum.inl (Sum.inr x)) ∈ triJoinS hdisj X₁ X₂ X₃ ↔ x ∈ X₂
  unfold triJoinS
  rw [Tensor.inl_mem_joinS]
  exact Tensor.inr_mem_joinS (Equiv.refl _)

@[simp] lemma restrSet_layer_triJoinS {I I' : Region d L} (hdisj : Disjoint I I')
    (X₁ : Finset ↥I) (X₂ : Finset ↥I') (X₃ : Finset ↥(layer I I')) :
    restrSet (layer I I') (triJoinS hdisj X₁ X₂ X₃) = X₃ := by
  ext z
  unfold restrSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (triEquiv hdisj) (Sum.inr z) ∈ triJoinS hdisj X₁ X₂ X₃ ↔ z ∈ X₃
  unfold triJoinS
  exact Tensor.inr_mem_joinS (triEquiv hdisj)

lemma triJoinS_restrSet {I I' : Region d L} (hdisj : Disjoint I I')
    (X : Finset (Sites d L)) :
    triJoinS hdisj (restrSet I X) (restrSet I' X) (restrSet (layer I I') X) = X := by
  refine Tensor.ext_split (triEquiv hdisj) (fun s => ?_) (fun z => ?_)
  · rcases s with x | x
    · unfold triJoinS
      rw [Tensor.inl_mem_joinS]
      change (Equiv.refl _) (Sum.inl x) ∈ _ ↔ _
      rw [Tensor.inl_mem_joinS]
      simp [restrSet, triEquiv]
    · unfold triJoinS
      rw [Tensor.inl_mem_joinS]
      change (Equiv.refl _) (Sum.inr x) ∈ _ ↔ _
      rw [Tensor.inr_mem_joinS]
      simp [restrSet, triEquiv]
  · unfold triJoinS
    rw [Tensor.inr_mem_joinS]
    simp [restrSet, triEquiv]

lemma sum_triJoinT {β : Type*} [AddCommMonoid β] {I I' : Region d L} (hdisj : Disjoint I I')
    (F : TJConf (Sites d L) → β) :
    (∑ η : TJConf (Sites d L), F η) =
      ∑ η₁ : TJConf ↥I, ∑ η₂ : TJConf ↥I', ∑ η₃ : TJConf ↥(layer I I'),
        F (triJoinT hdisj η₁ η₂ η₃) := by
  let e : (TJConf ↥I × TJConf ↥I') × TJConf ↥(layer I I') ≃ TJConf (Sites d L) :=
    { toFun := fun p => triJoinT hdisj p.1.1 p.1.2 p.2
      invFun := fun η => ((restrConf I η, restrConf I' η), restrConf (layer I I') η)
      left_inv := fun p => by
        rcases p with ⟨⟨η₁, η₂⟩, η₃⟩
        simp
      right_inv := triJoinT_restrConf hdisj }
  rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rfl


/-- Site equivalence `↥I' ⊕ ↥(layer I I') ≃ ↥Iᶜ` when `Disjoint I I'`. -/
def complSiteEquivI {I I' : Region d L} (hdisj : Disjoint I I') :
    ↥I' ⊕ ↥(layer I I') ≃ ↥Iᶜ where
  toFun s :=
    match s with
    | Sum.inl x => ⟨x.1, Finset.mem_compl.mpr (Finset.disjoint_right.mp hdisj x.2)⟩
    | Sum.inr z => ⟨z.1, (Finset.mem_inter.mp z.2).1⟩
  invFun y :=
    if hyI' : y.1 ∈ I' then Sum.inl ⟨y.1, hyI'⟩
    else Sum.inr ⟨y.1, Finset.mem_inter.mpr ⟨y.2, Finset.mem_compl.mpr hyI'⟩⟩
  left_inv s := by
    rcases s with ⟨x, hx⟩ | ⟨z, hz⟩
    · simp [hx]
    · simp [Finset.mem_compl.mp (Finset.mem_inter.mp hz).2]
  right_inv y := by
    by_cases hyI' : y.1 ∈ I' <;> simp [hyI']

/-- Site equivalence `↥I ⊕ ↥(layer I I') ≃ ↥I'ᶜ` when `Disjoint I I'`. -/
def complSiteEquivI' {I I' : Region d L} (hdisj : Disjoint I I') :
    ↥I ⊕ ↥(layer I I') ≃ ↥I'ᶜ where
  toFun s :=
    match s with
    | Sum.inl x => ⟨x.1, Finset.mem_compl.mpr (Finset.disjoint_left.mp hdisj x.2)⟩
    | Sum.inr z => ⟨z.1, (Finset.mem_inter.mp z.2).2⟩
  invFun y :=
    if hyI : y.1 ∈ I then Sum.inl ⟨y.1, hyI⟩
    else Sum.inr ⟨y.1, Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hyI, y.2⟩⟩
  left_inv s := by
    rcases s with ⟨x, hx⟩ | ⟨z, hz⟩
    · simp [hx]
    · simp [Finset.mem_compl.mp (Finset.mem_inter.mp hz).1]
  right_inv y := by
    by_cases hyI : y.1 ∈ I <;> simp [hyI]

lemma joinT_complSiteEquivI {I I' : Region d L} (hdisj : Disjoint I I')
    (η₁ : TJConf ↥I) (η₂ : TJConf ↥I') (η₃ : TJConf ↥(layer I I')) :
    Tensor.joinT (regionEquiv I) η₁ (Tensor.joinT (complSiteEquivI hdisj) η₂ η₃) =
      triJoinT hdisj η₁ η₂ η₃ := by
  funext x
  by_cases hxI : x ∈ I
  · have h1 := Tensor.joinT_inl (regionEquiv I) η₁
      (Tensor.joinT (complSiteEquivI hdisj) η₂ η₃) ⟨x, hxI⟩
    have h2 := Tensor.joinT_inl (triEquiv hdisj)
      (Tensor.joinT (Equiv.refl _) η₁ η₂) η₃ (Sum.inl ⟨x, hxI⟩)
    exact h1.trans h2.symm
  · by_cases hxI' : x ∈ I'
    · have h1 := Tensor.joinT_inr (regionEquiv I) η₁
        (Tensor.joinT (complSiteEquivI hdisj) η₂ η₃) ⟨x, Finset.mem_compl.mpr hxI⟩
      have h2 := Tensor.joinT_inl (complSiteEquivI hdisj) η₂ η₃ ⟨x, hxI'⟩
      have h3 := Tensor.joinT_inl (triEquiv hdisj)
        (Tensor.joinT (Equiv.refl _) η₁ η₂) η₃ (Sum.inr ⟨x, hxI'⟩)
      exact (h1.trans h2).trans h3.symm
    · have hxL : x ∈ layer I I' :=
        Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hxI, Finset.mem_compl.mpr hxI'⟩
      have h1 := Tensor.joinT_inr (regionEquiv I) η₁
        (Tensor.joinT (complSiteEquivI hdisj) η₂ η₃) ⟨x, Finset.mem_compl.mpr hxI⟩
      have h2 := Tensor.joinT_inr (complSiteEquivI hdisj) η₂ η₃ ⟨x, hxL⟩
      have h3 := Tensor.joinT_inr (triEquiv hdisj)
        (Tensor.joinT (Equiv.refl _) η₁ η₂) η₃ ⟨x, hxL⟩
      exact (h1.trans h2).trans h3.symm

lemma joinT_complSiteEquivI' {I I' : Region d L} (hdisj : Disjoint I I')
    (η₁ : TJConf ↥I) (η₂ : TJConf ↥I') (η₃ : TJConf ↥(layer I I')) :
    Tensor.joinT (regionEquiv I') η₂ (Tensor.joinT (complSiteEquivI' hdisj) η₁ η₃) =
      triJoinT hdisj η₁ η₂ η₃ := by
  funext x
  by_cases hxI' : x ∈ I'
  · have h1 := Tensor.joinT_inl (regionEquiv I') η₂
      (Tensor.joinT (complSiteEquivI' hdisj) η₁ η₃) ⟨x, hxI'⟩
    have h2 := Tensor.joinT_inl (triEquiv hdisj)
      (Tensor.joinT (Equiv.refl _) η₁ η₂) η₃ (Sum.inr ⟨x, hxI'⟩)
    exact h1.trans h2.symm
  · by_cases hxI : x ∈ I
    · have h1 := Tensor.joinT_inr (regionEquiv I') η₂
        (Tensor.joinT (complSiteEquivI' hdisj) η₁ η₃) ⟨x, Finset.mem_compl.mpr hxI'⟩
      have h2 := Tensor.joinT_inl (complSiteEquivI' hdisj) η₁ η₃ ⟨x, hxI⟩
      have h3 := Tensor.joinT_inl (triEquiv hdisj)
        (Tensor.joinT (Equiv.refl _) η₁ η₂) η₃ (Sum.inl ⟨x, hxI⟩)
      exact (h1.trans h2).trans h3.symm
    · have hxL : x ∈ layer I I' :=
        Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hxI, Finset.mem_compl.mpr hxI'⟩
      have h1 := Tensor.joinT_inr (regionEquiv I') η₂
        (Tensor.joinT (complSiteEquivI' hdisj) η₁ η₃) ⟨x, Finset.mem_compl.mpr hxI'⟩
      have h2 := Tensor.joinT_inr (complSiteEquivI' hdisj) η₁ η₃ ⟨x, hxL⟩
      have h3 := Tensor.joinT_inr (triEquiv hdisj)
        (Tensor.joinT (Equiv.refl _) η₁ η₂) η₃ ⟨x, hxL⟩
      exact (h1.trans h2).trans h3.symm

private lemma pairGauge_prod_insert {V : Type*} [DecidableEq V]
    (s₀ s₁ s₂ : SignRule V) {a : V} {X : Finset V} (ha : a ∉ X) :
    pairGauge s₀ s₁ (insert a X) * pairGauge s₀ s₂ (insert a X) =
      (pairGauge s₀ s₁ X * pairGauge s₀ s₂ X) * ∏ k ∈ X, s₁.sgn k a * s₂.sgn k a := by
  rw [pairGauge_insert s₀ s₁ ha, pairGauge_insert s₀ s₂ ha]
  have hprod : (∏ k ∈ X, s₀.sgn k a * s₁.sgn k a) * (∏ k ∈ X, s₀.sgn k a * s₂.sgn k a) =
      ∏ k ∈ X, s₁.sgn k a * s₂.sgn k a := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    linear_combination (s₁.sgn k a * s₂.sgn k a) * s₀.sq_one k a
  calc (pairGauge s₀ s₁ X * ∏ k ∈ X, s₀.sgn k a * s₁.sgn k a) *
        (pairGauge s₀ s₂ X * ∏ k ∈ X, s₀.sgn k a * s₂.sgn k a)
      = (pairGauge s₀ s₁ X * pairGauge s₀ s₂ X) *
          ((∏ k ∈ X, s₀.sgn k a * s₁.sgn k a) * (∏ k ∈ X, s₀.sgn k a * s₂.sgn k a)) := by
        ring
    _ = (pairGauge s₀ s₁ X * pairGauge s₀ s₂ X) * ∏ k ∈ X, s₁.sgn k a * s₂.sgn k a := by
        rw [hprod]

private lemma regionGlueSign_I_mul_triSign {I I' : Region d L} (hdisj : Disjoint I I')
    (k : Sites d L) (a : ↥I) :
    (regionGlueSign I).sgn k a.1 * (triSign hdisj).sgn k a.1 = 1 := by
  by_cases hkI : k ∈ I
  · have h1 : (regionGlueSign I).sgn ((regionEquiv I) (Sum.inl ⟨k, hkI⟩))
        ((regionEquiv I) (Sum.inl a)) = (stdSign ↥I).sgn ⟨k, hkI⟩ a :=
      Tensor.glue_ll (regionEquiv I) (stdSign ↥I) (stdSign ↥Iᶜ) ⟨k, hkI⟩ a
    have h2 : (triSign hdisj).sgn ((triEquiv hdisj) (Sum.inl (Sum.inl ⟨k, hkI⟩)))
        ((triEquiv hdisj) (Sum.inl (Sum.inl a))) = (stdSign ↥I).sgn ⟨k, hkI⟩ a := by
      unfold triSign
      rw [Tensor.glue_ll]
      exact Tensor.glue_ll (Equiv.refl _) (stdSign ↥I) (stdSign ↥I') ⟨k, hkI⟩ a
    change (regionGlueSign I).sgn ((regionEquiv I) (Sum.inl ⟨k, hkI⟩))
        ((regionEquiv I) (Sum.inl a)) *
      (triSign hdisj).sgn ((triEquiv hdisj) (Sum.inl (Sum.inl ⟨k, hkI⟩)))
        ((triEquiv hdisj) (Sum.inl (Sum.inl a))) = 1
    rw [h1, h2]
    exact (stdSign ↥I).sq_one ⟨k, hkI⟩ a
  · have h1 : (regionGlueSign I).sgn ((regionEquiv I) (Sum.inr ⟨k, Finset.mem_compl.mpr hkI⟩))
        ((regionEquiv I) (Sum.inl a)) = 1 :=
      Tensor.glue_rl (regionEquiv I) (stdSign ↥I) (stdSign ↥Iᶜ) ⟨k, Finset.mem_compl.mpr hkI⟩ a
    by_cases hkI' : k ∈ I'
    · have h2 : (triSign hdisj).sgn ((triEquiv hdisj) (Sum.inl (Sum.inr ⟨k, hkI'⟩)))
          ((triEquiv hdisj) (Sum.inl (Sum.inl a))) = 1 := by
        unfold triSign
        rw [Tensor.glue_ll]
        exact Tensor.glue_rl (Equiv.refl _) (stdSign ↥I) (stdSign ↥I') ⟨k, hkI'⟩ a
      change (regionGlueSign I).sgn ((regionEquiv I) (Sum.inr ⟨k, Finset.mem_compl.mpr hkI⟩))
          ((regionEquiv I) (Sum.inl a)) *
        (triSign hdisj).sgn ((triEquiv hdisj) (Sum.inl (Sum.inr ⟨k, hkI'⟩)))
          ((triEquiv hdisj) (Sum.inl (Sum.inl a))) = 1
      rw [h1, h2, mul_one]
    · have hkL : k ∈ layer I I' :=
        Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hkI, Finset.mem_compl.mpr hkI'⟩
      have h2 : (triSign hdisj).sgn ((triEquiv hdisj) (Sum.inr ⟨k, hkL⟩))
          ((triEquiv hdisj) (Sum.inl (Sum.inl a))) = 1 :=
        Tensor.glue_rl (triEquiv hdisj) _ (stdSign ↥(layer I I')) ⟨k, hkL⟩ (Sum.inl a)
      change (regionGlueSign I).sgn ((regionEquiv I) (Sum.inr ⟨k, Finset.mem_compl.mpr hkI⟩))
          ((regionEquiv I) (Sum.inl a)) *
        (triSign hdisj).sgn ((triEquiv hdisj) (Sum.inr ⟨k, hkL⟩))
          ((triEquiv hdisj) (Sum.inl (Sum.inl a))) = 1
      rw [h1, h2, mul_one]

/-- On `I`, the product `regionGauge I * triGauge hdisj` is completely independent of `X₁ : Finset ↥I`. -/
lemma regionGauge_mul_triGauge_I_indep {I I' : Region d L} (hdisj : Disjoint I I')
    (X₁ : Finset ↥I) (X₂ : Finset ↥I') (X₃ : Finset ↥(layer I I')) :
    pairGauge (stdSign (Sites d L)) (regionGlueSign I) (triJoinS hdisj X₁ X₂ X₃) *
      pairGauge (stdSign (Sites d L)) (triSign hdisj) (triJoinS hdisj X₁ X₂ X₃) =
    pairGauge (stdSign (Sites d L)) (regionGlueSign I) (triJoinS hdisj ∅ X₂ X₃) *
      pairGauge (stdSign (Sites d L)) (triSign hdisj) (triJoinS hdisj ∅ X₂ X₃) := by
  induction X₁ using Finset.induction_on with
  | empty => rfl
  | @insert a X₁ ha ih =>
    have hins : triJoinS hdisj (insert a X₁) X₂ X₃ =
        insert a.1 (triJoinS hdisj X₁ X₂ X₃) := by
      unfold triJoinS
      rw [← Tensor.insert_left (Equiv.refl _) X₁ X₂ a]
      exact (Tensor.insert_left (triEquiv hdisj)
        (Tensor.joinS (Equiv.refl _) X₁ X₂) X₃ (Sum.inl a)).symm
    have hnot : a.1 ∉ triJoinS hdisj X₁ X₂ X₃ := by
      change (triEquiv hdisj) (Sum.inl (Sum.inl a)) ∉ triJoinS hdisj X₁ X₂ X₃
      unfold triJoinS
      rw [Tensor.inl_mem_joinS]
      change (Equiv.refl _) (Sum.inl a) ∉ _
      rw [Tensor.inl_mem_joinS]
      exact ha
    rw [hins, pairGauge_prod_insert _ _ _ hnot,
      Finset.prod_eq_one (fun k _ => regionGlueSign_I_mul_triSign hdisj k a),
      mul_one, ih]

lemma regionGauge_mul_triGauge_I_cancel {I I' : Region d L} (hdisj : Disjoint I I')
    (η₁ η₁' : TJConf ↥I) (η₂ : TJConf ↥I') (η₃ : TJConf ↥(layer I I')) :
    (regionGauge I (triJoinT hdisj η₁ η₂ η₃) * triGauge hdisj (triJoinT hdisj η₁ η₂ η₃)) *
      (regionGauge I (triJoinT hdisj η₁' η₂ η₃) * triGauge hdisj (triJoinT hdisj η₁' η₂ η₃)) = 1 := by
  unfold regionGauge triGauge
  rw [holes_triJoinT, holes_triJoinT,
    regionGauge_mul_triGauge_I_indep hdisj (holes η₁),
    regionGauge_mul_triGauge_I_indep hdisj (holes η₁')]
  let X₀ := triJoinS hdisj ∅ (holes η₂) (holes η₃)
  linear_combination
    (pairGauge (stdSign (Sites d L)) (triSign hdisj) X₀ *
      pairGauge (stdSign (Sites d L)) (triSign hdisj) X₀) *
      pairGauge_sq (stdSign (Sites d L)) (regionGlueSign I) X₀ +
    pairGauge_sq (stdSign (Sites d L)) (triSign hdisj) X₀

private lemma regionGlueSign_I'_mul_triSign {I I' : Region d L} (hdisj : Disjoint I I')
    (k : Sites d L) (b : ↥I') :
    (regionGlueSign I').sgn k b.1 * (triSign hdisj).sgn k b.1 =
      if k ∈ I then -1 else 1 := by
  by_cases hkI : k ∈ I
  · rw [ite_eq_left hkI]
    have hkI' : k ∉ I' := Finset.disjoint_left.mp hdisj hkI
    have h1 : (regionGlueSign I').sgn ((regionEquiv I') (Sum.inr ⟨k, Finset.mem_compl.mpr hkI'⟩))
        ((regionEquiv I') (Sum.inl b)) = 1 :=
      Tensor.glue_rl (regionEquiv I') (stdSign ↥I') (stdSign ↥I'ᶜ) ⟨k, Finset.mem_compl.mpr hkI'⟩ b
    have h2 : (triSign hdisj).sgn ((triEquiv hdisj) (Sum.inl (Sum.inl ⟨k, hkI⟩)))
        ((triEquiv hdisj) (Sum.inl (Sum.inr b))) = -1 := by
      unfold triSign
      rw [Tensor.glue_ll]
      exact Tensor.glue_lr (Equiv.refl _) (stdSign ↥I) (stdSign ↥I') ⟨k, hkI⟩ b
    change (regionGlueSign I').sgn ((regionEquiv I') (Sum.inr ⟨k, Finset.mem_compl.mpr hkI'⟩))
        ((regionEquiv I') (Sum.inl b)) *
      (triSign hdisj).sgn ((triEquiv hdisj) (Sum.inl (Sum.inl ⟨k, hkI⟩)))
        ((triEquiv hdisj) (Sum.inl (Sum.inr b))) = -1
    rw [h1, h2, one_mul]
  · rw [ite_eq_right hkI]
    by_cases hkI' : k ∈ I'
    · have h1 : (regionGlueSign I').sgn ((regionEquiv I') (Sum.inl ⟨k, hkI'⟩))
          ((regionEquiv I') (Sum.inl b)) = (stdSign ↥I').sgn ⟨k, hkI'⟩ b :=
        Tensor.glue_ll (regionEquiv I') (stdSign ↥I') (stdSign ↥I'ᶜ) ⟨k, hkI'⟩ b
      have h2 : (triSign hdisj).sgn ((triEquiv hdisj) (Sum.inl (Sum.inr ⟨k, hkI'⟩)))
          ((triEquiv hdisj) (Sum.inl (Sum.inr b))) = (stdSign ↥I').sgn ⟨k, hkI'⟩ b := by
        unfold triSign
        rw [Tensor.glue_ll]
        exact Tensor.glue_rr (Equiv.refl _) (stdSign ↥I) (stdSign ↥I') ⟨k, hkI'⟩ b
      change (regionGlueSign I').sgn ((regionEquiv I') (Sum.inl ⟨k, hkI'⟩))
          ((regionEquiv I') (Sum.inl b)) *
        (triSign hdisj).sgn ((triEquiv hdisj) (Sum.inl (Sum.inr ⟨k, hkI'⟩)))
          ((triEquiv hdisj) (Sum.inl (Sum.inr b))) = 1
      rw [h1, h2]
      exact (stdSign ↥I').sq_one ⟨k, hkI'⟩ b
    · have hkL : k ∈ layer I I' :=
        Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hkI, Finset.mem_compl.mpr hkI'⟩
      have h1 : (regionGlueSign I').sgn ((regionEquiv I') (Sum.inr ⟨k, Finset.mem_compl.mpr hkI'⟩))
          ((regionEquiv I') (Sum.inl b)) = 1 :=
        Tensor.glue_rl (regionEquiv I') (stdSign ↥I') (stdSign ↥I'ᶜ)
          ⟨k, Finset.mem_compl.mpr hkI'⟩ b
      have h2 : (triSign hdisj).sgn ((triEquiv hdisj) (Sum.inr ⟨k, hkL⟩))
          ((triEquiv hdisj) (Sum.inl (Sum.inr b))) = 1 :=
        Tensor.glue_rl (triEquiv hdisj) _ (stdSign ↥(layer I I')) ⟨k, hkL⟩ (Sum.inr b)
      change (regionGlueSign I').sgn ((regionEquiv I') (Sum.inr ⟨k, Finset.mem_compl.mpr hkI'⟩))
          ((regionEquiv I') (Sum.inl b)) *
        (triSign hdisj).sgn ((triEquiv hdisj) (Sum.inr ⟨k, hkL⟩))
          ((triEquiv hdisj) (Sum.inl (Sum.inr b))) = 1
      rw [h1, h2, mul_one]

/-- On `I'`, `regionGauge I' * triGauge hdisj` depends on `X₂` only through `(-1) ^ (|X₁| * |X₂|)`. -/
lemma regionGauge_mul_triGauge_I'_parity {I I' : Region d L} (hdisj : Disjoint I I')
    (X₁ : Finset ↥I) (X₂ : Finset ↥I') (X₃ : Finset ↥(layer I I')) :
    pairGauge (stdSign (Sites d L)) (regionGlueSign I') (triJoinS hdisj X₁ X₂ X₃) *
      pairGauge (stdSign (Sites d L)) (triSign hdisj) (triJoinS hdisj X₁ X₂ X₃) =
    ((-1 : ℝ) ^ (X₁.card * X₂.card)) *
      (pairGauge (stdSign (Sites d L)) (regionGlueSign I') (triJoinS hdisj X₁ ∅ X₃) *
        pairGauge (stdSign (Sites d L)) (triSign hdisj) (triJoinS hdisj X₁ ∅ X₃)) := by
  induction X₂ using Finset.induction_on with
  | empty => simp
  | @insert b X₂ hb ih =>
    have hins : triJoinS hdisj X₁ (insert b X₂) X₃ =
        insert b.1 (triJoinS hdisj X₁ X₂ X₃) := by
      unfold triJoinS
      rw [← Tensor.insert_right (Equiv.refl _) X₁ X₂ b]
      exact (Tensor.insert_left (triEquiv hdisj)
        (Tensor.joinS (Equiv.refl _) X₁ X₂) X₃ (Sum.inr b)).symm
    have hnot : b.1 ∉ triJoinS hdisj X₁ X₂ X₃ := by
      change (triEquiv hdisj) (Sum.inl (Sum.inr b)) ∉ triJoinS hdisj X₁ X₂ X₃
      unfold triJoinS
      rw [Tensor.inl_mem_joinS]
      change (Equiv.refl _) (Sum.inr b) ∉ _
      rw [Tensor.inr_mem_joinS]
      exact hb
    have hprod : (∏ k ∈ triJoinS hdisj X₁ X₂ X₃,
          (regionGlueSign I').sgn k b.1 * (triSign hdisj).sgn k b.1) =
        (-1 : ℝ) ^ X₁.card := by
      simp_rw [regionGlueSign_I'_mul_triSign hdisj _ b]
      unfold triJoinS
      rw [Tensor.prod_joinS, Tensor.prod_joinS]
      have h1 : (∏ a ∈ X₁, if (triEquiv hdisj) (Sum.inl ((Equiv.refl _) (Sum.inl a))) ∈ I
          then (-1 : ℝ) else 1) = (-1 : ℝ) ^ X₁.card := by
        calc (∏ a ∈ X₁, if a.1 ∈ I then (-1 : ℝ) else 1)
            = ∏ _a ∈ X₁, (-1 : ℝ) := Finset.prod_congr rfl fun a _ => ite_eq_left a.2
          _ = (-1 : ℝ) ^ X₁.card := by simp
      have h2 : (∏ b' ∈ X₂, if (triEquiv hdisj) (Sum.inl ((Equiv.refl _) (Sum.inr b'))) ∈ I
          then (-1 : ℝ) else 1) = 1 :=
        Finset.prod_eq_one fun b' _ => ite_eq_right (Finset.disjoint_right.mp hdisj b'.2)
      have h3 : (∏ z ∈ X₃, if (triEquiv hdisj) (Sum.inr z) ∈ I
          then (-1 : ℝ) else 1) = 1 :=
        Finset.prod_eq_one fun z _ =>
          ite_eq_right (Finset.mem_compl.mp (Finset.mem_inter.mp z.2).1)
      rw [h1, h2, h3, mul_one, mul_one]
    rw [hins, pairGauge_prod_insert _ _ _ hnot, hprod, ih,
      Finset.card_insert_of_notMem hb, Nat.mul_add, mul_one, pow_add]
    ring

lemma regionGauge_mul_triGauge_I'_cancel_of_card_eq {I I' : Region d L} (hdisj : Disjoint I I')
    (η₁ : TJConf ↥I) {η₂ η₂' : TJConf ↥I'} (hcard : (holes η₂).card = (holes η₂').card)
    (η₃ : TJConf ↥(layer I I')) :
    (regionGauge I' (triJoinT hdisj η₁ η₂ η₃) * triGauge hdisj (triJoinT hdisj η₁ η₂ η₃)) *
      (regionGauge I' (triJoinT hdisj η₁ η₂' η₃) * triGauge hdisj (triJoinT hdisj η₁ η₂' η₃)) = 1 := by
  unfold regionGauge triGauge
  rw [holes_triJoinT, holes_triJoinT,
    regionGauge_mul_triGauge_I'_parity hdisj (holes η₁) (holes η₂),
    regionGauge_mul_triGauge_I'_parity hdisj (holes η₁) (holes η₂'),
    hcard]
  let X₀ := triJoinS hdisj (holes η₁) ∅ (holes η₃)
  have hpar_sq : ((-1 : ℝ) ^ ((holes η₁).card * (holes η₂').card)) *
      ((-1 : ℝ) ^ ((holes η₁).card * (holes η₂').card)) = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination
    (((-1 : ℝ) ^ ((holes η₁).card * (holes η₂').card)) *
      ((-1 : ℝ) ^ ((holes η₁).card * (holes η₂').card)) *
      (pairGauge (stdSign (Sites d L)) (triSign hdisj) X₀ *
        pairGauge (stdSign (Sites d L)) (triSign hdisj) X₀)) *
      pairGauge_sq (stdSign (Sites d L)) (regionGlueSign I') X₀ +
    (((-1 : ℝ) ^ ((holes η₁).card * (holes η₂').card)) *
      ((-1 : ℝ) ^ ((holes η₁).card * (holes η₂').card))) *
      pairGauge_sq (stdSign (Sites d L)) (triSign hdisj) X₀ + hpar_sq

/-- Section 13.3 three-channel contraction onto `layer I I'`:
`A_ℒ = (Diag(φ) * T₁ | Diag(φ') * T₂ | Diag(ψ))`. -/
def layerThreeChannel {I I' : Region d L}
    (T₁ : Matrix ↥(layer I I') ↥Iᶜ ℂ)
    (T₂ : Matrix ↥(layer I I') ↥I'ᶜ ℂ)
    (φ φ' ψ : Sites d L → ℝ) :
    Matrix ↥(layer I I') ((↥Iᶜ ⊕ ↥I'ᶜ) ⊕ ↥(layer I I')) ℂ :=
  threeChannelMat
    (Matrix.diagonal (fun z : ↥(layer I I') => (φ z.1 : ℂ)) * T₁)
    (Matrix.diagonal (fun z : ↥(layer I I') => (φ' z.1 : ℂ)) * T₂)
    (Matrix.diagonal (fun z : ↥(layer I I') => (ψ z.1 : ℂ)))

lemma layerThreeChannel_contraction {I I' : Region d L}
    {T₁ : Matrix ↥(layer I I') ↥Iᶜ ℂ} (hT₁ : (1 - T₁ * T₁ᴴ).PosSemidef)
    {T₂ : Matrix ↥(layer I I') ↥I'ᶜ ℂ} (hT₂ : (1 - T₂ * T₂ᴴ).PosSemidef)
    (φ φ' ψ : Sites d L → ℝ)
    (hw : ∀ z ∈ layer I I', (φ z) ^ 2 + (ψ z) ^ 2 + (φ' z) ^ 2 ≤ 1) :
    (1 - (layerThreeChannel T₁ T₂ φ φ' ψ)ᴴ * layerThreeChannel T₁ T₂ φ φ' ψ).PosSemidef := by
  apply posSemidef_one_sub_conjTranspose_mul_of_mul_conjTranspose
  let ℒ := layer I I'
  let Dφ : Matrix ↥ℒ ↥ℒ ℂ := Matrix.diagonal (fun z : ↥ℒ => (φ z.1 : ℂ))
  let Dφ' : Matrix ↥ℒ ↥ℒ ℂ := Matrix.diagonal (fun z : ↥ℒ => (φ' z.1 : ℂ))
  let Dψ : Matrix ↥ℒ ↥ℒ ℂ := Matrix.diagonal (fun z : ↥ℒ => (ψ z.1 : ℂ))
  let Drem : Matrix ↥ℒ ↥ℒ ℂ :=
    Matrix.diagonal (fun z : ↥ℒ =>
      ((1 - (φ z.1) ^ 2 - (ψ z.1) ^ 2 - (φ' z.1) ^ 2 : ℝ) : ℂ))
  have hDrem : Drem.PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun z => ?_
    change (0 : ℂ) ≤ ((1 - (φ z.1) ^ 2 - (ψ z.1) ^ 2 - (φ' z.1) ^ 2 : ℝ) : ℂ)
    rw [Complex.nonneg_iff]
    exact ⟨by rw [Complex.ofReal_re]; linarith [hw z.1 z.2], (Complex.ofReal_im _).symm⟩
  have hP₁ := posSemidef_diag_sq_sub_mul_conjTranspose hT₁ (fun z : ↥ℒ => φ z.1)
  have hP₂ := posSemidef_diag_sq_sub_mul_conjTranspose hT₂ (fun z : ↥ℒ => φ' z.1)
  have hdecomp : 1 - layerThreeChannel T₁ T₂ φ φ' ψ * (layerThreeChannel T₁ T₂ φ φ' ψ)ᴴ =
      (Drem + (Matrix.diagonal (fun z : ↥ℒ => ((φ z.1 ^ 2 : ℝ) : ℂ)) -
        (Dφ * T₁) * (Dφ * T₁)ᴴ)) +
      (Matrix.diagonal (fun z : ↥ℒ => ((φ' z.1 ^ 2 : ℝ) : ℂ)) -
        (Dφ' * T₂) * (Dφ' * T₂)ᴴ) := by
    unfold layerThreeChannel
    rw [threeChannelMat_mul_conjTranspose]
    change 1 - ((Dφ * T₁) * (Dφ * T₁)ᴴ + (Dφ' * T₂) * (Dφ' * T₂)ᴴ + Dψ * Dψᴴ) = _
    ext z w
    have hDψ : (Dψ * Dψᴴ) z w =
        if z = w then ((ψ z.1 ^ 2 : ℝ) : ℂ) else 0 := by
      have hDψh : Dψᴴ = Dψ := by
        ext u v
        by_cases huv : u = v
        · subst huv; simp [Dψ]
        · simp [Dψ, huv, Ne.symm huv]
      rw [hDψh, Matrix.diagonal_mul_diagonal]
      by_cases hzw : z = w
      · subst hzw; simp; ring
      · simp [hzw]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, hDψ,
      Drem, Matrix.diagonal_apply]
    by_cases hzw : z = w
    · subst hzw; simp only [↓reduceIte]; push_cast; ring
    · simp only [hzw, ↓reduceIte]; ring
  rw [hdecomp]
  exact (hDrem.add hP₁).add hP₂

/-- Section 13.3 Naimark/Stinespring defect isometry `V_ℒ` on the layer `layer I I'`. -/
def layerDefectIso {I I' : Region d L}
    {T₁ : Matrix ↥(layer I I') ↥Iᶜ ℂ} (hT₁ : (1 - T₁ * T₁ᴴ).PosSemidef)
    {T₂ : Matrix ↥(layer I I') ↥I'ᶜ ℂ} (hT₂ : (1 - T₂ * T₂ᴴ).PosSemidef)
    (φ φ' ψ : Sites d L → ℝ)
    (hw : ∀ z ∈ layer I I', (φ z) ^ 2 + (ψ z) ^ 2 + (φ' z) ^ 2 ≤ 1) :
    Matrix (↥(layer I I') ⊕ ((↥Iᶜ ⊕ ↥I'ᶜ) ⊕ ↥(layer I I')))
      ((↥Iᶜ ⊕ ↥I'ᶜ) ⊕ ↥(layer I I')) ℂ :=
  defectIsometry (layerThreeChannel_contraction hT₁ hT₂ φ φ' ψ hw)

lemma layerDefectIso_isometry {I I' : Region d L}
    {T₁ : Matrix ↥(layer I I') ↥Iᶜ ℂ} (hT₁ : (1 - T₁ * T₁ᴴ).PosSemidef)
    {T₂ : Matrix ↥(layer I I') ↥I'ᶜ ℂ} (hT₂ : (1 - T₂ * T₂ᴴ).PosSemidef)
    (φ φ' ψ : Sites d L → ℝ)
    (hw : ∀ z ∈ layer I I', (φ z) ^ 2 + (ψ z) ^ 2 + (φ' z) ^ 2 ≤ 1) :
    (layerDefectIso hT₁ hT₂ φ φ' ψ hw)ᴴ * layerDefectIso hT₁ hT₂ φ φ' ψ hw = 1 :=
  defectIsometry_conjTranspose_mul_self _

@[simp] lemma layerDefectIso_inl_inl_inl {I I' : Region d L}
    {T₁ : Matrix ↥(layer I I') ↥Iᶜ ℂ} (hT₁ : (1 - T₁ * T₁ᴴ).PosSemidef)
    {T₂ : Matrix ↥(layer I I') ↥I'ᶜ ℂ} (hT₂ : (1 - T₂ * T₂ᴴ).PosSemidef)
    (φ φ' ψ : Sites d L → ℝ)
    (hw : ∀ z ∈ layer I I', (φ z) ^ 2 + (ψ z) ^ 2 + (φ' z) ^ 2 ≤ 1)
    (u : ↥(layer I I')) (y₁ : ↥Iᶜ) :
    layerDefectIso hT₁ hT₂ φ φ' ψ hw (Sum.inl u) (Sum.inl (Sum.inl y₁)) =
      (φ u.1 : ℂ) * T₁ u y₁ := by
  unfold layerDefectIso
  rw [defectIsometry_inl]
  simp [layerThreeChannel, threeChannelMat_inl_inl, Matrix.diagonal_mul]

@[simp] lemma layerDefectIso_inl_inl_inr {I I' : Region d L}
    {T₁ : Matrix ↥(layer I I') ↥Iᶜ ℂ} (hT₁ : (1 - T₁ * T₁ᴴ).PosSemidef)
    {T₂ : Matrix ↥(layer I I') ↥I'ᶜ ℂ} (hT₂ : (1 - T₂ * T₂ᴴ).PosSemidef)
    (φ φ' ψ : Sites d L → ℝ)
    (hw : ∀ z ∈ layer I I', (φ z) ^ 2 + (ψ z) ^ 2 + (φ' z) ^ 2 ≤ 1)
    (u : ↥(layer I I')) (y₂ : ↥I'ᶜ) :
    layerDefectIso hT₁ hT₂ φ φ' ψ hw (Sum.inl u) (Sum.inl (Sum.inr y₂)) =
      (φ' u.1 : ℂ) * T₂ u y₂ := by
  unfold layerDefectIso
  rw [defectIsometry_inl]
  simp [layerThreeChannel, threeChannelMat_inl_inr, Matrix.diagonal_mul]

@[simp] lemma layerDefectIso_inl_inr {I I' : Region d L}
    {T₁ : Matrix ↥(layer I I') ↥Iᶜ ℂ} (hT₁ : (1 - T₁ * T₁ᴴ).PosSemidef)
    {T₂ : Matrix ↥(layer I I') ↥I'ᶜ ℂ} (hT₂ : (1 - T₂ * T₂ᴴ).PosSemidef)
    (φ φ' ψ : Sites d L → ℝ)
    (hw : ∀ z ∈ layer I I', (φ z) ^ 2 + (ψ z) ^ 2 + (φ' z) ^ 2 ≤ 1)
    (u z₃ : ↥(layer I I')) :
    layerDefectIso hT₁ hT₂ φ φ' ψ hw (Sum.inl u) (Sum.inr z₃) =
      if u = z₃ then (ψ u.1 : ℂ) else 0 := by
  unfold layerDefectIso
  rw [defectIsometry_inl]
  simp [layerThreeChannel, threeChannelMat_inr, Matrix.diagonal_apply]

/-- Auxiliary Hilbert-space index type for `jointWaveFixed`. -/
abbrev JointAuxIdx (d : Dim) (L : ℕ) [NeZero L] (I I' : Region d L) (κ₁ κ₂ κ_A : Type) : Type :=
  κ₁ × κ₂ × Finset ↥(layer I I') ×
    Finset ((↥Iᶜ ⊕ ↥I'ᶜ) ⊕ ↥(layer I I')) × κ_A

/-- Product of spinor amplitudes `ξ(z)` across occupied sites `z ∈ layer I I' \ A_free`. -/
def layerSpinFactor {I I' : Region d L} (A_free : Region d L)
    (ξ : Sites d L → Spinor) (η₃ : TJConf ↥(layer I I')) : ℂ :=
  ∏ z : ↥(layer I I'),
    if z.1 ∈ A_free ∨ η₃ z = none then 1 else ξ z.1 ((η₃ z).getD 0)

/-- **Fixed-label Section 13.3 joint wave `jointWaveFixed`** on `TJConf (Sites d L)`. -/
def jointWaveFixed {I I' : Region d L} (hdisj : Disjoint I I')
    {κ₁ κ₂ κ_A : Type} [Fintype κ₁] [Fintype κ₂] [Fintype κ_A]
    (ψ₁ : κ₁ → TJConf ↥I → Fock ↥Iᶜ)
    (ψ₂ : κ₂ → TJConf ↥I' → Fock ↥I'ᶜ)
    {T₁ : Matrix ↥(layer I I') ↥Iᶜ ℂ} (hT₁ : (1 - T₁ * T₁ᴴ).PosSemidef)
    {T₂ : Matrix ↥(layer I I') ↥I'ᶜ ℂ} (hT₂ : (1 - T₂ * T₂ᴴ).PosSemidef)
    (φ φ' ψ : Sites d L → ℝ)
    (hw : ∀ z ∈ layer I I', (φ z) ^ 2 + (ψ z) ^ 2 + (φ' z) ^ 2 ≤ 1)
    {γ₀ : Matrix ↥(layer I I') ↥(layer I I') ℂ}
    (hγ₀ : γ₀.PosSemidef) (h1γ₀ : (1 - γ₀).PosSemidef)
    (A_free : Region d L)
    (η_free : Cfg ↥A_free → EuclideanSpace ℂ κ_A)
    (ξ : Sites d L → Spinor)
    (η : TJConf (Sites d L)) :
    EuclideanSpace ℂ (JointAuxIdx d L I I' κ₁ κ₂ κ_A) :=
  let mix := seaInput hγ₀ h1γ₀
  let wS := seaWeight mix
  let FS := seaDet mix
  let V_ℒ := layerDefectIso hT₁ hT₂ φ φ' ψ hw
  WithLp.toLp 2 fun idx =>
    if Disjoint (holes η) A_free then
      (triGauge hdisj η : ℂ) *
        (Real.sqrt (wS idx.2.2.1) : ℂ) *
        unwrapWedge
          (secondQuant V_ℒ
            (fockWedge
              (fockWedge
                (parityPow (holes (restrConf I' η)).card (ψ₁ idx.1 (restrConf I η)))
                (ψ₂ idx.2.1 (restrConf I' η)))
              (FS idx.2.2.1)))
          (holes (restrConf (layer I I') η))
          idx.2.2.2.1 *
        layerSpinFactor A_free ξ (restrConf (layer I I') η) *
        η_free (fun z : ↥A_free => (η z.1).getD 0) idx.2.2.2.2
    else 0

/-- Definite total hole count on each index `i : κ` of an exterior-Fock representation. -/
def HasFixedHoleSector {W₁ W₂ κ : Type*} [Fintype W₁] [DecidableEq W₁] [Fintype W₂]
    (ψ₀ : κ → TJConf W₁ → Fock W₂) : Prop :=
  ∀ i : κ, ∃ h : ℕ, ∀ (ζ : TJConf W₁) (Y : Finset W₂),
    ψ₀ i ζ Y ≠ 0 → (holes ζ).card + Y.card = h

lemma HasFixedHoleSector.inner_eq_zero_of_card_ne
    {W₁ W₂ κ : Type*} [Fintype W₁] [DecidableEq W₁] [Fintype W₂]
    {ψ₀ : κ → TJConf W₁ → Fock W₂} (hsec : HasFixedHoleSector ψ₀)
    (i : κ) {ζ ζ' : TJConf W₁} (hne : (holes ζ).card ≠ (holes ζ').card) :
    ⟪ψ₀ i ζ, ψ₀ i ζ'⟫_ℂ = 0 := by
  obtain ⟨h, hh⟩ := hsec i
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun Y _ => ?_
  simp only [RCLike.inner_apply]
  by_cases h1 : ψ₀ i ζ Y = 0
  · simp [h1]
  · have h2 : ψ₀ i ζ' Y = 0 := by
      by_contra h2
      have e1 := hh ζ Y h1
      have e2 := hh ζ' Y h2
      omega
    simp [h2]

lemma HasFixedHoleSector.inner_annihilate_eq_zero
    {W₁ W₂ κ : Type*} [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    {ψ₀ : κ → TJConf W₁ → Fock W₂} (hsec : HasFixedHoleSector ψ₀)
    (i : κ) (ζ : TJConf W₁) (y : W₂) :
    ⟪ψ₀ i ζ, annihilate y (ψ₀ i ζ)⟫_ℂ = 0 := by
  obtain ⟨h, hh⟩ := hsec i
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun Y _ => ?_
  simp only [RCLike.inner_apply, annihilate_apply]
  by_cases hy : y ∈ Y
  · simp [hy]
  · by_cases h1 : ψ₀ i ζ Y = 0
    · simp [h1]
    · have h2 : ψ₀ i ζ (insert y Y) = 0 := by
        by_contra h2
        have e1 := hh ζ Y h1
        have e2 := hh ζ (insert y Y) h2
        rw [Finset.card_insert_of_notMem hy] at e2
        omega
      simp [hy, h2]

/-- Total squared norm of an exterior-Fock representation `ψ₀ : κ → TJConf W₁ → Fock W₂`. -/
def nsqSide {W₁ W₂ κ : Type*} [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [Fintype κ]
    (ψ₀ : κ → TJConf W₁ → Fock W₂) : ℝ :=
  ∑ ζ : TJConf W₁, ∑ i : κ, ‖ψ₀ i ζ‖ ^ 2

/-- Real part of the reduced density matrix on `W₁` of an exterior-Fock representation `ψ₀`. -/
def sideReducedDensity {W₁ W₂ κ : Type*} [Fintype W₂] [Fintype κ]
    (ψ₀ : κ → TJConf W₁ → Fock W₂) (ζ ζ' : TJConf W₁) : ℝ :=
  ∑ i : κ, (⟪ψ₀ i ζ, ψ₀ i ζ'⟫_ℂ).re

/-- Modulated texture spinor `(φ G)(Y; z) = (φ(z) * (T u)(Y; z)) • star (ξ(z))` of Section 10 & 13.3. -/
def modTexVec {E_reg : Region d L} {I I' : Region d L}
    (φ : Sites d L → ℝ) (T : Matrix ↥(layer I I') ↥E_reg ℂ)
    (ξ : Sites d L → Spinor) (u : Fock ↥E_reg) (Y : Finset ↥E_reg) (z : ↥(layer I I')) :
    Spinor :=
  ((φ z.1 : ℂ) * ∑ y : ↥E_reg, T z y * (annihilate y u) Y) • star (ξ z.1)

/-- Two-site spinor-weighted sea bond energy form `(γs y y + γs x x - ip (ξ y) (ξ x) γs y x - ip (ξ x) (ξ y) γs x y).re`
for `γs u w = ψ(u) * γ₀(u, w) * ψ(w)`. -/
def seaPairForm {I I' : Region d L}
    (ψ : Sites d L → ℝ) (γ₀ : Matrix ↥(layer I I') ↥(layer I I') ℂ)
    (ξ : Sites d L → Spinor) (x y : ↥(layer I I')) : ℝ :=
  let γs : ↥(layer I I') → ↥(layer I I') → ℂ :=
    fun u w => (ψ u.1 : ℂ) * γ₀ u w * (ψ w.1 : ℂ)
  (γs y y + γs x x - ip (ξ y.1) (ξ x.1) * γs y x - ip (ξ x.1) (ξ y.1) * γs x y).re

/-- Section 11 sum (ii) boundary cost on one edge `(x, y)` with `x ∈ W` and `y ∈ Wᶜ`,
including the `x, y ∉ X̂` covariant spinor-coupling term and both 2-hole terms (`y ∈ X̂` and `x ∈ X̂`). -/
def boundaryEdgeCost {W : Region d L} {κ : Type*} [Fintype κ]
    (ψ₀ : κ → TJConf ↥W → Fock ↥Wᶜ) (ξ : Sites d L → Spinor)
    (x y : Sites d L) (hx : x ∈ W) (hy : y ∈ Wᶜ) : ℝ :=
  let x_W : ↥W := ⟨x, hx⟩
  let y_E : ↥Wᶜ := ⟨y, hy⟩
  ∑ ζ : TJConf ↥W,
    if ζ x_W = none then
      let X_W := (holes ζ).erase x_W
      (∑ i : κ, ∑ Y_E : Finset ↥Wᶜ,
        if y_E ∈ Y_E then
          ‖ψ₀ i ζ Y_E‖ ^ 2
        else
          ∑ τ : Fin 2,
            ‖((-1 : ℂ) ^ X_W.card) *
                (annihilate y_E (ψ₀ i (Function.update ζ x_W (some τ)))) Y_E -
              ξ y τ * ((jwSign x_W X_W : ℂ) * ψ₀ i ζ Y_E)‖ ^ 2) +
      (∑ i : κ, ‖annihilate y_E (ψ₀ i ζ)‖ ^ 2)
    else 0

/-- Singlet expectation on a subregion `D ⊆ A_free` carried by the normalized spin state `η_free`. -/
def freeRegionSinglets (A_free D : Region d L)
    {κ_A : Type} [Fintype κ_A] (η_free : Cfg ↥A_free → EuclideanSpace ℂ κ_A) : ℝ :=
  (∑ e ∈ bonds d L D,
    if hm : e.1 ∈ A_free ∧ e.2 ∈ A_free then
      ∑ τ : Cfg ↥A_free,
        ‖η_free (swapCfg ⟨e.1, hm.1⟩ ⟨e.2, hm.2⟩ τ) - η_free τ‖ ^ 2 / 4
    else 0) / 2

end FixedJointConstruction

end JointState
end WeakExchange
