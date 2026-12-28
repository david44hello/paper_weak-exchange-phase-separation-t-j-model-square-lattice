-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointHotCutChannels
public import WeakExchange.JointHotCutExchange
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.JointHotCut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open JointState HotCubes
open HubbardTexture (sq2)
open MeasureTheory
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesBalance {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L] {I J : Region d L}
    {τ R : ℝ} {P : Finset (Region d L)} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {w ς : ℝ} {kc : ℕ} {P' : Finset (Region d L)} {ι' κ' : Type}
    [Fintype ι'] [DecidableEq ι'] [Fintype κ'] {K H : Type} [Fintype H]
    {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}
    (G : Gluing R w ς kc s r K H) (S : Region d L) (σ : Fin 2)

open CrudeApply.Strip

/-- Exact first-channel price remaining after the near strip and interface
were isolated. Only the original exterior amplitudes are used. -/
def leftPrice (s : Side I τ P ι κ) (J : Region d L) (R w ς ζ μ : ℝ) (kc : ℕ)
    (S : Region d L) (ω : ReadSpace I τ P ι) :=
  R^2 * (firstGrad s R w ς kc S ω - maskedNear s s R w ζ ς kc S ω) -
    μ * s.measuredMass ς kc ω (layer I J) (keep s R w S ω)

/-- Kinetic and chemical terms outside the interiors, less the two
first-side hopping terms already priced by the hot-cube estimate. -/
def remainder (R ζ μ : ℝ) (I J : Region d L)
    (f : TJConf (Sites d L) → EuclideanSpace ℂ κ) :=
  R^2 * (kinetic d Finset.univ f - kinetic d I f - kinetic d J f -
    (nearHops R ζ I f + hops (boundary d L I) f)) - μ * occupation d (layer I J) f

lemma remainder_int {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {F : Ω → TJConf (Sites d L) → EuclideanSpace ℂ κ}
    {Ξ : TJConf (Sites d L) → EuclideanSpace ℂ κ'} (h : Resolves ν F Ξ) (R ζ μ : ℝ)
    (I J : Region d L) :
    Integrable (fun ω => remainder R ζ μ I J (F ω)) ν ∧
    (∫ ω, remainder R ζ μ I J (F ω) ∂ν) = remainder R ζ μ I J Ξ := by
  have hn : Integrable (fun ω => occupation d (layer I J) (F ω)) ν := by
    unfold occupation
    refine integrable_finsetSum _ fun a _ => ?_
    simpa only [real_inner_self_eq_norm_sq] using
      (integrable_inner_real_of_complex h.2.2.2.2.1 a a).const_mul ((holes a ∩ layer I J).card:ℝ)
  have hk : Integrable (fun ω => kinetic d Finset.univ (F ω) - kinetic d I (F ω) -
      kinetic d J (F ω)) ν :=
    ((h.integrable_kinetic Finset.univ).sub (h.integrable_kinetic I)).sub (h.integrable_kinetic J)
  obtain ⟨hi,hi'⟩ := hops_int h (Crude.nearSurfaceBonds d L I Finset.univ (4*ζ*R))
  obtain ⟨hj,hj'⟩ := hops_int h (boundary d L I)
  have ha : Integrable (fun ω => nearHops R ζ I (F ω) + hops (boundary d L I) (F ω)) ν :=
    hi.add hj
  have ht : Integrable (fun ω => kinetic d Finset.univ (F ω) - kinetic d I (F ω) -
      kinetic d J (F ω) - (nearHops R ζ I (F ω) + hops (boundary d L I) (F ω))) ν := hk.sub ha
  refine ⟨(ht.const_mul _).sub (hn.const_mul _),?_⟩
  unfold remainder
  rw [integral_sub (ht.const_mul _) (hn.const_mul _),integral_const_mul,integral_const_mul,
    integral_sub hk ha,← h.kinetic_excess I J,← h.2.1]
  unfold nearHops
  rw [integral_add hi hj,hi',hj']

theorem remainder_at {ζ : ℝ} (hz : 4*ζ+1/R ≤ 1) (μ : ℝ) (hs : SectorMixture r.wave)
    (ω : ReadPair I J τ P P' ι ι') :
    remainder R ζ μ I J (trial G S σ ω) =
      r.mass ω.2 * leftPrice s J R w ς ζ μ kc S ω.1 +
      s.mass ω.1 * Gluing.sidePrice r I J R w ς μ kc ω.2 + G.seaPrice μ ω := by
  have hn : nearHops R ζ I (trial G S σ ω) =
      r.mass ω.2 * maskedNear s s R w ζ ς kc S ω.1 := by
    rw [maskedNear,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ he => trial_near G S σ ω hs hz he
  rw [remainder,kinetic_at G S σ ω hs,count_at G S σ ω hs,hn,leftPrice,Gluing.sidePrice,
    Gluing.seaPrice]
  ring

/-- A signed first price can be recovered from an integrable total by
subtracting the two known prices and integrating out the opposite readings. -/
lemma separate {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {ρ : Measure Y} [SigmaFinite ν] [SigmaFinite ρ]
    {m a : X → ℝ} {n b : Y → ℝ} {t c : X × Y → ℝ}
    (hm : Integrable m ν) (hm' : (∫ x, m x ∂ν) = 1) (hn' : (∫ y, n y ∂ρ) = 1)
    (ht : Integrable t (ν.prod ρ)) (hb : Integrable b ρ) (hc : Integrable c (ν.prod ρ))
    (he : ∀ p : X × Y, t p = n p.2*a p.1 + m p.1*b p.2 + c p) :
    Integrable a ν ∧ (∫ p, t p ∂ν.prod ρ) = (∫ x, a x ∂ν) + (∫ y, b y ∂ρ) +
      (∫ p, c p ∂ν.prod ρ) := by
  have hd := hm.mul_prod hb
  have ha : Integrable (fun p : X × Y => a p.1 * n p.2) (ν.prod ρ) := by
    refine ((ht.sub hc).sub hd).congr (ae_of_all _ fun p => ?_)
    simp only [Pi.sub_apply,he]
    ring
  constructor
  · refine ha.integral_prod_left.congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [integral_const_mul,hn',mul_one]
  · have he' : t = fun p : X × Y => a p.1*n p.2 + m p.1*b p.2 + c p :=
      funext fun p => by rw [he,mul_comm (n p.2)]
    have hf : Integrable (fun p : X × Y => a p.1*n p.2 + m p.1*b p.2) (ν.prod ρ) := ha.add hd
    rw [he',integral_add hf hc,integral_add ha hd,integral_prod_mul,integral_prod_mul,
      hm',hn',mul_one,one_mul]

theorem balance {ζ : ℝ} (hz : 4*ζ+1/R ≤ 1) (μ : ℝ) (hτ : 0 < τ) (hs : SectorMixture r.wave)
    {new : Output d L}
    (hnew : Resolves (Gluing.productMeasure I J τ P P' ι ι') (trial G S σ) new) :
    let ν := readMeasure I τ P ι
    let ρ := readMeasure J τ P' ι'
    Integrable (leftPrice s J R w ς ζ μ kc S) ν ∧
    Integrable (Gluing.sidePrice r I J R w ς μ kc) ρ ∧ Integrable (G.seaPrice μ) (ν.prod ρ) ∧
    remainder R ζ μ I J new =
      (∫ ω, leftPrice s J R w ς ζ μ kc S ω ∂ν) +
      (∫ ω, Gluing.sidePrice r I J R w ς μ kc ω ∂ρ) + (∫ ω, G.seaPrice μ ω ∂ν.prod ρ) := by
  intro ν ρ
  have := readMeasure_sigma I τ P ι
  have := readMeasure_sigma J τ P' ι'
  obtain ⟨_,_,_,_,_,_,_,_,_,hb,hc,_,_,hq,he,_⟩ := G.lemma_13_1 hτ hs
  have hi : Integrable (Gluing.sidePrice r I J R w ς μ kc) ρ := (hq.const_mul _).sub (hb.const_mul _)
  have hj : Integrable (G.seaPrice μ) (ν.prod ρ) := (he.const_mul _).sub (hc.const_mul _)
  obtain ⟨ht,hT⟩ := remainder_int hnew R ζ μ I J
  obtain ⟨ha,h⟩ := separate (a := leftPrice s J R w ς ζ μ kc S)
    (s.normal hτ).1 (s.normal hτ).2 (r.normal hτ).2 ht hi hj (remainder_at G S σ hz μ hs)
  exact ⟨ha,hi,hj,hT.symm.trans h⟩

end WeakExchange.JointHotCut
