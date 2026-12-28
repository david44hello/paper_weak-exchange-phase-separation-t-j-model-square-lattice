-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointStateFermion
public import HubbardDoping.Main.Bridge
public import HubbardDoping.Body.Labels
import Mathlib

/-! # Inner products of two exterior label amplitudes -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys MeasureTheory
open HubbardDoping (holeVec holeVec_dummy sum_sqn_holeVec)
open HubbardDoping.Body (ampl allMeasure integral_ampl)
open HubbardDoping.Spin (Label)
open scoped InnerProductSpace

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  (cell : V → ι) (f g : TJConf V → ℂ)

def exteriorAmp (cell : V → ι) (f : TJConf V → ℂ) (ω : ι → Label V) : Fock V :=
  WithLp.toLp 2 fun Y => ampl cell Y ω (holeVec f Y)

lemma exteriorAmp_add (ω : ι → Label V) :
    exteriorAmp cell (f+g) ω = exteriorAmp cell f ω + exteriorAmp cell g ω := by
  ext Y
  change ampl cell Y ω (holeVec (f+g) Y) =
    ampl cell Y ω (holeVec f Y) + ampl cell Y ω (holeVec g Y)
  unfold ampl
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [holeVec, Pi.add_apply]
  split <;> simp [mul_add]

lemma exteriorAmp_norm :
    Integrable (fun ω => ‖exteriorAmp cell f ω‖ ^ 2) (allMeasure V ι) ∧
    (∫ ω, ‖exteriorAmp cell f ω‖ ^ 2 ∂allMeasure V ι) = nsq f := by
  have hi := fun Y => integral_ampl cell Y (holeVec f Y) (holeVec_dummy f Y)
  have he (ω) : ‖exteriorAmp cell f ω‖ ^ 2 = ∑ Y, ‖ampl cell Y ω (holeVec f Y)‖ ^ 2 :=
    PiLp.norm_sq_eq_of_L2 _ _
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun Y _ => (hi Y).1),?_⟩
  rw [integral_finsetSum _ (fun Y _ => (hi Y).1),
    Finset.sum_congr rfl (fun Y _ => (hi Y).2),sum_sqn_holeVec]

lemma complex_re_inner_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) :
    (⟪u,v⟫_ℂ).re = (‖u+v‖^2 - ‖u‖^2 - ‖v‖^2)/2 := by
  have h := norm_add_sq (𝕜 := ℂ) u v
  rw [RCLike.re_to_complex] at h
  linarith

theorem exteriorAmp_inner :
    Integrable (fun ω => (⟪exteriorAmp cell f ω,exteriorAmp cell g ω⟫_ℂ).re)
      (allMeasure V ι) ∧
    (∫ ω, (⟪exteriorAmp cell f ω,exteriorAmp cell g ω⟫_ℂ).re ∂allMeasure V ι) =
      ∑ η, (⟪f η,g η⟫_ℂ).re := by
  obtain ⟨hi,he⟩ := exteriorAmp_norm cell f
  obtain ⟨hj,hf⟩ := exteriorAmp_norm cell g
  obtain ⟨hk,hg⟩ := exteriorAmp_norm cell (f+g)
  simp_rw [complex_re_inner_add,← exteriorAmp_add]
  refine ⟨((hk.sub hi).sub hj).div_const _,?_⟩
  have hki : Integrable (fun ω => ‖exteriorAmp cell (f+g) ω‖^2 - ‖exteriorAmp cell f ω‖^2)
      (allMeasure V ι) := hk.sub hi
  rw [integral_div,integral_sub hki hj,integral_sub hk hi,hg,he,hf]
  simp only [nsq,Pi.add_apply,← Finset.sum_sub_distrib,Finset.sum_div]

variable {κ : Type} [Fintype κ]

/-- Summing over the purifying index retains the real part of the off-diagonal matrix
entry, including both vacancy signs, with no condition on the hole number. -/
theorem exteriorAmp_matrix (u v : TJConf V → EuclideanSpace ℂ κ) (s t : TJConf V → ℝ) :
    let F := fun (i : κ) (η : TJConf V) => (s η:ℂ) * u η i
    let G := fun (i : κ) (η : TJConf V) => (t η:ℂ) * v η i
    let D := fun ω => ∑ i : κ, (⟪exteriorAmp cell (F i) ω,exteriorAmp cell (G i) ω⟫_ℂ).re
    Integrable D (allMeasure V ι) ∧
    (∫ ω, D ω ∂allMeasure V ι) = ∑ η, s η * t η * ⟪u η,v η⟫_ℝ := by
  intro F G D
  have hi := fun i => exteriorAmp_inner cell (F i) (G i)
  refine ⟨integrable_finsetSum _ (fun i _ => (hi i).1),?_⟩
  unfold D
  rw [integral_finsetSum _ (fun i _ => (hi i).1),Finset.sum_congr rfl (fun i _ => (hi i).2),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [F,G,Complex.inner,RCLike.inner_apply]
  simp [Complex.mul_re,Complex.mul_im]
  ring

/-- Tensor product of a resolved marginal with an independent unit
label family. The other marginal follows with the factors exchanged. -/
lemma independent_marginals {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {ρ : Measure Y} [SFinite ν] [SFinite ρ]
    {m a : X → ℝ} {n b : Y → ℝ} (hm : Integrable m ν) (hn : Integrable n ρ)
    (h₁ : (∫ x, m x ∂ν) = 1) (h₂ : (∫ y, n y ∂ρ) = 1)
    (ha : Integrable a ν) (hb : Integrable b ρ) :
    Integrable (fun z : X × Y => n z.2 * a z.1) (ν.prod ρ) ∧
    Integrable (fun z : X × Y => m z.1 * b z.2) (ν.prod ρ) ∧
    (∫ z : X × Y, n z.2 * a z.1 ∂ν.prod ρ) = (∫ x, a x ∂ν) ∧
    (∫ z : X × Y, m z.1 * b z.2 ∂ν.prod ρ) = (∫ y, b y ∂ρ) := by
  simp_rw [mul_comm (n _) (a _)]
  exact ⟨ha.mul_prod hn,hm.mul_prod hb,by rw [integral_prod_mul,h₂,mul_one],
    by rw [integral_prod_mul,h₁,one_mul]⟩

end WeakExchange.JointState
