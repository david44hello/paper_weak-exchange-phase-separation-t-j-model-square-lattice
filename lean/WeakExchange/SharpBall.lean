-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ConstantSpin
public import WeakExchange.BalancedLimitDispersion
import all HubbardFerro.Typical.Section41Front
import Mathlib

/-! # Exact ball multiplier and continuum normalization -/

@[expose] public section
noncomputable section
namespace WeakExchange.Tails
open HubbardCoexistence HubbardFerro HubbardFerro.Assembly MeasureTheory Filter
open HubbardTexture (TorMom Mom)
open scoped Matrix Topology ENNReal

variable {d : Dim} {R b : ℝ}

def ballProfile (d : Dim) (R b : ℝ) (p : TorMom d.toNat) : ℝ :=
  if ‖Balanced.rescaledMom d R p‖ ^ 2 < b then 1 else 0

lemma ballProfile_integrable (d : Dim) (hR : 0 < R) (b : ℝ) :
    Integrable (ballProfile d R b) := by
  have := unitAddTorus_isProbabilityMeasure (Fin d.toNat)
  exact (integrable_const (1:ℝ)).indicator (measurableSet_lt
    ((Balanced.rescaledMom_measurable d hR).norm.pow_const 2) measurable_const)

private lemma ball_change {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hR : 0 < R) (hb : 0 < b) (hbR : b < (Real.pi * R)^2)
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (g : Mom d.toNat → E) (hg : Measurable g) :
    (R ^ d.toNat) • (∫ p : TorMom d.toNat, if ‖Balanced.rescaledMom d R p‖^2 < b then
      g (Balanced.rescaledMom d R p) else 0) =
      ∫ q : Mom d.toNat, (if ‖q‖^2 < b then g q else 0) ∂(HubbardPlane.momMeasure d.toNat) := by
  let F := fun q : Mom d.toNat => if ‖q‖^2 < b then g q else 0
  have hf : Measurable F := hg.ite (measurableSet_lt
    (measurable_id.norm.pow_const 2) measurable_const) measurable_const
  have he : Balanced.rescaledMom d R = txD d (R ^ (-2:ℤ)) := by
    rw [zpow_neg,zpow_two,← sq]
    cases d <;> rfl
  have hm := map_txD d hR
  rw [← he] at hm
  change (R ^ d.toNat) • (∫ p, F (Balanced.rescaledMom d R p)) =
    ∫ q, F q ∂(HubbardPlane.momMeasure d.toNat)
  rw [← integral_map (Balanced.rescaledMom_measurable d hR).aemeasurable
    hf.aestronglyMeasurable,hm, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_smul,mul_inv_cancel₀ (by positivity),one_smul]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_
  exact ite_eq_right (fun h => hq (ball_subset_boxSD d hb hR hbR h))

lemma ballProfile_mass (d : Dim) (hR : 0 < R) (hb : 0 < b) (hbR : b < (Real.pi * R)^2) :
    R ^ d.toNat * (∫ p, ballProfile d R b p) = fermiDensity d b := by
  rw [← momMeasure_ball_eq_fermiDensity d hb]
  exact ball_change hR hb hbR (fun _ => (1:ℝ)) measurable_const

lemma ballProfile_phase (d : Dim) (hR : 0 < R) (hb : 0 < b) (hbR : b < (Real.pi * R)^2)
    (z : Lattice d) :
    (∫ p, (UnitAddTorus.mFourier z p : ℂ) * (ballProfile d R b p : ℂ)) =
      fermiKernel d b (fun j => (z j : ℝ) / R) / (R:ℂ)^d.toNat := by
  let e := fun q : Mom d.toNat =>
    Complex.exp (Complex.I * ((∑ j : Fin d.toNat, q j * ((z j : ℝ) / R) : ℝ) : ℂ))
  have he : Measurable e :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_finsetSum _ fun j _ => (EuclideanSpace.proj j).continuous.mul continuous_const)))).measurable
  have heq : Balanced.rescaledMom d R = txD d (R ^ (-2:ℤ)) := by
    rw [zpow_neg,zpow_two,← sq]
    cases d <;> rfl
  have h := ball_change hR hb hbR e he
  rw [Complex.real_smul,Complex.ofReal_pow] at h
  rw [eq_div_iff (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hR.ne')),mul_comm]
  refine Eq.trans ?_ h
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [ballProfile,mFourier_eq_exp_txD d hR z p,← heq]
  unfold e
  split <;> simp

def latticeBall (A : Finset (Lattice d)) (R b : ℝ) (ξ : Fin 2 → ℂ) :
    Matrix (↥A × Fin 2) (↥A × Fin 2) ℂ :=
  Matrix.of fun i j => rankOneProj ξ i.2 j.2 *
    fermiKernel d b (fun a => ((i.1.val a - j.1.val a : ℤ) : ℝ) / R) / (R : ℂ)^d.toNat

lemma sea_ballProfile (A : Finset (Lattice d)) (ξ : Fin 2 → ℂ) (hR : 0 < R)
    (hb : 0 < b) (hbR : b < (Real.pi * R)^2) :
    sea A (ballProfile d R b) ξ = latticeBall A R b ξ := by
  ext i j
  simp only [sea,latticeBall,Matrix.of_apply,ballProfile_phase d hR hb hbR,Pi.sub_apply]
  ring

end WeakExchange.Tails
