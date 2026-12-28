-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointHotCutFock
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.JointHotCut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open JointState HotCubes
open scoped InnerProductSpace ComplexConjugate
variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {p : Finset B → ℝ} (hp : ∀ A, p A * p A = 1)
    (σ : Fin 2) (θ : B → ℝ) (u : TJConf B → Fock E)

lemma neg_pow_sq (n : ℕ) : (-1:ℝ)^n * (-1:ℝ)^n = 1 := by rw [← mul_pow]; simp

omit [DecidableEq E] in
lemma twist_inner {r : ℝ} (hr : r*r = 1) (n : ℕ) (v w : Fock E) :
    ⟪twist r n v,twist r n w⟫_ℂ = ⟪v,w⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun Y _ => ?_
  have hh : parity n Y.card * parity n Y.card = 1 := by
    rw [parity,← mul_pow,neg_pow_sq,one_pow]
  have ht : ((r * parity n Y.card : ℝ) : ℂ) * ((r * parity n Y.card : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul,mul_mul_mul_comm,hr,hh,one_mul,Complex.ofReal_one]
  simp only [twist,WithLp.ofLp_toLp,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  linear_combination (w Y * conj (v Y)) * ht

omit [DecidableEq E] in
lemma twist_norm {r : ℝ} (hr : r*r = 1) (n : ℕ) (v : Fock E) :
    ‖twist r n v‖^2 = ‖v‖^2 := by
  have h := twist_inner hr n v v
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,Complex.ofReal_pow]
  exact h

lemma annihilate_scaled_twist (y : E) (c r : ℝ) (n : ℕ) (v : Fock E) :
    annihilate y (c • twist r n v) =
      ((c * (-1)^n : ℝ) : ℂ) • twist r n (annihilate y v) := by
  ext Y
  by_cases hy : y ∈ Y
  · simp [annihilate_apply,twist,hy]
  simp only [annihilate_apply,ite_eq_right hy,twist,PiLp.smul_apply,
    Complex.real_smul,smul_eq_mul,parity,Finset.card_insert_of_notMem hy,pow_succ,mul_pow]
  push_cast
  ring

lemma exterior_inner {r : ℝ} (hr : r*r = 1) (n : ℕ) (c : ℝ) (y z : E) (v : Fock E) :
    ⟪annihilate y (c • twist r n v),annihilate z (c • twist r n v)⟫_ℂ =
      c^2 • ⟪annihilate y v,annihilate z v⟫_ℂ := by
  rw [annihilate_scaled_twist,annihilate_scaled_twist,inner_smul_left,
    inner_smul_right,twist_inner hr,Complex.conj_ofReal,← mul_assoc,← Complex.ofReal_mul,
    mul_mul_mul_comm c,neg_pow_sq,mul_one,Complex.real_smul,sq]

omit [DecidableEq E] in
include hp in
lemma trace_cut (F : Fock E → ℝ) (hz : F 0 = 0)
    (ht : ∀ (r : ℝ), r*r = 1 → ∀ (n : ℕ) (c : ℝ) (v : Fock E),
      F (c • twist r n v) = c^2 * F v) :
    ∑ A, ∑ a, F (cut p σ θ u A a) = ∑ a, F (u a) := by
  have he (A : Finset B) (a : TJConf B) :
      F (cut p σ θ u A a) = if ValidRemoval σ A a then
        remWeight θ A a ^ 2 * F (u (unfillHoles A a)) else 0 := by
    rw [cut]
    split
    · rw [ht _ (hp A),mul_pow,sq (remSign _ _ _),remSign_sq_eq_one,one_mul]
    · exact hz
  simp_rw [he,sum_validRemoval_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_filter, show (Finset.univ.filter fun A : Finset B => A ⊆ holes a) =
    (holes a).powerset by ext; simp [Finset.mem_powerset]]
  refine Eq.trans ?_ ((congrArg (· * F (u a)) (sum_powerset_sin_cos_sq θ (holes a))).trans
    (one_mul _))
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [unfillHoles_fillHoles σ (Finset.mem_powerset.mp hA),remWeight,holes_fillHoles]

omit [DecidableEq E] in
include hp in
lemma mass_cut : ∑ A, ∑ a, ‖cut p σ θ u A a‖^2 = ∑ a, ‖u a‖^2 := by
  refine trace_cut hp σ θ u (fun v => ‖v‖^2) (by simp) fun r hr n c v => ?_
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,twist_norm hr]

include hp in
lemma outer_cut (y : E) (t : ℂ) :
    ∑ A, outerWeight y t (cut p σ θ u A) = outerWeight y t u := by
  refine trace_cut hp σ θ u (fun v => ‖t • annihilate y v‖^2) (by simp)
    fun r hr n c v => ?_
  rw [annihilate_scaled_twist,norm_smul,norm_smul,norm_smul,mul_pow,mul_pow,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,sq ((-1:ℝ)^n),neg_pow_sq,twist_norm hr]
  ring

omit [DecidableEq E] in
include hp in
lemma inside_cut (x : B) :
    ∑ A, sideWeight x (cut p σ θ u A) = Real.cos (θ x)^2 * sideWeight x u := by
  have he (a : TJConf B) (A : Finset B) :
      ‖cut p σ θ u A a‖^2 = ‖removeHoles (stdSign B) σ θ u a A‖^2 := by
    rw [norm_removeHoles_apply_sq,cut]
    split
    · rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_pow,sq (remSign _ _ _),
        remSign_sq_eq_one,one_mul,twist_norm (hp A)]
    · simp
  refine Eq.trans ?_ (siteWt_removeHoles (stdSign B) σ θ u x)
  unfold sideWeight Exclusion.siteWt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a x = none
  · simp only [ite_eq_left ha,he]
    rw [PiLp.norm_sq_eq_of_L2]
  · simp [ha]

end WeakExchange.JointHotCut
