-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeApplyReturn
public import WeakExchange.JointDeep
import Mathlib

/-! # Intertwining the coherent spin projector under inclusion of the exterior -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply.Strip

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney JointState Reading
open scoped ComplexConjugate Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma site_apply (x : V) (m : Matrix (Fin 2) (Fin 2) ℂ)
    (v : Cfg V → ℂ) (σ : Cfg V) :
    (siteOp x m *ᵥ v) σ = ∑ i, m (σ x) i * v (Function.update σ x i) := by
  unfold Matrix.mulVec dotProduct
  have h (i : Fin 2) : m (σ x) i * v (Function.update σ x i) =
      ∑ τ, if τ = Function.update σ x i then m (σ x) i * v τ else 0 := by simp
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [siteOp,Matrix.of_apply]
  by_cases ht : ∀ y, y ≠ x → σ y = τ y
  · have he : τ = Function.update σ x (τ x) := by
      funext y
      by_cases hy : y = x
      · simp [hy]
      · simp [hy,ht y hy]
    rw [ite_eq_left ht,Finset.sum_eq_single (τ x),ite_eq_left he]
    · intro i _ hi
      exact ite_eq_right fun hτ => hi (by rw [hτ]; simp)
    · simp
  · rw [ite_eq_right ht,zero_mul]
    symm
    refine Finset.sum_eq_zero fun i _ => ite_eq_right fun hτ => ht fun y hy => ?_
    rw [hτ,Function.update_of_ne hy]

variable (E : Finset V)

/-- Pull exterior spin functions back along restriction of configurations. -/
def pull : Matrix (Cfg V) (Cfg ↥E) ℂ :=
  Matrix.of fun σ τ => if τ = (fun x => σ x.val) then 1 else 0

omit [Fintype V] in
lemma pull_apply (v : Cfg ↥E → ℂ) (σ : Cfg V) :
    (pull E *ᵥ v) σ = v (fun x => σ x.val) := by
  simp [pull, Matrix.mulVec,dotProduct]

lemma site_pull (x : ↥E) (m : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp x.val m * pull E = pull E * siteOp x m := by
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  funext σ
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, site_apply,pull_apply,site_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pull_apply]
  congr 2
  funext y
  by_cases hy : y = x
  · simp [hy]
  · simp [hy,show y.val ≠ x.val from fun he => hy (Subtype.ext he)]

lemma total_pull (D : Finset ↥E) :
    totSq (upSet E D) * pull E = pull E * totSq D := by
  have h (a) : spinA (upSet E D) a * pull E = pull E * spinA D a := by
    rw [spinA,spinA,upSet,Finset.sum_map,Matrix.sum_mul,Matrix.mul_sum]
    exact Finset.sum_congr rfl fun x _ => site_pull E x _
  rw [totSq,totSq,Matrix.sum_mul,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_assoc,h,← Matrix.mul_assoc,h,Matrix.mul_assoc]

lemma proj_pull (D : Finset ↥E) (k : ℕ) :
    spinProj (upSet E D) k * pull E = pull E * spinProj D k :=
  matrix_cfc_intertwine _ (totSq_isSelfAdjoint _) (totSq_isSelfAdjoint _) _ (total_pull E D)

omit [Fintype V] in
lemma prod_pull (D : Finset ↥E) (p : Label ↥E) :
    prodVec (upSet E D) (dirVec (upLabel E p).1) (upLabel E p).2 =
      pull E *ᵥ prodVec D (dirVec p.1) p.2 := by
  funext σ
  rw [pull_apply]
  change prodVec (upSet E D) (dirVec p.1) (upSet E p.2) σ = _
  rw [prodVec, upSet,Finset.prod_map,prodVec]
  refine Finset.prod_congr rfl fun y _ => ?_
  have hm : y.val ∈ upSet E p.2 ↔ y ∈ p.2 := Finset.mem_map' _
  change flipVec (dirVec p.1) (upSet E p.2) y.val (σ y.val) = flipVec (dirVec p.1) p.2 y (σ y.val)
  simp only [flipVec,hm]

theorem cell_pull (D : Finset ↥E) (p : Label ↥E) (σ : Cfg V) :
    cellVec (upSet E D) (upLabel E p) σ = cellVec D p (fun x => σ x.val) := by
  have hs : (upLabel E p).2 ⊆ upSet E D ↔ p.2 ⊆ D := Finset.map_subset_map
  have hc : (upLabel E p).2.card = p.2.card := Finset.card_map _
  have hd : (upSet E D).card = D.card := Finset.card_map _
  simp only [cellVec,hs,hc,hd]
  split
  · rw [prod_pull,Matrix.mulVec_mulVec,proj_pull,← Matrix.mulVec_mulVec]
    simp only [Pi.smul_apply,pull_apply]
  · rfl

end WeakExchange.CrudeApply.Strip
