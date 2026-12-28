-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SpinRead
public import HubbardCoexistence.Phys.PhaseMeasure.Abstract
import Mathlib

/-! # Local measurements preserving observables on the complementary cells -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardCoexistence.Phys HubbardCoexistence.Phys.Measurement
open scoped InnerProductSpace Matrix

/-- Outcomes on a region U. Every observable commuting with all the singlet
projections there has unchanged expectation after summing the outcomes. -/
structure LocalReading {V : Type} [Fintype V] [DecidableEq V]
    (U : Finset V) (J : Type) [Fintype J] where
  apply : J → Amp V → Amp V
  norm_sq : ∀ ψ, ∑ j, ‖apply j ψ‖ ^ 2 = ‖ψ‖ ^ 2
  preserves : ∀ (S : Amp V →L[ℂ] Amp V), (∀ u ∈ U, ∀ v ∈ U, Commute S (sing u v)) →
    ∀ ψ, ∑ j, ⟪S (apply j ψ), apply j ψ⟫_ℂ = ⟪S ψ, ψ⟫_ℂ

namespace LocalReading
variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J]

def phase [DecidableEq J] {N : ℕ} [NeZero N] (hN : 2 ≤ N) (U : Finset V)
    (w : J → V → V → ℝ) (hw : ∀ j u v, w j u v ≠ 0 → u ∈ U ∧ v ∈ U) :
    LocalReading U (J → ZMod N) where
  apply := meas (fun j => exOp (w j))
  norm_sq := sum_norm_meas hN (fun j => exOp_selfAdjoint (w j))
  preserves S hS ψ := by
    refine PhaseMeasure.sum_inner_meas_comm hN (fun j => exOp_selfAdjoint (w j)) ?_ ψ
    intro j
    unfold exOp
    refine Commute.sum_right _ _ _ fun u _ => Commute.sum_right _ _ _ fun v _ => ?_
    by_cases h : w j u v = 0
    · rw [h,Complex.ofReal_zero,zero_smul ℂ (sing u v)]
      exact Commute.zero_right _
    exact (hS u (hw j u v h).1 v (hw j u v h).2).smul_right _

def relabel {U : Finset V} {J' : Type} [Fintype J'] (M : LocalReading U J)
    (e : J' ≃ J) : LocalReading U J' where
  apply j := M.apply (e j)
  norm_sq ψ := (e.sum_comp (fun j => ‖M.apply j ψ‖ ^ 2)).trans (M.norm_sq ψ)
  preserves S h ψ :=
    (e.sum_comp (fun j => ⟪S (M.apply j ψ), M.apply j ψ⟫_ℂ)).trans (M.preserves S h ψ)

section Polarize
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma sum_inner_of_isometry (T : J → H →L[ℂ] H)
    (hn : ∀ ψ, ∑ j, ‖T j ψ‖ ^ 2 = ‖ψ‖ ^ 2) (φ ψ : H) :
    ∑ j, ⟪T j φ, T j ψ⟫_ℂ = ⟪φ,ψ⟫_ℂ := by
  have hc (x : H) : ∑ j, (‖T j x‖ : ℂ) ^ 2 = (‖x‖ : ℂ) ^ 2 := by
    exact_mod_cast hn x
  simp_rw [inner_eq_sum_norm_sq_div_four, ← map_smul, ← map_add, ← map_sub]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Finset.sum_sub_distrib]
  erw [hc, hc, hc, hc]
  rfl

end Polarize

open Reading

def realOp (A : Matrix (TJConf V) (TJConf V) ℝ) : Amp V →L[ℂ] Amp V :=
  Matrix.toEuclideanCLM (n := TJConf V) (𝕜 := ℂ) (A.map Complex.ofReal)

lemma realOp_apply (A : Matrix (TJConf V) (TJConf V) ℝ) (ψ : Amp V) (η : TJConf V) :
    realOp A ψ η = realMatAct A ψ.ofLp η := by
  change ((A.map Complex.ofReal) *ᵥ ψ.ofLp) η = _
  simp [Matrix.mulVec,dotProduct,realMatAct, Complex.real_smul]

lemma realOp_singlet (u v : V) : realOp (singletOp u v) = sing u v := by
  ext ψ η
  rw [realOp_apply,sing_apply]
  unfold realMatAct
  have hs (ξ : TJConf V) : singletOp u v η ξ = singletMat u v ξ η :=
    congrFun (congrFun (singletOp_isSymm u v) ξ) η
  simp_rw [hs]
  unfold singletMat
  split_ifs with h
  · simp [div_eq_mul_inv,sub_mul,sub_smul,ite_smul, Finset.sum_sub_distrib,
      Complex.real_smul, Finset.sum_ite_eq']
    ring
  · simp

lemma realOp_mul (A B : Matrix (TJConf V) (TJConf V) ℝ) :
    realOp (A*B) = realOp A * realOp B := by
  unfold realOp
  rw [Reading.map_ofReal_mul, map_mul]

lemma realOp_cell (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) :
    realOp (cellExMat G D) =
      (((2 * (D.card:ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ u ∈ D, ∑ v ∈ D, if G.Adj u v then sing u v else 0 := by
  have hs : (cellExMat G D).map Complex.ofReal =
      (((2 * (D.card:ℝ))⁻¹ : ℝ) : ℂ) • ∑ u ∈ D, ∑ v ∈ D,
        if G.Adj u v then (Reading.singletOp u v).map Complex.ofReal else 0 := by
    ext η ξ
    simp [cellExMat_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.ite_apply, apply_ite Complex.ofReal]
  rw [realOp,hs,map_smul]
  simp only [map_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split
  · exact realOp_singlet u v
  · exact map_zero _

variable {d : Dim} {L : ℕ} [NeZero L] {τ : ℝ} {U : Finset (Sites d L)}
  {P : Finset (Finset (Sites d L))}

def smoothOp (τ : ℝ) (P : Finset (Finset (Sites d L))) (s : ReadOutcome d L τ P) :
    Amp (Sites d L) →L[ℂ] Amp (Sites d L) :=
  realOp (readConfMat d L τ P s)

theorem smoothOp_apply (τ : ℝ) (P : Finset (Finset (Sites d L))) (s : ReadOutcome d L τ P)
    (ψ : Amp (Sites d L)) :
    (smoothOp τ P s ψ).ofLp = readWave d τ P s ψ.ofLp := by
  funext η
  exact realOp_apply _ ψ η

lemma smoothOp_norm (hτ : 0 < τ) (hP : (P : Set (Finset (Sites d L))).PairwiseDisjoint id)
    (ψ : Amp (Sites d L)) :
    ∑ s, ‖smoothOp τ P s ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have hs (s : ReadOutcome d L τ P) : ‖smoothOp τ P s ψ‖ ^ 2 = nsq (readWave d τ P s ψ.ofLp) := by
    rw [← smoothOp_apply, Measurement.norm_sq_eq]; rfl
  simp_rw [hs, Measurement.norm_sq_eq]
  exact lemma_8_2_wave_nsq_eq d hτ hP ψ.ofLp

lemma smoothOp_comm (hP : (P : Set (Finset (Sites d L))).PairwiseDisjoint id)
    (hU : ∀ D ∈ P, D ⊆ U)
    (S : Amp (Sites d L) →L[ℂ] Amp (Sites d L))
    (hS : ∀ u ∈ U, ∀ v ∈ U, Commute S (sing u v)) (s : ReadOutcome d L τ P) :
    Commute S (smoothOp τ P s) := by
  let f := fun D => torusReadTheta τ (extendWindow s D)
  let A := cellExMat (torusGraph d.toNat L)
  have hcomm (D : Finset (Sites d L)) (hD : D ∈ P) : Commute S (realOp (A D)) := by
    rw [show A = cellExMat (torusGraph d.toNat L) from rfl, realOp_cell]
    apply Commute.smul_right
    refine Commute.sum_right _ _ _ fun u hu => Commute.sum_right _ _ _ fun v hv => ?_
    split
    · exact hS u (hU D hD hu) v (hU D hD hv)
    · exact Commute.zero_right _
  have hc (D : Finset (Sites d L)) (hD : D ∈ P) : Commute S (realOp (realCfc (f D) (A D))) := by
    unfold realOp
    rw [realCfc_map_ofReal _ (cellExMat_isSymm _ _), toEuclideanCLM_cfc _
      _ (isSelfAdjoint_map_ofReal (cellExMat_isSymm _ _)) (readTheta_contDiff _ _ _).continuous]
    exact ((hcomm D hD).symm.cfc_real _).symm
  unfold smoothOp readConfMat
  rw [dite_eq_left hP]
  refine P.noncommProd_induction _ _ (fun M => Commute S (realOp M)) ?_ ?_ hc
  · intro M N hM hN
    rw [realOp_mul]
    exact hM.mul_right hN
  · have he : realOp (1 : Matrix (TJConf (Sites d L)) (TJConf (Sites d L)) ℝ) = 1 := by
      unfold realOp
      have heq : (1 : Matrix (TJConf (Sites d L)) (TJConf (Sites d L)) ℝ).map
          Complex.ofReal = 1 := by ext i j; simp [Matrix.one_apply, apply_ite Complex.ofReal]
      rw [heq,map_one]
    rw [he]
    exact Commute.one_right _

def smooth (hτ : 0 < τ) (hP : (P : Set (Finset (Sites d L))).PairwiseDisjoint id)
    (hU : ∀ D ∈ P, D ⊆ U) : LocalReading U (ReadOutcome d L τ P) where
  apply s := smoothOp τ P s
  norm_sq := smoothOp_norm hτ hP
  preserves S hS ψ := by
    refine (Finset.sum_congr rfl fun s _ => ?_).trans
      (sum_inner_of_isometry (smoothOp τ P) (smoothOp_norm hτ hP) (S ψ) ψ)
    exact congrArg (fun z => ⟪z, smoothOp τ P s ψ⟫_ℂ)
      (congrArg (fun op : Amp (Sites d L) →L[ℂ] Amp (Sites d L) => op ψ)
        (smoothOp_comm hP hU S hS s).eq)

end LocalReading
end WeakExchange
