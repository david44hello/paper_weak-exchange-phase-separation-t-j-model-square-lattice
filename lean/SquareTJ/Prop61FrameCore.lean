-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Prop61FrameDefs
import Mathlib

/-!
# The finite-volume average of the joined trial energies (`SquareTJ.Prop61FrameCore`)

* `floor_vector`: the least energy of real waves is a floor for waves with values in `ℂ^κ`.
* `draws2D`: the law of the shift and of the two independent partitions.
* `finite_core`: averaging `jointPrice` over the draws and over the translations of the reference.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Prop61Frame

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.WideStrip2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators InnerProductSpace

local instance instDecidableEqSitesFrameCore {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L]

/-! ### Vector-valued waves -/

section Vector

variable {κ : Type} [Fintype κ]

/-- One real component of a wave with values in `ℂ^κ`. -/
def realPart (Ξ : TJConf (Sites .d2 L) → EuclideanSpace ℂ κ) (k : κ × Bool) : Wave .d2 L :=
  fun η => if k.2 then (Ξ η k.1).re else (Ξ η k.1).im

omit [NeZero L] in
lemma inner_eq_sum_parts (Ξ : TJConf (Sites .d2 L) → EuclideanSpace ℂ κ)
    (η η' : TJConf (Sites .d2 L)) :
    ⟪Ξ η, Ξ η'⟫_ℝ = ∑ k : κ × Bool, realPart Ξ k η * realPart Ξ k η' := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [realPart, ite_true, Bool.false_eq_true, ite_false, Complex.inner]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

omit [NeZero L] in
lemma norm_sq_eq_sum_parts (Ξ : TJConf (Sites .d2 L) → EuclideanSpace ℂ κ)
    (η : TJConf (Sites .d2 L)) : ‖Ξ η‖ ^ 2 = ∑ k : κ × Bool, ‖realPart Ξ k η‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_parts]
  exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs, sq]

lemma nsq_eq_sum_parts (Ξ : TJConf (Sites .d2 L) → EuclideanSpace ℂ κ) :
    nsq Ξ = ∑ k : κ × Bool, nsq (realPart Ξ k) := by
  unfold nsq
  exact (Finset.sum_congr rfl fun η _ => norm_sq_eq_sum_parts Ξ η).trans Finset.sum_comm

lemma ordCost_eq_sum_parts (x y : Sites .d2 L)
    (Ξ : TJConf (Sites .d2 L) → EuclideanSpace ℂ κ) :
    ordCost (stdSign (Sites .d2 L)) x y Ξ =
      ∑ k : κ × Bool, ordCost (stdSign (Sites .d2 L)) x y (realPart Ξ k) := by
  unfold ordCost
  refine Eq.trans (Finset.sum_congr rfl fun η _ => ?_) Finset.sum_comm
  split_ifs
  · exact norm_sq_eq_sum_parts Ξ η
  · have hk : ∀ k : κ × Bool, ‖realPart Ξ k (swapAt x y η) -
        holeSign (stdSign (Sites .d2 L)) x y η • realPart Ξ k η‖ ^ 2 =
        ‖realPart Ξ k (swapAt x y η)‖ ^ 2 -
          2 * holeSign (stdSign (Sites .d2 L)) x y η *
            (realPart Ξ k (swapAt x y η) * realPart Ξ k η) +
          ‖holeSign (stdSign (Sites .d2 L)) x y η‖ ^ 2 * ‖realPart Ξ k η‖ ^ 2 := fun k => by
      rw [norm_sub_sq_real, norm_smul, mul_pow, inner_smul_right]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    rw [← Finset.mul_sum]
    refine congrArg (1 / 2 * ·) ?_
    rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← inner_eq_sum_parts, ← norm_sq_eq_sum_parts,
      ← norm_sq_eq_sum_parts, norm_sub_sq_real, norm_smul, mul_pow, inner_smul_right]
    ring
  · simp

lemma qf_eq_sum_parts (M : TJConf (Sites .d2 L) → TJConf (Sites .d2 L) → ℝ)
    (Ξ : TJConf (Sites .d2 L) → EuclideanSpace ℂ κ) :
    qf M Ξ = ∑ k : κ × Bool, qf M (realPart Ξ k) := by
  unfold qf
  refine Eq.trans (Finset.sum_congr rfl fun η _ => ?_) Finset.sum_comm
  refine Eq.trans (Finset.sum_congr rfl fun η' _ => ?_) Finset.sum_comm
  rw [inner_eq_sum_parts, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma occupation_eq_sum_parts (Y : Region .d2 L)
    (Ξ : TJConf (Sites .d2 L) → EuclideanSpace ℂ κ) :
    occupation .d2 Y Ξ = ∑ k : κ × Bool, occupation .d2 Y (realPart Ξ k) := by
  unfold occupation
  refine Eq.trans (Finset.sum_congr rfl fun η _ => ?_) Finset.sum_comm
  rw [norm_sq_eq_sum_parts, Finset.mul_sum]

lemma surfaceEnergy_eq_sum_parts (R μ : ℝ) (Y : Region .d2 L)
    (Ξ : TJConf (Sites .d2 L) → EuclideanSpace ℂ κ) :
    surfaceEnergy .d2 R μ Y Ξ = ∑ k : κ × Bool, surfaceEnergy .d2 R μ Y (realPart Ξ k) := by
  have hk : kinetic .d2 Y Ξ = ∑ k : κ × Bool, kinetic .d2 Y (realPart Ξ k) := by
    unfold kinetic
    exact (Finset.sum_congr rfl fun e _ => ordCost_eq_sum_parts e.1 e.2 Ξ).trans Finset.sum_comm
  have hs : singlets .d2 Y Ξ = ∑ k : κ × Bool, singlets .d2 Y (realPart Ξ k) := by
    unfold singlets
    rw [← Finset.sum_div]
    exact congrArg (· / 2)
      ((Finset.sum_congr rfl fun e _ => qf_eq_sum_parts _ Ξ).trans Finset.sum_comm)
  unfold surfaceEnergy
  rw [hk, hs, occupation_eq_sum_parts, nsq_eq_sum_parts]
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]

/-- The least energy of normalized real waves bounds the energy of every normalized wave. -/
theorem floor_vector {R μ E₀ : ℝ} {Y : Region .d2 L}
    (h : IsLeast (Set.image (fun Ψ : Wave .d2 L => surfaceEnergy .d2 R μ Y Ψ)
      {Ψ : Wave .d2 L | nsq Ψ = 1}) E₀)
    (Ξ : TJConf (Sites .d2 L) → EuclideanSpace ℂ κ) (hn : nsq Ξ = 1) :
    E₀ ≤ surfaceEnergy .d2 R μ Y Ξ := by
  have hreal : ∀ g : Wave .d2 L, E₀ * nsq g ≤ surfaceEnergy .d2 R μ Y g := by
    intro g
    have hg0 : 0 ≤ nsq g := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rcases hg0.eq_or_lt with h0 | hpos
    · have hz : g = 0 := by
        funext η
        have := (Finset.sum_eq_zero_iff_of_nonneg fun η _ => sq_nonneg ‖g η‖).mp h0.symm η
          (Finset.mem_univ _)
        simpa using this
      have hs := surfaceEnergy_smul_real R μ 0 Y g
      rw [← h0, mul_zero]
      have h01 : (fun η => (0 : ℝ) * g η) = g := by rw [hz]; funext; simp
      simp only [h01] at hs
      rw [hs]; simp
    · let c : ℝ := (Real.sqrt (nsq g))⁻¹
      have hc : c ^ 2 * nsq g = 1 := by
        rw [inv_pow, Real.sq_sqrt hg0]; exact inv_mul_cancel₀ hpos.ne'
      have hnc : nsq (fun η => c * g η) = 1 := by
        rw [← hc]; unfold nsq; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun η _ => by rw [norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
      have hle := h.2 ⟨fun η => c * g η, hnc, rfl⟩
      dsimp only at hle
      have hs := surfaceEnergy_smul_real R μ c Y g
      have hs' : surfaceEnergy .d2 R μ Y (fun η => c * g η) = c ^ 2 * surfaceEnergy .d2 R μ Y g := hs
      rw [hs'] at hle
      have := mul_le_mul_of_nonneg_right hle hg0
      calc E₀ * nsq g ≤ c ^ 2 * surfaceEnergy .d2 R μ Y g * nsq g := this
        _ = (c ^ 2 * nsq g) * surfaceEnergy .d2 R μ Y g := by ring
        _ = _ := by rw [hc, one_mul]
  rw [surfaceEnergy_eq_sum_parts, ← mul_one E₀, ← hn, nsq_eq_sum_parts, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => hreal _

end Vector

end SquareTJ.Prop61Frame
