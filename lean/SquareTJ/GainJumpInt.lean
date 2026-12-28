-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainEdgeInt
import all SquareTJ.Large31JumpCross
import all SquareTJ.Large31JumpMain
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbar T2 ee)
open scoped BigOperators ComplexConjugate Classical

open SquareTJ.CrudeGrad (Covers Labels RowFn cutSector)
open HubbardPlane (alpha0)

variable {L : ℕ} [NeZero L]


local notation "μ" => allMeasure (T2 L) (T2 L)

variable [Mesh] (b l K : ℕ) (θ κ : ℝ) (F : Fam L)
  (v : T2 L) (Y : Finset (T2 L)) (ω : Labels L) (a : Fin 2)
  (p : T2 L → ℕ)

local notation "CI" => cellIdx l v
local notation "A" => amplAt l v Y (F Y)
local notation "M" => cellAvg31 l v Y (F Y)
local notation "G" => goodLines b l K θ v
local notation "Reg" => RegCell (8*b+4) l v Y

open HubbardPlane (det2 jumpOf)

lemma lp_flips (f : (T2 L → Finset (T2 L)) → Labels L → ℂ)
    (h : ∀ B, MemLp (f B) 2 μ) :
    MemLp (fun η : Labels L => f (fun J => (η J).2) η) 2 μ := by
  have e : (fun η : Labels L => f (fun J => (η J).2) η) =
      fun η => ∑ B : T2 L → Finset (T2 L),
        Set.indicator {w : Labels L | (fun J => (w J).2) = B} (f B) η := by
    funext η
    rw [Finset.sum_eq_single (fun J => (η J).2)]
    · exact (Set.indicator_of_mem
        (show η ∈ {w : Labels L | (fun J => (w J).2) = fun J => (η J).2} from rfl) _).symm
    · intro B _ hn
      exact Set.indicator_of_notMem
        (show η ∉ {w : Labels L | (fun J => (w J).2) = B} from fun h => hn (Eq.symm h)) _
    · exact fun hn => (hn (Finset.mem_univ _)).elim
  rw [e]
  exact memLp_finsetSum _ fun B _ => (h B).indicator (measurable_flips fun t => t = B).nullMeasurableSet


lemma n31_lp (J : T2 L) : MemLp (fun η => n31 b l κ v Y (F Y) η J) 2 μ := by
  have := isFiniteMeasure_allMeasure (L := L)
  have h (x : T2 L) : MemLp (fun η => nAmp l v Y (F Y) η J x) 2 μ := by
    have hm := measurable_nAmp l v Y (F Y) J x
    obtain ⟨R,hR,h⟩ := nAmp_bounded l v Y (F Y) J x
    refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr ?_
    refine Integrable.of_bound (C := R^2) (hm.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun η => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (h η) 2
  refine lp_flips (fun B η => if Reg (patternLabel B) κ J then
    (∑ x ∈ fullCell l v J \ B J, nAmp l v Y (F Y) η J x) /
      ((fullCell l v J \ B J).card:ℂ) else 0) ?_
  intro B
  by_cases hr : Reg (patternLabel B) κ J
  · simp only [ite_eq_left hr,div_eq_mul_inv,mul_comm _ (((fullCell l v J \ B J).card:ℂ)⁻¹)]
    exact (memLp_finsetSum _ fun x _ => h x).const_mul _
  · simp only [ite_eq_right hr]
    exact MemLp.zero

lemma ncell_lp (I J : T2 L) :
    MemLp (fun η => ncell l η a (n31 b l κ v Y (F Y) η) I J) 2 μ := by
  have hn := n31_lp b l κ F v Y I
  unfold ncell
  by_cases he : J = I
  · simp only [ite_eq_left he]; exact hn
  simp only [ite_eq_right he]
  by_cases he' : J = nxtCell l I a
  · simp only [ite_eq_left he']
    exact bounded_mul_lp (cross_measurable_phase _ _) (fun η => (Ln.wallPhase_unit ..).le) hn
  simp only [ite_eq_right he']
  by_cases he'' : J = prvCell l I a
  · simp only [ite_eq_left he'']
    refine bounded_mul_lp (Complex.continuous_conj.measurable.comp (cross_measurable_phase _ _)) ?_ hn
    intro η
    rw [RCLike.norm_conj,Ln.wallPhase_unit]
  · simp only [ite_eq_right he'']
    exact MemLp.zero

lemma jump_int (hf : IsHoleFamily Y (F Y)) :
    Integrable (fun η => (billAt b l K θ κ F v Y η a).jump) μ := by
  let u := fun η => gl31 b l K θ κ v Y (F Y) η a
  let w := fun η => gr31 b l K θ κ v Y (F Y) η a
  let n := n31 b l κ v Y (F Y)
  change Integrable (fun η => endJump l v Y η κ (8*b+4) a (u η) (w η) (n η)) μ
  unfold endJump
  refine integrable_finsetSum _ fun x _ => ?_
  let I := wallCell l v a x false
  let J := wallCell l v a x true
  have hd (i : T2 L) (j : Fin 2) : Measurable fun η : Labels L => dirVec (η i).1 j :=
    (HubbardTexture.measurable_dirVec_label j).comp (measurable_pi_apply i)
  have hp (i : T2 L) (j : Fin 2) : Measurable fun η : Labels L => perp (dirVec (η i).1) j :=
    (HubbardTexture.measurable_perp_label j).comp (measurable_pi_apply i)
  have h0 : MemLp (fun η => endG l v a (u η) (w η) x) 2 μ := by
    unfold endG
    by_cases h : Behind l v a x
    · simp only [ite_eq_left h]; exact memLp_gr31 b l K θ κ v Y (F Y) hf a _
    · simp only [ite_eq_right h]; exact memLp_gl31 b l K θ κ v Y (F Y) hf a _
  have h1 (i : T2 L) := ncell_lp b l κ F v Y a i (CI x)
  have h2 : MemLp (fun η => endJ l v η a (u η) (w η) (n η) x) 2 μ := by
    unfold endJ jumpOf
    refine ((bounded_mul_lp ?_ ?_ h0).add (bounded_mul_lp ?_ ?_ (h1 I))).add
      (bounded_mul_lp ?_ ?_ (h1 J))
    · exact ((hd I 0).mul (hd J 1)).sub ((hd I 1).mul (hd J 0))
    · intro η
      have h := (HubbardPlane.det2_norm (η I).1 (η J).1).1
      unfold angle at h
      change ‖det2 (dirVec (η I).1) (dirVec (η J).1)‖ ≤ 1
      nlinarith [sq_nonneg ‖ip (dirVec (η I).1) (dirVec (η J).1)‖]
    · exact ((hp I 0).mul (hd J 1)).sub ((hp I 1).mul (hd J 0))
    · exact fun η => (HubbardPlane.det2_norm (η I).1 (η J).1).2.1
    · exact ((hd I 0).mul (hp J 1)).sub ((hd I 1).mul (hp J 0))
    · exact fun η => (HubbardPlane.det2_norm (η I).1 (η J).1).2.2
  exact (((memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).mp h2).div_const
    ((gapLen l (wallL l v a x) a:ℝ)^2)).indicator (mask_wall_meas b l κ v Y I J)

end SquareTJ.Large31
