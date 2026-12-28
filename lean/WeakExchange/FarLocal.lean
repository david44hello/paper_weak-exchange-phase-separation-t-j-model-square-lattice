-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SeaLocal
public import WeakExchange.DrawPrice
public import WeakExchange.FullCellsSea
import Mathlib

/-! # The retained factor away from the near-surface strip -/

@[expose] public section
noncomputable section
namespace WeakExchange.TruncatedPair
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState
open HubbardTexture (sq2)
open scoped BigOperators

variable {μ : ℝ} {d : Dim} {L : ℕ} [NeZero L] {R w : ℝ} {I N : Region d L}
  {S : Sites d L → Sites d L → ℝ} {p : Pair d L} {u : Spinor}

def farSites (R w ζ : ℝ) (I : Region d L) :=
  (Iᶜ \ thicken d ((7/2) * ζ * R) I) ∩ outerBand R w I

def farPrice (R μ : ℝ) (F : Kernel d L) (Y : Region d L) :=
  smoothedGradEnergy d R Y F - R^2 * μ * smoothedMass d Y F

lemma gradient_eq (F : Kernel d L) (Y : Region d L) (R : ℝ) :
    R^2 * (∑ a : Fin d.toNat, ∑ x ∈ Y, ∑ k : Orb d L,
      sq2 (factorDelta F x (x + Pi.single a 1) k)) = smoothedGradEnergy d R Y F := by
  unfold smoothedGradEnergy factorDelta sq2
  refine congrArg (R^2 * ·) (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_)
  exact Finset.sum_comm

lemma mass_eq (F : Kernel d L) (Y : Region d L) : factorTrace F Y = smoothedMass d Y F := by
  unfold factorTrace smoothedMass sq2
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma retain_zero (hi : I.Nonempty) (hw : 1 ≤ w) (S : Sites d L → Sites d L → ℝ)
    (χ : Sites d L → ℝ) (ϑ : ℝ → ℝ) (p : Pair d L) (N : Region d L) {x : Sites d L}
    (hx : 2*w ≤ rescaledDist R I x) (i : Fin 2) (k : Orb d L) :
    retainedFactor ϑ I S χ (collarPhi R w I N) p (x,i) k = 0 := by
  have he : x ∈ Iᶜ := by
    refine Finset.mem_compl.mpr fun h => ?_
    rw [rescaledDist_eq_zero_of_mem R h] at hx
    linarith
  have hp := collarPhi_eq_zero_of_two_mul_le hw I N
    (show 2*w ≤ scaledIntDist R w I x by rw [intDist_eq hi]; exact hx)
  rw [retainedFactor_apply_of_mem_exterior _ _ _ _ _ _ he,hp]
  simp

lemma far_gradient (hi : I.Nonempty) (hR : 1 ≤ R) (hw : 1 ≤ w)
    (S : Sites d L → Sites d L → ℝ) (χ : Sites d L → ℝ) (ϑ : ℝ → ℝ)
    (p : Pair d L) (N : Region d L) (ζ : ℝ) :
    let F := retainedFactor ϑ I S χ (collarPhi R w I N) p
    smoothedGradEnergy d R (Iᶜ \ thicken d ((7/2)*ζ*R) I) F =
      smoothedGradEnergy d R (farSites R w ζ I) F := by
  intro F
  have hr := zero_lt_one.trans_le hR
  unfold smoothedGradEnergy
  refine congrArg (R^2 * ·) (Finset.sum_congr rfl fun a _ =>
    (Finset.sum_subset Finset.inter_subset_left ?_).symm)
  intro x hx h
  let y := x + Pi.single a (1:ZMod L)
  have h₁ : ¬ rescaledDist R I x ≤ 5*w := fun hle => h
    (Finset.mem_inter.mpr ⟨hx,Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1,hle⟩⟩)
  have h₂ := (abs_le.mp (abs_rescaledDist_sub_le hr I x y)).2
  have h₃ : (torusMaxDist x y:ℝ)/R ≤ 1 :=
    (div_le_one hr).mpr ((Nat.cast_le_one.mpr (torusMaxDist_add_single_le_one x a)).trans hR)
  have hz (z : Sites d L) (hd : 2*w ≤ rescaledDist R I z) (i : Fin 2) (k : Orb d L) :
      F (z,i) k = 0 := retain_zero hi hw S χ ϑ p N hd i k
  have hx' : 2*w ≤ rescaledDist R I x := by linarith
  have hy' : 2*w ≤ rescaledDist R I y := by linarith
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => by
    rw [hz _ hx',hz _ hy',sub_self,norm_zero]; norm_num

theorem far_local (hμ : 0 ≤ μ) (F : Kernel d L) (K : Cells d L R w) (I : Region d L)
    (ζ : ℝ) :
    smoothedGradEnergy d R (farSites R w ζ I) F - R^2*μ*factorTrace F Iᶜ ≤
    ∑ z ∈ activeBoxes K I, farPrice R μ F (K.box z ∩ farSites R w ζ I) := by
  let Y := farSites R w ζ I
  have hy : Y ⊆ outerBand R w I := Finset.inter_subset_right
  have hy' : Y ⊆ Iᶜ := hy.trans (Finset.filter_subset _ _)
  have ht : smoothedMass d Y F ≤ factorTrace F Iᶜ := by
    rw [mass_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hy' (fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine (sub_le_sub_left (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ R^2*μ)) _).trans ?_
  apply le_of_eq
  change farPrice R μ F Y = _
  unfold farPrice smoothedGradEnergy smoothedMass
  simp only [active_sum I K Y hy]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d.toNat)))]
  simp only [Finset.mul_sum,Finset.sum_sub_distrib,Y]

end WeakExchange.TruncatedPair
