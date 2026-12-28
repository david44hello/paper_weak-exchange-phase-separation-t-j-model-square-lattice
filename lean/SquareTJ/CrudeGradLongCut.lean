-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradLongDefs
public import SquareTJ.Large31OneHole
public import SquareTJ.Crude55HopFinal
public import WeakExchange.FixedKinetic
import Mathlib

/-!
# The energy and the weight of the amplitudes with a cut-off (`CrudeGradLongCut`)

For the family `cutSector χ f`: the kinetic energy `kinG` is the sum of `weightedOrdCost` over all
bonds, and the weight `holeG` is `weightedOccupation`. Both are identities.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators

variable {L : ℕ} [NeZero L]

/-- The sum over all ordered bonds is the sum over the steps in both senses. -/
lemma sum_bond_steps {d : Dim} (hL : 3 ≤ L) (F : Sites d L → Sites d L → ℝ)
    (hF : ∀ x y, 0 ≤ F x y) :
    (∑ e ∈ bonds d L Finset.univ, F e.1 e.2) =
      ∑ a : Fin d.toNat, ∑ x, (F x (x + Pi.single a 1) + F (x + Pi.single a 1) x) := by
  classical
  have he : (∑ e ∈ bonds d L Finset.univ, F e.1 e.2) =
      ∑ x, ∑ p : Fin d.toNat × Bool, F x (Crossover.stepBy p x) := by
    rw [bonds, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact le_antisymm (Crossover.sum_adj_le x (hF x)) (Crossover.sum_stepBy_le hL x (hF x))
  rw [he, Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool, Finset.sum_add_distrib]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight (Pi.single a 1 : Sites d L))]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  funext k
  by_cases hk : k = a
  · subst hk
    simp [Crossover.stepBy]
  · simp [Crossover.stepBy, hk]

lemma weightedOrdCost_real (χ : Sites .d2 L → ℝ) (x y : Sites .d2 L) (f : Wave .d2 L) :
    Outside.weightedOrdCost (stdSign _) χ x y (waveToComplex f) =
      Absorb.weightedOrdCost (stdSign _) χ x y f := by
  unfold Outside.weightedOrdCost Absorb.weightedOrdCost waveToComplex
  refine Finset.sum_congr rfl fun η _ => ?_
  split_ifs
  · simp
  · congr 1
    rw [Complex.real_smul, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, Complex.norm_real]
    rfl
  · rfl

/-- One hop of the family with the cut-off. -/
theorem cut_hop (hL : 2 ≤ L) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) (a : Fin Dim.d2.toNat)
    (x : Sites .d2 L) :
    ∑ Y : Region .d2 L, sqn (hopVec (cutSector χ f Y) a x) =
      Absorb.weightedOrdCost (stdSign _) χ x (x + Pi.single a 1) f +
        Absorb.weightedOrdCost (stdSign _) χ (x + Pi.single a 1) x f := by
  have hn : x ≠ x + Pi.single a 1 := by
    intro h
    have he := congrFun h a
    simp only [Pi.add_apply, Pi.single_eq_same, left_eq_add] at he
    exact Crossover.one_ne_zero_zmod (by omega) he
  rw [← weightedOrdCost_real, ← weightedOrdCost_real]
  exact FixedShift.bond_cost (stdSign _) χ (waveToComplex f) hn

/-- **The kinetic energy of the family with the cut-off.** -/
theorem kinG_cut (hL : 3 ≤ L) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) :
    Large31.kinG (fun Y => cutSector χ f Y) =
      ∑ e ∈ bonds .d2 L Finset.univ, Absorb.weightedOrdCost (stdSign _) χ e.1 e.2 f := by
  rw [sum_bond_steps hL (fun x y => Absorb.weightedOrdCost (stdSign _) χ x y f)
    fun x y => Absorb.weightedOrdCost_nonneg _ _ _ _ _]
  unfold Large31.kinG
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => cut_hop (by omega) χ f a x

/-- The weight of one hole of the family with the cut-off. -/
theorem cut_site (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) (x : Sites .d2 L) :
    ∑ Y : Region .d2 L, sqn (cutSector χ f Y x) = χ x ^ 2 * Exclusion.siteWt f x := by
  have h1 (Y : Region .d2 L) : sqn (cutSector χ f Y x) =
      χ x ^ 2 * sqn (amp (stdSign _).sgn (holeVec (waveToComplex f)) Y x) := by
    unfold cutSector CrudeApply.sector sqn
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_congr rfl fun Y _ => h1 Y, ← Finset.mul_sum]
  refine congrArg (χ x ^ 2 * ·) ?_
  exact (Wall.sum_sqn_site (stdSign _) (waveToComplex f) x).trans (siteWt_real f x)

/-- **The weight of the family with the cut-off.** -/
theorem holeG_cut (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) :
    Large31.holeG (fun Y => cutSector χ f Y) = Absorb.weightedOccupation χ f := by
  unfold Large31.holeG
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => cut_site χ f x

end SquareTJ.CrudeGrad
