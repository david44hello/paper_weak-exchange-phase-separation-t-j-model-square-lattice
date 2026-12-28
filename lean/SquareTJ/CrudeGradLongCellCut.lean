-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradLongDefs
public import SquareTJ.CrudeGradLongCellClose
public import SquareTJ.CrudeGradLongCellMarksMean
public import WeakExchange.CloseWeightBond
import Mathlib

/-!
# The marked sites for the amplitudes with a cut-off (`CrudeGradLongCellCut`)

`nearHole` of `marks_fam` for the family `cutSector χ f`, from `close_cut`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardCoexistence.Phys.Plaquette
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators

variable {L : ℕ} [NeZero L]

open Classical in
lemma sum_close_amp_eq_closeHoleWt (m : ℕ) (g : TJConf (Sites .d2 L) → ℂ)
    (x : Sites .d2 L) :
    ∑ Y : Region .d2 L,
        (if ∃ z ∈ Y, Body.Near m x z then sqn (amp (stdSign _).sgn (holeVec g) Y x) else 0) =
      Crude.closeHoleWt .d2 m x g := by
  let C : Finset (Sites .d2 L) → Prop :=
    fun X => ∃ z ∈ X, z ≠ x ∧ torusMaxDist x z ≤ m
  calc
    (∑ Y : Region .d2 L,
        if ∃ z ∈ Y, Body.Near m x z then sqn (amp (stdSign _).sgn (holeVec g) Y x) else 0)
      = ∑ Y : Region .d2 L, if x ∈ Y then 0 else
          (if C (insert x Y) then sqn (holeVec g (insert x Y)) else 0) := by
      refine Finset.sum_congr rfl fun Y _ => ?_
      rw [sqn_amp]
      by_cases hx : x ∈ Y
      · simp [hx]
      · have hC : C (insert x Y) ↔ ∃ z ∈ Y, Body.Near m x z := by
          constructor
          · rintro ⟨z, hz, hne, hd⟩
            exact ⟨z, Finset.mem_of_mem_insert_of_ne hz hne,
              (Wall.near_iff_torusMaxDist_le m x z).mpr hd⟩
          · rintro ⟨z, hz, hnear⟩
            exact ⟨z, Finset.mem_insert_of_mem hz, fun he => hx (he ▸ hz),
              (Wall.near_iff_torusMaxDist_le m x z).mp hnear⟩
        simp only [hx, ↓reduceIte, hC]
    _ = Crude.closeHoleWt .d2 m x g := by
      rw [sum_insert_flip x (fun X => if C X then sqn (holeVec g X) else 0)]
      simp_rw [← ite_and]
      rw [sum_sets g (fun X => x ∈ X ∧ C X)]
      simp only [Crude.closeHoleWt, C, Exclusion.mem_holes]

lemma sqn_cut (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) (Y : Region .d2 L) (x : Sites .d2 L) :
    sqn (cutSector χ f Y x) =
      χ x ^ 2 * sqn (amp (stdSign _).sgn (holeVec (waveToComplex f)) Y x) := by
  unfold cutSector CrudeApply.sector sqn
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

lemma closeHoleWt_real (b : ℕ) (x : Sites .d2 L) (f : Wave .d2 L) :
    Crude.closeHoleWt .d2 b x (waveToComplex f) = Crude.closeHoleWt .d2 b x f := by
  simp [Crude.closeHoleWt, waveToComplex]

lemma close_site (l : ℕ) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) (x : Sites .d2 L) :
    (∑ Y : Region .d2 L, @ite ℝ (∃ z ∈ Y, Body.Near (4 * l) x z) (Classical.propDecidable _)
      (sqn (cutSector χ f Y x)) 0) = χ x ^ 2 * Crude.closeHoleWt .d2 (4 * l) x f := by
  rw [← closeHoleWt_real, ← sum_close_amp_eq_closeHoleWt (4 * l) (waveToComplex f) x,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  by_cases h : ∃ z ∈ Y, Body.Near (4 * l) x z
  · rw [ite_eq_left h, ite_eq_left h]
    exact sqn_cut χ f Y x
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- The close holes of the family with the cut-off. -/
theorem nearHole_cut (l : ℕ) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) :
    Large31.nearHole l (fun Y => cutSector χ f Y) =
      ∑ x, χ x ^ 2 * Crude.closeHoleWt .d2 (4 * l) x f := by
  unfold Large31.nearHole
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => close_site l χ f x

/-- **The close holes with a cut-off are paid by the kinetic energy.** -/
theorem nearHole_cut_le {l : ℕ} (hl : 1 ≤ l) (hL : 8 * l + 1 ≤ L) {χ : Sites .d2 L → ℝ}
    {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |χ x - χ y| ≤ K * (torusMaxDist x y : ℝ))
    {A : Region .d2 L} (hA : ∀ x, χ x ≠ 0 → x ∈ A) (f : Wave .d2 L) :
    Large31.nearHole l (fun Y => cutSector χ f Y) ≤
      85536 * Crude.twoHoleLocalConst .d2 * (l : ℝ) ^ 2 *
        ∑ e ∈ bonds .d2 L (thicken .d2 (20 * (l : ℝ)) A),
          (χ e.1 ^ 2 + (4 * l * K) ^ 2) * ordCost (stdSign _) e.1 e.2 f := by
  rw [nearHole_cut]
  refine (close_cut (b := 4 * l) (by omega) (by omega) hK hlip hA f).trans (le_of_eq ?_)
  have h1 : ((4 * l : ℕ) : ℝ) = 4 * (l : ℝ) := by push_cast; ring
  rw [h1, show 5 * (4 * (l : ℝ)) = 20 * (l : ℝ) by ring]
  ring

/-- **The close holes with a cut-off, without a condition on its slope.** This is the kinetic term
near the support of `χ` in `LongMean`. -/
theorem nearHole_supp {l : ℕ} (hl : 1 ≤ l) (hL : 8 * l + 1 ≤ L) {χ : Sites .d2 L → ℝ}
    (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) (f : Wave .d2 L) :
    Large31.nearHole l (fun Y => cutSector χ f Y) ≤
      16 * Crude.twoHoleLocalConst .d2 * (l : ℝ) ^ 2 *
        kinetic .d2 (thicken .d2 (9 * (l : ℝ)) (Finset.univ.filter fun x => χ x ≠ 0)) f := by
  classical
  have hT := Crude.twoHoleLocalConst_pos .d2
  have hlr : (1 : ℝ) ≤ l := by exact_mod_cast hl
  rw [nearHole_cut]
  set A : Region .d2 L := Finset.univ.filter fun x => χ x ≠ 0 with hA
  have h1 : ∑ x, χ x ^ 2 * Crude.closeHoleWt .d2 (4 * l) x f ≤
      ∑ x ∈ A, Crude.closeHoleWt .d2 (4 * l) x f := by
    have h2 : ∑ x, χ x ^ 2 * Crude.closeHoleWt .d2 (4 * l) x f =
        ∑ x ∈ A, χ x ^ 2 * Crude.closeHoleWt .d2 (4 * l) x f := by
      refine (Finset.sum_subset (Finset.subset_univ A) fun x _ hx => ?_).symm
      have h0 : χ x = 0 := by
        by_contra hne
        exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)
      rw [h0]
      ring
    rw [h2]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_left (Crude.closeHoleWt_nonneg _ x f)
      (pow_le_one₀ (hχ x).1 (hχ x).2)
  refine h1.trans ((Crude.sum_closeHoleWt_le (d := .d2) (b := 4 * l) (by omega) (by omega) A f).trans ?_)
  have h3 : ((4 * l : ℕ) : ℝ) = 4 * (l : ℝ) := by push_cast; ring
  have h4 : ((2 * (4 * l) + 1 : ℕ) : ℝ) ≤ 9 * (l : ℝ) := by push_cast; linarith
  have h5 := Crude.kinetic_mono (Crude.thicken_mono h4 (Finset.Subset.refl A)) f
  refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_of_eq ?_)
  rw [h3]
  ring

/-- The cut-off outside of the hop, against the cut-off inside of it. -/
lemma cut_ordCost_le {χ : Sites .d2 L → ℝ} {K : ℝ} {x y : Sites .d2 L} (hK : |χ x - χ y| ≤ K)
    (f : Wave .d2 L) :
    χ x ^ 2 * ordCost (stdSign _) x y f ≤
      2 * Absorb.weightedOrdCost (stdSign _) χ x y f + K ^ 2 * Exclusion.siteWt f y := by
  classical
  let G : TJConf (Sites .d2 L) → ℝ := fun η => if η y = none then ‖f η‖ ^ 2 else 0
  have hG : ∀ η, 0 ≤ G η := fun η => by dsimp only [G]; split_ifs <;> positivity
  have hS : Exclusion.siteWt f y = ∑ η, G (swapAt x y η) := (sum_swapAt x y G).symm
  rw [hS]
  unfold ordCost Absorb.weightedOrdCost
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun η _ => ?_
  have hG' := mul_nonneg (sq_nonneg K) (hG (swapAt x y η))
  by_cases hx : η x = none
  swap
  · rw [ite_eq_right hx, ite_eq_right hx]
    simpa using hG'
  rw [ite_eq_left hx, ite_eq_left hx]
  by_cases hy : η y = none
  · rw [ite_eq_left hy, ite_eq_left hy]
    have : 0 ≤ χ x ^ 2 * ‖f η‖ ^ 2 := by positivity
    linarith
  rw [ite_eq_right hy, ite_eq_right hy]
  have hGs : G (swapAt x y η) = ‖f (swapAt x y η)‖ ^ 2 := by
    dsimp only [G]
    exact ite_eq_left (by simp [swapAt, hx])
  rw [hGs]
  have hK2 : (χ x - χ y) ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hK 2
  have h1 := mul_le_mul_of_nonneg_right hK2 (sq_nonneg ‖f (swapAt x y η)‖)
  simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul] at h1 ⊢
  nlinarith [sq_nonneg (χ y * f (swapAt x y η) - χ x * holeSign (stdSign _) x y η * f η -
    (χ x - χ y) * f (swapAt x y η))]

end SquareTJ.CrudeGrad
