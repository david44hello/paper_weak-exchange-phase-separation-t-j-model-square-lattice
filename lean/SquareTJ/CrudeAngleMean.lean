-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeAngleScale
public import SquareTJ.Crude55Prob
public import SquareTJ.Crude55Cut
public import SquareTJ.CrudeGradLaw
import Mathlib

/-!
# The mean over the surface and the partition in Lemma 5.1 (`SquareTJ.CrudeAngleMean`)

The weights of the scale `j` have a mean of at most `18000 / (ς q 2^j)`. With the bound for
`Crude.sigmaAt` this gives the mean of `angleSum` for given `R`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeAngle

open WeakExchange CellSurface AngleMean
open SquareTJ SquareTJ.Statements2D SquareTJ.SurfaceTexture SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

variable {L : ℕ} [NeZero L]

/-! ## Two geometric sums -/

lemma sum_scales_up {ς ζ R : ℝ} (h1 : 1 ≤ topRadius ς ζ R) :
    ∑ j ∈ scales ς ζ R, (2 : ℝ) ^ j ≤ 2 * topRadius ς ζ R := by
  have h2 : ∑ j ∈ scales ς ζ R, (2 : ℝ) ^ j ≤
      ∑ j ∈ Finset.range (scaleOf (topRadius ς ζ R) + 1), (2 : ℝ) ^ j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  rw [geom_sum_eq (by norm_num)] at h2
  have h3 := scaleOf_le h1
  rw [pow_succ] at h2
  linarith

lemma sum_scales_down {ς ζ R : ℝ} (h1 : (1 : ℝ) ≤ windowSide ζ R) :
    ∑ j ∈ scales ς ζ R, 1 / (2 : ℝ) ^ j ≤ 4 / (windowSide ζ R : ℝ) := by
  rcases (scales ς ζ R).eq_empty_or_nonempty with h0 | hne
  · rw [h0, Finset.sum_empty]
    positivity
  set m := (scales ς ζ R).min' hne
  have hm : (windowSide ζ R : ℝ) < 2 * (2 : ℝ) ^ m :=
    (Finset.mem_filter.mp ((scales ς ζ R).min'_mem hne)).2
  have hsub : scales ς ζ R ⊆ Finset.Ico m (scaleOf (topRadius ς ζ R) + 1) := fun j hj =>
    Finset.mem_Ico.mpr ⟨(scales ς ζ R).min'_le j hj,
      Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩
  have h2 : ∑ j ∈ scales ς ζ R, 1 / (2 : ℝ) ^ j ≤
      ∑ j ∈ Finset.Ico m (scaleOf (topRadius ς ζ R) + 1), ((1 : ℝ) / 2) ^ j := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [div_pow, one_pow]
  have h3 := geom_sum_Ico_le_of_lt_one (x := (1 : ℝ) / 2) (m := m)
    (n := scaleOf (topRadius ς ζ R) + 1) (by norm_num) (by norm_num)
  refine (h2.trans h3).trans ?_
  rw [div_pow, one_pow, div_div, div_le_div_iff₀ (by positivity) (by linarith)]
  linarith

/-! ## The radius of the window changes slowly -/

lemma radius_lip {ς ζ R : ℝ} (hς : 0 ≤ ς) (hς1 : ς ≤ 1) (I : Region .d2 L) {x y : Sites .d2 L}
    (hxy : torusMaxDist x y ≤ 1) :
    |wideRadius2D ς ζ R I x - wideRadius2D ς ζ R I y| ≤ 1 := by
  have h1 := Whitney.abs_torusDist_sub_le I x y
  have h2 : (torusMaxDist x y : ℝ) ≤ 1 := by exact_mod_cast hxy
  have h3 : |(Whitney.torusDist I x : ℝ) - (Whitney.torusDist I y : ℝ)| ≤ 1 := h1.trans h2
  rw [abs_le] at h3
  have h4 : ς * (Whitney.torusDist I x : ℝ) ≤ ς * (Whitney.torusDist I y : ℝ) + 1 := by nlinarith
  have h5 : ς * (Whitney.torusDist I y : ℝ) ≤ ς * (Whitney.torusDist I x : ℝ) + 1 := by nlinarith
  have key : ∀ s t : ℝ, s ≤ t + 1 → max (windowSide ζ R : ℝ) (min s (ς * ζ * R)) ≤
      max (windowSide ζ R : ℝ) (min t (ς * ζ * R)) + 1 := by
    intro s t hst
    refine max_le ((le_max_left _ _).trans (by linarith)) ?_
    refine le_trans ?_ (add_le_add_left (le_max_right _ _) 1)
    rcases min_cases t (ς * ζ * R) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]; exact (min_le_left _ _).trans hst
    · rw [h]; exact (min_le_right _ _).trans (by linarith)
  have h6 : wideRadius2D ς ζ R I x ≤ wideRadius2D ς ζ R I y + 1 := key _ _ h4
  have h7 : wideRadius2D ς ζ R I y ≤ wideRadius2D ς ζ R I x + 1 := key _ _ h5
  rw [abs_le]
  constructor <;> linarith

/-! ## The mean of the weights -/

/-- The weight of the scale `j` is zero except at a distance of at most `9 · 2^j / ς`. -/
lemma wgt_le {ς ζ R : ℝ} {kc : ℕ} (hς : 0 < ς) (hς1 : ς ≤ 1 / 4)
    (hkc : 2 ^ kc ∣ L) (hϱ : (1 : ℝ) ≤ windowSide ζ R)
    (hkc2 : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R) (I Y : Region .d2 L) (j : ℕ) (x' : Sites .d2 L) :
    wgt ς ζ R kc I Y j x' ≤ 4 / (4 : ℝ) ^ j *
      (if x' ∈ Crude.crudeLayer .d2 I Finset.univ (9 * (2 : ℝ) ^ j / ς) then (1 : ℝ) else 0) := by
  have hSnn : ∀ x y, 0 ≤ Whitney.whitneyKernel .d2 L ς kc Iᶜ x y :=
    fun x y => Whitney.whitneyKernel_nonneg _ _ _ _ _
  unfold wgt
  by_cases hx : x' ∈ Crude.crudeLayer .d2 I Finset.univ (9 * (2 : ℝ) ^ j / ς)
  · have hx'I : x' ∈ Iᶜ :=
      (Crude.one_le_torusDist_iff.mp (Crude.mem_crudeLayer_iff.mp hx).2.1).2
    rw [ite_eq_left hx, mul_one]
    have h1 : ∑ e ∈ (Crude.nearSurfaceBonds .d2 L I Y (4 * ζ * R)).filter
          (fun e => scaleOf (wideRadius2D ς ζ R I e.1) = j),
        Whitney.whitneyKernel .d2 L ς kc Iᶜ e.1 x' ≤
        ∑ e ∈ bonds .d2 L Iᶜ, Whitney.whitneyKernel .d2 L ς kc Iᶜ e.1 x' :=
      Finset.sum_le_sum_of_subset_of_nonneg
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) fun e _ _ => hSnn _ _
    have h2 := Crude.sum_bonds_fst_le (d := .d2) Iᶜ
      (g := fun x => Whitney.whitneyKernel .d2 L ς kc Iᶜ x x') fun x _ => hSnn _ _
    have h3 : ∑ x ∈ Iᶜ, Whitney.whitneyKernel .d2 L ς kc Iᶜ x x' = 1 := by
      rw [← Whitney.sum_whitneyKernel_eq_one hkc hx'I]
      exact Finset.sum_congr rfl fun x _ => Whitney.whitneyKernel_comm _ _ _ _ _
    rw [h3] at h2
    have h4 : (2 * ((Dim.d2).toNat : ℝ)) * 1 = 4 := by norm_num [Dim.toNat]
    rw [h4] at h2
    calc _ ≤ 1 / (4 : ℝ) ^ j * 4 := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = _ := by ring
  · rw [ite_eq_right hx, mul_zero]
    refine le_of_eq (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun e he => ?_))
    by_contra hne
    obtain ⟨heB, hej⟩ := Finset.mem_filter.mp he
    obtain ⟨-, hlay⟩ := Finset.mem_filter.mp heB
    obtain ⟨-, hr1, hr2⟩ := Crude.mem_crudeLayer_iff.mp hlay
    have hI := (Crude.one_le_torusDist_iff.mp hr1).1
    have hd := dist_le_of_kernel hkc hϱ hkc2 hI hne
    have hx'I : x' ∈ Iᶜ := by
      by_contra hc
      exact hne (Whitney.whitneyKernel_eq_zero_of_notMem_right _ hc)
    have hb := lt_scaleOf (wideRadius2D ς ζ R I e.1)
    rw [hej] at hb
    have hj0 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hmin : min (ς * (Whitney.torusDist I e.1 : ℝ)) (ς * ζ * R) < 2 * (2 : ℝ) ^ j :=
      (le_max_right _ _).trans_lt hb
    have hr : ς * (Whitney.torusDist I e.1 : ℝ) ≤ 8 * (2 : ℝ) ^ j := by
      rcases min_lt_iff.mp hmin with h | h
      · linarith
      · have h5 := mul_le_mul_of_nonneg_left hr2 hς.le
        nlinarith
    have hlip := Whitney.torusDist_le_add_torusMaxDist I x' e.1
    have hlip' : (Whitney.torusDist I x' : ℝ) ≤
        (Whitney.torusDist I e.1 : ℝ) + (torusMaxDist x' e.1 : ℝ) := by
      have h6 : Whitney.torusDist I x' ≤ Whitney.torusDist I e.1 + torusMaxDist x' e.1 := by
        omega
      exact_mod_cast h6
    rw [Wall.torusMaxDist_comm] at hlip'
    refine hx (Crude.mem_crudeLayer_iff.mpr ⟨Finset.mem_univ _,
      Crude.one_le_torusDist_iff.mpr ⟨hI, hx'I⟩, ?_⟩)
    rw [le_div_iff₀ hς]
    nlinarith

/-- The mean of the weights. -/
lemma wgt_mean_le {q p l kc : ℕ} (hq : 2 ≤ q) (hp : CellParams L p l) (hqL : q ∣ L)
    (hlq : 8 * l ≤ q) {S_O : Finset (Sites .d2 L)} (hS : S_O ⊆ corners .d2 L q) {ς ζ R : ℝ}
    (hς : 0 < ς) (hς1 : ς ≤ 1 / 4) (hkc : 2 ^ kc ∣ L)
    (hϱ : (1 : ℝ) ≤ windowSide ζ R) (hkc2 : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R) (Y : Region .d2 L)
    {j : ℕ} (hj : 36 * (2 : ℝ) ^ j ≤ ς * q) (x' : Sites .d2 L) :
    (section8JointLaw2D hq p l).mean (fun s =>
      wgt ς ζ R kc (surf p l (S_O.biUnion (cube q)) s) Y j x') ≤
      18000 / (ς * q * (2 : ℝ) ^ j) := by
  set π := section8JointLaw2D (L := L) hq p l
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  refine (π.mean_le fun s _ => wgt_le hς hς1 hkc hϱ hkc2 _ Y j x').trans ?_
  rw [π.mean_scale]
  have h := layer_prob hq hp hqL hlq hS Finset.univ x' (m := 9 * (2 : ℝ) ^ j / ς) (by positivity)
    (by rw [← mul_div_assoc, div_le_iff₀ hς]; linarith)
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
  have h4 : (4 : ℝ) ^ j = (2 : ℝ) ^ j * (2 : ℝ) ^ j := by rw [← mul_pow]; norm_num
  rw [h4]
  field_simp
  norm_num

end SquareTJ.CrudeAngle
