-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ExceptionMap
import Mathlib

/-! # Combined finite count for the planar one-body spatial budget

All summands below are explicit geometric or cell-type allowances. In particular
the bad-cell term on a cold cube is available even when the cell lies in the
hot layer. This file does not estimate the energy of any individual cell.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Collar2D.ExceptionMap
open WeakExchange WeakExchange.TruncatedPair WeakExchange.ExceptionMap
open HubbardCoexistence HubbardFerro HubbardSurface HotCubes GluePrice TruncatedPair JointState
open scoped BigOperators Classical

variable {L q : ℕ} [NeZero L] {R w η c B C D : ℝ} {I O H : Region .d2 L}

/-- The ordinary width cost and the direct bad cost are cold-only.
Empty and direction costs are available everywhere. -/
def cubeAllowance (K : Cells .d2 L R w) (η : ℝ) (H : Region .d2 L) (p : Pair .d2 L)
    (v : Sites .d2 L → Fin 3 → ℝ) (i : SpinGrid.Index w) (c B : ℝ)
    (z a : Sites .d2 L) : ℝ :=
  (if z ∈ H then 0 else
    c + B * (if p.bad R η (K.large a) then 1+p.localTrace (K.large a) else 0)) +
  c * (if p.empty R η (K.large a) then w^1 else 0) +
  c * (w^2 * (if vecNorm (v a + SpinGrid.dir w i) ≤ 3/w then 1 else 0))

/-- Each active cell gets the allowance of its own cube. Additionally every
cell in the hot layer gets the area allowance, and away from the layer a
full cell adjacent to the non-full region gets one bad-cell allowance. -/
def allowance (K : Cells .d2 L R w) (η : ℝ) (q : ℕ) (I H : Region .d2 L)
    (p : Pair .d2 L) (v : Sites .d2 L → Fin 3 → ℝ) (i : SpinGrid.Index w)
    (c B : ℝ) (a : Sites .d2 L) : ℝ :=
  (if a ∈ nearHotCells K q I H then c*w^1 else 0) +
  (if a ∈ farTouching K η q I H p then B else 0) +
  cubeAllowance K η H p v i c B (Whitney.cornerOf q a) a

lemma sum_cubeAllowance_le (K : Cells .d2 L R w) (hR : 2 ≤ R) (hw : 24 ≤ w)
    (hsize : 40*w*R ≤ q) (hd : q ∣ L) (h2q : 2*q < L)
    (hplanes : ∀ z : Sites .d2 L, ∀ j, ((planes .d2 I (cube q z) j).card : ℝ) ≤ 10)
    (H : Region .d2 L) (η : ℝ) (p : Pair .d2 L)
    (v : Sites .d2 L → Fin 3 → ℝ) (i : SpinGrid.Index w)
    (hc : 0 ≤ c) (hcC : c ≤ C) (hreg : c * (activeCellsConst .d2 * 10) ≤ C)
    (B : ℝ) (z : Sites .d2 L) :
    (∑ a ∈ cubeActiveCells K q I z, cubeAllowance K η H p v i c B z a) ≤
      (if z ∈ H then 0 else B * badCost K η q p I z + C/w * ((q:ℝ)/R)^1) +
      C * emptyCost K η q p I z + C * directionCost K q (fun _ => v) i I z := by
  have hwp : 0 < w := by linarith
  have hq := Nat.pos_of_dvd_of_pos hd (NeZero.pos L)
  have hcount : ((cubeActiveCells K q I z).card : ℝ) ≤
      activeCellsConst .d2 * 10 * (((q:ℝ)/R)/w)^1 :=
    card_activeCells_cube_le hq (by omega) h2q hR (by linarith) (by nlinarith) K hplanes z
  have hbase : ((cubeActiveCells K q I z).card : ℝ) * c ≤ C/w * ((q:ℝ)/R)^1 := by
    refine (mul_le_mul_of_nonneg_right hcount hc).trans ?_
    calc
      _ = (c * (activeCellsConst .d2 * 10))/w * ((q:ℝ)/R)^1 := by
        rw [div_pow]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hreg hwp.le) (by positivity)
  unfold cubeAllowance
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · by_cases hh : z ∈ H
    · simp [hh]
    simp only [hh,↓reduceIte,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
      ← Finset.mul_sum]
    rw [add_comm]
    exact add_le_add le_rfl hbase
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right hcC (Finset.sum_nonneg fun _ _ => by split <;> positivity)
  · rw [← Finset.mul_sum,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right hcC (directionCost_nonneg K hwp.le (fun _ => v) i I z)

omit [NeZero L] in
private lemma sum_indicator_const (X Y : Region .d2 L) (h : Y ⊆ X) (r : ℝ) :
    (∑ a ∈ X, if a ∈ Y then r else 0) = r * Y.card := by
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr h,
    Finset.sum_const,nsmul_eq_mul,mul_comm]

omit [NeZero L] in
private lemma sum_skip_hot (S H : Region .d2 L) (f : Sites .d2 L → ℝ) :
    (∑ z ∈ S, if z ∈ H then 0 else f z) = ∑ z ∈ S \ H, f z := by
  rw [← Finset.sum_inter_add_sum_sdiff S H,
    Finset.sum_eq_zero (fun _ hz => ite_eq_left (Finset.mem_inter.mp hz).2),zero_add]
  exact Finset.sum_congr rfl fun _ hz => ite_eq_right (Finset.mem_sdiff.mp hz).2

/-- Counts the allowances together. The bad coefficient 9 pays for
the cell itself and at most 8 full neighbors. The hot coefficient depends
only on the absolute per-cell coefficient c, independently of B. -/
theorem sum_allowance_le_cellBudget (K : Cells .d2 L R w) (hR : 2 ≤ R) (hw : 24 ≤ w)
    (hsize : 40*w*R ≤ q) (hd : q ∣ L) (h2q : 2*q < L) (hη : 2*η < 1)
    (hk : K.k ∣ q) (ho : K.offset = 0) (hi : I.Nonempty)
    (hloc : Localized R w q O I)
    (hplanes : ∀ z : Sites .d2 L, ∀ j, ((planes .d2 I (cube q z) j).card : ℝ) ≤ 10)
    (hH : H ⊆ surfaceCubes .d2 q O) (p : Pair .d2 L)
    (v : Sites .d2 L → Fin 3 → ℝ) (i : SpinGrid.Index w)
    (hc : 0 ≤ c) (hB : 0 ≤ B) (hcC : c ≤ C)
    (hC : c * (nearHotCellsConst .d2 * 10) ≤ C) (hD : 9*B ≤ D) :
    (∑ a ∈ activeBoxes K I, allowance K η q I H p v i c B a) ≤
      cellBudget R w q O H (badCost K η q p I) (emptyCost K η q p I)
        (directionCost K q (fun _ => v) i I) C D := by
  let S := surfaceCubes .d2 q O
  let X := activeBoxes K I
  let Y := nearHotCells K q I H
  let F := farTouching K η q I H p
  let A := ((q:ℝ)/R)^1
  let T := badCost K η q p I
  let V := emptyCost K η q p I
  let Z := directionCost K q (fun _ => v) i I
  let G := cubeAllowance K η H p v i c B
  have hwp : 0 < w := by linarith
  have hq := Nat.pos_of_dvd_of_pos hd (NeZero.pos L)
  have hreg : c * (activeCellsConst .d2 * 10) ≤ C := by
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
      (by norm_num : (0:ℝ) ≤ 10)) hc) hC
    exact le_mul_of_one_le_left (activeCellsConst_pos .d2).le (one_le_pow₀ (by norm_num))
  have hhot : c*w^1 * Y.card ≤ C * A * H.card := by
    have hcard : (Y.card : ℝ) ≤
        nearHotCellsConst .d2 * 10 * (((q:ℝ)/R)/w)^1 * H.card :=
      card_nearHotCells_le hq (by omega) h2q hR (by linarith) (by nlinarith) K hplanes H
    refine (mul_le_mul_of_nonneg_left hcard (show 0 ≤ c*w^1 by positivity)).trans ?_
    calc
      _ = (c * (nearHotCellsConst .d2 * 10)) * A * H.card := by
        dsimp only [A]
        rw [div_pow]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (by positivity)) (Nat.cast_nonneg _)
  have hfar : B * F.card ≤ B * (8 * ∑ t ∈ S \ H, T t) := by
    apply mul_le_mul_of_nonneg_left _ hB
    have h := card_farTouching_le_badCost K (by linarith) hw hsize hd hη hi hloc H p
    norm_num [Dim.toNat] at h
    exact h
  have hsum : (∑ a ∈ X, G (Whitney.cornerOf q a) a) ≤
      B * (∑ t ∈ S \ H, T t) + (∑ _ ∈ S \ H, C/w * A) +
      C * (∑ t ∈ S, V t) + C * (∑ t ∈ S, Z t) := by
    rw [sum_active_by_cube K (by linarith) hd hk ho hi hloc]
    calc
      _ ≤ ∑ z ∈ S, ((if z ∈ H then 0 else B*T z + C/w*A) + C*V z + C*Z z) := by
        refine Finset.sum_le_sum fun z hz => ?_
        refine le_trans (le_of_eq ?_) (sum_cubeAllowance_le K hR hw hsize hd h2q hplanes H η p
          v i hc hcC hreg B z)
        refine Finset.sum_congr rfl fun a ha => ?_
        have he := ((cubeActive_iff_corner K hk ho hd (Finset.mem_filter.mp hz).1).mp ha).2
        rw [← he]
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
          sum_skip_hot S H (fun t => B*T t + C/w*A),Finset.sum_add_distrib]
        simp only [← Finset.mul_sum]
  have hy : Y ⊆ X := Finset.filter_subset _ _
  have hf : F ⊆ X := fun _ ha => (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).1
  have hbad : 9*B * (∑ t ∈ S \ H, T t) ≤ D * ∑ t ∈ S \ H, T t :=
    mul_le_mul_of_nonneg_right hD (Finset.sum_nonneg fun _ _ => badCost_nonneg ..)
  unfold allowance
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,sum_indicator_const X Y hy,
    sum_indicator_const X F hf,cellBudget_split R w q O H hH]
  change c*w^1 * Y.card + B * F.card + (∑ a ∈ X, G (Whitney.cornerOf q a) a) ≤
    C * A * H.card + D * (∑ t ∈ S \ H, T t) + (∑ _ ∈ S \ H, C/w * A) +
      C * (∑ t ∈ S, V t) + C * (∑ t ∈ S, Z t)
  linarith only [hhot,hfar,hsum,hbad]

end SquareTJ.Collar2D.ExceptionMap
