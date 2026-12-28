-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ExceptionMapCount
import Mathlib

/-! # Paying for adjacent full cells in the one-body spatial budget -/

@[expose] public section
noncomputable section
namespace WeakExchange.ExceptionMap
open HubbardCoexistence HubbardFerro HubbardSurface HotCubes GluePrice TruncatedPair
open scoped BigOperators Classical

variable {d : Dim} {L q : ℕ} [NeZero L] {R w η : ℝ} {I O H : Region d L}

/-- The hot-area, cold-bad and cold-area contributions can be used
separately. The empty and direction charges remain available on every cube. -/
lemma cellBudget_split (R w : ℝ) (q : ℕ) (O H : Region d L) (hH : H ⊆ surfaceCubes d q O)
    (B V Z : Sites d L → ℝ) (c b : ℝ) :
    cellBudget R w q O H B V Z c b =
      c * ((q:ℝ)/R)^(d.toNat-1) * H.card +
      b * (∑ t ∈ surfaceCubes d q O \ H, B t) +
      (∑ _ ∈ surfaceCubes d q O \ H, c/w*((q:ℝ)/R)^(d.toNat-1)) +
      c * (∑ t ∈ surfaceCubes d q O, V t) +
      c * (∑ t ∈ surfaceCubes d q O, Z t) := by
  let S := surfaceCubes d q O
  let A := ((q:ℝ)/R)^(d.toNat-1)
  have he : (∑ t ∈ S, if t ∈ H then c*A else b*B t + c/w*A) =
      c*A*H.card + b*(∑ t ∈ S \ H, B t) + ∑ _ ∈ S \ H, c/w*A := by
    rw [← Finset.sum_inter_add_sum_sdiff S H,Finset.inter_eq_right.mpr hH]
    calc
      _ = (∑ _ ∈ H, c*A) + ∑ t ∈ S \ H, (b*B t + c/w*A) :=
        congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ ht => ite_eq_left ht)
          (Finset.sum_congr rfl fun _ ht => ite_eq_right (Finset.mem_sdiff.mp ht).2)
      _ = _ := by
        rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,
          mul_comm (H.card : ℝ),add_assoc]
  unfold cellBudget
  dsimp only
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,he]

/-- The actual spatial budget pays the weighted adjacency count. The
coefficient on bad cells needs the multiplicity factor only on cold cubes.
No alignment hypothesis is needed for this bound. -/
theorem sum_fullTouching_le_cellBudget (K : Cells d L R w) (hR : 2 ≤ R) (hw : 24 ≤ w)
    (hsize : 40*w*R ≤ q) (hd : q ∣ L) (h2q : 2*q < L) (hη : 2*η < 1)
    (hi : I.Nonempty) (hloc : Localized R w q O I)
    (hplanes : ∀ z : Sites d L, ∀ j, ((planes d I (cube q z) j).card : ℝ) ≤ 10)
    (hH : H ⊆ surfaceCubes d q O) (p : Pair d L)
    (v : Sites d L → Fin 3 → ℝ) (i : SpinGrid.Index w)
    {c B C D : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hC : c * (nearHotCellsConst d * 10) ≤ C) (hD : B * ((3:ℝ)^d.toNat-1) ≤ D) :
    (∑ a ∈ fullTouching K η q I H p,
      if a ∈ nearHotCells K q I H then c*w^(d.toNat-1) else B) ≤
      cellBudget R w q O H (badCost K η q p I) (emptyCost K η q p I)
        (directionCost K q (fun _ => v) i I) C D := by
  refine (sum_fullTouching_le K hR hw hsize hd h2q hη hi hloc hplanes H p hc hB).trans ?_
  rw [cellBudget_split R w q O H hH]
  have hw' : 0 ≤ w := by linarith
  have hr : 0 ≤ R := by linarith
  have hC' := (mul_nonneg hc (mul_nonneg (nearHotCellsConst_pos d).le
    (by norm_num : (0:ℝ) ≤ 10))).trans hC
  have hV (t : Sites d L) : 0 ≤ emptyCost K η q p I t :=
    Finset.sum_nonneg fun _ _ => by split <;> positivity
  have hZ (t : Sites d L) : 0 ≤ directionCost K q (fun _ => v) i I t :=
    directionCost_nonneg K hw' _ _ _ _
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg hC' (Finset.sum_nonneg fun t _ => hZ t))
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg hC' (Finset.sum_nonneg fun t _ => hV t))
  refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun _ _ => by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (by positivity)) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right hD (Finset.sum_nonneg fun _ _ => badCost_nonneg ..))

/-- Aligned cells partition by their owning cube, with no overcount in the
sum over the surface. This equality works also for signed summands. -/
theorem sum_active_by_cube (K : Cells d L R w) (hR : 0 < R) (hd : q ∣ L)
    (hk : K.k ∣ q) (ho : K.offset = 0) (hi : I.Nonempty)
    (hloc : Localized R w q O I) (f : Sites d L → ℝ) :
    (∑ a ∈ JointState.activeBoxes K I, f a) =
      ∑ z ∈ surfaceCubes d q O, ∑ a ∈ cubeActiveCells K q I z, f a := by
  have hq := Nat.pos_of_dvd_of_pos hd (NeZero.pos L)
  have he : JointState.activeBoxes K I = (surfaceCubes d q O).biUnion (cubeActiveCells K q I) := by
    ext a
    rw [Finset.mem_biUnion]
    constructor
    · exact exists_surface_cube K hR hq hi hloc
    · rintro ⟨z,_,ha⟩
      exact cubeActiveCells_subset_activeCells K q I z ha
  rw [he]
  apply Finset.sum_biUnion
  intro z hz t ht hne
  refine Finset.disjoint_left.mpr fun a ha hb => hne ?_
  have hz' := (Finset.mem_filter.mp (show z ∈ surfaceCubes d q O from hz)).1
  have ht' := (Finset.mem_filter.mp (show t ∈ surfaceCubes d q O from ht)).1
  exact ((cubeActive_iff_corner K hk ho hd hz').mp ha).2.trans
    ((cubeActive_iff_corner K hk ho hd ht').mp hb).2.symm

end WeakExchange.ExceptionMap
