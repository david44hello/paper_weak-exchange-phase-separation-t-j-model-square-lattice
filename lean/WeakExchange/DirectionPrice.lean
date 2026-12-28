-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ActivePrices
public import WeakExchange.SpinGrid
import Mathlib

/-! # Average cost of the exceptional spin directions -/

@[expose] public section
noncomputable section
namespace WeakExchange.TruncatedPair
open HotCubes GluePrice HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators Classical

variable {d : Dim} {L q : ℕ} [NeZero L] {R w η : ℝ} {O I : Region d L}
  {π : Law (Region d L)} {z : Sites d L}

/-- The reference direction may vary with the surface and the cell.
It is chosen independently of the sea direction i. -/
def directionCost (K : Cells d L R w) (q : ℕ)
    (v : Region d L → Sites d L → Fin 3 → ℝ)
    (i : SpinGrid.Index w) (I : Region d L) (z : Sites d L) :=
  w^d.toNat * ∑ a ∈ cubeActiveCells K q I z,
    if vecNorm (v I a + SpinGrid.dir w i) ≤ 3/w then (1:ℝ) else 0

def directionFactor (d : Dim) : ℝ := activeCellsConst d * 10 * 256

lemma directionFactor_pos (d : Dim) : 0 < directionFactor d :=
  mul_pos (mul_pos (activeCellsConst_pos d) (by norm_num)) (by norm_num)

lemma directionCost_nonneg (K : Cells d L R w) (hw : 0 ≤ w)
    (v : Region d L → Sites d L → Fin 3 → ℝ)
    (i : SpinGrid.Index w) (I : Region d L) (z : Sites d L) :
    0 ≤ directionCost K q v i I z :=
  mul_nonneg (pow_nonneg hw _) (Finset.sum_nonneg fun _ _ => by split <;> simp)

theorem directionCost_mean (K : Cells d L R w) (hπ : SurfaceLaw d R w 10 q O π)
    (hq : 0 < q) (h2q : 2*q < L) (hR : 2 ≤ R) (hw : 1 ≤ w) (h6 : 6*w*R ≤ q)
    (v : Region d L → Sites d L → Fin 3 → ℝ) (z : Sites d L) :
    (SpinGrid.law w).mean (fun i => π.mean (fun I => directionCost K q v i I z)) ≤
      directionFactor d / w * ((q:ℝ)/R)^(d.toNat-1) := by
  have hw' := zero_lt_one.trans_le hw
  have he := Law.means_commute (SpinGrid.law w) π
    (fun i I => directionCost K q v i I z)
  rw [he]
  refine π.mean_const_le fun I hI => ?_
  have hv := card_activeCells_cube_le hq (by omega) h2q hR hw h6 K (hπ.1 I hI).2.2.1 z
  let f (a : Sites d L) (i : SpinGrid.Index w) :=
    if vecNorm (v I a + SpinGrid.dir w i) ≤ 3/w then (1:ℝ) else 0
  let S := cubeActiveCells K q I z
  change (SpinGrid.law w).mean (fun i => w^d.toNat * ∑ a ∈ S, f a i) ≤ _
  rw [Law.mean_scale,Law.mean_sum]
  calc
    _ ≤ w^d.toNat * ∑ _ ∈ S, 256/w^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ => SpinGrid.cap_mean hw' (v I a)))
        (by positivity)
    _ = w^d.toNat * ((S.card:ℝ)*(256/w^2)) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ w^d.toNat * (activeCellsConst d * 10 * (((q:ℝ)/R)/w)^(d.toNat-1)*(256/w^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv (by positivity)) (by positivity)
    _ = _ := by
      unfold directionFactor
      have hew : w^d.toNat = w^(d.toNat-1)*w := by
        rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ d.toNat by cases d <;> decide)]
      rw [hew,div_pow ((q:ℝ)/R) w]
      field_simp

end WeakExchange.TruncatedPair
