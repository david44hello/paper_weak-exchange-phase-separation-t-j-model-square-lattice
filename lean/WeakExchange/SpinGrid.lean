-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GluePriceWeights
public import WeakExchange.TextureMatrix
public import WeakExchange.CappedCost
import Mathlib

/-! # A finite choice of directions for the antipodal cost

A square in the northern hemisphere suffices. Its projection to the
first two coordinates is a grid of mesh 8/w. A ball of radius 3/w
about any vector meets this grid in at most one direction.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.SpinGrid
open GluePrice HubbardCoexistence HubbardFerro HubbardSurface
open HubbardTexture (sq2)
open scoped BigOperators Classical

abbrev Index (w : ℝ) := Fin (⌊w/16⌋₊+1) × Fin (⌊w/16⌋₊+1)

def law (w : ℝ) : Law (Index w) where
  weight _ := 1 / (Fintype.card (Index w):ℝ)
  nonnegative _ := by positivity
  total := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one_div,div_self]
    exact_mod_cast Fintype.card_ne_zero

def coord (w : ℝ) (i : ℕ) := 8*(i:ℝ)/w

def dir (w : ℝ) (i : Index w) : Fin 3 → ℝ :=
  let x := coord w i.1
  let y := coord w i.2
  ![x,y,Real.sqrt (1-x^2-y^2)]

def spin (w : ℝ) (i : Index w) : Spinor := spinorOfDir (dir w i)

lemma spin_unit (w : ℝ) (i : Index w) : sq2 (spin w i) = 1 :=
  spinorOfDir_unit _

variable {w : ℝ}

lemma coord_sq (hw : 0 < w) (i : Fin (⌊w/16⌋₊+1)) : (coord w i)^2 ≤ 1/4 := by
  have hi : (i.val:ℝ) ≤ w/16 :=
    (Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)).trans (Nat.floor_le (by positivity))
  have hlo : 0 ≤ coord w i := by unfold coord; positivity
  have hhi : coord w i ≤ 1/2 := (div_le_iff₀ hw).mpr (by linarith)
  nlinarith

lemma dir_unit (hw : 0 < w) (i : Index w) : ∑ a, dir w i a ^ 2 = 1 := by
  have h : 0 ≤ 1 - (coord w i.1)^2 - (coord w i.2)^2 :=
    by linarith [coord_sq hw i.1,coord_sq hw i.2]
  simp [Fin.sum_univ_three,dir,Real.sq_sqrt h]

lemma spin_dir (hw : 0 < w) (i : Index w) : blochVec (spin w i) = dir w i :=
  blochVec_spinorOfDir (dir_unit hw i)

lemma component_le (v : Fin 3 → ℝ) (j : Fin 3) : |v j| ≤ vecNorm v := by
  have ht : (v j)^2 ≤ vecNormSq v :=
    Finset.single_le_sum (f := fun a => v a ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h₀ := vecNorm_nonneg v
  rw [← sq_vecNorm] at ht
  rw [← sq_abs] at ht
  exact le_of_sq_le_sq ht h₀

private lemma coord_unique (hw : 0 < w) (a : ℝ) (i j : ℕ)
    (hi : |a + coord w i| ≤ 3/w) (hj : |a + coord w j| ≤ 3/w) : i = j := by
  have h (k : ℕ) (hk : |a + coord w k| ≤ 3/w) :
      -3 ≤ a*w + 8*(k:ℝ) ∧ a*w + 8*(k:ℝ) ≤ 3 := by
    have h' := (le_div_iff₀ hw).mp hk
    have hmul : |(a + coord w k)*w| ≤ 3 := by
      rw [abs_mul,abs_of_pos hw]; exact h'
    rw [add_mul,coord,div_mul_cancel₀ _ hw.ne'] at hmul
    exact abs_le.mp hmul
  obtain ⟨hi₁,hi₂⟩ := h i hi
  obtain ⟨hj₁,hj₂⟩ := h j hj
  have hi' : i < j+1 := by exact_mod_cast (show (i:ℝ) < j+1 by linarith)
  have hj' : j < i+1 := by exact_mod_cast (show (j:ℝ) < i+1 by linarith)
  omega

theorem cap_unique (hw : 0 < w) (v : Fin 3 → ℝ) {i j : Index w}
    (hi : vecNorm (v + dir w i) ≤ 3/w)
    (hj : vecNorm (v + dir w j) ≤ 3/w) : i = j := by
  apply Prod.ext
  · exact Fin.ext (coord_unique hw (v 0) i.1 j.1 ((component_le _ 0).trans hi)
      ((component_le _ 0).trans hj))
  · exact Fin.ext (coord_unique hw (v 1) i.2 j.2 ((component_le _ 1).trans hi)
      ((component_le _ 1).trans hj))

theorem cap_mean (hw : 0 < w) (v : Fin 3 → ℝ) :
    (law w).mean (fun i => if vecNorm (v + dir w i) ≤ 3/w then 1 else 0) ≤ 256/w^2 := by
  let F := Finset.univ.filter fun i : Index w => vecNorm (v + dir w i) ≤ 3/w
  have hF : F.card ≤ 1 := Finset.card_le_one.mpr fun _ hi _ hj =>
    cap_unique hw v (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hs : w ≤ 16 * ((⌊w/16⌋₊:ℝ)+1) := by linarith [Nat.lt_floor_add_one (w/16)]
  have hc : w^2 ≤ 256*(Fintype.card (Index w):ℝ) := by
    simp only [Index,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    linarith [pow_le_pow_left₀ hw.le hs 2]
  unfold Law.mean
  simp only [law,← Finset.mul_sum,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  change 1 / (Fintype.card (Index w):ℝ) * (F.card:ℝ) ≤ _
  refine le_trans (mul_le_of_le_one_right (by positivity) (by exact_mod_cast hF)) ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact hc

end WeakExchange.SpinGrid
