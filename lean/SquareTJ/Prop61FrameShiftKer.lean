-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GlueCov2D
public import SquareTJ.SurfaceTexture
import Mathlib

/-!
# Translation of the Whitney averages and of the wide window (`SquareTJ.Prop61FrameShiftKer`)

The Whitney kernel of a region is covariant under translations by corners of the dyadic grid of
length `2 ^ kc`. The wide-window direction and all distances are covariant under all translations.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Prop61Frame

open WeakExchange WeakExchange.CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.GlueCov2D
open HubbardCoexistence HubbardFerro HubbardSurface
open scoped BigOperators

local instance instDecidableEqSitesFrameKer {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L]

lemma maxDist_add (x y a : Sites .d2 L) : torusMaxDist (x + a) (y + a) = torusMaxDist x y := by
  unfold torusMaxDist
  refine Finset.sup_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, add_sub_add_right_eq_sub]

lemma add_mem_shift {O : Region .d2 L} {a x : Sites .d2 L} : x + a ∈ shiftRegion O a ↔ x ∈ O := by
  rw [mem_shiftRegion, add_sub_cancel_right]

lemma shift_neg (O : Region .d2 L) (a : Sites .d2 L) :
    shiftRegion (shiftRegion O a) (-a) = O := by
  ext x; simp only [mem_shiftRegion, sub_neg_eq_add, add_sub_cancel_right]

lemma sum_shift {M : Type*} [AddCommMonoid M] (O : Region .d2 L) (a : Sites .d2 L)
    (F : Sites .d2 L → M) : ∑ x ∈ shiftRegion O a, F x = ∑ x ∈ O, F (x + a) := by
  unfold shiftRegion
  exact Finset.sum_image fun x _ y _ h => add_right_cancel h

lemma card_shift (O : Region .d2 L) (a : Sites .d2 L) : (shiftRegion O a).card = O.card :=
  Finset.card_image_of_injective O (add_left_injective a)

lemma shift_subset {O O' : Region .d2 L} (h : O ⊆ O') (a : Sites .d2 L) :
    shiftRegion O a ⊆ shiftRegion O' a := Finset.image_subset_image h

lemma torusDist_shift (I : Region .d2 L) (a x : Sites .d2 L) :
    Whitney.torusDist (shiftRegion I a) (x + a) = Whitney.torusDist I x := by
  unfold Whitney.torusDist
  by_cases h : I.Nonempty
  · have h' : (shiftRegion I a).Nonempty := h.image _
    rw [dite_eq_left h, dite_eq_left h']
    refine le_antisymm (Finset.le_inf' _ _ fun y hy => ?_) (Finset.le_inf' _ _ fun y hy => ?_)
    · have := Finset.inf'_le (torusMaxDist (x + a)) (add_mem_shift.mpr hy : y + a ∈ shiftRegion I a)
      rwa [maxDist_add] at this
    · have := Finset.inf'_le (torusMaxDist x) (mem_shiftRegion.mp hy)
      rwa [← maxDist_add x (y - a) a, sub_add_cancel] at this
  · have h' : ¬ (shiftRegion I a).Nonempty := by
      rw [Finset.not_nonempty_iff_eq_empty] at h ⊢
      rw [h]; rfl
    rw [dite_eq_right h, dite_eq_right h']

lemma wideRadius_shift (ς ζ R : ℝ) (I : Region .d2 L) (a x : Sites .d2 L) :
    wideRadius2D ς ζ R (shiftRegion I a) (x + a) = wideRadius2D ς ζ R I x := by
  unfold wideRadius2D
  rw [torusDist_shift]

lemma neg_mem_corners {k : ℕ} (hkL : k ∣ L) {a : Sites .d2 L} (ha : a ∈ corners .d2 L k) :
    -a ∈ corners .d2 L k := by
  simp only [corners, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  intro j
  rw [Pi.neg_apply, ZMod.neg_val]
  split_ifs
  · exact dvd_zero _
  · exact Nat.dvd_sub hkL (ha j)

lemma corners_mono {k q : ℕ} (hkq : k ∣ q) {a : Sites .d2 L} (ha : a ∈ corners .d2 L q) :
    a ∈ corners .d2 L k := by
  simp only [corners, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  exact fun j => hkq.trans (ha j)

section Grid
variable {kc : ℕ}

lemma grid_shift (hkL : 2 ^ kc ∣ L) {a : Sites .d2 L} (ha : a ∈ corners .d2 L (2 ^ kc)) {k : ℕ}
    (hk : k ≤ kc) (u : Fin Dim.d2.toNat → ℤ) {W : Region .d2 L}
    (hW : W ∈ Whitney.dyadicGrid .d2 L k u) :
    shiftRegion W a ∈ Whitney.dyadicGrid .d2 L k u := by
  have hkk : 2 ^ k ∣ 2 ^ kc := pow_dvd_pow 2 hk
  rcases Finset.mem_image.mp hW with ⟨c, hc, rfl⟩
  refine Finset.mem_image.mpr ⟨c + a, mem_corners_add_of_dvd (dvd_refl (2 ^ k))
    (hkk.trans hkL) hc (corners_mono hkk ha), ?_⟩
  refine Eq.trans ?_ (cube_image_add (2 ^ k) (c + Whitney.shiftSite u) a).symm
  exact congrArg (cube (2 ^ k)) (add_right_comm c a (Whitney.shiftSite u))

lemma admissible_shift (ς : ℝ) (E : Region .d2 L) (k : ℕ) {W : Region .d2 L} (a : Sites .d2 L)
    (h : Whitney.whitneyAdmissible ς E k W) :
    Whitney.whitneyAdmissible ς (shiftRegion E a) k (shiftRegion W a) := by
  refine ⟨shift_subset h.1 a, h.2.imp id fun h2 w hw z hz => ?_⟩
  have h3 := h2 (w - a) (mem_shiftRegion.mp hw) (z - a) (by
    rw [Finset.mem_compl] at hz ⊢
    exact fun h => hz (mem_shiftRegion.mpr h))
  rwa [← maxDist_add (w - a) (z - a) a, sub_add_cancel, sub_add_cancel] at h3

lemma admissibleCubes_shift (hkL : 2 ^ kc ∣ L) {a : Sites .d2 L} (ha : a ∈ corners .d2 L (2 ^ kc))
    (ς : ℝ) (E : Region .d2 L) (u : Fin Dim.d2.toNat → ℤ) {W : Region .d2 L}
    (hW : W ∈ Whitney.admissibleCubes .d2 L ς kc E u) :
    shiftRegion W a ∈ Whitney.admissibleCubes .d2 L ς kc (shiftRegion E a) u := by
  obtain ⟨k, hk, hg, hadm⟩ := Whitney.mem_admissibleCubes_iff.mp hW
  exact Whitney.mem_admissibleCubes_iff.mpr
    ⟨k, hk, grid_shift hkL ha hk u hg, admissible_shift ς E k a hadm⟩

lemma whitneyCubes_shift (hkL : 2 ^ kc ∣ L) {a : Sites .d2 L} (ha : a ∈ corners .d2 L (2 ^ kc))
    (ς : ℝ) (E : Region .d2 L) (u : Fin Dim.d2.toNat → ℤ) {W : Region .d2 L}
    (hW : W ∈ Whitney.whitneyCubes .d2 L ς kc E u) :
    shiftRegion W a ∈ Whitney.whitneyCubes .d2 L ς kc (shiftRegion E a) u := by
  refine Finset.mem_filter.mpr
    ⟨admissibleCubes_shift hkL ha ς E u (Whitney.whitneyCubes_mem_admissible hW), ?_⟩
  intro W' hW' hsub
  have h1 := admissibleCubes_shift hkL (neg_mem_corners hkL ha) ς _ u hW'
  rw [shift_neg] at h1
  have h2 := shift_subset hsub (-a)
  rw [shift_neg] at h2
  have h3 := Whitney.whitneyCubes_maximal hW h1 h2
  rw [h3]
  have := shift_neg W' (-a)
  rwa [neg_neg] at this

lemma projKernel_shift (hkL : 2 ^ kc ∣ L) {a : Sites .d2 L} (ha : a ∈ corners .d2 L (2 ^ kc))
    (ς : ℝ) (E : Region .d2 L) (u : Fin Dim.d2.toNat → ℤ) (x y : Sites .d2 L) :
    Whitney.projKernel .d2 L ς kc (shiftRegion E a) u (x + a) (y + a) =
      Whitney.projKernel .d2 L ς kc E u x y := by
  unfold Whitney.projKernel
  symm
  refine Finset.sum_bij' (fun W _ => shiftRegion W a) (fun W _ => shiftRegion W (-a))
    (fun W hW => whitneyCubes_shift hkL ha ς E u hW) (fun W hW => ?_)
    (fun W _ => shift_neg W a) (fun W _ => ?_) (fun W _ => ?_)
  · have := whitneyCubes_shift hkL (neg_mem_corners hkL ha) ς _ u hW
    rwa [shift_neg] at this
  · have := shift_neg W (-a)
    rwa [neg_neg] at this
  · simp only [add_mem_shift, card_shift]

lemma whitneyKernel_shift (hkL : 2 ^ kc ∣ L) {a : Sites .d2 L} (ha : a ∈ corners .d2 L (2 ^ kc))
    (ς : ℝ) (E : Region .d2 L) (x y : Sites .d2 L) :
    Whitney.whitneyKernel .d2 L ς kc (shiftRegion E a) (x + a) (y + a) =
      Whitney.whitneyKernel .d2 L ς kc E x y := by
  unfold Whitney.whitneyKernel
  exact congrArg _ (Finset.sum_congr rfl fun u _ => projKernel_shift hkL ha ς E u x y)

end Grid

/-- Kernel averages are covariant. -/
lemma avgOp_shift {H : Type*} [AddCommMonoid H] [Module ℝ H] {E : Region .d2 L} {a : Sites .d2 L}
    {S S' : Sites .d2 L → Sites .d2 L → ℝ} (hS : ∀ x y, S' (x + a) (y + a) = S x y)
    {F F' : Sites .d2 L → H} (hF : ∀ y, F' (y + a) = F y) (x : Sites .d2 L) :
    avgOp (shiftRegion E a) S' F' (x + a) = avgOp E S F x := by
  unfold avgOp
  rw [sum_shift]
  exact Finset.sum_congr rfl fun y _ => by rw [hS, hF]

lemma wideWeight_shift {E : Region .d2 L} {a : Sites .d2 L} {b b' : Sites .d2 L → ℝ}
    (hb : ∀ x, b' (x + a) = b x) (x z : Sites .d2 L) :
    SurfaceTexture.wideWeight (shiftRegion E a) b' (x + a) (z + a) =
      SurfaceTexture.wideWeight E b x z := by
  unfold SurfaceTexture.wideWeight
  simp only [sum_shift, maxDist_add, hb, add_mem_shift]

/-- The wide-window direction is covariant. -/
lemma wideBlochDir_shift {E : Region .d2 L} {a : Sites .d2 L} {b b' : Sites .d2 L → ℝ}
    (hb : ∀ x, b' (x + a) = b x) {χ χ' : Sites .d2 L → Spinor} (hχ : ∀ x, χ' (x + a) = χ x)
    (x : Sites .d2 L) :
    SurfaceTexture.wideBlochDir (shiftRegion E a) b' χ' (x + a) =
      SurfaceTexture.wideBlochDir E b χ x := by
  unfold SurfaceTexture.wideBlochDir
  refine congrArg (WithLp.toLp 2) (funext fun i => ?_)
  unfold SurfaceTexture.wideBloch
  rw [sum_shift]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [wideWeight_shift hb]
  exact congrArg (fun v => SurfaceTexture.wideWeight E b x y * (blochDir v).ofLp i) (hχ y)

lemma adj_add (x y a : Sites .d2 L) :
    (torusGraph Dim.d2.toNat L).Adj (x + a) (y + a) ↔ (torusGraph Dim.d2.toNat L).Adj x y := by
  simp only [torusGraph, ne_eq, add_left_inj, add_right_comm _ a]

end SquareTJ.Prop61Frame
