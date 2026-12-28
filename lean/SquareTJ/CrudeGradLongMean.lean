-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradLongLayer
public import SquareTJ.CrudeGradMean
public import SquareTJ.Crude55Reduce
import Mathlib

/-!
# The mean of one layer from `LongMean` (`CrudeGradLongMean`)

The layer next to the surface is estimated with the shift, then the mean over the partition is
taken for the whole torus.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

variable {L : ℕ} [NeZero L] {p l : ℕ} [NeZero p]

/-- The mean of `cutDiff` over the partition. -/
def meanDiff (p l : ℕ) [NeZero p] (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) (x y : Sites .d2 L) : ℝ :=
  (uniformLaw (PartDraw .d2 L p l)).mean fun P => cutDiff P χ f x y

lemma boxSum_nonneg {D : Sites .d2 L → Sites .d2 L → ℝ} (hD : ∀ x y, 0 ≤ D x y) (ρ : ℕ)
    (x : Sites .d2 L) : 0 ≤ boxSum D ρ x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hD _ _

lemma mean_boxSum (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) (ρ : ℕ) (x : Sites .d2 L) :
    (uniformLaw (PartDraw .d2 L p l)).mean (fun P => boxSum (cutDiff P χ f) ρ x) =
      boxSum (meanDiff p l χ f) ρ x := by
  unfold boxSum meanDiff
  rw [Law.mean_sum]
  exact Finset.sum_congr rfl fun z _ => Law.mean_sum _ _ _

lemma meanDiff_four (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) (z₀ z₁ z₂ z₃ z₄ : Sites .d2 L) :
    meanDiff p l χ f z₀ z₄ ≤ 4 * (meanDiff p l χ f z₀ z₁ + meanDiff p l χ f z₁ z₂ +
      meanDiff p l χ f z₂ z₃ + meanDiff p l χ f z₃ z₄) := by
  unfold meanDiff
  rw [← Law.mean_add, ← Law.mean_add, ← Law.mean_add, ← Law.mean_scale]
  exact Law.mean_le _ fun P _ => cutDiff_four P χ f z₀ z₁ z₂ z₃ z₄

/-- **Separation**: the shift estimates the layer, the partition is averaged afterwards. -/
theorem separate_mean {q m : ℕ} (hq : 2 ≤ q) (hqL : q ∣ L) (hm : 1 ≤ m) (hmq : 8 * m ≤ q)
    (H : PartDraw .d2 L p l → Sites .d2 L → ℝ) (hH : ∀ P x, 0 ≤ H P x)
    (F : Draw L q p l → ℝ) (hF : ∀ s, F s ≤ ∑ x, open Classical in
      (if nearPlane q m x s.1 then (1 : ℝ) else 0) * H s.2 x) :
    (section8JointLaw2D hq p l).mean F ≤
      24 * m / q * ∑ x, (uniformLaw (PartDraw .d2 L p l)).mean fun P => H P x := by
  classical
  refine ((section8JointLaw2D hq p l).mean_le fun s _ => hF s).trans ?_
  refine (Law.mean_prodUniform (shiftProdLaw (quarticShiftWeights_valid 2 hq))
    (PartDraw .d2 L p l) _).le.trans ?_
  have he (τ : ShiftDraw .d2 q) :
      (∑ P : PartDraw .d2 L p l, ∑ x, (if nearPlane q m x τ then (1 : ℝ) else 0) * H P x) /
          (Fintype.card (PartDraw .d2 L p l) : ℝ) =
        ∑ x, (if nearPlane q m x τ then (1 : ℝ) else 0) *
          (uniformLaw (PartDraw .d2 L p l)).mean fun P => H P x := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Law.mean, uniformLaw]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  refine (Law.mean_le _ fun τ _ => (he τ).le).trans ?_
  refine mean_sum_le _ (Finset.univ : Finset (Sites .d2 L)) (fun τ x => if nearPlane q m x τ then (1 : ℝ) else 0) _
    (fun x _ => ?_) fun x _ => ?_
  · refine Finset.sum_nonneg fun P _ => mul_nonneg ((uniformLaw _).nonnegative P) (hH P x)
  · refine le_trans (le_of_eq (congrArg _ (funext fun τ => ?_))) (nearPlane_prob hq hqL hm hmq x)
    by_cases hτ : nearPlane q m x τ <;> simp [hτ]

/-- One layer of one draw, with the event of the shift. -/
theorem layer_event {ς M : ℝ} {kc q : ℕ} (hq : 0 < q) (hς : 0 < ς) (hς1 : 1280 * ς ≤ 1)
    (hlM : (l : ℝ) ≤ ς * M) (hMkc : ς * M ≤ 8 * ((2 ^ kc : ℕ) : ℝ)) (hMq : 40 * M + 8 ≤ q)
    (hqL : q ∣ L) (hkc : 2 ^ kc ∣ L) (hp : CellParams L p l) (h2l : 2 * l ≤ L)
    {S_O : Finset (Sites .d2 L)} (hS : S_O ⊆ corners .d2 L q) {Q : Sites .d2 L}
    (hQ : Q ∈ corners .d2 L q) (f : Wave .d2 L) (s : Draw L q p l) :
    ∑ e ∈ layerBonds (surf p l (S_O.biUnion (cube q)) s) (cube q Q) M,
        gradAt s.2 (surf p l (S_O.biUnion (cube q)) s) ς kc f e.1 e.2 ≤
      ∑ x, open Classical in (if nearPlane q ⌈4 * M⌉₊ x s.1 then (1 : ℝ) else 0) *
        (4 * (16384 / (ς * M / 8) ^ 6) *
          boxSum (cutDiff s.2 (chiHatQ q Q) f) (layerStep ς M) x) := by
  classical
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hp.l_pos
  have hu1 : 1 ≤ ς * M := hl1.trans hlM
  have hM0 : 0 < M := by
    by_contra h
    push Not at h
    nlinarith
  have huM : 1280 * (ς * M) ≤ M := by nlinarith
  have hqL' : q ≤ L := Nat.le_of_dvd (NeZero.pos L) hqL
  set I := surf p l (S_O.biUnion (cube q)) s with hI
  set ρ := layerStep ς M with hρ
  have hρ2 : (ρ : ℝ) ≤ 17 * (ς * M) := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 16 * (ς * M))).le
    change ((⌈16 * (ς * M)⌉₊ : ℕ) : ℝ) ≤ _
    linarith
  have hadapt := surf_adapted hp h2l (S_O.biUnion (cube q)) (shiftSite s.1) s.2
  have hE := mem_ext_iff hp h2l hadapt
  have hm1 : 4 * M ≤ (⌈4 * M⌉₊ : ℝ) := Nat.le_ceil _
  have hm2 : (⌈4 * M⌉₊ : ℝ) ≤ 4 * M + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  refine (layer_box hς hς1 hu1 hMkc hkc hp h2l s.2 I hadapt (cube q Q) f).trans ?_
  rw [Finset.mul_sum]
  have hK : 0 ≤ 4 * (16384 / (ς * M / 8) ^ 6) := by positivity
  have hHn (x : Sites .d2 L) : 0 ≤ 4 * (16384 / (ς * M / 8) ^ 6) *
      boxSum (cutDiff s.2 (chiHatQ q Q) f) ρ x :=
    mul_nonneg hK (boxSum_nonneg (cutDiff_nonneg s.2 _ f) ρ x)
  have hterm : ∀ x ∈ layerSites I (cube q Q) M, 4 * (16384 / (ς * M / 8) ^ 6) *
      boxSum (diffAt s.2 I f) ρ x = (if nearPlane q ⌈4 * M⌉₊ x s.1 then (1 : ℝ) else 0) *
        (4 * (16384 / (ς * M / 8) ^ 6) * boxSum (cutDiff s.2 (chiHatQ q Q) f) ρ x) := by
    intro x hx
    obtain ⟨hxI, hxY, h1, h2⟩ := Finset.mem_filter.mp hx
    have hIne : I.Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      have : Whitney.torusDist I x = 0 := by simp [h0, Whitney.torusDist]
      rw [this] at h1
      norm_num at h1
      linarith
    have hev : nearPlane q ⌈4 * M⌉₊ x s.1 := by
      refine nearPlane_of_dist hp h2l (by have := hp.l_pos; omega) hqL hS s
        (Finset.mem_compl.mp hxI) hIne ?_ ?_
      · have : ((Whitney.torusDist I x + 6 * l + 1 : ℕ) : ℝ) < (⌈4 * M⌉₊ : ℝ) := by
          push_cast; linarith
        exact_mod_cast this
      · have : ((2 * ⌈4 * M⌉₊ : ℕ) : ℝ) ≤ q := by push_cast; linarith
        have : 2 * ⌈4 * M⌉₊ ≤ q := by exact_mod_cast this
        omega
    rw [ite_eq_left hev, one_mul]
    congr 1
    obtain ⟨y, hy, hxy⟩ := mem_thicken_iff.mp hxY
    have hz (z : Sites .d2 L)
        (hz : z ∈ Finset.univ.filter fun z : Sites .d2 L => (torusMaxDist x z : ℝ) < ρ) :
        partCellOf s.2 z ∈ partExtCells s.2 I ∧ chiHatQ q Q z = 1 := by
      have hd := (Finset.mem_filter.mp hz).2
      have t1 := torusDist_near I x z
      have hpos : (0 : ℝ) < Whitney.torusDist I z := by linarith
      refine ⟨(hE z).mp (Finset.mem_compl.mpr fun hzI => ?_), ?_⟩
      · rw [Whitney.torusDist_eq_zero_of_mem hzI] at hpos
        norm_num at hpos
      · refine chiHatQ_eq_one_of_mem (Crude.thicken_cube_subset_enlarged hq hqL hQ le_rfl
          (mem_thicken_iff.mpr ⟨y, hy, ?_⟩))
        have t2 : (torusMaxDist z y : ℝ) ≤ torusMaxDist z x + torusMaxDist x y := by
          exact_mod_cast CellSurface.torusMaxDist_triangle' z x y
        rw [CellSurface.torusMaxDist_comm' z x] at t2
        linarith
    refine Finset.sum_congr rfl fun z hz1 => Finset.sum_congr rfl fun z' hz2 => ?_
    rw [diffAt_eq_fullDiff s.2 I f (hz z hz1).1 (hz z' hz2).1,
      cutDiff_eq s.2 f (hz z hz1).2 (hz z' hz2).2]
  rw [Finset.sum_congr rfl hterm]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => ?_
  exact mul_nonneg (by split_ifs <;> norm_num) (hHn x)

end SquareTJ.CrudeGrad
