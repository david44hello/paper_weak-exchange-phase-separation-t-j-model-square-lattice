-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Statements2D
public import WeakExchange.WeightedMoments
public import WeakExchange.JointReadLabels
public import WeakExchange.OutsideSurface
public import WeakExchange.LabelLocal
public import WeakExchange.CrudeSigma
import all HubbardDoping.Spin.OneCell
import Mathlib

/-!
# Proof of the 2D Two-Size No-Reading Spin-Label Law (`SquareTJ.NoReadLaw2D`)

Proved here: `Statements2D.NoReadSpinLaw2D c₀` for every `c₀ > 0`, without further hypotheses. Steps:
1. Cell geometry for the literal `[J] §8.1` random partition `PartDraw .d2 L p l`:
   card lower bound `l² ≤ |partCell P J|`, diameter bound `≤ 2 l`, and hole containment
   `partCell P (partCellOf P x) ⊆ nonVoidZone .d2 L q u` for `D.allowed` states.
2. Conditional hole-density identities, pointwise leaf bounds (`partRawPair_fits_kind`),
   trace masking (`part_cubeOcc_mask`, `part_cubeOcc_loss_le`), and pointwise bad-cell transfer
   (`part_untruncBadCharge_pointwise_le`) for `partRawPair` / `partTruncPair`.
3. Borel measurability and `allMeasure` integrability for all seven `noReadCubeObs2D` observables
   and all `reductionCostObs2D` observables (via discrete-valued decomposition over
   `partNoReadRegion τ P Z ω : Region .d2 L`).
4. Localized the paper Eq. `(7.3)` (`part_local_traceLoss_le`, `partSingleMean2D_traceLoss_le`) on `PartDraw .d2 L p l` with
   ZERO `1 / N_read` term, via `NoRead.lemma_2_2_b` and
   `WeakExchange.Crude.weighted_sum_readings_singletIn_offsets_le`.
5. Two-size 50/50 Carathéodory sample extraction (`finite_twoSize_law`) via
   `WeakExchange.Moments.weighted_law`, assembling `theorem noReadSpinLaw2D`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.NoReadLaw2D

open Filter Topology MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.NoRead SquareTJ.NoReadOutside2D SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Matrix ComplexOrder ComplexConjugate

private lemma absorb_scalePair_eq {L : ℕ} [NeZero L]
    (pf : Pair .d2 L) (u : Sites .d2 L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) :
    Absorb.scalePair pf u hu = Outside.scalePair pf u hu := rfl

/-! ### Part 1: `PartDraw .d2 L p l` cell geometry and non-void containment -/

section PartDrawGeom

variable {L p l : ℕ} [NeZero L] [NeZero p]

omit [NeZero p] in
lemma partCell_eq_piFinset (P : PartDraw .d2 L p l) (J : CellIndex .d2 p) :
    partCell P J = Fintype.piFinset (fun i : Fin Dim.d2.toNat => coordCell L p l (P i) (J i)) := by
  ext x
  simp [partCell]

omit [NeZero p] in
lemma partCell_card_ge (hp : CellParams L p l) (h2l : 2 * l ≤ L)
    (P : PartDraw .d2 L p l) (J : CellIndex .d2 p) :
    l ^ 2 ≤ (partCell P J).card := by
  rw [partCell_eq_piFinset, Fintype.card_piFinset]
  have hcoord : ∀ i : Fin Dim.d2.toNat, l ≤ (coordCell L p l (P i) (J i)).card := by
    intro i
    have hb := cellLen_bounds hp (P i).1 (J i)
    unfold coordCell
    rw [card_torIco _ (hb.2.trans h2l)]
    exact hb.1
  change l ^ 2 ≤ ∏ i : Fin 2, (coordCell L p l (P i) (J i)).card
  rw [Fin.prod_univ_two, sq]
  exact Nat.mul_le_mul (hcoord ⟨0, by decide⟩) (hcoord ⟨1, by decide⟩)

omit [NeZero p] in
lemma partCell_offset (hp : CellParams L p l)
    (P : PartDraw .d2 L p l) (J : CellIndex .d2 p)
    {x y : Sites .d2 L} (hx : x ∈ partCell P J) (hy : y ∈ partCell P J) :
    ∃ u : Fin Dim.d2.toNat → ℤ, (∀ i : Fin Dim.d2.toNat, |u i| ≤ (2 * l : ℤ)) ∧
      y = x + fun i => (u i : ZMod L) := by
  have hx' := (mem_partCell_iff P J x).mp hx
  have hy' := (mem_partCell_iff P J y).mp hy
  refine ⟨fun i =>
    ((y i - endPt L p l (P i) (J i)).val : ℤ) - ((x i - endPt L p l (P i) (J i)).val : ℤ),
    fun i => ?_, ?_⟩
  · have hb := (cellLen_bounds hp (P i).1 (J i)).2
    have hxi : (x i - endPt L p l (P i) (J i)).val < cellLen L p l (P i).1 (J i) :=
      mem_torIco.mp (hx' i)
    have hyi : (y i - endPt L p l (P i) (J i)).val < cellLen L p l (P i).1 (J i) :=
      mem_torIco.mp (hy' i)
    dsimp only
    rw [abs_le]; constructor <;> omega
  · funext i
    simp only [Pi.add_apply, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring

lemma partCell_subset_enlarged_of_mem_cube {q : ℕ} (hp : CellParams L p l)
    (hq : 0 < q) (hL : q ∣ L) (h2l : 2 * l ≤ q) (hqL : q ≤ L)
    (P : PartDraw .d2 L p l) {c x : Sites .d2 L} (hc : c ∈ corners .d2 L q)
    (hx : x ∈ cube q c) :
    partCell P (partCellOf P x) ⊆ enlarged .d2 L q c := by
  have h2lL : 2 * l ≤ L := h2l.trans hqL
  intro y hy
  have hxP : x ∈ partCell P (partCellOf P x) := mem_partCell_partCellOf hp h2lL P x
  obtain ⟨u_off, hu_off, hy_eq⟩ := partCell_offset hp P (partCellOf P x) hxP hy
  exact Outside.mem_enlarged_of_offset hc hq hL hqL hx u_off
    (fun i => (hu_off i).trans (by exact_mod_cast h2l)) hy_eq

lemma partCell_hole_subset_nonVoidZone {q : ℕ} (D : Grid .d2 L q) {J b : ℝ}
    {u : Sites .d2 L → Kind} {X : Finset (Sites .d2 L)}
    (hfits : ∀ a ∈ corners .d2 L q, D.fits J b (u a) a X)
    (hp : CellParams L p l) (h2l : 2 * l ≤ q)
    (P : PartDraw .d2 L p l) {x : Sites .d2 L} (hx : x ∈ X) :
    partCell P (partCellOf P x) ⊆ Outside.nonVoidZone .d2 L q u := by
  have hqL : q ≤ L := Nat.le_of_dvd (NeZero.pos L) D.divides
  obtain ⟨hc_nv, _⟩ := Outside.hole_mem_nonVoidZone D hfits hx
  have hc : Outside.siteCorner q x ∈ corners .d2 L q := (Finset.mem_filter.mp hc_nv).1
  have hxc : x ∈ cube q (Outside.siteCorner q x) := Outside.mem_cube_siteCorner D.positive x
  intro y hy
  exact Finset.mem_biUnion.mpr ⟨Outside.siteCorner q x, hc_nv,
    partCell_subset_enlarged_of_mem_cube hp D.positive D.divides h2l hqL P hc hxc hy⟩

lemma cellSites_partCellOf_subset (hp : CellParams L p l) (h2l : 2 * l ≤ L)
    (P : PartDraw .d2 L p l) (X : Finset (Sites .d2 L)) (J : CellIndex .d2 p) :
    cellSites (partCellOf P) X J ⊆ partCell P J := by
  intro x hx
  have hJ : partCellOf P x = J := (Finset.mem_filter.mp hx).2.1
  exact (partCellOf_eq_iff hp h2l P x J).mp hJ

lemma mem_partNoReadRegion_iff (hp : CellParams L p l) (h2l : 2 * l ≤ L)
    {τ : ℝ} {P : PartDraw .d2 L p l} {Z : Region .d2 L}
    {ω : CellIndex .d2 p → Label (Sites .d2 L)} {x : Sites .d2 L} :
    x ∈ partNoReadRegion τ P Z ω ↔
      partCell P (partCellOf P x) ⊆ Z ∧
        (((ω (partCellOf P x)).2 ∩ partCell P (partCellOf P x)).card : ℝ) ≤
          τ * ((partCell P (partCellOf P x)).card : ℝ) := by
  unfold partNoReadRegion
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨J, _, hxJ⟩
    dsimp only at hxJ
    split_ifs at hxJ with hcond
    · have hEq : partCellOf P x = J := (partCellOf_eq_iff hp h2l P x J).mpr hxJ
      rwa [hEq]
    · simp at hxJ
  · intro hcond
    refine ⟨partCellOf P x, Finset.mem_univ _, ?_⟩
    dsimp only
    split_ifs with h
    · exact mem_partCell_partCellOf hp h2l P x
    · exact absurd (by convert hcond) h

end PartDrawGeom

/-! ### Part 2: `PartDraw` spin-label identities, leaf bounds, and measurability -/

section PartDrawLabels

variable {L p l : ℕ} [NeZero L] [NeZero p]

@[simp] lemma partRawPair_Ω (P : PartDraw .d2 L p l) (φ : TJConf (Sites .d2 L) → ℂ)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    (partRawPair P φ ω).Ω = Finset.univ := rfl

@[simp] lemma partRawPair_χ (P : PartDraw .d2 L p l) (φ : TJConf (Sites .d2 L) → ℂ)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    (partRawPair P φ ω).χ = partLabelSpinor P ω := rfl

@[simp] lemma partRawPair_Γ (P : PartDraw .d2 L p l) (φ : TJConf (Sites .d2 L) → ℂ)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    (partRawPair P φ ω).Γ = partRawDensityMatrix P φ ω :=
  posSemidefFactor_mul_conjTranspose (partRawDensityMatrix_posSemidef P φ ω)

@[simp] lemma partTruncPair_Ω (P : PartDraw .d2 L p l) (Ω : Region .d2 L)
    (φ : TJConf (Sites .d2 L) → ℂ) (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    (partTruncPair P Ω φ ω).Ω = Ω := by
  ext x
  simp [partTruncPair, Pair.truncate, Outside.regionInd]

@[simp] lemma partTruncPair_χ (P : PartDraw .d2 L p l) (Ω : Region .d2 L)
    (φ : TJConf (Sites .d2 L) → ℂ) (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    (partTruncPair P Ω φ ω).χ = partLabelSpinor P ω := rfl

lemma partTruncPair_Γ_apply (P : PartDraw .d2 L p l) (Ω : Region .d2 L)
    (φ : TJConf (Sites .d2 L) → ℂ) (ω : CellIndex .d2 p → Label (Sites .d2 L))
    (a b : Orb .d2 L) :
    (partTruncPair P Ω φ ω).Γ a b =
      if a.1 ∈ Ω ∧ b.1 ∈ Ω then partRawDensityMatrix P φ ω a b else 0 := by
  unfold partTruncPair
  rw [Pair.truncate_kernel, partRawPair_Γ]
  unfold Outside.regionInd
  by_cases ha : a.1 ∈ Ω <;> by_cases hb : b.1 ∈ Ω <;> simp [ha, hb]

lemma partLabelAmp_eq_zero_of_holes {Q : Finset (Sites .d2 L) → Prop}
    {φ : TJConf (Sites .d2 L) → ℂ} (hφ : ∀ η, ¬Q (holes η) → φ η = 0)
    (P : PartDraw .d2 L p l) (ω : CellIndex .d2 p → Label (Sites .d2 L))
    {X : Finset (Sites .d2 L)} (hX : ¬Q X) :
    partLabelAmp P φ ω X = 0 := by
  have hmk : ∀ η : TJConf (Sites .d2 L), holes η = X → φ η = 0 := fun η hη =>
    hφ η (by rwa [hη])
  unfold partLabelAmp ampl
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [holeVec_eq]
  split_ifs with h
  · rw [hmk _ (by convert holes_mkConf X σ), mul_zero]
  · rw [mul_zero]

lemma isFiniteMeasure_allMeasure_part (L p : ℕ) [NeZero L] [NeZero p] :
    IsFiniteMeasure (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := by
  have : IsFiniteMeasure (labelMeasure (Sites .d2 L)) := by
    unfold labelMeasure; infer_instance
  unfold allMeasure; infer_instance

lemma partRawPair_site_diag (P : PartDraw .d2 L p l) (φ : TJConf (Sites .d2 L) → ℂ)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) (x : Sites .d2 L) :
    ∑ i : Fin 2, ((partRawPair P φ ω).Γ (x, i) (x, i)).re =
      ∑ Y : Finset (Sites .d2 L), ‖partNormOneHoleAmp P φ ω Y x‖ ^ 2 := by
  rw [partRawPair_Γ]
  simp only [partRawDensityMatrix, Matrix.of_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Y _ => ?_
  have h1 : ∀ i : Fin 2,
      ((partLabelSpinor P ω x i * partNormOneHoleAmp P φ ω Y x) *
        star (partLabelSpinor P ω x i * partNormOneHoleAmp P φ ω Y x)).re =
      ‖partLabelSpinor P ω x i‖ ^ 2 * ‖partNormOneHoleAmp P φ ω Y x‖ ^ 2 := by
    intro i
    rw [RCLike.star_def, Complex.mul_conj', norm_mul,
      ← Complex.ofReal_pow, Complex.ofReal_re, mul_pow]
  simp_rw [h1, ← Finset.sum_mul, partLabelSpinor_unit, one_mul]

theorem partSpinLabelWeight_mul_partRawPair_trace (P : PartDraw .d2 L p l)
    (φ : TJConf (Sites .d2 L) → ℂ) (ω : CellIndex .d2 p → Label (Sites .d2 L))
    (wt : Sites .d2 L → ℝ) :
    partSpinLabelWeight P φ ω *
      (∑ x : Sites .d2 L, wt x * ∑ i : Fin 2, ((partRawPair P φ ω).Γ (x, i) (x, i)).re) =
    ∑ X : Finset (Sites .d2 L), (∑ x ∈ X, wt x) * ‖partLabelAmp P φ ω X‖ ^ 2 := by
  simp_rw [partRawPair_site_diag]
  by_cases hW : partSpinLabelWeight P φ ω = 0
  · rw [hW, zero_mul]
    have heach : ∀ X : Finset (Sites .d2 L), ‖partLabelAmp P φ ω X‖ ^ 2 = 0 := fun X =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hW X (Finset.mem_univ X)
    simp [heach]
  · have hW_pos : 0 < partSpinLabelWeight P φ ω :=
      lt_of_le_of_ne (partSpinLabelWeight_nonneg P φ ω) (Ne.symm hW)
    have hnorm : ∀ Y x, ‖partNormOneHoleAmp P φ ω Y x‖ ^ 2 =
        (1 / partSpinLabelWeight P φ ω) *
          ‖amp (stdSign (Sites .d2 L)).sgn (partLabelAmp P φ ω) Y x‖ ^ 2 := by
      intro Y x
      unfold partNormOneHoleAmp
      rw [ite_eq_right hW, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        div_pow, one_pow, Real.sq_sqrt hW_pos.le]
      rfl
    simp_rw [hnorm, ← Finset.mul_sum]
    have hpull : ∑ x : Sites .d2 L, wt x *
        ((1 / partSpinLabelWeight P φ ω) *
          ∑ Y, ‖amp (stdSign (Sites .d2 L)).sgn (partLabelAmp P φ ω) Y x‖ ^ 2) =
        (1 / partSpinLabelWeight P φ ω) *
          ∑ Y : Finset (Sites .d2 L), ∑ x : Sites .d2 L,
            wt x * ‖amp (stdSign (Sites .d2 L)).sgn (partLabelAmp P φ ω) Y x‖ ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun Y _ => by ring
    rw [hpull, sum_amp_sq (stdSign (Sites .d2 L)).sgn (stdSign (Sites .d2 L)).sq_one
      (partLabelAmp P φ ω) wt]
    field_simp [hW_pos.ne']

theorem partRawPair_weighted_trace_eq (P : PartDraw .d2 L p l)
    (φ : TJConf (Sites .d2 L) → ℂ) {ω : CellIndex .d2 p → Label (Sites .d2 L)}
    (hW : 0 < partSpinLabelWeight P φ ω) (wt : Sites .d2 L → ℝ) :
    ∑ x : Sites .d2 L, wt x * ∑ i : Fin 2, ((partRawPair P φ ω).Γ (x, i) (x, i)).re =
      (1 / partSpinLabelWeight P φ ω) *
        ∑ X : Finset (Sites .d2 L), (∑ x ∈ X, wt x) * ‖partLabelAmp P φ ω X‖ ^ 2 := by
  have hid := partSpinLabelWeight_mul_partRawPair_trace P φ ω wt
  rw [← hid]
  field_simp [hW.ne']

theorem partRawPair_blockCount_bounds {χ_a : Sites .d2 L → ℝ} {lo hi : ℝ}
    (P : PartDraw .d2 L p l) {φ : TJConf (Sites .d2 L) → ℂ}
    (hsupp : ∀ η, φ η ≠ 0 → lo ≤ blockCount χ_a (holes η) ∧ blockCount χ_a (holes η) ≤ hi)
    {ω : CellIndex .d2 p → Label (Sites .d2 L)} (hW : 0 < partSpinLabelWeight P φ ω) :
    lo ≤ ∑ x : Sites .d2 L, χ_a x ^ 2 * ∑ i : Fin 2, ((partRawPair P φ ω).Γ (x, i) (x, i)).re ∧
      ∑ x : Sites .d2 L, χ_a x ^ 2 * ∑ i : Fin 2, ((partRawPair P φ ω).Γ (x, i) (x, i)).re ≤ hi := by
  rw [partRawPair_weighted_trace_eq P φ hW (fun x => χ_a x ^ 2)]
  have heach : ∀ X : Finset (Sites .d2 L),
      lo * ‖partLabelAmp P φ ω X‖ ^ 2 ≤ (∑ x ∈ X, χ_a x ^ 2) * ‖partLabelAmp P φ ω X‖ ^ 2 ∧
      (∑ x ∈ X, χ_a x ^ 2) * ‖partLabelAmp P φ ω X‖ ^ 2 ≤ hi * ‖partLabelAmp P φ ω X‖ ^ 2 := by
    intro X
    by_cases hP : lo ≤ blockCount χ_a X ∧ blockCount χ_a X ≤ hi
    · exact ⟨mul_le_mul_of_nonneg_right hP.1 (sq_nonneg _),
        mul_le_mul_of_nonneg_right hP.2 (sq_nonneg _)⟩
    · have h0 : partLabelAmp P φ ω X = 0 :=
        partLabelAmp_eq_zero_of_holes
          (Q := fun Z => lo ≤ blockCount χ_a Z ∧ blockCount χ_a Z ≤ hi)
          (fun η hnot => by_contra fun hne => hnot (hsupp η hne)) P ω hP
      simp [h0]
  have hlo := Finset.sum_le_sum (s := Finset.univ) fun X _ => (heach X).1
  have hhi := Finset.sum_le_sum (s := Finset.univ) fun X _ => (heach X).2
  rw [← Finset.mul_sum] at hlo hhi
  change lo * partSpinLabelWeight P φ ω ≤ _ at hlo
  change _ ≤ hi * partSpinLabelWeight P φ ω at hhi
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hlo (show 0 ≤ 1 / partSpinLabelWeight P φ ω by positivity)
    rwa [show (1 / partSpinLabelWeight P φ ω) * (lo * partSpinLabelWeight P φ ω) = lo by
      field_simp [hW.ne']] at h1
  · have h1 := mul_le_mul_of_nonneg_left hhi (show 0 ≤ 1 / partSpinLabelWeight P φ ω by positivity)
    rwa [show (1 / partSpinLabelWeight P φ ω) * (hi * partSpinLabelWeight P φ ω) = hi by
      field_simp [hW.ne']] at h1

theorem partRawPair_fits_kind {q M : ℕ} (D : Grid .d2 L q) {J b : ℝ} (hJ : 0 < J)
    {u : Sites .d2 L → Kind} {f : Wave .d2 L} (hf : D.allowed J b M u f)
    {a : Sites .d2 L} (ha : a ∈ corners .d2 L q)
    (P : PartDraw .d2 L p l) {ω : CellIndex .d2 p → Label (Sites .d2 L)}
    (hp : 0 < partSpinLabelWeight P (waveToComplex f) ω) :
    Absorb.RawFitsKind D (polaronR .d2 (4 / J)) b (u a)
      (partRawPair P (waveToComplex f) ω) a := by
  let m := rhoStarConst .d2 * width .d2 J q ^ Dim.d2.toNat
  have hm : 0 < m := Outside.cube_mass_pos D (polaronR_pos .d2 (by positivity))
  let φ := waveToComplex f
  let t := Absorb.weightedTrace (partRawPair P φ ω) (fun x => D.χ a x ^ 2)
  have hbds (lo hi : ℝ) (hh : ∀ ξ, φ ξ ≠ 0 →
      lo ≤ blockCount (D.χ a) (holes ξ) ∧ blockCount (D.χ a) (holes ξ) ≤ hi) :
      lo ≤ t ∧ t ≤ hi := partRawPair_blockCount_bounds P hh hp
  have hu (X : Finset (Sites .d2 L)) : blockCount (D.χ a) X ≤ (q : ℝ) ^ Dim.d2.toNat := by
    rw [← D.mass a ha]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X) (fun _ _ _ => sq_nonneg _)
  have hfit (ξ) (h : φ ξ ≠ 0) := hf.1 ξ (by simpa [φ, waveToComplex] using h) a ha
  cases h : u a <;> simp only [h, Grid.fits, Grid.occ] at hfit
  · trivial
  · change 1 - b ≤ t / m ∧ t / m ≤ 2 + b
    rw [le_div_iff₀ hm, div_le_iff₀ hm]
    exact hbds _ _ fun ξ hξ => ⟨(le_div_iff₀ hm).mp (hfit ξ hξ).1,
      (div_le_iff₀ hm).mp (hfit ξ hξ).2⟩
  · change b / 8 ≤ t / m ∧ t / m ≤ 1 - 3 * b / 4
    rw [le_div_iff₀ hm, div_le_iff₀ hm]
    exact hbds _ _ fun ξ hξ => ⟨(le_div_iff₀ hm).mp (hfit ξ hξ).1,
      (div_le_iff₀ hm).mp (hfit ξ hξ).2⟩
  · change 2 + 3 * b / 4 ≤ t / m
    rw [le_div_iff₀ hm]
    exact (hbds _ ((q : ℝ) ^ Dim.d2.toNat) fun ξ hξ =>
      ⟨(le_div_iff₀ hm).mp (hfit ξ hξ), hu _⟩).1
  · change t / m ≤ b / 4 ∧ 1 / 32 ≤ t
    rw [div_le_iff₀ hm, and_comm]
    exact hbds _ _ fun ξ hξ => ⟨(hfit ξ hξ).2, (div_le_iff₀ hm).mp (hfit ξ hξ).1⟩
  · change t / m ≤ b / 4 ∧ t ≤ 1 / 16
    rw [div_le_iff₀ hm, ← le_min_iff]
    exact (hbds 0 _ fun ξ hξ => ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _,
      le_min ((div_le_iff₀ hm).mp (hfit ξ hξ).1) (hfit ξ hξ).2⟩).2

theorem integral_partLabelAmp_holes_expect (P : PartDraw .d2 L p l)
    (φ : TJConf (Sites .d2 L) → ℂ) (g : Finset (Sites .d2 L) → ℝ) :
    Integrable (fun ω => ∑ X : Finset (Sites .d2 L), g X * ‖partLabelAmp P φ ω X‖ ^ 2)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)) ∧
    (∫ ω, (∑ X : Finset (Sites .d2 L), g X * ‖partLabelAmp P φ ω X‖ ^ 2)
      ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) =
      ∑ η : TJConf (Sites .d2 L), g (holes η) * ‖φ η‖ ^ 2 := by
  have hi : ∀ X : Finset (Sites .d2 L),
      Integrable (fun ω => g X * ‖partLabelAmp P φ ω X‖ ^ 2)
        (allMeasure (Sites .d2 L) (CellIndex .d2 p)) ∧
      (∫ ω, g X * ‖partLabelAmp P φ ω X‖ ^ 2 ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) =
        g X * sqn (holeVec φ X) := by
    intro X
    obtain ⟨h1, h2⟩ := integral_ampl (partCellOf P) X (holeVec φ X) (holeVec_dummy φ X)
    refine ⟨h1.const_mul (g X), ?_⟩
    unfold partLabelAmp
    rw [integral_const_mul]
    exact congrArg (g X * ·) h2
  have hsum_int := integrable_finsetSum (Finset.univ : Finset (Finset (Sites .d2 L)))
    fun X _ => (hi X).1
  refine ⟨hsum_int, ?_⟩
  rw [integral_finsetSum _ fun X _ => (hi X).1]
  simp_rw [(hi _).2]
  rw [sum_conf]
  refine Finset.sum_congr rfl fun X _ => ?_
  simp only [holes_mkConf, sqn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [holeVec_eq]
  split_ifs <;> simp

theorem integral_partSpinLabelWeight (P : PartDraw .d2 L p l)
    (φ : TJConf (Sites .d2 L) → ℂ) :
    Integrable (partSpinLabelWeight P φ) (allMeasure (Sites .d2 L) (CellIndex .d2 p)) ∧
    (∫ ω, partSpinLabelWeight P φ ω ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) = nsq φ := by
  have h := integral_partLabelAmp_holes_expect P φ (fun _ => 1)
  simp only [one_mul] at h
  exact h

lemma nsq_waveToComplex (f : Wave .d2 L) : nsq (waveToComplex f) = nsq f := by
  unfold nsq waveToComplex
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Complex.norm_real]

lemma partSingleMean2D_cubeOcc {q : ℕ} (D : Grid .d2 L q) (J : ℝ)
    {a : Sites .d2 L} (_ha : a ∈ corners .d2 L q) (f : Wave .d2 L) :
    partSingleMean2D p l f (fun P ω =>
      Absorb.cubeOcc (partRawPair P (waveToComplex f) ω) D (polaronR .d2 (4 / J)) a) =
      ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ) := by
  unfold partSingleMean2D
  have hP : ∀ P : PartDraw .d2 L p l,
      (∫ ω, partSpinLabelWeight P (waveToComplex f) ω *
        Absorb.cubeOcc (partRawPair P (waveToComplex f) ω) D (polaronR .d2 (4 / J)) a
        ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) =
      ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ) := by
    intro P
    let c := (rhoStarConst .d2 * width .d2 J q ^ Dim.d2.toNat)⁻¹
    have hpt : ∀ ω,
        partSpinLabelWeight P (waveToComplex f) ω *
          Absorb.cubeOcc (partRawPair P (waveToComplex f) ω) D (polaronR .d2 (4 / J)) a =
        c * ∑ X : Finset (Sites .d2 L), blockCount (D.χ a) X *
          ‖partLabelAmp P (waveToComplex f) ω X‖ ^ 2 := by
      intro ω
      unfold Absorb.cubeOcc Absorb.weightedTrace
      rw [div_eq_inv_mul, ← mul_assoc, mul_comm (partSpinLabelWeight P (waveToComplex f) ω) _,
        mul_assoc, partSpinLabelWeight_mul_partRawPair_trace]
      rfl
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
      (integral_partLabelAmp_holes_expect P (waveToComplex f) (blockCount (D.χ a))).2,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    unfold Grid.occ c waveToComplex
    rw [Complex.norm_real, div_eq_mul_inv]
    ring
  have hmean_eq : (uniformLaw (PartDraw .d2 L p l)).mean (fun P =>
      ∫ ω, partSpinLabelWeight P (waveToComplex f) ω *
        Absorb.cubeOcc (partRawPair P (waveToComplex f) ω) D (polaronR .d2 (4 / J)) a
        ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) =
      (uniformLaw (PartDraw .d2 L p l)).mean (fun _ =>
        ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ)) := by
    congr 1; funext P; exact hP P
  exact hmean_eq.trans ((uniformLaw (PartDraw .d2 L p l)).mean_const _)

lemma part_weightedTrace_mask (P : PartDraw .d2 L p l) (Ω : Region .d2 L)
    (φ : TJConf (Sites .d2 L) → ℂ) (ω : CellIndex .d2 p → Label (Sites .d2 L))
    (g : Sites .d2 L → ℝ) (hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) :
    Absorb.weightedTrace (partRawPair P φ ω) (fun x => g x ^ 2) -
    Absorb.weightedTrace (partTruncPair P Ω φ ω) (fun x => g x ^ 2) =
    (Absorb.scalePair (partRawPair P φ ω) g hg).localTrace Ωᶜ := by
  classical
  rw [absorb_scalePair_eq, Outside.scalePair_localTrace, Absorb.weightedTrace, Absorb.weightedTrace,
    ← Finset.sum_sub_distrib, ← Finset.univ_inter Ωᶜ, ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ Ω <;> simp [partTruncPair_Γ_apply, partRawPair_Γ, h]

lemma part_cubeOcc_mask {q : ℕ} (D : Grid .d2 L q) {R : ℝ} (hR : 0 < R)
    {a : Sites .d2 L} (ha : a ∈ corners .d2 L q)
    (P : PartDraw .d2 L p l) (Ω : Region .d2 L) (φ : TJConf (Sites .d2 L) → ℂ)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    let pr := partRawPair P φ ω
    let pt := partTruncPair P Ω φ ω
    Absorb.cubeOcc pt D R a ≤ Absorb.cubeOcc pr D R a ∧
    Absorb.weightedTrace pr (fun x => D.χ a x ^ 2) -
      Absorb.weightedTrace pt (fun x => D.χ a x ^ 2) =
      rhoStarConst .d2 * ((q : ℝ) / R) ^ Dim.d2.toNat *
        (Absorb.cubeOcc pr D R a - Absorb.cubeOcc pt D R a) := by
  intro pr pt
  have hm := Outside.cube_mass_pos D hR
  unfold Absorb.cubeOcc
  constructor
  · refine div_le_div_of_nonneg_right (sub_nonneg.mp ?_) hm.le
    unfold pr pt
    rw [part_weightedTrace_mask P Ω φ ω _ (D.range a ha)]
    exact Finset.sum_nonneg (fun x _ => Absorb.site_diag_nonneg _ x)
  · rw [← sub_div, mul_div_cancel₀ _ hm.ne']

lemma part_cubeOcc_loss_le {q : ℕ} (D : Grid .d2 L q) {R w : ℝ} (hR : 0 < R) (hw : 0 < w)
    {a : Sites .d2 L} (ha : a ∈ corners .d2 L q)
    (P : PartDraw .d2 L p l) (Ω : Region .d2 L) (φ : TJConf (Sites .d2 L) → ℂ)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    let pr := partRawPair P φ ω
    let pt := partTruncPair P Ω φ ω
    rhoStarConst .d2 * ((q : ℝ) / R) ^ Dim.d2.toNat *
      (Absorb.cubeOcc pr D R a - Absorb.cubeOcc pt D R a) ≤
      pr.localTrace (Outside.lossRegion .d2 L q R w a \ Ω) := by
  intro pr pt
  rw [← (part_cubeOcc_mask D hR ha P Ω φ ω).2, part_weightedTrace_mask P Ω φ ω _ (D.range a ha),
    absorb_scalePair_eq, Outside.scalePair_localTrace]
  let B := Outside.lossRegion .d2 L q R w a
  let m (x : Sites .d2 L) := ∑ i : Fin 2, (pr.Γ (x, i) (x, i)).re
  have hs (x) (hx : D.χ a x ≠ 0) : x ∈ B := by
    obtain ⟨y, hy, _⟩ := D.support a ha x hx
    have hc := Outside.siteCorner_mem_corners D.positive x
    have hxc := Outside.mem_cube_siteCorner D.positive x
    have hca := Absorb.torusMaxDist_corners_le_of_mem_cube (m := 1) D.positive D.divides
      hc ha hxc hy (by omega)
    exact Crude.self_subset_thicken (by positivity) _ (Finset.mem_biUnion.mpr
      ⟨_, Finset.mem_filter.mpr ⟨hc, by simpa using hca⟩, hxc⟩)
  calc
    _ = ∑ x ∈ B \ Ω, D.χ a x ^ 2 * m x := by
      symm
      refine Finset.sum_subset (fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2) ?_
      intro x hx hnot
      have : D.χ a x = 0 := by_contra fun hn =>
        hnot (Finset.mem_sdiff.mpr ⟨hs x hn, Finset.mem_compl.mp hx⟩)
      simp [this]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun x _ => mul_le_of_le_one_left (Absorb.site_diag_nonneg pr x) ?_
      have h := D.range a ha x
      nlinarith [h.1, h.2]

/-! #### Pointwise bad-cell transfer for `partRawPair` / `partTruncPair` -/

lemma part_localTrace_split (P : PartDraw .d2 L p l) (Ω B : Region .d2 L)
    (φ : TJConf (Sites .d2 L) → ℂ) (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    (partRawPair P φ ω).localTrace B =
      (partTruncPair P Ω φ ω).localTrace B + (partRawPair P φ ω).localTrace (B \ Ω) := by
  let p_raw := partRawPair P φ ω
  let p_tr := partTruncPair P Ω φ ω
  have hpt : ∀ x ∈ B,
      ∑ i : Fin 2, (p_raw.Γ (x, i) (x, i)).re =
        (∑ i : Fin 2, (p_tr.Γ (x, i) (x, i)).re) +
          if x ∉ Ω then ∑ i : Fin 2, (p_raw.Γ (x, i) (x, i)).re else 0 := by
    intro x _
    by_cases hx : x ∈ Ω
    · simp only [hx, not_true_eq_false, ↓reduceIte, add_zero]
      exact Finset.sum_congr rfl fun i _ => by simp [p_tr, p_raw, partTruncPair_Γ_apply, partRawPair_Γ, hx]
    · simp only [hx, not_false_eq_true, ↓reduceIte]
      have h0 : ∑ i : Fin 2, (p_tr.Γ (x, i) (x, i)).re = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [p_tr, partTruncPair_Γ_apply, hx]
      rw [h0, zero_add]
  unfold Pair.localTrace
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x; simp [Finset.mem_sdiff]

lemma part_traceNorm_raw_sub_trunc_le (P : PartDraw .d2 L p l) (Ω B : Region .d2 L)
    (φ : TJConf (Sites .d2 L) → ℂ) (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    let p_raw := partRawPair P φ ω
    let p_trunc := partTruncPair P Ω φ ω
    Holes.matTraceNorm (Pair.block (d := .d2) B (p_raw.Γ - p_trunc.Γ)) ≤
      2 * Real.sqrt (p_raw.localTrace B) * Real.sqrt (p_raw.localTrace (B \ Ω)) +
        p_raw.localTrace (B \ Ω) := by
  intro p_raw p_trunc
  let γ : Kernel .d2 L := Pair.block (d := .d2) B p_raw.Γ
  have hγ_eq : γ = Pair.multiplier .d2 L (Outside.regionInd B) * p_raw.Γ *
      (Pair.multiplier .d2 L (Outside.regionInd B))ᴴ := by
    ext ⟨x, i⟩ ⟨y, j⟩
    rw [Pair.multiplier_entry]
    simp only [γ, Pair.block, Matrix.of_apply, Outside.regionInd]
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> simp [hx, hy]
  have hγ_psd : γ.PosSemidef := by
    rw [hγ_eq]
    exact p_raw.positive.mul_mul_conjTranspose_same _
  let S : Finset (Orb .d2 L) := Finset.univ.filter fun a => a.1 ∈ Ω
  have hbound := Holes.traceNorm_sub_restrict_le γ hγ_psd S
  have hsub_mat : Pair.block (d := .d2) B (p_raw.Γ - p_trunc.Γ) =
      γ - Matrix.of fun i j => if i ∈ S ∧ j ∈ S then γ i j else 0 := by
    ext ⟨x, i⟩ ⟨y, j⟩
    simp only [γ, S, Pair.block, Matrix.of_apply, Matrix.sub_apply, Finset.mem_filter,
      Finset.mem_univ, true_and, p_trunc, p_raw, partTruncPair_Γ_apply, partRawPair_Γ]
    by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B <;>
      by_cases hxΩ : x ∈ Ω <;> by_cases hyΩ : y ∈ Ω <;>
      simp [hxB, hyB, hxΩ, hyΩ]
  have htr_γ : γ.trace.re = p_raw.localTrace B := by
    rw [Matrix.trace, Complex.re_sum, Fintype.sum_prod_type]
    unfold Pair.localTrace
    symm
    rw [← Finset.sum_subset (Finset.subset_univ B)]
    · refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun i _ => ?_
      simp [γ, Pair.block, hx]
    · intro x _ hx; exact Finset.sum_eq_zero fun i _ => by simp [γ, Pair.block, hx]
  have htr_out : (∑ a ∈ Sᶜ, (γ a a).re) = p_raw.localTrace (B \ Ω) := by
    have h1 : ∑ a ∈ Sᶜ, (γ a a).re =
        ∑ a : Orb .d2 L, if a ∉ S then (γ a a).re else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext a; simp
    rw [h1, Fintype.sum_prod_type]
    unfold Pair.localTrace
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (B \ Ω))]
    · refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨hxB, hxΩ⟩ := Finset.mem_sdiff.mp hx
      simp [S, γ, Pair.block, hxB, hxΩ]
    · intro x _ hx
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hxB : x ∈ B
      · have hxΩ : x ∈ Ω := by_contra fun h => hx (Finset.mem_sdiff.mpr ⟨hxB, h⟩)
        simp [S, hxΩ]
      · simp [S, γ, Pair.block, hxB]
  rw [hsub_mat]
  simpa only [htr_γ, htr_out] using hbound

theorem part_untruncBad_indicator_le {R w η : ℝ} (hR : 0 < R) (hw : 0 ≤ w) (hwR : 1 ≤ w * R)
    (hη : 0 < η) (K : Cells .d2 L R w) (P : PartDraw .d2 L p l) (Ω : Region .d2 L)
    (φ : TJConf (Sites .d2 L) → ℂ) (ω : CellIndex .d2 p → Label (Sites .d2 L)) (c : Sites .d2 L) :
    open Classical in
    let p_raw := partRawPair P φ ω
    let pt := partTruncPair P Ω φ ω
    (if Outside.untruncBad R η Ω p_raw (K.large c) then 1 + p_raw.localTrace (K.large c) else 0) ≤
      (if pt.bad R (η / 2) (K.large c) then 1 + pt.localTrace (K.large c) else 0) +
        Outside.cellBadConst .d2 w η * p_raw.localTrace (K.large c \ Ω) := by
  open Classical in
  intro p_raw pt
  let B := K.large c
  let t := p_raw.localTrace (B \ Ω)
  have ht_nn : 0 ≤ t :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
      (Complex.nonneg_iff.mp (p_raw.positive.diag_nonneg (i := (x, i)))).1
  have hp_nn : 0 ≤ pt.localTrace B :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
      (Complex.nonneg_iff.mp (pt.positive.diag_nonneg (i := (x, i)))).1
  have hsplit : p_raw.localTrace B = pt.localTrace B + t :=
    part_localTrace_split P Ω B φ ω
  have hC1 : 1 ≤ Outside.cellBadConst .d2 w η := Outside.one_le_cellBadConst .d2 hw hη
  change (if Outside.untruncBad R η Ω p_raw B then 1 + p_raw.localTrace B else 0) ≤
    (if pt.bad R (η / 2) B then 1 + pt.localTrace B else 0) + Outside.cellBadConst .d2 w η * t
  by_cases hbad_raw : Outside.untruncBad R η Ω p_raw B
  · simp only [hbad_raw, ↓reduceIte]
    by_cases hbad_tr : pt.bad R (η / 2) B
    · simp only [hbad_tr, ↓reduceIte, hsplit]
      have ht_le : t ≤ Outside.cellBadConst .d2 w η * t := le_mul_of_one_le_left ht_nn hC1
      linarith only [ht_le]
    · simp only [hbad_tr, ↓reduceIte, zero_add]
      have hor : pt.full R (η / 2) B ∨ pt.empty R (η / 2) B := by
        unfold Pair.bad at hbad_tr; tauto
      rcases hor with hfull | hemp
      · obtain ⟨hvol_sdiff, χ, hχ_unit, hbloch, htn⟩ := hfull
        have hM_tr : pt.localTrace B ≤ rhoStarConst .d2 * (41 * w) ^ Dim.d2.toNat + η / 2 := by
          let M : Kernel .d2 L := Pair.block (d := .d2) B (pt.Γ - Pair.ballKernel .d2 L R χ)
          have hdiag : pt.localTrace B - (rhoStarConst .d2 / R ^ Dim.d2.toNat) * (B.card : ℝ) =
              ∑ α : Orb .d2 L, (1 : ℝ) * (M α α).re := by
            rw [Fintype.sum_prod_type]
            simp only [one_mul]
            rw [← Finset.sum_subset (Finset.subset_univ B)]
            · have hsum_B : ∑ x ∈ B, ∑ i : Fin 2, (M (x, i) (x, i)).re =
                  pt.localTrace B - ∑ x ∈ B, (rhoStarConst .d2 / R ^ Dim.d2.toNat) := by
                unfold Pair.localTrace
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun x hxB => ?_
                have hMx : ∀ i : Fin 2, (M (x, i) (x, i)).re =
                    (pt.Γ (x, i) (x, i)).re - ((Pair.ballKernel .d2 L R χ) (x, i) (x, i)).re := by
                  intro i; simp [M, Pair.block, hxB]
                simp_rw [hMx, Finset.sum_sub_distrib, Outside.ballKernel_site_diag_re hR hχ_unit x]
              rw [hsum_B, Finset.sum_const, nsmul_eq_mul, mul_comm]
            · intro x _ hxB
              refine Finset.sum_eq_zero fun i _ => ?_
              dsimp only [M]
              simp [Pair.block, hxB]
          have habs := (abs_le.mp (Outside.abs_weighted_diag_le_matTraceNorm M (fun _ => 1)
            (fun _ => by norm_num))).2
          rw [← hdiag] at habs
          have hvol := mul_le_mul_of_nonneg_left (Outside.cells_large_vol_le hR hwR K c)
            (Sec1.rhoStarConst_pos .d2).le
          have hrew : (rhoStarConst .d2 / R ^ Dim.d2.toNat) * (B.card : ℝ) =
              rhoStarConst .d2 * ((B.card : ℝ) / R ^ Dim.d2.toNat) := by ring
          dsimp only [B] at habs htn hrew
          linarith only [habs, htn, hvol, hrew]
        let M_w := rhoStarConst .d2 * (41 * w) ^ Dim.d2.toNat + η / 2
        let t₀ := min (η / 4) ((η / 4) ^ 2 / (4 * (M_w + η / 4)))
        have hM_pos : 0 < M_w := by
          have := Sec1.rhoStarConst_pos .d2; dsimp only [M_w]; positivity
        have ht₀_pos : 0 < t₀ := by dsimp only [t₀]; positivity
        have htn_gt : η < Holes.matTraceNorm (Pair.block (d := .d2) B
            (p_raw.Γ - Pair.ballKernel .d2 L R χ)) := by
          by_contra hle
          push Not at hle
          refine hbad_raw.1 ⟨?_, χ, hχ_unit, ?_, hle⟩
          · have hpΩ : pt.Ω = Ω := partTruncPair_Ω P Ω φ ω
            rw [← hpΩ]; linarith only [hvol_sdiff, hη]
          · have hpχ : pt.χ = p_raw.χ := rfl
            rw [← hpχ]; linarith only [hbloch, hη]
        have hblock_add : Pair.block (d := .d2) B (p_raw.Γ - Pair.ballKernel .d2 L R χ) =
            Pair.block (d := .d2) B (p_raw.Γ - pt.Γ) +
              Pair.block (d := .d2) B (pt.Γ - Pair.ballKernel .d2 L R χ) := by
          ext i j
          simp only [Pair.block, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply]
          split_ifs <;> ring
        have htn_tri : Holes.matTraceNorm (Pair.block (d := .d2) B
            (p_raw.Γ - Pair.ballKernel .d2 L R χ)) ≤
            2 * Real.sqrt (p_raw.localTrace B) * Real.sqrt t + t + η / 2 := by
          rw [hblock_add]
          exact (Holes.matTraceNorm_add_le _ _).trans
            (add_le_add (part_traceNorm_raw_sub_trunc_le P Ω B φ ω) htn)
        have ht_gt : t₀ < t := by
          by_contra htle
          push Not at htle
          have ht_q : t ≤ η / 4 := htle.trans (min_le_left _ _)
          have ht_sq : t ≤ (η / 4) ^ 2 / (4 * (M_w + η / 4)) := htle.trans (min_le_right _ _)
          have hraw_le : p_raw.localTrace B ≤ M_w + η / 4 := by
            dsimp only [M_w]; linarith only [hsplit, hM_tr, ht_q]
          have hprod_le : 4 * (p_raw.localTrace B * t) ≤ (η / 4) ^ 2 := by
            have h1 : p_raw.localTrace B * t ≤ (M_w + η / 4) * t :=
              mul_le_mul_of_nonneg_right hraw_le ht_nn
            have h2 : 4 * ((M_w + η / 4) * t) ≤ (η / 4) ^ 2 := by
              have hden : 0 < 4 * (M_w + η / 4) := by positivity
              have hm := (le_div_iff₀ hden).mp ht_sq
              linarith
            linarith
          have hsqrt_le : 2 * Real.sqrt (p_raw.localTrace B) * Real.sqrt t ≤ η / 4 := by
            have hraw_nn : 0 ≤ p_raw.localTrace B := by linarith only [hsplit, hp_nn, ht_nn]
            have hsq_eq : (2 * Real.sqrt (p_raw.localTrace B) * Real.sqrt t) ^ 2 =
                4 * (p_raw.localTrace B * t) := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hraw_nn, Real.sq_sqrt ht_nn]; ring
            nlinarith [Real.sqrt_nonneg (p_raw.localTrace B), Real.sqrt_nonneg t]
          linarith only [htn_gt, htn_tri, hsqrt_le, ht_q]
        have h1 : 1 + p_raw.localTrace B ≤ ((1 + M_w) / t₀ + 1) * t := by
          have hmul : 1 + M_w ≤ ((1 + M_w) / t₀) * t := by
            rw [div_mul_eq_mul_div, le_div_iff₀ ht₀_pos]
            exact mul_le_mul_of_nonneg_left ht_gt.le (by positivity)
          dsimp only [M_w] at hmul ⊢
          linarith only [hsplit, hM_tr, hmul]
        have hC_ge : (1 + M_w) / t₀ + 1 ≤ Outside.cellBadConst .d2 w η := le_max_right _ _
        exact h1.trans (mul_le_mul_of_nonneg_right hC_ge ht_nn)
      · have ht_gt : η / 2 < t := by
          by_contra htle
          push Not at htle
          refine hbad_raw.2 ⟨?_, ?_⟩
          · have hpΩ : pt.Ω = Ω := partTruncPair_Ω P Ω φ ω
            rw [← hpΩ]; linarith only [hemp.1, hη]
          · linarith only [hsplit, hemp.2, htle]
        have h1 : 1 + p_raw.localTrace B ≤ (2 / η + 2) * t := by
          have hmul : 1 + η / 2 ≤ (2 / η + 1) * t := by
            have heq : (2 / η + 1) * (η / 2) = 1 + η / 2 := by field_simp [hη.ne']
            rw [← heq]
            exact mul_le_mul_of_nonneg_left ht_gt.le (by positivity)
          linarith only [hsplit, hemp.2, hmul]
        have hC_ge : 2 / η + 2 ≤ Outside.cellBadConst .d2 w η := le_max_left _ _
        exact h1.trans (mul_le_mul_of_nonneg_right hC_ge ht_nn)
  · simp only [hbad_raw, ↓reduceIte]
    have hC_nn : 0 ≤ Outside.cellBadConst .d2 w η := zero_le_one.trans hC1
    split_ifs
    · positivity
    · rw [zero_add]; exact mul_nonneg hC_nn ht_nn

theorem part_untruncBadCharge_pointwise_le {R w η : ℝ} (hR : 0 < R) (hw : 0 < w)
    (hwR : 1 ≤ w * R) (hη : 0 < η) (K : Cells .d2 L R w) (P : PartDraw .d2 L p l)
    (Ω Y : Region .d2 L) (φ : TJConf (Sites .d2 L) → ℂ)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    let p_raw := partRawPair P φ ω
    let pt := partTruncPair P Ω φ ω
    Outside.untruncBadCharge K η Ω p_raw Y ≤
      K.badCharge (η / 2) pt Y +
        (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w η *
          p_raw.localTrace (thicken .d2 (21 * w * R) Y \ Ω) := by
  open Classical in
  intro p_raw pt
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ K.inside Y) =>
    part_untruncBad_indicator_le hR hw.le hwR hη K P Ω φ ω c
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hoverlap : ∑ c ∈ K.inside Y, p_raw.localTrace (K.large c \ Ω) ≤
      (360 : ℝ) ^ Dim.d2.toNat * p_raw.localTrace (thicken .d2 (21 * w * R) Y \ Ω) := by
    let ρ : Sites .d2 L → ℝ := fun x =>
      if x ∉ Ω then ∑ i : Fin 2, (p_raw.Γ (x, i) (x, i)).re else 0
    have hρ_nn : ∀ x, 0 ≤ ρ x := fun x => by
      by_cases hx : x ∈ Ω
      · simp [ρ, hx]
      · simp only [ρ, hx, not_false_eq_true, ↓reduceIte]
        exact Finset.sum_nonneg fun i _ =>
          (Complex.nonneg_iff.mp (p_raw.positive.diag_nonneg (i := (x, i)))).1
    have htr_eq : ∀ Z : Region .d2 L, p_raw.localTrace (Z \ Ω) = ∑ x ∈ Z, ρ x := by
      intro Z
      unfold Pair.localTrace
      dsimp only [ρ]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x; simp [Finset.mem_sdiff]
    simp_rw [htr_eq]
    have hswap : ∑ c ∈ K.inside Y, ∑ x ∈ K.large c, ρ x =
        ∑ x ∈ thicken .d2 (21 * w * R) Y,
          (((K.inside Y).filter fun c => x ∈ K.large c).card : ℝ) * ρ x := by
      have h1 : ∀ c ∈ K.inside Y, ∑ x ∈ K.large c, ρ x =
          ∑ x ∈ thicken .d2 (21 * w * R) Y, if x ∈ K.large c then ρ x else 0 := by
        intro c hc
        symm
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext a
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨Outside.cells_large_subset_thicken hw hR K hc h, h⟩⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (hρ_nn x)
    have hsub : ((K.inside Y).filter fun c => x ∈ K.large c) ⊆
        (K.origins.filter fun c => x ∈ K.large c) :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    exact (show (((K.inside Y).filter fun c => x ∈ K.large c).card : ℝ) ≤
      ((K.origins.filter fun c => x ∈ K.large c).card : ℝ) by
        exact_mod_cast Finset.card_le_card hsub).trans
      (Outside.cells_large_overlap_card_le hw hR hwR K x)
  have hC_nn : 0 ≤ Outside.cellBadConst .d2 w η :=
    zero_le_one.trans (Outside.one_le_cellBadConst .d2 hw.le hη)
  have hmul := mul_le_mul_of_nonneg_left hoverlap hC_nn
  change Outside.untruncBadCharge K η Ω p_raw Y ≤
    K.badCharge (η / 2) pt Y + Outside.cellBadConst .d2 w η * ∑ c ∈ K.inside Y, p_raw.localTrace (K.large c \ Ω) at hsum
  linarith only [hsum, hmul, show Outside.cellBadConst .d2 w η *
      ((360 : ℝ) ^ Dim.d2.toNat * p_raw.localTrace (thicken .d2 (21 * w * R) Y \ Ω)) =
    (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w η *
      p_raw.localTrace (thicken .d2 (21 * w * R) Y \ Ω) by ring]

/-! #### Measurability and `allMeasure` integrability on `PartDraw .d2 L p l` -/

lemma measurable_partLabelSpinor (P : PartDraw .d2 L p l) (x : Sites .d2 L) (i : Fin 2) :
    Measurable (fun ω : CellIndex .d2 p → Label (Sites .d2 L) => partLabelSpinor P ω x i) := by
  unfold partLabelSpinor
  refine Complex.continuous_conj.measurable.comp ?_
  refine ((continuous_apply i : Continuous fun z : Fin 2 → ℂ => z i).measurable).comp ?_
  exact measurable_dirVec.comp (measurable_fst.comp (measurable_pi_apply (partCellOf P x)))

private lemma part_cellVec_entry_measurable {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) (σ : Cfg V) :
    Measurable fun q : Label V => cellVec A q σ := by
  have hmeas_flip : ∀ (B : Finset V) (y : V) (j : Fin 2),
      Measurable (fun z : Dir => flipVec (dirVec z) B y j) := by
    intro B y j
    have hc : ∀ k : Fin 2, Measurable (fun z : Dir => dirVec z k) := fun k =>
      ((continuous_apply k : Continuous fun w : Fin 2 → ℂ => w k).measurable).comp measurable_dirVec
    unfold flipVec
    by_cases hy : y ∈ B
    · simp_rw [ite_eq_left hy]
      fin_cases j
      · exact (Complex.continuous_conj.measurable.comp (hc 1)).neg
      · exact Complex.continuous_conj.measurable.comp (hc 0)
    · simp_rw [ite_eq_right hy]; exact hc j
  have hdecomp : (fun q : Label V => cellVec A q σ) =
      fun q => ∑ B : Finset V, (if q.2 = B then (1 : ℂ) else 0) * cellVec A (q.1, B) σ := by
    funext q
    rw [Finset.sum_eq_single q.2 (fun B _ hB => by simp [Ne.symm hB]) (by simp)]
    simp
  rw [hdecomp]
  refine Finset.measurable_sum _ fun B _ => ?_
  have h1 : Measurable (fun q : Label V => if q.2 = B then (1 : ℂ) else 0) :=
    Measurable.ite ((measurableSet_singleton B).preimage measurable_snd)
      measurable_const measurable_const
  have h2 : Measurable (fun q : Label V => cellVec A (q.1, B) σ) := by
    unfold cellVec
    dsimp only
    by_cases hp : B ⊆ A ∧ 2 * B.card ≤ A.card
    · simp only [ite_eq_left hp, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      refine measurable_const.mul (Finset.measurable_sum _ fun τ _ => ?_)
      refine measurable_const.mul ?_
      unfold prodVec
      exact Finset.measurable_prod _ fun y _ => (hmeas_flip B y (τ y)).comp measurable_fst
    · simp only [ite_eq_right hp]; exact measurable_const
  exact h1.mul h2

lemma measurable_partLabelAmp (P : PartDraw .d2 L p l) (φ : TJConf (Sites .d2 L) → ℂ)
    (X : Finset (Sites .d2 L)) :
    Measurable (fun ω : CellIndex .d2 p → Label (Sites .d2 L) => partLabelAmp P φ ω X) := by
  unfold partLabelAmp ampl
  refine Finset.measurable_sum _ fun σ _ => ?_
  refine (Complex.continuous_conj.measurable.comp ?_).mul measurable_const
  exact Finset.measurable_prod _ fun k _ =>
    (part_cellVec_entry_measurable (cellSites (partCellOf P) X k) σ).comp (measurable_pi_apply k)

lemma measurable_partSpinLabelWeight (P : PartDraw .d2 L p l) (φ : TJConf (Sites .d2 L) → ℂ) :
    Measurable (fun ω : CellIndex .d2 p → Label (Sites .d2 L) => partSpinLabelWeight P φ ω) := by
  unfold partSpinLabelWeight
  exact Finset.measurable_sum _ fun X _ =>
    ((measurable_partLabelAmp P φ X).norm).pow_const 2

lemma measurable_partRawDensityMatrix (P : PartDraw .d2 L p l)
    (φ : TJConf (Sites .d2 L) → ℂ) (a b : Orb .d2 L) :
    Measurable (fun ω : CellIndex .d2 p → Label (Sites .d2 L) => partRawDensityMatrix P φ ω a b) := by
  let G : (CellIndex .d2 p → Label (Sites .d2 L)) → ℂ := fun ω =>
    ((partSpinLabelWeight P φ ω : ℝ) : ℂ) * partRawDensityMatrix P φ ω a b
  have hGm : Measurable G := by
    have heq : ∀ ω, G ω =
        ∑ Y : Finset (Sites .d2 L),
          (partLabelSpinor P ω a.1 a.2 *
            amp (stdSign (Sites .d2 L)).sgn (partLabelAmp P φ ω) Y a.1) *
          star (partLabelSpinor P ω b.1 b.2 *
            amp (stdSign (Sites .d2 L)).sgn (partLabelAmp P φ ω) Y b.1) := by
      intro ω
      dsimp only [G]
      by_cases hW : partSpinLabelWeight P φ ω = 0
      · rw [hW, Complex.ofReal_zero, zero_mul]
        have hX0 : ∀ X, partLabelAmp P φ ω X = 0 := fun X => by
          have hsq : ‖partLabelAmp P φ ω X‖ ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hW X (Finset.mem_univ X)
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        refine (Finset.sum_eq_zero fun Y _ => ?_).symm
        unfold amp
        split_ifs <;> simp [hX0]
      · have hW_pos : 0 < partSpinLabelWeight P φ ω :=
          lt_of_le_of_ne (partSpinLabelWeight_nonneg P φ ω) (Ne.symm hW)
        simp only [partRawDensityMatrix, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Y _ => ?_
        unfold partNormOneHoleAmp
        rw [ite_eq_right hW, ite_eq_right hW]
        simp only [star_mul', RCLike.star_def, Complex.conj_ofReal]
        have hcancel : ((partSpinLabelWeight P φ ω : ℝ) : ℂ) *
            ((1 / Real.sqrt (partSpinLabelWeight P φ ω) : ℝ) : ℂ) *
            ((1 / Real.sqrt (partSpinLabelWeight P φ ω) : ℝ) : ℂ) = 1 := by
          norm_cast
          rw [mul_assoc, one_div, ← mul_inv, Real.mul_self_sqrt hW_pos.le,
            mul_inv_cancel₀ hW_pos.ne']
        calc ((partSpinLabelWeight P φ ω : ℝ) : ℂ) *
              (partLabelSpinor P ω a.1 a.2 *
                (((1 / Real.sqrt (partSpinLabelWeight P φ ω) : ℝ) : ℂ) *
                  amp (stdSign (Sites .d2 L)).sgn (partLabelAmp P φ ω) Y a.1) *
              (conj (partLabelSpinor P ω b.1 b.2) *
                (((1 / Real.sqrt (partSpinLabelWeight P φ ω) : ℝ) : ℂ) *
                  conj (amp (stdSign (Sites .d2 L)).sgn (partLabelAmp P φ ω) Y b.1))))
            = (((partSpinLabelWeight P φ ω : ℝ) : ℂ) *
                ((1 / Real.sqrt (partSpinLabelWeight P φ ω) : ℝ) : ℂ) *
                ((1 / Real.sqrt (partSpinLabelWeight P φ ω) : ℝ) : ℂ)) *
              ((partLabelSpinor P ω a.1 a.2 *
                  amp (stdSign (Sites .d2 L)).sgn (partLabelAmp P φ ω) Y a.1) *
                (conj (partLabelSpinor P ω b.1 b.2) *
                  conj (amp (stdSign (Sites .d2 L)).sgn (partLabelAmp P φ ω) Y b.1))) := by ring
          _ = _ := by rw [hcancel, one_mul]
    have hG_eq : G = fun ω =>
        ∑ Y : Finset (Sites .d2 L),
          (partLabelSpinor P ω a.1 a.2 *
            amp (stdSign (Sites .d2 L)).sgn (partLabelAmp P φ ω) Y a.1) *
          star (partLabelSpinor P ω b.1 b.2 *
            amp (stdSign (Sites .d2 L)).sgn (partLabelAmp P φ ω) Y b.1) := funext heq
    rw [hG_eq]
    have hamp_meas : ∀ Y x, Measurable (fun ω : CellIndex .d2 p → Label (Sites .d2 L) =>
        amp (stdSign (Sites .d2 L)).sgn (partLabelAmp P φ ω) Y x) := by
      intro Y x
      unfold amp
      by_cases hx : x ∈ Y
      · simp only [ite_eq_left hx]; exact measurable_const
      · simp only [ite_eq_right hx, smul_eq_mul]
        exact measurable_const.mul (measurable_partLabelAmp P φ (insert x Y))
    refine Finset.measurable_sum _ fun Y _ => ?_
    refine ((measurable_partLabelSpinor P a.1 a.2).mul (hamp_meas Y a.1)).mul ?_
    exact Complex.continuous_conj.measurable.comp
      ((measurable_partLabelSpinor P b.1 b.2).mul (hamp_meas Y b.1))
  have heq : (fun ω => partRawDensityMatrix P φ ω a b) =
      fun ω => if partSpinLabelWeight P φ ω = 0 then 0
        else (((partSpinLabelWeight P φ ω)⁻¹ : ℝ) : ℂ) * G ω := by
    funext ω
    by_cases hW : partSpinLabelWeight P φ ω = 0
    · rw [ite_eq_left hW]
      unfold partRawDensityMatrix
      change ∑ Y : Finset (Sites .d2 L), _ = 0
      refine Finset.sum_eq_zero fun Y _ => ?_
      rw [partNormOneHoleAmp, ite_eq_left hW, mul_zero, zero_mul]
    · dsimp only [G]
      rw [ite_eq_right hW, ← mul_assoc, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hW, Complex.ofReal_one, one_mul]
  rw [heq]
  refine Measurable.ite
    ((measurableSet_singleton (0 : ℝ)).preimage (measurable_partSpinLabelWeight P φ))
    measurable_const ?_
  exact (Complex.continuous_ofReal.measurable.comp
    (measurable_partSpinLabelWeight P φ).inv).mul hGm

omit [NeZero p] in
lemma measurableSet_partNoReadRegion_eq (τ : ℝ) (P : PartDraw .d2 L p l) (Z : Region .d2 L)
    (Ω₀ : Region .d2 L) :
    MeasurableSet {ω : CellIndex .d2 p → Label (Sites .d2 L) | partNoReadRegion τ P Z ω = Ω₀} := by
  classical
  let proj : (CellIndex .d2 p → Label (Sites .d2 L)) → (CellIndex .d2 p → Finset (Sites .d2 L)) :=
    fun ω J => (ω J).2
  let F_reg : (CellIndex .d2 p → Finset (Sites .d2 L)) → Region .d2 L := fun B =>
    (Finset.univ : Finset (CellIndex .d2 p)).biUnion fun J =>
      let D := partCell P J
      if D ⊆ Z ∧ (((B J) ∩ D).card : ℝ) ≤ τ * (D.card : ℝ) then D else ∅
  have hF_eq : ∀ ω, F_reg (proj ω) = partNoReadRegion τ P Z ω := by
    intro ω
    unfold F_reg proj partNoReadRegion
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine exists_congr fun J => ?_
    by_cases h1 : partCell P J ⊆ Z ∧
        (((proj ω J) ∩ partCell P J).card : ℝ) ≤ τ * ((partCell P J).card : ℝ)
    · rw [ite_eq_left h1]
      split_ifs with h2
      · rfl
      · exact absurd (by convert h1) h2
    · rw [ite_eq_right h1]
      split_ifs with h2
      · exact absurd (by convert h2) h1
      · rfl
  have hS_eq : {ω : CellIndex .d2 p → Label (Sites .d2 L) | partNoReadRegion τ P Z ω = Ω₀} =
      ⋃ B ∈ (Finset.univ : Finset (CellIndex .d2 p → Finset (Sites .d2 L))).filter
        (fun B => F_reg B = Ω₀),
        ⋂ J : CellIndex .d2 p, {ω | (ω J).2 = B J} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨proj ω, (hF_eq ω).trans h, fun J => rfl⟩
    · rintro ⟨B, hB, hωB⟩
      have hproj_eq : proj ω = B := funext hωB
      rw [← hF_eq ω, hproj_eq]
      exact hB
  rw [hS_eq]
  refine Finset.measurableSet_biUnion _ fun B _ => ?_
  exact MeasurableSet.iInter fun J =>
    (measurableSet_singleton (B J)).preimage (measurable_snd.comp (measurable_pi_apply J))

omit [NeZero p] in
lemma integrable_part_by_region (τ : ℝ) (P : PartDraw .d2 L p l) (Z : Region .d2 L)
    (F : Region .d2 L → (CellIndex .d2 p → Label (Sites .d2 L)) → ℝ)
    (hF : ∀ Ω₀ : Region .d2 L, Integrable (F Ω₀) (allMeasure (Sites .d2 L) (CellIndex .d2 p))) :
    Integrable (fun ω => F (partNoReadRegion τ P Z ω) ω)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := by
  have heq : (fun ω => F (partNoReadRegion τ P Z ω) ω) =
      fun ω => ∑ Ω₀ : Region .d2 L,
        ({ω' | partNoReadRegion τ P Z ω' = Ω₀}).indicator (F Ω₀) ω := by
    funext ω
    rw [Finset.sum_eq_single (partNoReadRegion τ P Z ω)]
    · simp
    · intro Ω₀ _ hne
      rw [Set.indicator_of_notMem]
      exact Ne.symm hne
    · simp
  rw [heq]
  exact integrable_finsetSum _ fun Ω₀ _ =>
    (hF Ω₀).indicator (measurableSet_partNoReadRegion_eq τ P Z Ω₀)

lemma integrable_part_weighted_bounded (P : PartDraw .d2 L p l)
    (φ : TJConf (Sites .d2 L) → ℂ)
    {Φ : (CellIndex .d2 p → Label (Sites .d2 L)) → ℝ}
    (hmeas : Measurable Φ) {M : ℝ} (hbd : ∀ ω, |Φ ω| ≤ M) :
    Integrable (fun ω => partSpinLabelWeight P φ ω * Φ ω)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := by
  refine (((integral_partSpinLabelWeight P φ).1).mul_const M).mono'
    ((measurable_partSpinLabelWeight P φ).mul hmeas).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (partSpinLabelWeight_nonneg P φ ω)]
  exact mul_le_mul_of_nonneg_left (hbd ω) (partSpinLabelWeight_nonneg P φ ω)

private lemma measurable_part_pair_family_2d (P : PartDraw .d2 L p l)
    (pfam : (CellIndex .d2 p → Label (Sites .d2 L)) → Pair .d2 L)
    (Ω₀ : Region .d2 L) (hΩ : ∀ ω, (pfam ω).Ω = Ω₀)
    (hχ : ∀ ω, (pfam ω).χ = partLabelSpinor P ω)
    (hΓ : ∀ a b : Orb .d2 L, Measurable fun ω => (pfam ω).Γ a b)
    (W : Window) (R μ : ℝ) (Y : Region .d2 L) :
    Measurable (fun ω => (pfam ω).localTrace Y) ∧
    Measurable (fun ω => (pfam ω).q W R Y) ∧
    Measurable (fun ω => (pfam ω).qbar W R Y) ∧
    Measurable (fun ω => (pfam ω).excess W R μ Y) := by
  have hre : ∀ a b : Orb .d2 L, Measurable fun ω => ((pfam ω).Γ a b).re := fun a b =>
    Complex.continuous_re.measurable.comp (hΓ a b)
  have htr : Measurable fun ω => (pfam ω).localTrace Y := by
    unfold Pair.localTrace
    exact Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun i _ => hre (x, i) (x, i)
  have hline_meas : ∀ (z : Sites .d2 L) (i j : Fin 2),
      Measurable fun ω => (pfam ω).line z i j := by
    intro z i j
    have heq : (fun ω => (pfam ω).line z i j) =
        fun ω => rankOneProj (partLabelSpinor P ω z) i j := by
      funext ω; simp [Pair.line, hχ ω]
    rw [heq]
    unfold rankOneProj
    simp only [Matrix.of_apply, RCLike.star_def]
    exact (measurable_partLabelSpinor P z i).mul
      (Complex.continuous_conj.measurable.comp (measurable_partLabelSpinor P z j))
  have hprojDist_meas : ∀ x y : Sites .d2 L,
      Measurable fun ω => HubbardPlane.projDist ((pfam ω).line x) ((pfam ω).line y) := by
    intro x y
    unfold HubbardPlane.projDist
    refine measurable_const.sub (Complex.continuous_re.measurable.comp ?_)
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
      (hline_meas x i k).mul (hline_meas y k i)
  have hmulVec_meas : ∀ (M : (CellIndex .d2 p → Label (Sites .d2 L)) → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ i j, Measurable fun ω => M ω i j) →
      ∀ x y : Sites .d2 L,
        Measurable fun ω => ∑ k : Orb .d2 L, HubbardTexture.sq2 (M ω *ᵥ (pfam ω).deltaColumn x y k) := by
    intro M hM x y
    have heq : (fun ω => ∑ k : Orb .d2 L, HubbardTexture.sq2 (M ω *ᵥ (pfam ω).deltaColumn x y k)) =
        fun ω => ∑ i : Fin 2, (∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
          M ω i j₁ * star (M ω i j₂) *
            ((pfam ω).Γ (y, j₁) (y, j₂) - (pfam ω).Γ (y, j₁) (x, j₂) -
             (pfam ω).Γ (x, j₁) (y, j₂) + (pfam ω).Γ (x, j₁) (x, j₂))).re := by
      funext ω; exact Outside.sum_sq2_mulVec_deltaColumn (pfam ω) (M ω) x y
    rw [heq]
    refine Finset.measurable_sum _ fun i _ => Complex.continuous_re.measurable.comp ?_
    refine Finset.measurable_sum _ fun j₁ _ => Finset.measurable_sum _ fun j₂ _ => ?_
    refine ((hM i j₁).mul (Complex.continuous_conj.measurable.comp (hM i j₂))).mul ?_
    exact (((hΓ (y, j₁) (y, j₂)).sub (hΓ (y, j₁) (x, j₂))).sub (hΓ (x, j₁) (y, j₂))).add
      (hΓ (x, j₁) (x, j₂))
  have hsq2_meas : ∀ x y : Sites .d2 L,
      Measurable fun ω => ∑ k : Orb .d2 L, HubbardTexture.sq2 ((pfam ω).deltaColumn x y k) := by
    intro x y
    simpa using hmulVec_meas (fun _ => 1) (fun _ _ => measurable_const) x y
  have hbf_meas : ∀ x y : Sites .d2 L,
      Measurable fun ω => ∑ k : Orb .d2 L,
        (pfam ω).bondForm W x y ((pfam ω).deltaColumn x y k) := by
    intro x y
    have heq : (fun ω => ∑ k : Orb .d2 L, (pfam ω).bondForm W x y ((pfam ω).deltaColumn x y k)) =
        fun ω =>
          if W.δ ^ 2 < HubbardPlane.projDist ((pfam ω).line x) ((pfam ω).line y) then
            ∑ k, HubbardTexture.sq2 ((pfam ω).deltaColumn x y k)
          else
            W.α * (∑ k, HubbardTexture.sq2 ((pfam ω).deltaColumn x y k)) +
              (1 - W.α) / 2 *
                ((∑ k, HubbardTexture.sq2 ((pfam ω).line x *ᵥ (pfam ω).deltaColumn x y k)) +
                 (∑ k, HubbardTexture.sq2 ((pfam ω).line y *ᵥ (pfam ω).deltaColumn x y k))) := by
      funext ω
      unfold Pair.bondForm
      by_cases hc : W.δ ^ 2 < HubbardPlane.projDist ((pfam ω).line x) ((pfam ω).line y)
      · simp only [true_and, ite_eq_left hc]
      · simp only [true_and, ite_eq_right hc, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [heq]
    refine Measurable.ite (measurableSet_lt measurable_const (hprojDist_meas x y)) (hsq2_meas x y) ?_
    exact (measurable_const.mul (hsq2_meas x y)).add
      (measurable_const.mul ((hmulVec_meas (fun ω => (pfam ω).line x) (hline_meas x) x y).add
        (hmulVec_meas (fun ω => (pfam ω).line y) (hline_meas y) x y)))
  have hq : Measurable fun ω => (pfam ω).q W R Y := by
    unfold Pair.q HubbardFerro.scaleAvg Pair.shifted
    refine Finset.measurable_sum _ fun a _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun t _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun x _ => ?_
    by_cases hy : x + Pi.single a (t : ZMod L) ∈ Y
    · simp only [hy, ↓reduceIte]; exact hsq2_meas x _
    · simp only [hy, ↓reduceIte]; exact measurable_const
  have hqbar : Measurable fun ω => (pfam ω).qbar W R Y := by
    unfold Pair.qbar HubbardFerro.scaleAvg Pair.shifted
    refine Finset.measurable_sum _ fun a _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun t _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun x _ => ?_
    by_cases hy : x + Pi.single a (t : ZMod L) ∈ Y
    · simp only [hy, ↓reduceIte]; exact hbf_meas x _
    · simp only [hy, ↓reduceIte]; exact measurable_const
  have hexcess : Measurable fun ω => (pfam ω).excess W R μ Y := by
    have heq : (fun ω => (pfam ω).excess W R μ Y) =
        fun ω => (pfam ω).qbar W R Y - R ^ 2 * μ * (pfam ω).localTrace Y +
          exchangeDensity Dim.d2.toNat * ((Ω₀ ∩ Y).card : ℝ) / R ^ Dim.d2.toNat := by
      funext ω; unfold Pair.excess; rw [hΩ ω]
    rw [heq]
    exact (hqbar.sub (measurable_const.mul htr)).add measurable_const
  exact ⟨htr, hq, hqbar, hexcess⟩

private lemma pair_localTrace_nonneg_le_2d (pf : Pair .d2 L) (Y : Region .d2 L) :
    0 ≤ pf.localTrace Y ∧ pf.localTrace Y ≤ (Y.card : ℝ) := by
  refine ⟨Finset.sum_nonneg fun x _ => Absorb.site_diag_nonneg pf x, ?_⟩
  calc pf.localTrace Y ≤ ∑ _x ∈ Y, (1 : ℝ) := Finset.sum_le_sum fun x _ => pf.row_mass x
    _ = (Y.card : ℝ) := by simp

private lemma pair_q_nonneg_le_2d (pf : Pair .d2 L) (W : Window) (R : ℝ) (Y : Region .d2 L) :
    0 ≤ pf.q W R Y ∧ pf.q W R Y ≤ 4 * Dim.d2.toReal * R ^ 2 * (Y.card : ℝ) := by
  have hshift_bd : ∀ (a : Fin Dim.d2.toNat) (t : ℕ), 1 ≤ t →
      0 ≤ pf.shifted Y R (fun _ _ => HubbardTexture.sq2) a t ∧
      pf.shifted Y R (fun _ _ => HubbardTexture.sq2) a t ≤ 4 * R ^ 2 * (Y.card : ℝ) := by
    intro a t ht
    refine ⟨mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => by
      dsimp only; split_ifs
      · exact Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _
      · exact le_rfl), ?_⟩
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hRt : (R / (t : ℝ)) ^ 2 ≤ R ^ 2 := by
      rw [div_pow]; exact div_le_self (sq_nonneg R) (one_le_pow₀ ht1)
    have hper_x : ∀ x y : Sites .d2 L,
        ∑ k : Orb .d2 L, HubbardTexture.sq2 (pf.deltaColumn x y k) ≤ 4 := by
      intro x y
      calc ∑ k, HubbardTexture.sq2 (pf.deltaColumn x y k)
          ≤ ∑ k, (2 * HubbardTexture.sq2 (fun j => pf.F (y, j) k) +
              2 * HubbardTexture.sq2 (fun j => pf.F (x, j) k)) :=
            Finset.sum_le_sum fun k _ => by
              unfold Pair.deltaColumn HubbardTexture.sq2
              have h0 : ‖pf.F (y, 0) k - pf.F (x, 0) k‖ ^ 2 ≤
                  2 * ‖pf.F (y, 0) k‖ ^ 2 + 2 * ‖pf.F (x, 0) k‖ ^ 2 := by
                have h1 := norm_sub_le (pf.F (y, 0) k) (pf.F (x, 0) k)
                nlinarith [sq_nonneg (‖pf.F (y, 0) k‖ - ‖pf.F (x, 0) k‖),
                  norm_nonneg (pf.F (y, 0) k - pf.F (x, 0) k)]
              have h1 : ‖pf.F (y, 1) k - pf.F (x, 1) k‖ ^ 2 ≤
                  2 * ‖pf.F (y, 1) k‖ ^ 2 + 2 * ‖pf.F (x, 1) k‖ ^ 2 := by
                have h2 := norm_sub_le (pf.F (y, 1) k) (pf.F (x, 1) k)
                nlinarith [sq_nonneg (‖pf.F (y, 1) k‖ - ‖pf.F (x, 1) k‖),
                  norm_nonneg (pf.F (y, 1) k - pf.F (x, 1) k)]
              simp only [Fin.sum_univ_two]
              linarith
        _ = 2 * (∑ i, (pf.Γ (y, i) (y, i)).re) + 2 * (∑ i, (pf.Γ (x, i) (x, i)).re) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              pf.row_identity, pf.row_identity]
        _ ≤ 2 * 1 + 2 * 1 := by linarith [pf.row_mass y, pf.row_mass x]
        _ = 4 := by norm_num
    unfold Pair.shifted
    calc
      (R / (t : ℝ)) ^ 2 * ∑ x ∈ Y,
          (if x + (Pi.single a (t : ZMod L) : Sites .d2 L) ∈ Y then
            ∑ k, HubbardTexture.sq2 (pf.deltaColumn x (x + (Pi.single a (t : ZMod L) : Sites .d2 L)) k) else 0)
        ≤ R ^ 2 * ∑ _x ∈ Y, (4 : ℝ) := by
          refine mul_le_mul hRt (Finset.sum_le_sum fun x _ => ?_)
            (Finset.sum_nonneg fun x _ => by
              split_ifs
              · exact Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _
              · exact le_rfl) (sq_nonneg R)
          split_ifs
          · exact hper_x _ _
          · norm_num
      _ = 4 * R ^ 2 * (Y.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  constructor
  · unfold Pair.q
    refine Finset.sum_nonneg fun a _ => ?_
    change 0 ≤ HubbardTexture.scaleAvg W.n W.s _
    have h0 : (0 : ℝ) = HubbardTexture.scaleAvg W.n W.s (fun _ => (0 : ℝ)) := by
      have h := HubbardTexture.scaleAvg_affine W.n W.s W.blocks W.first (fun _ => (0 : ℝ)) 0 0
      simpa using h.symm
    rw [h0]
    exact HubbardTexture.scaleAvg_mono W.n W.s fun t htlo _ =>
      (hshift_bd a t (W.first.trans htlo)).1
  · unfold Pair.q
    calc
      ∑ a : Fin Dim.d2.toNat, HubbardFerro.scaleAvg W.n W.s
          (pf.shifted Y R (fun _ _ => HubbardTexture.sq2) a)
        ≤ ∑ _a : Fin Dim.d2.toNat, (4 * R ^ 2 * (Y.card : ℝ)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          change HubbardTexture.scaleAvg W.n W.s _ ≤ _
          have hconst : 4 * R ^ 2 * (Y.card : ℝ) =
              HubbardTexture.scaleAvg W.n W.s (fun _ => 4 * R ^ 2 * (Y.card : ℝ)) := by
            have h := HubbardTexture.scaleAvg_affine W.n W.s W.blocks W.first (fun _ => (0 : ℝ))
              0 (4 * R ^ 2 * (Y.card : ℝ))
            simpa using h.symm
          rw [hconst]
          exact HubbardTexture.scaleAvg_mono W.n W.s fun t htlo _ =>
            (hshift_bd a t (W.first.trans htlo)).2
      _ = 4 * Dim.d2.toReal * R ^ 2 * (Y.card : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Outside.dim_toReal_eq_nat]
          ring

lemma integrable_part_scalePair_truncPair (P : PartDraw .d2 L p l) (Ω₀ : Region .d2 L)
    (φ : TJConf (Sites .d2 L) → ℂ)
    (u : Sites .d2 L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (W : Window) (R μ : ℝ) (Y : Region .d2 L) :
    let pf := fun ω => Absorb.scalePair (partTruncPair P Ω₀ φ ω) u hu
    let m := allMeasure (Sites .d2 L) (CellIndex .d2 p)
    Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).q W R Y) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).excess W R μ Y) m := by
  intro pf m
  have hpf_Ω : ∀ ω, (pf ω).Ω = Ω₀ := fun ω => by
    dsimp only [pf]; rw [absorb_scalePair_eq, Outside.scalePair_Ω, partTruncPair_Ω]
  have hpf_χ : ∀ ω, (pf ω).χ = partLabelSpinor P ω := fun _ => rfl
  have hm := measurable_part_pair_family_2d P pf Ω₀ hpf_Ω hpf_χ
    (fun a b => by
      have heq : (fun ω => (pf ω).Γ a b) =
          fun ω => if a.1 ∈ Ω₀ ∧ b.1 ∈ Ω₀ then
            (u a.1 : ℂ) * partRawDensityMatrix P φ ω a b * (u b.1 : ℂ) else 0 := by
        funext ω
        dsimp only [pf]
        rw [absorb_scalePair_eq, Outside.scalePair_Γ_apply, partTruncPair_Γ_apply]
        split_ifs <;> ring
      rw [heq]
      by_cases hab : a.1 ∈ Ω₀ ∧ b.1 ∈ Ω₀
      · simp only [hab, and_self, ↓reduceIte]
        exact (measurable_const.mul (measurable_partRawDensityMatrix P φ a b)).mul measurable_const
      · simp only [hab, ↓reduceIte]; exact measurable_const)
    W R μ Y
  have htr_i : Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).localTrace Y) m :=
    integrable_part_weighted_bounded P φ hm.1 fun ω => by
      rw [abs_of_nonneg (pair_localTrace_nonneg_le_2d (pf ω) Y).1]
      exact (pair_localTrace_nonneg_le_2d (pf ω) Y).2
  have hq_i : Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).q W R Y) m :=
    integrable_part_weighted_bounded P φ hm.2.1 fun ω => by
      rw [abs_of_nonneg (pair_q_nonneg_le_2d (pf ω) W R Y).1]
      exact (pair_q_nonneg_le_2d (pf ω) W R Y).2
  have hqb_i : Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).qbar W R Y) m :=
    integrable_part_weighted_bounded P φ hm.2.2.1 fun ω => by
      have h0 : 0 ≤ (pf ω).qbar W R Y :=
        (mul_nonneg W.elliptic.le (pair_q_nonneg_le_2d (pf ω) W R Y).1).trans
          ((pf ω).qbar_bounds W R Y).1
      rw [abs_of_nonneg h0]
      exact ((pf ω).qbar_bounds W R Y).2.trans (pair_q_nonneg_le_2d (pf ω) W R Y).2
  have hex_i : Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).excess W R μ Y) m := by
    have heq : (fun ω => partSpinLabelWeight P φ ω * (pf ω).excess W R μ Y) =
        fun ω => partSpinLabelWeight P φ ω * (pf ω).qbar W R Y -
          (R ^ 2 * μ) * (partSpinLabelWeight P φ ω * (pf ω).localTrace Y) +
          (exchangeDensity Dim.d2.toNat * ((Ω₀ ∩ Y).card : ℝ) / R ^ Dim.d2.toNat) *
            partSpinLabelWeight P φ ω := by
      funext ω; unfold Pair.excess; rw [hpf_Ω ω]; ring
    rw [heq]
    exact (hqb_i.sub (htr_i.const_mul _)).add
      (((integral_partSpinLabelWeight P φ).1).const_mul _)
  exact ⟨hq_i, hex_i⟩

private lemma measurable_part_untruncFull_family {R η : ℝ} (P : PartDraw .d2 L p l)
    (Ω₀ B : Region .d2 L)
    (Γ_fam : (CellIndex .d2 p → Label (Sites .d2 L)) → Kernel .d2 L)
    (hΓ_meas : ∀ a b, Measurable fun ω => Γ_fam ω a b) :
    MeasurableSet {ω : CellIndex .d2 p → Label (Sites .d2 L) |
      ((B \ Ω₀).card : ℝ) / R ^ Dim.d2.toNat ≤ η ∧
        ∃ χ : Spinor, (∑ i, ‖χ i‖ ^ 2) = 1 ∧
          (∑ x ∈ B, ∑ j : Fin 3, (blochVec (partLabelSpinor P ω x) j - blochVec χ j) ^ 2) /
            R ^ Dim.d2.toNat ≤ η ∧
          Holes.matTraceNorm (Pair.block (d := .d2) B (Γ_fam ω - Pair.ballKernel .d2 L R χ)) ≤ η} := by
  by_cases hcard : ((B \ Ω₀).card : ℝ) / R ^ Dim.d2.toNat ≤ η
  · simp only [hcard, true_and]
    let U : Set Spinor := {χ : Spinor | ∑ i : Fin 2, ‖χ i‖ ^ 2 = 1}
    have hU_closed : IsClosed U :=
      isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2)
        continuous_const
    have hU_sub : U ⊆ Metric.closedBall (0 : Spinor) 1 := by
      intro χ hχ
      rw [Metric.mem_closedBall, dist_zero_right]
      refine pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun i => ?_
      have h1 : ‖χ i‖ ^ 2 ≤ 1 := by
        rw [← hχ]
        exact Finset.single_le_sum (f := fun j : Fin 2 => ‖χ j‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      nlinarith [norm_nonneg (χ i)]
    have hU_compact : IsCompact U :=
      (isCompact_closedBall (0 : Spinor) 1).of_isClosed_subset hU_closed hU_sub
    have : CompactSpace ↥U := isCompact_iff_compactSpace.mp hU_compact
    obtain ⟨D_U, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense ↥U
    have hcont_bloch : ∀ j : Fin 3, Continuous fun χ : Spinor => blochVec χ j := fun j => by
      unfold blochVec
      refine Complex.continuous_re.comp ?_
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply]
      fun_prop
    let F : (CellIndex .d2 p → Label (Sites .d2 L)) → Spinor → ℝ := fun ω χ =>
      max ((∑ x ∈ B, ∑ j : Fin 3, (blochVec (partLabelSpinor P ω x) j - blochVec χ j) ^ 2) /
          R ^ Dim.d2.toNat)
        (Holes.matTraceNorm (Pair.block (d := .d2) B (Γ_fam ω - Pair.ballKernel .d2 L R χ)))
    have hF_cont : ∀ ω, Continuous (F ω) := fun ω => by
      refine Continuous.max ?_ ?_
      · refine (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun j _ => ?_).div_const _
        exact (continuous_const.sub (hcont_bloch j)).pow 2
      · refine Outside.continuous_matTraceNorm.comp ?_
        refine continuous_pi fun a => continuous_pi fun b => ?_
        simp only [Pair.block, Matrix.of_apply, Matrix.sub_apply]
        by_cases hab : a.1 ∈ B ∧ b.1 ∈ B
        · simp only [hab, and_self, ↓reduceIte, Pair.ballKernel, Matrix.of_apply, rankOneProj]
          fun_prop
        · simp only [hab, ↓reduceIte]; exact continuous_const
    have hF_meas : ∀ χ : Spinor, Measurable fun ω => F ω χ := fun χ => by
      refine Measurable.max ?_ ?_
      · refine (Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun j _ => ?_).div_const _
        have hbl : Measurable fun ω => blochVec (partLabelSpinor P ω x) j := by
          unfold blochVec
          refine Complex.continuous_re.measurable.comp ?_
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply]
          have h0 := measurable_partLabelSpinor P x 0
          have h1 := measurable_partLabelSpinor P x 1
          exact (((Complex.continuous_conj.measurable.comp h0).mul
            ((measurable_const.mul h0).add (measurable_const.mul h1))).add
            ((Complex.continuous_conj.measurable.comp h1).mul
              ((measurable_const.mul h0).add (measurable_const.mul h1))))
        exact (hbl.sub measurable_const).pow_const 2
      · refine Outside.continuous_matTraceNorm.measurable.comp ?_
        refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
        simp only [Pair.block, Matrix.of_apply, Matrix.sub_apply]
        by_cases hab : a.1 ∈ B ∧ b.1 ∈ B
        · simp only [hab, and_self, ↓reduceIte]; exact (hΓ_meas a b).sub measurable_const
        · simp only [hab, ↓reduceIte]; exact measurable_const
    have heq_set :
        {ω | ∃ χ : Spinor, (∑ i, ‖χ i‖ ^ 2) = 1 ∧
          (∑ x ∈ B, ∑ j : Fin 3, (blochVec (partLabelSpinor P ω x) j - blochVec χ j) ^ 2) /
            R ^ Dim.d2.toNat ≤ η ∧
          Holes.matTraceNorm (Pair.block (d := .d2) B (Γ_fam ω - Pair.ballKernel .d2 L R χ)) ≤ η} =
        ⋂ n : ℕ, ⋃ y ∈ D_U, {ω | F ω y.1 < η + 1 / ((n : ℝ) + 1)} := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_iUnion, exists_prop]
      change (∃ χ : Spinor, (∑ i, ‖χ i‖ ^ 2) = 1 ∧
        (∑ x ∈ B, ∑ j : Fin 3, (blochVec (partLabelSpinor P ω x) j - blochVec χ j) ^ 2) /
          R ^ Dim.d2.toNat ≤ η ∧
        Holes.matTraceNorm (Pair.block (d := .d2) B (Γ_fam ω - Pair.ballKernel .d2 L R χ)) ≤ η) ↔
        ∀ n : ℕ, ∃ y ∈ D_U, F ω y.1 < η + 1 / ((n : ℝ) + 1)
      constructor
      · rintro ⟨χ, hχ1, hb1, hb2⟩ n
        let x₀ : ↥U := ⟨χ, hχ1⟩
        have hF_le : F ω x₀.1 ≤ η := max_le hb1 hb2
        let ε : ℝ := 1 / ((n : ℝ) + 1)
        have hε : 0 < ε := by dsimp only [ε]; positivity
        let V : Set ↥U := {y : ↥U | F ω y.1 < η + ε}
        have hV_open : IsOpen V := isOpen_lt ((hF_cont ω).comp continuous_subtype_val) continuous_const
        obtain ⟨y, hyV, hyD⟩ :=
          hD_dense.inter_open_nonempty V hV_open ⟨x₀, lt_of_le_of_lt hF_le (lt_add_of_pos_right η hε)⟩
        exact ⟨y, hyD, hyV⟩
      · intro hall
        choose y hyD hy_lt using hall
        obtain ⟨z, _, φ_sub, hφ_mono, hφ_tend⟩ :=
          isCompact_univ.tendsto_subseq (fun n => Set.mem_univ (y n))
        have hFy : Tendsto (fun n => F ω (y (φ_sub n)).1) atTop (𝓝 (F ω z.1)) :=
          ((hF_cont ω).comp continuous_subtype_val).continuousAt.tendsto.comp hφ_tend
        have hrhs : Tendsto (fun n => η + 1 / ((φ_sub n : ℝ) + 1)) atTop (𝓝 η) := by
          simpa using tendsto_const_nhds.add
            ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)
        have hFz_le : F ω z.1 ≤ η :=
          le_of_tendsto_of_tendsto hFy hrhs
            (Filter.Eventually.of_forall fun n => (hy_lt (φ_sub n)).le)
        exact ⟨z.1, z.2, (le_max_left _ _).trans hFz_le, (le_max_right _ _).trans hFz_le⟩
    rw [heq_set]
    exact MeasurableSet.iInter fun n =>
      MeasurableSet.biUnion hD_cnt fun y _ => measurableSet_lt (hF_meas y.1) measurable_const
  · simp [hcard]

lemma measurable_part_badCharge_and_empty {R w : ℝ} (K : Cells .d2 L R w) (η : ℝ)
    (P : PartDraw .d2 L p l) (Ω₀ Y : Region .d2 L) (φ : TJConf (Sites .d2 L) → ℂ) :
    Measurable (fun ω => Outside.untruncBadCharge K (2 * η) Ω₀ (partRawPair P φ ω) Y) ∧
    Measurable (fun ω => K.badCharge η (partTruncPair P Ω₀ φ ω) Y) ∧
    Measurable (fun ω => Outside.untruncEmptyVolume K (2 * η) Ω₀ (partRawPair P φ ω) Y) ∧
    Measurable (fun ω => K.emptyVolume η (partTruncPair P Ω₀ φ ω) Y) := by
  open Classical in
  have htr_raw : ∀ B : Region .d2 L, Measurable fun ω => (partRawPair P φ ω).localTrace B := by
    intro B; unfold Pair.localTrace
    exact Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun i _ => by
      simpa only [partRawPair_Γ, Function.comp_def] using
        Complex.continuous_re.measurable.comp (measurable_partRawDensityMatrix P φ (x, i) (x, i))
  have hΓ_tr : ∀ a b : Orb .d2 L, Measurable fun ω => (partTruncPair P Ω₀ φ ω).Γ a b := by
    intro a b
    have heq : (fun ω => (partTruncPair P Ω₀ φ ω).Γ a b) =
        fun ω => if a.1 ∈ Ω₀ ∧ b.1 ∈ Ω₀ then partRawDensityMatrix P φ ω a b else 0 := by
      funext ω; exact partTruncPair_Γ_apply P Ω₀ φ ω a b
    rw [heq]
    by_cases hab : a.1 ∈ Ω₀ ∧ b.1 ∈ Ω₀
    · simp only [hab, and_self, ↓reduceIte]; exact measurable_partRawDensityMatrix P φ a b
    · simp only [hab, ↓reduceIte]; exact measurable_const
  have htr_tr : ∀ B : Region .d2 L, Measurable fun ω => (partTruncPair P Ω₀ φ ω).localTrace B := by
    intro B; unfold Pair.localTrace
    exact Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun i _ =>
      Complex.continuous_re.measurable.comp (hΓ_tr (x, i) (x, i))
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Outside.untruncBadCharge
    refine Finset.measurable_sum _ fun a _ => ?_
    let B := K.large a
    have hf := measurable_part_untruncFull_family (R := R) (η := 2 * η) P Ω₀ B
      (fun ω => (partRawPair P φ ω).Γ)
      (fun p₁ q₁ => by simpa only [partRawPair_Γ] using measurable_partRawDensityMatrix P φ p₁ q₁)
    have he : MeasurableSet {ω | Outside.untruncEmpty R (2 * η) Ω₀ (partRawPair P φ ω) B} := by
      unfold Outside.untruncEmpty
      by_cases hc : ((B ∩ Ω₀).card : ℝ) / R ^ Dim.d2.toNat ≤ 2 * η
      · simp only [hc, true_and]; exact measurableSet_le (htr_raw B) measurable_const
      · rw [show {ω | ((B ∩ Ω₀).card : ℝ) / R ^ Dim.d2.toNat ≤ 2 * η ∧
            (partRawPair P φ ω).localTrace B ≤ 2 * η} = ∅ by ext; simp [hc]]
        exact MeasurableSet.empty
    exact Measurable.ite (hf.compl.inter he.compl) (measurable_const.add (htr_raw B)) measurable_const
  · unfold Cells.badCharge
    refine Finset.measurable_sum _ fun a _ => ?_
    let B := K.large a
    have hf : MeasurableSet {ω | (partTruncPair P Ω₀ φ ω).full R η B} := by
      have heq : {ω | (partTruncPair P Ω₀ φ ω).full R η B} =
          {ω | Outside.untruncFull R η Ω₀ (partTruncPair P Ω₀ φ ω) B} := by
        ext ω; exact (Outside.untruncFull_iff_full_of_Ω (partTruncPair_Ω P Ω₀ φ ω) B).symm
      rw [heq]
      exact measurable_part_untruncFull_family (R := R) (η := η) P Ω₀ B
        (fun ω => (partTruncPair P Ω₀ φ ω).Γ) hΓ_tr
    have he : MeasurableSet {ω | (partTruncPair P Ω₀ φ ω).empty R η B} := by
      have heq : {ω | (partTruncPair P Ω₀ φ ω).empty R η B} =
          {ω | ((B ∩ Ω₀).card : ℝ) / R ^ Dim.d2.toNat ≤ η ∧
            (partTruncPair P Ω₀ φ ω).localTrace B ≤ η} := by
        ext ω; simp [Pair.empty, partTruncPair_Ω]
      rw [heq]
      by_cases hc : ((B ∩ Ω₀).card : ℝ) / R ^ Dim.d2.toNat ≤ η
      · simp only [hc, true_and]; exact measurableSet_le (htr_tr B) measurable_const
      · rw [show {ω | ((B ∩ Ω₀).card : ℝ) / R ^ Dim.d2.toNat ≤ η ∧
            (partTruncPair P Ω₀ φ ω).localTrace B ≤ η} = ∅ by ext; simp [hc]]
        exact MeasurableSet.empty
    exact Measurable.ite (hf.compl.inter he.compl) (measurable_const.add (htr_tr B)) measurable_const
  · unfold Outside.untruncEmptyVolume
    refine Finset.measurable_sum _ fun a _ => ?_
    let B := K.large a
    have he : MeasurableSet {ω | Outside.untruncEmpty R (2 * η) Ω₀ (partRawPair P φ ω) B} := by
      unfold Outside.untruncEmpty
      by_cases hc : ((B ∩ Ω₀).card : ℝ) / R ^ Dim.d2.toNat ≤ 2 * η
      · simp only [hc, true_and]; exact measurableSet_le (htr_raw B) measurable_const
      · rw [show {ω | ((B ∩ Ω₀).card : ℝ) / R ^ Dim.d2.toNat ≤ 2 * η ∧
            (partRawPair P φ ω).localTrace B ≤ 2 * η} = ∅ by ext; simp [hc]]
        exact MeasurableSet.empty
    exact Measurable.ite he measurable_const measurable_const
  · unfold Cells.emptyVolume
    refine Finset.measurable_sum _ fun a _ => ?_
    let B := K.large a
    have he : MeasurableSet {ω | (partTruncPair P Ω₀ φ ω).empty R η B} := by
      have heq : {ω | (partTruncPair P Ω₀ φ ω).empty R η B} =
          {ω | ((B ∩ Ω₀).card : ℝ) / R ^ Dim.d2.toNat ≤ η ∧
            (partTruncPair P Ω₀ φ ω).localTrace B ≤ η} := by
        ext ω; simp [Pair.empty, partTruncPair_Ω]
      rw [heq]
      by_cases hc : ((B ∩ Ω₀).card : ℝ) / R ^ Dim.d2.toNat ≤ η
      · simp only [hc, true_and]; exact measurableSet_le (htr_tr B) measurable_const
      · rw [show {ω | ((B ∩ Ω₀).card : ℝ) / R ^ Dim.d2.toNat ≤ η ∧
            (partTruncPair P Ω₀ φ ω).localTrace B ≤ η} = ∅ by ext; simp [hc]]
        exact MeasurableSet.empty
    exact Measurable.ite he measurable_const measurable_const

lemma integrable_part_cube_branch {R w : ℝ} {q : ℕ} (D : Grid .d2 L q) (K : Cells .d2 L R w)
    (hR : 0 < R) (τ η : ℝ) (Z : Region .d2 L) (f : Wave .d2 L) (a : Sites .d2 L)
    (P : PartDraw .d2 L p l) :
    let m := allMeasure (Sites .d2 L) (CellIndex .d2 p)
    let φ := waveToComplex f
    Integrable (fun ω => partSpinLabelWeight P φ ω *
      Absorb.cubeOcc (partRawPair P φ ω) D R a) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω *
      (partRawPair P φ ω).localTrace (Outside.lossRegion .d2 L q R w a \ partNoReadRegion τ P Z ω)) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω *
      Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Z ω) (partRawPair P φ ω)
        (enlarged .d2 L q a)) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω *
      K.badCharge η (partTruncPair P (partNoReadRegion τ P Z ω) φ ω)
        (enlarged .d2 L q a)) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω *
      Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Z ω) (partRawPair P φ ω)
        (enlarged .d2 L q a)) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω *
      K.emptyVolume η (partTruncPair P (partNoReadRegion τ P Z ω) φ ω)
        (enlarged .d2 L q a)) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω *
      min (K.badCharge η (partTruncPair P (partNoReadRegion τ P Z ω) φ ω) (enlarged .d2 L q a))
        (((q : ℝ) / R) ^ 2)) m := by
  intro m φ
  let Y := enlarged .d2 L q a
  have htr_raw_int : ∀ A : Region .d2 L,
      Integrable (fun ω => partSpinLabelWeight P φ ω * (partRawPair P φ ω).localTrace A) m := by
    intro A
    have hpt : ∀ ω, partSpinLabelWeight P φ ω * (partRawPair P φ ω).localTrace A =
        ∑ X : Finset (Sites .d2 L), ((X ∩ A).card : ℝ) * ‖partLabelAmp P φ ω X‖ ^ 2 := by
      intro ω
      have h1 : (partRawPair P φ ω).localTrace A =
          ∑ x : Sites .d2 L, (if x ∈ A then (1 : ℝ) else 0) *
            ∑ i : Fin 2, ((partRawPair P φ ω).Γ (x, i) (x, i)).re := by
        unfold Pair.localTrace
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1, partSpinLabelWeight_mul_partRawPair_trace]
      refine Finset.sum_congr rfl fun X _ => ?_
      congr 1; simp only [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact (integral_partLabelAmp_holes_expect P φ (fun X => ((X ∩ A).card : ℝ))).1.congr
      (Filter.Eventually.of_forall fun ω => (hpt ω).symm)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hpt : ∀ ω, partSpinLabelWeight P φ ω * Absorb.cubeOcc (partRawPair P φ ω) D R a =
        (rhoStarConst .d2 * ((q : ℝ) / R) ^ Dim.d2.toNat)⁻¹ *
          ∑ X : Finset (Sites .d2 L), blockCount (D.χ a) X * ‖partLabelAmp P φ ω X‖ ^ 2 := by
      intro ω
      unfold Absorb.cubeOcc Absorb.weightedTrace
      rw [div_eq_inv_mul, ← mul_assoc, mul_comm (partSpinLabelWeight P φ ω) _, mul_assoc,
        partSpinLabelWeight_mul_partRawPair_trace]
      rfl
    exact ((integral_partLabelAmp_holes_expect P φ (blockCount (D.χ a))).1.const_mul _).congr
      (Filter.Eventually.of_forall fun ω => (hpt ω).symm)
  · exact integrable_part_by_region τ P Z
      (fun Ω₀ ω => partSpinLabelWeight P φ ω *
        (partRawPair P φ ω).localTrace (Outside.lossRegion .d2 L q R w a \ Ω₀))
      fun Ω₀ => htr_raw_int _
  · refine integrable_part_by_region τ P Z
      (fun Ω₀ ω => partSpinLabelWeight P φ ω *
        Outside.untruncBadCharge K (2 * η) Ω₀ (partRawPair P φ ω) Y) fun Ω₀ => ?_
    refine integrable_part_weighted_bounded P φ
      (measurable_part_badCharge_and_empty K η P Ω₀ Y φ).1
      (M := ∑ c ∈ K.inside Y, (1 + ((K.large c).card : ℝ))) fun ω => ?_
    open Classical in
    have hnn : 0 ≤ Outside.untruncBadCharge K (2 * η) Ω₀ (partRawPair P φ ω) Y :=
      Finset.sum_nonneg fun c _ => by
        split_ifs
        · exact add_nonneg zero_le_one (pair_localTrace_nonneg_le_2d _ _).1
        · exact le_rfl
    rw [abs_of_nonneg hnn]
    exact Finset.sum_le_sum fun c _ => by
      split_ifs
      · linarith [(pair_localTrace_nonneg_le_2d (partRawPair P φ ω) (K.large c)).2]
      · positivity
  · refine integrable_part_by_region τ P Z
      (fun Ω₀ ω => partSpinLabelWeight P φ ω *
        K.badCharge η (partTruncPair P Ω₀ φ ω) Y) fun Ω₀ => ?_
    refine integrable_part_weighted_bounded P φ
      (measurable_part_badCharge_and_empty K η P Ω₀ Y φ).2.1
      (M := ∑ c ∈ K.inside Y, (1 + ((K.large c).card : ℝ))) fun ω => ?_
    open Classical in
    have hnn : 0 ≤ K.badCharge η (partTruncPair P Ω₀ φ ω) Y :=
      Finset.sum_nonneg fun c _ => by
        split_ifs
        · exact add_nonneg zero_le_one (pair_localTrace_nonneg_le_2d _ _).1
        · exact le_rfl
    rw [abs_of_nonneg hnn]
    exact Finset.sum_le_sum fun c _ => by
      split_ifs
      · linarith [(pair_localTrace_nonneg_le_2d (partTruncPair P Ω₀ φ ω) (K.large c)).2]
      · positivity
  · refine integrable_part_by_region τ P Z
      (fun Ω₀ ω => partSpinLabelWeight P φ ω *
        Outside.untruncEmptyVolume K (2 * η) Ω₀ (partRawPair P φ ω) Y) fun Ω₀ => ?_
    refine integrable_part_weighted_bounded P φ
      (measurable_part_badCharge_and_empty K η P Ω₀ Y φ).2.2.1
      (M := ∑ c ∈ K.inside Y, vol .d2 R (K.box c)) fun ω => ?_
    open Classical in
    have hnn : 0 ≤ Outside.untruncEmptyVolume K (2 * η) Ω₀ (partRawPair P φ ω) Y :=
      Finset.sum_nonneg fun c _ => by
        split_ifs
        · unfold vol; positivity
        · exact le_rfl
    rw [abs_of_nonneg hnn]
    exact Finset.sum_le_sum fun c _ => by
      split_ifs
      · exact le_rfl
      · unfold vol; positivity
  · refine integrable_part_by_region τ P Z
      (fun Ω₀ ω => partSpinLabelWeight P φ ω *
        K.emptyVolume η (partTruncPair P Ω₀ φ ω) Y) fun Ω₀ => ?_
    refine integrable_part_weighted_bounded P φ
      (measurable_part_badCharge_and_empty K η P Ω₀ Y φ).2.2.2
      (M := ∑ c ∈ K.inside Y, vol .d2 R (K.box c)) fun ω => ?_
    open Classical in
    have hnn : 0 ≤ K.emptyVolume η (partTruncPair P Ω₀ φ ω) Y :=
      Finset.sum_nonneg fun c _ => by
        split_ifs
        · unfold vol; positivity
        · exact le_rfl
    rw [abs_of_nonneg hnn]
    exact Finset.sum_le_sum fun c _ => by
      split_ifs
      · exact le_rfl
      · unfold vol; positivity
  · refine integrable_part_by_region τ P Z
      (fun Ω₀ ω => partSpinLabelWeight P φ ω *
        min (K.badCharge η (partTruncPair P Ω₀ φ ω) Y) (((q : ℝ) / R) ^ 2)) fun Ω₀ => ?_
    refine integrable_part_weighted_bounded P φ
      ((measurable_part_badCharge_and_empty K η P Ω₀ Y φ).2.1.min measurable_const)
      (M := ((q : ℝ) / R) ^ 2) fun ω => ?_
    open Classical in
    have hnn : 0 ≤ K.badCharge η (partTruncPair P Ω₀ φ ω) Y :=
      Finset.sum_nonneg fun c _ => by
        split_ifs
        · exact add_nonneg zero_le_one (pair_localTrace_nonneg_le_2d _ _).1
        · exact le_rfl
    rw [abs_of_nonneg (le_min hnn (sq_nonneg _))]
    exact min_le_right _ _

lemma integrable_part_reductionCost (W : Window) (q : ℕ) (R μ δ τ : ℝ) (Z : Region .d2 L)
    (f : Wave .d2 L) (Y : Region .d2 L × Region .d2 L) (P : PartDraw .d2 L p l) :
    Integrable (fun ω => partSpinLabelWeight P (waveToComplex f) ω *
      reductionCost2D W q R μ δ
        (partTruncPair P (partNoReadRegion τ P Z ω) (waveToComplex f) ω) Y.1 Y.2)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := by
  refine integrable_part_by_region τ P Z
    (fun Ω₀ ω => partSpinLabelWeight P (waveToComplex f) ω *
      reductionCost2D W q R μ δ (partTruncPair P Ω₀ (waveToComplex f) ω) Y.1 Y.2) fun Ω₀ => ?_
  obtain ⟨hq_i, hex_i⟩ := integrable_part_scalePair_truncPair P Ω₀ (waveToComplex f)
    (Absorb.psiHot q Y.1) (Absorb.psiHot_mem_Icc q Y.1) W R μ Y.2ᶜ
  refine ((hex_i.const_mul (1 - δ)).add (hq_i.const_mul (δ / 4))).congr
    (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only [Pi.add_apply, reductionCost2D]
  ring_nf
  congr 1

end PartDrawLabels

/-! ### Part 3: Localized Eq. `(7.3)` on `PartDraw .d2 L p l` (ZERO `1 / N_read` term!) -/

section PartDrawEq74

variable {L p l : ℕ} [NeZero L] [NeZero p]

private lemma part_hi_flip_integral_le (hp : CellParams L p l) (h2l : 2 * l ≤ L)
    (P : PartDraw .d2 L p l) (X : Finset (Sites .d2 L))
    (Ψ : Cfg (Sites .d2 L) → ℂ) (hΨ : Dummy X Ψ) (J : CellIndex .d2 p)
    {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun ω : CellIndex .d2 p → Label (Sites .d2 L) =>
      if τ * ((partCell P J).card : ℝ) < ((ω J).2.card : ℝ) then
        ‖ampl (partCellOf P) X ω Ψ‖ ^ 2 else 0)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)) ∧
    (∫ ω, (if τ * ((partCell P J).card : ℝ) < ((ω J).2.card : ℝ) then
        ‖ampl (partCellOf P) X ω Ψ‖ ^ 2 else 0)
      ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) ≤
      (1 / (τ ^ 2 * ((partCell P J).card : ℝ) ^ 2)) *
        ∑ p' ∈ cellSites (partCellOf P) X J,
          ∑ q' ∈ (cellSites (partCellOf P) X J).erase p', pairE p' q' Ψ := by
  classical
  let φ : Label (Sites .d2 L) → Prop :=
    fun r => τ * ((partCell P J).card : ℝ) < (r.2.card : ℝ)
  have hmeas : MeasurableSet {r : Label (Sites .d2 L) | φ r} :=
    measurable_snd (show MeasurableSet {B : Finset (Sites .d2 L) |
      τ * ((partCell P J).card : ℝ) < (B.card : ℝ)} from by trivial)
  obtain ⟨hint, heq⟩ := integral_one_cell (partCellOf P) X Ψ hΨ J φ hmeas
  refine ⟨hint, ?_⟩
  rw [heq]
  set A := cellSites (partCellOf P) X J
  set D₀ := partCell P J
  have hcard := oneCell_integral_card_filter A Ψ (fun ν : ℕ => τ * (D₀.card : ℝ) < (ν : ℝ))
  have hle := lemma_2_2_b D₀ A (cellSites_partCellOf_subset hp h2l P X J) hτ Ψ
  have hquad_sum : ∀ (S : Finset ℕ) (M : ℕ → Op (Sites .d2 L)),
      quad (∑ ν ∈ S, M ν) Ψ = ∑ ν ∈ S, quad (M ν) Ψ := by
    intro S M
    induction S using Finset.induction_on with
    | empty => simp [quad]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      unfold quad; rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  have hsum_eq :
      (∑ ν ∈ Finset.range (A.card / 2 + 1),
        if τ * (D₀.card : ℝ) < (ν : ℝ) then quad (spinProj A (A.card - 2 * ν)) Ψ else 0) =
      quad (∑ ν ∈ (Finset.range (A.card / 2 + 1)).filter
        (fun ν : ℕ => τ * (D₀.card : ℝ) < (ν : ℝ)), spinProj A (A.card - 2 * ν)) Ψ := by
    rw [hquad_sum, Finset.sum_filter]
  rw [hcard, hsum_eq]
  refine hle.trans (le_of_eq ?_)
  ring

private lemma singletIn_waveToComplex_eq (p' q' : Sites .d2 L)
    (Q : TJConf (Sites .d2 L) → Prop) [DecidablePred Q] (f : Wave .d2 L) :
    singletIn p' q' Q (waveToComplex f) = singletIn p' q' Q f := by
  unfold singletIn waveToComplex
  refine Finset.sum_congr rfl fun η _ => ?_
  split_ifs
  · rw [← Complex.ofReal_sub, Complex.norm_real]
  · rfl

/-- **Localized Eq. `(7.3)` on a single `PartDraw .d2 L p l` (ZERO `1 / N_read` term)**:
for any `D.allowed` state `f`, region `A`, `1 ≤ l`, `2 * l ≤ q`, `100 * l + 6 < L`, `0 < τ`,
`0 < R`, the `allMeasure`-averaged trace of `partRawPair` outside `partNoReadRegion τ P Z ω`
on `A` is bounded by `(C_part / τ²) * (l / R)² * (R² * kinetic .d2 (thicken .d2 (104 * l) A) f)`. -/
def partLossConst : ℝ := 2500 * Loops.loopConst 2

lemma partLossConst_pos : 0 < partLossConst := by
  unfold partLossConst
  have := Loops.loopConst_pos 2
  positivity

theorem part_local_traceLoss_le {q M : ℕ} (D : Grid .d2 L q)
    {J b τ R : ℝ} {u : Sites .d2 L → Kind} {f : Wave .d2 L}
    (hf : D.allowed J b M u f) (hp : CellParams L p l)
    (h2l : 2 * l ≤ q) (hL_big : 100 * l + 6 < L) (hτ : 0 < τ) (hR : 0 < R)
    (P : PartDraw .d2 L p l) (A : Region .d2 L) :
    let Z := Outside.nonVoidZone .d2 L q u
    (∫ ω, partSpinLabelWeight P (waveToComplex f) ω *
        (partRawPair P (waveToComplex f) ω).localTrace (A \ partNoReadRegion τ P Z ω)
      ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) ≤
      (partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 *
        (R ^ 2 * kinetic .d2 (thicken .d2 ((104 * l : ℕ) : ℝ) A) f) := by
  intro Z
  have hl : 1 ≤ l := hp.l_pos
  have h2l_pos : 1 ≤ 2 * l := by omega
  have h2lL : 2 * l ≤ L := by omega
  have h4l_lt : 4 * l < L := by omega
  have hL_crude : 24 * (Dim.d2.toNat * (2 * l)) + 2 * (2 * l) + 6 < L := by
    change 24 * (2 * (2 * l)) + 2 * (2 * l) + 6 < L; omega
  let φ := waveToComplex f
  let m := allMeasure (Sites .d2 L) (CellIndex .d2 p)
  -- Express integrand as a finite sum over `(x ∈ A, X)`
  have htrace_eq : ∀ ω : CellIndex .d2 p → Label (Sites .d2 L),
      partSpinLabelWeight P φ ω * (partRawPair P φ ω).localTrace (A \ partNoReadRegion τ P Z ω) =
      ∑ x ∈ A, ∑ X : Finset (Sites .d2 L),
        if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then ‖partLabelAmp P φ ω X‖ ^ 2 else 0 := by
    intro ω
    let wt : Sites .d2 L → ℝ := fun x => if x ∈ A \ partNoReadRegion τ P Z ω then 1 else 0
    have hloc : (partRawPair P φ ω).localTrace (A \ partNoReadRegion τ P Z ω) =
        ∑ x : Sites .d2 L, wt x * ∑ i : Fin 2, ((partRawPair P φ ω).Γ (x, i) (x, i)).re := by
      unfold Pair.localTrace; dsimp only [wt]
      simp_rw [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hloc, partSpinLabelWeight_mul_partRawPair_trace P φ ω wt]
    calc
      ∑ X : Finset (Sites .d2 L), (∑ x ∈ X, wt x) * ‖partLabelAmp P φ ω X‖ ^ 2
        = ∑ X : Finset (Sites .d2 L), ∑ x ∈ A,
            if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then ‖partLabelAmp P φ ω X‖ ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun X _ => ?_
          rw [Finset.sum_mul]
          have hsub : (∑ x ∈ X, wt x * ‖partLabelAmp P φ ω X‖ ^ 2) =
              ∑ x ∈ A, if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then ‖partLabelAmp P φ ω X‖ ^ 2 else 0 := by
            have h1 : (∑ x ∈ X, wt x * ‖partLabelAmp P φ ω X‖ ^ 2) =
                ∑ x : Sites .d2 L, if x ∈ X ∧ x ∈ A ∧ x ∉ partNoReadRegion τ P Z ω then
                  ‖partLabelAmp P φ ω X‖ ^ 2 else 0 := by
              rw [← Finset.sum_subset (Finset.subset_univ X)]
              · refine Finset.sum_congr rfl fun x hx => ?_
                dsimp only [wt]
                by_cases hA : x ∈ A <;> by_cases hR' : x ∈ partNoReadRegion τ P Z ω <;>
                  simp [hx, hA, hR', Finset.mem_sdiff]
              · intro x _ hx; simp [hx]
            rw [h1, ← Finset.sum_subset (Finset.subset_univ A)]
            · refine Finset.sum_congr rfl fun x hx => by simp [hx]
            · intro x _ hx; simp [hx]
          exact hsub
      _ = _ := Finset.sum_comm
  -- Per `(x ∈ A, X)` integrability and high-flip bound
  have hper_xX : ∀ (x : Sites .d2 L) (X : Finset (Sites .d2 L)),
      Integrable (fun ω =>
        if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then ‖partLabelAmp P φ ω X‖ ^ 2 else 0) m ∧
      (∫ ω, (if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then ‖partLabelAmp P φ ω X‖ ^ 2 else 0) ∂m) ≤
      if x ∈ X then
        (1 / (τ ^ 2 * (l : ℝ) ^ 4)) *
          ∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
            ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
              pairE p' q' (holeVec φ X)
      else 0 := by
    intro x X
    by_cases hxX : x ∈ X
    · by_cases hsubZ : partCell P (partCellOf P x) ⊆ Z
      · have hint_lhs : Integrable (fun ω =>
            if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then ‖partLabelAmp P φ ω X‖ ^ 2 else 0) m := by
          refine integrable_part_by_region τ P Z
            (fun Ω₀ ω => if x ∈ X ∧ x ∉ Ω₀ then ‖partLabelAmp P φ ω X‖ ^ 2 else 0) fun Ω₀ => ?_
          by_cases hcond : x ∈ X ∧ x ∉ Ω₀
          · simp only [ite_eq_left hcond]
            exact (integral_ampl (partCellOf P) X (holeVec φ X) (holeVec_dummy φ X)).1
          · simp only [ite_eq_right hcond]; exact integrable_zero _ _ _
        obtain ⟨hint_rhs, hle_rhs⟩ :=
          part_hi_flip_integral_le hp h2lL P X (holeVec φ X) (holeVec_dummy φ X) (partCellOf P x) hτ
        refine ⟨hint_lhs, ?_⟩
        have hpt_le : ∀ ω : CellIndex .d2 p → Label (Sites .d2 L),
            (if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then ‖partLabelAmp P φ ω X‖ ^ 2 else 0) ≤
            (if τ * ((partCell P (partCellOf P x)).card : ℝ) < ((ω (partCellOf P x)).2.card : ℝ) then
              ‖ampl (partCellOf P) X ω (holeVec φ X)‖ ^ 2 else 0) := by
          intro ω
          by_cases hc : x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω
          · have hnot : ¬(((ω (partCellOf P x)).2 ∩ partCell P (partCellOf P x)).card : ℝ) ≤
                τ * ((partCell P (partCellOf P x)).card : ℝ) := by
              intro hle_c
              exact hc.2 ((mem_partNoReadRegion_iff hp h2lL).mpr ⟨hsubZ, hle_c⟩)
            have hcard_le : (((ω (partCellOf P x)).2 ∩ partCell P (partCellOf P x)).card : ℝ) ≤
                ((ω (partCellOf P x)).2.card : ℝ) := by
              exact_mod_cast Finset.card_le_card Finset.inter_subset_left
            have hlt : τ * ((partCell P (partCellOf P x)).card : ℝ) <
                ((ω (partCellOf P x)).2.card : ℝ) := lt_of_lt_of_le (not_le.mp hnot) hcard_le
            rw [ite_eq_left hc, ite_eq_left hlt]; rfl
          · rw [ite_eq_right hc]
            split_ifs
            · exact sq_nonneg _
            · exact le_rfl
        rw [ite_eq_left hxX]
        refine (integral_mono hint_lhs hint_rhs hpt_le).trans (hle_rhs.trans ?_)
        have hcard : (l : ℝ) ^ 2 ≤ ((partCell P (partCellOf P x)).card : ℝ) := by
          exact_mod_cast partCell_card_ge hp h2lL P (partCellOf P x)
        have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
        have hsq : (l : ℝ) ^ 4 ≤ ((partCell P (partCellOf P x)).card : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hcard 2
          linarith [show ((l : ℝ) ^ 2) ^ 2 = (l : ℝ) ^ 4 by ring]
        have hinv : 1 / (τ ^ 2 * ((partCell P (partCellOf P x)).card : ℝ) ^ 2) ≤
            1 / (τ ^ 2 * (l : ℝ) ^ 4) :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsq (sq_nonneg τ))
        have hsum_nn : 0 ≤ ∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
            ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
              pairE p' q' (holeVec φ X) :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by norm_num)
        exact mul_le_mul_of_nonneg_right hinv hsum_nn
      · -- `¬ partCell P (partCellOf P x) ⊆ Z` implies `partLabelAmp P φ ω X = 0` since `x ∈ X` and `D.allowed`
        have hzero : (fun ω : CellIndex .d2 p → Label (Sites .d2 L) =>
            if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then ‖partLabelAmp P φ ω X‖ ^ 2 else 0) =
            fun _ => 0 := by
          funext ω
          have hamp0 : partLabelAmp P φ ω X = 0 := by
            have hmk : ∀ η : TJConf (Sites .d2 L), holes η = X → φ η = 0 := fun η hη => by
              by_contra hne
              have hfne : f η ≠ 0 := by simpa [φ, waveToComplex] using hne
              have hx_holes : x ∈ holes η := hη.symm ▸ hxX
              exact hsubZ (partCell_hole_subset_nonVoidZone D (hf.1 η hfne) hp h2l P hx_holes)
            unfold partLabelAmp ampl
            refine Finset.sum_eq_zero fun σ _ => ?_
            rw [holeVec_eq]
            split_ifs with h
            · rw [hmk _ (by convert holes_mkConf X σ), mul_zero]
            · rw [mul_zero]
          simp [hamp0]
        rw [hzero]
        refine ⟨integrable_zero _ _ _, ?_⟩
        rw [integral_zero, ite_eq_left hxX]
        exact mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by norm_num))
    · have hzero : (fun ω : CellIndex .d2 p → Label (Sites .d2 L) =>
          if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then ‖partLabelAmp P φ ω X‖ ^ 2 else 0) =
          fun _ => 0 := by
        funext ω; rw [ite_eq_right (fun h => hxX h.1)]
      rw [hzero, ite_eq_right hxX]
      exact ⟨integrable_zero _ _ _, by rw [integral_zero]⟩
  -- Integrate term by term
  rw [integral_congr_ae (Filter.Eventually.of_forall htrace_eq)]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun X _ => (hper_xX x X).1]
  have hsum_int :
      (∑ x ∈ A,
        ∫ ω, (∑ X : Finset (Sites .d2 L),
          if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then ‖partLabelAmp P φ ω X‖ ^ 2 else 0) ∂m) ≤
      (1 / (τ ^ 2 * (l : ℝ) ^ 4)) *
        ∑ x ∈ A, ∑ X : Finset (Sites .d2 L),
          if x ∈ X then
            ∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
              ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
                pairE p' q' (holeVec φ X)
          else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [integral_finsetSum _ fun X _ => (hper_xX x X).1, Finset.mul_sum]
    refine Finset.sum_le_sum fun X _ => ?_
    have h1 := (hper_xX x X).2
    by_cases hxX : x ∈ X
    · simp only [hxX, ↓reduceIte] at h1 ⊢; exact h1
    · simp only [hxX, ↓reduceIte, mul_zero] at h1 ⊢; exact h1
  -- Embed `(p', q')` pairs in `cellSites` into offsets `(u, u') ∈ [-2l, 2l]²`
  let box : Finset (Fin 2 → ℤ) :=
    Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(2 * l : ℤ)) (2 * l : ℤ)
  have hbox_mem : ∀ u : Fin 2 → ℤ, u ∈ box ↔ ∀ j : Fin 2, |u j| ≤ (2 * l : ℤ) := by
    intro u; simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  let pairs : Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ)) :=
    (box ×ˢ box).filter fun r => r.1 ≠ 0 ∧ r.2 ≠ 0 ∧ r.1 ≠ r.2
  have hpairs_card : (pairs.card : ℝ) ≤ 625 * (l : ℝ) ^ 4 := by
    have h1 : pairs.card ≤ (box ×ˢ box).card := Finset.card_filter_le _ _
    have hbox_card : box.card = (4 * l + 1) ^ 2 := by
      dsimp only [box]
      rw [Fintype.card_piFinset]
      simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1; omega
    have h2 : pairs.card ≤ (4 * l + 1) ^ 4 := by
      calc pairs.card ≤ box.card * box.card := by simpa [Finset.card_product] using h1
        _ = ((4 * l + 1) ^ 2) * ((4 * l + 1) ^ 2) := by rw [hbox_card]
        _ = (4 * l + 1) ^ 4 := by ring
    have h3 : (4 * l + 1 : ℝ) ≤ 5 * (l : ℝ) := by
      have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      linarith
    have h4 : (pairs.card : ℝ) ≤ ((4 * l + 1 : ℕ) : ℝ) ^ 4 := by exact_mod_cast h2
    have h5 : ((4 * l + 1 : ℕ) : ℝ) ^ 4 ≤ (5 * (l : ℝ)) ^ 4 := by
      push_cast; exact pow_le_pow_left₀ (by positivity) h3 4
    linarith [show (5 * (l : ℝ)) ^ 4 = 625 * (l : ℝ) ^ 4 by ring]
  let shift2 : (Fin 2 → ℤ) → Sites .d2 L := Plaquette.toTorus
  have hshift0 : shift2 0 = 0 := funext fun j => by
    change ((0 : ℤ) : ZMod L) = 0; simp
  have hcell_to_pairs : ∀ (x : Sites .d2 L) (X : Finset (Sites .d2 L)), x ∈ X →
      (∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
        ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
          pairE p' q' (holeVec φ X)) ≤
      ∑ uu ∈ pairs,
        let p' : Sites .d2 L := x + shift2 uu.1
        let q' : Sites .d2 L := x + shift2 uu.2
        if p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0 := by
    intro x X hxX
    set S := cellSites (partCellOf P) X (partCellOf P x)
    let f_pq : Sites .d2 L × Sites .d2 L → ℝ := fun pq =>
      if pq.1 ∉ X ∧ pq.2 ∉ X then pairE pq.1 pq.2 (holeVec φ X) else 0
    have hf_nn : ∀ pq, 0 ≤ f_pq pq := fun pq => by
      dsimp only [f_pq]; split_ifs
      · exact Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by norm_num)
      · exact le_rfl
    let phi : (Fin 2 → ℤ) × (Fin 2 → ℤ) → Sites .d2 L × Sites .d2 L := fun uu =>
      (x + shift2 uu.1, x + shift2 uu.2)
    have hinj : Set.InjOn phi (pairs : Set ((Fin 2 → ℤ) × (Fin 2 → ℤ))) := by
      intro uu₁ huu₁ uu₂ huu₂ heq
      have h1 : uu₁.1 ∈ box ∧ uu₁.2 ∈ box := Finset.mem_product.mp (Finset.mem_filter.mp huu₁).1
      have h2 : uu₂.1 ∈ box ∧ uu₂.2 ∈ box := Finset.mem_product.mp (Finset.mem_filter.mp huu₂).1
      have hfst : shift2 uu₁.1 = shift2 uu₂.1 := add_left_cancel (congrArg Prod.fst heq)
      have hsnd : shift2 uu₁.2 = shift2 uu₂.2 := add_left_cancel (congrArg Prod.snd heq)
      have hcoord_eq : ∀ (u w : Fin 2 → ℤ), u ∈ box → w ∈ box →
          shift2 u = shift2 w → u = w := by
        intro u w hu hw hzw
        funext j
        have huj := abs_le.mp ((hbox_mem u).mp hu j)
        have hwj := abs_le.mp ((hbox_mem w).mp hw j)
        have hz : ((u j - w j : ℤ) : ZMod L) = 0 := by
          push_cast; exact sub_eq_zero.mpr (congrFun hzw j)
        obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
        have hlt : -(L : ℤ) < u j - w j ∧ u j - w j < (L : ℤ) := by omega
        have hk0 : k = 0 := by nlinarith
        rw [hk0, mul_zero] at hk
        omega
      exact Prod.ext (hcoord_eq _ _ h1.1 h2.1 hfst) (hcoord_eq _ _ h1.2 h2.2 hsnd)
    have hsub : (S.biUnion fun p' => (S.erase p').image fun q' => (p', q')) ⊆ pairs.image phi := by
      intro pq hpq
      rcases Finset.mem_biUnion.mp hpq with ⟨p', hpS, hpq'⟩
      rcases Finset.mem_image.mp hpq' with ⟨q', hqS, rfl⟩
      have hx_fc : x ∈ partCell P (partCellOf P x) := mem_partCell_partCellOf hp h2lL P x
      have hp_fc : p' ∈ partCell P (partCellOf P x) := cellSites_partCellOf_subset hp h2lL P X _ hpS
      have hq_fc : q' ∈ partCell P (partCellOf P x) :=
        cellSites_partCellOf_subset hp h2lL P X _ (Finset.mem_of_mem_erase hqS)
      have hp_nX : p' ∉ X := (Finset.mem_filter.mp hpS).2.2
      have hq_nX : q' ∉ X := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hqS)).2.2
      have hne_pq : p' ≠ q' := (Finset.ne_of_mem_erase hqS).symm
      have hne_px : p' ≠ x := fun h => hp_nX (h ▸ hxX)
      have hne_qx : q' ≠ x := fun h => hq_nX (h ▸ hxX)
      obtain ⟨u, hu_bd, hu_eq⟩ := partCell_offset hp P (partCellOf P x) hx_fc hp_fc
      obtain ⟨u', hu'_bd, hu'_eq⟩ := partCell_offset hp P (partCellOf P x) hx_fc hq_fc
      have hp_eq : x + shift2 u = p' := hu_eq.symm
      have hq_eq : x + shift2 u' = q' := hu'_eq.symm
      refine Finset.mem_image.mpr ⟨(u, u'), ?_, Prod.ext hp_eq hq_eq⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hbox_mem u).mpr hu_bd, (hbox_mem u').mpr hu'_bd⟩,
        ?_, ?_, ?_⟩
      · intro h0; dsimp only at h0; apply hne_px
        rw [← hp_eq, h0, hshift0, add_zero]
      · intro h0; dsimp only at h0; apply hne_qx
        rw [← hq_eq, h0, hshift0, add_zero]
      · intro heq; dsimp only at heq; apply hne_pq; rw [← hp_eq, ← hq_eq, heq]
    have hlhs_eq :
        (∑ p' ∈ S, ∑ q' ∈ S.erase p', pairE p' q' (holeVec φ X)) =
        ∑ pq ∈ (S.biUnion fun p' => (S.erase p').image fun q' => (p', q')), f_pq pq := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun p' hpS => ?_
        rw [Finset.sum_image (fun q₁ _ q₂ _ h => congrArg Prod.snd h)]
        refine Finset.sum_congr rfl fun q' hqS => ?_
        have hp_nX : p' ∉ X := (Finset.mem_filter.mp hpS).2.2
        have hq_nX : q' ∉ X := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hqS)).2.2
        simp [f_pq, hp_nX, hq_nX]
      · intro p₁ _ p₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro pq h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
        exact hne (congrArg Prod.fst h).symm
    change (∑ p' ∈ S, ∑ q' ∈ S.erase p', pairE p' q' (holeVec φ X)) ≤ _
    rw [hlhs_eq]
    calc
      ∑ pq ∈ (S.biUnion fun p' => (S.erase p').image fun q' => (p', q')), f_pq pq
        ≤ ∑ pq ∈ pairs.image phi, f_pq pq :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun pq _ _ => hf_nn pq
      _ = ∑ uu ∈ pairs, f_pq (phi uu) := Finset.sum_image (fun a ha b hb h => hinj ha hb h)
  -- Sum over `x ∈ A` and apply `Crude.weighted_sum_readings_singletIn_offsets_le`
  have hsum_all :
      (∑ x ∈ A, ∑ X : Finset (Sites .d2 L),
        if x ∈ X then
          ∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
            ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
              pairE p' q' (holeVec φ X)
        else 0) ≤
      partLossConst * (l : ℝ) ^ 6 * kinetic .d2 (thicken .d2 ((104 * l : ℕ) : ℝ) A) f := by
    have hstep1 :
        (∑ x ∈ A, ∑ X : Finset (Sites .d2 L),
          if x ∈ X then
            ∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
              ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
                pairE p' q' (holeVec φ X)
          else 0) ≤
        ∑ uu ∈ pairs, ∑ x ∈ A, ∑ X : Finset (Sites .d2 L),
          let p' : Sites .d2 L := x + shift2 uu.1
          let q' : Sites .d2 L := x + shift2 uu.2
          if x ∈ X ∧ p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0 := by
      calc
        _ ≤ ∑ x ∈ A, ∑ X : Finset (Sites .d2 L),
              ∑ uu ∈ pairs,
                let p' : Sites .d2 L := x + shift2 uu.1
                let q' : Sites .d2 L := x + shift2 uu.2
                if x ∈ X ∧ p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0 := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun X _ => ?_
            by_cases hxX : x ∈ X
            · simp only [hxX, true_and, ↓reduceIte]
              exact hcell_to_pairs x X hxX
            · simp [hxX]
        _ = ∑ x ∈ A, ∑ uu ∈ pairs, ∑ X : Finset (Sites .d2 L),
              let p' : Sites .d2 L := x + shift2 uu.1
              let q' : Sites .d2 L := x + shift2 uu.2
              if x ∈ X ∧ p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0 :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    have hper_uu : ∀ uu ∈ pairs,
        (∑ x ∈ A, ∑ X : Finset (Sites .d2 L),
          let p' : Sites .d2 L := x + shift2 uu.1
          let q' : Sites .d2 L := x + shift2 uu.2
          if x ∈ X ∧ p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0) ≤
        Loops.loopConst 2 * ((2 * l : ℕ) : ℝ) ^ 2 *
          kinetic .d2 (thicken .d2 ((104 * l : ℕ) : ℝ) A) f := by
      intro uu huu
      obtain ⟨hmem_prod, hu1, hu2, hne⟩ := Finset.mem_filter.mp huu
      obtain ⟨hu1b, hu2b⟩ := Finset.mem_product.mp hmem_prod
      have hu1_bd := (hbox_mem uu.1).mp hu1b
      have hu2_bd := (hbox_mem uu.2).mp hu2b
      have hne_zmod : ∀ (w₁ w₂ : Fin 2 → ℤ), (∀ j, |w₁ j| ≤ (2 * l : ℤ)) →
          (∀ j, |w₂ j| ≤ (2 * l : ℤ)) → w₁ ≠ w₂ → shift2 w₁ ≠ shift2 w₂ := by
        intro w₁ w₂ hw₁ hw₂ hneq heq
        apply hneq; funext j
        have h1 := abs_le.mp (hw₁ j)
        have h2 := abs_le.mp (hw₂ j)
        have hz : ((w₁ j - w₂ j : ℤ) : ZMod L) = 0 := by
          push_cast; exact sub_eq_zero.mpr (congrFun heq j)
        obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
        have hlt : -(L : ℤ) < w₁ j - w₂ j ∧ w₁ j - w₂ j < (L : ℤ) := by omega
        have hk0 : k = 0 := by nlinarith
        rw [hk0, mul_zero] at hk
        omega
      have hz0 : ∀ j : Fin 2, |(0 : Fin 2 → ℤ) j| ≤ (2 * l : ℤ) := fun _ => by simp
      have h1_ne : shift2 uu.1 ≠ 0 := by rw [← hshift0]; exact hne_zmod uu.1 0 hu1_bd hz0 hu1
      have h2_ne : shift2 uu.2 ≠ 0 := by rw [← hshift0]; exact hne_zmod uu.2 0 hu2_bd hz0 hu2
      have h12_ne : shift2 uu.1 ≠ shift2 uu.2 := hne_zmod uu.1 uu.2 hu1_bd hu2_bd hne
      have hsing_eq : ∀ x : Sites .d2 L,
          (∑ X : Finset (Sites .d2 L),
            let p' : Sites .d2 L := x + shift2 uu.1
            let q' : Sites .d2 L := x + shift2 uu.2
            if x ∈ X ∧ p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0) =
          singletIn (x + shift2 uu.1) (x + shift2 uu.2) (fun η => η x = none) f := by
        intro x
        rw [← singletIn_waveToComplex_eq]
        set p' : Sites .d2 L := x + shift2 uu.1
        set q' : Sites .d2 L := x + shift2 uu.2
        have hpq : p' ≠ q' := fun h => h12_ne (funext fun j => by
          have hc := congrFun h j; dsimp only [p', q', Pi.add_apply] at hc; exact add_left_cancel hc)
        have hxp : x ≠ p' := fun h => h1_ne (funext fun j => by
          have hc : x j + shift2 uu.1 j = x j + 0 := by
            have := (congrFun h j).symm; dsimp only [p', Pi.add_apply] at this; simpa using this
          exact add_left_cancel hc)
        have hxq : x ≠ q' := fun h => h2_ne (funext fun j => by
          have hc : x j + shift2 uu.2 j = x j + 0 := by
            have := (congrFun h j).symm; dsimp only [q', Pi.add_apply] at this; simpa using this
          exact add_left_cancel hc)
        rw [← singletIn_eq (stdSign (Sites .d2 L)) φ x p' q' hpq hxp hxq]
        let gX : Finset (Sites .d2 L) → ℝ := fun X =>
          if p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0
        have hlhs : (∑ X : Finset (Sites .d2 L),
            if x ∈ X ∧ p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0) =
            ∑ X ∈ Finset.univ.filter (fun X : Finset (Sites .d2 L) => x ∈ X), gX X := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun X _ => ?_
          dsimp only [gX]
          by_cases h1 : x ∈ X <;> by_cases h2 : p' ∉ X ∧ q' ∉ X <;> simp [h1, h2]
        have hrhs : (∑ Y : Finset (Sites .d2 L),
            if p' ∉ insert x Y ∧ q' ∉ insert x Y then
              pairE p' q' (amp (stdSign (Sites .d2 L)).sgn (holeVec φ) Y x) else 0) =
            ∑ Y ∈ Finset.univ.filter (fun Y : Finset (Sites .d2 L) => x ∉ Y), gX (insert x Y) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun Y _ => ?_
          rw [pairE_amp]
          dsimp only [gX]
          by_cases hxY : x ∈ Y <;> by_cases h2 : p' ∉ insert x Y ∧ q' ∉ insert x Y <;>
            simp [hxY, h2]
        rw [hlhs, hrhs]
        symm
        refine Finset.sum_bij (fun Y _ => insert x Y) ?_ ?_ ?_ ?_
        · intro Y _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self x Y⟩
        · intro Y₁ hY₁ Y₂ hY₂ heq
          have h1 : x ∉ Y₁ := (Finset.mem_filter.mp hY₁).2
          have h2 : x ∉ Y₂ := (Finset.mem_filter.mp hY₂).2
          have := congrArg (fun T => T.erase x) heq
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
        · intro X hX
          have hxX : x ∈ X := (Finset.mem_filter.mp hX).2
          exact ⟨X.erase x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase x X⟩,
            Finset.insert_erase hxX⟩
        · intro _ _; rfl
      have hcrude := Crude.weighted_sum_readings_singletIn_offsets_le
        (d := .d2) (L := L) (Rd := Unit) (b := 2 * l) h2l_pos hL_crude
        (Z₀ := A) (wt := fun _ => 1) (M := 1) (A_kin := 1) (B_occ := 0)
        zero_le_one zero_le_one le_rfl (fun _ _ => ⟨zero_le_one, le_rfl⟩)
        (fS := fun _ => f) (f₀ := f)
        (fun u v _ => by simp) uu.1 uu.2
        (fun j => by exact_mod_cast hu1_bd j) (fun j => by exact_mod_cast hu2_bd j)
      have hRw : ((24 * Dim.d2.toNat + 4) * (2 * l) : ℕ) = 104 * l := by
        change (24 * 2 + 4) * (2 * l) = 104 * l; ring
      simp only [hRw, one_mul, zero_mul, add_zero, Finset.univ_unique, Finset.sum_singleton] at hcrude
      calc
        (∑ x ∈ A, ∑ X : Finset (Sites .d2 L),
            let p' : Sites .d2 L := x + shift2 uu.1
            let q' : Sites .d2 L := x + shift2 uu.2
            if x ∈ X ∧ p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0)
          = ∑ x ∈ A, singletIn (x + shift2 uu.1) (x + shift2 uu.2) (fun η => η x = none) f :=
            Finset.sum_congr rfl fun x _ => hsing_eq x
        _ ≤ Loops.loopConst 2 * ((2 * l : ℕ) : ℝ) ^ 2 *
              kinetic .d2 (thicken .d2 ((104 * l : ℕ) : ℝ) A) f := hcrude
    refine hstep1.trans ?_
    have hk_nn := Crude.kinetic_nonneg .d2 (thicken .d2 ((104 * l : ℕ) : ℝ) A) f
    have hlc_pos := Loops.loopConst_pos 2
    calc
      (∑ uu ∈ pairs, ∑ x ∈ A, ∑ X : Finset (Sites .d2 L),
          let p' : Sites .d2 L := x + shift2 uu.1
          let q' : Sites .d2 L := x + shift2 uu.2
          if x ∈ X ∧ p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0)
        ≤ ∑ _uu ∈ pairs, (Loops.loopConst 2 * ((2 * l : ℕ) : ℝ) ^ 2 *
            kinetic .d2 (thicken .d2 ((104 * l : ℕ) : ℝ) A) f) :=
          Finset.sum_le_sum hper_uu
      _ = (pairs.card : ℝ) * (Loops.loopConst 2 * ((2 * l : ℕ) : ℝ) ^ 2 *
            kinetic .d2 (thicken .d2 ((104 * l : ℕ) : ℝ) A) f) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (625 * (l : ℝ) ^ 4) * (Loops.loopConst 2 * ((2 * l : ℕ) : ℝ) ^ 2 *
            kinetic .d2 (thicken .d2 ((104 * l : ℕ) : ℝ) A) f) :=
          mul_le_mul_of_nonneg_right hpairs_card (by positivity)
      _ = partLossConst * (l : ℝ) ^ 6 * kinetic .d2 (thicken .d2 ((104 * l : ℕ) : ℝ) A) f := by
          unfold partLossConst; push_cast; ring
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  refine hsum_int.trans ?_
  calc
    (1 / (τ ^ 2 * (l : ℝ) ^ 4)) *
        (∑ x ∈ A, ∑ X : Finset (Sites .d2 L),
          if x ∈ X then
            ∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
              ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
                pairE p' q' (holeVec φ X)
          else 0)
      ≤ (1 / (τ ^ 2 * (l : ℝ) ^ 4)) *
          (partLossConst * (l : ℝ) ^ 6 * kinetic .d2 (thicken .d2 ((104 * l : ℕ) : ℝ) A) f) :=
        mul_le_mul_of_nonneg_left hsum_all (by positivity)
    _ = (partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 *
          (R ^ 2 * kinetic .d2 (thicken .d2 ((104 * l : ℕ) : ℝ) A) f) := by
        field_simp [hτ.ne', hl0.ne', hR.ne']

theorem partSingleMean2D_traceLoss_le {q M : ℕ} (D : Grid .d2 L q)
    {J b w τ R : ℝ} {u : Sites .d2 L → Kind} {f : Wave .d2 L}
    (hf : D.allowed J b M u f) (hp : CellParams L p l)
    (h2l : 2 * l ≤ q) (hL_big : 100 * l + 6 < L) (hτ : 0 < τ) (hR : 0 < R)
    (hscale : 21 * w * R + ((104 * l : ℕ) : ℝ) ≤ q)
    {a : Sites .d2 L} (ha : a ∈ corners .d2 L q) :
    let Z := Outside.nonVoidZone .d2 L q u
    partSingleMean2D p l f (fun P ω =>
      (partRawPair P (waveToComplex f) ω).localTrace
        (Outside.lossRegion .d2 L q R w a \ partNoReadRegion τ P Z ω)) ≤
      (partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 * Absorb.cubeKinetic .d2 R q f a := by
  intro Z
  have hfive : thicken .d2 ((104 * l : ℕ) : ℝ) (Outside.lossRegion .d2 L q R w a) ⊆
      Absorb.fiveCube .d2 L q a :=
    (Crude.thicken_thicken_subset _).trans
      (Outside.thicken_subset_five D ha (by linarith))
  unfold partSingleMean2D
  refine le_trans (b := (uniformLaw (PartDraw .d2 L p l)).mean fun _ =>
      (partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 * Absorb.cubeKinetic .d2 R q f a)
    ?_ ((uniformLaw (PartDraw .d2 L p l)).mean_const _).le
  refine (uniformLaw (PartDraw .d2 L p l)).mean_le fun P _ => ?_
  refine (part_local_traceLoss_le D hf hp h2l hL_big hτ hR P
    (Outside.lossRegion .d2 L q R w a)).trans ?_
  have hkin : kinetic .d2 (thicken .d2 ((104 * l : ℕ) : ℝ) (Outside.lossRegion .d2 L q R w a)) f ≤
      kinetic .d2 (Absorb.fiveCube .d2 L q a) f :=
    Crude.kinetic_mono hfive f
  have hpl := partLossConst_pos
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hkin (sq_nonneg R)) (by positivity)

end PartDrawEq74

/-! ### Part 4: Two-size 50/50 Carathéodory sample extraction (`finite_twoSize_law`) -/

section TwoSizeSample

variable {L p p₁ l l₁ : ℕ} [NeZero L] [NeZero p] [NeZero p₁]

private def decodeOutcome :
    (PartDraw .d2 L p l × (CellIndex .d2 p → Label (Sites .d2 L))) ⊕
      (PartDraw .d2 L p₁ l₁ × (CellIndex .d2 p₁ → Label (Sites .d2 L))) →
      TwoSizeOutcome L p p₁ l l₁
  | .inl (P, ω) => .small P ω
  | .inr (P₁, ω₁) => .large P₁ ω₁

/-- Finite Carathéodory sample for the 50/50 two-size `PartDraw` no-reading experiment,
exact on any finite family `F` of observables that are integrable on both branches. -/
theorem finite_twoSize_law {ι : Type} [Fintype ι] {f : Wave .d2 L} (hf : nsq f = 1)
    (F : ι → NoReadObservable2D L p p₁ l l₁)
    (hsmall : ∀ j P, Integrable (fun ω =>
      partSpinLabelWeight P (waveToComplex f) ω * F j (.small P ω))
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)))
    (hlarge : ∀ j P₁, Integrable (fun ω₁ =>
      partSpinLabelWeight P₁ (waveToComplex f) ω₁ * F j (.large P₁ ω₁))
      (allMeasure (Sites .d2 L) (CellIndex .d2 p₁))) :
    ∃ (n : ℕ) (ν : Law (Fin n)) (o : Fin n → TwoSizeOutcome L p p₁ l l₁),
      (∀ i, 0 < outcomeWeight (waveToComplex f) (o i)) ∧
      ∀ j, ν.mean (fun i => F j (o i)) = noReadLabelMean2D p p₁ l l₁ f (F j) := by
  classical
  let A₁ := PartDraw .d2 L p l
  let B₁ := CellIndex .d2 p → Label (Sites .d2 L)
  let A₂ := PartDraw .d2 L p₁ l₁
  let B₂ := CellIndex .d2 p₁ → Label (Sites .d2 L)
  let _ : MeasurableSpace A₁ := ⊤
  let _ : MeasurableSpace A₂ := ⊤
  have : MeasurableSingletonClass A₁ := ⟨fun _ => trivial⟩
  have : MeasurableSingletonClass A₂ := ⟨fun _ => trivial⟩
  let ρ₁ := allMeasure (Sites .d2 L) (CellIndex .d2 p)
  let ρ₂ := allMeasure (Sites .d2 L) (CellIndex .d2 p₁)
  have : IsFiniteMeasure ρ₁ := isFiniteMeasure_allMeasure_part L p
  have : IsFiniteMeasure ρ₂ := isFiniteMeasure_allMeasure_part L p₁
  let μ₁ : Measure (A₁ × B₁) := Measure.count.prod ρ₁
  let μ₂ : Measure (A₂ × B₂) := Measure.count.prod ρ₂
  let μ : Measure ((A₁ × B₁) ⊕ (A₂ × B₂)) := μ₁.map Sum.inl + μ₂.map Sum.inr
  let w₁ : A₁ × B₁ → ℝ := fun t =>
    (1 / 2 : ℝ) * (uniformLaw A₁).weight t.1 * partSpinLabelWeight t.1 (waveToComplex f) t.2
  let w₂ : A₂ × B₂ → ℝ := fun t =>
    (1 / 2 : ℝ) * (uniformLaw A₂).weight t.1 * partSpinLabelWeight t.1 (waveToComplex f) t.2
  let w : (A₁ × B₁) ⊕ (A₂ × B₂) → ℝ := Sum.elim w₁ w₂
  have hm₁ : Measurable w₁ := measurable_from_prod_countable_right fun P =>
    show Measurable fun ω => ((1 / 2 : ℝ) * (uniformLaw A₁).weight P) *
        partSpinLabelWeight P (waveToComplex f) ω from
      measurable_const.mul (measurable_partSpinLabelWeight P (waveToComplex f))
  have hm₂ : Measurable w₂ := measurable_from_prod_countable_right fun P₁ =>
    show Measurable fun ω₁ => ((1 / 2 : ℝ) * (uniformLaw A₂).weight P₁) *
        partSpinLabelWeight P₁ (waveToComplex f) ω₁ from
      measurable_const.mul (measurable_partSpinLabelWeight P₁ (waveToComplex f))
  have hm : Measurable w := Measurable.sumElim hm₁ hm₂
  have hn : ∀ z, 0 ≤ w z := by
    rintro (⟨P, ω⟩ | ⟨P₁, ω₁⟩)
    · exact mul_nonneg (mul_nonneg (by positivity) ((uniformLaw A₁).nonnegative P))
        (partSpinLabelWeight_nonneg P (waveToComplex f) ω)
    · exact mul_nonneg (mul_nonneg (by positivity) ((uniformLaw A₂).nonnegative P₁))
        (partSpinLabelWeight_nonneg P₁ (waveToComplex f) ω₁)
  have hinl : MeasurableEmbedding (Sum.inl : A₁ × B₁ → (A₁ × B₁) ⊕ (A₂ × B₂)) :=
    ⟨Sum.inl_injective, measurable_inl, fun _ hs => measurableSet_inl_image.mpr hs⟩
  have hinr : MeasurableEmbedding (Sum.inr : A₂ × B₂ → (A₁ × B₁) ⊕ (A₂ × B₂)) :=
    ⟨Sum.inr_injective, measurable_inr, fun _ hs => measurableSet_inr_image.mpr hs⟩
  have hint_sum : ∀ (h : (A₁ × B₁) ⊕ (A₂ × B₂) → ℝ),
      Integrable (h ∘ Sum.inl) μ₁ → Integrable (h ∘ Sum.inr) μ₂ →
      Integrable h μ ∧ (∫ z, h z ∂μ) = (∫ t, h (.inl t) ∂μ₁) + (∫ t, h (.inr t) ∂μ₂) := by
    intro h h₁ h₂
    have hi₁ : Integrable h (μ₁.map Sum.inl) := hinl.integrable_map_iff.mpr h₁
    have hi₂ : Integrable h (μ₂.map Sum.inr) := hinr.integrable_map_iff.mpr h₂
    refine ⟨integrable_add_measure.mpr ⟨hi₁, hi₂⟩, ?_⟩
    rw [integral_add_measure hi₁ hi₂, hinl.integral_map, hinr.integral_map]
  have hw₁_int : Integrable w₁ μ₁ :=
    JointState.integrable_read_prod fun P =>
      show Integrable (fun ω => ((1 / 2 : ℝ) * (uniformLaw A₁).weight P) *
          partSpinLabelWeight P (waveToComplex f) ω) ρ₁ from
        ((integral_partSpinLabelWeight P (waveToComplex f)).1).const_mul _
  have hw₂_int : Integrable w₂ μ₂ :=
    JointState.integrable_read_prod fun P₁ =>
      show Integrable (fun ω₁ => ((1 / 2 : ℝ) * (uniformLaw A₂).weight P₁) *
          partSpinLabelWeight P₁ (waveToComplex f) ω₁) ρ₂ from
        ((integral_partSpinLabelWeight P₁ (waveToComplex f)).1).const_mul _
  obtain ⟨hw, hw_int_eq⟩ := hint_sum w hw₁_int hw₂_int
  have hmass : (∫ z, w z ∂μ) = 1 := by
    rw [hw_int_eq]
    have h1 : (∫ t, w₁ t ∂μ₁) = (1 / 2 : ℝ) * nsq f := by
      unfold μ₁
      rw [integral_prod _ hw₁_int, integral_count]
      have h1_each : ∀ P : A₁, (∫ ω, w₁ (P, ω) ∂ρ₁) =
          (1 / 2 : ℝ) * (uniformLaw A₁).weight P * nsq f := fun P => by
        dsimp only [w₁, ρ₁]
        rw [integral_const_mul, (integral_partSpinLabelWeight P (waveToComplex f)).2,
          nsq_waveToComplex]
      rw [Finset.sum_congr rfl fun P _ => h1_each P]
      have hsum : ∑ P : A₁, (1 / 2 : ℝ) * (uniformLaw A₁).weight P * nsq f =
          (1 / 2 : ℝ) * (∑ P : A₁, (uniformLaw A₁).weight P) * nsq f := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hsum, (uniformLaw A₁).total, mul_one]
    have h2 : (∫ t, w₂ t ∂μ₂) = (1 / 2 : ℝ) * nsq f := by
      unfold μ₂
      rw [integral_prod _ hw₂_int, integral_count]
      have h2_each : ∀ P₁ : A₂, (∫ ω₁, w₂ (P₁, ω₁) ∂ρ₂) =
          (1 / 2 : ℝ) * (uniformLaw A₂).weight P₁ * nsq f := fun P₁ => by
        dsimp only [w₂, ρ₂]
        rw [integral_const_mul, (integral_partSpinLabelWeight P₁ (waveToComplex f)).2,
          nsq_waveToComplex]
      rw [Finset.sum_congr rfl fun P₁ _ => h2_each P₁]
      have hsum : ∑ P₁ : A₂, (1 / 2 : ℝ) * (uniformLaw A₂).weight P₁ * nsq f =
          (1 / 2 : ℝ) * (∑ P₁ : A₂, (uniformLaw A₂).weight P₁) * nsq f := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hsum, (uniformLaw A₂).total, mul_one]
    change (∫ t, w₁ t ∂μ₁) + (∫ t, w₂ t ∂μ₂) = 1
    rw [h1, h2, hf]; ring
  let G : ι → (A₁ × B₁) ⊕ (A₂ × B₂) → ℝ := fun j z => F j (decodeOutcome z)
  have hG_branch : ∀ j,
      Integrable (fun t => w₁ t * F j (.small t.1 t.2)) μ₁ ∧
      Integrable (fun t => w₂ t * F j (.large t.1 t.2)) μ₂ := by
    intro j
    refine ⟨JointState.integrable_read_prod fun P => ?_,
      JointState.integrable_read_prod fun P₁ => ?_⟩
    · exact ((hsmall j P).const_mul ((1 / 2 : ℝ) * (uniformLaw A₁).weight P)).congr
        (Filter.Eventually.of_forall fun ω => by dsimp only [w₁]; ring)
    · exact ((hlarge j P₁).const_mul ((1 / 2 : ℝ) * (uniformLaw A₂).weight P₁)).congr
        (Filter.Eventually.of_forall fun ω₁ => by dsimp only [w₂]; ring)
  have hG : ∀ j, Integrable (fun z => w z * G j z) μ := fun j =>
    (hint_sum (fun z => w z * G j z) (hG_branch j).1 (hG_branch j).2).1
  obtain ⟨n, ν, x, hx, he⟩ := Moments.weighted_law hm hn hw hmass G hG
  refine ⟨n, ν, fun i => decodeOutcome (x i), ?_, ?_⟩
  · intro i
    dsimp only
    have hxi := hx i
    cases hx_eq : x i with
    | inl t =>
      rw [hx_eq] at hxi
      dsimp only [w, Sum.elim, w₁, decodeOutcome, outcomeWeight] at hxi ⊢
      exact pos_of_mul_pos_right hxi (mul_nonneg (by norm_num) ((uniformLaw A₁).nonnegative t.1))
    | inr t =>
      rw [hx_eq] at hxi
      dsimp only [w, Sum.elim, w₂, decodeOutcome, outcomeWeight] at hxi ⊢
      exact pos_of_mul_pos_right hxi (mul_nonneg (by norm_num) ((uniformLaw A₂).nonnegative t.1))
  · intro j
    refine (he j).trans ?_
    rw [(hint_sum (fun z => w z * G j z) (hG_branch j).1 (hG_branch j).2).2]
    have h1 : (∫ t, w₁ t * F j (.small t.1 t.2) ∂μ₁) =
        (1 / 2 : ℝ) * partSingleMean2D p l f (fun P ω => F j (.small P ω)) := by
      unfold μ₁
      rw [integral_prod _ (hG_branch j).1, integral_count]
      dsimp only [w₁, ρ₁]
      simp_rw [mul_assoc, integral_const_mul, ← Finset.mul_sum]
      rfl
    have h2 : (∫ t, w₂ t * F j (.large t.1 t.2) ∂μ₂) =
        (1 / 2 : ℝ) * partSingleMean2D p₁ l₁ f (fun P₁ ω₁ => F j (.large P₁ ω₁)) := by
      unfold μ₂
      rw [integral_prod _ (hG_branch j).2, integral_count]
      dsimp only [w₂, ρ₂]
      simp_rw [mul_assoc, integral_const_mul, ← Finset.mul_sum]
      rfl
    change (∫ t, w₁ t * F j (.small t.1 t.2) ∂μ₁) +
        (∫ t, w₂ t * F j (.large t.1 t.2) ∂μ₂) = _
    rw [h1, h2]
    rfl

end TwoSizeSample

/-! ### Part 5: Discharging `Statements2D.NoReadSpinLaw2D c₀` -/

private lemma smallCellSide2D_div_R_tendsto_zero :
    Tendsto (fun R : ℝ => (smallCellSide2D R : ℝ) / R) atTop (𝓝 0) := by
  have hle : ∀ᶠ R : ℝ in atTop,
      0 ≤ (smallCellSide2D R : ℝ) / R ∧ (smallCellSide2D R : ℝ) / R ≤ 2 / Exterior.root R := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), Exterior.root_grows.eventually_ge_atTop 1]
      with R hR hrt
    have hR0 : 0 < R := by linarith
    have hrt0 : 0 < Exterior.root R := by linarith
    refine ⟨by positivity, ?_⟩
    unfold smallCellSide2D Exterior.side
    rw [div_le_div_iff₀ hR0 hrt0]
    have hcb := Exterior.ceil_bounds hrt 9
    have hpow : Exterior.root R ^ 20 = R := Exterior.root_pow hR0.le
    have h10_le : Exterior.root R ^ 10 ≤ Exterior.root R ^ 20 :=
      pow_le_pow_right₀ hrt (by norm_num)
    calc (⌈Exterior.root R ^ 9⌉₊ : ℝ) * Exterior.root R
        ≤ (2 * Exterior.root R ^ 9) * Exterior.root R :=
          mul_le_mul_of_nonneg_right hcb.2 hrt0.le
      _ = 2 * Exterior.root R ^ 10 := by ring
      _ ≤ 2 * Exterior.root R ^ 20 := by linarith
      _ = 2 * R := by rw [hpow]
  have htop : Tendsto (fun R : ℝ => 2 / Exterior.root R) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp Exterior.root_grows)
  exact squeeze_zero' (hle.mono fun _ h => h.1) (hle.mono fun _ h => h.2) htop

private lemma largeCellSide2D_div_R_tendsto_zero {c₀ w : ℝ} (hc₀ : 0 < c₀) (hw : 0 < w) :
    Tendsto (fun R : ℝ => (largeCellSide2D R c₀ w : ℝ) / R) atTop (𝓝 0) := by
  have hle : ∀ᶠ R : ℝ in atTop,
      0 ≤ (largeCellSide2D R c₀ w : ℝ) / R ∧
      (largeCellSide2D R c₀ w : ℝ) / R ≤ 40 * Real.sqrt (w / c₀) * (Real.sqrt R)⁻¹ := by
    filter_upwards [eventually_ge_atTop (max 1 (c₀ / w))] with R hR
    have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
    have hR0 : 0 < R := by linarith
    have hcw : c₀ / w ≤ R := (le_max_right _ _).trans hR
    have hge1 : 1 ≤ w * R / c₀ := by
      have h1 := (div_le_iff₀ hw).mp hcw
      rw [one_le_div hc₀]; linarith
    have hsq1 : 1 ≤ Real.sqrt (w * R / c₀) := Real.one_le_sqrt.mpr hge1
    refine ⟨by positivity, ?_⟩
    unfold largeCellSide2D
    push_cast
    have hc : (⌈Real.sqrt (w * R / c₀)⌉₊ : ℝ) ≤ 2 * Real.sqrt (w * R / c₀) := by
      have hlt : (⌈Real.sqrt (w * R / c₀)⌉₊ : ℝ) < Real.sqrt (w * R / c₀) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
    have hsplit : Real.sqrt (w * R / c₀) = Real.sqrt (w / c₀) * Real.sqrt R := by
      rw [show w * R / c₀ = (w / c₀) * R by ring, Real.sqrt_mul (by positivity)]
    have hRsq : R = Real.sqrt R * Real.sqrt R := (Real.mul_self_sqrt hR0.le).symm
    have hsqR0 : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR0
    calc (20 : ℝ) * (⌈Real.sqrt (w * R / c₀)⌉₊ : ℝ) / R
        ≤ 20 * (2 * Real.sqrt (w * R / c₀)) / R := by gcongr
      _ = 40 * Real.sqrt (w / c₀) * (Real.sqrt R)⁻¹ := by
          have h1 : 20 * (2 * (Real.sqrt (w / c₀) * Real.sqrt R)) / (Real.sqrt R * Real.sqrt R) =
              40 * Real.sqrt (w / c₀) * (Real.sqrt R)⁻¹ := by
            field_simp [hsqR0.ne']; ring
          rw [hsplit]
          calc 20 * (2 * (Real.sqrt (w / c₀) * Real.sqrt R)) / R
              = 20 * (2 * (Real.sqrt (w / c₀) * Real.sqrt R)) / (Real.sqrt R * Real.sqrt R) := by
                congr 1
            _ = 40 * Real.sqrt (w / c₀) * (Real.sqrt R)⁻¹ := h1
  have hsqrt_top : Tendsto Real.sqrt atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨max 0 b ^ 2, fun x hx => ?_⟩
    exact (le_max_right 0 b).trans (by
      rw [← Real.sqrt_sq (le_max_left 0 b)]
      exact Real.sqrt_le_sqrt hx)
  have htop : Tendsto (fun R : ℝ => 40 * Real.sqrt (w / c₀) * (Real.sqrt R)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 40 * Real.sqrt (w / c₀))).mul
      (tendsto_inv_atTop_zero.comp hsqrt_top)
  exact squeeze_zero' (hle.mono fun _ h => h.1) (hle.mono fun _ h => h.2) htop

/-- **Proof of `SquareTJ.Statements2D.NoReadSpinLaw2D c₀`**:
for every `c₀ > 0`, the literal `[J] §8.1` 50/50 two-size no-reading `PartDraw` spin-label
experiment produces a finite Carathéodory sample `X : NoReadSample2D p p₁ l l₁ Z g` exact on all
seven cube observables (`X.Cubes`) AND on all exterior reduction costs (`X.ExactCosts`),
satisfying `Absorb.SpinLabelLaw` with `C_β = 2` and `β = betaNoRead2D` — with ZERO `N_read`
dependence! -/
theorem noReadSpinLaw2D {c₀ : ℝ} (hc₀ : 0 < c₀) : NoReadSpinLaw2D c₀ := by
  intro C₂ hC₂ b hb hb8 w hw η hη M hM S hS τ δ δ_out δ_β hτ hδ hδ_half hδ_out hδ_β
  have hw0 : 0 < w := by linarith
  have h2η : 0 < 2 * η := by positivity
  have hρ_pos : 0 < rhoStarConst .d2 := Sec1.rhoStarConst_pos .d2
  have hpl_pos : 0 < partLossConst := partLossConst_pos
  have hCbad1 : 1 ≤ Outside.cellBadConst .d2 w (2 * η) :=
    Outside.one_le_cellBadConst .d2 hw0.le h2η
  have hCbad_pos : 0 < Outside.cellBadConst .d2 w (2 * η) := by linarith
  have hS_pos : 0 < S := by linarith
  -- Target smallness thresholds for `l / R` and `l₁ / R`
  let ε₁ : ℝ := Real.sqrt (rhoStarConst .d2 * δ_out / ((partLossConst / τ ^ 2) * C₂))
  let ε₂ : ℝ := Real.sqrt (δ_β / (2 * (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) *
    ((partLossConst / τ ^ 2) * C₂ * S ^ 2)))
  let ε : ℝ := min (min ε₁ ε₂) 1
  have hε₁_pos : 0 < ε₁ := Real.sqrt_pos.mpr (by positivity)
  have hε₂_pos : 0 < ε₂ := Real.sqrt_pos.mpr (by positivity)
  have hε_pos : 0 < ε := lt_min (lt_min hε₁_pos hε₂_pos) zero_lt_one
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    smallCellSide2D_div_R_tendsto_zero.eventually (gt_mem_nhds hε_pos),
    (largeCellSide2D_div_R_tendsto_zero hc₀ hw0).eventually (gt_mem_nhds hε_pos)]
    with R hR1 hsmall_lt hlarge_lt
  intro l l₁ J hJ hRJ q hq2 hq_mem hgeo W μ
  have hR0 : 0 < R := by linarith
  have hwR1 : 1 ≤ w * R := by nlinarith
  have h1000 : 1000 * w ≤ (q : ℝ) / R := hq_mem.1
  have hqS : (q : ℝ) / R ≤ S := hq_mem.2
  have hq_ge : 1000 * w * R ≤ (q : ℝ) := (le_div_iff₀ hR0).mp h1000
  have hl_R : (l : ℝ) / R ≤ ε := hsmall_lt.le
  have hl₁_R : (l₁ : ℝ) / R ≤ ε := hlarge_lt.le
  have hl_le_R : (l : ℝ) ≤ R := by
    have := hl_R.trans (min_le_right _ _)
    exact (div_le_one hR0).mp this
  have hl₁_le_R : (l₁ : ℝ) ≤ R := by
    have := hl₁_R.trans (min_le_right _ _)
    exact (div_le_one hR0).mp this
  have hscale_l : 21 * w * R + ((104 * l : ℕ) : ℝ) ≤ q := by
    push_cast; nlinarith
  have hscale_l₁ : 21 * w * R + ((104 * l₁ : ℕ) : ℝ) ≤ q := by
    push_cast; nlinarith
  have h2lq : 2 * l ≤ q := by have := hgeo.fine_small; omega
  have h2l₁q : 2 * l₁ ≤ q := by have := hgeo.fine_large; omega
  filter_upwards [eventually_ge_atTop (max (100 * l + 7) (100 * l₁ + 7))] with L hL_ge
  intro _ _ D K _ _ p p₁ _ _ hp hp₁ u g hg hunit
  have hL_l : 100 * l + 6 < L := by have := (le_max_left _ _).trans hL_ge; omega
  have hL_l₁ : 100 * l₁ + 6 < L := by have := (le_max_right _ _).trans hL_ge; omega
  let Z := Outside.nonVoidZone .d2 L q u
  -- Build the combined observable family on `(Sites .d2 L × Fin 7) ⊕ (Region .d2 L × Region .d2 L)`
  let G : (Sites .d2 L × Fin 7) ⊕ (Region .d2 L × Region .d2 L) → NoReadObservable2D L p p₁ l l₁ :=
    Sum.elim (fun t => noReadCubeObs2D p p₁ l l₁ D K τ η Z g t.1 t.2)
      (fun Y => reductionCostObs2D W q R μ δ τ Z g Y)
  have hG_small : ∀ j P, Integrable (fun ω =>
      partSpinLabelWeight P (waveToComplex g) ω * G j (.small P ω))
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := by
    rintro (⟨a, k⟩ | Y) P
    · have hi := integrable_part_cube_branch D K hR0 τ η Z g a P
      fin_cases k
      · exact hi.1
      · exact hi.2.1
      · exact hi.2.2.1
      · exact hi.2.2.2.1
      · exact hi.2.2.2.2.1
      · exact hi.2.2.2.2.2.1
      · exact hi.2.2.2.2.2.2
    · exact integrable_part_reductionCost W q R μ δ τ Z g Y P
  have hG_large : ∀ j P₁, Integrable (fun ω₁ =>
      partSpinLabelWeight P₁ (waveToComplex g) ω₁ * G j (.large P₁ ω₁))
      (allMeasure (Sites .d2 L) (CellIndex .d2 p₁)) := by
    rintro (⟨a, k⟩ | Y) P₁
    · have hi := integrable_part_cube_branch D K hR0 τ η Z g a P₁
      fin_cases k
      · exact hi.1
      · exact hi.2.1
      · exact hi.2.2.1
      · exact hi.2.2.2.1
      · exact hi.2.2.2.2.1
      · exact hi.2.2.2.2.2.1
      · exact hi.2.2.2.2.2.2
    · exact integrable_part_reductionCost W q R μ δ τ Z g Y P₁
  obtain ⟨n, ν, o, hpos, hex⟩ := finite_twoSize_law (p := p) (p₁ := p₁) (l := l) (l₁ := l₁)
    hunit G hG_small hG_large
  let X : NoReadSample2D p p₁ l l₁ Z g := ⟨n, ν, o, hpos⟩
  have hCubes : X.Cubes D K τ η := fun a k => hex (.inl (a, k))
  have hExact : X.ExactCosts W q R μ δ τ := fun Y => hex (.inr Y)
  -- Helper bound for the 50/50 trace-loss expectation on cubes below the hot threshold
  let coeff : ℝ := (partLossConst / τ ^ 2) * ε ^ 2 * C₂
  have hcoeff_out : coeff ≤ rhoStarConst .d2 * δ_out := by
    have hε_le : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hsq : ε ^ 2 ≤ ε₁ ^ 2 := pow_le_pow_left₀ hε_pos.le hε_le 2
    have hε₁_sq : ε₁ ^ 2 = rhoStarConst .d2 * δ_out / ((partLossConst / τ ^ 2) * C₂) :=
      Real.sq_sqrt (by positivity)
    calc coeff = ((partLossConst / τ ^ 2) * C₂) * ε ^ 2 := by dsimp only [coeff]; ring
      _ ≤ ((partLossConst / τ ^ 2) * C₂) * ε₁ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = rhoStarConst .d2 * δ_out := by
          rw [hε₁_sq]; field_simp [(show (partLossConst / τ ^ 2) * C₂ ≠ 0 by positivity)]
  have hcoeff_bad : 2 * (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) *
      (coeff * ((q : ℝ) / R) ^ Dim.d2.toNat) ≤ δ_β := by
    have hε_le : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hsq : ε ^ 2 ≤ ε₂ ^ 2 := pow_le_pow_left₀ hε_pos.le hε_le 2
    have hε₂_sq : ε₂ ^ 2 =
        δ_β / (2 * (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) *
          ((partLossConst / τ ^ 2) * C₂ * S ^ 2)) := Real.sq_sqrt (by positivity)
    have hq_sq : ((q : ℝ) / R) ^ Dim.d2.toNat ≤ S ^ 2 := by
      change ((q : ℝ) / R) ^ 2 ≤ S ^ 2
      exact pow_le_pow_left₀ (by positivity) hqS 2
    have hA_pos : 0 < 2 * (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) *
        ((partLossConst / τ ^ 2) * C₂ * S ^ 2) := by positivity
    calc 2 * (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) *
          (coeff * ((q : ℝ) / R) ^ Dim.d2.toNat)
        ≤ 2 * (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) *
            (coeff * S ^ 2) := by gcongr
      _ = (2 * (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) *
            ((partLossConst / τ ^ 2) * C₂ * S ^ 2)) * ε ^ 2 := by dsimp only [coeff]; ring
      _ ≤ (2 * (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) *
            ((partLossConst / τ ^ 2) * C₂ * S ^ 2)) * ε₂ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hA_pos.le
      _ = δ_β := by rw [hε₂_sq]; field_simp [hA_pos.ne']
  have hloss_bound : ∀ a ∈ corners .d2 L q,
      Absorb.cubeKinetic .d2 R q g a ≤ C₂ * ((q : ℝ) / R) ^ Dim.d2.toNat * nsq g →
      X.avg (noReadCubeObs2D p p₁ l l₁ D K τ η Z g a 1) ≤
        coeff * ((q : ℝ) / R) ^ Dim.d2.toNat := by
    intro a ha hk
    rw [hCubes a 1]
    have hnsq_eq : nsq g = 1 := hunit
    have hk' : Absorb.cubeKinetic .d2 R q g a ≤ C₂ * ((q : ℝ) / R) ^ Dim.d2.toNat := by
      have h1 : C₂ * ((q : ℝ) / R) ^ Dim.d2.toNat * nsq g = C₂ * ((q : ℝ) / R) ^ Dim.d2.toNat := by
        rw [hnsq_eq, mul_one]
      exact hk.trans_eq h1
    unfold noReadLabelMean2D noReadCubeObs2D
    dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    have hsm := partSingleMean2D_traceLoss_le D hg hp h2lq hL_l hτ hR0 hscale_l ha
    have hlg := partSingleMean2D_traceLoss_le D hg hp₁ h2l₁q hL_l₁ hτ hR0 hscale_l₁ ha
    have hsq_l : ((l : ℝ) / R) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (by positivity) hl_R 2
    have hsq_l₁ : ((l₁ : ℝ) / R) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (by positivity) hl₁_R 2
    have hkin_nn := Absorb.cubeKinetic_nonneg R q g a
    have hsm' : partSingleMean2D p l g (fun P ω =>
        (partRawPair P (waveToComplex g) ω).localTrace
          (Outside.lossRegion .d2 L q R w a \ partNoReadRegion τ P Z ω)) ≤
        coeff * ((q : ℝ) / R) ^ Dim.d2.toNat := by
      refine hsm.trans ?_
      calc (partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 * Absorb.cubeKinetic .d2 R q g a
          ≤ (partLossConst / τ ^ 2) * ε ^ 2 * (C₂ * ((q : ℝ) / R) ^ Dim.d2.toNat) := by
            gcongr
        _ = coeff * ((q : ℝ) / R) ^ Dim.d2.toNat := by dsimp only [coeff]; ring
    have hlg' : partSingleMean2D p₁ l₁ g (fun P₁ ω₁ =>
        (partRawPair P₁ (waveToComplex g) ω₁).localTrace
          (Outside.lossRegion .d2 L q R w a \ partNoReadRegion τ P₁ Z ω₁)) ≤
        coeff * ((q : ℝ) / R) ^ Dim.d2.toNat := by
      refine hlg.trans ?_
      calc (partLossConst / τ ^ 2) * ((l₁ : ℝ) / R) ^ 2 * Absorb.cubeKinetic .d2 R q g a
          ≤ (partLossConst / τ ^ 2) * ε ^ 2 * (C₂ * ((q : ℝ) / R) ^ Dim.d2.toNat) := by
            gcongr
        _ = coeff * ((q : ℝ) / R) ^ Dim.d2.toNat := by dsimp only [coeff]; ring
    change (1 / 2 : ℝ) * partSingleMean2D p l g (fun P ω =>
          (partRawPair P (waveToComplex g) ω).localTrace
            (Outside.lossRegion .d2 L q R w a \ partNoReadRegion τ P Z ω)) +
        (1 / 2 : ℝ) * partSingleMean2D p₁ l₁ g (fun P₁ ω₁ =>
          (partRawPair P₁ (waveToComplex g) ω₁).localTrace
            (Outside.lossRegion .d2 L q R w a \ partNoReadRegion τ P₁ Z ω₁)) ≤ _
    linarith [hsm', hlg']
  refine ⟨X, hCubes, hExact, ?_⟩
  refine ⟨fun a => betaNoRead2D_nonneg p l q K τ η Z g a, ?_, ?_, ?_, ?_, ?_⟩
  · -- `raw_fits`
    intro i _ a ha
    rw [hRJ]
    have hpi := X.positive i
    cases ho : X.outcome i with
    | small P ω =>
      rw [ho] at hpi
      simpa [NoReadSample2D.raw, outcomeRawPair, ho] using
        partRawPair_fits_kind D hJ hg ha P hpi
    | large P₁ ω₁ =>
      rw [ho] at hpi
      simpa [NoReadSample2D.raw, outcomeRawPair, ho] using
        partRawPair_fits_kind D hJ hg ha P₁ hpi
  · -- `mean_occ_le`
    intro a ha
    have h0 := hCubes a 0
    refine le_of_eq (h0.trans ?_).symm
    change noReadLabelMean2D p p₁ l l₁ g
      (fun o => Absorb.cubeOcc (outcomeRawPair (waveToComplex g) o) D R a) = _
    rw [hRJ]
    unfold noReadLabelMean2D
    simp only [outcomeRawPair]
    rw [partSingleMean2D_cubeOcc D J ha g, partSingleMean2D_cubeOcc D J ha g]
    ring
  · -- `trunc_le_raw`
    intro i _ a ha
    cases ho : X.outcome i with
    | small P ω =>
      simpa [NoReadSample2D.raw, NoReadSample2D.cut, outcomeRawPair, outcomeTruncPair, ho] using
        part_cubeOcc_mask D hR0 ha P (partNoReadRegion τ P Z ω) (waveToComplex g) ω
    | large P₁ ω₁ =>
      simpa [NoReadSample2D.raw, NoReadSample2D.cut, outcomeRawPair, outcomeTruncPair, ho] using
        part_cubeOcc_mask D hR0 ha P₁ (partNoReadRegion τ P₁ Z ω₁) (waveToComplex g) ω₁
  · -- `outside_le`
    intro a ha hk
    have hc := (Finset.mem_filter.mp ha).1
    apply le_of_mul_le_mul_left _ (Outside.cube_mass_pos D hR0)
    rw [← Law.mean_scale]
    have hout : coeff * ((q : ℝ) / R) ^ Dim.d2.toNat ≤
        rhoStarConst .d2 * ((q : ℝ) / R) ^ Dim.d2.toNat * δ_out := by
      have := mul_le_mul_of_nonneg_right hcoeff_out (by positivity : 0 ≤ ((q : ℝ) / R) ^ Dim.d2.toNat)
      linarith
    refine le_trans ?_ ((hloss_bound a hc hk).trans hout)
    refine X.ν.mean_le fun i _ => ?_
    cases ho : X.outcome i with
    | small P ω =>
      simp only [NoReadSample2D.raw, NoReadSample2D.cut, outcomeRawPair, outcomeTruncPair,
        outcomeRegion, noReadCubeObs2D, Matrix.cons_val_one, Matrix.cons_val_zero, ho]
      convert part_cubeOcc_loss_le D hR0 hw0 hc P (partNoReadRegion τ P Z ω) (waveToComplex g) ω
    | large P₁ ω₁ =>
      simp only [NoReadSample2D.raw, NoReadSample2D.cut, outcomeRawPair, outcomeTruncPair,
        outcomeRegion, noReadCubeObs2D, Matrix.cons_val_one, Matrix.cons_val_zero, ho]
      convert part_cubeOcc_loss_le D hR0 hw0 hc P₁ (partNoReadRegion τ P₁ Z ω₁) (waveToComplex g) ω₁
  · -- `beta_le` (with `C_β = 2`, since `betaNoRead2D = small ≤ 2 * (½ small + ½ large)`)
    intro a ha hk
    have hc := (Finset.mem_filter.mp ha).1
    let c_ov := (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η)
    have hc_ov_nn : 0 ≤ c_ov := by positivity
    have h2_beta : betaNoRead2D p l q K τ η Z g a ≤
        2 * X.avg (noReadCubeObs2D p p₁ l l₁ D K τ η Z g a 2) := by
      rw [hCubes a 2]
      unfold noReadLabelMean2D noReadCubeObs2D
      dsimp only [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hlarge_nn : 0 ≤ betaNoRead2D p₁ l₁ q K τ η Z g a :=
        betaNoRead2D_nonneg p₁ l₁ q K τ η Z g a
      change betaNoRead2D p l q K τ η Z g a ≤
        2 * ((1 / 2 : ℝ) * betaNoRead2D p l q K τ η Z g a +
          (1 / 2 : ℝ) * betaNoRead2D p₁ l₁ q K τ η Z g a)
      linarith
    have hpt_avg : X.avg (noReadCubeObs2D p p₁ l l₁ D K τ η Z g a 2) ≤
        X.ν.mean (fun i => K.badCharge η (X.cut τ i) (enlarged .d2 L q a)) +
          c_ov * X.avg (noReadCubeObs2D p p₁ l l₁ D K τ η Z g a 1) := by
      unfold NoReadSample2D.avg
      rw [← Law.mean_scale, ← Law.mean_add]
      refine X.ν.mean_le fun i _ => ?_
      cases ho : X.outcome i with
      | small P ω =>
        have hu := part_untruncBadCharge_pointwise_le hR0 hw0 hwR1 h2η K P
          (partNoReadRegion τ P Z ω) (enlarged .d2 L q a) (waveToComplex g) ω
        dsimp only at hu
        rw [show 2 * η / 2 = η by ring] at hu
        simp only [NoReadSample2D.cut, outcomeRawPair, outcomeTruncPair, outcomeRegion,
          noReadCubeObs2D, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero,
          Matrix.head_cons, Matrix.tail_cons, Outside.lossRegion, c_ov, ho]
        convert hu
      | large P₁ ω₁ =>
        have hu := part_untruncBadCharge_pointwise_le hR0 hw0 hwR1 h2η K P₁
          (partNoReadRegion τ P₁ Z ω₁) (enlarged .d2 L q a) (waveToComplex g) ω₁
        dsimp only at hu
        rw [show 2 * η / 2 = η by ring] at hu
        simp only [NoReadSample2D.cut, outcomeRawPair, outcomeTruncPair, outcomeRegion,
          noReadCubeObs2D, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero,
          Matrix.head_cons, Matrix.tail_cons, Outside.lossRegion, c_ov, ho]
        convert hu
    have hloss_mul : 2 * (c_ov * X.avg (noReadCubeObs2D p p₁ l l₁ D K τ η Z g a 1)) ≤ δ_β := by
      have h1 := mul_le_mul_of_nonneg_left (hloss_bound a hc hk) hc_ov_nn
      have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
      refine h2.trans ?_
      dsimp only [c_ov]
      linarith [hcoeff_bad]
    linarith [h2_beta, hpt_avg, hloss_mul]

end SquareTJ.NoReadLaw2D
