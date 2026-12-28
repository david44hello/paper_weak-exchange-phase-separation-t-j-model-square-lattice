-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.OutsideCells
public import WeakExchange.Collar
public import WeakExchange.PressureLimit
import Mathlib

/-!
# Cell-type transfer, trigonometric high-kinetic cutoffs, and random surface profiles

Develops the remaining physical constructions and mean estimates of Sections 4.3, 4.4, and 6:
* **Section 4.3 cell-type comparison and Equation (4.5)**: defines the untruncated `(Ω, η)` cell
  predicates (`untruncFull`, `untruncEmpty`, `untruncBad`, `untruncBadCharge`, `untruncEmptyVolume`)
  matching Part II Section 10.1, proves the pointwise bad-cell transfer inequality
  `1(K bad there)(1 + Tr_{B_K} Γ_σ) ≤ 1(K bad here at η/2)(1 + Tr_{B_K} Γ) + C_{η,w} Tr_{B_K \ Ω_σ} Γ_σ`,
  establishes Borel measurability and `allMeasure` integrability of the cell charges, and combines
  with `local_outside_lowExchange_le` (Eq. 4.4) to prove **Equation (4.5)**
  (`eq_4_5_badCharge_labelMean_le`) and **Lemma 4.5 in the mean**
  (`emptyVolume_near_full_labelMean` and `untruncEmptyVolume_near_full_labelMean`).
* **Sections 4.4 & 6 trigonometric high-kinetic cutoffs**: constructs `(hotPsi, hotPsiTilde)` as
  `cos θ, sin θ` of a `(π / q)`-Lipschitz angle `θ` built from `Whitney.torusDist`, proving
  partition of unity, `(π / q)`-Lipschitz bounds along every torus bond, support localization,
  and the exact kinetic lower bound `R² kinetic d U f ≤ weightedKinetic d R (hotPsiTilde q U) f`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace Outside

open Filter Topology MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.Plaquette
open HubbardFerro HubbardSurface HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

/-! ### Part 1: Section 4.3 cell-type comparison, Equation (4.5), and Lemma 4.5 in the mean -/

section CellTypesAndEq45

variable {d : Dim} {L q l N_read : ℕ} [NeZero L]

/-- Untruncated `(Ω, η)`-full cell predicate of Part II Section 10.1, testing `B \ Ω` against `η`
while comparing the untruncated kernel `p.Γ` to `Pair.ballKernel d L R χ` on `B`. -/
def untruncFull (R η : ℝ) (Ω : Region d L) (p : Pair d L) (B : Region d L) : Prop :=
  ((B \ Ω).card : ℝ) / R ^ d.toNat ≤ η ∧
    ∃ χ : Spinor, (∑ i, ‖χ i‖ ^ 2) = 1 ∧
      (∑ x ∈ B, ∑ j : Fin 3, (blochVec (p.χ x) j - blochVec χ j) ^ 2) / R ^ d.toNat ≤ η ∧
      Holes.matTraceNorm (Pair.block (d := d) B (p.Γ - Pair.ballKernel d L R χ)) ≤ η

/-- Untruncated `(Ω, η)`-empty cell predicate of Part II Section 10.1, testing `B ∩ Ω` and
`p.localTrace B` against `η`. -/
def untruncEmpty (R η : ℝ) (Ω : Region d L) (p : Pair d L) (B : Region d L) : Prop :=
  ((B ∩ Ω).card : ℝ) / R ^ d.toNat ≤ η ∧ p.localTrace B ≤ η

/-- Untruncated `(Ω, η)`-bad cell predicate of Part II Section 10.1. -/
def untruncBad (R η : ℝ) (Ω : Region d L) (p : Pair d L) (B : Region d L) : Prop :=
  ¬untruncFull R η Ω p B ∧ ¬untruncEmpty R η Ω p B

/-- Bad-cell charge `∑_{K ⊂ Y, K bad} (1 + Tr_{B_K} Γ_σ)` for the untruncated pair `(Γ_σ, Ω)`. -/
def untruncBadCharge {R w : ℝ} (K : Cells d L R w) (η : ℝ) (Ω : Region d L)
    (p : Pair d L) (Y : Region d L) : ℝ :=
  open Classical in
  ∑ a ∈ K.inside Y, if untruncBad R η Ω p (K.large a) then 1 + p.localTrace (K.large a) else 0

/-- Empty-cell rescaled volume `∑_{K ⊂ Y, K empty} vol(K)` for the untruncated pair `(Γ_σ, Ω)`. -/
def untruncEmptyVolume {R w : ℝ} (K : Cells d L R w) (η : ℝ) (Ω : Region d L)
    (p : Pair d L) (Y : Region d L) : ℝ :=
  open Classical in
  ∑ a ∈ K.inside Y, if untruncEmpty R η Ω p (K.large a) then vol d R (K.box a) else 0

lemma untruncFull_iff_full_of_Ω {R η : ℝ} {Ω : Region d L} {p : Pair d L}
    (hΩ : p.Ω = Ω) (B : Region d L) :
    untruncFull R η Ω p B ↔ p.full R η B := by
  unfold untruncFull Pair.full; rw [hΩ]

lemma untruncEmpty_iff_empty_of_Ω {R η : ℝ} {Ω : Region d L} {p : Pair d L}
    (hΩ : p.Ω = Ω) (B : Region d L) :
    untruncEmpty R η Ω p B ↔ p.empty R η B := by
  unfold untruncEmpty Pair.empty; rw [hΩ]

lemma untruncBad_iff_bad_of_Ω {R η : ℝ} {Ω : Region d L} {p : Pair d L}
    (hΩ : p.Ω = Ω) (B : Region d L) :
    untruncBad R η Ω p B ↔ p.bad R η B := by
  unfold untruncBad Pair.bad
  rw [untruncFull_iff_full_of_Ω hΩ, untruncEmpty_iff_empty_of_Ω hΩ]

lemma rawPair_localTrace_split (v : Sites d L) (Ω B : Region d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L)) :
    (rawPair d L l v φ ω).localTrace B =
      (truncPair d L l v Ω φ ω).localTrace B + (rawPair d L l v φ ω).localTrace (B \ Ω) := by
  let p_raw := rawPair d L l v φ ω
  let p_tr := truncPair d L l v Ω φ ω
  have hpt : ∀ x ∈ B,
      ∑ i : Fin 2, (p_raw.Γ (x, i) (x, i)).re =
        (∑ i : Fin 2, (p_tr.Γ (x, i) (x, i)).re) +
          if x ∉ Ω then ∑ i : Fin 2, (p_raw.Γ (x, i) (x, i)).re else 0 := by
    intro x _
    by_cases hx : x ∈ Ω
    · simp only [hx, not_true_eq_false, ↓reduceIte, add_zero]
      exact Finset.sum_congr rfl fun i _ => by simp [p_tr, p_raw, truncPair_Γ_apply, rawPair_Γ, hx]
    · simp only [hx, not_false_eq_true, ↓reduceIte]
      have h0 : ∑ i : Fin 2, (p_tr.Γ (x, i) (x, i)).re = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [p_tr, truncPair_Γ_apply, hx]
      rw [h0, zero_add]
  unfold Pair.localTrace
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x; simp [Finset.mem_sdiff]

/-- Truncating `rawPair` to `Ω` only decreases `localTrace`, so every `(Ω, η)`-empty cell of
`rawPair` is automatically `η`-empty for `truncPair` with zero error term. -/
theorem untruncEmptyVolume_le_emptyVolume {R w : ℝ} (hR : 0 ≤ R) (K : Cells d L R w) (η : ℝ)
    (v : Sites d L) (Ω : Region d L) (φ : TJConf (Sites d L) → ℂ)
    (ω : Sites d L → Label (Sites d L)) (Y : Region d L) :
    untruncEmptyVolume K η Ω (rawPair d L l v φ ω) Y ≤
      K.emptyVolume η (truncPair d L l v Ω φ ω) Y := by
  open Classical in
  refine Finset.sum_le_sum fun c _ => ?_
  by_cases he : untruncEmpty R η Ω (rawPair d L l v φ ω) (K.large c)
  · have hsp := rawPair_localTrace_split (l := l) v Ω (K.large c) φ ω
    have hnn : 0 ≤ (rawPair d L l v φ ω).localTrace (K.large c \ Ω) :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
        (Complex.nonneg_iff.mp ((rawPair d L l v φ ω).positive.diag_nonneg (i := (x, i)))).1
    have htr_emp : (truncPair d L l v Ω φ ω).empty R η (K.large c) := by
      refine ⟨?_, by linarith only [he.2, hsp, hnn]⟩
      rw [truncPair_Ω]
      exact he.1
    simp [he, htr_emp]
  · simp only [he, ↓reduceIte]
    split_ifs
    · unfold vol; exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg hR _)
    · exact le_rfl

open Classical in
/-- Rescaled volume bound `|K.large c| / R^d ≤ (41 * w)^d` when `0 < R` and `1 ≤ w * R`. -/
lemma cells_large_vol_le {R w : ℝ} (hR : 0 < R) (hwR : 1 ≤ w * R)
    (K : Cells d L R w) (c : Sites d L) :
    ((K.large c).card : ℝ) / R ^ d.toNat ≤ (41 * w) ^ d.toNat := by
  let a : ℤ := ⌈((K.k : ℝ) - 1) / 2 - 20 * w * R⌉
  let N : ℕ := ⌊40 * w * R⌋₊ + 1
  have ha_lo : ((K.k : ℝ) - 1) / 2 - 20 * w * R ≤ (a : ℝ) := Int.le_ceil _
  have ha_hi : (a : ℝ) < ((K.k : ℝ) - 1) / 2 - 20 * w * R + 1 := Int.ceil_lt_add_one _
  have hN_gt : 40 * w * R < (N : ℝ) := by
    dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _
  let S : Fin d.toNat → Finset (ZMod L) :=
    fun j => (Finset.range N).image fun n : ℕ => c j + (a : ZMod L) + (n : ZMod L)
  have hsub : K.large c ⊆ Fintype.piFinset S := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro j
    obtain ⟨m, hm_eq, hm_lo, hm_hi⟩ := (Finset.mem_filter.mp hx).2 j
    have hma_gt : ((a - 1 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
    have hma_nn : 0 ≤ m - a := by
      have : a - 1 < m := by exact_mod_cast hma_gt
      omega
    have hma_lt_r : ((m - a : ℤ) : ℝ) < (N : ℝ) := by push_cast; linarith
    have hma_lt_z : m - a < (N : ℤ) := by exact_mod_cast hma_lt_r
    let n : ℕ := (m - a).toNat
    have hn_eq : (n : ℤ) = m - a := Int.toNat_of_nonneg hma_nn
    have hn_lt : n < N := by omega
    refine Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn_lt, ?_⟩
    have hcast : (m : ZMod L) = (a : ZMod L) + (n : ZMod L) := by
      have h1 : m = a + (n : ℤ) := by omega
      conv_lhs => rw [h1]
      push_cast; ring
    rw [hm_eq] at hcast
    rw [add_assoc, ← hcast]; abel
  have hcard_nat : (K.large c).card ≤ N ^ d.toNat := by
    refine (Finset.card_le_card hsub).trans ?_
    rw [Fintype.card_piFinset]
    calc
      ∏ j : Fin d.toNat, (S j).card ≤ ∏ _j : Fin d.toNat, N :=
        Finset.prod_le_prod fun j _ => Finset.card_image_le.trans (by simp)
      _ = N ^ d.toNat := by simp
  have hN_le : (N : ℝ) ≤ 41 * w * R := by
    have hfl : (⌊40 * w * R⌋₊ : ℝ) ≤ 40 * w * R := Nat.floor_le (by linarith)
    dsimp only [N]; push_cast; linarith
  have hcard_real : ((K.large c).card : ℝ) ≤ (41 * w * R) ^ d.toNat :=
    (show ((K.large c).card : ℝ) ≤ (N : ℝ) ^ d.toNat by exact_mod_cast hcard_nat).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le d.toNat)
  rw [div_le_iff₀ (pow_pos hR d.toNat), ← mul_pow]
  exact hcard_real

/-- Explicit constant `C_{η,w}` in the Section 4.3 bad-cell comparison inequality. -/
def cellBadConst (d : Dim) (w η : ℝ) : ℝ :=
  let M_w := rhoStarConst d * (41 * w) ^ d.toNat + η / 2
  let t₀ := min (η / 4) ((η / 4) ^ 2 / (4 * (M_w + η / 4)))
  max (2 / η + 2) ((1 + M_w) / t₀ + 1)

lemma one_le_cellBadConst (d : Dim) {w η : ℝ} (_hw : 0 ≤ w) (hη : 0 < η) :
    1 ≤ cellBadConst d w η := by
  unfold cellBadConst
  have h1 : 1 ≤ 2 / η + 2 := by
    have : 0 < 2 / η := by positivity
    linarith
  exact h1.trans (le_max_left _ _)

/-- **Section 4.3 Pointwise Cell-Type Transfer Inequality:**
`1(K bad there)(1 + Tr_{B_K} Γ_σ) ≤ 1(K bad here at η/2)(1 + Tr_{B_K} Γ) + C_{η,w} Tr_{B_K \ Ω_σ} Γ_σ`. -/
theorem untruncBad_indicator_le {R w η : ℝ} (hR : 0 < R) (hw : 0 ≤ w) (hwR : 1 ≤ w * R)
    (hη : 0 < η) (K : Cells d L R w) (v : Sites d L) (Ω : Region d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L)) (c : Sites d L) :
    open Classical in
    let p_raw := rawPair d L l v φ ω
    let p := truncPair d L l v Ω φ ω
    (if untruncBad R η Ω p_raw (K.large c) then 1 + p_raw.localTrace (K.large c) else 0) ≤
      (if p.bad R (η / 2) (K.large c) then 1 + p.localTrace (K.large c) else 0) +
        cellBadConst d w η * p_raw.localTrace (K.large c \ Ω) := by
  open Classical in
  intro p_raw p
  let B := K.large c
  let t := p_raw.localTrace (B \ Ω)
  have ht_nn : 0 ≤ t :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
      (Complex.nonneg_iff.mp (p_raw.positive.diag_nonneg (i := (x, i)))).1
  have hp_nn : 0 ≤ p.localTrace B :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
      (Complex.nonneg_iff.mp (p.positive.diag_nonneg (i := (x, i)))).1
  have hsplit : p_raw.localTrace B = p.localTrace B + t :=
    rawPair_localTrace_split (l := l) v Ω B φ ω
  have hC1 : 1 ≤ cellBadConst d w η := one_le_cellBadConst d hw hη
  change (if untruncBad R η Ω p_raw B then 1 + p_raw.localTrace B else 0) ≤
    (if p.bad R (η / 2) B then 1 + p.localTrace B else 0) + cellBadConst d w η * t
  by_cases hbad_raw : untruncBad R η Ω p_raw B
  · simp only [hbad_raw, ↓reduceIte]
    by_cases hbad_tr : p.bad R (η / 2) B
    · simp only [hbad_tr, ↓reduceIte, hsplit]
      have ht_le : t ≤ cellBadConst d w η * t := le_mul_of_one_le_left ht_nn hC1
      linarith only [ht_le]
    · simp only [hbad_tr, ↓reduceIte, zero_add]
      have hor : p.full R (η / 2) B ∨ p.empty R (η / 2) B := by
        unfold Pair.bad at hbad_tr; tauto
      rcases hor with hfull | hemp
      · obtain ⟨hvol_sdiff, χ, hχ_unit, hbloch, htn⟩ := hfull
        have hM_tr : p.localTrace B ≤ rhoStarConst d * (41 * w) ^ d.toNat + η / 2 := by
          let M : Kernel d L := Pair.block (d := d) B (p.Γ - Pair.ballKernel d L R χ)
          have hdiag : p.localTrace B - (rhoStarConst d / R ^ d.toNat) * (B.card : ℝ) =
              ∑ α : Orb d L, (1 : ℝ) * (M α α).re := by
            rw [Fintype.sum_prod_type]
            simp only [one_mul]
            rw [← Finset.sum_subset (Finset.subset_univ B)]
            · have hsum_B : ∑ x ∈ B, ∑ i : Fin 2, (M (x, i) (x, i)).re =
                  p.localTrace B - ∑ x ∈ B, (rhoStarConst d / R ^ d.toNat) := by
                unfold Pair.localTrace
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun x hxB => ?_
                have hMx : ∀ i : Fin 2, (M (x, i) (x, i)).re =
                    (p.Γ (x, i) (x, i)).re - ((Pair.ballKernel d L R χ) (x, i) (x, i)).re := by
                  intro i; simp [M, Pair.block, hxB]
                simp_rw [hMx, Finset.sum_sub_distrib, ballKernel_site_diag_re hR hχ_unit x]
              rw [hsum_B, Finset.sum_const, nsmul_eq_mul, mul_comm]
            · intro x _ hxB
              refine Finset.sum_eq_zero fun i _ => ?_
              dsimp only [M]
              simp [Pair.block, hxB]
          have habs := (abs_le.mp (abs_weighted_diag_le_matTraceNorm M (fun _ => 1)
            (fun _ => by norm_num))).2
          rw [← hdiag] at habs
          have hvol := mul_le_mul_of_nonneg_left (cells_large_vol_le hR hwR K c)
            (Sec1.rhoStarConst_pos d).le
          have hrew : (rhoStarConst d / R ^ d.toNat) * (B.card : ℝ) =
              rhoStarConst d * ((B.card : ℝ) / R ^ d.toNat) := by ring
          dsimp only [B] at hrew
          linarith only [habs, htn, hvol, hrew]
        -- Show `t > t₀` because `¬ untruncFull R η Ω p_raw B`
        let M_w := rhoStarConst d * (41 * w) ^ d.toNat + η / 2
        let t₀ := min (η / 4) ((η / 4) ^ 2 / (4 * (M_w + η / 4)))
        have hM_pos : 0 < M_w := by
          have := Sec1.rhoStarConst_pos d; dsimp only [M_w]; positivity
        have ht₀_pos : 0 < t₀ := by dsimp only [t₀]; positivity
        have htn_gt : η < Holes.matTraceNorm (Pair.block (d := d) B
            (p_raw.Γ - Pair.ballKernel d L R χ)) := by
          by_contra hle
          push Not at hle
          refine hbad_raw.1 ⟨?_, χ, hχ_unit, ?_, hle⟩
          · have hpΩ : p.Ω = Ω := truncPair_Ω (l := l) v Ω φ ω
            rw [← hpΩ]; linarith only [hvol_sdiff, hη]
          · have hpχ : p.χ = p_raw.χ := rfl
            rw [← hpχ]; linarith only [hbloch, hη]
        have hblock_add : Pair.block (d := d) B (p_raw.Γ - Pair.ballKernel d L R χ) =
            Pair.block (d := d) B (p_raw.Γ - p.Γ) +
              Pair.block (d := d) B (p.Γ - Pair.ballKernel d L R χ) := by
          ext i j
          simp only [Pair.block, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply]
          split_ifs <;> ring
        have htn_tri : Holes.matTraceNorm (Pair.block (d := d) B
            (p_raw.Γ - Pair.ballKernel d L R χ)) ≤
            2 * Real.sqrt (p_raw.localTrace B) * Real.sqrt t + t + η / 2 := by
          rw [hblock_add]
          exact (Holes.matTraceNorm_add_le _ _).trans
            (add_le_add (traceNorm_raw_sub_trunc_le (l := l) v Ω B φ ω) htn)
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
        have hC_ge : (1 + M_w) / t₀ + 1 ≤ cellBadConst d w η := le_max_right _ _
        exact h1.trans (mul_le_mul_of_nonneg_right hC_ge ht_nn)
      · -- `p.empty R (η / 2) B` holds while `¬ untruncEmpty R η Ω p_raw B`
        have ht_gt : η / 2 < t := by
          by_contra htle
          push Not at htle
          refine hbad_raw.2 ⟨?_, ?_⟩
          · have hpΩ : p.Ω = Ω := truncPair_Ω (l := l) v Ω φ ω
            rw [← hpΩ]; linarith only [hemp.1, hη]
          · linarith only [hsplit, hemp.2, htle]
        have h1 : 1 + p_raw.localTrace B ≤ (2 / η + 2) * t := by
          have hmul : 1 + η / 2 ≤ (2 / η + 1) * t := by
            have heq : (2 / η + 1) * (η / 2) = 1 + η / 2 := by field_simp [hη.ne']
            rw [← heq]
            exact mul_le_mul_of_nonneg_left ht_gt.le (by positivity)
          linarith only [hsplit, hemp.2, hmul]
        have hC_ge : 2 / η + 2 ≤ cellBadConst d w η := le_max_left _ _
        exact h1.trans (mul_le_mul_of_nonneg_right hC_ge ht_nn)
  · simp only [hbad_raw, ↓reduceIte]
    have hC_nn : 0 ≤ cellBadConst d w η := zero_le_one.trans hC1
    split_ifs
    · positivity
    · rw [zero_add]; exact mul_nonneg hC_nn ht_nn

private lemma coordDist_le_abs_int {a b : ZMod L} {m : ℤ} (hm : (m : ZMod L) = a - b) :
    (Whitney.coordDist a b : ℝ) ≤ |(m : ℝ)| := by
  rcases le_or_gt 0 m with hnn | hneg
  · let n : ℕ := m.toNat
    have hn : (n : ℤ) = m := Int.toNat_of_nonneg hnn
    have hcast : a - b = (n : ZMod L) := by rw [← hm, ← hn, Int.cast_natCast]
    have hval : (a - b).val ≤ n := by
      rw [hcast, ZMod.val_natCast]; exact Nat.mod_le n L
    have hmin : Whitney.coordDist a b ≤ n := (min_le_left _ _).trans hval
    have hreal : (Whitney.coordDist a b : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmin
    have habs : (n : ℝ) = |(m : ℝ)| := by
      rw [abs_of_nonneg (by exact_mod_cast hnn : (0 : ℝ) ≤ m)]
      exact_mod_cast hn
    exact hreal.trans_eq habs
  · let n : ℕ := (-m).toNat
    have hn : (n : ℤ) = -m := Int.toNat_of_nonneg (by omega)
    have hcast : b - a = (n : ZMod L) := by
      have : -(a - b) = ((-m : ℤ) : ZMod L) := by rw [← hm]; push_cast; ring
      rw [← hn, Int.cast_natCast] at this
      rw [← this]; abel
    have hval : (b - a).val ≤ n := by
      rw [hcast, ZMod.val_natCast]; exact Nat.mod_le n L
    have hmin : Whitney.coordDist a b ≤ n := by
      rw [Whitney.coordDist_comm]; exact (min_le_left _ _).trans hval
    have hreal : (Whitney.coordDist a b : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmin
    have habs : (n : ℝ) = |(m : ℝ)| := by
      have hm_neg : (m : ℝ) < 0 := by exact_mod_cast hneg
      rw [abs_of_neg hm_neg]
      have : ((n : ℤ) : ℝ) = -(m : ℝ) := by exact_mod_cast hn
      simpa using this
    exact hreal.trans_eq habs

open Classical in
lemma cells_large_subset_thicken {R w : ℝ} (hw : 0 < w) (hR : 0 < R)
    (K : Cells d L R w) {Y : Region d L} {c : Sites d L} (hc : c ∈ K.inside Y) :
    K.large c ⊆ thicken d (21 * w * R) Y := by
  have hc_box : c ∈ K.box c := by
    rw [Cells.box, cube, Finset.mem_filter]
    exact ⟨Finset.mem_univ c, fun j => by simp [K.pos]⟩
  have hcY : c ∈ Y := (Finset.mem_filter.mp hc).2 hc_box
  intro x hx
  rw [thicken, Finset.mem_filter]
  refine ⟨Finset.mem_univ x, c, hcY, ?_⟩
  rw [Whitney.torusMaxDist_eq_sup_coordDist]
  have hsup : ∀ j : Fin d.toNat, (Whitney.coordDist (x j) (c j) : ℝ) ≤ 21 * w * R := by
    intro j
    obtain ⟨m, hm_eq, hm_lo, hm_hi⟩ := (Finset.mem_filter.mp hx).2 j
    have hk_pos : (1 : ℝ) ≤ K.k := by exact_mod_cast K.pos
    have hk_hi : (K.k : ℝ) ≤ w * R / 4 := K.size.2
    have hwR_pos : 0 < w * R := mul_pos hw hR
    have hm_abs : |(m : ℝ)| ≤ 21 * w * R := by
      rw [abs_le]; constructor <;> linarith
    exact (coordDist_le_abs_int hm_eq).trans hm_abs
  have hnat_sup : ((Finset.univ.sup fun j : Fin d.toNat => Whitney.coordDist (x j) (c j) : ℕ) : ℝ) ≤
      21 * w * R := by
    obtain ⟨j₀⟩ := Whitney.fin_dim_nonempty d
    have hne : (Finset.univ : Finset (Fin d.toNat)).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
    obtain ⟨j_max, _, hj_eq⟩ := Finset.exists_mem_eq_sup Finset.univ hne
      (fun j : Fin d.toNat => Whitney.coordDist (x j) (c j))
    rw [hj_eq]
    exact hsup j_max
  exact hnat_sup

/-- Overlap multiplicity of `K.large c` across `c ∈ K.origins` is bounded by `360^d`. -/
lemma cells_large_overlap_card_le {R w : ℝ} (hw : 0 < w) (hR : 0 < R) (hwR : 1 ≤ w * R)
    (K : Cells d L R w) (x : Sites d L) :
    open Classical in
    ((K.origins.filter fun c => x ∈ K.large c).card : ℝ) ≤ (360 : ℝ) ^ d.toNat := by
  open Classical in
  let F := K.origins.filter fun c => x ∈ K.large c
  let M : ℕ := ⌊22 * w * R⌋₊
  let S : Fin d.toNat → Finset (ZMod L) :=
    fun j => (Finset.Icc (-(M : ℤ)) (M : ℤ)).image fun u : ℤ => x j + (u : ZMod L)
  have hbox_sub : ∀ c ∈ F, K.box c ⊆ Fintype.piFinset S := by
    intro c hc y hy
    obtain ⟨_, hxL⟩ := Finset.mem_filter.mp hc
    rw [Fintype.mem_piFinset]
    intro j
    obtain ⟨m, hm_eq, hm_lo, hm_hi⟩ := (Finset.mem_filter.mp hxL).2 j
    let r : ℕ := (y j - c j).val
    have hr_lt : r < K.k := (Finset.mem_filter.mp hy).2 j
    have hr_le : (r : ℝ) ≤ w * R / 4 :=
      (show (r : ℝ) ≤ (K.k : ℝ) by exact_mod_cast hr_lt.le).trans K.size.2
    have hk_pos : (1 : ℝ) ≤ K.k := by exact_mod_cast K.pos
    have hk_hi : (K.k : ℝ) ≤ w * R / 4 := K.size.2
    have hwR_pos : 0 < w * R := mul_pos hw hR
    let u : ℤ := (r : ℤ) - m
    have hu_abs_r : |(u : ℝ)| ≤ 22 * w * R := by
      dsimp only [u]; push_cast
      rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) r]
    have hu_le_M : |u| ≤ (M : ℤ) := by
      by_contra hgt
      push Not at hgt
      have h1 : (M : ℤ) + 1 ≤ |u| := hgt
      have h2 : ((M : ℕ) : ℝ) + 1 ≤ |(u : ℝ)| := by exact_mod_cast h1
      have h3 : 22 * w * R < ((M : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    refine Finset.mem_image.mpr ⟨u, Finset.mem_Icc.mpr (abs_le.mp hu_le_M), ?_⟩
    have hrc : (r : ZMod L) = y j - c j := ZMod.natCast_zmod_val _
    dsimp only [u]; push_cast
    rw [hrc, hm_eq]; abel
  have hdisj : (F : Set (Sites d L)).PairwiseDisjoint K.box := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint (K.box c₁) (K.box c₂)
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hc₁).1 with ⟨z₁, hz₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hc₂).1 with ⟨z₂, hz₂, rfl⟩
    have hm₁ : y - K.offset ∈ cube K.k z₁ := by
      unfold Cells.box cube at hy₁; unfold cube
      rw [Finset.mem_filter] at hy₁ ⊢
      refine ⟨Finset.mem_univ _, fun j => ?_⟩
      have hsub : (y - K.offset) j - z₁ j = y j - (z₁ + K.offset) j := by simp; ring
      rw [hsub]; exact hy₁.2 j
    have hm₂ : y - K.offset ∈ cube K.k z₂ := by
      unfold Cells.box cube at hy₂; unfold cube
      rw [Finset.mem_filter] at hy₂ ⊢
      refine ⟨Finset.mem_univ _, fun j => ?_⟩
      have hsub : (y - K.offset) j - z₂ j = y j - (z₂ + K.offset) j := by simp; ring
      rw [hsub]; exact hy₂.2 j
    exact hne (by rw [← (cornerOf_eq_iff K.divides (y - K.offset) hz₁).mpr hm₁,
      ← (cornerOf_eq_iff K.divides (y - K.offset) hz₂).mpr hm₂])
  have hkL : K.k ≤ L := Nat.le_of_dvd (NeZero.pos L) K.divides
  have hbox_card : ∀ c : Sites d L, (K.box c).card = K.k ^ d.toNat := by
    intro c
    let T : Fin d.toNat → Finset (ZMod L) :=
      fun j => (Finset.range K.k).image fun r : ℕ => c j + (r : ZMod L)
    have heq : K.box c = Fintype.piFinset T := by
      ext y; rw [Cells.box, cube, Finset.mem_filter, Fintype.mem_piFinset]
      simp only [Finset.mem_univ, true_and]
      refine forall_congr' fun j => ⟨fun hlt => Finset.mem_image.mpr
        ⟨(y j - c j).val, Finset.mem_range.mpr hlt, by rw [ZMod.natCast_zmod_val]; ring⟩,
        fun hj => ?_⟩
      rcases Finset.mem_image.mp hj with ⟨r, hr, hyr⟩
      have hrk : r < K.k := Finset.mem_range.mp hr
      have hsub : y j - c j = (r : ZMod L) := by linear_combination -hyr
      rw [hsub, ZMod.val_natCast_of_lt (lt_of_lt_of_le hrk hkL)]; exact hrk
    rw [heq, Fintype.card_piFinset]
    have hT : ∀ j, (T j).card = K.k := fun j => by
      dsimp only [T]
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range K.k
      · intro r₁ hr₁ r₂ hr₂ he
        have hc : (r₁ : ZMod L) = (r₂ : ZMod L) := add_left_cancel he
        have hv := congrArg ZMod.val hc
        rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hr₁) hkL),
          ZMod.val_natCast_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hr₂) hkL)] at hv
    simp [hT]
  have hcard_nat : F.card * K.k ^ d.toNat ≤ (2 * M + 1) ^ d.toNat := by
    calc
      F.card * K.k ^ d.toNat = ∑ c ∈ F, (K.box c).card := by
        simp_rw [hbox_card, Finset.sum_const, smul_eq_mul]
      _ = (F.biUnion K.box).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Fintype.piFinset S).card := Finset.card_le_card (Finset.biUnion_subset.mpr hbox_sub)
      _ ≤ (2 * M + 1) ^ d.toNat := by
        rw [Fintype.card_piFinset]
        calc
          ∏ j : Fin d.toNat, (S j).card ≤ ∏ _j : Fin d.toNat, (2 * M + 1) :=
            Finset.prod_le_prod fun j _ => Finset.card_image_le.trans (by simp; omega)
          _ = (2 * M + 1) ^ d.toNat := by simp
  have hcard_real : (F.card : ℝ) * (w * R / 8) ^ d.toNat ≤ (45 * w * R) ^ d.toNat := by
    have h1 : (F.card : ℝ) * (K.k : ℝ) ^ d.toNat ≤ ((2 * M + 1 : ℕ) : ℝ) ^ d.toNat := by
      exact_mod_cast hcard_nat
    have h2 : (w * R / 8) ^ d.toNat ≤ (K.k : ℝ) ^ d.toNat :=
      pow_le_pow_left₀ (by positivity) K.size.1 d.toNat
    have hM_le : ((2 * M + 1 : ℕ) : ℝ) ≤ 45 * w * R := by
      have hfl : (M : ℝ) ≤ 22 * w * R := Nat.floor_le (by positivity)
      push_cast; linarith
    exact ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans h1).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le d.toNat)
  have hden : 0 < (w * R / 8) ^ d.toNat := pow_pos (by positivity) d.toNat
  have hdiv := (le_div_iff₀ hden).mpr hcard_real
  refine hdiv.trans (le_of_eq ?_)
  rw [← div_pow]
  congr 1
  field_simp [(mul_pos hw hR).ne']
  norm_num

/-- Summing `untruncBad_indicator_le` over `c ∈ K.inside Y` bounds `untruncBadCharge` by
`K.badCharge (η / 2)` plus `360^d * C_{η,w}` times the hole trace outside `Ω` on
`thicken d (21 * w * R) Y`. -/
theorem untruncBadCharge_pointwise_le {R w η : ℝ} (hR : 0 < R) (hw : 0 < w) (hwR : 1 ≤ w * R)
    (hη : 0 < η) (K : Cells d L R w) (v : Sites d L) (Ω Y : Region d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L)) :
    let p_raw := rawPair d L l v φ ω
    let p := truncPair d L l v Ω φ ω
    untruncBadCharge K η Ω p_raw Y ≤
      K.badCharge (η / 2) p Y +
        (360 : ℝ) ^ d.toNat * cellBadConst d w η *
          p_raw.localTrace (thicken d (21 * w * R) Y \ Ω) := by
  open Classical in
  intro p_raw p
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ K.inside Y) =>
    untruncBad_indicator_le (l := l) hR hw.le hwR hη K v Ω φ ω c
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hoverlap : ∑ c ∈ K.inside Y, p_raw.localTrace (K.large c \ Ω) ≤
      (360 : ℝ) ^ d.toNat * p_raw.localTrace (thicken d (21 * w * R) Y \ Ω) := by
    let ρ : Sites d L → ℝ := fun x =>
      if x ∉ Ω then ∑ i : Fin 2, (p_raw.Γ (x, i) (x, i)).re else 0
    have hρ_nn : ∀ x, 0 ≤ ρ x := fun x => by
      by_cases hx : x ∈ Ω
      · simp [ρ, hx]
      · simp only [ρ, hx, not_false_eq_true, ↓reduceIte]
        exact Finset.sum_nonneg fun i _ =>
          (Complex.nonneg_iff.mp (p_raw.positive.diag_nonneg (i := (x, i)))).1
    have htr_eq : ∀ Z : Region d L, p_raw.localTrace (Z \ Ω) = ∑ x ∈ Z, ρ x := by
      intro Z
      unfold Pair.localTrace
      dsimp only [ρ]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x; simp [Finset.mem_sdiff]
    simp_rw [htr_eq]
    have hswap : ∑ c ∈ K.inside Y, ∑ x ∈ K.large c, ρ x =
        ∑ x ∈ thicken d (21 * w * R) Y,
          (((K.inside Y).filter fun c => x ∈ K.large c).card : ℝ) * ρ x := by
      have h1 : ∀ c ∈ K.inside Y, ∑ x ∈ K.large c, ρ x =
          ∑ x ∈ thicken d (21 * w * R) Y, if x ∈ K.large c then ρ x else 0 := by
        intro c hc
        symm
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext a
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨cells_large_subset_thicken hw hR K hc h, h⟩⟩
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
      (cells_large_overlap_card_le hw hR hwR K x)
  have hC_nn : 0 ≤ cellBadConst d w η := zero_le_one.trans (one_le_cellBadConst d hw.le hη)
  have hmul := mul_le_mul_of_nonneg_left hoverlap hC_nn
  change untruncBadCharge K η Ω p_raw Y ≤
    K.badCharge (η / 2) p Y + cellBadConst d w η * ∑ c ∈ K.inside Y, p_raw.localTrace (K.large c \ Ω) at hsum
  linarith only [hsum, hmul, show cellBadConst d w η *
      ((360 : ℝ) ^ d.toNat * p_raw.localTrace (thicken d (21 * w * R) Y \ Ω)) =
    (360 : ℝ) ^ d.toNat * cellBadConst d w η *
      p_raw.localTrace (thicken d (21 * w * R) Y \ Ω) by ring]

/-! #### Continuity of `matTraceNorm` and Borel measurability of cell predicates -/

lemma abs_matTraceNorm_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) :
    |Holes.matTraceNorm A - Holes.matTraceNorm B| ≤
      Holes.matHS (1 : Matrix n n ℂ) * Holes.matHS (A - B) := by
  have hle : ∀ X Y : Matrix n n ℂ,
      Holes.matTraceNorm X - Holes.matTraceNorm Y ≤
        Holes.matHS (1 : Matrix n n ℂ) * Holes.matHS (X - Y) := by
    intro X Y
    have h1 : Holes.matTraceNorm X ≤ Holes.matTraceNorm (X - Y) + Holes.matTraceNorm Y := by
      simpa only [sub_add_cancel] using Holes.matTraceNorm_add_le (X - Y) Y
    have h2 : Holes.matTraceNorm (X - Y) ≤
        Holes.matHS (1 : Matrix n n ℂ) * Holes.matHS (X - Y) := by
      simpa only [Matrix.one_mul] using Holes.matTraceNorm_mul_le_hs (1 : Matrix n n ℂ) (X - Y)
    linarith
  have hsym : Holes.matHS (B - A) = Holes.matHS (A - B) := by
    unfold Holes.matHS Holes.matHSSq
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp only [Matrix.sub_apply, norm_sub_rev]
  rw [abs_le]
  refine ⟨?_, hle A B⟩
  have hba := hle B A
  rw [hsym] at hba
  linarith

lemma continuous_matTraceNorm {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (Holes.matTraceNorm : Matrix n n ℂ → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro A
  unfold ContinuousAt
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C : ℝ := Holes.matHS (1 : Matrix n n ℂ) + 1
  let N : ℝ := (Fintype.card n : ℝ) + 1
  have hC : 0 < C := by
    have : 0 ≤ Holes.matHS (1 : Matrix n n ℂ) := Real.sqrt_nonneg _
    dsimp only [C]; positivity
  have hN : 0 < N := by dsimp only [N]; positivity
  let δ₀ : ℝ := ε / (C * N)
  have hδ₀ : 0 < δ₀ := div_pos hε (mul_pos hC hN)
  have hnhds : ∀ i j : n, {X : Matrix n n ℂ | ‖X i j - A i j‖ < δ₀} ∈ 𝓝 A := fun i j => by
    have hci : Continuous fun X : Matrix n n ℂ => X i := continuous_apply i
    have hcij : Continuous fun X : Matrix n n ℂ => X i j := (continuous_apply j).comp hci
    have hc : Continuous fun X : Matrix n n ℂ => ‖X i j - A i j‖ :=
      (hcij.sub continuous_const).norm
    exact (isOpen_lt hc continuous_const).mem_nhds (by simp [hδ₀])
  have hall : (⋂ i ∈ (Finset.univ : Finset n), ⋂ j ∈ (Finset.univ : Finset n),
      {X : Matrix n n ℂ | ‖X i j - A i j‖ < δ₀}) ∈ 𝓝 A :=
    (Filter.biInter_finset_mem Finset.univ).mpr fun i _ =>
      (Filter.biInter_finset_mem Finset.univ).mpr fun j _ => hnhds i j
  filter_upwards [hall] with X hX
  rw [Real.dist_eq]
  have hentry : ∀ i j : n, ‖(X - A) i j‖ ≤ δ₀ := fun i j => by
    simp only [Set.mem_iInter, Finset.mem_univ, true_implies] at hX
    exact le_of_lt (hX i j)
  have hhs_sq : Holes.matHSSq (X - A) ≤ ((Fintype.card n : ℝ) * δ₀) ^ 2 := by
    unfold Holes.matHSSq
    calc
      ∑ i : n, ∑ j : n, ‖(X - A) i j‖ ^ 2
        ≤ ∑ _i : n, ∑ _j : n, δ₀ ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hentry i j) 2
      _ = ((Fintype.card n : ℝ) * δ₀) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hhs : Holes.matHS (X - A) ≤ (Fintype.card n : ℝ) * δ₀ := by
    unfold Holes.matHS
    exact (Real.sqrt_le_sqrt hhs_sq).trans
      (by rw [Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) hδ₀.le)])
  have hbd := (abs_matTraceNorm_sub_le X A).trans
    (mul_le_mul_of_nonneg_left hhs (Real.sqrt_nonneg _))
  have hlt1 : Holes.matHS (1 : Matrix n n ℂ) * ((Fintype.card n : ℝ) * δ₀) ≤ C * N * δ₀ := by
    have hC_le : Holes.matHS (1 : Matrix n n ℂ) ≤ C := by dsimp only [C]; linarith
    have hN_le : (Fintype.card n : ℝ) ≤ N := by dsimp only [N]; linarith
    calc
      Holes.matHS (1 : Matrix n n ℂ) * ((Fintype.card n : ℝ) * δ₀)
        ≤ C * (N * δ₀) := mul_le_mul hC_le (mul_le_mul_of_nonneg_right hN_le hδ₀.le)
            (mul_nonneg (Nat.cast_nonneg _) hδ₀.le) hC.le
      _ = C * N * δ₀ := by ring
  have hCNδ : C * N * δ₀ = ε := by
    dsimp only [δ₀]; field_simp [(mul_pos hC hN).ne']
  -- Strict inequality: notice `C > matHS 1` and `N > card n` and `δ₀ > 0`!
  have hstrict : Holes.matHS (1 : Matrix n n ℂ) * ((Fintype.card n : ℝ) * δ₀) < C * N * δ₀ := by
    have h1 : Holes.matHS (1 : Matrix n n ℂ) < C := by dsimp only [C]; linarith
    have h2 : (Fintype.card n : ℝ) < N := by dsimp only [N]; linarith
    have h3 : (Fintype.card n : ℝ) * δ₀ < N * δ₀ := mul_lt_mul_of_pos_right h2 hδ₀
    calc
      Holes.matHS (1 : Matrix n n ℂ) * ((Fintype.card n : ℝ) * δ₀)
        ≤ C * ((Fintype.card n : ℝ) * δ₀) :=
          mul_le_mul_of_nonneg_right h1.le (mul_nonneg (Nat.cast_nonneg _) hδ₀.le)
      _ < C * (N * δ₀) := mul_lt_mul_of_pos_left h3 hC
      _ = C * N * δ₀ := by ring
  linarith

private lemma continuous_blochVec (j : Fin 3) :
    Continuous (fun χ : Spinor => blochVec χ j) := by
  unfold blochVec
  refine Complex.continuous_re.comp ?_
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply]
  fun_prop

private lemma measurableSet_untruncFull_family {α : Type*} [MeasurableSpace α]
    (R η : ℝ) (Ω B : Region d L)
    (χ_fam : α → Sites d L → Spinor)
    (hχ_meas : ∀ x i, Measurable fun ω => χ_fam ω x i)
    (Γ_fam : α → Kernel d L)
    (hΓ_meas : ∀ a b, Measurable fun ω => Γ_fam ω a b) :
    MeasurableSet {ω : α |
      ((B \ Ω).card : ℝ) / R ^ d.toNat ≤ η ∧
        ∃ χ : Spinor, (∑ i, ‖χ i‖ ^ 2) = 1 ∧
          (∑ x ∈ B, ∑ j : Fin 3, (blochVec (χ_fam ω x) j - blochVec χ j) ^ 2) / R ^ d.toNat ≤ η ∧
          Holes.matTraceNorm (Pair.block (d := d) B (Γ_fam ω - Pair.ballKernel d L R χ)) ≤ η} := by
  by_cases hcard : ((B \ Ω).card : ℝ) / R ^ d.toNat ≤ η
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
    have hU_compact : IsCompact U := (isCompact_closedBall (0 : Spinor) 1).of_isClosed_subset hU_closed hU_sub
    have : CompactSpace ↥U := isCompact_iff_compactSpace.mp hU_compact
    obtain ⟨D_U, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense ↥U
    let F : α → Spinor → ℝ := fun ω χ =>
      max ((∑ x ∈ B, ∑ j : Fin 3, (blochVec (χ_fam ω x) j - blochVec χ j) ^ 2) / R ^ d.toNat)
        (Holes.matTraceNorm (Pair.block (d := d) B (Γ_fam ω - Pair.ballKernel d L R χ)))
    have hF_cont : ∀ ω : α, Continuous (F ω) := fun ω => by
      refine Continuous.max ?_ ?_
      · refine (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun j _ => ?_).div_const _
        exact (continuous_const.sub (continuous_blochVec j)).pow 2
      · refine continuous_matTraceNorm.comp ?_
        refine continuous_pi fun a => continuous_pi fun b => ?_
        simp only [Pair.block, Matrix.of_apply, Matrix.sub_apply]
        by_cases hab : a.1 ∈ B ∧ b.1 ∈ B
        · simp only [hab, and_self, ↓reduceIte, Pair.ballKernel, Matrix.of_apply, rankOneProj]
          fun_prop
        · simp only [hab, ↓reduceIte]; exact continuous_const
    have hF_meas : ∀ χ : Spinor, Measurable fun ω => F ω χ := fun χ => by
      refine Measurable.max ?_ ?_
      · refine (Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun j _ => ?_).div_const _
        have hbl : Measurable fun ω => blochVec (χ_fam ω x) j := by
          unfold blochVec
          refine Complex.continuous_re.measurable.comp ?_
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply]
          have h0 := hχ_meas x 0
          have h1 := hχ_meas x 1
          exact (((Complex.continuous_conj.measurable.comp h0).mul
            ((measurable_const.mul h0).add (measurable_const.mul h1))).add
            ((Complex.continuous_conj.measurable.comp h1).mul
              ((measurable_const.mul h0).add (measurable_const.mul h1))))
        exact (hbl.sub measurable_const).pow_const 2
      · refine continuous_matTraceNorm.measurable.comp ?_
        refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
        simp only [Pair.block, Matrix.of_apply, Matrix.sub_apply]
        by_cases hab : a.1 ∈ B ∧ b.1 ∈ B
        · simp only [hab, and_self, ↓reduceIte]; exact (hΓ_meas a b).sub measurable_const
        · simp only [hab, ↓reduceIte]; exact measurable_const
    have heq_set :
        {ω : α | ∃ χ : Spinor, (∑ i, ‖χ i‖ ^ 2) = 1 ∧
          (∑ x ∈ B, ∑ j : Fin 3, (blochVec (χ_fam ω x) j - blochVec χ j) ^ 2) / R ^ d.toNat ≤ η ∧
          Holes.matTraceNorm (Pair.block (d := d) B (Γ_fam ω - Pair.ballKernel d L R χ)) ≤ η} =
        ⋂ n : ℕ, ⋃ y ∈ D_U, {ω : α | F ω y.1 < η + 1 / ((n : ℝ) + 1)} := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_iUnion, exists_prop]
      change (∃ χ : Spinor, (∑ i, ‖χ i‖ ^ 2) = 1 ∧
        (∑ x ∈ B, ∑ j : Fin 3, (blochVec (χ_fam ω x) j - blochVec χ j) ^ 2) / R ^ d.toNat ≤ η ∧
        Holes.matTraceNorm (Pair.block (d := d) B (Γ_fam ω - Pair.ballKernel d L R χ)) ≤ η) ↔
        ∀ n : ℕ, ∃ y ∈ D_U, F ω y.1 < η + 1 / ((n : ℝ) + 1)
      constructor
      · rintro ⟨χ, hχ1, hb1, hb2⟩ n
        let x₀ : ↥U := ⟨χ, hχ1⟩
        have hF_le : F ω x₀.1 ≤ η := max_le hb1 hb2
        let ε : ℝ := 1 / ((n : ℝ) + 1)
        have hε : 0 < ε := by dsimp only [ε]; positivity
        let V : Set ↥U := {y : ↥U | F ω y.1 < η + ε}
        have hV_open : IsOpen V := isOpen_lt ((hF_cont ω).comp continuous_subtype_val) continuous_const
        have hx₀_V : x₀ ∈ V := lt_of_le_of_lt hF_le (lt_add_of_pos_right η hε)
        obtain ⟨y, hyV, hyD⟩ := hD_dense.inter_open_nonempty V hV_open ⟨x₀, hx₀_V⟩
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

lemma integrable_spinLabelWeight_untruncBadCharge {R w : ℝ} (K : Cells d L R w) (η : ℝ)
    (v : Sites d L) (Ω Y : Region d L) (φ : TJConf (Sites d L) → ℂ) :
    Integrable
      (fun ω => spinLabelWeight d L l v φ ω *
        untruncBadCharge K η Ω (rawPair d L l v φ ω) Y)
      (allMeasure (Sites d L) (Sites d L)) := by
  open Classical in
  unfold untruncBadCharge
  simp_rw [Finset.mul_sum]
  refine integrable_finsetSum _ fun a _ => ?_
  let B := K.large a
  have htr_meas : Measurable fun ω => (rawPair d L l v φ ω).localTrace B := by
    unfold Pair.localTrace
    refine Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun i _ => ?_
    simpa only [rawPair_Γ, Function.comp_def] using
      Complex.continuous_re.measurable.comp (measurable_rawDensityMatrix (l := l) v φ (x, i) (x, i))
  have hfull_ms : MeasurableSet {ω | untruncFull R η Ω (rawPair d L l v φ ω) B} :=
    measurableSet_untruncFull_family R η Ω B
      (fun ω => (rawPair d L l v φ ω).χ) (fun x i => measurable_labelSpinor (l := l) v x i)
      (fun ω => (rawPair d L l v φ ω).Γ)
      (fun p q => by simpa only [rawPair_Γ] using measurable_rawDensityMatrix (l := l) v φ p q)
  have hemp_ms : MeasurableSet {ω | untruncEmpty R η Ω (rawPair d L l v φ ω) B} := by
    unfold untruncEmpty
    by_cases hc : ((B ∩ Ω).card : ℝ) / R ^ d.toNat ≤ η
    · simp only [hc, true_and]; exact measurableSet_le htr_meas measurable_const
    · simp [hc]
  have hbad_ms : MeasurableSet {ω | untruncBad R η Ω (rawPair d L l v φ ω) B} :=
    hfull_ms.compl.inter hemp_ms.compl
  have hmeas : Measurable fun ω =>
      if untruncBad R η Ω (rawPair d L l v φ ω) B then
        1 + (rawPair d L l v φ ω).localTrace B else 0 :=
    Measurable.ite hbad_ms (measurable_const.add htr_meas) measurable_const
  refine (((integral_spinLabelWeight (d := d) (L := L) (l := l) v φ).1).mul_const
      (1 + (B.card : ℝ))).mono'
    ((measurable_spinLabelWeight (l := l) v φ).mul hmeas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (spinLabelWeight_nonneg (l := l) v φ ω)]
  refine mul_le_mul_of_nonneg_left ?_ (spinLabelWeight_nonneg (l := l) v φ ω)
  split_ifs
  · have htr_nn : 0 ≤ (rawPair d L l v φ ω).localTrace B :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
        (Complex.nonneg_iff.mp ((rawPair d L l v φ ω).positive.diag_nonneg (i := (x, i)))).1
    have htr_le : (rawPair d L l v φ ω).localTrace B ≤ (B.card : ℝ) := by
      calc
        ∑ x ∈ B, ∑ i : Fin 2, ((rawPair d L l v φ ω).Γ (x, i) (x, i)).re
          ≤ ∑ _x ∈ B, (1 : ℝ) := Finset.sum_le_sum fun x _ => (rawPair d L l v φ ω).row_mass x
        _ = (B.card : ℝ) := by simp
    rw [abs_of_nonneg (by positivity)]
    linarith
  · rw [abs_zero]; positivity

lemma integrable_spinLabelWeight_badCharge {R w : ℝ} (K : Cells d L R w) (η : ℝ)
    (v : Sites d L) (Ω Y : Region d L) (φ : TJConf (Sites d L) → ℂ) :
    Integrable
      (fun ω => spinLabelWeight d L l v φ ω *
        K.badCharge η (truncPair d L l v Ω φ ω) Y)
      (allMeasure (Sites d L) (Sites d L)) := by
  open Classical in
  unfold Cells.badCharge
  simp_rw [Finset.mul_sum]
  refine integrable_finsetSum _ fun a _ => ?_
  let B := K.large a
  have hΓ_meas : ∀ p q : Orb d L, Measurable fun ω => (truncPair d L l v Ω φ ω).Γ p q := by
    intro p q
    have heq : (fun ω => (truncPair d L l v Ω φ ω).Γ p q) =
        fun ω => if p.1 ∈ Ω ∧ q.1 ∈ Ω then rawDensityMatrix d L l v φ ω p q else 0 := by
      funext ω; exact truncPair_Γ_apply (l := l) v Ω φ ω p q
    rw [heq]
    by_cases hpq : p.1 ∈ Ω ∧ q.1 ∈ Ω
    · simp only [hpq, and_self, ↓reduceIte]; exact measurable_rawDensityMatrix (l := l) v φ p q
    · simp only [hpq, ↓reduceIte]; exact measurable_const
  have htr_meas : Measurable fun ω => (truncPair d L l v Ω φ ω).localTrace B := by
    unfold Pair.localTrace
    exact Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun i _ =>
      Complex.continuous_re.measurable.comp (hΓ_meas (x, i) (x, i))
  have hfull_ms : MeasurableSet {ω | (truncPair d L l v Ω φ ω).full R η B} := by
    have heq : {ω | (truncPair d L l v Ω φ ω).full R η B} =
        {ω | untruncFull R η Ω (truncPair d L l v Ω φ ω) B} := by
      ext ω; exact (untruncFull_iff_full_of_Ω (truncPair_Ω (l := l) v Ω φ ω) B).symm
    rw [heq]
    exact measurableSet_untruncFull_family R η Ω B
      (fun ω => (truncPair d L l v Ω φ ω).χ) (fun x i => measurable_labelSpinor (l := l) v x i)
      (fun ω => (truncPair d L l v Ω φ ω).Γ) hΓ_meas
  have hemp_ms : MeasurableSet {ω | (truncPair d L l v Ω φ ω).empty R η B} := by
    have heq : {ω | (truncPair d L l v Ω φ ω).empty R η B} =
        {ω | ((B ∩ Ω).card : ℝ) / R ^ d.toNat ≤ η ∧ (truncPair d L l v Ω φ ω).localTrace B ≤ η} := by
      ext ω; simp [Pair.empty, truncPair_Ω]
    rw [heq]
    by_cases hc : ((B ∩ Ω).card : ℝ) / R ^ d.toNat ≤ η
    · simp only [hc, true_and]; exact measurableSet_le htr_meas measurable_const
    · simp [hc]
  have hbad_ms : MeasurableSet {ω | (truncPair d L l v Ω φ ω).bad R η B} :=
    hfull_ms.compl.inter hemp_ms.compl
  have hmeas : Measurable fun ω =>
      if (truncPair d L l v Ω φ ω).bad R η B then
        1 + (truncPair d L l v Ω φ ω).localTrace B else 0 :=
    Measurable.ite hbad_ms (measurable_const.add htr_meas) measurable_const
  refine (((integral_spinLabelWeight (d := d) (L := L) (l := l) v φ).1).mul_const
      (1 + (B.card : ℝ))).mono'
    ((measurable_spinLabelWeight (l := l) v φ).mul hmeas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (spinLabelWeight_nonneg (l := l) v φ ω)]
  refine mul_le_mul_of_nonneg_left ?_ (spinLabelWeight_nonneg (l := l) v φ ω)
  split_ifs
  · have htr_nn : 0 ≤ (truncPair d L l v Ω φ ω).localTrace B :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
        (Complex.nonneg_iff.mp ((truncPair d L l v Ω φ ω).positive.diag_nonneg (i := (x, i)))).1
    have htr_le : (truncPair d L l v Ω φ ω).localTrace B ≤ (B.card : ℝ) := by
      calc
        ∑ x ∈ B, ∑ i : Fin 2, ((truncPair d L l v Ω φ ω).Γ (x, i) (x, i)).re
          ≤ ∑ _x ∈ B, (1 : ℝ) := Finset.sum_le_sum fun x _ => (truncPair d L l v Ω φ ω).row_mass x
        _ = (B.card : ℝ) := by simp
    rw [abs_of_nonneg (by positivity)]
    linarith
  · rw [abs_zero]; positivity

lemma integrable_spinLabelWeight_emptyVolume {R w : ℝ} (hR : 0 < R) (K : Cells d L R w) (η : ℝ)
    (v : Sites d L) (Ω Y : Region d L) (φ : TJConf (Sites d L) → ℂ) :
    Integrable
      (fun ω => spinLabelWeight d L l v φ ω *
        K.emptyVolume η (truncPair d L l v Ω φ ω) Y)
      (allMeasure (Sites d L) (Sites d L)) := by
  open Classical in
  unfold Cells.emptyVolume
  simp_rw [Finset.mul_sum]
  refine integrable_finsetSum _ fun a _ => ?_
  let B := K.large a
  have htr_meas : Measurable fun ω => (truncPair d L l v Ω φ ω).localTrace B := by
    unfold Pair.localTrace
    refine Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun i _ => ?_
    have heq : (fun ω => ((truncPair d L l v Ω φ ω).Γ (x, i) (x, i)).re) =
        fun ω => if x ∈ Ω then (rawDensityMatrix d L l v φ ω (x, i) (x, i)).re else 0 := by
      funext ω; by_cases hx : x ∈ Ω <;> simp [truncPair_Γ_apply, hx]
    rw [heq]
    by_cases hx : x ∈ Ω
    · simp only [hx, ↓reduceIte]
      exact Complex.continuous_re.measurable.comp
        (measurable_rawDensityMatrix (l := l) v φ (x, i) (x, i))
    · simp only [hx, ↓reduceIte]; exact measurable_const
  have hemp_ms : MeasurableSet {ω | (truncPair d L l v Ω φ ω).empty R η B} := by
    have heq : {ω | (truncPair d L l v Ω φ ω).empty R η B} =
        {ω | ((B ∩ Ω).card : ℝ) / R ^ d.toNat ≤ η ∧ (truncPair d L l v Ω φ ω).localTrace B ≤ η} := by
      ext ω; simp [Pair.empty, truncPair_Ω]
    rw [heq]
    by_cases hc : ((B ∩ Ω).card : ℝ) / R ^ d.toNat ≤ η
    · simp only [hc, true_and]; exact measurableSet_le htr_meas measurable_const
    · simp [hc]
  have hvol_nn : 0 ≤ vol d R (K.box a) := by
    unfold vol; positivity
  have hmeas : Measurable fun ω =>
      if (truncPair d L l v Ω φ ω).empty R η B then vol d R (K.box a) else 0 :=
    Measurable.ite hemp_ms measurable_const measurable_const
  refine (((integral_spinLabelWeight (d := d) (L := L) (l := l) v φ).1).mul_const
      (vol d R (K.box a))).mono'
    ((measurable_spinLabelWeight (l := l) v φ).mul hmeas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (spinLabelWeight_nonneg (l := l) v φ ω)]
  refine mul_le_mul_of_nonneg_left ?_ (spinLabelWeight_nonneg (l := l) v φ ω)
  split_ifs
  · rw [abs_of_nonneg hvol_nn]
  · rw [abs_zero]; exact hvol_nn

lemma integrable_spinLabelWeight_untruncEmptyVolume {R w : ℝ} (hR : 0 < R) (K : Cells d L R w)
    (η : ℝ) (v : Sites d L) (Ω Y : Region d L) (φ : TJConf (Sites d L) → ℂ) :
    Integrable
      (fun ω => spinLabelWeight d L l v φ ω *
        untruncEmptyVolume K η Ω (rawPair d L l v φ ω) Y)
      (allMeasure (Sites d L) (Sites d L)) := by
  open Classical in
  unfold untruncEmptyVolume
  simp_rw [Finset.mul_sum]
  refine integrable_finsetSum _ fun a _ => ?_
  let B := K.large a
  have htr_meas : Measurable fun ω => (rawPair d L l v φ ω).localTrace B := by
    unfold Pair.localTrace
    refine Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun i _ => ?_
    simpa only [rawPair_Γ, Function.comp_def] using
      Complex.continuous_re.measurable.comp
        (measurable_rawDensityMatrix (l := l) v φ (x, i) (x, i))
  have hemp_ms : MeasurableSet {ω | untruncEmpty R η Ω (rawPair d L l v φ ω) B} := by
    unfold untruncEmpty
    by_cases hc : ((B ∩ Ω).card : ℝ) / R ^ d.toNat ≤ η
    · simp only [hc, true_and]; exact measurableSet_le htr_meas measurable_const
    · simp [hc]
  have hvol_nn : 0 ≤ vol d R (K.box a) := by
    unfold vol; positivity
  have hmeas : Measurable fun ω =>
      if untruncEmpty R η Ω (rawPair d L l v φ ω) B then vol d R (K.box a) else 0 :=
    Measurable.ite hemp_ms measurable_const measurable_const
  refine (((integral_spinLabelWeight (d := d) (L := L) (l := l) v φ).1).mul_const
      (vol d R (K.box a))).mono'
    ((measurable_spinLabelWeight (l := l) v φ).mul hmeas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (spinLabelWeight_nonneg (l := l) v φ ω)]
  refine mul_le_mul_of_nonneg_left ?_ (spinLabelWeight_nonneg (l := l) v φ ω)
  split_ifs
  · rw [abs_of_nonneg hvol_nn]
  · rw [abs_zero]; exact hvol_nn

private lemma isReadCell_of_mem_enlargedRegion (D : Grid d L q)
    (hl : 1 ≤ l) (h2lq : 2 * l ≤ q) (hqL : q ≤ L)
    {u : Sites d L → Kind} {r_c : ℕ} {z : Sites d L}
    (hnv : ∀ a ∈ enlargedCorners d L q r_c z, u a ≠ .void)
    (v : Sites d L) {x : Sites d L} (hx : x ∈ enlargedRegion d L q r_c z) :
    isReadCell d L l v (nonVoidZone d L q u) (cellIdx l v x) := by
  obtain ⟨a, ha_ec, hxa⟩ := Finset.mem_biUnion.mp hx
  have ha_cor : a ∈ corners d L q := (Finset.mem_filter.mp ha_ec).1
  have ha_nv : a ∈ nonVoidCubes d L q u := Finset.mem_filter.mpr ⟨ha_cor, hnv a ha_ec⟩
  refine ⟨⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩, ?_⟩
  intro y hy
  exact Finset.mem_biUnion.mpr ⟨a, ha_nv,
    fullCell_subset_enlarged_of_mem_cube ha_cor D.positive D.divides hl h2lq hqL hxa hy⟩

private lemma thicken_enlarged_subset_enlargedRegion_two (D : Grid d L q) (hqL : q ≤ L)
    {r : ℝ} (_hr_nn : 0 ≤ r) (hrq : r ≤ (q : ℝ)) (z : Sites d L) :
    thicken d r (enlarged d L q z) ⊆ enlargedRegion d L q 2 z := by
  intro x hx
  obtain ⟨_, y, hy_enl, hxy⟩ := Finset.mem_filter.mp hx
  obtain ⟨a, ha_f, hya⟩ := Finset.mem_biUnion.mp hy_enl
  obtain ⟨ha_cor, haz⟩ := Finset.mem_filter.mp ha_f
  have hxy_nat : torusMaxDist x y ≤ q := by
    have : (torusMaxDist x y : ℝ) ≤ (q : ℝ) := hxy.trans hrq
    exact_mod_cast this
  -- Express `x = y + u_off` with `|u_off j| ≤ q`, so `x ∈ enlarged d L q a ⊆ enlargedRegion d L q 2 z`
  have hu_coord : ∀ j : Fin d.toNat, ∃ u_j : ℤ,
      |u_j| ≤ (q : ℤ) ∧ x j = y j + (u_j : ZMod L) := by
    intro j
    have hcd : Whitney.coordDist (x j) (y j) ≤ q :=
      (Whitney.coordDist_le_torusMaxDist x y j).trans hxy_nat
    let δ : ZMod L := x j - y j
    by_cases hle : δ.val ≤ L - δ.val
    · refine ⟨(δ.val : ℤ), ?_, ?_⟩
      · rw [abs_of_nonneg (Nat.cast_nonneg _)]
        have h1 : δ.val ≤ q := (min_eq_left hle).symm ▸ hcd
        exact_mod_cast h1
      · dsimp only [δ]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]; ring
    · refine ⟨-((L - δ.val : ℕ) : ℤ), ?_, ?_⟩
      · rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
        have h1 : L - δ.val ≤ q := by
          unfold Whitney.coordDist at hcd
          dsimp only [δ] at hle ⊢
          omega
        exact_mod_cast h1
      · have hleL : δ.val ≤ L := (ZMod.val_lt δ).le
        rw [Int.cast_neg, Int.cast_natCast, Nat.cast_sub hleL, ZMod.natCast_self,
          ZMod.natCast_zmod_val]
        dsimp only [δ]; ring
  choose u_off hu_bd hu_eq using hu_coord
  have hx_enl_a : x ∈ enlarged d L q a :=
    mem_enlarged_of_offset ha_cor D.positive D.divides hqL hya u_off hu_bd
      (funext fun j => hu_eq j)
  obtain ⟨a', ha'_f, hxa'⟩ := Finset.mem_biUnion.mp hx_enl_a
  obtain ⟨ha'_cor, ha'a⟩ := Finset.mem_filter.mp ha'_f
  have ha'z : torusMaxDist a' z ≤ 2 * q := by
    have ht := Whitney.torusMaxDist_triangle a' a z
    omega
  exact Finset.mem_biUnion.mpr ⟨a', Finset.mem_filter.mpr ⟨ha'_cor, ha'z⟩, hxa'⟩

/-- **Equation (4.5) of Section 4.3 (Bad-Cell Mean Transfer from `rawPair` to `truncPair`):**
The conditional mean `β(Q) = labelMean ... (untruncBadCharge K η Ω_σ rawPair (enlarged d L q z))`
is bounded by `β'(Q) = labelMean ... (K.badCharge (η / 2) truncPair (enlarged d L q z))` plus
`360^d * cellBadConst d w η` times the local Equation (4.4) hole-outside-`Ω_σ` remainder on `5Q`. -/
theorem eq_4_5_badCharge_labelMean_le (d : Dim) :
    ∃ C₄₄ : ℝ, 0 < C₄₄ ∧
      ∀ (L q l N_read : ℕ) [NeZero L] [NeZero N_read] (_D : Grid d L q)
        {R w η τ₀ : ℝ} {u : Sites d L → Kind},
        2 ≤ N_read → 1 ≤ l → 2 * l ≤ q → q ≤ L → 20 * (2 * l + 2) ≤ L →
        0 < R → 0 < w → 1 ≤ w * R → 0 < η → 0 < τ₀ →
        21 * w * R + (Plaquette.loopLen d.toNat (2 * l) : ℝ) ≤ (q : ℝ) →
        ∀ (K : Cells d L R w) (v_law : Law (Sites d L)) {z : Sites d L},
        (∀ a ∈ enlargedCorners d L q 2 z, u a ≠ .void) →
        ∀ (f : Wave d L),
        let Y_zone := nonVoidZone d L q u
        labelMean d L l N_read v_law Y_zone f
          (fun v s ω =>
            untruncBadCharge K η (lowExchangeRegion d L l N_read τ₀ v Y_zone s)
              (rawPair d L l v (readWave d L l N_read v Y_zone s f) ω)
              (enlarged d L q z)) ≤
        labelMean d L l N_read v_law Y_zone f
          (fun v s ω =>
            K.badCharge (η / 2)
              (truncPair d L l v (lowExchangeRegion d L l N_read τ₀ v Y_zone s)
                (readWave d L l N_read v Y_zone s f) ω)
              (enlarged d L q z)) +
        (360 : ℝ) ^ d.toNat * cellBadConst d w η *
          ((C₄₄ / τ₀) * ((l : ℝ) / R) ^ 2 *
            (R ^ 2 * kinetic d (enlargedRegion d L q 2 z) f) +
           (13 / (τ₀ * (N_read : ℝ))) * occupation d (enlargedRegion d L q 2 z) f) := by
  obtain ⟨C₄₄, hC₄₄, hloc44⟩ := local_outside_lowExchange_le d
  refine ⟨C₄₄, hC₄₄, ?_⟩
  intro L q l N_read _ _ D R w η τ₀ u hN hl h2lq hqL h20L hR hw hwR hη hτ₀ hscale
    K v_law z hnv f Y_zone
  let A₄ := thicken d (21 * w * R) (enlarged d L q z)
  let r_loop : ℝ := (Plaquette.loopLen d.toNat (2 * l) : ℝ)
  have hr_nn : 0 ≤ r_loop := Nat.cast_nonneg _
  have hwR_nn : 0 ≤ 21 * w * R := by positivity
  have hA₄_sub : A₄ ⊆ enlargedRegion d L q 2 z :=
    thicken_enlarged_subset_enlargedRegion_two D hqL hwR_nn (by linarith) z
  have hth_A₄_sub : thicken d r_loop A₄ ⊆ enlargedRegion d L q 2 z := by
    have h1 : thicken d r_loop A₄ ⊆ thicken d (21 * w * R + r_loop) (enlarged d L q z) := by
      intro x hx
      obtain ⟨_, y, hy, hxy⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, w₀, hw₀, hyw₀⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, w₀, hw₀, ?_⟩
      have ht : (torusMaxDist x w₀ : ℝ) ≤ (torusMaxDist x y : ℝ) + (torusMaxDist y w₀ : ℝ) := by
        exact_mod_cast Whitney.torusMaxDist_triangle x y w₀
      linarith
    exact h1.trans (thicken_enlarged_subset_enlargedRegion_two D hqL (by positivity) hscale z)
  have hC_nn : 0 ≤ (360 : ℝ) ^ d.toNat * cellBadConst d w η := by
    have := one_le_cellBadConst d hw.le hη
    positivity
  unfold labelMean
  have hv_each : ∀ v : Sites d L,
      (∑ s : Sites d L → ZMod N_read,
        ∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω *
          untruncBadCharge K η (lowExchangeRegion d L l N_read τ₀ v Y_zone s)
            (rawPair d L l v (readWave d L l N_read v Y_zone s f) ω) (enlarged d L q z)
          ∂allMeasure (Sites d L) (Sites d L)) ≤
      (∑ s : Sites d L → ZMod N_read,
        ∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω *
          K.badCharge (η / 2)
            (truncPair d L l v (lowExchangeRegion d L l N_read τ₀ v Y_zone s)
              (readWave d L l N_read v Y_zone s f) ω) (enlarged d L q z)
          ∂allMeasure (Sites d L) (Sites d L)) +
      (360 : ℝ) ^ d.toNat * cellBadConst d w η *
        ((C₄₄ / τ₀) * ((l : ℝ) / R) ^ 2 *
          (R ^ 2 * kinetic d (enlargedRegion d L q 2 z) f) +
         (13 / (τ₀ * (N_read : ℝ))) * occupation d (enlargedRegion d L q 2 z) f) := by
    intro v
    have hs_each : ∀ s : Sites d L → ZMod N_read,
        (∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω *
          untruncBadCharge K η (lowExchangeRegion d L l N_read τ₀ v Y_zone s)
            (rawPair d L l v (readWave d L l N_read v Y_zone s f) ω) (enlarged d L q z)
          ∂allMeasure (Sites d L) (Sites d L)) ≤
        (∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω *
          K.badCharge (η / 2)
            (truncPair d L l v (lowExchangeRegion d L l N_read τ₀ v Y_zone s)
              (readWave d L l N_read v Y_zone s f) ω) (enlarged d L q z)
          ∂allMeasure (Sites d L) (Sites d L)) +
        ((360 : ℝ) ^ d.toNat * cellBadConst d w η) *
          (∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω *
            (rawPair d L l v (readWave d L l N_read v Y_zone s f) ω).localTrace
              (A₄ \ lowExchangeRegion d L l N_read τ₀ v Y_zone s)
            ∂allMeasure (Sites d L) (Sites d L)) := by
      intro s
      let Ω_s := lowExchangeRegion d L l N_read τ₀ v Y_zone s
      let φ_s := readWave d L l N_read v Y_zone s f
      let μ_all := allMeasure (Sites d L) (Sites d L)
      have hi_lhs := integrable_spinLabelWeight_untruncBadCharge (l := l) K η v Ω_s
        (enlarged d L q z) φ_s
      have hi_tr := integrable_spinLabelWeight_badCharge (l := l) K (η / 2) v Ω_s
        (enlarged d L q z) φ_s
      have hi_out : Integrable
          (fun ω => spinLabelWeight d L l v φ_s ω *
            (rawPair d L l v φ_s ω).localTrace (A₄ \ Ω_s)) μ_all := by
        unfold Pair.localTrace
        simp_rw [Finset.mul_sum]
        refine integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun i _ => ?_
        have hmeas : Measurable fun ω => ((rawPair d L l v φ_s ω).Γ (x, i) (x, i)).re := by
          simpa only [rawPair_Γ, Function.comp_def] using
            Complex.continuous_re.measurable.comp
              (measurable_rawDensityMatrix (l := l) v φ_s (x, i) (x, i))
        refine ((integral_spinLabelWeight (d := d) (L := L) (l := l) v φ_s).1).mono'
          ((measurable_spinLabelWeight (l := l) v φ_s).mul hmeas).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => ?_)
        have h0 : 0 ≤ ((rawPair d L l v φ_s ω).Γ (x, i) (x, i)).re :=
          (Complex.nonneg_iff.mp ((rawPair d L l v φ_s ω).positive.diag_nonneg (i := (x, i)))).1
        have h1 : ((rawPair d L l v φ_s ω).Γ (x, i) (x, i)).re ≤ 1 :=
          (Finset.single_le_sum (fun j _ =>
            (Complex.nonneg_iff.mp ((rawPair d L l v φ_s ω).positive.diag_nonneg (i := (x, j)))).1)
            (Finset.mem_univ i)).trans ((rawPair d L l v φ_s ω).row_mass x)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (spinLabelWeight_nonneg (l := l) v φ_s ω),
          abs_of_nonneg h0]
        exact mul_le_of_le_one_right (spinLabelWeight_nonneg (l := l) v φ_s ω) h1
      have hmono :
          (∫ ω, spinLabelWeight d L l v φ_s ω *
            untruncBadCharge K η Ω_s (rawPair d L l v φ_s ω) (enlarged d L q z) ∂μ_all) ≤
          (∫ ω, ((spinLabelWeight d L l v φ_s ω *
              K.badCharge (η / 2) (truncPair d L l v Ω_s φ_s ω) (enlarged d L q z)) +
            ((360 : ℝ) ^ d.toNat * cellBadConst d w η) *
              (spinLabelWeight d L l v φ_s ω *
                (rawPair d L l v φ_s ω).localTrace (A₄ \ Ω_s))) ∂μ_all) :=
        integral_mono hi_lhs
          (hi_tr.add (hi_out.const_mul ((360 : ℝ) ^ d.toNat * cellBadConst d w η)))
          (fun ω => by
            dsimp only [Pi.add_apply]
            have hpt := mul_le_mul_of_nonneg_left
              (untruncBadCharge_pointwise_le (l := l) hR hw hwR hη K v Ω_s (enlarged d L q z) φ_s ω)
              (spinLabelWeight_nonneg (l := l) v φ_s ω)
            linarith only [hpt, show spinLabelWeight d L l v φ_s ω *
                (K.badCharge (η / 2) (truncPair d L l v Ω_s φ_s ω) (enlarged d L q z) +
                  (360 : ℝ) ^ d.toNat * cellBadConst d w η *
                    (rawPair d L l v φ_s ω).localTrace (A₄ \ Ω_s)) =
              spinLabelWeight d L l v φ_s ω *
                K.badCharge (η / 2) (truncPair d L l v Ω_s φ_s ω) (enlarged d L q z) +
              ((360 : ℝ) ^ d.toNat * cellBadConst d w η) *
                (spinLabelWeight d L l v φ_s ω *
                  (rawPair d L l v φ_s ω).localTrace (A₄ \ Ω_s)) by ring])
      rwa [integral_add hi_tr (hi_out.const_mul _), integral_const_mul] at hmono
    have hsum_s := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hs_each s
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_s
    have hread_A₄ : ∀ x ∈ A₄, isReadCell d L l v Y_zone (cellIdx l v x) :=
      fun x hx => isReadCell_of_mem_enlargedRegion D hl h2lq hqL hnv v (hA₄_sub hx)
    have hout := hloc44 L l N_read hN hl h20L hτ₀ hR (le_refl r_loop) v Y_zone A₄ hread_A₄ f
    have hkin_mono : kinetic d (thicken d r_loop A₄) f ≤ kinetic d (enlargedRegion d L q 2 z) f := by
      unfold kinetic
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ordCost_nonneg ..)
      intro e he
      obtain ⟨hp, hadj⟩ := Finset.mem_filter.mp he
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hth_A₄_sub h1, hth_A₄_sub h2⟩, hadj⟩
    have hocc_mono : occupation d A₄ f ≤ occupation d (enlargedRegion d L q 2 z) f := by
      unfold occupation
      refine Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_left hA₄_sub)
    have hout' :
        (∑ s : Sites d L → ZMod N_read,
          ∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω *
            (rawPair d L l v (readWave d L l N_read v Y_zone s f) ω).localTrace
              (A₄ \ lowExchangeRegion d L l N_read τ₀ v Y_zone s)
            ∂allMeasure (Sites d L) (Sites d L)) ≤
        (C₄₄ / τ₀) * ((l : ℝ) / R) ^ 2 *
          (R ^ 2 * kinetic d (enlargedRegion d L q 2 z) f) +
        (13 / (τ₀ * (N_read : ℝ))) * occupation d (enlargedRegion d L q 2 z) f := by
      have hk := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hkin_mono (sq_nonneg R))
        (show 0 ≤ (C₄₄ / τ₀) * ((l : ℝ) / R) ^ 2 by positivity)
      have ho := mul_le_mul_of_nonneg_left hocc_mono
        (show 0 ≤ 13 / (τ₀ * (N_read : ℝ)) by positivity)
      linarith only [hout, hk, ho]
    exact hsum_s.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hout' hC_nn))
  exact (v_law.mean_le fun v _ => hv_each v).trans
    (by rw [v_law.mean_add, v_law.mean_const])

/-- **Lemma 4.5 in the mean (`labelMean` form for `truncPair`):**
When all `q`-cubes at distance `≤ 2` from `z ∈ corners d L q` have leaf label `.full` and
`r_loop ≤ q`, the `labelMean` expectation of `K.emptyVolume η truncPair (enlarged d L q z)` is
bounded by `C (b + η / w^d) s₁^d * ‖f‖²` plus the `labelMean` bad-cell charges over neighbors of
`z` plus the local Equation (4.4) hole-outside-`Ω_σ` error on `7Q = enlargedRegion d L q 3 z`. -/
theorem emptyVolume_near_full_labelMean (d : Dim) :
    ∃ C₄₄ : ℝ, 0 < C₄₄ ∧
      ∀ (L q l N_read : ℕ) [NeZero L] [NeZero N_read] (D : Grid d L q)
        {J b R w η τ₀ : ℝ} {u : Sites d L → Kind},
        2 ≤ N_read → 1 ≤ l → 2 * l ≤ q → q ≤ L → 20 * (2 * l + 2) ≤ L →
        (Plaquette.loopLen d.toNat (2 * l) : ℝ) ≤ (q : ℝ) →
        0 < J → 0 ≤ b → R = polaronR d (4 / J) → 1 ≤ w → 0 ≤ η → 0 < τ₀ →
        ∀ (K : Cells d L R w), 4 * K.k ≤ 3 * q →
        ∀ (v_law : Law (Sites d L)) {z : Sites d L},
        z ∈ corners d L q →
        (∀ a ∈ enlargedCorners d L q 2 z, u a = .full) →
        ∀ {f : Wave d L},
        (∀ η_c, f η_c ≠ 0 → ∀ a ∈ corners d L q, D.fits J b (u a) a (holes η_c)) →
        let Y_zone := nonVoidZone d L q u
        let s₁ := (q : ℝ) / R
        labelMean d L l N_read v_law Y_zone f
          (fun v s ω =>
            K.emptyVolume η
              (truncPair d L l v (lowExchangeRegion d L l N_read τ₀ v Y_zone s)
                (readWave d L l N_read v Y_zone s f) ω)
              (enlarged d L q z)) ≤
        ((2 : ℝ) ^ d.toNat * 3 ^ d.toNat * b +
          ((2 : ℝ) ^ d.toNat / rhoStarConst d) * (40 / w) ^ d.toNat * η) * s₁ ^ d.toNat * nsq f +
        ((2 : ℝ) ^ d.toNat / rhoStarConst d) *
          (∑ a ∈ enlargedCorners d L q 1 z,
            labelMean d L l N_read v_law Y_zone f
              (fun v s ω =>
                K.badCharge η
                  (truncPair d L l v (lowExchangeRegion d L l N_read τ₀ v Y_zone s)
                    (readWave d L l N_read v Y_zone s f) ω)
                  (enlarged d L q a))) +
        ((2 : ℝ) ^ d.toNat / rhoStarConst d) *
          ((C₄₄ / τ₀) * ((l : ℝ) / R) ^ 2 *
            (R ^ 2 * kinetic d (enlargedRegion d L q 3 z) f) +
           (13 / (τ₀ * (N_read : ℝ))) * occupation d (enlargedRegion d L q 2 z) f) := by
  obtain ⟨C₄₄, hC₄₄, hloc44⟩ := local_outside_lowExchange_le d
  refine ⟨C₄₄, hC₄₄, ?_⟩
  intro L q l N_read _ _ D J b R w η τ₀ u hN hl h2lq hqL h20L hloop_q
    hJ hb hR_eq hw hη hτ₀ K hkq v_law z hz hfull2 f hfits Y_zone s₁
  have hR : 0 < R := hR_eq ▸ polaronR_pos d (show 0 < 4 / J by positivity)
  have hρ_pos := Sec1.rhoStarConst_pos d
  have hfull1 : ∀ a ∈ enlargedCorners d L q 1 z, u a = .full := fun a ha => by
    obtain ⟨ha_c, had⟩ := Finset.mem_filter.mp ha
    exact hfull2 a (Finset.mem_filter.mpr ⟨ha_c, by omega⟩)
  have hnv2 : ∀ a ∈ enlargedCorners d L q 2 z, u a ≠ .void := fun a ha => by
    rw [hfull2 a ha]; decide
  let r_loop : ℝ := (Plaquette.loopLen d.toNat (2 * l) : ℝ)
  let Y₂ := enlargedRegion d L q 2 z
  have hth_Y₂_sub : thicken d r_loop Y₂ ⊆ enlargedRegion d L q 3 z := by
    intro x hx
    obtain ⟨_, y, hy, hxy⟩ := Finset.mem_filter.mp hx
    obtain ⟨a, ha_ec, hya⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨ha_cor, haz⟩ := Finset.mem_filter.mp ha_ec
    have hxy_nat : torusMaxDist x y ≤ q := by
      have : (torusMaxDist x y : ℝ) ≤ (q : ℝ) := hxy.trans hloop_q
      exact_mod_cast this
    have hu_coord : ∀ j : Fin d.toNat, ∃ u_j : ℤ,
        |u_j| ≤ (q : ℤ) ∧ x j = y j + (u_j : ZMod L) := by
      intro j
      have hcd : Whitney.coordDist (x j) (y j) ≤ q :=
        (Whitney.coordDist_le_torusMaxDist x y j).trans hxy_nat
      let δ : ZMod L := x j - y j
      by_cases hle : δ.val ≤ L - δ.val
      · refine ⟨(δ.val : ℤ), ?_, ?_⟩
        · rw [abs_of_nonneg (Nat.cast_nonneg _)]
          have h1 : δ.val ≤ q := (min_eq_left hle).symm ▸ hcd
          exact_mod_cast h1
        · dsimp only [δ]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]; ring
      · refine ⟨-((L - δ.val : ℕ) : ℤ), ?_, ?_⟩
        · rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
          have h1 : L - δ.val ≤ q := by
            unfold Whitney.coordDist at hcd
            dsimp only [δ] at hle ⊢
            omega
          exact_mod_cast h1
        · have hleL : δ.val ≤ L := (ZMod.val_lt δ).le
          rw [Int.cast_neg, Int.cast_natCast, Nat.cast_sub hleL, ZMod.natCast_self,
            ZMod.natCast_zmod_val]
          dsimp only [δ]; ring
    choose u_off hu_bd hu_eq using hu_coord
    have hx_enl_a : x ∈ enlarged d L q a :=
      mem_enlarged_of_offset ha_cor D.positive D.divides hqL hya u_off hu_bd
        (funext fun j => hu_eq j)
    obtain ⟨a', ha'_f, hxa'⟩ := Finset.mem_biUnion.mp hx_enl_a
    obtain ⟨ha'_cor, ha'a⟩ := Finset.mem_filter.mp ha'_f
    have ha'z : torusMaxDist a' z ≤ 3 * q := by
      have ht := Whitney.torusMaxDist_triangle a' a z
      omega
    exact Finset.mem_biUnion.mpr ⟨a', Finset.mem_filter.mpr ⟨ha'_cor, ha'z⟩, hxa'⟩
  let C_const : ℝ := ((2 : ℝ) ^ d.toNat * 3 ^ d.toNat * b +
    ((2 : ℝ) ^ d.toNat / rhoStarConst d) * (40 / w) ^ d.toNat * η) * s₁ ^ d.toNat
  let α_fac : ℝ := (2 : ℝ) ^ d.toNat / rhoStarConst d
  have hα_nn : 0 ≤ α_fac := by dsimp only [α_fac]; positivity
  unfold labelMean
  have hv_each : ∀ v : Sites d L,
      (∑ s : Sites d L → ZMod N_read,
        ∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω *
          K.emptyVolume η
            (truncPair d L l v (lowExchangeRegion d L l N_read τ₀ v Y_zone s)
              (readWave d L l N_read v Y_zone s f) ω) (enlarged d L q z)
          ∂allMeasure (Sites d L) (Sites d L)) ≤
      C_const * nsq f +
      α_fac *
        (∑ a ∈ enlargedCorners d L q 1 z,
          ∑ s : Sites d L → ZMod N_read,
            ∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω *
              K.badCharge η
                (truncPair d L l v (lowExchangeRegion d L l N_read τ₀ v Y_zone s)
                  (readWave d L l N_read v Y_zone s f) ω) (enlarged d L q a)
              ∂allMeasure (Sites d L) (Sites d L)) +
      α_fac *
        ((C₄₄ / τ₀) * ((l : ℝ) / R) ^ 2 *
          (R ^ 2 * kinetic d (enlargedRegion d L q 3 z) f) +
         (13 / (τ₀ * (N_read : ℝ))) * occupation d Y₂ f) := by
    intro v
    have hs_each : ∀ s : Sites d L → ZMod N_read,
        (∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω *
          K.emptyVolume η
            (truncPair d L l v (lowExchangeRegion d L l N_read τ₀ v Y_zone s)
              (readWave d L l N_read v Y_zone s f) ω) (enlarged d L q z)
          ∂allMeasure (Sites d L) (Sites d L)) ≤
        C_const * ‖readAmp d L l N_read v Y_zone s f‖ ^ 2 +
        α_fac *
          (∑ a ∈ enlargedCorners d L q 1 z,
            ∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω *
              K.badCharge η
                (truncPair d L l v (lowExchangeRegion d L l N_read τ₀ v Y_zone s)
                  (readWave d L l N_read v Y_zone s f) ω) (enlarged d L q a)
              ∂allMeasure (Sites d L) (Sites d L)) +
        α_fac *
          (∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω *
            (rawPair d L l v (readWave d L l N_read v Y_zone s f) ω).localTrace
              (Y₂ \ lowExchangeRegion d L l N_read τ₀ v Y_zone s)
            ∂allMeasure (Sites d L) (Sites d L)) := by
      intro s
      let Ω_s := lowExchangeRegion d L l N_read τ₀ v Y_zone s
      let φ_s := readWave d L l N_read v Y_zone s f
      let μ_all := allMeasure (Sites d L) (Sites d L)
      have hi_emp := integrable_spinLabelWeight_emptyVolume (l := l) hR K η v Ω_s
        (enlarged d L q z) φ_s
      have hi_const := ((integral_spinLabelWeight (d := d) (L := L) (l := l) v φ_s).1).mul_const
        C_const
      have hi_bad : ∀ a ∈ enlargedCorners d L q 1 z,
          Integrable (fun ω => spinLabelWeight d L l v φ_s ω *
            K.badCharge η (truncPair d L l v Ω_s φ_s ω) (enlarged d L q a)) μ_all :=
        fun a _ => integrable_spinLabelWeight_badCharge (l := l) K η v Ω_s (enlarged d L q a) φ_s
      have hi_bad_sum := integrable_finsetSum (enlargedCorners d L q 1 z) hi_bad
      have hi_out : Integrable
          (fun ω => spinLabelWeight d L l v φ_s ω *
            (rawPair d L l v φ_s ω).localTrace (Y₂ \ Ω_s)) μ_all := by
        unfold Pair.localTrace
        simp_rw [Finset.mul_sum]
        refine integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun i _ => ?_
        have hmeas : Measurable fun ω => ((rawPair d L l v φ_s ω).Γ (x, i) (x, i)).re := by
          simpa only [rawPair_Γ, Function.comp_def] using
            Complex.continuous_re.measurable.comp
              (measurable_rawDensityMatrix (l := l) v φ_s (x, i) (x, i))
        refine ((integral_spinLabelWeight (d := d) (L := L) (l := l) v φ_s).1).mono'
          ((measurable_spinLabelWeight (l := l) v φ_s).mul hmeas).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => ?_)
        have h0 : 0 ≤ ((rawPair d L l v φ_s ω).Γ (x, i) (x, i)).re :=
          (Complex.nonneg_iff.mp ((rawPair d L l v φ_s ω).positive.diag_nonneg (i := (x, i)))).1
        have h1 : ((rawPair d L l v φ_s ω).Γ (x, i) (x, i)).re ≤ 1 :=
          (Finset.single_le_sum (fun j _ =>
            (Complex.nonneg_iff.mp ((rawPair d L l v φ_s ω).positive.diag_nonneg (i := (x, j)))).1)
            (Finset.mem_univ i)).trans ((rawPair d L l v φ_s ω).row_mass x)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (spinLabelWeight_nonneg (l := l) v φ_s ω),
          abs_of_nonneg h0]
        exact mul_le_of_le_one_right (spinLabelWeight_nonneg (l := l) v φ_s ω) h1
      have hi_12 : Integrable
          (fun ω => spinLabelWeight d L l v φ_s ω * C_const +
            α_fac * ∑ a ∈ enlargedCorners d L q 1 z,
              spinLabelWeight d L l v φ_s ω *
                K.badCharge η (truncPair d L l v Ω_s φ_s ω) (enlarged d L q a)) μ_all :=
        hi_const.add (hi_bad_sum.const_mul α_fac)
      have hmono :
          (∫ ω, spinLabelWeight d L l v φ_s ω *
            K.emptyVolume η (truncPair d L l v Ω_s φ_s ω) (enlarged d L q z) ∂μ_all) ≤
          (∫ ω, ((spinLabelWeight d L l v φ_s ω * C_const +
              α_fac * ∑ a ∈ enlargedCorners d L q 1 z,
                spinLabelWeight d L l v φ_s ω *
                  K.badCharge η (truncPair d L l v Ω_s φ_s ω) (enlarged d L q a)) +
            α_fac * (spinLabelWeight d L l v φ_s ω *
              (rawPair d L l v φ_s ω).localTrace (Y₂ \ Ω_s))) ∂μ_all) :=
        integral_mono hi_emp (hi_12.add (hi_out.const_mul α_fac))
          (fun ω => by
            simpa only [Pi.add_apply, Finset.sum_apply, C_const, α_fac, Y₂, Ω_s, φ_s] using
              spinLabelWeight_mul_emptyVolume_near_full_le D hqL hJ hb hR_eq hw hη K hkq hfits
                hz hfull1 v Y_zone Ω_s s ω)
      rw [integral_add hi_12 (hi_out.const_mul α_fac),
        integral_add hi_const (hi_bad_sum.const_mul α_fac),
        integral_mul_const, (integral_spinLabelWeight (l := l) v φ_s).2,
        ← norm_readAmp_sq_eq_nsq, mul_comm _ C_const,
        integral_const_mul, integral_finsetSum _ hi_bad, integral_const_mul] at hmono
      exact hmono
    have hsum_s := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hs_each s
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_readAmp_norm_sq hN] at hsum_s
    rw [Finset.sum_comm (s := Finset.univ) (t := enlargedCorners d L q 1 z)] at hsum_s
    have hread_Y₂ : ∀ x ∈ Y₂, isReadCell d L l v Y_zone (cellIdx l v x) :=
      fun x hx => isReadCell_of_mem_enlargedRegion D hl h2lq hqL hnv2 v hx
    have hout := hloc44 L l N_read hN hl h20L hτ₀ hR (le_refl r_loop) v Y_zone Y₂ hread_Y₂ f
    have hkin_mono : kinetic d (thicken d r_loop Y₂) f ≤ kinetic d (enlargedRegion d L q 3 z) f := by
      unfold kinetic
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ordCost_nonneg ..)
      intro e he
      obtain ⟨hp, hadj⟩ := Finset.mem_filter.mp he
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hth_Y₂_sub h1, hth_Y₂_sub h2⟩, hadj⟩
    have hout' :
        (∑ s : Sites d L → ZMod N_read,
          ∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω *
            (rawPair d L l v (readWave d L l N_read v Y_zone s f) ω).localTrace
              (Y₂ \ lowExchangeRegion d L l N_read τ₀ v Y_zone s)
            ∂allMeasure (Sites d L) (Sites d L)) ≤
        (C₄₄ / τ₀) * ((l : ℝ) / R) ^ 2 *
          (R ^ 2 * kinetic d (enlargedRegion d L q 3 z) f) +
        (13 / (τ₀ * (N_read : ℝ))) * occupation d Y₂ f := by
      have hk := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hkin_mono (sq_nonneg R))
        (show 0 ≤ (C₄₄ / τ₀) * ((l : ℝ) / R) ^ 2 by positivity)
      linarith only [hout, hk]
    exact hsum_s.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hout' hα_nn))
  refine (v_law.mean_le fun v _ => hv_each v).trans (le_of_eq ?_)
  rw [v_law.mean_add, v_law.mean_add, v_law.mean_const, v_law.mean_const,
    v_law.mean_scale, v_law.mean_sum]

/-- Corollary of `emptyVolume_near_full_labelMean` and `untruncEmptyVolume_le_emptyVolume`:
the same mean upper bound holds directly for the Part II untruncated empty-cell volume
`untruncEmptyVolume K η Ω_σ rawPair (enlarged d L q z)`. -/
theorem untruncEmptyVolume_near_full_labelMean (d : Dim) :
    ∃ C₄₄ : ℝ, 0 < C₄₄ ∧
      ∀ (L q l N_read : ℕ) [NeZero L] [NeZero N_read] (D : Grid d L q)
        {J b R w η τ₀ : ℝ} {u : Sites d L → Kind},
        2 ≤ N_read → 1 ≤ l → 2 * l ≤ q → q ≤ L → 20 * (2 * l + 2) ≤ L →
        (Plaquette.loopLen d.toNat (2 * l) : ℝ) ≤ (q : ℝ) →
        0 < J → 0 ≤ b → R = polaronR d (4 / J) → 1 ≤ w → 0 ≤ η → 0 < τ₀ →
        ∀ (K : Cells d L R w), 4 * K.k ≤ 3 * q →
        ∀ (v_law : Law (Sites d L)) {z : Sites d L},
        z ∈ corners d L q →
        (∀ a ∈ enlargedCorners d L q 2 z, u a = .full) →
        ∀ {f : Wave d L},
        (∀ η_c, f η_c ≠ 0 → ∀ a ∈ corners d L q, D.fits J b (u a) a (holes η_c)) →
        let Y_zone := nonVoidZone d L q u
        let s₁ := (q : ℝ) / R
        labelMean d L l N_read v_law Y_zone f
          (fun v s ω =>
            untruncEmptyVolume K η (lowExchangeRegion d L l N_read τ₀ v Y_zone s)
              (rawPair d L l v (readWave d L l N_read v Y_zone s f) ω)
              (enlarged d L q z)) ≤
        ((2 : ℝ) ^ d.toNat * 3 ^ d.toNat * b +
          ((2 : ℝ) ^ d.toNat / rhoStarConst d) * (40 / w) ^ d.toNat * η) * s₁ ^ d.toNat * nsq f +
        ((2 : ℝ) ^ d.toNat / rhoStarConst d) *
          (∑ a ∈ enlargedCorners d L q 1 z,
            labelMean d L l N_read v_law Y_zone f
              (fun v s ω =>
                K.badCharge η
                  (truncPair d L l v (lowExchangeRegion d L l N_read τ₀ v Y_zone s)
                    (readWave d L l N_read v Y_zone s f) ω)
                  (enlarged d L q a))) +
        ((2 : ℝ) ^ d.toNat / rhoStarConst d) *
          ((C₄₄ / τ₀) * ((l : ℝ) / R) ^ 2 *
            (R ^ 2 * kinetic d (enlargedRegion d L q 3 z) f) +
           (13 / (τ₀ * (N_read : ℝ))) * occupation d (enlargedRegion d L q 2 z) f) := by
  obtain ⟨C₄₄, hC₄₄, hlem⟩ := emptyVolume_near_full_labelMean d
  refine ⟨C₄₄, hC₄₄, ?_⟩
  intro L q l N_read _ _ D J b R w η τ₀ u hN hl h2lq hqL h20L hloop_q
    hJ hb hR_eq hw hη hτ₀ K hkq v_law z hz hfull2 f hfits Y_zone s₁
  have hR : 0 < R := hR_eq ▸ polaronR_pos d (show 0 < 4 / J by positivity)
  have hle_trunc :
      labelMean d L l N_read v_law Y_zone f
        (fun v s ω =>
          untruncEmptyVolume K η (lowExchangeRegion d L l N_read τ₀ v Y_zone s)
            (rawPair d L l v (readWave d L l N_read v Y_zone s f) ω)
            (enlarged d L q z)) ≤
      labelMean d L l N_read v_law Y_zone f
        (fun v s ω =>
          K.emptyVolume η
            (truncPair d L l v (lowExchangeRegion d L l N_read τ₀ v Y_zone s)
              (readWave d L l N_read v Y_zone s f) ω)
            (enlarged d L q z)) := by
    unfold labelMean
    refine v_law.mean_le fun v _ => Finset.sum_le_sum fun s _ => ?_
    let Ω_s := lowExchangeRegion d L l N_read τ₀ v Y_zone s
    let φ_s := readWave d L l N_read v Y_zone s f
    exact integral_mono
      (integrable_spinLabelWeight_untruncEmptyVolume (l := l) hR K η v Ω_s (enlarged d L q z) φ_s)
      (integrable_spinLabelWeight_emptyVolume (l := l) hR K η v Ω_s (enlarged d L q z) φ_s)
      (fun ω => mul_le_mul_of_nonneg_left
        (untruncEmptyVolume_le_emptyVolume (l := l) hR.le K η v Ω_s φ_s ω (enlarged d L q z))
        (spinLabelWeight_nonneg (l := l) v φ_s ω))
  exact hle_trunc.trans (hlem L q l N_read D hN hl h2lq hqL h20L hloop_q
    hJ hb hR_eq hw hη hτ₀ K hkq v_law hz hfull2 hfits)

end CellTypesAndEq45

/-! ### Part 2: Trigonometric high-kinetic cutoffs `(hotPsi, hotPsiTilde)` (Sections 4.4 & 6) -/

section HighKineticCutoff

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Lipschitz angle `θ(x) ∈ [0, π / 2]` equal to `π / 2` on `U` and `0` at torus distance `≥ q / 2`
from `U` (and identically `0` when `U = ∅`). -/
def hotAngle (q : ℕ) (U : Region d L) (x : Sites d L) : ℝ :=
  if U.Nonempty then
    (Real.pi / 2) * max 0 (min 1 (1 - 2 * (Whitney.torusDist U x : ℝ) / (q : ℝ)))
  else 0

/-- Retained exterior cutoff `ψ_r = cos θ` of Sections 4.4 and 6. -/
def hotPsi (q : ℕ) (U : Region d L) (x : Sites d L) : ℝ :=
  Real.cos (hotAngle q U x)

/-- High-kinetic cutoff `ψ̃_r = sin θ` of Sections 4.4 and 6, equal to `1` on `U` and `0` at
distance `≥ q / 2` from `U`. -/
def hotPsiTilde (q : ℕ) (U : Region d L) (x : Sites d L) : ℝ :=
  Real.sin (hotAngle q U x)

omit [NeZero L] in
lemma hotAngle_mem_Icc (q : ℕ) (U : Region d L) (x : Sites d L) :
    hotAngle q U x ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
  unfold hotAngle
  have hpi : 0 ≤ Real.pi / 2 := by positivity
  split_ifs
  · refine ⟨mul_nonneg hpi (le_max_left _ _), ?_⟩
    have hle1 : max (0 : ℝ) (min 1 (1 - 2 * (Whitney.torusDist U x : ℝ) / (q : ℝ))) ≤ 1 :=
      max_le zero_le_one (min_le_left _ _)
    exact mul_le_of_le_one_right hpi hle1
  · exact ⟨le_rfl, hpi⟩

omit [NeZero L] in
lemma hotPsi_mem_Icc (q : ℕ) (U : Region d L) (x : Sites d L) :
    hotPsi q U x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold hotPsi
  have hθ := hotAngle_mem_Icc q U x
  exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩,
    Real.cos_le_one _⟩

omit [NeZero L] in
lemma hotPsiTilde_mem_Icc (q : ℕ) (U : Region d L) (x : Sites d L) :
    hotPsiTilde q U x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold hotPsiTilde
  have hθ := hotAngle_mem_Icc q U x
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]),
    Real.sin_le_one _⟩

omit [NeZero L] in
@[simp] lemma hotPsi_sq_add_hotPsiTilde_sq (q : ℕ) (U : Region d L) (x : Sites d L) :
    hotPsi q U x ^ 2 + hotPsiTilde q U x ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq (hotAngle q U x)

omit [NeZero L] in
lemma hotPsiTilde_eq_one_of_mem {q : ℕ} {U : Region d L} {x : Sites d L} (hx : x ∈ U) :
    hotPsiTilde q U x = 1 := by
  have hne : U.Nonempty := ⟨x, hx⟩
  have hd0 : Whitney.torusDist U x = 0 := Whitney.torusDist_eq_zero_of_mem hx
  unfold hotPsiTilde hotAngle
  simp [hne, hd0]

omit [NeZero L] in
lemma hotPsi_eq_zero_of_mem {q : ℕ} {U : Region d L} {x : Sites d L} (hx : x ∈ U) :
    hotPsi q U x = 0 := by
  have hne : U.Nonempty := ⟨x, hx⟩
  have hd0 : Whitney.torusDist U x = 0 := Whitney.torusDist_eq_zero_of_mem hx
  unfold hotPsi hotAngle
  simp [hne, hd0]

omit [NeZero L] in
lemma hotAngle_eq_zero_of_le_dist {q : ℕ} (hq : 0 < q) {U : Region d L} {x : Sites d L}
    (hdist : ¬U.Nonempty ∨ (q : ℝ) ≤ 2 * (Whitney.torusDist U x : ℝ)) :
    hotAngle q U x = 0 := by
  unfold hotAngle
  by_cases hne : U.Nonempty
  · simp only [hne, ↓reduceIte]
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
    have hge1 : 1 ≤ 2 * (Whitney.torusDist U x : ℝ) / (q : ℝ) :=
      (one_le_div hq_pos).mpr (hdist.resolve_left (not_not.mpr hne))
    have hle0 : min (1 : ℝ) (1 - 2 * (Whitney.torusDist U x : ℝ) / (q : ℝ)) ≤ 0 :=
      (min_le_right _ _).trans (by linarith)
    rw [max_eq_left hle0, mul_zero]
  · simp [hne]

omit [NeZero L] in
lemma hotPsiTilde_eq_zero_of_le_dist {q : ℕ} (hq : 0 < q) {U : Region d L} {x : Sites d L}
    (hdist : ¬U.Nonempty ∨ (q : ℝ) ≤ 2 * (Whitney.torusDist U x : ℝ)) :
    hotPsiTilde q U x = 0 := by
  unfold hotPsiTilde; rw [hotAngle_eq_zero_of_le_dist hq hdist, Real.sin_zero]

omit [NeZero L] in
lemma hotPsi_eq_one_of_le_dist {q : ℕ} (hq : 0 < q) {U : Region d L} {x : Sites d L}
    (hdist : ¬U.Nonempty ∨ (q : ℝ) ≤ 2 * (Whitney.torusDist U x : ℝ)) :
    hotPsi q U x = 1 := by
  unfold hotPsi; rw [hotAngle_eq_zero_of_le_dist hq hdist, Real.cos_zero]

lemma abs_hotAngle_sub_le {q : ℕ} (hq : 0 < q) (U : Region d L) (x y : Sites d L) :
    |hotAngle q U y - hotAngle q U x| ≤ (Real.pi / (q : ℝ)) * (torusMaxDist x y : ℝ) := by
  unfold hotAngle
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  by_cases hne : U.Nonempty
  · simp only [hne, ↓reduceIte, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 2)]
    have hclamp : ∀ a b : ℝ, |max (0 : ℝ) (min 1 a) - max (0 : ℝ) (min 1 b)| ≤ |a - b| := by
      intro a b
      have h1 : ∀ u v : ℝ, |max (0 : ℝ) u - max (0 : ℝ) v| ≤ |u - v| := by
        intro u v
        rw [abs_le]; constructor <;>
          rcases le_total (0 : ℝ) u with hu | hu <;> rcases le_total (0 : ℝ) v with hv | hv
        all_goals
          try rw [max_eq_right hu]
          try rw [max_eq_left hu]
          try rw [max_eq_right hv]
          try rw [max_eq_left hv]
          linarith [le_abs_self (u - v), neg_le_abs (u - v)]
      have h2 : ∀ u v : ℝ, |min (1 : ℝ) u - min (1 : ℝ) v| ≤ |u - v| := by
        intro u v
        rw [abs_le]; constructor <;>
          rcases le_total (1 : ℝ) u with hu | hu <;> rcases le_total (1 : ℝ) v with hv | hv
        all_goals
          try rw [min_eq_left hu]
          try rw [min_eq_right hu]
          try rw [min_eq_left hv]
          try rw [min_eq_right hv]
          linarith [le_abs_self (u - v), neg_le_abs (u - v)]
      exact (h1 _ _).trans (h2 a b)
    have hdiff : |(1 - 2 * (Whitney.torusDist U y : ℝ) / (q : ℝ)) -
        (1 - 2 * (Whitney.torusDist U x : ℝ) / (q : ℝ))| =
        (2 / (q : ℝ)) * |(Whitney.torusDist U x : ℝ) - (Whitney.torusDist U y : ℝ)| := by
      rw [show (1 - 2 * (Whitney.torusDist U y : ℝ) / (q : ℝ)) -
          (1 - 2 * (Whitney.torusDist U x : ℝ) / (q : ℝ)) =
        (2 / (q : ℝ)) * ((Whitney.torusDist U x : ℝ) - (Whitney.torusDist U y : ℝ)) by ring,
        abs_mul, abs_of_pos (by positivity)]
    calc
      (Real.pi / 2) *
          |max 0 (min 1 (1 - 2 * (Whitney.torusDist U y : ℝ) / (q : ℝ))) -
           max 0 (min 1 (1 - 2 * (Whitney.torusDist U x : ℝ) / (q : ℝ)))|
        ≤ (Real.pi / 2) *
            ((2 / (q : ℝ)) * |(Whitney.torusDist U x : ℝ) - (Whitney.torusDist U y : ℝ)|) :=
          mul_le_mul_of_nonneg_left ((hclamp _ _).trans_eq hdiff) (by positivity)
      _ ≤ (Real.pi / 2) * ((2 / (q : ℝ)) * (torusMaxDist x y : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Whitney.abs_torusDist_sub_le U x y) (by positivity))
            (by positivity)
      _ = (Real.pi / (q : ℝ)) * (torusMaxDist x y : ℝ) := by ring
  · simp only [hne, ↓reduceIte, sub_self, abs_zero]
    positivity

lemma abs_hotPsi_sub_le_of_adj {q : ℕ} (hq : 0 < q) (U : Region d L)
    {x y : Sites d L} (hadj : (torusGraph d.toNat L).Adj x y) :
    |hotPsi q U y - hotPsi q U x| ≤ Real.pi / (q : ℝ) ∧
      |hotPsiTilde q U y - hotPsiTilde q U x| ≤ Real.pi / (q : ℝ) := by
  have hθ := abs_hotAngle_sub_le hq U x y
  rw [Whitney.torusMaxDist_of_adj hadj, Nat.cast_one, mul_one] at hθ
  exact ⟨(Real.abs_cos_sub_cos_le _ _).trans hθ, (Real.abs_sin_sub_sin_le _ _).trans hθ⟩

/-- On the hot set `U`, `hotPsiTilde q U = 1`, so `weightedKinetic d R (hotPsiTilde q U) f`
dominates the full rescaled kinetic energy `R^2 * kinetic d U f` (Section 6 Step 1, Eq. 6.2). -/
theorem kinetic_le_weightedKinetic_hotPsiTilde (q : ℕ) (R : ℝ) (U : Region d L) (f : Wave d L) :
    R ^ 2 * kinetic d U f ≤ weightedKinetic d R (hotPsiTilde q U) f := by
  unfold kinetic weightedKinetic
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg R)
  have hsub : bonds d L U ⊆ bonds d L Finset.univ := by
    intro e he
    obtain ⟨_, hadj⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hadj⟩
  calc
    ∑ e ∈ bonds d L U, ordCost (stdSign _) e.1 e.2 f
      = ∑ e ∈ bonds d L U, weightedOrdCost (stdSign _) (hotPsiTilde q U) e.1 e.2 f := by
          refine Finset.sum_congr rfl fun e he => ?_
          obtain ⟨hp, _⟩ := Finset.mem_filter.mp he
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
          have hx1 := hotPsiTilde_eq_one_of_mem (q := q) h1
          have hy1 := hotPsiTilde_eq_one_of_mem (q := q) h2
          unfold weightedOrdCost ordCost
          refine Finset.sum_congr rfl fun η _ => ?_
          rw [hx1, hy1]
          split_ifs <;> simp
    _ ≤ ∑ e ∈ bonds d L Finset.univ, weightedOrdCost (stdSign _) (hotPsiTilde q U) e.1 e.2 f :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => weightedOrdCost_nonneg ..

end HighKineticCutoff

/-! ### Auxiliary regular partition with uniform translation

This variant has weights proportional to `(r+1)²(q-r)²` and a translated regular grid.
The surface in Sections 4 and 8 instead uses `CellSurface.section8Law` with quartic
weights `r²(q-r)²` and independently perturbed endpoints. The regular-grid calculation
alone does not justify any assertion about two distinct ends in that law. -/

section SnappedRandomSurface

/-- Pushforward of a finite probability law `μ : Law α` along `g : α → β`. -/
def pushLaw {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : Law α) (g : α → β) : Law β where
  weight b := ∑ a : α, if g a = b then μ.weight a else 0
  nonnegative b := Finset.sum_nonneg fun a _ => by
    split_ifs
    · exact μ.nonnegative a
    · exact le_rfl
  total := by
    rw [Finset.sum_comm]
    have h1 : ∀ a : α, (∑ b : β, if g a = b then μ.weight a else 0) = μ.weight a := fun a => by
      simp
    simp_rw [h1]
    exact μ.total

lemma pushLaw_mean {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : Law α) (g : α → β) (F : β → ℝ) :
    (pushLaw μ g).mean F = μ.mean (fun a => F (g a)) := by
  unfold Law.mean pushLaw
  dsimp only
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (g a) (fun b _ hb => by simp [hb.symm]) (by simp)]
  simp

lemma exists_of_pushLaw_weight_pos {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    {μ : Law α} {g : α → β} {b : β} (hb : 0 < (pushLaw μ g).weight b) :
    ∃ a : α, 0 < μ.weight a ∧ g a = b := by
  by_contra hall
  push Not at hall
  have h0 : (pushLaw μ g).weight b = 0 := by
    unfold pushLaw; dsimp only
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs with hga
    · exact le_antisymm (by_contra fun hpos => by
        have hp : 0 < μ.weight a := lt_of_not_ge hpos
        exact hall a hp hga) (μ.nonnegative a)
    · rfl
  linarith

/-! #### 1D discrete `t^2 (1 - t)^2` shift law `tauWeight1D` and CDF `tauCum1D` -/

/-- Unnormalized 1D discrete weight `((r + 1) * (q - r))^2` on `Fin q` modelling `t^2 (1 - t)^2`. -/
def tauWeight1D (q : ℕ) (r : Fin q) : ℝ :=
  (((r.val + 1) * (q - r.val) : ℕ) : ℝ) ^ 2

/-- Normalization constant `Z_q = ∑_{r < q} ((r + 1) * (q - r))^2`. -/
def tauTotal1D (q : ℕ) : ℝ :=
  ∑ r : Fin q, tauWeight1D q r

private lemma sum_range_succ_sq (n : ℕ) :
    6 * ∑ r ∈ Finset.range n, ((r : ℝ) + 1) ^ 2 =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add]
    push_cast
    linear_combination ih

private lemma sum_range_succ_cube (n : ℕ) :
    4 * ∑ r ∈ Finset.range n, ((r : ℝ) + 1) ^ 3 =
      (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add]
    push_cast
    linear_combination ih

private lemma sum_range_succ_fourth (n : ℕ) :
    30 * ∑ r ∈ Finset.range n, ((r : ℝ) + 1) ^ 4 =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (3 * (n : ℝ) ^ 2 + 3 * (n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add]
    push_cast
    linear_combination ih

lemma tauTotal1D_closed_form (q : ℕ) :
    30 * tauTotal1D q =
      (q : ℝ) * ((q : ℝ) + 1) * ((q : ℝ) + 2) * ((q : ℝ) ^ 2 + 2 * (q : ℝ) + 2) := by
  unfold tauTotal1D tauWeight1D
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => (((r + 1) * (q - r) : ℕ) : ℝ) ^ 2) q]
  have hexp : ∀ r ∈ Finset.range q,
      (((r + 1) * (q - r) : ℕ) : ℝ) ^ 2 =
        ((q : ℝ) + 1) ^ 2 * ((r : ℝ) + 1) ^ 2 -
          2 * ((q : ℝ) + 1) * ((r : ℝ) + 1) ^ 3 +
          ((r : ℝ) + 1) ^ 4 := by
    intro r hr
    have hr_lt : r < q := Finset.mem_range.mp hr
    rw [Nat.cast_mul, Nat.cast_sub hr_lt.le]
    push_cast; ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 := sum_range_succ_sq q
  have h2 := sum_range_succ_cube q
  have h3 := sum_range_succ_fourth q
  linear_combination 5 * ((q : ℝ) + 1) ^ 2 * h1 - 15 * ((q : ℝ) + 1) * h2 + h3

lemma tauTotal1D_bounds {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) ^ 5 / 30 ≤ tauTotal1D q ∧ tauTotal1D q ≤ (q : ℝ) ^ 5 ∧ 0 < tauTotal1D q := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hcf := tauTotal1D_closed_form q
  have hlo : (q : ℝ) ^ 5 / 30 ≤ tauTotal1D q := by
    have hdiff : 30 * tauTotal1D q - (q : ℝ) ^ 5 =
        5 * (q : ℝ) ^ 4 + 10 * (q : ℝ) ^ 3 + 10 * (q : ℝ) ^ 2 + 4 * (q : ℝ) := by
      linear_combination hcf
    have hnn : 0 ≤ 5 * (q : ℝ) ^ 4 + 10 * (q : ℝ) ^ 3 + 10 * (q : ℝ) ^ 2 + 4 * (q : ℝ) := by
      positivity
    linarith
  have hhi : tauTotal1D q ≤ (q : ℝ) ^ 5 := by
    unfold tauTotal1D tauWeight1D
    calc
      ∑ r : Fin q, (((r.val + 1) * (q - r.val) : ℕ) : ℝ) ^ 2
        ≤ ∑ _r : Fin q, ((q : ℝ) ^ 2) ^ 2 := by
          refine Finset.sum_le_sum fun r _ => ?_
          have h1 : (r.val + 1) * (q - r.val) ≤ q * q :=
            Nat.mul_le_mul r.isLt (Nat.sub_le q r.val)
          have h2 : (((r.val + 1) * (q - r.val) : ℕ) : ℝ) ≤ (q : ℝ) ^ 2 := by
            have : (((r.val + 1) * (q - r.val) : ℕ) : ℝ) ≤ ((q * q : ℕ) : ℝ) :=
              Nat.cast_le.mpr h1
            exact this.trans_eq (by push_cast; ring)
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
      _ = (q : ℝ) ^ 5 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  exact ⟨hlo, hhi, lt_of_lt_of_le (by positivity) hlo⟩

/-- Cumulative distribution function `G_0(k) = ℙ(τ_i < k)` of `tauWeight1D q` on `ℤ`. -/
def tauCum1D (q : ℕ) (k : ℤ) : ℝ :=
  (∑ r : Fin q, if (r.val : ℤ) < k then tauWeight1D q r else 0) / tauTotal1D q

lemma tauCum1D_eq_zero_of_nonpos (q : ℕ) {k : ℤ} (hk : k ≤ 0) :
    tauCum1D q k = 0 := by
  unfold tauCum1D
  have h0 : (∑ r : Fin q, if (r.val : ℤ) < k then tauWeight1D q r else 0) = 0 :=
    Finset.sum_eq_zero fun r _ => ite_eq_right (by omega)
  rw [h0, zero_div]

lemma tauCum1D_eq_one_of_ge {q : ℕ} (hq : 1 ≤ q) {k : ℤ} (hk : (q : ℤ) ≤ k) :
    tauCum1D q k = 1 := by
  unfold tauCum1D
  have hall : (∑ r : Fin q, if (r.val : ℤ) < k then tauWeight1D q r else 0) = tauTotal1D q := by
    unfold tauTotal1D
    refine Finset.sum_congr rfl fun r _ => ite_eq_left ?_
    have := r.isLt; omega
  rw [hall, div_self (tauTotal1D_bounds hq).2.2.ne']

lemma tauCum1D_mono {q : ℕ} (_hq : 1 ≤ q) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) :
    tauCum1D q k₁ ≤ tauCum1D q k₂ := by
  unfold tauCum1D
  have hZ : 0 ≤ tauTotal1D q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => ?_) hZ
  by_cases h1 : (r.val : ℤ) < k₁
  · have h2 : (r.val : ℤ) < k₂ := lt_of_lt_of_le h1 hk
    simp [h1, h2]
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl

lemma tauCum1D_mem_Icc {q : ℕ} (hq : 1 ≤ q) (k : ℤ) :
    tauCum1D q k ∈ Set.Icc (0 : ℝ) 1 := by
  rcases le_or_gt k 0 with hk0 | hk0
  · rw [tauCum1D_eq_zero_of_nonpos q hk0]; exact ⟨le_rfl, zero_le_one⟩
  · rcases le_or_gt (q : ℤ) k with hkq | hkq
    · rw [tauCum1D_eq_one_of_ge hq hkq]; exact ⟨zero_le_one, le_rfl⟩
    · refine ⟨?_, ?_⟩
      · simpa only [tauCum1D_eq_zero_of_nonpos q (le_refl 0)] using tauCum1D_mono hq hk0.le
      · simpa only [tauCum1D_eq_one_of_ge hq (le_refl (q : ℤ))] using tauCum1D_mono hq hkq.le

/-- Exact reflection symmetry `1 - G_0(k) = G_0(q - k)` for all `k : ℤ`. -/
lemma one_sub_tauCum1D_eq {q : ℕ} (hq : 1 ≤ q) (k : ℤ) :
    1 - tauCum1D q k = tauCum1D q ((q : ℤ) - k) := by
  have hZ := (tauTotal1D_bounds hq).2.2
  unfold tauCum1D
  rw [eq_comm, div_eq_iff hZ.ne', sub_mul, one_mul, div_mul_cancel₀ _ hZ.ne']
  unfold tauTotal1D
  have hcomp : (∑ r : Fin q, tauWeight1D q r) -
      (∑ r : Fin q, if (r.val : ℤ) < k then tauWeight1D q r else 0) =
      ∑ r : Fin q, if k ≤ (r.val : ℤ) then tauWeight1D q r else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : (r.val : ℤ) < k
    · have hnr : ¬(k ≤ (r.val : ℤ)) := not_le.mpr hr
      simp [hr, hnr]
    · have hr' : k ≤ (r.val : ℤ) := not_lt.mp hr
      simp [hr, hr']
  rw [hcomp]
  let rev : Fin q ≃ Fin q :=
    { toFun := fun r => ⟨q - 1 - r.val, by have := r.isLt; omega⟩
      invFun := fun r => ⟨q - 1 - r.val, by have := r.isLt; omega⟩
      left_inv := fun r => by ext; dsimp only; have := r.isLt; omega
      right_inv := fun r => by ext; dsimp only; have := r.isLt; omega }
  refine (Equiv.sum_comp rev fun r => if (r.val : ℤ) < (q : ℤ) - k then tauWeight1D q r else 0).symm.trans ?_
  have hrev_val : ∀ r : Fin q, (rev r).val = q - 1 - r.val := fun _ => rfl
  refine Finset.sum_congr rfl fun r _ => ?_
  have hiff : ((rev r).val : ℤ) < (q : ℤ) - k ↔ k ≤ (r.val : ℤ) := by
    rw [hrev_val r]; have := r.isLt; omega
  have hw : tauWeight1D q (rev r) = tauWeight1D q r := by
    unfold tauWeight1D
    rw [hrev_val r]
    congr 2
    have := r.isLt
    have h1 : q - 1 - r.val + 1 = q - r.val := by omega
    have h2 : q - (q - 1 - r.val) = r.val + 1 := by omega
    rw [h1, h2, mul_comm]
  by_cases hk : k ≤ (r.val : ℤ)
  · simp [hiff.mpr hk, hk, hw]
  · have hnk : ¬(((rev r).val : ℤ) < (q : ℤ) - k) := fun h => hk (hiff.mp h)
    simp [hnk, hk]

/-- Lower bound `G_0(n) ≥ (1 / 12) * (n / q)^3` on the left half `2 * n ≤ q`. -/
lemma tauCum1D_ge_cubic {q : ℕ} (hq : 1 ≤ q) {n : ℕ} (hn : 2 * n ≤ q) :
    (1 / 12 : ℝ) * ((n : ℝ) / (q : ℝ)) ^ 3 ≤ tauCum1D q (n : ℤ) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨_, hZ_hi, hZ_pos⟩ := tauTotal1D_bounds hq
  have hnum_ge : (1 / 12 : ℝ) * (q : ℝ) ^ 2 * (n : ℝ) ^ 3 ≤
      ∑ r : Fin q, if (r.val : ℤ) < (n : ℤ) then tauWeight1D q r else 0 := by
    have hnq : n ≤ q := by omega
    have hrange : (∑ r : Fin q, if (r.val : ℤ) < (n : ℤ) then tauWeight1D q r else 0) =
        ∑ r ∈ Finset.range n, (((r + 1) * (q - r) : ℕ) : ℝ) ^ 2 := by
      unfold tauWeight1D
      rw [Fin.sum_univ_eq_sum_range
        (fun r : ℕ => if (r : ℤ) < (n : ℤ) then (((r + 1) * (q - r) : ℕ) : ℝ) ^ 2 else 0) q]
      symm
      rw [← Finset.sum_subset (Finset.range_mono hnq)]
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hlt : (r : ℤ) < (n : ℤ) := by exact_mod_cast Finset.mem_range.mp hr
        simp [hlt]
      · intro r _ hrn
        have hnlt : ¬((r : ℤ) < (n : ℤ)) := by
          have : n ≤ r := not_lt.mp fun h => hrn (Finset.mem_range.mpr h)
          omega
        simp [hnlt]
    rw [hrange]
    have hper : ∀ r ∈ Finset.range n,
        ((q : ℝ) / 2) ^ 2 * ((r : ℝ) + 1) ^ 2 ≤ (((r + 1) * (q - r) : ℕ) : ℝ) ^ 2 := by
      intro r hr
      have hr_lt : r < n := Finset.mem_range.mp hr
      have hqr : (q : ℝ) / 2 ≤ ((q - r : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : r ≤ q)]
        have : 2 * (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 * r ≤ q)
        linarith
      have hmul : ((q : ℝ) / 2) * ((r : ℝ) + 1) ≤ (((r + 1) * (q - r) : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm ((q : ℝ) / 2)]
        exact mul_le_mul_of_nonneg_left hqr (by positivity)
      calc
        ((q : ℝ) / 2) ^ 2 * ((r : ℝ) + 1) ^ 2
          = (((q : ℝ) / 2) * ((r : ℝ) + 1)) ^ 2 := by ring
        _ ≤ (((r + 1) * (q - r) : ℕ) : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hmul 2
    have hsum_sq := sum_range_succ_sq n
    have hsq_ge : (n : ℝ) ^ 3 / 3 ≤ ∑ r ∈ Finset.range n, ((r : ℝ) + 1) ^ 2 := by
      have : 2 * (n : ℝ) ^ 3 ≤ (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) := by
        have hdiff : (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) - 2 * (n : ℝ) ^ 3 =
            3 * (n : ℝ) ^ 2 + (n : ℝ) := by ring
        have : 0 ≤ 3 * (n : ℝ) ^ 2 + (n : ℝ) := by positivity
        linarith
      linarith
    calc
      (1 / 12 : ℝ) * (q : ℝ) ^ 2 * (n : ℝ) ^ 3
        = ((q : ℝ) / 2) ^ 2 * ((n : ℝ) ^ 3 / 3) := by ring
      _ ≤ ((q : ℝ) / 2) ^ 2 * ∑ r ∈ Finset.range n, ((r : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_ge (by positivity)
      _ = ∑ r ∈ Finset.range n, ((q : ℝ) / 2) ^ 2 * ((r : ℝ) + 1) ^ 2 :=
          Finset.mul_sum ..
      _ ≤ ∑ r ∈ Finset.range n, (((r + 1) * (q - r) : ℕ) : ℝ) ^ 2 := Finset.sum_le_sum hper
  unfold tauCum1D
  calc
    (1 / 12 : ℝ) * ((n : ℝ) / (q : ℝ)) ^ 3
      = ((1 / 12 : ℝ) * (q : ℝ) ^ 2 * (n : ℝ) ^ 3) / (q : ℝ) ^ 5 := by
          field_simp [hq_pos.ne']
    _ ≤ ((1 / 12 : ℝ) * (q : ℝ) ^ 2 * (n : ℝ) ^ 3) / tauTotal1D q :=
          div_le_div_of_nonneg_left (by positivity) hZ_pos hZ_hi
    _ ≤ (∑ r : Fin q, if (r.val : ℤ) < (n : ℤ) then tauWeight1D q r else 0) / tauTotal1D q :=
          div_le_div_of_nonneg_right hnum_ge hZ_pos.le

/-- When `4 * m ≤ q`, `G_0(m) ≤ 1 / 4` by comparing `[0, m)` against `[m, 2m)`, `[q-2m, q-m)`,
and `[q-m, q)`. -/
lemma tauCum1D_le_quarter {q : ℕ} (hq : 1 ≤ q) {m : ℕ} (hm : 4 * m ≤ q) :
    tauCum1D q (m : ℤ) ≤ 1 / 4 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [Nat.cast_zero, tauCum1D_eq_zero_of_nonpos q le_rfl]; norm_num
  · obtain ⟨_, _, hZ_pos⟩ := tauTotal1D_bounds hq
    unfold tauCum1D
    rw [div_le_iff₀ hZ_pos]
    let S0 : Finset (Fin q) := Finset.univ.filter fun r => r.val < m
    let S1 : Finset (Fin q) := Finset.univ.filter fun r => m ≤ r.val ∧ r.val < 2 * m
    let S2 : Finset (Fin q) := Finset.univ.filter fun r => q - 2 * m ≤ r.val ∧ r.val < q - m
    let S3 : Finset (Fin q) := Finset.univ.filter fun r => q - m ≤ r.val
    have hsum0 : (∑ r : Fin q, if (r.val : ℤ) < (m : ℤ) then tauWeight1D q r else 0) =
        ∑ r ∈ S0, tauWeight1D q r := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext r; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hsum0]
    have h01 : ∑ r ∈ S0, tauWeight1D q r ≤ ∑ r ∈ S1, tauWeight1D q r := by
      let f1 : Fin q → Fin q := fun r =>
        if h : r.val + m < q then ⟨r.val + m, h⟩ else r
      have hinj : Set.InjOn f1 (S0 : Set (Fin q)) := by
        intro r₁ hr₁ r₂ hr₂ he
        have h1 : r₁.val < m := (Finset.mem_filter.mp hr₁).2
        have h2 : r₂.val < m := (Finset.mem_filter.mp hr₂).2
        have h1q : r₁.val + m < q := by omega
        have h2q : r₂.val + m < q := by omega
        have hv : (f1 r₁).val = (f1 r₂).val := congrArg Fin.val he
        simp only [f1, dite_eq_left h1q, dite_eq_left h2q] at hv
        ext; omega
      have himg : S0.image f1 ⊆ S1 := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨r, hr, rfl⟩
        have hr_lt : r.val < m := (Finset.mem_filter.mp hr).2
        have hrq : r.val + m < q := by omega
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, f1, dite_eq_left hrq]
        omega
      calc
        ∑ r ∈ S0, tauWeight1D q r
          ≤ ∑ r ∈ S0, tauWeight1D q (f1 r) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hr_lt : r.val < m := (Finset.mem_filter.mp hr).2
              have hrq : r.val + m < q := by omega
              unfold tauWeight1D
              simp only [f1, dite_eq_left hrq]
              refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2
              have hcast1 : (((r.val + 1) * (q - r.val) : ℕ) : ℝ) =
                  ((r.val : ℝ) + 1) * ((q : ℝ) - (r.val : ℝ)) := by
                rw [Nat.cast_mul, Nat.cast_sub r.isLt.le]; push_cast; ring
              have hcast2 : (((r.val + m + 1) * (q - (r.val + m)) : ℕ) : ℝ) =
                  ((r.val : ℝ) + (m : ℝ) + 1) * ((q : ℝ) - (r.val : ℝ) - (m : ℝ)) := by
                rw [Nat.cast_mul, Nat.cast_sub hrq.le]; push_cast; ring
              rw [hcast1, hcast2]
              have hr_r : (r.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hr_lt
              have hm_r : 4 * (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast hm
              have hm_p : (0 : ℝ) < m := by exact_mod_cast hm_pos
              nlinarith
        _ = ∑ y ∈ S0.image f1, tauWeight1D q y := (Finset.sum_image hinj).symm
        _ ≤ ∑ y ∈ S1, tauWeight1D q y :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => sq_nonneg _
    have h03 : ∑ r ∈ S0, tauWeight1D q r ≤ ∑ r ∈ S3, tauWeight1D q r := by
      let f3 : Fin q → Fin q := fun r => ⟨q - 1 - r.val, by have := r.isLt; omega⟩
      have hinj : Set.InjOn f3 (S0 : Set (Fin q)) := by
        intro r₁ _ r₂ _ he
        have hv := congrArg Fin.val he
        dsimp only [f3] at hv
        have := r₁.isLt; have := r₂.isLt; ext; omega
      have himg : S0.image f3 ⊆ S3 := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨r, hr, rfl⟩
        have hr_lt : r.val < m := (Finset.mem_filter.mp hr).2
        simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and, f3]
        omega
      calc
        ∑ r ∈ S0, tauWeight1D q r
          = ∑ r ∈ S0, tauWeight1D q (f3 r) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              unfold tauWeight1D; dsimp only [f3]
              congr 2; have := r.isLt
              have h1 : q - 1 - r.val + 1 = q - r.val := by omega
              have h2 : q - (q - 1 - r.val) = r.val + 1 := by omega
              rw [h1, h2, mul_comm]
        _ = ∑ y ∈ S0.image f3, tauWeight1D q y := (Finset.sum_image hinj).symm
        _ ≤ ∑ y ∈ S3, tauWeight1D q y :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => sq_nonneg _
    have h12 : ∑ r ∈ S1, tauWeight1D q r ≤ ∑ r ∈ S2, tauWeight1D q r := by
      let f2 : Fin q → Fin q := fun r => ⟨q - 1 - r.val, by have := r.isLt; omega⟩
      have hinj : Set.InjOn f2 (S1 : Set (Fin q)) := by
        intro r₁ _ r₂ _ he
        have hv := congrArg Fin.val he
        dsimp only [f2] at hv
        have := r₁.isLt; have := r₂.isLt; ext; omega
      have himg : S1.image f2 ⊆ S2 := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨r, hr, rfl⟩
        have hr_bd := (Finset.mem_filter.mp hr).2
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, f2]
        omega
      calc
        ∑ r ∈ S1, tauWeight1D q r
          = ∑ r ∈ S1, tauWeight1D q (f2 r) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              unfold tauWeight1D; dsimp only [f2]
              congr 2; have := r.isLt
              have h1 : q - 1 - r.val + 1 = q - r.val := by omega
              have h2 : q - (q - 1 - r.val) = r.val + 1 := by omega
              rw [h1, h2, mul_comm]
        _ = ∑ y ∈ S1.image f2, tauWeight1D q y := (Finset.sum_image hinj).symm
        _ ≤ ∑ y ∈ S2, tauWeight1D q y :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => sq_nonneg _
    have hdisj01 : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]; intro r h0 h1
      have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
    have hdisj012 : Disjoint (S0 ∪ S1) S2 := by
      rw [Finset.disjoint_left]; intro r h01' h2
      have h2' := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h01' with h0 | h1
      · have := (Finset.mem_filter.mp h0).2; omega
      · have := (Finset.mem_filter.mp h1).2; omega
    have hdisj0123 : Disjoint (S0 ∪ S1 ∪ S2) S3 := by
      rw [Finset.disjoint_left]; intro r h012' h3
      have h3' := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h012' with h01' | h2
      · rcases Finset.mem_union.mp h01' with h0 | h1
        · have := (Finset.mem_filter.mp h0).2; omega
        · have := (Finset.mem_filter.mp h1).2; omega
      · have := (Finset.mem_filter.mp h2).2; omega
    have htot_ge : (∑ r ∈ S0, tauWeight1D q r) + (∑ r ∈ S1, tauWeight1D q r) +
        (∑ r ∈ S2, tauWeight1D q r) + (∑ r ∈ S3, tauWeight1D q r) ≤ tauTotal1D q := by
      unfold tauTotal1D
      rw [← Finset.sum_union hdisj01, ← Finset.sum_union hdisj012, ← Finset.sum_union hdisj0123]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    linarith

lemma tauCum1D_step_eq (q : ℕ) (k : ℤ) :
    tauCum1D q (k + 1) - tauCum1D q k =
      if h : 0 ≤ k ∧ k < (q : ℤ) then
        tauWeight1D q ⟨k.toNat, by omega⟩ / tauTotal1D q
      else 0 := by
  unfold tauCum1D
  rw [← sub_div, ← Finset.sum_sub_distrib]
  by_cases hk : 0 ≤ k ∧ k < (q : ℤ)
  · rw [dite_eq_left hk]
    congr 1
    let r₀ : Fin q := ⟨k.toNat, by omega⟩
    rw [Finset.sum_eq_single r₀]
    · have hr₀ : (r₀.val : ℤ) = k := Int.toNat_of_nonneg hk.1
      have h1 : (r₀.val : ℤ) < k + 1 := by omega
      have h2 : ¬((r₀.val : ℤ) < k) := by omega
      rw [ite_eq_left h1, ite_eq_right h2, sub_zero]
    · intro r _ hne
      have hval_ne : (r.val : ℤ) ≠ k := fun he => hne (by ext; dsimp only [r₀]; omega)
      have hiff : ((r.val : ℤ) < k + 1) ↔ ((r.val : ℤ) < k) := by omega
      by_cases hlt : (r.val : ℤ) < k
      · simp [hiff.mpr hlt, hlt]
      · have hnlt : ¬((r.val : ℤ) < k + 1) := fun h => hlt (hiff.mp h)
        simp [hnlt, hlt]
    · simp
  · rw [dite_eq_right hk]
    have h0 : (∑ x : Fin q, ((if (x.val : ℤ) < k + 1 then tauWeight1D q x else 0) -
        if (x.val : ℤ) < k then tauWeight1D q x else 0)) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      have := r.isLt
      have hiff : ((r.val : ℤ) < k + 1) ↔ ((r.val : ℤ) < k) := by omega
      by_cases hlt : (r.val : ℤ) < k
      · simp [hiff.mpr hlt, hlt]
      · have hnlt : ¬((r.val : ℤ) < k + 1) := fun h => hlt (hiff.mp h)
        simp [hnlt, hlt]
    rw [h0, zero_div]

/-- First-difference bounds on `tauCum1D`: `0 ≤ G_0(k + 1) - G_0(k) ≤ 30 / q` and
`G_0(k + 1) - G_0(k) ≤ (720 / q) * (min(G_0(k), 1 - G_0(k))^(2/3) + 1 / q^2)`. -/
lemma tauCum1D_diff_le {q : ℕ} (hq : 1 ≤ q) (k : ℤ) :
    0 ≤ tauCum1D q (k + 1) - tauCum1D q k ∧
      tauCum1D q (k + 1) - tauCum1D q k ≤ 30 / (q : ℝ) ∧
      tauCum1D q (k + 1) - tauCum1D q k ≤
        (720 / (q : ℝ)) *
          ((min (tauCum1D q k) (1 - tauCum1D q k)) ^ (2 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨hZ_lo, _, hZ_pos⟩ := tauTotal1D_bounds hq
  have hm_nn : 0 ≤ min (tauCum1D q k) (1 - tauCum1D q k) :=
    le_min (tauCum1D_mem_Icc hq k).1 (sub_nonneg.mpr (tauCum1D_mem_Icc hq k).2)
  refine ⟨sub_nonneg.mpr (tauCum1D_mono hq (by omega)), ?_, ?_⟩
  · rw [tauCum1D_step_eq]
    split_ifs with hk
    · have hw_le : tauWeight1D q ⟨k.toNat, by omega⟩ ≤ (q : ℝ) ^ 4 := by
        unfold tauWeight1D
        have h1 : (k.toNat + 1) * (q - k.toNat) ≤ q * q :=
          Nat.mul_le_mul (by omega) (Nat.sub_le q _)
        have h2 : (((k.toNat + 1) * (q - k.toNat) : ℕ) : ℝ) ≤ (q : ℝ) ^ 2 := by
          have : (((k.toNat + 1) * (q - k.toNat) : ℕ) : ℝ) ≤ ((q * q : ℕ) : ℝ) :=
            Nat.cast_le.mpr h1
          exact this.trans_eq (by push_cast; ring)
        exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2).trans_eq (by ring)
      calc
        tauWeight1D q ⟨k.toNat, by omega⟩ / tauTotal1D q
          ≤ (q : ℝ) ^ 4 / ((q : ℝ) ^ 5 / 30) :=
            div_le_div₀ (by positivity) hw_le (by positivity) hZ_lo
        _ = 30 / (q : ℝ) := by field_simp [hq_pos.ne']
    · positivity
  · rw [tauCum1D_step_eq]
    split_ifs with hk
    · let n : ℕ := k.toNat
      have hn_eq : (n : ℤ) = k := Int.toNat_of_nonneg hk.1
      have hnq : n < q := by omega
      have hcube_rpow : ∀ {u M : ℝ}, 0 ≤ u → 0 ≤ M → u ^ 3 ≤ 12 * M →
          u ^ 2 ≤ 12 * M ^ (2 / 3 : ℝ) := by
        intro u M hu hM hle
        have h1 : (u ^ (3 : ℕ)) ^ (2 / 3 : ℝ) ≤ (12 * M) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (pow_nonneg hu 3) hle (by norm_num)
        have h2 : (u ^ (3 : ℕ)) ^ (2 / 3 : ℝ) = u ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
          norm_num
        have h3 : (12 * M) ^ (2 / 3 : ℝ) ≤ 12 * M ^ (2 / 3 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) hM]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hM _)
          have : (12 : ℝ) ^ (2 / 3 : ℝ) ≤ (12 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          simpa using this
        exact (h2 ▸ h1).trans h3
      by_cases hhalf : 2 * n ≤ q
      · have hmin_eq : min (tauCum1D q k) (1 - tauCum1D q k) = tauCum1D q (n : ℤ) := by
          rw [one_sub_tauCum1D_eq hq k, ← hn_eq]
          exact min_eq_left (tauCum1D_mono hq (by omega))
        have hcub : ((n : ℝ) / (q : ℝ)) ^ 3 ≤ 12 * min (tauCum1D q k) (1 - tauCum1D q k) := by
          rw [hmin_eq]
          have := tauCum1D_ge_cubic hq hhalf
          linarith
        have hsq_le : ((n : ℝ) / (q : ℝ)) ^ 2 ≤
            12 * (min (tauCum1D q k) (1 - tauCum1D q k)) ^ (2 / 3 : ℝ) :=
          hcube_rpow (by positivity) hm_nn hcub
        have hw_le : tauWeight1D q ⟨n, hnq⟩ ≤ 2 * (q : ℝ) ^ 2 * (n : ℝ) ^ 2 + 2 * (q : ℝ) ^ 2 := by
          unfold tauWeight1D
          have h1 : (n + 1) * (q - n) ≤ (n + 1) * q := Nat.mul_le_mul_left _ (Nat.sub_le q n)
          have h2 : (((n + 1) * (q - n) : ℕ) : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * (q : ℝ) ^ 2 := by
            have : (((n + 1) * (q - n) : ℕ) : ℝ) ≤ (((n + 1) * q : ℕ) : ℝ) := Nat.cast_le.mpr h1
            exact (pow_le_pow_left₀ (Nat.cast_nonneg _) this 2).trans_eq (by push_cast; ring)
          have h3 : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 2 + 2 := by
            push_cast; nlinarith [sq_nonneg ((n : ℝ) - 1)]
          nlinarith
        calc
          tauWeight1D q ⟨n, hnq⟩ / tauTotal1D q
            ≤ (2 * (q : ℝ) ^ 2 * (n : ℝ) ^ 2 + 2 * (q : ℝ) ^ 2) / ((q : ℝ) ^ 5 / 30) :=
              div_le_div₀ (by positivity) hw_le (by positivity) hZ_lo
          _ = (60 / (q : ℝ)) * (((n : ℝ) / (q : ℝ)) ^ 2 + 1 / (q : ℝ) ^ 2) := by
              field_simp [hq_pos.ne']; ring
          _ ≤ (60 / (q : ℝ)) *
                (12 * (min (tauCum1D q k) (1 - tauCum1D q k)) ^ (2 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left (add_le_add hsq_le le_rfl) (by positivity)
          _ ≤ (720 / (q : ℝ)) *
                ((min (tauCum1D q k) (1 - tauCum1D q k)) ^ (2 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) := by
              have hrp_nn : 0 ≤ (min (tauCum1D q k) (1 - tauCum1D q k)) ^ (2 / 3 : ℝ) :=
                Real.rpow_nonneg hm_nn _
              have h60_le : (60 / (q : ℝ)) * (1 / (q : ℝ) ^ 2) ≤
                  (720 / (q : ℝ)) * (1 / (q : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hq_pos.le)
                  (by positivity)
              have hexp1 : (60 / (q : ℝ)) *
                  (12 * (min (tauCum1D q k) (1 - tauCum1D q k)) ^ (2 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) =
                  (720 / (q : ℝ)) * (min (tauCum1D q k) (1 - tauCum1D q k)) ^ (2 / 3 : ℝ) +
                    (60 / (q : ℝ)) * (1 / (q : ℝ) ^ 2) := by ring
              have hexp2 : (720 / (q : ℝ)) *
                  ((min (tauCum1D q k) (1 - tauCum1D q k)) ^ (2 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) =
                  (720 / (q : ℝ)) * (min (tauCum1D q k) (1 - tauCum1D q k)) ^ (2 / 3 : ℝ) +
                    (720 / (q : ℝ)) * (1 / (q : ℝ) ^ 2) := by ring
              linarith
      · let m' : ℕ := q - n
        have hm'_half : 2 * m' ≤ q := by omega
        have hm'_eq : (m' : ℤ) = (q : ℤ) - k := by dsimp only [m']; omega
        have hmin_eq : min (tauCum1D q k) (1 - tauCum1D q k) = tauCum1D q (m' : ℤ) := by
          rw [one_sub_tauCum1D_eq hq k, ← hm'_eq]
          exact min_eq_right (tauCum1D_mono hq (by omega))
        have hcub : ((m' : ℝ) / (q : ℝ)) ^ 3 ≤ 12 * min (tauCum1D q k) (1 - tauCum1D q k) := by
          rw [hmin_eq]
          have := tauCum1D_ge_cubic hq hm'_half
          linarith
        have hsq_le : ((m' : ℝ) / (q : ℝ)) ^ 2 ≤
            12 * (min (tauCum1D q k) (1 - tauCum1D q k)) ^ (2 / 3 : ℝ) :=
          hcube_rpow (by positivity) hm_nn hcub
        have hw_le : tauWeight1D q ⟨n, hnq⟩ ≤ (q : ℝ) ^ 2 * (m' : ℝ) ^ 2 := by
          unfold tauWeight1D
          have h1 : (n + 1) * (q - n) ≤ q * m' := Nat.mul_le_mul_right _ hnq
          have : (((n + 1) * (q - n) : ℕ) : ℝ) ≤ ((q * m' : ℕ) : ℝ) := Nat.cast_le.mpr h1
          exact (pow_le_pow_left₀ (Nat.cast_nonneg _) this 2).trans_eq (by push_cast; ring)
        calc
          tauWeight1D q ⟨n, hnq⟩ / tauTotal1D q
            ≤ ((q : ℝ) ^ 2 * (m' : ℝ) ^ 2) / ((q : ℝ) ^ 5 / 30) :=
              div_le_div₀ (by positivity) hw_le (by positivity) hZ_lo
          _ = (30 / (q : ℝ)) * ((m' : ℝ) / (q : ℝ)) ^ 2 := by field_simp [hq_pos.ne']
          _ ≤ (30 / (q : ℝ)) *
                (12 * (min (tauCum1D q k) (1 - tauCum1D q k)) ^ (2 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_left hsq_le (by positivity)
          _ ≤ (720 / (q : ℝ)) *
                ((min (tauCum1D q k) (1 - tauCum1D q k)) ^ (2 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) := by
              have hrp_nn : 0 ≤ (min (tauCum1D q k) (1 - tauCum1D q k)) ^ (2 / 3 : ℝ) :=
                Real.rpow_nonneg hm_nn _
              have hexp1 : (30 / (q : ℝ)) *
                  (12 * (min (tauCum1D q k) (1 - tauCum1D q k)) ^ (2 / 3 : ℝ)) =
                  (360 / (q : ℝ)) * (min (tauCum1D q k) (1 - tauCum1D q k)) ^ (2 / 3 : ℝ) := by ring
              have h1 : (360 / (q : ℝ)) * (min (tauCum1D q k) (1 - tauCum1D q k)) ^ (2 / 3 : ℝ) ≤
                  (720 / (q : ℝ)) * (min (tauCum1D q k) (1 - tauCum1D q k)) ^ (2 / 3 : ℝ) :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right (by norm_num) hq_pos.le) hrp_nn
              have h2 : 0 ≤ (720 / (q : ℝ)) * (1 / (q : ℝ) ^ 2) := by positivity
              have hexp2 : (720 / (q : ℝ)) *
                  ((min (tauCum1D q k) (1 - tauCum1D q k)) ^ (2 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) =
                  (720 / (q : ℝ)) * (min (tauCum1D q k) (1 - tauCum1D q k)) ^ (2 / 3 : ℝ) +
                    (720 / (q : ℝ)) * (1 / (q : ℝ) ^ 2) := by ring
              linarith
    · positivity

/-- Second-difference bound `|G_0(k + 1) + G_0(k - 1) - 2 * G_0(k)| ≤ 60 / q^2` everywhere on `ℤ`. -/
lemma tauCum1D_second_diff_le {q : ℕ} (hq : 1 ≤ q) (k : ℤ) :
    |tauCum1D q (k + 1) + tauCum1D q (k - 1) - 2 * tauCum1D q k| ≤ 60 / (q : ℝ) ^ 2 := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨hZ_lo, _, hZ_pos⟩ := tauTotal1D_bounds hq
  have hrew : tauCum1D q (k + 1) + tauCum1D q (k - 1) - 2 * tauCum1D q k =
      (tauCum1D q (k + 1) - tauCum1D q k) - (tauCum1D q k - tauCum1D q (k - 1)) := by ring
  have hk_prev : (k - 1) + 1 = k := by omega
  have hprev_eq : tauCum1D q k - tauCum1D q (k - 1) =
      if h : 0 ≤ k - 1 ∧ k - 1 < (q : ℤ) then
        tauWeight1D q ⟨(k - 1).toNat, by omega⟩ / tauTotal1D q
      else 0 := by
    have hstep := tauCum1D_step_eq q (k - 1)
    rwa [hk_prev] at hstep
  rw [hrew, tauCum1D_step_eq q k, hprev_eq]
  have hbound : ∀ W : ℝ, |W| ≤ 2 * (q : ℝ) ^ 3 → |W / tauTotal1D q| ≤ 60 / (q : ℝ) ^ 2 := by
    intro W hW
    rw [abs_div, abs_of_pos hZ_pos]
    calc
      |W| / tauTotal1D q ≤ (2 * (q : ℝ) ^ 3) / ((q : ℝ) ^ 5 / 30) :=
        div_le_div₀ (by positivity) hW (by positivity) hZ_lo
      _ = 60 / (q : ℝ) ^ 2 := by field_simp [hq_pos.ne']; ring
  by_cases h1 : 0 ≤ k ∧ k < (q : ℤ)
  · by_cases h2 : 0 ≤ k - 1 ∧ k - 1 < (q : ℤ)
    · rw [dite_eq_left h1, dite_eq_left h2, ← sub_div]
      refine hbound _ ?_
      let n : ℕ := (k - 1).toNat
      have hn1 : k.toNat = n + 1 := by dsimp only [n]; omega
      have hnq : n + 1 < q := by dsimp only [n]; omega
      have heq_w : tauWeight1D q ⟨k.toNat, by omega⟩ - tauWeight1D q ⟨(k - 1).toNat, by omega⟩ =
          (((n + 2 : ℝ) * ((q : ℝ) - (n : ℝ) - 1)) ^ 2 -
            ((n + 1 : ℝ) * ((q : ℝ) - (n : ℝ))) ^ 2) := by
        unfold tauWeight1D
        have hc1 : (((k.toNat + 1) * (q - k.toNat) : ℕ) : ℝ) =
            ((n : ℝ) + 2) * ((q : ℝ) - (n : ℝ) - 1) := by
          rw [hn1, Nat.cast_mul, Nat.cast_sub hnq.le]; push_cast; ring
        have hc2 : ((((k - 1).toNat + 1) * (q - (k - 1).toNat) : ℕ) : ℝ) =
            ((n : ℝ) + 1) * ((q : ℝ) - (n : ℝ)) := by
          change (((n + 1) * (q - n) : ℕ) : ℝ) = _
          rw [Nat.cast_mul, Nat.cast_sub (by omega : n ≤ q)]; push_cast; ring
        rw [hc1, hc2]
      rw [heq_w]
      let A : ℝ := ((n : ℝ) + 2) * ((q : ℝ) - (n : ℝ) - 1)
      let B : ℝ := ((n : ℝ) + 1) * ((q : ℝ) - (n : ℝ))
      change |A ^ 2 - B ^ 2| ≤ 2 * (q : ℝ) ^ 3
      have hAB_diff : A - B = (q : ℝ) - 2 * (n : ℝ) - 2 := by dsimp only [A, B]; ring
      have hn_lt : (n : ℝ) + 1 < (q : ℝ) := by exact_mod_cast hnq
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hA_bd : 0 ≤ A ∧ A ≤ (q : ℝ) ^ 2 := by
        dsimp only [A]
        refine ⟨by nlinarith, ?_⟩
        nlinarith [mul_le_mul (by linarith : (n : ℝ) + 2 ≤ (q : ℝ) + 1)
          (by linarith : (q : ℝ) - (n : ℝ) - 1 ≤ (q : ℝ) - 1) (by linarith) (by linarith)]
      have hB_bd : 0 ≤ B ∧ B ≤ (q : ℝ) ^ 2 := by
        dsimp only [B]
        refine ⟨by nlinarith, ?_⟩
        nlinarith [mul_le_mul (by linarith : (n : ℝ) + 1 ≤ (q : ℝ))
          (by linarith : (q : ℝ) - (n : ℝ) ≤ (q : ℝ)) (by linarith) (by linarith)]
      have habs_diff : |A - B| ≤ (q : ℝ) := by
        rw [hAB_diff, abs_le]; constructor <;> linarith
      have hfact : |A ^ 2 - B ^ 2| = |A - B| * (A + B) := by
        have hAB_nn : 0 ≤ A + B := by linarith [hA_bd.1, hB_bd.1]
        rw [show A ^ 2 - B ^ 2 = (A - B) * (A + B) by ring, abs_mul, abs_of_nonneg hAB_nn]
      rw [hfact]
      calc
        |A - B| * (A + B) ≤ (q : ℝ) * (2 * (q : ℝ) ^ 2) :=
          mul_le_mul habs_diff (by linarith [hA_bd.2, hB_bd.2])
            (by linarith [hA_bd.1, hB_bd.1]) hq_pos.le
        _ = 2 * (q : ℝ) ^ 3 := by ring
    · rw [dite_eq_left h1, dite_eq_right h2, sub_zero]
      have hk0 : k = 0 := by omega
      subst hk0
      refine hbound _ ?_
      unfold tauWeight1D
      simp only [Int.toNat_zero, zero_add, Nat.sub_zero, one_mul, abs_pow]
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      rw [abs_of_pos hq_pos]
      nlinarith [pow_nonneg hq_pos.le 2]
  · by_cases h2 : 0 ≤ k - 1 ∧ k - 1 < (q : ℤ)
    · rw [dite_eq_right h1, dite_eq_left h2, zero_sub, abs_neg]
      have hkq : k = (q : ℤ) := by omega
      have hkm1 : (k - 1).toNat = q - 1 := by omega
      refine hbound _ ?_
      change |((((k - 1).toNat + 1) * (q - (k - 1).toNat) : ℕ) : ℝ) ^ 2| ≤ 2 * (q : ℝ) ^ 3
      rw [hkm1]
      have h1' : q - 1 + 1 = q := by omega
      have h2' : q - (q - 1) = 1 := by omega
      rw [h1', h2', mul_one]
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [pow_nonneg hq_pos.le 2]
    · rw [dite_eq_right h1, dite_eq_right h2, sub_self, abs_zero]
      positivity

/-! #### 1D cell-snapping offset `snapOffset1D`, convolved CDF `convCum1D`, and `intervalProb1D` -/

/-- Distance in `{0, ..., 2 * l - 1}` from `u : ZMod L` in the positive direction to the next
1D cell boundary `{k * l | 0 ≤ k < L / l}` of `HubbardDoping.Body.cellIdx`. -/
def snapOffset1D (L l : ℕ) (u : ZMod L) : ℕ :=
  if u.val ≤ (L / l - 1) * l then ((u.val + l - 1) / l) * l - u.val else L - u.val

lemma snapOffset1D_lt {L l : ℕ} [NeZero L] (hl : 1 ≤ l) (hlL : l ≤ L) (u : ZMod L) :
    snapOffset1D L l u < 2 * l := by
  unfold snapOffset1D
  have hu : u.val < L := ZMod.val_lt u
  have hdiv_pos : 1 ≤ L / l := Nat.div_pos hlL hl
  split_ifs with hle
  · have hmul : ((u.val + l - 1) / l) * l ≤ u.val + l - 1 := Nat.div_mul_le_self _ _
    omega
  · have hmod : L % l < l := Nat.mod_lt L hl
    have hdm : l * (L / l) + L % l = L := Nat.div_add_mod L l
    have h1 : (L / l - 1) * l + l = l * (L / l) := by
      calc
        (L / l - 1) * l + l = (L / l - 1 + 1) * l := by ring
        _ = (L / l) * l := by rw [Nat.sub_add_cancel hdiv_pos]
        _ = l * (L / l) := mul_comm _ _
    omega

/-- Convolved 1D shift CDF `G(k) = (1 / L) ∑_{u : ZMod L} G_0(k - snapOffset1D L l u)`. -/
def convCum1D (L q l : ℕ) [NeZero L] (k : ℤ) : ℝ :=
  (1 / (L : ℝ)) * ∑ u : ZMod L, tauCum1D q (k - (snapOffset1D L l u : ℤ))

lemma convCum1D_eq_zero_of_nonpos {L q l : ℕ} [NeZero L] {k : ℤ} (hk : k ≤ 0) :
    convCum1D L q l k = 0 := by
  unfold convCum1D
  have h0 : ∑ u : ZMod L, tauCum1D q (k - (snapOffset1D L l u : ℤ)) = 0 :=
    Finset.sum_eq_zero fun u _ => tauCum1D_eq_zero_of_nonpos q (by omega)
  rw [h0, mul_zero]

lemma convCum1D_eq_one_of_ge {L q l : ℕ} [NeZero L] (hq : 1 ≤ q) (hl : 1 ≤ l) (hlL : l ≤ L)
    {k : ℤ} (hk : (q : ℤ) + 2 * (l : ℤ) ≤ k) :
    convCum1D L q l k = 1 := by
  unfold convCum1D
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hall : ∀ u : ZMod L, tauCum1D q (k - (snapOffset1D L l u : ℤ)) = 1 := fun u => by
    have hlt := snapOffset1D_lt hl hlL u
    exact tauCum1D_eq_one_of_ge hq (by omega)
  simp_rw [hall, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  exact one_div_mul_cancel hL_pos.ne'

lemma convCum1D_mono {L q l : ℕ} [NeZero L] (hq : 1 ≤ q) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) :
    convCum1D L q l k₁ ≤ convCum1D L q l k₂ := by
  unfold convCum1D
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun u _ => tauCum1D_mono hq (by omega)) (by positivity)

lemma convCum1D_mem_Icc {L q l : ℕ} [NeZero L] (hq : 1 ≤ q) (k : ℤ) :
    convCum1D L q l k ∈ Set.Icc (0 : ℝ) 1 := by
  unfold convCum1D
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ =>
    (tauCum1D_mem_Icc hq _).1), ?_⟩
  calc
    (1 / (L : ℝ)) * ∑ u : ZMod L, tauCum1D q (k - (snapOffset1D L l u : ℤ))
      ≤ (1 / (L : ℝ)) * ∑ _u : ZMod L, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun u _ => (tauCum1D_mem_Icc hq _).2) (by positivity)
    _ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
        exact one_div_mul_cancel hL_pos.ne'

/-- Algebraic Jensen inequality `(1 / N) ∑ a_i^(2/3) ≤ ((1 / N) ∑ a_i)^(2/3)` for `a_i ≥ 0`. -/
private lemma avg_rpow_two_thirds_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (1 / (Fintype.card ι : ℝ)) * (∑ i : ι, (a i) ^ (2 / 3 : ℝ)) ≤
      ((1 / (Fintype.card ι : ℝ)) * ∑ i : ι, a i) ^ (2 / 3 : ℝ) := by
  have hN_pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  let M : ℝ := (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, a i
  have hM_nn : 0 ≤ M := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ha i)
  rcases hM_nn.eq_or_lt with hM0 | hM_pos
  · have hsum0 : ∑ i : ι, a i = 0 := by
      have : (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, a i = 0 := hM0.symm
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    have hai0 : ∀ i : ι, a i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ha j)).mp hsum0 i (Finset.mem_univ i)
    have hlhs : (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, (a i) ^ (2 / 3 : ℝ) = 0 := by
      simp [hai0, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
    rw [hlhs]
    exact Real.rpow_nonneg hM_nn _
  · have hpoint : ∀ i : ι,
        (a i) ^ (2 / 3 : ℝ) ≤ M ^ (2 / 3 : ℝ) * ((2 / 3 : ℝ) * (a i / M) + 1 / 3) := by
      intro i
      let t : ℝ := a i / M
      have ht_nn : 0 ≤ t := div_nonneg (ha i) hM_pos.le
      let s : ℝ := t ^ (1 / 3 : ℝ)
      have hs_nn : 0 ≤ s := Real.rpow_nonneg ht_nn _
      have hs2 : s ^ 2 = t ^ (2 / 3 : ℝ) := by
        dsimp only [s]
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht_nn]
        norm_num
      have hs3 : s ^ 3 = t := by
        dsimp only [s]
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht_nn]
        norm_num
      have hamgm : t ^ (2 / 3 : ℝ) ≤ (2 / 3 : ℝ) * t + 1 / 3 := by
        rw [← hs2, ← hs3]
        have h1 : 0 ≤ (s - 1) ^ 2 * (2 * s + 1) := by positivity
        nlinarith
      have hscale : (a i) ^ (2 / 3 : ℝ) = M ^ (2 / 3 : ℝ) * t ^ (2 / 3 : ℝ) := by
        dsimp only [t]
        rw [Real.div_rpow (ha i) hM_pos.le]
        field_simp [(Real.rpow_pos_of_pos hM_pos _).ne']
      rw [hscale]
      exact mul_le_mul_of_nonneg_left hamgm (Real.rpow_nonneg hM_pos.le _)
    calc
      (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, (a i) ^ (2 / 3 : ℝ)
        ≤ (1 / (Fintype.card ι : ℝ)) *
            ∑ i : ι, M ^ (2 / 3 : ℝ) * ((2 / 3 : ℝ) * (a i / M) + 1 / 3) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hpoint i) (by positivity)
      _ = M ^ (2 / 3 : ℝ) *
            ((2 / 3 : ℝ) * (((1 / (Fintype.card ι : ℝ)) * ∑ i : ι, a i) / M) +
              (1 / 3 : ℝ) * ((1 / (Fintype.card ι : ℝ)) * (Fintype.card ι : ℝ))) := by
          rw [← Finset.mul_sum]
          simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ = M ^ (2 / 3 : ℝ) := by
          change M ^ (2 / 3 : ℝ) *
            ((2 / 3 : ℝ) * (M / M) +
              (1 / 3 : ℝ) * ((1 / (Fintype.card ι : ℝ)) * (Fintype.card ι : ℝ))) = _
          rw [div_self hM_pos.ne', one_div_mul_cancel hN_pos.ne']
          ring

/-- `convCum1D` inherits both first-difference bounds and the second-difference bound of `tauCum1D`. -/
lemma convCum1D_diff_bounds {L q l : ℕ} [NeZero L] (hq : 1 ≤ q) (k : ℤ) :
    0 ≤ convCum1D L q l (k + 1) - convCum1D L q l k ∧
      convCum1D L q l (k + 1) - convCum1D L q l k ≤ 30 / (q : ℝ) ∧
      convCum1D L q l (k + 1) - convCum1D L q l k ≤
        (720 / (q : ℝ)) *
          ((min (convCum1D L q l k) (1 - convCum1D L q l k)) ^ (2 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) ∧
      |convCum1D L q l (k + 1) + convCum1D L q l (k - 1) - 2 * convCum1D L q l k| ≤
        60 / (q : ℝ) ^ 2 := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hL_card : (Fintype.card (ZMod L) : ℝ) = (L : ℝ) := by rw [ZMod.card]
  have hdiff_eq : convCum1D L q l (k + 1) - convCum1D L q l k =
      (1 / (L : ℝ)) * ∑ u : ZMod L,
        (tauCum1D q (k - (snapOffset1D L l u : ℤ) + 1) -
          tauCum1D q (k - (snapOffset1D L l u : ℤ))) := by
    unfold convCum1D
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun u _ => ?_
    have : k + 1 - (snapOffset1D L l u : ℤ) = k - (snapOffset1D L l u : ℤ) + 1 := by omega
    rw [this]
  refine ⟨sub_nonneg.mpr (convCum1D_mono hq (by omega)), ?_, ?_, ?_⟩
  · rw [hdiff_eq]
    calc
      (1 / (L : ℝ)) * ∑ u : ZMod L,
          (tauCum1D q (k - (snapOffset1D L l u : ℤ) + 1) -
            tauCum1D q (k - (snapOffset1D L l u : ℤ)))
        ≤ (1 / (L : ℝ)) * ∑ _u : ZMod L, (30 / (q : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun u _ => (tauCum1D_diff_le hq _).2.1) (by positivity)
      _ = 30 / (q : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          field_simp [hL_pos.ne']
  · rw [hdiff_eq]
    let m_u : ZMod L → ℝ := fun u =>
      min (tauCum1D q (k - (snapOffset1D L l u : ℤ)))
        (1 - tauCum1D q (k - (snapOffset1D L l u : ℤ)))
    have hm_nn : ∀ u, 0 ≤ m_u u := fun u =>
      le_min (tauCum1D_mem_Icc hq _).1 (sub_nonneg.mpr (tauCum1D_mem_Icc hq _).2)
    have havg_m : (1 / (L : ℝ)) * ∑ u : ZMod L, m_u u ≤
        min (convCum1D L q l k) (1 - convCum1D L q l k) := by
      refine le_min ?_ ?_
      · unfold convCum1D
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun u _ => min_le_left _ _) (by positivity)
      · have h1 : 1 - convCum1D L q l k =
            (1 / (L : ℝ)) * ∑ u : ZMod L, (1 - tauCum1D q (k - (snapOffset1D L l u : ℤ))) := by
          unfold convCum1D
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
            nsmul_eq_mul, mul_one, mul_sub, one_div_mul_cancel hL_pos.ne']
        rw [h1]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun u _ => min_le_right _ _) (by positivity)
    have hjensen : (1 / (L : ℝ)) * ∑ u : ZMod L, (m_u u) ^ (2 / 3 : ℝ) ≤
        (min (convCum1D L q l k) (1 - convCum1D L q l k)) ^ (2 / 3 : ℝ) := by
      have hj := avg_rpow_two_thirds_le m_u hm_nn
      rw [hL_card] at hj
      exact hj.trans (Real.rpow_le_rpow
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => hm_nn u))
        havg_m (by norm_num))
    calc
      (1 / (L : ℝ)) * ∑ u : ZMod L,
          (tauCum1D q (k - (snapOffset1D L l u : ℤ) + 1) -
            tauCum1D q (k - (snapOffset1D L l u : ℤ)))
        ≤ (1 / (L : ℝ)) * ∑ u : ZMod L,
            (720 / (q : ℝ)) * ((m_u u) ^ (2 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun u _ => (tauCum1D_diff_le hq _).2.2) (by positivity)
      _ = (720 / (q : ℝ)) *
            (((1 / (L : ℝ)) * ∑ u : ZMod L, (m_u u) ^ (2 / 3 : ℝ)) +
              ((1 / (L : ℝ)) * (L : ℝ)) * (1 / (q : ℝ) ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            ZMod.card, nsmul_eq_mul]
          ring
      _ ≤ (720 / (q : ℝ)) *
            ((min (convCum1D L q l k) (1 - convCum1D L q l k)) ^ (2 / 3 : ℝ) +
              1 / (q : ℝ) ^ 2) := by
          rw [one_div_mul_cancel hL_pos.ne', one_mul]
          exact mul_le_mul_of_nonneg_left (add_le_add hjensen le_rfl) (by positivity)
  · have hd2_eq : convCum1D L q l (k + 1) + convCum1D L q l (k - 1) - 2 * convCum1D L q l k =
        (1 / (L : ℝ)) * ∑ u : ZMod L,
          (tauCum1D q (k - (snapOffset1D L l u : ℤ) + 1) +
            tauCum1D q (k - (snapOffset1D L l u : ℤ) - 1) -
            2 * tauCum1D q (k - (snapOffset1D L l u : ℤ))) := by
      unfold convCum1D
      have h1 : ∀ u : ZMod L, k + 1 - (snapOffset1D L l u : ℤ) =
          k - (snapOffset1D L l u : ℤ) + 1 := fun _ => by omega
      have h2 : ∀ u : ZMod L, k - 1 - (snapOffset1D L l u : ℤ) =
          k - (snapOffset1D L l u : ℤ) - 1 := fun _ => by omega
      simp_rw [h1, h2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [hd2_eq, abs_mul, abs_of_pos (by positivity)]
    calc
      (1 / (L : ℝ)) * |∑ u : ZMod L,
          (tauCum1D q (k - (snapOffset1D L l u : ℤ) + 1) +
            tauCum1D q (k - (snapOffset1D L l u : ℤ) - 1) -
            2 * tauCum1D q (k - (snapOffset1D L l u : ℤ)))|
        ≤ (1 / (L : ℝ)) * ∑ u : ZMod L,
            |tauCum1D q (k - (snapOffset1D L l u : ℤ) + 1) +
              tauCum1D q (k - (snapOffset1D L l u : ℤ) - 1) -
              2 * tauCum1D q (k - (snapOffset1D L l u : ℤ))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (L : ℝ)) * ∑ _u : ZMod L, (60 / (q : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun u _ => tauCum1D_second_diff_le hq _) (by positivity)
      _ = 60 / (q : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          field_simp [hL_pos.ne']

/-- 1D snapped-interval probability `g(k) = G(k) - G(k - q)`. -/
def intervalProb1D (L q l : ℕ) [NeZero L] (k : ℤ) : ℝ :=
  convCum1D L q l k - convCum1D L q l (k - (q : ℤ))

lemma intervalProb1D_mem_Icc {L q l : ℕ} [NeZero L] (hq : 1 ≤ q) (k : ℤ) :
    intervalProb1D L q l k ∈ Set.Icc (0 : ℝ) 1 := by
  unfold intervalProb1D
  refine ⟨sub_nonneg.mpr (convCum1D_mono hq (by omega)), ?_⟩
  linarith [(convCum1D_mem_Icc (L := L) (l := l) hq k).2,
    (convCum1D_mem_Icc (L := L) (l := l) hq (k - (q : ℤ))).1]

lemma intervalProb1D_eq_zero_of_nonpos {L q l : ℕ} [NeZero L] {k : ℤ} (hk : k ≤ 0) :
    intervalProb1D L q l k = 0 := by
  unfold intervalProb1D
  rw [convCum1D_eq_zero_of_nonpos hk, convCum1D_eq_zero_of_nonpos (by omega), sub_self]

lemma intervalProb1D_eq_zero_of_ge {L q l : ℕ} [NeZero L] (hq : 1 ≤ q) (hl : 1 ≤ l) (hlL : l ≤ L)
    {k : ℤ} (hk : 2 * (q : ℤ) + 2 * (l : ℤ) ≤ k) :
    intervalProb1D L q l k = 0 := by
  unfold intervalProb1D
  rw [convCum1D_eq_one_of_ge hq hl hlL (by omega),
    convCum1D_eq_one_of_ge hq hl hlL (by omega), sub_self]

/-- Forward, backward, Lipschitz, and second-difference bounds for `intervalProb1D`. -/
lemma intervalProb1D_diff_bounds {L q l : ℕ} [NeZero L]
    (hl : 1 ≤ l) (h8lq : 8 * l ≤ q) (hlL : l ≤ L) (k : ℤ) :
    let g := intervalProb1D L q l
    |g (k + 1) - g k| ≤ 60 / (q : ℝ) ∧
      |g (k + 1) - g k| ≤ (1440 / (q : ℝ)) * ((g k) ^ (2 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) ∧
      |g (k - 1) - g k| ≤
        ((2 * 1440 * ((4 * 1440 : ℝ) ^ 2 + 1)) / (q : ℝ)) *
          ((g k) ^ (2 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) ∧
      |g (k + 1) + g (k - 1) - 2 * g k| ≤ 120 / (q : ℝ) ^ 2 := by
  intro g
  have hq : 1 ≤ q := by omega
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hb_k := convCum1D_diff_bounds (L := L) (l := l) hq k
  have hb_kq := convCum1D_diff_bounds (L := L) (l := l) hq (k - (q : ℤ))
  have hk_rew : k + 1 - (q : ℤ) = k - (q : ℤ) + 1 := by omega
  have hkm_rew : k - 1 - (q : ℤ) = k - (q : ℤ) - 1 := by omega
  have hstep_g : g (k + 1) - g k =
      (convCum1D L q l (k + 1) - convCum1D L q l k) -
        (convCum1D L q l (k - (q : ℤ) + 1) - convCum1D L q l (k - (q : ℤ))) := by
    dsimp only [g]; unfold intervalProb1D; rw [hk_rew]; ring
  have hlip : |g (k + 1) - g k| ≤ 60 / (q : ℝ) := by
    rw [hstep_g]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hb_k.1, abs_of_nonneg hb_kq.1]
    have h60 : 30 / (q : ℝ) + 30 / (q : ℝ) = 60 / (q : ℝ) := by ring
    linarith [hb_k.2.1, hb_kq.2.1, h60]
  have hfwd : ∀ m : ℤ,
      |g (m + 1) - g m| ≤ (1440 / (q : ℝ)) * ((g m) ^ (2 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) := by
    intro m
    have hbm := convCum1D_diff_bounds (L := L) (l := l) hq m
    have hbmq := convCum1D_diff_bounds (L := L) (l := l) hq (m - (q : ℤ))
    have hm_rew : m + 1 - (q : ℤ) = m - (q : ℤ) + 1 := by omega
    have hsg : g (m + 1) - g m =
        (convCum1D L q l (m + 1) - convCum1D L q l m) -
          (convCum1D L q l (m - (q : ℤ) + 1) - convCum1D L q l (m - (q : ℤ))) := by
      dsimp only [g]; unfold intervalProb1D; rw [hm_rew]; ring
    have hgm_nn : 0 ≤ g m := (intervalProb1D_mem_Icc hq m).1
    rw [hsg]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hbm.1, abs_of_nonneg hbmq.1]
    by_cases h0 : convCum1D L q l (m - (q : ℤ)) = 0
    · have hgm_eq : g m = convCum1D L q l m := by
        dsimp only [g]; unfold intervalProb1D; rw [h0, sub_zero]
      have hm1 : min (convCum1D L q l m) (1 - convCum1D L q l m) ≤ g m := by
        rw [hgm_eq]; exact min_le_left _ _
      have hm2 : min (convCum1D L q l (m - (q : ℤ))) (1 - convCum1D L q l (m - (q : ℤ))) = 0 := by
        rw [h0]; simp
      have hrp1 : (min (convCum1D L q l m) (1 - convCum1D L q l m)) ^ (2 / 3 : ℝ) ≤
          (g m) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow
          (le_min (convCum1D_mem_Icc hq m).1 (sub_nonneg.mpr (convCum1D_mem_Icc hq m).2))
          hm1 (by norm_num)
      have hrp2 : (min (convCum1D L q l (m - (q : ℤ)))
          (1 - convCum1D L q l (m - (q : ℤ)))) ^ (2 / 3 : ℝ) = 0 := by
        rw [hm2, Real.zero_rpow (by norm_num)]
      have h_a := hbm.2.2.1.trans (mul_le_mul_of_nonneg_left (add_le_add hrp1 le_rfl) (by positivity))
      have h_b := hbmq.2.2.1
      rw [hrp2, zero_add] at h_b
      have hrp_nn : 0 ≤ (g m) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hgm_nn _
      have hexp : (720 / (q : ℝ)) * ((g m) ^ (2 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) +
          (720 / (q : ℝ)) * (1 / (q : ℝ) ^ 2) +
          (720 / (q : ℝ)) * (g m) ^ (2 / 3 : ℝ) =
          (1440 / (q : ℝ)) * ((g m) ^ (2 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) := by ring
      linarith [mul_nonneg (show 0 ≤ 720 / (q : ℝ) by positivity) hrp_nn, hexp]
    · by_cases h1 : convCum1D L q l m = 1
      · have hgm_eq : g m = 1 - convCum1D L q l (m - (q : ℤ)) := by
          dsimp only [g]; unfold intervalProb1D; rw [h1]
        have hm1_1 : convCum1D L q l (m + 1) = 1 :=
          le_antisymm (convCum1D_mem_Icc hq (m + 1)).2
            (h1 ▸ convCum1D_mono hq (by omega : m ≤ m + 1))
        have h_a : convCum1D L q l (m + 1) - convCum1D L q l m = 0 := by rw [hm1_1, h1, sub_self]
        have hm2 : min (convCum1D L q l (m - (q : ℤ)))
            (1 - convCum1D L q l (m - (q : ℤ))) ≤ g m := by
          rw [hgm_eq]; exact min_le_right _ _
        have hrp2 : (min (convCum1D L q l (m - (q : ℤ)))
            (1 - convCum1D L q l (m - (q : ℤ)))) ^ (2 / 3 : ℝ) ≤ (g m) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow
            (le_min (convCum1D_mem_Icc hq _).1 (sub_nonneg.mpr (convCum1D_mem_Icc hq _).2))
            hm2 (by norm_num)
        have h_b := hbmq.2.2.1.trans
          (mul_le_mul_of_nonneg_left (add_le_add hrp2 le_rfl) (by positivity))
        have h720_le : (720 / (q : ℝ)) * ((g m) ^ (2 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) ≤
            (1440 / (q : ℝ)) * ((g m) ^ (2 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by norm_num) hq_pos.le) (by positivity)
        linarith
      · -- Both `0 < convCum1D (m - q)` and `convCum1D m < 1`, so `q + 1 ≤ m < q + 2 * l` and `g m ≥ 1 / 2`!
        have hm_lo : (q : ℤ) + 1 ≤ m := by
          by_contra hlt
          exact h0 (convCum1D_eq_zero_of_nonpos (by omega))
        have hm_hi : m < (q : ℤ) + 2 * (l : ℤ) := by
          by_contra hge
          exact h1 (convCum1D_eq_one_of_ge hq hl hlL (by omega))
        have hgm_half : 1 / 2 ≤ g m := by
          have hlo_q : convCum1D L q l (m - (q : ℤ)) ≤ 1 / 4 := by
            unfold convCum1D
            calc
              (1 / (L : ℝ)) * ∑ u : ZMod L,
                  tauCum1D q (m - (q : ℤ) - (snapOffset1D L l u : ℤ))
                ≤ (1 / (L : ℝ)) * ∑ _u : ZMod L, tauCum1D q ((2 * l : ℕ) : ℤ) :=
                  mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum fun u _ => tauCum1D_mono hq (by omega)) (by positivity)
              _ ≤ (1 / (L : ℝ)) * ∑ _u : ZMod L, (1 / 4 : ℝ) :=
                  mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum fun _ _ => tauCum1D_le_quarter hq (by omega))
                    (by positivity)
              _ = 1 / 4 := by
                  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
                  field_simp [hL_pos.ne']
          have hhi_m : 3 / 4 ≤ convCum1D L q l m := by
            unfold convCum1D
            have hper : ∀ u : ZMod L,
                3 / 4 ≤ tauCum1D q (m - (snapOffset1D L l u : ℤ)) := fun u => by
              have hlt_u := snapOffset1D_lt hl hlL u
              have href := one_sub_tauCum1D_eq hq (m - (snapOffset1D L l u : ℤ))
              have hle_q : tauCum1D q ((q : ℤ) - (m - (snapOffset1D L l u : ℤ))) ≤ 1 / 4 :=
                (tauCum1D_mono hq (show (q : ℤ) - (m - (snapOffset1D L l u : ℤ)) ≤ ((2 * l : ℕ) : ℤ)
                  by omega)).trans (tauCum1D_le_quarter hq (by omega))
              linarith
            calc
              (3 / 4 : ℝ) = (1 / (L : ℝ)) * ∑ _u : ZMod L, (3 / 4 : ℝ) := by
                  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
                  field_simp [hL_pos.ne']
              _ ≤ (1 / (L : ℝ)) * ∑ u : ZMod L, tauCum1D q (m - (snapOffset1D L l u : ℤ)) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hper u) (by positivity)
          dsimp only [g]; unfold intervalProb1D
          linarith
        have hrp_half : (1 / 2 : ℝ) ≤ (g m) ^ (2 / 3 : ℝ) := by
          have h12 : (1 / 2 : ℝ) ^ (1 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
          rw [Real.rpow_one] at h12
          exact h12.trans (Real.rpow_le_rpow (by norm_num) hgm_half (by norm_num))
        calc
          (convCum1D L q l (m + 1) - convCum1D L q l m) +
              (convCum1D L q l (m - (q : ℤ) + 1) - convCum1D L q l (m - (q : ℤ)))
            ≤ 30 / (q : ℝ) + 30 / (q : ℝ) := add_le_add hbm.2.1 hbmq.2.1
          _ = (120 / (q : ℝ)) * (1 / 2 : ℝ) := by ring
          _ ≤ (120 / (q : ℝ)) * (g m) ^ (2 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_left hrp_half (by positivity)
          _ ≤ (1440 / (q : ℝ)) * ((g m) ^ (2 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) := by
              have h1' : (120 / (q : ℝ)) * (g m) ^ (2 / 3 : ℝ) ≤
                  (1440 / (q : ℝ)) * (g m) ^ (2 / 3 : ℝ) :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right (by norm_num) hq_pos.le)
                  (Real.rpow_nonneg hgm_nn _)
              have h2' : 0 ≤ (1440 / (q : ℝ)) * (1 / (q : ℝ) ^ 2) := by positivity
              have hexp : (1440 / (q : ℝ)) * ((g m) ^ (2 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) =
                  (1440 / (q : ℝ)) * (g m) ^ (2 / 3 : ℝ) +
                    (1440 / (q : ℝ)) * (1 / (q : ℝ) ^ 2) := by ring
              linarith
  -- Bootstrap `|g (k - 1) - g k|` from `hfwd (k - 1)` (`(k - 1) + 1 = k`)
  have hbwd : |g (k - 1) - g k| ≤
      ((2 * 1440 * ((4 * 1440 : ℝ) ^ 2 + 1)) / (q : ℝ)) *
        ((g k) ^ (2 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) := by
    let u := g (k - 1)
    let v := g k
    have hu_nn : 0 ≤ u := (intervalProb1D_mem_Icc hq (k - 1)).1
    have hv_nn : 0 ≤ v := (intervalProb1D_mem_Icc hq k).1
    have hf0 : |v - u| ≤ (1440 / (q : ℝ)) * (u ^ (2 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) := by
      have h := hfwd (k - 1)
      have : k - 1 + 1 = k := by omega
      rw [this] at h
      exact h
    rw [abs_sub_comm] at hf0
    change |u - v| ≤ _
    by_cases huv : u ≤ 2 * v
    · have hurp : u ^ (2 / 3 : ℝ) ≤ 2 * v ^ (2 / 3 : ℝ) := by
        calc
          u ^ (2 / 3 : ℝ) ≤ (2 * v) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow hu_nn huv (by norm_num)
          _ = (2 : ℝ) ^ (2 / 3 : ℝ) * v ^ (2 / 3 : ℝ) := Real.mul_rpow zero_le_two hv_nn
          _ ≤ 2 * v ^ (2 / 3 : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hv_nn _)
              have : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              simpa using this
      calc
        |u - v| ≤ (1440 / (q : ℝ)) * (2 * v ^ (2 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) :=
            hf0.trans (mul_le_mul_of_nonneg_left (add_le_add hurp le_rfl) (by positivity))
        _ ≤ ((2 * 1440) / (q : ℝ)) * (v ^ (2 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) := by
            have h1 : (1440 / (q : ℝ)) * (1 / (q : ℝ) ^ 2) ≤
                ((2 * 1440) / (q : ℝ)) * (1 / (q : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hq_pos.le)
                (by positivity)
            have hexp1 : (1440 / (q : ℝ)) * (2 * v ^ (2 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) =
                ((2 * 1440) / (q : ℝ)) * v ^ (2 / 3 : ℝ) +
                  (1440 / (q : ℝ)) * (1 / (q : ℝ) ^ 2) := by ring
            have hexp2 : ((2 * 1440) / (q : ℝ)) * (v ^ (2 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) =
                ((2 * 1440) / (q : ℝ)) * v ^ (2 / 3 : ℝ) +
                  ((2 * 1440) / (q : ℝ)) * (1 / (q : ℝ) ^ 2) := by ring
            linarith
        _ ≤ ((2 * 1440 * ((4 * 1440 : ℝ) ^ 2 + 1)) / (q : ℝ)) *
              (v ^ (2 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by norm_num) hq_pos.le) (by positivity)
    · by_cases hsmall_u : u ≤ ((4 * 1440 : ℝ) / (q : ℝ)) ^ 3
      · have hurp : u ^ (2 / 3 : ℝ) ≤ ((4 * 1440 : ℝ) ^ 2) / (q : ℝ) ^ 2 := by
          calc
            u ^ (2 / 3 : ℝ) ≤ (((4 * 1440 : ℝ) / (q : ℝ)) ^ (3 : ℕ)) ^ (2 / 3 : ℝ) :=
                Real.rpow_le_rpow hu_nn hsmall_u (by norm_num)
            _ = ((4 * 1440 : ℝ) / (q : ℝ)) ^ 2 := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
                norm_num
            _ = ((4 * 1440 : ℝ) ^ 2) / (q : ℝ) ^ 2 := div_pow _ _ 2
        calc
          |u - v| ≤ (1440 / (q : ℝ)) * (((4 * 1440 : ℝ) ^ 2) / (q : ℝ) ^ 2 + 1 / (q : ℝ) ^ 2) :=
              hf0.trans (mul_le_mul_of_nonneg_left (add_le_add hurp le_rfl) (by positivity))
          _ = ((1440 * ((4 * 1440 : ℝ) ^ 2 + 1)) / (q : ℝ)) * (1 / (q : ℝ) ^ 2) := by ring
          _ ≤ ((2 * 1440 * ((4 * 1440 : ℝ) ^ 2 + 1)) / (q : ℝ)) *
                (v ^ (2 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) := by
              have h1 : (1440 * ((4 * 1440 : ℝ) ^ 2 + 1)) / (q : ℝ) ≤
                  (2 * 1440 * ((4 * 1440 : ℝ) ^ 2 + 1)) / (q : ℝ) :=
                div_le_div_of_nonneg_right (by norm_num) hq_pos.le
              have h2 : 1 / (q : ℝ) ^ 2 ≤ v ^ (2 / 3 : ℝ) + 1 / (q : ℝ) ^ 2 :=
                le_add_of_nonneg_left (Real.rpow_nonneg hv_nn _)
              exact mul_le_mul h1 h2 (by positivity) (by positivity)
      · -- Impossible case: `u > 2 * v` and `u > (4 * 1440 / q)^3` contradicts `hf0`!
        exfalso
        push Not at huv hsmall_u
        have hu_pos : 0 < u := lt_of_le_of_lt (by positivity) hsmall_u
        let s : ℝ := u ^ (1 / 3 : ℝ)
        have hs_pos : 0 < s := Real.rpow_pos_of_pos hu_pos _
        have hs3 : s ^ 3 = u := by
          dsimp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hu_nn]; norm_num
        have hs2 : s ^ 2 = u ^ (2 / 3 : ℝ) := by
          dsimp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hu_nn]; norm_num
        have hs_gt : (4 * 1440 : ℝ) / (q : ℝ) < s := by
          by_contra hle
          push Not at hle
          have : s ^ 3 ≤ ((4 * 1440 : ℝ) / (q : ℝ)) ^ 3 := pow_le_pow_left₀ hs_pos.le hle 3
          linarith
        have hterm1 : (1440 / (q : ℝ)) * u ^ (2 / 3 : ℝ) < u / 4 := by
          rw [← hs2, ← hs3]
          have : (1440 / (q : ℝ)) * s ^ 2 < (s / 4) * s ^ 2 := by
            refine mul_lt_mul_of_pos_right ?_ (pow_pos hs_pos 2)
            have : 1440 / (q : ℝ) = ((4 * 1440 : ℝ) / (q : ℝ)) / 4 := by ring
            linarith
          linarith [show (s / 4) * s ^ 2 = s ^ 3 / 4 by ring]
        have hterm2 : (1440 / (q : ℝ)) * (1 / (q : ℝ) ^ 2) < u / 4 := by
          have h1 : (1440 / (q : ℝ)) * (1 / (q : ℝ) ^ 2) ≤ ((4 * 1440 : ℝ) / (q : ℝ)) ^ 3 / 4 := by
            rw [div_pow]
            have : (1440 : ℝ) ≤ (4 * 1440 : ℝ) ^ 3 / 4 := by norm_num
            have hdiv := div_le_div_of_nonneg_right this (pow_nonneg hq_pos.le 3)
            linarith [show (1440 / (q : ℝ)) * (1 / (q : ℝ) ^ 2) = 1440 / (q : ℝ) ^ 3 by ring,
              show ((4 * 1440 : ℝ) ^ 3 / 4) / (q : ℝ) ^ 3 =
                ((4 * 1440 : ℝ) ^ 3 / (q : ℝ) ^ 3) / 4 by ring]
          linarith
        have habs_uv : u / 2 < |u - v| := by
          have : u - v ≤ |u - v| := le_abs_self _
          linarith
        linarith
  have hd2 : |g (k + 1) + g (k - 1) - 2 * g k| ≤ 120 / (q : ℝ) ^ 2 := by
    have heq : g (k + 1) + g (k - 1) - 2 * g k =
        (convCum1D L q l (k + 1) + convCum1D L q l (k - 1) - 2 * convCum1D L q l k) -
          (convCum1D L q l (k - (q : ℤ) + 1) + convCum1D L q l (k - (q : ℤ) - 1) -
            2 * convCum1D L q l (k - (q : ℤ))) := by
      dsimp only [g]; unfold intervalProb1D; rw [hk_rew, hkm_rew]; ring
    rw [heq]
    refine (abs_sub _ _).trans ?_
    have h120 : 60 / (q : ℝ) ^ 2 + 60 / (q : ℝ) ^ 2 = 120 / (q : ℝ) ^ 2 := by ring
    linarith [hb_k.2.2.2, hb_kq.2.2.2, h120]
  exact ⟨hlip, hfwd k, hbwd, hd2⟩

/-! #### Regular-grid version of the exterior profile estimate -/

/-- Joint parameter law of `(τ, v) ∈ (Fin d.toNat → Fin q) × Sites d L` with independent
coordinates `τ_j ~ tauWeight1D q` and uniform cell-grid shift `v ~ unifSiteLaw`. -/
def surfaceParamLaw (d : Dim) (L q : ℕ) [NeZero L] (hq : 1 ≤ q) :
    Law ((Fin d.toNat → Fin q) × Sites d L) where
  weight p :=
    (∏ j : Fin d.toNat, tauWeight1D q (p.1 j) / tauTotal1D q) *
      (1 / (Fintype.card (Sites d L) : ℝ))
  nonnegative p := by
    have hZ := (tauTotal1D_bounds hq).2.2
    refine mul_nonneg (Finset.prod_nonneg fun j _ => ?_) (by positivity)
    unfold tauWeight1D; positivity
  total := by
    have hZ := (tauTotal1D_bounds hq).2.2
    have hcard_pos : (0 : ℝ) < Fintype.card (Sites d L) := by
      exact_mod_cast Fintype.card_pos (α := Sites d L)
    rw [Fintype.sum_prod_type]
    have hv : ∀ τ : Fin d.toNat → Fin q,
        (∑ _v : Sites d L,
          (∏ j : Fin d.toNat, tauWeight1D q (τ j) / tauTotal1D q) *
            (1 / (Fintype.card (Sites d L) : ℝ))) =
          ∏ j : Fin d.toNat, tauWeight1D q (τ j) / tauTotal1D q := fun τ => by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hcard_pos.ne']
    simp_rw [hv]
    rw [← Fintype.prod_sum (fun (_ : Fin d.toNat) (r : Fin q) => tauWeight1D q r / tauTotal1D q)]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [← Finset.sum_div]
    exact div_self hZ.ne'

lemma surfaceParamLaw_mean_prod {d : Dim} {L q : ℕ} [NeZero L] (hq : 1 ≤ q)
    (F : Fin d.toNat → Fin q → ZMod L → ℝ) :
    (surfaceParamLaw d L q hq).mean (fun p => ∏ j : Fin d.toNat, F j (p.1 j) (p.2 j)) =
      ∏ j : Fin d.toNat,
        ((1 / (L : ℝ)) * ∑ r : Fin q, (tauWeight1D q r / tauTotal1D q) *
          ∑ v_j : ZMod L, F j r v_j) := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hcard_eq : (1 / (Fintype.card (Sites d L) : ℝ)) =
      ∏ _j : Fin d.toNat, (1 / (L : ℝ)) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div_pow]
    have hc : Fintype.card (Sites d L) = L ^ d.toNat := Phys.card_site d.toNat L
    rw [hc, Nat.cast_pow]
  unfold Law.mean surfaceParamLaw
  dsimp only
  rw [Fintype.sum_prod_type]
  have hterm : ∀ (τ : Fin d.toNat → Fin q) (v : Sites d L),
      (∏ j : Fin d.toNat, tauWeight1D q (τ j) / tauTotal1D q) *
          (1 / (Fintype.card (Sites d L) : ℝ)) *
          (∏ j : Fin d.toNat, F j (τ j) (v j)) =
        (∏ j : Fin d.toNat, (1 / (L : ℝ)) * (tauWeight1D q (τ j) / tauTotal1D q)) *
          (∏ j : Fin d.toNat, F j (τ j) (v j)) := by
    intro τ v
    rw [hcard_eq, Finset.prod_mul_distrib, mul_comm (∏ j, _ / _)]
  simp_rw [hterm, ← Finset.mul_sum]
  have hv_prod : ∀ τ : Fin d.toNat → Fin q,
      (∑ v : Sites d L, ∏ j : Fin d.toNat, F j (τ j) (v j)) =
        ∏ j : Fin d.toNat, ∑ v_j : ZMod L, F j (τ j) v_j := fun τ =>
    (Fintype.prod_sum (fun (j : Fin d.toNat) (v_j : ZMod L) => F j (τ j) v_j)).symm
  simp_rw [hv_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (j : Fin d.toNat) (r : Fin q) =>
    (1 / (L : ℝ)) * (tauWeight1D q r / tauTotal1D q) * ∑ v_j : ZMod L, F j r v_j)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- 1D shift `τ_j + snapOffset1D L l (c_j + τ_j - v_j) ∈ [0, q + 2 * l)` of plane `c_j`. -/
def planeShift1D (L q l : ℕ) (τ_j : Fin q) (v_j c_j : ZMod L) : ℕ :=
  τ_j.val + snapOffset1D L l (c_j + (τ_j.val : ZMod L) - v_j)

lemma planeShift1D_lt {L q l : ℕ} [NeZero L] (hl : 1 ≤ l) (hlL : l ≤ L)
    (τ_j : Fin q) (v_j c_j : ZMod L) :
    planeShift1D L q l τ_j v_j c_j < q + 2 * l := by
  unfold planeShift1D
  have := τ_j.isLt
  have := snapOffset1D_lt hl hlL (c_j + (τ_j.val : ZMod L) - v_j)
  omega

/-- 1D snapped interval on `ZMod L` associated to a `q`-grid corner coordinate `c_j`. -/
def snappedInterval1D (L q l : ℕ) [NeZero L] (τ_j : Fin q) (v_j c_j : ZMod L) : Finset (ZMod L) :=
  Finset.univ.filter fun x_j =>
    planeShift1D L q l τ_j v_j c_j ≤ (x_j - c_j).val ∧
      (x_j - c_j).val < q + planeShift1D L q l τ_j v_j (c_j + (q : ZMod L))

/-- `d`-dimensional snapped box on `Sites d L` associated to a `q`-cube corner `c`. -/
def snappedCube (d : Dim) (L q l : ℕ) [NeZero L]
    (τ : Fin d.toNat → Fin q) (v c : Sites d L) : Region d L :=
  Finset.univ.filter fun x =>
    ∀ j : Fin d.toNat, x j ∈ snappedInterval1D L q l (τ j) (v j) (c j)

/-- Snapped union of cubes `I_{τ, v} = ⋃_{c ∈ S_O} snappedCube(c)` on the regular auxiliary partition. -/
def snappedRegion (d : Dim) (L q l : ℕ) [NeZero L]
    (S_O : Finset (Sites d L)) (τ : Fin d.toNat → Fin q) (v : Sites d L) : Region d L :=
  S_O.biUnion (snappedCube d L q l τ v)

/-- The regular auxiliary surface law `π : Law (Region d L)` for `O = S_O.biUnion (cube q)`. -/
def snappedSurfaceLaw (d : Dim) (L q l : ℕ) [NeZero L] (hq : 1 ≤ q)
    (S_O : Finset (Sites d L)) : Law (Region d L) :=
  pushLaw (surfaceParamLaw d L q hq) (fun p => snappedRegion d L q l S_O p.1 p.2)

/-- Lifted relative integer coordinate in `[1 - q, L - q]` around `c_j : ZMod L`. -/
def relCoord1D (L q : ℕ) (x_j c_j : ZMod L) : ℤ :=
  if (x_j - c_j).val < L - q then ((x_j - c_j).val : ℤ) + 1
  else ((x_j - c_j).val : ℤ) + 1 - (L : ℤ)

/-- Exact 1D partition property: when `q ∣ L`, `1 ≤ l`, `8 * l ≤ q`, `4 * q ≤ L`, every `x_j : ZMod L`
belongs to `snappedInterval1D L q l τ_j v_j c_j` for a unique 1D `q`-corner `c_j`. -/
lemma existsUnique_mem_snappedInterval1D {L q l : ℕ} [NeZero L]
    (hqL_dvd : q ∣ L) (hl : 1 ≤ l) (h8lq : 8 * l ≤ q) (h4qL : 4 * q ≤ L)
    (τ_j : Fin q) (v_j x_j : ZMod L) :
    ∃! c_j : ZMod L, (q ∣ c_j.val) ∧ x_j ∈ snappedInterval1D L q l τ_j v_j c_j := by
  have hq : 1 ≤ q := by omega
  have hlL : l ≤ L := by omega
  let M : ℕ := L / q
  have hMq : M * q = L := Nat.div_mul_cancel hqL_dvd
  have hM_pos : 1 ≤ M := by
    have : 1 * q ≤ M * q := by rw [hMq]; omega
    exact Nat.le_of_mul_le_mul_right this hq
  let E : ℕ → ℕ := fun m => m * q + planeShift1D L q l τ_j v_j ((m * q : ℕ) : ZMod L)
  have hE_step : ∀ m : ℕ, E m + (q - 2 * l) < E (m + 1) ∧ E (m + 1) < E m + (q + 2 * l) := by
    intro m
    dsimp only [E]
    unfold planeShift1D
    have h0 := snapOffset1D_lt hl hlL (((m * q : ℕ) : ZMod L) + (τ_j.val : ZMod L) - v_j)
    have h1 := snapOffset1D_lt hl hlL ((((m + 1) * q : ℕ) : ZMod L) + (τ_j.val : ZMod L) - v_j)
    have hm1 : (m + 1) * q = m * q + q := by ring
    rw [hm1] at h1 ⊢
    omega
  have hE_mono : StrictMono E := strictMono_nat_of_lt_succ fun m => by
    have := (hE_step m).1; omega
  have hE0_lt : E 0 < L := by
    dsimp only [E]; simp only [zero_mul, zero_add]
    have := planeShift1D_lt hl hlL τ_j v_j ((0 * q : ℕ) : ZMod L)
    simpa only [zero_mul, Nat.cast_zero] using this.trans_le (by omega : q + 2 * l ≤ L)
  have hEM : E M = L + E 0 := by
    dsimp only [E]
    rw [hMq, ZMod.natCast_self, zero_mul, Nat.cast_zero, zero_add]
  let t : ℕ := if E 0 ≤ x_j.val then x_j.val else x_j.val + L
  have ht_lo : E 0 ≤ t := by
    dsimp only [t]; split_ifs with h
    · exact h
    · have := ZMod.val_lt x_j; omega
  have ht_hi : t < E M := by
    rw [hEM]; dsimp only [t]; split_ifs with h
    · have := ZMod.val_lt x_j; omega
    · omega
  have ht_cast : (t : ZMod L) = x_j := by
    dsimp only [t]; split_ifs
    · exact ZMod.natCast_zmod_val x_j
    · rw [Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
  have hiff_m : ∀ m < M,
      x_j ∈ snappedInterval1D L q l τ_j v_j ((m * q : ℕ) : ZMod L) ↔
        E m ≤ t ∧ t < E (m + 1) := by
    intro m hm
    have hc_next : ((m * q : ℕ) : ZMod L) + (q : ZMod L) = (((m + 1) * q : ℕ) : ZMod L) := by
      push_cast; ring
    rw [snappedInterval1D, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, hc_next]
    constructor
    · rintro ⟨hlo, hhi⟩
      let t' : ℕ := m * q + (x_j - ((m * q : ℕ) : ZMod L)).val
      have ht'_lo : E m ≤ t' := by dsimp only [E, t']; omega
      have ht'_hi : t' < E (m + 1) := by
        dsimp only [E, t']
        have : (m + 1) * q = m * q + q := by ring
        omega
      have ht'_E0 : E 0 ≤ t' := (hE_mono.monotone (Nat.zero_le m)).trans ht'_lo
      have ht'_EM : t' < E 0 + L := by
        rw [add_comm, ← hEM]
        exact lt_of_lt_of_le ht'_hi (hE_mono.monotone hm)
      have ht'_cast : (t' : ZMod L) = (t : ZMod L) := by
        dsimp only [t']
        rw [Nat.cast_add, ZMod.natCast_zmod_val, ht_cast]; ring
      have htt' : t' = t := by
        rcases le_total t t' with hle | hle
        · have hsub_lt : t' - t < L := by omega
          have hsub_cast : ((t' - t : ℕ) : ZMod L) = 0 := by
            rw [Nat.cast_sub hle, ht'_cast, sub_self]
          have hv := congrArg ZMod.val hsub_cast
          rw [ZMod.val_natCast_of_lt hsub_lt, ZMod.val_zero] at hv
          omega
        · have hsub_lt : t - t' < L := by omega
          have hsub_cast : ((t - t' : ℕ) : ZMod L) = 0 := by
            rw [Nat.cast_sub hle, ht'_cast, sub_self]
          have hv := congrArg ZMod.val hsub_cast
          rw [ZMod.val_natCast_of_lt hsub_lt, ZMod.val_zero] at hv
          omega
      rw [← htt']
      exact ⟨ht'_lo, ht'_hi⟩
    · rintro ⟨hlo, hhi⟩
      have hm_le : m * q ≤ t := (Nat.le_add_right _ _).trans hlo
      let r : ℕ := t - m * q
      have hr_lo : planeShift1D L q l τ_j v_j ((m * q : ℕ) : ZMod L) ≤ r := by
        dsimp only [E] at hlo; dsimp only [r]; omega
      have hr_hi : r < q + planeShift1D L q l τ_j v_j (((m + 1) * q : ℕ) : ZMod L) := by
        dsimp only [E] at hhi; dsimp only [r]
        have : (m + 1) * q = m * q + q := by ring
        omega
      have hr_lt_L : r < L := by
        have := planeShift1D_lt hl hlL τ_j v_j (((m + 1) * q : ℕ) : ZMod L)
        omega
      have hr_eq : (x_j - ((m * q : ℕ) : ZMod L)).val = r := by
        have h1 : x_j - ((m * q : ℕ) : ZMod L) = (r : ZMod L) := by
          dsimp only [r]; rw [Nat.cast_sub hm_le, ht_cast]
        rw [h1, ZMod.val_natCast_of_lt hr_lt_L]
      rw [hr_eq]
      exact ⟨hr_lo, hr_hi⟩
  -- Existence of `m < M` with `E m ≤ t < E (m + 1)`
  have hex_m : ∀ k ≤ M, t < E k → ∃ m < k, E m ≤ t ∧ t < E (m + 1) := by
    intro k
    induction k with
    | zero => intro _ hlt; omega
    | succ k ih =>
      intro hk hlt
      rcases le_or_gt (E k) t with hle | hlt_k
      · exact ⟨k, Nat.lt_succ_self k, hle, hlt⟩
      · obtain ⟨m, hmk, hm1, hm2⟩ := ih (Nat.le_of_succ_le hk) hlt_k
        exact ⟨m, Nat.lt_succ_of_lt hmk, hm1, hm2⟩
  obtain ⟨m₀, hm₀, hEm₀⟩ := hex_m M le_rfl ht_hi
  have hm₀q_lt : m₀ * q < L := by
    rw [← hMq]; exact Nat.mul_lt_mul_of_pos_right hm₀ hq
  refine ⟨((m₀ * q : ℕ) : ZMod L), ⟨?_, (hiff_m m₀ hm₀).mpr hEm₀⟩, ?_⟩
  · rw [ZMod.val_natCast_of_lt hm₀q_lt]; exact dvd_mul_left q m₀
  · rintro c' ⟨⟨m', hm'_eq⟩, hc'_mem⟩
    have hm'_lt : m' < M := by
      have h1 : c'.val < M * q := by rw [hMq]; exact ZMod.val_lt c'
      rw [hm'_eq, mul_comm q m'] at h1
      exact Nat.lt_of_mul_lt_mul_right h1
    have hc'_cast : c' = ((m' * q : ℕ) : ZMod L) := by
      rw [← ZMod.natCast_zmod_val c', hm'_eq, mul_comm]
    rw [hc'_cast] at hc'_mem ⊢
    have hEm' := (hiff_m m' hm'_lt).mp hc'_mem
    have hmm' : m' = m₀ := by
      rcases lt_trichotomy m' m₀ with hlt | rfl | hgt
      · have : E (m' + 1) ≤ E m₀ := hE_mono.monotone hlt
        omega
      · rfl
      · have : E (m₀ + 1) ≤ E m' := hE_mono.monotone hgt
        omega
    rw [hmm']

lemma existsUnique_mem_snappedCube {d : Dim} {L q l : ℕ} [NeZero L]
    (hqL_dvd : q ∣ L) (hl : 1 ≤ l) (h8lq : 8 * l ≤ q) (h4qL : 4 * q ≤ L)
    (τ : Fin d.toNat → Fin q) (v x : Sites d L) :
    ∃! c : Sites d L, c ∈ corners d L q ∧ x ∈ snappedCube d L q l τ v c := by
  have h1D := fun j : Fin d.toNat =>
    existsUnique_mem_snappedInterval1D hqL_dvd hl h8lq h4qL (τ j) (v j) (x j)
  choose c hc huniq using h1D
  refine ⟨c, ⟨?_, ?_⟩, ?_⟩
  · rw [corners, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun j => (hc j).1⟩
  · rw [snappedCube, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun j => (hc j).2⟩
  · rintro c' ⟨hc'_cor, hc'_mem⟩
    funext j
    exact huniq j (c' j) ⟨(Finset.mem_filter.mp hc'_cor).2 j, (Finset.mem_filter.mp hc'_mem).2 j⟩

lemma snappedRegion_compl {d : Dim} {L q l : ℕ} [NeZero L]
    (hqL_dvd : q ∣ L) (hl : 1 ≤ l) (h8lq : 8 * l ≤ q) (h4qL : 4 * q ≤ L)
    {S_O : Finset (Sites d L)} (hS_O : S_O ⊆ corners d L q)
    (τ : Fin d.toNat → Fin q) (v : Sites d L) :
    (snappedRegion d L q l S_O τ v)ᶜ =
      snappedRegion d L q l (corners d L q \ S_O) τ v := by
  ext x
  obtain ⟨c, ⟨hc_cor, hxc⟩, huniq⟩ :=
    existsUnique_mem_snappedCube hqL_dvd hl h8lq h4qL τ v x
  simp only [Finset.mem_compl, snappedRegion, Finset.mem_biUnion, Finset.mem_sdiff]
  constructor
  · intro hnot
    refine ⟨c, ⟨hc_cor, fun hcS => hnot ⟨c, hcS, hxc⟩⟩, hxc⟩
  · rintro ⟨c', ⟨hc'_cor, hc'_nS⟩, hxc'⟩ ⟨c'', hc''_S, hxc''⟩
    have he1 : c' = c := huniq c' ⟨hc'_cor, hxc'⟩
    have he2 : c'' = c := huniq c'' ⟨hS_O hc''_S, hxc''⟩
    exact hc'_nS (he1.trans he2.symm ▸ hc''_S)

/-- Marginal 1D inclusion probability `ℙ(x_j ∈ snappedInterval1D c_j) = intervalProb1D (relCoord1D x_j c_j)`. -/
lemma mean_mem_snappedInterval1D {L q l : ℕ} [NeZero L]
    (hl : 1 ≤ l) (h8lq : 8 * l ≤ q) (h4qL : 4 * q ≤ L) (x_j c_j : ZMod L) :
    ((1 / (L : ℝ)) * ∑ r : Fin q, (tauWeight1D q r / tauTotal1D q) *
      ∑ v_j : ZMod L, if x_j ∈ snappedInterval1D L q l r v_j c_j then (1 : ℝ) else 0) =
    intervalProb1D L q l (relCoord1D L q x_j c_j) := by
  have hq : 1 ≤ q := by omega
  have hlL : l ≤ L := by omega
  have hZ := (tauTotal1D_bounds hq).2.2
  let k₀ : ℕ := (x_j - c_j).val
  -- Pointwise indicator difference: `s₀ < q + s₁` always!
  have hpt : ∀ (r : Fin q) (v_j : ZMod L),
      (if x_j ∈ snappedInterval1D L q l r v_j c_j then (1 : ℝ) else 0) =
        (if planeShift1D L q l r v_j c_j ≤ k₀ then (1 : ℝ) else 0) -
          (if q + planeShift1D L q l r v_j (c_j + (q : ZMod L)) ≤ k₀ then (1 : ℝ) else 0) := by
    intro r v_j
    have hmem_iff : x_j ∈ snappedInterval1D L q l r v_j c_j ↔
        planeShift1D L q l r v_j c_j ≤ k₀ ∧
          k₀ < q + planeShift1D L q l r v_j (c_j + (q : ZMod L)) := by
      simp [snappedInterval1D, k₀]
    have hlt : planeShift1D L q l r v_j c_j <
        q + planeShift1D L q l r v_j (c_j + (q : ZMod L)) := by
      unfold planeShift1D
      have h0 := snapOffset1D_lt hl hlL (c_j + (r.val : ZMod L) - v_j)
      omega
    by_cases h1 : planeShift1D L q l r v_j c_j ≤ k₀ <;>
      by_cases h2 : q + planeShift1D L q l r v_j (c_j + (q : ZMod L)) ≤ k₀
    · have hnot : x_j ∉ snappedInterval1D L q l r v_j c_j := fun hm =>
        not_lt.mpr h2 (hmem_iff.mp hm).2
      simp [hnot, h1, h2]
    · have hmem : x_j ∈ snappedInterval1D L q l r v_j c_j :=
        hmem_iff.mpr ⟨h1, not_le.mp h2⟩
      simp [hmem, h1, h2]
    · exfalso; omega
    · have hnot : x_j ∉ snappedInterval1D L q l r v_j c_j := fun hm => h1 (hmem_iff.mp hm).1
      simp [hnot, h1, h2]
  -- Evaluate each shifted cumulative sum via translation invariance `v_j ↦ a - u` on `ZMod L`
  have hcum : ∀ (a : ZMod L) (m : ℤ),
      ((1 / (L : ℝ)) * ∑ r : Fin q, (tauWeight1D q r / tauTotal1D q) *
        ∑ v_j : ZMod L,
          if (r.val : ℤ) + (snapOffset1D L l (a + (r.val : ZMod L) - v_j) : ℤ) < m then
            (1 : ℝ) else 0) =
      convCum1D L q l m := by
    intro a m
    have hv_inv : ∀ r : Fin q,
        (∑ v_j : ZMod L,
          if (r.val : ℤ) + (snapOffset1D L l (a + (r.val : ZMod L) - v_j) : ℤ) < m then
            (1 : ℝ) else 0) =
        ∑ u : ZMod L,
          if (r.val : ℤ) + (snapOffset1D L l u : ℤ) < m then (1 : ℝ) else 0 := by
      intro r
      let e : ZMod L ≃ ZMod L :=
        { toFun := fun u => a + (r.val : ZMod L) - u
          invFun := fun v_j => a + (r.val : ZMod L) - v_j
          left_inv := fun u => by ring
          right_inv := fun v_j => by ring }
      refine (Equiv.sum_comp e _).symm.trans (Finset.sum_congr rfl fun u _ => ?_)
      have : a + (r.val : ZMod L) - e u = u := by change a + (r.val : ZMod L) - (a + (r.val : ZMod L) - u) = u; ring
      rw [this]
    unfold convCum1D tauCum1D
    congr 1
    simp_rw [hv_inv, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    have hiff : ((r.val : ℤ) + (snapOffset1D L l u : ℤ) < m) ↔
        ((r.val : ℤ) < m - (snapOffset1D L l u : ℤ)) := by omega
    by_cases h : (r.val : ℤ) < m - (snapOffset1D L l u : ℤ)
    · simp [hiff.mpr h, h]
    · have hn : ¬((r.val : ℤ) + (snapOffset1D L l u : ℤ) < m) := fun h' => h (hiff.mp h')
      simp [hn, h]
  simp_rw [hpt, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib, mul_sub]
  have h1 : ((1 / (L : ℝ)) * ∑ r : Fin q, (tauWeight1D q r / tauTotal1D q) *
      ∑ v_j : ZMod L, if planeShift1D L q l r v_j c_j ≤ k₀ then (1 : ℝ) else 0) =
      convCum1D L q l ((k₀ : ℤ) + 1) := by
    rw [← hcum c_j ((k₀ : ℤ) + 1)]
    congr 1; refine Finset.sum_congr rfl fun r _ => ?_
    congr 1; refine Finset.sum_congr rfl fun v_j _ => ?_
    unfold planeShift1D
    have hiff : (r.val + snapOffset1D L l (c_j + (r.val : ZMod L) - v_j) ≤ k₀) ↔
        ((r.val : ℤ) + (snapOffset1D L l (c_j + (r.val : ZMod L) - v_j) : ℤ) < (k₀ : ℤ) + 1) := by
      omega
    by_cases h : r.val + snapOffset1D L l (c_j + (r.val : ZMod L) - v_j) ≤ k₀
    · simp [h, hiff.mp h]
    · have hn : ¬((r.val : ℤ) + (snapOffset1D L l (c_j + (r.val : ZMod L) - v_j) : ℤ) <
          (k₀ : ℤ) + 1) := fun h' => h (hiff.mpr h')
      simp [h, hn]
  have h2 : ((1 / (L : ℝ)) * ∑ r : Fin q, (tauWeight1D q r / tauTotal1D q) *
      ∑ v_j : ZMod L,
        if q + planeShift1D L q l r v_j (c_j + (q : ZMod L)) ≤ k₀ then (1 : ℝ) else 0) =
      convCum1D L q l ((k₀ : ℤ) + 1 - (q : ℤ)) := by
    rw [← hcum (c_j + (q : ZMod L)) ((k₀ : ℤ) + 1 - (q : ℤ))]
    congr 1; refine Finset.sum_congr rfl fun r _ => ?_
    congr 1; refine Finset.sum_congr rfl fun v_j _ => ?_
    unfold planeShift1D
    have hiff : (q + (r.val + snapOffset1D L l (c_j + (q : ZMod L) + (r.val : ZMod L) - v_j)) ≤ k₀) ↔
        ((r.val : ℤ) + (snapOffset1D L l (c_j + (q : ZMod L) + (r.val : ZMod L) - v_j) : ℤ) <
          (k₀ : ℤ) + 1 - (q : ℤ)) := by
      omega
    by_cases h : q + (r.val + snapOffset1D L l (c_j + (q : ZMod L) + (r.val : ZMod L) - v_j)) ≤ k₀
    · simp [h, hiff.mp h]
    · have hn : ¬((r.val : ℤ) +
          (snapOffset1D L l (c_j + (q : ZMod L) + (r.val : ZMod L) - v_j) : ℤ) <
          (k₀ : ℤ) + 1 - (q : ℤ)) := fun h' => h (hiff.mpr h')
      simp [h, hn]
  rw [h1, h2]
  change intervalProb1D L q l ((k₀ : ℤ) + 1) = intervalProb1D L q l (relCoord1D L q x_j c_j)
  unfold relCoord1D
  change _ = intervalProb1D L q l (if k₀ < L - q then (k₀ : ℤ) + 1 else (k₀ : ℤ) + 1 - (L : ℤ))
  split_ifs with hlt
  · rfl
  · have hk₀_lt : k₀ < L := ZMod.val_lt (x_j - c_j)
    rw [intervalProb1D_eq_zero_of_ge hq hl hlL (by omega),
      intervalProb1D_eq_zero_of_nonpos (by omega)]

/-- Product decomposition of `extProfile (snappedSurfaceLaw ...) x ^ 2` across `corners \ S_O`. -/
theorem extProfile_snappedSurfaceLaw_sq {d : Dim} {L q l : ℕ} [NeZero L]
    (hqL_dvd : q ∣ L) (hl : 1 ≤ l) (h8lq : 8 * l ≤ q) (h4qL : 4 * q ≤ L)
    {S_O : Finset (Sites d L)} (hS_O : S_O ⊆ corners d L q) (x : Sites d L) :
    let hq : 1 ≤ q := by omega
    extProfile (snappedSurfaceLaw d L q l hq S_O) x ^ 2 =
      ∑ c ∈ corners d L q \ S_O,
        ∏ j : Fin d.toNat, intervalProb1D L q l (relCoord1D L q (x j) (c j)) := by
  intro hq
  rw [extProfile_sq, snappedSurfaceLaw, pushLaw_mean]
  have hpt : ∀ p : (Fin d.toNat → Fin q) × Sites d L,
      (if x ∈ (snappedRegion d L q l S_O p.1 p.2)ᶜ then (1 : ℝ) else 0) =
        ∑ c ∈ corners d L q \ S_O,
          ∏ j : Fin d.toNat,
            if x j ∈ snappedInterval1D L q l (p.1 j) (p.2 j) (c j) then (1 : ℝ) else 0 := by
    intro ⟨τ, v⟩
    rw [snappedRegion_compl hqL_dvd hl h8lq h4qL hS_O τ v]
    obtain ⟨c₀, ⟨hc₀_cor, hxc₀⟩, huniq⟩ :=
      existsUnique_mem_snappedCube hqL_dvd hl h8lq h4qL τ v x
    have hprod_eq : ∀ c : Sites d L,
        (∏ j : Fin d.toNat,
          if x j ∈ snappedInterval1D L q l (τ j) (v j) (c j) then (1 : ℝ) else 0) =
        if x ∈ snappedCube d L q l τ v c then (1 : ℝ) else 0 := by
      intro c
      by_cases hx : x ∈ snappedCube d L q l τ v c
      · rw [ite_eq_left hx]
        exact Finset.prod_eq_one fun j _ => ite_eq_left ((Finset.mem_filter.mp hx).2 j)
      · rw [ite_eq_right hx]
        have hex_j : ∃ j : Fin d.toNat, x j ∉ snappedInterval1D L q l (τ j) (v j) (c j) := by
          by_contra hall
          push Not at hall
          exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hall⟩)
        obtain ⟨j₀, hj₀⟩ := hex_j
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right hj₀)
    simp_rw [hprod_eq]
    by_cases hc₀_out : c₀ ∈ corners d L q \ S_O
    · have hmem : x ∈ snappedRegion d L q l (corners d L q \ S_O) τ v :=
        Finset.mem_biUnion.mpr ⟨c₀, hc₀_out, hxc₀⟩
      rw [ite_eq_left hmem, Finset.sum_eq_single c₀]
      · exact (ite_eq_left hxc₀).symm
      · intro c hc hne
        rw [ite_eq_right]
        intro hxc
        exact hne (huniq c ⟨(Finset.mem_sdiff.mp hc).1, hxc⟩)
      · intro hnot; exact (hnot hc₀_out).elim
    · have hnot : x ∉ snappedRegion d L q l (corners d L q \ S_O) τ v := by
        intro hmem
        rcases Finset.mem_biUnion.mp hmem with ⟨c, hc, hxc⟩
        have heq := huniq c ⟨(Finset.mem_sdiff.mp hc).1, hxc⟩
        exact hc₀_out (heq ▸ hc)
      rw [ite_eq_right hnot]
      symm
      refine Finset.sum_eq_zero fun c hc => ite_eq_right fun hxc => ?_
      have heq := huniq c ⟨(Finset.mem_sdiff.mp hc).1, hxc⟩
      exact hc₀_out (heq ▸ hc)
  simp_rw [hpt]
  rw [(surfaceParamLaw d L q hq).mean_sum (corners d L q \ S_O)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [surfaceParamLaw_mean_prod hq
    (fun j r v_j => if x j ∈ snappedInterval1D L q l r v_j (c j) then (1 : ℝ) else 0)]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact mean_mem_snappedInterval1D hl h8lq h4qL (x j) (c j)

/-- Active 1D `q`-corners for site coordinate `x_j` (at most `3` corners!). -/
private def activeCorners1D (L q : ℕ) (x_j : ZMod L) : Finset (ZMod L) :=
  ({0, 1, 2} : Finset ℕ).image fun k =>
    (((x_j.val / q) * q : ℕ) : ZMod L) - ((k * q : ℕ) : ZMod L)

private lemma mem_activeCorners1D_of_intervalProb_ne_zero {L q l : ℕ} [NeZero L]
    (hqL_dvd : q ∣ L) (hl : 1 ≤ l) (h8lq : 8 * l ≤ q) (h4qL : 4 * q ≤ L)
    {x_j c_j : ZMod L} (hc_dvd : q ∣ c_j.val)
    (hne : intervalProb1D L q l (relCoord1D L q x_j c_j) ≠ 0) :
    c_j ∈ activeCorners1D L q x_j := by
  have hq : 1 ≤ q := by omega
  have hlL : l ≤ L := by omega
  have hr_lt : (x_j - c_j).val < 3 * q := by
    by_contra hge
    push Not at hge
    apply hne
    unfold relCoord1D
    split_ifs with hlt
    · exact intervalProb1D_eq_zero_of_ge hq hl hlL (by omega)
    · have hv_lt : (x_j - c_j).val < L := ZMod.val_lt _
      exact intervalProb1D_eq_zero_of_nonpos (by omega)
  let m₀ : ℕ := x_j.val / q
  let r₀ : ℕ := x_j.val % q
  have hr₀_lt : r₀ < q := Nat.mod_lt x_j.val hq
  have hx_decomp : x_j = ((m₀ * q : ℕ) : ZMod L) + (r₀ : ZMod L) := by
    have hdiv : q * m₀ + r₀ = x_j.val := Nat.div_add_mod x_j.val q
    rw [mul_comm] at hdiv
    conv_lhs => rw [← ZMod.natCast_zmod_val x_j, ← hdiv, Nat.cast_add]
  obtain ⟨m, hm_eq⟩ := hc_dvd
  have hc_cast : c_j = ((m * q : ℕ) : ZMod L) := by
    rw [← ZMod.natCast_zmod_val c_j, hm_eq, mul_comm]
  let r : ℕ := (x_j - c_j).val
  let Z_diff : ℤ := ((m₀ : ℤ) - (m : ℤ)) * (q : ℤ) - ((r : ℤ) - (r₀ : ℤ))
  have hdiff_cast : (Z_diff : ZMod L) = 0 := by
    have h1 : (r : ZMod L) = x_j - c_j := ZMod.natCast_zmod_val _
    dsimp only [Z_diff]
    push_cast
    rw [h1, hx_decomp, hc_cast]
    push_cast; ring
  have hL_dvd : (L : ℤ) ∣ Z_diff :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd Z_diff L).mp hdiff_cast
  have hq_dvd_L : (q : ℤ) ∣ (L : ℤ) := by exact_mod_cast hqL_dvd
  have hq_dvd_sub : (q : ℤ) ∣ ((r : ℤ) - (r₀ : ℤ)) := by
    have h1 : (q : ℤ) ∣ Z_diff := dvd_trans hq_dvd_L hL_dvd
    have h2 : (q : ℤ) ∣ ((m₀ : ℤ) - (m : ℤ)) * (q : ℤ) := dvd_mul_left (q : ℤ) _
    simpa [Z_diff] using dvd_sub h2 h1
  obtain ⟨k_z, hk_z⟩ := hq_dvd_sub
  have hk_bounds : 0 ≤ k_z ∧ k_z ≤ 2 := by
    have hlo : -(q : ℤ) < k_z * (q : ℤ) := by
      rw [mul_comm, ← hk_z]; dsimp only [r]; omega
    have hhi : k_z * (q : ℤ) < 3 * (q : ℤ) := by
      rw [mul_comm, ← hk_z]; dsimp only [r]; omega
    constructor <;> nlinarith
  let k : ℕ := k_z.toNat
  have hk_eq : (k : ℤ) = k_z := Int.toNat_of_nonneg hk_bounds.1
  have hk_le2 : k ≤ 2 := by omega
  have hk_mem : k ∈ ({0, 1, 2} : Finset ℕ) := by
    interval_cases k <;> simp
  unfold activeCorners1D
  refine Finset.mem_image.mpr ⟨k, hk_mem, ?_⟩
  change ((m₀ * q : ℕ) : ZMod L) - ((k * q : ℕ) : ZMod L) = c_j
  have hrr₀ : (r : ZMod L) - (r₀ : ZMod L) = ((k * q : ℕ) : ZMod L) := by
    have hcast_z : (((r : ℤ) - (r₀ : ℤ) : ℤ) : ZMod L) = (((k : ℤ) * (q : ℤ) : ℤ) : ZMod L) := by
      rw [hk_eq, mul_comm, ← hk_z]
    push_cast at hcast_z
    rw [Nat.cast_mul]
    exact hcast_z
  have hr_eq' : (r : ZMod L) = x_j - c_j := ZMod.natCast_zmod_val _
  rw [← hrr₀, hr_eq', hx_decomp]
  abel

private lemma intervalProb1D_relCoord_step {L q l : ℕ} [NeZero L]
    (hl : 1 ≤ l) (h8lq : 8 * l ≤ q) (h4qL : 4 * q ≤ L) (x_j c_j : ZMod L) :
    intervalProb1D L q l (relCoord1D L q (x_j + 1) c_j) =
      intervalProb1D L q l (relCoord1D L q x_j c_j + 1) ∧
    intervalProb1D L q l (relCoord1D L q (x_j - 1) c_j) =
      intervalProb1D L q l (relCoord1D L q x_j c_j - 1) := by
  have hq : 1 ≤ q := by omega
  have hlL : l ≤ L := by omega
  have h1L : 1 < L := by omega
  have hval1 : (1 : ZMod L).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast_of_lt h1L]
  let r : ℕ := (x_j - c_j).val
  have hr_lt : r < L := ZMod.val_lt _
  constructor
  · have hplus : (x_j + 1 - c_j).val = if r + 1 < L then r + 1 else 0 := by
      have heq : x_j + 1 - c_j = ((r + 1 : ℕ) : ZMod L) := by
        dsimp only [r]; rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]; abel
      rw [heq]
      split_ifs with hlt
      · exact ZMod.val_natCast_of_lt hlt
      · have hr1 : r + 1 = L := by omega
        rw [hr1, ZMod.natCast_self, ZMod.val_zero]
    unfold relCoord1D
    change intervalProb1D L q l
        (if (x_j + 1 - c_j).val < L - q then ((x_j + 1 - c_j).val : ℤ) + 1
         else ((x_j + 1 - c_j).val : ℤ) + 1 - (L : ℤ)) =
      intervalProb1D L q l ((if r < L - q then (r : ℤ) + 1 else (r : ℤ) + 1 - (L : ℤ)) + 1)
    rw [hplus]
    by_cases hr1_L : r + 1 < L
    · rw [ite_eq_left hr1_L]
      by_cases hcut : r + 1 = L - q
      · have h1 : ¬(r + 1 < L - q) := by omega
        have h2 : r < L - q := by omega
        rw [ite_eq_right h1, ite_eq_left h2,
          intervalProb1D_eq_zero_of_nonpos (by omega),
          intervalProb1D_eq_zero_of_ge hq hl hlL (by omega)]
      · by_cases hlt : r + 1 < L - q
        · have h2 : r < L - q := by omega
          rw [ite_eq_left hlt, ite_eq_left h2]; push_cast; ring_nf
        · have h2 : ¬(r < L - q) := by omega
          rw [ite_eq_right hlt, ite_eq_right h2]; push_cast; ring_nf
    · have hr_eq : r = L - 1 := by omega
      rw [ite_eq_right hr1_L, ite_eq_left (by omega : 0 < L - q),
        ite_eq_right (by omega : ¬(r < L - q))]
      have harg : ((r : ℤ) + 1 - (L : ℤ)) + 1 = (0 : ℤ) + 1 := by omega
      rw [harg]; simp
  · have hminus : (x_j - 1 - c_j).val = if 0 < r then r - 1 else L - 1 := by
      split_ifs with hr0
      · have heq : x_j - 1 - c_j = ((r - 1 : ℕ) : ZMod L) := by
          dsimp only [r]
          rw [Nat.cast_sub hr0, Nat.cast_one, ZMod.natCast_zmod_val]; abel
        rw [heq, ZMod.val_natCast_of_lt (by omega)]
      · have hr_z : r = 0 := by omega
        have hxc : x_j - c_j = 0 := (ZMod.val_eq_zero _).mp hr_z
        have heq : x_j - 1 - c_j = ((L - 1 : ℕ) : ZMod L) := by
          have : x_j - 1 - c_j = (x_j - c_j) - 1 := by abel
          rw [this, hxc, zero_sub, Nat.cast_sub (by omega : 1 ≤ L), ZMod.natCast_self,
            Nat.cast_one, zero_sub]
        rw [heq, ZMod.val_natCast_of_lt (by omega)]
    unfold relCoord1D
    change intervalProb1D L q l
        (if (x_j - 1 - c_j).val < L - q then ((x_j - 1 - c_j).val : ℤ) + 1
         else ((x_j - 1 - c_j).val : ℤ) + 1 - (L : ℤ)) =
      intervalProb1D L q l ((if r < L - q then (r : ℤ) + 1 else (r : ℤ) + 1 - (L : ℤ)) - 1)
    rw [hminus]
    by_cases hr0 : 0 < r
    · rw [ite_eq_left hr0]
      by_cases hcut : r = L - q
      · rw [ite_eq_left (by omega : r - 1 < L - q), ite_eq_right (by omega : ¬(r < L - q)),
          intervalProb1D_eq_zero_of_ge hq hl hlL (by omega),
          intervalProb1D_eq_zero_of_nonpos (by omega)]
      · by_cases hlt : r < L - q
        · rw [ite_eq_left (by omega : r - 1 < L - q), ite_eq_left hlt]
          congr 1; omega
        · rw [ite_eq_right (by omega : ¬(r - 1 < L - q)), ite_eq_right hlt]
          congr 1; omega
    · have hr_z : r = 0 := by omega
      rw [ite_eq_right hr0, hr_z, ite_eq_right (by omega : ¬(L - 1 < L - q)),
        ite_eq_left (by omega : 0 < L - q)]
      congr 1; omega

/-- Two consequences common to all surface laws. Only the first and second
differences of the squared profile are needed. -/
lemma profile_regular_of_sq {d : Dim} {L q : ℕ} [NeZero L] (hL : 3 ≤ L)
    (hq : 1 ≤ q) (π : Law (Region d L)) {C_eq47 C_d2 : ℝ} (hc : 0 ≤ C_eq47)
    (heq47 : ∀ x y : Sites d L, (torusGraph d.toNat L).Adj x y →
      |extProfile π y ^ 2 - extProfile π x ^ 2| ≤ C_eq47 / (q : ℝ) *
        (extProfile π x ^ (4 / 3 : ℝ) + 1 / (q : ℝ)^2))
    (hd2 : ∀ z : Sites d L, ∀ a : Fin d.toNat,
      |extProfile π (z + (Pi.single a 1 : Sites d L)) ^ 2 +
       extProfile π (z - (Pi.single a 1 : Sites d L)) ^ 2 -
       2 * extProfile π z ^ 2| ≤ C_d2 / (q:ℝ)^2) :
    (∀ x y : Sites d L, (torusGraph d.toNat L).Adj x y →
      |extProfile π y - extProfile π x| ≤ (2 * C_eq47 + 4) / (q : ℝ)) ∧
    (∀ x : Sites d L,
      |∑ y ∈ Finset.univ.filter (fun y => (torusGraph d.toNat L).Adj x y),
        (extProfile π y ^ 2 - extProfile π x ^ 2)| ≤ ((d.toNat : ℝ) * C_d2) / (q : ℝ) ^ 2) := by
  let φ := extProfile π
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  -- 2. Deduce `|φ y - φ x| ≤ (2 * C_eq47 + 4) / q` from Equation (4.7)
  have hφ_lip : ∀ x y : Sites d L, (torusGraph d.toNat L).Adj x y →
      |φ y - φ x| ≤ (2 * C_eq47 + 4) / (q : ℝ) := by
    have hdir : ∀ u v : Sites d L, (torusGraph d.toNat L).Adj u v → φ u ≤ φ v →
        φ v - φ u ≤ (2 * C_eq47 + 4) / (q : ℝ) := by
      intro u v hadj_uv huv
      have h47 := heq47 u v hadj_uv
      have hu_mem : φ u ∈ Set.Icc (0 : ℝ) 1 := extProfile_mem_Icc π u
      have hv_mem : φ v ∈ Set.Icc (0 : ℝ) 1 := extProfile_mem_Icc π v
      have hC_nn : 0 ≤ C_eq47 := hc
      by_cases hu_small : φ u ≤ 1 / (q : ℝ)
      · have hurp : φ u ^ (4 / 3 : ℝ) ≤ 1 / (q : ℝ) := by
          calc
            φ u ^ (4 / 3 : ℝ) ≤ (1 / (q : ℝ)) ^ (4 / 3 : ℝ) :=
              Real.rpow_le_rpow hu_mem.1 hu_small (by norm_num)
            _ ≤ (1 / (q : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by positivity)
                (div_le_one_of_le₀ (by exact_mod_cast hq : (1 : ℝ) ≤ q) hq_pos.le)
                (by norm_num)
            _ = 1 / (q : ℝ) := Real.rpow_one _
        have h1q2 : 1 / (q : ℝ) ^ 2 ≤ 1 / (q : ℝ) := by
          rw [div_le_div_iff₀ (pow_pos hq_pos 2) hq_pos, one_mul, one_mul]
          have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
          nlinarith
        have hv_sq : φ v ^ 2 ≤ (2 * C_eq47 + 1) / (q : ℝ) ^ 2 := by
          have hsum_le : φ u ^ (4 / 3 : ℝ) + 1 / (q : ℝ) ^ 2 ≤ 2 / (q : ℝ) := by
            linarith [show 1 / (q : ℝ) + 1 / (q : ℝ) = 2 / (q : ℝ) by ring]
          have h1 : φ v ^ 2 - φ u ^ 2 ≤ (C_eq47 / (q : ℝ)) * (2 / (q : ℝ)) :=
            ((le_abs_self _).trans h47).trans
              (mul_le_mul_of_nonneg_left hsum_le (div_nonneg hC_nn hq_pos.le))
          have h2 : φ u ^ 2 ≤ 1 / (q : ℝ) ^ 2 := by
            have := pow_le_pow_left₀ hu_mem.1 hu_small 2
            simpa [div_pow] using this
          linarith [show (C_eq47 / (q : ℝ)) * (2 / (q : ℝ)) = (2 * C_eq47) / (q : ℝ) ^ 2 by ring,
            show (2 * C_eq47) / (q : ℝ) ^ 2 + 1 / (q : ℝ) ^ 2 = (2 * C_eq47 + 1) / (q : ℝ) ^ 2 by ring]
        have hv_le : φ v ≤ (2 * C_eq47 + 4) / (q : ℝ) := by
          have h1 : (2 * C_eq47 + 1) / (q : ℝ) ^ 2 ≤ ((2 * C_eq47 + 4) / (q : ℝ)) ^ 2 := by
            rw [div_pow, div_le_div_iff₀ (pow_pos hq_pos 2) (pow_pos hq_pos 2)]
            exact mul_le_mul_of_nonneg_right (by nlinarith [hC_nn]) (sq_nonneg (q : ℝ))
          have hB_nn : 0 ≤ (2 * C_eq47 + 4) / (q : ℝ) := div_nonneg (by linarith) hq_pos.le
          nlinarith [hv_sq.trans h1, hv_mem.1, hB_nn]
        linarith [hu_mem.1]
      · push Not at hu_small
        have hu_pos : 0 < φ u := lt_trans (by positivity) hu_small
        have hsum_pos : 0 < φ v + φ u := by linarith [hv_mem.1]
        have hurp_le : φ u ^ (4 / 3 : ℝ) ≤ φ u := by
          have h1 := Real.rpow_le_rpow_of_exponent_ge hu_pos hu_mem.2
            (by norm_num : (1 : ℝ) ≤ 4 / 3)
          rwa [Real.rpow_one] at h1
        have h1q2_le : 1 / (q : ℝ) ^ 2 ≤ φ u := by
          have h1 : 1 / (q : ℝ) ^ 2 ≤ 1 / (q : ℝ) := by
            rw [div_le_div_iff₀ (pow_pos hq_pos 2) hq_pos, one_mul, one_mul]
            have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
            nlinarith
          linarith
        have hsq_diff : (φ v - φ u) * (φ v + φ u) ≤ ((2 * C_eq47) / (q : ℝ)) * φ u := by
          calc
            (φ v - φ u) * (φ v + φ u) = φ v ^ 2 - φ u ^ 2 := by ring
            _ ≤ |φ v ^ 2 - φ u ^ 2| := le_abs_self _
            _ ≤ (C_eq47 / (q : ℝ)) * (φ u ^ (4 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) := h47
            _ ≤ (C_eq47 / (q : ℝ)) * (φ u + φ u) :=
                mul_le_mul_of_nonneg_left (add_le_add hurp_le h1q2_le)
                  (div_nonneg hC_nn hq_pos.le)
            _ = ((2 * C_eq47) / (q : ℝ)) * φ u := by ring
        have hmul_ge : ((2 * C_eq47) / (q : ℝ)) * φ u ≤
            ((2 * C_eq47 + 4) / (q : ℝ)) * (φ v + φ u) := by
          have h1 : (2 * C_eq47) / (q : ℝ) ≤ (2 * C_eq47 + 4) / (q : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hq_pos.le
          have h2 : φ u ≤ φ v + φ u := le_add_of_nonneg_left hv_mem.1
          exact mul_le_mul h1 h2 hu_mem.1 (div_nonneg (by linarith) hq_pos.le)
        exact le_of_mul_le_mul_right (hsq_diff.trans hmul_ge) hsum_pos
    intro x y hadj
    rcases le_total (φ x) (φ y) with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hdir x y hadj hxy
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hdir y x hadj.symm hyx
  have hlap : ∀ x : Sites d L,
      |∑ y ∈ Finset.univ.filter (fun y => (torusGraph d.toNat L).Adj x y),
        (φ y ^ 2 - φ x ^ 2)| ≤ ((d.toNat : ℝ) * C_d2) / (q : ℝ) ^ 2 := by
    intro x
    have h1L : 1 < L := by omega
    have hone_ne : (1 : ZMod L) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_zero, ← Nat.cast_one, ZMod.val_natCast_of_lt h1L] at hv
      omega
    have htwo_ne : (2 : ZMod L) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      have h2L : 2 < L := by omega
      rw [ZMod.val_zero, show (2 : ZMod L) = ((2 : ℕ) : ZMod L) by norm_num,
        ZMod.val_natCast_of_lt h2L] at hv
      omega
    -- Bijection between neighbors of `x` and `Fin d.toNat × Bool` (`x ± e_a`)
    let nbr : Fin d.toNat × Bool → Sites d L := fun p =>
      if p.2 then x + (Pi.single p.1 1 : Sites d L) else x - (Pi.single p.1 1 : Sites d L)
    have hnbr_inj : Function.Injective nbr := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ he
      by_cases ha : a₁ = a₂
      · subst ha
        cases b₁ <;> cases b₂
        · rfl
        · exfalso
          have h1 := congrFun he a₁
          simp only [nbr, ↓reduceIte, Bool.false_eq_true, Pi.sub_apply, Pi.add_apply,
            Pi.single_eq_same] at h1
          have h2eq : (2 : ZMod L) = 0 := by
            have hadd := congrArg (fun z => z - x a₁ + 1) h1
            have lhs : (x a₁ - 1) - x a₁ + 1 = (0 : ZMod L) := by ring
            have rhs : (x a₁ + 1) - x a₁ + 1 = (2 : ZMod L) := by ring
            exact rhs.symm.trans (hadd.symm.trans lhs)
          exact htwo_ne h2eq
        · exfalso
          have h1 := congrFun he a₁
          simp only [nbr, ↓reduceIte, Bool.false_eq_true, Pi.sub_apply, Pi.add_apply,
            Pi.single_eq_same] at h1
          have h2eq : (2 : ZMod L) = 0 := by
            have hadd := congrArg (fun z => z - x a₁ + 1) h1
            have lhs : (x a₁ + 1) - x a₁ + 1 = (2 : ZMod L) := by ring
            have rhs : (x a₁ - 1) - x a₁ + 1 = (0 : ZMod L) := by ring
            exact lhs.symm.trans (hadd.trans rhs)
          exact htwo_ne h2eq
        · rfl
      · exfalso
        have h1 := congrFun he a₁
        cases b₁ <;> cases b₂ <;>
          simp only [nbr, ↓reduceIte, Bool.false_eq_true, Pi.add_apply, Pi.sub_apply,
            Pi.single_eq_same, Pi.single_eq_of_ne ha, add_zero, sub_zero] at h1
        · exact hone_ne (sub_eq_self.mp h1)
        · exact hone_ne (sub_eq_self.mp h1)
        · exact hone_ne (add_eq_left.mp h1)
        · exact hone_ne (add_eq_left.mp h1)
    have hnbr_set : Finset.univ.filter (fun y => (torusGraph d.toNat L).Adj x y) =
        Finset.univ.image nbr := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.exists,
        Bool.exists_bool, nbr, ↓reduceIte, Bool.false_eq_true]
      constructor
      · rintro ⟨_, a, h | h⟩
        · exact ⟨a, Or.inr h.symm⟩
        · exact ⟨a, Or.inl (by rw [h]; abel_nf)⟩
      · rintro ⟨a, rfl | rfl⟩
        · refine ⟨fun he => ?_, a, Or.inr (by abel_nf)⟩
          have hj := congrFun he a
          simp only [Pi.sub_apply, Pi.single_eq_same] at hj
          exact hone_ne (sub_eq_self.mp hj.symm)
        · refine ⟨fun he => ?_, a, Or.inl rfl⟩
          have hj := congrFun he a
          simp only [Pi.add_apply, Pi.single_eq_same] at hj
          exact hone_ne (add_eq_left.mp hj.symm)
    rw [hnbr_set, Finset.sum_image fun p _ q' _ h => hnbr_inj h, Fintype.sum_prod_type]
    have hbool : ∀ a : Fin d.toNat,
        (∑ b : Bool, (φ (nbr (a, b)) ^ 2 - φ x ^ 2)) =
          φ (x + (Pi.single a 1 : Sites d L)) ^ 2 +
            φ (x - (Pi.single a 1 : Sites d L)) ^ 2 - 2 * φ x ^ 2 := by
      intro a
      simp only [Fintype.sum_bool, nbr, ↓reduceIte, Bool.false_eq_true]
      ring
    simp_rw [hbool]
    calc
      |∑ a : Fin d.toNat,
          (φ (x + (Pi.single a 1 : Sites d L)) ^ 2 +
            φ (x - (Pi.single a 1 : Sites d L)) ^ 2 - 2 * φ x ^ 2)|
        ≤ ∑ a : Fin d.toNat,
            |φ (x + (Pi.single a 1 : Sites d L)) ^ 2 +
              φ (x - (Pi.single a 1 : Sites d L)) ^ 2 - 2 * φ x ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin d.toNat, C_d2 / (q : ℝ) ^ 2 := Finset.sum_le_sum fun a _ => hd2 x a
      _ = ((d.toNat : ℝ) * C_d2) / (q : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  exact ⟨hφ_lip,hlap⟩

/-- **Regular-grid analogue of Equation (4.7) for `snappedSurfaceLaw`**
Along every nearest-neighbor bond `(torusGraph d.toNat L).Adj x y`, `φ = extProfile π` satisfies:
1. **First difference**: `|φ y ^ 2 - φ x ^ 2| ≤ (C / q) * (φ x ^ (4 / 3) + 1 / q ^ 2)`,
2. **Lipschitz bound**: `|φ y - φ x| ≤ C / q`,
3. **Axis second-difference bound**: `|φ (z + e_a)^2 + φ (z - e_a)^2 - 2 * φ z ^ 2| ≤ C / q ^ 2`,
4. **Discrete Laplacian bound**: `|∑_{y ~ x} (φ y ^ 2 - φ x ^ 2)| ≤ C / q ^ 2`. -/
theorem snappedSurfaceLaw_profile_bounds (d : Dim) :
    ∃ C_φ : ℝ, 0 < C_φ ∧
      ∀ (L q l : ℕ) [NeZero L]
        (_hqL_dvd : q ∣ L) (hl : 1 ≤ l) (h8lq : 8 * l ≤ q) (_h4qL : 4 * q ≤ L)
        {S_O : Finset (Sites d L)} (_hS_O : S_O ⊆ corners d L q),
        let hq : 1 ≤ q := by omega
        let π := snappedSurfaceLaw d L q l hq S_O
        let φ := extProfile π
        (∀ x y : Sites d L, (torusGraph d.toNat L).Adj x y →
          |φ y ^ 2 - φ x ^ 2| ≤ (C_φ / (q : ℝ)) * (φ x ^ (4 / 3 : ℝ) + 1 / (q : ℝ) ^ 2)) ∧
        (∀ x y : Sites d L, (torusGraph d.toNat L).Adj x y →
          |φ y - φ x| ≤ C_φ / (q : ℝ)) ∧
        (∀ z : Sites d L, ∀ a : Fin d.toNat,
          |φ (z + (Pi.single a 1 : Sites d L)) ^ 2 +
            φ (z - (Pi.single a 1 : Sites d L)) ^ 2 -
            2 * φ z ^ 2| ≤ C_φ / (q : ℝ) ^ 2) ∧
        (∀ x : Sites d L,
          |∑ y ∈ Finset.univ.filter (fun y => (torusGraph d.toNat L).Adj x y),
            (φ y ^ 2 - φ x ^ 2)| ≤ C_φ / (q : ℝ) ^ 2) := by
  let C₁ : ℝ := 2 * 1440 * ((4 * 1440 : ℝ) ^ 2 + 1)
  let C_eq47 : ℝ := (6 : ℝ) ^ d.toNat * C₁
  let C_d2 : ℝ := (9 : ℝ) ^ d.toNat * 120
  let C_tot : ℝ := max (max C_eq47 (2 * C_eq47 + 4)) ((d.toNat : ℝ) * C_d2 + C_d2)
  have hC_pos : 0 < C_tot := by
    have : 0 < 2 * C_eq47 + 4 := by dsimp only [C_eq47, C₁]; positivity
    exact lt_of_lt_of_le this ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨C_tot, hC_pos, ?_⟩
  intro L q l _ hqL_dvd hl h8lq h4qL S_O hS_O hq π φ
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hlL : l ≤ L := by omega
  let P_c : Sites d L → Sites d L → ℝ := fun c x =>
    ∏ j : Fin d.toNat, intervalProb1D L q l (relCoord1D L q (x j) (c j))
  have hφ_sq : ∀ x : Sites d L, φ x ^ 2 = ∑ c ∈ corners d L q \ S_O, P_c c x :=
    extProfile_snappedSurfaceLaw_sq hqL_dvd hl h8lq h4qL hS_O
  have hPc_nn : ∀ c x, 0 ≤ P_c c x := fun c x =>
    Finset.prod_nonneg fun j _ => (intervalProb1D_mem_Icc hq _).1
  have hact_card : ∀ w : Sites d L, ∀ j : Fin d.toNat, (activeCorners1D L q (w j)).card ≤ 3 :=
    fun w j => Finset.card_image_le.trans (by decide)
  -- 1. Proof of Equation (4.7)
  have heq47 : ∀ x y : Sites d L, (torusGraph d.toNat L).Adj x y →
      |φ y ^ 2 - φ x ^ 2| ≤ (C_eq47 / (q : ℝ)) * (φ x ^ (4 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) := by
    intro x y hadj
    rcases hadj with ⟨_, j₀, hstep⟩
    let S_act : Finset (Sites d L) :=
      (Fintype.piFinset fun j : Fin d.toNat =>
        activeCorners1D L q (x j) ∪ activeCorners1D L q (y j)) ∩ (corners d L q \ S_O)
    have hcard_act : (S_act.card : ℝ) ≤ (6 : ℝ) ^ d.toNat := by
      have hnat : S_act.card ≤ 6 ^ d.toNat := by
        refine (Finset.card_le_card Finset.inter_subset_left).trans ?_
        rw [Fintype.card_piFinset]
        calc
          ∏ j : Fin d.toNat, (activeCorners1D L q (x j) ∪ activeCorners1D L q (y j)).card
            ≤ ∏ _j : Fin d.toNat, 6 := Finset.prod_le_prod fun j _ =>
                (Finset.card_union_le _ _).trans
                  (by have := hact_card x j; have := hact_card y j; omega)
          _ = 6 ^ d.toNat := by simp
      exact_mod_cast hnat
    have hdiff_sum : φ y ^ 2 - φ x ^ 2 = ∑ c ∈ S_act, (P_c c y - P_c c x) := by
      rw [hφ_sq y, hφ_sq x, ← Finset.sum_sub_distrib]
      symm
      refine Finset.sum_subset Finset.inter_subset_right fun c hc hc_not => ?_
      have hc_cor : c ∈ corners d L q := (Finset.mem_sdiff.mp hc).1
      have hnot_pi : c ∉ Fintype.piFinset fun j =>
          activeCorners1D L q (x j) ∪ activeCorners1D L q (y j) :=
        fun hpi => hc_not (Finset.mem_inter.mpr ⟨hpi, hc⟩)
      rw [Fintype.mem_piFinset] at hnot_pi
      push Not at hnot_pi
      obtain ⟨j₁, hj₁⟩ := hnot_pi
      have hx0 : intervalProb1D L q l (relCoord1D L q (x j₁) (c j₁)) = 0 := by
        by_contra hne
        exact hj₁ (Finset.mem_union_left _
          (mem_activeCorners1D_of_intervalProb_ne_zero hqL_dvd hl h8lq h4qL
            ((Finset.mem_filter.mp hc_cor).2 j₁) hne))
      have hy0 : intervalProb1D L q l (relCoord1D L q (y j₁) (c j₁)) = 0 := by
        by_contra hne
        exact hj₁ (Finset.mem_union_right _
          (mem_activeCorners1D_of_intervalProb_ne_zero hqL_dvd hl h8lq h4qL
            ((Finset.mem_filter.mp hc_cor).2 j₁) hne))
      have hPx0 : P_c c x = 0 := Finset.prod_eq_zero (Finset.mem_univ j₁) hx0
      have hPy0 : P_c c y = 0 := Finset.prod_eq_zero (Finset.mem_univ j₁) hy0
      rw [hPy0, hPx0, sub_self]
    have hper_c : ∀ c ∈ S_act,
        |P_c c y - P_c c x| ≤ (C₁ / (q : ℝ)) * (φ x ^ (4 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) := by
      intro c hc
      have hc_out : c ∈ corners d L q \ S_O := (Finset.mem_inter.mp hc).2
      let P_perp : ℝ := ∏ j ∈ Finset.univ.erase j₀,
        intervalProb1D L q l (relCoord1D L q (x j) (c j))
      have hP_mem : P_perp ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨Finset.prod_nonneg fun j _ => (intervalProb1D_mem_Icc hq _).1, ?_⟩
        dsimp only [P_perp]
        have hle1 : ∀ S : Finset (Fin d.toNat),
            (∏ j ∈ S, intervalProb1D L q l (relCoord1D L q (x j) (c j))) ≤ 1 := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | @insert j' S' hj' ih =>
            rw [Finset.prod_insert hj']
            have h1 := intervalProb1D_mem_Icc (L := L) (l := l) hq
              (relCoord1D L q (x j') (c j'))
            have h2 : 0 ≤ ∏ j ∈ S', intervalProb1D L q l (relCoord1D L q (x j) (c j)) :=
              Finset.prod_nonneg fun j _ => (intervalProb1D_mem_Icc hq _).1
            exact (mul_le_of_le_one_left h2 h1.2).trans ih
        exact hle1 _
      have hy_other : ∀ j ∈ Finset.univ.erase j₀, y j = x j := by
        intro j hj
        have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
        rcases hstep with h | h
        · rw [h, Pi.add_apply, Pi.single_eq_of_ne hne, add_zero]
        · rw [h, Pi.add_apply, Pi.single_eq_of_ne hne, add_zero]
      have hPx_fac : P_c c x =
          intervalProb1D L q l (relCoord1D L q (x j₀) (c j₀)) * P_perp :=
        (Finset.mul_prod_erase Finset.univ
          (fun j => intervalProb1D L q l (relCoord1D L q (x j) (c j)))
          (Finset.mem_univ j₀)).symm
      have hPy_fac : P_c c y =
          intervalProb1D L q l (relCoord1D L q (y j₀) (c j₀)) * P_perp := by
        have h1 := (Finset.mul_prod_erase Finset.univ
          (fun j => intervalProb1D L q l (relCoord1D L q (y j) (c j)))
          (Finset.mem_univ j₀)).symm
        have h2 : (∏ j ∈ Finset.univ.erase j₀,
            intervalProb1D L q l (relCoord1D L q (y j) (c j))) = P_perp :=
          Finset.prod_congr rfl fun j hj => by rw [hy_other j hj]
        exact h1.trans (by rw [h2])
      have h1d_diff : |intervalProb1D L q l (relCoord1D L q (y j₀) (c j₀)) -
          intervalProb1D L q l (relCoord1D L q (x j₀) (c j₀))| ≤
          (C₁ / (q : ℝ)) *
            ((intervalProb1D L q l (relCoord1D L q (x j₀) (c j₀))) ^ (2 / 3 : ℝ) +
              1 / (q : ℝ) ^ 2) := by
        have hbd := intervalProb1D_diff_bounds hl h8lq hlL (relCoord1D L q (x j₀) (c j₀))
        have hst := intervalProb1D_relCoord_step hl h8lq h4qL (x j₀) (c j₀)
        rcases hstep with h | h
        · have hyj : y j₀ = x j₀ + 1 := by rw [h, Pi.add_apply, Pi.single_eq_same]
          rw [hyj, hst.1]
          refine hbd.2.1.trans (mul_le_mul_of_nonneg_right ?_
            (add_nonneg (Real.rpow_nonneg (intervalProb1D_mem_Icc hq _).1 _) (by positivity)))
          refine div_le_div_of_nonneg_right ?_ hq_pos.le
          dsimp only [C₁]; norm_num
        · have hyj : y j₀ = x j₀ - 1 := by
            have hx_eq : x j₀ = y j₀ + 1 := by rw [h, Pi.add_apply, Pi.single_eq_same]
            rw [hx_eq]; abel
          rw [hyj, hst.2]
          exact hbd.2.2.1
      have hP_rpow : P_perp ≤ P_perp ^ (2 / 3 : ℝ) := by
        rcases hP_mem.1.eq_or_lt with h0 | hpos
        · rw [← h0, Real.zero_rpow (by norm_num)]
        · have h1 := Real.rpow_le_rpow_of_exponent_ge hpos hP_mem.2 (by norm_num : (2 / 3 : ℝ) ≤ 1)
          rwa [Real.rpow_one] at h1
      have hPc_le_φ : P_c c x ≤ φ x ^ 2 := by
        rw [hφ_sq x]
        exact Finset.single_le_sum (fun c' _ => hPc_nn c' x) hc_out
      have hPc_rpow : (P_c c x) ^ (2 / 3 : ℝ) ≤ φ x ^ (4 / 3 : ℝ) := by
        calc
          (P_c c x) ^ (2 / 3 : ℝ) ≤ (φ x ^ (2 : ℕ)) ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow (hPc_nn c x) hPc_le_φ (by norm_num)
          _ = φ x ^ (4 / 3 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (extProfile_nonneg π x)]
            norm_num; rfl
      rw [hPy_fac, hPx_fac, ← sub_mul, abs_mul, abs_of_nonneg hP_mem.1]
      calc
        |intervalProb1D L q l (relCoord1D L q (y j₀) (c j₀)) -
            intervalProb1D L q l (relCoord1D L q (x j₀) (c j₀))| * P_perp
          ≤ ((C₁ / (q : ℝ)) *
              ((intervalProb1D L q l (relCoord1D L q (x j₀) (c j₀))) ^ (2 / 3 : ℝ) +
                1 / (q : ℝ) ^ 2)) * P_perp :=
            mul_le_mul_of_nonneg_right h1d_diff hP_mem.1
        _ = (C₁ / (q : ℝ)) *
              ((intervalProb1D L q l (relCoord1D L q (x j₀) (c j₀))) ^ (2 / 3 : ℝ) * P_perp +
                (1 / (q : ℝ) ^ 2) * P_perp) := by ring
        _ ≤ (C₁ / (q : ℝ)) *
              ((intervalProb1D L q l (relCoord1D L q (x j₀) (c j₀))) ^ (2 / 3 : ℝ) *
                  P_perp ^ (2 / 3 : ℝ) +
                1 / (q : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
            · exact mul_le_mul_of_nonneg_left hP_rpow
                (Real.rpow_nonneg (intervalProb1D_mem_Icc hq _).1 _)
            · exact mul_le_of_le_one_right (by positivity) hP_mem.2
        _ = (C₁ / (q : ℝ)) * ((P_c c x) ^ (2 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) := by
            rw [← Real.mul_rpow (intervalProb1D_mem_Icc hq _).1 hP_mem.1, ← hPx_fac]
        _ ≤ (C₁ / (q : ℝ)) * (φ x ^ (4 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add hPc_rpow le_rfl) (by positivity)
    rw [hdiff_sum]
    calc
      |∑ c ∈ S_act, (P_c c y - P_c c x)|
        ≤ ∑ c ∈ S_act, |P_c c y - P_c c x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c ∈ S_act, (C₁ / (q : ℝ)) * (φ x ^ (4 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) :=
          Finset.sum_le_sum hper_c
      _ = (S_act.card : ℝ) * ((C₁ / (q : ℝ)) * (φ x ^ (4 / 3 : ℝ) + 1 / (q : ℝ) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (6 : ℝ) ^ d.toNat * ((C₁ / (q : ℝ)) * (φ x ^ (4 / 3 : ℝ) + 1 / (q : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hcard_act
            (mul_nonneg (div_nonneg (by dsimp only [C₁]; positivity) hq_pos.le)
              (add_nonneg (Real.rpow_nonneg (extProfile_nonneg π x) _) (by positivity)))
      _ = (C_eq47 / (q : ℝ)) * (φ x ^ (4 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) := by
          dsimp only [C_eq47]; ring
  -- Regularity of the square root will follow from the first-difference estimate.
  -- 3. Axis second-difference bound `≤ C_d2 / q^2`
  have hd2 : ∀ z : Sites d L, ∀ a : Fin d.toNat,
      |φ (z + (Pi.single a 1 : Sites d L)) ^ 2 +
        φ (z - (Pi.single a 1 : Sites d L)) ^ 2 -
        2 * φ z ^ 2| ≤ C_d2 / (q : ℝ) ^ 2 := by
    intro z a
    let zp := z + (Pi.single a 1 : Sites d L)
    let zm := z - (Pi.single a 1 : Sites d L)
    let S_act3 : Finset (Sites d L) :=
      (Fintype.piFinset fun j : Fin d.toNat =>
        activeCorners1D L q (z j) ∪ activeCorners1D L q (zp j) ∪ activeCorners1D L q (zm j)) ∩
      (corners d L q \ S_O)
    have hcard3 : (S_act3.card : ℝ) ≤ (9 : ℝ) ^ d.toNat := by
      have hnat : S_act3.card ≤ 9 ^ d.toNat := by
        refine (Finset.card_le_card Finset.inter_subset_left).trans ?_
        rw [Fintype.card_piFinset]
        calc
          ∏ j : Fin d.toNat,
              (activeCorners1D L q (z j) ∪ activeCorners1D L q (zp j) ∪
                activeCorners1D L q (zm j)).card
            ≤ ∏ _j : Fin d.toNat, 9 := Finset.prod_le_prod fun j _ =>
                (Finset.card_union_le _ _).trans
                  (Nat.add_le_add (Finset.card_union_le _ _) le_rfl |>.trans
                    (by have := hact_card z j; have := hact_card zp j; have := hact_card zm j; omega))
          _ = 9 ^ d.toNat := by simp
      exact_mod_cast hnat
    have hd2_sum : φ zp ^ 2 + φ zm ^ 2 - 2 * φ z ^ 2 =
        ∑ c ∈ S_act3, (P_c c zp + P_c c zm - 2 * P_c c z) := by
      rw [hφ_sq zp, hφ_sq zm, hφ_sq z, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      symm
      refine Finset.sum_subset Finset.inter_subset_right fun c hc hc_not => ?_
      have hc_cor : c ∈ corners d L q := (Finset.mem_sdiff.mp hc).1
      have hnot_pi : c ∉ Fintype.piFinset fun j =>
          activeCorners1D L q (z j) ∪ activeCorners1D L q (zp j) ∪ activeCorners1D L q (zm j) :=
        fun hpi => hc_not (Finset.mem_inter.mpr ⟨hpi, hc⟩)
      rw [Fintype.mem_piFinset] at hnot_pi
      push Not at hnot_pi
      obtain ⟨j₁, hj₁⟩ := hnot_pi
      have hz0 : intervalProb1D L q l (relCoord1D L q (z j₁) (c j₁)) = 0 := by
        by_contra hne
        exact hj₁ (Finset.mem_union_left _ (Finset.mem_union_left _
          (mem_activeCorners1D_of_intervalProb_ne_zero hqL_dvd hl h8lq h4qL
            ((Finset.mem_filter.mp hc_cor).2 j₁) hne)))
      have hzp0 : intervalProb1D L q l (relCoord1D L q (zp j₁) (c j₁)) = 0 := by
        by_contra hne
        exact hj₁ (Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_activeCorners1D_of_intervalProb_ne_zero hqL_dvd hl h8lq h4qL
            ((Finset.mem_filter.mp hc_cor).2 j₁) hne)))
      have hzm0 : intervalProb1D L q l (relCoord1D L q (zm j₁) (c j₁)) = 0 := by
        by_contra hne
        exact hj₁ (Finset.mem_union_right _
          (mem_activeCorners1D_of_intervalProb_ne_zero hqL_dvd hl h8lq h4qL
            ((Finset.mem_filter.mp hc_cor).2 j₁) hne))
      dsimp only [P_c]
      rw [Finset.prod_eq_zero (Finset.mem_univ j₁) hzp0,
        Finset.prod_eq_zero (Finset.mem_univ j₁) hzm0,
        Finset.prod_eq_zero (Finset.mem_univ j₁) hz0]
      ring
    have hper3 : ∀ c ∈ S_act3, |P_c c zp + P_c c zm - 2 * P_c c z| ≤ 120 / (q : ℝ) ^ 2 := by
      intro c _
      let P_perp : ℝ := ∏ j ∈ Finset.univ.erase a,
        intervalProb1D L q l (relCoord1D L q (z j) (c j))
      have hP_mem : P_perp ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨Finset.prod_nonneg fun j _ => (intervalProb1D_mem_Icc hq _).1, ?_⟩
        dsimp only [P_perp]
        have hle1 : ∀ S : Finset (Fin d.toNat),
            (∏ j ∈ S, intervalProb1D L q l (relCoord1D L q (z j) (c j))) ≤ 1 := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | @insert j' S' hj' ih =>
            rw [Finset.prod_insert hj']
            have h1 := intervalProb1D_mem_Icc (L := L) (l := l) hq
              (relCoord1D L q (z j') (c j'))
            have h2 : 0 ≤ ∏ j ∈ S', intervalProb1D L q l (relCoord1D L q (z j) (c j)) :=
              Finset.prod_nonneg fun j _ => (intervalProb1D_mem_Icc hq _).1
            exact (mul_le_of_le_one_left h2 h1.2).trans ih
        exact hle1 _
      have hPz : P_c c z = intervalProb1D L q l (relCoord1D L q (z a) (c a)) * P_perp :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)).symm
      have hPzp : P_c c zp = intervalProb1D L q l (relCoord1D L q (z a + 1) (c a)) * P_perp := by
        have h1 := (Finset.mul_prod_erase Finset.univ
          (fun j => intervalProb1D L q l (relCoord1D L q (zp j) (c j)))
          (Finset.mem_univ a)).symm
        have h2 : zp a = z a + 1 := by simp [zp]
        have h3 : (∏ j ∈ Finset.univ.erase a,
            intervalProb1D L q l (relCoord1D L q (zp j) (c j))) = P_perp :=
          Finset.prod_congr rfl fun j hj => by
            simp [zp, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
        dsimp only [P_c]; rw [h1, h2, h3]
      have hPzm : P_c c zm = intervalProb1D L q l (relCoord1D L q (z a - 1) (c a)) * P_perp := by
        have h1 := (Finset.mul_prod_erase Finset.univ
          (fun j => intervalProb1D L q l (relCoord1D L q (zm j) (c j)))
          (Finset.mem_univ a)).symm
        have h2 : zm a = z a - 1 := by simp [zm]
        have h3 : (∏ j ∈ Finset.univ.erase a,
            intervalProb1D L q l (relCoord1D L q (zm j) (c j))) = P_perp :=
          Finset.prod_congr rfl fun j hj => by
            simp [zm, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
        dsimp only [P_c]; rw [h1, h2, h3]
      have hst := intervalProb1D_relCoord_step hl h8lq h4qL (z a) (c a)
      have hbd := (intervalProb1D_diff_bounds hl h8lq hlL (relCoord1D L q (z a) (c a))).2.2.2
      rw [hPzp, hPzm, hPz, hst.1, hst.2]
      have hfac : intervalProb1D L q l (relCoord1D L q (z a) (c a) + 1) * P_perp +
          intervalProb1D L q l (relCoord1D L q (z a) (c a) - 1) * P_perp -
          2 * (intervalProb1D L q l (relCoord1D L q (z a) (c a)) * P_perp) =
          (intervalProb1D L q l (relCoord1D L q (z a) (c a) + 1) +
            intervalProb1D L q l (relCoord1D L q (z a) (c a) - 1) -
            2 * intervalProb1D L q l (relCoord1D L q (z a) (c a))) * P_perp := by ring
      rw [hfac, abs_mul, abs_of_nonneg hP_mem.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) hP_mem.2).trans hbd
    rw [hd2_sum]
    calc
      |∑ c ∈ S_act3, (P_c c zp + P_c c zm - 2 * P_c c z)|
        ≤ ∑ c ∈ S_act3, |P_c c zp + P_c c zm - 2 * P_c c z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c ∈ S_act3, 120 / (q : ℝ) ^ 2 := Finset.sum_le_sum hper3
      _ = (S_act3.card : ℝ) * (120 / (q : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (9 : ℝ) ^ d.toNat * (120 / (q : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard3 (by positivity)
      _ = C_d2 / (q : ℝ) ^ 2 := by dsimp only [C_d2]; ring
  -- 4. Discrete Laplacian bound `≤ (d.toNat * C_d2) / q^2` by summing `hd2` over `a : Fin d.toNat`
  obtain ⟨hφ_lip,hlap⟩ := profile_regular_of_sq (by omega : 3 ≤ L) hq π
    (show 0 ≤ C_eq47 by dsimp only [C_eq47,C₁]; positivity) heq47 hd2
  refine ⟨fun x y hadj => (heq47 x y hadj).trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hq_pos.le)
        (add_nonneg (Real.rpow_nonneg (extProfile_nonneg π x) _) (by positivity))),
    fun x y hadj => (hφ_lip x y hadj).trans
      (div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hq_pos.le),
    fun z a => (hd2 z a).trans
      (div_le_div_of_nonneg_right
        ((le_add_of_nonneg_left (by dsimp only [C_d2]; positivity)).trans (le_max_right _ _))
        (by positivity)),
    fun x => (hlap x).trans
      (div_le_div_of_nonneg_right
        ((le_add_of_nonneg_right (by dsimp only [C_d2]; positivity)).trans (le_max_right _ _))
        (by positivity))⟩

end SnappedRandomSurface

end Outside
end WeakExchange
