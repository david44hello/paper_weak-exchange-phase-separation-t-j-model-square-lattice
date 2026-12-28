-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Defs
public import HubbardFerro.Excess.Lemma22
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Lightweight Utility Module: Lemma 2.1 and Lemma 6.1

Exports:
- `shift_volume_subadditive_lower_bound` & `lemma_2_1` (Lemma 2.1, lattice surface Fourier lower bound)
- `weyl_cube_dirichlet_eigenvalue_sum_bound` (Lemma 6.1, cube Weyl sum remainder)
- Monotonicity and subadditivity of `surfacePhi`.
-/

@[expose] public section

noncomputable section

namespace HubbardSurface.Utility

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface
open HubbardTexture (TorMom Mom)
open scoped BigOperators InnerProductSpace ENNReal

/-! ### Basic properties of `φ_μ(m) = min(m, μ^{-1/2} m^{1 - 1/d})` -/

lemma surfacePhi_nonneg (d : Dim) {μ m : ℝ} (hμ : 0 ≤ μ) (hm : 0 ≤ m) :
    0 ≤ surfacePhi d μ m := by
  unfold surfacePhi
  exact le_min hm (mul_nonneg (Real.rpow_nonneg hμ _) (Real.rpow_nonneg hm _))

lemma surfacePhi_le_self (d : Dim) (μ m : ℝ) : surfacePhi d μ m ≤ m :=
  min_le_left _ _

lemma surfacePhi_mono (d : Dim) {μ : ℝ} (hμ : 0 < μ) {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hle : m₁ ≤ m₂) :
    surfacePhi d μ m₁ ≤ surfacePhi d μ m₂ := by
  unfold surfacePhi
  have hexp : 0 ≤ 1 - 1 / d.toReal := by cases d <;> norm_num [Dim.toReal]
  exact min_le_min hle (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm₁ hle hexp)
    (Real.rpow_nonneg hμ.le _))

private lemma surfacePhi_div_anti (d : Dim) {μ : ℝ} (hμ : 0 < μ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    surfacePhi d μ y / y ≤ surfacePhi d μ x / x := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  unfold surfacePhi
  rw [div_eq_mul_inv (min _ _) y, div_eq_mul_inv (min _ _) x,
    min_mul_of_nonneg _ _ (inv_nonneg.mpr hy.le),
    min_mul_of_nonneg _ _ (inv_nonneg.mpr hx.le), mul_inv_cancel₀ hy.ne', mul_inv_cancel₀ hx.ne']
  refine min_le_min le_rfl ?_
  have hrew : ∀ t : ℝ, 0 < t →
      μ ^ (-(1 : ℝ) / 2) * t ^ (1 - 1 / d.toReal) * t⁻¹ =
        μ ^ (-(1 : ℝ) / 2) * t ^ (-(1 : ℝ) / d.toReal) := fun t ht => by
    rw [mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add ht]
    congr 2; ring
  rw [hrew y hy, hrew x hx]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hμ.le _)
  rw [show -(1 : ℝ) / d.toReal = -((1 : ℝ) / d.toReal) by ring,
    Real.rpow_neg hy.le, Real.rpow_neg hx.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx _)
    (Real.rpow_le_rpow hx.le hxy (by cases d <;> norm_num [Dim.toReal]))

lemma surfacePhi_subadditive (d : Dim) {μ m₁ m₂ : ℝ} (hμ : 0 < μ) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) :
    surfacePhi d μ (m₁ + m₂) ≤ surfacePhi d μ m₁ + surfacePhi d μ m₂ := by
  by_cases h1 : m₁ = 0
  · subst h1
    simp only [zero_add, surfacePhi]
    rw [Real.zero_rpow (by cases d <;> norm_num [Dim.toReal]), mul_zero, min_self, zero_add]
  by_cases h2 : m₂ = 0
  · subst h2
    simp only [add_zero, surfacePhi]
    rw [Real.zero_rpow (by cases d <;> norm_num [Dim.toReal]), mul_zero, min_self, add_zero]
  have hm1 : 0 < m₁ := lt_of_le_of_ne hm₁ (Ne.symm h1)
  have hm2 : 0 < m₂ := lt_of_le_of_ne hm₂ (Ne.symm h2)
  have hsum : 0 < m₁ + m₂ := by linarith
  have hr1 := surfacePhi_div_anti d hμ hm1 (by linarith : m₁ ≤ m₁ + m₂)
  have hr2 := surfacePhi_div_anti d hμ hm2 (by linarith : m₂ ≤ m₁ + m₂)
  have h1' : surfacePhi d μ (m₁ + m₂) / (m₁ + m₂) * m₁ ≤ surfacePhi d μ m₁ := by
    have := mul_le_mul_of_nonneg_right hr1 hm1.le
    rwa [div_mul_cancel₀ _ hm1.ne'] at this
  have h2' : surfacePhi d μ (m₁ + m₂) / (m₁ + m₂) * m₂ ≤ surfacePhi d μ m₂ := by
    have := mul_le_mul_of_nonneg_right hr2 hm2.le
    rwa [div_mul_cancel₀ _ hm2.ne'] at this
  have hcomb : surfacePhi d μ (m₁ + m₂) =
      surfacePhi d μ (m₁ + m₂) / (m₁ + m₂) * m₁ + surfacePhi d μ (m₁ + m₂) / (m₁ + m₂) * m₂ := by
    rw [← mul_add, div_mul_cancel₀ _ hsum.ne']
  linarith

lemma surfacePhi_sum_le {ι : Type*} (d : Dim) {μ : ℝ} (hμ : 0 < μ) (s : Finset ι)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    surfacePhi d μ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, surfacePhi d μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, surfacePhi]
    rw [Real.zero_rpow (by cases d <;> norm_num [Dim.toReal]), mul_zero, min_self]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (surfacePhi_subadditive d hμ hfa hfs).trans
      (add_le_add le_rfl (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-! ### Lemma 2.1 (Hook E5, part 1): Lattice surface counting and Fourier lower bound -/

/-- The lattice cube `B_r = {z ∈ ℤ^d : |z|_∞ ≤ r}`. -/
def latCube (d r : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d => Finset.Icc (-(r : ℤ)) (r : ℤ)

lemma card_latCube (d r : ℕ) : (latCube d r).card = (2 * r + 1) ^ d := by
  unfold latCube
  rw [Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Int.card_Icc]
  omega

/-- Shift volume `V_Ω(z) = #{x ∈ Ω : x + z ∉ Ω}`. -/
def shiftVol {d : ℕ} (Ω : Finset (Fin d → ℤ)) (z : Fin d → ℤ) : ℕ :=
  (Ω.filter fun x => x + z ∉ Ω).card

lemma shiftVol_add_le {d : ℕ} (Ω : Finset (Fin d → ℤ)) (z₁ z₂ : Fin d → ℤ) :
    shiftVol Ω (z₁ + z₂) ≤ shiftVol Ω z₁ + shiftVol Ω z₂ := by
  classical
  have hsub : (Ω.filter fun x => x + (z₁ + z₂) ∉ Ω) ⊆
      (Ω.filter fun x => x + z₁ ∉ Ω) ∪
        ((Ω.filter fun y => y + z₂ ∉ Ω).image fun y => y - z₁) := by
    intro x hx
    simp only [Finset.mem_filter] at hx
    rw [Finset.mem_union]
    by_cases h1 : x + z₁ ∉ Ω
    · exact Or.inl (Finset.mem_filter.mpr ⟨hx.1, h1⟩)
    · push_neg at h1
      refine Or.inr (Finset.mem_image.mpr ⟨x + z₁, Finset.mem_filter.mpr ⟨h1, ?_⟩, add_sub_cancel_right x z₁⟩)
      rw [add_assoc]
      exact hx.2
  calc shiftVol Ω (z₁ + z₂)
      ≤ ((Ω.filter fun x => x + z₁ ∉ Ω) ∪
          ((Ω.filter fun y => y + z₂ ∉ Ω).image fun y => y - z₁)).card := Finset.card_le_card hsub
    _ ≤ (Ω.filter fun x => x + z₁ ∉ Ω).card +
          ((Ω.filter fun y => y + z₂ ∉ Ω).image fun y => y - z₁).card := Finset.card_union_le _ _
    _ ≤ shiftVol Ω z₁ + shiftVol Ω z₂ := add_le_add le_rfl Finset.card_image_le

lemma shiftVol_finset_sum_le {d : ℕ} (Ω : Finset (Fin d → ℤ)) (m : ℕ) (z : Fin m → Fin d → ℤ) :
    shiftVol Ω (∑ i : Fin m, z i) ≤ ∑ i : Fin m, shiftVol Ω (z i) := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, shiftVol, add_zero]
    have : (Ω.filter fun x => x ∉ Ω) = ∅ := Finset.filter_eq_empty_iff.mpr fun x hx h => h hx
    simp [this]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    exact (shiftVol_add_le Ω _ _).trans (add_le_add (ih _) le_rfl)

lemma sum_shiftVol_ge_half {d r : ℕ} (Ω : Finset (Fin d → ℤ))
    (hBr : 2 * Ω.card ≤ (latCube d r).card) :
    (latCube d r).card * Ω.card ≤ 2 * ∑ z ∈ latCube d r, shiftVol Ω z := by
  classical
  have hcomp : ∀ z : Fin d → ℤ, shiftVol Ω z + (Ω.filter fun x => x + z ∈ Ω).card = Ω.card := fun z => by
    unfold shiftVol
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not (fun x => x + z ∈ Ω)
  have hsum_add : (∑ z ∈ latCube d r, shiftVol Ω z) +
      (∑ z ∈ latCube d r, (Ω.filter fun x => x + z ∈ Ω).card) = (latCube d r).card * Ω.card := by
    rw [← Finset.sum_add_distrib]
    simp_rw [hcomp]
    simp
  have hhit : ∑ z ∈ latCube d r, (Ω.filter fun x => x + z ∈ Ω).card ≤ Ω.card * Ω.card := by
    have hswap : ∑ z ∈ latCube d r, (Ω.filter fun x => x + z ∈ Ω).card =
        ∑ x ∈ Ω, ((latCube d r).filter fun z => x + z ∈ Ω).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hle : ∀ x ∈ Ω, ((latCube d r).filter fun z => x + z ∈ Ω).card ≤ Ω.card := fun x _ => by
      have hinj : Set.InjOn (fun z => x + z) (((latCube d r).filter fun z => x + z ∈ Ω) : Set _) :=
        fun _ _ _ _ h => add_left_cancel h
      rw [← Finset.card_image_of_injOn hinj]
      refine Finset.card_le_card fun y hy => ?_
      rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
      exact (Finset.mem_filter.mp hz).2
    calc ∑ x ∈ Ω, ((latCube d r).filter fun z => x + z ∈ Ω).card
        ≤ ∑ _x ∈ Ω, Ω.card := Finset.sum_le_sum hle
      _ = Ω.card * Ω.card := by simp
  nlinarith

/-- **Hook E5 (part 1 — pure lattice-counting core of Lemma 2.1):**
For every finite `Ω ⊆ ℤ^d` and every integer `s ≥ 1`, the average of `V_Ω(z) = #{x ∈ Ω : x + z ∉ Ω}`
over the cube `B_s = [-s, s]^d ∩ ℤ^d` is at least `(1 / (8 * 6^d)) min(|Ω|, s |Ω|^{1 - 1/d})`. -/
theorem shift_volume_subadditive_lower_bound (d : Dim) (Ω : Finset (Fin d.toNat → ℤ))
    (s : ℕ) (hs : 1 ≤ s) :
    (1 / (8 * (6 : ℝ) ^ d.toNat)) *
        min (Ω.card : ℝ) ((s : ℝ) * (Ω.card : ℝ) ^ (1 - 1 / d.toReal)) ≤
      ((latCube d.toNat s).card : ℝ)⁻¹ * ∑ z ∈ latCube d.toNat s, (shiftVol Ω z : ℝ) := by
  classical
  have hBs_pos : (0 : ℝ) < ((latCube d.toNat s).card : ℝ) := by
    rw [card_latCube]; positivity
  by_cases hΩ : Ω.card = 0
  · rw [hΩ, Nat.cast_zero, Real.zero_rpow (by cases d <;> norm_num [Dim.toReal]), mul_zero,
      min_self, mul_zero]
    positivity
  have hΩ_pos : 1 ≤ Ω.card := Nat.pos_of_ne_zero hΩ
  have hΩ_rpos : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast hΩ_pos
  let r : ℕ := Nat.ceil ((Ω.card : ℝ) ^ ((1 : ℝ) / d.toReal))
  have hr_ge_rpow : (Ω.card : ℝ) ^ ((1 : ℝ) / d.toReal) ≤ (r : ℝ) := Nat.le_ceil _
  have hr_pos : 1 ≤ r := by
    have h1 : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hΩ_rpos _) hr_ge_rpow
    exact_mod_cast h1
  have hr_le_two : (r : ℝ) ≤ 2 * (Ω.card : ℝ) ^ ((1 : ℝ) / d.toReal) := by
    have hge1 : (1 : ℝ) ≤ (Ω.card : ℝ) ^ ((1 : ℝ) / d.toReal) :=
      Real.one_le_rpow (by exact_mod_cast hΩ_pos) (by cases d <;> norm_num [Dim.toReal])
    have hlt := Nat.ceil_lt_add_one (Real.rpow_nonneg hΩ_rpos.le ((1 : ℝ) / d.toReal))
    linarith
  have hBr_ge : ∀ r' : ℕ, r ≤ r' → 2 * Ω.card ≤ (latCube d.toNat r').card := by
    intro r' hr'
    rw [card_latCube]
    have hpow : (Ω.card : ℝ) ≤ (r' : ℝ) ^ d.toNat := by
      have h1 : (Ω.card : ℝ) ^ ((1 : ℝ) / d.toReal) ≤ (r' : ℝ) :=
        hr_ge_rpow.trans (by exact_mod_cast hr')
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hΩ_rpos.le _) h1
        (by cases d <;> norm_num [Dim.toReal] : (0 : ℝ) ≤ d.toReal)
      rw [← Real.rpow_mul hΩ_rpos.le] at h2
      have hexp : (1 : ℝ) / d.toReal * d.toReal = 1 := by cases d <;> norm_num [Dim.toReal]
      have hnat : (d.toNat : ℝ) = d.toReal := by cases d <;> rfl
      rw [hexp, Real.rpow_one, ← hnat, Real.rpow_natCast] at h2
      exact h2
    have hpow_nat : Ω.card ≤ r' ^ d.toNat := by exact_mod_cast hpow
    have h2d : 2 * r' ^ d.toNat ≤ (2 * r' + 1) ^ d.toNat := by
      have h2le : 2 ≤ 2 ^ d.toNat := by cases d <;> norm_num [Dim.toNat]
      calc 2 * r' ^ d.toNat ≤ 2 ^ d.toNat * r' ^ d.toNat := Nat.mul_le_mul_right _ h2le
        _ = (2 * r') ^ d.toNat := (Nat.mul_pow 2 r' d.toNat).symm
        _ ≤ (2 * r' + 1) ^ d.toNat := Nat.pow_le_pow_left (by omega) _
    omega
  by_cases hsr : r ≤ s
  · have hhalf := sum_shiftVol_ge_half Ω (hBr_ge s hsr)
    have hhalf_r : (1 / 2 : ℝ) * (Ω.card : ℝ) ≤
        ((latCube d.toNat s).card : ℝ)⁻¹ * ∑ z ∈ latCube d.toNat s, (shiftVol Ω z : ℝ) := by
      rw [inv_mul_eq_div, le_div_iff₀ hBs_pos]
      have hnat : ((latCube d.toNat s).card : ℝ) * (Ω.card : ℝ) ≤
          2 * ∑ z ∈ latCube d.toNat s, (shiftVol Ω z : ℝ) := by exact_mod_cast hhalf
      linarith
    have hc_le : 1 / (8 * (6 : ℝ) ^ d.toNat) ≤ 1 / 2 := by
      cases d <;> norm_num [Dim.toNat]
    calc (1 / (8 * (6 : ℝ) ^ d.toNat)) * min (Ω.card : ℝ) ((s : ℝ) * (Ω.card : ℝ) ^ (1 - 1 / d.toReal))
        ≤ (1 / (8 * (6 : ℝ) ^ d.toNat)) * (Ω.card : ℝ) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ ≤ (1 / 2 : ℝ) * (Ω.card : ℝ) := mul_le_mul_of_nonneg_right hc_le hΩ_rpos.le
      _ ≤ _ := hhalf_r
  · push_neg at hsr
    let m : ℕ := (r + s - 1) / s
    have hm_pos : 1 ≤ m := by
      dsimp only [m]
      have : s ≤ r + s - 1 := by omega
      exact Nat.div_pos this (by omega)
    have hms_ge : r ≤ m * s := by
      dsimp only [m]
      have hmod := Nat.div_add_mod (r + s - 1) s
      have hlt := Nat.mod_lt (r + s - 1) (by omega : 0 < s)
      rw [mul_comm] at hmod
      omega
    have hm_le : (m : ℝ) ≤ 2 * (r : ℝ) / (s : ℝ) := by
      have hs_rpos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
      rw [le_div_iff₀ hs_rpos]
      have h1 : m * s ≤ r + s - 1 := by
        dsimp only [m]; rw [mul_comm]; exact Nat.mul_div_le _ _
      have h2 : m * s ≤ 2 * r := by omega
      exact_mod_cast h2
    let step : (Fin d.toNat → ℤ) → Fin m → (Fin d.toNat → ℤ) :=
      fun z i j => (((i.1 + 1 : ℕ) : ℤ) * z j) / (m : ℤ) - ((i.1 : ℕ) : ℤ) * z j / (m : ℤ)
    have hstep_sum : ∀ z : Fin d.toNat → ℤ, ∑ i : Fin m, step z i = z := fun z => by
      funext j
      rw [Finset.sum_apply]
      have htele : ∑ i ∈ Finset.range m,
          ((((i + 1 : ℕ) : ℤ) * z j) / (m : ℤ) - ((i : ℕ) : ℤ) * z j / (m : ℤ)) =
          ((m : ℤ) * z j) / (m : ℤ) - ((0 : ℕ) : ℤ) * z j / (m : ℤ) :=
        Finset.sum_range_sub (fun i => ((i : ℕ) : ℤ) * z j / (m : ℤ)) m
      rw [← Fin.sum_univ_eq_sum_range] at htele
      have hm_ne : (m : ℤ) ≠ 0 := by omega
      rw [htele, Int.mul_ediv_cancel_left _ hm_ne]
      simp
    have hstep_mem : ∀ z ∈ latCube d.toNat r, ∀ i : Fin m, step z i ∈ latCube d.toNat s := by
      intro z hz i
      rw [latCube, Fintype.mem_piFinset] at hz ⊢
      intro j
      have hzj := Finset.mem_Icc.mp (hz j)
      have hms_z : (r : ℤ) ≤ (m : ℤ) * (s : ℤ) := by exact_mod_cast hms_ge
      have hlo : -(s : ℤ) * (m : ℤ) ≤ z j := by nlinarith
      have hhi : z j ≤ (s : ℤ) * (m : ℤ) := by nlinarith
      have hm_zpos : (0 : ℤ) < (m : ℤ) := by omega
      have h1 : (((i.1 + 1 : ℕ) : ℤ) * z j) = ((i.1 : ℕ) : ℤ) * z j + z j := by push_cast; ring
      have hup : (((i.1 + 1 : ℕ) : ℤ) * z j) / (m : ℤ) ≤ ((i.1 : ℕ) : ℤ) * z j / (m : ℤ) + (s : ℤ) := by
        rw [h1]
        calc (((i.1 : ℕ) : ℤ) * z j + z j) / (m : ℤ)
            ≤ (((i.1 : ℕ) : ℤ) * z j + (s : ℤ) * (m : ℤ)) / (m : ℤ) :=
              Int.ediv_le_ediv hm_zpos (by linarith)
          _ = ((i.1 : ℕ) : ℤ) * z j / (m : ℤ) + (s : ℤ) :=
              Int.add_mul_ediv_right _ _ hm_zpos.ne'
      have hdn : ((i.1 : ℕ) : ℤ) * z j / (m : ℤ) - (s : ℤ) ≤ (((i.1 + 1 : ℕ) : ℤ) * z j) / (m : ℤ) := by
        rw [h1]
        calc ((i.1 : ℕ) : ℤ) * z j / (m : ℤ) - (s : ℤ)
            = ((i.1 : ℕ) : ℤ) * z j / (m : ℤ) + (-(s : ℤ)) := by ring
          _ = (((i.1 : ℕ) : ℤ) * z j + (-(s : ℤ)) * (m : ℤ)) / (m : ℤ) :=
              (Int.add_mul_ediv_right _ _ hm_zpos.ne').symm
          _ ≤ (((i.1 : ℕ) : ℤ) * z j + z j) / (m : ℤ) :=
              Int.ediv_le_ediv hm_zpos (by linarith)
      exact Finset.mem_Icc.mpr ⟨by dsimp only [step]; linarith, by dsimp only [step]; linarith⟩
    have hfiber : ∀ (i : Fin m) (w : Fin d.toNat → ℤ),
        ((latCube d.toNat r).filter fun z => step z i = w).card ≤ (2 * m) ^ d.toNat := by
      intro i w
      let box := Fintype.piFinset fun j : Fin d.toNat =>
        Finset.Icc (w j * (m : ℤ) - (m : ℤ) + 1) (w j * (m : ℤ) + (m : ℤ) - 1)
      have hsub : ((latCube d.toNat r).filter fun z => step z i = w) ⊆ box := by
        intro z hz
        have heq := congrFun (Finset.mem_filter.mp hz).2
        rw [Fintype.mem_piFinset]
        intro j
        have hj : (((i.1 + 1 : ℕ) : ℤ) * z j) / (m : ℤ) - ((i.1 : ℕ) : ℤ) * z j / (m : ℤ) = w j := heq j
        have hm_zpos : (0 : ℤ) < (m : ℤ) := by omega
        set a1 : ℤ := ((i.1 + 1 : ℕ) : ℤ) * z j
        set a0 : ℤ := ((i.1 : ℕ) : ℤ) * z j
        have h1eq := Int.emod_add_mul_ediv a1 (m : ℤ)
        have h1nn := Int.emod_nonneg a1 hm_zpos.ne'
        have h1lt := Int.emod_lt_of_pos a1 hm_zpos
        have h0eq := Int.emod_add_mul_ediv a0 (m : ℤ)
        have h0nn := Int.emod_nonneg a0 hm_zpos.ne'
        have h0lt := Int.emod_lt_of_pos a0 hm_zpos
        have hdiff : a1 - a0 = z j := by dsimp only [a1, a0]; push_cast; ring
        have hqdiff : a1 / (m : ℤ) - a0 / (m : ℤ) = w j := hj
        exact Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩
      refine (Finset.card_le_card hsub).trans ?_
      rw [Fintype.card_piFinset]
      calc ∏ j : Fin d.toNat, (Finset.Icc (w j * (m : ℤ) - (m : ℤ) + 1) (w j * (m : ℤ) + (m : ℤ) - 1)).card
          ≤ ∏ _j : Fin d.toNat, (2 * m) := by
            refine Finset.prod_le_prod' fun j _ => ?_
            rw [Int.card_Icc]; omega
        _ = (2 * m) ^ d.toNat := by simp
    have hstep_bound : ∑ z ∈ latCube d.toNat r, shiftVol Ω z ≤
        m * (2 * m) ^ d.toNat * ∑ w ∈ latCube d.toNat s, shiftVol Ω w := by
      calc ∑ z ∈ latCube d.toNat r, shiftVol Ω z
          ≤ ∑ z ∈ latCube d.toNat r, ∑ i : Fin m, shiftVol Ω (step z i) := by
            refine Finset.sum_le_sum fun z _ => ?_
            simpa [hstep_sum z] using shiftVol_finset_sum_le Ω m (step z)
        _ = ∑ i : Fin m, ∑ z ∈ latCube d.toNat r, shiftVol Ω (step z i) := Finset.sum_comm
        _ ≤ ∑ _i : Fin m, (2 * m) ^ d.toNat * ∑ w ∈ latCube d.toNat s, shiftVol Ω w := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hfib : ∑ z ∈ latCube d.toNat r, shiftVol Ω (step z i) =
                ∑ w ∈ latCube d.toNat s,
                  ((latCube d.toNat r).filter fun z => step z i = w).card * shiftVol Ω w := by
              rw [← Finset.sum_fiberwise_of_maps_to (fun z hz => hstep_mem z hz i)]
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2]]
              simp
            rw [hfib, Finset.mul_sum]
            exact Finset.sum_le_sum fun w _ => Nat.mul_le_mul_right _ (hfiber i w)
        _ = m * ((2 * m) ^ d.toNat * ∑ w ∈ latCube d.toNat s, shiftVol Ω w) := by simp
        _ = m * (2 * m) ^ d.toNat * ∑ w ∈ latCube d.toNat s, shiftVol Ω w := by ring
    have hhalf := sum_shiftVol_ge_half Ω (hBr_ge r le_rfl)
    have hBr_pos : (0 : ℝ) < ((latCube d.toNat r).card : ℝ) := by rw [card_latCube]; positivity
    have hratio6 : ((2 * m : ℕ) : ℝ) ^ d.toNat * ((latCube d.toNat s).card : ℝ) /
        ((latCube d.toNat r).card : ℝ) ≤ (6 : ℝ) ^ d.toNat := by
      rw [card_latCube, card_latCube, div_le_iff₀ (by positivity)]
      push_cast
      rw [← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      have h1 : 2 * (m : ℝ) * (2 * (s : ℝ) + 1) ≤ 12 * (r : ℝ) := by
        have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        have h2s : 2 * (s : ℝ) + 1 ≤ 3 * (s : ℝ) := by linarith
        have hms_le : (m : ℝ) * (s : ℝ) ≤ 2 * (r : ℝ) := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < (s : ℝ))).mp hm_le
          linarith
        nlinarith
      linarith
    have hmean : (Ω.card : ℝ) ≤ 2 * (m : ℝ) * (6 : ℝ) ^ d.toNat *
        (((latCube d.toNat s).card : ℝ)⁻¹ * ∑ w ∈ latCube d.toNat s, (shiftVol Ω w : ℝ)) := by
      have hstep_r : (∑ z ∈ latCube d.toNat r, (shiftVol Ω z : ℝ)) ≤
          (m : ℝ) * ((2 * m : ℕ) : ℝ) ^ d.toNat * ∑ w ∈ latCube d.toNat s, (shiftVol Ω w : ℝ) := by
        exact_mod_cast hstep_bound
      have hhalf_r : ((latCube d.toNat r).card : ℝ) * (Ω.card : ℝ) ≤
          2 * ∑ z ∈ latCube d.toNat r, (shiftVol Ω z : ℝ) := by exact_mod_cast hhalf
      have hsum_nn : 0 ≤ ∑ w ∈ latCube d.toNat s, (shiftVol Ω w : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hdiv : (Ω.card : ℝ) ≤ 2 * (m : ℝ) *
          (((2 * m : ℕ) : ℝ) ^ d.toNat * ((latCube d.toNat s).card : ℝ) / ((latCube d.toNat r).card : ℝ)) *
          (((latCube d.toNat s).card : ℝ)⁻¹ * ∑ w ∈ latCube d.toNat s, (shiftVol Ω w : ℝ)) := by
        have heq : 2 * (m : ℝ) *
            (((2 * m : ℕ) : ℝ) ^ d.toNat * ((latCube d.toNat s).card : ℝ) / ((latCube d.toNat r).card : ℝ)) *
            (((latCube d.toNat s).card : ℝ)⁻¹ * ∑ w ∈ latCube d.toNat s, (shiftVol Ω w : ℝ)) =
            (2 * ((m : ℝ) * ((2 * m : ℕ) : ℝ) ^ d.toNat * ∑ w ∈ latCube d.toNat s, (shiftVol Ω w : ℝ))) /
              ((latCube d.toNat r).card : ℝ) := by
          field_simp [hBs_pos.ne', hBr_pos.ne']
        rw [heq, le_div_iff₀ hBr_pos]
        nlinarith
      exact hdiv.trans (by
        have hmnn : 0 ≤ 2 * (m : ℝ) := by positivity
        have havg_nn : 0 ≤ ((latCube d.toNat s).card : ℝ)⁻¹ * ∑ w ∈ latCube d.toNat s, (shiftVol Ω w : ℝ) :=
          mul_nonneg (inv_nonneg.mpr hBs_pos.le) hsum_nn
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio6 hmnn) havg_nn)
    have hm_bound : (m : ℝ) ≤ 4 * (Ω.card : ℝ) ^ ((1 : ℝ) / d.toReal) / (s : ℝ) := by
      have hs_rpos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
      calc (m : ℝ) ≤ 2 * (r : ℝ) / (s : ℝ) := hm_le
        _ ≤ 2 * (2 * (Ω.card : ℝ) ^ ((1 : ℝ) / d.toReal)) / (s : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hs_rpos.le
        _ = 4 * (Ω.card : ℝ) ^ ((1 : ℝ) / d.toReal) / (s : ℝ) := by ring
    have hfinal : (1 / (8 * (6 : ℝ) ^ d.toNat)) * ((s : ℝ) * (Ω.card : ℝ) ^ (1 - 1 / d.toReal)) ≤
        ((latCube d.toNat s).card : ℝ)⁻¹ * ∑ w ∈ latCube d.toNat s, (shiftVol Ω w : ℝ) := by
      have hs_rpos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
      have havg_nn : 0 ≤ ((latCube d.toNat s).card : ℝ)⁻¹ * ∑ w ∈ latCube d.toNat s, (shiftVol Ω w : ℝ) :=
        mul_nonneg (inv_nonneg.mpr hBs_pos.le) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      have h1 : (Ω.card : ℝ) ≤ 8 * (6 : ℝ) ^ d.toNat * ((Ω.card : ℝ) ^ ((1 : ℝ) / d.toReal) / (s : ℝ)) *
          (((latCube d.toNat s).card : ℝ)⁻¹ * ∑ w ∈ latCube d.toNat s, (shiftVol Ω w : ℝ)) := by
        calc (Ω.card : ℝ) ≤ 2 * (m : ℝ) * (6 : ℝ) ^ d.toNat *
              (((latCube d.toNat s).card : ℝ)⁻¹ * ∑ w ∈ latCube d.toNat s, (shiftVol Ω w : ℝ)) := hmean
          _ ≤ 2 * (4 * (Ω.card : ℝ) ^ ((1 : ℝ) / d.toReal) / (s : ℝ)) * (6 : ℝ) ^ d.toNat *
              (((latCube d.toNat s).card : ℝ)⁻¹ * ∑ w ∈ latCube d.toNat s, (shiftVol Ω w : ℝ)) := by
              gcongr
          _ = 8 * (6 : ℝ) ^ d.toNat * ((Ω.card : ℝ) ^ ((1 : ℝ) / d.toReal) / (s : ℝ)) *
              (((latCube d.toNat s).card : ℝ)⁻¹ * ∑ w ∈ latCube d.toNat s, (shiftVol Ω w : ℝ)) := by ring
      have hsplit : (Ω.card : ℝ) = (Ω.card : ℝ) ^ ((1 : ℝ) / d.toReal) * (Ω.card : ℝ) ^ (1 - 1 / d.toReal) := by
        rw [← Real.rpow_add hΩ_rpos]; ring_nf; exact (Real.rpow_one _).symm
      have hpow_pos : (0 : ℝ) < (Ω.card : ℝ) ^ ((1 : ℝ) / d.toReal) := Real.rpow_pos_of_pos hΩ_rpos _
      conv_lhs at h1 => rw [hsplit]
      have h2 : (s : ℝ) * (Ω.card : ℝ) ^ (1 - 1 / d.toReal) ≤
          8 * (6 : ℝ) ^ d.toNat *
            (((latCube d.toNat s).card : ℝ)⁻¹ * ∑ w ∈ latCube d.toNat s, (shiftVol Ω w : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left h1 hs_rpos.le
        have hleft : (s : ℝ) * ((Ω.card : ℝ) ^ ((1 : ℝ) / d.toReal) * (Ω.card : ℝ) ^ (1 - 1 / d.toReal)) =
            (Ω.card : ℝ) ^ ((1 : ℝ) / d.toReal) * ((s : ℝ) * (Ω.card : ℝ) ^ (1 - 1 / d.toReal)) := by ring
        have hright : (s : ℝ) * (8 * (6 : ℝ) ^ d.toNat * ((Ω.card : ℝ) ^ ((1 : ℝ) / d.toReal) / (s : ℝ)) *
            (((latCube d.toNat s).card : ℝ)⁻¹ * ∑ w ∈ latCube d.toNat s, (shiftVol Ω w : ℝ))) =
            (Ω.card : ℝ) ^ ((1 : ℝ) / d.toReal) * (8 * (6 : ℝ) ^ d.toNat *
              (((latCube d.toNat s).card : ℝ)⁻¹ * ∑ w ∈ latCube d.toNat s, (shiftVol Ω w : ℝ))) := by
          have hs_cancel : (s : ℝ) * ((Ω.card : ℝ) ^ ((1 : ℝ) / d.toReal) / (s : ℝ)) =
              (Ω.card : ℝ) ^ ((1 : ℝ) / d.toReal) := mul_div_cancel₀ _ hs_rpos.ne'
          calc (s : ℝ) * (8 * (6 : ℝ) ^ d.toNat * ((Ω.card : ℝ) ^ ((1 : ℝ) / d.toReal) / (s : ℝ)) *
                (((latCube d.toNat s).card : ℝ)⁻¹ * ∑ w ∈ latCube d.toNat s, (shiftVol Ω w : ℝ)))
              = ((s : ℝ) * ((Ω.card : ℝ) ^ ((1 : ℝ) / d.toReal) / (s : ℝ))) *
                (8 * (6 : ℝ) ^ d.toNat *
                  (((latCube d.toNat s).card : ℝ)⁻¹ * ∑ w ∈ latCube d.toNat s, (shiftVol Ω w : ℝ))) := by ring
            _ = _ := by rw [hs_cancel]
        rw [hleft, hright] at hmul
        exact le_of_mul_le_mul_left hmul hpow_pos
      have hcpos : (0 : ℝ) < 8 * (6 : ℝ) ^ d.toNat := by positivity
      rw [one_div, inv_mul_le_iff₀ hcpos]
      exact h2
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans hfinal

private lemma torMom_vol_eq {d : ℕ} :
    (volume : Measure (TorMom d)) =
      Measure.pi (fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  change Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle)) = _
  rw [hvol]

private lemma mFourier_ortho {d : ℕ} (x y : Fin d → ℤ) :
    (∫ t : TorMom d,
      (UnitAddTorus.mFourier x t : ℂ) * UnitAddTorus.mFourier (-y) t) =
      if x = y then (1 : ℂ) else 0 := by
  have h := (orthonormal_iff_ite.mp
    (UnitAddTorus.orthonormal_mFourier (d := Fin d))) y x
  simp only [ContinuousMap.inner_toLp, ← UnitAddTorus.mFourier_neg] at h
  rw [torMom_vol_eq]
  refine Eq.trans h ?_
  by_cases hxy : x = y
  · subst y; simp
  · simp [hxy, Ne.symm hxy]

/-- Finite-support Parseval identity for a shifted lattice function `u(x + z) - u(x)`. -/
lemma parseval_shift_sq {d : ℕ} (Ω : Finset (Fin d → ℤ)) (u : (Fin d → ℤ) → ℝ)
    (hu : ∀ x ∉ Ω, u x = 0) (z : Fin d → ℤ) :
    ∫ K : TorMom d,
        ‖(UnitAddTorus.mFourier z K : ℂ) - 1‖ ^ 2 *
          ‖∑ x ∈ Ω, UnitAddTorus.mFourier (-x) K * ((u x : ℝ) : ℂ)‖ ^ 2 =
      ∑ x ∈ Ω ∪ Ω.image (· - z), (u (x + z) - u x) ^ 2 := by
  classical
  let S : Finset (Fin d → ℤ) := Ω ∪ Ω.image (· - z)
  let c : (Fin d → ℤ) → ℝ := fun x => u (x + z) - u x
  have hdiff_hat : ∀ K : TorMom d,
      ((UnitAddTorus.mFourier z K : ℂ) - 1) *
          (∑ x ∈ Ω, UnitAddTorus.mFourier (-x) K * ((u x : ℝ) : ℂ)) =
        ∑ x ∈ S, UnitAddTorus.mFourier (-x) K * ((c x : ℝ) : ℂ) := by
    intro K
    have hshift : (UnitAddTorus.mFourier z K : ℂ) *
        (∑ x ∈ Ω, UnitAddTorus.mFourier (-x) K * ((u x : ℝ) : ℂ)) =
        ∑ x ∈ Ω.image (· - z), UnitAddTorus.mFourier (-x) K * ((u (x + z) : ℝ) : ℂ) := by
      rw [Finset.mul_sum, Finset.sum_image (fun _ _ _ _ h => sub_left_inj.mp h)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [sub_add_cancel, ← mul_assoc]
      congr 1
      have hadd : (UnitAddTorus.mFourier z K : ℂ) * (UnitAddTorus.mFourier (-y) K : ℂ) =
          (UnitAddTorus.mFourier (z + (-y)) K : ℂ) :=
        (UnitAddTorus.mFourier_add (m := z) (n := -y) (x := K)).symm
      rw [hadd]
      congr 2
      abel
    rw [sub_mul, one_mul, hshift]
    have h1 : ∑ x ∈ Ω.image (· - z), UnitAddTorus.mFourier (-x) K * ((u (x + z) : ℝ) : ℂ) =
        ∑ x ∈ S, UnitAddTorus.mFourier (-x) K * ((u (x + z) : ℝ) : ℂ) := by
      refine Finset.sum_subset Finset.subset_union_right fun x _ hnx => ?_
      have hnot : x + z ∉ Ω := fun hm => hnx (Finset.mem_image.mpr ⟨x + z, hm, add_sub_cancel_right x z⟩)
      simp [hu _ hnot]
    have h2 : ∑ x ∈ Ω, UnitAddTorus.mFourier (-x) K * ((u x : ℝ) : ℂ) =
        ∑ x ∈ S, UnitAddTorus.mFourier (-x) K * ((u x : ℝ) : ℂ) := by
      refine Finset.sum_subset Finset.subset_union_left fun x _ hnx => by simp [hu _ hnx]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [c, Complex.ofReal_sub, mul_sub]
  have hnorm_eq : ∀ K : TorMom d,
      ‖(UnitAddTorus.mFourier z K : ℂ) - 1‖ ^ 2 *
          ‖∑ x ∈ Ω, UnitAddTorus.mFourier (-x) K * ((u x : ℝ) : ℂ)‖ ^ 2 =
        (∑ x ∈ S, ∑ y ∈ S,
          ((c x * c y : ℝ) : ℂ) * (UnitAddTorus.mFourier y K * UnitAddTorus.mFourier (-x) K)).re := by
    intro K
    rw [← mul_pow, ← norm_mul, hdiff_hat K, ← Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_re (Complex.normSq _), Complex.normSq_eq_conj_mul_self,
      map_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hconj : starRingEnd ℂ (UnitAddTorus.mFourier (-x) K : ℂ) = (UnitAddTorus.mFourier x K : ℂ) := by
      have := UnitAddTorus.mFourier_neg (n := -x) (x := K)
      simpa [neg_neg] using this.symm
    rw [map_mul, Complex.conj_ofReal, hconj]
    push_cast
    ring
  simp_rw [hnorm_eq]
  have hcont : ∀ x y : Fin d → ℤ,
      Continuous (fun K : TorMom d =>
        ((c x * c y : ℝ) : ℂ) * (UnitAddTorus.mFourier y K * UnitAddTorus.mFourier (-x) K)) :=
    fun x y => continuous_const.mul
      ((UnitAddTorus.mFourier y).continuous.mul (UnitAddTorus.mFourier (-x)).continuous)
  haveI : IsProbabilityMeasure (volume : Measure (TorMom d)) := by
    rw [torMom_vol_eq]; infer_instance
  have hint : ∀ x y : Fin d → ℤ,
      Integrable (fun K : TorMom d =>
        ((c x * c y : ℝ) : ℂ) * (UnitAddTorus.mFourier y K * UnitAddTorus.mFourier (-x) K)) :=
    fun x y => (hcont x y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_sum : Integrable (fun K : TorMom d =>
      ∑ x ∈ S, ∑ y ∈ S,
        ((c x * c y : ℝ) : ℂ) * (UnitAddTorus.mFourier y K * UnitAddTorus.mFourier (-x) K)) :=
    integrable_finset_sum _ fun x _ => integrable_finset_sum _ fun y _ => hint x y
  simp_rw [← Complex.reCLM_apply]
  rw [ContinuousLinearMap.integral_comp_comm _ hint_sum, Complex.reCLM_apply]
  rw [integral_finset_sum _ fun x _ => integrable_finset_sum _ fun y _ => hint x y]
  have hinner : ∀ x ∈ S,
      (∫ K : TorMom d, ∑ y ∈ S,
        ((c x * c y : ℝ) : ℂ) * (UnitAddTorus.mFourier y K * UnitAddTorus.mFourier (-x) K)) =
      ((c x ^ 2 : ℝ) : ℂ) := by
    intro x hx
    rw [integral_finset_sum _ fun y _ => hint x y]
    have hterm : ∀ y ∈ S,
        (∫ K : TorMom d,
          ((c x * c y : ℝ) : ℂ) * (UnitAddTorus.mFourier y K * UnitAddTorus.mFourier (-x) K)) =
        if y = x then ((c x ^ 2 : ℝ) : ℂ) else 0 := by
      intro y _
      rw [integral_const_mul, mFourier_ortho y x]
      split_ifs with hy
      · subst hy; push_cast; ring
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S x, if_pos hx]
  rw [Finset.sum_congr rfl hinner, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- **Lemma 2.1 (`lem:surface`):** For finite `Ω ⊆ ℤ^d`, unit-norm `u : ℤ^d → ℝ^k` supported on `Ω`,
and `0 < μ ≤ 1`, `∫ min(|K|^2 / μ, 1) |û(K)|^2 dK ≥ c φ_μ(|Ω|)` with `c > 0` depending only on `d`. -/
theorem lemma_2_1_uniform (d : Dim) :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (μ : ℝ), 0 < μ → μ ≤ 1 →
      ∀ (Ω : Finset (Fin d.toNat → ℤ)) (u : (Fin d.toNat → ℤ) → Fin k → ℝ),
        (∀ x ∈ Ω, ∑ a : Fin k, (u x a) ^ 2 = 1) →
        (∀ x ∉ Ω, ∀ a : Fin k, u x a = 0) →
        c * surfacePhi d μ (Ω.card : ℝ) ≤
          ∫ K : TorMom d.toNat,
            min (torMomNormSq K / μ) 1 *
              ∑ a : Fin k, ‖∑ x ∈ Ω, UnitAddTorus.mFourier (-x) K * ((u x a : ℝ) : ℂ)‖ ^ 2 := by
  classical
  refine ⟨1 / (32 * (1 + 4 * d.toReal) * (6 : ℝ) ^ d.toNat), by cases d <;> norm_num [Dim.toReal, Dim.toNat],
    fun k μ hμ hμ1 Ω u hu_unit hu_zero => ?_⟩
  let s : ℕ := Nat.ceil (μ ^ (-(1 : ℝ) / 2))
  have hs_ge_rpow : μ ^ (-(1 : ℝ) / 2) ≤ (s : ℝ) := Nat.le_ceil _
  have hs_ge1 : (1 : ℝ) ≤ μ ^ (-(1 : ℝ) / 2) := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hμ.le]
    exact one_le_inv₀ (Real.rpow_pos_of_pos hμ _) |>.mpr (Real.rpow_le_one hμ.le hμ1 (by norm_num))
  have hs_pos : 1 ≤ s := by
    have : (1 : ℝ) ≤ (s : ℝ) := hs_ge1.trans hs_ge_rpow
    exact_mod_cast this
  have hs_le_two : (s : ℝ) ≤ 2 * μ ^ (-(1 : ℝ) / 2) := by
    have hlt : (s : ℝ) < μ ^ (-(1 : ℝ) / 2) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg hμ.le (-(1 : ℝ) / 2))
    linarith
  haveI : IsProbabilityMeasure (volume : Measure (TorMom d.toNat)) := by
    rw [torMom_vol_eq]; infer_instance
  have hRHS_int : Integrable (fun K : TorMom d.toNat =>
      min (torMomNormSq K / μ) 1 *
        ∑ a : Fin k, ‖∑ x ∈ Ω, UnitAddTorus.mFourier (-x) K * ((u x a : ℝ) : ℂ)‖ ^ 2) := by
    have hcont : Continuous (fun K : TorMom d.toNat =>
        min (torMomNormSq K / μ) 1 *
          ∑ a : Fin k, ‖∑ x ∈ Ω, UnitAddTorus.mFourier (-x) K * ((u x a : ℝ) : ℂ)‖ ^ 2) := by
      refine Continuous.mul ?_ ?_
      · refine Continuous.min (Continuous.div_const ?_ _) continuous_const
        unfold torMomNormSq
        exact continuous_finsetSum _ fun j _ =>
          (continuous_const.mul ((continuous_apply j).dist continuous_const)).pow 2
      · exact continuous_finsetSum _ fun a _ =>
          (continuous_finsetSum _ fun x _ =>
            (UnitAddTorus.mFourier (-x)).continuous.mul continuous_const).norm.pow 2
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hz_bound : ∀ z ∈ latCube d.toNat s,
      (shiftVol Ω z : ℝ) ≤
        4 * (1 + 4 * d.toReal) *
          ∫ K : TorMom d.toNat,
            min (torMomNormSq K / μ) 1 *
              ∑ a : Fin k, ‖∑ x ∈ Ω, UnitAddTorus.mFourier (-x) K * ((u x a : ℝ) : ℂ)‖ ^ 2 := by
    intro z hz
    have hznorm : μ * ∑ j : Fin d.toNat, ((z j : ℤ) : ℝ) ^ 2 ≤ 4 * d.toReal := by
      rw [latCube, Fintype.mem_piFinset] at hz
      have hcoord : ∀ j : Fin d.toNat, ((z j : ℤ) : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 := fun j => by
        have hmem := Finset.mem_Icc.mp (hz j)
        have hlo : -(s : ℝ) ≤ ((z j : ℤ) : ℝ) := by exact_mod_cast hmem.1
        have hhi : ((z j : ℤ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hmem.2
        have habs : |((z j : ℤ) : ℝ)| ≤ (s : ℝ) := abs_le.mpr ⟨hlo, hhi⟩
        nlinarith [sq_abs ((z j : ℤ) : ℝ)]
      have hsum : ∑ j : Fin d.toNat, ((z j : ℤ) : ℝ) ^ 2 ≤ d.toReal * (s : ℝ) ^ 2 := by
        calc ∑ j : Fin d.toNat, ((z j : ℤ) : ℝ) ^ 2
            ≤ ∑ _j : Fin d.toNat, (s : ℝ) ^ 2 := Finset.sum_le_sum fun j _ => hcoord j
          _ = (d.toNat : ℝ) * (s : ℝ) ^ 2 := by simp
          _ = d.toReal * (s : ℝ) ^ 2 := by cases d <;> rfl
      have hssq : μ * (s : ℝ) ^ 2 ≤ 4 := by
        have h1 : (s : ℝ) ^ 2 ≤ (2 * μ ^ (-(1 : ℝ) / 2)) ^ 2 := by
          have : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
          nlinarith
        have h2 : μ * (2 * μ ^ (-(1 : ℝ) / 2)) ^ 2 = 4 := by
          rw [mul_pow, ← Real.rpow_natCast (μ ^ _), ← Real.rpow_mul hμ.le]
          norm_num
          rw [Real.rpow_neg_one]
          field_simp [hμ.ne']
        nlinarith
      calc μ * ∑ j : Fin d.toNat, ((z j : ℤ) : ℝ) ^ 2
          ≤ μ * (d.toReal * (s : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsum hμ.le
        _ = d.toReal * (μ * (s : ℝ) ^ 2) := by ring
        _ ≤ d.toReal * 4 := mul_le_mul_of_nonneg_left hssq (by cases d <;> norm_num [Dim.toReal])
        _ = 4 * d.toReal := by ring
    have hV_le_sum : (shiftVol Ω z : ℝ) ≤
        ∑ a : Fin k, ∑ x ∈ Ω ∪ Ω.image (· - z), (u (x + z) a - u x a) ^ 2 := by
      rw [Finset.sum_comm]
      have hsub : (Ω.filter fun x => x + z ∉ Ω) ⊆ Ω ∪ Ω.image (· - z) :=
        (Finset.filter_subset _ _).trans Finset.subset_union_left
      calc (shiftVol Ω z : ℝ)
          = ∑ _x ∈ Ω.filter fun x => x + z ∉ Ω, (1 : ℝ) := by simp [shiftVol]
        _ = ∑ x ∈ Ω.filter fun x => x + z ∉ Ω, ∑ a : Fin k, (u (x + z) a - u x a) ^ 2 := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hmem := Finset.mem_filter.mp hx
            have h1 : ∀ a : Fin k, (u (x + z) a - u x a) ^ 2 = (u x a) ^ 2 := fun a => by
              rw [hu_zero (x + z) hmem.2 a]; ring
            simp_rw [h1]
            exact (hu_unit x hmem.1).symm
        _ ≤ ∑ x ∈ Ω ∪ Ω.image (· - z), ∑ a : Fin k, (u (x + z) a - u x a) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hparseval : ∑ a : Fin k, ∑ x ∈ Ω ∪ Ω.image (· - z), (u (x + z) a - u x a) ^ 2 =
        ∫ K : TorMom d.toNat,
          ‖(UnitAddTorus.mFourier z K : ℂ) - 1‖ ^ 2 *
            ∑ a : Fin k, ‖∑ x ∈ Ω, UnitAddTorus.mFourier (-x) K * ((u x a : ℝ) : ℂ)‖ ^ 2 := by
      have hint_a : ∀ a : Fin k, Integrable (fun K : TorMom d.toNat =>
          ‖(UnitAddTorus.mFourier z K : ℂ) - 1‖ ^ 2 *
            ‖∑ x ∈ Ω, UnitAddTorus.mFourier (-x) K * ((u x a : ℝ) : ℂ)‖ ^ 2) := fun a => by
        refine (Continuous.mul ?_ ?_).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        · exact ((UnitAddTorus.mFourier z).continuous.sub continuous_const).norm.pow 2
        · exact (continuous_finsetSum _ fun x _ =>
            (UnitAddTorus.mFourier (-x)).continuous.mul continuous_const).norm.pow 2
      rw [Finset.sum_congr rfl fun a _ =>
        (parseval_shift_sq Ω (fun x => u x a) (fun x hx => hu_zero x hx a) z).symm]
      rw [← integral_finset_sum _ fun a _ => hint_a a]
      refine integral_congr_ae (Filter.Eventually.of_forall fun K => ?_)
      exact (Finset.mul_sum Finset.univ _ _).symm
    rw [hparseval] at hV_le_sum
    refine hV_le_sum.trans ?_
    rw [← integral_const_mul]
    refine integral_mono ?_ (hRHS_int.const_mul _) fun K => ?_
    · refine (Continuous.mul ?_ ?_).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · exact ((UnitAddTorus.mFourier z).continuous.sub continuous_const).norm.pow 2
      · exact continuous_finsetSum _ fun a _ =>
          (continuous_finsetSum _ fun x _ =>
            (UnitAddTorus.mFourier (-x)).continuous.mul continuous_const).norm.pow 2
    · have hmF := HubbardFerro.Excess.mFourier_sub_one_sq_le K z hμ
      have hmin_nn : 0 ≤ min (torMomNormSq K / μ) 1 :=
        le_min (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hμ.le) zero_le_one
      have hsum_nn : 0 ≤ ∑ a : Fin k, ‖∑ x ∈ Ω, UnitAddTorus.mFourier (-x) K * ((u x a : ℝ) : ℂ)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 : ‖(UnitAddTorus.mFourier z K : ℂ) - 1‖ ^ 2 ≤
          4 * (1 + 4 * d.toReal) * min (torMomNormSq K / μ) 1 :=
        hmF.trans (mul_le_mul_of_nonneg_right (by linarith) hmin_nn)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 hsum_nn
  have hBs_pos : (0 : ℝ) < ((latCube d.toNat s).card : ℝ) := by rw [card_latCube]; positivity
  have havg : ((latCube d.toNat s).card : ℝ)⁻¹ * ∑ z ∈ latCube d.toNat s, (shiftVol Ω z : ℝ) ≤
      4 * (1 + 4 * d.toReal) *
        ∫ K : TorMom d.toNat,
          min (torMomNormSq K / μ) 1 *
            ∑ a : Fin k, ‖∑ x ∈ Ω, UnitAddTorus.mFourier (-x) K * ((u x a : ℝ) : ℂ)‖ ^ 2 := by
    rw [inv_mul_le_iff₀ hBs_pos]
    calc ∑ z ∈ latCube d.toNat s, (shiftVol Ω z : ℝ)
        ≤ ∑ _z ∈ latCube d.toNat s,
            (4 * (1 + 4 * d.toReal) *
              ∫ K : TorMom d.toNat,
                min (torMomNormSq K / μ) 1 *
                  ∑ a : Fin k, ‖∑ x ∈ Ω, UnitAddTorus.mFourier (-x) K * ((u x a : ℝ) : ℂ)‖ ^ 2) :=
          Finset.sum_le_sum hz_bound
      _ = ((latCube d.toNat s).card : ℝ) * _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcount := shift_volume_subadditive_lower_bound d Ω s hs_pos
  have hphi_le : surfacePhi d μ (Ω.card : ℝ) ≤
      min (Ω.card : ℝ) ((s : ℝ) * (Ω.card : ℝ) ^ (1 - 1 / d.toReal)) := by
    unfold surfacePhi
    exact min_le_min le_rfl (mul_le_mul_of_nonneg_right hs_ge_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hcomb := ((mul_le_mul_of_nonneg_left hphi_le (by positivity)).trans hcount).trans havg
  have h4pos : (0 : ℝ) < 4 * (1 + 4 * d.toReal) := by cases d <;> norm_num [Dim.toReal]
  have hrew : 1 / (32 * (1 + 4 * d.toReal) * (6 : ℝ) ^ d.toNat) * surfacePhi d μ (Ω.card : ℝ) =
      (4 * (1 + 4 * d.toReal))⁻¹ * ((1 / (8 * (6 : ℝ) ^ d.toNat)) * surfacePhi d μ (Ω.card : ℝ)) := by
    field_simp [h4pos.ne', (show (6 : ℝ) ^ d.toNat ≠ 0 by positivity)]
    ring
  rw [hrew, inv_mul_le_iff₀ h4pos]
  exact hcomb

/-- Lemma 2.1 at a fixed component count, using the dimension-only constant. -/
theorem lemma_2_1 (d : Dim) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (μ : ℝ), 0 < μ → μ ≤ 1 →
      ∀ (Ω : Finset (Fin d.toNat → ℤ)) (u : (Fin d.toNat → ℤ) → Fin k → ℝ),
        (∀ x ∈ Ω, ∑ a : Fin k, (u x a) ^ 2 = 1) →
        (∀ x ∉ Ω, ∀ a : Fin k, u x a = 0) →
        c * surfacePhi d μ (Ω.card : ℝ) ≤
          ∫ K : TorMom d.toNat,
            min (torMomNormSq K / μ) 1 *
              ∑ a : Fin k, ‖∑ x ∈ Ω, UnitAddTorus.mFourier (-x) K * ((u x a : ℝ) : ℂ)‖ ^ 2 := by
  obtain ⟨c, hc, hbound⟩ := lemma_2_1_uniform d
  exact ⟨c, hc, hbound k⟩

/-! ### Lemma 6.1 (Hook E5, part 2): Cube Weyl eigenvalue sum remainder -/

/-- Positive-integer lattice points `k ∈ {1, 2, ...}^d` with `|k|^2 ≤ r^2`. -/
def posBallPoints (d : ℕ) (r : ℝ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.Icc 1 (Nat.floor r)).filter fun k =>
    ∑ j : Fin d, ((k j : ℕ) : ℝ) ^ 2 ≤ r ^ 2

lemma mem_posBallPoints {d : ℕ} {r : ℝ} (hr : 0 ≤ r) {k : Fin d → ℕ} :
    k ∈ posBallPoints d r ↔ (∀ j : Fin d, 1 ≤ k j) ∧ ∑ j : Fin d, ((k j : ℕ) : ℝ) ^ 2 ≤ r ^ 2 := by
  unfold posBallPoints
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun j => (Finset.mem_Icc.mp (h1 j)).1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => Finset.mem_Icc.mpr ⟨h1 j, Nat.le_floor ?_⟩, h2⟩
    have hsq : ((k j : ℕ) : ℝ) ^ 2 ≤ r ^ 2 :=
      (Finset.single_le_sum (fun i _ => sq_nonneg ((k i : ℕ) : ℝ)) (Finset.mem_univ j)).trans h2
    nlinarith [Nat.cast_nonneg (α := ℝ) (k j)]

private def foldedCell (d : ℕ) (k : Fin d → ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j, (k j : ℝ) - 1 ≤ |x j| ∧ |x j| ≤ (k j : ℝ)}

private lemma foldedCell_vol_le (d : ℕ) (k : Fin d → ℕ) :
    volume (foldedCell d k) ≤ (2 : ℝ≥0∞) ^ d := by
  let T : Fin d → Set ℝ := fun j =>
    Set.Icc ((k j : ℝ) - 1) (k j : ℝ) ∪ Set.Icc (-(k j : ℝ)) (1 - (k j : ℝ))
  have hT : MeasurableSet (Set.pi Set.univ T) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc.union measurableSet_Icc
  have hsub : foldedCell d k ⊆ (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' Set.pi Set.univ T := by
    intro x hx j _
    have hxj := hx j
    by_cases hs : 0 ≤ x j
    · left; simpa [abs_of_nonneg hs] using hxj
    · right
      have hxj' : (k j : ℝ) - 1 ≤ -x.ofLp j ∧ -x.ofLp j ≤ (k j : ℝ) := by
        simpa [abs_of_neg (lt_of_not_ge hs)] using hxj
      change -(k j : ℝ) ≤ x.ofLp j ∧ x.ofLp j ≤ 1 - (k j : ℝ)
      exact ⟨by linarith [hxj'.2], by linarith [hxj'.1]⟩
  calc volume (foldedCell d k)
      ≤ volume ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' Set.pi Set.univ T) := measure_mono hsub
    _ = volume (Set.pi Set.univ T) :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage hT.nullMeasurableSet
    _ = ∏ j : Fin d, volume (T j) := by rw [volume_pi_pi]
    _ ≤ ∏ _j : Fin d, (2 : ℝ≥0∞) := by
        refine Finset.prod_le_prod' fun j _ => ?_
        calc volume (T j)
            ≤ volume (Set.Icc ((k j : ℝ) - 1) (k j : ℝ)) +
                volume (Set.Icc (-(k j : ℝ)) (1 - (k j : ℝ))) := measure_union_le _ _
          _ = 2 := by
              rw [Real.volume_Icc, Real.volume_Icc]
              have h1 : (k j : ℝ) - ((k j : ℝ) - 1) = 1 := by ring
              have h2 : (1 - (k j : ℝ)) - (-(k j : ℝ)) = 1 := by ring
              rw [h1, h2]; norm_num
    _ = (2 : ℝ≥0∞) ^ d := by simp

/-- Volume lower bound for `ν(r) = #(posBallPoints d r)`:
`ν(r) ≥ 2^{-d} |B_1| r^d - C r^{d-1}` for all `r ≥ 0` (via folded unit cells covering `B(0, r - √d)`). -/
lemma posBallPoints_card_ge (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r →
      (2 : ℝ) ^ (-(d.toNat : ℤ)) * unitBallVol d * r ^ d.toNat - C * r ^ (d.toNat - 1) ≤
        ((posBallPoints d.toNat r).card : ℝ) := by
  let v : ℝ := (2 : ℝ) ^ (-(d.toNat : ℤ)) * unitBallVol d
  have hv_pos : 0 < v := by
    have : 0 < unitBallVol d := by cases d <;> unfold unitBallVol <;> positivity
    positivity
  let sd : ℝ := Real.sqrt d.toReal
  have hsd_pos : 0 < sd := Real.sqrt_pos.mpr (by cases d <;> norm_num [Dim.toReal])
  refine ⟨max (v * sd) (v * (d.toNat : ℝ) * sd + 1), by positivity, fun r hr => ?_⟩
  set C : ℝ := max (v * sd) (v * (d.toNat : ℝ) * sd + 1)
  by_cases hsmall : r ≤ sd
  · have hle : v * r ^ d.toNat - C * r ^ (d.toNat - 1) ≤ 0 := by
      have hpow : r ^ d.toNat = r * r ^ (d.toNat - 1) := by
        cases d <;> simp [Dim.toNat, pow_succ, mul_comm]
      rw [hpow]
      have hC1 : v * r ≤ C := by
        have : v * sd ≤ C := le_max_left _ _
        nlinarith
      have hrp : 0 ≤ r ^ (d.toNat - 1) := pow_nonneg hr _
      nlinarith
    exact hle.trans (Nat.cast_nonneg _)
  · push_neg at hsmall
    set ρ : ℝ := r - sd
    have hρ_pos : 0 < ρ := by linarith
    have hcover : Metric.ball (0 : EuclideanSpace ℝ (Fin d.toNat)) ρ ⊆
        ⋃ k ∈ posBallPoints d.toNat r, foldedCell d.toNat k := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      let k : Fin d.toNat → ℕ := fun j => Nat.floor |x j| + 1
      have hk_ge1 : ∀ j, 1 ≤ k j := fun _ => Nat.succ_le_succ (Nat.zero_le _)
      have hk_le : ∀ j, (k j : ℝ) ≤ |x j| + 1 := fun j => by
        dsimp only [k]; push_cast; linarith [Nat.floor_le (abs_nonneg (x j))]
      have hk_ge : ∀ j, |x j| ≤ (k j : ℝ) := fun j => by
        dsimp only [k]; push_cast; exact (Nat.lt_floor_add_one |x j|).le
      have hknorm : ∑ j : Fin d.toNat, ((k j : ℕ) : ℝ) ^ 2 ≤ r ^ 2 := by
        have hxsq : ∑ j : Fin d.toNat, |x j| ^ 2 < ρ ^ 2 := by
          have h1 : ‖x‖ ^ 2 = ∑ j : Fin d.toNat, |x j| ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
          rw [← h1]; nlinarith [norm_nonneg x]
        have h1 : ∑ j : Fin d.toNat, ((k j : ℕ) : ℝ) ^ 2 ≤ ∑ j : Fin d.toNat, (|x j| + 1) ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (hk_le j) 2
        have hcs : (∑ j : Fin d.toNat, |x j| * 1) ^ 2 ≤
            (∑ j : Fin d.toNat, |x j| ^ 2) * (∑ _j : Fin d.toNat, (1 : ℝ) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |x j|) (fun _ => (1 : ℝ))
        have hsum1 : (∑ _j : Fin d.toNat, (1 : ℝ) ^ 2) = d.toReal := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          cases d <;> norm_num [Dim.toNat, Dim.toReal]
        rw [hsum1] at hcs
        have hsd2 : sd ^ 2 = d.toReal := Real.sq_sqrt (by cases d <;> norm_num [Dim.toReal])
        have hdot : ∑ j : Fin d.toNat, |x j| ≤ ρ * sd := by
          have hsq : (∑ j : Fin d.toNat, |x j|) ^ 2 ≤ (ρ * sd) ^ 2 := by
            rw [mul_pow, hsd2]
            calc (∑ j : Fin d.toNat, |x j|) ^ 2
                = (∑ j : Fin d.toNat, |x j| * 1) ^ 2 := by simp
              _ ≤ (∑ j : Fin d.toNat, |x j| ^ 2) * d.toReal := hcs
              _ ≤ ρ ^ 2 * d.toReal :=
                  mul_le_mul_of_nonneg_right hxsq.le (by cases d <;> norm_num [Dim.toReal])
          have hnn : 0 ≤ ∑ j : Fin d.toNat, |x j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          have hprod_nn : 0 ≤ ρ * sd := by positivity
          nlinarith
        have hexp : ∑ j : Fin d.toNat, (|x j| + 1) ^ 2 =
            (∑ j : Fin d.toNat, |x j| ^ 2) + 2 * (∑ j : Fin d.toNat, |x j|) + d.toReal := by
          have h1' : ∀ j : Fin d.toNat, (|x j| + 1) ^ 2 = |x j| ^ 2 + 2 * |x j| + 1 := fun j => by ring
          simp_rw [h1', Finset.sum_add_distrib, ← Finset.mul_sum]
          have hcard : (∑ _j : Fin d.toNat, (1 : ℝ)) = d.toReal := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            cases d <;> norm_num [Dim.toNat, Dim.toReal]
          rw [hcard]
        have hρsd : ρ + sd = r := by dsimp only [ρ]; ring
        have h2 : ∑ j : Fin d.toNat, (|x j| + 1) ^ 2 ≤ (ρ + sd) ^ 2 := by rw [hexp]; nlinarith
        rw [hρsd] at h2
        exact h1.trans h2
      refine Set.mem_biUnion ((mem_posBallPoints hr).mpr ⟨hk_ge1, hknorm⟩) fun j => ⟨?_, hk_ge j⟩
      linarith [hk_le j]
    have hvol_ball : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d.toNat)) ρ) =
        ENNReal.ofReal (unitBallVol d * ρ ^ d.toNat) := by
      cases d with
      | d2 =>
        change volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ) = ENNReal.ofReal (Real.pi * ρ ^ 2)
        rw [EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_mul Real.pi_pos.le,
          ENNReal.ofReal_pow hρ_pos.le, mul_comm]
      | d3 =>
        change volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) ρ) = ENNReal.ofReal (4 * Real.pi / 3 * ρ ^ 3)
        rw [mul_comm (4 : ℝ) Real.pi, EuclideanSpace.volume_ball_fin_three,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hρ_pos.le,
          ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm]
    have hvol_bound : v * ρ ^ d.toNat ≤ ((posBallPoints d.toNat r).card : ℝ) := by
      have h1 : ENNReal.ofReal (unitBallVol d * ρ ^ d.toNat) ≤
          ((posBallPoints d.toNat r).card : ℝ≥0∞) * (2 : ℝ≥0∞) ^ d.toNat := by
        calc ENNReal.ofReal (unitBallVol d * ρ ^ d.toNat)
            = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d.toNat)) ρ) := hvol_ball.symm
          _ ≤ volume (⋃ k ∈ posBallPoints d.toNat r, foldedCell d.toNat k) := measure_mono hcover
          _ ≤ ∑ k ∈ posBallPoints d.toNat r, volume (foldedCell d.toNat k) := measure_biUnion_finset_le _ _
          _ ≤ ∑ _k ∈ posBallPoints d.toNat r, (2 : ℝ≥0∞) ^ d.toNat :=
              Finset.sum_le_sum fun k _ => foldedCell_vol_le d.toNat k
          _ = ((posBallPoints d.toNat r).card : ℝ≥0∞) * (2 : ℝ≥0∞) ^ d.toNat := by simp
      have h2eq : ((posBallPoints d.toNat r).card : ℝ≥0∞) * (2 : ℝ≥0∞) ^ d.toNat =
          ENNReal.ofReal (((posBallPoints d.toNat r).card : ℝ) * (2 : ℝ) ^ d.toNat) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      rw [h2eq] at h1
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
      dsimp only [v]
      rw [zpow_neg, zpow_natCast, mul_assoc, inv_mul_le_iff₀ (by positivity)]
      linarith
    have hdiff : v * r ^ d.toNat - v * ρ ^ d.toNat ≤ C * r ^ (d.toNat - 1) := by
      have hC2 : v * (d.toNat : ℝ) * sd ≤ C := le_trans (by linarith) (le_max_right _ _)
      cases d with
      | d2 =>
        simp only [Dim.toNat, Nat.reduceSub, pow_one, Nat.cast_ofNat] at hC2 ⊢
        have hρ_def : ρ = r - sd := rfl
        rw [hρ_def]
        nlinarith [sq_nonneg sd]
      | d3 =>
        simp only [Dim.toNat, Nat.reduceSub, Nat.cast_ofNat] at hC2 ⊢
        have hρ_def : ρ = r - sd := rfl
        rw [hρ_def]
        have h1 : r ^ 3 - (r - sd) ^ 3 = 3 * sd * r ^ 2 - 3 * sd ^ 2 * r + sd ^ 3 := by ring
        have h2 : -3 * sd ^ 2 * r + sd ^ 3 ≤ 0 := by nlinarith [sq_nonneg sd]
        nlinarith
    linarith

/-- **Hook E5 (part 2) / Lemma 6.1 (`lem:weyl`):**
The sum `σ_h` of the `h` smallest numbers `|k|^2` for `k ∈ {1, 2, ...}^d` satisfies
`π^2 σ_h ≤ K_d h^{1 + 2/d} + C h^{1 + 1/d}` for all `h ≥ 1`. -/
theorem weyl_cube_dirichlet_eigenvalue_sum_bound (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 1 ≤ h →
      Real.pi ^ 2 * weylEigSum d.toNat h ≤
        kinConstK d * (h : ℝ) ^ (1 + 2 / d.toReal) + C * (h : ℝ) ^ (1 + 1 / d.toReal) := by
  classical
  obtain ⟨Cν, hCν_pos, hν⟩ := posBallPoints_card_ge d
  let v : ℝ := (2 : ℝ) ^ (-(d.toNat : ℤ)) * unitBallVol d
  have hv_pos : 0 < v := by
    have : 0 < unitBallVol d := by cases d <;> unfold unitBallVol <;> positivity
    positivity
  have hd_pos : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hnat : (d.toNat : ℝ) = d.toReal := by cases d <;> rfl
  let A : ℝ := (2 * Cν / (d.toReal + 1)) * v ^ (-((d.toReal - 1) / d.toReal))
  have hA_pos : 0 < A := by positivity
  let t₀ : ℝ := max 2 (((d.toReal + 2) / 2) * (1 + A))
  have ht₀_ge2 : 2 ≤ t₀ := le_max_left _ _
  have ht₀_pos : 0 < t₀ := by linarith
  let C_final : ℝ := Real.pi ^ 2 * v ^ (-(2 : ℝ) / d.toReal) * (A * t₀ ^ (d.toNat + 1)) + 1
  refine ⟨C_final, by positivity, fun h hh => ?_⟩
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  let R_big : ℝ := max (2 * Cν / v + 1) ((2 * (h : ℝ) / v) ^ ((1 : ℝ) / d.toReal) + 1)
  have hRbig_pos : 0 < R_big := by positivity
  have hcard_big : h ≤ (posBallPoints d.toNat R_big).card := by
    have h1 := hν R_big hRbig_pos.le
    have hR1 : 2 * Cν / v ≤ R_big := le_trans (by linarith) (le_max_left _ _)
    have hR2 : (2 * (h : ℝ) / v) ^ ((1 : ℝ) / d.toReal) ≤ R_big := le_trans (by linarith) (le_max_right _ _)
    have hpow : R_big ^ d.toNat = R_big * R_big ^ (d.toNat - 1) := by
      cases d <;> simp [Dim.toNat, pow_succ, mul_comm]
    have hCν_le : Cν * R_big ^ (d.toNat - 1) ≤ (1 / 2 : ℝ) * v * R_big ^ d.toNat := by
      rw [hpow]
      have : Cν ≤ (1 / 2 : ℝ) * v * R_big := by
        have := (div_le_iff₀ hv_pos).mp hR1
        linarith
      nlinarith [pow_nonneg hRbig_pos.le (d.toNat - 1)]
    have hvR_ge : 2 * (h : ℝ) ≤ v * R_big ^ d.toNat := by
      have h2 := Real.rpow_le_rpow (by positivity) hR2 hd_pos.le
      rw [← Real.rpow_mul (by positivity)] at h2
      have hexp : (1 : ℝ) / d.toReal * d.toReal = 1 := by field_simp [hd_pos.ne']
      rw [hexp, Real.rpow_one, ← hnat, Real.rpow_natCast, div_le_iff₀ hv_pos] at h2
      linarith
    have h1' : v * R_big ^ d.toNat - Cν * R_big ^ (d.toNat - 1) ≤ ((posBallPoints d.toNat R_big).card : ℝ) := by
      simpa only [v] using h1
    have : (h : ℝ) ≤ ((posBallPoints d.toNat R_big).card : ℝ) := by linarith
    exact_mod_cast this
  let normSq : (Fin d.toNat → ℕ) → ℕ := fun k => ∑ j : Fin d.toNat, (k j) ^ 2
  let cands : Finset (Finset (Fin d.toNat → ℕ)) := (posBallPoints d.toNat R_big).powersetCard h
  have hcands_ne : cands.Nonempty := Finset.powersetCard_nonempty.mpr hcard_big
  obtain ⟨S, hS_mem, hS_min⟩ := cands.exists_min_image (fun T => ∑ k ∈ T, normSq k) hcands_ne
  obtain ⟨hS_sub, hS_card⟩ := Finset.mem_powersetCard.mp hS_mem
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hS_ge1 : ∀ k ∈ S, ∀ j : Fin d.toNat, 1 ≤ k j := fun k hk =>
    ((mem_posBallPoints hRbig_pos.le).mp (hS_sub hk)).1
  obtain ⟨k_max, hk_max_mem, hk_max⟩ := S.exists_max_image normSq hS_ne
  let r_h : ℝ := Real.sqrt (normSq k_max : ℝ)
  have hk_max_pos : 1 ≤ normSq k_max := by
    have h0 : 1 ≤ k_max ⟨0, by cases d <;> decide⟩ := hS_ge1 k_max hk_max_mem _
    have hle := Finset.single_le_sum (fun j _ => Nat.zero_le (k_max j ^ 2))
      (Finset.mem_univ (⟨0, by cases d <;> decide⟩ : Fin d.toNat))
    dsimp only [normSq]
    nlinarith
  have hrh_pos : 0 < r_h := Real.sqrt_pos.mpr (by exact_mod_cast hk_max_pos)
  have hrh_sq : r_h ^ 2 = (normSq k_max : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hrh_le_Rbig : r_h ≤ R_big := by
    have h1 := ((mem_posBallPoints hRbig_pos.le).mp (hS_sub hk_max_mem)).2
    have h2 : (normSq k_max : ℝ) = ∑ j : Fin d.toNat, ((k_max j : ℕ) : ℝ) ^ 2 := by
      simp [normSq]
    rw [← h2, ← hrh_sq] at h1
    nlinarith
  have hsub_ball : ∀ t : ℝ, 0 ≤ t → t < r_h → posBallPoints d.toNat t ⊆ S := by
    intro t ht hlt k hk
    by_contra hkS
    have hk_ge1 := ((mem_posBallPoints ht).mp hk).1
    have hk_norm : (normSq k : ℝ) ≤ t ^ 2 := by
      simpa [normSq] using ((mem_posBallPoints ht).mp hk).2
    have hk_lt_max : normSq k < normSq k_max := by
      have : (normSq k : ℝ) < (normSq k_max : ℝ) := by
        rw [← hrh_sq]; nlinarith
      exact_mod_cast this
    have hk_big : k ∈ posBallPoints d.toNat R_big := (mem_posBallPoints hRbig_pos.le).mpr
      ⟨hk_ge1, by simpa [normSq] using hk_norm.trans (by nlinarith : t ^ 2 ≤ R_big ^ 2)⟩
    let S' : Finset (Fin d.toNat → ℕ) := insert k (S.erase k_max)
    have hk_not_er : k ∉ S.erase k_max := fun hm => hkS (Finset.mem_of_mem_erase hm)
    have hS'_mem : S' ∈ cands := Finset.mem_powersetCard.mpr ⟨by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hk_big
      · exact hS_sub (Finset.mem_of_mem_erase hx'), by
      rw [Finset.card_insert_of_notMem hk_not_er, Finset.card_erase_of_mem hk_max_mem]; omega⟩
    have hle := hS_min S' hS'_mem
    have hsum_S' : ∑ x ∈ S', normSq x + normSq k_max = ∑ x ∈ S, normSq x + normSq k := by
      rw [Finset.sum_insert hk_not_er]
      have := Finset.add_sum_erase S normSq hk_max_mem
      omega
    omega
  -- Integrate `2 t (v t^d - Cν t^{d-1}) ≤ 2 t #(S ∩ B_t)` over `[0, r_h]`
  have hint_step :
      (2 * v / (d.toReal + 2)) * r_h ^ (d.toNat + 2) - (2 * Cν / (d.toReal + 1)) * r_h ^ (d.toNat + 1) ≤
        r_h ^ 2 * (h : ℝ) - ∑ k ∈ S, (normSq k : ℝ) := by
    have hLHS :
        ∫ t in (0 : ℝ)..r_h, (2 * v * t ^ (d.toNat + 1) - 2 * Cν * t ^ d.toNat) =
          (2 * v / (d.toReal + 2)) * r_h ^ (d.toNat + 2) -
            (2 * Cν / (d.toReal + 1)) * r_h ^ (d.toNat + 1) := by
      have hi1 : IntervalIntegrable (fun t : ℝ => 2 * v * t ^ (d.toNat + 1)) volume 0 r_h :=
        (continuous_const.mul (continuous_pow (d.toNat + 1))).intervalIntegrable 0 r_h
      have hi2 : IntervalIntegrable (fun t : ℝ => 2 * Cν * t ^ d.toNat) volume 0 r_h :=
        (continuous_const.mul (continuous_pow d.toNat)).intervalIntegrable 0 r_h
      rw [intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow, integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
      rw [← hnat]
      push_cast
      ring
    have hint_k : ∀ k ∈ S, IntervalIntegrable
        (fun t : ℝ => if (normSq k : ℝ) ≤ t ^ 2 then 2 * t else 0) volume 0 r_h := fun k _ => by
      have hmeas : Measurable (fun t : ℝ => if (normSq k : ℝ) ≤ t ^ 2 then 2 * t else 0) :=
        Measurable.ite (measurableSet_le measurable_const (measurable_id.pow_const 2))
          (measurable_const.mul measurable_id) measurable_const
      refine (IntervalIntegrable.mono_fun'
        (g := fun _ => 2 * r_h) intervalIntegrable_const hmeas.aestronglyMeasurable ?_)
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le hrh_pos.le] at ht
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
      · rw [norm_zero]; linarith
    have hRHS :
        ∫ t in (0 : ℝ)..r_h, (∑ k ∈ S, if (normSq k : ℝ) ≤ t ^ 2 then 2 * t else 0) =
          r_h ^ 2 * (h : ℝ) - ∑ k ∈ S, (normSq k : ℝ) := by
      rw [intervalIntegral.integral_finset_sum hint_k]
      have hterm : ∀ k ∈ S,
          (∫ t in (0 : ℝ)..r_h, if (normSq k : ℝ) ≤ t ^ 2 then 2 * t else 0) =
            r_h ^ 2 - (normSq k : ℝ) := by
        intro k hk
        let a : ℝ := Real.sqrt (normSq k : ℝ)
        have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
        have ha_le : a ≤ r_h := Real.sqrt_le_sqrt (by exact_mod_cast hk_max k hk)
        have ha_sq : a ^ 2 = (normSq k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
        have ha_mem : a ∈ Set.uIcc (0 : ℝ) r_h := Set.mem_uIcc.mpr (Or.inl ⟨ha_nn, ha_le⟩)
        have hsplit := (intervalIntegral.integral_add_adjacent_intervals
          ((hint_k k hk).mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc ha_mem))
          ((hint_k k hk).mono_set (Set.uIcc_subset_uIcc ha_mem Set.right_mem_uIcc))).symm
        rw [hsplit]
        have h1 : (∫ t in (0 : ℝ)..a, if (normSq k : ℝ) ≤ t ^ 2 then 2 * t else 0) = 0 := by
          trans (∫ _t in (0 : ℝ)..a, (0 : ℝ))
          · refine intervalIntegral.integral_congr_ae ?_
            have hae : ∀ᵐ t : ℝ ∂volume, t ≠ a := by
              rw [ae_iff]; simpa using (measure_singleton a : volume {a} = 0)
            filter_upwards [hae] with t hne ht
            rw [Set.uIoc_of_le ha_nn] at ht
            have hlt : t < a := lt_of_le_of_ne ht.2 hne
            have hnot : ¬(normSq k : ℝ) ≤ t ^ 2 := by
              rw [← ha_sq]; nlinarith [ht.1]
            simp [hnot]
          · simp
        have h2 : (∫ t in a..r_h, if (normSq k : ℝ) ≤ t ^ 2 then 2 * t else 0) =
            r_h ^ 2 - a ^ 2 := by
          have hcongr : (∫ t in a..r_h, if (normSq k : ℝ) ≤ t ^ 2 then 2 * t else 0) =
              ∫ t in a..r_h, 2 * t := by
            refine intervalIntegral.integral_congr fun t ht => ?_
            rw [Set.uIcc_of_le ha_le] at ht
            have hge : (normSq k : ℝ) ≤ t ^ 2 := by rw [← ha_sq]; nlinarith [ht.1]
            simp [hge]
          rw [hcongr, intervalIntegral.integral_const_mul, integral_id]
          ring
        rw [h1, zero_add, h2, ha_sq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, hS_card, nsmul_eq_mul]
      ring
    rw [← hLHS, ← hRHS]
    have hsum_int : IntervalIntegrable
        (fun t : ℝ => ∑ k ∈ S, if (normSq k : ℝ) ≤ t ^ 2 then 2 * t else 0) volume 0 r_h := by
      have h := IntervalIntegrable.sum S hint_k
      convert h using 1
      ext t; simp [Finset.sum_apply]
    refine intervalIntegral.integral_mono_ae_restrict hrh_pos.le
      (((continuous_const.mul (continuous_pow _)).sub (continuous_const.mul (continuous_pow _))).intervalIntegrable _ _)
      hsum_int ?_
    have hae_ne : ∀ᵐ t : ℝ ∂volume, t ≠ r_h := by
      rw [ae_iff]; simpa using (measure_singleton r_h : volume {r_h} = 0)
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hae_ne] with t ht hne
    have ht_nn : 0 ≤ t := ht.1
    have ht_lt : t < r_h := lt_of_le_of_ne ht.2 hne
    have hcard_le : (posBallPoints d.toNat t).card ≤ (S.filter fun k => (normSq k : ℝ) ≤ t ^ 2).card := by
      refine Finset.card_le_card fun k hk => Finset.mem_filter.mpr
        ⟨hsub_ball t ht_nn ht_lt hk, by simpa [normSq] using ((mem_posBallPoints ht_nn).mp hk).2⟩
    have hsum_eq : (∑ k ∈ S, if (normSq k : ℝ) ≤ t ^ 2 then 2 * t else 0) =
        2 * t * ((S.filter fun k => (normSq k : ℝ) ≤ t ^ 2).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum_eq]
    have h1 : v * t ^ d.toNat - Cν * t ^ (d.toNat - 1) ≤ ((posBallPoints d.toNat t).card : ℝ) := by
      simpa only [v] using hν t ht_nn
    have h2 : ((posBallPoints d.toNat t).card : ℝ) ≤ ((S.filter fun k => (normSq k : ℝ) ≤ t ^ 2).card : ℝ) := by
      exact_mod_cast hcard_le
    have hp1 : t * t ^ d.toNat = t ^ (d.toNat + 1) := by rw [pow_succ, mul_comm]
    have hp2 : t * t ^ (d.toNat - 1) = t ^ d.toNat := by
      cases d <;> simp [Dim.toNat, pow_succ, mul_comm]
    calc 2 * v * t ^ (d.toNat + 1) - 2 * Cν * t ^ d.toNat
        = 2 * t * (v * t ^ d.toNat - Cν * t ^ (d.toNat - 1)) := by
          rw [mul_sub, mul_assoc 2 t, mul_left_comm t v, hp1, mul_assoc 2 t, mul_left_comm t Cν, hp2]; ring
      _ ≤ 2 * t * ((posBallPoints d.toNat t).card : ℝ) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ 2 * t * ((S.filter fun k => (normSq k : ℝ) ≤ t ^ 2).card : ℝ) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
  have hweyl_le : weylEigSum d.toNat h ≤ ∑ k ∈ S, (normSq k : ℝ) := by
    refine csInf_le ⟨0, fun s ⟨T, _, _, hs⟩ => hs ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _⟩ ?_
    exact ⟨S, hS_card, hS_ge1, by simp [normSq]⟩
  have hsigma_le : ∑ k ∈ S, (normSq k : ℝ) ≤
      r_h ^ 2 * (h : ℝ) - (2 * v / (d.toReal + 2)) * r_h ^ (d.toNat + 2) +
        (2 * Cν / (d.toReal + 1)) * r_h ^ (d.toNat + 1) := by linarith
  let scale : ℝ := ((h : ℝ) / v) ^ ((1 : ℝ) / d.toReal)
  have hscale_pos : 0 < scale := Real.rpow_pos_of_pos (div_pos hh_pos hv_pos) _
  let t : ℝ := r_h / scale
  have ht_pos : 0 < t := div_pos hrh_pos hscale_pos
  have hrh_eq : r_h = scale * t := (mul_div_cancel₀ r_h hscale_pos.ne').symm
  have hscale_pow : ∀ p : ℝ, scale ^ p = (h : ℝ) ^ (p / d.toReal) * v ^ (-p / d.toReal) := fun p => by
    dsimp only [scale]
    rw [← Real.rpow_mul (div_nonneg hh_pos.le hv_pos.le), Real.div_rpow hh_pos.le hv_pos.le,
      div_eq_mul_inv, ← Real.rpow_neg hv_pos.le]
    congr 2 <;> ring
  have hbracket :
      r_h ^ 2 * (h : ℝ) - (2 * v / (d.toReal + 2)) * r_h ^ (d.toNat + 2) +
        (2 * Cν / (d.toReal + 1)) * r_h ^ (d.toNat + 1) =
      (h : ℝ) ^ (1 + 2 / d.toReal) * v ^ (-(2 : ℝ) / d.toReal) *
        (t ^ 2 - (2 / (d.toReal + 2)) * t ^ (d.toNat + 2) +
          A * (h : ℝ) ^ (-(1 : ℝ) / d.toReal) * t ^ (d.toNat + 1)) := by
    rw [hrh_eq, mul_pow, mul_pow, mul_pow]
    have hs2 : scale ^ (2 : ℕ) = (h : ℝ) ^ (2 / d.toReal) * v ^ (-(2 : ℝ) / d.toReal) := by
      rw [← Real.rpow_natCast, hscale_pow]; norm_num
    have hsd2 : scale ^ (d.toNat + 2) = (h : ℝ) ^ (1 + 2 / d.toReal) * v ^ (-(1 + 2 / d.toReal)) := by
      rw [← Real.rpow_natCast, hscale_pow]
      have h1 : ((d.toNat + 2 : ℕ) : ℝ) / d.toReal = 1 + 2 / d.toReal := by
        push_cast; rw [hnat]; field_simp [hd_pos.ne']
      have h2 : -((d.toNat + 2 : ℕ) : ℝ) / d.toReal = -(1 + 2 / d.toReal) := by
        rw [neg_div, h1]
      rw [h1, h2]
    have hsd1 : scale ^ (d.toNat + 1) = (h : ℝ) ^ (1 + 1 / d.toReal) * v ^ (-((d.toReal + 1) / d.toReal)) := by
      rw [← Real.rpow_natCast, hscale_pow]
      have h1 : ((d.toNat + 1 : ℕ) : ℝ) / d.toReal = 1 + 1 / d.toReal := by
        push_cast; rw [hnat]; field_simp [hd_pos.ne']
      have h2 : -((d.toNat + 1 : ℕ) : ℝ) / d.toReal = -((d.toReal + 1) / d.toReal) := by
        push_cast; rw [hnat]; ring
      rw [h1, h2]
    have hv_cancel : v * v ^ (-(1 + 2 / d.toReal)) = v ^ (-(2 : ℝ) / d.toReal) := by
      calc v * v ^ (-(1 + 2 / d.toReal))
          = v ^ (1 : ℝ) * v ^ (-(1 + 2 / d.toReal)) := by rw [Real.rpow_one]
        _ = v ^ (1 + -(1 + 2 / d.toReal)) := (Real.rpow_add hv_pos _ _).symm
        _ = v ^ (-(2 : ℝ) / d.toReal) := by congr 1; ring
    have hh_12 : (h : ℝ) ^ (2 / d.toReal) * (h : ℝ) = (h : ℝ) ^ (1 + 2 / d.toReal) := by
      calc (h : ℝ) ^ (2 / d.toReal) * (h : ℝ)
          = (h : ℝ) ^ (2 / d.toReal) * (h : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (h : ℝ) ^ (2 / d.toReal + 1) := (Real.rpow_add hh_pos _ _).symm
        _ = (h : ℝ) ^ (1 + 2 / d.toReal) := by congr 1; ring
    have hh_11 : (h : ℝ) ^ (1 + 2 / d.toReal) * (h : ℝ) ^ (-(1 : ℝ) / d.toReal) =
        (h : ℝ) ^ (1 + 1 / d.toReal) := by
      rw [← Real.rpow_add hh_pos]; congr 1; ring
    have hv_a : v ^ (-(2 : ℝ) / d.toReal) * v ^ (-((d.toReal - 1) / d.toReal)) =
        v ^ (-((d.toReal + 1) / d.toReal)) := by
      rw [← Real.rpow_add hv_pos]; congr 1; field_simp [hd_pos.ne']; ring
    rw [hs2, hsd2, hsd1]
    dsimp only [A]
    have h1 : (h : ℝ) ^ (1 + 2 / d.toReal) * v ^ (-(2 : ℝ) / d.toReal) * t ^ 2 =
        (h : ℝ) ^ (2 / d.toReal) * v ^ (-(2 : ℝ) / d.toReal) * t ^ 2 * (h : ℝ) := by
      rw [← hh_12]; ring
    have h2 : (h : ℝ) ^ (1 + 2 / d.toReal) * v ^ (-(2 : ℝ) / d.toReal) *
        (2 / (d.toReal + 2) * t ^ (d.toNat + 2)) =
        2 * v / (d.toReal + 2) *
          ((h : ℝ) ^ (1 + 2 / d.toReal) * v ^ (-(1 + 2 / d.toReal)) * t ^ (d.toNat + 2)) := by
      rw [← hv_cancel]; ring
    have h3 : (h : ℝ) ^ (1 + 2 / d.toReal) * v ^ (-(2 : ℝ) / d.toReal) *
        (2 * Cν / (d.toReal + 1) * v ^ (-((d.toReal - 1) / d.toReal)) *
          (h : ℝ) ^ (-(1 : ℝ) / d.toReal) * t ^ (d.toNat + 1)) =
        2 * Cν / (d.toReal + 1) *
          ((h : ℝ) ^ (1 + 1 / d.toReal) * v ^ (-((d.toReal + 1) / d.toReal)) * t ^ (d.toNat + 1)) := by
      rw [← hh_11, ← hv_a]; ring
    rw [mul_add, mul_sub, h1, h2, h3]
  have hyoung : t ^ 2 - (2 / (d.toReal + 2)) * t ^ (d.toNat + 2) ≤ d.toReal / (d.toReal + 2) := by
    cases d with
    | d2 =>
      simp only [Dim.toNat, Dim.toReal]
      nlinarith [sq_nonneg (t ^ 2 - 1)]
    | d3 =>
      simp only [Dim.toNat, Dim.toReal]
      have hfac : 2 * t ^ 5 - 5 * t ^ 2 + 3 = (t - 1) ^ 2 * (2 * t ^ 3 + 4 * t ^ 2 + 6 * t + 3) := by ring
      have hpos : 0 ≤ (t - 1) ^ 2 * (2 * t ^ 3 + 4 * t ^ 2 + 6 * t + 3) := by positivity
      linarith
  have hh_inv_le1 : (h : ℝ) ^ (-(1 : ℝ) / d.toReal) ≤ 1 := by
    rw [show -(1 : ℝ) / d.toReal = -((1 : ℝ) / d.toReal) by ring, Real.rpow_neg hh_pos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast hh) (by positivity))
  have hbracket_le :
      t ^ 2 - (2 / (d.toReal + 2)) * t ^ (d.toNat + 2) +
        A * (h : ℝ) ^ (-(1 : ℝ) / d.toReal) * t ^ (d.toNat + 1) ≤
      d.toReal / (d.toReal + 2) + A * t₀ ^ (d.toNat + 1) * (h : ℝ) ^ (-(1 : ℝ) / d.toReal) := by
    by_cases ht : t ≤ t₀
    · have hpow : t ^ (d.toNat + 1) ≤ t₀ ^ (d.toNat + 1) := pow_le_pow_left₀ ht_pos.le ht _
      have hterm : A * (h : ℝ) ^ (-(1 : ℝ) / d.toReal) * t ^ (d.toNat + 1) ≤
          A * t₀ ^ (d.toNat + 1) * (h : ℝ) ^ (-(1 : ℝ) / d.toReal) := by
        have h1 : A * (h : ℝ) ^ (-(1 : ℝ) / d.toReal) * t ^ (d.toNat + 1) ≤
            A * (h : ℝ) ^ (-(1 : ℝ) / d.toReal) * t₀ ^ (d.toNat + 1) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg hA_pos.le (Real.rpow_nonneg hh_pos.le (-(1 : ℝ) / d.toReal)))
        linarith
      linarith
    · push_neg at ht
      have hge1 : 1 ≤ t := by linarith
      have ht_sq_le : t ^ 2 ≤ t ^ (d.toNat + 1) :=
        pow_le_pow_right₀ hge1 (by cases d <;> decide)
      have hneg : t ^ 2 - (2 / (d.toReal + 2)) * t ^ (d.toNat + 2) +
          A * (h : ℝ) ^ (-(1 : ℝ) / d.toReal) * t ^ (d.toNat + 1) ≤ 0 := by
        have h1 : 1 + A ≤ (2 / (d.toReal + 2)) * t := by
          have ht2 : ((d.toReal + 2) / 2) * (1 + A) ≤ t := (le_max_right _ _).trans ht.le
          have hd2 : 0 < d.toReal + 2 := by linarith
          have hmul := mul_le_mul_of_nonneg_left ht2 (by positivity : 0 ≤ 2 / (d.toReal + 2))
          have hcancel : 2 / (d.toReal + 2) * ((d.toReal + 2) / 2 * (1 + A)) = 1 + A := by
            field_simp [hd2.ne']
          linarith
        have hpow_nn : 0 ≤ t ^ (d.toNat + 1) := by positivity
        have h2 : (1 + A) * t ^ (d.toNat + 1) ≤ (2 / (d.toReal + 2)) * t ^ (d.toNat + 2) := by
          have hps : t ^ (d.toNat + 2) = t * t ^ (d.toNat + 1) := by rw [pow_succ, mul_comm]
          rw [hps, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right h1 hpow_nn
        have h3 : A * (h : ℝ) ^ (-(1 : ℝ) / d.toReal) * t ^ (d.toNat + 1) ≤ A * t ^ (d.toNat + 1) := by
          have hA1 : A * (h : ℝ) ^ (-(1 : ℝ) / d.toReal) ≤ A := by
            simpa using mul_le_mul_of_nonneg_left hh_inv_le1 hA_pos.le
          exact mul_le_mul_of_nonneg_right hA1 hpow_nn
        linarith
      have hpos_rhs : 0 ≤ d.toReal / (d.toReal + 2) +
          A * t₀ ^ (d.toNat + 1) * (h : ℝ) ^ (-(1 : ℝ) / d.toReal) := by positivity
      linarith
  have hKd : Real.pi ^ 2 * v ^ (-(2 : ℝ) / d.toReal) * (d.toReal / (d.toReal + 2)) = kinConstK d := by
    unfold kinConstK
    dsimp only [v]
    have hvol_pos : 0 < unitBallVol d := by cases d <;> unfold unitBallVol <;> positivity
    rw [Real.mul_rpow (by positivity) hvol_pos.le]
    have h2pow : ((2 : ℝ) ^ (-(d.toNat : ℤ))) ^ (-(2 : ℝ) / d.toReal) = 4 := by
      rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num),
        ← Real.rpow_mul (by norm_num), hnat]
      have hexp : -d.toReal * (-(2 : ℝ) / d.toReal) = 2 := by field_simp [hd_pos.ne']
      rw [hexp]; norm_num
    rw [h2pow]; ring
  have hh_11 : (h : ℝ) ^ (1 + 2 / d.toReal) * (h : ℝ) ^ (-(1 : ℝ) / d.toReal) =
      (h : ℝ) ^ (1 + 1 / d.toReal) := by
    rw [← Real.rpow_add hh_pos]; congr 1; ring
  have h1 := hweyl_le.trans (hsigma_le.trans (le_of_eq hbracket))
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg Real.pi)
  have h3 := mul_le_mul_of_nonneg_left hbracket_le
    (mul_nonneg (sq_nonneg Real.pi)
      (mul_nonneg (Real.rpow_nonneg hh_pos.le (1 + 2 / d.toReal))
        (Real.rpow_nonneg hv_pos.le (-(2 : ℝ) / d.toReal))))
  have h4 : Real.pi ^ 2 * weylEigSum d.toNat h ≤
      Real.pi ^ 2 * ((h : ℝ) ^ (1 + 2 / d.toReal) * v ^ (-(2 : ℝ) / d.toReal)) *
        (d.toReal / (d.toReal + 2) + A * t₀ ^ (d.toNat + 1) * (h : ℝ) ^ (-(1 : ℝ) / d.toReal)) := by
    calc Real.pi ^ 2 * weylEigSum d.toNat h
        ≤ Real.pi ^ 2 * ((h : ℝ) ^ (1 + 2 / d.toReal) * v ^ (-(2 : ℝ) / d.toReal) *
            (t ^ 2 - (2 / (d.toReal + 2)) * t ^ (d.toNat + 2) +
              A * (h : ℝ) ^ (-(1 : ℝ) / d.toReal) * t ^ (d.toNat + 1))) := h2
      _ = Real.pi ^ 2 * ((h : ℝ) ^ (1 + 2 / d.toReal) * v ^ (-(2 : ℝ) / d.toReal)) *
            (t ^ 2 - (2 / (d.toReal + 2)) * t ^ (d.toNat + 2) +
              A * (h : ℝ) ^ (-(1 : ℝ) / d.toReal) * t ^ (d.toNat + 1)) := by ring
      _ ≤ _ := h3
  have hexpand :
      Real.pi ^ 2 * ((h : ℝ) ^ (1 + 2 / d.toReal) * v ^ (-(2 : ℝ) / d.toReal)) *
        (d.toReal / (d.toReal + 2) + A * t₀ ^ (d.toNat + 1) * (h : ℝ) ^ (-(1 : ℝ) / d.toReal)) =
      kinConstK d * (h : ℝ) ^ (1 + 2 / d.toReal) +
        (Real.pi ^ 2 * v ^ (-(2 : ℝ) / d.toReal) * (A * t₀ ^ (d.toNat + 1))) *
          (h : ℝ) ^ (1 + 1 / d.toReal) := by
    rw [← hKd, ← hh_11]; ring
  rw [hexpand] at h4
  have hpos_h : 0 ≤ (h : ℝ) ^ (1 + 1 / d.toReal) := Real.rpow_nonneg hh_pos.le _
  have hC_ge : Real.pi ^ 2 * v ^ (-(2 : ℝ) / d.toReal) * (A * t₀ ^ (d.toNat + 1)) ≤ C_final := by
    dsimp only [C_final]; linarith
  have hfin := mul_le_mul_of_nonneg_right hC_ge hpos_h
  linarith

end HubbardSurface.Utility
