-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CellBudgetIso
public import WeakExchange.CellBudgetOsc
public import WeakExchange.CellBudgetCells
public import WeakExchange.CellBudgetDefect
public import WeakExchange.CellMask
import Mathlib

/-!
# Lemmas 4.4 and 4.5: Sharp cell-to-cube isoperimetric budget and empty-cell counting

Proves in dimensions `d = 2` and `d = 3` (`d : Dim`):
1. **Lemma 4.4 ("Cubes that pay")** (`lemma_4_4_a`, `lemma_4_4_b`, `lemma_4_4_c`, and joint
   `lemma_4_4`):
   - (a) If `b / 9 ≤ u ≤ 1 - b / 2` or `2 ≤ u`, then
     `c * b ^ ((d - 1) / d) * (1 + u) * s₁ ^ (d - 1) ≤ T_Q`.
   - (b) If `1 - 2 * b ≤ u` and `u' ≤ b / 3` on a neighbor `Q'`, then
     `c * s₁ ^ (d - 1) ≤ T_Q + T_{Q'}`.
   - (c) Given the explicit local analytic tail bound of Lemma 4.2, if `u ≤ b / 3` and
     `1 / 64 ≤ Tr(χ_Q Γ χ_Q)`, then `c / s₁ ≤ T_Q` (and `c_c ≤ T_Q` with `c_c > 0` depending only
     on `d` and `C_tail`).
2. **Infinite-lattice defect link** (`lattice_threeCube_defect_lower`): connects `localDefect`
   (whose `tsum / R^d` equals `WeakExchange.integratedDefect`) directly to the relative
   shift-oscillation lower bound on `3Q ⊂ ℤ^d`.
3. **Lemma 4.5 ("Empty cells next to full cubes")** (`lemma_4_5_empty_cells`, `lemma_4_5_mean`,
   and `Cells`-grid versions `lemma_4_5_cells_emptyVolume`, `lemma_4_5_cells_mean`):
   bounds the rescaled volume of empty cells in `3Q` by `C b s₁^d + C ∑_{K bad, K ∩ 5Q ≠ ∅} (1 + Tr 1_{B_K} Γ)`
   deterministically and `C b s₁^d + C ∑_{Q' ⊂ 3Q} β(Q')` in expectation over any finite label law.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators Matrix ComplexConjugate ComplexOrder Classical

/-! ### Dimensional exponent helpers for `(d - 1) / d` -/

lemma dim_iso_exp_bounds (d : Dim) :
    0 < (d.toReal - 1) / d.toReal ∧ (d.toReal - 1) / d.toReal ≤ 1 := by
  cases d <;> norm_num [Dim.toReal]

lemma rpow_dim_scale (d : Dim) {s₁ : ℝ} (hs₁ : 0 < s₁) :
    (s₁ ^ d.toNat) ^ ((d.toReal - 1) / d.toReal) = s₁ ^ (d.toNat - 1) := by
  rw [← Real.rpow_natCast s₁ d.toNat, ← Real.rpow_natCast s₁ (d.toNat - 1),
    ← Real.rpow_mul hs₁.le]
  congr 1
  cases d <;> norm_num [Dim.toNat, Dim.toReal]

private lemma min_self_rpow_of_one_le (d : Dim) {v : ℝ} (hv : 1 ≤ v) :
    min v (v ^ ((d.toReal - 1) / d.toReal)) = v ^ ((d.toReal - 1) / d.toReal) := by
  have he := (dim_iso_exp_bounds d).2
  refine min_eq_right ?_
  calc v ^ ((d.toReal - 1) / d.toReal)
      ≤ v ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hv he
    _ = v := Real.rpow_one v

private lemma rpow_ge_self_of_le_one (d : Dim) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x ≤ x ^ ((d.toReal - 1) / d.toReal) := by
  have he := (dim_iso_exp_bounds d).2
  calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
    _ ≤ x ^ ((d.toReal - 1) / d.toReal) := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 he

private lemma pow_pred_mul_self (d : Dim) (s₁ : ℝ) :
    s₁ ^ (d.toNat - 1) * s₁ = s₁ ^ d.toNat := by
  rw [← pow_succ]
  congr 1
  cases d <;> decide

/-! ### Cube budget functionals `gammaCube` and `cubeT` -/

namespace Pair

variable {d : Dim} {L : ℕ} [NeZero L] (p : Pair d L)

/-- The local cell/kinetic penalty `γ_Q(Γ, P)` of Section 4.2:
`∑_{K bad, K ∩ 3Q ≠ ∅} (1 + Tr(1_{B_K} Γ)) + (q_{3Q}(Γ) - 3^d C₂ s₁^d)_+`. -/
def gammaCube (W : Window) (R η C₂ : ℝ) (q m : ℕ)
    (B : Sites d L → Finset (Sites d L)) (a : Sites d L) : ℝ :=
  let Q3 := threeCube d L q a
  p.badCells R η m B Q3 +
    max 0 (p.q W R Q3 - (3 : ℝ) ^ d.toNat * C₂ * ((q : ℝ) / R) ^ d.toNat)

/-- The local cube energy budget `T_Q = defect3Q(Q) + c_{η,w} γ_Q(Γ, P)` of Section 4.2,
parameterized by the local weighted defect `defect3Q` (representing `∫ ϖ_{3Q} D dx`) and
the Lemma 4.3 cell constant `c_cell = c_{η,w} > 0`. -/
def cubeT (W : Window) (R η C₂ c_cell : ℝ) (q m : ℕ)
    (B : Sites d L → Finset (Sites d L)) (defect3Q : Sites d L → ℝ) (a : Sites d L) : ℝ :=
  defect3Q a + c_cell * p.gammaCube W R η C₂ q m B a

lemma badCells_le_gammaCube (W : Window) (R η C₂ : ℝ) (q m : ℕ)
    (B : Sites d L → Finset (Sites d L)) (a : Sites d L) :
    p.badCells R η m B (threeCube d L q a) ≤ p.gammaCube W R η C₂ q m B a :=
  le_add_of_nonneg_right (le_max_left 0 _)

lemma gammaCube_nonneg (W : Window) (R η C₂ : ℝ) (q m : ℕ)
    (B : Sites d L → Finset (Sites d L)) (a : Sites d L) :
    0 ≤ p.gammaCube W R η C₂ q m B a :=
  add_nonneg (p.badCells_nonneg R η m B _) (le_max_left 0 _)

/-- Volume lower bounds on `3Q ∩ Ω` and `3Q \ Ω` from `p.omegaOcc D a`. -/
lemma omegaOcc_le_threeCube_vol {q : ℕ} (D : Grid d L q)
    {a : Sites d L} (ha : a ∈ corners d L q) {R : ℝ} (hR : 0 < R) :
    let Q3 := threeCube d L q a
    let s₁ := (q : ℝ) / R
    p.omegaOcc D a * s₁ ^ d.toNat ≤ ((Q3 ∩ p.Ω).card : ℝ) / R ^ d.toNat ∧
    (1 - p.omegaOcc D a) * s₁ ^ d.toNat ≤ ((Q3 \ p.Ω).card : ℝ) / R ^ d.toNat := by
  have hq : 0 < q := D.positive
  set Q3 := threeCube d L q a
  set s₁ : ℝ := (q : ℝ) / R
  have hχ1 : ∀ x, D.χ a x ^ 2 ≤ 1 := fun x => by
    obtain ⟨h0, h1⟩ := D.range a ha x; nlinarith
  have hsupp : ∀ x, x ∉ Q3 → D.χ a x ^ 2 = 0 := by
    intro x hx
    by_contra hne
    exact hx (supp_chi_subset_threeCube D ha (fun h0 => hne (by rw [h0, sq, mul_zero])))
  have hin_eq : ∑ x ∈ p.Ω, D.χ a x ^ 2 = ∑ x ∈ Q3 ∩ p.Ω, D.χ a x ^ 2 := by
    symm
    refine Finset.sum_subset Finset.inter_subset_right fun x hxΩ hnot => ?_
    have hxQ3 : x ∉ Q3 := fun h => hnot (Finset.mem_inter.mpr ⟨h, hxΩ⟩)
    exact hsupp x hxQ3
  have hin_le : ∑ x ∈ p.Ω, D.χ a x ^ 2 ≤ ((Q3 ∩ p.Ω).card : ℝ) := by
    rw [hin_eq]
    calc ∑ x ∈ Q3 ∩ p.Ω, D.χ a x ^ 2 ≤ ∑ _x ∈ Q3 ∩ p.Ω, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => hχ1 x
      _ = ((Q3 ∩ p.Ω).card : ℝ) := by simp
  have hout_le : (q : ℝ) ^ d.toNat - ∑ x ∈ p.Ω, D.χ a x ^ 2 ≤ ((Q3 \ p.Ω).card : ℝ) := by
    have hQ3_mass : ∑ x ∈ Q3, D.χ a x ^ 2 = (q : ℝ) ^ d.toNat := by
      rw [← D.mass a ha]
      exact Finset.sum_subset (Finset.subset_univ Q3) fun x _ hx => hsupp x hx
    have hsplit : ∑ x ∈ Q3, D.χ a x ^ 2 =
        (∑ x ∈ Q3 ∩ p.Ω, D.χ a x ^ 2) + (∑ x ∈ Q3 \ p.Ω, D.χ a x ^ 2) := by
      have hdisj : Disjoint (Q3 ∩ p.Ω) (Q3 \ p.Ω) := by
        rw [Finset.disjoint_left]
        intro z h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hunion : (Q3 ∩ p.Ω) ∪ (Q3 \ p.Ω) = Q3 := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [← Finset.sum_union hdisj, hunion]
    have hsub_eq : (q : ℝ) ^ d.toNat - ∑ x ∈ p.Ω, D.χ a x ^ 2 =
        ∑ x ∈ Q3 \ p.Ω, D.χ a x ^ 2 := by
      rw [← hQ3_mass, hsplit, hin_eq]; ring
    rw [hsub_eq]
    calc ∑ x ∈ Q3 \ p.Ω, D.χ a x ^ 2 ≤ ∑ _x ∈ Q3 \ p.Ω, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => hχ1 x
      _ = ((Q3 \ p.Ω).card : ℝ) := by simp
  have hqd_ne : ((q : ℝ) ^ d.toNat) ≠ 0 := by positivity
  constructor
  · have h1 : p.omegaOcc D a * s₁ ^ d.toNat = (∑ x ∈ p.Ω, D.χ a x ^ 2) / R ^ d.toNat := by
      unfold omegaOcc; dsimp [s₁]
      rw [div_pow, div_mul_div_cancel₀ hqd_ne]
    rw [h1]
    exact div_le_div_of_nonneg_right hin_le (by positivity)
  · have h1 : (1 - p.omegaOcc D a) * s₁ ^ d.toNat =
        ((q : ℝ) ^ d.toNat - ∑ x ∈ p.Ω, D.χ a x ^ 2) / R ^ d.toNat := by
      unfold omegaOcc; dsimp [s₁]
      rw [one_sub_div hqd_ne, div_pow, div_mul_div_cancel₀ hqd_ne]
    rw [h1]
    exact div_le_div_of_nonneg_right hout_le (by positivity)

/-- Lower bound on `(cube q a' \ Ω).card / R^d` when `p.omegaOcc D a'` is small (`D.onCube`). -/
lemma sdiff_vol_ge_of_omegaOcc_le {q : ℕ} (D : Grid d L q)
    {a' : Sites d L} (ha' : a' ∈ corners d L q) {R : ℝ} (hR : 0 < R) :
    (1 - (2 : ℝ) ^ d.toNat * p.omegaOcc D a') * ((q : ℝ) / R) ^ d.toNat ≤
      (((cube q a' \ p.Ω).card : ℝ) / R ^ d.toNat) := by
  have hqL : q ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) D.divides
  have hin : ((cube q a' ∩ p.Ω).card : ℝ) ≤ (2 : ℝ) ^ d.toNat * ∑ x ∈ p.Ω, D.χ a' x ^ 2 := by
    have h1 : ∑ x ∈ cube q a' ∩ p.Ω, (1 / (2 : ℝ) ^ d.toNat) ≤ ∑ x ∈ p.Ω, D.χ a' x ^ 2 := by
      calc ∑ x ∈ cube q a' ∩ p.Ω, (1 / (2 : ℝ) ^ d.toNat)
          ≤ ∑ x ∈ cube q a' ∩ p.Ω, D.χ a' x ^ 2 :=
            Finset.sum_le_sum fun x hx => D.onCube a' ha' x (Finset.mem_inter.mp hx).1
        _ ≤ ∑ x ∈ p.Ω, D.χ a' x ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
              fun _ _ _ => sq_nonneg _
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_le_iff₀ (by positivity)] at h1
    linarith
  have hpart : ((cube q a' ∩ p.Ω).card : ℝ) + ((cube q a' \ p.Ω).card : ℝ) = (q : ℝ) ^ d.toNat := by
    have hdisj : Disjoint (cube q a' ∩ p.Ω) (cube q a' \ p.Ω) := by
      rw [Finset.disjoint_left]
      intro z h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hunion : (cube q a' ∩ p.Ω) ∪ (cube q a' \ p.Ω) = cube q a' := by
      ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hc : (cube q a' ∩ p.Ω).card + (cube q a' \ p.Ω).card = q ^ d.toNat := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, cube_card q hqL a']
    exact_mod_cast hc
  have hout : (q : ℝ) ^ d.toNat - (2 : ℝ) ^ d.toNat * ∑ x ∈ p.Ω, D.χ a' x ^ 2 ≤
      ((cube q a' \ p.Ω).card : ℝ) := by linarith
  have hqd_ne : (q : ℝ) ^ d.toNat ≠ 0 := by have := D.positive; positivity
  have hid : (1 - (2 : ℝ) ^ d.toNat * p.omegaOcc D a') * ((q : ℝ) / R) ^ d.toNat =
      ((q : ℝ) ^ d.toNat - (2 : ℝ) ^ d.toNat * ∑ x ∈ p.Ω, D.χ a' x ^ 2) / R ^ d.toNat := by
    unfold omegaOcc
    rw [div_pow]
    field_simp [hqd_ne, hR.ne']
  rw [hid]
  exact div_le_div_of_nonneg_right hout (by positivity)

end Pair

/-! ### Lemma 4.4 ("Cubes that pay"): sharp `b^((d-1)/d)` isoperimetric and counting bound -/

/-- **Lemma 4.4(a):** For `0 < b ≤ 1 / 8`, small `η ≤ η(b)`, `w ≥ 1`, and `s₁ = q / R ≥ s(b, w, c_cell)`,
if a cube `Q = cube q a` has intermediate smoothed density `b / 9 ≤ u ≤ 1 - b / 2` or high
density `2 ≤ u`, then `c * b ^ ((d - 1) / d) * (1 + u) * s₁ ^ (d - 1) ≤ T_Q`. -/
theorem lemma_4_4_a (d : Dim) :
    ∃ c_pay : ℝ, 0 < c_pay ∧
      ∀ b : ℝ, 0 < b → b ≤ 1 / 8 →
        ∃ η_b : ℝ, 0 < η_b ∧
          ∀ (η w c_cell : ℝ), 0 ≤ η → η ≤ η_b → 1 ≤ w → 0 < c_cell →
            ∃ s_min : ℝ, 1 ≤ s_min ∧
              ∀ {L q m : ℕ} [NeZero L], 3 * q ≤ L →
                ∀ (D : Grid d L q) (W : Window) (R C₂ : ℝ)
                  (B : Sites d L → Finset (Sites d L))
                  (p : Pair d L) (defect3Q : Sites d L → ℝ) (a : Sites d L),
                  4 ≤ R → s_min ≤ (q : ℝ) / R →
                  0 < m → m ∣ L → R / 8 ≤ (m : ℝ) → (m : ℝ) ≤ w * R →
                  (∀ c ∈ corners d L m, cube m c ⊆ B c) →
                  a ∈ corners d L q →
                  p.torusBoxOsc R (threeCube d L q a) ≤ defect3Q a →
                  let u := p.cubeOcc D R a
                  let s₁ := (q : ℝ) / R
                  ((b / 9 ≤ u ∧ u ≤ 1 - b / 2) ∨ 2 ≤ u) →
                  c_pay * b ^ ((d.toReal - 1) / d.toReal) * (1 + u) * s₁ ^ (d.toNat - 1) ≤
                    p.cubeT W R η C₂ c_cell q m B defect3Q a := by
  obtain ⟨c_osc, hc_osc, hosc3⟩ := Pair.torusBoxOsc_threeCube_lower d
  have hρ := Sec1.rhoStarConst_pos d
  obtain ⟨he_pos, he_le1⟩ := dim_iso_exp_bounds d
  let c_pay : ℝ := min (1 / 2) (c_osc / 24)
  have hc_pay : 0 < c_pay := lt_min (by norm_num) (by positivity)
  refine ⟨c_pay, hc_pay, fun b hb hb_hi => ?_⟩
  let η_b : ℝ := (rhoStarConst d / (200 * (30 : ℝ) ^ d.toNat)) * b
  have hη_b : 0 < η_b := by unfold η_b; positivity
  refine ⟨η_b, hη_b, fun η w c_cell hη0 hη_le hw1 hc_cell => ?_⟩
  let s_min : ℝ :=
    max 1 (max (12 / b)
      (max (100 * w ^ d.toNat / (rhoStarConst d * c_cell * b))
        (4 / (c_cell * rhoStarConst d))))
  have hs_min1 : 1 ≤ s_min := le_max_left _ _
  refine ⟨s_min, hs_min1, ?_⟩
  intro L q m _ h3q D W R C₂ B p defect3Q a hR4 hs₁ hm hmL hm_lo hm_hi hB ha hdef_osc
  dsimp only
  intro hu_cond
  have hR_pos : 0 < R := by linarith
  set s₁ : ℝ := (q : ℝ) / R
  set u : ℝ := p.cubeOcc D R a
  have hs₁_1 : 1 ≤ s₁ := hs_min1.trans hs₁
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le zero_lt_one hs₁_1
  have hbe_le1 : b ^ ((d.toReal - 1) / d.toReal) ≤ 1 :=
    Real.rpow_le_one hb.le (by linarith) he_pos.le
  have hbe_nn : 0 ≤ b ^ ((d.toReal - 1) / d.toReal) := Real.rpow_nonneg hb.le _
  have hη_term : (2 * (30 : ℝ) ^ d.toNat / rhoStarConst d) * η ≤ b / 100 := by
    calc (2 * (30 : ℝ) ^ d.toNat / rhoStarConst d) * η
        ≤ (2 * (30 : ℝ) ^ d.toNat / rhoStarConst d) * η_b :=
          mul_le_mul_of_nonneg_left hη_le (by positivity)
      _ = b / 100 := by
          dsimp [η_b]
          have h30 : (30 : ℝ) ^ d.toNat ≠ 0 := by positivity
          field_simp [hρ.ne', h30]
          ring
  obtain ⟨hup_occ, habs_occ⟩ :=
    p.cubeOcc_sub_omegaOcc_bounds D ha hR_pos hη0 hw1 hm hmL hm_lo hm_hi hs₁_1 B hB
  rcases hu_cond with ⟨hu_lo, hu_hi⟩ | hu2
  · have h1u_le2 : 1 + u ≤ 2 := by linarith
    have h1u_nn : 0 ≤ 1 + u := by linarith
    by_cases hbigT : s₁ ^ (d.toNat - 1) ≤ p.cubeT W R η C₂ c_cell q m B defect3Q a
    · refine le_trans ?_ hbigT
      have h1 : c_pay * b ^ ((d.toReal - 1) / d.toReal) * (1 + u) ≤ 1 := by
        have hc12 : c_pay ≤ 1 / 2 := min_le_left _ _
        nlinarith [mul_le_mul hc12 hbe_le1 hbe_nn (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      calc c_pay * b ^ ((d.toReal - 1) / d.toReal) * (1 + u) * s₁ ^ (d.toNat - 1)
          ≤ 1 * s₁ ^ (d.toNat - 1) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = s₁ ^ (d.toNat - 1) := one_mul _
    · push Not at hbigT
      have hdef_nn : 0 ≤ defect3Q a := (p.torusBoxOsc_nonneg R _).trans hdef_osc
      have hbad_le : p.badCells R η m B (threeCube d L q a) ≤ s₁ ^ (d.toNat - 1) / c_cell := by
        rw [le_div_iff₀ hc_cell]
        have h1 := p.badCells_le_gammaCube W R η C₂ q m B a
        have h2 : c_cell * p.badCells R η m B (threeCube d L q a) ≤
            p.cubeT W R η C₂ c_cell q m B defect3Q a := by
          unfold Pair.cubeT
          linarith [mul_le_mul_of_nonneg_left h1 hc_cell.le]
        linarith
      have hbad_term : (w ^ d.toNat / (rhoStarConst d * s₁ ^ d.toNat)) *
          p.badCells R η m B (threeCube d L q a) ≤ b / 100 := by
        have h1 : (w ^ d.toNat / (rhoStarConst d * s₁ ^ d.toNat)) *
            p.badCells R η m B (threeCube d L q a) ≤
            (w ^ d.toNat / (rhoStarConst d * c_cell)) / s₁ := by
          calc (w ^ d.toNat / (rhoStarConst d * s₁ ^ d.toNat)) *
                p.badCells R η m B (threeCube d L q a)
              ≤ (w ^ d.toNat / (rhoStarConst d * s₁ ^ d.toNat)) *
                (s₁ ^ (d.toNat - 1) / c_cell) :=
                mul_le_mul_of_nonneg_left hbad_le (by positivity)
            _ = (w ^ d.toNat / (rhoStarConst d * c_cell)) / s₁ := by
                rw [← pow_pred_mul_self d s₁]
                have hs1p : s₁ ^ (d.toNat - 1) ≠ 0 := (pow_pos hs₁_pos _).ne'
                field_simp [hρ.ne', hc_cell.ne', hs₁_pos.ne', hs1p]
        refine h1.trans ?_
        rw [div_le_iff₀ hs₁_pos]
        have hs_ge : 100 * w ^ d.toNat / (rhoStarConst d * c_cell * b) ≤ s₁ :=
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hs₁
        have hmul := mul_le_mul_of_nonneg_left hs_ge (by positivity : 0 ≤ b / 100)
        have heq : (b / 100) * (100 * w ^ d.toNat / (rhoStarConst d * c_cell * b)) =
            w ^ d.toNat / (rhoStarConst d * c_cell) := by
          field_simp [hρ.ne', hc_cell.ne', hb.ne']
        rwa [heq] at hmul
      have hu_diff : |u - p.omegaOcc D a| ≤ b / 50 := by linarith
      have huΩ_lo : b / 12 ≤ p.omegaOcc D a := by
        have := (abs_le.mp hu_diff).2; linarith
      have huΩ_hi : p.omegaOcc D a ≤ 1 - b / 4 := by
        have := (abs_le.mp hu_diff).1; linarith
      obtain ⟨hvol_in, hvol_out⟩ := p.omegaOcc_le_threeCube_vol D ha hR_pos
      set Q3 := threeCube d L q a
      let v₀ := min (((Q3 ∩ p.Ω).card : ℝ) / R ^ d.toNat) (((Q3 \ p.Ω).card : ℝ) / R ^ d.toNat)
      have hv₀_lo : (b / 12) * s₁ ^ d.toNat ≤ v₀ := by
        refine le_min ?_ ?_
        · exact (mul_le_mul_of_nonneg_right huΩ_lo (by positivity)).trans hvol_in
        · have h1 : b / 12 ≤ 1 - p.omegaOcc D a := by linarith
          exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hvol_out
      have h1_le_bs : 1 ≤ (b / 12) * s₁ ^ d.toNat := by
        have hs12 : 12 / b ≤ s₁ := ((le_max_left _ _).trans (le_max_right _ _)).trans hs₁
        have hs_pow : s₁ ≤ s₁ ^ d.toNat := by
          calc s₁ = s₁ ^ 1 := (pow_one s₁).symm
            _ ≤ s₁ ^ d.toNat := pow_le_pow_right₀ hs₁_1 (by cases d <;> decide)
        have h12 : 12 / b ≤ s₁ ^ d.toNat := hs12.trans hs_pow
        have hmul := mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ b / 12)
        have heq : (b / 12) * (12 / b) = 1 := by field_simp [hb.ne']
        rwa [heq] at hmul
      have hR_le_3q : R ≤ 3 * (q : ℝ) := by
        have : 1 ≤ s₁ := hs₁_1
        dsimp [s₁] at this
        have hRq : 1 * R ≤ (q : ℝ) := (le_div_iff₀ hR_pos).mp this
        linarith
      have hosc_lo := hosc3 D.positive h3q p a R hR4 hR_le_3q
      change c_osc * min v₀ (v₀ ^ ((d.toReal - 1) / d.toReal)) ≤ p.torusBoxOsc R Q3 at hosc_lo
      rw [min_self_rpow_of_one_le d (h1_le_bs.trans hv₀_lo)] at hosc_lo
      have hrpow_lo : (1 / 12 : ℝ) * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) ≤
          v₀ ^ ((d.toReal - 1) / d.toReal) := by
        calc (1 / 12 : ℝ) * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1)
            ≤ (1 / 12 : ℝ) ^ ((d.toReal - 1) / d.toReal) *
                b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (rpow_ge_self_of_le_one d (by norm_num) (by norm_num)) hbe_nn) (by positivity)
          _ = ((b / 12) * s₁ ^ d.toNat) ^ ((d.toReal - 1) / d.toReal) := by
              rw [Real.mul_rpow (by positivity) (by positivity), rpow_dim_scale d hs₁_pos,
                show b / 12 = (1 / 12 : ℝ) * b by ring,
                Real.mul_rpow (by norm_num) hb.le]
          _ ≤ v₀ ^ ((d.toReal - 1) / d.toReal) :=
              Real.rpow_le_rpow (by positivity) hv₀_lo he_pos.le
      have hT_ge_def : p.torusBoxOsc R Q3 ≤ p.cubeT W R η C₂ c_cell q m B defect3Q a := by
        unfold Pair.cubeT
        have hgam_nn := p.gammaCube_nonneg W R η C₂ q m B a
        linarith [mul_nonneg hc_cell.le hgam_nn]
      calc c_pay * b ^ ((d.toReal - 1) / d.toReal) * (1 + u) * s₁ ^ (d.toNat - 1)
          ≤ (c_osc / 24) * b ^ ((d.toReal - 1) / d.toReal) * 2 * s₁ ^ (d.toNat - 1) := by
            have hc24 : c_pay ≤ c_osc / 24 := min_le_right _ _
            have h1 : c_pay * b ^ ((d.toReal - 1) / d.toReal) * (1 + u) ≤
                (c_osc / 24) * b ^ ((d.toReal - 1) / d.toReal) * 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hc24 hbe_nn) h1u_le2 h1u_nn
                (mul_nonneg (by positivity) hbe_nn)
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = c_osc * ((1 / 12 : ℝ) * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1)) := by
            ring
        _ ≤ c_osc * v₀ ^ ((d.toReal - 1) / d.toReal) :=
            mul_le_mul_of_nonneg_left hrpow_lo hc_osc.le
        _ ≤ p.cubeT W R η C₂ c_cell q m B defect3Q a := hosc_lo.trans hT_ge_def
  · -- High-density branch: `2 ≤ u`
    have huΩ_le1 := p.omegaOcc_le_one D ha
    have hη_le_quarter : (2 * (30 : ℝ) ^ d.toNat / rhoStarConst d) * η ≤ 1 / 4 := by
      linarith
    have hbad_div_lo : (1 + u) / 4 ≤
        p.badCells R η m B (threeCube d L q a) / (rhoStarConst d * s₁ ^ d.toNat) := by
      linarith
    have hbad_lo : (rhoStarConst d / 4) * (1 + u) * s₁ ^ d.toNat ≤
        p.badCells R η m B (threeCube d L q a) := by
      have hden_pos : 0 < rhoStarConst d * s₁ ^ d.toNat := by positivity
      have h1 := (le_div_iff₀ hden_pos).mp hbad_div_lo
      linarith [show ((1 + u) / 4) * (rhoStarConst d * s₁ ^ d.toNat) =
        (rhoStarConst d / 4) * (1 + u) * s₁ ^ d.toNat by ring]
    have hdef_nn : 0 ≤ defect3Q a := (p.torusBoxOsc_nonneg R _).trans hdef_osc
    have hT_ge_bad : c_cell * p.badCells R η m B (threeCube d L q a) ≤
        p.cubeT W R η C₂ c_cell q m B defect3Q a := by
      unfold Pair.cubeT
      have h1 := p.badCells_le_gammaCube W R η C₂ q m B a
      linarith [mul_le_mul_of_nonneg_left h1 hc_cell.le]
    have hs_c : 4 / (c_cell * rhoStarConst d) ≤ s₁ :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hs₁
    have h1_le_cs : 1 ≤ (c_cell * rhoStarConst d / 4) * s₁ := by
      have hmul := mul_le_mul_of_nonneg_left hs_c (by positivity : 0 ≤ c_cell * rhoStarConst d / 4)
      have heq : (c_cell * rhoStarConst d / 4) * (4 / (c_cell * rhoStarConst d)) = 1 := by
        field_simp [hc_cell.ne', hρ.ne']
      rwa [heq] at hmul
    have hc_le1 : c_pay * b ^ ((d.toReal - 1) / d.toReal) ≤ 1 := by
      have : c_pay ≤ 1 / 2 := min_le_left _ _
      nlinarith
    calc c_pay * b ^ ((d.toReal - 1) / d.toReal) * (1 + u) * s₁ ^ (d.toNat - 1)
        ≤ 1 * (1 + u) * s₁ ^ (d.toNat - 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc_le1 (by linarith)) (by positivity)
      _ ≤ ((c_cell * rhoStarConst d / 4) * s₁) * (1 + u) * s₁ ^ (d.toNat - 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1_le_cs (by linarith)) (by positivity)
      _ = c_cell * ((rhoStarConst d / 4) * (1 + u) * s₁ ^ d.toNat) := by
          rw [← pow_pred_mul_self d s₁]; ring
      _ ≤ c_cell * p.badCells R η m B (threeCube d L q a) :=
          mul_le_mul_of_nonneg_left hbad_lo hc_cell.le
      _ ≤ p.cubeT W R η C₂ c_cell q m B defect3Q a := hT_ge_bad

/-- **Lemma 4.4(b):** If `1 - 2 * b ≤ u` on `Q = cube q a` and `u' ≤ b / 3` on a neighboring
cube `Q' = cube q a'` (`a' ∈ neighborhood d q 1 a`), then `c * s₁ ^ (d - 1) ≤ T_Q + T_{Q'}`. -/
theorem lemma_4_4_b (d : Dim) :
    ∃ c_pay : ℝ, 0 < c_pay ∧
      ∀ b : ℝ, 0 < b → b ≤ 1 / 8 →
        ∃ η_b : ℝ, 0 < η_b ∧
          ∀ (η w c_cell : ℝ), 0 ≤ η → η ≤ η_b → 1 ≤ w → 0 < c_cell →
            ∃ s_min : ℝ, 1 ≤ s_min ∧
              ∀ {L q m : ℕ} [NeZero L], 3 * q ≤ L →
                ∀ (D : Grid d L q) (W : Window) (R C₂ : ℝ)
                  (B : Sites d L → Finset (Sites d L))
                  (p : Pair d L) (defect3Q : Sites d L → ℝ) (a a' : Sites d L),
                  4 ≤ R → s_min ≤ (q : ℝ) / R →
                  0 < m → m ∣ L → R / 8 ≤ (m : ℝ) → (m : ℝ) ≤ w * R →
                  (∀ c ∈ corners d L m, cube m c ⊆ B c) →
                  a ∈ corners d L q → a' ∈ neighborhood d q 1 a →
                  p.torusBoxOsc R (threeCube d L q a) ≤ defect3Q a →
                  0 ≤ defect3Q a' →
                  1 - 2 * b ≤ p.cubeOcc D R a →
                  p.cubeOcc D R a' ≤ b / 3 →
                  c_pay * ((q : ℝ) / R) ^ (d.toNat - 1) ≤
                    p.cubeT W R η C₂ c_cell q m B defect3Q a +
                      p.cubeT W R η C₂ c_cell q m B defect3Q a' := by
  obtain ⟨c_osc, hc_osc, hosc3⟩ := Pair.torusBoxOsc_threeCube_lower d
  have hρ := Sec1.rhoStarConst_pos d
  obtain ⟨he_pos, _⟩ := dim_iso_exp_bounds d
  let c_pay : ℝ := min (1 / 2) (c_osc / 24)
  have hc_pay : 0 < c_pay := lt_min (by norm_num) (by positivity)
  refine ⟨c_pay, hc_pay, fun b hb hb_hi => ?_⟩
  let η_b : ℝ := (rhoStarConst d / (200 * (30 : ℝ) ^ d.toNat)) * b
  have hη_b : 0 < η_b := by unfold η_b; positivity
  refine ⟨η_b, hη_b, fun η w c_cell hη0 hη_le hw1 hc_cell => ?_⟩
  let s_min : ℝ := max 2 (100 * w ^ d.toNat / (rhoStarConst d * c_cell * b))
  have hs_min1 : 1 ≤ s_min := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨s_min, hs_min1, ?_⟩
  intro L q m _ h3q D W R C₂ B p defect3Q a a' hR4 hs₁ hm hmL hm_lo hm_hi hB ha ha'_nb
    hdef_a hdef_a' hu_a hu_a'
  have hR_pos : 0 < R := by linarith
  set s₁ : ℝ := (q : ℝ) / R
  have hs₁_2 : 2 ≤ s₁ := (le_max_left _ _).trans hs₁
  have hs₁_1 : 1 ≤ s₁ := by linarith
  have hs₁_pos : 0 < s₁ := by linarith
  have ha'_cor : a' ∈ corners d L q := neighborhood_subset_corners 1 D.divides ha ha'_nb
  have hTa_nn : 0 ≤ p.cubeT W R η C₂ c_cell q m B defect3Q a := by
    unfold Pair.cubeT
    have h1 : 0 ≤ defect3Q a := (p.torusBoxOsc_nonneg R _).trans hdef_a
    have h2 := p.gammaCube_nonneg W R η C₂ q m B a
    linarith [mul_nonneg hc_cell.le h2]
  have hTa'_nn : 0 ≤ p.cubeT W R η C₂ c_cell q m B defect3Q a' := by
    unfold Pair.cubeT
    have h2 := p.gammaCube_nonneg W R η C₂ q m B a'
    linarith [mul_nonneg hc_cell.le h2]
  by_cases hbig : s₁ ^ (d.toNat - 1) ≤
      p.cubeT W R η C₂ c_cell q m B defect3Q a +
        p.cubeT W R η C₂ c_cell q m B defect3Q a'
  · refine le_trans ?_ hbig
    have hc1 : c_pay ≤ 1 := (min_le_left _ _).trans (by norm_num)
    exact mul_le_of_le_one_left (by positivity) hc1
  · push Not at hbig
    have hη_term : (2 * (30 : ℝ) ^ d.toNat / rhoStarConst d) * η ≤ b / 100 := by
      calc (2 * (30 : ℝ) ^ d.toNat / rhoStarConst d) * η
          ≤ (2 * (30 : ℝ) ^ d.toNat / rhoStarConst d) * η_b :=
            mul_le_mul_of_nonneg_left hη_le (by positivity)
        _ = b / 100 := by
            dsimp [η_b]
            have h30 : (30 : ℝ) ^ d.toNat ≠ 0 := by positivity
            field_simp [hρ.ne', h30]; ring
    have hbad_bound : ∀ z ∈ corners d L q, 0 ≤ defect3Q z →
        p.cubeT W R η C₂ c_cell q m B defect3Q z ≤ s₁ ^ (d.toNat - 1) →
        |p.cubeOcc D R z - p.omegaOcc D z| ≤ b / 50 := by
      intro z hz hdz hTz
      obtain ⟨_, habs_z⟩ :=
        p.cubeOcc_sub_omegaOcc_bounds D hz hR_pos hη0 hw1 hm hmL hm_lo hm_hi hs₁_1 B hB
      have hbad_z : p.badCells R η m B (threeCube d L q z) ≤ s₁ ^ (d.toNat - 1) / c_cell := by
        rw [le_div_iff₀ hc_cell]
        unfold Pair.cubeT at hTz
        have h1 := p.badCells_le_gammaCube W R η C₂ q m B z
        linarith [mul_le_mul_of_nonneg_left h1 hc_cell.le]
      have hbt : (w ^ d.toNat / (rhoStarConst d * s₁ ^ d.toNat)) *
          p.badCells R η m B (threeCube d L q z) ≤ b / 100 := by
        have h1 : (w ^ d.toNat / (rhoStarConst d * s₁ ^ d.toNat)) *
            p.badCells R η m B (threeCube d L q z) ≤
            (w ^ d.toNat / (rhoStarConst d * c_cell)) / s₁ := by
          calc (w ^ d.toNat / (rhoStarConst d * s₁ ^ d.toNat)) *
                p.badCells R η m B (threeCube d L q z)
              ≤ (w ^ d.toNat / (rhoStarConst d * s₁ ^ d.toNat)) *
                (s₁ ^ (d.toNat - 1) / c_cell) :=
                mul_le_mul_of_nonneg_left hbad_z (by positivity)
            _ = (w ^ d.toNat / (rhoStarConst d * c_cell)) / s₁ := by
                rw [← pow_pred_mul_self d s₁]
                have hs1p : s₁ ^ (d.toNat - 1) ≠ 0 := (pow_pos hs₁_pos _).ne'
                field_simp [hρ.ne', hc_cell.ne', hs₁_pos.ne', hs1p]
        refine h1.trans ?_
        rw [div_le_iff₀ hs₁_pos]
        have hs_ge : 100 * w ^ d.toNat / (rhoStarConst d * c_cell * b) ≤ s₁ :=
          (le_max_right _ _).trans hs₁
        have hmul := mul_le_mul_of_nonneg_left hs_ge (by positivity : 0 ≤ b / 100)
        have heq : (b / 100) * (100 * w ^ d.toNat / (rhoStarConst d * c_cell * b)) =
            w ^ d.toNat / (rhoStarConst d * c_cell) := by
          field_simp [hρ.ne', hc_cell.ne', hb.ne']
        rwa [heq] at hmul
      linarith
    have hdiff_a := hbad_bound a ha ((p.torusBoxOsc_nonneg R _).trans hdef_a) (by linarith)
    have hdiff_a' := hbad_bound a' ha'_cor hdef_a' (by linarith)
    have huΩ_a : 1 / 2 ≤ p.omegaOcc D a := by
      have := (abs_le.mp hdiff_a).2; linarith
    have huΩ_a' : p.omegaOcc D a' ≤ 1 / 16 := by
      have := (abs_le.mp hdiff_a').1; linarith
    set Q3 := threeCube d L q a
    have hvol_in : (1 / 2 : ℝ) * s₁ ^ d.toNat ≤ ((Q3 ∩ p.Ω).card : ℝ) / R ^ d.toNat :=
      (mul_le_mul_of_nonneg_right huΩ_a (by positivity)).trans
        (p.omegaOcc_le_threeCube_vol D ha hR_pos).1
    have hvol_out : (1 / 2 : ℝ) * s₁ ^ d.toNat ≤ ((Q3 \ p.Ω).card : ℝ) / R ^ d.toNat := by
      have h2d_le8 : (2 : ℝ) ^ d.toNat ≤ 8 := by cases d <;> norm_num [Dim.toNat]
      have h1 : 1 / 2 ≤ 1 - (2 : ℝ) ^ d.toNat * p.omegaOcc D a' := by
        have hnn := p.omegaOcc_nonneg D a'
        nlinarith
      have h2 := (mul_le_mul_of_nonneg_right h1 (by positivity)).trans
        (p.sdiff_vol_ge_of_omegaOcc_le D ha'_cor hR_pos)
      have hsub_Q3 : cube q a' \ p.Ω ⊆ Q3 \ p.Ω :=
        Finset.sdiff_subset_sdiff (Finset.subset_biUnion_of_mem (cube q) ha'_nb)
          (Finset.Subset.refl _)
      have hcard_le : ((cube q a' \ p.Ω).card : ℝ) ≤ ((Q3 \ p.Ω).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_Q3
      exact h2.trans (div_le_div_of_nonneg_right hcard_le (by positivity))
    let v₀ := min (((Q3 ∩ p.Ω).card : ℝ) / R ^ d.toNat) (((Q3 \ p.Ω).card : ℝ) / R ^ d.toNat)
    have hv₀_lo : (1 / 2 : ℝ) * s₁ ^ d.toNat ≤ v₀ := le_min hvol_in hvol_out
    have h1_le_v₀ : 1 ≤ v₀ := by
      have hs_pow : (2 : ℝ) ≤ s₁ ^ d.toNat := by
        calc (2 : ℝ) ≤ s₁ ^ 1 := by simpa using hs₁_2
          _ ≤ s₁ ^ d.toNat := pow_le_pow_right₀ hs₁_1 (by cases d <;> decide)
      nlinarith
    have hR_le_3q : R ≤ 3 * (q : ℝ) := by
      have hRq : 1 * R ≤ (q : ℝ) := (le_div_iff₀ hR_pos).mp hs₁_1
      linarith
    have hosc_lo := hosc3 D.positive h3q p a R hR4 hR_le_3q
    change c_osc * min v₀ (v₀ ^ ((d.toReal - 1) / d.toReal)) ≤ p.torusBoxOsc R Q3 at hosc_lo
    rw [min_self_rpow_of_one_le d h1_le_v₀] at hosc_lo
    have hrpow_lo : (1 / 2 : ℝ) * s₁ ^ (d.toNat - 1) ≤ v₀ ^ ((d.toReal - 1) / d.toReal) := by
      calc (1 / 2 : ℝ) * s₁ ^ (d.toNat - 1)
          ≤ (1 / 2 : ℝ) ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) :=
            mul_le_mul_of_nonneg_right
              (rpow_ge_self_of_le_one d (by norm_num) (by norm_num)) (by positivity)
        _ = ((1 / 2 : ℝ) * s₁ ^ d.toNat) ^ ((d.toReal - 1) / d.toReal) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), rpow_dim_scale d hs₁_pos]
        _ ≤ v₀ ^ ((d.toReal - 1) / d.toReal) :=
            Real.rpow_le_rpow (by positivity) hv₀_lo he_pos.le
    have hc_le : c_pay ≤ c_osc / 2 :=
      (min_le_right _ _).trans (by linarith)
    have hT_ge : p.torusBoxOsc R Q3 ≤ p.cubeT W R η C₂ c_cell q m B defect3Q a := by
      unfold Pair.cubeT
      linarith [mul_nonneg hc_cell.le (p.gammaCube_nonneg W R η C₂ q m B a)]
    calc c_pay * s₁ ^ (d.toNat - 1)
        ≤ (c_osc / 2) * s₁ ^ (d.toNat - 1) :=
          mul_le_mul_of_nonneg_right hc_le (by positivity)
      _ = c_osc * ((1 / 2 : ℝ) * s₁ ^ (d.toNat - 1)) := by ring
      _ ≤ c_osc * v₀ ^ ((d.toReal - 1) / d.toReal) :=
          mul_le_mul_of_nonneg_left hrpow_lo hc_osc.le
      _ ≤ p.cubeT W R η C₂ c_cell q m B defect3Q a := hosc_lo.trans hT_ge
      _ ≤ p.cubeT W R η C₂ c_cell q m B defect3Q a +
            p.cubeT W R η C₂ c_cell q m B defect3Q a' :=
          le_add_of_nonneg_right hTa'_nn

/-- **Lemma 4.4(c):** Given the explicit Lemma 4.2 local analytic tail inequality
`Tr(χ_Q Γ χ_Q) ≤ C_tail * ((∑_{x ∈ Ω} ϖ'_Q(x)) / R^d + defect3Q(Q))`,
if `u ≤ b / 3` and `1 / 64 ≤ Tr(χ_Q Γ χ_Q)`, then `c_c ≤ T_Q` (with `c_c > 0` depending only on `d`
and `C_tail`) and in particular `c_pay / s₁ ≤ T_Q` (with `c_pay > 0` depending only on `d`). -/
theorem lemma_4_4_c (d : Dim) :
    ∃ c_pay : ℝ, 0 < c_pay ∧
      ∀ b : ℝ, 0 < b → b ≤ 1 / 8 →
        ∃ η_b : ℝ, 0 < η_b ∧
          ∀ C_tail : ℝ, 0 < C_tail →
            ∃ c_const : ℝ, 0 < c_const ∧
              ∀ (η w c_cell : ℝ), 0 ≤ η → η ≤ η_b → 1 ≤ w → 0 < c_cell →
                ∃ s_min : ℝ, 1 ≤ s_min ∧
                  ∀ {L q m : ℕ} [NeZero L], 3 * q ≤ L →
                    ∀ (D : Grid d L q) (W : Window) (R C₂ : ℝ)
                      (B : Sites d L → Finset (Sites d L))
                      (p : Pair d L) (defect3Q : Sites d L → ℝ) (a : Sites d L),
                      4 ≤ R → s_min ≤ (q : ℝ) / R →
                      0 < m → m ∣ L → R / 8 ≤ (m : ℝ) → (m : ℝ) ≤ w * R →
                      (∀ c ∈ corners d L m, cube m c ⊆ B c) →
                      a ∈ corners d L q →
                      p.torusBoxOsc R (threeCube d L q a) ≤ defect3Q a →
                      p.weightedTrace (fun x => D.χ a x ^ 2) ≤
                        C_tail *
                          ((∑ x ∈ p.Ω,
                            torusWeight R (Finset.univ.filter fun z => D.χ a z ≠ 0) x) /
                            R ^ d.toNat + defect3Q a) →
                      p.cubeOcc D R a ≤ b / 3 →
                      1 / 64 ≤ p.weightedTrace (fun x => D.χ a x ^ 2) →
                      c_const ≤ p.cubeT W R η C₂ c_cell q m B defect3Q a ∧
                      c_pay / ((q : ℝ) / R) ≤ p.cubeT W R η C₂ c_cell q m B defect3Q a := by
  obtain ⟨c_osc, hc_osc, hosc3⟩ := Pair.torusBoxOsc_threeCube_lower d
  have hρ := Sec1.rhoStarConst_pos d
  obtain ⟨he_pos, _⟩ := dim_iso_exp_bounds d
  let c_pay : ℝ := min (1 / 2) (c_osc / 24)
  have hc_pay : 0 < c_pay := lt_min (by norm_num) (by positivity)
  refine ⟨c_pay, hc_pay, fun b hb hb_hi => ?_⟩
  let η_b : ℝ := (rhoStarConst d / (200 * (30 : ℝ) ^ d.toNat)) * b
  have hη_b : 0 < η_b := by unfold η_b; positivity
  refine ⟨η_b, hη_b, fun C_tail hC_tail => ?_⟩
  let v_min : ℝ := min (1 / (256 * C_tail)) (1 / 2)
  have hv_min_pos : 0 < v_min := lt_min (by positivity) (by norm_num)
  have hv_min_le1 : v_min ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let c_const : ℝ := min (1 / (128 * C_tail)) (min 1 (c_osc * v_min))
  have hc_const : 0 < c_const := lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  refine ⟨c_const, hc_const, fun η w c_cell hη0 hη_le hw1 hc_cell => ?_⟩
  let s_min : ℝ :=
    max 2 (max (c_pay / c_const)
      (max (512 * C_tail * (405 : ℝ) ^ d.toNat)
        (100 * w ^ d.toNat / (rhoStarConst d * c_cell * b))))
  have hs_min1 : 1 ≤ s_min := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨s_min, hs_min1, ?_⟩
  intro L q m _ h3q D W R C₂ B p defect3Q a hR4 hs₁ hm hmL hm_lo hm_hi hB ha
    hdef_osc htail_ineq hu_hi htr_lo
  have hR_pos : 0 < R := by linarith
  set s₁ : ℝ := (q : ℝ) / R
  have hs₁_2 : 2 ≤ s₁ := (le_max_left _ _).trans hs₁
  have hs₁_1 : 1 ≤ s₁ := by linarith
  have hs₁_pos : 0 < s₁ := by linarith
  suffices hmain : c_const ≤ p.cubeT W R η C₂ c_cell q m B defect3Q a by
    refine ⟨hmain, ?_⟩
    have hs_cc : c_pay / c_const ≤ s₁ :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hs₁
    have hdiv_le : c_pay / s₁ ≤ c_const := by
      rw [div_le_iff₀ hs₁_pos]
      have := (div_le_iff₀ hc_const).mp hs_cc
      linarith
    exact hdiv_le.trans hmain
  have hT_ge_def : defect3Q a ≤ p.cubeT W R η C₂ c_cell q m B defect3Q a := by
    unfold Pair.cubeT
    linarith [mul_nonneg hc_cell.le (p.gammaCube_nonneg W R η C₂ q m B a)]
  by_cases hdef_big : 1 / (128 * C_tail) ≤ defect3Q a
  · exact ((min_le_left _ _).trans hdef_big).trans hT_ge_def
  · push Not at hdef_big
    obtain ⟨A, hA_def⟩ : ∃ A : Finset (Sites d L),
        (Finset.univ.filter fun z => D.χ a z ≠ 0) = A := ⟨_, rfl⟩
    rw [hA_def] at htail_ineq
    have hsum_Ω_lo : 1 / (128 * C_tail) ≤ (∑ x ∈ p.Ω, torusWeight R A x) / R ^ d.toNat := by
      have h1 : 1 / 64 ≤ C_tail * ((∑ x ∈ p.Ω, torusWeight R A x) / R ^ d.toNat + defect3Q a) :=
        htr_lo.trans htail_ineq
      have h2 : C_tail * defect3Q a < 1 / 128 := by
        have hmul := mul_lt_mul_of_pos_left hdef_big hC_tail
        have heq : C_tail * (1 / (128 * C_tail)) = 1 / 128 := by field_simp [hC_tail.ne']
        rwa [heq] at hmul
      have h3 : (1 / 128 : ℝ) / C_tail ≤ (∑ x ∈ p.Ω, torusWeight R A x) / R ^ d.toNat :=
        (div_le_iff₀' hC_tail).mpr (by linarith)
      rwa [div_div] at h3
    set Q3 := threeCube d L q a
    have hvol_in_lo : 1 / (256 * C_tail) ≤ ((Q3 ∩ p.Ω).card : ℝ) / R ^ d.toNat := by
      have hdisj_Q3 : Disjoint (Q3 ∩ p.Ω) (Q3ᶜ ∩ p.Ω) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_compl.mp (Finset.mem_inter.mp hx2).1) (Finset.mem_inter.mp hx1).1
      have hunion_Q3 : (Q3 ∩ p.Ω) ∪ (Q3ᶜ ∩ p.Ω) = p.Ω := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      rw [← hunion_Q3, Finset.sum_union hdisj_Q3, add_div] at hsum_Ω_lo
      have hin_le : (∑ x ∈ Q3 ∩ p.Ω, torusWeight R A x) / R ^ d.toNat ≤
          ((Q3 ∩ p.Ω).card : ℝ) / R ^ d.toNat := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        calc ∑ x ∈ Q3 ∩ p.Ω, torusWeight R A x
            ≤ ∑ _x ∈ Q3 ∩ p.Ω, (1 : ℝ) :=
              Finset.sum_le_sum fun x _ => torusWeight_le_one hR_pos A x
          _ = ((Q3 ∩ p.Ω).card : ℝ) := by simp
      have hout_le : (∑ x ∈ Q3ᶜ ∩ p.Ω, torusWeight R A x) / R ^ d.toNat ≤ 1 / (256 * C_tail) := by
        have hsub_compl : (∑ x ∈ Q3ᶜ ∩ p.Ω, torusWeight R A x) / R ^ d.toNat ≤
            (∑ x ∈ Q3ᶜ, torusWeight R A x) / R ^ d.toNat :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
              fun x _ _ => torusWeight_nonneg hR_pos A x)
            (by positivity)
        have htail_3Q := torusTail_outside_threeCube_le D ha hR_pos hs₁_1
        rw [hA_def] at htail_3Q
        refine (hsub_compl.trans htail_3Q).trans ?_
        have hs_512 : 512 * C_tail * (405 : ℝ) ^ d.toNat ≤ s₁ ^ (2 * d.toNat) := by
          have hs1 : 512 * C_tail * (405 : ℝ) ^ d.toNat ≤ s₁ :=
            ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hs₁
          have hs2 : s₁ ≤ s₁ ^ (2 * d.toNat) := by
            calc s₁ = s₁ ^ 1 := (pow_one s₁).symm
              _ ≤ s₁ ^ (2 * d.toNat) := pow_le_pow_right₀ hs₁_1 (by cases d <;> decide)
          exact hs1.trans hs2
        have hdiv : 2 * (405 : ℝ) ^ d.toNat / s₁ ^ (2 * d.toNat) ≤
            2 * (405 : ℝ) ^ d.toNat / (512 * C_tail * (405 : ℝ) ^ d.toNat) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hs_512
        refine hdiv.trans (le_of_eq ?_)
        have h405 : (405 : ℝ) ^ d.toNat ≠ 0 := by positivity
        field_simp [hC_tail.ne', h405]
        ring
      have hdiff : 1 / (128 * C_tail) - 1 / (256 * C_tail) = 1 / (256 * C_tail) := by
        field_simp [hC_tail.ne']; ring
      linarith
    by_cases hbigT : s₁ ^ (d.toNat - 1) ≤ p.cubeT W R η C₂ c_cell q m B defect3Q a
    · have h1_le : (1 : ℝ) ≤ s₁ ^ (d.toNat - 1) := one_le_pow₀ hs₁_1
      have hc_le1 : c_const ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      exact (hc_le1.trans h1_le).trans hbigT
    · push Not at hbigT
      let v₀ := min (((Q3 ∩ p.Ω).card : ℝ) / R ^ d.toNat) (((Q3 \ p.Ω).card : ℝ) / R ^ d.toNat)
      have hv_min_le_v₀ : v_min ≤ v₀ := by
        refine le_min ((min_le_left _ _).trans hvol_in_lo) ?_
        obtain ⟨_, habs_occ⟩ :=
          p.cubeOcc_sub_omegaOcc_bounds D ha hR_pos hη0 hw1 hm hmL hm_lo hm_hi hs₁_1 B hB
        have hη_term : (2 * (30 : ℝ) ^ d.toNat / rhoStarConst d) * η ≤ b / 100 := by
          calc (2 * (30 : ℝ) ^ d.toNat / rhoStarConst d) * η
              ≤ (2 * (30 : ℝ) ^ d.toNat / rhoStarConst d) * η_b :=
                mul_le_mul_of_nonneg_left hη_le (by positivity)
            _ = b / 100 := by
                dsimp [η_b]
                have h30 : (30 : ℝ) ^ d.toNat ≠ 0 := by positivity
                field_simp [hρ.ne', h30]; ring
        have hdef_nn : 0 ≤ defect3Q a := (p.torusBoxOsc_nonneg R _).trans hdef_osc
        have hbad_le : p.badCells R η m B Q3 ≤ s₁ ^ (d.toNat - 1) / c_cell := by
          rw [le_div_iff₀ hc_cell]
          unfold Pair.cubeT at hbigT
          have h1 := p.badCells_le_gammaCube W R η C₂ q m B a
          linarith [mul_le_mul_of_nonneg_left h1 hc_cell.le]
        have hbad_term : (w ^ d.toNat / (rhoStarConst d * s₁ ^ d.toNat)) *
            p.badCells R η m B Q3 ≤ b / 100 := by
          have h1 : (w ^ d.toNat / (rhoStarConst d * s₁ ^ d.toNat)) *
              p.badCells R η m B Q3 ≤
              (w ^ d.toNat / (rhoStarConst d * c_cell)) / s₁ := by
            calc (w ^ d.toNat / (rhoStarConst d * s₁ ^ d.toNat)) * p.badCells R η m B Q3
                ≤ (w ^ d.toNat / (rhoStarConst d * s₁ ^ d.toNat)) *
                  (s₁ ^ (d.toNat - 1) / c_cell) :=
                  mul_le_mul_of_nonneg_left hbad_le (by positivity)
              _ = (w ^ d.toNat / (rhoStarConst d * c_cell)) / s₁ := by
                  rw [← pow_pred_mul_self d s₁]
                  have hs1p : s₁ ^ (d.toNat - 1) ≠ 0 := (pow_pos hs₁_pos _).ne'
                  field_simp [hρ.ne', hc_cell.ne', hs₁_pos.ne', hs1p]
          refine h1.trans ?_
          rw [div_le_iff₀ hs₁_pos]
          have hs_ge : 100 * w ^ d.toNat / (rhoStarConst d * c_cell * b) ≤ s₁ :=
            ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hs₁
          have hmul := mul_le_mul_of_nonneg_left hs_ge (by positivity : 0 ≤ b / 100)
          have heq : (b / 100) * (100 * w ^ d.toNat / (rhoStarConst d * c_cell * b)) =
              w ^ d.toNat / (rhoStarConst d * c_cell) := by
            field_simp [hρ.ne', hc_cell.ne', hb.ne']
          rwa [heq] at hmul
        have huΩ_hi : p.omegaOcc D a ≤ 1 / 2 := by
          have := (abs_le.mp habs_occ).1; linarith
        have hvol_out := (p.omegaOcc_le_threeCube_vol D ha hR_pos).2
        have hs_pow1 : (1 : ℝ) ≤ s₁ ^ d.toNat := one_le_pow₀ hs₁_1
        have hout_half : 1 / 2 ≤ ((Q3 \ p.Ω).card : ℝ) / R ^ d.toNat := by
          calc (1 / 2 : ℝ) ≤ (1 - p.omegaOcc D a) * 1 := by linarith
            _ ≤ (1 - p.omegaOcc D a) * s₁ ^ d.toNat :=
                mul_le_mul_of_nonneg_left hs_pow1 (by linarith)
            _ ≤ ((Q3 \ p.Ω).card : ℝ) / R ^ d.toNat := hvol_out
        exact (min_le_right _ _).trans hout_half
      have hmin_ge : v_min ≤ min v₀ (v₀ ^ ((d.toReal - 1) / d.toReal)) := by
        refine le_min hv_min_le_v₀ ?_
        exact (rpow_ge_self_of_le_one d hv_min_pos hv_min_le1).trans
          (Real.rpow_le_rpow hv_min_pos.le hv_min_le_v₀ he_pos.le)
      have hR_le_3q : R ≤ 3 * (q : ℝ) := by
        have hRq : 1 * R ≤ (q : ℝ) := (le_div_iff₀ hR_pos).mp hs₁_1
        linarith
      have hosc_lo := hosc3 D.positive h3q p a R hR4 hR_le_3q
      change c_osc * min v₀ (v₀ ^ ((d.toReal - 1) / d.toReal)) ≤ p.torusBoxOsc R Q3 at hosc_lo
      calc c_const ≤ c_osc * v_min := (min_le_right _ _).trans (min_le_right _ _)
        _ ≤ c_osc * min v₀ (v₀ ^ ((d.toReal - 1) / d.toReal)) :=
            mul_le_mul_of_nonneg_left hmin_ge hc_osc.le
        _ ≤ p.torusBoxOsc R Q3 := hosc_lo
        _ ≤ p.cubeT W R η C₂ c_cell q m B defect3Q a := hdef_osc.trans hT_ge_def

/-- **Lemma 4.4 ("Cubes that pay", joint statement of parts (a), (b), and (c)):**
There exist dimensional constants `b_star, c_pay > 0` (`b_star ≤ 1 / 8`) such that for all
`0 < b ≤ b_star`, `0 ≤ η ≤ η(b)`, `w ≥ 1`, `c_cell > 0`, `C_tail > 0`, and `s₁ = q / R ≥ s_min`,
all three paying-cube estimates (a), (b), and (c) hold simultaneously. -/
theorem lemma_4_4 (d : Dim) :
    ∃ b_star c_pay : ℝ, 0 < b_star ∧ b_star ≤ 1 / 8 ∧ 0 < c_pay ∧
      ∀ b : ℝ, 0 < b → b ≤ b_star →
        ∃ η_b : ℝ, 0 < η_b ∧
          ∀ (η w c_cell C_tail : ℝ),
            0 ≤ η → η ≤ η_b → 1 ≤ w → 0 < c_cell → 0 < C_tail →
              ∃ s_min : ℝ, 1 ≤ s_min ∧
                ∀ {L q m : ℕ} [NeZero L], 3 * q ≤ L →
                  ∀ (D : Grid d L q) (W : Window) (R C₂ : ℝ)
                    (B : Sites d L → Finset (Sites d L))
                    (p : Pair d L) (defect3Q : Sites d L → ℝ),
                    4 ≤ R → s_min ≤ (q : ℝ) / R →
                    0 < m → m ∣ L → R / 8 ≤ (m : ℝ) → (m : ℝ) ≤ w * R →
                    (∀ c ∈ corners d L m, cube m c ⊆ B c) →
                    (∀ z ∈ corners d L q, p.torusBoxOsc R (threeCube d L q z) ≤ defect3Q z) →
                    let s₁ := (q : ℝ) / R
                    let T := fun z => p.cubeT W R η C₂ c_cell q m B defect3Q z
                    (∀ a ∈ corners d L q,
                      ((b / 9 ≤ p.cubeOcc D R a ∧ p.cubeOcc D R a ≤ 1 - b / 2) ∨
                        2 ≤ p.cubeOcc D R a) →
                      c_pay * b ^ ((d.toReal - 1) / d.toReal) *
                        (1 + p.cubeOcc D R a) * s₁ ^ (d.toNat - 1) ≤ T a) ∧
                    (∀ a ∈ corners d L q, ∀ a' ∈ neighborhood d q 1 a,
                      1 - 2 * b ≤ p.cubeOcc D R a → p.cubeOcc D R a' ≤ b / 3 →
                      c_pay * s₁ ^ (d.toNat - 1) ≤ T a + T a') ∧
                    (∀ a ∈ corners d L q,
                      p.weightedTrace (fun x => D.χ a x ^ 2) ≤
                        C_tail *
                          ((∑ x ∈ p.Ω,
                            torusWeight R (Finset.univ.filter fun z => D.χ a z ≠ 0) x) /
                            R ^ d.toNat + defect3Q a) →
                      p.cubeOcc D R a ≤ b / 3 →
                      1 / 64 ≤ p.weightedTrace (fun x => D.χ a x ^ 2) →
                      c_pay / s₁ ≤ T a) := by
  obtain ⟨c_a, hc_a, ha_lem⟩ := lemma_4_4_a d
  obtain ⟨c_b, hc_b, hb_lem⟩ := lemma_4_4_b d
  obtain ⟨c_c, hc_c, hc_lem⟩ := lemma_4_4_c d
  let c_pay := min c_a (min c_b c_c)
  have hc_pay : 0 < c_pay := lt_min hc_a (lt_min hc_b hc_c)
  refine ⟨1 / 8, c_pay, by norm_num, le_rfl, hc_pay, fun b hb hb_hi => ?_⟩
  obtain ⟨η_a, hη_a, ha_η⟩ := ha_lem b hb hb_hi
  obtain ⟨η_b, hη_b, hb_η⟩ := hb_lem b hb hb_hi
  obtain ⟨η_c, hη_c, hc_η⟩ := hc_lem b hb hb_hi
  let η_min : ℝ := min η_a (min η_b η_c)
  have hη_min : 0 < η_min := lt_min hη_a (lt_min hη_b hη_c)
  refine ⟨η_min, hη_min, fun η w c_cell C_tail hη0 hη_le hw1 hc_cell hC_tail => ?_⟩
  obtain ⟨s_a, hs_a1, ha_s⟩ := ha_η η w c_cell hη0 (hη_le.trans (min_le_left _ _)) hw1 hc_cell
  obtain ⟨s_b, _, hb_s⟩ :=
    hb_η η w c_cell hη0 (hη_le.trans ((min_le_right _ _).trans (min_le_left _ _))) hw1 hc_cell
  obtain ⟨_, _, hc_ct⟩ := hc_η C_tail hC_tail
  obtain ⟨s_c, _, hc_s⟩ :=
    hc_ct η w c_cell hη0 (hη_le.trans ((min_le_right _ _).trans (min_le_right _ _))) hw1 hc_cell
  let s_min : ℝ := max s_a (max s_b s_c)
  have hs_min1 : 1 ≤ s_min := hs_a1.trans (le_max_left _ _)
  refine ⟨s_min, hs_min1, ?_⟩
  intro L q m _ h3q D W R C₂ B p defect3Q hR4 hs₁ hm hmL hm_lo hm_hi hB hdef_osc
  set s₁ : ℝ := (q : ℝ) / R
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le zero_lt_one (hs_min1.trans hs₁)
  refine ⟨?_, ?_, ?_⟩
  · intro a ha hcond
    have h1 := ha_s h3q D W R C₂ B p defect3Q a hR4 ((le_max_left _ _).trans hs₁)
      hm hmL hm_lo hm_hi hB ha (hdef_osc a ha) hcond
    have hle : c_pay ≤ c_a := min_le_left _ _
    have hnn : 0 ≤ b ^ ((d.toReal - 1) / d.toReal) * (1 + p.cubeOcc D R a) *
        s₁ ^ (d.toNat - 1) := by
      have hu_nn := p.cubeOcc_nonneg D (by linarith : 0 < R) a
      have hb_nn : 0 ≤ b ^ ((d.toReal - 1) / d.toReal) := Real.rpow_nonneg hb.le _
      positivity
    calc c_pay * b ^ ((d.toReal - 1) / d.toReal) * (1 + p.cubeOcc D R a) * s₁ ^ (d.toNat - 1)
        = c_pay * (b ^ ((d.toReal - 1) / d.toReal) * (1 + p.cubeOcc D R a) *
            s₁ ^ (d.toNat - 1)) := by ring
      _ ≤ c_a * (b ^ ((d.toReal - 1) / d.toReal) * (1 + p.cubeOcc D R a) *
            s₁ ^ (d.toNat - 1)) := mul_le_mul_of_nonneg_right hle hnn
      _ = c_a * b ^ ((d.toReal - 1) / d.toReal) * (1 + p.cubeOcc D R a) *
            s₁ ^ (d.toNat - 1) := by ring
      _ ≤ p.cubeT W R η C₂ c_cell q m B defect3Q a := h1
  · intro a ha a' ha' hu_a hu_a'
    have ha'_cor : a' ∈ corners d L q := neighborhood_subset_corners 1 D.divides ha ha'
    have hdef_a' : 0 ≤ defect3Q a' :=
      (p.torusBoxOsc_nonneg R _).trans (hdef_osc a' ha'_cor)
    have h1 := hb_s h3q D W R C₂ B p defect3Q a a' hR4
      (((le_max_left _ _).trans (le_max_right _ _)).trans hs₁)
      hm hmL hm_lo hm_hi hB ha ha' (hdef_osc a ha) hdef_a' hu_a hu_a'
    have hle : c_pay ≤ c_b := (min_le_right _ _).trans (min_le_left _ _)
    exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans h1
  · intro a ha htail hu_a htr_lo
    have h1 := (hc_s h3q D W R C₂ B p defect3Q a hR4
      (((le_max_right _ _).trans (le_max_right _ _)).trans hs₁)
      hm hmL hm_lo hm_hi hB ha (hdef_osc a ha) htail hu_a htr_lo).2
    have hle : c_pay ≤ c_c := (min_le_right _ _).trans (min_le_right _ _)
    exact (div_le_div_of_nonneg_right hle hs₁_pos.le).trans h1

/-! ### Infinite-lattice (`WeakExchange.Excess`) local defect lower bound on `3Q` -/

/-- Direct connection between the pointwise nonnegative local defect `localDefect` on `Lattice d`
(whose `tsum / R^d` equals `WeakExchange.integratedDefect`) and the relative isoperimetric
oscillation lower bound on any lattice cube `Q3 = latBox c₀ (fun _ => 3 * q)`. -/
theorem lattice_threeCube_defect_lower (d : Dim) :
    ∃ c_osc : ℝ, 0 < c_osc ∧
      ∀ (c₀ : Lattice d) (q : ℕ) (R μ : ℝ) (n s : ℕ),
        4 ≤ R → R ≤ 3 * (q : ℝ) →
        ∀ (Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ)
          (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
          (∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) →
          IsAdmissibleGamma Ω χ Γ →
          let Q3 := latBox c₀ fun _ => 3 * q
          let v₀ := min (((Q3 ∩ Ω).card : ℝ) / R ^ d.toNat) (((Q3 \ Ω).card : ℝ) / R ^ d.toNat)
          c_osc * min v₀ (v₀ ^ ((d.toReal - 1) / d.toReal)) ≤
            (∑' x : Lattice d, latWeight R Q3 x * localDefect d R μ n s Ω χ Γ x) /
              R ^ d.toNat := by
  obtain ⟨c_osc, hc_osc, hmag⟩ := magBoxOsc_latBox_lower d
  refine ⟨c_osc, hc_osc, fun c₀ q R μ n s hR4 hR3q Ω χ Γ hχ hΓ => ?_⟩
  have hR_pos : 0 < R := by linarith
  have h1 := hmag c₀ (3 * q) R hR4 (by exact_mod_cast (by push_cast; exact hR3q)) Ω χ
    (fun x hx => hχ x (Finset.mem_inter.mp hx).2)
  exact h1.trans (magBoxOsc_le_weighted_localDefect hR_pos μ n s _ Ω χ hΓ)

/-! ### Lemma 4.5 ("Empty cells next to full cubes"): deterministic and mean bounds -/

private lemma sum_biUnion_le_sum_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (T : Finset α) (F : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ T.biUnion F, f b ≤ ∑ a ∈ T, ∑ b ∈ F a, f b := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hdisj : Disjoint (F a) ((T.biUnion F) \ F a) := by
      rw [Finset.disjoint_left]
      intro b h1 h2; exact (Finset.mem_sdiff.mp h2).2 h1
    have hunion : F a ∪ T.biUnion F = F a ∪ ((T.biUnion F) \ F a) := by
      ext b; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
    rw [hunion, Finset.sum_union hdisj]
    have hsdiff : ∑ b ∈ (T.biUnion F) \ F a, f b ≤ ∑ b ∈ T.biUnion F, f b :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun b _ _ => hf b
    exact add_le_add le_rfl (hsdiff.trans ih)

lemma Pair.badCells_fiveCube_le_sum_threeCube {d : Dim} {L : ℕ} [NeZero L]
    (p : Pair d L) (Ω : Region d L) (R η : ℝ) (q m : ℕ)
    (B : Sites d L → Finset (Sites d L)) (a : Sites d L) :
    p.badCellsAt Ω R η m B (fiveCube d L q a) ≤
      ∑ a' ∈ neighborhood d q 1 a, p.badCellsAt Ω R η m B (threeCube d L q a') := by
  let S5 := (corners d L m).filter fun c =>
    (cube m c ∩ fiveCube d L q a).Nonempty ∧ p.badAt Ω R η (B c)
  let S3 (a' : Sites d L) := (corners d L m).filter fun c =>
    (cube m c ∩ threeCube d L q a').Nonempty ∧ p.badAt Ω R η (B c)
  have hsub : S5 ⊆ (neighborhood d q 1 a).biUnion S3 := by
    intro c hc
    obtain ⟨hc_cor, ⟨x, hx⟩, hbad⟩ := Finset.mem_filter.mp hc
    obtain ⟨hxc, hx5⟩ := Finset.mem_inter.mp hx
    rw [fiveCube_eq_biUnion_threeCube] at hx5
    obtain ⟨a', ha', hx3⟩ := Finset.mem_biUnion.mp hx5
    exact Finset.mem_biUnion.mpr ⟨a', ha',
      Finset.mem_filter.mpr ⟨hc_cor, ⟨x, Finset.mem_inter.mpr ⟨hxc, hx3⟩⟩, hbad⟩⟩
  have hf_nn : ∀ c : Sites d L, 0 ≤ 1 + p.localTrace (B c) :=
    fun c => add_nonneg zero_le_one (p.localTrace_nonneg (B c))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => hf_nn c).trans
    (sum_biUnion_le_sum_of_nonneg (neighborhood d q 1 a) S3 _ hf_nn)

/-- **Lemma 4.5 (deterministic empty-cell volume bound):**
If `0 ≤ η ≤ b` and every cube `Q'` in `3Q` (`a' ∈ neighborhood d q 1 a`) satisfies
`1 - b ≤ p.cubeOcc D R a'` (in particular, whenever all cubes at distance `≤ 2` from `Q` are read
full cubes), then the rescaled volume of the empty cells in `3Q` is bounded by
`C_b * b * s₁^d + C_bad * badCells(5Q)` (and by `C_b * b * s₁^d + C_bad * ∑_{Q' ⊂ 3Q} badCells(3Q')`). -/
theorem lemma_4_5_empty_cells (d : Dim) :
    ∃ C_b C_bad : ℝ, 0 < C_b ∧ 0 < C_bad ∧
      ∀ {L q m : ℕ} [NeZero L] (D : Grid d L q)
        (B : Sites d L → Finset (Sites d L))
        (p : Pair d L) (Ω : Region d L) (R b η : ℝ) (a : Sites d L),
        Ω ⊆ p.Ω → 0 < R → 1 ≤ (q : ℝ) / R →
        0 ≤ b → 0 ≤ η → η ≤ b →
        0 < m → m ∣ L → R / 8 ≤ (m : ℝ) →
        (∀ c ∈ corners d L m, cube m c ⊆ B c) →
        a ∈ corners d L q →
        (∀ a' ∈ neighborhood d q 1 a, 1 - b ≤ p.cubeOcc D R a') →
        let s₁ := (q : ℝ) / R
        let V_emp := ∑ c ∈ (corners d L m).filter (fun c => p.emptyAt Ω R η (B c)),
          ((cube m c ∩ threeCube d L q a).card : ℝ) / R ^ d.toNat
        V_emp ≤ C_b * b * s₁ ^ d.toNat + C_bad * p.badCellsAt Ω R η m B (fiveCube d L q a) ∧
        V_emp ≤ C_b * b * s₁ ^ d.toNat +
          C_bad * ∑ a' ∈ neighborhood d q 1 a, p.badCellsAt Ω R η m B (threeCube d L q a') := by
  have hρ := Sec1.rhoStarConst_pos d
  let C_b : ℝ := (6 : ℝ) ^ d.toNat + (100 : ℝ) ^ d.toNat / rhoStarConst d
  let C_bad : ℝ := (2 : ℝ) ^ d.toNat / rhoStarConst d
  have hC_b : 0 < C_b := by unfold C_b; positivity
  have hC_bad : 0 < C_bad := by unfold C_bad; positivity
  refine ⟨C_b, C_bad, hC_b, hC_bad, ?_⟩
  intro L q m _ D B p Ω R b η a hΩ hR hs₁ hb0 hη0 hηb hm hmL hm_lo hB ha hfull_occ
  set s₁ : ℝ := (q : ℝ) / R
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le zero_lt_one hs₁
  let W_Q (x : Sites d L) : ℝ := ∑ a' ∈ neighborhood d q 1 a, D.χ a' x ^ 2
  have hW0 : ∀ x, 0 ≤ W_Q x := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW1 : ∀ x, W_Q x ≤ 1 := fun x => by
    calc W_Q x ≤ ∑ a' ∈ corners d L q, D.χ a' x ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (neighborhood_subset_corners 1 D.divides ha) (fun _ _ _ => sq_nonneg _)
      _ = 1 := D.partition x
  have hWsupp : ∀ x, x ∉ fiveCube d L q a → W_Q x = 0 := fun x hx =>
    Finset.sum_eq_zero fun a' ha' => by
      by_contra hne
      exact hx (supp_chi_subset_fiveCube D ha ha' (fun h0 => hne (by rw [h0, sq, mul_zero])))
  have hW_on3Q : ∀ x ∈ threeCube d L q a, 1 / (2 : ℝ) ^ d.toNat ≤ W_Q x := by
    intro x hx3
    obtain ⟨a', ha', hxa'⟩ := Finset.mem_biUnion.mp hx3
    have ha'_cor := neighborhood_subset_corners 1 D.divides ha ha'
    exact (D.onCube a' ha'_cor x hxa').trans
      (Finset.single_le_sum (f := fun z => D.χ z x ^ 2) (fun _ _ => sq_nonneg _) ha')
  have hmaster := p.empty_cells_weighted_le hΩ hR hη0 hm hmL B hB (fiveCube d L q a) hW0 hW1 hWsupp
  have hlhs : (rhoStarConst d / (2 : ℝ) ^ d.toNat) *
      (∑ c ∈ (corners d L m).filter (fun c => p.emptyAt Ω R η (B c)),
        ((cube m c ∩ threeCube d L q a).card : ℝ) / R ^ d.toNat) ≤
      (rhoStarConst d / R ^ d.toNat) *
        (∑ c ∈ (corners d L m).filter (fun c => p.emptyAt Ω R η (B c)), ∑ x ∈ cube m c, W_Q x) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    have h1 : ((cube m c ∩ threeCube d L q a).card : ℝ) * (1 / (2 : ℝ) ^ d.toNat) ≤
        ∑ x ∈ cube m c, W_Q x := by
      calc ((cube m c ∩ threeCube d L q a).card : ℝ) * (1 / (2 : ℝ) ^ d.toNat)
          = ∑ _x ∈ cube m c ∩ threeCube d L q a, (1 / (2 : ℝ) ^ d.toNat) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ cube m c ∩ threeCube d L q a, W_Q x :=
            Finset.sum_le_sum fun x hx => hW_on3Q x (Finset.mem_inter.mp hx).2
        _ ≤ ∑ x ∈ cube m c, W_Q x :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
              fun x _ _ => hW0 x
    have hrew : (rhoStarConst d / (2 : ℝ) ^ d.toNat) *
        (((cube m c ∩ threeCube d L q a).card : ℝ) / R ^ d.toNat) =
        (rhoStarConst d / R ^ d.toNat) *
          (((cube m c ∩ threeCube d L q a).card : ℝ) * (1 / (2 : ℝ) ^ d.toNat)) := by
      ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hrhs1 : (rhoStarConst d / R ^ d.toNat) * (∑ x : Sites d L, W_Q x) - p.weightedTrace W_Q ≤
      (3 : ℝ) ^ d.toNat * rhoStarConst d * b * s₁ ^ d.toNat := by
    have hmass_W : ∑ x : Sites d L, W_Q x =
        ∑ a' ∈ neighborhood d q 1 a, (q : ℝ) ^ d.toNat := by
      dsimp [W_Q]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a' ha' =>
        D.mass a' (neighborhood_subset_corners 1 D.divides ha ha')
    have htr_W : p.weightedTrace W_Q =
        ∑ a' ∈ neighborhood d q 1 a, p.weightedTrace (fun x => D.χ a' x ^ 2) := by
      unfold Pair.weightedTrace
      dsimp [W_Q]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hmass_W, htr_W, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm_le : ∀ a' ∈ neighborhood d q 1 a,
        (rhoStarConst d / R ^ d.toNat) * (q : ℝ) ^ d.toNat -
          p.weightedTrace (fun x => D.χ a' x ^ 2) ≤
        rhoStarConst d * b * s₁ ^ d.toNat := by
      intro a' ha'
      have hocc := hfull_occ a' ha'
      unfold Pair.cubeOcc at hocc
      have hden_pos : 0 < rhoStarConst d * s₁ ^ d.toNat := by positivity
      have htr_lo : (1 - b) * (rhoStarConst d * s₁ ^ d.toNat) ≤
          p.weightedTrace (fun x => D.χ a' x ^ 2) := (le_div_iff₀ hden_pos).mp hocc
      have hscale : (rhoStarConst d / R ^ d.toNat) * (q : ℝ) ^ d.toNat =
          rhoStarConst d * s₁ ^ d.toNat := by
        dsimp [s₁]; rw [div_pow]; ring
      linarith
    calc ∑ a' ∈ neighborhood d q 1 a,
          ((rhoStarConst d / R ^ d.toNat) * (q : ℝ) ^ d.toNat -
            p.weightedTrace (fun x => D.χ a' x ^ 2))
        ≤ ∑ _a' ∈ neighborhood d q 1 a, (rhoStarConst d * b * s₁ ^ d.toNat) :=
          Finset.sum_le_sum hterm_le
      _ = ((neighborhood d q 1 a).card : ℝ) * (rhoStarConst d * b * s₁ ^ d.toNat) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 : ℝ) ^ d.toNat * (rhoStarConst d * b * s₁ ^ d.toNat) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hnc := neighborhood_card (d := d) (q := q) (r := 1) a
          exact_mod_cast (by simpa using hnc : (neighborhood d q 1 a).card ≤ 3 ^ d.toNat)
      _ = (3 : ℝ) ^ d.toNat * rhoStarConst d * b * s₁ ^ d.toNat := by ring
  have hrhs2 : η * (((corners d L m).filter fun c =>
      (cube m c ∩ fiveCube d L q a).Nonempty).card : ℝ) ≤
      (50 : ℝ) ^ d.toNat * b * s₁ ^ d.toNat := by
    have hN5 := cells_meeting_nearCube_le_scale (d := d) hm hmL hR hm_lo hs₁ 2 a
    have h50 : ((10 : ℝ) * (2 * ((2 : ℕ) : ℝ) + 1)) = 50 := by norm_num
    dsimp only [fiveCube, s₁] at hN5 ⊢
    rw [h50] at hN5
    calc η * (((corners d L m).filter fun c =>
          (cube m c ∩ nearCube d L q 2 a).Nonempty).card : ℝ)
        ≤ b * ((50 : ℝ) ^ d.toNat * s₁ ^ d.toNat) :=
          mul_le_mul hηb hN5 (Nat.cast_nonneg _) hb0
      _ = (50 : ℝ) ^ d.toNat * b * s₁ ^ d.toNat := by ring
  have hcomb : (rhoStarConst d / (2 : ℝ) ^ d.toNat) *
      (∑ c ∈ (corners d L m).filter (fun c => p.emptyAt Ω R η (B c)),
        ((cube m c ∩ threeCube d L q a).card : ℝ) / R ^ d.toNat) ≤
      ((3 : ℝ) ^ d.toNat * rhoStarConst d + (50 : ℝ) ^ d.toNat) * b * s₁ ^ d.toNat +
        p.badCellsAt Ω R η m B (fiveCube d L q a) := by
    have h1 := hlhs.trans hmaster
    linarith
  have hfirst : (∑ c ∈ (corners d L m).filter (fun c => p.emptyAt Ω R η (B c)),
      ((cube m c ∩ threeCube d L q a).card : ℝ) / R ^ d.toNat) ≤
      C_b * b * s₁ ^ d.toNat + C_bad * p.badCellsAt Ω R η m B (fiveCube d L q a) := by
    have hmul := mul_le_mul_of_nonneg_left hcomb (hC_bad.le)
    have hcancel : C_bad * (rhoStarConst d / (2 : ℝ) ^ d.toNat) = 1 := by
      dsimp [C_bad]
      have h2d : (2 : ℝ) ^ d.toNat ≠ 0 := by positivity
      field_simp [hρ.ne', h2d]
    rw [← mul_assoc, hcancel, one_mul] at hmul
    refine hmul.trans (le_of_eq ?_)
    dsimp [C_b, C_bad]
    have h6 : (2 : ℝ) ^ d.toNat * (3 : ℝ) ^ d.toNat = (6 : ℝ) ^ d.toNat := by
      rw [← mul_pow]; norm_num
    have h100 : (2 : ℝ) ^ d.toNat * (50 : ℝ) ^ d.toNat = (100 : ℝ) ^ d.toNat := by
      rw [← mul_pow]; norm_num
    field_simp [hρ.ne']
    linear_combination (rhoStarConst d * b * s₁ ^ d.toNat) * h6 + (b * s₁ ^ d.toNat) * h100
  refine ⟨hfirst, hfirst.trans (add_le_add le_rfl ?_)⟩
  exact mul_le_mul_of_nonneg_left
    (p.badCells_fiveCube_le_sum_threeCube Ω R η q m B a) hC_bad.le

/-- **Lemma 4.5 in expectation (`V_∅(Q) ≤ C b s₁^d + C ∑_{Q' ⊂ 3Q} β(Q')`):**
Over any finite probability ensemble `π : Law ι` of one-body pairs `p : ι → Pair d L`, if the
mean smoothed density on every cube `Q' ⊂ 3Q` satisfies `1 - b ≤ π.mean (fun i => (p i).cubeOcc D R a')`
(in particular if `1 - b ≤ (p i).cubeOcc D R a'` for every `i` with `0 < π.weight i`), then the
mean empty-cell volume in `3Q` is at most `C_b * b * s₁^d + C_bad * ∑_{Q' ⊂ 3Q} β(Q')`. -/
theorem lemma_4_5_mean (d : Dim) :
    ∃ C_b C_bad : ℝ, 0 < C_b ∧ 0 < C_bad ∧
      ∀ {ι : Type} [Fintype ι] (π : Law ι)
        {L q m : ℕ} [NeZero L] (D : Grid d L q)
        (B : Sites d L → Finset (Sites d L))
        (p : ι → Pair d L) (Ω : ι → Region d L) (R b η : ℝ) (a : Sites d L),
        (∀ i, Ω i ⊆ (p i).Ω) → 0 < R → 1 ≤ (q : ℝ) / R →
        0 ≤ b → 0 ≤ η → η ≤ b →
        0 < m → m ∣ L → R / 8 ≤ (m : ℝ) →
        (∀ c ∈ corners d L m, cube m c ⊆ B c) →
        a ∈ corners d L q →
        (∀ a' ∈ neighborhood d q 1 a, 1 - b ≤ π.mean (fun i => (p i).cubeOcc D R a')) →
        let s₁ := (q : ℝ) / R
        let V_emp := π.mean fun i =>
          ∑ c ∈ (corners d L m).filter (fun c => (p i).emptyAt (Ω i) R η (B c)),
            ((cube m c ∩ threeCube d L q a).card : ℝ) / R ^ d.toNat
        let β := fun a' => π.mean fun i => (p i).badCellsAt (Ω i) R η m B (threeCube d L q a')
        V_emp ≤ C_b * b * s₁ ^ d.toNat + C_bad * ∑ a' ∈ neighborhood d q 1 a, β a' := by
  have hρ := Sec1.rhoStarConst_pos d
  let C_b : ℝ := (6 : ℝ) ^ d.toNat + (100 : ℝ) ^ d.toNat / rhoStarConst d
  let C_bad : ℝ := (2 : ℝ) ^ d.toNat / rhoStarConst d
  have hC_b : 0 < C_b := by unfold C_b; positivity
  have hC_bad : 0 < C_bad := by unfold C_bad; positivity
  refine ⟨C_b, C_bad, hC_b, hC_bad, ?_⟩
  intro ι _ π L q m _ D B p Ω R b η a hΩ hR hs₁ hb0 hη0 hηb hm hmL hm_lo hB ha hmean_occ
  set s₁ : ℝ := (q : ℝ) / R
  let W_Q (x : Sites d L) : ℝ := ∑ a' ∈ neighborhood d q 1 a, D.χ a' x ^ 2
  have hW0 : ∀ x, 0 ≤ W_Q x := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW1 : ∀ x, W_Q x ≤ 1 := fun x => by
    calc W_Q x ≤ ∑ a' ∈ corners d L q, D.χ a' x ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (neighborhood_subset_corners 1 D.divides ha) (fun _ _ _ => sq_nonneg _)
      _ = 1 := D.partition x
  have hWsupp : ∀ x, x ∉ fiveCube d L q a → W_Q x = 0 := fun x hx =>
    Finset.sum_eq_zero fun a' ha' => by
      by_contra hne
      exact hx (supp_chi_subset_fiveCube D ha ha' (fun h0 => hne (by rw [h0, sq, mul_zero])))
  have hW_on3Q : ∀ x ∈ threeCube d L q a, 1 / (2 : ℝ) ^ d.toNat ≤ W_Q x := by
    intro x hx3
    obtain ⟨a', ha', hxa'⟩ := Finset.mem_biUnion.mp hx3
    have ha'_cor := neighborhood_subset_corners 1 D.divides ha ha'
    exact (D.onCube a' ha'_cor x hxa').trans
      (Finset.single_le_sum (f := fun z => D.χ z x ^ 2) (fun _ _ => sq_nonneg _) ha')
  have hN5 : η * (((corners d L m).filter fun c =>
      (cube m c ∩ fiveCube d L q a).Nonempty).card : ℝ) ≤
      (50 : ℝ) ^ d.toNat * b * s₁ ^ d.toNat := by
    have h1 := cells_meeting_nearCube_le_scale (d := d) hm hmL hR hm_lo hs₁ 2 a
    have h50 : ((10 : ℝ) * (2 * ((2 : ℕ) : ℝ) + 1)) = 50 := by norm_num
    dsimp only [fiveCube, s₁] at h1 ⊢
    rw [h50] at h1
    calc η * (((corners d L m).filter fun c =>
          (cube m c ∩ nearCube d L q 2 a).Nonempty).card : ℝ)
        ≤ b * ((50 : ℝ) ^ d.toNat * s₁ ^ d.toNat) :=
          mul_le_mul hηb h1 (Nat.cast_nonneg _) hb0
      _ = (50 : ℝ) ^ d.toNat * b * s₁ ^ d.toNat := by ring
  have hper_i : ∀ i : ι,
      (rhoStarConst d / (2 : ℝ) ^ d.toNat) *
        (∑ c ∈ (corners d L m).filter (fun c => (p i).emptyAt (Ω i) R η (B c)),
          ((cube m c ∩ threeCube d L q a).card : ℝ) / R ^ d.toNat) ≤
      (∑ a' ∈ neighborhood d q 1 a,
        (rhoStarConst d * s₁ ^ d.toNat) * (1 - (p i).cubeOcc D R a')) +
        (50 : ℝ) ^ d.toNat * b * s₁ ^ d.toNat +
        ∑ a' ∈ neighborhood d q 1 a, (p i).badCellsAt (Ω i) R η m B (threeCube d L q a') := by
    intro i
    have hmaster := (p i).empty_cells_weighted_le (hΩ i) hR hη0 hm hmL B hB
      (fiveCube d L q a) hW0 hW1 hWsupp
    have hlhs : (rhoStarConst d / (2 : ℝ) ^ d.toNat) *
        (∑ c ∈ (corners d L m).filter (fun c => (p i).emptyAt (Ω i) R η (B c)),
          ((cube m c ∩ threeCube d L q a).card : ℝ) / R ^ d.toNat) ≤
        (rhoStarConst d / R ^ d.toNat) *
          (∑ c ∈ (corners d L m).filter (fun c => (p i).emptyAt (Ω i) R η (B c)),
            ∑ x ∈ cube m c, W_Q x) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      have h1 : ((cube m c ∩ threeCube d L q a).card : ℝ) * (1 / (2 : ℝ) ^ d.toNat) ≤
          ∑ x ∈ cube m c, W_Q x := by
        calc ((cube m c ∩ threeCube d L q a).card : ℝ) * (1 / (2 : ℝ) ^ d.toNat)
            = ∑ _x ∈ cube m c ∩ threeCube d L q a, (1 / (2 : ℝ) ^ d.toNat) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ cube m c ∩ threeCube d L q a, W_Q x :=
              Finset.sum_le_sum fun x hx => hW_on3Q x (Finset.mem_inter.mp hx).2
          _ ≤ ∑ x ∈ cube m c, W_Q x :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
                fun x _ _ => hW0 x
      have hrew : (rhoStarConst d / (2 : ℝ) ^ d.toNat) *
          (((cube m c ∩ threeCube d L q a).card : ℝ) / R ^ d.toNat) =
          (rhoStarConst d / R ^ d.toNat) *
            (((cube m c ∩ threeCube d L q a).card : ℝ) * (1 / (2 : ℝ) ^ d.toNat)) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hdiff_eq : (rhoStarConst d / R ^ d.toNat) * (∑ x : Sites d L, W_Q x) -
        (p i).weightedTrace W_Q =
        ∑ a' ∈ neighborhood d q 1 a,
          (rhoStarConst d * s₁ ^ d.toNat) * (1 - (p i).cubeOcc D R a') := by
      have hmass_W : ∑ x : Sites d L, W_Q x =
          ∑ a' ∈ neighborhood d q 1 a, (q : ℝ) ^ d.toNat := by
        dsimp [W_Q]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a' ha' =>
          D.mass a' (neighborhood_subset_corners 1 D.divides ha ha')
      have htr_W : (p i).weightedTrace W_Q =
          ∑ a' ∈ neighborhood d q 1 a, (p i).weightedTrace (fun x => D.χ a' x ^ 2) := by
        unfold Pair.weightedTrace; dsimp [W_Q]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      rw [hmass_W, htr_W, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a' _ => ?_
      unfold Pair.cubeOcc
      have hden_ne : rhoStarConst d * s₁ ^ d.toNat ≠ 0 := by
        have hs1_pos : 0 < s₁ := lt_of_lt_of_le zero_lt_one hs₁
        positivity
      dsimp [s₁] at hden_ne ⊢
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hden_ne, div_pow]
      ring
    have hbad5 := (p i).badCells_fiveCube_le_sum_threeCube (Ω i) R η q m B a
    linarith [hlhs.trans hmaster]
  have hmean_ineq := π.mean_le fun i _ => hper_i i
  rw [π.mean_scale, π.mean_add, π.mean_add, π.mean_const, π.mean_sum, π.mean_sum] at hmean_ineq
  have hmean1 : (∑ a' ∈ neighborhood d q 1 a,
      π.mean (fun i => (rhoStarConst d * s₁ ^ d.toNat) * (1 - (p i).cubeOcc D R a'))) ≤
      (3 : ℝ) ^ d.toNat * rhoStarConst d * b * s₁ ^ d.toNat := by
    have hterm : ∀ a' ∈ neighborhood d q 1 a,
        π.mean (fun i => (rhoStarConst d * s₁ ^ d.toNat) * (1 - (p i).cubeOcc D R a')) ≤
        rhoStarConst d * b * s₁ ^ d.toNat := by
      intro a' ha'
      rw [π.mean_scale]
      have hsub : π.mean (fun i => 1 - (p i).cubeOcc D R a') =
          1 - π.mean (fun i => (p i).cubeOcc D R a') := by
        have h1 : (fun i => 1 - (p i).cubeOcc D R a') =
            fun i => (1 : ℝ) + (-1) * (p i).cubeOcc D R a' := by funext i; ring
        rw [h1, π.mean_add, π.mean_const, π.mean_scale]
        ring
      rw [hsub]
      have hocc := hmean_occ a' ha'
      have hs1_nn : 0 ≤ s₁ ^ d.toNat := by
        have : 0 < s₁ := lt_of_lt_of_le zero_lt_one hs₁; positivity
      calc (rhoStarConst d * s₁ ^ d.toNat) * (1 - π.mean (fun i => (p i).cubeOcc D R a'))
          ≤ (rhoStarConst d * s₁ ^ d.toNat) * b :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = rhoStarConst d * b * s₁ ^ d.toNat := by ring
    calc (∑ a' ∈ neighborhood d q 1 a,
          π.mean (fun i => (rhoStarConst d * s₁ ^ d.toNat) * (1 - (p i).cubeOcc D R a')))
        ≤ ∑ _a' ∈ neighborhood d q 1 a, (rhoStarConst d * b * s₁ ^ d.toNat) :=
          Finset.sum_le_sum hterm
      _ = ((neighborhood d q 1 a).card : ℝ) * (rhoStarConst d * b * s₁ ^ d.toNat) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 : ℝ) ^ d.toNat * (rhoStarConst d * b * s₁ ^ d.toNat) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hnc := neighborhood_card (d := d) (q := q) (r := 1) a
          exact_mod_cast (by simpa using hnc : (neighborhood d q 1 a).card ≤ 3 ^ d.toNat)
      _ = (3 : ℝ) ^ d.toNat * rhoStarConst d * b * s₁ ^ d.toNat := by ring
  have hcomb : (rhoStarConst d / (2 : ℝ) ^ d.toNat) *
      π.mean (fun i => ∑ c ∈ (corners d L m).filter (fun c => (p i).emptyAt (Ω i) R η (B c)),
        ((cube m c ∩ threeCube d L q a).card : ℝ) / R ^ d.toNat) ≤
      ((3 : ℝ) ^ d.toNat * rhoStarConst d + (50 : ℝ) ^ d.toNat) * b * s₁ ^ d.toNat +
        ∑ a' ∈ neighborhood d q 1 a,
          π.mean (fun i => (p i).badCellsAt (Ω i) R η m B (threeCube d L q a')) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb hC_bad.le
  have hcancel : C_bad * (rhoStarConst d / (2 : ℝ) ^ d.toNat) = 1 := by
    dsimp [C_bad]
    have h2d : (2 : ℝ) ^ d.toNat ≠ 0 := by positivity
    field_simp [hρ.ne', h2d]
  rw [← mul_assoc, hcancel, one_mul] at hmul
  refine hmul.trans (le_of_eq ?_)
  dsimp [C_b, C_bad]
  have h6 : (2 : ℝ) ^ d.toNat * (3 : ℝ) ^ d.toNat = (6 : ℝ) ^ d.toNat := by
    rw [← mul_pow]; norm_num
  have h100 : (2 : ℝ) ^ d.toNat * (50 : ℝ) ^ d.toNat = (100 : ℝ) ^ d.toNat := by
    rw [← mul_pow]; norm_num
  field_simp [hρ.ne']
  linear_combination (rhoStarConst d * b * s₁ ^ d.toNat) * h6 + (b * s₁ ^ d.toNat) * h100

/-- The empty volume estimate with the uncompressed density and a separate
low-exchange site set contained in the supporting lines. -/
theorem raw_empty_bound (d : Dim) :
    ∃ C_b C_bad : ℝ, 0 < C_b ∧ 0 < C_bad ∧
      ∀ {L q : ℕ} [NeZero L] (D : Grid d L q)
        {R w : ℝ} (K : Cells d L R w)
        (p : Pair d L) (Ω : Region d L) (b η : ℝ) (a : Sites d L),
        Ω ⊆ p.Ω → 0 < R → 1 ≤ w → w ≤ 3 * ((q : ℝ) / R) →
        0 ≤ b → 0 ≤ η → η ≤ b →
        a ∈ corners d L q →
        (∀ a' ∈ neighborhood d q 1 a, 1 - b ≤ p.cubeOcc D R a') →
        let s₁ := (q : ℝ) / R
        K.rawEmptyVolume η p Ω (enlarged d L q a) ≤
          C_b * b * s₁ ^ d.toNat +
            C_bad * ∑ a' ∈ neighborhood d q 1 a, K.rawBadCharge η p Ω (enlarged d L q a') := by
  have hρ := Sec1.rhoStarConst_pos d
  let C_b : ℝ := (6 : ℝ) ^ d.toNat + (144 : ℝ) ^ d.toNat / rhoStarConst d
  let C_bad : ℝ := (2 : ℝ) ^ d.toNat / rhoStarConst d
  have hC_b : 0 < C_b := by unfold C_b; positivity
  have hC_bad : 0 < C_bad := by unfold C_bad; positivity
  refine ⟨C_b, C_bad, hC_b, hC_bad, ?_⟩
  intro L q _ D R w K p Ω b η a hΩ hR hw1 hw_s₁ hb0 hη0 hηb ha hfull_occ
  set s₁ : ℝ := (q : ℝ) / R
  have hs₁_pos : 0 < s₁ := by linarith
  have hw_pos : 0 < w := lt_of_lt_of_le zero_lt_one hw1
  let W_Q (x : Sites d L) : ℝ := ∑ a' ∈ neighborhood d q 1 a, D.χ a' x ^ 2
  have hW0 : ∀ x, 0 ≤ W_Q x := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW1 : ∀ x, W_Q x ≤ 1 := fun x => by
    calc W_Q x ≤ ∑ a' ∈ corners d L q, D.χ a' x ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (neighborhood_subset_corners 1 D.divides ha) (fun _ _ _ => sq_nonneg _)
      _ = 1 := D.partition x
  have hW_on3Q : ∀ x ∈ enlarged d L q a, 1 / (2 : ℝ) ^ d.toNat ≤ W_Q x := by
    rw [enlarged_eq_threeCube D.positive D.divides ha]
    intro x hx3
    obtain ⟨a', ha', hxa'⟩ := Finset.mem_biUnion.mp hx3
    have ha'_cor := neighborhood_subset_corners 1 D.divides ha ha'
    exact (D.onCube a' ha'_cor x hxa').trans
      (Finset.single_le_sum (f := fun z => D.χ z x ^ 2) (fun _ _ => sq_nonneg _) ha')
  let activeZ := (neighborhood d q 1 a).biUnion fun a' => K.inside (enlarged d L q a')
  have hactive_sub_origins : activeZ ⊆ K.origins := by
    intro z hz
    obtain ⟨a', _, hza'⟩ := Finset.mem_biUnion.mp hz
    exact (Finset.mem_filter.mp hza').1
  have hinside_sub_active : K.inside (enlarged d L q a) ⊆ activeZ :=
    Finset.subset_biUnion_of_mem (fun a' => K.inside (enlarged d L q a'))
      (mem_neighborhood_self q 1 a)
  have hzero_off : ∀ z ∈ K.origins, z ∉ activeZ → ∀ x ∈ K.box z, W_Q x = 0 := by
    intro z hz hnot x hxz
    refine Finset.sum_eq_zero fun a' ha' => ?_
    by_contra hne
    have hχ : D.χ a' x ≠ 0 := fun h0 => hne (by rw [h0, sq, mul_zero])
    have ha'_cor := neighborhood_subset_corners 1 D.divides ha ha'
    have hsub_enl := K.box_subset_enlarged_of_chi_ne_zero D ha'_cor hR hw_s₁ hxz hχ
    exact hnot (Finset.mem_biUnion.mpr ⟨a', ha', Finset.mem_filter.mpr ⟨hz, hsub_enl⟩⟩)
  let cellVal (z : Sites d L) : ℝ :=
    ∑ x ∈ K.box z, W_Q x * (rhoStarConst d / R ^ d.toNat - ∑ s : Fin 2, (p.Γ (x, s) (x, s)).re)
  have htot_eq : (rhoStarConst d / R ^ d.toNat) * (∑ x : Sites d L, W_Q x) - p.weightedTrace W_Q =
      ∑ z ∈ activeZ, cellVal z := by
    unfold Pair.weightedTrace
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have h1 : (∑ x : Sites d L, ((rhoStarConst d / R ^ d.toNat) * W_Q x -
        W_Q x * ∑ s : Fin 2, (p.Γ (x, s) (x, s)).re)) =
        ∑ z ∈ K.origins, cellVal z := by
      rw [K.sum_univ_eq_sum_origins]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]
    symm
    exact Finset.sum_subset hactive_sub_origins fun z hz hnot =>
      Finset.sum_eq_zero fun x hx => by simp [hzero_off z hz hnot x hx]
  have hcell_lo : ∀ z ∈ activeZ,
      (rhoStarConst d / R ^ d.toNat) *
          (if z ∈ K.inside (enlarged d L q a) ∧ p.emptyAt Ω R η (K.large z)
           then ∑ x ∈ K.box z, W_Q x else 0) ≤
        cellVal z + (if p.badAt Ω R η (K.large z) then 0 else η) +
          (if p.badAt Ω R η (K.large z) then 1 + p.localTrace (K.large z) else 0) := by
    intro z hzA
    have hcv_split : cellVal z =
        (rhoStarConst d / R ^ d.toNat) * (∑ x ∈ K.box z, W_Q x) -
          ∑ x ∈ K.box z, W_Q x * ∑ s : Fin 2, (p.Γ (x, s) (x, s)).re := by
      dsimp [cellVal]; simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm]
    have hKL := K.box_subset_large hR hw_pos z
    have hγ_tr : ∑ x ∈ K.box z, W_Q x * ∑ s : Fin 2, (p.Γ (x, s) (x, s)).re ≤
        p.localTrace (K.large z) := by
      calc ∑ x ∈ K.box z, W_Q x * ∑ s : Fin 2, (p.Γ (x, s) (x, s)).re
          ≤ ∑ x ∈ K.box z, 1 * ∑ s : Fin 2, (p.Γ (x, s) (x, s)).re :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hW1 x) (p.site_density_nonneg x)
        _ = p.localTrace (K.box z) := by simp [Pair.localTrace]
        _ ≤ p.localTrace (K.large z) := p.localTrace_mono hKL
    by_cases hemp : p.emptyAt Ω R η (K.large z)
    · have hnbad : ¬ p.badAt Ω R η (K.large z) := fun hb => hb.2 hemp
      rw [ite_eq_right hnbad, ite_eq_right hnbad, hcv_split]
      have hle_η := hγ_tr.trans hemp.2
      have hW_nn : 0 ≤ (rhoStarConst d / R ^ d.toNat) * (∑ x ∈ K.box z, W_Q x) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hW0 x)
      split_ifs <;> linarith
    · have hnot_both : ¬ (z ∈ K.inside (enlarged d L q a) ∧ p.emptyAt Ω R η (K.large z)) :=
        fun h => hemp h.2
      rw [ite_eq_right hnot_both, mul_zero]
      by_cases hfull : p.fullAt Ω R η (K.large z)
      · have hnbad : ¬ p.badAt Ω R η (K.large z) := fun hb => hb.1 hfull
        rw [ite_eq_right hnbad, ite_eq_right hnbad, hcv_split]
        have habs := abs_le.mp (p.full_cell_gamma_sub_rhoStar_abs_le hR hKL (p.full_of_fullAt hΩ hR hfull)
          (fun x _ => hW0 x) (fun x _ => hW1 x))
        linarith
      · have hbad : p.badAt Ω R η (K.large z) := ⟨hfull, hemp⟩
        rw [ite_eq_left hbad, ite_eq_left hbad, hcv_split]
        have hW_nn : 0 ≤ (rhoStarConst d / R ^ d.toNat) * (∑ x ∈ K.box z, W_Q x) :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hW0 x)
        linarith
  have hlhs : (rhoStarConst d / (2 : ℝ) ^ d.toNat) * K.rawEmptyVolume η p Ω (enlarged d L q a) ≤
      ∑ z ∈ activeZ, (rhoStarConst d / R ^ d.toNat) *
        (if z ∈ K.inside (enlarged d L q a) ∧ p.emptyAt Ω R η (K.large z)
         then ∑ x ∈ K.box z, W_Q x else 0) := by
    unfold Cells.rawEmptyVolume
    have hrestrict :
        ∑ z ∈ activeZ, (rhoStarConst d / R ^ d.toNat) *
          (if z ∈ K.inside (enlarged d L q a) ∧ p.emptyAt Ω R η (K.large z)
           then ∑ x ∈ K.box z, W_Q x else 0) =
        ∑ z ∈ K.inside (enlarged d L q a), (rhoStarConst d / R ^ d.toNat) *
          (if p.emptyAt Ω R η (K.large z) then ∑ x ∈ K.box z, W_Q x else 0) := by
      have hr1 : ∑ z ∈ activeZ, (rhoStarConst d / R ^ d.toNat) *
            (if z ∈ K.inside (enlarged d L q a) ∧ p.emptyAt Ω R η (K.large z)
             then ∑ x ∈ K.box z, W_Q x else 0) =
          ∑ z ∈ K.inside (enlarged d L q a), (rhoStarConst d / R ^ d.toNat) *
            (if z ∈ K.inside (enlarged d L q a) ∧ p.emptyAt Ω R η (K.large z)
             then ∑ x ∈ K.box z, W_Q x else 0) := by
        symm
        refine Finset.sum_subset hinside_sub_active fun z _ hz_not_in => ?_
        have : ¬ (z ∈ K.inside (enlarged d L q a) ∧ p.emptyAt Ω R η (K.large z)) :=
          fun h => hz_not_in h.1
        rw [ite_eq_right this, mul_zero]
      refine hr1.trans (Finset.sum_congr rfl fun z hz => ?_)
      congr 1
      by_cases he : p.emptyAt Ω R η (K.large z)
      · rw [ite_eq_left he, ite_eq_left ⟨hz, he⟩]
      · rw [ite_eq_right he, ite_eq_right (fun h => he h.2)]
    rw [hrestrict, Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    by_cases he : p.emptyAt Ω R η (K.large z)
    · rw [ite_eq_left he, ite_eq_left he]
      have hz_sub : K.box z ⊆ enlarged d L q a := (Finset.mem_filter.mp hz).2
      have h1 : ((K.box z).card : ℝ) * (1 / (2 : ℝ) ^ d.toNat) ≤ ∑ x ∈ K.box z, W_Q x := by
        calc ((K.box z).card : ℝ) * (1 / (2 : ℝ) ^ d.toNat)
            = ∑ _x ∈ K.box z, (1 / (2 : ℝ) ^ d.toNat) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ K.box z, W_Q x := Finset.sum_le_sum fun x hx => hW_on3Q x (hz_sub hx)
      unfold vol
      have hrew : (rhoStarConst d / (2 : ℝ) ^ d.toNat) * (((K.box z).card : ℝ) / R ^ d.toNat) =
          (rhoStarConst d / R ^ d.toNat) * (((K.box z).card : ℝ) * (1 / (2 : ℝ) ^ d.toNat)) := by
        ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    · rw [ite_eq_right he, ite_eq_right he, mul_zero, mul_zero]
  have hactive_card : (activeZ.card : ℝ) ≤ (72 : ℝ) ^ d.toNat * s₁ ^ d.toNat := by
    have h1 : (activeZ.card : ℝ) ≤
        ∑ a' ∈ neighborhood d q 1 a, ((K.inside (enlarged d L q a')).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine h1.trans ?_
    calc ∑ a' ∈ neighborhood d q 1 a, ((K.inside (enlarged d L q a')).card : ℝ)
        ≤ ∑ _a' ∈ neighborhood d q 1 a, ((24 : ℝ) ^ d.toNat * s₁ ^ d.toNat) :=
          Finset.sum_le_sum fun a' ha' =>
            K.inside_enlarged_card_le D.positive D.divides
              (neighborhood_subset_corners 1 D.divides ha ha') hR hw1
      _ = ((neighborhood d q 1 a).card : ℝ) * ((24 : ℝ) ^ d.toNat * s₁ ^ d.toNat) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 : ℝ) ^ d.toNat * ((24 : ℝ) ^ d.toNat * s₁ ^ d.toNat) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hnc := neighborhood_card (d := d) (q := q) (r := 1) a
          exact_mod_cast (by simpa using hnc : (neighborhood d q 1 a).card ≤ 3 ^ d.toNat)
      _ = (72 : ℝ) ^ d.toNat * s₁ ^ d.toNat := by
          rw [← mul_assoc, ← mul_pow]; norm_num
  have hbad_active :
      ∑ z ∈ activeZ, (if p.badAt Ω R η (K.large z) then 1 + p.localTrace (K.large z) else 0) ≤
      ∑ a' ∈ neighborhood d q 1 a, K.rawBadCharge η p Ω (enlarged d L q a') := by
    unfold Cells.rawBadCharge
    exact sum_biUnion_le_sum_of_nonneg (neighborhood d q 1 a)
      (fun a' => K.inside (enlarged d L q a')) _
      (fun z => by split_ifs <;> [exact add_nonneg zero_le_one (p.localTrace_nonneg _); exact le_rfl])
  have hrhs1 : (rhoStarConst d / R ^ d.toNat) * (∑ x : Sites d L, W_Q x) - p.weightedTrace W_Q ≤
      (3 : ℝ) ^ d.toNat * rhoStarConst d * b * s₁ ^ d.toNat := by
    have hmass_W : ∑ x : Sites d L, W_Q x =
        ∑ a' ∈ neighborhood d q 1 a, (q : ℝ) ^ d.toNat := by
      dsimp [W_Q]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a' ha' =>
        D.mass a' (neighborhood_subset_corners 1 D.divides ha ha')
    have htr_W : p.weightedTrace W_Q =
        ∑ a' ∈ neighborhood d q 1 a, p.weightedTrace (fun x => D.χ a' x ^ 2) := by
      unfold Pair.weightedTrace; dsimp [W_Q]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    rw [hmass_W, htr_W, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm_le : ∀ a' ∈ neighborhood d q 1 a,
        (rhoStarConst d / R ^ d.toNat) * (q : ℝ) ^ d.toNat -
          p.weightedTrace (fun x => D.χ a' x ^ 2) ≤
        rhoStarConst d * b * s₁ ^ d.toNat := by
      intro a' ha'
      have hocc := hfull_occ a' ha'
      unfold Pair.cubeOcc at hocc
      have hden_pos : 0 < rhoStarConst d * s₁ ^ d.toNat := by positivity
      have htr_lo : (1 - b) * (rhoStarConst d * s₁ ^ d.toNat) ≤
          p.weightedTrace (fun x => D.χ a' x ^ 2) := (le_div_iff₀ hden_pos).mp hocc
      have hscale : (rhoStarConst d / R ^ d.toNat) * (q : ℝ) ^ d.toNat =
          rhoStarConst d * s₁ ^ d.toNat := by dsimp [s₁]; rw [div_pow]; ring
      linarith
    calc ∑ a' ∈ neighborhood d q 1 a,
          ((rhoStarConst d / R ^ d.toNat) * (q : ℝ) ^ d.toNat -
            p.weightedTrace (fun x => D.χ a' x ^ 2))
        ≤ ∑ _a' ∈ neighborhood d q 1 a, (rhoStarConst d * b * s₁ ^ d.toNat) :=
          Finset.sum_le_sum hterm_le
      _ = ((neighborhood d q 1 a).card : ℝ) * (rhoStarConst d * b * s₁ ^ d.toNat) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 : ℝ) ^ d.toNat * (rhoStarConst d * b * s₁ ^ d.toNat) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hnc := neighborhood_card (d := d) (q := q) (r := 1) a
          exact_mod_cast (by simpa using hnc : (neighborhood d q 1 a).card ≤ 3 ^ d.toNat)
      _ = (3 : ℝ) ^ d.toNat * rhoStarConst d * b * s₁ ^ d.toNat := by ring
  have heta_active :
      ∑ z ∈ activeZ, (if p.badAt Ω R η (K.large z) then (0 : ℝ) else η) ≤
      (72 : ℝ) ^ d.toNat * b * s₁ ^ d.toNat := by
    calc ∑ z ∈ activeZ, (if p.badAt Ω R η (K.large z) then (0 : ℝ) else η)
        ≤ ∑ _z ∈ activeZ, η := Finset.sum_le_sum fun z _ => by split_ifs <;> linarith
      _ = η * (activeZ.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ b * ((72 : ℝ) ^ d.toNat * s₁ ^ d.toNat) :=
          mul_le_mul hηb hactive_card (Nat.cast_nonneg _) hb0
      _ = (72 : ℝ) ^ d.toNat * b * s₁ ^ d.toNat := by ring
  have hsum_lo := Finset.sum_le_sum hcell_lo
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← htot_eq] at hsum_lo
  have hcomb : (rhoStarConst d / (2 : ℝ) ^ d.toNat) * K.rawEmptyVolume η p Ω (enlarged d L q a) ≤
      ((3 : ℝ) ^ d.toNat * rhoStarConst d + (72 : ℝ) ^ d.toNat) * b * s₁ ^ d.toNat +
        ∑ a' ∈ neighborhood d q 1 a, K.rawBadCharge η p Ω (enlarged d L q a') := by
    linarith [hlhs.trans hsum_lo]
  have hmul := mul_le_mul_of_nonneg_left hcomb hC_bad.le
  have hcancel : C_bad * (rhoStarConst d / (2 : ℝ) ^ d.toNat) = 1 := by
    dsimp [C_bad]
    have h2d : (2 : ℝ) ^ d.toNat ≠ 0 := by positivity
    field_simp [hρ.ne', h2d]
  rw [← mul_assoc, hcancel, one_mul] at hmul
  refine hmul.trans (le_of_eq ?_)
  dsimp [C_b, C_bad]
  have h6 : (2 : ℝ) ^ d.toNat * (3 : ℝ) ^ d.toNat = (6 : ℝ) ^ d.toNat := by
    rw [← mul_pow]; norm_num
  have h144 : (2 : ℝ) ^ d.toNat * (72 : ℝ) ^ d.toNat = (144 : ℝ) ^ d.toNat := by
    rw [← mul_pow]; norm_num
  field_simp [hρ.ne']
  linear_combination (rhoStarConst d * b * s₁ ^ d.toNat) * h6 + (b * s₁ ^ d.toNat) * h144

/-- Average over any finite law of labels and low-exchange regions. -/
theorem raw_empty_mean (d : Dim) :
    ∃ C_b C_bad : ℝ, 0 < C_b ∧ 0 < C_bad ∧
      ∀ {ι : Type} [Fintype ι] (π : Law ι)
        {L q : ℕ} [NeZero L] (D : Grid d L q)
        {R w : ℝ} (K : Cells d L R w)
        (p : ι → Pair d L) (Ω : ι → Region d L) (b η : ℝ) (a : Sites d L),
        (∀ i, 0 < π.weight i → Ω i ⊆ (p i).Ω) → 0 < R → 1 ≤ w → w ≤ 3 * ((q : ℝ) / R) →
        0 ≤ b → 0 ≤ η → η ≤ b →
        a ∈ corners d L q →
        (∀ i, 0 < π.weight i → ∀ a' ∈ neighborhood d q 1 a, 1 - b ≤ (p i).cubeOcc D R a') →
        let s₁ := (q : ℝ) / R
        π.mean (fun i => K.rawEmptyVolume η (p i) (Ω i) (enlarged d L q a)) ≤
          C_b * b * s₁ ^ d.toNat +
            C_bad * ∑ a' ∈ neighborhood d q 1 a,
              π.mean (fun i => K.rawBadCharge η (p i) (Ω i) (enlarged d L q a')) := by
  obtain ⟨C_b, C_bad, hC_b, hC_bad, hdet⟩ := raw_empty_bound d
  refine ⟨C_b, C_bad, hC_b, hC_bad, ?_⟩
  intro ι _ π L q _ D R w K p Ω b η a hΩ hR hw1 hw_s₁ hb0 hη0 hηb ha hfull
  have hle := π.mean_le fun i hi =>
    hdet D K (p i) (Ω i) b η a (hΩ i hi) hR hw1 hw_s₁ hb0 hη0 hηb ha (hfull i hi)
  rwa [π.mean_add, π.mean_const, π.mean_scale, π.mean_sum] at hle

/-- **Lemma 4.5 for `Cells d L R w` (`K.emptyVolume` and `K.badCharge` from `WeakExchange.Surface`):**
for any shifted periodic cell grid `K : Cells d L R w` with `1 ≤ w ≤ 3 * (q / R)`, if
`0 ≤ η ≤ b` and `1 - b ≤ p.cubeOcc D R a'` on every `a' ∈ neighborhood d q 1 a`, then
`K.emptyVolume η p (enlarged d L q a) ≤ C_b * b * s₁^d + C_bad * ∑_{a'} K.badCharge η p (enlarged d L q a')`. -/
theorem lemma_4_5_cells_emptyVolume (d : Dim) :
    ∃ C_b C_bad : ℝ, 0 < C_b ∧ 0 < C_bad ∧
      ∀ {L q : ℕ} [NeZero L] (D : Grid d L q)
        {R w : ℝ} (K : Cells d L R w)
        (p : Pair d L) (b η : ℝ) (a : Sites d L),
        0 < R → 1 ≤ w → w ≤ 3 * ((q : ℝ) / R) →
        0 ≤ b → 0 ≤ η → η ≤ b →
        a ∈ corners d L q →
        (∀ a' ∈ neighborhood d q 1 a, 1 - b ≤ p.cubeOcc D R a') →
        let s₁ := (q : ℝ) / R
        K.emptyVolume η p (enlarged d L q a) ≤
          C_b * b * s₁ ^ d.toNat +
            C_bad * ∑ a' ∈ neighborhood d q 1 a, K.badCharge η p (enlarged d L q a') := by
  obtain ⟨C_b,C_bad,hb,hd,h⟩ := raw_empty_bound d
  refine ⟨C_b,C_bad,hb,hd,?_⟩
  intro L q _ D R w K p b η a
  exact h D K p p.Ω b η a (Finset.Subset.refl _)

/-- **Lemma 4.5 in expectation for `Cells d L R w` (`π.mean (K.emptyVolume ...)`):**
over any finite probability law `π : Law ι` of one-body pairs `p : ι → Pair d L` satisfying
`1 - b ≤ (p i).cubeOcc D R a'` on `a' ∈ neighborhood d q 1 a` whenever `0 < π.weight i`,
`π.mean (fun i => K.emptyVolume η (p i) (enlarged d L q a)) ≤ C_b * b * s₁^d + C_bad * ∑_{a'} β(a')`. -/
theorem lemma_4_5_cells_mean (d : Dim) :
    ∃ C_b C_bad : ℝ, 0 < C_b ∧ 0 < C_bad ∧
      ∀ {ι : Type} [Fintype ι] (π : Law ι)
        {L q : ℕ} [NeZero L] (D : Grid d L q)
        {R w : ℝ} (K : Cells d L R w)
        (p : ι → Pair d L) (b η : ℝ) (a : Sites d L),
        0 < R → 1 ≤ w → w ≤ 3 * ((q : ℝ) / R) →
        0 ≤ b → 0 ≤ η → η ≤ b →
        a ∈ corners d L q →
        (∀ i, 0 < π.weight i → ∀ a' ∈ neighborhood d q 1 a, 1 - b ≤ (p i).cubeOcc D R a') →
        let s₁ := (q : ℝ) / R
        π.mean (fun i => K.emptyVolume η (p i) (enlarged d L q a)) ≤
          C_b * b * s₁ ^ d.toNat +
            C_bad * ∑ a' ∈ neighborhood d q 1 a,
              π.mean (fun i => K.badCharge η (p i) (enlarged d L q a')) := by
  obtain ⟨C_b,C_bad,hb,hd,h⟩ := raw_empty_mean d
  refine ⟨C_b,C_bad,hb,hd,?_⟩
  intro ι _ π L q _ D R w K p b η a
  exact h π D K p (fun i => (p i).Ω) b η a (fun _ _ => Finset.Subset.refl _)

/-! ### Bounded overlap of polynomial weights `ϖ_K`, `ϖ_{3Q}` and finite sums for (4.4) -/

lemma torusWeight_eq_one_of_mem {d : Dim} {L : ℕ} [NeZero L] (R : ℝ)
    {A : Finset (Sites d L)} {x : Sites d L} (hx : x ∈ A) :
    torusWeight R A x = 1 := by
  have hne : A.Nonempty := ⟨x, hx⟩
  have hd0 : torusSetDist x A = 0 := by
    unfold torusSetDist
    rw [dite_eq_left hne]
    apply Nat.eq_zero_of_le_zero
    exact (Finset.inf'_le _ hx).trans (by rw [torusMaxDist_self])
  unfold torusWeight
  rw [hd0, Nat.cast_zero, zero_div, add_zero, Real.one_rpow]

private lemma torusMaxDist_le_of_mem_cube {d : Dim} {L m : ℕ} [NeZero L]
    {c y : Sites d L} (hy : y ∈ cube m c) :
    torusMaxDist y c ≤ m :=
  Finset.sup_le fun j _ => (min_le_left _ _).trans ((Finset.mem_filter.mp hy).2 j).le

private lemma torusMaxDist_le_of_mem_threeCube {d : Dim} {L q : ℕ} [NeZero L]
    {a y : Sites d L} (hy : y ∈ threeCube d L q a) :
    torusMaxDist y a ≤ 2 * q := by
  obtain ⟨a', ha', hya'⟩ := Finset.mem_biUnion.mp hy
  rcases Finset.mem_image.mp ha' with ⟨k, hk, rfl⟩
  have hd1 : torusMaxDist (stepBy q a k) a ≤ q := by
    have h := step_distance (d := d) (q := q) (r := 1) a
      (fun i => Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk i))
    simpa [near] using h
  have hd2 : torusMaxDist y (stepBy q a k) ≤ q := torusMaxDist_le_of_mem_cube hya'
  exact (torusMaxDist_triangle y (stepBy q a k) a).trans (by omega)

private lemma sum_half_pow_le_two' (M : ℕ) :
    ∑ n ∈ Finset.range M, ((1 / 2 : ℝ) ^ n) ≤ 2 := by
  have hexact : ∀ k : ℕ, ∑ n ∈ Finset.range k, ((1 / 2 : ℝ) ^ n) = 2 - 2 * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [hexact M]
  have : 0 ≤ 2 * (1 / 2 : ℝ) ^ M := by positivity
  linarith

/-- Unified dyadic bounded-overlap sum of `torusWeight R (F c) x` over any periodic corner grid
`corners d L p` with `α ≤ p / R`. -/
lemma sum_torusWeight_corners_le {d : Dim} {L p r₀ : ℕ} [NeZero L]
    (hp : 0 < p) (hpL : p ∣ L) {R α : ℝ} (hR : 0 < R) (hα : 0 < α)
    (hpR : α ≤ (p : ℝ) / R)
    (F : Sites d L → Finset (Sites d L))
    (hF_ne : ∀ c ∈ corners d L p, (F c).Nonempty)
    (hF_rad : ∀ c ∈ corners d L p, ∀ y ∈ F c, torusMaxDist y c ≤ r₀ * p)
    (x : Sites d L) :
    ∑ c ∈ corners d L p, torusWeight R (F c) x ≤
      (2 * ((r₀ + 2 : ℕ) : ℝ) + 1) ^ d.toNat +
        2 * (5 : ℝ) ^ d.toNat * (((r₀ + 2 : ℕ) : ℝ) / α) ^ (4 * d.toNat) := by
  let r₁ : ℕ := r₀ + 2
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; omega
  let c₀ : Sites d L := cellCorner p x
  have hc₀ : c₀ ∈ corners d L p := cellCorner_mem x
  have hxc₀ : torusMaxDist x c₀ ≤ p :=
    torusMaxDist_le_of_mem_cube ((mem_cube_iff_cellCorner hp hpL hc₀ x).mpr rfl)
  obtain ⟨nearC, hnear_def⟩ : ∃ nearC : Finset (Sites d L),
      ((corners d L p).filter fun c => c ∈ neighborhood d p r₁ c₀) = nearC := ⟨_, rfl⟩
  obtain ⟨farC, hfar_def⟩ : ∃ farC : Finset (Sites d L),
      ((corners d L p).filter fun c => c ∉ neighborhood d p r₁ c₀) = farC := ⟨_, rfl⟩
  have hdisj_nf : Disjoint nearC farC := by
    rw [← hnear_def, ← hfar_def, Finset.disjoint_left]
    intro c h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion_nf : nearC ∪ farC = corners d L p := by
    rw [← hnear_def, ← hfar_def]
    ext c; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [← hunion_nf, Finset.sum_union hdisj_nf]
  have hnear_le : ∑ c ∈ nearC, torusWeight R (F c) x ≤
      (2 * (r₁ : ℝ) + 1) ^ d.toNat := by
    have hsub : nearC ⊆ neighborhood d p r₁ c₀ := by
      intro c hc; rw [← hnear_def, Finset.mem_filter] at hc; exact hc.2
    calc ∑ c ∈ nearC, torusWeight R (F c) x
        ≤ ∑ _c ∈ nearC, (1 : ℝ) :=
          Finset.sum_le_sum fun c _ => torusWeight_le_one hR (F c) x
      _ = (nearC.card : ℝ) := by simp
      _ ≤ ((neighborhood d p r₁ c₀).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (2 * (r₁ : ℝ) + 1) ^ d.toNat := by
          have hnc := neighborhood_card (d := d) (q := p) (r := r₁) c₀
          exact_mod_cast hnc
  refine add_le_add hnear_le ?_
  have hfar_dist : ∀ c ∈ farC,
      r₁ * p < torusMaxDist c c₀ ∧
      torusMaxDist c c₀ ≤ r₁ * torusSetDist x (F c) ∧
      torusMaxDist c c₀ ≤ L := by
    intro c hc
    rw [← hfar_def, Finset.mem_filter] at hc
    obtain ⟨hc_cor, hc_not⟩ := hc
    have hgt : r₁ * p < torusMaxDist c c₀ := by
      by_contra hle
      push Not at hle
      obtain ⟨k, hk, hck⟩ := near_offset (q := p) (r := r₁) hp hpL hc_cor hc₀ hle
      exact hc_not (Finset.mem_image.mpr ⟨k, Fintype.mem_piFinset.mpr fun i =>
        Finset.mem_Icc.mpr (hk i), hck.symm⟩)
    have hleL : torusMaxDist c c₀ ≤ L :=
      Finset.sup_le fun j _ => (min_le_right _ _).trans (Nat.sub_le L _)
    have hset : torusMaxDist c c₀ ≤ r₁ * torusSetDist x (F c) := by
      unfold torusSetDist
      have hne := hF_ne c hc_cor
      rw [dite_eq_left hne]
      obtain ⟨y, hyF, hinf⟩ := Finset.exists_mem_eq_inf' hne (torusMaxDist x)
      rw [hinf]
      have hyc : torusMaxDist c y ≤ r₀ * p := by
        rw [torusMaxDist_comm_cell]; exact hF_rad c hc_cor y hyF
      have hyx : torusMaxDist y x = torusMaxDist x y := torusMaxDist_comm_cell y x
      have htr : torusMaxDist c c₀ ≤ torusMaxDist c y + (torusMaxDist x y + torusMaxDist x c₀) := by
        rw [← hyx]
        exact (torusMaxDist_triangle c y c₀).trans
          (Nat.add_le_add_left (torusMaxDist_triangle y x c₀) _)
      dsimp [r₁] at hgt ⊢
      nlinarith
    exact ⟨hgt, hset, hleL⟩
  let M : ℕ := Nat.log 2 L + 1
  let shell (n : ℕ) : Finset (Sites d L) :=
    farC.filter fun c => Nat.log 2 (torusMaxDist c c₀ / p) = n
  have hshell_disj : ((Finset.range M : Finset ℕ) : Set ℕ).PairwiseDisjoint shell := by
    intro n₁ _ n₂ _ hne
    show Disjoint (shell n₁) (shell n₂)
    rw [Finset.disjoint_left]
    intro c h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hshell_union : (Finset.range M).biUnion shell = farC := by
    ext c
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨n, _, hc⟩; exact (Finset.mem_filter.mp hc).1
    · intro hc
      obtain ⟨_, _, hleL⟩ := hfar_dist c hc
      have hlog_le : Nat.log 2 (torusMaxDist c c₀ / p) ≤ Nat.log 2 L :=
        Nat.log_mono_right ((Nat.div_le_self _ _).trans hleL)
      exact ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le hlog_le),
        Finset.mem_filter.mpr ⟨hc, rfl⟩⟩
  rw [← hshell_union, Finset.sum_biUnion hshell_disj]
  have hd1 : 1 ≤ d.toNat := by cases d <;> decide
  have hshell_le : ∀ n ∈ Finset.range M,
      ∑ c ∈ shell n, torusWeight R (F c) x ≤
        ((5 : ℝ) ^ d.toNat * ((r₁ : ℝ) / α) ^ (4 * d.toNat)) * ((1 / 2 : ℝ) ^ n) := by
    intro n _
    have hpt : ∀ c ∈ shell n,
        torusWeight R (F c) x ≤
          ((r₁ : ℝ) / α) ^ (4 * d.toNat) / (2 : ℝ) ^ (n * (4 * d.toNat)) := by
      intro c hc
      obtain ⟨hcF, hn⟩ := Finset.mem_filter.mp hc
      obtain ⟨hgt, hset, _⟩ := hfar_dist c hcF
      have hp_lt : p < torusMaxDist c c₀ := lt_of_le_of_lt (Nat.le_mul_of_pos_left p hr₁_pos) hgt
      have hdiv_ne : torusMaxDist c c₀ / p ≠ 0 := Nat.ne_zero_of_lt (Nat.div_pos hp_lt.le hp)
      have hpow_le : 2 ^ n ≤ torusMaxDist c c₀ / p := by
        rw [← hn]; exact Nat.pow_log_le_self 2 hdiv_ne
      have hdist_lo : 2 ^ n * p ≤ r₁ * torusSetDist x (F c) :=
        (Nat.mul_le_mul_right p hpow_le).trans ((Nat.div_mul_le_self _ _).trans hset)
      have hdist_r : (2 : ℝ) ^ n * (p : ℝ) ≤ (r₁ : ℝ) * (torusSetDist x (F c) : ℝ) := by
        exact_mod_cast hdist_lo
      have hr₁_pos_r : (0 : ℝ) < (r₁ : ℝ) := Nat.cast_pos.mpr hr₁_pos
      have hbase_lo : (2 : ℝ) ^ n * (α / (r₁ : ℝ)) ≤ 1 + (torusSetDist x (F c) : ℝ) / R := by
        have h1 : (2 : ℝ) ^ n * (α / (r₁ : ℝ)) ≤ (2 : ℝ) ^ n * (((p : ℝ) / R) / (r₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpR hr₁_pos_r.le) (by positivity)
        have h2 : (2 : ℝ) ^ n * (((p : ℝ) / R) / (r₁ : ℝ)) ≤ (torusSetDist x (F c) : ℝ) / R := by
          rw [div_right_comm, ← mul_div_assoc]
          refine div_le_div_of_nonneg_right ?_ hR.le
          rw [← mul_div_assoc, div_le_iff₀' hr₁_pos_r]
          exact hdist_r
        linarith
      unfold torusWeight
      rw [show -(4 * (d.toNat : ℝ)) = -((4 * d.toNat : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg (by positivity), Real.rpow_natCast]
      have hpow4 := pow_le_pow_left₀ (by positivity) hbase_lo (4 * d.toNat)
      refine (inv_anti₀ (by positivity) hpow4).trans (le_of_eq ?_)
      rw [mul_pow, div_pow, div_pow, ← pow_mul, inv_eq_one_div]
      have hα_ne : α ^ (4 * d.toNat) ≠ 0 := by positivity
      have hr_ne : (r₁ : ℝ) ^ (4 * d.toNat) ≠ 0 := by positivity
      have h2_ne : (2 : ℝ) ^ (n * (4 * d.toNat)) ≠ 0 := by positivity
      field_simp [hα_ne, hr_ne, h2_ne]
    have hcard_n : ((shell n).card : ℝ) ≤ (5 : ℝ) ^ d.toNat * (2 : ℝ) ^ (n * d.toNat) := by
      have hsub : shell n ⊆ neighborhood d p (2 ^ (n + 1)) c₀ := by
        intro c hc
        obtain ⟨hcF, hn⟩ := Finset.mem_filter.mp hc
        rw [← hfar_def, Finset.mem_filter] at hcF
        have hlt_pow : torusMaxDist c c₀ / p < 2 ^ (n + 1) := by
          rw [← hn]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
        have hdm := Nat.div_add_mod (torusMaxDist c c₀) p
        have hmod := Nat.mod_lt (torusMaxDist c c₀) hp
        have hdist_le : torusMaxDist c c₀ ≤ 2 ^ (n + 1) * p := by nlinarith
        obtain ⟨k, hk, hck⟩ :=
          near_offset (q := p) (r := 2 ^ (n + 1)) hp hpL hcF.1 hc₀ hdist_le
        exact Finset.mem_image.mpr ⟨k, Fintype.mem_piFinset.mpr fun i =>
          Finset.mem_Icc.mpr (hk i), hck.symm⟩
      have hc1 : (shell n).card ≤ (5 * 2 ^ n) ^ d.toNat := by
        refine (Finset.card_le_card hsub).trans ((neighborhood_card c₀).trans ?_)
        have h2n_pos : 1 ≤ 2 ^ n := Nat.pow_pos (by decide)
        have h5 : 2 * 2 ^ (n + 1) + 1 ≤ 5 * 2 ^ n := by rw [pow_succ]; omega
        exact Nat.pow_le_pow_left h5 _
      have hc1_r : ((shell n).card : ℝ) ≤ ((5 : ℝ) * (2 : ℝ) ^ n) ^ d.toNat := by
        exact_mod_cast hc1
      rwa [mul_pow, ← pow_mul] at hc1_r
    have hsum_n : ∑ c ∈ shell n, torusWeight R (F c) x ≤
        ((shell n).card : ℝ) * (((r₁ : ℝ) / α) ^ (4 * d.toNat) / (2 : ℝ) ^ (n * (4 * d.toNat))) := by
      have h1 := Finset.sum_le_sum hpt
      rwa [Finset.sum_const, nsmul_eq_mul] at h1
    refine hsum_n.trans ((mul_le_mul_of_nonneg_right hcard_n (by positivity)).trans ?_)
    have h2_pow : (2 : ℝ) ^ (n * d.toNat) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n * (4 * d.toNat)) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
    rw [one_div, inv_pow]
    have hrew : ((5 : ℝ) ^ d.toNat * (2 : ℝ) ^ (n * d.toNat)) *
        (((r₁ : ℝ) / α) ^ (4 * d.toNat) / (2 : ℝ) ^ (n * (4 * d.toNat))) =
        ((5 : ℝ) ^ d.toNat * ((r₁ : ℝ) / α) ^ (4 * d.toNat)) *
          ((2 : ℝ) ^ (n * d.toNat) / (2 : ℝ) ^ (n * (4 * d.toNat))) := by ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact h2_pow
  calc ∑ n ∈ Finset.range M, ∑ c ∈ shell n, torusWeight R (F c) x
      ≤ ∑ n ∈ Finset.range M,
          ((5 : ℝ) ^ d.toNat * ((r₁ : ℝ) / α) ^ (4 * d.toNat)) * ((1 / 2 : ℝ) ^ n) :=
        Finset.sum_le_sum hshell_le
    _ = ((5 : ℝ) ^ d.toNat * ((r₁ : ℝ) / α) ^ (4 * d.toNat)) *
          ∑ n ∈ Finset.range M, ((1 / 2 : ℝ) ^ n) := (Finset.mul_sum _ _ _).symm
    _ ≤ ((5 : ℝ) ^ d.toNat * ((r₁ : ℝ) / α) ^ (4 * d.toNat)) * 2 :=
        mul_le_mul_of_nonneg_left (sum_half_pow_le_two' M) (by positivity)
    _ = 2 * (5 : ℝ) ^ d.toNat * (((r₀ + 2 : ℕ) : ℝ) / α) ^ (4 * d.toNat) := by
        dsimp [r₁]; ring

lemma sum_badCells_threeCube_le {d : Dim} {L q m : ℕ} [NeZero L]
    (hq : 0 < q) (hqL : q ∣ L) (hm_le : m ≤ 3 * q)
    (p : Pair d L) (R η : ℝ) (B : Sites d L → Finset (Sites d L)) :
    ∑ a ∈ corners d L q, p.badCells R η m B (threeCube d L q a) ≤
      (13 : ℝ) ^ d.toNat *
        ∑ c ∈ (corners d L m).filter (fun c => p.bad R η (B c)), (1 + p.localTrace (B c)) := by
  let badC := (corners d L m).filter fun c => p.bad R η (B c)
  have hrew : ∀ a ∈ corners d L q,
      p.badCells R η m B (threeCube d L q a) =
        ∑ c ∈ badC, if (cube m c ∩ threeCube d L q a).Nonempty then
          1 + p.localTrace (B c) else 0 := by
    intro a _
    unfold Pair.badCells
    rw [← Finset.sum_filter]
    congr 1; ext c; simp only [badC, Finset.mem_filter]; tauto
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (add_nonneg zero_le_one (p.localTrace_nonneg (B c)))
  let a₀ := cellCorner q c
  have ha₀ : a₀ ∈ corners d L q := cellCorner_mem c
  have hca₀ : torusMaxDist c a₀ ≤ q :=
    torusMaxDist_le_of_mem_cube ((mem_cube_iff_cellCorner hq hqL ha₀ c).mpr rfl)
  have hsub : ((corners d L q).filter fun a => (cube m c ∩ threeCube d L q a).Nonempty) ⊆
      neighborhood d q 6 a₀ := by
    intro a ha
    obtain ⟨ha_cor, y, hy⟩ := Finset.mem_filter.mp ha
    obtain ⟨hyc, hy3⟩ := Finset.mem_inter.mp hy
    have hya : torusMaxDist a y ≤ 2 * q := by
      rw [torusMaxDist_comm_cell]; exact torusMaxDist_le_of_mem_threeCube hy3
    have hyc_d : torusMaxDist y c ≤ 3 * q := (torusMaxDist_le_of_mem_cube hyc).trans hm_le
    have haa₀ : torusMaxDist a a₀ ≤ 6 * q := by
      have h1 := torusMaxDist_triangle a y a₀
      have h2 := torusMaxDist_triangle y c a₀
      omega
    obtain ⟨k, hk, hak⟩ := near_offset (q := q) (r := 6) hq hqL ha_cor ha₀ haa₀
    exact Finset.mem_image.mpr ⟨k, Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_Icc.mpr (hk i), hak.symm⟩
  have hcard : (((corners d L q).filter fun a =>
      (cube m c ∩ threeCube d L q a).Nonempty).card : ℕ) ≤ 13 ^ d.toNat :=
    (Finset.card_le_card hsub).trans
      (by simpa using neighborhood_card (d := d) (q := q) (r := 6) a₀)
  exact_mod_cast hcard

/-- **Finite sums for (4.4) from the two cell estimates of Lemma 4.3.**
Given any pointwise nonnegative site defect `D_site : Sites d L → ℝ` dominating `p.localOsc R`,
defining `defect3Q a := (∑ x, torusWeight R (threeCube d L q a) x * D_site x) / R^d`, and given
the explicit Lemma 4.3(a) bad-cell inequality and Lemma 4.3(b) kinetic inequality with constants
`c_bad, c_q > 0`, there is a dimensional constant `c_glob > 0` such that:
1. `p.torusBoxOsc R (threeCube d L q a) ≤ defect3Q a` for every `a`, and
2. `c_glob * ∑_{a ∈ corners d L q} p.cubeT W R η C₂ (min c_bad c_q) q m B defect3Q a ≤ (∑_x D_site x) / R^d`. -/
theorem sum_cubeT_le_siteDefect (d : Dim) :
    ∃ c_glob : ℝ, 0 < c_glob ∧
      ∀ {L q m : ℕ} [NeZero L], 0 < q → q ∣ L → 0 < m → m ∣ L → m ≤ 3 * q →
        ∀ (W : Window) (R η C₂ c_bad c_q : ℝ)
          (B : Sites d L → Finset (Sites d L))
          (p : Pair d L) (D_site : Sites d L → ℝ),
          0 < R → 1 ≤ (q : ℝ) / R → R / 8 ≤ (m : ℝ) →
          0 < c_bad → 0 < c_q →
          (∀ x, 0 ≤ D_site x) →
          (∀ x, p.localOsc R x ≤ D_site x) →
          (∀ c ∈ corners d L m, p.bad R η (B c) →
            c_bad * (1 + p.localTrace (B c)) ≤
              (∑ x, torusWeight R (cube m c) x * D_site x) / R ^ d.toNat) →
          (∀ a ∈ corners d L q,
            c_q * max 0 (p.q W R (threeCube d L q a) -
                (3 : ℝ) ^ d.toNat * C₂ * ((q : ℝ) / R) ^ d.toNat) ≤
              (∑ x, torusWeight R (threeCube d L q a) x * D_site x) / R ^ d.toNat) →
          let defect3Q := fun a =>
            (∑ x, torusWeight R (threeCube d L q a) x * D_site x) / R ^ d.toNat
          (∀ a, p.torusBoxOsc R (threeCube d L q a) ≤ defect3Q a) ∧
          c_glob * ∑ a ∈ corners d L q,
            p.cubeT W R η C₂ (min c_bad c_q) q m B defect3Q a ≤
            (∑ x : Sites d L, D_site x) / R ^ d.toNat := by
  let C_cell : ℝ :=
    (2 * ((1 + 2 : ℕ) : ℝ) + 1) ^ d.toNat +
      2 * (5 : ℝ) ^ d.toNat * (((1 + 2 : ℕ) : ℝ) / (1 / 8 : ℝ)) ^ (4 * d.toNat)
  let C_cube : ℝ :=
    (2 * ((2 + 2 : ℕ) : ℝ) + 1) ^ d.toNat +
      2 * (5 : ℝ) ^ d.toNat * (((2 + 2 : ℕ) : ℝ) / 1) ^ (4 * d.toNat)
  have hC_cell : 0 < C_cell := by unfold C_cell; positivity
  have hC_cube : 0 < C_cube := by unfold C_cube; positivity
  let C_tot : ℝ := 2 * C_cube + (13 : ℝ) ^ d.toNat * C_cell
  have hC_tot : 0 < C_tot := by unfold C_tot; positivity
  refine ⟨C_tot⁻¹, inv_pos.mpr hC_tot, ?_⟩
  intro L q m _ hq hqL hm hmL hm_3q W R η C₂ c_bad c_q B p D_site
    hR hs₁ hm_lo hc_bad hc_q hD_nn hD_osc h43a h43b
  set defect3Q : Sites d L → ℝ := fun a =>
    (∑ x, torusWeight R (threeCube d L q a) x * D_site x) / R ^ d.toNat
  have hosc_le_def : ∀ a, p.torusBoxOsc R (threeCube d L q a) ≤ defect3Q a := by
    intro a
    refine (p.torusBoxOsc_le_sum_localOsc R (threeCube d L q a)).trans ?_
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc ∑ x ∈ threeCube d L q a, p.localOsc R x
        ≤ ∑ x ∈ threeCube d L q a, torusWeight R (threeCube d L q a) x * D_site x := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [torusWeight_eq_one_of_mem R hx, one_mul]
          exact hD_osc x
      _ ≤ ∑ x : Sites d L, torusWeight R (threeCube d L q a) x * D_site x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun x _ _ => mul_nonneg (torusWeight_nonneg hR _ x) (hD_nn x)
  refine ⟨hosc_le_def, ?_⟩
  have hsum_def : ∑ a ∈ corners d L q, defect3Q a ≤
      C_cube * ((∑ x : Sites d L, D_site x) / R ^ d.toNat) := by
    dsimp [defect3Q]
    rw [← Finset.sum_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hD_nn x)
    exact sum_torusWeight_corners_le (r₀ := 2) hq hqL hR zero_lt_one hs₁
      (threeCube d L q)
      (fun a _ => ⟨a, cube_subset_nearCube q 1 a (mem_cube_self hq a)⟩)
      (fun _ _ _ hy => torusMaxDist_le_of_mem_threeCube hy) x
  have hsum_cell_w : ∑ c ∈ corners d L m,
      (∑ x, torusWeight R (cube m c) x * D_site x) / R ^ d.toNat ≤
      C_cell * ((∑ x : Sites d L, D_site x) / R ^ d.toNat) := by
    rw [← Finset.sum_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hD_nn x)
    have hmR : (1 / 8 : ℝ) ≤ (m : ℝ) / R := (le_div_iff₀ hR).mpr (by linarith)
    exact sum_torusWeight_corners_le (r₀ := 1) hm hmL hR (by norm_num) hmR
      (cube m)
      (fun c _ => ⟨c, mem_cube_self hm c⟩)
      (fun _ _ _ hy => by simpa using torusMaxDist_le_of_mem_cube hy) x
  let c_cell : ℝ := min c_bad c_q
  have hc_nn : 0 ≤ c_cell := (lt_min hc_bad hc_q).le
  have hsum_q : ∑ a ∈ corners d L q,
      c_cell * max 0 (p.q W R (threeCube d L q a) -
        (3 : ℝ) ^ d.toNat * C₂ * ((q : ℝ) / R) ^ d.toNat) ≤
      ∑ a ∈ corners d L q, defect3Q a :=
    Finset.sum_le_sum fun a ha =>
      (mul_le_mul_of_nonneg_right (min_le_right c_bad c_q) (le_max_left 0 _)).trans (h43b a ha)
  have hsum_bad : ∑ a ∈ corners d L q,
      c_cell * p.badCells R η m B (threeCube d L q a) ≤
      (13 : ℝ) ^ d.toNat * (C_cell * ((∑ x : Sites d L, D_site x) / R ^ d.toNat)) := by
    rw [← Finset.mul_sum]
    calc c_cell * ∑ a ∈ corners d L q, p.badCells R η m B (threeCube d L q a)
        ≤ c_cell * ((13 : ℝ) ^ d.toNat *
            ∑ c ∈ (corners d L m).filter (fun c => p.bad R η (B c)),
              (1 + p.localTrace (B c))) :=
          mul_le_mul_of_nonneg_left (sum_badCells_threeCube_le hq hqL hm_3q p R η B) hc_nn
      _ = (13 : ℝ) ^ d.toNat *
            ∑ c ∈ (corners d L m).filter (fun c => p.bad R η (B c)),
              c_cell * (1 + p.localTrace (B c)) := by
          rw [← mul_assoc, mul_comm c_cell, mul_assoc, Finset.mul_sum]
      _ ≤ (13 : ℝ) ^ d.toNat *
            ∑ c ∈ (corners d L m).filter (fun c => p.bad R η (B c)),
              (∑ x, torusWeight R (cube m c) x * D_site x) / R ^ d.toNat := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c hc => ?_) (by positivity)
          obtain ⟨hc_cor, hc_bad'⟩ := Finset.mem_filter.mp hc
          exact (mul_le_mul_of_nonneg_right (min_le_left c_bad c_q)
            (add_nonneg zero_le_one (p.localTrace_nonneg _))).trans (h43a c hc_cor hc_bad')
      _ ≤ (13 : ℝ) ^ d.toNat *
            ∑ c ∈ corners d L m,
              (∑ x, torusWeight R (cube m c) x * D_site x) / R ^ d.toNat := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun c _ _ =>
              div_nonneg (Finset.sum_nonneg fun x _ =>
                mul_nonneg (torusWeight_nonneg hR _ x) (hD_nn x)) (by positivity))
            (by positivity)
      _ ≤ (13 : ℝ) ^ d.toNat * (C_cell * ((∑ x : Sites d L, D_site x) / R ^ d.toNat)) :=
          mul_le_mul_of_nonneg_left hsum_cell_w (by positivity)
  rw [inv_mul_le_iff₀ hC_tot]
  have hexpand : ∑ a ∈ corners d L q, p.cubeT W R η C₂ c_cell q m B defect3Q a =
      (∑ a ∈ corners d L q, defect3Q a) +
      (∑ a ∈ corners d L q, c_cell * p.badCells R η m B (threeCube d L q a)) +
      (∑ a ∈ corners d L q, c_cell * max 0 (p.q W R (threeCube d L q a) -
        (3 : ℝ) ^ d.toNat * C₂ * ((q : ℝ) / R) ^ d.toNat)) := by
    unfold Pair.cubeT Pair.gammaCube
    simp_rw [mul_add, ← add_assoc, Finset.sum_add_distrib]
  rw [hexpand]
  dsimp [C_tot]
  linarith

end WeakExchange
