-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointFullEnergy
import Mathlib

/-! # An arbitrary-cell bound with the smooth cutoff of the measured wave -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

open GluePrice

lemma trace_re_pair_block {d : Dim} {L : ℕ} [NeZero L]
    (P : Pair d L) (Y : Region d L) :
    (Pair.block (d := d) Y (P.F * P.Fᴴ)).trace.re = P.localTrace Y := by
  unfold Pair.localTrace Pair.Γ
  rw [Matrix.trace, Complex.re_sum, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, Pair.block, Matrix.of_apply]
  have hsite : ∀ x : Sites d L,
      (∑ s : Fin 2, (if x ∈ Y ∧ x ∈ Y then (P.F * P.Fᴴ) (x, s) (x, s) else 0).re) =
        if x ∈ Y then ∑ s : Fin 2, ((P.F * P.Fᴴ) (x, s) (x, s)).re else 0 := by
    intro x
    by_cases hx : x ∈ Y <;> simp [hx]
  simp_rw [hsite]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- `(d, w, ς, c₀)`-only constant for the modulated arbitrary-cell simple bound (`|μ| ≤ 26`). -/
def smoothCellConst (d : Dim) (w ς c₀ : ℝ) : ℝ :=
  let cK := (2 : ℝ) ^ (d.toNat + 1) / (ς * (c₀ / w))
  2 * (d.toNat : ℝ) * (21 * cK) ^ 2 + 8 * (d.toNat : ℝ) + 26

lemma smoothCellConst_pos (d : Dim) {w ς c₀ : ℝ}
    (_hw : 0 < w) (_hς : 0 < ς) (_hc₀ : 0 < c₀) :
    0 < smoothCellConst d w ς c₀ := by
  unfold smoothCellConst; positivity

set_option maxHeartbeats 700000 in
/-- Modulated corollary of `cells_arbitrary_simple_bounds` (`eq. (12.2)`, `g:eq:simple`):
on any cell `K.box z` and subset `Y ⊆ K.box z ∩ Iᶜ ∩ away d (4 * ζ * R) (Iᶜ)ᶜ`, if `0 ≤ φ ≤ 1`,
`R |φ(x + e_a) - φ(x)| ≤ 2`, and `|μ| ≤ 26`, then
`smoothedGradEnergy d R Y (scalarSiteDiag d L φ * G) - μ * smoothedMass d Y (scalarSiteDiag d L φ * G)
  ≤ smoothCellConst d w ς c₀ * P.localTrace (K.large z ∩ Iᶜ)`. -/
lemma arbitrary_texture_price {d : Dim} {L : ℕ} [NeZero L]
    {w ς c₀ R μ : ℝ} (hw : 2 ≤ w) (hς₀ : 0 < ς) (hς₁ : ς ≤ 1)
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1 / 100)
    (hR : 2 / (c₀ / w) ≤ R) (hμ26 : |μ| ≤ 26)
    {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (hac_lo : ς * (c₀ / w) * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ))
    (hac_hi : ((2 ^ kc : ℕ) : ℝ) ≤ ς * (c₀ / w) * R)
    (K : Cells d L R w) (z : Sites d L) (I : Region d L) (P : Pair d L)
    {Y : Region d L} (hY_I : Y ⊆ K.box z ∩ Iᶜ)
    (hY_away : Y ⊆ K.box z ∩ away d (4 * (c₀ / w) * R) (Iᶜ)ᶜ)
    {φ : Sites d L → ℝ} (hφ : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (hφ_lip : ∀ a : Fin d.toNat, ∀ x ∈ Y, R * |φ (x + Pi.single a 1) - φ x| ≤ 2) :
    let N := Whitney.whitneyS d L ς kc Iᶜ (fun y => blochVec (P.χ y))
    let M := fun x => textureMatrix textureCutoff (N x)
    let G := smoothedFactor d ς kc Iᶜ M P.F
    smoothedGradEnergy d R Y (scalarSiteDiag d L φ * G) -
      μ * smoothedMass d Y (scalarSiteDiag d L φ * G) ≤
      smoothCellConst d w ς c₀ * P.localTrace (K.large z ∩ Iᶜ) := by
  intro N M G
  let ζ := c₀ / w
  have hw_pos : 0 < w := by linarith
  have hζ_pos : 0 < ζ := div_pos hc₀_pos hw_pos
  have hζ_le : ζ ≤ 1 / 200 := by
    dsimp [ζ]; rw [div_le_iff₀ hw_pos]; linarith
  have hR_pos : 0 < R := lt_of_lt_of_le (div_pos two_pos hζ_pos) hR
  have hn_unit : ∀ y ∈ K.large z ∩ Iᶜ, euclidNorm3 (blochVec (P.χ y)) ≤ 1 := by
    intro y _
    change vecNorm (blochVec (P.χ y)) ≤ 1
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    unfold vecNormSq
    have hu : sq2 (P.χ y) = 1 := P.unit y
    rw [blochVec_norm_sq, hu, one_pow]
  obtain ⟨hmass, hgrad⟩ := cells_arbitrary_simple_bounds (Lϑ := 16)
    hw hς₀ hς₁ hζ_pos hζ_le hR (by norm_num)
    textureCutoff_mem_Icc (fun _ hu => textureCutoff_eq_zero hu) abs_textureCutoff_sub_le
    hL hac_lo hac_hi K z Iᶜ hn_unit P.F
  rw [trace_re_pair_block P (K.large z ∩ Iᶜ)] at hmass hgrad
  have hmass_Y : smoothedMass d Y G ≤ P.localTrace (K.large z ∩ Iᶜ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hY_I fun x _ _ => ?_).trans hmass
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hgrad_Y : smoothedGradEnergy d R Y G ≤
      (d.toNat : ℝ) * (21 * ((2 : ℝ) ^ (d.toNat + 1) / (ς * ζ))) ^ 2 *
        P.localTrace (K.large z ∩ Iᶜ) := by
    have hsub : smoothedGradEnergy d R Y G ≤
        smoothedGradEnergy d R (K.box z ∩ away d (4 * ζ * R) (Iᶜ)ᶜ) G := by
      unfold smoothedGradEnergy
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (sq_nonneg R)
      exact Finset.sum_le_sum_of_subset_of_nonneg hY_away fun x _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact hsub.trans (by simpa only [show (16 : ℝ) + 5 = 21 by norm_num] using hgrad)
  have hmod_grad : smoothedGradEnergy d R Y (scalarSiteDiag d L φ * G) ≤
      2 * smoothedGradEnergy d R Y G + 8 * (d.toNat : ℝ) * smoothedMass d Y G := by
    have hpt : ∀ (a : Fin d.toNat), ∀ x ∈ Y, ∀ (s : Fin 2) (k : Orb d L),
        R ^ 2 * ‖(scalarSiteDiag d L φ * G) (x + Pi.single a 1, s) k -
            (scalarSiteDiag d L φ * G) (x, s) k‖ ^ 2 ≤
          2 * (R ^ 2 * ‖G (x + Pi.single a 1, s) k - G (x, s) k‖ ^ 2) +
            8 * ‖G (x, s) k‖ ^ 2 := by
      intro a x hx s k
      let y := x + Pi.single a 1
      simp only [scalarSiteDiag, Matrix.diagonal_mul]
      have hsplit : (φ y : ℂ) * G (y, s) k - (φ x : ℂ) * G (x, s) k =
          (φ y : ℂ) * (G (y, s) k - G (x, s) k) +
            ((φ y - φ x : ℝ) : ℂ) * G (x, s) k := by push_cast; ring
      rw [hsplit]
      have htri : ‖(φ y : ℂ) * (G (y, s) k - G (x, s) k) +
            ((φ y - φ x : ℝ) : ℂ) * G (x, s) k‖ ^ 2 ≤
          2 * ‖(φ y : ℂ) * (G (y, s) k - G (x, s) k)‖ ^ 2 +
            2 * ‖((φ y - φ x : ℝ) : ℂ) * G (x, s) k‖ ^ 2 := by
        have h1 := norm_add_le ((φ y : ℂ) * (G (y, s) k - G (x, s) k))
          (((φ y - φ x : ℝ) : ℂ) * G (x, s) k)
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖(φ y : ℂ) * (G (y, s) k - G (x, s) k)‖ -
          ‖((φ y - φ x : ℝ) : ℂ) * G (x, s) k‖)]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow] at htri
      have hφy1 : |φ y| ^ 2 ≤ 1 := by
        rw [sq_abs]; have hy := hφ y; nlinarith [hy.1, hy.2]
      have hlip2 : (R * |φ y - φ x|) ^ 2 ≤ 4 := by
        have hl := hφ_lip a x hx
        have hnn : 0 ≤ R * |φ y - φ x| := mul_nonneg hR_pos.le (abs_nonneg _)
        nlinarith
      calc R ^ 2 * ‖(φ y : ℂ) * (G (y, s) k - G (x, s) k) +
              ((φ y - φ x : ℝ) : ℂ) * G (x, s) k‖ ^ 2
          ≤ R ^ 2 * (2 * (|φ y| ^ 2 * ‖G (y, s) k - G (x, s) k‖ ^ 2) +
              2 * (|φ y - φ x| ^ 2 * ‖G (x, s) k‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left htri (sq_nonneg R)
        _ = 2 * |φ y| ^ 2 * (R ^ 2 * ‖G (y, s) k - G (x, s) k‖ ^ 2) +
              2 * (R * |φ y - φ x|) ^ 2 * ‖G (x, s) k‖ ^ 2 := by ring
        _ ≤ 2 * 1 * (R ^ 2 * ‖G (y, s) k - G (x, s) k‖ ^ 2) +
              2 * 4 * ‖G (x, s) k‖ ^ 2 := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hφy1 zero_le_two) (by positivity)
            · exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlip2 zero_le_two) (sq_nonneg _)
        _ = 2 * (R ^ 2 * ‖G (y, s) k - G (x, s) k‖ ^ 2) + 8 * ‖G (x, s) k‖ ^ 2 := by ring
    unfold smoothedGradEnergy smoothedMass
    rw [Finset.mul_sum]
    calc ∑ a : Fin d.toNat, R ^ 2 * ∑ x ∈ Y, ∑ s : Fin 2, ∑ k : Orb d L,
            ‖(scalarSiteDiag d L φ * G) (x + Pi.single a 1, s) k -
              (scalarSiteDiag d L φ * G) (x, s) k‖ ^ 2
        = ∑ a : Fin d.toNat, ∑ x ∈ Y, ∑ s : Fin 2, ∑ k : Orb d L,
            R ^ 2 * ‖(scalarSiteDiag d L φ * G) (x + Pi.single a 1, s) k -
              (scalarSiteDiag d L φ * G) (x, s) k‖ ^ 2 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ a : Fin d.toNat, ∑ x ∈ Y, ∑ s : Fin 2, ∑ k : Orb d L,
            (2 * (R ^ 2 * ‖G (x + Pi.single a 1, s) k - G (x, s) k‖ ^ 2) +
              8 * ‖G (x, s) k‖ ^ 2) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x hx =>
            Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun k _ => hpt a x hx s k
      _ = 2 * (R ^ 2 * ∑ a : Fin d.toNat, ∑ x ∈ Y, ∑ s : Fin 2, ∑ k : Orb d L,
            ‖G (x + Pi.single a 1, s) k - G (x, s) k‖ ^ 2) +
          8 * (d.toNat : ℝ) * ∑ x ∈ Y, ∑ s : Fin 2, ∑ k : Orb d L, ‖G (x, s) k‖ ^ 2 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hmod_mass : -μ * smoothedMass d Y (scalarSiteDiag d L φ * G) ≤
      26 * smoothedMass d Y G := by
    have hle : smoothedMass d Y (scalarSiteDiag d L φ * G) ≤ smoothedMass d Y G := by
      unfold smoothedMass
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun s _ =>
        Finset.sum_le_sum fun k _ => ?_
      simp only [scalarSiteDiag, Matrix.diagonal_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
      have hx := hφ x
      have hsq1 : (φ x) ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      exact mul_le_of_le_one_left (sq_nonneg _) hsq1
    have hnn : 0 ≤ smoothedMass d Y (scalarSiteDiag d L φ * G) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
    have habs : -μ * smoothedMass d Y (scalarSiteDiag d L φ * G) ≤
        |μ| * smoothedMass d Y (scalarSiteDiag d L φ * G) :=
      mul_le_mul_of_nonneg_right (( neg_le_abs μ)) hnn
    exact habs.trans ((mul_le_mul_of_nonneg_left hle (abs_nonneg μ)).trans
      (mul_le_mul_of_nonneg_right hμ26 (by
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  unfold smoothCellConst
  dsimp only
  dsimp only [ζ] at hgrad_Y
  have hg2 := mul_le_mul_of_nonneg_left hgrad_Y zero_le_two
  have hm8 := mul_le_mul_of_nonneg_left hmass_Y
    (by positivity : (0 : ℝ) ≤ 8 * (d.toNat : ℝ) + 26)
  linarith

end WeakExchange.JointState
