-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.NoReadLaw2D
public import WeakExchange.Outside
import all HubbardDoping.Spin.OneCell
import all WeakExchange.CrudeSigma
import Mathlib

/-!
# Proposition 7.2 Step 1 & Weighted No-Reading Truncation on `PartDraw` (`SquareTJ.ReductionStep1_2D`)

Provides the exact `PartDraw .d2 L p l` analytical ingredients for `SquareTJ.ReductionLaw2D`:
1. **General 2D `Pair.qbar` truncation** (`qbar_scalePair_truncate_le_2d`,
   `qbar_scalePair_partTruncPair_le_partRawPair_2d`):
   `(scalePair (p.truncate (regionInd Ω) _) ϕ hϕ).qbar W R univ ≤ (1 + δ') * (scalePair p ϕ hϕ).qbar W R univ + 8 * (1 + 1 / δ') * (R / W.s)² * (scalePair p ϕ hϕ).localTrace Ωᶜ`.
2. **Zero-Lipschitz-error weighted no-reading trace loss on `PartDraw .d2 L p l`**
   (`part_weighted_traceLoss_le` & `partSingleMean2D_weighted_traceLoss_le`):
   telescopes the one-hole-scaled amplitude `f_Y(η) = ϕ(x) f(η)` directly around closed Plaquette
   loops (`CrudeSigma.exists_offset_loops`), proving
   `𝔼_l[Tr_{Ωᶜ}(scalePair Γ_σ ϕ)] ≤ (partLossConst / τ²) * (l / R)² * weightedKinetic .d2 R ϕ f`
   with **zero** Lipschitz / occupation remainder (critical for large cells `l₁ ~ R^{1/2}`!).
3. **Deterministic Step 1 exterior exchange bound on `PartDraw .d2 L p l`**
   (`partSingleMean2D_exterior_exchange_step1_2d` & `noRead_exterior_exchange_step1_2d`):
   combines `NoRead.lemma_2_2_a_torus` on low-flip cells, `RegionExchange.singlets_le_of_omits_hyperplanes_nsq`
   on high-flip cells, `|∂D| ≤ 8 l ≤ (8/l) |D|` for wall bonds, and `thick_plane_slice_card_le` for
   cut cells, directly on the 50/50 `[J] §8.1` two-size no-reading law `noReadLabelMean2D`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.ReductionStep1_2D

open Filter Topology MeasureTheory
open WeakExchange WeakExchange.Outside CellSurface
open SquareTJ SquareTJ.NoRead SquareTJ.NoReadOutside2D SquareTJ.Statements2D SquareTJ.NoReadLaw2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardCoexistence.Phys.Plaquette
open HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Matrix ComplexOrder ComplexConjugate

private lemma mem_torusCellBonds_iff {L : ℕ} [NeZero L]
    (A : Finset (Site 2 L)) (e : Site 2 L × Site 2 L) :
    e ∈ torusCellBonds L A ↔ ∃ a : Fin 2, e.1 ∈ A ∧ e.2 ∈ A ∧ e.2 = e.1 + Pi.single a 1 := by
  classical
  unfold torusCellBonds
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨a, _, he⟩
    rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
    rw [Finset.mem_filter] at hx
    exact ⟨a, hx.1, hx.2, rfl⟩
  · rintro ⟨a, h1, h2, heq⟩
    refine ⟨a, Finset.mem_univ a, Finset.mem_image.mpr ⟨e.1, ?_, Prod.ext rfl heq.symm⟩⟩
    rw [Finset.mem_filter]
    exact ⟨h1, heq ▸ h2⟩

/-! ### Part 1: General 2D `Pair.qbar` spatial truncation (`p.truncate (regionInd Ω)` vs `p`) -/

section GeneralTrunc2D

variable {L : ℕ} [NeZero L]

private lemma sq2_add_young_gen_2d {δ' : ℝ} (hδ' : 0 < δ') (u r : Spinor) :
    HubbardTexture.sq2 (u + r) ≤
      (1 + δ') * HubbardTexture.sq2 u + (1 + 1 / δ') * HubbardTexture.sq2 r := by
  have hcoord : ∀ j : Fin 2,
      ‖u j + r j‖ ^ 2 ≤ (1 + δ') * ‖u j‖ ^ 2 + (1 + 1 / δ') * ‖r j‖ ^ 2 := by
    intro j
    have hsq : ‖u j + r j‖ ^ 2 ≤ (‖u j‖ + ‖r j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    have hcs : 2 * ‖u j‖ * ‖r j‖ ≤ δ' * ‖u j‖ ^ 2 + (1 / δ') * ‖r j‖ ^ 2 := by
      have h0 : 0 ≤ (Real.sqrt δ' * ‖u j‖ - (1 / Real.sqrt δ') * ‖r j‖) ^ 2 := sq_nonneg _
      have hs : Real.sqrt δ' ^ 2 = δ' := Real.sq_sqrt hδ'.le
      have hne : Real.sqrt δ' ≠ 0 := (Real.sqrt_pos.mpr hδ').ne'
      have hprod : Real.sqrt δ' * (1 / Real.sqrt δ') = 1 := by field_simp [hne]
      have hinv : (1 / Real.sqrt δ') ^ 2 = 1 / δ' := by rw [div_pow, one_pow, hs]
      nlinarith [h0, hs, hprod, hinv]
    nlinarith [hsq, hcs]
  unfold HubbardTexture.sq2
  calc
    ∑ j : Fin 2, ‖(u + r) j‖ ^ 2
      ≤ ∑ j : Fin 2, ((1 + δ') * ‖u j‖ ^ 2 + (1 + 1 / δ') * ‖r j‖ ^ 2) :=
        Finset.sum_le_sum fun j _ => hcoord j
    _ = (1 + δ') * (∑ j : Fin 2, ‖u j‖ ^ 2) + (1 + 1 / δ') * (∑ j : Fin 2, ‖r j‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma sq2_sub_le_two_gen_2d (a b : Spinor) :
    HubbardTexture.sq2 (a - b) ≤ 2 * HubbardTexture.sq2 a + 2 * HubbardTexture.sq2 b := by
  have h := sq2_add_young_gen_2d (δ' := 1) zero_lt_one a (-b)
  have hneg : HubbardTexture.sq2 (-b) = HubbardTexture.sq2 b := by simp [HubbardTexture.sq2]
  simpa only [sub_eq_add_neg, hneg, div_one, show (1 : ℝ) + 1 = 2 by norm_num] using h

/-- **General 2D `Pair.qbar` spatial truncation**: for ANY `p : Pair .d2 L`, `Ω : Region .d2 L`,
`ϕ : Sites .d2 L → [0, 1]`, `W : Window`, `R : ℝ`, and `δ' > 0`,
`(scalePair (p.truncate (regionInd Ω) _) ϕ hϕ).qbar W R univ ≤ (1 + δ') * (scalePair p ϕ hϕ).qbar W R univ + 8 * (1 + 1 / δ') * (R / W.s)² * (scalePair p ϕ hϕ).localTrace Ωᶜ`. -/
theorem qbar_scalePair_truncate_le_2d (W : Window) (R : ℝ) {δ' : ℝ} (hδ' : 0 < δ')
    (p : Pair .d2 L) (Ω : Region .d2 L)
    (ϕ : Sites .d2 L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1) :
    (scalePair (p.truncate (regionInd Ω) (regionInd_mem_Icc Ω)) ϕ hϕ).qbar W R Finset.univ ≤
      (1 + δ') * (scalePair p ϕ hϕ).qbar W R Finset.univ +
        8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * (scalePair p ϕ hϕ).localTrace Ωᶜ := by
  let p₀ := scalePair p ϕ hϕ
  let p₁ := scalePair (p.truncate (regionInd Ω) (regionInd_mem_Icc Ω)) ϕ hϕ
  have hF : ∀ (z : Sites .d2 L) (j : Fin 2) (k : Orb .d2 L),
      p₁.F (z, j) k = if z ∈ Ω then p₀.F (z, j) k else 0 := by
    intro z j k
    dsimp only [p₁, p₀]
    rw [scalePair_F_apply, scalePair_F_apply]
    unfold Pair.truncate Pair.multiplier regionInd
    simp only [Matrix.diagonal_mul]
    by_cases hz : z ∈ Ω <;> simp [hz]
  have hline_eq : ∀ z : Sites .d2 L, p₁.line z = p₀.line z := fun z => by
    simp [p₁, p₀, Pair.line, scalePair, Pair.truncate]
  have hbf_eq : ∀ (x y : Sites .d2 L) (u : Spinor),
      p₁.bondForm W x y u = p₀.bondForm W x y u := fun x y u => by
    unfold Pair.bondForm; rw [hline_eq x, hline_eq y]
  have hbf_young : ∀ (x y : Sites .d2 L) (u r : Spinor),
      p₀.bondForm W x y (u + r) ≤
        (1 + δ') * p₀.bondForm W x y u + (1 + 1 / δ') * HubbardTexture.sq2 r := by
    intro x y u r
    unfold Pair.bondForm
    by_cases hcond : W.δ ^ 2 < HubbardPlane.projDist (p₀.line x) (p₀.line y)
    · simp only [true_and, ite_eq_left hcond]
      exact sq2_add_young_gen_2d hδ' u r
    · simp only [true_and, ite_eq_right hcond]
      have hy0 := sq2_add_young_gen_2d hδ' u r
      have hyx : HubbardTexture.sq2 (p₀.line x *ᵥ (u + r)) ≤
          (1 + δ') * HubbardTexture.sq2 (p₀.line x *ᵥ u) +
          (1 + 1 / δ') * HubbardTexture.sq2 (p₀.line x *ᵥ r) := by
        rw [Matrix.mulVec_add]; exact sq2_add_young_gen_2d hδ' _ _
      have hyy : HubbardTexture.sq2 (p₀.line y *ᵥ (u + r)) ≤
          (1 + δ') * HubbardTexture.sq2 (p₀.line y *ᵥ u) +
          (1 + 1 / δ') * HubbardTexture.sq2 (p₀.line y *ᵥ r) := by
        rw [Matrix.mulVec_add]; exact sq2_add_young_gen_2d hδ' _ _
      have hα0 : 0 ≤ W.α := W.elliptic.le
      have hc : 0 ≤ (1 - W.α) / 2 := by linarith [W.upper]
      have hbd_r : W.α * HubbardTexture.sq2 r +
          (1 - W.α) / 2 * (HubbardTexture.sq2 (p₀.line x *ᵥ r) + HubbardTexture.sq2 (p₀.line y *ᵥ r)) ≤
          HubbardTexture.sq2 r := by
        have hb := (p₀.bond_bounds W x y r).2
        unfold Pair.bondForm at hb
        simp only [true_and, ite_eq_right hcond] at hb
        exact hb
      have hstep1 :
          W.α * HubbardTexture.sq2 (u + r) +
            (1 - W.α) / 2 * (HubbardTexture.sq2 (p₀.line x *ᵥ (u + r)) + HubbardTexture.sq2 (p₀.line y *ᵥ (u + r))) ≤
          (1 + δ') * (W.α * HubbardTexture.sq2 u +
            (1 - W.α) / 2 * (HubbardTexture.sq2 (p₀.line x *ᵥ u) + HubbardTexture.sq2 (p₀.line y *ᵥ u))) +
          (1 + 1 / δ') * (W.α * HubbardTexture.sq2 r +
            (1 - W.α) / 2 * (HubbardTexture.sq2 (p₀.line x *ᵥ r) + HubbardTexture.sq2 (p₀.line y *ᵥ r))) := by
        nlinarith [mul_le_mul_of_nonneg_left hy0 hα0,
          mul_le_mul_of_nonneg_left (add_le_add hyx hyy) hc]
      exact hstep1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbd_r (by positivity)))
  let g : Sites .d2 L → Orb .d2 L → Spinor :=
    fun z k j => if z ∈ Ω then 0 else -p₀.F (z, j) k
  have hg_sum : ∀ z : Sites .d2 L,
      ∑ k : Orb .d2 L, HubbardTexture.sq2 (g z k) =
        if z ∈ Ω then 0 else ∑ i : Fin 2, (p₀.Γ (z, i) (z, i)).re := by
    intro z
    by_cases hz : z ∈ Ω
    · simp [g, hz, HubbardTexture.sq2]
    · simp only [hz, ↓reduceIte]
      have heq : ∀ k : Orb .d2 L, HubbardTexture.sq2 (g z k) =
          HubbardTexture.sq2 (fun j => p₀.F (z, j) k) := fun k => by
        unfold HubbardTexture.sq2; refine Finset.sum_congr rfl fun j _ => by simp [g, hz]
      simp_rw [heq]
      exact p₀.row_identity z
  have hshift_each : ∀ (a : Fin Dim.d2.toNat) (t : ℕ), W.s ≤ t →
      p₁.shifted Finset.univ R (p₁.bondForm W) a t ≤
        (1 + δ') * p₀.shifted Finset.univ R (p₀.bondForm W) a t +
          4 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * p₀.localTrace Ωᶜ := by
    intro a t ht
    let S : Sites .d2 L := Pi.single a (t : ZMod L)
    have hdelta : ∀ (x : Sites .d2 L) (k : Orb .d2 L),
        p₁.deltaColumn x (x + S) k =
          p₀.deltaColumn x (x + S) k + (g (x + S) k - g x k) := by
      intro x k; ext j
      simp only [Pair.deltaColumn, Pi.add_apply, Pi.sub_apply, hF, g]
      by_cases hx : x ∈ Ω <;> by_cases hy : x + S ∈ Ω <;> simp [hx, hy] <;> ring
    have hpoint : ∀ x : Sites .d2 L,
        ∑ k : Orb .d2 L, p₁.bondForm W x (x + S) (p₁.deltaColumn x (x + S) k) ≤
        (1 + δ') * (∑ k : Orb .d2 L, p₀.bondForm W x (x + S) (p₀.deltaColumn x (x + S) k)) +
          (1 + 1 / δ') *
            (2 * (if x + S ∈ Ω then 0 else ∑ i, (p₀.Γ (x + S, i) (x + S, i)).re) +
             2 * (if x ∈ Ω then 0 else ∑ i, (p₀.Γ (x, i) (x, i)).re)) := by
      intro x
      calc
        ∑ k, p₁.bondForm W x (x + S) (p₁.deltaColumn x (x + S) k)
          = ∑ k, p₀.bondForm W x (x + S) (p₁.deltaColumn x (x + S) k) :=
            Finset.sum_congr rfl fun k _ => hbf_eq x (x + S) _
        _ ≤ ∑ k, ((1 + δ') * p₀.bondForm W x (x + S) (p₀.deltaColumn x (x + S) k) +
              (1 + 1 / δ') * (2 * HubbardTexture.sq2 (g (x + S) k) + 2 * HubbardTexture.sq2 (g x k))) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [hdelta x k]
            exact (hbf_young x (x + S) _ _).trans (add_le_add le_rfl
              (mul_le_mul_of_nonneg_left (sq2_sub_le_two_gen_2d _ _) (by positivity)))
        _ = _ := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
              ← Finset.mul_sum, hg_sum]
    have hsum_x := Finset.sum_le_sum (s := Finset.univ) fun x _ => hpoint x
    have htr_sum :
        ∑ x : Sites .d2 L,
          (2 * (if x + S ∈ Ω then 0 else ∑ i, (p₀.Γ (x + S, i) (x + S, i)).re) +
           2 * (if x ∈ Ω then 0 else ∑ i, (p₀.Γ (x, i) (x, i)).re)) =
        4 * p₀.localTrace Ωᶜ := by
      have hone : ∑ x : Sites .d2 L,
          (if x ∈ Ω then (0 : ℝ) else ∑ i, (p₀.Γ (x, i) (x, i)).re) = p₀.localTrace Ωᶜ := by
        unfold Pair.localTrace
        have hite : ∀ x : Sites .d2 L,
            (if x ∈ Ω then (0 : ℝ) else ∑ i, (p₀.Γ (x, i) (x, i)).re) =
              if x ∈ Ωᶜ then ∑ i, (p₀.Γ (x, i) (x, i)).re else 0 := fun x => by
          by_cases hx : x ∈ Ω <;> simp [hx]
        simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
      have hshift_S : ∑ x : Sites .d2 L,
          (if x + S ∈ Ω then (0 : ℝ) else ∑ i, (p₀.Γ (x + S, i) (x + S, i)).re) =
          p₀.localTrace Ωᶜ :=
        (Equiv.sum_comp (Equiv.addRight S)
          (fun z => if z ∈ Ω then (0 : ℝ) else ∑ i, (p₀.Γ (z, i) (z, i)).re)).trans hone
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hshift_S, hone]
      ring
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htr_sum] at hsum_x
    have hs_pos : (0 : ℝ) < W.s := by exact_mod_cast W.first
    have hst : (W.s : ℝ) ≤ t := by exact_mod_cast ht
    have hR_t : (R / (t : ℝ)) ^ 2 ≤ (R / (W.s : ℝ)) ^ 2 := by
      rw [div_pow, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg R) (by positivity)
        (pow_le_pow_left₀ hs_pos.le hst 2)
    have htr_nn : 0 ≤ p₀.localTrace Ωᶜ :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
        (Complex.nonneg_iff.mp (p₀.positive.diag_nonneg (i := (x, i)))).1
    have hmul := mul_le_mul_of_nonneg_left hsum_x (sq_nonneg (R / (t : ℝ)))
    have hr_le : (R / (t : ℝ)) ^ 2 * ((1 + 1 / δ') * (4 * p₀.localTrace Ωᶜ)) ≤
        4 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * p₀.localTrace Ωᶜ := by
      have h1 := mul_le_mul_of_nonneg_right hR_t
        (show 0 ≤ (1 + 1 / δ') * (4 * p₀.localTrace Ωᶜ) by positivity)
      linarith
    unfold Pair.shifted
    simp only [Finset.mem_univ, ↓reduceIte]
    change (R / (t : ℝ)) ^ 2 *
        ∑ x : Sites .d2 L, ∑ k : Orb .d2 L, p₁.bondForm W x (x + S) (p₁.deltaColumn x (x + S) k) ≤
      (1 + δ') * ((R / (t : ℝ)) ^ 2 *
        ∑ x : Sites .d2 L, ∑ k : Orb .d2 L, p₀.bondForm W x (x + S) (p₀.deltaColumn x (x + S) k)) +
        4 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * p₀.localTrace Ωᶜ
    linarith
  unfold Pair.qbar
  have ha_each : ∀ a : Fin Dim.d2.toNat,
      HubbardFerro.scaleAvg W.n W.s (p₁.shifted Finset.univ R (p₁.bondForm W) a) ≤
        (1 + δ') * HubbardFerro.scaleAvg W.n W.s (p₀.shifted Finset.univ R (p₀.bondForm W) a) +
          4 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * p₀.localTrace Ωᶜ := by
    intro a
    change HubbardTexture.scaleAvg W.n W.s _ ≤
      (1 + δ') * HubbardTexture.scaleAvg W.n W.s _ + _
    rw [← HubbardTexture.scaleAvg_affine W.n W.s W.blocks W.first]
    exact HubbardTexture.scaleAvg_mono W.n W.s fun t htlo _ => hshift_each a t htlo
  have hsum_a := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin Dim.d2.toNat)))
    fun a _ => ha_each a
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin] at hsum_a
  have h2 : ((Dim.d2.toNat : ℕ) : ℝ) = 2 := by norm_num [Dim.toNat]
  rw [nsmul_eq_mul, h2] at hsum_a
  linarith

theorem qbar_scalePair_partTruncPair_le_partRawPair_2d {p l : ℕ} [NeZero p]
    (W : Window) (R : ℝ) {δ' : ℝ} (hδ' : 0 < δ')
    (P : PartDraw .d2 L p l) (Ω : Region .d2 L)
    (φ : TJConf (Sites .d2 L) → ℂ) (ω : CellIndex .d2 p → Label (Sites .d2 L))
    (ϕ : Sites .d2 L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1) :
    (Absorb.scalePair (partTruncPair P Ω φ ω) ϕ hϕ).qbar W R Finset.univ ≤
      (1 + δ') * (Absorb.scalePair (partRawPair P φ ω) ϕ hϕ).qbar W R Finset.univ +
        8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 *
          (Absorb.scalePair (partRawPair P φ ω) ϕ hϕ).localTrace Ωᶜ :=
  qbar_scalePair_truncate_le_2d W R hδ' (partRawPair P φ ω) Ω ϕ hϕ

end GeneralTrunc2D

/-! ### Part 2: Exact zero-Lipschitz-error weighted no-reading trace loss on `PartDraw` -/

section WeightedTraceLoss2D

variable {L : ℕ} [NeZero L]

private def weightedStepCost {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) (f : TJConf V → ℝ) (x y : V) (η : TJConf V) : ℝ :=
  if η x = none then
    if η y = none then ϕ x ^ 2 * ‖f η‖ ^ 2
    else (1 / 2 : ℝ) * ‖ϕ y • f (swapAt x y η) - (ϕ x * holeSign s x y η) • f η‖ ^ 2
  else 0

private lemma weightedStepCost_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) (f : TJConf V → ℝ) (x y : V) (η : TJConf V) :
    0 ≤ weightedStepCost s ϕ f x y η := by
  unfold weightedStepCost; split_ifs <;> positivity

private def weightedWalkCost {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) (f : TJConf V → ℝ) : V → List V → TJConf V → ℝ
  | _, [], _ => 0
  | x, y :: l, η => weightedStepCost s ϕ f x y η + weightedWalkCost s ϕ f y l (swapAt x y η)

private lemma weightedWalkCost_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) (f : TJConf V → ℝ) (x : V) (l : List V) (η : TJConf V) :
    0 ≤ weightedWalkCost s ϕ f x l η := by
  induction l generalizing x η with
  | nil => exact le_rfl
  | cons y l ih => exact add_nonneg (weightedStepCost_nonneg ..) (ih ..)

private def weightedPathCost {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) (f : TJConf V → ℝ) : V → List V → ℝ
  | _, [] => 0
  | x, y :: l => Outside.weightedOrdCost s ϕ x y f + weightedPathCost s ϕ f y l

private lemma sum_weightedWalkCost {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) (f : TJConf V → ℝ) (x : V) (l : List V) :
    ∑ η : TJConf V, weightedWalkCost s ϕ f x l η = weightedPathCost s ϕ f x l := by
  induction l generalizing x with
  | nil => simp [weightedWalkCost, weightedPathCost]
  | cons y l ih =>
    simp only [weightedWalkCost, weightedPathCost, Finset.sum_add_distrib]
    rw [Plaquette.sum_swapAt x y (weightedWalkCost s ϕ f y l), ih]
    rfl

/-- One-hole-scaled wave `f_Y` on the spectator-hole sector `Y`: equals `ϕ(u) • f(ζ)` whenever
`holes ζ = insert u Y` with `u ∉ Y`, and `0` otherwise. -/
private def sectorScale {V : Type*} [Fintype V] [DecidableEq V]
    (ϕ : V → ℝ) (f : TJConf V → ℝ) (Y : Finset V) (ζ : TJConf V) : ℝ :=
  if Y ⊆ holes ζ ∧ (holes ζ \ Y).card = 1 then
    (∑ z ∈ holes ζ \ Y, ϕ z) * f ζ
  else 0

private lemma sectorScale_eq_at {V : Type*} [Fintype V] [DecidableEq V]
    (ϕ : V → ℝ) (f : TJConf V → ℝ) {x : V} {η : TJConf V} (hx : η x = none) :
    sectorScale ϕ f ((holes η).erase x) η = ϕ x * f η := by
  have hx_mem : x ∈ holes η := by simp [holes, hx]
  have hsub : (holes η).erase x ⊆ holes η := Finset.erase_subset x (holes η)
  have hsdiff : holes η \ (holes η).erase x = {x} := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨hz, hnot⟩; by_contra hne; exact hnot ⟨hne, hz⟩
    · rintro rfl; exact ⟨hx_mem, fun h => h.1 rfl⟩
  simp [sectorScale, hsub, hsdiff]

private lemma stepCost_sectorScale_eq {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) (f : TJConf V → ℝ) {x y : V} {η : TJConf V}
    (hx : η x = none) (hy_ne : y ≠ x) :
    Plaquette.stepCost s x y (sectorScale ϕ f ((holes η).erase x)) η =
      weightedStepCost s ϕ f x y η := by
  set Y := (holes η).erase x
  have hfη : sectorScale ϕ f Y η = ϕ x * f η := sectorScale_eq_at ϕ f hx
  unfold Plaquette.stepCost weightedStepCost
  simp only [hx, ↓reduceIte]
  by_cases hy : η y = none
  · simp only [hy, ↓reduceIte, hfη, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
  · simp only [hy, ↓reduceIte, hfη]
    have hyn : y ∉ Y := by simp [Y, holes, hy]
    have hswap_y : swapAt x y η y = none := by rw [Plaquette.swapAt_right, hx]
    have hY_eq : (holes (swapAt x y η)).erase y = Y :=
      Plaquette.erase_holes_swapAt hx hyn
    have hfswap : sectorScale ϕ f Y (swapAt x y η) = ϕ y * f (swapAt x y η) := by
      rw [← hY_eq]; exact sectorScale_eq_at ϕ f hswap_y
    rw [hfswap]
    have halg : ϕ y * f (swapAt x y η) - holeSign s x y η • (ϕ x * f η) =
        ϕ y • f (swapAt x y η) - (ϕ x * holeSign s x y η) • f η := by
      simp only [smul_eq_mul]; ring
    rw [halg]

private lemma walkCost_sectorScale_eq {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (hirr : ∀ u v, R u v → u ≠ v)
    (s : SignRule V) (ϕ : V → ℝ) (f : TJConf V → ℝ) (x : V) (l : List V) (η : TJConf V)
    (hW : Plaquette.IsWalk R x l) (hx : η x = none) (hclear : ∀ y ∈ l, y ∉ (holes η).erase x) :
    Plaquette.walkCost s (sectorScale ϕ f ((holes η).erase x)) x l η =
      weightedWalkCost s ϕ f x l η := by
  induction l generalizing x η with
  | nil => simp [Plaquette.walkCost, weightedWalkCost]
  | cons y l ih =>
    have hxy : x ≠ y := hirr x y hW.1
    have hy : y ∉ (holes η).erase x := hclear y List.mem_cons_self
    have hY_eq : (holes (swapAt x y η)).erase y = (holes η).erase x :=
      Plaquette.erase_holes_swapAt hx hy
    simp only [Plaquette.walkCost, weightedWalkCost]
    rw [stepCost_sectorScale_eq s ϕ f hx hxy.symm, ← hY_eq]
    congr 1
    exact ih y (swapAt x y η) hW.2 (by rw [Plaquette.swapAt_right, hx]) fun z hz => by
      rw [hY_eq]; exact hclear z (List.mem_cons_of_mem y hz)

private lemma weighted_walk_blocked {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (hirr : ∀ u v, R u v → u ≠ v)
    (s : SignRule V) (ϕ : V → ℝ) (f : TJConf V → ℝ) (x : V) (l : List V) (η : TJConf V)
    (hW : Plaquette.IsWalk R x l) (hx : η x = none) (hl : ∃ y ∈ l, y ∈ (holes η).erase x) :
    ‖sectorScale ϕ f ((holes η).erase x) η‖ ^ 2 ≤
      2 * (l.length : ℝ) * weightedWalkCost s ϕ f x l η := by
  induction l generalizing x η with
  | nil => simp at hl
  | cons y l ih =>
    have hxy : x ≠ y := hirr x y hW.1
    by_cases hy : y ∈ (holes η).erase x
    · have hyn : η y = none := Plaquette.mem_holes.mp (Finset.mem_of_mem_erase hy)
      have h1 : weightedStepCost s ϕ f x y η = ‖sectorScale ϕ f ((holes η).erase x) η‖ ^ 2 := by
        rw [← stepCost_sectorScale_eq s ϕ f hx hxy.symm]
        simp [Plaquette.stepCost, hx, hyn]
      have h2 := weightedWalkCost_nonneg s ϕ f y l (swapAt x y η)
      simp only [weightedWalkCost, List.length_cons, h1]
      push_cast
      have h3 : (0 : ℝ) ≤ (l.length : ℝ) := by positivity
      have h4 : (0 : ℝ) ≤ ‖sectorScale ϕ f ((holes η).erase x) η‖ ^ 2 := by positivity
      nlinarith [mul_nonneg h3 h4, mul_nonneg h3 h2]
    · have hZ := Plaquette.erase_holes_swapAt hx hy
      have h2 := ih y (swapAt x y η) hW.2 (by rw [Plaquette.swapAt_right, hx]) (by
        obtain ⟨z, hz, hz'⟩ := hl
        rcases List.mem_cons.mp hz with rfl | hz
        · exact absurd hz' hy
        · exact ⟨z, hz, by rw [hZ]; exact hz'⟩)
      rw [hZ] at h2
      have h1 := Plaquette.covariant_step s (sectorScale ϕ f ((holes η).erase x)) hx hy
      rw [stepCost_sectorScale_eq s ϕ f hx hxy.symm] at h1
      rw [← norm_neg, neg_sub] at h1
      rw [← Plaquette.norm_spectSign_smul s ((holes η).erase x) y] at h2
      have h3 := Plaquette.norm_add_sq_le_of (weightedWalkCost_nonneg s ϕ f y l _) h1 h2
      rw [sub_add_cancel, Plaquette.norm_spectSign_smul] at h3
      simpa only [weightedWalkCost, List.length_cons] using h3

/-- **Exact zero-Lipschitz-error weighted closed-loop singlet bound**:
for any closed walks `l₁, l₂` as in `Plaquette.singletIn_le_of_loops` with `IsWalk`,
`ϕ(x)² * singletIn i j (η x = none) f ≤ n * (2 * weightedPathCost s ϕ f x l₁ + weightedPathCost s ϕ f x l₂)`. -/
private lemma weighted_singletIn_le_of_loops {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (hirr : ∀ u v, R u v → u ≠ v)
    (s : SignRule V) (ϕ : V → ℝ) (f : TJConf V → ℝ) {x i j k : V} {l₁ l₂ : List V}
    {n : ℕ} (hW1 : Plaquette.IsWalk R x l₁) (hW2 : Plaquette.IsWalk R x l₂)
    (hn1 : l₁.length ≤ n) (hn2 : l₂.length ≤ n)
    (he1 : Plaquette.walkLast x l₁ = x) (he2 : Plaquette.walkLast x l₂ = x)
    (hP1 : Plaquette.walkPerm x l₁ i = j ∧ Plaquette.walkPerm x l₁ j = k ∧
      Plaquette.walkPerm x l₁ k = i ∧
      ∀ z, z ≠ i → z ≠ j → z ≠ k → Plaquette.walkPerm x l₁ z = z)
    (hP2 : Plaquette.walkPerm x l₂ k = j ∧ Plaquette.walkPerm x l₂ j = i ∧
      Plaquette.walkPerm x l₂ i = k ∧
      ∀ z, z ≠ k → z ≠ j → z ≠ i → Plaquette.walkPerm x l₂ z = z)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hkx : k ≠ x) (hk : k ∈ l₁)
    (hsub : ∀ y ∈ l₂, y ∈ l₁) :
    ϕ x ^ 2 * singletIn i j (fun η => η x = none) f ≤
      (n : ℝ) * (2 * weightedPathCost s ϕ f x l₁ + weightedPathCost s ϕ f x l₂) := by
  have key : ∀ η : TJConf V,
      (if η x = none ∧ η i ≠ none ∧ η j ≠ none then
        ϕ x ^ 2 * (‖f (swapAt i j η) - f η‖ ^ 2 / 4) else 0) ≤
      (n : ℝ) * (weightedWalkCost s ϕ f x l₁ η +
        weightedWalkCost s ϕ f x l₁ (swapAt i j η) + weightedWalkCost s ϕ f x l₂ η) := by
    intro η
    have c1 := weightedWalkCost_nonneg s ϕ f x l₁ η
    have c2 := weightedWalkCost_nonneg s ϕ f x l₁ (swapAt i j η)
    have c3 := weightedWalkCost_nonneg s ϕ f x l₂ η
    have hn1' : (l₁.length : ℝ) ≤ n := by exact_mod_cast hn1
    have hn2' : (l₂.length : ℝ) ≤ n := by exact_mod_cast hn2
    have hn0 : (0 : ℝ) ≤ n := by positivity
    split_ifs with h
    swap
    · positivity
    obtain ⟨hx, hi, hj⟩ := h
    have hix : x ≠ i := fun e => hi (e ▸ hx)
    have hjx : x ≠ j := fun e => hj (e ▸ hx)
    have hx' : swapAt i j η x = none := by
      rw [swapAt, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hix hjx, hx]
    have hholes : holes (swapAt i j η) = holes η := by
      ext z
      simp only [Plaquette.mem_holes, swapAt, Function.comp_apply]
      by_cases hzi : z = i
      · subst hzi; simp [hi, hj]
      · by_cases hzj : z = j
        · subst hzj; simp [hi, hj]
        · rw [Equiv.swap_apply_of_ne_of_ne hzi hzj]
    let ψ := sectorScale ϕ f ((holes η).erase x)
    have hψ_η : ψ η = ϕ x * f η := sectorScale_eq_at ϕ f hx
    have hψ_sw : ψ (swapAt i j η) = ϕ x * f (swapAt i j η) := by
      have heq : (holes (swapAt i j η)).erase x = (holes η).erase x := by rw [hholes]
      dsimp only [ψ]; rw [← heq]; exact sectorScale_eq_at ϕ f hx'
    have hdiff_eq : ϕ x ^ 2 * (‖f (swapAt i j η) - f η‖ ^ 2 / 4) =
        ‖ψ (swapAt i j η) - ψ η‖ ^ 2 / 4 := by
      rw [hψ_sw, hψ_η, ← mul_sub, norm_mul, mul_pow]
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    rw [hdiff_eq]
    by_cases hb : ∃ y ∈ l₁, y ∈ (holes η).erase x
    · have b1 := weighted_walk_blocked R hirr s ϕ f x l₁ η hW1 hx hb
      have b2 := weighted_walk_blocked R hirr s ϕ f x l₁ (swapAt i j η) hW1 hx'
        (by rw [hholes]; exact hb)
      rw [hholes] at b2
      have b1' := b1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hn1' zero_le_two) c1)
      have b2' := b2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hn1' zero_le_two) c2)
      have t1 : ‖ψ (swapAt i j η) - ψ η‖ ^ 2 ≤ (‖ψ (swapAt i j η)‖ + ‖ψ η‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
      have p3 : 0 ≤ (n : ℝ) * weightedWalkCost s ϕ f x l₂ η := mul_nonneg hn0 c3
      nlinarith [sq_nonneg (‖ψ (swapAt i j η)‖ - ‖ψ η‖)]
    · push Not at hb
      have closed : ∀ {l : List V}, Plaquette.IsWalk R x l → Plaquette.walkLast x l = x →
          (∀ y ∈ l, y ∈ l₁) → (l.length : ℝ) ≤ (n : ℝ) →
          ‖ψ (η ∘ Plaquette.walkPerm x l) - ψ η‖ ^ 2 ≤
            2 * (n : ℝ) * weightedWalkCost s ϕ f x l η := by
        intro l hWl hl hs hln
        have hwc := Plaquette.walk_clear s ψ x l η hx fun y hy => hb y (hs y hy)
        rw [hl, ← smul_sub, Plaquette.norm_spectSign_smul] at hwc
        have heq_w : Plaquette.walkCost s ψ x l η = weightedWalkCost s ϕ f x l η :=
          walkCost_sectorScale_eq R hirr s ϕ f x l η hWl hx fun y hy => hb y (hs y hy)
        rw [heq_w] at hwc
        exact hwc.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hln zero_le_two) (weightedWalkCost_nonneg ..))
      have q1 := closed hW1 he1 (fun _ h => h) hn1'
      have q2 := closed hW2 he2 hsub hn2'
      have hkn : η k ≠ none := fun h => hb k hk (by simp [Plaquette.mem_holes, h, hkx])
      have p1 : 0 ≤ (n : ℝ) * weightedWalkCost s ϕ f x l₁ η := mul_nonneg hn0 c1
      have p2 : 0 ≤ (n : ℝ) * weightedWalkCost s ϕ f x l₁ (swapAt i j η) := mul_nonneg hn0 c2
      have p3 : 0 ≤ (n : ℝ) * weightedWalkCost s ϕ f x l₂ η := mul_nonneg hn0 c3
      rcases Plaquette.two_of_three hi hj hkn with e | e | e
      · have hsw_eq : swapAt i j η = η := by
          funext z; simp only [swapAt, Function.comp_apply]
          by_cases hzi : z = i
          · subst hzi; simp [e]
          · by_cases hzj : z = j
            · subst hzj; simp [e]
            · rw [Equiv.swap_apply_of_ne_of_ne hzi hzj]
        rw [congrArg ψ hsw_eq, sub_self, norm_zero]
        nlinarith
      · have hsw_eq : swapAt i j η = η ∘ Plaquette.walkPerm x l₁ := by
          funext z; simp only [swapAt, Function.comp_apply]
          by_cases hzi : z = i
          · subst hzi; simp [hP1.1]
          · by_cases hzj : z = j
            · subst hzj; simp [hP1.2.1, e]
            · rw [Equiv.swap_apply_of_ne_of_ne hzi hzj]
              by_cases hzk : z = k
              · subst hzk; rw [hP1.2.2.1, e]
              · rw [hP1.2.2.2 z hzi hzj hzk]
        rw [congrArg ψ hsw_eq]
        nlinarith
      · have hsw_eq : swapAt i j η = η ∘ Plaquette.walkPerm x l₂ := by
          funext z; simp only [swapAt, Function.comp_apply]
          by_cases hzi : z = i
          · subst hzi; simp [hP2.2.2.1, e]
          · by_cases hzj : z = j
            · subst hzj; simp [hP2.2.1]
            · rw [Equiv.swap_apply_of_ne_of_ne hzi hzj]
              by_cases hzk : z = k
              · subst hzk; rw [hP2.1, e]
              · rw [hP2.2.2.2 z hzk hzj hzi]
        rw [congrArg ψ hsw_eq]
        nlinarith
  have hsum := Finset.sum_le_sum fun η (_ : η ∈ Finset.univ) => key η
  have hlhs : ∑ η : TJConf V, (if η x = none ∧ η i ≠ none ∧ η j ≠ none then
      ϕ x ^ 2 * (‖f (swapAt i j η) - f η‖ ^ 2 / 4) else 0) =
      ϕ x ^ 2 * singletIn i j (fun η => η x = none) f := by
    unfold singletIn
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => by split_ifs <;> ring
  rw [hlhs, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_weightedWalkCost, Plaquette.sum_swapAt i j (weightedWalkCost s ϕ f x l₁),
    sum_weightedWalkCost, sum_weightedWalkCost] at hsum
  linarith

private lemma sum_weightedPathCost_le (R : ℝ) (hR : 0 < R) (ϕ : Sites .d2 L → ℝ) (f : Wave .d2 L)
    {z : Sites .d2 L} {w : List (Sites .d2 L)}
    (hw : Plaquette.IsWalk (torusGraph 2 L).Adj z w) :
    ∑ x : Sites .d2 L, weightedPathCost (stdSign _) ϕ f (x + z) (w.map (x + ·)) ≤
      (w.length : ℝ) * (1 / R ^ 2) * Absorb.weightedKinetic .d2 R ϕ f := by
  induction w generalizing z with
  | nil => simp [weightedPathCost]
  | cons y w ih =>
    simp only [List.map_cons, weightedPathCost, Finset.sum_add_distrib, List.length_cons]
    have hstep : ∑ x : Sites .d2 L, Outside.weightedOrdCost (stdSign _) ϕ (x + z) (x + y) f ≤
        (1 / R ^ 2) * Absorb.weightedKinetic .d2 R ϕ f := by
      let g : Sites .d2 L → Sites .d2 L × Sites .d2 L := fun x => (x + z, x + y)
      have hinj : Set.InjOn g ((Finset.univ : Finset (Sites .d2 L)) : Set (Sites .d2 L)) :=
        fun x₁ _ x₂ _ h => add_right_cancel (Prod.mk.inj h).1
      have hsub : Finset.univ.image g ⊆ bonds .d2 L Finset.univ := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩
        rw [bonds, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨Finset.mem_univ _, Finset.mem_univ _⟩, Plaquette.adj_add_left hw.1⟩
      have h1 : ∑ x : Sites .d2 L, Outside.weightedOrdCost (stdSign _) ϕ (x + z) (x + y) f ≤
          ∑ e ∈ bonds .d2 L Finset.univ, Outside.weightedOrdCost (stdSign _) ϕ e.1 e.2 f := by
        rw [← Finset.sum_image (f := fun e : Sites .d2 L × Sites .d2 L =>
          Outside.weightedOrdCost (stdSign _) ϕ e.1 e.2 f) hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Outside.weightedOrdCost_nonneg ..
      have h2 : (1 / R ^ 2) * Absorb.weightedKinetic .d2 R ϕ f =
          ∑ e ∈ bonds .d2 L Finset.univ, Outside.weightedOrdCost (stdSign _) ϕ e.1 e.2 f := by
        change (1 / R ^ 2) * (R ^ 2 *
          ∑ e ∈ bonds .d2 L Finset.univ, Outside.weightedOrdCost (stdSign _) ϕ e.1 e.2 f) = _
        field_simp [hR.ne']
      linarith
    have hrest := ih hw.2
    push_cast
    linarith

private lemma weighted_singletIn_offsets_le_2d {b : ℕ} (hb : 1 ≤ b)
    (hL : 24 * (2 * b) + 2 * b + 6 < L) {R : ℝ} (hR : 0 < R)
    (ϕ : Sites .d2 L → ℝ) (f : Wave .d2 L)
    (u u' : Fin 2 → ℤ) (hu : ∀ j, |u j| ≤ b) (hu' : ∀ j, |u' j| ≤ b)
    (h0 : u ≠ 0) (h0' : u' ≠ 0) (hne : u ≠ u') :
    ∑ x : Sites .d2 L, ϕ x ^ 2 *
      singletIn (x + (Plaquette.toTorus (L := L) u : Sites .d2 L))
        (x + (Plaquette.toTorus (L := L) u' : Sites .d2 L))
        (fun η => η x = none) f ≤
    Loops.loopConst 2 * (b : ℝ) ^ 2 * (1 / R ^ 2) * Absorb.weightedKinetic .d2 R ϕ f := by
  obtain ⟨l_tor, P, Q, R', hw1, hlen, ha1, ha2, ha3, ha4, hneq, hpr, hpu, hqu'⟩ :=
    Crude.exists_nat_torus_route (by decide : 2 ≤ 2) hL hu hu' h0 h0' hne
  let l_tor2 : List (Sites .d2 L) := l_tor
  let P2 : Sites .d2 L := P
  let Q2 : Sites .d2 L := Q
  let R2 : Sites .d2 L := R'
  let l₁ : List (Sites .d2 L) := Plaquette.loop 0 l_tor2 P2 Q2 R2
  let l₂ : List (Sites .d2 L) := Plaquette.loop 0 l_tor2 R2 Q2 P2
  have hsym : ∀ u₁ u₂ : Sites .d2 L, (torusGraph 2 L).Adj u₁ u₂ → (torusGraph 2 L).Adj u₂ u₁ :=
    fun _ _ h => h.symm
  have hW1 : Plaquette.IsWalk (torusGraph Dim.d2.toNat L).Adj 0 l₁ :=
    Plaquette.isWalk_loop hsym hw1 ha1 ha2 ha3 ha4
  have hW2 : Plaquette.IsWalk (torusGraph Dim.d2.toNat L).Adj 0 l₂ :=
    Plaquette.isWalk_loop hsym hw1 ha4.symm ha3.symm ha2.symm ha1.symm
  let n : ℕ := 24 * (2 * b) + 4
  have hlen2 : l_tor2.length ≤ 12 * (2 * b) := hlen
  have hN1 : l₁.length ≤ n := by
    have hl1 := Plaquette.length_loop (0 : Sites .d2 L) l_tor2 P2 Q2 R2
    dsimp only [l₁, n] at hl1 ⊢; omega
  have hN2 : l₂.length ≤ n := by
    have hl2 := Plaquette.length_loop (0 : Sites .d2 L) l_tor2 R2 Q2 P2
    dsimp only [l₂, n] at hl2 ⊢; omega
  have hN1' : (l₁.length : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hN1
  have hN2' : (l₂.length : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hN2
  have hpt : ∀ x : Sites .d2 L,
      ϕ x ^ 2 * singletIn (x + (Plaquette.toTorus (L := L) u : Sites .d2 L))
        (x + (Plaquette.toTorus (L := L) u' : Sites .d2 L))
        (fun η => η x = none) f ≤
      (n : ℝ) * (2 * weightedPathCost (stdSign _) ϕ f (x + 0) (l₁.map (x + ·)) +
        weightedPathCost (stdSign _) ϕ f (x + 0) (l₂.map (x + ·))) := by
    intro x
    have inj : Function.Injective (x + · : Sites .d2 L → Sites .d2 L) := add_right_injective x
    have hadj_x : ∀ a b : Sites .d2 L, (torusGraph Dim.d2.toNat L).Adj a b →
        (torusGraph Dim.d2.toNat L).Adj (x + a) (x + b) :=
      fun _ _ h => Plaquette.adj_add_left (x := (x : Site 2 L)) h
    have hW1x : Plaquette.IsWalk (torusGraph Dim.d2.toNat L).Adj (x + 0) (l₁.map (x + ·)) :=
      Plaquette.isWalk_map (x + ·) hadj_x hW1
    have hW2x : Plaquette.IsWalk (torusGraph Dim.d2.toNat L).Adj (x + 0) (l₂.map (x + ·)) :=
      Plaquette.isWalk_map (x + ·) hadj_x hW2
    have e1 := Plaquette.loop_map (x + ·) 0 l_tor2 P2 Q2 R2
    have e2 := Plaquette.loop_map (x + ·) 0 l_tor2 R2 Q2 P2
    have el : Plaquette.walkLast (x + 0) (l_tor2.map (x + ·)) = x + Plaquette.walkLast 0 l_tor2 :=
      Plaquette.walkLast_map (x + ·) 0 l_tor2
    have eg : ∀ z : Sites .d2 L, Plaquette.walkPerm (x + 0) (l_tor2.map (x + ·)) (x + z) =
        x + Plaquette.walkPerm 0 l_tor2 z :=
      fun z => Loops.walkPerm_map_inj inj 0 z l_tor2
    have h1 : Plaquette.walkLast (x + 0) (l_tor2.map (x + ·)) ≠ x + P2 := by rw [el]; exact inj.ne ha1.1
    have h2 : Plaquette.walkLast (x + 0) (l_tor2.map (x + ·)) ≠ x + Q2 := by rw [el]; exact inj.ne hneq
    have h3 : Plaquette.walkLast (x + 0) (l_tor2.map (x + ·)) ≠ x + R2 := by rw [el]; exact inj.ne ha4.1.symm
    have c1 := Loops.walkPerm_loop_conj h1 h2 h3 (inj.ne ha2.1) (inj.ne hpr) (inj.ne ha3.1)
    have c2 := Loops.walkPerm_loop_conj h3 h2 h1 (inj.ne ha3.1.symm)
      (inj.ne hpr.symm) (inj.ne ha2.1.symm)
    obtain ⟨k0, k1⟩ := Loops.walkPerm_mem_loop (p := x + P2) (q := x + Q2) h3
    have ginj := (Plaquette.walkPerm (0 : Sites .d2 L) l_tor2).injective
    rw [eg, eg, eg] at c1 c2
    rw [eg] at k0 k1
    have hW1x' : Plaquette.IsWalk (torusGraph Dim.d2.toNat L).Adj (x + 0)
        (Plaquette.loop (x + 0) (l_tor2.map (x + ·)) (x + P2) (x + Q2) (x + R2)) := by
      rw [e1]; exact hW1x
    have hW2x' : Plaquette.IsWalk (torusGraph Dim.d2.toNat L).Adj (x + 0)
        (Plaquette.loop (x + 0) (l_tor2.map (x + ·)) (x + R2) (x + Q2) (x + P2)) := by
      rw [e2]; exact hW2x
    have hbase := weighted_singletIn_le_of_loops (torusGraph Dim.d2.toNat L).Adj (fun _ _ h => h.ne)
      (stdSign _) ϕ f (x := x + 0)
      (i := x + Plaquette.walkPerm 0 l_tor2 P2)
      (j := x + Plaquette.walkPerm 0 l_tor2 Q2)
      (k := x + Plaquette.walkPerm 0 l_tor2 R2)
      (l₁ := Plaquette.loop (x + 0) (l_tor2.map (x + ·)) (x + P2) (x + Q2) (x + R2))
      (l₂ := Plaquette.loop (x + 0) (l_tor2.map (x + ·)) (x + R2) (x + Q2) (x + P2))
      (n := n) hW1x' hW2x'
      (by rw [e1, List.length_map]; exact hN1) (by rw [e2, List.length_map]; exact hN2)
      (Plaquette.walkLast_loop ..) (Plaquette.walkLast_loop ..) c1 c2
      (inj.ne (ginj.ne ha2.1)) (inj.ne (ginj.ne hpr)) (inj.ne (ginj.ne ha3.1)) k0 k1
      (fun y hy => Plaquette.mem_loop_symm hy)
    rw [e1, e2] at hbase
    have hpu' : Plaquette.walkPerm (0 : Sites .d2 L) l_tor2 P2 = (Plaquette.toTorus (L := L) u : Sites .d2 L) := hpu
    have hqu'' : Plaquette.walkPerm (0 : Sites .d2 L) l_tor2 Q2 = (Plaquette.toTorus (L := L) u' : Sites .d2 L) := hqu'
    rw [hpu', hqu''] at hbase
    simpa only [add_zero] using hbase
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hp1 := sum_weightedPathCost_le R hR ϕ f hW1
  have hp2 := sum_weightedPathCost_le R hR ϕ f hW2
  have hk_nn : 0 ≤ (1 / R ^ 2) * Absorb.weightedKinetic .d2 R ϕ f :=
    mul_nonneg (by positivity) (Outside.weightedKinetic_nonneg R ϕ f)
  have h1 : ∑ x : Sites .d2 L, weightedPathCost (stdSign _) ϕ f (x + 0) (l₁.map (x + ·)) ≤
      (n : ℝ) * ((1 / R ^ 2) * Absorb.weightedKinetic .d2 R ϕ f) :=
    hp1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hN1' hk_nn)
  have h2 : ∑ x : Sites .d2 L, weightedPathCost (stdSign _) ϕ f (x + 0) (l₂.map (x + ·)) ≤
      (n : ℝ) * ((1 / R ^ 2) * Absorb.weightedKinetic .d2 R ϕ f) :=
    hp2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hN2' hk_nn)
  have hn_le : (n : ℝ) ≤ (24 * (2 : ℝ) + 4) * (b : ℝ) := by
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    dsimp only [n]; push_cast; nlinarith
  have hn_sq : 3 * (n : ℝ) ^ 2 ≤ Loops.loopConst 2 * (b : ℝ) ^ 2 := by
    unfold Loops.loopConst
    have hsq := pow_le_pow_left₀ (by positivity) hn_le 2
    rw [mul_pow] at hsq
    push_cast
    linarith
  calc
    ∑ x : Sites .d2 L, ϕ x ^ 2 *
        singletIn (x + (Plaquette.toTorus (L := L) u : Sites .d2 L))
          (x + (Plaquette.toTorus (L := L) u' : Sites .d2 L))
          (fun η => η x = none) f
      ≤ (n : ℝ) * (2 * ((n : ℝ) * ((1 / R ^ 2) * Absorb.weightedKinetic .d2 R ϕ f)) +
          (n : ℝ) * ((1 / R ^ 2) * Absorb.weightedKinetic .d2 R ϕ f)) :=
        hsum.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ = (3 * (n : ℝ) ^ 2) * ((1 / R ^ 2) * Absorb.weightedKinetic .d2 R ϕ f) := by ring
    _ ≤ (Loops.loopConst 2 * (b : ℝ) ^ 2) * ((1 / R ^ 2) * Absorb.weightedKinetic .d2 R ϕ f) :=
        mul_le_mul_of_nonneg_right hn_sq hk_nn
    _ = Loops.loopConst 2 * (b : ℝ) ^ 2 * (1 / R ^ 2) * Absorb.weightedKinetic .d2 R ϕ f := by ring

private lemma part_hi_flip_integral_le_loc {p l : ℕ} [NeZero p]
    (hp : CellParams L p l) (h2l : 2 * l ≤ L)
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
  refine hle.trans (le_of_eq ?_); ring

private lemma singletIn_waveToComplex_eq_loc (p' q' : Sites .d2 L)
    (Q : TJConf (Sites .d2 L) → Prop) [DecidablePred Q] (f : Wave .d2 L) :
    singletIn p' q' Q (waveToComplex f) = singletIn p' q' Q f := by
  unfold singletIn waveToComplex
  refine Finset.sum_congr rfl fun η _ => ?_
  split_ifs
  · rw [← Complex.ofReal_sub, Complex.norm_real]
  · rfl

set_option maxHeartbeats 1600000 in
/-- **Exact zero-Lipschitz-error weighted no-reading trace loss on a single `PartDraw .d2 L p l`**:
for ANY `D.allowed` state `f`, ANY cutoff `ϕ : Sites .d2 L → [0, 1]`, `2 * l ≤ q`, `100 * l + 6 < L`,
`0 < τ`, `0 < R`:
`∫ ω, W_ω * (scalePair (partRawPair P φ ω) ϕ hϕ).localTrace (partNoReadRegion τ P Z ω)ᶜ ∂m ≤ (partLossConst / τ²) * (l / R)² * weightedKinetic .d2 R ϕ f`. -/
theorem part_weighted_traceLoss_le {q p l M : ℕ} [NeZero p]
    (D : Grid .d2 L q) {J b τ R : ℝ} {u : Sites .d2 L → Kind} {f : Wave .d2 L}
    (hf : D.allowed J b M u f) (hp : CellParams L p l)
    (h2l : 2 * l ≤ q) (hL_big : 100 * l + 6 < L) (hτ : 0 < τ) (hR : 0 < R)
    (P : PartDraw .d2 L p l) (ϕ : Sites .d2 L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1) :
    let Z := Outside.nonVoidZone .d2 L q u
    (∫ ω, partSpinLabelWeight P (waveToComplex f) ω *
        (Absorb.scalePair (partRawPair P (waveToComplex f) ω) ϕ hϕ).localTrace
          (partNoReadRegion τ P Z ω)ᶜ
      ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) ≤
      (partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 * Absorb.weightedKinetic .d2 R ϕ f := by
  intro Z
  have hl : 1 ≤ l := hp.l_pos
  have h2l_pos : 1 ≤ 2 * l := by omega
  have h2lL : 2 * l ≤ L := by omega
  have h4l_lt : 4 * l < L := by omega
  have hL_loop : 24 * (2 * (2 * l)) + 2 * (2 * l) + 6 < L := by omega
  let φ := waveToComplex f
  let m := allMeasure (Sites .d2 L) (CellIndex .d2 p)
  have htrace_eq : ∀ ω : CellIndex .d2 p → Label (Sites .d2 L),
      partSpinLabelWeight P φ ω *
        (Absorb.scalePair (partRawPair P φ ω) ϕ hϕ).localTrace (partNoReadRegion τ P Z ω)ᶜ =
      ∑ x : Sites .d2 L, ∑ X : Finset (Sites .d2 L),
        if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then
          ϕ x ^ 2 * ‖partLabelAmp P φ ω X‖ ^ 2
        else 0 := by
    intro ω
    let wt : Sites .d2 L → ℝ := fun x =>
      if x ∈ (partNoReadRegion τ P Z ω)ᶜ then ϕ x ^ 2 else 0
    have hloc : (Absorb.scalePair (partRawPair P φ ω) ϕ hϕ).localTrace (partNoReadRegion τ P Z ω)ᶜ =
        ∑ x : Sites .d2 L, wt x * ∑ i : Fin 2, ((partRawPair P φ ω).Γ (x, i) (x, i)).re := by
      change (Outside.scalePair (partRawPair P φ ω) ϕ hϕ).localTrace (partNoReadRegion τ P Z ω)ᶜ = _
      rw [Outside.scalePair_localTrace]
      dsimp only [wt]
      simp_rw [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hloc, partSpinLabelWeight_mul_partRawPair_trace P φ ω wt]
    calc
      ∑ X : Finset (Sites .d2 L), (∑ x ∈ X, wt x) * ‖partLabelAmp P φ ω X‖ ^ 2
        = ∑ X : Finset (Sites .d2 L), ∑ x : Sites .d2 L,
            if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then
              ϕ x ^ 2 * ‖partLabelAmp P φ ω X‖ ^ 2
            else 0 := by
          refine Finset.sum_congr rfl fun X _ => ?_
          rw [Finset.sum_mul, ← Finset.sum_subset (Finset.subset_univ X)]
          · refine Finset.sum_congr rfl fun x hx => ?_
            dsimp only [wt]
            by_cases hR' : x ∈ partNoReadRegion τ P Z ω <;> simp [hx, hR']
          · intro x _ hx; simp [hx]
      _ = _ := Finset.sum_comm
  have hper_xX : ∀ (x : Sites .d2 L) (X : Finset (Sites .d2 L)),
      Integrable (fun ω =>
        if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then ϕ x ^ 2 * ‖partLabelAmp P φ ω X‖ ^ 2 else 0) m ∧
      (∫ ω, (if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then
          ϕ x ^ 2 * ‖partLabelAmp P φ ω X‖ ^ 2 else 0) ∂m) ≤
      if x ∈ X then
        (1 / (τ ^ 2 * (l : ℝ) ^ 4)) * (ϕ x ^ 2 *
          ∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
            ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
              pairE p' q' (holeVec φ X))
      else 0 := by
    intro x X
    by_cases hxX : x ∈ X
    · by_cases hsubZ : partCell P (partCellOf P x) ⊆ Z
      · have hint_lhs : Integrable (fun ω =>
            if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then
              ϕ x ^ 2 * ‖partLabelAmp P φ ω X‖ ^ 2 else 0) m := by
          refine integrable_part_by_region τ P Z
            (fun Ω₀ ω => if x ∈ X ∧ x ∉ Ω₀ then ϕ x ^ 2 * ‖partLabelAmp P φ ω X‖ ^ 2 else 0)
            fun Ω₀ => ?_
          by_cases hcond : x ∈ X ∧ x ∉ Ω₀
          · simp only [ite_eq_left hcond]
            exact ((integral_ampl (partCellOf P) X (holeVec φ X) (holeVec_dummy φ X)).1).const_mul _
          · simp only [ite_eq_right hcond]; exact integrable_zero _ _ _
        obtain ⟨hint_rhs, hle_rhs⟩ :=
          part_hi_flip_integral_le_loc hp h2lL P X (holeVec φ X) (holeVec_dummy φ X) (partCellOf P x) hτ
        refine ⟨hint_lhs, ?_⟩
        have hpt_le : ∀ ω : CellIndex .d2 p → Label (Sites .d2 L),
            (if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then
              ϕ x ^ 2 * ‖partLabelAmp P φ ω X‖ ^ 2 else 0) ≤
            ϕ x ^ 2 * (if τ * ((partCell P (partCellOf P x)).card : ℝ) <
                ((ω (partCellOf P x)).2.card : ℝ) then
              ‖ampl (partCellOf P) X ω (holeVec φ X)‖ ^ 2 else 0) := by
          intro ω
          by_cases hc : x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω
          · have hnot : ¬(((ω (partCellOf P x)).2 ∩ partCell P (partCellOf P x)).card : ℝ) ≤
                τ * ((partCell P (partCellOf P x)).card : ℝ) := fun hle_c =>
              hc.2 ((mem_partNoReadRegion_iff hp h2lL).mpr ⟨hsubZ, hle_c⟩)
            have hcard_le : (((ω (partCellOf P x)).2 ∩ partCell P (partCellOf P x)).card : ℝ) ≤
                ((ω (partCellOf P x)).2.card : ℝ) := by
              exact_mod_cast Finset.card_le_card Finset.inter_subset_left
            have hlt : τ * ((partCell P (partCellOf P x)).card : ℝ) <
                ((ω (partCellOf P x)).2.card : ℝ) := lt_of_lt_of_le (not_le.mp hnot) hcard_le
            rw [ite_eq_left hc, ite_eq_left hlt]
            exact le_rfl
          · rw [ite_eq_right hc]
            split_ifs <;> positivity
        rw [ite_eq_left hxX]
        have hstep1 : (∫ ω, (if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then
              ϕ x ^ 2 * ‖partLabelAmp P φ ω X‖ ^ 2 else 0) ∂m) ≤
            ϕ x ^ 2 * (1 / (τ ^ 2 * ((partCell P (partCellOf P x)).card : ℝ) ^ 2) *
              ∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
                ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
                  pairE p' q' (holeVec φ X)) := by
          calc
            (∫ ω, (if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then
                ϕ x ^ 2 * ‖partLabelAmp P φ ω X‖ ^ 2 else 0) ∂m)
              ≤ ∫ ω, (ϕ x ^ 2 * (if τ * ((partCell P (partCellOf P x)).card : ℝ) <
                  ((ω (partCellOf P x)).2.card : ℝ) then
                ‖ampl (partCellOf P) X ω (holeVec φ X)‖ ^ 2 else 0)) ∂m :=
                integral_mono hint_lhs (hint_rhs.const_mul (ϕ x ^ 2)) hpt_le
            _ = ϕ x ^ 2 * ∫ ω, (if τ * ((partCell P (partCellOf P x)).card : ℝ) <
                  ((ω (partCellOf P x)).2.card : ℝ) then
                ‖ampl (partCellOf P) X ω (holeVec φ X)‖ ^ 2 else 0) ∂m :=
                integral_const_mul _ _
            _ ≤ _ := mul_le_mul_of_nonneg_left hle_rhs (sq_nonneg _)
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
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv hsum_nn) (sq_nonneg (ϕ x))
        have h1' : ϕ x ^ 2 * (1 / (τ ^ 2 * (l : ℝ) ^ 4) *
            ∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
              ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
                pairE p' q' (holeVec φ X)) =
            1 / (τ ^ 2 * (l : ℝ) ^ 4) * (ϕ x ^ 2 *
              ∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
                ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
                  pairE p' q' (holeVec φ X)) := by ring
        exact hstep1.trans (h1.trans h1'.le)
      · have hzero : (fun ω : CellIndex .d2 p → Label (Sites .d2 L) =>
            if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then
              ϕ x ^ 2 * ‖partLabelAmp P φ ω X‖ ^ 2 else 0) = fun _ => 0 := by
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
        exact mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by norm_num)))
    · have hzero : (fun ω : CellIndex .d2 p → Label (Sites .d2 L) =>
          if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then
            ϕ x ^ 2 * ‖partLabelAmp P φ ω X‖ ^ 2 else 0) = fun _ => 0 := by
        funext ω; rw [ite_eq_right (fun h => hxX h.1)]
      rw [hzero, ite_eq_right hxX]
      exact ⟨integrable_zero _ _ _, by rw [integral_zero]⟩
  rw [integral_congr_ae (Filter.Eventually.of_forall htrace_eq)]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun X _ => (hper_xX x X).1]
  have hsum_int :
      (∑ x : Sites .d2 L,
        ∫ ω, (∑ X : Finset (Sites .d2 L),
          if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then
            ϕ x ^ 2 * ‖partLabelAmp P φ ω X‖ ^ 2 else 0) ∂m) ≤
      (1 / (τ ^ 2 * (l : ℝ) ^ 4)) *
        ∑ x : Sites .d2 L, ϕ x ^ 2 * ∑ X : Finset (Sites .d2 L),
          if x ∈ X then
            ∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
              ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
                pairE p' q' (holeVec φ X)
          else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [integral_finsetSum _ fun X _ => (hper_xX x X).1, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun X _ => ?_
    have h1 := (hper_xX x X).2
    by_cases hxX : x ∈ X
    · simp only [hxX, ↓reduceIte] at h1 ⊢; linarith only [h1]
    · simp only [hxX, ↓reduceIte, mul_zero] at h1 ⊢; exact h1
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
  have hshift0 : shift2 0 = 0 := funext fun j => by change ((0 : ℤ) : ZMod L) = 0; simp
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
      · intro h0; dsimp only at h0; apply hne_px; rw [← hp_eq, h0, hshift0, add_zero]
      · intro h0; dsimp only at h0; apply hne_qx; rw [← hq_eq, h0, hshift0, add_zero]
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
  have hsum_all :
      (∑ x : Sites .d2 L, ϕ x ^ 2 * ∑ X : Finset (Sites .d2 L),
        if x ∈ X then
          ∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
            ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
              pairE p' q' (holeVec φ X)
        else 0) ≤
      partLossConst * (l : ℝ) ^ 6 * (1 / R ^ 2) * Absorb.weightedKinetic .d2 R ϕ f := by
    have hstep1 :
        (∑ x : Sites .d2 L, ϕ x ^ 2 * ∑ X : Finset (Sites .d2 L),
          if x ∈ X then
            ∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
              ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
                pairE p' q' (holeVec φ X)
          else 0) ≤
        ∑ uu ∈ pairs, ∑ x : Sites .d2 L, ϕ x ^ 2 * ∑ X : Finset (Sites .d2 L),
          let p' : Sites .d2 L := x + shift2 uu.1
          let q' : Sites .d2 L := x + shift2 uu.2
          if x ∈ X ∧ p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0 := by
      calc
        _ ≤ ∑ x : Sites .d2 L, ϕ x ^ 2 * ∑ X : Finset (Sites .d2 L),
              ∑ uu ∈ pairs,
                let p' : Sites .d2 L := x + shift2 uu.1
                let q' : Sites .d2 L := x + shift2 uu.2
                if x ∈ X ∧ p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0 := by
            refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun X _ => ?_) (sq_nonneg _)
            by_cases hxX : x ∈ X
            · simp only [hxX, true_and, ↓reduceIte]; exact hcell_to_pairs x X hxX
            · simp [hxX]
        _ = ∑ x : Sites .d2 L, ∑ uu ∈ pairs, ϕ x ^ 2 * ∑ X : Finset (Sites .d2 L),
              let p' : Sites .d2 L := x + shift2 uu.1
              let q' : Sites .d2 L := x + shift2 uu.2
              if x ∈ X ∧ p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
        _ = _ := Finset.sum_comm
    have hper_uu : ∀ uu ∈ pairs,
        (∑ x : Sites .d2 L, ϕ x ^ 2 * ∑ X : Finset (Sites .d2 L),
          let p' : Sites .d2 L := x + shift2 uu.1
          let q' : Sites .d2 L := x + shift2 uu.2
          if x ∈ X ∧ p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0) ≤
        Loops.loopConst 2 * ((2 * l : ℕ) : ℝ) ^ 2 * (1 / R ^ 2) *
          Absorb.weightedKinetic .d2 R ϕ f := by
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
        rw [← singletIn_waveToComplex_eq_loc]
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
      calc
        (∑ x : Sites .d2 L, ϕ x ^ 2 * ∑ X : Finset (Sites .d2 L),
            let p' : Sites .d2 L := x + shift2 uu.1
            let q' : Sites .d2 L := x + shift2 uu.2
            if x ∈ X ∧ p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0)
          = ∑ x : Sites .d2 L, ϕ x ^ 2 *
              singletIn (x + shift2 uu.1) (x + shift2 uu.2) (fun η => η x = none) f :=
            Finset.sum_congr rfl fun x _ => congrArg (ϕ x ^ 2 * ·) (hsing_eq x)
        _ ≤ Loops.loopConst 2 * ((2 * l : ℕ) : ℝ) ^ 2 * (1 / R ^ 2) *
              Absorb.weightedKinetic .d2 R ϕ f :=
            weighted_singletIn_offsets_le_2d h2l_pos hL_loop hR ϕ f uu.1 uu.2
              (fun j => by exact_mod_cast hu1_bd j) (fun j => by exact_mod_cast hu2_bd j) hu1 hu2 hne
    refine hstep1.trans ?_
    have hk_nn := Outside.weightedKinetic_nonneg R ϕ f
    have hlc_pos := Loops.loopConst_pos 2
    calc
      (∑ uu ∈ pairs, ∑ x : Sites .d2 L, ϕ x ^ 2 * ∑ X : Finset (Sites .d2 L),
          let p' : Sites .d2 L := x + shift2 uu.1
          let q' : Sites .d2 L := x + shift2 uu.2
          if x ∈ X ∧ p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0)
        ≤ ∑ _uu ∈ pairs, (Loops.loopConst 2 * ((2 * l : ℕ) : ℝ) ^ 2 * (1 / R ^ 2) *
            Absorb.weightedKinetic .d2 R ϕ f) :=
          Finset.sum_le_sum hper_uu
      _ = (pairs.card : ℝ) * (Loops.loopConst 2 * ((2 * l : ℕ) : ℝ) ^ 2 * (1 / R ^ 2) *
            Absorb.weightedKinetic .d2 R ϕ f) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (625 * (l : ℝ) ^ 4) * (Loops.loopConst 2 * ((2 * l : ℕ) : ℝ) ^ 2 * (1 / R ^ 2) *
            Absorb.weightedKinetic .d2 R ϕ f) :=
          mul_le_mul_of_nonneg_right hpairs_card
            (mul_nonneg (mul_nonneg (mul_nonneg hlc_pos.le (sq_nonneg _)) (by positivity)) hk_nn)
      _ = partLossConst * (l : ℝ) ^ 6 * (1 / R ^ 2) * Absorb.weightedKinetic .d2 R ϕ f := by
          unfold partLossConst; push_cast; ring
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  refine hsum_int.trans ?_
  calc
    (1 / (τ ^ 2 * (l : ℝ) ^ 4)) *
        (∑ x : Sites .d2 L, ϕ x ^ 2 * ∑ X : Finset (Sites .d2 L),
          if x ∈ X then
            ∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
              ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
                pairE p' q' (holeVec φ X)
          else 0)
      ≤ (1 / (τ ^ 2 * (l : ℝ) ^ 4)) *
          (partLossConst * (l : ℝ) ^ 6 * (1 / R ^ 2) * Absorb.weightedKinetic .d2 R ϕ f) :=
        mul_le_mul_of_nonneg_left hsum_all
          (div_nonneg zero_le_one (mul_nonneg (sq_nonneg τ) (pow_nonneg hl0.le 4)))
    _ = (partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 * Absorb.weightedKinetic .d2 R ϕ f := by
        field_simp [hτ.ne', hl0.ne', hR.ne']

/-- Uniformly `PartDraw`-averaged weighted no-reading trace loss (zero Lipschitz / occupation error). -/
theorem partSingleMean2D_weighted_traceLoss_le {q p l M : ℕ} [NeZero p]
    (D : Grid .d2 L q) {J b τ R : ℝ} {u : Sites .d2 L → Kind} {f : Wave .d2 L}
    (hf : D.allowed J b M u f) (hp : CellParams L p l)
    (h2l : 2 * l ≤ q) (hL_big : 100 * l + 6 < L) (hτ : 0 < τ) (hR : 0 < R)
    (ϕ : Sites .d2 L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1) :
    let Z := Outside.nonVoidZone .d2 L q u
    partSingleMean2D p l f (fun P ω =>
      (Absorb.scalePair (partRawPair P (waveToComplex f) ω) ϕ hϕ).localTrace
        (partNoReadRegion τ P Z ω)ᶜ) ≤
      (partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 * Absorb.weightedKinetic .d2 R ϕ f := by
  intro Z
  unfold partSingleMean2D
  exact ((uniformLaw (PartDraw .d2 L p l)).mean_le fun P _ =>
    part_weighted_traceLoss_le D hf hp h2l hL_big hτ hR P ϕ hϕ).trans
    (le_of_eq ((uniformLaw (PartDraw .d2 L p l)).mean_const _))

end WeightedTraceLoss2D

/-! ### Part 3: Step 1 no-reading exterior exchange on `PartDraw .d2 L p l` and 50/50 mixture -/

section Step1PartDrawExchange2D

variable {L : ℕ} [NeZero L]

private lemma quad_add_s1 {V : Type*} [Fintype V] [DecidableEq V]
    (A B : Op V) (Ψ : Cfg V → ℂ) :
    quad (A + B) Ψ = quad A Ψ + quad B Ψ := by
  unfold quad; rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]

private lemma quad_sum_s1 {V ι : Type*} [Fintype V] [DecidableEq V]
    (s : Finset ι) (A : ι → Op V) (Ψ : Cfg V → ℂ) :
    quad (∑ i ∈ s, A i) Ψ = ∑ i ∈ s, quad (A i) Ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quad]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, quad_add_s1, ih]

private lemma dot_mulVec_left_s1 {V : Type*} [Fintype V] [DecidableEq V]
    (M : Op V) (u w : Cfg V → ℂ) :
    star (M *ᵥ u) ⬝ᵥ w = star u ⬝ᵥ (Mᴴ *ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by ring

private lemma star_dot_self_eq_sqn_s1 {V : Type*} [Fintype V] [DecidableEq V] (u : Cfg V → ℂ) :
    (star u ⬝ᵥ u).re = sqn u := by
  unfold sqn dotProduct; rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma quad_proj_sqn_s1 {V : Type*} [Fintype V] [DecidableEq V]
    {P : Op V} (hH : Pᴴ = P) (hI : P * P = P) (Ψ : Cfg V → ℂ) :
    quad P Ψ = sqn (P *ᵥ Ψ) := by
  unfold quad
  have h1 : star (P *ᵥ Ψ) ⬝ᵥ (P *ᵥ Ψ) = star Ψ ⬝ᵥ (P *ᵥ Ψ) := by
    rw [dot_mulVec_left_s1, hH, Matrix.mulVec_mulVec, hI]
  rw [← h1, star_dot_self_eq_sqn_s1]

/-- Exact low-flip `allMeasure` integral for a `PartDraw` cell `D = partCell P J`:
since `B ⊆ cellSites (partCellOf P) X J ⊆ D`, `((ω J).2 ∩ D).card = (ω J).2.card` on the support. -/
private lemma part_lo_flip_integral_eq {p l : ℕ} [NeZero p]
    (hp : CellParams L p l) (h2l : 2 * l ≤ L)
    (P : PartDraw .d2 L p l) (X : Finset (Sites .d2 L))
    (Ψ : Cfg (Sites .d2 L) → ℂ) (hΨ : Dummy X Ψ) (J : CellIndex .d2 p) (τ : ℝ) :
    Integrable (fun ω : CellIndex .d2 p → Label (Sites .d2 L) =>
      if (((ω J).2 ∩ partCell P J).card : ℝ) ≤ τ * ((partCell P J).card : ℝ) then
        ‖ampl (partCellOf P) X ω Ψ‖ ^ 2 else 0)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)) ∧
    (∫ ω, (if (((ω J).2 ∩ partCell P J).card : ℝ) ≤ τ * ((partCell P J).card : ℝ) then
        ‖ampl (partCellOf P) X ω Ψ‖ ^ 2 else 0)
      ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) =
      ∑ ν ∈ (Finset.range ((cellSites (partCellOf P) X J).card / 2 + 1)).filter
        (fun ν : ℕ => (ν : ℝ) ≤ τ * ((partCell P J).card : ℝ)),
        quad (spinProj (cellSites (partCellOf P) X J)
          ((cellSites (partCellOf P) X J).card - 2 * ν)) Ψ := by
  classical
  let D := partCell P J
  let A := cellSites (partCellOf P) X J
  have hAD : A ⊆ D := cellSites_partCellOf_subset hp h2l P X J
  let φ : Label (Sites .d2 L) → Prop := fun r => ((r.2 ∩ D).card : ℝ) ≤ τ * (D.card : ℝ)
  have hmeas : MeasurableSet {r : Label (Sites .d2 L) | φ r} :=
    measurable_snd (show MeasurableSet {B : Finset (Sites .d2 L) |
      ((B ∩ D).card : ℝ) ≤ τ * (D.card : ℝ)} from by trivial)
  obtain ⟨hint, heq⟩ := integral_one_cell (partCellOf P) X Ψ hΨ J φ hmeas
  refine ⟨hint, ?_⟩
  rw [heq]
  have hset := oneCell_integral_set_filter A Ψ (fun B => ((B ∩ D).card : ℝ) ≤ τ * (D.card : ℝ))
  have hcard := oneCell_integral_card_filter A Ψ (fun ν : ℕ => (ν : ℝ) ≤ τ * (D.card : ℝ))
  have hcard_set := oneCell_integral_set_filter A Ψ (fun B => (B.card : ℝ) ≤ τ * (D.card : ℝ))
  have hmatch :
      (∑ ν ∈ Finset.range (A.card / 2 + 1), ∑ B ∈ A.powersetCard ν,
        if ((B ∩ D).card : ℝ) ≤ τ * (D.card : ℝ) then
          ∫ z, partNorm A (cellVec A (z, B)) Ψ ∂dirMeasure else 0) =
      (∑ ν ∈ Finset.range (A.card / 2 + 1), ∑ B ∈ A.powersetCard ν,
        if (B.card : ℝ) ≤ τ * (D.card : ℝ) then
          ∫ z, partNorm A (cellVec A (z, B)) Ψ ∂dirMeasure else 0) := by
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun B hB => ?_
    have hBD : B ⊆ D := (Finset.mem_powersetCard.mp hB).1.trans hAD
    rw [Finset.inter_eq_left.mpr hBD]
  rw [hset, hmatch, ← hcard_set, hcard, Finset.sum_filter]

/-- Lifted Lemma 2.2(a) on the low-flip sector `P_lo Ψ` for a `PartDraw` cell `D = partCell P J`. -/
private lemma part_lo_sector_singlets_le {p l : ℕ} [NeZero p] (hL : IsEvenTorusSize L)
    (P : PartDraw .d2 L p l) (X : Finset (Sites .d2 L)) (Ψ : Cfg (Site 2 L) → ℂ)
    (J : CellIndex .d2 p) {τ : ℝ} (_hτ : 0 ≤ τ) :
    let A : Finset (Site 2 L) := cellSites (partCellOf P) X J
    let D : Finset (Site 2 L) := partCell P J
    let S_lo : Finset ℕ := (Finset.range (A.card / 2 + 1)).filter
      fun ν => (ν : ℝ) ≤ τ * (D.card : ℝ)
    let P_lo : Op (Site 2 L) := ∑ ν ∈ S_lo, spinProj A (A.card - 2 * ν)
    sqn (P_lo *ᵥ Ψ) = quad P_lo Ψ ∧
    sqn ((1 - P_lo) *ᵥ Ψ) = sqn Ψ - quad P_lo Ψ ∧
    (∑ e ∈ torusCellBonds L A, pairE e.1 e.2 (P_lo *ᵥ Ψ)) ≤
      4 * τ * (D.card : ℝ) * quad P_lo Ψ ∧
    (∑ e ∈ torusCellBonds L A, pairE e.1 e.2 Ψ) =
      (∑ e ∈ torusCellBonds L A, pairE e.1 e.2 (P_lo *ᵥ Ψ)) +
      (∑ e ∈ torusCellBonds L A, pairE e.1 e.2 ((1 - P_lo) *ᵥ Ψ)) := by
  intro A D S_lo P_lo
  have hfacts := spinProj_facts A
  have hP_herm : P_loᴴ = P_lo := by
    dsimp only [P_lo]; rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun ν _ => (hfacts.1 (A.card - 2 * ν)).1
  have hP_orth : ∀ ν ∈ S_lo, ∀ ν' ∈ S_lo, ν ≠ ν' →
      spinProj A (A.card - 2 * ν) * spinProj A (A.card - 2 * ν') = 0 := by
    intro ν hν ν' hν' hne
    have h1 : 2 * ν ≤ A.card := by have := Finset.mem_range.mp (Finset.mem_filter.mp hν).1; omega
    have h2 : 2 * ν' ≤ A.card := by have := Finset.mem_range.mp (Finset.mem_filter.mp hν').1; omega
    exact hfacts.2.1 (A.card - 2 * ν) (A.card - 2 * ν') (by omega)
  have hP_idem : P_lo * P_lo = P_lo := by
    dsimp only [P_lo]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν hν => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single ν]
    · exact (hfacts.1 (A.card - 2 * ν)).2.1
    · intro ν' hν' hne; exact hP_orth ν hν ν' hν' (Ne.symm hne)
    · intro h; exact absurd hν h
  have hsq_P : sqn (P_lo *ᵥ Ψ) = quad P_lo Ψ := (quad_proj_sqn_s1 hP_herm hP_idem Ψ).symm
  have h1mP_herm : (1 - P_lo)ᴴ = 1 - P_lo := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm]
  have h1mP_idem : (1 - P_lo) * (1 - P_lo) = 1 - P_lo := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hP_idem]; abel
  have hsq_1mP : sqn ((1 - P_lo) *ᵥ Ψ) = sqn Ψ - quad P_lo Ψ := by
    rw [← quad_proj_sqn_s1 h1mP_herm h1mP_idem Ψ]
    unfold quad
    have hrew : ((1 - P_lo) *ᵥ Ψ) = Ψ - P_lo *ᵥ Ψ := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [hrew, dotProduct_sub, Complex.sub_re, star_dot_self_eq_sqn_s1]
  have hne_bond : ∀ e ∈ torusCellBonds L A, e.1 ∈ A ∧ e.2 ∈ A ∧ e.1 ≠ e.2 := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨a, _, he'⟩
    rcases Finset.mem_image.mp he' with ⟨x, hx, rfl⟩
    have hx1 : x ∈ A := (Finset.mem_filter.mp hx).1
    have hx2 : x + Pi.single a (1 : ZMod L) ∈ A := (Finset.mem_filter.mp hx).2
    have hne : x ≠ x + Pi.single a (1 : ZMod L) := by
      intro h
      have h1 : (0 : ZMod L) = 1 := by
        have hc := congrFun h a; simp only [Pi.add_apply, Pi.single_eq_same] at hc; linear_combination hc
      have hv := congrArg ZMod.val h1
      have hLgt1 : L ≠ 1 := by have := hL.1; omega
      rw [ZMod.val_zero, ZMod.val_one'' hLgt1] at hv; omega
    exact ⟨hx1, hx2, hne⟩
  have hpair_comm_ν : ∀ e ∈ torusCellBonds L A, ∀ k : ℕ,
      Commute (spinProj A k) (pairOp e.1 e.2) := fun e he k => by
    have hm := hne_bond e he
    exact spinProj_commute A k (pairOp e.1 e.2) (totSq_commute_pairOp hm.2.2 hm.1 hm.2.1)
  have hpair_comm_P : ∀ e ∈ torusCellBonds L A, Commute P_lo (pairOp e.1 e.2) := fun e he =>
    Commute.sum_left _ _ _ fun ν _ => hpair_comm_ν e he (A.card - 2 * ν)
  have hpair_split : ∀ e ∈ torusCellBonds L A,
      pairE e.1 e.2 Ψ = pairE e.1 e.2 (P_lo *ᵥ Ψ) + pairE e.1 e.2 ((1 - P_lo) *ᵥ Ψ) := by
    intro e he
    have hq := (pairOp_proj (hne_bond e he).2.2).2.2
    rw [← hq Ψ, ← hq (P_lo *ᵥ Ψ), ← hq ((1 - P_lo) *ᵥ Ψ)]
    have hmul1 : P_lo * (pairOp e.1 e.2 * P_lo) = pairOp e.1 e.2 * P_lo := by
      rw [← mul_assoc, (hpair_comm_P e he).eq, mul_assoc, hP_idem]
    have hmul2 : (1 - P_lo) * (pairOp e.1 e.2 * (1 - P_lo)) = pairOp e.1 e.2 * (1 - P_lo) := by
      have hc : Commute (1 - P_lo) (pairOp e.1 e.2) := (Commute.one_left _).sub_left (hpair_comm_P e he)
      rw [← mul_assoc, hc.eq, mul_assoc, h1mP_idem]
    have hqa : quad (pairOp e.1 e.2) (P_lo *ᵥ Ψ) = quad (pairOp e.1 e.2 * P_lo) Ψ := by
      unfold quad; rw [dot_mulVec_left_s1, hP_herm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc, hmul1]
    have hqb : quad (pairOp e.1 e.2) ((1 - P_lo) *ᵥ Ψ) = quad (pairOp e.1 e.2 * (1 - P_lo)) Ψ := by
      unfold quad; rw [dot_mulVec_left_s1, h1mP_herm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc, hmul2]
    rw [hqa, hqb, ← quad_add_s1, show pairOp e.1 e.2 * P_lo + pairOp e.1 e.2 * (1 - P_lo) =
      pairOp e.1 e.2 by rw [← mul_add, add_sub_cancel, mul_one]]
  have hpair_lo_sum : ∀ e ∈ torusCellBonds L A,
      pairE e.1 e.2 (P_lo *ᵥ Ψ) =
        ∑ ν ∈ S_lo, pairE e.1 e.2 (spinProj A (A.card - 2 * ν) *ᵥ Ψ) := by
    intro e he
    have hq := (pairOp_proj (hne_bond e he).2.2).2.2
    rw [← hq (P_lo *ᵥ Ψ)]
    have hqa : quad (pairOp e.1 e.2) (P_lo *ᵥ Ψ) = quad (pairOp e.1 e.2 * P_lo) Ψ := by
      have hmul1 : P_lo * (pairOp e.1 e.2 * P_lo) = pairOp e.1 e.2 * P_lo := by
        rw [← mul_assoc, (hpair_comm_P e he).eq, mul_assoc, hP_idem]
      unfold quad; rw [dot_mulVec_left_s1, hP_herm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc, hmul1]
    rw [hqa]
    dsimp only [P_lo]
    rw [Finset.mul_sum, quad_sum_s1]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← hq (spinProj A (A.card - 2 * ν) *ᵥ Ψ)]
    have hmulν : spinProj A (A.card - 2 * ν) * (pairOp e.1 e.2 * spinProj A (A.card - 2 * ν)) =
        pairOp e.1 e.2 * spinProj A (A.card - 2 * ν) := by
      rw [← mul_assoc, (hpair_comm_ν e he (A.card - 2 * ν)).eq, mul_assoc, (hfacts.1 _).2.1]
    have hHν : (spinProj A (A.card - 2 * ν))ᴴ = spinProj A (A.card - 2 * ν) := (hfacts.1 _).1
    unfold quad
    rw [dot_mulVec_left_s1, hHν, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc, hmulν]
  refine ⟨hsq_P, hsq_1mP, ?_, ?_⟩
  · calc
      ∑ e ∈ torusCellBonds L A, pairE e.1 e.2 (P_lo *ᵥ Ψ)
        = ∑ ν ∈ S_lo, ∑ e ∈ torusCellBonds L A,
            pairE e.1 e.2 (spinProj A (A.card - 2 * ν) *ᵥ Ψ) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e he => hpair_lo_sum e he
      _ ≤ ∑ ν ∈ S_lo, 4 * (ν : ℝ) * sqn (spinProj A (A.card - 2 * ν) *ᵥ Ψ) := by
          refine Finset.sum_le_sum fun ν hν => ?_
          have h2ν : 2 * ν ≤ A.card := by have := Finset.mem_range.mp (Finset.mem_filter.mp hν).1; omega
          have hfix : spinProj A (A.card - 2 * ν) *ᵥ (spinProj A (A.card - 2 * ν) *ᵥ Ψ) =
              spinProj A (A.card - 2 * ν) *ᵥ Ψ := by
            rw [Matrix.mulVec_mulVec, (hfacts.1 _).2.1]
          exact lemma_2_2_a_torus hL A h2ν hfix
      _ ≤ ∑ ν ∈ S_lo, 4 * τ * (D.card : ℝ) * quad (spinProj A (A.card - 2 * ν)) Ψ := by
          refine Finset.sum_le_sum fun ν hν => ?_
          have hνle : (ν : ℝ) ≤ τ * (D.card : ℝ) := (Finset.mem_filter.mp hν).2
          have hsqν : sqn (spinProj A (A.card - 2 * ν) *ᵥ Ψ) =
              quad (spinProj A (A.card - 2 * ν)) Ψ :=
            (quad_proj_sqn_s1 (hfacts.1 _).1 (hfacts.1 _).2.1 Ψ).symm
          rw [hsqν]
          have hnn : 0 ≤ quad (spinProj A (A.card - 2 * ν)) Ψ := by
            rw [← hsqν]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
          exact mul_le_mul_of_nonneg_right (by linarith) hnn
      _ = 4 * τ * (D.card : ℝ) * quad P_lo Ψ := by
          rw [← Finset.mul_sum]; dsimp only [P_lo]; rw [quad_sum_s1]
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e he => hpair_split e he

private lemma partCell_omits_hyperplanes {p l : ℕ} (hp : CellParams L p l) (h2l : 2 * l < L)
    (P : PartDraw .d2 L p l) (J : CellIndex .d2 p) :
    ∀ j : Fin Dim.d2.toNat, ∃ w : ZMod L, ∀ y ∈ partCell P J, y j ≠ w := by
  intro j
  have hlt : cellLen L p l (P j).1 (J j) < L := (cellLen_bounds hp (P j).1 (J j)).2.trans_lt h2l
  have hcard : (coordCell L p l (P j) (J j)).card < L := by
    unfold coordCell; rwa [card_torIco _ hlt.le]
  have hne : (coordCell L p l (P j) (J j))ᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hc : (coordCell L p l (P j) (J j)).card = Fintype.card (ZMod L) := by
      have := Finset.card_add_card_compl (coordCell L p l (P j) (J j))
      rw [hemp, Finset.card_empty, add_zero] at this; exact this
    rw [ZMod.card L] at hc; omega
  obtain ⟨w, hw⟩ := hne
  refine ⟨w, fun y hy heq => ?_⟩
  exact Finset.mem_compl.mp hw (heq ▸ (mem_partCell_iff P J y).mp hy j)

set_option maxHeartbeats 600000 in
private lemma partCell_boundary_card_le {p l : ℕ} (hp : CellParams L p l) (h2l : 2 * l < L)
    (P : PartDraw .d2 L p l) (J : CellIndex .d2 p) :
    (boundary .d2 L (partCell P J)).card ≤ 8 * l := by
  let D := partCell P J
  have hcard_c : ∀ j : Fin 2, (coordCell L p l (P j) (J j)).card ≤ 2 * l := fun j => by
    have hb := (cellLen_bounds hp (P j).1 (J j)).2
    unfold coordCell; rwa [card_torIco _ (hb.trans h2l.le)]
  have h1d_out : ∀ (j : Fin 2) (z : ZMod L), z ∈ coordCell L p l (P j) (J j) →
      (z + 1 ∉ coordCell L p l (P j) (J j) →
        z = endPt L p l (P j) (J j) + ((cellLen L p l (P j).1 (J j) - 1 : ℕ) : ZMod L)) ∧
      (z - 1 ∉ coordCell L p l (P j) (J j) → z = endPt L p l (P j) (J j)) := by
    intro j z hz
    set a := endPt L p l (P j) (J j)
    set len := cellLen L p l (P j).1 (J j)
    have hlen1 : 1 ≤ len := hp.l_pos.trans (cellLen_bounds hp (P j).1 (J j)).1
    have hlenL : len < L := (cellLen_bounds hp (P j).1 (J j)).2.trans_lt h2l
    have hzv : (z - a).val < len := mem_torIco.mp hz
    constructor
    · intro hnot
      have hval_eq : (z - a).val = len - 1 := by
        by_contra hne
        have hlt1 : (z - a).val + 1 < len := by omega
        apply hnot
        rw [coordCell, mem_torIco]
        have hsub : (z + 1 - a) = (((z - a).val + 1 : ℕ) : ZMod L) := by
          push_cast; rw [ZMod.natCast_zmod_val]; ring
        rw [hsub, ZMod.val_natCast_of_lt (hlt1.trans hlenL)]
        exact hlt1
      have : z - a = ((len - 1 : ℕ) : ZMod L) := by rw [← hval_eq, ZMod.natCast_zmod_val]
      linear_combination this
    · intro hnot
      have hval_eq : (z - a).val = 0 := by
        by_contra hne
        have hpos : 0 < (z - a).val := Nat.pos_of_ne_zero hne
        apply hnot
        rw [coordCell, mem_torIco]
        have hsub : (z - 1 - a) = (((z - a).val - 1 : ℕ) : ZMod L) := by
          rw [Nat.cast_sub hpos, Nat.cast_one, ZMod.natCast_zmod_val]; ring
        rw [hsub, ZMod.val_natCast_of_lt (by omega : (z - a).val - 1 < L)]
        omega
      have : z - a = 0 := by
        have := congrArg (Nat.cast (R := ZMod L)) hval_eq
        simpa [ZMod.natCast_zmod_val] using this
      linear_combination this
  let face : Fin 2 → Bool → Finset (Sites .d2 L) := fun j b =>
    D.filter fun x => x j =
      if b then endPt L p l (P j) (J j) + ((cellLen L p l (P j).1 (J j) - 1 : ℕ) : ZMod L)
      else endPt L p l (P j) (J j)
  have hface_card : ∀ (j : Fin 2) (b : Bool), (face j b).card ≤ 2 * l := by
    intro j b
    let other : Fin 2 := ⟨1 - j.val, by omega⟩
    have hne_o : other ≠ j := by intro h; have := congrArg Fin.val h; dsimp only [other] at this; omega
    have hinj : Set.InjOn (fun x : Sites .d2 L => x other) (face j b : Set (Sites .d2 L)) := by
      intro x hx y hy heq
      have hfx := (Finset.mem_filter.mp hx).2
      have hfy := (Finset.mem_filter.mp hy).2
      funext k
      fin_cases j <;> fin_cases k
      · exact hfx.trans hfy.symm
      · exact heq
      · exact heq
      · exact hfx.trans hfy.symm
    have hsub : (face j b).image (fun x : Sites .d2 L => x other) ⊆ coordCell L p l (P other) (J other) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      exact (mem_partCell_iff P J x).mp (Finset.mem_filter.mp hx).1 other
    calc (face j b).card
        = ((face j b).image (fun x : Sites .d2 L => x other)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (coordCell L p l (P other) (J other)).card := Finset.card_le_card hsub
      _ ≤ 2 * l := hcard_c other
  have hbd_sub : boundary .d2 L D ⊆
      Finset.univ.biUnion fun j : Fin 2 =>
        ((face j true).image fun x => (x, x + (Pi.single j 1 : Sites .d2 L))) ∪
        ((face j false).image fun x => (x, x - (Pi.single j 1 : Sites .d2 L))) := by
    intro e he
    obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp he
    obtain ⟨hxD, hy_nD⟩ := Finset.mem_product.mp hprod
    have hyD : e.2 ∉ D := Finset.mem_compl.mp hy_nD
    obtain ⟨_, j, hj | hj⟩ := hadj
    · have hnot_c : e.1 j + 1 ∉ coordCell L p l (P j) (J j) := by
        intro hc
        apply hyD
        rw [mem_partCell_iff]
        intro k
        by_cases hk : k = j
        · subst hk; rw [hj]; simpa using hc
        · rw [hj, Pi.add_apply, Pi.single_eq_of_ne hk, add_zero]
          exact (mem_partCell_iff P J e.1).mp hxD k
      have hfj : e.1 ∈ face j true := Finset.mem_filter.mpr
        ⟨hxD, (h1d_out j (e.1 j) ((mem_partCell_iff P J e.1).mp hxD j)).1 hnot_c⟩
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨e.1, hfj, Prod.ext rfl hj.symm⟩)⟩
    · have he2 : e.2 = e.1 - (Pi.single j 1 : Sites .d2 L) := by rw [hj]; abel
      have hnot_c : e.1 j - 1 ∉ coordCell L p l (P j) (J j) := by
        intro hc
        apply hyD
        rw [mem_partCell_iff]
        intro k
        by_cases hk : k = j
        · subst hk; rw [he2]; simpa using hc
        · rw [he2, Pi.sub_apply, Pi.single_eq_of_ne hk, sub_zero]
          exact (mem_partCell_iff P J e.1).mp hxD k
      have hfj : e.1 ∈ face j false := Finset.mem_filter.mpr
        ⟨hxD, (h1d_out j (e.1 j) ((mem_partCell_iff P J e.1).mp hxD j)).2 hnot_c⟩
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨e.1, hfj, Prod.ext rfl he2.symm⟩)⟩
  calc
    (boundary .d2 L D).card
      ≤ ∑ j : Fin 2, (((face j true).image fun x => (x, x + (Pi.single j 1 : Sites .d2 L))) ∪
          ((face j false).image fun x => (x, x - (Pi.single j 1 : Sites .d2 L)))).card :=
        (Finset.card_le_card hbd_sub).trans Finset.card_biUnion_le
    _ ≤ ∑ j : Fin 2, ((face j true).card + (face j false).card) :=
        Finset.sum_le_sum fun j _ =>
          (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    _ ≤ ∑ _j : Fin 2, (2 * l + 2 * l) :=
        Finset.sum_le_sum fun j _ => Nat.add_le_add (hface_card j true) (hface_card j false)
    _ = 8 * l := by simp; ring

/-- Complex-valued `singlets` bound via Re/Im splitting on a nonwrapping cell `D = partCell P J`. -/
private lemma pairE_sum_le_of_omits {p l : ℕ} [NeZero p]
    (hL : IsEvenTorusSize L) (hp : CellParams L p l) (h2l : 2 * l < L)
    (P : PartDraw .d2 L p l) (J : CellIndex .d2 p) (X : Finset (Sites .d2 L))
    (Φ : Cfg (Sites .d2 L) → ℂ) (hΦ : Dummy X Φ) :
    let A := HubbardDoping.Body.cellSites (partCellOf P) X J
    let D := partCell P J
    (∑ e ∈ torusCellBonds L A, pairE e.1 e.2 Φ) ≤
      (exchangeDensity 2 * (D.card : ℝ) + ((boundary .d2 L D).card : ℝ)) * sqn Φ := by
  intro A D
  let liftC : TJConf (Sites .d2 L) → ℂ := fun η =>
    if holes η = X then Φ (fun x => (η x).getD 0) else 0
  let g_re : Wave .d2 L := fun η => (liftC η).re
  let g_im : Wave .d2 L := fun η => (liftC η).im
  have hbij_sum : ∀ F : Cfg (Sites .d2 L) → ℝ,
      (∀ σ, (¬ ∀ x ∈ X, σ x = 0) → F σ = 0) →
      (∑ η : TJConf (Sites .d2 L), if holes η = X then F (fun x => (η x).getD 0) else 0) =
      ∑ σ : Cfg (Sites .d2 L), F σ := by
    intro F hF0
    rw [← Finset.sum_filter,
      ← Finset.sum_subset (s₁ := Finset.univ.filter fun σ : Cfg (Sites .d2 L) => ∀ x ∈ X, σ x = 0)
        (Finset.subset_univ _) (fun σ _ hnot => hF0 σ (by simpa using hnot))]
    refine Finset.sum_bij (fun η _ => fun x => (η x).getD 0) ?_ ?_ ?_ ?_
    · intro η hη
      have hX : holes η = X := (Finset.mem_filter.mp hη).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
      have hx' : x ∈ holes η := hX.symm ▸ hx
      have hnone : η x = none := (Finset.mem_filter.mp hx').2
      simp [hnone]
    · intro η₁ hη₁ η₂ hη₂ heq
      have hX1 : holes η₁ = X := (Finset.mem_filter.mp hη₁).2
      have hX2 : holes η₂ = X := (Finset.mem_filter.mp hη₂).2
      funext x
      by_cases hx : x ∈ X
      · have hx1 : x ∈ holes η₁ := hX1.symm ▸ hx
        have hx2 : x ∈ holes η₂ := hX2.symm ▸ hx
        have h1 : η₁ x = none := (Finset.mem_filter.mp hx1).2
        have h2 : η₂ x = none := (Finset.mem_filter.mp hx2).2
        rw [h1, h2]
      · have h1 : η₁ x ≠ none := fun h => hx (hX1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
        have h2 : η₂ x ≠ none := fun h => hx (hX2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp h1
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp h2
        have hc := congrFun heq x
        rw [ha, hb] at hc ⊢
        simpa using hc
    · intro σ hσ
      have hdom : ∀ x ∈ X, σ x = 0 := (Finset.mem_filter.mp hσ).2
      refine ⟨mkConf X σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, holes_mkConf X σ⟩, ?_⟩
      funext x; unfold mkConf
      by_cases hx : x ∈ X
      · simp [hx, hdom x hx]
      · simp [hx]
    · intro _ _; rfl
  have hnsq_sum : nsq g_re + nsq g_im = sqn Φ := by
    unfold nsq g_re g_im
    rw [← Finset.sum_add_distrib]
    have hnorm : ∀ η : TJConf (Sites .d2 L),
        ‖(liftC η).re‖ ^ 2 + ‖(liftC η).im‖ ^ 2 =
          if holes η = X then ‖Φ (fun x => (η x).getD 0)‖ ^ 2 else 0 := fun η => by
      dsimp only [liftC]
      by_cases hX : holes η = X
      · simp only [hX, ↓reduceIte, Real.norm_eq_abs, sq_abs]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      · simp [hX]
    simp_rw [hnorm]
    exact hbij_sum (fun σ => ‖Φ σ‖ ^ 2) fun σ hnot => by
      have hex : ∃ x ∈ X, σ x ≠ 0 := by simpa [not_forall] using hnot
      rw [hΦ σ hex]; simp
  have hholes_swap : ∀ (x y : Sites .d2 L) (η : TJConf (Sites .d2 L)),
      η x ≠ none → η y ≠ none → holes (swapAt x y η) = holes η := by
    intro x y η hnx hny
    ext z
    have hz1 : z ∈ holes (swapAt x y η) ↔ swapAt x y η z = none := by simp [holes]
    have hz2 : z ∈ holes η ↔ η z = none := by simp [holes]
    rw [hz1, hz2]
    simp only [swapAt, Function.comp_apply]
    by_cases hzx : z = x
    · subst hzx; simp [hnx, hny]
    · by_cases hzy : z = y
      · subst hzy; simp [hnx, hny]
      · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
  have hsngl_eq : ∀ (x y : Sites .d2 L), x ∉ X → y ∉ X →
      pairE x y Φ = Crossover.sngl x y g_re + Crossover.sngl x y g_im := by
    intro x y hxX hyX
    unfold Crossover.sngl g_re g_im
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ η : TJConf (Sites .d2 L),
        (if η x ≠ none ∧ η y ≠ none then ‖(liftC (swapAt x y η)).re - (liftC η).re‖ ^ 2 / 4 else 0) +
        (if η x ≠ none ∧ η y ≠ none then ‖(liftC (swapAt x y η)).im - (liftC η).im‖ ^ 2 / 4 else 0) =
        if holes η = X then
          ‖Φ (fun z => (η z).getD 0) - Φ (swapCfg x y (fun z => (η z).getD 0))‖ ^ 2 / 4
        else 0 := by
      intro η
      by_cases hX : holes η = X
      · have hnx : η x ≠ none := fun h => hxX (hX ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
        have hny : η y ≠ none := fun h => hyX (hX ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
        have hsw_X : holes (swapAt x y η) = X := (hholes_swap x y η hnx hny).trans hX
        have hsw_cfg : (fun z => (swapAt x y η z).getD 0) = swapCfg x y (fun z => (η z).getD 0) := by
          funext z; rfl
        simp only [hnx, hny, ne_eq, not_false_eq_true, and_self, ↓reduceIte, hX, liftC, hsw_X, hsw_cfg]
        have hsq : ‖(Φ (swapCfg x y fun z => (η z).getD 0)).re - (Φ fun z => (η z).getD 0).re‖ ^ 2 +
            ‖(Φ (swapCfg x y fun z => (η z).getD 0)).im - (Φ fun z => (η z).getD 0).im‖ ^ 2 =
            ‖Φ (fun z => (η z).getD 0) - Φ (swapCfg x y fun z => (η z).getD 0)‖ ^ 2 := by
          rw [norm_sub_rev]
          simp only [Real.norm_eq_abs, sq_abs]
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
          ring
        linarith only [hsq]
      · simp only [hX, ↓reduceIte]
        by_cases hocc : η x ≠ none ∧ η y ≠ none
        · have hsw_nX : holes (swapAt x y η) ≠ X := by
            rw [hholes_swap x y η hocc.1 hocc.2]; exact hX
          simp [hocc, liftC, hX, hsw_nX]
        · simp [hocc]
    simp_rw [hterm]
    unfold pairE
    symm
    refine hbij_sum (fun σ => ‖Φ σ - Φ (swapCfg x y σ)‖ ^ 2 / 4) fun σ hnot => ?_
    have hex : ∃ z ∈ X, σ z ≠ 0 := by simpa [not_forall] using hnot
    have hex_sw : ∃ z ∈ X, swapCfg x y σ z ≠ 0 := by
      rcases hex with ⟨z, hz, hne⟩
      have hzx : z ≠ x := fun he => hxX (he ▸ hz)
      have hzy : z ≠ y := fun he => hyX (he ▸ hz)
      exact ⟨z, hz, by simpa [swapCfg, Equiv.swap_apply_of_ne_of_ne hzx hzy] using hne⟩
    rw [hΦ σ hex, hΦ (swapCfg x y σ) hex_sw]
    simp
  -- Compare `∑_{e ∈ torusCellBonds L A} pairE` with `singlets .d2 D g_re + singlets .d2 D g_im`
  have hsing_le : (∑ e ∈ torusCellBonds L A, pairE e.1 e.2 Φ) ≤
      singlets .d2 D g_re + singlets .d2 D g_im := by
    have hLgt1 : L ≠ 1 := by have := hL.1; omega
    have h1_ne : (1 : ZMod L) ≠ 0 := by
      intro h0; have hv := congrArg ZMod.val h0
      rw [ZMod.val_zero, ZMod.val_one'' hLgt1] at hv; omega
    let TB : Finset (Sites .d2 L × Sites .d2 L) := torusCellBonds L A
    have hsub_b : TB ⊆ bonds .d2 L D := by
      intro e he
      obtain ⟨a, hx1, hx2, heq⟩ := (mem_torusCellBonds_iff A e).mp he
      have hAD : A ⊆ D := cellSites_partCellOf_subset hp h2l.le P X J
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hAD hx1, hAD hx2⟩, ?_, a, Or.inl heq⟩
      intro h0_eq
      have h0 : (0 : ZMod L) = 1 := by
        have hc := congrFun (h0_eq.trans heq) a
        simp only [Pi.add_apply, Pi.single_eq_same] at hc
        linear_combination hc
      exact h1_ne h0.symm
    have hdisj : Disjoint TB (TB.image Prod.swap) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨a₁, _, _, heq1⟩ := (mem_torusCellBonds_iff A e).mp he1
      rcases Finset.mem_image.mp he2 with ⟨e', he', hsw⟩
      obtain ⟨a₂, _, _, heq2⟩ := (mem_torusCellBonds_iff A e').mp he'
      have hfst : e'.2 = e.1 := congrArg Prod.fst hsw
      have hsnd : e'.1 = e.2 := congrArg Prod.snd hsw
      have h20 : (Pi.single a₁ (1 : ZMod L) : Site 2 L) + (Pi.single a₂ (1 : ZMod L) : Site 2 L) = 0 := by
        funext j
        have c1 := congrFun (heq2.symm.trans hfst) j
        have c2 := congrFun (hsnd.trans heq1) j
        dsimp only [Pi.add_apply, Pi.zero_apply] at c1 c2 ⊢; linear_combination c1 - c2
      by_cases ha : a₁ = a₂
      · subst ha
        have hv : (2 : ZMod L) = 0 := by
          have hc := congrFun h20 a₁; simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at hc
          linear_combination hc
        have hval := congrArg ZMod.val hv
        rw [ZMod.val_zero, show (2 : ZMod L) = ((2 : ℕ) : ZMod L) by norm_num,
          ZMod.val_natCast_of_lt (by have := hL.1; omega : 2 < L)] at hval
        omega
      · have hc := congrFun h20 a₁
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne ha, add_zero, Pi.zero_apply] at hc
        exact h1_ne hc
    have hsub_u : TB ∪ TB.image Prod.swap ⊆ bonds .d2 L D :=
      Finset.union_subset hsub_b fun e he => by
        rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
        have hb := Finset.mem_filter.mp (hsub_b he')
        have hp' := Finset.mem_product.mp hb.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp'.2, hp'.1⟩, hb.2.symm⟩
    have hsum_eq : ∑ e ∈ TB, pairE e.1 e.2 Φ =
        ∑ e ∈ TB, (Crossover.sngl e.1 e.2 g_re + Crossover.sngl e.1 e.2 g_im) := by
      classical
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨_, hx1, hx2, _⟩ := (mem_torusCellBonds_iff A e).mp he
      have hx1' : e.1 ∉ X := by
        have h1 : e.1 ∈ HubbardDoping.Body.cellSites (partCellOf P) X J := hx1
        exact (Finset.mem_filter.mp h1).2.2
      have hx2' : e.2 ∉ X := by
        have h2 : e.2 ∈ HubbardDoping.Body.cellSites (partCellOf P) X J := hx2
        exact (Finset.mem_filter.mp h2).2.2
      exact hsngl_eq _ _ hx1' hx2'
    have hsing_def : ∀ g : Wave .d2 L,
        singlets .d2 D g = (1 / 2 : ℝ) * ∑ e ∈ bonds .d2 L D, Crossover.sngl e.1 e.2 g := fun g => by
      unfold singlets; simp_rw [Crossover.qf_singletMat]; ring
    change (∑ e ∈ TB, pairE e.1 e.2 Φ) ≤ _
    rw [hsum_eq, hsing_def g_re, hsing_def g_im, ← mul_add, ← Finset.sum_add_distrib]
    have hdbl : 2 * ∑ e ∈ TB,
          (Crossover.sngl e.1 e.2 g_re + Crossover.sngl e.1 e.2 g_im) =
        ∑ e ∈ TB ∪ TB.image Prod.swap,
          (Crossover.sngl e.1 e.2 g_re + Crossover.sngl e.1 e.2 g_im) := by
      rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => Prod.swap_injective h)]
      have hsym : ∀ (g : Wave .d2 L) (u v : Sites .d2 L),
          Crossover.sngl v u g = Crossover.sngl u v g := fun g u v => by
        unfold Crossover.sngl
        refine Finset.sum_congr rfl fun η _ => ?_
        have hsw : swapAt v u η = swapAt u v η := by simp [swapAt, Equiv.swap_comm]
        rw [hsw]
        by_cases h1 : η u = none <;> by_cases h2 : η v = none <;> simp [h1, h2]
      have hsw_sum : ∑ e ∈ TB,
            (Crossover.sngl e.swap.1 e.swap.2 g_re + Crossover.sngl e.swap.1 e.swap.2 g_im) =
          ∑ e ∈ TB,
            (Crossover.sngl e.1 e.2 g_re + Crossover.sngl e.1 e.2 g_im) :=
        Finset.sum_congr rfl fun e _ => by
          dsimp only [Prod.fst_swap, Prod.snd_swap]
          rw [hsym g_re e.1 e.2, hsym g_im e.1 e.2]
      rw [hsw_sum]; ring
    have hle_b := Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun e _ _ =>
      add_nonneg (Crossover.sngl_nonneg e.1 e.2 g_re) (Crossover.sngl_nonneg e.1 e.2 g_im)
    linarith only [hdbl, hle_b]
  have h1 := singlets_le_of_omits_hyperplanes_nsq .d2 (partCell_omits_hyperplanes hp h2l P J) g_re
  have h2 := singlets_le_of_omits_hyperplanes_nsq .d2 (partCell_omits_hyperplanes hp h2l P J) g_im
  have ha_le1 : exchangeDensity 2 / (2 * Dim.d2.toReal) ≤ 1 := by
    have := exchangeDensity_div_two_mul_le_one 2
    simpa [Dim.toReal] using this
  have hbd_nn : (0 : ℝ) ≤ ((boundary .d2 L D).card : ℝ) := Nat.cast_nonneg _
  have hsum_12 : singlets .d2 D g_re + singlets .d2 D g_im ≤
      (exchangeDensity 2 * (D.card : ℝ) + ((boundary .d2 L D).card : ℝ)) * (nsq g_re + nsq g_im) := by
    have hcoeff : exchangeDensity 2 * (D.card : ℝ) +
        exchangeDensity 2 / (2 * Dim.d2.toReal) * ((boundary .d2 L D).card : ℝ) ≤
        exchangeDensity 2 * (D.card : ℝ) + ((boundary .d2 L D).card : ℝ) := by
      nlinarith
    have h1' : singlets .d2 D g_re ≤ (exchangeDensity 2 * (D.card : ℝ) + ((boundary .d2 L D).card : ℝ)) * nsq g_re :=
      h1.trans (mul_le_mul_of_nonneg_right hcoeff (nsq_nonneg g_re))
    have h2' : singlets .d2 D g_im ≤ (exchangeDensity 2 * (D.card : ℝ) + ((boundary .d2 L D).card : ℝ)) * nsq g_im :=
      h2.trans (mul_le_mul_of_nonneg_right hcoeff (nsq_nonneg g_im))
    linarith
  rw [hnsq_sum] at hsum_12
  exact hsing_le.trans hsum_12

private lemma dummy_one_sub_P_lo {p l : ℕ} [NeZero p]
    (P : PartDraw .d2 L p l) (X : Finset (Sites .d2 L)) (Ψ : Cfg (Sites .d2 L) → ℂ)
    (hΨ : Dummy X Ψ) (J : CellIndex .d2 p) (S_lo : Finset ℕ) :
    let A := HubbardDoping.Body.cellSites (partCellOf P) X J
    let P_lo : Op (Sites .d2 L) := ∑ ν ∈ S_lo, spinProj A (A.card - 2 * ν)
    Dummy X ((1 - P_lo) *ᵥ Ψ) := by
  intro A P_lo σ hnot
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, hΨ σ hnot, zero_sub, neg_eq_zero]
  dsimp only [P_lo]
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_eq_zero fun ν _ => ?_
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun κ _ => ?_
  by_cases hagree : ∀ y, y ∉ A → σ y = κ y
  · have hnotκ : ∃ x ∈ X, κ x ≠ 0 := by
      rcases hnot with ⟨x, hx, hne⟩
      have hxA : x ∉ A := fun hmem => (Finset.mem_filter.mp hmem).2.2 hx
      exact ⟨x, hx, by rw [← hagree x hxA]; exact hne⟩
    rw [hΨ κ hnotκ, mul_zero]
  · rw [oneCell_spinProj_local A (A.card - 2 * ν) σ κ hagree, zero_mul]

private lemma torusCellBonds_sdiff (L : ℕ) [NeZero L] (D X : Finset (Site 2 L)) :
    torusCellBonds L (D \ X) = (torusCellBonds L D).filter (fun e => e.1 ∉ X ∧ e.2 ∉ X) := by
  ext e
  simp only [Finset.mem_filter, mem_torusCellBonds_iff, Finset.mem_sdiff]
  constructor
  · rintro ⟨a, ⟨h1, hx1⟩, ⟨h2, hx2⟩, heq⟩; exact ⟨⟨a, h1, h2, heq⟩, hx1, hx2⟩
  · rintro ⟨⟨a, h1, h2, heq⟩, hx1, hx2⟩; exact ⟨a, ⟨h1, hx1⟩, ⟨h2, hx2⟩, heq⟩

set_option maxHeartbeats 800000 in
/-- Exact single-cell exchange lower bound for a `PartDraw` cell `D = partCell P J`:
`a_ex * |D| * (∫_{|B_J ∩ D| ≤ τ |D|} W_ω dω) ≤ a_ex * |D| * nsq f - singlets .d2 D f + (4 τ |D| + |∂D|) * nsq f`. -/
private lemma partCell_exchange_lower {p l : ℕ} [NeZero p]
    (hL : IsEvenTorusSize L) (hp : CellParams L p l) (h2l : 2 * l < L)
    (P : PartDraw .d2 L p l) (J : CellIndex .d2 p) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : Wave .d2 L) :
    let D := partCell P J
    let φ := waveToComplex f
    let m := allMeasure (Sites .d2 L) (CellIndex .d2 p)
    Integrable (fun ω =>
      if (((ω J).2 ∩ D).card : ℝ) ≤ τ * (D.card : ℝ) then partSpinLabelWeight P φ ω else 0) m ∧
    exchangeDensity 2 * (D.card : ℝ) *
      (∫ ω, (if (((ω J).2 ∩ D).card : ℝ) ≤ τ * (D.card : ℝ) then
        partSpinLabelWeight P φ ω else 0) ∂m) ≤
      exchangeDensity 2 * (D.card : ℝ) * nsq f - singlets .d2 D f +
        (4 * τ * (D.card : ℝ) + ((boundary .d2 L D).card : ℝ)) * nsq f := by
  intro D φ m
  have hsplit : (fun ω : CellIndex .d2 p → Label (Sites .d2 L) =>
      if (((ω J).2 ∩ D).card : ℝ) ≤ τ * (D.card : ℝ) then partSpinLabelWeight P φ ω else 0) =
      fun ω => ∑ X : Finset (Sites .d2 L),
        if (((ω J).2 ∩ D).card : ℝ) ≤ τ * (D.card : ℝ) then
          ‖ampl (partCellOf P) X ω (holeVec φ X)‖ ^ 2 else 0 := by
    funext ω; unfold partSpinLabelWeight partLabelAmp
    by_cases h : (((ω J).2 ∩ D).card : ℝ) ≤ τ * (D.card : ℝ)
    · simp only [h, ↓reduceIte]
      exact Finset.sum_congr rfl fun _ _ => rfl
    · simp only [h, ↓reduceIte, Finset.sum_const_zero]
  have hint_X : ∀ X : Finset (Sites .d2 L),
      Integrable (fun ω => if (((ω J).2 ∩ D).card : ℝ) ≤ τ * (D.card : ℝ) then
        ‖ampl (partCellOf P) X ω (holeVec φ X)‖ ^ 2 else 0) m := fun X =>
    (part_lo_flip_integral_eq hp h2l.le P X (holeVec φ X) (holeVec_dummy φ X) J τ).1
  refine ⟨by rw [hsplit]; exact integrable_finsetSum _ fun X _ => hint_X X, ?_⟩
  rw [hsplit, integral_finsetSum _ fun X _ => hint_X X]
  -- Express `singlets .d2 D f` as sum over `X` of `∑_{e ∈ torusCellBonds L (D \ X)} pairE e (holeVec φ X)`
  have hsing_X : singlets .d2 D f =
      ∑ X : Finset (Sites .d2 L),
        ∑ e ∈ (torusCellBonds L (HubbardDoping.Body.cellSites (partCellOf P) X J) :
            Finset (Sites .d2 L × Sites .d2 L)),
          pairE e.1 e.2 (holeVec φ X) := by
    have hLgt1 : L ≠ 1 := by have := hL.1; omega
    have h1_ne : (1 : ZMod L) ≠ 0 := by
      intro h0; have hv := congrArg ZMod.val h0
      rw [ZMod.val_zero, ZMod.val_one'' hLgt1] at hv; omega
    let TBD : Finset (Sites .d2 L × Sites .d2 L) := torusCellBonds L D
    have hA_eq : ∀ X : Finset (Sites .d2 L), HubbardDoping.Body.cellSites (partCellOf P) X J = D \ X := fun X => by
      ext z; simp only [HubbardDoping.Body.cellSites, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      rw [partCellOf_eq_iff hp h2l.le P z J]
    have hbond_part : ∀ (e : Sites .d2 L × Sites .d2 L), e ∈ bonds .d2 L D ↔
        (e ∈ TBD ∨ Prod.swap e ∈ TBD) := by
      intro ⟨x, y⟩
      constructor
      · intro he
        obtain ⟨hprod, hne, a, h | h⟩ := Finset.mem_filter.mp he
        · obtain ⟨hx, hy⟩ := Finset.mem_product.mp hprod
          exact Or.inl ((mem_torusCellBonds_iff D (x, y)).mpr ⟨a, hx, hy, h⟩)
        · obtain ⟨hx, hy⟩ := Finset.mem_product.mp hprod
          exact Or.inr ((mem_torusCellBonds_iff D (y, x)).mpr ⟨a, hy, hx, h⟩)
      · rintro (h | h)
        · obtain ⟨a, hx, hy, heq⟩ := (mem_torusCellBonds_iff D (x, y)).mp h
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, ?_, a, Or.inl heq⟩
          intro h0
          have hc : x a = x a + (Pi.single a (1 : ZMod L) : Site 2 L) a := congrFun (h0.trans heq) a
          rw [Pi.single_eq_same] at hc
          exact h1_ne (by linear_combination -hc)
        · obtain ⟨a, hy, hx, heq⟩ := (mem_torusCellBonds_iff D (y, x)).mp h
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, ?_, a, Or.inr heq⟩
          intro h0
          have hc : y a = y a + (Pi.single a (1 : ZMod L) : Site 2 L) a := congrFun (h0.symm.trans heq) a
          rw [Pi.single_eq_same] at hc
          exact h1_ne (by linear_combination -hc)
    have hdisj_D : Disjoint TBD (TBD.image Prod.swap) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨a₁, _, _, heq1⟩ := (mem_torusCellBonds_iff D e).mp he1
      rcases Finset.mem_image.mp he2 with ⟨e', he', hsw⟩
      obtain ⟨a₂, _, _, heq2⟩ := (mem_torusCellBonds_iff D e').mp he'
      have hfst : e'.2 = e.1 := congrArg Prod.fst hsw
      have hsnd : e'.1 = e.2 := congrArg Prod.snd hsw
      have h20 : (Pi.single a₁ (1 : ZMod L) : Site 2 L) + (Pi.single a₂ (1 : ZMod L) : Site 2 L) = 0 := by
        funext j
        have c1 := congrFun (heq2.symm.trans hfst) j
        have c2 := congrFun (hsnd.trans heq1) j
        dsimp only [Pi.add_apply, Pi.zero_apply] at c1 c2 ⊢; linear_combination c1 - c2
      by_cases ha : a₁ = a₂
      · subst ha
        have hv : (2 : ZMod L) = 0 := by
          have hc := congrFun h20 a₁; simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at hc
          linear_combination hc
        have hval := congrArg ZMod.val hv
        rw [ZMod.val_zero, show (2 : ZMod L) = ((2 : ℕ) : ZMod L) by norm_num,
          ZMod.val_natCast_of_lt (by have := hL.1; omega : 2 < L)] at hval
        omega
      · have hc := congrFun h20 a₁
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne ha, add_zero, Pi.zero_apply] at hc
        exact h1_ne hc
    have hbu_eq : bonds .d2 L D = TBD ∪ TBD.image Prod.swap := by
      ext e; rw [hbond_part e, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (h | h); exact Or.inl h; exact Or.inr ⟨Prod.swap e, h, Prod.swap_swap e⟩
      · rintro (h | ⟨e', h', rfl⟩); exact Or.inl h; exact Or.inr (by simpa using h')
    have hsing_tcb : singlets .d2 D f = ∑ e ∈ TBD, Crossover.sngl e.1 e.2 f := by
      unfold singlets; rw [hbu_eq, Finset.sum_union hdisj_D,
        Finset.sum_image (fun _ _ _ _ h => Prod.swap_injective h)]
      simp_rw [Crossover.qf_singletMat]
      have hsym : ∀ e : Sites .d2 L × Sites .d2 L, Crossover.sngl e.2 e.1 f = Crossover.sngl e.1 e.2 f := by
        intro e; unfold Crossover.sngl; refine Finset.sum_congr rfl fun η _ => ?_
        have : swapAt e.2 e.1 η = swapAt e.1 e.2 η := by simp [swapAt, Equiv.swap_comm]
        rw [this]
        by_cases h1 : η e.1 = none <;> by_cases h2 : η e.2 = none <;> simp [h1, h2]
      have hsw2 : ∑ e ∈ TBD, Crossover.sngl e.swap.1 e.swap.2 f = ∑ e ∈ TBD, Crossover.sngl e.1 e.2 f :=
        Finset.sum_congr rfl fun e _ => hsym e
      rw [hsw2]
      ring
    rw [hsing_tcb]
    have hper_e : ∀ e ∈ TBD,
        Crossover.sngl e.1 e.2 f = ∑ X : Finset (Sites .d2 L),
          if e.1 ∉ X ∧ e.2 ∉ X then pairE e.1 e.2 (holeVec φ X) else 0 := by
      intro e _
      unfold Crossover.sngl
      rw [sum_conf]
      refine Finset.sum_congr rfl fun X _ => ?_
      by_cases h12 : e.1 ∉ X ∧ e.2 ∉ X
      · rw [ite_eq_left h12]
        unfold pairE
        refine Finset.sum_congr rfl fun σ _ => ?_
        by_cases hdom : ∀ z ∈ X, σ z = 0
        · rw [ite_eq_left hdom]
          have hx : mkConf X σ e.1 ≠ none := by simp [mkConf, h12.1]
          have hy : mkConf X σ e.2 ≠ none := by simp [mkConf, h12.2]
          have hsw : swapAt e.1 e.2 (mkConf X σ) = mkConf X (swapCfg e.1 e.2 σ) := by
            funext z; simp only [swapAt, Function.comp_apply, mkConf, swapCfg]
            by_cases h1 : z = e.1
            · subst h1; simp [h12.1, h12.2]
            · by_cases h2 : z = e.2
              · subst h2; simp [h12.1, h12.2]
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          have hdom_sw : ∀ z ∈ X, swapCfg e.1 e.2 σ z = 0 := fun z hz => by
            have h1 : z ≠ e.1 := fun h => h12.1 (h ▸ hz)
            have h2 : z ≠ e.2 := fun h => h12.2 (h ▸ hz)
            simpa [swapCfg, Equiv.swap_apply_of_ne_of_ne h1 h2] using hdom z hz
          rw [ite_eq_left ⟨hx, hy⟩, hsw, holeVec_eq, holeVec_eq, ite_eq_left hdom, ite_eq_left hdom_sw]
          rw [norm_sub_rev]
          simp only [φ, waveToComplex, ← Complex.ofReal_sub, Complex.norm_real]
        · have hdom_sw : ¬ ∀ z ∈ X, swapCfg e.1 e.2 σ z = 0 := by
            intro h; apply hdom; intro z hz
            have h1 : z ≠ e.1 := fun he => h12.1 (he ▸ hz)
            have h2 : z ≠ e.2 := fun he => h12.2 (he ▸ hz)
            simpa [swapCfg, Equiv.swap_apply_of_ne_of_ne h1 h2] using h z hz
          rw [ite_eq_right hdom, holeVec_eq, holeVec_eq, ite_eq_right hdom, ite_eq_right hdom_sw]
          simp
      · rw [ite_eq_right h12]
        refine Finset.sum_eq_zero fun σ _ => ?_
        split_ifs with hdom hmk
        · exfalso; apply h12
          exact ⟨fun h => hmk.1 (by simp [mkConf, h]), fun h => hmk.2 (by simp [mkConf, h])⟩
        · rfl
        · rfl
    rw [Finset.sum_congr rfl hper_e, Finset.sum_comm]
    refine Finset.sum_congr rfl fun X _ => ?_
    have hfilt : torusCellBonds L (HubbardDoping.Body.cellSites (partCellOf P) X J) =
        TBD.filter fun e => e.1 ∉ X ∧ e.2 ∉ X :=
      (congrArg (torusCellBonds L) (hA_eq X)).trans (torusCellBonds_sdiff L D X)
    rw [hfilt]
    exact (Finset.sum_filter (p := fun e : Sites .d2 L × Sites .d2 L => e.1 ∉ X ∧ e.2 ∉ X)
      (f := fun e : Sites .d2 L × Sites .d2 L => pairE e.1 e.2 (holeVec φ X)) (s := TBD)).symm
  -- Express `nsq f` as `∑ X, sqn (holeVec φ X)`
  have hnsq_X : nsq f = ∑ X : Finset (Sites .d2 L), sqn (holeVec φ X) := by
    rw [← nsq_waveToComplex f]
    unfold nsq; rw [sum_conf]
    refine Finset.sum_congr rfl fun X _ => ?_
    unfold sqn
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [holeVec_eq]; split_ifs
    · rfl
    · simp
  -- Combine per-`X` low-flip + high-flip bounds
  rw [hsing_X, hnsq_X, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun X _ => ?_
  rw [(part_lo_flip_integral_eq hp h2l.le P X (holeVec φ X) (holeVec_dummy φ X) J τ).2]
  set A := HubbardDoping.Body.cellSites (partCellOf P) X J
  set S_lo := (Finset.range (A.card / 2 + 1)).filter fun ν : ℕ => (ν : ℝ) ≤ τ * (D.card : ℝ)
  set P_lo : Op (Sites .d2 L) := ∑ ν ∈ S_lo, spinProj A (A.card - 2 * ν)
  have hqsum : (∑ ν ∈ S_lo, quad (spinProj A (A.card - 2 * ν)) (holeVec φ X)) =
      quad P_lo (holeVec φ X) := (quad_sum_s1 S_lo _ _).symm
  rw [hqsum]
  obtain ⟨hsqP, hsq1mP, hlo_bd, hsplit_s⟩ :=
    part_lo_sector_singlets_le hL P X (holeVec φ X) J hτ
  have hsqP' : sqn (P_lo *ᵥ holeVec φ X) = quad P_lo (holeVec φ X) := hsqP
  have hsq1mP' : sqn ((1 - P_lo) *ᵥ holeVec φ X) = sqn (holeVec φ X) - quad P_lo (holeVec φ X) := hsq1mP
  have hlo_bd' : (∑ e ∈ (torusCellBonds L A : Finset (Sites .d2 L × Sites .d2 L)),
      pairE e.1 e.2 (P_lo *ᵥ holeVec φ X)) ≤
      4 * τ * (D.card : ℝ) * quad P_lo (holeVec φ X) := hlo_bd
  have hsplit_s' : (∑ e ∈ (torusCellBonds L A : Finset (Sites .d2 L × Sites .d2 L)),
      pairE e.1 e.2 (holeVec φ X)) =
      (∑ e ∈ (torusCellBonds L A : Finset (Sites .d2 L × Sites .d2 L)),
        pairE e.1 e.2 (P_lo *ᵥ holeVec φ X)) +
      (∑ e ∈ (torusCellBonds L A : Finset (Sites .d2 L × Sites .d2 L)),
        pairE e.1 e.2 ((1 - P_lo) *ᵥ holeVec φ X)) := hsplit_s
  have hhi_bd' : (∑ e ∈ (torusCellBonds L A : Finset (Sites .d2 L × Sites .d2 L)),
      pairE e.1 e.2 ((1 - P_lo) *ᵥ holeVec φ X)) ≤
      (exchangeDensity 2 * (D.card : ℝ) + ((boundary .d2 L D).card : ℝ)) *
        (sqn (holeVec φ X) - quad P_lo (holeVec φ X)) := by
    have h0 := pairE_sum_le_of_omits hL hp h2l P J X ((1 - P_lo) *ᵥ holeVec φ X)
      (dummy_one_sub_P_lo P X (holeVec φ X) (holeVec_dummy φ X) J S_lo)
    rw [hsq1mP'] at h0
    exact h0
  have hqP_nn : 0 ≤ quad P_lo (holeVec φ X) := by
    rw [← hsqP']; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hqP_le : quad P_lo (holeVec φ X) ≤ sqn (holeVec φ X) := by
    have h1m_nn : 0 ≤ sqn ((1 - P_lo) *ᵥ holeVec φ X) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [hsq1mP']
  have hbd_nn : (0 : ℝ) ≤ ((boundary .d2 L D).card : ℝ) := Nat.cast_nonneg _
  have hD_nn : (0 : ℝ) ≤ (D.card : ℝ) := Nat.cast_nonneg _
  have hlo_dom : 4 * τ * (D.card : ℝ) * quad P_lo (holeVec φ X) ≤
      4 * τ * (D.card : ℝ) * sqn (holeVec φ X) :=
    mul_le_mul_of_nonneg_left hqP_le (mul_nonneg (mul_nonneg (by norm_num) hτ) hD_nn)
  have hbd_dom : ((boundary .d2 L D).card : ℝ) * (sqn (holeVec φ X) - quad P_lo (holeVec φ X)) ≤
      ((boundary .d2 L D).card : ℝ) * sqn (holeVec φ X) := by
    have := mul_nonneg hbd_nn hqP_nn; linarith
  have hhi_exp : (exchangeDensity 2 * (D.card : ℝ) + ((boundary .d2 L D).card : ℝ)) *
      (sqn (holeVec φ X) - quad P_lo (holeVec φ X)) =
      exchangeDensity 2 * (D.card : ℝ) * sqn (holeVec φ X) -
      exchangeDensity 2 * (D.card : ℝ) * quad P_lo (holeVec φ X) +
      ((boundary .d2 L D).card : ℝ) * (sqn (holeVec φ X) - quad P_lo (holeVec φ X)) := by ring
  have hadd_exp : (4 * τ * (D.card : ℝ) + ((boundary .d2 L D).card : ℝ)) * sqn (holeVec φ X) =
      4 * τ * (D.card : ℝ) * sqn (holeVec φ X) + ((boundary .d2 L D).card : ℝ) * sqn (holeVec φ X) := by ring
  have hpair_le : (∑ e ∈ (torusCellBonds L A : Finset (Sites .d2 L × Sites .d2 L)),
      pairE e.1 e.2 (holeVec φ X)) ≤
      (4 * τ * (D.card : ℝ) + ((boundary .d2 L D).card : ℝ)) * sqn (holeVec φ X) +
      exchangeDensity 2 * (D.card : ℝ) * sqn (holeVec φ X) -
      exchangeDensity 2 * (D.card : ℝ) * quad P_lo (holeVec φ X) := by
    calc (∑ e ∈ (torusCellBonds L A : Finset (Sites .d2 L × Sites .d2 L)),
            pairE e.1 e.2 (holeVec φ X))
        = (∑ e ∈ (torusCellBonds L A : Finset (Sites .d2 L × Sites .d2 L)),
            pairE e.1 e.2 (P_lo *ᵥ holeVec φ X)) +
          (∑ e ∈ (torusCellBonds L A : Finset (Sites .d2 L × Sites .d2 L)),
            pairE e.1 e.2 ((1 - P_lo) *ᵥ holeVec φ X)) := hsplit_s'
      _ ≤ 4 * τ * (D.card : ℝ) * quad P_lo (holeVec φ X) +
          (exchangeDensity 2 * (D.card : ℝ) + ((boundary .d2 L D).card : ℝ)) *
            (sqn (holeVec φ X) - quad P_lo (holeVec φ X)) := add_le_add hlo_bd' hhi_bd'
      _ ≤ 4 * τ * (D.card : ℝ) * sqn (holeVec φ X) +
          (exchangeDensity 2 * (D.card : ℝ) * sqn (holeVec φ X) -
            exchangeDensity 2 * (D.card : ℝ) * quad P_lo (holeVec φ X) +
            ((boundary .d2 L D).card : ℝ) * sqn (holeVec φ X)) := by
          rw [hhi_exp]; exact add_le_add hlo_dom (add_le_add le_rfl hbd_dom)
      _ = (4 * τ * (D.card : ℝ) + ((boundary .d2 L D).card : ℝ)) * sqn (holeVec φ X) +
          exchangeDensity 2 * (D.card : ℝ) * sqn (holeVec φ X) -
          exchangeDensity 2 * (D.card : ℝ) * quad P_lo (holeVec φ X) := by ring
  change exchangeDensity 2 * (D.card : ℝ) * quad P_lo (holeVec φ X) ≤
    exchangeDensity 2 * (D.card : ℝ) * sqn (holeVec φ X) -
    (∑ e ∈ (torusCellBonds L A : Finset (Sites .d2 L × Sites .d2 L)),
      pairE e.1 e.2 (holeVec φ X)) +
    (4 * τ * (D.card : ℝ) + ((boundary .d2 L D).card : ℝ)) * sqn (holeVec φ X)
  linarith only [hpair_le]

/-! #### Cut-zone slice bound for `PartDraw .d2 L p l` -/

open Classical in
private def partCutSurfSlice (L q l : ℕ) [NeZero L]
    (I : Region .d2 L) (S_surf : Finset (Sites .d2 L)) : Region .d2 L :=
  S_surf.biUnion fun c_p =>
    (Outside.enlargedCorners .d2 L q 1 c_p).biUnion fun a =>
      Finset.univ.biUnion fun j₀ : Fin 2 =>
        (cube q a).filter fun z : Sites .d2 L =>
          ∃ π₀ ∈ planes .d2 I (cube q c_p) j₀,
            ∃ m : ℤ, |m| ≤ ((2 * l : ℕ) : ℤ) ∧ z j₀ = π₀ + (m : ZMod L)

open Classical in
private def partCutNvSlice (L q l : ℕ) [NeZero L]
    (S₁ : Finset (Sites .d2 L)) : Region .d2 L :=
  S₁.biUnion fun c =>
    (Outside.enlargedCorners .d2 L q 1 c).biUnion fun b_Y =>
      (Outside.enlargedCorners .d2 L q 1 b_Y).biUnion fun a =>
        Finset.univ.biUnion fun j₀ : Fin 2 =>
          (cube q a).filter fun z : Sites .d2 L =>
            ∃ π₀ ∈ ({b_Y j₀, b_Y j₀ + ((q - 1 : ℕ) : ZMod L)} : Finset (ZMod L)),
              ∃ m : ℤ, |m| ≤ ((2 * l : ℕ) : ℤ) ∧ z j₀ = π₀ + (m : ZMod L)

omit [NeZero L] in
private lemma exists_manhattan_step_2d (B : Region .d2 L) (z : Sites .d2 L) (hz : z ∈ B) (r : ℕ) :
    ∀ (N : ℕ) (u_off : Fin Dim.d2.toNat → ℤ),
      (∑ j : Fin Dim.d2.toNat, (u_off j).natAbs) = N →
      (∀ j, |u_off j| ≤ (r : ℤ)) →
      (z + (fun j : Fin Dim.d2.toNat => (u_off j : ZMod L))) ∉ B →
      ∃ (j₀ : Fin Dim.d2.toNat) (v₁ v₂ : Fin Dim.d2.toNat → ℤ),
        (∀ j, |v₁ j| ≤ (r : ℤ)) ∧ (∀ j, |v₂ j| ≤ (r : ℤ)) ∧
        (z + (fun j : Fin Dim.d2.toNat => (v₁ j : ZMod L))) ∈ B ∧
        (z + (fun j : Fin Dim.d2.toNat => (v₂ j : ZMod L))) ∉ B ∧
        (v₂ = v₁ + Pi.single j₀ 1 ∨ v₁ = v₂ + Pi.single j₀ 1) := by
  intro N
  induction N with
  | zero =>
    intro u_off hsum _ hnot
    have h0 : ∀ j, u_off j = 0 := fun j =>
      Int.natAbs_eq_zero.mp ((Finset.sum_eq_zero_iff.mp hsum) j (Finset.mem_univ j))
    have heq : (z + (fun j : Fin Dim.d2.toNat => (u_off j : ZMod L))) = z := by
      funext j; simp [h0 j]
    exact absurd hz (heq ▸ hnot)
  | succ N ih =>
    intro u_off hsum hu hnot
    have hex : ∃ j₀ ∈ (Finset.univ : Finset (Fin Dim.d2.toNat)), (u_off j₀).natAbs ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : ∑ j : Fin Dim.d2.toNat, (u_off j).natAbs = 0 := Finset.sum_eq_zero hall
      omega
    obtain ⟨j₀, _, hj₀⟩ := hex
    have hne0 : u_off j₀ ≠ 0 := Int.natAbs_ne_zero.mp hj₀
    let u' : Fin Dim.d2.toNat → ℤ :=
      Function.update u_off j₀ (if 0 < u_off j₀ then u_off j₀ - 1 else u_off j₀ + 1)
    have hu' : ∀ j, |u' j| ≤ (r : ℤ) := fun j => by
      by_cases hj : j = j₀
      · subst hj; simp only [u', Function.update_self]
        have huj := abs_le.mp (hu j); rw [abs_le]; split_ifs <;> omega
      · simpa [u', hj] using hu j
    have hsum' : (∑ j : Fin Dim.d2.toNat, (u' j).natAbs) = N := by
      have h1 := (Finset.add_sum_erase Finset.univ (fun j => (u' j).natAbs) (Finset.mem_univ j₀)).symm
      have h2 := (Finset.add_sum_erase Finset.univ (fun j => (u_off j).natAbs) (Finset.mem_univ j₀)).symm
      have herase : ∑ j ∈ Finset.univ.erase j₀, (u' j).natAbs =
          ∑ j ∈ Finset.univ.erase j₀, (u_off j).natAbs :=
        Finset.sum_congr rfl fun j hj => by
          dsimp only [u']; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have hat : (u' j₀).natAbs + 1 = (u_off j₀).natAbs := by
        simp only [u', Function.update_self]; split_ifs <;> omega
      omega
    have hstep : u_off = u' + Pi.single j₀ 1 ∨ u' = u_off + Pi.single j₀ 1 := by
      by_cases hpos : 0 < u_off j₀
      · left; funext j; by_cases hj : j = j₀
        · subst hj; simp [u', hpos]
        · simp [u', hj]
      · right; funext j; by_cases hj : j = j₀
        · subst hj; simp [u', hpos]
        · simp [u', hj]
    by_cases hmem : (z + (fun j : Fin Dim.d2.toNat => (u' j : ZMod L))) ∈ B
    · exact ⟨j₀, u', u_off, hu', hu, hmem, hnot, hstep⟩
    · exact ih u' hsum' hu' hmem

private lemma cube_out_coord_2d {q : ℕ} (hq : 0 < q) (hqL : q ≤ L)
    {a x : Sites .d2 L} (hx : x ∈ cube q a) (j : Fin 2) :
    (x + (Pi.single j 1 : Sites .d2 L) ∉ cube q a → x j = a j + ((q - 1 : ℕ) : ZMod L)) ∧
    (x - (Pi.single j 1 : Sites .d2 L) ∉ cube q a → x j = a j) := by
  have hxj : (x j - a j).val < q := (Finset.mem_filter.mp hx).2 j
  constructor
  · intro hnot
    have hval : (x j - a j).val = q - 1 := by
      by_contra hne
      have hlt : (x j - a j).val + 1 < q := by omega
      apply hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => ?_⟩
      by_cases hk : k = j
      · subst hk
        have hsub : x k + (Pi.single k 1 : Sites .d2 L) k - a k =
            (((x k - a k).val + 1 : ℕ) : ZMod L) := by
          simp only [Pi.single_eq_same]; push_cast; rw [ZMod.natCast_zmod_val]; ring
        rw [Pi.add_apply, hsub, ZMod.val_natCast_of_lt (hlt.trans_le hqL)]
        exact hlt
      · simpa [Pi.single_eq_of_ne hk] using (Finset.mem_filter.mp hx).2 k
    have : x j - a j = ((q - 1 : ℕ) : ZMod L) := by rw [← hval, ZMod.natCast_zmod_val]
    linear_combination this
  · intro hnot
    have hval : (x j - a j).val = 0 := by
      by_contra hne
      have hpos : 0 < (x j - a j).val := Nat.pos_of_ne_zero hne
      apply hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => ?_⟩
      by_cases hk : k = j
      · subst hk
        have hsub : x k - (Pi.single k 1 : Sites .d2 L) k - a k =
            (((x k - a k).val - 1 : ℕ) : ZMod L) := by
          simp only [Pi.single_eq_same]; rw [Nat.cast_sub hpos, Nat.cast_one, ZMod.natCast_zmod_val]; ring
        rw [Pi.sub_apply, hsub, ZMod.val_natCast_of_lt (by omega : (x k - a k).val - 1 < L)]
        omega
      · simpa [Pi.single_eq_of_ne hk] using (Finset.mem_filter.mp hx).2 k
    have : x j - a j = 0 := by
      have := congrArg (Nat.cast (R := ZMod L)) hval
      simpa [ZMod.natCast_zmod_val] using this
    linear_combination this

open Classical in
private lemma part_cutZone_card_le {q p l : ℕ} [NeZero p]
    (D : Grid .d2 L q) (hp : CellParams L p l) (h2lq : 2 * l ≤ q)
    (hqL : q ≤ L) (_h4lL : 4 * l + 1 < L)
    {A : ℝ} (hA : 0 ≤ A) {u : Sites .d2 L → Kind}
    (I : Region .d2 L) (S₁ S_surf : Finset (Sites .d2 L))
    (hS₁ : S₁ ⊆ nonVoidCubes .d2 L q u)
    (hcov : Iᶜ ∩ nonVoidZone .d2 L q u ⊆ S₁.biUnion (enlarged .d2 L q))
    (hS_surf : S_surf ⊆ corners .d2 L q)
    (hrim : ∀ x ∈ rim .d2 I ∪ rim .d2 Iᶜ, siteCorner q x ∈ S_surf)
    (hplanes : ∀ z ∈ S_surf, ∀ j, ((planes .d2 I (cube q z) j).card : ℝ) ≤ A)
    (P : PartDraw .d2 L p l) :
    (((Iᶜ ∩ nonVoidZone .d2 L q u).filter fun z : Sites .d2 L =>
        ¬(partCell P (partCellOf P z) ⊆ Iᶜ ∩ nonVoidZone .d2 L q u)).card : ℝ) ≤
      1620 * (l : ℝ) * (q : ℝ) * (S₁.card : ℝ) +
      90 * A * (l : ℝ) * (q : ℝ) * (S_surf.card : ℝ) := by
  let E := Iᶜ
  let Y_zone := nonVoidZone .d2 L q u
  have hl : 1 ≤ l := hp.l_pos
  have h2lL : 2 * l ≤ L := h2lq.trans hqL
  have h1L : 1 < L := by omega
  have hone_ne_zero : (1 : ZMod L) ≠ 0 := by
    intro h0; have hv := congrArg ZMod.val h0
    rw [ZMod.val_zero, ← Nat.cast_one, ZMod.val_natCast_of_lt h1L] at hv; omega
  have hsub : ((E ∩ Y_zone).filter fun z : Sites .d2 L =>
      ¬(partCell P (partCellOf P z) ⊆ E ∩ Y_zone)) ⊆
      partCutSurfSlice L q l I S_surf ∪ partCutNvSlice L q l S₁ := by
    intro z hz
    obtain ⟨hz_EY, hnot_sub⟩ := Finset.mem_filter.mp hz
    obtain ⟨w, hw_cell, hw_not⟩ := Finset.not_subset.mp hnot_sub
    have hz_cell : z ∈ partCell P (partCellOf P z) := mem_partCell_partCellOf hp h2lL P z
    obtain ⟨u_off, hu_off, hw_eq⟩ := partCell_offset hp P (partCellOf P z) hz_cell hw_cell
    obtain ⟨j₀, v₁, v₂, hv₁, hv₂, hq₁_EY, hq₂_not, hstep⟩ :=
      exists_manhattan_step_2d (E ∩ Y_zone) z hz_EY (2 * l) _ u_off rfl
        (fun j => by simpa [Nat.cast_mul] using hu_off j) (hw_eq ▸ hw_not)
    let q₁ : Sites .d2 L := z + (fun j : Fin Dim.d2.toNat => (v₁ j : ZMod L))
    let q₂ : Sites .d2 L := z + (fun j : Fin Dim.d2.toNat => (v₂ j : ZMod L))
    change q₁ ∈ E ∩ Y_zone at hq₁_EY
    change q₂ ∉ E ∩ Y_zone at hq₂_not
    by_cases hq₂_E : q₂ ∈ E
    · refine Finset.mem_union_right _ ?_
      unfold partCutNvSlice
      have hq₂_nY : q₂ ∉ Y_zone := fun hY => hq₂_not (Finset.mem_inter.mpr ⟨hq₂_E, hY⟩)
      obtain ⟨c, hc_S₁, hq₁_enl⟩ := Finset.mem_biUnion.mp (hcov hq₁_EY)
      have hc_nv : c ∈ nonVoidCubes .d2 L q u := hS₁ hc_S₁
      have henl_eq : enlarged .d2 L q c = (enlargedCorners .d2 L q 1 c).biUnion (cube q) := by
        simp [enlarged, enlargedCorners]
      rw [henl_eq] at hq₁_enl
      obtain ⟨b', hb'_ec, hq₁_b'⟩ := Finset.mem_biUnion.mp hq₁_enl
      have hb'_cor : b' ∈ corners .d2 L q := (Finset.mem_filter.mp hb'_ec).1
      let b_Y := siteCorner q q₁
      have hb_eq : b_Y = b' := siteCorner_unique_of_mem_cube D.positive D.divides hb'_cor hq₁_b'
      have hb_ec : b_Y ∈ enlargedCorners .d2 L q 1 c := hb_eq ▸ hb'_ec
      have hb_cor : b_Y ∈ corners .d2 L q := hb_eq ▸ hb'_cor
      have hq₁_cube : q₁ ∈ cube q b_Y := hb_eq ▸ hq₁_b'
      have hcube_sub_Y : cube q b_Y ⊆ Y_zone := fun y hy =>
        Finset.mem_biUnion.mpr ⟨c, hc_nv, by rw [henl_eq]; exact Finset.mem_biUnion.mpr ⟨b_Y, hb_ec, hy⟩⟩
      have hq₂_ncube : q₂ ∉ cube q b_Y := fun h => hq₂_nY (hcube_sub_Y h)
      have hπ_mem : q₁ j₀ ∈ ({b_Y j₀, b_Y j₀ + ((q - 1 : ℕ) : ZMod L)} : Finset (ZMod L)) := by
        rcases hstep with hpos | hneg
        · have hq₂_step : q₂ = q₁ + (Pi.single j₀ 1 : Sites .d2 L) := by
            funext j; dsimp only [q₁, q₂]; rw [hpos]
            by_cases hj : j = j₀
            · subst hj; simp only [Pi.add_apply, Int.cast_add, Int.cast_one, Pi.single_eq_same]; ring
            · simp only [Pi.add_apply, Int.cast_add, Pi.single_eq_of_ne hj, Int.cast_zero, add_zero]
          have hc1 := (cube_out_coord_2d D.positive hqL hq₁_cube j₀).1 (hq₂_step ▸ hq₂_ncube)
          simp [hc1]
        · have hq₂_step : q₂ = q₁ - (Pi.single j₀ 1 : Sites .d2 L) := by
            funext j; dsimp only [q₁, q₂]; rw [hneg]
            by_cases hj : j = j₀
            · subst hj; simp only [Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_one, Pi.single_eq_same]; ring
            · simp only [Pi.add_apply, Pi.sub_apply, Int.cast_add, Pi.single_eq_of_ne hj, Int.cast_zero, add_zero, sub_zero]
          have hc2 := (cube_out_coord_2d D.positive hqL hq₁_cube j₀).2 (hq₂_step ▸ hq₂_ncube)
          simp [hc2]
      have hz_enl : z ∈ (enlargedCorners .d2 L q 1 b_Y).biUnion (cube q) := by
        have h1 : z ∈ enlarged .d2 L q b_Y :=
          mem_enlarged_of_offset hb_cor D.positive D.divides hqL hq₁_cube (fun j => -v₁ j)
            (fun j => by rw [abs_neg]; exact (hv₁ j).trans (by exact_mod_cast h2lq))
            (by funext j; dsimp only [q₁]; simp only [Pi.add_apply, Int.cast_neg]; ring)
        simpa [enlarged, enlargedCorners] using h1
      obtain ⟨a, ha_ec, hz_a⟩ := Finset.mem_biUnion.mp hz_enl
      refine Finset.mem_biUnion.mpr ⟨c, hc_S₁,
        Finset.mem_biUnion.mpr ⟨b_Y, hb_ec,
          Finset.mem_biUnion.mpr ⟨a, ha_ec,
            Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀,
              Finset.mem_filter.mpr ⟨hz_a, q₁ j₀, hπ_mem, -v₁ j₀, ?_, ?_⟩⟩⟩⟩⟩
      · rw [abs_neg]; simpa [Nat.cast_mul] using hv₁ j₀
      · dsimp only [q₁]; simp only [Pi.add_apply, Int.cast_neg]; ring
    · refine Finset.mem_union_left _ ?_
      unfold partCutSurfSlice
      have hq₁_E : q₁ ∈ Iᶜ := (Finset.mem_inter.mp hq₁_EY).1
      have hq₂_I : q₂ ∈ I := by
        dsimp only [E] at hq₂_E; exact Finset.notMem_compl.mp hq₂_E
      have hadj_step : ∀ p₀ : Sites .d2 L,
          (torusGraph 2 L).Adj p₀ (p₀ + (Pi.single j₀ 1 : Sites .d2 L)) := fun p₀ =>
        ⟨fun he => by
          have hj := congrFun he j₀; simp only [Pi.add_apply, Pi.single_eq_same, left_eq_add] at hj
          exact hone_ne_zero hj, j₀, Or.inl rfl⟩
      rcases hstep with hpos | hneg
      · have hq₂_step : q₂ = q₁ + (Pi.single j₀ 1 : Sites .d2 L) := by
          funext j; dsimp only [q₁, q₂]; rw [hpos]
          by_cases hj : j = j₀
          · subst hj; simp only [Pi.add_apply, Int.cast_add, Int.cast_one, Pi.single_eq_same]; ring
          · simp only [Pi.add_apply, Int.cast_add, Pi.single_eq_of_ne hj, Int.cast_zero, add_zero]
        have hbd : (q₁, q₂) ∈ boundary .d2 L Iᶜ :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq₁_E, by simpa using hq₂_I⟩,
            hq₂_step ▸ hadj_step q₁⟩
        have hc_p : siteCorner q q₁ ∈ S_surf :=
          hrim q₁ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(q₁, q₂), hbd, rfl⟩))
        have hcp_cor : siteCorner q q₁ ∈ corners .d2 L q := siteCorner_mem_corners D.positive q₁
        have hq₁_cube : q₁ ∈ cube q (siteCorner q q₁) := mem_cube_siteCorner D.positive q₁
        have hpl : q₁ j₀ ∈ planes .d2 I (cube q (siteCorner q q₁)) j₀ := by
          refine Finset.mem_image.mpr ⟨q₁, Finset.mem_filter.mpr ⟨hq₁_cube, ?_⟩, rfl⟩
          have hq₁_nI : q₁ ∉ I := Finset.mem_compl.mp hq₁_E
          rw [← hq₂_step]; tauto
        have hz_enl : z ∈ (enlargedCorners .d2 L q 1 (siteCorner q q₁)).biUnion (cube q) := by
          have h1 : z ∈ enlarged .d2 L q (siteCorner q q₁) :=
            mem_enlarged_of_offset hcp_cor D.positive D.divides hqL hq₁_cube (fun j => -v₁ j)
              (fun j => by rw [abs_neg]; exact (hv₁ j).trans (by exact_mod_cast h2lq))
              (by funext j; dsimp only [q₁]; simp only [Pi.add_apply, Int.cast_neg]; ring)
          simpa [enlarged, enlargedCorners] using h1
        obtain ⟨a, ha_ec, hz_a⟩ := Finset.mem_biUnion.mp hz_enl
        refine Finset.mem_biUnion.mpr ⟨siteCorner q q₁, hc_p,
          Finset.mem_biUnion.mpr ⟨a, ha_ec,
            Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀,
              Finset.mem_filter.mpr ⟨hz_a, q₁ j₀, hpl, -v₁ j₀, ?_, ?_⟩⟩⟩⟩
        · rw [abs_neg]; simpa [Nat.cast_mul] using hv₁ j₀
        · dsimp only [q₁]; simp only [Pi.add_apply, Int.cast_neg]; ring
      · have hq₁_step : q₁ = q₂ + (Pi.single j₀ 1 : Sites .d2 L) := by
          funext j; dsimp only [q₁, q₂]; rw [hneg]
          by_cases hj : j = j₀
          · subst hj; simp only [Pi.add_apply, Int.cast_add, Int.cast_one, Pi.single_eq_same]; ring
          · simp only [Pi.add_apply, Int.cast_add, Pi.single_eq_of_ne hj, Int.cast_zero, add_zero]
        have hbd : (q₂, q₁) ∈ boundary .d2 L I :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq₂_I, hq₁_E⟩,
            hq₁_step ▸ hadj_step q₂⟩
        have hc_p : siteCorner q q₂ ∈ S_surf :=
          hrim q₂ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(q₂, q₁), hbd, rfl⟩))
        have hcp_cor : siteCorner q q₂ ∈ corners .d2 L q := siteCorner_mem_corners D.positive q₂
        have hq₂_cube : q₂ ∈ cube q (siteCorner q q₂) := mem_cube_siteCorner D.positive q₂
        have hpl : q₂ j₀ ∈ planes .d2 I (cube q (siteCorner q q₂)) j₀ := by
          refine Finset.mem_image.mpr ⟨q₂, Finset.mem_filter.mpr ⟨hq₂_cube, ?_⟩, rfl⟩
          have hq₁_nI : q₁ ∉ I := Finset.mem_compl.mp hq₁_E
          rw [← hq₁_step]; tauto
        have hz_enl : z ∈ (enlargedCorners .d2 L q 1 (siteCorner q q₂)).biUnion (cube q) := by
          have h1 : z ∈ enlarged .d2 L q (siteCorner q q₂) :=
            mem_enlarged_of_offset hcp_cor D.positive D.divides hqL hq₂_cube (fun j => -v₂ j)
              (fun j => by rw [abs_neg]; exact (hv₂ j).trans (by exact_mod_cast h2lq))
              (by funext j; dsimp only [q₂]; simp only [Pi.add_apply, Int.cast_neg]; ring)
          simpa [enlarged, enlargedCorners] using h1
        obtain ⟨a, ha_ec, hz_a⟩ := Finset.mem_biUnion.mp hz_enl
        refine Finset.mem_biUnion.mpr ⟨siteCorner q q₂, hc_p,
          Finset.mem_biUnion.mpr ⟨a, ha_ec,
            Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀,
              Finset.mem_filter.mpr ⟨hz_a, q₂ j₀, hpl, -v₂ j₀, ?_, ?_⟩⟩⟩⟩
        · rw [abs_neg]; simpa [Nat.cast_mul] using hv₂ j₀
        · dsimp only [q₂]; simp only [Pi.add_apply, Int.cast_neg]; ring
  have h5l : ((2 * (2 * l) + 1 : ℕ) : ℝ) ≤ 5 * (l : ℝ) := by
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    push_cast; linarith
  have hZ_surf : ((partCutSurfSlice L q l I S_surf).card : ℝ) ≤
      90 * A * (l : ℝ) * (q : ℝ) * (S_surf.card : ℝ) := by
    have hnat : (partCutSurfSlice L q l I S_surf).card ≤
        ∑ c_p ∈ S_surf, 9 * ∑ j₀ : Fin 2,
          (planes .d2 I (cube q c_p) j₀).card * (2 * (2 * l) + 1) * q := by
      unfold partCutSurfSlice
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c_p hc_p => Finset.card_biUnion_le.trans ?_)
      have hec : (enlargedCorners .d2 L q 1 c_p).card ≤ 9 := by
        simpa [Dim.toNat] using enlargedCorners_card_le D.positive D.divides 1 (hS_surf hc_p)
      calc
        ∑ a ∈ enlargedCorners .d2 L q 1 c_p,
            (Finset.univ.biUnion fun j₀ : Fin 2 =>
              (cube q a).filter fun z : Sites .d2 L =>
                ∃ π₀ ∈ planes .d2 I (cube q c_p) j₀,
                  ∃ m : ℤ, |m| ≤ ((2 * l : ℕ) : ℤ) ∧ z j₀ = π₀ + (m : ZMod L)).card
          ≤ ∑ _a ∈ enlargedCorners .d2 L q 1 c_p, ∑ j₀ : Fin 2,
              (planes .d2 I (cube q c_p) j₀).card * (2 * (2 * l) + 1) * q :=
            Finset.sum_le_sum fun a _ => Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j₀ _ => by
              simpa [Dim.toNat] using thick_plane_slice_card_le (d := .d2) q (2 * l) a j₀ (planes .d2 I (cube q c_p) j₀))
        _ = (enlargedCorners .d2 L q 1 c_p).card * ∑ j₀ : Fin 2,
              (planes .d2 I (cube q c_p) j₀).card * (2 * (2 * l) + 1) * q := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 9 * ∑ j₀ : Fin 2, (planes .d2 I (cube q c_p) j₀).card * (2 * (2 * l) + 1) * q :=
            Nat.mul_le_mul_right _ hec
    calc ((partCutSurfSlice L q l I S_surf).card : ℝ)
        ≤ ∑ c_p ∈ S_surf, 9 * ∑ j₀ : Fin 2,
            ((planes .d2 I (cube q c_p) j₀).card : ℝ) * ((2 * (2 * l) + 1 : ℕ) : ℝ) * (q : ℝ) := by
          exact_mod_cast hnat
      _ ≤ ∑ _c_p ∈ S_surf, 9 * ∑ _j₀ : Fin 2, A * (5 * (l : ℝ)) * (q : ℝ) := by
          refine Finset.sum_le_sum fun c_p hc_p => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j₀ _ => ?_) (by norm_num)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hplanes c_p hc_p j₀) h5l (by positivity) hA) (Nat.cast_nonneg q)
      _ = 90 * A * (l : ℝ) * (q : ℝ) * (S_surf.card : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hZ_nv : ((partCutNvSlice L q l S₁).card : ℝ) ≤
      1620 * (l : ℝ) * (q : ℝ) * (S₁.card : ℝ) := by
    have hnat : (partCutNvSlice L q l S₁).card ≤
        ∑ _c ∈ S₁, 9 * (9 * (2 * (2 * (2 * (2 * l) + 1) * q))) := by
      unfold partCutNvSlice
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c hc => Finset.card_biUnion_le.trans ?_)
      have hec1 : (enlargedCorners .d2 L q 1 c).card ≤ 9 := by
        simpa [Dim.toNat] using enlargedCorners_card_le D.positive D.divides 1 (Finset.mem_filter.mp (hS₁ hc)).1
      calc
        ∑ b_Y ∈ enlargedCorners .d2 L q 1 c,
            ((enlargedCorners .d2 L q 1 b_Y).biUnion fun a =>
              Finset.univ.biUnion fun j₀ : Fin 2 =>
                (cube q a).filter fun z : Sites .d2 L =>
                  ∃ π₀ ∈ ({b_Y j₀, b_Y j₀ + ((q - 1 : ℕ) : ZMod L)} : Finset (ZMod L)),
                    ∃ m : ℤ, |m| ≤ ((2 * l : ℕ) : ℤ) ∧ z j₀ = π₀ + (m : ZMod L)).card
          ≤ ∑ _b_Y ∈ enlargedCorners .d2 L q 1 c, 9 * (2 * (2 * (2 * (2 * l) + 1) * q)) := by
            refine Finset.sum_le_sum fun b_Y hb_Y => Finset.card_biUnion_le.trans ?_
            have hec2 : (enlargedCorners .d2 L q 1 b_Y).card ≤ 9 := by
              simpa [Dim.toNat] using enlargedCorners_card_le D.positive D.divides 1 (Finset.mem_filter.mp hb_Y).1
            calc
              ∑ a ∈ enlargedCorners .d2 L q 1 b_Y,
                  (Finset.univ.biUnion fun j₀ : Fin 2 => _).card
                ≤ ∑ _a ∈ enlargedCorners .d2 L q 1 b_Y, 2 * (2 * (2 * (2 * l) + 1) * q) := by
                  refine Finset.sum_le_sum fun a _ => Finset.card_biUnion_le.trans ?_
                  calc ∑ j₀ : Fin 2, _
                      ≤ ∑ _j₀ : Fin 2, 2 * (2 * (2 * l) + 1) * q := by
                        refine Finset.sum_le_sum fun j₀ _ => ?_
                        have hts : ((cube q a).filter fun z : Sites .d2 L =>
                            ∃ π₀ ∈ ({b_Y j₀, b_Y j₀ + ((q - 1 : ℕ) : ZMod L)} : Finset (ZMod L)),
                              ∃ m : ℤ, |m| ≤ ((2 * l : ℕ) : ℤ) ∧ z j₀ = π₀ + (m : ZMod L)).card ≤
                            ({b_Y j₀, b_Y j₀ + ((q - 1 : ℕ) : ZMod L)} : Finset (ZMod L)).card *
                              (2 * (2 * l) + 1) * q := by
                          simpa [Dim.toNat] using thick_plane_slice_card_le (d := .d2) q (2 * l) a j₀
                            ({b_Y j₀, b_Y j₀ + ((q - 1 : ℕ) : ZMod L)} : Finset (ZMod L))
                        have hpair : ({b_Y j₀, b_Y j₀ + ((q - 1 : ℕ) : ZMod L)} : Finset (ZMod L)).card ≤ 2 :=
                          Finset.card_le_two
                        exact hts.trans (Nat.mul_le_mul_right q (Nat.mul_le_mul_right (2 * (2 * l) + 1) hpair))
                    _ = 2 * (2 * (2 * (2 * l) + 1) * q) := by
                        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
              _ = (enlargedCorners .d2 L q 1 b_Y).card * (2 * (2 * (2 * (2 * l) + 1) * q)) := by
                  rw [Finset.sum_const, smul_eq_mul]
              _ ≤ 9 * (2 * (2 * (2 * (2 * l) + 1) * q)) := Nat.mul_le_mul_right _ hec2
        _ = (enlargedCorners .d2 L q 1 c).card * (9 * (2 * (2 * (2 * (2 * l) + 1) * q))) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 9 * (9 * (2 * (2 * (2 * (2 * l) + 1) * q))) := Nat.mul_le_mul_right _ hec1
    have hnat' : (partCutNvSlice L q l S₁).card ≤ S₁.card * (324 * (2 * (2 * l) + 1) * q) := by
      refine hnat.trans (le_of_eq ?_); rw [Finset.sum_const, smul_eq_mul]; ring
    have hr : ((partCutNvSlice L q l S₁).card : ℝ) ≤
        (S₁.card : ℝ) * (324 * ((2 * (2 * l) + 1 : ℕ) : ℝ) * (q : ℝ)) := by exact_mod_cast hnat'
    calc ((partCutNvSlice L q l S₁).card : ℝ)
        ≤ (S₁.card : ℝ) * (324 * (5 * (l : ℝ)) * (q : ℝ)) :=
          hr.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5l (by norm_num)) (Nat.cast_nonneg q))
            (Nat.cast_nonneg _))
      _ = 1620 * (l : ℝ) * (q : ℝ) * (S₁.card : ℝ) := by ring
  have hu : (((E ∩ Y_zone).filter fun z : Sites .d2 L =>
      ¬(partCell P (partCellOf P z) ⊆ E ∩ Y_zone)).card : ℝ) ≤
      ((partCutSurfSlice L q l I S_surf).card : ℝ) + ((partCutNvSlice L q l S₁).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  linarith

private lemma boundary_biUnion_card_le_2d {α : Type*} (s : Finset α) (F : α → Region .d2 L) :
    (boundary .d2 L (s.biUnion F)).card ≤ ∑ a ∈ s, (boundary .d2 L (F a)).card := by
  have hsub : boundary .d2 L (s.biUnion F) ⊆ s.biUnion fun a => boundary .d2 L (F a) := by
    intro e he
    obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp he
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprod
    obtain ⟨a, ha, hx⟩ := Finset.mem_biUnion.mp h1
    have hy : e.2 ∉ F a := fun h => (Finset.mem_compl.mp h2) (Finset.mem_biUnion.mpr ⟨a, ha, h⟩)
    exact Finset.mem_biUnion.mpr ⟨a, ha,
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_compl.mpr hy⟩, hadj⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

open Classical in
private lemma cube_boundary_card_le_2d {q : ℕ} (hq : 0 < q) (hqL : q ≤ L) (a : Sites .d2 L) :
    (boundary .d2 L (cube q a)).card ≤ 4 * q := by
  let F_pos : Fin 2 → Region .d2 L := fun j =>
    (cube q a).filter fun x => x + (Pi.single j 1 : Sites .d2 L) ∉ cube q a
  let F_neg : Fin 2 → Region .d2 L := fun j =>
    (cube q a).filter fun x => x - (Pi.single j 1 : Sites .d2 L) ∉ cube q a
  have hsub : boundary .d2 L (cube q a) ⊆
      Finset.univ.biUnion fun j : Fin 2 =>
        ((F_pos j).image fun x => (x, x + (Pi.single j 1 : Sites .d2 L))) ∪
        ((F_neg j).image fun x => (x, x - (Pi.single j 1 : Sites .d2 L))) := by
    intro e he
    obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp he
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprod
    have h2' : e.2 ∉ cube q a := Finset.mem_compl.mp h2
    obtain ⟨_, j, hj | hj⟩ := hadj
    · refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨e.1, Finset.mem_filter.mpr ⟨h1, hj ▸ h2'⟩, Prod.ext rfl hj.symm⟩)⟩
    · have he2 : e.2 = e.1 - (Pi.single j 1 : Sites .d2 L) := by rw [hj]; abel
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨e.1, Finset.mem_filter.mpr ⟨h1, he2 ▸ h2'⟩, Prod.ext rfl he2.symm⟩)⟩
  have hpos_le : ∀ j : Fin 2, (F_pos j).card ≤ q := fun j => by
    have hs : F_pos j ⊆ (cube q a).filter fun z : Sites .d2 L =>
        ∃ π₀ ∈ ({a j + ((q - 1 : ℕ) : ZMod L)} : Finset (ZMod L)),
          ∃ m : ℤ, |m| ≤ ((0 : ℕ) : ℤ) ∧ z j = π₀ + (m : ZMod L) := fun x hx => by
      obtain ⟨hxc, hnot⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxc, _, Finset.mem_singleton_self _, 0, by simp,
        by simpa using (cube_out_coord_2d hq hqL hxc j).1 hnot⟩
    refine (Finset.card_le_card hs).trans ?_
    simpa [Dim.toNat] using thick_plane_slice_card_le (d := .d2) q 0 a j {a j + ((q - 1 : ℕ) : ZMod L)}
  have hneg_le : ∀ j : Fin 2, (F_neg j).card ≤ q := fun j => by
    have hs : F_neg j ⊆ (cube q a).filter fun z : Sites .d2 L =>
        ∃ π₀ ∈ ({a j} : Finset (ZMod L)),
          ∃ m : ℤ, |m| ≤ ((0 : ℕ) : ℤ) ∧ z j = π₀ + (m : ZMod L) := fun x hx => by
      obtain ⟨hxc, hnot⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxc, _, Finset.mem_singleton_self _, 0, by simp,
        by simpa using (cube_out_coord_2d hq hqL hxc j).2 hnot⟩
    refine (Finset.card_le_card hs).trans ?_
    simpa [Dim.toNat] using thick_plane_slice_card_le (d := .d2) q 0 a j {a j}
  calc (boundary .d2 L (cube q a)).card
      ≤ ∑ j : Fin 2, (((F_pos j).image fun x => (x, x + (Pi.single j 1 : Sites .d2 L))) ∪
          ((F_neg j).image fun x => (x, x - (Pi.single j 1 : Sites .d2 L)))).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin 2, (q + q) := Finset.sum_le_sum fun j _ =>
        (Finset.card_union_le _ _).trans
          (Nat.add_le_add (Finset.card_image_le.trans (hpos_le j)) (Finset.card_image_le.trans (hneg_le j)))
    _ = 4 * q := by simp; ring

open Classical in
private lemma surface_boundary_card_le_2d {q : ℕ} (hq : 0 < q)
    {A : ℝ} (_hA : 0 ≤ A) (I : Region .d2 L) (S_surf : Finset (Sites .d2 L))
    (hrim : ∀ x ∈ rim .d2 I ∪ rim .d2 Iᶜ, siteCorner q x ∈ S_surf)
    (hplanes : ∀ z ∈ S_surf, ∀ j, ((planes .d2 I (cube q z) j).card : ℝ) ≤ A) :
    ((boundary .d2 L Iᶜ).card : ℝ) ≤ 4 * A * (q : ℝ) * (S_surf.card : ℝ) := by
  let Slice : Sites .d2 L → Fin 2 → Region .d2 L := fun z j =>
    (cube q z).filter fun u : Sites .d2 L => u j ∈ planes .d2 I (cube q z) j
  have hsub : boundary .d2 L Iᶜ ⊆
      S_surf.biUnion fun z => Finset.univ.biUnion fun j : Fin 2 =>
        ((Slice z j).image fun u => (u, u + (Pi.single j 1 : Sites .d2 L))) ∪
        ((Slice z j).image fun u => (u + (Pi.single j 1 : Sites .d2 L), u)) := by
    intro e he
    obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp he
    obtain ⟨hx_c, hy_cc⟩ := Finset.mem_product.mp hprod
    have hx_not : e.1 ∉ I := Finset.mem_compl.mp hx_c
    have hy_in : e.2 ∈ I := by simpa using hy_cc
    have hadj_symm : (torusGraph 2 L).Adj e.2 e.1 := hadj.symm
    obtain ⟨_, j, hj | hj⟩ := hadj
    · have hz : siteCorner q e.1 ∈ S_surf :=
        hrim e.1 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩))
      have hxc : e.1 ∈ cube q (siteCorner q e.1) := mem_cube_siteCorner hq e.1
      have hpl : e.1 j ∈ planes .d2 I (cube q (siteCorner q e.1)) j :=
        Finset.mem_image.mpr ⟨e.1, Finset.mem_filter.mpr ⟨hxc, by rw [← hj]; tauto⟩, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨siteCorner q e.1, hz, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e.1, Finset.mem_filter.mpr ⟨hxc, hpl⟩,
          Prod.ext rfl hj.symm⟩)⟩⟩
    · have he_rev : (e.2, e.1) ∈ boundary .d2 L I :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy_in, hx_c⟩, hadj_symm⟩
      have hz : siteCorner q e.2 ∈ S_surf :=
        hrim e.2 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(e.2, e.1), he_rev, rfl⟩))
      have hyc : e.2 ∈ cube q (siteCorner q e.2) := mem_cube_siteCorner hq e.2
      have hpl : e.2 j ∈ planes .d2 I (cube q (siteCorner q e.2)) j :=
        Finset.mem_image.mpr ⟨e.2, Finset.mem_filter.mpr ⟨hyc, by rw [← hj]; tauto⟩, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨siteCorner q e.2, hz, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.2, Finset.mem_filter.mpr ⟨hyc, hpl⟩,
          Prod.ext hj.symm rfl⟩)⟩⟩
  have hslice_le : ∀ (z : Sites .d2 L) (j : Fin 2),
      (Slice z j).card ≤ (planes .d2 I (cube q z) j).card * q := fun z j => by
    have hs : Slice z j ⊆ (cube q z).filter fun u : Sites .d2 L =>
        ∃ π₀ ∈ planes .d2 I (cube q z) j,
          ∃ m : ℤ, |m| ≤ ((0 : ℕ) : ℤ) ∧ u j = π₀ + (m : ZMod L) := fun u hu => by
      obtain ⟨huc, hupl⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨huc, u j, hupl, 0, by simp, by simp⟩
    refine (Finset.card_le_card hs).trans ?_
    simpa [Dim.toNat] using thick_plane_slice_card_le (d := .d2) q 0 z j (planes .d2 I (cube q z) j)
  have hnat : (boundary .d2 L Iᶜ).card ≤
      ∑ z ∈ S_surf, ∑ j : Fin 2, 2 * ((planes .d2 I (cube q z) j).card * q) := by
    refine ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans
      (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_))
    calc (((Slice z j).image _) ∪ ((Slice z j).image _)).card
        ≤ (Slice z j).card + (Slice z j).card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
      _ ≤ (planes .d2 I (cube q z) j).card * q + (planes .d2 I (cube q z) j).card * q :=
          Nat.add_le_add (hslice_le z j) (hslice_le z j)
      _ = 2 * ((planes .d2 I (cube q z) j).card * q) := by ring
  calc ((boundary .d2 L Iᶜ).card : ℝ)
      ≤ ∑ z ∈ S_surf, ∑ j : Fin 2, 2 * (((planes .d2 I (cube q z) j).card : ℝ) * (q : ℝ)) := by
        exact_mod_cast hnat
    _ ≤ ∑ _z ∈ S_surf, ∑ _j : Fin 2, 2 * (A * (q : ℝ)) :=
        Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hplanes z hz j) (Nat.cast_nonneg q)) (by norm_num)
    _ = 4 * A * (q : ℝ) * (S_surf.card : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Universal Step 1 constant for `PartDraw .d2 L p l` no-reading exterior exchange. -/
def step1ExConst2D : ℝ := 10000

lemma step1ExConst2D_pos : 0 < step1ExConst2D := by norm_num [step1ExConst2D]

set_option maxHeartbeats 1200000 in
open Classical in
/-- **Deterministic Step 1 exterior exchange bound on a single `PartDraw .d2 L p l`:**
holds for EVERY partition draw `P : PartDraw .d2 L p l` without needing shift averaging! -/
theorem part_exterior_exchange_step1_2d {q p l : ℕ} [NeZero p]
    (hL : IsEvenTorusSize L) (D : Grid .d2 L q) (hp : CellParams L p l)
    {τ A : ℝ} {u : Sites .d2 L → Kind}
    (h2lq : 2 * l ≤ q) (hqL : q ≤ L) (h4lL : 4 * l + 1 < L) (hτ : 0 ≤ τ) (hA : 0 ≤ A)
    (I : Region .d2 L) (S₁ S_surf : Finset (Sites .d2 L))
    (hS₁ : S₁ ⊆ nonVoidCubes .d2 L q u)
    (hcov : Iᶜ ∩ nonVoidZone .d2 L q u ⊆ S₁.biUnion (enlarged .d2 L q))
    (hS_surf : S_surf ⊆ corners .d2 L q)
    (hrim : ∀ x ∈ rim .d2 I ∪ rim .d2 Iᶜ, siteCorner q x ∈ S_surf)
    (hplanes : ∀ z ∈ S_surf, ∀ j, ((planes .d2 I (cube q z) j).card : ℝ) ≤ A)
    (P : PartDraw .d2 L p l) (f : Wave .d2 L) :
    let Z := nonVoidZone .d2 L q u
    (∫ ω, partSpinLabelWeight P (waveToComplex f) ω *
        (exchangeDensity 2 * (((partNoReadRegion τ P Z ω) ∩ Iᶜ).card : ℝ))
      ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) -
      step1ExConst2D * ((τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 * (S₁.card : ℝ) +
        A * (l : ℝ) * (q : ℝ) * (S_surf.card : ℝ)) * nsq f -
      8 * (L : ℝ) * nsq f ≤
    exchangeDensity 2 * (Iᶜ.card : ℝ) * nsq f - singlets .d2 Iᶜ f := by
  intro Z
  let E := Iᶜ
  let φ := waveToComplex f
  let m := allMeasure (Sites .d2 L) (CellIndex .d2 p)
  let a_ex := exchangeDensity 2
  have hl : 1 ≤ l := hp.l_pos
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hq0 : (0 : ℝ) < q := by exact_mod_cast D.positive
  have h2lL : 2 * l < L := by omega
  have ha_pos : 0 < a_ex := Sec1.exchangeDensity_pos .d2
  have ha_le4 : a_ex ≤ 4 := by
    have h1 := exchangeDensity_div_two_mul_le_one 2
    have h2 : (2 * (2 : ℕ) : ℝ) = 4 := by norm_num
    rw [div_le_one (by norm_num : (0 : ℝ) < 2 * (2 : ℕ))] at h1
    linarith
  have ha_div_le : a_ex / (2 * Dim.d2.toReal) ≤ 1 := by
    have := exchangeDensity_div_two_mul_le_one 2
    simpa [Dim.toReal] using this
  let U₁ : Region .d2 L := S₁.biUnion (enlarged .d2 L q)
  have hU₁_sub_Y : U₁ ⊆ Z := fun x hx => by
    rcases Finset.mem_biUnion.mp hx with ⟨c, hc, hxc⟩
    exact Finset.mem_biUnion.mpr ⟨c, hS₁ hc, hxc⟩
  have hEY_card_le : ((E ∩ Z).card : ℝ) ≤ 9 * (q : ℝ) ^ 2 * (S₁.card : ℝ) := by
    have hnat : (E ∩ Z).card ≤ S₁.card * (3 * q) ^ 2 :=
      ((Finset.card_le_card hcov).trans Finset.card_biUnion_le).trans
        ((Finset.sum_le_sum fun c hc => by
          simpa [Dim.toNat] using enlarged_card_le D.positive D.divides (Finset.mem_filter.mp (hS₁ hc)).1).trans
          (by rw [Finset.sum_const, smul_eq_mul]))
    have hr : ((E ∩ Z).card : ℝ) ≤ (S₁.card : ℝ) * (3 * (q : ℝ)) ^ 2 := by exact_mod_cast hnat
    linarith
  have hU₁_bd_le : ((boundary .d2 L U₁).card : ℝ) ≤ 36 * ((l : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 * (S₁.card : ℝ) := by
    have hnat : (boundary .d2 L U₁).card ≤ S₁.card * (36 * q) := by
      refine (boundary_biUnion_card_le_2d S₁ (enlarged .d2 L q)).trans ?_
      refine (Finset.sum_le_sum fun c hc => ?_).trans (by rw [Finset.sum_const, smul_eq_mul])
      have heq : enlarged .d2 L q c = (enlargedCorners .d2 L q 1 c).biUnion (cube q) := by
        simp [enlarged, enlargedCorners]
      rw [heq]
      refine (boundary_biUnion_card_le_2d _ _).trans ?_
      refine (Finset.sum_le_sum fun a _ => cube_boundary_card_le_2d D.positive hqL a).trans ?_
      rw [Finset.sum_const, smul_eq_mul]
      have hec : (enlargedCorners .d2 L q 1 c).card ≤ 9 := by
        simpa [Dim.toNat] using enlargedCorners_card_le D.positive D.divides 1 (Finset.mem_filter.mp (hS₁ hc)).1
      nlinarith
    have hr : ((boundary .d2 L U₁).card : ℝ) ≤ 36 * (q : ℝ) * (S₁.card : ℝ) := by
      have : ((boundary .d2 L U₁).card : ℝ) ≤ (S₁.card : ℝ) * (36 * (q : ℝ)) := by exact_mod_cast hnat
      linarith
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have hql : (q : ℝ) ≤ ((l : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 := by
      have : ((l : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 = (l : ℝ) * (q : ℝ) := by field_simp [hq0.ne']
      rw [this]; exact le_mul_of_one_le_left hq0.le hl1
    nlinarith [Nat.cast_nonneg (α := ℝ) S₁.card]
  have hE_bd_le : ((boundary .d2 L E).card : ℝ) ≤ 4 * A * (l : ℝ) * (q : ℝ) * (S_surf.card : ℝ) := by
    have h1 := surface_boundary_card_le_2d D.positive hA I S_surf hrim hplanes
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    calc ((boundary .d2 L E).card : ℝ)
        ≤ 4 * A * (q : ℝ) * (S_surf.card : ℝ) := h1
      _ ≤ (l : ℝ) * (4 * A * (q : ℝ) * (S_surf.card : ℝ)) := le_mul_of_one_le_left (by positivity) hl1
      _ = 4 * A * (l : ℝ) * (q : ℝ) * (S_surf.card : ℝ) := by ring
  have hEsdiff_bd_le : ((boundary .d2 L (E \ Z)).card : ℝ) ≤
      ((boundary .d2 L E).card : ℝ) + ((boundary .d2 L U₁).card : ℝ) := by
    have hsub : boundary .d2 L (E \ Z) ⊆ boundary .d2 L E ∪ (boundary .d2 L U₁).image Prod.swap := by
      intro e he
      obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp he
      obtain ⟨hx_sd, hy_nsd⟩ := Finset.mem_product.mp hprod
      obtain ⟨hx_E, hx_nY⟩ := Finset.mem_sdiff.mp hx_sd
      have hy_not : e.2 ∉ E \ Z := Finset.mem_compl.mp hy_nsd
      by_cases hy_E : e.2 ∈ E
      · refine Finset.mem_union_right _ ?_
        have hy_Y : e.2 ∈ Z := by_contra fun hn => hy_not (Finset.mem_sdiff.mpr ⟨hy_E, hn⟩)
        have hy_U₁ : e.2 ∈ U₁ := hcov (Finset.mem_inter.mpr ⟨hy_E, hy_Y⟩)
        have hx_nU₁ : e.1 ∉ U₁ := fun h => hx_nY (hU₁_sub_Y h)
        exact Finset.mem_image.mpr ⟨(e.2, e.1),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy_U₁, Finset.mem_compl.mpr hx_nU₁⟩,
            hadj.symm⟩, by cases e; rfl⟩
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx_E, Finset.mem_compl.mpr hy_E⟩, hadj⟩)
    exact_mod_cast ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add_left Finset.card_image_le _)
  let cutZone := (E ∩ Z).filter fun z => ¬(partCell P (partCellOf P z) ⊆ E ∩ Z)
  let goodCells : Finset (CellIndex .d2 p) := Finset.univ.filter fun J => partCell P J ⊆ E ∩ Z
  have hgood_disj : (goodCells : Set (CellIndex .d2 p)).PairwiseDisjoint (partCell P) := fun J₁ _ J₂ _ hne =>
    partCell_pairwiseDisjoint hp h2lL.le P (Finset.mem_univ J₁) (Finset.mem_univ J₂) hne
  have hEY_part : E ∩ Z = cutZone ∪ goodCells.biUnion (partCell P) := by
    ext z
    simp only [cutZone, goodCells, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    constructor
    · intro hz
      by_cases hsub_c : partCell P (partCellOf P z) ⊆ E ∩ Z
      · exact Or.inr ⟨partCellOf P z, hsub_c, mem_partCell_partCellOf hp h2lL.le P z⟩
      · exact Or.inl ⟨hz, hsub_c⟩
    · rintro (⟨hz, _⟩ | ⟨J, hsub_c, hzJ⟩)
      · exact hz
      · exact hsub_c hzJ
  have hcut_disj : Disjoint cutZone (goodCells.biUnion (partCell P)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨J, hJ, hzJ⟩ := Finset.mem_biUnion.mp hz2
    have heq : partCellOf P z = J := (partCellOf_eq_iff hp h2lL.le P z J).mpr hzJ
    exact (Finset.mem_filter.mp hz1).2 (heq ▸ (Finset.mem_filter.mp hJ).2)
  have hE_card_eq : (E.card : ℝ) =
      ((E \ Z).card : ℝ) + (cutZone.card : ℝ) + ∑ J ∈ goodCells, ((partCell P J).card : ℝ) := by
    have h1 : E.card = (E \ Z).card + (E ∩ Z).card := by rw [add_comm, Finset.card_inter_add_card_sdiff]
    have h2 : (E ∩ Z).card = cutZone.card + ∑ J ∈ goodCells, (partCell P J).card := by
      rw [hEY_part, Finset.card_union_of_disjoint hcut_disj, Finset.card_biUnion hgood_disj]
    rw [h1, h2]; push_cast; ring
  have hsum_good_le : ∑ J ∈ goodCells, ((partCell P J).card : ℝ) ≤ ((E ∩ Z).card : ℝ) := by
    have h2 : (E ∩ Z).card = cutZone.card + ∑ J ∈ goodCells, (partCell P J).card := by
      rw [hEY_part, Finset.card_union_of_disjoint hcut_disj, Finset.card_biUnion hgood_disj]
    have hr : ((E ∩ Z).card : ℝ) = (cutZone.card : ℝ) + ∑ J ∈ goodCells, ((partCell P J).card : ℝ) := by
      rw [h2]; push_cast; rfl
    linarith [Nat.cast_nonneg (α := ℝ) cutZone.card]
  -- Deterministic wall-boundary bound: `∑ J ∈ goodCells, |∂(partCell P J)| ≤ (8 / l) * |E ∩ Z|`
  have hgood_bd_sum : ∑ J ∈ goodCells, ((boundary .d2 L (partCell P J)).card : ℝ) ≤
      (8 / (l : ℝ)) * ((E ∩ Z).card : ℝ) := by
    calc ∑ J ∈ goodCells, ((boundary .d2 L (partCell P J)).card : ℝ)
        ≤ ∑ J ∈ goodCells, (8 / (l : ℝ)) * ((partCell P J).card : ℝ) := by
          refine Finset.sum_le_sum fun J _ => ?_
          have hb : ((boundary .d2 L (partCell P J)).card : ℝ) ≤ 8 * (l : ℝ) := by
            exact_mod_cast partCell_boundary_card_le hp h2lL P J
          have hc : (l : ℝ) ^ 2 ≤ ((partCell P J).card : ℝ) := by
            exact_mod_cast partCell_card_ge hp h2lL.le P J
          have h1 : 8 * (l : ℝ) ≤ (8 / (l : ℝ)) * ((partCell P J).card : ℝ) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hl0]; nlinarith
          exact hb.trans h1
      _ = (8 / (l : ℝ)) * ∑ J ∈ goodCells, ((partCell P J).card : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ (8 / (l : ℝ)) * ((E ∩ Z).card : ℝ) := mul_le_mul_of_nonneg_left hsum_good_le (by positivity)
  -- Pointwise bound on `|Ω_ω ∩ E|`
  have hreg_card_le : ∀ ω : CellIndex .d2 p → Label (Sites .d2 L),
      (((partNoReadRegion τ P Z ω ∩ E).card : ℝ)) ≤
        (cutZone.card : ℝ) +
          ∑ J ∈ goodCells,
            if (((ω J).2 ∩ partCell P J).card : ℝ) ≤ τ * ((partCell P J).card : ℝ) then
              ((partCell P J).card : ℝ) else 0 := by
    intro ω
    have hsub_reg : partNoReadRegion τ P Z ω ∩ E ⊆
        cutZone ∪ (goodCells.filter fun J =>
          (((ω J).2 ∩ partCell P J).card : ℝ) ≤ τ * ((partCell P J).card : ℝ)).biUnion (partCell P) := by
      intro x hx
      obtain ⟨hx_om, hx_E⟩ := Finset.mem_inter.mp hx
      obtain ⟨hsubZ, hlow⟩ := (mem_partNoReadRegion_iff hp h2lL.le).mp hx_om
      have hx_Z : x ∈ Z := hsubZ (mem_partCell_partCellOf hp h2lL.le P x)
      have hx_EY : x ∈ E ∩ Z := Finset.mem_inter.mpr ⟨hx_E, hx_Z⟩
      by_cases hg : partCell P (partCellOf P x) ⊆ E ∩ Z
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨partCellOf P x,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, hlow⟩,
          mem_partCell_partCellOf hp h2lL.le P x⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx_EY, hg⟩)
    have hnat : (partNoReadRegion τ P Z ω ∩ E).card ≤
        cutZone.card + ∑ J ∈ goodCells.filter (fun J =>
          (((ω J).2 ∩ partCell P J).card : ℝ) ≤ τ * ((partCell P J).card : ℝ)),
          (partCell P J).card := by
      refine ((Finset.card_le_card hsub_reg).trans (Finset.card_union_le _ _)).trans
        (Nat.add_le_add_left ?_ _)
      rw [Finset.card_biUnion (hgood_disj.subset (Finset.filter_subset _ _))]
    have hr : (((partNoReadRegion τ P Z ω ∩ E).card : ℝ)) ≤
        (cutZone.card : ℝ) + ∑ J ∈ goodCells.filter (fun J =>
          (((ω J).2 ∩ partCell P J).card : ℝ) ≤ τ * ((partCell P J).card : ℝ)),
          ((partCell P J).card : ℝ) := by exact_mod_cast hnat
    rwa [Finset.sum_filter] at hr
  -- Integrate `W_ω * a_ex * |Ω_ω ∩ E|`
  have hint_lhs : Integrable (fun ω => partSpinLabelWeight P φ ω *
      (a_ex * (((partNoReadRegion τ P Z ω ∩ E).card : ℝ)))) m := by
    refine integrable_part_by_region τ P Z
      (fun Ω₀ ω => partSpinLabelWeight P φ ω * (a_ex * (((Ω₀ ∩ E).card : ℝ)))) fun Ω₀ => ?_
    exact (integral_partSpinLabelWeight P φ).1.mul_const _
  have hint_good : ∀ J ∈ goodCells, Integrable (fun ω =>
      a_ex * ((partCell P J).card : ℝ) *
        (if (((ω J).2 ∩ partCell P J).card : ℝ) ≤ τ * ((partCell P J).card : ℝ) then
          partSpinLabelWeight P φ ω else 0)) m := fun J _ =>
    (partCell_exchange_lower hL hp h2lL P J hτ f).1.const_mul _
  have hint_rhs : Integrable (fun ω =>
      a_ex * (cutZone.card : ℝ) * partSpinLabelWeight P φ ω +
      ∑ J ∈ goodCells, a_ex * ((partCell P J).card : ℝ) *
        (if (((ω J).2 ∩ partCell P J).card : ℝ) ≤ τ * ((partCell P J).card : ℝ) then
          partSpinLabelWeight P φ ω else 0)) m :=
    ((integral_partSpinLabelWeight P φ).1.const_mul _).add (integrable_finsetSum goodCells hint_good)
  have hint_mono :
      (∫ ω, partSpinLabelWeight P φ ω * (a_ex * (((partNoReadRegion τ P Z ω ∩ E).card : ℝ))) ∂m) ≤
      a_ex * (cutZone.card : ℝ) * nsq f +
      ∑ J ∈ goodCells, a_ex * ((partCell P J).card : ℝ) *
        (∫ ω, (if (((ω J).2 ∩ partCell P J).card : ℝ) ≤ τ * ((partCell P J).card : ℝ) then
          partSpinLabelWeight P φ ω else 0) ∂m) := by
    refine (integral_mono hint_lhs hint_rhs fun ω => ?_).trans (le_of_eq ?_)
    · have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hreg_card_le ω) ha_pos.le)
        (partSpinLabelWeight_nonneg P φ ω)
      refine h1.trans (le_of_eq ?_)
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun J _ => ?_
        split_ifs <;> ring
    · rw [integral_add ((integral_partSpinLabelWeight P φ).1.const_mul _)
        (integrable_finsetSum goodCells hint_good),
        integral_const_mul, (integral_partSpinLabelWeight P φ).2, nsq_waveToComplex,
        integral_finsetSum goodCells hint_good]
      congr 1
      refine Finset.sum_congr rfl fun J _ => integral_const_mul ..
  -- Apply `partCell_exchange_lower` to every `J ∈ goodCells`
  have hgood_sum_ex :
      ∑ J ∈ goodCells, a_ex * ((partCell P J).card : ℝ) *
        (∫ ω, (if (((ω J).2 ∩ partCell P J).card : ℝ) ≤ τ * ((partCell P J).card : ℝ) then
          partSpinLabelWeight P φ ω else 0) ∂m) ≤
      a_ex * (∑ J ∈ goodCells, ((partCell P J).card : ℝ)) * nsq f -
        (∑ J ∈ goodCells, singlets .d2 (partCell P J) f) +
        (4 * τ * ((E ∩ Z).card : ℝ) + ∑ J ∈ goodCells, ((boundary .d2 L (partCell P J)).card : ℝ)) * nsq f := by
    have hsum := Finset.sum_le_sum fun J (hJ : J ∈ goodCells) =>
      (partCell_exchange_lower hL hp h2lL P J hτ f).2
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
    have hτ_le : 4 * τ * (∑ J ∈ goodCells, ((partCell P J).card : ℝ)) ≤ 4 * τ * ((E ∩ Z).card : ℝ) :=
      mul_le_mul_of_nonneg_left hsum_good_le (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hτ_le (nsq_nonneg f)
    linarith only [hsum, hmul]
  -- 5-way bond decomposition of `singlets .d2 E f`
  have hsing_decomp :
      singlets .d2 E f ≤
        singlets .d2 (E \ Z) f +
          (2 * ((boundary .d2 L U₁).card : ℝ) +
            (1 / 2 : ℝ) * (∑ J ∈ goodCells, ((boundary .d2 L (partCell P J)).card : ℝ)) +
            4 * (cutZone.card : ℝ)) * nsq f +
          ∑ J ∈ goodCells, singlets .d2 (partCell P J) f := by
    let B_sdiff := bonds .d2 L (E \ Z)
    let B_cross := (bonds .d2 L E).filter fun e =>
      (e.1 ∈ E \ Z ∧ e.2 ∈ E ∩ Z) ∨ (e.1 ∈ E ∩ Z ∧ e.2 ∈ E \ Z)
    let B_wall_good := goodCells.biUnion fun J => boundary .d2 L (partCell P J)
    let B_cut := (bonds .d2 L E).filter fun e => e.1 ∈ cutZone ∨ e.2 ∈ cutZone
    have hbonds_cover :
        bonds .d2 L E ⊆ B_sdiff ∪ B_cross ∪ B_wall_good ∪ B_cut ∪
          goodCells.biUnion (fun J => bonds .d2 L (partCell P J)) := by
      intro e he
      obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp he
      obtain ⟨hxE, hyE⟩ := Finset.mem_product.mp hprod
      by_cases hxY : e.1 ∈ Z <;> by_cases hyY : e.2 ∈ Z
      · have hxEY : e.1 ∈ E ∩ Z := Finset.mem_inter.mpr ⟨hxE, hxY⟩
        have hyEY : e.2 ∈ E ∩ Z := Finset.mem_inter.mpr ⟨hyE, hyY⟩
        by_cases hgood1 : partCell P (partCellOf P e.1) ⊆ E ∩ Z
        · by_cases hsame : partCellOf P e.1 = partCellOf P e.2
          · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨partCellOf P e.1,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_partCell_partCellOf hp h2lL.le P e.1,
                hsame ▸ mem_partCell_partCellOf hp h2lL.le P e.2⟩, hadj⟩⟩)
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨partCellOf P e.1,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_partCell_partCellOf hp h2lL.le P e.1,
                  Finset.mem_compl.mpr fun hm => hsame ((partCellOf_eq_iff hp h2lL.le P e.2 _).mpr hm).symm⟩, hadj⟩⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨he, Or.inl (Finset.mem_filter.mpr ⟨hxEY, hgood1⟩)⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,
            Or.inr ⟨Finset.mem_inter.mpr ⟨hxE, hxY⟩, Finset.mem_sdiff.mpr ⟨hyE, hyY⟩⟩⟩))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,
            Or.inl ⟨Finset.mem_sdiff.mpr ⟨hxE, hxY⟩, Finset.mem_inter.mpr ⟨hyE, hyY⟩⟩⟩))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hxE, hxY⟩, Finset.mem_sdiff.mpr ⟨hyE, hyY⟩⟩, hadj⟩))))
    have hCross_card : B_cross.card ≤ 2 * (boundary .d2 L U₁).card := by
      have hsub_cr : B_cross ⊆ boundary .d2 L U₁ ∪ (boundary .d2 L U₁).image Prod.swap := by
        intro e he
        obtain ⟨heB, hcases⟩ := Finset.mem_filter.mp he
        have hadj := (Finset.mem_filter.mp heB).2
        rcases hcases with ⟨hx_sd, hy_EY⟩ | ⟨hx_EY, hy_sd⟩
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(e.2, e.1),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hcov hy_EY,
              Finset.mem_compl.mpr fun h => (Finset.mem_sdiff.mp hx_sd).2 (hU₁_sub_Y h)⟩, hadj.symm⟩,
            by cases e; rfl⟩)
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hcov hx_EY,
              Finset.mem_compl.mpr fun h => (Finset.mem_sdiff.mp hy_sd).2 (hU₁_sub_Y h)⟩, hadj⟩)
      calc B_cross.card ≤ (boundary .d2 L U₁).card + ((boundary .d2 L U₁).image Prod.swap).card :=
            (Finset.card_le_card hsub_cr).trans (Finset.card_union_le _ _)
        _ ≤ (boundary .d2 L U₁).card + (boundary .d2 L U₁).card := Nat.add_le_add_left Finset.card_image_le _
        _ = 2 * (boundary .d2 L U₁).card := (two_mul _).symm
    have hWall_card : B_wall_good.card ≤ ∑ J ∈ goodCells, (boundary .d2 L (partCell P J)).card :=
      Finset.card_biUnion_le
    have hCut_card : B_cut.card ≤ 8 * cutZone.card := by
      let B_c1 := (cutZone ×ˢ Finset.univ).filter fun e : Sites .d2 L × Sites .d2 L => (torusGraph 2 L).Adj e.1 e.2
      have hsub_c : B_cut ⊆ B_c1 ∪ B_c1.image Prod.swap := by
        intro e he
        obtain ⟨heB, hc | hc⟩ := Finset.mem_filter.mp he
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc, Finset.mem_univ _⟩,
            (Finset.mem_filter.mp heB).2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(e.2, e.1),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc, Finset.mem_univ _⟩,
              (Finset.mem_filter.mp heB).2.symm⟩, by cases e; rfl⟩)
      have hc1 : B_c1.card ≤ cutZone.card * 4 := by
        dsimp only [B_c1]; rw [Finset.card_filter, Finset.sum_product]
        calc ∑ x ∈ cutZone, ∑ y : Sites .d2 L, (if (torusGraph 2 L).Adj x y then 1 else 0)
            ≤ ∑ _x ∈ cutZone, 4 := Finset.sum_le_sum fun x _ => by
              have hdeg := torus_degLe 2 L (x : Site 2 L)
              rw [Finset.card_filter] at hdeg
              refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) hdeg
              split_ifs <;> rfl
          _ = cutZone.card * 4 := by rw [Finset.sum_const, smul_eq_mul]
      calc B_cut.card ≤ B_c1.card + (B_c1.image Prod.swap).card :=
            (Finset.card_le_card hsub_c).trans (Finset.card_union_le _ _)
        _ ≤ B_c1.card + B_c1.card := Nat.add_le_add_left Finset.card_image_le _
        _ ≤ 8 * cutZone.card := by omega
    let term : Sites .d2 L × Sites .d2 L → ℝ := fun e => qf (singletMat e.1 e.2) f / 2
    have hterm_nn : ∀ e, 0 ≤ term e := fun e => by
      dsimp only [term]; rw [Crossover.qf_singletMat]; exact div_nonneg (Crossover.sngl_nonneg _ _ _) (by norm_num)
    have hterm_le : ∀ e, term e ≤ (1 / 2 : ℝ) * nsq f := fun e => by
      dsimp only [term]; rw [Crossover.qf_singletMat]; linarith [Crossover.sngl_le_nsq e.1 e.2 f]
    have hsum_u : ∀ (A₁ A₂ : Finset (Sites .d2 L × Sites .d2 L)),
        ∑ e ∈ A₁ ∪ A₂, term e ≤ ∑ e ∈ A₁, term e + ∑ e ∈ A₂, term e := fun A₁ A₂ => by
      have hu := Finset.sum_union_inter (s₁ := A₁) (s₂ := A₂) (f := term)
      have hi : 0 ≤ ∑ e ∈ A₁ ∩ A₂, term e := Finset.sum_nonneg fun e _ => hterm_nn e
      linarith
    have hsum_card : ∀ (S : Finset (Sites .d2 L × Sites .d2 L)),
        ∑ e ∈ S, term e ≤ (1 / 2 : ℝ) * (S.card : ℝ) * nsq f := fun S => by
      calc ∑ e ∈ S, term e ≤ ∑ _e ∈ S, ((1 / 2 : ℝ) * nsq f) := Finset.sum_le_sum fun e _ => hterm_le e
        _ = (1 / 2 : ℝ) * (S.card : ℝ) * nsq f := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hsum_good_s : ∑ e ∈ goodCells.biUnion (fun J => bonds .d2 L (partCell P J)), term e ≤
        ∑ J ∈ goodCells, singlets .d2 (partCell P J) f := by
      have hdisj_b : (goodCells : Set (CellIndex .d2 p)).PairwiseDisjoint
          (fun J => bonds .d2 L (partCell P J)) := fun J₁ h₁ J₂ h₂ hne => by
        change Disjoint _ _; rw [Finset.disjoint_left]; intro e he₁ he₂
        exact Finset.disjoint_left.mp (hgood_disj h₁ h₂ hne)
          (Finset.mem_product.mp (Finset.mem_filter.mp he₁).1).1
          (Finset.mem_product.mp (Finset.mem_filter.mp he₂).1).1
      rw [Finset.sum_biUnion hdisj_b]
      refine le_of_eq (Finset.sum_congr rfl fun J _ => ?_)
      unfold singlets; dsimp only [term]; rw [Finset.sum_div]
    have hsE : singlets .d2 E f = ∑ e ∈ bonds .d2 L E, term e := by
      unfold singlets; dsimp only [term]; rw [Finset.sum_div]
    have hsSD : singlets .d2 (E \ Z) f = ∑ e ∈ B_sdiff, term e := by
      unfold singlets; dsimp only [term]; rw [Finset.sum_div]
    have hcov_sum := Finset.sum_le_sum_of_subset_of_nonneg hbonds_cover fun e _ _ => hterm_nn e
    have h1 := hsum_u (B_sdiff ∪ B_cross ∪ B_wall_good ∪ B_cut) (goodCells.biUnion fun J => bonds .d2 L (partCell P J))
    have h2 := hsum_u (B_sdiff ∪ B_cross ∪ B_wall_good) B_cut
    have h3 := hsum_u (B_sdiff ∪ B_cross) B_wall_good
    have h4 := hsum_u B_sdiff B_cross
    have hCr : (B_cross.card : ℝ) ≤ 2 * ((boundary .d2 L U₁).card : ℝ) := by exact_mod_cast hCross_card
    have hWa : (B_wall_good.card : ℝ) ≤ ∑ J ∈ goodCells, ((boundary .d2 L (partCell P J)).card : ℝ) := by
      exact_mod_cast hWall_card
    have hCu : (B_cut.card : ℝ) ≤ 8 * (cutZone.card : ℝ) := by exact_mod_cast hCut_card
    have hCr' : ∑ e ∈ B_cross, term e ≤ 2 * ((boundary .d2 L U₁).card : ℝ) * nsq f :=
      (hsum_card B_cross).trans (by nlinarith [hCr, nsq_nonneg f, (Nat.cast_nonneg (boundary .d2 L U₁).card : (0 : ℝ) ≤ _)])
    have hWa' : ∑ e ∈ B_wall_good, term e ≤
        (1 / 2 : ℝ) * (∑ J ∈ goodCells, ((boundary .d2 L (partCell P J)).card : ℝ)) * nsq f :=
      (hsum_card B_wall_good).trans (by nlinarith [hWa, nsq_nonneg f])
    have hCu' : ∑ e ∈ B_cut, term e ≤ 4 * (cutZone.card : ℝ) * nsq f :=
      (hsum_card B_cut).trans (by nlinarith [hCu, nsq_nonneg f])
    have hexp : (2 * ((boundary .d2 L U₁).card : ℝ) +
          (1 / 2 : ℝ) * (∑ J ∈ goodCells, ((boundary .d2 L (partCell P J)).card : ℝ)) +
          4 * (cutZone.card : ℝ)) * nsq f =
        2 * ((boundary .d2 L U₁).card : ℝ) * nsq f +
        (1 / 2 : ℝ) * (∑ J ∈ goodCells, ((boundary .d2 L (partCell P J)).card : ℝ)) * nsq f +
        4 * (cutZone.card : ℝ) * nsq f := by ring
    linarith only [hsE, hsSD, hcov_sum, h1, h2, h3, h4, hCr', hWa', hCu', hsum_good_s, hexp]
  -- Bound `singlets .d2 (E \ Z) f` via `singlets_le_nsq`
  have hsdiff_le : singlets .d2 (E \ Z) f ≤
      (a_ex * ((E \ Z).card : ℝ) + ((boundary .d2 L E).card : ℝ) +
        ((boundary .d2 L U₁).card : ℝ) + 8 * (L : ℝ)) * nsq f := by
    have h1 := singlets_le_nsq .d2 (E \ Z) f
    have hd2_r : Dim.d2.toReal = 2 := rfl
    have hd2_n : Dim.d2.toNat - 1 = 1 := rfl
    rw [hd2_r, hd2_n, pow_one] at h1
    have hbd_nn : (0 : ℝ) ≤ ((boundary .d2 L (E \ Z)).card : ℝ) := Nat.cast_nonneg _
    have hcoeff : a_ex * ((E \ Z).card : ℝ) + a_ex / (2 * 2) * ((boundary .d2 L (E \ Z)).card : ℝ) +
        4 * 2 * (L : ℝ) ≤
        a_ex * ((E \ Z).card : ℝ) + ((boundary .d2 L E).card : ℝ) + ((boundary .d2 L U₁).card : ℝ) +
        8 * (L : ℝ) := by
      have ha1 : a_ex / (2 * 2) ≤ 1 := by simpa [Dim.toReal] using ha_div_le
      nlinarith [hEsdiff_bd_le]
    exact h1.trans (mul_le_mul_of_nonneg_right hcoeff (nsq_nonneg f))
  -- Assemble all error bounds
  have hcut_le := part_cutZone_card_le D hp h2lq hqL h4lL hA I S₁ S_surf hS₁ hcov hS_surf hrim hplanes P
  have hcombine :
      (∫ ω, partSpinLabelWeight P φ ω * (a_ex * (((partNoReadRegion τ P Z ω ∩ E).card : ℝ))) ∂m) ≤
      (a_ex * (E.card : ℝ) * nsq f - singlets .d2 E f) +
        (((boundary .d2 L E).card : ℝ) + 3 * ((boundary .d2 L U₁).card : ℝ) +
          (3 / 2 : ℝ) * (∑ J ∈ goodCells, ((boundary .d2 L (partCell P J)).card : ℝ)) +
          4 * (cutZone.card : ℝ) + 4 * τ * ((E ∩ Z).card : ℝ) + 8 * (L : ℝ)) * nsq f := by
    have hvol : a_ex * (E.card : ℝ) * nsq f =
        a_ex * ((E \ Z).card : ℝ) * nsq f + a_ex * (cutZone.card : ℝ) * nsq f +
          a_ex * (∑ J ∈ goodCells, ((partCell P J).card : ℝ)) * nsq f := by
      rw [hE_card_eq]; ring
    linarith only [hint_mono, hgood_sum_ex, hsing_decomp, hsdiff_le, hvol]
  have herr_le :
      ((boundary .d2 L E).card : ℝ) + 3 * ((boundary .d2 L U₁).card : ℝ) +
        (3 / 2 : ℝ) * (∑ J ∈ goodCells, ((boundary .d2 L (partCell P J)).card : ℝ)) +
        4 * (cutZone.card : ℝ) + 4 * τ * ((E ∩ Z).card : ℝ) ≤
      step1ExConst2D * ((τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 * (S₁.card : ℝ) +
        A * (l : ℝ) * (q : ℝ) * (S_surf.card : ℝ)) := by
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) ^ 2 * (S₁.card : ℝ) :=
      mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    have hsf_nn : (0 : ℝ) ≤ A * (l : ℝ) * (q : ℝ) * (S_surf.card : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg hA (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hgood_bd' : (3 / 2 : ℝ) * (∑ J ∈ goodCells, ((boundary .d2 L (partCell P J)).card : ℝ)) ≤
        108 * (1 / (l : ℝ)) * (q : ℝ) ^ 2 * (S₁.card : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hgood_bd_sum (by norm_num : (0 : ℝ) ≤ 3 / 2)
      have h2 := mul_le_mul_of_nonneg_left hEY_card_le
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hl0.le))
      linarith [show (3 / 2 : ℝ) * (8 / (l : ℝ)) * (9 * (q : ℝ) ^ 2 * (S₁.card : ℝ)) =
        108 * (1 / (l : ℝ)) * (q : ℝ) ^ 2 * (S₁.card : ℝ) by ring]
    have hτ_bd : 4 * τ * ((E ∩ Z).card : ℝ) ≤ 36 * τ * (q : ℝ) ^ 2 * (S₁.card : ℝ) := by
      have := mul_le_mul_of_nonneg_left hEY_card_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hτ)
      linarith
    have hcut_bd : 4 * (cutZone.card : ℝ) ≤
        6480 * ((l : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 * (S₁.card : ℝ) +
        360 * A * (l : ℝ) * (q : ℝ) * (S_surf.card : ℝ) := by
      have hinvq : (q : ℝ)⁻¹ * (q : ℝ) = 1 := inv_mul_cancel₀ hq0.ne'
      have h6480 : 6480 * ((l : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 * (S₁.card : ℝ) =
          4 * (1620 * (l : ℝ) * (q : ℝ) * (S₁.card : ℝ)) := by
        rw [div_eq_mul_inv]; linear_combination (6480 * (l : ℝ) * (q : ℝ) * (S₁.card : ℝ)) * hinvq
      have h4 := mul_le_mul_of_nonneg_left hcut_le (by norm_num : (0 : ℝ) ≤ 4)
      linarith only [h4, h6480]
    have hE_bd' : ((boundary .d2 L E).card : ℝ) ≤ 4 * (A * (l : ℝ) * (q : ℝ) * (S_surf.card : ℝ)) := by
      linarith only [hE_bd_le]
    have hU₁_bd' : 3 * ((boundary .d2 L U₁).card : ℝ) ≤ 108 * (((l : ℝ) / (q : ℝ)) * ((q : ℝ) ^ 2 * (S₁.card : ℝ))) := by
      linarith only [hU₁_bd_le]
    have hgood_bd'' : (3 / 2 : ℝ) * (∑ J ∈ goodCells, ((boundary .d2 L (partCell P J)).card : ℝ)) ≤
        108 * ((1 / (l : ℝ)) * ((q : ℝ) ^ 2 * (S₁.card : ℝ))) := by linarith only [hgood_bd']
    have hτ_bd'' : 4 * τ * ((E ∩ Z).card : ℝ) ≤ 36 * (τ * ((q : ℝ) ^ 2 * (S₁.card : ℝ))) := by
      linarith only [hτ_bd]
    have hcut_bd'' : 4 * (cutZone.card : ℝ) ≤
        6480 * (((l : ℝ) / (q : ℝ)) * ((q : ℝ) ^ 2 * (S₁.card : ℝ))) +
        360 * (A * (l : ℝ) * (q : ℝ) * (S_surf.card : ℝ)) := by linarith only [hcut_bd]
    have hnn_τ : 0 ≤ τ * ((q : ℝ) ^ 2 * (S₁.card : ℝ)) := mul_nonneg hτ hq_nn
    have hnn_l : 0 ≤ (1 / (l : ℝ)) * ((q : ℝ) ^ 2 * (S₁.card : ℝ)) :=
      mul_nonneg (div_nonneg zero_le_one hl0.le) hq_nn
    have hnn_q : 0 ≤ ((l : ℝ) / (q : ℝ)) * ((q : ℝ) ^ 2 * (S₁.card : ℝ)) :=
      mul_nonneg (div_nonneg hl0.le hq0.le) hq_nn
    have hstep_exp : step1ExConst2D * ((τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 * (S₁.card : ℝ) +
          A * (l : ℝ) * (q : ℝ) * (S_surf.card : ℝ)) =
        10000 * (τ * ((q : ℝ) ^ 2 * (S₁.card : ℝ))) +
        10000 * ((1 / (l : ℝ)) * ((q : ℝ) ^ 2 * (S₁.card : ℝ))) +
        10000 * (((l : ℝ) / (q : ℝ)) * ((q : ℝ) ^ 2 * (S₁.card : ℝ))) +
        10000 * (A * (l : ℝ) * (q : ℝ) * (S_surf.card : ℝ)) := by
      unfold step1ExConst2D; ring
    linarith only [hE_bd', hU₁_bd', hgood_bd'', hτ_bd'', hcut_bd'', hnn_τ, hnn_l, hnn_q, hsf_nn, hstep_exp]
  have hm := mul_le_mul_of_nonneg_right herr_le (nsq_nonneg f)
  linarith only [hcombine, hm]

/-- **Step 1 exterior exchange bound averaged uniformly over `P : PartDraw .d2 L p l`**. -/
theorem partSingleMean2D_exterior_exchange_step1_2d {q p l : ℕ} [NeZero p]
    (hL : IsEvenTorusSize L) (D : Grid .d2 L q) (hp : CellParams L p l)
    {τ A : ℝ} {u : Sites .d2 L → Kind}
    (h2lq : 2 * l ≤ q) (hqL : q ≤ L) (h4lL : 4 * l + 1 < L) (hτ : 0 ≤ τ) (hA : 0 ≤ A)
    (I : Region .d2 L) (S₁ S_surf : Finset (Sites .d2 L))
    (hS₁ : S₁ ⊆ nonVoidCubes .d2 L q u)
    (hcov : Iᶜ ∩ nonVoidZone .d2 L q u ⊆ S₁.biUnion (enlarged .d2 L q))
    (hS_surf : S_surf ⊆ corners .d2 L q)
    (hrim : ∀ x ∈ rim .d2 I ∪ rim .d2 Iᶜ, siteCorner q x ∈ S_surf)
    (hplanes : ∀ z ∈ S_surf, ∀ j, ((planes .d2 I (cube q z) j).card : ℝ) ≤ A)
    (f : Wave .d2 L) :
    let Z := nonVoidZone .d2 L q u
    partSingleMean2D p l f (fun P ω =>
      exchangeDensity 2 * (((partNoReadRegion τ P Z ω) ∩ Iᶜ).card : ℝ)) -
      step1ExConst2D * ((τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 * (S₁.card : ℝ) +
        A * (l : ℝ) * (q : ℝ) * (S_surf.card : ℝ)) * nsq f -
      8 * (L : ℝ) * nsq f ≤
    exchangeDensity 2 * (Iᶜ.card : ℝ) * nsq f - singlets .d2 Iᶜ f := by
  intro Z
  set err := step1ExConst2D * ((τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 * (S₁.card : ℝ) +
    A * (l : ℝ) * (q : ℝ) * (S_surf.card : ℝ)) * nsq f + 8 * (L : ℝ) * nsq f
  have hmean := (uniformLaw (PartDraw .d2 L p l)).mean_le
    (f := fun P => ∫ ω, partSpinLabelWeight P (waveToComplex f) ω *
      (exchangeDensity 2 * (((partNoReadRegion τ P Z ω) ∩ Iᶜ).card : ℝ))
      ∂allMeasure (Sites .d2 L) (CellIndex .d2 p))
    (g := fun _ => exchangeDensity 2 * (Iᶜ.card : ℝ) * nsq f - singlets .d2 Iᶜ f + err) fun P _ => by
    have hP := part_exterior_exchange_step1_2d hL D hp h2lq hqL h4lL hτ hA I S₁ S_surf
      hS₁ hcov hS_surf hrim hplanes P f
    dsimp only [err] at hP ⊢
    linarith only [hP]
  rw [(uniformLaw (PartDraw .d2 L p l)).mean_const] at hmean
  have hmean' : partSingleMean2D p l f (fun P ω =>
        exchangeDensity 2 * (((partNoReadRegion τ P Z ω) ∩ Iᶜ).card : ℝ)) ≤
      exchangeDensity 2 * (Iᶜ.card : ℝ) * nsq f - singlets .d2 Iᶜ f + err := hmean
  dsimp only [err] at hmean'
  linarith only [hmean']

/-- **Step 1 exterior exchange bound for the 50/50 two-size no-reading mixture `noReadLabelMean2D`**,
divided by `R²` (`vol .d2 R`). -/
theorem noRead_exterior_exchange_step1_2d {q p p₁ l l₁ : ℕ} [NeZero p] [NeZero p₁]
    (hL : IsEvenTorusSize L) (D : Grid .d2 L q)
    (hp : CellParams L p l) (hp₁ : CellParams L p₁ l₁)
    {τ A R : ℝ} {u : Sites .d2 L → Kind}
    (h2lq : 2 * l ≤ q) (h2l₁q : 2 * l₁ ≤ q) (hqL : q ≤ L)
    (h4lL : 4 * l + 1 < L) (h4l₁L : 4 * l₁ + 1 < L)
    (hτ : 0 ≤ τ) (hA : 0 ≤ A) (hR : 0 < R)
    (I : Region .d2 L) (S₁ S_surf : Finset (Sites .d2 L))
    (hS₁ : S₁ ⊆ nonVoidCubes .d2 L q u)
    (hcov : Iᶜ ∩ nonVoidZone .d2 L q u ⊆ S₁.biUnion (enlarged .d2 L q))
    (hS_surf : S_surf ⊆ corners .d2 L q)
    (hrim : ∀ x ∈ rim .d2 I ∪ rim .d2 Iᶜ, siteCorner q x ∈ S_surf)
    (hplanes : ∀ z ∈ S_surf, ∀ j, ((planes .d2 I (cube q z) j).card : ℝ) ≤ A)
    (f : Wave .d2 L) :
    let Z := nonVoidZone .d2 L q u
    let s₁ := (q : ℝ) / R
    noReadLabelMean2D p p₁ l l₁ f (fun o =>
      exchangeDensity 2 * (((outcomeRegion τ Z o) ∩ Iᶜ).card : ℝ) / R ^ 2) -
      step1ExConst2D *
        ((τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) *
          s₁ ^ 2 * (S₁.card : ℝ) +
          A * (((l : ℝ) + (l₁ : ℝ)) / R) * s₁ * (S_surf.card : ℝ)) * nsq f -
      (8 * (L : ℝ) / R ^ 2) * nsq f ≤
    exchangeDensity 2 * (Iᶜ.card : ℝ) / R ^ 2 * nsq f - singlets .d2 Iᶜ f / R ^ 2 := by
  intro Z s₁
  have h1 := partSingleMean2D_exterior_exchange_step1_2d hL D hp h2lq hqL h4lL hτ hA
    I S₁ S_surf hS₁ hcov hS_surf hrim hplanes f
  have h2 := partSingleMean2D_exterior_exchange_step1_2d hL D hp₁ h2l₁q hqL h4l₁L hτ hA
    I S₁ S_surf hS₁ hcov hS_surf hrim hplanes f
  have hscale : ∀ (p' l' : ℕ) [NeZero p'],
      partSingleMean2D p' l' f (fun P ω =>
        exchangeDensity 2 * (((partNoReadRegion τ P Z ω) ∩ Iᶜ).card : ℝ) / R ^ 2) =
      partSingleMean2D p' l' f (fun P ω =>
        exchangeDensity 2 * (((partNoReadRegion τ P Z ω) ∩ Iᶜ).card : ℝ)) / R ^ 2 := by
    intro p' l' _
    unfold partSingleMean2D Law.mean
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun P _ => ?_
    have heq : (fun ω => partSpinLabelWeight P (waveToComplex f) ω *
        (exchangeDensity 2 * (((partNoReadRegion τ P Z ω) ∩ Iᶜ).card : ℝ) / R ^ 2)) =
        fun ω => (1 / R ^ 2) * (partSpinLabelWeight P (waveToComplex f) ω *
          (exchangeDensity 2 * (((partNoReadRegion τ P Z ω) ∩ Iᶜ).card : ℝ))) := by
      funext ω; ring
    dsimp only
    rw [heq, integral_const_mul]; ring
  unfold noReadLabelMean2D outcomeRegion
  rw [hscale p l, hscale p₁ l₁]
  have h1d := div_le_div_of_nonneg_right h1 (sq_nonneg R)
  have h2d := div_le_div_of_nonneg_right h2 (sq_nonneg R)
  have havg : (1 / 2 : ℝ) * (partSingleMean2D p l f (fun P ω =>
        exchangeDensity 2 * (((partNoReadRegion τ P Z ω) ∩ Iᶜ).card : ℝ)) / R ^ 2) +
      (1 / 2 : ℝ) * (partSingleMean2D p₁ l₁ f (fun P ω =>
        exchangeDensity 2 * (((partNoReadRegion τ P Z ω) ∩ Iᶜ).card : ℝ)) / R ^ 2) -
      step1ExConst2D *
        ((τ + (1 / 2 : ℝ) * (1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ))) *
          s₁ ^ 2 * (S₁.card : ℝ) +
          (1 / 2 : ℝ) * A * (((l : ℝ) + (l₁ : ℝ)) / R) * s₁ * (S_surf.card : ℝ)) * nsq f -
      (8 * (L : ℝ) / R ^ 2) * nsq f ≤
      exchangeDensity 2 * (Iᶜ.card : ℝ) / R ^ 2 * nsq f - singlets .d2 Iᶜ f / R ^ 2 := by
    have hR2 : R ^ 2 ≠ 0 := by positivity
    have hrew1 : ((q : ℝ) ^ 2 * (S₁.card : ℝ)) / R ^ 2 = s₁ ^ 2 * (S₁.card : ℝ) := by
      dsimp only [s₁]; field_simp [hR.ne']
    have hrew2 : ∀ r : ℝ, (A * r * (q : ℝ) * (S_surf.card : ℝ)) / R ^ 2 =
        A * (r / R) * s₁ * (S_surf.card : ℝ) := fun r => by
      dsimp only [s₁]; field_simp [hR.ne']
    have h1' : partSingleMean2D p l f (fun P ω =>
          exchangeDensity 2 * (((partNoReadRegion τ P Z ω) ∩ Iᶜ).card : ℝ)) / R ^ 2 -
        step1ExConst2D * ((τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * s₁ ^ 2 * (S₁.card : ℝ) +
          A * ((l : ℝ) / R) * s₁ * (S_surf.card : ℝ)) * nsq f - (8 * (L : ℝ) / R ^ 2) * nsq f ≤
        exchangeDensity 2 * (Iᶜ.card : ℝ) / R ^ 2 * nsq f - singlets .d2 Iᶜ f / R ^ 2 := by
      have ha : (step1ExConst2D * ((τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 * (S₁.card : ℝ) +
          A * (l : ℝ) * (q : ℝ) * (S_surf.card : ℝ)) * nsq f) / R ^ 2 =
          step1ExConst2D * ((τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * s₁ ^ 2 * (S₁.card : ℝ) +
          A * ((l : ℝ) / R) * s₁ * (S_surf.card : ℝ)) * nsq f := by
        dsimp only [s₁]; field_simp [hR.ne']
      have hb : (8 * (L : ℝ) * nsq f) / R ^ 2 = (8 * (L : ℝ) / R ^ 2) * nsq f := by ring
      have hc : (exchangeDensity 2 * (Iᶜ.card : ℝ) * nsq f) / R ^ 2 =
          exchangeDensity 2 * (Iᶜ.card : ℝ) / R ^ 2 * nsq f := by ring
      rw [sub_div, sub_div, sub_div, ha, hb, hc] at h1d
      exact h1d
    have h2' : partSingleMean2D p₁ l₁ f (fun P ω =>
          exchangeDensity 2 * (((partNoReadRegion τ P Z ω) ∩ Iᶜ).card : ℝ)) / R ^ 2 -
        step1ExConst2D * ((τ + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) * s₁ ^ 2 * (S₁.card : ℝ) +
          A * ((l₁ : ℝ) / R) * s₁ * (S_surf.card : ℝ)) * nsq f - (8 * (L : ℝ) / R ^ 2) * nsq f ≤
        exchangeDensity 2 * (Iᶜ.card : ℝ) / R ^ 2 * nsq f - singlets .d2 Iᶜ f / R ^ 2 := by
      have ha : (step1ExConst2D * ((τ + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 * (S₁.card : ℝ) +
          A * (l₁ : ℝ) * (q : ℝ) * (S_surf.card : ℝ)) * nsq f) / R ^ 2 =
          step1ExConst2D * ((τ + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) * s₁ ^ 2 * (S₁.card : ℝ) +
          A * ((l₁ : ℝ) / R) * s₁ * (S_surf.card : ℝ)) * nsq f := by
        dsimp only [s₁]; field_simp [hR.ne']
      have hb : (8 * (L : ℝ) * nsq f) / R ^ 2 = (8 * (L : ℝ) / R ^ 2) * nsq f := by ring
      have hc : (exchangeDensity 2 * (Iᶜ.card : ℝ) * nsq f) / R ^ 2 =
          exchangeDensity 2 * (Iᶜ.card : ℝ) / R ^ 2 * nsq f := by ring
      rw [sub_div, sub_div, sub_div, ha, hb, hc] at h2d
      exact h2d
    have halg : (1 / 2 : ℝ) * (step1ExConst2D * ((τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * s₁ ^ 2 * (S₁.card : ℝ) +
          A * ((l : ℝ) / R) * s₁ * (S_surf.card : ℝ)) * nsq f) +
        (1 / 2 : ℝ) * (step1ExConst2D * ((τ + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) * s₁ ^ 2 * (S₁.card : ℝ) +
          A * ((l₁ : ℝ) / R) * s₁ * (S_surf.card : ℝ)) * nsq f) =
        step1ExConst2D *
          ((τ + (1 / 2 : ℝ) * (1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ))) *
            s₁ ^ 2 * (S₁.card : ℝ) +
            (1 / 2 : ℝ) * A * (((l : ℝ) + (l₁ : ℝ)) / R) * s₁ * (S_surf.card : ℝ)) * nsq f := by ring
    linarith only [h1', h2', halg]
  have hmon :
      step1ExConst2D *
        ((τ + (1 / 2 : ℝ) * (1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ))) *
          s₁ ^ 2 * (S₁.card : ℝ) +
          (1 / 2 : ℝ) * A * (((l : ℝ) + (l₁ : ℝ)) / R) * s₁ * (S_surf.card : ℝ)) * nsq f ≤
      step1ExConst2D *
        ((τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) *
          s₁ ^ 2 * (S₁.card : ℝ) +
          A * (((l : ℝ) + (l₁ : ℝ)) / R) * s₁ * (S_surf.card : ℝ)) * nsq f := by
    have hnn1 : 0 ≤ (1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) *
        (s₁ ^ 2 * (S₁.card : ℝ)) := by positivity
    have hnn2 : 0 ≤ A * (((l : ℝ) + (l₁ : ℝ)) / R) * s₁ * (S_surf.card : ℝ) := by positivity
    have hinner :
        (τ + (1 / 2 : ℝ) * (1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ))) *
          s₁ ^ 2 * (S₁.card : ℝ) +
          (1 / 2 : ℝ) * A * (((l : ℝ) + (l₁ : ℝ)) / R) * s₁ * (S_surf.card : ℝ) ≤
        (τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) *
          s₁ ^ 2 * (S₁.card : ℝ) +
          A * (((l : ℝ) + (l₁ : ℝ)) / R) * s₁ * (S_surf.card : ℝ) := by
      have heq1 : (τ + (1 / 2 : ℝ) * (1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ))) *
            s₁ ^ 2 * (S₁.card : ℝ) =
          τ * (s₁ ^ 2 * (S₁.card : ℝ)) +
            (1 / 2 : ℝ) * ((1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) *
              (s₁ ^ 2 * (S₁.card : ℝ))) := by ring
      have heq2 : (τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) *
            s₁ ^ 2 * (S₁.card : ℝ) =
          τ * (s₁ ^ 2 * (S₁.card : ℝ)) +
            (1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) *
              (s₁ ^ 2 * (S₁.card : ℝ)) := by ring
      linarith only [heq1, heq2, hnn1, hnn2]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinner step1ExConst2D_pos.le) (nsq_nonneg f)
  linarith only [havg, hmon]

end Step1PartDrawExchange2D

end SquareTJ.ReductionStep1_2D

