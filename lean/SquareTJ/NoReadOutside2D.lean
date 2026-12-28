-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.NoRead
public import SquareTJ.OutsideCut2D
public import WeakExchange.OutsideCells
public import WeakExchange.RegionExchange
public import HubbardDoping.Main.Loops
import all HubbardDoping.Spin.OneCell
import Mathlib

/-!
# 2D No-Reading Spin-Label Truncation & Exchange Bounds (`SquareTJ.NoReadOutside2D`)

Formalizes the paper, Section 2.2 (`sec:noread`) and Section 7.1 (`eq:Omega`, `eq:outside2`)
on `TJConf (Sites .d2 L)` without any `N_read` spectral reading:
1. `qbar_scalePair_truncPair_le_rawPair_2d`: 2D truncation inequality for `Pair.qbar` on `Ω`
   with constant `8 = 4 * 2`, exploiting that `Pair.line` in `.d2` tests `p.χ` before spatial
   truncation so `p₁.bondForm = p₀.bondForm` identically.
2. `noReadCells` / `noReadRegion`: the no-reading low-flip region
   `Ω_ω = ⋃ {D = fullCell l v i ⊆ Y_zone | |B_i| ≤ τ₀ |D|}` (polymorphic in `d : Dim`).
3. `noRead_hi_flip_integral_le`: lifts `NoRead.lemma_2_2_b` to `allMeasure (Sites .d2 L) (Sites .d2 L)`
   via `HubbardDoping.Body.integral_one_cell` and `oneCell_integral_card_filter`.
4. `noRead_lo_flip_integral_eq` and `noRead_lo_sector_singlets_le`: lifts `NoRead.lemma_2_2_a_torus`
   to the low-flip subspace `P_lo Ψ` (`∑_{ν ≤ τ₀ |D|} spinProj A (|A| - 2ν)`), proving that
   on `P_lo Ψ` the nearest-neighbor singlet sum inside `A = D \ X` is at most `4 τ₀ |D| ‖P_lo Ψ‖²`.
5. `noRead_outside_unweighted_le_2d`: the paper Eq. `(7.4)` without reading (`N_read` absent),
   combining `noRead_hi_flip_integral_le` with `HubbardDoping.singletIn_offsets_le 2`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.NoReadOutside2D

open WeakExchange WeakExchange.Outside SquareTJ.NoRead
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open scoped Matrix ComplexOrder BigOperators ComplexConjugate

/-! ### Part 1: Exact 2D `Pair.qbar` truncation (`rawPair` → `truncPair`) -/

section Truncation2D

variable {L l : ℕ} [NeZero L]

private lemma sq2_add_young_2d {δ' : ℝ} (hδ' : 0 < δ') (u r : Spinor) :
    HubbardTexture.sq2 (u + r) ≤ (1 + δ') * HubbardTexture.sq2 u + (1 + 1 / δ') * HubbardTexture.sq2 r := by
  have hcoord : ∀ j : Fin 2,
      ‖u j + r j‖ ^ 2 ≤ (1 + δ') * ‖u j‖ ^ 2 + (1 + 1 / δ') * ‖r j‖ ^ 2 := by
    intro j
    have htri : ‖u j + r j‖ ≤ ‖u j‖ + ‖r j‖ := norm_add_le _ _
    have hsq : ‖u j + r j‖ ^ 2 ≤ (‖u j‖ + ‖r j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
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

private lemma sq2_sub_le_two_2d (a b : Spinor) :
    HubbardTexture.sq2 (a - b) ≤ 2 * HubbardTexture.sq2 a + 2 * HubbardTexture.sq2 b := by
  have h := sq2_add_young_2d (δ' := 1) zero_lt_one a (-b)
  have hneg : HubbardTexture.sq2 (-b) = HubbardTexture.sq2 b := by simp [HubbardTexture.sq2]
  simpa only [sub_eq_add_neg, hneg, div_one, show (1 : ℝ) + 1 = 2 by norm_num] using h

/-- **2D Step 3c (`Pair.qbar` truncation from `rawPair` to `truncPair` on `(ℤ / Lℤ)²`):**
In 2D (`d = .d2`), `Pair.line` tests the spin lines `p.χ` before spatial truncation, so
`truncPair` and `rawPair` share the exact same `bondForm` at every pair `(x, y)`.
Consequently, for every `δ' > 0`, `Ω`, `ϕ : Sites .d2 L → [0, 1]`, and `ω`:
`(scalePair (truncPair .d2 L l v Ω φ ω) ϕ hϕ).qbar W R univ ≤
  (1 + δ') * (scalePair (rawPair .d2 L l v φ ω) ϕ hϕ).qbar W R univ +
  8 * (1 + 1 / δ') * (R / W.s)² * (scalePair (rawPair .d2 L l v φ ω) ϕ hϕ).localTrace Ωᶜ`. -/
theorem qbar_scalePair_truncPair_le_rawPair_2d (W : Window) (R : ℝ) {δ' : ℝ} (hδ' : 0 < δ')
    (v : Sites .d2 L) (Ω : Region .d2 L)
    (φ : TJConf (Sites .d2 L) → ℂ) (ω : Sites .d2 L → Label (Sites .d2 L))
    (ϕ : Sites .d2 L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1) :
    (scalePair (truncPair .d2 L l v Ω φ ω) ϕ hϕ).qbar W R Finset.univ ≤
      (1 + δ') * (scalePair (rawPair .d2 L l v φ ω) ϕ hϕ).qbar W R Finset.univ +
        8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 *
          (scalePair (rawPair .d2 L l v φ ω) ϕ hϕ).localTrace Ωᶜ := by
  let p₀ := scalePair (rawPair .d2 L l v φ ω) ϕ hϕ
  let p₁ := scalePair (truncPair .d2 L l v Ω φ ω) ϕ hϕ
  have hF : ∀ (z : Sites .d2 L) (j : Fin 2) (k : Orb .d2 L),
      p₁.F (z, j) k = if z ∈ Ω then p₀.F (z, j) k else 0 := by
    intro z j k
    dsimp only [p₁, p₀]
    rw [scalePair_F_apply, scalePair_F_apply]
    unfold truncPair Pair.truncate Pair.multiplier regionInd
    simp only [Matrix.diagonal_mul]
    by_cases hz : z ∈ Ω <;> simp [hz]
  have hline_eq : ∀ z : Sites .d2 L, p₁.line z = p₀.line z := by
    intro z
    simp [p₁, p₀, Pair.line, scalePair, truncPair, Pair.truncate, rawPair]
  have hbf_eq : ∀ (x y : Sites .d2 L) (u : Spinor),
      p₁.bondForm W x y u = p₀.bondForm W x y u := by
    intro x y u
    unfold Pair.bondForm
    rw [hline_eq x, hline_eq y]
  have hbf_young : ∀ (x y : Sites .d2 L) (u r : Spinor),
      p₀.bondForm W x y (u + r) ≤
        (1 + δ') * p₀.bondForm W x y u + (1 + 1 / δ') * HubbardTexture.sq2 r := by
    intro x y u r
    unfold Pair.bondForm
    by_cases hcond : W.δ ^ 2 < HubbardPlane.projDist (p₀.line x) (p₀.line y)
    · simp only [true_and, ite_eq_left hcond]
      exact sq2_add_young_2d hδ' u r
    · simp only [true_and, ite_eq_right hcond]
      have hy0 := sq2_add_young_2d hδ' u r
      have hyx : HubbardTexture.sq2 (p₀.line x *ᵥ (u + r)) ≤
          (1 + δ') * HubbardTexture.sq2 (p₀.line x *ᵥ u) +
          (1 + 1 / δ') * HubbardTexture.sq2 (p₀.line x *ᵥ r) := by
        rw [Matrix.mulVec_add]; exact sq2_add_young_2d hδ' _ _
      have hyy : HubbardTexture.sq2 (p₀.line y *ᵥ (u + r)) ≤
          (1 + δ') * HubbardTexture.sq2 (p₀.line y *ᵥ u) +
          (1 + 1 / δ') * HubbardTexture.sq2 (p₀.line y *ᵥ r) := by
        rw [Matrix.mulVec_add]; exact sq2_add_young_2d hδ' _ _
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
      exact hstep1.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hbd_r (by positivity)))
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
      by_cases hx : x ∈ Ω <;> by_cases hy : x + S ∈ Ω
      · simp [hx, hy]
      · simp [hx, hy]; ring
      · simp [hx, hy]
      · simp [hx, hy]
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
              (mul_le_mul_of_nonneg_left (sq2_sub_le_two_2d _ _) (by positivity)))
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

end Truncation2D

/-! ### Part 2: Polymorphic no-reading low-flip region `Ω_ω` (the paper, Eq. `(2.3)`) -/

section NoReadRegion

variable {d : Dim} {L l : ℕ} [NeZero L]

/-- Read cells `D ⊆ Y_zone` whose spin label `ω i` has at most `τ₀ |D|` flipped spins. -/
def noReadCells (d : Dim) (L l : ℕ) [NeZero L] (τ₀ : ℝ)
    (v : Sites d L) (Y_zone : Region d L) (ω : Sites d L → Label (Sites d L)) :
    Finset (Sites d L) :=
  Finset.univ.filter fun i =>
    isReadCell d L l v Y_zone i ∧ ((ω i).2.card : ℝ) ≤ τ₀ * ((fullCell l v i).card : ℝ)

/-- Equation `(2.3)` (`eq:Omega`): union of read cells `D ⊆ Y_zone` with `|B_D| ≤ τ₀ |D|`. -/
def noReadRegion (d : Dim) (L l : ℕ) [NeZero L] (τ₀ : ℝ)
    (v : Sites d L) (Y_zone : Region d L) (ω : Sites d L → Label (Sites d L)) :
    Region d L :=
  (noReadCells d L l τ₀ v Y_zone ω).biUnion (fullCell l v)

lemma noReadRegion_subset (τ₀ : ℝ) (v : Sites d L) (Y_zone : Region d L)
    (ω : Sites d L → Label (Sites d L)) :
    noReadRegion d L l τ₀ v Y_zone ω ⊆ Y_zone := by
  intro x hx
  rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
  exact (Finset.mem_filter.mp hi).2.1.2 hxi

lemma mem_noReadRegion_iff {τ₀ : ℝ} {v : Sites d L} {Y_zone : Region d L}
    {ω : Sites d L → Label (Sites d L)} {x : Sites d L} :
    x ∈ noReadRegion d L l τ₀ v Y_zone ω ↔
      isReadCell d L l v Y_zone (cellIdx l v x) ∧
        ((ω (cellIdx l v x)).2.card : ℝ) ≤ τ₀ * ((fullCell l v (cellIdx l v x)).card : ℝ) := by
  rw [noReadRegion, Finset.mem_biUnion]
  constructor
  · rintro ⟨i, hi, hxi⟩
    have heq : cellIdx l v x = i := (Finset.mem_filter.mp hxi).2
    rw [heq]
    exact (Finset.mem_filter.mp hi).2
  · intro h
    exact ⟨cellIdx l v x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

end NoReadRegion

/-! ### Part 3: Lifting Lemma 2.2(a) & 2.2(b) to `allMeasure` on `Sites .d2 L` -/

section NoReadMeasure2D

variable {L l : ℕ} [NeZero L]

private lemma cellSites_subset_fullCell {d : Dim} {L l : ℕ} [NeZero L]
    (v : Sites d L) (X : Finset (Sites d L)) (i : Sites d L) :
    cellSites (cellIdx l v) X i ⊆ fullCell l v i := by
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.1⟩

private lemma dot_mulVec_left_loc {V : Type*} [Fintype V] [DecidableEq V]
    (M : Op V) (u w : Cfg V → ℂ) :
    star (M *ᵥ u) ⬝ᵥ w = star u ⬝ᵥ (Mᴴ *ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by ring

private lemma quad_add_loc {V : Type*} [Fintype V] [DecidableEq V]
    (A B : Op V) (Ψ : Cfg V → ℂ) :
    quad (A + B) Ψ = quad A Ψ + quad B Ψ := by
  unfold quad
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]

private lemma quad_sum_loc {V ι : Type*} [Fintype V] [DecidableEq V]
    (s : Finset ι) (A : ι → Op V) (Ψ : Cfg V → ℂ) :
    quad (∑ i ∈ s, A i) Ψ = ∑ i ∈ s, quad (A i) Ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quad]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, quad_add_loc, ih]

private lemma star_dot_self_eq_sqn {V : Type*} [Fintype V] [DecidableEq V] (u : Cfg V → ℂ) :
    (star u ⬝ᵥ u).re = sqn u := by
  unfold sqn dotProduct
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma quad_proj_sqn_loc {V : Type*} [Fintype V] [DecidableEq V]
    {P : Op V} (hH : Pᴴ = P) (hI : P * P = P) (Ψ : Cfg V → ℂ) :
    quad P Ψ = sqn (P *ᵥ Ψ) := by
  unfold quad
  have h1 : star (P *ᵥ Ψ) ⬝ᵥ (P *ᵥ Ψ) = star Ψ ⬝ᵥ (P *ᵥ Ψ) := by
    rw [dot_mulVec_left_loc, hH, Matrix.mulVec_mulVec, hI]
  rw [← h1, star_dot_self_eq_sqn]

private lemma quad_proj_nonneg_loc {V : Type*} [Fintype V] [DecidableEq V]
    {P : Op V} (hH : Pᴴ = P) (hI : P * P = P) (Ψ : Cfg V → ℂ) :
    0 ≤ quad P Ψ := by
  rw [quad_proj_sqn_loc hH hI]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Lifted Lemma 2.2(b) on `allMeasure`:**
For any cell `D = fullCell l v i`, `τ₀ > 0`, hole set `X`, and `Ψ` (`Dummy X Ψ`),
the `allMeasure` integral of `‖ampl (cellIdx l v) X ω Ψ‖²` over high-flip labels
`|B_i| > τ₀ |D|` is bounded by `(τ₀² |D|²)⁻¹ ∑_{p ≠ q ∈ D \ X} pairE p q Ψ`. -/
theorem noRead_hi_flip_integral_le (v : Sites .d2 L) (X : Finset (Sites .d2 L))
    (Ψ : Cfg (Sites .d2 L) → ℂ) (hΨ : Dummy X Ψ) (i : Sites .d2 L) {τ₀ : ℝ} (hτ : 0 < τ₀) :
    Integrable (fun ω : Sites .d2 L → Label (Sites .d2 L) =>
      if τ₀ * ((fullCell l v i).card : ℝ) < ((ω i).2.card : ℝ) then
        ‖ampl (cellIdx l v) X ω Ψ‖ ^ 2 else 0)
      (allMeasure (Sites .d2 L) (Sites .d2 L)) ∧
    (∫ ω, (if τ₀ * ((fullCell l v i).card : ℝ) < ((ω i).2.card : ℝ) then
        ‖ampl (cellIdx l v) X ω Ψ‖ ^ 2 else 0)
      ∂allMeasure (Sites .d2 L) (Sites .d2 L)) ≤
      (1 / (τ₀ ^ 2 * ((fullCell l v i).card : ℝ) ^ 2)) *
        ∑ p ∈ cellSites (cellIdx l v) X i,
          ∑ q ∈ (cellSites (cellIdx l v) X i).erase p, pairE p q Ψ := by
  classical
  let φ : Label (Sites .d2 L) → Prop :=
    fun p => τ₀ * ((fullCell l v i).card : ℝ) < (p.2.card : ℝ)
  have hmeas : MeasurableSet {p : Label (Sites .d2 L) | φ p} :=
    measurable_snd (show MeasurableSet {B : Finset (Sites .d2 L) |
      τ₀ * ((fullCell l v i).card : ℝ) < (B.card : ℝ)} from by trivial)
  obtain ⟨hint, heq⟩ := integral_one_cell (cellIdx l v) X Ψ hΨ i φ hmeas
  refine ⟨hint, ?_⟩
  rw [heq]
  set A := cellSites (cellIdx l v) X i
  set D := fullCell l v i
  have hcard := oneCell_integral_card_filter A Ψ (fun ν : ℕ => τ₀ * (D.card : ℝ) < (ν : ℝ))
  have hle := lemma_2_2_b D A (cellSites_subset_fullCell v X i) hτ Ψ
  have hsum_eq :
      (∑ ν ∈ Finset.range (A.card / 2 + 1),
        if τ₀ * (D.card : ℝ) < (ν : ℝ) then quad (spinProj A (A.card - 2 * ν)) Ψ else 0) =
      quad (∑ ν ∈ (Finset.range (A.card / 2 + 1)).filter
        (fun ν : ℕ => τ₀ * (D.card : ℝ) < (ν : ℝ)), spinProj A (A.card - 2 * ν)) Ψ := by
    rw [quad_sum_loc, Finset.sum_filter]
  rw [hcard, hsum_eq]
  refine hle.trans (le_of_eq ?_)
  ring

/-- Exact `allMeasure` integral over low-flip labels `|B_i| ≤ τ₀ |D|`:
equals `∑_{ν ≤ τ₀ |D|} quad (spinProj (D \ X) (|D \ X| - 2ν)) Ψ`. -/
theorem noRead_lo_flip_integral_eq (v : Sites .d2 L) (X : Finset (Sites .d2 L))
    (Ψ : Cfg (Sites .d2 L) → ℂ) (hΨ : Dummy X Ψ) (i : Sites .d2 L) (τ₀ : ℝ) :
    Integrable (fun ω : Sites .d2 L → Label (Sites .d2 L) =>
      if ((ω i).2.card : ℝ) ≤ τ₀ * ((fullCell l v i).card : ℝ) then
        ‖ampl (cellIdx l v) X ω Ψ‖ ^ 2 else 0)
      (allMeasure (Sites .d2 L) (Sites .d2 L)) ∧
    (∫ ω, (if ((ω i).2.card : ℝ) ≤ τ₀ * ((fullCell l v i).card : ℝ) then
        ‖ampl (cellIdx l v) X ω Ψ‖ ^ 2 else 0)
      ∂allMeasure (Sites .d2 L) (Sites .d2 L)) =
      ∑ ν ∈ (Finset.range ((cellSites (cellIdx l v) X i).card / 2 + 1)).filter
        (fun ν : ℕ => (ν : ℝ) ≤ τ₀ * ((fullCell l v i).card : ℝ)),
        quad (spinProj (cellSites (cellIdx l v) X i)
          ((cellSites (cellIdx l v) X i).card - 2 * ν)) Ψ := by
  classical
  let φ : Label (Sites .d2 L) → Prop :=
    fun p => (p.2.card : ℝ) ≤ τ₀ * ((fullCell l v i).card : ℝ)
  have hmeas : MeasurableSet {p : Label (Sites .d2 L) | φ p} :=
    measurable_snd (show MeasurableSet {B : Finset (Sites .d2 L) |
      (B.card : ℝ) ≤ τ₀ * ((fullCell l v i).card : ℝ)} from by trivial)
  obtain ⟨hint, heq⟩ := integral_one_cell (cellIdx l v) X Ψ hΨ i φ hmeas
  refine ⟨hint, ?_⟩
  rw [heq, oneCell_integral_card_filter (cellSites (cellIdx l v) X i) Ψ
    (fun ν : ℕ => (ν : ℝ) ≤ τ₀ * ((fullCell l v i).card : ℝ)), Finset.sum_filter]

/-- **Lifted Lemma 2.2(a) on the low-flip sector `P_lo Ψ` (`IsEvenTorusSize L`):**
For any cell `D = fullCell l v i`, `A = D \ X`, and `P_lo = ∑_{ν ≤ τ₀ |D|} spinProj A (|A| - 2ν)`:
1. `P_lo` is Hermitian, idempotent, and `sqn (P_lo *ᵥ Ψ) = quad P_lo Ψ`.
2. `∑_{e ∈ torusCellBonds L A} pairE e.1 e.2 (P_lo *ᵥ Ψ) ≤ 4 τ₀ |D| · quad P_lo Ψ`.
3. `∑_{e ∈ torusCellBonds L A} pairE e.1 e.2 Ψ =
      ∑_{e ∈ torusCellBonds L A} pairE e.1 e.2 (P_lo *ᵥ Ψ) +
      ∑_{e ∈ torusCellBonds L A} pairE e.1 e.2 ((1 - P_lo) *ᵥ Ψ)`. -/
theorem noRead_lo_sector_singlets_le (hL : IsEvenTorusSize L)
    (v : Sites .d2 L) (X : Finset (Sites .d2 L)) (Ψ : Cfg (Site 2 L) → ℂ)
    (i : Sites .d2 L) {τ₀ : ℝ} (hτ : 0 ≤ τ₀) :
    let A : Finset (Site 2 L) := cellSites (cellIdx l v) X i
    let D : Finset (Site 2 L) := fullCell l v i
    let S_lo : Finset ℕ := (Finset.range (A.card / 2 + 1)).filter
      fun ν => (ν : ℝ) ≤ τ₀ * (D.card : ℝ)
    let P_lo : Op (Site 2 L) := ∑ ν ∈ S_lo, spinProj A (A.card - 2 * ν)
    sqn (P_lo *ᵥ Ψ) = quad P_lo Ψ ∧
    sqn ((1 - P_lo) *ᵥ Ψ) = sqn Ψ - quad P_lo Ψ ∧
    (∑ e ∈ torusCellBonds L A, pairE e.1 e.2 (P_lo *ᵥ Ψ)) ≤
      4 * τ₀ * (D.card : ℝ) * quad P_lo Ψ ∧
    (∑ e ∈ torusCellBonds L A, pairE e.1 e.2 Ψ) =
      (∑ e ∈ torusCellBonds L A, pairE e.1 e.2 (P_lo *ᵥ Ψ)) +
      (∑ e ∈ torusCellBonds L A, pairE e.1 e.2 ((1 - P_lo) *ᵥ Ψ)) := by
  intro A D S_lo P_lo
  have hfacts := spinProj_facts A
  have hP_herm : P_loᴴ = P_lo := by
    dsimp only [P_lo]
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun ν _ => (hfacts.1 (A.card - 2 * ν)).1
  have hP_orth : ∀ ν ∈ S_lo, ∀ ν' ∈ S_lo, ν ≠ ν' →
      spinProj A (A.card - 2 * ν) * spinProj A (A.card - 2 * ν') = 0 := by
    intro ν hν ν' hν' hne
    have h1 : 2 * ν ≤ A.card := by have := Finset.mem_range.mp (Finset.mem_filter.mp hν).1; omega
    have h2 : 2 * ν' ≤ A.card := by have := Finset.mem_range.mp (Finset.mem_filter.mp hν').1; omega
    exact hfacts.2.1 (A.card - 2 * ν) (A.card - 2 * ν') (by omega)
  have hP_idem : P_lo * P_lo = P_lo := by
    dsimp only [P_lo]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν hν => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single ν]
    · exact (hfacts.1 (A.card - 2 * ν)).2.1
    · intro ν' hν' hne; exact hP_orth ν hν ν' hν' (Ne.symm hne)
    · intro h; exact absurd hν h
  have hsq_P : sqn (P_lo *ᵥ Ψ) = quad P_lo Ψ := (quad_proj_sqn_loc hP_herm hP_idem Ψ).symm
  have h1mP_herm : (1 - P_lo)ᴴ = 1 - P_lo := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm]
  have h1mP_idem : (1 - P_lo) * (1 - P_lo) = 1 - P_lo := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hP_idem]
    abel
  have hsq_1mP : sqn ((1 - P_lo) *ᵥ Ψ) = sqn Ψ - quad P_lo Ψ := by
    rw [← quad_proj_sqn_loc h1mP_herm h1mP_idem Ψ]
    unfold quad
    have hrew : ((1 - P_lo) *ᵥ Ψ) = Ψ - P_lo *ᵥ Ψ := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [hrew, dotProduct_sub, Complex.sub_re, star_dot_self_eq_sqn]
  -- Pair operators inside `A` commute with every `spinProj A k`
  have hpair_comm_ν : ∀ e ∈ torusCellBonds L A, ∀ k : ℕ,
      Commute (spinProj A k) (pairOp e.1 e.2) := by
    intro e he k
    have hmem : e.1 ∈ A ∧ e.2 ∈ A ∧ e.1 ≠ e.2 := by
      rcases Finset.mem_biUnion.mp he with ⟨a, _, he'⟩
      rcases Finset.mem_image.mp he' with ⟨x, hx, rfl⟩
      have hx1 : x ∈ A := (Finset.mem_filter.mp hx).1
      have hx2 : x + Pi.single a (1 : ZMod L) ∈ A := (Finset.mem_filter.mp hx).2
      have hne : x ≠ x + Pi.single a (1 : ZMod L) := by
        intro h
        have h1 : (0 : ZMod L) = 1 := by
          have hc := congrFun h a
          simp only [Pi.add_apply, Pi.single_eq_same] at hc
          linear_combination hc
        have hv := congrArg ZMod.val h1
        have hLgt1 : L ≠ 1 := by have := hL.1; omega
        rw [ZMod.val_zero, ZMod.val_one'' hLgt1] at hv
        omega
      exact ⟨hx1, hx2, hne⟩
    exact spinProj_commute A k (pairOp e.1 e.2) (totSq_commute_pairOp hmem.2.2 hmem.1 hmem.2.1)
  have hpair_comm_P : ∀ e ∈ torusCellBonds L A, Commute P_lo (pairOp e.1 e.2) := by
    intro e he
    dsimp only [P_lo]
    exact Commute.sum_left _ _ _ fun ν _ => hpair_comm_ν e he (A.card - 2 * ν)
  -- Orthogonal splitting of `pairE` along `P_lo` and `1 - P_lo`
  have hpair_split : ∀ e ∈ torusCellBonds L A,
      pairE e.1 e.2 Ψ = pairE e.1 e.2 (P_lo *ᵥ Ψ) + pairE e.1 e.2 ((1 - P_lo) *ᵥ Ψ) := by
    intro e he
    have hne : e.1 ≠ e.2 := by
      rcases Finset.mem_biUnion.mp he with ⟨a, _, he'⟩
      rcases Finset.mem_image.mp he' with ⟨x, _, rfl⟩
      intro h
      have h1 : (0 : ZMod L) = 1 := by
        have hc := congrFun h a
        simp only [Pi.add_apply, Pi.single_eq_same] at hc
        linear_combination hc
      have hv := congrArg ZMod.val h1
      have hLgt1 : L ≠ 1 := by have := hL.1; omega
      rw [ZMod.val_zero, ZMod.val_one'' hLgt1] at hv
      omega
    have hq := (pairOp_proj hne).2.2
    rw [← hq Ψ, ← hq (P_lo *ᵥ Ψ), ← hq ((1 - P_lo) *ᵥ Ψ)]
    have hmul1 : P_lo * (pairOp e.1 e.2 * P_lo) = pairOp e.1 e.2 * P_lo := by
      rw [← mul_assoc, (hpair_comm_P e he).eq, mul_assoc, hP_idem]
    have hmul2 : (1 - P_lo) * (pairOp e.1 e.2 * (1 - P_lo)) = pairOp e.1 e.2 * (1 - P_lo) := by
      have hc : Commute (1 - P_lo) (pairOp e.1 e.2) :=
        (Commute.one_left _).sub_left (hpair_comm_P e he)
      rw [← mul_assoc, hc.eq, mul_assoc, h1mP_idem]
    have hqa : quad (pairOp e.1 e.2) (P_lo *ᵥ Ψ) = quad (pairOp e.1 e.2 * P_lo) Ψ := by
      unfold quad
      rw [dot_mulVec_left_loc, hP_herm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc, hmul1]
    have hqb : quad (pairOp e.1 e.2) ((1 - P_lo) *ᵥ Ψ) = quad (pairOp e.1 e.2 * (1 - P_lo)) Ψ := by
      unfold quad
      rw [dot_mulVec_left_loc, h1mP_herm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc, hmul2]
    rw [hqa, hqb, ← quad_add_loc]
    have hsum_op : pairOp e.1 e.2 * P_lo + pairOp e.1 e.2 * (1 - P_lo) = pairOp e.1 e.2 := by
      rw [← mul_add, add_sub_cancel, mul_one]
    rw [hsum_op]
  -- Decompose `pairE e (P_lo *ᵥ Ψ)` across `ν ∈ S_lo`
  have hpair_lo_sum : ∀ e ∈ torusCellBonds L A,
      pairE e.1 e.2 (P_lo *ᵥ Ψ) =
        ∑ ν ∈ S_lo, pairE e.1 e.2 (spinProj A (A.card - 2 * ν) *ᵥ Ψ) := by
    intro e he
    have hne : e.1 ≠ e.2 := by
      rcases Finset.mem_biUnion.mp he with ⟨a, _, he'⟩
      rcases Finset.mem_image.mp he' with ⟨x, _, rfl⟩
      intro h
      have h1 : (0 : ZMod L) = 1 := by
        have hc := congrFun h a
        simp only [Pi.add_apply, Pi.single_eq_same] at hc
        linear_combination hc
      have hv := congrArg ZMod.val h1
      have hLgt1 : L ≠ 1 := by have := hL.1; omega
      rw [ZMod.val_zero, ZMod.val_one'' hLgt1] at hv
      omega
    have hq := (pairOp_proj hne).2.2
    rw [← hq (P_lo *ᵥ Ψ)]
    have hqa : quad (pairOp e.1 e.2) (P_lo *ᵥ Ψ) = quad (pairOp e.1 e.2 * P_lo) Ψ := by
      have hmul1 : P_lo * (pairOp e.1 e.2 * P_lo) = pairOp e.1 e.2 * P_lo := by
        rw [← mul_assoc, (hpair_comm_P e he).eq, mul_assoc, hP_idem]
      unfold quad
      rw [dot_mulVec_left_loc, hP_herm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc, hmul1]
    rw [hqa]
    dsimp only [P_lo]
    rw [Finset.mul_sum, quad_sum_loc]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← hq (spinProj A (A.card - 2 * ν) *ᵥ Ψ)]
    have hmulν : spinProj A (A.card - 2 * ν) * (pairOp e.1 e.2 * spinProj A (A.card - 2 * ν)) =
        pairOp e.1 e.2 * spinProj A (A.card - 2 * ν) := by
      rw [← mul_assoc, (hpair_comm_ν e he (A.card - 2 * ν)).eq, mul_assoc, (hfacts.1 _).2.1]
    have hHν : (spinProj A (A.card - 2 * ν))ᴴ = spinProj A (A.card - 2 * ν) := (hfacts.1 _).1
    unfold quad
    rw [dot_mulVec_left_loc, hHν, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc, hmulν]
  refine ⟨hsq_P, hsq_1mP, ?_, ?_⟩
  · calc
      ∑ e ∈ torusCellBonds L A, pairE e.1 e.2 (P_lo *ᵥ Ψ)
        = ∑ e ∈ torusCellBonds L A,
            ∑ ν ∈ S_lo, pairE e.1 e.2 (spinProj A (A.card - 2 * ν) *ᵥ Ψ) :=
          Finset.sum_congr rfl fun e he => hpair_lo_sum e he
      _ = ∑ ν ∈ S_lo, ∑ e ∈ torusCellBonds L A,
            pairE e.1 e.2 (spinProj A (A.card - 2 * ν) *ᵥ Ψ) := Finset.sum_comm
      _ ≤ ∑ ν ∈ S_lo, 4 * (ν : ℝ) * sqn (spinProj A (A.card - 2 * ν) *ᵥ Ψ) := by
          refine Finset.sum_le_sum fun ν hν => ?_
          have h2ν : 2 * ν ≤ A.card := by
            have := Finset.mem_range.mp (Finset.mem_filter.mp hν).1; omega
          have hfix : spinProj A (A.card - 2 * ν) *ᵥ (spinProj A (A.card - 2 * ν) *ᵥ Ψ) =
              spinProj A (A.card - 2 * ν) *ᵥ Ψ := by
            rw [Matrix.mulVec_mulVec, (hfacts.1 _).2.1]
          exact lemma_2_2_a_torus hL A h2ν hfix
      _ ≤ ∑ ν ∈ S_lo, 4 * τ₀ * (D.card : ℝ) * quad (spinProj A (A.card - 2 * ν)) Ψ := by
          refine Finset.sum_le_sum fun ν hν => ?_
          have hνle : (ν : ℝ) ≤ τ₀ * (D.card : ℝ) := (Finset.mem_filter.mp hν).2
          have hsqν : sqn (spinProj A (A.card - 2 * ν) *ᵥ Ψ) =
              quad (spinProj A (A.card - 2 * ν)) Ψ :=
            (quad_proj_sqn_loc (hfacts.1 _).1 (hfacts.1 _).2.1 Ψ).symm
          rw [hsqν]
          have hnn : 0 ≤ quad (spinProj A (A.card - 2 * ν)) Ψ :=
            quad_proj_nonneg_loc (hfacts.1 _).1 (hfacts.1 _).2.1 Ψ
          have h1 : 4 * (ν : ℝ) ≤ 4 * τ₀ * (D.card : ℝ) := by linarith
          exact mul_le_mul_of_nonneg_right h1 hnn
      _ = 4 * τ₀ * (D.card : ℝ) * quad P_lo Ψ := by
          rw [← Finset.mul_sum]
          dsimp only [P_lo]
          rw [quad_sum_loc]
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e he => hpair_split e he

/-! ### Part 4: the paper Eq. `(7.4)` — Unweighted No-Read `outside2` Bound on `T2 L` -/

private lemma torusMaxDist_le_of_same_fullCell {L l : ℕ} [NeZero L]
    (hl : 1 ≤ l) (hlL : l ≤ L) (v x p : Sites .d2 L)
    (hp : p ∈ fullCell l v (cellIdx l v x)) :
    ∀ j : Fin 2, ∃ u_j : ℤ, |u_j| ≤ (2 * l : ℤ) ∧ p j = x j + (u_j : ZMod L) := by
  have hpx : cellIdx l v p = cellIdx l v x := (Finset.mem_filter.mp hp).2
  have h1d : ∀ (a b w : ZMod L),
      ((min ((a - w).val / l) (L / l - 1) : ℕ) : ZMod L) =
      ((min ((b - w).val / l) (L / l - 1) : ℕ) : ZMod L) →
      ∃ u : ℤ, |u| ≤ (2 * l : ℤ) ∧ a = b + (u : ZMod L) := by
    intro a b w heq
    set n := L / l
    have hn : 1 ≤ n := Nat.div_pos hlL hl
    have hn_lt_L : n - 1 < L := by
      have : n ≤ L := Nat.div_le_self L l
      omega
    have hnat_eq : min ((a - w).val / l) (n - 1) = min ((b - w).val / l) (n - 1) := by
      have ha_lt : min ((a - w).val / l) (n - 1) < L := lt_of_le_of_lt (min_le_right _ _) hn_lt_L
      have hb_lt : min ((b - w).val / l) (n - 1) < L := lt_of_le_of_lt (min_le_right _ _) hn_lt_L
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hv
      exact hv
    have h_val_range : ∀ z : ZMod L,
        let k := min (z.val / l) (n - 1)
        k * l ≤ z.val ∧ (k + 1 < n → z.val < (k + 1) * l) ∧ z.val < L := by
      intro z
      refine ⟨?_, ?_, ZMod.val_lt z⟩
      · by_cases hlt : z.val / l < n
        · rw [min_eq_left (Nat.le_sub_one_of_lt hlt)]
          exact Nat.div_mul_le_self z.val l
        · rw [min_eq_right (by omega)]
          have : (n - 1) * l ≤ (z.val / l) * l := Nat.mul_le_mul_right l (by omega)
          exact this.trans (Nat.div_mul_le_self z.val l)
      · intro hkn
        have hlt : z.val / l < n := by
          have : min (z.val / l) (n - 1) < n - 1 := by omega
          by_contra hge
          rw [min_eq_right (by omega)] at this
          omega
        have hmin : min (z.val / l) (n - 1) = z.val / l :=
          min_eq_left (Nat.le_sub_one_of_lt hlt)
        rw [hmin] at hkn ⊢
        rw [mul_comm]
        exact Nat.lt_mul_div_succ z.val (by omega : 0 < l)
    have hL_lt : L < (n + 1) * l := by
      dsimp only [n]; rw [mul_comm]; exact Nat.lt_mul_div_succ L (by omega : 0 < l)
    have ha := h_val_range (a - w)
    have hb := h_val_range (b - w)
    rw [hnat_eq] at ha
    set k := min ((b - w).val / l) (n - 1)
    have hdiff : ((a - w).val : ℤ) - ((b - w).val : ℤ) ≤ 2 * (l : ℤ) ∧
        ((b - w).val : ℤ) - ((a - w).val : ℤ) ≤ 2 * (l : ℤ) := by
      by_cases hk : k + 1 < n
      · have h1 := ha.2.1 hk
        have h2 := hb.2.1 hk
        have hmul : (k + 1) * l = k * l + l := by ring
        omega
      · have hk_eq : k = n - 1 := by
          have hk_le : k ≤ n - 1 := min_le_right _ _
          omega
        have ha_hi : (a - w).val < (n + 1) * l := ha.2.2.trans hL_lt
        have hb_hi : (b - w).val < (n + 1) * l := hb.2.2.trans hL_lt
        have hkl : (n - 1) * l ≤ (a - w).val ∧ (n - 1) * l ≤ (b - w).val := by
          rw [← hk_eq]; exact ⟨ha.1, hb.1⟩
        have hmul : (n + 1) * l = (n - 1) * l + 2 * l := by
          have : n + 1 = (n - 1) + 2 := by omega
          rw [this, add_mul]
        omega
    refine ⟨((a - w).val : ℤ) - ((b - w).val : ℤ), abs_le.mpr ⟨by omega, by omega⟩, ?_⟩
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  intro j
  exact h1d (p j) (x j) (v j) (congrFun hpx j)

/-- **the paper Eq. `(7.4)` (`eq:outside2`) without spectral reading on `T2 L`:**
For any cell side `l ≥ 1` with `C * (2 * l) ≤ L`, `τ₀ > 0`, and any state `f : TJConf (Sites .d2 L) → ℂ`
whose holes lie in read cells of `Y_zone`, the `allMeasure`-averaged trace of `rawPair` outside
`noReadRegion .d2 L l τ₀ v Y_zone ω` is at most `(C / τ₀²) * (l / R)² * (R² * kin f)` —
completely free of `N_read` and `1 / N_read`! -/
theorem noRead_outside_unweighted_le_2d :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L l : ℕ) [NeZero L] (v : Sites .d2 L) (Y_zone : Region .d2 L) {τ₀ R : ℝ}
        (hl : 1 ≤ l) (hCL : C * (2 * l : ℝ) ≤ (L : ℝ)) (hτ : 0 < τ₀) (hR : 0 < R)
        (f : TJConf (Sites .d2 L) → ℂ),
        (∀ x, x ∈ Finset.univ → (∃ η, η x = none ∧ f η ≠ 0) → isReadCell .d2 L l v Y_zone (cellIdx l v x)) →
        (∫ ω, spinLabelWeight .d2 L l v f ω *
            (rawPair .d2 L l v f ω).localTrace (noReadRegion .d2 L l τ₀ v Y_zone ω)ᶜ
          ∂allMeasure (Sites .d2 L) (Sites .d2 L)) ≤
        (C / τ₀ ^ 2) * ((l : ℝ) / R) ^ 2 * (R ^ 2 * kin (stdSign (Site 2 L)) (torusGraph 2 L) f) := by
  obtain ⟨C₀, hC₀, hloop⟩ := singletIn_offsets_le 2 (by decide)
  let C : ℝ := max (max C₀ 10) (2500 * C₀)
  refine ⟨C, by positivity, ?_⟩
  intro L l _ v Y_zone τ₀ R hl hCL hτ hR f hread
  have hC₀_le : C₀ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have h10_le : (10 : ℝ) ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have h2500_le : 2500 * C₀ ≤ C := le_max_right _ _
  have h2l_pos : 1 ≤ 2 * l := by omega
  have hC₀L : C₀ * ((2 * l : ℕ) : ℝ) ≤ (L : ℝ) := by
    push_cast
    exact (mul_le_mul_of_nonneg_right hC₀_le (by positivity)).trans hCL
  have h10L : (10 : ℝ) * (2 * l : ℝ) ≤ (L : ℝ) :=
    (mul_le_mul_of_nonneg_right h10_le (by positivity)).trans hCL
  have hL_ge : l ≤ L := by
    have : (l : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  have h4l_lt : 4 * l < L := by
    have : (20 * l : ℝ) ≤ (L : ℝ) := by linarith
    have h20 : 20 * l ≤ L := by exact_mod_cast this
    omega
  -- Express the integrand as a finite sum over `(x, X)`
  have htrace_eq' : ∀ ω : Sites .d2 L → Label (Sites .d2 L),
      spinLabelWeight .d2 L l v f ω *
        (rawPair .d2 L l v f ω).localTrace (noReadRegion .d2 L l τ₀ v Y_zone ω)ᶜ =
      ∑ x : Sites .d2 L, ∑ X : Finset (Sites .d2 L),
        if x ∈ X ∧ x ∉ noReadRegion .d2 L l τ₀ v Y_zone ω then
          ‖labelAmp .d2 L l v f ω X‖ ^ 2 else 0 := by
    intro ω
    let w : Sites .d2 L → ℝ := fun x =>
      if x ∈ (noReadRegion .d2 L l τ₀ v Y_zone ω)ᶜ then 1 else 0
    have hloc : (rawPair .d2 L l v f ω).localTrace (noReadRegion .d2 L l τ₀ v Y_zone ω)ᶜ =
        ∑ x : Sites .d2 L, w x * ∑ i : Fin 2, ((rawPair .d2 L l v f ω).Γ (x, i) (x, i)).re := by
      unfold Pair.localTrace
      dsimp only [w]
      simp_rw [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hloc, spinLabelWeight_mul_rawPair_trace (l := l) v f ω w]
    calc
      ∑ X : Finset (Sites .d2 L), (∑ x ∈ X, w x) * ‖labelAmp .d2 L l v f ω X‖ ^ 2
        = ∑ X : Finset (Sites .d2 L), ∑ x : Sites .d2 L,
            if x ∈ X then w x * ‖labelAmp .d2 L l v f ω X‖ ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun X _ => ?_
          rw [Finset.sum_mul, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext x; simp
      _ = ∑ x : Sites .d2 L, ∑ X : Finset (Sites .d2 L),
            if x ∈ X then w x * ‖labelAmp .d2 L l v f ω X‖ ^ 2 else 0 := Finset.sum_comm
      _ = ∑ x : Sites .d2 L, ∑ X : Finset (Sites .d2 L),
            if x ∈ X ∧ x ∉ noReadRegion .d2 L l τ₀ v Y_zone ω then
              ‖labelAmp .d2 L l v f ω X‖ ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun X _ => ?_
          dsimp only [w]
          by_cases hxX : x ∈ X <;> by_cases hxR : x ∈ noReadRegion .d2 L l τ₀ v Y_zone ω <;>
            simp [hxX, hxR]
  -- Per `(x, X)` integrability and bound via `noRead_hi_flip_integral_le`
  have hper_xX : ∀ (x : Sites .d2 L) (X : Finset (Sites .d2 L)),
      Integrable (fun ω =>
        if x ∈ X ∧ x ∉ noReadRegion .d2 L l τ₀ v Y_zone ω then
          ‖labelAmp .d2 L l v f ω X‖ ^ 2 else 0)
        (allMeasure (Sites .d2 L) (Sites .d2 L)) ∧
      (∫ ω, (if x ∈ X ∧ x ∉ noReadRegion .d2 L l τ₀ v Y_zone ω then
          ‖labelAmp .d2 L l v f ω X‖ ^ 2 else 0)
        ∂allMeasure (Sites .d2 L) (Sites .d2 L)) ≤
      if x ∈ X then
        (1 / (τ₀ ^ 2 * (l : ℝ) ^ 4)) *
          ∑ p ∈ cellSites (cellIdx l v) X (cellIdx l v x),
            ∑ q ∈ (cellSites (cellIdx l v) X (cellIdx l v x)).erase p,
              pairE p q (holeVec f X)
      else 0 := by
    intro x X
    by_cases hxX : x ∈ X
    · by_cases hocc : ∃ η, η x = none ∧ f η ≠ 0
      · have hrc : isReadCell .d2 L l v Y_zone (cellIdx l v x) :=
          hread x (Finset.mem_univ x) hocc
        have hcond_eq : ∀ ω : Sites .d2 L → Label (Sites .d2 L),
            (if x ∈ X ∧ x ∉ noReadRegion .d2 L l τ₀ v Y_zone ω then
              ‖labelAmp .d2 L l v f ω X‖ ^ 2 else 0) =
            (if τ₀ * ((fullCell l v (cellIdx l v x)).card : ℝ) <
                ((ω (cellIdx l v x)).2.card : ℝ) then
              ‖ampl (cellIdx l v) X ω (holeVec f X)‖ ^ 2 else 0) := by
          intro ω
          have hiff : (x ∈ X ∧ x ∉ noReadRegion .d2 L l τ₀ v Y_zone ω) ↔
              τ₀ * ((fullCell l v (cellIdx l v x)).card : ℝ) <
                ((ω (cellIdx l v x)).2.card : ℝ) := by
            rw [mem_noReadRegion_iff]
            simp only [hxX, true_and, hrc, not_le]
          by_cases hc : τ₀ * ((fullCell l v (cellIdx l v x)).card : ℝ) <
              ((ω (cellIdx l v x)).2.card : ℝ)
          · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]; rfl
          · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]
        simp_rw [hcond_eq]
        obtain ⟨hint, hle⟩ := noRead_hi_flip_integral_le (l := l) v X (holeVec f X)
          (holeVec_dummy f X) (cellIdx l v x) hτ
        refine ⟨hint, ?_⟩
        rw [ite_eq_left hxX]
        refine hle.trans ?_
        have hcard : (l : ℝ) ^ 2 ≤ ((fullCell l v (cellIdx l v x)).card : ℝ) := by
          have hc := (card_fullCell (d := 2) l hl hL_ge v x).1
          exact_mod_cast hc
        have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
        have hsq : (l : ℝ) ^ 4 ≤ ((fullCell l v (cellIdx l v x)).card : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hcard 2
          linarith [show ((l : ℝ) ^ 2) ^ 2 = (l : ℝ) ^ 4 by ring]
        have hinv : 1 / (τ₀ ^ 2 * ((fullCell l v (cellIdx l v x)).card : ℝ) ^ 2) ≤
            1 / (τ₀ ^ 2 * (l : ℝ) ^ 4) := by
          exact one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_left hsq (sq_nonneg τ₀))
        have hsum_nn : 0 ≤ ∑ p ∈ cellSites (cellIdx l v) X (cellIdx l v x),
            ∑ q ∈ (cellSites (cellIdx l v) X (cellIdx l v x)).erase p,
              pairE p q (holeVec f X) :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by norm_num)
        exact mul_le_mul_of_nonneg_right hinv hsum_nn
      · push Not at hocc
        have hzero_vec : holeVec f X = 0 := by
          funext σ
          rw [holeVec_eq]
          split_ifs with h
          · exact hocc (mkConf X σ) (by
              have : x ∈ holes (mkConf X σ) := by rwa [holes_mkConf]
              exact (Finset.mem_filter.mp this).2)
          · rfl
        have hzero : (fun ω : Sites .d2 L → Label (Sites .d2 L) =>
            if x ∈ X ∧ x ∉ noReadRegion .d2 L l τ₀ v Y_zone ω then
              ‖labelAmp .d2 L l v f ω X‖ ^ 2 else 0) = fun _ => 0 := by
          funext ω
          simp [labelAmp, ampl, hzero_vec]
        rw [hzero]
        refine ⟨integrable_zero _ _ _, ?_⟩
        rw [integral_zero, ite_eq_left hxX]
        exact mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by norm_num))
    · have hzero : (fun ω : Sites .d2 L → Label (Sites .d2 L) =>
          if x ∈ X ∧ x ∉ noReadRegion .d2 L l τ₀ v Y_zone ω then
            ‖labelAmp .d2 L l v f ω X‖ ^ 2 else 0) = fun _ => 0 := by
        funext ω; simp [hxX]
      rw [hzero, ite_eq_right hxX]
      exact ⟨integrable_zero _ _ _, by simp⟩
  -- Integrate term by term
  simp_rw [htrace_eq']
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun X _ => (hper_xX x X).1]
  have hsum_int :
      (∑ x : Sites .d2 L,
        ∫ ω, (∑ X : Finset (Sites .d2 L),
          if x ∈ X ∧ x ∉ noReadRegion .d2 L l τ₀ v Y_zone ω then
            ‖labelAmp .d2 L l v f ω X‖ ^ 2 else 0)
          ∂allMeasure (Sites .d2 L) (Sites .d2 L)) ≤
      (1 / (τ₀ ^ 2 * (l : ℝ) ^ 4)) *
        ∑ x : Sites .d2 L, ∑ X : Finset (Sites .d2 L),
          if x ∈ X then
            ∑ p ∈ cellSites (cellIdx l v) X (cellIdx l v x),
              ∑ q ∈ (cellSites (cellIdx l v) X (cellIdx l v x)).erase p,
                pairE p q (holeVec f X)
          else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [integral_finsetSum _ fun X _ => (hper_xX x X).1, Finset.mul_sum]
    refine Finset.sum_le_sum fun X _ => ?_
    have h1 := (hper_xX x X).2
    by_cases hxX : x ∈ X <;> simp [hxX] at h1 ⊢ <;> exact h1
  -- Embed `(p, q)` pairs in `cellSites (cellIdx l v) X (cellIdx l v x)` into offsets `(u, u') ∈ [-2l, 2l]²`
  let box : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(2 * l : ℤ)) (2 * l : ℤ)
  have hbox_mem : ∀ u : Fin 2 → ℤ, u ∈ box ↔ ∀ j : Fin 2, |u j| ≤ (2 * l : ℤ) := by
    intro u
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  let pairs : Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ)) :=
    (box ×ˢ box).filter fun p => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2
  have hpairs_card : (pairs.card : ℝ) ≤ 625 * (l : ℝ) ^ 4 := by
    have h1 : pairs.card ≤ (box ×ˢ box).card := Finset.card_filter_le _ _
    have hbox_card : box.card = (4 * l + 1) ^ 2 := by
      dsimp only [box]
      rw [Fintype.card_piFinset]
      simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      omega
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
  -- For each `(x, X)` with `x ∈ X`, bound `∑_{p ∈ A} ∑_{q ∈ A.erase p} pairE p q` by summing over `pairs`
  let shift2 : (Fin 2 → ℤ) → Sites .d2 L := fun u j => (u j : ZMod L)
  have hcell_to_pairs : ∀ (x : Sites .d2 L) (X : Finset (Sites .d2 L)), x ∈ X →
      (∑ p ∈ cellSites (cellIdx l v) X (cellIdx l v x),
        ∑ q ∈ (cellSites (cellIdx l v) X (cellIdx l v x)).erase p,
          pairE p q (holeVec f X)) ≤
      ∑ uu ∈ pairs,
        let p : Sites .d2 L := x + shift2 uu.1
        let q : Sites .d2 L := x + shift2 uu.2
        if p ∉ X ∧ q ∉ X then pairE p q (holeVec f X) else 0 := by
    intro x X hxX
    set A := cellSites (cellIdx l v) X (cellIdx l v x)
    let f_pq : Sites .d2 L × Sites .d2 L → ℝ := fun pq =>
      if pq.1 ∉ X ∧ pq.2 ∉ X then pairE pq.1 pq.2 (holeVec f X) else 0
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
        have hdvd : (L : ℤ) ∣ (u j - w j) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
        obtain ⟨k, hk⟩ := hdvd
        have hlt : -(L : ℤ) < u j - w j ∧ u j - w j < (L : ℤ) := by omega
        have hk0 : k = 0 := by nlinarith
        rw [hk0, mul_zero] at hk
        omega
      exact Prod.ext (hcoord_eq _ _ h1.1 h2.1 hfst) (hcoord_eq _ _ h1.2 h2.2 hsnd)
    have hsub : (A.biUnion fun p => (A.erase p).image fun q => (p, q)) ⊆ pairs.image phi := by
      intro pq hpq
      rcases Finset.mem_biUnion.mp hpq with ⟨p, hpA, hpq'⟩
      rcases Finset.mem_image.mp hpq' with ⟨q, hqA, rfl⟩
      have hp_fc : p ∈ fullCell l v (cellIdx l v x) := cellSites_subset_fullCell v X _ hpA
      have hq_fc : q ∈ fullCell l v (cellIdx l v x) :=
        cellSites_subset_fullCell v X _ (Finset.mem_of_mem_erase hqA)
      have hp_nX : p ∉ X := (Finset.mem_filter.mp hpA).2.2
      have hq_nX : q ∉ X := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hqA)).2.2
      have hne_pq : p ≠ q := (Finset.ne_of_mem_erase hqA).symm
      have hne_px : p ≠ x := fun h => hp_nX (h ▸ hxX)
      have hne_qx : q ≠ x := fun h => hq_nX (h ▸ hxX)
      choose u hu_bd hu_eq using torusMaxDist_le_of_same_fullCell hl hL_ge v x p hp_fc
      choose u' hu'_bd hu'_eq using torusMaxDist_le_of_same_fullCell hl hL_ge v x q hq_fc
      have hp_eq : x + shift2 u = p := funext fun j => (hu_eq j).symm
      have hq_eq : x + shift2 u' = q := funext fun j => (hu'_eq j).symm
      refine Finset.mem_image.mpr ⟨(u, u'), ?_, Prod.ext hp_eq hq_eq⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hbox_mem u).mpr hu_bd, (hbox_mem u').mpr hu'_bd⟩,
        ?_, ?_, ?_⟩
      · intro h0; dsimp only at h0; apply hne_px; rw [← hp_eq, h0]; funext j; simp [shift2]; change ((0 : ℤ) : ZMod L) = 0; simp
      · intro h0; dsimp only at h0; apply hne_qx; rw [← hq_eq, h0]; funext j; simp [shift2]; change ((0 : ℤ) : ZMod L) = 0; simp
      · intro heq; dsimp only at heq; apply hne_pq; rw [← hp_eq, ← hq_eq, heq]
    have hlhs_eq :
        (∑ p ∈ A, ∑ q ∈ A.erase p, pairE p q (holeVec f X)) =
        ∑ pq ∈ (A.biUnion fun p => (A.erase p).image fun q => (p, q)), f_pq pq := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun p hpA => ?_
        rw [Finset.sum_image (fun q₁ _ q₂ _ h => congrArg Prod.snd h)]
        refine Finset.sum_congr rfl fun q hqA => ?_
        have hp_nX : p ∉ X := (Finset.mem_filter.mp hpA).2.2
        have hq_nX : q ∉ X := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hqA)).2.2
        simp [f_pq, hp_nX, hq_nX]
      · intro p₁ _ p₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro pq h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
        exact hne (congrArg Prod.fst h).symm
    change (∑ p ∈ A, ∑ q ∈ A.erase p, pairE p q (holeVec f X)) ≤ _
    rw [hlhs_eq]
    calc
      ∑ pq ∈ (A.biUnion fun p => (A.erase p).image fun q => (p, q)), f_pq pq
        ≤ ∑ pq ∈ pairs.image phi, f_pq pq :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun pq _ _ => hf_nn pq
      _ = ∑ uu ∈ pairs, f_pq (phi uu) := Finset.sum_image (fun a ha b hb h => hinj ha hb h)
  -- Sum `hcell_to_pairs` over `(x, X)` and swap with `uu ∈ pairs`, then apply `singletIn_offsets_le 2`
  let f2 : TJConf (Site 2 L) → ℂ := f
  have hsum_all :
      (∑ x : Sites .d2 L, ∑ X : Finset (Sites .d2 L),
        if x ∈ X then
          ∑ p ∈ cellSites (cellIdx l v) X (cellIdx l v x),
            ∑ q ∈ (cellSites (cellIdx l v) X (cellIdx l v x)).erase p,
              pairE p q (holeVec f X)
        else 0) ≤
      (2500 * C₀) * (l : ℝ) ^ 6 * kin (stdSign (Site 2 L)) (torusGraph 2 L) f2 := by
    have hstep1 :
        (∑ x : Sites .d2 L, ∑ X : Finset (Sites .d2 L),
          if x ∈ X then
            ∑ p ∈ cellSites (cellIdx l v) X (cellIdx l v x),
              ∑ q ∈ (cellSites (cellIdx l v) X (cellIdx l v x)).erase p,
                pairE p q (holeVec f X)
          else 0) ≤
        ∑ uu ∈ pairs, ∑ x : Sites .d2 L, ∑ X : Finset (Sites .d2 L),
          let p : Sites .d2 L := x + shift2 uu.1
          let q : Sites .d2 L := x + shift2 uu.2
          if x ∈ X ∧ p ∉ X ∧ q ∉ X then pairE p q (holeVec f X) else 0 := by
      calc
        _ ≤ ∑ x : Sites .d2 L, ∑ X : Finset (Sites .d2 L),
              ∑ uu ∈ pairs,
                let p : Sites .d2 L := x + shift2 uu.1
                let q : Sites .d2 L := x + shift2 uu.2
                if x ∈ X ∧ p ∉ X ∧ q ∉ X then pairE p q (holeVec f X) else 0 := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun X _ => ?_
            by_cases hxX : x ∈ X
            · simp only [hxX, true_and, ↓reduceIte]
              exact hcell_to_pairs x X hxX
            · simp [hxX]
        _ = ∑ x : Sites .d2 L, ∑ uu ∈ pairs, ∑ X : Finset (Sites .d2 L),
              let p : Sites .d2 L := x + shift2 uu.1
              let q : Sites .d2 L := x + shift2 uu.2
              if x ∈ X ∧ p ∉ X ∧ q ∉ X then pairE p q (holeVec f X) else 0 := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    have hper_uu : ∀ uu ∈ pairs,
        (∑ x : Sites .d2 L, ∑ X : Finset (Sites .d2 L),
          let p : Sites .d2 L := x + shift2 uu.1
          let q : Sites .d2 L := x + shift2 uu.2
          if x ∈ X ∧ p ∉ X ∧ q ∉ X then pairE p q (holeVec f X) else 0) ≤
        C₀ * ((2 * l : ℕ) : ℝ) ^ 2 * kin (stdSign (Site 2 L)) (torusGraph 2 L) f2 := by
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
      have hshift0 : shift2 0 = 0 := by funext j; change ((0 : ℤ) : ZMod L) = 0; simp
      have h1_ne : shift2 uu.1 ≠ 0 := by rw [← hshift0]; exact hne_zmod uu.1 0 hu1_bd hz0 hu1
      have h2_ne : shift2 uu.2 ≠ 0 := by rw [← hshift0]; exact hne_zmod uu.2 0 hu2_bd hz0 hu2
      have h12_ne : shift2 uu.1 ≠ shift2 uu.2 := hne_zmod uu.1 uu.2 hu1_bd hu2_bd hne
      have hsing_eq : ∀ x : Site 2 L,
          (∑ X : Finset (Site 2 L),
            let p : Site 2 L := x + fun j => (uu.1 j : ZMod L)
            let q : Site 2 L := x + fun j => (uu.2 j : ZMod L)
            if x ∈ X ∧ p ∉ X ∧ q ∉ X then pairE p q (holeVec f2 X) else 0) =
          singletIn (x + fun j => (uu.1 j : ZMod L)) (x + fun j => (uu.2 j : ZMod L))
            (fun η => η x = none) f2 := by
        intro x
        set p : Site 2 L := x + fun j => (uu.1 j : ZMod L)
        set q : Site 2 L := x + fun j => (uu.2 j : ZMod L)
        have hpq : p ≠ q := fun h => h12_ne (funext fun j => by
          have hc := congrFun h j; dsimp only [p, q, Pi.add_apply] at hc; exact add_left_cancel hc)
        have hxp : x ≠ p := fun h => h1_ne (funext fun j => by
          have hc : x j = x j + (uu.1 j : ZMod L) := congrFun h j
          change (uu.1 j : ZMod L) = 0; linear_combination -hc)
        have hxq : x ≠ q := fun h => h2_ne (funext fun j => by
          have hc : x j = x j + (uu.2 j : ZMod L) := congrFun h j
          change (uu.2 j : ZMod L) = 0; linear_combination -hc)
        rw [← singletIn_eq (stdSign (Site 2 L)) f2 x p q hpq hxp hxq]
        let gX : Finset (Site 2 L) → ℝ := fun X =>
          if p ∉ X ∧ q ∉ X then pairE p q (holeVec f2 X) else 0
        have hlhs : (∑ X : Finset (Site 2 L),
            if x ∈ X ∧ p ∉ X ∧ q ∉ X then pairE p q (holeVec f2 X) else 0) =
            ∑ X ∈ Finset.univ.filter (fun X : Finset (Site 2 L) => x ∈ X), gX X := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun X _ => ?_
          dsimp only [gX]
          by_cases h1 : x ∈ X <;> by_cases h2 : p ∉ X ∧ q ∉ X <;> simp [h1, h2]
        have hrhs : (∑ Y : Finset (Site 2 L),
            if p ∉ insert x Y ∧ q ∉ insert x Y then
              pairE p q (amp (stdSign (Site 2 L)).sgn (holeVec f2) Y x) else 0) =
            ∑ Y ∈ Finset.univ.filter (fun Y : Finset (Site 2 L) => x ∉ Y), gX (insert x Y) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun Y _ => ?_
          rw [pairE_amp]
          dsimp only [gX]
          by_cases hxY : x ∈ Y <;> by_cases h2 : p ∉ insert x Y ∧ q ∉ insert x Y <;>
            simp [hxY, h2]
        rw [hlhs, hrhs]
        symm
        refine Finset.sum_bij (fun Y _ => insert x Y) ?_ ?_ ?_ ?_
        · intro Y _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self x Y⟩
        · intro Y₁ hY₁ Y₂ hY₂ heq
          have h1 : x ∉ Y₁ := (Finset.mem_filter.mp hY₁).2
          have h2 : x ∉ Y₂ := (Finset.mem_filter.mp hY₂).2
          have := congrArg (fun S => S.erase x) heq
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
        · intro X hX
          have hxX : x ∈ X := (Finset.mem_filter.mp hX).2
          exact ⟨X.erase x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase x X⟩,
            Finset.insert_erase hxX⟩
        · intro _ _; rfl
      have hcast_sum :
          (∑ x : Sites .d2 L, ∑ X : Finset (Sites .d2 L),
            let p : Sites .d2 L := x + shift2 uu.1
            let q : Sites .d2 L := x + shift2 uu.2
            if x ∈ X ∧ p ∉ X ∧ q ∉ X then pairE p q (holeVec f X) else 0) =
          ∑ x : Site 2 L,
            singletIn (x + fun j => (uu.1 j : ZMod L)) (x + fun j => (uu.2 j : ZMod L))
              (fun η => η x = none) f2 := by
        refine Finset.sum_congr rfl fun x _ => hsing_eq x
      rw [hcast_sum]
      exact hloop L (stdSign (Site 2 L)) (2 * l) f2 uu.1 uu.2 h2l_pos hC₀L
        (fun j => by exact_mod_cast hu1_bd j) (fun j => by exact_mod_cast hu2_bd j) hu1 hu2 hne
    refine hstep1.trans ?_
    have hk_nn := Plaquette.kin_nonneg (stdSign (Site 2 L)) f2
    calc
      (∑ uu ∈ pairs, ∑ x : Sites .d2 L, ∑ X : Finset (Sites .d2 L),
          let p : Sites .d2 L := x + shift2 uu.1
          let q : Sites .d2 L := x + shift2 uu.2
          if x ∈ X ∧ p ∉ X ∧ q ∉ X then pairE p q (holeVec f X) else 0)
        ≤ ∑ _uu ∈ pairs,
            (C₀ * ((2 * l : ℕ) : ℝ) ^ 2 * kin (stdSign (Site 2 L)) (torusGraph 2 L) f2) :=
          Finset.sum_le_sum hper_uu
      _ = (pairs.card : ℝ) *
            (C₀ * ((2 * l : ℕ) : ℝ) ^ 2 * kin (stdSign (Site 2 L)) (torusGraph 2 L) f2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (625 * (l : ℝ) ^ 4) *
            (C₀ * ((2 * l : ℕ) : ℝ) ^ 2 * kin (stdSign (Site 2 L)) (torusGraph 2 L) f2) :=
          mul_le_mul_of_nonneg_right hpairs_card (by positivity)
      _ = (2500 * C₀) * (l : ℝ) ^ 6 * kin (stdSign (Site 2 L)) (torusGraph 2 L) f2 := by
          push_cast; ring
  have hk_nn := Plaquette.kin_nonneg (stdSign (Site 2 L)) f2
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  refine hsum_int.trans ?_
  calc
    (1 / (τ₀ ^ 2 * (l : ℝ) ^ 4)) *
        (∑ x : Sites .d2 L, ∑ X : Finset (Sites .d2 L),
          if x ∈ X then
            ∑ p ∈ cellSites (cellIdx l v) X (cellIdx l v x),
              ∑ q ∈ (cellSites (cellIdx l v) X (cellIdx l v x)).erase p,
                pairE p q (holeVec f X)
          else 0)
      ≤ (1 / (τ₀ ^ 2 * (l : ℝ) ^ 4)) *
          ((2500 * C₀) * (l : ℝ) ^ 6 * kin (stdSign (Site 2 L)) (torusGraph 2 L) f2) :=
        mul_le_mul_of_nonneg_left hsum_all (by positivity)
    _ = ((2500 * C₀) / τ₀ ^ 2) * ((l : ℝ) / R) ^ 2 *
          (R ^ 2 * kin (stdSign (Site 2 L)) (torusGraph 2 L) f2) := by
        field_simp [hτ.ne', hl0.ne', hR.ne']
    _ ≤ (C / τ₀ ^ 2) * ((l : ℝ) / R) ^ 2 *
          (R ^ 2 * kin (stdSign (Site 2 L)) (torusGraph 2 L) f2) := by
        gcongr

end NoReadMeasure2D

end SquareTJ.NoReadOutside2D
