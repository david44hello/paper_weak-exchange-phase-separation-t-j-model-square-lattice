-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradFar
public import SquareTJ.CrudeGradNearMean
import Mathlib

/-!
# The mean of one dyadic layer of Lemma 5.3 (`CrudeGradFarMean`)

The price of one layer is a sum over random sites and wall bonds. A site lies in the layer of
size `M` with a probability of at most `C M / q`, and a wall bond with at most `C M / (q l)`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open Filter Topology MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

variable {L : ℕ} [NeZero L]

/-- The sum of the prices of all bonds of a set. -/
lemma longWall_sum {l : ℕ} (hl : 1 ≤ l) (hL : 96 * (2 * (2 * l)) + 8 * (2 * l) + 6 < L)
    {Z W : Region .d2 L} (hZW : thicken .d2 (Crude.sigmaRadius .d2 * ((2 * l : ℕ) : ℝ)) Z ⊆ W)
    (f : Wave .d2 L) :
    ∑ e ∈ bonds .d2 L Z, longWall l e.1 e.2 f ≤
      2 * kinetic .d2 W f + 8 * occupation .d2 W f / (l : ℝ) ^ 4 +
        32 * Crude.sigmaConst .d2 * (l : ℝ) ^ 2 * kinetic .d2 W f := by
  obtain ⟨h1, -, h3, h4, h5, hsub⟩ := price_sums (by omega : 1 ≤ 2 * l) hL hZW f
  have hdim : (2 * ((Dim.d2).toNat : ℝ)) = 4 := by norm_num [Dim.toNat]
  have h6 : ∑ e ∈ bonds .d2 L Z, Exclusion.siteWt f e.2 ≤ 4 * occupation .d2 W f := by
    refine (Crude.sum_bonds_snd_le Z fun x _ => Crude.siteWt_nonneg f x).trans ?_
    rw [hdim, ← Crude.occupation_eq_sum_siteWt]
    exact mul_le_mul_of_nonneg_left (Crude.occupation_mono hsub f) (by norm_num)
  simp only [longWall, Finset.sum_add_distrib] at h1 ⊢
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  have h7 := div_le_div_of_nonneg_right (add_le_add h5 h6)
    (by positivity : (0 : ℝ) ≤ (l : ℝ) ^ 4)
  have e1 : (4 * occupation .d2 W f + 4 * occupation .d2 W f) / (l : ℝ) ^ 4 =
      8 * occupation .d2 W f / (l : ℝ) ^ 4 := by ring
  rw [e1] at h7
  push_cast at h3 h4
  nlinarith

/-- The price of one draw as a sum with random weights over fixed sets. -/
lemma longPrice_le_ind {p l : ℕ} [NeZero p] (P : PartDraw .d2 L p l) (s : ℕ) (I Z : Region .d2 L)
    (m : ℝ) (f : Wave .d2 L) :
    let U := Crude.crudeLayer .d2 I Z m
    longPrice P s U f ≤
      (∑ e ∈ bonds .d2 L Z, (if e.1 ∈ U then (1 : ℝ) else 0) * ordCost (stdSign _) e.1 e.2 f) +
      (1 / (l : ℝ) + (l : ℝ) ^ ((1 : ℝ) / 10) * l / s) *
        (∑ e ∈ bonds .d2 L Z, (if e.1 ∈ U ∧ e.2 ∈ Iᶜ ∧
        CrudeApply.cross (partCellOf P) e.1 e.2 then (1 : ℝ) else 0) * longWall l e.1 e.2 f) +
      (l : ℝ) ^ ((1 : ℝ) / 10) / s *
        (∑ x ∈ Z, (if x ∈ U then (1 : ℝ) else 0) * Crude.sigmaAt .d2 (2 * l) x f) +
      (1 / ((s : ℝ) * (l : ℝ) ^ 3) + 1 / (l : ℝ) ^ 5) *
        ∑ x ∈ Z, (if x ∈ U then (1 : ℝ) else 0) * Exclusion.siteWt f x := by
  intro U
  have hUZ : U ⊆ Z := Crude.crudeLayer_subset_right _ _ _
  have hUI : U ⊆ Iᶜ := Crude.crudeLayer_subset_compl _ _ _
  have hσ (x : Sites .d2 L) : 0 ≤ Crude.sigmaAt .d2 (2 * l) x f := Crude.sigmaAt_nonneg ..
  have hb {e : Sites .d2 L × Sites .d2 L} (he : e ∈ bonds .d2 L U) : e.1 ∈ U ∧ e.2 ∈ U :=
    Finset.mem_product.mp (Finset.mem_filter.mp he).1
  unfold longPrice
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · refine (sum_le_ind (B := bonds .d2 L Z) (q := fun e => e.1 ∈ U)
      (fun e he => ⟨Crude.bonds_mono hUZ he, (hb he).1⟩)
      fun e _ _ => Plaquette.ordCost_nonneg ..).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_filter]
    refine (sum_le_ind (B := bonds .d2 L Z) (q := fun e => e.1 ∈ U ∧ e.2 ∈ Iᶜ ∧
      CrudeApply.cross (partCellOf P) e.1 e.2) (fun e he => ?_)
      fun e _ _ => longWall_nonneg l e.1 e.2 f).trans (le_of_eq ?_)
    · obtain ⟨he1, hw⟩ := Finset.mem_filter.mp he
      exact ⟨Crude.bonds_mono hUZ he1, (hb he1).1, hUI (hb he1).2, hw⟩
    · exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sum_le_ind (B := Z) (q := fun x => x ∈ U) (fun x hx => ⟨hUZ hx, hx⟩)
      fun x _ _ => hσ x).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Crude.occupation_eq_sum_siteWt]
    refine (sum_le_ind (B := Z) (q := fun x => x ∈ U) (fun x hx => ⟨hUZ hx, hx⟩)
      fun x _ _ => Crude.siteWt_nonneg f x).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp

lemma layer_arith {Cg M q ς ρ l t σ k n : ℝ} (hCg : 0 ≤ Cg) (hq : 0 < q) (hς : 0 < ς)
    (hM : 0 < M) (hρ : ς * M ≤ ρ) (hl : 1 ≤ l) (ht : 0 ≤ t) (htl : t ≤ l) (hσ : 0 ≤ σ)
    (hk : 0 ≤ k) (hn : 0 ≤ n) :
    Cg * (5 * M) / q * k +
        (1 / l + t * l / ρ) *
          (Cg * (5 * M) / (q * l) * (2 * k + 8 * n / l ^ 4 + 32 * σ * l ^ 2 * k)) +
        t / ρ * (Cg * (5 * M) / q * (4 * σ * l ^ 2 * k)) +
        (1 / (ρ * l ^ 3) + 1 / l ^ 5) * (Cg * (5 * M) / q * n) ≤
      5 * Cg * (9 + 36 * σ) / q *
        (M * k + t * l ^ 2 / ς * k + M / l ^ 5 * n + 1 / (ς * l ^ 3) * n) := by
  have hl0 : 0 < l := by linarith
  have hςM : 0 < ς * M := by positivity
  have hρ0 : 0 < ρ := by linarith
  have hMρ : M / ρ ≤ 1 / ς := by
    rw [div_le_div_iff₀ hρ0 hς]; linarith
  have hl2 : 1 ≤ l ^ 2 := one_le_pow₀ hl
  have e1 : 1 / l ^ 2 * (2 * k) ≤ 2 * k := by
    have : 1 / l ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hl2
    nlinarith
  have hMk : 0 ≤ M * k := by positivity
  have a1 : M * (1 / l ^ 2 * (2 * k)) ≤ 2 * (M * k) := by
    have := mul_le_mul_of_nonneg_left e1 hM.le
    linarith
  have a2 : M / ρ * (t * (4 * σ * l ^ 2 * k)) ≤ 1 / ς * (t * (4 * σ * l ^ 2 * k)) :=
    mul_le_mul_of_nonneg_right hMρ (by positivity)
  have a3 : M / ρ * (1 / l ^ 3 * n) ≤ 1 / ς * (1 / l ^ 3 * n) :=
    mul_le_mul_of_nonneg_right hMρ (by positivity)
  set A := M * k with hA
  set B := t * l ^ 2 / ς * k with hB
  set D := M / l ^ 5 * n with hD
  have a5 : M / l ^ 6 * n ≤ D := by
    rw [hD]
    refine mul_le_mul_of_nonneg_right ?_ hn
    exact div_le_div_of_nonneg_left hM.le (by positivity) (pow_le_pow_right₀ hl (by norm_num))
  set E := 1 / (ς * l ^ 3) * n with hE
  have hB0 : 0 ≤ B := by positivity
  have hD0 : 0 ≤ D := by positivity
  have hE0 : 0 ≤ E := by positivity
  have a4 : M / ρ * (t * (2 * k + 8 * n / l ^ 4 + 32 * σ * l ^ 2 * k)) ≤
      (2 + 32 * σ) * B + 8 * E := by
    have g1 : M / ρ * (t * (2 * k + 8 * n / l ^ 4 + 32 * σ * l ^ 2 * k)) ≤
        1 / ς * (t * (2 * k + 8 * n / l ^ 4 + 32 * σ * l ^ 2 * k)) :=
      mul_le_mul_of_nonneg_right hMρ (by positivity)
    have g2 : t * (2 * k) ≤ 2 * (t * l ^ 2 * k) := by
      have h0 : t * k ≤ t * k * l ^ 2 := le_mul_of_one_le_right (by positivity) hl2
      linarith
    have g3 : t * (8 * n / l ^ 4) ≤ 8 * (1 / l ^ 3 * n) := by
      have h0 : t / l ^ 4 ≤ 1 / l ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : t * l ^ 3 ≤ l * l ^ 3 := mul_le_mul_of_nonneg_right htl (by positivity)
        linarith [pow_succ l 3]
      have h2 := mul_le_mul_of_nonneg_right h0 (by positivity : 0 ≤ 8 * n)
      have h3 : t * (8 * n / l ^ 4) = t / l ^ 4 * (8 * n) := by ring
      rw [h3]; linarith
    have g4 : t * (2 * k + 8 * n / l ^ 4 + 32 * σ * l ^ 2 * k) ≤
        (2 + 32 * σ) * (t * l ^ 2 * k) + 8 * (1 / l ^ 3 * n) := by
      have h0 : t * (2 * k + 8 * n / l ^ 4 + 32 * σ * l ^ 2 * k) =
          t * (2 * k) + t * (8 * n / l ^ 4) + 32 * σ * (t * l ^ 2 * k) := by ring
      rw [h0]; linarith
    refine g1.trans ((mul_le_mul_of_nonneg_left g4 (by positivity)).trans (le_of_eq ?_))
    rw [hB, hE]; field_simp
  have hsum : M * k + M * (1 / l ^ 2 * (2 * k)) + 8 * (M / l ^ 6 * n) + 32 * σ * (M * k) +
      M / ρ * (t * (2 * k + 8 * n / l ^ 4 + 32 * σ * l ^ 2 * k)) +
      M / ρ * (t * (4 * σ * l ^ 2 * k)) + M / ρ * (1 / l ^ 3 * n) + D ≤
      (9 + 36 * σ) * (A + B + D + E) := by
    have b2 : 1 / ς * (t * (4 * σ * l ^ 2 * k)) = 4 * σ * B := by rw [hB]; field_simp
    have b3 : 1 / ς * (1 / l ^ 3 * n) = E := by rw [hE]; field_simp
    rw [b2] at a2
    rw [b3] at a3
    have c1 : 0 ≤ σ * A := by positivity
    have c2 : 0 ≤ σ * B := by positivity
    have c3 : 0 ≤ σ * D := by positivity
    have c4 : 0 ≤ σ * E := by positivity
    nlinarith
  calc _ = 5 * Cg / q * (M * k + M * (1 / l ^ 2 * (2 * k)) + 8 * (M / l ^ 6 * n) + 32 * σ * (M * k) +
      M / ρ * (t * (2 * k + 8 * n / l ^ 4 + 32 * σ * l ^ 2 * k)) +
      M / ρ * (t * (4 * σ * l ^ 2 * k)) + M / ρ * (1 / l ^ 3 * n) + D) := by
        rw [hD]; field_simp; ring
    _ ≤ 5 * Cg / q * ((9 + 36 * σ) * (A + B + D + E)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- **One dyadic layer in the mean**. -/
theorem layer_mean (hlong : LongBound) : ∃ C₃ C : ℝ, 1 ≤ C₃ ∧ 0 < C ∧ ∃ l₀ : ℕ, 1 ≤ l₀ ∧
    ∀ (R ς M : ℝ) (q l p kc L : ℕ) [NeZero L] [NeZero p] (hq : 2 ≤ q), 0 < R → l₀ ≤ l → 0 < ς →
      1280 * C₃ * ς ≤ 1 → C₃ * l ≤ ς * M → ς * M ≤ 8 * ((2 ^ kc : ℕ) : ℝ) → 1000 * l ≤ q →
      M + 2 * Crude.sigmaRadius .d2 * l ≤ q → q ∣ L → 2 ^ kc ∣ L → CellParams L p l →
      ∀ S_O : Finset (Sites .d2 L), S_O ⊆ corners .d2 L q →
      ∀ Q ∈ corners .d2 L q, ∀ f : Wave .d2 L,
        (section8JointLaw2D hq p l).mean (fun s =>
          ∑ e ∈ layerBonds (surf p l (S_O.biUnion (cube q)) s) (cube q Q) M,
            gradAt s.2 (surf p l (S_O.biUnion (cube q)) s) ς kc f e.1 e.2) ≤
          C / q * (M * kinetic .d2 (Absorb.fiveCube .d2 L q Q) f +
            (l : ℝ) ^ ((1 : ℝ) / 10) * (l : ℝ) ^ 2 / ς *
              kinetic .d2 (Absorb.fiveCube .d2 L q Q) f +
            M / (l : ℝ) ^ 5 * occupation .d2 (Absorb.fiveCube .d2 L q Q) f +
            1 / (ς * (l : ℝ) ^ 3) * occupation .d2 (Absorb.fiveCube .d2 L q Q) f) := by
  obtain ⟨C₃, C, hC₃, hC, l₀, hl₀1, hpt⟩ := layer_point hlong
  have hCg : 0 < CrudeApply.geoConst .d2 2 := by
    unfold CrudeApply.geoConst; norm_num [Dim.toNat]
  have hσ : 0 ≤ Crude.sigmaConst .d2 := (Crude.sigmaConst_pos .d2).le
  set Cg := CrudeApply.geoConst .d2 2
  refine ⟨C₃, C * (5 * Cg * (9 + 36 * Crude.sigmaConst .d2)), hC₃, by positivity, l₀, hl₀1, ?_⟩
  intro R ς M q l p kc L _ _ hq hR0 hl₀ hς hςC hlM hMkc hlq hsupp hqL hkc hp S_O hS Q hQ f
  have hl1 : 1 ≤ l := hl₀1.trans hl₀
  have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hl0 : (0 : ℝ) < l := by linarith
  have hq0 : 0 < q := by omega
  have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hqL' : q ≤ L := Nat.le_of_dvd (NeZero.pos L) hqL
  have hqL'' : (q : ℝ) ≤ L := by exact_mod_cast hqL'
  have h2l : 2 * l ≤ L := by omega
  have hςM : 1 ≤ ς * M := by nlinarith
  have hM0 : 0 < M := by
    by_contra h
    push Not at h
    nlinarith
  have hσr : 0 ≤ Crude.sigmaRadius .d2 * l := mul_nonneg (Crude.sigmaRadius_pos .d2).le hl0.le
  have hML : M ≤ L := by linarith
  have hs₁ : 0 < (q : ℝ) / R := div_pos hq0' hR0
  have hsR : (q : ℝ) / R * R = q := div_mul_cancel₀ _ hR0.ne'
  set π := section8JointLaw2D (L := L) hq p l
  let J : Draw L q p l → Region .d2 L := surf p l (S_O.biUnion (cube q))
  have hgeo : Crude.SurfaceCellLaw .d2 π J (fun s => CrudeApply.cross (partCellOf s.2)) Cg
    ((q : ℝ) / R) R l := cell_law hR0 hq hp hqL (by omega) hS
  let Z : Region .d2 L := thicken .d2 M (cube q Q)
  set W := Absorb.fiveCube .d2 L q Q
  have hZW : thicken .d2 (Crude.sigmaRadius .d2 * ((2 * l : ℕ) : ℝ)) Z ⊆ W := by
    refine (Crude.thicken_thicken_subset _).trans ?_
    refine (Crude.thicken_mono (r₂ := (q : ℝ)) ?_ (Finset.Subset.refl _)).trans
      ((Crude.thicken_cube_subset_enlarged hq0 hqL hQ le_rfl).trans
        (Absorb.enlarged_subset_fiveCube hq0 hqL hQ))
    push_cast
    linarith
  have hbig : 96 * (2 * (2 * l)) + 8 * (2 * l) + 6 < L := by omega
  obtain ⟨-, h2, -, -, -, hZW'⟩ := price_sums (by omega : 1 ≤ 2 * l) hbig hZW f
  have h3 := longWall_sum hl1 hbig hZW f
  have hk0 : 0 ≤ kinetic .d2 W f := Crude.kinetic_nonneg ..
  have hn0 : 0 ≤ occupation .d2 W f := Crude.occupation_nonneg ..
  have hm0 : 0 ≤ 5 * M := by linarith
  set ρ := layerStep ς M with hρdef
  have hρ : ς * M ≤ ρ := by
    have : 16 * (ς * M) ≤ ρ := Nat.le_ceil _
    linarith
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have M1 := layer_bond_mean hgeo hs₁ hR0 Z Z hm0 (fun e => ordCost (stdSign _) e.1 e.2 f)
    (fun e => Plaquette.ordCost_nonneg ..)
  have M2 := wall_bond_mean hgeo hs₁ hR0 Z Z hm0 (fun e => longWall l e.1 e.2 f)
    (fun e => longWall_nonneg ..)
  have M3 := layer_sum_mean hgeo hs₁ hR0 Z Z hm0 (fun x => Crude.sigmaAt .d2 (2 * l) x f)
    (fun x => Crude.sigmaAt_nonneg ..)
  have M4 := layer_sum_mean hgeo hs₁ hR0 Z Z hm0 (fun x => Exclusion.siteWt f x)
    (fun x => Crude.siteWt_nonneg f x)
  rw [hsR] at M1 M2 M3 M4
  have hk1 : ∑ e ∈ bonds .d2 L Z, ordCost (stdSign _) e.1 e.2 f ≤ kinetic .d2 W f :=
    Crude.kinetic_mono hZW' f
  have hn1 : ∑ x ∈ Z, Exclusion.siteWt f x ≤ occupation .d2 W f := by
    rw [← Crude.occupation_eq_sum_siteWt]
    exact Crude.occupation_mono hZW' f
  have h2' : ∑ x ∈ Z, Crude.sigmaAt .d2 (2 * l) x f ≤
      4 * Crude.sigmaConst .d2 * (l : ℝ) ^ 2 * kinetic .d2 W f := by
    refine h2.trans (le_of_eq ?_)
    push_cast; ring
  have ht : (0 : ℝ) ≤ (l : ℝ) ^ ((1 : ℝ) / 10) := by positivity
  have htl : (l : ℝ) ^ ((1 : ℝ) / 10) ≤ l :=
    (Real.rpow_le_rpow_of_exponent_le hl1' (by norm_num)).trans (Real.rpow_one _).le
  have harith := layer_arith (Cg := Cg) (M := M) (q := q) (ς := ς) (ρ := ρ) (l := l)
    (t := (l : ℝ) ^ ((1 : ℝ) / 10)) (σ := Crude.sigmaConst .d2) (k := kinetic .d2 W f)
    (n := occupation .d2 W f) hCg.le hq0' hς hM0 hρ hl1' ht htl hσ hk0 hn0
  calc _ ≤ π.mean (fun s => C * longPrice s.2 ρ (Crude.crudeLayer .d2 (J s) Z (5 * M)) f) :=
        π.mean_le fun s _ => hpt l p kc L ς M hl₀ hς hςC hlM hMkc hML hkc hp h2l s.2 (J s)
          (surf_adapted hp h2l _ _ _) (cube q Q) f
    _ ≤ C * (Cg * (5 * M) / q * kinetic .d2 W f +
        (1 / l + (l : ℝ) ^ ((1 : ℝ) / 10) * l / ρ) *
          (Cg * (5 * M) / (q * l) * (2 * kinetic .d2 W f +
          8 * occupation .d2 W f / (l : ℝ) ^ 4 +
          32 * Crude.sigmaConst .d2 * (l : ℝ) ^ 2 * kinetic .d2 W f)) +
        (l : ℝ) ^ ((1 : ℝ) / 10) / ρ * (Cg * (5 * M) / q *
          (4 * Crude.sigmaConst .d2 * (l : ℝ) ^ 2 * kinetic .d2 W f)) +
        (1 / (ρ * (l : ℝ) ^ 3) + 1 / (l : ℝ) ^ 5) *
          (Cg * (5 * M) / q * occupation .d2 W f)) := by
        rw [π.mean_scale]
        refine mul_le_mul_of_nonneg_left ?_ hC.le
        refine (π.mean_le fun s _ => longPrice_le_ind s.2 ρ (J s) Z (5 * M) f).trans ?_
        rw [π.mean_add, π.mean_add, π.mean_add, π.mean_scale, π.mean_scale, π.mean_scale]
        refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
        · exact M1.trans (mul_le_mul_of_nonneg_left hk1 (by positivity))
        · exact mul_le_mul_of_nonneg_left
            (M2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) (by positivity)
        · exact mul_le_mul_of_nonneg_left
            (M3.trans (mul_le_mul_of_nonneg_left h2' (by positivity))) (by positivity)
        · exact mul_le_mul_of_nonneg_left
            (M4.trans (mul_le_mul_of_nonneg_left hn1 (by positivity))) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left harith hC.le
    _ = _ := by ring

end SquareTJ.CrudeGrad
