-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradNear
import Mathlib

/-!
# The mean of the near part of Lemma 5.3 (`CrudeGradNearMean`)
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

/-- Sums of the prices over the bonds of a set, by the kinetic energy and the number of holes on a
larger set. -/
lemma price_sums {l : ℕ} (hl : 1 ≤ l) (hL : 96 * (2 * l) + 8 * l + 6 < L) {Z W : Region .d2 L}
    (hZW : thicken .d2 (Crude.sigmaRadius .d2 * (l : ℝ)) Z ⊆ W) (f : Wave .d2 L) :
    ∑ e ∈ bonds .d2 L Z, (ordCost (stdSign _) e.1 e.2 f + ordCost (stdSign _) e.2 e.1 f) ≤
        2 * kinetic .d2 W f ∧
      ∑ x ∈ Z, Crude.sigmaAt .d2 l x f ≤
        Crude.sigmaConst .d2 * (l : ℝ) ^ 2 * kinetic .d2 W f ∧
      ∑ e ∈ bonds .d2 L Z, Crude.sigmaAt .d2 l e.1 f ≤
        4 * (Crude.sigmaConst .d2 * (l : ℝ) ^ 2 * kinetic .d2 W f) ∧
      ∑ e ∈ bonds .d2 L Z, Crude.sigmaAt .d2 l e.2 f ≤
        4 * (Crude.sigmaConst .d2 * (l : ℝ) ^ 2 * kinetic .d2 W f) ∧
      ∑ e ∈ bonds .d2 L Z, Exclusion.siteWt f e.1 ≤ 4 * occupation .d2 W f ∧
      Z ⊆ W := by
  have hs0 : 0 ≤ Crude.sigmaRadius .d2 * (l : ℝ) :=
    mul_nonneg (Crude.sigmaRadius_pos .d2).le (Nat.cast_nonneg l)
  have hsub : Z ⊆ W := (Crude.self_subset_thicken hs0 Z).trans hZW
  have hdim : (2 * ((Dim.d2).toNat : ℝ)) = 4 := by norm_num [Dim.toNat]
  have h2 : ∑ x ∈ Z, Crude.sigmaAt .d2 l x f ≤
      Crude.sigmaConst .d2 * (l : ℝ) ^ 2 * kinetic .d2 W f := by
    refine (Crude.sum_sigmaAt_le hl hL Z f).trans ?_
    exact mul_le_mul_of_nonneg_left (Crude.kinetic_mono hZW f)
      (mul_nonneg (Crude.sigmaConst_pos .d2).le (by positivity))
  have hσ : ∀ x ∈ Z, 0 ≤ Crude.sigmaAt .d2 l x f := fun x _ => Crude.sigmaAt_nonneg ..
  have hw : ∀ x ∈ Z, 0 ≤ Exclusion.siteWt f x := fun x _ => Crude.siteWt_nonneg f x
  refine ⟨?_, h2, ?_, ?_, ?_, hsub⟩
  · rw [Crude.sum_bonds_ordCost_symm]
    exact mul_le_mul_of_nonneg_left (Crude.kinetic_mono hsub f) (by norm_num)
  · refine (Crude.sum_bonds_fst_le Z hσ).trans ?_
    rw [hdim]
    exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  · refine (Crude.sum_bonds_snd_le Z hσ).trans ?_
    rw [hdim]
    exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  · refine (Crude.sum_bonds_fst_le Z hw).trans ?_
    rw [hdim, ← Crude.occupation_eq_sum_siteWt]
    exact mul_le_mul_of_nonneg_left (Crude.occupation_mono hsub f) (by norm_num)

/-- The sum of the wall prices over all bonds of a set. -/
lemma wallPrice_sum {l : ℕ} (hl : 1 ≤ l) (hL : 96 * (2 * l) + 8 * l + 6 < L)
    {Z W : Region .d2 L} (hZW : thicken .d2 (Crude.sigmaRadius .d2 * (l : ℝ)) Z ⊆ W)
    (f : Wave .d2 L) :
    ∑ e ∈ bonds .d2 L Z, wallPrice l e.1 e.2 f ≤
      2 * kinetic .d2 W f + 4 * occupation .d2 W f / (l : ℝ) ^ 2 +
        8 * (Crude.sigmaConst .d2 * (l : ℝ) ^ 2 * kinetic .d2 W f) := by
  obtain ⟨h1, -, h3, h4, h5, -⟩ := price_sums hl hL hZW f
  simp only [wallPrice, Finset.sum_add_distrib] at h1 ⊢
  rw [← Finset.sum_div]
  have h6 := div_le_div_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ (l : ℝ) ^ 2)
  linarith

lemma near_arith {K Cg C₅ σ a l Λ q k n : ℝ} (hK : 0 ≤ K) (hCg : 0 ≤ Cg) (hC₅ : 0 ≤ C₅)
    (ha : 0 ≤ a) (hσ : 0 ≤ σ) (hl : 1 ≤ l) (hΛ : 1 ≤ Λ) (hq : 0 < q) (hk : 0 ≤ k) (hn : 0 ≤ n) :
    K * (Cg * (C₅ * l) / q * (2 * k) + Cg * a * Λ / q * (σ * l ^ 2 * k) +
        Cg / l * (a * Λ / q + 2 * C₅ / q) *
          (2 * k + 4 * n / l ^ 2 + 8 * (σ * l ^ 2 * k))) ≤
      K * Cg * (2 * C₅ + a * σ + (a + 2 * C₅) * (6 + 8 * σ)) / q *
        (l ^ 2 * Λ * k + Λ / l ^ 3 * n) := by
  have hl0 : 0 < l := by linarith
  have hl2 : l ≤ l ^ 2 := by nlinarith
  set X := l ^ 2 * Λ * k with hX
  set Y := Λ / l ^ 3 * n with hY
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hkX : k ≤ X := by
    have : 1 ≤ l ^ 2 * Λ := by nlinarith
    calc k = 1 * k := (one_mul k).symm
      _ ≤ l ^ 2 * Λ * k := mul_le_mul_of_nonneg_right this hk
  have h1 : C₅ * l * (2 * k) ≤ 2 * C₅ * X := by
    have : l * k ≤ X := by
      refine mul_le_mul_of_nonneg_right ?_ hk
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hC₅]
  have h2 : a * Λ * (σ * l ^ 2 * k) = a * σ * X := by rw [hX]; ring
  have h3 : 1 / l * (a * Λ + 2 * C₅) * (2 * k + 4 * n / l ^ 2 + 8 * (σ * l ^ 2 * k)) ≤
      (a + 2 * C₅) * (6 + 8 * σ) * (X + Y) := by
    have g1 : a * Λ + 2 * C₅ ≤ (a + 2 * C₅) * Λ := by nlinarith
    have g2 : 1 / l * Λ * (2 * k + 4 * n / l ^ 2 + 8 * (σ * l ^ 2 * k)) ≤
        (6 + 8 * σ) * (X + Y) := by
      have e1 : 1 / l * Λ * (4 * n / l ^ 2) = 4 * Y := by rw [hY]; field_simp
      have e2 : 1 / l * Λ * (2 * k) ≤ 2 * X := by
        have : 1 / l ≤ l ^ 2 := by
          rw [div_le_iff₀ hl0]; nlinarith [mul_pos hl0 hl0]
        calc 1 / l * Λ * (2 * k) ≤ l ^ 2 * Λ * (2 * k) := by gcongr
          _ = 2 * X := by rw [hX]; ring
      have e3 : 1 / l * Λ * (8 * (σ * l ^ 2 * k)) ≤ 8 * σ * X := by
        have : 1 / l ≤ 1 := by rw [div_le_iff₀ hl0]; linarith
        calc 1 / l * Λ * (8 * (σ * l ^ 2 * k)) ≤ 1 * Λ * (8 * (σ * l ^ 2 * k)) := by gcongr
          _ = 8 * σ * X := by rw [hX]; ring
      have : 0 ≤ σ * Y := by positivity
      rw [mul_add, mul_add, e1]
      nlinarith
    calc _ ≤ 1 / l * ((a + 2 * C₅) * Λ) * (2 * k + 4 * n / l ^ 2 + 8 * (σ * l ^ 2 * k)) := by
          gcongr
      _ = (a + 2 * C₅) * (1 / l * Λ * (2 * k + 4 * n / l ^ 2 + 8 * (σ * l ^ 2 * k))) := by ring
      _ ≤ (a + 2 * C₅) * ((6 + 8 * σ) * (X + Y)) :=
          mul_le_mul_of_nonneg_left g2 (by positivity)
      _ = _ := by ring
  have hsum : C₅ * l * (2 * k) + a * Λ * (σ * l ^ 2 * k) +
      1 / l * (a * Λ + 2 * C₅) * (2 * k + 4 * n / l ^ 2 + 8 * (σ * l ^ 2 * k)) ≤
      (2 * C₅ + a * σ + (a + 2 * C₅) * (6 + 8 * σ)) * (X + Y) := by
    have p1 : 0 ≤ C₅ * Y := by positivity
    have p2 : 0 ≤ a * σ * Y := by positivity
    rw [h2]
    linarith
  calc _ = K * Cg / q * (C₅ * l * (2 * k) + a * Λ * (σ * l ^ 2 * k) +
        1 / l * (a * Λ + 2 * C₅) * (2 * k + 4 * n / l ^ 2 + 8 * (σ * l ^ 2 * k))) := by
        field_simp
    _ ≤ K * Cg / q * ((2 * C₅ + a * σ + (a + 2 * C₅) * (6 + 8 * σ)) * (X + Y)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- **Lemma 5.3, part (a)**: the bonds with `r(x) ≤ C₄ l`, in the mean. -/
theorem near_mean {ς : ℝ} (hς : 0 < ς) (hς6 : ς ≤ 1 / 6) {C₄ : ℝ} (hC₄ : 0 ≤ C₄) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (q l p kc L : ℕ) [NeZero L] [NeZero p] (hq : 2 ≤ q),
      3 ≤ R → 5 ≤ l → 1000 * l ≤ q → (pathRadius C₄ + Crude.sigmaRadius .d2) * l ≤ q →
      pathRadius C₄ * l ≤ R → ς * (pathRadius C₄ * l) ≤ ((2 ^ kc : ℕ) : ℝ) →
      q ∣ L → 2 ^ kc ∣ L → CellParams L p l →
      ∀ S_O : Finset (Sites .d2 L), S_O ⊆ corners .d2 L q →
      ∀ Q ∈ corners .d2 L q, ∀ f : Wave .d2 L,
        (section8JointLaw2D hq p l).mean (fun s =>
          ∑ e ∈ Crude.nearSurfaceBonds .d2 L (surf p l (S_O.biUnion (cube q)) s) (cube q Q) (C₄ * l),
            gradAt s.2 (surf p l (S_O.biUnion (cube q)) s) ς kc f e.1 e.2) ≤
          C / q * ((l : ℝ) ^ 2 * Real.log R * kinetic .d2 (Absorb.fiveCube .d2 L q Q) f +
            Real.log R / (l : ℝ) ^ 3 * occupation .d2 (Absorb.fiveCube .d2 L q Q) f) := by
  obtain ⟨K, hK, hpt⟩ := near_point
  have hCg : 0 ≤ CrudeApply.geoConst .d2 2 := by unfold CrudeApply.geoConst; positivity
  have hσ : 0 ≤ Crude.sigmaConst .d2 := (Crude.sigmaConst_pos .d2).le
  have hC5 := le_pathRadius hC₄
  set C₅ := pathRadius C₄ with hC₅
  set Cg := CrudeApply.geoConst .d2 2
  have hC50 : 0 ≤ C₅ := by linarith
  refine ⟨K * Cg * (2 * C₅ + 20 / ς * Crude.sigmaConst .d2 +
    (20 / ς + 2 * C₅) * (6 + 8 * Crude.sigmaConst .d2)) + 1, by positivity, ?_⟩
  intro R q l p kc L _ _ hq hR hl hlq hsupp hlR hkcl hqL hkc hp S_O hS Q hQ f
  have hR0 : 0 < R := by linarith
  have hq0 : 0 < q := by omega
  have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hqL' : q ≤ L := Nat.le_of_dvd (NeZero.pos L) hqL
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (by omega : 1 ≤ l)
  have h2l : 2 * l < L := by omega
  have hs₁ : 0 < (q : ℝ) / R := div_pos hq0' hR0
  have hsR : (q : ℝ) / R * R = q := div_mul_cancel₀ _ hR0.ne'
  set π := section8JointLaw2D (L := L) hq p l
  let J : Draw L q p l → Region .d2 L := surf p l (S_O.biUnion (cube q))
  have hgeo : Crude.SurfaceCellLaw .d2 π J (fun s => CrudeApply.cross (partCellOf s.2)) Cg
    ((q : ℝ) / R) R l := cell_law hR0 hq hp hqL (by omega) hS
  let m : ℝ := C₅ * l
  have hm0 : 0 < m := by have : 0 < C₅ := by linarith
                         positivity
  let Z : Region .d2 L := thicken .d2 m (cube q Q)
  set W := Absorb.fiveCube .d2 L q Q
  have hZW : thicken .d2 (Crude.sigmaRadius .d2 * (l : ℝ)) Z ⊆ W := by
    refine (Crude.thicken_thicken_subset _).trans ?_
    refine (Crude.thicken_mono (r₂ := (q : ℝ)) ?_ (Finset.Subset.refl _)).trans
      ((Crude.thicken_cube_subset_enlarged hq0 hqL hQ le_rfl).trans
        (Absorb.enlarged_subset_fiveCube hq0 hqL hQ))
    change Crude.sigmaRadius .d2 * l + C₅ * l ≤ q
    linarith
  have hbig : 96 * (2 * l) + 8 * l + 6 < L := by omega
  obtain ⟨h1, h2, -, -, -, -⟩ := price_sums (by omega : 1 ≤ l) hbig hZW f
  have h3 := wallPrice_sum (by omega : 1 ≤ l) hbig hZW f
  have hk0 : 0 ≤ kinetic .d2 W f := Crude.kinetic_nonneg ..
  have hn0 : 0 ≤ occupation .d2 W f := Crude.occupation_nonneg ..
  have hΛ : 1 ≤ Real.log R := by
    rw [Real.le_log_iff_exp_le hR0]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hR
  -- the three means
  let ζ' : ℝ := m / (5 * R)
  have hζR : ζ' * R = m / 5 := by simp only [ζ']; field_simp
  have hζ0 : 0 < ζ' := by positivity
  have hζ1 : ζ' ≤ 1 := by
    simp only [ζ']; rw [div_le_one (by positivity)]
    have : m ≤ R := hlR
    linarith
  have hkc' : ς * ζ' * R < ((2 ^ (kc + 1) : ℕ) : ℝ) := by
    have h0 : (0 : ℝ) < ((2 ^ kc : ℕ) : ℝ) := by positivity
    have h1' : ((2 ^ (kc + 1) : ℕ) : ℝ) = 2 * ((2 ^ kc : ℕ) : ℝ) := by push_cast; ring
    rw [mul_assoc, hζR, h1']
    have h2' : ς * m ≤ ((2 ^ kc : ℕ) : ℝ) := hkcl
    nlinarith
  have hm6 : m ≤ 6 * ζ' * R := by rw [mul_assoc, hζR]; linarith
  have M1 := layer_bond_mean hgeo hs₁ hR0 Z Z hm0.le
    (fun e => ordCost (stdSign _) e.1 e.2 f + ordCost (stdSign _) e.2 e.1 f)
    (fun e => ordPair_nonneg _ _ f)
  have M2 := mean_sum_le π Z
    (fun s x => if x ∈ Crude.crudeLayer .d2 (J s) Z m then 1 / Whitney.whitneyScale ς kc (J s) x
      else 0) (fun x => Crude.sigmaAt .d2 l x f) (fun x _ => Crude.sigmaAt_nonneg ..)
    (fun x _ => Crude.mean_inv_whitneyScale_le π J Z hgeo.C_geo_nonneg hs₁ hς hζ0 hζ1 hR hkc'
      hm0.le hm6 (hgeo.layer_prob x))
  have M3 := mean_sum_le π (bonds .d2 L Z)
    (fun s e => if e.1 ∈ Crude.crudeLayer .d2 (J s) Z m ∧ e.2 ∈ (J s)ᶜ ∧
        CrudeApply.cross (partCellOf s.2) e.1 e.2
      then 1 / Whitney.whitneyScale ς kc (J s) e.1 + 1 / (l : ℝ) else 0)
    (fun e => wallPrice l e.1 e.2 f) (fun e _ => wallPrice_nonneg l _ _ f)
    (fun e he => Crude.mean_wall_weight_le π J (fun s => CrudeApply.cross (partCellOf s.2)) Z
      hgeo.C_geo_nonneg hs₁ (by omega) hς hζ0 hζ1 hR hkc' hm0.le hm6
      (hgeo.wall_prob e.1 e.2 (Finset.mem_filter.mp he).2))
  rw [hsR] at M1 M2 M3
  have hc3 : Cg / l * (20 / ς * Real.log R / q + 6 * ζ' / ((q : ℝ) / R * l)) ≤
      Cg / l * (20 / ς * Real.log R / q + 2 * C₅ / q) := by
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
    have he : 6 * ζ' / ((q : ℝ) / R * l) = 6 / 5 * C₅ / q := by
      simp only [ζ', m]; field_simp
    rw [he]
    exact div_le_div_of_nonneg_right (by linarith) hq0'.le
  have hmain := near_arith (K := K) (Cg := Cg) (C₅ := C₅) (σ := Crude.sigmaConst .d2)
    (a := 20 / ς) (l := l) (Λ := Real.log R) (q := q) (k := kinetic .d2 W f)
    (n := occupation .d2 W f) (by linarith) hCg hC50 (by positivity) hσ hl1 hΛ hq0' hk0 hn0
  have hX : 0 ≤ (l : ℝ) ^ 2 * Real.log R * kinetic .d2 W f +
      Real.log R / (l : ℝ) ^ 3 * occupation .d2 W f := by positivity
  calc _ ≤ _ := π.mean_le fun s _ => hpt s.2 (J s) hp hl h2l
          (surf_adapted hp h2l.le _ _ _) hkc hς hς6 hC₄ (cube q Q) f
    _ ≤ K * (Cg * (C₅ * l) / q * (2 * kinetic .d2 W f) +
        Cg * (20 / ς) * Real.log R / q * (Crude.sigmaConst .d2 * (l : ℝ) ^ 2 * kinetic .d2 W f) +
        Cg / l * (20 / ς * Real.log R / q + 2 * C₅ / q) *
          (2 * kinetic .d2 W f + 4 * occupation .d2 W f / (l : ℝ) ^ 2 +
            8 * (Crude.sigmaConst .d2 * (l : ℝ) ^ 2 * kinetic .d2 W f))) := by
        rw [π.mean_scale, π.mean_add, π.mean_add]
        refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) (by linarith)
        · exact M1.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
        · refine M2.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
          ring
        · refine M3.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_)
          refine mul_le_mul_of_nonneg_right hc3 ?_
          positivity
    _ ≤ _ := hmain
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hX
        exact div_le_div_of_nonneg_right (by linarith) hq0'.le

end SquareTJ.CrudeGrad
