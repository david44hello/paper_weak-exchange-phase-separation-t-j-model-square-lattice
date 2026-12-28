-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.PartitionQbar2D
public import SquareTJ.CubeColoring2D
public import WeakExchange.ExteriorSupport
import Mathlib

/-!
# Step 4 Many-Body Partition-of-Unity IMS & Concrete Cutoff Construction (`SquareTJ.PartitionKinetic2D`)

Complements `SquareTJ.PartitionQbar2D` and `SquareTJ.CubeColoring2D` to complete the geometric
and analytical Step 4 localization of **Proposition 7.2 (`prop:reduction2`)** on `Sites .d2 L`:

1. `ims_norm_sq_finset` & `weightedKinetic_partition_unity_2d`: exact finite-partition IMS
   identity and two-sided localization bound for `weightedKinetic .d2 R` on `TJConf (Sites .d2 L)`:
   `|(∑ j, weightedKinetic .d2 R (fun x => φ x * χ j x) f) - weightedKinetic .d2 R φ f| ≤ 2 * R² * B_lip * occupation .d2 S₃ f`.
2. `step4_select_7q_separated_cubes`: explicit `441`-coloring (`21 × 21`) of `corners .d2 L q`
   extracting `A' ⊆ A` with pairwise separation `7 * q ≤ torusMaxDist Q₁ Q₂` and
   `(1 / 441) * ∑_{Q ∈ A} w Q ≤ ∑_{Q ∈ A'} w Q`.
3. `step4Chi`: concrete `sin`/`cos` partition of unity on `Option A'` (`some Q => psiTildeHot q (fiveCube Q)`,
   `none => psiHot q (A'.biUnion fiveCube)`) satisfying `∑ j, (χ j x)² = 1`, `χ (some Q) = 1` on `5Q`,
   constancy outside `S₃ = (A'.biUnion (neighborhood .d2 q 5)).biUnion (cube q)`, and
   `∑ j, (χ j x - χ j y)² ≤ 48 * t² / q²` whenever `torusMaxDist x y ≤ t`.
4. `step4_qbar_and_kinetic_localization_2d`: simultaneously localizes both `Pair.qbar` and
   `weightedKinetic .d2 R` onto `A'` + remainder `none` with error `≤ (96 / s₁²) * localTrace / occupation` on `S₃`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.PartitionKinetic2D

open WeakExchange
open SquareTJ.PartitionQbar2D SquareTJ.CubeColoring2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators InnerProductSpace

/-! ### Part 1: Finite-partition IMS identity and `weightedKinetic` localization -/

section FiniteIMS

open WeakExchange.Outside

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact finite-partition IMS identity in any real inner product space:
if `∑ j, (a j)² = 1` and `∑ j, (b j)² = 1`, then
`∑ j, ‖b j • u - a j • w‖² = ‖u - w‖² + (∑ j, (b j - a j)²) * ⟪u, w⟫_ℝ`. -/
lemma ims_norm_sq_finset {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (ha : ∑ j : ι, a j ^ 2 = 1) (hb : ∑ j : ι, b j ^ 2 = 1) (u w : H) :
    ∑ j : ι, ‖b j • u - a j • w‖ ^ 2 =
      ‖u - w‖ ^ 2 + (∑ j : ι, (b j - a j) ^ 2) * ⟪u, w⟫_ℝ := by
  have hterm : ∀ j : ι, ‖b j • u - a j • w‖ ^ 2 =
      b j ^ 2 * ‖u‖ ^ 2 + a j ^ 2 * ‖w‖ ^ 2 - 2 * (b j * a j) * ⟪u, w⟫_ℝ := fun j => by
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have hgrad : ∑ j : ι, (b j - a j) ^ 2 = 2 - 2 * ∑ j : ι, b j * a j := by
    have hsub : ∀ j : ι, (b j - a j) ^ 2 = b j ^ 2 + a j ^ 2 - 2 * (b j * a j) := fun _ => by ring
    simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ha, hb]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ha, hb, norm_sub_sq_real]
  rw [hgrad]
  ring

/-- Two-sided finite-partition IMS bound in any real inner product space. -/
lemma abs_ims_norm_sq_finset_sub_le {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (ha : ∑ j : ι, a j ^ 2 = 1) (hb : ∑ j : ι, b j ^ 2 = 1) (u w : H) :
    |(∑ j : ι, ‖b j • u - a j • w‖ ^ 2) - ‖u - w‖ ^ 2| ≤
      (1 / 2 : ℝ) * (∑ j : ι, (b j - a j) ^ 2) * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
  rw [ims_norm_sq_finset ha hb u w, add_sub_cancel_left, abs_mul]
  have hgrad_nn : 0 ≤ ∑ j : ι, (b j - a j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [abs_of_nonneg hgrad_nn]
  have hcs : |⟪u, w⟫_ℝ| ≤ (1 / 2 : ℝ) * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
    have h1 := abs_real_inner_le_norm u w
    nlinarith [sq_nonneg (‖u‖ - ‖w‖)]
  have hm := mul_le_mul_of_nonneg_left hcs hgrad_nn
  linarith only [hm]

private lemma holeSign_sq_eq_one_2d {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (u v : V) (η : TJConf V) :
    holeSign s u v η ^ 2 = 1 := by
  unfold holeSign
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun z _ => ?_
  calc
    (s.sgn z u * s.sgn z v) ^ 2 = (s.sgn z u * s.sgn z u) * (s.sgn z v * s.sgn z v) := by ring
    _ = 1 * 1 := by rw [s.sq_one, s.sq_one]
    _ = 1 := one_mul 1

omit [InnerProductSpace ℝ H] in
private lemma sum_hop_self_le {V : Type*} [Fintype V] [DecidableEq V]
    (x y : V) (f : TJConf V → H) :
    (∑ η, if η x = none ∧ η y ≠ none then ‖f η‖ ^ 2 else 0) ≤ siteOccupation x f := by
  unfold siteOccupation
  refine Finset.sum_le_sum fun η _ => ?_
  by_cases hx : η x = none <;> by_cases hy : η y = none <;> simp [hx, hy]

omit [InnerProductSpace ℝ H] in
private lemma sum_hop_swap_le {V : Type*} [Fintype V] [DecidableEq V]
    (x y : V) (f : TJConf V → H) :
    (∑ η, if η x = none ∧ η y ≠ none then ‖f (swapAt x y η)‖ ^ 2 else 0) ≤ siteOccupation y f := by
  have hinv : Function.Involutive (swapAt x y : TJConf V → TJConf V) :=
    CubeTrial.swapAt_swapAt x y
  calc
    (∑ η, if η x = none ∧ η y ≠ none then ‖f (swapAt x y η)‖ ^ 2 else 0)
      = ∑ ζ, if (swapAt x y ζ) x = none ∧ (swapAt x y ζ) y ≠ none then
          ‖f (swapAt x y (swapAt x y ζ))‖ ^ 2 else 0 :=
        (Equiv.sum_comp hinv.toPerm _).symm
    _ = ∑ ζ, if ζ y = none ∧ ζ x ≠ none then ‖f ζ‖ ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun ζ _ => ?_
        rw [hinv ζ, Compare.swapAt_left, Compare.swapAt_right]
    _ ≤ siteOccupation y f := sum_hop_self_le y x f

/-- **Two-sided finite-partition IMS bound for `weightedKinetic .d2 R` on `TJConf (Sites .d2 L)`**:
for any finite partition of unity `χ : ι → Sites .d2 L → ℝ` (`∑ j, (χ j x)² = 1`) constant
across bonds outside `S₃` and satisfying `∑ j, (χ j y - χ j x)² ≤ B_lip` on adjacent sites,
and any `|φ| ≤ 1`:
`|(∑ j, weightedKinetic .d2 R (fun x => φ x * χ j x) f) - weightedKinetic .d2 R φ f| ≤ 2 * R² * B_lip * occupation .d2 S₃ f`. -/
theorem weightedKinetic_partition_unity_2d {L : ℕ} [NeZero L] {ι : Type*} [Fintype ι]
    (R : ℝ) {B_lip : ℝ} (hB : 0 ≤ B_lip) (S₃ : Region .d2 L)
    (φ : Sites .d2 L → ℝ) (hφ : ∀ x, |φ x| ≤ 1)
    (χ : ι → Sites .d2 L → ℝ) (hsum : ∀ x : Sites .d2 L, ∑ j : ι, (χ j x) ^ 2 = 1)
    (hconst : ∀ x, x ∉ S₃ → ∀ y, (torusGraph Dim.d2.toNat L).Adj x y → ∀ j : ι, χ j y = χ j x)
    (hlip : ∀ x y : Sites .d2 L, (torusGraph Dim.d2.toNat L).Adj x y →
      ∑ j : ι, (χ j y - χ j x) ^ 2 ≤ B_lip)
    (f : TJConf (Sites .d2 L) → H) :
    |(∑ j : ι, weightedKinetic .d2 R (fun x => φ x * χ j x) f) - weightedKinetic .d2 R φ f| ≤
      2 * R ^ 2 * B_lip * occupation .d2 S₃ f := by
  have hφ_sq : ∀ x, φ x ^ 2 ≤ 1 := fun x => by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hφ x)
  have hbond : ∀ e ∈ bonds .d2 L Finset.univ,
      |(∑ j : ι, weightedOrdCost (stdSign _) (fun x => φ x * χ j x) e.1 e.2 f) -
        weightedOrdCost (stdSign _) φ e.1 e.2 f| ≤
      (1 / 4 : ℝ) * (∑ j : ι, (χ j e.2 - χ j e.1) ^ 2) *
        (siteOccupation e.2 f + siteOccupation e.1 f) := by
    intro e _
    rcases e with ⟨x, y⟩
    have hdiff_eq : (∑ j : ι, weightedOrdCost (stdSign _) (fun z => φ z * χ j z) x y f) -
        weightedOrdCost (stdSign _) φ x y f =
        ∑ η : TJConf (Sites .d2 L),
          if η x = none ∧ η y ≠ none then
            (1 / 2 : ℝ) *
              ((∑ j : ι, ‖(φ y * χ j y) • f (swapAt x y η) -
                  ((φ x * χ j x) * holeSign (stdSign _) x y η) • f η‖ ^ 2) -
               ‖φ y • f (swapAt x y η) - (φ x * holeSign (stdSign _) x y η) • f η‖ ^ 2)
          else 0 := by
      unfold weightedOrdCost
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun η _ => ?_
      by_cases hx : η x = none
      · by_cases hy : η y = none
        · simp only [hx, hy, ↓reduceIte, ne_eq, not_true_eq_false, and_false]
          have hsq : ∑ j : ι, (φ x * χ j x) ^ 2 * ‖f η‖ ^ 2 = φ x ^ 2 * ‖f η‖ ^ 2 := by
            have h1 : ∀ j : ι, (φ x * χ j x) ^ 2 * ‖f η‖ ^ 2 =
                (χ j x) ^ 2 * (φ x ^ 2 * ‖f η‖ ^ 2) := fun _ => by ring
            simp_rw [h1, ← Finset.sum_mul, hsum x, one_mul]
          linarith
        · have hxy : η x = none ∧ η y ≠ none := ⟨hx, hy⟩
          rw [ite_eq_left hxy]
          simp only [hx, hy, ↓reduceIte]
          rw [← Finset.mul_sum, ← mul_sub]
      · simp [hx]
    rw [hdiff_eq]
    have hgrad_nn : 0 ≤ ∑ j : ι, (χ j y - χ j x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc
      |∑ η : TJConf (Sites .d2 L),
          if η x = none ∧ η y ≠ none then
            (1 / 2 : ℝ) *
              ((∑ j : ι, ‖(φ y * χ j y) • f (swapAt x y η) -
                  ((φ x * χ j x) * holeSign (stdSign _) x y η) • f η‖ ^ 2) -
               ‖φ y • f (swapAt x y η) - (φ x * holeSign (stdSign _) x y η) • f η‖ ^ 2)
          else 0|
        ≤ ∑ η : TJConf (Sites .d2 L),
            |if η x = none ∧ η y ≠ none then
              (1 / 2 : ℝ) *
                ((∑ j : ι, ‖(φ y * χ j y) • f (swapAt x y η) -
                    ((φ x * χ j x) * holeSign (stdSign _) x y η) • f η‖ ^ 2) -
                 ‖φ y • f (swapAt x y η) - (φ x * holeSign (stdSign _) x y η) • f η‖ ^ 2)
            else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ η : TJConf (Sites .d2 L),
            (1 / 4 : ℝ) * (∑ j : ι, (χ j y - χ j x) ^ 2) *
              ((if η x = none ∧ η y ≠ none then ‖f (swapAt x y η)‖ ^ 2 else 0) +
               (if η x = none ∧ η y ≠ none then ‖f η‖ ^ 2 else 0)) := by
          refine Finset.sum_le_sum fun η _ => ?_
          by_cases hxy : η x = none ∧ η y ≠ none
          · simp only [ite_eq_left hxy, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            let u : H := φ y • f (swapAt x y η)
            let w : H := (φ x * holeSign (stdSign _) x y η) • f η
            have hims := abs_ims_norm_sq_finset_sub_le (hsum x) (hsum y) u w
            have heq : ∀ j : ι, χ j y • u - χ j x • w =
                (φ y * χ j y) • f (swapAt x y η) -
                  ((φ x * χ j x) * holeSign (stdSign _) x y η) • f η := fun j => by
              dsimp only [u, w]
              rw [smul_smul, smul_smul]
              congr 1
              · rw [mul_comm]
              · rw [show χ j x * (φ x * holeSign (stdSign _) x y η) =
                  (φ x * χ j x) * holeSign (stdSign _) x y η by ring]
            simp_rw [heq] at hims
            have hu_le : ‖u‖ ^ 2 ≤ ‖f (swapAt x y η)‖ ^ 2 := by
              dsimp only [u]
              rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
              exact mul_le_of_le_one_left (sq_nonneg _) (hφ_sq y)
            have hw_le : ‖w‖ ^ 2 ≤ ‖f η‖ ^ 2 := by
              dsimp only [w]
              rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow,
                holeSign_sq_eq_one_2d, mul_one]
              exact mul_le_of_le_one_left (sq_nonneg _) (hφ_sq x)
            have hle := mul_le_mul_of_nonneg_left (add_le_add hu_le hw_le)
              (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hgrad_nn)
            linarith
          · simp [hxy]
      _ ≤ (1 / 4 : ℝ) * (∑ j : ι, (χ j y - χ j x) ^ 2) *
            (siteOccupation y f + siteOccupation x f) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          exact mul_le_mul_of_nonneg_left
            (add_le_add (sum_hop_swap_le x y f) (sum_hop_self_le x y f))
            (by positivity)
  have hswap_bonds : ∀ g : Sites .d2 L × Sites .d2 L → ℝ,
      ∑ e ∈ bonds .d2 L Finset.univ, g (e.2, e.1) = ∑ e ∈ bonds .d2 L Finset.univ, g e := by
    intro g
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_
      (fun e _ => by cases e; rfl) (fun e _ => by cases e; rfl) (fun _ _ => rfl)
    · intro e he; rw [bonds, Finset.mem_filter] at he ⊢; exact ⟨by simp, he.2.symm⟩
    · intro e he; rw [bonds, Finset.mem_filter] at he ⊢; exact ⟨by simp, he.2.symm⟩
  unfold weightedKinetic
  rw [← Finset.mul_sum, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg R)]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  have hsum_bonds : |∑ e ∈ bonds .d2 L Finset.univ,
        ((∑ j : ι, weightedOrdCost (stdSign _) (fun x => φ x * χ j x) e.1 e.2 f) -
          weightedOrdCost (stdSign _) φ e.1 e.2 f)| ≤
      2 * B_lip * occupation .d2 S₃ f := by
    calc
      |∑ e ∈ bonds .d2 L Finset.univ,
          ((∑ j : ι, weightedOrdCost (stdSign _) (fun x => φ x * χ j x) e.1 e.2 f) -
            weightedOrdCost (stdSign _) φ e.1 e.2 f)|
        ≤ ∑ e ∈ bonds .d2 L Finset.univ,
            |(∑ j : ι, weightedOrdCost (stdSign _) (fun x => φ x * χ j x) e.1 e.2 f) -
              weightedOrdCost (stdSign _) φ e.1 e.2 f| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e ∈ bonds .d2 L Finset.univ,
            (1 / 4 : ℝ) * (∑ j : ι, (χ j e.2 - χ j e.1) ^ 2) *
              (siteOccupation e.2 f + siteOccupation e.1 f) := Finset.sum_le_sum hbond
      _ = (1 / 2 : ℝ) * ∑ e ∈ bonds .d2 L Finset.univ,
            siteOccupation e.1 f * (∑ j : ι, (χ j e.2 - χ j e.1) ^ 2) := by
          have halg : ∀ e : Sites .d2 L × Sites .d2 L,
              (1 / 4 : ℝ) * (∑ j : ι, (χ j e.2 - χ j e.1) ^ 2) *
                (siteOccupation e.2 f + siteOccupation e.1 f) =
              (1 / 4 : ℝ) * (siteOccupation e.2 f * ∑ j : ι, (χ j e.1 - χ j e.2) ^ 2) +
              (1 / 4 : ℝ) * (siteOccupation e.1 f * ∑ j : ι, (χ j e.2 - χ j e.1) ^ 2) := by
            intro e
            have hsym : ∑ j : ι, (χ j e.1 - χ j e.2) ^ 2 = ∑ j : ι, (χ j e.2 - χ j e.1) ^ 2 :=
              Finset.sum_congr rfl fun _ _ => by ring
            rw [hsym]; ring
          refine (Finset.sum_congr rfl fun e _ => halg e).trans ?_
          rw [Finset.sum_add_distrib]
          have hrev := hswap_bonds (fun e =>
            (1 / 4 : ℝ) * (siteOccupation e.1 f * ∑ j : ι, (χ j e.2 - χ j e.1) ^ 2))
          dsimp only [Prod.swap] at hrev
          rw [hrev, ← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = (1 / 2 : ℝ) * ∑ x : Sites .d2 L, siteOccupation x f *
            ∑ y ∈ Finset.univ.filter (fun y => (torusGraph Dim.d2.toNat L).Adj x y),
              ∑ j : ι, (χ j y - χ j x) ^ 2 := by
          congr 1
          conv_lhs =>
            unfold bonds
            rw [Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter]
      _ ≤ (1 / 2 : ℝ) * ∑ x ∈ S₃, siteOccupation x f * (4 * B_lip) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [← Finset.sum_subset (Finset.subset_univ S₃)]
          · refine Finset.sum_le_sum fun x _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (siteOccupation_nonneg x f)
            have hdeg : ((Finset.univ.filter (fun y => (torusGraph Dim.d2.toNat L).Adj x y)).card : ℝ) ≤ 4 := by
              have hc := torus_degLe 2 L x
              exact_mod_cast hc
            calc
              ∑ y ∈ Finset.univ.filter (fun y => (torusGraph Dim.d2.toNat L).Adj x y),
                  ∑ j : ι, (χ j y - χ j x) ^ 2
                ≤ ∑ _y ∈ Finset.univ.filter (fun y => (torusGraph Dim.d2.toNat L).Adj x y), B_lip :=
                  Finset.sum_le_sum fun y hy => hlip x y (Finset.mem_filter.mp hy).2
              _ = ((Finset.univ.filter (fun y => (torusGraph Dim.d2.toNat L).Adj x y)).card : ℝ) * B_lip := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ 4 * B_lip := mul_le_mul_of_nonneg_right hdeg hB
          · intro x _ hxS
            have hz : ∑ y ∈ Finset.univ.filter (fun y => (torusGraph Dim.d2.toNat L).Adj x y),
                ∑ j : ι, (χ j y - χ j x) ^ 2 = 0 :=
              Finset.sum_eq_zero fun y hy => Finset.sum_eq_zero fun j _ => by
                rw [hconst x hxS y (Finset.mem_filter.mp hy).2 j, sub_self, sq, zero_mul]
            rw [hz, mul_zero]
      _ = 2 * B_lip * occupation .d2 S₃ f := by
          rw [← sum_siteOccupation_eq S₃ f, ← Finset.sum_mul]
          ring
  have hmul := mul_le_mul_of_nonneg_left hsum_bonds (sq_nonneg R)
  linarith only [hmul]

end FiniteIMS

/-! ### Part 2: `7 q`-separated `441`-coloring & concrete `sin`/`cos` Step 4 partition -/

section ConcretePartition2D

open WeakExchange.Absorb

/-- Explicit `21`-coloring of `[0, M)` separating same-colored indices by cyclic distance `≥ 7`
for every `M ≥ 14`. -/
def cycleColor7 (M : ℕ) (j : ℕ) : Fin 21 :=
  let cut := 7 * (M / 7 - 1)
  if h : j < cut then
    ⟨j % 7, by omega⟩
  else if h2 : j - cut < 14 then
    ⟨7 + (j - cut), by omega⟩
  else
    ⟨0, by decide⟩

lemma cycleColor7_sep {M a b : ℕ} (hM : 14 ≤ M) (ha : a < M) (hb : b < M)
    (hne : a ≠ b) (hcol : cycleColor7 M a = cycleColor7 M b) :
    7 ≤ cycleDist M a b := by
  set cut := 7 * (M / 7 - 1) with hcut_def
  have ha_tail : ¬ a < cut → a - cut < 14 := fun h => by omega
  have hb_tail : ¬ b < cut → b - cut < 14 := fun h => by omega
  have hval : (cycleColor7 M a).val = (cycleColor7 M b).val := congrArg Fin.val hcol
  unfold cycleColor7 at hval
  dsimp only at hval
  by_cases ha' : a < cut <;> by_cases hb' : b < cut
  · have ha'' : a < 7 * (M / 7 - 1) := ha'
    have hb'' : b < 7 * (M / 7 - 1) := hb'
    simp only [dite_eq_left ha'', dite_eq_left hb''] at hval
    unfold cycleDist
    rcases le_total a b with hab | hba
    · have hba7 : 7 ≤ b - a := by omega
      have h1 : (b + M - a) % M = b - a := by
        have : b + M - a = (b - a) + M := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (a + M - b) % M = M - (b - a) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [h1, h2]; exact le_min (by omega) hba7
    · have hab7 : 7 ≤ a - b := by omega
      have h1 : (a + M - b) % M = a - b := by
        have : a + M - b = (a - b) + M := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (b + M - a) % M = M - (a - b) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [h1, h2]; exact le_min hab7 (by omega)
  · have ha'' : a < 7 * (M / 7 - 1) := ha'
    have hb'' : ¬ b < 7 * (M / 7 - 1) := hb'
    have hb2 : b - 7 * (M / 7 - 1) < 14 := hb_tail hb'
    simp only [dite_eq_left ha'', dite_eq_right hb'', dite_eq_left hb2] at hval; omega
  · have ha'' : ¬ a < 7 * (M / 7 - 1) := ha'
    have hb'' : b < 7 * (M / 7 - 1) := hb'
    have ha2 : a - 7 * (M / 7 - 1) < 14 := ha_tail ha'
    simp only [dite_eq_right ha'', dite_eq_left ha2, dite_eq_left hb''] at hval; omega
  · have ha'' : ¬ a < 7 * (M / 7 - 1) := ha'
    have hb'' : ¬ b < 7 * (M / 7 - 1) := hb'
    have ha2 : a - 7 * (M / 7 - 1) < 14 := ha_tail ha'
    have hb2 : b - 7 * (M / 7 - 1) < 14 := hb_tail hb'
    simp only [dite_eq_right ha'', dite_eq_left ha2, dite_eq_right hb'', dite_eq_left hb2] at hval; omega

/-- `441`-coloring (`21 × 21`) of `Sites .d2 L` separating grid corners by `≥ 7 * q`. -/
def cornerColor441 {L q : ℕ} [NeZero L] (Q : Sites .d2 L) : Fin 441 :=
  let M := L / q
  let c0 := cycleColor7 M ((Q ⟨0, by decide⟩).val / q)
  let c1 := cycleColor7 M ((Q ⟨1, by decide⟩).val / q)
  ⟨21 * c0.val + c1.val, by omega⟩

theorem cornerColor441_sep {L q : ℕ} [NeZero L] (hq : 0 < q) (hdvd : q ∣ L) (h14 : 14 * q ≤ L)
    {Q₁ Q₂ : Sites .d2 L} (hQ₁ : Q₁ ∈ corners .d2 L q) (hQ₂ : Q₂ ∈ corners .d2 L q)
    (hne : Q₁ ≠ Q₂) (hcol : cornerColor441 (q := q) Q₁ = cornerColor441 (q := q) Q₂) :
    7 * q ≤ torusMaxDist Q₁ Q₂ := by
  have hM : 14 ≤ L / q := by
    have hL : L = q * (L / q) := (Nat.mul_div_cancel' hdvd).symm
    nlinarith
  have hval : (cornerColor441 (q := q) Q₁).val = (cornerColor441 (q := q) Q₂).val :=
    congrArg Fin.val hcol
  unfold cornerColor441 at hval; dsimp only at hval
  have hc0 : cycleColor7 (L / q) ((Q₁ ⟨0, by decide⟩).val / q) =
      cycleColor7 (L / q) ((Q₂ ⟨0, by decide⟩).val / q) := by apply Fin.ext; omega
  have hc1 : cycleColor7 (L / q) ((Q₁ ⟨1, by decide⟩).val / q) =
      cycleColor7 (L / q) ((Q₂ ⟨1, by decide⟩).val / q) := by apply Fin.ext; omega
  have hex : ∃ i : Fin Dim.d2.toNat, Q₁ i ≠ Q₂ i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  have ha_lt : (Q₁ i).val / q < L / q :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_div_cancel' hdvd]; exact ZMod.val_lt (Q₁ i))
  have hb_lt : (Q₂ i).val / q < L / q :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_div_cancel' hdvd]; exact ZMod.val_lt (Q₂ i))
  have hd1 : q ∣ (Q₁ i).val := (Finset.mem_filter.mp hQ₁).2 i
  have hd2 : q ∣ (Q₂ i).val := (Finset.mem_filter.mp hQ₂).2 i
  have hdiv_ne : (Q₁ i).val / q ≠ (Q₂ i).val / q := by
    intro heq; apply hi; apply ZMod.val_injective L
    rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
  have hci : cycleColor7 (L / q) ((Q₁ i).val / q) = cycleColor7 (L / q) ((Q₂ i).val / q) := by
    fin_cases i
    · exact hc0
    · exact hc1
  have h7 : 7 ≤ cycleDist (L / q) ((Q₁ i).val / q) ((Q₂ i).val / q) :=
    cycleColor7_sep hM ha_lt hb_lt hdiv_ne hci
  have hq1 : (((q * ((Q₁ i).val / q) : ℕ) : ZMod L)) = Q₁ i := by
    rw [Nat.mul_div_cancel' hd1, ZMod.natCast_zmod_val]
  have hq2 : (((q * ((Q₂ i).val / q) : ℕ) : ZMod L)) = Q₂ i := by
    rw [Nat.mul_div_cancel' hd2, ZMod.natCast_zmod_val]
  have hz := zmod_torusDist_mul_q hq hdvd ha_lt hb_lt
  rw [hq1, hq2] at hz
  have hcoord : 7 * q ≤ min ((Q₁ i - Q₂ i).val) ((Q₂ i - Q₁ i).val) :=
    (Nat.mul_le_mul_left q h7).trans hz |> fun h => by rwa [mul_comm] at h
  have hsub_ne : Q₁ i - Q₂ i ≠ 0 := sub_ne_zero.mpr hi
  have hneg_val : (Q₂ i - Q₁ i).val = L - (Q₁ i - Q₂ i).val := by
    have h1 : Q₂ i - Q₁ i = -(Q₁ i - Q₂ i) := by ring
    rw [h1, ZMod.neg_val']
    have hpos : 0 < (Q₁ i - Q₂ i).val := Nat.pos_of_ne_zero fun hz0 =>
      hsub_ne (by apply ZMod.val_injective L; rw [hz0, ZMod.val_zero])
    have hlt : (Q₁ i - Q₂ i).val < L := ZMod.val_lt _
    exact Nat.mod_eq_of_lt (by omega)
  have hle : min ((Q₁ i - Q₂ i).val) (L - (Q₁ i - Q₂ i).val) ≤ torusMaxDist Q₁ Q₂ := by
    unfold torusMaxDist
    exact Finset.le_sup
      (f := fun j : Fin Dim.d2.toNat => min (Q₁ j - Q₂ j).val (L - (Q₁ j - Q₂ j).val))
      (Finset.mem_univ i)
  rw [hneg_val] at hcoord
  exact hcoord.trans hle

/-- **Step 4 `7 q`-separated cube selection on `Sites .d2 L`**:
extracts `A' ⊆ A` of pairwise `≥ 7 * q`-separated cubes capturing at least `1 / 441` of `∑_{Q ∈ A} w Q`. -/
theorem step4_select_7q_separated_cubes {L q : ℕ} [NeZero L]
    (hq : 0 < q) (hdvd : q ∣ L) (h14 : 14 * q ≤ L)
    (A : Finset (Sites .d2 L)) (hA : A ⊆ corners .d2 L q)
    (w : Sites .d2 L → ℝ) (hw : ∀ Q, 0 ≤ w Q) :
    ∃ A' : Finset (Sites .d2 L),
      A' ⊆ A ∧
      (∀ Q₁ ∈ A', ∀ Q₂ ∈ A', Q₁ ≠ Q₂ → 7 * q ≤ torusMaxDist Q₁ Q₂) ∧
      (1 / (441 : ℝ)) * ∑ Q ∈ A, w Q ≤ ∑ Q ∈ A', w Q := by
  let cls : Fin 441 → Finset (Sites .d2 L) := fun c => A.filter fun Q => cornerColor441 (q := q) Q = c
  have hcov : ∀ Q ∈ A, ∃ c : Fin 441, Q ∈ cls c := fun Q hQ =>
    ⟨cornerColor441 (q := q) Q, Finset.mem_filter.mpr ⟨hQ, rfl⟩⟩
  have hsub : ∀ c : Fin 441, cls c ⊆ A := fun c => Finset.filter_subset _ _
  obtain ⟨c, hc⟩ := SquareTJ.Reduction2D.step4_greedy_class_select (by decide : 0 < 441) A cls hcov hsub w hw
  refine ⟨cls c, hsub c, ?_, ?_⟩
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    have hm1 := Finset.mem_filter.mp hQ₁
    have hm2 := Finset.mem_filter.mp hQ₂
    exact cornerColor441_sep hq hdvd h14 (hA hm1.1) (hA hm2.1) hne (hm1.2.trans hm2.2.symm)
  · simpa using hc

section PolymorphicStep4

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Concrete Step 4 partition of unity on `Option A'`:
`some Q` is `psiTildeHot q (fiveCube d L q Q)` (`= 1` on `5Q`, supported in `q/2`-thickening),
and `none` is the complement `psiHot q (A'.biUnion (fiveCube d L q))`. -/
def step4Chi (q : ℕ) (A' : Finset (Sites d L)) : Option A' → Sites d L → ℝ
  | none => psiHot q (A'.biUnion (fiveCube d L q))
  | some Q => psiTildeHot q (fiveCube d L q Q.1)

lemma step4Chi_mem_Icc (q : ℕ) (A' : Finset (Sites d L)) (j : Option A') (x : Sites d L) :
    step4Chi q A' j x ∈ Set.Icc (0 : ℝ) 1 := by
  cases j with
  | none => exact psiHot_mem_Icc q _ x
  | some Q => exact psiTildeHot_mem_Icc q _ x

lemma hotAngle_fiveCube_ne_zero_corner_dist {q : ℕ} (hq : 0 < q) (hdvd : q ∣ L)
    {Q : Sites d L} (hQc : Q ∈ corners d L q) {x : Sites d L}
    (hne : hotAngle q (fiveCube d L q Q) x ≠ 0) :
    torusMaxDist (Whitney.cornerOf q x) Q ≤ 3 * q := by
  have hUne : (fiveCube d L q Q).Nonempty := by
    by_contra hempty
    exact hne (hotAngle_eq_zero_of_far hq (Or.inl (Finset.not_nonempty_iff_eq_empty.mp hempty)))
  have hdist_lt : 2 * Whitney.torusDist (fiveCube d L q Q) x < q := by
    by_contra hge
    exact hne (hotAngle_eq_zero_of_far hq (Or.inr (le_of_not_gt hge)))
  obtain ⟨z, hz5, hdz⟩ := Whitney.exists_mem_torusDist hUne x
  obtain ⟨b, hb2, hzb⟩ := Finset.mem_biUnion.mp hz5
  have hbc : b ∈ corners d L q := neighborhood_subset_corners hdvd hQc hb2
  have hxc : Whitney.cornerOf q x ∈ corners d L q := Whitney.cornerOf_mem_corners x
  have hxb_dist : torusMaxDist (Whitney.cornerOf q x) b ≤ 1 * q :=
    torusMaxDist_corners_le_of_mem_cube hq hdvd hxc hbc
      (Whitney.mem_cube_cornerOf hq x) hzb (by omega)
  have hbQ_dist : torusMaxDist b Q ≤ 2 * q :=
    (mem_neighborhood_iff hq hdvd hQc hbc).mp hb2
  calc
    torusMaxDist (Whitney.cornerOf q x) Q
      ≤ torusMaxDist (Whitney.cornerOf q x) b + torusMaxDist b Q :=
        Whitney.torusMaxDist_triangle _ b Q
    _ ≤ 1 * q + 2 * q := Nat.add_le_add hxb_dist hbQ_dist
    _ = 3 * q := by ring

lemma hotAngle_fiveCube_disjoint {q : ℕ} (hq : 0 < q) (hdvd : q ∣ L)
    {A' : Finset (Sites d L)} (hA' : A' ⊆ corners d L q)
    (hsep : ∀ Q₁ ∈ A', ∀ Q₂ ∈ A', Q₁ ≠ Q₂ → 7 * q ≤ torusMaxDist Q₁ Q₂)
    {Q₁ Q₂ : Sites d L} (hQ₁ : Q₁ ∈ A') (hQ₂ : Q₂ ∈ A') (x : Sites d L)
    (h1 : hotAngle q (fiveCube d L q Q₁) x ≠ 0)
    (h2 : hotAngle q (fiveCube d L q Q₂) x ≠ 0) :
    Q₁ = Q₂ := by
  by_contra hne
  have hd1 := hotAngle_fiveCube_ne_zero_corner_dist hq hdvd (hA' hQ₁) h1
  have hd2 := hotAngle_fiveCube_ne_zero_corner_dist hq hdvd (hA' hQ₂) h2
  have h7 := hsep Q₁ hQ₁ Q₂ hQ₂ hne
  have htri := Whitney.torusMaxDist_triangle Q₁ (Whitney.cornerOf q x) Q₂
  rw [Whitney.torusMaxDist_comm Q₁ (Whitney.cornerOf q x)] at htri
  omega

lemma hotAngle_biUnion_eq_unique {q : ℕ} (hq : 0 < q) (hdvd : q ∣ L)
    {A' : Finset (Sites d L)} (hA' : A' ⊆ corners d L q)
    (hsep : ∀ Q₁ ∈ A', ∀ Q₂ ∈ A', Q₁ ≠ Q₂ → 7 * q ≤ torusMaxDist Q₁ Q₂)
    (x : Sites d L) :
    (∀ Q ∈ A', hotAngle q (fiveCube d L q Q) x = 0) ∧
      hotAngle q (A'.biUnion (fiveCube d L q)) x = 0 ∨
    ∃ Q₀ ∈ A',
      hotAngle q (A'.biUnion (fiveCube d L q)) x = hotAngle q (fiveCube d L q Q₀) x ∧
      ∀ Q ∈ A', Q ≠ Q₀ → hotAngle q (fiveCube d L q Q) x = 0 := by
  set U := A'.biUnion (fiveCube d L q)
  by_cases hU0 : hotAngle q U x = 0
  · left
    refine ⟨?_, hU0⟩
    intro Q hQ
    by_contra hne
    have hQne : (fiveCube d L q Q).Nonempty := by
      by_contra he; exact hne (hotAngle_eq_zero_of_far hq (Or.inl (Finset.not_nonempty_iff_eq_empty.mp he)))
    have hlt : 2 * Whitney.torusDist (fiveCube d L q Q) x < q := by
      by_contra hge; exact hne (hotAngle_eq_zero_of_far hq (Or.inr (le_of_not_gt hge)))
    obtain ⟨z, hz5, hdz⟩ := Whitney.exists_mem_torusDist hQne x
    have hzU : z ∈ U := Finset.mem_biUnion.mpr ⟨Q, hQ, hz5⟩
    have hUne : U.Nonempty := ⟨z, hzU⟩
    have hdU : Whitney.torusDist U x ≤ Whitney.torusDist (fiveCube d L q Q) x := by
      rw [hdz]; exact Whitney.torusDist_le_of_mem hzU
    have hltU : 2 * Whitney.torusDist U x < q := by omega
    have hpos : 0 < hotAngle q U x := by
      unfold hotAngle
      split_ifs
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
      have hlt_r : 2 * (Whitney.torusDist U x : ℝ) < (q : ℝ) := by exact_mod_cast hltU
      have hdiv : 2 * (Whitney.torusDist U x : ℝ) / (q : ℝ) < 1 := (div_lt_one hq0).mpr hlt_r
      have hmin : 0 < min (1 : ℝ) (1 - 2 * (Whitney.torusDist U x : ℝ) / (q : ℝ)) :=
        lt_min zero_lt_one (by linarith)
      exact mul_pos (half_pos Real.pi_pos) (lt_max_of_lt_right hmin)
    linarith
  · right
    have hUne : U.Nonempty := by
      by_contra he; exact hU0 (hotAngle_eq_zero_of_far hq (Or.inl (Finset.not_nonempty_iff_eq_empty.mp he)))
    have hltU : 2 * Whitney.torusDist U x < q := by
      by_contra hge; exact hU0 (hotAngle_eq_zero_of_far hq (Or.inr (le_of_not_gt hge)))
    obtain ⟨z, hzU, hdz⟩ := Whitney.exists_mem_torusDist hUne x
    obtain ⟨Q₀, hQ₀, hz5⟩ := Finset.mem_biUnion.mp hzU
    have hQ₀ne : (fiveCube d L q Q₀).Nonempty := ⟨z, hz5⟩
    have hd_le1 : Whitney.torusDist (fiveCube d L q Q₀) x ≤ Whitney.torusDist U x := by
      rw [hdz]; exact Whitney.torusDist_le_of_mem hz5
    have hd_le2 : Whitney.torusDist U x ≤ Whitney.torusDist (fiveCube d L q Q₀) x := by
      obtain ⟨w, hw5, hdw⟩ := Whitney.exists_mem_torusDist hQ₀ne x
      rw [hdw]
      exact Whitney.torusDist_le_of_mem (Finset.mem_biUnion.mpr ⟨Q₀, hQ₀, hw5⟩)
    have hd_eq : Whitney.torusDist U x = Whitney.torusDist (fiveCube d L q Q₀) x :=
      le_antisymm hd_le2 hd_le1
    have hangle_eq : hotAngle q U x = hotAngle q (fiveCube d L q Q₀) x := by
      unfold hotAngle
      split_ifs
      rw [hd_eq]
    refine ⟨Q₀, hQ₀, hangle_eq, fun Q hQ hneQ => ?_⟩
    by_contra hQ_nz
    have hQ₀_nz : hotAngle q (fiveCube d L q Q₀) x ≠ 0 := by rwa [← hangle_eq]
    exact hneQ (hotAngle_fiveCube_disjoint hq hdvd hA' hsep hQ hQ₀ x hQ_nz hQ₀_nz)

/-- **Partition-of-unity sum-of-squares identity**: `∑ j : Option A', (step4Chi q A' j x)² = 1`. -/
theorem step4Chi_sum_sq {q : ℕ} (hq : 0 < q) (hdvd : q ∣ L)
    {A' : Finset (Sites d L)} (hA' : A' ⊆ corners d L q)
    (hsep : ∀ Q₁ ∈ A', ∀ Q₂ ∈ A', Q₁ ≠ Q₂ → 7 * q ≤ torusMaxDist Q₁ Q₂)
    (x : Sites d L) :
    ∑ j : Option A', (step4Chi q A' j x) ^ 2 = 1 := by
  rw [Fintype.sum_option]
  rcases hotAngle_biUnion_eq_unique hq hdvd hA' hsep x with ⟨hall0, hU0⟩ | ⟨Q₀, hQ₀, heq, hother⟩
  · have hnone : step4Chi q A' none x = 1 := by simp [step4Chi, psiHot, hU0]
    have hsome : ∑ Q : A', (step4Chi q A' (some Q) x) ^ 2 = 0 :=
      Finset.sum_eq_zero fun Q _ => by simp [step4Chi, psiTildeHot, hall0 Q.1 Q.2]
    rw [hnone, hsome]; ring
  · let q0 : A' := ⟨Q₀, hQ₀⟩
    have hsome : ∑ Q : A', (step4Chi q A' (some Q) x) ^ 2 = (step4Chi q A' (some q0) x) ^ 2 := by
      refine Finset.sum_eq_single q0 (fun Q _ hne => ?_) (fun h => absurd (Finset.mem_univ _) h)
      have hne1 : Q.1 ≠ Q₀ := fun h => hne (Subtype.ext h)
      simp [step4Chi, psiTildeHot, hother Q.1 Q.2 hne1]
    rw [hsome]
    simp only [step4Chi, psiHot, psiTildeHot, heq, q0]
    exact Real.cos_sq_add_sin_sq _

lemma step4Chi_eq_one_on_fiveCube (q : ℕ) (A' : Finset (Sites d L)) (Q : A')
    {x : Sites d L} (hx : x ∈ fiveCube d L q Q.1) :
    step4Chi q A' (some Q) x = 1 ∧ step4Chi q A' none x = 0 := by
  have hxU : x ∈ A'.biUnion (fiveCube d L q) := Finset.mem_biUnion.mpr ⟨Q.1, Q.2, hx⟩
  have h1 : psiTildeHot q (fiveCube d L q Q.1) x = 1 := psiTildeHot_eq_one_of_mem hx
  have h2 : psiTildeHot q (A'.biUnion (fiveCube d L q)) x = 1 := psiTildeHot_eq_one_of_mem hxU
  have hsq := psiHot_sq_add_psiTildeHot_sq q (A'.biUnion (fiveCube d L q)) x
  rw [h2] at hsq
  have h0 : psiHot q (A'.biUnion (fiveCube d L q)) x = 0 := by nlinarith
  exact ⟨h1, h0⟩

lemma hotAngle_lipschitz_dist {q : ℕ} (hq : 0 < q) (U : Region d L) (x y : Sites d L) :
    |hotAngle q U x - hotAngle q U y| ≤ 4 * (torusMaxDist x y : ℝ) / (q : ℝ) := by
  unfold hotAngle
  split_ifs with hne
  · have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    have hd : |(Whitney.torusDist U x : ℝ) - (Whitney.torusDist U y : ℝ)| ≤ (torusMaxDist x y : ℝ) :=
      Whitney.abs_torusDist_sub_le U x y
    set ax := 1 - 2 * (Whitney.torusDist U x : ℝ) / (q : ℝ)
    set ay := 1 - 2 * (Whitney.torusDist U y : ℝ) / (q : ℝ)
    have haxy : |ax - ay| ≤ 2 * (torusMaxDist x y : ℝ) / (q : ℝ) := by
      have heq : ax - ay = -2 * ((Whitney.torusDist U x : ℝ) -
          (Whitney.torusDist U y : ℝ)) / (q : ℝ) := by dsimp only [ax, ay]; ring
      rw [heq, abs_div, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_of_pos hq0]
      exact div_le_div_of_nonneg_right (by linarith) hq0.le
    have hclip : |max 0 (min 1 ax) - max 0 (min 1 ay)| ≤ |ax - ay| := by
      have hmin : |min (1 : ℝ) ax - min 1 ay| ≤ |ax - ay| := by
        rcases le_total 1 ax with h1 | h1 <;> rcases le_total 1 ay with h2 | h2
        · simp [min_eq_left h1, min_eq_left h2]
        · rw [min_eq_left h1, min_eq_right h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith
        · rw [min_eq_right h1, min_eq_left h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          linarith
        · simp [min_eq_right h1, min_eq_right h2]
      have hmax : ∀ u v : ℝ, |max (0 : ℝ) u - max 0 v| ≤ |u - v| := fun u v => by
        rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
        · simp [max_eq_right hu, max_eq_right hv]
        · rw [max_eq_right hu, max_eq_left hv, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith
        · rw [max_eq_left hu, max_eq_right hv, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          linarith
        · simp [max_eq_left hu, max_eq_left hv]
      exact (hmax _ _).trans hmin
    rw [← mul_sub, abs_mul, abs_of_pos (half_pos Real.pi_pos)]
    have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_le_four]
    calc
      (Real.pi / 2) * |max 0 (min 1 ax) - max 0 (min 1 ay)|
        ≤ 2 * (2 * (torusMaxDist x y : ℝ) / (q : ℝ)) :=
          mul_le_mul hpi (hclip.trans haxy) (abs_nonneg _) (by norm_num)
      _ = 4 * (torusMaxDist x y : ℝ) / (q : ℝ) := by ring
  · simp; positivity

/-- **Gradient-squared bound for `step4Chi`**: for any `x, y` with `torusMaxDist x y ≤ t`,
`∑ j : Option A', (step4Chi q A' j x - step4Chi q A' j y)² ≤ 48 * t² / q²`. -/
theorem step4Chi_grad_sq_le {q : ℕ} (hq : 0 < q) (hdvd : q ∣ L)
    {A' : Finset (Sites d L)} (hA' : A' ⊆ corners d L q)
    (hsep : ∀ Q₁ ∈ A', ∀ Q₂ ∈ A', Q₁ ≠ Q₂ → 7 * q ≤ torusMaxDist Q₁ Q₂)
    (x y : Sites d L) {t : ℕ} (hxy : torusMaxDist x y ≤ t) :
    ∑ j : Option A', (step4Chi q A' j x - step4Chi q A' j y) ^ 2 ≤
      (t : ℝ) ^ 2 * (48 / (q : ℝ) ^ 2) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hdist_r : (torusMaxDist x y : ℝ) ≤ (t : ℝ) := by exact_mod_cast hxy
  have hlip_each : ∀ U : Region d L,
      (psiHot q U x - psiHot q U y) ^ 2 ≤ (4 * (t : ℝ) / (q : ℝ)) ^ 2 ∧
      (psiTildeHot q U x - psiTildeHot q U y) ^ 2 ≤ (4 * (t : ℝ) / (q : ℝ)) ^ 2 := by
    intro U
    have ha := (hotAngle_lipschitz_dist hq U x y).trans
      (div_le_div_of_nonneg_right (show 4 * (torusMaxDist x y : ℝ) ≤ 4 * (t : ℝ) by linarith) hq0.le)
    have hcos : |psiHot q U x - psiHot q U y| ≤ 4 * (t : ℝ) / (q : ℝ) :=
      (Real.abs_cos_sub_cos_le _ _).trans ha
    have hsin : |psiTildeHot q U x - psiTildeHot q U y| ≤ 4 * (t : ℝ) / (q : ℝ) :=
      (Real.abs_sin_sub_sin_le _ _).trans ha
    constructor
    · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcos 2
    · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  rw [Fintype.sum_option]
  have hactive_x : ∃ Sx : Finset A', Sx.card ≤ 1 ∧
      ∀ Q : A', Q ∉ Sx → hotAngle q (fiveCube d L q Q.1) x = 0 := by
    rcases hotAngle_biUnion_eq_unique hq hdvd hA' hsep x with ⟨hall0, _⟩ | ⟨Q₀, hQ₀, _, hother⟩
    · exact ⟨∅, by simp, fun Q _ => hall0 Q.1 Q.2⟩
    · exact ⟨{⟨Q₀, hQ₀⟩}, by simp, fun Q hQ =>
        hother Q.1 Q.2 (fun h => hQ (Finset.mem_singleton.mpr (Subtype.ext h)))⟩
  have hactive_y : ∃ Sy : Finset A', Sy.card ≤ 1 ∧
      ∀ Q : A', Q ∉ Sy → hotAngle q (fiveCube d L q Q.1) y = 0 := by
    rcases hotAngle_biUnion_eq_unique hq hdvd hA' hsep y with ⟨hall0, _⟩ | ⟨Q₀, hQ₀, _, hother⟩
    · exact ⟨∅, by simp, fun Q _ => hall0 Q.1 Q.2⟩
    · exact ⟨{⟨Q₀, hQ₀⟩}, by simp, fun Q hQ =>
        hother Q.1 Q.2 (fun h => hQ (Finset.mem_singleton.mpr (Subtype.ext h)))⟩
  obtain ⟨Sx, hSxc, hSxz⟩ := hactive_x
  obtain ⟨Sy, hSyc, hSyz⟩ := hactive_y
  have hsome_le : ∑ Q : A', (step4Chi q A' (some Q) x - step4Chi q A' (some Q) y) ^ 2 ≤
      2 * (4 * (t : ℝ) / (q : ℝ)) ^ 2 := by
    have hsub : ∑ Q : A', (step4Chi q A' (some Q) x - step4Chi q A' (some Q) y) ^ 2 =
        ∑ Q ∈ Sx ∪ Sy, (step4Chi q A' (some Q) x - step4Chi q A' (some Q) y) ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun Q _ hQ => ?_
      rw [Finset.mem_union, not_or] at hQ
      simp [step4Chi, psiTildeHot, hSxz Q hQ.1, hSyz Q hQ.2]
    rw [hsub]
    calc
      ∑ Q ∈ Sx ∪ Sy, (step4Chi q A' (some Q) x - step4Chi q A' (some Q) y) ^ 2
        ≤ ∑ _Q ∈ Sx ∪ Sy, (4 * (t : ℝ) / (q : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun Q _ => (hlip_each (fiveCube d L q Q.1)).2
      _ = ((Sx ∪ Sy).card : ℝ) * (4 * (t : ℝ) / (q : ℝ)) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (4 * (t : ℝ) / (q : ℝ)) ^ 2 := by
          have hc : ((Sx ∪ Sy).card : ℝ) ≤ 2 := by
            have h1 : (Sx ∪ Sy).card ≤ Sx.card + Sy.card := Finset.card_union_le Sx Sy
            exact_mod_cast (h1.trans (by omega))
          exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have hnone_le : (step4Chi q A' none x - step4Chi q A' none y) ^ 2 ≤
      (4 * (t : ℝ) / (q : ℝ)) ^ 2 := (hlip_each (A'.biUnion (fiveCube d L q))).1
  have hcalc : (4 * (t : ℝ) / (q : ℝ)) ^ 2 + 2 * (4 * (t : ℝ) / (q : ℝ)) ^ 2 =
      (t : ℝ) ^ 2 * (48 / (q : ℝ) ^ 2) := by ring
  linarith only [hnone_le, hsome_le, hcalc]

/-- Outside `S₃ = (A'.biUnion (neighborhood d q 5)).biUnion (cube q)`, every `step4Chi`
component is constant on all points within `torusMaxDist ≤ q` (hence both unit-step neighbors
and all shifts `t < W.stop ≤ q`). -/
theorem step4Chi_const_outside {q : ℕ} (D : Grid d L q)
    {A' : Finset (Sites d L)} (hA' : A' ⊆ corners d L q)
    {x y : Sites d L}
    (hx : x ∉ (A'.biUnion (neighborhood d q 5)).biUnion (cube q))
    (hxy : torusMaxDist x y ≤ q) :
    ∀ j : Option A', step4Chi q A' j y = step4Chi q A' j x := by
  have hzero : ∀ z : Sites d L, torusMaxDist x z ≤ q →
      (∀ Q ∈ A', hotAngle q (fiveCube d L q Q) z = 0) ∧
      hotAngle q (A'.biUnion (fiveCube d L q)) z = 0 := by
    intro z hxz
    have hnone_Q : ∀ Q ∈ A', hotAngle q (fiveCube d L q Q) z = 0 := by
      intro Q hQ
      by_contra hne
      have hdQ := hotAngle_fiveCube_ne_zero_corner_dist D.positive D.divides (hA' hQ) hne
      have hcx : Whitney.cornerOf q x ∈ corners d L q := Whitney.cornerOf_mem_corners x
      have hxz_c : torusMaxDist (Whitney.cornerOf q x) (Whitney.cornerOf q z) ≤ 1 * q :=
        WeakExchange.Exterior.corners_near D (x := x) (y := z) (k := 1) (by simpa using hxz)
      have hxQ : torusMaxDist (Whitney.cornerOf q x) Q ≤ 5 * q := by
        have ht := Whitney.torusMaxDist_triangle (Whitney.cornerOf q x) (Whitney.cornerOf q z) Q
        omega
      exact hx (Finset.mem_biUnion.mpr ⟨Whitney.cornerOf q x,
        Finset.mem_biUnion.mpr ⟨Q, hQ, (mem_neighborhood_iff D.positive D.divides (hA' hQ) hcx).mpr hxQ⟩,
        Whitney.mem_cube_cornerOf D.positive x⟩)
    refine ⟨hnone_Q, ?_⟩
    by_contra hUne
    set U := A'.biUnion (fiveCube d L q)
    have hUne' : U.Nonempty := by
      by_contra he; exact hUne (hotAngle_eq_zero_of_far D.positive (Or.inl (Finset.not_nonempty_iff_eq_empty.mp he)))
    have hltU : 2 * Whitney.torusDist U z < q := by
      by_contra hge; exact hUne (hotAngle_eq_zero_of_far D.positive (Or.inr (le_of_not_gt hge)))
    obtain ⟨w, hwU, hdw⟩ := Whitney.exists_mem_torusDist hUne' z
    obtain ⟨Q, hQ, hw5⟩ := Finset.mem_biUnion.mp hwU
    have hdQ : Whitney.torusDist (fiveCube d L q Q) z ≤ Whitney.torusDist U z := by
      rw [hdw]; exact Whitney.torusDist_le_of_mem hw5
    have hQne : (fiveCube d L q Q).Nonempty := ⟨w, hw5⟩
    have hpos : 0 < hotAngle q (fiveCube d L q Q) z := by
      unfold hotAngle
      split_ifs
      have hq0 : (0 : ℝ) < q := by exact_mod_cast D.positive
      have hlt_r : 2 * (Whitney.torusDist (fiveCube d L q Q) z : ℝ) < (q : ℝ) := by
        exact_mod_cast (by omega : 2 * Whitney.torusDist (fiveCube d L q Q) z < q)
      have hdiv : 2 * (Whitney.torusDist (fiveCube d L q Q) z : ℝ) / (q : ℝ) < 1 :=
        (div_lt_one hq0).mpr hlt_r
      have hmin : 0 < min (1 : ℝ) (1 - 2 * (Whitney.torusDist (fiveCube d L q Q) z : ℝ) / (q : ℝ)) :=
        lt_min zero_lt_one (by linarith)
      exact mul_pos (half_pos Real.pi_pos) (lt_max_of_lt_right hmin)
    linarith [hnone_Q Q hQ]
  have hx0 := hzero x (by simp [Whitney.torusMaxDist_self])
  have hy0 := hzero y hxy
  intro j
  cases j with
  | none => simp [step4Chi, psiHot, hx0.2, hy0.2]
  | some Q => simp [step4Chi, psiTildeHot, hx0.1 Q.1 Q.2, hy0.1 Q.1 Q.2]

end PolymorphicStep4

/-- **Simultaneous Step 4 localization of `Pair.qbar` and `weightedKinetic .d2 R` onto `A'` + `none`**:
for any `7 * q`-separated `A' ⊆ corners .d2 L q` and any window with `W.stop ≤ q`, both `p.qbar`
and `weightedKinetic .d2 R φ f` decompose cleanly along `step4Chi q A'` with error at most
`(96 / s₁²)` times the local trace / occupation on `S₃ = (A'.biUnion (neighborhood .d2 q 5)).biUnion (cube q)`. -/
theorem step4_qbar_and_kinetic_localization_2d {L q : ℕ} [NeZero L]
    (D : Grid .d2 L q) (W : Window) (hα0 : 0 ≤ W.α) (hα1 : W.α ≤ 1) (hst : W.stop ≤ q)
    {R : ℝ} (hR : 0 < R)
    {A' : Finset (Sites .d2 L)} (hA' : A' ⊆ corners .d2 L q)
    (hsep : ∀ Q₁ ∈ A', ∀ Q₂ ∈ A', Q₁ ≠ Q₂ → 7 * q ≤ torusMaxDist Q₁ Q₂)
    (p : Pair .d2 L) (φ : Sites .d2 L → ℝ) (hφ : ∀ x, |φ x| ≤ 1)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : TJConf (Sites .d2 L) → H) :
    let S₃ : Region .d2 L := (A'.biUnion (neighborhood .d2 q 5)).biUnion (cube q)
    let χ := step4Chi q A'
    let hχ := step4Chi_mem_Icc q A'
    let s₁ : ℝ := (q : ℝ) / R
    |(∑ j : Option A', (Outside.scalePair p (χ j) (hχ j)).qbar W R Finset.univ) -
      p.qbar W R Finset.univ| ≤ (96 / s₁ ^ 2) * p.localTrace S₃ ∧
    |(∑ j : Option A', Outside.weightedKinetic .d2 R (fun x => φ x * χ j x) f) -
      Outside.weightedKinetic .d2 R φ f| ≤ (96 / s₁ ^ 2) * occupation .d2 S₃ f := by
  intro S₃ χ hχ s₁
  have hq0 : (0 : ℝ) < q := by exact_mod_cast D.positive
  have hB : 0 ≤ (48 : ℝ) / (q : ℝ) ^ 2 := by positivity
  have hcoef : 2 * R ^ 2 * (48 / (q : ℝ) ^ 2) = 96 / s₁ ^ 2 := by
    dsimp only [s₁]; field_simp [hR.ne', hq0.ne']; ring
  have hsum := step4Chi_sum_sq D.positive D.divides hA' hsep
  constructor
  · have hqbar := qbar_partition_unity_2d p W hα0 hα1 R hB S₃ χ hχ hsum
      (fun x hx a t ht j => by
        have hax := WeakExchange.Exterior.axis_dist x a t
        exact ⟨step4Chi_const_outside D hA' hx (hax.1.trans (ht.le.trans hst)) j,
          step4Chi_const_outside D hA' hx (hax.2.trans (ht.le.trans hst)) j⟩)
      (fun x a t _ _ => step4Chi_grad_sq_le D.positive D.divides hA' hsep x _ (WeakExchange.Exterior.axis_dist x a t).1)
    rwa [hcoef] at hqbar
  · have hkin := weightedKinetic_partition_unity_2d R hB S₃ φ hφ χ hsum
      (fun x hx y hadj j =>
        step4Chi_const_outside D hA' hx ((Whitney.torusMaxDist_of_adj hadj).le.trans D.positive) j)
      (fun x y hadj => by
        have h1 := step4Chi_grad_sq_le D.positive D.divides hA' hsep x y (t := 1)
          (Whitney.torusMaxDist_of_adj hadj).le
        have hsym : ∑ j : Option A', (χ j y - χ j x) ^ 2 = ∑ j : Option A', (χ j x - χ j y) ^ 2 :=
          Finset.sum_congr rfl fun _ _ => by ring
        simpa [hsym] using h1)
      f
    rwa [hcoef] at hkin

end ConcretePartition2D

end SquareTJ.PartitionKinetic2D
