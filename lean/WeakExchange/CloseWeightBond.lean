-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FixedTests
import Mathlib

/-! # Weighted close-hole sum, single-bond cutoff comparison, and cube oscillation -/

@[expose] public section
noncomputable section
namespace WeakExchange.CloseWeight

open Outside HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators

variable {L : ℕ} [NeZero L]

open Classical in
/-- Squared weight of `FixedShift.family g ϕ` at sites `x` having another hole in `Y`
within periodic maximum-norm distance `m` (`Near m x z`), summed over all other-hole
configurations `Y` and sites `x`. -/
def closeSum (m : ℕ) (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ) : ℝ :=
  ∑ Y : Region .d3 L, ∑ x : Sites .d3 L,
    if ∃ z ∈ Y, Body.Near m x z then sqn (FixedShift.family g ϕ Y x) else 0

lemma sqn_family (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ)
    (Y : Region .d3 L) (x : Sites .d3 L) :
    sqn (FixedShift.family g ϕ Y x) =
      ϕ x ^ 2 * sqn (amp (stdSign _).sgn (holeVec g) Y x) := by
  unfold FixedShift.family sqn
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

open Classical in
lemma sum_close_amp_eq_closeHoleWt (m : ℕ) (g : TJConf (Sites .d3 L) → ℂ)
    (x : Sites .d3 L) :
    ∑ Y : Region .d3 L,
        (if ∃ z ∈ Y, Body.Near m x z then sqn (amp (stdSign _).sgn (holeVec g) Y x) else 0) =
      Crude.closeHoleWt .d3 m x g := by
  let C : Finset (Sites .d3 L) → Prop :=
    fun X => ∃ z ∈ X, z ≠ x ∧ torusMaxDist x z ≤ m
  calc
    (∑ Y : Region .d3 L,
        if ∃ z ∈ Y, Body.Near m x z then sqn (amp (stdSign _).sgn (holeVec g) Y x) else 0)
      = ∑ Y : Region .d3 L, if x ∈ Y then 0 else
          (if C (insert x Y) then sqn (holeVec g (insert x Y)) else 0) := by
      refine Finset.sum_congr rfl fun Y _ => ?_
      rw [sqn_amp]
      by_cases hx : x ∈ Y
      · simp [hx]
      · have hC : C (insert x Y) ↔ ∃ z ∈ Y, Body.Near m x z := by
          constructor
          · rintro ⟨z, hz, hne, hd⟩
            exact ⟨z, Finset.mem_of_mem_insert_of_ne hz hne,
              (Wall.near_iff_torusMaxDist_le m x z).mpr hd⟩
          · rintro ⟨z, hz, hnear⟩
            exact ⟨z, Finset.mem_insert_of_mem hz, fun he => hx (he ▸ hz),
              (Wall.near_iff_torusMaxDist_le m x z).mp hnear⟩
        simp only [hx, ↓reduceIte, hC]
    _ = Crude.closeHoleWt .d3 m x g := by
      rw [sum_insert_flip x (fun X => if C X then sqn (holeVec g X) else 0)]
      simp_rw [← ite_and]
      rw [sum_sets g (fun X => x ∈ X ∧ C X)]
      simp only [Crude.closeHoleWt, C, Exclusion.mem_holes]

/-- Exact configuration-space representation of `closeSum m g ϕ`. -/
theorem closeSum_eq_weighted_closeHoleWt (m : ℕ)
    (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ) :
    closeSum m g ϕ = ∑ x : Sites .d3 L, ϕ x ^ 2 * Crude.closeHoleWt .d3 m x g := by
  classical
  unfold closeSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← sum_close_amp_eq_closeHoleWt m g x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  by_cases h : ∃ z ∈ Y, Body.Near m x z <;> simp [h, sqn_family]

lemma closeSum_nonneg (m : ℕ) (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ) :
    0 ≤ closeSum m g ϕ := by
  rw [closeSum_eq_weighted_closeHoleWt]
  exact Finset.sum_nonneg fun x _ =>
    mul_nonneg (sq_nonneg _) (Crude.closeHoleWt_nonneg m x g)

lemma closeHoleWt_mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (x : Sites .d3 L)
    (g : TJConf (Sites .d3 L) → ℂ) :
    Crude.closeHoleWt .d3 m₁ x g ≤ Crude.closeHoleWt .d3 m₂ x g := by
  unfold Crude.closeHoleWt
  refine Finset.sum_le_sum fun η _ => ?_
  by_cases h1 : η x = none ∧ ∃ z ∈ holes η, z ≠ x ∧ torusMaxDist x z ≤ m₁
  · have h2 : η x = none ∧ ∃ z ∈ holes η, z ≠ x ∧ torusMaxDist x z ≤ m₂ := by
      rcases h1 with ⟨hx, z, hz, hne, hd⟩
      exact ⟨hx, z, hz, hne, hd.trans hm⟩
    rw [ite_eq_left h1, ite_eq_left h2]
  · rw [ite_eq_right h1]
    split_ifs <;> positivity

lemma closeSum_mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ) :
    closeSum m₁ g ϕ ≤ closeSum m₂ g ϕ := by
  rw [closeSum_eq_weighted_closeHoleWt, closeSum_eq_weighted_closeHoleWt]
  exact Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (closeHoleWt_mono hm x g) (sq_nonneg _)

lemma closeHoleWt_le_siteOccupation (m : ℕ) (x : Sites .d3 L)
    (g : TJConf (Sites .d3 L) → ℂ) :
    Crude.closeHoleWt .d3 m x g ≤ siteOccupation x g := by
  unfold Crude.closeHoleWt siteOccupation
  refine Finset.sum_le_sum fun η _ => ?_
  by_cases h : η x = none ∧ ∃ z ∈ holes η, z ≠ x ∧ torusMaxDist x z ≤ m
  · rw [ite_eq_left h, ite_eq_left h.1]
  · rw [ite_eq_right h]
    split_ifs <;> positivity

lemma occupation_mono {S₁ S₂ : Region .d3 L} (hsub : S₁ ⊆ S₂)
    (g : TJConf (Sites .d3 L) → ℂ) :
    occupation .d3 S₁ g ≤ occupation .d3 S₂ g := by
  rw [← sum_siteOccupation_eq S₁ g, ← sum_siteOccupation_eq S₂ g]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => siteOccupation_nonneg x g

lemma thicken_mono {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (A : Region .d3 L) :
    thicken .d3 r₁ A ⊆ thicken .d3 r₂ A := by
  intro x hx
  rcases Finset.mem_filter.mp hx with ⟨_, y, hy, hdist⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy, hdist.trans hr⟩

/-- Endpoint-weighted single-bond cost comparison for a complex state `g`:
multiplying `ordCost p q g` by `ϕ p ^ 2` costs at most `2 * weightedOrdCost ϕ p q g`
plus `lip ^ 2 * siteOccupation q g` whenever `|ϕ q - ϕ p| ≤ lip`. -/
lemma phi_sq_ordCost_le (ϕ : Sites .d3 L → ℝ) {lip : ℝ}
    {p q : Sites .d3 L} (hpq : |ϕ q - ϕ p| ≤ lip)
    (g : TJConf (Sites .d3 L) → ℂ) :
    ϕ p ^ 2 * ordCost (stdSign _) p q g ≤
      2 * weightedOrdCost (stdSign _) ϕ p q g +
        lip ^ 2 * siteOccupation q g := by
  have hlip_nn : 0 ≤ lip := (abs_nonneg _).trans hpq
  have hdiff_sq : (ϕ p - ϕ q) ^ 2 ≤ lip ^ 2 := by
    rw [← sq_abs, abs_sub_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) hpq 2
  have hswap_sum :
      (∑ η : TJConf (Sites .d3 L),
        if η p = none ∧ η q ≠ none then ‖g (swapAt p q η)‖ ^ 2 else 0) ≤
      siteOccupation q g := by
    have hinv : Function.Involutive (swapAt p q : TJConf (Sites .d3 L) → TJConf (Sites .d3 L)) :=
      CubeTrial.swapAt_swapAt p q
    calc
      (∑ η : TJConf (Sites .d3 L),
          if η p = none ∧ η q ≠ none then ‖g (swapAt p q η)‖ ^ 2 else 0)
        = ∑ ζ : TJConf (Sites .d3 L),
            if (swapAt p q ζ) p = none ∧ (swapAt p q ζ) q ≠ none then
              ‖g (swapAt p q (swapAt p q ζ))‖ ^ 2 else 0 :=
          (Equiv.sum_comp hinv.toPerm _).symm
      _ = ∑ ζ : TJConf (Sites .d3 L),
            if ζ q = none ∧ ζ p ≠ none then ‖g ζ‖ ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun ζ _ => ?_
          rw [hinv ζ, Compare.swapAt_left, Compare.swapAt_right]
      _ ≤ siteOccupation q g := by
          unfold siteOccupation
          refine Finset.sum_le_sum fun ζ _ => ?_
          by_cases hq' : ζ q = none
          · by_cases hp' : ζ p = none
            · simp [hq', hp']
            · simp [hq', hp']
          · simp [hq']
  have hpoint : ∀ η : TJConf (Sites .d3 L),
      ϕ p ^ 2 *
        (if η p = none then
          (if η q = none then ‖g η‖ ^ 2
           else (1 / 2) * ‖g (swapAt p q η) - holeSign (stdSign _) p q η • g η‖ ^ 2)
         else 0) ≤
      2 *
        (if η p = none then
          (if η q = none then ϕ p ^ 2 * ‖g η‖ ^ 2
           else (1 / 2) *
             ‖ϕ q • g (swapAt p q η) - (ϕ p * holeSign (stdSign _) p q η) • g η‖ ^ 2)
         else 0) +
      lip ^ 2 * (if η p = none ∧ η q ≠ none then ‖g (swapAt p q η)‖ ^ 2 else 0) := by
    intro η
    by_cases hp0 : η p = none
    · by_cases hq0 : η q = none
      · simp only [hp0, hq0, ↓reduceIte, ne_eq, not_true_eq_false, and_false, mul_zero, add_zero]
        have hnn : 0 ≤ ϕ p ^ 2 * ‖g η‖ ^ 2 := by positivity
        linarith
      · simp only [hp0, hq0, ↓reduceIte, ne_eq, not_false_eq_true, and_self]
        let u : ℂ := g (swapAt p q η)
        let w : ℂ := holeSign (stdSign _) p q η • g η
        have hmul : (ϕ p * holeSign (stdSign _) p q η) • g η = ϕ p • w :=
          mul_smul (ϕ p) (holeSign (stdSign _) p q η) (g η)
        have hid : ϕ p • (u - w) = (ϕ q • u - ϕ p • w) + (ϕ p - ϕ q) • u := by
          rw [smul_sub, sub_smul]
          abel
        have hnorm_add :
            ‖ϕ p • (u - w)‖ ^ 2 ≤
              2 * ‖ϕ q • u - ϕ p • w‖ ^ 2 + 2 * ‖(ϕ p - ϕ q) • u‖ ^ 2 := by
          rw [hid]
          have h1 := pow_le_pow_left₀ (norm_nonneg _)
            (norm_add_le (ϕ q • u - ϕ p • w) ((ϕ p - ϕ q) • u)) 2
          nlinarith [sq_nonneg (‖ϕ q • u - ϕ p • w‖ - ‖(ϕ p - ϕ q) • u‖)]
        have hlhs : ‖ϕ p • (u - w)‖ ^ 2 = ϕ p ^ 2 * ‖u - w‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have herr : ‖(ϕ p - ϕ q) • u‖ ^ 2 ≤ lip ^ 2 * ‖u‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          exact mul_le_mul_of_nonneg_right hdiff_sq (sq_nonneg _)
        change ϕ p ^ 2 * ((1 / 2) * ‖u - w‖ ^ 2) ≤
          2 * ((1 / 2) * ‖ϕ q • u - (ϕ p * holeSign (stdSign _) p q η) • g η‖ ^ 2) +
            lip ^ 2 * ‖u‖ ^ 2
        rw [hmul]
        linarith
    · simp [hp0]
  unfold ordCost weightedOrdCost
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun η _ => hpoint η).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hswap_sum (sq_nonneg lip))

omit [NeZero L] in
lemma adj_add_single (hL : 2 ≤ L) (x : Sites .d3 L) (j : Fin Dim.d3.toNat) :
    (torusGraph Dim.d3.toNat L).Adj x (x + Pi.single j 1) := by
  refine ⟨fun h => ?_, j, Or.inl rfl⟩
  have h1 : (1 : ZMod L) = 0 := add_left_cancel (a := x j)
    (by simpa [add_zero] using (congrFun h j).symm)
  have h1_nat : ((1 : ℕ) : ZMod L) = 0 := by simpa using h1
  have hdvd : L ∣ 1 := (ZMod.natCast_eq_zero_iff 1 L).mp h1_nat
  have := Nat.le_of_dvd zero_lt_one hdvd
  omega

omit [NeZero L] in
lemma lip_nonneg_of_adj (hL : 2 ≤ L) (ϕ : Sites .d3 L → ℝ) {lip : ℝ}
    (hlip : ∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ lip) :
    0 ≤ lip :=
  let j₀ : Fin Dim.d3.toNat := ⟨0, by decide⟩
  (abs_nonneg _).trans (hlip 0 (0 + Pi.single j₀ 1) (adj_add_single hL 0 j₀))

omit [NeZero L] in
private lemma abs_sub_add_single_nat (hL : 2 ≤ L) (ϕ : Sites .d3 L → ℝ) {lip : ℝ}
    (hlip : ∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ lip)
    (x : Sites .d3 L) (j : Fin Dim.d3.toNat) (k : ℕ) :
    |ϕ (x + Pi.single j (k : ZMod L)) - ϕ x| ≤ (k : ℝ) * lip := by
  induction k with
  | zero => simp
  | succ k ih =>
    let y : Sites .d3 L := x + Pi.single j (k : ZMod L)
    have hstep_eq : x + Pi.single j ((k + 1 : ℕ) : ZMod L) = y + Pi.single j 1 := by
      funext i
      by_cases hij : i = j
      · subst hij
        simp [y, add_assoc]
      · simp [y, Pi.single_eq_of_ne hij]
    rw [hstep_eq]
    have h1 : ϕ (y + Pi.single j 1) - ϕ x =
        (ϕ (y + Pi.single j 1) - ϕ y) + (ϕ y - ϕ x) := by ring
    rw [h1]
    calc
      |(ϕ (y + Pi.single j 1) - ϕ y) + (ϕ y - ϕ x)|
        ≤ |ϕ (y + Pi.single j 1) - ϕ y| + |ϕ y - ϕ x| := abs_add_le _ _
      _ ≤ lip + (k : ℝ) * lip :=
          add_le_add (hlip y (y + Pi.single j 1) (adj_add_single hL y j)) ih
      _ = ((k + 1 : ℕ) : ℝ) * lip := by push_cast; ring

lemma image_boxPt_eq_cube {s : ℕ} (hsL : s ≤ L) (c : Sites .d3 L) :
    (boxIdx (fun _ : Fin Dim.d3.toNat => s)).image (boxPt c) = cube s c := by
  ext y
  simp only [Finset.mem_image, Exclusion.mem_boxIdx, cube, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨v, hv, rfl⟩ j
    simp only [boxPt, add_sub_cancel_left]
    rw [ZMod.val_natCast_of_lt ((hv j).trans_le hsL)]
    exact hv j
  · intro hy
    refine ⟨fun j => (y j - c j).val, hy, ?_⟩
    funext j
    simp only [boxPt, ZMod.natCast_zmod_val, add_sub_cancel]

lemma abs_sub_corner_le_of_mem_cube {m : ℕ} (_hm : 1 ≤ m) (hL : 2 * m + 1 ≤ L)
    (ϕ : Sites .d3 L → ℝ) {lip : ℝ}
    (hlip : ∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ lip)
    {c y : Sites .d3 L} (hy : y ∈ cube (2 * m + 1) c) :
    |ϕ y - ϕ c| ≤ 6 * (m : ℝ) * lip := by
  have hL2 : 2 ≤ L := by omega
  have hlip_nn : 0 ≤ lip := lip_nonneg_of_adj hL2 ϕ hlip
  rw [← image_boxPt_eq_cube hL c] at hy
  rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
  have hv_lt : ∀ j : Fin Dim.d3.toNat, v j < 2 * m + 1 := Exclusion.mem_boxIdx.mp hv
  let i₀ : Fin Dim.d3.toNat := ⟨0, by decide⟩
  let i₁ : Fin Dim.d3.toNat := ⟨1, by decide⟩
  let i₂ : Fin Dim.d3.toNat := ⟨2, by decide⟩
  have hpt : boxPt c v =
      c + Pi.single i₀ (v i₀ : ZMod L) + Pi.single i₁ (v i₁ : ZMod L) +
        Pi.single i₂ (v i₂ : ZMod L) := by
    funext i
    rcases i with ⟨i, hi⟩
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by
      change i < 3 at hi
      omega
    rcases hi3 with rfl | rfl | rfl <;>
      simp [i₀, i₁, i₂, boxPt, add_assoc]
  rw [hpt]
  let c₀ : Sites .d3 L := c + Pi.single i₀ (v i₀ : ZMod L)
  let c₁ : Sites .d3 L := c₀ + Pi.single i₁ (v i₁ : ZMod L)
  let c₂ : Sites .d3 L := c₁ + Pi.single i₂ (v i₂ : ZMod L)
  have hd0 := abs_sub_add_single_nat hL2 ϕ hlip c i₀ (v i₀)
  have hd1 := abs_sub_add_single_nat hL2 ϕ hlip c₀ i₁ (v i₁)
  have hd2 := abs_sub_add_single_nat hL2 ϕ hlip c₁ i₂ (v i₂)
  have hsplit : ϕ c₂ - ϕ c = (ϕ c₂ - ϕ c₁) + (ϕ c₁ - ϕ c₀) + (ϕ c₀ - ϕ c) := by ring
  have hv_sum : (v i₀ : ℝ) + (v i₁ : ℝ) + (v i₂ : ℝ) ≤ 6 * (m : ℝ) := by
    have h0 : v i₀ ≤ 2 * m := Nat.lt_succ_iff.mp (hv_lt i₀)
    have h1 : v i₁ ≤ 2 * m := Nat.lt_succ_iff.mp (hv_lt i₁)
    have h2 : v i₂ ≤ 2 * m := Nat.lt_succ_iff.mp (hv_lt i₂)
    have hsum : v i₀ + v i₁ + v i₂ ≤ 6 * m := by omega
    exact_mod_cast hsum
  change |ϕ c₂ - ϕ c| ≤ 6 * (m : ℝ) * lip
  calc
    |ϕ c₂ - ϕ c|
      ≤ |ϕ c₂ - ϕ c₁| + |ϕ c₁ - ϕ c₀| + |ϕ c₀ - ϕ c| := by
        rw [hsplit]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (v i₂ : ℝ) * lip + (v i₁ : ℝ) * lip + (v i₀ : ℝ) * lip :=
        add_le_add (add_le_add hd2 hd1) hd0
    _ = ((v i₀ : ℝ) + (v i₁ : ℝ) + (v i₂ : ℝ)) * lip := by ring
    _ ≤ 6 * (m : ℝ) * lip := mul_le_mul_of_nonneg_right hv_sum hlip_nn

/-- On any cube of side `2 * m + 1` containing a large-cutoff site `x₀`
with `18 * m * lip < |ϕ x₀|`, the squared cutoff `ϕ y ^ 2` at every site `y`
in the cube is comparable to `ϕ c ^ 2` at the corner `c`. -/
lemma large_cube_phi_sq_bounds {m : ℕ} (hm : 1 ≤ m) (hL : 2 * m + 1 ≤ L)
    (ϕ : Sites .d3 L → ℝ) {lip : ℝ}
    (hlip : ∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ lip)
    {c x₀ y : Sites .d3 L} (hx₀ : x₀ ∈ cube (2 * m + 1) c)
    (hlarge : 18 * (m : ℝ) * lip < |ϕ x₀|)
    (hy : y ∈ cube (2 * m + 1) c) :
    ϕ y ^ 2 ≤ (9 / 4) * ϕ c ^ 2 ∧ (9 / 4) * ϕ c ^ 2 ≤ 9 * ϕ y ^ 2 := by
  have hlip_nn : 0 ≤ lip := lip_nonneg_of_adj (by omega) ϕ hlip
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hml_nn : 0 ≤ 6 * (m : ℝ) * lip := by positivity
  have hx₀_osc := abs_sub_corner_le_of_mem_cube hm hL ϕ hlip hx₀
  have hy_osc := abs_sub_corner_le_of_mem_cube hm hL ϕ hlip hy
  have hx₀_le : |ϕ x₀| ≤ |ϕ c| + |ϕ x₀ - ϕ c| := by
    have := abs_add_le (ϕ c) (ϕ x₀ - ϕ c)
    simpa using this
  have hc_gt : 12 * (m : ℝ) * lip < |ϕ c| := by linarith
  have hc_pos : 0 ≤ |ϕ c| := abs_nonneg _
  have hy_upper : |ϕ y| ≤ (3 / 2) * |ϕ c| := by
    have h1 : |ϕ y| ≤ |ϕ c| + |ϕ y - ϕ c| := by
      have := abs_add_le (ϕ c) (ϕ y - ϕ c)
      simpa using this
    linarith
  have hy_lower : (1 / 2) * |ϕ c| ≤ |ϕ y| := by
    have h1 : |ϕ c| ≤ |ϕ y| + |ϕ y - ϕ c| := by
      have := abs_sub (ϕ y) (ϕ y - ϕ c)
      simpa using this
    linarith
  constructor
  · have hsq := pow_le_pow_left₀ (abs_nonneg (ϕ y)) hy_upper 2
    rw [sq_abs, mul_pow, sq_abs] at hsq
    linarith
  · have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (1 / 2) * |ϕ c|) hy_lower 2
    rw [mul_pow, sq_abs, sq_abs] at hsq
    linarith

end WeakExchange.CloseWeight
