-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.DyadicPathsMaximal
import Mathlib

/-!
# Dyadic cube averages and the stopped-path gradient estimate (Lemma 9.2)

This module formalizes the dyadic Whitney averaging operator `𝒮` (`whitneyAvg`) from
partitions `𝒲_u` of an exterior torus domain `E ⊆ Sites d L` into torus cubes, states
the precise geometric hypotheses from Section 9.1 / Lemma 9.1 (`WhitneyCubeFamily`)
together with the concrete Whitney scale `whitneyScale` and maximal aligned dyadic
cubes `maximalDyadicCubes`, and proves the stopped-path gradient estimate of Lemma 9.2
(`whitneyAvg_grad_sq_le` / `lemma_9_2`) with explicit constants and exact scale
dependencies on `b(x)`, `l`, and marked sites.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Paths

open HubbardCoexistence HubbardFerro HubbardSurface

/-! ## Partition projections and averaged Whitney operator -/

section AveragingOperator

/-- Projection `Π_𝒲` onto functions constant on each block `W ∈ 𝒲`, vanishing outside `⋃ 𝒲`. -/
def cubeProj {V H : Type*} [DecidableEq V] [AddCommMonoid H] [Module ℝ H]
    (𝒲 : Finset (Finset V)) (F : V → H) (x : V) : H :=
  ∑ W ∈ 𝒲, if x ∈ W then cubeMean W F else 0

/-- Mean `𝒮 = |U|⁻¹ ∑_{u ∈ U} Π_{𝒲_u}` over a finite family of shifted cube partitions. -/
def whitneyAvg {ι V H : Type*} [DecidableEq V] [AddCommMonoid H] [Module ℝ H]
    (U : Finset ι) (𝒲 : ι → Finset (Finset V)) (F : V → H) (x : V) : H :=
  (U.card : ℝ)⁻¹ • ∑ u ∈ U, cubeProj (𝒲 u) F x

lemma cubeProj_eq_cubeMean {V H : Type*} [DecidableEq V] [AddCommMonoid H] [Module ℝ H]
    {𝒲 : Finset (Finset V)} (hdisj : (𝒲 : Set (Finset V)).PairwiseDisjoint id)
    {W : Finset V} (hW : W ∈ 𝒲) {x : V} (hx : x ∈ W) (F : V → H) :
    cubeProj 𝒲 F x = cubeMean W F := by
  unfold cubeProj
  rw [Finset.sum_eq_single W]
  · simp [hx]
  · intro W' hW' hne
    have hnot : x ∉ W' := Finset.disjoint_left.mp (hdisj hW hW' hne.symm) hx
    simp [hnot]
  · intro hnot; exact (hnot hW).elim

lemma cubeProj_eq_zero_of_notMem {V H : Type*} [DecidableEq V] [AddCommMonoid H] [Module ℝ H]
    {𝒲 : Finset (Finset V)} {E : Finset V} (hsub : ∀ W ∈ 𝒲, W ⊆ E)
    {x : V} (hx : x ∉ E) (F : V → H) :
    cubeProj 𝒲 F x = 0 := by
  unfold cubeProj
  refine Finset.sum_eq_zero fun W hW => ?_
  have hxW : x ∉ W := fun h => hx (hsub W hW h)
  simp [hxW]

lemma cubeProj_const {V H : Type*} [DecidableEq V] [AddCommMonoid H] [Module ℝ H]
    {𝒲 : Finset (Finset V)} (hdisj : (𝒲 : Set (Finset V)).PairwiseDisjoint id)
    {x : V} (hcov : ∃ W ∈ 𝒲, x ∈ W) (c : H) :
    cubeProj 𝒲 (fun _ => c) x = c := by
  obtain ⟨W, hW, hx⟩ := hcov
  rw [cubeProj_eq_cubeMean hdisj hW hx]
  unfold cubeMean
  have hpos : (0 : ℝ) < (W.card : ℝ) := by
    have hne : W.Nonempty := ⟨x, hx⟩
    exact_mod_cast hne.card_pos
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ W.card, smul_smul,
    inv_mul_cancel₀ hpos.ne', one_smul]

lemma whitneyAvg_const {ι V H : Type*} [DecidableEq V] [AddCommMonoid H] [Module ℝ H]
    {U : Finset ι} (hU : U.Nonempty) {𝒲 : ι → Finset (Finset V)}
    (hdisj : ∀ u ∈ U, (𝒲 u : Set (Finset V)).PairwiseDisjoint id)
    {x : V} (hcov : ∀ u ∈ U, ∃ W ∈ 𝒲 u, x ∈ W) (c : H) :
    whitneyAvg U 𝒲 (fun _ => c) x = c := by
  unfold whitneyAvg
  have hpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hU.card_pos
  have hsum : ∑ u ∈ U, cubeProj (𝒲 u) (fun _ => c) x = ∑ _u ∈ U, c :=
    Finset.sum_congr rfl fun u hu => cubeProj_const (hdisj u hu) (hcov u hu) c
  rw [hsum, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ U.card, smul_smul,
    inv_mul_cancel₀ hpos.ne', one_smul]

lemma norm_cubeMean_sq_le {V H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {W : Finset V} (hW : W.Nonempty) (F : V → H) :
    ‖cubeMean W F‖ ^ 2 ≤ cubeMean W (fun z => ‖F z‖ ^ 2) := by
  have hWc : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast hW.card_pos
  have hnorm : ‖cubeMean W F‖ ≤ (W.card : ℝ)⁻¹ * ∑ z ∈ W, ‖F z‖ := by
    unfold cubeMean
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hWc.le)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hWc.le)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow] at hsq
  have hcs : (∑ z ∈ W, ‖F z‖) ^ 2 ≤ (W.card : ℝ) * ∑ z ∈ W, ‖F z‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  refine hsq.trans ?_
  calc
    ((W.card : ℝ)⁻¹) ^ 2 * (∑ z ∈ W, ‖F z‖) ^ 2
      ≤ ((W.card : ℝ)⁻¹) ^ 2 * ((W.card : ℝ) * ∑ z ∈ W, ‖F z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = cubeMean W (fun z => ‖F z‖ ^ 2) := by
        unfold cubeMean
        rw [smul_eq_mul]
        field_simp [hWc.ne']

/-- Pointwise Jensen inequality `‖𝒮 F x‖² ≤ (𝒮 ‖F‖²) x` used in Section 10. -/
lemma norm_whitneyAvg_sq_le {ι V H : Type*} [DecidableEq V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Finset ι} (hU : U.Nonempty) {𝒲 : ι → Finset (Finset V)}
    (hdisj : ∀ u ∈ U, (𝒲 u : Set (Finset V)).PairwiseDisjoint id)
    {x : V} (hcov : ∀ u ∈ U, ∃ W ∈ 𝒲 u, x ∈ W) (F : V → H) :
    ‖whitneyAvg U 𝒲 F x‖ ^ 2 ≤ whitneyAvg U 𝒲 (fun z => ‖F z‖ ^ 2) x := by
  have hUc : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hU.card_pos
  have hnorm : ‖whitneyAvg U 𝒲 F x‖ ≤ (U.card : ℝ)⁻¹ * ∑ u ∈ U, ‖cubeProj (𝒲 u) F x‖ := by
    unfold whitneyAvg
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hUc.le)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hUc.le)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow] at hsq
  have hcs : (∑ u ∈ U, ‖cubeProj (𝒲 u) F x‖) ^ 2 ≤
      (U.card : ℝ) * ∑ u ∈ U, ‖cubeProj (𝒲 u) F x‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hu_le : ∀ u ∈ U, ‖cubeProj (𝒲 u) F x‖ ^ 2 ≤
      cubeProj (𝒲 u) (fun z => ‖F z‖ ^ 2) x := by
    intro u hu
    obtain ⟨W, hW, hxW⟩ := hcov u hu
    rw [cubeProj_eq_cubeMean (hdisj u hu) hW hxW,
      cubeProj_eq_cubeMean (hdisj u hu) hW hxW]
    exact norm_cubeMean_sq_le ⟨x, hxW⟩ F
  calc
    ‖whitneyAvg U 𝒲 F x‖ ^ 2
      ≤ ((U.card : ℝ)⁻¹) ^ 2 * ((U.card : ℝ) * ∑ u ∈ U, ‖cubeProj (𝒲 u) F x‖ ^ 2) :=
        hsq.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))
    _ = (U.card : ℝ)⁻¹ * ∑ u ∈ U, ‖cubeProj (𝒲 u) F x‖ ^ 2 := by field_simp [hUc.ne']
    _ ≤ whitneyAvg U 𝒲 (fun z => ‖F z‖ ^ 2) x := by
        unfold whitneyAvg
        rw [smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hu_le) (inv_nonneg.mpr hUc.le)

end AveragingOperator

/-! ## Proof of Lemma 9.2 -/

section Lemma92

/-- The `C b`-neighborhood of `E₁` inside `E` containing all stopped coordinate paths
between adjacent Whitney cubes touching `E₁`. Both `dist(v, p) ≤ 3 b(p)` and
`dist(v, p) ≤ 6 b(v)` hold simultaneously for a witness `p ∈ E₁`. -/
def pathNeighborhood (d : Dim) {L : ℕ} [NeZero L]
    (E E₁ : Finset (Sites d L)) (b : Sites d L → ℝ) : Finset (Sites d L) :=
  E.filter fun v => ∃ p ∈ E₁,
    (torusMaxDist v p : ℝ) ≤ 3 * b p ∧ (torusMaxDist v p : ℝ) ≤ 6 * b v

lemma pathNeighborhood_subset {d : Dim} {L : ℕ} [NeZero L]
    (E E₁ : Finset (Sites d L)) (b : Sites d L → ℝ) :
    pathNeighborhood d E E₁ b ⊆ E :=
  Finset.filter_subset _ _

/-- Explicit free-bond prefactor in Lemma 9.2. -/
def dyadicPathFreeConst (d : Dim) (C_sep : ℝ) : ℝ :=
  C_sep * (48 * (d.toNat : ℝ) ^ 2 * (4 : ℝ) ^ (d.toNat + 1) * (4488 : ℝ) ^ d.toNat)

/-- Explicit marked-site prefactor in Lemma 9.2. -/
def dyadicPathMarkConst (d : Dim) (C_sep : ℝ) : ℝ :=
  C_sep * (144 * (d.toNat : ℝ) ^ 2 * (4 : ℝ) ^ (d.toNat + 1) * (4488 : ℝ) ^ d.toNat)

/-- Explicit wall-bond prefactor in Lemma 9.2. -/
def dyadicPathWallConst (d : Dim) (C_sep : ℝ) : ℝ :=
  C_sep * (48 * (d.toNat : ℝ) ^ 2 * (4 : ℝ) ^ (d.toNat + 1) * (4488 : ℝ) ^ d.toNat)

private lemma dim_two_le (d : Dim) : 2 ≤ d.toNat := by
  cases d <;> decide

private lemma dim_one_le (d : Dim) : 1 ≤ d.toNat :=
  (by norm_num : 1 ≤ 2).trans (dim_two_le d)

lemma WhitneyCubeFamily.scale_ge_one {d : Dim} {L : ℕ} [NeZero L]
    {E : Finset (Sites d L)} {b : Sites d L → ℝ} {ς C_sep : ℝ}
    {ι : Type*} {U : Finset ι} {𝒲 : ι → Finset (Finset (Sites d L))}
    (hW : WhitneyCubeFamily d L E b ς C_sep U 𝒲) {x : Sites d L} (hx : x ∈ E) :
    1 ≤ b x := by
  obtain ⟨u, hu⟩ := hW.shifts_nonempty
  obtain ⟨W, hWu, hxW⟩ := hW.cover_E u hu x hx
  obtain ⟨q, _, hq1, _, _, _, hsc⟩ := hW.cube_data u hu W hWu
  have h1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  exact h1.trans (hsc x hxW).2

private lemma torusPath_mem_pair_of_adj {D L : ℕ} [NeZero L] {x₀ y₀ : Site D L}
    (hadj : (torusGraph D L).Adj x₀ y₀) {v : Site D L} (hv : v ∈ torusPath x₀ y₀) :
    v = x₀ ∨ v = y₀ := by
  have hd1 : torusMaxDist x₀ y₀ ≤ 1 := torusMaxDist_le_one_of_adj hadj
  obtain ⟨_, j₀, hstep⟩ := hadj
  have hsame : ∀ i : Fin D, i ≠ j₀ → y₀ i = x₀ i := by
    intro i hi
    rcases hstep with hp | hm
    · rw [hp]; simp [Pi.single_eq_of_ne hi]
    · rw [hm]; simp [Pi.single_eq_of_ne hi]
  rcases (mem_torusPath x₀ y₀).mp hv with rfl | ⟨j, t, ht, rfl⟩
  · exact Or.inr rfl
  · have hjeq : j = j₀ := by
      by_contra hne
      rw [hsame j hne, torusDist1D_self] at ht
      omega
    subst hjeq
    have ht0 : t = 0 := by
      have := ht.trans_le ((torusDist1D_le_torusMaxDist x₀ y₀ j).trans hd1)
      omega
    subst ht0
    left
    funext i
    unfold torusSegPt
    by_cases hij : i = j
    · subst hij; simp
    · have hne : ¬ i = j := hij
      by_cases hlt : i.val < j.val <;> simp [hlt, hne, hsame i hij]

/-- Volume-packing bound: at most `((2 R + 1) / q_lo)^d` pairwise-disjoint subsets of
`torusBall v R`, each of cardinality at least `q_lo^d`, can exist. -/
private lemma card_disjoint_in_torusBall_le {d : Dim} {L : ℕ} [NeZero L]
    {S : Finset (Finset (Sites d L))}
    (hdisj : (S : Set (Finset (Sites d L))).PairwiseDisjoint id)
    (v : Sites d L) (R : ℕ) {q_lo : ℝ} (hq_lo : 0 < q_lo)
    (hball : ∀ W ∈ S, W ⊆ torusBall v R)
    (hcard : ∀ W ∈ S, q_lo ^ d.toNat ≤ (W.card : ℝ)) :
    (S.card : ℝ) ≤ ((2 * (R : ℝ) + 1) / q_lo) ^ d.toNat := by
  have hpos : 0 < q_lo ^ d.toNat := pow_pos hq_lo d.toNat
  have hsum_lo : (S.card : ℝ) * q_lo ^ d.toNat ≤ ∑ W ∈ S, (W.card : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hcard
  have hsum_hi : (∑ W ∈ S, (W.card : ℝ)) ≤ ((2 * (R : ℝ) + 1)) ^ d.toNat := by
    have hnat : (∑ W ∈ S, W.card) ≤ (2 * R + 1) ^ d.toNat := by
      have hbi : (S.biUnion id).card = ∑ W ∈ S, W.card := Finset.card_biUnion hdisj
      rw [← hbi]
      exact (Finset.card_le_card (Finset.biUnion_subset.mpr hball)).trans (card_torusBall_le v R)
    exact_mod_cast hnat
  rw [div_pow, le_div_iff₀ hpos]
  exact hsum_lo.trans hsum_hi

/-- Geometric properties of two distinct cubes `W = cube q w` and `W' = cube q' w'` in `𝒲 u`
connected by at least one bond `(x₀, y₀) ∈ bonds d L E₁`. -/
private lemma active_cubes_geometry {d : Dim} {L : ℕ} [NeZero L]
    {E E₁ : Finset (Sites d L)} (hE₁ : E₁ ⊆ E)
    {b : Sites d L → ℝ} {ς C_sep : ℝ}
    {ι : Type*} {U : Finset ι} {𝒲 : ι → Finset (Finset (Sites d L))}
    (hW : WhitneyCubeFamily d L E b ς C_sep U 𝒲)
    {u : ι} (_hu : u ∈ U)
    {W W' : Finset (Sites d L)} (_hWu : W ∈ 𝒲 u) (_hW'u : W' ∈ 𝒲 u)
    {q q' : ℕ} {w w' : Sites d L}
    (hq1 : 1 ≤ q) (hq'1 : 1 ≤ q')
    (hWeq : W = cube q w) (hW'eq : W' = cube q' w')
    (hadm : 1 < q → ∀ x ∈ W, ∀ p ∉ E, (q : ℝ) ≤ ς * (torusMaxDist x p : ℝ))
    (hadm' : 1 < q' → ∀ x ∈ W', ∀ p ∉ E, (q' : ℝ) ≤ ς * (torusMaxDist x p : ℝ))
    (hsc : ∀ x ∈ W, (1 / 4 : ℝ) * b x ≤ (q : ℝ) ∧ (q : ℝ) ≤ b x)
    (hsc' : ∀ x ∈ W', (1 / 4 : ℝ) * b x ≤ (q' : ℝ) ∧ (q' : ℝ) ≤ b x)
    {x₀ y₀ : Sites d L} (he₀ : (x₀, y₀) ∈ bonds d L E₁)
    (hx₀W : x₀ ∈ W) (hy₀W' : y₀ ∈ W') :
    q' ≤ 4 * q ∧
    q ≤ 4 * q' ∧
    (∀ z ∈ W, ∀ z' ∈ W', torusMaxDist z z' ≤ 8 * q) ∧
    (∀ y' ∈ W', y' ∈ torusBall w (5 * q)) ∧
    (∀ z ∈ W, ∀ z' ∈ W', ∀ v ∈ torusPath z z',
      v ∈ pathNeighborhood d E E₁ b ∧
      b v ≤ 6 * (q : ℝ) ∧
      (q : ℝ) ≤ 2 * b v ∧
      (∀ y ∈ W, y ∈ torusBall v ⌊8 * b v⌋₊)) := by
  obtain ⟨hxy₁, hadj₀⟩ := Finset.mem_filter.mp he₀
  obtain ⟨hx₀E₁, hy₀E₁⟩ := Finset.mem_product.mp hxy₁
  dsimp only at hx₀E₁ hy₀E₁ hadj₀
  have hx₀E : x₀ ∈ E := hE₁ hx₀E₁
  have hy₀E : y₀ ∈ E := hE₁ hy₀E₁
  have hd₀ : torusMaxDist x₀ y₀ ≤ 1 := torusMaxDist_le_one_of_adj hadj₀
  have hd₀_real : (torusMaxDist x₀ y₀ : ℝ) ≤ 1 := by exact_mod_cast hd₀
  have hς6 : ς ≤ 1 / 6 := hW.ς_le
  have hς0 : 0 ≤ ς := hW.ς_nonneg
  have hq'_le : q' ≤ 4 * q := by
    have h1 : (q' : ℝ) ≤ b y₀ := (hsc' y₀ hy₀W').2
    have h2 : b y₀ ≤ b x₀ + ς * (torusMaxDist x₀ y₀ : ℝ) := hW.scale_lipschitz x₀ hx₀E y₀ hy₀E
    have h3 : b x₀ ≤ 4 * (q : ℝ) := by linarith [(hsc x₀ hx₀W).1]
    have h4 : (q' : ℝ) < (4 * q + 1 : ℕ) := by push_cast; nlinarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast h4)
  have hq_le : q ≤ 4 * q' := by
    have h1 : (q : ℝ) ≤ b x₀ := (hsc x₀ hx₀W).2
    have h2 : b x₀ ≤ b y₀ + ς * (torusMaxDist y₀ x₀ : ℝ) := hW.scale_lipschitz y₀ hy₀E x₀ hx₀E
    have h2' : (torusMaxDist y₀ x₀ : ℝ) ≤ 1 := by rw [torusMaxDist_comm]; exact hd₀_real
    have h3 : b y₀ ≤ 4 * (q' : ℝ) := by linarith [(hsc' y₀ hy₀W').1]
    have h4 : (q : ℝ) < (4 * q' + 1 : ℕ) := by push_cast; nlinarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast h4)
  let qstar := max q q'
  have hqstar_le : qstar ≤ 4 * q := max_le (by omega) hq'_le
  have hzz'_tight : ∀ z ∈ W, ∀ z' ∈ W', torusMaxDist z z' ≤ q + q' - 1 := by
    intro z hz z' hz'
    have hzx : torusMaxDist z x₀ ≤ q - 1 :=
      torusMaxDist_le_of_mem_cube hq1 (hWeq ▸ hz) (hWeq ▸ hx₀W)
    have hyz' : torusMaxDist y₀ z' ≤ q' - 1 :=
      torusMaxDist_le_of_mem_cube hq'1 (hW'eq ▸ hy₀W') (hW'eq ▸ hz')
    have htri := (torusMaxDist_triangle z x₀ z').trans
      (Nat.add_le_add_left (torusMaxDist_triangle x₀ y₀ z') _)
    omega
  have hzz'_8q : ∀ z ∈ W, ∀ z' ∈ W', torusMaxDist z z' ≤ 8 * q := by
    intro z hz z' hz'
    have := hzz'_tight z hz z' hz'
    omega
  have hW'_ball : ∀ y' ∈ W', y' ∈ torusBall w (5 * q) := by
    intro y' hy'
    rw [mem_torusBall]
    have hy'y₀ : torusMaxDist y' y₀ ≤ q' - 1 :=
      torusMaxDist_le_of_mem_cube hq'1 (hW'eq ▸ hy') (hW'eq ▸ hy₀W')
    have hx₀w : torusMaxDist x₀ w ≤ q - 1 :=
      torusMaxDist_le_of_mem_cube hq1 (hWeq ▸ hx₀W) (mem_cube_self hq1 w)
    have hy₀x₀ : torusMaxDist y₀ x₀ ≤ 1 := by rw [torusMaxDist_comm]; exact hd₀
    have htri := (torusMaxDist_triangle y' y₀ w).trans
      (Nat.add_le_add_left (torusMaxDist_triangle y₀ x₀ w) _)
    omega
  refine ⟨hq'_le, hq_le, hzz'_8q, hW'_ball, ?_⟩
  intro z hz z' hz' v hv
  by_cases hqstar1 : qstar = 1
  · have hq_eq1 : q = 1 := by have : q ≤ qstar := le_max_left _ _; omega
    have hq'_eq1 : q' = 1 := by have : q' ≤ qstar := le_max_right _ _; omega
    have hW_sing : W = {x₀} := by
      rw [hWeq, hq_eq1, cube_one] at hx₀W ⊢
      rw [Finset.mem_singleton.mp hx₀W]
    have hW'_sing : W' = {y₀} := by
      rw [hW'eq, hq'_eq1, cube_one] at hy₀W' ⊢
      rw [Finset.mem_singleton.mp hy₀W']
    have hz_eq : z = x₀ := Finset.mem_singleton.mp (hW_sing ▸ hz)
    have hz'_eq : z' = y₀ := Finset.mem_singleton.mp (hW'_sing ▸ hz')
    rw [hz_eq, hz'_eq] at hv
    have hv_pair := torusPath_mem_pair_of_adj hadj₀ hv
    have hvE : v ∈ E := by rcases hv_pair with rfl | rfl <;> assumption
    have hbv1 : 1 ≤ b v := hW.scale_ge_one hvE
    have hbx₀1 : 1 ≤ b x₀ := hW.scale_ge_one hx₀E
    have hdist_vx₀ : (torusMaxDist v x₀ : ℝ) ≤ 1 := by
      rcases hv_pair with rfl | rfl
      · simp
      · rw [torusMaxDist_comm]; exact hd₀_real
    have hpn : v ∈ pathNeighborhood d E E₁ b := by
      refine Finset.mem_filter.mpr ⟨hvE, x₀, hx₀E₁, by linarith, by linarith⟩
    have hbv6 : b v ≤ 6 * (q : ℝ) := by
      have hlip := hW.scale_lipschitz x₀ hx₀E v hvE
      have hbx₀4 : b x₀ ≤ 4 * (q : ℝ) := by linarith [(hsc x₀ hx₀W).1]
      have hvx : (torusMaxDist x₀ v : ℝ) ≤ 1 := by rw [torusMaxDist_comm]; exact hdist_vx₀
      rw [hq_eq1] at hbx₀4 ⊢
      nlinarith
    have hq2bv : (q : ℝ) ≤ 2 * b v := by rw [hq_eq1]; push_cast; linarith
    refine ⟨hpn, hbv6, hq2bv, fun y hy => ?_⟩
    have hy_eq : y = x₀ := Finset.mem_singleton.mp (hW_sing ▸ hy)
    rw [hy_eq, mem_torusBall, torusMaxDist_comm]
    have h1 : torusMaxDist v x₀ ≤ 1 := by exact_mod_cast hdist_vx₀
    have hfl : 1 ≤ ⌊8 * b v⌋₊ := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ 8 * b v by push_cast; linarith)
    exact h1.trans hfl
  · have hqstar2 : 2 ≤ qstar := by
      have : 1 ≤ qstar := hq1.trans (le_max_left q q')
      omega
    have hzz'_2qs : torusMaxDist z z' ≤ 2 * qstar - 1 := by
      have := hzz'_tight z hz z' hz'
      have h1 : q ≤ qstar := le_max_left q q'
      have h2 : q' ≤ qstar := le_max_right q q'
      omega
    have hpstar : ∃ p ∈ E₁,
        torusMaxDist v p ≤ 3 * qstar - 1 ∧
        torusMaxDist x₀ p ≤ 1 ∧
        (qstar : ℝ) ≤ b p ∧
        (∀ r ∉ E, (qstar : ℝ) ≤ ς * (torusMaxDist p r : ℝ)) := by
      rcases le_total q' q with hq'q | hqq'
      · have hqs_eq : qstar = q := max_eq_left hq'q
        refine ⟨x₀, hx₀E₁, ?_, by simp, ?_, ?_⟩
        · have hvz : torusMaxDist v z ≤ torusMaxDist z z' := by
            rw [torusMaxDist_comm]; exact torusPath_dist_left z z' hv
          have hzx₀ : torusMaxDist z x₀ ≤ q - 1 :=
            torusMaxDist_le_of_mem_cube hq1 (hWeq ▸ hz) (hWeq ▸ hx₀W)
          have htri := torusMaxDist_triangle v z x₀
          omega
        · rw [hqs_eq]; exact (hsc x₀ hx₀W).2
        · intro r hr
          rw [hqs_eq]
          exact hadm (by omega) x₀ hx₀W r hr
      · have hqs_eq : qstar = q' := max_eq_right hqq'
        refine ⟨y₀, hy₀E₁, ?_, hd₀, ?_, ?_⟩
        · have hvz' : torusMaxDist v z' ≤ torusMaxDist z z' := torusPath_dist_right z z' hv
          have hz'y₀ : torusMaxDist z' y₀ ≤ q' - 1 :=
            torusMaxDist_le_of_mem_cube hq'1 (hW'eq ▸ hz') (hW'eq ▸ hy₀W')
          have htri := torusMaxDist_triangle v z' y₀
          omega
        · rw [hqs_eq]; exact (hsc' y₀ hy₀W').2
        · intro r hr
          rw [hqs_eq]
          exact hadm' (by omega) y₀ hy₀W' r hr
    obtain ⟨p, hpE₁, hvp, hx₀p, hqs_bp, hp_adm⟩ := hpstar
    have hpE : p ∈ E := hE₁ hpE₁
    have hvp_real : (torusMaxDist v p : ℝ) ≤ 3 * (qstar : ℝ) - 1 := by
      have h1 : 1 ≤ 3 * qstar := by omega
      have hc : (torusMaxDist v p : ℝ) ≤ ((3 * qstar - 1 : ℕ) : ℝ) := by exact_mod_cast hvp
      rwa [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hc
    have hvE : v ∈ E := by
      by_contra hv_notE
      have hadm_v := hp_adm v hv_notE
      rw [torusMaxDist_comm] at hadm_v
      have hqs_pos : (2 : ℝ) ≤ (qstar : ℝ) := by exact_mod_cast hqstar2
      nlinarith
    have hqs_2bv : (qstar : ℝ) ≤ 2 * b v := by
      have hlip := hW.scale_lipschitz v hvE p hpE
      nlinarith
    have hpn : v ∈ pathNeighborhood d E E₁ b := by
      refine Finset.mem_filter.mpr ⟨hvE, p, hpE₁, by linarith, by linarith⟩
    have hq_2bv : (q : ℝ) ≤ 2 * b v := by
      have hq_qs : (q : ℝ) ≤ (qstar : ℝ) := by exact_mod_cast le_max_left q q'
      exact hq_qs.trans hqs_2bv
    have hbv_6q : b v ≤ 6 * (q : ℝ) := by
      have hx₀v : torusMaxDist x₀ v ≤ 9 * q := by
        have hx₀z : torusMaxDist x₀ z ≤ q - 1 :=
          torusMaxDist_le_of_mem_cube hq1 (hWeq ▸ hx₀W) (hWeq ▸ hz)
        have hzv : torusMaxDist z v ≤ torusMaxDist z z' := torusPath_dist_left z z' hv
        have htri := torusMaxDist_triangle x₀ z v
        have hqs4 : qstar ≤ 4 * q := hqstar_le
        omega
      have hx₀v_real : (torusMaxDist x₀ v : ℝ) ≤ 9 * (q : ℝ) := by exact_mod_cast hx₀v
      have hlip := hW.scale_lipschitz x₀ hx₀E v hvE
      have hbx₀4 : b x₀ ≤ 4 * (q : ℝ) := by linarith [(hsc x₀ hx₀W).1]
      nlinarith
    refine ⟨hpn, hbv_6q, hq_2bv, fun y hy => ?_⟩
    rw [mem_torusBall]
    have hyx₀ : torusMaxDist y x₀ ≤ q - 1 :=
      torusMaxDist_le_of_mem_cube hq1 (hWeq ▸ hy) (hWeq ▸ hx₀W)
    have hyv_nat : torusMaxDist y v ≤ 4 * qstar - 1 := by
      have htri := (torusMaxDist_triangle y x₀ v).trans
        (Nat.add_le_add_left (torusMaxDist_triangle x₀ p v) _)
      have hq_qs : q ≤ qstar := le_max_left q q'
      rw [torusMaxDist_comm v p] at hvp
      omega
    have hyv_real : (torusMaxDist y v : ℝ) ≤ 8 * b v := by
      have hc : (torusMaxDist y v : ℝ) ≤ (4 * (qstar : ℝ)) := by
        have : torusMaxDist y v ≤ 4 * qstar := hyv_nat.trans (Nat.sub_le _ _)
        exact_mod_cast this
      linarith
    exact Nat.le_floor hyv_real

/-- Single-bond Cauchy-Schwarz reduction over shifts `u ∈ U` using Lemma 9.1(c). -/
private lemma whitneyAvg_single_bond_sq_le {d : Dim} {L : ℕ} [NeZero L]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {E : Finset (Sites d L)} {b : Sites d L → ℝ} {ς C_sep : ℝ}
    {ι : Type*} {U : Finset ι} {𝒲 : ι → Finset (Finset (Sites d L))}
    (hW : WhitneyCubeFamily d L E b ς C_sep U 𝒲)
    (F : Sites d L → H) {e₀ : Sites d L × Sites d L} (he₀ : e₀ ∈ bonds d L E) :
    let U_sep := U.filter fun u => ¬ ∃ W ∈ 𝒲 u, e₀.1 ∈ W ∧ e₀.2 ∈ W
    ‖whitneyAvg U 𝒲 F e₀.1 - whitneyAvg U 𝒲 F e₀.2‖ ^ 2 ≤
      C_sep * (U.card : ℝ)⁻¹ *
        ∑ u ∈ U_sep, (1 / b e₀.1) * ‖cubeProj (𝒲 u) F e₀.1 - cubeProj (𝒲 u) F e₀.2‖ ^ 2 := by
  intro U_sep
  have hUc : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hW.shifts_nonempty.card_pos
  have hdiff : whitneyAvg U 𝒲 F e₀.1 - whitneyAvg U 𝒲 F e₀.2 =
      (U.card : ℝ)⁻¹ • ∑ u ∈ U_sep, (cubeProj (𝒲 u) F e₀.1 - cubeProj (𝒲 u) F e₀.2) := by
    unfold whitneyAvg
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun u => ¬ ∃ W ∈ 𝒲 u, e₀.1 ∈ W ∧ e₀.2 ∈ W) U)]
    intro u hu hnot
    simp only [Finset.mem_filter, hu, true_and, not_not] at hnot
    obtain ⟨W, hWu, h1, h2⟩ := hnot
    rw [cubeProj_eq_cubeMean (hW.pairwiseDisjoint u hu) hWu h1,
      cubeProj_eq_cubeMean (hW.pairwiseDisjoint u hu) hWu h2, sub_self]
  have hnorm : ‖whitneyAvg U 𝒲 F e₀.1 - whitneyAvg U 𝒲 F e₀.2‖ ≤
      (U.card : ℝ)⁻¹ * ∑ u ∈ U_sep, ‖cubeProj (𝒲 u) F e₀.1 - cubeProj (𝒲 u) F e₀.2‖ := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hUc.le)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hUc.le)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow] at hsq
  have hcs : (∑ u ∈ U_sep, ‖cubeProj (𝒲 u) F e₀.1 - cubeProj (𝒲 u) F e₀.2‖) ^ 2 ≤
      (U_sep.card : ℝ) * ∑ u ∈ U_sep, ‖cubeProj (𝒲 u) F e₀.1 - cubeProj (𝒲 u) F e₀.2‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hprob := hW.bond_sep_prob e₀ he₀
  have hsum_nn : 0 ≤ ∑ u ∈ U_sep, ‖cubeProj (𝒲 u) F e₀.1 - cubeProj (𝒲 u) F e₀.2‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    ‖whitneyAvg U 𝒲 F e₀.1 - whitneyAvg U 𝒲 F e₀.2‖ ^ 2
      ≤ ((U.card : ℝ)⁻¹) ^ 2 *
          ((U_sep.card : ℝ) *
            ∑ u ∈ U_sep, ‖cubeProj (𝒲 u) F e₀.1 - cubeProj (𝒲 u) F e₀.2‖ ^ 2) :=
        hsq.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))
    _ = ((U_sep.card : ℝ) / (U.card : ℝ)) *
          ((U.card : ℝ)⁻¹ *
            ∑ u ∈ U_sep, ‖cubeProj (𝒲 u) F e₀.1 - cubeProj (𝒲 u) F e₀.2‖ ^ 2) := by
        field_simp [hUc.ne']
    _ ≤ (C_sep / b e₀.1) *
          ((U.card : ℝ)⁻¹ *
            ∑ u ∈ U_sep, ‖cubeProj (𝒲 u) F e₀.1 - cubeProj (𝒲 u) F e₀.2‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hprob (mul_nonneg (inv_nonneg.mpr hUc.le) hsum_nn)
    _ = C_sep * (U.card : ℝ)⁻¹ *
          ∑ u ∈ U_sep, (1 / b e₀.1) * ‖cubeProj (𝒲 u) F e₀.1 - cubeProj (𝒲 u) F e₀.2‖ ^ 2 := by
        rw [← Finset.mul_sum]
        ring

/-- **Lemma 9.2 (Stopped-path gradient estimate for dyadic Whitney cube averages).**
For any vector-valued function `F : Sites d L → H` vanishing at stops (`∀ x ∈ E, stop x → F x = 0`),
any subset `E₁ ⊆ E`, and any wall relation `wall` of minimum coordinate spacing `l ≥ 1`,
the `E₁`-bond Dirichlet sum of `𝒮 F = whitneyAvg U 𝒲 F` is bounded by the free-bond sum,
the `1 / b(x)`-weighted marked-site sum, and the `(1 / b(x) + 1 / l)`-weighted wall-bond sum
over `Y = pathNeighborhood d E E₁ b`, with completely explicit constants. -/
theorem whitneyAvg_grad_sq_le {d : Dim} {L l : ℕ} [NeZero L]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (hL : 2 ≤ L) (hl : 1 ≤ l)
    {E E₁ : Finset (Sites d L)} (hE₁ : E₁ ⊆ E)
    {b : Sites d L → ℝ} {ς C_sep : ℝ}
    {ι : Type*} {U : Finset ι} {𝒲 : ι → Finset (Finset (Sites d L))}
    (hW : WhitneyCubeFamily d L E b ς C_sep U 𝒲)
    (stop : Sites d L → Prop) [DecidablePred stop]
    (wall : Sites d L → Sites d L → Prop) [DecidableRel wall]
    (hsp : HasWallSpacing l wall)
    (F : Sites d L → H) (hzero : ∀ x ∈ E, stop x → F x = 0) :
    let Y := pathNeighborhood d E E₁ b
    let G := torusGraph d.toNat L
    ∑ e ∈ bonds d L E₁, ‖whitneyAvg U 𝒲 F e.1 - whitneyAvg U 𝒲 F e.2‖ ^ 2 ≤
      dyadicPathFreeConst d C_sep *
        (∑ e ∈ (bonds d L Y).filter (IsFreeBond G E stop wall), ‖F e.1 - F e.2‖ ^ 2) +
      dyadicPathMarkConst d C_sep *
        (∑ x ∈ markedSites G E Y stop F, (1 / b x) * ‖F x‖ ^ 2) +
      dyadicPathWallConst d C_sep *
        (∑ e ∈ (bonds d L Y).filter (IsWallBond G E stop wall),
          (1 / b e.1 + 1 / (l : ℝ)) * ‖F e.1 - F e.2‖ ^ 2) := by
  intro Y G
  let D := d.toNat
  have hD1 : 1 ≤ D := dim_one_le d
  have hD2 : 2 ≤ D := dim_two_le d
  have hYE : Y ⊆ E := pathNeighborhood_subset E E₁ b
  have hUc : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hW.shifts_nonempty.card_pos
  have hbonds_sub : bonds d L E₁ ⊆ bonds d L E := by
    intro e he
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp he
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hE₁ hx, hE₁ hy⟩, h2⟩
  let P_free := IsFreeBond G E stop wall
  let P_wall := IsWallBond G E stop wall
  let M_Y := markedSites G E Y stop F
  let K_free : ℝ := 48 * (D : ℝ) ^ 2 * (4 : ℝ) ^ (D + 1)
  let K_mark : ℝ := 144 * (D : ℝ) ^ 2 * (4 : ℝ) ^ (D + 1)
  let K_wall : ℝ := 48 * (D : ℝ) ^ 2 * (4 : ℝ) ^ (D + 1)
  -- Key fixed-shift estimate for each `u ∈ U`
  have hfixed_u : ∀ u ∈ U,
      ∑ e₀ ∈ bonds d L E₁,
        (if ¬ ∃ W ∈ 𝒲 u, e₀.1 ∈ W ∧ e₀.2 ∈ W then
          (1 / b e₀.1) * ‖cubeProj (𝒲 u) F e₀.1 - cubeProj (𝒲 u) F e₀.2‖ ^ 2
        else 0) ≤
      (4488 : ℝ) ^ D *
        (K_free * (∑ e ∈ (bonds d L Y).filter P_free, ‖F e.1 - F e.2‖ ^ 2) +
         K_mark * (∑ x ∈ M_Y, (1 / b x) * ‖F x‖ ^ 2) +
         K_wall * (∑ e ∈ (bonds d L Y).filter P_wall,
           (1 / b e.1 + 1 / (l : ℝ)) * ‖F e.1 - F e.2‖ ^ 2)) := by
    intro u hu
    let activePairs : Finset (Finset (Sites d L) × Finset (Sites d L)) :=
      ((𝒲 u) ×ˢ (𝒲 u)).filter fun P =>
        P.1 ≠ P.2 ∧ ∃ e₀ ∈ bonds d L E₁, e₀.1 ∈ P.1 ∧ e₀.2 ∈ P.2
    let pairBonds (P : Finset (Sites d L) × Finset (Sites d L)) :
        Finset (Sites d L × Sites d L) :=
      (bonds d L E₁).filter fun e₀ => e₀.1 ∈ P.1 ∧ e₀.2 ∈ P.2
    let Y_pair (P : Finset (Sites d L) × Finset (Sites d L)) : Finset (Sites d L) :=
      Y.filter fun v => ∃ z ∈ P.1, ∃ z' ∈ P.2, v ∈ torusPath z z'
    -- Decompose the bond sum over `e₀ ∈ bonds d L E₁` by the unique pair `(W, W') ∈ activePairs`
    have hdecomp :
        ∑ e₀ ∈ bonds d L E₁,
          (if ¬ ∃ W ∈ 𝒲 u, e₀.1 ∈ W ∧ e₀.2 ∈ W then
            (1 / b e₀.1) * ‖cubeProj (𝒲 u) F e₀.1 - cubeProj (𝒲 u) F e₀.2‖ ^ 2
          else 0) ≤
        ∑ P ∈ activePairs,
          ∑ e₀ ∈ pairBonds P, (1 / b e₀.1) * ‖cubeMean P.1 F - cubeMean P.2 F‖ ^ 2 := by
      have hpoint : ∀ e₀ ∈ bonds d L E₁,
          (if ¬ ∃ W ∈ 𝒲 u, e₀.1 ∈ W ∧ e₀.2 ∈ W then
            (1 / b e₀.1) * ‖cubeProj (𝒲 u) F e₀.1 - cubeProj (𝒲 u) F e₀.2‖ ^ 2
          else 0) ≤
          ∑ P ∈ activePairs,
            if e₀ ∈ pairBonds P then
              (1 / b e₀.1) * ‖cubeMean P.1 F - cubeMean P.2 F‖ ^ 2
            else 0 := by
        intro e₀ he₀
        by_cases hsame : ∃ W ∈ 𝒲 u, e₀.1 ∈ W ∧ e₀.2 ∈ W
        · simp only [hsame, not_true_eq_false, ↓reduceIte]
          refine Finset.sum_nonneg fun P _ => ?_
          split
          · rename_i hmemP
            have he₀E : e₀.1 ∈ E := hE₁ (Finset.mem_product.mp (Finset.mem_filter.mp he₀).1).1
            have hb1 : 0 < b e₀.1 := lt_of_lt_of_le zero_lt_one (hW.scale_ge_one he₀E)
            positivity
          · exact le_rfl
        · simp only [hsame, not_false_eq_true, ↓reduceIte]
          obtain ⟨hxy₁, _⟩ := Finset.mem_filter.mp he₀
          obtain ⟨hx₁, hy₁⟩ := Finset.mem_product.mp hxy₁
          obtain ⟨W, hWu, hxW⟩ := hW.cover_E u hu e₀.1 (hE₁ hx₁)
          obtain ⟨W', hW'u, hyW'⟩ := hW.cover_E u hu e₀.2 (hE₁ hy₁)
          have hneWW' : W ≠ W' := fun heq => hsame ⟨W, hWu, hxW, heq ▸ hyW'⟩
          have hP_act : (W, W') ∈ activePairs :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hWu, hW'u⟩, hneWW', ⟨e₀, he₀, hxW, hyW'⟩⟩
          have he₀P : e₀ ∈ pairBonds (W, W') :=
            Finset.mem_filter.mpr ⟨he₀, hxW, hyW'⟩
          rw [cubeProj_eq_cubeMean (hW.pairwiseDisjoint u hu) hWu hxW,
            cubeProj_eq_cubeMean (hW.pairwiseDisjoint u hu) hW'u hyW']
          have hterm : (1 / b e₀.1) * ‖cubeMean W F - cubeMean W' F‖ ^ 2 =
              if e₀ ∈ pairBonds (W, W') then
                (1 / b e₀.1) * ‖cubeMean (W, W').1 F - cubeMean (W, W').2 F‖ ^ 2
              else 0 := by simp [he₀P]
          rw [hterm]
          refine Finset.single_le_sum (f := fun P =>
            if e₀ ∈ pairBonds P then (1 / b e₀.1) * ‖cubeMean P.1 F - cubeMean P.2 F‖ ^ 2 else 0)
            (fun P _ => ?_) hP_act
          split
          · have hb1 : 0 < b e₀.1 := lt_of_lt_of_le zero_lt_one (hW.scale_ge_one (hE₁ hx₁))
            positivity
          · exact le_rfl
      refine (Finset.sum_le_sum hpoint).trans ?_
      rw [Finset.sum_comm]
      refine le_of_eq (Finset.sum_congr rfl fun P _ => ?_)
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    -- Single active pair bound
    have hpair_bound : ∀ P ∈ activePairs,
        ∑ e₀ ∈ pairBonds P, (1 / b e₀.1) * ‖cubeMean P.1 F - cubeMean P.2 F‖ ^ 2 ≤
          K_free * (∑ e ∈ (bonds d L (Y_pair P)).filter P_free, ‖F e.1 - F e.2‖ ^ 2) +
          K_mark * (∑ x ∈ markedSites G E (Y_pair P) stop F, (1 / b x) * ‖F x‖ ^ 2) +
          K_wall * (∑ e ∈ (bonds d L (Y_pair P)).filter P_wall,
            (1 / b e.1 + 1 / (l : ℝ)) * ‖F e.1 - F e.2‖ ^ 2) := by
      intro P hP
      rcases P with ⟨W, W'⟩
      obtain ⟨hWW', hneWW', e₀_wit, he₀_wit, hx₀_wit, hy₀_wit⟩ := Finset.mem_filter.mp hP
      obtain ⟨hWu, hW'u⟩ := Finset.mem_product.mp hWW'
      dsimp only at hWu hW'u hneWW' hx₀_wit hy₀_wit ⊢
      obtain ⟨q, w, hq1, hqL, hWeq, hadm, hsc⟩ := hW.cube_data u hu W hWu
      obtain ⟨q', w', hq'1, hq'L, hW'eq, hadm', hsc'⟩ := hW.cube_data u hu W' hW'u
      obtain ⟨hq'_le, hq_le, hzz'_8q, _, hpath_geom⟩ :=
        active_cubes_geometry hE₁ hW hu hWu hW'u hq1 hq'1 hWeq hW'eq hadm hadm' hsc hsc'
          he₀_wit hx₀_wit hy₀_wit
      have hdisjWW' : Disjoint W W' := hW.pairwiseDisjoint u hu hWu hW'u hneWW'
      -- Face bond count + 1 / b(e₀.1) ≤ 1 / q
      have hface_sum :
          ∑ e₀ ∈ pairBonds (W, W'), (1 / b e₀.1) * ‖cubeMean W F - cubeMean W' F‖ ^ 2 ≤
            2 * (D : ℝ) * (q : ℝ) ^ (D - 2) * ‖cubeMean W F - cubeMean W' F‖ ^ 2 := by
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
        calc
          ∑ e₀ ∈ pairBonds (W, W'), (1 / b e₀.1) * ‖cubeMean W F - cubeMean W' F‖ ^ 2
            ≤ ∑ _e₀ ∈ pairBonds (W, W'),
                (1 / (q : ℝ)) * ‖cubeMean W F - cubeMean W' F‖ ^ 2 := by
              refine Finset.sum_le_sum fun e₀ he₀ => ?_
              have hxW : e₀.1 ∈ W := (Finset.mem_filter.mp he₀).2.1
              have hqb : (q : ℝ) ≤ b e₀.1 := (hsc e₀.1 hxW).2
              exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hqpos hqb) (sq_nonneg _)
          _ = ((pairBonds (W, W')).card : ℝ) *
                ((1 / (q : ℝ)) * ‖cubeMean W F - cubeMean W' F‖ ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((2 * D * q ^ (D - 1) : ℕ) : ℝ) *
                ((1 / (q : ℝ)) * ‖cubeMean W F - cubeMean W' F‖ ^ 2) := by
              have hsub_b : pairBonds (W, W') ⊆
                  ((cube q w) ×ˢ (cube q' w')).filter fun e => G.Adj e.1 e.2 := by
                intro e he
                obtain ⟨he₁, hxW, hyW'⟩ := Finset.mem_filter.mp he
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr ⟨hWeq ▸ hxW, hW'eq ▸ hyW'⟩,
                    (Finset.mem_filter.mp he₁).2⟩
              have hcard_le := (Finset.card_le_card hsub_b).trans
                (card_bonds_between_cubes_le hq1 w w' (hWeq ▸ hW'eq ▸ hdisjWW'))
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
          _ = 2 * (D : ℝ) * (q : ℝ) ^ (D - 2) * ‖cubeMean W F - cubeMean W' F‖ ^ 2 := by
              have hexp : D - 1 = (D - 2) + 1 := by omega
              push_cast
              rw [hexp, pow_succ]
              field_simp [hqpos.ne']
      -- Mean difference to stopped path double sum
      have hW_ne : W.Nonempty := hWeq ▸ cube_nonempty hq1 w
      have hW'_ne : W'.Nonempty := hW'eq ▸ cube_nonempty hq'1 w'
      have hmean_cs := norm_cubeMean_sub_sq_le hW_ne hW'_ne F
      have hWc_eq : (W.card : ℝ) = (q : ℝ) ^ D := by
        rw [hWeq, card_cube_eq hqL]; push_cast; rfl
      have hW'c_eq : (W'.card : ℝ) = (q' : ℝ) ^ D := by
        rw [hW'eq, card_cube_eq hq'L]; push_cast; rfl
      have hYp_sub_Y : Y_pair (W, W') ⊆ Y := Finset.filter_subset _ _
      have hYp_sub_E : Y_pair (W, W') ⊆ E := hYp_sub_Y.trans hYE
      have hpath_Yp : ∀ z ∈ cube q w, ∀ z' ∈ cube q' w',
          ∀ v ∈ torusPath z z', v ∈ Y_pair (W, W') := by
        intro z hz z' hz' v hv
        have hzW : z ∈ W := hWeq ▸ hz
        have hz'W' : z' ∈ W' := hW'eq ▸ hz'
        exact Finset.mem_filter.mpr
          ⟨(hpath_geom z hzW z' hz'W' v hv).1, z, hzW, z', hz'W', hv⟩
      have hdist_cube : ∀ z ∈ cube q w, ∀ z' ∈ cube q' w', torusMaxDist z z' ≤ 8 * q :=
        fun z hz z' hz' => hzz'_8q z (hWeq ▸ hz) z' (hW'eq ▸ hz')
      have hstopped := sum_cube_pairs_stopped_diff_sq_le hD1 hL hl E (Y_pair (W, W')) hYp_sub_E
        stop wall hsp F hzero q q' (8 * q) w w' hdist_cube hpath_Yp
      dsimp only at hstopped
      rw [← hWeq, ← hW'eq] at hstopped
      -- Scale ratio `(q^(D - 2) / (q^D * (q')^D)) * (max q q')^(D + 1) ≤ 4^(D + 1) / q`
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      have hq'pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'1
      have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
      have hqmax_pow : ((max q q' : ℕ) : ℝ) ^ (D + 1) ≤
          (4 : ℝ) ^ (D + 1) * (q : ℝ) * (q' : ℝ) ^ D := by
        have hm1 : ((max q q' : ℕ) : ℝ) ≤ 4 * (q : ℝ) := by
          exact_mod_cast (max_le (by omega) hq'_le : max q q' ≤ 4 * q)
        have hm2 : ((max q q' : ℕ) : ℝ) ≤ 4 * (q' : ℝ) := by
          exact_mod_cast (max_le hq_le (by omega) : max q q' ≤ 4 * q')
        calc
          ((max q q' : ℕ) : ℝ) ^ (D + 1)
            = ((max q q' : ℕ) : ℝ) * ((max q q' : ℕ) : ℝ) ^ D := by rw [pow_succ']
          _ ≤ (4 * (q : ℝ)) * (4 * (q' : ℝ)) ^ D :=
              mul_le_mul hm1 (pow_le_pow_left₀ (Nat.cast_nonneg _) hm2 D)
                (by positivity) (by positivity)
          _ = (4 : ℝ) ^ (D + 1) * (q : ℝ) * (q' : ℝ) ^ D := by
              rw [mul_pow, pow_succ']; ring
      have hratio :
          2 * (D : ℝ) * (q : ℝ) ^ (D - 2) * (((W.card : ℝ) * (W'.card : ℝ))⁻¹ *
            ((max q q' : ℕ) : ℝ) ^ (D + 1)) ≤
          2 * (D : ℝ) * (4 : ℝ) ^ (D + 1) / (q : ℝ) := by
        rw [hWc_eq, hW'c_eq]
        have h1 := mul_le_mul_of_nonneg_left hqmax_pow
          (show 0 ≤ 2 * (D : ℝ) * (q : ℝ) ^ (D - 2) * ((q : ℝ) ^ D * (q' : ℝ) ^ D)⁻¹ by positivity)
        refine (le_of_eq (by ring)).trans (h1.trans (le_of_eq ?_))
        have hD_split : D = (D - 2) + 2 := by omega
        conv_lhs => rw [show (q : ℝ) ^ D = (q : ℝ) ^ ((D - 2) + 2) by rw [← hD_split], pow_add]
        field_simp [hqpos.ne', hq'pos.ne']
      -- Pointwise `1 / q ≤ 6 / b v` inside `Y_pair (W, W')`
      have hinv_q_le : ∀ v ∈ Y_pair (W, W'), 1 / (q : ℝ) ≤ 6 / b v := by
        intro v hv
        obtain ⟨hvY, z, hzW, z', hz'W', hvpath⟩ := Finset.mem_filter.mp hv
        have hbv_pos : 0 < b v := lt_of_lt_of_le zero_lt_one (hW.scale_ge_one (hYE hvY))
        have hbv6 : b v ≤ 6 * (q : ℝ) := (hpath_geom z hzW z' hz'W' v hvpath).2.1
        rw [div_le_div_iff₀ hqpos hbv_pos]
        linarith
      let S_free := ∑ e ∈ (bonds d L (Y_pair (W, W'))).filter P_free, ‖F e.1 - F e.2‖ ^ 2
      let S_wall_raw := ∑ e ∈ (bonds d L (Y_pair (W, W'))).filter P_wall, ‖F e.1 - F e.2‖ ^ 2
      let S_mark_raw := ∑ x ∈ markedSites G E (Y_pair (W, W')) stop F, ‖F x‖ ^ 2
      have hS_free_nn : 0 ≤ S_free := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hS_wall_nn : 0 ≤ S_wall_raw := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hS_mark_nn : 0 ≤ S_mark_raw := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hcomb1 :
          ∑ e₀ ∈ pairBonds (W, W'), (1 / b e₀.1) * ‖cubeMean W F - cubeMean W' F‖ ^ 2 ≤
            2 * (D : ℝ) * (q : ℝ) ^ (D - 2) * ((W.card : ℝ) * (W'.card : ℝ))⁻¹ *
              (3 * (D : ℝ) * ((8 * q : ℕ) : ℝ) * ((max q q' : ℕ) : ℝ) ^ (D + 1) * S_free +
               3 * (D : ℝ) * (1 + ((8 * q : ℕ) : ℝ) / (l : ℝ)) *
                 ((max q q' : ℕ) : ℝ) ^ (D + 1) * S_wall_raw +
               12 * (D : ℝ) * ((max q q' : ℕ) : ℝ) ^ (D + 1) * S_mark_raw) := by
        have hm1 := mul_le_mul_of_nonneg_left hmean_cs
          (show 0 ≤ 2 * (D : ℝ) * (q : ℝ) ^ (D - 2) by positivity)
        have hm2 := mul_le_mul_of_nonneg_left hstopped
          (show 0 ≤ 2 * (D : ℝ) * (q : ℝ) ^ (D - 2) * ((W.card : ℝ) * (W'.card : ℝ))⁻¹ by
            positivity)
        have hcast_max : (max (q : ℝ) (q' : ℝ)) = ((max q q' : ℕ) : ℝ) :=
          (Nat.cast_max (α := ℝ) q q').symm
        change ∑ z ∈ W, ∑ z' ∈ W', ‖F z - F z'‖ ^ 2 ≤
          3 * (D : ℝ) * ((8 * q : ℕ) : ℝ) * (max (q : ℝ) (q' : ℝ)) ^ (D + 1) * S_free +
          3 * (D : ℝ) * (1 + ((8 * q : ℕ) : ℝ) / (l : ℝ)) *
            (max (q : ℝ) (q' : ℝ)) ^ (D + 1) * S_wall_raw +
          12 * (D : ℝ) * (max (q : ℝ) (q' : ℝ)) ^ (D + 1) * S_mark_raw at hstopped
        rw [hcast_max] at hstopped hm2
        exact hface_sum.trans ((hm1.trans (by ring_nf; exact le_rfl)).trans hm2)
      -- Simplify each of the three terms using `hratio` and `hinv_q_le`
      let R_lhs := 2 * (D : ℝ) * (q : ℝ) ^ (D - 2) * (((W.card : ℝ) * (W'.card : ℝ))⁻¹ *
        ((max q q' : ℕ) : ℝ) ^ (D + 1))
      let R_rhs := 2 * (D : ℝ) * (4 : ℝ) ^ (D + 1) / (q : ℝ)
      have hterm_free :
          R_lhs * (3 * (D : ℝ) * ((8 * q : ℕ) : ℝ) * S_free) ≤ K_free * S_free := by
        have h1 := mul_le_mul_of_nonneg_right hratio
          (show 0 ≤ 3 * (D : ℝ) * ((8 * q : ℕ) : ℝ) * S_free by positivity)
        refine h1.trans (le_of_eq ?_)
        unfold K_free
        push_cast
        field_simp [hqpos.ne']
        ring
      have hterm_mark :
          R_lhs * (12 * (D : ℝ) * S_mark_raw) ≤
            K_mark * ∑ x ∈ markedSites G E (Y_pair (W, W')) stop F, (1 / b x) * ‖F x‖ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right hratio
          (show 0 ≤ 12 * (D : ℝ) * S_mark_raw by positivity)
        have h2 : R_rhs * (12 * (D : ℝ) * S_mark_raw) =
            24 * (D : ℝ) ^ 2 * (4 : ℝ) ^ (D + 1) *
              ∑ x ∈ markedSites G E (Y_pair (W, W')) stop F, (1 / (q : ℝ)) * ‖F x‖ ^ 2 := by
          unfold R_rhs S_mark_raw
          rw [← Finset.mul_sum]
          ring
        refine h1.trans (h2.le.trans ?_)
        unfold K_mark
        have hsum_le :
            ∑ x ∈ markedSites G E (Y_pair (W, W')) stop F, (1 / (q : ℝ)) * ‖F x‖ ^ 2 ≤
              ∑ x ∈ markedSites G E (Y_pair (W, W')) stop F, (6 / b x) * ‖F x‖ ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxYp : x ∈ Y_pair (W, W') := (mem_markedSites.mp hx).1
          exact mul_le_mul_of_nonneg_right (hinv_q_le x hxYp) (sq_nonneg _)
        have h3 := mul_le_mul_of_nonneg_left hsum_le
          (show 0 ≤ 24 * (D : ℝ) ^ 2 * (4 : ℝ) ^ (D + 1) by positivity)
        refine h3.trans (le_of_eq ?_)
        simp only [show ∀ x, (6 / b x) * ‖F x‖ ^ 2 = 6 * ((1 / b x) * ‖F x‖ ^ 2) by
          intro x; ring, ← Finset.mul_sum]
        ring
      have hterm_wall :
          R_lhs * (3 * (D : ℝ) * (1 + ((8 * q : ℕ) : ℝ) / (l : ℝ)) * S_wall_raw) ≤
            K_wall * ∑ e ∈ (bonds d L (Y_pair (W, W'))).filter P_wall,
              (1 / b e.1 + 1 / (l : ℝ)) * ‖F e.1 - F e.2‖ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right hratio
          (show 0 ≤ 3 * (D : ℝ) * (1 + ((8 * q : ℕ) : ℝ) / (l : ℝ)) * S_wall_raw by positivity)
        have h2 : R_rhs * (3 * (D : ℝ) * (1 + ((8 * q : ℕ) : ℝ) / (l : ℝ)) * S_wall_raw) =
            6 * (D : ℝ) ^ 2 * (4 : ℝ) ^ (D + 1) *
              ∑ e ∈ (bonds d L (Y_pair (W, W'))).filter P_wall,
                (1 / (q : ℝ) + 8 / (l : ℝ)) * ‖F e.1 - F e.2‖ ^ 2 := by
          unfold R_rhs S_wall_raw
          rw [← Finset.mul_sum]
          push_cast
          field_simp [hqpos.ne', hlpos.ne']
          ring
        refine h1.trans (h2.le.trans ?_)
        unfold K_wall
        have hsum_le :
            ∑ e ∈ (bonds d L (Y_pair (W, W'))).filter P_wall,
              (1 / (q : ℝ) + 8 / (l : ℝ)) * ‖F e.1 - F e.2‖ ^ 2 ≤
            ∑ e ∈ (bonds d L (Y_pair (W, W'))).filter P_wall,
              (8 * (1 / b e.1 + 1 / (l : ℝ))) * ‖F e.1 - F e.2‖ ^ 2 := by
          refine Finset.sum_le_sum fun e he => ?_
          have heB : e ∈ bonds d L (Y_pair (W, W')) := (Finset.mem_filter.mp he).1
          have he1Yp : e.1 ∈ Y_pair (W, W') :=
            (Finset.mem_product.mp (Finset.mem_filter.mp heB).1).1
          have hbe1_pos : 0 < b e.1 :=
            lt_of_lt_of_le zero_lt_one (hW.scale_ge_one (hYp_sub_E he1Yp))
          have hq6 : 1 / (q : ℝ) ≤ 6 / b e.1 := hinv_q_le e.1 he1Yp
          have hcoef : 1 / (q : ℝ) + 8 / (l : ℝ) ≤ 8 * (1 / b e.1 + 1 / (l : ℝ)) := by
            have hnn : 0 ≤ 1 / b e.1 := by positivity
            have h6eq : 6 / b e.1 = 6 * (1 / b e.1) := by ring
            have h8eq : 8 * (1 / b e.1 + 1 / (l : ℝ)) = 8 * (1 / b e.1) + 8 / (l : ℝ) := by ring
            linarith
          exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
        have h3 := mul_le_mul_of_nonneg_left hsum_le
          (show 0 ≤ 6 * (D : ℝ) ^ 2 * (4 : ℝ) ^ (D + 1) by positivity)
        refine h3.trans (le_of_eq ?_)
        simp only [mul_assoc (8 : ℝ), ← Finset.mul_sum]
        ring
      have hrearr :
          2 * (D : ℝ) * (q : ℝ) ^ (D - 2) * ((W.card : ℝ) * (W'.card : ℝ))⁻¹ *
            (3 * (D : ℝ) * ((8 * q : ℕ) : ℝ) * ((max q q' : ℕ) : ℝ) ^ (D + 1) * S_free +
             3 * (D : ℝ) * (1 + ((8 * q : ℕ) : ℝ) / (l : ℝ)) *
               ((max q q' : ℕ) : ℝ) ^ (D + 1) * S_wall_raw +
             12 * (D : ℝ) * ((max q q' : ℕ) : ℝ) ^ (D + 1) * S_mark_raw) =
          R_lhs * (3 * (D : ℝ) * ((8 * q : ℕ) : ℝ) * S_free) +
          R_lhs * (3 * (D : ℝ) * (1 + ((8 * q : ℕ) : ℝ) / (l : ℝ)) * S_wall_raw) +
          R_lhs * (12 * (D : ℝ) * S_mark_raw) := by
        unfold R_lhs; ring
      linarith
    -- Multiplicity bound: for any site `v ∈ Y`, at most `4488 ^ D` active pairs `P` have
    -- `v ∈ Y_pair P`!
    have hmult_site : ∀ v ∈ Y,
        (((activePairs.filter fun P => v ∈ Y_pair P).card : ℝ)) ≤ (4488 : ℝ) ^ D := by
      intro v hvY
      have hbv1 : 1 ≤ b v := hW.scale_ge_one (hYE hvY)
      have hbv_pos : 0 < b v := lt_of_lt_of_le zero_lt_one hbv1
      let hitW : Finset (Finset (Sites d L)) :=
        (𝒲 u).filter fun W => ∃ W' ∈ 𝒲 u, (W, W') ∈ activePairs ∧ v ∈ Y_pair (W, W')
      let hitW' (W : Finset (Sites d L)) : Finset (Finset (Sites d L)) :=
        (𝒲 u).filter fun W' => (W, W') ∈ activePairs
      have hsub_pairs : (activePairs.filter fun P => v ∈ Y_pair P) ⊆
          hitW.biUnion fun W => (hitW' W).image fun W' => (W, W') := by
        rintro ⟨W, W'⟩ hmem
        obtain ⟨hact, hvYp⟩ := Finset.mem_filter.mp hmem
        obtain ⟨hWu, hW'u⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hact).1
        refine Finset.mem_biUnion.mpr ⟨W, Finset.mem_filter.mpr ⟨hWu, W', hW'u, hact, hvYp⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨W', Finset.mem_filter.mpr ⟨hW'u, hact⟩, rfl⟩
      -- Bound `#hitW ≤ 102 ^ D` via volume packing in `torusBall v ⌊8 * b v⌋₊`
      have hhitW_le : (hitW.card : ℝ) ≤ (102 : ℝ) ^ D := by
        have hdisj_hitW : (hitW : Set (Finset (Sites d L))).PairwiseDisjoint id :=
          (hW.pairwiseDisjoint u hu).subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))
        have hball_W : ∀ W ∈ hitW, W ⊆ torusBall v ⌊8 * b v⌋₊ := by
          intro W hWh
          obtain ⟨hWu, W', hW'u, hact, hvYp⟩ := Finset.mem_filter.mp hWh
          obtain ⟨_, _, e₀, he₀, hx₀, hy₀⟩ := Finset.mem_filter.mp hact
          obtain ⟨q, w, hq1, _, hWeq, hadm, hsc⟩ := hW.cube_data u hu W hWu
          obtain ⟨q', w', hq'1, _, hW'eq, hadm', hsc'⟩ := hW.cube_data u hu W' hW'u
          obtain ⟨_, _, _, _, hpg⟩ := active_cubes_geometry hE₁ hW hu hWu hW'u hq1 hq'1
            hWeq hW'eq hadm hadm' hsc hsc' he₀ hx₀ hy₀
          obtain ⟨_, z, hzW, z', hz'W', hvpath⟩ := Finset.mem_filter.mp hvYp
          exact (hpg z hzW z' hz'W' v hvpath).2.2.2
        have hcard_W : ∀ W ∈ hitW, ((1 / 6 : ℝ) * b v) ^ D ≤ (W.card : ℝ) := by
          intro W hWh
          obtain ⟨hWu, W', hW'u, hact, hvYp⟩ := Finset.mem_filter.mp hWh
          obtain ⟨_, _, e₀, he₀, hx₀, hy₀⟩ := Finset.mem_filter.mp hact
          obtain ⟨q, w, hq1, hqL, hWeq, hadm, hsc⟩ := hW.cube_data u hu W hWu
          obtain ⟨q', w', hq'1, _, hW'eq, hadm', hsc'⟩ := hW.cube_data u hu W' hW'u
          obtain ⟨_, _, _, _, hpg⟩ := active_cubes_geometry hE₁ hW hu hWu hW'u hq1 hq'1
            hWeq hW'eq hadm hadm' hsc hsc' he₀ hx₀ hy₀
          obtain ⟨_, z, hzW, z', hz'W', hvpath⟩ := Finset.mem_filter.mp hvYp
          have hbv6 : (1 / 6 : ℝ) * b v ≤ (q : ℝ) := by
            linarith [(hpg z hzW z' hz'W' v hvpath).2.1]
          rw [hWeq, card_cube_eq hqL]
          push_cast
          exact pow_le_pow_left₀ (by positivity) hbv6 D
        have hpack := card_disjoint_in_torusBall_le hdisj_hitW v ⌊8 * b v⌋₊
          (show 0 < (1 / 6 : ℝ) * b v by positivity) hball_W hcard_W
        refine hpack.trans ?_
        apply pow_le_pow_left₀ (by positivity)
        rw [div_le_iff₀ (show 0 < (1 / 6 : ℝ) * b v by positivity)]
        have hfl : (⌊8 * b v⌋₊ : ℝ) ≤ 8 * b v := Nat.floor_le (by positivity)
        linarith
      -- Bound `#(hitW' W) ≤ 44 ^ D` for each `W ∈ hitW` via volume packing in `torusBall w (5 * q)`
      have hhitW'_le : ∀ W ∈ hitW, (hitW' W).card ≤ 44 ^ D := by
        intro W hWh
        have hWu : W ∈ 𝒲 u := (Finset.mem_filter.mp hWh).1
        obtain ⟨q, w, hq1, _, hWeq, hadm, hsc⟩ := hW.cube_data u hu W hWu
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
        have hdisj_W' : (hitW' W : Set (Finset (Sites d L))).PairwiseDisjoint id :=
          (hW.pairwiseDisjoint u hu).subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))
        have hball_W' : ∀ W' ∈ hitW' W, W' ⊆ torusBall w (5 * q) := by
          intro W' hW'h
          obtain ⟨hW'u, hact⟩ := Finset.mem_filter.mp hW'h
          obtain ⟨_, _, e₀, he₀, hx₀, hy₀⟩ := Finset.mem_filter.mp hact
          obtain ⟨q', w', hq'1, _, hW'eq, hadm', hsc'⟩ := hW.cube_data u hu W' hW'u
          exact (active_cubes_geometry hE₁ hW hu hWu hW'u hq1 hq'1 hWeq hW'eq hadm hadm'
            hsc hsc' he₀ hx₀ hy₀).2.2.2.1
        have hcard_W' : ∀ W' ∈ hitW' W, ((1 / 4 : ℝ) * (q : ℝ)) ^ D ≤ (W'.card : ℝ) := by
          intro W' hW'h
          obtain ⟨hW'u, hact⟩ := Finset.mem_filter.mp hW'h
          obtain ⟨_, _, e₀, he₀, hx₀, hy₀⟩ := Finset.mem_filter.mp hact
          obtain ⟨q', w', hq'1, hq'L, hW'eq, hadm', hsc'⟩ := hW.cube_data u hu W' hW'u
          have hq_4q' : q ≤ 4 * q' :=
            (active_cubes_geometry hE₁ hW hu hWu hW'u hq1 hq'1 hWeq hW'eq hadm hadm'
              hsc hsc' he₀ hx₀ hy₀).2.1
          have hq_real : (1 / 4 : ℝ) * (q : ℝ) ≤ (q' : ℝ) := by
            have : (q : ℝ) ≤ 4 * (q' : ℝ) := by exact_mod_cast hq_4q'
            linarith
          rw [hW'eq, card_cube_eq hq'L]
          push_cast
          exact pow_le_pow_left₀ (by positivity) hq_real D
        have hpack := card_disjoint_in_torusBall_le hdisj_W' w (5 * q)
          (show 0 < (1 / 4 : ℝ) * (q : ℝ) by positivity) hball_W' hcard_W'
        have hreal : ((hitW' W).card : ℝ) ≤ ((44 : ℕ) : ℝ) ^ D := by
          refine hpack.trans ?_
          apply pow_le_pow_left₀ (by positivity)
          rw [div_le_iff₀ (show 0 < (1 / 4 : ℝ) * (q : ℝ) by positivity)]
          have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
          push_cast
          linarith
        exact_mod_cast hreal
      have hnat_tot : (activePairs.filter fun P => v ∈ Y_pair P).card ≤ hitW.card * 44 ^ D := by
        refine (Finset.card_le_card hsub_pairs).trans (Finset.card_biUnion_le.trans ?_)
        calc
          ∑ W ∈ hitW, ((hitW' W).image fun W' => (W, W')).card
            ≤ ∑ _W ∈ hitW, 44 ^ D :=
              Finset.sum_le_sum fun W hWh => Finset.card_image_le.trans (hhitW'_le W hWh)
          _ = hitW.card * 44 ^ D := by rw [Finset.sum_const, smul_eq_mul]
      calc
        (((activePairs.filter fun P => v ∈ Y_pair P).card : ℝ))
          ≤ (hitW.card : ℝ) * (44 : ℝ) ^ D := by exact_mod_cast hnat_tot
        _ ≤ (102 : ℝ) ^ D * (44 : ℝ) ^ D :=
            mul_le_mul_of_nonneg_right hhitW_le (by positivity)
        _ = (4488 : ℝ) ^ D := by rw [← mul_pow]; norm_num
    -- Swap sums over `P ∈ activePairs` with each of the three global sums on `Y`
    have hswap_bonds : ∀ (Pred : Sites d L × Sites d L → Prop) [DecidablePred Pred]
        (ψ : Sites d L × Sites d L → ℝ), (∀ e ∈ (bonds d L Y).filter Pred, 0 ≤ ψ e) →
        ∑ P ∈ activePairs, ∑ e ∈ (bonds d L (Y_pair P)).filter Pred, ψ e ≤
          (4488 : ℝ) ^ D * ∑ e ∈ (bonds d L Y).filter Pred, ψ e := by
      intro Pred _ ψ hψ
      calc
        ∑ P ∈ activePairs, ∑ e ∈ (bonds d L (Y_pair P)).filter Pred, ψ e
          = ∑ P ∈ activePairs, ∑ e ∈ (bonds d L Y).filter Pred,
              if e ∈ bonds d L (Y_pair P) then ψ e else 0 := by
            refine Finset.sum_congr rfl fun P _ => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext e
            simp only [Finset.mem_filter, bonds, Finset.mem_product]
            have hYpY : Y_pair P ⊆ Y := Finset.filter_subset _ _
            constructor
            · rintro ⟨⟨⟨h1, h2⟩, hadj⟩, hp⟩
              exact ⟨⟨⟨⟨hYpY h1, hYpY h2⟩, hadj⟩, hp⟩, ⟨h1, h2⟩, hadj⟩
            · rintro ⟨⟨_, hp⟩, ⟨h1, h2⟩, hadj⟩
              exact ⟨⟨⟨h1, h2⟩, hadj⟩, hp⟩
        _ = ∑ e ∈ (bonds d L Y).filter Pred, ∑ P ∈ activePairs,
              if e ∈ bonds d L (Y_pair P) then ψ e else 0 := Finset.sum_comm
        _ ≤ ∑ e ∈ (bonds d L Y).filter Pred, (4488 : ℝ) ^ D * ψ e := by
            refine Finset.sum_le_sum fun e he => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (hψ e he)
            have he1Y : e.1 ∈ Y :=
              (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).1
            have hsub_e : (activePairs.filter fun P => e ∈ bonds d L (Y_pair P)) ⊆
                activePairs.filter fun P => e.1 ∈ Y_pair P := by
              intro P hP
              obtain ⟨hPa, heP⟩ := Finset.mem_filter.mp hP
              exact Finset.mem_filter.mpr
                ⟨hPa, (Finset.mem_product.mp (Finset.mem_filter.mp heP).1).1⟩
            exact (show (((activePairs.filter fun P =>
                e ∈ bonds d L (Y_pair P)).card : ℝ)) ≤
              ((activePairs.filter fun P => e.1 ∈ Y_pair P).card : ℝ) by
                exact_mod_cast Finset.card_le_card hsub_e).trans (hmult_site e.1 he1Y)
        _ = (4488 : ℝ) ^ D * ∑ e ∈ (bonds d L Y).filter Pred, ψ e :=
            (Finset.mul_sum _ _ _).symm
    have hswap_marks :
        ∑ P ∈ activePairs, ∑ x ∈ markedSites G E (Y_pair P) stop F, (1 / b x) * ‖F x‖ ^ 2 ≤
          (4488 : ℝ) ^ D * ∑ x ∈ M_Y, (1 / b x) * ‖F x‖ ^ 2 := by
      calc
        ∑ P ∈ activePairs, ∑ x ∈ markedSites G E (Y_pair P) stop F, (1 / b x) * ‖F x‖ ^ 2
          = ∑ P ∈ activePairs, ∑ x ∈ M_Y,
              if x ∈ Y_pair P then (1 / b x) * ‖F x‖ ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun P _ => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext x
            simp only [M_Y, Finset.mem_filter, mem_markedSites]
            have hYpY : Y_pair P ⊆ Y := Finset.filter_subset _ _
            exact ⟨fun ⟨hxYp, hxm⟩ => ⟨⟨hYpY hxYp, hxm⟩, hxYp⟩,
              fun ⟨⟨_, hxm⟩, hxYp⟩ => ⟨hxYp, hxm⟩⟩
        _ = ∑ x ∈ M_Y, ∑ P ∈ activePairs,
              if x ∈ Y_pair P then (1 / b x) * ‖F x‖ ^ 2 else 0 := Finset.sum_comm
        _ ≤ ∑ x ∈ M_Y, (4488 : ℝ) ^ D * ((1 / b x) * ‖F x‖ ^ 2) := by
            refine Finset.sum_le_sum fun x hx => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hxY : x ∈ Y := (mem_markedSites.mp hx).1
            have hbx_pos : 0 < b x := lt_of_lt_of_le zero_lt_one (hW.scale_ge_one (hYE hxY))
            exact mul_le_mul_of_nonneg_right (hmult_site x hxY) (by positivity)
        _ = (4488 : ℝ) ^ D * ∑ x ∈ M_Y, (1 / b x) * ‖F x‖ ^ 2 :=
            (Finset.mul_sum _ _ _).symm
    have hsum_pairs := Finset.sum_le_sum hpair_bound
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_pairs
    have hsf := mul_le_mul_of_nonneg_left
      (hswap_bonds P_free (fun e => ‖F e.1 - F e.2‖ ^ 2) (fun _ _ => sq_nonneg _))
      (show 0 ≤ K_free by unfold K_free; positivity)
    have hsm := mul_le_mul_of_nonneg_left hswap_marks
      (show 0 ≤ K_mark by unfold K_mark; positivity)
    have hsw := mul_le_mul_of_nonneg_left
      (hswap_bonds P_wall (fun e => (1 / b e.1 + 1 / (l : ℝ)) * ‖F e.1 - F e.2‖ ^ 2)
        (fun e he => by
          have he1E : e.1 ∈ E :=
            hYE (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).1
          have hbe : 0 < b e.1 := lt_of_lt_of_le zero_lt_one (hW.scale_ge_one he1E)
          have hl0 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
          positivity))
      (show 0 ≤ K_wall by unfold K_wall; positivity)
    exact hdecomp.trans (hsum_pairs.trans (by linarith))
  -- Combine single-bond `U`-averaging with the fixed-shift `u`-estimate
  calc
    ∑ e₀ ∈ bonds d L E₁, ‖whitneyAvg U 𝒲 F e₀.1 - whitneyAvg U 𝒲 F e₀.2‖ ^ 2
      ≤ ∑ e₀ ∈ bonds d L E₁,
          C_sep * (U.card : ℝ)⁻¹ *
            ∑ u ∈ U,
              (if ¬ ∃ W ∈ 𝒲 u, e₀.1 ∈ W ∧ e₀.2 ∈ W then
                (1 / b e₀.1) * ‖cubeProj (𝒲 u) F e₀.1 - cubeProj (𝒲 u) F e₀.2‖ ^ 2
              else 0) := by
        refine Finset.sum_le_sum fun e₀ he₀ => ?_
        have h1 := whitneyAvg_single_bond_sq_le hW F (hbonds_sub he₀)
        dsimp only at h1
        rwa [Finset.sum_filter (p := fun u => ¬ ∃ W ∈ 𝒲 u, e₀.1 ∈ W ∧ e₀.2 ∈ W)] at h1
    _ = C_sep * (U.card : ℝ)⁻¹ *
          ∑ u ∈ U, ∑ e₀ ∈ bonds d L E₁,
            (if ¬ ∃ W ∈ 𝒲 u, e₀.1 ∈ W ∧ e₀.2 ∈ W then
              (1 / b e₀.1) * ‖cubeProj (𝒲 u) F e₀.1 - cubeProj (𝒲 u) F e₀.2‖ ^ 2
            else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ C_sep * (U.card : ℝ)⁻¹ *
          ∑ _u ∈ U, (4488 : ℝ) ^ D *
            (K_free * (∑ e ∈ (bonds d L Y).filter P_free, ‖F e.1 - F e.2‖ ^ 2) +
             K_mark * (∑ x ∈ M_Y, (1 / b x) * ‖F x‖ ^ 2) +
             K_wall * (∑ e ∈ (bonds d L Y).filter P_wall,
               (1 / b e.1 + 1 / (l : ℝ)) * ‖F e.1 - F e.2‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfixed_u)
          (mul_nonneg hW.sep_nonneg (inv_nonneg.mpr hUc.le))
    _ = dyadicPathFreeConst d C_sep *
          (∑ e ∈ (bonds d L Y).filter P_free, ‖F e.1 - F e.2‖ ^ 2) +
        dyadicPathMarkConst d C_sep *
          (∑ x ∈ M_Y, (1 / b x) * ‖F x‖ ^ 2) +
        dyadicPathWallConst d C_sep *
          (∑ e ∈ (bonds d L Y).filter P_wall,
            (1 / b e.1 + 1 / (l : ℝ)) * ‖F e.1 - F e.2‖ ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        unfold dyadicPathFreeConst dyadicPathMarkConst dyadicPathWallConst K_free K_mark K_wall D
        field_simp [hUc.ne']

/-- Specialization of Lemma 9.2 (`whitneyAvg_grad_sq_le`) to a product cell partition
`(c j)_{j : Fin d.toNat}` of `ZMod L` into cyclic intervals of minimum length `l ≥ 1`
(Section 8.1) and a concrete stop set `stops : Finset (Sites d L)` (`X̂ ∪ B`). -/
theorem lemma_9_2 {d : Dim} {L l : ℕ} [NeZero L]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (hL : 2 ≤ L) (hl : 1 ≤ l)
    {E E₁ : Finset (Sites d L)} (hE₁ : E₁ ⊆ E)
    {b : Sites d L → ℝ} {ς C_sep : ℝ}
    {ι : Type*} {U : Finset ι} {𝒲 : ι → Finset (Finset (Sites d L))}
    (hW : WhitneyCubeFamily d L E b ς C_sep U 𝒲)
    (stops : Finset (Sites d L))
    {α : Fin d.toNat → Type*} [∀ j, DecidableEq (α j)]
    (c : ∀ j : Fin d.toNat, ZMod L → α j)
    (hc : ∀ j : Fin d.toNat, IsCyclicIntervalPartition l (c j))
    (F : Sites d L → H) (hzero : ∀ x ∈ E, x ∈ stops → F x = 0) :
    let Y := pathNeighborhood d E E₁ b
    let G := torusGraph d.toNat L
    let cell (x : Sites d L) := fun j => c j (x j)
    let wall (x y : Sites d L) := cell x ≠ cell y
    ∑ e ∈ bonds d L E₁, ‖whitneyAvg U 𝒲 F e.1 - whitneyAvg U 𝒲 F e.2‖ ^ 2 ≤
      dyadicPathFreeConst d C_sep *
        (∑ e ∈ (bonds d L Y).filter (IsFreeBond G E (· ∈ stops) wall),
          ‖F e.1 - F e.2‖ ^ 2) +
      dyadicPathMarkConst d C_sep *
        (∑ x ∈ markedSites G E Y (· ∈ stops) F, (1 / b x) * ‖F x‖ ^ 2) +
      dyadicPathWallConst d C_sep *
        (∑ e ∈ (bonds d L Y).filter (IsWallBond G E (· ∈ stops) wall),
          (1 / b e.1 + 1 / (l : ℝ)) * ‖F e.1 - F e.2‖ ^ 2) :=
  whitneyAvg_grad_sq_le hL hl hE₁ hW (· ∈ stops)
    (fun x y => (fun j => c j (x j)) ≠ (fun j => c j (y j)))
    (product_interval_hasWallSpacing c hc) F hzero

/-- Concrete Section 9.1 operator `𝒮` averaging projections onto the maximal admissible
aligned dyadic cubes `maximalDyadicCubes d L kc ς E u` over `u ∈ cube (2 ^ kc) 0`. -/
def maximalDyadicAvg (d : Dim) (L kc : ℕ) [NeZero L] (ς : ℝ)
    (E : Finset (Sites d L)) {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (F : Sites d L → H) : Sites d L → H :=
  whitneyAvg (cube (2 ^ kc) (0 : Sites d L)) (maximalDyadicCubes d L kc ς E) F

/-- Near the boundary (`ς r(x) ≤ 1`), `maximalDyadicAvg` leaves `F` unchanged (`𝒮 F x = F x`). -/
lemma maximalDyadicAvg_eq_self_of_close {d : Dim} {L kc : ℕ} [NeZero L]
    (hL_dvd : 2 ^ (kc + 1) ∣ L) {ς : ℝ} (hς0 : 0 ≤ ς) (hς6 : ς ≤ 1 / 6)
    (E : Finset (Sites d L)) (hI : Eᶜ.Nonempty)
    {x : Sites d L} (hx : x ∈ E)
    (hclose : ς * (torusDistToSet Eᶜ hI x : ℝ) ≤ 1)
    {H : Type*} [AddCommMonoid H] [Module ℝ H] (F : Sites d L → H) :
    maximalDyadicAvg d L kc ς E F x = F x := by
  have hb1 : whitneyScale kc ς E x = 1 := by
    unfold whitneyScale
    simp only [hI, ↓reduceDIte]
    exact max_eq_left ((min_le_left _ _).trans hclose)
  let U := cube (2 ^ kc) (0 : Sites d L)
  have hU_ne : U.Nonempty := cube_nonempty Nat.one_le_two_pow 0
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hU_ne.card_pos
  have hu_eq : ∀ u ∈ U, cubeProj (maximalDyadicCubes d L kc ς E u) F x = F x := by
    intro u _
    obtain ⟨W, hWu, hxW⟩ := maximalDyadicCubes_cover ς E u hx
    rw [cubeProj_eq_cubeMean (maximalDyadicCubes_pairwiseDisjoint hL_dvd ς E u) hWu hxW]
    obtain ⟨k, _, a, _, hWeq, _, _, hsc⟩ :=
      maximalDyadicCubes_data hL_dvd hς0 hς6 E u hWu
    have h2k_le1 : 2 ^ k ≤ 1 := by
      have hc : ((2 ^ k : ℕ) : ℝ) ≤ 1 := by rw [← hb1]; exact (hsc x hxW).2
      exact_mod_cast hc
    have hk0 : k = 0 := by
      by_contra hne
      have : 2 ≤ 2 ^ k := Nat.le_self_pow hne 2
      omega
    have hW_sing : W = {x} := by
      rw [hWeq, hk0, pow_zero, cube_one] at hxW ⊢
      rw [Finset.mem_singleton.mp hxW]
    rw [hW_sing]
    simp [cubeMean]
  unfold maximalDyadicAvg whitneyAvg
  have hsum : ∑ u ∈ U, cubeProj (maximalDyadicCubes d L kc ς E u) F x = ∑ _u ∈ U, F x :=
    Finset.sum_congr rfl hu_eq
  rw [hsum, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ U.card, smul_smul,
    inv_mul_cancel₀ hU_pos.ne', one_smul]

/-- **Unconditional Lemma 9.2 on maximal aligned dyadic cubes of the periodic torus.**
When `2 ^ (kc + 1) ∣ L`, `1 ≤ l`, and `0 ≤ ς ≤ 1 / 6`, the operator
`𝒮 = maximalDyadicAvg d L kc ς E` satisfies Lemma 9.2 with `b = whitneyScale kc ς E`
and explicit separation constant `C_sep = 8`. -/
theorem maximalDyadicAvg_grad_sq_le {d : Dim} {L kc l : ℕ} [NeZero L]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (hL_dvd : 2 ^ (kc + 1) ∣ L) (hl : 1 ≤ l)
    {ς : ℝ} (hς0 : 0 ≤ ς) (hς6 : ς ≤ 1 / 6)
    {E E₁ : Finset (Sites d L)} (hE₁ : E₁ ⊆ E)
    (stop : Sites d L → Prop) [DecidablePred stop]
    (wall : Sites d L → Sites d L → Prop) [DecidableRel wall]
    (hsp : HasWallSpacing l wall)
    (F : Sites d L → H) (hzero : ∀ x ∈ E, stop x → F x = 0) :
    let b := whitneyScale kc ς E
    let Y := pathNeighborhood d E E₁ b
    let G := torusGraph d.toNat L
    let 𝒮 := maximalDyadicAvg d L kc ς E
    ∑ e ∈ bonds d L E₁, ‖𝒮 F e.1 - 𝒮 F e.2‖ ^ 2 ≤
      dyadicPathFreeConst d 8 *
        (∑ e ∈ (bonds d L Y).filter (IsFreeBond G E stop wall), ‖F e.1 - F e.2‖ ^ 2) +
      dyadicPathMarkConst d 8 *
        (∑ x ∈ markedSites G E Y stop F, (1 / b x) * ‖F x‖ ^ 2) +
      dyadicPathWallConst d 8 *
        (∑ e ∈ (bonds d L Y).filter (IsWallBond G E stop wall),
          (1 / b e.1 + 1 / (l : ℝ)) * ‖F e.1 - F e.2‖ ^ 2) := by
  have h2kc1_le : 2 ^ (kc + 1) ≤ L := Nat.le_of_dvd (NeZero.pos L) hL_dvd
  have hL2 : 2 ≤ L := by
    have : 2 ≤ 2 ^ (kc + 1) := by
      rw [pow_succ]; have := @Nat.one_le_two_pow kc; omega
    exact this.trans h2kc1_le
  exact whitneyAvg_grad_sq_le hL2 hl hE₁
    (maximalDyadic_whitneyCubeFamily hL_dvd hς0 hς6 E) stop wall hsp F hzero

/-- **Unconditional Lemma 9.2 for maximal aligned dyadic cubes and a Section 8.1 product
cyclic-interval cell partition of minimum cell side `l ≥ 1`.** -/
theorem lemma_9_2_maximal {d : Dim} {L kc l : ℕ} [NeZero L]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (hL_dvd : 2 ^ (kc + 1) ∣ L) (hl : 1 ≤ l)
    {ς : ℝ} (hς0 : 0 ≤ ς) (hς6 : ς ≤ 1 / 6)
    {E E₁ : Finset (Sites d L)} (hE₁ : E₁ ⊆ E)
    (stops : Finset (Sites d L))
    {α : Fin d.toNat → Type*} [∀ j, DecidableEq (α j)]
    (c : ∀ j : Fin d.toNat, ZMod L → α j)
    (hc : ∀ j : Fin d.toNat, IsCyclicIntervalPartition l (c j))
    (F : Sites d L → H) (hzero : ∀ x ∈ E, x ∈ stops → F x = 0) :
    let b := whitneyScale kc ς E
    let Y := pathNeighborhood d E E₁ b
    let G := torusGraph d.toNat L
    let cell (x : Sites d L) := fun j => c j (x j)
    let wall (x y : Sites d L) := cell x ≠ cell y
    let 𝒮 := maximalDyadicAvg d L kc ς E
    ∑ e ∈ bonds d L E₁, ‖𝒮 F e.1 - 𝒮 F e.2‖ ^ 2 ≤
      dyadicPathFreeConst d 8 *
        (∑ e ∈ (bonds d L Y).filter (IsFreeBond G E (· ∈ stops) wall),
          ‖F e.1 - F e.2‖ ^ 2) +
      dyadicPathMarkConst d 8 *
        (∑ x ∈ markedSites G E Y (· ∈ stops) F, (1 / b x) * ‖F x‖ ^ 2) +
      dyadicPathWallConst d 8 *
        (∑ e ∈ (bonds d L Y).filter (IsWallBond G E (· ∈ stops) wall),
          (1 / b e.1 + 1 / (l : ℝ)) * ‖F e.1 - F e.2‖ ^ 2) :=
  maximalDyadicAvg_grad_sq_le hL_dvd hl hς0 hς6 hE₁ (· ∈ stops)
    (fun x y => (fun j => c j (x j)) ≠ (fun j => c j (y j)))
    (product_interval_hasWallSpacing c hc) F hzero

end Lemma92

end WeakExchange.Paths
