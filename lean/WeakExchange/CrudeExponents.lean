-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Surface
public import WeakExchange.Whitney
import Mathlib

/-!
# Layer probabilities, Whitney harmonic sums, and 3D exponent asymptotics for Section 11

This module establishes the probabilistic layer-summation bounds and exponent asymptotics
underlying Proposition 11.1 (`g:prop:crude`):

* `layerScale` and `sum_inv_layerScale_le`: summing `1 / b(x)` across surface-distance layers
  `1 ≤ r ≤ N` with `N ≤ 6 ζ R` under the dyadic cutoff condition `ς ζ R < 2^(kc + 1)` yields
  `O((log R) / ς)`.
* `crudeLayer`, `mean_mem_crudeLayer_le`, `mean_inv_whitneyScale_le`, and
  `mean_wall_weight_le`: expectation bounds over the surface/partition law `π` from the
  pointwise geometry probabilities (8.1) (`g:eq:rprob`).
* `crudeKineticErr`, `crudeOccSpinErr`, `crudeOccReadErr`, and `crudeErr`: general-dimension
  (`d : Dim`) error prefactors clearly separating the dimension-independent kinetic exponent
  (`λ < 1 / 2`) from the `d`-dependent spin/wall/reading occupation exponents
  (`λ > 2 / (d + 2)`, `λ > 1 / d`, `λ > 1 / (2 d - 2)`).
* `two_mul_log_le_crudeErr_d2`: in dimension two (`d = .d2`), the error prefactor is at least
  `2 log R` for every choice of cell size `l ≥ 1`, proving the obstruction noted after
  Proposition 11.1.
* `tendsto_crudeErr_d3_zero`: in dimension three (`d = .d3`), every choice `2 / 5 < λ < 1 / 2`
  with `l(R) = ⌈R ^ λ⌉₊` satisfies all exponent constraints simultaneously and makes
  `crudeErr .d3 R ⌈R ^ λ⌉₊ → 0` as `R → ∞`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Crude

open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface
open scoped BigOperators

/-! ### Exterior distance layers and `torusDist` characterization -/

section Layers
variable {d : Dim} {L : ℕ}

lemma one_le_torusDist_iff [NeZero L] {I : Region d L} {x : Sites d L} :
    1 ≤ Whitney.torusDist I x ↔ I.Nonempty ∧ x ∈ Iᶜ := by
  constructor
  · intro h
    have hI : I.Nonempty := by
      by_contra hnot
      simp [Whitney.torusDist, hnot] at h
    refine ⟨hI, Finset.mem_compl.mpr fun hx => ?_⟩
    have h0 := Whitney.torusDist_eq_zero_of_mem hx
    omega
  · rintro ⟨hI, hx⟩
    exact Whitney.torusDist_pos_of_notMem hI (Finset.mem_compl.mp hx)

/-- The exterior strip `{x ∈ E ∩ Y : r(x) ≤ m}` where `E = Iᶜ` and `r(x) = dist(x, I)`.
Using `1 ≤ torusDist I x` ensures that `I = ∅` gives the empty strip (`dist(x, ∅) = ∞`)
and automatically restricts to `x ∈ Iᶜ`. -/
def crudeLayer (d : Dim) {L : ℕ} (I Y : Region d L) (m : ℝ) : Region d L :=
  Y.filter fun x => 1 ≤ Whitney.torusDist I x ∧ (Whitney.torusDist I x : ℝ) ≤ m

lemma mem_crudeLayer_iff {I Y : Region d L} {m : ℝ} {x : Sites d L} :
    x ∈ crudeLayer d I Y m ↔
      x ∈ Y ∧ 1 ≤ Whitney.torusDist I x ∧ (Whitney.torusDist I x : ℝ) ≤ m :=
  Finset.mem_filter

lemma crudeLayer_subset_compl [NeZero L] (I Y : Region d L) (m : ℝ) :
    crudeLayer d I Y m ⊆ Iᶜ := by
  intro x hx
  exact (one_le_torusDist_iff.mp (mem_crudeLayer_iff.mp hx).2.1).2

lemma crudeLayer_subset_right (I Y : Region d L) (m : ℝ) :
    crudeLayer d I Y m ⊆ Y :=
  Finset.filter_subset _ Y

lemma crudeLayer_mono {I Y₁ Y₂ : Region d L} {m₁ m₂ : ℝ}
    (hY : Y₁ ⊆ Y₂) (hm : m₁ ≤ m₂) :
    crudeLayer d I Y₁ m₁ ⊆ crudeLayer d I Y₂ m₂ := by
  intro x hx
  rcases mem_crudeLayer_iff.mp hx with ⟨hxY, h1, hhi⟩
  exact mem_crudeLayer_iff.mpr ⟨hY hxY, h1, hhi.trans hm⟩

lemma mem_crudeLayer_iff_mem_Icc {I Y : Region d L} {m : ℝ} (hm : 0 ≤ m) {x : Sites d L} :
    x ∈ crudeLayer d I Y m ↔
      x ∈ Y ∧ Whitney.torusDist I x ∈ Finset.Icc 1 ⌊m⌋₊ := by
  rw [mem_crudeLayer_iff, Finset.mem_Icc, Nat.le_floor_iff hm]

end Layers

/-! ### Deterministic Whitney layer scale and harmonic sum -/

section Harmonic

/-- Deterministic value `max(1, min(ς r, 2^kc))` taken by `whitneyScale ς kc I x` on the
level set `torusDist I x = r`. -/
def layerScale (ς : ℝ) (kc r : ℕ) : ℝ :=
  max 1 (min (ς * (r : ℝ)) ((2 ^ kc : ℕ) : ℝ))

lemma whitneyScale_eq_layerScale {d : Dim} {L : ℕ} (ς : ℝ) (kc : ℕ)
    (I : Region d L) (x : Sites d L) :
    Whitney.whitneyScale ς kc I x = layerScale ς kc (Whitney.torusDist I x) :=
  rfl

lemma one_le_layerScale (ς : ℝ) (kc r : ℕ) : (1 : ℝ) ≤ layerScale ς kc r :=
  le_max_left _ _

lemma layerScale_pos (ς : ℝ) (kc r : ℕ) : (0 : ℝ) < layerScale ς kc r :=
  zero_lt_one.trans_le (one_le_layerScale ς kc r)

lemma inv_layerScale_le {ς : ℝ} (hς : 0 < ς) (kc : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    1 / layerScale ς kc r ≤ 1 / (ς * (r : ℝ)) + 1 / ((2 ^ kc : ℕ) : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hςr_pos : (0 : ℝ) < ς * (r : ℝ) := mul_pos hς hr_pos
  have hac_pos : (0 : ℝ) < ((2 ^ kc : ℕ) : ℝ) := by positivity
  have hmin_le : min (ς * (r : ℝ)) ((2 ^ kc : ℕ) : ℝ) ≤ layerScale ς kc r :=
    le_max_right _ _
  have hmin_pos : 0 < min (ς * (r : ℝ)) ((2 ^ kc : ℕ) : ℝ) :=
    lt_min hςr_pos hac_pos
  have h1 : 1 / layerScale ς kc r ≤ 1 / min (ς * (r : ℝ)) ((2 ^ kc : ℕ) : ℝ) :=
    one_div_le_one_div_of_le hmin_pos hmin_le
  refine h1.trans ?_
  rcases le_total (ς * (r : ℝ)) ((2 ^ kc : ℕ) : ℝ) with hle | hle
  · rw [min_eq_left hle]
    exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right hle]
    exact le_add_of_nonneg_left (by positivity)

private lemma inv_nat_le_log_sub {k : ℕ} (hk : 1 ≤ k) :
    1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hquot : (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 - 1 / ((k + 1 : ℕ) : ℝ) := by
    push_cast
    field_simp
    ring
  have hlog_le := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
  rw [Real.log_div hk_pos.ne' hk1_pos.ne', hquot] at hlog_le
  linarith

/-- Elementary harmonic-series upper bound `∑_{r=1}^N (1 / r) ≤ 1 + log N` for `N ≥ 1`. -/
lemma harmonic_sum_le_one_add_log : ∀ {N : ℕ}, 1 ≤ N →
    ∑ r ∈ Finset.Icc 1 N, (1 / (r : ℝ)) ≤ 1 + Real.log (N : ℝ)
  | 0, h => by omega
  | 1, _ => by
      simp
  | n + 2, _ => by
      have ih := harmonic_sum_le_one_add_log (N := n + 1) (by omega)
      have hsplit : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : n + 2 ∉ Finset.Icc 1 (n + 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnot]
      have hstep := inv_nat_le_log_sub (k := n + 1) (by omega)
      rw [show n + 1 + 1 = n + 2 by omega] at hstep
      linarith

lemma one_le_log_of_three_le {R : ℝ} (hR : 3 ≤ R) : 1 ≤ Real.log R := by
  have hexp : Real.exp 1 ≤ R := Real.exp_one_lt_three.le.trans hR
  have hlog := Real.log_le_log (Real.exp_pos 1) hexp
  rwa [Real.log_exp] at hlog

/-- Summing `1 / layerScale ς kc r` across layers `1 ≤ r ≤ N` with `N ≤ 6 ζ R` under the
maximal dyadic cutoff bound `ς ζ R < 2^(kc + 1)` gives at most `(20 / ς) log R`. -/
theorem sum_inv_layerScale_le {ς ζ R : ℝ} (hς : 0 < ς) (_hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1)
    (hR : 3 ≤ R) {kc N : ℕ} (hkc : ς * ζ * R < ((2 ^ (kc + 1) : ℕ) : ℝ))
    (hN : (N : ℝ) ≤ 6 * ζ * R) :
    ∑ r ∈ Finset.Icc 1 N, (1 / layerScale ς kc r) ≤ (20 / ς) * Real.log R := by
  have hlog1 : 1 ≤ Real.log R := one_le_log_of_three_le hR
  have hR_pos : 0 < R := by linarith
  by_cases hN0 : N = 0
  · subst hN0
    have hempty : Finset.Icc 1 0 = ∅ := rfl
    rw [hempty, Finset.sum_empty]
    positivity
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hsplit : ∑ r ∈ Finset.Icc 1 N, (1 / layerScale ς kc r) ≤
        ∑ r ∈ Finset.Icc 1 N, (1 / (ς * (r : ℝ)) + 1 / ((2 ^ kc : ℕ) : ℝ)) :=
      Finset.sum_le_sum fun r hr => inv_layerScale_le hς kc (Finset.mem_Icc.mp hr).1
    rw [Finset.sum_add_distrib] at hsplit
    have hcard : (Finset.Icc 1 N).card = N := by simp
    have hpart2 : ∑ _r ∈ Finset.Icc 1 N, (1 / ((2 ^ kc : ℕ) : ℝ)) ≤ (12 / ς) * Real.log R := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      have hac : ς * ζ * R < 2 * ((2 ^ kc : ℕ) : ℝ) := by
        have hpow : ((2 ^ (kc + 1) : ℕ) : ℝ) = 2 * ((2 ^ kc : ℕ) : ℝ) := by
          rw [pow_succ']; push_cast; ring
        rwa [← hpow]
      have hac_pos : (0 : ℝ) < ((2 ^ kc : ℕ) : ℝ) := by positivity
      have hN_div : (N : ℝ) * (1 / ((2 ^ kc : ℕ) : ℝ)) ≤ 12 / ς := by
        rw [mul_one_div, div_le_div_iff₀ hac_pos hς]
        nlinarith
      calc
        (N : ℝ) * (1 / ((2 ^ kc : ℕ) : ℝ)) ≤ 12 / ς := hN_div
        _ = (12 / ς) * 1 := (mul_one _).symm
        _ ≤ (12 / ς) * Real.log R := mul_le_mul_of_nonneg_left hlog1 (by positivity)
    have hpart1 : ∑ r ∈ Finset.Icc 1 N, (1 / (ς * (r : ℝ))) ≤ (8 / ς) * Real.log R := by
      have hfactor : ∑ r ∈ Finset.Icc 1 N, (1 / (ς * (r : ℝ))) =
          (1 / ς) * ∑ r ∈ Finset.Icc 1 N, (1 / (r : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hfactor]
      have hharm := harmonic_sum_le_one_add_log hN1
      have hNR : (N : ℝ) ≤ 6 * R := hN.trans (by nlinarith)
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      have hlogN : Real.log (N : ℝ) ≤ Real.log 6 + Real.log R := by
        calc
          Real.log (N : ℝ) ≤ Real.log (6 * R) := Real.log_le_log hN_pos hNR
          _ = Real.log 6 + Real.log R := Real.log_mul (by norm_num) hR_pos.ne'
      have hlog6 : Real.log 6 ≤ 5 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
        linarith
      have h1log : 1 + Real.log (N : ℝ) ≤ 8 * Real.log R := by linarith
      calc
        (1 / ς) * ∑ r ∈ Finset.Icc 1 N, (1 / (r : ℝ))
          ≤ (1 / ς) * (8 * Real.log R) :=
            mul_le_mul_of_nonneg_left (hharm.trans h1log) (by positivity)
        _ = (8 / ς) * Real.log R := by ring
    have h20 : (12 / ς) * Real.log R + (8 / ς) * Real.log R = (20 / ς) * Real.log R := by ring
    linarith

end Harmonic

/-! ### Probabilistic layer and wall-bond sums over a `Law` -/

section Probabilistic
variable {d : Dim} {L : ℕ}
variable {Ω : Type} [Fintype Ω]

/-- Summing `ℙ(r(x) = r) ≤ C / (s₁ R)` across `1 ≤ r ≤ ⌊m⌋₊` bounds the probability that
`x ∈ crudeLayer d (I ω) Y m` by `C m / (s₁ R)`. -/
theorem mean_mem_crudeLayer_le (π : Law Ω) (I : Ω → Region d L) (Y : Region d L)
    {C_geo s₁ R m : ℝ} (hC : 0 ≤ C_geo) (hs₁ : 0 < s₁) (hR : 0 < R) (hm : 0 ≤ m)
    {x : Sites d L}
    (hrprob : ∀ r : ℕ, 1 ≤ r →
      π.mean (fun ω => if Whitney.torusDist (I ω) x = r then (1 : ℝ) else 0) ≤
        C_geo / (s₁ * R)) :
    π.mean (fun ω => if x ∈ crudeLayer d (I ω) Y m then (1 : ℝ) else 0) ≤
      C_geo * m / (s₁ * R) := by
  by_cases hxY : x ∈ Y
  · have hdecomp : ∀ ω,
        (if x ∈ crudeLayer d (I ω) Y m then (1 : ℝ) else 0) =
          ∑ r ∈ Finset.Icc 1 ⌊m⌋₊,
            if Whitney.torusDist (I ω) x = r then (1 : ℝ) else 0 := by
      intro ω
      simp only [mem_crudeLayer_iff_mem_Icc hm, hxY, true_and]
      by_cases hmem : Whitney.torusDist (I ω) x ∈ Finset.Icc 1 ⌊m⌋₊
      · rw [ite_eq_left hmem, Finset.sum_eq_single (Whitney.torusDist (I ω) x)]
        · simp
        · intro r _ hne; exact ite_eq_right hne.symm
        · intro hnot; exact (hnot hmem).elim
      · rw [ite_eq_right hmem]
        symm
        refine Finset.sum_eq_zero fun r hr =>
          ite_eq_right fun (heq : Whitney.torusDist (I ω) x = r) => hmem (heq ▸ hr)
    have hmean_eq : π.mean (fun ω => if x ∈ crudeLayer d (I ω) Y m then (1 : ℝ) else 0) =
        ∑ r ∈ Finset.Icc 1 ⌊m⌋₊,
          π.mean (fun ω => if Whitney.torusDist (I ω) x = r then (1 : ℝ) else 0) := by
      rw [← π.mean_sum]
      congr 1
      funext ω
      exact hdecomp ω
    rw [hmean_eq]
    calc
      ∑ r ∈ Finset.Icc 1 ⌊m⌋₊,
          π.mean (fun ω => if Whitney.torusDist (I ω) x = r then (1 : ℝ) else 0)
        ≤ ∑ _r ∈ Finset.Icc 1 ⌊m⌋₊, (C_geo / (s₁ * R)) :=
          Finset.sum_le_sum fun r hr => hrprob r (Finset.mem_Icc.mp hr).1
      _ = (⌊m⌋₊ : ℝ) * (C_geo / (s₁ * R)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ m * (C_geo / (s₁ * R)) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le hm) (by positivity)
      _ = C_geo * m / (s₁ * R) := by ring
  · have hzero : (fun ω => if x ∈ crudeLayer d (I ω) Y m then (1 : ℝ) else 0) = fun _ => 0 := by
      funext ω
      exact ite_eq_right (fun h => hxY (crudeLayer_subset_right _ _ _ h))
    rw [hzero, π.mean_const]
    positivity

/-- Expectation bound `𝔼[1_{x ∈ crudeLayer(m)} / b(x)] ≤ (20 C_geo / ς) (log R) / (s₁ R)`
for `0 ≤ m ≤ 6 ζ R`. -/
theorem mean_inv_whitneyScale_le (π : Law Ω) (I : Ω → Region d L) (Y : Region d L)
    {C_geo s₁ ς ζ R m : ℝ} {kc : ℕ}
    (hC : 0 ≤ C_geo) (hs₁ : 0 < s₁) (hς : 0 < ς) (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1)
    (hR : 3 ≤ R) (hkc : ς * ζ * R < ((2 ^ (kc + 1) : ℕ) : ℝ))
    (hm₀ : 0 ≤ m) (hm₁ : m ≤ 6 * ζ * R) {x : Sites d L}
    (hrprob : ∀ r : ℕ, 1 ≤ r →
      π.mean (fun ω => if Whitney.torusDist (I ω) x = r then (1 : ℝ) else 0) ≤
        C_geo / (s₁ * R)) :
    π.mean (fun ω =>
      if x ∈ crudeLayer d (I ω) Y m then 1 / Whitney.whitneyScale ς kc (I ω) x else 0) ≤
      (20 * C_geo / ς) * Real.log R / (s₁ * R) := by
  have hR_pos : 0 < R := by linarith
  have hdecomp : ∀ ω,
      (if x ∈ crudeLayer d (I ω) Y m then 1 / Whitney.whitneyScale ς kc (I ω) x else 0) ≤
        ∑ r ∈ Finset.Icc 1 ⌊m⌋₊,
          (1 / layerScale ς kc r) *
            (if Whitney.torusDist (I ω) x = r then (1 : ℝ) else 0) := by
    intro ω
    by_cases hx : x ∈ crudeLayer d (I ω) Y m
    · rw [ite_eq_left hx]
      have hr_mem : Whitney.torusDist (I ω) x ∈ Finset.Icc 1 ⌊m⌋₊ :=
        (mem_crudeLayer_iff_mem_Icc hm₀ |>.mp hx).2
      rw [Finset.sum_eq_single (Whitney.torusDist (I ω) x)]
      · rw [ite_eq_left rfl, mul_one, whitneyScale_eq_layerScale]
      · intro r _ hne; rw [ite_eq_right hne.symm, mul_zero]
      · intro hnot; exact (hnot hr_mem).elim
    · rw [ite_eq_right hx]
      refine Finset.sum_nonneg fun r _ => mul_nonneg ?_ (by split <;> positivity)
      have := layerScale_pos ς kc r
      positivity
  refine (π.mean_le fun ω _ => hdecomp ω).trans ?_
  rw [π.mean_sum]
  have hterm : ∀ r ∈ Finset.Icc 1 ⌊m⌋₊,
      π.mean (fun ω => (1 / layerScale ς kc r) *
        (if Whitney.torusDist (I ω) x = r then (1 : ℝ) else 0)) ≤
      (1 / layerScale ς kc r) * (C_geo / (s₁ * R)) := by
    intro r hr
    rw [π.mean_scale]
    have hpos := layerScale_pos ς kc r
    exact mul_le_mul_of_nonneg_left (hrprob r (Finset.mem_Icc.mp hr).1) (by positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hfloor : (⌊m⌋₊ : ℝ) ≤ 6 * ζ * R := (Nat.floor_le hm₀).trans hm₁
  have hsum := sum_inv_layerScale_le hς hζ₀ hζ₁ hR hkc hfloor
  calc
    (∑ r ∈ Finset.Icc 1 ⌊m⌋₊, (1 / layerScale ς kc r)) * (C_geo / (s₁ * R))
      ≤ ((20 / ς) * Real.log R) * (C_geo / (s₁ * R)) :=
        mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = (20 * C_geo / ς) * Real.log R / (s₁ * R) := by ring

/-- Joint wall-bond expectation bound
`𝔼[1_{x ∈ crudeLayer(m), y ∈ E, wall(x,y)} (1 / b(x) + 1 / l)] ≤ (C_geo / l) ((20/ς) log R / (s₁ R) + 6 ζ / (s₁ l))`
from the second inequality in Lemma 8.1(c) (`g:eq:rprob`). -/
theorem mean_wall_weight_le [NeZero L] (π : Law Ω) (I : Ω → Region d L)
    (wall : Ω → Sites d L → Sites d L → Prop) [∀ ω, DecidableRel (wall ω)]
    (Y : Region d L) {C_geo s₁ ς ζ R m : ℝ} {kc l : ℕ}
    (hC : 0 ≤ C_geo) (hs₁ : 0 < s₁) (hl : 1 ≤ l)
    (hς : 0 < ς) (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1)
    (hR : 3 ≤ R) (hkc : ς * ζ * R < ((2 ^ (kc + 1) : ℕ) : ℝ))
    (hm₀ : 0 ≤ m) (hm₁ : m ≤ 6 * ζ * R) {x y : Sites d L}
    (hwall_prob : ∀ r : ℕ, 1 ≤ r →
      π.mean (fun ω =>
        if x ∈ (I ω)ᶜ ∧ y ∈ (I ω)ᶜ ∧ Whitney.torusDist (I ω) x = r ∧ wall ω x y
        then (1 : ℝ) else 0) ≤ C_geo / (s₁ * R * (l : ℝ))) :
    π.mean (fun ω =>
      if x ∈ crudeLayer d (I ω) Y m ∧ y ∈ (I ω)ᶜ ∧ wall ω x y then
        1 / Whitney.whitneyScale ς kc (I ω) x + 1 / (l : ℝ)
      else 0) ≤
      (C_geo / (l : ℝ)) * (((20 / ς) * Real.log R) / (s₁ * R) + (6 * ζ) / (s₁ * (l : ℝ))) := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hR_pos : 0 < R := by linarith
  have hdecomp : ∀ ω,
      (if x ∈ crudeLayer d (I ω) Y m ∧ y ∈ (I ω)ᶜ ∧ wall ω x y then
        1 / Whitney.whitneyScale ς kc (I ω) x + 1 / (l : ℝ) else 0) ≤
        ∑ r ∈ Finset.Icc 1 ⌊m⌋₊,
          (1 / layerScale ς kc r + 1 / (l : ℝ)) *
            (if x ∈ (I ω)ᶜ ∧ y ∈ (I ω)ᶜ ∧ Whitney.torusDist (I ω) x = r ∧ wall ω x y
             then (1 : ℝ) else 0) := by
    intro ω
    by_cases hcond : x ∈ crudeLayer d (I ω) Y m ∧ y ∈ (I ω)ᶜ ∧ wall ω x y
    · rw [ite_eq_left hcond]
      rcases hcond with ⟨hxL, hyE, hw⟩
      have hxE : x ∈ (I ω)ᶜ := crudeLayer_subset_compl (I ω) Y m hxL
      have hr_mem : Whitney.torusDist (I ω) x ∈ Finset.Icc 1 ⌊m⌋₊ :=
        (mem_crudeLayer_iff_mem_Icc hm₀ |>.mp hxL).2
      rw [Finset.sum_eq_single (Whitney.torusDist (I ω) x)]
      · rw [ite_eq_left ⟨hxE, hyE, rfl, hw⟩, mul_one, whitneyScale_eq_layerScale]
      · intro r _ hne
        have hfalse : ¬ (x ∈ (I ω)ᶜ ∧ y ∈ (I ω)ᶜ ∧ Whitney.torusDist (I ω) x = r ∧ wall ω x y) :=
          fun h => hne.symm h.2.2.1
        rw [ite_eq_right hfalse, mul_zero]
      · intro hnot; exact (hnot hr_mem).elim
    · rw [ite_eq_right hcond]
      refine Finset.sum_nonneg fun r _ => mul_nonneg ?_ (by split <;> positivity)
      have := layerScale_pos ς kc r
      positivity
  refine (π.mean_le fun ω _ => hdecomp ω).trans ?_
  rw [π.mean_sum]
  have hterm : ∀ r ∈ Finset.Icc 1 ⌊m⌋₊,
      π.mean (fun ω => (1 / layerScale ς kc r + 1 / (l : ℝ)) *
        (if x ∈ (I ω)ᶜ ∧ y ∈ (I ω)ᶜ ∧ Whitney.torusDist (I ω) x = r ∧ wall ω x y
         then (1 : ℝ) else 0)) ≤
      (1 / layerScale ς kc r + 1 / (l : ℝ)) * (C_geo / (s₁ * R * (l : ℝ))) := by
    intro r hr
    rw [π.mean_scale]
    have := layerScale_pos ς kc r
    exact mul_le_mul_of_nonneg_left (hwall_prob r (Finset.mem_Icc.mp hr).1) (by positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, Finset.sum_add_distrib]
  have hfloor : (⌊m⌋₊ : ℝ) ≤ 6 * ζ * R := (Nat.floor_le hm₀).trans hm₁
  have hsum1 := sum_inv_layerScale_le hς hζ₀ hζ₁ hR hkc hfloor
  have hsum2 : ∑ _r ∈ Finset.Icc 1 ⌊m⌋₊, (1 / (l : ℝ)) ≤ (6 * ζ * R) / (l : ℝ) := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one_div]
    exact div_le_div_of_nonneg_right hfloor hl_pos.le
  calc
    ((∑ r ∈ Finset.Icc 1 ⌊m⌋₊, (1 / layerScale ς kc r)) +
        ∑ _r ∈ Finset.Icc 1 ⌊m⌋₊, (1 / (l : ℝ))) * (C_geo / (s₁ * R * (l : ℝ)))
      ≤ ((20 / ς) * Real.log R + (6 * ζ * R) / (l : ℝ)) * (C_geo / (s₁ * R * (l : ℝ))) :=
        mul_le_mul_of_nonneg_right (add_le_add hsum1 hsum2) (by positivity)
    _ = (C_geo / (l : ℝ)) * (((20 / ς) * Real.log R) / (s₁ * R) + (6 * ζ) / (s₁ * (l : ℝ))) := by
        field_simp

end Probabilistic

/-! ### General-dimension error prefactors, 2D obstruction, and 3D asymptotics -/

section Exponents

/-- **Dimension-independent** kinetic error ratio `(l² / R) log R`.
Vanishes as `R → ∞` for `l = ⌈R ^ λ⌉₊` whenever `0 < λ < 1 / 2` in any dimension `d`. -/
def crudeKineticErr (R : ℝ) (l : ℕ) : ℝ :=
  (l : ℝ) ^ 2 * Real.log R / R

/-- **Dimension-dependent** occupation error ratio from edge, angle, and wall spin terms:
`R / l^d + (R log R) / l^(d + 1) + R² / l^(d + 2)`.
In `d = .d3` (`d.toNat = 3`), this is `R / l³ + (R log R) / l⁴ + R² / l⁵`, requiring `λ > 2 / 5`
(specifically `R² / l⁵ → 0` forces `5 λ > 2`, which is strictly compatible with `λ < 1 / 2`
only because `d = 3 > 2`). -/
def crudeOccSpinErr (d : Dim) (R : ℝ) (l : ℕ) : ℝ :=
  R / (l : ℝ) ^ d.toNat +
    R * Real.log R / (l : ℝ) ^ (d.toNat + 1) +
    R ^ 2 / (l : ℝ) ^ (d.toNat + 2)

/-- **Dimension-dependent** occupation error ratio from summing over the exchange readings `s`
(Lemma 8.2, which replaces `k` by `C (k + l^(-2 d) n)`):
`R² / l^(2 d) + (R log R) / l^(2 d - 2)`.
In `d = .d3`, this is `R² / l⁶ + (R log R) / l⁴`, requiring `λ > 1 / 3`.
In `d = .d2`, this is `R² / l⁴ + (R log R) / l²`, requiring `λ > 1 / 2`. -/
def crudeOccReadErr (d : Dim) (R : ℝ) (l : ℕ) : ℝ :=
  R ^ 2 / (l : ℝ) ^ (2 * d.toNat) +
    R * Real.log R / (l : ℝ) ^ (2 * d.toNat - 2)

/-- Combined dimensionless error `ε_R` in Proposition 11.1 in dimension `d`. -/
def crudeErr (d : Dim) (R : ℝ) (l : ℕ) : ℝ :=
  crudeKineticErr R l + crudeOccSpinErr d R l + crudeOccReadErr d R l

lemma crudeKineticErr_nonneg {R : ℝ} (hR : 1 ≤ R) (l : ℕ) :
    0 ≤ crudeKineticErr R l := by
  unfold crudeKineticErr
  have hlog : 0 ≤ Real.log R := Real.log_nonneg hR
  positivity

lemma crudeOccSpinErr_nonneg (d : Dim) {R : ℝ} (hR : 1 ≤ R) (l : ℕ) :
    0 ≤ crudeOccSpinErr d R l := by
  unfold crudeOccSpinErr
  have hlog : 0 ≤ Real.log R := Real.log_nonneg hR
  positivity

lemma crudeOccReadErr_nonneg (d : Dim) {R : ℝ} (hR : 1 ≤ R) (l : ℕ) :
    0 ≤ crudeOccReadErr d R l := by
  unfold crudeOccReadErr
  have hlog : 0 ≤ Real.log R := Real.log_nonneg hR
  positivity

lemma crudeErr_nonneg (d : Dim) {R : ℝ} (hR : 1 ≤ R) (l : ℕ) :
    0 ≤ crudeErr d R l :=
  add_nonneg (add_nonneg (crudeKineticErr_nonneg hR l) (crudeOccSpinErr_nonneg d hR l))
    (crudeOccReadErr_nonneg d hR l)

lemma crudeErr_d3_eq (R : ℝ) (l : ℕ) :
    crudeErr .d3 R l =
      ((l : ℝ) ^ 2 * Real.log R / R) +
        (R / (l : ℝ) ^ 3 + R * Real.log R / (l : ℝ) ^ 4 + R ^ 2 / (l : ℝ) ^ 5) +
        (R ^ 2 / (l : ℝ) ^ 6 + R * Real.log R / (l : ℝ) ^ 4) := by
  rfl

/-- **Two-dimensional obstruction (remark after Proposition 11.1)**:
In dimension two (`d = .d2`), `(l² / R) log R + (R / l²) log R ≥ 2 log R` for every `l ≥ 1`
and `R ≥ 1`, so `crudeErr .d2 R l ≥ 2 log R` is never small as `R → ∞`. -/
theorem two_mul_log_le_crudeErr_d2 {R : ℝ} (hR : 1 ≤ R) {l : ℕ} (hl : 1 ≤ l) :
    2 * Real.log R ≤ crudeErr .d2 R l := by
  have hR_pos : 0 < R := by linarith
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hl2_pos : (0 : ℝ) < (l : ℝ) ^ 2 := sq_pos_of_pos hl_pos
  have hlog : 0 ≤ Real.log R := Real.log_nonneg hR
  have hamgm : 2 ≤ (l : ℝ) ^ 2 / R + R / (l : ℝ) ^ 2 := by
    rw [div_add_div _ _ hR_pos.ne' hl2_pos.ne', le_div_iff₀ (mul_pos hR_pos hl2_pos)]
    nlinarith [sq_nonneg ((l : ℝ) ^ 2 - R)]
  have hpair : 2 * Real.log R ≤ (l : ℝ) ^ 2 * Real.log R / R + R * Real.log R / (l : ℝ) ^ 2 := by
    calc
      2 * Real.log R ≤ ((l : ℝ) ^ 2 / R + R / (l : ℝ) ^ 2) * Real.log R :=
        mul_le_mul_of_nonneg_right hamgm hlog
      _ = (l : ℝ) ^ 2 * Real.log R / R + R * Real.log R / (l : ℝ) ^ 2 := by ring
  have hspin : 0 ≤ crudeOccSpinErr .d2 R l := crudeOccSpinErr_nonneg .d2 hR l
  have hr4 : 0 ≤ R ^ 2 / (l : ℝ) ^ 4 := by positivity
  unfold crudeErr crudeKineticErr crudeOccReadErr
  change 2 * Real.log R ≤
    (l : ℝ) ^ 2 * Real.log R / R + crudeOccSpinErr .d2 R l +
      (R ^ 2 / (l : ℝ) ^ 4 + R * Real.log R / (l : ℝ) ^ 2)
  linarith

/-! #### Asymptotic vanishing as `R → ∞` for `l(R) = ⌈R ^ λ⌉₊` -/

private lemma ceil_rpow_bounds {lam R : ℝ} (hlam : 0 < lam) (hR : 1 ≤ R) :
    1 ≤ (⌈R ^ lam⌉₊ : ℝ) ∧
      R ^ lam ≤ (⌈R ^ lam⌉₊ : ℝ) ∧
      (⌈R ^ lam⌉₊ : ℝ) ≤ 2 * R ^ lam := by
  have h1 : 1 ≤ R ^ lam := Real.one_le_rpow hR hlam.le
  have hlo : R ^ lam ≤ (⌈R ^ lam⌉₊ : ℝ) := Nat.le_ceil _
  have hhi : (⌈R ^ lam⌉₊ : ℝ) < R ^ lam + 1 := Nat.ceil_lt_add_one (by linarith)
  exact ⟨h1.trans hlo, hlo, by linarith⟩

lemma tendsto_log_div_rpow_zero {η : ℝ} (hη : 0 < η) :
    Tendsto (fun R : ℝ => Real.log R / R ^ η) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop hη).tendsto_div_nhds_zero

lemma tendsto_inv_rpow_zero {η : ℝ} (hη : 0 < η) :
    Tendsto (fun R : ℝ => 1 / R ^ η) atTop (𝓝 0) := by
  have h := (tendsto_rpow_atTop hη).inv_tendsto_atTop
  exact h.congr fun R => by simp [one_div]

/-- `⌈R ^ λ⌉₊ / R → 0` as `R → ∞` whenever `0 < λ < 1` (dimension-independent). -/
theorem tendsto_ceil_rpow_div_R_zero {lam : ℝ} (hlo : 0 < lam) (hhi : lam < 1) :
    Tendsto (fun R : ℝ => (⌈R ^ lam⌉₊ : ℝ) / R) atTop (𝓝 0) := by
  have hη : 0 < 1 - lam := by linarith
  have hlim : Tendsto (fun R : ℝ => 2 * (1 / R ^ (1 - lam))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_inv_rpow_zero hη).const_mul 2
  refine squeeze_zero' (eventually_ge_atTop (1 : ℝ) |>.mono fun R hR => by positivity)
    (eventually_ge_atTop (1 : ℝ) |>.mono fun R hR => ?_) hlim
  have hR_pos : 0 < R := by linarith
  have hb := (ceil_rpow_bounds hlo hR).2.2
  calc
    (⌈R ^ lam⌉₊ : ℝ) / R ≤ (2 * R ^ lam) / R :=
      div_le_div_of_nonneg_right hb hR_pos.le
    _ = 2 * (1 / R ^ (1 - lam)) := by
      rw [Real.rpow_sub hR_pos, Real.rpow_one]
      field_simp

/-- **Dimension-independent kinetic error convergence**:
`(⌈R ^ λ⌉₊² / R) log R → 0` as `R → ∞` whenever `0 < λ < 1 / 2`. -/
theorem tendsto_crudeKineticErr_zero {lam : ℝ} (hlo : 0 < lam) (hhi : lam < 1 / 2) :
    Tendsto (fun R : ℝ => crudeKineticErr R ⌈R ^ lam⌉₊) atTop (𝓝 0) := by
  have hη : 0 < 1 - 2 * lam := by linarith
  refine squeeze_zero'
    (eventually_ge_atTop (1 : ℝ) |>.mono fun R hR => crudeKineticErr_nonneg hR _)
    (eventually_ge_atTop (1 : ℝ) |>.mono fun R hR => ?_)
    (by simpa using (tendsto_log_div_rpow_zero hη).const_mul 4)
  unfold crudeKineticErr
  have hR_pos : 0 < R := by linarith
  have hlog : 0 ≤ Real.log R := Real.log_nonneg hR
  have hb := (ceil_rpow_bounds hlo hR).2.2
  have hsq : (⌈R ^ lam⌉₊ : ℝ) ^ 2 ≤ 4 * R ^ (2 * lam) := by
    calc
      (⌈R ^ lam⌉₊ : ℝ) ^ 2 ≤ (2 * R ^ lam) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2
      _ = 4 * (R ^ lam) ^ 2 := by ring
      _ = 4 * R ^ (2 * lam) := by
        rw [← Real.rpow_natCast (R ^ lam) 2, ← Real.rpow_mul hR_pos.le]
        norm_num
        ring_nf
  calc
    (⌈R ^ lam⌉₊ : ℝ) ^ 2 * Real.log R / R
      ≤ (4 * R ^ (2 * lam)) * Real.log R / R := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hlog) hR_pos.le
    _ = 4 * (Real.log R / R ^ (1 - 2 * lam)) := by
        rw [Real.rpow_sub hR_pos, Real.rpow_one]
        field_simp

private lemma rpow_pow_le_ceil_pow {lam R : ℝ} (hlam : 0 < lam) (hR : 1 ≤ R) (m : ℕ) :
    R ^ ((m : ℝ) * lam) ≤ (⌈R ^ lam⌉₊ : ℝ) ^ m := by
  have hR_pos : 0 < R := by linarith
  have hlo := (ceil_rpow_bounds hlam hR).2.1
  calc
    R ^ ((m : ℝ) * lam) = R ^ (lam * (m : ℝ)) := by ring_nf
    _ = (R ^ lam) ^ m := by rw [Real.rpow_mul hR_pos.le, Real.rpow_natCast]
    _ ≤ (⌈R ^ lam⌉₊ : ℝ) ^ m := pow_le_pow_left₀ (Real.rpow_nonneg hR_pos.le _) hlo m

/-- **Dimension-dependent spin/wall/edge occupation error convergence**:
`crudeOccSpinErr d R ⌈R ^ λ⌉₊ → 0` as `R → ∞` whenever `λ > 2 / (d + 2)`.
In `d = .d3` (`d.toNat = 3`), the threshold is `λ > 2 / 5` (compatible with `λ < 1 / 2`).
In `d = .d2` (`d.toNat = 2`), the threshold is `λ > 2 / 4 = 1 / 2` (incompatible with `λ < 1 / 2`). -/
theorem tendsto_crudeOccSpinErr_zero (d : Dim) {lam : ℝ}
    (hlo : 2 / ((d.toNat : ℝ) + 2) < lam) :
    Tendsto (fun R : ℝ => crudeOccSpinErr d R ⌈R ^ lam⌉₊) atTop (𝓝 0) := by
  have hd2 : (2 : ℝ) ≤ (d.toNat : ℝ) := by cases d <;> norm_num [Dim.toNat]
  have hlam_pos : 0 < lam := lt_trans (by positivity) hlo
  have hmul : 2 < lam * ((d.toNat : ℝ) + 2) :=
    (div_lt_iff₀ (by positivity : (0 : ℝ) < (d.toNat : ℝ) + 2)).mp hlo
  have hη₃ : 0 < ((d.toNat + 2 : ℕ) : ℝ) * lam - 2 := by push_cast; linarith
  have hη₁ : 0 < (d.toNat : ℝ) * lam - 1 := by
    have : 2 * ((d.toNat : ℝ) * lam - 1) ≥ lam * ((d.toNat : ℝ) + 2) - 2 := by nlinarith
    linarith
  have hη₂ : 0 < ((d.toNat + 1 : ℕ) : ℝ) * lam - 1 := by push_cast; linarith
  have hlim : Tendsto (fun R : ℝ =>
      1 / R ^ ((d.toNat : ℝ) * lam - 1) +
        Real.log R / R ^ (((d.toNat + 1 : ℕ) : ℝ) * lam - 1) +
        1 / R ^ (((d.toNat + 2 : ℕ) : ℝ) * lam - 2)) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_rpow_zero hη₁).add (tendsto_log_div_rpow_zero hη₂)).add
      (tendsto_inv_rpow_zero hη₃)
  refine squeeze_zero'
    (eventually_ge_atTop (1 : ℝ) |>.mono fun R hR => crudeOccSpinErr_nonneg d hR _)
    (eventually_ge_atTop (1 : ℝ) |>.mono fun R hR => ?_)
    hlim
  unfold crudeOccSpinErr
  have hR_pos : 0 < R := by linarith
  have hlog : 0 ≤ Real.log R := Real.log_nonneg hR
  have hp₁ := rpow_pow_le_ceil_pow hlam_pos hR d.toNat
  have hp₂ := rpow_pow_le_ceil_pow hlam_pos hR (d.toNat + 1)
  have hp₃ := rpow_pow_le_ceil_pow hlam_pos hR (d.toNat + 2)
  have ht₁ : R / (⌈R ^ lam⌉₊ : ℝ) ^ d.toNat ≤ 1 / R ^ ((d.toNat : ℝ) * lam - 1) := by
    calc
      R / (⌈R ^ lam⌉₊ : ℝ) ^ d.toNat ≤ R / R ^ ((d.toNat : ℝ) * lam) :=
        div_le_div_of_nonneg_left hR_pos.le (Real.rpow_pos_of_pos hR_pos _) hp₁
      _ = 1 / R ^ ((d.toNat : ℝ) * lam - 1) := by
        rw [Real.rpow_sub hR_pos, Real.rpow_one]
        field_simp
  have ht₂ : R * Real.log R / (⌈R ^ lam⌉₊ : ℝ) ^ (d.toNat + 1) ≤
      Real.log R / R ^ (((d.toNat + 1 : ℕ) : ℝ) * lam - 1) := by
    calc
      R * Real.log R / (⌈R ^ lam⌉₊ : ℝ) ^ (d.toNat + 1)
        ≤ R * Real.log R / R ^ (((d.toNat + 1 : ℕ) : ℝ) * lam) :=
          div_le_div_of_nonneg_left (mul_nonneg hR_pos.le hlog)
            (Real.rpow_pos_of_pos hR_pos _) hp₂
      _ = Real.log R / R ^ (((d.toNat + 1 : ℕ) : ℝ) * lam - 1) := by
        rw [Real.rpow_sub hR_pos, Real.rpow_one]
        field_simp
  have ht₃ : R ^ 2 / (⌈R ^ lam⌉₊ : ℝ) ^ (d.toNat + 2) ≤
      1 / R ^ (((d.toNat + 2 : ℕ) : ℝ) * lam - 2) := by
    calc
      R ^ 2 / (⌈R ^ lam⌉₊ : ℝ) ^ (d.toNat + 2)
        ≤ R ^ 2 / R ^ (((d.toNat + 2 : ℕ) : ℝ) * lam) :=
          div_le_div_of_nonneg_left (sq_nonneg R) (Real.rpow_pos_of_pos hR_pos _) hp₃
      _ = 1 / R ^ (((d.toNat + 2 : ℕ) : ℝ) * lam - 2) := by
        rw [Real.rpow_sub hR_pos, Real.rpow_two]
        field_simp
  exact add_le_add (add_le_add ht₁ ht₂) ht₃

/-- **Dimension-dependent reading-commutator occupation error convergence**:
`crudeOccReadErr d R ⌈R ^ λ⌉₊ → 0` as `R → ∞` whenever `λ > 1 / d` and `λ > 1 / (2 d - 2)`.
In `d = .d3`, these thresholds are `λ > 1 / 3` and `λ > 1 / 4` (both implied by `λ > 2 / 5`).
In `d = .d2`, both thresholds equal `λ > 1 / 2`. -/
theorem tendsto_crudeOccReadErr_zero (d : Dim) {lam : ℝ}
    (hlo₁ : 1 / (d.toNat : ℝ) < lam) (hlo₂ : 1 / (2 * (d.toNat : ℝ) - 2) < lam) :
    Tendsto (fun R : ℝ => crudeOccReadErr d R ⌈R ^ lam⌉₊) atTop (𝓝 0) := by
  have hd2 : 2 ≤ d.toNat := by cases d <;> decide
  have hd2_real : (2 : ℝ) ≤ (d.toNat : ℝ) := by exact_mod_cast hd2
  have hlam_pos : 0 < lam := lt_trans (by positivity) hlo₁
  have hmul₁ : 1 < lam * (d.toNat : ℝ) :=
    (div_lt_iff₀ (by positivity : (0 : ℝ) < (d.toNat : ℝ))).mp hlo₁
  have hmul₂ : 1 < lam * (2 * (d.toNat : ℝ) - 2) :=
    (div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (d.toNat : ℝ) - 2)).mp hlo₂
  have hη₁ : 0 < ((2 * d.toNat : ℕ) : ℝ) * lam - 2 := by push_cast; linarith
  have hcast_sub : ((2 * d.toNat - 2 : ℕ) : ℝ) = 2 * (d.toNat : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hη₂ : 0 < ((2 * d.toNat - 2 : ℕ) : ℝ) * lam - 1 := by rw [hcast_sub]; linarith
  have hlim : Tendsto (fun R : ℝ =>
      1 / R ^ (((2 * d.toNat : ℕ) : ℝ) * lam - 2) +
        Real.log R / R ^ (((2 * d.toNat - 2 : ℕ) : ℝ) * lam - 1)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_rpow_zero hη₁).add (tendsto_log_div_rpow_zero hη₂)
  refine squeeze_zero'
    (eventually_ge_atTop (1 : ℝ) |>.mono fun R hR => crudeOccReadErr_nonneg d hR _)
    (eventually_ge_atTop (1 : ℝ) |>.mono fun R hR => ?_)
    hlim
  unfold crudeOccReadErr
  have hR_pos : 0 < R := by linarith
  have hlog : 0 ≤ Real.log R := Real.log_nonneg hR
  have hp₁ := rpow_pow_le_ceil_pow hlam_pos hR (2 * d.toNat)
  have hp₂ := rpow_pow_le_ceil_pow hlam_pos hR (2 * d.toNat - 2)
  have ht₁ : R ^ 2 / (⌈R ^ lam⌉₊ : ℝ) ^ (2 * d.toNat) ≤
      1 / R ^ (((2 * d.toNat : ℕ) : ℝ) * lam - 2) := by
    calc
      R ^ 2 / (⌈R ^ lam⌉₊ : ℝ) ^ (2 * d.toNat)
        ≤ R ^ 2 / R ^ (((2 * d.toNat : ℕ) : ℝ) * lam) :=
          div_le_div_of_nonneg_left (sq_nonneg R) (Real.rpow_pos_of_pos hR_pos _) hp₁
      _ = 1 / R ^ (((2 * d.toNat : ℕ) : ℝ) * lam - 2) := by
        rw [Real.rpow_sub hR_pos, Real.rpow_two]
        field_simp
  have ht₂ : R * Real.log R / (⌈R ^ lam⌉₊ : ℝ) ^ (2 * d.toNat - 2) ≤
      Real.log R / R ^ (((2 * d.toNat - 2 : ℕ) : ℝ) * lam - 1) := by
    calc
      R * Real.log R / (⌈R ^ lam⌉₊ : ℝ) ^ (2 * d.toNat - 2)
        ≤ R * Real.log R / R ^ (((2 * d.toNat - 2 : ℕ) : ℝ) * lam) :=
          div_le_div_of_nonneg_left (mul_nonneg hR_pos.le hlog)
            (Real.rpow_pos_of_pos hR_pos _) hp₂
      _ = Real.log R / R ^ (((2 * d.toNat - 2 : ℕ) : ℝ) * lam - 1) := by
        rw [Real.rpow_sub hR_pos, Real.rpow_one]
        field_simp
  exact add_le_add ht₁ ht₂

/-- **Three-dimensional parameter window (`2 / 5 < λ < 1 / 2`, `d = .d3`)**:
Every choice of `λ ∈ (2 / 5, 1 / 2)` with cell scale `l(R) = ⌈R ^ λ⌉₊` simultaneously satisfies
all kinetic, spin, wall, and reading exponent constraints in dimension three, so
`crudeErr .d3 R ⌈R ^ λ⌉₊ → 0` as `R → ∞`. -/
theorem tendsto_crudeErr_d3_zero {lam : ℝ} (hlo : 2 / 5 < lam) (hhi : lam < 1 / 2) :
    Tendsto (fun R : ℝ => crudeErr .d3 R ⌈R ^ lam⌉₊) atTop (𝓝 0) := by
  have hk := tendsto_crudeKineticErr_zero (lam := lam) (by linarith : 0 < lam) hhi
  have hs := tendsto_crudeOccSpinErr_zero .d3 (lam := lam) (by norm_num [Dim.toNat]; linarith)
  have hr := tendsto_crudeOccReadErr_zero .d3 (lam := lam)
    (by norm_num [Dim.toNat]; linarith) (by norm_num [Dim.toNat]; linarith)
  unfold crudeErr
  simpa using (hk.add hs).add hr

end Exponents
end WeakExchange.Crude
