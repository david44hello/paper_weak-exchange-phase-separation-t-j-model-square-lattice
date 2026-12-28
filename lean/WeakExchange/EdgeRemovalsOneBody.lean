-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.EdgeRemovalsWhitney
public import WeakExchange.Collar
public import WeakExchange.Seam
import Mathlib

/-!
# Section 15 matching one-body cutoff reduction and Lemma 15.2(b)

Develops the one-body counterparts of the Section 14.1 hole-removal cutoff for
`WeakExchange.Pair` (`WeakExchange.OneBody` / `WeakExchange.Collar`):
- `Pair.cutoff`: spatial row multiplication `F ↦ u F` preserving the spin-line
  projection `(Ω, χ)` (so `Pair.preserves` holds in Proposition 15.1(a) and the
  volume background `|Ω ∩ I|` is unchanged),
- the explicit discrete one-body cutoff cost and shifted-difference kinetic
  inequality for `Pair.qbar` and `Pair.excess` on `I`,
- **Lemma 15.2(b)** (`Pair.localTrace_box_le`): on any rectangular box `B` with
  sides in `[b, 2 b]` and `4 * W.stop ≤ b`,
  `p.localTrace B.sites ≤ 4 + C * (b : ℝ) ^ 2 / R ^ 2 * p.q W R B.sites`,
- **Equation (15.1)** (`Pair.excess_cutoff_chiS_le` and `Pair.excess_cutoff_chiS_innerStrip_le`):
  bounding `(p.cutoff (chiS d R S I) _).excess W R μ I` by `p.excess W R μ I`
  plus `C * vol d R (lostSites d R S I)` plus `ε_R * (p.q W R I₅ + #S)` with
  explicit `ε_R = C' * ((W.stop : ℝ) / R) ^ 2 → 0` as `W.stop / R → 0`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro
open HubbardSurface HubbardTexture
open scoped BigOperators Matrix ComplexOrder ComplexConjugate

/-! ### Helper: stopped Whitney fourth-power sum without `#S` and `n ≤ 2^n` -/

def BoxDecomposition.mono {d : Dim} {L q₁ q₂ : ℕ} [NeZero L] {I : Finset (Sites d L)}
    (decomp : BoxDecomposition d L q₂ I) (hq : q₁ ≤ q₂) :
    BoxDecomposition d L q₁ I where
  boxes := decomp.boxes
  side_ge := fun B hB j => hq.trans (decomp.side_ge B hB j)
  side_le := decomp.side_le
  pairwiseDisjoint := decomp.pairwiseDisjoint
  union_eq := decomp.union_eq

lemma nat_cast_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ]
    linarith

/-- Every stopped Whitney box `(m, W)` lies inside `lostSites d R S I` and has volume
at least `c_p * (2^{-m})^d * R^d`. Since `d ∈ {2, 3}` satisfies `d ≤ 4`, `(2^{-m})^4 ≤ (2^{-m})^d`,
so the entire fourth-power sum over stopped boxes is bounded purely by the lost volume
`vol d R (lostSites d R S I)`, with zero `#S` contribution. -/
theorem stopped_pow_four_sum_le_lostSites (d : Dim) {L : ℕ} [NeZero L]
    {p k₀ : ℕ} {R : ℝ} (hR0 : 0 < R)
    (hk₀_hi : (1 / 2 : ℝ) ^ p * R < (2 ^ (k₀ + 1) : ℝ))
    {S I : Finset (Sites d L)}
    {stopped : Finset (ℕ × TorBox d.toNat L)}
    (hst_disj : (stopped : Set (ℕ × TorBox d.toNat L)).PairwiseDisjoint fun q => q.2.sites)
    (hst_sub : ∀ q ∈ stopped, q.2.sites ⊆ lostSites d R S I)
    (hst_side : ∀ q ∈ stopped, ∀ j,
      2 ^ (k₀ - q.1) ≤ q.2.side j ∧ q.2.side j ≤ L)
    (hst_depth : ∀ q ∈ stopped, q.1 ≤ k₀) :
    ∑ q ∈ stopped, ((1 / 2 : ℝ) ^ q.1) ^ 4 ≤
      (2 : ℝ) ^ ((p + 1) * d.toNat) * (((lostSites d R S I).card : ℝ) / R ^ d.toNat) := by
  let C_vol : ℝ := (2 : ℝ) ^ ((p + 1) * d.toNat)
  have hbox : ∀ q ∈ stopped,
      R ^ d.toNat * ((1 / 2 : ℝ) ^ q.1) ^ 4 ≤ C_vol * (q.2.sites.card : ℝ) := by
    intro q hq
    have h4_le_d : ((1 / 2 : ℝ) ^ q.1) ^ 4 ≤ ((1 / 2 : ℝ) ^ q.1) ^ d.toNat := by
      have hd4 : d.toNat ≤ 4 := by cases d <;> decide
      have h0 : 0 ≤ (1 / 2 : ℝ) ^ q.1 := by positivity
      have h1 : (1 / 2 : ℝ) ^ q.1 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact pow_le_pow_of_le_one h0 h1 hd4
    have hcard_eq := q.2.card_sites (fun j => (hst_side q hq j).2)
    have hcard_ge : (2 ^ (k₀ - q.1)) ^ d.toNat ≤ q.2.sites.card := by
      rw [hcard_eq]
      simpa using (Finset.prod_le_prod fun j _ => (hst_side q hq j).1 :
        ∏ _j : Fin d.toNat, 2 ^ (k₀ - q.1) ≤ ∏ j : Fin d.toNat, q.2.side j)
    have hcardR : ((2 : ℝ) ^ (k₀ - q.1)) ^ d.toNat ≤ (q.2.sites.card : ℝ) := by
      exact_mod_cast hcard_ge
    have hkq : q.1 ≤ k₀ := hst_depth q hq
    have hbase : R * (1 / 2 : ℝ) ^ q.1 ≤ (2 : ℝ) ^ (p + 1) * (2 : ℝ) ^ (k₀ - q.1) := by
      have hexp : (2 : ℝ) ^ (k₀ + 1) = 2 * (2 : ℝ) ^ (k₀ - q.1) * (2 : ℝ) ^ q.1 := by
        have : k₀ + 1 = (k₀ - q.1) + q.1 + 1 := by omega
        rw [this, pow_succ, pow_add]; ring
      have h1 : (1 / 2 : ℝ) ^ p * R ≤ 2 * (2 : ℝ) ^ (k₀ - q.1) * (2 : ℝ) ^ q.1 :=
        hk₀_hi.le.trans_eq hexp
      have hmul := mul_le_mul_of_nonneg_left h1
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ p * (1 / 2 : ℝ) ^ q.1)
      have hp_cancel : (2 : ℝ) ^ p * (1 / 2 : ℝ) ^ p = 1 := by rw [← mul_pow]; norm_num
      have hq_cancel : (2 : ℝ) ^ q.1 * (1 / 2 : ℝ) ^ q.1 = 1 := by rw [← mul_pow]; norm_num
      have hrewL : (2 : ℝ) ^ p * (1 / 2 : ℝ) ^ q.1 * ((1 / 2 : ℝ) ^ p * R) =
          R * (1 / 2 : ℝ) ^ q.1 := by
        linear_combination (R * (1 / 2 : ℝ) ^ q.1) * hp_cancel
      have hrewR : (2 : ℝ) ^ p * (1 / 2 : ℝ) ^ q.1 *
          (2 * (2 : ℝ) ^ (k₀ - q.1) * (2 : ℝ) ^ q.1) =
          (2 : ℝ) ^ (p + 1) * (2 : ℝ) ^ (k₀ - q.1) := by
        rw [pow_succ]
        linear_combination ((2 : ℝ) ^ p * 2 * (2 : ℝ) ^ (k₀ - q.1)) * hq_cancel
      linarith
    have hpow_base := pow_le_pow_left₀ (by positivity) hbase d.toNat
    have hCvol_eq : ((2 : ℝ) ^ (p + 1)) ^ d.toNat = C_vol := by
      dsimp only [C_vol]; rw [← pow_mul]
    rw [mul_pow, mul_pow, hCvol_eq] at hpow_base
    calc R ^ d.toNat * ((1 / 2 : ℝ) ^ q.1) ^ 4
        ≤ R ^ d.toNat * ((1 / 2 : ℝ) ^ q.1) ^ d.toNat :=
          mul_le_mul_of_nonneg_left h4_le_d (pow_nonneg hR0.le _)
      _ ≤ C_vol * ((2 : ℝ) ^ (k₀ - q.1)) ^ d.toNat := hpow_base
      _ ≤ C_vol * (q.2.sites.card : ℝ) :=
          mul_le_mul_of_nonneg_left hcardR (by positivity)
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos hR0 d.toNat)]
  calc (∑ q ∈ stopped, ((1 / 2 : ℝ) ^ q.1) ^ 4) * R ^ d.toNat
      = ∑ q ∈ stopped, R ^ d.toNat * ((1 / 2 : ℝ) ^ q.1) ^ 4 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ q ∈ stopped, C_vol * (q.2.sites.card : ℝ) := Finset.sum_le_sum hbox
    _ = C_vol * ((∑ q ∈ stopped, q.2.sites.card : ℕ) : ℝ) := by
        rw [← Finset.mul_sum]; push_cast; rfl
    _ ≤ C_vol * ((lostSites d R S I).card : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Finset.card_biUnion hst_disj]
        exact_mod_cast Finset.card_le_card (Finset.biUnion_subset.mpr hst_sub)

/-! ### Finite-set Cauchy-Schwarz and 1D difference path inequality -/

lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) =
      2 * (s.card : ℝ) * (∑ i ∈ s, (f i) ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i ∈ s, (∑ j ∈ s, (f i - f j) ^ 2) =
        (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
      intro i _
      have hsub : ∀ j ∈ s, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmul : (∑ x ∈ s, 2 * f x * ∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      calc (∑ x ∈ s, 2 * f x * ∑ j ∈ s, f j)
          = ∑ x ∈ s, (2 * ∑ j ∈ s, f j) * f x :=
            Finset.sum_congr rfl fun _ _ => by ring
        _ = (2 * ∑ j ∈ s, f j) * ∑ x ∈ s, f x := (Finset.mul_sum _ _ _).symm
        _ = 2 * (∑ i ∈ s, f i) ^ 2 := by ring
    rw [hmul]
    ring
  linarith

lemma norm_sum_sq_le_card_mul {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    ‖∑ i ∈ s, z i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖z i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, z i‖ ≤ ∑ i ∈ s, ‖z i‖ := norm_sum_le s z
  have h2 : ‖∑ i ∈ s, z i‖ ^ 2 ≤ (∑ i ∈ s, ‖z i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact h2.trans (sq_sum_le_card_mul_sum_sq s fun i => ‖z i‖)

/-- One-dimensional path-decomposition bound: all pairwise squared differences on `[0, ℓ)`
are controlled by fixed jumps of length `h` plus residue jumps of lengths `1 ≤ r < h`. -/
lemma sum_norm_sub_sq_1d_le {κ : Type*} [Fintype κ]
    {ℓ h : ℕ} (hh : 1 ≤ h) (f : ℕ → κ → ℂ) :
    let d1 (p q : ℕ) : ℝ := ∑ k : κ, ‖f q k - f p k‖ ^ 2
    let M : ℕ := ℓ / h + 1
    (∑ p ∈ Finset.range ℓ, ∑ q ∈ Finset.range ℓ, d1 p q) ≤
      2 * (M : ℝ) ^ 2 * (ℓ : ℝ) *
        (∑ w ∈ Finset.range (ℓ - h), d1 w (w + h)) +
      2 * (M : ℝ) ^ 2 *
        ∑ r ∈ Finset.Ico 1 h, ∑ w ∈ Finset.range (ℓ - r), d1 w (w + r) := by
  intro d1 M
  have hd1_nonneg : ∀ p q, 0 ≤ d1 p q := fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd1_self : ∀ p, d1 p p = 0 := fun p => by simp [d1]
  have hd1_symm : ∀ p q, d1 p q = d1 q p := fun p q =>
    Finset.sum_congr rfl fun k _ => by rw [norm_sub_rev]
  let Pairs := (Finset.range ℓ ×ˢ Finset.range ℓ).filter fun pq : ℕ × ℕ => pq.1 < pq.2
  have hsymm_sum : (∑ p ∈ Finset.range ℓ, ∑ q ∈ Finset.range ℓ, d1 p q) =
      2 * ∑ pq ∈ Pairs, d1 pq.1 pq.2 := by
    rw [← Finset.sum_product']
    have hsplit := (Finset.sum_filter_add_sum_filter_not
      (Finset.range ℓ ×ˢ Finset.range ℓ) (fun pq : ℕ × ℕ => pq.1 < pq.2)
      (fun pq => d1 pq.1 pq.2)).symm
    rw [hsplit]
    have hrest : (∑ pq ∈ (Finset.range ℓ ×ˢ Finset.range ℓ).filter (fun pq : ℕ × ℕ => ¬ pq.1 < pq.2),
        d1 pq.1 pq.2) = ∑ pq ∈ Pairs, d1 pq.1 pq.2 := by
      have hsplit2 := (Finset.sum_filter_add_sum_filter_not
        ((Finset.range ℓ ×ˢ Finset.range ℓ).filter fun pq : ℕ × ℕ => ¬ pq.1 < pq.2)
        (fun pq : ℕ × ℕ => pq.1 = pq.2) (fun pq => d1 pq.1 pq.2)).symm
      rw [hsplit2]
      have hdiag : (∑ pq ∈ ((Finset.range ℓ ×ˢ Finset.range ℓ).filter
          (fun pq : ℕ × ℕ => ¬ pq.1 < pq.2)).filter (fun pq => pq.1 = pq.2),
          d1 pq.1 pq.2) = 0 := by
        refine Finset.sum_eq_zero fun pq hpq => ?_
        rw [(Finset.mem_filter.mp hpq).2, hd1_self]
      rw [hdiag, zero_add]
      refine Finset.sum_bij' (fun pq _ => (pq.2, pq.1)) (fun pq _ => (pq.2, pq.1))
        ?_ ?_ (fun _ _ => Prod.eta _) (fun _ _ => Prod.eta _) (fun pq _ => hd1_symm pq.1 pq.2)
      · intro pq hpq
        obtain ⟨hpq1, hne⟩ := Finset.mem_filter.mp hpq
        obtain ⟨hpq0, hnotlt⟩ := Finset.mem_filter.mp hpq1
        obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq0
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq, hp⟩, by omega⟩
      · intro pq hpq
        obtain ⟨hpq0, hlt⟩ := Finset.mem_filter.mp hpq
        obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq0
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hq, hp⟩, by omega⟩, by omega⟩
    dsimp only [Pairs] at hrest ⊢
    linarith
  have hpair_le : ∀ pq ∈ Pairs,
      d1 pq.1 pq.2 ≤ (M : ℝ) *
        ((∑ c ∈ Finset.range ((pq.2 - pq.1) / h),
            d1 (pq.1 + c * h) (pq.1 + c * h + h)) +
          if 1 ≤ (pq.2 - pq.1) % h then
            d1 (pq.1 + ((pq.2 - pq.1) / h) * h)
              (pq.1 + ((pq.2 - pq.1) / h) * h + (pq.2 - pq.1) % h)
          else 0) := by
    intro ⟨p, q⟩ hpq
    obtain ⟨hpq0, hpq_lt⟩ := Finset.mem_filter.mp hpq
    obtain ⟨_, hq_lt⟩ := Finset.mem_product.mp hpq0
    rw [Finset.mem_range] at hq_lt
    let m := (q - p) / h
    let r := (q - p) % h
    have hdiv : p + m * h + r = q := by
      dsimp only [m, r]
      have h1 := Nat.div_add_mod (q - p) h
      have h2 : h * ((q - p) / h) = ((q - p) / h) * h := mul_comm _ _
      omega
    have hm1_le_M : m + 1 ≤ M := by
      dsimp only [m, M]
      have h2 : (q - p) / h ≤ ℓ / h := Nat.div_le_div_right (by omega)
      omega
    let x (c : ℕ) : ℕ := if c ≤ m then p + c * h else q
    have hx0 : x 0 = p := by simp [x]
    have hxm1 : x (m + 1) = q := by simp [x]
    have htele : ∀ k : κ,
        f q k - f p k = ∑ c ∈ Finset.range (m + 1), (f (x (c + 1)) k - f (x c) k) := by
      intro k
      have haux : ∀ n : ℕ, ∑ c ∈ Finset.range n, (f (x (c + 1)) k - f (x c) k) =
          f (x n) k - f (x 0) k := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih]; ring
      rw [haux (m + 1), hxm1, hx0]
    have hcs_k : ∀ k : κ,
        ‖f q k - f p k‖ ^ 2 ≤
          (M : ℝ) * ∑ c ∈ Finset.range (m + 1), ‖f (x (c + 1)) k - f (x c) k‖ ^ 2 := by
      intro k
      rw [htele k]
      refine (norm_sum_sq_le_card_mul (Finset.range (m + 1)) _).trans ?_
      rw [Finset.card_range]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm1_le_M)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hsum_k := Finset.sum_le_sum (s := (Finset.univ : Finset κ)) fun k _ => hcs_k k
    rw [← Finset.mul_sum, Finset.sum_comm] at hsum_k
    refine hsum_k.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity))
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun c hc => ?_
      have hc_lt : c < m := Finset.mem_range.mp hc
      have hx1 : x c = p + c * h := ite_eq_left hc_lt.le
      have hx2 : x (c + 1) = p + c * h + h := by
        dsimp only [x]
        rw [ite_eq_left (by omega : c + 1 ≤ m)]; ring
      rw [hx1, hx2]
    · have hxm : x m = p + m * h := ite_eq_left le_rfl
      rw [hxm, hxm1]
      by_cases hr1 : 1 ≤ r
      · rw [ite_eq_left hr1, hdiv]
      · have hr0 : r = 0 := by omega
        have heq : q = p + m * h := by omega
        rw [ite_eq_right hr1, heq]
        exact hd1_self _
  have hsum1 :
      (∑ pq ∈ Pairs, ∑ c ∈ Finset.range ((pq.2 - pq.1) / h),
        d1 (pq.1 + c * h) (pq.1 + c * h + h)) ≤
      (M : ℝ) * (ℓ : ℝ) * ∑ w ∈ Finset.range (ℓ - h), d1 w (w + h) := by
    let S_lhs := Pairs.sigma fun pq => Finset.range ((pq.2 - pq.1) / h)
    let S_rhs := (Finset.range M ×ˢ Finset.range ℓ) ×ˢ Finset.range (ℓ - h)
    rw [Finset.sum_sigma']
    let φ (z : Σ _ : ℕ × ℕ, ℕ) : (ℕ × ℕ) × ℕ := ((z.2, z.1.2), z.1.1 + z.2 * h)
    have hmaps : ∀ z ∈ S_lhs, φ z ∈ S_rhs := by
      intro ⟨⟨p, q⟩, c⟩ hz
      obtain ⟨hpq, hc⟩ := Finset.mem_sigma.mp hz
      obtain ⟨hpq0, hp_lt_q⟩ := Finset.mem_filter.mp hpq
      obtain ⟨_, hq_lt⟩ := Finset.mem_product.mp hpq0
      dsimp only at hp_lt_q hc hq_lt
      rw [Finset.mem_range] at hc hq_lt
      have hcM : c < M := by
        dsimp only [M]
        exact hc.trans_le ((Nat.div_le_div_right (Nat.sub_le q p)).trans
          ((Nat.div_le_div_right hq_lt.le).trans (Nat.le_succ _)))
      have hw_lt : p + c * h < ℓ - h := by
        have h1 : (c + 1) * h ≤ ((q - p) / h) * h := Nat.mul_le_mul_right h hc
        have h2 := Nat.div_mul_le_self (q - p) h
        have hexp : (c + 1) * h = c * h + h := by ring
        omega
      exact Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hcM, Finset.mem_range.mpr hq_lt⟩,
          Finset.mem_range.mpr hw_lt⟩
    have hinj : Set.InjOn φ (S_lhs : Set (Σ _ : ℕ × ℕ, ℕ)) := by
      intro ⟨⟨p₁, q₁⟩, c₁⟩ _ ⟨⟨p₂, q₂⟩, c₂⟩ _ heq
      have h1 : (c₁, q₁) = (c₂, q₂) := congrArg Prod.fst heq
      have hc_eq : c₁ = c₂ := congrArg Prod.fst h1
      have hq_eq : q₁ = q₂ := congrArg Prod.snd h1
      have hw_eq : p₁ + c₁ * h = p₂ + c₂ * h := congrArg Prod.snd heq
      subst hc_eq hq_eq
      have hp_eq : p₁ = p₂ := by omega
      subst hp_eq
      rfl
    calc (∑ z ∈ S_lhs, d1 (z.1.1 + z.2 * h) (z.1.1 + z.2 * h + h))
        = ∑ u ∈ S_lhs.image φ, d1 u.2 (u.2 + h) :=
          (Finset.sum_image (f := fun u : (ℕ × ℕ) × ℕ => d1 u.2 (u.2 + h)) hinj).symm
      _ ≤ ∑ u ∈ S_rhs, d1 u.2 (u.2 + h) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr hmaps) (fun _ _ _ => hd1_nonneg _ _)
      _ = (M : ℝ) * (ℓ : ℝ) * ∑ w ∈ Finset.range (ℓ - h), d1 w (w + h) := by
          dsimp only [S_rhs]
          rw [Finset.sum_product]
          dsimp only
          rw [Finset.sum_const, Finset.card_product,
            Finset.card_range, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]
  have hsum2 :
      (∑ pq ∈ Pairs, if 1 ≤ (pq.2 - pq.1) % h then
        d1 (pq.1 + ((pq.2 - pq.1) / h) * h)
          (pq.1 + ((pq.2 - pq.1) / h) * h + (pq.2 - pq.1) % h) else 0) ≤
      (M : ℝ) * ∑ r ∈ Finset.Ico 1 h, ∑ w ∈ Finset.range (ℓ - r), d1 w (w + r) := by
    rw [← Finset.sum_filter]
    let PairsR := Pairs.filter fun pq => 1 ≤ (pq.2 - pq.1) % h
    let T_rhs := Finset.range M ×ˢ
      ((Finset.Ico 1 h).sigma fun r => Finset.range (ℓ - r))
    let ψ (pq : ℕ × ℕ) : ℕ × (Σ _ : ℕ, ℕ) :=
      ((pq.2 - pq.1) / h, ⟨(pq.2 - pq.1) % h, pq.1 + ((pq.2 - pq.1) / h) * h⟩)
    have hmaps : ∀ pq ∈ PairsR, ψ pq ∈ T_rhs := by
      intro ⟨p, q⟩ hpq
      obtain ⟨hpqP, hr1⟩ := Finset.mem_filter.mp hpq
      obtain ⟨hpq0, _⟩ := Finset.mem_filter.mp hpqP
      obtain ⟨_, hq_lt⟩ := Finset.mem_product.mp hpq0
      rw [Finset.mem_range] at hq_lt
      have hm_lt : (q - p) / h < M := by
        dsimp only [M]
        exact Nat.lt_succ_of_le ((Nat.div_le_div_right (Nat.sub_le q p)).trans
          (Nat.div_le_div_right hq_lt.le))
      have hr_lt : (q - p) % h < h := Nat.mod_lt _ hh
      have hw_lt : p + ((q - p) / h) * h < ℓ - (q - p) % h := by
        have h1 := Nat.div_add_mod (q - p) h
        have h2 : h * ((q - p) / h) = ((q - p) / h) * h := mul_comm _ _
        omega
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hm_lt,
        Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨hr1, hr_lt⟩, Finset.mem_range.mpr hw_lt⟩⟩
    have hinj : Set.InjOn ψ (PairsR : Set (ℕ × ℕ)) := by
      intro ⟨p₁, q₁⟩ hp₁ ⟨p₂, q₂⟩ hp₂ heq
      obtain ⟨hp₁P, _⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨hp₂P, _⟩ := Finset.mem_filter.mp hp₂
      have hlt₁ : p₁ < q₁ := (Finset.mem_filter.mp hp₁P).2
      have hlt₂ : p₂ < q₂ := (Finset.mem_filter.mp hp₂P).2
      have hm_eq : (q₁ - p₁) / h = (q₂ - p₂) / h := congrArg Prod.fst heq
      have hsig_eq := congrArg Prod.snd heq
      have hr_eq : (q₁ - p₁) % h = (q₂ - p₂) % h := congrArg Sigma.fst hsig_eq
      have hw_eq : p₁ + ((q₁ - p₁) / h) * h = p₂ + ((q₂ - p₂) / h) * h :=
        congrArg (fun s : Σ _ : ℕ, ℕ => s.2) hsig_eq
      rw [hm_eq] at hw_eq
      have hp_eq : p₁ = p₂ := by omega
      have hdiv₁ := Nat.div_add_mod (q₁ - p₁) h
      have hdiv₂ := Nat.div_add_mod (q₂ - p₂) h
      have hsub_eq : q₁ - p₁ = q₂ - p₂ := by rw [← hdiv₁, ← hdiv₂, hm_eq, hr_eq]
      have hq_eq : q₁ = q₂ := by omega
      exact Prod.ext hp_eq hq_eq
    calc (∑ pq ∈ PairsR,
            d1 (pq.1 + ((pq.2 - pq.1) / h) * h)
              (pq.1 + ((pq.2 - pq.1) / h) * h + (pq.2 - pq.1) % h))
        = ∑ u ∈ PairsR.image ψ, d1 u.2.2 (u.2.2 + u.2.1) :=
          (Finset.sum_image (f := fun u : ℕ × (Σ _ : ℕ, ℕ) => d1 u.2.2 (u.2.2 + u.2.1)) hinj).symm
      _ ≤ ∑ u ∈ T_rhs, d1 u.2.2 (u.2.2 + u.2.1) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr hmaps) (fun _ _ _ => hd1_nonneg _ _)
      _ = (M : ℝ) * ∑ r ∈ Finset.Ico 1 h, ∑ w ∈ Finset.range (ℓ - r), d1 w (w + r) := by
          dsimp only [T_rhs]
          rw [Finset.sum_product]
          dsimp only
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_sigma]
  rw [hsymm_sum]
  have htot := Finset.sum_le_sum hpair_le
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at htot
  have h1 := mul_le_mul_of_nonneg_left hsum1 (by positivity : (0 : ℝ) ≤ M)
  have h2 := mul_le_mul_of_nonneg_left hsum2 (by positivity : (0 : ℝ) ≤ M)
  linarith [htot, h1, h2,
    show (M : ℝ) * ((M : ℝ) * (ℓ : ℝ) * ∑ w ∈ Finset.range (ℓ - h), d1 w (w + h)) =
      (M : ℝ) ^ 2 * (ℓ : ℝ) * ∑ w ∈ Finset.range (ℓ - h), d1 w (w + h) by ring,
    show (M : ℝ) * ((M : ℝ) * ∑ r ∈ Finset.Ico 1 h, ∑ w ∈ Finset.range (ℓ - r), d1 w (w + r)) =
      (M : ℝ) ^ 2 * ∑ r ∈ Finset.Ico 1 h, ∑ w ∈ Finset.range (ℓ - r), d1 w (w + r) by ring]

/-! ### `Pair.cutoff` preserving `P = (Ω, χ)`, superadditivity of `q`, and Lemma 15.2(b) -/

namespace Pair

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Site trace `∑_i Re Γ((x, i), (x, i))` at `x`. -/
def siteTrace (p : Pair d L) (x : Sites d L) : ℝ :=
  ∑ i : Fin 2, (p.Γ (x, i) (x, i)).re

lemma localTrace_eq_sum_siteTrace (p : Pair d L) (Y : Finset (Sites d L)) :
    p.localTrace Y = ∑ x ∈ Y, p.siteTrace x := rfl

lemma siteTrace_eq_sum_sq2 (p : Pair d L) (x : Sites d L) :
    p.siteTrace x = ∑ k : Orb d L, sq2 (fun i => p.F (x, i) k) :=
  (p.row_identity x).symm

lemma siteTrace_nonneg (p : Pair d L) (x : Sites d L) : 0 ≤ p.siteTrace x := by
  rw [p.siteTrace_eq_sum_sq2 x]
  exact Finset.sum_nonneg fun _ _ => sq2_nonneg _

lemma siteTrace_le_one (p : Pair d L) (x : Sites d L) : p.siteTrace x ≤ 1 :=
  p.row_mass x

lemma q_nonneg (p : Pair d L) (W : Window) (R : ℝ) (Y : Finset (Sites d L)) :
    0 ≤ p.q W R Y := by
  unfold q
  refine Finset.sum_nonneg fun a _ => scaleAvg_nonneg W.n W.s fun t => ?_
  unfold shifted
  refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => ?_)
  dsimp only
  split_ifs <;> [exact Finset.sum_nonneg fun _ _ => sq2_nonneg _; exact le_rfl]

lemma q_mono_removal (p : Pair d L) (W : Window) (R : ℝ) {Y₁ Y₂ : Finset (Sites d L)} (h : Y₁ ⊆ Y₂) :
    p.q W R Y₁ ≤ p.q W R Y₂ := by
  unfold q
  refine Finset.sum_le_sum fun a _ => ?_
  refine scaleAvg_mono W.n W.s fun t _ _ => ?_
  unfold shifted
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h1 : (∑ x ∈ Y₁, let y := x + Pi.single a (t : ZMod L)
      if y ∈ Y₁ then ∑ k : Orb d L, sq2 (p.deltaColumn x y k) else 0) ≤
      ∑ x ∈ Y₁, let y := x + Pi.single a (t : ZMod L)
        if y ∈ Y₂ then ∑ k : Orb d L, sq2 (p.deltaColumn x y k) else 0 := by
    refine Finset.sum_le_sum fun x _ => ?_
    dsimp only
    by_cases hy : x + Pi.single a (t : ZMod L) ∈ Y₁
    · rw [ite_eq_left hy, ite_eq_left (h hy)]
    · rw [ite_eq_right hy]
      split_ifs <;> [exact Finset.sum_nonneg fun _ _ => sq2_nonneg _; exact le_rfl]
  refine h1.trans (Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ => ?_)
  dsimp only
  split_ifs <;> [exact Finset.sum_nonneg fun _ _ => sq2_nonneg _; exact le_rfl]

/-- Weighted shifted-difference sum `∫ sin²(ϑ) dq_Y` in Section 15.3. -/
def weightedQ (p : Pair d L) (W : Window) (R : ℝ) (Y : Finset (Sites d L))
    (w : Sites d L → Sites d L → ℝ) : ℝ :=
  ∑ a : Fin d.toNat, HubbardFerro.scaleAvg W.n W.s fun t =>
    (R / (t : ℝ)) ^ 2 * ∑ x ∈ Y,
      let y := x + Pi.single a (t : ZMod L)
      if y ∈ Y then w x y * ∑ k : Orb d L, sq2 (p.deltaColumn x y k) else 0

private lemma ferroScaleAvg_add (n₀ s₀ : ℕ) (φ ψ : ℕ → ℝ) :
    HubbardFerro.scaleAvg n₀ s₀ (fun t => φ t + ψ t) =
      HubbardFerro.scaleAvg n₀ s₀ φ + HubbardFerro.scaleAvg n₀ s₀ ψ := by
  unfold HubbardFerro.scaleAvg
  simp only [Finset.sum_add_distrib, mul_add]

private lemma ferroScaleAvg_mul (n₀ s₀ : ℕ) (c : ℝ) (φ : ℕ → ℝ) :
    HubbardFerro.scaleAvg n₀ s₀ (fun t => c * φ t) =
      c * HubbardFerro.scaleAvg n₀ s₀ φ := by
  unfold HubbardFerro.scaleAvg
  simp_rw [← Finset.mul_sum]
  rw [← mul_assoc, mul_comm c (1 / (n₀ : ℝ)), mul_assoc]
  congr 1
  have h1 : ∀ i : ℕ, (1 / ((2 : ℝ) ^ i * s₀)) *
      (c * ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), φ s) =
      c * ((1 / ((2 : ℝ) ^ i * s₀)) *
        ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), φ s) :=
    fun _ => by ring
  simp_rw [h1, ← Finset.mul_sum]

private lemma ferroScaleAvg_mul_right (n₀ s₀ : ℕ) (φ : ℕ → ℝ) (c : ℝ) :
    HubbardFerro.scaleAvg n₀ s₀ (fun t => φ t * c) =
      HubbardFerro.scaleAvg n₀ s₀ φ * c := by
  have h1 : (fun t => φ t * c) = (fun t => c * φ t) := funext fun _ => mul_comm _ _
  rw [h1, ferroScaleAvg_mul, mul_comm]

private lemma ferroScaleAvg_const {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) (c : ℝ) :
    HubbardFerro.scaleAvg n₀ s₀ (fun _ => c) = c := by
  change HubbardTexture.scaleAvg n₀ s₀ (fun _ => c) = c
  have h := HubbardTexture.scaleAvg_affine n₀ s₀ hn hs (fun _ => (0 : ℝ)) 0 c
  have heq : (fun _ : ℕ => (0 : ℝ) * 0 + c) = (fun _ : ℕ => c) := funext fun _ => by ring
  rw [heq] at h
  linarith

/-- Superadditivity of `weightedQ` over pairwise disjoint subregions `f b ⊆ Y` when `0 ≤ w`. -/
lemma sum_weightedQ_le_of_pairwiseDisjoint {ι : Type*} (p : Pair d L) (W : Window) (R : ℝ)
    (s : Finset ι) (f : ι → Finset (Sites d L)) (Y : Finset (Sites d L))
    (hdisj : (s : Set ι).PairwiseDisjoint f) (hsub : ∀ b ∈ s, f b ⊆ Y)
    {w : Sites d L → Sites d L → ℝ} (hw : ∀ x y, 0 ≤ w x y)
    (c : ι → ℝ) (_hc : ∀ b ∈ s, 0 ≤ c b)
    (hlo : ∀ b ∈ s, ∀ x ∈ f b, ∀ y ∈ f b, c b ≤ w x y) :
    (∑ b ∈ s, c b * p.q W R (f b)) ≤ p.weightedQ W R Y w := by
  unfold q weightedQ
  have hlhs : (∑ b ∈ s, c b * ∑ a : Fin d.toNat,
      HubbardFerro.scaleAvg W.n W.s (p.shifted (f b) R (fun _ _ => sq2) a)) =
      ∑ a : Fin d.toNat, ∑ b ∈ s,
        c b * HubbardFerro.scaleAvg W.n W.s (p.shifted (f b) R (fun _ _ => sq2) a) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hlhs]
  refine Finset.sum_le_sum fun a _ => ?_
  have hpull : (∑ b ∈ s, c b * HubbardFerro.scaleAvg W.n W.s
      (p.shifted (f b) R (fun _ _ => sq2) a)) =
      HubbardFerro.scaleAvg W.n W.s (fun t =>
        ∑ b ∈ s, c b * p.shifted (f b) R (fun _ _ => sq2) a t) := by
    simp_rw [← ferroScaleAvg_mul]
    exact (HubbardTexture.scaleAvg_sum W.n W.s s _).symm
  rw [hpull]
  refine HubbardTexture.scaleAvg_mono W.n W.s fun t _ _ => ?_
  unfold shifted
  have hfactor : (∑ b ∈ s, c b * ((R / (t : ℝ)) ^ 2 * ∑ x ∈ f b,
      let y := x + Pi.single a (t : ZMod L)
      if y ∈ f b then ∑ k : Orb d L, sq2 (p.deltaColumn x y k) else 0)) =
      (R / (t : ℝ)) ^ 2 * ∑ b ∈ s, ∑ x ∈ f b,
        let y := x + Pi.single a (t : ZMod L)
        if y ∈ f b then c b * ∑ k : Orb d L, sq2 (p.deltaColumn x y k) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_assoc, mul_comm (c b), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    split_ifs <;> ring
  rw [hfactor]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  calc (∑ b ∈ s, ∑ x ∈ f b,
          let y := x + Pi.single a (t : ZMod L)
          if y ∈ f b then c b * ∑ k : Orb d L, sq2 (p.deltaColumn x y k) else 0)
      ≤ ∑ b ∈ s, ∑ x ∈ f b,
          let y := x + Pi.single a (t : ZMod L)
          if y ∈ Y then w x y * ∑ k : Orb d L, sq2 (p.deltaColumn x y k) else 0 := by
        refine Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun x hx => ?_
        dsimp only
        have hsum_nn : 0 ≤ ∑ k : Orb d L, sq2 (p.deltaColumn x (x + Pi.single a (t : ZMod L)) k) :=
          Finset.sum_nonneg fun _ _ => sq2_nonneg _
        by_cases hy : x + Pi.single a (t : ZMod L) ∈ f b
        · rw [ite_eq_left hy, ite_eq_left (hsub b hb hy)]
          exact mul_le_mul_of_nonneg_right (hlo b hb x hx _ hy) hsum_nn
        · rw [ite_eq_right hy]
          split_ifs
          · exact mul_nonneg (hw _ _) hsum_nn
          · exact le_rfl
    _ = ∑ x ∈ s.biUnion f,
          let y := x + Pi.single a (t : ZMod L)
          if y ∈ Y then w x y * ∑ k : Orb d L, sq2 (p.deltaColumn x y k) else 0 :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ x ∈ Y,
          let y := x + Pi.single a (t : ZMod L)
          if y ∈ Y then w x y * ∑ k : Orb d L, sq2 (p.deltaColumn x y k) else 0 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hsub) fun x _ _ => ?_
        dsimp only
        split_ifs
        · exact mul_nonneg (hw _ _) (Finset.sum_nonneg fun _ _ => sq2_nonneg _)
        · exact le_rfl

lemma sum_q_le_of_pairwiseDisjoint {ι : Type*} (p : Pair d L) (W : Window) (R : ℝ)
    (s : Finset ι) (f : ι → Finset (Sites d L)) (Y : Finset (Sites d L))
    (hdisj : (s : Set ι).PairwiseDisjoint f) (hsub : ∀ b ∈ s, f b ⊆ Y) :
    (∑ b ∈ s, p.q W R (f b)) ≤ p.q W R Y := by
  have h := p.sum_weightedQ_le_of_pairwiseDisjoint W R s f Y hdisj hsub
    (w := fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ => 1)
    (fun _ _ => zero_le_one) (fun _ _ _ _ _ _ => le_rfl)
  have heq : p.weightedQ W R Y (fun _ _ => 1) = p.q W R Y := by
    unfold weightedQ q shifted
    simp only [one_mul]
  simpa only [one_mul, heq] using h

/-- Complementary cutoff multiplier `√(1 - u(x)²)` defined on all sites (including `u(x) = 0`),
so `D P Dᴴ + E P Eᴴ = P` holds identically without shrinking `Ω`. -/
def complCut (u : Sites d L → ℝ) (x : Sites d L) : ℝ :=
  Real.sqrt (1 - u x ^ 2)

lemma spinProjection_split (p : Pair d L) (u : Sites d L → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) :
    let D := multiplier d L u
    let E := multiplier d L (complCut u)
    let P := spinProjection (d := d) p.Ω p.χ
    P = D * P * Dᴴ + E * P * Eᴴ := by
  dsimp only
  ext i j
  rw [Matrix.add_apply, multiplier_entry, multiplier_entry]
  rcases i with ⟨x, i⟩
  rcases j with ⟨y, j⟩
  by_cases hxy : x = y
  · subst y
    have hsq : (u x : ℂ) ^ 2 + (complCut u x : ℂ) ^ 2 = 1 := by
      norm_cast
      rw [complCut, Real.sq_sqrt (by nlinarith [(hu x).1, (hu x).2])]
      ring
    by_cases hx : x ∈ p.Ω
    · simp only [spinProjection, hx, and_self, Matrix.of_apply, ite_true]
      linear_combination -(rankOneProj (p.χ x) i j) * hsq
    · simp [spinProjection, hx]
  · simp [spinProjection, hxy]

/-- Spatial cutoff `(u F, P)` keeping `Ω` and `χ` unchanged as in Proposition 15.1(a)
and Equation (15.1) (`\mathcal{T}_I(\chi_S \Gamma \chi_S, P)`). -/
def cutoff (p : Pair d L) (u : Sites d L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) : Pair d L where
  Ω := p.Ω
  χ := p.χ
  unit := p.unit
  F := multiplier d L u * p.F
  cap := by
    let D := multiplier d L u
    let E := multiplier d L (complCut u)
    have h := (p.cap.mul_mul_conjTranspose_same D).add
      (p.proj_positive.mul_mul_conjTranspose_same E)
    rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_eq_add_sub,
      ← p.spinProjection_split u hu] at h
    rw [Matrix.conjTranspose_mul]
    simpa only [D, Matrix.mul_assoc] using h

lemma cutoff_Γ (p : Pair d L) (u : Sites d L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (i j : Orb d L) :
    (p.cutoff u hu).Γ i j = (u i.1 : ℂ) * p.Γ i j * (u j.1 : ℂ) := by
  rw [← multiplier_entry (d := d) u p.Γ i j]
  simp only [Γ, cutoff, Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma cutoff_F (p : Pair d L) (u : Sites d L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (i : Orb d L) (k : Orb d L) :
    (p.cutoff u hu).F i k = (u i.1 : ℂ) * p.F i k := by
  simp [cutoff, multiplier, Matrix.diagonal_mul]

lemma cutoff_siteTrace (p : Pair d L) (u : Sites d L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (x : Sites d L) :
    (p.cutoff u hu).siteTrace x = u x ^ 2 * p.siteTrace x := by
  unfold siteTrace
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [p.cutoff_Γ u hu (x, i) (x, i)]
  have : (u x : ℂ) * p.Γ (x, i) (x, i) * (u x : ℂ) =
      ((u x ^ 2 : ℝ) : ℂ) * p.Γ (x, i) (x, i) := by push_cast; ring
  rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma cutoff_localTrace (p : Pair d L) (u : Sites d L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (Y : Finset (Sites d L)) :
    (p.cutoff u hu).localTrace Y = ∑ x ∈ Y, u x ^ 2 * p.siteTrace x :=
  Finset.sum_congr rfl fun x _ => p.cutoff_siteTrace u hu x

lemma chiS_mem_Icc (d : Dim) {L : ℕ} [NeZero L] (R : ℝ)
    (S I : Finset (Sites d L)) (x : Sites d L) :
    chiS d R S I x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := thetaS_mem_Icc d R S I x
  exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩, Real.cos_le_one _⟩

/-- Proposition 15.1(a): `p.cutoff (chiS d R S I)` satisfies `Pair.preserves R p · I`
whenever `S ⊆ Iᶜ` and `0 < R`. -/
theorem preserves_cutoff_chiS (p : Pair d L) {R : ℝ} (hR : 0 < R)
    {S I : Finset (Sites d L)} (hS : S ⊆ Iᶜ) :
    preserves R p (p.cutoff (chiS d R S I) (chiS_mem_Icc d R S I)) I := by
  refine ⟨fun _ _ => ⟨Iff.rfl, rfl⟩, chiS d R S I, chiS_mem_Icc d R S I, ?_, ?_⟩
  · intro x _ hx_away
    apply chiS_eq_one_of_notMem_lostSites
    intro hxlost
    have hv_lt : scaledDist R S x < 4 := (Finset.mem_filter.mp hxlost).2
    by_cases hSne : S.Nonempty
    · obtain ⟨z, hzS, hzeq⟩ := exists_mem_siteDist hSne x
      have hge : 4 * R ≤ (torusMaxDist x z : ℝ) :=
        (Finset.mem_filter.mp hx_away).2 z (hS hzS)
      rw [scaledDist_eq_div hSne, ← hzeq, div_lt_iff₀ hR] at hv_lt
      linarith
    · simp [scaledDist, hSne] at hv_lt
  · intro x _ y _ i j
    exact p.cutoff_Γ (chiS d R S I) (chiS_mem_Icc d R S I) (x, i) (y, j)

/-! ### Explicit discrete one-body cutoff cost and kinetic inequality on `Y` -/

/-- Multiscale shifted squared gradient of `ϑ` inside `Y`, counting each pair `(x, x + t e_a)`
at the endpoint with smaller `ϑ` (matching `cutoff_sq2_le_symm`). -/
def shiftUpGradSq (d : Dim) {L : ℕ} [NeZero L] (W : Window) (R : ℝ)
    (Y : Finset (Sites d L)) (ϑ : Sites d L → ℝ) (z : Sites d L) : ℝ :=
  ∑ a : Fin d.toNat, HubbardFerro.scaleAvg W.n W.s fun t =>
    (R / (t : ℝ)) ^ 2 *
      ((if z + Pi.single a (t : ZMod L) ∈ Y ∧ ϑ z ≤ ϑ (z + Pi.single a (t : ZMod L)) then
          (ϑ (z + Pi.single a (t : ZMod L)) - ϑ z) ^ 2 else 0) +
       (if z - Pi.single a (t : ZMod L) ∈ Y ∧ ϑ z ≤ ϑ (z - Pi.single a (t : ZMod L)) then
          (ϑ (z - Pi.single a (t : ZMod L)) - ϑ z) ^ 2 else 0))

/-- Single-pair one-body cutoff inequality for `p.bondForm W x y`. -/
theorem bondForm_cutoff_le (p : Pair d L) (W : Window)
    {ϑ : Sites d L → ℝ} (hϑ : ∀ z, 0 ≤ ϑ z ∧ ϑ z ≤ Real.pi / 2)
    (hcos : ∀ z, Real.cos (ϑ z) ∈ Set.Icc (0 : ℝ) 1)
    (x y : Sites d L) (k : Orb d L) :
    p.bondForm W x y ((p.cutoff (fun z => Real.cos (ϑ z)) hcos).deltaColumn x y k) ≤
      p.bondForm W x y (p.deltaColumn x y k) -
        (W.α / 2) * max (Real.sin (ϑ x) ^ 2) (Real.sin (ϑ y) ^ 2) *
          sq2 (p.deltaColumn x y k) +
        2 * (ϑ x - ϑ y) ^ 2 *
          (if ϑ y ≤ ϑ x then sq2 (fun j => p.F (y, j) k) else sq2 (fun j => p.F (x, j) k)) := by
  let a₁ : Spinor := fun j => p.F (y, j) k
  let a₂ : Spinor := fun j => p.F (x, j) k
  let v' : Spinor := (p.cutoff (fun z => Real.cos (ϑ z)) hcos).deltaColumn x y k
  let v : Spinor := p.deltaColumn x y k
  let sm : ℝ := max (Real.sin (ϑ x) ^ 2) (Real.sin (ϑ y) ^ 2)
  have hsm_comm : max (Real.sin (ϑ y) ^ 2) (Real.sin (ϑ x) ^ 2) = sm := max_comm _ _
  have hv'_eq : v' = fun j => (Real.cos (ϑ y) : ℂ) * a₁ j - (Real.cos (ϑ x) : ℂ) * a₂ j := by
    funext j; simp [v', deltaColumn, cutoff_F, a₁, a₂]
  have hv_eq : v = fun j => a₁ j - a₂ j := rfl
  have hid := cutoff_sq2_le_symm (hϑ y).1 (hϑ y).2 (hϑ x).1 (hϑ x).2 a₁ a₂
  rw [← hv'_eq, ← hv_eq, hsm_comm] at hid
  have hmat : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, (∀ w, sq2 (M *ᵥ w) ≤ sq2 w) →
      sq2 (M *ᵥ v') ≤ (1 - 1 / 2 * sm) * sq2 (M *ᵥ v) +
        2 * (ϑ x - ϑ y) ^ 2 * (if ϑ y ≤ ϑ x then sq2 a₁ else sq2 a₂) := by
    intro M hM
    have hMv' : M *ᵥ v' = fun i =>
        (Real.cos (ϑ y) : ℂ) * (M *ᵥ a₁) i - (Real.cos (ϑ x) : ℂ) * (M *ᵥ a₂) i := by
      funext i
      rw [hv'_eq]
      simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
    have hMv : M *ᵥ v = fun i => (M *ᵥ a₁) i - (M *ᵥ a₂) i := by
      funext i
      rw [hv_eq]
      simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    have hc := cutoff_sq2_le_symm (hϑ y).1 (hϑ y).2 (hϑ x).1 (hϑ x).2 (M *ᵥ a₁) (M *ᵥ a₂)
    rw [← hMv', ← hMv, hsm_comm] at hc
    refine hc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    split_ifs <;> exact hM _
  have hbf : p.bondForm W x y v' ≤
      (1 - 1 / 2 * sm) * p.bondForm W x y v +
        2 * (ϑ x - ϑ y) ^ 2 * (if ϑ y ≤ ϑ x then sq2 a₁ else sq2 a₂) := by
    unfold bondForm
    by_cases h2d : d = .d2 ∧ W.δ ^ 2 < HubbardPlane.projDist (p.line x) (p.line y)
    · rw [ite_eq_left h2d, ite_eq_left h2d]
      exact hid
    · rw [ite_eq_right h2d, ite_eq_right h2d]
      have hlx := hmat (p.line x) (p.line_contracts x)
      have hly := hmat (p.line y) (p.line_contracts y)
      have hα0 : 0 ≤ W.α := W.elliptic.le
      have h1α : 0 ≤ (1 - W.α) / 2 := by linarith [W.upper]
      have hm1 := mul_le_mul_of_nonneg_left hid hα0
      have hm2 := mul_le_mul_of_nonneg_left (add_le_add hlx hly) h1α
      linarith
  have hsm0 : 0 ≤ sm := le_max_of_le_left (sq_nonneg _)
  have hα_le : W.α * sq2 v ≤ p.bondForm W x y v := (p.bond_bounds W x y v).1
  have hgain : (W.α / 2) * sm * sq2 v ≤ (1 / 2 * sm) * p.bondForm W x y v := by
    calc (W.α / 2) * sm * sq2 v = (1 / 2 * sm) * (W.α * sq2 v) := by ring
      _ ≤ (1 / 2 * sm) * p.bondForm W x y v :=
          mul_le_mul_of_nonneg_left hα_le (by positivity)
  linarith

/-- Explicit discrete one-body kinetic cutoff inequality for `Pair.qbar` on `Y`. -/
theorem qbar_cutoff_le (p : Pair d L) (W : Window) (R : ℝ) (Y : Finset (Sites d L))
    {ϑ : Sites d L → ℝ} (hϑ : ∀ z, 0 ≤ ϑ z ∧ ϑ z ≤ Real.pi / 2)
    (hcos : ∀ z, Real.cos (ϑ z) ∈ Set.Icc (0 : ℝ) 1) :
    (p.cutoff (fun z => Real.cos (ϑ z)) hcos).qbar W R Y - p.qbar W R Y ≤
      -(W.α / 2) * p.weightedQ W R Y
          (fun x y => max (Real.sin (ϑ x) ^ 2) (Real.sin (ϑ y) ^ 2)) +
        2 * ∑ z ∈ Y, shiftUpGradSq d W R Y ϑ z * p.siteTrace z := by
  let p' := p.cutoff (fun z => Real.cos (ϑ z)) hcos
  have hshift : ∀ (a : Fin d.toNat) (t : ℕ),
      p'.shifted Y R (p'.bondForm W) a t ≤
        p.shifted Y R (p.bondForm W) a t -
          (W.α / 2) * ((R / (t : ℝ)) ^ 2 * ∑ x ∈ Y,
            let y := x + Pi.single a (t : ZMod L)
            if y ∈ Y then max (Real.sin (ϑ x) ^ 2) (Real.sin (ϑ y) ^ 2) *
              ∑ k : Orb d L, sq2 (p.deltaColumn x y k) else 0) +
          2 * (R / (t : ℝ)) ^ 2 * ∑ z ∈ Y,
            ((if z + Pi.single a (t : ZMod L) ∈ Y ∧ ϑ z ≤ ϑ (z + Pi.single a (t : ZMod L)) then
                (ϑ (z + Pi.single a (t : ZMod L)) - ϑ z) ^ 2 else 0) +
             (if z - Pi.single a (t : ZMod L) ∈ Y ∧ ϑ z ≤ ϑ (z - Pi.single a (t : ZMod L)) then
                (ϑ (z - Pi.single a (t : ZMod L)) - ϑ z) ^ 2 else 0)) * p.siteTrace z := by
    intro a t
    let e : Sites d L := Pi.single a (t : ZMod L)
    unfold shifted
    have hpt : ∀ x ∈ Y,
        (if x + e ∈ Y then ∑ k : Orb d L, p.bondForm W x (x + e) (p'.deltaColumn x (x + e) k) else 0) ≤
        (if x + e ∈ Y then ∑ k : Orb d L, p.bondForm W x (x + e) (p.deltaColumn x (x + e) k) else 0) -
          (W.α / 2) * (if x + e ∈ Y then max (Real.sin (ϑ x) ^ 2) (Real.sin (ϑ (x + e)) ^ 2) *
            ∑ k : Orb d L, sq2 (p.deltaColumn x (x + e) k) else 0) +
          2 * ((if x + e ∈ Y ∧ ϑ x ≤ ϑ (x + e) then (ϑ (x + e) - ϑ x) ^ 2 * p.siteTrace x else 0) +
               (if x + e ∈ Y ∧ ϑ (x + e) ≤ ϑ x then (ϑ x - ϑ (x + e)) ^ 2 * p.siteTrace (x + e) else 0)) := by
      intro x _
      by_cases hy : x + e ∈ Y
      · rw [ite_eq_left hy, ite_eq_left hy, ite_eq_left hy]
        have hk := Finset.sum_le_sum (s := (Finset.univ : Finset (Orb d L)))
          fun k _ => p.bondForm_cutoff_le W hϑ hcos x (x + e) k
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hk
        have herr :
            (2 * (ϑ x - ϑ (x + e)) ^ 2 *
              ∑ k : Orb d L, if ϑ (x + e) ≤ ϑ x then sq2 (fun j => p.F (x + e, j) k)
                else sq2 (fun j => p.F (x, j) k)) ≤
            2 * ((if x + e ∈ Y ∧ ϑ x ≤ ϑ (x + e) then (ϑ (x + e) - ϑ x) ^ 2 * p.siteTrace x else 0) +
                 (if x + e ∈ Y ∧ ϑ (x + e) ≤ ϑ x then (ϑ x - ϑ (x + e)) ^ 2 * p.siteTrace (x + e) else 0)) := by
          by_cases hle : ϑ (x + e) ≤ ϑ x
          · have hsum_tr : (∑ k : Orb d L, if ϑ (x + e) ≤ ϑ x then sq2 (fun j => p.F (x + e, j) k)
                else sq2 (fun j => p.F (x, j) k)) = p.siteTrace (x + e) := by
              rw [p.siteTrace_eq_sum_sq2 (x + e)]
              exact Finset.sum_congr rfl fun k _ => ite_eq_left hle
            have h0 : 0 ≤ (if x + e ∈ Y ∧ ϑ x ≤ ϑ (x + e) then
                (ϑ (x + e) - ϑ x) ^ 2 * p.siteTrace x else 0) := by
              split_ifs
              · exact mul_nonneg (sq_nonneg _) (p.siteTrace_nonneg x)
              · exact le_rfl
            have hcond2 : x + e ∈ Y ∧ ϑ (x + e) ≤ ϑ x := ⟨hy, hle⟩
            rw [hsum_tr, ite_eq_left hcond2]
            linarith
          · have hle' : ϑ x ≤ ϑ (x + e) := le_of_not_ge hle
            have hsum_tr : (∑ k : Orb d L, if ϑ (x + e) ≤ ϑ x then sq2 (fun j => p.F (x + e, j) k)
                else sq2 (fun j => p.F (x, j) k)) = p.siteTrace x := by
              rw [p.siteTrace_eq_sum_sq2 x]
              exact Finset.sum_congr rfl fun k _ => ite_eq_right hle
            have hnot2 : ¬ (x + e ∈ Y ∧ ϑ (x + e) ≤ ϑ x) := fun h => hle h.2
            have hcond1 : x + e ∈ Y ∧ ϑ x ≤ ϑ (x + e) := ⟨hy, hle'⟩
            rw [hsum_tr, ite_eq_right hnot2, ite_eq_left hcond1]
            linarith [show (ϑ x - ϑ (x + e)) ^ 2 = (ϑ (x + e) - ϑ x) ^ 2 by ring]
        linarith
      · simp [hy]
    have hsum_x := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_add_distrib] at hsum_x
    have hreindex :
        (∑ x ∈ Y, if x + e ∈ Y ∧ ϑ (x + e) ≤ ϑ x then
          (ϑ x - ϑ (x + e)) ^ 2 * p.siteTrace (x + e) else 0) =
        ∑ z ∈ Y, if z - e ∈ Y ∧ ϑ z ≤ ϑ (z - e) then
          (ϑ (z - e) - ϑ z) ^ 2 * p.siteTrace z else 0 := by
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij' (fun x _ => x + e) (fun z _ => z - e) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxY, hyY, hle⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hyY, by simpa using hxY, by simpa using hle⟩
      · intro z hz
        obtain ⟨hzY, hxY, hle⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hxY, by simpa using hzY, by simpa using hle⟩
      · intro x _; abel
      · intro z _; abel
      · intro x _; rw [add_sub_cancel_right]
    rw [hreindex] at hsum_x
    have hcomb_z :
        (∑ x ∈ Y, if x + e ∈ Y ∧ ϑ x ≤ ϑ (x + e) then (ϑ (x + e) - ϑ x) ^ 2 * p.siteTrace x else 0) +
        (∑ z ∈ Y, if z - e ∈ Y ∧ ϑ z ≤ ϑ (z - e) then (ϑ (z - e) - ϑ z) ^ 2 * p.siteTrace z else 0) =
        ∑ z ∈ Y,
          ((if z + e ∈ Y ∧ ϑ z ≤ ϑ (z + e) then (ϑ (z + e) - ϑ z) ^ 2 else 0) +
           (if z - e ∈ Y ∧ ϑ z ≤ ϑ (z - e) then (ϑ (z - e) - ϑ z) ^ 2 else 0)) * p.siteTrace z := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [add_mul]
      congr 1 <;> split_ifs <;> ring
    rw [hcomb_z] at hsum_x
    have hmul := mul_le_mul_of_nonneg_left hsum_x (sq_nonneg (R / (t : ℝ)))
    dsimp only [e] at hmul
    have hp'_bf : p'.bondForm W = p.bondForm W := rfl
    rw [hp'_bf]
    linarith
  have hlin_avg : ∀ (φ₁ φ₂ φ₃ : ℕ → ℝ),
      HubbardFerro.scaleAvg W.n W.s (fun t => φ₁ t - (W.α / 2) * φ₂ t + 2 * φ₃ t) =
        HubbardFerro.scaleAvg W.n W.s φ₁ - (W.α / 2) * HubbardFerro.scaleAvg W.n W.s φ₂ +
          2 * HubbardFerro.scaleAvg W.n W.s φ₃ := by
    intro φ₁ φ₂ φ₃
    simp only [sub_eq_add_neg, ← neg_mul, ferroScaleAvg_add, ferroScaleAvg_mul]
  have ha_le : ∀ a : Fin d.toNat,
      HubbardFerro.scaleAvg W.n W.s (p'.shifted Y R (p'.bondForm W) a) ≤
        HubbardFerro.scaleAvg W.n W.s (p.shifted Y R (p.bondForm W) a) -
          (W.α / 2) * HubbardFerro.scaleAvg W.n W.s (fun t =>
            (R / (t : ℝ)) ^ 2 * ∑ x ∈ Y,
              let y := x + Pi.single a (t : ZMod L)
              if y ∈ Y then max (Real.sin (ϑ x) ^ 2) (Real.sin (ϑ y) ^ 2) *
                ∑ k : Orb d L, sq2 (p.deltaColumn x y k) else 0) +
          2 * ∑ z ∈ Y, (HubbardFerro.scaleAvg W.n W.s fun t =>
            (R / (t : ℝ)) ^ 2 *
              ((if z + Pi.single a (t : ZMod L) ∈ Y ∧ ϑ z ≤ ϑ (z + Pi.single a (t : ZMod L)) then
                  (ϑ (z + Pi.single a (t : ZMod L)) - ϑ z) ^ 2 else 0) +
               (if z - Pi.single a (t : ZMod L) ∈ Y ∧ ϑ z ≤ ϑ (z - Pi.single a (t : ZMod L)) then
                  (ϑ (z - Pi.single a (t : ZMod L)) - ϑ z) ^ 2 else 0))) * p.siteTrace z := by
    intro a
    have hm : HubbardFerro.scaleAvg W.n W.s (p'.shifted Y R (p'.bondForm W) a) ≤
        HubbardFerro.scaleAvg W.n W.s (fun t =>
          p.shifted Y R (p.bondForm W) a t -
            (W.α / 2) * ((R / (t : ℝ)) ^ 2 * ∑ x ∈ Y,
              let y := x + Pi.single a (t : ZMod L)
              if y ∈ Y then max (Real.sin (ϑ x) ^ 2) (Real.sin (ϑ y) ^ 2) *
                ∑ k : Orb d L, sq2 (p.deltaColumn x y k) else 0) +
            2 * ((R / (t : ℝ)) ^ 2 * ∑ z ∈ Y,
              ((if z + Pi.single a (t : ZMod L) ∈ Y ∧ ϑ z ≤ ϑ (z + Pi.single a (t : ZMod L)) then
                  (ϑ (z + Pi.single a (t : ZMod L)) - ϑ z) ^ 2 else 0) +
               (if z - Pi.single a (t : ZMod L) ∈ Y ∧ ϑ z ≤ ϑ (z - Pi.single a (t : ZMod L)) then
                  (ϑ (z - Pi.single a (t : ZMod L)) - ϑ z) ^ 2 else 0)) * p.siteTrace z)) := by
      refine HubbardTexture.scaleAvg_mono W.n W.s fun t _ _ => ?_
      simpa only [mul_assoc] using hshift a t
    rw [hlin_avg] at hm
    refine hm.trans (le_of_eq ?_)
    congr 2
    have h1 : ∀ t : ℕ,
        (R / (t : ℝ)) ^ 2 * (∑ z ∈ Y,
          ((if z + Pi.single a (t : ZMod L) ∈ Y ∧ ϑ z ≤ ϑ (z + Pi.single a (t : ZMod L)) then
              (ϑ (z + Pi.single a (t : ZMod L)) - ϑ z) ^ 2 else 0) +
           (if z - Pi.single a (t : ZMod L) ∈ Y ∧ ϑ z ≤ ϑ (z - Pi.single a (t : ZMod L)) then
              (ϑ (z - Pi.single a (t : ZMod L)) - ϑ z) ^ 2 else 0)) * p.siteTrace z) =
        ∑ z ∈ Y, ((R / (t : ℝ)) ^ 2 *
          ((if z + Pi.single a (t : ZMod L) ∈ Y ∧ ϑ z ≤ ϑ (z + Pi.single a (t : ZMod L)) then
              (ϑ (z + Pi.single a (t : ZMod L)) - ϑ z) ^ 2 else 0) +
           (if z - Pi.single a (t : ZMod L) ∈ Y ∧ ϑ z ≤ ϑ (z - Pi.single a (t : ZMod L)) then
              (ϑ (z - Pi.single a (t : ZMod L)) - ϑ z) ^ 2 else 0))) * p.siteTrace z := by
      intro t; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [h1]
    change HubbardTexture.scaleAvg W.n W.s _ = _
    rw [HubbardTexture.scaleAvg_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact ferroScaleAvg_mul_right W.n W.s _ (p.siteTrace z)
  have hsum_a := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d.toNat))) fun a _ => ha_le a
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_comm (s := (Finset.univ : Finset (Fin d.toNat))) (t := Y)] at hsum_a
  have hgrad_eq :
      (∑ z ∈ Y, ∑ a : Fin d.toNat, (HubbardFerro.scaleAvg W.n W.s fun t =>
        (R / (t : ℝ)) ^ 2 *
          ((if z + Pi.single a (t : ZMod L) ∈ Y ∧ ϑ z ≤ ϑ (z + Pi.single a (t : ZMod L)) then
              (ϑ (z + Pi.single a (t : ZMod L)) - ϑ z) ^ 2 else 0) +
           (if z - Pi.single a (t : ZMod L) ∈ Y ∧ ϑ z ≤ ϑ (z - Pi.single a (t : ZMod L)) then
              (ϑ (z - Pi.single a (t : ZMod L)) - ϑ z) ^ 2 else 0))) * p.siteTrace z) =
      ∑ z ∈ Y, shiftUpGradSq d W R Y ϑ z * p.siteTrace z :=
    Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
  rw [hgrad_eq] at hsum_a
  change p'.qbar W R Y ≤
    p.qbar W R Y - (W.α / 2) * p.weightedQ W R Y
      (fun x y => max (Real.sin (ϑ x) ^ 2) (Real.sin (ϑ y) ^ 2)) +
      2 * ∑ z ∈ Y, shiftUpGradSq d W R Y ϑ z * p.siteTrace z at hsum_a
  linarith

/-- Explicit discrete one-body `Pair.excess` cutoff inequality on `Y`. -/
theorem excess_cutoff_le_discrete (p : Pair d L) (W : Window) (R μ : ℝ)
    (Y : Finset (Sites d L))
    {ϑ : Sites d L → ℝ} (hϑ : ∀ z, 0 ≤ ϑ z ∧ ϑ z ≤ Real.pi / 2)
    (hcos : ∀ z, Real.cos (ϑ z) ∈ Set.Icc (0 : ℝ) 1) :
    (p.cutoff (fun z => Real.cos (ϑ z)) hcos).excess W R μ Y - p.excess W R μ Y ≤
      -(W.α / 2) * p.weightedQ W R Y
          (fun x y => max (Real.sin (ϑ x) ^ 2) (Real.sin (ϑ y) ^ 2)) +
        ∑ z ∈ Y, (2 * shiftUpGradSq d W R Y ϑ z + R ^ 2 * μ * Real.sin (ϑ z) ^ 2) *
          p.siteTrace z := by
  let p' := p.cutoff (fun z => Real.cos (ϑ z)) hcos
  have htr : p.localTrace Y - p'.localTrace Y =
      ∑ z ∈ Y, Real.sin (ϑ z) ^ 2 * p.siteTrace z := by
    rw [p.localTrace_eq_sum_siteTrace Y, p.cutoff_localTrace _ hcos Y, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hcs := Real.cos_sq_add_sin_sq (ϑ z)
    linear_combination -(p.siteTrace z) * hcs
  have hdiff : p'.excess W R μ Y - p.excess W R μ Y =
      (p'.qbar W R Y - p.qbar W R Y) + R ^ 2 * μ * (p.localTrace Y - p'.localTrace Y) := by
    unfold excess
    have hΩ : p'.Ω = p.Ω := rfl
    rw [hΩ]
    ring
  rw [hdiff, htr]
  have hqb := p.qbar_cutoff_le W R Y hϑ hcos
  have hcomb :
      2 * (∑ z ∈ Y, shiftUpGradSq d W R Y ϑ z * p.siteTrace z) +
        R ^ 2 * μ * (∑ z ∈ Y, Real.sin (ϑ z) ^ 2 * p.siteTrace z) =
      ∑ z ∈ Y, (2 * shiftUpGradSq d W R Y ϑ z + R ^ 2 * μ * Real.sin (ϑ z) ^ 2) *
        p.siteTrace z := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  linarith

/-! ### Proof of Lemma 15.2(b): local trace bound on rectangular boxes -/

/-- Testing `p.cap : (P - F Fᴴ).PosSemidef` against the two spin-constant indicator vectors
on `Y` gives `∑_k sq2(∑_{z ∈ Y} F(z, ·) k) ≤ Y.card`. -/
lemma sum_sq2_boxSum_le_card (p : Pair d L) (Y : Finset (Sites d L)) :
    (∑ k : Orb d L, sq2 (fun i => ∑ z ∈ Y, p.F (z, i) k)) ≤ (Y.card : ℝ) := by
  have hspin : ∀ i : Fin 2,
      (∑ k : Orb d L, ‖∑ z ∈ Y, p.F (z, i) k‖ ^ 2) ≤
        ∑ z ∈ Y, if z ∈ p.Ω then ‖p.χ z i‖ ^ 2 else 0 := by
    intro i
    let v : Orb d L → ℂ := fun q => if q.1 ∈ Y ∧ q.2 = i then 1 else 0
    let vf := Finsupp.equivFunOnFinite.symm v
    have hpsd := (Complex.le_def.mp (p.cap.2 vf)).1
    have hquad : (vf.sum fun q₁ x₁ => vf.sum fun q₂ x₂ =>
        star x₁ * (spinProjection (d := d) p.Ω p.χ - p.F * p.Fᴴ) q₁ q₂ * x₂) =
        (star v ⬝ᵥ (spinProjection (d := d) p.Ω p.χ) *ᵥ v) -
          (star v ⬝ᵥ (p.F * p.Fᴴ) *ᵥ v) := by
      have hf : ∀ M : Kernel d L,
          (vf.sum fun q₁ x₁ => vf.sum fun q₂ x₂ => star x₁ * M q₁ q₂ * x₂) =
            star v ⬝ᵥ M *ᵥ v := by
        intro M
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
        simp only [vf, Finsupp.coe_equivFunOnFinite_symm, dotProduct,
          Matrix.mulVec, Pi.star_apply]
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finset.mul_sum]
        simp only [Finsupp.coe_equivFunOnFinite_symm]
        exact Finset.sum_congr rfl fun q₂ _ => by ring
      rw [hf (spinProjection (d := d) p.Ω p.χ - p.F * p.Fᴴ)]
      simp only [Matrix.sub_mulVec, dotProduct_sub]
    rw [hquad, Complex.zero_re, Complex.sub_re] at hpsd
    have hP_all : (star v ⬝ᵥ (spinProjection (d := d) p.Ω p.χ) *ᵥ v).re =
        ∑ z ∈ Y, if z ∈ p.Ω then ‖p.χ z i‖ ^ 2 else 0 := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v, spinProjection, Matrix.of_apply,
        Fintype.sum_prod_type]
      rw [Complex.re_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : Sites d L => z ∈ Y)]
      have hout : (∑ z₁ ∈ Finset.univ.filter (fun z : Sites d L => z ∉ Y),
          (∑ a₁ : Fin 2, star (if z₁ ∈ Y ∧ a₁ = i then (1 : ℂ) else 0) *
            ∑ z₂ : Sites d L, ∑ a₂ : Fin 2,
              (if z₁ = z₂ ∧ z₁ ∈ p.Ω then rankOneProj (p.χ z₁) a₁ a₂ else 0) *
              if z₂ ∈ Y ∧ a₂ = i then 1 else 0).re) = 0 := by
        refine Finset.sum_eq_zero fun z₁ hz₁ => ?_
        have hnot : z₁ ∉ Y := (Finset.mem_filter.mp hz₁).2
        simp [hnot]
      rw [hout, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun z₁ hz₁ => ?_
      rw [Finset.sum_eq_single i]
      · simp only [hz₁, and_self, ite_true, star_one, one_mul]
        rw [Finset.sum_eq_single z₁]
        · rw [Finset.sum_eq_single i]
          · by_cases hΩ : z₁ ∈ p.Ω
            · simp [hz₁, hΩ, rankOneProj, Complex.sq_norm, Complex.normSq_apply]
            · simp [hz₁, hΩ]
          · intro a₂ _ ha₂; simp [ha₂]
          · intro h; exact (h (Finset.mem_univ i)).elim
        · intro z₂ _ hz₂; simp [Ne.symm hz₂]
        · intro h; exact (h (Finset.mem_univ z₁)).elim
      · intro a₁ _ ha₁; simp [ha₁]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hF : (star v ⬝ᵥ (p.F * p.Fᴴ) *ᵥ v).re =
        ∑ k : Orb d L, ‖∑ z ∈ Y, p.F (z, i) k‖ ^ 2 := by
      have hvec : (p.Fᴴ *ᵥ v) = fun k => ∑ z ∈ Y, star (p.F (z, i) k) := by
        funext k
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, v, Fintype.sum_prod_type]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : Sites d L => z ∈ Y)]
        have hout : (∑ z ∈ Finset.univ.filter (fun z : Sites d L => z ∉ Y),
            ∑ a : Fin 2, star (p.F (z, a) k) * if z ∈ Y ∧ a = i then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun z hz => by simp [(Finset.mem_filter.mp hz).2]
        rw [hout, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [Finset.sum_eq_single i]
        · simp [hz]
        · intro a _ ha; simp [ha]
        · intro h; exact (h (Finset.mem_univ i)).elim
      have hdot : star v ⬝ᵥ (p.F * p.Fᴴ) *ᵥ v =
          star (p.Fᴴ *ᵥ v) ⬝ᵥ (p.Fᴴ *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        congr 1
        ext k
        simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
      rw [hdot, hvec]
      simp only [dotProduct, Pi.star_apply, star_sum, star_star]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      let S_k : ℂ := ∑ z ∈ Y, p.F (z, i) k
      have h1 : (∑ z ∈ Y, star (p.F (z, i) k)) = star S_k :=
        (star_sum Y fun z => p.F (z, i) k).symm
      change (S_k * ∑ z ∈ Y, star (p.F (z, i) k)).re = ‖S_k‖ ^ 2
      rw [h1, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    linarith
  calc (∑ k : Orb d L, sq2 (fun i => ∑ z ∈ Y, p.F (z, i) k))
      = ∑ i : Fin 2, ∑ k : Orb d L, ‖∑ z ∈ Y, p.F (z, i) k‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ i : Fin 2, ∑ z ∈ Y, if z ∈ p.Ω then ‖p.χ z i‖ ^ 2 else 0 :=
        Finset.sum_le_sum fun i _ => hspin i
    _ = ∑ z ∈ Y, if z ∈ p.Ω then (∑ i : Fin 2, ‖p.χ z i‖ ^ 2) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hΩ : z ∈ p.Ω <;> simp [hΩ]
    _ ≤ ∑ _z ∈ Y, (1 : ℝ) := by
        refine Finset.sum_le_sum fun z _ => ?_
        by_cases hΩ : z ∈ p.Ω
        · rw [ite_eq_left hΩ, p.unit z]
        · rw [ite_eq_right hΩ]; norm_num
    _ = (Y.card : ℝ) := by simp

/-- Complex variance identity on any finite set `Y`. -/
lemma card_mul_localTrace_eq (p : Pair d L) (Y : Finset (Sites d L)) :
    (Y.card : ℝ) * p.localTrace Y =
      (∑ k : Orb d L, sq2 (fun i => ∑ z ∈ Y, p.F (z, i) k)) +
        (1 / 2) * ∑ z ∈ Y, ∑ z' ∈ Y, ∑ k : Orb d L, sq2 (p.deltaColumn z z' k) := by
  have h1d : ∀ w : Sites d L → ℂ,
      2 * (Y.card : ℝ) * (∑ z ∈ Y, ‖w z‖ ^ 2) =
        2 * ‖∑ z ∈ Y, w z‖ ^ 2 + ∑ z ∈ Y, ∑ z' ∈ Y, ‖w z' - w z‖ ^ 2 := by
    intro w
    have hpt : ∀ z z' : Sites d L,
        ‖w z' - w z‖ ^ 2 = ‖w z'‖ ^ 2 + ‖w z‖ ^ 2 - 2 * (w z' * star (w z)).re := by
      intro z z'
      simp only [Complex.star_def, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : (∑ _z ∈ Y, ∑ z' ∈ Y, ‖w z'‖ ^ 2) = (Y.card : ℝ) * ∑ z' ∈ Y, ‖w z'‖ ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hs2 : (∑ z ∈ Y, ∑ _z' ∈ Y, ‖w z‖ ^ 2) = (Y.card : ℝ) * ∑ z ∈ Y, ‖w z‖ ^ 2 := by
      simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hs3 : (∑ z ∈ Y, ∑ z' ∈ Y, 2 * (w z' * star (w z)).re) =
        2 * ‖∑ z ∈ Y, w z‖ ^ 2 := by
      let S_w : ℂ := ∑ z ∈ Y, w z
      have h1 : (∑ z ∈ Y, ∑ z' ∈ Y, 2 * (w z' * star (w z)).re) =
          2 * (S_w * star S_w).re := by
        simp_rw [← Finset.mul_sum, ← Complex.re_sum]
        congr 1
        have hsum_prod : (∑ z ∈ Y, ∑ z' ∈ Y, w z' * star (w z)) = S_w * star S_w := by
          dsimp only [S_w]
          rw [star_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_mul]
        rw [hsum_prod]
      rw [h1, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    linarith
  have hsum_ik :
      2 * (Y.card : ℝ) * (∑ z ∈ Y, p.siteTrace z) =
        2 * (∑ k : Orb d L, sq2 (fun i => ∑ z ∈ Y, p.F (z, i) k)) +
          ∑ z ∈ Y, ∑ z' ∈ Y, ∑ k : Orb d L, sq2 (p.deltaColumn z z' k) := by
    simp_rw [p.siteTrace_eq_sum_sq2]
    unfold sq2 deltaColumn
    rw [Finset.sum_comm (s := Y) (t := Finset.univ),
      Finset.mul_sum (s := (Finset.univ : Finset (Orb d L)))]
    have hswap1 :
        (∑ k : Orb d L, 2 * (Y.card : ℝ) * ∑ x ∈ Y, ∑ i : Fin 2, ‖p.F (x, i) k‖ ^ 2) =
        ∑ k : Orb d L, ∑ i : Fin 2, 2 * (Y.card : ℝ) * ∑ z ∈ Y, ‖p.F (z, i) k‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
    rw [hswap1]
    simp_rw [h1d]
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    calc (∑ k : Orb d L, ∑ i : Fin 2, ∑ z ∈ Y, ∑ z' ∈ Y, ‖p.F (z', i) k - p.F (z, i) k‖ ^ 2)
        = ∑ k : Orb d L, ∑ z ∈ Y, ∑ z' ∈ Y, ∑ i : Fin 2, ‖p.F (z', i) k - p.F (z, i) k‖ ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ z ∈ Y, ∑ z' ∈ Y, ∑ k : Orb d L, ∑ i : Fin 2, ‖p.F (z', i) k - p.F (z, i) k‖ ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [p.localTrace_eq_sum_siteTrace Y]
  linarith

private def boxDiffSq (p : Pair d L) (c : Sites d L) (u v : Fin d.toNat → ℕ) : ℝ :=
  ∑ k : Orb d L, sq2 (fun s => p.F (boxPt c v, s) k - p.F (boxPt c u, s) k)

private lemma boxDiffSq_nonneg (p : Pair d L) (c : Sites d L) (u v : Fin d.toNat → ℕ) :
    0 ≤ p.boxDiffSq c u v :=
  Finset.sum_nonneg fun _ _ => sq2_nonneg _

private lemma boxDiffSq_symm (p : Pair d L) (c : Sites d L) (u v : Fin d.toNat → ℕ) :
    p.boxDiffSq c u v = p.boxDiffSq c v u := by
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
  rw [norm_sub_rev]

private lemma boxDiffSq_tri (p : Pair d L) (c : Sites d L) (u v w : Fin d.toNat → ℕ) :
    p.boxDiffSq c u w ≤ 2 * p.boxDiffSq c u v + 2 * p.boxDiffSq c v w := by
  unfold boxDiffSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  unfold sq2
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  dsimp only
  have hsub : p.F (boxPt c w, s) k - p.F (boxPt c u, s) k =
      (p.F (boxPt c v, s) k - p.F (boxPt c u, s) k) +
        (p.F (boxPt c w, s) k - p.F (boxPt c v, s) k) := by ring
  rw [hsub]
  have h1 := norm_add_le (p.F (boxPt c v, s) k - p.F (boxPt c u, s) k)
    (p.F (boxPt c w, s) k - p.F (boxPt c v, s) k)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖p.F (boxPt c v, s) k - p.F (boxPt c u, s) k‖ -
    ‖p.F (boxPt c w, s) k - p.F (boxPt c v, s) k‖)]

private def boxShiftEnergy (p : Pair d L) (B : TorBox d.toNat L)
    (a : Fin d.toNat) (t : ℕ) : ℝ :=
  ∑ u ∈ (boxIdx B.side).filter (fun u => u a + t < B.side a),
    p.boxDiffSq B.corner u (Function.update u a (u a + t))

private lemma boxShiftEnergy_nonneg (p : Pair d L) (B : TorBox d.toNat L)
    (a : Fin d.toNat) (t : ℕ) : 0 ≤ p.boxShiftEnergy B a t :=
  Finset.sum_nonneg fun _ _ => p.boxDiffSq_nonneg B.corner _ _

private lemma boxShiftEnergy_small_le (p : Pair d L) (B : TorBox d.toNat L)
    {S b : ℕ} (hS_pos : 1 ≤ S) (h8S_b : 8 * S ≤ b) {a : Fin d.toNat}
    (hBa : b ≤ B.side a) {r : ℕ} (hr1 : 1 ≤ r) (hrh : r ≤ max 1 (S / 2)) :
    p.boxShiftEnergy B a r ≤
      (16 / (S : ℝ)) * ∑ t ∈ Finset.Ico S (2 * S), p.boxShiftEnergy B a t := by
  let h : ℕ := max 1 (S / 2)
  by_cases hS1 : S = 1
  · have hh1 : h = 1 := by dsimp [h]; rw [hS1]; norm_num
    have hr_eq : r = 1 := by omega
    subst hr_eq
    rw [hS1]
    have hIco1 : Finset.Ico 1 (2 * 1) = {1} := by decide
    rw [hIco1, Finset.sum_singleton, Nat.cast_one, div_one]
    linarith [p.boxShiftEnergy_nonneg B a 1]
  · have hS2 : 2 ≤ S := by omega
    have hh_eq : h = S / 2 := max_eq_right (by omega)
    have hr_S2 : r ≤ S / 2 := hh_eq ▸ hrh
    have hE_pair : ∀ t ∈ Finset.Ico (S + r) (2 * S),
        p.boxShiftEnergy B a r ≤
          4 * p.boxShiftEnergy B a t + 4 * p.boxShiftEnergy B a (t - r) := by
      intro t ht
      obtain ⟨ht_lo, ht_hi⟩ := Finset.mem_Ico.mp ht
      let domR := (boxIdx B.side).filter fun u => u a + r < B.side a
      let domLo := domR.filter fun u => u a + 2 * S < B.side a
      let domHi := domR.filter fun u => ¬ (u a + 2 * S < B.side a)
      have hsplit_dom : p.boxShiftEnergy B a r =
          (∑ u ∈ domLo, p.boxDiffSq B.corner u (Function.update u a (u a + r))) +
          (∑ u ∈ domHi, p.boxDiffSq B.corner u (Function.update u a (u a + r))) :=
        (Finset.sum_filter_add_sum_filter_not domR
          (fun u => u a + 2 * S < B.side a) _).symm
      rw [hsplit_dom]
      have hlo_le : (∑ u ∈ domLo, p.boxDiffSq B.corner u (Function.update u a (u a + r))) ≤
          2 * p.boxShiftEnergy B a t + 2 * p.boxShiftEnergy B a (t - r) := by
        have hpt : ∀ u ∈ domLo,
            p.boxDiffSq B.corner u (Function.update u a (u a + r)) ≤
              2 * p.boxDiffSq B.corner u (Function.update u a (u a + t)) +
              2 * p.boxDiffSq B.corner (Function.update u a (u a + r))
                (Function.update (Function.update u a (u a + r)) a ((u a + r) + (t - r))) := by
          intro u _
          have hupd : Function.update (Function.update u a (u a + r)) a ((u a + r) + (t - r)) =
              Function.update u a (u a + t) := by
            rw [Function.update_idem, show (u a + r) + (t - r) = u a + t by omega]
          rw [hupd, p.boxDiffSq_symm B.corner (Function.update u a (u a + r))
            (Function.update u a (u a + t))]
          exact p.boxDiffSq_tri B.corner u (Function.update u a (u a + t))
            (Function.update u a (u a + r))
        refine (Finset.sum_le_sum hpt).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => p.boxDiffSq_nonneg _ _ _)
          intro u hu
          obtain ⟨huR, hu2S⟩ := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp huR).1, by omega⟩
        · let φ₁ (u : Fin d.toNat → ℕ) := Function.update u a (u a + r)
          have hinj₁ : Set.InjOn φ₁ (domLo : Set (Fin d.toNat → ℕ)) := by
            intro u₁ _ u₂ _ heq
            funext j
            by_cases hj : j = a
            · subst hj
              have := congrFun heq j
              simp only [φ₁, Function.update_self] at this
              omega
            · have := congrFun heq j
              simpa [φ₁, hj] using this
          have hsub₁ : domLo.image φ₁ ⊆
              (boxIdx B.side).filter (fun w => w a + (t - r) < B.side a) := by
            intro w hw
            rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
            obtain ⟨huR, hu2S⟩ := Finset.mem_filter.mp hu
            obtain ⟨huB, hur⟩ := Finset.mem_filter.mp huR
            refine Finset.mem_filter.mpr ⟨?_, ?_⟩
            · rw [Exclusion.mem_boxIdx] at huB ⊢
              intro j
              by_cases hj : j = a
              · subst hj; simpa [φ₁] using hur
              · simpa [φ₁, hj] using huB j
            · simp only [φ₁, Function.update_self]; omega
          have hrew : (∑ u ∈ domLo,
              p.boxDiffSq B.corner (φ₁ u) (Function.update (φ₁ u) a ((u a + r) + (t - r)))) =
              ∑ w ∈ domLo.image φ₁,
                p.boxDiffSq B.corner w (Function.update w a (w a + (t - r))) := by
            rw [Finset.sum_image hinj₁]
            exact Finset.sum_congr rfl fun u _ => by simp [φ₁]
          rw [hrew]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub₁ fun _ _ _ => p.boxDiffSq_nonneg _ _ _
      have hhi_le : (∑ u ∈ domHi, p.boxDiffSq B.corner u (Function.update u a (u a + r))) ≤
          2 * p.boxShiftEnergy B a (t - r) + 2 * p.boxShiftEnergy B a t := by
        let φ₂ (u : Fin d.toNat → ℕ) := Function.update u a (u a + r - t)
        have hua_ge : ∀ u ∈ domHi, t ≤ u a + r := by
          intro u hu
          have hnot : ¬ (u a + 2 * S < B.side a) := (Finset.mem_filter.mp hu).2
          have hb_le : 8 * S ≤ B.side a := h8S_b.trans hBa
          omega
        have hpt : ∀ u ∈ domHi,
            p.boxDiffSq B.corner u (Function.update u a (u a + r)) ≤
              2 * p.boxDiffSq B.corner (φ₂ u) (Function.update (φ₂ u) a ((φ₂ u) a + (t - r))) +
              2 * p.boxDiffSq B.corner (φ₂ u) (Function.update (φ₂ u) a ((φ₂ u) a + t)) := by
          intro u hu
          have hge := hua_ge u hu
          have h1 : Function.update (φ₂ u) a ((φ₂ u) a + (t - r)) = u := by
            funext j
            by_cases hj : j = a
            · subst hj; simp only [φ₂, Function.update_self]; omega
            · simp [φ₂, hj]
          have h2 : Function.update (φ₂ u) a ((φ₂ u) a + t) =
              Function.update u a (u a + r) := by
            funext j
            by_cases hj : j = a
            · subst hj; simp only [φ₂, Function.update_self]; omega
            · simp [φ₂, hj]
          rw [h1, h2, p.boxDiffSq_symm B.corner (φ₂ u) u]
          exact p.boxDiffSq_tri B.corner u (φ₂ u) (Function.update u a (u a + r))
        refine (Finset.sum_le_sum hpt).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hinj₂ : Set.InjOn φ₂ (domHi : Set (Fin d.toNat → ℕ)) := by
          intro u₁ hu₁ u₂ hu₂ heq
          have hg1 := hua_ge u₁ hu₁
          have hg2 := hua_ge u₂ hu₂
          funext j
          by_cases hj : j = a
          · subst hj
            have := congrFun heq j
            simp only [φ₂, Function.update_self] at this
            omega
          · have := congrFun heq j
            simpa [φ₂, hj] using this
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        · have hsub : domHi.image φ₂ ⊆
              (boxIdx B.side).filter (fun w => w a + (t - r) < B.side a) := by
            intro w hw
            rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
            have hge := hua_ge u hu
            obtain ⟨huB, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hu).1
            rw [Exclusion.mem_boxIdx] at huB
            refine Finset.mem_filter.mpr ⟨?_, ?_⟩
            · rw [Exclusion.mem_boxIdx]; intro j
              by_cases hj : j = a
              · subst hj; simp only [φ₂, Function.update_self]; have := huB j; omega
              · simpa [φ₂, hj] using huB j
            · simp only [φ₂, Function.update_self]; have := huB a; omega
          rw [← Finset.sum_image
            (f := fun w => p.boxDiffSq B.corner w (Function.update w a (w a + (t - r)))) hinj₂]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => p.boxDiffSq_nonneg _ _ _
        · have hsub : domHi.image φ₂ ⊆
              (boxIdx B.side).filter (fun w => w a + t < B.side a) := by
            intro w hw
            rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
            have hge := hua_ge u hu
            obtain ⟨huB, hur⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hu).1
            rw [Exclusion.mem_boxIdx] at huB
            refine Finset.mem_filter.mpr ⟨?_, ?_⟩
            · rw [Exclusion.mem_boxIdx]; intro j
              by_cases hj : j = a
              · subst hj; simp only [φ₂, Function.update_self]; have := huB j; omega
              · simpa [φ₂, hj] using huB j
            · simp only [φ₂, Function.update_self]; omega
          rw [← Finset.sum_image
            (f := fun w => p.boxDiffSq B.corner w (Function.update w a (w a + t))) hinj₂]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => p.boxDiffSq_nonneg _ _ _
      linarith
    have hcard_Ico : S ≤ 2 * (Finset.Ico (S + r) (2 * S)).card := by
      rw [Nat.card_Ico]
      have h2r : 2 * r ≤ S := by omega
      change S ≤ 2 * (2 * S - (S + r))
      omega
    have hsum_Ico := Finset.sum_le_sum hE_pair
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum] at hsum_Ico
    have hsub1 : (∑ t ∈ Finset.Ico (S + r) (2 * S), p.boxShiftEnergy B a t) ≤
        ∑ t ∈ Finset.Ico S (2 * S), p.boxShiftEnergy B a t :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico (by omega) le_rfl) (fun _ _ _ => p.boxShiftEnergy_nonneg B _ _)
    have hsub2 : (∑ t ∈ Finset.Ico (S + r) (2 * S), p.boxShiftEnergy B a (t - r)) ≤
        ∑ s ∈ Finset.Ico S (2 * S), p.boxShiftEnergy B a s := by
      have hinj_sub : Set.InjOn (fun t => t - r) (Finset.Ico (S + r) (2 * S) : Set ℕ) := by
        intro t₁ ht₁ t₂ ht₂ heq
        dsimp only at heq
        have h1 := (Finset.mem_Ico.mp ht₁).1
        have h2 := (Finset.mem_Ico.mp ht₂).1
        omega
      rw [← Finset.sum_image hinj_sub]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => p.boxShiftEnergy_nonneg B _ _)
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
      obtain ⟨ht1, ht2⟩ := Finset.mem_Ico.mp ht
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hS_posR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS_pos
    have hcardR : (S : ℝ) ≤ 2 * ((Finset.Ico (S + r) (2 * S)).card : ℝ) := by
      exact_mod_cast hcard_Ico
    rw [div_mul_eq_mul_div, le_div_iff₀ hS_posR]
    calc p.boxShiftEnergy B a r * (S : ℝ)
        ≤ p.boxShiftEnergy B a r * (2 * ((Finset.Ico (S + r) (2 * S)).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hcardR (p.boxShiftEnergy_nonneg B a r)
      _ = 2 * (((Finset.Ico (S + r) (2 * S)).card : ℝ) * p.boxShiftEnergy B a r) := by ring
      _ ≤ 2 * (4 * (∑ t ∈ Finset.Ico S (2 * S), p.boxShiftEnergy B a t) +
            4 * (∑ t ∈ Finset.Ico S (2 * S), p.boxShiftEnergy B a t)) := by
          linarith [hsum_Ico, hsub1, hsub2]
      _ = 16 * ∑ t ∈ Finset.Ico S (2 * S), p.boxShiftEnergy B a t := by ring

private lemma boxDiffSq_coord_sum_le (p : Pair d L) (B : TorBox d.toNat L)
    {S b : ℕ} (hS_pos : 1 ≤ S) (h8S_b : 8 * S ≤ b)
    (hB : ∀ j : Fin d.toNat, b ≤ B.side j ∧ B.side j ≤ 2 * b ∧ B.side j ≤ L)
    (a : Fin d.toNat) :
    (∑ u ∈ boxIdx B.side, ∑ v ∈ boxIdx B.side,
      p.boxDiffSq B.corner (fun j => if j.1 < a.1 then v j else u j)
        (fun j => if j.1 < a.1 + 1 then v j else u j)) ≤
    3500 * (B.sites.card : ℝ) * ((b : ℝ) ^ 2 / (S : ℝ) ^ 2) *
      ((1 / (S : ℝ)) * ∑ t ∈ Finset.Ico S (2 * S), p.boxShiftEnergy B a t) := by
  have hBL : ∀ j, B.side j ≤ L := fun j => (hB j).2.2
  let mid (u v : Fin d.toNat → ℕ) (m : ℕ) : Fin d.toNat → ℕ :=
    fun j => if j.1 < m then v j else u j
  let side' : Fin d.toNat → ℕ := Function.update B.side a 1
  have hcard_side' : (boxIdx side').card * B.side a = B.sites.card := by
    rw [B.card_sites hBL, boxIdx, Fintype.card_piFinset]
    simp only [Finset.card_range]
    rw [← Finset.prod_erase_mul Finset.univ B.side (Finset.mem_univ a)]
    congr 1
    rw [← Finset.prod_erase_mul Finset.univ side' (Finset.mem_univ a)]
    simp only [side', Function.update_self, mul_one]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ a := (Finset.mem_erase.mp hj).1
    simp [hne]
  have hrew_2d :
      (∑ u ∈ boxIdx B.side, ∑ v ∈ boxIdx B.side,
        p.boxDiffSq B.corner (mid u v a.1) (mid u v (a.1 + 1))) =
      ((boxIdx side').card : ℝ) *
        ∑ z ∈ boxIdx side',
          ∑ p₀ ∈ Finset.range (B.side a), ∑ q₀ ∈ Finset.range (B.side a),
            p.boxDiffSq B.corner (Function.update z a p₀) (Function.update z a q₀) := by
    rw [← Finset.sum_product']
    let Target := (boxIdx side' ×ˢ boxIdx side') ×ˢ
      (Finset.range (B.side a) ×ˢ Finset.range (B.side a))
    let Φ (uv : (Fin d.toNat → ℕ) × (Fin d.toNat → ℕ)) :
        ((Fin d.toNat → ℕ) × (Fin d.toNat → ℕ)) × (ℕ × ℕ) :=
      ((fun j => if j = a then 0 else if j.1 < a.1 then uv.1 j else uv.2 j,
        fun j => if j = a then 0 else if j.1 < a.1 then uv.2 j else uv.1 j),
       (uv.1 a, uv.2 a))
    let Ψ (t : ((Fin d.toNat → ℕ) × (Fin d.toNat → ℕ)) × (ℕ × ℕ)) :
        (Fin d.toNat → ℕ) × (Fin d.toNat → ℕ) :=
      (fun j => if j = a then t.2.1 else if j.1 < a.1 then t.1.1 j else t.1.2 j,
       fun j => if j = a then t.2.2 else if j.1 < a.1 then t.1.2 j else t.1.1 j)
    have hbij :
        (∑ uv ∈ boxIdx B.side ×ˢ boxIdx B.side,
          p.boxDiffSq B.corner (mid uv.1 uv.2 a.1) (mid uv.1 uv.2 (a.1 + 1))) =
        ∑ t ∈ Target, p.boxDiffSq B.corner (Function.update t.1.2 a t.2.1)
          (Function.update t.1.2 a t.2.2) := by
      refine Finset.sum_bij' (fun uv _ => Φ uv) (fun t _ => Ψ t) ?_ ?_ ?_ ?_ ?_
      · intro ⟨u, v⟩ huv
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
        rw [Exclusion.mem_boxIdx] at hu hv
        refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩,
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hu a), Finset.mem_range.mpr (hv a)⟩⟩
        · rw [Exclusion.mem_boxIdx]; intro j
          by_cases hj : j = a
          · subst hj; simp [Φ, side']
          · simp only [Φ, side', Function.update_of_ne hj, hj, ite_false]
            split_ifs <;> [exact hu j; exact hv j]
        · rw [Exclusion.mem_boxIdx]; intro j
          by_cases hj : j = a
          · subst hj; simp [Φ, side']
          · simp only [Φ, side', Function.update_of_ne hj, hj, ite_false]
            split_ifs <;> [exact hv j; exact hu j]
      · intro ⟨⟨f₀, z₀⟩, ⟨p₀, q₀⟩⟩ ht
        obtain ⟨hfz, hpq⟩ := Finset.mem_product.mp ht
        obtain ⟨hf₀, hz₀⟩ := Finset.mem_product.mp hfz
        obtain ⟨hp₀, hq₀⟩ := Finset.mem_product.mp hpq
        rw [Exclusion.mem_boxIdx] at hf₀ hz₀
        rw [Finset.mem_range] at hp₀ hq₀
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · rw [Exclusion.mem_boxIdx]; intro j
          by_cases hj : j = a
          · subst hj; simpa [Ψ] using hp₀
          · simp only [Ψ, hj, ite_false]
            split_ifs
            · simpa [side', hj] using hf₀ j
            · simpa [side', hj] using hz₀ j
        · rw [Exclusion.mem_boxIdx]; intro j
          by_cases hj : j = a
          · subst hj; simpa [Ψ] using hq₀
          · simp only [Ψ, hj, ite_false]
            split_ifs
            · simpa [side', hj] using hz₀ j
            · simpa [side', hj] using hf₀ j
      · intro ⟨u, v⟩ _
        refine Prod.ext ?_ ?_
        · funext j
          by_cases hj : j = a
          · subst hj; simp [Φ, Ψ]
          · simp only [Φ, Ψ, hj, ite_false]; split_ifs <;> rfl
        · funext j
          by_cases hj : j = a
          · subst hj; simp [Φ, Ψ]
          · simp only [Φ, Ψ, hj, ite_false]; split_ifs <;> rfl
      · intro ⟨⟨f₀, z₀⟩, ⟨p₀, q₀⟩⟩ ht
        obtain ⟨hfz, _⟩ := Finset.mem_product.mp ht
        obtain ⟨hf₀, hz₀⟩ := Finset.mem_product.mp hfz
        rw [Exclusion.mem_boxIdx] at hf₀ hz₀
        have hf0a : f₀ a = 0 := by have := hf₀ a; simpa [side'] using this
        have hz0a : z₀ a = 0 := by have := hz₀ a; simpa [side'] using this
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (by simp [Φ, Ψ]) (by simp [Φ, Ψ]))
        · funext j
          by_cases hj : j = a
          · subst hj; simp [Φ, hf0a]
          · simp only [Φ, Ψ, hj, ite_false]; split_ifs <;> rfl
        · funext j
          by_cases hj : j = a
          · subst hj; simp [Φ, hz0a]
          · simp only [Φ, Ψ, hj, ite_false]; split_ifs <;> rfl
      · intro ⟨u, v⟩ _
        have he1 : mid u v a.1 = Function.update (Φ (u, v)).1.2 a (u a) := by
          funext j
          by_cases hj : j = a
          · subst hj; simp [mid]
          · simp only [mid, Φ, Function.update_of_ne hj, hj, ite_false]
        have he2 : mid u v (a.1 + 1) = Function.update (Φ (u, v)).1.2 a (v a) := by
          funext j
          by_cases hj : j = a
          · subst hj; simp [mid]
          · have hne_val : j.1 ≠ a.1 := fun h => hj (Fin.ext h)
            have hiff : (j.1 < a.1 + 1) ↔ (j.1 < a.1) := by omega
            simp only [mid, Φ, Function.update_of_ne hj, hj, ite_false, hiff]
        rw [he1, he2]
    rw [hbij]
    dsimp only [Target]
    rw [Finset.sum_product, Finset.sum_product]
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_product]
  change (∑ u ∈ boxIdx B.side, ∑ v ∈ boxIdx B.side,
    p.boxDiffSq B.corner (mid u v a.1) (mid u v (a.1 + 1))) ≤ _
  rw [hrew_2d]
  let h : ℕ := max 1 (S / 2)
  have hh_pos : 1 ≤ h := le_max_left 1 _
  let ℓ := B.side a
  let M := ℓ / h + 1
  have h1d_z : ∀ z ∈ boxIdx side',
      (∑ p₀ ∈ Finset.range ℓ, ∑ q₀ ∈ Finset.range ℓ,
        p.boxDiffSq B.corner (Function.update z a p₀) (Function.update z a q₀)) ≤
      2 * (M : ℝ) ^ 2 * (ℓ : ℝ) *
        (∑ w ∈ Finset.range (ℓ - h),
          p.boxDiffSq B.corner (Function.update z a w) (Function.update z a (w + h))) +
      2 * (M : ℝ) ^ 2 *
        ∑ r ∈ Finset.Ico 1 h, ∑ w ∈ Finset.range (ℓ - r),
          p.boxDiffSq B.corner (Function.update z a w) (Function.update z a (w + r)) := by
    intro z _
    have h1d := sum_norm_sub_sq_1d_le (κ := Orb d L × Fin 2) (ℓ := ℓ) hh_pos
      (fun p₀ ks => p.F (boxPt B.corner (Function.update z a p₀), ks.2) ks.1)
    have hD_eq : ∀ p₀ q₀ : ℕ,
        (∑ ks : Orb d L × Fin 2,
          ‖p.F (boxPt B.corner (Function.update z a q₀), ks.2) ks.1 -
            p.F (boxPt B.corner (Function.update z a p₀), ks.2) ks.1‖ ^ 2) =
        p.boxDiffSq B.corner (Function.update z a p₀) (Function.update z a q₀) :=
      fun _ _ => Fintype.sum_prod_type _
    dsimp only at h1d
    simp_rw [hD_eq] at h1d
    exact h1d
  have hreassemble : ∀ d₀ : ℕ,
      (∑ z ∈ boxIdx side', ∑ w ∈ Finset.range (ℓ - d₀),
        p.boxDiffSq B.corner (Function.update z a w) (Function.update z a (w + d₀))) =
      p.boxShiftEnergy B a d₀ := by
    intro d₀
    rw [← Finset.sum_product']
    refine Finset.sum_bij'
      (fun zw _ => Function.update zw.1 a zw.2)
      (fun u _ => (Function.update u a 0, u a))
      ?_ ?_ ?_ ?_ ?_
    · intro ⟨z, w⟩ hzw
      obtain ⟨hz, hw⟩ := Finset.mem_product.mp hzw
      rw [Exclusion.mem_boxIdx] at hz
      rw [Finset.mem_range] at hw
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [Exclusion.mem_boxIdx]; intro j
        by_cases hj : j = a
        · subst hj; simp only [Function.update_self]; dsimp [ℓ] at hw; omega
        · simpa [side', hj] using hz j
      · simp only [Function.update_self]; dsimp [ℓ] at hw; omega
    · intro u hu
      obtain ⟨huB, hud⟩ := Finset.mem_filter.mp hu
      rw [Exclusion.mem_boxIdx] at huB
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_range.mpr (by dsimp [ℓ]; omega)⟩
      rw [Exclusion.mem_boxIdx]; intro j
      by_cases hj : j = a
      · subst hj; simp [side']
      · simpa [side', hj] using huB j
    · intro ⟨z, w⟩ hzw
      obtain ⟨hz, _⟩ := Finset.mem_product.mp hzw
      rw [Exclusion.mem_boxIdx] at hz
      have hza : z a = 0 := by have := hz a; simpa [side'] using this
      refine Prod.ext ?_ (by simp)
      funext j
      by_cases hj : j = a
      · subst hj; simp [hza]
      · simp [hj]
    · intro u _
      funext j
      by_cases hj : j = a
      · subst hj; simp
      · simp [hj]
    · intro ⟨z, w⟩ _; simp [Function.update_idem]
  have hsum_z := Finset.sum_le_sum h1d_z
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hreassemble h, Finset.sum_comm (s := boxIdx side') (t := Finset.Ico 1 h)] at hsum_z
  simp_rw [hreassemble] at hsum_z
  let avgE := (1 / (S : ℝ)) * ∑ t ∈ Finset.Ico S (2 * S), p.boxShiftEnergy B a t
  have havgE_nonneg : 0 ≤ avgE :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => p.boxShiftEnergy_nonneg B _ _)
  have havgE_rew : 16 / (S : ℝ) * (∑ t ∈ Finset.Ico S (2 * S), p.boxShiftEnergy B a t) =
      16 * avgE := by
    dsimp only [avgE]; ring
  have hEh : p.boxShiftEnergy B a h ≤ 16 * avgE :=
    havgE_rew ▸ p.boxShiftEnergy_small_le B hS_pos h8S_b (hB a).1 hh_pos le_rfl
  have hEr_sum : (∑ r ∈ Finset.Ico 1 h, p.boxShiftEnergy B a r) ≤ (ℓ : ℝ) * (16 * avgE) := by
    calc (∑ r ∈ Finset.Ico 1 h, p.boxShiftEnergy B a r)
        ≤ ∑ _r ∈ Finset.Ico 1 h, 16 * avgE :=
          Finset.sum_le_sum fun r hr => by
            obtain ⟨hr1, hr2⟩ := Finset.mem_Ico.mp hr
            exact havgE_rew ▸ p.boxShiftEnergy_small_le B hS_pos h8S_b (hB a).1 hr1 hr2.le
      _ = ((Finset.Ico 1 h).card : ℝ) * (16 * avgE) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (ℓ : ℝ) * (16 * avgE) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hh_le_ℓ : h ≤ ℓ := by
            have hb_le : 8 * S ≤ ℓ := h8S_b.trans (hB a).1
            dsimp only [h]; omega
          rw [Nat.card_Ico]
          exact_mod_cast (by omega : h - 1 ≤ ℓ)
  have hM_le : (M : ℝ) ≤ 7 * (b : ℝ) / (S : ℝ) := by
    have hS_3h : S ≤ 3 * h := by dsimp [h]; omega
    have hℓ_2b : ℓ ≤ 2 * b := (hB a).2.1
    have hmul_h : (ℓ / h) * h ≤ 2 * b := (Nat.div_mul_le_self ℓ h).trans hℓ_2b
    have hMS : M * S ≤ 7 * b := by
      dsimp only [M]
      calc (ℓ / h + 1) * S ≤ (ℓ / h + 1) * (3 * h) := Nat.mul_le_mul_left _ hS_3h
        _ = 3 * ((ℓ / h) * h) + 3 * h := by ring
        _ ≤ 3 * (2 * b) + b := by
            have h3h_b : 3 * h ≤ b := by dsimp [h]; omega
            omega
        _ = 7 * b := by ring
    have hS_posR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS_pos
    rw [le_div_iff₀ hS_posR]
    exact_mod_cast hMS
  have hM_sq : (M : ℝ) ^ 2 ≤ 49 * ((b : ℝ) ^ 2 / (S : ℝ) ^ 2) := by
    have h1 := pow_le_pow_left₀ (by positivity) hM_le 2
    calc (M : ℝ) ^ 2 ≤ (7 * (b : ℝ) / (S : ℝ)) ^ 2 := h1
      _ = 49 * ((b : ℝ) ^ 2 / (S : ℝ) ^ 2) := by ring
  have hcard_prodR : ((boxIdx side').card : ℝ) * (ℓ : ℝ) = (B.sites.card : ℝ) := by
    exact_mod_cast hcard_side'
  have hcomb_1d :
      (∑ z ∈ boxIdx side', ∑ p₀ ∈ Finset.range ℓ, ∑ q₀ ∈ Finset.range ℓ,
        p.boxDiffSq B.corner (Function.update z a p₀) (Function.update z a q₀)) ≤
      64 * (M : ℝ) ^ 2 * (ℓ : ℝ) * avgE := by
    have h1 : 2 * (M : ℝ) ^ 2 * (ℓ : ℝ) * p.boxShiftEnergy B a h ≤
        32 * (M : ℝ) ^ 2 * (ℓ : ℝ) * avgE := by
      have := mul_le_mul_of_nonneg_left hEh
        (by positivity : (0 : ℝ) ≤ 2 * (M : ℝ) ^ 2 * (ℓ : ℝ))
      linarith
    have h2 : 2 * (M : ℝ) ^ 2 * (∑ r ∈ Finset.Ico 1 h, p.boxShiftEnergy B a r) ≤
        32 * (M : ℝ) ^ 2 * (ℓ : ℝ) * avgE := by
      have := mul_le_mul_of_nonneg_left hEr_sum (by positivity : (0 : ℝ) ≤ 2 * (M : ℝ) ^ 2)
      linarith
    linarith [hsum_z, h1, h2]
  calc ((boxIdx side').card : ℝ) *
        ∑ z ∈ boxIdx side', ∑ p₀ ∈ Finset.range ℓ, ∑ q₀ ∈ Finset.range ℓ,
          p.boxDiffSq B.corner (Function.update z a p₀) (Function.update z a q₀)
      ≤ ((boxIdx side').card : ℝ) * (64 * (M : ℝ) ^ 2 * (ℓ : ℝ) * avgE) :=
        mul_le_mul_of_nonneg_left hcomb_1d (Nat.cast_nonneg _)
    _ = 64 * (((boxIdx side').card : ℝ) * (ℓ : ℝ)) * (M : ℝ) ^ 2 * avgE := by ring
    _ = 64 * (B.sites.card : ℝ) * (M : ℝ) ^ 2 * avgE := by rw [hcard_prodR]
    _ ≤ 64 * (B.sites.card : ℝ) * (49 * ((b : ℝ) ^ 2 / (S : ℝ) ^ 2)) * avgE := by
        have hm := mul_le_mul_of_nonneg_left hM_sq
          (by positivity : (0 : ℝ) ≤ 64 * (B.sites.card : ℝ))
        exact mul_le_mul_of_nonneg_right hm havgE_nonneg
    _ = 3136 * ((B.sites.card : ℝ) * ((b : ℝ) ^ 2 / (S : ℝ) ^ 2) * avgE) := by ring
    _ ≤ 3500 * ((B.sites.card : ℝ) * ((b : ℝ) ^ 2 / (S : ℝ) ^ 2) * avgE) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 3500 * (B.sites.card : ℝ) * ((b : ℝ) ^ 2 / (S : ℝ) ^ 2) * avgE := by ring

/-- **Lemma 15.2(b)** (`\label{g:lem:shifts}(b)`): for any rectangular box `B` on the torus with
sides in `[b, 2 b]` (`b ≤ B.side j ≤ 2 * b` and `B.side j ≤ L`) and `4 * W.stop ≤ b`,
the trace of `Γ` on `B` satisfies
`p.localTrace B.sites ≤ 4 + C * (b : ℝ) ^ 2 / R ^ 2 * p.q W R B.sites`
(proved with `1 + 7000 * d² * (b² / R²) * q_B ≤ 4 + 7000 * d² * (b² / R²) * q_B`). -/
theorem localTrace_box_le (p : Pair d L) (W : Window) {R : ℝ} (hR : 0 < R)
    {b : ℕ} (hb_stop : 4 * W.stop ≤ b)
    (B : TorBox d.toNat L)
    (hB : ∀ j : Fin d.toNat, b ≤ B.side j ∧ B.side j ≤ 2 * b ∧ B.side j ≤ L) :
    p.localTrace B.sites ≤
      4 + (7000 * (d.toNat : ℝ) ^ 2) * (b : ℝ) ^ 2 / R ^ 2 * p.q W R B.sites := by
  have hW_pos : 1 ≤ W.stop := by
    unfold Window.stop
    exact Nat.mul_pos (Nat.one_le_pow W.n 2 (by norm_num)) W.first
  have hBL : ∀ j, B.side j ≤ L := fun j => (hB j).2.2
  have hinj := Exclusion.boxPt_injOn B.corner hBL
  have hcard_pos : 0 < B.sites.card := by
    rw [B.card_sites hBL]
    exact Finset.prod_pos fun j _ => by have := (hB j).1; omega
  have hcardR_pos : (0 : ℝ) < (B.sites.card : ℝ) := by exact_mod_cast hcard_pos
  -- Step 1: Select a dyadic scale block `i₀ < W.n` with block average ≤ p.q W R B.sites
  let blockQ (i : ℕ) : ℝ :=
    ∑ a : Fin d.toNat, 1 / ((2 : ℝ) ^ i * W.s) *
      ∑ t ∈ Finset.Ico (2 ^ i * W.s) (2 ^ (i + 1) * W.s),
        p.shifted B.sites R (fun _ _ => sq2) a t
  have hq_eq : p.q W R B.sites = 1 / (W.n : ℝ) * ∑ i ∈ Finset.range W.n, blockQ i := by
    unfold q HubbardFerro.scaleAvg blockQ
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hrng_ne : (Finset.range W.n).Nonempty := ⟨0, Finset.mem_range.mpr W.blocks⟩
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_mem_eq_inf' hrng_ne blockQ
  have hi₀_le : blockQ i₀ ≤ p.q W R B.sites := by
    have hn_pos : (0 : ℝ) < (W.n : ℝ) := by exact_mod_cast W.blocks
    have hsum_ge : blockQ i₀ * (W.n : ℝ) ≤ ∑ i ∈ Finset.range W.n, blockQ i := by
      calc blockQ i₀ * (W.n : ℝ)
          = ∑ _i ∈ Finset.range W.n, blockQ i₀ := by simp [mul_comm]
        _ ≤ ∑ i ∈ Finset.range W.n, blockQ i :=
            Finset.sum_le_sum fun i hi => hi₀_min ▸ Finset.inf'_le blockQ hi
    rw [hq_eq, one_div_mul_eq_div, le_div_iff₀ hn_pos]
    exact hsum_ge
  let S : ℕ := 2 ^ i₀ * W.s
  have hS_pos : 1 ≤ S := Nat.mul_pos (Nat.one_le_pow i₀ 2 (by norm_num)) W.first
  have h2S_stop : 2 * S ≤ W.stop := by
    have hi₀_lt : i₀ + 1 ≤ W.n := Finset.mem_range.mp hi₀_mem
    unfold Window.stop
    calc 2 * S = 2 ^ (i₀ + 1) * W.s := by dsimp [S]; ring
      _ ≤ 2 ^ W.n * W.s := Nat.mul_le_mul_right W.s (Nat.pow_le_pow_right (by norm_num) hi₀_lt)
  have h8S_b : 8 * S ≤ b := by omega
  -- Step 2: Compare `boxShiftEnergy` on `[S, 2S)` with `p.shifted`
  have hE_le_shifted : ∀ (a : Fin d.toNat) {t : ℕ}, t ∈ Finset.Ico S (2 * S) →
      p.boxShiftEnergy B a t ≤
        4 * (S : ℝ) ^ 2 / R ^ 2 * p.shifted B.sites R (fun _ _ => sq2) a t := by
    intro a t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_Ico.mp ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (hS_pos.trans ht1)
    have hcoef : 1 ≤ 4 * (S : ℝ) ^ 2 / R ^ 2 * (R / (t : ℝ)) ^ 2 := by
      have ht_le : (t : ℝ) ≤ 2 * (S : ℝ) := by exact_mod_cast ht2.le
      have hsq : (t : ℝ) ^ 2 ≤ 4 * (S : ℝ) ^ 2 := by nlinarith
      have hrew : 4 * (S : ℝ) ^ 2 / R ^ 2 * (R / (t : ℝ)) ^ 2 =
          4 * (S : ℝ) ^ 2 / (t : ℝ) ^ 2 := by
        field_simp [hR.ne', ht_pos.ne']
      rw [hrew, one_le_div (sq_pos_of_pos ht_pos)]
      exact hsq
    unfold shifted
    rw [← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hcoef
      (Finset.sum_nonneg fun x _ => by
        dsimp only; split_ifs <;> [exact Finset.sum_nonneg fun _ _ => sq2_nonneg _; exact le_rfl]))
    rw [one_mul]
    let validU := (boxIdx B.side).filter fun u => u a + t < B.side a
    have hinj_valid : Set.InjOn (boxPt B.corner) (validU : Set (Fin d.toNat → ℕ)) :=
      hinj.mono (Finset.filter_subset _ _)
    calc p.boxShiftEnergy B a t
        = ∑ x ∈ validU.image (boxPt B.corner),
            (let y := x + Pi.single a (t : ZMod L)
             if y ∈ B.sites then ∑ k : Orb d L, sq2 (p.deltaColumn x y k) else 0) := by
          rw [Finset.sum_image hinj_valid]
          refine Finset.sum_congr rfl fun u hu => ?_
          obtain ⟨hu_box, hut⟩ := Finset.mem_filter.mp hu
          have hu'_box : Function.update u a (u a + t) ∈ boxIdx B.side := by
            rw [Exclusion.mem_boxIdx] at hu_box ⊢
            intro j
            by_cases hj : j = a
            · subst hj; simpa using hut
            · simpa [hj] using hu_box j
          have hpt_add : boxPt B.corner (Function.update u a (u a + t)) =
              boxPt B.corner u + Pi.single a (t : ZMod L) := by
            funext j
            by_cases hj : j = a
            · subst hj; simp [boxPt, add_assoc]
            · simp [boxPt, hj]
          have hy_mem : boxPt B.corner u + Pi.single a (t : ZMod L) ∈ B.sites := by
            rw [← hpt_add]
            exact Finset.mem_image_of_mem _ hu'_box
          dsimp only
          rw [ite_eq_left hy_mem, ← hpt_add]
          rfl
      _ ≤ ∑ x ∈ B.sites,
            (let y := x + Pi.single a (t : ZMod L)
             if y ∈ B.sites then ∑ k : Orb d L, sq2 (p.deltaColumn x y k) else 0) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => by
            dsimp only; split_ifs <;> [exact Finset.sum_nonneg fun _ _ => sq2_nonneg _; exact le_rfl]
          exact Finset.image_subset_image (Finset.filter_subset _ _)
  -- Step 3: Coordinate-by-coordinate telescoping across `boxIdx B.side`
  have hbox_sum :
      (∑ z ∈ B.sites, ∑ z' ∈ B.sites, ∑ k : Orb d L, sq2 (p.deltaColumn z z' k)) ≤
        (14000 * (d.toNat : ℝ) ^ 2) * (B.sites.card : ℝ) *
          ((b : ℝ) ^ 2 / R ^ 2 * p.q W R B.sites) := by
    have hsum_eq :
        (∑ z ∈ B.sites, ∑ z' ∈ B.sites, ∑ k : Orb d L, sq2 (p.deltaColumn z z' k)) =
        ∑ u ∈ boxIdx B.side, ∑ v ∈ boxIdx B.side, p.boxDiffSq B.corner u v := by
      unfold TorBox.sites
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_image hinj
    rw [hsum_eq]
    let mid (u v : Fin d.toNat → ℕ) (m : ℕ) : Fin d.toNat → ℕ :=
      fun j => if j.1 < m then v j else u j
    have htele_uv : ∀ (u v : Fin d.toNat → ℕ),
        p.boxDiffSq B.corner u v ≤ (d.toNat : ℝ) *
          ∑ a : Fin d.toNat, p.boxDiffSq B.corner (mid u v a.1) (mid u v (a.1 + 1)) := by
      intro u v
      have hmid0 : mid u v 0 = u := by funext j; simp [mid]
      have hmidd : mid u v d.toNat = v := by funext j; simp [mid, j.2]
      have hpt_ks : ∀ (k : Orb d L) (s : Fin 2),
          ‖p.F (boxPt B.corner v, s) k - p.F (boxPt B.corner u, s) k‖ ^ 2 ≤
            (d.toNat : ℝ) * ∑ a : Fin d.toNat,
              ‖p.F (boxPt B.corner (mid u v (a.1 + 1)), s) k -
                p.F (boxPt B.corner (mid u v a.1), s) k‖ ^ 2 := by
        intro k s
        have hsum_m : ∀ m : ℕ,
            ∑ c ∈ Finset.range m,
              (p.F (boxPt B.corner (mid u v (c + 1)), s) k -
                p.F (boxPt B.corner (mid u v c), s) k) =
              p.F (boxPt B.corner (mid u v m), s) k -
                p.F (boxPt B.corner (mid u v 0), s) k := by
          intro m
          induction m with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, ih]; ring
        have hgv : p.F (boxPt B.corner v, s) k - p.F (boxPt B.corner u, s) k =
            ∑ a : Fin d.toNat,
              (p.F (boxPt B.corner (mid u v (a.1 + 1)), s) k -
                p.F (boxPt B.corner (mid u v a.1), s) k) := by
          calc p.F (boxPt B.corner v, s) k - p.F (boxPt B.corner u, s) k
              = p.F (boxPt B.corner (mid u v d.toNat), s) k -
                  p.F (boxPt B.corner (mid u v 0), s) k := by rw [hmidd, hmid0]
            _ = ∑ c ∈ Finset.range d.toNat,
                  (p.F (boxPt B.corner (mid u v (c + 1)), s) k -
                    p.F (boxPt B.corner (mid u v c), s) k) := (hsum_m d.toNat).symm
            _ = ∑ a : Fin d.toNat,
                  (p.F (boxPt B.corner (mid u v (a.1 + 1)), s) k -
                    p.F (boxPt B.corner (mid u v a.1), s) k) :=
                (Fin.sum_univ_eq_sum_range
                  (fun c => p.F (boxPt B.corner (mid u v (c + 1)), s) k -
                    p.F (boxPt B.corner (mid u v c), s) k) d.toNat).symm
        rw [hgv]
        simpa using norm_sum_sq_le_card_mul (Finset.univ : Finset (Fin d.toNat))
          (fun a => p.F (boxPt B.corner (mid u v (a.1 + 1)), s) k -
            p.F (boxPt B.corner (mid u v a.1), s) k)
      calc p.boxDiffSq B.corner u v
          = ∑ k : Orb d L, ∑ s : Fin 2,
              ‖p.F (boxPt B.corner v, s) k - p.F (boxPt B.corner u, s) k‖ ^ 2 := rfl
        _ ≤ ∑ k : Orb d L, ∑ s : Fin 2,
              (d.toNat : ℝ) * ∑ a : Fin d.toNat,
                ‖p.F (boxPt B.corner (mid u v (a.1 + 1)), s) k -
                  p.F (boxPt B.corner (mid u v a.1), s) k‖ ^ 2 :=
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun s _ => hpt_ks k s
        _ = (d.toNat : ℝ) * ∑ a : Fin d.toNat,
              p.boxDiffSq B.corner (mid u v a.1) (mid u v (a.1 + 1)) := by
            simp_rw [← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            calc (∑ s : Fin 2, ∑ k : Orb d L, ∑ a : Fin d.toNat,
                    ‖p.F (boxPt B.corner (mid u v (a.1 + 1)), s) k -
                      p.F (boxPt B.corner (mid u v a.1), s) k‖ ^ 2)
                = ∑ s : Fin 2, ∑ a : Fin d.toNat, ∑ k : Orb d L,
                    ‖p.F (boxPt B.corner (mid u v (a.1 + 1)), s) k -
                      p.F (boxPt B.corner (mid u v a.1), s) k‖ ^ 2 :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ a : Fin d.toNat, ∑ s : Fin 2, ∑ k : Orb d L,
                    ‖p.F (boxPt B.corner (mid u v (a.1 + 1)), s) k -
                      p.F (boxPt B.corner (mid u v a.1), s) k‖ ^ 2 := Finset.sum_comm
              _ = ∑ a : Fin d.toNat, p.boxDiffSq B.corner (mid u v a.1) (mid u v (a.1 + 1)) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hsum_uv := Finset.sum_le_sum (s := boxIdx B.side) fun u _ =>
      Finset.sum_le_sum (s := boxIdx B.side) fun v _ => htele_uv u v
    simp_rw [← Finset.mul_sum] at hsum_uv
    have hswap_a :
        (∑ u ∈ boxIdx B.side, ∑ v ∈ boxIdx B.side, ∑ a : Fin d.toNat,
          p.boxDiffSq B.corner (mid u v a.1) (mid u v (a.1 + 1))) =
        ∑ a : Fin d.toNat, ∑ u ∈ boxIdx B.side, ∑ v ∈ boxIdx B.side,
          p.boxDiffSq B.corner (mid u v a.1) (mid u v (a.1 + 1)) := by
      rw [Finset.sum_comm]
      calc (∑ v ∈ boxIdx B.side, ∑ u ∈ boxIdx B.side, ∑ a : Fin d.toNat,
              p.boxDiffSq B.corner (mid u v a.1) (mid u v (a.1 + 1)))
          = ∑ v ∈ boxIdx B.side, ∑ a : Fin d.toNat, ∑ u ∈ boxIdx B.side,
              p.boxDiffSq B.corner (mid u v a.1) (mid u v (a.1 + 1)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a : Fin d.toNat, ∑ v ∈ boxIdx B.side, ∑ u ∈ boxIdx B.side,
              p.boxDiffSq B.corner (mid u v a.1) (mid u v (a.1 + 1)) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap_a] at hsum_uv
    have hsum_coord := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d.toNat)))
      fun a _ => p.boxDiffSq_coord_sum_le B hS_pos h8S_b hB a
    rw [← Finset.mul_sum] at hsum_coord
    have havg_to_block :
        (∑ a : Fin d.toNat, (1 / (S : ℝ)) * ∑ t ∈ Finset.Ico S (2 * S), p.boxShiftEnergy B a t) ≤
          4 * ((S : ℝ) ^ 2 / R ^ 2) * p.q W R B.sites := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hi₀_le (by positivity))
      dsimp only [blockQ]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have h2S_eq : 2 ^ (i₀ + 1) * W.s = 2 * S := by dsimp [S]; ring
      have hSR_eq : (2 : ℝ) ^ i₀ * (W.s : ℝ) = (S : ℝ) := by dsimp [S]; push_cast; rfl
      rw [h2S_eq, hSR_eq]
      have ht_sum := Finset.sum_le_sum (s := Finset.Ico S (2 * S))
        fun t ht => hE_le_shifted a ht
      rw [← Finset.mul_sum] at ht_sum
      have hmul := mul_le_mul_of_nonneg_left ht_sum (by positivity : (0 : ℝ) ≤ 1 / (S : ℝ))
      linarith [hmul, show (1 / (S : ℝ)) * (4 * (S : ℝ) ^ 2 / R ^ 2 *
          ∑ t ∈ Finset.Ico S (2 * S), p.shifted B.sites R (fun _ _ => sq2) a t) =
        4 * ((S : ℝ) ^ 2 / R ^ 2) *
          (1 / (S : ℝ) * ∑ t ∈ Finset.Ico S (2 * S), p.shifted B.sites R (fun _ _ => sq2) a t) by ring]
    have hS_ne : (S : ℝ) ≠ 0 := by exact_mod_cast (by omega : S ≠ 0)
    have hcomb_all :
        (d.toNat : ℝ) * (3500 * (B.sites.card : ℝ) * ((b : ℝ) ^ 2 / (S : ℝ) ^ 2) *
          (4 * ((S : ℝ) ^ 2 / R ^ 2) * p.q W R B.sites)) =
        (14000 * (d.toNat : ℝ)) * (B.sites.card : ℝ) *
          ((b : ℝ) ^ 2 / R ^ 2 * p.q W R B.sites) := by
      field_simp [hS_ne, hR.ne']
      ring
    have hd_ge1 : (1 : ℝ) ≤ (d.toNat : ℝ) := by
      have : 1 ≤ d.toNat := by cases d <;> decide
      exact_mod_cast this
    have h1 := hsum_uv.trans (mul_le_mul_of_nonneg_left
      (hsum_coord.trans (mul_le_mul_of_nonneg_left havg_to_block (by positivity)))
      (Nat.cast_nonneg _))
    rw [hcomb_all] at h1
    refine h1.trans ?_
    have hq_nn := p.q_nonneg W R B.sites
    have hfac : 0 ≤ (b : ℝ) ^ 2 / R ^ 2 * p.q W R B.sites := by positivity
    refine mul_le_mul_of_nonneg_right ?_ hfac
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
  -- Step 4: Combine variance identity and mean bound, then divide by `B.sites.card`
  have hvar := p.card_mul_localTrace_eq B.sites
  have hmean := p.sum_sq2_boxSum_le_card B.sites
  have hprod_le : (B.sites.card : ℝ) * p.localTrace B.sites ≤
      (B.sites.card : ℝ) *
        (1 + (7000 * (d.toNat : ℝ) ^ 2) * (b : ℝ) ^ 2 / R ^ 2 * p.q W R B.sites) := by
    have hrew_box : (14000 * (d.toNat : ℝ) ^ 2) * (B.sites.card : ℝ) *
        ((b : ℝ) ^ 2 / R ^ 2 * p.q W R B.sites) =
        2 * ((B.sites.card : ℝ) * ((7000 * (d.toNat : ℝ) ^ 2) * (b : ℝ) ^ 2 / R ^ 2 * p.q W R B.sites)) := by ring
    linarith [hvar, hmean, hbox_sum, hrew_box]
  have hle1 := le_of_mul_le_mul_left hprod_le hcardR_pos
  linarith

/-! ### Proof of Equation (15.1): matching one-body hole-removal energy bound in `I` -/

private lemma torusMaxDist_add_single_le (z : Sites d L) (a : Fin d.toNat) (t : ℕ) :
    torusMaxDist z (z + Pi.single a (t : ZMod L)) ≤ t := by
  rw [torusMaxDist_eq_sup_removal]
  refine Finset.sup_le fun j _ => ?_
  simp only [Pi.add_apply]
  by_cases hj : j = a
  · subst hj
    simp only [Pi.single_eq_same, sub_add_cancel_left, zmodNorm_neg]
    exact zmodNorm_natCast_le t
  · simp only [Pi.single_eq_of_ne hj, add_zero, sub_self, zmodNorm_zero]
    omega

omit [NeZero L] in
private lemma torusMaxDist_sub_single_le (z : Sites d L) (a : Fin d.toNat) (t : ℕ) :
    torusMaxDist z (z - Pi.single a (t : ZMod L)) ≤ t := by
  rw [torusMaxDist_eq_sup_removal]
  refine Finset.sup_le fun j _ => ?_
  simp only [Pi.sub_apply]
  by_cases hj : j = a
  · subst hj
    simp only [Pi.single_eq_same, sub_sub_cancel]
    exact zmodNorm_natCast_le t
  · simp only [Pi.single_eq_of_ne hj, sub_zero, sub_self, zmodNorm_zero]
    omega

private lemma shiftUpGradSq_thetaS_le (d : Dim) {L : ℕ} [NeZero L]
    (W : Window) {R : ℝ} (hR : 0 < R) (S I : Finset (Sites d L))
    {z : Sites d L} (hzI : z ∈ I) {B_max : ℝ}
    (hB_max : clamp01 (4 - scaledDist R S z) + (W.stop : ℝ) / R ≤ B_max) :
    shiftUpGradSq d W R I (thetaS d R S I) z ≤
      72 * (d.toNat : ℝ) * B_max ^ 4 := by
  have hB0 : 0 ≤ B_max := by
    have h1 := clamp01_nonneg (4 - scaledDist R S z)
    have h2 : (0 : ℝ) ≤ (W.stop : ℝ) / R := by positivity
    linarith
  have hterm : ∀ (a : Fin d.toNat) (t : ℕ), W.s ≤ t → t < W.stop →
      (R / (t : ℝ)) ^ 2 *
        ((if z + Pi.single a (t : ZMod L) ∈ I ∧
            thetaS d R S I z ≤ thetaS d R S I (z + Pi.single a (t : ZMod L)) then
            (thetaS d R S I (z + Pi.single a (t : ZMod L)) - thetaS d R S I z) ^ 2 else 0) +
         (if z - Pi.single a (t : ZMod L) ∈ I ∧
            thetaS d R S I z ≤ thetaS d R S I (z - Pi.single a (t : ZMod L)) then
            (thetaS d R S I (z - Pi.single a (t : ZMod L)) - thetaS d R S I z) ^ 2 else 0)) ≤
      72 * B_max ^ 4 := by
    intro a t hts ht_stop
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (W.first.trans hts)
    have hsingle : ∀ y : Sites d L, torusMaxDist z y ≤ t →
        (if y ∈ I ∧ thetaS d R S I z ≤ thetaS d R S I y then
          (thetaS d R S I y - thetaS d R S I z) ^ 2 else 0) ≤
        36 * B_max ^ 4 * ((t : ℝ) / R) ^ 2 := by
      intro y hdist
      by_cases hcond : y ∈ I ∧ thetaS d R S I z ≤ thetaS d R S I y
      · rw [ite_eq_left hcond]
        have hth_z : thetaS d R S I z = cutoffProfile (scaledDist R S z) := ite_eq_left hzI
        have hth_y : thetaS d R S I y = cutoffProfile (scaledDist R S y) := ite_eq_left hcond.1
        rw [hth_z, hth_y]
        have hv_diff : |scaledDist R S z - scaledDist R S y| ≤ (t : ℝ) / R := by
          refine (abs_scaledDist_sub_le hR S z y).trans ?_
          exact div_le_div_of_nonneg_right (by exact_mod_cast hdist) hR.le
        have hprof := abs_cutoffProfile_sub_le_of_dist hv_diff
        have hmin_le : min 1 (clamp01 (4 - scaledDist R S z) + (t : ℝ) / R) ≤ B_max := by
          refine (min_le_right _ _).trans ?_
          have ht_le : (t : ℝ) / R ≤ (W.stop : ℝ) / R :=
            div_le_div_of_nonneg_right (by exact_mod_cast ht_stop.le) hR.le
          linarith
        have h3pi : 3 * Real.pi / 2 ≤ 6 := by linarith [Real.pi_lt_four]
        have habs_le : |cutoffProfile (scaledDist R S y) - cutoffProfile (scaledDist R S z)| ≤
            6 * B_max ^ 2 * ((t : ℝ) / R) := by
          rw [abs_sub_comm]
          refine hprof.trans ?_
          have hmin_nn : 0 ≤ min 1 (clamp01 (4 - scaledDist R S z) + (t : ℝ) / R) :=
            le_min zero_le_one
              (add_nonneg (clamp01_nonneg _) (div_nonneg (Nat.cast_nonneg t) hR.le))
          have hsq : (min 1 (clamp01 (4 - scaledDist R S z) + (t : ℝ) / R)) ^ 2 ≤ B_max ^ 2 :=
            pow_le_pow_left₀ hmin_nn hmin_le 2
          calc (3 * Real.pi / 2) *
                (min 1 (clamp01 (4 - scaledDist R S z) + (t : ℝ) / R)) ^ 2 *
                |scaledDist R S z - scaledDist R S y|
              ≤ (6 * B_max ^ 2) * ((t : ℝ) / R) := by
                refine mul_le_mul ?_ hv_diff (abs_nonneg _) (by positivity)
                exact mul_le_mul h3pi hsq (sq_nonneg _) (by positivity)
            _ = 6 * B_max ^ 2 * ((t : ℝ) / R) := by ring
        have hsq_le := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
        rw [sq_abs] at hsq_le
        calc (cutoffProfile (scaledDist R S y) - cutoffProfile (scaledDist R S z)) ^ 2
            ≤ (6 * B_max ^ 2 * ((t : ℝ) / R)) ^ 2 := hsq_le
          _ = 36 * B_max ^ 4 * ((t : ℝ) / R) ^ 2 := by ring
      · rw [ite_eq_right hcond]; positivity
    have hd_plus : torusMaxDist z (z + Pi.single a (t : ZMod L)) ≤ t :=
      torusMaxDist_add_single_le z a t
    have hd_minus : torusMaxDist z (z - Pi.single a (t : ZMod L)) ≤ t :=
      torusMaxDist_sub_single_le z a t
    have hsum2 := add_le_add (hsingle _ hd_plus) (hsingle _ hd_minus)
    have hmul := mul_le_mul_of_nonneg_left hsum2 (sq_nonneg (R / (t : ℝ)))
    have hcancel : (R / (t : ℝ)) ^ 2 * (36 * B_max ^ 4 * ((t : ℝ) / R) ^ 2 +
        36 * B_max ^ 4 * ((t : ℝ) / R) ^ 2) = 72 * B_max ^ 4 := by
      field_simp [hR.ne', ht_pos.ne']
      ring
    linarith
  unfold shiftUpGradSq
  have ha_le : ∀ a : Fin d.toNat,
      HubbardFerro.scaleAvg W.n W.s (fun t =>
        (R / (t : ℝ)) ^ 2 *
          ((if z + Pi.single a (t : ZMod L) ∈ I ∧
              thetaS d R S I z ≤ thetaS d R S I (z + Pi.single a (t : ZMod L)) then
              (thetaS d R S I (z + Pi.single a (t : ZMod L)) - thetaS d R S I z) ^ 2 else 0) +
           (if z - Pi.single a (t : ZMod L) ∈ I ∧
              thetaS d R S I z ≤ thetaS d R S I (z - Pi.single a (t : ZMod L)) then
              (thetaS d R S I (z - Pi.single a (t : ZMod L)) - thetaS d R S I z) ^ 2 else 0))) ≤
      72 * B_max ^ 4 := by
    intro a
    rw [← ferroScaleAvg_const W.blocks W.first (72 * B_max ^ 4)]
    exact HubbardTexture.scaleAvg_mono W.n W.s (hterm a)
  calc (∑ a : Fin d.toNat, _)
      ≤ ∑ _a : Fin d.toNat, 72 * B_max ^ 4 := Finset.sum_le_sum fun a _ => ha_le a
    _ = 72 * (d.toNat : ℝ) * B_max ^ 4 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Explicit Whitney exponent `p_exp(d, α, κ_max)` depending only on `d`, `α`, and `κ_max`. -/
def oneBodyWhitneyExp (d : Dim) (α κ_max : ℝ) : ℕ :=
  4 + ⌈(12000 * (d.toNat : ℝ) + 64 * max 0 κ_max) * (7000 * (d.toNat : ℝ) ^ 2) / (α / 128)⌉₊

/-- Explicit constant `C(d, α, κ_max)` multiplying `vol d R (lostSites d R S I)` in Equation (15.1). -/
def oneBodyLostConst (d : Dim) (α κ_max : ℝ) : ℝ :=
  4 * (12000 * (d.toNat : ℝ) + 64 * max 0 κ_max) *
    (2 : ℝ) ^ ((oneBodyWhitneyExp d α κ_max + 1) * d.toNat)

/-- Explicit prefactor `C'(d, α, κ_max)` in `ε_R = C' * ((W.stop : ℝ) / R) ^ 2` for Equation (15.1). -/
def oneBodyRemConst (d : Dim) (α κ_max : ℝ) : ℝ :=
  let p_exp := oneBodyWhitneyExp d α κ_max
  let A_p : ℝ := 16 * (2 : ℝ) ^ p_exp
  let C_br : ℝ := 12000 * (d.toNat : ℝ) + 64 * max 0 κ_max
  C_br * (2 * A_p) ^ 4 *
    (4 * (2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) * (5 * A_p) +
      64 * (7000 * (d.toNat : ℝ) ^ 2))

/-- Exact invariance of `excess` on `I` when `S = ∅`. -/
lemma excess_cutoff_chiS_empty (p : Pair d L) (W : Window) (R μ : ℝ)
    (I : Finset (Sites d L)) :
    (p.cutoff (chiS d R ∅ I) (chiS_mem_Icc d R ∅ I)).excess W R μ I =
      p.excess W R μ I := by
  have hχ1 : ∀ x, chiS d R ∅ I x = 1 := by
    intro x
    unfold chiS thetaS
    split_ifs
    · simp [scaledDist, cutoffProfile_of_four_le]
    · simp
  let p' := p.cutoff (chiS d R ∅ I) (chiS_mem_Icc d R ∅ I)
  have hF_eq : p'.F = p.F := by
    ext i k
    rw [p.cutoff_F _ (chiS_mem_Icc d R ∅ I), hχ1 i.1, Complex.ofReal_one, one_mul]
  have hΓ_eq : p'.Γ = p.Γ := by unfold Γ; rw [hF_eq]
  have htr_eq : p'.localTrace I = p.localTrace I := by
    unfold localTrace; rw [hΓ_eq]
  have hqb_eq : p'.qbar W R I = p.qbar W R I := by
    unfold qbar shifted deltaColumn
    have hbf : p'.bondForm W = p.bondForm W := rfl
    rw [hbf, hF_eq]
  unfold excess
  have hΩ : p'.Ω = p.Ω := rfl
  rw [hqb_eq, htr_eq, hΩ]

private lemma excess_cutoff_stopped_le (p : Pair d L) (W : Window)
    {R μ κ_max : ℝ} (hR0 : 0 < R) (hμ : R ^ 2 * μ ≤ κ_max)
    {p_exp k₀ k_min : ℕ} (hp4 : 4 ≤ p_exp) (hk_le : k_min ≤ k₀)
    (hk_min_lo : 4 * W.stop ≤ 2 ^ k_min)
    (hk₀_lo : ((2 ^ k₀ : ℕ) : ℝ) ≤ (1 / 2 : ℝ) ^ p_exp * R)
    (hk₀_hi : (1 / 2 : ℝ) ^ p_exp * R < (2 ^ (k₀ + 1) : ℝ))
    (hp_small : (12000 * (d.toNat : ℝ) + 64 * max 0 κ_max) *
      (7000 * (d.toNat : ℝ) ^ 2) * ((1 / 2 : ℝ) ^ p_exp) ^ 2 ≤
        (W.α / 2) * (1 / 64 : ℝ))
    {S I : Finset (Sites d L)}
    {stopped : Finset (ℕ × TorBox d.toNat L)}
    (hst_disj : (stopped : Set (ℕ × TorBox d.toNat L)).PairwiseDisjoint fun q => q.2.sites)
    (hstopped : ∀ q ∈ stopped,
      q.1 ≤ k₀ - k_min ∧
      q.2.sites ⊆ lostSites d R S I ∧
      (∀ j, 2 ^ (k₀ - q.1) ≤ q.2.side j ∧ q.2.side j ≤ 2 ^ (k₀ - q.1 + 1) ∧ q.2.side j ≤ L) ∧
      ∀ x ∈ q.2.sites,
        (1 / 2 : ℝ) ^ (q.1 + 1) ≤ clamp01 (4 - scaledDist R S x) ∧
        clamp01 (4 - scaledDist R S x) ≤ 2 * (1 / 2 : ℝ) ^ q.1) :
    let ϑ := thetaS d R S I
    let C_br : ℝ := 12000 * (d.toNat : ℝ) + 64 * max 0 κ_max
    (∑ q ∈ stopped, ∑ z ∈ q.2.sites,
        (2 * shiftUpGradSq d W R I ϑ z + R ^ 2 * μ * Real.sin (ϑ z) ^ 2) * p.siteTrace z) ≤
      4 * C_br * (2 : ℝ) ^ ((p_exp + 1) * d.toNat) *
        (((lostSites d R S I).card : ℝ) / R ^ d.toNat) +
      (W.α / 2) * p.weightedQ W R I
        (fun x y => max (Real.sin (ϑ x) ^ 2) (Real.sin (ϑ y) ^ 2)) := by
  intro ϑ C_br
  let κ' := max 0 κ_max
  have hκ'0 : 0 ≤ κ' := le_max_left 0 κ_max
  have hμ' : R ^ 2 * μ ≤ κ' := hμ.trans (le_max_right 0 κ_max)
  have hC_br_pos : 0 < C_br := by
    have : 1 ≤ d.toNat := by cases d <;> decide
    dsimp [C_br]; positivity
  let br (z : Sites d L) : ℝ :=
    2 * shiftUpGradSq d W R I ϑ z + R ^ 2 * μ * Real.sin (ϑ z) ^ 2
  have hstopped_each : ∀ q ∈ stopped,
      (∑ z ∈ q.2.sites, br z * p.siteTrace z) ≤
        4 * C_br * ((1 / 2 : ℝ) ^ q.1) ^ 4 +
          (W.α / 2) * ((1 / 64 : ℝ) * ((1 / 2 : ℝ) ^ q.1) ^ 6) * p.q W R q.2.sites := by
    intro q hq
    obtain ⟨hq_le, hq_lost, hq_side, hq_clamp⟩ := hstopped q hq
    have hbr_le : ∀ z ∈ q.2.sites, br z ≤ C_br * ((1 / 2 : ℝ) ^ q.1) ^ 4 := by
      intro z hz
      have hzI : z ∈ I := (Finset.mem_filter.mp (hq_lost hz)).1
      have hc_hi : clamp01 (4 - scaledDist R S z) ≤ 2 * (1 / 2 : ℝ) ^ q.1 :=
        (hq_clamp z hz).2
      have hstop_m : (W.stop : ℝ) / R ≤ (1 / 2 : ℝ) ^ q.1 := by
        have hb_ge : 4 * W.stop ≤ 2 ^ (k₀ - q.1) :=
          hk_min_lo.trans (Nat.pow_le_pow_right (by norm_num) (by omega : k_min ≤ k₀ - q.1))
        have hbR : 4 * (W.stop : ℝ) ≤ ((2 ^ (k₀ - q.1) : ℕ) : ℝ) := by exact_mod_cast hb_ge
        have h2km : ((2 ^ (k₀ - q.1) : ℕ) : ℝ) ≤ ((2 ^ k₀ : ℕ) : ℝ) * (1 / 2 : ℝ) ^ q.1 := by
          have hkq : q.1 ≤ k₀ := hq_le.trans (Nat.sub_le _ _)
          have hexp : (2 : ℝ) ^ k₀ = (2 : ℝ) ^ (k₀ - q.1) * (2 : ℝ) ^ q.1 := by
            rw [← pow_add, Nat.sub_add_cancel hkq]
          have hinv : (2 : ℝ) ^ q.1 * (1 / 2 : ℝ) ^ q.1 = 1 := by rw [← mul_pow]; norm_num
          push_cast
          exact le_of_eq (by
            calc (2 : ℝ) ^ (k₀ - q.1)
                = (2 : ℝ) ^ (k₀ - q.1) * ((2 : ℝ) ^ q.1 * (1 / 2 : ℝ) ^ q.1) := by rw [hinv, mul_one]
              _ = ((2 : ℝ) ^ (k₀ - q.1) * (2 : ℝ) ^ q.1) * (1 / 2 : ℝ) ^ q.1 := by ring
              _ = (2 : ℝ) ^ k₀ * (1 / 2 : ℝ) ^ q.1 := by rw [← hexp])
        have hp16 : (1 / 2 : ℝ) ^ p_exp ≤ 1 / 16 :=
          (pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hp4).trans (by norm_num)
        rw [div_le_iff₀ hR0]
        have h1 : 4 * (W.stop : ℝ) ≤ (1 / 2 : ℝ) ^ p_exp * R * (1 / 2 : ℝ) ^ q.1 :=
          (hbR.trans h2km).trans (mul_le_mul_of_nonneg_right hk₀_lo (by positivity))
        have h2 : (1 / 2 : ℝ) ^ p_exp * R * (1 / 2 : ℝ) ^ q.1 ≤
            (1 / 16 : ℝ) * R * (1 / 2 : ℝ) ^ q.1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp16 hR0.le) (by positivity)
        nlinarith [show (0 : ℝ) ≤ R * (1 / 2 : ℝ) ^ q.1 by positivity]
      have hgrad := shiftUpGradSq_thetaS_le d W hR0 S I hzI
        (B_max := 3 * (1 / 2 : ℝ) ^ q.1) (by linarith)
      have hgrad2 : 2 * shiftUpGradSq d W R I ϑ z ≤
          12000 * (d.toNat : ℝ) * ((1 / 2 : ℝ) ^ q.1) ^ 4 := by
        have hd_nn : (0 : ℝ) ≤ (d.toNat : ℝ) := Nat.cast_nonneg _
        have h81 : 2 * (72 * (d.toNat : ℝ) * (3 * (1 / 2 : ℝ) ^ q.1) ^ 4) =
            11664 * (d.toNat : ℝ) * ((1 / 2 : ℝ) ^ q.1) ^ 4 := by ring
        nlinarith [hgrad, h81, hd_nn, show (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ q.1) ^ 4 by positivity]
      have hsin_le : R ^ 2 * μ * Real.sin (ϑ z) ^ 2 ≤
          64 * κ' * ((1 / 2 : ℝ) ^ q.1) ^ 4 := by
        have hth_eq : ϑ z = cutoffProfile (scaledDist R S z) := ite_eq_left hzI
        have h1 : R ^ 2 * μ * Real.sin (ϑ z) ^ 2 ≤ κ' * Real.sin (ϑ z) ^ 2 :=
          mul_le_mul_of_nonneg_right hμ' (sq_nonneg _)
        have h2 : Real.sin (ϑ z) ^ 2 ≤ 64 * ((1 / 2 : ℝ) ^ q.1) ^ 4 := by
          rw [hth_eq]
          have hs4 := sin_sq_cutoffProfile_le_pow_four (scaledDist R S z)
          have hpi4 : (Real.pi / 2) ^ 2 ≤ 4 := by
            nlinarith [Real.pi_pos, Real.pi_lt_four]
          have hpow4 : (clamp01 (4 - scaledDist R S z)) ^ 4 ≤ (2 * (1 / 2 : ℝ) ^ q.1) ^ 4 :=
            pow_le_pow_left₀ (clamp01_nonneg _) hc_hi 4
          calc Real.sin (cutoffProfile (scaledDist R S z)) ^ 2
              ≤ 4 * (2 * (1 / 2 : ℝ) ^ q.1) ^ 4 :=
                hs4.trans (mul_le_mul hpi4 hpow4 (pow_nonneg (clamp01_nonneg _) 4) (by norm_num))
            _ = 64 * ((1 / 2 : ℝ) ^ q.1) ^ 4 := by ring
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 hκ'0).trans_eq (by ring))
      dsimp only [br, C_br, κ']
      linarith
    let b_q := 2 ^ (k₀ - q.1)
    have hb_q_stop : 4 * W.stop ≤ b_q :=
      hk_min_lo.trans (Nat.pow_le_pow_right (by norm_num) (by omega : k_min ≤ k₀ - q.1))
    have hb_q_sides : ∀ j, b_q ≤ q.2.side j ∧ q.2.side j ≤ 2 * b_q ∧ q.2.side j ≤ L := by
      intro j
      obtain ⟨h1, h2, h3⟩ := hq_side j
      have h2b : 2 ^ (k₀ - q.1 + 1) = 2 * b_q := by dsimp [b_q]; ring
      exact ⟨h1, h2b ▸ h2, h3⟩
    have htr_box := p.localTrace_box_le W hR0 hb_q_stop q.2 hb_q_sides
    have hb_q_ratio : (b_q : ℝ) ^ 2 / R ^ 2 ≤
        ((1 / 2 : ℝ) ^ p_exp) ^ 2 * ((1 / 2 : ℝ) ^ q.1) ^ 2 := by
      have hkq : q.1 ≤ k₀ := hq_le.trans (Nat.sub_le _ _)
      have hbR : (b_q : ℝ) ≤ (1 / 2 : ℝ) ^ p_exp * (1 / 2 : ℝ) ^ q.1 * R := by
        have hexp : ((2 ^ k₀ : ℕ) : ℝ) = (b_q : ℝ) * (2 : ℝ) ^ q.1 := by
          dsimp [b_q]; push_cast; rw [← pow_add, Nat.sub_add_cancel hkq]
        have hinv : (2 : ℝ) ^ q.1 * (1 / 2 : ℝ) ^ q.1 = 1 := by rw [← mul_pow]; norm_num
        calc (b_q : ℝ) = ((b_q : ℝ) * (2 : ℝ) ^ q.1) * (1 / 2 : ℝ) ^ q.1 := by
              rw [mul_assoc, hinv, mul_one]
          _ = ((2 ^ k₀ : ℕ) : ℝ) * (1 / 2 : ℝ) ^ q.1 := by rw [← hexp]
          _ ≤ ((1 / 2 : ℝ) ^ p_exp * R) * (1 / 2 : ℝ) ^ q.1 :=
              mul_le_mul_of_nonneg_right hk₀_lo (by positivity)
          _ = (1 / 2 : ℝ) ^ p_exp * (1 / 2 : ℝ) ^ q.1 * R := by ring
      rw [div_le_iff₀ (sq_pos_of_pos hR0)]
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg b_q) hbR 2
      calc (b_q : ℝ) ^ 2 ≤ ((1 / 2 : ℝ) ^ p_exp * (1 / 2 : ℝ) ^ q.1 * R) ^ 2 := hsq
        _ = ((1 / 2 : ℝ) ^ p_exp) ^ 2 * ((1 / 2 : ℝ) ^ q.1) ^ 2 * R ^ 2 := by ring
    have hsum_z : (∑ z ∈ q.2.sites, br z * p.siteTrace z) ≤
        C_br * ((1 / 2 : ℝ) ^ q.1) ^ 4 * p.localTrace q.2.sites := by
      rw [p.localTrace_eq_sum_siteTrace, Finset.mul_sum]
      exact Finset.sum_le_sum fun z hz =>
        mul_le_mul_of_nonneg_right (hbr_le z hz) (p.siteTrace_nonneg z)
    refine hsum_z.trans ?_
    have htr_le2 : p.localTrace q.2.sites ≤
        4 + (7000 * (d.toNat : ℝ) ^ 2) *
          (((1 / 2 : ℝ) ^ p_exp) ^ 2 * ((1 / 2 : ℝ) ^ q.1) ^ 2) * p.q W R q.2.sites := by
      refine htr_box.trans (add_le_add le_rfl ?_)
      have hq_nn := p.q_nonneg W R q.2.sites
      have hm := mul_le_mul_of_nonneg_left hb_q_ratio
        (by positivity : (0 : ℝ) ≤ 7000 * (d.toNat : ℝ) ^ 2)
      linarith [mul_le_mul_of_nonneg_right hm hq_nn,
        show (7000 * (d.toNat : ℝ) ^ 2) * (b_q : ℝ) ^ 2 / R ^ 2 * p.q W R q.2.sites =
          (7000 * (d.toNat : ℝ) ^ 2) * ((b_q : ℝ) ^ 2 / R ^ 2) * p.q W R q.2.sites by ring]
    calc C_br * ((1 / 2 : ℝ) ^ q.1) ^ 4 * p.localTrace q.2.sites
        ≤ C_br * ((1 / 2 : ℝ) ^ q.1) ^ 4 *
            (4 + (7000 * (d.toNat : ℝ) ^ 2) *
              (((1 / 2 : ℝ) ^ p_exp) ^ 2 * ((1 / 2 : ℝ) ^ q.1) ^ 2) * p.q W R q.2.sites) :=
          mul_le_mul_of_nonneg_left htr_le2 (by positivity)
      _ = 4 * C_br * ((1 / 2 : ℝ) ^ q.1) ^ 4 +
            (C_br * (7000 * (d.toNat : ℝ) ^ 2) * ((1 / 2 : ℝ) ^ p_exp) ^ 2) *
              (((1 / 2 : ℝ) ^ q.1) ^ 6 * p.q W R q.2.sites) := by ring
      _ ≤ 4 * C_br * ((1 / 2 : ℝ) ^ q.1) ^ 4 +
            ((W.α / 2) * (1 / 64 : ℝ)) * (((1 / 2 : ℝ) ^ q.1) ^ 6 * p.q W R q.2.sites) := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_right hp_small ?_)
          exact mul_nonneg (by positivity) (p.q_nonneg W R q.2.sites)
      _ = 4 * C_br * ((1 / 2 : ℝ) ^ q.1) ^ 4 +
            (W.α / 2) * ((1 / 64 : ℝ) * ((1 / 2 : ℝ) ^ q.1) ^ 6) * p.q W R q.2.sites := by ring
  have hst_gain :
      (∑ q ∈ stopped, ((1 / 64 : ℝ) * ((1 / 2 : ℝ) ^ q.1) ^ 6) * p.q W R q.2.sites) ≤
        p.weightedQ W R I (fun x y => max (Real.sin (ϑ x) ^ 2) (Real.sin (ϑ y) ^ 2)) := by
    refine p.sum_weightedQ_le_of_pairwiseDisjoint W R stopped (fun q => q.2.sites) I
      hst_disj (fun q hq => (hstopped q hq).2.1.trans (Finset.filter_subset _ _))
      (fun _ _ => le_max_of_le_left (sq_nonneg _))
      (fun q => (1 / 64 : ℝ) * ((1 / 2 : ℝ) ^ q.1) ^ 6)
      (fun _ _ => by positivity) ?_
    intro q hq x hx _ _
    have hxI : x ∈ I := (Finset.mem_filter.mp ((hstopped q hq).2.1 hx)).1
    have hc_lo := ((hstopped q hq).2.2.2 x hx).1
    have hsin_lo : (1 / 64 : ℝ) * ((1 / 2 : ℝ) ^ q.1) ^ 6 ≤ Real.sin (ϑ x) ^ 2 := by
      have hth_eq : ϑ x = cutoffProfile (scaledDist R S x) := ite_eq_left hxI
      rw [hth_eq]
      have h1 := pow_le_pow_left₀ (by positivity) hc_lo 6
      have h2 := clamp01_pow_six_le_sin_sq (scaledDist R S x)
      have h64 : ((1 / 2 : ℝ) ^ (q.1 + 1)) ^ 6 = (1 / 64 : ℝ) * ((1 / 2 : ℝ) ^ q.1) ^ 6 := by
        rw [pow_succ]; ring
      linarith
    exact hsin_lo.trans (le_max_left _ _)
  have hst_pow4 := stopped_pow_four_sum_le_lostSites d (p := p_exp) hR0 hk₀_hi hst_disj
    (fun q hq => (hstopped q hq).2.1)
    (fun q hq j => ⟨((hstopped q hq).2.2.1 j).1, ((hstopped q hq).2.2.1 j).2.2⟩)
    (fun q hq => (hstopped q hq).1.trans (Nat.sub_le _ _))
  have hs := Finset.sum_le_sum hstopped_each
  simp_rw [mul_assoc (W.α / 2)] at hs
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  have hm1 := mul_le_mul_of_nonneg_left hst_pow4 (by positivity : (0 : ℝ) ≤ 4 * C_br)
  have hm2 := mul_le_mul_of_nonneg_left hst_gain (by linarith [W.elliptic] : (0 : ℝ) ≤ W.α / 2)
  linarith

private lemma remActive_card_pow4_le (W : Window)
    {R A_p : ℝ} (hR_ge : 1024 ≤ R) (hAp_ge : 256 ≤ A_p)
    (hAp_ε : A_p * ((W.stop : ℝ) / R) ≤ 1 / 4)
    {S : Finset (Sites d L)} (hSne : S.Nonempty)
    {remActive : Finset (TorBox d.toNat L)}
    (hdisj_act : (remActive : Set (TorBox d.toNat L)).PairwiseDisjoint TorBox.sites)
    (hside_act : ∀ B ∈ remActive, ∀ j, W.stop ≤ B.side j ∧ B.side j ≤ L)
    (hshell_act : ∀ B ∈ remActive, ∀ z ∈ B.sites,
      (4 - A_p * ((W.stop : ℝ) / R)) * R ≤ (siteDist S z : ℝ) ∧
        (siteDist S z : ℝ) ≤ (4 + A_p * ((W.stop : ℝ) / R)) * R) :
    (remActive.card : ℝ) * ((W.stop : ℝ) / R) ^ 4 ≤
      ((2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) * (5 * A_p)) *
        ((W.stop : ℝ) / R) ^ 2 * ((unitCubesMeeting d L R S).card : ℝ) := by
  have hR0 : 0 < R := by linarith
  have hW_pos : 1 ≤ W.stop :=
    Nat.mul_pos (Nat.one_le_pow W.n 2 (by norm_num)) W.first
  let ε : ℝ := (W.stop : ℝ) / R
  have hε_pos : 0 < ε := div_pos (by exact_mod_cast hW_pos) hR0
  have hε_le1 : ε ≤ 1 := by nlinarith
  let K₁ : ℕ := ⌊(4 - A_p * ε) * R⌋₊
  let K₂ : ℕ := ⌈(4 + A_p * ε) * R⌉₊
  have hK1_ge : unitSide R ≤ K₁ := by
    have h1 : 1 ≤ ⌈R⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hR0).ne'
    have hq_eq : unitSide R = ⌈R⌉₊ := max_eq_right h1
    rw [hq_eq]
    have hceil_lt : (⌈R⌉₊ : ℝ) < R + 1 := Nat.ceil_lt_add_one hR0.le
    have h3R : 3 * R ≤ (4 - A_p * ε) * R :=
      mul_le_mul_of_nonneg_right (by linarith) hR0.le
    have hfloor_gt : (4 - A_p * ε) * R - 1 < (K₁ : ℝ) := Nat.sub_one_lt_floor _
    have hlt_real : (⌈R⌉₊ : ℝ) < (K₁ : ℝ) + 1 := by linarith
    have hlt_nat : ⌈R⌉₊ < K₁ + 1 := by exact_mod_cast hlt_real
    omega
  have hAp_ε_nn : 0 ≤ A_p * ε := mul_nonneg (by linarith) hε_pos.le
  have hK12 : K₁ ≤ K₂ :=
    (Nat.floor_le_of_le (Nat.le_ceil _)).trans
      (Nat.ceil_mono (mul_le_mul_of_nonneg_right (by linarith) hR0.le))
  have hK2_5 : K₂ ≤ 5 * unitSide R := by
    refine Nat.ceil_le.mpr ?_
    push_cast
    calc (4 + A_p * ε) * R ≤ 5 * R :=
          mul_le_mul_of_nonneg_right (by linarith) hR0.le
      _ ≤ 5 * (unitSide R : ℝ) :=
          mul_le_mul_of_nonneg_left (le_unitSide R) (by norm_num)
  have hwidth : ((K₂ + 1 - K₁ : ℕ) : ℝ) ≤ 5 * A_p * ε * R := by
    have hK2_lt : (K₂ : ℝ) < (4 + A_p * ε) * R + 1 := Nat.ceil_lt_add_one (by positivity)
    have hK1_gt : (4 - A_p * ε) * R - 1 < (K₁ : ℝ) := Nat.sub_one_lt_floor _
    have h1_ws : (1 : ℝ) ≤ A_p * ε * R := by
      have h1 : (1 : ℝ) ≤ (W.stop : ℝ) := by exact_mod_cast hW_pos
      have heq : A_p * ε * R = A_p * (W.stop : ℝ) := by
        dsimp [ε]; field_simp [hR0.ne']
      rw [heq]; nlinarith
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    linarith
  let Shell_rem := Finset.univ.filter fun z : Sites d L =>
    S.Nonempty ∧ K₁ ≤ siteDist S z ∧ siteDist S z ≤ K₂
  have hsub_shell : remActive.biUnion TorBox.sites ⊆ Shell_rem := by
    refine Finset.biUnion_subset.mpr fun B hBa z hz => ?_
    obtain ⟨hsd_lo, hsd_hi⟩ := hshell_act B hBa z hz
    have hsd_K2 : siteDist S z ≤ K₂ := by
      have h := Nat.ceil_mono hsd_hi
      rwa [Nat.ceil_natCast] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSne,
      Nat.floor_le_of_le hsd_lo, hsd_K2⟩
  have hshell_card := card_torusShell_le d R hK1_ge hK12 hK2_5 S
  have h24q : 24 * (unitSide R : ℝ) + 1 ≤ 50 * R := by
    linarith [unitSide_le_two_mul (by linarith : 1 ≤ R)]
  have hshell_real : (Shell_rem.card : ℝ) ≤
      ((unitCubesMeeting d L R S).card : ℝ) *
        ((2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) * (5 * A_p) *
          ε * R ^ d.toNat) := by
    have hc1 : (Shell_rem.card : ℝ) ≤
        ((unitCubesMeeting d L R S).card : ℝ) *
          ((2 : ℝ) ^ d.toNat * (24 * (unitSide R : ℝ) + 1) ^ (d.toNat - 1) *
            ((K₂ + 1 - K₁ : ℕ) : ℝ)) := by exact_mod_cast hshell_card
    have hpow50 : (24 * (unitSide R : ℝ) + 1) ^ (d.toNat - 1) ≤
        (50 : ℝ) ^ (d.toNat - 1) * R ^ (d.toNat - 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h24q _
    have hRpow : R ^ (d.toNat - 1) * R = R ^ d.toNat := by
      cases d <;> simp [Dim.toNat] <;> ring
    refine hc1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    calc (2 : ℝ) ^ d.toNat * (24 * (unitSide R : ℝ) + 1) ^ (d.toNat - 1) *
          ((K₂ + 1 - K₁ : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ d.toNat * ((50 : ℝ) ^ (d.toNat - 1) * R ^ (d.toNat - 1)) *
            (5 * A_p * ε * R) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hpow50 (by positivity))
            hwidth (by positivity) (by positivity)
      _ = (2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) * (5 * A_p) *
            ε * (R ^ (d.toNat - 1) * R) := by ring
      _ = _ := by rw [hRpow]
  have hbox_lower : (remActive.card : ℝ) * (ε ^ d.toNat * R ^ d.toNat) ≤
      (Shell_rem.card : ℝ) := by
    have hws_eq : ε * R = (W.stop : ℝ) := div_mul_cancel₀ _ hR0.ne'
    have h1 : (remActive.card : ℝ) * (ε * R) ^ d.toNat ≤
        ((∑ B ∈ remActive, B.sites.card : ℕ) : ℝ) := by
      rw [hws_eq]
      have hnat : remActive.card * W.stop ^ d.toNat ≤ ∑ B ∈ remActive, B.sites.card := by
        calc remActive.card * W.stop ^ d.toNat
            = ∑ _B ∈ remActive, W.stop ^ d.toNat := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ B ∈ remActive, B.sites.card := by
              refine Finset.sum_le_sum fun B hBa => ?_
              have hBs := hside_act B hBa
              rw [B.card_sites (fun j => (hBs j).2)]
              have hprod := (Finset.prod_le_prod fun j _ => (hBs j).1 :
                ∏ _j : Fin d.toNat, W.stop ≤ ∏ j : Fin d.toNat, B.side j)
              rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
      exact_mod_cast hnat
    have h2 : ((∑ B ∈ remActive, B.sites.card : ℕ) : ℝ) ≤ (Shell_rem.card : ℝ) := by
      rw [← Finset.card_biUnion hdisj_act]
      exact_mod_cast Finset.card_le_card hsub_shell
    rw [← mul_pow]
    exact h1.trans h2
  have hcancel_R : (remActive.card : ℝ) * ε ^ d.toNat ≤
      ((unitCubesMeeting d L R S).card : ℝ) *
        ((2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) * (5 * A_p)) * ε := by
    have hcomb := hbox_lower.trans hshell_real
    refine le_of_mul_le_mul_right ?_ (pow_pos hR0 d.toNat)
    linarith
  have hmul_ε := mul_le_mul_of_nonneg_right hcancel_R
    (by positivity : (0 : ℝ) ≤ ε ^ (4 - d.toNat))
  have hd4 : d.toNat ≤ 4 := by cases d <;> decide
  have hd5 : 2 ≤ 5 - d.toNat := by cases d <;> decide
  have hexpL : (remActive.card : ℝ) * ε ^ d.toNat * ε ^ (4 - d.toNat) =
      (remActive.card : ℝ) * ε ^ 4 := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hd4]
  have hexpR : ε * ε ^ (4 - d.toNat) ≤ ε ^ 2 := by
    have hadd : 1 + (4 - d.toNat) = 5 - d.toNat := by cases d <;> decide
    calc ε * ε ^ (4 - d.toNat) = ε ^ 1 * ε ^ (4 - d.toNat) := by rw [pow_one]
      _ = ε ^ (5 - d.toNat) := by rw [← pow_add, hadd]
      _ ≤ ε ^ 2 := pow_le_pow_of_le_one hε_pos.le hε_le1 hd5
  rw [hexpL] at hmul_ε
  calc (remActive.card : ℝ) * ε ^ 4
      ≤ ((unitCubesMeeting d L R S).card : ℝ) *
          ((2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) * (5 * A_p)) *
          (ε * ε ^ (4 - d.toNat)) := by linarith
    _ ≤ ((unitCubesMeeting d L R S).card : ℝ) *
          ((2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) * (5 * A_p)) * ε ^ 2 :=
        mul_le_mul_of_nonneg_left hexpR (by positivity)
    _ = ((2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) * (5 * A_p)) *
          ε ^ 2 * ((unitCubesMeeting d L R S).card : ℝ) := by ring

private lemma excess_cutoff_rem_le (p : Pair d L) (W : Window)
    {R μ κ_max : ℝ} (hR_ge : 1024 ≤ R) (hμ : R ^ 2 * μ ≤ κ_max)
    {p_exp k₀ k_min : ℕ} (hp4 : 4 ≤ p_exp) (hk_le : k_min ≤ k₀)
    (hstop_R : 64 * (2 : ℝ) ^ p_exp * (W.stop : ℝ) ≤ R)
    (hk_min_lo : 4 * W.stop ≤ 2 ^ k_min)
    (hk_min_hi : 2 ^ k_min ≤ 8 * W.stop)
    (hk₀_hi : (1 / 2 : ℝ) ^ p_exp * R < (2 ^ (k₀ + 1) : ℝ))
    {S I : Finset (Sites d L)} (hSne : S.Nonempty)
    {remBoxes : Finset (TorBox d.toNat L)}
    (hrm_disj : (remBoxes : Set (TorBox d.toNat L)).PairwiseDisjoint TorBox.sites)
    (hrm_sub : ∀ B ∈ remBoxes, B.sites ⊆ I)
    (hrem : ∀ B ∈ remBoxes,
      (∀ j, 2 ^ k_min ≤ B.side j ∧ B.side j ≤ 2 ^ (k_min + 1) ∧ B.side j ≤ L) ∧
      ∃ x₀ ∈ B.sites, clamp01 (4 - scaledDist R S x₀) < (1 / 2 : ℝ) ^ (k₀ - k_min + 1)) :
    let ϑ := thetaS d R S I
    let A_p : ℝ := 16 * (2 : ℝ) ^ p_exp
    let C_br : ℝ := 12000 * (d.toNat : ℝ) + 64 * max 0 κ_max
    let C_rem : ℝ := C_br * (2 * A_p) ^ 4 *
      (4 * (2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) * (5 * A_p) +
        64 * (7000 * (d.toNat : ℝ) ^ 2))
    (∑ B ∈ remBoxes, ∑ z ∈ B.sites,
        (2 * shiftUpGradSq d W R I ϑ z + R ^ 2 * μ * Real.sin (ϑ z) ^ 2) * p.siteTrace z) ≤
      (C_rem * ((W.stop : ℝ) / R) ^ 2) *
        (p.q W R (I.filter fun x => scaledDist R S x < 9 / 2) +
          ((unitCubesMeeting d L R S).card : ℝ)) := by
  intro ϑ A_p C_br C_rem
  have hR0 : 0 < R := by linarith
  have hW_pos : 1 ≤ W.stop :=
    Nat.mul_pos (Nat.one_le_pow W.n 2 (by norm_num)) W.first
  have h2p_ge : (16 : ℝ) ≤ (2 : ℝ) ^ p_exp :=
    (show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) hp4
  let κ' := max 0 κ_max
  have hκ'0 : 0 ≤ κ' := le_max_left 0 κ_max
  have hμ' : R ^ 2 * μ ≤ κ' := hμ.trans (le_max_right 0 κ_max)
  have hC_br_pos : 0 < C_br := by
    have : 1 ≤ d.toNat := by cases d <;> decide
    dsimp [C_br]; positivity
  let br (z : Sites d L) : ℝ :=
    2 * shiftUpGradSq d W R I ϑ z + R ^ 2 * μ * Real.sin (ϑ z) ^ 2
  let ε : ℝ := (W.stop : ℝ) / R
  have hε_pos : 0 < ε := div_pos (by exact_mod_cast hW_pos) hR0
  have hAp_ε : A_p * ε ≤ 1 / 4 := by
    dsimp only [A_p, ε]
    rw [mul_div_assoc', div_le_iff₀ hR0]
    linarith
  have hε_le1 : ε ≤ 1 := by
    have : 256 ≤ A_p := by dsimp [A_p]; linarith
    nlinarith
  let remActive := remBoxes.filter fun B => ∃ x₁ ∈ B.sites, scaledDist R S x₁ < 4 + ε
  have hrem_inactive : ∀ B ∈ remBoxes, B ∉ remActive →
      (∑ z ∈ B.sites, br z * p.siteTrace z) = 0 := by
    intro B hB hnot
    have hge : ∀ z ∈ B.sites, 4 + ε ≤ scaledDist R S z := by
      intro z hz
      by_contra hlt
      exact hnot (Finset.mem_filter.mpr ⟨hB, z, hz, lt_of_not_ge hlt⟩)
    refine Finset.sum_eq_zero fun z hz => ?_
    have hvz : 4 + ε ≤ scaledDist R S z := hge z hz
    have hθz : ϑ z = 0 := by
      dsimp only [ϑ]; unfold thetaS
      split_ifs
      · exact cutoffProfile_of_four_le (by linarith)
      · rfl
    have hg0 : shiftUpGradSq d W R I ϑ z = 0 := by
      unfold shiftUpGradSq HubbardFerro.scaleAvg
      refine Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _
        (Finset.sum_eq_zero fun i hi => mul_eq_zero_of_right _
          (Finset.sum_eq_zero fun t ht => mul_eq_zero_of_right _ ?_))
      have ht_stop : t < W.stop := by
        have hi_lt : i + 1 ≤ W.n := Finset.mem_range.mp hi
        exact (Finset.mem_Ico.mp ht).2.trans_le
          (Nat.mul_le_mul_right W.s (Nat.pow_le_pow_right (by norm_num) hi_lt))
      have ht_ε : (t : ℝ) / R ≤ ε :=
        div_le_div_of_nonneg_right (by exact_mod_cast ht_stop.le) hR0.le
      have hθ_near : ∀ y : Sites d L, torusMaxDist z y ≤ t → ϑ y = 0 := by
        intro y hdist
        have hdiff := (abs_scaledDist_sub_le hR0 S z y).trans
          ((div_le_div_of_nonneg_right (by exact_mod_cast hdist) hR0.le).trans ht_ε)
        have hvy : 4 ≤ scaledDist R S y := by linarith [(abs_le.mp hdiff).2]
        dsimp only [ϑ]; unfold thetaS
        split_ifs
        · exact cutoffProfile_of_four_le hvy
        · rfl
      have hd_plus : torusMaxDist z (z + Pi.single a (t : ZMod L)) ≤ t :=
        torusMaxDist_add_single_le z a t
      have hd_minus : torusMaxDist z (z - Pi.single a (t : ZMod L)) ≤ t :=
        torusMaxDist_sub_single_le z a t
      rw [hθz, hθ_near _ hd_plus, hθ_near _ hd_minus]
      simp
    dsimp only [br]
    rw [hg0, hθz, Real.sin_zero]
    ring
  have hrem_split :
      (∑ B ∈ remBoxes, ∑ z ∈ B.sites, br z * p.siteTrace z) =
        ∑ B ∈ remActive, ∑ z ∈ B.sites, br z * p.siteTrace z := by
    rw [← Finset.sum_filter_add_sum_filter_not remBoxes
      (fun B => ∃ x₁ ∈ B.sites, scaledDist R S x₁ < 4 + ε)]
    have h0 : (∑ B ∈ remBoxes.filter (fun B => ¬ ∃ x₁ ∈ B.sites, scaledDist R S x₁ < 4 + ε),
        ∑ z ∈ B.sites, br z * p.siteTrace z) = 0 :=
      Finset.sum_eq_zero fun B hB => hrem_inactive B (Finset.mem_filter.mp hB).1
        (fun h => (Finset.mem_filter.mp hB).2 (Finset.mem_filter.mp h).2)
    rw [h0, add_zero]
  let I_near := I.filter fun z => scaledDist R S z < 9 / 2
  have hrem_active_props : ∀ B ∈ remActive,
      B.sites ⊆ I_near ∧
      (∀ z ∈ B.sites, (4 - A_p * ε) * R ≤ (siteDist S z : ℝ) ∧
        (siteDist S z : ℝ) ≤ (4 + A_p * ε) * R) ∧
      (∑ z ∈ B.sites, br z * p.siteTrace z) ≤
        C_br * (2 * A_p) ^ 4 * ε ^ 4 *
          (4 + 64 * (7000 * (d.toNat : ℝ) ^ 2) * ε ^ 2 * p.q W R B.sites) := by
    intro B hBa
    obtain ⟨hB, x₁, hx₁, hv₁_lt⟩ := Finset.mem_filter.mp hBa
    obtain ⟨hB_side, x₀, hx₀, hx₀_clamp⟩ := hrem B hB
    have hB_sub_I : B.sites ⊆ I := hrm_sub B hB
    have hdiam_B : ∀ u ∈ B.sites, ∀ w ∈ B.sites,
        |scaledDist R S u - scaledDist R S w| ≤ 16 * ε := by
      intro u hu w hw
      have hside16 : ∀ j, B.side j ≤ 16 * W.stop := by
        intro j
        have h1 := (hB_side j).2.1
        have h2 : 2 ^ (k_min + 1) = 2 * 2 ^ k_min := by ring
        omega
      have hd := B.torusMaxDist_le hside16 hu hw
      refine (abs_scaledDist_sub_le hR0 S u w).trans ?_
      have hdR : (torusMaxDist u w : ℝ) ≤ 16 * (W.stop : ℝ) := by exact_mod_cast hd
      simpa only [ε, mul_div_assoc] using div_le_div_of_nonneg_right hdR hR0.le
    have hstep_bound : (1 / 2 : ℝ) ^ (k₀ - k_min + 1) ≤ (1 / 2 : ℝ) * A_p * ε := by
      have hexp : ((2 ^ (k₀ + 1) : ℕ) : ℝ) = ((2 ^ k_min : ℕ) : ℝ) * (2 : ℝ) ^ (k₀ - k_min + 1) := by
        push_cast; rw [← pow_add, show k_min + (k₀ - k_min + 1) = k₀ + 1 by omega]
      have hinv1 : (2 : ℝ) ^ (k₀ - k_min + 1) * (1 / 2 : ℝ) ^ (k₀ - k_min + 1) = 1 := by
        rw [← mul_pow]; norm_num
      have h1 : (1 / 2 : ℝ) ^ p_exp * (R * (1 / 2 : ℝ) ^ (k₀ - k_min + 1)) ≤ 8 * (W.stop : ℝ) := by
        have hk₀_hi' : (1 / 2 : ℝ) ^ p_exp * R < ((2 ^ (k₀ + 1) : ℕ) : ℝ) := by
          simpa using hk₀_hi
        have hm := mul_le_mul_of_nonneg_right hk₀_hi'.le
          (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k₀ - k_min + 1))
        rw [hexp, mul_assoc ((2 ^ k_min : ℕ) : ℝ), hinv1, mul_one, mul_assoc] at hm
        exact hm.trans (by exact_mod_cast hk_min_hi)
      have hinv2 : (2 : ℝ) ^ p_exp * (1 / 2 : ℝ) ^ p_exp = 1 := by rw [← mul_pow]; norm_num
      have h2 : R * (1 / 2 : ℝ) ^ (k₀ - k_min + 1) ≤ (2 : ℝ) ^ p_exp * (8 * (W.stop : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ p_exp)
        rwa [← mul_assoc, hinv2, one_mul] at hm
      rw [show (1 / 2 : ℝ) * A_p * ε = (2 : ℝ) ^ p_exp * (8 * (W.stop : ℝ)) / R by
        dsimp only [A_p, ε]; ring]
      exact (le_div_iff₀ hR0).mpr (by linarith)
    have hAp_pos : 0 < A_p := by dsimp [A_p]; positivity
    have hx₀_lt : 4 - scaledDist R S x₀ < (1 / 2 : ℝ) * A_p * ε := by
      have hc_lt := hx₀_clamp.trans_le hstep_bound
      have hpos_rhs : 0 < (1 / 2 : ℝ) * A_p * ε := by positivity
      have hlt1 : (1 / 2 : ℝ) * A_p * ε < 1 := by linarith
      by_contra hge
      have hnn : 0 ≤ 4 - scaledDist R S x₀ := by linarith
      have hc_ge : (1 / 2 : ℝ) * A_p * ε ≤ clamp01 (4 - scaledDist R S x₀) := by
        rcases le_total (4 - scaledDist R S x₀) 1 with h1 | h1
        · rw [clamp01_of_mem_Icc hnn h1]; linarith
        · rw [clamp01_of_one_le h1]; linarith
      linarith
    have h16_halfAp : (16 : ℝ) ≤ (1 / 2 : ℝ) * A_p := by dsimp [A_p]; linarith
    have hz_bounds : ∀ z ∈ B.sites,
        4 - A_p * ε ≤ scaledDist R S z ∧
        scaledDist R S z < 4 + 17 * ε ∧
        clamp01 (4 - scaledDist R S z) ≤ A_p * ε := by
      intro z hz
      have hd0 := hdiam_B z hz x₀ hx₀
      have hd1 := hdiam_B z hz x₁ hx₁
      have hv_lo : 4 - A_p * ε ≤ scaledDist R S z := by
        nlinarith [(abs_le.mp hd0).1, hx₀_lt, h16_halfAp, hε_pos]
      have hv_hi : scaledDist R S z < 4 + 17 * ε := by
        linarith [(abs_le.mp hd1).2, hv₁_lt]
      have hc_hi : clamp01 (4 - scaledDist R S z) ≤ A_p * ε := by
        rcases le_total (4 - scaledDist R S z) 0 with hnp | hnn
        · rw [clamp01_of_nonpos hnp]; positivity
        · have hle1 : 4 - scaledDist R S z ≤ 1 := by linarith
          rw [clamp01_of_mem_Icc hnn hle1]; linarith
      exact ⟨hv_lo, hv_hi, hc_hi⟩
    have hsub_near : B.sites ⊆ I_near := by
      intro z hz
      have hv_hi := (hz_bounds z hz).2.1
      have h17 : 17 * ε ≤ A_p * ε :=
        mul_le_mul_of_nonneg_right (by dsimp [A_p]; linarith) hε_pos.le
      exact Finset.mem_filter.mpr ⟨hB_sub_I hz, by linarith⟩
    have hshell_B : ∀ z ∈ B.sites,
        (4 - A_p * ε) * R ≤ (siteDist S z : ℝ) ∧ (siteDist S z : ℝ) ≤ (4 + A_p * ε) * R := by
      intro z hz
      obtain ⟨hv_lo, hv_hi, _⟩ := hz_bounds z hz
      have h17 : 17 * ε ≤ A_p * ε :=
        mul_le_mul_of_nonneg_right (by dsimp [A_p]; linarith) hε_pos.le
      rw [scaledDist_eq_div hSne] at hv_lo hv_hi
      exact ⟨(le_div_iff₀ hR0).mp hv_lo, ((div_lt_iff₀ hR0).mp (hv_hi.trans_le (by linarith))).le⟩
    have hbr_B : ∀ z ∈ B.sites, br z ≤ C_br * (2 * A_p) ^ 4 * ε ^ 4 := by
      intro z hz
      have hzI : z ∈ I := hB_sub_I hz
      have hc_hi := (hz_bounds z hz).2.2
      have h1_Ap : 1 ≤ A_p := by dsimp [A_p]; linarith
      have hBmax : clamp01 (4 - scaledDist R S z) + (W.stop : ℝ) / R ≤ 2 * A_p * ε := by
        change clamp01 (4 - scaledDist R S z) + ε ≤ 2 * A_p * ε
        nlinarith
      have hgrad := shiftUpGradSq_thetaS_le d W hR0 S I hzI hBmax
      have hgrad2 : 2 * shiftUpGradSq d W R I ϑ z ≤
          12000 * (d.toNat : ℝ) * (2 * A_p) ^ 4 * ε ^ 4 := by
        have hd_nn : (0 : ℝ) ≤ (d.toNat : ℝ) := Nat.cast_nonneg _
        have h144 : 2 * (72 * (d.toNat : ℝ) * (2 * A_p * ε) ^ 4) =
            144 * (d.toNat : ℝ) * (2 * A_p) ^ 4 * ε ^ 4 := by ring
        have hfac_nn : 0 ≤ (d.toNat : ℝ) * (2 * A_p) ^ 4 * ε ^ 4 := by positivity
        linarith [hgrad, h144, hfac_nn]
      have hsin_le : R ^ 2 * μ * Real.sin (ϑ z) ^ 2 ≤
          64 * κ' * (2 * A_p) ^ 4 * ε ^ 4 := by
        have hth_eq : ϑ z = cutoffProfile (scaledDist R S z) := ite_eq_left hzI
        have h1 : R ^ 2 * μ * Real.sin (ϑ z) ^ 2 ≤ κ' * Real.sin (ϑ z) ^ 2 :=
          mul_le_mul_of_nonneg_right hμ' (sq_nonneg _)
        have h2 : Real.sin (ϑ z) ^ 2 ≤ 64 * (2 * A_p) ^ 4 * ε ^ 4 := by
          rw [hth_eq]
          have hs4 := sin_sq_cutoffProfile_le_pow_four (scaledDist R S z)
          have hpi4 : (Real.pi / 2) ^ 2 ≤ 4 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
          have hpow4 : (clamp01 (4 - scaledDist R S z)) ^ 4 ≤ (2 * A_p * ε) ^ 4 :=
            pow_le_pow_left₀ (clamp01_nonneg _) (by nlinarith) 4
          calc Real.sin (cutoffProfile (scaledDist R S z)) ^ 2
              ≤ 4 * (2 * A_p * ε) ^ 4 :=
                hs4.trans (mul_le_mul hpi4 hpow4 (pow_nonneg (clamp01_nonneg _) 4) (by norm_num))
            _ ≤ 64 * (2 * A_p) ^ 4 * ε ^ 4 := by
                have : 0 ≤ (2 * A_p) ^ 4 * ε ^ 4 := by positivity
                linarith [show 4 * (2 * A_p * ε) ^ 4 = 4 * ((2 * A_p) ^ 4 * ε ^ 4) by ring]
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 hκ'0).trans_eq (by ring))
      dsimp only [br, C_br, κ']
      linarith
    have hB_sides' : ∀ j, 2 ^ k_min ≤ B.side j ∧ B.side j ≤ 2 * 2 ^ k_min ∧ B.side j ≤ L := by
      intro j
      obtain ⟨h1, h2, h3⟩ := hB_side j
      have : 2 ^ (k_min + 1) = 2 * 2 ^ k_min := by ring
      exact ⟨h1, this ▸ h2, h3⟩
    have htr_B := p.localTrace_box_le W hR0 hk_min_lo B hB_sides'
    have htr_B' : p.localTrace B.sites ≤
        4 + 64 * (7000 * (d.toNat : ℝ) ^ 2) * ε ^ 2 * p.q W R B.sites := by
      have hratio : ((2 ^ k_min : ℕ) : ℝ) ^ 2 / R ^ 2 ≤ 64 * ε ^ 2 := by
        have hkR : ((2 ^ k_min : ℕ) : ℝ) ≤ 8 * (W.stop : ℝ) := by exact_mod_cast hk_min_hi
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hkR 2
        rw [div_le_iff₀ (sq_pos_of_pos hR0)]
        calc ((2 ^ k_min : ℕ) : ℝ) ^ 2 ≤ (8 * (W.stop : ℝ)) ^ 2 := hsq
          _ = 64 * ε ^ 2 * R ^ 2 := by
              dsimp only [ε]; field_simp [hR0.ne']; ring
      refine htr_B.trans (add_le_add le_rfl ?_)
      have hm := mul_le_mul_of_nonneg_left hratio
        (by positivity : (0 : ℝ) ≤ 7000 * (d.toNat : ℝ) ^ 2)
      have hq_nn := p.q_nonneg W R B.sites
      linarith [mul_le_mul_of_nonneg_right hm hq_nn,
        show (7000 * (d.toNat : ℝ) ^ 2) * ((2 ^ k_min : ℕ) : ℝ) ^ 2 / R ^ 2 * p.q W R B.sites =
          (7000 * (d.toNat : ℝ) ^ 2) * (((2 ^ k_min : ℕ) : ℝ) ^ 2 / R ^ 2) * p.q W R B.sites by ring]
    have hsum_z : (∑ z ∈ B.sites, br z * p.siteTrace z) ≤
        C_br * (2 * A_p) ^ 4 * ε ^ 4 * p.localTrace B.sites := by
      rw [p.localTrace_eq_sum_siteTrace, Finset.mul_sum]
      exact Finset.sum_le_sum fun z hz =>
        mul_le_mul_of_nonneg_right (hbr_B z hz) (p.siteTrace_nonneg z)
    exact ⟨hsub_near, hshell_B,
      hsum_z.trans (mul_le_mul_of_nonneg_left htr_B' (by positivity))⟩
  have hdisj_act : (remActive : Set (TorBox d.toNat L)).PairwiseDisjoint TorBox.sites :=
    hrm_disj.subset (Finset.filter_subset _ _)
  have hrem_card_ε4 :
      (remActive.card : ℝ) * ε ^ 4 ≤
        ((2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) * (5 * A_p)) *
          ε ^ 2 * ((unitCubesMeeting d L R S).card : ℝ) :=
    remActive_card_pow4_le W hR_ge (by dsimp [A_p]; linarith) hAp_ε hSne hdisj_act
      (fun B hBa j =>
        let hBs := (hrem B (Finset.mem_filter.mp hBa).1).1 j
        ⟨(by omega : W.stop ≤ 4 * W.stop).trans (hk_min_lo.trans hBs.1), hBs.2.2⟩)
      (fun B hBa => (hrem_active_props B hBa).2.1)
  rw [hrem_split]
  have hsum_act : (∑ B ∈ remActive, ∑ z ∈ B.sites, br z * p.siteTrace z) ≤
      ∑ B ∈ remActive, C_br * (2 * A_p) ^ 4 * ε ^ 4 *
        (4 + 64 * (7000 * (d.toNat : ℝ) ^ 2) * ε ^ 2 * p.q W R B.sites) :=
    Finset.sum_le_sum fun B hBa => (hrem_active_props B hBa).2.2
  have hexpand :
      (∑ B ∈ remActive, C_br * (2 * A_p) ^ 4 * ε ^ 4 *
        (4 + 64 * (7000 * (d.toNat : ℝ) ^ 2) * ε ^ 2 * p.q W R B.sites)) =
      4 * C_br * (2 * A_p) ^ 4 * ((remActive.card : ℝ) * ε ^ 4) +
        C_br * (2 * A_p) ^ 4 * 64 * (7000 * (d.toNat : ℝ) ^ 2) * ε ^ 6 *
          ∑ B ∈ remActive, p.q W R B.sites := by
    have h1 : ∀ B ∈ remActive,
        C_br * (2 * A_p) ^ 4 * ε ^ 4 *
          (4 + 64 * (7000 * (d.toNat : ℝ) ^ 2) * ε ^ 2 * p.q W R B.sites) =
        4 * C_br * (2 * A_p) ^ 4 * ε ^ 4 +
          (C_br * (2 * A_p) ^ 4 * 64 * (7000 * (d.toNat : ℝ) ^ 2) * ε ^ 6) *
            p.q W R B.sites := fun _ _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hexpand] at hsum_act
  have hq_sum_le : (∑ B ∈ remActive, p.q W R B.sites) ≤ p.q W R I_near :=
    p.sum_q_le_of_pairwiseDisjoint W R remActive TorBox.sites I_near hdisj_act
      (fun B hBa => (hrem_active_props B hBa).1)
  have hε6_2 : ε ^ 6 ≤ ε ^ 2 := pow_le_pow_of_le_one hε_pos.le hε_le1 (by norm_num)
  let K_S := 4 * (2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) * (5 * A_p)
  let K_q := 64 * (7000 * (d.toNat : ℝ) ^ 2)
  have hK_S_nn : 0 ≤ K_S := by dsimp [K_S]; positivity
  have hK_q_nn : 0 ≤ K_q := by dsimp [K_q]; positivity
  have hremConst_eq : C_rem = C_br * (2 * A_p) ^ 4 * (K_S + K_q) := rfl
  have hpart1 : 4 * C_br * (2 * A_p) ^ 4 * ((remActive.card : ℝ) * ε ^ 4) ≤
      C_br * (2 * A_p) ^ 4 * K_S * ε ^ 2 * ((unitCubesMeeting d L R S).card : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hrem_card_ε4
      (by positivity : (0 : ℝ) ≤ 4 * C_br * (2 * A_p) ^ 4)
    dsimp only [K_S]
    linarith
  have hpart2 : C_br * (2 * A_p) ^ 4 * 64 * (7000 * (d.toNat : ℝ) ^ 2) * ε ^ 6 *
        (∑ B ∈ remActive, p.q W R B.sites) ≤
      C_br * (2 * A_p) ^ 4 * K_q * ε ^ 2 * p.q W R I_near := by
    have hq_nn := p.q_nonneg W R I_near
    have hm1 : ε ^ 6 * (∑ B ∈ remActive, p.q W R B.sites) ≤ ε ^ 2 * p.q W R I_near :=
      mul_le_mul hε6_2 hq_sum_le (Finset.sum_nonneg fun _ _ => p.q_nonneg _ _ _) (by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hm1
      (by positivity : (0 : ℝ) ≤ C_br * (2 * A_p) ^ 4 * K_q)
    dsimp only [K_q] at hm2 ⊢
    linarith
  have hextra1 : 0 ≤ C_br * (2 * A_p) ^ 4 * K_S * ε ^ 2 * p.q W R I_near :=
    mul_nonneg (by positivity) (p.q_nonneg W R I_near)
  have hextra2 : 0 ≤ C_br * (2 * A_p) ^ 4 * K_q * ε ^ 2 *
      ((unitCubesMeeting d L R S).card : ℝ) := by positivity
  rw [hremConst_eq]
  change (∑ B ∈ remActive, ∑ z ∈ B.sites, br z * p.siteTrace z) ≤
    (C_br * (2 * A_p) ^ 4 * (K_S + K_q) * ε ^ 2) *
      (p.q W R I_near + ((unitCubesMeeting d L R S).card : ℝ))
  linarith

/-- **Equation (15.1)** (`\label{g:eq:remove1}`) for arbitrary boundary sets `S`:
with constants `C = oneBodyLostConst d W.α κ_max` and `C' = oneBodyRemConst d W.α κ_max`
depending only on `(d, W.α, κ_max)` (independent of `W.n`, `W.s`, `R`, `L`, `S`, `I`, `p`),
whenever `R ^ 2 * μ ≤ κ_max`, `64 * 2 ^ p_exp * W.stop ≤ R`, and `I` has a box decomposition
with sides at least `2 ^ (-p_exp) * R`,
`\mathcal{T}_I(\chi_S \Gamma \chi_S, P) ≤ \mathcal{T}_I(\Gamma, P) + C * |{x ∈ I : v(x) < 4}| / R^d`
`+ C' * (W.stop / R)^2 * (q_{I ∩ {v < 9/2}} + #S)`. -/
theorem excess_cutoff_chiS_le (p : Pair d L) (W : Window)
    {R μ κ_max : ℝ} (hμ : R ^ 2 * μ ≤ κ_max)
    {q₀ : ℕ} {S I : Finset (Sites d L)}
    (decomp : BoxDecomposition d L q₀ I)
    (hstop_R : 64 * (2 : ℝ) ^ (oneBodyWhitneyExp d W.α κ_max) * (W.stop : ℝ) ≤ R)
    (hq₀_R : (1 / 2 : ℝ) ^ (oneBodyWhitneyExp d W.α κ_max) * R ≤ (q₀ : ℝ)) :
    (p.cutoff (chiS d R S I) (chiS_mem_Icc d R S I)).excess W R μ I ≤
      p.excess W R μ I +
        oneBodyLostConst d W.α κ_max * (((lostSites d R S I).card : ℝ) / R ^ d.toNat) +
        (oneBodyRemConst d W.α κ_max * ((W.stop : ℝ) / R) ^ 2) *
          (p.q W R (I.filter fun x => scaledDist R S x < 9 / 2) +
            ((unitCubesMeeting d L R S).card : ℝ)) := by
  let p_exp := oneBodyWhitneyExp d W.α κ_max
  have hp4 : 4 ≤ p_exp := Nat.le_add_right 4 _
  have hW_pos : 1 ≤ W.stop :=
    Nat.mul_pos (Nat.one_le_pow W.n 2 (by norm_num)) W.first
  have h2p_ge : (16 : ℝ) ≤ (2 : ℝ) ^ p_exp := by
    calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (2 : ℝ) ^ p_exp := pow_le_pow_right₀ (by norm_num) hp4
  have hstop_R' : 64 * (2 : ℝ) ^ p_exp * (W.stop : ℝ) ≤ R := hstop_R
  have hR_ge : 1024 ≤ R := by
    have h1 : (1 : ℝ) ≤ (W.stop : ℝ) := by exact_mod_cast hW_pos
    nlinarith
  have hR0 : 0 < R := by linarith
  have hR2 : 2 ≤ R := by linarith
  by_cases hSne : S.Nonempty
  · let m_top : ℕ := ⌊(1 / 2 : ℝ) ^ p_exp * R⌋₊
    have hm_top_pos : 1 ≤ m_top := by
      refine (Nat.one_le_floor_iff _).mpr ?_
      have h1 : (2 : ℝ) ^ p_exp ≤ R := by
        have hws : (1 : ℝ) ≤ (W.stop : ℝ) := by exact_mod_cast hW_pos
        nlinarith
      have hinv : (1 / 2 : ℝ) ^ p_exp * (2 : ℝ) ^ p_exp = 1 := by rw [← mul_pow]; norm_num
      nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p_exp by positivity]
    let k₀ : ℕ := Nat.log 2 m_top
    have hk₀_nat_lo : 2 ^ k₀ ≤ m_top := Nat.pow_log_le_self 2 (by omega)
    have hk₀_nat_hi : m_top < 2 ^ (k₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) m_top
    have hk₀_lo : (2 ^ k₀ : ℝ) ≤ (1 / 2 : ℝ) ^ p_exp * R := by
      calc (2 ^ k₀ : ℝ) ≤ (m_top : ℝ) := by exact_mod_cast hk₀_nat_lo
        _ ≤ (1 / 2 : ℝ) ^ p_exp * R := Nat.floor_le (by positivity)
    have hk₀_hi : (1 / 2 : ℝ) ^ p_exp * R < (2 ^ (k₀ + 1) : ℝ) := by
      have h1 : (1 / 2 : ℝ) ^ p_exp * R < (m_top : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : m_top + 1 ≤ 2 ^ (k₀ + 1) := hk₀_nat_hi
      have h2R : (m_top : ℝ) + 1 ≤ (2 ^ (k₀ + 1) : ℝ) := by exact_mod_cast h2
      linarith
    have h2k₀_q₀ : 2 ^ k₀ ≤ q₀ := hk₀_nat_lo.trans (Nat.floor_le_of_le hq₀_R)
    let k_min : ℕ := Nat.log 2 (4 * W.stop - 1) + 1
    have hk_min_lo : 4 * W.stop ≤ 2 ^ k_min := by
      have hlt : 4 * W.stop - 1 < 2 ^ k_min :=
        Nat.lt_pow_succ_log_self (by norm_num) (4 * W.stop - 1)
      omega
    have hk_min_hi : 2 ^ k_min ≤ 8 * W.stop := by
      have hle : 2 ^ Nat.log 2 (4 * W.stop - 1) ≤ 4 * W.stop - 1 :=
        Nat.pow_log_le_self 2 (by omega)
      have hexp : 2 ^ k_min = 2 * 2 ^ Nat.log 2 (4 * W.stop - 1) := by
        dsimp [k_min]; ring
      omega
    have hk_le : k_min ≤ k₀ := by
      have hlt_R : (2 ^ k_min : ℝ) < (2 ^ (k₀ + 1) : ℝ) := by
        have h1 : (2 ^ k_min : ℝ) ≤ 8 * (W.stop : ℝ) := by exact_mod_cast hk_min_hi
        have h2 : 8 * (W.stop : ℝ) ≤ (1 / 2 : ℝ) ^ p_exp * R := by
          have hinv : (1 / 2 : ℝ) ^ p_exp * (2 : ℝ) ^ p_exp = 1 := by rw [← mul_pow]; norm_num
          have hm := mul_le_mul_of_nonneg_left hstop_R'
            (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p_exp / 8)
          have hrew : (1 / 2 : ℝ) ^ p_exp / 8 * (64 * (2 : ℝ) ^ p_exp * (W.stop : ℝ)) =
              8 * (W.stop : ℝ) := by
            linear_combination (8 * (W.stop : ℝ)) * hinv
          linarith
        exact (h1.trans h2).trans_lt hk₀_hi
      have hlt_nat : 2 ^ k_min < 2 ^ (k₀ + 1) := by exact_mod_cast hlt_R
      have : k_min < k₀ + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt_nat
      omega
    obtain ⟨stopped, remBoxes, hst_disj, hrm_disj, hst_rm_disj, hunion_all,
      hstopped, _, hrem⟩ := whitney_decomposition_exists d hp4 hk_le hR2 hk₀_lo hk₀_hi
        S I (decomp.mono h2k₀_q₀)
    let ϑ := thetaS d R S I
    have hϑ : ∀ z, 0 ≤ ϑ z ∧ ϑ z ≤ Real.pi / 2 := thetaS_mem_Icc d R S I
    have hcos : ∀ z, Real.cos (ϑ z) ∈ Set.Icc (0 : ℝ) 1 := chiS_mem_Icc d R S I
    have hdisc := p.excess_cutoff_le_discrete W R μ I hϑ hcos
    let br (z : Sites d L) : ℝ :=
      2 * shiftUpGradSq d W R I ϑ z + R ^ 2 * μ * Real.sin (ϑ z) ^ 2
    let C_br : ℝ := 12000 * (d.toNat : ℝ) + 64 * max 0 κ_max
    have hC_br_pos : 0 < C_br := by
      have : 1 ≤ d.toNat := by cases d <;> decide
      dsimp [C_br]; positivity
    have hsplit_I :
        (∑ z ∈ I, br z * p.siteTrace z) =
          (∑ q ∈ stopped, ∑ z ∈ q.2.sites, br z * p.siteTrace z) +
          (∑ B ∈ remBoxes, ∑ z ∈ B.sites, br z * p.siteTrace z) := by
      rw [← hunion_all, Finset.sum_union hst_rm_disj,
        Finset.sum_biUnion hst_disj, Finset.sum_biUnion hrm_disj]
    have hp_small : C_br * (7000 * (d.toNat : ℝ) ^ 2) * ((1 / 2 : ℝ) ^ p_exp) ^ 2 ≤
        (W.α / 2) * (1 / 64 : ℝ) := by
      have hα_pos : 0 < W.α / 128 := by linarith [W.elliptic]
      have hp_ge : C_br * (7000 * (d.toNat : ℝ) ^ 2) / (W.α / 128) ≤ (p_exp : ℝ) := by
        dsimp only [p_exp, oneBodyWhitneyExp, C_br]
        have h1 := Nat.le_ceil
          ((12000 * (d.toNat : ℝ) + 64 * max 0 κ_max) * (7000 * (d.toNat : ℝ) ^ 2) / (W.α / 128))
        push_cast
        linarith
      have hpow_ge : (p_exp : ℝ) ≤ (2 : ℝ) ^ p_exp := nat_cast_le_two_pow p_exp
      have hsq_le : ((1 / 2 : ℝ) ^ p_exp) ^ 2 ≤ ((2 : ℝ) ^ p_exp)⁻¹ := by
        have h0 : 0 ≤ (1 / 2 : ℝ) ^ p_exp := by positivity
        have h1 : (1 / 2 : ℝ) ^ p_exp ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hsq : ((1 / 2 : ℝ) ^ p_exp) ^ 2 ≤ (1 / 2 : ℝ) ^ p_exp := by nlinarith
        simpa [one_div, inv_pow] using hsq
      have hprod_le : C_br * (7000 * (d.toNat : ℝ) ^ 2) ≤ (2 : ℝ) ^ p_exp * (W.α / 128) := by
        have := (div_le_iff₀ hα_pos).mp (hp_ge.trans hpow_ge)
        linarith
      calc C_br * (7000 * (d.toNat : ℝ) ^ 2) * ((1 / 2 : ℝ) ^ p_exp) ^ 2
          ≤ ((2 : ℝ) ^ p_exp * (W.α / 128)) * ((2 : ℝ) ^ p_exp)⁻¹ :=
            mul_le_mul hprod_le hsq_le (sq_nonneg _) (by positivity)
        _ = (W.α / 2) * (1 / 64 : ℝ) := by
            have hne : (2 : ℝ) ^ p_exp ≠ 0 := by positivity
            field_simp [hne]; ring
    have hstopped_total := p.excess_cutoff_stopped_le W hR0 hμ hp4 hk_le hk_min_lo
      (by simpa using hk₀_lo) hk₀_hi hp_small hst_disj hstopped
    have hrm_sub : ∀ B ∈ remBoxes, B.sites ⊆ I := fun B hB => by
      rw [← hunion_all]
      exact (Finset.subset_biUnion_of_mem TorBox.sites hB).trans Finset.subset_union_right
    have hrem_total := p.excess_cutoff_rem_le W hR_ge hμ hp4 hk_le hstop_R'
      hk_min_lo hk_min_hi hk₀_hi hSne hrm_disj hrm_sub hrem
    change (∑ z ∈ I, br z * p.siteTrace z) = _ at hsplit_I
    rw [hsplit_I] at hdisc
    change (∑ q ∈ stopped, ∑ z ∈ q.2.sites, br z * p.siteTrace z) ≤
      oneBodyLostConst d W.α κ_max * (((lostSites d R S I).card : ℝ) / R ^ d.toNat) +
        (W.α / 2) * p.weightedQ W R I
          (fun x y => max (Real.sin (ϑ x) ^ 2) (Real.sin (ϑ y) ^ 2)) at hstopped_total
    change (∑ B ∈ remBoxes, ∑ z ∈ B.sites, br z * p.siteTrace z) ≤
      (oneBodyRemConst d W.α κ_max * ((W.stop : ℝ) / R) ^ 2) *
        (p.q W R (I.filter fun x => scaledDist R S x < 9 / 2) +
          ((unitCubesMeeting d L R S).card : ℝ)) at hrem_total
    change (p.cutoff (chiS d R S I) (chiS_mem_Icc d R S I)).excess W R μ I -
      p.excess W R μ I ≤ _ at hdisc
    linarith [hdisc, hstopped_total, hrem_total]
  · -- Empty S (`S = ∅`)
    have hemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    subst hemp
    rw [p.excess_cutoff_chiS_empty W R μ I]
    have h1 : 0 ≤ oneBodyLostConst d W.α κ_max *
        (((lostSites d R ∅ I).card : ℝ) / R ^ d.toNat) := by
      unfold oneBodyLostConst; positivity
    have h2 : 0 ≤ (oneBodyRemConst d W.α κ_max * ((W.stop : ℝ) / R) ^ 2) *
        (p.q W R (I.filter fun x => scaledDist R ∅ x < 9 / 2) +
          ((unitCubesMeeting d L R ∅).card : ℝ)) := by
      refine mul_nonneg ?_ (add_nonneg (p.q_nonneg _ _ _) (Nat.cast_nonneg _))
      unfold oneBodyRemConst
      positivity
    linarith

/-- **Equation (15.1)** (`\label{g:eq:remove1}`) with the inner collar `I₅ = Pair.innerStrip d R I`
of Proposition 15.1(c), whenever every point of `S` lies within distance `R / 2` of `Iᶜ`
(in particular whenever `S ⊆ Iᶜ` or `S ⊆ rim d I`). -/
theorem excess_cutoff_chiS_innerStrip_le (p : Pair d L) (W : Window)
    {R μ κ_max : ℝ} (hμ : R ^ 2 * μ ≤ κ_max)
    {q₀ : ℕ} {S I : Finset (Sites d L)}
    (hS : S ⊆ thicken d (R / 2) Iᶜ)
    (decomp : BoxDecomposition d L q₀ I)
    (hstop_R : 64 * (2 : ℝ) ^ (oneBodyWhitneyExp d W.α κ_max) * (W.stop : ℝ) ≤ R)
    (hq₀_R : (1 / 2 : ℝ) ^ (oneBodyWhitneyExp d W.α κ_max) * R ≤ (q₀ : ℝ)) :
    (p.cutoff (chiS d R S I) (chiS_mem_Icc d R S I)).excess W R μ I ≤
      p.excess W R μ I +
        oneBodyLostConst d W.α κ_max * (((lostSites d R S I).card : ℝ) / R ^ d.toNat) +
        (oneBodyRemConst d W.α κ_max * ((W.stop : ℝ) / R) ^ 2) *
          (p.q W R (innerStrip d R I) + ((unitCubesMeeting d L R S).card : ℝ)) := by
  have hW_pos : 1 ≤ W.stop :=
    Nat.mul_pos (Nat.one_le_pow W.n 2 (by norm_num)) W.first
  have hp4 : 4 ≤ oneBodyWhitneyExp d W.α κ_max := Nat.le_add_right 4 _
  have h2p_ge : (16 : ℝ) ≤ (2 : ℝ) ^ (oneBodyWhitneyExp d W.α κ_max) :=
    (show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) hp4
  have hR0 : 0 < R := by
    have h1 : (1 : ℝ) ≤ (W.stop : ℝ) := by exact_mod_cast hW_pos
    nlinarith
  by_cases hSne : S.Nonempty
  · have hsub_I5 : (I.filter fun x => scaledDist R S x < 9 / 2) ⊆ innerStrip d R I := by
      intro x hx
      obtain ⟨hxI, hv_lt⟩ := Finset.mem_filter.mp hx
      obtain ⟨z, hzS, hzeq⟩ := exists_mem_siteDist hSne x
      rw [scaledDist_eq_div hSne, ← hzeq, div_lt_iff₀ hR0] at hv_lt
      obtain ⟨_, y, hyIc, hzy⟩ := Finset.mem_filter.mp (hS hzS)
      refine Finset.mem_inter.mpr ⟨hxI, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hyIc, ?_⟩⟩
      have htr : (torusMaxDist x y : ℝ) ≤ (torusMaxDist x z : ℝ) + (torusMaxDist z y : ℝ) := by
        exact_mod_cast torusMaxDist_triangle_removal x z y
      linarith
    have hmain := p.excess_cutoff_chiS_le W hμ decomp hstop_R hq₀_R (S := S)
    have hq_le := p.q_mono_removal W R hsub_I5
    have hrem_nn : 0 ≤ oneBodyRemConst d W.α κ_max * ((W.stop : ℝ) / R) ^ 2 := by
      unfold oneBodyRemConst; positivity
    have hmul_q := mul_le_mul_of_nonneg_left
      (add_le_add_right hq_le ((unitCubesMeeting d L R S).card : ℝ)) hrem_nn
    linarith [hmain, hmul_q]
  · have hemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    subst hemp
    rw [p.excess_cutoff_chiS_empty W R μ I]
    have h1 : 0 ≤ oneBodyLostConst d W.α κ_max *
        (((lostSites d R ∅ I).card : ℝ) / R ^ d.toNat) := by
      unfold oneBodyLostConst; positivity
    have h2 : 0 ≤ (oneBodyRemConst d W.α κ_max * ((W.stop : ℝ) / R) ^ 2) *
        (p.q W R (innerStrip d R I) + ((unitCubesMeeting d L R ∅).card : ℝ)) := by
      refine mul_nonneg ?_ (add_nonneg (p.q_nonneg _ _ _) (Nat.cast_nonneg _))
      unfold oneBodyRemConst; positivity
    linarith

lemma subset_thicken_compl_of_subset_rim_or_compl {R : ℝ} (hR : 2 ≤ R)
    {S I : Finset (Sites d L)} (hS : S ⊆ rim d I ∪ Iᶜ) :
    S ⊆ thicken d (R / 2) Iᶜ := by
  intro z hz
  rcases Finset.mem_union.mp (hS hz) with hrim | hcompl
  · rcases Finset.mem_image.mp hrim with ⟨e, he, rfl⟩
    obtain ⟨he_prod, hadj⟩ := Finset.mem_filter.mp he
    obtain ⟨_, hy_compl⟩ := Finset.mem_product.mp he_prod
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2, hy_compl, ?_⟩
    have hd1 : (torusMaxDist e.1 e.2 : ℝ) ≤ 1 := by
      exact_mod_cast torusMaxDist_le_one_of_adj_removal hadj
    linarith
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hcompl, ?_⟩
    rw [torusMaxDist_self_removal, Nat.cast_zero]
    linarith

end Pair

end WeakExchange
