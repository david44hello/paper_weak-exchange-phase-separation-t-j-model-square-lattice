-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Model
public import HubbardCoexistence.Phys.Boxes
import Mathlib

/-!
# Relative discrete edge-isoperimetric inequality in a lattice cube

For any subset of a finite lattice cube `Q = c + [0, N)^d`, the number of nearest-neighbor
edges internal to `Q` that cross between the subset and its complement in `Q` is at least
`c_d * min(|Q ∩ S|, |Q \ S|)^((d - 1) / d)`, with `c_d > 0` depending only on `d`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open HubbardCoexistence.Phys
open scoped BigOperators

/-- Number of nearest-neighbor edges internal to `Q` (counted once per positive coordinate step)
that have one endpoint in `S` and one endpoint outside `S`. -/
def boxInternalBoundary {d : ℕ} (Q S : Finset (Fin d → ℤ)) : ℕ :=
  ∑ j : Fin d, (Q.filter fun x =>
    x + Pi.single j 1 ∈ Q ∧
      ((x ∈ S ∧ x + Pi.single j 1 ∉ S) ∨ (x ∉ S ∧ x + Pi.single j 1 ∈ S))).card

lemma boxInternalBoundary_inter {d : ℕ} (Q S : Finset (Fin d → ℤ)) :
    boxInternalBoundary Q (Q ∩ S) = boxInternalBoundary Q S := by
  unfold boxInternalBoundary
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_inter]
  tauto

lemma boxInternalBoundary_sdiff {d : ℕ} (Q S : Finset (Fin d → ℤ)) :
    boxInternalBoundary Q (Q \ S) = boxInternalBoundary Q S := by
  unfold boxInternalBoundary
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  tauto

private abbrev originCube (d N : ℕ) : Finset (Fin d → ℤ) :=
  latBox (0 : Fin d → ℤ) fun _ => N

private lemma mem_originCube {d N : ℕ} {x : Fin d → ℤ} :
    x ∈ originCube d N ↔ ∀ j : Fin d, 0 ≤ x j ∧ x j < (N : ℤ) := by
  simp [originCube, latBox, Fintype.mem_piFinset, Finset.mem_Ico]

private lemma card_originCube (d N : ℕ) : (originCube d N).card = N ^ d := by
  unfold originCube latBox
  simp only [Pi.zero_apply, zero_add]
  rw [Fintype.card_piFinset_const, Int.card_Ico]
  simp

/-- Along an integer path between `a` and `b`, a predicate that holds at `a` and fails at `b`
changes truth value across at least one unit step strictly inside `[min a b, max a b]`. -/
private lemma nat_path_flip (P : ℕ → Prop) {a b : ℕ} (ha : P a) (hb : ¬ P b) :
    ∃ t < max a b, (P t ∧ ¬ P (t + 1)) ∨ (¬ P t ∧ P (t + 1)) := by
  by_contra hno
  push Not at hno
  have hiff : ∀ t < max a b, P t ↔ P (t + 1) := by
    intro t ht
    obtain ⟨h1, h2⟩ := hno t ht
    exact ⟨fun hp => h1 hp,
      fun hp1 => Classical.byContradiction fun hnp => h2 hnp hp1⟩
  have hall : ∀ k ≤ max a b, (P k ↔ P 0) := by
    intro k hk
    induction k with
    | zero => exact Iff.rfl
    | succ k ih =>
      have hk' : k < max a b := by omega
      exact (hiff k hk').symm.trans (ih (by omega))
  have ha0 := (hall a (le_max_left a b)).mp ha
  have hb0 := (hall b (le_max_right a b)).mpr ha0
  exact hb hb0

private lemma one_le_boundary_d1 {N : ℕ} {S : Finset (Fin 1 → ℤ)}
    (hsub : S ⊆ originCube 1 N) (hpos : 0 < S.card) (hlt : S.card < N) :
    1 ≤ boxInternalBoundary (originCube 1 N) S := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have hlt' : S.card < (originCube 1 N).card := by rw [card_originCube, pow_one]; exact hlt
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by
    have := Finset.card_sdiff_of_subset hsub
    omega : 0 < (originCube 1 N \ S).card)
  rw [Finset.mem_sdiff] at hy
  have hxB := (mem_originCube.mp (hsub hx)) 0
  have hyB := (mem_originCube.mp hy.1) 0
  let a : ℕ := (x 0).toNat
  let b : ℕ := (y 0).toNat
  have ha_lt : a < N := by dsimp [a]; omega
  have hb_lt : b < N := by dsimp [b]; omega
  have hxa : x = fun _ => (a : ℤ) := by
    funext i; rw [Fin.eq_zero i]; dsimp [a]; omega
  have hyb : y = fun _ => (b : ℤ) := by
    funext i; rw [Fin.eq_zero i]; dsimp [b]; omega
  obtain ⟨t, ht, hflip⟩ := nat_path_flip (fun k : ℕ => (fun _ : Fin 1 => (k : ℤ)) ∈ S)
    (hxa ▸ hx) (hyb ▸ hy.2)
  have htN : t + 1 < N := by have := max_lt ha_lt hb_lt; omega
  unfold boxInternalBoundary
  rw [Fin.sum_univ_one]
  refine Finset.card_pos.mpr ⟨fun _ => (t : ℤ), ?_⟩
  rw [Finset.mem_filter]
  have hstep : (fun _ : Fin 1 => (t : ℤ)) + Pi.single 0 1 = (fun _ : Fin 1 => ((t + 1 : ℕ) : ℤ)) := by
    funext i; rw [Fin.eq_zero i]; simp
  refine ⟨mem_originCube.mpr fun i => ⟨by omega, by exact_mod_cast (by omega : t < N)⟩, ?_, ?_⟩
  · rw [hstep]
    exact mem_originCube.mpr fun i => ⟨by omega, by exact_mod_cast htN⟩
  · rwa [hstep]

private def consZ (d : ℕ) (t : ℤ) (y : Fin d → ℤ) : Fin (d + 1) → ℤ :=
  Fin.cons (α := fun _ => ℤ) t y

private lemma consZ_inj (d : ℕ) {t t' : ℤ} {y y' : Fin d → ℤ}
    (h : consZ d t y = consZ d t' y') : t = t' ∧ y = y' :=
  ⟨congrFun h 0, funext fun i => congrFun h i.succ⟩

private lemma consZ_eta (d : ℕ) (x : Fin (d + 1) → ℤ) :
    consZ d (x 0) (fun i => x i.succ) = x := by
  funext i; refine Fin.cases rfl (fun _ => rfl) i

private lemma consZ_add_zero (d : ℕ) (t : ℤ) (y : Fin d → ℤ) :
    consZ d t y + Pi.single 0 1 = consZ d (t + 1) y := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [consZ]
  · simp [consZ]

private lemma consZ_add_succ (d : ℕ) (t : ℤ) (y : Fin d → ℤ) (j : Fin d) :
    consZ d t y + Pi.single j.succ 1 = consZ d t (y + Pi.single j 1) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [consZ]
  · simp only [Pi.add_apply, consZ, Fin.cons_succ]
    congr 1
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [Pi.single_eq_of_ne hkj, Pi.single_eq_of_ne (fun h => hkj (Fin.succ_injective _ h))]

private lemma mem_originCube_consZ {d N : ℕ} {t : ℤ} {y : Fin d → ℤ} :
    consZ d t y ∈ originCube (d + 1) N ↔ (0 ≤ t ∧ t < (N : ℤ)) ∧ y ∈ originCube d N := by
  rw [mem_originCube, mem_originCube, Fin.forall_fin_succ]
  rfl

private lemma card_originCube_slices (d N : ℕ) (P : (Fin (d + 1) → ℤ) → Prop)
    [DecidablePred P] :
    ((originCube (d + 1) N).filter P).card =
      ∑ t ∈ Finset.Ico (0 : ℤ) (N : ℤ),
        ((originCube d N).filter fun y => P (consZ d t y)).card := by
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun (q : Σ _ : ℤ, Fin d → ℤ) _ => consZ d q.1 q.2) ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter] at hq
    rw [Finset.mem_filter, mem_originCube_consZ]
    exact ⟨⟨hq.1, hq.2.1⟩, hq.2.2⟩
  · rintro ⟨t, y⟩ _ ⟨t', y'⟩ _ h
    obtain ⟨h1, h2⟩ := consZ_inj d h
    subst h1 h2; rfl
  · intro x hx
    rw [Finset.mem_filter, ← consZ_eta d x, mem_originCube_consZ] at hx
    refine ⟨⟨x 0, fun i => x i.succ⟩, ?_, consZ_eta d x⟩
    rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter]
    exact ⟨hx.1.1, hx.1.2, hx.2⟩

private def sliceZ (d N : ℕ) (S : Finset (Fin (d + 1) → ℤ)) (t : ℤ) : Finset (Fin d → ℤ) :=
  (originCube d N).filter fun y => consZ d t y ∈ S

private lemma sliceZ_subset (d N : ℕ) (S : Finset (Fin (d + 1) → ℤ)) (t : ℤ) :
    sliceZ d N S t ⊆ originCube d N :=
  Finset.filter_subset _ _

private lemma mem_sliceZ {d N : ℕ} {S : Finset (Fin (d + 1) → ℤ)} {t : ℤ} {y : Fin d → ℤ}
    (hy : y ∈ originCube d N) :
    y ∈ sliceZ d N S t ↔ consZ d t y ∈ S := by
  simp [sliceZ, hy]

private lemma card_eq_sum_sliceZ {d N : ℕ} {S : Finset (Fin (d + 1) → ℤ)}
    (hS : S ⊆ originCube (d + 1) N) :
    S.card = ∑ t ∈ Finset.Ico (0 : ℤ) (N : ℤ), (sliceZ d N S t).card := by
  have h := card_originCube_slices d N (fun x => x ∈ S)
  have heq : (originCube (d + 1) N).filter (· ∈ S) = S := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun hx => hx.2, fun hx => ⟨hS hx, hx⟩⟩
  rw [heq] at h
  exact h

private def dir0Boundary (d N : ℕ) (S : Finset (Fin (d + 1) → ℤ)) : ℕ :=
  ((originCube (d + 1) N).filter fun x =>
    x + Pi.single 0 1 ∈ originCube (d + 1) N ∧
      ((x ∈ S ∧ x + Pi.single 0 1 ∉ S) ∨ (x ∉ S ∧ x + Pi.single 0 1 ∈ S))).card

private lemma boundary_succ (d N : ℕ) (S : Finset (Fin (d + 1) → ℤ)) :
    boxInternalBoundary (originCube (d + 1) N) S =
      (∑ t ∈ Finset.Ico (0 : ℤ) (N : ℤ),
        boxInternalBoundary (originCube d N) (sliceZ d N S t)) + dir0Boundary d N S := by
  unfold boxInternalBoundary
  rw [Fin.sum_univ_succ, add_comm]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [card_originCube_slices d N]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_Ico] at ht
  congr 1
  ext y
  simp only [Finset.mem_filter, consZ_add_succ, mem_originCube_consZ, ht, and_self, true_and]
  by_cases hy : y ∈ originCube d N
  · by_cases hy' : y + Pi.single j 1 ∈ originCube d N
    · simp [hy, hy', mem_sliceZ hy, mem_sliceZ hy']
    · simp [hy, hy']
  · simp [hy]

private lemma sliceZ_sub_le (d N : ℕ) (S : Finset (Fin (d + 1) → ℤ))
    {a b : ℤ} (ha : a ∈ Finset.Ico (0 : ℤ) (N : ℤ)) (hb : b ∈ Finset.Ico (0 : ℤ) (N : ℤ)) :
    (sliceZ d N S a).card ≤ (sliceZ d N S b).card + dir0Boundary d N S := by
  rw [Finset.mem_Ico] at ha hb
  have hex : ∀ y : Fin d → ℤ, ∃ t : ℕ,
      y ∈ sliceZ d N S a \ sliceZ d N S b →
        t + 1 < N ∧
        ((consZ d (t : ℤ) y ∈ S ∧ consZ d ((t + 1 : ℕ) : ℤ) y ∉ S) ∨
         (consZ d (t : ℤ) y ∉ S ∧ consZ d ((t + 1 : ℕ) : ℤ) y ∈ S)) := by
    intro y
    by_cases hy : y ∈ sliceZ d N S a \ sliceZ d N S b
    · rw [Finset.mem_sdiff] at hy
      have hyB : y ∈ originCube d N := sliceZ_subset d N S a hy.1
      rw [mem_sliceZ hyB, mem_sliceZ hyB] at hy
      have ha' : consZ d ((a.toNat : ℕ) : ℤ) y ∈ S := by
        rw [Int.toNat_of_nonneg ha.1]; exact hy.1
      have hb' : consZ d ((b.toNat : ℕ) : ℤ) y ∉ S := by
        rw [Int.toNat_of_nonneg hb.1]; exact hy.2
      obtain ⟨t, ht, hflip⟩ := nat_path_flip (fun k : ℕ => consZ d (k : ℤ) y ∈ S) ha' hb'
      have htN : t + 1 < N := by
        have h1 : a.toNat < N := by omega
        have h2 : b.toNat < N := by omega
        have := max_lt h1 h2
        omega
      exact ⟨t, fun _ => ⟨htN, hflip⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose T hT using hex
  have h1 : (sliceZ d N S a \ sliceZ d N S b).card ≤ dir0Boundary d N S := by
    unfold dir0Boundary
    refine Finset.card_le_card_of_injOn (fun y => consZ d (T y : ℤ) y) ?_ ?_
    · intro y hy
      have hy' := Finset.mem_coe.mp hy
      have hyB : y ∈ originCube d N := sliceZ_subset d N S a (Finset.mem_sdiff.mp hy').1
      obtain ⟨htN, hflip⟩ := hT y hy'
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩)
      · exact mem_originCube_consZ.mpr ⟨⟨by omega, by exact_mod_cast (by omega : T y < N)⟩, hyB⟩
      · rw [consZ_add_zero]
        exact mem_originCube_consZ.mpr ⟨⟨by omega, by exact_mod_cast htN⟩, hyB⟩
      · rw [consZ_add_zero]
        exact_mod_cast hflip
    · intro y _ y' _ h
      exact (consZ_inj d h).2
  have h2 := Finset.card_sdiff_add_card_inter (sliceZ d N S a) (sliceZ d N S b)
  have h3 := Finset.card_le_card
    (Finset.inter_subset_right (s₁ := sliceZ d N S a) (s₂ := sliceZ d N S b))
  omega

private lemma exists_root (d : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ R : ℝ, 0 < R ∧ R ^ d * R = A ∧ A ^ (1 - 1 / ((d + 1 : ℕ) : ℝ)) = R ^ d := by
  have hR : 0 < A ^ (((d + 1 : ℕ) : ℝ)⁻¹) := Real.rpow_pos_of_pos hA _
  have hRA : (A ^ (((d + 1 : ℕ) : ℝ)⁻¹)) ^ d * A ^ (((d + 1 : ℕ) : ℝ)⁻¹) = A := by
    rw [← pow_succ]
    exact Real.rpow_inv_natCast_pow hA.le (Nat.succ_ne_zero d)
  refine ⟨A ^ (((d + 1 : ℕ) : ℝ)⁻¹), hR, hRA, ?_⟩
  rw [Real.rpow_sub hA, Real.rpow_one, one_div, div_eq_iff hR.ne']
  exact hRA.symm

private lemma rpow_slice (d : ℕ) (hd : 1 ≤ d) (x R : ℝ) (hx : 0 ≤ x) (hR : 0 < R)
    (hxR : x ≤ 2 * R ^ d) : x * (2 * R)⁻¹ ≤ x ^ (1 - 1 / (d : ℝ)) := by
  have hd0 : d ≠ 0 := by omega
  have h2R : 0 < 2 * R := by linarith
  rcases eq_or_lt_of_le hx with h0 | hpos
  · rw [← h0, zero_mul]
    exact Real.rpow_nonneg (le_refl 0) _
  have hroot : x ^ ((d : ℝ)⁻¹) ≤ 2 * R := by
    have h1 : x ≤ (2 * R) ^ d := by
      refine le_trans hxR ?_
      rw [mul_pow]
      have h2 : (2 : ℝ) ≤ 2 ^ d := by
        calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
      exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hR.le d)
    have h3 := Real.rpow_le_rpow hx h1 (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) d))
    rw [Real.pow_rpow_inv_natCast h2R.le hd0] at h3
    exact h3
  rw [Real.rpow_sub hpos, Real.rpow_one, one_div, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hx (Real.rpow_pos_of_pos hpos _) hroot

private lemma iso_step_box (d N : ℕ) (hd : 1 ≤ d) (c : ℝ) (hc : 0 < c)
    (IH : ∀ S : Finset (Fin d → ℤ), S ⊆ originCube d N → 0 < S.card → 2 * S.card ≤ N ^ d →
      c * (S.card : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ (boxInternalBoundary (originCube d N) S : ℝ))
    (S : Finset (Fin (d + 1) → ℤ)) (hsub : S ⊆ originCube (d + 1) N)
    (hS0 : 0 < S.card) (hS : 2 * S.card ≤ N ^ (d + 1)) :
    min (1 / 8) (c / 6) * (S.card : ℝ) ^ (1 - 1 / ((d + 1 : ℕ) : ℝ)) ≤
      (boxInternalBoundary (originCube (d + 1) N) S : ℝ) := by
  have hNpos_nat : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, zero_pow (Nat.succ_ne_zero d)] at hS
    omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos_nat
  obtain ⟨R, hR, hRA, hRpow⟩ := exists_root d (S.card : ℝ) (Nat.cast_pos.mpr hS0)
  rw [hRpow]
  have hS' : 2 * (S.card : ℝ) ≤ (N : ℝ) ^ d * (N : ℝ) := by
    rw [← pow_succ]
    exact_mod_cast hS
  have hRN_root : R ≤ (N : ℝ) := by
    refine le_of_pow_le_pow_left₀ (Nat.succ_ne_zero d) hNpos.le ?_
    rw [Nat.succ_eq_add_one, pow_succ, pow_succ, hRA]
    linarith
  have hRd : 0 < R ^ d := pow_pos hR d
  have hRN : R ^ d ≤ (N : ℝ) ^ d := pow_le_pow_left₀ hR.le hRN_root d
  let I : Finset ℤ := Finset.Ico (0 : ℤ) (N : ℤ)
  have hIcard : (I.card : ℝ) = (N : ℝ) := by
    dsimp [I]; rw [Int.card_Ico]; simp
  have hsum : (S.card : ℝ) = ∑ t ∈ I, ((sliceZ d N S t).card : ℝ) := by
    rw [card_eq_sum_sliceZ hsub, Nat.cast_sum]
  have hbb : (boxInternalBoundary (originCube (d + 1) N) S : ℝ) =
      (∑ t ∈ I, (boxInternalBoundary (originCube d N) (sliceZ d N S t) : ℝ)) +
        (dir0Boundary d N S : ℝ) := by
    rw [boundary_succ d N S, Nat.cast_add, Nat.cast_sum]
  rw [hbb]
  by_cases hcase : ∃ a ∈ I, ∃ b ∈ I,
      ((sliceZ d N S b).card : ℝ) + R ^ d / 8 ≤ ((sliceZ d N S a).card : ℝ)
  · obtain ⟨a, ha, b, hb, hab⟩ := hcase
    have h1 : ((sliceZ d N S a).card : ℝ) ≤
        ((sliceZ d N S b).card : ℝ) + (dir0Boundary d N S : ℝ) := by
      exact_mod_cast sliceZ_sub_le d N S ha hb
    have h2 : min (1 / 8) (c / 6) * R ^ d ≤ 1 / 8 * R ^ d :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hRd.le
    have h3 : 0 ≤ ∑ t ∈ I, (boxInternalBoundary (originCube d N) (sliceZ d N S t) : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hflat : ∀ a ∈ I, ∀ b ∈ I,
        ((sliceZ d N S a).card : ℝ) ≤ ((sliceZ d N S b).card : ℝ) + R ^ d / 8 := by
      intro a ha b hb
      by_contra h
      exact hcase ⟨a, ha, b, hb, (not_le.mp h).le⟩
    have hbd : ∀ a ∈ I,
        (N : ℝ) * ((sliceZ d N S a).card : ℝ) ≤ (S.card : ℝ) + (N : ℝ) * (R ^ d / 8) := by
      intro a ha
      have h := Finset.sum_le_sum fun b hb => hflat a ha b hb
      rw [Finset.sum_add_distrib, ← hsum, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul, hIcard] at h
      exact h
    have hprod1 : R ^ d * R ≤ R ^ d * (N : ℝ) := mul_le_mul_of_nonneg_left hRN_root hRd.le
    have hprod2 : (N : ℝ) * R ^ d ≤ (N : ℝ) * (N : ℝ) ^ d :=
      mul_le_mul_of_nonneg_left hRN hNpos.le
    have hup1 : ∀ a ∈ I, ((sliceZ d N S a).card : ℝ) ≤ 2 * R ^ d := by
      intro a ha
      have h := hbd a ha
      rw [← hRA] at h
      refine le_of_mul_le_mul_left ?_ hNpos
      linarith
    have hup2 : ∀ a ∈ I, ((sliceZ d N S a).card : ℝ) ≤ 3 / 4 * (N : ℝ) ^ d := by
      intro a ha
      have h := hbd a ha
      refine le_of_mul_le_mul_left ?_ hNpos
      linarith
    let q : ℝ := (2 * R)⁻¹
    have hq0 : 0 < q := inv_pos.mpr (by linarith)
    have hq1 : q * (2 * R) = 1 := inv_mul_cancel₀ (by linarith)
    have hcq : 0 ≤ c * q := mul_nonneg hc.le hq0.le
    have hslice : ∀ a ∈ I,
        c * q / 3 * ((sliceZ d N S a).card : ℝ) ≤
          (boxInternalBoundary (originCube d N) (sliceZ d N S a) : ℝ) := by
      intro a ha
      have hsub_a := sliceZ_subset d N S a
      rcases Nat.eq_zero_or_pos (sliceZ d N S a).card with h0 | hpos
      · rw [h0, Nat.cast_zero, mul_zero]
        exact Nat.cast_nonneg _
      have hposR : (0 : ℝ) < ((sliceZ d N S a).card : ℝ) := Nat.cast_pos.mpr hpos
      by_cases h2 : 2 * (sliceZ d N S a).card ≤ N ^ d
      · have h3 := IH _ hsub_a hpos h2
        have h4 := rpow_slice d hd _ R hposR.le hR (hup1 a ha)
        change ((sliceZ d N S a).card : ℝ) * q ≤ _ at h4
        have h5 := mul_le_mul_of_nonneg_left h4 hc.le
        have h6 := mul_nonneg hcq hposR.le
        linarith
      · have hle : (sliceZ d N S a).card ≤ N ^ d := by
          have := Finset.card_le_card hsub_a
          rwa [card_originCube] at this
        let Sc := originCube d N \ sliceZ d N S a
        have hcc : Sc.card = N ^ d - (sliceZ d N S a).card := by
          dsimp [Sc]
          rw [Finset.card_sdiff_of_subset hsub_a, card_originCube]
        have hccR : (Sc.card : ℝ) = (N : ℝ) ^ d - ((sliceZ d N S a).card : ℝ) := by
          rw [hcc, Nat.cast_sub hle, Nat.cast_pow]
        have hlt : (sliceZ d N S a).card < N ^ d := by
          have h : ((sliceZ d N S a).card : ℝ) < (N : ℝ) ^ d := by
            have := hup2 a ha
            have hNd_pos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos hNpos d
            linarith
          exact_mod_cast h
        have hbig : (N : ℝ) ^ d < 2 * ((sliceZ d N S a).card : ℝ) := by
          exact_mod_cast not_le.mp h2
        have h3 := IH Sc Finset.sdiff_subset (by omega) (by omega)
        rw [boxInternalBoundary_sdiff] at h3
        have hu1 := hup1 a ha
        have hu2 := hup2 a ha
        have h4 := rpow_slice d hd (Sc.card : ℝ) R (Nat.cast_nonneg _) hR
          (by rw [hccR]; linarith)
        change (Sc.card : ℝ) * q ≤ _ at h4
        have h5 := mul_le_mul_of_nonneg_left h4 hc.le
        have h7 : ((sliceZ d N S a).card : ℝ) ≤ 3 * (Sc.card : ℝ) := by
          rw [hccR]; linarith
        have h6 := mul_le_mul_of_nonneg_left h7 hcq
        linarith
    have htot := Finset.sum_le_sum hslice
    rw [← Finset.mul_sum, ← hsum] at htot
    have hval : c * q / 3 * (S.card : ℝ) = c / 6 * R ^ d := by
      calc c * q / 3 * (S.card : ℝ) = c * q / 3 * (R ^ d * R) := by rw [hRA]
        _ = c / 6 * R ^ d * (q * (2 * R)) := by ring
        _ = c / 6 * R ^ d := by rw [hq1, mul_one]
    have h2 : min (1 / 8) (c / 6) * R ^ d ≤ c / 6 * R ^ d :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hRd.le
    have hout : (0 : ℝ) ≤ (dir0Boundary d N S : ℝ) := Nat.cast_nonneg _
    linarith

private lemma originCube_isoperimetric_half (d : ℕ) (hd : 1 ≤ d) :
    ∃ c_d : ℝ, 0 < c_d ∧
      ∀ (N : ℕ) (S : Finset (Fin d → ℤ)),
        S ⊆ originCube d N → 0 < S.card → 2 * S.card ≤ N ^ d →
          c_d * (S.card : ℝ) ^ (1 - 1 / (d : ℝ)) ≤
            (boxInternalBoundary (originCube d N) S : ℝ) := by
  induction d, hd using Nat.le_induction with
  | base =>
    refine ⟨1, one_pos, fun N S hsub h0 h2 => ?_⟩
    rw [pow_one] at h2
    have hb := one_le_boundary_d1 hsub h0 (by omega)
    have he : (1 : ℝ) - 1 / ((1 : ℕ) : ℝ) = 0 := by norm_num
    rw [he, Real.rpow_zero, one_mul]
    exact_mod_cast hb
  | succ d hd ih =>
    obtain ⟨c, hc, IH⟩ := ih
    refine ⟨min (1 / 8) (c / 6), lt_min (by norm_num) (by positivity),
      fun N S hsub h0 h2 => ?_⟩
    exact iso_step_box d N hd c hc (IH N) S hsub h0 h2

private lemma latBox_translate_boundary {d : ℕ} (c : Fin d → ℤ) (N : ℕ)
    (S : Finset (Fin d → ℤ)) :
    let Q := latBox c fun _ => N
    let S₀ := (originCube d N).filter fun x => x + c ∈ S
    (Q.filter (· ∈ S)).card = S₀.card ∧
    (Q.filter (· ∉ S)).card = (originCube d N \ S₀).card ∧
    boxInternalBoundary Q S = boxInternalBoundary (originCube d N) S₀ := by
  intro Q S₀
  have hmemQ : ∀ x : Fin d → ℤ, x + c ∈ Q ↔ x ∈ originCube d N := by
    intro x
    simp only [Q, originCube, latBox, Fintype.mem_piFinset, Finset.mem_Ico, Pi.add_apply,
      Pi.zero_apply, zero_add]
    exact forall_congr' fun j => ⟨fun h => ⟨by linarith, by linarith⟩,
      fun h => ⟨by linarith, by linarith⟩⟩
  have hcard1 : (Q.filter (· ∈ S)).card = S₀.card := by
    symm
    refine Finset.card_bij (fun x _ => x + c) (fun x hx => ?_)
      (fun _ _ _ _ h => add_right_cancel h) (fun y hy => ?_)
    · rw [Finset.mem_filter] at hx ⊢
      exact ⟨(hmemQ x).mpr hx.1, hx.2⟩
    · rw [Finset.mem_filter] at hy
      refine ⟨y - c, Finset.mem_filter.mpr ⟨(hmemQ (y - c)).mp (by simpa using hy.1), ?_⟩,
        sub_add_cancel y c⟩
      simpa using hy.2
  have hcard2 : (Q.filter (· ∉ S)).card = (originCube d N \ S₀).card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Q) (· ∈ S)
    have h2 : (originCube d N \ S₀).card = (originCube d N).card - S₀.card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset (fun x => x + c ∈ S) (originCube d N))
    have h3 : S₀.card ≤ (originCube d N).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hQ : Q.card = (originCube d N).card := by
      unfold Q originCube latBox
      rw [Fintype.card_piFinset, Fintype.card_piFinset]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp
    rw [hcard1, hQ] at h1
    omega
  refine ⟨hcard1, hcard2, ?_⟩
  unfold boxInternalBoundary
  refine Finset.sum_congr rfl fun j _ => ?_
  symm
  refine Finset.card_bij (fun x _ => x + c) (fun x hx => ?_)
    (fun _ _ _ _ h => add_right_cancel h) (fun y hy => ?_)
  · rw [Finset.mem_filter] at hx ⊢
    obtain ⟨hxB, hxB', hflip⟩ := hx
    have hshift : x + c + Pi.single j 1 = x + Pi.single j 1 + c := by abel
    refine ⟨(hmemQ x).mpr hxB, ?_, ?_⟩
    · rw [hshift]; exact (hmemQ _).mpr hxB'
    · rw [hshift]
      simp only [S₀, Finset.mem_filter, hxB, hxB', true_and] at hflip
      exact hflip
  · rw [Finset.mem_filter] at hy
    obtain ⟨hyQ, hyQ', hflip⟩ := hy
    have h1 : y - c ∈ originCube d N := (hmemQ (y - c)).mp (by simpa using hyQ)
    have hshift : y - c + Pi.single j 1 + c = y + Pi.single j 1 := by abel
    have h2 : y - c + Pi.single j 1 ∈ originCube d N := (hmemQ _).mp (by rwa [hshift])
    refine ⟨y - c, Finset.mem_filter.mpr ⟨h1, h2, ?_⟩, sub_add_cancel y c⟩
    simp only [S₀, Finset.mem_filter, h1, h2, true_and, sub_add_cancel, hshift]
    exact hflip

/-- Sharp relative discrete edge-isoperimetric inequality in a cube `Q = latBox c (fun _ => N)`
for `d ≥ 1`: if both `Q ∩ S` and `Q \ S` are nonempty, the internal boundary in `Q` is at least
`c_d * min(|Q ∩ S|, |Q \ S|)^(1 - 1/d)`. -/
theorem box_edge_isoperimetric_pos (d : ℕ) (hd : 1 ≤ d) :
    ∃ c_d : ℝ, 0 < c_d ∧
      ∀ (c : Fin d → ℤ) (N : ℕ) (S : Finset (Fin d → ℤ)),
        let Q := latBox c fun _ => N
        let m := min (Q.filter (· ∈ S)).card (Q.filter (· ∉ S)).card
        0 < m →
          c_d * (m : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ (boxInternalBoundary Q S : ℝ) := by
  obtain ⟨c_d, hc, hiso⟩ := originCube_isoperimetric_half d hd
  refine ⟨c_d, hc, fun c N S hm => ?_⟩
  obtain ⟨hc1, hc2, hbd⟩ := latBox_translate_boundary c N S
  let S₀ := (originCube d N).filter fun x => x + c ∈ S
  change 0 < min (latBox c (fun _ => N) |>.filter (· ∈ S)).card _ at hm
  rw [hc1, hc2] at hm ⊢
  rw [hbd]
  have hsub : S₀ ⊆ originCube d N := Finset.filter_subset _ _
  have htot : S₀.card + (originCube d N \ S₀).card = N ^ d := by
    rw [← card_originCube d N]
    exact add_comm _ _ |>.trans (Finset.card_sdiff_add_card_eq_card hsub)
  by_cases hle : S₀.card ≤ (originCube d N \ S₀).card
  · rw [min_eq_left hle] at hm ⊢
    exact hiso N S₀ hsub hm (by omega)
  · push Not at hle
    rw [min_eq_right hle.le] at hm ⊢
    rw [← boxInternalBoundary_sdiff (originCube d N) S₀]
    exact hiso N (originCube d N \ S₀) Finset.sdiff_subset hm (by omega)

/-- Sharp relative discrete edge-isoperimetric inequality in a cube `Q = latBox c (fun _ => N)`
for `d ≥ 2`, valid unconditionally for all `N` and all `S` (including empty or full `Q ∩ S`). -/
theorem box_edge_isoperimetric (d : ℕ) (hd : 2 ≤ d) :
    ∃ c_d : ℝ, 0 < c_d ∧
      ∀ (c : Fin d → ℤ) (N : ℕ) (S : Finset (Fin d → ℤ)),
        let Q := latBox c fun _ => N
        let m := min (Q.filter (· ∈ S)).card (Q.filter (· ∉ S)).card
        c_d * (m : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ (boxInternalBoundary Q S : ℝ) := by
  obtain ⟨c_d, hc, hiso⟩ := box_edge_isoperimetric_pos d (by omega)
  refine ⟨c_d, hc, fun c N S => ?_⟩
  let Q := latBox c fun _ => N
  let m := min (Q.filter (· ∈ S)).card (Q.filter (· ∉ S)).card
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · change c_d * (m : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ _
    have hexp : 1 - 1 / (d : ℝ) ≠ 0 := by
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd2
      linarith
    rw [h0, Nat.cast_zero, Real.zero_rpow hexp, mul_zero]
    exact Nat.cast_nonneg _
  · exact hiso c N S hpos

end WeakExchange
