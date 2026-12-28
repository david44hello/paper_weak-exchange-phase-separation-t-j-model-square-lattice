-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.PlanBlocks
public import HubbardCoexistence.Phys.ExchangeDensity.Isoperimetric
import Mathlib

/-!
# Relative isoperimetric inequality on periodic cube grids

Both an individual level-`j` block `B` and the neighborhood `3B` of `B` and
its touching level-`j` neighbors are bijective images of integer lattice boxes
`[0, m)^d` of base-cube corners without self-overlap. Applying the discrete
box oscillation estimate of `ExDensity.oscillation_le` bounds the product of
the numbers of rich and non-rich cubes in `B` or `3B` by the local payment.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open HubbardCoexistence HubbardFerro HubbardSurface HubbardCoexistence.Phys

section GridBox

variable {d : Dim} {L : ℕ} [NeZero L]

/-- An `m × ... × m` box of `q`-cube corners starting at `o`. -/
def gridBox (d : Dim) (L q m : ℕ) [NeZero L] (o : Sites d L) : Finset (Sites d L) :=
  (latBox (0 : Fin d.toNat → ℤ) (fun _ => m)).image (stepBy q o)

lemma mem_latBox_zero {m : ℕ} {v : Fin d.toNat → ℤ} :
    v ∈ latBox (0 : Fin d.toNat → ℤ) (fun _ => m) ↔
      ∀ i, 0 ≤ v i ∧ v i < (m : ℤ) := by
  simp [latBox, Fintype.mem_piFinset]

lemma card_latBox_zero (d : Dim) (m : ℕ) :
    (latBox (0 : Fin d.toNat → ℤ) (fun _ => m)).card = m ^ d.toNat := by
  simp [latBox]

omit [NeZero L] in
lemma stepBy_injOn_latBox {q m : ℕ} (hq : 0 < q) (hmL : m * q ≤ L) (o : Sites d L) :
    Set.InjOn (stepBy q o) (latBox (0 : Fin d.toNat → ℤ) (fun _ => m) : Set _) := by
  intro v₁ hv₁ v₂ hv₂ heq
  rw [Finset.mem_coe, mem_latBox_zero] at hv₁ hv₂
  funext i
  have hi := congrArg (fun x : Sites d L => x i) heq
  dsimp only [stepBy] at hi
  have hmul : (q : ZMod L) * (v₁ i : ZMod L) = (q : ZMod L) * (v₂ i : ZMod L) :=
    add_left_cancel hi
  let n₁ := (v₁ i).toNat
  let n₂ := (v₂ i).toNat
  have hn₁ : (n₁ : ℤ) = v₁ i := Int.toNat_of_nonneg (hv₁ i).1
  have hn₂ : (n₂ : ℤ) = v₂ i := Int.toNat_of_nonneg (hv₂ i).1
  have hlt₁ : q * n₁ < L := by
    have : n₁ < m := by
      have h1 : (n₁ : ℤ) < (m : ℤ) := hn₁.symm ▸ (hv₁ i).2
      exact_mod_cast h1
    calc q * n₁ < q * m := Nat.mul_lt_mul_of_pos_left this hq
      _ = m * q := mul_comm q m
      _ ≤ L := hmL
  have hlt₂ : q * n₂ < L := by
    have : n₂ < m := by
      have h2 : (n₂ : ℤ) < (m : ℤ) := hn₂.symm ▸ (hv₂ i).2
      exact_mod_cast h2
    calc q * n₂ < q * m := Nat.mul_lt_mul_of_pos_left this hq
      _ = m * q := mul_comm q m
      _ ≤ L := hmL
  have hcast : ((q * n₁ : ℕ) : ZMod L) = ((q * n₂ : ℕ) : ZMod L) := by
    push_cast
    rw [← hn₁, ← hn₂] at hmul
    exact_mod_cast hmul
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hval
  have heqn : n₁ = n₂ := Nat.eq_of_mul_eq_mul_left hq hval
  omega

lemma card_gridBox {q m : ℕ} (hq : 0 < q) (hmL : m * q ≤ L) (o : Sites d L) :
    (gridBox d L q m o).card = m ^ d.toNat := by
  rw [gridBox, Finset.card_image_of_injOn (stepBy_injOn_latBox hq hmL o), card_latBox_zero]

lemma gridBox_subset_corners {q m : ℕ} (hL : q ∣ L) {o : Sites d L}
    (ho : o ∈ corners d L q) :
    gridBox d L q m o ⊆ corners d L q := by
  intro a ha
  rcases Finset.mem_image.mp ha with ⟨v, _, rfl⟩
  exact step_corner hL ho v

omit [NeZero L] in
lemma stepBy_add (q : ℕ) (o : Sites d L) (v w : Fin d.toNat → ℤ) :
    stepBy q o (v + w) = stepBy q (stepBy q o v) w := by
  funext i
  simp only [stepBy, Pi.add_apply, Int.cast_add]
  ring

lemma stepBy_single_dist (q : ℕ) (o : Sites d L) (v : Fin d.toNat → ℤ) (i : Fin d.toNat) :
    torusMaxDist (stepBy q o (v + Pi.single i 1)) (stepBy q o v) ≤ q := by
  rw [stepBy_add]
  have hd : near (d := d) q 1 (stepBy q (stepBy q o v) (Pi.single i 1)) (stepBy q o v) := by
    apply step_distance
    intro c
    by_cases hci : c = i
    · subst hci; simp
    · simp [hci]
  simpa [near] using hd

end GridBox

namespace Grid

variable {d : Dim} {L q : ℕ} [NeZero L] (D : Grid d L q)

/-- Rich-nonrich neighbor pairs in `A ⊆ corners d L q` are bounded by `3^d * D.payOn`. -/
lemma boundary_pairs_paid {J : ℝ} (hJ : 0 < J) (u : Sites d L → Kind)
    (X : Finset (Sites d L)) {A : Finset (Sites d L)} (hA : A ⊆ corners d L q) :
    (∑ a ∈ A, ∑ z ∈ A, if (u a).rich ∧ ¬ (u z).rich ∧ torusMaxDist a z ≤ q
      then (1 : ℝ) else 0) ≤ (3 ^ d.toNat : ℝ) * D.payOn J u X A := by
  have hρ := Sec1.rhoStarConst_pos d
  have hr := polaronR_pos d (show 0 < 4 / J by positivity)
  have hocc (z : Sites d L) : 0 ≤ D.occ J z X := by
    have hn : 0 ≤ blockCount (D.χ z) X := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold occ width; positivity
  let mix (z : Sites d L) := if (u z).mixed then 1 + D.occ J z X else 0
  let spPair (a z : Sites d L) :=
    if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q then (1 : ℝ) else 0
  have hmix_nn (z : Sites d L) : 0 ≤ mix z := by
    unfold mix; split <;> [exact add_nonneg zero_le_one (hocc z); exact le_rfl]
  have hsp_nn (a z : Sites d L) : 0 ≤ spPair a z := by
    unfold spPair; split <;> norm_num
  have h3pos : (1 : ℝ) ≤ 3 ^ d.toNat := one_le_pow₀ (by norm_num)
  rw [Finset.sum_comm]
  calc ∑ z ∈ A, ∑ a ∈ A,
        (if (u a).rich ∧ ¬ (u z).rich ∧ torusMaxDist a z ≤ q then (1 : ℝ) else 0)
      ≤ ∑ z ∈ A, ((3 ^ d.toNat : ℝ) * mix z + ∑ a ∈ A, spPair a z) := by
        refine Finset.sum_le_sum fun z hz => ?_
        by_cases hrich : (u z).rich
        · simp only [hrich, not_true_eq_false, false_and, and_false, ↓reduceIte, Finset.sum_const_zero]
          exact add_nonneg (mul_nonneg (by positivity) (hmix_nn z))
            (Finset.sum_nonneg fun a _ => hsp_nn a z)
        · by_cases hmx : (u z).mixed
          · have h1 : (1 : ℝ) ≤ mix z := by simp [mix, hmx, hocc z]
            have hcnt : (∑ a ∈ A, if (u a).rich ∧ ¬ (u z).rich ∧ torusMaxDist a z ≤ q
                then (1 : ℝ) else 0) ≤ (3 ^ d.toNat : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              have hsub : A.filter (fun a => (u a).rich ∧ ¬ (u z).rich ∧ torusMaxDist a z ≤ q) ⊆
                  neighborhood d q 1 z := by
                intro a ha
                obtain ⟨haA, _, _, hdist⟩ := Finset.mem_filter.mp ha
                obtain ⟨v, hv, rfl⟩ := near_offset (r := 1) D.positive D.divides
                  (hA haA) (hA hz) (by simpa [near] using hdist)
                exact Finset.mem_image.mpr ⟨v, Fintype.mem_piFinset.mpr fun i =>
                  Finset.mem_Icc.mpr (hv i), rfl⟩
              exact_mod_cast (Finset.card_le_card hsub).trans
                (by simpa using neighborhood_card (d := d) (q := q) (r := 1) z)
            calc (∑ a ∈ A, if (u a).rich ∧ ¬ (u z).rich ∧ torusMaxDist a z ≤ q then (1 : ℝ) else 0)
                ≤ (3 ^ d.toNat : ℝ) * 1 := by linarith
              _ ≤ (3 ^ d.toNat : ℝ) * mix z := mul_le_mul_of_nonneg_left h1 (by positivity)
              _ ≤ (3 ^ d.toNat : ℝ) * mix z + ∑ a ∈ A, spPair a z :=
                  le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => hsp_nn a z)
          · have hsp : (u z).sparse := by
              cases h : u z <;> simp [Kind.rich, Kind.mixed, Kind.sparse, h] at hrich hmx ⊢
            have heq : (∑ a ∈ A, if (u a).rich ∧ ¬ (u z).rich ∧ torusMaxDist a z ≤ q
                then (1 : ℝ) else 0) = ∑ a ∈ A, spPair a z := by
              refine Finset.sum_congr rfl fun a _ => ?_
              simp [spPair, hrich, hsp]
            rw [heq]
            exact le_add_of_nonneg_left (mul_nonneg (by positivity) (hmix_nn z))
    _ ≤ (3 ^ d.toNat : ℝ) * D.payOn J u X A := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm (s := A) (t := A)]
        have hsp_sum : 0 ≤ ∑ a ∈ A, ∑ z ∈ A, spPair a z :=
          Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun z _ => hsp_nn a z
        have hocc_term : 0 ≤ ((A.filter fun a => u a = .occupied).card : ℝ) / width d J q ^ d.toNat := by
          unfold width; positivity
        unfold payOn
        change (3 ^ d.toNat : ℝ) * ∑ z ∈ A, mix z + ∑ a ∈ A, ∑ z ∈ A, spPair a z ≤
          (3 ^ d.toNat : ℝ) * ((∑ z ∈ A, mix z) + (∑ a ∈ A, ∑ z ∈ A, spPair a z) + _)
        nlinarith

/-- Relative isoperimetric inequality on `A = gridBox d L q m o`. -/
theorem gridBox_isoperimetric {J : ℝ} (hJ : 0 < J) {m : ℕ} (hmL : m * q ≤ L)
    {o : Sites d L} (ho : o ∈ corners d L q)
    (u : Sites d L → Kind) (X : Finset (Sites d L)) :
    let A := gridBox d L q m o
    (((A.filter fun a => (u a).rich).card : ℝ) *
      ((A.filter fun a => ¬ (u a).rich).card : ℝ)) ≤
      (3 ^ d.toNat : ℝ) * (m : ℝ) ^ (d.toNat + 1) * D.payOn J u X A := by
  let Qm := latBox (0 : Fin d.toNat → ℤ) (fun _ => m)
  let φ := stepBy q o
  let A := gridBox d L q m o
  have hinj : Set.InjOn φ (Qm : Set _) := stepBy_injOn_latBox D.positive hmL o
  have hA : A ⊆ corners d L q := gridBox_subset_corners D.divides ho
  let f : (Fin d.toNat → ℤ) → ℝ := fun v => if (u (φ v)).rich then 1 else 0
  have hosc := ExDensity.oscillation_le (0 : Fin d.toNat → ℤ) (fun _ => m) f
  change ∑ x ∈ Qm, ∑ y ∈ Qm, |f x - f y| ≤
    ∑ i : Fin d.toNat, (Qm.card : ℝ) * ((m : ℝ) * ∑ x ∈ Qm,
      if x + Pi.single i 1 ∈ Qm then |f (x + Pi.single i 1) - f x| else 0) at hosc
  rw [card_latBox_zero] at hosc
  -- Lower bound LHS by `2 * #rich * #nonrich`
  have hlhs : 2 * (((A.filter fun a => (u a).rich).card : ℝ) *
      ((A.filter fun a => ¬ (u a).rich).card : ℝ)) ≤
      ∑ x ∈ Qm, ∑ y ∈ Qm, |f x - f y| := by
    have hsumA : ∑ x ∈ Qm, ∑ y ∈ Qm, |f x - f y| =
        ∑ a ∈ A, ∑ z ∈ A,
          |(if (u a).rich then (1 : ℝ) else 0) - (if (u z).rich then 1 else 0)| := by
      change ∑ x ∈ Qm, ∑ y ∈ Qm, |f x - f y| =
        ∑ a ∈ Qm.image φ, ∑ z ∈ Qm.image φ, _
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_image hinj]
    rw [hsumA]
    have hprod : (((A.filter fun a => (u a).rich).card : ℝ) *
        ((A.filter fun a => ¬ (u a).rich).card : ℝ)) =
        ∑ a ∈ A, ∑ z ∈ A,
          (if (u a).rich then (1 : ℝ) else 0) * (if ¬ (u z).rich then 1 else 0) := by
      rw [← Finset.sum_mul_sum, Finset.sum_boole, Finset.sum_boole]
    have hprod' : (((A.filter fun a => ¬ (u a).rich).card : ℝ) *
        ((A.filter fun a => (u a).rich).card : ℝ)) =
        ∑ a ∈ A, ∑ z ∈ A,
          (if ¬ (u a).rich then (1 : ℝ) else 0) * (if (u z).rich then 1 else 0) := by
      rw [← Finset.sum_mul_sum, Finset.sum_boole, Finset.sum_boole]
    have h2 : 2 * (((A.filter fun a => (u a).rich).card : ℝ) *
        ((A.filter fun a => ¬ (u a).rich).card : ℝ)) =
        (∑ a ∈ A, ∑ z ∈ A,
          (if (u a).rich then (1 : ℝ) else 0) * (if ¬ (u z).rich then 1 else 0)) +
        (∑ a ∈ A, ∑ z ∈ A,
          (if ¬ (u a).rich then (1 : ℝ) else 0) * (if (u z).rich then 1 else 0)) := by
      rw [← hprod, ← hprod']; ring
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases ha : (u a).rich <;> by_cases hz : (u z).rich <;> simp [ha, hz]
  -- Upper bound the coordinate difference sum by `2 * boundary_pairs`
  let pairFn (a z : Sites d L) : ℝ :=
    if (u a).rich ∧ ¬ (u z).rich ∧ torusMaxDist a z ≤ q then 1 else 0
  have hpair_nn (a z : Sites d L) : 0 ≤ pairFn a z := by unfold pairFn; split <;> norm_num
  have hedge : (∑ i : Fin d.toNat, ∑ x ∈ Qm,
      if x + Pi.single i 1 ∈ Qm then |f (x + Pi.single i 1) - f x| else 0) ≤
      2 * ∑ a ∈ A, ∑ z ∈ A, pairFn a z := by
    rw [Finset.sum_comm]
    have hsplit_x (x : Fin d.toNat → ℤ) (hx : x ∈ Qm) :
        (∑ i : Fin d.toNat, if x + Pi.single i 1 ∈ Qm then |f (x + Pi.single i 1) - f x| else 0) ≤
        (∑ z ∈ A, pairFn (φ x) z) + (∑ a ∈ A, pairFn a (φ x)) := by
      have hpt (i : Fin d.toNat) :
          (if x + Pi.single i 1 ∈ Qm then |f (x + Pi.single i 1) - f x| else 0) ≤
          (if x + Pi.single i 1 ∈ Qm then pairFn (φ x) (φ (x + Pi.single i 1)) else 0) +
          (if x + Pi.single i 1 ∈ Qm then pairFn (φ (x + Pi.single i 1)) (φ x) else 0) := by
        split_ifs with hmem
        · have hd1 : torusMaxDist (φ (x + Pi.single i 1)) (φ x) ≤ q :=
            stepBy_single_dist q o x i
          have hd2 : torusMaxDist (φ x) (φ (x + Pi.single i 1)) ≤ q := by
            rwa [torusMaxDist_comm]
          dsimp only [f, pairFn]
          by_cases h1 : (u (φ x)).rich <;> by_cases h2 : (u (φ (x + Pi.single i 1))).rich <;>
            simp [h1, h2, hd1, hd2]
        · norm_num
      refine (Finset.sum_le_sum fun i _ => hpt i).trans ?_
      rw [Finset.sum_add_distrib]
      let S : Finset (Fin d.toNat) := Finset.univ.filter fun i => x + Pi.single i 1 ∈ Qm
      let ψ : Fin d.toNat → Sites d L := fun i => φ (x + Pi.single i 1)
      have hψ_inj : Set.InjOn ψ (S : Set _) := by
        intro i₁ hi₁ i₂ hi₂ heq
        have hm₁ : x + Pi.single i₁ 1 ∈ Qm := (Finset.mem_filter.mp hi₁).2
        have hm₂ : x + Pi.single i₂ 1 ∈ Qm := (Finset.mem_filter.mp hi₂).2
        have hveq : Pi.single (M := fun _ : Fin d.toNat => ℤ) i₁ 1 = Pi.single i₂ 1 :=
          add_left_cancel (hinj hm₁ hm₂ heq)
        by_contra hne
        have h0 := congrArg (fun w : Fin d.toNat → ℤ => w i₁) hveq
        simp [hne] at h0
      have hψ_sub : S.image ψ ⊆ A := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
        exact Finset.mem_image_of_mem φ (Finset.mem_filter.mp hi).2
      refine add_le_add ?_ ?_
      · rw [← Finset.sum_filter, ← Finset.sum_image (f := fun z => pairFn (φ x) z) hψ_inj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hψ_sub fun z _ _ => hpair_nn (φ x) z
      · rw [← Finset.sum_filter, ← Finset.sum_image (f := fun a => pairFn a (φ x)) hψ_inj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hψ_sub fun a _ _ => hpair_nn a (φ x)
    calc (∑ x ∈ Qm, ∑ i : Fin d.toNat,
            if x + Pi.single i 1 ∈ Qm then |f (x + Pi.single i 1) - f x| else 0)
        ≤ ∑ x ∈ Qm, ((∑ z ∈ A, pairFn (φ x) z) + (∑ a ∈ A, pairFn a (φ x))) :=
          Finset.sum_le_sum hsplit_x
      _ = (∑ x ∈ Qm, ∑ z ∈ A, pairFn (φ x) z) + (∑ x ∈ Qm, ∑ a ∈ A, pairFn a (φ x)) :=
          Finset.sum_add_distrib
      _ = (∑ a ∈ A, ∑ z ∈ A, pairFn a z) + (∑ z ∈ A, ∑ a ∈ A, pairFn a z) := by
          change _ = (∑ a ∈ Qm.image φ, _) + (∑ z ∈ Qm.image φ, _)
          rw [Finset.sum_image hinj, Finset.sum_image hinj]
      _ = 2 * ∑ a ∈ A, ∑ z ∈ A, pairFn a z := by
          rw [Finset.sum_comm (s := A) (t := A)]; ring
  have hrhs : (∑ i : Fin d.toNat, ((m ^ d.toNat : ℕ) : ℝ) * ((m : ℝ) * ∑ x ∈ Qm,
      if x + Pi.single i 1 ∈ Qm then |f (x + Pi.single i 1) - f x| else 0)) ≤
      2 * (3 ^ d.toNat : ℝ) * (m : ℝ) ^ (d.toNat + 1) * D.payOn J u X A := by
    simp_rw [← mul_assoc, ← Finset.mul_sum]
    have hpow : ((m ^ d.toNat : ℕ) : ℝ) * (m : ℝ) = (m : ℝ) ^ (d.toNat + 1) := by
      push_cast; rw [pow_succ]
    rw [hpow]
    calc (m : ℝ) ^ (d.toNat + 1) * (∑ i : Fin d.toNat, ∑ x ∈ Qm,
            if x + Pi.single i 1 ∈ Qm then |f (x + Pi.single i 1) - f x| else 0)
        ≤ (m : ℝ) ^ (d.toNat + 1) * (2 * ∑ a ∈ A, ∑ z ∈ A, pairFn a z) :=
          mul_le_mul_of_nonneg_left hedge (by positivity)
      _ ≤ (m : ℝ) ^ (d.toNat + 1) * (2 * ((3 ^ d.toNat : ℝ) * D.payOn J u X A)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (D.boundary_pairs_paid hJ u X hA) (by norm_num))
            (by positivity)
      _ = 2 * (3 ^ d.toNat : ℝ) * (m : ℝ) ^ (d.toNat + 1) * D.payOn J u X A := by ring
  linarith only [hlhs, hosc, hrhs]

/-! ### Identification of `baseCubes` and `cubes3` with grid boxes -/

lemma baseCubes_eq_gridBox {j : ℕ} (hL : blockSide q j ∣ L)
    {b : Sites d L} (hb : b ∈ corners d L (blockSide q j)) :
    baseCubes d L q j b = gridBox d L q (4 ^ j) b := by
  have hqL : q ∣ L := (dvd_blockSide q j).trans hL
  have hq : 0 < q := pos_of_dvd_L hqL
  have hmL : 4 ^ j * q ≤ L := by
    rw [mul_comm]; exact Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) hL
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨v, hv, rfl⟩
    rw [mem_latBox_zero] at hv
    rw [baseCubes, subCorners, Finset.mem_filter, mem_cube_of_corner hL hb]
    have hbq : b ∈ corners d L q := by
      rw [corners, Finset.mem_filter] at hb ⊢
      exact ⟨Finset.mem_univ _, fun c => (dvd_blockSide q j).trans (hb.2 c)⟩
    refine ⟨step_corner hqL hbq v, fun c => ?_⟩
    let n := (v c).toNat
    have hn : (n : ℤ) = v c := Int.toNat_of_nonneg (hv c).1
    have hlt_n : n < 4 ^ j := by
      have h1 : (n : ℤ) < ((4 ^ j : ℕ) : ℤ) := hn.symm ▸ (hv c).2
      exact_mod_cast h1
    have hlt_q : (b c).val + q * n < (b c).val + blockSide q j := by
      unfold blockSide
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hlt_n hq) _
    have hle_L := corner_val_add_le hL hb c
    have hstep_eq : stepBy q b v c = (((b c).val + q * n : ℕ) : ZMod L) := by
      dsimp only [stepBy]
      rw [← hn, Int.cast_natCast, ← Nat.cast_mul]
      symm
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
    rw [hstep_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact ⟨Nat.le_add_right _ _, hlt_q⟩
  · rw [card_baseCubes hL hb, card_gridBox hq hmL b]

/-- Relative isoperimetric inequality inside a single level-`j` block `b`. -/
theorem block_isoperimetric {J : ℝ} (hJ : 0 < J) {j : ℕ} (hL : blockSide q j ∣ L)
    {b : Sites d L} (hb : b ∈ corners d L (blockSide q j))
    (u : Sites d L → Kind) (X : Finset (Sites d L)) :
    let A := baseCubes d L q j b
    (((A.filter fun a => (u a).rich).card : ℝ) *
      ((A.filter fun a => ¬ (u a).rich).card : ℝ)) ≤
      (3 ^ d.toNat : ℝ) * ((4 ^ j : ℕ) : ℝ) ^ (d.toNat + 1) * D.payOn J u X A := by
  have hmL : 4 ^ j * q ≤ L := by
    rw [mul_comm]; exact Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) hL
  have hbq : b ∈ corners d L q := by
    rw [corners, Finset.mem_filter] at hb ⊢
    exact ⟨Finset.mem_univ _, fun c => (dvd_blockSide q j).trans (hb.2 c)⟩
  dsimp only
  rw [baseCubes_eq_gridBox hL hb]
  exact D.gridBox_isoperimetric hJ hmL hbq u X

lemma cubes3_exists_gridBox {j : ℕ} (hL : blockSide q j ∣ L)
    {b : Sites d L} (hb : b ∈ corners d L (blockSide q j)) :
    ∃ (m : ℕ) (o : Sites d L),
      m ≤ 3 * 4 ^ j ∧ m * q ≤ L ∧ o ∈ corners d L q ∧
      cubes3 d L q j b = gridBox d L q m o := by
  have hqL : q ∣ L := (dvd_blockSide q j).trans hL
  have hq : 0 < q := pos_of_dvd_L hqL
  let Qj := blockSide q j
  have hQj : 0 < Qj := blockSide_pos hq j
  let N := L / Qj
  have hNL : N * Qj = L := Nat.div_mul_cancel hL
  by_cases hN3 : 3 ≤ N
  · let o := stepBy Qj b (fun _ => -1)
    have ho_Qj : o ∈ corners d L Qj := step_corner hL hb _
    have ho_q : o ∈ corners d L q := by
      rw [corners, Finset.mem_filter] at ho_Qj ⊢
      exact ⟨Finset.mem_univ _, fun c => (dvd_blockSide q j).trans (ho_Qj.2 c)⟩
    have hmL : (3 * 4 ^ j) * q ≤ L := by
      calc (3 * 4 ^ j) * q = 3 * Qj := by unfold Qj blockSide; ring
        _ ≤ N * Qj := Nat.mul_le_mul_right Qj hN3
        _ = L := hNL
    refine ⟨3 * 4 ^ j, o, le_rfl, hmL, ho_q, ?_⟩
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      rcases Finset.mem_image.mp ha with ⟨v, hv, rfl⟩
      rw [mem_latBox_zero] at hv
      let w : Fin d.toNat → ℤ := fun c => (((v c).toNat / 4 ^ j : ℕ) : ℤ) - 1
      let r : Fin d.toNat → ℤ := fun c => (((v c).toNat % 4 ^ j : ℕ) : ℤ)
      have hw_bds : ∀ c, -(1 : ℤ) ≤ w c ∧ w c ≤ 1 := by
        intro c
        have hvn : (((v c).toNat : ℕ) : ℤ) = v c := Int.toNat_of_nonneg (hv c).1
        have hlt : (v c).toNat < 3 * 4 ^ j := by
          have h1 : (((v c).toNat : ℕ) : ℤ) < ((3 * 4 ^ j : ℕ) : ℤ) := hvn.symm ▸ (hv c).2
          exact_mod_cast h1
        have hdiv : (v c).toNat / 4 ^ j < 3 :=
          (Nat.div_lt_iff_lt_mul (by positivity : 0 < 4 ^ j)).mpr hlt
        have hdivZ : (((v c).toNat / 4 ^ j : ℕ) : ℤ) ≤ 2 := by
          exact_mod_cast Nat.le_of_lt_succ hdiv
        have hdiv0 : (0 : ℤ) ≤ (((v c).toNat / 4 ^ j : ℕ) : ℤ) := Nat.cast_nonneg _
        dsimp only [w]
        exact ⟨by linarith, by linarith⟩
      let b'' := stepBy Qj b w
      have hb''_c : b'' ∈ corners d L Qj := step_corner hL hb w
      have hb''_nbr : b'' ∈ neighborBlocks d L q j b := by
        rw [neighborBlocks, Finset.mem_filter]
        exact ⟨hb''_c, by simpa [near] using step_distance (q := Qj) (r := 1) b hw_bds⟩
      have hr_mem : r ∈ latBox (0 : Fin d.toNat → ℤ) (fun _ => 4 ^ j) := by
        rw [mem_latBox_zero]
        intro c
        dsimp only [r]
        have hmod : (v c).toNat % 4 ^ j < 4 ^ j := Nat.mod_lt _ (by positivity)
        exact ⟨by positivity, by exact_mod_cast hmod⟩
      have heq_step : stepBy q o v = stepBy q b'' r := by
        funext c
        have hvn : (((v c).toNat : ℕ) : ℤ) = v c := Int.toNat_of_nonneg (hv c).1
        have hdivmod : v c = (w c + 1) * (4 ^ j : ℤ) + r c := by
          have hdm : ((v c).toNat / 4 ^ j) * 4 ^ j + (v c).toNat % 4 ^ j = (v c).toNat := by
            rw [mul_comm]; exact Nat.div_add_mod (v c).toNat (4 ^ j)
          have hdmZ : (((v c).toNat / 4 ^ j : ℕ) : ℤ) * (4 ^ j : ℤ) +
              (((v c).toNat % 4 ^ j : ℕ) : ℤ) = v c := by
            rw [← hvn]; exact_mod_cast hdm
          dsimp only [w, r]
          linarith
        dsimp only [stepBy, o, b'', Qj, blockSide]
        rw [hdivmod]
        push_cast
        ring
      rw [heq_step]
      have hmem_b'' : stepBy q b'' r ∈ baseCubes d L q j b'' := by
        rw [baseCubes_eq_gridBox hL hb''_c]
        exact Finset.mem_image_of_mem _ hr_mem
      exact sub_baseCubes_subset_cubes3 hb''_nbr hmem_b''
    · rw [card_gridBox hq hmL o]
      calc (cubes3 d L q j b).card
          ≤ ∑ b'' ∈ neighborBlocks d L q j b, (baseCubes d L q j b'').card :=
            Finset.card_biUnion_le
        _ = ∑ b'' ∈ neighborBlocks d L q j b, (4 ^ j) ^ d.toNat :=
            Finset.sum_congr rfl fun b'' hb'' =>
              card_baseCubes hL (Finset.mem_filter.mp hb'').1
        _ = (neighborBlocks d L q j b).card * (4 ^ j) ^ d.toNat := by simp
        _ ≤ 3 ^ d.toNat * (4 ^ j) ^ d.toNat :=
            Nat.mul_le_mul_right _ (card_neighborBlocks_le hL hb)
        _ = (3 * 4 ^ j) ^ d.toNat := (Nat.mul_pow 3 (4 ^ j) d.toNat).symm
  · have hN_le : N ≤ 2 := by omega
    have hL_le : L ≤ 2 * Qj := by
      calc L = N * Qj := hNL.symm
        _ ≤ 2 * Qj := Nat.mul_le_mul_right Qj hN_le
    let m := N * 4 ^ j
    have hm_le : m ≤ 3 * 4 ^ j := Nat.mul_le_mul_right _ (by omega)
    have hmL : m * q = L := by
      calc m * q = N * Qj := by unfold m Qj blockSide; ring
        _ = L := hNL
    have h0q : (0 : Sites d L) ∈ corners d L q := by
      rw [corners, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun c => ?_⟩
      change q ∣ (0 : ZMod L).val
      rw [ZMod.val_zero]
      exact dvd_zero q
    refine ⟨m, 0, hm_le, hmL.le, h0q, ?_⟩
    have hnbr_all : neighborBlocks d L q j b = corners d L Qj := by
      ext b''
      rw [neighborBlocks, Finset.mem_filter]
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      unfold torusMaxDist
      apply Finset.sup_le
      intro c _
      have hv : (b'' c - b c).val < L := ZMod.val_lt _
      omega
    have hc3_all : cubes3 d L q j b = corners d L q := by
      unfold cubes3 baseCubes
      rw [hnbr_all, biUnion_subCorners hL]
    rw [hc3_all]
    symm
    apply Finset.eq_of_subset_of_card_le (gridBox_subset_corners hqL h0q)
    rw [card_block_corners hqL, card_gridBox hq hmL.le 0,
      show L / q = m from Nat.eq_of_mul_eq_mul_right hq (by rw [Nat.div_mul_cancel hqL, hmL])]

/-- Relative isoperimetric inequality inside the `3B` neighborhood `cubes3 d L q j b`. -/
theorem cubes3_isoperimetric {J : ℝ} (hJ : 0 < J) {j : ℕ} (hL : blockSide q j ∣ L)
    {b : Sites d L} (hb : b ∈ corners d L (blockSide q j))
    (u : Sites d L → Kind) (X : Finset (Sites d L)) :
    let A := cubes3 d L q j b
    (((A.filter fun a => (u a).rich).card : ℝ) *
      ((A.filter fun a => ¬ (u a).rich).card : ℝ)) ≤
      (3 ^ d.toNat : ℝ) * ((3 * 4 ^ j : ℕ) : ℝ) ^ (d.toNat + 1) * D.payOn J u X A := by
  obtain ⟨m, o, hm, hmL, ho, heq⟩ := cubes3_exists_gridBox hL hb
  dsimp only
  rw [heq]
  refine (D.gridBox_isoperimetric hJ hmL ho u X).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hm) _) (by positivity))
    (D.payOn_nonneg hJ u X _)

end Grid

end WeakExchange
