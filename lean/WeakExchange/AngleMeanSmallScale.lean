-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.AngleMeanCorrelation
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.AngleMean

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory Whitney
open scoped BigOperators

/-! ## Section 1: Full Lemma 8.1(c) interface and canonical bounded-radius torus walks -/

/-- Full Lemma 8.1(c) (`g:eq:rprob`) probability interface, extending `Crude.SurfaceCellLaw`
with the `z ≠ x` non-cutting case whenever both endpoints of the bond `(z, z')` lie at
distance at most `r - 2` from `x` (so no plane at distance `r` from `x` can cut `(z, z')`). -/
structure AngleSurfaceCellLaw (d : Dim) {L : ℕ} [NeZero L] {Ω : Type} [Fintype Ω]
    (π : Law Ω) (I : Ω → Region d L) (wall : Ω → Sites d L → Sites d L → Prop)
    [∀ ω, DecidableRel (wall ω)] (C_geo s₁ R : ℝ) (l : ℕ) : Prop
    extends Crude.SurfaceCellLaw d π I wall C_geo s₁ R l where
  near_wall_prob : ∀ (x z z' : Sites d L), (torusGraph d.toNat L).Adj z z' → ∀ r : ℕ,
    1 ≤ r → torusMaxDist x z + 2 ≤ r → torusMaxDist x z' + 2 ≤ r →
    π.mean (fun ω =>
      if z ∈ (I ω)ᶜ ∧ z' ∈ (I ω)ᶜ ∧ Whitney.torusDist (I ω) x = r ∧ wall ω z z'
      then (1 : ℝ) else 0) ≤ C_geo / (s₁ * R * (l : ℝ))

section ShortWalks

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Cardinality of any torus sup-norm ball `{z ∈ S | torusMaxDist x z ≤ k}` is at most
`(2 * k + 1) ^ d`, with no size restriction on `k` relative to `L`. -/
lemma card_ball_le_intCube (S : Region d L) (x : Sites d L) (k : ℕ) :
    (S.filter fun z => torusMaxDist x z ≤ k).card ≤ (2 * k + 1) ^ d.toNat := by
  have hsub : S.filter (fun z => torusMaxDist x z ≤ k) ⊆
      (Crude.intCube d k).image (fun u => x + Plaquette.toTorus u) := by
    intro z hz
    have hxz : torusMaxDist x z ≤ k := (Finset.mem_filter.mp hz).2
    obtain ⟨u, hu, rfl⟩ := (Wall.near_iff_torusMaxDist_le k x z).mpr hxz
    refine Finset.mem_image.mpr ⟨u, Fintype.mem_piFinset.mpr fun j => ?_, ?_⟩
    · exact Finset.mem_Icc.mpr (abs_le.mp (hu j))
    · funext j; simp [Plaquette.toTorus]
  calc
    (S.filter fun z => torusMaxDist x z ≤ k).card
      ≤ ((Crude.intCube d k).image (fun u => x + Plaquette.toTorus u)).card :=
        Finset.card_le_card hsub
    _ ≤ (Crude.intCube d k).card := Finset.card_image_le
    _ = (2 * k + 1) ^ d.toNat := Crude.intCube_card d k

lemma card_ball_real_le {S : Region d L} {x : Sites d L} {b : ℝ} (hb : 1 ≤ b) :
    ((S.filter fun z => torusMaxDist x z ≤ ⌊7 * b⌋₊).card : ℝ) ≤ (15 * b) ^ d.toNat := by
  have hnat := card_ball_le_intCube S x ⌊7 * b⌋₊
  have hcast : ((S.filter fun z => torusMaxDist x z ≤ ⌊7 * b⌋₊).card : ℝ) ≤
      ((2 * ⌊7 * b⌋₊ + 1 : ℕ) : ℝ) ^ d.toNat := by
    exact_mod_cast hnat
  refine hcast.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  have hfl : (⌊7 * b⌋₊ : ℝ) ≤ 7 * b := Nat.floor_le (by positivity)
  push_cast
  linarith

private def rayEdges (base δ : Sites d L) : ℕ → List (Sites d L × Sites d L)
  | 0 => []
  | n + 1 => (base, base + δ) :: rayEdges (base + δ) δ n

omit [NeZero L] in
private lemma rayEdges_length (base δ : Sites d L) (n : ℕ) :
    (rayEdges base δ n).length = n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih => simp [rayEdges, ih]

omit [NeZero L] in
private lemma mem_rayEdges_iff (base δ : Sites d L) (n : ℕ) (e : Sites d L × Sites d L) :
    e ∈ rayEdges base δ n ↔
      ∃ t : ℕ, t < n ∧ e.1 = base + t • δ ∧ e.2 = base + (t + 1) • δ := by
  induction n generalizing base with
  | zero => simp [rayEdges]
  | succ n ih =>
      simp only [rayEdges, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨t, ht, h1, h2⟩)
        · exact ⟨0, Nat.zero_lt_succ n, by simp, by simp⟩
        · refine ⟨t + 1, Nat.succ_lt_succ ht, ?_, ?_⟩
          · rw [h1, succ_nsmul']; abel
          · rw [h2, succ_nsmul' δ (t + 1), succ_nsmul' δ t]; abel
      · rintro ⟨t, ht, h1, h2⟩
        cases t with
        | zero =>
            left
            exact Prod.ext (by simpa using h1) (by simpa using h2)
        | succ t =>
            right
            refine ⟨t, Nat.lt_of_succ_lt_succ ht, ?_, ?_⟩
            · rw [h1, succ_nsmul']; abel
            · rw [h2, succ_nsmul' δ (t + 1), succ_nsmul' δ t]; abel

omit [NeZero L] in
private lemma adj_add_signed_single (hL : 2 ≤ L) (j : Fin d.toNat) (b : Bool) (w : Sites d L) :
    (torusGraph d.toNat L).Adj w (w + if b then Pi.single j 1 else -Pi.single j 1) := by
  have h1_ne : (1 : ZMod L) ≠ 0 := by
    intro h0
    have hnat : ((1 : ℕ) : ZMod L) = 0 := by simpa using h0
    have hdvd : L ∣ 1 := (ZMod.natCast_eq_zero_iff 1 L).mp hnat
    have := Nat.le_of_dvd zero_lt_one hdvd
    omega
  cases b with
  | true =>
      simp only [↓reduceIte]
      refine ⟨fun h => ?_, j, Or.inl rfl⟩
      have hj := congrFun h j
      simp only [Pi.add_apply, Pi.single_eq_same] at hj
      exact h1_ne (by linear_combination -hj)
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun h => ?_, j, Or.inr ?_⟩
      · have hj := congrFun h j
        simp only [Pi.add_apply, Pi.neg_apply, Pi.single_eq_same] at hj
        exact h1_ne (by linear_combination hj)
      · funext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [Pi.single_eq_of_ne hij]

/-- Canonical shortest Manhattan walk from `x` to `z` on `(ℤ / Lℤ)^d`:
has at most `d * torusMaxDist x z` adjacent steps, stays entirely within sup-norm distance
`torusMaxDist x z` of `x`, and witnesses any cell change `cell x ≠ cell z` for any partition. -/
lemma exists_bounded_walk_edges
    (hL : 2 ≤ L) (x z : Sites d L) :
    ∃ edges : List (Sites d L × Sites d L),
      edges.length ≤ d.toNat * torusMaxDist x z ∧
      (∀ e ∈ edges, (torusGraph d.toNat L).Adj e.1 e.2 ∧
        torusMaxDist x e.1 ≤ torusMaxDist x z ∧
        torusMaxDist x e.2 ≤ torusMaxDist x z) ∧
      ∀ {ι : Type} [DecidableEq ι] (cell : Sites d L → ι),
        (if cell x ≠ cell z then (1 : ℝ) else 0) ≤
          (edges.map (fun e => if cell e.1 ≠ cell e.2 then (1 : ℝ) else 0)).sum := by
  set K := torusMaxDist x z
  obtain ⟨u, hu, hzu⟩ := (Wall.near_iff_torusMaxDist_le K x z).mpr le_rfl
  let pref (k : ℕ) : Sites d L :=
    fun i => if (i : ℕ) < k then (u i : ZMod L) else 0
  let stepDir (j : Fin d.toNat) : Sites d L :=
    if 0 ≤ u j then Pi.single j 1 else -Pi.single j 1
  have hstep_sum : ∀ (j : Fin d.toNat),
      pref (j.val + 1) = pref j.val + (u j).natAbs • stepDir j := by
    intro j
    funext i
    simp only [pref, stepDir, Pi.add_apply]
    by_cases hij : i = j
    · subst hij
      have h1 : (i : ℕ) < i.val + 1 := Nat.lt_succ_self _
      have h2 : ¬ ((i : ℕ) < i.val) := Nat.lt_irrefl _
      rw [ite_eq_left h1, ite_eq_right h2, zero_add]
      by_cases hnonneg : 0 ≤ u i
      · rw [ite_eq_left hnonneg]
        simp only [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one]
        have heq_int : ((u i).natAbs : ℤ) = u i := Int.natAbs_of_nonneg hnonneg
        simpa using (congrArg (Int.cast : ℤ → ZMod L) heq_int).symm
      · rw [ite_eq_right hnonneg]
        simp only [Pi.smul_apply, Pi.neg_apply, Pi.single_eq_same, nsmul_eq_mul, mul_neg, mul_one]
        have hle : u i ≤ 0 := le_of_not_ge hnonneg
        have heq_int : -((u i).natAbs : ℤ) = u i := by
          have := Int.ofNat_natAbs_of_nonpos hle
          omega
        simpa using (congrArg (Int.cast : ℤ → ZMod L) heq_int).symm
    · have hij_val : (i : ℕ) ≠ j.val := fun h => hij (Fin.ext h)
      have hiff : ((i : ℕ) < j.val + 1) ↔ ((i : ℕ) < j.val) := by omega
      by_cases hnonneg : 0 ≤ u j
      · simp [hiff, hnonneg, Pi.single_eq_of_ne hij]
      · simp [hiff, hnonneg, Pi.single_eq_of_ne hij]
  let seg (j : Fin d.toNat) : List (Sites d L × Sites d L) :=
    rayEdges (x + pref j.val) (stepDir j) (u j).natAbs
  let segNat (m : ℕ) : List (Sites d L × Sites d L) :=
    if hm : m < d.toNat then seg ⟨m, hm⟩ else []
  let edges : List (Sites d L × Sites d L) := (List.range d.toNat).flatMap segNat
  refine ⟨edges, ?_, ?_, ?_⟩
  · have hlen : ∀ l : List ℕ,
        (l.flatMap segNat).length ≤ l.length * K := by
      intro l
      induction l with
      | nil => simp
      | cons m l ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have hs : (segNat m).length ≤ K := by
            dsimp only [segNat]
            by_cases hm : m < d.toNat
            · rw [dite_eq_left hm]
              dsimp only [seg]
              rw [rayEdges_length]
              have habs : ((u ⟨m, hm⟩).natAbs : ℤ) ≤ (K : ℤ) := by
                rw [← Int.abs_eq_natAbs]; exact hu ⟨m, hm⟩
              exact_mod_cast habs
            · rw [dite_eq_right hm]; simp
          calc
            (segNat m).length + (l.flatMap segNat).length ≤ K + l.length * K := add_le_add hs ih
            _ = (l.length + 1) * K := by ring
    simpa [edges] using hlen (List.range d.toNat)
  · intro e he
    rcases List.mem_flatMap.mp he with ⟨m, hm_range, he_segN⟩
    have hm : m < d.toNat := List.mem_range.mp hm_range
    let j : Fin d.toNat := ⟨m, hm⟩
    have he_seg : e ∈ seg j := by simpa [segNat, hm, j] using he_segN
    rcases (mem_rayEdges_iff _ _ _ _).mp he_seg with ⟨t, ht, he1, he2⟩
    have hadj : (torusGraph d.toNat L).Adj e.1 e.2 := by
      rw [he1, he2, succ_nsmul, ← add_assoc]
      dsimp only [stepDir]
      by_cases h0 : 0 ≤ u j
      · rw [ite_eq_left h0]
        simpa only [↓reduceIte] using
          adj_add_signed_single (d := d) hL j true (x + pref j.val + t • Pi.single j 1)
      · rw [ite_eq_right h0]
        simpa only [Bool.false_eq_true, ↓reduceIte] using
          adj_add_signed_single (d := d) hL j false (x + pref j.val + t • (-Pi.single j 1))
    have hdist_pt : ∀ s : ℕ, s ≤ (u j).natAbs →
        torusMaxDist x (x + pref j.val + s • stepDir j) ≤ K := by
      intro s hs
      let v : Fin d.toNat → ℤ := fun i =>
        if (i : ℕ) < j.val then u i
        else if i = j then (if 0 ≤ u j then (s : ℤ) else -(s : ℤ))
        else 0
      refine (Wall.near_iff_torusMaxDist_le K x _).mp ⟨v, fun i => ?_, ?_⟩
      · dsimp only [v]
        split_ifs with h1 h2 h3
        · exact hu i
        · rw [abs_of_nonneg (Nat.cast_nonneg s)]
          have habs : ((u j).natAbs : ℤ) ≤ (K : ℤ) := by
            rw [← Int.abs_eq_natAbs]; exact hu j
          exact (Nat.cast_le.mpr hs).trans habs
        · rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg s)]
          have habs : ((u j).natAbs : ℤ) ≤ (K : ℤ) := by
            rw [← Int.abs_eq_natAbs]; exact hu j
          exact (Nat.cast_le.mpr hs).trans habs
        · simp
      · funext i
        dsimp only [v, pref, stepDir]
        simp only [Pi.add_apply]
        by_cases hlt : (i : ℕ) < j.val
        · have hij : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hlt
          by_cases h0 : 0 ≤ u j <;> simp [hlt, h0, Pi.smul_apply, Pi.single_eq_of_ne hij]
        · have hlt_fin : ¬ i < j := hlt
          rw [ite_eq_right hlt, add_zero]
          by_cases hij : i = j
          · subst i
            rw [ite_eq_left rfl]
            by_cases h0 : 0 ≤ u j <;> simp [h0, Pi.smul_apply]
          · by_cases h0 : 0 ≤ u j <;> simp [hlt_fin, hij, h0, Pi.smul_apply]
    exact ⟨hadj, he1 ▸ hdist_pt t ht.le, he2 ▸ hdist_pt (t + 1) (Nat.succ_le_of_lt ht)⟩
  · intro ι _ cell
    have hray_c : ∀ (base δ : Sites d L) (m : ℕ),
        (if cell base ≠ cell (base + m • δ) then (1 : ℝ) else 0) ≤
          ((rayEdges base δ m).map (fun e => if cell e.1 ≠ cell e.2 then (1 : ℝ) else 0)).sum := by
      intro base δ m
      induction m generalizing base with
      | zero => simp [rayEdges]
      | succ m ihm =>
          simp only [rayEdges, List.map_cons, List.sum_cons]
          have htail_nn : (0 : ℝ) ≤
              ((rayEdges (base + δ) δ m).map
                (fun e => if cell e.1 ≠ cell e.2 then (1 : ℝ) else 0)).sum := by
            refine List.sum_nonneg fun r hr => ?_
            rcases List.mem_map.mp hr with ⟨e, _, rfl⟩
            split_ifs <;> positivity
          by_cases hw1 : cell base ≠ cell (base + δ)
          · rw [ite_eq_left hw1]
            have : (if cell base ≠ cell (base + (m + 1) • δ) then (1 : ℝ) else 0) ≤ 1 := by
              split_ifs <;> norm_num
            linarith
          · rw [ite_eq_right hw1, zero_add, succ_nsmul', ← add_assoc]
            have hw1' : cell base = cell (base + δ) := Decidable.of_not_not hw1
            refine le_trans ?_ (ihm (base + δ))
            rw [hw1']
    have hpref_chain : ∀ k : ℕ, k ≤ d.toNat →
        (if cell x ≠ cell (x + pref k) then (1 : ℝ) else 0) ≤
          (((List.range k).flatMap segNat).map
            (fun e => if cell e.1 ≠ cell e.2 then (1 : ℝ) else 0)).sum := by
      intro k hk
      induction k with
      | zero =>
          have hp0 : pref 0 = 0 := by funext i; simp [pref]
          simp [hp0]
      | succ k ih =>
          have hk_lt : k < d.toNat := Nat.lt_of_succ_le hk
          let jk : Fin d.toNat := ⟨k, hk_lt⟩
          have ih' := ih hk_lt.le
          have hray : (if cell (x + pref k) ≠ cell (x + pref (k + 1)) then (1 : ℝ) else 0) ≤
              ((seg jk).map (fun e => if cell e.1 ≠ cell e.2 then (1 : ℝ) else 0)).sum := by
            have h1 : x + pref (k + 1) = (x + pref k) + (u jk).natAbs • stepDir jk := by
              rw [show pref (k + 1) = pref (jk.val + 1) from rfl, hstep_sum jk, ← add_assoc]
            dsimp only [seg]
            change _ ≤ ((rayEdges (x + pref k) (stepDir jk) (u jk).natAbs).map _).sum
            rw [h1]
            exact hray_c _ _ _
          have htri_wall : (if cell x ≠ cell (x + pref (k + 1)) then (1 : ℝ) else 0) ≤
              (if cell x ≠ cell (x + pref k) then (1 : ℝ) else 0) +
                (if cell (x + pref k) ≠ cell (x + pref (k + 1)) then (1 : ℝ) else 0) := by
            by_cases h1 : cell x = cell (x + pref k) <;>
              by_cases h2 : cell (x + pref k) = cell (x + pref (k + 1)) <;>
              by_cases h3 : cell x = cell (x + pref (k + 1)) <;>
              simp_all
          have hrange_eq : (List.range (k + 1)).flatMap segNat =
              (List.range k).flatMap segNat ++ seg jk := by
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
            simp [segNat, hk_lt, jk]
          rw [hrange_eq, List.map_append, List.sum_append]
          linarith
    have hfinal := hpref_chain d.toNat le_rfl
    have hzd : x + pref d.toNat = z := by
      rw [hzu]
      funext i
      simp [pref]
    rw [hzd] at hfinal
    exact hfinal

end ShortWalks

/-! ## Section 2: Three-regime split (`B_unit`, small-scale `7 b ≤ 2 l`, large-scale `2 l < 7 b`) -/

section ThreeRegimeSplit

variable {d : Dim} {L : ℕ} [NeZero L]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma singleton_ball_of_scale_eq_one {E : Region d L} {b : Sites d L → ℝ}
    {u : Sites d L} (hu : u ∈ E) (hb1 : b u = 1) :
    E.filter (fun z => (torusMaxDist u z : ℝ) < b u) = {u} := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_singleton, hb1]
  constructor
  · rintro ⟨_, hlt⟩
    have h0 : torusMaxDist u z ≤ 0 := by
      have : torusMaxDist u z < 1 := by exact_mod_cast hlt
      omega
    obtain ⟨v, hv, rfl⟩ := (Wall.near_iff_torusMaxDist_le 0 u z).mpr h0
    have hv0 : ∀ j, v j = 0 := fun j => by
      have := abs_le.mp (hv j); omega
    funext j; simp [hv0 j]
  · rintro rfl
    refine ⟨hu, ?_⟩
    rw [Wall.torusMaxDist_self, Nat.cast_zero]
    exact zero_lt_one

private lemma sixteen_le_torusDist_of_nonunit
    {ς : ℝ} {kc : ℕ} (hς₀ : 0 < ς) (hς₁₆ : ς ≤ 1 / 16)
    {I : Region d L} {e : Sites d L × Sites d L} {x' : Sites d L}
    (hadj : (torusGraph d.toNat L).Adj e.1 e.2)
    (hnon : ¬ (whitneyScale ς kc I e.1 = 1 ∧ whitneyScale ς kc I e.2 = 1))
    (hlt : (torusMaxDist e.1 x' : ℝ) < whitneyScale ς kc I e.1) :
    16 ≤ Whitney.torusDist I x' ∧
      ⌊7 * whitneyScale ς kc I x'⌋₊ + 2 ≤ Whitney.torusDist I x' := by
  let b := whitneyScale ς kc I
  have h16_r : 16 ≤ Whitney.torusDist I x' := by
    by_cases hb1 : b e.1 = 1
    · have hb2_ne : b e.2 ≠ 1 := fun h2 => hnon ⟨hb1, h2⟩
      have hb2_gt : 1 < b e.2 := lt_of_le_of_ne (one_le_whitneyScale ς kc I e.2) hb2_ne.symm
      have hmin_gt : 1 < min (ς * (Whitney.torusDist I e.2 : ℝ)) ((2 ^ kc : ℕ) : ℝ) := by
        by_contra hle
        have : b e.2 = 1 := max_eq_left (le_of_not_gt hle)
        exact hb2_ne this
      have hςr2 : 1 < ς * (Whitney.torusDist I e.2 : ℝ) := lt_of_lt_of_le hmin_gt (min_le_left _ _)
      have hx'_eq : x' = e.1 := by
        change (torusMaxDist e.1 x' : ℝ) < b e.1 at hlt
        rw [hb1] at hlt
        have h0 : torusMaxDist e.1 x' ≤ 0 := by
          have : torusMaxDist e.1 x' < 1 := by exact_mod_cast hlt
          omega
        obtain ⟨v, hv, rfl⟩ := (Wall.near_iff_torusMaxDist_le 0 e.1 x').mpr h0
        have hv0 : ∀ j, v j = 0 := fun j => by have := abs_le.mp (hv j); omega
        funext j; simp [hv0 j]
      subst hx'_eq
      have hlip := Whitney.abs_torusDist_sub_le I e.2 e.1
      rw [Whitney.torusMaxDist_of_adj hadj.symm, Nat.cast_one] at hlip
      have hr2_le : (Whitney.torusDist I e.2 : ℝ) ≤ (Whitney.torusDist I e.1 : ℝ) + 1 := by
        linarith [(abs_le.mp hlip).2]
      have h16_lt : (15 : ℝ) < (Whitney.torusDist I e.1 : ℝ) := by
        have h1 : 1 < (1 / 16 : ℝ) * ((Whitney.torusDist I e.1 : ℝ) + 1) :=
          hςr2.trans_le (mul_le_mul hς₁₆ hr2_le (Nat.cast_nonneg _) (by norm_num))
        linarith
      have hnat : 15 < Whitney.torusDist I e.1 := by exact_mod_cast h16_lt
      omega
    · have hb1_gt : 1 < b e.1 := lt_of_le_of_ne (one_le_whitneyScale ς kc I e.1) (Ne.symm hb1)
      have hmin_gt : 1 < min (ς * (Whitney.torusDist I e.1 : ℝ)) ((2 ^ kc : ℕ) : ℝ) := by
        by_contra hle
        exact hb1 (max_eq_left (le_of_not_gt hle))
      have hςr1 : 1 < ς * (Whitney.torusDist I e.1 : ℝ) := lt_of_lt_of_le hmin_gt (min_le_left _ _)
      have hb1_le : b e.1 ≤ ς * (Whitney.torusDist I e.1 : ℝ) := by
        dsimp only [b, whitneyScale]
        exact max_le hςr1.le (min_le_left _ _)
      have hr1_gt16 : (16 : ℝ) < (Whitney.torusDist I e.1 : ℝ) := by
        have h1 : 1 < (1 / 16 : ℝ) * (Whitney.torusDist I e.1 : ℝ) :=
          hςr1.trans_le (mul_le_mul_of_nonneg_right hς₁₆ (Nat.cast_nonneg _))
        linarith
      have hlip := Whitney.abs_torusDist_sub_le I e.1 x'
      have hdist_le : (torusMaxDist e.1 x' : ℝ) < (1 / 16 : ℝ) * (Whitney.torusDist I e.1 : ℝ) :=
        hlt.trans_le (hb1_le.trans (mul_le_mul_of_nonneg_right hς₁₆ (Nat.cast_nonneg _)))
      have h15 : (15 : ℝ) < (Whitney.torusDist I x' : ℝ) := by
        linarith [(abs_le.mp hlip).2, hdist_le, hr1_gt16]
      have hnat : 15 < Whitney.torusDist I x' := by exact_mod_cast h15
      omega
  refine ⟨h16_r, ?_⟩
  set r := Whitney.torusDist I x'
  have hr16 : (16 : ℝ) ≤ (r : ℝ) := by exact_mod_cast h16_r
  have hbx_le : 7 * b x' ≤ (r : ℝ) - 2 := by
    dsimp only [b, whitneyScale]
    have hmin : min (ς * (r : ℝ)) ((2 ^ kc : ℕ) : ℝ) ≤ (1 / 16 : ℝ) * (r : ℝ) :=
      (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hς₁₆ (Nat.cast_nonneg _))
    rcases le_total (1 : ℝ) (min (ς * (r : ℝ)) ((2 ^ kc : ℕ) : ℝ)) with h1 | h1
    · rw [max_eq_right h1]
      linarith
    · rw [max_eq_left h1]
      linarith
  have hfl : (⌊7 * b x'⌋₊ : ℝ) + 2 ≤ (r : ℝ) := by
    have := Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7)
      (whitneyScale_pos ς kc I x').le)
    linarith
  exact_mod_cast hfl

/-- **Deterministic single-draw three-regime decomposition of `extAngleEnsemble`**:
on `E₁ = crudeLayer d I (thicken d 1 Y) (4 * ζ * R + 1)`, the bond sum of `extAngleEnsemble`
splits cleanly into:
1. unit-scale wall bonds `e ∈ bonds d L (thicken d 1 Y)` with `1 ≤ r(e.1) ≤ ⌊9 / ς⌋₊`,
2. small-scale non-unit holes `x'` (`7 * b(x') ≤ 2 * l`, `16 ≤ r(x')`, `⌊7 * b(x')⌋₊ + 2 ≤ r(x')`),
3. large-scale holes `x'` (`2 * l < 7 * b(x')`) retaining `cellPairPrice`. -/
theorem extAngleEnsemble_three_regime_le
    {κ H : Type} [Fintype κ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : H →ₗᵢ[ℝ] EuclideanSpace ℂ κ)
    {ς ζ R : ℝ} {kc l : ℕ}
    (hς₀ : 0 < ς) (hς₁₆ : ς ≤ 1 / 16)
    (hL : 2 ^ kc ∣ L) (hl : 2 ≤ l) (hζR4 : 4 ≤ ζ * R)
    (hkc_lo : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hkc_hi : ς * ζ * R < ((2 ^ (kc + 1) : ℕ) : ℝ))
    (I Y : Region d L)
    {cell : Sites d L → ι} {A : Finset ι} (hEA : ∀ x ∈ Iᶜ, cell x ∈ A)
    (hp : Wall.IsCellPartition d l cell A)
    (ψ : TJConf (Sites d L) → H) :
    let E₁ := Crude.crudeLayer d I (thicken d 1 Y) (4 * ζ * R + 1)
    let Z₁ := thicken d 1 Y
    let Z₀ := thicken d (ς * ζ * R + 1) Y
    let L₀ := Crude.crudeLayer d I Z₀ (5 * ζ * R)
    let b := whitneyScale ς kc I
    let C_u : ℝ := 16 * 32 ^ d.toNat
    let C_h : ℝ := (2 * (d.toNat : ℝ)) * (2 : ℝ) ^ (2 + 2 * d.toNat) * C_u
    ∑ e ∈ bonds d L E₁, extAngleEnsemble J Iᶜ ς kc cell A ψ e.1 e.2 ≤
      C_u *
        (∑ e ∈ bonds d L Z₁,
          (if e.1 ∈ Iᶜ ∧ e.2 ∈ Iᶜ ∧ cell e.1 ≠ cell e.2 ∧
              Whitney.torusDist I e.1 ∈ Finset.Icc 1 ⌊9 / ς⌋₊ then (1 : ℝ) else 0) *
            (32 * (Exclusion.siteWt ψ e.1 / (l : ℝ) ^ d.toNat) +
              328 * Crude.sigmaAt d l e.1 ψ)) +
      C_h *
        (∑ x' ∈ L₀,
          (if 7 * b x' ≤ 2 * (l : ℝ) ∧ 16 ≤ Whitney.torusDist I x' ∧
              ⌊7 * b x'⌋₊ + 2 ≤ Whitney.torusDist I x' then
            (1 / (b x') ^ (2 + 2 * d.toNat)) *
              ∑ z ∈ Iᶜ.filter (fun z => torusMaxDist x' z ≤ ⌊7 * b x'⌋₊),
                ∑ z' ∈ Iᶜ.filter (fun z' => torusMaxDist x' z' ≤ ⌊7 * b x'⌋₊),
                  (if cell z ≠ cell z' then (1 : ℝ) else 0)
           else 0) *
            (32 * (Exclusion.siteWt ψ x' / (l : ℝ) ^ d.toNat) +
              328 * Crude.sigmaAt d l x' ψ)) +
      C_h *
        (∑ x' ∈ L₀.filter (fun x' => 2 * (l : ℝ) < 7 * b x'),
          (1 / (b x') ^ (2 + 2 * d.toNat)) *
            ∑ z ∈ Iᶜ.filter (fun z => torusMaxDist x' z ≤ ⌊7 * b x'⌋₊),
              ∑ z' ∈ Iᶜ.filter (fun z' => torusMaxDist x' z' ≤ ⌊7 * b x'⌋₊),
                cellPairPrice d l cell ψ x' z z') := by
  intro E₁ Z₁ Z₀ L₀ b C_u C_h
  have hCu_nn : 0 ≤ C_u := by dsimp only [C_u]; positivity
  have hCh_nn : 0 ≤ C_h := by dsimp only [C_h, C_u]; positivity
  have hsmall_nn : ∀ x : Sites d L,
      0 ≤ 32 * (Exclusion.siteWt ψ x / (l : ℝ) ^ d.toNat) + 328 * Crude.sigmaAt d l x ψ := by
    intro x
    have := Crude.siteWt_nonneg ψ x
    have := Crude.sigmaAt_nonneg (d := d) l x ψ
    positivity
  rcases I.eq_empty_or_nonempty with rfl | hI
  · have hE₁_emp : E₁ = ∅ := by
      ext x
      simp [E₁, Crude.crudeLayer, Whitney.torusDist]
    have hB_emp : bonds d L E₁ = ∅ := by
      rw [hE₁_emp]; ext e; simp [bonds]
    rw [hB_emp, Finset.sum_empty]
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact mul_nonneg hCu_nn (Finset.sum_nonneg fun e _ =>
        mul_nonneg (by split_ifs <;> positivity) (hsmall_nn e.1))
    · exact mul_nonneg hCh_nn (Finset.sum_nonneg fun x' _ =>
        mul_nonneg (by
          split_ifs
          · have := whitneyScale_pos ς kc ∅ x'
            exact mul_nonneg (by positivity)
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
          · exact le_rfl) (hsmall_nn x'))
    · exact mul_nonneg hCh_nn (Finset.sum_nonneg fun x' _ => by
        have := whitneyScale_pos ς kc ∅ x'
        exact mul_nonneg (by positivity)
          (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun z' _ =>
            cellPairPrice_nonneg l cell ψ x' z z'))
  · have hIcc : (Iᶜ)ᶜ.Nonempty := by rwa [compl_compl]
    have hς₂ : ς ≤ 1 / 2 := by linarith
    have hE₁_sub : E₁ ⊆ Iᶜ := Crude.crudeLayer_subset_compl I Z₁ (4 * ζ * R + 1)
    have hB_sub : bonds d L E₁ ⊆ bonds d L Iᶜ := Crude.bonds_mono hE₁_sub
    have hbase := extAngleEnsemble_sum_bonds_le_cellPairPrice J hς₀ hς₂ hL hl hIcc
      (bonds d L E₁) hB_sub hEA hp ψ
    rw [compl_compl] at hbase
    let K := whitneyKernel d L ς kc Iᶜ
    let Z := fun x => Iᶜ.filter fun z => (torusMaxDist x z : ℝ) < b x
    let term (e : Sites d L × Sites d L) : ℝ :=
      ∑ x' ∈ Z e.1, K e.1 x' * ((C_u / b e.1 ^ (2 + 2 * d.toNat)) *
        ∑ z ∈ Z e.1, ∑ z' ∈ Z e.2, cellPairPrice d l cell ψ x' z z')
    change ∑ e ∈ bonds d L E₁, extAngleEnsemble J Iᶜ ς kc cell A ψ e.1 e.2 ≤
      ∑ e ∈ bonds d L E₁, term e at hbase
    let P_u (e : Sites d L × Sites d L) : Prop := b e.1 = 1 ∧ b e.2 = 1
    have hsplit_B : ∑ e ∈ bonds d L E₁, term e =
        (∑ e ∈ (bonds d L E₁).filter P_u, term e) +
          (∑ e ∈ (bonds d L E₁).filter (fun e => ¬ P_u e), term e) :=
      (Finset.sum_filter_add_sum_filter_not (bonds d L E₁) P_u term).symm
    rw [hsplit_B] at hbase
    have hW := whitney_texture_input (E := Iᶜ) hς₀ hς₂ hL hIcc
    rw [compl_compl] at hW
    -- Part 1: Unit-scale bonds `P_u`
    have hunit_bound : ∑ e ∈ (bonds d L E₁).filter P_u, term e ≤
        C_u * ∑ e ∈ bonds d L Z₁,
          (if e.1 ∈ Iᶜ ∧ e.2 ∈ Iᶜ ∧ cell e.1 ≠ cell e.2 ∧
              Whitney.torusDist I e.1 ∈ Finset.Icc 1 ⌊9 / ς⌋₊ then (1 : ℝ) else 0) *
            (32 * (Exclusion.siteWt ψ e.1 / (l : ℝ) ^ d.toNat) +
              328 * Crude.sigmaAt d l e.1 ψ) := by
      have hsub_Z₁ : (bonds d L E₁).filter P_u ⊆ bonds d L Z₁ :=
        (Finset.filter_subset _ _).trans
          (Crude.bonds_mono (Crude.crudeLayer_subset_right I Z₁ (4 * ζ * R + 1)))
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun e he => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_Z₁ fun e _ _ =>
          mul_nonneg hCu_nn
            (mul_nonneg (by split_ifs <;> positivity) (hsmall_nn e.1)))
      rcases Finset.mem_filter.mp he with ⟨heB, hb1, hb2⟩
      rcases Finset.mem_filter.mp heB with ⟨hp_prod, hadj⟩
      rcases Finset.mem_product.mp hp_prod with ⟨he1_E₁, he2_E₁⟩
      have he1E : e.1 ∈ Iᶜ := hE₁_sub he1_E₁
      have he2E : e.2 ∈ Iᶜ := hE₁_sub he2_E₁
      have hZ1 : Z e.1 = {e.1} := singleton_ball_of_scale_eq_one he1E hb1
      have hZ2 : Z e.2 = {e.2} := singleton_ball_of_scale_eq_one he2E hb2
      dsimp only [term]
      rw [hZ1, hZ2, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton,
        hb1, one_pow, div_one]
      have hK_le1 : K e.1 e.1 ≤ 1 := by
        calc
          K e.1 e.1 ≤ ∑ u ∈ Iᶜ, K e.1 u :=
            Finset.single_le_sum (fun u _ => hW.nonneg e.1 u) he1E
          _ ≤ 1 := hW.row_sum_le_one e.1 he1E
      have hd11 : torusMaxDist e.1 e.1 ≤ 2 * l := by rw [Wall.torusMaxDist_self]; omega
      have hd12 : torusMaxDist e.1 e.2 ≤ 2 * l :=
        (Wall.torusMaxDist_le_one_of_adj hadj).trans (by omega)
      have hcp := cellPairPrice_le_smallScale hl hp (hEA e.1 he1E) (hEA e.2 he2E) hd11 hd12 ψ
      rcases Crude.mem_crudeLayer_iff.mp he1_E₁ with ⟨_, hr1_lo, hr1_hi⟩
      have hr_mem : Whitney.torusDist I e.1 ∈ Finset.Icc 1 ⌊9 / ς⌋₊ := by
        refine Finset.mem_Icc.mpr ⟨hr1_lo, Nat.le_floor ?_⟩
        have hmin_le1 : min (ς * (Whitney.torusDist I e.1 : ℝ)) ((2 ^ kc : ℕ) : ℝ) ≤ 1 := by
          have : max 1 (min (ς * (Whitney.torusDist I e.1 : ℝ)) ((2 ^ kc : ℕ) : ℝ)) = 1 := hb1
          exact (le_max_right 1 _).trans this.le
        rcases min_le_iff.mp hmin_le1 with hςr | h2kc
        · have h1 : (Whitney.torusDist I e.1 : ℝ) ≤ 1 / ς := (le_div_iff₀' hς₀).mpr hςr
          have h9 : 1 / ς ≤ 9 / ς := div_le_div_of_nonneg_right (by norm_num) hς₀.le
          exact h1.trans h9
        · have h2kc_nat : 2 ^ kc ≤ 1 := by exact_mod_cast h2kc
          have h2kc1 : ((2 ^ (kc + 1) : ℕ) : ℝ) ≤ 2 := by
            have : 2 ^ (kc + 1) ≤ 2 := by rw [pow_succ]; omega
            exact_mod_cast this
          have h1 : ς * (ζ * R) < 2 := by linarith [hkc_hi.trans_le h2kc1]
          rw [le_div_iff₀ hς₀]
          nlinarith [hr1_hi, h1, hς₁₆]
      by_cases hcell : cell e.1 = cell e.2
      · rw [ite_eq_left hcell] at hcp
        have h0 : cellPairPrice d l cell ψ e.1 e.1 e.2 = 0 :=
          le_antisymm hcp (cellPairPrice_nonneg l cell ψ e.1 e.1 e.2)
        have hnot : ¬ (e.1 ∈ Iᶜ ∧ e.2 ∈ Iᶜ ∧ cell e.1 ≠ cell e.2 ∧
            Whitney.torusDist I e.1 ∈ Finset.Icc 1 ⌊9 / ς⌋₊) := fun h => h.2.2.1 hcell
        rw [h0, mul_zero, mul_zero, ite_eq_right hnot, zero_mul, mul_zero]
      · rw [ite_eq_right hcell] at hcp
        have hcond : e.1 ∈ Iᶜ ∧ e.2 ∈ Iᶜ ∧ cell e.1 ≠ cell e.2 ∧
            Whitney.torusDist I e.1 ∈ Finset.Icc 1 ⌊9 / ς⌋₊ :=
          ⟨he1E, he2E, hcell, hr_mem⟩
        rw [ite_eq_left hcond, one_mul]
        calc
          K e.1 e.1 * (C_u * cellPairPrice d l cell ψ e.1 e.1 e.2)
            ≤ 1 * (C_u * (32 * (Exclusion.siteWt ψ e.1 / (l : ℝ) ^ d.toNat) +
                328 * Crude.sigmaAt d l e.1 ψ)) :=
              mul_le_mul hK_le1 (mul_le_mul_of_nonneg_left hcp hCu_nn)
                (mul_nonneg hCu_nn (cellPairPrice_nonneg l cell ψ e.1 e.1 e.2)) zero_le_one
          _ = C_u * (32 * (Exclusion.siteWt ψ e.1 / (l : ℝ) ^ d.toNat) +
                328 * Crude.sigmaAt d l e.1 ψ) := one_mul _
    -- Part 2: Non-unit bonds `¬ P_u` collapsed to hole positions `x'`
    let B_non := (bonds d L E₁).filter (fun e => ¬ P_u e)
    let B7 (x' : Sites d L) := Iᶜ.filter (fun z => torusMaxDist x' z ≤ ⌊7 * b x'⌋₊)
    let Dsum (x' : Sites d L) : ℝ :=
      ∑ z ∈ B7 x', ∑ z' ∈ B7 x', cellPairPrice d l cell ψ x' z z'
    have hD_nn : ∀ x', 0 ≤ Dsum x' := fun x' =>
      Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun z' _ =>
        cellPairPrice_nonneg l cell ψ x' z z'
    have hnon_collapse : ∑ e ∈ B_non, term e ≤
        C_h * ∑ x' ∈ L₀,
          (if 16 ≤ Whitney.torusDist I x' ∧ ⌊7 * b x'⌋₊ + 2 ≤ Whitney.torusDist I x' then
            (1 / (b x') ^ (2 + 2 * d.toNat)) * Dsum x'
           else 0) := by
      set Kexp : ℕ := 2 + 2 * d.toNat
      have hexpand : ∀ e ∈ B_non, term e =
          ∑ x' ∈ Iᶜ, if (torusMaxDist e.1 x' : ℝ) < b e.1 then
            K e.1 x' * ((C_u / b e.1 ^ Kexp) *
              ∑ z ∈ Z e.1, ∑ z' ∈ Z e.2, cellPairPrice d l cell ψ x' z z')
          else 0 := by
        intro e _
        dsimp only [term, Z, Kexp]
        rw [Finset.sum_filter]
      rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
      have hx'_each : ∀ x' ∈ Iᶜ,
          (∑ e ∈ B_non, if (torusMaxDist e.1 x' : ℝ) < b e.1 then
            K e.1 x' * ((C_u / b e.1 ^ Kexp) *
              ∑ z ∈ Z e.1, ∑ z' ∈ Z e.2, cellPairPrice d l cell ψ x' z z')
           else 0) ≤
          if x' ∈ L₀ ∧ 16 ≤ Whitney.torusDist I x' ∧ ⌊7 * b x'⌋₊ + 2 ≤ Whitney.torusDist I x' then
            C_h * ((1 / (b x') ^ Kexp) * Dsum x')
          else 0 := by
        intro x' hx'E
        rw [← Finset.sum_filter]
        by_cases hne_e : (B_non.filter (fun e => (torusMaxDist e.1 x' : ℝ) < b e.1)).Nonempty
        · obtain ⟨e₀, he₀⟩ := hne_e
          rcases Finset.mem_filter.mp he₀ with ⟨he₀_non, hlt₀⟩
          rcases Finset.mem_filter.mp he₀_non with ⟨he₀_B, hnon₀⟩
          rcases Finset.mem_filter.mp he₀_B with ⟨hp₀, hadj₀⟩
          have he₀1_E₁ : e₀.1 ∈ E₁ := (Finset.mem_product.mp hp₀).1
          rcases Crude.mem_crudeLayer_iff.mp he₀1_E₁ with ⟨he₀_Z₁, _, hr₀_hi⟩
          have hb_e₀_le : b e₀.1 ≤ ς * ζ * R :=
            (whitneyScale_le_maxScale ς kc I e₀.1).trans hkc_lo
          have hdist₀ : (torusMaxDist x' e₀.1 : ℝ) ≤ ς * ζ * R := by
            rw [Wall.torusMaxDist_comm]
            exact hlt₀.le.trans hb_e₀_le
          have hx'_Z₀ : x' ∈ Z₀ :=
            Crude.thicken_thicken_subset Y
              (Finset.mem_filter.mpr ⟨Finset.mem_univ x', e₀.1, he₀_Z₁, hdist₀⟩)
          have hx'_r1 : 1 ≤ Whitney.torusDist I x' :=
            Crude.one_le_torusDist_iff.mpr ⟨hI, hx'E⟩
          have hx'_rhi : (Whitney.torusDist I x' : ℝ) ≤ 5 * ζ * R := by
            have hlip := Whitney.abs_torusDist_sub_le I x' e₀.1
            have hdiff : (Whitney.torusDist I x' : ℝ) - (Whitney.torusDist I e₀.1 : ℝ) ≤
                ς * ζ * R := ((abs_le.mp hlip).2).trans hdist₀
            have hς_quarter : ς * ζ * R ≤ (1 / 16 : ℝ) * (ζ * R) := by
              have hζR_nn : 0 ≤ ζ * R := by linarith
              calc
                ς * ζ * R = ς * (ζ * R) := by ring
                _ ≤ (1 / 16 : ℝ) * (ζ * R) := mul_le_mul_of_nonneg_right hς₁₆ hζR_nn
            linarith
          have hx'_L₀ : x' ∈ L₀ := Crude.mem_crudeLayer_iff.mpr ⟨hx'_Z₀, hx'_r1, hx'_rhi⟩
          obtain ⟨h16, h7b⟩ := sixteen_le_torusDist_of_nonunit hς₀ hς₁₆ hadj₀ hnon₀ hlt₀
          rw [ite_eq_left ⟨hx'_L₀, h16, h7b⟩]
          have hbx'_pos : 0 < b x' := whitneyScale_pos ς kc I x'
          have h1_bx' : 1 ≤ b x' := one_le_whitneyScale ς kc I x'
          have he_le : ∀ e ∈ B_non.filter (fun e => (torusMaxDist e.1 x' : ℝ) < b e.1),
              K e.1 x' * ((C_u / b e.1 ^ Kexp) *
                ∑ z ∈ Z e.1, ∑ z' ∈ Z e.2, cellPairPrice d l cell ψ x' z z') ≤
              K e.1 x' * (C_u * ((2 : ℝ) ^ Kexp / (b x') ^ Kexp) * Dsum x') := by
            intro e he
            rcases Finset.mem_filter.mp he with ⟨he_non, hlt_x'⟩
            have hadj : (torusGraph d.toNat L).Adj e.1 e.2 :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp he_non).1).2
            have hcomp := hW.scale_local e.1 x' hlt_x'
            have hbe_pos : 0 < b e.1 := whitneyScale_pos ς kc I e.1
            have hscale_inv : C_u / (b e.1) ^ Kexp ≤ C_u * ((2 : ℝ) ^ Kexp / (b x') ^ Kexp) := by
              rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hbe_pos Kexp) (pow_pos hbx'_pos Kexp)]
              have hpow := pow_le_pow_left₀ (by positivity) hcomp.1 Kexp
              calc
                C_u * (b x') ^ Kexp = C_u * ((2 : ℝ) ^ Kexp * ((1 / 2 : ℝ) * b x') ^ Kexp) := by
                  rw [← mul_pow]; congr 2; ring
                _ ≤ C_u * ((2 : ℝ) ^ Kexp * (b e.1) ^ Kexp) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hpow (by positivity)) hCu_nn
                _ = C_u * (2 : ℝ) ^ Kexp * (b e.1) ^ Kexp := by ring
            have hsub_z : Z e.1 ⊆ B7 x' := by
              intro z hz
              rcases Finset.mem_filter.mp hz with ⟨hzE, hdz⟩
              refine Finset.mem_filter.mpr ⟨hzE, Nat.le_floor ?_⟩
              have htri : (torusMaxDist x' z : ℝ) ≤
                  (torusMaxDist e.1 x' : ℝ) + (torusMaxDist e.1 z : ℝ) := by
                rw [Wall.torusMaxDist_comm e.1 x']
                exact_mod_cast Wall.torusMaxDist_triangle x' e.1 z
              linarith [hcomp.2]
            have hsub_z' : Z e.2 ⊆ B7 x' := by
              intro z' hz'
              rcases Finset.mem_filter.mp hz' with ⟨hz'E, hdz'⟩
              refine Finset.mem_filter.mpr ⟨hz'E, Nat.le_floor ?_⟩
              have hadj_le : (torusMaxDist e.1 e.2 : ℝ) ≤ 1 := by
                exact_mod_cast Wall.torusMaxDist_le_one_of_adj hadj
              have htri1 : torusMaxDist x' z' ≤
                  torusMaxDist e.1 x' + torusMaxDist e.1 e.2 + torusMaxDist e.2 z' := by
                rw [Wall.torusMaxDist_comm e.1 x']
                have t1 := Wall.torusMaxDist_triangle x' e.1 z'
                have t2 := Wall.torusMaxDist_triangle e.1 e.2 z'
                omega
              have htri_r : (torusMaxDist x' z' : ℝ) ≤
                  (torusMaxDist e.1 x' : ℝ) + (torusMaxDist e.1 e.2 : ℝ) +
                    (torusMaxDist e.2 z' : ℝ) := by exact_mod_cast htri1
              have hbe2 : b e.2 ≤ 2 * b e.1 := hW.scale_adj e.1 e.2 hadj
              linarith [hcomp.2, h1_bx']
            have hsum_sub :
                (∑ z ∈ Z e.1, ∑ z' ∈ Z e.2, cellPairPrice d l cell ψ x' z z') ≤ Dsum x' := by
              dsimp only [Dsum]
              refine (Finset.sum_le_sum fun z _ =>
                Finset.sum_le_sum_of_subset_of_nonneg hsub_z'
                  fun z' _ _ => cellPairPrice_nonneg l cell ψ x' z z').trans ?_
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub_z
                fun z _ _ => Finset.sum_nonneg fun z' _ => cellPairPrice_nonneg l cell ψ x' z z'
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul hscale_inv hsum_sub
                (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                  cellPairPrice_nonneg l cell ψ x' _ _)
                (by positivity))
              (hW.nonneg e.1 x')
          refine (Finset.sum_le_sum he_le).trans ?_
          rw [← Finset.sum_mul]
          have hsumK : ∑ e ∈ B_non.filter (fun e => (torusMaxDist e.1 x' : ℝ) < b e.1),
              K e.1 x' ≤ 2 * (d.toNat : ℝ) := by
            have hsub_all : B_non.filter (fun e => (torusMaxDist e.1 x' : ℝ) < b e.1) ⊆
                (Iᶜ ×ˢ (Finset.univ : Finset (Sites d L))).filter
                  (fun e => (torusGraph d.toNat L).Adj e.1 e.2) := by
              intro e he
              rcases Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1 with
                ⟨hp_e, hadj_e⟩
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨hE₁_sub (Finset.mem_product.mp hp_e).1,
                  Finset.mem_univ _⟩, hadj_e⟩
            calc
              ∑ e ∈ B_non.filter (fun e => (torusMaxDist e.1 x' : ℝ) < b e.1), K e.1 x'
                ≤ ∑ e ∈ (Iᶜ ×ˢ (Finset.univ : Finset (Sites d L))).filter
                    (fun e => (torusGraph d.toNat L).Adj e.1 e.2), K e.1 x' :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub_all fun e _ _ => hW.nonneg e.1 x'
              _ = ∑ x ∈ Iᶜ, K x x' *
                    (((Finset.univ : Finset (Sites d L)).filter
                      fun y => (torusGraph d.toNat L).Adj x y).card : ℝ) := by
                  rw [Finset.sum_filter, Finset.sum_product]
                  refine Finset.sum_congr rfl fun x _ => ?_
                  dsimp only
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
              _ ≤ ∑ x ∈ Iᶜ, K x' x * (2 * (d.toNat : ℝ)) :=
                  Finset.sum_le_sum fun x _ => by
                    change whitneyKernel d L ς kc Iᶜ x x' * _ ≤ _
                    rw [hW.symm x x']
                    have hdeg : (((Finset.univ : Finset (Sites d L)).filter
                        fun y => (torusGraph d.toNat L).Adj x y).card : ℝ) ≤
                        2 * (d.toNat : ℝ) := by
                      exact_mod_cast Crude.card_neighbors_in_le (d := d) Finset.univ x
                    exact mul_le_mul_of_nonneg_left hdeg (hW.nonneg x' x)
              _ = (∑ x ∈ Iᶜ, K x' x) * (2 * (d.toNat : ℝ)) := (Finset.sum_mul _ _ _).symm
              _ ≤ 1 * (2 * (d.toNat : ℝ)) :=
                  mul_le_mul_of_nonneg_right (hW.row_sum_le_one x' hx'E) (by positivity)
              _ = 2 * (d.toNat : ℝ) := one_mul _
          calc
            (∑ e ∈ B_non.filter (fun e => (torusMaxDist e.1 x' : ℝ) < b e.1), K e.1 x') *
                (C_u * ((2 : ℝ) ^ Kexp / (b x') ^ Kexp) * Dsum x')
              ≤ (2 * (d.toNat : ℝ)) * (C_u * ((2 : ℝ) ^ Kexp / (b x') ^ Kexp) * Dsum x') :=
                mul_le_mul_of_nonneg_right hsumK
                  (mul_nonneg (by positivity) (hD_nn x'))
            _ = C_h * ((1 / (b x') ^ Kexp) * Dsum x') := by
                dsimp only [C_h, Kexp]; ring
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne_e, Finset.sum_empty]
          split_ifs
          · have := whitneyScale_pos ς kc I x'
            exact mul_nonneg hCh_nn (mul_nonneg (by positivity) (hD_nn x'))
          · exact le_rfl
      refine (Finset.sum_le_sum hx'_each).trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      have hL₀_sub : L₀ ⊆ Iᶜ := Crude.crudeLayer_subset_compl I Z₀ (5 * ζ * R)
      rw [← Finset.sum_subset hL₀_sub]
      · refine Finset.sum_congr rfl fun x' hx'L₀ => ?_
        by_cases hc : 16 ≤ Whitney.torusDist I x' ∧ ⌊7 * b x'⌋₊ + 2 ≤ Whitney.torusDist I x'
        · rw [ite_eq_left ⟨hx'L₀, hc.1, hc.2⟩, ite_eq_left hc]
        · have hnot : ¬ (x' ∈ L₀ ∧ 16 ≤ Whitney.torusDist I x' ∧
              ⌊7 * b x'⌋₊ + 2 ≤ Whitney.torusDist I x') := fun h => hc h.2
          rw [ite_eq_right hnot, ite_eq_right hc, mul_zero]
      · intro x' _ hnotL₀
        have hnot : ¬ (x' ∈ L₀ ∧ 16 ≤ Whitney.torusDist I x' ∧
            ⌊7 * b x'⌋₊ + 2 ≤ Whitney.torusDist I x') := fun h => hnotL₀ h.1
        rw [ite_eq_right hnot]
    -- Split `x' ∈ L₀` into `7 * b x' ≤ 2 * l` and `2 * l < 7 * b x'`
    have hsplit_L₀ :
        ∑ x' ∈ L₀,
          (if 16 ≤ Whitney.torusDist I x' ∧ ⌊7 * b x'⌋₊ + 2 ≤ Whitney.torusDist I x' then
            (1 / (b x') ^ (2 + 2 * d.toNat)) * Dsum x' else 0) ≤
        (∑ x' ∈ L₀,
          (if 7 * b x' ≤ 2 * (l : ℝ) ∧ 16 ≤ Whitney.torusDist I x' ∧
              ⌊7 * b x'⌋₊ + 2 ≤ Whitney.torusDist I x' then
            (1 / (b x') ^ (2 + 2 * d.toNat)) *
              ∑ z ∈ B7 x', ∑ z' ∈ B7 x', (if cell z ≠ cell z' then (1 : ℝ) else 0)
           else 0) *
            (32 * (Exclusion.siteWt ψ x' / (l : ℝ) ^ d.toNat) +
              328 * Crude.sigmaAt d l x' ψ)) +
        (∑ x' ∈ L₀.filter (fun x' => 2 * (l : ℝ) < 7 * b x'),
          (1 / (b x') ^ (2 + 2 * d.toNat)) * Dsum x') := by
      rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x' _ => ?_
      have hbx_pos := whitneyScale_pos ς kc I x'
      rcases le_or_gt (7 * b x') (2 * (l : ℝ)) with hsmall | hlarge
      · have hnl : ¬ (2 * (l : ℝ) < 7 * b x') := not_lt.mpr hsmall
        rw [ite_eq_right hnl, add_zero]
        by_cases hc : 16 ≤ Whitney.torusDist I x' ∧ ⌊7 * b x'⌋₊ + 2 ≤ Whitney.torusDist I x'
        · rw [ite_eq_left hc, ite_eq_left ⟨hsmall, hc.1, hc.2⟩, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun z hz => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun z' hz' => ?_
          rcases Finset.mem_filter.mp hz with ⟨hzE, hdz⟩
          rcases Finset.mem_filter.mp hz' with ⟨hz'E, hdz'⟩
          have hk_le : ⌊7 * b x'⌋₊ ≤ 2 * l := by
            have hfl : (⌊7 * b x'⌋₊ : ℝ) ≤ (2 * l : ℕ) := by
              push_cast
              exact (Nat.floor_le (by positivity)).trans hsmall
            exact_mod_cast hfl
          have hcp := cellPairPrice_le_smallScale hl hp (hEA z hzE) (hEA z' hz'E)
            (hdz.trans hk_le) (hdz'.trans hk_le) ψ
          refine hcp.trans_eq ?_
          by_cases hzz' : cell z = cell z' <;> simp [hzz']
        · have hnot : ¬ (7 * b x' ≤ 2 * (l : ℝ) ∧ 16 ≤ Whitney.torusDist I x' ∧
              ⌊7 * b x'⌋₊ + 2 ≤ Whitney.torusDist I x') := fun h => hc h.2
          rw [ite_eq_right hc, ite_eq_right hnot, zero_mul]
      · have hns : ¬ (7 * b x' ≤ 2 * (l : ℝ) ∧ 16 ≤ Whitney.torusDist I x' ∧
            ⌊7 * b x'⌋₊ + 2 ≤ Whitney.torusDist I x') := fun h => not_le.mpr hlarge h.1
        rw [ite_eq_right hns, zero_mul, zero_add, ite_eq_left hlarge]
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (by positivity) (hD_nn x')
    have hnon_tot := hnon_collapse.trans (mul_le_mul_of_nonneg_left hsplit_L₀ hCh_nn)
    rw [mul_add] at hnon_tot
    linarith [hbase, hunit_bound, hnon_tot]

end ThreeRegimeSplit

/-! ## Section 3: Expectation bounds for the unit-scale and small-scale non-unit terms -/

section SmallScaleMean

variable {d : Dim} {L : ℕ} [NeZero L]
variable {Ω Rd ι : Type} [Fintype Ω] [Fintype Rd] [Fintype ι] [DecidableEq ι]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Explicit universal constant for the combined `B_unit` + small-scale (`7 b ≤ 2 l`) expectation. -/
def smallScaleAngleConst (d : Dim) (C_geo ς : ℝ) : ℝ :=
  let C_u : ℝ := 16 * 32 ^ d.toNat
  let C_h : ℝ := (2 * (d.toNat : ℝ)) * (2 : ℝ) ^ (2 + 2 * d.toNat) * C_u
  let A_u : ℝ := C_u * (2 * (d.toNat : ℝ) * (9 * C_geo / ς))
  let A_h : ℝ := C_h * ((280 * (d.toNat : ℝ) * (15 : ℝ) ^ (2 * d.toNat) / ς) * C_geo)
  (A_u + A_h) * (32 + 656 * Crude.sigmaConst d)

lemma smallScaleAngleConst_nonneg (d : Dim) {C_geo ς : ℝ} (hCg : 0 ≤ C_geo) (hς : 0 < ς) :
    0 ≤ smallScaleAngleConst d C_geo ς := by
  unfold smallScaleAngleConst
  have := (Crude.sigmaConst_pos d).le
  positivity

/-- Expectation bound for the unit-scale (`b = 1`) and small-scale (`7 b ≤ 2 l`) parts of
Lemma 10.2, yielding `(C / s₁) * (log R / (R * l)) * (n_{Y^*} / l^d + l² (k_{Y^*} + (1 + C_read) n_{Y^*} / l^{2d}))`. -/
theorem mean_smallScale_terms_le
    (π : Law Ω) (I : Ω → Region d L)
    (cell : Ω → Sites d L → ι)
    {C_geo C_read ς ζ s₁ R : ℝ} {kc l : ℕ}
    (hς₀ : 0 < ς) (hs₁ : 0 < s₁)
    (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1) (hR : 3 ≤ R) (hl : 2 ≤ l)
    (hkc_hi : ς * ζ * R < ((2 ^ (kc + 1) : ℕ) : ℝ))
    (hL : 96 * (d.toNat * l) + 8 * l + 6 < L)
    {Y Ystar : Region d L}
    (hZ₁_sub : thicken d 1 Y ⊆ Ystar)
    (hbig_Y1 : thicken d (Crude.sigmaRadius d * (l : ℝ)) (thicken d 1 Y) ⊆ Ystar)
    (hZ₀_sub : thicken d (ς * ζ * R + 1) Y ⊆ Ystar)
    (hbig_Z₀ : thicken d (Crude.sigmaRadius d * (l : ℝ)) (thicken d (ς * ζ * R + 1) Y) ⊆ Ystar)
    {f₀ : TJConf (Sites d L) → H} {fRead : Ω → Rd → TJConf (Sites d L) → H}
    (hgeo : AngleSurfaceCellLaw d π I (fun ω x y => cell ω x ≠ cell ω y) C_geo s₁ R l)
    (hread : Crude.ReadingDecomp d π f₀ fRead C_read l) :
    let Z₁ := thicken d 1 Y
    let Z₀ := thicken d (ς * ζ * R + 1) Y
    let C_u : ℝ := 16 * 32 ^ d.toNat
    let C_h : ℝ := (2 * (d.toNat : ℝ)) * (2 : ℝ) ^ (2 + 2 * d.toNat) * C_u
    π.mean (fun ω => ∑ s : Rd,
      (C_u *
        (∑ e ∈ bonds d L Z₁,
          (if e.1 ∈ (I ω)ᶜ ∧ e.2 ∈ (I ω)ᶜ ∧ cell ω e.1 ≠ cell ω e.2 ∧
              Whitney.torusDist (I ω) e.1 ∈ Finset.Icc 1 ⌊9 / ς⌋₊ then (1 : ℝ) else 0) *
            (32 * (Exclusion.siteWt (fRead ω s) e.1 / (l : ℝ) ^ d.toNat) +
              328 * Crude.sigmaAt d l e.1 (fRead ω s))) +
      C_h *
        (∑ x' ∈ Crude.crudeLayer d (I ω) Z₀ (5 * ζ * R),
          (if 7 * whitneyScale ς kc (I ω) x' ≤ 2 * (l : ℝ) ∧
              16 ≤ Whitney.torusDist (I ω) x' ∧
              ⌊7 * whitneyScale ς kc (I ω) x'⌋₊ + 2 ≤ Whitney.torusDist (I ω) x' then
            (1 / (whitneyScale ς kc (I ω) x') ^ (2 + 2 * d.toNat)) *
              ∑ z ∈ (I ω)ᶜ.filter (fun z => torusMaxDist x' z ≤ ⌊7 * whitneyScale ς kc (I ω) x'⌋₊),
                ∑ z' ∈ (I ω)ᶜ.filter (fun z' => torusMaxDist x' z' ≤ ⌊7 * whitneyScale ς kc (I ω) x'⌋₊),
                  (if cell ω z ≠ cell ω z' then (1 : ℝ) else 0)
           else 0) *
            (32 * (Exclusion.siteWt (fRead ω s) x' / (l : ℝ) ^ d.toNat) +
              328 * Crude.sigmaAt d l x' (fRead ω s))))) ≤
      (smallScaleAngleConst d C_geo ς / s₁) *
        ((Real.log R / (R * (l : ℝ))) *
          (occupation d Ystar f₀ / (l : ℝ) ^ d.toNat +
            (l : ℝ) ^ 2 * (kinetic d Ystar f₀ +
              (1 + C_read) * (occupation d Ystar f₀ / (l : ℝ) ^ (2 * d.toNat))))) := by
  intro Z₁ Z₀ C_u C_h
  have hL2 : 2 ≤ L := by omega
  have hl1 : 1 ≤ l := by omega
  have hlog1 : 1 ≤ Real.log R := Crude.one_le_log_of_three_le hR
  have hCg : 0 ≤ C_geo := hgeo.C_geo_nonneg
  have hCr : 0 ≤ C_read := hread.C_read_nonneg
  set K₀ := kinetic d Ystar f₀
  set O₀ := occupation d Ystar f₀
  have hK_nn : 0 ≤ K₀ := Crude.kinetic_nonneg d Ystar f₀
  have hO_nn : 0 ≤ O₀ := Crude.occupation_nonneg d Ystar f₀
  -- Define random site weights `Wu` on `Z₁` and `Wh` on `Z₀`:
  let indU (ω : Ω) (e : Sites d L × Sites d L) : ℝ :=
    if e.1 ∈ (I ω)ᶜ ∧ e.2 ∈ (I ω)ᶜ ∧ cell ω e.1 ≠ cell ω e.2 ∧
      Whitney.torusDist (I ω) e.1 ∈ Finset.Icc 1 ⌊9 / ς⌋₊ then 1 else 0
  let Wu (ω : Ω) (x : Sites d L) : ℝ :=
    ∑ y ∈ Z₁.filter (fun y => (torusGraph d.toNat L).Adj x y), indU ω (x, y)
  let Wh (ω : Ω) (x' : Sites d L) : ℝ :=
    if x' ∈ Crude.crudeLayer d (I ω) Z₀ (5 * ζ * R) ∧
        7 * whitneyScale ς kc (I ω) x' ≤ 2 * (l : ℝ) ∧
        16 ≤ Whitney.torusDist (I ω) x' ∧
        ⌊7 * whitneyScale ς kc (I ω) x'⌋₊ + 2 ≤ Whitney.torusDist (I ω) x' then
      (1 / (whitneyScale ς kc (I ω) x') ^ (2 + 2 * d.toNat)) *
        ∑ z ∈ (I ω)ᶜ.filter (fun z => torusMaxDist x' z ≤ ⌊7 * whitneyScale ς kc (I ω) x'⌋₊),
          ∑ z' ∈ (I ω)ᶜ.filter (fun z' => torusMaxDist x' z' ≤ ⌊7 * whitneyScale ς kc (I ω) x'⌋₊),
            (if cell ω z ≠ cell ω z' then (1 : ℝ) else 0)
    else 0
  have hWu_nn : ∀ ω, 0 < π.weight ω → ∀ x ∈ Z₁, 0 ≤ Wu ω x := fun _ _ _ _ =>
    Finset.sum_nonneg fun _ _ => by dsimp only [indU]; split_ifs <;> positivity
  have hWh_nn : ∀ ω, 0 < π.weight ω → ∀ x' ∈ Z₀, 0 ≤ Wh ω x' := fun ω _ x' _ => by
    dsimp only [Wh]
    split_ifs
    · have := whitneyScale_pos ς kc (I ω) x'
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
    · exact le_rfl
  -- Bound `π.mean (Wu · x)` on `Z₁`:
  let Mu : ℝ := (2 * (d.toNat : ℝ) * (9 * C_geo / ς)) * Real.log R / (s₁ * R * (l : ℝ))
  have hMu_nn : 0 ≤ Mu := by dsimp only [Mu]; positivity
  have hWu_mean : ∀ x ∈ Z₁, π.mean (fun ω => Wu ω x) ≤ Mu := by
    intro x _
    dsimp only [Wu]
    rw [π.mean_sum]
    have hy_each : ∀ y ∈ Z₁.filter (fun y => (torusGraph d.toNat L).Adj x y),
        π.mean (fun ω => indU ω (x, y)) ≤ (9 * C_geo / ς) * Real.log R / (s₁ * R * (l : ℝ)) := by
      intro y hy
      have hadj : (torusGraph d.toNat L).Adj x y := (Finset.mem_filter.mp hy).2
      have hdecomp : ∀ ω, indU ω (x, y) =
          ∑ r ∈ Finset.Icc 1 ⌊9 / ς⌋₊,
            if x ∈ (I ω)ᶜ ∧ y ∈ (I ω)ᶜ ∧ Whitney.torusDist (I ω) x = r ∧ cell ω x ≠ cell ω y
            then (1 : ℝ) else 0 := by
        intro ω
        dsimp only [indU]
        by_cases hc : x ∈ (I ω)ᶜ ∧ y ∈ (I ω)ᶜ ∧ cell ω x ≠ cell ω y ∧
            Whitney.torusDist (I ω) x ∈ Finset.Icc 1 ⌊9 / ς⌋₊
        · rw [ite_eq_left hc, Finset.sum_eq_single (Whitney.torusDist (I ω) x)]
          · exact (ite_eq_left ⟨hc.1, hc.2.1, rfl, hc.2.2.1⟩).symm
          · intro r _ hne
            rw [ite_eq_right]
            intro h
            exact hne.symm h.2.2.1
          · intro hnot; exact (hnot hc.2.2.2).elim
        · rw [ite_eq_right hc]
          symm
          refine Finset.sum_eq_zero fun r hr => ?_
          rw [ite_eq_right]
          intro h
          exact hc ⟨h.1, h.2.1, h.2.2.2, h.2.2.1 ▸ hr⟩
      rw [show (fun ω => indU ω (x, y)) = _ from funext hdecomp, π.mean_sum]
      refine (Finset.sum_le_sum fun r hr =>
        hgeo.wall_prob x y hadj r (Finset.mem_Icc.mp hr).1).trans ?_
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      have hfl : (⌊9 / ς⌋₊ : ℝ) ≤ (9 / ς) * Real.log R := by
        calc
          (⌊9 / ς⌋₊ : ℝ) ≤ 9 / ς := Nat.floor_le (by positivity)
          _ = (9 / ς) * 1 := (mul_one _).symm
          _ ≤ (9 / ς) * Real.log R := mul_le_mul_of_nonneg_left hlog1 (by positivity)
      calc
        (⌊9 / ς⌋₊ : ℝ) * (C_geo / (s₁ * R * (l : ℝ)))
          ≤ ((9 / ς) * Real.log R) * (C_geo / (s₁ * R * (l : ℝ))) :=
            mul_le_mul_of_nonneg_right hfl (by positivity)
        _ = (9 * C_geo / ς) * Real.log R / (s₁ * R * (l : ℝ)) := by ring
    refine (Finset.sum_le_sum hy_each).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hdeg : (((Z₁.filter fun y => (torusGraph d.toNat L).Adj x y).card : ℕ) : ℝ) ≤
        2 * (d.toNat : ℝ) := by
      exact_mod_cast Crude.card_neighbors_in_le (d := d) Z₁ x
    calc
      (((Z₁.filter fun y => (torusGraph d.toNat L).Adj x y).card : ℕ) : ℝ) *
          ((9 * C_geo / ς) * Real.log R / (s₁ * R * (l : ℝ)))
        ≤ (2 * (d.toNat : ℝ)) * ((9 * C_geo / ς) * Real.log R / (s₁ * R * (l : ℝ))) :=
          mul_le_mul_of_nonneg_right hdeg (by positivity)
      _ = Mu := by dsimp only [Mu]; ring
  -- Bound `π.mean (Wh · x')` on `Z₀` using `exists_bounded_walk_edges` and `near_wall_prob`:
  let Mh : ℝ := ((280 * (d.toNat : ℝ) * (15 : ℝ) ^ (2 * d.toNat) / ς) * C_geo) *
    Real.log R / (s₁ * R * (l : ℝ))
  have hMh_nn : 0 ≤ Mh := by dsimp only [Mh]; positivity
  have hWh_mean : ∀ x' ∈ Z₀, π.mean (fun ω => Wh ω x') ≤ Mh := by
    intro x' _
    let N_max : ℕ := ⌊5 * ζ * R⌋₊
    let b_r (r : ℕ) : ℝ := Crude.layerScale ς kc r
    let k_r (r : ℕ) : ℕ := ⌊7 * b_r r⌋₊
    let B_r (r : ℕ) : Region d L := Finset.univ.filter (fun z => torusMaxDist x' z ≤ k_r r)
    -- Precompute a fixed deterministic walk for every `z : Sites d L`
    choose walk hwalk_len hwalk_edges hwalk_cell using
      fun z => exists_bounded_walk_edges hL2 x' z
    let edgeInd (r : ℕ) (ω : Ω) (e : Sites d L × Sites d L) : ℝ :=
      if e.1 ∈ (I ω)ᶜ ∧ e.2 ∈ (I ω)ᶜ ∧ Whitney.torusDist (I ω) x' = r ∧ cell ω e.1 ≠ cell ω e.2
      then 1 else 0
    have hpt_Wh : ∀ ω, Wh ω x' ≤
        ∑ r ∈ Finset.Icc 1 N_max,
          if k_r r + 2 ≤ r then
            (1 / (b_r r) ^ (2 + 2 * d.toNat)) *
              (2 * ((15 * b_r r) ^ d.toNat) *
                ∑ z ∈ B_r r, ((walk z).map (edgeInd r ω)).sum)
          else 0 := by
      intro ω
      dsimp only [Wh]
      have hrhs_nn : ∀ r : ℕ, 0 ≤
          if k_r r + 2 ≤ r then
            (1 / (b_r r) ^ (2 + 2 * d.toNat)) *
              (2 * ((15 * b_r r) ^ d.toNat) *
                ∑ z ∈ B_r r, ((walk z).map (edgeInd r ω)).sum)
          else 0 := by
        intro r
        split_ifs
        · have := Crude.layerScale_pos ς kc r
          refine mul_nonneg (by positivity) (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun z _ => List.sum_nonneg fun v hv => ?_))
          rcases List.mem_map.mp hv with ⟨e, _, rfl⟩
          dsimp only [edgeInd]; split_ifs <;> positivity
        · exact le_rfl
      split_ifs with hcond
      · rcases hcond with ⟨hx'L, _, _, hkr_le⟩
        have hm_nn : 0 ≤ 5 * ζ * R := by positivity
        have hr_mem : Whitney.torusDist (I ω) x' ∈ Finset.Icc 1 N_max :=
          (Crude.mem_crudeLayer_iff_mem_Icc hm_nn |>.mp hx'L).2
        set r₀ := Whitney.torusDist (I ω) x'
        refine le_trans ?_
          (Finset.single_le_sum (fun r _ => hrhs_nn r) hr_mem)
        have hbr_eq : whitneyScale ς kc (I ω) x' = b_r r₀ := rfl
        have hkr_eq : ⌊7 * whitneyScale ς kc (I ω) x'⌋₊ = k_r r₀ := rfl
        rw [hkr_eq] at hkr_le
        rw [ite_eq_left hkr_le, hkr_eq, hbr_eq]
        have hbr_pos : 0 < b_r r₀ := Crude.layerScale_pos ς kc r₀
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsub_B : (I ω)ᶜ.filter (fun z => torusMaxDist x' z ≤ k_r r₀) ⊆ B_r r₀ :=
          fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2⟩
        have hpair_le : ∀ z ∈ B_r r₀, ∀ z' ∈ B_r r₀,
            (if cell ω z ≠ cell ω z' then (1 : ℝ) else 0) ≤
              ((walk z).map (edgeInd r₀ ω)).sum + ((walk z').map (edgeInd r₀ ω)).sum := by
          intro z hz z' hz'
          have htri_c : (if cell ω z ≠ cell ω z' then (1 : ℝ) else 0) ≤
              (if cell ω x' ≠ cell ω z then (1 : ℝ) else 0) +
                (if cell ω x' ≠ cell ω z' then (1 : ℝ) else 0) := by
            by_cases h1 : cell ω x' = cell ω z <;>
              by_cases h2 : cell ω x' = cell ω z' <;>
              by_cases h3 : cell ω z = cell ω z' <;>
              simp_all
          have hconv : ∀ w ∈ B_r r₀,
              ((walk w).map (fun e => if cell ω e.1 ≠ cell ω e.2 then (1 : ℝ) else 0)) =
                (walk w).map (edgeInd r₀ ω) := by
            intro w hw
            have hxw : torusMaxDist x' w ≤ k_r r₀ := (Finset.mem_filter.mp hw).2
            refine List.map_congr_left fun e he => ?_
            obtain ⟨_, he1_d, he2_d⟩ := hwalk_edges w e he
            have he1E : e.1 ∈ (I ω)ᶜ := Finset.mem_compl.mpr fun hm => by
              have : r₀ ≤ torusMaxDist x' e.1 := Whitney.torusDist_le_of_mem hm
              omega
            have he2E : e.2 ∈ (I ω)ᶜ := Finset.mem_compl.mpr fun hm => by
              have : r₀ ≤ torusMaxDist x' e.2 := Whitney.torusDist_le_of_mem hm
              omega
            dsimp only [edgeInd]
            by_cases hce : cell ω e.1 ≠ cell ω e.2
            · rw [ite_eq_left hce, ite_eq_left ⟨he1E, he2E, rfl, hce⟩]
            · rw [ite_eq_right hce, ite_eq_right (fun h => hce h.2.2.2)]
          have hw1 := hwalk_cell z (cell ω)
          have hw2 := hwalk_cell z' (cell ω)
          rw [hconv z hz] at hw1
          rw [hconv z' hz'] at hw2
          linarith
        calc
          ∑ z ∈ (I ω)ᶜ.filter (fun z => torusMaxDist x' z ≤ k_r r₀),
              ∑ z' ∈ (I ω)ᶜ.filter (fun z' => torusMaxDist x' z' ≤ k_r r₀),
                (if cell ω z ≠ cell ω z' then (1 : ℝ) else 0)
            ≤ ∑ z ∈ B_r r₀, ∑ z' ∈ B_r r₀,
                (if cell ω z ≠ cell ω z' then (1 : ℝ) else 0) := by
              refine (Finset.sum_le_sum fun z _ =>
                Finset.sum_le_sum_of_subset_of_nonneg hsub_B
                  fun _ _ _ => by split_ifs <;> positivity).trans ?_
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub_B
                fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
          _ ≤ ∑ z ∈ B_r r₀, ∑ z' ∈ B_r r₀,
                (((walk z).map (edgeInd r₀ ω)).sum + ((walk z').map (edgeInd r₀ ω)).sum) :=
              Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun z' hz' => hpair_le z hz z' hz'
          _ = 2 * ((B_r r₀).card : ℝ) * ∑ z ∈ B_r r₀, ((walk z).map (edgeInd r₀ ω)).sum := by
              simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
              rw [← Finset.mul_sum]
              ring
          _ ≤ 2 * ((15 * b_r r₀) ^ d.toNat) *
                ∑ z ∈ B_r r₀, ((walk z).map (edgeInd r₀ ω)).sum := by
              have hcard := card_ball_real_le (S := Finset.univ) (x := x')
                (Crude.one_le_layerScale ς kc r₀)
              have hsum_nn : 0 ≤ ∑ z ∈ B_r r₀, ((walk z).map (edgeInd r₀ ω)).sum :=
                Finset.sum_nonneg fun z _ => List.sum_nonneg fun v hv => by
                  rcases List.mem_map.mp hv with ⟨e, _, rfl⟩
                  dsimp only [edgeInd]; split_ifs <;> positivity
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hcard zero_le_two) hsum_nn
      · exact Finset.sum_nonneg fun r _ => hrhs_nn r
    refine (π.mean_le fun ω _ => hpt_Wh ω).trans ?_
    rw [π.mean_sum]
    have hmean_list : ∀ (r : ℕ) (l_e : List (Sites d L × Sites d L)),
        1 ≤ r →
        (∀ e ∈ l_e, (torusGraph d.toNat L).Adj e.1 e.2 ∧
          torusMaxDist x' e.1 + 2 ≤ r ∧ torusMaxDist x' e.2 + 2 ≤ r) →
        π.mean (fun ω => (l_e.map (edgeInd r ω)).sum) ≤
          (l_e.length : ℝ) * (C_geo / (s₁ * R * (l : ℝ))) := by
      intro r l_e hr_pos hall
      induction l_e with
      | nil =>
          simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, zero_mul,
            π.mean_const, le_rfl]
      | cons e tl ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          rw [π.mean_add]
          obtain ⟨hadj_e, hd1, hd2⟩ := hall e List.mem_cons_self
          have he_bd := hgeo.near_wall_prob x' e.1 e.2 hadj_e r hr_pos hd1 hd2
          have htl_bd := ih (fun e' he' => hall e' (List.mem_cons_of_mem e he'))
          linarith
    have hr_each : ∀ r ∈ Finset.Icc 1 N_max,
        π.mean (fun ω =>
          if k_r r + 2 ≤ r then
            (1 / (b_r r) ^ (2 + 2 * d.toNat)) *
              (2 * ((15 * b_r r) ^ d.toNat) *
                ∑ z ∈ B_r r, ((walk z).map (edgeInd r ω)).sum)
          else 0) ≤
        ((14 * (d.toNat : ℝ) * (15 : ℝ) ^ (2 * d.toNat)) *
          (C_geo / (s₁ * R * (l : ℝ)))) * (1 / b_r r) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hbr_pos : 0 < b_r r := Crude.layerScale_pos ς kc r
      by_cases hkr : k_r r + 2 ≤ r
      · simp only [ite_eq_left hkr, π.mean_scale, π.mean_sum]
        have hz_each : ∀ z ∈ B_r r,
            π.mean (fun ω => ((walk z).map (edgeInd r ω)).sum) ≤
              (7 * (d.toNat : ℝ) * b_r r) * (C_geo / (s₁ * R * (l : ℝ))) := by
          intro z hz
          have hxz : torusMaxDist x' z ≤ k_r r := (Finset.mem_filter.mp hz).2
          have h1 := hmean_list r (walk z) hr1 fun e he => by
            obtain ⟨hadj, hd1, hd2⟩ := hwalk_edges z e he
            exact ⟨hadj, by omega, by omega⟩
          have hlen_le : ((walk z).length : ℝ) ≤ 7 * (d.toNat : ℝ) * b_r r := by
            have hnat : (walk z).length ≤ d.toNat * k_r r :=
              (hwalk_len z).trans (Nat.mul_le_mul_left d.toNat hxz)
            have hfl : (k_r r : ℝ) ≤ 7 * b_r r := Nat.floor_le (by positivity)
            calc
              ((walk z).length : ℝ) ≤ (d.toNat : ℝ) * (k_r r : ℝ) := by exact_mod_cast hnat
              _ ≤ (d.toNat : ℝ) * (7 * b_r r) :=
                  mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg _)
              _ = 7 * (d.toNat : ℝ) * b_r r := by ring
          exact h1.trans (mul_le_mul_of_nonneg_right hlen_le (by positivity))
        have hsum_z : ∑ z ∈ B_r r, π.mean (fun ω => ((walk z).map (edgeInd r ω)).sum) ≤
            ((15 * b_r r) ^ d.toNat) *
              ((7 * (d.toNat : ℝ) * b_r r) * (C_geo / (s₁ * R * (l : ℝ)))) := by
          refine (Finset.sum_le_sum hz_each).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard := card_ball_real_le (S := Finset.univ) (x := x')
            (Crude.one_le_layerScale ς kc r)
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
        refine (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum_z (by positivity)) (by positivity)).trans_eq ?_
        have hbr_ne : b_r r ≠ 0 := hbr_pos.ne'
        rw [pow_add (b_r r) 2 (2 * d.toNat), two_mul d.toNat, pow_add (b_r r),
          pow_add (15 : ℝ), mul_pow 15 (b_r r)]
        field_simp
        ring
      · simp only [ite_eq_right hkr, π.mean_const]
        positivity
    refine (Finset.sum_le_sum hr_each).trans ?_
    rw [← Finset.mul_sum]
    have hN_le : (N_max : ℝ) ≤ 6 * ζ * R := by
      have hfl : (N_max : ℝ) ≤ 5 * ζ * R := Nat.floor_le (by positivity)
      have : 0 ≤ ζ * R := by have := mul_pos hζ₀ (by linarith : 0 < R); linarith
      linarith
    have hinv_sum := Crude.sum_inv_layerScale_le hς₀ hζ₀ hζ₁ hR hkc_hi hN_le
    calc
      ((14 * (d.toNat : ℝ) * (15 : ℝ) ^ (2 * d.toNat)) * (C_geo / (s₁ * R * (l : ℝ)))) *
          ∑ r ∈ Finset.Icc 1 N_max, (1 / b_r r)
        ≤ ((14 * (d.toNat : ℝ) * (15 : ℝ) ^ (2 * d.toNat)) * (C_geo / (s₁ * R * (l : ℝ)))) *
            ((20 / ς) * Real.log R) :=
          mul_le_mul_of_nonneg_left hinv_sum (by positivity)
      _ = Mh := by dsimp only [Mh]; ring
  -- Now sum over readings `s : Rd` pointwise on each draw `ω` and apply `mean_weighted_sum_readings_sigmaAt_le`:
  have hpt_draw : ∀ ω, 0 < π.weight ω →
      ∑ s : Rd,
        (C_u *
          (∑ e ∈ bonds d L Z₁, indU ω e *
            (32 * (Exclusion.siteWt (fRead ω s) e.1 / (l : ℝ) ^ d.toNat) +
              328 * Crude.sigmaAt d l e.1 (fRead ω s))) +
        C_h *
          (∑ x' ∈ Crude.crudeLayer d (I ω) Z₀ (5 * ζ * R),
            (if 7 * whitneyScale ς kc (I ω) x' ≤ 2 * (l : ℝ) ∧
                16 ≤ Whitney.torusDist (I ω) x' ∧
                ⌊7 * whitneyScale ς kc (I ω) x'⌋₊ + 2 ≤ Whitney.torusDist (I ω) x' then
              (1 / (whitneyScale ς kc (I ω) x') ^ (2 + 2 * d.toNat)) *
                ∑ z ∈ (I ω)ᶜ.filter (fun z => torusMaxDist x' z ≤ ⌊7 * whitneyScale ς kc (I ω) x'⌋₊),
                  ∑ z' ∈ (I ω)ᶜ.filter (fun z' => torusMaxDist x' z' ≤ ⌊7 * whitneyScale ς kc (I ω) x'⌋₊),
                    (if cell ω z ≠ cell ω z' then (1 : ℝ) else 0)
             else 0) *
              (32 * (Exclusion.siteWt (fRead ω s) x' / (l : ℝ) ^ d.toNat) +
                328 * Crude.sigmaAt d l x' (fRead ω s)))) ≤
      C_u * (32 * ∑ x ∈ Z₁, Wu ω x * (Exclusion.siteWt f₀ x / (l : ℝ) ^ d.toNat) +
          328 * ∑ x ∈ Z₁, Wu ω x * ∑ s : Rd, Crude.sigmaAt d l x (fRead ω s)) +
      C_h * (32 * ∑ x' ∈ Z₀, Wh ω x' * (Exclusion.siteWt f₀ x' / (l : ℝ) ^ d.toNat) +
          328 * ∑ x' ∈ Z₀, Wh ω x' * ∑ s : Rd, Crude.sigmaAt d l x' (fRead ω s)) := by
    intro ω hω
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by dsimp [C_u]; positivity))
      (mul_le_mul_of_nonneg_left ?_ (by dsimp [C_h, C_u]; positivity))
    · rw [Finset.sum_comm]
      have hfst : ∀ g : Sites d L → ℝ,
          ∑ e ∈ bonds d L Z₁, indU ω e * g e.1 = ∑ x ∈ Z₁, Wu ω x * g x := by
        intro g
        unfold bonds
        dsimp only [Wu]
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul, Finset.sum_filter]
      have he_eq : ∀ e ∈ bonds d L Z₁,
          ∑ s : Rd, indU ω e *
              (32 * (Exclusion.siteWt (fRead ω s) e.1 / (l : ℝ) ^ d.toNat) +
                328 * Crude.sigmaAt d l e.1 (fRead ω s)) =
            indU ω e * (32 * (Exclusion.siteWt f₀ e.1 / (l : ℝ) ^ d.toNat)) +
              indU ω e * (328 * ∑ s : Rd, Crude.sigmaAt d l e.1 (fRead ω s)) := by
        intro e _
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.sum_div, Crude.sum_readings_siteWt (hread.holes_sum ω hω), mul_add]
      rw [Finset.sum_congr rfl he_eq, Finset.sum_add_distrib,
        hfst (fun x => 32 * (Exclusion.siteWt f₀ x / (l : ℝ) ^ d.toNat)),
        hfst (fun x => 328 * ∑ s : Rd, Crude.sigmaAt d l x (fRead ω s))]
      simp_rw [← mul_assoc, mul_comm (Wu ω _) 32, mul_comm (Wu ω _) 328, mul_assoc]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    · rw [Finset.sum_comm]
      have hx'_eq : ∀ x' ∈ Crude.crudeLayer d (I ω) Z₀ (5 * ζ * R),
          ∑ s : Rd,
            (if 7 * whitneyScale ς kc (I ω) x' ≤ 2 * (l : ℝ) ∧
                16 ≤ Whitney.torusDist (I ω) x' ∧
                ⌊7 * whitneyScale ς kc (I ω) x'⌋₊ + 2 ≤ Whitney.torusDist (I ω) x' then
              (1 / (whitneyScale ς kc (I ω) x') ^ (2 + 2 * d.toNat)) *
                ∑ z ∈ (I ω)ᶜ.filter (fun z => torusMaxDist x' z ≤ ⌊7 * whitneyScale ς kc (I ω) x'⌋₊),
                  ∑ z' ∈ (I ω)ᶜ.filter (fun z' => torusMaxDist x' z' ≤ ⌊7 * whitneyScale ς kc (I ω) x'⌋₊),
                    (if cell ω z ≠ cell ω z' then (1 : ℝ) else 0)
             else 0) *
              (32 * (Exclusion.siteWt (fRead ω s) x' / (l : ℝ) ^ d.toNat) +
                328 * Crude.sigmaAt d l x' (fRead ω s)) =
            32 * (Wh ω x' * (Exclusion.siteWt f₀ x' / (l : ℝ) ^ d.toNat)) +
              328 * (Wh ω x' * ∑ s : Rd, Crude.sigmaAt d l x' (fRead ω s)) := by
        intro x' hx'L
        have hWh_eq :
            (if 7 * whitneyScale ς kc (I ω) x' ≤ 2 * (l : ℝ) ∧
                16 ≤ Whitney.torusDist (I ω) x' ∧
                ⌊7 * whitneyScale ς kc (I ω) x'⌋₊ + 2 ≤ Whitney.torusDist (I ω) x' then
              (1 / (whitneyScale ς kc (I ω) x') ^ (2 + 2 * d.toNat)) *
                ∑ z ∈ (I ω)ᶜ.filter (fun z => torusMaxDist x' z ≤ ⌊7 * whitneyScale ς kc (I ω) x'⌋₊),
                  ∑ z' ∈ (I ω)ᶜ.filter (fun z' => torusMaxDist x' z' ≤ ⌊7 * whitneyScale ς kc (I ω) x'⌋₊),
                    (if cell ω z ≠ cell ω z' then (1 : ℝ) else 0)
             else 0) = Wh ω x' := by
          dsimp only [Wh]
          by_cases hc : 7 * whitneyScale ς kc (I ω) x' ≤ 2 * (l : ℝ) ∧
              16 ≤ Whitney.torusDist (I ω) x' ∧
              ⌊7 * whitneyScale ς kc (I ω) x'⌋₊ + 2 ≤ Whitney.torusDist (I ω) x'
          · rw [ite_eq_left hc, ite_eq_left ⟨hx'L, hc.1, hc.2.1, hc.2.2⟩]
          · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.2)]
        rw [hWh_eq, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.sum_div, Crude.sum_readings_siteWt (hread.holes_sum ω hω)]
        ring
      rw [Finset.sum_congr rfl hx'_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg
            (Crude.crudeLayer_subset_right (I ω) Z₀ (5 * ζ * R))
            fun x' hx' _ => mul_nonneg (hWh_nn ω hω x' hx')
              (div_nonneg (Crude.siteWt_nonneg f₀ x') (by positivity)))
          (by norm_num))
        (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg
            (Crude.crudeLayer_subset_right (I ω) Z₀ (5 * ζ * R))
            fun x' hx' _ => mul_nonneg (hWh_nn ω hω x' hx')
              (Finset.sum_nonneg fun _ _ => Crude.sigmaAt_nonneg l x' _))
          (by norm_num))
  refine (π.mean_le hpt_draw).trans ?_
  rw [π.mean_add, π.mean_scale, π.mean_scale, π.mean_add, π.mean_add,
    π.mean_scale, π.mean_scale, π.mean_scale, π.mean_scale]
  -- Bound the two siteWt means and two sigmaAt means:
  have hmean_occ : ∀ (Z : Region d L) (W : Ω → Sites d L → ℝ) (M : ℝ),
      0 ≤ M → Z ⊆ Ystar →
      (∀ x ∈ Z, π.mean (fun ω => W ω x) ≤ M) →
      π.mean (fun ω => ∑ x ∈ Z, W ω x * (Exclusion.siteWt f₀ x / (l : ℝ) ^ d.toNat)) ≤
        M * (O₀ / (l : ℝ) ^ d.toNat) := by
    intro Z W M hM0 hsub hM_le
    rw [π.mean_sum]
    have hx : ∀ x ∈ Z,
        π.mean (fun ω => W ω x * (Exclusion.siteWt f₀ x / (l : ℝ) ^ d.toNat)) ≤
          M * (Exclusion.siteWt f₀ x / (l : ℝ) ^ d.toNat) := by
      intro x hx
      simp_rw [mul_comm (W _ x)]
      rw [π.mean_scale, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM_le x hx)
        (div_nonneg (Crude.siteWt_nonneg f₀ x) (by positivity))
    refine (Finset.sum_le_sum hx).trans ?_
    rw [← Finset.mul_sum, ← Finset.sum_div, ← Crude.occupation_eq_sum_siteWt]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Crude.occupation_mono hsub f₀) (by positivity)) hM0
  have hocc_u := hmean_occ Z₁ Wu Mu hMu_nn hZ₁_sub hWu_mean
  have hocc_h := hmean_occ Z₀ Wh Mh hMh_nn hZ₀_sub hWh_mean
  have hsig_u := (Crude.mean_weighted_sum_readings_sigmaAt_le π hl1 hL hMu_nn
    (by norm_num : (1 : ℝ) ≤ 2)
    (by positivity : 0 ≤ C_read / (l : ℝ) ^ (2 * d.toNat))
    hWu_nn hWu_mean hread.holes_sum hread.ordCost_sum_le).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (Crude.kinetic_mono hbig_Y1 f₀) (by norm_num))
        (mul_le_mul_of_nonneg_left (Crude.occupation_mono hbig_Y1 f₀) (by positivity)))
      (mul_nonneg hMu_nn (mul_nonneg (Crude.sigmaConst_pos d).le (sq_nonneg _))))
  have hsig_h := (Crude.mean_weighted_sum_readings_sigmaAt_le π hl1 hL hMh_nn
    (by norm_num : (1 : ℝ) ≤ 2)
    (by positivity : 0 ≤ C_read / (l : ℝ) ^ (2 * d.toNat))
    hWh_nn hWh_mean hread.holes_sum hread.ordCost_sum_le).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (Crude.kinetic_mono hbig_Z₀ f₀) (by norm_num))
        (mul_le_mul_of_nonneg_left (Crude.occupation_mono hbig_Z₀ f₀) (by positivity)))
      (mul_nonneg hMh_nn (mul_nonneg (Crude.sigmaConst_pos d).le (sq_nonneg _))))
  have hCu_nn : 0 ≤ C_u := by dsimp only [C_u]; positivity
  have hCh_nn : 0 ≤ C_h := by dsimp only [C_h, C_u]; positivity
  have hcomb1 : C_u * (32 * π.mean (fun ω => ∑ x ∈ Z₁, Wu ω x * (Exclusion.siteWt f₀ x / (l : ℝ) ^ d.toNat)) +
        328 * π.mean (fun ω => ∑ x ∈ Z₁, Wu ω x * ∑ s : Rd, Crude.sigmaAt d l x (fRead ω s))) +
      C_h * (32 * π.mean (fun ω => ∑ x' ∈ Z₀, Wh ω x' * (Exclusion.siteWt f₀ x' / (l : ℝ) ^ d.toNat)) +
        328 * π.mean (fun ω => ∑ x' ∈ Z₀, Wh ω x' * ∑ s : Rd, Crude.sigmaAt d l x' (fRead ω s))) ≤
      (C_u * Mu + C_h * Mh) *
        (32 * (O₀ / (l : ℝ) ^ d.toNat) +
          328 * (Crude.sigmaConst d * (l : ℝ) ^ 2) *
            (2 * K₀ + (C_read / (l : ℝ) ^ (2 * d.toNat)) * O₀)) := by
    have b1 := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hocc_u (by norm_num : (0 : ℝ) ≤ 32))
        (mul_le_mul_of_nonneg_left hsig_u (by norm_num : (0 : ℝ) ≤ 328))) hCu_nn
    have b2 := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hocc_h (by norm_num : (0 : ℝ) ≤ 32))
        (mul_le_mul_of_nonneg_left hsig_h (by norm_num : (0 : ℝ) ≤ 328))) hCh_nn
    linarith
  refine hcomb1.trans ?_
  have hsigma_le :
      32 * (O₀ / (l : ℝ) ^ d.toNat) +
        328 * (Crude.sigmaConst d * (l : ℝ) ^ 2) *
          (2 * K₀ + (C_read / (l : ℝ) ^ (2 * d.toNat)) * O₀) ≤
      (32 + 656 * Crude.sigmaConst d) *
        (O₀ / (l : ℝ) ^ d.toNat +
          (l : ℝ) ^ 2 * (K₀ + (1 + C_read) * (O₀ / (l : ℝ) ^ (2 * d.toNat)))) := by
    have hCs := (Crude.sigmaConst_pos d).le
    have h1 : 0 ≤ O₀ / (l : ℝ) ^ d.toNat := by positivity
    have h2 : 0 ≤ (l : ℝ) ^ 2 * K₀ := by positivity
    have h3 : 0 ≤ (l : ℝ) ^ 2 * (O₀ / (l : ℝ) ^ (2 * d.toNat)) := by positivity
    have hrew : (C_read / (l : ℝ) ^ (2 * d.toNat)) * O₀ =
        C_read * (O₀ / (l : ℝ) ^ (2 * d.toNat)) := by ring
    have hdiff :
        (32 + 656 * Crude.sigmaConst d) *
          (O₀ / (l : ℝ) ^ d.toNat +
            (l : ℝ) ^ 2 * (K₀ + (1 + C_read) * (O₀ / (l : ℝ) ^ (2 * d.toNat)))) -
        (32 * (O₀ / (l : ℝ) ^ d.toNat) +
          328 * (Crude.sigmaConst d * (l : ℝ) ^ 2) *
            (2 * K₀ + C_read * (O₀ / (l : ℝ) ^ (2 * d.toNat)))) =
        656 * Crude.sigmaConst d * (O₀ / (l : ℝ) ^ d.toNat) +
          32 * ((l : ℝ) ^ 2 * K₀) +
          (32 + 656 * Crude.sigmaConst d + 32 * C_read +
            328 * Crude.sigmaConst d * C_read) *
            ((l : ℝ) ^ 2 * (O₀ / (l : ℝ) ^ (2 * d.toNat))) := by ring
    rw [hrew, ← sub_nonneg, hdiff]
    positivity
  have hM_comb : 0 ≤ C_u * Mu + C_h * Mh := by positivity
  refine (mul_le_mul_of_nonneg_left hsigma_le hM_comb).trans_eq ?_
  unfold smallScaleAngleConst
  dsimp only [Mu, Mh, C_u, C_h, K₀, O₀]
  have hs₁_ne : s₁ ≠ 0 := hs₁.ne'
  have hR_ne : R ≠ 0 := by linarith
  have hl_ne : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
  have hς_ne : ς ≠ 0 := hς₀.ne'
  field_simp

end SmallScaleMean
end WeakExchange.AngleMean
