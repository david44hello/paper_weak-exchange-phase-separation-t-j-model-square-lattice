-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.AngleMeanSmallScale
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.AngleMean

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory Whitney
open scoped BigOperators

/-! ## Section 1: Dyadic shell geometry, scale bounds, and torus offset coverings -/

section ShellHelpers

variable {d : Dim} {L : ℕ} [NeZero L]

/-- The `m`-th dyadic surface-distance shell `{x ∈ S : 2^m ≤ r_I(x) < 2^(m+1)}`. -/
def dyadicShell (I S : Region d L) (m : ℕ) : Region d L :=
  S.filter fun x => 2 ^ m ≤ Whitney.torusDist I x ∧ Whitney.torusDist I x < 2 ^ (m + 1)

omit [NeZero L] in
lemma dyadicShell_subset (I S : Region d L) (m : ℕ) :
    dyadicShell I S m ⊆ S :=
  Finset.filter_subset _ S

omit [NeZero L] in
lemma sum_dyadicShell_eq (I S : Region d L) (N : ℕ)
    (hS : ∀ x ∈ S, 1 ≤ Whitney.torusDist I x ∧ Whitney.torusDist I x ≤ N)
    (g : Sites d L → ℝ) :
    ∑ x ∈ S, g x = ∑ m ∈ Finset.range (Nat.log 2 N + 1), ∑ x ∈ dyadicShell I S m, g x := by
  let M := Nat.log 2 N + 1
  simp_rw [dyadicShell, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hr1, hrN⟩ := hS x hx
  set r := Whitney.torusDist I x
  let m₀ := Nat.log 2 r
  have hm₀_mem : m₀ ∈ Finset.range M :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hrN))
  have hr_ne : r ≠ 0 := by omega
  have hm₀_bounds : 2 ^ m₀ ≤ r ∧ r < 2 ^ (m₀ + 1) :=
    ⟨Nat.pow_log_le_self 2 hr_ne, Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) r⟩
  rw [Finset.sum_eq_single m₀]
  · exact (ite_eq_left hm₀_bounds).symm
  · intro m _ hne
    rw [ite_eq_right]
    rintro ⟨hlo, hhi⟩
    rcases lt_trichotomy m m₀ with hlt | rfl | hgt
    · have h1 : 2 ^ (m + 1) ≤ 2 ^ m₀ :=
        Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hlt)
      omega
    · exact hne rfl
    · have h1 : 2 ^ (m₀ + 1) ≤ 2 ^ m :=
        Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hgt)
      omega
  · intro hnot
    exact (hnot hm₀_mem).elim

lemma half_le_floor_of_one_le {b : ℝ} (hb : 1 ≤ b) :
    b / 2 ≤ (⌊b⌋₊ : ℝ) := by
  rcases lt_or_ge b 2 with hlt | hge
  · have h1 : (1 : ℝ) ≤ (⌊b⌋₊ : ℝ) := by
      exact_mod_cast (Nat.one_le_floor_iff b).mpr hb
    linarith
  · have h1 : b - 1 < (⌊b⌋₊ : ℝ) := Nat.sub_one_lt_floor b
    linarith

lemma layerScale_mono_right {ς : ℝ} (hς : 0 ≤ ς) (kc : ℕ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    Crude.layerScale ς kc r₁ ≤ Crude.layerScale ς kc r₂ := by
  unfold Crude.layerScale
  exact max_le_max le_rfl (min_le_min (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) hς) le_rfl)

lemma layerScale_succ_dyadic_le_two_mul {ς : ℝ} (hς : 0 ≤ ς) (kc m : ℕ)
    {r : ℕ} (hr : 2 ^ m ≤ r) :
    Crude.layerScale ς kc (2 ^ (m + 1)) ≤ 2 * Crude.layerScale ς kc r := by
  unfold Crude.layerScale
  have h1 : (1 : ℝ) ≤ 2 * max 1 (min (ς * (r : ℝ)) ((2 ^ kc : ℕ) : ℝ)) := by
    have := le_max_left (1 : ℝ) (min (ς * (r : ℝ)) ((2 ^ kc : ℕ) : ℝ))
    linarith
  refine max_le h1 ?_
  have h2m : ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by
    have : 2 ^ (m + 1) ≤ 2 * r := by rw [pow_succ']; omega
    exact_mod_cast this
  have hmin : min (ς * ((2 ^ (m + 1) : ℕ) : ℝ)) ((2 ^ kc : ℕ) : ℝ) ≤
      2 * min (ς * (r : ℝ)) ((2 ^ kc : ℕ) : ℝ) := by
    rcases le_total (ς * (r : ℝ)) ((2 ^ kc : ℕ) : ℝ) with hle | hle
    · rw [min_eq_left hle]
      refine (min_le_left _ _).trans ?_
      calc
        ς * ((2 ^ (m + 1) : ℕ) : ℝ) ≤ ς * (2 * (r : ℝ)) :=
          mul_le_mul_of_nonneg_left h2m hς
        _ = 2 * (ς * (r : ℝ)) := by ring
    · rw [min_eq_right hle]
      refine (min_le_right _ _).trans ?_
      have : (0 : ℝ) ≤ ((2 ^ kc : ℕ) : ℝ) := by positivity
      linarith
  exact hmin.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)

lemma layerScale_dyadic_active_bounds {ς : ℝ} {kc l m r : ℕ}
    (hς : 0 ≤ ς) (hl : 4 ≤ l)
    (hr_hi : r < 2 ^ (m + 1))
    (hlarge : 2 * (l : ℝ) < 7 * Crude.layerScale ς kc r) :
    let b_hi := Crude.layerScale ς kc (2 ^ (m + 1))
    1 < b_hi ∧
      2 * (l : ℝ) < 7 * b_hi ∧
      b_hi ≤ ς * ((2 ^ (m + 1) : ℕ) : ℝ) ∧
      b_hi ≤ ((2 ^ kc : ℕ) : ℝ) := by
  intro b_hi
  have hmono : Crude.layerScale ς kc r ≤ b_hi :=
    layerScale_mono_right hς kc hr_hi.le
  have h2l_bhi : 2 * (l : ℝ) < 7 * b_hi := hlarge.trans_le (by linarith)
  have hl4 : (4 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hb1 : 1 < b_hi := by linarith
  have hmin_eq : b_hi = min (ς * ((2 ^ (m + 1) : ℕ) : ℝ)) ((2 ^ kc : ℕ) : ℝ) := by
    dsimp only [b_hi, Crude.layerScale]
    by_contra hne
    have hle1 : min (ς * ((2 ^ (m + 1) : ℕ) : ℝ)) ((2 ^ kc : ℕ) : ℝ) ≤ 1 := by
      by_contra hgt
      exact hne (max_eq_right (not_le.mp hgt).le)
    have : b_hi = 1 := max_eq_left hle1
    linarith
  exact ⟨hb1, h2l_bhi, hmin_eq ▸ min_le_left _ _, hmin_eq ▸ min_le_right _ _⟩

private lemma sum_image_le_of_nonneg {α β : Type} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (h : α → β) {g : β → ℝ} (hg : ∀ a ∈ S, 0 ≤ g (h a)) :
    ∑ b ∈ S.image h, g b ≤ ∑ a ∈ S, g (h a) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      rw [Finset.image_insert, Finset.sum_insert ha]
      have ih' := ih (fun x hx => hg x (Finset.mem_insert_of_mem hx))
      have ha0 := hg a (Finset.mem_insert_self a S)
      by_cases hmem : h a ∈ S.image h
      · rw [Finset.insert_eq_of_mem hmem]
        linarith only [ih', ha0]
      · rw [Finset.sum_insert hmem]
        linarith only [ih']

lemma sum_ball_le_sum_intCube (x : Sites d L) (k : ℕ)
    {g : Sites d L → ℝ} (hg : ∀ y, 0 ≤ g y) :
    ∑ y ∈ Finset.univ.filter (fun y => torusMaxDist x y ≤ k), g y ≤
      ∑ u ∈ Crude.intCube d k, g (x + Plaquette.toTorus u) := by
  have hsub : Finset.univ.filter (fun y => torusMaxDist x y ≤ k) ⊆
      (Crude.intCube d k).image (fun u => x + Plaquette.toTorus u) := by
    intro y hy
    have hxy : torusMaxDist x y ≤ k := (Finset.mem_filter.mp hy).2
    obtain ⟨u, hu, rfl⟩ := (Wall.near_iff_torusMaxDist_le k x y).mpr hxy
    refine Finset.mem_image.mpr ⟨u, Fintype.mem_piFinset.mpr fun j => ?_, ?_⟩
    · exact Finset.mem_Icc.mpr (abs_le.mp (hu j))
    · funext j; simp [Plaquette.toTorus]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hg y).trans
    (sum_image_le_of_nonneg (Crude.intCube d k) (fun u => x + Plaquette.toTorus u)
      fun _ _ => hg _)

omit [NeZero L] in
lemma toTorus_add (u w : Fin d.toNat → ℤ) :
    (Plaquette.toTorus (u + w) : Sites d L) = Plaquette.toTorus u + Plaquette.toTorus w := by
  funext j
  simp [Plaquette.toTorus]

lemma card_cubes_containing_ge {q : ℕ} (_hq1 : 1 ≤ q) (hqL : q ≤ L) (x : Sites d L) :
    (q : ℝ) ^ d.toNat ≤ ((Finset.univ.filter fun c : Sites d L => x ∈ cube q c).card : ℝ) := by
  let T : Finset (Fin d.toNat → ℕ) :=
    Fintype.piFinset fun _ : Fin d.toNat => Finset.range q
  have hT_card : T.card = q ^ d.toNat := by
    dsimp only [T]
    rw [Fintype.card_piFinset_const, Finset.card_range]
  have hnat : q ^ d.toNat ≤ (Finset.univ.filter fun c : Sites d L => x ∈ cube q c).card := by
    rw [← hT_card]
    refine Finset.card_le_card_of_injOn
      (fun t : Fin d.toNat → ℕ => fun j => x j - (t j : ZMod L))
      (fun t ht => ?_) (fun t₁ ht₁ t₂ ht₂ heq => ?_)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩⟩
      have htj : t j < q := Finset.mem_range.mp (Fintype.mem_piFinset.mp ht j)
      have hsub : x j - (x j - (t j : ZMod L)) = (t j : ZMod L) := by abel
      rw [hsub, ZMod.val_natCast_of_lt (htj.trans_le hqL)]
      exact htj
    · funext j
      have hj := congrFun heq j
      have hcast : (t₁ j : ZMod L) = (t₂ j : ZMod L) := by linear_combination -hj
      have h1 : t₁ j < L := (Finset.mem_range.mp (Fintype.mem_piFinset.mp ht₁ j)).trans_le hqL
      have h2 : t₂ j < L := (Finset.mem_range.mp (Fintype.mem_piFinset.mp ht₂ j)).trans_le hqL
      have hv := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
  exact_mod_cast hnat

lemma torusMaxDist_le_of_mem_cube {q : ℕ} {c x : Sites d L} (hx : x ∈ cube q c) :
    torusMaxDist x c ≤ q := by
  rw [Whitney.torusMaxDist_eq_sup_coordDist]
  refine Finset.sup_le fun j _ => ?_
  have hlt : (x j - c j).val < q := (Finset.mem_filter.mp hx).2 j
  unfold Whitney.coordDist
  exact (min_le_left _ _).trans hlt.le

end ShellHelpers

/-! ## Section 2: Deterministic single-shell singlet and crowded-cell bounds -/

section SingleShellBounds

variable {d : Dim} {L : ℕ} [NeZero L]
variable {Rd ι : Type} [Fintype Rd] [Fintype ι] [DecidableEq ι]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Explicit dimensional constant for the single-shell singlet loop bound. -/
def shellSingletConst (d : Dim) : ℝ :=
  1128960 * ((17400 : ℝ) ^ d.toNat + (13456 : ℝ) ^ d.toNat) * Loops.loopConst d.toNat

lemma shellSingletConst_nonneg (d : Dim) : 0 ≤ shellSingletConst d := by
  unfold shellSingletConst
  have := (Loops.loopConst_pos d.toNat).le
  positivity

/-- Explicit dimensional constant for the single-shell crowded-cell exclusion bound. -/
def shellCrowdedConst (d : Dim) : ℝ :=
  256 * (7 / 2 : ℝ) ^ (2 + d.toNat) * (71280 : ℝ) ^ d.toNat * Crude.twoHoleLocalConst d

lemma shellCrowdedConst_nonneg (d : Dim) : 0 ≤ shellCrowdedConst d := by
  unfold shellCrowdedConst
  have := (Crude.twoHoleLocalConst_pos d).le
  positivity

/-- **Deterministic single-shell reading-summed singlet bound**:
on any shell `S ⊆ Iᶜ` where `2^m ≤ r_I(x') < 2^(m+1)` and `2 l < 7 b(x')`, summing the
same-cell and cross-cell singlet blocks of `cellPairPrice` over `s : Rd` cancels both
`b_hi^(2 + 2d)` and `l^(2d)` and lands on `thicken d Rw S` with
`Rw = ((24 * d + 4) * (⌊7 * b_hi⌋₊ + 4 * l) : ℕ)`. -/
theorem shell_singlet_readings_le
    {ς ζ R C_read : ℝ} {kc l m : ℕ}
    (hς₀ : 0 < ς)
    (hς_shell : ((24 * (d.toNat : ℝ) + 4) * 21 + 2) * ς ≤ 1 / 4)
    (hCr : 0 ≤ C_read) (hl : 4 ≤ l)
    (hζR_pos : 0 ≤ ζ * R)
    (hkc_lo : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hL_ζR : (1 / 4 : ℝ) * (ζ * R) + 6 < (L : ℝ))
    (I S : Region d L) (hSE : S ⊆ Iᶜ)
    (hS_shell : ∀ x' ∈ S, 2 ^ m ≤ Whitney.torusDist I x' ∧
      Whitney.torusDist I x' < 2 ^ (m + 1) ∧
      2 * (l : ℝ) < 7 * whitneyScale ς kc I x')
    {cell : Sites d L → ι} {A : Finset ι} (hEA : ∀ x ∈ Iᶜ, cell x ∈ A)
    (hp : Wall.IsCellPartition d l cell A)
    {f₀ : TJConf (Sites d L) → H} {fS : Rd → TJConf (Sites d L) → H}
    (hbond : ∀ u v : Sites d L, (torusGraph d.toNat L).Adj u v →
      ∑ s : Rd, ordCost (stdSign _) u v (fS s) ≤
        2 * ordCost (stdSign _) u v f₀ +
          (C_read / (l : ℝ) ^ (2 * d.toNat)) * Exclusion.siteWt f₀ u) :
    let b := whitneyScale ς kc I
    let b_hi := Crude.layerScale ς kc (2 ^ (m + 1))
    let B_max : ℕ := ⌊7 * b_hi⌋₊ + 4 * l
    let Rw : ℝ := ((24 * d.toNat + 4) * B_max : ℕ)
    ∑ s : Rd, ∑ x' ∈ S,
      (1 / (b x') ^ (2 + 2 * d.toNat)) *
        ∑ z ∈ Iᶜ.filter (fun z => torusMaxDist x' z ≤ ⌊7 * b x'⌋₊),
          ∑ z' ∈ Iᶜ.filter (fun z' => torusMaxDist x' z' ≤ ⌊7 * b x'⌋₊),
            (320 / (l : ℝ) ^ (2 * d.toNat)) *
              ((∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ Wall.cellOf cell (cell z),
                  singletIn p q (fun η => η x' = none) (fS s)) +
                (∑ p ∈ Wall.cellOf cell (cell z'), ∑ q ∈ Wall.cellOf cell (cell z'),
                  singletIn p q (fun η => η x' = none) (fS s)) +
                (∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ Wall.cellOf cell (cell z'),
                  singletIn p q (fun η => η x' = none) (fS s)) +
                (∑ p ∈ Wall.cellOf cell (cell z'), ∑ q ∈ Wall.cellOf cell (cell z),
                  singletIn p q (fun η => η x' = none) (fS s))) ≤
      shellSingletConst d *
        (2 * kinetic d (thicken d Rw S) f₀ +
          (C_read / (l : ℝ) ^ (2 * d.toNat)) * occupation d (thicken d Rw S) f₀) := by
  intro b b_hi B_max Rw
  have hK_nn := Crude.kinetic_nonneg d (thicken d Rw S) f₀
  have hO_nn := Crude.occupation_nonneg d (thicken d Rw S) f₀
  have hC_nn := shellSingletConst_nonneg d
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp only [Finset.sum_empty, Finset.sum_const_zero]
    positivity
  · obtain ⟨_, hr₀_hi, hlarge₀⟩ := hS_shell x₀ hx₀
    obtain ⟨hb1_lt, h2l_bhi, _, hb_hi_kc⟩ :=
      layerScale_dyadic_active_bounds hς₀.le hl hr₀_hi hlarge₀
    have hb_hi_pos : 0 < b_hi := zero_lt_one.trans hb1_lt
    have hb1 : 1 ≤ b_hi := hb1_lt.le
    have hB_max_1 : 1 ≤ B_max := by dsimp only [B_max]; omega
    have hB_max_real : (B_max : ℝ) ≤ 21 * b_hi := by
      have hfl : (⌊7 * b_hi⌋₊ : ℝ) ≤ 7 * b_hi := Nat.floor_le (by positivity)
      dsimp only [B_max]
      push_cast
      linarith only [hfl, h2l_bhi]
    have hL_loop : 24 * (d.toNat * B_max) + 2 * B_max + 6 < L := by
      have hb_ζR : b_hi ≤ ς * (ζ * R) := hb_hi_kc.trans (by linarith only [hkc_lo])
      have h1 : 24 * ((d.toNat : ℝ) * (B_max : ℝ)) + 2 * (B_max : ℝ) ≤
          ((24 * (d.toNat : ℝ) + 4) * 21 * ς) * (ζ * R) := by
        have hB_nn : 0 ≤ (B_max : ℝ) := Nat.cast_nonneg _
        have hd_nn : 0 ≤ (d.toNat : ℝ) := Nat.cast_nonneg _
        calc
          24 * ((d.toNat : ℝ) * (B_max : ℝ)) + 2 * (B_max : ℝ)
            ≤ (24 * (d.toNat : ℝ) + 4) * (B_max : ℝ) := by linarith
          _ ≤ (24 * (d.toNat : ℝ) + 4) * (21 * (ς * (ζ * R))) :=
            mul_le_mul_of_nonneg_left
              (hB_max_real.trans (mul_le_mul_of_nonneg_left hb_ζR (by norm_num)))
              (by positivity)
          _ = ((24 * (d.toNat : ℝ) + 4) * 21 * ς) * (ζ * R) := by ring
      have h2 : ((24 * (d.toNat : ℝ) + 4) * 21 * ς) * (ζ * R) ≤ (1 / 4 : ℝ) * (ζ * R) :=
        mul_le_mul_of_nonneg_right (by linarith only [hς_shell, hς₀]) hζR_pos
      have hreal : ((24 * (d.toNat * B_max) + 2 * B_max + 6 : ℕ) : ℝ) < (L : ℝ) := by
        push_cast
        linarith only [h1, h2, hL_ζR]
      exact_mod_cast hreal
    let K1 : ℕ := ⌊7 * b_hi⌋₊ + 2 * l
    let K2 : ℕ := 2 * l
    let B7_hi (x' : Sites d L) : Region d L :=
      Iᶜ.filter fun z => torusMaxDist x' z ≤ ⌊7 * b_hi⌋₊
    -- Pointwise upper bound on `(x' ∈ S, s : Rd)` in terms of offset sums in `intCube`:
    have hx'_pt : ∀ x' ∈ S, ∀ s : Rd,
        (1 / (b x') ^ (2 + 2 * d.toNat)) *
          ∑ z ∈ Iᶜ.filter (fun z => torusMaxDist x' z ≤ ⌊7 * b x'⌋₊),
            ∑ z' ∈ Iᶜ.filter (fun z' => torusMaxDist x' z' ≤ ⌊7 * b x'⌋₊),
              (320 / (l : ℝ) ^ (2 * d.toNat)) *
                ((∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ Wall.cellOf cell (cell z),
                    singletIn p q (fun η => η x' = none) (fS s)) +
                  (∑ p ∈ Wall.cellOf cell (cell z'), ∑ q ∈ Wall.cellOf cell (cell z'),
                    singletIn p q (fun η => η x' = none) (fS s)) +
                  (∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ Wall.cellOf cell (cell z'),
                    singletIn p q (fun η => η x' = none) (fS s)) +
                  (∑ p ∈ Wall.cellOf cell (cell z'), ∑ q ∈ Wall.cellOf cell (cell z),
                    singletIn p q (fun η => η x' = none) (fS s))) ≤
        ((2560 * (120 : ℝ) ^ d.toNat) / (b_hi ^ (2 + d.toNat) * (l : ℝ) ^ d.toNat)) *
          (∑ u ∈ Crude.intCube d K1, ∑ w ∈ Crude.intCube d K2,
            singletIn (x' + Plaquette.toTorus u) (x' + Plaquette.toTorus (u + w))
              (fun η => η x' = none) (fS s)) +
        ((2560 * (16 : ℝ) ^ d.toNat) / b_hi ^ (2 + 2 * d.toNat)) *
          (∑ u ∈ Crude.intCube d K1, ∑ u' ∈ Crude.intCube d K1,
            singletIn (x' + Plaquette.toTorus u) (x' + Plaquette.toTorus u')
              (fun η => η x' = none) (fS s)) := by
      intro x' hx'S s
      obtain ⟨hr_lo, hr_hi, _⟩ := hS_shell x' hx'S
      have hbx_le : b x' ≤ b_hi := layerScale_mono_right hς₀.le kc hr_hi.le
      have hbhi_le : b_hi ≤ 2 * b x' :=
        layerScale_succ_dyadic_le_two_mul hς₀.le kc m hr_lo
      have hbx_pos : 0 < b x' := whitneyScale_pos ς kc I x'
      have hscale_inv : 1 / (b x') ^ (2 + 2 * d.toNat) ≤
          (2 : ℝ) ^ (2 + 2 * d.toNat) / b_hi ^ (2 + 2 * d.toNat) := by
        rw [div_le_div_iff₀ (pow_pos hbx_pos _) (pow_pos hb_hi_pos _), one_mul, ← mul_pow]
        exact pow_le_pow_left₀ hb_hi_pos.le hbhi_le _
      have hB7_sub : Iᶜ.filter (fun z => torusMaxDist x' z ≤ ⌊7 * b x'⌋₊) ⊆ B7_hi x' := by
        intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzE, hdz⟩
        exact Finset.mem_filter.mpr ⟨hzE, hdz.trans (Nat.floor_mono (by linarith))⟩
      let g (p q : Sites d L) : ℝ := singletIn p q (fun η => η x' = none) (fS s)
      have hg_nn : ∀ p q, 0 ≤ g p q := fun p q => Crude.singletIn_nonneg p q _ (fS s)
      -- Enlarge `B7` to `B7_hi` and pull `320 / l^(2d)` out:
      have henlarge :
          ∑ z ∈ Iᶜ.filter (fun z => torusMaxDist x' z ≤ ⌊7 * b x'⌋₊),
            ∑ z' ∈ Iᶜ.filter (fun z' => torusMaxDist x' z' ≤ ⌊7 * b x'⌋₊),
              (320 / (l : ℝ) ^ (2 * d.toNat)) *
                ((∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ Wall.cellOf cell (cell z), g p q) +
                  (∑ p ∈ Wall.cellOf cell (cell z'), ∑ q ∈ Wall.cellOf cell (cell z'), g p q) +
                  (∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ Wall.cellOf cell (cell z'), g p q) +
                  (∑ p ∈ Wall.cellOf cell (cell z'), ∑ q ∈ Wall.cellOf cell (cell z), g p q)) ≤
          (320 / (l : ℝ) ^ (2 * d.toNat)) *
            ((2 * ((B7_hi x').card : ℝ) *
                ∑ z ∈ B7_hi x', ∑ p ∈ Wall.cellOf cell (cell z),
                  ∑ q ∈ Wall.cellOf cell (cell z), g p q) +
              (2 * ∑ z ∈ B7_hi x', ∑ z' ∈ B7_hi x',
                ∑ p ∈ Wall.cellOf cell (cell z),
                  ∑ q ∈ Wall.cellOf cell (cell z'), g p q)) := by
        have hsum_nn : ∀ z z' : Sites d L, 0 ≤ (320 / (l : ℝ) ^ (2 * d.toNat)) *
            ((∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ Wall.cellOf cell (cell z), g p q) +
              (∑ p ∈ Wall.cellOf cell (cell z'), ∑ q ∈ Wall.cellOf cell (cell z'), g p q) +
              (∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ Wall.cellOf cell (cell z'), g p q) +
              (∑ p ∈ Wall.cellOf cell (cell z'), ∑ q ∈ Wall.cellOf cell (cell z), g p q)) := by
          intro z z'
          refine mul_nonneg (by positivity)
            (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) <;>
            exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hg_nn _ _
        have h1 :
            ∑ z ∈ Iᶜ.filter (fun z => torusMaxDist x' z ≤ ⌊7 * b x'⌋₊),
              ∑ z' ∈ Iᶜ.filter (fun z' => torusMaxDist x' z' ≤ ⌊7 * b x'⌋₊),
                (320 / (l : ℝ) ^ (2 * d.toNat)) *
                  ((∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ Wall.cellOf cell (cell z), g p q) +
                    (∑ p ∈ Wall.cellOf cell (cell z'), ∑ q ∈ Wall.cellOf cell (cell z'), g p q) +
                    (∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ Wall.cellOf cell (cell z'), g p q) +
                    (∑ p ∈ Wall.cellOf cell (cell z'), ∑ q ∈ Wall.cellOf cell (cell z), g p q)) ≤
            ∑ z ∈ B7_hi x', ∑ z' ∈ B7_hi x',
              (320 / (l : ℝ) ^ (2 * d.toNat)) *
                ((∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ Wall.cellOf cell (cell z), g p q) +
                  (∑ p ∈ Wall.cellOf cell (cell z'), ∑ q ∈ Wall.cellOf cell (cell z'), g p q) +
                  (∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ Wall.cellOf cell (cell z'), g p q) +
                  (∑ p ∈ Wall.cellOf cell (cell z'), ∑ q ∈ Wall.cellOf cell (cell z), g p q)) := by
          refine (Finset.sum_le_sum fun z _ =>
            Finset.sum_le_sum_of_subset_of_nonneg hB7_sub fun z' _ _ => hsum_nn z z').trans ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg hB7_sub
            fun z _ _ => Finset.sum_nonneg fun z' _ => hsum_nn z z'
        refine h1.trans (le_of_eq ?_)
        simp only [← Finset.mul_sum]
        congr 1
        simp only [Finset.sum_add_distrib]
        have h1_same :
            ∑ z ∈ B7_hi x', ∑ _z' ∈ B7_hi x',
              ∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ Wall.cellOf cell (cell z), g p q =
            ((B7_hi x').card : ℝ) *
              ∑ z ∈ B7_hi x', ∑ p ∈ Wall.cellOf cell (cell z),
                ∑ q ∈ Wall.cellOf cell (cell z), g p q := by
          simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        have h2_same :
            ∑ _z ∈ B7_hi x', ∑ z' ∈ B7_hi x',
              ∑ p ∈ Wall.cellOf cell (cell z'), ∑ q ∈ Wall.cellOf cell (cell z'), g p q =
            ((B7_hi x').card : ℝ) *
              ∑ z ∈ B7_hi x', ∑ p ∈ Wall.cellOf cell (cell z),
                ∑ q ∈ Wall.cellOf cell (cell z), g p q := by
          rw [Finset.sum_const, nsmul_eq_mul]
        have hsym_cross :
            ∑ z ∈ B7_hi x', ∑ z' ∈ B7_hi x',
              ∑ p ∈ Wall.cellOf cell (cell z'), ∑ q ∈ Wall.cellOf cell (cell z), g p q =
            ∑ z ∈ B7_hi x', ∑ z' ∈ B7_hi x',
              ∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ Wall.cellOf cell (cell z'), g p q :=
          Finset.sum_comm
        rw [h1_same, h2_same, hsym_cross]
        ring
      -- Single-cell collapse helper: for any non-negative `φ : Sites d L → ℝ`,
      -- `∑ z ∈ B7_hi x', ∑ p ∈ D(z), φ p ≤ (2 l)^d * ∑ p ∈ Ball(x', K1), φ p`.
      let P1 := Finset.univ.filter fun p : Sites d L => torusMaxDist x' p ≤ K1
      let Q1 (p : Sites d L) := Finset.univ.filter fun q : Sites d L => torusMaxDist p q ≤ K2
      have hcollapse_one : ∀ (φ : Sites d L → ℝ), (∀ p, 0 ≤ φ p) →
          ∑ z ∈ B7_hi x', ∑ p ∈ Wall.cellOf cell (cell z), φ p ≤
            ((2 * (l : ℝ)) ^ d.toNat) * ∑ p ∈ P1, φ p := by
        intro φ hφ
        have hz_sub : ∀ z ∈ B7_hi x', Wall.cellOf cell (cell z) ⊆ P1 := by
          intro z hz p hp_cell
          rcases Finset.mem_filter.mp hz with ⟨hzE, hdz⟩
          have hcz : cell z = cell p := ((Finset.mem_filter.mp hp_cell).2).symm
          have hzp : torusMaxDist z p ≤ 2 * l := hp.diam_le z p (hEA z hzE) hcz
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ p, (Wall.torusMaxDist_triangle x' z p).trans (by dsimp [K1]; omega)⟩
        have hrew : ∀ z ∈ B7_hi x',
            ∑ p ∈ Wall.cellOf cell (cell z), φ p =
              ∑ p ∈ P1, if cell p = cell z then φ p else 0 := by
          intro z hz
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext p
          simp only [Finset.mem_filter, Wall.cellOf, Finset.mem_univ, true_and]
          exact ⟨fun h => ⟨hz_sub z hz (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩), h⟩,
            fun h => h.2⟩
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hφ p)
        by_cases hne : ((B7_hi x').filter (fun z => cell p = cell z)).Nonempty
        · obtain ⟨z₀, hz₀⟩ := hne
          rcases Finset.mem_filter.mp hz₀ with ⟨hz₀_B, hpz₀⟩
          have hpA : cell p ∈ A := hpz₀.symm ▸ hEA z₀ (Finset.mem_filter.mp hz₀_B).1
          have hsub_cell : (B7_hi x').filter (fun z => cell p = cell z) ⊆
              Wall.cellOf cell (cell p) := by
            intro z hz
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2.symm⟩
          have hnat : ((B7_hi x').filter (fun z => cell p = cell z)).card ≤ (2 * l) ^ d.toNat :=
            (Finset.card_le_card hsub_cell).trans (hp.card_hi p hpA)
          exact_mod_cast hnat
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
          positivity
      -- Bound same-cell inner sum:
      have hsame_le :
          ∑ z ∈ B7_hi x', ∑ p ∈ Wall.cellOf cell (cell z),
            ∑ q ∈ Wall.cellOf cell (cell z), g p q ≤
          ((2 * (l : ℝ)) ^ d.toNat) *
            ∑ u ∈ Crude.intCube d K1, ∑ w ∈ Crude.intCube d K2,
              g (x' + Plaquette.toTorus u) (x' + Plaquette.toTorus (u + w)) := by
        have h1 : ∀ z ∈ B7_hi x', ∀ p ∈ Wall.cellOf cell (cell z),
            ∑ q ∈ Wall.cellOf cell (cell z), g p q ≤ ∑ q ∈ Q1 p, g p q := by
          intro z hz p hp_cell
          have hzA : cell z ∈ A := hEA z (Finset.mem_filter.mp hz).1
          have hcz : cell z = cell p := ((Finset.mem_filter.mp hp_cell).2).symm
          have hsub_Q : Wall.cellOf cell (cell z) ⊆ Q1 p := by
            intro q hq_cell
            have hcq : cell z = cell q := ((Finset.mem_filter.mp hq_cell).2).symm
            have hpq : torusMaxDist p q ≤ 2 * l :=
              hp.diam_le p q (hcz ▸ hzA) (hcz.symm.trans hcq)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, hpq⟩
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_Q fun q _ _ => hg_nn p q
        have h2 : ∑ z ∈ B7_hi x', ∑ p ∈ Wall.cellOf cell (cell z),
            ∑ q ∈ Wall.cellOf cell (cell z), g p q ≤
            ((2 * (l : ℝ)) ^ d.toNat) * ∑ p ∈ P1, ∑ q ∈ Q1 p, g p q :=
          (Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun p hp' => h1 z hz p hp').trans
            (hcollapse_one (fun p => ∑ q ∈ Q1 p, g p q)
              fun p => Finset.sum_nonneg fun q _ => hg_nn p q)
        refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have h3 : ∀ p : Sites d L,
            ∑ q ∈ Q1 p, g p q ≤ ∑ w ∈ Crude.intCube d K2, g p (p + Plaquette.toTorus w) :=
          fun p => sum_ball_le_sum_intCube p K2 (fun q => hg_nn p q)
        refine (Finset.sum_le_sum fun p _ => h3 p).trans ?_
        refine (sum_ball_le_sum_intCube x' K1
          (g := fun p => ∑ w ∈ Crude.intCube d K2, g p (p + Plaquette.toTorus w))
          (fun p => Finset.sum_nonneg fun w _ => hg_nn _ _)).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
        rw [toTorus_add, ← add_assoc]
      -- Bound cross-cell inner sum:
      have hcross_le :
          ∑ z ∈ B7_hi x', ∑ z' ∈ B7_hi x',
            ∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ Wall.cellOf cell (cell z'), g p q ≤
          ((2 * (l : ℝ)) ^ d.toNat) * ((2 * (l : ℝ)) ^ d.toNat) *
            ∑ u ∈ Crude.intCube d K1, ∑ u' ∈ Crude.intCube d K1,
              g (x' + Plaquette.toTorus u) (x' + Plaquette.toTorus u') := by
        have hinner_z' : ∀ z : Sites d L,
            ∑ z' ∈ B7_hi x', ∑ p ∈ Wall.cellOf cell (cell z),
              ∑ q ∈ Wall.cellOf cell (cell z'), g p q ≤
            ((2 * (l : ℝ)) ^ d.toNat) *
              ∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ P1, g p q := by
          intro z
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_le_sum fun p _ => ?_
          exact hcollapse_one (fun q => g p q) (fun q => hg_nn p q)
        have houter_z :
            ∑ z ∈ B7_hi x', ((2 * (l : ℝ)) ^ d.toNat) *
              ∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ P1, g p q ≤
            ((2 * (l : ℝ)) ^ d.toNat) * (((2 * (l : ℝ)) ^ d.toNat) *
              ∑ p ∈ P1, ∑ q ∈ P1, g p q) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (hcollapse_one (fun p => ∑ q ∈ P1, g p q)
              fun p => Finset.sum_nonneg fun q _ => hg_nn p q)
            (by positivity)
        refine ((Finset.sum_le_sum fun z _ => hinner_z' z).trans houter_z).trans ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (Finset.sum_le_sum fun p _ =>
          sum_ball_le_sum_intCube x' K1 (g := fun q => g p q) (fun q => hg_nn p q)).trans ?_
        exact sum_ball_le_sum_intCube x' K1
          (g := fun p => ∑ u' ∈ Crude.intCube d K1, g p (x' + Plaquette.toTorus u'))
          fun p => Finset.sum_nonneg fun u' _ => hg_nn _ _
      have hB7_card : ((B7_hi x').card : ℝ) ≤ (15 * b_hi) ^ d.toNat :=
        card_ball_real_le hb1
      have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
      have hl_ne : (l : ℝ) ≠ 0 := hl_pos.ne'
      have hb_ne : b_hi ≠ 0 := hb_hi_pos.ne'
      have hcomb_pt := mul_le_mul hscale_inv henlarge
        (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun z' _ =>
          mul_nonneg (by positivity) (add_nonneg (add_nonneg (add_nonneg
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hg_nn _ _)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hg_nn _ _))
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hg_nn _ _))
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hg_nn _ _)))
        (by positivity)
      refine hcomb_pt.trans ?_
      have hsame_prod :
          2 * ((B7_hi x').card : ℝ) *
            (∑ z ∈ B7_hi x', ∑ p ∈ Wall.cellOf cell (cell z),
              ∑ q ∈ Wall.cellOf cell (cell z), g p q) ≤
          2 * ((15 * b_hi) ^ d.toNat) *
            (((2 * (l : ℝ)) ^ d.toNat) *
              ∑ u ∈ Crude.intCube d K1, ∑ w ∈ Crude.intCube d K2,
                g (x' + Plaquette.toTorus u) (x' + Plaquette.toTorus (u + w))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hB7_card zero_le_two) hsame_le
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => hg_nn _ _)
          (by positivity)
      have hcross_prod := mul_le_mul_of_nonneg_left hcross_le zero_le_two
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add hsame_prod hcross_prod) (by positivity))
        (by positivity)).trans (le_of_eq ?_)
      dsimp only [g]
      set S₁ := ∑ u ∈ Crude.intCube d K1, ∑ w ∈ Crude.intCube d K2,
        singletIn (x' + Plaquette.toTorus u) (x' + Plaquette.toTorus (u + w))
          (fun η => η x' = none) (fS s)
      set S₂ := ∑ u ∈ Crude.intCube d K1, ∑ u' ∈ Crude.intCube d K1,
        singletIn (x' + Plaquette.toTorus u) (x' + Plaquette.toTorus u')
          (fun η => η x' = none) (fS s)
      rw [mul_add, mul_add]
      congr 1
      · have hd1_ne : b_hi ^ (2 + 2 * d.toNat) * (l : ℝ) ^ (2 * d.toNat) ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ hb_ne) (pow_ne_zero _ hl_ne)
        have hd2_ne : b_hi ^ (2 + d.toNat) * (l : ℝ) ^ d.toNat ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ hb_ne) (pow_ne_zero _ hl_ne)
        rw [← mul_assoc, div_mul_div_comm, div_mul_eq_mul_div, div_mul_eq_mul_div,
          div_eq_div_iff hd1_ne hd2_ne]
        rw [show 2 + 2 * d.toNat = (2 + d.toNat) + d.toNat by omega,
          pow_add (2 : ℝ) (2 + d.toNat) d.toNat, pow_add (2 : ℝ) 2 d.toNat,
          pow_add b_hi (2 + d.toNat) d.toNat, pow_add b_hi 2 d.toNat,
          two_mul d.toNat, pow_add (l : ℝ) d.toNat d.toNat,
          mul_pow 15 b_hi, mul_pow 2 (l : ℝ)]
        have h120 : (2 : ℝ) ^ d.toNat * (2 : ℝ) ^ d.toNat * (15 : ℝ) ^ d.toNat * (2 : ℝ) ^ d.toNat =
            (120 : ℝ) ^ d.toNat := by
          rw [← mul_pow, ← mul_pow, ← mul_pow]; norm_num
        linear_combination
          (2560 * b_hi ^ 2 * b_hi ^ d.toNat * b_hi ^ d.toNat *
            (l : ℝ) ^ d.toNat * (l : ℝ) ^ d.toNat * S₁) * h120
      · set B_den := b_hi ^ (2 + 2 * d.toNat)
        have hd2_ne : B_den ≠ 0 := pow_ne_zero _ hb_ne
        have hd1_ne : B_den * (l : ℝ) ^ (2 * d.toNat) ≠ 0 :=
          mul_ne_zero hd2_ne (pow_ne_zero _ hl_ne)
        rw [← mul_assoc, div_mul_div_comm, div_mul_eq_mul_div, div_mul_eq_mul_div,
          div_eq_div_iff hd1_ne hd2_ne]
        rw [pow_add (2 : ℝ) 2 (2 * d.toNat), two_mul d.toNat,
          pow_add (2 : ℝ) d.toNat d.toNat, pow_add (l : ℝ) d.toNat d.toNat,
          mul_pow 2 (l : ℝ)]
        have h16 : (2 : ℝ) ^ d.toNat * (2 : ℝ) ^ d.toNat * (2 : ℝ) ^ d.toNat * (2 : ℝ) ^ d.toNat =
            (16 : ℝ) ^ d.toNat := by
          rw [← mul_pow, ← mul_pow, ← mul_pow]; norm_num
        linear_combination
          (2560 * B_den * (l : ℝ) ^ d.toNat * (l : ℝ) ^ d.toNat * S₂) * h16
    -- Sum `hx'_pt` over `s : Rd` and `x' ∈ S`, then apply `weighted_sum_readings_singletIn_offsets_le`:
    refine (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun x' hx' => hx'_pt x' hx' s).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hoff_bound : ∀ (u u' : Fin d.toNat → ℤ),
        (∀ j, |u j| ≤ (B_max : ℤ)) → (∀ j, |u' j| ≤ (B_max : ℤ)) →
        ∑ s : Rd, ∑ x' ∈ S,
          singletIn (x' + Plaquette.toTorus u) (x' + Plaquette.toTorus u')
            (fun η => η x' = none) (fS s) ≤
        (441 * Loops.loopConst d.toNat * b_hi ^ 2) *
          (2 * kinetic d (thicken d Rw S) f₀ +
            (C_read / (l : ℝ) ^ (2 * d.toNat)) * occupation d (thicken d Rw S) f₀) := by
      intro u u' hu hu'
      rw [Finset.sum_comm]
      have h1 := Crude.weighted_sum_readings_singletIn_offsets_le (d := d)
        hB_max_1 hL_loop (Z₀ := S) (wt := fun _ => (1 : ℝ)) (M := 1)
        (A_kin := 2) (B_occ := C_read / (l : ℝ) ^ (2 * d.toNat))
        zero_le_one zero_le_two (by positivity)
        (fun _ _ => ⟨zero_le_one, le_rfl⟩) hbond u u' hu hu'
      simp only [one_mul] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have hsq : (B_max : ℝ) ^ 2 ≤ 441 * b_hi ^ 2 := by
        calc
          (B_max : ℝ) ^ 2 ≤ (21 * b_hi) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hB_max_real 2
          _ = 441 * b_hi ^ 2 := by ring
      have hlc := (Loops.loopConst_pos d.toNat).le
      calc
        Loops.loopConst d.toNat * (B_max : ℝ) ^ 2
          ≤ Loops.loopConst d.toNat * (441 * b_hi ^ 2) := mul_le_mul_of_nonneg_left hsq hlc
        _ = 441 * Loops.loopConst d.toNat * b_hi ^ 2 := by ring
    have hmem_K1 : ∀ {u : Fin d.toNat → ℤ}, u ∈ Crude.intCube d K1 → ∀ j, |u j| ≤ (B_max : ℤ) := by
      intro u hu j
      rcases Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu j) with ⟨hlo, hhi⟩
      have hle : (K1 : ℤ) ≤ (B_max : ℤ) := by dsimp [K1, B_max]; omega
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hmem_K12 : ∀ {u w : Fin d.toNat → ℤ},
        u ∈ Crude.intCube d K1 → w ∈ Crude.intCube d K2 → ∀ j, |(u + w) j| ≤ (B_max : ℤ) := by
      intro u w hu hw j
      rcases Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu j) with ⟨hlo1, hhi1⟩
      rcases Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hw j) with ⟨hlo2, hhi2⟩
      have heq : (K1 : ℤ) + (K2 : ℤ) = (B_max : ℤ) := by dsimp [K1, K2, B_max]; omega
      simp only [Pi.add_apply]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hcard_K1 : ((Crude.intCube d K1).card : ℝ) ≤ (29 * b_hi) ^ d.toNat := by
      rw [Crude.intCube_card]
      have hfl : (⌊7 * b_hi⌋₊ : ℝ) ≤ 7 * b_hi := Nat.floor_le (by positivity)
      have h29 : ((2 * K1 + 1 : ℕ) : ℝ) ≤ 29 * b_hi := by
        dsimp only [K1]; push_cast; linarith only [hfl, h2l_bhi, hb1]
      rw [Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) h29 _
    have hcard_K2 : ((Crude.intCube d K2).card : ℝ) ≤ (5 * (l : ℝ)) ^ d.toNat := by
      rw [Crude.intCube_card]
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (show 1 ≤ l by omega)
      have h5 : ((2 * K2 + 1 : ℕ) : ℝ) ≤ 5 * (l : ℝ) := by
        dsimp only [K2]; push_cast; linarith only [hl1]
      rw [Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) h5 _
    set E_shell := 2 * kinetic d (thicken d Rw S) f₀ +
      (C_read / (l : ℝ) ^ (2 * d.toNat)) * occupation d (thicken d Rw S) f₀
    have hE_nn : 0 ≤ E_shell := by dsimp only [E_shell]; positivity
    have hlc_nn := (Loops.loopConst_pos d.toNat).le
    have hpart_same :
        ((2560 * (120 : ℝ) ^ d.toNat) / (b_hi ^ (2 + d.toNat) * (l : ℝ) ^ d.toNat)) *
          (∑ s : Rd, ∑ x' ∈ S, ∑ u ∈ Crude.intCube d K1, ∑ w ∈ Crude.intCube d K2,
            singletIn (x' + Plaquette.toTorus u) (x' + Plaquette.toTorus (u + w))
              (fun η => η x' = none) (fS s)) ≤
        (1128960 * (17400 : ℝ) ^ d.toNat * Loops.loopConst d.toNat) * E_shell := by
      have hswap :
          (∑ s : Rd, ∑ x' ∈ S, ∑ u ∈ Crude.intCube d K1, ∑ w ∈ Crude.intCube d K2,
            singletIn (x' + Plaquette.toTorus u) (x' + Plaquette.toTorus (u + w))
              (fun η => η x' = none) (fS s)) =
          ∑ u ∈ Crude.intCube d K1, ∑ w ∈ Crude.intCube d K2,
            ∑ s : Rd, ∑ x' ∈ S,
              singletIn (x' + Plaquette.toTorus u) (x' + Plaquette.toTorus (u + w))
                (fun η => η x' = none) (fS s) := by
        simp_rw [Finset.sum_comm (t := Crude.intCube d K1)]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp_rw [Finset.sum_comm (t := Crude.intCube d K2)]
      rw [hswap]
      have hsum_uw :
          ∑ u ∈ Crude.intCube d K1, ∑ w ∈ Crude.intCube d K2,
            ∑ s : Rd, ∑ x' ∈ S,
              singletIn (x' + Plaquette.toTorus u) (x' + Plaquette.toTorus (u + w))
                (fun η => η x' = none) (fS s) ≤
          ((29 * b_hi) ^ d.toNat) * ((5 * (l : ℝ)) ^ d.toNat) *
            ((441 * Loops.loopConst d.toNat * b_hi ^ 2) * E_shell) := by
        refine (Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun w hw =>
          hoff_bound u (u + w) (hmem_K1 hu) (hmem_K12 hu hw)).trans ?_
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [← mul_assoc ((Crude.intCube d K1).card : ℝ)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hcard_K1 hcard_K2 (Nat.cast_nonneg _) (by positivity))
          (by positivity)
      refine (mul_le_mul_of_nonneg_left hsum_uw (by positivity)).trans (le_of_eq ?_)
      have hden_ne : b_hi ^ (2 + d.toNat) * (l : ℝ) ^ d.toNat ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hb_hi_pos.ne')
          (pow_ne_zero _ (by exact_mod_cast (show l ≠ 0 by omega)))
      rw [div_mul_eq_mul_div, div_eq_iff hden_ne]
      rw [pow_add b_hi 2 d.toNat, mul_pow 29 b_hi, mul_pow 5 (l : ℝ)]
      have h17400 : (120 : ℝ) ^ d.toNat * (29 : ℝ) ^ d.toNat * (5 : ℝ) ^ d.toNat =
          (17400 : ℝ) ^ d.toNat := by
        rw [← mul_pow, ← mul_pow]; norm_num
      linear_combination
        (2560 * 441 * Loops.loopConst d.toNat * E_shell *
          b_hi ^ 2 * b_hi ^ d.toNat * (l : ℝ) ^ d.toNat) * h17400
    have hpart_cross :
        ((2560 * (16 : ℝ) ^ d.toNat) / b_hi ^ (2 + 2 * d.toNat)) *
          (∑ s : Rd, ∑ x' ∈ S, ∑ u ∈ Crude.intCube d K1, ∑ u' ∈ Crude.intCube d K1,
            singletIn (x' + Plaquette.toTorus u) (x' + Plaquette.toTorus u')
              (fun η => η x' = none) (fS s)) ≤
        (1128960 * (13456 : ℝ) ^ d.toNat * Loops.loopConst d.toNat) * E_shell := by
      have hswap :
          (∑ s : Rd, ∑ x' ∈ S, ∑ u ∈ Crude.intCube d K1, ∑ u' ∈ Crude.intCube d K1,
            singletIn (x' + Plaquette.toTorus u) (x' + Plaquette.toTorus u')
              (fun η => η x' = none) (fS s)) =
          ∑ u ∈ Crude.intCube d K1, ∑ u' ∈ Crude.intCube d K1,
            ∑ s : Rd, ∑ x' ∈ S,
              singletIn (x' + Plaquette.toTorus u) (x' + Plaquette.toTorus u')
                (fun η => η x' = none) (fS s) := by
        trans (∑ s : Rd, ∑ u ∈ Crude.intCube d K1, ∑ u' ∈ Crude.intCube d K1, ∑ x' ∈ S,
          singletIn (x' + Plaquette.toTorus u) (x' + Plaquette.toTorus u')
            (fun η => η x' = none) (fS s))
        · refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
      rw [hswap]
      have hsum_uu :
          ∑ u ∈ Crude.intCube d K1, ∑ u' ∈ Crude.intCube d K1,
            ∑ s : Rd, ∑ x' ∈ S,
              singletIn (x' + Plaquette.toTorus u) (x' + Plaquette.toTorus u')
                (fun η => η x' = none) (fS s) ≤
          ((29 * b_hi) ^ d.toNat) * ((29 * b_hi) ^ d.toNat) *
            ((441 * Loops.loopConst d.toNat * b_hi ^ 2) * E_shell) := by
        refine (Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun u' hu' =>
          hoff_bound u u' (hmem_K1 hu) (hmem_K1 hu')).trans ?_
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [← mul_assoc ((Crude.intCube d K1).card : ℝ)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hcard_K1 hcard_K1 (Nat.cast_nonneg _) (by positivity))
          (by positivity)
      refine (mul_le_mul_of_nonneg_left hsum_uu (by positivity)).trans (le_of_eq ?_)
      have hden_ne : b_hi ^ (2 + 2 * d.toNat) ≠ 0 := pow_ne_zero _ hb_hi_pos.ne'
      rw [div_mul_eq_mul_div, div_eq_iff hden_ne]
      rw [pow_add b_hi 2 (2 * d.toNat), two_mul d.toNat, pow_add b_hi d.toNat d.toNat,
        mul_pow 29 b_hi]
      have h13456 : (16 : ℝ) ^ d.toNat * (29 : ℝ) ^ d.toNat * (29 : ℝ) ^ d.toNat =
          (13456 : ℝ) ^ d.toNat := by
        rw [← mul_pow, ← mul_pow]; norm_num
      linear_combination
        (2560 * 441 * Loops.loopConst d.toNat * E_shell *
          b_hi ^ 2 * b_hi ^ d.toNat * b_hi ^ d.toNat) * h13456
    refine (add_le_add hpart_same hpart_cross).trans_eq ?_
    unfold shellSingletConst
    ring

/-- **Deterministic single-shell reading-summed crowded-cell bound**:
on any shell `S ⊆ Iᶜ` where `2^m ≤ r_I(x') < 2^(m+1)` and `2 l < 7 b(x')`, summing the
crowded-cell term of `cellPairPrice` over `s : Rd` via uniform sliding cubes of side `⌊b_hi⌋₊`,
`WeakExchange.crowded_cells_hole_sum_le`, and `Crude.sum_closeHoleWt_le` cancels both `b_hi` and
`l`, bounding by `shellCrowdedConst d * kinetic d (thicken d Rw S) f₀`. -/
theorem shell_crowded_readings_le
    {ς ζ R : ℝ} {kc l m : ℕ}
    (hς₀ : 0 < ς)
    (hς_shell : ((24 * (d.toNat : ℝ) + 4) * 21 + 2) * ς ≤ 1 / 4)
    (hl : 4 ≤ l) (hζR_pos : 0 ≤ ζ * R)
    (hkc_lo : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hL_4l : 4 * l + 1 ≤ L)
    (hL_ζR : (1 / 4 : ℝ) * (ζ * R) + 6 < (L : ℝ))
    (I S : Region d L) (hSE : S ⊆ Iᶜ)
    (hS_shell : ∀ x' ∈ S, 2 ^ m ≤ Whitney.torusDist I x' ∧
      Whitney.torusDist I x' < 2 ^ (m + 1) ∧
      2 * (l : ℝ) < 7 * whitneyScale ς kc I x')
    {cell : Sites d L → ι} {A : Finset ι} (hEA : ∀ x ∈ Iᶜ, cell x ∈ A)
    (hp : Wall.IsCellPartition d l cell A)
    {f₀ : TJConf (Sites d L) → H} {fS : Rd → TJConf (Sites d L) → H}
    (hnorm : Crude.PreservesHoles fS f₀) :
    let b := whitneyScale ς kc I
    let b_hi := Crude.layerScale ς kc (2 ^ (m + 1))
    let B_max : ℕ := ⌊7 * b_hi⌋₊ + 4 * l
    let Rw : ℝ := ((24 * d.toNat + 4) * B_max : ℕ)
    ∑ s : Rd, ∑ x' ∈ S,
      (1 / (b x') ^ (2 + 2 * d.toNat)) *
        ∑ z ∈ Iᶜ.filter (fun z => torusMaxDist x' z ≤ ⌊7 * b x'⌋₊),
          ∑ z' ∈ Iᶜ.filter (fun z' => torusMaxDist x' z' ≤ ⌊7 * b x'⌋₊),
            4 * (crowdedCellHoleWt d cell (l ^ d.toNat / 2) x' (cell z) (fS s) +
              crowdedCellHoleWt d cell (l ^ d.toNat / 2) x' (cell z') (fS s)) ≤
      shellCrowdedConst d * kinetic d (thicken d Rw S) f₀ := by
  intro b b_hi B_max Rw
  have hK_nn := Crude.kinetic_nonneg d (thicken d Rw S) f₀
  have hC_nn := shellCrowdedConst_nonneg d
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp only [Finset.sum_empty, Finset.sum_const_zero]
    positivity
  · obtain ⟨_, hr₀_hi, hlarge₀⟩ := hS_shell x₀ hx₀
    obtain ⟨hb1_lt, h2l_bhi, _, hb_hi_kc⟩ :=
      layerScale_dyadic_active_bounds hς₀.le hl hr₀_hi hlarge₀
    have hb_hi_pos : 0 < b_hi := zero_lt_one.trans hb1_lt
    have hb1 : 1 ≤ b_hi := hb1_lt.le
    set h_crowd : ℕ := l ^ d.toNat / 2
    have hcrowd2 : 2 ≤ h_crowd := by
      have := four_le_l_pow_dim (d := d) (show 2 ≤ l by omega)
      dsimp only [h_crowd]; omega
    let B7_hi (x' : Sites d L) : Region d L :=
      Iᶜ.filter fun z => torusMaxDist x' z ≤ ⌊7 * b_hi⌋₊
    -- Step 1: Sum over `s : Rd` first via `sum_readings_crowdedCellHoleWt` and simplify to `B7_hi`:
    have hstep1 :
        ∑ s : Rd, ∑ x' ∈ S,
          (1 / (b x') ^ (2 + 2 * d.toNat)) *
            ∑ z ∈ Iᶜ.filter (fun z => torusMaxDist x' z ≤ ⌊7 * b x'⌋₊),
              ∑ z' ∈ Iᶜ.filter (fun z' => torusMaxDist x' z' ≤ ⌊7 * b x'⌋₊),
                4 * (crowdedCellHoleWt d cell h_crowd x' (cell z) (fS s) +
                  crowdedCellHoleWt d cell h_crowd x' (cell z') (fS s)) ≤
        (32 * (60 : ℝ) ^ d.toNat / b_hi ^ (2 + d.toNat)) *
          ∑ x' ∈ S, ∑ z ∈ B7_hi x', crowdedCellHoleWt d cell h_crowd x' (cell z) f₀ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun x' hx'S => ?_
      obtain ⟨hr_lo, hr_hi, _⟩ := hS_shell x' hx'S
      have hbx_pos : 0 < b x' := whitneyScale_pos ς kc I x'
      have hbhi_le : b_hi ≤ 2 * b x' :=
        layerScale_succ_dyadic_le_two_mul hς₀.le kc m hr_lo
      have hscale_inv : 1 / (b x') ^ (2 + 2 * d.toNat) ≤
          (2 : ℝ) ^ (2 + 2 * d.toNat) / b_hi ^ (2 + 2 * d.toNat) := by
        rw [div_le_div_iff₀ (pow_pos hbx_pos _) (pow_pos hb_hi_pos _), one_mul, ← mul_pow]
        exact pow_le_pow_left₀ hb_hi_pos.le hbhi_le _
      have hB7_sub : Iᶜ.filter (fun z => torusMaxDist x' z ≤ ⌊7 * b x'⌋₊) ⊆ B7_hi x' := by
        intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzE, hdz⟩
        have hbx_le : b x' ≤ b_hi := layerScale_mono_right hς₀.le kc hr_hi.le
        exact Finset.mem_filter.mpr ⟨hzE, hdz.trans (Nat.floor_mono (by linarith))⟩
      rw [← Finset.mul_sum]
      have hs_eq :
          ∑ s : Rd,
            ∑ z ∈ Iᶜ.filter (fun z => torusMaxDist x' z ≤ ⌊7 * b x'⌋₊),
              ∑ z' ∈ Iᶜ.filter (fun z' => torusMaxDist x' z' ≤ ⌊7 * b x'⌋₊),
                4 * (crowdedCellHoleWt d cell h_crowd x' (cell z) (fS s) +
                  crowdedCellHoleWt d cell h_crowd x' (cell z') (fS s)) =
          ∑ z ∈ Iᶜ.filter (fun z => torusMaxDist x' z ≤ ⌊7 * b x'⌋₊),
            ∑ z' ∈ Iᶜ.filter (fun z' => torusMaxDist x' z' ≤ ⌊7 * b x'⌋₊),
              4 * (crowdedCellHoleWt d cell h_crowd x' (cell z) f₀ +
                crowdedCellHoleWt d cell h_crowd x' (cell z') f₀) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z' _ => ?_
        rw [← Finset.mul_sum, Finset.sum_add_distrib,
          sum_readings_crowdedCellHoleWt hnorm, sum_readings_crowdedCellHoleWt hnorm]
      rw [hs_eq]
      have hB7_enlarge :
          ∑ z ∈ Iᶜ.filter (fun z => torusMaxDist x' z ≤ ⌊7 * b x'⌋₊),
            ∑ z' ∈ Iᶜ.filter (fun z' => torusMaxDist x' z' ≤ ⌊7 * b x'⌋₊),
              4 * (crowdedCellHoleWt d cell h_crowd x' (cell z) f₀ +
                crowdedCellHoleWt d cell h_crowd x' (cell z') f₀) ≤
          8 * ((15 * b_hi) ^ d.toNat) *
            ∑ z ∈ B7_hi x', crowdedCellHoleWt d cell h_crowd x' (cell z) f₀ := by
        have hnn : ∀ z z', 0 ≤ 4 * (crowdedCellHoleWt d cell h_crowd x' (cell z) f₀ +
            crowdedCellHoleWt d cell h_crowd x' (cell z') f₀) := fun z z' =>
          mul_nonneg (by norm_num) (add_nonneg (crowdedCellHoleWt_nonneg cell h_crowd x' _ f₀)
            (crowdedCellHoleWt_nonneg cell h_crowd x' _ f₀))
        have h1 :
            ∑ z ∈ Iᶜ.filter (fun z => torusMaxDist x' z ≤ ⌊7 * b x'⌋₊),
              ∑ z' ∈ Iᶜ.filter (fun z' => torusMaxDist x' z' ≤ ⌊7 * b x'⌋₊),
                4 * (crowdedCellHoleWt d cell h_crowd x' (cell z) f₀ +
                  crowdedCellHoleWt d cell h_crowd x' (cell z') f₀) ≤
            ∑ z ∈ B7_hi x', ∑ z' ∈ B7_hi x',
              4 * (crowdedCellHoleWt d cell h_crowd x' (cell z) f₀ +
                crowdedCellHoleWt d cell h_crowd x' (cell z') f₀) := by
          refine (Finset.sum_le_sum fun z _ =>
            Finset.sum_le_sum_of_subset_of_nonneg hB7_sub fun z' _ _ => hnn z z').trans ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg hB7_sub
            fun z _ _ => Finset.sum_nonneg fun z' _ => hnn z z'
        have h2 : ∑ z ∈ B7_hi x', ∑ z' ∈ B7_hi x',
            4 * (crowdedCellHoleWt d cell h_crowd x' (cell z) f₀ +
              crowdedCellHoleWt d cell h_crowd x' (cell z') f₀) =
            8 * ((B7_hi x').card : ℝ) *
              ∑ z ∈ B7_hi x', crowdedCellHoleWt d cell h_crowd x' (cell z) f₀ := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib]
          have h2a : ∑ z ∈ B7_hi x', ∑ _z' ∈ B7_hi x',
              crowdedCellHoleWt d cell h_crowd x' (cell z) f₀ =
              ((B7_hi x').card : ℝ) *
                ∑ z ∈ B7_hi x', crowdedCellHoleWt d cell h_crowd x' (cell z) f₀ := by
            simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          have h2b : ∑ _z ∈ B7_hi x', ∑ z' ∈ B7_hi x',
              crowdedCellHoleWt d cell h_crowd x' (cell z') f₀ =
              ((B7_hi x').card : ℝ) *
                ∑ z ∈ B7_hi x', crowdedCellHoleWt d cell h_crowd x' (cell z) f₀ := by
            rw [Finset.sum_const, nsmul_eq_mul]
          rw [h2a, h2b]
          ring
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (card_ball_real_le hb1) (by norm_num))
          (Finset.sum_nonneg fun z _ => crowdedCellHoleWt_nonneg cell h_crowd x' _ f₀))
      refine (mul_le_mul hscale_inv hB7_enlarge
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg (by norm_num) (add_nonneg (crowdedCellHoleWt_nonneg cell h_crowd x' _ f₀)
            (crowdedCellHoleWt_nonneg cell h_crowd x' _ f₀)))
        (by positivity)).trans (le_of_eq ?_)
      have hbd_ne : b_hi ^ d.toNat ≠ 0 := pow_ne_zero _ hb_hi_pos.ne'
      have hnum : (2 : ℝ) ^ (2 + 2 * d.toNat) * (8 * (15 * b_hi) ^ d.toNat) =
          (32 * (60 : ℝ) ^ d.toNat) * b_hi ^ d.toNat := by
        rw [pow_add (2 : ℝ) 2 (2 * d.toNat), two_mul d.toNat, pow_add (2 : ℝ) d.toNat d.toNat,
          mul_pow 15 b_hi]
        have h60 : (2 : ℝ) ^ d.toNat * (2 : ℝ) ^ d.toNat * (15 : ℝ) ^ d.toNat =
            (60 : ℝ) ^ d.toNat := by
          rw [← mul_pow, ← mul_pow]; norm_num
        linear_combination (32 * b_hi ^ d.toNat) * h60
      have hden : b_hi ^ (2 + 2 * d.toNat) = b_hi ^ (2 + d.toNat) * b_hi ^ d.toNat := by
        rw [show 2 + 2 * d.toNat = (2 + d.toNat) + d.toNat by omega, pow_add]
      rw [← mul_assoc, div_mul_eq_mul_div, hnum, hden, mul_div_mul_right _ _ hbd_ne]
    -- Step 2: Uniform sliding cubes of side `q_m = ⌊b_hi⌋₊`
    set q_m : ℕ := ⌊b_hi⌋₊
    have hqm1 : 1 ≤ q_m := (Nat.one_le_floor_iff b_hi).mpr hb1
    have hqm_pos : 0 < q_m := by omega
    have hqm_le_bhi : (q_m : ℝ) ≤ b_hi := Nat.floor_le hb_hi_pos.le
    have hbhi_half_qm : b_hi / 2 ≤ (q_m : ℝ) := half_le_floor_of_one_le hb1
    have hqmL : q_m ≤ L := by
      have hb_ζR : b_hi ≤ ς * (ζ * R) := hb_hi_kc.trans (by linarith only [hkc_lo])
      have hς14 : ς ≤ 1 / 4 := by
        have hd : 0 ≤ (d.toNat : ℝ) := Nat.cast_nonneg _
        nlinarith [hς_shell, hς₀]
      have hlt : (q_m : ℝ) < (L : ℝ) := by
        have h1 : b_hi ≤ (1 / 4 : ℝ) * (ζ * R) :=
          hb_ζR.trans (mul_le_mul_of_nonneg_right hς14 hζR_pos)
        linarith only [hqm_le_bhi, h1, hL_ζR]
      exact (Nat.cast_lt.mp hlt).le
    let U_m : Region d L := Finset.univ.filter fun c => (cube q_m c ∩ S).Nonempty
    set R_cell : ℕ := q_m + ⌊7 * b_hi⌋₊ + 2 * l
    have hR_cell_le : (R_cell : ℝ) ≤ 15 * b_hi := by
      have hfl : (⌊7 * b_hi⌋₊ : ℝ) ≤ 7 * b_hi := Nat.floor_le (by positivity)
      dsimp only [R_cell]
      push_cast
      linarith only [hqm_le_bhi, hfl, h2l_bhi]
    have hsliding :
        ∑ x' ∈ S, ∑ z ∈ B7_hi x', crowdedCellHoleWt d cell h_crowd x' (cell z) f₀ ≤
          ((2 / b_hi) ^ d.toNat) *
            ∑ c ∈ U_m, ∑ x' ∈ cube q_m c ∩ S, ∑ z ∈ B7_hi x',
              crowdedCellHoleWt d cell h_crowd x' (cell z) f₀ := by
      have hcov_x' : ∀ x' ∈ S,
          (1 : ℝ) ≤ ((2 / b_hi) ^ d.toNat) *
            ∑ c ∈ U_m, if x' ∈ cube q_m c then (1 : ℝ) else 0 := by
        intro x' hx'S
        have hsub_U : Finset.univ.filter (fun c : Sites d L => x' ∈ cube q_m c) ⊆
            U_m.filter (fun c => x' ∈ cube q_m c) := by
          intro c hc
          have hxc : x' ∈ cube q_m c := (Finset.mem_filter.mp hc).2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨x', Finset.mem_inter.mpr ⟨hxc, hx'S⟩⟩⟩, hxc⟩
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard : (b_hi / 2) ^ d.toNat ≤
            ((U_m.filter fun c => x' ∈ cube q_m c).card : ℝ) :=
          (pow_le_pow_left₀ (by positivity) hbhi_half_qm _).trans
            ((card_cubes_containing_ge hqm1 hqmL x').trans
              (Nat.cast_le.mpr (Finset.card_le_card hsub_U)))
        calc
          (1 : ℝ) = ((2 / b_hi) ^ d.toNat) * ((b_hi / 2) ^ d.toNat) := by
            rw [← mul_pow, div_mul_div_cancel₀ hb_hi_pos.ne', div_self two_ne_zero, one_pow]
          _ ≤ ((2 / b_hi) ^ d.toNat) * ((U_m.filter fun c => x' ∈ cube q_m c).card : ℝ) :=
            mul_le_mul_of_nonneg_left hcard (by positivity)
      have hpt_x' : ∀ x' ∈ S,
          (∑ z ∈ B7_hi x', crowdedCellHoleWt d cell h_crowd x' (cell z) f₀) ≤
            ((2 / b_hi) ^ d.toNat) *
              ∑ c ∈ U_m, if x' ∈ cube q_m c then
                ∑ z ∈ B7_hi x', crowdedCellHoleWt d cell h_crowd x' (cell z) f₀ else 0 := by
        intro x' hx'S
        have hnn : 0 ≤ ∑ z ∈ B7_hi x', crowdedCellHoleWt d cell h_crowd x' (cell z) f₀ :=
          Finset.sum_nonneg fun z _ => crowdedCellHoleWt_nonneg cell h_crowd x' _ f₀
        have hmul := mul_le_mul_of_nonneg_right (hcov_x' x' hx'S) hnn
        rw [one_mul] at hmul
        refine hmul.trans_eq ?_
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs <;> ring
      refine (Finset.sum_le_sum hpt_x').trans_eq ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x'
      simp [Finset.mem_inter, and_comm]
    -- Step 3: Per-cube bound via `WeakExchange.crowded_cells_hole_sum_le`
    let b_param : ℝ := (7 / 2 : ℝ) * b_hi
    have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
    have hlb_param : (l : ℝ) ≤ b_param := by dsimp only [b_param]; linarith only [h2l_bhi]
    let Z_shell : Region d L := thicken d (R_cell : ℝ) S
    have hcube_bound : ∀ c ∈ U_m,
        ∑ x' ∈ cube q_m c ∩ S, ∑ z ∈ B7_hi x',
          crowdedCellHoleWt d cell h_crowd x' (cell z) f₀ ≤
        ((2 * (18 : ℝ) ^ d.toNat * (7 / 2 : ℝ) ^ (2 + d.toNat)) *
          b_hi ^ (2 + d.toNat) * (l : ℝ)⁻¹ ^ 2) *
          ∑ u ∈ Z_shell.filter (fun u => torusMaxDist u c ≤ R_cell + q_m),
            Crude.closeHoleWt d (2 * l) u f₀ := by
      intro c hcU
      let x₀_c : Sites d L := (Finset.mem_filter.mp hcU).2.choose
      have hx₀_mem : x₀_c ∈ cube q_m c ∩ S := (Finset.mem_filter.mp hcU).2.choose_spec
      rcases Finset.mem_inter.mp hx₀_mem with ⟨hx₀_cube, hx₀_S⟩
      let Ball_c : Region d L := Finset.univ.filter fun w => torusMaxDist x₀_c w ≤ R_cell
      let C_c : Finset ι :=
        A.filter fun i => (Wall.cellOf cell i).Nonempty ∧ Wall.cellOf cell i ⊆ Ball_c
      -- Check `|C_c| ≤ 9^d * (b_param / l)^d`:
      have hCc_card : (C_c.card : ℝ) ≤ (9 : ℝ) ^ d.toNat * (b_param / (l : ℝ)) ^ d.toNat := by
        have hdisj : (C_c : Set ι).PairwiseDisjoint (Wall.cellOf cell) := by
          intro i₁ _ i₂ _ hne
          refine Finset.disjoint_left.mpr fun u hu₁ hu₂ => ?_
          exact hne (((Finset.mem_filter.mp hu₁).2).symm.trans (Finset.mem_filter.mp hu₂).2)
        have hbi_sub : C_c.biUnion (Wall.cellOf cell) ⊆ Ball_c :=
          Finset.biUnion_subset.mpr fun i hi => (Finset.mem_filter.mp hi).2.2
        have hlo_each : ∀ i ∈ C_c, l ^ d.toNat ≤ (Wall.cellOf cell i).card := by
          intro i hi
          rcases Finset.mem_filter.mp hi with ⟨hiA, ⟨w, hw⟩, _⟩
          have hcw : cell w = i := (Finset.mem_filter.mp hw).2
          simpa only [hcw] using hp.card_lo w (hcw ▸ hiA)
        have hnat : C_c.card * l ^ d.toNat ≤ (2 * R_cell + 1) ^ d.toNat := by
          calc
            C_c.card * l ^ d.toNat = ∑ _i ∈ C_c, l ^ d.toNat := by
              rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ i ∈ C_c, (Wall.cellOf cell i).card := Finset.sum_le_sum hlo_each
            _ = (C_c.biUnion (Wall.cellOf cell)).card := (Finset.card_biUnion hdisj).symm
            _ ≤ Ball_c.card := Finset.card_le_card hbi_sub
            _ ≤ (2 * R_cell + 1) ^ d.toNat := card_ball_le_intCube Finset.univ x₀_c R_cell
        have hreal : (C_c.card : ℝ) * (l : ℝ) ^ d.toNat ≤ (31 * b_hi) ^ d.toNat := by
          have h1 : (C_c.card : ℝ) * (l : ℝ) ^ d.toNat ≤ ((2 * R_cell + 1 : ℕ) : ℝ) ^ d.toNat := by
            exact_mod_cast hnat
          have h31 : ((2 * R_cell + 1 : ℕ) : ℝ) ≤ 31 * b_hi := by
            push_cast; linarith only [hR_cell_le, hb1]
          exact h1.trans (pow_le_pow_left₀ (by positivity) h31 _)
        have h31_le : 31 * b_hi ≤ 9 * b_param := by
          dsimp only [b_param]; linarith only [hb1]
        have h9 : (C_c.card : ℝ) * (l : ℝ) ^ d.toNat ≤ (9 * b_param) ^ d.toNat :=
          hreal.trans (pow_le_pow_left₀ (by positivity) h31_le _)
        rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hl_pos _)]
        simpa only [mul_pow] using h9
      -- Every `z ∈ B7_hi x'` (with `x' ∈ cube q_m c ∩ S`) has `cell z ∈ C_c`:
      have hcell_mem_Cc : ∀ x' ∈ cube q_m c ∩ S, ∀ z ∈ B7_hi x', cell z ∈ C_c := by
        intro x' hx' z hz
        rcases Finset.mem_inter.mp hx' with ⟨hx'_cube, _⟩
        rcases Finset.mem_filter.mp hz with ⟨hzE, hdz⟩
        have hzA : cell z ∈ A := hEA z hzE
        have hxx' : torusMaxDist x₀_c x' ≤ q_m :=
          (Whitney.torusMaxDist_lt_of_mem_cube hqm_pos hqmL hx₀_cube hx'_cube).le
        refine Finset.mem_filter.mpr ⟨hzA, ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl⟩⟩, ?_⟩
        intro w hw
        have hzw : torusMaxDist z w ≤ 2 * l :=
          hp.diam_le z w hzA ((Finset.mem_filter.mp hw).2).symm
        have hx₀w : torusMaxDist x₀_c w ≤ R_cell := by
          have t1 := Wall.torusMaxDist_triangle x₀_c x' w
          have t2 := Wall.torusMaxDist_triangle x' z w
          dsimp only [R_cell]; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hx₀w⟩
      -- Also every `x' ∈ cube q_m c ∩ S` itself has `cell x' ∈ C_c`:
      have hx'_mem_Cc : ∀ x' ∈ cube q_m c ∩ S, cell x' ∈ C_c := by
        intro x' hx'
        have hx'E : x' ∈ Iᶜ := hSE (Finset.mem_inter.mp hx').2
        exact hcell_mem_Cc x' hx' x'
          (Finset.mem_filter.mpr ⟨hx'E, by rw [Wall.torusMaxDist_self]; exact Nat.zero_le _⟩)
      -- Pointwise per-configuration `η` inequality using `crowded_cells_hole_sum_le`:
      have hη_pt : ∀ η : TJConf (Sites d L),
          ∑ x' ∈ cube q_m c ∩ S, ∑ z ∈ B7_hi x',
            (if η x' = none ∧ h_crowd ≤ (Wall.cellOf cell (cell z) ∩ holes η).card
              then (1 : ℝ) else 0) ≤
          ((2 * (18 : ℝ) ^ d.toNat * (7 / 2 : ℝ) ^ (2 + d.toNat)) *
            b_hi ^ (2 + d.toNat) * (l : ℝ)⁻¹ ^ 2) *
            ∑ u ∈ Z_shell.filter (fun u => torusMaxDist u c ≤ R_cell + q_m),
              (if η u = none ∧ ∃ w ∈ holes η, w ≠ u ∧ torusMaxDist u w ≤ 2 * l
                then (1 : ℝ) else 0) := by
        intro η
        let h_η (i : ι) : ℕ := (Wall.cellOf cell i ∩ holes η).card
        let m'_η : ℝ := ((C_c.filter fun i => h_crowd ≤ h_η i).card : ℝ)
        let H_η : ℝ := ∑ i ∈ C_c, (h_η i : ℝ)
        -- Inner `z` sum for fixed `x' ∈ cube q_m c ∩ S`:
        have hz_sum_le : ∀ x' ∈ cube q_m c ∩ S,
            ∑ z ∈ B7_hi x',
              (if η x' = none ∧ h_crowd ≤ (Wall.cellOf cell (cell z) ∩ holes η).card
                then (1 : ℝ) else 0) ≤
            (if x' ∈ holes η then (1 : ℝ) else 0) * (((2 * (l : ℝ)) ^ d.toNat) * m'_η) := by
          intro x' hx'
          by_cases hx'_hole : η x' = none
          · have hx'_in : x' ∈ holes η := Exclusion.mem_holes.mpr hx'_hole
            rw [ite_eq_left hx'_in, one_mul]
            have hsub_sum :
                ∑ z ∈ B7_hi x',
                  (if η x' = none ∧ h_crowd ≤ h_η (cell z) then (1 : ℝ) else 0) ≤
                ∑ i ∈ C_c.filter (fun i => h_crowd ≤ h_η i),
                  ((Wall.cellOf cell i).card : ℝ) := by
              have h1 : ∀ z ∈ B7_hi x',
                  (if η x' = none ∧ h_crowd ≤ h_η (cell z) then (1 : ℝ) else 0) =
                  ∑ i ∈ C_c.filter (fun i => h_crowd ≤ h_η i),
                    if cell z = i then (1 : ℝ) else 0 := by
                intro z hz
                have hiC : cell z ∈ C_c := hcell_mem_Cc x' hx' z hz
                by_cases hcr : h_crowd ≤ h_η (cell z)
                · rw [ite_eq_left ⟨hx'_hole, hcr⟩, Finset.sum_eq_single (cell z)]
                  · simp
                  · intro i _ hne; exact ite_eq_right hne.symm
                  · intro hnot
                    exact (hnot (Finset.mem_filter.mpr ⟨hiC, hcr⟩)).elim
                · rw [ite_eq_right (fun h => hcr h.2)]
                  symm
                  refine Finset.sum_eq_zero fun i hi => ?_
                  rw [ite_eq_right]
                  rintro rfl
                  exact hcr (Finset.mem_filter.mp hi).2
              rw [Finset.sum_congr rfl h1, Finset.sum_comm]
              refine Finset.sum_le_sum fun i _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              have hsub_i : (B7_hi x').filter (fun z => cell z = i) ⊆ Wall.cellOf cell i :=
                fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2⟩
              exact_mod_cast Finset.card_le_card hsub_i
            refine hsub_sum.trans ?_
            have hhi_each : ∀ i ∈ C_c.filter (fun i => h_crowd ≤ h_η i),
                ((Wall.cellOf cell i).card : ℝ) ≤ (2 * (l : ℝ)) ^ d.toNat := by
              intro i hi
              rcases Finset.mem_filter.mp (Finset.mem_filter.mp hi).1 with ⟨hiA, ⟨w, hw⟩, _⟩
              have hcw : cell w = i := (Finset.mem_filter.mp hw).2
              have hnat : (Wall.cellOf cell i).card ≤ (2 * l) ^ d.toNat := by
                simpa only [hcw] using hp.card_hi w (hcw ▸ hiA)
              simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using
                (Nat.cast_le.mpr hnat : ((Wall.cellOf cell i).card : ℝ) ≤ _)
            refine (Finset.sum_le_sum hhi_each).trans_eq ?_
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          · have hx'_notin : x' ∉ holes η := fun h => hx'_hole (Exclusion.mem_holes.mp h)
            rw [ite_eq_right hx'_notin, zero_mul]
            exact le_of_eq (Finset.sum_eq_zero fun z _ => ite_eq_right fun h => hx'_hole h.1)
        -- Outer `x'` sum bounded by `H_η`:
        have hx'_sum_H :
            ∑ x' ∈ cube q_m c ∩ S, (if x' ∈ holes η then (1 : ℝ) else 0) ≤ H_η := by
          have hdisj : (C_c : Set ι).PairwiseDisjoint (fun i => Wall.cellOf cell i ∩ holes η) := by
            intro i₁ _ i₂ _ hne
            refine Finset.disjoint_left.mpr fun u hu₁ hu₂ => ?_
            have c1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu₁).1).2
            have c2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu₂).1).2
            exact hne (c1.symm.trans c2)
          have hsub_bi : (cube q_m c ∩ S).filter (fun x' => x' ∈ holes η) ⊆
              C_c.biUnion (fun i => Wall.cellOf cell i ∩ holes η) := by
            intro x' hx'
            rcases Finset.mem_filter.mp hx' with ⟨hx'cS, hx'h⟩
            exact Finset.mem_biUnion.mpr
              ⟨cell x', hx'_mem_Cc x' hx'cS,
                Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x', rfl⟩, hx'h⟩⟩
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hnat : ((cube q_m c ∩ S).filter (fun x' => x' ∈ holes η)).card ≤
              ∑ i ∈ C_c, h_η i := by
            rw [← Finset.card_biUnion hdisj]
            exact Finset.card_le_card hsub_bi
          dsimp only [H_η]
          exact_mod_cast hnat
        have hlhs_mH :
            ∑ x' ∈ cube q_m c ∩ S, ∑ z ∈ B7_hi x',
              (if η x' = none ∧ h_crowd ≤ (Wall.cellOf cell (cell z) ∩ holes η).card
                then (1 : ℝ) else 0) ≤
            (((2 * (l : ℝ)) ^ d.toNat) * m'_η) * H_η := by
          refine (Finset.sum_le_sum hz_sum_le).trans ?_
          rw [← Finset.sum_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left hx'_sum_H
            (mul_nonneg (by positivity) (Nat.cast_nonneg _))
        -- Apply `WeakExchange.crowded_cells_hole_sum_le`:
        have hcr_thm := WeakExchange.crowded_cells_hole_sum_le C_c h_η hcrowd2
          hl_pos hlb_param (by positivity : (0 : ℝ) ≤ (9 : ℝ) ^ d.toNat) hCc_card
        have hmH_le :
            (((2 * (l : ℝ)) ^ d.toNat) * m'_η) * H_η ≤
              ((2 * (18 : ℝ) ^ d.toNat * (7 / 2 : ℝ) ^ (2 + d.toNat)) *
                b_hi ^ (2 + d.toNat) * (l : ℝ)⁻¹ ^ 2) *
              ∑ i ∈ C_c.filter (fun i => 2 ≤ h_η i), (h_η i : ℝ) := by
          have hb_p_pos : 0 < b_param := hl_pos.trans_le hlb_param
          have hscale_pos : 0 < (2 : ℝ) ^ d.toNat * b_param ^ 2 * b_param ^ d.toNat := by
            positivity
          have hmul := mul_le_mul_of_nonneg_left hcr_thm hscale_pos.le
          have hlhs_eq :
              ((2 : ℝ) ^ d.toNat * b_param ^ 2 * b_param ^ d.toNat) *
                (b_param⁻¹ ^ 2 * (((l : ℝ) / b_param) ^ d.toNat * m'_η) * H_η) =
              (((2 * (l : ℝ)) ^ d.toNat) * m'_η) * H_η := by
            have hbp_ne : b_param ≠ 0 := hb_p_pos.ne'
            rw [div_pow, mul_pow 2 (l : ℝ)]
            field_simp
          have hrhs_eq :
              ((2 : ℝ) ^ d.toNat * b_param ^ 2 * b_param ^ d.toNat) *
                (2 * (9 : ℝ) ^ d.toNat * (l : ℝ)⁻¹ ^ 2 *
                  ∑ i ∈ C_c.filter (fun i => 2 ≤ h_η i), (h_η i : ℝ)) =
              ((2 * (18 : ℝ) ^ d.toNat * (7 / 2 : ℝ) ^ (2 + d.toNat)) *
                b_hi ^ (2 + d.toNat) * (l : ℝ)⁻¹ ^ 2) *
              ∑ i ∈ C_c.filter (fun i => 2 ≤ h_η i), (h_η i : ℝ) := by
            dsimp only [b_param]
            rw [pow_add (7 / 2 : ℝ) 2 d.toNat, pow_add b_hi 2 d.toNat,
              mul_pow (7 / 2 : ℝ) b_hi 2, mul_pow (7 / 2 : ℝ) b_hi d.toNat]
            have h18 : (2 : ℝ) ^ d.toNat * (9 : ℝ) ^ d.toNat = (18 : ℝ) ^ d.toNat := by
              rw [← mul_pow]; norm_num
            linear_combination
              (2 * (7 / 2 : ℝ) ^ 2 * (7 / 2 : ℝ) ^ d.toNat *
                b_hi ^ 2 * b_hi ^ d.toNat * (l : ℝ)⁻¹ ^ 2 *
                ∑ i ∈ C_c.filter (fun i => 2 ≤ h_η i), (h_η i : ℝ)) * h18
          rw [hlhs_eq, hrhs_eq] at hmul
          exact hmul
        -- Bound `∑_{i ∈ C_c : 2 ≤ h_η i} h_η i` by close holes in `Z_shell` near `c`:
        have hclose_sum :
            ∑ i ∈ C_c.filter (fun i => 2 ≤ h_η i), (h_η i : ℝ) ≤
              ∑ u ∈ Z_shell.filter (fun u => torusMaxDist u c ≤ R_cell + q_m),
                (if η u = none ∧ ∃ w ∈ holes η, w ≠ u ∧ torusMaxDist u w ≤ 2 * l
                  then (1 : ℝ) else 0) := by
          let C2 := C_c.filter (fun i => 2 ≤ h_η i)
          have hdisj2 : (C2 : Set ι).PairwiseDisjoint (fun i => Wall.cellOf cell i ∩ holes η) := by
            intro i₁ _ i₂ _ hne
            refine Finset.disjoint_left.mpr fun u hu₁ hu₂ => ?_
            have c1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu₁).1).2
            have c2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu₂).1).2
            exact hne (c1.symm.trans c2)
          let Target := (Z_shell.filter (fun u => torusMaxDist u c ≤ R_cell + q_m)).filter
            (fun u => η u = none ∧ ∃ w ∈ holes η, w ≠ u ∧ torusMaxDist u w ≤ 2 * l)
          have hsub_T : C2.biUnion (fun i => Wall.cellOf cell i ∩ holes η) ⊆ Target := by
            intro u hu
            rcases Finset.mem_biUnion.mp hu with ⟨i, hi2, hu_ih⟩
            rcases Finset.mem_filter.mp hi2 with ⟨hiC, h2_card⟩
            rcases Finset.mem_filter.mp hiC with ⟨hiA, _, hi_ball⟩
            rcases Finset.mem_inter.mp hu_ih with ⟨hu_cell, hu_hole⟩
            have hcu : cell u = i := (Finset.mem_filter.mp hu_cell).2
            have hu_ball : torusMaxDist x₀_c u ≤ R_cell :=
              (Finset.mem_filter.mp (hi_ball hu_cell)).2
            have hu_Z : u ∈ Z_shell := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, x₀_c, hx₀_S, ?_⟩
              rw [Wall.torusMaxDist_comm]
              exact_mod_cast hu_ball
            have huc_dist : torusMaxDist u c ≤ R_cell + q_m := by
              have hx₀c : torusMaxDist x₀_c c ≤ q_m := torusMaxDist_le_of_mem_cube hx₀_cube
              rw [Wall.torusMaxDist_comm x₀_c u] at hu_ball
              exact (Wall.torusMaxDist_triangle u x₀_c c).trans (Nat.add_le_add hu_ball hx₀c)
            have herase_pos : 0 < ((Wall.cellOf cell i ∩ holes η).erase u).card := by
              have := Finset.pred_card_le_card_erase (s := Wall.cellOf cell i ∩ holes η) (a := u)
              dsimp only [h_η] at h2_card
              omega
            obtain ⟨w, hw_er⟩ := Finset.card_pos.mp herase_pos
            rcases Finset.mem_erase.mp hw_er with ⟨hw_ne, hw_ih⟩
            rcases Finset.mem_inter.mp hw_ih with ⟨hw_cell, hw_hole⟩
            have hcw : cell u = cell w := hcu.trans ((Finset.mem_filter.mp hw_cell).2).symm
            have huw : torusMaxDist u w ≤ 2 * l := hp.diam_le u w (hcu ▸ hiA) hcw
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨hu_Z, huc_dist⟩,
                Exclusion.mem_holes.mp hu_hole, w, hw_hole, hw_ne, huw⟩
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hnat : (∑ i ∈ C2, h_η i) ≤ Target.card := by
            rw [← Finset.card_biUnion hdisj2]
            exact Finset.card_le_card hsub_T
          exact_mod_cast hnat
        exact hlhs_mH.trans (hmH_le.trans (mul_le_mul_of_nonneg_left hclose_sum (by positivity)))
      -- Multiply `hη_pt η` by `‖f₀ η‖ ^ 2` and sum over `η`:
      have hswap_lhs :
          ∑ x' ∈ cube q_m c ∩ S, ∑ z ∈ B7_hi x', crowdedCellHoleWt d cell h_crowd x' (cell z) f₀ =
          ∑ η, (∑ x' ∈ cube q_m c ∩ S, ∑ z ∈ B7_hi x',
            if η x' = none ∧ h_crowd ≤ (Wall.cellOf cell (cell z) ∩ holes η).card
            then (1 : ℝ) else 0) * ‖f₀ η‖ ^ 2 := by
        unfold crowdedCellHoleWt
        simp_rw [Finset.sum_comm (s := B7_hi _), Finset.sum_comm (s := cube q_m c ∩ S)]
        refine Finset.sum_congr rfl fun η _ => ?_
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun z _ => ?_
        split_ifs <;> ring
      have hswap_rhs :
          ∑ u ∈ Z_shell.filter (fun u => torusMaxDist u c ≤ R_cell + q_m),
            Crude.closeHoleWt d (2 * l) u f₀ =
          ∑ η, (∑ u ∈ Z_shell.filter (fun u => torusMaxDist u c ≤ R_cell + q_m),
            if η u = none ∧ ∃ w ∈ holes η, w ≠ u ∧ torusMaxDist u w ≤ 2 * l
            then (1 : ℝ) else 0) * ‖f₀ η‖ ^ 2 := by
        unfold Crude.closeHoleWt
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs <;> ring
      rw [hswap_lhs, hswap_rhs, Finset.mul_sum]
      refine Finset.sum_le_sum fun η _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hη_pt η) (sq_nonneg _)
    -- Step 4: Sum `hcube_bound` over `c ∈ U_m`, swap `(c, u)`, and apply `Crude.sum_closeHoleWt_le`:
    have hsum_c :
        ∑ c ∈ U_m, ∑ x' ∈ cube q_m c ∩ S, ∑ z ∈ B7_hi x',
          crowdedCellHoleWt d cell h_crowd x' (cell z) f₀ ≤
        ((2 * (18 : ℝ) ^ d.toNat * (7 / 2 : ℝ) ^ (2 + d.toNat)) *
          b_hi ^ (2 + d.toNat) * (l : ℝ)⁻¹ ^ 2) *
          ((33 * b_hi) ^ d.toNat *
            ∑ u ∈ Z_shell, Crude.closeHoleWt d (2 * l) u f₀) := by
      refine (Finset.sum_le_sum hcube_bound).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Crude.closeHoleWt_nonneg (2 * l) u f₀)
      have hsub_ball : U_m.filter (fun c => torusMaxDist u c ≤ R_cell + q_m) ⊆
          Finset.univ.filter (fun c => torusMaxDist u c ≤ R_cell + q_m) :=
        fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ c, (Finset.mem_filter.mp hc).2⟩
      have hnat : (U_m.filter (fun c => torusMaxDist u c ≤ R_cell + q_m)).card ≤
          (2 * (R_cell + q_m) + 1) ^ d.toNat :=
        (Finset.card_le_card hsub_ball).trans (card_ball_le_intCube Finset.univ u (R_cell + q_m))
      have h33 : ((2 * (R_cell + q_m) + 1 : ℕ) : ℝ) ≤ 33 * b_hi := by
        push_cast; linarith only [hR_cell_le, hqm_le_bhi, hb1]
      exact (show ((U_m.filter fun c => torusMaxDist u c ≤ R_cell + q_m).card : ℝ) ≤
          ((2 * (R_cell + q_m) + 1 : ℕ) : ℝ) ^ d.toNat by exact_mod_cast hnat).trans
        (pow_le_pow_left₀ (by positivity) h33 _)
    -- Apply `Crude.sum_closeHoleWt_le` at `b = 2 * l` on `Z_shell` and absorb thickening into `Rw`:
    have h2l_1 : 1 ≤ 2 * l := by omega
    have hclose_kin := Crude.sum_closeHoleWt_le (d := d) h2l_1 (by omega : 2 * (2 * l) + 1 ≤ L)
      Z_shell f₀
    have hZ_sub_Rw : thicken d ((2 * (2 * l) + 1 : ℕ) : ℝ) Z_shell ⊆ thicken d Rw S := by
      refine (Crude.thicken_thicken_subset S).trans (Crude.thicken_mono ?_ (Finset.Subset.refl S))
      have hB_ge : 6 * b_hi ≤ (B_max : ℝ) := by
        have hfl : 7 * b_hi - 1 < (⌊7 * b_hi⌋₊ : ℝ) := Nat.sub_one_lt_floor (7 * b_hi)
        have : (0 : ℝ) ≤ (4 * l : ℕ) := Nat.cast_nonneg _
        dsimp only [B_max]; push_cast; linarith only [hfl, hb1, this]
      have hd2 : (2 : ℝ) ≤ (d.toNat : ℝ) := by exact_mod_cast Crude.dim_two_le_toNat d
      have hRw_ge : 312 * b_hi ≤ Rw := by
        dsimp only [Rw]; push_cast
        have h52 : (52 : ℝ) ≤ 24 * (d.toNat : ℝ) + 4 := by linarith only [hd2]
        calc
          312 * b_hi = 52 * (6 * b_hi) := by ring
          _ ≤ (24 * (d.toNat : ℝ) + 4) * (B_max : ℝ) :=
            mul_le_mul h52 hB_ge (by positivity) (by positivity)
      have h4l_le : ((2 * (2 * l) + 1 : ℕ) : ℝ) ≤ 15 * b_hi := by
        push_cast; linarith only [h2l_bhi, hb1]
      linarith only [hR_cell_le, h4l_le, hRw_ge]
    have hclose_Rw :
        ∑ u ∈ Z_shell, Crude.closeHoleWt d (2 * l) u f₀ ≤
          4 * Crude.twoHoleLocalConst d * (l : ℝ) ^ 2 * kinetic d (thicken d Rw S) f₀ := by
      refine (hclose_kin.trans
        (mul_le_mul_of_nonneg_left (Crude.kinetic_mono hZ_sub_Rw f₀)
          (mul_nonneg (Crude.twoHoleLocalConst_pos d).le (sq_nonneg _)))).trans_eq ?_
      push_cast; ring
    refine hstep1.trans ?_
    refine (mul_le_mul_of_nonneg_left
      (hsliding.trans (mul_le_mul_of_nonneg_left
        (hsum_c.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hclose_Rw (by positivity)) (by positivity)))
        (by positivity)))
      (by positivity)).trans_eq ?_
    unfold shellCrowdedConst
    set P72 := (7 / 2 : ℝ) ^ (2 + d.toNat)
    have hb_ne : b_hi ≠ 0 := hb_hi_pos.ne'
    have hl_ne : (l : ℝ) ≠ 0 := hl_pos.ne'
    rw [div_pow 2 b_hi, mul_pow 33 b_hi]
    have h71280 : (60 : ℝ) ^ d.toNat * (2 : ℝ) ^ d.toNat * (18 : ℝ) ^ d.toNat *
        (33 : ℝ) ^ d.toNat = (71280 : ℝ) ^ d.toNat := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]; norm_num
    field_simp
    linear_combination
      (256 * P72 * Crude.twoHoleLocalConst d *
        kinetic d (thicken d Rw S) f₀) * h71280

end SingleShellBounds

/-! ## Section 3: Summing over dyadic shells and surface expectation for `2 l < 7 b` -/

section LargeScaleMean

variable {d : Dim} {L : ℕ} [NeZero L]
variable {Ω Rd ι : Type} [Fintype Ω] [Fintype Rd] [Fintype ι] [DecidableEq ι]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Explicit universal constant for the large-scale (`2 l < 7 b`) expectation in Lemma 10.2. -/
def largeScaleAngleConst (d : Dim) (C_geo ς : ℝ) : ℝ :=
  let C_u : ℝ := 16 * 32 ^ d.toNat
  let C_h : ℝ := (2 * (d.toNat : ℝ)) * (2 : ℝ) ^ (2 + 2 * d.toNat) * C_u
  let C_term1 : ℝ := C_h * (112 * (15 : ℝ) ^ (2 * d.toNat) * (20 * C_geo / ς))
  let C_shells : ℝ := C_h * (18 * C_geo * (2 * shellSingletConst d + shellCrowdedConst d))
  C_term1 + C_shells

lemma largeScaleAngleConst_nonneg (d : Dim) {C_geo ς : ℝ} (hCg : 0 ≤ C_geo) (hς : 0 < ς) :
    0 ≤ largeScaleAngleConst d C_geo ς := by
  unfold largeScaleAngleConst
  have := shellSingletConst_nonneg d
  have := shellCrowdedConst_nonneg d
  positivity

open Classical in
/-- Deterministic fixed-draw bound for the large-scale (`2 l < 7 b`) reading-summed term,
decomposing `cellPairPrice` into the inverse-scale occupation sum and dyadic shells of
singlets and crowded cells. -/
theorem largeScale_draw_sum_readings_le
    {C_read ς ζ R : ℝ} {kc l : ℕ}
    (hς₀ : 0 < ς)
    (hς_shell : ((24 * (d.toNat : ℝ) + 4) * 21 + 2) * ς ≤ 1 / 4)
    (hCr : 0 ≤ C_read) (hl : 4 ≤ l) (hζR4 : 4 ≤ ζ * R)
    (hkc_lo : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hL_4l : 4 * l + 1 ≤ L)
    (hL_ζR : (1 / 4 : ℝ) * (ζ * R) + 6 < (L : ℝ))
    (I Y : Region d L)
    {cell : Sites d L → ι} {A : Finset ι} (hEA : ∀ x ∈ Iᶜ, cell x ∈ A)
    (hp : Wall.IsCellPartition d l cell A)
    {f₀ : TJConf (Sites d L) → H} {fS : Rd → TJConf (Sites d L) → H}
    (hnorm : Crude.PreservesHoles fS f₀)
    (hbond : ∀ u v : Sites d L, (torusGraph d.toNat L).Adj u v →
      ∑ s : Rd, ordCost (stdSign _) u v (fS s) ≤
        2 * ordCost (stdSign _) u v f₀ +
          (C_read / (l : ℝ) ^ (2 * d.toNat)) * Exclusion.siteWt f₀ u) :
    let Z₀ := thicken d (ς * ζ * R + 1) Y
    let Ystar := thicken d (ζ * R) Y
    let C_u : ℝ := 16 * 32 ^ d.toNat
    let C_h : ℝ := (2 * (d.toNat : ℝ)) * (2 : ℝ) ^ (2 + 2 * d.toNat) * C_u
    let kinSite (u : Sites d L) : ℝ :=
      ∑ v ∈ Ystar.filter (fun v => (torusGraph d.toNat L).Adj u v),
        ordCost (stdSign _) u v f₀
    let A_shell : ℝ := 2 * shellSingletConst d + shellCrowdedConst d
    let wSite (u : Sites d L) : ℝ :=
      A_shell * (kinSite u + (C_read / (l : ℝ) ^ (2 * d.toNat)) * Exclusion.siteWt f₀ u)
    ∑ s : Rd,
      C_h *
        (∑ x' ∈ (Crude.crudeLayer d I Z₀ (5 * ζ * R)).filter
            (fun x' => 2 * (l : ℝ) < 7 * whitneyScale ς kc I x'),
          (1 / (whitneyScale ς kc I x') ^ (2 + 2 * d.toNat)) *
            ∑ z ∈ Iᶜ.filter (fun z => torusMaxDist x' z ≤ ⌊7 * whitneyScale ς kc I x'⌋₊),
              ∑ z' ∈ Iᶜ.filter (fun z' => torusMaxDist x' z' ≤ ⌊7 * whitneyScale ς kc I x'⌋₊),
                cellPairPrice d l cell (fS s) x' z z') ≤
      C_h *
        (((112 * (15 : ℝ) ^ (2 * d.toNat) / (l : ℝ)) *
            ∑ x' ∈ Z₀,
              (if x' ∈ Crude.crudeLayer d I Z₀ (5 * ζ * R) then
                1 / whitneyScale ς kc I x'
               else 0) * (Exclusion.siteWt f₀ x' / (l : ℝ) ^ d.toNat)) +
          (3 * ∑ u ∈ Crude.crudeLayer d I Ystar (6 * ζ * R), wSite u)) := by
  intro Z₀ Ystar C_u C_h kinSite A_shell wSite
  have hCh_nn : 0 ≤ C_h := by dsimp only [C_h, C_u]; positivity
  have hς₁₆ : ς ≤ 1 / 16 := by
    have hd2 : (2 : ℝ) ≤ (d.toNat : ℝ) := by exact_mod_cast Crude.dim_two_le_toNat d
    nlinarith [hς_shell]
  have hkinSite_nn : ∀ u, 0 ≤ kinSite u := fun u =>
    Finset.sum_nonneg fun v _ => Plaquette.ordCost_nonneg _ u v f₀
  have hkin_le_kinSite : ∀ Z : Region d L, Z ⊆ Ystar →
      kinetic d Z f₀ ≤ ∑ u ∈ Z, kinSite u := by
    intro Z hZY
    unfold kinetic bonds
    dsimp only [kinSite]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ =>
      Plaquette.ordCost_nonneg _ u v f₀
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvZ, hadj⟩
    exact Finset.mem_filter.mpr ⟨hZY hvZ, hadj⟩
  have hA_shell_nn : 0 ≤ A_shell := by
    dsimp only [A_shell]
    have := shellSingletConst_nonneg d
    have := shellCrowdedConst_nonneg d
    positivity
  have hwSite_nn : ∀ u, 0 ≤ wSite u := fun u => by
    dsimp only [wSite]
    have := hkinSite_nn u
    have := Crude.siteWt_nonneg f₀ u
    positivity
  let W_inv (x' : Sites d L) : ℝ :=
    if x' ∈ Crude.crudeLayer d I Z₀ (5 * ζ * R) then
      1 / whitneyScale ς kc I x'
    else 0
  let L_big : Region d L := Crude.crudeLayer d I Ystar (6 * ζ * R)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hCh_nn
  let S_all := (Crude.crudeLayer d I Z₀ (5 * ζ * R)).filter
    (fun x' => 2 * (l : ℝ) < 7 * whitneyScale ς kc I x')
  let B7 (x' : Sites d L) :=
    Iᶜ.filter (fun z => torusMaxDist x' z ≤ ⌊7 * whitneyScale ς kc I x'⌋₊)
  have hcp_split : ∀ s : Rd, ∀ x' ∈ S_all,
      (1 / (whitneyScale ς kc I x') ^ (2 + 2 * d.toNat)) *
        ∑ z ∈ B7 x', ∑ z' ∈ B7 x', cellPairPrice d l cell (fS s) x' z z' ≤
      ((1 / (whitneyScale ς kc I x') ^ (2 + 2 * d.toNat)) *
        ∑ z ∈ B7 x', ∑ z' ∈ B7 x', 32 * (Exclusion.siteWt (fS s) x' / (l : ℝ) ^ d.toNat)) +
      ((1 / (whitneyScale ς kc I x') ^ (2 + 2 * d.toNat)) *
        ∑ z ∈ B7 x', ∑ z' ∈ B7 x',
          (320 / (l : ℝ) ^ (2 * d.toNat)) *
            ((∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ Wall.cellOf cell (cell z),
                singletIn p q (fun η => η x' = none) (fS s)) +
              (∑ p ∈ Wall.cellOf cell (cell z'), ∑ q ∈ Wall.cellOf cell (cell z'),
                singletIn p q (fun η => η x' = none) (fS s)) +
              (∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ Wall.cellOf cell (cell z'),
                singletIn p q (fun η => η x' = none) (fS s)) +
              (∑ p ∈ Wall.cellOf cell (cell z'), ∑ q ∈ Wall.cellOf cell (cell z),
                singletIn p q (fun η => η x' = none) (fS s)))) +
      ((1 / (whitneyScale ς kc I x') ^ (2 + 2 * d.toNat)) *
        ∑ z ∈ B7 x', ∑ z' ∈ B7 x',
          4 * (crowdedCellHoleWt d cell (l ^ d.toNat / 2) x' (cell z) (fS s) +
            crowdedCellHoleWt d cell (l ^ d.toNat / 2) x' (cell z') (fS s))) := by
    intro s x' _
    rw [← mul_add, ← mul_add]
    have hb_pos := whitneyScale_pos ς kc I x'
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => ?_
    unfold cellPairPrice
    split_ifs
    · have := Crude.siteWt_nonneg (fS s) x'
      have hs : ∀ (U V : Region d L),
          0 ≤ ∑ p ∈ U, ∑ q ∈ V, singletIn p q (fun η => η x' = none) (fS s) :=
        fun U V => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Crude.singletIn_nonneg _ _ _ _
      have := hs (Wall.cellOf cell (cell z)) (Wall.cellOf cell (cell z))
      have := hs (Wall.cellOf cell (cell z')) (Wall.cellOf cell (cell z'))
      have := hs (Wall.cellOf cell (cell z)) (Wall.cellOf cell (cell z'))
      have := hs (Wall.cellOf cell (cell z')) (Wall.cellOf cell (cell z))
      have := crowdedCellHoleWt_nonneg cell (l ^ d.toNat / 2) x' (cell z) (fS s)
      have := crowdedCellHoleWt_nonneg cell (l ^ d.toNat / 2) x' (cell z') (fS s)
      positivity
    · exact le_rfl
  refine (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun x' hx' => hcp_split s x' hx').trans ?_
  simp only [Finset.sum_add_distrib]
  rw [add_assoc]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_comm]
    have hx'_t1 : ∀ x' ∈ S_all,
        ∑ s : Rd,
          (1 / (whitneyScale ς kc I x') ^ (2 + 2 * d.toNat)) *
            ∑ z ∈ B7 x', ∑ z' ∈ B7 x',
              32 * (Exclusion.siteWt (fS s) x' / (l : ℝ) ^ d.toNat) ≤
        (112 * (15 : ℝ) ^ (2 * d.toNat) / (l : ℝ)) *
          (W_inv x' * (Exclusion.siteWt f₀ x' / (l : ℝ) ^ d.toNat)) := by
      intro x' hx'
      rcases Finset.mem_filter.mp hx' with ⟨hx'L, hlarge⟩
      set bx := whitneyScale ς kc I x'
      have hbx1 : 1 ≤ bx := one_le_whitneyScale ς kc I x'
      have hbx_pos : 0 < bx := zero_lt_one.trans_le hbx1
      have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div,
        Crude.sum_readings_siteWt hnorm]
      have hW_eq : W_inv x' = 1 / bx := ite_eq_left hx'L
      rw [hW_eq]
      have hcard : ((B7 x').card : ℝ) ≤ (15 * bx) ^ d.toNat := card_ball_real_le hbx1
      have hinv_bx : 1 / bx ≤ 7 / (2 * (l : ℝ)) := by
        rw [div_le_div_iff₀ hbx_pos (by positivity)]
        linarith only [hlarge]
      have hcoeff :
          (1 / bx ^ (2 + 2 * d.toNat)) * (((B7 x').card : ℝ) * (((B7 x').card : ℝ) * 32)) ≤
            (112 * (15 : ℝ) ^ (2 * d.toNat) / (l : ℝ)) * (1 / bx) := by
        have hc2 : ((B7 x').card : ℝ) * (((B7 x').card : ℝ) * 32) ≤
            32 * (15 : ℝ) ^ (2 * d.toNat) * bx ^ (2 * d.toNat) := by
          have hprod := mul_le_mul hcard hcard (Nat.cast_nonneg _) (by positivity)
          calc
            ((B7 x').card : ℝ) * (((B7 x').card : ℝ) * 32)
              = 32 * (((B7 x').card : ℝ) * ((B7 x').card : ℝ)) := by ring
            _ ≤ 32 * ((15 * bx) ^ d.toNat * (15 * bx) ^ d.toNat) :=
              mul_le_mul_of_nonneg_left hprod (by norm_num)
            _ = 32 * (15 : ℝ) ^ (2 * d.toNat) * bx ^ (2 * d.toNat) := by
              rw [two_mul, pow_add, pow_add, mul_pow]
              ring
        calc
          (1 / bx ^ (2 + 2 * d.toNat)) * (((B7 x').card : ℝ) * (((B7 x').card : ℝ) * 32))
            ≤ (1 / bx ^ (2 + 2 * d.toNat)) *
                (32 * (15 : ℝ) ^ (2 * d.toNat) * bx ^ (2 * d.toNat)) :=
              mul_le_mul_of_nonneg_left hc2 (by positivity)
          _ = (32 * (15 : ℝ) ^ (2 * d.toNat) * (1 / bx)) * (1 / bx) := by
              have hb_ne : bx ≠ 0 := hbx_pos.ne'
              rw [pow_add bx 2 (2 * d.toNat)]
              field_simp
          _ ≤ (32 * (15 : ℝ) ^ (2 * d.toNat) * (7 / (2 * (l : ℝ)))) * (1 / bx) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hinv_bx (by positivity))
                (by positivity)
          _ = (112 * (15 : ℝ) ^ (2 * d.toNat) / (l : ℝ)) * (1 / bx) := by ring
      calc
        (1 / bx ^ (2 + 2 * d.toNat)) *
            (((B7 x').card : ℝ) * (((B7 x').card : ℝ) *
              (32 * (Exclusion.siteWt f₀ x' / (l : ℝ) ^ d.toNat))))
          = ((1 / bx ^ (2 + 2 * d.toNat)) *
              (((B7 x').card : ℝ) * (((B7 x').card : ℝ) * 32))) *
              (Exclusion.siteWt f₀ x' / (l : ℝ) ^ d.toNat) := by ring
        _ ≤ ((112 * (15 : ℝ) ^ (2 * d.toNat) / (l : ℝ)) * (1 / bx)) *
              (Exclusion.siteWt f₀ x' / (l : ℝ) ^ d.toNat) :=
            mul_le_mul_of_nonneg_right hcoeff
              (div_nonneg (Crude.siteWt_nonneg f₀ x') (by positivity))
        _ = (112 * (15 : ℝ) ^ (2 * d.toNat) / (l : ℝ)) *
              (1 / bx * (Exclusion.siteWt f₀ x' / (l : ℝ) ^ d.toNat)) := by ring
    refine (Finset.sum_le_sum hx'_t1).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub_Z₀ : S_all ⊆ Z₀ :=
      (Finset.filter_subset _ _).trans (Crude.crudeLayer_subset_right I Z₀ (5 * ζ * R))
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_Z₀ fun x' _ _ => by
      dsimp only [W_inv]
      split_ifs
      · have := whitneyScale_pos ς kc I x'
        have := Crude.siteWt_nonneg f₀ x'
        positivity
      · simp
  · let N_max : ℕ := ⌊5 * ζ * R⌋₊
    let M : ℕ := Nat.log 2 N_max + 1
    have hS_range : ∀ x' ∈ S_all,
        1 ≤ Whitney.torusDist I x' ∧ Whitney.torusDist I x' ≤ N_max := by
      intro x' hx'
      have hx'L := (Finset.mem_filter.mp hx').1
      have hm_nn : 0 ≤ 5 * ζ * R := by linarith
      exact Finset.mem_Icc.mp ((Crude.mem_crudeLayer_iff_mem_Icc hm_nn |>.mp hx'L).2)
    have hsplit2 :
        ∑ s : Rd, ∑ x' ∈ S_all,
          (1 / (whitneyScale ς kc I x') ^ (2 + 2 * d.toNat)) *
            ∑ z ∈ B7 x', ∑ z' ∈ B7 x',
              (320 / (l : ℝ) ^ (2 * d.toNat)) *
                ((∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ Wall.cellOf cell (cell z),
                    singletIn p q (fun η => η x' = none) (fS s)) +
                  (∑ p ∈ Wall.cellOf cell (cell z'), ∑ q ∈ Wall.cellOf cell (cell z'),
                    singletIn p q (fun η => η x' = none) (fS s)) +
                  (∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ Wall.cellOf cell (cell z'),
                    singletIn p q (fun η => η x' = none) (fS s)) +
                  (∑ p ∈ Wall.cellOf cell (cell z'), ∑ q ∈ Wall.cellOf cell (cell z),
                    singletIn p q (fun η => η x' = none) (fS s))) =
        ∑ m ∈ Finset.range M, ∑ s : Rd, ∑ x' ∈ dyadicShell I S_all m,
          (1 / (whitneyScale ς kc I x') ^ (2 + 2 * d.toNat)) *
            ∑ z ∈ B7 x', ∑ z' ∈ B7 x',
              (320 / (l : ℝ) ^ (2 * d.toNat)) *
                ((∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ Wall.cellOf cell (cell z),
                    singletIn p q (fun η => η x' = none) (fS s)) +
                  (∑ p ∈ Wall.cellOf cell (cell z'), ∑ q ∈ Wall.cellOf cell (cell z'),
                    singletIn p q (fun η => η x' = none) (fS s)) +
                  (∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ Wall.cellOf cell (cell z'),
                    singletIn p q (fun η => η x' = none) (fS s)) +
                  (∑ p ∈ Wall.cellOf cell (cell z'), ∑ q ∈ Wall.cellOf cell (cell z),
                    singletIn p q (fun η => η x' = none) (fS s))) := by
      simp_rw [sum_dyadicShell_eq I S_all N_max hS_range]
      exact Finset.sum_comm
    have hsplit3 :
        ∑ s : Rd, ∑ x' ∈ S_all,
          (1 / (whitneyScale ς kc I x') ^ (2 + 2 * d.toNat)) *
            ∑ z ∈ B7 x', ∑ z' ∈ B7 x',
              4 * (crowdedCellHoleWt d cell (l ^ d.toNat / 2) x' (cell z) (fS s) +
                crowdedCellHoleWt d cell (l ^ d.toNat / 2) x' (cell z') (fS s)) =
        ∑ m ∈ Finset.range M, ∑ s : Rd, ∑ x' ∈ dyadicShell I S_all m,
          (1 / (whitneyScale ς kc I x') ^ (2 + 2 * d.toNat)) *
            ∑ z ∈ B7 x', ∑ z' ∈ B7 x',
              4 * (crowdedCellHoleWt d cell (l ^ d.toNat / 2) x' (cell z) (fS s) +
                crowdedCellHoleWt d cell (l ^ d.toNat / 2) x' (cell z') (fS s)) := by
      simp_rw [sum_dyadicShell_eq I S_all N_max hS_range]
      exact Finset.sum_comm
    rw [hsplit2, hsplit3, ← Finset.sum_add_distrib]
    let α : ℝ := (24 * (d.toNat : ℝ) + 4) * 21 * ς
    have hα0 : 0 ≤ α := by dsimp only [α]; positivity
    have hα_quarter : α ≤ 1 / 4 := by dsimp only [α]; linarith only [hς_shell, hς₀]
    have hshell_each : ∀ m ∈ Finset.range M,
        (∑ s : Rd, ∑ x' ∈ dyadicShell I S_all m,
          (1 / (whitneyScale ς kc I x') ^ (2 + 2 * d.toNat)) *
            ∑ z ∈ B7 x', ∑ z' ∈ B7 x',
              (320 / (l : ℝ) ^ (2 * d.toNat)) *
                ((∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ Wall.cellOf cell (cell z),
                    singletIn p q (fun η => η x' = none) (fS s)) +
                  (∑ p ∈ Wall.cellOf cell (cell z'), ∑ q ∈ Wall.cellOf cell (cell z'),
                    singletIn p q (fun η => η x' = none) (fS s)) +
                  (∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ Wall.cellOf cell (cell z'),
                    singletIn p q (fun η => η x' = none) (fS s)) +
                  (∑ p ∈ Wall.cellOf cell (cell z'), ∑ q ∈ Wall.cellOf cell (cell z),
                    singletIn p q (fun η => η x' = none) (fS s)))) +
        (∑ s : Rd, ∑ x' ∈ dyadicShell I S_all m,
          (1 / (whitneyScale ς kc I x') ^ (2 + 2 * d.toNat)) *
            ∑ z ∈ B7 x', ∑ z' ∈ B7 x',
              4 * (crowdedCellHoleWt d cell (l ^ d.toNat / 2) x' (cell z) (fS s) +
                crowdedCellHoleWt d cell (l ^ d.toNat / 2) x' (cell z') (fS s))) ≤
        ∑ u ∈ L_big.filter
          (WeakExchange.InThickDyadicShell (Whitney.torusDist I) torusMaxDist α m),
          wSite u := by
      intro m _
      let S_m := dyadicShell I S_all m
      rcases S_m.eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
      · simp only [S_m] at hemp
        rw [hemp]
        simp only [Finset.sum_empty, Finset.sum_const_zero, add_zero]
        exact Finset.sum_nonneg fun u _ => hwSite_nn u
      · have hSm_E : S_m ⊆ Iᶜ :=
          (dyadicShell_subset _ _ _).trans
            ((Finset.filter_subset _ _).trans (Crude.crudeLayer_subset_compl I Z₀ (5 * ζ * R)))
        have hSm_props : ∀ x' ∈ S_m,
            2 ^ m ≤ Whitney.torusDist I x' ∧
              Whitney.torusDist I x' < 2 ^ (m + 1) ∧
              2 * (l : ℝ) < 7 * whitneyScale ς kc I x' := by
          intro x' hx'
          rcases Finset.mem_filter.mp hx' with ⟨hx'S, hlo, hhi⟩
          exact ⟨hlo, hhi, (Finset.mem_filter.mp hx'S).2⟩
        let b_hi := Crude.layerScale ς kc (2 ^ (m + 1))
        let B_max : ℕ := ⌊7 * b_hi⌋₊ + 4 * l
        let Rw : ℝ := ((24 * d.toNat + 4) * B_max : ℕ)
        have hsing_m := shell_singlet_readings_le hς₀ hς_shell hCr hl (by linarith) hkc_lo
          hL_ζR I S_m hSm_E hSm_props hEA hp hbond
        have hcrowd_m := shell_crowded_readings_le hς₀ hς_shell hl (by linarith) hkc_lo
          hL_4l hL_ζR I S_m hSm_E hSm_props hEA hp hnorm
        obtain ⟨_, hr₀_hi, hlarge₀⟩ := hSm_props x₀ hx₀
        obtain ⟨_, h2l_bhi, hb_hi_2m, hb_hi_kc⟩ :=
          layerScale_dyadic_active_bounds hς₀.le hl hr₀_hi hlarge₀
        have hB_max_real : (B_max : ℝ) ≤ 21 * b_hi := by
          have hfl : (⌊7 * b_hi⌋₊ : ℝ) ≤ 7 * b_hi := Nat.floor_le (by
            have := Crude.layerScale_pos ς kc (2 ^ (m + 1)); positivity)
          dsimp only [B_max]; push_cast; linarith only [hfl, h2l_bhi]
        have hRw_eq : Rw = (24 * (d.toNat : ℝ) + 4) * (B_max : ℝ) := by
          dsimp only [Rw]; push_cast; rfl
        have hRw_2m : Rw ≤ α * ((2 ^ (m + 1) : ℕ) : ℝ) := by
          rw [hRw_eq]
          dsimp only [α]
          calc
            (24 * (d.toNat : ℝ) + 4) * (B_max : ℝ)
              ≤ (24 * (d.toNat : ℝ) + 4) * (21 * (ς * ((2 ^ (m + 1) : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left
                  (hB_max_real.trans (mul_le_mul_of_nonneg_left hb_hi_2m (by norm_num)))
                  (by positivity)
            _ = (24 * (d.toNat : ℝ) + 4) * 21 * ς * ((2 ^ (m + 1) : ℕ) : ℝ) := by ring
        have hRw_ζR : Rw ≤ (1 / 4 : ℝ) * (ζ * R) := by
          have hb_ζR : b_hi ≤ ς * (ζ * R) := hb_hi_kc.trans (by linarith only [hkc_lo])
          rw [hRw_eq]
          calc
            (24 * (d.toNat : ℝ) + 4) * (B_max : ℝ)
              ≤ (24 * (d.toNat : ℝ) + 4) * (21 * (ς * (ζ * R))) :=
                mul_le_mul_of_nonneg_left
                  (hB_max_real.trans (mul_le_mul_of_nonneg_left hb_ζR (by norm_num)))
                  (by positivity)
            _ = α * (ζ * R) := by dsimp only [α]; ring
            _ ≤ (1 / 4 : ℝ) * (ζ * R) := mul_le_mul_of_nonneg_right hα_quarter (by linarith)
        have hth_sub : thicken d Rw S_m ⊆
            L_big.filter
              (WeakExchange.InThickDyadicShell (Whitney.torusDist I) torusMaxDist α m) := by
          intro u hu
          rcases (Finset.mem_filter.mp hu).2 with ⟨x₁, hx₁_Sm, hux₁⟩
          obtain ⟨hx₁_lo, hx₁_hi, hlarge₁⟩ := hSm_props x₁ hx₁_Sm
          have hx₁_L₀ : x₁ ∈ Crude.crudeLayer d I Z₀ (5 * ζ * R) :=
            (Finset.mem_filter.mp (dyadicShell_subset _ _ _ hx₁_Sm)).1
          rcases Crude.mem_crudeLayer_iff.mp hx₁_L₀ with ⟨hx₁_Z₀, _, hx₁_5⟩
          have hu_Ystar : u ∈ Ystar := by
            have h1 : u ∈ thicken d (Rw + (ς * ζ * R + 1)) Y :=
              Crude.thicken_thicken_subset Y
                (Finset.mem_filter.mpr ⟨Finset.mem_univ u, x₁, hx₁_Z₀, hux₁⟩)
            refine Crude.thicken_mono ?_ (Finset.Subset.refl Y) h1
            have : ς * (ζ * R) ≤ (1 / 16 : ℝ) * (ζ * R) :=
              mul_le_mul_of_nonneg_right hς₁₆ (by linarith)
            linarith only [hRw_ζR, this, hζR4]
          have hdu_2m : (torusMaxDist u x₁ : ℝ) ≤ α * ((2 ^ (m + 1) : ℕ) : ℝ) :=
            hux₁.trans hRw_2m
          have h2m_gt8 : (16 : ℝ) < ((2 ^ (m + 1) : ℕ) : ℝ) := by
            obtain ⟨hb1_lt', _, hb_2m', _⟩ :=
              layerScale_dyadic_active_bounds hς₀.le hl hx₁_hi hlarge₁
            have h1 : 1 < (1 / 16 : ℝ) * ((2 ^ (m + 1) : ℕ) : ℝ) :=
              hb1_lt'.trans_le (hb_2m'.trans
                (mul_le_mul_of_nonneg_right hς₁₆ (Nat.cast_nonneg _)))
            linarith
          have hlip := Whitney.abs_torusDist_sub_le I x₁ u
          have hu_r1 : 1 ≤ Whitney.torusDist I u := by
            have hpow : ((2 ^ (m + 1) : ℕ) : ℝ) = 2 * ((2 ^ m : ℕ) : ℝ) := by
              rw [pow_succ']; push_cast; ring
            have hdu_half : (torusMaxDist x₁ u : ℝ) ≤ (1 / 2 : ℝ) * ((2 ^ m : ℕ) : ℝ) := by
              rw [Wall.torusMaxDist_comm]
              calc
                (torusMaxDist u x₁ : ℝ) ≤ (1 / 4 : ℝ) * ((2 ^ (m + 1) : ℕ) : ℝ) :=
                  hdu_2m.trans (mul_le_mul_of_nonneg_right hα_quarter (Nat.cast_nonneg _))
                _ = (1 / 2 : ℝ) * ((2 ^ m : ℕ) : ℝ) := by rw [hpow]; ring
            have hr₁_lo : ((2 ^ m : ℕ) : ℝ) ≤ (Whitney.torusDist I x₁ : ℝ) := by
              exact_mod_cast hx₁_lo
            have hru_gt : (1 : ℝ) ≤ (Whitney.torusDist I u : ℝ) := by
              linarith [(abs_le.mp hlip).2, hdu_half, hr₁_lo, hpow, h2m_gt8]
            exact_mod_cast hru_gt
          have hu_r6 : (Whitney.torusDist I u : ℝ) ≤ 6 * ζ * R := by
            have hdu_ζR : (torusMaxDist x₁ u : ℝ) ≤ (1 / 4 : ℝ) * (ζ * R) := by
              rw [Wall.torusMaxDist_comm]; exact hux₁.trans hRw_ζR
            linarith [(abs_le.mp hlip).1, hdu_ζR, hx₁_5, hζR4]
          exact Finset.mem_filter.mpr
            ⟨Crude.mem_crudeLayer_iff.mpr ⟨hu_Ystar, hu_r1, hu_r6⟩,
              ⟨x₁, hx₁_lo, hx₁_hi, hdu_2m⟩⟩
        have hth_Ystar : thicken d Rw S_m ⊆ Ystar :=
          hth_sub.trans ((Finset.filter_subset _ _).trans
            (Crude.crudeLayer_subset_right I Ystar (6 * ζ * R)))
        have hK_th := hkin_le_kinSite (thicken d Rw S_m) hth_Ystar
        have hO_th : occupation d (thicken d Rw S_m) f₀ =
            ∑ u ∈ thicken d Rw S_m, Exclusion.siteWt f₀ u :=
          Crude.occupation_eq_sum_siteWt d (thicken d Rw S_m) f₀
        have hcomb_m :
            shellSingletConst d *
                (2 * kinetic d (thicken d Rw S_m) f₀ +
                  (C_read / (l : ℝ) ^ (2 * d.toNat)) * occupation d (thicken d Rw S_m) f₀) +
              shellCrowdedConst d * kinetic d (thicken d Rw S_m) f₀ ≤
            ∑ u ∈ thicken d Rw S_m, wSite u := by
          have hc1 := shellSingletConst_nonneg d
          have hc2 := shellCrowdedConst_nonneg d
          have hK0' := Crude.kinetic_nonneg d (thicken d Rw S_m) f₀
          have hO0' := Crude.occupation_nonneg d (thicken d Rw S_m) f₀
          have h1 :
              shellSingletConst d *
                  (2 * kinetic d (thicken d Rw S_m) f₀ +
                    (C_read / (l : ℝ) ^ (2 * d.toNat)) * occupation d (thicken d Rw S_m) f₀) +
                shellCrowdedConst d * kinetic d (thicken d Rw S_m) f₀ ≤
              A_shell * (kinetic d (thicken d Rw S_m) f₀ +
                (C_read / (l : ℝ) ^ (2 * d.toNat)) * occupation d (thicken d Rw S_m) f₀) := by
            dsimp only [A_shell]
            have hdiff :
                (2 * shellSingletConst d + shellCrowdedConst d) *
                  (kinetic d (thicken d Rw S_m) f₀ +
                    (C_read / (l : ℝ) ^ (2 * d.toNat)) * occupation d (thicken d Rw S_m) f₀) -
                (shellSingletConst d *
                  (2 * kinetic d (thicken d Rw S_m) f₀ +
                    (C_read / (l : ℝ) ^ (2 * d.toNat)) * occupation d (thicken d Rw S_m) f₀) +
                  shellCrowdedConst d * kinetic d (thicken d Rw S_m) f₀) =
                (shellSingletConst d + shellCrowdedConst d) *
                  ((C_read / (l : ℝ) ^ (2 * d.toNat)) * occupation d (thicken d Rw S_m) f₀) := by
              ring
            rw [← sub_nonneg, hdiff]
            positivity
          refine h1.trans ?_
          rw [hO_th]
          refine (mul_le_mul_of_nonneg_left (add_le_add hK_th le_rfl) hA_shell_nn).trans_eq ?_
          dsimp only [wSite]
          rw [Finset.mul_sum (s := thicken d Rw S_m) (a := C_read / (l : ℝ) ^ (2 * d.toNat)),
            ← Finset.sum_add_distrib, Finset.mul_sum]
        exact (add_le_add hsing_m hcrowd_m).trans
          (hcomb_m.trans (Finset.sum_le_sum_of_subset_of_nonneg hth_sub fun u _ _ => hwSite_nn u))
    refine (Finset.sum_le_sum hshell_each).trans ?_
    have hoverlap := WeakExchange.sum_thickDyadicShells_le_three_mul
      (Whitney.torusDist I) torusMaxDist
      (fun x y => by
        rw [Wall.torusMaxDist_comm]
        exact Whitney.torusDist_le_add_torusMaxDist I x y)
      (fun x y => Whitney.torusDist_le_add_torusMaxDist I y x)
      hα0 hα_quarter M L_big wSite (fun u _ => hwSite_nn u)
    exact hoverlap.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ L_big)
        fun u _ _ => hwSite_nn u)
      (by norm_num))

/-- Expectation bound for the large-scale (`2 l < 7 b`) term of `extAngleEnsemble_three_regime_le`,
combining `Crude.mean_inv_whitneyScale_le` (for Term 1) with dyadic shell summation
(`WeakExchange.sum_thickDyadicShells_le_three_mul`) and `Crude.mean_mem_crudeLayer_le`
(for Terms 2 & 3). -/
theorem mean_largeScale_terms_le
    (π : Law Ω) (I : Ω → Region d L)
    (cell : Ω → Sites d L → ι) (A : Ω → Finset ι)
    {C_geo C_read ς ζ s₁ R : ℝ} {kc l : ℕ}
    (hς₀ : 0 < ς)
    (hς_shell : ((24 * (d.toNat : ℝ) + 4) * 21 + 2) * ς ≤ 1 / 4)
    (hs₁ : 0 < s₁)
    (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1) (hR : 3 ≤ R) (hl : 4 ≤ l)
    (hζR4 : 4 ≤ ζ * R)
    (hkc_lo : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hkc_hi : ς * ζ * R < ((2 ^ (kc + 1) : ℕ) : ℝ))
    (hL_l : 96 * (d.toNat * l) + 8 * l + 6 < L)
    (hL_ζR : (1 / 4 : ℝ) * (ζ * R) + 6 < (L : ℝ))
    (Y : Region d L)
    (hpart : ∀ ω, 0 < π.weight ω →
      (∀ x ∈ (I ω)ᶜ, cell ω x ∈ A ω) ∧ Wall.IsCellPartition d l (cell ω) (A ω))
    {f₀ : TJConf (Sites d L) → H} {fRead : Ω → Rd → TJConf (Sites d L) → H}
    (hgeo : Crude.SurfaceCellLaw d π I (fun ω x y => cell ω x ≠ cell ω y) C_geo s₁ R l)
    (hread : Crude.ReadingDecomp d π f₀ fRead C_read l) :
    let Z₀ := thicken d (ς * ζ * R + 1) Y
    let Ystar := thicken d (ζ * R) Y
    let C_u : ℝ := 16 * 32 ^ d.toNat
    let C_h : ℝ := (2 * (d.toNat : ℝ)) * (2 : ℝ) ^ (2 + 2 * d.toNat) * C_u
    π.mean (fun ω => ∑ s : Rd,
      C_h *
        (∑ x' ∈ (Crude.crudeLayer d (I ω) Z₀ (5 * ζ * R)).filter
            (fun x' => 2 * (l : ℝ) < 7 * whitneyScale ς kc (I ω) x'),
          (1 / (whitneyScale ς kc (I ω) x') ^ (2 + 2 * d.toNat)) *
            ∑ z ∈ (I ω)ᶜ.filter (fun z => torusMaxDist x' z ≤ ⌊7 * whitneyScale ς kc (I ω) x'⌋₊),
              ∑ z' ∈ (I ω)ᶜ.filter (fun z' => torusMaxDist x' z' ≤ ⌊7 * whitneyScale ς kc (I ω) x'⌋₊),
                cellPairPrice d l (cell ω) (fRead ω s) x' z z')) ≤
      (largeScaleAngleConst d C_geo ς / s₁) *
        (ζ * (kinetic d Ystar f₀ +
            (1 + C_read) * (occupation d Ystar f₀ / (l : ℝ) ^ (2 * d.toNat))) +
          (Real.log R / (R * (l : ℝ))) *
            (occupation d Ystar f₀ / (l : ℝ) ^ d.toNat)) := by
  intro Z₀ Ystar C_u C_h
  have hCg : 0 ≤ C_geo := hgeo.C_geo_nonneg
  have hCr : 0 ≤ C_read := hread.C_read_nonneg
  have hCh_nn : 0 ≤ C_h := by dsimp only [C_h, C_u]; positivity
  have hς₁₆ : ς ≤ 1 / 16 := by
    have hd2 : (2 : ℝ) ≤ (d.toNat : ℝ) := by exact_mod_cast Crude.dim_two_le_toNat d
    nlinarith [hς_shell]
  have hL_4l : 4 * l + 1 ≤ L := by omega
  have hZ₀_sub : Z₀ ⊆ Ystar := by
    refine Crude.thicken_mono ?_ (Finset.Subset.refl Y)
    have : ς * (ζ * R) ≤ (1 / 16 : ℝ) * (ζ * R) :=
      mul_le_mul_of_nonneg_right hς₁₆ (by linarith)
    linarith
  set K₀ := kinetic d Ystar f₀
  set O₀ := occupation d Ystar f₀
  have hK_nn : 0 ≤ K₀ := Crude.kinetic_nonneg d Ystar f₀
  have hO_nn : 0 ≤ O₀ := Crude.occupation_nonneg d Ystar f₀
  let kinSite (u : Sites d L) : ℝ :=
    ∑ v ∈ Ystar.filter (fun v => (torusGraph d.toNat L).Adj u v),
      ordCost (stdSign _) u v f₀
  have hkinSite_nn : ∀ u, 0 ≤ kinSite u := fun u =>
    Finset.sum_nonneg fun v _ => Plaquette.ordCost_nonneg _ u v f₀
  have hkinSite_sum_Ystar : ∑ u ∈ Ystar, kinSite u = K₀ := by
    dsimp only [K₀, kinSite]
    unfold kinetic bonds
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only
    rw [← Finset.sum_filter]
  let A_shell : ℝ := 2 * shellSingletConst d + shellCrowdedConst d
  have hA_shell_nn : 0 ≤ A_shell := by
    dsimp only [A_shell]
    have := shellSingletConst_nonneg d
    have := shellCrowdedConst_nonneg d
    positivity
  let wSite (u : Sites d L) : ℝ :=
    A_shell * (kinSite u + (C_read / (l : ℝ) ^ (2 * d.toNat)) * Exclusion.siteWt f₀ u)
  have hwSite_nn : ∀ u, 0 ≤ wSite u := fun u => by
    dsimp only [wSite]
    have := hkinSite_nn u
    have := Crude.siteWt_nonneg f₀ u
    positivity
  let W_inv (ω : Ω) (x' : Sites d L) : ℝ :=
    if x' ∈ Crude.crudeLayer d (I ω) Z₀ (5 * ζ * R) then
      1 / whitneyScale ς kc (I ω) x'
    else 0
  let L_big (ω : Ω) : Region d L := Crude.crudeLayer d (I ω) Ystar (6 * ζ * R)
  have hpt_draw : ∀ ω, 0 < π.weight ω →
      ∑ s : Rd,
        C_h *
          (∑ x' ∈ (Crude.crudeLayer d (I ω) Z₀ (5 * ζ * R)).filter
              (fun x' => 2 * (l : ℝ) < 7 * whitneyScale ς kc (I ω) x'),
            (1 / (whitneyScale ς kc (I ω) x') ^ (2 + 2 * d.toNat)) *
              ∑ z ∈ (I ω)ᶜ.filter (fun z => torusMaxDist x' z ≤ ⌊7 * whitneyScale ς kc (I ω) x'⌋₊),
                ∑ z' ∈ (I ω)ᶜ.filter (fun z' => torusMaxDist x' z' ≤ ⌊7 * whitneyScale ς kc (I ω) x'⌋₊),
                  cellPairPrice d l (cell ω) (fRead ω s) x' z z') ≤
      C_h *
        (((112 * (15 : ℝ) ^ (2 * d.toNat) / (l : ℝ)) *
            ∑ x' ∈ Z₀, W_inv ω x' * (Exclusion.siteWt f₀ x' / (l : ℝ) ^ d.toNat)) +
          (3 * ∑ u ∈ L_big ω, wSite u)) := by
    intro ω hω
    obtain ⟨hEA, hp⟩ := hpart ω hω
    exact largeScale_draw_sum_readings_le hς₀ hς_shell hCr hl hζR4 hkc_lo hL_4l hL_ζR
      (I ω) Y hEA hp (hread.holes_sum ω hω) (hread.ordCost_sum_le ω hω)
  -- Take `π.mean` on `hpt_draw`:
  refine (π.mean_le hpt_draw).trans ?_
  rw [π.mean_scale, π.mean_add, π.mean_scale, π.mean_scale]
  have hmean_mul_right : ∀ (g : Ω → ℝ) (c : ℝ),
      π.mean (fun ω => g ω * c) = π.mean g * c := fun g c => by
    simp only [Law.mean, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  -- Mean of Term 1 via `Crude.mean_inv_whitneyScale_le`:
  have hmean_t1 :
      π.mean (fun ω => ∑ x' ∈ Z₀, W_inv ω x' * (Exclusion.siteWt f₀ x' / (l : ℝ) ^ d.toNat)) ≤
        ((20 * C_geo / ς) * Real.log R / (s₁ * R)) * (O₀ / (l : ℝ) ^ d.toNat) := by
    rw [π.mean_sum]
    have hx' : ∀ x' ∈ Z₀,
        π.mean (fun ω => W_inv ω x' * (Exclusion.siteWt f₀ x' / (l : ℝ) ^ d.toNat)) ≤
          ((20 * C_geo / ς) * Real.log R / (s₁ * R)) *
            (Exclusion.siteWt f₀ x' / (l : ℝ) ^ d.toNat) := by
      intro x' _
      rw [hmean_mul_right]
      have hinv := Crude.mean_inv_whitneyScale_le (m := 5 * ζ * R) π I Z₀ hCg hs₁ hς₀ hζ₀ hζ₁
        hR hkc_hi (by positivity) (by linarith) (hgeo.layer_prob x')
      exact mul_le_mul_of_nonneg_right hinv
        (div_nonneg (Crude.siteWt_nonneg f₀ x') (by positivity))
    refine (Finset.sum_le_sum hx').trans ?_
    rw [← Finset.mul_sum, ← Finset.sum_div, ← Crude.occupation_eq_sum_siteWt]
    have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Crude.occupation_mono hZ₀_sub f₀) (by positivity))
      (by positivity)
  -- Mean of Terms 2 & 3 via `Crude.mean_mem_crudeLayer_le`:
  have hmean_shells :
      π.mean (fun ω => ∑ u ∈ L_big ω, wSite u) ≤
        ((6 * C_geo / s₁) * ζ) *
          (A_shell * (K₀ + (1 + C_read) * (O₀ / (l : ℝ) ^ (2 * d.toNat)))) := by
    have hpt_u : ∀ ω, ∑ u ∈ L_big ω, wSite u =
        ∑ u ∈ Ystar, (if u ∈ L_big ω then (1 : ℝ) else 0) * wSite u := by
      intro ω
      rw [← Finset.sum_subset (Crude.crudeLayer_subset_right (I ω) Ystar (6 * ζ * R))]
      · exact Finset.sum_congr rfl fun u hu => by rw [ite_eq_left hu, one_mul]
      · intro u _ hnot; rw [ite_eq_right hnot, zero_mul]
    rw [show (fun ω => ∑ u ∈ L_big ω, wSite u) = _ from funext hpt_u, π.mean_sum]
    have hu_each : ∀ u ∈ Ystar,
        π.mean (fun ω => (if u ∈ L_big ω then (1 : ℝ) else 0) * wSite u) ≤
          ((6 * C_geo / s₁) * ζ) * wSite u := by
      intro u _
      rw [hmean_mul_right]
      have hlayer := Crude.mean_mem_crudeLayer_le π I Ystar hCg hs₁ (by linarith)
        (by positivity : 0 ≤ 6 * ζ * R) (hgeo.layer_prob u)
      have hsimp : C_geo * (6 * ζ * R) / (s₁ * R) = (6 * C_geo / s₁) * ζ := by
        have hR_ne : R ≠ 0 := by linarith
        field_simp
      rw [hsimp] at hlayer
      exact mul_le_mul_of_nonneg_right hlayer (hwSite_nn u)
    refine (Finset.sum_le_sum hu_each).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hw_sum : ∑ u ∈ Ystar, wSite u =
        A_shell * (K₀ + C_read * (O₀ / (l : ℝ) ^ (2 * d.toNat))) := by
      dsimp only [wSite]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        hkinSite_sum_Ystar, ← Crude.occupation_eq_sum_siteWt]
      ring
    rw [hw_sum]
    refine mul_le_mul_of_nonneg_left ?_ hA_shell_nn
    have : 0 ≤ O₀ / (l : ℝ) ^ (2 * d.toNat) := by positivity
    linarith
  have hb1 := mul_le_mul_of_nonneg_left hmean_t1
    (by positivity : 0 ≤ 112 * (15 : ℝ) ^ (2 * d.toNat) / (l : ℝ))
  have hb2 := mul_le_mul_of_nonneg_left hmean_shells (by norm_num : (0 : ℝ) ≤ 3)
  refine (mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) hCh_nn).trans ?_
  -- Combine into `largeScaleAngleConst`:
  set E_zeta := ζ * (K₀ + (1 + C_read) * (O₀ / (l : ℝ) ^ (2 * d.toNat)))
  set E_log := (Real.log R / (R * (l : ℝ))) * (O₀ / (l : ℝ) ^ d.toNat)
  have hEz_nn : 0 ≤ E_zeta := by dsimp only [E_zeta]; positivity
  have hEl_nn : 0 ≤ E_log := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ R by linarith)
    dsimp only [E_log]; positivity
  set C_term1 : ℝ := C_h * (112 * (15 : ℝ) ^ (2 * d.toNat) * (20 * C_geo / ς))
  set C_shells : ℝ := C_h * (18 * C_geo * A_shell)
  have hCt1_nn : 0 ≤ C_term1 := by dsimp only [C_term1]; positivity
  have hCsh_nn : 0 ≤ C_shells := by dsimp only [C_shells]; positivity
  have hrew1 :
      C_h * ((112 * (15 : ℝ) ^ (2 * d.toNat) / (l : ℝ)) *
        (((20 * C_geo / ς) * Real.log R / (s₁ * R)) * (O₀ / (l : ℝ) ^ d.toNat))) =
      (C_term1 / s₁) * E_log := by
    dsimp only [C_term1, E_log]
    have hs₁_ne : s₁ ≠ 0 := hs₁.ne'
    have hR_ne : R ≠ 0 := by linarith
    have hl_ne : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
    field_simp
  have hrew2 :
      C_h * (3 * (((6 * C_geo / s₁) * ζ) *
        (A_shell * (K₀ + (1 + C_read) * (O₀ / (l : ℝ) ^ (2 * d.toNat)))))) =
      (C_shells / s₁) * E_zeta := by
    dsimp only [C_shells, E_zeta]
    have hs₁_ne : s₁ ≠ 0 := hs₁.ne'
    field_simp
    ring
  rw [mul_add, hrew1, hrew2]
  have hdiff :
      ((C_term1 + C_shells) / s₁) * (E_zeta + E_log) -
        ((C_term1 / s₁) * E_log + (C_shells / s₁) * E_zeta) =
      (C_term1 / s₁) * E_zeta + (C_shells / s₁) * E_log := by ring
  have hle_tot : (C_term1 / s₁) * E_log + (C_shells / s₁) * E_zeta ≤
      ((C_term1 + C_shells) / s₁) * (E_zeta + E_log) := by
    rw [← sub_nonneg, hdiff]
    positivity
  exact hle_tot.trans_eq (by unfold largeScaleAngleConst; rfl)

end LargeScaleMean
end WeakExchange.AngleMean
