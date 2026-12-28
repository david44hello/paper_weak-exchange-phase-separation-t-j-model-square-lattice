-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Surface
public import WeakExchange.Collar
public import WeakExchange.SeparateDirection
import Mathlib

/-!
# Section 5.2 and Lemma 5.1 (`h:lem:texture2`): the direction in a large window

Defines the 2D wide-window smoothing kernel of Section 5.2:
* Window radius `b'(x)`, here an arbitrary function. The radius of the paper is
  `Statements2D.wideRadius2D`.
* Smooth radial profile `h(v) = clamp(2 - 2 |v|, 0, 1)` (Lipschitz constant `2`, `h = 1` on `|v| ≤ 1/2`,
  `h = 0` on `|v| ≥ 1`),
* Normalized kernel `q_x(z) = h((z - x) / b'(x)) / ∑_{z' ∈ E} h((z' - x) / b'(x))`,
* Wide-window Bloch direction `N_ω(x) = ∑_{z ∈ E} q_x(z) n_ω(z)`.

Proved here:
1. `wideWeight_properties`: `∑_z q_x(z) = 1`, `q_x ≤ C b'(x)⁻²`, `|q_x(z) - q_y(z)| ≤ C b'(x)⁻³`,
   and the first step in the proof of Lemma 5.1, which bounds `|N(x) - N(y)|²` by the
   differences `|n(z) - n(z')|²` in the window.
2. `lemma_5_1_shell_sum`: the sum over the scales in the term with the number of holes, for
   real numbers.
3. `wideTextureT_contraction`, `wideTextureT_boundary`, `wideTextureT_locality`: properties of
   the operator `T_ω`.

Hypotheses of 1: `E` is a union of boxes with sides of at least `q / 4`, `4 ≤ b' ≤ q / 8`, and
`b'` changes by at most one between neighbors.

Missing from Lemma 5.1: the lemma itself. The integral over the labels, the estimate by the
kinetic energy of a state, and the mean over the surfaces and partitions do not occur here.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.SurfaceTexture

open WeakExchange HubbardCoexistence HubbardSurface
open scoped BigOperators

/-- Piecewise-linear radial bump `h(t) = max 0 (min 1 (2 - 2 t))`: equals `1` for `t ≤ 1/2`,
`0` for `t ≥ 1`, and is `2`-Lipschitz. -/
def radialProfile (t : ℝ) : ℝ := max 0 (min 1 (2 - 2 * t))

lemma radialProfile_bounds (t : ℝ) : 0 ≤ radialProfile t ∧ radialProfile t ≤ 1 := by
  unfold radialProfile
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma radialProfile_eq_one {t : ℝ} (ht : t ≤ 1 / 2) : radialProfile t = 1 := by
  unfold radialProfile
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

lemma radialProfile_eq_zero {t : ℝ} (ht : 1 ≤ t) : radialProfile t = 0 := by
  unfold radialProfile
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

lemma radialProfile_lip (t₁ t₂ : ℝ) :
    |radialProfile t₁ - radialProfile t₂| ≤ 2 * |t₁ - t₂| := by
  unfold radialProfile
  have h1 : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
    rw [abs_le]; constructor <;>
      cases le_total 0 a <;> cases le_total 0 b <;>
      simp [max_eq_left, max_eq_right, *] <;> linarith [neg_abs_le (a - b), le_abs_self (a - b)]
  have h2 : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b => by
    rw [abs_le]; constructor <;>
      cases le_total 1 a <;> cases le_total 1 b <;>
      simp [min_eq_left, min_eq_right, *] <;> linarith [neg_abs_le (a - b), le_abs_self (a - b)]
  calc |max 0 (min 1 (2 - 2 * t₁)) - max 0 (min 1 (2 - 2 * t₂))|
      ≤ |min 1 (2 - 2 * t₁) - min 1 (2 - 2 * t₂)| := h1 _ _
    _ ≤ |(2 - 2 * t₁) - (2 - 2 * t₂)| := h2 _ _
    _ = 2 * |t₁ - t₂| := by
        rw [show (2 - 2 * t₁) - (2 - 2 * t₂) = -(2 * (t₁ - t₂)) by ring, abs_neg, abs_mul,
          abs_of_pos two_pos]

/-- Normalized wide-window kernel `q_x(z)` on `E ⊆ Sites .d2 L` with radius function `b' : Sites .d2 L → ℝ`. -/
def wideWeight {L : ℕ} [NeZero L] (E : Region .d2 L) (b' : Sites .d2 L → ℝ)
    (x z : Sites .d2 L) : ℝ :=
  let raw : Sites .d2 L → ℝ := fun w => radialProfile ((torusMaxDist w x : ℝ) / b' x)
  let Z := ∑ w ∈ E, raw w
  if z ∈ E ∧ 0 < Z then raw z / Z else 0

/-- Wide-window smoothed Bloch vector `N(x) = ∑_{z ∈ E} q_x(z) n(z)`. -/
def wideBloch {L : ℕ} [NeZero L] (E : Region .d2 L) (b' : Sites .d2 L → ℝ)
    (n : Sites .d2 L → Fin 3 → ℝ) (x : Sites .d2 L) (a : Fin 3) : ℝ :=
  ∑ z ∈ E, wideWeight E b' x z * n z a

private lemma torusMaxDist_le_iff {L : ℕ} [NeZero L] (w x : Sites .d2 L) (r : ℕ) :
    torusMaxDist w x ≤ r ↔ ∀ j : Fin 2, (w j - x j).val ≤ r ∨ (x j - w j).val ≤ r := by
  have hcoord : ∀ a : ZMod L, min a.val (L - a.val) ≤ r ↔ a.val ≤ r ∨ (-a).val ≤ r := by
    intro a
    by_cases ha : a.val = 0
    · constructor
      · intro _
        left
        rw [ha]
        exact Nat.zero_le r
      · intro _
        exact le_trans (min_le_left _ _) (by rw [ha]; exact Nat.zero_le r)
    · have ha_lt : a.val < L := ZMod.val_lt a
      have hna_lt : (-a).val < L := ZMod.val_lt (-a)
      have hadd_zero : a + (-a) = 0 := by ring
      have hmod : (a.val + (-a).val) % L = 0 := by
        rw [← ZMod.val_add a (-a), hadd_zero, ZMod.val_zero]
      have hdiv : L * ((a.val + (-a).val) / L) = a.val + (-a).val := by
        have h := Nat.div_add_mod (a.val + (-a).val) L
        rw [hmod, Nat.add_zero] at h
        exact h
      have hq_ne0 : (a.val + (-a).val) / L ≠ 0 := by
        intro hq0
        rw [hq0, Nat.mul_zero] at hdiv
        omega
      have hq_lt2 : (a.val + (-a).val) / L < 2 := by
        by_contra hge
        have h2 : 2 ≤ (a.val + (-a).val) / L := by omega
        have hmul : L * 2 ≤ L * ((a.val + (-a).val) / L) := Nat.mul_le_mul_left L h2
        omega
      have hq1 : (a.val + (-a).val) / L = 1 :=
        (show ∀ q : ℕ, q ≠ 0 → q < 2 → q = 1 by intro q h0 h2; omega) _ hq_ne0 hq_lt2
      have hna_eq : (-a).val = L - a.val := by
        rw [hq1, Nat.mul_one] at hdiv
        omega
      rw [hna_eq]
      constructor
      · intro h
        rcases le_total a.val (L - a.val) with hle | hle
        · left; rwa [min_eq_left hle] at h
        · right; rwa [min_eq_right hle] at h
      · rintro (h | h)
        · exact le_trans (min_le_left _ _) h
        · exact le_trans (min_le_right _ _) h
  unfold torusMaxDist
  rw [Finset.sup_le_iff]
  constructor
  · intro h j
    have hj := (hcoord (w j - x j)).mp (h j (Finset.mem_univ _))
    rwa [neg_sub] at hj
  · intro h j _
    have hj : (w j - x j).val ≤ r ∨ (-(w j - x j)).val ≤ r := by
      rw [neg_sub]
      exact h j
    exact (hcoord (w j - x j)).mpr hj

private lemma torusMaxDist_self {L : ℕ} [NeZero L] (x : Sites .d2 L) :
    torusMaxDist x x = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [torusMaxDist_le_iff]
  intro j
  left
  simp [sub_self, ZMod.val_zero]

private lemma torusMaxDist_symm {L : ℕ} [NeZero L] (x y : Sites .d2 L) :
    torusMaxDist x y = torusMaxDist y x := by
  apply le_antisymm
  · rw [torusMaxDist_le_iff]
    intro j
    exact ((torusMaxDist_le_iff y x (torusMaxDist y x)).mp le_rfl j).symm
  · rw [torusMaxDist_le_iff]
    intro j
    exact ((torusMaxDist_le_iff x y (torusMaxDist x y)).mp le_rfl j).symm

private lemma zmod_add_val_bound {L : ℕ} [NeZero L] (a b : ZMod L) (r₁ r₂ : ℕ)
    (ha : a.val ≤ r₁ ∨ (-a).val ≤ r₁) (hb : b.val ≤ r₂ ∨ (-b).val ≤ r₂) :
    (a + b).val ≤ r₁ + r₂ ∨ (-(a + b)).val ≤ r₁ + r₂ := by
  have hmixed : ∀ (u v : ZMod L) (s₁ s₂ : ℕ), u.val ≤ s₁ → (-v).val ≤ s₂ →
      (u + v).val ≤ s₁ + s₂ ∨ (-(u + v)).val ≤ s₁ + s₂ := by
    intro u v s₁ s₂ hu hv
    have hu_lt : u.val < L := ZMod.val_lt u
    have hv_lt : (-v).val < L := ZMod.val_lt (-v)
    by_cases hle : (-v).val ≤ u.val
    · left
      have heq : u + v = ((u.val - (-v).val : ℕ) : ZMod L) := by
        rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        ring
      rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega
    · right
      have hle' : u.val ≤ (-v).val := by omega
      have heq : -(u + v) = (((-v).val - u.val : ℕ) : ZMod L) := by
        rw [Nat.cast_sub hle', ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        ring
      rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · left
    calc (a + b).val = (a.val + b.val) % L := ZMod.val_add a b
      _ ≤ a.val + b.val := Nat.mod_le _ _
      _ ≤ r₁ + r₂ := by omega
  · exact hmixed a b r₁ r₂ ha hb
  · have h := hmixed b a r₂ r₁ hb ha
    rw [add_comm b a, Nat.add_comm r₂ r₁] at h
    exact h
  · right
    rw [neg_add]
    calc (-a + -b).val = ((-a).val + (-b).val) % L := ZMod.val_add (-a) (-b)
      _ ≤ (-a).val + (-b).val := Nat.mod_le _ _
      _ ≤ r₁ + r₂ := by omega

private lemma torusMaxDist_triangle {L : ℕ} [NeZero L] (u w v : Sites .d2 L) :
    torusMaxDist u v ≤ torusMaxDist u w + torusMaxDist w v := by
  rw [torusMaxDist_le_iff]
  intro j
  have h1 := (torusMaxDist_le_iff u w (torusMaxDist u w)).mp le_rfl j
  have h2 := (torusMaxDist_le_iff w v (torusMaxDist w v)).mp le_rfl j
  have ha : u j - v j = (u j - w j) + (w j - v j) := by ring
  have hb : v j - u j = -((u j - w j) + (w j - v j)) := by ring
  rw [ha, hb]
  exact zmod_add_val_bound (u j - w j) (w j - v j) _ _
    (by rwa [neg_sub]) (by rwa [neg_sub])

private lemma torusMaxDist_abs_sub_le {L : ℕ} [NeZero L] (w x y : Sites .d2 L)
    (hxy : torusMaxDist x y ≤ 1) :
    |(torusMaxDist w x : ℝ) - (torusMaxDist w y : ℝ)| ≤ 1 := by
  have h1 : torusMaxDist w x ≤ torusMaxDist w y + 1 := by
    calc torusMaxDist w x ≤ torusMaxDist w y + torusMaxDist y x := torusMaxDist_triangle w y x
      _ = torusMaxDist w y + torusMaxDist x y := by rw [torusMaxDist_symm y x]
      _ ≤ torusMaxDist w y + 1 := Nat.add_le_add_left hxy _
  have h2 : torusMaxDist w y ≤ torusMaxDist w x + 1 := by
    calc torusMaxDist w y ≤ torusMaxDist w x + torusMaxDist x y := torusMaxDist_triangle w x y
      _ ≤ torusMaxDist w x + 1 := Nat.add_le_add_left hxy _
  have h1' : (torusMaxDist w x : ℝ) ≤ (torusMaxDist w y : ℝ) + 1 := by exact_mod_cast h1
  have h2' : (torusMaxDist w y : ℝ) ≤ (torusMaxDist w x : ℝ) + 1 := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

private lemma torusMaxDist_ball_card_le {L : ℕ} [NeZero L] (x : Sites .d2 L) (r : ℕ) :
    ((Finset.univ : Finset (Sites .d2 L)).filter fun w => torusMaxDist w x ≤ r).card ≤
      (2 * r + 1) ^ 2 := by
  let S : Fin Dim.d2.toNat → Finset (ZMod L) := fun j =>
    ((Finset.range (r + 1)).image fun k : ℕ => x j + (k : ZMod L)) ∪
    ((Finset.range r).image fun k : ℕ => x j - ((k + 1 : ℕ) : ZMod L))
  have hS_card : ∀ j : Fin Dim.d2.toNat, (S j).card ≤ 2 * r + 1 := by
    intro j
    calc (S j).card
        ≤ ((Finset.range (r + 1)).image fun k : ℕ => x j + (k : ZMod L)).card +
          ((Finset.range r).image fun k : ℕ => x j - ((k + 1 : ℕ) : ZMod L)).card :=
            Finset.card_union_le _ _
      _ ≤ (Finset.range (r + 1)).card + (Finset.range r).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * r + 1 := by simp; omega
  have hsub : ((Finset.univ : Finset (Sites .d2 L)).filter fun w => torusMaxDist w x ≤ r) ⊆
      Fintype.piFinset S := by
    intro w hw
    rw [Finset.mem_filter] at hw
    have hcoord := (torusMaxDist_le_iff w x r).mp hw.2
    refine Fintype.mem_piFinset.mpr fun j => ?_
    dsimp only [S]
    rcases hcoord j with h1 | h2
    · apply Finset.mem_union_left
      rw [Finset.mem_image]
      refine ⟨(w j - x j).val, Finset.mem_range.mpr (by omega), ?_⟩
      rw [ZMod.natCast_zmod_val]
      ring
    · by_cases h0 : (x j - w j).val = 0
      · apply Finset.mem_union_left
        rw [Finset.mem_image]
        refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        have heq : x j - w j = 0 := by
          rw [← ZMod.natCast_zmod_val (x j - w j), h0, Nat.cast_zero]
        have hwx : w j = x j := (sub_eq_zero.mp heq).symm
        simp [hwx]
      · apply Finset.mem_union_right
        rw [Finset.mem_image]
        refine ⟨(x j - w j).val - 1, Finset.mem_range.mpr (by omega), ?_⟩
        have hsucc : (x j - w j).val - 1 + 1 = (x j - w j).val := by omega
        rw [hsucc, ZMod.natCast_zmod_val]
        ring
  calc ((Finset.univ : Finset (Sites .d2 L)).filter fun w => torusMaxDist w x ≤ r).card
      ≤ (Fintype.piFinset S).card := Finset.card_le_card hsub
    _ = ∏ j : Fin Dim.d2.toNat, (S j).card := Fintype.card_piFinset S
    _ ≤ ∏ _ : Fin Dim.d2.toNat, (2 * r + 1) := Finset.prod_le_prod' fun j _ => hS_card j
    _ = (2 * r + 1) ^ 2 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl

private lemma Bx_card_le {L : ℕ} [NeZero L] (E : Region .d2 L) (b' : Sites .d2 L → ℝ)
    (x : Sites .d2 L) (hb4 : 4 ≤ b' x) :
    ((E.filter fun z => (torusMaxDist z x : ℝ) ≤ 2 * b' x).card : ℝ) ≤ 25 * (b' x) ^ 2 := by
  let r : ℕ := ⌊2 * b' x⌋₊
  have hsub : (E.filter fun z => (torusMaxDist z x : ℝ) ≤ 2 * b' x) ⊆
      (Finset.univ : Finset (Sites .d2 L)).filter fun z => torusMaxDist z x ≤ r := by
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨Finset.mem_univ _, Nat.le_floor hz.2⟩
  have hcard_nat : (E.filter fun z => (torusMaxDist z x : ℝ) ≤ 2 * b' x).card ≤ (2 * r + 1) ^ 2 :=
    (Finset.card_le_card hsub).trans (torusMaxDist_ball_card_le x r)
  have hcard_real : ((E.filter fun z => (torusMaxDist z x : ℝ) ≤ 2 * b' x).card : ℝ) ≤
      (2 * (r : ℝ) + 1) ^ 2 := by
    exact_mod_cast hcard_nat
  have hr_le : (r : ℝ) ≤ 2 * b' x := Nat.floor_le (by linarith)
  have h2r1 : 2 * (r : ℝ) + 1 ≤ 5 * b' x := by linarith
  have h2r1_nn : 0 ≤ 2 * (r : ℝ) + 1 := by positivity
  calc ((E.filter fun z => (torusMaxDist z x : ℝ) ≤ 2 * b' x).card : ℝ)
      ≤ (2 * (r : ℝ) + 1) ^ 2 := hcard_real
    _ ≤ (5 * b' x) ^ 2 := by nlinarith
    _ = 25 * (b' x) ^ 2 := by ring

private lemma wideWeight_Z_lower {L q : ℕ} [NeZero L] (E : Region .d2 L)
    (hE : ThickBoxes .d2 q E) (b' : Sites .d2 L → ℝ) (x : Sites .d2 L) (hx : x ∈ E)
    (hb4 : 4 ≤ b' x) (hbq : b' x ≤ (q : ℝ) / 8) :
    (b' x) ^ 2 / 4 ≤ ∑ w ∈ E, radialProfile ((torusMaxDist w x : ℝ) / b' x) := by
  obtain ⟨a, b, hqb, hbL, hxcube, hcubeE⟩ := hE x hx
  let m : ℕ := ⌊b' x / 2⌋₊
  have hm_le_real : (m : ℝ) ≤ b' x / 2 := Nat.floor_le (by linarith)
  have hreal_lt_m1 : b' x / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one (b' x / 2)
  have hm_ge2 : 2 ≤ m := Nat.le_floor (by norm_num; linarith)
  have h4m_le_b : 4 * m ≤ b := by
    have hqb' : (q : ℝ) ≤ 4 * (b : ℝ) := by exact_mod_cast hqb
    have h4m_real : ((4 * m : ℕ) : ℝ) ≤ (b : ℝ) := by push_cast; linarith
    exact Nat.cast_le.mp h4m_real
  have hxt : ∀ j : Fin 2, (x j - a j).val < b := (Finset.mem_filter.mp hxcube).2
  let f : (Fin 2 → ℕ) → Sites .d2 L := fun k j =>
    if (x j - a j).val + m < b then x j + (k j : ZMod L) else x j - (k j : ZMod L)
  let idx : Finset (Fin 2 → ℕ) := Fintype.piFinset fun _ : Fin 2 => Finset.range (m + 1)
  let S : Finset (Sites .d2 L) := idx.image f
  have hf_cube : ∀ k ∈ idx, f k ∈ cube b a := by
    intro k hk
    have hk' : ∀ j : Fin 2, k j < m + 1 := fun j =>
      Finset.mem_range.mp (Fintype.mem_piFinset.mp hk j)
    unfold cube
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun j => ?_⟩
    have htj : (x j - a j).val < b := hxt j
    have hkj : k j ≤ m := by have := hk' j; omega
    dsimp only [f]
    split_ifs with hdir
    · have heq : x j + (k j : ZMod L) - a j = (((x j - a j).val + k j : ℕ) : ZMod L) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        ring
      rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hkj_le_t : k j ≤ (x j - a j).val := by omega
      have heq : x j - (k j : ZMod L) - a j = (((x j - a j).val - k j : ℕ) : ZMod L) := by
        rw [Nat.cast_sub hkj_le_t, ZMod.natCast_zmod_val]
        ring
      rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega
  have hf_inj : Set.InjOn f (idx : Set (Fin 2 → ℕ)) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hk₁' : ∀ j : Fin 2, k₁ j < m + 1 := fun j =>
      Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_coe.mp hk₁) j)
    have hk₂' : ∀ j : Fin 2, k₂ j < m + 1 := fun j =>
      Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_coe.mp hk₂) j)
    funext j
    have hj : f k₁ j = f k₂ j := congrFun heq j
    dsimp only [f] at hj
    have hcast : (k₁ j : ZMod L) = (k₂ j : ZMod L) := by
      split_ifs at hj with hdir
      · exact add_left_cancel hj
      · have h := congrArg (fun u => x j - u) hj
        simpa [sub_sub_cancel] using h
    have hval := congrArg ZMod.val hcast
    have hk1_lt : k₁ j < L := by have := hk₁' j; omega
    have hk2_lt : k₂ j < L := by have := hk₂' j; omega
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hk1_lt,
      Nat.mod_eq_of_lt hk2_lt] at hval
    exact hval
  have hS_card : S.card = (m + 1) ^ 2 := by
    rw [Finset.card_image_of_injOn hf_inj, Fintype.card_piFinset]
    simp
  have hS_sub_E : S ⊆ E := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
    exact hcubeE (hf_cube k hk)
  have hS_dist : ∀ w ∈ S, torusMaxDist w x ≤ m := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
    rw [torusMaxDist_le_iff]
    intro j
    have hkj : k j < m + 1 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hk j)
    dsimp only [f]
    split_ifs with hdir
    · left
      rw [add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega
    · right
      rw [sub_sub_cancel, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega
  have hb_pos : 0 < b' x := by linarith
  have hS_one : ∀ w ∈ S, radialProfile ((torusMaxDist w x : ℝ) / b' x) = 1 := by
    intro w hw
    apply radialProfile_eq_one
    rw [div_le_iff₀ hb_pos]
    have hwd : (torusMaxDist w x : ℝ) ≤ (m : ℝ) := by exact_mod_cast hS_dist w hw
    linarith
  have hsum_ge : (S.card : ℝ) ≤ ∑ w ∈ E, radialProfile ((torusMaxDist w x : ℝ) / b' x) := by
    calc (S.card : ℝ) = ∑ _w ∈ S, (1 : ℝ) := by simp
      _ = ∑ w ∈ S, radialProfile ((torusMaxDist w x : ℝ) / b' x) :=
            Finset.sum_congr rfl fun w hw => (hS_one w hw).symm
      _ ≤ ∑ w ∈ E, radialProfile ((torusMaxDist w x : ℝ) / b' x) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub_E fun w _ _ =>
              (radialProfile_bounds _).1
  have hsq : (b' x) ^ 2 / 4 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 : b' x / 2 ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h2 : (b' x / 2) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    linarith
  rw [hS_card] at hsum_ge
  have hcast : (((m + 1) ^ 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
  linarith

private lemma raw_eq_zero_of_gt {L : ℕ} [NeZero L] (b' : Sites .d2 L → ℝ)
    (x y w : Sites .d2 L) (hb4 : 4 ≤ b' x) (hby : |b' x - b' y| ≤ 1)
    (hxy : torusMaxDist x y ≤ 1) (hfar : 2 * b' x < (torusMaxDist w x : ℝ)) :
    radialProfile ((torusMaxDist w x : ℝ) / b' x) = 0 ∧
    radialProfile ((torusMaxDist w y : ℝ) / b' y) = 0 := by
  have hbx_pos : 0 < b' x := by linarith
  have hby_bounds := abs_le.mp hby
  have hby_pos : 0 < b' y := by linarith
  have hd_diff := (abs_le.mp (torusMaxDist_abs_sub_le w x y hxy)).2
  constructor
  · apply radialProfile_eq_zero
    rw [one_le_div hbx_pos]
    linarith
  · apply radialProfile_eq_zero
    rw [one_le_div hby_pos]
    linarith

private lemma raw_diff_le {L : ℕ} [NeZero L] (b' : Sites .d2 L → ℝ)
    (x y w : Sites .d2 L) (hb4 : 4 ≤ b' x) (hby : |b' x - b' y| ≤ 1)
    (hxy : torusMaxDist x y ≤ 1) :
    |radialProfile ((torusMaxDist w x : ℝ) / b' x) -
      radialProfile ((torusMaxDist w y : ℝ) / b' y)| ≤ 8 / b' x := by
  have hbx_pos : 0 < b' x := by linarith
  by_cases hfar : 2 * b' x < (torusMaxDist w x : ℝ)
  · have ⟨h1, h2⟩ := raw_eq_zero_of_gt b' x y w hb4 hby hxy hfar
    rw [h1, h2, sub_self, abs_zero]
    positivity
  · have hdx_le : (torusMaxDist w x : ℝ) ≤ 2 * b' x := not_lt.mp hfar
    set dx : ℝ := (torusMaxDist w x : ℝ)
    set dy : ℝ := (torusMaxDist w y : ℝ)
    set bx : ℝ := b' x
    set by' : ℝ := b' y
    have hby_ge : (3 / 4 : ℝ) * bx ≤ by' := by linarith [(abs_le.mp hby).2]
    have hby_pos : 0 < by' := by linarith
    have hd_diff : |dx - dy| ≤ 1 := torusMaxDist_abs_sub_le w x y hxy
    have hb_diff : |by' - bx| ≤ 1 := by rw [abs_sub_comm]; exact hby
    have hdx_nn : 0 ≤ dx := Nat.cast_nonneg _
    have hsplit : dx / bx - dy / by' = (dx - dy) / by' + dx * (by' - bx) / (bx * by') := by
      field_simp [hbx_pos.ne', hby_pos.ne']
      ring
    have hterm1 : |(dx - dy) / by'| ≤ 4 / (3 * bx) := by
      rw [abs_div, abs_of_pos hby_pos, div_le_div_iff₀ hby_pos (by positivity)]
      have h1 : |dx - dy| * (3 * bx) ≤ 1 * (3 * bx) :=
        mul_le_mul_of_nonneg_right hd_diff (by linarith)
      linarith
    have hterm2 : |dx * (by' - bx) / (bx * by')| ≤ 8 / (3 * bx) := by
      rw [abs_div, abs_mul, abs_of_nonneg hdx_nn, abs_of_pos (mul_pos hbx_pos hby_pos),
        div_le_div_iff₀ (mul_pos hbx_pos hby_pos) (by positivity)]
      have h1 : dx * |by' - bx| ≤ 2 * bx := by
        calc dx * |by' - bx| ≤ (2 * bx) * 1 := mul_le_mul hdx_le hb_diff (abs_nonneg _) (by linarith)
          _ = 2 * bx := mul_one _
      have h2 : dx * |by' - bx| * (3 * bx) ≤ 6 * bx ^ 2 := by
        calc dx * |by' - bx| * (3 * bx) ≤ (2 * bx) * (3 * bx) :=
              mul_le_mul_of_nonneg_right h1 (by linarith)
          _ = 6 * bx ^ 2 := by ring
      have h3 : 6 * bx ^ 2 ≤ 8 * (bx * by') := by
        calc 6 * bx ^ 2 = (8 * bx) * ((3 / 4 : ℝ) * bx) := by ring
          _ ≤ (8 * bx) * by' := mul_le_mul_of_nonneg_left hby_ge (by linarith)
          _ = 8 * (bx * by') := by ring
      linarith
    calc |radialProfile (dx / bx) - radialProfile (dy / by')|
        ≤ 2 * |dx / bx - dy / by'| := radialProfile_lip _ _
      _ = 2 * |(dx - dy) / by' + dx * (by' - bx) / (bx * by')| := by rw [hsplit]
      _ ≤ 2 * (|(dx - dy) / by'| + |dx * (by' - bx) / (bx * by')|) := by
            gcongr; exact abs_add_le _ _
      _ ≤ 2 * (4 / (3 * bx) + 8 / (3 * bx)) := by linarith
      _ = 8 / bx := by field_simp [hbx_pos.ne']; ring

/-- **Fundamental wide-window kernel bounds**:
on a `ThickBoxes .d2 q E` exterior with `4 ≤ b' x ≤ q / 8` and `|b' x - b' y| ≤ 1` for neighbors `x, y ∈ E`:
1. `∑_{z ∈ E} q_x(z) = 1`,
2. `0 ≤ q_x(z) ≤ C / (b' x)²`,
3. `|q_x(z) - q_y(z)| ≤ C / (b' x)³`,
4. `∑_a (N(x) a - N(y) a)² ≤ C / (b' x)² * (1 / |B_x|²) ∑_{z, z' ∈ B_x} ∑_a (n z a - n z' a)²`
   where `B_x = {z ∈ E | torusMaxDist z x ≤ 2 b' x}`. -/
theorem wideWeight_properties :
    ∃ C : ℝ, 0 < C ∧
      ∀ {L q : ℕ} [NeZero L], q ≤ L →
      ∀ (E : Region .d2 L), ThickBoxes .d2 q E →
      ∀ (b' : Sites .d2 L → ℝ),
        (∀ x ∈ E, 4 ≤ b' x ∧ b' x ≤ (q : ℝ) / 8) →
        (∀ x ∈ E, ∀ y ∈ E, torusMaxDist x y ≤ 1 → |b' x - b' y| ≤ 1) →
        (∀ x ∈ E, ∑ z ∈ E, wideWeight E b' x z = 1) ∧
        (∀ x ∈ E, ∀ z ∈ E, 0 ≤ wideWeight E b' x z ∧ wideWeight E b' x z ≤ C / (b' x) ^ 2) ∧
        (∀ x ∈ E, ∀ y ∈ E, torusMaxDist x y ≤ 1 → ∀ z ∈ E,
          |wideWeight E b' x z - wideWeight E b' y z| ≤ C / (b' x) ^ 3) ∧
        (∀ x ∈ E, ∀ y ∈ E, torusMaxDist x y ≤ 1 →
          ∀ n : Sites .d2 L → Fin 3 → ℝ,
          let Bx := E.filter fun z => (torusMaxDist z x : ℝ) ≤ 2 * b' x
          ∑ a : Fin 3, (wideBloch E b' n x a - wideBloch E b' n y a) ^ 2 ≤
            (C / (b' x) ^ 2) *
              ((1 / ((Bx.card : ℝ) ^ 2)) *
                ∑ z ∈ Bx, ∑ z' ∈ Bx, ∑ a : Fin 3, (n z a - n z' a) ^ 2)) := by
  refine ⟨(625 * 6000 ^ 2 : ℝ), by norm_num, ?_⟩
  intro L q _ _hqL E hE b' hb' hlip
  have hZ_lower : ∀ x ∈ E,
      (b' x) ^ 2 / 4 ≤ ∑ w ∈ E, radialProfile ((torusMaxDist w x : ℝ) / b' x) :=
    fun x hx => wideWeight_Z_lower E hE b' x hx (hb' x hx).1 (hb' x hx).2
  have hZ_pos : ∀ x ∈ E, 0 < ∑ w ∈ E, radialProfile ((torusMaxDist w x : ℝ) / b' x) := by
    intro x hx
    have h4 : 4 ≤ b' x := (hb' x hx).1
    have hlow := hZ_lower x hx
    nlinarith
  have hwide_eq : ∀ x ∈ E, ∀ z ∈ E,
      wideWeight E b' x z =
        radialProfile ((torusMaxDist z x : ℝ) / b' x) /
          ∑ w ∈ E, radialProfile ((torusMaxDist w x : ℝ) / b' x) := by
    intro x hx z hz
    dsimp only [wideWeight]
    rw [if_pos ⟨hz, hZ_pos x hx⟩]
  have hsum1 : ∀ x ∈ E, ∑ z ∈ E, wideWeight E b' x z = 1 := by
    intro x hx
    rw [Finset.sum_congr rfl fun z hz => hwide_eq x hx z hz, ← Finset.sum_div,
      div_self (hZ_pos x hx).ne']
  have hdiff6000 : ∀ x ∈ E, ∀ y ∈ E, torusMaxDist x y ≤ 1 → ∀ z ∈ E,
      |wideWeight E b' x z - wideWeight E b' y z| ≤ 6000 / (b' x) ^ 3 := by
    intro x hx y hy hxy z hz
    have hb4x : 4 ≤ b' x := (hb' x hx).1
    have hby : |b' x - b' y| ≤ 1 := hlip x hx y hy hxy
    have hbx_pos : 0 < b' x := by linarith
    have hby_ge : (3 / 4 : ℝ) * b' x ≤ b' y := by linarith [(abs_le.mp hby).2]
    have hby_pos : 0 < b' y := by linarith
    set rawX : Sites .d2 L → ℝ := fun w => radialProfile ((torusMaxDist w x : ℝ) / b' x)
    set rawY : Sites .d2 L → ℝ := fun w => radialProfile ((torusMaxDist w y : ℝ) / b' y)
    set ZX : ℝ := ∑ w ∈ E, rawX w
    set ZY : ℝ := ∑ w ∈ E, rawY w
    have hZX_ge : (b' x) ^ 2 / 4 ≤ ZX := hZ_lower x hx
    have hZY_ge : (b' y) ^ 2 / 4 ≤ ZY := hZ_lower y hy
    have hZX_pos : 0 < ZX := hZ_pos x hx
    have hZY_pos : 0 < ZY := hZ_pos y hy
    have hZY_ge_bx : (9 / 64 : ℝ) * (b' x) ^ 2 ≤ ZY := by nlinarith
    set Bx := E.filter fun w => (torusMaxDist w x : ℝ) ≤ 2 * b' x
    have hZ_diff : |ZX - ZY| ≤ 200 * b' x := by
      have hsub_eq : ZX - ZY = ∑ w ∈ Bx, (rawX w - rawY w) := by
        rw [← Finset.sum_sub_distrib]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun w hwE hwBx => ?_
        have hfar : 2 * b' x < (torusMaxDist w x : ℝ) := by
          rw [Finset.mem_filter] at hwBx
          push_neg at hwBx
          exact hwBx hwE
        have ⟨h1, h2⟩ := raw_eq_zero_of_gt b' x y w hb4x hby hxy hfar
        dsimp only [rawX, rawY]
        rw [h1, h2, sub_self]
      rw [hsub_eq]
      calc |∑ w ∈ Bx, (rawX w - rawY w)|
          ≤ ∑ w ∈ Bx, |rawX w - rawY w| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _w ∈ Bx, (8 / b' x) :=
              Finset.sum_le_sum fun w _ => raw_diff_le b' x y w hb4x hby hxy
        _ = (Bx.card : ℝ) * (8 / b' x) := by simp
        _ ≤ (25 * (b' x) ^ 2) * (8 / b' x) :=
              mul_le_mul_of_nonneg_right (Bx_card_le E b' x hb4x) (by positivity)
        _ = 200 * b' x := by field_simp [hbx_pos.ne']; ring
    have hsplit : rawX z / ZX - rawY z / ZY =
        (rawX z - rawY z) / ZX + rawY z * (ZY - ZX) / (ZX * ZY) := by
      field_simp [hZX_pos.ne', hZY_pos.ne']
      ring
    have h1 : |(rawX z - rawY z) / ZX| ≤ 32 / (b' x) ^ 3 := by
      rw [abs_div, abs_of_pos hZX_pos, div_le_div_iff₀ hZX_pos (by positivity)]
      have hnum : |rawX z - rawY z| ≤ 8 / b' x := raw_diff_le b' x y z hb4x hby hxy
      have hnum_mul : |rawX z - rawY z| * b' x ≤ 8 := by
        have hm := mul_le_mul_of_nonneg_right hnum hbx_pos.le
        rwa [div_mul_cancel₀ _ hbx_pos.ne'] at hm
      have hnum3 : |rawX z - rawY z| * (b' x) ^ 3 ≤ 8 * (b' x) ^ 2 := by
        calc |rawX z - rawY z| * (b' x) ^ 3
            = (|rawX z - rawY z| * b' x) * (b' x) ^ 2 := by ring
          _ ≤ 8 * (b' x) ^ 2 := mul_le_mul_of_nonneg_right hnum_mul (sq_nonneg _)
      linarith
    have h2 : |rawY z * (ZY - ZX) / (ZX * ZY)| ≤ 5968 / (b' x) ^ 3 := by
      rw [abs_div, abs_mul, abs_of_nonneg (radialProfile_bounds _).1,
        abs_of_pos (mul_pos hZX_pos hZY_pos), abs_sub_comm]
      rw [div_le_div_iff₀ (mul_pos hZX_pos hZY_pos) (by positivity)]
      have hraw_le : rawY z ≤ 1 := (radialProfile_bounds _).2
      have hnum : rawY z * |ZX - ZY| ≤ 200 * b' x := by
        calc rawY z * |ZX - ZY| ≤ 1 * (200 * b' x) :=
              mul_le_mul hraw_le hZ_diff (abs_nonneg _) zero_le_one
          _ = 200 * b' x := one_mul _
      have hden : (9 / 256 : ℝ) * (b' x) ^ 4 ≤ ZX * ZY := by
        have h2' : 0 ≤ (9 / 64 : ℝ) * (b' x) ^ 2 := by positivity
        calc (9 / 256 : ℝ) * (b' x) ^ 4
            = ((b' x) ^ 2 / 4) * ((9 / 64 : ℝ) * (b' x) ^ 2) := by ring
          _ ≤ ZX * ZY := mul_le_mul hZX_ge hZY_ge_bx h2' hZX_pos.le
      have hbx4_nn : 0 ≤ (b' x) ^ 4 := by positivity
      have hnum' : rawY z * |ZX - ZY| * (b' x) ^ 3 ≤ 200 * (b' x) ^ 4 := by
        calc rawY z * |ZX - ZY| * (b' x) ^ 3
            ≤ (200 * b' x) * (b' x) ^ 3 :=
              mul_le_mul_of_nonneg_right hnum (by positivity)
          _ = 200 * (b' x) ^ 4 := by ring
      linarith
    calc |wideWeight E b' x z - wideWeight E b' y z|
        = |(rawX z - rawY z) / ZX + rawY z * (ZY - ZX) / (ZX * ZY)| := by
            rw [hwide_eq x hx z hz, hwide_eq y hy z hz, hsplit]
      _ ≤ |(rawX z - rawY z) / ZX| + |rawY z * (ZY - ZX) / (ZX * ZY)| := abs_add_le _ _
      _ ≤ 32 / (b' x) ^ 3 + 5968 / (b' x) ^ 3 := add_le_add h1 h2
      _ = 6000 / (b' x) ^ 3 := by ring
  refine ⟨hsum1, ?_, ?_, ?_⟩
  · intro x hx z hz
    rw [hwide_eq x hx z hz]
    have h4 : 4 ≤ b' x := (hb' x hx).1
    have hbx_pos : 0 < b' x := by linarith
    have hZp : 0 < ∑ w ∈ E, radialProfile ((torusMaxDist w x : ℝ) / b' x) := hZ_pos x hx
    have hZl := hZ_lower x hx
    constructor
    · exact div_nonneg (radialProfile_bounds _).1 hZp.le
    · have hle4 : radialProfile ((torusMaxDist z x : ℝ) / b' x) /
          (∑ w ∈ E, radialProfile ((torusMaxDist w x : ℝ) / b' x)) ≤ 4 / (b' x) ^ 2 := by
        rw [div_le_div_iff₀ hZp (by positivity)]
        have hraw_le : radialProfile ((torusMaxDist z x : ℝ) / b' x) ≤ 1 :=
          (radialProfile_bounds _).2
        have h1 : radialProfile ((torusMaxDist z x : ℝ) / b' x) * (b' x) ^ 2 ≤ 1 * (b' x) ^ 2 :=
          mul_le_mul_of_nonneg_right hraw_le (sq_nonneg _)
        linarith
      exact hle4.trans (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
  · intro x hx y hy hxy z hz
    have h4 : 4 ≤ b' x := (hb' x hx).1
    have hbx_pos : 0 < b' x := by linarith
    exact (hdiff6000 x hx y hy hxy z hz).trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  · intro x hx y hy hxy n
    intro Bx
    have hb4x : 4 ≤ b' x := (hb' x hx).1
    have hbx_pos : 0 < b' x := by linarith
    have hby : |b' x - b' y| ≤ 1 := hlip x hx y hy hxy
    let d : Sites .d2 L → ℝ := fun z => wideWeight E b' x z - wideWeight E b' y z
    have hd_zero : ∀ z ∈ E, z ∉ Bx → d z = 0 := by
      intro z hzE hzBx
      have hfar : 2 * b' x < (torusMaxDist z x : ℝ) := by
        rw [Finset.mem_filter] at hzBx
        push_neg at hzBx
        exact hzBx hzE
      have ⟨h1, h2⟩ := raw_eq_zero_of_gt b' x y z hb4x hby hxy hfar
      dsimp only [d]
      rw [hwide_eq x hx z hzE, hwide_eq y hy z hzE, h1, h2, zero_div, zero_div, sub_self]
    have hsum_d : ∑ z ∈ Bx, d z = 0 := by
      have hE_eq : ∑ z ∈ Bx, d z = ∑ z ∈ E, d z :=
        Finset.sum_subset (Finset.filter_subset _ _) fun z hzE hzBx => hd_zero z hzE hzBx
      rw [hE_eq]
      simp only [d, Finset.sum_sub_distrib, hsum1 x hx, hsum1 y hy, sub_self]
    have hxBx : x ∈ Bx := by
      rw [Finset.mem_filter]
      refine ⟨hx, ?_⟩
      rw [torusMaxDist_self]
      push_cast
      linarith
    have hBx_pos : 0 < (Bx.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hxBx⟩)
    have hf1 : ∑ p ∈ Bx ×ˢ Bx, (d p.1) ^ 2 ≤ (625 * 6000 ^ 2 : ℝ) / (b' x) ^ 2 := by
      rw [Finset.sum_product]
      have hsq_d : ∀ z ∈ Bx, (d z) ^ 2 ≤ (6000 / (b' x) ^ 3) ^ 2 := by
        intro z hz
        have hzE : z ∈ E := (Finset.mem_filter.mp hz).1
        have habs : |d z| ≤ 6000 / (b' x) ^ 3 := hdiff6000 x hx y hy hxy z hzE
        rw [← sq_abs (d z)]
        nlinarith [abs_nonneg (d z)]
      have hsum_d2 : ∑ z ∈ Bx, (d z) ^ 2 ≤ (Bx.card : ℝ) * (6000 / (b' x) ^ 3) ^ 2 := by
        calc ∑ z ∈ Bx, (d z) ^ 2
            ≤ ∑ _z ∈ Bx, (6000 / (b' x) ^ 3) ^ 2 := Finset.sum_le_sum hsq_d
          _ = (Bx.card : ℝ) * (6000 / (b' x) ^ 3) ^ 2 := by simp
      have hBx_le : (Bx.card : ℝ) ≤ 25 * (b' x) ^ 2 := Bx_card_le E b' x hb4x
      have hBx_sq : (Bx.card : ℝ) ^ 2 ≤ 625 * (b' x) ^ 4 := by
        have h1 : (Bx.card : ℝ) ^ 2 ≤ (25 * (b' x) ^ 2) ^ 2 := by nlinarith
        linarith
      calc ∑ z ∈ Bx, ∑ _z' ∈ Bx, (d z) ^ 2
          = (Bx.card : ℝ) * ∑ z ∈ Bx, (d z) ^ 2 := by
              simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        _ ≤ (Bx.card : ℝ) * ((Bx.card : ℝ) * (6000 / (b' x) ^ 3) ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_d2 (Nat.cast_nonneg _)
        _ = (Bx.card : ℝ) ^ 2 * (6000 / (b' x) ^ 3) ^ 2 := by ring
        _ ≤ (625 * (b' x) ^ 4) * (6000 / (b' x) ^ 3) ^ 2 :=
              mul_le_mul_of_nonneg_right hBx_sq (by positivity)
        _ = (625 * 6000 ^ 2 : ℝ) / (b' x) ^ 2 := by
              field_simp [hbx_pos.ne']
    have hper_a : ∀ a : Fin 3,
        (wideBloch E b' n x a - wideBloch E b' n y a) ^ 2 ≤
          ((625 * 6000 ^ 2 : ℝ) / (b' x) ^ 2) *
            ((1 / ((Bx.card : ℝ) ^ 2)) *
              ∑ z ∈ Bx, ∑ z' ∈ Bx, (n z a - n z' a) ^ 2) := by
      intro a
      have hdiff_eq : wideBloch E b' n x a - wideBloch E b' n y a = ∑ z ∈ Bx, d z * n z a := by
        unfold wideBloch
        rw [← Finset.sum_sub_distrib]
        have h1 : ∀ z, wideWeight E b' x z * n z a - wideWeight E b' y z * n z a = d z * n z a :=
          fun z => by dsimp only [d]; ring
        simp_rw [h1]
        symm
        exact Finset.sum_subset (Finset.filter_subset _ _) fun z hzE hzBx => by
          rw [hd_zero z hzE hzBx, zero_mul]
      have hscaled : (Bx.card : ℝ) * (wideBloch E b' n x a - wideBloch E b' n y a) =
          ∑ p ∈ Bx ×ˢ Bx, d p.1 * (n p.1 a - n p.2 a) := by
        rw [hdiff_eq, Finset.sum_product]
        have hzero : ∑ z ∈ Bx, ∑ z' ∈ Bx, d z * n z' a = 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_eq_zero fun z' _ => by rw [← Finset.sum_mul, hsum_d, zero_mul]
        have hfirst : ∑ z ∈ Bx, ∑ _z' ∈ Bx, d z * n z a = (Bx.card : ℝ) * ∑ z ∈ Bx, d z * n z a := by
          simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        calc (Bx.card : ℝ) * ∑ z ∈ Bx, d z * n z a
            = (∑ z ∈ Bx, ∑ _z' ∈ Bx, d z * n z a) - (∑ z ∈ Bx, ∑ z' ∈ Bx, d z * n z' a) := by
                rw [hfirst, hzero, sub_zero]
          _ = ∑ z ∈ Bx, ∑ z' ∈ Bx, d z * (n z a - n z' a) := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun z _ => ?_
                rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun z' _ => by ring
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Bx ×ˢ Bx)
        (fun p => d p.1) (fun p => n p.1 a - n p.2 a)
      have hmul_sq : (Bx.card : ℝ) ^ 2 * (wideBloch E b' n x a - wideBloch E b' n y a) ^ 2 ≤
          ((625 * 6000 ^ 2 : ℝ) / (b' x) ^ 2) * ∑ z ∈ Bx, ∑ z' ∈ Bx, (n z a - n z' a) ^ 2 := by
        calc (Bx.card : ℝ) ^ 2 * (wideBloch E b' n x a - wideBloch E b' n y a) ^ 2
            = ((Bx.card : ℝ) * (wideBloch E b' n x a - wideBloch E b' n y a)) ^ 2 := by ring
          _ = (∑ p ∈ Bx ×ˢ Bx, d p.1 * (n p.1 a - n p.2 a)) ^ 2 := by rw [hscaled]
          _ ≤ (∑ p ∈ Bx ×ˢ Bx, (d p.1) ^ 2) * (∑ p ∈ Bx ×ˢ Bx, (n p.1 a - n p.2 a) ^ 2) := hcs
          _ ≤ ((625 * 6000 ^ 2 : ℝ) / (b' x) ^ 2) * (∑ p ∈ Bx ×ˢ Bx, (n p.1 a - n p.2 a) ^ 2) :=
                mul_le_mul_of_nonneg_right hf1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          _ = ((625 * 6000 ^ 2 : ℝ) / (b' x) ^ 2) * ∑ z ∈ Bx, ∑ z' ∈ Bx, (n z a - n z' a) ^ 2 := by
                rw [Finset.sum_product]
      have hBx2_pos : 0 < (Bx.card : ℝ) ^ 2 := sq_pos_of_pos hBx_pos
      have hstep := mul_le_mul_of_nonneg_left hmul_sq (by positivity : 0 ≤ 1 / (Bx.card : ℝ) ^ 2)
      have hlhs : 1 / (Bx.card : ℝ) ^ 2 *
          ((Bx.card : ℝ) ^ 2 * (wideBloch E b' n x a - wideBloch E b' n y a) ^ 2) =
          (wideBloch E b' n x a - wideBloch E b' n y a) ^ 2 := by
        field_simp [hBx2_pos.ne']
      have hrhs : 1 / (Bx.card : ℝ) ^ 2 *
          (((625 * 6000 ^ 2 : ℝ) / (b' x) ^ 2) * ∑ z ∈ Bx, ∑ z' ∈ Bx, (n z a - n z' a) ^ 2) =
          ((625 * 6000 ^ 2 : ℝ) / (b' x) ^ 2) *
            ((1 / (Bx.card : ℝ) ^ 2) * ∑ z ∈ Bx, ∑ z' ∈ Bx, (n z a - n z' a) ^ 2) := by ring
      linarith
    have hswap : ∑ a : Fin 3, ∑ z ∈ Bx, ∑ z' ∈ Bx, (n z a - n z' a) ^ 2 =
        ∑ z ∈ Bx, ∑ z' ∈ Bx, ∑ a : Fin 3, (n z a - n z' a) ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => Finset.sum_comm
    calc ∑ a : Fin 3, (wideBloch E b' n x a - wideBloch E b' n y a) ^ 2
        ≤ ∑ a : Fin 3, ((625 * 6000 ^ 2 : ℝ) / (b' x) ^ 2) *
            ((1 / ((Bx.card : ℝ) ^ 2)) * ∑ z ∈ Bx, ∑ z' ∈ Bx, (n z a - n z' a) ^ 2) :=
          Finset.sum_le_sum fun a _ => hper_a a
      _ = ((625 * 6000 ^ 2 : ℝ) / (b' x) ^ 2) *
            ((1 / ((Bx.card : ℝ) ^ 2)) *
              ∑ a : Fin 3, ∑ z ∈ Bx, ∑ z' ∈ Bx, (n z a - n z' a) ^ 2) := by
          simp only [← Finset.mul_sum]
      _ = ((625 * 6000 ^ 2 : ℝ) / (b' x) ^ 2) *
            ((1 / ((Bx.card : ℝ) ^ 2)) *
              ∑ z ∈ Bx, ∑ z' ∈ Bx, ∑ a : Fin 3, (n z a - n z' a) ^ 2) := by
          rw [hswap]

/-- **The sum over the scales in Lemma 5.1 (`h:lem:texture2`), for real numbers**:
if `1 ≤ ϱ ≤ 2^{m₀}`, then
`(R / (s₁ l²)) * (1 / ϱ + ∑_{m₀ ≤ m < M} 2^{-m} + 1 / (ς² ζ R))`
`≤ (1 / s₁) * (3 R / (l² ϱ) + 1 / (ς² ζ l²))`.
This is the factor of the number of holes. The factor of the kinetic energy is not treated. -/
theorem lemma_5_1_shell_sum {s₁ R l ϱ ζ ς : ℝ}
    (hs₁ : 0 < s₁) (hR : 0 < R) (hl : 0 < l) (hϱ : 1 ≤ ϱ) (hζ : 0 < ζ) (hς : 0 < ς)
    (m₀ M : ℕ) (hM : ϱ ≤ (2 : ℝ) ^ m₀) :
    (R / (s₁ * l ^ 2)) *
      (1 / ϱ + (∑ m ∈ Finset.Ico m₀ M, ((2 : ℝ) ^ m)⁻¹) + 1 / (ς ^ 2 * ζ * R)) ≤
    (1 / s₁) * (3 * R / (l ^ 2 * ϱ) + 1 / (ς ^ 2 * ζ * l ^ 2)) := by
  have hϱ_pos : 0 < ϱ := by linarith
  have hgeom : ∑ m ∈ Finset.Ico m₀ M, ((2 : ℝ) ^ m)⁻¹ ≤ 2 / ϱ := by
    by_cases hle : m₀ ≤ M
    · have hsum_eq : ∑ m ∈ Finset.Ico m₀ M, ((2 : ℝ) ^ m)⁻¹ =
          ((2 : ℝ) ^ m₀)⁻¹ * ∑ k ∈ Finset.range (M - m₀), ((1 / 2 : ℝ) ^ k) := by
        rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_add, mul_inv, one_div, inv_pow]
      rw [hsum_eq, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hsub_eq : ((1 / 2 : ℝ) ^ (M - m₀) - 1) / (1 / 2 - 1) =
          2 * (1 - (1 / 2 : ℝ) ^ (M - m₀)) := by ring
      have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ (M - m₀) := by positivity
      have hpow_le1 : (1 / 2 : ℝ) ^ (M - m₀) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      have hsub_le : ((1 / 2 : ℝ) ^ (M - m₀) - 1) / (1 / 2 - 1) ≤ 2 := by linarith
      have hsub_nn : 0 ≤ ((1 / 2 : ℝ) ^ (M - m₀) - 1) / (1 / 2 - 1) := by linarith
      have hinv_le : ((2 : ℝ) ^ m₀)⁻¹ ≤ 1 / ϱ := by
        rw [one_div]; exact inv_anti₀ hϱ_pos hM
      calc ((2 : ℝ) ^ m₀)⁻¹ * (((1 / 2 : ℝ) ^ (M - m₀) - 1) / (1 / 2 - 1))
          ≤ (1 / ϱ) * 2 := mul_le_mul hinv_le hsub_le hsub_nn (by positivity)
        _ = 2 / ϱ := by ring
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      positivity
  have h12 : 1 / ϱ + 2 / ϱ = 3 / ϱ := by ring
  have hinner : 1 / ϱ + (∑ m ∈ Finset.Ico m₀ M, ((2 : ℝ) ^ m)⁻¹) + 1 / (ς ^ 2 * ζ * R) ≤
      3 / ϱ + 1 / (ς ^ 2 * ζ * R) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ R / (s₁ * l ^ 2))
  refine hmul.trans (le_of_eq ?_)
  field_simp [hs₁.ne', hR.ne', hl.ne', hϱ_pos.ne', hζ.ne', hς.ne']

/-! ### Section 5.2: 2D wide-window texture operator `T_ω`, contraction, boundary law, and locality -/

section WideTextureOperator

variable {L : ℕ} [NeZero L]

/-- Wide-window smoothed Bloch direction `N_ω(x) ∈ ℝ³` (`BlochDir = EuclideanSpace ℝ (Fin 3)`)
computed from a sitewise spinor field `χ : Sites .d2 L → Spinor` using `wideWeight E b'`. -/
def wideBlochDir (E : Region .d2 L) (b' : Sites .d2 L → ℝ)
    (χ : Sites .d2 L → Spinor) (x : Sites .d2 L) : BlochDir :=
  WithLp.toLp 2 (wideBloch E b' (fun z a => blochDir (χ z) a) x)

/-- **Section 5.2 2D wide-window operator `T_ω`**:
`(wideTextureT ϑ E ς kc b' χ ξ g)(x) = ϑ(‖N_ω(x)‖) ⟨ξ̄_ω(x), (𝒮 (χ̄ ⊗ g))(x)⟩`,
combining the periodic 2D Whitney averaging kernel `whitneyKernel .d2 L ς kc E` on amplitudes
with the independent wide-window Bloch direction `wideBlochDir E b' χ` via
`WeakExchange.directionT`. -/
def wideTextureT {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (ϑ : ℝ → ℝ) (E : Region .d2 L) (ς : ℝ) (kc : ℕ)
    (b' : Sites .d2 L → ℝ) (χ ξ : Sites .d2 L → Spinor)
    (g : Sites .d2 L → H) (x : Sites .d2 L) : H :=
  WeakExchange.directionT ϑ E (Whitney.whitneyKernel .d2 L ς kc E)
    (wideBlochDir E b' χ) χ ξ g x

/-- **`T_ω` is a contraction on `ℓ²(E; H)`**:
`∑_{x ∈ E} ‖(T_ω g)(x)‖² ≤ ∑_{x ∈ E} ‖g(x)‖²`. -/
theorem wideTextureT_contraction {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {ϑ : ℝ → ℝ} {K : ℝ} (hϑ : IsTextureCutoff ϑ K)
    {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (E : Region .d2 L) (b' : Sites .d2 L → ℝ) (χ ξ : Sites .d2 L → Spinor)
    (hχ : ∀ x ∈ E, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1)
    (hξ : ∀ x ∈ E, ∑ i : Fin 2, ‖ξ x i‖ ^ 2 = 1)
    (hd : ∀ x ∈ E, 1 / 2 < ‖wideBlochDir E b' χ x‖ →
      blochDir (ξ x) = ‖wideBlochDir E b' χ x‖⁻¹ • wideBlochDir E b' χ x)
    (g : Sites .d2 L → H) :
    ∑ x ∈ E, ‖wideTextureT ϑ E ς kc b' χ ξ g x‖ ^ 2 ≤ ∑ x ∈ E, ‖g x‖ ^ 2 :=
  WeakExchange.direction_contraction hϑ (whitney_markov hL ς E).toIsAveragingKernel
    (wideBlochDir E b' χ) χ ξ hχ hξ hd g

/-- **Equation `(5.1)`, the boundary multiplier (`T_ω g(x) = ϑ(‖N_ω(x)‖) ⟨χ_ω(x), ξ_ω(x)⟩ g(x)`)**
at every boundary site `x ∈ E` where the Whitney kernel reduces to the identity (`r(x) < ς⁻¹`). -/
theorem wideTextureT_boundary {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (ϑ : ℝ → ℝ) (E : Region .d2 L) (ς : ℝ) (kc : ℕ)
    (b' : Sites .d2 L → ℝ) (χ ξ : Sites .d2 L → Spinor)
    (g : Sites .d2 L → H) {x : Sites .d2 L}
    (hid : IsIdentityAt E (Whitney.whitneyKernel .d2 L ς kc E) x) :
    wideTextureT ϑ E ς kc b' χ ξ g x =
      (ϑ ‖wideBlochDir E b' χ x‖ : ℂ) • (HubbardDoping.Spin.ip (χ x) (ξ x) • g x) :=
  WeakExchange.direction_boundary ϑ (wideBlochDir E b' χ) χ ξ g hid

/-- **Operator locality `‖1_Y T_ω g‖² ≤ ‖1_{Y^+} g‖²` (Section 5.2)**:
for any `Y ⊆ E` and any `Y⁺ ⊆ E` containing every `y ∈ E` within Whitney range `b(x)` of any
`x ∈ Y`, restricting `g` to `Y⁺` preserves `(T_ω g)(x)` on `Y` and yields
`∑_{x ∈ Y} ‖(T_ω g)(x)‖² ≤ ∑_{x ∈ Y⁺} ‖g(x)‖²`. -/
theorem wideTextureT_locality {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {ϑ : ℝ → ℝ} {K : ℝ} (hϑ : IsTextureCutoff ϑ K)
    {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (E : Region .d2 L) (hI : Eᶜ.Nonempty) (b' : Sites .d2 L → ℝ)
    (χ ξ : Sites .d2 L → Spinor)
    (hχ : ∀ x ∈ E, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1)
    (hξ : ∀ x ∈ E, ∑ i : Fin 2, ‖ξ x i‖ ^ 2 = 1)
    (hd : ∀ x ∈ E, 1 / 2 < ‖wideBlochDir E b' χ x‖ →
      blochDir (ξ x) = ‖wideBlochDir E b' χ x‖⁻¹ • wideBlochDir E b' χ x)
    {Y Y_plus : Region .d2 L} (hYE : Y ⊆ E) (hYpE : Y_plus ⊆ E)
    (hrange : ∀ x ∈ Y, ∀ y ∈ E,
      (torusMaxDist x y : ℝ) < Whitney.whitneyScale ς kc Eᶜ x → y ∈ Y_plus)
    (g : Sites .d2 L → H) :
    ∑ x ∈ Y, ‖wideTextureT ϑ E ς kc b' χ ξ g x‖ ^ 2 ≤ ∑ x ∈ Y_plus, ‖g x‖ ^ 2 := by
  let g_res : Sites .d2 L → H := fun y => if y ∈ Y_plus then g y else 0
  have hagree : ∀ x ∈ Y,
      wideTextureT ϑ E ς kc b' χ ξ g x = wideTextureT ϑ E ς kc b' χ ξ g_res x := by
    intro x hx
    unfold wideTextureT WeakExchange.directionT
    congr 2
    rw [whitney_application, whitney_application]
    refine Whitney.whitneyS_congr_local hL hI fun y hy hlt => ?_
    have hyp : y ∈ Y_plus := hrange x hx y hy hlt
    simp [embedConjSpinor, g_res, hyp]
  calc
    ∑ x ∈ Y, ‖wideTextureT ϑ E ς kc b' χ ξ g x‖ ^ 2
      = ∑ x ∈ Y, ‖wideTextureT ϑ E ς kc b' χ ξ g_res x‖ ^ 2 :=
          Finset.sum_congr rfl fun x hx => by rw [hagree x hx]
    _ ≤ ∑ x ∈ E, ‖wideTextureT ϑ E ς kc b' χ ξ g_res x‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hYE fun _ _ _ => sq_nonneg _
    _ ≤ ∑ x ∈ E, ‖g_res x‖ ^ 2 :=
          wideTextureT_contraction hϑ hL E b' χ ξ hχ hξ hd g_res
    _ = ∑ x ∈ Y_plus, ‖g x‖ ^ 2 := by
          have hite : ∀ x : Sites .d2 L, ‖g_res x‖ ^ 2 = if x ∈ Y_plus then ‖g x‖ ^ 2 else 0 :=
            fun x => by by_cases hx : x ∈ Y_plus <;> simp [g_res, hx]
          simp_rw [hite, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hYpE]

/-- Explicit `thicken`-neighborhood specialization of `wideTextureT_locality`:
since `whitneyScale ς kc Eᶜ x ≤ 2 ^ kc`, `Y⁺ = E ∩ thicken .d2 (2 ^ kc) Y` always satisfies
`∑_{x ∈ Y} ‖(T_ω g)(x)‖² ≤ ∑_{x ∈ E ∩ thicken .d2 (2 ^ kc) Y} ‖g(x)‖²`. -/
theorem wideTextureT_locality_thicken {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {ϑ : ℝ → ℝ} {K : ℝ} (hϑ : IsTextureCutoff ϑ K)
    {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (E : Region .d2 L) (hI : Eᶜ.Nonempty) (b' : Sites .d2 L → ℝ)
    (χ ξ : Sites .d2 L → Spinor)
    (hχ : ∀ x ∈ E, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1)
    (hξ : ∀ x ∈ E, ∑ i : Fin 2, ‖ξ x i‖ ^ 2 = 1)
    (hd : ∀ x ∈ E, 1 / 2 < ‖wideBlochDir E b' χ x‖ →
      blochDir (ξ x) = ‖wideBlochDir E b' χ x‖⁻¹ • wideBlochDir E b' χ x)
    {Y : Region .d2 L} (hYE : Y ⊆ E) (g : Sites .d2 L → H) :
    ∑ x ∈ Y, ‖wideTextureT ϑ E ς kc b' χ ξ g x‖ ^ 2 ≤
      ∑ x ∈ E ∩ thicken .d2 ((2 ^ kc : ℕ) : ℝ) Y, ‖g x‖ ^ 2 := by
  refine wideTextureT_locality hϑ hL E hI b' χ ξ hχ hξ hd hYE Finset.inter_subset_left ?_ g
  intro x hx y hy hlt
  refine Finset.mem_inter.mpr ⟨hy, Finset.mem_filter.mpr ⟨Finset.mem_univ y, x, hx, ?_⟩⟩
  rw [Whitney.torusMaxDist_comm]
  exact hlt.le.trans (Whitney.whitneyScale_le_maxScale ς kc Eᶜ x)

end WideTextureOperator

end SquareTJ.SurfaceTexture
