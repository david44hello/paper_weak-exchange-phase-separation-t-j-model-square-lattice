-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SurfaceGeometryProb
import Mathlib

/-!
# One-coordinate jittered periodic intervals and plane snapping on `ZMod L`

For `L / m ∈ [(11/8) l, (3/2) l]`, we divide `ZMod L` by the random ends
`⌊j L / m⌋ + u_j + t` (`j ∈ Fin m`), with independent uniform jitters
`u_j ∈ Fin (l / 4 + 1)` and uniform circle shift `t ∈ ZMod L`.

We prove:
* all `m` intervals have lengths in `[l, 2 l]` and partition `ZMod L`;
* the law of the partition is translation-invariant;
* any given point is an end with exact probability `m / L ≤ 8 / (11 l)`;
* any two distinct points of `ZMod L` are both ends with probability at most `32 / (11 l^2)`;
* snapping a plane set of minimum gap `h` (with `q ≤ 2 h` and `2 l ≤ min h q`) to the next
  end in positive direction preserves cyclic order, represents snapped intervals as unions
  of cells, and satisfies uniform `O(1 / q)` and `O(1 / (q l))` point-hitting bounds.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Geometry

/-! ## Admissible one-coordinate scale parameters -/

/-- Scale condition `1 ≤ l`, `1 ≤ m`, and `L / m ∈ [(11/8) l, (3/2) l]` from Section 8.1. -/
structure ValidCellParams (L m l : ℕ) : Prop where
  l_pos : 1 ≤ l
  m_pos : 1 ≤ m
  lower : 11 * m * l ≤ 8 * L
  upper : 2 * L ≤ 3 * m * l

/-- For every `l ≥ 1` and `L ≥ 17 l`, an integer `m` with `L / m ∈ [(11/8) l, (3/2) l]` exists. -/
lemma exists_validCellParams {L l : ℕ} (hl : 1 ≤ l) (hL : 17 * l ≤ L) :
    ∃ m : ℕ, ValidCellParams L m l := by
  let m := (8 * L) / (11 * l)
  have h11_pos : 0 < 11 * l := by omega
  have hdiv_le : (11 * l) * m ≤ 8 * L := Nat.mul_div_le (8 * L) (11 * l)
  have hmod_lt : (8 * L) % (11 * l) < 11 * l := Nat.mod_lt (8 * L) h11_pos
  have hdiv_eq : (11 * l) * m + (8 * L) % (11 * l) = 8 * L := Nat.div_add_mod (8 * L) (11 * l)
  refine ⟨m, hl, ?_, ?_, ?_⟩
  · have : 11 * l ≤ 8 * L := by omega
    exact (Nat.le_div_iff_mul_le h11_pos).mpr (by omega)
  · nlinarith
  · nlinarith

lemma ValidCellParams.two_le_m {L m l : ℕ} (hp : ValidCellParams L m l) (h2l : 2 * l ≤ L) :
    2 ≤ m := by
  have := hp.l_pos
  have := hp.m_pos
  have := hp.upper
  nlinarith

/-! ## Explicit finite uniform sample space and one-coordinate cells -/

/-- Explicit finite uniform sample space for one coordinate: `m` independent jitters
in `{0, ..., ⌊l / 4⌋}` and a uniform translation on `ZMod L`. -/
abbrev CoordSample (L m l : ℕ) : Type :=
  (Fin m → Fin (l / 4 + 1)) × ZMod L

instance instNonemptyCoordSample (L m l : ℕ) [NeZero L] : Nonempty (CoordSample L m l) :=
  ⟨(fun _ => ⟨0, Nat.succ_pos _⟩, 0)⟩

/-- Unwrapped integer position `⌊j L / m⌋ + u_j` of the `j`-th end before the shift `t`. -/
def rawEnd (L m l : ℕ) (u : Fin m → Fin (l / 4 + 1)) (j : Fin m) : ℕ :=
  (j.val * L) / m + (u j).val

/-- Unwrapped integer position of the cyclic next end after `j`. -/
def nextRawEnd (L m l : ℕ) (u : Fin m → Fin (l / 4 + 1)) (j : Fin m) : ℕ :=
  if h : j.val + 1 < m then
    ((j.val + 1) * L) / m + (u ⟨j.val + 1, h⟩).val
  else
    L + (u ⟨0, j.pos⟩).val

/-- Length of the `j`-th jittered interval. -/
def coordLen (L m l : ℕ) (u : Fin m → Fin (l / 4 + 1)) (j : Fin m) : ℕ :=
  nextRawEnd L m l u j - rawEnd L m l u j

/-- The `j`-th end `⌊j L / m⌋ + u_j + t` on the coordinate circle `ZMod L`. -/
def coordEnd (L m l : ℕ) (ω : CoordSample L m l) (j : Fin m) : ZMod L :=
  (rawEnd L m l ω.1 j : ZMod L) + ω.2

/-- Set of all ends of `ω` on `ZMod L`. -/
def coordEnds (L m l : ℕ) [NeZero L] (ω : CoordSample L m l) : Finset (ZMod L) :=
  Finset.univ.image (coordEnd L m l ω)

/-- The `j`-th random interval cell `[end_j, end_{j+1})` on `ZMod L`. -/
def coordCell (L m l : ℕ) [NeZero L] (ω : CoordSample L m l) (j : Fin m) : Finset (ZMod L) :=
  torusIco (coordEnd L m l ω j) (coordLen L m l ω.1 j)

lemma coordEnds_nonempty {L m l : ℕ} [NeZero L] (hp : ValidCellParams L m l)
    (ω : CoordSample L m l) :
    (coordEnds L m l ω).Nonempty :=
  ⟨coordEnd L m l ω ⟨0, hp.m_pos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-! ## Interval lengths, strict ordering, and partition of `ZMod L` -/

lemma base_diff_ge {L m l : ℕ} (hp : ValidCellParams L m l) (a : ℕ) :
    (a * L) / m + (l + l / 4) ≤ ((a + 1) * L) / m := by
  have h4 : 4 * (l / 4) ≤ l := Nat.mul_div_le l 4
  have hmL : m * (l + l / 4) ≤ L := by nlinarith [hp.lower, h4]
  have hq : m * ((a * L) / m) ≤ a * L := Nat.mul_div_le (a * L) m
  refine (Nat.le_div_iff_mul_le hp.m_pos).mpr ?_
  have : ((a * L) / m + (l + l / 4)) * m = m * ((a * L) / m) + m * (l + l / 4) := by ring
  rw [this]
  nlinarith

lemma base_diff_le {L m l : ℕ} (hp : ValidCellParams L m l) (a : ℕ) :
    ((a + 1) * L) / m ≤ (a * L) / m + (2 * l - l / 4) := by
  have h4 : 4 * (l / 4) ≤ l := Nat.mul_div_le l 4
  have hLm : L ≤ m * (2 * l - l / 4) := by
    have h2 : l / 4 ≤ 2 * l := by omega
    nlinarith [hp.upper, h4, Nat.sub_add_cancel h2]
  have hdiv : m * ((a * L) / m) + (a * L) % m = a * L := Nat.div_add_mod (a * L) m
  have hmod : (a * L) % m < m := Nat.mod_lt (a * L) hp.m_pos
  have hlt : (a + 1) * L < m * ((a * L) / m + (2 * l - l / 4) + 1) := by
    have : m * ((a * L) / m + (2 * l - l / 4) + 1) =
        m * ((a * L) / m) + m + m * (2 * l - l / 4) := by ring
    rw [this]
    nlinarith
  have := Nat.div_lt_of_lt_mul hlt
  omega

lemma base_step_mul {L m l : ℕ} (hp : ValidCellParams L m l) (a k : ℕ) :
    (a * L) / m + k * (l + l / 4) ≤ ((a + k) * L) / m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := base_diff_ge hp (a + k)
    have heq : a + (k + 1) = a + k + 1 := by omega
    rw [heq]
    have : (k + 1) * (l + l / 4) = k * (l + l / 4) + (l + l / 4) := by ring
    rw [this]
    omega

/-- Every jittered interval has length between `l` and `2 l`. -/
lemma coordLen_bounds {L m l : ℕ} (hp : ValidCellParams L m l)
    (u : Fin m → Fin (l / 4 + 1)) (j : Fin m) :
    l ≤ coordLen L m l u j ∧ coordLen L m l u j ≤ 2 * l := by
  have hge := base_diff_ge hp j.val
  have hle := base_diff_le hp j.val
  have huj : (u j).val ≤ l / 4 := Nat.lt_succ_iff.mp (u j).isLt
  have h4 : 4 * (l / 4) ≤ l := Nat.mul_div_le l 4
  unfold coordLen nextRawEnd rawEnd
  split_ifs with h
  · have hun : (u ⟨j.val + 1, h⟩).val ≤ l / 4 := Nat.lt_succ_iff.mp (u ⟨j.val + 1, h⟩).isLt
    omega
  · have hjm : j.val + 1 = m := by omega
    have hmL : ((j.val + 1) * L) / m = L := by
      rw [hjm]
      exact Nat.mul_div_right L hp.m_pos
    have hun : (u ⟨0, j.pos⟩).val ≤ l / 4 := Nat.lt_succ_iff.mp (u ⟨0, j.pos⟩).isLt
    omega

lemma rawEnd_lt_nextRawEnd {L m l : ℕ} (hp : ValidCellParams L m l)
    (u : Fin m → Fin (l / 4 + 1)) (j : Fin m) :
    rawEnd L m l u j < nextRawEnd L m l u j := by
  have hb := (coordLen_bounds hp u j).1
  have hl := hp.l_pos
  unfold coordLen at hb
  omega

lemma rawEnd_step_bounds {L m l : ℕ} (hp : ValidCellParams L m l)
    (u : Fin m → Fin (l / 4 + 1)) {j₁ j₂ : Fin m} (hlt : j₁.val < j₂.val) :
    rawEnd L m l u j₁ + l ≤ rawEnd L m l u j₂ ∧
      rawEnd L m l u j₂ + l ≤ rawEnd L m l u j₁ + L := by
  have hu₁ : (u j₁).val ≤ l / 4 := Nat.lt_succ_iff.mp (u j₁).isLt
  have hu₂ : (u j₂).val ≤ l / 4 := Nat.lt_succ_iff.mp (u j₂).isLt
  have hk₁ : 1 ≤ j₂.val - j₁.val := by omega
  have hs₁ := base_step_mul hp j₁.val (j₂.val - j₁.val)
  have he₁ : j₁.val + (j₂.val - j₁.val) = j₂.val := by omega
  rw [he₁] at hs₁
  have hl1 : 1 * (l + l / 4) ≤ (j₂.val - j₁.val) * (l + l / 4) :=
    Nat.mul_le_mul_right _ hk₁
  have hk₂ : 1 ≤ j₁.val + m - j₂.val := by omega
  have hs₂ := base_step_mul hp j₂.val (j₁.val + m - j₂.val)
  have he₂ : j₂.val + (j₁.val + m - j₂.val) = j₁.val + m := by omega
  rw [he₂] at hs₂
  have hdiv_add : ((j₁.val + m) * L) / m = (j₁.val * L) / m + L := by
    have : (j₁.val + m) * L = j₁.val * L + L * m := by ring
    rw [this, Nat.add_mul_div_right _ _ hp.m_pos]
  rw [hdiv_add] at hs₂
  have hl2 : 1 * (l + l / 4) ≤ (j₁.val + m - j₂.val) * (l + l / 4) :=
    Nat.mul_le_mul_right _ hk₂
  unfold rawEnd
  omega

lemma coordEnd_injective {L m l : ℕ} [NeZero L] (hp : ValidCellParams L m l)
    (ω : CoordSample L m l) :
    Function.Injective (coordEnd L m l ω) := by
  intro j₁ j₂ heq
  unfold coordEnd at heq
  rcases lt_trichotomy j₁.val j₂.val with hlt | hval | hgt
  · exfalso
    have hb := rawEnd_step_bounds hp ω.1 hlt
    have hl := hp.l_pos
    let d := rawEnd L m l ω.1 j₂ - rawEnd L m l ω.1 j₁
    have hd_pos : 0 < d := by dsimp [d]; omega
    have hd_lt : d < L := by dsimp [d]; omega
    have hcast : ((rawEnd L m l ω.1 j₂ : ℕ) : ZMod L) = ((rawEnd L m l ω.1 j₁ : ℕ) : ZMod L) :=
      add_right_cancel heq.symm
    have hd_eq : rawEnd L m l ω.1 j₂ = rawEnd L m l ω.1 j₁ + d := by dsimp [d]; omega
    have hz : (d : ZMod L) = 0 := by
      have h1 : ((rawEnd L m l ω.1 j₁ + d : ℕ) : ZMod L) = ((rawEnd L m l ω.1 j₁ : ℕ) : ZMod L) := by
        rw [← hd_eq]; exact hcast
      rw [Nat.cast_add] at h1
      exact add_left_cancel (h1.trans (add_zero _).symm)
    have hval0 : (d : ZMod L).val = 0 := by simp [hz]
    rw [ZMod.val_natCast_of_lt hd_lt] at hval0
    omega
  · exact Fin.ext hval
  · exfalso
    have hb := rawEnd_step_bounds hp ω.1 hgt
    have hl := hp.l_pos
    let d := rawEnd L m l ω.1 j₁ - rawEnd L m l ω.1 j₂
    have hd_pos : 0 < d := by dsimp [d]; omega
    have hd_lt : d < L := by dsimp [d]; omega
    have hcast : ((rawEnd L m l ω.1 j₁ : ℕ) : ZMod L) = ((rawEnd L m l ω.1 j₂ : ℕ) : ZMod L) :=
      add_right_cancel heq
    have hd_eq : rawEnd L m l ω.1 j₁ = rawEnd L m l ω.1 j₂ + d := by dsimp [d]; omega
    have hz : (d : ZMod L) = 0 := by
      have h1 : ((rawEnd L m l ω.1 j₂ + d : ℕ) : ZMod L) = ((rawEnd L m l ω.1 j₂ : ℕ) : ZMod L) := by
        rw [← hd_eq]; exact hcast
      rw [Nat.cast_add] at h1
      exact add_left_cancel (h1.trans (add_zero _).symm)
    have hval0 : (d : ZMod L).val = 0 := by simp [hz]
    rw [ZMod.val_natCast_of_lt hd_lt] at hval0
    omega

lemma card_coordEnds {L m l : ℕ} [NeZero L] (hp : ValidCellParams L m l)
    (ω : CoordSample L m l) :
    (coordEnds L m l ω).card = m := by
  unfold coordEnds
  rw [Finset.card_image_of_injective _ (coordEnd_injective hp ω), Finset.card_univ,
      Fintype.card_fin]

lemma coordEnd_sub_val {L m l : ℕ} [NeZero L] (hp : ValidCellParams L m l)
    (ω : CoordSample L m l) {j k : Fin m} (hne : k ≠ j) :
    (coordEnd L m l ω k - coordEnd L m l ω j).val =
      if j.val < k.val then rawEnd L m l ω.1 k - rawEnd L m l ω.1 j
      else L + rawEnd L m l ω.1 k - rawEnd L m l ω.1 j := by
  have hl := hp.l_pos
  have hsub : coordEnd L m l ω k - coordEnd L m l ω j =
      (rawEnd L m l ω.1 k : ZMod L) - (rawEnd L m l ω.1 j : ZMod L) := by
    unfold coordEnd; abel
  rw [hsub]
  split_ifs with hlt
  · have hb := rawEnd_step_bounds hp ω.1 hlt
    let d := rawEnd L m l ω.1 k - rawEnd L m l ω.1 j
    have hd_lt : d < L := by dsimp [d]; omega
    have heq : rawEnd L m l ω.1 k = rawEnd L m l ω.1 j + d := by dsimp [d]; omega
    have hz : (rawEnd L m l ω.1 k : ZMod L) - (rawEnd L m l ω.1 j : ZMod L) = (d : ZMod L) := by
      rw [heq, Nat.cast_add, add_sub_cancel_left]
    rw [hz, ZMod.val_natCast_of_lt hd_lt]
  · have hgt : k.val < j.val := by
      rcases lt_trichotomy j.val k.val with h1 | h2 | h3
      · exact (hlt h1).elim
      · exact (hne (Fin.ext h2).symm).elim
      · exact h3
    have hb := rawEnd_step_bounds hp ω.1 hgt
    let d := L + rawEnd L m l ω.1 k - rawEnd L m l ω.1 j
    have hd_lt : d < L := by dsimp [d]; omega
    have heq : L + rawEnd L m l ω.1 k = rawEnd L m l ω.1 j + d := by dsimp [d]; omega
    have hz : (rawEnd L m l ω.1 k : ZMod L) - (rawEnd L m l ω.1 j : ZMod L) = (d : ZMod L) := by
      have hcast : ((L + rawEnd L m l ω.1 k : ℕ) : ZMod L) =
          ((rawEnd L m l ω.1 j + d : ℕ) : ZMod L) := congrArg Nat.cast heq
      simp only [Nat.cast_add, CharP.cast_eq_zero, zero_add] at hcast
      rw [hcast, add_sub_cancel_left]
    rw [hz, ZMod.val_natCast_of_lt hd_lt]

lemma planeGap_coordEnds {L m l : ℕ} [NeZero L] (hp : ValidCellParams L m l)
    (ω : CoordSample L m l) (j : Fin m) :
    planeGap (coordEnds L m l ω) (coordEnds_nonempty hp ω) (coordEnd L m l ω j) =
      coordLen L m l ω.1 j := by
  have hinj := coordEnd_injective hp ω
  let img := (coordEnds L m l ω).image fun q =>
    if q = coordEnd L m l ω j then L else (q - coordEnd L m l ω j).val
  have himg : img.Nonempty := (coordEnds_nonempty hp ω).image _
  by_cases hm1 : m = 1
  · have hj0 : j.val = 0 := by omega
    have hlen : coordLen L m l ω.1 j = L := by
      unfold coordLen nextRawEnd rawEnd
      have hjeq : (⟨0, j.pos⟩ : Fin m) = j := Fin.ext hj0.symm
      simp [hj0, hm1, hjeq]
    rw [hlen]
    apply le_antisymm (planeGap_le_L _ _ _)
    obtain ⟨q, hq, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem img himg)
    change (if q = coordEnd L m l ω j then L else (q - coordEnd L m l ω j).val) =
      planeGap (coordEnds L m l ω) (coordEnds_nonempty hp ω) (coordEnd L m l ω j) at hmin
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hq
    have hkj : k = j := Fin.ext (by omega)
    simp [hkj] at hmin
    omega
  · have hm2 : 2 ≤ m := by have := hp.m_pos; omega
    have hraw_mono : ∀ a b : Fin m, a.val ≤ b.val → rawEnd L m l ω.1 a ≤ rawEnd L m l ω.1 b := by
      intro a b hab
      rcases hab.eq_or_lt with heq | hlt
      · rw [Fin.ext heq]
      · have := (rawEnd_step_bounds hp ω.1 hlt).1; omega
    let jNext : Fin m :=
      if h : j.val + 1 < m then ⟨j.val + 1, h⟩ else ⟨0, j.pos⟩
    have hjNext_ne : jNext ≠ j := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only [jNext] at hval
      split_ifs at hval with h <;> simp only at hval <;> omega
    have hjNext_val : (coordEnd L m l ω jNext - coordEnd L m l ω j).val =
        coordLen L m l ω.1 j := by
      rw [coordEnd_sub_val hp ω hjNext_ne]
      dsimp only [jNext]
      unfold coordLen nextRawEnd
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; simp only at h2; omega
      · exfalso; simp only at h2; omega
      · simp [rawEnd]
    apply le_antisymm
    · rw [← hjNext_val]
      exact planeGap_le_sub (coordEnds_nonempty hp ω)
        (Finset.mem_image_of_mem _ (Finset.mem_univ jNext))
        (fun h => hjNext_ne (hinj h))
    · obtain ⟨q, hq, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem img himg)
      change (if q = coordEnd L m l ω j then L else (q - coordEnd L m l ω j).val) =
        planeGap (coordEnds L m l ω) (coordEnds_nonempty hp ω) (coordEnd L m l ω j) at hmin
      rw [← hmin]
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hq
      by_cases hkj : k = j
      · simp only [hkj, ↓reduceIte]
        rw [← hjNext_val]
        exact (ZMod.val_lt _).le
      · have hne_end : coordEnd L m l ω k ≠ coordEnd L m l ω j := fun h => hkj (hinj h)
        simp only [hne_end, ↓reduceIte]
        rw [coordEnd_sub_val hp ω hkj]
        split_ifs with hlt
        · have hj1 : j.val + 1 < m := by omega
          have hle : rawEnd L m l ω.1 ⟨j.val + 1, hj1⟩ ≤ rawEnd L m l ω.1 k :=
            hraw_mono ⟨j.val + 1, hj1⟩ k (by dsimp; omega)
          have hcl : coordLen L m l ω.1 j =
              rawEnd L m l ω.1 ⟨j.val + 1, hj1⟩ - rawEnd L m l ω.1 j := by
            unfold coordLen nextRawEnd rawEnd
            simp [hj1]
          rw [hcl]
          omega
        · have h0le : rawEnd L m l ω.1 ⟨0, j.pos⟩ ≤ rawEnd L m l ω.1 k :=
            hraw_mono ⟨0, j.pos⟩ k (Nat.zero_le _)
          unfold coordLen nextRawEnd
          split_ifs with hj1
          · change ((j.val + 1) * L) / m + (ω.1 ⟨j.val + 1, hj1⟩).val - rawEnd L m l ω.1 j ≤ _
            have hrew : ((j.val + 1) * L) / m + (ω.1 ⟨j.val + 1, hj1⟩).val =
                rawEnd L m l ω.1 ⟨j.val + 1, hj1⟩ := rfl
            rw [hrew]
            have hb := (rawEnd_step_bounds hp ω.1
              (show (⟨0, j.pos⟩ : Fin m).val < (⟨j.val + 1, hj1⟩ : Fin m).val by dsimp; omega)).2
            omega
          · have hrew0 : (ω.1 ⟨0, j.pos⟩).val = rawEnd L m l ω.1 ⟨0, j.pos⟩ := by
              simp [rawEnd]
            rw [hrew0]
            omega

lemma coordCell_eq_planeInterval {L m l : ℕ} [NeZero L] (hp : ValidCellParams L m l)
    (ω : CoordSample L m l) (j : Fin m) :
    coordCell L m l ω j =
      planeInterval (coordEnds L m l ω) (coordEnds_nonempty hp ω) (coordEnd L m l ω j) := by
  rw [coordCell, planeInterval, planeGap_coordEnds hp ω j]

lemma sum_coordLen {L m l : ℕ} [NeZero L] (hp : ValidCellParams L m l)
    (u : Fin m → Fin (l / 4 + 1)) :
    ∑ j : Fin m, coordLen L m l u j = L := by
  let ω : CoordSample L m l := (u, 0)
  have h1 : ∑ j : Fin m, coordLen L m l u j =
      ∑ e ∈ coordEnds L m l ω, planeGap (coordEnds L m l ω) (coordEnds_nonempty hp ω) e := by
    unfold coordEnds
    rw [Finset.sum_image fun j _ k _ h => coordEnd_injective hp ω h]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (planeGap_coordEnds hp ω j).symm
  exact h1.trans (sum_planeGap _ _)

lemma card_coordCell {L m l : ℕ} [NeZero L] (hp : ValidCellParams L m l)
    (ω : CoordSample L m l) (j : Fin m) :
    (coordCell L m l ω j).card = coordLen L m l ω.1 j := by
  rw [coordCell_eq_planeInterval hp ω j, planeInterval, planeGap_coordEnds hp ω j]
  refine card_torusIco _ ?_
  rw [← planeGap_coordEnds hp ω j]
  exact planeGap_le_L _ _ _

lemma card_coordCell_bounds {L m l : ℕ} [NeZero L] (hp : ValidCellParams L m l)
    (ω : CoordSample L m l) (j : Fin m) :
    l ≤ (coordCell L m l ω j).card ∧ (coordCell L m l ω j).card ≤ 2 * l := by
  rw [card_coordCell hp ω j]
  exact coordLen_bounds hp ω.1 j

lemma coordCell_pairwiseDisjoint {L m l : ℕ} [NeZero L] (hp : ValidCellParams L m l)
    (ω : CoordSample L m l) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m))) (coordCell L m l ω) := by
  intro j₁ _ j₂ _ hne
  change Disjoint (coordCell L m l ω j₁) (coordCell L m l ω j₂)
  rw [coordCell_eq_planeInterval hp ω j₁, coordCell_eq_planeInterval hp ω j₂]
  exact planeInterval_pairwiseDisjoint (coordEnds L m l ω) (coordEnds_nonempty hp ω)
    (Finset.mem_image_of_mem _ (Finset.mem_univ j₁))
    (Finset.mem_image_of_mem _ (Finset.mem_univ j₂))
    (fun h => hne (coordEnd_injective hp ω h))

lemma biUnion_coordCell {L m l : ℕ} [NeZero L] (hp : ValidCellParams L m l)
    (ω : CoordSample L m l) :
    Finset.univ.biUnion (coordCell L m l ω) = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  have hcov := biUnion_planeInterval (coordEnds L m l ω) (coordEnds_nonempty hp ω)
  have hx : x ∈ (coordEnds L m l ω).biUnion
      (planeInterval (coordEnds L m l ω) (coordEnds_nonempty hp ω)) := by
    rw [hcov]; exact Finset.mem_univ x
  obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
  refine ⟨j, ?_⟩
  rwa [coordCell_eq_planeInterval hp ω j]

/-- Characterization of 1D wall steps: when `2 * l ≤ L`, `x` and `x + 1` lie in different
cells of `ω` if and only if `x + 1 ∈ coordEnds L m l ω`. -/
lemma not_same_coordCell_iff_mem_coordEnds {L m l : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (h2l : 2 * l ≤ L)
    (ω : CoordSample L m l) (x : ZMod L) :
    (¬∃ j : Fin m, x ∈ coordCell L m l ω j ∧ x + 1 ∈ coordCell L m l ω j) ↔
      x + 1 ∈ coordEnds L m l ω := by
  have hm2 : 2 ≤ m := hp.two_le_m h2l
  have hx_mem : x ∈ Finset.univ.biUnion (coordCell L m l ω) := by
    rw [biUnion_coordCell hp ω]; exact Finset.mem_univ x
  have hx1_mem : x + 1 ∈ Finset.univ.biUnion (coordCell L m l ω) := by
    rw [biUnion_coordCell hp ω]; exact Finset.mem_univ (x + 1)
  obtain ⟨j₁, _, hxj₁⟩ := Finset.mem_biUnion.mp hx_mem
  obtain ⟨j₂, _, hx1j₂⟩ := Finset.mem_biUnion.mp hx1_mem
  constructor
  · intro hnot
    have hne : j₁ ≠ j₂ := fun he => hnot ⟨j₁, hxj₁, he ▸ hx1j₂⟩
    rw [coordCell_eq_planeInterval hp ω j₁] at hxj₁
    rw [coordCell_eq_planeInterval hp ω j₂] at hx1j₂
    exact mem_planes_of_step (coordEnds_nonempty hp ω)
      (Finset.mem_image_of_mem _ (Finset.mem_univ j₁))
      (Finset.mem_image_of_mem _ (Finset.mem_univ j₂))
      (fun h => hne (coordEnd_injective hp ω h)) hxj₁ hx1j₂
  · rintro hx1_end ⟨j, hxj, hx1j⟩
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hx1_end
    have hxk : x + 1 ∈ coordCell L m l ω k := by
      rw [← hk]
      exact self_mem_torusIco _ (hp.l_pos.trans (coordLen_bounds hp ω.1 k).1)
    have hjk : j = k := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (coordCell_pairwiseDisjoint hp ω (Finset.mem_univ j) (Finset.mem_univ k) hne)
        hx1j hxk
    subst hjk
    have hlen_lt : coordLen L m l ω.1 j < L := by
      let j' : Fin m := if j.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hj'ne : j' ≠ j := by
        intro he
        have hval := congrArg Fin.val he
        dsimp only [j'] at hval
        split_ifs at hval <;> simp only at hval <;> omega
      have hpair : coordLen L m l ω.1 j + coordLen L m l ω.1 j' ≤ L := by
        have hsub : ({j, j'} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
        calc
          coordLen L m l ω.1 j + coordLen L m l ω.1 j' =
              ∑ i ∈ ({j, j'} : Finset (Fin m)), coordLen L m l ω.1 i := by
            rw [Finset.sum_pair hj'ne.symm]
          _ ≤ ∑ i : Fin m, coordLen L m l ω.1 i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
          _ = L := sum_coordLen hp ω.1
      have hpos' : 1 ≤ coordLen L m l ω.1 j' := hp.l_pos.trans (coordLen_bounds hp ω.1 j').1
      omega
    rw [coordCell, mem_torusIco, hk] at hxj
    have hsub : x - (x + 1) = (-1 : ZMod L) := by abel
    rw [hsub] at hxj
    have hL2 : 2 ≤ L := by have := hp.l_pos; omega
    have _ : Fact (1 < L) := ⟨by omega⟩
    have hne1 : (-1 : ZMod L) = -(1 : ZMod L) := rfl
    have h1_ne : (1 : ZMod L) ≠ 0 := one_ne_zero
    let _ : NeZero (1 : ZMod L) := ⟨h1_ne⟩
    rw [ZMod.val_neg_of_ne_zero, ZMod.val_one] at hxj
    omega

/-! ## Translation invariance of the one-coordinate law -/

/-- Shifting the circle coordinate `ω.2` by `s : ZMod L`. -/
def shiftCoordSample {L m l : ℕ} (s : ZMod L) : CoordSample L m l ≃ CoordSample L m l where
  toFun ω := (ω.1, ω.2 + s)
  invFun ω := (ω.1, ω.2 - s)
  left_inv ω := by ext <;> simp
  right_inv ω := by ext <;> simp

lemma coordEnd_shiftCoordSample {L m l : ℕ} (s : ZMod L) (ω : CoordSample L m l) (j : Fin m) :
    coordEnd L m l (shiftCoordSample s ω) j = coordEnd L m l ω j + s := by
  unfold coordEnd shiftCoordSample
  dsimp
  abel

lemma coordEnds_shiftCoordSample {L m l : ℕ} [NeZero L] (s : ZMod L) (ω : CoordSample L m l) :
    coordEnds L m l (shiftCoordSample s ω) = (coordEnds L m l ω).image (· + s) := by
  unfold coordEnds
  rw [Finset.image_image]
  refine Finset.image_congr fun j _ => ?_
  exact coordEnd_shiftCoordSample s ω j

lemma coordCell_shiftCoordSample {L m l : ℕ} [NeZero L] (s : ZMod L)
    (ω : CoordSample L m l) (j : Fin m) :
    coordCell L m l (shiftCoordSample s ω) j = (coordCell L m l ω j).image (· + s) := by
  unfold coordCell
  rw [torusIco_shift, coordEnd_shiftCoordSample]
  rfl

lemma uniformProb_shiftCoordSample {L m l : ℕ} [NeZero L] (s : ZMod L)
    (P : CoordSample L m l → Prop) [DecidablePred P] :
    uniformProb (CoordSample L m l) (fun ω => P (shiftCoordSample s ω)) =
      uniformProb (CoordSample L m l) P := by
  unfold uniformProb
  congr 2
  have heq : (Finset.univ.filter fun ω => P (shiftCoordSample s ω)).image (shiftCoordSample s) =
      Finset.univ.filter P := by
    ext ω
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ω', hP, rfl⟩; exact hP
    · intro hP; exact ⟨(shiftCoordSample s).symm ω, by simpa using hP, by simp⟩
  rw [← heq, Finset.card_image_of_injective _ (shiftCoordSample s).injective]

/-! ## Exact single-end and double-end probability bounds on `ZMod L` -/

/-- A fixed point `a : ZMod L` is an end with exact probability `m / L`. -/
theorem prob_mem_coordEnds_eq {L m l : ℕ} [NeZero L] (hp : ValidCellParams L m l)
    (a : ZMod L) :
    uniformProb (CoordSample L m l) (fun ω => a ∈ coordEnds L m l ω) =
      (m : ℝ) / (L : ℝ) := by
  unfold uniformProb
  have hcount : ((Finset.univ : Finset (CoordSample L m l)).filter
      (fun ω => a ∈ coordEnds L m l ω)).card = (l / 4 + 1) ^ m * m := by
    rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
    have hslice : ∀ u : Fin m → Fin (l / 4 + 1),
        (∑ t : ZMod L, if a ∈ coordEnds L m l (u, t) then 1 else 0) = m := by
      intro u
      rw [← Finset.card_filter]
      have hset : (Finset.univ : Finset (ZMod L)).filter (fun t => a ∈ coordEnds L m l (u, t)) =
          Finset.univ.image (fun j : Fin m => a - (rawEnd L m l u j : ZMod L)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, coordEnds, Finset.mem_image,
          coordEnd]
        constructor
        · rintro ⟨j, hj⟩
          exact ⟨j, by rw [← hj]; abel⟩
        · rintro ⟨j, rfl⟩
          exact ⟨j, by abel⟩
      rw [hset, Finset.card_image_of_injective]
      · simp
      · intro j₁ j₂ h
        have h' : coordEnd L m l (u, 0) j₁ = coordEnd L m l (u, 0) j₂ := by
          unfold coordEnd
          have : (rawEnd L m l u j₁ : ZMod L) = (rawEnd L m l u j₂ : ZMod L) := by
            have := congrArg (fun z => a - z) h
            simpa using this
          simp [this]
        exact coordEnd_injective hp (u, 0) h'
    simp_rw [hslice]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        smul_eq_mul]
  have hcard : Fintype.card (CoordSample L m l) = (l / 4 + 1) ^ m * L := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card]
  rw [hcount, hcard]
  have hK : (((l / 4 : ℕ) : ℝ) + 1) ^ m ≠ 0 := by positivity
  push_cast
  exact mul_div_mul_left (m : ℝ) (L : ℝ) hK

/-- Any given point of `ZMod L` is an end with probability at most `8 / (11 l)`. -/
theorem prob_mem_coordEnds_le {L m l : ℕ} [NeZero L] (hp : ValidCellParams L m l)
    (a : ZMod L) :
    uniformProb (CoordSample L m l) (fun ω => a ∈ coordEnds L m l ω) ≤
      8 / (11 * (l : ℝ)) := by
  rw [prob_mem_coordEnds_eq hp a]
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hl : (0 : ℝ) < 11 * (l : ℝ) := by have := hp.l_pos; positivity
  rw [div_le_div_iff₀ hL hl]
  have hlo : (11 * (m : ℝ) * (l : ℝ)) ≤ 8 * (L : ℝ) := by exact_mod_cast hp.lower
  linarith

private def cycBase (L m : ℕ) (j₁ j₂ : Fin m) : ℕ :=
  if j₁.val < j₂.val then (j₂.val * L) / m - (j₁.val * L) / m
  else L + (j₂.val * L) / m - (j₁.val * L) / m

private def cycStep (m : ℕ) (j₁ j₂ : Fin m) : ℕ :=
  if j₁.val < j₂.val then j₂.val - j₁.val else m + j₂.val - j₁.val

private lemma cycBase_eq_step {L m l : ℕ} (hp : ValidCellParams L m l) (j₁ j₂ : Fin m) :
    cycBase L m j₁ j₂ = ((j₁.val + cycStep m j₁ j₂) * L) / m - (j₁.val * L) / m := by
  unfold cycBase cycStep
  split_ifs with hlt
  · have he : j₁.val + (j₂.val - j₁.val) = j₂.val := by omega
    rw [he]
  · have he : j₁.val + (m + j₂.val - j₁.val) = j₂.val + m := by omega
    rw [he]
    have hdiv : ((j₂.val + m) * L) / m = (j₂.val * L) / m + L := by
      have : (j₂.val + m) * L = j₂.val * L + L * m := by ring
      rw [this, Nat.add_mul_div_right _ _ hp.m_pos]
    have h1 : (j₁.val * L) / m ≤ L := by
      have h := Nat.div_le_div_right (c := m) (Nat.mul_le_mul_right L j₁.isLt.le)
      rwa [Nat.mul_div_right L hp.m_pos] at h
    have h2 : 0 ≤ (j₂.val * L) / m := Nat.zero_le _
    omega

/-- Two distinct points `a ≠ b` of `ZMod L` are both ends with probability at most `32 / (11 l^2)`. -/
theorem prob_pair_mem_coordEnds_le {L m l : ℕ} [NeZero L] (hp : ValidCellParams L m l)
    {a b : ZMod L} (hab : a ≠ b) :
    uniformProb (CoordSample L m l)
      (fun ω => a ∈ coordEnds L m l ω ∧ b ∈ coordEnds L m l ω) ≤
      32 / (11 * (l : ℝ) ^ 2) := by
  let δ := (b - a).val
  let K := l / 4 + 1
  let cand (j₁ : Fin m) : Finset (Fin m) :=
    (Finset.univ.erase j₁).filter fun j₂ =>
      cycBase L m j₁ j₂ ≤ δ + l / 4 ∧ δ ≤ cycBase L m j₁ j₂ + l / 4
  have hcand_card : ∀ j₁ : Fin m, (cand j₁).card ≤ 1 := by
    intro j₁
    refine Finset.card_le_one.mpr fun j₂ hj₂ j₂' hj₂' => ?_
    have h2 := Finset.mem_filter.mp hj₂
    have h2' := Finset.mem_filter.mp hj₂'
    have hstep_inj : cycStep m j₁ j₂ = cycStep m j₁ j₂' → j₂ = j₂' := by
      intro hs
      unfold cycStep at hs
      split_ifs at hs with hlt1 hlt2 hlt2
      · exact Fin.ext (by omega)
      · omega
      · omega
      · exact Fin.ext (by omega)
    rcases lt_trichotomy (cycStep m j₁ j₂) (cycStep m j₁ j₂') with hlt | heq | hgt
    · exfalso
      have hs := base_step_mul hp (j₁.val + cycStep m j₁ j₂)
        (cycStep m j₁ j₂' - cycStep m j₁ j₂)
      have he : j₁.val + cycStep m j₁ j₂ + (cycStep m j₁ j₂' - cycStep m j₁ j₂) =
          j₁.val + cycStep m j₁ j₂' := by omega
      rw [he] at hs
      have hk1 : 1 * (l + l / 4) ≤ (cycStep m j₁ j₂' - cycStep m j₁ j₂) * (l + l / 4) :=
        Nat.mul_le_mul_right _ (by omega)
      have hb1 : (j₁.val * L) / m ≤ ((j₁.val + cycStep m j₁ j₂) * L) / m :=
        Nat.div_le_div_right (Nat.mul_le_mul_right L (Nat.le_add_right _ _))
      have hc1 := cycBase_eq_step hp j₁ j₂
      have hc2 := cycBase_eq_step hp j₁ j₂'
      have hl := hp.l_pos
      have h4 : 4 * (l / 4) ≤ l := Nat.mul_div_le l 4
      omega
    · exact hstep_inj heq
    · exfalso
      have hs := base_step_mul hp (j₁.val + cycStep m j₁ j₂')
        (cycStep m j₁ j₂ - cycStep m j₁ j₂')
      have he : j₁.val + cycStep m j₁ j₂' + (cycStep m j₁ j₂ - cycStep m j₁ j₂') =
          j₁.val + cycStep m j₁ j₂ := by omega
      rw [he] at hs
      have hk1 : 1 * (l + l / 4) ≤ (cycStep m j₁ j₂ - cycStep m j₁ j₂') * (l + l / 4) :=
        Nat.mul_le_mul_right _ (by omega)
      have hb1 : (j₁.val * L) / m ≤ ((j₁.val + cycStep m j₁ j₂') * L) / m :=
        Nat.div_le_div_right (Nat.mul_le_mul_right L (Nat.le_add_right _ _))
      have hc1 := cycBase_eq_step hp j₁ j₂
      have hc2 := cycBase_eq_step hp j₁ j₂'
      have hl := hp.l_pos
      have h4 : 4 * (l / 4) ≤ l := Nat.mul_div_le l 4
      omega
  let pairSlice (j₁ j₂ : Fin m) : Finset (CoordSample L m l) :=
    Finset.univ.filter fun ω =>
      coordEnd L m l ω j₁ = a ∧ cycBase L m j₁ j₂ + (ω.1 j₂).val = δ + (ω.1 j₁).val
  have hcover : (Finset.univ.filter fun ω : CoordSample L m l =>
        a ∈ coordEnds L m l ω ∧ b ∈ coordEnds L m l ω) ⊆
      Finset.univ.biUnion (fun j₁ : Fin m => (cand j₁).biUnion (pairSlice j₁)) := by
    intro ω hω
    obtain ⟨_, ha, hb⟩ := Finset.mem_filter.mp hω
    obtain ⟨j₁, _, hj₁⟩ := Finset.mem_image.mp ha
    obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.mp hb
    have hne : j₂ ≠ j₁ := fun he => hab (hj₁.symm.trans (he ▸ hj₂))
    have hval : (coordEnd L m l ω j₂ - coordEnd L m l ω j₁).val = δ := by
      dsimp [δ]; rw [hj₁, hj₂]
    rw [coordEnd_sub_val hp ω hne] at hval
    have hu₁ : (ω.1 j₁).val ≤ l / 4 := Nat.lt_succ_iff.mp (ω.1 j₁).isLt
    have hu₂ : (ω.1 j₂).val ≤ l / 4 := Nat.lt_succ_iff.mp (ω.1 j₂).isLt
    have heq_base : cycBase L m j₁ j₂ + (ω.1 j₂).val = δ + (ω.1 j₁).val := by
      unfold cycBase
      split_ifs at hval ⊢ with hlt
      · have hle_div : (j₁.val * L) / m ≤ (j₂.val * L) / m :=
          Nat.div_le_div_right (Nat.mul_le_mul_right L hlt.le)
        have hle_raw : rawEnd L m l ω.1 j₁ ≤ rawEnd L m l ω.1 j₂ := by
          have := (rawEnd_step_bounds hp ω.1 hlt).1; omega
        unfold rawEnd at hval hle_raw
        omega
      · have hgt : j₂.val < j₁.val := by
          rcases lt_trichotomy j₁.val j₂.val with h1 | h2 | h3
          · exact (hlt h1).elim
          · exact (hne (Fin.ext h2).symm).elim
          · exact h3
        have h1 : (j₁.val * L) / m ≤ L := by
          have h := Nat.div_le_div_right (c := m) (Nat.mul_le_mul_right L j₁.isLt.le)
          rwa [Nat.mul_div_right L hp.m_pos] at h
        have h2 : 0 ≤ (j₂.val * L) / m := Nat.zero_le _
        have hle_raw : rawEnd L m l ω.1 j₁ ≤ L + rawEnd L m l ω.1 j₂ := by
          have := (rawEnd_step_bounds hp ω.1 hgt).2; omega
        unfold rawEnd at hval hle_raw
        omega
    refine Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ j₁, Finset.mem_biUnion.mpr ⟨j₂, ?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₂⟩, by omega, by omega⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hj₁, heq_base⟩
  have hslice_card : ∀ j₁ j₂ : Fin m, j₂ ≠ j₁ → (pairSlice j₁ j₂).card ≤ K ^ (m - 1) := by
    intro j₁ j₂ hne
    let proj : CoordSample L m l → ({ j : Fin m // j ≠ j₂ } → Fin K) :=
      fun ω j => ω.1 j.1
    have hinj : Set.InjOn proj (pairSlice j₁ j₂ : Set (CoordSample L m l)) := by
      intro ω hω ω' hω' hproj
      obtain ⟨_, ha₁, hb₁⟩ := Finset.mem_filter.mp hω
      obtain ⟨_, ha₂, hb₂⟩ := Finset.mem_filter.mp hω'
      have hj₁_eq : ω.1 j₁ = ω'.1 j₁ := congrFun hproj ⟨j₁, hne.symm⟩
      have hj₂_val : (ω.1 j₂).val = (ω'.1 j₂).val := by rw [hj₁_eq] at hb₁; omega
      have hu_eq : ω.1 = ω'.1 := by
        funext j
        by_cases hj : j = j₂
        · subst hj; exact Fin.ext hj₂_val
        · exact congrFun hproj ⟨j, hj⟩
      have ht_eq : ω.2 = ω'.2 := by
        unfold coordEnd at ha₁ ha₂
        rw [hu_eq] at ha₁
        exact add_left_cancel (ha₁.trans ha₂.symm)
      exact Prod.ext hu_eq ht_eq
    have hcard_cod : Fintype.card ({ j : Fin m // j ≠ j₂ } → Fin K) = K ^ (m - 1) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      congr 1
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    calc
      (pairSlice j₁ j₂).card = ((pairSlice j₁ j₂).image proj).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card ({ j : Fin m // j ≠ j₂ } → Fin K) := Finset.card_le_univ _
      _ = K ^ (m - 1) := hcard_cod
  have hcount : ((Finset.univ.filter fun ω : CoordSample L m l =>
        a ∈ coordEnds L m l ω ∧ b ∈ coordEnds L m l ω)).card ≤ m * K ^ (m - 1) := by
    refine (Finset.card_le_card hcover).trans ?_
    refine Finset.card_biUnion_le.trans ?_
    calc
      ∑ j₁ : Fin m, ((cand j₁).biUnion (pairSlice j₁)).card
        ≤ ∑ j₁ : Fin m, ∑ j₂ ∈ cand j₁, (pairSlice j₁ j₂).card :=
          Finset.sum_le_sum fun j₁ _ => Finset.card_biUnion_le
      _ ≤ ∑ j₁ : Fin m, ∑ _j₂ ∈ cand j₁, K ^ (m - 1) := by
          refine Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ hj₂ => ?_
          exact hslice_card j₁ j₂ (Finset.mem_erase.mp (Finset.mem_filter.mp hj₂).1).1
      _ ≤ ∑ _j₁ : Fin m, 1 * K ^ (m - 1) := by
          refine Finset.sum_le_sum fun j₁ _ => ?_
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (hcand_card j₁)
      _ = m * K ^ (m - 1) := by simp
  unfold uniformProb
  have hcard : Fintype.card (CoordSample L m l) = K * K ^ (m - 1) * L := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card]
    have hm_eq : m = (m - 1) + 1 := by have := hp.m_pos; omega
    conv_lhs => rw [hm_eq, pow_succ']
  rw [hcard]
  have hdenom_pos : (0 : ℝ) < ((K * K ^ (m - 1) * L : ℕ) : ℝ) := by
    have : 0 < K := Nat.succ_pos _
    have : 0 < L := NeZero.pos L
    positivity
  calc
    (((Finset.univ.filter fun ω : CoordSample L m l =>
        a ∈ coordEnds L m l ω ∧ b ∈ coordEnds L m l ω).card : ℕ) : ℝ) /
        ((K * K ^ (m - 1) * L : ℕ) : ℝ)
      ≤ ((m * K ^ (m - 1) : ℕ) : ℝ) / ((K * K ^ (m - 1) * L : ℕ) : ℝ) := by
        gcongr
    _ = (m : ℝ) / ((K : ℝ) * (L : ℝ)) := by
        have hKm : ((K : ℝ) ^ (m - 1)) ≠ 0 := by
          have : 0 < K := Nat.succ_pos _
          positivity
        push_cast
        have hnum : (m : ℝ) * (K : ℝ) ^ (m - 1) = (K : ℝ) ^ (m - 1) * (m : ℝ) := mul_comm _ _
        have hden : (K : ℝ) * (K : ℝ) ^ (m - 1) * (L : ℝ) =
            (K : ℝ) ^ (m - 1) * ((K : ℝ) * (L : ℝ)) := by ring
        rw [hnum, hden]
        exact mul_div_mul_left (m : ℝ) ((K : ℝ) * (L : ℝ)) hKm
    _ ≤ 32 / (11 * (l : ℝ) ^ 2) := by
        have hKL_pos : (0 : ℝ) < (K : ℝ) * (L : ℝ) := by
          have : 0 < K := Nat.succ_pos _
          have : 0 < L := NeZero.pos L
          positivity
        have hl2_pos : (0 : ℝ) < 11 * (l : ℝ) ^ 2 := by have := hp.l_pos; positivity
        rw [div_le_div_iff₀ hKL_pos hl2_pos]
        have hlo : 11 * (m : ℝ) * (l : ℝ) ≤ 8 * (L : ℝ) := by exact_mod_cast hp.lower
        have hlK_nat : l ≤ 4 * K := by
          dsimp [K]
          have := Nat.div_add_mod l 4
          have := Nat.mod_lt l (by norm_num : 0 < 4)
          omega
        have hlK : (l : ℝ) ≤ 4 * (K : ℝ) := by exact_mod_cast hlK_nat
        have hl_nn : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
        have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
        nlinarith

/-! ## Snapping planes in positive direction and snapped interval decomposition -/

/-- Forward cyclic distance `(e - p).val` from `p` to the next end `e` of `ω` (`0` if `m = 0`). -/
def snapOffset (L m l : ℕ) [NeZero L] (ω : CoordSample L m l) (p : ZMod L) : ℕ :=
  if hm : (coordEnds L m l ω).Nonempty then
    ((coordEnds L m l ω).image fun e => (e - p).val).min' (hm.image _)
  else 0

/-- Snap `p : ZMod L` in the positive direction to the next end of `ω`. -/
def snapNext (L m l : ℕ) [NeZero L] (ω : CoordSample L m l) (p : ZMod L) : ZMod L :=
  p + (snapOffset L m l ω p : ZMod L)

lemma snapOffset_lt_L {L m l : ℕ} [NeZero L] (ω : CoordSample L m l) (p : ZMod L) :
    snapOffset L m l ω p < L := by
  unfold snapOffset
  split_ifs with hm
  · let img := (coordEnds L m l ω).image fun e => (e - p).val
    obtain ⟨e, _, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem img (hm.image _))
    change (e - p).val = img.min' (hm.image _) at hmin
    rw [← hmin]
    exact ZMod.val_lt _
  · exact NeZero.pos L

lemma snapNext_sub_val {L m l : ℕ} [NeZero L] (ω : CoordSample L m l) (p : ZMod L) :
    (snapNext L m l ω p - p).val = snapOffset L m l ω p := by
  unfold snapNext
  rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (snapOffset_lt_L ω p)]

lemma snapNext_mem_coordEnds {L m l : ℕ} [NeZero L] (hp : ValidCellParams L m l)
    (ω : CoordSample L m l) (p : ZMod L) :
    snapNext L m l ω p ∈ coordEnds L m l ω := by
  have hm := coordEnds_nonempty hp ω
  unfold snapNext snapOffset
  simp only [hm, ↓reduceDIte]
  let img := (coordEnds L m l ω).image fun e => (e - p).val
  obtain ⟨e, he, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem img (hm.image _))
  change (e - p).val = img.min' (hm.image _) at hmin
  rw [← hmin, ZMod.natCast_zmod_val, add_sub_cancel]
  exact he

lemma snapOffset_le_of_mem {L m l : ℕ} [NeZero L] (ω : CoordSample L m l)
    {p e : ZMod L} (he : e ∈ coordEnds L m l ω) :
    snapOffset L m l ω p ≤ (e - p).val := by
  have hm : (coordEnds L m l ω).Nonempty := ⟨e, he⟩
  unfold snapOffset
  simp only [hm, ↓reduceDIte]
  exact Finset.min'_le _ ((e - p).val) (Finset.mem_image_of_mem (fun z => (z - p).val) he)

lemma snapNext_of_mem {L m l : ℕ} [NeZero L] (ω : CoordSample L m l)
    {e : ZMod L} (he : e ∈ coordEnds L m l ω) :
    snapNext L m l ω e = e := by
  have hle := snapOffset_le_of_mem ω (p := e) he
  simp only [sub_self, ZMod.val_zero, Nat.le_zero] at hle
  simp [snapNext, hle]

lemma snapOffset_lt_two_l {L m l : ℕ} [NeZero L] (hp : ValidCellParams L m l)
    (ω : CoordSample L m l) (p : ZMod L) :
    snapOffset L m l ω p < 2 * l := by
  have hp_mem : p ∈ Finset.univ.biUnion (coordCell L m l ω) := by
    rw [biUnion_coordCell hp ω]; exact Finset.mem_univ p
  obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp_mem
  let e := coordEnd L m l ω j
  let g := coordLen L m l ω.1 j
  have hg_le : g ≤ 2 * l := (coordLen_bounds hp ω.1 j).2
  have hl_pos : 1 ≤ l := hp.l_pos
  have he_mem : e ∈ coordEnds L m l ω := Finset.mem_image_of_mem _ (Finset.mem_univ j)
  by_cases hpe : p = e
  · have h0 : snapOffset L m l ω p ≤ (e - p).val := snapOffset_le_of_mem ω he_mem
    rw [← hpe, sub_self, ZMod.val_zero] at h0
    omega
  · rw [coordCell, mem_torusIco] at hpj
    change (p - e).val < g at hpj
    have hpe_pos : 0 < (p - e).val := ZMod.val_pos.mpr (sub_ne_zero.mpr hpe)
    have hg_eq : planeGap (coordEnds L m l ω) (coordEnds_nonempty hp ω) e = g :=
      planeGap_coordEnds hp ω j
    let e' := e + (g : ZMod L)
    have he'_mem : e' ∈ coordEnds L m l ω := by
      dsimp [e']
      rw [← hg_eq]
      exact add_planeGap_mem (coordEnds_nonempty hp ω) he_mem
    have hgL : g ≤ L := by rw [← hg_eq]; exact planeGap_le_L _ _ _
    rcases hgL.eq_or_lt with hg_eq_L | hg_lt
    · have : snapOffset L m l ω p < g := by rw [hg_eq_L]; exact snapOffset_lt_L ω p
      omega
    · have he'e : (e' - e).val = g := by
        dsimp [e']
        rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hg_lt]
      have hsub : (e' - p).val = g - (p - e).val := by
        have := zmod_val_sub_rel (a := e) (b := p) (c := e') (by rw [he'e]; exact hpj.le)
        rw [he'e] at this
        exact this
      have hle := snapOffset_le_of_mem ω (p := p) he'_mem
      omega

/-- Snapping preserves distinctness of planes whose cyclic gaps are at least `2 l`. -/
lemma snapNext_injOn {L m l : ℕ} [NeZero L] (hp : ValidCellParams L m l)
    (ω : CoordSample L m l) {S : Finset (ZMod L)} (hS : S.Nonempty)
    (hgap : ∀ p ∈ S, 2 * l ≤ planeGap S hS p) :
    Set.InjOn (snapNext L m l ω) (S : Set (ZMod L)) := by
  intro p₁ hp₁ p₂ hp₂ heq
  by_contra hne
  let e := snapNext L m l ω p₁
  have he₂ : snapNext L m l ω p₂ = e := heq.symm
  have h1 : (e - p₁).val < 2 * l := by
    dsimp [e]; rw [snapNext_sub_val]; exact snapOffset_lt_two_l hp ω p₁
  have h2 : (e - p₂).val < 2 * l := by
    rw [← he₂, snapNext_sub_val]; exact snapOffset_lt_two_l hp ω p₂
  by_cases hle : (e - p₂).val ≤ (e - p₁).val
  · have hsub : (p₂ - p₁).val = (e - p₁).val - (e - p₂).val := by
      have : p₂ - p₁ = (e - p₁) - (e - p₂) := by abel
      rw [this, ZMod.val_sub hle]
    have hg : 2 * l ≤ (p₂ - p₁).val :=
      (hgap p₁ hp₁).trans (planeGap_le_sub hS hp₂ (Ne.symm hne))
    omega
  · have hlt : (e - p₁).val < (e - p₂).val := Nat.lt_of_not_le hle
    have hsub : (p₁ - p₂).val = (e - p₂).val - (e - p₁).val := by
      have : p₁ - p₂ = (e - p₂) - (e - p₁) := by abel
      rw [this, ZMod.val_sub hlt.le]
    have hg : 2 * l ≤ (p₁ - p₂).val :=
      (hgap p₂ hp₂).trans (planeGap_le_sub hS hp₁ hne)
    omega

/-- Exact formula for the cyclic gap of a snapped plane set when all base gaps are `≥ 2 l`. -/
lemma planeGap_snapped {L m l : ℕ} [NeZero L] (hp : ValidCellParams L m l)
    (ω : CoordSample L m l) {S : Finset (ZMod L)} (hS : S.Nonempty)
    (hgap : ∀ p ∈ S, 2 * l ≤ planeGap S hS p) {p : ZMod L} (hpS : p ∈ S) :
    let S' := S.image (snapNext L m l ω)
    let g := planeGap S hS p
    planeGap S' (hS.image _) (snapNext L m l ω p) =
      if g = L then L
      else g + snapOffset L m l ω (p + (g : ZMod L)) - snapOffset L m l ω p := by
  dsimp only
  let S' := S.image (snapNext L m l ω)
  have hS' : S'.Nonempty := hS.image _
  let g := planeGap S hS p
  have hinj := snapNext_injOn hp ω hS hgap
  split_ifs with hgL
  · apply le_antisymm (planeGap_le_L _ _ _)
    let img := S'.image fun q' =>
      if q' = snapNext L m l ω p then L else (q' - snapNext L m l ω p).val
    obtain ⟨q', hq', hmin⟩ := Finset.mem_image.mp (Finset.min'_mem img (hS'.image _))
    change (if q' = snapNext L m l ω p then L else (q' - snapNext L m l ω p).val) =
      planeGap S' hS' (snapNext L m l ω p) at hmin
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hq'
    have hqp : q = p := by
      by_contra hne
      have := planeGap_le_sub hS hq hne
      have := ZMod.val_lt (q - p)
      omega
    simp [hqp] at hmin
    dsimp only [S'] at hmin
    omega
  · have hg_lt : g < L := lt_of_le_of_ne (planeGap_le_L S hS p) hgL
    have hg_ge : 2 * l ≤ g := hgap p hpS
    let q := p + (g : ZMod L)
    have hqS : q ∈ S := add_planeGap_mem hS hpS
    have hqp_val : (q - p).val = g := by
      dsimp [q]; rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hg_lt]
    have hqp_ne : q ≠ p := by
      intro he; rw [he, sub_self, ZMod.val_zero] at hqp_val; have := hp.l_pos; omega
    have hdist_val : ∀ r ∈ S, r ≠ p →
        (snapNext L m l ω r - snapNext L m l ω p).val =
          (r - p).val + snapOffset L m l ω r - snapOffset L m l ω p := by
      intro r hrS hrp
      have hpr_ge : 2 * l ≤ (p - r).val :=
        (hgap r hrS).trans (planeGap_le_sub hS hpS hrp.symm)
      have hrp_pos : 0 < (r - p).val := ZMod.val_pos.mpr (sub_ne_zero.mpr hrp)
      have hrp_ne : r - p ≠ 0 := sub_ne_zero.mpr hrp
      let _ : NeZero (r - p) := ⟨hrp_ne⟩
      have hpr_eq : (p - r).val = L - (r - p).val := by
        have : p - r = -(r - p) := by abel
        rw [this, ZMod.val_neg_of_ne_zero]
      have hδr : snapOffset L m l ω r < 2 * l := snapOffset_lt_two_l hp ω r
      have hδp : snapOffset L m l ω p < 2 * l := snapOffset_lt_two_l hp ω p
      have hr_lt_L : (r - p).val + snapOffset L m l ω r < L := by omega
      have hr'_p : (snapNext L m l ω r - p).val = (r - p).val + snapOffset L m l ω r := by
        have heq : snapNext L m l ω r - p =
            (((r - p).val + snapOffset L m l ω r : ℕ) : ZMod L) := by
          unfold snapNext
          rw [Nat.cast_add, ZMod.natCast_zmod_val]
          abel
        rw [heq, ZMod.val_natCast_of_lt hr_lt_L]
      have hp'_p : (snapNext L m l ω p - p).val = snapOffset L m l ω p := snapNext_sub_val ω p
      have hge_g : g ≤ (r - p).val := planeGap_le_sub hS hrS hrp
      have hle_p : (snapNext L m l ω p - p).val ≤ (snapNext L m l ω r - p).val := by
        rw [hp'_p, hr'_p]; omega
      rw [zmod_val_sub_rel hle_p, hr'_p, hp'_p]
    apply le_antisymm
    · have hq'_mem : snapNext L m l ω q ∈ S' := Finset.mem_image_of_mem _ hqS
      have hq'_ne : snapNext L m l ω q ≠ snapNext L m l ω p :=
        fun h => hqp_ne (hinj hqS hpS h)
      have hle := planeGap_le_sub hS' hq'_mem hq'_ne
      rw [hdist_val q hqS hqp_ne, hqp_val] at hle
      exact hle
    · let img := S'.image fun r' =>
        if r' = snapNext L m l ω p then L else (r' - snapNext L m l ω p).val
      obtain ⟨r', hr', hmin⟩ := Finset.mem_image.mp (Finset.min'_mem img (hS'.image _))
      change (if r' = snapNext L m l ω p then L else (r' - snapNext L m l ω p).val) =
        planeGap S' hS' (snapNext L m l ω p) at hmin
      rw [← hmin]
      obtain ⟨r, hrS, rfl⟩ := Finset.mem_image.mp hr'
      by_cases hrp : r = p
      · simp only [hrp, ↓reduceIte]
        have hq_dist := hdist_val q hqS hqp_ne
        rw [hqp_val] at hq_dist
        rw [← hq_dist]
        exact (ZMod.val_lt _).le
      · have hr'_ne : snapNext L m l ω r ≠ snapNext L m l ω p :=
          fun h => hrp (hinj hrS hpS h)
        simp only [hr'_ne, ↓reduceIte, hdist_val r hrS hrp]
        by_cases hrq : r = q
        · subst hrq; rw [hqp_val]
        · have hge_g : g ≤ (r - p).val := planeGap_le_sub hS hrS hrp
          have hrq_val : (r - q).val = (r - p).val - g := by
            have := zmod_val_sub_rel (a := p) (b := q) (c := r) (by rw [hqp_val]; exact hge_g)
            rwa [hqp_val] at this
          have hrq_ge : 2 * l ≤ (r - q).val :=
            (hgap q hqS).trans (planeGap_le_sub hS hrS hrq)
          have hδq : snapOffset L m l ω q < 2 * l := snapOffset_lt_two_l hp ω q
          have hδp : snapOffset L m l ω p < 2 * l := snapOffset_lt_two_l hp ω p
          dsimp only [q, g] at hδq ⊢
          omega

lemma planeGap_snapped_ge {L m l : ℕ} [NeZero L] (hp : ValidCellParams L m l)
    (ω : CoordSample L m l) {S : Finset (ZMod L)} (hS : S.Nonempty)
    (hgap : ∀ p ∈ S, 2 * l ≤ planeGap S hS p) {p : ZMod L} (hpS : p ∈ S) :
    planeGap S hS p - (2 * l - 1) ≤
      planeGap (S.image (snapNext L m l ω)) (hS.image _) (snapNext L m l ω p) := by
  rw [planeGap_snapped hp ω hS hgap hpS]
  have hδp : snapOffset L m l ω p < 2 * l := snapOffset_lt_two_l hp ω p
  split_ifs with hgL
  · omega
  · omega

/-- Every snapped interval `[snap(p), snap(next(p)))` equals the union of the 1D cells of `ω`
whose left end lies in the unsnapped interval `[p, next(p))`. -/
theorem planeInterval_snapped_eq_biUnion_coordCell {L m l : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (ω : CoordSample L m l)
    {S : Finset (ZMod L)} (hS : S.Nonempty)
    (hgap : ∀ p ∈ S, 2 * l ≤ planeGap S hS p) {p : ZMod L} (hpS : p ∈ S) :
    planeInterval (S.image (snapNext L m l ω)) (hS.image _) (snapNext L m l ω p) =
      (Finset.univ.filter fun j : Fin m => coordEnd L m l ω j ∈ planeInterval S hS p).biUnion
        (coordCell L m l ω) := by
  let S' := S.image (snapNext L m l ω)
  have hS' : S'.Nonempty := hS.image _
  let g := planeGap S hS p
  have hgap' := planeGap_snapped hp ω hS hgap hpS
  change planeGap S' hS' (snapNext L m l ω p) = _ at hgap'
  by_cases hgL : g = L
  · have hlhs : planeInterval S' hS' (snapNext L m l ω p) = Finset.univ := by
      have hgL' : planeGap S hS p = L := hgL
      rw [planeInterval, hgap']
      simp only [hgL', ↓reduceIte]
      exact torusIco_univ _ le_rfl
    have hp_univ : planeInterval S hS p = Finset.univ := by
      rw [planeInterval]; exact torusIco_univ _ hgL.ge
    have hfilt : (Finset.univ.filter fun j : Fin m =>
        coordEnd L m l ω j ∈ (Finset.univ : Finset (ZMod L))) = Finset.univ :=
      Finset.filter_true_of_mem fun _ _ => Finset.mem_univ _
    rw [hlhs, hp_univ, hfilt, biUnion_coordCell hp ω]
  · have hg_lt : g < L := lt_of_le_of_ne (planeGap_le_L S hS p) hgL
    have hg_ge : 2 * l ≤ g := hgap p hpS
    let q := p + (g : ZMod L)
    have hqS : q ∈ S := add_planeGap_mem hS hpS
    have hqp_val : (q - p).val = g := by
      dsimp [q]; rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hg_lt]
    have hqp_ne : q ≠ p := by
      intro he; rw [he, sub_self, ZMod.val_zero] at hqp_val; have := hp.l_pos; omega
    have h2l_rem : 2 * l ≤ L - g := by
      have hpr_ge : 2 * l ≤ (p - q).val :=
        (hgap q hqS).trans (planeGap_le_sub hS hpS hqp_ne.symm)
      let _ : NeZero (q - p) := ⟨sub_ne_zero.mpr hqp_ne⟩
      have hpr_eq : (p - q).val = L - (q - p).val := by
        have : p - q = -(q - p) := by abel
        rw [this, ZMod.val_neg_of_ne_zero]
      omega
    let δ_p := snapOffset L m l ω p
    let δ_q := snapOffset L m l ω q
    have hδp : δ_p < 2 * l := snapOffset_lt_two_l hp ω p
    have hδq : δ_q < 2 * l := snapOffset_lt_two_l hp ω q
    let p' := snapNext L m l ω p
    let q' := snapNext L m l ω q
    have hp'_mem : p' ∈ coordEnds L m l ω := snapNext_mem_coordEnds hp ω p
    have hq'_mem : q' ∈ coordEnds L m l ω := snapNext_mem_coordEnds hp ω q
    have hp'_val : (p' - p).val = δ_p := snapNext_sub_val ω p
    have hq'_val : (q' - p).val = g + δ_q := by
      have heq : q' - p = ((g + δ_q : ℕ) : ZMod L) := by
        dsimp [q', q, δ_q, snapNext]; push_cast; abel
      rw [heq, ZMod.val_natCast_of_lt (by omega)]
    have hmem_lhs : ∀ x : ZMod L,
        x ∈ planeInterval S' hS' p' ↔ δ_p ≤ (x - p).val ∧ (x - p).val < g + δ_q := by
      intro x
      rw [planeInterval, hgap']
      have hgL' : ¬(planeGap S hS p = L) := hgL
      simp only [hgL', ↓reduceIte, mem_torusIco]
      change (x - p').val < g + δ_q - δ_p ↔ _
      by_cases hle : δ_p ≤ (x - p).val
      · have hsub : (x - p').val = (x - p).val - δ_p := by
          have := zmod_val_sub_rel (a := p) (b := p') (c := x) (by rw [hp'_val]; exact hle)
          rwa [hp'_val] at this
        rw [hsub]; omega
      · have hlt : (x - p).val < δ_p := Nat.lt_of_not_le hle
        have hsub : (x - p').val = L + (x - p).val - δ_p := by
          have := zmod_val_sub_rel_gt (a := p) (b := p') (c := x) (by rw [hp'_val]; exact hlt)
          rwa [hp'_val] at this
        rw [hsub]; omega
    ext x
    have hx_cov : x ∈ Finset.univ.biUnion (coordCell L m l ω) := by
      rw [biUnion_coordCell hp ω]; exact Finset.mem_univ x
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx_cov
    let e_j := coordEnd L m l ω j
    let len_j := coordLen L m l ω.1 j
    have hej_mem : e_j ∈ coordEnds L m l ω := Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have hlen_gap : planeGap (coordEnds L m l ω) (coordEnds_nonempty hp ω) e_j = len_j :=
      planeGap_coordEnds hp ω j
    have hxj_val : (x - e_j).val < len_j := by
      rwa [coordCell, mem_torusIco] at hxj
    rw [hmem_lhs x, Finset.mem_biUnion]
    constructor
    · rintro ⟨hlo, hhi⟩
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, hxj⟩
      rw [planeInterval, mem_torusIco]
      change (e_j - p).val < g
      by_contra! hge
      have hejq : (e_j - q).val = (e_j - p).val - g := by
        have := zmod_val_sub_rel (a := p) (b := q) (c := e_j) (by rw [hqp_val]; exact hge)
        rwa [hqp_val] at this
      have hδq_le : δ_q ≤ (e_j - q).val := snapOffset_le_of_mem ω hej_mem
      have h_ej_ge : g + δ_q ≤ (e_j - p).val := by omega
      have hp'_ne_ej : p' ≠ e_j := by
        intro he; rw [he] at hp'_val; omega
      have hp'_ej : (p' - e_j).val = L + δ_p - (e_j - p).val := by
        have := zmod_val_sub_rel_gt (a := p) (b := e_j) (c := p') (by rw [hp'_val]; omega)
        rwa [hp'_val] at this
      have hlen_le : len_j ≤ L + δ_p - (e_j - p).val := by
        rw [← hlen_gap, ← hp'_ej]
        exact planeGap_le_sub (coordEnds_nonempty hp ω) hp'_mem hp'_ne_ej
      have hxp_eq : x - p = (e_j - p) + (x - e_j) := by abel
      have hej_lt_L : (e_j - p).val < L := ZMod.val_lt _
      by_cases hwrap : (e_j - p).val + (x - e_j).val < L
      · rw [hxp_eq, ZMod.val_add_of_lt hwrap] at hhi
        omega
      · have hle_L : L ≤ (e_j - p).val + (x - e_j).val := Nat.le_of_not_lt hwrap
        rw [hxp_eq, ZMod.val_add_of_le hle_L] at hlo
        omega
    · rintro ⟨k, hk, hxk⟩
      have hjk : k = j := by
        by_contra hne
        exact Finset.disjoint_left.mp
          (coordCell_pairwiseDisjoint hp ω (Finset.mem_univ k) (Finset.mem_univ j) hne)
          hxk hxj
      subst hjk
      have hej_lt_g : (e_j - p).val < g := by
        have := (Finset.mem_filter.mp hk).2
        rwa [planeInterval, mem_torusIco] at this
      have hδp_le : δ_p ≤ (e_j - p).val := snapOffset_le_of_mem ω hej_mem
      have hq'_ne_ej : q' ≠ e_j := by
        intro he; rw [he] at hq'_val; omega
      have hq'_ej : (q' - e_j).val = g + δ_q - (e_j - p).val := by
        have := zmod_val_sub_rel (a := p) (b := e_j) (c := q') (by rw [hq'_val]; omega)
        rwa [hq'_val] at this
      have hlen_le : len_j ≤ g + δ_q - (e_j - p).val := by
        rw [← hlen_gap, ← hq'_ej]
        exact planeGap_le_sub (coordEnds_nonempty hp ω) hq'_mem hq'_ne_ej
      have hwrap : (e_j - p).val + (x - e_j).val < L := by omega
      have hxp_val : (x - p).val = (e_j - p).val + (x - e_j).val := by
        have : x - p = (e_j - p) + (x - e_j) := by abel
        rw [this, ZMod.val_add_of_lt hwrap]
      rw [hxp_val]
      omega

/-! ## One-coordinate snapped-plane hitting probabilities -/

lemma card_shift_window_le {L q : ℕ} [NeZero L] (hqL : q ≤ L)
    (p₀ t : ZMod L) (W : ℕ) :
    ((Finset.univ : Finset (Fin q)).filter
      fun k => (t - (p₀ + (k.val : ZMod L))).val < W).card ≤ W := by
  let A := (Finset.univ : Finset (Fin q)).filter
    fun k => (t - (p₀ + (k.val : ZMod L))).val < W
  let f : Fin q → ℕ := fun k => (t - (p₀ + (k.val : ZMod L))).val
  have hinj : Set.InjOn f (A : Set (Fin q)) := by
    intro k₁ _ k₂ _ heq
    have hz : t - (p₀ + (k₁.val : ZMod L)) = t - (p₀ + (k₂.val : ZMod L)) :=
      ZMod.val_injective L heq
    have hc : (k₁.val : ZMod L) = (k₂.val : ZMod L) := by
      have h1 : p₀ + (k₁.val : ZMod L) = p₀ + (k₂.val : ZMod L) := by
        have := congrArg (fun z => t - z) hz
        simpa using this
      exact add_left_cancel h1
    have hv : k₁.val = k₂.val := by
      have := congrArg ZMod.val hc
      rwa [ZMod.val_natCast_of_lt (k₁.isLt.trans_le hqL),
           ZMod.val_natCast_of_lt (k₂.isLt.trans_le hqL)] at this
    exact Fin.ext hv
  have himg : A.image f ⊆ Finset.range W := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
  calc
    A.card = (A.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range W).card := Finset.card_le_card himg
    _ = W := Finset.card_range W

/-- One base plane `p₀` snaps to `t` with weighted shift probability at most `16 M / (11 q)`. -/
lemma prob_snapNext_eq_single_le {L q m l : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {M : ℝ} {v : Fin q → ℝ} (hv_nn : ∀ k, 0 ≤ v k) (hv_le : ∀ k, v k ≤ M / (q : ℝ))
    (p₀ t : ZMod L) :
    (∑ k : Fin q, v k * uniformProb (CoordSample L m l)
      (fun ω => snapNext L m l ω (p₀ + (k.val : ZMod L)) = t)) ≤
      16 * M / (11 * (q : ℝ)) := by
  have hM_nn : 0 ≤ M := by
    have h0 : 0 ≤ M / (q : ℝ) := (hv_nn ⟨0, hq⟩).trans (hv_le ⟨0, hq⟩)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have := mul_nonneg h0 hq_pos.le
    rwa [div_mul_cancel₀ _ hq_pos.ne'] at this
  let A := (Finset.univ : Finset (Fin q)).filter
    fun k => (t - (p₀ + (k.val : ZMod L))).val < 2 * l
  have hterm : ∀ k : Fin q,
      v k * uniformProb (CoordSample L m l)
        (fun ω => snapNext L m l ω (p₀ + (k.val : ZMod L)) = t) ≤
      if k ∈ A then (M / (q : ℝ)) * (8 / (11 * (l : ℝ))) else 0 := by
    intro k
    by_cases hk : (t - (p₀ + (k.val : ZMod L))).val < 2 * l
    · have hkA : k ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      simp only [hkA, ↓reduceIte]
      have hprob : uniformProb (CoordSample L m l)
          (fun ω => snapNext L m l ω (p₀ + (k.val : ZMod L)) = t) ≤ 8 / (11 * (l : ℝ)) := by
        refine (uniformProb_mono fun ω hsnap => ?_).trans (prob_mem_coordEnds_le hp t)
        rw [← hsnap]
        exact snapNext_mem_coordEnds hp ω _
      exact mul_le_mul (hv_le k) hprob (uniformProb_nonneg _ _) (by positivity)
    · have hkA : k ∉ A := fun h => hk (Finset.mem_filter.mp h).2
      simp only [hkA, ↓reduceIte]
      have hempty : uniformProb (CoordSample L m l)
          (fun ω => snapNext L m l ω (p₀ + (k.val : ZMod L)) = t) = 0 := by
        unfold uniformProb
        have hf : (Finset.univ : Finset (CoordSample L m l)).filter
            (fun ω => snapNext L m l ω (p₀ + (k.val : ZMod L)) = t) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro ω _ hsnap
          have hlt := snapOffset_lt_two_l hp ω (p₀ + (k.val : ZMod L))
          rw [← snapNext_sub_val, hsnap] at hlt
          exact hk hlt
        simp [hf]
      simp [hempty]
  calc
    (∑ k : Fin q, v k * uniformProb (CoordSample L m l)
        (fun ω => snapNext L m l ω (p₀ + (k.val : ZMod L)) = t))
      ≤ ∑ k : Fin q, if k ∈ A then (M / (q : ℝ)) * (8 / (11 * (l : ℝ))) else 0 :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = (A.card : ℝ) * ((M / (q : ℝ)) * (8 / (11 * (l : ℝ)))) := by
        rw [← Finset.sum_filter]
        have : Finset.univ.filter (· ∈ A) = A := by ext k; simp
        rw [this, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * l : ℕ) : ℝ) * ((M / (q : ℝ)) * (8 / (11 * (l : ℝ)))) := by
        have hcard : (A.card : ℝ) ≤ ((2 * l : ℕ) : ℝ) :=
          Nat.cast_le.mpr (card_shift_window_le hqL p₀ t (2 * l))
        have hnn : 0 ≤ (M / (q : ℝ)) * (8 / (11 * (l : ℝ))) := by
          have := hp.l_pos; positivity
        exact mul_le_mul_of_nonneg_right hcard hnn
    _ = 16 * M / (11 * (q : ℝ)) := by
        have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hp.l_pos; omega)
        push_cast
        field_simp [hl_ne]
        ring

/-- One base plane `p₀` snaps to `t` and a distinct point `e₀ ≠ t` is also an end
with weighted shift probability at most `64 M / (11 q l)`. -/
lemma prob_snapNext_eq_and_end_single_le {L q m l : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {M : ℝ} {v : Fin q → ℝ} (hv_nn : ∀ k, 0 ≤ v k) (hv_le : ∀ k, v k ≤ M / (q : ℝ))
    (p₀ : ZMod L) {t e₀ : ZMod L} (hte : t ≠ e₀) :
    (∑ k : Fin q, v k * uniformProb (CoordSample L m l)
      (fun ω => snapNext L m l ω (p₀ + (k.val : ZMod L)) = t ∧ e₀ ∈ coordEnds L m l ω)) ≤
      64 * M / (11 * (q : ℝ) * (l : ℝ)) := by
  have hM_nn : 0 ≤ M := by
    have h0 : 0 ≤ M / (q : ℝ) := (hv_nn ⟨0, hq⟩).trans (hv_le ⟨0, hq⟩)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have := mul_nonneg h0 hq_pos.le
    rwa [div_mul_cancel₀ _ hq_pos.ne'] at this
  let A := (Finset.univ : Finset (Fin q)).filter
    fun k => (t - (p₀ + (k.val : ZMod L))).val < 2 * l
  have hterm : ∀ k : Fin q,
      v k * uniformProb (CoordSample L m l)
        (fun ω => snapNext L m l ω (p₀ + (k.val : ZMod L)) = t ∧ e₀ ∈ coordEnds L m l ω) ≤
      if k ∈ A then (M / (q : ℝ)) * (32 / (11 * (l : ℝ) ^ 2)) else 0 := by
    intro k
    by_cases hk : (t - (p₀ + (k.val : ZMod L))).val < 2 * l
    · have hkA : k ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      simp only [hkA, ↓reduceIte]
      have hprob : uniformProb (CoordSample L m l)
          (fun ω => snapNext L m l ω (p₀ + (k.val : ZMod L)) = t ∧ e₀ ∈ coordEnds L m l ω) ≤
          32 / (11 * (l : ℝ) ^ 2) := by
        refine (uniformProb_mono fun ω hsnap => ?_).trans (prob_pair_mem_coordEnds_le hp hte)
        refine ⟨?_, hsnap.2⟩
        rw [← hsnap.1]
        exact snapNext_mem_coordEnds hp ω _
      exact mul_le_mul (hv_le k) hprob (uniformProb_nonneg _ _) (by positivity)
    · have hkA : k ∉ A := fun h => hk (Finset.mem_filter.mp h).2
      simp only [hkA, ↓reduceIte]
      have hempty : uniformProb (CoordSample L m l)
          (fun ω => snapNext L m l ω (p₀ + (k.val : ZMod L)) = t ∧ e₀ ∈ coordEnds L m l ω) = 0 := by
        unfold uniformProb
        have hf : (Finset.univ : Finset (CoordSample L m l)).filter
            (fun ω => snapNext L m l ω (p₀ + (k.val : ZMod L)) = t ∧ e₀ ∈ coordEnds L m l ω) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro ω _ hsnap
          have hlt := snapOffset_lt_two_l hp ω (p₀ + (k.val : ZMod L))
          rw [← snapNext_sub_val, hsnap.1] at hlt
          exact hk hlt
        simp [hf]
      simp [hempty]
  calc
    (∑ k : Fin q, v k * uniformProb (CoordSample L m l)
        (fun ω => snapNext L m l ω (p₀ + (k.val : ZMod L)) = t ∧ e₀ ∈ coordEnds L m l ω))
      ≤ ∑ k : Fin q, if k ∈ A then (M / (q : ℝ)) * (32 / (11 * (l : ℝ) ^ 2)) else 0 :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = (A.card : ℝ) * ((M / (q : ℝ)) * (32 / (11 * (l : ℝ) ^ 2))) := by
        rw [← Finset.sum_filter]
        have : Finset.univ.filter (· ∈ A) = A := by ext k; simp
        rw [this, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * l : ℕ) : ℝ) * ((M / (q : ℝ)) * (32 / (11 * (l : ℝ) ^ 2))) := by
        have hcard : (A.card : ℝ) ≤ ((2 * l : ℕ) : ℝ) :=
          Nat.cast_le.mpr (card_shift_window_le hqL p₀ t (2 * l))
        have hnn : 0 ≤ (M / (q : ℝ)) * (32 / (11 * (l : ℝ) ^ 2)) := by
          have := hp.l_pos; positivity
        exact mul_le_mul_of_nonneg_right hcard hnn
    _ = 64 * M / (11 * (q : ℝ) * (l : ℝ)) := by
        have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hp.l_pos; omega)
        push_cast
        field_simp [hl_ne]
        ring

/-- Every base plane `p₀ ∈ S` that can reach `t` under a shift `k < q` and snapping `< 2 l`
lies in a deterministic arc `torusIco (t - (q + 2 l - 1)) (q + 2 l)` of cardinality at most `4`. -/
lemma mem_candidate_planes_of_snapNext {L q m l : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (hq : 0 < q)
    {S : Finset (ZMod L)} {p₀ t : ZMod L} (hp₀ : p₀ ∈ S)
    {k : Fin q} {ω : CoordSample L m l}
    (hsnap : snapNext L m l ω (p₀ + (k.val : ZMod L)) = t) :
    p₀ ∈ S ∩ torusIco (t - (((q + 2 * l - 1 : ℕ) : ZMod L))) (q + 2 * l) := by
  refine Finset.mem_inter.mpr ⟨hp₀, ?_⟩
  let W := q + 2 * l
  let a := t - (((W - 1 : ℕ) : ZMod L))
  change p₀ ∈ torusIco a W
  by_cases hLW : L ≤ W
  · rw [torusIco_univ a hLW]; exact Finset.mem_univ p₀
  · have hWL : W < L := Nat.lt_of_not_le hLW
    let δ := snapOffset L m l ω (p₀ + (k.val : ZMod L))
    have hδ : δ < 2 * l := snapOffset_lt_two_l hp ω _
    have hk : k.val < q := k.isLt
    have hsum_le : k.val + δ ≤ W - 1 := by dsimp [W]; omega
    have hrem_lt : (W - 1) - (k.val + δ) < L := by omega
    have hpa : p₀ - a = (((W - 1) - (k.val + δ) : ℕ) : ZMod L) := by
      have ht : t = p₀ + (k.val : ZMod L) + (δ : ZMod L) := hsnap.symm
      dsimp [a]
      rw [ht, Nat.cast_sub hsum_le, Nat.cast_add]
      abel
    rw [mem_torusIco, hpa, ZMod.val_natCast_of_lt hrem_lt]
    omega

/-- Hitting a fixed point `t` with any snapped plane of `S + k` (where `S` has gaps `≥ h`,
`q ≤ 2 h`, `2 l ≤ q`) has weighted probability at most `64 M / (11 q)`. -/
theorem prob_mem_snapped_planes_le {L q m l h : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {S : Finset (ZMod L)} (hS : S.Nonempty)
    (hh : 0 < h) (hgap : ∀ p ∈ S, h ≤ planeGap S hS p) (hqh : q ≤ 2 * h) (hlq : 2 * l ≤ q)
    {M : ℝ} {v : Fin q → ℝ} (hv_nn : ∀ k, 0 ≤ v k) (hv_le : ∀ k, v k ≤ M / (q : ℝ))
    (t : ZMod L) :
    (∑ k : Fin q, v k * uniformProb (CoordSample L m l)
      (fun ω => t ∈ (S.image (· + (k.val : ZMod L))).image (snapNext L m l ω))) ≤
      64 * M / (11 * (q : ℝ)) := by
  have hM_nn : 0 ≤ M := by
    have h0 : 0 ≤ M / (q : ℝ) := (hv_nn ⟨0, hq⟩).trans (hv_le ⟨0, hq⟩)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have := mul_nonneg h0 hq_pos.le
    rwa [div_mul_cancel₀ _ hq_pos.ne'] at this
  let C := S ∩ torusIco (t - (((q + 2 * l - 1 : ℕ) : ZMod L))) (q + 2 * l)
  have hC_card : C.card ≤ 4 :=
    card_inter_torusIco_le_four hS hh hgap (by omega : q + 2 * l ≤ 4 * h) _
  have hsub : ∀ k : Fin q,
      uniformProb (CoordSample L m l)
        (fun ω => t ∈ (S.image (· + (k.val : ZMod L))).image (snapNext L m l ω)) ≤
      ∑ p₀ ∈ C, uniformProb (CoordSample L m l)
        (fun ω => snapNext L m l ω (p₀ + (k.val : ZMod L)) = t) := by
    intro k
    refine (uniformProb_mono (Q := fun ω => ∃ p₀ ∈ C,
        snapNext L m l ω (p₀ + (k.val : ZMod L)) = t) ?_).trans
      (uniformProb_exists_finset_le C _)
    intro ω ht_mem
    obtain ⟨p₁, hp₁, hsnap⟩ := Finset.mem_image.mp ht_mem
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hp₁
    exact ⟨p₀, mem_candidate_planes_of_snapNext hp hq hp₀ hsnap, hsnap⟩
  calc
    (∑ k : Fin q, v k * uniformProb (CoordSample L m l)
        (fun ω => t ∈ (S.image (· + (k.val : ZMod L))).image (snapNext L m l ω)))
      ≤ ∑ k : Fin q, v k * ∑ p₀ ∈ C, uniformProb (CoordSample L m l)
          (fun ω => snapNext L m l ω (p₀ + (k.val : ZMod L)) = t) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hsub k) (hv_nn k)
    _ = ∑ p₀ ∈ C, ∑ k : Fin q, v k * uniformProb (CoordSample L m l)
          (fun ω => snapNext L m l ω (p₀ + (k.val : ZMod L)) = t) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ _p₀ ∈ C, (16 * M / (11 * (q : ℝ))) :=
        Finset.sum_le_sum fun p₀ _ => prob_snapNext_eq_single_le hp hq hqL hv_nn hv_le p₀ t
    _ = (C.card : ℝ) * (16 * M / (11 * (q : ℝ))) := by simp
    _ ≤ 4 * (16 * M / (11 * (q : ℝ))) := by
        have hc : (C.card : ℝ) ≤ 4 := by exact_mod_cast hC_card
        exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 64 * M / (11 * (q : ℝ)) := by ring

/-- Hitting a fixed point `t` with any snapped plane of `S + k` while a distinct point `e₀ ≠ t`
is also an end has weighted probability at most `256 M / (11 q l)`. -/
theorem prob_mem_snapped_planes_and_end_le {L q m l h : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {S : Finset (ZMod L)} (hS : S.Nonempty)
    (hh : 0 < h) (hgap : ∀ p ∈ S, h ≤ planeGap S hS p) (hqh : q ≤ 2 * h) (hlq : 2 * l ≤ q)
    {M : ℝ} {v : Fin q → ℝ} (hv_nn : ∀ k, 0 ≤ v k) (hv_le : ∀ k, v k ≤ M / (q : ℝ))
    {t e₀ : ZMod L} (hte : t ≠ e₀) :
    (∑ k : Fin q, v k * uniformProb (CoordSample L m l)
      (fun ω => t ∈ (S.image (· + (k.val : ZMod L))).image (snapNext L m l ω) ∧
        e₀ ∈ coordEnds L m l ω)) ≤
      256 * M / (11 * (q : ℝ) * (l : ℝ)) := by
  have hM_nn : 0 ≤ M := by
    have h0 : 0 ≤ M / (q : ℝ) := (hv_nn ⟨0, hq⟩).trans (hv_le ⟨0, hq⟩)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have := mul_nonneg h0 hq_pos.le
    rwa [div_mul_cancel₀ _ hq_pos.ne'] at this
  let C := S ∩ torusIco (t - (((q + 2 * l - 1 : ℕ) : ZMod L))) (q + 2 * l)
  have hC_card : C.card ≤ 4 :=
    card_inter_torusIco_le_four hS hh hgap (by omega : q + 2 * l ≤ 4 * h) _
  have hsub : ∀ k : Fin q,
      uniformProb (CoordSample L m l)
        (fun ω => t ∈ (S.image (· + (k.val : ZMod L))).image (snapNext L m l ω) ∧
          e₀ ∈ coordEnds L m l ω) ≤
      ∑ p₀ ∈ C, uniformProb (CoordSample L m l)
        (fun ω => snapNext L m l ω (p₀ + (k.val : ZMod L)) = t ∧ e₀ ∈ coordEnds L m l ω) := by
    intro k
    refine (uniformProb_mono (Q := fun ω => ∃ p₀ ∈ C,
        snapNext L m l ω (p₀ + (k.val : ZMod L)) = t ∧ e₀ ∈ coordEnds L m l ω) ?_).trans
      (uniformProb_exists_finset_le C _)
    intro ω ⟨ht_mem, he₀⟩
    obtain ⟨p₁, hp₁, hsnap⟩ := Finset.mem_image.mp ht_mem
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hp₁
    exact ⟨p₀, mem_candidate_planes_of_snapNext hp hq hp₀ hsnap, hsnap, he₀⟩
  calc
    (∑ k : Fin q, v k * uniformProb (CoordSample L m l)
        (fun ω => t ∈ (S.image (· + (k.val : ZMod L))).image (snapNext L m l ω) ∧
          e₀ ∈ coordEnds L m l ω))
      ≤ ∑ k : Fin q, v k * ∑ p₀ ∈ C, uniformProb (CoordSample L m l)
          (fun ω => snapNext L m l ω (p₀ + (k.val : ZMod L)) = t ∧ e₀ ∈ coordEnds L m l ω) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hsub k) (hv_nn k)
    _ = ∑ p₀ ∈ C, ∑ k : Fin q, v k * uniformProb (CoordSample L m l)
          (fun ω => snapNext L m l ω (p₀ + (k.val : ZMod L)) = t ∧ e₀ ∈ coordEnds L m l ω) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ _p₀ ∈ C, (64 * M / (11 * (q : ℝ) * (l : ℝ))) :=
        Finset.sum_le_sum fun p₀ _ =>
          prob_snapNext_eq_and_end_single_le hp hq hqL hv_nn hv_le p₀ hte
    _ = (C.card : ℝ) * (64 * M / (11 * (q : ℝ) * (l : ℝ))) := by simp
    _ ≤ 4 * (64 * M / (11 * (q : ℝ) * (l : ℝ))) := by
        have hc : (C.card : ℝ) ≤ 4 := by exact_mod_cast hC_card
        have := hp.l_pos
        exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 256 * M / (11 * (q : ℝ) * (l : ℝ)) := by ring

end WeakExchange.Geometry
