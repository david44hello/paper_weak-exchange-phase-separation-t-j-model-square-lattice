-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Reduction2D
public import WeakExchange.Surface
import Mathlib

/-!
# Separated cubes on the 2D torus, for Step 4 of Proposition 7.2 (`SquareTJ.CubeColoring2D`)

Proved here:
1. `cycleColor_sep`: for `M ≥ 12` the 18 colors `cycleColor` on `[0, M)` separate two different
   indices of the same color by a cyclic distance of at least `6`. `M` need not be divisible by `6`.
2. `cornerColor_sep`: for `q ∣ L` and `12 * q ≤ L` the 324 colors `cornerColor` on `corners .d2 L q`
   separate two different corners of the same color by `6 * q ≤ torusMaxDist Q₁ Q₂`. So the cubes
   `5Q` have a distance of at least `q = s₁ R`.
3. `step4_select_separated_cubes`: every set `A` of corners has a subset `A'` of pairwise separated
   corners with at least `1 / 324` of the total weight, for any nonnegative weight.

Hypotheses: only the conditions on `M`, `q` and `L`. Missing from Step 4: the cut-off functions and
the localization of the energy. They are in `SquareTJ.PartitionKinetic2D` and
`SquareTJ.ReductionLaw2D`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CubeColoring2D

open WeakExchange HubbardCoexistence HubbardSurface SquareTJ.Reduction2D
open scoped BigOperators

/-- Cyclic distance between two residues `a, b ∈ [0, M)`. -/
def cycleDist (M a b : ℕ) : ℕ :=
  min ((a + M - b) % M) ((b + M - a) % M)

/-- Explicit 18-coloring of `[0, M)` separating same-colored points by cyclic distance `≥ 6`
for every `M ≥ 12` (no divisibility condition on `M`).
Indices `j < 6 * (M / 6 - 1)` take color `j % 6 ∈ {0..5}`; the remaining `< 12` tail indices
take unique colors `6 + (j - 6 * (M / 6 - 1)) ∈ {6..17}`. -/
def cycleColor (M : ℕ) (j : ℕ) : Fin 18 :=
  let cut := 6 * (M / 6 - 1)
  if h : j < cut then
    ⟨j % 6, by omega⟩
  else if h2 : j - cut < 12 then
    ⟨6 + (j - cut), by omega⟩
  else
    ⟨0, by decide⟩

lemma cycleColor_sep {M a b : ℕ} (hM : 12 ≤ M) (ha : a < M) (hb : b < M)
    (hne : a ≠ b) (hcol : cycleColor M a = cycleColor M b) :
    6 ≤ cycleDist M a b := by
  set cut := 6 * (M / 6 - 1) with hcut_def
  have hcut_le : cut ≤ M := by omega
  have htail_lt : M - cut < 12 := by omega
  have ha_tail : ¬ a < cut → a - cut < 12 := fun h => by omega
  have hb_tail : ¬ b < cut → b - cut < 12 := fun h => by omega
  have hval : (cycleColor M a).val = (cycleColor M b).val := congrArg Fin.val hcol
  unfold cycleColor at hval
  dsimp only at hval
  by_cases ha' : a < cut <;> by_cases hb' : b < cut
  · -- Both in `[0, cut)`: same color mod 6, and both are `≤ cut - 1 ≤ M - 6`, so wraparound ≥ 6 too!
    have ha'' : a < 6 * (M / 6 - 1) := ha'
    have hb'' : b < 6 * (M / 6 - 1) := hb'
    simp only [dif_pos ha'', dif_pos hb''] at hval
    have hgap : 6 ≤ a - b ∨ 6 ≤ b - a := by omega
    have hcut_gap : cut + 6 ≤ M := by omega
    unfold cycleDist
    rcases le_total a b with hab | hba
    · have hba6 : 6 ≤ b - a := by omega
      have h1 : (b + M - a) % M = b - a := by
        have : b + M - a = (b - a) + M := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (a + M - b) % M = M - (b - a) := by
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      rw [h1, h2]
      exact le_min (by omega) hba6
    · have hab6 : 6 ≤ a - b := by omega
      have h1 : (a + M - b) % M = a - b := by
        have : a + M - b = (a - b) + M := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (b + M - a) % M = M - (a - b) := by
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      rw [h1, h2]
      exact le_min hab6 (by omega)
  · -- `a < cut` has color `< 6`, `b ≥ cut` has color `≥ 6`: impossible!
    have ha'' : a < 6 * (M / 6 - 1) := ha'
    have hb'' : ¬ b < 6 * (M / 6 - 1) := hb'
    have hb2 : b - 6 * (M / 6 - 1) < 12 := hb_tail hb'
    simp only [dif_pos ha'', dif_neg hb'', dif_pos hb2] at hval
    omega
  · -- `a ≥ cut` has color `≥ 6`, `b < cut` has color `< 6`: impossible!
    have ha'' : ¬ a < 6 * (M / 6 - 1) := ha'
    have hb'' : b < 6 * (M / 6 - 1) := hb'
    have ha2 : a - 6 * (M / 6 - 1) < 12 := ha_tail ha'
    simp only [dif_neg ha'', dif_pos ha2, dif_pos hb''] at hval
    omega
  · -- Both in the tail `[cut, M)`: unique colors imply `a = b`, contradiction!
    have ha'' : ¬ a < 6 * (M / 6 - 1) := ha'
    have hb'' : ¬ b < 6 * (M / 6 - 1) := hb'
    have ha2 : a - 6 * (M / 6 - 1) < 12 := ha_tail ha'
    have hb2 : b - 6 * (M / 6 - 1) < 12 := hb_tail hb'
    simp only [dif_neg ha'', dif_pos ha2, dif_neg hb'', dif_pos hb2] at hval
    omega

/-- Coordinate-wise 1D cyclic distance on `ZMod L` matches `q * cycleDist (L / q) a b` for
multiples of `q`. -/
lemma zmod_torusDist_mul_q {L q a b : ℕ} [NeZero L] (hq : 0 < q) (hdvd : q ∣ L)
    (ha : a < L / q) (hb : b < L / q) :
    let M := L / q
    q * cycleDist M a b ≤
      min ((((q * a : ℕ) : ZMod L) - ((q * b : ℕ) : ZMod L)).val)
          ((((q * b : ℕ) : ZMod L) - ((q * a : ℕ) : ZMod L)).val) := by
  intro M
  have hL : L = q * M := (Nat.mul_div_cancel' hdvd).symm
  have hqa_lt : q * a < L := by rw [hL]; exact Nat.mul_lt_mul_of_pos_left ha hq
  have hqb_lt : q * b < L := by rw [hL]; exact Nat.mul_lt_mul_of_pos_left hb hq
  have hsub : ∀ x y : ℕ, x < M → y < M →
      ((((q * x : ℕ) : ZMod L) - ((q * y : ℕ) : ZMod L)).val) = q * ((x + M - y) % M) := by
    intro x y hx hy
    have hqx : q * x < L := by rw [hL]; exact Nat.mul_lt_mul_of_pos_left hx hq
    have hqy : q * y < L := by rw [hL]; exact Nat.mul_lt_mul_of_pos_left hy hq
    by_cases hxy : y ≤ x
    · have hdiff : (((q * x : ℕ) : ZMod L) - ((q * y : ℕ) : ZMod L)) = ((q * (x - y) : ℕ) : ZMod L) := by
        rw [Nat.mul_sub, Nat.cast_sub (Nat.mul_le_mul_left q hxy)]
      rw [hdiff, ZMod.val_natCast_of_lt (by rw [hL]; exact Nat.mul_lt_mul_of_pos_left (by omega) hq)]
      have hmod : (x + M - y) % M = x - y := by
        have : x + M - y = (x - y) + M := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
    · have hwrap : (((q * x : ℕ) : ZMod L) - ((q * y : ℕ) : ZMod L)) =
          ((q * (x + M - y) : ℕ) : ZMod L) := by
        have h1 : q * (x + M - y) + q * y = q * x + L := by
          rw [hL, ← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
        have h2 : ((q * (x + M - y) : ℕ) : ZMod L) + ((q * y : ℕ) : ZMod L) =
            ((q * x : ℕ) : ZMod L) + (L : ZMod L) := by
          rw [← Nat.cast_add, ← Nat.cast_add, h1]
        rw [ZMod.natCast_self, add_zero] at h2
        exact (eq_sub_of_add_eq h2).symm
      have hlt : q * (x + M - y) < L := by
        rw [hL]; exact Nat.mul_lt_mul_of_pos_left (by omega) hq
      rw [hwrap, ZMod.val_natCast_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
  rw [hsub a b ha hb, hsub b a hb ha]
  unfold cycleDist
  exact le_min (Nat.mul_le_mul_left q (min_le_left _ _))
    (Nat.mul_le_mul_left q (min_le_right _ _))

/-- 324-coloring (`Fin 18 × Fin 18 ≃ Fin 324`) of `Sites .d2 L` by cube-grid index `((Q i).val / q)`. -/
def cornerColor {L q : ℕ} [NeZero L] (Q : Sites .d2 L) : Fin 324 :=
  let M := L / q
  let c0 := cycleColor M ((Q ⟨0, by decide⟩).val / q)
  let c1 := cycleColor M ((Q ⟨1, by decide⟩).val / q)
  ⟨18 * c0.val + c1.val, by omega⟩

/-- **Explicit 324-coloring of `corners .d2 L q` separating `5Q` neighborhoods by `≥ q`**:
for any `q ≥ 1`, `q ∣ L`, `12 * q ≤ L`, distinct grid corners `Q₁ ≠ Q₂ ∈ corners .d2 L q` with
`cornerColor Q₁ = cornerColor Q₂` satisfy `6 * q ≤ torusMaxDist Q₁ Q₂`. -/
theorem cornerColor_sep {L q : ℕ} [NeZero L] (hq : 0 < q) (hdvd : q ∣ L) (h12 : 12 * q ≤ L)
    {Q₁ Q₂ : Sites .d2 L} (hQ₁ : Q₁ ∈ corners .d2 L q) (hQ₂ : Q₂ ∈ corners .d2 L q)
    (hne : Q₁ ≠ Q₂) (hcol : cornerColor (q := q) Q₁ = cornerColor (q := q) Q₂) :
    6 * q ≤ torusMaxDist Q₁ Q₂ := by
  have hM : 12 ≤ L / q := by
    have hL : L = q * (L / q) := (Nat.mul_div_cancel' hdvd).symm
    nlinarith
  have hval : (cornerColor (q := q) Q₁).val = (cornerColor (q := q) Q₂).val :=
    congrArg Fin.val hcol
  unfold cornerColor at hval
  dsimp only at hval
  have hc0 : cycleColor (L / q) ((Q₁ ⟨0, by decide⟩).val / q) =
      cycleColor (L / q) ((Q₂ ⟨0, by decide⟩).val / q) := by
    apply Fin.ext; omega
  have hc1 : cycleColor (L / q) ((Q₁ ⟨1, by decide⟩).val / q) =
      cycleColor (L / q) ((Q₂ ⟨1, by decide⟩).val / q) := by
    apply Fin.ext; omega
  -- Since `Q₁ ≠ Q₂`, they differ in coordinate `i = 0` or `i = 1`
  have hex : ∃ i : Fin Dim.d2.toNat, Q₁ i ≠ Q₂ i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  have ha_lt : (Q₁ i).val / q < L / q :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_div_cancel' hdvd]; exact ZMod.val_lt (Q₁ i))
  have hb_lt : (Q₂ i).val / q < L / q :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_div_cancel' hdvd]; exact ZMod.val_lt (Q₂ i))
  have hd1 : q ∣ (Q₁ i).val := (Finset.mem_filter.mp hQ₁).2 i
  have hd2 : q ∣ (Q₂ i).val := (Finset.mem_filter.mp hQ₂).2 i
  have hdiv_ne : (Q₁ i).val / q ≠ (Q₂ i).val / q := by
    intro heq
    apply hi
    apply ZMod.val_injective L
    rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
  have hci : cycleColor (L / q) ((Q₁ i).val / q) = cycleColor (L / q) ((Q₂ i).val / q) := by
    fin_cases i
    · exact hc0
    · exact hc1
  have h6 : 6 ≤ cycleDist (L / q) ((Q₁ i).val / q) ((Q₂ i).val / q) :=
    cycleColor_sep hM ha_lt hb_lt hdiv_ne hci
  have hq1 : (((q * ((Q₁ i).val / q) : ℕ) : ZMod L)) = Q₁ i := by
    rw [Nat.mul_div_cancel' hd1, ZMod.natCast_zmod_val]
  have hq2 : (((q * ((Q₂ i).val / q) : ℕ) : ZMod L)) = Q₂ i := by
    rw [Nat.mul_div_cancel' hd2, ZMod.natCast_zmod_val]
  have hz := zmod_torusDist_mul_q hq hdvd ha_lt hb_lt
  rw [hq1, hq2] at hz
  have hcoord : 6 * q ≤ min ((Q₁ i - Q₂ i).val) ((Q₂ i - Q₁ i).val) :=
    (Nat.mul_le_mul_left q h6).trans hz |> fun h => by rwa [mul_comm] at h
  have hsub_ne : Q₁ i - Q₂ i ≠ 0 := sub_ne_zero.mpr hi
  have hneg_val : (Q₂ i - Q₁ i).val = L - (Q₁ i - Q₂ i).val := by
    have h1 : Q₂ i - Q₁ i = -(Q₁ i - Q₂ i) := by ring
    rw [h1, ZMod.neg_val']
    have hpos : 0 < (Q₁ i - Q₂ i).val := Nat.pos_of_ne_zero fun hz0 =>
      hsub_ne (by apply ZMod.val_injective L; rw [hz0, ZMod.val_zero])
    have hlt : (Q₁ i - Q₂ i).val < L := ZMod.val_lt _
    exact Nat.mod_eq_of_lt (by omega)
  -- `torusMaxDist Q₁ Q₂` is the supremum of `min (Q₁ j - Q₂ j).val (L - (Q₁ j - Q₂ j).val)`
  have hle : min ((Q₁ i - Q₂ i).val) (L - (Q₁ i - Q₂ i).val) ≤ torusMaxDist Q₁ Q₂ := by
    unfold torusMaxDist
    exact Finset.le_sup
      (f := fun j : Fin Dim.d2.toNat => min (Q₁ j - Q₂ j).val (L - (Q₁ j - Q₂ j).val))
      (Finset.mem_univ i)
  rw [hneg_val] at hcoord
  exact hcoord.trans hle

/-- **Step 4 concrete cube-selection theorem on `Sites .d2 L`**:
for any `A ⊆ corners .d2 L q` (`q ≥ 1`, `q ∣ L`, `12 * q ≤ L`) and any nonneg weight `w`,
there exists a subset `A' ⊆ A` whose cubes are pairwise separated by `torusMaxDist Q₁ Q₂ ≥ 6 * q`
(so their `5Q` neighborhoods have distance `≥ q`) and which captures at least `(1 / 324)` of
`∑_{Q ∈ A} w Q`. -/
theorem step4_select_separated_cubes {L q : ℕ} [NeZero L]
    (hq : 0 < q) (hdvd : q ∣ L) (h12 : 12 * q ≤ L)
    (A : Finset (Sites .d2 L)) (hA : A ⊆ corners .d2 L q)
    (w : Sites .d2 L → ℝ) (hw : ∀ Q, 0 ≤ w Q) :
    ∃ A' : Finset (Sites .d2 L),
      A' ⊆ A ∧
      (∀ Q₁ ∈ A', ∀ Q₂ ∈ A', Q₁ ≠ Q₂ → 6 * q ≤ torusMaxDist Q₁ Q₂) ∧
      (1 / (324 : ℝ)) * ∑ Q ∈ A, w Q ≤ ∑ Q ∈ A', w Q := by
  let cls : Fin 324 → Finset (Sites .d2 L) := fun c => A.filter fun Q => cornerColor (q := q) Q = c
  have hcov : ∀ Q ∈ A, ∃ c : Fin 324, Q ∈ cls c := fun Q hQ =>
    ⟨cornerColor (q := q) Q, Finset.mem_filter.mpr ⟨hQ, rfl⟩⟩
  have hsub : ∀ c : Fin 324, cls c ⊆ A := fun c => Finset.filter_subset _ _
  obtain ⟨c, hc⟩ := step4_greedy_class_select (by decide : 0 < 324) A cls hcov hsub w hw
  refine ⟨cls c, hsub c, ?_, ?_⟩
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    have hm1 := Finset.mem_filter.mp hQ₁
    have hm2 := Finset.mem_filter.mp hQ₂
    exact cornerColor_sep hq hdvd h12 (hA hm1.1) (hA hm2.1) hne (hm1.2.trans hm2.2.symm)
  · simpa using hc

end SquareTJ.CubeColoring2D
