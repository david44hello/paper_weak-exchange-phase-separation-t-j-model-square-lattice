-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31CrossJump
import Mathlib

/-!
# Lemma 3.3 for all cells: one value at each end of a cell (`SquareTJ.Large31Coarse`)

The data are, for every cell `I`, a value `gl I` at its left end, a value `gr I` at its right end and one uncertainty `n I`. The
function `lineG` is linear between the two ends, and it is constant in the other direction. The bound for the lines holds for this
function with the energy `|gr - gl|² / (d - 1)²` on the bonds and the jumps at the ends. There is no upper bound for the
number of the flipped sites, and none for the side `l` except `l ≤ δ⁴ s₀`. So this is Lemma 3.3 of the paper with the bad pairs, for
arbitrary rectangular cells. In a cell that is not regular one takes `gl = gr = 0` and puts its sites into `W`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open Finset
open scoped BigOperators ComplexConjugate

variable [Mesh] {L : ℕ} [NeZero L]

/-- The position of `x` in its cell, between `0` at the left end and `1` at the right end. -/
def relPos (l : ℕ) (v : T2 L) (a : Fin 2) (x : T2 L) : ℝ :=
  (cellPos l v a x : ℝ) / ((lenCell l L a.val (cellIdx l v x a).val : ℝ) - 1)

/-- The function that is linear along the cells, with the values `gl` and `gr` at the ends. -/
def lineG (l : ℕ) (v : T2 L) (a : Fin 2) (gl gr : T2 L → ℂ) (x : T2 L) : ℂ :=
  gl (cellIdx l v x) + (relPos l v a x : ℂ) * (gr (cellIdx l v x) - gl (cellIdx l v x))

open Classical in
/-- The uncertainty of the cell `J`, seen from the cell `K`: the phase of the wall is included. -/
def ncell (l : ℕ) (ω : T2 L → Label (T2 L)) (a : Fin 2) (n : T2 L → ℂ) (J K : T2 L) : ℂ :=
  if K = J then n J else if K = nxtCell l J a then wallPhase (dirVec (ω J).1) (dirVec (ω K).1) * n J else
    if K = prvCell l J a then conj (wallPhase (dirVec (ω K).1) (dirVec (ω J).1)) * n J else 0

/-- The data for the line bound. -/
def coarseD (b : ℕ) (κ : ℝ) (l : ℕ) (v : T2 L) (W : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (a : Fin 2) (gl gr n : T2 L → ℂ) :
    Ln.Dat L :=
  ⟨l, b, κ, v, W, noFlip ω, a, lineG l v a gl gr, fun J x => ncell l ω a n J (cellIdx l v x)⟩

open Classical in
/-- The value at the end of the cell of `x` that is nearest to the wall of `x`. -/
def endG (l : ℕ) (v : T2 L) (a : Fin 2) (gl gr : T2 L → ℂ) (x : T2 L) : ℂ :=
  if Behind l v a x then gr (cellIdx l v x) else gl (cellIdx l v x)

/-- The jump at the wall of `x`, for the values at the ends. -/
def endJ (l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L)) (a : Fin 2) (gl gr n : T2 L → ℂ) (x : T2 L) : ℂ :=
  jumpOf ω (endG l v a gl gr) (fun J x => ncell l ω a n J (cellIdx l v x)) (wallCell l v a x false) (wallCell l v a x true) x

variable {b l : ℕ} {κ : ℝ} {v : T2 L} {W : Finset (T2 L)} {ω : T2 L → Label (T2 L)} {a : Fin 2} {gl gr n : T2 L → ℂ}

lemma len_real (hl : 5 ≤ l) (hL : l ≤ L) (x : T2 L) :
    (4 : ℝ) ≤ (lenCell l L a.val (cellIdx l v x a).val : ℝ) - 1 := by
  have h := (lenCell_bounds l L a.val (cellIdx l v x a).val (by omega) hL).1
  have : (5 : ℝ) ≤ (lenCell l L a.val (cellIdx l v x a).val : ℝ) := by exact_mod_cast hl.trans h
  linarith

lemma relPos_mem (hl : 5 ≤ l) (hL : l ≤ L) (x : T2 L) : 0 ≤ relPos l v a x ∧ relPos l v a x ≤ 1 := by
  have h1 := len_real (v := v) (a := a) hl hL x
  have h2 := cellPos_lt l (by omega) hL v x a
  have h3 : (cellPos l v a x : ℝ) + 1 ≤ lenCell l L a.val (cellIdx l v x a).val := by exact_mod_cast h2
  unfold relPos
  exact ⟨div_nonneg (Nat.cast_nonneg _) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

lemma lineG_sub_end (hl : 5 ≤ l) (hL : l ≤ L) (x : T2 L) :
    ‖lineG l v a gl gr x - endG l v a gl gr x‖ ≤ ‖gr (cellIdx l v x) - gl (cellIdx l v x)‖ := by
  classical
  obtain ⟨h0, h1⟩ := relPos_mem (v := v) (a := a) hl hL x
  unfold lineG endG
  split_ifs
  · have e : gl (cellIdx l v x) + (relPos l v a x : ℂ) * (gr (cellIdx l v x) - gl (cellIdx l v x)) - gr (cellIdx l v x) =
        ((relPos l v a x - 1 : ℝ) : ℂ) * (gr (cellIdx l v x) - gl (cellIdx l v x)) := by push_cast; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  · rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) h1

open Classical in
/-- The energy on the bonds inside of the cells. -/
lemma coarseD_EgS (hl : 5 ≤ l) (hL : 2 * l ≤ L) (hb : 1 ≤ b) :
    (coarseD b κ l v W ω a gl gr n).EgS ≤ ∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then
      ‖gr (cellIdx l v x) - gl (cellIdx l v x)‖ ^ 2 / ((lenCell l L a.val (cellIdx l v x a).val : ℝ) - 1) ^ 2 else 0 := by
  refine sum_le_sum fun x _ => ?_
  by_cases hs : (coarseD b κ l v W ω a gl gr n).St x
  · have hc : cellIdx l v x = cellIdx l v (x + ee a) := Ln.Dat.St_cell (d := coarseD b κ l v W ω a gl gr n) hb hs
    have hbp : (coarseD b κ l v W ω a gl gr n).bp x = 1 := by unfold Ln.Dat.bp bondPhase; exact ite_eq_left hc
    have hp : cellPos l v a (x + ee a) = cellPos l v a x + 1 := by
      rcases cell_step l (by omega) hL v a x with h | h
      · exact h.2
      · exact absurd hc h.1
    have h4 := len_real (v := v) (a := a) hl (by omega) x
    unfold Ln.Dat.gS Ln.Dat.dg
    rw [ite_eq_left hs, ite_eq_left hc, hbp, one_mul]
    change ‖lineG l v a gl gr (x + ee a) - lineG l v a gl gr x‖ ^ 2 ≤ _
    have e : lineG l v a gl gr (x + ee a) - lineG l v a gl gr x =
        ((1 / ((lenCell l L a.val (cellIdx l v x a).val : ℝ) - 1) : ℝ) : ℂ) * (gr (cellIdx l v x) - gl (cellIdx l v x)) := by
      unfold lineG relPos
      rw [← hc, hp]
      push_cast
      ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, div_pow, one_pow,
      div_mul_eq_mul_div, one_mul]
  · unfold Ln.Dat.gS
    rw [ite_eq_right hs, zero_pow two_ne_zero]
    split_ifs <;> positivity

open Classical in
/-- The energy on the weak bonds. -/
lemma coarseD_EgW (hl : 5 ≤ l) (hL : 2 * l ≤ L) :
    (coarseD b κ l v W ω a gl gr n).EgW ≤ ∑ x, if WeakB κ l v W (noFlip ω) a x then
      ‖gl (cellIdx l v (x + ee a)) - bondPhase l v ω a x * gr (cellIdx l v x)‖ ^ 2 else 0 := by
  refine sum_le_sum fun x _ => ?_
  by_cases hs : (coarseD b κ l v W ω a gl gr n).Wk x
  · have hs' : WeakB κ l v W (noFlip ω) a x := hs
    unfold Ln.Dat.gW Ln.Dat.dg
    rw [ite_eq_left hs, ite_eq_left hs']
    rcases cell_step l (by omega) hL v a x with h | h
    · exact absurd h.1 hs'.1
    obtain ⟨-, h1, h2, -, -⟩ := h
    have h4 := len_real (v := v) (a := a) hl (by omega) x
    have r1 : relPos l v a x = 1 := by
      have h1' : (cellPos l v a x : ℝ) + 1 = lenCell l L a.val (cellIdx l v x a).val := by exact_mod_cast h1
      unfold relPos
      rw [← h1', add_sub_cancel_right, div_self]
      linarith
    have r2 : relPos l v a (x + ee a) = 0 := by unfold relPos; rw [h2]; simp
    change ‖lineG l v a gl gr (x + ee a) - bondPhase l v (noFlip ω) a x * lineG l v a gl gr x‖ ^ 2 ≤ _
    unfold lineG
    rw [r1, r2]
    have e : gl (cellIdx l v (x + ee a)) + ((0 : ℝ) : ℂ) * (gr (cellIdx l v (x + ee a)) - gl (cellIdx l v (x + ee a))) -
        bondPhase l v (noFlip ω) a x * (gl (cellIdx l v x) + ((1 : ℝ) : ℂ) * (gr (cellIdx l v x) - gl (cellIdx l v x))) =
        gl (cellIdx l v (x + ee a)) - bondPhase l v ω a x * gr (cellIdx l v x) := by
      have e1 : bondPhase l v (noFlip ω) a x = bondPhase l v ω a x := rfl
      rw [e1]; push_cast; ring
    rw [e]
  · unfold Ln.Dat.gW
    rw [ite_eq_right hs, zero_pow two_ne_zero]
    split_ifs <;> positivity

lemma norm_ncell_le (J K : T2 L) : ‖ncell l ω a n J K‖ ≤ ‖n J‖ := by
  classical
  unfold ncell
  split_ifs
  · exact le_rfl
  · rw [norm_mul, Ln.wallPhase_unit, one_mul]
  · rw [norm_mul, RCLike.norm_conj, Ln.wallPhase_unit, one_mul]
  · rw [norm_zero]; exact norm_nonneg _

/-- The size of the uncertainties. -/
lemma coarseD_EnW : (coarseD b κ l v W ω a gl gr n).EnW ≤
    ∑ x : T2 L, (‖n (wallCell l v a x false)‖ + ‖n (wallCell l v a x true)‖) ^ 2 := by
  classical
  refine sum_le_sum fun x _ => ?_
  unfold Ln.Dat.nW
  split_ifs
  · refine pow_le_pow_left₀ (Ln.Dat.nn_nonneg _ x) ?_ 2
    exact add_le_add (norm_ncell_le _ _) (norm_ncell_le _ _)
  · rw [zero_pow two_ne_zero]
    positivity

/-- The uncertainties do not change inside of the cells. -/
lemma coarseD_EnS (hb : 1 ≤ b) : (coarseD b κ l v W ω a gl gr n).EnS = 0 := by
  classical
  refine sum_eq_zero fun x _ => ?_
  unfold Ln.Dat.nS
  split_ifs with hs
  · have hc : cellIdx l v x = cellIdx l v (x + ee a) := Ln.Dat.St_cell (d := coarseD b κ l v W ω a gl gr n) hb hs.2
    have hbp : (coarseD b κ l v W ω a gl gr n).bp x = 1 := by unfold Ln.Dat.bp bondPhase; exact ite_eq_left hc
    have e : ∀ J, (coarseD b κ l v W ω a gl gr n).N J (x + ee a) = (coarseD b κ l v W ω a gl gr n).N J x := by
      intro J
      change ncell l ω a n J (cellIdx l v (x + ee a)) = ncell l ω a n J (cellIdx l v x)
      rw [hc]
    unfold Ln.Dat.dn
    rw [hbp]
    change (‖(coarseD b κ l v W ω a gl gr n).N _ (x + ee a) - 1 * _‖ + ‖(coarseD b κ l v W ω a gl gr n).N _ (x + ee a) - 1 * _‖) ^ 2 = 0
    rw [e, e]
    simp
  · simp

/-- With at least three cells in a row the next cell of the next cell is another one. -/
lemma nxt_nxt_ne (hl : 1 ≤ l) (hL : l ≤ L) (h3 : 3 ≤ num l L) (I : T2 L) (hI : (I a).val < num l L) :
    nxtCell l (nxtCell l I a) a ≠ I := by
  have hn := num_le l L hl
  have hv : ∀ k : ℕ, k < num l L → ((k : ℕ) : ZMod L).val = k := fun k hk => ZMod.val_cast_of_lt (hk.trans_le hn)
  have h1 : ∀ J : T2 L, (J a).val < num l L →
      (nxtCell l J a a).val = if (J a).val + 1 < num l L then (J a).val + 1 else 0 := by
    intro J _
    unfold nxtCell
    rw [Function.update_self]
    split_ifs with h
    · exact hv _ h
    · exact ZMod.val_zero
  intro h
  have h2 := congrArg (fun J : T2 L => (J a).val) h
  have h4 := h1 I hI
  have h5 : (nxtCell l I a a).val < num l L := by rw [h4]; split_ifs <;> omega
  change (nxtCell l (nxtCell l I a) a a).val = (I a).val at h2
  rw [h1 _ h5, h4] at h2
  split_ifs at h2 <;> omega

/-- The uncertainties fit together at the weak bonds. -/
lemma coarseD_EnK (hl : 5 ≤ l) (hL : 2 * l ≤ L) (h3 : 3 ≤ num l L) : (coarseD b κ l v W ω a gl gr n).EnK = 0 := by
  classical
  refine sum_eq_zero fun x _ => ?_
  unfold Ln.Dat.nK
  split_ifs with hs
  · have hs' : WeakB κ l v W (noFlip ω) a x := hs
    have hne := hs'.1
    rcases cell_step l (by omega) hL v a x with h | h
    · exact absurd h.1 hne
    obtain ⟨-, -, -, h1, h2⟩ := h
    obtain ⟨w1, w2⟩ := Ln.wall_cells hl hL v a x hne
    have hbp : (coarseD b κ l v W ω a gl gr n).bp x =
        wallPhase (dirVec (ω (cellIdx l v x)).1) (dirVec (ω (cellIdx l v (x + ee a))).1) := by
      unfold Ln.Dat.bp bondPhase; exact ite_eq_right hne
    have hq : cellIdx l v x ≠ nxtCell l (cellIdx l v (x + ee a)) a := by
      rw [h1]
      exact (nxt_nxt_ne (by omega) (by omega) h3 _ (cellIdx_val_lt l (by omega) (by omega) v x a)).symm
    set p := wallPhase (dirVec (ω (cellIdx l v x)).1) (dirVec (ω (cellIdx l v (x + ee a))).1) with hp
    have hpu : p * conj p = 1 := by
      rw [Complex.mul_conj', hp, Ln.wallPhase_unit]; norm_num
    have e1 : ncell l ω a n (cellIdx l v x) (cellIdx l v (x + ee a)) - p * ncell l ω a n (cellIdx l v x) (cellIdx l v x) = 0 := by
      unfold ncell
      rw [ite_eq_right hne.symm, ite_eq_left h1, ite_eq_left rfl, ← hp]
      ring
    have e2 : ncell l ω a n (cellIdx l v (x + ee a)) (cellIdx l v (x + ee a)) -
        p * ncell l ω a n (cellIdx l v (x + ee a)) (cellIdx l v x) = 0 := by
      unfold ncell
      rw [ite_eq_left rfl, ite_eq_right hne, ite_eq_right hq, ite_eq_left h2, ← hp, ← mul_assoc, hpu, one_mul, sub_self]
    unfold Ln.Dat.dn
    rw [hbp]
    change (‖ncell l ω a n (wallCell l v a x false) (cellIdx l v (x + ee a)) - p * ncell l ω a n (wallCell l v a x false) (cellIdx l v x)‖ +
      ‖ncell l ω a n (wallCell l v a x true) (cellIdx l v (x + ee a)) - p * ncell l ω a n (wallCell l v a x true) (cellIdx l v x)‖) ^ 2 = 0
    rw [w1, w2, e1, e2]
    simp
  · simp

open Classical in
/-- The energy of the jumps: the values at the ends, and the change of `lineG` between the ends with the small factor `κ²`. -/
lemma coarseD_EjW (hl : 5 ≤ l) (hL : 2 * l ≤ L) {δ : ℝ} (hδ : 0 < δ) :
    (coarseD b κ l v W ω a gl gr n).EjW ≤
      (1 + δ) * (∑ x, if WeakWall κ l v W (noFlip ω) (wallCell l v a x false) (wallCell l v a x true) then
        ‖endJ l v ω a gl gr n x‖ ^ 2 / (gapLen l (wallL l v a x) a : ℝ) ^ 2 else 0) +
      (1 + δ⁻¹) * κ ^ 2 / (l : ℝ) ^ 2 * ∑ x : T2 L, ‖gr (cellIdx l v x) - gl (cellIdx l v x)‖ ^ 2 := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have hD : 0 ≤ (1 + δ⁻¹) * κ ^ 2 / (l : ℝ) ^ 2 * ‖gr (cellIdx l v x) - gl (cellIdx l v x)‖ ^ 2 := by positivity
  by_cases hw : (coarseD b κ l v W ω a gl gr n).WW x
  · have hw' : WeakWall κ l v W (noFlip ω) (wallCell l v a x false) (wallCell l v a x true) := hw
    unfold Ln.Dat.jW
    rw [ite_eq_left hw, ite_eq_left hw']
    set I := wallCell l v a x false with hI
    set I' := wallCell l v a x true with hI'
    set z := det2 (dirVec (ω I).1) (dirVec (ω I').1) with hz
    have hel : (coarseD b κ l v W ω a gl gr n).el x = (gapLen l (wallL l v a x) a : ℝ) := rfl
    have hell : (l : ℝ) ≤ gapLen l (wallL l v a x) a := by
      exact_mod_cast gapLen_ge l (by omega) (by omega) (wallL l v a x) a (Ln.wallL_val_lt (by omega) (by omega) v a x)
    have hz2 : ‖z‖ ^ 2 ≤ κ ^ 2 := by
      have h1 : cellAngle ω I I' ≤ κ ^ 2 := hw'.2.2.2
      have h2 := HubbardPlane.Ln.det2_sq (Ln.Dat.dirc_unit ω I) (Ln.Dat.dirc_unit ω I')
      have h3 : ‖z‖ ^ 2 + ‖ip (dirVec (ω I).1) (dirVec (ω I').1)‖ ^ 2 = 1 := h2
      unfold cellAngle angle at h1
      linarith
    have hjn : (coarseD b κ l v W ω a gl gr n).jn x =
        ‖endJ l v ω a gl gr n x + z * (lineG l v a gl gr x - endG l v a gl gr x)‖ := by
      change ‖jumpOf (noFlip ω) (lineG l v a gl gr) (fun J x => ncell l ω a n J (cellIdx l v x)) I I' x‖ = _
      refine congrArg _ ?_
      unfold endJ jumpOf
      change det2 (dirVec (ω I).1) (dirVec (ω I').1) * lineG l v a gl gr x + _ + _ = _
      rw [← hz]
      change z * lineG l v a gl gr x + det2 (perp (dirVec (ω I).1)) (dirVec (ω I').1) * _ +
        det2 (dirVec (ω I).1) (perp (dirVec (ω I').1)) * _ = _
      ring
    set d := gr (cellIdx l v x) - gl (cellIdx l v x) with hd
    have h5 : ‖endJ l v ω a gl gr n x + z * (lineG l v a gl gr x - endG l v a gl gr x)‖ ^ 2 ≤
        (1 + δ) * ‖endJ l v ω a gl gr n x‖ ^ 2 + (1 + δ⁻¹) * (κ ^ 2 * ‖d‖ ^ 2) := by
      have h6 : ‖endJ l v ω a gl gr n x + z * (lineG l v a gl gr x - endG l v a gl gr x)‖ ≤
          ‖endJ l v ω a gl gr n x‖ + ‖z‖ * ‖d‖ := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (lineG_sub_end hl (by omega) x) (norm_nonneg _)
      have h7 : (‖z‖ * ‖d‖) ^ 2 ≤ κ ^ 2 * ‖d‖ ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hz2 (sq_nonneg _)
      have h8 : ∀ p q : ℝ, (p + q) ^ 2 ≤ (1 + δ) * p ^ 2 + (1 + δ⁻¹) * q ^ 2 := by
        intro p q
        have h9 : (1 + δ) * p ^ 2 + (1 + δ⁻¹) * q ^ 2 - (p + q) ^ 2 = δ⁻¹ * (δ * p - q) ^ 2 := by field_simp; ring
        have : 0 ≤ δ⁻¹ * (δ * p - q) ^ 2 := by positivity
        linarith
      refine (pow_le_pow_left₀ (norm_nonneg _) h6 2).trans ((h8 _ _).trans ?_)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h7 (by positivity))
    rw [div_pow, hjn, hel]
    have hg0 : (0 : ℝ) < gapLen l (wallL l v a x) a := hl0.trans_le hell
    refine (div_le_div_of_nonneg_right h5 (by positivity)).trans ?_
    rw [add_div]
    refine add_le_add (le_of_eq (by ring)) ?_
    calc (1 + δ⁻¹) * (κ ^ 2 * ‖d‖ ^ 2) / (gapLen l (wallL l v a x) a : ℝ) ^ 2 ≤ (1 + δ⁻¹) * (κ ^ 2 * ‖d‖ ^ 2) / (l : ℝ) ^ 2 := by
          gcongr
      _ = _ := by ring
  · have hw' : ¬WeakWall κ l v W (noFlip ω) (wallCell l v a x false) (wallCell l v a x true) := hw
    unfold Ln.Dat.jW
    rw [ite_eq_right hw, ite_eq_right hw']
    simpa using hD

omit [Mesh] in
open Classical in
/-- **Lemma 3.3 for all rectangular cells**, for one direction and one label. -/
theorem coarse_line_bound : ∃ C : ℝ, 5 ≤ C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (κ : ℝ) (v : T2 L) (W : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (a : Fin 2) (gl gr n : T2 L → ℂ) (δ : ℝ) (n₀ s₀ : ℕ) (w β₁ : ℝ),
    0 < δ → δ < 1 / C → 1 / δ ^ 3 ≤ n₀ → 5 ≤ l → 0 < κ → κ ≤ δ ^ 2 → (l : ℝ) / δ ^ 4 ≤ s₀ →
    2 ^ (n₀ + 3) * s₀ ≤ L → 2 * l ≤ L → 3 ≤ num l L → 1 / δ ^ 3 ≤ w * l → 0 < w → 0 < β₁ → 1 ≤ δ * β₁ * s₀ →
    scaleAvg n₀ s₀ (torQ δ (cbar l v ω) (fun x i => cbar l v ω x i * lineG l v a gl gr x) a) ≤
      (1 + C * δ) * ((∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then
          ‖gr (cellIdx l v x) - gl (cellIdx l v x)‖ ^ 2 / ((lenCell l L a.val (cellIdx l v x a).val : ℝ) - 1) ^ 2 else 0) +
        alpha0 * ((1 + δ) * (∑ x, if WeakWall κ l v W (noFlip ω) (wallCell l v a x false) (wallCell l v a x true) then
            ‖endJ l v ω a gl gr n x‖ ^ 2 / (gapLen l (wallL l v a x) a : ℝ) ^ 2 else 0) +
          (1 + δ⁻¹) * κ ^ 2 / (l : ℝ) ^ 2 * ∑ x : T2 L, ‖gr (cellIdx l v x) - gl (cellIdx l v x)‖ ^ 2)) +
      C * δ * (w * (∑ x, if WeakB κ l v W (noFlip ω) a x then
          ‖gl (cellIdx l v (x + ee a)) - bondPhase l v ω a x * gr (cellIdx l v x)‖ ^ 2 else 0) +
        β₁ * ∑ x, if Marked 1 κ l v W (noFlip ω) x then ‖lineG l v a gl gr x‖ ^ 2 else 0) +
      C / δ ^ 2 * (1 / (s₀ * l) * ∑ x : T2 L, (‖n (wallCell l v a x false)‖ + ‖n (wallCell l v a x true)‖) ^ 2) := by
  obtain ⟨C, hC, H⟩ := Ln.line_dir
  refine ⟨C, hC, ?_⟩
  intro _ L _ l κ v W ω a gl gr n δ n₀ s₀ w β₁ hδ hδC hn hl hκ hκδ hls hLL hL h3 hwl hw hβ hβs
  have hC0 : 0 < C := by linarith
  have hf : ∀ z : T2 L, ¬Flipped l v (noFlip ω) z := fun z h => Finset.notMem_empty z h
  have h := H L (coarseD 1 κ l v W ω a gl gr n) δ n₀ s₀ w β₁ hδ hδC hn hl le_rfl hκ hκδ hls hLL hwl hw hβ hβs (by
    intro x hx
    have hd : DropB κ l v W (noFlip ω) a x := hx.1
    refine ⟨Or.inr ⟨hf x, a, Or.inl ⟨hd, fun h => hf _ h.1⟩⟩, Or.inr ⟨hf _, a, Or.inr ⟨?_, fun h => hf _ h.1⟩⟩⟩
    change DropB κ l v W (noFlip ω) a (x + ee a - ee a)
    rwa [add_sub_cancel_right])
  have e1 := coarseD_EgS (κ := κ) (v := v) (W := W) (ω := ω) (a := a) (gl := gl) (gr := gr) (n := n) hl hL (le_refl 1)
  have e2 := coarseD_EjW (b := 1) (κ := κ) (v := v) (W := W) (ω := ω) (a := a) (gl := gl) (gr := gr) (n := n) hl hL hδ
  have e3 := coarseD_EgW (b := 1) (κ := κ) (v := v) (W := W) (ω := ω) (a := a) (gl := gl) (gr := gr) (n := n) hl hL
  have e4 := coarseD_EnW (b := 1) (κ := κ) (l := l) (v := v) (W := W) (ω := ω) (a := a) (gl := gl) (gr := gr) (n := n)
  have e5 := coarseD_EnS (b := 1) (κ := κ) (l := l) (v := v) (W := W) (ω := ω) (a := a) (gl := gl) (gr := gr) (n := n) le_rfl
  have e6 := coarseD_EnK (b := 1) (κ := κ) (v := v) (W := W) (ω := ω) (a := a) (gl := gl) (gr := gr) (n := n) hl hL h3
  have hα : (0 : ℝ) ≤ alpha0 := by unfold alpha0; norm_num
  rw [e5, e6, mul_zero, add_zero, add_zero] at h
  refine h.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · exact mul_le_mul_of_nonneg_left (add_le_add e1 (mul_le_mul_of_nonneg_left e2 hα)) (by positivity)
  · refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left e3 hw.le) ?_) (by positivity)
    exact le_refl _
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e4 (by positivity)) (by positivity)

end SquareTJ.Large31
