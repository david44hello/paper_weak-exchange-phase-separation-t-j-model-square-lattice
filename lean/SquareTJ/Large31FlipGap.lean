-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31FillInt
public import SquareTJ.Large31FlipGaps
import Mathlib

/-!
# Equation (3.8) for the flipped-spin mean `m^a_B(y)` (`SquareTJ.Large31FlipGap`)

Proves `flipGapSum : FlipGapSum` (Step 2 of Theorem 3.1).
For two sites `z` and `z' = z + r e_a` in one cell, both isolated (distance 1) and unflipped,
we decompose `meanM(z') - meanM(z)` using the identity
  `meanM(y) = amplAt(ω + y, y - e_a) + dipM(y) / 2`
(and `meanM(y) = amplAt(ω + y, y + e_a) - dipM(y) / 2` at `r = 1`),
splitting the difference of amplitudes into one spin exchange (`flipT`, bounded by `loopG`)
and one long hop of the hole with fixed flipped spin (`label_long_hop` + `shift_le`, bounded by `long_hopG`),
plus two dipoles (`dipM`, bounded by `long_hopG` at offset `2 e_a`).
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
  card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open MeasureTheory
open scoped BigOperators

section Helpers

variable [Mesh] {L : ℕ} [NeZero L]

private lemma memLp_amplAt_addFlip (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (hg : IsHoleFamily Y g) (y x : T2 L) :
    MemLp (fun ω => amplAt l v Y g (addFlip l v ω y) x) 2 (allMeasure (T2 L) (T2 L)) := by
  have hm : Measurable fun ω => amplAt l v Y g (addFlip l v ω y) x :=
    (measurable_amplAt l v Y g x).comp (measurable_addFlip l v y)
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
    ((integrable_amplAt l v Y g hg x).2.2 y)

/-- `meanM` is square-integrable over the label measure at every site. -/
lemma memLp_meanM (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (hg : IsHoleFamily Y g) (a : Fin 2) (y : T2 L) :
    MemLp (fun ω => meanM l v Y g ω a y) 2 (allMeasure (T2 L) (T2 L)) := by
  have heq : (fun ω => meanM l v Y g ω a y) =
      fun ω => (2 : ℂ)⁻¹ * (amplAt l v Y g (addFlip l v ω y) (y + ee a) +
        amplAt l v Y g (addFlip l v ω y) (y - ee a)) := by
    funext ω; unfold meanM; ring
  rw [heq]
  exact ((memLp_amplAt_addFlip l v Y g hg y (y + ee a)).add
    (memLp_amplAt_addFlip l v Y g hg y (y - ee a))).const_mul (2 : ℂ)⁻¹

private lemma meanM_eq_sub_add_dip (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) (a : Fin 2) (y : T2 L) :
    meanM l v Y g ω a y = amplAt l v Y g (addFlip l v ω y) (y - ee a) + dipM l v Y g ω a y / 2 := by
  unfold meanM dipM; ring

private lemma meanM_eq_add_sub_dip (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) (a : Fin 2) (y : T2 L) :
    meanM l v Y g ω a y = amplAt l v Y g (addFlip l v ω y) (y + ee a) - dipM l v Y g ω a y / 2 := by
  unfold meanM dipM; ring

omit [Mesh] in
private lemma norm_sq_sum4_le (a b c d : ℂ) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h1 : ‖a + b + c + d‖ ≤ (‖a‖ + ‖b‖) + (‖c‖ + ‖d‖) := by
    calc ‖a + b + c + d‖ ≤ ‖a + b + c‖ + ‖d‖ := norm_add_le _ _
      _ ≤ ‖a + b‖ + ‖c‖ + ‖d‖ := by linarith [norm_add_le (a + b) c]
      _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by linarith [norm_add_le a b]
      _ = (‖a‖ + ‖b‖) + (‖c‖ + ‖d‖) := by ring
  have h2 : ‖a + b + c + d‖ ^ 2 ≤ ((‖a‖ + ‖b‖) + (‖c‖ + ‖d‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖c‖ - ‖d‖),
    sq_nonneg ((‖a‖ + ‖b‖) - (‖c‖ + ‖d‖))]

omit [Mesh] [NeZero L] in
private lemma near2_add_ee (a : Fin 2) (x : T2 L) : Near (2 * 1) x (x + ee a) := by
  refine ⟨Pi.single a 1, fun j => ?_, ?_⟩
  · by_cases hj : j = a <;> simp [hj]
  · funext j; by_cases hj : j = a <;> simp [ee, hj]

omit [Mesh] [NeZero L] in
private lemma near2_sub_ee (a : Fin 2) (x : T2 L) : Near (2 * 1) x (x - ee a) := by
  refine ⟨Pi.single a (-1), fun j => ?_, ?_⟩
  · by_cases hj : j = a <;> simp [hj]
  · funext j; by_cases hj : j = a <;> simp [ee, hj, sub_eq_add_neg]

omit [Mesh] [NeZero L] in
private lemma near2_self (x : T2 L) : Near (2 * 1) x x := by
  refine ⟨0, fun _ => by simp, by funext j; simp⟩

omit [NeZero L] in
private lemma isolated1_props {l : ℕ} {v : T2 L} {Y : Finset (T2 L)}
    {ω : T2 L → Label (T2 L)} {a : Fin 2} {x : T2 L} (h : Isolated 1 l v Y ω x)
    (hL : 4 ≤ L) :
    cellIdx l v (x + ee a) = cellIdx l v x ∧
    cellIdx l v (x - ee a) = cellIdx l v x ∧
    x ∉ Y ∧ x + ee a ∉ Y ∧ x - ee a ∉ Y ∧
    ¬Flipped l v ω (x + ee a) ∧ ¬Flipped l v ω (x - ee a) := by
  have h0 := h x (near2_self x)
  have hp := h (x + ee a) (near2_add_ee a x)
  have hm := h (x - ee a) (near2_sub_ee a x)
  have : Fact (1 < L) := ⟨by omega⟩
  have hee : (ee a : T2 L) ≠ 0 := by
    intro h1; have := congrFun h1 a; simp [ee] at this
  have hne1 : x + ee a ≠ x := by simp [hee]
  have hne2 : x - ee a ≠ x := by
    intro h1
    apply hee
    have h2 : x - ee a + ee a = x + ee a := congrArg (· + ee a) h1
    rw [sub_add_cancel] at h2
    exact (add_left_cancel (h2.symm.trans (add_zero x).symm))
  exact ⟨hp.1, hm.1, h0.2.1, hp.2.1, hm.2.1, hp.2.2 hne1, hm.2.2 hne2⟩

omit [Mesh] [NeZero L] in
private lemma single_int_ne_zero {a : Fin 2} {m : ℤ} (hL : (|m| : ℤ) < L) (hm : m ≠ 0) :
    (Pi.single a (m : ZMod L) : T2 L) ≠ 0 := by
  intro h
  have h1 : (m : ZMod L) = 0 := by simpa using congrFun h a
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  have h2 : L ∣ m.natAbs := Int.natCast_dvd.mp h1
  have h3 : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  have h4 : L ≤ m.natAbs := Nat.le_of_dvd h3 h2
  have h5 : (m.natAbs : ℤ) = |m| := Int.natCast_natAbs m
  omega

open Classical in
/-- Pointwise dip term at a single site `s`. -/
def dipSite (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (a : Fin 2) (s : T2 L) (ω : T2 L → Label (T2 L)) : ℝ :=
  if ¬Flipped l v ω s ∧ cellIdx l v (s + ee a) = cellIdx l v s ∧
      cellIdx l v (s - ee a) = cellIdx l v s ∧
      ¬Flipped l v ω (s + ee a) ∧ ¬Flipped l v ω (s - ee a) then
    ‖dipM l v Y g ω a s‖ ^ 2 else 0

open Classical in
private lemma integral_dipSite (hL : 2 ≤ L) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (hg : IsHoleFamily Y g) (s : T2 L) :
    Integrable (dipSite l v Y g a s) (allMeasure _ _) ∧
    ∫ ω, dipSite l v Y g a s ω ∂allMeasure _ _ ≤
      sqn (HubbardPlane.longHop g (s - ee a) (s + ee a)) := by
  have : Fact (1 < L) := ⟨by omega⟩
  have hee : (ee a : T2 L) ≠ 0 := by
    intro h; have := congrFun h a; simp [ee] at this
  by_cases hc : cellIdx l v (s + ee a) = cellIdx l v s ∧ cellIdx l v (s - ee a) = cellIdx l v s
  · obtain ⟨h1, h2⟩ := label_long_hop l v Y g hg (s - ee a) (s + ee a) (hc.2.trans hc.1.symm)
    obtain ⟨h3, h4⟩ := shift_le l v s
      (fun ω => if ¬Flipped l v ω (s - ee a) ∧ ¬Flipped l v ω (s + ee a) then
        ‖amplAt l v Y g ω (s + ee a) - amplAt l v Y g ω (s - ee a)‖ ^ 2 else 0)
      (fun ω => by split_ifs <;> positivity) h1
    have e1 : s - ee a ≠ s := by
      intro h
      apply hee
      have h' : s - ee a + ee a = s + ee a := congrArg (· + ee a) h
      rw [sub_add_cancel] at h'
      exact add_left_cancel (h'.symm.trans (add_zero s).symm)
    have e2 : s + ee a ≠ s := by simp [hee]
    have heq : dipSite l v Y g a s = fun ω => if ¬Flipped l v ω s then
        (if ¬Flipped l v (addFlip l v ω s) (s - ee a) ∧ ¬Flipped l v (addFlip l v ω s) (s + ee a) then
          ‖amplAt l v Y g (addFlip l v ω s) (s + ee a) - amplAt l v Y g (addFlip l v ω s) (s - ee a)‖ ^ 2 else 0)
        else 0 := by
      funext ω
      unfold dipSite dipM
      simp only [flipped_addFlip_of_ne l v ω e1, flipped_addFlip_of_ne l v ω e2, hc.1, hc.2, true_and]
      by_cases q1 : Flipped l v ω s <;> by_cases q2 : Flipped l v ω (s + ee a) <;>
        by_cases q3 : Flipped l v ω (s - ee a) <;> simp [q1, q2, q3]
    rw [heq]
    exact ⟨h3, h4.trans h2⟩
  · have heq : dipSite l v Y g a s = fun _ => 0 := by
      funext ω; unfold dipSite; exact ite_eq_right fun h => hc ⟨h.2.1, h.2.2.1⟩
    rw [heq, integral_zero]
    exact ⟨integrable_zero _ _ _, sqnG_nonneg _⟩

open Classical in
/-- Hop of the hole from `x` to `y` in the same cell with a fixed flipped spin at `z` (`z ≠ x, y`). -/
def shiftedHopT (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (z x y : T2 L) (ω : T2 L → Label (T2 L)) : ℝ :=
  if cellIdx l v x = cellIdx l v y ∧ ¬Flipped l v ω z ∧ ¬Flipped l v ω x ∧ ¬Flipped l v ω y then
    ‖amplAt l v Y g (addFlip l v ω z) y - amplAt l v Y g (addFlip l v ω z) x‖ ^ 2 else 0

open Classical in
private lemma integral_shiftedHopT (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (hg : IsHoleFamily Y g) (z x y : T2 L)
    (hxz : x ≠ z) (hyz : y ≠ z) :
    Integrable (shiftedHopT l v Y g z x y) (allMeasure _ _) ∧
    ∫ ω, shiftedHopT l v Y g z x y ω ∂allMeasure _ _ ≤
      sqn (HubbardPlane.longHop g x y) := by
  by_cases hc : cellIdx l v x = cellIdx l v y
  · obtain ⟨h1, h2⟩ := label_long_hop l v Y g hg x y hc
    obtain ⟨h3, h4⟩ := shift_le l v z
      (fun ω => if ¬Flipped l v ω x ∧ ¬Flipped l v ω y then
        ‖amplAt l v Y g ω y - amplAt l v Y g ω x‖ ^ 2 else 0)
      (fun ω => by split_ifs <;> positivity) h1
    have heq : shiftedHopT l v Y g z x y = fun ω => if ¬Flipped l v ω z then
        (if ¬Flipped l v (addFlip l v ω z) x ∧ ¬Flipped l v (addFlip l v ω z) y then
          ‖amplAt l v Y g (addFlip l v ω z) y - amplAt l v Y g (addFlip l v ω z) x‖ ^ 2 else 0)
        else 0 := by
      funext ω
      unfold shiftedHopT
      simp only [flipped_addFlip_of_ne l v ω hxz, flipped_addFlip_of_ne l v ω hyz, hc, true_and]
      by_cases q1 : Flipped l v ω z <;> by_cases q2 : Flipped l v ω x <;>
        by_cases q3 : Flipped l v ω y <;> simp [q1, q2, q3]
    rw [heq]
    exact ⟨h3, h4.trans h2⟩
  · have heq : shiftedHopT l v Y g z x y = fun _ => 0 := by
      funext ω; unfold shiftedHopT; exact ite_eq_right fun h => hc h.1
    rw [heq, integral_zero]
    exact ⟨integrable_zero _ _ _, sqnG_nonneg _⟩

open Classical in
/-- The combined flip-difference integrand for `z` and `z + r e_a`. -/
def flipLineT (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (a : Fin 2) (r : ℤ) (z : T2 L) (ω : T2 L → Label (T2 L)) : ℝ :=
  if r = 0 then 0 else
  if r = 1 then
    4 * (flipT l v Y g (Pi.single a (-1)) (Pi.single a (-2)) (z + Pi.single a (2 : ZMod L)) ω +
      shiftedHopT l v Y g z (z - ee a) (z + Pi.single a (2 : ZMod L)) ω +
      dipSite l v Y g a (z + ee a) ω + dipSite l v Y g a z ω)
  else
    4 * (flipT l v Y g (Pi.single a 1) (Pi.single a (1 - r)) (z + Pi.single a ((r - 1 : ℤ) : ZMod L)) ω +
      shiftedHopT l v Y g z (z - ee a) (z + Pi.single a ((r - 1 : ℤ) : ZMod L)) ω +
      dipSite l v Y g a (z + Pi.single a (r : ZMod L)) ω + dipSite l v Y g a z ω)

omit [Mesh] [NeZero L] in
private lemma cast_single_int (a : Fin 2) (m : ℤ) :
    (fun j : Fin 2 => (((Pi.single a m : Fin 2 → ℤ) j : ℤ) : ZMod L)) =
      (Pi.single a (m : ZMod L) : T2 L) := by
  funext j
  by_cases hj : j = a
  · subst hj; simp
  · simp [Pi.single_eq_of_ne hj]

open Classical in
/-- Pointwise domination of `diffT` for `meanM` by `flipLineT`. -/
lemma diffT_meanM_le {l : ℕ} (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (a : Fin 2) (r : ℤ) (z : T2 L) (bad : T2 L → Prop) (ω : T2 L → Label (T2 L))
    (hL : (|r| : ℤ) + 3 < L)
    (hbad : ∀ x, ¬bad x → Isolated 1 l v Y ω x ∧ ¬Flipped l v ω x) :
    diffT l v a bad (meanM l v Y g ω a) z r ≤ flipLineT l v Y g a r z ω := by
  have habs0 : 0 ≤ |r| := abs_nonneg r
  have hL4 : 4 ≤ L := by omega
  have hnn : 0 ≤ flipLineT l v Y g a r z ω := by
    unfold flipLineT flipT shiftedHopT dipSite
    split_ifs <;> positivity
  by_cases hr0 : r = 0
  · subst hr0
    unfold diffT flipLineT
    simp
  unfold diffT
  by_cases hc : cellIdx l v z = cellIdx l v (z + Pi.single a (r : ZMod L)) ∧
      ¬bad z ∧ ¬bad (z + Pi.single a (r : ZMod L))
  swap
  · rw [ite_eq_right hc]; exact hnn
  rw [ite_eq_left hc]
  set z' : T2 L := z + Pi.single a (r : ZMod L) with hz'
  obtain ⟨hcz, hbz, hbz'⟩ := hc
  obtain ⟨hiz, hfz⟩ := hbad z hbz
  obtain ⟨hiz', hfz'⟩ := hbad z' hbz'
  obtain ⟨czp, czm, hzY, hzpY, hzmY, hfzp, hfzm⟩ := isolated1_props (a := a) hiz hL4
  obtain ⟨czp', czm', hzY', hzpY', hzmY', hfzp', hfzm'⟩ := isolated1_props (a := a) hiz' hL4
  have hdip_z : ‖dipM l v Y g ω a z / 2‖ ^ 2 ≤ dipSite l v Y g a z ω := by
    unfold dipSite
    rw [ite_eq_left ⟨hfz, czp, czm, hfzp, hfzm⟩, norm_div, Complex.norm_ofNat, div_pow]
    nlinarith [sq_nonneg ‖dipM l v Y g ω a z‖]
  have hdip_z' : ‖dipM l v Y g ω a z' / 2‖ ^ 2 ≤ dipSite l v Y g a z' ω := by
    unfold dipSite
    rw [ite_eq_left ⟨hfz', czp', czm', hfzp', hfzm'⟩, norm_div, Complex.norm_ofNat, div_pow]
    nlinarith [sq_nonneg ‖dipM l v Y g ω a z'‖]
  unfold flipLineT
  rw [ite_eq_right hr0]
  by_cases hr1 : r = 1
  · subst hr1
    rw [ite_eq_left rfl]
    have ez' : z' = z + ee a := by simp [hz', ee]
    set x : T2 L := z + Pi.single a (2 : ZMod L) with hx
    have ex1 : z' + ee a = x := by
      rw [ez', hx, add_assoc, ee, ← Pi.single_add]; norm_num
    have ex_u : x + (fun j => (((Pi.single a (-1) : Fin 2 → ℤ) j : ℤ) : ZMod L)) = z' := by
      rw [cast_single_int, hx, ez', ee, add_assoc, ← Pi.single_add]; norm_num
    have ex_u' : x + (fun j => (((Pi.single a (-2) : Fin 2 → ℤ) j : ℤ) : ZMod L)) = z := by
      rw [cast_single_int, hx, add_assoc, ← Pi.single_add]; simp
    have hsplit : meanM l v Y g ω a z' - meanM l v Y g ω a z =
        (amplAt l v Y g (addFlip l v ω z') x - amplAt l v Y g (addFlip l v ω z) x) +
        (amplAt l v Y g (addFlip l v ω z) x - amplAt l v Y g (addFlip l v ω z) (z - ee a)) +
        (-(dipM l v Y g ω a z' / 2)) + (-(dipM l v Y g ω a z / 2)) := by
      rw [meanM_eq_add_sub_dip, meanM_eq_sub_add_dip, ex1]; ring
    rw [hsplit]
    refine (norm_sq_sum4_le _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have ht1 : ‖amplAt l v Y g (addFlip l v ω z') x - amplAt l v Y g (addFlip l v ω z) x‖ ^ 2 ≤
        flipT l v Y g (Pi.single a (-1)) (Pi.single a (-2)) x ω := by
      unfold flipT
      rw [ex_u, ex_u']
      have hne1 : z' ≠ x := by
        intro h
        apply single_int_ne_zero (L := L) (a := a) (m := 1) (by norm_num; omega) (by norm_num)
        have : x - z' = 0 := sub_eq_zero.mpr h.symm
        rw [← ex1, add_sub_cancel_left] at this
        simpa [ee] using this
      have hne2 : z ≠ x := by
        intro h
        apply single_int_ne_zero (L := L) (a := a) (m := 2) (by norm_num; omega) (by norm_num)
        have : x - z = 0 := sub_eq_zero.mpr h.symm
        rw [hx, add_sub_cancel_left] at this
        simpa using this
      rw [ite_eq_left ⟨hcz.symm, by simp [hne1, hzY'], by simp [hne2, hzY]⟩,
        ite_eq_left ⟨hfz', hfz⟩]
    have ht2 : ‖amplAt l v Y g (addFlip l v ω z) x - amplAt l v Y g (addFlip l v ω z) (z - ee a)‖ ^ 2 ≤
        shiftedHopT l v Y g z (z - ee a) x ω := by
      unfold shiftedHopT
      rw [ite_eq_left ⟨czm.trans (hcz.trans (by rw [← ex1]; exact czp'.symm)), hfz, hfzm, by rw [← ex1]; exact hfzp'⟩]
    have ht3 : ‖-(dipM l v Y g ω a z' / 2)‖ ^ 2 ≤ dipSite l v Y g a (z + ee a) ω := by
      rw [norm_neg, ← ez']; exact hdip_z'
    have ht4 : ‖-(dipM l v Y g ω a z / 2)‖ ^ 2 ≤ dipSite l v Y g a z ω := by
      rw [norm_neg]; exact hdip_z
    linarith
  · rw [ite_eq_right hr1]
    set x : T2 L := z + Pi.single a ((r - 1 : ℤ) : ZMod L) with hx
    have ex1 : z' - ee a = x := by
      rw [hz', hx, ee, sub_eq_add_neg, add_assoc, ← Pi.single_neg, ← Pi.single_add]
      congr 2; push_cast; ring
    have ex_u : x + (fun j => (((Pi.single a 1 : Fin 2 → ℤ) j : ℤ) : ZMod L)) = z' := by
      rw [cast_single_int, hx, hz', add_assoc, ← Pi.single_add]
      congr 2; push_cast; ring
    have ex_u' : x + (fun j => (((Pi.single a (1 - r) : Fin 2 → ℤ) j : ℤ) : ZMod L)) = z := by
      rw [cast_single_int, hx, add_assoc, ← Pi.single_add]
      have : ((r - 1 : ℤ) : ZMod L) + ((1 - r : ℤ) : ZMod L) = 0 := by push_cast; ring
      rw [this, Pi.single_zero, add_zero]
    have hsplit : meanM l v Y g ω a z' - meanM l v Y g ω a z =
        (amplAt l v Y g (addFlip l v ω z') x - amplAt l v Y g (addFlip l v ω z) x) +
        (amplAt l v Y g (addFlip l v ω z) x - amplAt l v Y g (addFlip l v ω z) (z - ee a)) +
        (dipM l v Y g ω a z' / 2) + (-(dipM l v Y g ω a z / 2)) := by
      rw [meanM_eq_sub_add_dip, meanM_eq_sub_add_dip, ex1]; ring
    rw [hsplit]
    refine (norm_sq_sum4_le _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have ht1 : ‖amplAt l v Y g (addFlip l v ω z') x - amplAt l v Y g (addFlip l v ω z) x‖ ^ 2 ≤
        flipT l v Y g (Pi.single a 1) (Pi.single a (1 - r)) x ω := by
      unfold flipT
      rw [ex_u, ex_u']
      have hne1 : z' ≠ x := by
        intro h
        apply single_int_ne_zero (L := L) (a := a) (m := 1) (by norm_num; omega) (by norm_num)
        have : z' - x = 0 := sub_eq_zero.mpr h
        rw [← ex1, sub_sub_cancel] at this
        simpa [ee] using this
      have hne2 : z ≠ x := by
        intro h
        have hrabs : |r - 1| ≤ |r| + 1 := by
          have := abs_sub r 1; norm_num at this; exact this
        apply single_int_ne_zero (L := L) (a := a) (m := r - 1) (by omega) (by omega)
        have : x - z = 0 := sub_eq_zero.mpr h.symm
        rw [hx, add_sub_cancel_left] at this
        exact this
      rw [ite_eq_left ⟨hcz.symm, by simp [hne1, hzY'], by simp [hne2, hzY]⟩,
        ite_eq_left ⟨hfz', hfz⟩]
    have ht2 : ‖amplAt l v Y g (addFlip l v ω z) x - amplAt l v Y g (addFlip l v ω z) (z - ee a)‖ ^ 2 ≤
        shiftedHopT l v Y g z (z - ee a) x ω := by
      unfold shiftedHopT
      rw [ite_eq_left ⟨czm.trans (hcz.trans (by rw [← ex1]; exact czm'.symm)), hfz, hfzm, by rw [← ex1]; exact hfzm'⟩]
    have ht4 : ‖-(dipM l v Y g ω a z / 2)‖ ^ 2 ≤ dipSite l v Y g a z ω := by
      rw [norm_neg]; exact hdip_z
    linarith

open Classical in
/-- Integral bound for `flipLineT` for one `(v, Y, a, r, z)`. -/
lemma integral_flipLineT {l : ℕ} (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (hg : IsHoleFamily Y g) (a : Fin 2) (r : ℤ) (z : T2 L) (hL : (|r| : ℤ) + 3 < L) :
    Integrable (flipLineT l v Y g a r z) (allMeasure _ _) ∧
    ∫ ω, flipLineT l v Y g a r z ω ∂allMeasure _ _ ≤
      if r = 0 then 0 else
      if r = 1 then
        4 * (4 * (if (z + ee a) ∉ insert (z + Pi.single a (2 : ZMod L)) Y ∧
              z ∉ insert (z + Pi.single a (2 : ZMod L)) Y then
            pairE (z + ee a) z (g (z + Pi.single a (2 : ZMod L))) else 0) +
          sqn (HubbardPlane.longHop g (z - ee a) (z + Pi.single a (2 : ZMod L))) +
          sqn (HubbardPlane.longHop g ((z + ee a) - ee a) ((z + ee a) + ee a)) +
          sqn (HubbardPlane.longHop g (z - ee a) (z + ee a)))
      else
        4 * (4 * (if (z + Pi.single a (r : ZMod L)) ∉ insert (z + Pi.single a ((r - 1 : ℤ) : ZMod L)) Y ∧
              z ∉ insert (z + Pi.single a ((r - 1 : ℤ) : ZMod L)) Y then
            pairE (z + Pi.single a (r : ZMod L)) z (g (z + Pi.single a ((r - 1 : ℤ) : ZMod L))) else 0) +
          sqn (HubbardPlane.longHop g (z - ee a) (z + Pi.single a ((r - 1 : ℤ) : ZMod L))) +
          sqn (HubbardPlane.longHop g ((z + Pi.single a (r : ZMod L)) - ee a)
            ((z + Pi.single a (r : ZMod L)) + ee a)) +
          sqn (HubbardPlane.longHop g (z - ee a) (z + ee a))) := by
  have habs0 : 0 ≤ |r| := abs_nonneg r
  have hL2 : 2 ≤ L := by omega
  have hne_m : z - ee a ≠ z := by
    intro h
    apply single_int_ne_zero (L := L) (a := a) (m := 1) (by norm_num; omega) (by norm_num)
    have : z - (z - ee a) = 0 := sub_eq_zero.mpr h.symm
    simpa [ee] using this
  by_cases hr0 : r = 0
  · subst hr0; unfold flipLineT; simp
  by_cases hr1 : r = 1
  · subst hr1
    unfold flipLineT
    simp only [one_ne_zero, ↓reduceIte]
    set x : T2 L := z + Pi.single a (2 : ZMod L)
    have hne_x : x ≠ z := by
      intro h
      apply single_int_ne_zero (L := L) (a := a) (m := 2) (by norm_num; omega) (by norm_num)
      have : x - z = 0 := sub_eq_zero.mpr h
      simpa [x] using this
    obtain ⟨i1, b1⟩ := integral_flipT l v Y g hg (Pi.single a (-1)) (Pi.single a (-2)) x
    obtain ⟨i2, b2⟩ := integral_shiftedHopT l v Y g hg z (z - ee a) x hne_m hne_x
    obtain ⟨i3, b3⟩ := integral_dipSite hL2 l v Y g a hg (z + ee a)
    obtain ⟨i4, b4⟩ := integral_dipSite hL2 l v Y g a hg z
    have ex_u : x + (fun j => (((Pi.single a (-1) : Fin 2 → ℤ) j : ℤ) : ZMod L)) = z + ee a := by
      rw [cast_single_int]; simp only [x, ee, add_assoc, ← Pi.single_add]; norm_num
    have ex_u' : x + (fun j => (((Pi.single a (-2) : Fin 2 → ℤ) j : ℤ) : ZMod L)) = z := by
      rw [cast_single_int]; simp only [x, add_assoc, ← Pi.single_add]; simp
    rw [ex_u, ex_u'] at b1
    have i12 : Integrable (fun ω => flipT l v Y g (Pi.single a (-1)) (Pi.single a (-2)) x ω +
        shiftedHopT l v Y g z (z - ee a) x ω) (allMeasure _ _) := i1.add i2
    have i123 : Integrable (fun ω => flipT l v Y g (Pi.single a (-1)) (Pi.single a (-2)) x ω +
        shiftedHopT l v Y g z (z - ee a) x ω + dipSite l v Y g a (z + ee a) ω) (allMeasure _ _) := i12.add i3
    have i1234 : Integrable (fun ω => flipT l v Y g (Pi.single a (-1)) (Pi.single a (-2)) x ω +
        shiftedHopT l v Y g z (z - ee a) x ω + dipSite l v Y g a (z + ee a) ω +
        dipSite l v Y g a z ω) (allMeasure _ _) := i123.add i4
    refine ⟨i1234.const_mul 4, ?_⟩
    rw [integral_const_mul, integral_add i123 i4, integral_add i12 i3, integral_add i1 i2]
    linarith
  · unfold flipLineT
    simp only [ite_eq_right hr0, ite_eq_right hr1]
    set x : T2 L := z + Pi.single a ((r - 1 : ℤ) : ZMod L)
    have hne_x : x ≠ z := by
      intro h
      have hrabs : |r - 1| ≤ |r| + 1 := by
        have := abs_sub r 1; norm_num at this; exact this
      apply single_int_ne_zero (L := L) (a := a) (m := r - 1) (by omega) (by omega)
      have : x - z = 0 := sub_eq_zero.mpr h
      simpa [x] using this
    obtain ⟨i1, b1⟩ := integral_flipT l v Y g hg (Pi.single a 1) (Pi.single a (1 - r)) x
    obtain ⟨i2, b2⟩ := integral_shiftedHopT l v Y g hg z (z - ee a) x hne_m hne_x
    obtain ⟨i3, b3⟩ := integral_dipSite hL2 l v Y g a hg (z + Pi.single a (r : ZMod L))
    obtain ⟨i4, b4⟩ := integral_dipSite hL2 l v Y g a hg z
    have ex_u : x + (fun j => (((Pi.single a 1 : Fin 2 → ℤ) j : ℤ) : ZMod L)) =
        z + Pi.single a (r : ZMod L) := by
      rw [cast_single_int]; simp only [x, add_assoc, ← Pi.single_add]
      congr 2; push_cast; ring
    have ex_u' : x + (fun j => (((Pi.single a (1 - r) : Fin 2 → ℤ) j : ℤ) : ZMod L)) = z := by
      rw [cast_single_int]; simp only [x, add_assoc, ← Pi.single_add]
      have : ((r - 1 : ℤ) : ZMod L) + ((1 - r : ℤ) : ZMod L) = 0 := by push_cast; ring
      rw [this, Pi.single_zero, add_zero]
    rw [ex_u, ex_u'] at b1
    have i12 : Integrable (fun ω => flipT l v Y g (Pi.single a 1) (Pi.single a (1 - r)) x ω +
        shiftedHopT l v Y g z (z - ee a) x ω) (allMeasure _ _) := i1.add i2
    have i123 : Integrable (fun ω => flipT l v Y g (Pi.single a 1) (Pi.single a (1 - r)) x ω +
        shiftedHopT l v Y g z (z - ee a) x ω + dipSite l v Y g a (z + Pi.single a (r : ZMod L)) ω)
        (allMeasure _ _) := i12.add i3
    have i1234 : Integrable (fun ω => flipT l v Y g (Pi.single a 1) (Pi.single a (1 - r)) x ω +
        shiftedHopT l v Y g z (z - ee a) x ω + dipSite l v Y g a (z + Pi.single a (r : ZMod L)) ω +
        dipSite l v Y g a z ω) (allMeasure _ _) := i123.add i4
    refine ⟨i1234.const_mul 4, ?_⟩
    rw [integral_const_mul, integral_add i123 i4, integral_add i12 i3, integral_add i1 i2]
    linarith

open Classical in
/-- Upper bound integrand for `flipLineT` depending only on `(Y, r, z)`. -/
private def flipLineB (a : Fin 2) (f : Fam L) (Y : Finset (T2 L)) (r : ℤ) (z : T2 L) : ℝ :=
  if r = 0 then 0 else
  if r = 1 then
    4 * (4 * (if (z + ee a) ∉ insert (z + Pi.single a (2 : ZMod L)) Y ∧
          z ∉ insert (z + Pi.single a (2 : ZMod L)) Y then
        pairE (z + ee a) z (f Y (z + Pi.single a (2 : ZMod L))) else 0) +
      sqn (HubbardPlane.longHop (f Y) (z - ee a) (z + Pi.single a (2 : ZMod L))) +
      sqn (HubbardPlane.longHop (f Y) ((z + ee a) - ee a) ((z + ee a) + ee a)) +
      sqn (HubbardPlane.longHop (f Y) (z - ee a) (z + ee a)))
  else
    4 * (4 * (if (z + Pi.single a (r : ZMod L)) ∉ insert (z + Pi.single a ((r - 1 : ℤ) : ZMod L)) Y ∧
          z ∉ insert (z + Pi.single a ((r - 1 : ℤ) : ZMod L)) Y then
        pairE (z + Pi.single a (r : ZMod L)) z (f Y (z + Pi.single a ((r - 1 : ℤ) : ZMod L))) else 0) +
      sqn (HubbardPlane.longHop (f Y) (z - ee a) (z + Pi.single a ((r - 1 : ℤ) : ZMod L))) +
      sqn (HubbardPlane.longHop (f Y) ((z + Pi.single a (r : ZMod L)) - ee a)
        ((z + Pi.single a (r : ZMod L)) + ee a)) +
      sqn (HubbardPlane.longHop (f Y) (z - ee a) (z + ee a)))

omit [Mesh] in
private lemma flipLineB_nonneg (a : Fin 2) (f : Fam L) (Y : Finset (T2 L)) (r : ℤ) (z : T2 L) :
    0 ≤ flipLineB a f Y r z := by
  classical
  unfold flipLineB
  by_cases h0 : r = 0
  · rw [ite_eq_left h0]
  rw [ite_eq_right h0]
  by_cases h1 : r = 1
  · rw [ite_eq_left h1]
    have hp : 0 ≤ if (z + ee a) ∉ insert (z + Pi.single a (2 : ZMod L)) Y ∧
        z ∉ insert (z + Pi.single a (2 : ZMod L)) Y then
      pairE (z + ee a) z (f Y (z + Pi.single a (2 : ZMod L))) else 0 := by
      split_ifs
      · exact HubbardPlane.walk_pairE_nonneg _ _ _
      · exact le_rfl
    have hs1 := sqnG_nonneg (HubbardPlane.longHop (f Y) (z - ee a) (z + Pi.single a (2 : ZMod L)))
    have hs2 := sqnG_nonneg (HubbardPlane.longHop (f Y) ((z + ee a) - ee a) ((z + ee a) + ee a))
    have hs3 := sqnG_nonneg (HubbardPlane.longHop (f Y) (z - ee a) (z + ee a))
    linarith
  · rw [ite_eq_right h1]
    have hp : 0 ≤ if (z + Pi.single a (r : ZMod L)) ∉ insert (z + Pi.single a ((r - 1 : ℤ) : ZMod L)) Y ∧
        z ∉ insert (z + Pi.single a ((r - 1 : ℤ) : ZMod L)) Y then
      pairE (z + Pi.single a (r : ZMod L)) z (f Y (z + Pi.single a ((r - 1 : ℤ) : ZMod L))) else 0 := by
      split_ifs
      · exact HubbardPlane.walk_pairE_nonneg _ _ _
      · exact le_rfl
    have hs1 := sqnG_nonneg (HubbardPlane.longHop (f Y) (z - ee a) (z + Pi.single a ((r - 1 : ℤ) : ZMod L)))
    have hs2 := sqnG_nonneg (HubbardPlane.longHop (f Y) ((z + Pi.single a (r : ZMod L)) - ee a)
      ((z + Pi.single a (r : ZMod L)) + ee a))
    have hs3 := sqnG_nonneg (HubbardPlane.longHop (f Y) (z - ee a) (z + ee a))
    linarith

omit [Mesh] in
private lemma flipLineB_sum_le {C1 C2 : ℝ} (hC1 : 0 < C1) (hC2 : 0 < C2)
    (Hloop : ∀ (L : ℕ) [NeZero L] (b : ℕ) (x : T2 L → T2 L → ℝ) (f : Fam L) (u u' : Fin 2 → ℤ),
      1 ≤ b → C1 * b ≤ L → (∀ Y, IsHoleFamily Y (f Y)) → (∀ j, |u j| ≤ b) → (∀ j, |u' j| ≤ b) →
      u ≠ 0 → u' ≠ 0 → u ≠ u' →
      ∑ Y : Finset (T2 L), ∑ x : T2 L,
        (if x + (fun j => (u j : ZMod L)) ∉ insert x Y ∧ x + (fun j => (u' j : ZMod L)) ∉ insert x Y then
          pairE (x + fun j => (u j : ZMod L)) (x + fun j => (u' j : ZMod L)) (f Y x) else 0) ≤
        C1 * (b : ℝ) ^ 2 * kinG f)
    (Hhop : ∀ (L : ℕ) [NeZero L] (b : ℕ) (x : T2 L → T2 L → ℝ) (f : Fam L) (u : Fin 2 → ℤ),
      1 ≤ b → C2 * b ≤ L → (∀ Y, IsHoleFamily Y (f Y)) → (∀ j, |u j| ≤ b) →
      ∑ Y : Finset (T2 L), ∑ x : T2 L,
        sqn (HubbardPlane.longHop (f Y) x (x + fun j => (u j : ZMod L))) ≤ C2 * (b : ℝ) ^ 2 * kinG f)
    (ρ : ℕ) (a : Fin 2) (f : Fam L) (r : ℤ)
    (hρ : 1 ≤ ρ) (hC1L : C1 * ((ρ + 2 : ℕ) : ℝ) ≤ L) (hC2L : C2 * ((ρ + 2 : ℕ) : ℝ) ≤ L)
    (hf : ∀ Y, IsHoleFamily Y (f Y)) (hr : |r| ≤ ρ) :
    ∑ Y : Finset (T2 L), ∑ z : T2 L, flipLineB a f Y r z ≤
      16 * (4 * C1 + C2 + 4) * ((ρ + 2 : ℕ) : ℝ) ^ 2 * kinG f := by
  classical
  have hK := kinG_nonneg f
  have hsq : 0 ≤ ((ρ + 2 : ℕ) : ℝ) ^ 2 * kinG f := by positivity
  have hhop_shift : ∀ (s : T2 L) (m : ℤ), |m| ≤ (ρ + 2 : ℕ) →
      ∑ Y : Finset (T2 L), ∑ z : T2 L,
        sqn (HubbardPlane.longHop (f Y) (z + s) ((z + s) + Pi.single a (m : ZMod L))) ≤
        C2 * ((ρ + 2 : ℕ) : ℝ) ^ 2 * kinG f := by
    intro s m hm
    have h1 := Hhop L (ρ + 2) (sg0 L) f (Pi.single a m) (by omega) hC2L hf (fun j => by
      by_cases hj : j = a
      · subst hj; rw [Pi.single_eq_same]; exact_mod_cast hm
      · rw [Pi.single_eq_of_ne hj, abs_zero]; positivity)
    rw [cast_single_int] at h1
    have h2 : ∑ Y : Finset (T2 L), ∑ z : T2 L,
        sqn (HubbardPlane.longHop (f Y) (z + s) ((z + s) + Pi.single a (m : ZMod L))) =
        ∑ Y : Finset (T2 L), ∑ x : T2 L,
          sqn (HubbardPlane.longHop (f Y) x (x + Pi.single a (m : ZMod L))) :=
      Finset.sum_congr rfl fun Y _ =>
        Fintype.sum_equiv (Equiv.addRight s) _ _ fun _ => rfl
    rw [h2]; exact h1
  have hpair_shift : ∀ (s : T2 L) (m1 m2 : ℤ),
      |m1| ≤ (ρ + 2 : ℕ) → |m2| ≤ (ρ + 2 : ℕ) → m1 ≠ 0 → m2 ≠ 0 → m1 ≠ m2 →
      ∑ Y : Finset (T2 L), ∑ z : T2 L,
        (if (z + s) + Pi.single a (m1 : ZMod L) ∉ insert (z + s) Y ∧
            (z + s) + Pi.single a (m2 : ZMod L) ∉ insert (z + s) Y then
          pairE ((z + s) + Pi.single a (m1 : ZMod L)) ((z + s) + Pi.single a (m2 : ZMod L)) (f Y (z + s))
        else 0) ≤ C1 * ((ρ + 2 : ℕ) : ℝ) ^ 2 * kinG f := by
    intro s m1 m2 hm1 hm2 h10 h20 h12
    have h1 := Hloop L (ρ + 2) (sg0 L) f (Pi.single a m1) (Pi.single a m2) (by omega) hC1L hf
      (fun j => by
        by_cases hj : j = a
        · subst hj; rw [Pi.single_eq_same]; exact_mod_cast hm1
        · rw [Pi.single_eq_of_ne hj, abs_zero]; positivity)
      (fun j => by
        by_cases hj : j = a
        · subst hj; rw [Pi.single_eq_same]; exact_mod_cast hm2
        · rw [Pi.single_eq_of_ne hj, abs_zero]; positivity)
      (fun h => h10 (by simpa using congrFun h a))
      (fun h => h20 (by simpa using congrFun h a))
      (fun h => h12 (by simpa using congrFun h a))
    rw [cast_single_int, cast_single_int] at h1
    have h2 : ∑ Y : Finset (T2 L), ∑ z : T2 L,
        (if (z + s) + Pi.single a (m1 : ZMod L) ∉ insert (z + s) Y ∧
            (z + s) + Pi.single a (m2 : ZMod L) ∉ insert (z + s) Y then
          pairE ((z + s) + Pi.single a (m1 : ZMod L)) ((z + s) + Pi.single a (m2 : ZMod L)) (f Y (z + s))
        else 0) =
        ∑ Y : Finset (T2 L), ∑ x : T2 L,
          (if x + Pi.single a (m1 : ZMod L) ∉ insert x Y ∧ x + Pi.single a (m2 : ZMod L) ∉ insert x Y then
            pairE (x + Pi.single a (m1 : ZMod L)) (x + Pi.single a (m2 : ZMod L)) (f Y x) else 0) :=
      Finset.sum_congr rfl fun Y _ =>
        Fintype.sum_equiv (Equiv.addRight s) _ _ fun _ => rfl
    rw [h2]; exact h1
  by_cases hr0 : r = 0
  · subst hr0; simp [flipLineB]; positivity
  by_cases hr1 : r = 1
  · subst hr1
    have e : ∀ Y z, flipLineB a f Y 1 z = 4 * (4 * (if (z + Pi.single a (2 : ZMod L)) + Pi.single a ((-1 : ℤ) : ZMod L) ∉
          insert (z + Pi.single a (2 : ZMod L)) Y ∧
          (z + Pi.single a (2 : ZMod L)) + Pi.single a ((-2 : ℤ) : ZMod L) ∉
            insert (z + Pi.single a (2 : ZMod L)) Y then
        pairE ((z + Pi.single a (2 : ZMod L)) + Pi.single a ((-1 : ℤ) : ZMod L))
          ((z + Pi.single a (2 : ZMod L)) + Pi.single a ((-2 : ℤ) : ZMod L))
          (f Y (z + Pi.single a (2 : ZMod L))) else 0) +
      sqn (HubbardPlane.longHop (f Y) (z + (-ee a)) ((z + (-ee a)) + Pi.single a ((3 : ℤ) : ZMod L))) +
      sqn (HubbardPlane.longHop (f Y) (z + 0) ((z + 0) + Pi.single a ((2 : ℤ) : ZMod L))) +
      sqn (HubbardPlane.longHop (f Y) (z + (-ee a)) ((z + (-ee a)) + Pi.single a ((2 : ℤ) : ZMod L)))) := by
      intro Y z
      unfold flipLineB
      simp only [one_ne_zero, ↓reduceIte]
      have a1 : (z + Pi.single a (2 : ZMod L)) + Pi.single a ((-1 : ℤ) : ZMod L) = z + ee a := by
        rw [add_assoc, ee, ← Pi.single_add]; norm_num
      have a2 : (z + Pi.single a (2 : ZMod L)) + Pi.single a ((-2 : ℤ) : ZMod L) = z := by
        rw [add_assoc, ← Pi.single_add]; simp
      have a3 : z + -ee a = z - ee a := (sub_eq_add_neg _ _).symm
      have a4 : (z + -ee a) + Pi.single a ((3 : ℤ) : ZMod L) = z + Pi.single a (2 : ZMod L) := by
        rw [ee, add_assoc, ← Pi.single_neg, ← Pi.single_add]; norm_num
      have a5 : (z + ee a) - ee a = z + 0 := by simp
      have a6 : (z + ee a) + ee a = (z + 0) + Pi.single a ((2 : ℤ) : ZMod L) := by
        rw [add_zero, add_assoc, ee, ← Pi.single_add]; norm_num
      have a7 : (z + -ee a) + Pi.single a ((2 : ℤ) : ZMod L) = z + ee a := by
        rw [ee, add_assoc, ← Pi.single_neg, ← Pi.single_add]; norm_num
      rw [a1, a2, a4, a7, a3, a6, a5]
    simp_rw [e]
    simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    have t1 := hpair_shift (Pi.single a (2 : ZMod L)) (-1) (-2)
      (by simp only [abs_neg, abs_one]; omega) (by simp)
      (by norm_num) (by norm_num) (by norm_num)
    have t2 := hhop_shift (-ee a) 3 (by simp; omega)
    have t3 := hhop_shift 0 2 (by simp)
    have t4 := hhop_shift (-ee a) 2 (by simp)
    have hcoeff : 4 * (4 * C1 + 3 * C2) ≤ 16 * (4 * C1 + C2 + 4) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff hsq
    linarith
  · have e : ∀ Y z, flipLineB a f Y r z = 4 * (4 * (if (z + Pi.single a ((r - 1 : ℤ) : ZMod L)) + Pi.single a ((1 : ℤ) : ZMod L) ∉
          insert (z + Pi.single a ((r - 1 : ℤ) : ZMod L)) Y ∧
          (z + Pi.single a ((r - 1 : ℤ) : ZMod L)) + Pi.single a ((1 - r : ℤ) : ZMod L) ∉
            insert (z + Pi.single a ((r - 1 : ℤ) : ZMod L)) Y then
        pairE ((z + Pi.single a ((r - 1 : ℤ) : ZMod L)) + Pi.single a ((1 : ℤ) : ZMod L))
          ((z + Pi.single a ((r - 1 : ℤ) : ZMod L)) + Pi.single a ((1 - r : ℤ) : ZMod L))
          (f Y (z + Pi.single a ((r - 1 : ℤ) : ZMod L))) else 0) +
      sqn (HubbardPlane.longHop (f Y) (z + (-ee a)) ((z + (-ee a)) + Pi.single a ((r : ℤ) : ZMod L))) +
      sqn (HubbardPlane.longHop (f Y) (z + (Pi.single a (r : ZMod L) - ee a))
        ((z + (Pi.single a (r : ZMod L) - ee a)) + Pi.single a ((2 : ℤ) : ZMod L))) +
      sqn (HubbardPlane.longHop (f Y) (z + (-ee a)) ((z + (-ee a)) + Pi.single a ((2 : ℤ) : ZMod L)))) := by
      intro Y z
      unfold flipLineB
      rw [ite_eq_right hr0, ite_eq_right hr1]
      have a1 : (z + Pi.single a ((r - 1 : ℤ) : ZMod L)) + Pi.single a ((1 : ℤ) : ZMod L) =
          z + Pi.single a (r : ZMod L) := by
        rw [add_assoc, ← Pi.single_add]; congr 2; push_cast; ring
      have a2 : (z + Pi.single a ((r - 1 : ℤ) : ZMod L)) + Pi.single a ((1 - r : ℤ) : ZMod L) = z := by
        rw [add_assoc, ← Pi.single_add]
        have : ((r - 1 : ℤ) : ZMod L) + ((1 - r : ℤ) : ZMod L) = 0 := by push_cast; ring
        rw [this, Pi.single_zero, add_zero]
      have a3 : z + -ee a = z - ee a := (sub_eq_add_neg _ _).symm
      have a4 : (z + -ee a) + Pi.single a (r : ZMod L) = z + Pi.single a ((r - 1 : ℤ) : ZMod L) := by
        rw [ee, add_assoc, ← Pi.single_neg, ← Pi.single_add]; congr 2; push_cast; ring
      have a5 : z + (Pi.single a (r : ZMod L) - ee a) = (z + Pi.single a (r : ZMod L)) - ee a := by
        abel
      have a6 : (z + (Pi.single a (r : ZMod L) - ee a)) + Pi.single a ((2 : ℤ) : ZMod L) =
          (z + Pi.single a (r : ZMod L)) + ee a := by
        funext j
        by_cases hj : j = a
        · subst hj; simp [ee]; ring
        · simp [ee, hj]
      have a7 : (z + -ee a) + Pi.single a ((2 : ℤ) : ZMod L) = z + ee a := by
        rw [ee, add_assoc, ← Pi.single_neg, ← Pi.single_add]; norm_num
      rw [a1, a2, a4, a7, a3, a6, a5]
    simp_rw [e]
    simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    have h1r : |1 - r| ≤ (ρ + 2 : ℕ) := by
      have := abs_sub 1 r; norm_num at this; omega
    have t1 := hpair_shift (Pi.single a ((r - 1 : ℤ) : ZMod L)) 1 (1 - r)
      (by simp only [abs_one]; omega) h1r
      (by norm_num) (by omega) (by omega)
    have t2 := hhop_shift (-ee a) r (by omega)
    have t3 := hhop_shift (Pi.single a (r : ZMod L) - ee a) 2 (by simp)
    have t4 := hhop_shift (-ee a) 2 (by simp)
    have hcoeff : 4 * (4 * C1 + 3 * C2) ≤ 16 * (4 * C1 + C2 + 4) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff hsq
    linarith

end Helpers

open Classical in
/-- Weighted mean over translations of `flipLineT`, counterpart of `gap_mean_weight`. -/
theorem flip_gap_mean_weight : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l ρ : ℕ) (a : Fin 2) (f : Fam L)
    (q : T2 L → T2 L → ℝ) (θ : ℝ), 1 ≤ ρ → C * ρ ≤ L → (∀ Y, IsHoleFamily Y (f Y)) → 0 ≤ θ →
    (∀ v z, 0 ≤ q v z) → (∀ z, ∑ v : T2 L, q v z ≤ θ * (L : ℝ) ^ 2) →
    ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ z : T2 L, q v z *
      ∑ r ∈ Finset.Icc (-(ρ : ℤ)) ρ, ∫ ω, flipLineT l v Y (f Y) a r z ω ∂allMeasure _ _ ≤
      (L : ℝ) ^ 2 * (C * θ * (ρ : ℝ) ^ 3 * kinG f) := by
  obtain ⟨C1, hC1, Hloop⟩ := loopG
  obtain ⟨C2, hC2, Hhop⟩ := long_hopG loopG
  set D : ℝ := 4 * C1 + C2 + 4 with hD
  refine ⟨1000 * D, by positivity, ?_⟩
  intro _ L _ l ρ a f q θ hρ hL hf hθ hq0 hqsum
  have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hK := kinG_nonneg f
  have hL_r : ∀ r ∈ Finset.Icc (-(ρ : ℤ)) ρ, (|r| : ℤ) + 3 < L := by
    intro r hr
    have hr' := abs_le.mpr (Finset.mem_Icc.mp hr)
    have h1 : (ρ : ℝ) + 4 ≤ (L : ℝ) := by
      have : (1000 * D : ℝ) ≥ 4000 := by unfold D; linarith
      nlinarith
    have h2 : ρ + 4 ≤ L := by exact_mod_cast h1
    omega
  have hC1L : C1 * ((ρ + 2 : ℕ) : ℝ) ≤ L := by
    have hD1 : C1 ≤ D := by unfold D; linarith
    have h3 : ((ρ + 2 : ℕ) : ℝ) ≤ 3 * (ρ : ℝ) := by push_cast; linarith
    nlinarith [mul_le_mul hD1 h3 (by positivity) (by unfold D; linarith)]
  have hC2L : C2 * ((ρ + 2 : ℕ) : ℝ) ≤ L := by
    have hD2 : C2 ≤ D := by unfold D; linarith
    have h3 : ((ρ + 2 : ℕ) : ℝ) ≤ 3 * (ρ : ℝ) := by push_cast; linarith
    nlinarith [mul_le_mul hD2 h3 (by positivity) (by unfold D; linarith)]
  have hBr : ∀ r ∈ Finset.Icc (-(ρ : ℤ)) ρ,
      ∑ Y : Finset (T2 L), ∑ z : T2 L, flipLineB a f Y r z ≤ 16 * D * ((ρ + 2 : ℕ) : ℝ) ^ 2 * kinG f :=
    fun r hr => flipLineB_sum_le hC1 hC2 Hloop Hhop ρ a f r hρ hC1L hC2L hf
      (abs_le.mpr (Finset.mem_Icc.mp hr))
  calc _ ≤ ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ z : T2 L, q v z *
        ∑ r ∈ Finset.Icc (-(ρ : ℤ)) ρ, flipLineB a f Y r z := by
        refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr =>
            (integral_flipLineT v Y (f Y) (hf Y) a r z (hL_r r hr)).2) (hq0 v z)
    _ = ∑ Y : Finset (T2 L), ∑ z : T2 L, (∑ v : T2 L, q v z) *
        ∑ r ∈ Finset.Icc (-(ρ : ℤ)) ρ, flipLineB a f Y r z := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ Y : Finset (T2 L), ∑ z : T2 L, (θ * (L : ℝ) ^ 2) *
        ∑ r ∈ Finset.Icc (-(ρ : ℤ)) ρ, flipLineB a f Y r z := by
        refine Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_right (hqsum z) (Finset.sum_nonneg fun r _ => flipLineB_nonneg a f Y r z)
    _ = θ * (L : ℝ) ^ 2 * ∑ r ∈ Finset.Icc (-(ρ : ℤ)) ρ, ∑ Y : Finset (T2 L), ∑ z : T2 L, flipLineB a f Y r z := by
        simp only [← Finset.mul_sum]
        refine congrArg _ ?_
        rw [Finset.sum_comm (s := Finset.Icc (-(ρ : ℤ)) ρ)]
        exact Finset.sum_congr rfl fun Y _ => Finset.sum_comm
    _ ≤ θ * (L : ℝ) ^ 2 * ∑ _r ∈ Finset.Icc (-(ρ : ℤ)) ρ, (16 * D * ((ρ + 2 : ℕ) : ℝ) ^ 2 * kinG f) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hBr) (by positivity)
    _ = θ * (L : ℝ) ^ 2 * ((2 * (ρ : ℝ) + 1) * (16 * D * ((ρ : ℝ) + 2) ^ 2 * kinG f)) := by
        rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
        have e : (((ρ : ℤ) + 1 - -(ρ : ℤ)).toNat : ℝ) = 2 * ρ + 1 := by
          have : ((ρ : ℤ) + 1 - -(ρ : ℤ)).toNat = 2 * ρ + 1 := by omega
          rw [this]; push_cast; ring
        rw [e]; push_cast; ring
    _ ≤ (L : ℝ) ^ 2 * (1000 * D * θ * (ρ : ℝ) ^ 3 * kinG f) := by
        have h1 : 2 * (ρ : ℝ) + 1 ≤ 3 * ρ := by linarith
        have h2 : ((ρ : ℝ) + 2) ^ 2 ≤ 9 * (ρ : ℝ) ^ 2 := by nlinarith
        have h3 : (2 * (ρ : ℝ) + 1) * (16 * D * ((ρ : ℝ) + 2) ^ 2 * kinG f) ≤
            (3 * ρ) * (16 * D * (9 * (ρ : ℝ) ^ 2) * kinG f) := by
          gcongr
        have h4 : (3 * (ρ : ℝ)) * (16 * D * (9 * (ρ : ℝ) ^ 2) * kinG f) ≤
            1000 * D * (ρ : ℝ) ^ 3 * kinG f := by
          have : 0 ≤ D * (ρ : ℝ) ^ 3 * kinG f := by positivity
          nlinarith
        have h5 := mul_le_mul_of_nonneg_left (h3.trans h4) (show 0 ≤ θ * (L : ℝ) ^ 2 by positivity)
        linarith

/-- **Step 2: Equation (3.8) for the flipped-spin mean `m^a_B(y)`.** -/
theorem flipGapSum : FlipGapSum := by
  classical
  obtain ⟨C, hC, H⟩ := flip_gap_mean_weight
  refine ⟨32 * C + 4608 * C + 40, by positivity, ?_⟩
  intro _ L _ l K a f bad hl hCL hK1 hK2 hf hbad
  refine ⟨fun v Y => integrable_jumpTotal l v a K (bad v Y) (fun ω => meanM l v Y (f Y) ω a)
    fun x => memLp_meanM l v Y (f Y) (hf Y) a x, ?_⟩
  have hl0 : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hk := kinG_nonneg f
  have hL2 : 2 * l ≤ L := by
    have : (2 : ℝ) * l ≤ L := by nlinarith
    exact_mod_cast this
  have hKpos : 1 ≤ K := by
    by_contra h
    have : K = 0 := by omega
    rw [this] at hK1; omega
  set J : ℕ → ℕ → Finset ℤ := fun k k' =>
    Finset.Icc (-((2 ^ (max k k' + 1) : ℕ) : ℤ)) ((2 ^ (max k k' + 1) : ℕ) : ℤ) with hJ
  set W : ℕ → ℕ → ℝ := fun k k' => ((2 : ℝ) ^ (max k k' + k + k'))⁻¹ with hW
  have hL_r : ∀ k ∈ Finset.range (K + 1), ∀ k' ∈ Finset.range (K + 1), ∀ r ∈ J k k', (|r| : ℤ) + 3 < L := by
    intro k hk1 k' hk2 r hr
    have hm : max k k' ≤ K := max_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk1))
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk2))
    have a1 : 2 ^ (max k k' + 1) ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have a2 : 2 ^ (K + 1) = 2 * 2 ^ K := pow_succ' _ _
    have hr' := abs_le.mpr (Finset.mem_Icc.mp hr)
    have hLbig : 32 * l + 4 ≤ L := by
      have : (32 : ℝ) * l + 4 ≤ L := by nlinarith
      exact_mod_cast this
    omega
  have h1 : ∀ v Y, ∫ ω, jumpTotal l v a K (bad v Y fun I => (ω I).2) (meanM l v Y (f Y) ω a) ∂allMeasure (T2 L) (T2 L) ≤
      36 * ∑ k ∈ Finset.range (K + 1), ∑ k' ∈ Finset.range (K + 1), W k k' *
        ∑ z : T2 L, endQ l a k k' v z * ∑ r ∈ J k k', ∫ ω, flipLineT l v Y (f Y) a r z ω ∂allMeasure (T2 L) (T2 L) := by
    intro v Y
    have hi : ∀ k ∈ Finset.range (K + 1), ∀ k' ∈ Finset.range (K + 1), ∀ r ∈ J k k', ∀ z : T2 L,
        Integrable (flipLineT l v Y (f Y) a r z) (allMeasure (T2 L) (T2 L)) :=
      fun k hk1 k' hk2 r hr z => (integral_flipLineT v Y (f Y) (hf Y) a r z (hL_r k hk1 k' hk2 r hr)).1
    have i1 : ∀ k ∈ Finset.range (K + 1), ∀ k' ∈ Finset.range (K + 1),
        Integrable (fun ω => W k k' * ∑ z : T2 L, endQ l a k k' v z *
          ∑ r ∈ J k k', flipLineT l v Y (f Y) a r z ω) (allMeasure (T2 L) (T2 L)) :=
      fun k hk1 k' hk2 => (integrable_finsetSum _ fun z _ =>
        (integrable_finsetSum _ fun r hr => hi k hk1 k' hk2 r hr z).const_mul _).const_mul _
    have i2 : Integrable (fun ω => 36 * ∑ k ∈ Finset.range (K + 1), ∑ k' ∈ Finset.range (K + 1), W k k' *
        ∑ z : T2 L, endQ l a k k' v z * ∑ r ∈ J k k', flipLineT l v Y (f Y) a r z ω)
        (allMeasure (T2 L) (T2 L)) :=
      (integrable_finsetSum _ fun k hk1 => integrable_finsetSum _ fun k' hk2 => i1 k hk1 k' hk2).const_mul _
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_) i2
      (Filter.Eventually.of_forall fun ω => ?_)).trans (le_of_eq ?_)
    · unfold jumpTotal
      refine Finset.sum_nonneg fun s _ => ?_
      split_ifs
      · exact Finset.sum_nonneg fun i _ => by positivity
      · exact le_rfl
    · refine (jumpTotal_le (by omega) hL2 hKpos (by omega) hK2 v a _ _).trans ?_
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk1 => Finset.sum_le_sum fun k' hk2 => ?_) (by norm_num)
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by positivity)
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => ?_) (endQ_nonneg _ _ _ _ _ _)
      exact diffT_meanM_le v Y (f Y) a r z _ ω (hL_r k hk1 k' hk2 r hr) (hbad v Y ω)
    · rw [integral_const_mul, integral_finsetSum _ fun k hk1 =>
        integrable_finsetSum _ fun k' hk2 => i1 k hk1 k' hk2]
      refine congrArg _ (Finset.sum_congr rfl fun k hk1 => ?_)
      rw [integral_finsetSum _ fun k' hk2 => i1 k hk1 k' hk2]
      refine Finset.sum_congr rfl fun k' hk2 => ?_
      rw [integral_const_mul, integral_finsetSum _ fun z _ =>
        (integrable_finsetSum _ fun r hr => hi k hk1 k' hk2 r hr z).const_mul _]
      refine congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
      rw [integral_const_mul, integral_finsetSum _ fun r hr => hi k hk1 k' hk2 r hr z]
  have h2 : ∀ k ∈ Finset.range (K + 1), ∀ k' ∈ Finset.range (K + 1),
      W k k' * ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ z : T2 L,
        endQ l a k k' v z * ∑ r ∈ J k k', ∫ ω, flipLineT l v Y (f Y) a r z ω ∂allMeasure (T2 L) (T2 L) ≤
      (L : ℝ) ^ 2 * (32 * C * kinG f) := by
    intro k hk1 k' hk2
    have hm : max k k' ≤ K := max_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk1))
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk2))
    have hρ : ((2 ^ (max k k' + 1) : ℕ) : ℝ) ≤ 32 * l := by
      have a1 : 2 ^ (max k k' + 1) ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have a2 : 2 ^ (K + 1) = 2 * 2 ^ K := pow_succ' _ _
      exact_mod_cast (by omega : 2 ^ (max k k' + 1) ≤ 32 * l)
    have h := H L l (2 ^ (max k k' + 1)) a f (endQ l a k k')
      (4 * 2 ^ min k k' / 2 ^ max k k') Nat.one_le_two_pow (by nlinarith) hf
      (by positivity) (fun v z => endQ_nonneg _ _ _ _ _ _) (fun z => endQ_sum (by omega) (by omega) a k k' z)
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
    have e : max k k' + k + k' = max k k' * 2 + min k k' := by
      rcases le_total k k' with h' | h'
      · rw [max_eq_right h', min_eq_left h']; omega
      · rw [max_eq_left h', min_eq_right h']; omega
    simp only [hW]
    rw [e]
    push_cast
    have pA : (2 : ℝ) ^ (max k k' + 1) = 2 ^ max k k' * 2 := pow_succ _ _
    have pB : (2 : ℝ) ^ (max k k' * 2 + min k k') = (2 ^ max k k') ^ 2 * 2 ^ min k k' := by rw [pow_add, pow_mul]
    rw [pA, pB]
    have p1 : (2 : ℝ) ^ max k k' ≠ 0 := by positivity
    have p2 : (2 : ℝ) ^ min k k' ≠ 0 := by positivity
    generalize (2 : ℝ) ^ max k k' = A at p1 ⊢
    generalize (2 : ℝ) ^ min k k' = B at p2 ⊢
    field_simp
    try ring
  have h3 := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset (T2 L))) =>
    Finset.sum_le_sum fun Y (_ : Y ∈ Finset.univ) => h1 v Y
  refine h3.trans ?_
  have e : ∑ v : T2 L, ∑ Y : Finset (T2 L), 36 * ∑ k ∈ Finset.range (K + 1), ∑ k' ∈ Finset.range (K + 1), W k k' *
        ∑ z : T2 L, endQ l a k k' v z * ∑ r ∈ J k k', ∫ ω, flipLineT l v Y (f Y) a r z ω ∂allMeasure (T2 L) (T2 L) =
      36 * ∑ k ∈ Finset.range (K + 1), ∑ k' ∈ Finset.range (K + 1), W k k' * ∑ v : T2 L, ∑ Y : Finset (T2 L),
        ∑ z : T2 L, endQ l a k k' v z * ∑ r ∈ J k k', ∫ ω, flipLineT l v Y (f Y) a r z ω ∂allMeasure (T2 L) (T2 L) := by
    simp only [← Finset.mul_sum]
    refine congrArg _ ?_
    rw [← Finset.sum_product', Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [← Finset.mul_sum, Finset.sum_product]
  rw [e]
  have h4 := Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun k' hk' => h2 k hk k' hk'
  refine (mul_le_mul_of_nonneg_left h4 (by norm_num)).trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hKpos
  have h5 : ((K : ℝ) + 1) * (K + 1) ≤ 4 * (K : ℝ) ^ 2 := by nlinarith
  push_cast
  have h6 : 0 ≤ (L : ℝ) ^ 2 * (32 * C * kinG f) := by positivity
  have h7 := mul_le_mul_of_nonneg_right h5 h6
  have h8 : 0 ≤ (L : ℝ) ^ 2 * ((32 * C + 40) * (K : ℝ) ^ 2 * kinG f) := by positivity
  nlinarith

end SquareTJ.Large31
