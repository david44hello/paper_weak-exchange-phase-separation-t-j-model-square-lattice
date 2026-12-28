-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradRow
public import HubbardPlane.Body.TorForm
import Mathlib

/-!
# Lemma 5.2 for one label: all pairs at one distance (`CrudeGradRowMain`)
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open HubbardDoping.Spin HubbardPlane HubbardPlane.Ln WeakExchange.Flex Finset
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open SquareTJ.Large31 SquareTJ.Large31.Ln SquareTJ.Large31.Ln.Dat

section Shifts
variable {L : ℕ} [NeZero L]

lemma bk_zero (a : Fin 2) (x : T2 L) : bk a x 0 = x := by simp [bk]

lemma bk_stp (a : Fin 2) (x : T2 L) (r : ℕ) : bk a (stp a x r) r = x := by simp [stp, bk]

lemma Wins.mono {a : Fin 2} {Z Z₁ Z' : Finset (T2 L)} {r W V : ℕ} (h : Wins a Z Z' r W)
    (hZ : Z₁ ⊆ Z) (hV : V ≤ W) : Wins a Z₁ Z' r V :=
  fun x hx i hi => h x (hZ hx) i (hi.trans_le hV)

/-- The shifted points of `Z`, summed. -/
lemma loc_shift (a : Fin 2) {Z Z' : Finset (T2 L)} {s : ℕ} (h : ∀ x ∈ Z, stp a x s ∈ Z')
    {f : T2 L → ℝ} (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ Z, f (stp a x s) ≤ ∑ x ∈ Z', f x := by
  classical
  have hinj : Set.InjOn (fun x => stp a x s) (Z : Set (T2 L)) := by
    intro x _ y _ hxy
    have := congrArg (fun z => bk a z s) hxy
    simpa only [bk_stp] using this
  rw [← sum_image (s := Z) (g := fun x => stp a x s) (f := f) hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => hf x
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
  exact h x hx

end Shifts

variable [Mesh] {L : ℕ} [NeZero L] {d : Dat L}

/-- The points with a good window of the size `s`. -/
theorem good_row (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (hb : 1 ≤ d.b) (hκ : 0 ≤ d.κ) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hκδ : d.κ ≤ δ) {s : ℕ} (hs : d.l ≤ s) {Z Z' : Finset (T2 L)}
    (hZ : Wins d.a Z Z' 0 (s + 1)) (hgood : ∀ x ∈ Z, d.Good δ x s) :
    ∑ x ∈ Z, sq2 (d.Fg (stp d.a x s) - d.Fg x) ≤ 1800000 / δ * (s : ℝ) ^ 2 *
      (rowE1 d Z' + 1 / d.l * rowE2 d Z' + 1 / (s * d.l) * rowEh d Z') := by
  have hl0 : (0 : ℝ) < d.l := by exact_mod_cast (by omega : 0 < d.l)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hls : (d.l : ℝ) ≤ s := by exact_mod_cast hs
  have hstp (x : T2 L) (i : ℕ) : stp d.a (bk d.a x 0) i = stp d.a x i := by rw [bk_zero]
  have hZs : Wins d.a Z Z' 0 s := hZ.mono (Subset.refl Z) (by omega)
  have hmem (x : T2 L) (hx : x ∈ Z) (i : ℕ) (hi : i ≤ s) : stp d.a x i ∈ Z' := by
    rw [← hstp]; exact hZ x hx i (by omega)
  -- one point
  have one : ∀ x ∈ Z, sq2 (d.Fg (stp d.a x s) - d.Fg x) ≤ 600000 / δ *
      ((∑ i ∈ range s, d.gS (stp d.a x i)) ^ 2 + (∑ i ∈ range s, d.jW (stp d.a x i)) ^ 2 +
        (∑ i ∈ range s, d.gW (stp d.a x i)) ^ 2 +
        1 / d.l * ∑ i ∈ range s, d.nW (stp d.a x i) ^ 2 +
        (∑ i ∈ range s, d.nS (stp d.a x i)) ^ 2 + (∑ i ∈ range s, d.nK (stp d.a x i)) ^ 2 +
        d.hW x + d.hW (stp d.a x s)) := by
    intro x hx
    have hg := hgood x hx
    have h1 := good_point_two hl hL hb hκ hδ hδ1 hκδ x s hg
    have h2 : (∑ i ∈ range s, d.tn (stp d.a x i)) ^ 2 ≤
        1 / d.l * ∑ i ∈ range s, d.nW (stp d.a x i) ^ 2 := by
      have h3 := tn_window hl hL x (range s)
      have h4 : ∑ i ∈ range s, d.ta (stp d.a x i) ≤ 1 := by
        have h5 : ∑ i ∈ range s, d.ta (stp d.a x i) ≤ δ ^ 2 := by
          refine le_trans ?_ hg.2.1
          calc _ = ∑ i ∈ range s, d.ta (stp d.a (bk d.a x (4 * d.l)) (4 * d.l + i)) :=
                sum_congr rfl fun i _ => by rw [stp_bk_add]
            _ ≤ ∑ i ∈ range (4 * d.l), d.ta (stp d.a (bk d.a x (4 * d.l)) i) +
                ∑ i ∈ range s, d.ta (stp d.a (bk d.a x (4 * d.l)) (4 * d.l + i)) :=
                le_add_of_nonneg_left (sum_nonneg fun _ _ => d.ta_nonneg _)
            _ = ∑ i ∈ range (4 * d.l + s), d.ta (stp d.a (bk d.a x (4 * d.l)) i) :=
                (sum_range_add _ _ _).symm
            _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
                fun _ _ _ => d.ta_nonneg _
        exact h5.trans (pow_le_one₀ hδ.le hδ1)
      have h5 : 0 ≤ ∑ i ∈ range s, d.nW (stp d.a x i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      rw [div_mul_eq_mul_div, le_div_iff₀ hl0, mul_comm]
      exact h3.trans (mul_le_mul_of_nonneg_right h4 h5)
    have h3 := (formXY_bounds δ (d.cb_unit x) (d.cb_unit (stp d.a x s))
      (d.Fg (stp d.a x s) - d.Fg x)).1
    have h4 := h3.trans h1
    set A1 := (∑ i ∈ range s, d.gS (stp d.a x i)) ^ 2
    set A2 := (∑ i ∈ range s, d.jW (stp d.a x i)) ^ 2
    set A3 := (∑ i ∈ range s, d.gW (stp d.a x i)) ^ 2
    set A4 := (∑ i ∈ range s, d.tn (stp d.a x i)) ^ 2
    set A5 := (∑ i ∈ range s, d.nS (stp d.a x i)) ^ 2
    set A6 := (∑ i ∈ range s, d.nK (stp d.a x i)) ^ 2
    set B4 := 1 / (d.l : ℝ) * ∑ i ∈ range s, d.nW (stp d.a x i) ^ 2
    have a1 : 0 ≤ A1 := sq_nonneg _
    have a2 : 0 ≤ A2 := sq_nonneg _
    have hK : 1 + 1000 * δ ≤ 200000 / δ := by
      rw [le_div_iff₀ hδ]; nlinarith
    have hK0 : 0 ≤ 200000 / δ := by positivity
    have hα : alpha0 * A2 ≤ A2 := by unfold alpha0; linarith
    have h5 : (1 + 1000 * δ) * (A1 + alpha0 * A2) ≤ 200000 / δ * (A1 + A2) := by
      have : 0 ≤ A1 + alpha0 * A2 := by unfold alpha0; positivity
      calc _ ≤ 200000 / δ * (A1 + alpha0 * A2) := mul_le_mul_of_nonneg_right hK this
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hK0
    have h6 : 200000 / δ * (A3 + A4 + A5 + A6 + d.hW x + d.hW (stp d.a x s)) ≤
        200000 / δ * (A3 + B4 + A5 + A6 + d.hW x + d.hW (stp d.a x s)) :=
      mul_le_mul_of_nonneg_left (by linarith) hK0
    have h7 : 0 ≤ sq2 (d.Fg (stp d.a x s) - d.Fg x) := by
      unfold sq2; positivity
    have e : 600000 / δ * (A1 + A2 + A3 + B4 + A5 + A6 + d.hW x + d.hW (stp d.a x s)) =
        3 * (200000 / δ * (A1 + A2) +
          200000 / δ * (A3 + B4 + A5 + A6 + d.hW x + d.hW (stp d.a x s))) := by ring
    rw [e]
    unfold alpha0 at h4 h5
    linarith
  refine (sum_le_sum one).trans ?_
  rw [← mul_sum]
  simp only [sum_add_distrib, ← mul_sum]
  have t1 := loc_window d.a hZs d.gS
  have t2 := loc_window d.a hZs d.jW
  have t3 := loc_wall_window (by omega : 1 ≤ d.l) hL d.v d.a hZs hs d.gW gW_wall
  have t4 := loc_sum d.a hZs (f := fun x => d.nW x ^ 2) fun _ => sq_nonneg _
  have t5 := loc_window d.a hZs d.nS
  have t6 := loc_wall_window (by omega : 1 ≤ d.l) hL d.v d.a hZs hs d.nK nK_wall
  simp only [hstp] at t1 t2 t3 t4 t5 t6
  have t7 : ∑ x ∈ Z, d.hW x ≤ rowEh d Z' :=
    sum_le_sum_of_subset_of_nonneg (fun x hx => by
      have := hmem x hx 0 (by omega)
      rwa [stp_zero] at this) fun x _ _ => d.hW_nonneg x
  have t8 : ∑ x ∈ Z, d.hW (stp d.a x s) ≤ rowEh d Z' :=
    loc_shift d.a (fun x hx => hmem x hx s le_rfl) d.hW_nonneg
  have h4 : 0 ≤ rowEh d Z' := sum_nonneg fun x _ => by positivity
  have t4' : ∑ x ∈ Z', d.nW x ^ 2 ≤ rowEh d Z' := by
    refine sum_le_sum fun x _ => ?_
    have : 0 ≤ (d.l : ℝ) ^ 2 * d.jW x ^ 2 := by positivity
    linarith
  have q4 : 1 / (d.l : ℝ) * ∑ x ∈ Z, ∑ i ∈ range s, d.nW (stp d.a x i) ^ 2 ≤
      (s : ℝ) ^ 2 * (1 / (s * d.l) * rowEh d Z') := by
    calc _ ≤ 1 / (d.l : ℝ) * (s * rowEh d Z') := by
          refine mul_le_mul_of_nonneg_left (t4.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left t4' hs0.le
      _ = _ := by field_simp
  have q7 : rowEh d Z' ≤ (s : ℝ) ^ 2 * (1 / (s * d.l) * rowEh d Z') := by
    have e : (s : ℝ) ^ 2 * (1 / (s * d.l) * rowEh d Z') = s / d.l * rowEh d Z' := by field_simp
    rw [e]
    exact le_mul_of_one_le_left h4 ((one_le_div hl0).mpr hls)
  have hE2a : 0 ≤ ∑ x ∈ Z', d.gW x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hE2b : 0 ≤ ∑ x ∈ Z', d.nK x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have q3 : 3 * (s : ℝ) ^ 2 / d.l * ∑ x ∈ Z', d.gW x ^ 2 + 3 * (s : ℝ) ^ 2 / d.l *
      ∑ x ∈ Z', d.nK x ^ 2 = 3 * ((s : ℝ) ^ 2 * (1 / d.l * rowE2 d Z')) := by
    unfold rowE2; ring
  have q1 : (s : ℝ) ^ 2 * ∑ x ∈ Z', d.gS x ^ 2 + (s : ℝ) ^ 2 * ∑ x ∈ Z', d.jW x ^ 2 +
      (s : ℝ) ^ 2 * ∑ x ∈ Z', d.nS x ^ 2 = (s : ℝ) ^ 2 * rowE1 d Z' := by
    unfold rowE1; ring
  have hE1 : 0 ≤ (s : ℝ) ^ 2 * rowE1 d Z' := by unfold rowE1; positivity
  calc _ ≤ 600000 / δ * (3 * ((s : ℝ) ^ 2 * rowE1 d Z' + (s : ℝ) ^ 2 * (1 / d.l * rowE2 d Z') +
        (s : ℝ) ^ 2 * (1 / (s * d.l) * rowEh d Z'))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = _ := by ring

/-- **Lemma 5.2, Steps 3 and 4, for one label**: the differences of `F` over one distance `s`. -/
theorem long_row (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (hb : 1 ≤ d.b) (hκ : 0 ≤ d.κ) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hκδ : d.κ ≤ δ)
    (hmark : ∀ x, d.Dr x → (d.g x = 0 ∨ Large31.Marked d.b d.κ d.l d.v d.Y d.ω x) ∧
      (d.g (x + ee d.a) = 0 ∨ Large31.Marked d.b d.κ d.l d.v d.Y d.ω (x + ee d.a)))
    {s : ℕ} (hs : d.l ≤ s) {Z Z' : Finset (T2 L)}
    (hZ : Wins d.a Z Z' (2 * s + 4 * d.l) (4 * s + 8 * d.l + 1)) :
    ∑ x ∈ Z, sq2 (d.Fg (stp d.a x s) - d.Fg x) ≤ 6000000 / δ ^ 2 * (s : ℝ) ^ 2 *
      (rowE1 d Z' + 1 / d.l * rowE2 d Z' + 1 / s * rowEm d Z' + 1 / (s * d.l) * rowEh d Z') := by
  classical
  have hl0 : (0 : ℝ) < d.l := by exact_mod_cast (by omega : 0 < d.l)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  let G := Z.filter fun x => d.Good δ x s
  let B := Z.filter fun x => ¬d.Good δ x s
  let B' := B.image fun x => stp d.a x s
  have hGZ : G ⊆ Z := filter_subset _ _
  have hBZ : B ⊆ Z := filter_subset _ _
  -- the three families of windows
  have w0 : Wins d.a G Z' 0 (s + 1) := by
    intro x hx i hi
    have h := hZ x (hGZ hx) (2 * s + 4 * d.l + i) (by omega)
    rw [stp_bk_add] at h
    rwa [bk_zero]
  have w1 : Wins d.a B Z' (s + 4 * d.l) (2 * (s + 4 * d.l) + 1) := by
    intro x hx i hi
    have h := hZ x (hBZ hx) (s + i) (by omega)
    rw [← stp_add, stp_bk_le d.a x (by omega : s ≤ 2 * s + 4 * d.l)] at h
    rwa [show 2 * s + 4 * d.l - s = s + 4 * d.l by omega] at h
  have w2 : Wins d.a B' Z' (s + 4 * d.l) (2 * (s + 4 * d.l) + 1) := by
    intro y hy i hi
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    have h := hZ x (hBZ hx) (2 * s + i) (by omega)
    have e : bk d.a (stp d.a x s) (s + 4 * d.l) =
        stp d.a (bk d.a x (2 * s + 4 * d.l)) (2 * s) := by
      have e1 := stp_bk_add d.a x (2 * s + 4 * d.l) s
      rw [show 2 * s + 4 * d.l + s = 2 * s + (s + 4 * d.l) by omega, ← stp_add] at e1
      rw [← e1, bk_stp]
    rw [e, stp_add]
    exact h
  have hgood := good_row hl hL hb hκ hδ hδ1 hκδ hs w0 fun x hx => (mem_filter.1 hx).2
  have hb1 := bad_row hl hL hb hκ (hκδ.trans hδ1) hδ hδ1 hmark hs w1
    fun x hx => (bad_of_pair (mem_filter.1 hx).2).1
  have hb2 := bad_row hl hL hb hκ (hκδ.trans hδ1) hδ hδ1 hmark hs w2 fun y hy => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact (bad_of_pair (mem_filter.1 hx).2).2
  have himg : ∑ y ∈ B', ‖d.g y‖ ^ 2 = ∑ x ∈ B, ‖d.g (stp d.a x s)‖ ^ 2 := by
    refine sum_image fun x _ y _ hxy => ?_
    have := congrArg (fun z => bk d.a z s) hxy
    simpa only [bk_stp] using this
  rw [himg] at hb2
  set E := rowE1 d Z' + 1 / d.l * rowE2 d Z' + 1 / s * rowEm d Z' + 1 / (s * d.l) * rowEh d Z'
    with hE
  have hE0m : 0 ≤ 1 / (s : ℝ) * rowEm d Z' :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => d.mrk_nonneg _)
  have hE0 : 0 ≤ E := by
    have h1 : 0 ≤ rowE1 d Z' := by unfold rowE1; positivity
    have h2 : 0 ≤ rowE2 d Z' := by unfold rowE2; positivity
    have h4 : 0 ≤ rowEh d Z' := sum_nonneg fun x _ => by positivity
    positivity
  have hbadsum : ∑ x ∈ B, sq2 (d.Fg (stp d.a x s) - d.Fg x) ≤
      4 * (1 / δ ^ 2 * (1000000 * (s : ℝ) ^ 2 * E)) := by
    have hδ2 : (0 : ℝ) < δ ^ 2 := by positivity
    have c1 : ∑ x ∈ B, ‖d.g x‖ ^ 2 ≤ 1 / δ ^ 2 * (1000000 * (s : ℝ) ^ 2 * E) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ2, one_mul, mul_comm]
      exact hb1
    have c2 : ∑ x ∈ B, ‖d.g (stp d.a x s)‖ ^ 2 ≤ 1 / δ ^ 2 * (1000000 * (s : ℝ) ^ 2 * E) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ2, one_mul, mul_comm]
      exact hb2
    calc _ ≤ ∑ x ∈ B, (2 * ‖d.g (stp d.a x s)‖ ^ 2 + 2 * ‖d.g x‖ ^ 2) := by
          refine sum_le_sum fun x _ => ?_
          have h := sq2_sub (d.Fg (stp d.a x s)) (d.Fg x)
          rwa [sq2_Fg, sq2_Fg] at h
      _ = 2 * ∑ x ∈ B, ‖d.g (stp d.a x s)‖ ^ 2 + 2 * ∑ x ∈ B, ‖d.g x‖ ^ 2 := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ _ := by linarith
  have hgoodsum : ∑ x ∈ G, sq2 (d.Fg (stp d.a x s) - d.Fg x) ≤
      1800000 / δ ^ 2 * (s : ℝ) ^ 2 * E := by
    refine hgood.trans ?_
    have h1 : 1800000 / δ ≤ 1800000 / δ ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have h2 : rowE1 d Z' + 1 / d.l * rowE2 d Z' + 1 / (s * d.l) * rowEh d Z' ≤ E := by
      rw [hE]; linarith
    have h3 : 0 ≤ 1800000 / δ * (s : ℝ) ^ 2 := by positivity
    calc _ ≤ 1800000 / δ * (s : ℝ) ^ 2 * E := mul_le_mul_of_nonneg_left h2 h3
      _ ≤ _ := by gcongr
  rw [← sum_filter_add_sum_filter_not Z (fun x => d.Good δ x s)]
  have hfin : 1800000 / δ ^ 2 * (s : ℝ) ^ 2 * E +
      4 * (1 / δ ^ 2 * (1000000 * (s : ℝ) ^ 2 * E)) ≤ 6000000 / δ ^ 2 * (s : ℝ) ^ 2 * E := by
    have h0 : 0 ≤ 1 / δ ^ 2 * (s : ℝ) ^ 2 * E := by positivity
    have e1 : 1800000 / δ ^ 2 * (s : ℝ) ^ 2 * E = 1800000 * (1 / δ ^ 2 * (s : ℝ) ^ 2 * E) := by ring
    have e2 : 4 * (1 / δ ^ 2 * (1000000 * (s : ℝ) ^ 2 * E)) =
        4000000 * (1 / δ ^ 2 * (s : ℝ) ^ 2 * E) := by ring
    have e3 : 6000000 / δ ^ 2 * (s : ℝ) ^ 2 * E = 6000000 * (1 / δ ^ 2 * (s : ℝ) ^ 2 * E) := by ring
    rw [e1, e2, e3]
    linarith
  exact (add_le_add hgoodsum hbadsum).trans hfin

end SquareTJ.CrudeGrad
