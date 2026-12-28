-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullKeepManyPrice
import Mathlib

/-! # Negligible rates per empty box and per surface cube -/

@[expose] public section
noncomputable section
namespace WeakExchange.FullKeepMany
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open HubbardTexture (sq2)
open scoped Classical

variable {d : Dim} {L q l kc : ℕ} [NeZero L] {R w A ρ ζ ς η μ : ℝ}
  {K : Cells d L R w} {I N : Region d L} {P : Finset (Region d L)}
  {n : Sites d L → Fin 3 → ℝ} {u : Spinor} {x y z : Sites d L} {p : Pair d L}

open Filter Topology

/-- The remainder goes to zero for fixed w and a growing partition scale
of sublinear lattice length. -/
theorem remainder_tendsto (d : Dim) (w : ℝ) {α : Type*} {f : Filter α}
    {r : α → ℝ} {m : α → ℕ} (hr : Tendsto r f atTop) (hm : Tendsto m f atTop)
    (hsmall : Tendsto (fun i => (m i : ℝ) / r i) f (𝓝 0)) :
    Tendsto (fun i => remainder d (r i) w (m i)) f (𝓝 0) := by
  have ha : Tendsto (fun i => 4*d.toReal/(m i:ℝ)) f (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm)
  have hb : Tendsto (fun i => (6:ℝ)/r i) f (𝓝 0) := tendsto_const_nhds.div_atTop hr
  have ht : Tendsto (fun i => faceWidth (r i) (m i) + 1/r i) f (𝓝 0) := by
    have ht' := (hsmall.const_mul 2).add hb
    rw [mul_zero,zero_add] at ht'
    exact ht'.congr fun i => by unfold faceWidth; ring
  have h := (ha.mul_const ((w/4)^d.toNat)).add
    (((ht.const_mul (2*(d.toNat:ℝ))).mul_const ((w/4)^(d.toNat-1))).const_mul (faceCost d))
  simpa only [remainder,zero_mul,mul_zero,zero_add] using h

def rateFactor (d : Dim) := 1 + faceCost d * (2*(d.toNat:ℝ))

lemma rateFactor_pos (d : Dim) : 0 < rateFactor d := by
  have := faceCost_nonneg d
  unfold rateFactor
  positivity

lemma remainder_le (g : Geometry K I P q l A) (hsmall : (2*(l:ℝ)+6)*w ≤ R) :
    remainder d R w l ≤ rateFactor d * w^(d.toNat-2) := by
  have hr : 0 < R := by linarith only [g.hR]
  have hw : 0 < w := by linarith only [g.hw]
  have hface : (faceWidth R l + 1/R)*w ≤ 1 := by
    rw [faceWidth,← add_div,div_mul_eq_mul_div,div_le_one hr]
    linarith only [hsmall]
  have hd : 2 ≤ d.toNat := by cases d <;> decide
  have hpow : (w/4)^(d.toNat-1) ≤ w * w^(d.toNat-2) := by
    rw [← pow_succ',show d.toNat-2+1 = d.toNat-1 by omega]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hw]) _
  have hle : (faceWidth R l + 1/R) * (w/4)^(d.toNat-1) ≤ w^(d.toNat-2) := by
    refine (mul_le_mul_of_nonneg_left hpow (by unfold faceWidth; positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hface
  unfold remainder rateFactor
  rw [add_mul,one_mul]
  refine add_le_add g.hl_ex ?_
  rw [mul_assoc (2*(d.toNat:ℝ)), mul_assoc (faceCost d)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity))
    (faceCost_nonneg d)

lemma Geometry.q_pos (g : Geometry K I P q l A) : 0 < q := by
  have hr : 0 < R := by linarith only [g.hR]
  have hw : 0 < w := by linarith only [g.hw]
  exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) g.hwq)

def cubeRate (d : Dim) (A w : ℝ) := activeCellsConst d * A * rateFactor d / w

def hotFactor (d : Dim) (A : ℝ) := activeCellsConst d * A * shellFactor d A

lemma card_bound (g : Geometry K I P q l A) (h6 : 6*w*R ≤ q)
    (t : Sites d L) (b : ℝ) (hb : 0 ≤ b) :
    ((cubeActiveCells K q I t).card:ℝ) * (b * w^(d.toNat-1)) ≤
    activeCellsConst d * A * b * ((q:ℝ)/R)^(d.toNat-1) := by
  have hw : 0 < w := by linarith only [g.hw]
  have hc := card_activeCells_cube_le g.q_pos (by have := g.h2q; omega) g.h2q g.hR
    (by linarith only [g.hw]) h6 K g.planes_le t
  refine (mul_le_mul_of_nonneg_right hc (show 0 ≤ b * w^(d.toNat-1) by positivity)).trans ?_
  rw [div_pow]
  exact le_of_eq (by field_simp)

lemma cube_remainder_le (g : Geometry K I P q l A) (h6 : 6*w*R ≤ q)
    (hsmall : (2*(l:ℝ)+6)*w ≤ R) (t : Sites d L) :
    ((cubeActiveCells K q I t).card:ℝ) * remainder d R w l ≤
      cubeRate d A w * ((q:ℝ)/R)^(d.toNat-1) := by
  have hw : 0 < w := by linarith only [g.hw]
  have hd : 2 ≤ d.toNat := by cases d <;> decide
  have hf := rateFactor_pos d
  have hc := card_bound g h6 t (rateFactor d / w) (by positivity)
  have he : rateFactor d / w * w^(d.toNat-1) = rateFactor d * w^(d.toNat-2) := by
    rw [show d.toNat-1 = d.toNat-2+1 by omega, pow_succ]
    field_simp
  rw [he] at hc
  refine (mul_le_mul_of_nonneg_left (remainder_le g hsmall) (Nat.cast_nonneg _)).trans ?_
  unfold cubeRate
  rwa [← mul_div_assoc] at hc

end WeakExchange.FullKeepMany
