-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Prop61FrameDefs
public import WeakExchange.TruncatedPair
import Mathlib

/-!
# Average of the capped charge of one surface cube in the plane (`SquareTJ.Prop61FrameCap`)
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Prop61Frame

open WeakExchange HubbardCoexistence HubbardSurface

variable {Ω : Type} [Fintype Ω]

private lemma min_scale {k m s X : ℝ} (hs : 0 < s) (hm : 0 < m) (hX : 0 ≤ X) :
    min (k / s * X) (m * s) ≤ max k m / s * min X (s ^ 2) := by
  have hM : 0 < max k m := hm.trans_le (le_max_right _ _)
  rcases le_total X (s ^ 2) with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left _ _) hs.le) hX)
  · rw [min_eq_right h]
    refine (min_le_right _ _).trans ?_
    calc m * s ≤ max k m * s := mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le
      _ = max k m / s * s ^ 2 := by field_simp

private lemma cap {π : Law Ω} {p : Ω → ℝ} {s m A k X γ : ℝ}
    (hs : 0 < s) (hm : 0 < m) (hA : 0 ≤ A) (hX : 0 ≤ X) (hγ : X ≤ γ)
    (hp : π.mean p ≤ A + k / s * X) :
    π.mean (fun i => min (p i) (m * s)) ≤ A + max k m / s * min γ (s ^ 2) := by
  refine (TruncatedPair.Law.mean_min_le π p (m * s)).trans ?_
  have hms : 0 < m * s := mul_pos hm hs
  have h1 : min (π.mean p) (m * s) ≤ A + min (k / s * X) (m * s) := by
    rcases le_total (k / s * X) (m * s) with h | h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans hp
    · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith)
  refine h1.trans (add_le_add le_rfl ((min_scale hs hm hX).trans ?_))
  exact mul_le_mul_of_nonneg_left (min_le_min_right _ hγ)
    (div_nonneg (hm.le.trans (le_max_right _ _)) hs.le)

lemma hot_bracket_le {s a c b Q B : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hQ : 0 ≤ Q)
    (hB : 0 ≤ B) :
    (if s < Q + B then a * s else c * Q + b * B) ≤
      max c (2 * a) * min Q s + max b (2 * a) * min B s := by
  have hq0 : 0 ≤ min Q s := le_min hQ hs
  have hb0 : 0 ≤ min B s := le_min hB hs
  split_ifs with h
  · have hsum : s ≤ 2 * (min Q s + min B s) := by
      rcases le_total Q s with h1 | h1 <;> rcases le_total B s with h2 | h2 <;>
        simp only [min_eq_left h1, min_eq_left h2, min_eq_right h1, min_eq_right h2] <;> linarith
    have h1 := mul_le_mul_of_nonneg_left hsum ha
    have h2 := mul_le_mul_of_nonneg_right (le_max_right c (2 * a)) hq0
    have h3 := mul_le_mul_of_nonneg_right (le_max_right b (2 * a)) hb0
    linarith
  · have h1 : Q ≤ s := by linarith
    have h2 : B ≤ s := by linarith
    rw [min_eq_left h1, min_eq_left h2]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hQ)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)

/-- Area coefficient of the averaged capped charge. -/
def areaCoeff (a c w A : ℝ) : ℝ := max c (2 * a) * A + c / w

/-- Coefficient of the truncated charge `min (γ, s²)`. -/
def excessCoeff (a c b D F G m : ℝ) : ℝ :=
  max c (2 * a) * max D 1 + max b (2 * a) * max F 1 + c * max G m

theorem mean_hotCharge (π : Law Ω) {Q B V : Ω → ℝ} {s w a c b A D E F G m v β X : ℝ}
    (hs : 0 < s) (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hm : 0 < m) (hv : 0 ≤ v) (hβ : 0 ≤ β) (hX : 0 ≤ X)
    (hq : ∀ i, 0 ≤ Q i) (hbad : ∀ i, 0 ≤ B i)
    (hcap : ∀ i, 0 < π.weight i → V i ≤ m * s)
    (hQ : π.mean Q ≤ A * s + D / s * X) (hB : π.mean B ≤ F / s * β)
    (hV : π.mean V ≤ E / s * v + G / s * β) :
    π.mean (fun i => hotCharge s w a c b (Q i) (B i) (V i)) ≤
      areaCoeff a c w A * s + c * E / s * v +
        excessCoeff a c b D F G m / s * min (β + X) (s ^ 2) := by
  have hq' := cap (k := D) hs zero_lt_one (by positivity : 0 ≤ A * s) hX
    (le_add_of_nonneg_left hβ : X ≤ β + X) hQ
  have hb' := cap (k := F) hs zero_lt_one le_rfl hβ (le_add_of_nonneg_right hX : β ≤ β + X)
    (by rw [zero_add]; exact hB : π.mean B ≤ 0 + F / s * β)
  have hv' := cap (k := G) hs hm (by positivity : 0 ≤ E / s * v) hβ
    (le_add_of_nonneg_right hX : β ≤ β + X) hV
  rw [one_mul] at hq'
  rw [one_mul, zero_add] at hb'
  have h (i) (hi : 0 < π.weight i) : hotCharge s w a c b (Q i) (B i) (V i) ≤
      max c (2 * a) * min (Q i) s + max b (2 * a) * min (B i) s +
        c * min (V i) (m * s) + c / w * s := by
    unfold hotCharge
    rw [min_eq_left (hcap i hi)]
    have := hot_bracket_le (c := c) (b := b) hs.le ha (hq i) (hbad i)
    linarith
  refine (π.mean_le h).trans ?_
  simp only [Law.mean_add, Law.mean_scale, Law.mean_const]
  have h₁ := mul_le_mul_of_nonneg_left hq' (hc.trans (le_max_left _ (2 * a)))
  have h₂ := mul_le_mul_of_nonneg_left hb' (hb.trans (le_max_left _ (2 * a)))
  have h₃ := mul_le_mul_of_nonneg_left hv' hc
  refine (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) le_rfl).trans_eq ?_
  unfold areaCoeff excessCoeff
  ring

theorem mean_coldCharge (π : Law Ω) {Q B V : Ω → ℝ} {s w c b q' b' v' : ℝ}
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hQ : π.mean Q ≤ q') (hB : π.mean B ≤ b') (hV : π.mean V ≤ v') :
    π.mean (fun i => coldCharge s w c b (Q i) (B i) (V i)) ≤
      c * q' + b * b' + c * v' + c / w * s := by
  unfold coldCharge
  simp only [Law.mean_add, Law.mean_scale, Law.mean_const]
  have h₁ := mul_le_mul_of_nonneg_left hQ hc
  have h₂ := mul_le_mul_of_nonneg_left hB hb
  have h₃ := mul_le_mul_of_nonneg_left hV hc
  linarith

end SquareTJ.Prop61Frame
