-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

set_option maxHeartbeats 650000 in
/-- Sum the seven contributions to the integrated row estimate. -/
theorem mesh_arith {l s K N H A B C D E F G t : ℝ} (hl : 1 ≤ l) (hs : l ≤ s)
    (hK : 0 ≤ K) (hN : 0 ≤ N) (hH : 0 ≤ H)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (he : 0 ≤ E) (hf : 0 ≤ F) (hg : 0 ≤ G) (ht : 1 ≤ t) :
    K + A * (K + N / l ^ 5) + 2 * (B / l ^ 2 * K) +
      1 / l * (C * (l * K + N / l ^ 5) + 2 * (D * (K / l + N / l ^ 5))) +
      1 / s * (E * l ^ 2 * H + F * (l ^ 2 * K + N / l ^ 4)) +
      1 / (s * l) * (l ^ 2 * (A * (K + N / l ^ 5)) + 2 * (G / l ^ 2 * N)) ≤
        (1 + 2*A + 2*B + C + 2*D + E + F + 2*G) *
          ((1 + t * l ^ 2 / s) * (K + H) + (1 / (s * l ^ 3) + 1 / l ^ 5) * N) := by
  have hl0 : 0 < l := by linarith
  have hs0 : 0 < s := by linarith
  have hl2 : 1 ≤ l^2 := one_le_pow₀ hl
  have hl3 : 1 ≤ l^3 := one_le_pow₀ hl
  have hld : l^3 ≤ l^4 := pow_le_pow_right₀ hl (by norm_num)
  set P := (1 + t * l ^ 2 / s) * (K + H) + (1 / (s * l ^ 3) + 1 / l ^ 5) * N with hP
  have h1 : K + N / l^5 ≤ P := by
    have hk : K ≤ (1 + t * l^2 / s) * (K + H) :=
      (le_add_of_nonneg_right hH).trans (le_mul_of_one_le_left (by positivity)
        (le_add_of_nonneg_right (by positivity)))
    rw [hP, add_mul (1 / (s * l^3)), one_div_mul_eq_div, one_div_mul_eq_div]
    exact add_le_add hk (le_add_of_nonneg_left (by positivity))
  have h2 : l^2 / s * (K + H) + N / (s*l^3) ≤ P := by
    have ht' : l^2 / s ≤ t * l^2 / s := by gcongr; exact le_mul_of_one_le_left (by positivity) ht
    rw [hP, add_mul (1 / (s * l^3)), one_div_mul_eq_div, one_div_mul_eq_div]
    exact add_le_add (mul_le_mul_of_nonneg_right (ht'.trans (le_add_of_nonneg_left zero_le_one))
      (by positivity)) (le_add_of_nonneg_right (by positivity))
  have gK := (le_add_of_nonneg_right (by positivity : 0 ≤ N / l^5)).trans h1
  have gB : K / l^2 ≤ P := (div_le_self hK hl2).trans gK
  have gC : K + (N/l^5) / l ≤ P := (add_le_add le_rfl (div_le_self (by positivity) hl)).trans h1
  have gD : K / l^2 + (N/l^5) / l ≤ P :=
    (add_le_add (div_le_self hK hl2) le_rfl).trans gC
  have gE : l^2 / s * H ≤ P := le_trans (le_trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hK) (by positivity))
      (le_add_of_nonneg_right (by positivity))) h2
  have gF : l^2 / s * K + N / (s*l^4) ≤ P := by
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hH)
      (by positivity)) ?_) h2
    gcongr
  have gG := (le_add_of_nonneg_left (show 0 ≤ l^2 / s * (K + H) by positivity)).trans h2
  have gA : l / s * (K + N/l^5) ≤ P :=
    (mul_le_of_le_one_left (by positivity) ((div_le_one hs0).mpr hs)).trans h1
  have hsum :=
    add_le_add (add_le_add (add_le_add (add_le_add (add_le_add gK (mul_le_mul_of_nonneg_left h1 ha))
      (mul_le_mul_of_nonneg_left gB (show 0 ≤ 2*B by positivity)))
      (add_le_add (mul_le_mul_of_nonneg_left gC hc)
        (mul_le_mul_of_nonneg_left gD (show 0 ≤ 2*D by positivity))))
      (add_le_add (mul_le_mul_of_nonneg_left gE he) (mul_le_mul_of_nonneg_left gF hf)))
      (add_le_add (mul_le_mul_of_nonneg_left gA ha)
        (mul_le_mul_of_nonneg_left gG (show 0 ≤ 2*G by positivity)))
  refine le_trans (le_of_eq ?_) (hsum.trans_eq (by ring))
  field_simp

end SquareTJ.CrudeGrad
