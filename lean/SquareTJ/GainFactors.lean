-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Tactic
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

set_option maxHeartbeats 600000

/-- Collect kinetic and occupation terms for the one-sided correction. -/
theorem outer_factor (l d k t A P B X n : ℝ) (hl : 0 < l) :
    2 * (1+d⁻¹) * k^2 * (
      12/l * (A*((t*l)^2/l)*X + A*((t*l)^2/l)*X) +
      60/l^3 * (P*l^3*X + P*l^3*X) +
      18/l * (B*((k^2*l + 1/l)*X + n/l^5))) =
    2 * (1+d⁻¹) * k^2 * (24*A*t^2 + 120*P + 18*B*(k^2+(1/l)^2)) * X +
    (2 * (1+d⁻¹) * k^2 * (18*B)) * (n/l^6) := by
  field_simp
  <;> ring

/-- Factor the gap, zero-mean, and two boundary-value terms at scale l. -/
theorem middle_factor (l η θ t K k ε G M A W D H P X n : ℝ) (hl : 0 < l) :
    16 * (t*l+72) / (η*l) * (G*K^2*X) +
    16 / η * (144 * (t+72/l)*K / l^2 * (M*l^2*X) +
      64/l^4 * (A*k*l^4*X) + 64/l^6 * n + 64*ε/l^4 * (W*l^4*X) +
      2/l^2 * (D*X)) +
    2*θ/(η*l) * (H*((t*l+72)^2/l)*X + H*((t*l+72)^2/l)*X +
      P*l*X + P*l*X) =
    (16/η * G * (t*K^2 + 72*(K^2/l)) +
      16/η * (144*M*(t*K+72*(K/l)) + 64*A*k + 64*ε*W + 2*D*(1/l)^2) +
      2*θ/η * (2*H*(t+72/l)^2+2*P)) * X + (16/η*64)*(n/l^6) := by
  by_cases h : η = 0
  · simp [h]
  field_simp
  <;> ring

/-- Separate the last wall terms into kinetic and occupation contributions. -/
theorem inner_factor (l η k t b H S D B A P N V Z X n : ℝ) (hl : 0 < l) :
    1/(η*l) * (
      4 * (H*((t*l+72)^2/l)*X + H*((t*l+72)^2/l)*X) +
      20 * (S*((k^2*l+1/l)*X+n/l^5) + 2*(D*X) +
        2 * (B*((k^2*l+1/l)*X+n/l^5)) + 2*b*(b*(1/l*X))) +
      24*k^2 * (8*(A*((t*l)^2/l)*X) + 16/l^2*(P*l^3*X) + 2/l^2*(P*l^3*X)) +
      24/l^2*(N*l*X) +
      36 * (2/l^2*(N*l*X) + V*(1/l*X+n/l^5) + Z/l^3*X)) =
    (1/η * (8*H*(t+72/l)^2 +
      20*((S+2*B)*(k^2+(1/l)^2)+2*D*(1/l)+2*b^2*(1/l)^2) +
      24*k^2*(8*A*t^2 + 18*P) + 24*N*(1/l)^2 +
      36*((2*N+V)*(1/l)^2+Z*(1/l)^4))) * X +
    (1/η * (20*(S+2*B)+36*V)) * (n/l^6) := by
  by_cases h : η = 0
  · simp [h]
  field_simp
  <;> ring

end SquareTJ.Large31
