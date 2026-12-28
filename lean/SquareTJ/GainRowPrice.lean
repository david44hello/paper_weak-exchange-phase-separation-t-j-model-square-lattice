-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainWindow
public import SquareTJ.GainWallIntegral
public import SquareTJ.GainN31
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbar T2 ee)
open scoped BigOperators ComplexConjugate Classical

variable [Mesh] {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (κ : ℝ)

local notation "CI" => cellIdx l v

variable (r : ℕ) (a : Fin 2) (gl gr n : T2 L → ℂ)

/-- The costs for one direction and one set of labels. -/
def endEnergy : ℝ :=
  ∑ x, if CI x = CI (x+ee a) then
    ‖gr (CI x) - gl (CI x)‖^2 / ((lenCell l L a.val (CI x a).val:ℝ)-1)^2 else 0

def endJump : ℝ :=
  ∑ x, if WeakWall κ l v (wildWall r l v Y ω κ) (noFlip ω)
        (wallCell l v a x false) (wallCell l v a x true) then
    ‖endJ l v ω a gl gr n x‖^2 / (gapLen l (wallL l v a x) a:ℝ)^2 else 0

def endWeak : ℝ :=
  ∑ x, if WeakB κ l v (wildWall r l v Y ω κ) (noFlip ω) a x then
    ‖gl (CI (x+ee a)) - bondPhase l v ω a x * gr (CI x)‖^2 else 0

def endChange : ℝ := ∑ x, ‖gr (CI x) - gl (CI x)‖^2

def endNoise : ℝ :=
  ∑ x, (‖n (wallCell l v a x false)‖ + ‖n (wallCell l v a x true)‖)^2

def lineError (u : T2 L → ℂ) : ℝ := ∑ x, ‖lineG l v a gl gr x - u x‖^2

def lineMark : ℝ := ∑ x, wallCharge l v Y ω κ r x a gl gr

def rowPrice (u : T2 L → ℂ) (C δ w β : ℝ) (s : ℕ) : ℝ :=
  (1+δ)*(
    (1+C*δ) * (endEnergy l v a gl gr + HubbardPlane.alpha0 *
      ((1+δ)*endJump l v Y ω κ r a gl gr n +
      (1+δ⁻¹)*κ^2/(l:ℝ)^2 * endChange l v gl gr)) +
    C*δ * (w * endWeak l v Y ω κ r a gl gr + β * lineMark l v Y ω κ r a gl gr) +
    C/δ^2 * (1/((s:ℝ)*l) * endNoise l v a n)) +
  (1+1/δ) * (4/(s:ℝ)^2) * lineError l v a gl gr u

omit [Mesh] in
theorem row_price : ∃ C : ℝ, 5 ≤ C ∧ ∀ [Mesh] (L : ℕ) [NeZero L]
    (l r : ℕ) (κ : ℝ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L))
    (a : Fin 2) (gl gr n u : T2 L → ℂ) (δ : ℝ) (n₀ s : ℕ) (w β : ℝ),
    0 < δ → δ < 1/C → δ ≤ 1/16 → 1/δ^3 ≤ n₀ → 1 ≤ n₀ → 1 ≤ s →
    5 ≤ l → 0 < κ → κ ≤ δ^2 → (l:ℝ)/δ^4 ≤ s →
    2^(n₀+3)*s ≤ L → 2*l ≤ L → 3 ≤ num l L →
    1/δ^3 ≤ w*l → 0 < w → 0 < β → 1 ≤ δ*β*s →
    layerQ l v ω (1/16) n₀ s a u ≤ rowPrice l v Y ω κ r a gl gr n u C δ w β s := by
  obtain ⟨C,hC,h⟩ := coarse_line_bound
  refine ⟨C,hC,?_⟩
  intro _ L _ l r κ v Y ω a gl gr n u δ n₀ s w β hd hd' hd1 hn hn1 hs hl hk hk' hls hL hL' h3 hw hw' hb hb'
  have hco := h L l κ v (wildWall r l v Y ω κ) ω a gl gr n δ n₀ s w β
    hd hd' hn hl hk hk' hls hL hL' h3 hw hw' hb hb'
  exact (layerQ_line l v ω hd.le hd1 hd hn1 hs a u gl gr).trans
    (add_le_add (mul_le_mul_of_nonneg_left hco (by positivity)) le_rfl)

end SquareTJ.Large31
