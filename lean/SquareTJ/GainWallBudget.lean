-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainWallIntegral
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
open Mean

local notation "Ω" => (T2 L → Label (T2 L))
local notation "μ" => allMeasure (T2 L) (T2 L)
local notation "CS" => Body.cellSites (cellIdx (d := 2) l v)

variable (r : ℕ) (x : T2 L) (g : T2 L → Cfg (T2 L) → ℂ)

open SquareTJ.CrudeGrad (cutSector)

/-- Total error for the area and strip tests. -/
def wallBudget (F : Fam L) : ℝ :=
  badMesh l κ v F + stripTotal l v κ r F

def totalCost (R q : ℝ) (χ : Sites .d2 L → ℝ) (φ : Wave .d2 L) : ℝ :=
  kinG (cutSector χ φ) + holeG (cutSector χ φ) / R^2 +
    occupation .d2 (thicken .d2 R (Finset.univ.filter fun x => χ x ≠ 0)) φ / q^2

omit [Mesh] in
lemma totalCost_nn (R q : ℝ) (χ : Sites .d2 L → ℝ) (φ : Wave .d2 L) :
    0 ≤ totalCost R q χ φ :=
  add_nonneg (add_nonneg (kinG_nonneg _) (div_nonneg (holeG_nonneg _) (sq_nonneg _)))
    (div_nonneg (Crude.occupation_nonneg ..) (sq_nonneg _))

omit [Mesh] in
lemma kinetic_le_cost (R q : ℝ) (χ : Sites .d2 L → ℝ) (φ : Wave .d2 L) :
    kinG (cutSector χ φ) ≤ totalCost R q χ φ :=
  le_trans (le_add_of_nonneg_right (div_nonneg (holeG_nonneg _) (sq_nonneg _)))
    (le_add_of_nonneg_right (div_nonneg (Crude.occupation_nonneg ..) (sq_nonneg _)))

omit [Mesh] in
private lemma wall_rates {L R q B k n m : ℝ} (hl : 1 ≤ L) (hr : 0 < R)
    (hrl : R ≤ L^3) (hk : 0 ≤ k) (hn : 0 ≤ n) (hm : 0 ≤ m) :
    L^2*k + n / L^4 + (B/q)^2 * L^2*m ≤
      (1 + B^2) * (L^2 * (k + n/R^2 + m/q^2)) := by
  have hpos : 0 < L := by linarith
  have h1 : n / L^4 ≤ L^2 * (n/R^2) := by
    have h2 : R^2 ≤ L^6 := (pow_le_pow_left₀ hr.le hrl 2).trans_eq (by ring)
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h2 hn]
  have h2 : 0 ≤ B^2 * (L^2 * (k+n/R^2)) := by positivity
  have h3 : 0 ≤ L^2 * (m/q^2) := by positivity
  have h4 : (B/q)^2 * L^2*m = B^2 * (L^2*(m/q^2)) := by ring
  rw [h4]
  linarith only [h1,h2,h3]

omit [Mesh] in
/-- The two bad events together cost a multiple of l² / κ⁴ times the energy,
uniformly in the torus and the state. -/
theorem wall_budget_mean (B : ℝ) (r : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (l L : ℕ) [NeZero L],
    3 ≤ l → 4000*l ≤ L → ∀ κ R q : ℝ, 0 < κ → κ ≤ 1/4 → 200*l ≤ R →
    R ≤ (l:ℝ)^3 → 0 ≤ B/q →
    ∀ χ : Sites .d2 L → ℝ, (∀ x, χ x ∈ Set.Icc (0:ℝ) 1) →
    (∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ B/q) →
    ∀ φ : Wave .d2 L,
      ∑ w : T2 L, wallBudget l w κ r (cutSector χ φ) ≤
        (L:ℝ)^2 * (C / κ^4 * ((l:ℝ)^2 * totalCost R q χ φ)) := by
  obtain ⟨A,hA,hbad⟩ := mesh_bad
  let D := 11712800 * HubbardDoping.Loops.loopConst 2 * (r:ℝ)
  have hD : 0 ≤ D := by have := loopConst_nonneg; unfold D; positivity
  refine ⟨A * (1 + B^2) + D,by positivity,?_⟩
  intro _ l L _ hl hL k R q hk hk1 hR hrl hq χ hχ hLip φ
  have hlr : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  have hR0 : 0 < R := by linarith
  let F := cutSector χ φ
  let H := totalCost R q χ φ
  have hH : 0 ≤ H := totalCost_nn ..
  have ha (w : T2 L) : badMesh l k w F ≤ (A * (1+B^2))/k^4 * ((l:ℝ)^2 * H) := by
    have hw := hbad l L hl hL w k hk hk1 χ hχ (B/q) hq hLip φ
    refine hw.trans ?_
    rw [show A * (1+B^2) / k^4 = A/k^4 * (1+B^2) by ring, mul_assoc (A/k^4) (1+B^2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ A/k^4)
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Crude.occupation_mono (Crude.thicken_mono hR (Finset.Subset.refl _)) φ) (by positivity))) ?_
    exact wall_rates hlr hR0 hrl (kinG_nonneg _) (holeG_nonneg _) (Crude.occupation_nonneg ..)
  have hs := strip_total_le l k r hl hL hk χ φ
  have hks : D / k ≤ D / k^4 :=
    div_le_div_of_nonneg_left hD (by positivity) (pow_le_of_le_one hk.le (by linarith) (by norm_num))
  have he : ∑ w : T2 L, stripTotal l w k r F ≤ (L:ℝ)^2 * (D/k^4 * ((l:ℝ)^2 * H)) := by
    refine hs.trans ?_
    rw [mul_assoc ((L:ℝ)^2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hks
      (mul_le_mul_of_nonneg_left (kinetic_le_cost R q χ φ) (sq_nonneg _))
        (mul_nonneg (sq_nonneg _) (kinG_nonneg _)) (by positivity)) (sq_nonneg _)
  unfold wallBudget
  rw [Finset.sum_add_distrib]
  refine (add_le_add (Finset.sum_le_sum fun w _ => ha w) he).trans (le_of_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show (Fintype.card (T2 L):ℝ) = (L:ℝ)^2 by simp [ZMod.card]]
  ring

end SquareTJ.Large31
