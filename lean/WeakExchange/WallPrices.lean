-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.WallCorrelation
import Mathlib

/-! # Integrated wall and marked-site costs for a projected state

All the integrals below use exterior labels only. Summing the antisymmetric
hole sectors converts the right sides to the physical local observables. -/

@[expose] public section
noncomputable section
namespace WeakExchange.Wall
open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory Classical

variable {d : Dim} {L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι]

def markPrice (cell : Sites d L → ι) (A : Finset ι)
    (ψ : TJConf (Sites d L) → ℂ) (x : Sites d L) : ℝ :=
  ∑ Y : Region d L,
    let g := amp (stdSign _).sgn (holeVec ψ) Y
    ∫ ω : ExtLabel (Sites d L) A,
      (if ExtMarked d cell A Y ω (g x) x then sqn (partAmpl cell A (insert x Y) ω (g x))
        else 0) ∂extLabelMeasure (Sites d L) A

def exteriorPrice (cell : Sites d L → ι) (A : Finset ι)
    (ψ : TJConf (Sites d L) → ℂ) (x y : Sites d L) (hx : cell x ∈ A) (hy : cell y ∈ A) : ℝ :=
  ∑ Y : Region d L,
    let g := amp (stdSign _).sgn (holeVec ψ) Y
    ∫ ω : ExtLabel (Sites d L) A,
      (if x ∉ Y ∧ y ∉ Y ∧ x ∉ (ω ⟨cell x,hx⟩).2 ∧ y ∉ (ω ⟨cell y,hy⟩).2 then
          spinorSqn (fun j τ =>
            extSpinorVec cell A Y ω (g y) y j τ - extSpinorVec cell A Y ω (g x) x j τ)
       else 0) ∂extLabelMeasure (Sites d L) A

def surfacePrice (cell : Sites d L → ι) (A : Finset ι)
    (ψ : TJConf (Sites d L) → ℂ) (x y : Sites d L) (hy : cell y ∈ A) : ℝ :=
  ∑ Y : Region d L,
    let g := amp (stdSign _).sgn (holeVec ψ) Y
    if y ∈ Y then sqn (g x)
    else if x ∈ Y then sqn (g y)
    else ∫ ω : ExtLabel (Sites d L) A,
      sqn (fun τ =>
        partAmpl cell A (insert y Y) ω (g y) τ -
        tensorSpinAt x (dirVec (ω ⟨cell y,hy⟩).1)
          (partAmpl cell A (insert x Y) ω (g x)) τ) ∂extLabelMeasure (Sites d L) A

theorem markPrice_le (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι]
      {l : ℕ} (cell : Sites d L → ι) (A : Finset ι),
      5 ≤ l → IsCellPartition d l cell A → ∀ (ψ : TJConf (Sites d L) → ℂ) (x : Sites d L),
      markPrice cell A ψ x ≤ C * Crude.sigmaAt d l x ψ := by
  obtain ⟨C,hC,h⟩ := lemma_8_3_marks d
  refine ⟨C,hC,?_⟩
  intro L _ ι _ _ l cell A hl hp ψ x
  rw [← sum_sigmaForm (stdSign _) ψ, Finset.mul_sum]
  exact Finset.sum_le_sum fun Y _ => (h l cell A Y _ x hl hp).2

theorem exteriorPrice_le (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι]
      {l : ℕ} (cell : Sites d L → ι) (A : Finset ι),
      5 ≤ l → IsCellPartition d l cell A → ∀ (ψ : TJConf (Sites d L) → ℂ)
        (x y : Sites d L) (hx : cell x ∈ A) (hy : cell y ∈ A),
      cell x ≠ cell y → (torusGraph d.toNat L).Adj x y →
      exteriorPrice cell A ψ x y hx hy ≤ C *
        (ordCost (stdSign _) x y ψ + ordCost (stdSign _) y x ψ +
          Exclusion.siteWt ψ x / (l:ℝ) ^ d.toNat +
          Crude.sigmaAt d l x ψ + Crude.sigmaAt d l y ψ) := by
  obtain ⟨C,hC,h⟩ := lemma_8_4_walls_holeFamily d
  refine ⟨C,hC,?_⟩
  intro L _ ι _ _ l cell A hl hp ψ x y hx hy hxy hadj
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun Y _ =>
    (h l cell A Y _ x y hx hy hl hp hxy hadj (isHoleFamily_amp_holeVec (stdSign _) ψ Y)).2
  refine hsum.trans_eq ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, sum_sqn_site,
    sum_sigmaForm, sum_sqn_hopFromTo_eq_ordCost _ _ hadj.1]
  ring

theorem freePrice_le (cell : Sites d L → ι) (A : Finset ι)
    (ψ : TJConf (Sites d L) → ℂ) (x y : Sites d L) (hx : cell x ∈ A) (hy : cell y ∈ A)
    (hc : cell x = cell y) (hxy : x ≠ y) :
    exteriorPrice cell A ψ x y hx hy ≤
      ordCost (stdSign _) x y ψ + ordCost (stdSign _) y x ψ := by
  rw [← sum_sqn_hopFromTo_eq_ordCost _ _ hxy]
  unfold exteriorPrice
  refine Finset.sum_le_sum fun Y _ => ?_
  let g := amp (stdSign _).sgn (holeVec ψ) Y
  have he : (⟨cell y,hy⟩ : ↥A) = ⟨cell x,hx⟩ := Subtype.ext hc.symm
  by_cases hxY : x ∈ Y
  · simp [hxY]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hyY : y ∈ Y
  · simp [hyY]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hh := (free_bond_ext_bound cell A Y hx hc hxY hyY (g x) (g y)
    ((isHoleFamily_amp_holeVec (stdSign _) ψ Y).2 x)).2
  simpa only [hxY, hyY, not_false_eq_true, true_and, he] using hh

/-- For a hop blocked by another hole the diagonal contribution is bounded
by the hopping cost itself. This keeps the factor two for available hops. -/
theorem surfacePrice_le (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι]
      {l : ℕ} (cell : Sites d L → ι) (A : Finset ι),
      5 ≤ l → IsCellPartition d l cell A → ∀ (ψ : TJConf (Sites d L) → ℂ)
        (x y : Sites d L) (hy : cell y ∈ A),
      cell x ∉ A → (torusGraph d.toNat L).Adj x y →
      surfacePrice cell A ψ x y hy ≤
        2 * (ordCost (stdSign _) x y ψ + ordCost (stdSign _) y x ψ) +
        C * (Exclusion.siteWt ψ x / (l:ℝ) ^ d.toNat + Crude.sigmaAt d l x ψ) := by
  obtain ⟨C,hC,h⟩ := lemma_8_5_surface d
  refine ⟨C,hC,?_⟩
  intro L _ ι _ _ l cell A hl hp ψ x y hy hx hadj
  rw [← sum_sqn_hopFromTo_eq_ordCost _ _ hadj.1, ← sum_sqn_site (stdSign _) ψ x,
    ← sum_sigmaForm (stdSign _) ψ l x, Finset.sum_div, ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  unfold surfacePrice
  refine Finset.sum_le_sum fun Y _ => ?_
  let g := amp (stdSign _).sgn (holeVec ψ) Y
  have hg : IsHoleFamily Y g := isHoleFamily_amp_holeVec _ _ _
  have nn (v : Cfg (Sites d L) → ℂ) : 0 ≤ sqn v :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn : sqn (hopFromTo (g x) (g y) x y) ≤
      2 * sqn (hopFromTo (g x) (g y) x y) +
        C * (sqn (g x) / (l:ℝ) ^ d.toNat + sigmaForm d l Y x (g x)) := by
    have ht := mul_nonneg hC.le (add_nonneg (div_nonneg (nn (g x))
      (by positivity : 0 ≤ (l:ℝ)^d.toNat)) (sigmaForm_nonneg d l Y x (g x)))
    linarith only [ht, nn (hopFromTo (g x) (g y) x y)]
  by_cases hyY : y ∈ Y
  · rw [ite_eq_left hyY]
    refine le_trans (le_of_eq ?_) hn
    change sqn (g x) = _
    rw [hg.1 y hyY, ← sqn_swapCfg (g x) x y]
    simp [hopFromTo,sqn]
  rw [ite_eq_right hyY]
  by_cases hxY : x ∈ Y
  · rw [ite_eq_left hxY]
    refine le_trans (le_of_eq ?_) hn
    change sqn (g y) = _
    rw [hg.1 x hxY]
    simp [hopFromTo,sqn]
  rw [ite_eq_right hxY]
  exact (h l cell A Y (g x) (g y) x y hy hl hp hx hadj hxY hyY (hg.2 x)).2

end WeakExchange.Wall
