-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31MeanSite
import all HubbardDoping.Body.Bonds
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31.Mean

open MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators

variable {L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι]


open scoped Classical

def rare (κ : ℝ) (cell : Sites .d2 L → ι) (X : Region .d2 L)
    (I J : ι) (ω : ι → Label (Sites .d2 L)) : Prop :=
  I ≠ J ∧ 4 * (ω I).2.card ≤ (cellSites cell X I).card ∧
    4 * (ω J).2.card ≤ (cellSites cell X J).card ∧
    (κ/2)^2 < angle (dirVec (ω I).1) (dirVec (ω J).1)

lemma small_count {l : ℕ} (_hl : 3 ≤ l) {κ : ℝ} (hk : 0 < κ) (hk1 : κ ≤ 1/4)
    {a n : ℕ} (ha : l^2-1 ≤ a) (hn : (n:ℝ) ≤ κ^2 * (l:ℝ)^2) :
    4*n ≤ a := by
  have h1 : κ^2 ≤ (1/4:ℝ)^2 := pow_le_pow_left₀ hk.le hk1 2
  have h2 : 16*(n:ℝ) ≤ (l:ℝ)^2 := by nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (l:ℝ))]
  have h3 : 16 * n ≤ l^2 := by exact_mod_cast h2
  omega

theorem rare_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (ι : Type) [Fintype ι] [DecidableEq ι] (l : ℕ) (κ : ℝ)
      (cell : Sites .d2 L → ι) (x : Sites .d2 L) (Y : Region .d2 L)
      (Ψ : Cfg (Sites .d2 L) → ℂ), 3 ≤ l → 0 < κ → κ ≤ 1/4 → CellShape l cell →
      (∀ z ∈ Y, ¬torusMaxDist x z ≤ 5*l) → Dummy (insert x Y) Ψ →
    ∀ I ∈ nearCells l cell x, ∀ J ∈ nearCells l cell x,
      let H := fun ω => if rare κ cell (insert x Y) I J ω then ‖ampl cell (insert x Y) ω Ψ‖^2 else 0
      Integrable H (allMeasure (Sites .d2 L) ι) ∧
      ∫ ω, H ω ∂allMeasure (Sites .d2 L) ι ≤
        C / (κ^4 * (l:ℝ)^4) * (HubbardDoping.Spin.pairSum (boxAt (5*l) x \ insert x Y) Ψ + sqn Ψ) := by
  obtain ⟨C,hC,hang⟩ := large_angle 242
  refine ⟨64*C,by positivity,?_⟩
  intro L _ ι _ _ l κ c x Y Ψ hl hk hk1 hc hY hΨ I hI J hJ H
  let X := insert x Y
  let B := boxAt (5*l) x \ X
  let S := cellSites c X
  let m := l^2-1
  have hl1 : 1 ≤ l := by omega
  have hlr : (3:ℝ) ≤ l := by exact_mod_cast hl
  have hm : 4 ≤ m := by have : 9 ≤ l^2 := by nlinarith
                        unfold m; omega
  have hmr : (l:ℝ)^2 ≤ 2 * m := by
    unfold m; rw [Nat.cast_sub (by nlinarith)]; push_cast; nlinarith
  have hmin (i : ι) (hi : i ∈ nearCells l c x) : m ≤ (S i).card :=
    card_cellSites_ge hl1 hc hY hi
  have hsub (i : ι) (hi : i ∈ nearCells l c x) : S i ⊆ B := cellSites_subset hl1 hc hi
  have hmax (i : ι) (hi : i ∈ nearCells l c x) : (S i).card ≤ 242*m := by
    refine (Finset.card_le_card ((hsub i hi).trans Finset.sdiff_subset)).trans
      ((card_boxAt_le (5*l) x).trans ?_)
    have h2 : (2*(5*l)+1)^2 ≤ 121*l^2 := by nlinarith
    unfold m; omega
  have hpair : 0 ≤ HubbardDoping.Spin.pairSum B Ψ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hsq : 0 ≤ sqn Ψ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hne : I = J
  · have hz : H = fun _ => 0 := funext fun ω => ite_eq_right fun h => h.1 hne
    rw [hz, integral_zero]
    refine ⟨integrable_zero _ _ _, ?_⟩
    exact mul_nonneg (by positivity) (add_nonneg hpair hsq)
  have hdis : Disjoint (S I) (S J) := Finset.disjoint_left.mpr fun z hi hj =>
    hne ((Finset.mem_filter.mp hi).2.1.symm.trans (Finset.mem_filter.mp hj).2.1)
  have hE := hang (Sites .d2 L) (S I) (S J) m (κ/2) Ψ hdis hm (hmin I hI) (hmin J hJ)
    (hmax I hI) (hmax J hJ) (by positivity) (by linarith)
  have hi := angle_integral c X Ψ hΨ I J hne (κ/2) _ (by
    refine le_of_eq_of_le ?_ hE
    apply integral_congr_ae
    filter_upwards with p
    exact if_congr Iff.rfl rfl rfl)
  have heq : H = fun ω => if angleCond (S I) (S J) (κ/2) (ω I) (ω J)
      then ‖ampl c X ω Ψ‖^2 else 0 := by
    funext ω
    exact if_congr ⟨fun h => h.2,fun h => ⟨hne,h⟩⟩ rfl rfl
  rw [heq]
  refine ⟨hi.1,hi.2.trans ?_⟩
  have hle := pairSum_mono (Finset.union_subset (hsub I hI) (hsub J hJ)) Ψ
  have hmp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hscale : C / (κ/2)^4 / (m:ℝ)^2 ≤ 64*C / (κ^4 * (l:ℝ)^4) := by
    have hp : (l:ℝ)^4 ≤ 4 * (m:ℝ)^2 := by
      have := pow_le_pow_left₀ (sq_nonneg (l:ℝ)) hmr 2
      nlinarith
    field_simp
    nlinarith
  rw [← add_div, ← mul_div_assoc, mul_comm, mul_div_assoc, mul_comm]
  exact mul_le_mul hscale (add_le_add hle le_rfl)
    (add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by positivity) hsq) (by positivity)

end SquareTJ.Large31.Mean
