-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted to translated rectangular partitions of variable side lengths.
module

public import WeakExchange.FlexDefs
public import WeakExchange.FlexSize
public import HubbardDoping.Body.Bonds
import all HubbardDoping.Body.Bonds
import Mathlib

/-! # A uniform weak bond estimate for rectangular cells -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open HubbardDoping.Spin HubbardDoping.Body MeasureTheory Classical
open scoped BigOperators ComplexConjugate Matrix

variable [Mesh]

variable {d L : ℕ} [NeZero L]

lemma measurable_freeBond
    (l : ℕ) (v : Tor d L) (a : Fin d) (x : Tor d L) :
    MeasurableSet {ω : Tor d L → Label (Tor d L) | freeBond l v ω a x} := by
  exact
    (measurable_const_condition (α := Tor d L → Label (Tor d L))
      (cellIdx l v x = cellIdx l v (x + Pi.single a 1))).inter
      ((measurable_label_set (cellIdx l v x) (fun B => x ∉ B)).inter
        (measurable_label_set (cellIdx l v x) (fun B => x + Pi.single a 1 ∉ B)))

private lemma measurable_weakBond
    (l : ℕ) (v : Tor d L) (κ : ℝ) (Y : Finset (Tor d L))
    (a : Fin d) (x : Tor d L) :
    MeasurableSet {ω : Tor d L → Label (Tor d L) | weakBond l v κ ω Y a x} := by
  have ha : MeasurableSet {ω : Tor d L → Label (Tor d L) | angle (dirVec (ω (cellIdx l v x)).1)
      (dirVec (ω (cellIdx l v (x + Pi.single a 1))).1) ≤ κ ^ 2} :=
    measurableSet_le (measurable_angle_labels (cellIdx l v x) (cellIdx l v (x + Pi.single a 1))) measurable_const
  have hc (i : Tor d L) (n : ℕ) : MeasurableSet {ω : Tor d L → Label (Tor d L) | 8 * (ω i).2.card ≤ n} :=
    measurable_label_set i fun B => 8 * B.card ≤ n
  unfold weakBond
  exact meas_and (measurable_const_condition _) (meas_and (measurable_label_set _ fun B => x ∉ B)
    (meas_and (measurable_label_set _ fun B => x + Pi.single a 1 ∉ B) (meas_and (measurable_const_condition _)
      (meas_and (hc _ _) (meas_and (hc _ _) ha)))))

private lemma near_own_cell (l : ℕ) (hl : 5 ≤ l) (hL : 16 * l ≤ L) (v x q : Tor d L)
    (h : cellIdx l v q = cellIdx l v x) : Near (4 * l) x q :=
  near_mono (by omega) (near_of_same_cell l (by omega) (by omega) v x q h.symm)

private lemma near_next_cell (l : ℕ) (hl : 5 ≤ l) (hL : 16 * l ≤ L) (v x y q : Tor d L) (a : Fin d)
    (hy : y = x + Pi.single a 1 ∨ y = x - Pi.single a 1) (h : cellIdx l v q = cellIdx l v y) :
    Near (4 * l) x q :=
  near_mono (by omega) (near_step a hy (near_of_same_cell l (by omega) (by omega) v y q h.symm))

private lemma cell_card_bounds (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (v z x : Tor d L) (X : Finset (Tor d L))
    (h : ∀ w ∈ X, cellIdx l v w = cellIdx l v z → w = x) :
    (fullCell l v (cellIdx l v z)).card ≤ (cellSites (cellIdx l v) X (cellIdx l v z)).card + 1 ∧
      (cellSites (cellIdx l v) X (cellIdx l v z)).card ≤ (fullCell l v (cellIdx l v z)).card ∧
      l ^ d - 1 ≤ (cellSites (cellIdx l v) X (cellIdx l v z)).card ∧
      (cellSites (cellIdx l v) X (cellIdx l v z)).card ≤ (2 * l) ^ d := by
  have h1 : fullCell l v (cellIdx l v z) ⊆ insert x (cellSites (cellIdx l v) X (cellIdx l v z)) := by
    intro w hw
    have hw' : cellIdx l v w = cellIdx l v z := (Finset.mem_filter.mp hw).2
    by_cases hwX : w ∈ X
    · exact Finset.mem_insert.mpr (Or.inl (h w hwX hw'))
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw', hwX⟩)
  have h2 : cellSites (cellIdx l v) X (cellIdx l v z) ⊆ fullCell l v (cellIdx l v z) := by
    intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩
  have h3 := (Finset.card_le_card h1).trans (Finset.card_insert_le _ _)
  have h4 := Finset.card_le_card h2
  obtain ⟨h5, h6⟩ := card_fullCell l hl hL v z
  exact ⟨h3, h4, by omega, h4.trans h6⟩

omit [Mesh] in
private lemma weak_bond_off_diagonal (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (v : Tor d L) (κ : ℝ)
        (Y : Finset (Tor d L)) (g : Tor d L → Cfg (Tor d L) → ℂ)
        (a : Fin d) (x : Tor d L),
        5 ≤ l → 16 * l ≤ L → 0 < κ → κ ≤ 1 → IsHoleFamily Y g →
        x ∉ Y → x + Pi.single a 1 ∉ Y →
        cellIdx l v x ≠ cellIdx l v (x + Pi.single a 1) →
        Integrable (fun ω => if weakBond l v κ ω Y a x then
          ‖amplAt l v Y g ω (x + Pi.single a 1) -
            bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0)
          (allMeasure _ _) ∧
        ∫ ω, (if weakBond l v κ ω Y a x then
          ‖amplAt l v Y g ω (x + Pi.single a 1) -
            bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _ ≤
          2 * sqn (hopVec g a x) + C * ((κ ^ 2 + 1 / (l : ℝ) ^ d) *
            (sitePairs l Y x (x + Pi.single a 1) (g x) / (l : ℝ) ^ d +
              nearPairs l Y x (g x) / (l : ℝ) ^ (2 * d)) +
            sqn (g x) / (l : ℝ) ^ (2 * d)) := by
  obtain ⟨C0, hC0, hwall⟩ := wall_error (2 ^ (d + 1))
  refine ⟨16 * C0, by positivity, ?_⟩
  intro _ L _ l v κ Y g a x hl hL hκ hκ' hg hx hy hc
  have hs := sitePairs_nonneg_aux l Y x (x + Pi.single a 1) (g x)
  have hn := nearPairs_nonneg_aux l Y x (g x)
  have hq := sqn_nonneg_aux (g x)
  by_cases hY : ∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v x ∧ cellIdx l v z ≠ cellIdx l v (x + Pi.single a 1)
  swap
  · have hnot (ω : Tor d L → Label (Tor d L)) : ¬weakBond l v κ ω Y a x := fun hw => hY hw.2.2.2.1
    have hhop := sqn_nonneg_aux (hopVec g a x)
    simp only [hnot, ite_false, integral_zero]
    exact ⟨integrable_zero _ _ _, by positivity⟩
  have hphase (ω : Tor d L → Label (Tor d L)) : bondPhase l v ω a x =
      wallPhase (dirVec (ω (cellIdx l v x)).1) (dirVec (ω (cellIdx l v (x + Pi.single a 1))).1) := by
    simp only [bondPhase, ite_eq_right hc]
  simp only [hphase, amplAt]
  change Integrable _ _ ∧ _ ≤ 2 * sqn (fun σ => g (x + Pi.single a 1) σ -
    g x (swapCfg x (x + Pi.single a 1) σ)) + _
  have hne : x + Pi.single a 1 ≠ x := neighbor_ne (by omega) a x _ (Or.inl rfl)
  have hW := measurable_weakBond l v κ Y a x
  have hmemb (ω : Tor d L → Label (Tor d L)) (hω : weakBond l v κ ω Y a x) :
      x ∉ (ω (cellIdx l v x)).2 ∧ x + Pi.single a 1 ∉ (ω (cellIdx l v (x + Pi.single a 1))).2 ∧
        8 * (ω (cellIdx l v x)).2.card ≤ (fullCell l v (cellIdx l v x)).card ∧
        8 * (ω (cellIdx l v (x + Pi.single a 1))).2.card ≤
          (fullCell l v (cellIdx l v (x + Pi.single a 1))).card ∧
        angle (dirVec (ω (cellIdx l v x)).1) (dirVec (ω (cellIdx l v (x + Pi.single a 1))).1) ≤ κ ^ 2 :=
    ⟨hω.2.1, hω.2.2.1, hω.2.2.2.2.1, hω.2.2.2.2.2.1, hω.2.2.2.2.2.2⟩
  generalize hye : x + Pi.single a 1 = y at *
  have hnb : y = x + Pi.single a 1 ∨ y = x - Pi.single a 1 := Or.inl hye.symm
  obtain ⟨hm4, hK, h2m⟩ := scale_nat d l hd hl
  have hA := cell_card_bounds l (by omega) (by omega) v x x (insert x Y) (by
    intro w hw hwc
    rcases Finset.mem_insert.mp hw with h | h
    · exact h
    · exact absurd hwc (hY w h).1)
  have hA' := cell_card_bounds l (by omega) (by omega) v y y (insert y Y) (by
    intro w hw hwc
    rcases Finset.mem_insert.mp hw with h | h
    · exact h
    · exact absurd hwc (hY w h).2)
  have hyA : y ∉ cellSites (cellIdx l v) (insert x Y) (cellIdx l v x) := not_mem_cellSites_ne _ _ y _ hc.symm
  have hyA' : y ∉ cellSites (cellIdx l v) (insert y Y) (cellIdx l v y) := not_mem_cellSites_self _ Y y _
  have hdisj : Disjoint (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x))
      (cellSites (cellIdx l v) (insert y Y) (cellIdx l v y)) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact hc ((Finset.mem_filter.mp hz).2.1.symm.trans (Finset.mem_filter.mp hz').2.1)
  have hyX : y ∉ insert x Y := by simp [hne, hy]
  have hyn : Near (4 * l) x y := near_next_cell l hl hL v x y y a hnb rfl
  have hunion : ∀ q ∈ cellSites (cellIdx l v) (insert x Y) (cellIdx l v x) ∪
      cellSites (cellIdx l v) (insert y Y) (cellIdx l v y), y ≠ q ∧ q ∉ insert x Y ∧ Near (4 * l) x q := by
    intro q hq
    rcases Finset.mem_union.mp hq with h | h
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp h
      exact ⟨fun e => hyA (e ▸ h), h2, near_own_cell l hl hL v x q h1⟩
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp h
      refine ⟨fun e => hyA' (e ▸ h), ?_, near_next_cell l hl hL v x y q a hnb h1⟩
      intro h3
      rcases Finset.mem_insert.mp h3 with h4 | h4
      · exact hc (by rw [← h1, h4])
      · exact h2 (Finset.mem_insert_of_mem h4)
  have hS1 := sum_le_sitePairs l Y _ x y (g x) hyX hunion
  have hS2 := sum_le_nearPairs l Y (insert y (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x) ∪
      cellSites (cellIdx l v) (insert y Y) (cellIdx l v y))) x (g x) (by
    intro q hq
    rcases Finset.mem_insert.mp hq with h | h
    · rw [h]
      exact ⟨hyX, hyn⟩
    · exact (hunion q h).2)
  have hE := hwall (Tor d L) (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x))
    (cellSites (cellIdx l v) (insert y Y) (cellIdx l v y)) y (l ^ d - 1) κ (g x) hdisj hyA hyA' hm4
    hA.2.2.1 hA'.2.2.1 (hA.2.2.2.trans hK) (hA'.2.2.2.trans hK) hκ hκ'
  have hlam : (0 : ℝ) < (l : ℝ) ^ d := by
    have : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
    positivity
  have hmpos : (0 : ℝ) < ((l ^ d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < l ^ d - 1 by omega)
  have h2m' : (l : ℝ) ^ d ≤ 2 * ((l ^ d - 1 : ℕ) : ℝ) := by exact_mod_cast h2m
  have hE' := hE.trans (wall_scale hC0.le (sq_nonneg κ) hlam hmpos h2m' hS1
    (Finset.sum_nonneg fun q _ => pairE_nonneg_aux y q (g x)) hS2
    (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => pairE_nonneg_aux p q (g x)) hq)
  have hpow : ((l : ℝ) ^ d) ^ 2 = (l : ℝ) ^ (2 * d) := by
    rw [← pow_mul, mul_comm]
  rw [hpow] at hE'
  have hmain := wall_integral (cellIdx l v) Y x y hc hx hy κ (g x) (g y) (hg.2 x) (hg.2 y)
    (fun ω => weakBond l v κ ω Y a x) hW (by
      intro ω hω
      obtain ⟨h1, h2, h3, h4, h5⟩ := hmemb ω hω
      have h6 := hA.1
      have h7 := hA'.1
      have h8 := hA.2.2.1
      have h9 := hA'.2.2.1
      exact ⟨h1, h2, by omega, by omega, h5⟩) _ (by
      refine le_of_eq_of_le ?_ hE'
      apply integral_congr_ae
      filter_upwards with p
      by_cases hp : wallCond (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x))
          (cellSites (cellIdx l v) (insert y Y) (cellIdx l v y)) κ p.1 p.2
      · exact (ite_eq_left hp).trans (Eq.symm (ite_eq_left hp))
      · exact (ite_eq_right hp).trans (Eq.symm (ite_eq_right hp)))
  refine ⟨hmain.1, hmain.2.trans (le_of_eq ?_)⟩
  ring

omit [Mesh] in
theorem weak_bond (d : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (v : Tor d L) (κ : ℝ) (Y : Finset (Tor d L))
    (g : Tor d L → Cfg (Tor d L) → ℂ) (a : Fin d) (x : Tor d L), 5 ≤ l → 16 * l ≤ L → 0 < κ → κ ≤ 1 → IsHoleFamily Y g →
    Integrable (fun ω => if weakBond l v κ ω Y a x then
      ‖amplAt l v Y g ω (x + Pi.single a 1) - bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0) (allMeasure _ _) ∧
    ∫ ω, (if weakBond l v κ ω Y a x then
      ‖amplAt l v Y g ω (x + Pi.single a 1) - bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _ ≤
      if cellIdx l v x = cellIdx l v (x + Pi.single a 1) then 0 else
        2 * sqn (hopVec g a x) + C * ((κ ^ 2 + 1 / (l : ℝ) ^ d) *
          (sitePairs l Y x (x + Pi.single a 1) (g x) / (l : ℝ) ^ d + nearPairs l Y x (g x) / (l : ℝ) ^ (2 * d)) +
          sqn (g x) / (l : ℝ) ^ (2 * d)) := by
  obtain ⟨C, hC, hest⟩ := weak_bond_off_diagonal d hd
  refine ⟨C, hC, ?_⟩
  intro _ L inst l v κ Y g a x hl hL hκ hκ' hg
  by_cases hc : cellIdx l v x = cellIdx l v (x + Pi.single a 1)
  · simp [weakBond, hc]
  · by_cases hh : x ∈ Y ∨ x + Pi.single a 1 ∈ Y
    · have hnot (ω : Tor d L → Label (Tor d L)) :
          ¬weakBond l v κ ω Y a x := by
        intro hw
        rcases hh with hx | hy
        · exact (hw.2.2.2.1 x hx).1 rfl
        · exact (hw.2.2.2.1 (x + Pi.single a 1) hy).2 rfl
      have hs := sitePairs_nonneg_aux l Y x (x + Pi.single a 1) (g x)
      have hn := nearPairs_nonneg_aux l Y x (g x)
      have hq := sqn_nonneg_aux (g x)
      have hhop := sqn_nonneg_aux (hopVec g a x)
      have hrhs :
          0 ≤ 2 * sqn (hopVec g a x) + C * ((κ ^ 2 + 1 / (l : ℝ) ^ d) *
            (sitePairs l Y x (x + Pi.single a 1) (g x) / (l : ℝ) ^ d +
              nearPairs l Y x (g x) / (l : ℝ) ^ (2 * d)) +
            sqn (g x) / (l : ℝ) ^ (2 * d)) := by
        positivity
      constructor
      · refine (integrable_zero (Tor d L → Label (Tor d L)) ℝ
          (allMeasure _ _)).congr ?_
        filter_upwards [] with ω
        simp only [Pi.zero_apply, hnot, ite_false]
      · simpa only [hnot, ite_false, integral_zero, ite_eq_right hc] using hrhs
    · have hx : x ∉ Y := fun hx => hh (Or.inl hx)
      have hy : x + Pi.single a 1 ∉ Y := fun hy => hh (Or.inr hy)
      simpa only [ite_eq_right hc] using
        hest L l v κ Y g a x hl hL hκ hκ' hg hx hy hc

end WeakExchange.Flex
