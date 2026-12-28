-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from HubbardDoping/Body/Bonds.lean to bound dropped bonds uniformly over meshes.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexDefs
public import WeakExchange.FlexCells
public import WeakExchange.FlexBonds
import all WeakExchange.FlexBonds
import all HubbardDoping.Body.Bonds
import Mathlib

/-! # A uniform bound on the probability of an endpoint of a dropped bond -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex.Marks

open HubbardDoping.Body HubbardDoping.Spin MeasureTheory Classical
open scoped BigOperators ComplexConjugate Matrix

section Events

variable [Mesh] {d L : ℕ} [NeZero L]

private lemma measurable_marked_event
    (l : ℕ) (v : Tor d L) (κ : ℝ) (Y : Finset (Tor d L)) (x : Tor d L) :
    MeasurableSet {ω : Tor d L → Label (Tor d L) |
      ∃ a, droppedBond l v κ ω Y a x ∨
        droppedBond l v κ ω Y a (x - Pi.single a 1)} := by
  have hd (a : Fin d) (z : Tor d L) :
      MeasurableSet {ω : Tor d L → Label (Tor d L) | droppedBond l v κ ω Y a z} :=
    (measurable_freeBond l v a z).compl.inter
      (measurable_weakBond l v κ Y a z).compl
  have hset :
      {ω : Tor d L → Label (Tor d L) |
        ∃ a, droppedBond l v κ ω Y a x ∨
          droppedBond l v κ ω Y a (x - Pi.single a 1)} =
      ⋃ a : Fin d,
        ({ω : Tor d L → Label (Tor d L) | droppedBond l v κ ω Y a x} ∪
          {ω : Tor d L → Label (Tor d L) |
            droppedBond l v κ ω Y a (x - Pi.single a 1)}) := by
    ext ω
    simp
  rw [hset]
  exact MeasurableSet.iUnion fun a => (hd a x).union (hd a (x - Pi.single a 1))

/-- The labels for which the bond between `x` and its neighbour `y` can be dropped, if `x` is not flipped. -/
private def BadPair (l : ℕ) (v : Tor d L) (κ : ℝ) (ω : Tor d L → Label (Tor d L)) (x y : Tor d L) : Prop :=
  (fullCell l v (cellIdx l v x)).card < 8 * (ω (cellIdx l v x)).2.card ∨
  (fullCell l v (cellIdx l v y)).card < 8 * (ω (cellIdx l v y)).2.card ∨
  (y ∈ (ω (cellIdx l v y)).2 ∧ 8 * (ω (cellIdx l v y)).2.card ≤ (fullCell l v (cellIdx l v y)).card) ∨
  (cellIdx l v x ≠ cellIdx l v y ∧ 8 * (ω (cellIdx l v x)).2.card ≤ (fullCell l v (cellIdx l v x)).card ∧
    8 * (ω (cellIdx l v y)).2.card ≤ (fullCell l v (cellIdx l v y)).card ∧
    κ ^ 2 < angle (dirVec (ω (cellIdx l v x)).1) (dirVec (ω (cellIdx l v y)).1))

private lemma badPair_of_dropped_left (l : ℕ) (v : Tor d L) (κ : ℝ) (ω : Tor d L → Label (Tor d L))
    (Y : Finset (Tor d L)) (a : Fin d) (x : Tor d L) (hx : x ∉ (ω (cellIdx l v x)).2)
    (hY : ∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v x ∧ cellIdx l v z ≠ cellIdx l v (x + Pi.single a 1))
    (h : droppedBond l v κ ω Y a x) : BadPair l v κ ω x (x + Pi.single a 1) := by
  unfold droppedBond freeBond weakBond at h
  unfold BadPair
  generalize x + Pi.single a 1 = y at *
  by_contra hbad
  push Not at hbad
  obtain ⟨h1, h2, h3, h4⟩ := hbad
  have hy : y ∉ (ω (cellIdx l v y)).2 := fun hy => absurd (h3 hy) (not_lt.mpr h2)
  by_cases hc : cellIdx l v x = cellIdx l v y
  · exact h.1 ⟨hc, hx, by rw [hc]; exact hy⟩
  · exact h.2 ⟨hc, hx, hy, hY, h1, h2, h4 hc h1 h2⟩

private lemma badPair_of_dropped_right (l : ℕ) (v : Tor d L) (κ : ℝ) (ω : Tor d L → Label (Tor d L))
    (Y : Finset (Tor d L)) (a : Fin d) (x : Tor d L) (hx : x ∉ (ω (cellIdx l v x)).2)
    (hY : ∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v x ∧ cellIdx l v z ≠ cellIdx l v (x - Pi.single a 1))
    (h : droppedBond l v κ ω Y a (x - Pi.single a 1)) : BadPair l v κ ω x (x - Pi.single a 1) := by
  unfold droppedBond freeBond weakBond at h
  rw [sub_add_cancel] at h
  unfold BadPair
  generalize x - Pi.single a 1 = y at *
  by_contra hbad
  push Not at hbad
  obtain ⟨h1, h2, h3, h4⟩ := hbad
  have hy : y ∉ (ω (cellIdx l v y)).2 := fun hy => absurd (h3 hy) (not_lt.mpr h2)
  by_cases hc : cellIdx l v y = cellIdx l v x
  · exact h.1 ⟨hc, hy, by rw [hc]; exact hx⟩
  · exact h.2 ⟨hc, hy, hx, fun z hz => (hY z hz).symm, h2, h1,
      by rw [angle_symm]; exact h4 (Ne.symm hc) h1 h2⟩

end Events

private lemma neighbor_bound (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (v : Tor d L) (κ : ℝ) (Y : Finset (Tor d L)) (Ψ : Cfg (Tor d L) → ℂ)
        (a : Fin d) (x y : Tor d L), 5 ≤ l → 16 * l ≤ L → 0 < κ → κ ≤ 1 → Dummy (insert x Y) Ψ →
        (y = x + Pi.single a 1 ∨ y = x - Pi.single a 1) → (¬∃ z ∈ Y, Near (4 * l) x z) →
        ∃ F : (Tor d L → Label (Tor d L)) → ℝ, Integrable F (allMeasure _ _) ∧ (∀ ω, 0 ≤ F ω) ∧
          (∀ ω, BadPair l v κ ω x y → ‖ampl (cellIdx l v) (insert x Y) ω Ψ‖ ^ 2 ≤ F ω) ∧
          ∫ ω, F ω ∂allMeasure _ _ ≤ C / κ ^ 4 * (sitePairs l Y x y Ψ / (l : ℝ) ^ d +
            nearPairs l Y x Ψ / (l : ℝ) ^ (2 * d) + sqn Ψ / (l : ℝ) ^ (2 * d)) := by
  obtain ⟨C0, hC0, hang⟩ := large_angle (2 ^ (d + 1))
  refine ⟨264 + 4 * C0, by positivity, ?_⟩
  intro _ L _ l v κ Y Ψ a x y hl hL hκ hκ' hΨ hnb hY
  have hs := sitePairs_nonneg_aux l Y x y Ψ
  have hn := nearPairs_nonneg_aux l Y x Ψ
  have hq := sqn_nonneg_aux Ψ
  have hne : y ≠ x := neighbor_ne (by omega) a x y hnb
  have hYx (z : Tor d L) (hz : z ∈ Y) : cellIdx l v z ≠ cellIdx l v x :=
    fun h => hY ⟨z, hz, near_own_cell l hl hL v x z h⟩
  have hYy (z : Tor d L) (hz : z ∈ Y) : cellIdx l v z ≠ cellIdx l v y :=
    fun h => hY ⟨z, hz, near_next_cell l hl hL v x y z a hnb h⟩
  have hyY : y ∉ Y := fun h => hYy y h rfl
  have hyX : y ∉ insert x Y := by simp [hne, hyY]
  obtain ⟨hm4, hK, h2m⟩ := scale_nat d l hd hl
  have hA := cell_card_bounds l (by omega) (by omega) v x x (insert x Y) (by
    intro w hw hwc
    rcases Finset.mem_insert.mp hw with h | h
    · exact h
    · exact absurd hwc (hYx w h))
  have hA' := cell_card_bounds l (by omega) (by omega) v y x (insert x Y) (by
    intro w hw hwc
    rcases Finset.mem_insert.mp hw with h | h
    · exact h
    · exact absurd hwc (hYy w h))
  have hSx : ∀ q ∈ cellSites (cellIdx l v) (insert x Y) (cellIdx l v x), q ∉ insert x Y ∧ Near (4 * l) x q := by
    intro q hq
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hq
    exact ⟨h2, near_own_cell l hl hL v x q h1⟩
  have hSy : ∀ q ∈ cellSites (cellIdx l v) (insert x Y) (cellIdx l v y), q ∉ insert x Y ∧ Near (4 * l) x q := by
    intro q hq
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hq
    exact ⟨h2, near_next_cell l hl hL v x y q a hnb h1⟩
  have hyA' : y ∈ cellSites (cellIdx l v) (insert x Y) (cellIdx l v y) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hyX⟩
  have hlam : (0 : ℝ) < (l : ℝ) ^ d := by
    have : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
    positivity
  have hpow : (l : ℝ) ^ (2 * d) = ((l : ℝ) ^ d) ^ 2 := by
    rw [← pow_mul, mul_comm]
  have h2m' : (l : ℝ) ^ d ≤ 2 * ((l ^ d - 1 : ℕ) : ℝ) := by exact_mod_cast h2m
  have hmpos : (0 : ℝ) < ((l ^ d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < l ^ d - 1 by omega)
  have hAr : ((l ^ d - 1 : ℕ) : ℝ) ≤ ((cellSites (cellIdx l v) (insert x Y) (cellIdx l v x)).card : ℝ) := by
    exact_mod_cast hA.2.2.1
  have hAr' : ((l ^ d - 1 : ℕ) : ℝ) ≤ ((cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)).card : ℝ) := by
    exact_mod_cast hA'.2.2.1
  have hf1 := flips_integral (cellIdx l v) (insert x Y) Ψ hΨ (cellIdx l v x)
  have hf2 := flips_integral (cellIdx l v) (insert x Y) Ψ hΨ (cellIdx l v y)
  have hf3 := flip_integral (cellIdx l v) (insert x Y) Ψ hΨ (cellIdx l v y) y hyA'
  have hb (S : Finset (Tor d L)) (hS : ∀ q ∈ S, q ∉ insert x Y ∧ Near (4 * l) x q)
      (hc : ((l ^ d - 1 : ℕ) : ℝ) ≤ (S.card : ℝ)) :
      32 / (S.card : ℝ) ^ 2 * ∑ p ∈ S, ∑ q ∈ S.erase p, pairE p q Ψ ≤
        128 * (nearPairs l Y x Ψ / ((l : ℝ) ^ d) ^ 2) := by
    have h1 := sum_le_nearPairs l Y S x Ψ hS
    have h2 := scale_two hlam (hmpos.trans_le hc) (h2m'.trans (by linarith)) hn
    calc
      _ ≤ 32 / (S.card : ℝ) ^ 2 * nearPairs l Y x Ψ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 32 * (nearPairs l Y x Ψ / (S.card : ℝ) ^ 2) := by ring
      _ ≤ _ := by linarith
  have hb1 := hf1.2.trans (hb _ hSx hAr)
  have hb2 := hf2.2.trans (hb _ hSy hAr')
  have hb3 : 4 / ((cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)).card : ℝ) *
      ∑ q ∈ (cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)).erase y, pairE y q Ψ ≤
        8 * (sitePairs l Y x y Ψ / (l : ℝ) ^ d) := by
    have h1 := sum_le_sitePairs l Y ((cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)).erase y) x y Ψ hyX
      (fun q hq => ⟨(Finset.ne_of_mem_erase hq).symm, hSy q (Finset.mem_of_mem_erase hq)⟩)
    have h2 := scale_one hlam (hmpos.trans_le hAr') (h2m'.trans (by linarith)) hs
    calc
      _ ≤ 4 / ((cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)).card : ℝ) * sitePairs l Y x y Ψ :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 * (sitePairs l Y x y Ψ / ((cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)).card : ℝ)) := by ring
      _ ≤ _ := by linarith
  have hb3' := hf3.2.trans hb3
  have hκ4 : 0 < κ ^ 4 := by positivity
  have hκ1 : 1 ≤ 1 / κ ^ 4 := by
    rw [le_div_iff₀ hκ4, one_mul]
    exact pow_le_one₀ hκ.le hκ'
  have hsl : 0 ≤ sitePairs l Y x y Ψ / (l : ℝ) ^ d := by positivity
  have hnl : 0 ≤ nearPairs l Y x Ψ / ((l : ℝ) ^ d) ^ 2 := by positivity
  have hql : 0 ≤ sqn Ψ / ((l : ℝ) ^ d) ^ 2 := by positivity
  -- the contribution of different directions
  obtain ⟨G, hG, hG0, hGb, hGi⟩ : ∃ G : (Tor d L → Label (Tor d L)) → ℝ, Integrable G (allMeasure _ _) ∧
      (∀ ω, 0 ≤ G ω) ∧ (∀ ω, cellIdx l v x ≠ cellIdx l v y →
        8 * (ω (cellIdx l v x)).2.card ≤ (fullCell l v (cellIdx l v x)).card →
        8 * (ω (cellIdx l v y)).2.card ≤ (fullCell l v (cellIdx l v y)).card →
        κ ^ 2 < angle (dirVec (ω (cellIdx l v x)).1) (dirVec (ω (cellIdx l v y)).1) →
        ‖ampl (cellIdx l v) (insert x Y) ω Ψ‖ ^ 2 ≤ G ω) ∧
      ∫ ω, G ω ∂allMeasure _ _ ≤ 4 * C0 * (1 / κ ^ 4) *
        (nearPairs l Y x Ψ / ((l : ℝ) ^ d) ^ 2 + sqn Ψ / ((l : ℝ) ^ d) ^ 2) := by
    by_cases hc : cellIdx l v x = cellIdx l v y
    · refine ⟨fun _ => 0, integrable_zero _ _ _, fun _ => le_rfl, fun _ h => absurd hc h, ?_⟩
      rw [integral_zero]
      positivity
    have hdisj : Disjoint (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x))
        (cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)) := by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      exact hc ((Finset.mem_filter.mp hz).2.1.symm.trans (Finset.mem_filter.mp hz').2.1)
    have hE := hang (Tor d L) (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x))
      (cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)) (l ^ d - 1) κ Ψ hdisj hm4
      hA.2.2.1 hA'.2.2.1 (hA.2.2.2.trans hK) (hA'.2.2.2.trans hK) hκ hκ'
    have hS := sum_le_nearPairs l Y (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x) ∪
        cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)) x Ψ (by
      intro q hq
      rcases Finset.mem_union.mp hq with h | h
      · exact hSx q h
      · exact hSy q h)
    have hE' : C0 / κ ^ 4 * (pairSum (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x) ∪
        cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)) Ψ / ((l ^ d - 1 : ℕ) : ℝ) ^ 2 +
          sqn Ψ / ((l ^ d - 1 : ℕ) : ℝ) ^ 2) ≤ 4 * C0 * (1 / κ ^ 4) *
        (nearPairs l Y x Ψ / ((l : ℝ) ^ d) ^ 2 + sqn Ψ / ((l : ℝ) ^ d) ^ 2) := by
      have h1 : pairSum (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x) ∪
          cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)) Ψ / ((l ^ d - 1 : ℕ) : ℝ) ^ 2 ≤
            nearPairs l Y x Ψ / ((l ^ d - 1 : ℕ) : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hS (by positivity)
      have h2 := scale_two hlam hmpos h2m' hn
      have h3 := scale_two hlam hmpos h2m' hq
      calc
        _ ≤ C0 / κ ^ 4 * (4 * (nearPairs l Y x Ψ / ((l : ℝ) ^ d) ^ 2) + 4 * (sqn Ψ / ((l : ℝ) ^ d) ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
        _ = _ := by ring
    have h := angle_integral (cellIdx l v) (insert x Y) Ψ hΨ (cellIdx l v x) (cellIdx l v y) hc κ _ (by
      refine le_of_eq_of_le ?_ (hE.trans hE')
      apply integral_congr_ae
      filter_upwards with p
      by_cases hp : angleCond (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x))
          (cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)) κ p.1 p.2
      · exact (ite_eq_left hp).trans (Eq.symm (ite_eq_left hp))
      · exact (ite_eq_right hp).trans (Eq.symm (ite_eq_right hp)))
    refine ⟨_, h.1, fun ω => ite_sq_nonneg _ _ (sq_nonneg _), fun ω _ h1 h2 h3 => ?_, h.2⟩
    have h4 := hA.1
    have h5 := hA'.1
    have h6 := hA.2.2.1
    have h7 := hA'.2.2.1
    rw [ite_eq_left (show angleCond _ _ κ _ _ from ⟨by omega, by omega, h3⟩)]
  refine ⟨fun ω => ((if (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x)).card <
        16 * (ω (cellIdx l v x)).2.card then ‖ampl (cellIdx l v) (insert x Y) ω Ψ‖ ^ 2 else 0) +
      (if (cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)).card <
        16 * (ω (cellIdx l v y)).2.card then ‖ampl (cellIdx l v) (insert x Y) ω Ψ‖ ^ 2 else 0)) +
      ((if y ∈ (ω (cellIdx l v y)).2 ∧ 4 * (ω (cellIdx l v y)).2.card ≤
        (cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)).card then
          ‖ampl (cellIdx l v) (insert x Y) ω Ψ‖ ^ 2 else 0) + G ω),
    (hf1.1.add hf2.1).add (hf3.1.add hG), ?_, ?_, ?_⟩
  · intro ω
    exact add_nonneg (add_nonneg (ite_sq_nonneg _ _ (sq_nonneg _)) (ite_sq_nonneg _ _ (sq_nonneg _)))
      (add_nonneg (ite_sq_nonneg _ _ (sq_nonneg _)) (hG0 ω))
  · intro ω hω
    have h1 := ite_sq_nonneg ((cellSites (cellIdx l v) (insert x Y) (cellIdx l v x)).card <
        16 * (ω (cellIdx l v x)).2.card) _ (sq_nonneg ‖ampl (cellIdx l v) (insert x Y) ω Ψ‖)
    have h2 := ite_sq_nonneg ((cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)).card <
        16 * (ω (cellIdx l v y)).2.card) _ (sq_nonneg ‖ampl (cellIdx l v) (insert x Y) ω Ψ‖)
    have h3 := ite_sq_nonneg (y ∈ (ω (cellIdx l v y)).2 ∧ 4 * (ω (cellIdx l v y)).2.card ≤
        (cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)).card) _
          (sq_nonneg ‖ampl (cellIdx l v) (insert x Y) ω Ψ‖)
    have h4 := hG0 ω
    have c1 := hA.2.1
    have c2 := hA'.2.1
    have c3 := hA'.1
    have c4 := hA'.2.2.1
    beta_reduce
    rcases hω with h | h | ⟨h, h'⟩ | ⟨h, h', h'', h'''⟩
    · rw [ite_eq_left (show (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x)).card <
        16 * (ω (cellIdx l v x)).2.card by omega)]
      linarith
    · rw [ite_eq_left (show (cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)).card <
        16 * (ω (cellIdx l v y)).2.card by omega)]
      linarith
    · rw [ite_eq_left (show y ∈ (ω (cellIdx l v y)).2 ∧ 4 * (ω (cellIdx l v y)).2.card ≤
        (cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)).card from ⟨h, by omega⟩)]
      linarith
    · have := hGb ω h h' h'' h'''
      linarith
  · have hi : ∫ ω : Tor d L → Label (Tor d L), (((if (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x)).card <
        16 * (ω (cellIdx l v x)).2.card then ‖ampl (cellIdx l v) (insert x Y) ω Ψ‖ ^ 2 else 0) +
      (if (cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)).card <
        16 * (ω (cellIdx l v y)).2.card then ‖ampl (cellIdx l v) (insert x Y) ω Ψ‖ ^ 2 else 0)) +
      ((if y ∈ (ω (cellIdx l v y)).2 ∧ 4 * (ω (cellIdx l v y)).2.card ≤
        (cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)).card then
          ‖ampl (cellIdx l v) (insert x Y) ω Ψ‖ ^ 2 else 0) + G ω)) ∂allMeasure _ _ = _ :=
      (integral_add (hf1.1.add hf2.1) (hf3.1.add hG)).trans
        (congrArg₂ (· + ·) (integral_add hf1.1 hf2.1) (integral_add hf3.1 hG))
    refine (le_of_eq hi).trans ((add_le_add (add_le_add hb1 hb2) (add_le_add hb3' hGi)).trans ?_)
    rw [hpow]
    have e1 : 256 * (nearPairs l Y x Ψ / ((l : ℝ) ^ d) ^ 2) ≤
        1 / κ ^ 4 * (256 * (nearPairs l Y x Ψ / ((l : ℝ) ^ d) ^ 2)) := le_mul_of_one_le_left (by positivity) hκ1
    have e2 : 8 * (sitePairs l Y x y Ψ / (l : ℝ) ^ d) ≤
        1 / κ ^ 4 * (8 * (sitePairs l Y x y Ψ / (l : ℝ) ^ d)) := le_mul_of_one_le_left (by positivity) hκ1
    have e3 : (264 + 4 * C0) / κ ^ 4 * (sitePairs l Y x y Ψ / (l : ℝ) ^ d +
        nearPairs l Y x Ψ / ((l : ℝ) ^ d) ^ 2 + sqn Ψ / ((l : ℝ) ^ d) ^ 2) =
        1 / κ ^ 4 * (256 * (nearPairs l Y x Ψ / ((l : ℝ) ^ d) ^ 2)) +
        1 / κ ^ 4 * (8 * (sitePairs l Y x y Ψ / (l : ℝ) ^ d)) +
        4 * C0 * (1 / κ ^ 4) * (nearPairs l Y x Ψ / ((l : ℝ) ^ d) ^ 2 + sqn Ψ / ((l : ℝ) ^ d) ^ 2) +
        1 / κ ^ 4 * ((256 + 4 * C0) * (sitePairs l Y x y Ψ / (l : ℝ) ^ d) +
          8 * (nearPairs l Y x Ψ / ((l : ℝ) ^ d) ^ 2) + 264 * (sqn Ψ / ((l : ℝ) ^ d) ^ 2)) := by ring
    have e4 : 0 ≤ 1 / κ ^ 4 * ((256 + 4 * C0) * (sitePairs l Y x y Ψ / (l : ℝ) ^ d) +
          8 * (nearPairs l Y x Ψ / ((l : ℝ) ^ d) ^ 2) + 264 * (sqn Ψ / ((l : ℝ) ^ d) ^ 2)) := by positivity
    rw [e3]
    linarith

private lemma marked_site_far (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (v : Tor d L) (κ : ℝ)
        (Y : Finset (Tor d L)) (g : Tor d L → Cfg (Tor d L) → ℂ)
        (x : Tor d L),
        5 ≤ l → 16 * l ≤ L → 0 < κ → κ ≤ 1 → IsHoleFamily Y g →
        (¬∃ z ∈ Y, Near (4 * l) x z) →
        ∫ ω, (if ∃ a, droppedBond l v κ ω Y a x ∨
            droppedBond l v κ ω Y a (x - Pi.single a 1) then
          ‖amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _ ≤
          C / κ ^ 4 *
            ((∑ a, (sitePairs l Y x (x + Pi.single a 1) (g x) +
              sitePairs l Y x (x - Pi.single a 1) (g x))) / (l : ℝ) ^ d +
              nearPairs l Y x (g x) / (l : ℝ) ^ (2 * d) +
              sqn (g x) / (l : ℝ) ^ (2 * d)) := by
  obtain ⟨C, hC, hest⟩ := neighbor_bound d hd
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨2 * d * C, by positivity, ?_⟩
  intro _ L _ l v κ Y g x hl hL hκ hκ' hg hY
  choose F hFi hF0 hFb hFe using fun a : Fin d =>
    hest L l v κ Y (g x) a x (x + Pi.single a 1) hl hL hκ hκ' (hg.2 x) (Or.inl rfl) hY
  choose F' hFi' hF0' hFb' hFe' using fun a : Fin d =>
    hest L l v κ Y (g x) a x (x - Pi.single a 1) hl hL hκ hκ' (hg.2 x) (Or.inr rfl) hY
  have hs (y : Tor d L) := sitePairs_nonneg_aux l Y x y (g x)
  have hn := nearPairs_nonneg_aux l Y x (g x)
  have hq := sqn_nonneg_aux (g x)
  have hsumi : Integrable (fun ω => ∑ a, (F a ω + F' a ω)) (allMeasure (Tor d L) (Tor d L)) :=
    integrable_finsetSum _ fun a _ => (hFi a).add (hFi' a)
  have hle (ω : Tor d L → Label (Tor d L)) :
      (if ∃ a, droppedBond l v κ ω Y a x ∨ droppedBond l v κ ω Y a (x - Pi.single a 1) then
          ‖amplAt l v Y g ω x‖ ^ 2 else 0) ≤ ∑ a, (F a ω + F' a ω) := by
    have hnn : ∀ a ∈ (Finset.univ : Finset (Fin d)), 0 ≤ F a ω + F' a ω :=
      fun a _ => add_nonneg (hF0 a ω) (hF0' a ω)
    split_ifs with h
    · by_cases hxB : x ∈ (ω (cellIdx l v x)).2
      · have h0 : amplAt l v Y g ω x = 0 := by
          apply ampl_zero_of_not_subset _ _ ω _ (cellIdx l v x)
          intro hsub
          exact not_mem_cellSites_self _ Y x _ (hsub hxB)
        rw [h0, norm_zero]
        simpa using Finset.sum_nonneg hnn
      · obtain ⟨a, ha⟩ := h
        have hYa (y : Tor d L) (hy : y = x + Pi.single a 1 ∨ y = x - Pi.single a 1) (z : Tor d L) (hz : z ∈ Y) :
            cellIdx l v z ≠ cellIdx l v x ∧ cellIdx l v z ≠ cellIdx l v y :=
          ⟨fun h => hY ⟨z, hz, near_own_cell l hl hL v x z h⟩,
            fun h => hY ⟨z, hz, near_next_cell l hl hL v x y z a hy h⟩⟩
        refine le_trans ?_ (Finset.single_le_sum hnn (Finset.mem_univ a))
        rcases ha with ha | ha
        · exact (hFb a ω (badPair_of_dropped_left l v κ ω Y a x hxB (hYa _ (Or.inl rfl)) ha)).trans
            (le_add_of_nonneg_right (hF0' a ω))
        · exact (hFb' a ω (badPair_of_dropped_right l v κ ω Y a x hxB (hYa _ (Or.inr rfl)) ha)).trans
            (le_add_of_nonneg_left (hF0 a ω))
    · exact Finset.sum_nonneg hnn
  have hint : ∫ ω, (∑ a, (F a ω + F' a ω)) ∂allMeasure (Tor d L) (Tor d L) =
      ∑ a, (∫ ω, F a ω ∂allMeasure (Tor d L) (Tor d L) + ∫ ω, F' a ω ∂allMeasure (Tor d L) (Tor d L)) := by
    refine (integral_finsetSum Finset.univ fun a _ => (hFi a).add (hFi' a)).trans ?_
    exact Finset.sum_congr rfl fun a _ => integral_add (hFi a) (hFi' a)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ite_sq_nonneg _ _ (sq_nonneg _)) hsumi
    (Filter.Eventually.of_forall hle)).trans ?_
  rw [hint]
  have hN : 0 ≤ nearPairs l Y x (g x) / (l : ℝ) ^ (2 * d) + sqn (g x) / (l : ℝ) ^ (2 * d) := by positivity
  have hS : 0 ≤ (∑ a, (sitePairs l Y x (x + Pi.single a 1) (g x) +
      sitePairs l Y x (x - Pi.single a 1) (g x))) / (l : ℝ) ^ d :=
    div_nonneg (Finset.sum_nonneg fun a _ => add_nonneg (hs _) (hs _)) (by positivity)
  calc
    _ ≤ ∑ a : Fin d, (C / κ ^ 4 * ((sitePairs l Y x (x + Pi.single a 1) (g x) +
          sitePairs l Y x (x - Pi.single a 1) (g x)) / (l : ℝ) ^ d) +
        C / κ ^ 4 * (2 * (nearPairs l Y x (g x) / (l : ℝ) ^ (2 * d) + sqn (g x) / (l : ℝ) ^ (2 * d)))) := by
      apply Finset.sum_le_sum
      intro a _
      refine (add_le_add (hFe a) (hFe' a)).trans (le_of_eq ?_)
      ring
    _ = C / κ ^ 4 * ((∑ a, (sitePairs l Y x (x + Pi.single a 1) (g x) +
          sitePairs l Y x (x - Pi.single a 1) (g x))) / (l : ℝ) ^ d +
        2 * d * (nearPairs l Y x (g x) / (l : ℝ) ^ (2 * d) + sqn (g x) / (l : ℝ) ^ (2 * d))) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ C / κ ^ 4 * (2 * d * ((∑ a, (sitePairs l Y x (x + Pi.single a 1) (g x) +
          sitePairs l Y x (x - Pi.single a 1) (g x))) / (l : ℝ) ^ d) +
        2 * d * (nearPairs l Y x (g x) / (l : ℝ) ^ (2 * d) + sqn (g x) / (l : ℝ) ^ (2 * d))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (le_mul_of_one_le_left hS (by linarith)) le_rfl
    _ = _ := by ring

/-- The probability that `x` is an end of a dropped bond (Proposition 4.1). -/
theorem marked_site (d : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (v : Tor d L) (κ : ℝ) (Y : Finset (Tor d L))
    (g : Tor d L → Cfg (Tor d L) → ℂ) (x : Tor d L), 5 ≤ l → 16 * l ≤ L → 0 < κ → κ ≤ 1 → IsHoleFamily Y g →
    Integrable (fun ω => if ∃ a, droppedBond l v κ ω Y a x ∨ droppedBond l v κ ω Y a (x - Pi.single a 1) then
      ‖amplAt l v Y g ω x‖ ^ 2 else 0) (allMeasure _ _) ∧
    ∫ ω, (if ∃ a, droppedBond l v κ ω Y a x ∨ droppedBond l v κ ω Y a (x - Pi.single a 1) then
      ‖amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _ ≤
      (if ∃ z ∈ Y, Near (4 * l) x z then sqn (g x) else 0) +
        C / κ ^ 4 * ((∑ a, (sitePairs l Y x (x + Pi.single a 1) (g x) + sitePairs l Y x (x - Pi.single a 1) (g x))) /
          (l : ℝ) ^ d + nearPairs l Y x (g x) / (l : ℝ) ^ (2 * d) + sqn (g x) / (l : ℝ) ^ (2 * d)) := by
  obtain ⟨C, hC, hest⟩ := marked_site_far d hd
  refine ⟨C, hC, ?_⟩
  intro _ L inst l v κ Y g x hl hL hκ hκ' hg
  have hb :
      Integrable (fun ω => if ∃ a, droppedBond l v κ ω Y a x ∨
          droppedBond l v κ ω Y a (x - Pi.single a 1) then
        ‖amplAt l v Y g ω x‖ ^ 2 else 0) (allMeasure _ _) ∧
      ∫ ω, (if ∃ a, droppedBond l v κ ω Y a x ∨
          droppedBond l v κ ω Y a (x - Pi.single a 1) then
        ‖amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _ ≤ sqn (g x) := by
    simpa only [amplAt] using
      (restricted_ampl_integral (cellIdx l v) (insert x Y)
        (g x) (hg.2 x)
        (fun ω => ∃ a, droppedBond l v κ ω Y a x ∨
          droppedBond l v κ ω Y a (x - Pi.single a 1))
        (measurable_marked_event l v κ Y x))
  refine ⟨hb.1, ?_⟩
  by_cases hnear : ∃ z ∈ Y, Near (4 * l) x z
  · have hsum :
        0 ≤ ∑ a : Fin d,
          (sitePairs l Y x (x + Pi.single a 1) (g x) +
            sitePairs l Y x (x - Pi.single a 1) (g x)) := by
      apply Finset.sum_nonneg
      intro a ha
      exact add_nonneg
        (sitePairs_nonneg_aux l Y x (x + Pi.single a 1) (g x))
        (sitePairs_nonneg_aux l Y x (x - Pi.single a 1) (g x))
    have hn := nearPairs_nonneg_aux l Y x (g x)
    have hq := sqn_nonneg_aux (g x)
    have hrest :
        0 ≤ C / κ ^ 4 *
          ((∑ a, (sitePairs l Y x (x + Pi.single a 1) (g x) +
            sitePairs l Y x (x - Pi.single a 1) (g x))) / (l : ℝ) ^ d +
            nearPairs l Y x (g x) / (l : ℝ) ^ (2 * d) +
            sqn (g x) / (l : ℝ) ^ (2 * d)) := by
      positivity
    rw [ite_eq_left hnear]
    exact hb.2.trans (le_add_of_nonneg_right hrest)
  · simpa only [ite_eq_right hnear, zero_add] using
      hest L l v κ Y g x hl hL hκ hκ' hg hnear

end WeakExchange.Flex.Marks
