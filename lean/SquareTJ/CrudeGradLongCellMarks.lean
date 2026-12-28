-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradLongCellMeanV
public import WeakExchange.FlexMarksSite
public import HubbardDoping.Main.Bridge
import all WeakExchange.FlexBonds
import all WeakExchange.FlexMarksSite
import all HubbardDoping.Body.Bonds
import all HubbardDoping.Body.Reduce
import Mathlib

/-!
# Marked sites in the mean over the translations (`CrudeGradLongCellMarks`)

The line of `W` in (h:eq:before), after the mean. A marked site is an end of a dropped bond in the
sense of [I], or it lies at a wall of a cell with more than `κ² l` flipped spins. The second case
is estimated with the mean number of flipped spins, and it occurs at walls only.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond marked_site

open MeasureTheory

/-- All pairs of a cell. -/
def cellPairs {V : Type} [Fintype V] [DecidableEq V] (A : Finset V) (Ψ : Cfg V → ℂ) : ℝ :=
  ∑ p ∈ A, ∑ q ∈ A.erase p, pairE p q Ψ

lemma pairE_nn {V : Type} [Fintype V] [DecidableEq V] (p q : V) (Ψ : Cfg V → ℂ) :
    0 ≤ pairE p q Ψ := by
  unfold pairE
  positivity

lemma partNorm_nn {V : Type} [Fintype V] [DecidableEq V] (A : Finset V) (ρ Ψ : Cfg V → ℂ) :
    0 ≤ partNorm A ρ Ψ := by
  unfold partNorm
  refine Finset.sum_nonneg fun τ _ => ?_
  split_ifs
  · positivity
  · exact le_rfl

/-- More than `t` flipped spins in a cell, from the mean number of flipped spins. -/
lemma flips_cell {V : Type} [Fintype V] [DecidableEq V] (A : Finset V) (Ψ : Cfg V → ℂ) {t : ℝ}
    (ht : 0 < t) :
    ∫ p, (if ¬((p.2.card : ℝ) ≤ t) then partNorm A (cellVec A p) Ψ else 0) ∂labelMeasure V ≤
      (4 / (t * A.card) + 32 / (A.card : ℝ) ^ 2) * cellPairs A Ψ := by
  obtain ⟨-, hint⟩ := integrable_partNorm_cellVec A Ψ
  have hi : ∀ (s : Finset V → Prop) [DecidablePred s], Integrable (fun p : Label V =>
      if s p.2 then partNorm A (cellVec A p) Ψ else 0) (labelMeasure V) := by
    intro s _
    have hm : MeasurableSet {p : Label V | s p.2} :=
      measurable_snd (MeasurableSet.of_discrete : MeasurableSet {B : Finset V | s B})
    refine (hint.indicator hm).congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    by_cases hp : s p.2
    · rw [ite_eq_left hp]
      exact Set.indicator_of_mem (show p ∈ {p : Label V | s p.2} from hp) _
    · rw [ite_eq_right hp]
      exact Set.indicator_of_notMem (show p ∉ {p : Label V | s p.2} from hp) _
  have h1 : ∀ y ∈ A, Integrable (fun p : Label V =>
      if y ∈ p.2 ∧ 4 * p.2.card ≤ A.card then partNorm A (cellVec A p) Ψ else 0) (labelMeasure V) :=
    fun y _ => hi fun B => y ∈ B ∧ 4 * B.card ≤ A.card
  have h2 : Integrable (fun p : Label V =>
      if A.card < 16 * p.2.card then partNorm A (cellVec A p) Ψ else 0) (labelMeasure V) :=
    hi fun B => A.card < 16 * B.card
  have hS := integrable_finsetSum A h1
  have hadd' : Integrable (fun p : Label V =>
      1 / t * (∑ y ∈ A, if y ∈ p.2 ∧ 4 * p.2.card ≤ A.card then partNorm A (cellVec A p) Ψ else 0) +
        (if A.card < 16 * p.2.card then partNorm A (cellVec A p) Ψ else 0)) (labelMeasure V) :=
    (hS.const_mul (1 / t)).add h2
  have hpt : ∀ p : Label V, (if ¬((p.2.card : ℝ) ≤ t) then partNorm A (cellVec A p) Ψ else 0) ≤
      1 / t * (∑ y ∈ A, if y ∈ p.2 ∧ 4 * p.2.card ≤ A.card then partNorm A (cellVec A p) Ψ else 0) +
        (if A.card < 16 * p.2.card then partNorm A (cellVec A p) Ψ else 0) := by
    intro p
    have hN := partNorm_nn A (cellVec A p) Ψ
    have hs1 : 0 ≤ ∑ y ∈ A, if y ∈ p.2 ∧ 4 * p.2.card ≤ A.card then
        partNorm A (cellVec A p) Ψ else 0 :=
      Finset.sum_nonneg fun y _ => by split_ifs <;> first | exact hN | exact le_rfl
    have hs1' := mul_nonneg (show 0 ≤ 1 / t by positivity) hs1
    have hs2 : 0 ≤ if A.card < 16 * p.2.card then partNorm A (cellVec A p) Ψ else 0 := by
      split_ifs <;> first | exact hN | exact le_rfl
    by_cases h : ¬((p.2.card : ℝ) ≤ t)
    · rw [ite_eq_left h]
      by_cases hsub : p.2 ⊆ A
      · by_cases h4 : 4 * p.2.card ≤ A.card
        · refine le_add_of_le_of_nonneg ?_ hs2
          have hsum : ∑ y ∈ A, (if y ∈ p.2 ∧ 4 * p.2.card ≤ A.card then
              partNorm A (cellVec A p) Ψ else 0) = (p.2.card : ℝ) * partNorm A (cellVec A p) Ψ := by
            simp only [h4, and_true]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr hsub]
          rw [hsum, ← mul_assoc]
          refine le_mul_of_one_le_left hN ?_
          rw [one_div, ← div_eq_inv_mul, one_le_div ht]
          exact (not_le.mp h).le
        · refine le_add_of_nonneg_of_le hs1' ?_
          rw [ite_eq_left (by omega)]
      · have h0 : partNorm A (cellVec A p) Ψ = 0 := by
          have : cellVec A p = 0 := by
            unfold cellVec
            exact ite_eq_right fun h' => hsub h'.1
          simp [this, partNorm]
        have h3 := add_nonneg hs1' hs2
        exact h0.le.trans h3
    · rw [ite_eq_right h]
      exact add_nonneg hs1' hs2
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun p => ?_)
    hadd' (Filter.Eventually.of_forall hpt)).trans ?_
  · simp only [Pi.zero_apply]
    split_ifs <;> first | exact le_rfl | exact partNorm_nn _ _ _
  · have hadd := integral_add (hS.const_mul (1 / t)) h2
    refine (le_of_eq hadd).trans ?_
    rw [integral_const_mul, integral_finsetSum _ h1, add_mul]
    refine add_le_add ?_ (many_flips A Ψ)
    have h3 : ∑ y ∈ A, ∫ p, (if y ∈ p.2 ∧ 4 * p.2.card ≤ A.card then
        partNorm A (cellVec A p) Ψ else 0) ∂labelMeasure V ≤ 4 / (A.card : ℝ) * cellPairs A Ψ := by
      unfold cellPairs
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun y hy => lemma_3_2_flip A y hy Ψ
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
    rw [← mul_assoc]
    congr 1
    rw [div_mul_div_comm, one_mul]

/-- The pairs of a cell near `x` are pairs near `x`. -/
lemma cellPairs_le [Mesh] {L : ℕ} [NeZero L] {l : ℕ} {v : T2 L} {Y : Finset (T2 L)} {x z : T2 L}
    (hI : ∀ q, cellIdx l v q = cellIdx l v z → Near (4 * l) x q) (Ψ : Cfg (T2 L) → ℂ) :
    cellPairs (cellSites (cellIdx l v) (insert x Y) (cellIdx l v z)) Ψ ≤ nearPairs l Y x Ψ := by
  classical
  set A := cellSites (cellIdx l v) (insert x Y) (cellIdx l v z) with hA
  have hmem : ∀ q ∈ A, Near (4 * l) x q ∧ q ∉ insert x Y := fun q hq =>
    ⟨hI q (Finset.mem_filter.mp hq).2.1, (Finset.mem_filter.mp hq).2.2⟩
  have hs : ∀ q, 0 ≤ sitePairs l Y x q Ψ := fun q => sitePairs_nonneg_aux l Y x q Ψ
  have hin : ∀ q ∈ A, ∑ r ∈ A.erase q, pairE q r Ψ ≤ sitePairs l Y x q Ψ := by
    intro q hq
    unfold sitePairs
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun r hr => ?_)) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (A.erase q)) fun r _ _ => ?_)
    · obtain ⟨hr1, hr2⟩ := Finset.mem_erase.mp hr
      rw [ite_eq_left ⟨hr1.symm, (hmem q hq).2, (hmem r hr2).2, (hmem r hr2).1⟩]
    · split_ifs
      · exact pairE_nn _ _ _
      · exact le_rfl
  unfold cellPairs nearPairs
  refine (Finset.sum_le_sum hin).trans ?_
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun q hq => ?_)) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ A) fun q _ _ => ?_)
  · rw [ite_eq_left (hmem q hq).1]
  · split_ifs
    · exact hs q
    · exact le_rfl

/-- The weight of the labels with more than `κ² l` flipped spins in a cell near `x`. -/
lemma many_cell [Mesh] {L : ℕ} [NeZero L] {l : ℕ} (hl : 5 ≤ l) (hL : 16 * l ≤ L) (v : T2 L) {κ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) {Y : Finset (T2 L)} {g : T2 L → Cfg (T2 L) → ℂ}
    (hg : IsHoleFamily Y g) {x z : T2 L}
    (hI : ∀ q, cellIdx l v q = cellIdx l v z → Near (4 * l) x q)
    (hY : ∀ w ∈ Y, cellIdx l v w ≠ cellIdx l v z) :
    Integrable (fun ω : T2 L → Label (T2 L) =>
      if ¬(((ω (cellIdx l v z)).2.card : ℝ) ≤ κ ^ 2 * l) then ‖amplAt l v Y g ω x‖ ^ 2 else 0)
      (allMeasure _ _) ∧
    ∫ ω : T2 L → Label (T2 L), (if ¬(((ω (cellIdx l v z)).2.card : ℝ) ≤ κ ^ 2 * l) then
      ‖amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _ ≤
      40 / (κ ^ 2 * (l : ℝ) ^ 3) * nearPairs l Y x (g x) := by
  classical
  have hlr : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  have hmeas : MeasurableSet {p : Label (T2 L) | ¬((p.2.card : ℝ) ≤ κ ^ 2 * l)} :=
    measurable_snd (MeasurableSet.of_discrete :
      MeasurableSet {B : Finset (T2 L) | ¬((B.card : ℝ) ≤ κ ^ 2 * l)})
  obtain ⟨h1, h2⟩ := integral_one_cell (cellIdx l v) (insert x Y) (g x) (hg.2 x) (cellIdx l v z)
    (fun p : Label (T2 L) => ¬((p.2.card : ℝ) ≤ κ ^ 2 * l)) hmeas
  refine ⟨h1, (le_of_eq h2).trans ?_⟩
  set A := cellSites (cellIdx l v) (insert x Y) (cellIdx l v z) with hA
  refine (flips_cell A (g x) (t := κ ^ 2 * l) (by positivity)).trans ?_
  have hcard := (WeakExchange.Flex.cell_card_bounds (d := 2) l (by omega) (by omega) v z x (insert x Y) (by
    intro w hw hwz
    rcases Finset.mem_insert.mp hw with h | h
    · exact h
    · exact absurd hwz (hY w h))).2.2.1
  rw [← hA] at hcard
  have hc2 : (l : ℝ) ^ 2 / 2 ≤ (A.card : ℝ) := by
    have h3 : l ^ 2 ≤ A.card + 1 := by omega
    have h4 : ((l ^ 2 : ℕ) : ℝ) ≤ ((A.card + 1 : ℕ) : ℝ) := Nat.cast_le.mpr h3
    push_cast at h4
    nlinarith
  have hA0 : (0 : ℝ) < A.card := lt_of_lt_of_le (by positivity) hc2
  have hκl : 0 < κ ^ 2 * (l : ℝ) := by positivity
  have hP : 0 ≤ cellPairs A (g x) := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pairE_nn _ _ _
  refine mul_le_mul ?_ (cellPairs_le hI (g x)) hP (by positivity)
  have e1 : 4 / (κ ^ 2 * l * A.card) ≤ 8 / (κ ^ 2 * (l : ℝ) ^ 3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hc2 hκl.le
    nlinarith
  have e2 : 32 / (A.card : ℝ) ^ 2 ≤ 32 / (κ ^ 2 * (l : ℝ) ^ 3) := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    have h5 : ((l : ℝ) ^ 2 / 2) ^ 2 ≤ (A.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hc2 2
    have h6 : κ ^ 2 * (l : ℝ) ^ 3 ≤ 1 * (l : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ hκ.le hκ1) (by positivity)
    have h7 : (l : ℝ) ^ 3 * 4 ≤ (l : ℝ) ^ 3 * l := by
      refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  calc _ ≤ 8 / (κ ^ 2 * (l : ℝ) ^ 3) + 32 / (κ ^ 2 * (l : ℝ) ^ 3) := add_le_add e1 e2
    _ = _ := by rw [← add_div]; norm_num

/-- The price of a wall next to a cell with many flipped spins. -/
def wallPrice {L : ℕ} [NeZero L] (κ : ℝ) (l : ℕ) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (x : T2 L) : ℝ :=
  80 / (κ ^ 2 * (l : ℝ) ^ 3) * nearPairs l Y x (g x)

lemma wallPrice_nonneg {L : ℕ} [NeZero L] (κ : ℝ) (l : ℕ) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (x : T2 L) : 0 ≤ wallPrice κ l Y g x :=
  mul_nonneg (by positivity) (nearPairs_nonneg_aux l Y x (g x))

/-- **One marked site.** -/
theorem marked_weak : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l b : ℕ) (v : T2 L) (κ : ℝ)
    (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (x : T2 L),
    5 ≤ l → 16 * l ≤ L → 0 < κ → κ ≤ 1 → IsHoleFamily Y g →
    ∫ ω, (@ite ℝ (Marked b κ l v Y ω x) (Classical.propDecidable _) (‖amplAt l v Y g ω x‖ ^ 2) 0)
        ∂allMeasure _ _ ≤
      (@ite ℝ (∃ z ∈ Y, Near (4 * l) x z) (Classical.propDecidable _) (sqn (g x)) 0) +
        C / κ ^ 4 * ((∑ a, (sitePairs l Y x (x + ee a) (g x) + sitePairs l Y x (x - ee a) (g x))) /
          (l : ℝ) ^ 2 + nearPairs l Y x (g x) / (l : ℝ) ^ 4 + sqn (g x) / (l : ℝ) ^ 4) +
        ∑ a, ((if cellIdx l v x = cellIdx l v (x + ee a) then 0 else wallPrice κ l Y g x) +
          (if cellIdx l v (x - ee a) = cellIdx l v (x - ee a + ee a) then 0 else
            wallPrice κ l Y g x)) := by
  classical
  obtain ⟨C, hC, hm⟩ := WeakExchange.Flex.Marks.marked_site 2 (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro _ L _ l b v κ Y g x hl hL hκ hκ1 hg
  obtain ⟨hDi, hDb⟩ := hm L l v κ Y g x hl hL hκ hκ1 hg
  have hW : ∀ a, 0 ≤ (if cellIdx l v x = cellIdx l v (x + ee a) then 0 else wallPrice κ l Y g x) +
      (if cellIdx l v (x - ee a) = cellIdx l v (x - ee a + ee a) then 0 else wallPrice κ l Y g x) := by
    intro a
    have := wallPrice_nonneg κ l Y g x
    split_ifs <;> positivity
  have hWs := Finset.sum_nonneg fun a (_ : a ∈ (Finset.univ : Finset (Fin 2))) => hW a
  have hsq : 0 ≤ sqn (g x) := sqnG_nonneg _
  have hnn : ∀ ω, 0 ≤ (if Marked b κ l v Y ω x then ‖amplAt l v Y g ω x‖ ^ 2 else 0) := fun ω => by
    split_ifs <;> positivity
  by_cases hnear : ∃ z ∈ Y, Near (4 * l) x z
  · have h1 := integral_ampl (cellIdx l v) (insert x Y) (g x) (hg.2 x)
    have h2 : ∫ ω, (if Marked b κ l v Y ω x then ‖amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _ ≤
        sqn (g x) := by
      refine (integral_mono_of_nonneg (Filter.Eventually.of_forall hnn) h1.1
        (Filter.Eventually.of_forall fun ω => ?_)).trans (le_of_eq h1.2)
      dsimp only
      split_ifs
      · exact le_rfl
      · positivity
    have h3 : 0 ≤ C / κ ^ 4 * ((∑ a, (sitePairs l Y x (x + ee a) (g x) +
        sitePairs l Y x (x - ee a) (g x))) / (l : ℝ) ^ 2 + nearPairs l Y x (g x) / (l : ℝ) ^ 4 +
          sqn (g x) / (l : ℝ) ^ 4) := by
      have a1 := nearPairs_nonneg_aux l Y x (g x)
      have a2 : 0 ≤ ∑ a, (sitePairs l Y x (x + ee a) (g x) + sitePairs l Y x (x - ee a) (g x)) :=
        Finset.sum_nonneg fun a _ => add_nonneg (sitePairs_nonneg_aux l Y x _ _)
          (sitePairs_nonneg_aux l Y x _ _)
      positivity
    rw [ite_eq_left hnear]
    linarith
  -- no other hole near `x`
  have hown : ∀ q, cellIdx l v q = cellIdx l v x → Near (4 * l) x q := fun q hq =>
    WeakExchange.Flex.near_own_cell l hl hL v x q hq
  have hnext : ∀ a y, (y = x + ee a ∨ y = x - ee a) → ∀ q, cellIdx l v q = cellIdx l v y →
      Near (4 * l) x q := fun a y hy q hq =>
    WeakExchange.Flex.near_next_cell l hl hL v x y q a hy hq
  have hY : ∀ z, (∀ q, cellIdx l v q = cellIdx l v z → Near (4 * l) x q) →
      ∀ w ∈ Y, cellIdx l v w ≠ cellIdx l v z := fun z hz w hw he => hnear ⟨w, hw, hz w he⟩
  let My : T2 L → (T2 L → Label (T2 L)) → ℝ := fun z ω =>
    if ¬(((ω (cellIdx l v z)).2.card : ℝ) ≤ κ ^ 2 * l) then ‖amplAt l v Y g ω x‖ ^ 2 else 0
  have hMn : ∀ z ω, 0 ≤ My z ω := fun z ω => by dsimp only [My]; split_ifs <;> positivity
  have hMx := many_cell hl hL v hκ hκ1 hg hown (hY x hown)
  have hMa := fun a y hy => many_cell hl hL v hκ hκ1 hg (hnext a y hy) (hY y (hnext a y hy))
  let R : ℝ := 40 / (κ ^ 2 * (l : ℝ) ^ 3) * nearPairs l Y x (g x)
  have hR : R + R = wallPrice κ l Y g x := by dsimp only [R, wallPrice]; ring
  let E : Fin 2 → (T2 L → Label (T2 L)) → ℝ := fun a ω =>
    (if cellIdx l v x = cellIdx l v (x + ee a) then 0 else My x ω + My (x + ee a) ω) +
    (if cellIdx l v (x - ee a) = cellIdx l v (x - ee a + ee a) then 0 else
      My (x - ee a) ω + My x ω)
  have hEn : ∀ a ω, 0 ≤ E a ω := fun a ω => by
    have h1 := hMn x ω
    have h2 := hMn (x + ee a) ω
    have h3 := hMn (x - ee a) ω
    dsimp only [E]
    split_ifs <;> positivity
  have hEi : ∀ a, Integrable (E a) (allMeasure _ _) ∧ ∫ ω, E a ω ∂allMeasure _ _ ≤
      (if cellIdx l v x = cellIdx l v (x + ee a) then 0 else wallPrice κ l Y g x) +
      (if cellIdx l v (x - ee a) = cellIdx l v (x - ee a + ee a) then 0 else wallPrice κ l Y g x) := by
    intro a
    have p1 : Integrable (fun ω => if cellIdx l v x = cellIdx l v (x + ee a) then 0 else
        My x ω + My (x + ee a) ω) (allMeasure _ _) ∧
        ∫ ω, (if cellIdx l v x = cellIdx l v (x + ee a) then 0 else
          My x ω + My (x + ee a) ω) ∂allMeasure _ _ ≤
        if cellIdx l v x = cellIdx l v (x + ee a) then 0 else wallPrice κ l Y g x := by
      split_ifs
      · exact ⟨integrable_zero _ _ _, by simp⟩
      · refine ⟨hMx.1.add (hMa a _ (Or.inl rfl)).1, ?_⟩
        rw [← hR]
        exact (le_of_eq (integral_add hMx.1 (hMa a _ (Or.inl rfl)).1)).trans
          (add_le_add hMx.2 (hMa a _ (Or.inl rfl)).2)
    have p2 : Integrable (fun ω => if cellIdx l v (x - ee a) = cellIdx l v (x - ee a + ee a) then 0 else
        My (x - ee a) ω + My x ω) (allMeasure _ _) ∧
        ∫ ω, (if cellIdx l v (x - ee a) = cellIdx l v (x - ee a + ee a) then 0 else
          My (x - ee a) ω + My x ω) ∂allMeasure _ _ ≤
        if cellIdx l v (x - ee a) = cellIdx l v (x - ee a + ee a) then 0 else wallPrice κ l Y g x := by
      split_ifs
      · exact ⟨integrable_zero _ _ _, by simp⟩
      · refine ⟨(hMa a _ (Or.inr rfl)).1.add hMx.1, ?_⟩
        rw [← hR]
        exact (le_of_eq (integral_add (hMa a _ (Or.inr rfl)).1 hMx.1)).trans
          (add_le_add (hMa a _ (Or.inr rfl)).2 hMx.2)
    exact ⟨p1.1.add p2.1, (le_of_eq (integral_add p1.1 p2.1)).trans (add_le_add p1.2 p2.2)⟩
  let D : (T2 L → Label (T2 L)) → ℝ := fun ω =>
    if ∃ a, droppedBond l v κ ω Y a x ∨ droppedBond l v κ ω Y a (x - Pi.single a 1) then
      ‖amplAt l v Y g ω x‖ ^ 2 else 0
  have hDn : ∀ ω, 0 ≤ D ω := fun ω => by dsimp only [D]; split_ifs <;> positivity
  have hDi' : Integrable D (allMeasure _ _) := by convert hDi
  have hsumE := integrable_finsetSum Finset.univ fun a (_ : a ∈ (Finset.univ : Finset (Fin 2))) => (hEi a).1
  have hpt : ∀ ω, (if Marked b κ l v Y ω x then ‖amplAt l v Y g ω x‖ ^ 2 else 0) ≤
      D ω + ∑ a, E a ω := by
    intro ω
    have hEs : 0 ≤ ∑ a, E a ω := Finset.sum_nonneg fun a _ => hEn a ω
    by_cases hmk : Marked b κ l v Y ω x
    swap
    · rw [ite_eq_right hmk]
      exact add_nonneg (hDn ω) hEs
    rw [ite_eq_left hmk]
    by_cases hd : ∃ a, droppedBond l v κ ω Y a x ∨ droppedBond l v κ ω Y a (x - Pi.single a 1)
    · refine le_add_of_le_of_nonneg ?_ hEs
      dsimp only [D]
      rw [ite_eq_left hd]
    refine le_add_of_nonneg_of_le (hDn ω) ?_
    have hweak : ∀ a y, ¬droppedBond l v κ ω Y a y → DropB κ l v Y ω a y →
        cellIdx l v y ≠ cellIdx l v (y + ee a) ∧
          (¬(((ω (cellIdx l v y)).2.card : ℝ) ≤ κ ^ 2 * l) ∨
            ¬(((ω (cellIdx l v (y + ee a))).2.card : ℝ) ≤ κ ^ 2 * l)) := by
      intro a y h1 h2
      have h3 : weakBond l v κ ω Y a y := by
        by_contra hc
        exact h1 ⟨h2.1, hc⟩
      obtain ⟨c1, c2, c3, c4, -, -, c7⟩ := h3
      refine ⟨c1, ?_⟩
      by_contra hc
      push Not at hc
      exact h2.2 ⟨c1, c2, c3, c4, hc.1, hc.2, c7⟩
    obtain ⟨-, a, h⟩ := hmk
    have hna := not_exists.mp hd a
    push Not at hna
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => E a ω) (fun a _ => hEn a ω)
      (Finset.mem_univ a))
    have m1 := hMn x ω
    have m2 := hMn (x + ee a) ω
    have m3 := hMn (x - ee a) ω
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · obtain ⟨hc, hmany⟩ := hweak a x hna.1 h
      have h5 : ‖amplAt l v Y g ω x‖ ^ 2 ≤ My x ω + My (x + ee a) ω := by
        rcases hmany with hm' | hm'
        · refine le_add_of_le_of_nonneg ?_ m2
          dsimp only [My]
          rw [ite_eq_left hm']
        · refine le_add_of_nonneg_of_le m1 ?_
          dsimp only [My]
          rw [ite_eq_left hm']
      dsimp only [E]
      rw [ite_eq_right hc]
      refine le_add_of_le_of_nonneg h5 ?_
      split_ifs <;> positivity
    · obtain ⟨hc, hmany⟩ := hweak a (x - ee a) hna.2 h
      have h5 : ‖amplAt l v Y g ω x‖ ^ 2 ≤ My (x - ee a) ω + My x ω := by
        rcases hmany with hm' | hm'
        · refine le_add_of_le_of_nonneg ?_ m1
          dsimp only [My]
          rw [ite_eq_left hm']
        · refine le_add_of_nonneg_of_le m3 ?_
          rw [sub_add_cancel] at hm'
          dsimp only [My]
          rw [ite_eq_left hm']
      dsimp only [E]
      rw [ite_eq_right hc]
      refine le_add_of_nonneg_of_le ?_ h5
      split_ifs <;> positivity
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall hnn) (hDi'.add hsumE)
    (Filter.Eventually.of_forall hpt)).trans ?_
  refine (le_of_eq (integral_add hDi' hsumE)).trans (add_le_add ?_ ?_)
  · convert hDb
  · rw [integral_finsetSum _ fun a _ => (hEi a).1]
    exact Finset.sum_le_sum fun a _ => (hEi a).2

end SquareTJ.Large31
