-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.PlanBuild
public import WeakExchange.PlanIsoperim
public import WeakExchange.Weighted
public import WeakExchange.Contour
import Mathlib

/-!
# Lemma 3.3(a),(b) and the critical non-full volume count

Every read block at a closed leaf decomposes recursively via `goodCubes` into
maximal deep sub-blocks and direct full base cubes, while all remaining base
cubes in the block belong to the non-full set `sN`. Combining this structural
decomposition with the grid relative isoperimetric inequality proves parts (a)
and (b) of Lemma 3.3 and the non-full volume lower bound at the top scale.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open HubbardCoexistence HubbardFerro HubbardSurface HubbardCoexistence.Phys

namespace PlanState

variable {d : Dim} {L : ℕ} [NeZero L]

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.filter_insert, Finset.filter_insert]
    by_cases hp : p a <;> simp [hp, ha] <;> omega

/-- Recursive union of maximal deep sub-blocks and direct full base cubes inside `(j, c)`. -/
def goodCubes (st : PlanState d L) (q : ℕ) (b : ℝ) : ℕ → Sites d L → Finset (Sites d L)
  | 0, a => if st.u a = .full then {a} else ∅
  | m + 1, c =>
    @ite _ (st.isDeep q b (m + 1) c) (Classical.propDecidable _)
      (baseCubes d L q (m + 1) c)
      ((childBlocks d L q m c).biUnion (goodCubes st q b m))

/-- Whether a block `(j, c)` (`0 ≤ j ≤ k`) received label `n`. -/
def isNonfullBlock (st : PlanState d L) (j : ℕ) (c : Sites d L) : Prop :=
  match j with
  | 0 => ¬ (st.u c).rich
  | m + 1 => st.bState (m + 1) c = .nonfull

omit [NeZero L] in
lemma isRead_of_isNonfullBlock {st : PlanState d L} {j : ℕ} {c : Sites d L}
    (hn : st.isNonfullBlock j c) : st.isRead j c := by
  cases j with
  | zero => exact not_rich_ne_unread hn
  | succ m => simp only [isNonfullBlock, isRead] at *; simp [hn]

lemma not_isDeep_of_isNonfullBlock {st : PlanState d L} {q m : ℕ} {b : ℝ} {c : Sites d L}
    (hn : st.isNonfullBlock (m + 1) c) : ¬ st.isDeep q b (m + 1) c := by
  intro hd
  simp only [isNonfullBlock] at hn
  rw [hd.2.1] at hn
  exact BlockLabel.noConfusion hn

lemma goodCubes_subset (st : PlanState d L) {q : ℕ} (b : ℝ) :
    ∀ {j : ℕ}, blockSide q j ∣ L → ∀ {c : Sites d L},
      c ∈ corners d L (blockSide q j) →
      st.goodCubes q b j c ⊆ baseCubes d L q j c
  | 0, hL, c, hc => by
    rw [goodCubes, baseCubes_zero (by simpa using hL) (by simpa using hc)]
    split_ifs <;> simp
  | m + 1, hL, c, hc => by
    rw [goodCubes]
    split_ifs
    · exact Finset.Subset.rfl
    · have hLm : blockSide q m ∣ L := (blockSide_dvd_of_le q (Nat.le_succ m)).trans hL
      rw [← biUnion_childBlocks_baseCubes hL hc]
      intro a ha
      rcases Finset.mem_biUnion.mp ha with ⟨c', hc', ha'⟩
      exact Finset.mem_biUnion.mpr
        ⟨c', hc', goodCubes_subset st b hLm (childBlocks_subset c hc') ha'⟩

lemma goodCubes_disjoint_children (st : PlanState d L) {q m : ℕ} (b : ℝ)
    (hL : blockSide q (m + 1) ∣ L) {c : Sites d L}
    (_hc : c ∈ corners d L (blockSide q (m + 1))) :
    (childBlocks d L q m c : Set (Sites d L)).PairwiseDisjoint (st.goodCubes q b m) := by
  have hLm : blockSide q m ∣ L := (blockSide_dvd_of_le q (Nat.le_succ m)).trans hL
  intro c₁ hc₁ c₂ hc₂ hne
  exact (subCorners_disjoint hLm (childBlocks_subset c hc₁) (childBlocks_subset c hc₂) hne).mono
    (st.goodCubes_subset b hLm (childBlocks_subset c hc₁))
    (st.goodCubes_subset b hLm (childBlocks_subset c hc₂))

lemma not_rich_of_not_mem_goodCubes {st : PlanState d L} {q M k : ℕ} {b : ℝ}
    (hcl : st.IsClosed q M k b) :
    ∀ {j : ℕ}, j ≤ k → blockSide q j ∣ L → ∀ {c : Sites d L},
      c ∈ corners d L (blockSide q j) → st.isRead j c →
      ∀ {a : Sites d L}, a ∈ baseCubes d L q j c → a ∉ st.goodCubes q b j c →
      ¬ (st.u a).rich
  | 0, _, hL, c, hc, hr, a, ha, hna => by
    rw [baseCubes_zero (by simpa using hL) (by simpa using hc), Finset.mem_singleton] at ha
    subst a
    rw [goodCubes] at hna
    have hnf : st.u c ≠ .full := fun hf => hna (by simp [hf])
    have hnu : st.u c ≠ .unread := hr
    exact fun hrich => hrich.elim hnf hnu
  | m + 1, hjk, hL, c, hc, hr, a, ha, hna => by
    rw [goodCubes] at hna
    split_ifs at hna with hd
    · exact (hna ha).elim
    · rw [← biUnion_childBlocks_baseCubes hL hc, Finset.mem_biUnion] at ha
      rcases ha with ⟨c', hc', ha'⟩
      have hna' : a ∉ st.goodCubes q b m c' :=
        fun hm => hna (Finset.mem_biUnion.mpr ⟨c', hc', hm⟩)
      have hLm : blockSide q m ∣ L := (blockSide_dvd_of_le q (Nat.le_succ m)).trans hL
      have hr' : st.isRead m c' :=
        hcl.2.1 m (Nat.lt_of_succ_le hjk) c hc hr hd c' hc'
      exact not_rich_of_not_mem_goodCubes hcl (Nat.le_of_succ_le hjk) hLm
        (childBlocks_subset c hc') hr' ha' hna'

lemma card_compl_goodCubes_le_nonfullIn {st : PlanState d L} {q M k j : ℕ} {b : ℝ}
    (hcl : st.IsClosed q M k b) (hjk : j ≤ k) (hL : blockSide q j ∣ L)
    {c : Sites d L} (hc : c ∈ corners d L (blockSide q j)) (hr : st.isRead j c) :
    (baseCubes d L q j c).card - (st.goodCubes q b j c).card ≤ st.nonfullIn q j c := by
  have hsub := st.goodCubes_subset b hL hc
  rw [← Finset.card_sdiff_of_subset hsub]
  unfold nonfullIn
  refine Finset.card_le_card fun a ha => ?_
  obtain ⟨haA, haK⟩ := Finset.mem_sdiff.mp ha
  exact Finset.mem_filter.mpr
    ⟨haA, st.not_rich_of_not_mem_goodCubes hcl hjk hL hc hr haA haK⟩

lemma rich_card_ge_goodCubes {st : PlanState d L} {q M k : ℕ} {b : ℝ}
    (hb : 0 ≤ b) (hcl : st.IsClosed q M k b) :
    ∀ {j : ℕ}, j ≤ k → blockSide q j ∣ L → ∀ {c : Sites d L},
      c ∈ corners d L (blockSide q j) → st.isRead j c →
      (1 - b / 8) * ((st.goodCubes q b j c).card : ℝ) ≤
        (((st.goodCubes q b j c).filter fun a => (st.u a).rich).card : ℝ)
  | 0, _, _, c, _, _ => by
    rw [goodCubes]
    split_ifs with hf
    · have hr : (st.u c).rich := Or.inl hf
      simp only [Finset.filter_singleton, hr, ↓reduceIte, Finset.card_singleton,
        Nat.cast_one, mul_one]
      linarith
    · simp
  | m + 1, hjk, hL, c, hc, hr => by
    rw [goodCubes]
    split_ifs with hd
    · let A := baseCubes d L q (m + 1) c
      have hcardA : A.card = (4 ^ (m + 1)) ^ d.toNat := card_baseCubes hL hc
      have hpart : (A.filter fun a => (st.u a).rich).card +
          (A.filter fun a => ¬ (st.u a).rich).card = A.card :=
        card_filter_add_not A _
      have hnf : ((A.filter fun a => ¬ (st.u a).rich).card : ℝ) ≤ (b / 8) * (A.card : ℝ) := by
        change (st.nonfullIn q (m + 1) c : ℝ) ≤ (b / 8) * (A.card : ℝ)
        have h1 : (st.nonfullIn q (m + 1) c : ℝ) ≤
            (b / 8) * ((4 ^ (m + 1)) ^ d.toNat : ℝ) :=
          hd.2.2.2.le.trans (mul_le_mul_of_nonneg_right
            (levelGap_le_zero hb (m + 1)) (by positivity))
        have hcardR : (A.card : ℝ) = ((4 ^ (m + 1)) ^ d.toNat : ℝ) := by
          exact_mod_cast hcardA
        rwa [hcardR]
      have hpartR : ((A.filter fun a => (st.u a).rich).card : ℝ) +
          ((A.filter fun a => ¬ (st.u a).rich).card : ℝ) = (A.card : ℝ) := by
        exact_mod_cast hpart
      linarith
    · have hLm : blockSide q m ∣ L := (blockSide_dvd_of_le q (Nat.le_succ m)).trans hL
      have hdisj := st.goodCubes_disjoint_children b hL hc
      have hdisj_f : (childBlocks d L q m c : Set (Sites d L)).PairwiseDisjoint
          (fun c' => (st.goodCubes q b m c').filter fun a => (st.u a).rich) :=
        fun x hx y hy hne => (hdisj hx hy hne).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [Finset.card_biUnion hdisj, Finset.filter_biUnion, Finset.card_biUnion hdisj_f]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c' hc' => ?_
      have hr' : st.isRead m c' :=
        hcl.2.1 m (Nat.lt_of_succ_le hjk) c hc hr hd c' hc'
      exact rich_card_ge_goodCubes hb hcl (Nat.le_of_succ_le hjk) hLm
        (childBlocks_subset c hc') hr'

end PlanState

namespace Grid

variable {d : Dim} {L q : ℕ} [NeZero L] (D : Grid d L q)

lemma sum_occ_goodCubes_bounds {J b : ℝ} (hJ : 0 < J) (hb : 0 ≤ b)
    {M k : ℕ} {st : PlanState d L} {X : Finset (Sites d L)}
    (hcl : st.IsClosed q M k b) (hfit : D.stateFits J b k st X) :
    ∀ {j : ℕ}, j ≤ k → blockSide q j ∣ L → ∀ {c : Sites d L},
      c ∈ corners d L (blockSide q j) → st.isRead j c →
      (1 - outerMargin b j) * ((st.goodCubes q b j c).card : ℝ) ≤
        ∑ a ∈ st.goodCubes q b j c, D.occ J a X ∧
      ∑ a ∈ st.goodCubes q b j c, D.occ J a X ≤
        (2 + outerMargin b j) * ((st.goodCubes q b j c).card : ℝ)
  | 0, _, _, c, hc, _ => by
    rw [PlanState.goodCubes]
    split_ifs with hf
    · have hc0 : c ∈ corners d L q := by simpa using hc
      have hfc := hfit.1 c hc0
      rw [hf] at hfc
      simp only [Finset.card_singleton, Nat.cast_one, mul_one, Finset.sum_singleton,
        outerMargin_zero]
      exact hfc
    · simp
  | m + 1, hjk, hL, c, hc, hr => by
    rw [PlanState.goodCubes]
    split_ifs with hd
    · have hcard : ((baseCubes d L q (m + 1) c).card : ℝ) = ((4 ^ (m + 1)) ^ d.toNat : ℝ) := by
        exact_mod_cast card_baseCubes hL hc
      have hsum := D.sum_occ_baseCubes hJ (m + 1) c X
      have hbds := (hfit.2 (m + 1) (by omega) hjk c hc).1 hd.2.1
      rw [hcard, hsum]
      exact ⟨by nlinarith [hbds.1, show (0 : ℝ) ≤ (4 ^ (m + 1)) ^ d.toNat by positivity],
        by nlinarith [hbds.2, show (0 : ℝ) ≤ (4 ^ (m + 1)) ^ d.toNat by positivity]⟩
    · have hLm : blockSide q m ∣ L := (blockSide_dvd_of_le q (Nat.le_succ m)).trans hL
      have hdisj := st.goodCubes_disjoint_children b hL hc
      rw [Finset.card_biUnion hdisj, Finset.sum_biUnion hdisj]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      have hmono := outerMargin_mono hb (Nat.le_succ m)
      constructor
      · refine Finset.sum_le_sum fun c' hc' => ?_
        have hr' := hcl.2.1 m (Nat.lt_of_succ_le hjk) c hc hr hd c' hc'
        have hlo := (sum_occ_goodCubes_bounds hJ hb hcl hfit
          (Nat.le_of_succ_le hjk) hLm (childBlocks_subset c hc') hr').1
        exact (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans hlo
      · refine Finset.sum_le_sum fun c' hc' => ?_
        have hr' := hcl.2.1 m (Nat.lt_of_succ_le hjk) c hc hr hd c' hc'
        have hhi := (sum_occ_goodCubes_bounds hJ hb hcl hfit
          (Nat.le_of_succ_le hjk) hLm (childBlocks_subset c hc') hr').2
        exact hhi.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

lemma sum_occ_goodCubes_not_deep {J b : ℝ} (hJ : 0 < J) (hb : 0 ≤ b)
    {M k m : ℕ} {st : PlanState d L} {X : Finset (Sites d L)}
    (hcl : st.IsClosed q M k b) (hfit : D.stateFits J b k st X)
    (hjk : m + 1 ≤ k) (hL : blockSide q (m + 1) ∣ L)
    {c : Sites d L} (hc : c ∈ corners d L (blockSide q (m + 1)))
    (hr : st.isRead (m + 1) c) (hnd : ¬ st.isDeep q b (m + 1) c) :
    (1 - prevMargin b (m + 1)) * ((st.goodCubes q b (m + 1) c).card : ℝ) ≤
      ∑ a ∈ st.goodCubes q b (m + 1) c, D.occ J a X ∧
    ∑ a ∈ st.goodCubes q b (m + 1) c, D.occ J a X ≤
      (2 + prevMargin b (m + 1)) * ((st.goodCubes q b (m + 1) c).card : ℝ) := by
  have hLm : blockSide q m ∣ L := (blockSide_dvd_of_le q (Nat.le_succ m)).trans hL
  have hdisj := st.goodCubes_disjoint_children b hL hc
  have heq : st.goodCubes q b (m + 1) c =
      (childBlocks d L q m c).biUnion (st.goodCubes q b m) := by
    rw [PlanState.goodCubes, ite_eq_right hnd]
  rw [heq, Finset.card_biUnion hdisj, Finset.sum_biUnion hdisj, prevMargin_succ]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun c' hc' => ?_
    have hr' := hcl.2.1 m (Nat.lt_of_succ_le hjk) c hc hr hnd c' hc'
    exact (D.sum_occ_goodCubes_bounds hJ hb hcl hfit
      (Nat.le_of_succ_le hjk) hLm (childBlocks_subset c hc') hr').1
  · refine Finset.sum_le_sum fun c' hc' => ?_
    have hr' := hcl.2.1 m (Nat.lt_of_succ_le hjk) c hc hr hnd c' hc'
    exact (D.sum_occ_goodCubes_bounds hJ hb hcl hfit
      (Nat.le_of_succ_le hjk) hLm (childBlocks_subset c hc') hr').2

lemma nonfullBlock_occ_dichotomy {J b : ℝ} (_hb : 0 ≤ b) (hb1 : b ≤ 1)
    {k j : ℕ} {st : PlanState d L} {X : Finset (Sites d L)}
    (hfit : D.stateFits J b k st X) (hjk : j ≤ k)
    {c : Sites d L} (hc : c ∈ corners d L (blockSide q j))
    (hn : st.isNonfullBlock j c) :
    D.blockOcc J j c X ≤ 1 - innerMargin b j ∨
    2 + innerMargin b j ≤ D.blockOcc J j c X := by
  cases j with
  | zero =>
    have hc0 : c ∈ corners d L q := by simpa using hc
    rw [D.blockOcc_zero J hc0 X, innerMargin_zero]
    have hfc := hfit.1 c hc0
    unfold PlanState.isNonfullBlock at hn
    cases hk : st.u c <;> simp [Kind.rich, hk] at hn
    all_goals rw [hk] at hfc; unfold fits at hfc; dsimp only at hfc
    · exact Or.inl hfc.2
    · exact Or.inr hfc
    · exact Or.inl (hfc.1.trans (by linarith))
    · exact Or.inl (hfc.1.trans (by linarith))
  | succ m =>
    exact (hfit.2 (m + 1) (by omega) hjk c hc).2 hn

/-! ### Lemma 3.3(a) -/

/-- Lemma 3.3(a), non-full volume lower bound inside a block with label `n` and `u_B ≤ 1 - b'_j`. -/
theorem lemma_3_3_a_vol {J b : ℝ} (hJ : 0 < J) (hb0 : 0 < b) (hb : b ≤ 1 / 4)
    {M k j : ℕ} {st : PlanState d L} {X : Finset (Sites d L)}
    (hcl : st.IsClosed q M k b) (hfit : D.stateFits J b k st X)
    (hjk : j ≤ k) (hL : blockSide q j ∣ L)
    {c : Sites d L} (hc : c ∈ corners d L (blockSide q j))
    (hn : st.isNonfullBlock j c)
    (hu : D.blockOcc J j c X ≤ 1 - innerMargin b j) :
    levelGap b j * ((4 ^ j) ^ d.toNat : ℝ) ≤ (st.nonfullIn q j c : ℝ) := by
  cases j with
  | zero =>
    have hc0 : c ∈ corners d L q := by simpa using hc
    unfold PlanState.nonfullIn
    rw [baseCubes_zero D.divides hc0, Finset.filter_singleton]
    unfold PlanState.isNonfullBlock at hn
    simp only [hn, not_false_eq_true, ↓reduceIte, Finset.card_singleton, Nat.cast_one,
      pow_zero, one_pow, mul_one, levelGap_zero]
    linarith
  | succ m =>
    let A := baseCubes d L q (m + 1) c
    let K := st.goodCubes q b (m + 1) c
    have hr := st.isRead_of_isNonfullBlock hn
    have hnd := st.not_isDeep_of_isNonfullBlock (q := q) (b := b) hn
    have hKsub : K ⊆ A := st.goodCubes_subset b hL hc
    have hcardA : (A.card : ℝ) = ((4 ^ (m + 1)) ^ d.toNat : ℝ) := by
      exact_mod_cast card_baseCubes hL hc
    have hcompl : (A.card : ℝ) - (K.card : ℝ) ≤ (st.nonfullIn q (m + 1) c : ℝ) := by
      have hc_nat := st.card_compl_goodCubes_le_nonfullIn hcl hjk hL hc hr
      have hle := Finset.card_le_card hKsub
      have hcR : ((A.card - K.card : ℕ) : ℝ) ≤ (st.nonfullIn q (m + 1) c : ℝ) :=
        Nat.cast_le.mpr hc_nat
      rwa [Nat.cast_sub hle] at hcR
    have hKlo := (D.sum_occ_goodCubes_not_deep hJ hb0.le hcl hfit hjk hL hc hr hnd).1
    have hsumK_le : ∑ a ∈ K, D.occ J a X ≤ ∑ a ∈ A, D.occ J a X :=
      Finset.sum_le_sum_of_subset_of_nonneg hKsub fun a _ _ => D.occ_nonneg hJ a X
    have hsumA := D.sum_occ_baseCubes hJ (m + 1) c X
    have huA : ∑ a ∈ A, D.occ J a X ≤ (1 - innerMargin b (m + 1)) * (A.card : ℝ) := by
      rw [hsumA, ← hcardA, mul_comm]
      exact mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)
    have hprev_nn : 0 ≤ prevMargin b (m + 1) := prevMargin_nonneg hb0.le (m + 1)
    have hprev_le1 : prevMargin b (m + 1) ≤ 1 :=
      (prevMargin_le_two_mul hb0.le (m + 1)).trans (by linarith)
    have hgap := prevMargin_add_gap_le hb0.le (m + 1)
    have hdiff_nn : 0 ≤ (A.card : ℝ) - (K.card : ℝ) :=
      sub_nonneg.mpr (Nat.cast_le.mpr (Finset.card_le_card hKsub))
    have hstep : (innerMargin b (m + 1) - prevMargin b (m + 1)) * (A.card : ℝ) ≤
        (1 - prevMargin b (m + 1)) * ((A.card : ℝ) - (K.card : ℝ)) := by
      linarith only [hKlo, hsumK_le, huA]
    have hstep2 : (1 - prevMargin b (m + 1)) * ((A.card : ℝ) - (K.card : ℝ)) ≤
        (A.card : ℝ) - (K.card : ℝ) := by
      nlinarith
    rw [← hcardA]
    nlinarith

/-- Stronger volume-order payment bound when `2 + innerMargin b j ≤ u_B`. -/
theorem lemma_3_3_a_pay_high {J b : ℝ} (hJ : 0 < J) (hb0 : 0 < b) (hb : b ≤ 1 / 4)
    {M k j : ℕ} {st : PlanState d L} {X : Finset (Sites d L)}
    (hcl : st.IsClosed q M k b) (hfit : D.stateFits J b k st X)
    (hjk : j ≤ k) (hL : blockSide q j ∣ L)
    {c : Sites d L} (hc : c ∈ corners d L (blockSide q j))
    (hn : st.isNonfullBlock j c)
    (hu : 2 + innerMargin b j ≤ D.blockOcc J j c X) :
    levelGap b j * ((4 ^ j) ^ d.toNat : ℝ) ≤
      D.payOn J st.u X (baseCubes d L q j c) := by
  cases j with
  | zero =>
    have hc0 : c ∈ corners d L q := by simpa using hc
    rw [D.blockOcc_zero J hc0 X] at hu
    have hfc := hfit.1 c hc0
    unfold PlanState.isNonfullBlock at hn
    have hmx : (st.u c).mixed := by
      cases hk : st.u c <;> simp [Kind.rich, Kind.mixed, hk] at hn ⊢
      all_goals rw [hk] at hfc; unfold fits at hfc; dsimp only at hfc; linarith [innerMargin_pos hb0 0]
    have h1 : 1 + D.occ J c X ≤ D.payOn J st.u X (baseCubes d L q 0 c) := by
      rw [baseCubes_zero D.divides hc0]
      unfold payOn
      simp only [Finset.sum_singleton, hmx, ↓reduceIte]
      have h2 : 0 ≤ if (st.u c).rich ∧ (st.u c).sparse ∧ torusMaxDist c c ≤ q then (1 : ℝ) else 0 := by
        split <;> norm_num
      have h3 : 0 ≤ (((({c} : Finset (Sites d L)).filter fun a => st.u a = .occupied).card : ℝ)) /
          width d J q ^ d.toNat := by
        have := polaronR_pos d (show 0 < 4 / J by positivity)
        unfold width; positivity
      linarith
    simp only [pow_zero, one_pow, mul_one, levelGap_zero]
    linarith [D.occ_nonneg hJ c X]
  | succ m =>
    let A := baseCubes d L q (m + 1) c
    let K := st.goodCubes q b (m + 1) c
    have hr := st.isRead_of_isNonfullBlock hn
    have hnd := st.not_isDeep_of_isNonfullBlock (q := q) (b := b) hn
    have hKsub : K ⊆ A := st.goodCubes_subset b hL hc
    have hcardA : (A.card : ℝ) = ((4 ^ (m + 1)) ^ d.toNat : ℝ) := by
      exact_mod_cast card_baseCubes hL hc
    have hKhi := (D.sum_occ_goodCubes_not_deep hJ hb0.le hcl hfit hjk hL hc hr hnd).2
    have hsumA := D.sum_occ_baseCubes hJ (m + 1) c X
    have huA : (2 + innerMargin b (m + 1)) * (A.card : ℝ) ≤ ∑ a ∈ A, D.occ J a X := by
      rw [hsumA, hcardA, mul_comm]
      exact mul_le_mul_of_nonneg_left hu (by positivity)
    have hsplit : ∑ a ∈ A, D.occ J a X =
        (∑ a ∈ K, D.occ J a X) + ∑ a ∈ A \ K, D.occ J a X := by
      rw [← Finset.sum_sdiff hKsub, add_comm]
    have hprev_nn : 0 ≤ prevMargin b (m + 1) := prevMargin_nonneg hb0.le (m + 1)
    have hsdiff_bound : ∑ a ∈ A \ K, D.occ J a X ≤
        (2 + prevMargin b (m + 1)) * ((A \ K).card : ℝ) +
          ∑ a ∈ A \ K, if (st.u a).mixed then 1 + D.occ J a X else 0 := by
      have hconst : (2 + prevMargin b (m + 1)) * ((A \ K).card : ℝ) =
          ∑ _a ∈ A \ K, (2 + prevMargin b (m + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hconst, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a ha => ?_
      obtain ⟨haA, haK⟩ := Finset.mem_sdiff.mp ha
      have hnr : ¬ (st.u a).rich :=
        st.not_rich_of_not_mem_goodCubes hcl hjk hL hc hr haA haK
      by_cases hmx : (st.u a).mixed
      · simp only [hmx, ↓reduceIte]; linarith
      · simp only [hmx, ↓reduceIte, add_zero]
        have hfa := hfit.1 a (baseCubes_subset c haA)
        have hsp : D.occ J a X ≤ b / 4 := by
          cases hk : st.u a <;> simp [Kind.rich, Kind.mixed, hk] at hnr hmx
          all_goals rw [hk] at hfa; exact hfa.1
        linarith
    have hcard_split : (K.card : ℝ) + ((A \ K).card : ℝ) = (A.card : ℝ) := by
      have hc_eq := Finset.card_sdiff_add_card_eq_card hKsub
      rw [add_comm] at hc_eq
      exact_mod_cast hc_eq
    have hmix_le_pay : (∑ a ∈ A \ K, if (st.u a).mixed then 1 + D.occ J a X else 0) ≤
        D.payOn J st.u X A := by
      have h1 : (∑ a ∈ A \ K, if (st.u a).mixed then 1 + D.occ J a X else 0) ≤
          ∑ a ∈ A, if (st.u a).mixed then 1 + D.occ J a X else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun a _ _ => by
          split <;> [exact add_nonneg zero_le_one (D.occ_nonneg hJ a X); exact le_rfl]
      unfold payOn
      have h2 : 0 ≤ ∑ a ∈ A, ∑ z ∈ A,
          if (st.u a).rich ∧ (st.u z).sparse ∧ torusMaxDist a z ≤ q then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> norm_num
      have h3 : 0 ≤ ((A.filter fun a => st.u a = .occupied).card : ℝ) / width d J q ^ d.toNat := by
        have := polaronR_pos d (show 0 < 4 / J by positivity)
        unfold width; positivity
      linarith
    have hgap := prevMargin_add_gap_le hb0.le (m + 1)
    rw [← hcardA]
    nlinarith [huA, hsplit, hKhi, hsdiff_bound, hcard_split, hmix_le_pay, hgap]

/-- Shared lower bound on rich count or mixed payment for any read block with `1 / 2 ≤ u_B`. -/
lemma readBlock_rich_or_paid {J b : ℝ} (hJ : 0 < J) (hb0 : 0 < b) (hb : b ≤ 1 / 4)
    {M k j : ℕ} {st : PlanState d L} {X : Finset (Sites d L)}
    (hcl : st.IsClosed q M k b) (hfit : D.stateFits J b k st X)
    (hjk : j ≤ k) (hL : blockSide q j ∣ L)
    {c : Sites d L} (hc : c ∈ corners d L (blockSide q j))
    (hr : st.isRead j c) (hu : (1 / 2 : ℝ) ≤ D.blockOcc J j c X) :
    let A := baseCubes d L q j c
    ((1 / 24 : ℝ) * ((4 ^ j) ^ d.toNat : ℝ) ≤
      ((A.filter fun a => (st.u a).rich).card : ℝ)) ∨
    ((1 / 8 : ℝ) * ((4 ^ j) ^ d.toNat : ℝ) ≤ D.payOn J st.u X A) := by
  let A := baseCubes d L q j c
  let K := st.goodCubes q b j c
  have hKsub : K ⊆ A := st.goodCubes_subset b hL hc
  have hcardA : (A.card : ℝ) = ((4 ^ j) ^ d.toNat : ℝ) := by
    exact_mod_cast card_baseCubes hL hc
  have hKhi : ∑ a ∈ K, D.occ J a X ≤ 3 * (K.card : ℝ) := by
    have h1 := (D.sum_occ_goodCubes_bounds hJ hb0.le hcl hfit hjk hL hc hr).2
    have h2 : outerMargin b j ≤ 1 := (outerMargin_le_two_mul hb0.le j).trans (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have hsumA : ((4 ^ j) ^ d.toNat : ℝ) * (1 / 2 : ℝ) ≤ ∑ a ∈ A, D.occ J a X := by
    rw [D.sum_occ_baseCubes hJ j c X]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  have hsplit : ∑ a ∈ A, D.occ J a X =
      (∑ a ∈ K, D.occ J a X) + ∑ a ∈ A \ K, D.occ J a X := by
    rw [← Finset.sum_sdiff hKsub, add_comm]
  have hsdiff : ∑ a ∈ A \ K, D.occ J a X ≤
      (1 / 16 : ℝ) * ((4 ^ j) ^ d.toNat : ℝ) + D.payOn J st.u X A := by
    have h1 : ∑ a ∈ A \ K, D.occ J a X ≤
        (∑ _a ∈ A \ K, (b / 4 : ℝ)) +
          ∑ a ∈ A \ K, if (st.u a).mixed then 1 + D.occ J a X else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a ha => ?_
      obtain ⟨haA, haK⟩ := Finset.mem_sdiff.mp ha
      have hnr : ¬ (st.u a).rich :=
        st.not_rich_of_not_mem_goodCubes hcl hjk hL hc hr haA haK
      by_cases hmx : (st.u a).mixed
      · simp only [hmx, ↓reduceIte]; linarith
      · simp only [hmx, ↓reduceIte, add_zero]
        have hfa := hfit.1 a (baseCubes_subset c haA)
        cases hk : st.u a <;> simp [Kind.rich, Kind.mixed, hk] at hnr hmx
        all_goals rw [hk] at hfa; exact hfa.1
    have h2 : (∑ _a ∈ A \ K, (b / 4 : ℝ)) ≤ (1 / 16 : ℝ) * ((4 ^ j) ^ d.toNat : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← hcardA]
      have hle_card : ((A \ K).card : ℝ) ≤ (A.card : ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.sdiff_subset
      calc ((A \ K).card : ℝ) * (b / 4)
          ≤ (A.card : ℝ) * (1 / 16) :=
            mul_le_mul hle_card (by linarith) (by positivity) (Nat.cast_nonneg _)
        _ = (1 / 16 : ℝ) * (A.card : ℝ) := mul_comm _ _
    have h3 : (∑ a ∈ A \ K, if (st.u a).mixed then 1 + D.occ J a X else 0) ≤
        D.payOn J st.u X A := by
      have hsub_sum : (∑ a ∈ A \ K, if (st.u a).mixed then 1 + D.occ J a X else 0) ≤
          ∑ a ∈ A, if (st.u a).mixed then 1 + D.occ J a X else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun a _ _ => by
          split <;> [exact add_nonneg zero_le_one (D.occ_nonneg hJ a X); exact le_rfl]
      unfold payOn
      have hp2 : 0 ≤ ∑ a ∈ A, ∑ z ∈ A,
          if (st.u a).rich ∧ (st.u z).sparse ∧ torusMaxDist a z ≤ q then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> norm_num
      have hp3 : 0 ≤ ((A.filter fun a => st.u a = .occupied).card : ℝ) / width d J q ^ d.toNat := by
        have := polaronR_pos d (show 0 < 4 / J by positivity)
        unfold width; positivity
      linarith
    linarith
  by_cases hpay : (1 / 8 : ℝ) * ((4 ^ j) ^ d.toNat : ℝ) ≤ D.payOn J st.u X A
  · exact Or.inr hpay
  · left
    have hK_ge : (1 / 12 : ℝ) * ((4 ^ j) ^ d.toNat : ℝ) ≤ (K.card : ℝ) := by
      linarith [hsumA, hsplit, hKhi, hsdiff, show (0 : ℝ) ≤ ((4 ^ j) ^ d.toNat : ℝ) by positivity]
    have hrich_K := st.rich_card_ge_goodCubes hb0.le hcl hjk hL hc hr
    have hrich_sub : ((K.filter fun a => (st.u a).rich).card : ℝ) ≤
        ((A.filter fun a => (st.u a).rich).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hKsub)
    have hhalf : (1 / 2 : ℝ) * (K.card : ℝ) ≤ (1 - b / 8) * (K.card : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith

private lemma dim_pos (d : Dim) : 1 ≤ d.toNat := by
  cases d <;> decide

private lemma pow_four_area (d : Dim) (j : ℕ) :
    ((4 ^ j : ℕ) : ℝ) ^ (d.toNat - 1) * (4 ^ j : ℝ) = ((4 ^ j) ^ d.toNat : ℝ) := by
  push_cast
  rw [← pow_succ, Nat.sub_add_cancel (dim_pos d), pow_right_comm]

/-- Lemma 3.3(a), surface-order payment lower bound whenever `u_B ≥ 1 / 2` (which covers
both `1 / 2 ≤ u_B ≤ 1 - b'_j` and `u_B ≥ 2 + b'_j` on a block with label `n`). -/
theorem lemma_3_3_a_pay {J b : ℝ} (hJ : 0 < J) (hb0 : 0 < b) (hb : b ≤ 1 / 4)
    {M k j : ℕ} {st : PlanState d L} {X : Finset (Sites d L)}
    (hcl : st.IsClosed q M k b) (hfit : D.stateFits J b k st X)
    (hjk : j ≤ k) (hL : blockSide q j ∣ L)
    {c : Sites d L} (hc : c ∈ corners d L (blockSide q j))
    (hn : st.isNonfullBlock j c)
    (hu : (1 / 2 : ℝ) ≤ D.blockOcc J j c X) :
    (1 / (24 * (3 : ℝ) ^ d.toNat)) * levelGap b j *
      Scale.length (width d J q) j ^ (d.toNat - 1) ≤
      width d J q ^ (d.toNat - 1) * D.payOn J st.u X (baseCubes d L q j c) := by
  let A := baseCubes d L q j c
  have h1le4 : (1 : ℝ) ≤ (4 ^ j : ℝ) := one_le_pow₀ (by norm_num)
  have harea_le_vol : ((4 ^ j : ℕ) : ℝ) ^ (d.toNat - 1) ≤ ((4 ^ j) ^ d.toNat : ℝ) := by
    rw [← pow_four_area d j]
    exact le_mul_of_one_le_right (by positivity) h1le4
  suffices hbase : (1 / (24 * (3 : ℝ) ^ d.toNat)) * levelGap b j *
      ((4 ^ j : ℕ) : ℝ) ^ (d.toNat - 1) ≤ D.payOn J st.u X A by
    have hs_nn : 0 ≤ width d J q ^ (d.toNat - 1) := by
      have := polaronR_pos d (show 0 < 4 / J by positivity)
      unfold width; positivity
    have hmul := mul_le_mul_of_nonneg_left hbase hs_nn
    have hlen : width d J q ^ (d.toNat - 1) *
        ((1 / (24 * (3 : ℝ) ^ d.toNat)) * levelGap b j *
          ((4 ^ j : ℕ) : ℝ) ^ (d.toNat - 1)) =
        (1 / (24 * (3 : ℝ) ^ d.toNat)) * levelGap b j *
          Scale.length (width d J q) j ^ (d.toNat - 1) := by
      unfold Scale.length
      push_cast
      rw [mul_pow]
      ring
    rwa [← hlen]
  have hdich := D.nonfullBlock_occ_dichotomy hb0.le (by linarith) hfit hjk hc hn
  rcases hdich with hlow | hhigh
  · have hvol := D.lemma_3_3_a_vol hJ hb0 hb hcl hfit hjk hL hc hn hlow
    rcases D.readBlock_rich_or_paid hJ hb0 hb hcl hfit hjk hL hc
        (st.isRead_of_isNonfullBlock hn) hu with hrich | hpaid
    · have hiso := D.block_isoperimetric hJ hL hc st.u X
      change (((A.filter fun a => (st.u a).rich).card : ℝ) *
        (st.nonfullIn q j c : ℝ)) ≤
        (3 ^ d.toNat : ℝ) * ((4 ^ j : ℕ) : ℝ) ^ (d.toNat + 1) * D.payOn J st.u X A at hiso
      have hprod : ((1 / 24 : ℝ) * ((4 ^ j) ^ d.toNat : ℝ)) *
          (levelGap b j * ((4 ^ j) ^ d.toNat : ℝ)) ≤
          ((A.filter fun a => (st.u a).rich).card : ℝ) * (st.nonfullIn q j c : ℝ) :=
        mul_le_mul hrich hvol
          (mul_nonneg (levelGap_pos hb0 j).le (by positivity)) (Nat.cast_nonneg _)
      have hpow_hi : ((4 ^ j : ℕ) : ℝ) ^ (d.toNat + 1) =
          ((4 ^ j) ^ d.toNat : ℝ) * (4 ^ j : ℝ) := by
        push_cast; rw [pow_succ, pow_right_comm]
      have hcomb := hprod.trans hiso
      rw [hpow_hi] at hcomb
      have harea := pow_four_area d j
      set V : ℝ := ((4 ^ j) ^ d.toNat : ℝ)
      set S : ℝ := ((4 ^ j : ℕ) : ℝ) ^ (d.toNat - 1)
      set F : ℝ := (4 ^ j : ℝ)
      have hpos_f : 0 < V * F := by unfold V F; positivity
      have hcomb' : (V * F) * ((1 / 24 : ℝ) * levelGap b j * S) ≤
          (V * F) * ((3 ^ d.toNat : ℝ) * D.payOn J st.u X A) := by
        have hl1 : ((1 / 24 : ℝ) * V) * (levelGap b j * V) =
            ((1 / 24 : ℝ) * V) * (levelGap b j * (S * F)) := by
          congr 2; exact harea.symm
        have hl : ((1 / 24 : ℝ) * V) * (levelGap b j * V) =
            (V * F) * ((1 / 24 : ℝ) * levelGap b j * S) :=
          hl1.trans (by ring)
        have hr : (3 ^ d.toNat : ℝ) * (V * F) * D.payOn J st.u X A =
            (V * F) * ((3 ^ d.toNat : ℝ) * D.payOn J st.u X A) := by ring
        linarith only [hcomb, hl, hr]
      have hcanc := le_of_mul_le_mul_left hcomb' hpos_f
      have h24pos : (0 : ℝ) < 24 * (3 : ℝ) ^ d.toNat := by positivity
      rw [one_div_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ h24pos]
      linarith only [hcanc]
    · have hgap_le : levelGap b j ≤ 1 / 8 :=
        (levelGap_le_zero hb0.le j).trans (by linarith)
      have hcoeff : (1 / (24 * (3 : ℝ) ^ d.toNat)) * levelGap b j ≤ 1 / 8 := by
        have h1 : (1 : ℝ) ≤ 24 * (3 : ℝ) ^ d.toNat := by
          have : (1 : ℝ) ≤ (3 : ℝ) ^ d.toNat := one_le_pow₀ (by norm_num)
          linarith
        calc (1 / (24 * (3 : ℝ) ^ d.toNat)) * levelGap b j
            ≤ 1 * (1 / 8) := mul_le_mul (div_le_one_of_le₀ h1 (by positivity))
              hgap_le (levelGap_pos hb0 j).le zero_le_one
          _ = 1 / 8 := one_mul _
      exact (mul_le_mul hcoeff harea_le_vol (by positivity) (by positivity)).trans hpaid
  · have hhi := D.lemma_3_3_a_pay_high hJ hb0 hb hcl hfit hjk hL hc hn hhigh
    have h1 : (1 : ℝ) ≤ 24 * (3 : ℝ) ^ d.toNat := by
      have : (1 : ℝ) ≤ (3 : ℝ) ^ d.toNat := one_le_pow₀ (by norm_num)
      linarith
    calc (1 / (24 * (3 : ℝ) ^ d.toNat)) * levelGap b j * ((4 ^ j : ℕ) : ℝ) ^ (d.toNat - 1)
        ≤ 1 * levelGap b j * ((4 ^ j) ^ d.toNat : ℝ) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right
            (div_le_one_of_le₀ h1 (by positivity)) (levelGap_pos hb0 j).le)
            harea_le_vol (by positivity) (mul_nonneg zero_le_one (levelGap_pos hb0 j).le)
      _ ≤ D.payOn J st.u X A := by simpa only [one_mul] using hhi

/-! ### Lemma 3.3(b) -/

/-- Lemma 3.3(b). Volume of level-`j` children with `u_B ≥ 1 / 2` inside a split
level-`(j + 1)` block `b'` is controlled by the contour payment on `3B'`. -/
theorem lemma_3_3_b {J b : ℝ} (hJ : 0 < J) (hb0 : 0 < b) (hb : b ≤ 1 / 4)
    {M k j : ℕ} {st : PlanState d L} {X : Finset (Sites d L)}
    (hcl : st.IsClosed q M k b) (hfit : D.stateFits J b k st X)
    (hjk : j < k) (hL : blockSide q (j + 1) ∣ L)
    {b' : Sites d L} (hb' : b' ∈ corners d L (blockSide q (j + 1)))
    (hr' : st.bState (j + 1) b' ≠ .unread) (hnd' : ¬ st.isDeep q b (j + 1) b') :
    let active := (childBlocks d L q j b').filter fun c => (1 / 2 : ℝ) ≤ D.blockOcc J j c X
    (active.card : ℝ) * Scale.length (width d J q) j ^ d.toNat ≤
      (24 * (3 : ℝ) ^ (2 * d.toNat + 1) + 8) * (levelGap b (j + 1))⁻¹ *
        Scale.length (width d J q) (j + 1) * width d J q ^ (d.toNat - 1) *
        D.payOn J st.u X (cubes3 d L q (j + 1) b') := by
  intro active
  let A3 := cubes3 d L q (j + 1) b'
  have hLj : blockSide q j ∣ L := (blockSide_dvd_of_le q (Nat.le_succ j)).trans hL
  have hgap_pos : 0 < levelGap b (j + 1) := levelGap_pos hb0 (j + 1)
  suffices hbase : (active.card : ℝ) * ((4 ^ j) ^ d.toNat : ℝ) ≤
      (24 * (3 : ℝ) ^ (2 * d.toNat + 1) + 8) * (levelGap b (j + 1))⁻¹ *
        (4 ^ (j + 1) : ℝ) * D.payOn J st.u X A3 by
    have hs_pos : 0 ≤ width d J q ^ d.toNat := by
      have := polaronR_pos d (show 0 < 4 / J by positivity)
      unfold width; positivity
    have hmul := mul_le_mul_of_nonneg_left hbase hs_pos
    have hlhs : width d J q ^ d.toNat * ((active.card : ℝ) * ((4 ^ j) ^ d.toNat : ℝ)) =
        (active.card : ℝ) * Scale.length (width d J q) j ^ d.toNat := by
      unfold Scale.length
      rw [mul_pow]
      ring
    have hrhs : width d J q ^ d.toNat *
        ((24 * (3 : ℝ) ^ (2 * d.toNat + 1) + 8) * (levelGap b (j + 1))⁻¹ *
          (4 ^ (j + 1) : ℝ) * D.payOn J st.u X A3) =
        (24 * (3 : ℝ) ^ (2 * d.toNat + 1) + 8) * (levelGap b (j + 1))⁻¹ *
          Scale.length (width d J q) (j + 1) * width d J q ^ (d.toNat - 1) *
          D.payOn J st.u X A3 := by
      have hs_split : width d J q ^ d.toNat =
          width d J q ^ (d.toNat - 1) * width d J q := by
        rw [← pow_succ, Nat.sub_add_cancel (dim_pos d)]
      unfold Scale.length
      rw [hs_split]
      ring
    rwa [hlhs, hrhs] at hmul
  -- Step 1: Either `A3` has at least `levelGap b (j+1) * (4^(j+1))^d` non-full cubes,
  -- or `D.payOn J st.u X A3 ≥ levelGap b (j+1) * (4^(j+1))^d`.
  have h3B_or : (levelGap b (j + 1) * ((4 ^ (j + 1)) ^ d.toNat : ℝ) ≤
        ((A3.filter fun a => ¬ (st.u a).rich).card : ℝ)) ∨
      (levelGap b (j + 1) * ((4 ^ (j + 1)) ^ d.toNat : ℝ) ≤ D.payOn J st.u X A3) := by
    by_cases hnbr_all : st.bState (j + 1) b' = .full ∧
        ∀ b'' ∈ neighborBlocks d L q (j + 1) b',
          st.bState (j + 1) b'' ≠ .unread → st.bState (j + 1) b'' = .full
    · -- (R4) case: `b'` itself has nonfull count `≥ levelGap b (j+1) * (4^(j+1))^d`
      left
      have hge : levelGap b (j + 1) * ((4 ^ (j + 1)) ^ d.toNat : ℝ) ≤
          (st.nonfullIn q (j + 1) b' : ℝ) := by
        by_contra hlt
        push Not at hlt
        exact hnd' ⟨by omega, hnbr_all.1, hnbr_all.2, hlt⟩
      refine hge.trans ?_
      exact_mod_cast Finset.card_le_card
        (Finset.filter_subset_filter _ (baseCubes_subset_cubes3 hb'))
    · -- (R2) case: `b'` or a read neighbor `b''` has `.nonfull`
      have hex : ∃ b'' ∈ neighborBlocks d L q (j + 1) b',
          st.bState (j + 1) b'' = .nonfull := by
        by_cases hself : st.bState (j + 1) b' = .full
        · push Not at hnbr_all
          obtain ⟨b'', hb'', hrb'', hnfb''⟩ := hnbr_all hself
          refine ⟨b'', hb'', ?_⟩
          cases hk : st.bState (j + 1) b'' <;> simp [hk] at hrb'' hnfb'' ⊢
        · refine ⟨b', self_mem_neighborBlocks hb', ?_⟩
          cases hk : st.bState (j + 1) b' <;> simp [hk] at hr' hself ⊢
      obtain ⟨b'', hb''_nbr, hb''_nf⟩ := hex
      have hb''_c : b'' ∈ corners d L (blockSide q (j + 1)) :=
        (Finset.mem_filter.mp hb''_nbr).1
      have hn'' : st.isNonfullBlock (j + 1) b'' := hb''_nf
      rcases D.nonfullBlock_occ_dichotomy hb0.le (by linarith) hfit
          (Nat.succ_le_of_lt hjk) hb''_c hn'' with hlow | hhigh
      · left
        have hvol := D.lemma_3_3_a_vol hJ hb0 hb hcl hfit (Nat.succ_le_of_lt hjk)
          hL hb''_c hn'' hlow
        have hsub_nf : (st.nonfullIn q (j + 1) b'' : ℝ) ≤
            ((A3.filter fun a => ¬ (st.u a).rich).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card
            (Finset.filter_subset_filter _ (sub_baseCubes_subset_cubes3 hb''_nbr)))
        exact hvol.trans hsub_nf
      · right
        have hhi := D.lemma_3_3_a_pay_high hJ hb0 hb hcl hfit (Nat.succ_le_of_lt hjk)
          hL hb''_c hn'' hhigh
        exact hhi.trans (D.payOn_mono hJ st.u X (sub_baseCubes_subset_cubes3 hb''_nbr))
  rcases h3B_or with hN_3B | hpay_big
  · -- Step 2: Partition `active` into Kind 1 (rich-heavy) and Kind 2 (mixed-paid)
    let K1 := active.filter fun c =>
      (1 / 24 : ℝ) * ((4 ^ j) ^ d.toNat : ℝ) ≤
        (((baseCubes d L q j c).filter fun a => (st.u a).rich).card : ℝ)
    let K2 := active.filter fun c =>
      ¬ ((1 / 24 : ℝ) * ((4 ^ j) ^ d.toNat : ℝ) ≤
        (((baseCubes d L q j c).filter fun a => (st.u a).rich).card : ℝ))
    have hcard_act : (active.card : ℝ) = (K1.card : ℝ) + (K2.card : ℝ) := by
      exact_mod_cast (PlanState.card_filter_add_not active _).symm
    -- Bound Kind 2 children directly by `8 * D.payOn J st.u X A3`
    have hK2_le : (K2.card : ℝ) * ((4 ^ j) ^ d.toNat : ℝ) ≤
        8 * (levelGap b (j + 1))⁻¹ * (4 ^ (j + 1) : ℝ) * D.payOn J st.u X A3 := by
      have hK2_each : ∀ c ∈ K2, (1 / 8 : ℝ) * ((4 ^ j) ^ d.toNat : ℝ) ≤
          D.payOn J st.u X (baseCubes d L q j c) := by
        intro c hcK2
        obtain ⟨hc_act, hnot1⟩ := Finset.mem_filter.mp hcK2
        obtain ⟨hc_ch, hu_c⟩ := Finset.mem_filter.mp hc_act
        have hr_c : st.isRead j c := hcl.2.1 j hjk b' hb' hr' hnd' c hc_ch
        exact (D.readBlock_rich_or_paid hJ hb0 hb hcl hfit hjk.le hLj
          (childBlocks_subset b' hc_ch) hr_c hu_c).resolve_left hnot1
      have hK2_disj : (K2 : Set (Sites d L)).PairwiseDisjoint (baseCubes d L q j) :=
        subCorners_disjoint_on hLj
          ((Finset.filter_subset _ _).trans
            ((Finset.filter_subset _ _).trans (childBlocks_subset b')))
      have hK2_sub : ∀ c ∈ K2, baseCubes d L q j c ⊆ A3 := by
        intro c hcK2
        have hc_ch : c ∈ childBlocks d L q j b' :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hcK2).1).1
        calc baseCubes d L q j c
            ⊆ (childBlocks d L q j b').biUnion (baseCubes d L q j) :=
              Finset.subset_biUnion_of_mem _ hc_ch
          _ = baseCubes d L q (j + 1) b' := biUnion_childBlocks_baseCubes hL hb'
          _ ⊆ A3 := baseCubes_subset_cubes3 hb'
      have hsum_K2 : (K2.card : ℝ) * ((1 / 8 : ℝ) * ((4 ^ j) ^ d.toNat : ℝ)) ≤
          D.payOn J st.u X A3 := by
        calc (K2.card : ℝ) * ((1 / 8 : ℝ) * ((4 ^ j) ^ d.toNat : ℝ))
            = ∑ _c ∈ K2, (1 / 8 : ℝ) * ((4 ^ j) ^ d.toNat : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ c ∈ K2, D.payOn J st.u X (baseCubes d L q j c) :=
              Finset.sum_le_sum hK2_each
          _ ≤ D.payOn J st.u X A3 := D.sum_payOn_disjoint hJ st.u X K2 _ A3 hK2_disj hK2_sub
      have h1_le_factor : (1 : ℝ) ≤ (levelGap b (j + 1))⁻¹ * (4 ^ (j + 1) : ℝ) := by
        rw [inv_mul_eq_div, one_le_div hgap_pos]
        exact (levelGap_le_one hb0.le (by linarith) (j + 1)).trans (one_le_pow₀ (by norm_num))
      have hpay_nn := D.payOn_nonneg hJ st.u X A3
      calc (K2.card : ℝ) * ((4 ^ j) ^ d.toNat : ℝ)
          ≤ 8 * D.payOn J st.u X A3 := by linarith
        _ = 8 * (1 * D.payOn J st.u X A3) := by ring
        _ ≤ 8 * (((levelGap b (j + 1))⁻¹ * (4 ^ (j + 1) : ℝ)) * D.payOn J st.u X A3) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1_le_factor hpay_nn)
              (by norm_num)
        _ = 8 * (levelGap b (j + 1))⁻¹ * (4 ^ (j + 1) : ℝ) * D.payOn J st.u X A3 := by ring
    -- Bound Kind 1 children via relative isoperimetric inequality in `A3`
    have hK1_le : (K1.card : ℝ) * ((4 ^ j) ^ d.toNat : ℝ) ≤
        24 * (3 : ℝ) ^ (2 * d.toNat + 1) * (levelGap b (j + 1))⁻¹ *
          (4 ^ (j + 1) : ℝ) * D.payOn J st.u X A3 := by
      have hK1_disj : (K1 : Set (Sites d L)).PairwiseDisjoint
          (fun c => (baseCubes d L q j c).filter fun a => (st.u a).rich) := by
        have hd0 : (K1 : Set (Sites d L)).PairwiseDisjoint (baseCubes d L q j) :=
          subCorners_disjoint_on hLj
            ((Finset.filter_subset _ _).trans
              ((Finset.filter_subset _ _).trans (childBlocks_subset b')))
        exact fun x hx y hy hne => (hd0 hx hy hne).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hK1_rich : (1 / 24 : ℝ) * ((K1.card : ℝ) * ((4 ^ j) ^ d.toNat : ℝ)) ≤
          ((A3.filter fun a => (st.u a).rich).card : ℝ) := by
        calc (1 / 24 : ℝ) * ((K1.card : ℝ) * ((4 ^ j) ^ d.toNat : ℝ))
            = ∑ _c ∈ K1, (1 / 24 : ℝ) * ((4 ^ j) ^ d.toNat : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ c ∈ K1, (((baseCubes d L q j c).filter fun a => (st.u a).rich).card : ℝ) :=
              Finset.sum_le_sum fun c hc => (Finset.mem_filter.mp hc).2
          _ = ((K1.biUnion (fun c => (baseCubes d L q j c).filter fun a => (st.u a).rich)).card : ℝ) := by
              rw [← Nat.cast_sum, Finset.card_biUnion hK1_disj]
          _ ≤ ((A3.filter fun a => (st.u a).rich).card : ℝ) := by
              apply Nat.cast_le.mpr (Finset.card_le_card _)
              intro a ha
              rcases Finset.mem_biUnion.mp ha with ⟨c, hcK1, ha_f⟩
              obtain ⟨ha_c, hrich_a⟩ := Finset.mem_filter.mp ha_f
              have hc_ch : c ∈ childBlocks d L q j b' :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp hcK1).1).1
              have ha_b' : a ∈ baseCubes d L q (j + 1) b' := by
                rw [← biUnion_childBlocks_baseCubes hL hb']
                exact Finset.mem_biUnion.mpr ⟨c, hc_ch, ha_c⟩
              exact Finset.mem_filter.mpr ⟨baseCubes_subset_cubes3 hb' ha_b', hrich_a⟩
      have hiso := D.cubes3_isoperimetric hJ hL hb' st.u X
      have hprod := (mul_le_mul hK1_rich hN_3B
        (mul_nonneg (levelGap_pos hb0 (j + 1)).le (by positivity)) (Nat.cast_nonneg _)).trans hiso
      have hpow_r : (3 ^ d.toNat : ℝ) * ((3 * 4 ^ (j + 1) : ℕ) : ℝ) ^ (d.toNat + 1) =
          ((4 ^ (j + 1)) ^ d.toNat : ℝ) *
            ((3 : ℝ) ^ (2 * d.toNat + 1) * (4 ^ (j + 1) : ℝ)) := by
        have h3p : (3 : ℝ) ^ (2 * d.toNat + 1) =
            (3 : ℝ) ^ d.toNat * ((3 : ℝ) ^ d.toNat * 3) := by
          rw [two_mul, pow_add, pow_add, pow_one]; ring
        have h4p : ((3 * 4 ^ (j + 1) : ℕ) : ℝ) ^ (d.toNat + 1) =
            ((3 : ℝ) ^ d.toNat * 3) * (((4 ^ (j + 1)) ^ d.toNat : ℝ) * (4 ^ (j + 1) : ℝ)) := by
          push_cast
          rw [mul_pow, pow_succ (3 : ℝ), pow_succ ((4 : ℝ) ^ (j + 1))]
        rw [h3p, h4p]
        ring
      rw [hpow_r] at hprod
      have hpos_f : 0 < levelGap b (j + 1) * ((4 ^ (j + 1)) ^ d.toNat : ℝ) := by positivity
      have hl_rew : (1 / 24 : ℝ) * ((K1.card : ℝ) * ((4 ^ j) ^ d.toNat : ℝ)) *
          (levelGap b (j + 1) * ((4 ^ (j + 1)) ^ d.toNat : ℝ)) =
          (levelGap b (j + 1) * ((4 ^ (j + 1)) ^ d.toNat : ℝ)) *
            ((1 / 24 : ℝ) * ((K1.card : ℝ) * ((4 ^ j) ^ d.toNat : ℝ))) := by ring
      have hr_rew : ((4 ^ (j + 1)) ^ d.toNat : ℝ) *
          ((3 : ℝ) ^ (2 * d.toNat + 1) * (4 ^ (j + 1) : ℝ)) * D.payOn J st.u X A3 =
          (levelGap b (j + 1) * ((4 ^ (j + 1)) ^ d.toNat : ℝ)) *
            ((3 : ℝ) ^ (2 * d.toNat + 1) * (levelGap b (j + 1))⁻¹ *
              (4 ^ (j + 1) : ℝ) * D.payOn J st.u X A3) := by
        field_simp [hgap_pos.ne']
      rw [hl_rew, hr_rew] at hprod
      have hcanc := le_of_mul_le_mul_left hprod hpos_f
      linarith
    rw [hcard_act, add_mul]
    linarith [hK1_le, hK2_le]
  · -- Direct payment branch: `D.payOn J st.u X A3 ≥ levelGap b (j+1) * (4^(j+1))^d`
    have hact_le : (active.card : ℝ) * ((4 ^ j) ^ d.toNat : ℝ) ≤
        ((4 ^ (j + 1)) ^ d.toNat : ℝ) := by
      have hcard_le : active.card ≤ 4 ^ d.toNat := by
        rw [← card_childBlocks hL hb']
        exact Finset.card_le_card (Finset.filter_subset _ _)
      calc (active.card : ℝ) * ((4 ^ j) ^ d.toNat : ℝ)
          ≤ (4 ^ d.toNat : ℝ) * ((4 ^ j) ^ d.toNat : ℝ) := by gcongr; exact_mod_cast hcard_le
        _ = ((4 ^ (j + 1)) ^ d.toNat : ℝ) := by
            rw [← mul_pow, pow_succ']
    have h1 : ((4 ^ (j + 1)) ^ d.toNat : ℝ) ≤
        (levelGap b (j + 1))⁻¹ * D.payOn J st.u X A3 := by
      rw [inv_mul_eq_div, le_div_iff₀ hgap_pos, mul_comm]
      exact hpay_big
    have hcoef_ge1 : (1 : ℝ) ≤ (24 * (3 : ℝ) ^ (2 * d.toNat + 1) + 8) * (4 ^ (j + 1) : ℝ) := by
      have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (2 * d.toNat + 1) := one_le_pow₀ (by norm_num)
      have h4 : (1 : ℝ) ≤ (4 ^ (j + 1) : ℝ) := one_le_pow₀ (by norm_num)
      nlinarith
    have hrhs_nn : 0 ≤ (levelGap b (j + 1))⁻¹ * D.payOn J st.u X A3 :=
      mul_nonneg (inv_nonneg.mpr hgap_pos.le) (D.payOn_nonneg hJ st.u X A3)
    calc (active.card : ℝ) * ((4 ^ j) ^ d.toNat : ℝ)
        ≤ 1 * ((levelGap b (j + 1))⁻¹ * D.payOn J st.u X A3) := by rw [one_mul]; exact hact_le.trans h1
      _ ≤ ((24 * (3 : ℝ) ^ (2 * d.toNat + 1) + 8) * (4 ^ (j + 1) : ℝ)) *
            ((levelGap b (j + 1))⁻¹ * D.payOn J st.u X A3) :=
          mul_le_mul_of_nonneg_right hcoef_ge1 hrhs_nn
      _ = (24 * (3 : ℝ) ^ (2 * d.toNat + 1) + 8) * (levelGap b (j + 1))⁻¹ *
            (4 ^ (j + 1) : ℝ) * D.payOn J st.u X A3 := by ring

/-! ### Top-level non-full volume lower bound -/

/-- At any closed leaf whose support contains an `h`-hole configuration below
`cutoff d J ν`, the non-full lattice volume is at least `(ν / 2) * γ_k * L^d`. -/
theorem top_nonfull_volume {J ν : ℝ} (hJ : 0 < J) (hν : 0 < ν) (hν1 : ν < 1)
    {M k h : ℕ} (hL : blockSide q k ∣ L)
    (hrho : holeDensity d L h ≤ cutoff d J ν)
    {st : PlanState d L} {X : Finset (Sites d L)}
    (hcardX : X.card = h)
    (hcl : st.IsClosed q M k (ν / 8)) (hfit : D.stateFits J (ν / 8) k st X) :
    ν / 2 * levelGap (ν / 8) k * (torusSites d L : ℝ) ≤
      Grid.nonfull d L q st.u := by
  let Top := corners d L (blockSide q k)
  have hQk_pos : 0 < blockSide q k := pos_of_dvd_L hL
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hTop_pos : 0 < Top.card := by
    rw [card_block_corners hL]
    have hdiv_pos : 0 < L / blockSide q k :=
      Nat.div_pos (Nat.le_of_dvd hL_pos hL) hQk_pos
    positivity
  have hTop_posR : 0 < (Top.card : ℝ) := Nat.cast_pos.mpr hTop_pos
  let w : ↥Top → ℝ := fun _ => 1 / (Top.card : ℝ)
  let u_fn : ↥Top → ℝ := fun c => D.blockOcc J k c.1 X
  let n_fn : ↥Top → ℝ := fun c => (st.nonfullIn q k c.1 : ℝ) / ((4 ^ k) ^ d.toNat : ℝ)
  have hw_nn : ∀ c : ↥Top, 0 ≤ w c := fun _ => by unfold w; positivity
  have hw_sum : ∑ c : ↥Top, w c = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact mul_one_div_cancel hTop_posR.ne'
  have hu_nn : ∀ c : ↥Top, 0 ≤ u_fn c := fun c => D.blockOcc_nonneg hJ k c.1 X
  have hn_nn : ∀ c : ↥Top, 0 ≤ n_fn c := fun _ => by unfold n_fn; positivity
  have hmean : ∑ c : ↥Top, w c * u_fn c ≤ 1 - 3 * ν / 4 := by
    have hsum_top : ∑ c : ↥Top, u_fn c = ∑ c ∈ Top, D.blockOcc J k c X :=
      Finset.sum_coe_sort Top (fun c => D.blockOcc J k c X)
    dsimp only [w]
    rw [← Finset.mul_sum, hsum_top, D.sum_blockOcc_top hJ hL X, hcardX,
      one_div, inv_mul_cancel_left₀ hTop_posR.ne']
    have hN_pos : 0 < (torusSites d L : ℝ) := by unfold torusSites; positivity
    have hρ_pos : 0 < rhoStarConst d * J ^ densExp d :=
      mul_pos (Sec1.rhoStarConst_pos d) (Real.rpow_pos_of_pos hJ _)
    have hh_le : (h : ℝ) ≤ (1 - ν) * (rhoStarConst d * J ^ densExp d * (torusSites d L : ℝ)) := by
      unfold holeDensity cutoff at hrho
      have h1 := (div_le_iff₀ hN_pos).mp hrho
      have hde : d.toReal / (d.toReal + 2) = densExp d := rfl
      rw [hde] at h1
      linarith
    have hdiv_le : (h : ℝ) / (rhoStarConst d * J ^ densExp d * (torusSites d L : ℝ)) ≤ 1 - ν :=
      (div_le_iff₀ (mul_pos hρ_pos hN_pos)).mpr hh_le
    linarith
  have hlow : ∀ c : ↥Top, u_fn c < 1 - ν / 4 → levelGap (ν / 8) k ≤ n_fn c := by
    intro c hlt
    have hb0 : 0 < ν / 8 := by linarith
    have hb_le : ν / 8 ≤ 1 / 4 := by linarith
    have hout_lt : outerMargin (ν / 8) k < ν / 4 := by
      simpa [show (2 : ℝ) * (ν / 8) = ν / 4 by ring] using outerMargin_lt_two_mul hb0 k
    have hlt_out : D.blockOcc J k c.1 X < 1 - outerMargin (ν / 8) k := by linarith
    have hr_c : st.isRead k c.1 := hcl.1 c.1 c.2
    have hc_mem : c.1 ∈ corners d L (blockSide q k) := c.2
    have hn_c : st.isNonfullBlock k c.1 := by
      cases k with
      | zero =>
        have hc0 : c.1 ∈ corners d L q := by simpa using hc_mem
        rw [D.blockOcc_zero J hc0 X, outerMargin_zero] at hlt_out
        have hfc := hfit.1 c.1 hc0
        simp only [PlanState.isNonfullBlock]
        rintro (hfull | hunread)
        · rw [hfull] at hfc; linarith [hfc.1]
        · exact hr_c hunread
      | succ m =>
        simp only [PlanState.isNonfullBlock]
        have hfc := (hfit.2 (m + 1) (by omega) le_rfl c.1 hc_mem).1
        cases hk : st.bState (m + 1) c.1
        · exact (hr_c hk).elim
        · linarith [(hfc hk).1]
        · rfl
    have hlo_inner : D.blockOcc J k c.1 X ≤ 1 - innerMargin (ν / 8) k := by
      rcases D.nonfullBlock_occ_dichotomy hb0.le (by linarith) hfit le_rfl c.2 hn_c with h1 | h2
      · exact h1
      · linarith [innerMargin_pos hb0 k]
    have hvol := D.lemma_3_3_a_vol hJ hb0 hb_le hcl hfit le_rfl hL c.2 hn_c hlo_inner
    unfold n_fn
    exact (le_div_iff₀ (by positivity)).mpr hvol
  have hmass := nonfull_mass w u_fn n_fn hν hν1 (levelGap_pos (by linarith) k).le
    hw_nn hw_sum hu_nn hmean hn_nn hlow
  have hN_eq : (torusSites d L : ℝ) =
      (Top.card : ℝ) * ((4 ^ k) ^ d.toNat : ℝ) * (q : ℝ) ^ d.toNat := by
    unfold torusSites Top
    rw [card_block_corners hL]
    push_cast
    rw [← mul_pow, ← mul_pow]
    congr 1
    have hdiv := Nat.div_mul_cancel hL
    have hcast : ((L / blockSide q k : ℕ) : ℝ) * ((q : ℝ) * (4 : ℝ) ^ k) = (L : ℝ) := by
      have : ((L / blockSide q k : ℕ) : ℝ) * (blockSide q k : ℝ) = (L : ℝ) := by
        exact_mod_cast hdiv
      unfold blockSide at this
      push_cast at this
      exact this
    linarith
  have hsum_nf : (∑ c : ↥Top, w c * n_fn c) * (torusSites d L : ℝ) =
      Grid.nonfull d L q st.u := by
    dsimp only [w, n_fn]
    simp_rw [div_mul_div_comm, one_mul, ← Finset.sum_div]
    have hcoe : (∑ c : ↥Top, (st.nonfullIn q k c.1 : ℝ)) =
        ∑ c ∈ Top, (st.nonfullIn q k c : ℝ) :=
      Finset.sum_coe_sort Top (fun c => (st.nonfullIn q k c : ℝ))
    rw [hcoe]
    have hdisj : (Top : Set (Sites d L)).PairwiseDisjoint
        (fun c => (baseCubes d L q k c).filter fun a => ¬ (st.u a).rich) :=
      fun x hx y hy hne => (subCorners_disjoint hL hx hy hne).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have htot : ∑ c ∈ Top, st.nonfullIn q k c =
        ((corners d L q).filter fun a => ¬ (st.u a).rich).card := by
      unfold PlanState.nonfullIn
      rw [← Finset.card_biUnion hdisj, ← Finset.filter_biUnion]
      have hbi : Top.biUnion (baseCubes d L q k) = corners d L q := biUnion_subCorners hL
      rw [hbi]
    rw [← Nat.cast_sum, htot, hN_eq]
    unfold nonfull
    set den : ℝ := (Top.card : ℝ) * ((4 ^ k) ^ d.toNat : ℝ)
    have hden_ne : den ≠ 0 := by unfold den; positivity
    calc (((corners d L q).filter fun a => ¬ (st.u a).rich).card : ℝ) / den *
          (den * (q : ℝ) ^ d.toNat)
        = (((corners d L q).filter fun a => ¬ (st.u a).rich).card : ℝ) / den * den *
            (q : ℝ) ^ d.toNat := (mul_assoc _ _ _).symm
      _ = (((corners d L q).filter fun a => ¬ (st.u a).rich).card : ℝ) * (q : ℝ) ^ d.toNat := by
          rw [div_mul_cancel₀ _ hden_ne]
      _ = (q : ℝ) ^ d.toNat * (((corners d L q).filter fun a => ¬ (st.u a).rich).card : ℝ) :=
          mul_comm _ _
  rw [← hsum_nf]
  exact mul_le_mul_of_nonneg_right hmass (Nat.cast_nonneg _)

end Grid

end WeakExchange
