-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CollarCellSum2D
public import SquareTJ.CollarRegularCell2D
import Mathlib

/-! # Charging active cells to the cubes meeting them -/

@[expose] public section
noncomputable section
namespace SquareTJ.Collar2D.TruncatedPair
open WeakExchange WeakExchange.TruncatedPair
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open scoped BigOperators Classical

variable {L q : ℕ} [NeZero L] {R w η : ℝ} {I O H : Region .d2 L}

private lemma sum_biUnion_le_sum_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (T : Finset α) (F : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ T.biUnion F, f b ≤ ∑ a ∈ T, ∑ b ∈ F a, f b := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hdisj : Disjoint (F a) ((T.biUnion F) \ F a) := by
      rw [Finset.disjoint_left]
      intro b h1 h2; exact (Finset.mem_sdiff.mp h2).2 h1
    have hunion : F a ∪ T.biUnion F = F a ∪ ((T.biUnion F) \ F a) := by
      ext b; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
    rw [hunion, Finset.sum_union hdisj]
    have hsdiff : ∑ b ∈ (T.biUnion F) \ F a, f b ≤ ∑ b ∈ T.biUnion F, f b :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun b _ _ => hf b
    exact add_le_add le_rfl (hsdiff.trans ih)

/-- Active cells meeting at least one cold boundary cube. -/
def coldBoxes (K : Cells .d2 L R w) (q : ℕ) (O I H : Region .d2 L) :=
  (surfaceCubes .d2 q O \ H).biUnion (cubeActiveCells K q I)

def localized (R w : ℝ) (q : ℕ) (O I : Region .d2 L) :=
  ∀ z ∈ corners .d2 L q,
    (cube q z ∩ thicken .d2 (10*w*R) (rim .d2 I ∪ rim .d2 Iᶜ)).Nonempty →
      z ∈ surfaceCubes .d2 q O

lemma box_cover (K : Cells .d2 L R w) (hq : 0 < q) (hd : q ∣ L)
    (hR : 0 < R) (hw : 0 < w) (hi : I.Nonempty) (hloc : localized R w q O I) :
    activeBoxes K I ⊆ (surfaceCubes .d2 q O).biUnion (cubeActiveCells K q I) := by
  intro z hz
  obtain ⟨ho,x,hx,hxi,hxu⟩ := Finset.mem_filter.mp hz
  obtain ⟨a,ha,hxa,_⟩ := mem_surfaceCubes_of_rescaledDist_le hq hd hR hi hloc hxi
    (by linarith)
  exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr
    ⟨ho,x,Finset.mem_inter.mpr ⟨hx,hxa⟩,hxi,hxu⟩⟩

lemma active_pay (K : Cells .d2 L R w) (hq : 0 < q) (hd : q ∣ L)
    (hR : 0 < R) (hw : 0 < w) (hi : I.Nonempty) (hloc : localized R w q O I)
    (f : Sites .d2 L → ℝ) (hf : ∀ z, 0 ≤ f z) :
    ∑ z ∈ activeBoxes K I, f z ≤
      ∑ a ∈ surfaceCubes .d2 q O, ∑ z ∈ cubeActiveCells K q I a, f z :=
  (Finset.sum_le_sum_of_subset_of_nonneg (box_cover K hq hd hR hw hi hloc)
    (fun z _ _ => hf z)).trans (sum_biUnion_le_sum_of_nonneg _ _ _ hf)

def badCell (K : Cells .d2 L R w) (η : ℝ) (p : Pair .d2 L) (z : Sites .d2 L) :=
  if p.bad R η (K.large z) then 1 + p.localTrace (K.large z) else 0

def emptyCell (K : Cells .d2 L R w) (η : ℝ) (p : Pair .d2 L) (z : Sites .d2 L) :=
  if p.empty R η (K.large z) then w^1 else 0

def oppositeCell (w : ℝ) (v : Sites .d2 L → Fin 3 → ℝ) (i : SpinGrid.Index w)
    (z : Sites .d2 L) :=
  w^2 * if vecNorm (v z + SpinGrid.dir w i) ≤ 3/w then (1:ℝ) else 0

lemma badCell_nonneg (K : Cells .d2 L R w) (η : ℝ) (p : Pair .d2 L)
    (z : Sites .d2 L) : 0 ≤ badCell K η p z := by
  unfold badCell
  split
  · exact add_nonneg zero_le_one (NearSurface.localTrace_nonneg _ _)
  · exact le_rfl

lemma emptyCell_nonneg (hw : 0 ≤ w) (K : Cells .d2 L R w) (η : ℝ) (p : Pair .d2 L)
    (z : Sites .d2 L) : 0 ≤ emptyCell K η p z := by
  unfold emptyCell
  split <;> positivity

omit [NeZero L] in
lemma oppositeCell_nonneg (_hw : 0 ≤ w) (v : Sites .d2 L → Fin 3 → ℝ)
    (i : SpinGrid.Index w) (z : Sites .d2 L) : 0 ≤ oppositeCell w v i z := by
  unfold oppositeCell
  split <;> positivity

lemma bad_pay (K : Cells .d2 L R w) (η : ℝ) (p : Pair .d2 L) (q : ℕ) (O I H : Region .d2 L) :
    ∑ z ∈ coldBoxes K q O I H, badCell K η p z ≤
      ∑ a ∈ surfaceCubes .d2 q O \ H, badCost K η q p I a :=
  sum_biUnion_le_sum_of_nonneg _ _ _ (badCell_nonneg K η p)

lemma opposite_pay (K : Cells .d2 L R w) (hq : 0 < q) (hd : q ∣ L)
    (hR : 0 < R) (hw : 0 < w) (hi : I.Nonempty) (hloc : localized R w q O I)
    (v : Sites .d2 L → Fin 3 → ℝ) (i : SpinGrid.Index w) :
    ∑ z ∈ activeBoxes K I, oppositeCell w v i z ≤
      ∑ a ∈ surfaceCubes .d2 q O, directionCost K q (fun _ => v) i I a := by
  refine (active_pay K hq hd hR hw hi hloc _ (oppositeCell_nonneg hw.le v i)).trans
    (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
  unfold directionCost oppositeCell
  rw [Finset.mul_sum]
  rfl

end SquareTJ.Collar2D.TruncatedPair
