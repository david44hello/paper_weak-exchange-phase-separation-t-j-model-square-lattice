-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.LocalReading
import Mathlib

/-! # Splitting the exchange-window product across a partition of the measured cells -/

@[expose] public section
noncomputable section
namespace WeakExchange.Reading
open HubbardCoexistence HubbardCoexistence.Phys HubbardCoexistence.Phys.Measurement
open scoped Matrix

variable {d : Dim} {L : ℕ} [NeZero L] {τ : ℝ}
    {P : Finset (Finset (Sites d L))}

def readSideEquiv (τ : ℝ) (P : Finset (Finset (Sites d L)))
    (p : Finset (Sites d L) → Prop) [DecidablePred p] :
    ({D : ↥P // p D.1} → ZMod (torusReadWindows τ)) ≃ ReadOutcome d L τ (P.filter p) where
  toFun s i := (ZMod.finEquiv _).symm
    (s ⟨⟨i.1,(Finset.mem_filter.mp i.2).1⟩,(Finset.mem_filter.mp i.2).2⟩)
  invFun s i := ZMod.finEquiv _ (s ⟨i.1.1,Finset.mem_filter.mpr ⟨i.1.2,i.2⟩⟩)
  left_inv s := by funext i; simp
  right_inv s := by funext i; simp

def readSide (hτ : 0 < τ) (hP : (P : Set (Finset (Sites d L))).PairwiseDisjoint id)
    (p : Finset (Sites d L) → Prop) [DecidablePred p]
    {U : Finset (Sites d L)} (hu : ∀ D ∈ P, p D → D ⊆ U) :
    LocalReading U ({D : ↥P // p D.1} → ZMod (torusReadWindows τ)) :=
  (LocalReading.smooth hτ
    (P := P.filter p) (fun _ ha _ hb h => hP (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 h)
    (fun D hD => hu D (Finset.mem_filter.mp hD).1 (Finset.mem_filter.mp hD).2)).relabel
      (readSideEquiv τ P p)

lemma readConfMat_split (hP : (P : Set (Finset (Sites d L))).PairwiseDisjoint id)
    (p : Finset (Sites d L) → Prop) [DecidablePred p]
    (s : ↥P → ZMod (torusReadWindows τ)) :
    readConfMat d L τ P (fun D => (ZMod.finEquiv _).symm (s D)) =
      readConfMat d L τ (P.filter (fun D => ¬p D))
        (readSideEquiv τ P (fun D => ¬p D) (fun D => s D.1)) *
      readConfMat d L τ (P.filter p) (readSideEquiv τ P p (fun D => s D.1)) := by
  let I := P.filter fun D => ¬ p D
  let E := P.filter p
  have hi : (I : Set (Finset (Sites d L))).PairwiseDisjoint id :=
    fun _ ha _ hb h => hP (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 h
  have he : (E : Set (Finset (Sites d L))).PairwiseDisjoint id :=
    fun _ ha _ hb h => hP (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 h
  have hdis : Disjoint I E := Finset.disjoint_left.mpr fun D h1 h2 =>
    (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hu : I ∪ E = P := by rw [Finset.union_comm]; exact Finset.filter_union_filter_not_eq p P
  let w := extendWindow (fun D : ↥P => (ZMod.finEquiv _).symm (s D))
  let f := fun D => realCfc (torusReadTheta τ (w D)) (cellExMat (torusGraph d.toNat L) D)
  have hpair := realCfc_cellExMat_pairwise_commute τ hP w
  have hpair' := realCfc_cellExMat_pairwise_commute τ (hu.symm ▸ hP :
    ((I ∪ E : Finset _) : Set (Finset (Sites d L))).PairwiseDisjoint id) w
  unfold readConfMat
  rw [dite_eq_left hP, dite_eq_left hi, dite_eq_left he]
  refine (show P.noncommProd f hpair = (I ∪ E).noncommProd f hpair' from
    Finset.noncommProd_congr hu.symm (fun _ _ => rfl) _).trans ?_
  rw [Finset.noncommProd_union_of_disjoint hdis]
  congr 1
  · refine Finset.noncommProd_congr rfl (fun D hD => ?_) _
    dsimp only [f,w]
    rw [extendWindow_mem _ (Finset.mem_filter.mp hD).1, extendWindow_mem _ hD]
    rfl
  · refine Finset.noncommProd_congr rfl (fun D hD => ?_) _
    dsimp only [f,w]
    rw [extendWindow_mem _ (Finset.mem_filter.mp hD).1, extendWindow_mem _ hD]
    rfl

end WeakExchange.Reading
