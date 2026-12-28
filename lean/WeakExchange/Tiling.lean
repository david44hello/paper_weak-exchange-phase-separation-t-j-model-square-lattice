-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.OpenCube
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

/-! # Packing ground states on disjoint subsets of an arbitrary graph -/

variable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {J : ℝ}

/-- Ground energy on the induced subgraph of A, indexed by the number
of electrons. In all applications n ≤ #A. -/
def partF (J : ℝ) (A : Finset V) (n : ℕ) : ℝ :=
  eTJ (subGraph G (· ∈ A)) J (A.card - n)

lemma partF_univ (J : ℝ) (n : ℕ) :
    partF G J Finset.univ n = eTJ G J (Fintype.card V - n) := by
  let e : ↥(Finset.univ : Finset V) ≃ V :=
    ⟨Subtype.val, fun x => ⟨x, Finset.mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩
  rw [partF, Finset.card_univ]
  exact TorusBox.eTJ_congr e _ _ (fun _ _ => Iff.rfl) _ _

omit [Fintype V] in
lemma partF_nonpos (hj : 0 ≤ J) (A : Finset V) (n : ℕ) : partF G J A n ≤ 0 := by
  apply energy_nonpos _ hj
  simp

omit [Fintype V] in
lemma partF_split (hj : 0 ≤ J) {A B : Finset V} (hab : B ⊆ A) {n m : ℕ}
    (hn : n ≤ B.card) (hm : m ≤ (A \ B).card) :
    partF G J A (n + m) ≤ partF G J B n + partF G J (A \ B) m := by
  let p := fun x : ↥A => x.1 ∈ B
  let e : {x : ↥A // p x} ≃ ↥B :=
    ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, hab x.2⟩, x.2⟩, fun _ => rfl, fun _ => rfl⟩
  let e' : {x : ↥A // ¬p x} ≃ ↥(A \ B) :=
    ⟨fun x => ⟨x.1.1, Finset.mem_sdiff.mpr ⟨x.1.2, x.2⟩⟩,
      fun x => ⟨⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩, (Finset.mem_sdiff.mp x.2).2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have h₁ : B.card - n ≤ Fintype.card {x : ↥A // p x} := by
    rw [Fintype.card_congr e, Fintype.card_coe]; omega
  have h₂ : (A \ B).card - m ≤ Fintype.card {x : ↥A // ¬p x} := by
    rw [Fintype.card_congr e', Fintype.card_coe]; omega
  have hg := tj_split_upper (subGraph G (· ∈ A)) p J hj _ _ h₁ h₂
  have hsum : A.card - (n + m) = B.card - n + ((A \ B).card - m) := by
    have := Finset.card_le_card hab
    rw [Finset.card_sdiff_of_subset hab] at hm ⊢
    omega
  unfold partF
  rw [hsum]
  refine hg.trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
  · exact TorusBox.eTJ_congr e _ _ (fun _ _ => Iff.rfl) _ _
  · exact TorusBox.eTJ_congr e' _ _ (fun _ _ => Iff.rfl) _ _

variable {ι : Type} [DecidableEq ι]

omit [Fintype V] in
/-- Pack any finite disjoint collection with no increase of energy.
All remaining sites can be left empty of electrons. -/
theorem pack_parts (hj : 0 ≤ J) (B : ι → Finset V) (n : ι → ℕ)
    (I : Finset ι) (hd : (I : Set ι).PairwiseDisjoint B)
    (hn : ∀ i ∈ I, n i ≤ (B i).card)
    (A : Finset V) (ha : ∀ i ∈ I, B i ⊆ A) :
    (∑ i ∈ I, n i) ≤ A.card ∧
    partF G J A (∑ i ∈ I, n i) ≤ ∑ i ∈ I, partF G J (B i) (n i) := by
  induction I using Finset.induction_on generalizing A with
  | empty => simp [partF_nonpos G hj]
  | @insert j I hjI ih =>
    have hs : (I : Set ι) ⊆ (↑(insert j I) : Set ι) := Finset.subset_insert _ _
    have hj' := Finset.mem_insert_self j I
    have hi : ∀ i ∈ I, B i ⊆ A \ B j := by
      intro i hi x hx
      have hne : i ≠ j := fun e => hjI (e ▸ hi)
      exact Finset.mem_sdiff.mpr ⟨ha i (hs hi) hx,
        Finset.disjoint_left.mp (hd (hs hi) hj' hne) hx⟩
    have hd' : (I : Set ι).PairwiseDisjoint B :=
      fun _ h₁ _ h₂ hne => hd (hs h₁) (hs h₂) hne
    obtain ⟨hc, he⟩ := ih hd' (fun i hi => hn i (hs hi)) _ hi
    have hsub := ha j hj'
    have hn' := hn j hj'
    rw [Finset.sum_insert hjI, Finset.sum_insert hjI]
    constructor
    · have := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset hsub] at hc
      omega
    · exact (partF_split G hj hsub hn' hc).trans (add_le_add le_rfl he)

end WeakExchange
