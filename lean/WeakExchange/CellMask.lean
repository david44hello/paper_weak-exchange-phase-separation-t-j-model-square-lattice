-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Surface
import Mathlib

/-! # Cell classification before compressing the one-body density

The occupied spin lines of the uncompressed density may extend outside
the low-exchange region. The volume tests use that region, while all
traces and the trace norm still see the entire enlarged box.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardFerro HubbardSurface

variable {d : Dim} {L : ℕ} [NeZero L]

namespace Pair
variable (p : Pair d L)

/-- Full cell predicate with an explicit low-exchange site set `Ω`.
When `Ω = p.Ω`, this coincides definitionally with `p.full`. -/
def fullAt (Ω : Region d L) (R η : ℝ) (B : Region d L) : Prop :=
  ((B \ Ω).card : ℝ) / R ^ d.toNat ≤ η ∧
    ∃ χ : Spinor, (∑ i, ‖χ i‖ ^ 2) = 1 ∧
      (∑ x ∈ B, ∑ j : Fin 3, (blochVec (p.χ x) j - blochVec χ j) ^ 2) / R ^ d.toNat ≤ η ∧
      Holes.matTraceNorm (block (d := d) B (p.Γ - ballKernel d L R χ)) ≤ η

/-- Empty cell predicate with an explicit low-exchange site set `Ω`.
When `Ω = p.Ω`, this coincides definitionally with `p.empty`. -/
def emptyAt (Ω : Region d L) (R η : ℝ) (B : Region d L) : Prop :=
  ((B ∩ Ω).card : ℝ) / R ^ d.toNat ≤ η ∧ p.localTrace B ≤ η

/-- Bad cell predicate with an explicit low-exchange site set `Ω`.
When `Ω = p.Ω`, this coincides definitionally with `p.bad`. -/
def badAt (Ω : Region d L) (R η : ℝ) (B : Region d L) : Prop :=
  ¬p.fullAt Ω R η B ∧ ¬p.emptyAt Ω R η B

@[simp]
lemma fullAt_self (R η : ℝ) (B : Region d L) : p.fullAt p.Ω R η B ↔ p.full R η B := Iff.rfl

@[simp]
lemma emptyAt_self (R η : ℝ) (B : Region d L) : p.emptyAt p.Ω R η B ↔ p.empty R η B := Iff.rfl

@[simp]
lemma badAt_self (R η : ℝ) (B : Region d L) : p.badAt p.Ω R η B ↔ p.bad R η B := Iff.rfl

lemma full_of_fullAt {Ω B : Region d L} {R η : ℝ} (hs : Ω ⊆ p.Ω)
    (hR : 0 < R) (hf : p.fullAt Ω R η B) : p.full R η B := by
  refine ⟨le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_))
    (pow_pos hR d.toNat).le) hf.1,hf.2⟩
  exact fun _ hx => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1,
    fun h => (Finset.mem_sdiff.mp hx).2 (hs h)⟩

end Pair

namespace Cells
variable {R w : ℝ} (K : Cells d L R w)

open Classical in
def rawEmptyVolume (η : ℝ) (p : Pair d L) (Ω Y : Region d L) :=
  ∑ a ∈ K.inside Y, if p.emptyAt Ω R η (K.large a) then vol d R (K.box a) else 0

open Classical in
def rawBadCharge (η : ℝ) (p : Pair d L) (Ω Y : Region d L) :=
  ∑ a ∈ K.inside Y, if p.badAt Ω R η (K.large a) then 1 + p.localTrace (K.large a) else 0

end Cells
end WeakExchange
