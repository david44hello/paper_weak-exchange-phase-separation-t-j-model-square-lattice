-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Crude
public import WeakExchange.SpinRead
import Mathlib

/-! # Exchange readings on a random family of cells

Use the disjoint union of outcome sets, extending states by zero away from
the chosen draw. This preserves expectations without a cardinality factor. -/

@[expose] public section
noncomputable section
namespace WeakExchange.Crude
open HubbardCoexistence HubbardCoexistence.Phys Reading

variable {d : Dim} {L : ℕ} [NeZero L] {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev Outcomes (τ : ℝ) (P : Ω → Finset (Region d L)) :=
  Σ ω : Ω, ReadOutcome d L τ (P ω)

def paddedRead (τ : ℝ) (P : Ω → Finset (Region d L)) (f : TJConf (Sites d L) → H)
    (ω : Ω) (s : Outcomes τ P) : TJConf (Sites d L) → H :=
  if s.1 = ω then readWave d τ (P s.1) s.2 f else 0

lemma paddedRead_sum (τ : ℝ) (P : Ω → Finset (Region d L)) (f : TJConf (Sites d L) → H)
    (ω : Ω) (g : (TJConf (Sites d L) → H) → ℝ) (hg : g 0 = 0) :
    ∑ s, g (paddedRead τ P f ω s) =
      ∑ s : ReadOutcome d L τ (P ω), g (readWave d τ (P ω) s f) := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single ω]
  · simp [paddedRead]
  · intro ω' _ h
    simp [paddedRead, h, hg]
  · exact fun h => (h (Finset.mem_univ ω)).elim

theorem readingDecomp_of_cells (π : Law Ω) (f : TJConf (Sites d L) → H)
    {τ : ℝ} (hτ : 0 < τ) {l : ℕ} (hl : 1 ≤ l) (P : Ω → Finset (Region d L))
    (hP : ∀ ω, 0 < π.weight ω → (P ω : Set (Region d L)).PairwiseDisjoint id)
    (hcard : ∀ ω, 0 < π.weight ω → ∀ D ∈ P ω, l ^ d.toNat ≤ D.card) :
    ReadingDecomp d π f (paddedRead τ P f) (readBondConst d 1 τ) l := by
  refine ⟨readBondConst_nonneg d zero_lt_one τ, ?_, ?_⟩
  · intro ω hω φ
    rw [paddedRead_sum τ P f ω (fun ψ => ∑ η, φ (holes η) * ‖ψ η‖ ^ 2) (by simp)]
    exact lemma_8_2_wave_hole_weight_eq d hτ (hP ω hω) φ f
  · intro ω hω u v _
    rw [paddedRead_sum τ P f ω (ordCost (stdSign _) u v) (by simp [ordCost])]
    simpa only [one_add_one_eq_two, Exclusion.siteWt] using
      lemma_8_2_ordCost_le d hτ zero_lt_one (hP ω hω) hl (hcard ω hω) (stdSign _) u v f

end WeakExchange.Crude
