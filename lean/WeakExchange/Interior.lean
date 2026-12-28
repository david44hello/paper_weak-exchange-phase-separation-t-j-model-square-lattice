-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Collar
import Mathlib

/-! # Transfer of cell types in the interior of the retained region -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardFerro HubbardSurface

/-- The period of the grid is also a period of the torus. -/
lemma CorrectPeriod.torus {R ρ : ℝ} {q L : ℕ} (hp : CorrectPeriod R ρ q)
    (hq : q ∣ L) : CorrectPeriod R ρ L := by
  obtain ⟨k, hl, hu, hd⟩ := hp
  exact ⟨k, hl, hu, hd.trans hq⟩

namespace Pair
variable {d : Dim} {L : ℕ} [NeZero L] {p r : Pair d L} {R : ℝ} {I B : Region d L}

lemma preserves.trace_eq (hr : preserves R p r I) (hB : B ⊆ I ∩ away d (4*R) Iᶜ) :
    r.localTrace B = p.localTrace B := by
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun i _ => ?_
  rw [interior_eq hr (hB hx) (hB hx)]

lemma preserves.block_eq (hr : preserves R p r I) (hB : B ⊆ I ∩ away d (4*R) Iᶜ)
    (A : Kernel d L) : block (d := d) B (r.Γ - A) = block (d := d) B (p.Γ - A) := by
  ext ⟨x,i⟩ ⟨y,j⟩
  simp only [block, Matrix.of_apply, Matrix.sub_apply]
  split_ifs with h
  · rw [interior_eq hr (hB h.1) (hB h.2)]
  · rfl

lemma preserves.empty_iff (hr : preserves R p r I) (hB : B ⊆ I ∩ away d (4*R) Iᶜ)
    (η : ℝ) : r.empty R η B ↔ p.empty R η B := by
  have he : B ∩ r.Ω = B ∩ p.Ω := by
    ext x
    simp only [Finset.mem_inter]
    exact and_congr_right fun hx => (hr.1 x (Finset.mem_inter.mp (hB hx)).1).1
  rw [empty, empty, he, hr.trace_eq hB]

lemma preserves.full_iff (hr : preserves R p r I) (hB : B ⊆ I ∩ away d (4*R) Iᶜ)
    (η : ℝ) : r.full R η B ↔ p.full R η B := by
  have he : B \ r.Ω = B \ p.Ω := by
    ext x
    simp only [Finset.mem_sdiff]
    exact and_congr_right fun hx => not_congr (hr.1 x (Finset.mem_inter.mp (hB hx)).1).1
  rw [full, full, he]
  refine and_congr_right fun _ => exists_congr fun χ => and_congr_right fun _ => ?_
  have hn : (∑ x ∈ B, ∑ j : Fin 3, (blochVec (r.χ x) j - blochVec χ j) ^ 2) =
      ∑ x ∈ B, ∑ j : Fin 3, (blochVec (p.χ x) j - blochVec χ j) ^ 2 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(hr.1 x (Finset.mem_inter.mp (hB hx)).1).2]
  rw [hn, hr.block_eq hB]

/-- Apply this to the entire enlarged box B of a cell, including the
sites off Ω that still enter the spin-direction test. -/
theorem preserves.bad_iff (hr : preserves R p r I) (hB : B ⊆ I ∩ away d (4*R) Iᶜ)
    (η : ℝ) : r.bad R η B ↔ p.bad R η B := by
  rw [bad, bad, hr.full_iff hB, hr.empty_iff hB]

end Pair
end WeakExchange
