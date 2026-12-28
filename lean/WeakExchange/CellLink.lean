-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ManyCollar
import Mathlib

/-! # The cell charges in Sections 4, 5 and 15 -/

@[expose] public section
noncomputable section
namespace WeakExchange.Cells
open HubbardCoexistence HubbardFerro HubbardSurface
open scoped Classical

variable {d : Dim} {L q : ℕ} [NeZero L] {R w : ℝ} (K : Cells d L R w)

lemma origins_zero (hK : K.offset = 0) : K.origins = corners d L K.k := by
  simp [origins,hK]

/-- A cell contained in the region meets it, including when the region
wraps around the torus. No comparison of the other sign is needed. -/
lemma contained_le_meeting (hK : K.offset = 0) (η : ℝ) (p : Pair d L)
    (Ω Y : Region d L) :
    K.rawBadCharge η p Ω Y ≤ p.badCellsAt Ω R η K.k K.large Y := by
  rw [rawBadCharge,← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun z _ _ => add_nonneg zero_le_one (p.localTrace_nonneg _))
  intro a ha
  obtain ⟨ha',hb⟩ := Finset.mem_filter.mp ha
  obtain ⟨hor,hbox⟩ := Finset.mem_filter.mp ha'
  rw [K.origins_zero hK] at hor
  have hmem : a ∈ cube K.k a := by simp [cube,K.pos]
  exact Finset.mem_filter.mpr ⟨hor, ⟨a,Finset.mem_inter.mpr ⟨hmem,hbox hmem⟩⟩,hb⟩

/-- Use the threshold multiplied by the number of neighboring cubes.
The two numerical factors are 9 for d = 2 and 27 for d = 3. -/
theorem charge_le_gamma (hK : K.offset = 0) (D : Grid d L q)
    (W : Window) (η C₂ : ℝ) (p : Pair d L) {z : Sites d L} (hz : z ∈ corners d L q) :
    K.charge W η (3^d.toNat*C₂) q p z ≤ p.gammaCube W R η C₂ q K.k K.large z := by
  unfold charge Pair.gammaCube
  rw [enlarged_eq_threeCube D.positive D.divides hz]
  exact add_le_add_left (K.contained_le_meeting hK η p p.Ω _) _

/-- A retained interior cell has exactly the old charge for both
its type and its shifted kinetic contribution. -/
theorem interior_charge {p r : Pair d L} {I : Region d L}
    (hp : Pair.preserves R p r I) (W : Window) (η C₂ : ℝ) (z : Sites d L)
    (hy : enlarged d L q z ⊆ I ∩ away d (4*R) Iᶜ)
    (hb : ∀ a ∈ K.inside (enlarged d L q z), K.large a ⊆ I ∩ away d (4*R) Iᶜ) :
    K.charge W η C₂ q r z = K.charge W η C₂ q p z := by
  unfold charge
  dsimp only
  rw [hp.q_eq hy]
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [hp.bad_iff (hb a ha),hp.trace_eq (hb a ha)]

/-- Empty-cell charge for the localized reference comparison using
the same value of η at every cell. -/
lemma emptyVolume_le (hR : 0 < R) (η : ℝ) (p : Pair d L) (Y : Region d L) :
    K.emptyVolume η p Y ≤ vol d R Y :=
  K.rawEmpty_le hR η p p.Ω Y

end WeakExchange.Cells
