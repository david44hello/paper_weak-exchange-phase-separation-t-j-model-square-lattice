-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SurfaceGeometry
public import WeakExchange.ManyCollar
import Mathlib

/-! # Exact expected volume of the random surface -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardSurface

namespace Law
variable {ι α : Type} [Fintype ι] [Fintype α]

/-- Push a finite probability law through a deterministic map. -/
def image [DecidableEq α] (π : Law ι) (f : ι → α) : Law α where
  weight a := ∑ i, if f i = a then π.weight i else 0
  nonnegative a := Finset.sum_nonneg fun i _ => by split <;> [exact π.nonnegative i; exact le_rfl]
  total := by
    rw [Finset.sum_comm]
    simp [π.total]

lemma mean_image [DecidableEq α] (π : Law ι) (f : ι → α) (g : α → ℝ) :
    (π.image f).mean g = π.mean (fun i => g (f i)) := by
  simp only [image,mean,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- Draw the second variable uniformly and independently of the first. -/
def withUniform (π : Law ι) (α : Type) [Fintype α] [Nonempty α] : Law (ι × α) where
  weight z := π.weight z.1 / Fintype.card α
  nonnegative z := div_nonneg (π.nonnegative _) (Nat.cast_nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_const,nsmul_eq_mul,
      mul_div_cancel₀ _ (by positivity : (Fintype.card α:ℝ) ≠ 0),π.total]

lemma mean_withUniform (π : Law ι) (α : Type) [Fintype α] [Nonempty α] (g : ι × α → ℝ) :
    (π.withUniform α).mean g = π.mean (fun i => (∑ a, g (i,a)) / Fintype.card α) := by
  rw [mean,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [withUniform, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Law

namespace Geometry
variable {d L m l : ℕ} [NeZero L]

omit [NeZero L] in
lemma corner_shift (v : Site d L) (ω : PartSample d L m l) (J : CellIdx d m) :
    cellCorner L m l (shiftPartSample v ω) J = cellCorner L m l ω J + v :=
  funext fun i => coordEnd_shiftCoordSample (v i) (ω i) (J i)

lemma snap_card (hp : ValidCellParams L m l) (ω : PartSample d L m l)
    (U : Finset (Site d L)) :
    (snapCells m l ω U).card = ∑ J : CellIdx d m,
      if cellCorner L m l ω J ∈ U then (cell L m l ω J).card else 0 := by
  rw [snapCells, ← Finset.sum_filter]
  exact Finset.card_biUnion (fun _ _ _ _ h =>
    cell_pairwiseDisjoint hp ω (Finset.mem_univ _) (Finset.mem_univ _) h)

lemma sum_all_shifts (hp : ValidCellParams L m l) (ω : PartSample d L m l)
    (U : Finset (Site d L)) :
    ∑ v : Site d L, (snapCells m l (shiftPartSample v ω) U).card =
      U.card * Fintype.card (Site d L) := by
  simp_rw [snap_card hp,corner_shift,cell_shiftPartSample,
    Finset.card_image_of_injective _ (add_left_injective _)]
  rw [Finset.sum_comm]
  have hc : ∑ J, (cell L m l ω J).card = Fintype.card (Site d L) := by
    rw [← Finset.card_biUnion (cell_pairwiseDisjoint hp ω),biUnion_cell hp,Finset.card_univ]
  rw [← hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  have he := Equiv.sum_comp (Equiv.addLeft (cellCorner L m l ω J))
    (fun x => if x ∈ U then (cell L m l ω J).card else 0)
  refine he.trans ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,smul_eq_mul]

/-- Stationarity of the partition suffices. No uniformity assumption
on the independent surface displacement is necessary. -/
theorem snap_mean_card (hp : ValidCellParams L m l) (O : Finset (Site d L)) (v : Site d L) :
    ∑ ω : PartSample d L m l, (snappedSurface m l O v ω).card =
      O.card * Fintype.card (PartSample d L m l) := by
  let U := shiftSet O v
  let C := fun ω : PartSample d L m l => (snapCells m l ω U).card
  have hv : U.card = O.card := Finset.card_image_of_injective _ (add_left_injective _)
  apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := Site d L))
  calc
    _ = ∑ z : Site d L, ∑ ω : PartSample d L m l, C (shiftPartSample z ω) := by
      simp_rw [Equiv.sum_comp _ C,Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rfl
    _ = _ := by
      rw [Finset.sum_comm]
      unfold C
      simp_rw [sum_all_shifts hp,hv,Finset.sum_const,Finset.card_univ,smul_eq_mul]
      ring

end Geometry
end WeakExchange
