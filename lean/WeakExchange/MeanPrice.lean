-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.EmptyPrice
import Mathlib

/-! # Average surface charge for the compressed one-body states -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardFerro HubbardSurface

/-- A large physical charge can pay for the whole cube. On the other
cubes only the *mean* loss of occupation needs to be small. -/
theorem empty_price_mean (d : Dim) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
      ∀ {ι : Type} [Fintype ι] (π : Law ι) {L q : ℕ} [NeZero L] (D : Grid d L q)
      {R w : ℝ} (K : Cells d L R w) (W : Window) (p : ι → Pair d L)
      (b η C₂ : ℝ) (γ : Sites d L → ℝ) (t : ι → Sites d L → ℝ) (a : Sites d L),
      0 < R → 1 ≤ w → w ≤ 3 * ((q:ℝ)/R) → 0 ≤ b → 0 ≤ η → η ≤ b →
      a ∈ corners d L q →
      (∀ i, 0 < π.weight i → ∀ x ∈ neighborhood d q 1 a,
        0 ≤ t i x ∧ 1-b-t i x ≤ (p i).cubeOcc D R x) →
      (∀ x ∈ neighborhood d q 1 a, 0 ≤ γ x ∧ (γ x < ((q:ℝ)/R)^d.toNat →
        π.mean (fun i => t i x) ≤ b)) →
      let g := K.pairedCharge W π p η C₂ q γ
      π.mean (fun i => K.emptyVolume η (p i) (enlarged d L q a)) ≤
        B * b * ((q:ℝ)/R)^d.toNat + C * ∑ x ∈ neighborhood d q 1 a, g x := by
  obtain ⟨B,C,hB,hC,hl⟩ := empty_price_label d
  refine ⟨B*(1+3^d.toNat),max C (3^d.toNat),by positivity,hC.trans_le (le_max_left _ _),?_⟩
  intro ι _ π L q _ D R w K W p b η C₂ γ t a hR hw hw' hb hη hη' ha ho hγ g
  let S := neighborhood d q 1 a
  let H := ((q:ℝ)/R)^d.toNat
  let Kt := fun (i : ι) x => min (K.charge W η C₂ q (p i) x) H
  let U := fun i => K.emptyVolume η (p i) (enlarged d L q a)
  have hH : 0 ≤ H := by unfold H; positivity
  have hg (x) (hx : x ∈ S) : 0 ≤ g x :=
    (K.paired_bounds hR W π p η C₂ q γ x (hγ x hx).1).1
  have hsum : 0 ≤ ∑ x ∈ S, g x := Finset.sum_nonneg hg
  have hmax : π.mean U ≤ 3^d.toNat * H :=
    π.mean_const_le fun i _ => K.rawEmpty_three hR D η (p i) (p i).Ω ha
  by_cases hsmall : ∀ x ∈ S, γ x < H
  · have ht : (∑ x ∈ S, π.mean (fun i => t i x)) ≤ 3^d.toNat * b := by
      refine (Finset.sum_le_sum (fun x hx => (hγ x hx).2 (hsmall x hx))).trans ?_
      rw [Finset.sum_const,nsmul_eq_mul]
      have hN : S.card ≤ 3^d.toNat := by simpa using neighborhood_card (q := q) (r := 1) a
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hb
    have hc : (∑ x ∈ S, π.mean (fun i => Kt i x)) ≤ ∑ x ∈ S, g x :=
      Finset.sum_le_sum fun x hx =>
        le_add_of_nonneg_left (le_min (hγ x hx).1 hH)
    have he : π.mean U ≤ π.mean (fun i =>
        B * (b + ∑ x ∈ S, t i x) * H + C * ∑ x ∈ S, Kt i x) := by
      exact π.mean_le fun i hi => hl D K W (p i) b η C₂ (t i) a hR hw hw' hb hη hη' ha (ho i hi)
    simp_rw [mul_right_comm B _ H] at he
    rw [π.mean_add, π.mean_scale, π.mean_add, π.mean_const, π.mean_sum, π.mean_scale, π.mean_sum] at he
    refine he.trans (add_le_add ?_ ?_)
    · refine (mul_le_mul_of_nonneg_left (add_le_add_right ht b) (by positivity : 0 ≤ B*H)).trans ?_
      change _ ≤ B * (1 + 3^d.toNat) * b * H
      exact le_of_eq (by ring)
    · exact (mul_le_mul_of_nonneg_left hc hC.le).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hsum)
  · push Not at hsmall
    obtain ⟨x,hx,hx'⟩ := hsmall
    have hxg : H ≤ g x := by
      unfold g Cells.pairedCharge
      rw [min_eq_right hx']
      exact le_add_of_nonneg_right (π.mean_nonneg fun i =>
        le_min (K.charge_nonneg _ _ _ _ _ _) hH)
    have hh : H ≤ ∑ x ∈ S, g x := hxg.trans (Finset.single_le_sum hg hx)
    exact hmax.trans ((mul_le_mul (le_max_right _ _) hh hH
      (hC.le.trans (le_max_left _ _))).trans (le_add_of_nonneg_left (by positivity)))

/-- A neighbor of a surface cube belongs to the enlarged charging set.
When the cost is summed over surface cubes each neighbor occurs at most 3^d times. -/
def neighborCover (d : Dim) {L : ℕ} (q : ℕ) (S : Finset (Sites d L)) :=
  S.biUnion (neighborhood d q 1)

lemma neighborhood_reverse {d : Dim} {L q : ℕ} {x y : Sites d L}
    (hy : y ∈ neighborhood d q 1 x) : x ∈ neighborhood d q 1 y := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  refine Finset.mem_image.mpr ⟨fun i => -v i,Fintype.mem_piFinset.mpr fun i => ?_,?_⟩
  · have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hv i)
    rw [Finset.mem_Icc]
    omega
  · funext i
    simp [stepBy]

theorem sum_neighbors_le {d : Dim} {L q : ℕ} (S : Finset (Sites d L))
    (g : Sites d L → ℝ) (hg : ∀ z, 0 ≤ g z) :
    ∑ x ∈ S, ∑ y ∈ neighborhood d q 1 x, g y ≤
      3^d.toNat * ∑ y ∈ neighborCover d q S, g y := by
  classical
  let T := neighborCover d q S
  calc
    _ = ∑ x ∈ S, ∑ y ∈ T, if y ∈ neighborhood d q 1 x then g y else 0 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.sum_filter]
      have h : T.filter (fun y => y ∈ neighborhood d q 1 x) = neighborhood d q 1 x :=
        Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr
          (Finset.subset_biUnion_of_mem (neighborhood d q 1) hx))
      rw [h]
    _ ≤ _ := by
      rw [Finset.sum_comm,Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (hg y)
      have hn : (S.filter fun x => y ∈ neighborhood d q 1 x).card ≤ 3^d.toNat :=
        (Finset.card_le_card (fun x hx => neighborhood_reverse (Finset.mem_filter.mp hx).2)).trans
          (by simpa using neighborhood_card (q := q) (r := 1) y)
      exact_mod_cast hn

end WeakExchange
