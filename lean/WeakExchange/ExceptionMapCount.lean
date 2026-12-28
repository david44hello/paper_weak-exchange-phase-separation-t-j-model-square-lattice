-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ExceptionMapGeometry
import Mathlib

/-! # Counting full cells next to the one-body non-full region -/

@[expose] public section
noncomputable section
namespace WeakExchange.ExceptionMap
open HubbardCoexistence HubbardFerro HubbardSurface HotCubes GluePrice TruncatedPair
open scoped BigOperators Classical

variable {d : Dim} {L q : ℕ} [NeZero L] {R w η : ℝ}
  {I O H : Region d L} {p : Pair d L} {a b z t : Sites d L}

/-- Full cells with a neighboring non-full box, possibly forced by a hot cube. -/
def fullTouching (K : Cells d L R w) (η : ℝ) (q : ℕ) (I H : Region d L)
    (p : Pair d L) :=
  (activeCells K I).filter fun a =>
    p.full R η (K.large a) ∧ Touches K (collarRegion K η q I H p) a

/-- Only these full cells require a bad-cell charge. -/
def farTouching (K : Cells d L R w) (η : ℝ) (q : ℕ) (I H : Region d L)
    (p : Pair d L) :=
  fullTouching K η q I H p \ nearHotCells K q I H

def badInCube (K : Cells d L R w) (η : ℝ) (q : ℕ) (I : Region d L)
    (p : Pair d L) (z : Sites d L) :=
  (cubeActiveCells K q I z).filter fun b => p.bad R η (K.large b)

def coldBad (K : Cells d L R w) (η : ℝ) (q : ℕ) (O I H : Region d L)
    (p : Pair d L) :=
  (surfaceCubes d q O \ H).biUnion (badInCube K η q I p)

/-- A full cell touching the modified region off the hot layer has a
truly bad, active neighbor. In particular that neighbor is not forced. -/
theorem bad_of_far_touching (K : Cells d L R w) (hR : 1 ≤ R) (hw : 24 ≤ w)
    (hL : 40*w*R ≤ (L : ℝ)) (hη : 2*η < 1)
    (ha : a ∈ farTouching K η q I H p) :
    ∃ b ∈ activeCells K I, p.bad R η (K.large b) ∧ Adjacent K a b ∧
      b ∉ hotForcedCells K q I H := by
  obtain ⟨ha',hfar⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hact,hf,x,hx⟩ := Finset.mem_filter.mp ha'
  obtain ⟨hxa,hxn⟩ := Finset.mem_inter.mp hx
  obtain ⟨y,hy,hxy⟩ := (Finset.mem_filter.mp hxn).2
  have hn (b : Sites d L) (hyb : y ∈ K.box b) : b ∉ hotForcedCells K q I H :=
    fun hb => hfar (nearHot_of_adjacent_forced K hR hw hact hb ⟨x,hxa,y,hyb,hxy⟩)
  rcases Finset.mem_union.mp hy with h | h
  · obtain ⟨b,hb,hyb⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hb',hnf⟩ := Finset.mem_filter.mp hb
    have hab : Adjacent K a b := ⟨x,hxa,y,hyb,hxy⟩
    exact ⟨b,hb',⟨hnf,not_empty_of_adjacent_full K hR (by linarith) hL hη hf hab⟩,
      hab,hn b hyb⟩
  · obtain ⟨b,hb,hyb⟩ := Finset.mem_biUnion.mp h
    exact (hn b hyb hb).elim

/-- The charging cube for the bad neighbor is selected by its own active
site. If it were hot the original full cell would already be in the hot layer. -/
theorem exists_cold_bad (K : Cells d L R w) (hR : 1 ≤ R) (hw : 24 ≤ w)
    (hsize : 40*w*R ≤ q) (hd : q ∣ L) (hη : 2*η < 1)
    (hi : I.Nonempty) (hloc : Localized R w q O I)
    (ha : a ∈ farTouching K η q I H p) :
    ∃ t ∈ surfaceCubes d q O \ H, ∃ b ∈ cubeActiveCells K q I t,
      p.bad R η (K.large b) ∧ Adjacent K a b := by
  have hL := hsize.trans (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos L) hd))
  obtain ⟨b,hb,hbad,hab,hn⟩ := bad_of_far_touching K hR hw hL hη ha
  have hq := Nat.pos_of_dvd_of_pos hd (NeZero.pos L)
  obtain ⟨t,ht,hbt⟩ := exists_surface_cube K (by linarith) hq hi hloc hb
  exact ⟨t,Finset.mem_sdiff.mpr ⟨ht,fun hh => hn (forced_of_hot_cube K
    (by nlinarith) hbt hh)⟩,b,hbt,hbad,hab⟩

/-- Pointwise alternative, with both grid scales explicit. The bad charge
is available in the original active set on a cold cube in the first ring. -/
theorem nearHot_or_bad_neighbor (K : Cells d L R w) (hR : 1 ≤ R) (hw : 24 ≤ w)
    (hsize : 40*w*R ≤ q) (hd : q ∣ L) (hη : 2*η < 1)
    (hi : I.Nonempty) (hloc : Localized R w q O I)
    (hz : z ∈ corners d L q) (ha : a ∈ cubeActiveCells K q I z)
    (hf : p.full R η (K.large a)) (hn : Touches K (collarRegion K η q I H p) a) :
    a ∈ nearHotCells K q I H ∨
      ∃ t ∈ surfaceCubes d q O \ H, t ∈ neighborhood d q 1 z ∧
        ∃ b ∈ cubeActiveCells K q I t, p.bad R η (K.large b) ∧ Adjacent K a b ∧
          a ∈ (neighborhood d K.k 1 b).erase b := by
  by_cases hh : a ∈ nearHotCells K q I H
  · exact Or.inl hh
  right
  have hfar : a ∈ farTouching K η q I H p := Finset.mem_sdiff.mpr
    ⟨Finset.mem_filter.mpr ⟨cubeActiveCells_subset_activeCells K q I z ha,hf,hn⟩,hh⟩
  obtain ⟨t,ht,b,hb,hbad,hab⟩ := exists_cold_bad K hR hw hsize hd hη hi hloc hfar
  have ht' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).1
  refine ⟨t,ht,cube_neighbor_of_adjacent K hR hw (by nlinarith) hd hz ht' ha hb hab,
    b,hb,hbad,hab,Finset.mem_erase.mpr ⟨?_,mem_neighborhood_of_adjacent K hR hw
      (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab⟩⟩
  rintro rfl
  exact hbad.1 hf

/-- Each bad cell has at most 3^d - 1 possible full neighbors. -/
theorem farTouching_subset (K : Cells d L R w) (hR : 1 ≤ R) (hw : 24 ≤ w)
    (hsize : 40*w*R ≤ q) (hd : q ∣ L) (hη : 2*η < 1)
    (hi : I.Nonempty) (hloc : Localized R w q O I) (H : Region d L) (p : Pair d L) :
    farTouching K η q I H p ⊆
      (coldBad K η q O I H p).biUnion fun b => (neighborhood d K.k 1 b).erase b := by
  intro a ha
  obtain ⟨t,ht,b,hb,hbad,hab⟩ := exists_cold_bad K hR hw hsize hd hη hi hloc ha
  obtain ⟨ha',hf,_⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1
  refine Finset.mem_biUnion.mpr ⟨b,Finset.mem_biUnion.mpr
    ⟨t,ht,Finset.mem_filter.mpr ⟨hb,hbad⟩⟩,Finset.mem_erase.mpr
    ⟨?_,mem_neighborhood_of_adjacent K hR hw (Finset.mem_filter.mp ha').1
      (Finset.mem_filter.mp hb).1 hab⟩⟩
  rintro rfl
  exact hbad.1 hf

theorem card_farTouching (K : Cells d L R w) (hR : 1 ≤ R) (hw : 24 ≤ w)
    (hsize : 40*w*R ≤ q) (hd : q ∣ L) (hη : 2*η < 1)
    (hi : I.Nonempty) (hloc : Localized R w q O I) (H : Region d L) (p : Pair d L) :
    (farTouching K η q I H p).card ≤
      (3^d.toNat - 1) * (coldBad K η q O I H p).card := by
  refine (Finset.card_le_card (farTouching_subset K hR hw hsize hd hη hi hloc H p)).trans
    (Finset.card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _ ∈ coldBad K η q O I H p, (3^d.toNat - 1) := by
      refine Finset.sum_le_sum fun b _ => ?_
      rw [Finset.card_erase_of_mem (Absorb.mem_neighborhood_self K.k 1 b)]
      exact Nat.sub_le_sub_right (neighborhood_card (d := d) (q := K.k) (r := 1) b) 1
    _ = _ := by rw [Finset.sum_const,smul_eq_mul,mul_comm]

lemma card_badInCube_le (K : Cells d L R w) (η : ℝ) (q : ℕ) (I : Region d L)
    (p : Pair d L) (z : Sites d L) :
    ((badInCube K η q I p z).card : ℝ) ≤ badCost K η q p I z := by
  unfold badInCube badCost
  rw [← Finset.sum_boole]
  refine Finset.sum_le_sum fun b _ => ?_
  split
  · exact le_add_of_nonneg_right (NearSurface.localTrace_nonneg p _)
  · exact le_rfl

theorem card_coldBad_le (K : Cells d L R w) (η : ℝ) (q : ℕ) (O I H : Region d L)
    (p : Pair d L) : ((coldBad K η q O I H p).card : ℝ) ≤
      ∑ t ∈ surfaceCubes d q O \ H, badCost K η q p I t := by
  refine (Nat.cast_le.mpr (Finset.card_biUnion_le (s := surfaceCubes d q O \ H)
    (t := badInCube K η q I p))).trans ?_
  rw [Nat.cast_sum]
  exact Finset.sum_le_sum fun t _ => card_badInCube_le K η q I p t

/-- Off the hot layer only cold cubes appear. In dimension three the
multiplicity is 26, independent of the width and of the lattice scale. -/
theorem card_farTouching_le_badCost (K : Cells d L R w) (hR : 1 ≤ R) (hw : 24 ≤ w)
    (hsize : 40*w*R ≤ q) (hd : q ∣ L) (hη : 2*η < 1)
    (hi : I.Nonempty) (hloc : Localized R w q O I) (H : Region d L) (p : Pair d L) :
    ((farTouching K η q I H p).card : ℝ) ≤
      ((3:ℝ)^d.toNat - 1) * ∑ t ∈ surfaceCubes d q O \ H, badCost K η q p I t := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (card_farTouching K hR hw hsize hd hη hi hloc H p)
  rw [Nat.cast_mul,Nat.cast_sub (one_le_pow₀ (by decide : (1:ℕ) ≤ 3)),Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (card_coldBad_le K η q O I H p)
    (sub_nonneg.mpr (one_le_pow₀ (by norm_num))))

/-- The complete finite count, with arbitrary hot family. -/
theorem card_fullTouching_le (K : Cells d L R w) (hR : 2 ≤ R) (hw : 24 ≤ w)
    (hsize : 40*w*R ≤ q) (hd : q ∣ L) (h2q : 2*q < L) (hη : 2*η < 1)
    (hi : I.Nonempty) (hloc : Localized R w q O I)
    (hplanes : ∀ z : Sites d L, ∀ j, ((planes d I (cube q z) j).card : ℝ) ≤ 10)
    (H : Region d L) (p : Pair d L) :
    ((fullTouching K η q I H p).card : ℝ) ≤
      nearHotCellsConst d * 10 * (((q:ℝ)/R)/w)^(d.toNat-1) * H.card +
      ((3:ℝ)^d.toNat - 1) * ∑ t ∈ surfaceCubes d q O \ H, badCost K η q p I t := by
  have hq := Nat.pos_of_dvd_of_pos hd (NeZero.pos L)
  have hhot := card_nearHotCells_le hq (by omega) h2q hR (by linarith : 1 ≤ w)
    (by nlinarith) K hplanes H
  have hfar := card_farTouching_le_badCost K (by linarith) hw hsize hd hη hi hloc H p
  refine le_trans ?_ (add_le_add hhot hfar)
  have hsub : fullTouching K η q I H p ⊆ nearHotCells K q I H ∪ farTouching K η q I H p := by
    intro a ha
    by_cases hh : a ∈ nearHotCells K q I H
    · exact Finset.mem_union_left _ hh
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha,hh⟩)
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Weighted version. A width to the power d-1 on the hot layer cancels
the denominator in its cell count. Only the far coefficient can depend
on the width and fullness tolerance without affecting the hot area term. -/
theorem sum_fullTouching_le (K : Cells d L R w) (hR : 2 ≤ R) (hw : 24 ≤ w)
    (hsize : 40*w*R ≤ q) (hd : q ∣ L) (h2q : 2*q < L) (hη : 2*η < 1)
    (hi : I.Nonempty) (hloc : Localized R w q O I)
    (hplanes : ∀ z : Sites d L, ∀ j, ((planes d I (cube q z) j).card : ℝ) ≤ 10)
    (H : Region d L) (p : Pair d L) {c B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B) :
    (∑ a ∈ fullTouching K η q I H p,
      if a ∈ nearHotCells K q I H then c*w^(d.toNat-1) else B) ≤
      c * (nearHotCellsConst d * 10) * ((q:ℝ)/R)^(d.toNat-1) * H.card +
      B * ((3:ℝ)^d.toNat-1) * ∑ t ∈ surfaceCubes d q O \ H, badCost K η q p I t := by
  let X := fullTouching K η q I H p
  let Y := nearHotCells K q I H
  have hq := Nat.pos_of_dvd_of_pos hd (NeZero.pos L)
  have hhot := card_nearHotCells_le hq (by omega) h2q hR (by linarith : 1 ≤ w)
    (by nlinarith) K hplanes H
  have hfar := card_farTouching_le_badCost K (by linarith) hw hsize hd hη hi hloc H p
  have hwp : 0 < w := by linarith
  have heq : (∑ a ∈ X, if a ∈ Y then c*w^(d.toNat-1) else B) =
      c*w^(d.toNat-1) * (X ∩ Y).card + B * ((X \ Y).card : ℝ) := by
    rw [← Finset.sum_inter_add_sum_sdiff X Y]
    calc
      _ = (∑ _ ∈ X ∩ Y, c*w^(d.toNat-1)) + ∑ _ ∈ X \ Y, B :=
        congrArg₂ (· + ·) (Finset.sum_congr rfl fun a ha => ite_eq_left (Finset.mem_inter.mp ha).2)
          (Finset.sum_congr rfl fun a ha => ite_eq_right (Finset.mem_sdiff.mp ha).2)
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,mul_comm]
  rw [heq]
  apply add_le_add
  · have hxy : ((X ∩ Y).card : ℝ) ≤ Y.card :=
      Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
    refine (mul_le_mul_of_nonneg_left (hxy.trans hhot)
      (by positivity : 0 ≤ c*w^(d.toNat-1))).trans ?_
    have he : (((q:ℝ)/R)/w)^(d.toNat-1) * w^(d.toNat-1) = ((q:ℝ)/R)^(d.toNat-1) := by
      rw [← mul_pow,div_mul_cancel₀ _ hwp.ne']
    rw [← he]
    exact le_of_eq (by ring)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hfar hB

end WeakExchange.ExceptionMap
