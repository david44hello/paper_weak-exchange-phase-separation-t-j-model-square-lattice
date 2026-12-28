-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.HotCubesGeometry
public import WeakExchange.NearChargeMean
import Mathlib

/-! # Mean of a charge on cells meeting the five-width collar -/

@[expose] public section
noncomputable section
namespace WeakExchange.TruncatedPair
open HotCubes GluePrice HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators Classical

variable {d : Dim} {L q : ℕ} [NeZero L] {R w η : ℝ} {O I : Region d L}
  {π : Law (Region d L)} {z : Sites d L}

/-- Each active cell lies in Q⁺. Its origin is within 6w of the boundary
even if it is on the other side from its active site. -/
theorem active_subset (K : Cells d L R w) (hq : 0 < q) (hd : q ∣ L)
    (hz : z ∈ corners d L q) (hr : 0 < R) (hw : 0 < w) (h6 : 6*w*R ≤ q) :
    cubeActiveCells K q I z ⊆ K.inside (enlarged d L q z) ∩
      thicken d (6*w*R) (rim d I ∪ rim d Iᶜ) := by
  intro y hy
  obtain ⟨ho,x,hx,hxi,hxd⟩ := Finset.mem_filter.mp hy
  obtain ⟨hxk,hxz⟩ := Finset.mem_inter.mp hx
  have hk : (K.k:ℝ) ≤ w*R := K.size.2.trans (by nlinarith)
  have hK (a : Sites d L) (ha : a ∈ K.box y) : (torusMaxDist a x:ℝ) ≤ w*R :=
    (Nat.cast_le.mpr (torusMaxDist_le_of_mem_cube ha hxk)).trans hk
  have hd' : (distSet x I:ℝ) ≤ 5*w*R := (div_le_iff₀ hr).mp hxd
  have hn : I.Nonempty := by
    by_contra hh
    simp only [distSet,dite_eq_right hh] at hd'
    have hle : (q:ℝ) ≤ L := Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos L) hd)
    linarith [mul_pos hw hr]
  obtain ⟨u,hu,he⟩ := exists_mem_rim_eq_distSet hn hxi
  refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨ho,?_⟩,?_⟩
  · intro a ha
    exact Crude.thicken_cube_subset_enlarged hq hd hz (show w*R ≤ (q:ℝ) by
      linarith [mul_pos hw hr]) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hxz,hK a ha⟩)
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,Finset.mem_union_left _ hu,?_⟩
    have hyy : y ∈ K.box y := by simp [Cells.box,cube,K.pos]
    have ht := Whitney.torusMaxDist_triangle y x u
    rw [he] at ht
    have ht' : (torusMaxDist y u:ℝ) ≤ (torusMaxDist y x:ℝ) + (distSet x I:ℝ) := by
      exact_mod_cast ht
    linarith [hK y hyy]

def stripFactor (d : Dim) := 140 * NearSurface.distProbConst d

lemma stripFactor_pos (d : Dim) : 0 < stripFactor d :=
  mul_pos (by norm_num) (NearSurface.distProbConst_pos d)

/-- The weights are fixed before drawing I. No independence between the
different cells is required. -/
theorem active_mean (K : Cells d L R w) (hπ : SurfaceLaw d R w 10 q O π)
    (hq : 0 < q) (hd : q ∣ L) (hz : z ∈ corners d L q)
    (hR : 1 ≤ R) (hw : 1 ≤ w) (h28 : 28*w*R ≤ q)
    (f : Sites d L → ℝ) (hf : ∀ a, 0 ≤ f a) :
    π.mean (fun I => ∑ a ∈ cubeActiveCells K q I z, f a) ≤
      stripFactor d * w / ((q:ℝ)/R) * ∑ a ∈ K.inside (enlarged d L q z), f a := by
  have hr := zero_lt_one.trans_le hR
  have hwp := zero_lt_one.trans_le hw
  have hwr := one_le_mul_of_one_le_of_one_le hw hR
  have hs : 4*(⌊6*w*R⌋₊+1) ≤ q := by
    have hh := Nat.floor_le (by positivity : (0:ℝ) ≤ 6*w*R)
    have : (4:ℝ)*((⌊6*w*R⌋₊:ℝ)+1) ≤ q := by linarith
    exact_mod_cast this
  let Y := K.inside (enlarged d L q z)
  have ht := NearSurface.mean_sum_boundaryStrip_le hπ
    (by positivity : (0:ℝ) ≤ 6*w*R) hs Y f (fun a _ => hf a)
  refine le_trans (π.mean_le ?_) (ht.trans ?_)
  · intro I _
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (active_subset K hq hd hz hr hwp (by linarith)) (fun a _ _ => hf a)
  · refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg (fun a _ => hf a))
    rw [div_div_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg q)
    unfold stripFactor
    have h := mul_le_mul_of_nonneg_left (show 6*w*R+1 ≤ 7*w*R by linarith)
      (NearSurface.distProbConst_pos d).le
    linarith only [h]

end WeakExchange.TruncatedPair
