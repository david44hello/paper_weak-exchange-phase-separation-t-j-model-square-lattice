-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointMarginalCost
import Mathlib

/-! # Localizing the one-sided price to the active boxes -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

open MeasureTheory Whitney Reading
local instance instDecidableEqSitesJLocal {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

open GluePrice

def outerBand (R w : ℝ) (W : Region d L) :=
  Wᶜ.filter fun x => rescaledDist R W x ≤ 5*w

def slice (W : Region d L) (K : Cells d L R w) (z : Sites d L) :=
  K.box z ∩ outerBand R w W

lemma active_slice (W : Region d L) (K : Cells d L R w) (z : Sites d L) (hz : z ∈ K.origins) :
    z ∈ activeBoxes K W ↔ (slice W K z).Nonempty := by
  simp only [activeBoxes,Finset.mem_filter,hz,true_and,Finset.Nonempty,slice,
    Finset.mem_inter,outerBand,Finset.mem_compl]

lemma active_sum (W : Region d L) (K : Cells d L R w) (Y : Region d L)
    (hY : Y ⊆ outerBand R w W) (f : Sites d L → ℝ) :
    (∑ x ∈ Y, f x) = ∑ z ∈ activeBoxes K W, ∑ x ∈ K.box z ∩ Y, f x := by
  have hd : (activeBoxes K W : Set (Sites d L)).PairwiseDisjoint (fun z => K.box z ∩ Y) :=
    fun _ ha _ hb hn => ((cells_box_pairwiseDisjoint K)
      (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hn).mono
        Finset.inter_subset_left Finset.inter_subset_left
  rw [← Finset.sum_biUnion hd]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext x
  constructor
  · intro hx
    have hu : x ∈ K.origins.biUnion K.box := by rw [cells_origins_biUnion_box]; simp
    obtain ⟨z,hz,hxz⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨z,(active_slice W K z hz).mpr
      ⟨x,Finset.mem_inter.mpr ⟨hxz,hY hx⟩⟩,Finset.mem_inter.mpr ⟨hxz,hx⟩⟩
  · intro hx
    obtain ⟨_,_,h⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_inter.mp h).2

lemma deep_subset (hi : W.Nonempty) (R w ζ : ℝ) :
    deepSites R w ζ W ⊆ outerBand R w W := by
  intro x hx
  obtain ⟨he,_,hh⟩ := Finset.mem_filter.mp hx
  rw [depth_eq hi] at hh
  exact Finset.mem_filter.mpr ⟨he,hh⟩

lemma deep_away {ζ : ℝ} (hi : W.Nonempty) (hR : 0 < R) :
    deepSites R w ζ W ⊆ away d (4*ζ*R) (Wᶜ)ᶜ := by
  intro x hx
  have h := (Finset.mem_filter.mp hx).2.1
  rw [depth_eq hi] at h
  exact away_of_depth hR h

lemma sideBond_support (hR : 1 ≤ R) (hw : 2 ≤ w) {u : Spinor} (hu : sq2 u = 1)
    (N : Region d L) {n : Sites d L → Fin 3 → ℝ} (hn : ∀ z, vecNormSq (n z) = 1)
    (a : Fin d.toNat) (x : Sites d L) (hx : x ∉ outerBand R w W) :
    sideBond R w u W N n x (x + Pi.single a 1) = 0 := by
  have hr : 0 < R := by linarith
  have hw' : 0 < w := by linarith
  let y := x + Pi.single a 1
  have he : (torusMaxDist x y:ℝ)/R ≤ 1 :=
    (div_le_one hr).mpr (le_trans (by exact_mod_cast torusMaxDist_add_single_le_one x a) hR)
  obtain ⟨h₁,h₂⟩ := abs_le.mp ((abs_rescaledDist_sub_le hr W x y).trans he)
  by_cases hxW : x ∈ W
  · have h₀ := rescaledDist_eq_zero_of_mem R hxW
    have hx0 := seaWeightOne_of_le_w hw' (blochVec u) N n (show rescaledDist R W x ≤ w by linarith)
    have hy0 := seaWeightOne_of_le_w hw' (blochVec u) N n (show rescaledDist R W y ≤ w by linarith)
    change sideBond R w u W N n x y = 0
    simp [sideBond,seaBondTerm,hx0,hy0]
  · have hx' : ¬ rescaledDist R W x ≤ 5*w :=
      fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hxW,h⟩)
    exact Far.side_zero (show Far R w W x by unfold Far; linarith)
      (show Far R w W y by unfold Far; linarith) hw' hu hn N


def boxSpatial (K : Cells d L R w) (μ b : ℝ) (u : Spinor) (W N : Region d L)
    (P : Finset (Region d L)) (n : Sites d L → Fin 3 → ℝ) (z : Sites d L) : ℝ :=
  (exchangeDensity d.toNat * (∑ x ∈ slice W K z, (1 - (seaWeightOne R w (blochVec u) W N n x)^2)) -
    b * (K.box z ∩ freeBand R w W N P).card) / R^d.toNat +
  seaCap d μ * (∑ a : Fin d.toNat, ∑ x ∈ slice W K z, sideBond R w u W N n x (x + Pi.single a 1)) /
    R^d.toNat

lemma spatial_active (hR : 1 ≤ R) (hw : 2 ≤ w) {u : Spinor} (hu : sq2 u = 1)
    (hi : W.Nonempty) (N : Region d L) (P : Finset (Region d L))
    {n : Sites d L → Fin 3 → ℝ} (hn : ∀ z, vecNormSq (n z) = 1)
    (K : Cells d L R w) (μ b : ℝ) :
    spatialTerm R w μ b u W N P n = ∑ z ∈ activeBoxes K W, boxSpatial K μ b u W N P n z := by
  have hsub : freeBand R w W N P ⊆ outerBand R w W := by
    intro x hx
    obtain ⟨h₁,_,_,h₂⟩ := freeBand_mem hi hx
    rw [depth_eq hi] at h₂
    exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr h₁,by linarith⟩
  have hcard : ((freeBand R w W N P).card:ℝ) =
      ∑ z ∈ activeBoxes K W, ((K.box z ∩ freeBand R w W N P).card:ℝ) := by
    simpa using active_sum W K _ hsub (fun _ => (1:ℝ))
  have he : missing W (seaWeightOne R w (blochVec u) W N n) =
      ∑ z ∈ activeBoxes K W, ∑ x ∈ slice W K z, (1-(seaWeightOne R w (blochVec u) W N n x)^2) := by
    unfold missing slice
    rw [← active_sum W K _ (Finset.Subset.refl _)]
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro x hx he
    have h : ¬rescaledDist R W x ≤ 5*w := fun ha => he (Finset.mem_filter.mpr ⟨hx,ha⟩)
    rw [seaWeightOne_of_four_w_add_one_le _ _ _ (by linarith)]
    norm_num
  have ha (a : Fin d.toNat) : (∑ x, sideBond R w u W N n x (x + Pi.single a 1)) =
      ∑ z ∈ activeBoxes K W, ∑ x ∈ slice W K z, sideBond R w u W N n x (x + Pi.single a 1) := by
    unfold slice
    rw [← active_sum W K _ (Finset.Subset.refl _)]
    exact (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => sideBond_support hR hw hu N hn a x hx).symm
  unfold spatialTerm boxSpatial
  simp only [he,hcard,ha]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d.toNat)))]
  simp only [Finset.mul_sum,Finset.sum_div,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]


end WeakExchange.JointState
