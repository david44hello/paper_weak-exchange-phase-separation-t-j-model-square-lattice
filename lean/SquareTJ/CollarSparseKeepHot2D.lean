-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CollarFarStrip2D
import Mathlib

/-! # Vanishing retained price in cells meeting hot cubes -/

@[expose] public section
noncomputable section
namespace SquareTJ.Collar2D.SparseKeepHot
open WeakExchange WeakExchange.TruncatedPair WeakExchange.HotCubes

open HubbardCoexistence HubbardFerro HubbardSurface GluePrice HotCubes TruncatedPair
open JointState (activeBoxes)

variable {d : Dim} {L q kc : ℕ} [NeZero L] {R w μ η ς ζ : ℝ}
  {I H N : Region d L} {x y z : Sites d L}

/-- Aligned cells refine the disjoint `q`-cube grid on the torus. -/
theorem box_subset_cube_of_meets (K : Cells d L R w)
    (hk : K.k ∣ q) (hoff : K.offset = 0) (hq : q ∣ L)
    (hz : z ∈ K.origins) {a : Sites d L} (ha : a ∈ corners d L q)
    (hmeet : (K.box z ∩ cube q a).Nonempty) :
    K.box z ⊆ cube q a := by
  have hzc : z ∈ corners d L K.k := by simpa [Cells.origins, hoff] using hz
  have hsub : K.box z ⊆ cube q (Whitney.cornerOf q z) :=
    Whitney.cube_sub_cube_cornerOf K.pos hk hq hzc
  obtain ⟨v, hv⟩ := hmeet
  obtain ⟨hvz, hva⟩ := Finset.mem_inter.mp hv
  have he : a = Whitney.cornerOf q z :=
    (Whitney.eq_cornerOf_of_mem_cube hq ha hva).trans
      (Whitney.eq_cornerOf_of_mem_cube hq (Whitney.cornerOf_mem_corners z) (hsub hvz)).symm
  rw [he]
  exact hsub

/-- One hot intersection suffices, independently of the ratio of the cell
diameter to the width of the boundary cutoff. -/
theorem box_subset_hotRegion (K : Cells d L R w)
    (hk : K.k ∣ q) (hoff : K.offset = 0) (hq : q ∣ L)
    (hz : z ∈ K.origins) (hH : H ⊆ corners d L q)
    (hmeet : (K.box z ∩ hotRegion q H).Nonempty) :
    K.box z ⊆ hotRegion q H := by
  obtain ⟨v, hv⟩ := hmeet
  obtain ⟨hvz, hvH⟩ := Finset.mem_inter.mp hv
  obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.mp hvH
  have hsub := box_subset_cube_of_meets K hk hoff hq hz (hH ha)
    ⟨v, Finset.mem_inter.mpr ⟨hvz, hva⟩⟩
  exact fun _ hu => Finset.mem_biUnion.mpr ⟨a, ha, hsub hu⟩

/-- Forcing an active cell into the modified non-full region does not
require alignment. -/
theorem box_subset_hotNonFullRegion (K : Cells d L R w) (N₀ : Region d L)
    (hz : z ∈ activeBoxes K I) (hmeet : (K.box z ∩ hotRegion q H).Nonempty) :
    K.box z ⊆ hotNonFullRegion K q I N₀ H := by
  obtain ⟨v, hv⟩ := hmeet
  obtain ⟨hvz, hvH⟩ := Finset.mem_inter.mp hv
  have ht : v ∈ thicken d (10 * w * R) (hotRegion q H) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hvH, ?_⟩
    rw [Whitney.torusMaxDist_self, Nat.cast_zero]
    linarith only [K.size.2, Nat.cast_nonneg (α := ℝ) K.k]
  have hf : z ∈ hotForcedCells K q I H :=
    Finset.mem_filter.mpr ⟨hz, v, Finset.mem_inter.mpr ⟨hvz, ht⟩⟩
  exact fun _ hu => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, hf, hu⟩)

/-- From a hot exterior site, a step of length at most one reaching depth at
most two in scaled units brings the endpoint within `3 R` of a removed
exterior rim site. This includes an endpoint that steps into the interior. -/
theorem cutoff_zero_of_hot_step (hi : I.Nonempty) (hR : 1 ≤ R)
    (hx : x ∈ Iᶜ) (hh : x ∈ hotRegion q H) (hxy : torusMaxDist x y ≤ 1)
    (hu : rescaledDist R I y ≤ 2) :
    interiorCutoff R (hotBoundary d R q Iᶜ H) y = 0 := by
  have hr := zero_lt_one.trans_le hR
  have hyx : (torusMaxDist y x : ℝ) ≤ 1 := by
    rw [Whitney.torusMaxDist_comm]
    exact Nat.cast_le_one.mpr hxy
  have hwit : ∃ t ∈ rim d Iᶜ, (torusMaxDist y t : ℝ) ≤ 3 * R := by
    by_cases hy : y ∈ I
    · obtain ⟨t, ht, hyt⟩ := exists_mem_rim_le Iᶜ (fun h => Finset.mem_compl.mp h hy) hx
      exact ⟨t, ht, (Nat.cast_le.mpr hyt).trans (by linarith only [hyx, hR])⟩
    · obtain ⟨v, hv, hyv⟩ := exists_mem_distSet_eq y hi
      obtain ⟨t, ht, hyt⟩ := HotNearQ.exists_mem_rim_compl_le_add_one I hy hv
      rw [hyv] at hyt
      exact ⟨t, ht, by linarith only [hyt, (div_le_iff₀ hr).mp hu, hR]⟩
  obtain ⟨t, ht, hyt⟩ := hwit
  have htx : (torusMaxDist t x : ℝ) ≤ 10 * R := by
    have htxy : (torusMaxDist t x : ℝ) ≤
        (torusMaxDist t y : ℝ) + (torusMaxDist y x : ℝ) := by
      exact_mod_cast GluePrice.torusMaxDist_triangle t y x
    rw [Whitney.torusMaxDist_comm t y] at htxy
    linarith only [htxy, hyx, hyt, hR]
  have htS : t ∈ hotBoundary d R q Iᶜ H :=
    Finset.mem_inter.mpr ⟨ht, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hh, htx⟩⟩
  exact interiorCutoff_eq_zero_of_dist_le_three hr ⟨t, htS⟩
    ((Nat.cast_le.mpr (Whitney.torusDist_le_of_mem htS)).trans hyt)

/-- At a deeper endpoint the nearby forced site makes the retention
weight zero. Thus every entry vanishes across the full one-step enlargement. -/
theorem retained_zero_of_hot_step (hi : I.Nonempty) (hR : 1 ≤ R)
    (hx : x ∈ Iᶜ) (hn : x ∈ N) (hh : x ∈ hotRegion q H) (hxy : torusMaxDist x y ≤ 1)
    (w ς : ℝ) (kc : ℕ) (p : Pair d L) (i : Fin 2) (k : Orb d L) :
    retained R w ς kc I N (hotBoundary d R q Iᶜ H) p (y,i) k = 0 := by
  rw [retained, kernel, HotNearQ.retainedFactor_whitney_apply isRadialCutoff_smooth]
  by_cases hu : rescaledDist R I y ≤ 2
  · simp [cutoff_zero_of_hot_step hi hR hx hh hxy hu]
  have hy : y ∉ I := fun h => hu ((rescaledDist_eq_zero_of_mem R h).le.trans zero_le_two)
  have hd : (torusMaxDist y x : ℝ) ≤ R := by
    rw [Whitney.torusMaxDist_comm]
    exact (Nat.cast_le_one.mpr hxy).trans hR
  have hφ : collarPhi R w I N y = 0 := by
    have he : y ∈ Iᶜ := Finset.mem_compl.mpr hy
    simp only [collarPhi, ite_eq_left he, intDist_eq hi, g_eq]
    exact keepWeight_eq_zero_of_near_𝔑 (zero_lt_one.trans_le hR) hn hd (le_of_not_ge hu)
  simp [hy, hφ]

/-- Both terms of the far price vanish separately, without any sign
condition on the chemical potential. -/
theorem retained_energy_zero_of_hot (hi : I.Nonempty) (hR : 1 ≤ R)
    {Y : Region d L} (hY : Y ⊆ Iᶜ) (hn : Y ⊆ N) (hh : Y ⊆ hotRegion q H)
    (w ς : ℝ) (kc : ℕ) (p : Pair d L) :
    let F := retained R w ς kc I N (hotBoundary d R q Iᶜ H) p
    smoothedGradEnergy d R Y F = 0 ∧ smoothedMass d Y F = 0 := by
  intro F
  have hstep (u : Sites d L) (hu : u ∈ Y) (v : Sites d L)
      (huv : torusMaxDist u v ≤ 1) (i : Fin 2) (k : Orb d L) : F (v,i) k = 0 :=
    retained_zero_of_hot_step hi hR (hY hu) (hn hu) (hh hu) huv w ς kc p i k
  have hself (u : Sites d L) (hu : u ∈ Y) :=
    hstep u hu u (by simp [Whitney.torusMaxDist_self])
  constructor
  · unfold smoothedGradEnergy
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun u hu =>
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_)
    rw [hstep u hu _ (torusMaxDist_add_single_le_one u a), hself u hu, sub_self, norm_zero]
    norm_num
  · unfold smoothedMass
    refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun i _ =>
      Finset.sum_eq_zero fun k _ => ?_
    rw [hself u hu, norm_zero]
    norm_num

section Planar

variable {J B T : Region .d2 L} {a : Sites .d2 L}

/-- Price cancellation from the two box inclusions alone. -/
theorem farPrice_eq_zero_of_box_subset (hi : J.Nonempty) (hR : 1 ≤ R)
    (K : Cells .d2 L R w) (hn : K.box a ⊆ B) (hh : K.box a ⊆ hotRegion q T)
    (μ ς ζ : ℝ) (kc : ℕ) (p : Pair .d2 L) :
    farPrice R μ (retained R w ς kc J B (hotBoundary .d2 R q Jᶜ T) p)
      (farBox K J ζ a) = 0 := by
  have he : farBox K J ζ a ⊆ Jᶜ := by
    intro v hv
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hv).2).1).1
  have hb : farBox K J ζ a ⊆ K.box a := Finset.inter_subset_left
  obtain ⟨hg, hm⟩ := retained_energy_zero_of_hot hi hR he (hb.trans hn) (hb.trans hh) w ς kc p
  rw [farPrice, hg, hm, mul_zero, sub_zero]

/-- An active cell wholly in the hot region is forced into `N`, and its
retained price vanishes for the actual choices of `N` and `S₀` in `SpatialPrice`. -/
theorem hot_cell_of_subset (hi : J.Nonempty) (hR : 1 ≤ R)
    (K : Cells .d2 L R w) (ha : a ∈ activeBoxes K J) (hh : K.box a ⊆ hotRegion q T)
    (μ η ς ζ : ℝ) (kc : ℕ) (p : Pair .d2 L) :
    let N := hotNonFullRegion K q J (PatchSlow.fullNonfullRegion K η J p) T
    let S₀ := hotBoundary .d2 R q Jᶜ T
    K.box a ⊆ N ∧ farPrice R μ (retained R w ς kc J N S₀ p) (farBox K J ζ a) = 0 := by
  intro N S₀
  have haa : a ∈ K.box a := Whitney.self_mem_cube K.pos a
  have hn : K.box a ⊆ N := box_subset_hotNonFullRegion K _ ha
    ⟨a, Finset.mem_inter.mpr ⟨haa, hh haa⟩⟩
  exact ⟨hn, farPrice_eq_zero_of_box_subset hi hR K hn hh μ ς ζ kc p⟩

variable {O : Region .d2 L}

/-- The intersection criterion for a hot cell on the aligned grid of
`CellEstimate`. In particular, no bad-cell trace charge is needed here. -/
theorem hot_cell (hi : J.Nonempty) (hR : 1 ≤ R) (K : Cells .d2 L R w)
    (hk : K.k ∣ q) (hoff : K.offset = 0) (hq : q ∣ L)
    (hH : T ⊆ surfaceCubes .d2 q O) (ha : a ∈ activeBoxes K J)
    (hmeet : (K.box a ∩ hotRegion q T).Nonempty)
    (μ η ς ζ : ℝ) (kc : ℕ) (p : Pair .d2 L) :
    let N := hotNonFullRegion K q J (PatchSlow.fullNonfullRegion K η J p) T
    let S₀ := hotBoundary .d2 R q Jᶜ T
    K.box a ⊆ N ∧ farPrice R μ (retained R w ς kc J N S₀ p) (farBox K J ζ a) = 0 := by
  have hh := box_subset_hotRegion K hk hoff hq (Finset.mem_filter.mp ha).1
    (hH.trans (Finset.filter_subset _ _)) hmeet
  exact hot_cell_of_subset hi hR K ha hh μ η ς ζ kc p

/-- The hot summand in the spatial inequality reduces to the sea term. -/
theorem cellPrice_eq_localSea_of_hot (hi : J.Nonempty) (hR : 1 ≤ R) (K : Cells .d2 L R w)
    (hk : K.k ∣ q) (hoff : K.offset = 0) (hq : q ∣ L)
    (hH : T ⊆ surfaceCubes .d2 q O) (ha : a ∈ activeBoxes K J)
    (hmeet : (K.box a ∩ hotRegion q T).Nonempty)
    (μ η ς ζ : ℝ) (kc : ℕ) (p : Pair .d2 L) (u : Spinor) :
    let N := hotNonFullRegion K q J (PatchSlow.fullNonfullRegion K η J p) T
    let S₀ := hotBoundary .d2 R q Jᶜ T
    cellPrice K μ ς ζ kc J N S₀ p u a =
      localSea K J N u (collarTexDir J (kernel ς kc J) p u) a := by
  intro N S₀
  have hf := (hot_cell hi hR K hk hoff hq hH ha hmeet μ η ς ζ kc p).2
  change farPrice R μ (retained R w ς kc J N S₀ p) (farBox K J ζ a) + _ = _
  rw [hf, zero_add]

end Planar

end SquareTJ.Collar2D.SparseKeepHot
