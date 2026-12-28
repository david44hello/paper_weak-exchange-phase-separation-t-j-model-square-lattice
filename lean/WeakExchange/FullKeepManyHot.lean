-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullKeepManyPrice
import Mathlib

/-! # Hot removal on E-bad and E-empty cells -/

@[expose] public section
noncomputable section
namespace WeakExchange.FullKeepMany
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open HubbardTexture (sq2)
open scoped Classical

variable {d : Dim} {L q l kc : ℕ} [NeZero L] {R w A ρ ζ ς η μ : ℝ}
  {K : Cells d L R w} {I N : Region d L} {P : Finset (Region d L)}
  {n : Sites d L → Fin 3 → ℝ} {u : Spinor} {x y z : Sites d L} {p : Pair d L}

/-- The actual modified excess on the measured side, with arbitrary
normalized one-body input and direction field. -/
def hotPrice (K : Cells d L R w) (l q kc : ℕ) (ς ζ η μ ρ : ℝ) (u : Spinor)
    (I H : Region d L) (p : Pair d L) (n : Sites d L → Fin 3 → ℝ)
    (P : Finset (Region d L)) (z : Sites d L) :=
  let N := origNonFullRegion K η I p
  cellCollarExcess K l ζ μ 0 ρ I (factor ς kc I p) (hotKeepWeight K q I N H)
    (hotSeaWeightOne K q (blochVec u) I N n H) (turnedDirOne R w u I n)
    (antiferroCells R w I (hotNonFullRegion K q I N H) P) z

theorem bad_hot_le (g : Geometry K I P q l A) (sc : Scales d L R ς ζ μ kc)
    (hu : sq2 u = 1) (hn : ∀ t, vecNormSq (n t) = 1) (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64)
    (H : Region d L) (hz : z ∈ activeCells K I) (hb : p.eBad R η Iᶜ (K.large z)) :
    hotPrice K l q kc ς ζ η μ ρ u I H p n P z ≤
      badFactor d w ς ζ A * (1 + p.localTrace (K.large z ∩ Iᶜ)) :=
  bad_collar_le g sc hu hn hρ h64
    (hot_cutoff (by linarith only [g.hR]) (by linarith only [g.hw]) K q I
      (origNonFullRegion K η I p) H) Finset.subset_union_left hz hb

theorem empty_hot_le (g : Geometry K I P q l A) (sc : Scales d L R ς ζ μ kc)
    (hu : sq2 u = 1) (hn : ∀ t, vecNormSq (n t) = 1) (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64)
    (H : Region d L) (hz : z ∈ activeCells K I) (he : p.eEmpty η Iᶜ (K.large z))
    (hvol : 1 ≤ vol d R (K.large z ∩ Iᶜ)) (hη : η ≤ tolerance d ς ζ) :
    hotPrice K l q kc ς ζ η μ ρ u I H p n P z ≤ emptyPrice K I A l z :=
  empty_collar_le g sc hu hn hρ h64
    (hot_cutoff (by linarith only [g.hR]) (by linarith only [g.hw]) K q I
      (origNonFullRegion K η I p) H) Finset.subset_union_left hz he hvol hη

/-- There is no cold exterior site of the active band in this box. -/
def InsideHot (K : Cells d L R w) (q : ℕ) (I H : Region d L) (z : Sites d L) : Prop :=
  ∀ x ∈ K.box z, x ∉ I → rescaledDist R I x ≤ 5*w → x ∈ hotRegion q H

variable {H : Region d L}

lemma InsideHot.box_subset (hot : InsideHot K q I H z) (hz : z ∈ activeCells K I)
    (hr : 0 < R) (hw : 0 < w) (N : Region d L) :
    K.box z ⊆ hotNonFullRegion K q I N H := by
  obtain ⟨_,t,ht,he,h5⟩ := Finset.mem_filter.mp hz
  have ht' : t ∈ thicken d (10*w*R) (hotRegion q H) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,hot t ht he h5,by
      rw [torusMaxDist_self',Nat.cast_zero]
      positivity⟩
  have hf : z ∈ hotForcedCells K q I H :=
    Finset.mem_filter.mpr ⟨hz,t,Finset.mem_inter.mpr ⟨ht,ht'⟩⟩
  exact fun _ hx => Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨z,hf,hx⟩))

lemma InsideHot.weight_zero (hot : InsideHot K q I H z) (hi : I.Nonempty)
    (hr : 1 ≤ R) (hw : 1 ≤ w) (N : Region d L) (hx : x ∈ K.box z) (he : x ∉ I)
    (hy : y ∉ I) (hxy : torusMaxDist x y ≤ 1) : hotKeepWeight K q I N H y = 0 := by
  have hxyR := (Nat.cast_le_one.mpr hxy).trans hr
  by_cases ht : rescaledDist R I x ≤ 5*w
  · exact hotKeepWeight_eq_zero_near_hot hr hw K q hi N H hy
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hot x hx he ht,by rwa [torusMaxDist_comm']⟩)
  · have hdepth := (abs_le.mp (depth_step (zero_lt_one.trans_le hr) I hxyR)).2
    have hy2 : 2*w ≤ rescaledDist R I y := by linarith only [hw,ht,hdepth]
    rw [hotKeepWeight,keepWeight_of_two_w_le (zero_lt_one.trans_le hw) _ hy2,zero_mul]

theorem InsideHot.hole_zero {α : Type*} [Fintype α] (hot : InsideHot K q I H z)
    (hi : I.Nonempty) (hr : 1 ≤ R) (hw : 1 ≤ w) (hζR : 1 ≤ ζ*R)
    (N : Region d L) (G : Matrix (Orb d L) α ℂ) (μ : ℝ) :
    cellHoleExcess K ζ μ I G (hotKeepWeight K q I N H) z = 0 := by
  let Y := K.box z ∩ away d (4*ζ*R) I
  let φ := hotKeepWeight K q I N H
  have hz (x : Sites d L) (hx : x ∈ Y) :
      φ x = 0 ∧ ∀ a : Fin d.toNat, φ (x + Pi.single a 1) = 0 := by
    obtain ⟨hk,ha⟩ := Finset.mem_inter.mp hx
    have he (y : Sites d L) (hxy : torusMaxDist x y ≤ 1) : y ∉ I := fun h => by
      have hh := (Finset.mem_filter.mp ha).2 y h
      linarith only [hζR,hh,(Nat.cast_le_one.mpr hxy : (torusMaxDist x y : ℝ) ≤ 1)]
    have hxx : torusMaxDist x x ≤ 1 := by simp [torusMaxDist_self']
    have hw0 (y : Sites d L) (hxy : torusMaxDist x y ≤ 1) : φ y = 0 :=
      hot.weight_zero hi hr hw N hk (he x hxx) (he y hxy) hxy
    exact ⟨hw0 x hxx,fun a => hw0 _ (torusMaxDist_add_single_le_one x a)⟩
  have hg : smoothedGradEnergy d R Y (scalarSiteDiag d L φ * G) = 0 := by
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun t ht => ?_)
    simp [scalarSiteDiag_mul_apply,(hz t ht).1,(hz t ht).2 a]
  have hm : smoothedMass d Y (scalarSiteDiag d L φ * G) = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    simp [scalarSiteDiag_mul_apply,(hz t ht).1]
  change smoothedGradEnergy d R Y (scalarSiteDiag d L φ * G) -
    μ * smoothedMass d Y (scalarSiteDiag d L φ * G) = 0
  rw [hg,hm,mul_zero,sub_zero]

/-- A box wholly served by hot cubes incurs no local trace cost,
even for an E-bad input. -/
theorem inside_hot_le (g : Geometry K I P q l A) (hi : I.Nonempty)
    (hu : sq2 u = 1) (hn : ∀ t, vecNormSq (n t) = 1) (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64)
    (hz : z ∈ activeCells K I) (hot : InsideHot K q I H z)
    (hζR : 1 ≤ ζ*R) (ς η μ : ℝ) (kc : ℕ) (p : Pair d L) :
    hotPrice K l q kc ς ζ η μ ρ u I H p n P z ≤
      3 * nonFullSeaExConst d * (1+A) * w^(d.toNat-1) := by
  have hr : 1 ≤ R := by linarith only [g.hR]
  have hw : 1 ≤ w := by linarith only [g.hw]
  unfold hotPrice
  rw [cellCollarExcess,hot.hole_zero hi hr hw hζR,zero_add]
  exact spatial_le g hu hn hρ h64
    (hot.box_subset hz (zero_lt_one.trans_le hr) (zero_lt_one.trans_le hw) (origNonFullRegion K η I p))

end WeakExchange.FullKeepMany
