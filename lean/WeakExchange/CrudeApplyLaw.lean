-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeApplyBoxes
import Mathlib

/-! # The bounded shift law on the primary surface and its random partition -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney WeakExchange.Geometry Reading
open scoped ComplexConjugate

variable {d : Dim} {L kc l : ℕ} [NeZero L] {ς : ℝ} {I : Region d L}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]


variable {m q h : ℕ} {M : ℝ} {w : Fin d.toNat → Fin q → ℝ}

def draw (L m l : ℕ) [NeZero L] (hw : IsBoundedShiftLaw d.toNat q M w) :
    Law (Sample d L q m l) := (shiftLaw hw).withUniform (PartSample d.toNat L m l)

lemma draw_event (hw : IsBoundedShiftLaw d.toNat q M w)
    (P : Sample d L q m l → Prop) [DecidablePred P] :
    (draw L m l hw).mean (fun a => if P a then (1:ℝ) else 0) = surfaceProb w P := by
  rw [draw, Law.mean_withUniform]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [uniformProb_eq_expect_ite]
  rfl

omit [NeZero L] in
lemma dist_eq (x : Sites d L) (U : Region d L) : torusDist U x = distToSet x U := by
  by_cases hu : U.Nonempty
  · apply le_antisymm
    · unfold distToSet
      rw [dite_eq_left hu]
      obtain ⟨y,hy,he⟩ := Finset.mem_image.mp
        (Finset.min'_mem (U.image (torusMaxDist x)) (hu.image _))
      rw [← he]
      exact torusDist_le_of_mem hy
    · obtain ⟨y,hy,he⟩ := exists_mem_torusDist hu x
      rw [he]
      exact distToSet_le_of_mem x hy
  · simp [Whitney.torusDist,distToSet,hu]

lemma cross_iff (hp : ValidCellParams L m l) (u : PartSample d.toNat L m l)
    {x y : Sites d L} (ha : (torusGraph d.toNat L).Adj x y) :
    cross (boxAt hp u) x y ↔ IsWallBond u x y := by
  constructor
  · intro hx
    refine ⟨ha,?_⟩
    rintro ⟨j,hj,hj'⟩
    exact hx (((boxAt_eq hp u x j).mpr hj).trans ((boxAt_eq hp u y j).mpr hj').symm)
  · intro hx he
    let j := fun i => idx hp (u i) (y i)
    exact hx.2 ⟨j,(boxAt_eq hp u x j).mp he,(boxAt_eq hp u y j).mp rfl⟩

def geoConst (d : Dim) (M : ℝ) := 1024 * (d.toNat : ℝ) * M / 11

/-- The Section 8 sample law, including the joint event with a wall through x.
The density bound M is allowed to differ from 1. -/
theorem cell_law {R : ℝ} (hR : 0 < R) (hq : 0 < q) (hqL : q ≤ L)
    {G : PlaneGrid d.toNat L} {O : Region d L}
    (hp : ValidCellParams L m l)
    (hgap : G.HasMinGap h) (hqh : q ≤ 2*h) (hlq : 8*l ≤ q) (hO : G.IsBoxUnion O)
    (hw : IsBoundedShiftLaw d.toNat q M w) :
    SurfaceCellLaw d (draw L m l hw) (inside O) (fun a => cross (boxAt hp a.2))
      (geoConst d M) ((q:ℝ)/R) R l := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hM : 0 ≤ M := by
    let i : Fin d.toNat := ⟨0,dim_toNat_pos d⟩
    have hm := (le_div_iff₀ hq').mp ((hw.nonneg i ⟨0,hq⟩).trans (hw.le_bound i ⟨0,hq⟩))
    simpa using hm
  have hqr : (q:ℝ)/R * R = (q:ℝ) := div_mul_cancel₀ _ hR.ne'
  refine ⟨by unfold geoConst; positivity,fun _ _ _ _ he => Ne.symm he,?_,?_⟩
  · intro x r hr
    have ht := prob_distToSet_snappedSurface_le_weighted hp hq hqL hgap hqh hlq hO hw x hr
    rw [hqr]
    simp only [dist_eq]
    rw [draw_event]
    refine ht.trans ?_
    rw [geoConst, div_div]
    gcongr
    norm_num
  · intro x y ha r hr
    have ht := prob_distToSet_and_wallBond_at_x_le_weighted hp hq hqL hgap hqh hlq hO hw ha hr
    rw [hqr]
    simp only [Finset.mem_compl, dist_eq, cross_iff hp _ ha]
    rw [draw_event]
    refine ht.trans_eq ?_
    unfold geoConst
    rw [div_div, mul_assoc (11:ℝ)]

variable {w₃ : Fin Dim.d3.toNat → Fin q → ℝ} {R ζ τ Cang : ℝ} {z : Sites .d3 L}
    {G : PlaneGrid Dim.d3.toNat L} {O : Region .d3 L} {ψ : State .d3 L κ}

/-- Section 11 on the first exterior of a translated, snapped box union.
The placement law can use any of the bounded product shift densities. -/
theorem snapped_gridCube
    (hp : ValidCellParams L m l)
    (hgap : G.HasMinGap h) (hqh : q ≤ 2*h) (hlq : 8*l ≤ q) (hO : G.IsBoxUnion O)
    (hw : IsBoundedShiftLaw Dim.d3.toNat q M w₃)
    (ha : 0 ≤ Cang) (hτ : 0 < τ)
    (hq : 0 < q) (hqL : q ∣ L) (hz : z ∈ corners .d3 L q)
    (hς : 0 < ς) (hpath : pathConst .d3 * ς ≤ 1/2)
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1) (hzq : ζ * R ≤ (q:ℝ))
    (hR : 3 ≤ R) (hl : 5 ≤ l) (hcut : 1 ≤ ς * ζ * R)
    (hd : 2 ^ dyadicCutoff ς ζ R ∣ L)
    (hlR : sigmaRadius .d3 * (l:ℝ) + 2 ≤ 1/2 * ζ * R)
    (hL : 96 * (3*l) + 8*l + 6 < L)
    (hang : AngleMean (draw L m l hw) (inside O) (fun a => boxAt hp a.2)
      (boxes O) (boxes O) (cube q z) Cang ς ζ ((q:ℝ)/R) R (dyadicCutoff ς ζ R) l τ ψ) :
    (draw L m l hw).mean (fun a => R ^ 2 *
      qOn (inside O a) (boxAt hp a.2) (boxes O a) (cube q z) ς ζ R
        (dyadicCutoff ς ζ R) τ (boxes O a) ψ) ≤
      (crudeConst .d3 (constants .d3 (geoConst .d3 M) Cang τ) ς / ((q:ℝ)/R)) *
        (ζ + (1 + readBondConst .d3 1 τ) * crudeErr .d3 R l) *
        (R ^ 2 * kinetic .d3 (enlarged .d3 L q z) ψ +
          occupation .d3 (enlarged .d3 L q z) ψ) := by
  have hqL' := Nat.le_of_dvd (NeZero.pos L) hqL
  have hg := cell_law (by linarith : 0 < R) hq hqL' hp hgap hqh hlq hO hw
  exact gridCube ha hτ hq hqL hz hς hpath hζ hζ' hzq hR hl hcut hd hlR hL
    (fun a _ => exterior hp O a) (fun a _ => partition hp a.2 (by omega) _)
    (fun a _ => spacing hp a.2 (by omega)) (fun a _ => boxes_disjoint O a hp)
    (fun a _ => boxes_size O a hp) hg hang

end WeakExchange.CrudeApply
