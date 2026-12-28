-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointHotCutDeep
public import WeakExchange.FullKeepManyHot
public import WeakExchange.HotRegular
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.JointHotCut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open JointState HotCubes
open HubbardTexture (sq2)

local instance instDecidableEqSitesHotPrice {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L] {I J : Region d L}
    {τ R : ℝ} {P : Finset (Region d L)} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ]

variable {w ζ ς μ η : ℝ} {W : Region d L}

/-- The support argument of HotRegular applies to any retention mask
vanishing beyond depth 2w, including the hot product. -/
theorem measured_cell (s : Side W τ P ι κ) (hR : 1 ≤ R) (hw : 1 ≤ w) (hζ : 0 < ζ)
    (kc : ℕ) (K : Cells d L R w) (ω : ReadSpace W τ P ι) (z : Sites d L)
    (φ : Sites d L → ℝ) (hzero : ∀ x, 2*w ≤ GluePrice.rescaledDist R W x → φ x = 0) :
    s.measuredPrice ς kc ω (K.box z ∩ deepSites R w ζ W) φ R μ =
      s.mass ω * cellHoleExcess K ζ μ W (s.normalized ς kc ω) φ z := by
  have hR0 := zero_lt_one.trans_le hR
  let D₁ : Region d L := K.box z ∩ deepSites R w ζ W
  let Y_K : Region d L := K.box z ∩ away d (4 * ζ * R) W
  have hD_sub_Y : D₁ ⊆ Y_K := by
    intro x hx
    obtain ⟨hxK, hxD⟩ := Finset.mem_inter.mp hx
    have haway := JointState.deep_away s.nonempty hR0 hxD
    rw [compl_compl] at haway
    exact Finset.mem_inter.mpr ⟨hxK, haway⟩
  have hvanish : ∀ x ∈ Y_K, x ∉ D₁ →
      φ x = 0 ∧ ∀ a : Fin d.toNat, φ (x + Pi.single a 1) = 0 := by
    intro x hxY hxnotD
    obtain ⟨hxK, hxAway⟩ := Finset.mem_inter.mp hxY
    have hx_notW : x ∉ W := fun hxW => by
      have h := (Finset.mem_filter.mp hxAway).2 x hxW
      rw [GluePrice.torusMaxDist_self', Nat.cast_zero] at h
      nlinarith
    have hu4ζ : 4 * ζ ≤ GluePrice.rescaledDist R W x := by
      rw [GluePrice.rescaledDist, le_div_iff₀ hR0]
      obtain ⟨v, hvW, hveq⟩ := GluePrice.exists_mem_distSet_eq x s.nonempty
      rw [← hveq]
      exact (Finset.mem_filter.mp hxAway).2 v hvW
    have hdepth_eq : JointState.depth R W x = GluePrice.rescaledDist R W x :=
      JointState.depth_eq s.nonempty R x
    have hu_gt5w : 5 * w < GluePrice.rescaledDist R W x := by
      by_contra hle
      push Not at hle
      apply hxnotD
      refine Finset.mem_inter.mpr ⟨hxK, Finset.mem_filter.mpr
        ⟨Finset.mem_compl.mpr hx_notW, ?_, ?_⟩⟩
      · rwa [hdepth_eq]
      · rwa [hdepth_eq]
    refine ⟨hzero _ (by linarith), fun a => ?_⟩
    let y := x + Pi.single a 1
    have hxy : torusMaxDist x y ≤ 1 := GluePrice.torusMaxDist_add_single_le_one x a
    have hdu := GluePrice.abs_rescaledDist_sub_le hR0 W y x
    rw [GluePrice.torusMaxDist_comm' y x] at hdu
    have h1R : (torusMaxDist x y : ℝ) / R ≤ 1 :=
      (div_le_one hR0).mpr ((show (torusMaxDist x y : ℝ) ≤ 1 by exact_mod_cast hxy).trans hR)
    have huy : 2 * w ≤ GluePrice.rescaledDist R W y := by linarith [(abs_le.mp hdu).1]
    exact hzero _ huy
  rw [JointState.Side.measuredPrice, s.measuredGrad_eq ς kc ω D₁ φ hR0.le,
    s.measuredMass_eq ς kc ω D₁ φ, mul_left_comm μ, ← mul_sub]
  unfold HotCubes.cellHoleExcess
  rw [HotRegular.smoothedGradEnergy_sub_smoothedMass_subset hD_sub_Y φ (s.normalized ς kc ω) hvanish]

/-- Exact measured price of a single box with forced cells and the hot cutoff.
No classification of the box and no estimate on its price is required. -/
theorem box_eq_hotPrice (s : Side I τ P ι κ) (l q kc : ℕ) (hR : 1 ≤ R)
    (hw : 2 ≤ w) (hζ : 0 < ζ) (hς : 0 < ς) {u : Spinor} (hu : sq2 u = 1)
    (K : Cells d L R w) (H : Region d L) (ω : ReadSpace I τ P ι) (z : Sites d L) :
    let N := s.nonfull K η ω
    let φ := hotKeepWeight K q I N H
    let N' := hotNonFullRegion K q I N H
    s.measuredPrice ς kc ω (K.box z ∩ deepSites R w ζ I) φ R μ +
      s.mass ω * boxSpatial K μ (freeRate d l) u I N' P (s.dir ς kc ω) z =
    s.mass ω * FullKeepMany.hotPrice K l q kc ς ζ η μ (seaCap d μ) u I H
      (s.pair ω) (s.dir ς kc ω) P z := by
  intro N φ N'
  have hzero (x : Sites d L) (hx : 2*w ≤ GluePrice.rescaledDist R I x) : φ x = 0 := by
    rw [show φ = hotKeepWeight K q I N H from rfl,hotKeepWeight,
      GluePrice.keepWeight_of_two_w_le (by linarith : 0 < w) _ hx,zero_mul]
  rw [measured_cell s hR (by linarith) hζ kc K ω z φ hzero,
    HotRegular.boxSpatial_eq_cellSeaExcess_add_cellExchangeExcess hR hw K l μ hu I N' P
      (s.dir_unit hς kc ω) z,← mul_add,← add_assoc]
  unfold φ N' N
  rw [HotRegular.nonfull_eq_origNonFullRegion]
  rfl

end WeakExchange.JointHotCut
