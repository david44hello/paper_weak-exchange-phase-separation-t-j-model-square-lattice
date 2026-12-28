-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideHotBalance2D
public import SquareTJ.WideHotSea2D
public import WeakExchange.GlueAverageDraw
import Mathlib

/-!
# Energy of the hot trial state (`SquareTJ.WideHotEnergy2D`)

`wide_modified_energy` bounds the energy of the trial state of Section 14.2 for the wide window by
the energies of the two input states, the hot area, the energy close to the first surface, the
retained cell prices of the first side and the unchanged cost of the second side.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Wide.Hot

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.HotCubes WeakExchange.Crude
open WeakExchange.Geometry
open WeakExchange.JointHotCut (removed keep Output edge hops nearHops mass_eq pair_eq remainder
  hot_interior areaCost wallCost interiorBoundary)
open SquareTJ SquareTJ.Statements2D SquareTJ.WideJoin2D SquareTJ.WideCells2D SquareTJ.WideFull2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesWideHotEnergy2D {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L] {R w ς ζ τ η μ : ℝ} {kc : ℕ} {I J W : Region .d2 L}
    {P P' : Finset (Region .d2 L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

/-! ### Cell prices of the first side -/

section Cells

/-- The support argument of HotRegular applies to any retention mask
vanishing beyond depth 2w, including the hot product. -/
theorem measured_cell (s : Side W τ P ι κ) (hR : 1 ≤ R) (hw : 1 ≤ w) (hζ : 0 < ζ)
    (kc : ℕ) (K : Cells .d2 L R w) (ω : ReadSpace W τ P ι) (z : Sites .d2 L)
    (φ : Sites .d2 L → ℝ) (hzero : ∀ x, 2*w ≤ GluePrice.rescaledDist R W x → φ x = 0) :
    sideWideMeasuredPrice s ς ζ R μ kc ω (K.box z ∩ deepSites R w ζ W) φ =
      s.mass ω * cellHoleExcess K ζ μ W (sideWideNormalized s ς ζ R kc ω) φ z := by
  have hR0 := zero_lt_one.trans_le hR
  let D₁ : Region .d2 L := K.box z ∩ deepSites R w ζ W
  let Y_K : Region .d2 L := K.box z ∩ away .d2 (4 * ζ * R) W
  have hD_sub_Y : D₁ ⊆ Y_K := by
    intro x hx
    obtain ⟨hxK, hxD⟩ := Finset.mem_inter.mp hx
    have haway := JointState.deep_away s.nonempty hR0 hxD
    rw [compl_compl] at haway
    exact Finset.mem_inter.mpr ⟨hxK, haway⟩
  have hvanish : ∀ x ∈ Y_K, x ∉ D₁ →
      φ x = 0 ∧ ∀ a : Fin Dim.d2.toNat, φ (x + Pi.single a 1) = 0 := by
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
  rw [sideWideMeasuredPrice, sideWideMeasuredGrad_eq s ς ζ R kc ω D₁ φ hR0.le,
    sideWideMeasuredMass_eq s ς ζ R kc ω D₁ φ, mul_left_comm μ, ← mul_sub]
  unfold HotCubes.cellHoleExcess
  rw [HotRegular.smoothedGradEnergy_sub_smoothedMass_subset hD_sub_Y φ (sideWideNormalized s ς ζ R kc ω) hvanish]

/-- Price of one active cell of the first side, with the forced cells and the hot cutoff. -/
def hotPrice (s : Side I τ P ι κ) (K : Cells .d2 L R w) (l q kc : ℕ) (ς ζ η μ : ℝ) (u : Spinor)
    (H : Region .d2 L) (F : Finset (Region .d2 L)) (ω : ReadSpace I τ P ι) (z : Sites .d2 L) : ℝ :=
  let N := origNonFullRegion K η I (s.pair ω)
  cellCollarExcess K l ζ μ 0 (seaCap .d2 μ) I (sideWideNormalized s ς ζ R kc ω)
    (hotKeepWeight K q I N H) (hotSeaWeightOne K q (blochVec u) I N (sideWideDir s ς ζ R ω) H)
    (GluePrice.turnedDirOne R w u I (sideWideDir s ς ζ R ω))
    (antiferroCells R w I (hotNonFullRegion K q I N H) F) z

/-- Sum of the cell prices of the first side at one reading, with the mass of the reading. -/
def hotCost (s : Side I τ P ι κ) (K : Cells .d2 L R w) (l q kc : ℕ) (ς ζ η μ : ℝ) (u : Spinor)
    (H : Region .d2 L) (F : Finset (Region .d2 L)) (ω : ReadSpace I τ P ι) : ℝ :=
  s.mass ω * ∑ z ∈ activeBoxes K I, hotPrice s K l q kc ς ζ η μ u H F ω z

theorem box_eq_hotPrice (s : Side I τ P ι κ) (l q kc : ℕ) (hR : 1 ≤ R)
    (hw : 2 ≤ w) (hζ : 0 < ζ) {u : Spinor} (hu : sq2 u = 1)
    (K : Cells .d2 L R w) (H : Region .d2 L) (F : Finset (Region .d2 L)) (ω : ReadSpace I τ P ι)
    (z : Sites .d2 L) :
    sideWideMeasuredPrice s ς ζ R μ kc ω (K.box z ∩ deepSites R w ζ I)
        (hotKeepWeight K q I (s.nonfull K η ω) H) +
      s.mass ω * boxSpatial K μ (freeRate .d2 l) u I (hotNonFullRegion K q I (s.nonfull K η ω) H) F
        (sideWideDir s ς ζ R ω) z =
    s.mass ω * hotPrice s K l q kc ς ζ η μ u H F ω z := by
  have hzero (x : Sites .d2 L) (hx : 2 * w ≤ GluePrice.rescaledDist R I x) :
      hotKeepWeight K q I (s.nonfull K η ω) H x = 0 := by
    rw [hotKeepWeight, GluePrice.keepWeight_of_two_w_le (by linarith : 0 < w) _ hx, zero_mul]
  rw [measured_cell s hR (by linarith) hζ kc K ω z _ hzero,
    HotRegular.boxSpatial_eq_cellSeaExcess_add_cellExchangeExcess hR hw K l μ hu I _ F
      (sideWideDir_unit s ς ζ R ω) z, ← mul_add, ← add_assoc]
  rw [HotRegular.nonfull_eq_origNonFullRegion]
  rfl

lemma measured_active (s : Side I τ P ι κ) (K : Cells .d2 L R w) (ω : ReadSpace I τ P ι)
    (φ : Sites .d2 L → ℝ) :
    sideWideMeasuredPrice s ς ζ R μ kc ω (deepSites R w ζ I) φ =
      ∑ z ∈ activeBoxes K I, sideWideMeasuredPrice s ς ζ R μ kc ω (K.box z ∩ deepSites R w ζ I) φ := by
  have hsub := deep_subset s.nonempty R w ζ
  have ha (a : Fin Dim.d2.toNat) :
      (∑ x ∈ deepSites R w ζ I,
        wideExteriorPair I ς kc (wideRadius2D ς ζ R I) (labelSpinor Iᶜ s.cell ω.2)
          φ (s.f ω) x (x + Pi.single a 1)) =
      ∑ z ∈ activeBoxes K I, ∑ x ∈ K.box z ∩ deepSites R w ζ I,
        wideExteriorPair I ς kc (wideRadius2D ς ζ R I) (labelSpinor Iᶜ s.cell ω.2)
          φ (s.f ω) x (x + Pi.single a 1) :=
    active_sum I K _ hsub _
  unfold sideWideMeasuredPrice sideWideMeasuredGrad sideWideMeasuredMass
  rw [active_sum I K _ hsub]
  simp only [ha]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin Dim.d2.toNat)))]
  simp only [Finset.mul_sum, Finset.sum_sub_distrib]

/-- What remains of the first price without the bonds close to the surface is a deep price. -/
theorem leftPrice_le_deep (s : Side I τ P ι κ) (S : Region .d2 L) (kc : ℕ) (ω : ReadSpace I τ P ι)
    (hμ : 0 ≤ μ) (hR : 1 ≤ R) (hw : 1 ≤ w) (hg : Wide R (2 * w) I J) :
    leftPrice s J R w ς ζ μ kc S ω ≤
      sideWideMeasuredPrice s ς ζ R μ kc ω (deepSites R w ζ I) (keep s R w S ω) := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  let bnd : Sites .d2 L → Sites .d2 L → ℝ :=
    wideExteriorPair I ς kc (wideRadius2D ς ζ R I) (labelSpinor Iᶜ s.cell ω.2) (keep s R w S ω) (s.f ω)
  have hnn : ∀ x y, 0 ≤ bnd x y := fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _
  have hsymm : ∀ x y, bnd x y = bnd y x := fun x y =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun j _ => by
        rw [Pi.sub_apply, Pi.sub_apply, norm_sub_rev]
  have hdeep : ∀ e ∈ bonds .d2 L Iᶜ,
      e.1 ∉ crudeLayer .d2 I Finset.univ (4 * ζ * R) →
      e.2 ∉ crudeLayer .d2 I Finset.univ (4 * ζ * R) →
      (e.1 ∈ deepSites R w ζ I ∧ e.2 ∈ deepSites R w ζ I) ∨ bnd e.1 e.2 = 0 := by
    intro e he hx hy
    obtain ⟨hm, ha⟩ := Finset.mem_filter.mp he
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hm
    have hh (x : Sites .d2 L) (hxc : x ∈ Iᶜ)
        (hnl : x ∉ crudeLayer .d2 I Finset.univ (4 * ζ * R)) : 4 * ζ ≤ depth R I x :=
      le_of_not_gt fun h0 => hnl (mem_crudeLayer_iff.mpr ⟨Finset.mem_univ _,
        one_le_torusDist_iff.mpr ⟨s.nonempty, hxc⟩, ((div_lt_iff₀ hr).mp h0).le⟩)
    by_cases h5 : depth R I e.1 ≤ 5 * w ∧ depth R I e.2 ≤ 5 * w
    · exact .inl ⟨Finset.mem_filter.mpr ⟨hi, hh _ hi hx, h5.1⟩,
        Finset.mem_filter.mpr ⟨hj, hh _ hj hy, h5.2⟩⟩
    have ht1 : 1 / R ≤ 1 := (div_le_one hr).mpr hR
    have h1 := depth_step (W := I) hr ha
    have h2 := depth_step (W := I) hr ha.symm
    have hz : 2 * w ≤ depth R I e.1 ∧ 2 * w ≤ depth R I e.2 := by
      rcases not_and_or.mp h5 with h | h <;> constructor <;> linarith
    have hx0 : s.keep R w ω e.1 = 0 := retained_zero (by linarith) _ hz.1
    have hy0 : s.keep R w ω e.2 = 0 := retained_zero (by linarith) _ hz.2
    right
    simp [bnd, wideExteriorPair, wideWeightedG, keep, hx0, hy0, sq2]
  have hsplit := split_outer I (deepSites R w ζ I) (crudeLayer .d2 I Finset.univ (4 * ζ * R))
    bnd hnn hsymm hdeep
  have hm : sideWideMeasuredMass s ς ζ R kc ω (deepSites R w ζ I) (keep s R w S ω) ≤
      sideWideMeasuredMass s ς ζ R kc ω (layer I J) (keep s R w S ω) :=
    Finset.sum_le_sum_of_subset_of_nonneg (deep_layer (zero_lt_one.trans_le hw) hg)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _)
  rw [leftPrice, sideWideMeasuredPrice]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hsplit) (sq_nonneg R))
    (mul_le_mul_of_nonneg_left hm hμ)

end Cells

/-! ### Energy of the trial state -/

section Energy

variable {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}

/-- Costs of the first side of a forced collar against the cell prices. -/
theorem forced_leftCost_le (A : WideSpinScales L R w ς ζ η kc) (K K' : Cells .d2 L R w)
    (s : Side I τ P ι κ) (r : Side J τ P' ι' κ') {u : Spinor} (hu : sq2 u = 1)
    (hg : Wide R (2 * w) I J) (l q : ℕ) (H : Region .d2 L) (F : Finset (Region .d2 L)) (hμ : 0 ≤ μ)
    (ω : ReadSpace I τ P ι) :
    let D := forced (collar A K K' s r hu hg) K q H
    leftPrice (WideCollarData.left D) J R w ς ζ μ kc (hotBoundary .d2 R q I H) ω +
        sideWideExtra s R w ς ζ μ (freeRate .d2 l) u D.N F ω ≤
      hotCost s K l q kc ς ζ η μ u H F ω := by
  intro D
  have hw2 : 2 ≤ w := by linarith [A.hw]
  have hφ : keep (WideCollarData.left D) R w (hotBoundary .d2 R q I H) ω =
      hotKeepWeight K q I (s.nonfull K η ω) H :=
    funext fun x => keep_eq (collar A K K' s r hu hg) K q H ω x
  have hp := leftPrice_le_deep (ς := ς) (ζ := ζ) (μ := μ) (J := J) (WideCollarData.left D)
    (hotBoundary .d2 R q I H) kc ω hμ A.hR (by linarith) hg
  rw [hφ] at hp
  change _ ≤ sideWideMeasuredPrice s ς ζ R μ kc ω (deepSites R w ζ I)
    (hotKeepWeight K q I (s.nonfull K η ω) H) at hp
  rw [measured_active s K ω] at hp
  rw [sideWideExtra, hotCost]
  change _ + s.mass ω * spatialTerm R w μ (freeRate .d2 l) u I
    (hotNonFullRegion K q I (s.nonfull K η ω) H) F (sideWideDir s ς ζ R ω) ≤ _
  rw [spatial_active A.hR hw2 hu s.nonempty _ F (sideWideDir_unit s ς ζ R ω) K,
    Finset.mul_sum, Finset.mul_sum]
  refine le_trans (add_le_add hp le_rfl) (le_of_eq ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => box_eq_hotPrice s l q kc A.hR hw2 A.hζ hu K H F ω z

set_option maxHeartbeats 1200000 in
/-- Energy of a purified trial state against the energy inside and close to the first interior. -/
theorem marginal_hotCost (A : WideSpinScales L R w ς ζ η kc) (K K' : Cells .d2 L R w)
    (s : Side I τ P ι κ) (r : Side J τ P' ι' κ') {u : Spinor} (hu : sq2 u = 1)
    (hg : Wide R (2 * w) I J) {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l + 2 ≤ L)
    {F F' : Finset (Region .d2 L)} (hb : Boxes l F) (hb' : Boxes l F')
    (hF : (F : Set (Region .d2 L)).PairwiseDisjoint id)
    (hF' : (F' : Set (Region .d2 L)).PairwiseDisjoint id) (q : ℕ) (H : Region .d2 L) (σ : Fin 2) (hτ : 0 < τ)
    (h₁ : SectorMixture s.wave) (hs : SectorMixture r.wave) (hz : 4 * ζ + 1 / R ≤ 1) (hμ : 0 ≤ μ)
    (hRL : R ≤ L) (hwR : 64 ≤ w * R) (hwL : w * R ≤ 32 * L) (sep : Separated R w I J)
    (hint : Integrable (hotCost s K l q kc ς ζ η μ u H F) (readMeasure I τ P ι))
    {new : Output .d2 L} (hm : Modification (collar A K K' s r hu hg) F F' K q H μ σ new) :
    surfaceEnergy .d2 R μ Finset.univ new ≤
      interiorBoundary R μ ζ I new + surfaceEnergy .d2 R μ J r.wave +
      (∫ ω, hotCost s K l q kc ς ζ η μ u H F ω ∂readMeasure I τ P ι) +
      (∫ ω, sideWideCost r I J R w ς ζ μ (freeRate .d2 l) kc u (r.nonfull K' η) (r.mNonfull K' η)
        F' ω ∂readMeasure J τ P' ι') +
      bulkError R μ I J + wallCost R I J := by
  let D := forced (collar A K K' s r hu hg) K q H
  let S := hotBoundary .d2 R q I H
  let G := glue D F F' μ
  obtain ⟨hpr, hsea, hk, hk', hfree, havg⟩ := sea_average D hl hL hb hb' hF hF' hτ h₁ hs hμ hRL hwR hwL sep
    (variation A K K' s r hu hg hwR q H F F')
  obtain ⟨hi, he⟩ := balance G S σ hz μ hτ hs hm.resolves hpr hsea
  have hex := exchange_bound G S σ hm.resolves hm.unit (by omega) hτ (freeRate .d2 l) hfree
  have hocc := occupation_univ_eq_add_layer G.hd new
  have hleft : (∫ ω, leftPrice (WideCollarData.left D) J R w ς ζ μ kc S ω ∂readMeasure I τ P ι) +
      (∫ ω, sideWideExtra s R w ς ζ μ (freeRate .d2 l) D.u D.N F ω ∂readMeasure I τ P ι) ≤
      ∫ ω, hotCost s K l q kc ς ζ η μ u H F ω ∂readMeasure I τ P ι := by
    rw [← integral_add hi hk]
    exact integral_mono (hi.add hk) hint fun ω =>
      forced_leftCost_le A K K' s r hu hg l q H F hμ ω
  have hright : (∫ ω, sideWideCost r I J R w ς ζ μ (freeRate .d2 l) kc u (r.nonfull K' η)
        (r.mNonfull K' η) F' ω ∂readMeasure J τ P' ι') =
      (∫ ω, sideWidePrice (WideCollarData.right D) I J R w ς ζ μ kc ω ∂readMeasure J τ P' ι') +
      (∫ ω, sideWideExtra r R w ς ζ μ (freeRate .d2 l) D.u D.N' F' ω ∂readMeasure J τ P' ι') :=
    integral_add hpr hk'
  rw [hright, ← hm.realSecond.surfaceEnergy_eq R μ (Finset.Subset.refl J), interiorBoundary]
  rw [add_div] at hex
  simp only [GluePrice.surfaceEnergy_eq_kin_occ_add_exchangeExcess, hocc, wallCost]
  dsimp only [remainder] at he
  simp only [Dim.toNat] at he hex havg hleft ⊢
  linarith only [hex, he, havg, hleft]

set_option maxHeartbeats 1200000 in
/-- **Energy of the hot trial state of the wide window.** The hot cubes may be chosen with arbitrary
prices `Q` and `B`. The interior is the snapped boundary of the surface law. The energy close to the first surface enters through `hnear`. -/
theorem wide_modified_energy (M : ℝ) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧
    ∀ {L : ℕ} [NeZero L] {R μ : ℝ}, R₀ ≤ R → μ ≤ M →
    ∀ {q m l : ℕ}, 14 * R ≤ (q : ℝ) → 8 * l ≤ q → q ∣ L → 2 * q < L → CellSurface.CellParams L m l →
    ∀ (S : Region .d2 L), S ⊆ corners .d2 L q →
    ∀ (v : Sites .d2 L) (a : CellSurface.PartDraw .d2 L m l),
    let O := S.biUnion (cube q)
    ∀ {I J : Region .d2 L}, I = CellSurface.snappedBoundary m l O v a →
    ∀ {τ w ς ζ η : ℝ} {kc : ℕ} {P P' : Finset (Region .d2 L)}
      {ι ι' κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
      [Fintype κ] [Fintype κ'] (s : Side I τ P ι κ) (r : Side J τ P' ι' κ')
      (A : WideSpinScales L R w ς ζ η kc) (K K' : Cells .d2 L R w) {u : Spinor} (hu : sq2 u = 1)
      (gap : Wide R (2 * w) I J) (σ : Fin 2) (Q B : Sites .d2 L → ℝ) (E₀ : ℝ)
      (F F' : Finset (Region .d2 L)),
      Separated R w I J → 0 < τ → SectorMixture s.wave → SectorMixture r.wave →
      4 * ζ + 1 / R ≤ 1 → 0 ≤ μ → R ≤ L → 64 ≤ w * R → w * R ≤ 32 * L → Boxes l F → Boxes l F' →
      (F : Set (Region .d2 L)).PairwiseDisjoint id → (F' : Set (Region .d2 L)).PairwiseDisjoint id →
      let H := hotCubes .d2 q R O Q B
      (∀ new : Output .d2 L, Modification (collar A K K' s r hu gap) F F' K q H μ σ new →
        nearHops R ζ I new + hops (boundary .d2 L I) new ≤ E₀) →
      Integrable (hotCost s K l q kc ς ζ η μ u H F) (readMeasure I τ P ι) →
      ∃ Ξ : Output .d2 L, SectorMixture Ξ ∧ nsq Ξ = 1 ∧
        Modification (collar A K K' s r hu gap) F F' K q H μ σ Ξ ∧
        surfaceEnergy .d2 R μ Finset.univ Ξ ≤
          surfaceEnergy .d2 R μ I s.wave + surfaceEnergy .d2 R μ J r.wave +
          areaCost .d2 M * ((q : ℝ) / R) * (H.card : ℝ) + R ^ 2 * E₀ +
          (∫ ω, hotCost s K l q kc ς ζ η μ u H F ω ∂readMeasure I τ P ι) +
          (∫ ω, sideWideCost r I J R w ς ζ μ (freeRate .d2 l) kc u (r.nonfull K' η)
            (r.mNonfull K' η) F' ω ∂readMeasure J τ P' ι') +
          bulkError R μ I J + wallCost R I J := by
  obtain ⟨R₀, hr₀, hcut⟩ := hot_interior .d2 M
  refine ⟨R₀, hr₀, ?_⟩
  intro L _ R μ hR hcap q m l hq hl hd hL hp' S hS v a O I J hI τ w ς ζ η kc P P' ι ι' κ κ'
    _ _ _ _ _ _ s r A K K' u hu gap σ Q B E₀ F F' sep hτ h₁ h₂ hz hμ hRL hwR hwL hb hb' hF hF'
    H hnear hint
  have hp : ValidCellParams L m l := CellSurface.validCellParams_iff_cellParams.mpr hp'
  have hI' : I = snappedSurface m l (S.biUnion (cube q)) v a :=
    hI.trans (GlueAverage.snapped_eq (S.biUnion (cube q)) v a).symm
  have hcut' := hcut hR hcap hq hl hd hL hp S hS v a H σ s.wave s.unit h₁
  dsimp only at hcut'
  rw [← hI'] at hcut'
  obtain ⟨new, hm⟩ := modify (collar A K K' s r hu gap) F F' K q H μ σ hτ h₁ h₂
  obtain ⟨_, _, _, hi⟩ := hcut'
  have hl1 := hp.l_pos
  have hE := marginal_hotCost A K K' s r hu gap hl1 (by omega) hb hb' hF hF' q H σ hτ h₁ h₂ hz hμ hRL hwR
    hwL sep hint hm
  have hin : surfaceEnergy .d2 R μ I new ≤ surfaceEnergy .d2 R μ I s.wave +
      areaCost .d2 M * ((q : ℝ) / R) * (H.card : ℝ) := by
    have h := (hm.realFirst.surfaceEnergy_eq R μ (Finset.Subset.refl I)).trans_le hi
    have he : ((q : ℝ) / R) ^ (Dim.d2.toNat - 1) = (q : ℝ) / R := by simp [Dim.toNat]
    rw [he] at h
    exact h
  have hbd : interiorBoundary R μ ζ I new ≤ surfaceEnergy .d2 R μ I s.wave +
      areaCost .d2 M * ((q : ℝ) / R) * (H.card : ℝ) + R ^ 2 * E₀ :=
    add_le_add hin (mul_le_mul_of_nonneg_left (hnear new hm) (sq_nonneg R))
  exact ⟨new, hm.sectors, hm.unit, hm, by linarith only [hE, hbd]⟩

end Energy

end SquareTJ.Wide.Hot
