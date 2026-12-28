-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideCellHot2D
public import SquareTJ.WideCellRead2D
import Mathlib

/-!
# All active cells of the first side with hot cubes, wide window (`SquareTJ.WideCellHotRead2D`)

The estimates of Sections 13 and 14 of the three-dimensional case, for the direction and the
one-body factor of the wide window in the plane.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Wide.Cell

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.Whitney WeakExchange.Reading
open WeakExchange.GluePrice WeakExchange.HotCubes
open SquareTJ SquareTJ.Statements2D SquareTJ.SurfaceTexture SquareTJ.WideJoin2D SquareTJ.WideCells2D
open SquareTJ.WideFull2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardTexture (sq2)
open scoped BigOperators Matrix InnerProductSpace ComplexConjugate ComplexOrder
open scoped Classical

local instance instDecidableEqSitesWideCellHotRead2D {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L q l kc : ℕ} [NeZero L] {R w A ρ ζ ς η μ τ : ℝ}
  {K : Cells .d2 L R w} {I N H O Q J J' : Region .d2 L} {P : Finset (Region .d2 L)}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {n : Sites .d2 L → Fin 3 → ℝ} {φ : Sites .d2 L → ℝ} {u : Spinor} {x y z t : Sites .d2 L} {p : Pair .d2 L}

namespace ForcedFull
open WeakExchange.ForcedFull WeakExchange.FullKeepMany

/-! ### ForcedFullReading -/

/-- Measurability uses actual amplitudes, so no measurable choice of
normalized Gram factor is needed. -/
lemma measurable_hot_vec (s : WSide R ζ I τ P ι κ) (K : Cells .d2 L R w) (q : ℕ) (H : Region .d2 L) (kc : ℕ) (η : ℝ) (hx : x ∈ Iᶜ) (i : κ) (a : TJConf ↥I) (Y : Finset ↥Iᶜ) (j : Fin 2) :
    Measurable fun ω : ReadSpace I τ P ι =>
      wideWeightedG Iᶜ ς kc (wideRadius2D ς ζ R I) (labelSpinor Iᶜ s.cell ω.2)
        (hotRetention s K q η H ω) (s.f ω i a) Y x j := by
  let t : ↥(JointState.layer I I) := ⟨x,Finset.mem_inter.mpr ⟨hx,hx⟩⟩
  have hm (y) : Measurable fun ω => hotRetention s K q η H ω y :=
    measurable_region_eval (s.mNonfull K η) (fun N => hotKeepWeight K q I N H y)
  have he (ω : ReadSpace I τ P ι) :
      modTexVec (hotRetention s K q η H ω) (s.T (JointState.layer I I) ς kc ω)
          (s.spin ς kc ω) (s.f ω i a) Y t =
        wideWeightedG Iᶜ ς kc (wideRadius2D ς ζ R I) (labelSpinor Iᶜ s.cell ω.2)
          (hotRetention s K q η H ω) (s.f ω i a) Y x :=
    modTexVec_wide_eq_wideWeightedG Finset.inter_subset_left ς kc (wideRadius2D ς ζ R I)
      (labelSpinor Iᶜ s.cell ω.2) _ (fun _ _ _ => rfl) _ Y t
  simp_rw [← he]
  exact measurable_modTexVec (F := s.f) (readFock_measurable I s.cell s.wave)
    (s.mSpin ς kc) hm (s.mT (JointState.layer I I) ς kc) i a Y t j

lemma exterior_step (S : SpinScales L R w ς ζ η kc)
    (hx : x ∈ away .d2 (4*ζ*R) I) (hy : torusMaxDist x y ≤ 1) : y ∈ Iᶜ := by
  refine Finset.mem_compl.mpr fun h => ?_
  linarith only [(Finset.mem_filter.mp hx).2 y h,S.thick,
    (Nat.cast_le_one.mpr hy : (torusMaxDist x y:ℝ) ≤ 1)]

lemma measurable_hot_parts (s : WSide R ζ I τ P ι κ) (K : Cells .d2 L R w) (q : ℕ) (H : Region .d2 L)
    (S : SpinScales L R w ς ζ η kc) (z : Sites .d2 L) :
    let Y := K.box z ∩ away .d2 (4*ζ*R) I
    let φ := hotRetention s K q η H
    (Measurable fun ω => s.measuredGrad ς kc ω Y (φ ω)) ∧
    (Measurable fun ω => s.measuredMass ς kc ω Y (φ ω)) := by
  intro Y φ
  have he (x) (hx : x ∈ Y) : x ∈ Iᶜ :=
    exterior_step S (Finset.mem_inter.mp hx).2 (by simp)
  constructor
  · unfold WSide.measuredGrad sideWideMeasuredGrad wideExteriorPair sq2
    simp only [Pi.sub_apply]
    refine measurable_const.mul (Finset.measurable_sum _ fun a _ =>
      Finset.measurable_sum _ fun x hx => Finset.measurable_sum _ fun c _ =>
      Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun T _ =>
      Finset.measurable_sum _ fun j _ => ?_)
    have hy := exterior_step S (Finset.mem_inter.mp hx).2 (torusMaxDist_add_single_le_one x a)
    exact ((measurable_hot_vec s K q H kc η hy i c T j).sub
      (measurable_hot_vec s K q H kc η (he x hx) i c T j)).norm.pow_const _
  · unfold WSide.measuredMass sideWideMeasuredMass sq2
    refine Finset.measurable_sum _ fun x hx => Finset.measurable_sum _ fun c _ =>
      Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun T _ =>
      Finset.measurable_sum _ fun j _ => ?_
    exact (measurable_hot_vec s K q H kc η (he x hx) i c T j).norm.pow_const _

lemma measured_eq (s : WSide R ζ I τ P ι κ) (K : Cells .d2 L R w) (hr : 0 < R) (ς μ : ℝ) (kc : ℕ)
    (z : Sites .d2 L) (ω : ReadSpace I τ P ι) (φ : Sites .d2 L → ℝ) :
    s.measuredPrice ς kc ω (K.box z ∩ away .d2 (4*ζ*R) I) φ μ =
      s.mass ω * cellHoleExcess K ζ μ I (factor ς ζ R kc I (s.pair ω)) φ z := by
  rw [measuredPrice_eq s hr.le]
  rfl

/-- The auxiliary value μ = -1 makes the two nonnegative pieces add.
The simple trace bound for the hot cutoff applies on the full away set. -/
theorem hot_measured_integrable (s : WSide R ζ I τ P ι κ) (K : Cells .d2 L R w) (q : ℕ) (H : Region .d2 L)
    (S : SpinScales L R w ς ζ η kc) (sc : Scales I R ς ζ μ kc)
    (hτ : 0 < τ) (z : Sites .d2 L) :
    Integrable (fun ω => s.measuredPrice ς kc ω (K.box z ∩ away .d2 (4*ζ*R) I)
      (hotRetention s K q η H ω) μ) (readMeasure I τ P ι) := by
  let Y := K.box z ∩ away .d2 (4*ζ*R) I
  let φ := hotRetention s K q η H
  let G (ω) := s.measuredGrad ς kc ω Y (φ ω)
  let M (ω) := s.measuredMass ς kc ω Y (φ ω)
  let C := hotSimpleConst .d2 (ς/16) ζ 16 * ((K.large z ∩ Iᶜ).card:ℝ)
  have hr := zero_lt_one.trans_le S.hR
  have hw : 2 ≤ w := by linarith only [S.hw]
  have hn (ω) : 0 ≤ G ω ∧ 0 ≤ M ω := by
    unfold G M WSide.measuredGrad WSide.measuredMass sideWideMeasuredGrad sideWideMeasuredMass wideExteriorPair sq2
    constructor <;> positivity
  have hb (ω) : G ω + M ω ≤ s.mass ω * C := by
    have hx := hot_cutoff hr hw K q I (s.nonfull K η ω) H
    have hle := hole_simple_le (μ := -1) s.nonempty hw sc.hς sc.small sc.hζ sc.narrow sc.large
      sc.hr4 sc.hL_r sc.hϱ (by norm_num) sc.divides sc.lower sc.upper K z (s.pair ω) hx
    have he := measured_eq s K hr ς (-1) kc z ω (φ ω)
    change G ω - (-1) * M ω = _ at he
    rw [neg_one_mul,sub_neg_eq_add] at he
    refine he.le.trans (mul_le_mul_of_nonneg_left (hle.trans ?_) (nsqSide_nonneg _))
    exact mul_le_mul_of_nonneg_left ((s.pair ω).localTrace_le_card _)
      (hotSimpleConst_nonneg .d2 (ς/16) ζ 16)
  have hi := (s.normal hτ).1.mul_const C
  obtain ⟨hg,hm⟩ := measurable_hot_parts s K q H S z
  have hig : Integrable G (readMeasure I τ P ι) :=
    hi.mono' hg.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hn ω).1]
      exact (le_add_of_nonneg_right (hn ω).2).trans (hb ω))
  have him : Integrable M (readMeasure I τ P ι) :=
    hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hn ω).2]
      exact (le_add_of_nonneg_left (hn ω).1).trans (hb ω))
  exact hig.sub (him.const_mul μ)


section Fields
omit [Fintype ι] [DecidableEq ι]
variable {b : ℝ} {M : ReadSpace I τ P ι → Region .d2 L}

def sideFields (s : WSide R ζ I τ P ι κ) (w ς : ℝ) (u : Spinor)
    (M : ReadSpace I τ P ι → Region .d2 L) (ω : ReadSpace I τ P ι) : SeaFields .d2 L × ℝ :=
  ((seaWeightOne R w (blochVec u) I (M ω) (sideWideDir s ς ζ R ω),
    turnedDirOne R w u I (sideWideDir s ς ζ R ω)), ((freeBand R w I (M ω) P).card:ℝ))

lemma mSideFields (s : WSide R ζ I τ P ι κ) (ς : ℝ) (hN : ∀ z, MeasurableSet {ω | z ∈ M ω})
    (hw : 0 < w) (hu : sq2 u = 1) : Measurable (sideFields s w ς u M) := by
  refine Measurable.prodMk (Measurable.prodMk (measurable_pi_iff.mpr fun x => ?_)
    (measurable_pi_iff.mpr fun x => ?_)) (measurable_region_eval hN (fun T =>
      ((freeBand R w I T P).card:ℝ)))
  · simp_rw [← oneSideSeaWeight_eq s.nonempty]
    exact (sideWideWithCutoffs s R w ς ζ u M hN).mSea R w x
  · simp_rw [← sideWideTurned_dir s R hw ς ζ hu]
    exact (continuous_pi fun a => continuous_blochVec_apply a).measurable.comp
      (measurable_sideWideTurned s R w ς ζ u x)

lemma sideFields_mem (s : WSide R ζ I τ P ι κ) (ς : ℝ) (M : ReadSpace I τ P ι → Region .d2 L)
    (hu : sq2 u = 1) (ω : ReadSpace I τ P ι) :
    sideFields s w ς u M ω ∈ ((Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1) ×ˢ
      Set.Icc (0:ℝ) (Fintype.card (Sites .d2 L) : ℝ) : Set (SeaFields .d2 L × ℝ)) := by
  refine ⟨⟨?_,?_⟩,Nat.cast_nonneg _,Nat.cast_le.mpr (Finset.card_le_univ _)⟩
  · rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro x
    obtain ⟨ha,hb⟩ := seaWeightOne_mem_Icc R w (blochVec u) I (M ω) (sideWideDir s ς ζ R ω) x
    change ‖seaWeightOne R w (blochVec u) I (M ω) (sideWideDir s ς ζ R ω) x‖ ≤ 1
    rwa [Real.norm_of_nonneg ha]
  · rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro x
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs,← sq_le_one_iff_abs_le_one]
    exact (Finset.single_le_sum (f := fun a => (turnedDirOne R w u I (sideWideDir s ς ζ R ω) x a)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq
      (turnedDirOne_normSq R w hu I (sideWideDir_unit s ς ζ R ω) x)

end Fields

/-! ### ForcedFullIntegrable -/

/-- The true hot retention vanishes beyond the deep band, including the
forward endpoint of each bond starting there. -/
lemma measured_deep_eq (s : WSide R ζ I τ P ι κ) (K : Cells .d2 L R w) (S : SpinScales L R w ς ζ η kc)
    (z : Sites .d2 L) (ω : ReadSpace I τ P ι) (μ : ℝ)
    {φ : Sites .d2 L → ℝ} (c : Cutoff R w I N φ) :
    s.measuredPrice ς kc ω (K.box z ∩ deepSites R w ζ I) φ μ =
      s.measuredPrice ς kc ω (K.box z ∩ away .d2 (4*ζ*R) I) φ μ := by
  have hr := zero_lt_one.trans_le S.hR
  have hw : 0 < w := by linarith only [S.hw]
  let D := K.box z ∩ deepSites R w ζ I
  let Y := K.box z ∩ away .d2 (4*ζ*R) I
  have hs : D ⊆ Y := Finset.inter_subset_inter_left (by
    simpa only [compl_compl] using deep_away (w := w) (ζ := ζ) s.nonempty hr)
  have hz (y : Sites .d2 L) (hy : 2*w ≤ rescaledDist R I y) : φ y = 0 :=
    le_antisymm ((c.dominated y).trans_eq (keepWeight_of_two_w_le hw N hy)) (c.range y).1
  have hv (x) (hx : x ∈ Y) (ho : x ∉ D) :
      φ x = 0 ∧ ∀ a : Fin Dim.d2.toNat, φ (x + Pi.single a 1) = 0 := by
    obtain ⟨hk,ha⟩ := Finset.mem_inter.mp hx
    have h4 : 4*ζ ≤ rescaledDist R I x := by
      rw [rescaledDist,le_div_iff₀ hr]
      obtain ⟨t,ht,he⟩ := exists_mem_distSet_eq x s.nonempty
      rw [← he]
      exact (Finset.mem_filter.mp ha).2 t ht
    have h5 : 5*w < rescaledDist R I x := by
      refine lt_of_not_ge fun h => ho (Finset.mem_inter.mpr
        ⟨hk,Finset.mem_filter.mpr ⟨exterior_step S ha (by simp),?_⟩⟩)
      rw [depth_eq s.nonempty]
      exact ⟨h4,h⟩
    refine ⟨hz x (by linarith),fun a => hz _ ?_⟩
    have hy := (Nat.cast_le_one.mpr (torusMaxDist_add_single_le_one x a)).trans S.hR
    linarith only [h5,S.hw,(abs_le.mp (FullKeepMany.depth_step hr I hy)).2]
  rw [measuredPrice_eq s hr.le,measured_eq s K hr]
  exact congrArg (s.mass ω * ·)
    (HotRegular.smoothedGradEnergy_sub_smoothedMass_subset hs φ _ hv)

/-- Identity for the two terms of the hot analogue of Side.localCost. -/
theorem cost_eq_measured (s : WSide R ζ I τ P ι κ) (K : Cells .d2 L R w) (S : SpinScales L R w ς ζ η kc)
    (l q : ℕ) (μ : ℝ) (H : Region .d2 L) (ω : ReadSpace I τ P ι)
    (z : Sites .d2 L) (i : SpinGrid.Index w) :
    cost s K l q kc ς ζ η μ H ω z i =
      s.measuredPrice ς kc ω (K.box z ∩ away .d2 (4*ζ*R) I) (hotRetention s K q η H ω) μ +
      s.mass ω * boxSpatial K μ (freeRate .d2 l) (SpinGrid.spin w i) I
        (marked s K q η H ω) P (s.dir ς kc ω) z := by
  have hw : 2 ≤ w := by linarith only [S.hw]
  rw [measured_eq s K (zero_lt_one.trans_le S.hR),
    HotRegular.boxSpatial_eq_cellSeaExcess_add_cellExchangeExcess S.hR hw K l μ
      (SpinGrid.spin_unit w i) I _ P (s.dir_unit ς kc ω) z]
  unfold hotRetention marked
  rw [HotRegular.nonfull_eq_origNonFullRegion,← mul_add,← add_assoc]
  rfl

theorem cost_eq_deep (s : WSide R ζ I τ P ι κ) (K : Cells .d2 L R w) (S : SpinScales L R w ς ζ η kc)
    (l q : ℕ) (μ : ℝ) (H : Region .d2 L) (ω : ReadSpace I τ P ι)
    (z : Sites .d2 L) (i : SpinGrid.Index w) :
    cost s K l q kc ς ζ η μ H ω z i =
      s.measuredPrice ς kc ω (K.box z ∩ deepSites R w ζ I) (hotRetention s K q η H ω) μ +
      s.mass ω * boxSpatial K μ (freeRate .d2 l) (SpinGrid.spin w i) I
        (marked s K q η H ω) P (s.dir ς kc ω) z := by
  have c : Cutoff R w I (marked s K q η H ω) (hotRetention s K q η H ω) :=
    hot_cutoff (zero_lt_one.trans_le S.hR) (by linarith only [S.hw]) K q I (s.nonfull K η ω) H
  rw [measured_deep_eq s K S z ω μ c,cost_eq_measured s K S]

set_option maxHeartbeats 800000 in
lemma hot_spatial_integrable (s : WSide R ζ I τ P ι κ) (K : Cells .d2 L R w) (q : ℕ) (H : Region .d2 L)
    (hτ : 0 < τ) (hw : 0 < w) (hu : sq2 u = 1)
    (kc : ℕ) (η μ b : ℝ) (z : Sites .d2 L) :
    Integrable (fun ω => s.mass ω *
      boxSpatial K μ b u I (marked s K q η H ω) P (s.dir ς kc ω) z) (readMeasure I τ P ι) := by
  let N := marked s K q η H
  let D (M) := ((K.box z ∩ freeBand R w I M P).card : ℝ)
  let Z (ω) : SeaFields .d2 L × ℝ :=
    ((sideFields s w ς u N ω).1,D (N ω))
  have hn := marked_meas s K q η H
  have hm : Measurable Z :=
    (mSideFields s ς hn hw hu).fst.prodMk (measurable_region_eval hn D)
  let B : Set (SeaFields .d2 L × ℝ) :=
    (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1) ×ˢ
      Set.Icc (0:ℝ) (Fintype.card (Sites .d2 L) : ℝ)
  have hmem (ω) : Z ω ∈ B :=
    ⟨(sideFields_mem s ς N hu ω).1,
      Nat.cast_nonneg _,Nat.cast_le.mpr (Finset.card_le_univ _)⟩
  have hc : IsCompact B :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod isCompact_Icc
  have hf := FullCharge.spatialPrice_continuous K μ b I z
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  have hi := (s.normal hτ).1.mul_bdd (hf.measurable.comp hm).aestronglyMeasurable
    (ae_of_all _ fun ω => hM _ (hmem ω))
  refine hi.congr (ae_of_all _ fun ω => ?_)
  change s.mass ω * FullCharge.spatialPrice K μ b I z (Z ω) = _
  unfold FullCharge.spatialPrice Z sideFields D boxSpatial sideBond
  rfl

theorem cost_integrable (s : WSide R ζ I τ P ι κ) (K : Cells .d2 L R w) (l q : ℕ) (H : Region .d2 L)
    (S : SpinScales L R w ς ζ η kc) (sc : Scales I R ς ζ μ kc)
    (hτ : 0 < τ) (z : Sites .d2 L) (i : SpinGrid.Index w) :
    Integrable (fun ω => cost s K l q kc ς ζ η μ H ω z i) (readMeasure I τ P ι) := by
  simp_rw [cost_eq_measured s K S]
  exact (hot_measured_integrable s K q H S sc hτ z).add
    (hot_spatial_integrable s K q H hτ (by linarith only [S.hw]) (SpinGrid.spin_unit w i)
      kc η μ (freeRate .d2 l) z)

lemma filtered_integrable (s : WSide R ζ I τ P ι κ) (K : Cells .d2 L R w) (l q : ℕ) (H : Region .d2 L)
    (S : SpinScales L R w ς ζ η kc) (sc : Scales I R ς ζ μ kc)
    (hτ : 0 < τ) (i : SpinGrid.Index w) (Y : Region .d2 L) :
    Integrable (fun ω => ∑ z ∈ Y.filter (fun z => (s.pair ω).eFull R η Iᶜ (K.large z)),
      cost s K l q kc ς ζ η μ H ω z i) (readMeasure I τ P ι) := by
  simp only [Finset.sum_filter]
  refine integrable_finsetSum _ fun z _ => ?_
  have h := (cost_integrable s K l q H S sc hτ z i).indicator
    (s.mPair.measurableSet_eFull R η Iᶜ (K.large z))
  refine h.congr (ae_of_all _ fun ω => ?_)
  simp only [Set.indicator,Set.mem_ofPred_eq]

theorem full_integrable (s : WSide R ζ I τ P ι κ) (K : Cells .d2 L R w) (l q : ℕ) (H : Region .d2 L)
    (S : SpinScales L R w ς ζ η kc) (sc : Scales I R ς ζ μ kc)
    (hτ : 0 < τ) (i : SpinGrid.Index w) :
    Integrable (fullCost s K l q kc ς ζ η μ H i) (readMeasure I τ P ι) :=
  filtered_integrable s K l q H S sc hτ i (activeBoxes K I)

/-! ### ForcedFullAllMean -/

/-- Mass times the actual signed hot price, with one spin for all active boxes. -/
def allCost (s : WSide R ζ I τ P ι κ) (K : Cells .d2 L R w) (l q kc : ℕ) (ς ζ η μ : ℝ) (H : Region .d2 L)
    (i : SpinGrid.Index w) (ω : ReadSpace I τ P ι) :=
  s.mass ω * ∑ z ∈ activeBoxes K I,
    FullKeepMany.hotPrice K l q kc ς ζ η μ (seaCap .d2 μ) (SpinGrid.spin w i) I H
      (s.pair ω) (s.dir ς kc ω) P z

theorem all_integrable (s : WSide R ζ I τ P ι κ) (K : Cells .d2 L R w) (l q : ℕ) (H : Region .d2 L)
    (S : SpinScales L R w ς ζ η kc) (sc : Scales I R ς ζ μ kc)
    (hτ : 0 < τ) (i : SpinGrid.Index w) :
    Integrable (allCost s K l q kc ς ζ η μ H i) (readMeasure I τ P ι) := by
  have he : allCost s K l q kc ς ζ η μ H i = fun ω =>
      ∑ z ∈ activeBoxes K I, cost s K l q kc ς ζ η μ H ω z i := by
    funext ω
    rw [allCost,Finset.mul_sum]
    rfl
  rw [he]
  exact integrable_finsetSum _ fun z _ => cost_integrable s K l q H S sc hτ z i

/-- The complementary filters use the original classification, including
originally full boxes forced into the enlarged non-full region. -/
lemma all_le_full_add (s : WSide R ζ I τ P ι κ) (g : FullKeepMany.Geometry K I P q l A)
    (sc : Scales I R ς ζ μ kc)
    (hη : η ≤ tolerance .d2 (ς/16) ζ) (cover : Covers R w q I (surfaceCubes .d2 q O))
    (hH : H ⊆ surfaceCubes .d2 q O) (h6 : 6*w*R ≤ q) (hsmall : (2*(l:ℝ)+6)*w ≤ R)
    (ω : ReadSpace I τ P ι) (i : SpinGrid.Index w) :
    allCost s K l q kc ς ζ η μ H i ω ≤
      fullCost s K l q kc ς ζ η μ H i ω +
        s.mass ω * ∑ t ∈ surfaceCubes .d2 q O, cubeBudget K q I η (ς/16) ζ A (s.pair ω) H t := by
  rw [allCost,← Finset.sum_filter_add_sum_filter_not (activeBoxes K I)
    (fun z => (s.pair ω).eFull R η Iᶜ (K.large z)),mul_add,Finset.mul_sum]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (nsqSide_nonneg _))
  exact FullKeepMany.hot_sum_le g sc (SpinGrid.spin_unit w i) (s.dir_unit ς kc ω)
    (seaCap_nonneg .d2 μ) (HotRegular.seaCap_le_sixty_four .d2 sc.close) s.nonempty hη
    cover hH h6 hsmall (Finset.Subset.refl _)

/-- At fixed reading only cold cubes can receive the bad sample.
The empty shell charge applies on both sides of the split. -/
theorem mean_all_le (s : WSide R ζ I τ P ι κ) (g : FullKeepMany.Geometry K I P q l A)
    (hq : 40*w*R ≤ (q:ℝ)) (hsmall : (2*(l:ℝ)+6)*w ≤ R)
    (S : SpinScales L R w ς ζ η kc) (sc : Scales I R ς ζ μ kc)
    (ht : ThickBoxes .d2 q Iᶜ) (hη : η ≤ tolerance .d2 (ς/16) ζ)
    (hb : HoleBound I R w ς ζ η μ kc) (hc : FullCharge.CellBounds L R w ς ζ η μ q kc)
    (loc : ExceptionMap.Localized R w q O I) (hH : H ⊆ surfaceCubes .d2 q O)
    (ω : ReadSpace I τ P ι) :
    (SpinGrid.law w).mean (fun i => allCost s K l q kc ς ζ η μ H i ω) ≤
      s.mass ω * ((∑ t ∈ H, hotSample K q I η A (s.pair ω) t) +
        ∑ t ∈ surfaceCubes .d2 q O \ H, FullCharge.sampleBudget K q I η (ς/16) ζ A (s.pair ω) t) := by
  have hr := zero_lt_one.trans_le S.hR
  have h6 : 6*w*R ≤ (q:ℝ) := by linarith only [hq,Nat.cast_nonneg (α := ℝ) q]
  have cover := covers_localized hr g.q_pos s.nonempty loc
  have h := (SpinGrid.law w).mean_le fun i _ =>
    all_le_full_add s g sc hη cover hH h6 hsmall ω i
  rw [Law.mean_add,Law.mean_const] at h
  have hf := mean_full_le s g hq S sc ht (tolerance_spec hη).1 hb hc loc ω H
  refine h.trans ((add_le_add hf le_rfl).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (all_budget_le hr (by linarith only [S.hw]) g.A_nonneg
    K I η (ς/16) ζ (s.pair ω) hH q) (nsqSide_nonneg _)

/-! ### ForcedFullAllIntegral -/

/-- One spin is shared by all cells and all exterior readings. The signed
integral includes the mass exactly once, including at zero-mass readings. -/
theorem mean_all_integral_le (s : WSide R ζ I τ P ι κ) (g : FullKeepMany.Geometry K I P q l A)
    (hq : 40*w*R ≤ (q:ℝ)) (hsmall : (2*(l:ℝ)+6)*w ≤ R)
    (S : SpinScales L R w ς ζ η kc) (sc : Scales I R ς ζ μ kc)
    (ht : ThickBoxes .d2 q Iᶜ) (hη : η ≤ tolerance .d2 (ς/16) ζ)
    (hb : HoleBound I R w ς ζ η μ kc) (hc : FullCharge.CellBounds L R w ς ζ η μ q kc)
    (loc : ExceptionMap.Localized R w q O I) (hH : H ⊆ surfaceCubes .d2 q O)
    (hτ : 0 < τ) :
    let ν := readMeasure I τ P ι
    (SpinGrid.law w).mean (fun i =>
      ∫ ω, s.mass ω * (∑ z ∈ activeBoxes K I,
        FullKeepMany.hotPrice K l q kc ς ζ η μ (seaCap .d2 μ) (SpinGrid.spin w i)
          I H (s.pair ω) (s.dir ς kc ω) P z) ∂ν) ≤
      (∑ t ∈ H, (totalHotFactor .d2 A * ((q:ℝ)/R)^(Dim.d2.toNat-1) +
        shellFactor .d2 A * cubeV ν s.mass K η q I s.pair t)) +
      ∑ t ∈ surfaceCubes .d2 q O \ H, (FullCharge.totalAreaFactor .d2 A / w * ((q:ℝ)/R)^(Dim.d2.toNat-1) +
        shellFactor .d2 A * cubeV ν s.mass K η q I s.pair t +
        FullCharge.totalBadFactor .d2 w (ς/16) ζ A * cubeB ν s.mass K η q I s.pair t) := by
  obtain ⟨hi,he⟩ := integral_all_budget s K hτ η (ς/16) ζ A q H (surfaceCubes .d2 q O \ H)
  exact (FullCharge.mean_integral_le (SpinGrid.law w) (allCost s K l q kc ς ζ η μ H) _
    (all_integrable s K l q H S sc hτ) hi
    (mean_all_le s g hq hsmall S sc ht hη hb hc loc hH)).trans_eq he

/-! ### ForcedFullAll -/

/-- The finite shared-spin mean commutes with reading integration even
for signed prices on a label space of possibly infinite measure. -/
theorem integral_mean_all (s : WSide R ζ I τ P ι κ) (K : Cells .d2 L R w)
    (l q : ℕ) (H : Region .d2 L) (S : SpinScales L R w ς ζ η kc)
    (sc : Scales I R ς ζ μ kc) (hτ : 0 < τ) :
    let f := allCost s K l q kc ς ζ η μ H
    let ν := readMeasure I τ P ι
    Integrable (fun ω => (SpinGrid.law w).mean fun i => f i ω) ν ∧
      (∫ ω, (SpinGrid.law w).mean (fun i => f i ω) ∂ν) =
        (SpinGrid.law w).mean (fun i => ∫ ω, f i ω ∂ν) := by
  intro f ν
  have hi (i : SpinGrid.Index w) (_ : i ∈ Finset.univ) :
      Integrable (fun ω => (SpinGrid.law w).weight i * f i ω) ν :=
    (all_integrable s K l q H S sc hτ i).const_mul _
  unfold Law.mean
  refine ⟨integrable_finsetSum Finset.univ hi,?_⟩
  rw [integral_finsetSum _ hi]
  simp only [integral_const_mul]

end ForcedFull

end SquareTJ.Wide.Cell
