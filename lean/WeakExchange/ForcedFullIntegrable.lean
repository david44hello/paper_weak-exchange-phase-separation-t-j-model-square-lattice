-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ForcedFullReading
import Mathlib

/-! # The measured local cost and integration of the full-cell filter -/

@[expose] public section
noncomputable section
namespace WeakExchange.ForcedFull
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes FullKeepMany
open HubbardTexture (sq2)
open scoped Classical

variable {d : Dim} {L q l kc : ℕ} [NeZero L] {R w A ρ ζ ς η μ τ : ℝ}
  {K : Cells d L R w} {I N H : Region d L} {P : Finset (Region d L)}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {n : Sites d L → Fin 3 → ℝ} {u : Spinor} {x y z : Sites d L} {p : Pair d L}

open HubbardCoexistence.Phys MeasureTheory
variable (s : Side I τ P ι κ)

/-- The true hot retention vanishes beyond the deep band, including the
forward endpoint of each bond starting there. -/
lemma measured_deep_eq (K : Cells d L R w) (S : SpinScales d L R w ς ζ η kc)
    (z : Sites d L) (ω : ReadSpace I τ P ι) (μ : ℝ)
    {φ : Sites d L → ℝ} (c : Cutoff R w I N φ) :
    s.measuredPrice ς kc ω (K.box z ∩ deepSites R w ζ I) φ R μ =
      s.measuredPrice ς kc ω (K.box z ∩ away d (4*ζ*R) I) φ R μ := by
  have hr := zero_lt_one.trans_le S.hR
  have hw : 0 < w := by linarith only [S.hw]
  let D := K.box z ∩ deepSites R w ζ I
  let Y := K.box z ∩ away d (4*ζ*R) I
  have hs : D ⊆ Y := Finset.inter_subset_inter_left (by
    simpa only [compl_compl] using deep_away (w := w) (ζ := ζ) s.nonempty hr)
  have hz (y : Sites d L) (hy : 2*w ≤ rescaledDist R I y) : φ y = 0 :=
    le_antisymm ((c.dominated y).trans_eq (keepWeight_of_two_w_le hw N hy)) (c.range y).1
  have hv (x) (hx : x ∈ Y) (ho : x ∉ D) :
      φ x = 0 ∧ ∀ a : Fin d.toNat, φ (x + Pi.single a 1) = 0 := by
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
  rw [Side.measuredPrice,s.measuredGrad_eq ς kc ω D φ hr.le,s.measuredMass_eq,
    mul_left_comm μ,← mul_sub,measured_eq s K hr,normalized_eq]
  exact congrArg (s.mass ω * ·)
    (HotRegular.smoothedGradEnergy_sub_smoothedMass_subset hs φ _ hv)

/-- Identity for the two terms of the hot analogue of Side.localCost. -/
theorem cost_eq_measured (K : Cells d L R w) (S : SpinScales d L R w ς ζ η kc)
    (l q : ℕ) (μ : ℝ) (H : Region d L) (ω : ReadSpace I τ P ι)
    (z : Sites d L) (i : SpinGrid.Index w) :
    cost s K l q kc ς ζ η μ H ω z i =
      s.measuredPrice ς kc ω (K.box z ∩ away d (4*ζ*R) I) (hotRetention s K q η H ω) R μ +
      s.mass ω * boxSpatial K μ (freeRate d l) (SpinGrid.spin w i) I
        (marked s K q η H ω) P (s.dir ς kc ω) z := by
  have hw : 2 ≤ w := by linarith only [S.hw]
  rw [measured_eq s K (zero_lt_one.trans_le S.hR),
    HotRegular.boxSpatial_eq_cellSeaExcess_add_cellExchangeExcess S.hR hw K l μ
      (SpinGrid.spin_unit w i) I _ P (s.dir_unit S.hς kc ω) z]
  unfold hotRetention marked
  rw [HotRegular.nonfull_eq_origNonFullRegion,← mul_add,← add_assoc]
  rfl

theorem cost_eq_deep (K : Cells d L R w) (S : SpinScales d L R w ς ζ η kc)
    (l q : ℕ) (μ : ℝ) (H : Region d L) (ω : ReadSpace I τ P ι)
    (z : Sites d L) (i : SpinGrid.Index w) :
    cost s K l q kc ς ζ η μ H ω z i =
      s.measuredPrice ς kc ω (K.box z ∩ deepSites R w ζ I) (hotRetention s K q η H ω) R μ +
      s.mass ω * boxSpatial K μ (freeRate d l) (SpinGrid.spin w i) I
        (marked s K q η H ω) P (s.dir ς kc ω) z := by
  have c : Cutoff R w I (marked s K q η H ω) (hotRetention s K q η H ω) :=
    hot_cutoff (zero_lt_one.trans_le S.hR) (by linarith only [S.hw]) K q I (s.nonfull K η ω) H
  rw [measured_deep_eq s K S z ω μ c,cost_eq_measured s K S]

set_option maxHeartbeats 800000 in
lemma hot_spatial_integrable (K : Cells d L R w) (q : ℕ) (H : Region d L)
    (hτ : 0 < τ) (hw : 0 < w) (hς : 0 < ς) (hu : sq2 u = 1)
    (kc : ℕ) (η μ b : ℝ) (z : Sites d L) :
    Integrable (fun ω => s.mass ω *
      boxSpatial K μ b u I (marked s K q η H ω) P (s.dir ς kc ω) z) (readMeasure I τ P ι) := by
  let N := marked s K q η H
  let D (M) := ((K.box z ∩ freeBand R w I M P).card : ℝ)
  let Z (ω) : SeaFields d L × ℝ :=
    ((s.sideFields R w ς kc u N ω).1,D (N ω))
  have hn := marked_meas s K q η H
  have hm : Measurable Z :=
    (s.mSideFields R w ς kc u N hn hw hς hu).fst.prodMk (measurable_region_eval hn D)
  let B : Set (SeaFields d L × ℝ) :=
    (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1) ×ˢ
      Set.Icc (0:ℝ) (Fintype.card (Sites d L) : ℝ)
  have hmem (ω) : Z ω ∈ B :=
    ⟨(s.sideFields_mem R w ς kc u N hς hu ω).1,
      Nat.cast_nonneg _,Nat.cast_le.mpr (Finset.card_le_univ _)⟩
  have hc : IsCompact B :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod isCompact_Icc
  have hf := FullCharge.spatialPrice_continuous K μ b I z
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  have hi := (s.normal hτ).1.mul_bdd (hf.measurable.comp hm).aestronglyMeasurable
    (ae_of_all _ fun ω => hM _ (hmem ω))
  refine hi.congr (ae_of_all _ fun ω => ?_)
  change s.mass ω * FullCharge.spatialPrice K μ b I z (Z ω) = _
  unfold FullCharge.spatialPrice Z Side.sideFields D boxSpatial sideBond
  rfl

theorem cost_integrable (K : Cells d L R w) (l q : ℕ) (H : Region d L)
    (S : SpinScales d L R w ς ζ η kc) (sc : Scales d L R ς ζ μ kc)
    (hτ : 0 < τ) (z : Sites d L) (i : SpinGrid.Index w) :
    Integrable (fun ω => cost s K l q kc ς ζ η μ H ω z i) (readMeasure I τ P ι) := by
  simp_rw [cost_eq_measured s K S]
  exact (hot_measured_integrable s K q H S sc hτ z).add
    (hot_spatial_integrable s K q H hτ (by linarith only [S.hw]) S.hς (SpinGrid.spin_unit w i)
      kc η μ (freeRate d l) z)

lemma filtered_integrable (K : Cells d L R w) (l q : ℕ) (H : Region d L)
    (S : SpinScales d L R w ς ζ η kc) (sc : Scales d L R ς ζ μ kc)
    (hτ : 0 < τ) (i : SpinGrid.Index w) (Y : Region d L) :
    Integrable (fun ω => ∑ z ∈ Y.filter (fun z => (s.pair ω).eFull R η Iᶜ (K.large z)),
      cost s K l q kc ς ζ η μ H ω z i) (readMeasure I τ P ι) := by
  simp only [Finset.sum_filter]
  refine integrable_finsetSum _ fun z _ => ?_
  have h := (cost_integrable s K l q H S sc hτ z i).indicator
    (s.mPair.measurableSet_eFull R η Iᶜ (K.large z))
  refine h.congr (ae_of_all _ fun ω => ?_)
  simp only [Set.indicator,Set.mem_ofPred_eq]

theorem full_integrable (K : Cells d L R w) (l q : ℕ) (H : Region d L)
    (S : SpinScales d L R w ς ζ η kc) (sc : Scales d L R ς ζ μ kc)
    (hτ : 0 < τ) (i : SpinGrid.Index w) :
    Integrable (fullCost s K l q kc ς ζ η μ H i) (readMeasure I τ P ι) :=
  filtered_integrable s K l q H S sc hτ i (activeBoxes K I)

end WeakExchange.ForcedFull
