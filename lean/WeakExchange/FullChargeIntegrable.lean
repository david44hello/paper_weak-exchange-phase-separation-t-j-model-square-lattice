-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullChargeReading
public import WeakExchange.FullChargeGeometry
import Mathlib

/-! # Integrability of the full-box sum and exterior bad samples -/

@[expose] public section
noncomputable section
namespace WeakExchange.FullCharge
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open HubbardTexture (sq2)
open scoped Classical

variable {d : Dim} {L q l kc : ℕ} [NeZero L] {R w A ς ζ η μ τ : ℝ}
  {K : Cells d L R w} {I : Region d L} {P : Finset (Region d L)}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {x z : Sites d L} {p : Pair d L} {u : Spinor}

open HubbardCoexistence.Phys MeasureTheory

/-- Continuous part of the spatial charge on one box. The last coordinate
records the number of sites in the free band inside this box. -/
def spatialPrice (K : Cells d L R w) (μ b : ℝ) (I : Region d L) (z : Sites d L)
    (Z : SeaFields d L × ℝ) : ℝ :=
  (exchangeDensity d.toNat * (∑ x ∈ slice I K z, (1-(Z.1.1 x)^2)) - b * Z.2) / R^d.toNat +
    seaCap d μ * (∑ a : Fin d.toNat, ∑ x ∈ slice I K z,
      let y := x + Pi.single a 1
      seaBondTerm d R w (Z.1.1 x) (Z.1.1 y) (Z.1.2 x) (Z.1.2 y)
        (4*w ≤ rescaledDist R I x ∧ 4*w ≤ rescaledDist R I y)) / R^d.toNat

lemma spatialPrice_continuous (K : Cells d L R w) (μ b : ℝ) (I : Region d L)
    (z : Sites d L) : Continuous (spatialPrice K μ b I z) := by
  unfold spatialPrice seaBondTerm vecNormSq
  simp only [Pi.sub_apply]
  fun_prop

variable (s : Side I τ P ι κ)

set_option maxHeartbeats 800000 in
/-- The probability mass supplies an integrable majorant even though the
unweighted space of labels need not have total mass one. -/
theorem spatial_integrable (K : Cells d L R w) (hτ : 0 < τ) (hw : 0 < w)
    (hς : 0 < ς) (hu : sq2 u = 1) (kc : ℕ) (η μ b : ℝ) (z : Sites d L) :
    Integrable (fun ω => s.mass ω *
      boxSpatial K μ b u I (s.nonfull K η ω) P (s.dir ς kc ω) z) (readMeasure I τ P ι) := by
  let D (N) := ((K.box z ∩ freeBand R w I N P).card : ℝ)
  let Z (ω) : SeaFields d L × ℝ :=
    ((s.sideFields R w ς kc u (s.nonfull K η) ω).1,D (s.nonfull K η ω))
  have hm : Measurable Z :=
    (s.mSideFields R w ς kc u (s.nonfull K η) (s.mNonfull K η) hw hς hu).fst.prodMk
      (measurable_region_eval (s.mNonfull K η) D)
  let S : Set (SeaFields d L × ℝ) :=
    (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1) ×ˢ
      Set.Icc (0:ℝ) (Fintype.card (Sites d L) : ℝ)
  have hmem (ω) : Z ω ∈ S :=
    ⟨(s.sideFields_mem R w ς kc u (s.nonfull K η) hς hu ω).1,
      Nat.cast_nonneg _,Nat.cast_le.mpr (Finset.card_le_univ _)⟩
  have hc : IsCompact S :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod isCompact_Icc
  have hf := spatialPrice_continuous K μ b I z
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  have hi := (s.normal hτ).1.mul_bdd (hf.measurable.comp hm).aestronglyMeasurable
    (ae_of_all _ fun ω => hM _ (hmem ω))
  refine hi.congr (ae_of_all _ fun ω => ?_)
  change s.mass ω * spatialPrice K μ b I z (Z ω) = _
  unfold spatialPrice Z Side.sideFields D boxSpatial sideBond
  rfl

theorem localCost_integrable (K : Cells d L R w) (H : SpinScales d L R w ς ζ η kc)
    (hτ : 0 < τ) (hζw : ζ*w ≤ 1/100) (hRζ : 2/ζ ≤ R) (hu : sq2 u = 1)
    (μ b : ℝ) (z : Sites d L) :
    Integrable (fun ω => s.localCost ς ζ μ η b kc u K ω z) (readMeasure I τ P ι) :=
  (measured_integrable s K H hτ hζw hRζ z μ).add
    (spatial_integrable s K hτ (by linarith only [H.hw]) H.hς hu kc η μ b z)

/-- The random full filter is measurable through the measured pair. -/
theorem full_integrable (K : Cells d L R w) (H : SpinScales d L R w ς ζ η kc)
    (hτ : 0 < τ) (hζw : ζ*w ≤ 1/100) (hRζ : 2/ζ ≤ R) (hu : sq2 u = 1)
    (μ b : ℝ) :
    Integrable (fun ω => ∑ z ∈ fullBoxes K η I (s.pair ω),
      s.localCost ς ζ μ η b kc u K ω z) (readMeasure I τ P ι) := by
  simp only [fullBoxes,Finset.sum_filter]
  refine integrable_finsetSum _ fun z _ => ?_
  have h := (localCost_integrable s K H hτ hζw hRζ hu μ b z).indicator
    (s.mPair.measurableSet_eFull R η Iᶜ (K.large z))
  refine h.congr (ae_of_all _ fun ω => ?_)
  simp only [Set.indicator,Set.mem_ofPred_eq]

theorem bad_integrable (K : Cells d L R w) (hτ : 0 < τ) (η : ℝ) (q : ℕ) (t : Sites d L) :
    Integrable (fun ω => s.mass ω * badSample K η q I (s.pair ω) t)
      (readMeasure I τ P ι) := by
  simp only [badSample,Finset.mul_sum]
  refine integrable_finsetSum _ fun z _ => ?_
  have ht := s.mPair.measurable_localTrace (K.large z ∩ Iᶜ)
  have he := s.mPair.measurableSet_eBad R η Iᶜ (K.large z)
  refine (s.normal hτ).1.mul_bdd
    ((measurable_const.add ht).ite he measurable_const).aestronglyMeasurable
    (c := 1 + ((K.large z ∩ Iᶜ).card:ℝ)) (ae_of_all _ fun ω => ?_)
  split
  · rw [Real.norm_of_nonneg (add_nonneg zero_le_one ((s.pair ω).localTrace_nonneg _))]
    exact add_le_add le_rfl ((s.pair ω).localTrace_le_card _)
  · rw [norm_zero]
    positivity

end WeakExchange.FullCharge
