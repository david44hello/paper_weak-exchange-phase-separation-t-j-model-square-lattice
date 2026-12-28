-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.HotRegular
public import WeakExchange.Types
import Mathlib

/-! # Integrability of the local measured price over exterior readings -/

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

open HubbardCoexistence.Phys MeasureTheory Whitney

variable (s : Side I τ P ι κ)

/-- Represent a single exterior site on the layer obtained by taking
the same interior twice. This gives measurability in the actual amplitudes,
without needing to choose a measurable Gram factor. -/
lemma measurable_retained (K : Cells d L R w) (hς : 0 < ς) (kc : ℕ) (η : ℝ)
    (hx : x ∈ Iᶜ) (i : κ) (a : TJConf ↥I) (Y : Finset ↥Iᶜ) (j : Fin 2) :
    Measurable fun ω : ReadSpace I τ P ι =>
      weightedG Iᶜ (whitneyKernel d L ς kc Iᶜ) (labelSpinor Iᶜ s.cell ω.2)
        (s.retention K η ω) (s.f ω i a) Y x j := by
  let t : ↥(layer I I) := ⟨x,Finset.mem_inter.mpr ⟨hx,hx⟩⟩
  have hm (y) : Measurable fun ω => s.retention K η ω y :=
    measurable_region_eval (s.mNonfull K η) (fun N => keepWeight R w I N y)
  have he (ω : ReadSpace I τ P ι) :
      modTexVec (s.retention K η ω) (s.T (layer I I) ς kc ω) (s.spin ς kc ω)
          (s.f ω i a) Y t =
        weightedG Iᶜ (whitneyKernel d L ς kc Iᶜ) (labelSpinor Iᶜ s.cell ω.2)
          (s.retention K η ω) (s.f ω i a) Y x :=
    modTexVec_eq_weightedG Finset.inter_subset_left (whitneySpin_spec s.nonempty hς kc s.cell ω.2)
      _ (fun _ _ _ => rfl) _ Y t
  simp_rw [← he]
  exact measurable_modTexVec (F := s.f) (readFock_measurable I s.cell s.wave)
    (s.mSpin ς kc) hm (s.mT (layer I I) ς kc) i a Y t j

lemma forward_exterior (H : SpinScales d L R w ς ζ η kc) (hi : I.Nonempty)
    (hx : x ∈ deepSites R w ζ I) (a : Fin d.toNat) : x + Pi.single a 1 ∈ Iᶜ := by
  have ha := deep_away hi (zero_lt_one.trans_le H.hR) hx
  rw [compl_compl] at ha
  refine Finset.mem_compl.mpr fun h => ?_
  have hdist := (Finset.mem_filter.mp ha).2 _ h
  have hstep : (torusMaxDist x (x + Pi.single a 1) : ℝ) ≤ 1 := by
    exact_mod_cast torusMaxDist_add_single_le_one x a
  linarith only [hdist,hstep,H.thick]

lemma measurable_parts (K : Cells d L R w) (H : SpinScales d L R w ς ζ η kc)
    (z : Sites d L) :
    let Y := K.box z ∩ deepSites R w ζ I
    (Measurable fun ω => s.measuredGrad ς kc ω Y (s.retention K η ω) R) ∧
    (Measurable fun ω => s.measuredMass ς kc ω Y (s.retention K η ω)) := by
  intro Y
  constructor
  · unfold Side.measuredGrad exteriorPair sq2
    simp only [Pi.sub_apply]
    refine measurable_const.mul (Finset.measurable_sum _ fun a _ =>
      Finset.measurable_sum _ fun x hx => Finset.measurable_sum _ fun c _ =>
      Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun T _ =>
      Finset.measurable_sum _ fun j _ => ?_)
    have hd := (Finset.mem_inter.mp hx).2
    exact ((measurable_retained s K H.hς kc η (forward_exterior H s.nonempty hd a) i c T j).sub
      (measurable_retained s K H.hς kc η (Finset.mem_filter.mp hd).1 i c T j)).norm.pow_const _
  · unfold Side.measuredMass sq2
    refine Finset.measurable_sum _ fun x hx => Finset.measurable_sum _ fun c _ =>
      Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun T _ =>
      Finset.measurable_sum _ fun j _ => ?_
    have hd := (Finset.mem_inter.mp hx).2
    exact (measurable_retained s K H.hς kc η (Finset.mem_filter.mp hd).1 i c T j).norm.pow_const _

/-- The auxiliary chemical potential -1 bounds the sum of two nonnegative
quantities. Both are integrable separately, hence so is every signed price. -/
theorem measured_integrable (K : Cells d L R w) (H : SpinScales d L R w ς ζ η kc)
    (hτ : 0 < τ) (hζw : ζ*w ≤ 1/100) (hRζ : 2/ζ ≤ R) (z : Sites d L) (μ : ℝ) :
    Integrable (fun ω => s.measuredPrice ς kc ω (K.box z ∩ deepSites R w ζ I)
      (s.retention K η ω) R μ) (readMeasure I τ P ι) := by
  have hr := zero_lt_one.trans_le H.hR
  have hw : 0 < w := by linarith only [H.hw]
  have hc := mul_pos H.hζ hw
  have hz : ζ*w/w = ζ := mul_div_cancel_right₀ ζ hw.ne'
  let Y := K.box z ∩ deepSites R w ζ I
  let G (ω) := s.measuredGrad ς kc ω Y (s.retention K η ω) R
  let M (ω) := s.measuredMass ς kc ω Y (s.retention K η ω)
  let C := smoothCellConst d w ς (ζ*w) * ((K.large z ∩ Iᶜ).card:ℝ)
  have hn (ω) : 0 ≤ G ω ∧ 0 ≤ M ω := by
    unfold G M Side.measuredGrad Side.measuredMass exteriorPair sq2
    constructor <;> positivity
  have hb (ω) : G ω + M ω ≤ s.mass ω * C := by
    have hy : Y ⊆ K.box z ∩ away d (4*ζ*R) (Iᶜ)ᶜ :=
      Finset.inter_subset_inter_left (deep_away s.nonempty hr)
    have h := s.arbitrary_measured_price (by linarith only [H.hw]) H.hς H.small.le hc hζw
      (by rwa [hz]) (by norm_num : |(-1:ℝ)| ≤ 26) H.divides (by rw [hz]; exact H.lower)
      (by rw [hz]; exact H.upper) K ω z (Y := Y) (by rwa [hz]) η
    rw [Side.measuredPrice,neg_one_mul,sub_neg_eq_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((s.pair ω).localTrace_le_card _)
        (smoothCellConst_pos d hw H.hς hc).le) (nsqSide_nonneg _))
  have hi := (s.normal hτ).1.mul_const C
  obtain ⟨hg,hm⟩ := measurable_parts s K H z
  have hig : Integrable G (readMeasure I τ P ι) :=
    hi.mono' hg.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hn ω).1]
      exact (le_add_of_nonneg_right (hn ω).2).trans (hb ω))
  have him : Integrable M (readMeasure I τ P ι) :=
    hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hn ω).2]
      exact (le_add_of_nonneg_left (hn ω).1).trans (hb ω))
  exact hig.sub (him.const_mul μ)

end WeakExchange.FullCharge
