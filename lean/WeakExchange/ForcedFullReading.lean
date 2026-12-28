-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ForcedFullSum
public import WeakExchange.FullChargeIntegral
import Mathlib

/-! # Integrability of the attenuated hole contribution -/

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

open HubbardCoexistence.Phys MeasureTheory Whitney
variable (s : Side I τ P ι κ)

def hotRetention (K : Cells d L R w) (q : ℕ) (η : ℝ) (H : Region d L)
    (ω : ReadSpace I τ P ι) :=
  hotKeepWeight K q I (s.nonfull K η ω) H

def marked (K : Cells d L R w) (q : ℕ) (η : ℝ) (H : Region d L)
    (ω : ReadSpace I τ P ι) :=
  hotNonFullRegion K q I (s.nonfull K η ω) H

lemma marked_meas (K : Cells d L R w) (q : ℕ) (η : ℝ) (H : Region d L) (x : Sites d L) :
    MeasurableSet {ω | x ∈ marked s K q η H ω} := by
  by_cases hx : x ∈ (hotForcedCells K q I H).biUnion K.box
  · simp [marked,hotNonFullRegion,hx]
  simpa only [marked,hotNonFullRegion,Finset.mem_union,hx,or_false] using s.mNonfull K η x

/-- Measurability uses actual amplitudes, so no measurable choice of
normalized Gram factor is needed. -/
lemma measurable_hot_vec (K : Cells d L R w) (q : ℕ) (H : Region d L) (hς : 0 < ς)
    (kc : ℕ) (η : ℝ) (hx : x ∈ Iᶜ) (i : κ) (a : TJConf ↥I) (Y : Finset ↥Iᶜ) (j : Fin 2) :
    Measurable fun ω : ReadSpace I τ P ι =>
      weightedG Iᶜ (whitneyKernel d L ς kc Iᶜ) (labelSpinor Iᶜ s.cell ω.2)
        (hotRetention s K q η H ω) (s.f ω i a) Y x j := by
  let t : ↥(JointState.layer I I) := ⟨x,Finset.mem_inter.mpr ⟨hx,hx⟩⟩
  have hm (y) : Measurable fun ω => hotRetention s K q η H ω y :=
    measurable_region_eval (s.mNonfull K η) (fun N => hotKeepWeight K q I N H y)
  have he (ω : ReadSpace I τ P ι) :
      modTexVec (hotRetention s K q η H ω) (s.T (JointState.layer I I) ς kc ω)
          (s.spin ς kc ω) (s.f ω i a) Y t =
        weightedG Iᶜ (whitneyKernel d L ς kc Iᶜ) (labelSpinor Iᶜ s.cell ω.2)
          (hotRetention s K q η H ω) (s.f ω i a) Y x :=
    modTexVec_eq_weightedG Finset.inter_subset_left (whitneySpin_spec s.nonempty hς kc s.cell ω.2)
      _ (fun _ _ _ => rfl) _ Y t
  simp_rw [← he]
  exact measurable_modTexVec (F := s.f) (readFock_measurable I s.cell s.wave)
    (s.mSpin ς kc) hm (s.mT (JointState.layer I I) ς kc) i a Y t j

lemma exterior_step (S : SpinScales d L R w ς ζ η kc)
    (hx : x ∈ away d (4*ζ*R) I) (hy : torusMaxDist x y ≤ 1) : y ∈ Iᶜ := by
  refine Finset.mem_compl.mpr fun h => ?_
  linarith only [(Finset.mem_filter.mp hx).2 y h,S.thick,
    (Nat.cast_le_one.mpr hy : (torusMaxDist x y:ℝ) ≤ 1)]

lemma measurable_hot_parts (K : Cells d L R w) (q : ℕ) (H : Region d L)
    (S : SpinScales d L R w ς ζ η kc) (z : Sites d L) :
    let Y := K.box z ∩ away d (4*ζ*R) I
    let φ := hotRetention s K q η H
    (Measurable fun ω => s.measuredGrad ς kc ω Y (φ ω) R) ∧
    (Measurable fun ω => s.measuredMass ς kc ω Y (φ ω)) := by
  intro Y φ
  have he (x) (hx : x ∈ Y) : x ∈ Iᶜ :=
    exterior_step S (Finset.mem_inter.mp hx).2 (by simp)
  constructor
  · unfold Side.measuredGrad exteriorPair sq2
    simp only [Pi.sub_apply]
    refine measurable_const.mul (Finset.measurable_sum _ fun a _ =>
      Finset.measurable_sum _ fun x hx => Finset.measurable_sum _ fun c _ =>
      Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun T _ =>
      Finset.measurable_sum _ fun j _ => ?_)
    have hy := exterior_step S (Finset.mem_inter.mp hx).2 (torusMaxDist_add_single_le_one x a)
    exact ((measurable_hot_vec s K q H S.hς kc η hy i c T j).sub
      (measurable_hot_vec s K q H S.hς kc η (he x hx) i c T j)).norm.pow_const _
  · unfold Side.measuredMass sq2
    refine Finset.measurable_sum _ fun x hx => Finset.measurable_sum _ fun c _ =>
      Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun T _ =>
      Finset.measurable_sum _ fun j _ => ?_
    exact (measurable_hot_vec s K q H S.hς kc η (he x hx) i c T j).norm.pow_const _

lemma measured_eq (K : Cells d L R w) (hr : 0 < R) (ς ζ μ : ℝ) (kc : ℕ)
    (z : Sites d L) (ω : ReadSpace I τ P ι) (φ : Sites d L → ℝ) :
    s.measuredPrice ς kc ω (K.box z ∩ away d (4*ζ*R) I) φ R μ =
      s.mass ω * cellHoleExcess K ζ μ I (factor ς kc I (s.pair ω)) φ z := by
  rw [Side.measuredPrice,s.measuredGrad_eq ς kc ω _ φ hr.le,s.measuredMass_eq,
    mul_left_comm μ,← mul_sub,normalized_eq]
  rfl

/-- The auxiliary value μ = -1 makes the two nonnegative pieces add.
The simple trace bound for the hot cutoff applies on the full away set. -/
theorem hot_measured_integrable (K : Cells d L R w) (q : ℕ) (H : Region d L)
    (S : SpinScales d L R w ς ζ η kc) (sc : Scales d L R ς ζ μ kc)
    (hτ : 0 < τ) (z : Sites d L) :
    Integrable (fun ω => s.measuredPrice ς kc ω (K.box z ∩ away d (4*ζ*R) I)
      (hotRetention s K q η H ω) R μ) (readMeasure I τ P ι) := by
  let Y := K.box z ∩ away d (4*ζ*R) I
  let φ := hotRetention s K q η H
  let G (ω) := s.measuredGrad ς kc ω Y (φ ω) R
  let M (ω) := s.measuredMass ς kc ω Y (φ ω)
  let C := hotSimpleConst d ς ζ 16 * ((K.large z ∩ Iᶜ).card:ℝ)
  have hr := zero_lt_one.trans_le S.hR
  have hw : 2 ≤ w := by linarith only [S.hw]
  have hn (ω) : 0 ≤ G ω ∧ 0 ≤ M ω := by
    unfold G M Side.measuredGrad Side.measuredMass exteriorPair sq2
    constructor <;> positivity
  have hb (ω) : G ω + M ω ≤ s.mass ω * C := by
    have hx := hot_cutoff hr hw K q I (s.nonfull K η ω) H
    have hle := nearHotCell_simple_hole_le (Lϑ := 16) sc.divides hw sc.hς sc.small sc.hζ
      sc.narrow sc.large (by norm_num : |(-1:ℝ)| ≤ 26) (by norm_num)
      textureCutoff_mem_Icc (fun _ hu => textureCutoff_eq_zero hu)
      abs_textureCutoff_sub_le sc.lower sc.upper K I (s.pair ω) z hx.range hx.step
    have he := measured_eq s K hr ς ζ (-1) kc z ω (φ ω)
    rw [Side.measuredPrice,neg_one_mul,sub_neg_eq_add] at he
    refine he.le.trans (mul_le_mul_of_nonneg_left (hle.trans ?_) (nsqSide_nonneg _))
    exact mul_le_mul_of_nonneg_left ((s.pair ω).localTrace_le_card _)
      (hotSimpleConst_nonneg d ς ζ 16)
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

end WeakExchange.ForcedFull
