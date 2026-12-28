-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideCellHole2D
import Mathlib

/-!
# Integrability over the exterior labels, wide window (`SquareTJ.WideCellRead2D`)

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

local instance instDecidableEqSitesWideCellRead2D {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L q l kc : ℕ} [NeZero L] {R w A ρ ζ ς η μ τ : ℝ}
  {K : Cells .d2 L R w} {I N H O Q J J' : Region .d2 L} {P : Finset (Region .d2 L)}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {n : Sites .d2 L → Fin 3 → ℝ} {φ : Sites .d2 L → ℝ} {u : Spinor} {x y z t : Sites .d2 L} {p : Pair .d2 L}

namespace FullCharge
open WeakExchange.FullCharge

/-! ### FullChargeReading -/

/-- Represent a single exterior site on the layer obtained by taking
the same interior twice. This gives measurability in the actual amplitudes,
without needing to choose a measurable Gram factor. -/
lemma measurable_retained (s : WSide R ζ I τ P ι κ) (K : Cells .d2 L R w) (kc : ℕ) (η : ℝ)
    (hx : x ∈ Iᶜ) (i : κ) (a : TJConf ↥I) (Y : Finset ↥Iᶜ) (j : Fin 2) :
    Measurable fun ω : ReadSpace I τ P ι =>
      wideWeightedG Iᶜ ς kc (wideRadius2D ς ζ R I) (labelSpinor Iᶜ s.cell ω.2)
        (s.retention K η ω) (s.f ω i a) Y x j := by
  let t : ↥(layer I I) := ⟨x,Finset.mem_inter.mpr ⟨hx,hx⟩⟩
  have hm (y) : Measurable fun ω => s.retention K η ω y :=
    measurable_region_eval (s.mNonfull K η) (fun N => keepWeight R w I N y)
  have he (ω : ReadSpace I τ P ι) :
      modTexVec (s.retention K η ω) (s.T (layer I I) ς kc ω) (s.spin ς kc ω)
          (s.f ω i a) Y t =
        wideWeightedG Iᶜ ς kc (wideRadius2D ς ζ R I) (labelSpinor Iᶜ s.cell ω.2)
          (s.retention K η ω) (s.f ω i a) Y x :=
    modTexVec_wide_eq_wideWeightedG Finset.inter_subset_left ς kc (wideRadius2D ς ζ R I)
      (labelSpinor Iᶜ s.cell ω.2) _ (fun _ _ _ => rfl) _ Y t
  simp_rw [← he]
  exact measurable_modTexVec (F := s.f) (readFock_measurable I s.cell s.wave)
    (s.mSpin ς kc) hm (s.mT (layer I I) ς kc) i a Y t j

lemma forward_exterior (H : SpinScales L R w ς ζ η kc) (hi : I.Nonempty)
    (hx : x ∈ deepSites R w ζ I) (a : Fin Dim.d2.toNat) : x + Pi.single a 1 ∈ Iᶜ := by
  have ha := deep_away hi (zero_lt_one.trans_le H.hR) hx
  rw [compl_compl] at ha
  refine Finset.mem_compl.mpr fun h => ?_
  have hdist := (Finset.mem_filter.mp ha).2 _ h
  have hstep : (torusMaxDist x (x + Pi.single a 1) : ℝ) ≤ 1 := by
    exact_mod_cast torusMaxDist_add_single_le_one x a
  linarith only [hdist,hstep,H.thick]

lemma measurable_parts (s : WSide R ζ I τ P ι κ) (K : Cells .d2 L R w) (H : SpinScales L R w ς ζ η kc)
    (z : Sites .d2 L) :
    let Y := K.box z ∩ deepSites R w ζ I
    (Measurable fun ω => s.measuredGrad ς kc ω Y (s.retention K η ω)) ∧
    (Measurable fun ω => s.measuredMass ς kc ω Y (s.retention K η ω)) := by
  intro Y
  constructor
  · unfold WSide.measuredGrad sideWideMeasuredGrad wideExteriorPair sq2
    simp only [Pi.sub_apply]
    refine measurable_const.mul (Finset.measurable_sum _ fun a _ =>
      Finset.measurable_sum _ fun x hx => Finset.measurable_sum _ fun c _ =>
      Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun T _ =>
      Finset.measurable_sum _ fun j _ => ?_)
    have hd := (Finset.mem_inter.mp hx).2
    exact ((measurable_retained s K kc η (forward_exterior H s.nonempty hd a) i c T j).sub
      (measurable_retained s K kc η (Finset.mem_filter.mp hd).1 i c T j)).norm.pow_const _
  · unfold WSide.measuredMass sideWideMeasuredMass sq2
    refine Finset.measurable_sum _ fun x hx => Finset.measurable_sum _ fun c _ =>
      Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun T _ =>
      Finset.measurable_sum _ fun j _ => ?_
    have hd := (Finset.mem_inter.mp hx).2
    exact (measurable_retained s K kc η (Finset.mem_filter.mp hd).1 i c T j).norm.pow_const _


/-- Every signed measured price on the deep part of a box is integrable. -/
theorem measured_integrable (s : WSide R ζ I τ P ι κ) (K : Cells .d2 L R w)
    (H : SpinScales L R w ς ζ η kc) (hτ : 0 < τ) (hζw : ζ*w ≤ 1/100) (hRζ : 2/ζ ≤ R)
    (z : Sites .d2 L) (μ : ℝ) :
    Integrable (fun ω => s.measuredPrice ς kc ω (K.box z ∩ deepSites R w ζ I)
      (s.retention K η ω) μ) (readMeasure I τ P ι) := by
  have hr := zero_lt_one.trans_le H.hR
  have hw : 2 ≤ w := by linarith only [H.hw]
  let Y := K.box z ∩ deepSites R w ζ I
  let G (ω) := s.measuredGrad ς kc ω Y (s.retention K η ω)
  let M (ω) := s.measuredMass ς kc ω Y (s.retention K η ω)
  let C := hotSimpleConst .d2 (ς/16) ζ 16 * ((K.large z ∩ Iᶜ).card:ℝ)
  have hn (ω) : 0 ≤ G ω ∧ 0 ≤ M ω := by
    unfold G M WSide.measuredGrad WSide.measuredMass sideWideMeasuredGrad sideWideMeasuredMass
      wideExteriorPair sq2
    constructor <;> positivity
  have hb (ω) : G ω + M ω ≤ s.mass ω * C := by
    have he := measuredPrice_deepSites_eq (μ := -1) (ς := ς) (η := η) s H.hR (by linarith) H.hζ kc K ω z
    have hle := hole_simple_le (μ := -1) s.nonempty hw H.hς H.small.le H.hζ
      (by linarith only [hζw,mul_le_mul_of_nonneg_left H.hw H.hζ.le]) hRζ H.hr4 H.hL_r H.hϱ
      (by norm_num) H.divides H.lower H.upper K z (s.pair ω)
      (FullKeepMany.ordinary_cutoff hr hw I (s.nonfull K η ω))
    change G ω - (-1) * M ω = _ at he
    rw [neg_one_mul,sub_neg_eq_add] at he
    refine he.le.trans (mul_le_mul_of_nonneg_left (hle.trans ?_) (nsqSide_nonneg _))
    exact mul_le_mul_of_nonneg_left ((s.pair ω).localTrace_le_card _)
      (hotSimpleConst_nonneg .d2 (ς/16) ζ 16)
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

/-! ### FullChargeRows -/

omit [Fintype ι] [DecidableEq ι] in
lemma spin_entry (s : WSide R ζ I τ P ι κ) (ς : ℝ) (kc : ℕ) (ω : ReadSpace I τ P ι) (x : Sites .d2 L)
    (j : Fin 2) : ‖s.spin ς kc ω x j‖ ≤ 1 := by
  have hh : ‖s.spin ς kc ω x j‖^2 ≤ 1 :=
    (Finset.single_le_sum (f := fun k => ‖s.spin ς kc ω x k‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq (s.spin_unit ς kc ω x)
  nlinarith only [hh]

/-- A bounded cutoff followed by a Whitney contraction preserves
square integrability of each annihilation amplitude. -/
lemma mod_L2 (s : WSide R ζ I τ P ι κ) (hτ : 0 < τ) (hd : 2^kc ∣ L) {J J' : Region .d2 L}
    (he : layer J J' ⊆ Iᶜ) {φ : ReadSpace I τ P ι → Sites .d2 L → ℝ}
    (hm : ∀ x, Measurable fun ω => φ ω x) (hb : ∀ ω x, φ ω x ∈ Set.Icc (0:ℝ) 1)
    (i : κ) (a : TJConf ↥I) (Y : Finset ↥Iᶜ) (x : ↥(layer J J')) (j : Fin 2) :
    MemLp (fun ω => modTexVec (φ ω) (s.T (layer J J') ς kc ω) (s.spin ς kc ω)
      (s.f ω i a) Y x j) 2 (readMeasure I τ P ι) := by
  have ht : MemLp (fun ω => ∑ y,
      s.T (layer J J') ς kc ω x y * annihilate y (s.f ω i a) Y) 2 (readMeasure I τ P ι) :=
    memLp_finsetSum _ fun y _ => mul_L2 (s.mT _ ς kc x y)
      (fun ω => contraction_entry (s.contraction he ς hd ω) x y) (ann_L2 s hτ i a y Y)
  have hφ (ω) : ‖(φ ω x.val : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (hb ω x.val).1]
    exact (hb ω x.val).2
  have hv := mul_L2 (Complex.continuous_ofReal.measurable.comp (hm x.val)) hφ ht
  simp only [modTexVec,Pi.smul_apply,smul_eq_mul,Pi.star_apply,Complex.star_def]
  simp_rw [mul_comm _ (conj (s.spin ς kc _ x.val j))]
  exact mul_L2 (Complex.continuous_conj.measurable.comp (s.mSpin ς kc _ j))
    (fun ω => by simpa using spin_entry s ς kc ω x.val j) hv


omit [Fintype ι] [DecidableEq ι] in
lemma mult_entry (s : WSide R ζ I τ P ι κ) (ς : ℝ) (ω : ReadSpace I τ P ι) (x : Sites .d2 L) :
    ‖s.mult ς ω x‖ ≤ 1 :=
  wideBoundaryMult_norm_le_one Iᶜ (wideRadius2D ς ζ R I) (labelSpinor_unit Iᶜ s.cell ω.2) x

lemma boundary_integrable (s : WSide R ζ I τ P ι κ) (hτ : 0 < τ) (kc : ℕ) :
    Integrable (fun ω => scaledBoundarySum (s.f ω) (s.spin ς kc ω) (s.mult ς ω))
      (readMeasure I τ P ι) := by
  unfold scaledBoundarySum
  refine integrable_finsetSum _ fun e he => ?_
  have hm := Finset.mem_product.mp (Finset.mem_filter.mp he).1
  simp only [dite_eq_left hm]
  let x : ↥I := ⟨e.1,hm.1⟩
  let y : ↥Iᶜ := ⟨e.2,hm.2⟩
  refine integrable_finsetSum _ fun i _ => ?_
  have heq (ω : ReadSpace I τ P ι) := crossCost_eq (s.spin ς kc ω e.2)
    (WSide.spin_unit s ς kc ω e.2) (s.mult ς ω e.2) x y (s.f ω i)
  refine Integrable.congr ?_ (ae_of_all _ fun ω => (heq ω).symm)
  refine integrable_finsetSum _ fun a _ => ?_
  by_cases ha : a x = none
  · simp only [ite_eq_left ha]
    refine Integrable.add ?_ ?_
    · unfold crossSquares
      refine integrable_finsetSum _ fun Y _ => ?_
      by_cases hY : y ∈ Y
      · simp only [ite_eq_left hY]
        exact sq_integrable (read_L2 s hτ i a Y)
      simp only [ite_eq_right hY,PiLp.smul_apply,smul_eq_mul]
      refine integrable_finsetSum _ fun j _ => ?_
      exact sq_integrable (((mul_L2 (WSide.mMult s ς e.2) (fun ω => mult_entry s ς ω e.2)
        (ann_L2 s hτ i (Function.update a x (some j)) y Y)).const_mul
          ((-1:ℂ)^((holes a).erase x).card)).sub
        (mul_L2 (WSide.mSpin s ς kc e.2 j) (fun ω => spin_entry s ς kc ω _ _)
          ((read_L2 s hτ i a Y).const_mul (jwSign x ((holes a).erase x) : ℂ))))
    · simp only [PiLp.norm_sq_eq_of_L2,PiLp.smul_apply,smul_eq_mul]
      exact integrable_finsetSum _ fun Y _ => sq_integrable
        (mul_L2 (WSide.mMult s ς e.2) (fun ω => mult_entry s ς ω e.2) (ann_L2 s hτ i a y Y))
  simp only [ite_eq_right ha]
  exact integrable_zero _ _ _

/-! ### FullChargeStrip -/

/-- Square integrability of the physical exterior spin amplitudes. -/
lemma weighted_L2 (s : WSide R ζ I τ P ι κ) (hτ : 0 < τ) (hd : 2^kc ∣ L)
    {φ : ReadSpace I τ P ι → Sites .d2 L → ℝ}
    (hm : ∀ x, Measurable fun ω => φ ω x) (hb : ∀ ω x, φ ω x ∈ Set.Icc (0:ℝ) 1)
    (i : κ) (a : TJConf ↥I) (Y : Finset ↥Iᶜ) (hx : x ∈ Iᶜ) (j : Fin 2) :
    MemLp (fun ω => wideWeightedG Iᶜ ς kc (wideRadius2D ς ζ R I) (labelSpinor Iᶜ s.cell ω.2)
      (φ ω) (s.f ω i a) Y x j) 2 (readMeasure I τ P ι) := by
  let t : ↥(layer I I) := ⟨x,Finset.mem_inter.mpr ⟨hx,hx⟩⟩
  have he (ω : ReadSpace I τ P ι) :
      modTexVec (φ ω) (s.T (layer I I) ς kc ω) (s.spin ς kc ω) (s.f ω i a) Y t =
        wideWeightedG Iᶜ ς kc (wideRadius2D ς ζ R I) (labelSpinor Iᶜ s.cell ω.2)
          (φ ω) (s.f ω i a) Y x :=
    modTexVec_wide_eq_wideWeightedG Finset.inter_subset_left ς kc (wideRadius2D ς ζ R I)
      (labelSpinor Iᶜ s.cell ω.2) _ (fun _ _ _ => rfl) _ Y t
  simp_rw [← he]
  exact mod_L2 s hτ hd Finset.inter_subset_left hm hb i a Y t j

lemma bond_integrable (s : WSide R ζ I τ P ι κ) (hτ : 0 < τ) (hd : 2^kc ∣ L)
    {φ : ReadSpace I τ P ι → Sites .d2 L → ℝ}
    (hm : ∀ x, Measurable fun ω => φ ω x) (hb : ∀ ω x, φ ω x ∈ Set.Icc (0:ℝ) 1)
    {e : Sites .d2 L × Sites .d2 L} (he : e ∈ bonds .d2 L Iᶜ) :
    Integrable (fun ω => wideExteriorPair I ς kc (wideRadius2D ς ζ R I)
      (labelSpinor Iᶜ s.cell ω.2) (φ ω) (s.f ω) e.1 e.2) (readMeasure I τ P ι) := by
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp (Finset.mem_filter.mp he).1
  unfold wideExteriorPair sq2
  simp only [Pi.sub_apply]
  refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun Y _ => integrable_finsetSum _ fun j _ => ?_
  exact sq_integrable ((weighted_L2 s hτ hd hm hb i a Y hy j).sub
    (weighted_L2 s hτ hd hm hb i a Y hx j))

theorem strip_integrable (s : WSide R ζ I τ P ι κ) (hτ : 0 < τ) (hd : 2^kc ∣ L) :
    Integrable (s.strip ς kc) (readMeasure I τ P ι) := by
  unfold WSide.strip sideWideStrip
  refine Integrable.add (integrable_finsetSum _ fun e he => ?_) (boundary_integrable s hτ kc)
  exact bond_integrable s hτ hd (φ := fun _ _ => 1) (fun _ => measurable_const)
    (fun _ _ => ⟨zero_le_one,le_rfl⟩) (Finset.mem_filter.mp he).1

theorem charge_integrable (s : WSide R ζ I τ P ι κ) (hτ : 0 < τ) (hd : 2^kc ∣ L) (w : ℝ) :
    Integrable (sideWideCharge s R w ς ζ kc) (readMeasure I τ P ι) := by
  unfold sideWideCharge wideExteriorEnergy
  refine Integrable.add (Integrable.div_const (integrable_finsetSum _ fun e he => ?_) _)
    (boundary_integrable s hτ kc)
  exact bond_integrable s hτ hd (s.mKeep R w) (keep_mem s R w) he

theorem count_integrable (s : WSide R ζ I τ P ι κ) (hτ : 0 < τ) (hd : 2^kc ∣ L) (w : ℝ)
    {J J' : Region .d2 L} (he : layer J J' ⊆ Iᶜ) :
    Integrable (sideWideCount s J J' R w ς ζ kc) (readMeasure I τ P ι) := by
  unfold sideWideCount sideWideChannelCount sq2
  refine integrable_finsetSum _ fun z _ => integrable_finsetSum _ fun a _ =>
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun Y _ =>
    integrable_finsetSum _ fun j _ => ?_
  exact sq_integrable (mod_L2 s hτ hd he (s.mKeep R w) (keep_mem s R w) i a Y z j)

/-- The total signed side price is integrable on its own reading space.
This requires no assumptions on the wave used for the opposite side. -/
theorem cost_integrable (s : WSide R ζ I τ P ι κ) (K : Cells .d2 L R w) (H : SpinScales L R w ς ζ η kc)
    (hτ : 0 < τ) (hu : sq2 u = 1) (μ b : ℝ)
    {J J' : Region .d2 L} (he : layer J J' ⊆ Iᶜ) :
    Integrable (s.cost J J' w ς μ b kc u (s.nonfull K η) (s.mNonfull K η))
      (readMeasure I τ P ι) := by
  let t : WSide R ζ I τ P ι κ := s.withCutoffs w ς kc u (s.nonfull K η) (s.mNonfull K η)
  have hg := charge_integrable (ς := ς) t hτ H.divides w
  have hm := count_integrable (ς := ς) t hτ H.divides w he
  have hs := sideWideExtra_integrable s R w ς ζ μ b u (s.nonfull K η) (s.mNonfull K η) P
    hτ (by linarith only [H.hw]) hu
  exact ((hg.const_mul (R^2)).sub (hm.const_mul μ)).add hs

end FullCharge

end SquareTJ.Wide.Cell
