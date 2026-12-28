-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideNearLift2D
public import SquareTJ.WideNearCold2D
import Mathlib

/-!
# The mean local price of a real wave is at most the crude price (`SquareTJ.WideNearMean2D`)

On the exterior of a real wave without readings the mean of `wideLocal` over the labels is at most
`crudeQ2D` on every region.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Wide.Near

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.Whitney WeakExchange.Reading
open WeakExchange.CellSurface WeakExchange.Wall WeakExchange.Crude
open SquareTJ SquareTJ.Statements2D SquareTJ.SurfaceTexture SquareTJ.WideJoin2D SquareTJ.WideCells2D
open SquareTJ.WideStrip2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Spin (Cfg Label)
open HubbardTexture (sq2)
open scoped BigOperators Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesWideNearMean2D {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L] {I : Region .d2 L}

/-! ### Measurability of the local price -/

section Measurable

variable {τ : ℝ} {P : Finset (Region .d2 L)} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  (s : Side I τ P ι κ)

lemma measurable_nearPair (ς ζ R : ℝ) (kc : ℕ) (x y : Sites .d2 L) :
    Measurable fun ω => nearPair s ω ς ζ R kc (fun _ => 1) x y := by
  unfold nearPair wideExteriorPair sq2
  refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun Y _ => Finset.measurable_sum _ fun j _ => ?_
  have hwgm : ∀ x, Measurable fun ω => wideWeightedG Iᶜ ς kc (wideRadius2D ς ζ R I)
      (labelSpinor Iᶜ s.cell ω.2) (fun _ => 1) (s.f ω i a) Y x j := fun x => by
    by_cases hx : x ∈ Iᶜ
    · have hxL : x ∈ layer I (∅ : Region .d2 L) := by simp [layer, hx]
      have heq : (fun ω => wideWeightedG Iᶜ ς kc (wideRadius2D ς ζ R I)
            (labelSpinor Iᶜ s.cell ω.2) (fun _ => 1) (s.f ω i a) Y x j) =
          fun ω => modTexVec (fun _ => 1) (sideWideT s (layer I ∅) ς ζ R kc ω)
            (sideWideSpin s ς ζ R ω) (s.f ω i a) Y ⟨x, hxL⟩ j := by
        funext ω
        exact (congrFun (modTexVec_wide_eq_wideWeightedG
          (by intro z hz; exact (Finset.mem_inter.mp hz).1)
          ς kc (wideRadius2D ς ζ R I) (labelSpinor Iᶜ s.cell ω.2) (fun _ => 1) (fun _ _ _ => rfl)
          (s.f ω i a) Y ⟨x, hxL⟩) j).symm
      rw [heq]
      exact measurable_modTexVec (readFock_measurable I s.cell s.wave)
        (measurable_sideWideSpin s ς ζ R) (fun _ => measurable_const)
        (measurable_sideWideT s (layer I ∅) ς ζ R kc) i a Y ⟨x, hxL⟩ j
    · have heq : (fun ω => wideWeightedG Iᶜ ς kc (wideRadius2D ς ζ R I)
            (labelSpinor Iᶜ s.cell ω.2) (fun _ => 1) (s.f ω i a) Y x j) = fun _ => 0 := by
        funext ω
        unfold wideWeightedG directionG
        have havg0 : avgOp Iᶜ (whitneyKernel .d2 L ς kc Iᶜ)
            (embedConjSpinor (labelSpinor Iᶜ s.cell ω.2)
              (extendAmp Iᶜ (fun z => annihilate z (s.f ω i a) Y))) x = 0 := by
          unfold avgOp
          refine Finset.sum_eq_zero fun y _ => ?_
          rw [Whitney.whitneyKernel_eq_zero_of_notMem_left hx y, zero_smul]
        rw [havg0]
        simp [matActSpinor_apply]
      rw [heq]; exact measurable_const
  exact ((hwgm y).sub (hwgm x)).norm.pow_const _

lemma measurable_crossPair (ς ζ R : ℝ) (e : Sites .d2 L × Sites .d2 L) :
    Measurable fun ω => crossPair s ω ς ζ R e := by
  have mF := readFock_measurable (τ := τ) (P := P) I s.cell s.wave
  have mξ := measurable_sideWideSpin s ς ζ R
  have mMult := measurable_sideWideMult s ς ζ R
  unfold crossPair
  split_ifs with he
  · refine Finset.measurable_sum _ fun i _ => ?_
    unfold crossCost sideWeight outerWeight sideCross
    refine (Measurable.add ?_ ?_).sub (measurable_const.mul ?_)
    · refine Finset.measurable_sum _ fun a _ => ?_
      by_cases ha : a ⟨e.1, he.1⟩ = none
      · simp only [ite_eq_left ha, PiLp.norm_sq_eq_of_L2]
        exact Finset.measurable_sum _ fun Y _ => (mF i a Y).norm.pow_const _
      · simp only [ite_eq_right ha]; exact measurable_const
    · refine Finset.measurable_sum _ fun a _ => ?_
      simp only [PiLp.norm_sq_eq_of_L2, PiLp.smul_apply, smul_eq_mul]
      exact Finset.measurable_sum _ fun Y _ =>
        ((mMult e.2).mul (measurable_ann (mF i a) ⟨e.2, he.2⟩ Y)).norm.pow_const _
    · refine Finset.measurable_sum _ fun a _ => ?_
      by_cases ha : a ⟨e.1, he.1⟩ = none
      · simp only [ite_eq_left ha]
        refine Finset.measurable_sum _ fun s _ => ?_
        refine Complex.continuous_re.measurable.comp (((measurable_const.mul (mξ e.2 s)).mul ?_))
        simp only [PiLp.inner_apply, RCLike.inner_apply, PiLp.smul_apply, smul_eq_mul]
        refine Finset.measurable_sum _ fun Y _ => ?_
        exact (mF i a Y).mul (Complex.continuous_conj.measurable.comp
          ((mMult e.2).mul (measurable_ann (mF i (Function.update a ⟨e.1, he.1⟩ (some s)))
            ⟨e.2, he.2⟩ Y)))
      · simp only [ite_eq_right ha]; exact measurable_const
  · exact measurable_const

end Measurable

/-! ### The mean over labels -/

section RealWave

variable {p l : ℕ} [NeZero p] (hp : CellParams L p l) (h2l : 2 * l ≤ L) (P : PartDraw .d2 L p l)
  (hI_ne : I.Nonempty) (hI_cells : ∀ J : CellIndex .d2 p, partCell P J ⊆ I ∨ partCell P J ⊆ Iᶜ)

omit [NeZero p] in
/-- Integrals over the readings without cells reduce to the exterior labels. -/
lemma integral_read_lift {G : Wall.ExtLabel (Sites .d2 L) (partExtCells P I) → ℝ}
    (hG : Integrable G (Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I)))
    (h0 : ∀ ω', (∃ j : ↥(partExtCells P I), ¬ (ω' j).2 ⊆ Iᶜ) → G ω' = 0) :
    Integrable (fun ω : ReadSpace I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family =>
      G (liftExtLabel hp h2l P hI_ne hI_cells ω.2))
      (readMeasure I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family) ∧
    (∫ ω, G (liftExtLabel hp h2l P hI_ne hI_cells ω.2)
      ∂readMeasure I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family) =
      ∫ ω', G ω' ∂Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I) := by
  have hI := integral_partialLabelMeasure_eq_extLabelMeasure hp h2l P hI_ne hI_cells hG h0
  have hint : Integrable (fun ω : ReadSpace I 1 ∅
        ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family =>
      G (liftExtLabel hp h2l P hI_ne hI_cells ω.2))
      (readMeasure I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family) :=
    integrable_read_prod fun _ => hI.1
  refine ⟨hint, ?_⟩
  have := partialLabelMeasure_sigma I ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family
  rw [readMeasure, integral_prod _ hint, integral_count]
  dsimp only
  have hcard : (Finset.univ : Finset (ReadOutcome .d2 L 1 ∅)).card = 1 :=
    ExteriorBoxes.noRead_card .d2 L 1
  rw [Finset.sum_const, hcard, one_smul, hI.2]

variable {f : Wave .d2 L} (hf : nsq f = 1)

/-- The first side of a real wave: the sector lift with the exterior cells and no readings. -/
abbrev realSide : Side I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family
    (Fin (Fintype.card (Sites .d2 L) + 1)) :=
  (exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).noRead 1 ((realWaveSectorLift_nsq f).trans hf)

/-- At one label the near bonds of a region are paid by the integrand of `crudeQ2D_i`. -/
lemma real_near_le (ς ζ R : ℝ) (kc : ℕ) (Y : Region .d2 L)
    (ω : ReadSpace I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family) :
    (∑ e ∈ nearSurfaceBonds .d2 L I Y (4 * ζ * R),
      nearPair (realSide hp h2l P hI_ne hI_cells hf) ω ς ζ R kc (fun _ => 1) e.1 e.2) ≤
      gradOn P ς ζ R kc I Y f (liftExtLabel hp h2l P hI_ne hI_cells ω.2) := by
  have hfock : (realSide hp h2l P hI_ne hI_cells hf).f ω =
      partialLabelFock I (exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).index ω.2
        (realWaveSectorLift f) := ExteriorBoxes.noRead_fock _ 1 _ ω
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun e _ => ?_))
    (near_on_le hp h2l P hI_ne hI_cells ς ζ R kc Y f ω.2)
  unfold nearPair
  rw [hfock]
  exact wideExteriorPair_sector _ ω.2 f _ _ e.1 e.2

/-- At one label the surface bonds of a region are paid by the integrand of `crudeQ2D_ii`. -/
lemma real_cross_le {ς : ℝ} (hς : 0 < ς) (hς1 : ς < 1) (ζ R : ℝ) (kc : ℕ) (Y : Region .d2 L)
    (ω : ReadSpace I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family) :
    (∑ e ∈ boundaryBondsIn .d2 L I Y,
      crossPair (realSide hp h2l P hI_ne hI_cells hf) ω ς ζ R e) ≤
      bondsOn P ς ζ R kc I Y f (liftExtLabel hp h2l P hI_ne hI_cells ω.2) := by
  have hfock : (realSide hp h2l P hI_ne hI_cells hf).f ω =
      partialLabelFock I (exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).index ω.2
        (realWaveSectorLift f) := ExteriorBoxes.noRead_fock _ 1 _ ω
  have hχ := labelSpinor_eq_extCellSpinor hp h2l P hI_ne hI_cells ω.2
  unfold bondsOn
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun e he => ?_
  have hb := (Finset.mem_filter.mp he).1
  have hm := Finset.mem_product.mp (Finset.mem_filter.mp hb).1
  have hspin : sideWideSpin (realSide hp h2l P hI_ne hI_cells hf) ς ζ R ω e.2 =
      stripSpin ς ζ R P I (liftExtLabel hp h2l P hI_ne hI_cells ω.2) e.2 := by
    change canonicalDirSpinor (wideBlochDir Iᶜ (wideRadius2D ς ζ R I)
      (labelSpinor Iᶜ (exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).index ω.2) e.2) = _
    rw [hχ]; rfl
  have hmult : sideWideMult (realSide hp h2l P hI_ne hI_cells hf) ς ζ R ω e.2 =
      wideBoundaryMult Iᶜ (wideRadius2D ς ζ R I)
        (extCellSpinor P I (liftExtLabel hp h2l P hI_ne hI_cells ω.2)) e.2 := by
    change wideBoundaryMult Iᶜ (wideRadius2D ς ζ R I)
      (labelSpinor Iᶜ (exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).index ω.2) e.2 = _
    rw [hχ]
  unfold crossPair
  rw [dite_eq_left (show e.1 ∈ I ∧ e.2 ∈ Iᶜ from hm), hspin, hmult, hfock]
  refine (le_of_eq (crossCost_sector _ ω.2 f _ ?_ _ _ _)).trans
    (strip_bond_le hp h2l P hI_ne hI_cells hς hς1 ζ R kc f ω.2 hb hm.1 hm.2)
  exact canonicalDirSpinor_unit _

/-- The local price of a real wave is integrable, and its mean is at most `crudeQ2D`. -/
theorem real_local_le_crude {ς : ℝ} (hς : 0 < ς) (hς1 : ς < 1) (ζ R : ℝ) (kc : ℕ)
    (Y : Region .d2 L) :
    Integrable (fun ω => wideLocal (realSide hp h2l P hI_ne hI_cells hf) ω ς ζ R kc Y)
      (readMeasure I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family) ∧
    (∫ ω, wideLocal (realSide hp h2l P hI_ne hI_cells hf) ω ς ζ R kc Y
      ∂readMeasure I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family) ≤
      crudeQ2D ς ζ R kc P I Y f := by
  let s := realSide hp h2l P hI_ne hI_cells hf
  have hA := integral_read_lift hp h2l P hI_ne hI_cells (gradOn_integrable P ς ζ R kc Y f)
    (gradOn_eq_zero_of_leaves hp h2l P hI_cells ς ζ R kc Y f)
  have hB := integral_read_lift hp h2l P hI_ne hI_cells (bondsOn_integrable P ς ζ R kc Y f)
    (bondsOn_eq_zero_of_leaves hp h2l P hI_cells ς ζ R kc Y f)
  rw [integral_gradOn] at hA
  rw [integral_bondsOn] at hB
  have ha : Integrable (fun ω => ∑ e ∈ nearSurfaceBonds .d2 L I Y (4 * ζ * R),
      nearPair s ω ς ζ R kc (fun _ => 1) e.1 e.2)
      (readMeasure I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family) :=
    hA.1.mono' (Finset.measurable_sum _ fun e _ =>
        measurable_nearPair s ς ζ R kc e.1 e.2).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => nearPair_nonneg s ω _ _ _)]
        exact real_near_le hp h2l P hI_ne hI_cells hf ς ζ R kc Y ω)
  have hb : Integrable (fun ω => ∑ e ∈ boundaryBondsIn .d2 L I Y, crossPair s ω ς ζ R e)
      (readMeasure I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family) :=
    hB.1.mono' (Finset.measurable_sum _ fun e _ =>
        measurable_crossPair s ς ζ R e).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => crossPair_nonneg s ω _)]
        exact real_cross_le hp h2l P hI_ne hI_cells hf hς hς1 ζ R kc Y ω)
  have hd : ∀ x ∈ crudeLayer .d2 I Y (5 * ζ * R),
      Integrable (fun ω => JointHotCut.density s ω x)
        (readMeasure I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family) ∧
      (∫ ω, JointHotCut.density s ω x
        ∂readMeasure I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family) =
        Exclusion.siteWt s.wave x := fun x hx =>
    JointHotCut.integral_density s zero_lt_one (crudeLayer_subset_compl I Y (5 * ζ * R) hx)
  have hc : Integrable (fun ω => (∑ x ∈ crudeLayer .d2 I Y (5 * ζ * R),
      JointHotCut.density s ω x) / R ^ 2)
      (readMeasure I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family) :=
    (integrable_finsetSum _ fun x hx => (hd x hx).1).div_const _
  have hab : Integrable (fun ω => (∑ e ∈ nearSurfaceBonds .d2 L I Y (4 * ζ * R),
      nearPair s ω ς ζ R kc (fun _ => 1) e.1 e.2) +
      ∑ e ∈ boundaryBondsIn .d2 L I Y, crossPair s ω ς ζ R e)
      (readMeasure I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family) := ha.add hb
  refine ⟨hab.add hc, ?_⟩
  unfold wideLocal
  rw [integral_add hab hc, integral_add ha hb, integral_div,
    integral_finsetSum _ fun x hx => (hd x hx).1,
    Finset.sum_congr rfl fun x hx => (hd x hx).2]
  have h₁ := (integral_mono ha hA.1 (real_near_le hp h2l P hI_ne hI_cells hf ς ζ R kc Y)).trans hA.2.le
  have h₂ := (integral_mono hb hB.1
    (real_cross_le hp h2l P hI_ne hI_cells hf hς hς1 ζ R kc Y)).trans hB.2.le
  have h₃ : (∑ x ∈ crudeLayer .d2 I Y (5 * ζ * R), Exclusion.siteWt s.wave x) / R ^ 2 =
      crudeQ2D_iii ζ R I Y f := by
    unfold crudeQ2D_iii
    rw [← WeakExchange.occupation_eq_sum_siteWt, ← realWaveSectorLift_occupation]
    rfl
  rw [h₃]
  exact add_le_add (add_le_add h₁ h₂) le_rfl

end RealWave

end SquareTJ.Wide.Near
