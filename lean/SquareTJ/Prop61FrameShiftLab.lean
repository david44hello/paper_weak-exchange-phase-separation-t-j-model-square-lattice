-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Prop61FrameShiftKer
import Mathlib

/-!
# Translation of the partial exterior labels (`SquareTJ.Prop61FrameShiftLab`)

The partial label amplitudes of a translated wave are, up to a sign which does not depend on the
moving hole, those of the wave itself with translated cells, labels, holes and spins.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Prop61Frame

open MeasureTheory WeakExchange WeakExchange.CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.GlueCov2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open scoped BigOperators ComplexConjugate

local instance instDecidableEqSitesFrameLab {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Spin configurations moved by `a`. -/
def cfgShift (a : Sites .d2 L) : Cfg (Sites .d2 L) ≃ Cfg (Sites .d2 L) where
  toFun σ := fun x => σ (x - a)
  invFun σ := fun x => σ (x + a)
  left_inv σ := by funext x; simp
  right_inv σ := by funext x; simp

lemma cfgShift_apply (a : Sites .d2 L) (σ : Cfg (Sites .d2 L)) (x : Sites .d2 L) :
    cfgShift a σ x = σ (x - a) := rfl

lemma cfgShift_add (a : Sites .d2 L) (σ : Cfg (Sites .d2 L)) (x : Sites .d2 L) :
    cfgShift a σ (x + a) = σ x := by rw [cfgShift_apply, add_sub_cancel_right]

lemma mem_image_add {S : Finset (Sites .d2 L)} {a x : Sites .d2 L} :
    x ∈ S.image (· + a) ↔ x - a ∈ S := by
  simp only [Finset.mem_image]
  exact ⟨fun ⟨y, hy, hyx⟩ => by simpa [← hyx] using hy, fun hx => ⟨x - a, hx, by abel⟩⟩

/-- Exterior labels moved by `a`. -/
def extShift (ext : Finset ι) (a : Sites .d2 L) :
    Wall.ExtLabel (Sites .d2 L) ext ≃ᵐ Wall.ExtLabel (Sites .d2 L) ext :=
  MeasurableEquiv.piCongrRight fun _ => (MeasurableEquiv.refl _).prodCongr (shiftFinsetMeas a)

lemma extShift_apply (ext : Finset ι) (a : Sites .d2 L) (ω : Wall.ExtLabel (Sites .d2 L) ext)
    (i : ↥ext) : extShift ext a ω i = ((ω i).1, (ω i).2.image (· + a)) := rfl

lemma measurePreserving_extShift (ext : Finset ι) (a : Sites .d2 L) :
    MeasurePreserving (extShift ext a) (Wall.extLabelMeasure (Sites .d2 L) ext)
      (Wall.extLabelMeasure (Sites .d2 L) ext) := by
  have hcount : MeasurePreserving (shiftFinsetMeas (L := L) a)
      (Measure.count : Measure (Finset (Sites .d2 L)))
      (Measure.count : Measure (Finset (Sites .d2 L))) := by
    refine ⟨(shiftFinsetMeas a).measurable, ?_⟩
    ext S hS
    have hfin : S.Finite := Set.toFinite S
    have hfin' : ((shiftFinsetMeas (L := L) a) ⁻¹' S).Finite := Set.toFinite _
    rw [Measure.map_apply (shiftFinsetMeas a).measurable hS,
      Measure.count_apply_finite _ hfin, Measure.count_apply_finite _ hfin']
    congr 1
    refine Finset.card_bij (fun x _ => shiftFinset a x) ?_ ?_ ?_
    · intro x hx; exact hfin.mem_toFinset.mpr (hfin'.mem_toFinset.mp hx)
    · intro x _ y _ h; exact (shiftFinset a).injective h
    · intro y hy
      exact ⟨(shiftFinset a).symm y,
        hfin'.mem_toFinset.mpr (by simpa [shiftFinsetMeas] using hfin.mem_toFinset.mp hy),
        (shiftFinset a).apply_symm_apply y⟩
  have h1 : MeasurePreserving
      ((MeasurableEquiv.refl _).prodCongr (shiftFinsetMeas (L := L) a))
      (labelMeasure (Sites .d2 L)) (labelMeasure (Sites .d2 L)) :=
    (MeasurePreserving.id dirMeasure).prod hcount
  have : IsFiniteMeasure (labelMeasure (Sites .d2 L)) := by
    unfold labelMeasure; infer_instance
  refine ⟨(extShift ext a).measurable, ?_⟩
  unfold Wall.extLabelMeasure allMeasure
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (extShift ext a).measurable (MeasurableSet.univ_pi hs)]
  have hpre : (extShift ext a) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun J => ((MeasurableEquiv.refl _).prodCongr (shiftFinsetMeas a)) ⁻¹' s J := by
    ext ω; simp only [extShift, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]; rfl
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun J _ => ?_
  rw [← Measure.map_apply ((MeasurableEquiv.refl _).prodCongr (shiftFinsetMeas a)).measurable (hs J),
    h1.map_eq]

lemma holeVec_shift (a : Sites .d2 L) (f : Wave .d2 L) (X : Finset (Sites .d2 L))
    (σ : Cfg (Sites .d2 L)) :
    holeVec (waveToComplex (translateWave a f)) X σ =
      (translateGauge a X : ℂ) * holeVec (waveToComplex f) (X.image (· + a)) (cfgShift a σ) := by
  have hcond : (∀ x ∈ X, σ x = 0) ↔ (∀ x ∈ X.image (· + a), cfgShift a σ x = 0) := by
    constructor
    · intro h z hz
      exact h _ (mem_image_add.mp hz)
    · intro h w hw
      have := h (w + a) (Finset.mem_image_of_mem _ hw)
      rwa [cfgShift_add] at this
  unfold holeVec waveToComplex translateWave
  by_cases h : ∀ x ∈ X, σ x = 0
  · rw [ite_eq_left h, ite_eq_left (hcond.mp h)]
    have hholes : holes (fun y => if y ∈ X then none else some (σ y)) = X := by
      ext z; simp [holes]
    have hconf : translateConf a (fun y => if y ∈ X then none else some (σ y)) =
        fun y => if y ∈ X.image (· + a) then none else some (cfgShift a σ y) := by
      funext y
      unfold translateConf
      dsimp only
      by_cases hy : y - a ∈ X
      · rw [ite_eq_left hy, ite_eq_left (mem_image_add.mpr hy)]
      · rw [ite_eq_right hy, ite_eq_right (mt mem_image_add.mp hy)]; rfl
    rw [hholes, hconf]
    push_cast; ring
  · rw [ite_eq_right h, ite_eq_right (mt hcond.mpr h), mul_zero]

lemma cellVec_shift (a : Sites .d2 L) (A : Finset (Sites .d2 L)) (lab : Label (Sites .d2 L))
    (σ : Cfg (Sites .d2 L)) :
    cellVec (A.image (· + a)) (lab.1, lab.2.image (· + a)) (cfgShift a σ) = cellVec A lab σ := by
  have h := cellVec_equiv_image (Equiv.addRight a) A lab (cfgShift a σ)
  have hc : (cfgShift a σ) ∘ (Equiv.addRight a) = σ := by
    funext x; exact cfgShift_add a σ x
  rw [hc] at h
  exact h

variable {c c' : Sites .d2 L → ι} {a : Sites .d2 L}

lemma cellSites_shift (hc : ∀ x, c' (x + a) = c x) (X : Finset (Sites .d2 L)) (i : ι) :
    cellSites c' (X.image (· + a)) i = (cellSites c X i).image (· + a) := by
  ext z
  have h1 : c' z = c (z - a) := by rw [← hc, sub_add_cancel]
  simp only [HubbardDoping.Body.cellSites, Finset.mem_filter, Finset.mem_univ, true_and, mem_image_add, h1]

lemma extSpinSites_shift (hc : ∀ x, c' (x + a) = c x) (ext : Finset ι) (X : Finset (Sites .d2 L)) :
    Wall.extSpinSites c' ext (X.image (· + a)) = (Wall.extSpinSites c ext X).image (· + a) := by
  ext z
  have h1 : c' z = c (z - a) := by rw [← hc, sub_add_cancel]
  simp only [Wall.extSpinSites, Wall.extRegion, Finset.mem_sdiff, Finset.mem_filter,
    Finset.mem_univ, true_and, mem_image_add, h1]

lemma partAmpl_shift (hc : ∀ x, c' (x + a) = c x) (ext : Finset ι) (X : Finset (Sites .d2 L))
    (ω : Wall.ExtLabel (Sites .d2 L) ext) (f : Wave .d2 L) (τ : Cfg (Sites .d2 L)) :
    Wall.partAmpl c ext X ω (holeVec (waveToComplex (translateWave a f)) X) τ =
      (translateGauge a X : ℂ) * Wall.partAmpl c' ext (X.image (· + a)) (extShift ext a ω)
        (holeVec (waveToComplex f) (X.image (· + a))) (cfgShift a τ) := by
  unfold Wall.partAmpl
  rw [extSpinSites_shift hc]
  unfold Wall.partialInner
  have h1 : (∀ y ∈ (Wall.extSpinSites c ext X).image (· + a), cfgShift a τ y = 0) ↔
      ∀ y ∈ Wall.extSpinSites c ext X, τ y = 0 := by
    constructor
    · intro h y hy
      have := h (y + a) (Finset.mem_image_of_mem _ hy)
      rwa [cfgShift_add] at this
    · exact fun h y hy => h _ (mem_image_add.mp hy)
  by_cases h : ∀ y ∈ Wall.extSpinSites c ext X, τ y = 0
  · rw [ite_eq_left h, ite_eq_left (h1.mpr h), Finset.mul_sum]
    refine Fintype.sum_equiv (cfgShift a) _ _ fun σ => ?_
    have h2 : (∀ y, y ∉ (Wall.extSpinSites c ext X).image (· + a) →
        cfgShift a σ y = cfgShift a τ y) ↔ ∀ y, y ∉ Wall.extSpinSites c ext X → σ y = τ y := by
      constructor
      · intro h y hy
        have := h (y + a) (fun h' => hy (by
          have := mem_image_add.mp h'
          rwa [add_sub_cancel_right] at this))
        rwa [cfgShift_add, cfgShift_add] at this
      · exact fun h y hy => h _ fun h' => hy (mem_image_add.mpr h')
    by_cases h3 : ∀ y, y ∉ Wall.extSpinSites c ext X → σ y = τ y
    · rw [ite_eq_left h3, ite_eq_left (h2.mpr h3), holeVec_shift]
      have h4 : Wall.extProdVec c' ext (X.image (· + a)) (extShift ext a ω) (cfgShift a σ) =
          Wall.extProdVec c ext X ω σ := by
        unfold Wall.extProdVec
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [cellSites_shift hc, extShift_apply]
        exact cellVec_shift a _ _ σ
      rw [h4]; ring
    · rw [ite_eq_right h3, ite_eq_right (mt h2.mp h3), mul_zero]
  · rw [ite_eq_right h, ite_eq_right (mt h1.mp h), mul_zero]

/-- Sitewise spinor of an exterior label, for any cell map. -/
def shSpin (c : Sites .d2 L → ι) (ext : Finset ι) (ω : Wall.ExtLabel (Sites .d2 L) ext)
    (x : Sites .d2 L) : Spinor :=
  if hx : c x ∈ ext then dirVec (ω ⟨c x, hx⟩).1 else ![1, 0]

/-- One-hole amplitude of an exterior label, for any cell map. -/
def shAmp (c : Sites .d2 L → ι) (ext : Finset ι) (f : Wave .d2 L)
    (ω : Wall.ExtLabel (Sites .d2 L) ext) (Y : Finset (Sites .d2 L)) (x : Sites .d2 L) :
    Cfg (Sites .d2 L) → ℂ :=
  if x ∈ Y then 0
  else ((∏ z ∈ Y, (stdSign (Sites .d2 L)).sgn z x : ℝ) : ℂ) •
    Wall.partAmpl c ext (insert x Y) ω (holeVec (waveToComplex f) (insert x Y))

lemma shSpin_shift (hc : ∀ x, c' (x + a) = c x) (ext : Finset ι)
    (ω : Wall.ExtLabel (Sites .d2 L) ext) (x : Sites .d2 L) :
    shSpin c' ext (extShift ext a ω) (x + a) = shSpin c ext ω x := by
  unfold shSpin
  have h0 := hc x
  generalize c' (x + a) = i at h0
  subst h0
  rfl

lemma shAmp_shift (hc : ∀ x, c' (x + a) = c x) (ext : Finset ι) (f : Wave .d2 L)
    (ω : Wall.ExtLabel (Sites .d2 L) ext) (Y : Finset (Sites .d2 L)) (x : Sites .d2 L)
    (τ : Cfg (Sites .d2 L)) :
    shAmp c' ext f (extShift ext a ω) (Y.image (· + a)) (x + a) (cfgShift a τ) =
      (translateGauge a Y : ℂ) * shAmp c ext (translateWave a f) ω Y x τ := by
  unfold shAmp
  have hmem : x + a ∈ Y.image (· + a) ↔ x ∈ Y := by
    rw [mem_image_add, add_sub_cancel_right]
  by_cases hx : x ∈ Y
  · rw [ite_eq_left hx, ite_eq_left (hmem.mpr hx)]; simp
  · rw [ite_eq_right hx, ite_eq_right (mt hmem.mp hx), Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, partAmpl_shift hc ext (insert x Y) ω f τ, Finset.image_insert]
    have hins : translateGauge a (insert x Y) =
        translateGauge a Y * ∏ k ∈ Y, (stdSign (Sites .d2 L)).sgn k x * (shiftSignRule a).sgn k x :=
      JointState.pairGauge_insert (stdSign (Sites .d2 L)) (shiftSignRule a) hx
    have himg : (∏ z ∈ Y.image (· + a), (stdSign (Sites .d2 L)).sgn z (x + a)) =
        ∏ k ∈ Y, (shiftSignRule a).sgn k x :=
      Finset.prod_image fun u _ v _ h => add_right_cancel h
    have hsq : (∏ k ∈ Y, (stdSign (Sites .d2 L)).sgn k x) *
        (∏ k ∈ Y, (stdSign (Sites .d2 L)).sgn k x) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun k _ =>
        (stdSign (Sites .d2 L)).sq_one k x
    have hg := translateGauge_sq a Y
    have key : (∏ k ∈ Y, (shiftSignRule a).sgn k x) =
        translateGauge a Y * ((∏ k ∈ Y, (stdSign (Sites .d2 L)).sgn k x) *
          translateGauge a (insert x Y)) := by
      rw [hins, Finset.prod_mul_distrib]
      linear_combination (-(∏ k ∈ Y, (shiftSignRule a).sgn k x)) * hsq -
        (∏ k ∈ Y, (shiftSignRule a).sgn k x) *
          ((∏ k ∈ Y, (stdSign (Sites .d2 L)).sgn k x) *
            (∏ k ∈ Y, (stdSign (Sites .d2 L)).sgn k x)) * hg
    rw [himg, key]
    push_cast; ring

end SquareTJ.Prop61Frame
