-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Prop61FrameTypesSide
import all HubbardDoping.Body.Bonds
import Mathlib

/-!
# Lemma 12.1 of [J] without readings for one draw (`SquareTJ.Prop61FrameTypes`)
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Prop61Frame

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.WideStrip2D SquareTJ.NoReadLaw2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardCoexistence.Phys.Measurement
open HubbardFerro HubbardSurface
open HubbardDoping (holeVec)
open HubbardDoping.Body (allMeasure amp cellSites)
open HubbardDoping.Spin (Cfg Label dirVec)
open scoped BigOperators InnerProductSpace ComplexConjugate

local instance instDecidableEqSitesFrameTypes {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L] {p l : ℕ} [NeZero p]

/-! ### Pairs with equal spinors and densities -/

lemma normHoleGamma_congr {E E' : Region .d2 L} {χ χ' : Sites .d2 L → Spinor} {α β : Type}
    [Fintype α] [Fintype β] {F : α → Finset (Sites .d2 L) → ℂ} {F' : β → Finset (Sites .d2 L) → ℂ}
    (hE : E = E') (hχ : χ = χ') (hW : holeWeight F = holeWeight F')
    (hF : ∀ x ∈ E, ∀ y ∈ E, (∑ r, ∑ X : Finset (Sites .d2 L),
      amp (stdSign (Sites .d2 L)).sgn (F r) X x * conj (amp (stdSign (Sites .d2 L)).sgn (F r) X y)) =
      ∑ r, ∑ X : Finset (Sites .d2 L), amp (stdSign (Sites .d2 L)).sgn (F' r) X x *
        conj (amp (stdSign (Sites .d2 L)).sgn (F' r) X y)) :
    normHoleGamma (stdSign (Sites .d2 L)) E χ F = normHoleGamma (stdSign (Sites .d2 L)) E' χ' F' := by
  subst hE; subst hχ
  have hu : unnormHoleGamma (stdSign (Sites .d2 L)) E χ F =
      unnormHoleGamma (stdSign (Sites .d2 L)) E χ F' := by
    ext i j
    unfold unnormHoleGamma
    simp only [Matrix.of_apply]
    split_ifs with h
    · rw [hF i.1 h.1 j.1 h.2]
    · rfl
  unfold normHoleGamma
  rw [hW, hu]

section Functionals

variable {R θ : ℝ} {E B Ω : Region .d2 L} {r r' : Pair .d2 L} (hχ : r.χ = r'.χ) (hΓ : r.Γ = r'.Γ)
include hχ hΓ

lemma eBad_congr : r.eBad R θ E B ↔ r'.eBad R θ E B := by
  unfold Pair.eBad Pair.eFull Pair.eEmpty Pair.localTrace
  rw [hχ, hΓ]

lemma badAt_congr : r.badAt Ω R θ B ↔ r'.badAt Ω R θ B := by
  unfold Pair.badAt Pair.fullAt Pair.emptyAt Pair.localTrace
  rw [hχ, hΓ]

omit hχ in
lemma eEmpty_congr : r.eEmpty θ E B ↔ r'.eEmpty θ E B := by
  unfold Pair.eEmpty Pair.localTrace; rw [hΓ]

omit hχ in
lemma emptyAt_congr : r.emptyAt Ω R θ B ↔ r'.emptyAt Ω R θ B := by
  unfold Pair.emptyAt Pair.localTrace; rw [hΓ]

omit hχ in
lemma localTrace_congr : r.localTrace B = r'.localTrace B := by
  unfold Pair.localTrace; rw [hΓ]

end Functionals

/-! ### The exterior side -/

section Exterior

variable {P : PartDraw .d2 L p l} {I : Region .d2 L} {f : Wave .d2 L} (h : DrawOK p l P I f)

include h in
lemma plain_E : (plain P I f).E = Iᶜ := by
  ext x
  change x ∈ Finset.univ.filter (fun x => partCellOf P x ∈ partExtCells P I) ↔ _
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  exact mem_partExtCells_iff_mem_compl h.1 h.2.1 P h.2.2.2.1 x

lemma side_pair
    (ω : ReadSpace I 1 ∅ ↥(exteriorBoxesOfPartDraw h.1 h.2.1 P h.2.2.1 h.2.2.2.1).family)
    (s : (plain P I f).ReadE → ZMod (plain P I f).N) :
    ((drawSide P I f h).pair ω).χ = ((plain P I f).locPair
      (s, liftExtLabel h.1 h.2.1 P h.2.2.1 h.2.2.2.1 ω.2)).χ ∧
    ((drawSide P I f h).pair ω).Γ = ((plain P I f).locPair
      (s, liftExtLabel h.1 h.2.1 P h.2.2.1 h.2.2.2.1 ω.2)).Γ := by
  let ω' := liftExtLabel h.1 h.2.1 P h.2.2.1 h.2.2.2.1 ω.2
  have hχ : (drawSide P I f h).χ ω = (plain P I f).locSpinor ω' := by
    funext x
    change star (labelSpinor Iᶜ
      (exteriorBoxesOfPartDraw h.1 h.2.1 P h.2.2.1 h.2.2.2.1).index ω.2 x) = _
    rw [labelSpinor_eq_extCellSpinor h.1 h.2.1 P h.2.2.1 h.2.2.2.1 ω.2]
    change star (if hx : partCellOf P x ∈ partExtCells P I then
      dirVec (ω' ⟨partCellOf P x, hx⟩).1 else ![1, 0]) =
      if hx : partCellOf P x ∈ partExtCells P I then
        conjDirVec (ω' ⟨partCellOf P x, hx⟩).1 else ![1, 0]
    split_ifs
    · rfl
    · funext i; fin_cases i <;> simp
  refine ⟨hχ, ?_⟩
  change (pauliPair (stdSign (Sites .d2 L)) Iᶜ ((drawSide P I f h).χ ω) _
    ((drawSide P I f h).embedded ω)).Γ = (pauliPair (stdSign (Sites .d2 L)) (plain P I f).E
      ((plain P I f).locSpinor ω') _ ((plain P I f).locAmp (s, ω'))).Γ
  rw [pauliPair_Γ, pauliPair_Γ]
  refine normHoleGamma_congr (plain_E h).symm hχ ?_ fun x hx y hy =>
    side_corr h ω s ⟨x, hx⟩ ⟨y, hy⟩
  rw [Side.weight_embedded]
  exact side_mass h ω s

end Exterior

/-! ### Trivial readings -/

lemma count_eq_dirac {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    (hα : ∀ x y : α, x = y) (a₀ : α) : (Measure.count : Measure α) = Measure.dirac a₀ := by
  ext s hs
  by_cases h : a₀ ∈ s
  · have h1 : s = {a₀} := by
      ext x; simp only [Set.mem_singleton_iff]
      exact ⟨fun _ => hα x a₀, fun hx => hx ▸ h⟩
    rw [h1, Measure.count_singleton]; simp
  · have h1 : s = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false]
      intro hx; exact h (hα x a₀ ▸ hx)
    rw [h1]; simp

lemma integral_trivial {α β : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] (μ : Measure β) [SFinite μ] (hα : ∀ x y : α, x = y) (a₀ : α)
    (g : α × β → ℝ) :
    (∫ z, g z ∂((Measure.count : Measure α).prod μ)) = ∫ y, g (a₀, y) ∂μ := by
  rw [count_eq_dirac hα a₀, Measure.dirac_prod]
  exact (measurableEmbedding_prodMk_left a₀).integral_map g

lemma integrable_trivial {α β : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] (μ : Measure β) [SFinite μ] (hα : ∀ x y : α, x = y) (a₀ : α)
    {g : α × β → ℝ} (hg : Integrable g ((Measure.count : Measure α).prod μ)) :
    Integrable (fun y => g (a₀, y)) μ := by
  rw [count_eq_dirac hα a₀, Measure.dirac_prod] at hg
  exact (measurableEmbedding_prodMk_left a₀).integrable_map_iff.mp hg

lemma isFiniteMeasure_allMeasure (V ι : Type) [Fintype V] [DecidableEq V] [Fintype ι] :
    IsFiniteMeasure (allMeasure V ι) := by
  have : IsProbabilityMeasure HubbardDoping.Spin.dirMeasure := isProbabilityMeasure_dirMeasure
  have : IsFiniteMeasure (Measure.count : Measure (Finset V)) :=
    isFiniteMeasure_count_of_fintype (Finset V)
  have : IsFiniteMeasure (HubbardDoping.Spin.labelMeasure V) := by
    unfold HubbardDoping.Spin.labelMeasure; infer_instance
  unfold allMeasure
  infer_instance

section Transfer

variable {P : PartDraw .d2 L p l} {I : Region .d2 L} {f : Wave .d2 L} (h : DrawOK p l P I f)

include h in
lemma locWeight_leaves (s : (plain P I f).ReadE → ZMod (plain P I f).N)
    (ω' : Wall.ExtLabel (Sites .d2 L) (partExtCells P I))
    (hex : ∃ j : ↥(partExtCells P I), ¬ (ω' j).2 ⊆ Iᶜ) :
    (plain P I f).locWeight (s, ω') = 0 := by
  change holeWeight ((plain P I f).locAmp (s, ω')) = 0
  unfold holeWeight
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun X _ => ?_
  obtain ⟨u, τ⟩ := r
  have h1 := plain_locAmp P I f s ω' u τ X
  rw [h1]
  have h2 := partAmpl_eq_zero_of_leaves h.1 h.2.1 P h.2.2.2.1 ω' hex X (holeVec (waveToComplex f) X)
  have h3 : extAmp P I f ω' X τ = 0 := congrFun h2 τ
  rw [h3]; simp

/-- Integrals over the readings-free side are integrals over the exterior labels. -/
theorem side_integral (H : Pair .d2 L → ℝ)
    (hH : ∀ r r' : Pair .d2 L, r.χ = r'.χ → r.Γ = r'.Γ → H r = H r')
    (hint : Integrable (fun σ' => (plain P I f).locWeight σ' * H ((plain P I f).locPair σ'))
      (plain P I f).locMeasure) :
    (∫ ω, (drawSide P I f h).mass ω * H ((drawSide P I f h).pair ω)
      ∂readMeasure I 1 ∅ ↥(exteriorBoxesOfPartDraw h.1 h.2.1 P h.2.2.1 h.2.2.2.1).family) =
      ∫ σ', (plain P I f).locWeight σ' * H ((plain P I f).locPair σ') ∂(plain P I f).locMeasure := by
  let s₀ : (plain P I f).ReadE → ZMod (plain P I f).N := fun x => Empty.elim x.1
  have hs : ∀ s s' : (plain P I f).ReadE → ZMod (plain P I f).N, s = s' := fun s s' =>
    funext fun x => Empty.elim x.1
  let G : Wall.ExtLabel (Sites .d2 L) (partExtCells P I) → ℝ := fun ω' =>
    (plain P I f).locWeight (s₀, ω') * H ((plain P I f).locPair (s₀, ω'))
  have hfin : IsFiniteMeasure (allMeasure (Sites .d2 L) ↥(partExtCells P I)) :=
    isFiniteMeasure_allMeasure _ _
  have hG : Integrable G (Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I)) :=
    integrable_trivial (allMeasure (Sites .d2 L) ↥(partExtCells P I)) hs s₀ hint
  have hR : (∫ σ', (plain P I f).locWeight σ' * H ((plain P I f).locPair σ')
      ∂(plain P I f).locMeasure) =
      ∫ ω', G ω' ∂Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I) :=
    integral_trivial (allMeasure (Sites .d2 L) ↥(partExtCells P I)) hs s₀ _
  have htr := (integral_partialLabelMeasure_eq_extLabelMeasure h.1 h.2.1 P h.2.2.1 h.2.2.2.1 hG
    fun ω' hex => by dsimp only [G]; rw [locWeight_leaves h s₀ ω' hex, zero_mul]).2
  have hcard : (Finset.univ : Finset (Reading.ReadOutcome .d2 L 1 ∅)).card = 1 :=
    ExteriorBoxes.noRead_card .d2 L 1
  have hone : ∀ x y : Reading.ReadOutcome .d2 L 1 ∅, x = y := by
    intro x y
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
    have hx := Finset.mem_univ x
    have hy := Finset.mem_univ y
    rw [hz, Finset.mem_singleton] at hx hy
    rw [hx, hy]
  obtain ⟨a₀, _⟩ := Finset.card_pos.mp (by rw [hcard]; exact one_pos)
  have := partialLabelMeasure_sigma I
    ↥(exteriorBoxesOfPartDraw h.1 h.2.1 P h.2.2.1 h.2.2.2.1).family
  rw [hR, ← htr]
  refine (integral_trivial (partialLabelMeasure I
    ↥(exteriorBoxesOfPartDraw h.1 h.2.1 P h.2.2.1 h.2.2.2.1).family) hone a₀ _).trans ?_
  refine integral_congr_ae (ae_of_all _ fun lab => ?_)
  dsimp only [G]
  rw [side_mass h (a₀, lab) s₀]
  obtain ⟨hp1, hp2⟩ := side_pair h (a₀, lab) s₀
  exact congrArg _ (hH _ _ hp1 hp2)

end Transfer

/-! ### All labels -/

section Full

variable {P : PartDraw .d2 L p l} {I : Region .d2 L} {f : Wave .d2 L}

lemma plain_fullWeight (s : (plain P I f).P₀ → ZMod (plain P I f).N)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    (plain P I f).fullWeight (s, ω) = partSpinLabelWeight P (waveToComplex f) ω := by
  change holeWeight (fun (_ : Unit) X => partLabelAmp P (waveToComplex f) ω X) = _
  unfold holeWeight
  exact Fintype.sum_unique _

lemma plain_fullPair (s : (plain P I f).P₀ → ZMod (plain P I f).N)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    ((plain P I f).fullPair (s, ω)).χ = (partRawPair P (waveToComplex f) ω).χ ∧
    ((plain P I f).fullPair (s, ω)).Γ = (partRawPair P (waveToComplex f) ω).Γ := by
  refine ⟨rfl, ?_⟩
  rw [partRawPair_Γ]
  change (pauliPair (stdSign (Sites .d2 L)) Finset.univ ((plain P I f).fullSpinor ω) _
    (fun (_ : Unit) X => partLabelAmp P (waveToComplex f) ω X)).Γ = _
  rw [pauliPair_Γ]
  let W := partSpinLabelWeight P (waveToComplex f) ω
  have hW : holeWeight (fun (_ : Unit) X => partLabelAmp P (waveToComplex f) ω X) = W :=
    plain_fullWeight (I := I) s ω
  have hW0 : 0 ≤ W := partSpinLabelWeight_nonneg P _ ω
  ext a b
  unfold normHoleGamma partRawDensityMatrix
  rw [hW]
  by_cases h0 : W = 0
  · rw [ite_eq_left h0]
    simp only [Matrix.zero_apply, Matrix.of_apply]
    refine (Finset.sum_eq_zero fun Y _ => ?_).symm
    unfold partNormOneHoleAmp
    rw [ite_eq_left h0, mul_zero, zero_mul]
  · rw [ite_eq_right h0]
    unfold unnormHoleGamma
    simp only [Matrix.smul_apply, Matrix.of_apply, Finset.mem_univ, and_self, ite_true, smul_eq_mul]
    rw [Fintype.sum_unique, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    have hc : ((1 / Real.sqrt W : ℝ) : ℂ) * ((1 / Real.sqrt W : ℝ) : ℂ) = ((W⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hW0, one_div]
    unfold partNormOneHoleAmp
    rw [ite_eq_right h0, ite_eq_right h0]
    simp only [star_mul', RCLike.star_def, Complex.conj_ofReal]
    rw [← hc]
    change ((1 / Real.sqrt W : ℝ) : ℂ) * ((1 / Real.sqrt W : ℝ) : ℂ) *
      (amp (stdSign (Sites .d2 L)).sgn (partLabelAmp P (waveToComplex f) ω) Y a.1 *
        conj (amp (stdSign (Sites .d2 L)).sgn (partLabelAmp P (waveToComplex f) ω) Y b.1) *
        (partLabelSpinor P ω a.1 a.2 * conj (partLabelSpinor P ω b.1 b.2))) =
      partLabelSpinor P ω a.1 a.2 * (((1 / Real.sqrt W : ℝ) : ℂ) *
        amp (stdSign (Sites .d2 L)).sgn (partLabelAmp P (waveToComplex f) ω) Y a.1) *
      (conj (partLabelSpinor P ω b.1 b.2) * (((1 / Real.sqrt W : ℝ) : ℂ) *
        conj (amp (stdSign (Sites .d2 L)).sgn (partLabelAmp P (waveToComplex f) ω) Y b.1)))
    ring

/-- On labels of positive weight the flip region is the region without readings. -/
lemma plain_region (hp : CellParams L p l) (h2l : 2 * l ≤ L) (τ : ℝ)
    (s : (plain P I f).P₀ → ZMod (plain P I f).N) (ω : CellIndex .d2 p → Label (Sites .d2 L))
    (hσ : partSpinLabelWeight P (waveToComplex f) ω ≠ 0) :
    (plain P I f).flipRegion τ (s, ω) = partNoReadRegion τ P Finset.univ ω := by
  have hvalid : ∀ J : CellIndex .d2 p, (ω J).2 ⊆ partCell P J := by
    intro J
    by_contra hn
    apply hσ
    refine Finset.sum_eq_zero fun X _ => ?_
    have h0 : partLabelAmp P (waveToComplex f) ω X = 0 :=
      HubbardDoping.Body.ampl_zero_of_not_subset (partCellOf P) X ω _ J
        fun hs => hn (hs.trans (cellSites_partCellOf_subset hp h2l P X J))
    rw [h0]; simp
  ext x
  refine Iff.trans ((plain P I f).mem_flipRegion τ (s, ω) x)
    (Iff.trans ?_ (mem_partNoReadRegion_iff hp h2l).symm)
  change (((ω (partCellOf P x)).2.card : ℝ) ≤
    τ * ((Finset.univ.filter fun y => partCellOf P y = partCellOf P x).card : ℝ)) ↔ _
  have h1 : (Finset.univ.filter fun y => partCellOf P y = partCellOf P x) =
      partCell P (partCellOf P x) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact partCellOf_eq_iff hp h2l P y _
  have h2 : (ω (partCellOf P x)).2 ∩ partCell P (partCellOf P x) = (ω (partCellOf P x)).2 :=
    Finset.inter_eq_left.mpr (hvalid _)
  rw [h1, h2]
  exact ⟨fun h => ⟨Finset.subset_univ _, h⟩, fun h => h.2⟩

/-- Integrals over all labels of the setup without readings. -/
theorem full_integral (hp : CellParams L p l) (h2l : 2 * l ≤ L) (τ : ℝ)
    (H : Pair .d2 L → Region .d2 L → ℝ)
    (hH : ∀ (r r' : Pair .d2 L) Ω, r.χ = r'.χ → r.Γ = r'.Γ → H r Ω = H r' Ω) :
    (∫ σ, (plain P I f).fullWeight σ * H ((plain P I f).fullPair σ) ((plain P I f).flipRegion τ σ)
      ∂(plain P I f).fullMeasure) =
      ∫ ω, partSpinLabelWeight P (waveToComplex f) ω *
        H (partRawPair P (waveToComplex f) ω) (partNoReadRegion τ P Finset.univ ω)
        ∂(allMeasure (Sites .d2 L) (CellIndex .d2 p)) := by
  let s₀ : (plain P I f).P₀ → ZMod (plain P I f).N := fun x => Empty.elim x
  have hs : ∀ s s' : (plain P I f).P₀ → ZMod (plain P I f).N, s = s' := fun s s' =>
    funext fun x => Empty.elim x
  have hfin : IsFiniteMeasure (allMeasure (Sites .d2 L) (CellIndex .d2 p)) :=
    isFiniteMeasure_allMeasure _ _
  refine (integral_trivial (allMeasure (Sites .d2 L) (CellIndex .d2 p)) hs s₀ _).trans ?_
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have hw := plain_fullWeight (P := P) (I := I) (f := f) s₀ ω
  refine (congrArg (fun x => x * H ((plain P I f).fullPair (s₀, ω))
    ((plain P I f).flipRegion τ (s₀, ω))) hw).trans ?_
  dsimp only
  by_cases h0 : partSpinLabelWeight P (waveToComplex f) ω = 0
  · rw [h0, zero_mul, zero_mul]
  · obtain ⟨hp1, hp2⟩ := plain_fullPair (P := P) (I := I) (f := f) s₀ ω
    have hr := plain_region (P := P) (I := I) (f := f) hp h2l τ s₀ ω h0
    exact congrArg (partSpinLabelWeight P (waveToComplex f) ω * ·)
      ((congrArg (H _) hr).trans (hH _ _ _ hp1 hp2))

end Full

/-! ### The comparison -/

section Compare

variable {R w : ℝ} {P : PartDraw .d2 L p l} {I : Region .d2 L} {f : Wave .d2 L}

open Classical in
/-- Bad price of one cell for all labels. -/
lemma labelBad_box (K : Cells .d2 L R w) (τ η : ℝ) {z : Sites .d2 L} (hz : z ∈ K.origins) :
    labelBad P K τ η f (K.box z) = ∫ ω, partSpinLabelWeight P (waveToComplex f) ω *
      (if (partRawPair P (waveToComplex f) ω).badAt (partNoReadRegion τ P Finset.univ ω) R (2 * η)
        (K.large z) then 1 + (partRawPair P (waveToComplex f) ω).localTrace (K.large z) else 0)
      ∂(allMeasure (Sites .d2 L) (CellIndex .d2 p)) := by
  unfold labelBad
  refine integral_congr_ae (ae_of_all _ fun ω => congrArg _ ?_)
  unfold Outside.untruncBadCharge
  rw [inside_box K hz, Finset.sum_singleton]
  rfl

open Classical in
/-- Empty price of one cell for all labels. -/
lemma labelEmpty_box (K : Cells .d2 L R w) (τ η : ℝ) {z : Sites .d2 L} (hz : z ∈ K.origins) :
    labelEmpty P K τ η f (K.box z) = vol .d2 R (K.box z) *
      ∫ ω, partSpinLabelWeight P (waveToComplex f) ω *
        (if (partRawPair P (waveToComplex f) ω).emptyAt (partNoReadRegion τ P Finset.univ ω) R
          (2 * η) (K.large z) then 1 else 0) ∂(allMeasure (Sites .d2 L) (CellIndex .d2 p)) := by
  unfold labelEmpty
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  unfold Outside.untruncEmptyVolume
  rw [inside_box K hz, Finset.sum_singleton]
  change partSpinLabelWeight P (waveToComplex f) ω *
    (if (partRawPair P (waveToComplex f) ω).emptyAt (partNoReadRegion τ P Finset.univ ω) R
      (2 * η) (K.large z) then vol .d2 R (K.box z) else 0) = _
  split_ifs <;> ring

variable (h : DrawOK p l P I f)

open Classical in
include h in
/-- The comparison for one active cell. -/
lemma cell_compare {q : ℕ} {θ η : ℝ} (τ : ℝ) (K : Cells .d2 L R w) (hw : 1 ≤ w) (hR : 1 ≤ R)
    (hL : 80 * w * R ≤ (L : ℝ)) (h40 : 40 * w * R ≤ (q : ℝ)) (hthick : ThickBoxes .d2 q Iᶜ)
    (hθ : 0 < θ) (hθ' : 2 * θ < rhoStarConst .d2) (hη : 0 < η) (hη' : 2 * η ≤ cellsEta0 .d2 w θ)
    {Q z : Sites .d2 L} (hz : z ∈ HotCubes.cubeActiveCells K q I Q) :
    (∫ σ', (plain P I f).locWeight σ' *
        (if ((plain P I f).locPair σ').eBad R θ Iᶜ (K.large z) then
          1 + ((plain P I f).locPair σ').localTrace (K.large z ∩ Iᶜ) else 0)
        ∂(plain P I f).locMeasure) ≤
      cellsTypesConst .d2 w (2 * η) * labelBad P K τ η f (K.box z) ∧
    w * (∫ σ', (plain P I f).locWeight σ' *
        (if ((plain P I f).locPair σ').eEmpty θ Iᶜ (K.large z) then 1 else 0)
        ∂(plain P I f).locMeasure) ≤
      128 / w * labelEmpty P K τ η f (K.box z) +
        w * cellsTypesConst .d2 w (2 * η) * labelBad P K τ η f (K.box z) := by
  obtain ⟨hzo, x, hx, hxI, _⟩ := Finset.mem_filter.mp hz
  have hE := plain_E h
  have hmeet : (K.box z ∩ (plain P I f).E).Nonempty := by
    rw [hE]
    exact ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, Finset.mem_compl.mpr hxI⟩⟩
  have hth : ThickBoxes .d2 q (plain P I f).E := by rw [hE]; exact hthick
  have h12 := lemma_12_1_cells K hw hR hL h40 hth hmeet
    ((plain P I f).conditional_flipRegion τ (K.large z)) hθ hθ' (by linarith : 0 < 2 * η) hη'
  rw [hE] at h12
  have hb := full_integral (P := P) (I := I) (f := f) h.1 h.2.1 τ (fun r Ω =>
    if r.badAt Ω R (2 * η) (K.large z) then 1 + r.localTrace (K.large z) else 0)
    (fun r r' Ω h1 h2 => by
      have h3 := badAt_congr (R := R) (θ := 2 * η) (B := K.large z) (Ω := Ω) h1 h2
      have h4 := localTrace_congr (B := K.large z) h2
      simp only [h3, h4])
  have he := full_integral (P := P) (I := I) (f := f) h.1 h.2.1 τ (fun r Ω =>
    if r.emptyAt Ω R (2 * η) (K.large z) then (1 : ℝ) else 0)
    (fun r r' Ω _ h2 => by
      have h3 := emptyAt_congr (R := R) (θ := 2 * η) (B := K.large z) (Ω := Ω) h2
      simp only [h3])
  rw [hb, he, ← labelBad_box K τ η hzo] at h12
  refine ⟨h12.1, ?_⟩
  have hw0 : 0 < w := by linarith
  have hvol := ReadingMatch.w_pow_le_eight_pow_mul_vol_box (d := .d2) (by linarith : 0 < R) hw0.le K z
  have hvol' : w ^ 2 ≤ 64 * vol .d2 R (K.box z) := by
    have h8 : (8 : ℝ) ^ Dim.d2.toNat = 64 := by simp only [Dim.toNat]; norm_num
    rw [h8] at hvol; exact hvol
  rw [labelEmpty_box K τ η hzo]
  let e := ∫ ω, partSpinLabelWeight P (waveToComplex f) ω *
    (if (partRawPair P (waveToComplex f) ω).emptyAt (partNoReadRegion τ P Finset.univ ω) R
      (2 * η) (K.large z) then (1 : ℝ) else 0) ∂(allMeasure (Sites .d2 L) (CellIndex .d2 p))
  have he0 : 0 ≤ e := integral_nonneg fun ω =>
    mul_nonneg (partSpinLabelWeight_nonneg P _ ω) (by dsimp only; split_ifs <;> norm_num)
  have h1 := mul_le_mul_of_nonneg_left h12.2 hw0.le
  have h2 : 2 * w * e ≤ 128 / w * (vol .d2 R (K.box z) * e) := by
    have h3 : 2 * w = 2 / w * w ^ 2 := by field_simp
    have h4 : 2 / w * w ^ 2 ≤ 2 / w * (64 * vol .d2 R (K.box z)) :=
      mul_le_mul_of_nonneg_left hvol' (by positivity)
    have h5 : 2 / w * (64 * vol .d2 R (K.box z)) = 128 / w * vol .d2 R (K.box z) := by ring
    rw [← mul_assoc, h3]
    exact mul_le_mul_of_nonneg_right (h4.trans_eq h5) he0
  dsimp only [e] at h2
  refine h1.trans ?_
  linarith only [h2]

open Classical in
lemma loc_bad_integrable (K : Cells .d2 L R w) (θ : ℝ) (z : Sites .d2 L) :
    Integrable (fun σ' => (plain P I f).locWeight σ' *
      (if ((plain P I f).locPair σ').eBad R θ Iᶜ (K.large z) then
        1 + ((plain P I f).locPair σ').localTrace (K.large z ∩ Iᶜ) else 0))
      (plain P I f).locMeasure := by
  have hm : Measurable (fun σ' => (plain P I f).locWeight σ' *
      (if ((plain P I f).locPair σ').eBad R θ Iᶜ (K.large z) then
        1 + ((plain P I f).locPair σ').localTrace (K.large z ∩ Iᶜ) else 0)) :=
    (plain P I f).measurable_locWeight.mul (Measurable.ite
      ((plain P I f).measurablePairFamily_loc.measurableSet_eBad R θ Iᶜ (K.large z))
      (measurable_const.add
        ((plain P I f).measurablePairFamily_loc.measurable_localTrace (K.large z ∩ Iᶜ)))
      measurable_const)
  refine ((plain P I f).integral_locWeight.1.const_mul (1 + ((K.large z ∩ Iᶜ).card : ℝ))).mono'
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun σ' => ?_)
  rw [norm_mul, Real.norm_of_nonneg ((plain P I f).locWeight_nonneg σ'), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ ((plain P I f).locWeight_nonneg σ')
  split_ifs
  · rw [Real.norm_of_nonneg (add_nonneg zero_le_one (Pair.localTrace_nonneg _ _))]
    linarith [((plain P I f).locPair σ').localTrace_le_card (K.large z ∩ Iᶜ)]
  · rw [norm_zero]; positivity

open Classical in
lemma loc_empty_integrable (K : Cells .d2 L R w) (θ : ℝ) (z : Sites .d2 L) :
    Integrable (fun σ' => (plain P I f).locWeight σ' *
      (if ((plain P I f).locPair σ').eEmpty θ Iᶜ (K.large z) then (1 : ℝ) else 0))
      (plain P I f).locMeasure := by
  have hm : Measurable (fun σ' => (plain P I f).locWeight σ' *
      (if ((plain P I f).locPair σ').eEmpty θ Iᶜ (K.large z) then (1 : ℝ) else 0)) :=
    (plain P I f).measurable_locWeight.mul (Measurable.ite
      ((plain P I f).measurablePairFamily_loc.measurableSet_eEmpty θ Iᶜ (K.large z))
      measurable_const measurable_const)
  refine (plain P I f).integral_locWeight.1.mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun σ' => ?_)
  rw [norm_mul, Real.norm_of_nonneg ((plain P I f).locWeight_nonneg σ')]
  split_ifs
  · rw [norm_one, mul_one]
  · rw [norm_zero, mul_zero]; exact (plain P I f).locWeight_nonneg σ'

end Compare

set_option maxHeartbeats 800000 in
/-- **[J] Lemma 12.1 without readings**, for one draw of the surface and of the partition. -/
theorem labelTypes2D : LabelTypes2D := by
  classical
  intro w θ η τ R hw hθ hθ' hη hη' _ hR L _ q p l _ hL h40 K P I f h hthick Q
  have hw0 : 0 < w := by linarith
  have hC : 0 ≤ cellsTypesConst .d2 w (2 * η) := (cellsTypesConst_pos .d2 hw0.le (by linarith)).le
  have hcell := fun z (hz : z ∈ HotCubes.cubeActiveCells K q I Q) =>
    cell_compare h τ K hw (by linarith) hL h40 hthick hθ hθ' hη hη' hz
  constructor
  · unfold drawBad
    rw [dite_eq_left h]
    have hsum : Integrable (fun σ' => (plain P I f).locWeight σ' *
        HotCubes.badSample K θ q I ((plain P I f).locPair σ') Q) (plain P I f).locMeasure := by
      unfold HotCubes.badSample
      simp only [Finset.mul_sum]
      exact integrable_finsetSum _ fun z _ => loc_bad_integrable K θ z
    have h1 := side_integral h (fun r => HotCubes.badSample K θ q I r Q) (fun r r' h1 h2 => by
      unfold HotCubes.badSample
      refine Finset.sum_congr rfl fun z _ => ?_
      have h3 := eBad_congr (R := R) (θ := θ) (E := Iᶜ) (B := K.large z) h1 h2
      have h4 := localTrace_congr (B := K.large z ∩ Iᶜ) h2
      simp only [h3, h4]) hsum
    refine (le_of_eq h1).trans ?_
    unfold HotCubes.badSample
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun z _ => loc_bad_integrable K θ z]
    exact Finset.sum_le_sum fun z hz => (hcell z hz).1
  · unfold drawEmpty
    rw [dite_eq_left h]
    have hval : ∀ r : Pair .d2 L, HotCubes.emptySample K θ q I r Q =
        ∑ z ∈ HotCubes.cubeEmptyShellCells K q I Q,
          w * (if r.eEmpty θ Iᶜ (K.large z) then (1 : ℝ) else 0) := by
      intro r
      unfold HotCubes.emptySample
      rw [Finset.card_filter, Nat.cast_sum, ← Finset.mul_sum]
      have hpow : w ^ (Dim.d2.toNat - 1) = w := pow_one w
      rw [hpow]
      refine congrArg (w * ·) (Finset.sum_congr rfl fun z _ => ?_)
      split_ifs <;> simp
    have hint : ∀ z, Integrable (fun σ' => (plain P I f).locWeight σ' *
        (w * (if ((plain P I f).locPair σ').eEmpty θ Iᶜ (K.large z) then (1 : ℝ) else 0)))
        (plain P I f).locMeasure := fun z =>
      ((loc_empty_integrable K θ z).const_mul w).congr
        (ae_of_all _ fun σ' => by dsimp only; ring)
    have hsum : Integrable (fun σ' => (plain P I f).locWeight σ' *
        HotCubes.emptySample K θ q I ((plain P I f).locPair σ') Q) (plain P I f).locMeasure := by
      simp only [hval, Finset.mul_sum]
      exact integrable_finsetSum _ fun z _ => hint z
    have h1 := side_integral h (fun r => HotCubes.emptySample K θ q I r Q) (fun r r' _ h2 => by
      rw [hval, hval]
      refine Finset.sum_congr rfl fun z _ => ?_
      have h3 := eEmpty_congr (θ := θ) (E := Iᶜ) (B := K.large z) h2
      simp only [h3]) hsum
    refine (le_of_eq h1).trans ?_
    simp only [hval, Finset.mul_sum]
    rw [integral_finsetSum _ fun z _ => hint z]
    refine Finset.sum_le_sum fun z hz => ?_
    have h2 := (hcell z (ReadingMatch.cubeEmptyShellCells_subset_cubeActiveCells hw K q I Q hz)).2
    refine le_trans (le_of_eq ?_) h2
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun σ' => by dsimp only; ring)

end SquareTJ.Prop61Frame
