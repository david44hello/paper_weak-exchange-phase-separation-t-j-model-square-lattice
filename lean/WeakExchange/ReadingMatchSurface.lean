-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ReadingMatchBridge
public import WeakExchange.EmptyPrice
public import WeakExchange.LabelOccupancy
public import WeakExchange.ExteriorMany
import Mathlib

/-!
# Cross-measurement conservation, Lemma 4.5, and surface-shift averaging for smooth readings

Develops the direct mathematical estimates comparing the smooth+jittered measurement of
`JointSnapped` / `SpinMeasurementSetup.ReadCells` with the phase+regular measurement of
`Outside` / `Exterior`:
* exact conservation of `localTrace`, `weightedTrace`, and `cubeOcc` across every
  `ReadCells.setup` measurement (`readCells_fullMeasure_localTrace`,
  `readCells_locMeasure_localTrace`) and exact equality of expected `cubeOcc` with
  `Outside.labelMean` (`readCells_fullMeasure_cubeOcc_eq_labelMean`);
* pointwise `.full`-cube occupancy inheritance (`readCells_fullPair_cubeOcc_ge_of_full`) under
  `Grid.allowed` for every positive-weight outcome of `ReadCells.setup`, yielding the direct
  volume-capped Lemma 4.5 empty-volume estimate (`smoothPartEmpty_le`,
  `smoothPartEmpty_collarBoundary_le`) on the complete-partition smooth+jittered observables
  `smoothPartEmpty` and `smoothPartBeta`;
* direct unconditional cross-measurement Markov bound (`readCells_eBad_le_phase_labelMean` and
  `snapped_cubeB_le_exterior_beta_plus_fullAt`) comparing smooth+jittered `eBad` / `HotCubes.cubeB`
  expectations directly against `Exterior.beta`, `2 * η`, and the phase+regular `fullAt` weight;
* fixed-partition surface-shift hitting probability (`shiftLaw_prob_mem_cubeActiveCells_le`) and
  the Section 14.3 surface-averaged collar comparison (`placement_mean_cubeB_cubeV_le_smoothPart`)
  bounding the `(shiftLaw × Uniform(PartSample))`-expected `HotCubes.cubeB` and `HotCubes.cubeV`
  of `JointSnapped` by `O(1 / s₁)` times `smoothPartBeta` and `smoothPartEmpty`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.ReadingMatch

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
open HubbardCoexistence.Phys.Measurement
open HubbardFerro HubbardSurface HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

local instance instDecidableEqSitesSurf {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

/-! ## Section 1: Exact conservation of hole-trace and cube-occupancy observables -/

section TraceConservation

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Complexified single-component `Amp` family associated to a real wave `g : Wave d L`. -/
def waveAmp (g : Wave d L) : Unit → Amp (Sites d L) :=
  fun _ => WithLp.toLp 2 fun η => (g η : ℂ)

/-- Complexified `EuclideanSpace ℂ Unit`-valued wave associated to `g : Wave d L`. -/
def unitCplxWave (g : Wave d L) : TJConf (Sites d L) → EuclideanSpace ℂ Unit :=
  fun η => WithLp.toLp 2 fun _ : Unit => (g η : ℂ)

lemma nsq_unitCplxWave (g : Wave d L) :
    nsq (unitCplxWave g) = nsq g := by
  unfold nsq unitCplxWave
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_unique]
  simp [Complex.norm_real]

lemma coordAmp_unitCplxWave (g : Wave d L) :
    JointState.coordAmp (unitCplxWave g) = waveAmp g := by
  funext r
  cases r
  rfl

lemma waveAmp_norm_sq (g : Wave d L) :
    (∑ r : Unit, ‖waveAmp g r‖ ^ 2) = nsq g := by
  rw [Fintype.sum_unique, Measurement.norm_sq_eq]
  unfold waveAmp nsq
  refine Finset.sum_congr rfl fun η _ => ?_
  simp [Complex.norm_real]

lemma waveAmp_occupation (Y : Region d L) (g : Wave d L) :
    (∑ r : Unit, occupation d Y (waveAmp g r).ofLp) = occupation d Y g := by
  rw [Fintype.sum_unique]
  unfold occupation waveAmp
  refine Finset.sum_congr rfl fun η _ => ?_
  simp [Complex.norm_real]

private lemma sum_weighted_sqn_toHoleCfg {V : Type} [Fintype V] [DecidableEq V]
    (w : Finset V → ℝ) (φ : Amp V) :
    (∑ X : Finset V, w X * Spin.sqn (toHoleCfg X φ)) =
      ∑ η : TJConf V, w (holes η) * ‖φ.ofLp η‖ ^ 2 := by
  have hsplit : (∑ η : TJConf V, w (holes η) * ‖φ.ofLp η‖ ^ 2) =
      ∑ X : Finset V, ∑ η : TJConf V, if holes η = X then w X * ‖φ.ofLp η‖ ^ 2 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [Finset.sum_ite_eq Finset.univ (holes η)]
    simp
  rw [hsplit]
  refine Finset.sum_congr rfl fun X _ => ?_
  unfold Spin.sqn toHoleCfg
  rw [Finset.mul_sum]
  have hl : (∑ τ : Spin.Cfg V, w X * ‖if ∀ z ∈ X, τ z = 0 then φ (mkTJ X τ) else 0‖ ^ 2) =
      ∑ τ ∈ Finset.univ.filter (fun τ : Spin.Cfg V => ∀ z ∈ X, τ z = 0),
        w X * ‖φ.ofLp (mkTJ X τ)‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases h : ∀ z ∈ X, τ z = 0
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, norm_zero, sq, mul_zero, mul_zero]
  rw [hl, ← Finset.sum_filter]
  refine Finset.sum_nbij' (mkTJ X) cfgOf ?_ ?_ ?_ ?_ ?_
  · intro τ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, holes_mkTJ X τ⟩
  · intro η hη
    have hX := (Finset.mem_filter.mp hη).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun z hz => cfgOf_eq_zero_of_mem_holes η (hX ▸ hz)⟩
  · intro τ hτ
    exact cfgOf_mkTJ (Finset.mem_filter.mp hτ).2
  · intro η hη
    rw [← (Finset.mem_filter.mp hη).2]
    exact mkTJ_holes_cfgOf η
  · intro _ _; rfl

/-- Integrability of `fullWeight * fullPair.localTrace Y` under `fullMeasure` for any
`SpinMeasurementSetup`. -/
lemma integrable_fullWeight_mul_localTrace (M : SpinMeasurementSetup d L) (Y : Region d L) :
    Integrable (fun σ : M.FullLabel => M.fullWeight σ * (M.fullPair σ).localTrace Y)
      M.fullMeasure := by
  have hm : Measurable (fun σ : M.FullLabel => M.fullWeight σ * (M.fullPair σ).localTrace Y) :=
    M.measurable_fullWeight.mul (M.measurablePairFamily_full.measurable_localTrace Y)
  refine (M.integral_fullWeight.1.const_mul (Y.card : ℝ)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun σ => ?_)
  rw [norm_mul, Real.norm_of_nonneg (M.fullWeight_nonneg σ),
    Real.norm_of_nonneg ((M.fullPair σ).localTrace_nonneg Y), mul_comm]
  exact mul_le_mul_of_nonneg_right ((M.fullPair σ).localTrace_le_card Y) (M.fullWeight_nonneg σ)

/-- Integrability of `locWeight * locPair.localTrace Y` under `locMeasure` for any
`SpinMeasurementSetup`. -/
lemma integrable_locWeight_mul_localTrace (M : SpinMeasurementSetup d L) (Y : Region d L) :
    Integrable (fun σ' : M.LocLabel => M.locWeight σ' * (M.locPair σ').localTrace Y)
      M.locMeasure := by
  have hm : Measurable (fun σ' : M.LocLabel => M.locWeight σ' * (M.locPair σ').localTrace Y) :=
    M.measurable_locWeight.mul (M.measurablePairFamily_loc.measurable_localTrace Y)
  refine (M.integral_locWeight.1.const_mul (Y.card : ℝ)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun σ' => ?_)
  rw [norm_mul, Real.norm_of_nonneg (M.locWeight_nonneg σ'),
    Real.norm_of_nonneg ((M.locPair σ').localTrace_nonneg Y), mul_comm]
  exact mul_le_mul_of_nonneg_right ((M.locPair σ').localTrace_le_card Y) (M.locWeight_nonneg σ')

/-- **Exact hole-trace conservation for `ReadCells.setup` on `fullMeasure`**:
for every partition `A : ReadCells d L ι`, reading threshold `0 < τ`, state family `ψ`, and region
`Y`, the expected `localTrace Y` equals `∑ r, occupation d Y (ψ r).ofLp`. -/
theorem readCells_fullMeasure_localTrace {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : SpinMeasurementSetup.ReadCells d L ι) {τ : ℝ} (hτ : 0 < τ)
    (ψ : κ → Amp (Sites d L)) (Y : Region d L) :
    (∫ σ : (A.setup hτ ψ).FullLabel,
        (A.setup hτ ψ).fullWeight σ * ((A.setup hτ ψ).fullPair σ).localTrace Y
        ∂(A.setup hτ ψ).fullMeasure) =
      ∑ r : κ, occupation d Y (ψ r).ofLp := by
  have hslice : ∀ s : (A.setup hτ ψ).P₀ → ZMod (A.setup hτ ψ).N,
      Integrable (fun ω : (A.setup hτ ψ).ι → Spin.Label (Sites d L) =>
        (A.setup hτ ψ).fullWeight (s, ω) * ((A.setup hτ ψ).fullPair (s, ω)).localTrace Y)
        (Body.allMeasure (Sites d L) (A.setup hτ ψ).ι) ∧
      (∫ ω, (A.setup hτ ψ).fullWeight (s, ω) * ((A.setup hτ ψ).fullPair (s, ω)).localTrace Y
        ∂Body.allMeasure (Sites d L) (A.setup hτ ψ).ι) =
        ∑ r : κ, occupation d Y (Reading.readWave d τ A.P (A.windowEquiv τ s) (ψ r).ofLp) := by
    intro s
    have hpt : (fun ω : (A.setup hτ ψ).ι → Spin.Label (Sites d L) =>
        (A.setup hτ ψ).fullWeight (s, ω) * ((A.setup hτ ψ).fullPair (s, ω)).localTrace Y) =
        fun ω => ∑ r : κ, ∑ X : Finset (Sites d L),
          ((X ∩ Y).card : ℝ) *
            ‖Body.ampl A.cell X ω (toHoleCfg X ((A.setup hτ ψ).postRead s r))‖ ^ 2 := by
      funext ω
      have htr := holeWeight_mul_pauliPair_localTrace (stdSign (Sites d L)) Finset.univ
        ((A.setup hτ ψ).fullSpinor ω) ((A.setup hτ ψ).fullSpinor_unit ω)
        ((A.setup hτ ψ).fullAmp (s, ω)) Y
      rw [Finset.inter_univ] at htr
      exact htr
    rw [hpt]
    have hint_rX : ∀ (r : κ) (X : Finset (Sites d L)),
        Integrable (fun ω : ι → Spin.Label (Sites d L) =>
          ((X ∩ Y).card : ℝ) *
            ‖Body.ampl A.cell X ω (toHoleCfg X ((A.setup hτ ψ).postRead s r))‖ ^ 2)
          (Body.allMeasure (Sites d L) ι) := fun r X =>
      (Body.integral_ampl A.cell X (toHoleCfg X ((A.setup hτ ψ).postRead s r))
        (dummy_toHoleCfg X ((A.setup hτ ψ).postRead s r))).1.const_mul _
    refine ⟨integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun X _ => hint_rX r X, ?_⟩
    change (∫ ω : ι → Spin.Label (Sites d L),
        (∑ r : κ, ∑ X : Finset (Sites d L),
          ((X ∩ Y).card : ℝ) *
            ‖Body.ampl A.cell X ω (toHoleCfg X ((A.setup hτ ψ).postRead s r))‖ ^ 2)
        ∂Body.allMeasure (Sites d L) ι) = _
    rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun X _ => hint_rX r X]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_finsetSum _ fun X _ => hint_rX r X]
    have heval : (∑ X : Finset (Sites d L),
          ∫ ω : ι → Spin.Label (Sites d L),
            ((X ∩ Y).card : ℝ) *
              ‖Body.ampl A.cell X ω (toHoleCfg X ((A.setup hτ ψ).postRead s r))‖ ^ 2
            ∂Body.allMeasure (Sites d L) ι) =
        ∑ X : Finset (Sites d L),
          ((X ∩ Y).card : ℝ) * Spin.sqn (toHoleCfg X ((A.setup hτ ψ).postRead s r)) := by
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [integral_const_mul,
        (Body.integral_ampl A.cell X (toHoleCfg X ((A.setup hτ ψ).postRead s r))
          (dummy_toHoleCfg X ((A.setup hτ ψ).postRead s r))).2]
    rw [heval, sum_weighted_sqn_toHoleCfg (fun X => ((X ∩ Y).card : ℝ))]
    unfold occupation
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [congrFun (A.postRead_eq hτ ψ s r) η]
  have hint := integrable_fullWeight_mul_localTrace (A.setup hτ ψ) Y
  unfold SpinMeasurementSetup.fullMeasure
  rw [integral_prod _ hint, integral_count]
  refine (Finset.sum_congr rfl fun s _ => (hslice s).2).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  change (∑ s : ↥A.P → ZMod (Reading.torusReadWindows τ),
      occupation d Y (Reading.readWave d τ A.P (A.windowEquiv τ s) (ψ r).ofLp)) =
    occupation d Y (ψ r).ofLp
  rw [← (A.windowEquiv τ).symm.sum_comp]
  have hcomp : (∑ s' : Reading.ReadOutcome d L τ A.P,
        occupation d Y
          (Reading.readWave d τ A.P (A.windowEquiv τ ((A.windowEquiv τ).symm s')) (ψ r).ofLp)) =
      ∑ s' : Reading.ReadOutcome d L τ A.P,
        occupation d Y (Reading.readWave d τ A.P s' (ψ r).ofLp) :=
    Finset.sum_congr rfl fun s' _ => by rw [(A.windowEquiv τ).apply_symm_apply]
  rw [hcomp]
  exact Reading.lemma_8_2_wave_occupation_eq d hτ A.disjoint Y (ψ r).ofLp

/-- **Exact hole-trace conservation for `ReadCells.setup` on `locMeasure`**:
for every partition `A : ReadCells d L ι` and region `Y`, the `E`-localized expected `localTrace Y`
equals `∑ r, occupation d (Y ∩ A.extRegion) (ψ r).ofLp`. -/
theorem readCells_locMeasure_localTrace {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : SpinMeasurementSetup.ReadCells d L ι) {τ : ℝ} (hτ : 0 < τ)
    (ψ : κ → Amp (Sites d L)) (Y : Region d L) :
    (∫ σ' : (A.setup hτ ψ).LocLabel,
        (A.setup hτ ψ).locWeight σ' * ((A.setup hτ ψ).locPair σ').localTrace Y
        ∂(A.setup hτ ψ).locMeasure) =
      ∑ r : κ, occupation d (Y ∩ A.extRegion) (ψ r).ofLp := by
  let Y' := Y ∩ A.extRegion
  have hloc_inter : ∀ σ' : (A.setup hτ ψ).LocLabel,
      (A.setup hτ ψ).locWeight σ' * ((A.setup hτ ψ).locPair σ').localTrace Y =
        (A.setup hτ ψ).locWeight σ' *
          ((A.setup hτ ψ).locPair σ').localTrace Y' := by
    intro σ'
    have h1 := holeWeight_mul_pauliPair_localTrace (stdSign (Sites d L)) A.extRegion
      ((A.setup hτ ψ).locSpinor σ'.2) ((A.setup hτ ψ).locSpinor_unit σ'.2)
      ((A.setup hτ ψ).locAmp σ') Y
    have h2 := holeWeight_mul_pauliPair_localTrace (stdSign (Sites d L)) A.extRegion
      ((A.setup hτ ψ).locSpinor σ'.2) ((A.setup hτ ψ).locSpinor_unit σ'.2)
      ((A.setup hτ ψ).locAmp σ') Y'
    have hinter : Y' ∩ A.extRegion = Y' :=
      Finset.inter_eq_left.mpr Finset.inter_subset_right
    rw [hinter] at h2
    exact h1.trans h2.symm
  have hfun1 : (fun σ' : (A.setup hτ ψ).LocLabel =>
      (A.setup hτ ψ).locWeight σ' * ((A.setup hτ ψ).locPair σ').localTrace Y) =
      fun σ' => (A.setup hτ ψ).locWeight σ' * ((A.setup hτ ψ).locPair σ').localTrace Y' :=
    funext hloc_inter
  rw [hfun1]
  have hcond : ∀ σ' : (A.setup hτ ψ).LocLabel,
      (A.setup hτ ψ).locWeight σ' * ((A.setup hτ ψ).locPair σ').localTrace Y' =
        ∫ σ'' : (A.setup hτ ψ).CompLabel,
          (A.setup hτ ψ).fullWeight ((A.setup hτ ψ).join σ' σ'') *
            ((A.setup hτ ψ).fullPair ((A.setup hτ ψ).join σ' σ'')).localTrace Y'
          ∂(A.setup hτ ψ).compMeasure := by
    intro σ'
    unfold Pair.localTrace
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    have hint_xa : ∀ x ∈ Y', ∀ a : Fin 2,
        Integrable (fun σ'' : (A.setup hτ ψ).CompLabel =>
          (A.setup hτ ψ).fullWeight ((A.setup hτ ψ).join σ' σ'') *
            (((A.setup hτ ψ).fullPair ((A.setup hτ ψ).join σ' σ'')).Γ (x, a) (x, a)).re)
          (A.setup hτ ψ).compMeasure ∧
        (∫ σ'', (A.setup hτ ψ).fullWeight ((A.setup hτ ψ).join σ' σ'') *
            (((A.setup hτ ψ).fullPair ((A.setup hτ ψ).join σ' σ'')).Γ (x, a) (x, a)).re
          ∂(A.setup hτ ψ).compMeasure) =
          (A.setup hτ ψ).locWeight σ' *
            (((A.setup hτ ψ).locPair σ').Γ (x, a) (x, a)).re := by
      intro x hx a
      have hxE : x ∈ (A.setup hτ ψ).E := (Finset.mem_inter.mp hx).2
      have hcg := (A.setup hτ ψ).conditional_gamma_entry σ' (i := (x, a)) (j := (x, a)) hxE hxE
      have hre_fun : (fun σ'' : (A.setup hτ ψ).CompLabel =>
          (A.setup hτ ψ).fullWeight ((A.setup hτ ψ).join σ' σ'') *
            (((A.setup hτ ψ).fullPair ((A.setup hτ ψ).join σ' σ'')).Γ (x, a) (x, a)).re) =
          fun σ'' => Complex.reCLM
            ((((A.setup hτ ψ).fullWeight ((A.setup hτ ψ).join σ' σ'') : ℝ) : ℂ) *
              ((A.setup hτ ψ).fullPair ((A.setup hτ ψ).join σ' σ'')).Γ (x, a) (x, a)) := by
        funext σ''
        exact (Complex.re_ofReal_mul _ _).symm
      rw [hre_fun]
      refine ⟨Complex.reCLM.integrable_comp hcg.1, ?_⟩
      rw [Complex.reCLM.integral_comp_comm hcg.1, hcg.2]
      exact Complex.re_ofReal_mul _ _
    rw [integral_finsetSum _ fun x hx =>
      integrable_finsetSum _ fun a _ => (hint_xa x hx a).1]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [integral_finsetSum _ fun a _ => (hint_xa x hx a).1]
    exact Finset.sum_congr rfl fun a _ => ((hint_xa x hx a).2).symm
  have hfun2 : (fun σ' : (A.setup hτ ψ).LocLabel =>
      (A.setup hτ ψ).locWeight σ' * ((A.setup hτ ψ).locPair σ').localTrace Y') =
      fun σ' => ∫ σ'' : (A.setup hτ ψ).CompLabel,
        (A.setup hτ ψ).fullWeight ((A.setup hτ ψ).join σ' σ'') *
          ((A.setup hτ ψ).fullPair ((A.setup hτ ψ).join σ' σ'')).localTrace Y'
        ∂(A.setup hτ ψ).compMeasure :=
    funext hcond
  rw [hfun2]
  have hslice_int : ∀ s : (A.setup hτ ψ).P₀ → ZMod (A.setup hτ ψ).N,
      Integrable (fun ω =>
        (A.setup hτ ψ).fullWeight (s, ω) * ((A.setup hτ ψ).fullPair (s, ω)).localTrace Y')
        (Body.allMeasure (Sites d L) (A.setup hτ ψ).ι) := by
    intro s
    have hm : Measurable (fun ω : (A.setup hτ ψ).ι → Spin.Label (Sites d L) =>
        (A.setup hτ ψ).fullWeight (s, ω) * ((A.setup hτ ψ).fullPair (s, ω)).localTrace Y') :=
      ((A.setup hτ ψ).measurable_fullWeight.mul
        ((A.setup hτ ψ).measurablePairFamily_full.measurable_localTrace Y')).comp
        (measurable_const.prodMk measurable_id)
    have hwt_s : Integrable (fun ω => (A.setup hτ ψ).fullWeight (s, ω))
        (Body.allMeasure (Sites d L) (A.setup hτ ψ).ι) := by
      unfold SpinMeasurementSetup.fullWeight holeWeight SpinMeasurementSetup.fullAmp
      exact integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun X _ =>
        (Body.integral_ampl (A.setup hτ ψ).cell X (toHoleCfg X ((A.setup hτ ψ).postRead s r))
          (dummy_toHoleCfg X ((A.setup hτ ψ).postRead s r))).1
    refine (hwt_s.const_mul (Y'.card : ℝ)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [norm_mul, Real.norm_of_nonneg ((A.setup hτ ψ).fullWeight_nonneg (s, ω)),
      Real.norm_of_nonneg (((A.setup hτ ψ).fullPair (s, ω)).localTrace_nonneg Y'), mul_comm]
    exact mul_le_mul_of_nonneg_right (((A.setup hτ ψ).fullPair (s, ω)).localTrace_le_card Y')
      ((A.setup hτ ψ).fullWeight_nonneg (s, ω))
  refine ((A.setup hτ ψ).integral_fullMeasure_eq_iterated
    (G := fun σ => (A.setup hτ ψ).fullWeight σ * ((A.setup hτ ψ).fullPair σ).localTrace Y')
    hslice_int).2.2.trans ?_
  exact readCells_fullMeasure_localTrace A hτ ψ Y'

lemma pair_weightedTrace_eq_sum_singleton (p : Pair d L) (w : Sites d L → ℝ) :
    p.weightedTrace w = ∑ x : Sites d L, w x * p.localTrace {x} := by
  unfold Pair.weightedTrace Pair.localTrace
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_singleton]

/-- **Exact cross-measurement equality of expected `cubeOcc`** between any `ReadCells.setup`
smooth measurement (in particular `partReadCells hp ϖ`) and `Outside.labelMean` (`2 ≤ N_read`). -/
theorem readCells_fullMeasure_cubeOcc_eq_labelMean
    {q l_reg N_read : ℕ} [NeZero N_read] (hN : 2 ≤ N_read)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : SpinMeasurementSetup.ReadCells d L ι) {τ : ℝ} (hτ : 0 < τ)
    (D : Grid d L q) (J : ℝ) {a : Sites d L} (ha : a ∈ corners d L q)
    (π : Law (Sites d L)) (Z : Region d L) (g : Wave d L) :
    let R := polaronR d (4 / J)
    (∫ σ : (A.setup hτ (waveAmp g)).FullLabel,
        (A.setup hτ (waveAmp g)).fullWeight σ *
          ((A.setup hτ (waveAmp g)).fullPair σ).cubeOcc D R a
        ∂(A.setup hτ (waveAmp g)).fullMeasure) =
      Outside.labelMean d L l_reg N_read π Z g (fun v s ω =>
        Absorb.cubeOcc (Outside.rawPair d L l_reg v
          (Outside.readWave d L l_reg N_read v Z s g) ω) D R a) := by
  intro R
  rw [Outside.labelMean_cubeOcc D J ha hN π Z g]
  let c := (rhoStarConst d * ((q : ℝ) / R) ^ d.toNat)⁻¹
  have hpt : (fun σ : (A.setup hτ (waveAmp g)).FullLabel =>
      (A.setup hτ (waveAmp g)).fullWeight σ *
        ((A.setup hτ (waveAmp g)).fullPair σ).cubeOcc D R a) =
      fun σ => c * ∑ x : Sites d L, (D.χ a x ^ 2) *
        ((A.setup hτ (waveAmp g)).fullWeight σ *
          ((A.setup hτ (waveAmp g)).fullPair σ).localTrace {x}) := by
    funext σ
    unfold Pair.cubeOcc
    rw [pair_weightedTrace_eq_sum_singleton, div_eq_inv_mul]
    rw [← mul_assoc, mul_comm ((A.setup hτ (waveAmp g)).fullWeight σ) c, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hpt, integral_const_mul,
    integral_finsetSum _ fun x _ =>
      (integrable_fullWeight_mul_localTrace (A.setup hτ (waveAmp g)) {x}).const_mul _]
  have hsum_x : (∑ x : Sites d L,
        ∫ σ : (A.setup hτ (waveAmp g)).FullLabel,
          D.χ a x ^ 2 *
            ((A.setup hτ (waveAmp g)).fullWeight σ *
              ((A.setup hτ (waveAmp g)).fullPair σ).localTrace {x})
          ∂(A.setup hτ (waveAmp g)).fullMeasure) =
      ∑ x : Sites d L, D.χ a x ^ 2 * occupation d {x} g := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_const_mul, readCells_fullMeasure_localTrace A hτ (waveAmp g) {x},
      waveAmp_occupation {x} g]
  rw [hsum_x]
  have hocc_rw : (∑ x : Sites d L, D.χ a x ^ 2 * occupation d {x} g) =
      ∑ ξ : TJConf (Sites d L), ‖g ξ‖ ^ 2 * ∑ x ∈ holes ξ, D.χ a x ^ 2 := by
    unfold occupation
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    have hfilter : (∑ x ∈ holes ξ, D.χ a x ^ 2) =
        ∑ x : Sites d L, if x ∈ holes ξ then D.χ a x ^ 2 else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [← Finset.mul_sum, hfilter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ holes ξ
    · rw [ite_eq_left hx, Finset.inter_singleton_of_mem hx, Finset.card_singleton,
        Nat.cast_one, one_mul, mul_comm]
    · rw [ite_eq_right hx, Finset.inter_singleton_of_notMem hx, Finset.card_empty,
        Nat.cast_zero, zero_mul, mul_zero, mul_zero]
  rw [hocc_rw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  unfold Grid.occ blockCount width c R
  rw [div_eq_mul_inv]
  ring

end TraceConservation

/-! ## Section 2: `.full`-cube inheritance and direct Lemma 4.5 for smooth+jittered readings -/

section SmoothLemma45

variable {d : Dim} {L : ℕ} [NeZero L]

/-- **Pointwise `.full`-cube occupancy inheritance for `ReadCells.setup`**:
under `D.allowed J b M_kind u g` with `u a = .full`, every positive-weight outcome `σ` of
`A.setup hτ (waveAmp g)` satisfies `1 - b ≤ (fullPair σ).cubeOcc D R a`. -/
theorem readCells_fullPair_cubeOcc_ge_of_full
    {q M_kind : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : SpinMeasurementSetup.ReadCells d L ι) {τ J b R : ℝ}
    (hτ : 0 < τ) (hJ : 0 < J) (hRJ : R = polaronR d (4 / J))
    (D : Grid d L q) {u : Sites d L → Kind} {g : Wave d L}
    (hf : D.allowed J b M_kind u g) {a : Sites d L} (ha : a ∈ corners d L q)
    (hfull : u a = .full)
    {σ : (A.setup hτ (waveAmp g)).FullLabel}
    (hpos : 0 < (A.setup hτ (waveAmp g)).fullWeight σ) :
    1 - b ≤ ((A.setup hτ (waveAmp g)).fullPair σ).cubeOcc D R a := by
  have hR : 0 < R := hRJ ▸ polaronR_pos d (by positivity)
  let m_cube : ℝ := rhoStarConst d * ((q : ℝ) / R) ^ d.toNat
  have hm_pos : 0 < m_cube := Outside.cube_mass_pos D hR
  let Q : Finset (Sites d L) → Prop := fun X => (1 - b) * m_cube ≤ ∑ x ∈ X, D.χ a x ^ 2
  have hsupp0 : SuppOn (fun η => Q (holes η)) (waveAmp g ()).ofLp := by
    intro η hnotQ
    have hg0 : g η = 0 := by
      by_contra hgne
      have hfit := hf.1 η hgne a ha
      rw [hfull] at hfit
      have hocc_le : 1 - b ≤ (∑ x ∈ holes η, D.χ a x ^ 2) / m_cube := by
        simpa only [Grid.fits, Grid.occ, blockCount, width, ← hRJ] using hfit.1
      exact hnotQ ((le_div_iff₀ hm_pos).mp hocc_le)
    change (g η : ℂ) = 0
    rw [hg0, Complex.ofReal_zero]
  have hsupp_read :=
    Reading.readWave_suppOn_holes d τ A.P (A.windowEquiv τ σ.1) Q hsupp0
  let r0 : (A.setup hτ (waveAmp g)).κ := ()
  have hsum_kappa : ∀ f : (A.setup hτ (waveAmp g)).κ → ℝ,
      (∑ r, f r) = f r0 := fun f => by
    have : Unique (A.setup hτ (waveAmp g)).κ := inferInstanceAs (Unique Unit)
    exact Fintype.sum_unique f
  have hamp_zero : ∀ X : Finset (Sites d L), ¬ Q X →
      (A.setup hτ (waveAmp g)).fullAmp σ r0 X = 0 := by
    intro X hnotQ
    have hto0 : toHoleCfg X ((A.setup hτ (waveAmp g)).postRead σ.1 r0) = 0 := by
      funext τ_cfg
      unfold toHoleCfg
      by_cases h0 : ∀ z ∈ X, τ_cfg z = 0
      · rw [ite_eq_left h0, congrFun (A.postRead_eq hτ (waveAmp g) σ.1 ()) (mkTJ X τ_cfg)]
        exact hsupp_read (mkTJ X τ_cfg) (by simpa only [holes_mkTJ] using hnotQ)
      · exact ite_eq_right h0
    unfold SpinMeasurementSetup.fullAmp fullHoleAmp Body.ampl
    simp [hto0]
  have htrace_id :
      (A.setup hτ (waveAmp g)).fullWeight σ *
        (((A.setup hτ (waveAmp g)).fullPair σ).cubeOcc D R a * m_cube) =
      ∑ X : Finset (Sites d L),
        (∑ x ∈ X, D.χ a x ^ 2) * ‖(A.setup hτ (waveAmp g)).fullAmp σ r0 X‖ ^ 2 := by
    have hcm : ((A.setup hτ (waveAmp g)).fullPair σ).cubeOcc D R a * m_cube =
        ((A.setup hτ (waveAmp g)).fullPair σ).weightedTrace (fun x => D.χ a x ^ 2) :=
      div_mul_cancel₀ _ hm_pos.ne'
    rw [hcm, pair_weightedTrace_eq_sum_singleton, Finset.mul_sum]
    have hsite : ∀ x : Sites d L,
        (A.setup hτ (waveAmp g)).fullWeight σ *
          (D.χ a x ^ 2 * ((A.setup hτ (waveAmp g)).fullPair σ).localTrace {x}) =
        D.χ a x ^ 2 * ∑ X : Finset (Sites d L),
          ((X ∩ {x}).card : ℝ) * ‖(A.setup hτ (waveAmp g)).fullAmp σ r0 X‖ ^ 2 := by
      intro x
      rw [← mul_assoc, mul_comm ((A.setup hτ (waveAmp g)).fullWeight σ) (D.χ a x ^ 2), mul_assoc]
      congr 1
      have htr := holeWeight_mul_pauliPair_localTrace (stdSign (Sites d L)) Finset.univ
        ((A.setup hτ (waveAmp g)).fullSpinor σ.2) ((A.setup hτ (waveAmp g)).fullSpinor_unit σ.2)
        ((A.setup hτ (waveAmp g)).fullAmp σ) {x}
      rw [Finset.inter_univ] at htr
      exact htr.trans (hsum_kappa _)
    simp_rw [hsite, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X _ => ?_
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    have hfilter : (∑ x ∈ X, D.χ a x ^ 2) =
        ∑ x : Sites d L, if x ∈ X then D.χ a x ^ 2 else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hfilter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ X
    · rw [ite_eq_left hx, Finset.inter_singleton_of_mem hx, Finset.card_singleton,
        Nat.cast_one, mul_one]
    · rw [ite_eq_right hx, Finset.inter_singleton_of_notMem hx, Finset.card_empty,
        Nat.cast_zero, mul_zero]
  have hlower :
      ((1 - b) * m_cube) * (A.setup hτ (waveAmp g)).fullWeight σ ≤
      (A.setup hτ (waveAmp g)).fullWeight σ *
        (((A.setup hτ (waveAmp g)).fullPair σ).cubeOcc D R a * m_cube) := by
    rw [htrace_id]
    have hw_eq : (A.setup hτ (waveAmp g)).fullWeight σ =
        ∑ X : Finset (Sites d L), ‖(A.setup hτ (waveAmp g)).fullAmp σ r0 X‖ ^ 2 := by
      unfold SpinMeasurementSetup.fullWeight holeWeight
      exact hsum_kappa _
    rw [hw_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun X _ => ?_
    by_cases hQX : Q X
    · exact mul_le_mul_of_nonneg_right hQX (sq_nonneg _)
    · rw [hamp_zero X hQX, norm_zero, sq, mul_zero, mul_zero, mul_zero]
  have h1 : (1 - b) * m_cube ≤ ((A.setup hτ (waveAmp g)).fullPair σ).cubeOcc D R a * m_cube :=
    le_of_mul_le_mul_left (by simpa only [mul_comm] using hlower) hpos
  exact le_of_mul_le_mul_right h1 hm_pos

lemma integrable_fullWeight_mul_rawBadCharge (M : SpinMeasurementSetup d L)
    {R w : ℝ} (K : Cells d L R w) (η₀ : ℝ) (Y : Region d L) :
    Integrable
      (fun σ : M.FullLabel => M.fullWeight σ * K.rawBadCharge η₀ (M.fullPair σ) (M.fullOmega σ.1) Y)
      M.fullMeasure := by
  classical
  unfold Cells.rawBadCharge
  simp_rw [Finset.mul_sum]
  refine integrable_finsetSum _ fun z_K _ => ?_
  have hm : Measurable (fun σ : M.FullLabel =>
      M.fullWeight σ *
        (if (M.fullPair σ).badAt (M.fullOmega σ.1) R η₀ (K.large z_K) then
          1 + (M.fullPair σ).localTrace (K.large z_K) else 0)) :=
    M.measurable_fullWeight.mul
      (Measurable.ite (M.measurablePairFamily_full.measurableSet_badAt R η₀ (K.large z_K))
        (measurable_const.add
          (M.measurablePairFamily_full.measurable_localTrace (K.large z_K)))
        measurable_const)
  refine (M.integral_fullWeight.1.const_mul (1 + ((K.large z_K).card : ℝ))).mono'
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun σ => ?_)
  rw [norm_mul, Real.norm_of_nonneg (M.fullWeight_nonneg σ), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (M.fullWeight_nonneg σ)
  split_ifs
  · rw [Real.norm_of_nonneg (add_nonneg zero_le_one ((M.fullPair σ).localTrace_nonneg _))]
    linarith [(M.fullPair σ).localTrace_le_card (K.large z_K)]
  · rw [norm_zero]
    exact add_nonneg zero_le_one (Nat.cast_nonneg _)

lemma integrable_fullWeight_mul_rawEmptyVolume (M : SpinMeasurementSetup d L)
    {R w : ℝ} (hR : 0 < R) (K : Cells d L R w) (η₀ : ℝ) (Y : Region d L) :
    Integrable
      (fun σ : M.FullLabel =>
        M.fullWeight σ * K.rawEmptyVolume η₀ (M.fullPair σ) (M.fullOmega σ.1) Y)
      M.fullMeasure := by
  classical
  unfold Cells.rawEmptyVolume
  simp_rw [Finset.mul_sum]
  refine integrable_finsetSum _ fun z_K _ => ?_
  have hm : Measurable (fun σ : M.FullLabel =>
      M.fullWeight σ *
        (if (M.fullPair σ).emptyAt (M.fullOmega σ.1) R η₀ (K.large z_K) then
          vol d R (K.box z_K) else 0)) :=
    M.measurable_fullWeight.mul
      (Measurable.ite (M.measurablePairFamily_full.measurableSet_emptyAt R η₀ (K.large z_K))
        measurable_const measurable_const)
  have hvol_nn : 0 ≤ vol d R (K.box z_K) :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg hR.le _)
  refine (M.integral_fullWeight.1.const_mul (vol d R (K.box z_K))).mono'
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun σ => ?_)
  rw [norm_mul, Real.norm_of_nonneg (M.fullWeight_nonneg σ), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (M.fullWeight_nonneg σ)
  split_ifs
  · rw [Real.norm_of_nonneg hvol_nn]
  · rw [norm_zero]; exact hvol_nn

/-- Smooth+jittered complete-partition bad-charge observable (uniform average over
`ϖ : Geometry.PartSample d.toNat L m l` at threshold `2 * η`, matching `Exterior.beta`). -/
def smoothPartBeta {m l : ℕ} (hp : Geometry.ValidCellParams L m l)
    {τ : ℝ} (hτ : 0 < τ) (q : ℕ) {R w : ℝ} (K : Cells d L R w) (η : ℝ)
    (g : Wave d L) (a : Sites d L) : ℝ :=
  (∑ ϖ : Geometry.PartSample d.toNat L m l,
    ∫ σ : ((partReadCells hp ϖ).setup hτ (waveAmp g)).FullLabel,
      ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ *
        K.rawBadCharge (2 * η) (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ)
          (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1) (enlarged d L q a)
      ∂((partReadCells hp ϖ).setup hτ (waveAmp g)).fullMeasure) /
    (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ)

/-- Smooth+jittered complete-partition empty-volume observable (uniform average over
`ϖ : Geometry.PartSample d.toNat L m l` at threshold `2 * η`, matching `Exterior.empty`). -/
def smoothPartEmpty {m l : ℕ} (hp : Geometry.ValidCellParams L m l)
    {τ : ℝ} (hτ : 0 < τ) (q : ℕ) {R w : ℝ} (K : Cells d L R w) (η : ℝ)
    (g : Wave d L) (a : Sites d L) : ℝ :=
  (∑ ϖ : Geometry.PartSample d.toNat L m l,
    ∫ σ : ((partReadCells hp ϖ).setup hτ (waveAmp g)).FullLabel,
      ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ *
        K.rawEmptyVolume (2 * η) (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ)
          (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1) (enlarged d L q a)
      ∂((partReadCells hp ϖ).setup hτ (waveAmp g)).fullMeasure) /
    (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ)

lemma smoothPartBeta_nonneg {m l : ℕ} (hp : Geometry.ValidCellParams L m l)
    {τ : ℝ} (hτ : 0 < τ) (q : ℕ) {R w : ℝ} (K : Cells d L R w) (η : ℝ)
    (g : Wave d L) (a : Sites d L) :
    0 ≤ smoothPartBeta hp hτ q K η g a := by
  unfold smoothPartBeta
  refine div_nonneg (Finset.sum_nonneg fun ϖ _ => integral_nonneg fun σ => ?_)
    (Nat.cast_nonneg _)
  exact mul_nonneg (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight_nonneg σ)
    (K.rawBad_nonneg _ _ _ _)

/-- **Direct volume-capped Lemma 4.5 empty-volume estimate for the smooth+jittered measurement**:
whenever `D.allowed J b M_kind u g`, `nsq g = 1`, `0 ≤ 2 * η ≤ b`, and every neighbor in
`neighborhood d q 1 a` has `u x = .full`, `smoothPartEmpty` is bounded by `B * b * s₁^d` plus `C`
times the neighbor sum of `min (smoothPartBeta x) (s₁^d)`. -/
theorem smoothPartEmpty_le (d : Dim) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
      ∀ {L q m l M_kind : ℕ} [NeZero L] (hp : Geometry.ValidCellParams L m l)
        (D : Grid d L q) {R w J b τ η : ℝ} (K : Cells d L R w)
        {u : Sites d L → Kind} {g : Wave d L} (hτ : 0 < τ),
        0 < J → R = polaronR d (4 / J) → 0 < R → 1 ≤ w → w ≤ 3 * ((q : ℝ) / R) →
        0 ≤ b → 0 ≤ η → 2 * η ≤ b →
        D.allowed J b M_kind u g → nsq g = 1 →
        ∀ a ∈ corners d L q, (∀ x ∈ neighborhood d q 1 a, u x = .full) →
        let s₁ := (q : ℝ) / R
        smoothPartEmpty hp hτ q K η g a ≤
          B * b * s₁ ^ d.toNat +
            C * ∑ x ∈ neighborhood d q 1 a, min (smoothPartBeta hp hτ q K η g x) (s₁ ^ d.toNat) := by
  obtain ⟨C_b, C_bad, hC_b, hC_bad, hdet⟩ := raw_empty_bound d
  refine ⟨C_b, max C_bad (3 ^ d.toNat), hC_b, hC_bad.trans_le (le_max_left _ _), ?_⟩
  intro L q m l M_kind _ hp D R w J b τ η K u g hτ hJ hRJ hR hw1 hw3 hb hη h2ηb hf hu a ha hfull
  let s₁ := (q : ℝ) / R
  have hH_nn : 0 ≤ s₁ ^ d.toNat := pow_nonneg (div_nonneg (Nat.cast_nonneg q) hR.le) _
  have hcard_pos : (0 : ℝ) < (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hper_part : ∀ ϖ : Geometry.PartSample d.toNat L m l,
      (∫ σ : ((partReadCells hp ϖ).setup hτ (waveAmp g)).FullLabel,
          ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ *
            K.rawEmptyVolume (2 * η) (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ)
              (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1) (enlarged d L q a)
          ∂((partReadCells hp ϖ).setup hτ (waveAmp g)).fullMeasure) ≤
        C_b * b * s₁ ^ d.toNat +
          C_bad * ∑ x ∈ neighborhood d q 1 a,
            (∫ σ : ((partReadCells hp ϖ).setup hτ (waveAmp g)).FullLabel,
              ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ *
                K.rawBadCharge (2 * η) (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ)
                  (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1) (enlarged d L q x)
              ∂((partReadCells hp ϖ).setup hτ (waveAmp g)).fullMeasure) ∧
      (∫ σ : ((partReadCells hp ϖ).setup hτ (waveAmp g)).FullLabel,
          ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ *
            K.rawEmptyVolume (2 * η) (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ)
              (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1) (enlarged d L q a)
          ∂((partReadCells hp ϖ).setup hτ (waveAmp g)).fullMeasure) ≤
        (3 : ℝ) ^ d.toNat * s₁ ^ d.toNat := by
    intro ϖ
    have hmass1 :
        (∫ σ : ((partReadCells hp ϖ).setup hτ (waveAmp g)).FullLabel,
          ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ
          ∂((partReadCells hp ϖ).setup hτ (waveAmp g)).fullMeasure) = 1 :=
      (((partReadCells hp ϖ).setup hτ (waveAmp g)).integral_fullWeight.2).trans
        ((waveAmp_norm_sq g).trans hu)
    have hint_emp := integrable_fullWeight_mul_rawEmptyVolume
      ((partReadCells hp ϖ).setup hτ (waveAmp g)) hR K (2 * η) (enlarged d L q a)
    have hint_wt := ((partReadCells hp ϖ).setup hτ (waveAmp g)).integral_fullWeight.1
    have hint_bad : ∀ x : Sites d L,
        Integrable (fun σ : ((partReadCells hp ϖ).setup hτ (waveAmp g)).FullLabel =>
          ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ *
            K.rawBadCharge (2 * η) (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ)
              (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1) (enlarged d L q x))
          ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullMeasure :=
      fun x => integrable_fullWeight_mul_rawBadCharge
        ((partReadCells hp ϖ).setup hτ (waveAmp g)) K (2 * η) (enlarged d L q x)
    refine ⟨?_, ?_⟩
    · have hpt_le : ∀ σ : ((partReadCells hp ϖ).setup hτ (waveAmp g)).FullLabel,
          ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ *
            K.rawEmptyVolume (2 * η) (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ)
              (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1) (enlarged d L q a) ≤
          ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ * (C_b * b * s₁ ^ d.toNat) +
            C_bad * ∑ x ∈ neighborhood d q 1 a,
              (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ *
                K.rawBadCharge (2 * η) (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ)
                  (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1) (enlarged d L q x)) := by
        intro σ
        rcases (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight_nonneg σ).eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul, zero_mul, zero_add]
          simp_rw [zero_mul]
          rw [Finset.sum_const_zero, mul_zero]
        · have hd := hdet D K (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ)
            (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1) b (2 * η) a
            (Finset.subset_univ _) hR hw1 hw3 hb (by linarith) h2ηb ha
            (fun x hx => readCells_fullPair_cubeOcc_ge_of_full (partReadCells hp ϖ) hτ hJ hRJ D
              hf (Absorb.neighborhood_subset_corners D.divides ha hx) (hfull x hx) hpos)
          have hmul := mul_le_mul_of_nonneg_left hd hpos.le
          refine hmul.trans_eq ?_
          rw [mul_add]
          congr 1
          rw [← mul_assoc,
            mul_comm (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ) C_bad,
            mul_assoc, Finset.mul_sum]
      have hint_rhs : Integrable (fun σ : ((partReadCells hp ϖ).setup hτ (waveAmp g)).FullLabel =>
          ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ * (C_b * b * s₁ ^ d.toNat) +
            C_bad * ∑ x ∈ neighborhood d q 1 a,
              (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ *
                K.rawBadCharge (2 * η) (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ)
                  (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1) (enlarged d L q x)))
          ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullMeasure :=
        (hint_wt.mul_const _).add
          ((integrable_finsetSum _ fun x _ => hint_bad x).const_mul C_bad)
      refine (integral_mono hint_emp hint_rhs hpt_le).trans_eq ?_
      rw [integral_add (hint_wt.mul_const _)
          ((integrable_finsetSum _ fun x _ => hint_bad x).const_mul C_bad),
        integral_mul_const, hmass1, one_mul, integral_const_mul,
        integral_finsetSum _ fun x _ => hint_bad x]
    · have hpt_cap : ∀ σ : ((partReadCells hp ϖ).setup hτ (waveAmp g)).FullLabel,
          ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ *
            K.rawEmptyVolume (2 * η) (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ)
              (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1) (enlarged d L q a) ≤
          ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ *
            ((3 : ℝ) ^ d.toNat * s₁ ^ d.toNat) := fun σ =>
        mul_le_mul_of_nonneg_left
          (K.rawEmpty_three hR D (2 * η) (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ)
            (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1) ha)
          (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight_nonneg σ)
      refine (integral_mono hint_emp (hint_wt.mul_const _) hpt_cap).trans_eq ?_
      rw [integral_mul_const, hmass1, one_mul]
  have huncapped :
      smoothPartEmpty hp hτ q K η g a ≤
        C_b * b * s₁ ^ d.toNat +
          C_bad * ∑ x ∈ neighborhood d q 1 a, smoothPartBeta hp hτ q K η g x := by
    unfold smoothPartEmpty smoothPartBeta
    have hnum :
        (∑ ϖ : Geometry.PartSample d.toNat L m l,
          ∫ σ : ((partReadCells hp ϖ).setup hτ (waveAmp g)).FullLabel,
            ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ *
              K.rawEmptyVolume (2 * η) (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ)
                (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1) (enlarged d L q a)
            ∂((partReadCells hp ϖ).setup hτ (waveAmp g)).fullMeasure) ≤
        (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ) * (C_b * b * s₁ ^ d.toNat) +
          C_bad * ∑ x ∈ neighborhood d q 1 a,
            ∑ ϖ : Geometry.PartSample d.toNat L m l,
              ∫ σ : ((partReadCells hp ϖ).setup hτ (waveAmp g)).FullLabel,
                ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ *
                  K.rawBadCharge (2 * η) (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ)
                    (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1) (enlarged d L q x)
                ∂((partReadCells hp ϖ).setup hτ (waveAmp g)).fullMeasure := by
      refine (Finset.sum_le_sum fun ϖ _ => (hper_part ϖ).1).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, Finset.sum_comm]
    have hdiv := div_le_div_of_nonneg_right hnum hcard_pos.le
    refine hdiv.trans_eq ?_
    rw [add_div, mul_div_cancel_left₀ _ hcard_pos.ne', mul_div_assoc]
    congr 2
    exact Finset.sum_div _ _ _
  have hmax : smoothPartEmpty hp hτ q K η g a ≤ (3 : ℝ) ^ d.toNat * s₁ ^ d.toNat := by
    unfold smoothPartEmpty
    rw [div_le_iff₀ hcard_pos]
    refine (Finset.sum_le_sum fun ϖ _ => (hper_part ϖ).2).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  exact clip_price hH_nn (mul_nonneg (mul_nonneg hC_b.le hb) hH_nn) hC_bad.le
    hmax (fun x _ => smoothPartBeta_nonneg hp hτ q K η g x) huncapped

omit [NeZero L] in
private lemma neighborhood_one_subset_two (q : ℕ) (a : Sites d L) :
    neighborhood d q 1 a ⊆ neighborhood d q 2 a := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
  refine Finset.mem_image.mpr ⟨k, Fintype.mem_piFinset.mpr fun i => ?_, rfl⟩
  have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk i)
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- **Specialization of `smoothPartEmpty_le` to `collarBoundary d q (Absorb.outerRegion d L q u r)`**
(and in particular every `a ∈ surfaceCubes d q (Absorb.outerRegion d L q u r)` when `10 ≤ r` and
`r + 10 ≤ M_kind`). -/
theorem smoothPartEmpty_collarBoundary_le (d : Dim) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
      ∀ {L q m l M_kind r : ℕ} [NeZero L] (hp : Geometry.ValidCellParams L m l)
        (D : Grid d L q) {R w J b τ η : ℝ} (K : Cells d L R w)
        {u : Sites d L → Kind} {g : Wave d L} (hτ : 0 < τ),
        0 < J → R = polaronR d (4 / J) → 0 < R → 1 ≤ w → w ≤ 3 * ((q : ℝ) / R) →
        0 ≤ b → 0 ≤ η → 2 * η ≤ b →
        10 ≤ r → r + 10 ≤ M_kind →
        D.allowed J b M_kind u g → nsq g = 1 →
        ∀ a ∈ Absorb.collarBoundary d q (Absorb.outerRegion d L q u r),
        let s₁ := (q : ℝ) / R
        smoothPartEmpty hp hτ q K η g a ≤
          B * b * s₁ ^ d.toNat +
            C * ∑ x ∈ neighborhood d q 1 a, min (smoothPartBeta hp hτ q K η g x) (s₁ ^ d.toNat) := by
  obtain ⟨B, C, hB, hC, hmain⟩ := smoothPartEmpty_le d
  refine ⟨B, C, hB, hC, ?_⟩
  intro L q m l M_kind r _ hp D R w J b τ η K u g hτ hJ hRJ hR hw1 hw3 hb hη h2ηb hr hrM hf hu a ha
  exact hmain hp D K hτ hJ hRJ hR hw1 hw3 hb hη h2ηb hf hu
    a (Absorb.collarBoundary_subset_corners D.divides _ ha)
    (fun x hx => Absorb.full_near_collarBoundary D hr hrM hf ha (neighborhood_one_subset_two q a hx))

end SmoothLemma45

/-! ## Section 3: Unconditional cross-measurement Markov bound (`eBad` vs `Outside` / `Exterior.beta`) -/

section CrossMeasurementMarkov

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Pointwise Markov inequality on `Pair.eBad`: since `eBad` implies `¬ eEmpty` (`η' < localTrace`),
`1 + localTrace (B ∩ E) ≤ (1 + 1 / η') * localTrace (B ∩ E)` whenever `0 < η'`. -/
lemma eBad_one_add_localTrace_le (p : Pair d L) (R : ℝ) {η' : ℝ} (hη' : 0 < η')
    (E B : Region d L) :
    open Classical in
    (if p.eBad R η' E B then 1 + p.localTrace (B ∩ E) else 0) ≤
      (1 + 1 / η') * p.localTrace (B ∩ E) := by
  classical
  have htr_nn : 0 ≤ p.localTrace (B ∩ E) := p.localTrace_nonneg (B ∩ E)
  by_cases hbad : p.eBad R η' E B
  · rw [ite_eq_left hbad]
    have hgt : η' < p.localTrace (B ∩ E) := lt_of_not_ge hbad.2
    have hone : (1 : ℝ) ≤ (1 / η') * p.localTrace (B ∩ E) := by
      rw [one_div_mul_eq_div, one_le_div hη']
      exact hgt.le
    linarith
  · rw [ite_eq_right hbad]
    exact mul_nonneg (by positivity) htr_nn

/-- Pointwise upper bound on `p.localTrace B` across the trichotomy `badAt` / `emptyAt` / `fullAt`. -/
lemma localTrace_le_badAt_add_eta_add_fullAt (p : Pair d L) (Ω B : Region d L)
    {R η₀ : ℝ} (hR : 0 < R) (hη0 : 0 ≤ η₀) (hη1 : η₀ ≤ 1) :
    open Classical in
    p.localTrace B ≤
      (if p.badAt Ω R η₀ B then 1 + p.localTrace B else 0) +
        η₀ +
        (rhoStarConst d * vol d R B + 1) * (if p.fullAt Ω R η₀ B then 1 else 0) := by
  classical
  have hCB_nn : 0 ≤ rhoStarConst d * vol d R B + 1 := by
    have := Sec1.rhoStarConst_pos d
    unfold vol
    positivity
  by_cases hbad : p.badAt Ω R η₀ B
  · rw [ite_eq_left hbad]
    have hfull_nn : 0 ≤ (rhoStarConst d * vol d R B + 1) *
        (if p.fullAt Ω R η₀ B then (1 : ℝ) else 0) := by
      split_ifs
      · linarith
      · rw [mul_zero]
    linarith
  · rw [ite_eq_right hbad, zero_add]
    by_cases hfull : p.fullAt Ω R η₀ B
    · rw [ite_eq_left hfull, mul_one]
      linarith [p.localTrace_le_of_not_badAt hR hη1 hbad]
    · rw [ite_eq_right hfull, mul_zero, add_zero]
      have hemp : p.emptyAt Ω R η₀ B := by
        unfold Pair.badAt at hbad
        tauto
      exact hemp.2

private lemma measurablePairFamily_outside_rawPair (l : ℕ) (v : Sites d L)
    (Ω : Region d L) (φ : TJConf (Sites d L) → ℂ) :
    MeasurablePairFamily (Outside.rawPair d L l v φ) (fun _ => Ω) where
  measurable_χ x i := Outside.measurable_labelSpinor (l := l) v x i
  measurable_Γ p q := by
    simpa only [Outside.rawPair_Γ] using Outside.measurable_rawDensityMatrix (l := l) v φ p q
  measurable_mem_Ω x := by
    by_cases hx : x ∈ Ω <;> simp [hx]

/-- **Direct unconditional cross-measurement Markov bound on a single cell `B`**:
bounds the `eBad` expectation of any `ReadCells.setup` smooth measurement by `(1 + 1 / η')` times
the Phase+Regular `Outside.labelMean` `badAt` expectation, `η₀ * nsq g`, and the Phase+Regular
`fullAt` weight. -/
theorem readCells_eBad_le_phase_labelMean
    {l_reg N_read : ℕ} [NeZero N_read] (hN : 2 ≤ N_read)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : SpinMeasurementSetup.ReadCells d L ι)
    {τ R η' η₀ : ℝ} (hτ : 0 < τ) (hR : 0 < R) (hη' : 0 < η')
    (hη0 : 0 ≤ η₀) (hη1 : η₀ ≤ 1)
    (π : Law (Sites d L)) (Z B : Region d L) (τ_phase : ℝ) (g : Wave d L) :
    open Classical in
    (∫ σ' : (A.setup hτ (waveAmp g)).LocLabel,
        (A.setup hτ (waveAmp g)).locWeight σ' *
          (if ((A.setup hτ (waveAmp g)).locPair σ').eBad R η' A.extRegion B then
            1 + ((A.setup hτ (waveAmp g)).locPair σ').localTrace (B ∩ A.extRegion) else 0)
        ∂(A.setup hτ (waveAmp g)).locMeasure) ≤
      (1 + 1 / η') *
        (Outside.labelMean d L l_reg N_read π Z g (fun v s ω =>
            let p := Outside.rawPair d L l_reg v (Outside.readWave d L l_reg N_read v Z s g) ω
            let Ω := Outside.lowExchangeRegion d L l_reg N_read τ_phase v Z s
            if p.badAt Ω R η₀ B then 1 + p.localTrace B else 0) +
          η₀ * nsq g +
          (rhoStarConst d * vol d R B + 1) *
            Outside.labelMean d L l_reg N_read π Z g (fun v s ω =>
              let p := Outside.rawPair d L l_reg v (Outside.readWave d L l_reg N_read v Z s g) ω
              let Ω := Outside.lowExchangeRegion d L l_reg N_read τ_phase v Z s
              if p.fullAt Ω R η₀ B then 1 else 0)) := by
  classical
  have hm_ebad : Measurable (fun σ' : (A.setup hτ (waveAmp g)).LocLabel =>
      (A.setup hτ (waveAmp g)).locWeight σ' *
        (if ((A.setup hτ (waveAmp g)).locPair σ').eBad R η' A.extRegion B then
          1 + ((A.setup hτ (waveAmp g)).locPair σ').localTrace (B ∩ A.extRegion) else 0)) :=
    (A.setup hτ (waveAmp g)).measurable_locWeight.mul
      (Measurable.ite
        ((A.setup hτ (waveAmp g)).measurablePairFamily_loc.measurableSet_eBad R η' A.extRegion B)
        (measurable_const.add
          ((A.setup hτ (waveAmp g)).measurablePairFamily_loc.measurable_localTrace
            (B ∩ A.extRegion)))
        measurable_const)
  have hint_ebad : Integrable (fun σ' : (A.setup hτ (waveAmp g)).LocLabel =>
      (A.setup hτ (waveAmp g)).locWeight σ' *
        (if ((A.setup hτ (waveAmp g)).locPair σ').eBad R η' A.extRegion B then
          1 + ((A.setup hτ (waveAmp g)).locPair σ').localTrace (B ∩ A.extRegion) else 0))
      (A.setup hτ (waveAmp g)).locMeasure := by
    refine ((A.setup hτ (waveAmp g)).integral_locWeight.1.const_mul
        (1 + ((B ∩ A.extRegion).card : ℝ))).mono'
      hm_ebad.aestronglyMeasurable (Filter.Eventually.of_forall fun σ' => ?_)
    rw [norm_mul, Real.norm_of_nonneg ((A.setup hτ (waveAmp g)).locWeight_nonneg σ'), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ ((A.setup hτ (waveAmp g)).locWeight_nonneg σ')
    split_ifs
    · rw [Real.norm_of_nonneg
        (add_nonneg zero_le_one (((A.setup hτ (waveAmp g)).locPair σ').localTrace_nonneg _))]
      linarith [((A.setup hτ (waveAmp g)).locPair σ').localTrace_le_card (B ∩ A.extRegion)]
    · rw [norm_zero]; exact add_nonneg zero_le_one (Nat.cast_nonneg _)
  have hint_tr := integrable_locWeight_mul_localTrace (A.setup hτ (waveAmp g)) (B ∩ A.extRegion)
  have hstep1 :
      (∫ σ' : (A.setup hτ (waveAmp g)).LocLabel,
          (A.setup hτ (waveAmp g)).locWeight σ' *
            (if ((A.setup hτ (waveAmp g)).locPair σ').eBad R η' A.extRegion B then
              1 + ((A.setup hτ (waveAmp g)).locPair σ').localTrace (B ∩ A.extRegion) else 0)
          ∂(A.setup hτ (waveAmp g)).locMeasure) ≤
        (1 + 1 / η') * occupation d B g := by
    have hpt : ∀ σ' : (A.setup hτ (waveAmp g)).LocLabel,
        (A.setup hτ (waveAmp g)).locWeight σ' *
          (if ((A.setup hτ (waveAmp g)).locPair σ').eBad R η' A.extRegion B then
            1 + ((A.setup hτ (waveAmp g)).locPair σ').localTrace (B ∩ A.extRegion) else 0) ≤
        (1 + 1 / η') *
          ((A.setup hτ (waveAmp g)).locWeight σ' *
            ((A.setup hτ (waveAmp g)).locPair σ').localTrace (B ∩ A.extRegion)) := by
      intro σ'
      have h := mul_le_mul_of_nonneg_left
        (eBad_one_add_localTrace_le ((A.setup hτ (waveAmp g)).locPair σ') R hη' A.extRegion B)
        ((A.setup hτ (waveAmp g)).locWeight_nonneg σ')
      linarith
    refine (integral_mono hint_ebad (hint_tr.const_mul (1 + 1 / η')) hpt).trans ?_
    rw [integral_const_mul, readCells_locMeasure_localTrace A hτ (waveAmp g) (B ∩ A.extRegion),
      waveAmp_occupation]
    have hinter : (B ∩ A.extRegion) ∩ A.extRegion = B ∩ A.extRegion :=
      Finset.inter_eq_left.mpr Finset.inter_subset_right
    rw [hinter]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold occupation
    exact Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card
        (Finset.inter_subset_inter_left Finset.inter_subset_left)))
      (sq_nonneg _)
  refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← Outside.labelMean_rawPair_localTrace (l := l_reg) hN π Z B g]
  have hint_bad : ∀ (v : Sites d L) (s : Sites d L → ZMod N_read),
      Integrable (fun ω =>
        Outside.spinLabelWeight d L l_reg v (Outside.readWave d L l_reg N_read v Z s g) ω *
          (if (Outside.rawPair d L l_reg v (Outside.readWave d L l_reg N_read v Z s g) ω).badAt
              (Outside.lowExchangeRegion d L l_reg N_read τ_phase v Z s) R η₀ B then
            1 + (Outside.rawPair d L l_reg v
              (Outside.readWave d L l_reg N_read v Z s g) ω).localTrace B
          else 0))
        (Body.allMeasure (Sites d L) (Sites d L)) := by
    intro v s
    let φ := Outside.readWave d L l_reg N_read v Z s g
    let Ω := Outside.lowExchangeRegion d L l_reg N_read τ_phase v Z s
    have hmp := measurablePairFamily_outside_rawPair (d := d) (L := L) l_reg v Ω φ
    have hm : Measurable (fun ω =>
        Outside.spinLabelWeight d L l_reg v φ ω *
          (if (Outside.rawPair d L l_reg v φ ω).badAt Ω R η₀ B then
            1 + (Outside.rawPair d L l_reg v φ ω).localTrace B
          else 0)) :=
      (Outside.measurable_spinLabelWeight (l := l_reg) v φ).mul
        (Measurable.ite (hmp.measurableSet_badAt R η₀ B)
          (measurable_const.add (hmp.measurable_localTrace B)) measurable_const)
    refine ((Outside.integral_spinLabelWeight (d := d) (L := L) (l := l_reg) v φ).1.mul_const
        (1 + (B.card : ℝ))).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [norm_mul, Real.norm_of_nonneg (Outside.spinLabelWeight_nonneg (l := l_reg) v φ ω)]
    refine mul_le_mul_of_nonneg_left ?_ (Outside.spinLabelWeight_nonneg (l := l_reg) v φ ω)
    split_ifs
    · rw [Real.norm_of_nonneg (add_nonneg zero_le_one
        ((Outside.rawPair d L l_reg v φ ω).localTrace_nonneg B))]
      linarith [(Outside.rawPair d L l_reg v φ ω).localTrace_le_card B]
    · rw [norm_zero]; exact add_nonneg zero_le_one (Nat.cast_nonneg _)
  have hint_const : ∀ (v : Sites d L) (s : Sites d L → ZMod N_read),
      Integrable (fun ω =>
        Outside.spinLabelWeight d L l_reg v (Outside.readWave d L l_reg N_read v Z s g) ω * η₀)
        (Body.allMeasure (Sites d L) (Sites d L)) :=
    fun v s => (Outside.integral_spinLabelWeight (d := d) (L := L) (l := l_reg) v _).1.mul_const η₀
  have hint_full : ∀ (v : Sites d L) (s : Sites d L → ZMod N_read),
      Integrable (fun ω =>
        Outside.spinLabelWeight d L l_reg v (Outside.readWave d L l_reg N_read v Z s g) ω *
          ((rhoStarConst d * vol d R B + 1) *
            if (Outside.rawPair d L l_reg v (Outside.readWave d L l_reg N_read v Z s g) ω).fullAt
                (Outside.lowExchangeRegion d L l_reg N_read τ_phase v Z s) R η₀ B then 1 else 0))
        (Body.allMeasure (Sites d L) (Sites d L)) := by
    intro v s
    let φ := Outside.readWave d L l_reg N_read v Z s g
    let Ω := Outside.lowExchangeRegion d L l_reg N_read τ_phase v Z s
    have hmp := measurablePairFamily_outside_rawPair (d := d) (L := L) l_reg v Ω φ
    have hm : Measurable (fun ω =>
        Outside.spinLabelWeight d L l_reg v φ ω *
          ((rhoStarConst d * vol d R B + 1) *
            if (Outside.rawPair d L l_reg v φ ω).fullAt Ω R η₀ B then (1 : ℝ) else 0)) :=
      (Outside.measurable_spinLabelWeight (l := l_reg) v φ).mul
        (measurable_const.mul (Measurable.ite (hmp.measurableSet_fullAt R η₀ B)
          measurable_const measurable_const))
    have hCB_nn : 0 ≤ rhoStarConst d * vol d R B + 1 := by
      have := Sec1.rhoStarConst_pos d
      unfold vol; positivity
    refine ((Outside.integral_spinLabelWeight (d := d) (L := L) (l := l_reg) v φ).1.mul_const
        (rhoStarConst d * vol d R B + 1)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [norm_mul, Real.norm_of_nonneg (Outside.spinLabelWeight_nonneg (l := l_reg) v φ ω)]
    refine mul_le_mul_of_nonneg_left ?_ (Outside.spinLabelWeight_nonneg (l := l_reg) v φ ω)
    split_ifs
    · rw [mul_one, Real.norm_of_nonneg hCB_nn]
    · rw [mul_zero, norm_zero]; exact hCB_nn
  have hint_bad_const : ∀ (v : Sites d L) (s : Sites d L → ZMod N_read),
      Integrable (fun ω =>
        Outside.spinLabelWeight d L l_reg v (Outside.readWave d L l_reg N_read v Z s g) ω *
          ((if (Outside.rawPair d L l_reg v (Outside.readWave d L l_reg N_read v Z s g) ω).badAt
              (Outside.lowExchangeRegion d L l_reg N_read τ_phase v Z s) R η₀ B then
            1 + (Outside.rawPair d L l_reg v
              (Outside.readWave d L l_reg N_read v Z s g) ω).localTrace B
          else 0) + η₀))
        (Body.allMeasure (Sites d L) (Sites d L)) :=
    fun v s => by
      have h := (hint_bad v s).add (hint_const v s)
      simpa only [Pi.add_def, mul_add] using h
  have hint_rhs_all : ∀ (v : Sites d L) (s : Sites d L → ZMod N_read),
      Integrable (fun ω =>
        Outside.spinLabelWeight d L l_reg v (Outside.readWave d L l_reg N_read v Z s g) ω *
          (((if (Outside.rawPair d L l_reg v (Outside.readWave d L l_reg N_read v Z s g) ω).badAt
              (Outside.lowExchangeRegion d L l_reg N_read τ_phase v Z s) R η₀ B then
            1 + (Outside.rawPair d L l_reg v
              (Outside.readWave d L l_reg N_read v Z s g) ω).localTrace B
          else 0) + η₀) +
            (rhoStarConst d * vol d R B + 1) *
              (if (Outside.rawPair d L l_reg v (Outside.readWave d L l_reg N_read v Z s g) ω).fullAt
                  (Outside.lowExchangeRegion d L l_reg N_read τ_phase v Z s) R η₀ B then 1 else 0)))
        (Body.allMeasure (Sites d L) (Sites d L)) :=
    fun v s => by
      have h := (hint_bad_const v s).add (hint_full v s)
      simpa only [Pi.add_def, mul_add] using h
  have hle := Outside.labelMean_le π Z g
    (fun v s ω => (Outside.rawPair d L l_reg v
      (Outside.readWave d L l_reg N_read v Z s g) ω).localTrace B)
    (fun v s ω =>
      let p := Outside.rawPair d L l_reg v (Outside.readWave d L l_reg N_read v Z s g) ω
      let Ω := Outside.lowExchangeRegion d L l_reg N_read τ_phase v Z s
      ((if p.badAt Ω R η₀ B then 1 + p.localTrace B else 0) + η₀) +
        (rhoStarConst d * vol d R B + 1) * (if p.fullAt Ω R η₀ B then 1 else 0))
    (fun v s => Outside.integrable_raw_localTrace (l := l_reg) v _ B)
    hint_rhs_all
    (fun v s ω _ => localTrace_le_badAt_add_eta_add_fullAt _ _ B hR hη0 hη1)
  refine hle.trans_eq ?_
  rw [Outside.labelMean_add π Z g _ _ hint_bad_const hint_full,
    Outside.labelMean_add π Z g _ _ hint_bad hint_const,
    Outside.labelMean_const hN π Z g η₀,
    Outside.labelMean_scale π Z g (rhoStarConst d * vol d R B + 1)]

private lemma labelMean_finset_sum {l_reg N_read : ℕ} [NeZero N_read]
    (π : Law (Sites d L)) (Z : Region d L) (g : Wave d L)
    (S : Finset (Sites d L))
    (Φ : Sites d L → Outside.Observable d L N_read)
    (hΦ : ∀ z ∈ S, Outside.SummableLabel l_reg Z g (Φ z)) :
    Outside.labelMean d L l_reg N_read π Z g (fun v s ω => ∑ z ∈ S, Φ z v s ω) =
      ∑ z ∈ S, Outside.labelMean d L l_reg N_read π Z g (Φ z) := by
  induction S using Finset.induction_on with
  | empty =>
    simp [Outside.labelMean, Law.mean]
  | @insert a S ha ih =>
    have hsum_eq : (fun v s (ω : Sites d L → Spin.Label (Sites d L)) =>
        ∑ z ∈ insert a S, Φ z v s ω) =
        fun v s ω => Φ a v s ω + ∑ z ∈ S, Φ z v s ω := by
      funext v s ω
      exact Finset.sum_insert ha
    have hint_S : ∀ v s, Integrable (fun ω =>
        Outside.spinLabelWeight d L l_reg v (Outside.readWave d L l_reg N_read v Z s g) ω *
          ∑ z ∈ S, Φ z v s ω) (Body.allMeasure (Sites d L) (Sites d L)) := by
      intro v s
      simp_rw [Finset.mul_sum]
      exact integrable_finsetSum _ fun z hz => hΦ z (Finset.mem_insert_of_mem hz) v s
    rw [hsum_eq,
      Outside.labelMean_add π Z g (Φ a) _ (hΦ a (Finset.mem_insert_self a S)) hint_S,
      ih (fun z hz => hΦ z (Finset.mem_insert_of_mem hz)),
      Finset.sum_insert ha]

/-- **Direct cube-level comparison between `JointSnapped` `HotCubes.cubeB` and `Exterior.beta`**:
bounds the smooth+jittered bad-cell collar charge `HotCubes.cubeB` on any corner `z_Q ∈ corners d L q`
directly in terms of `Exterior.beta` (at threshold `2 * η`), `#(K.inside (enlarged z_Q)) * (2 * η)`,
and the Phase+Regular `fullAt` weight on `K.inside (enlarged d L q z_Q)`. -/
theorem snapped_cubeB_le_exterior_beta_plus_fullAt
    {q m l l_reg N_read : ℕ} [NeZero N_read] (hN : 2 ≤ N_read)
    (hp : Geometry.ValidCellParams L m l) (D : Grid d L q)
    {R w τ τ_phase η η' : ℝ} (K : Cells d L R w)
    (hw1 : 1 ≤ w) (hR1 : 1 ≤ R) (hkq : K.k ≤ q)
    (O : Region d L) (v_surf : Sites d L) (ϖ : Geometry.PartSample d.toNat L m l)
    (hi : (Geometry.snappedSurface m l O v_surf ϖ).Nonempty)
    (hτ : 0 < τ) (hη' : 0 < η') (hη0 : 0 ≤ η) (h2η1 : 2 * η ≤ 1)
    (u : Sites d L → Kind) {g : Wave d L} (hu : nsq g = 1)
    {z_Q : Sites d L} (hz_Q : z_Q ∈ corners d L q) :
    open Classical in
    let I := Geometry.snappedSurface m l O v_surf ϖ
    let hf_unit : nsq (unitCplxWave g) = 1 := (nsq_unitCplxWave g).trans hu
    let B_ext := JointState.ExteriorBoxes.snapped hp O v_surf ϖ hi
    let s_side := B_ext.side τ hf_unit
    let ν := JointState.readMeasure I τ B_ext.family ↥B_ext.family
    let Z := Outside.nonVoidZone d L q u
    HotCubes.cubeB ν s_side.mass K η' q I s_side.pair z_Q ≤
      (1 + 1 / η') *
        (Exterior.beta q l_reg N_read K τ_phase η u g z_Q +
          ((K.inside (enlarged d L q z_Q)).card : ℝ) * (2 * η) +
          (rhoStarConst d * (41 * w) ^ d.toNat + 1) *
            ∑ z_K ∈ K.inside (enlarged d L q z_Q),
              Outside.labelMean d L l_reg N_read (Outside.unifSiteLaw d L) Z g (fun v s ω =>
                let p := Outside.rawPair d L l_reg v (Outside.readWave d L l_reg N_read v Z s g) ω
                let Ω := Outside.lowExchangeRegion d L l_reg N_read τ_phase v Z s
                if p.fullAt Ω R (2 * η) (K.large z_K) then 1 else 0)) := by
  classical
  intro I hf_unit B_ext s_side ν Z
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hB_eq := (snapped_cubeB_cubeV_eq_loc (η' := η') hτ K q hp O v_surf ϖ hi hf_unit z_Q).1
  rw [coordAmp_unitCplxWave] at hB_eq
  rw [hB_eq]
  have hE_eq : (snappedReadCells hp O v_surf ϖ).extRegion = Iᶜ :=
    snappedReadCells_extRegion_eq hp O v_surf ϖ
  let A := snappedReadCells hp O v_surf ϖ
  have hint_z : ∀ z_K : Sites d L,
      Integrable (fun σ' : (A.setup hτ (waveAmp g)).LocLabel =>
        (A.setup hτ (waveAmp g)).locWeight σ' *
          (if ((A.setup hτ (waveAmp g)).locPair σ').eBad R η' Iᶜ (K.large z_K) then
            1 + ((A.setup hτ (waveAmp g)).locPair σ').localTrace (K.large z_K ∩ Iᶜ) else 0))
        (A.setup hτ (waveAmp g)).locMeasure := by
    intro z_K
    have hm : Measurable (fun σ' : (A.setup hτ (waveAmp g)).LocLabel =>
        (A.setup hτ (waveAmp g)).locWeight σ' *
          (if ((A.setup hτ (waveAmp g)).locPair σ').eBad R η' Iᶜ (K.large z_K) then
            1 + ((A.setup hτ (waveAmp g)).locPair σ').localTrace (K.large z_K ∩ Iᶜ) else 0)) :=
      (A.setup hτ (waveAmp g)).measurable_locWeight.mul
        (Measurable.ite
          ((A.setup hτ (waveAmp g)).measurablePairFamily_loc.measurableSet_eBad R η' Iᶜ
            (K.large z_K))
          (measurable_const.add
            ((A.setup hτ (waveAmp g)).measurablePairFamily_loc.measurable_localTrace
              (K.large z_K ∩ Iᶜ)))
          measurable_const)
    refine ((A.setup hτ (waveAmp g)).integral_locWeight.1.const_mul
        (1 + ((K.large z_K ∩ Iᶜ).card : ℝ))).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun σ' => ?_)
    rw [norm_mul, Real.norm_of_nonneg ((A.setup hτ (waveAmp g)).locWeight_nonneg σ'), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ ((A.setup hτ (waveAmp g)).locWeight_nonneg σ')
    split_ifs
    · rw [Real.norm_of_nonneg (add_nonneg zero_le_one
        (((A.setup hτ (waveAmp g)).locPair σ').localTrace_nonneg _))]
      linarith [((A.setup hτ (waveAmp g)).locPair σ').localTrace_le_card (K.large z_K ∩ Iᶜ)]
    · rw [norm_zero]; exact add_nonneg zero_le_one (Nat.cast_nonneg _)
  change (∫ σ' : (A.setup hτ (waveAmp g)).LocLabel,
      (A.setup hτ (waveAmp g)).locWeight σ' *
        (∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q,
          if ((A.setup hτ (waveAmp g)).locPair σ').eBad R η' Iᶜ (K.large z_K) then
            1 + ((A.setup hτ (waveAmp g)).locPair σ').localTrace (K.large z_K ∩ Iᶜ) else 0)
      ∂(A.setup hτ (waveAmp g)).locMeasure) ≤ _
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ fun z_K _ => hint_z z_K]
  have hsub : HotCubes.cubeActiveCells K q I z_Q ⊆ K.inside (enlarged d L q z_Q) :=
    fun z_K hz => by
      have hz' : z_K ∈ HotCubes.cubeActiveCells K q (Geometry.snappedSurface m l O v_surf ϖ) z_Q := hz
      obtain ⟨horig, x, hxinter, _, _⟩ := Finset.mem_filter.mp hz'
      obtain ⟨hx_box, hx_cube⟩ := Finset.mem_inter.mp hxinter
      refine Finset.mem_filter.mpr ⟨horig, fun y hy_box => ?_⟩
      have hkL : K.k ≤ L := hkq.trans (Nat.le_of_dvd (NeZero.pos L) D.divides)
      have hxy : torusMaxDist y x ≤ 1 * q := by
        have hlt := Whitney.torusMaxDist_lt_of_mem_cube K.pos hkL hy_box hx_box
        omega
      have hc_dist : torusMaxDist (Whitney.cornerOf q y) z_Q ≤ 1 * q :=
        Absorb.torusMaxDist_corners_le_of_mem_cube D.positive D.divides
          (Whitney.cornerOf_mem_corners y) hz_Q
          (Whitney.mem_cube_cornerOf D.positive y) hx_cube hxy
      rw [one_mul] at hc_dist
      exact Finset.mem_biUnion.mpr ⟨Whitney.cornerOf q y,
        Finset.mem_filter.mpr ⟨Whitney.cornerOf_mem_corners y, hc_dist⟩,
        Whitney.mem_cube_cornerOf D.positive y⟩
  have hstep_sub :
      (∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q,
        ∫ σ' : (A.setup hτ (waveAmp g)).LocLabel,
          (A.setup hτ (waveAmp g)).locWeight σ' *
            (if ((A.setup hτ (waveAmp g)).locPair σ').eBad R η' Iᶜ (K.large z_K) then
              1 + ((A.setup hτ (waveAmp g)).locPair σ').localTrace (K.large z_K ∩ Iᶜ) else 0)
          ∂(A.setup hτ (waveAmp g)).locMeasure) ≤
      ∑ z_K ∈ K.inside (enlarged d L q z_Q),
        ∫ σ' : (A.setup hτ (waveAmp g)).LocLabel,
          (A.setup hτ (waveAmp g)).locWeight σ' *
            (if ((A.setup hτ (waveAmp g)).locPair σ').eBad R η' A.extRegion (K.large z_K) then
              1 + ((A.setup hτ (waveAmp g)).locPair σ').localTrace (K.large z_K ∩ A.extRegion)
            else 0)
          ∂(A.setup hτ (waveAmp g)).locMeasure := by
    have hAE_eq : A.extRegion = Iᶜ := hE_eq
    simp_rw [hAE_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun z_K _ _ =>
      integral_nonneg fun σ' => mul_nonneg ((A.setup hτ (waveAmp g)).locWeight_nonneg σ')
        (by
          split_ifs
          · exact add_nonneg zero_le_one
              (((A.setup hτ (waveAmp g)).locPair σ').localTrace_nonneg _)
          · exact le_rfl)
  refine hstep_sub.trans ?_
  have hper_z : ∀ z_K ∈ K.inside (enlarged d L q z_Q),
      (∫ σ' : (A.setup hτ (waveAmp g)).LocLabel,
          (A.setup hτ (waveAmp g)).locWeight σ' *
            (if ((A.setup hτ (waveAmp g)).locPair σ').eBad R η' A.extRegion (K.large z_K) then
              1 + ((A.setup hτ (waveAmp g)).locPair σ').localTrace (K.large z_K ∩ A.extRegion)
            else 0)
          ∂(A.setup hτ (waveAmp g)).locMeasure) ≤
      (1 + 1 / η') *
        (Outside.labelMean d L l_reg N_read (Outside.unifSiteLaw d L) Z g (fun v s ω =>
            let p := Outside.rawPair d L l_reg v (Outside.readWave d L l_reg N_read v Z s g) ω
            let Ω := Outside.lowExchangeRegion d L l_reg N_read τ_phase v Z s
            if Outside.untruncBad R (2 * η) Ω p (K.large z_K) then 1 + p.localTrace (K.large z_K)
            else 0) +
          (2 * η) +
          (rhoStarConst d * (41 * w) ^ d.toNat + 1) *
            Outside.labelMean d L l_reg N_read (Outside.unifSiteLaw d L) Z g (fun v s ω =>
              let p := Outside.rawPair d L l_reg v (Outside.readWave d L l_reg N_read v Z s g) ω
              let Ω := Outside.lowExchangeRegion d L l_reg N_read τ_phase v Z s
              if p.fullAt Ω R (2 * η) (K.large z_K) then 1 else 0)) := by
    intro z_K _
    have hm := readCells_eBad_le_phase_labelMean (l_reg := l_reg) hN A hτ hR_pos hη'
      (by linarith : 0 ≤ 2 * η) h2η1 (Outside.unifSiteLaw d L) Z (K.large z_K) τ_phase g
    rw [hu, mul_one] at hm
    refine hm.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hfull_nn : 0 ≤ Outside.labelMean d L l_reg N_read (Outside.unifSiteLaw d L) Z g
        (fun v s ω =>
          let p := Outside.rawPair d L l_reg v (Outside.readWave d L l_reg N_read v Z s g) ω
          let Ω := Outside.lowExchangeRegion d L l_reg N_read τ_phase v Z s
          if p.fullAt Ω R (2 * η) (K.large z_K) then 1 else 0) := by
      unfold Outside.labelMean Law.mean
      exact Finset.sum_nonneg fun v _ => mul_nonneg ((Outside.unifSiteLaw d L).nonnegative v)
        (Finset.sum_nonneg fun s _ => integral_nonneg fun ω =>
          mul_nonneg (Outside.spinLabelWeight_nonneg ..)
            (by dsimp only; split_ifs <;> positivity))
    have hvol_le : rhoStarConst d * vol d R (K.large z_K) + 1 ≤
        rhoStarConst d * (41 * w) ^ d.toNat + 1 := by
      have hρ := Sec1.rhoStarConst_pos d
      linarith [mul_le_mul_of_nonneg_left (K.vol_large_le hw1 hR1 z_K) hρ.le]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hvol_le hfull_nn)
  refine (Finset.sum_le_sum hper_z).trans_eq ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum]
  have hbeta_eq :
      (∑ z_K ∈ K.inside (enlarged d L q z_Q),
        Outside.labelMean d L l_reg N_read (Outside.unifSiteLaw d L) Z g (fun v s ω =>
          let p := Outside.rawPair d L l_reg v (Outside.readWave d L l_reg N_read v Z s g) ω
          let Ω := Outside.lowExchangeRegion d L l_reg N_read τ_phase v Z s
          if Outside.untruncBad R (2 * η) Ω p (K.large z_K) then 1 + p.localTrace (K.large z_K)
          else 0)) =
      Exterior.beta q l_reg N_read K τ_phase η u g z_Q := by
    symm
    unfold Exterior.beta Outside.betaMean Outside.betaObs Outside.untruncBadCharge
    refine labelMean_finset_sum (Outside.unifSiteLaw d L) Z g
      (K.inside (enlarged d L q z_Q)) _ fun z_K _ v s => ?_
    let φ := Outside.readWave d L l_reg N_read v Z s g
    let Ω := Outside.lowExchangeRegion d L l_reg N_read τ_phase v Z s
    have hmp := measurablePairFamily_outside_rawPair (d := d) (L := L) l_reg v Ω φ
    have hm : Measurable (fun ω =>
        Outside.spinLabelWeight d L l_reg v φ ω *
          (if (Outside.rawPair d L l_reg v φ ω).badAt Ω R (2 * η) (K.large z_K) then
            1 + (Outside.rawPair d L l_reg v φ ω).localTrace (K.large z_K)
          else 0)) :=
      (Outside.measurable_spinLabelWeight (l := l_reg) v φ).mul
        (Measurable.ite (hmp.measurableSet_badAt R (2 * η) (K.large z_K))
          (measurable_const.add (hmp.measurable_localTrace (K.large z_K))) measurable_const)
    refine ((Outside.integral_spinLabelWeight (d := d) (L := L) (l := l_reg) v φ).1.mul_const
        (1 + ((K.large z_K).card : ℝ))).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [norm_mul, Real.norm_of_nonneg (Outside.spinLabelWeight_nonneg (l := l_reg) v φ ω)]
    refine mul_le_mul_of_nonneg_left ?_ (Outside.spinLabelWeight_nonneg (l := l_reg) v φ ω)
    split_ifs
    · rw [Real.norm_of_nonneg (add_nonneg zero_le_one
        ((Outside.rawPair d L l_reg v φ ω).localTrace_nonneg _))]
      linarith [(Outside.rawPair d L l_reg v φ ω).localTrace_le_card (K.large z_K)]
    · rw [norm_zero]; exact add_nonneg zero_le_one (Nat.cast_nonneg _)
  rw [hbeta_eq]

end CrossMeasurementMarkov

/-! ## Section 4: Fixed-partition shift probability and Section 14.3 surface-averaged collar bounds -/

section SurfaceShiftAveraging

variable {d : Dim} {L : ℕ} [NeZero L]

/-- When `1 ≤ w`, every cell in `HotCubes.cubeEmptyShellCells` lies in `HotCubes.cubeActiveCells`. -/
lemma cubeEmptyShellCells_subset_cubeActiveCells {R w : ℝ} (hw : 1 ≤ w)
    (K : Cells d L R w) (q : ℕ) (I : Region d L) (z_Q : Sites d L) :
    HotCubes.cubeEmptyShellCells K q I z_Q ⊆ HotCubes.cubeActiveCells K q I z_Q := by
  intro z_K hz
  obtain ⟨horig, x, hxinter, hxI, hshell⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨horig, x, hxinter, hxI, ?_⟩
  rcases hshell with h3 | ⟨_, h4⟩ <;> linarith

/-- When `z_Q ∈ corners d L q` and `K.k ≤ q`, every active cell `z_K ∈ HotCubes.cubeActiveCells K q I z_Q`
lies inside `enlarged d L q z_Q` (`z_K ∈ K.inside (enlarged d L q z_Q)`). -/
lemma cubeActiveCells_subset_inside_enlarged {q : ℕ} (D : Grid d L q)
    {R w : ℝ} (K : Cells d L R w) (hkq : K.k ≤ q) (I : Region d L)
    {z_Q : Sites d L} (hz_Q : z_Q ∈ corners d L q) :
    HotCubes.cubeActiveCells K q I z_Q ⊆ K.inside (enlarged d L q z_Q) := by
  intro z_K hz
  obtain ⟨horig, x, hxinter, _, _⟩ := Finset.mem_filter.mp hz
  obtain ⟨hx_box, hx_cube⟩ := Finset.mem_inter.mp hxinter
  refine Finset.mem_filter.mpr ⟨horig, fun y hy_box => ?_⟩
  have hxy : torusMaxDist y x ≤ 1 * q := by
    have hkL : K.k ≤ L := hkq.trans (Nat.le_of_dvd (NeZero.pos L) D.divides)
    have hlt := Whitney.torusMaxDist_lt_of_mem_cube K.pos hkL hy_box hx_box
    omega
  have hc_dist : torusMaxDist (Whitney.cornerOf q y) z_Q ≤ 1 * q :=
    Absorb.torusMaxDist_corners_le_of_mem_cube D.positive D.divides
      (Whitney.cornerOf_mem_corners y) hz_Q (Whitney.mem_cube_cornerOf D.positive y) hx_cube hxy
  rw [one_mul] at hc_dist
  exact Finset.mem_biUnion.mpr ⟨Whitney.cornerOf q y,
    Finset.mem_filter.mpr ⟨Whitney.cornerOf_mem_corners y, hc_dist⟩,
    Whitney.mem_cube_cornerOf D.positive y⟩

/-- Lower bound `w^d ≤ 8^d * vol d R (K.box z_K)` from `K.size.1 : w * R / 8 ≤ K.k`. -/
lemma w_pow_le_eight_pow_mul_vol_box {R w : ℝ} (hR : 0 < R) (hw : 0 ≤ w)
    (K : Cells d L R w) (z_K : Sites d L) :
    w ^ d.toNat ≤ (8 : ℝ) ^ d.toNat * vol d R (K.box z_K) := by
  have hkL : K.k ≤ L := Nat.le_of_dvd (NeZero.pos L) K.divides
  have hcard : ((K.box z_K).card : ℝ) = (K.k : ℝ) ^ d.toNat := by
    unfold Cells.box
    rw [HotCubes.card_cube_eq hkL z_K, Nat.cast_pow]
  have hw8 : w / 8 ≤ (K.k : ℝ) / R := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8) hR]
    linarith [K.size.1]
  have hpow : (w / 8) ^ d.toNat ≤ vol d R (K.box z_K) := by
    unfold vol
    rw [hcard, ← div_pow]
    exact pow_le_pow_left₀ (by positivity) hw8 d.toNat
  rw [div_pow, div_le_iff₀ (by positivity)] at hpow
  linarith

/-- One-dimensional mod-`q` boundary window predicate for `z - k.val` of half-width `r`. -/
def nearBoundaryRem {L : ℕ} (q r : ℕ) (z : ZMod L) (k : Fin q) : Prop :=
  (z - (k.val : ZMod L)).val % q < r ∨ q ≤ (z - (k.val : ZMod L)).val % q + r

instance instDecidableNearBoundaryRem {L : ℕ} (q r : ℕ) (z : ZMod L) (k : Fin q) :
    Decidable (nearBoundaryRem q r z k) := by
  unfold nearBoundaryRem; infer_instance

private lemma div_q_eq_of_not_nearBoundaryRem {q r : ℕ} (hq : 0 < q) (hqL_dvd : q ∣ L)
    {z u : ZMod L} {k : Fin q}
    (hnot : ¬ nearBoundaryRem q r z k) (hdist : Geometry.circleDist z u ≤ r) :
    (u - (k.val : ZMod L)).val / q = (z - (k.val : ZMod L)).val / q := by
  unfold nearBoundaryRem at hnot
  push Not at hnot
  obtain ⟨hlo, hhi⟩ := hnot
  let a : ZMod L := z - (k.val : ZMod L)
  let m : ℕ := a.val / q
  let rem : ℕ := a.val % q
  change r ≤ rem at hlo
  change rem + r < q at hhi
  have ha_eq : q * m + rem = a.val := Nat.div_add_mod a.val q
  have hqm1_L : q * (m + 1) ≤ L := by
    obtain ⟨N, hNL⟩ := hqL_dvd
    have ha_lt : a.val < q * N := hNL ▸ ZMod.val_lt a
    have hm_lt : m < N := by
      by_contra hge
      push Not at hge
      have : q * N ≤ q * m := Nat.mul_le_mul_left q hge
      omega
    rw [hNL]
    exact Nat.mul_le_mul_left q hm_lt
  unfold Geometry.circleDist at hdist
  by_cases hzu : (z - u).val ≤ r
  · let δ : ℕ := (z - u).val
    change δ ≤ r at hzu
    have hδ_le : δ ≤ a.val := by omega
    have huk : u - (k.val : ZMod L) = ((a.val - δ : ℕ) : ZMod L) := by
      rw [Nat.cast_sub hδ_le, ZMod.natCast_zmod_val]
      dsimp [a, δ]
      rw [ZMod.natCast_zmod_val]
      abel
    have hval : (u - (k.val : ZMod L)).val = q * m + (rem - δ) := by
      rw [huk, ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt a))]
      omega
    rw [hval, Nat.mul_add_div hq, Nat.div_eq_of_lt (by omega : rem - δ < q), add_zero]
  · have hL_sub : L - (z - u).val ≤ r := by
      rcases min_le_iff.mp hdist with h1 | h2
      · exact (hzu h1).elim
      · exact h2
    let δ : ℕ := L - (z - u).val
    change δ ≤ r at hL_sub
    have hδ_cast : (δ : ZMod L) = u - z := by
      dsimp [δ]
      rw [Nat.cast_sub (ZMod.val_lt (z - u)).le, ZMod.natCast_self, ZMod.natCast_zmod_val]
      abel
    have huk : u - (k.val : ZMod L) = ((a.val + δ : ℕ) : ZMod L) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, hδ_cast]
      dsimp [a]
      abel
    have hqm1_eq : q * (m + 1) = q * m + q := Nat.mul_add_one q m
    have hlt_L : a.val + δ < L := by omega
    have hval : (u - (k.val : ZMod L)).val = q * m + (rem + δ) := by
      rw [huk, ZMod.val_natCast_of_lt hlt_L]
      omega
    rw [hval, Nat.mul_add_div hq, Nat.div_eq_of_lt (by omega : rem + δ < q), add_zero]

private lemma card_nearBoundaryRem_le {q r : ℕ} (hq : 0 < q) (hqL_dvd : q ∣ L) (z : ZMod L) :
    ((Finset.univ : Finset (Fin q)).filter (nearBoundaryRem q r z)).card ≤ 2 * r := by
  let remMap : Fin q → ℕ := fun k => (z - (k.val : ZMod L)).val % q
  have hinj : Function.Injective remMap := by
    intro k₁ k₂ heq
    let v₁ : ℕ := (z - (k₁.val : ZMod L)).val
    let v₂ : ℕ := (z - (k₂.val : ZMod L)).val
    have hv_mod : v₁ % q = v₂ % q := heq
    have hqdvd_v : (q : ℤ) ∣ ((v₁ : ℤ) - (v₂ : ℤ)) := by
      refine ⟨((v₁ / q : ℕ) : ℤ) - ((v₂ / q : ℕ) : ℤ), ?_⟩
      have h1 : (q : ℤ) * (v₁ / q : ℕ) + (v₁ % q : ℕ) = (v₁ : ℤ) := by
        exact_mod_cast Nat.div_add_mod v₁ q
      have h2 : (q : ℤ) * (v₂ / q : ℕ) + (v₂ % q : ℕ) = (v₂ : ℤ) := by
        exact_mod_cast Nat.div_add_mod v₂ q
      have hm : ((v₁ % q : ℕ) : ℤ) = ((v₂ % q : ℕ) : ℤ) := by exact_mod_cast hv_mod
      rw [mul_sub]
      linarith
    have hzero : (((v₁ : ℤ) - (v₂ : ℤ) + ((k₁.val : ℤ) - (k₂.val : ℤ)) : ℤ) : ZMod L) = 0 := by
      push_cast
      dsimp [v₁, v₂]
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      abel
    have hLdvd : (L : ℤ) ∣ ((v₁ : ℤ) - (v₂ : ℤ)) + ((k₁.val : ℤ) - (k₂.val : ℤ)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mp hzero
    have hqdvd_L : (q : ℤ) ∣ (L : ℤ) := by exact_mod_cast hqL_dvd
    have hqdvd_k : (q : ℤ) ∣ ((k₁.val : ℤ) - (k₂.val : ℤ)) := by
      have hsum := dvd_trans hqdvd_L hLdvd
      simpa using dvd_sub hsum hqdvd_v
    obtain ⟨t, ht⟩ := hqdvd_k
    have hk1 := k₁.isLt
    have hk2 := k₂.isLt
    have ht0 : t = 0 := by nlinarith
    have hval_eq : k₁.val = k₂.val := by
      rw [ht0, mul_zero] at ht
      omega
    exact Fin.ext hval_eq
  let W : Finset ℕ := Finset.range r ∪ Finset.Ico (q - r) q
  have himg : ((Finset.univ : Finset (Fin q)).filter (nearBoundaryRem q r z)).image remMap ⊆ W := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    have hnb : nearBoundaryRem q r z k := (Finset.mem_filter.mp hk).2
    change remMap k < r ∨ q ≤ remMap k + r at hnb
    have hlt_q : remMap k < q := Nat.mod_lt _ hq
    rcases hnb with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr h1)
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, hlt_q⟩)
  calc
    ((Finset.univ : Finset (Fin q)).filter (nearBoundaryRem q r z)).card
        = (((Finset.univ : Finset (Fin q)).filter (nearBoundaryRem q r z)).image remMap).card :=
          (Finset.card_image_of_injective _ hinj).symm
    _ ≤ W.card := Finset.card_le_card himg
    _ ≤ (Finset.range r).card + (Finset.Ico (q - r) q).card := Finset.card_union_le _ _
    _ ≤ 2 * r := by
          rw [Finset.card_range, Nat.card_Ico]
          omega

private lemma shiftLaw_mean_coord_le {D₀ q : ℕ} {M_shift : ℝ}
    {weights : Fin D₀ → Fin q → ℝ} (hw : Geometry.IsBoundedShiftLaw D₀ q M_shift weights)
    (i₀ : Fin D₀) (P : Fin q → Prop) [DecidablePred P] :
    (Geometry.shiftLaw hw).mean (fun τ => if P (τ i₀) then (1 : ℝ) else 0) ≤
      (((Finset.univ : Finset (Fin q)).filter P).card : ℝ) * (M_shift / (q : ℝ)) := by
  let g : Fin D₀ → Fin q → ℝ := fun j k =>
    if j = i₀ then weights i₀ k * (if P k then 1 else 0) else weights j k
  have hprod_eq : ∀ τ : Geometry.ShiftSample D₀ q,
      (Geometry.shiftLaw hw).weight τ * (if P (τ i₀) then (1 : ℝ) else 0) =
        ∏ j : Fin D₀, g j (τ j) := by
    intro τ
    change (∏ j : Fin D₀, weights j (τ j)) * (if P (τ i₀) then 1 else 0) = _
    rw [← Finset.mul_prod_erase Finset.univ (fun j => weights j (τ j)) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun j => g j (τ j)) (Finset.mem_univ i₀)]
    have hi₀ : g i₀ (τ i₀) = weights i₀ (τ i₀) * (if P (τ i₀) then 1 else 0) := ite_eq_left rfl
    have hrest : (∏ j ∈ Finset.univ.erase i₀, g j (τ j)) =
        ∏ j ∈ Finset.univ.erase i₀, weights j (τ j) :=
      Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)
    rw [hi₀, hrest]
    ring
  unfold Law.mean
  simp_rw [hprod_eq]
  rw [← Fintype.prod_sum,
    ← Finset.mul_prod_erase Finset.univ (fun j => ∑ k : Fin q, g j k) (Finset.mem_univ i₀)]
  have hrest_one : (∏ j ∈ Finset.univ.erase i₀, ∑ k : Fin q, g j k) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    have hj_ne : j ≠ i₀ := Finset.ne_of_mem_erase hj
    have heq : (∑ k : Fin q, g j k) = ∑ k : Fin q, weights j k :=
      Finset.sum_congr rfl fun k _ => ite_eq_right hj_ne
    rw [heq, hw.sum_one j]
  rw [hrest_one, mul_one]
  have hi₀_sum : (∑ k : Fin q, g i₀ k) =
      ∑ k ∈ (Finset.univ : Finset (Fin q)).filter P, weights i₀ k := by
    have h1 : (∑ k : Fin q, g i₀ k) =
        ∑ k : Fin q, if P k then weights i₀ k else 0 :=
      Finset.sum_congr rfl fun k _ => by
        dsimp only [g]
        rw [ite_eq_left rfl]
        split_ifs <;> ring
    rw [h1, ← Finset.sum_filter]
  rw [hi₀_sum]
  calc
    (∑ k ∈ (Finset.univ : Finset (Fin q)).filter P, weights i₀ k)
        ≤ ∑ _k ∈ (Finset.univ : Finset (Fin q)).filter P, (M_shift / (q : ℝ)) :=
          Finset.sum_le_sum fun k _ => hw.le_bound i₀ k
    _ = (((Finset.univ : Finset (Fin q)).filter P).card : ℝ) * (M_shift / (q : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]

/-- **Fixed-partition surface-shift hitting probability for `HotCubes.cubeActiveCells`**:
for every fixed partition draw `ϖ : Geometry.PartSample d.toNat L m l`, `q`-cube union `O`, and
cell `z_K`, the `Geometry.shiftLaw hw`-probability over `τ` that `I` is nonempty and
`z_K ∈ HotCubes.cubeActiveCells K q I z_Q` is at most
`(d.toNat : ℝ) * M_shift * (11 * w + 4 * (l : ℝ) / R) / ((q : ℝ) / R)`. -/
theorem shiftLaw_prob_mem_cubeActiveCells_le
    {q m l : ℕ} (hp : Geometry.ValidCellParams L m l) (D : Grid d L q)
    {R w M_shift : ℝ} (hR : 0 < R) (hw : 0 ≤ w) (K : Cells d L R w)
    {S_O : Finset (Sites d L)} (hS_O : S_O ⊆ corners d L q)
    {weights : Fin d.toNat → Fin q → ℝ}
    (hshift : Geometry.IsBoundedShiftLaw d.toNat q M_shift weights)
    (ϖ : Geometry.PartSample d.toNat L m l) (z_Q z_K : Sites d L) :
    let O := S_O.biUnion (cube q)
    let s₁ := (q : ℝ) / R
    (Geometry.shiftLaw hshift).mean (fun τ =>
      let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ) ϖ
      if I.Nonempty ∧ z_K ∈ HotCubes.cubeActiveCells K q I z_Q then (1 : ℝ) else 0) ≤
      (d.toNat : ℝ) * M_shift * (11 * w + 4 * (l : ℝ) / R) / s₁ := by
  intro O s₁
  let r_act : ℕ := K.k + ⌊5 * w * R⌋₊ + 2 * l
  have hM_nn : 0 ≤ M_shift := by
    have hd_pos : 0 < d.toNat := by cases d <;> decide
    let i₀ : Fin d.toNat := ⟨0, hd_pos⟩
    let k₀ : Fin q := ⟨0, D.positive⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr D.positive
    have h0 : 0 ≤ M_shift / (q : ℝ) := (hshift.nonneg i₀ k₀).trans (hshift.le_bound i₀ k₀)
    have h1 := mul_nonneg h0 hq_pos.le
    rwa [div_mul_cancel₀ _ hq_pos.ne'] at h1
  have hpt : ∀ τ : Geometry.ShiftSample d.toNat q,
      (let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ) ϖ
       if I.Nonempty ∧ z_K ∈ HotCubes.cubeActiveCells K q I z_Q then (1 : ℝ) else 0) ≤
      ∑ i : Fin d.toNat, if nearBoundaryRem q r_act (z_K i) (τ i) then (1 : ℝ) else 0 := by
    intro τ
    dsimp only
    let v_τ : Sites d L := Geometry.shiftToSite τ
    let I := Geometry.snappedSurface m l O v_τ ϖ
    by_cases hcond : I.Nonempty ∧ z_K ∈ HotCubes.cubeActiveCells K q I z_Q
    · rw [ite_eq_left hcond]
      obtain ⟨hI_ne, hz_act⟩ := hcond
      obtain ⟨_, x, hx_inter, hx_notI, hxu⟩ := Finset.mem_filter.mp hz_act
      have hx_box : x ∈ K.box z_K := (Finset.mem_inter.mp hx_inter).1
      obtain ⟨y, hyI, hxy_eq⟩ := GluePrice.exists_mem_distSet_eq x hI_ne
      have hxy_le : torusMaxDist x y ≤ ⌊5 * w * R⌋₊ := by
        have h1 : (GluePrice.distSet x I : ℝ) ≤ 5 * w * R :=
          (div_le_iff₀ hR).mp hxu
        rw [← hxy_eq] at h1
        exact Nat.le_floor h1
      obtain ⟨u₁, hu₁_shift, hyu₁⟩ :=
        Geometry.exists_mem_shiftSet_lt_two_l_of_mem_snappedSurface hp hyI
      obtain ⟨u₂, hu₂_shift, hxu₂⟩ :=
        Geometry.exists_not_mem_shiftSet_lt_two_l_of_not_mem_snappedSurface hp hx_notI
      have hzx : torusMaxDist z_K x ≤ K.k := by
        rw [GluePrice.torusMaxDist_comm', Geometry.torusMaxDist_le_iff]
        intro i
        exact (min_le_left _ _).trans ((Finset.mem_filter.mp hx_box).2 i).le
      have hzu₁ : torusMaxDist z_K u₁ ≤ r_act := by
        have ht1 := GluePrice.torusMaxDist_triangle z_K x u₁
        have ht2 := GluePrice.torusMaxDist_triangle x y u₁
        dsimp [r_act]
        omega
      have hzu₂ : torusMaxDist z_K u₂ ≤ r_act := by
        have ht1 := GluePrice.torusMaxDist_triangle z_K x u₂
        dsimp [r_act]
        omega
      have hex_i : ∃ i : Fin d.toNat, nearBoundaryRem q r_act (z_K i) (τ i) := by
        by_contra hall
        push Not at hall
        have hcorner_eq : Whitney.cornerOf q (u₁ - v_τ) = Whitney.cornerOf q (u₂ - v_τ) := by
          funext i
          have hd1 : Geometry.circleDist (z_K i) (u₁ i) ≤ r_act :=
            (Geometry.torusMaxDist_le_iff z_K u₁ r_act).mp hzu₁ i
          have hd2 : Geometry.circleDist (z_K i) (u₂ i) ≤ r_act :=
            (Geometry.torusMaxDist_le_iff z_K u₂ r_act).mp hzu₂ i
          have hq1 := div_q_eq_of_not_nearBoundaryRem D.positive D.divides (hall i) hd1
          have hq2 := div_q_eq_of_not_nearBoundaryRem D.positive D.divides (hall i) hd2
          have hdiv : ((u₁ - v_τ) i).val / q = ((u₂ - v_τ) i).val / q :=
            hq1.trans hq2.symm
          unfold Whitney.cornerOf
          rw [hdiv]
        have hu₁O : u₁ - v_τ ∈ O := (Geometry.mem_shiftSet).mp hu₁_shift
        have hu₂O : u₂ - v_τ ∉ O := mt (Geometry.mem_shiftSet).mpr hu₂_shift
        obtain ⟨c, hcS, hu₁c⟩ := Finset.mem_biUnion.mp hu₁O
        have hc_eq : c = Whitney.cornerOf q (u₂ - v_τ) :=
          (Whitney.eq_cornerOf_of_mem_cube D.divides (hS_O hcS) hu₁c).trans hcorner_eq
        exact hu₂O (Finset.mem_biUnion.mpr
          ⟨c, hcS, hc_eq ▸ Whitney.mem_cube_cornerOf D.positive (u₂ - v_τ)⟩)
      obtain ⟨i₀, hi₀⟩ := hex_i
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun i : Fin d.toNat => if nearBoundaryRem q r_act (z_K i) (τ i) then (1 : ℝ) else 0)
        (fun i _ => by split_ifs <;> positivity) (Finset.mem_univ i₀))
      rw [ite_eq_left hi₀]
    · rw [ite_eq_right hcond]
      exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have hmean1 :
      (Geometry.shiftLaw hshift).mean (fun τ =>
        let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ) ϖ
        if I.Nonempty ∧ z_K ∈ HotCubes.cubeActiveCells K q I z_Q then (1 : ℝ) else 0) ≤
      (d.toNat : ℝ) * ((2 * r_act : ℕ) : ℝ) * (M_shift / (q : ℝ)) := by
    refine ((Geometry.shiftLaw hshift).mean_le fun τ _ => hpt τ).trans ?_
    rw [Law.mean_sum]
    calc
      (∑ i : Fin d.toNat,
          (Geometry.shiftLaw hshift).mean
            (fun τ => if nearBoundaryRem q r_act (z_K i) (τ i) then (1 : ℝ) else 0))
          ≤ ∑ _i : Fin d.toNat, ((2 * r_act : ℕ) : ℝ) * (M_shift / (q : ℝ)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            refine (shiftLaw_mean_coord_le hshift i (nearBoundaryRem q r_act (z_K i))).trans ?_
            exact mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (card_nearBoundaryRem_le D.positive D.divides (z_K i)))
              (div_nonneg hM_nn (Nat.cast_nonneg q))
      _ = (d.toNat : ℝ) * ((2 * r_act : ℕ) : ℝ) * (M_shift / (q : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  refine hmean1.trans ?_
  have h2r_le : ((2 * r_act : ℕ) : ℝ) ≤ (11 * w + 4 * (l : ℝ) / R) * R := by
    have hk_hi : (K.k : ℝ) ≤ w * R / 4 := K.size.2
    have hfl_hi : (⌊5 * w * R⌋₊ : ℝ) ≤ 5 * w * R := Nat.floor_le (by positivity)
    have hRw : (11 * w + 4 * (l : ℝ) / R) * R = 11 * w * R + 4 * (l : ℝ) := by
      rw [add_mul, div_mul_cancel₀ _ hR.ne']
    dsimp [r_act]
    push_cast
    linarith [mul_nonneg hw hR.le]
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr D.positive
  calc
    (d.toNat : ℝ) * ((2 * r_act : ℕ) : ℝ) * (M_shift / (q : ℝ))
        ≤ (d.toNat : ℝ) * ((11 * w + 4 * (l : ℝ) / R) * R) * (M_shift / (q : ℝ)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2r_le (Nat.cast_nonneg _))
            (div_nonneg hM_nn hq_pos.le)
    _ = (d.toNat : ℝ) * M_shift * (11 * w + 4 * (l : ℝ) / R) / s₁ := by
          dsimp [s₁]
          have hR_ne := hR.ne'
          have hq_ne := hq_pos.ne'
          field_simp [hR_ne, hq_ne]

/-- **Section 14.3 Surface-Shift Averaging (Equation 14.1) for `JointSnapped` on `Geometry.placement`**:
averaging `HotCubes.cubeB` and `HotCubes.cubeV` of the `JointSnapped` smooth+jittered exterior
measurement over `(τ, ϖ)` under `(Geometry.shiftLaw hshift).withUniform (Geometry.PartSample ...)`
bounds the expected collar charges on every corner `z_Q ∈ corners d L q` directly in terms of
`1 / s₁` times `smoothPartBeta` and `smoothPartEmpty` at threshold `2 * η`. -/
theorem placement_mean_cubeB_cubeV_le_smoothPart
    {q m l : ℕ} (hp : Geometry.ValidCellParams L m l) (D : Grid d L q)
    {R w M_shift A_surf τ η η' : ℝ} (K : Cells d L R w)
    (hw1 : 1 ≤ w) (hR1 : 1 ≤ R) (hL : 80 * w * R ≤ (L : ℝ)) (hq : 40 * w * R ≤ (q : ℝ))
    {S_O : Finset (Sites d L)} (hS_O : S_O ⊆ corners d L q)
    {weights : Fin d.toNat → Fin q → ℝ}
    (hshift : Geometry.IsBoundedShiftLaw d.toNat q M_shift weights)
    (hSurf : SurfaceLaw d R w A_surf q (S_O.biUnion (cube q))
      (Geometry.placement m l hshift (S_O.biUnion (cube q))))
    (hτ : 0 < τ)
    (hη'0 : 0 < η') (hη'1 : 2 * η' < rhoStarConst d)
    (hη0 : 0 < η) (h2η_le : 2 * η ≤ cellsEta0 d w η')
    {g : Wave d L} (hu : nsq g = 1)
    {z_Q : Sites d L} (hz_Q : z_Q ∈ corners d L q) :
    let O := S_O.biUnion (cube q)
    let s₁ := (q : ℝ) / R
    let C_prob := (d.toNat : ℝ) * M_shift * (11 * w + 4 * (l : ℝ) / R)
    let μ_joint := (Geometry.shiftLaw hshift).withUniform (Geometry.PartSample d.toNat L m l)
    let hf_unit : nsq (unitCplxWave g) = 1 := (nsq_unitCplxWave g).trans hu
    μ_joint.mean (fun e =>
      let I := Geometry.snappedSurface m l O (Geometry.shiftToSite e.1) e.2
      if hi : I.Nonempty then
        let B_ext := JointState.ExteriorBoxes.snapped hp O (Geometry.shiftToSite e.1) e.2 hi
        let s_side := B_ext.side τ hf_unit
        let ν := JointState.readMeasure I τ B_ext.family ↥B_ext.family
        HotCubes.cubeB ν s_side.mass K η' q I s_side.pair z_Q
      else 0) ≤
      (C_prob * cellsTypesConst d w (2 * η) / s₁) * smoothPartBeta hp hτ q K η g z_Q ∧
    μ_joint.mean (fun e =>
      let I := Geometry.snappedSurface m l O (Geometry.shiftToSite e.1) e.2
      if hi : I.Nonempty then
        let B_ext := JointState.ExteriorBoxes.snapped hp O (Geometry.shiftToSite e.1) e.2 hi
        let s_side := B_ext.side τ hf_unit
        let ν := JointState.readMeasure I τ B_ext.family ↥B_ext.family
        HotCubes.cubeV ν s_side.mass K η' q I s_side.pair z_Q
      else 0) ≤
      (2 * (8 : ℝ) ^ d.toNat * (C_prob / w) / s₁) * smoothPartEmpty hp hτ q K η g z_Q +
        (w ^ (d.toNat - 1) * C_prob * cellsTypesConst d w (2 * η) / s₁) *
          smoothPartBeta hp hτ q K η g z_Q := by
  classical
  intro O s₁ C_prob μ_joint hf_unit
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hw_nn : 0 ≤ w := zero_le_one.trans hw1
  have hkq : K.k ≤ q := by
    have h1 : (K.k : ℝ) ≤ (q : ℝ) := K.size.2.trans (by linarith)
    exact_mod_cast h1
  have h2η_pos : 0 < 2 * η := by linarith
  have hCtypes_nn : 0 ≤ cellsTypesConst d w (2 * η) :=
    (cellsTypesConst_pos d hw_nn h2η_pos).le
  have hM_nn : 0 ≤ M_shift := by
    have hd_pos : 0 < d.toNat := by cases d <;> decide
    let i₀ : Fin d.toNat := ⟨0, hd_pos⟩
    let k₀ : Fin q := ⟨0, D.positive⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr D.positive
    have h0 : 0 ≤ M_shift / (q : ℝ) := (hshift.nonneg i₀ k₀).trans (hshift.le_bound i₀ k₀)
    have h1 := mul_nonneg h0 hq_pos.le
    rwa [div_mul_cancel₀ _ hq_pos.ne'] at h1
  have hCprob_nn : 0 ≤ C_prob / s₁ := by
    dsimp [C_prob, s₁]
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr D.positive
    positivity
  have hcard_pos : (0 : ℝ) < (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  -- ThickBoxes on every positive-weight draw `(τ, ϖ)`.
  have hThick_of_pos : ∀ (τ : Geometry.ShiftSample d.toNat q)
      (ϖ : Geometry.PartSample d.toNat L m l),
      0 < (Geometry.shiftLaw hshift).weight τ →
      ThickBoxes d q (Geometry.snappedSurface m l O (Geometry.shiftToSite τ) ϖ)ᶜ := by
    intro τ ϖ hτ_pos
    let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ) ϖ
    have he_pos : 0 < μ_joint.weight (τ, ϖ) := div_pos hτ_pos hcard_pos
    have hI_pos : 0 < (Geometry.placement m l hshift O).weight I := by
      unfold Geometry.placement Law.image
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum
        (f := fun e : Geometry.ShiftSample d.toNat q × Geometry.PartSample d.toNat L m l =>
          if Geometry.snappedSurface m l O (Geometry.shiftToSite e.1) e.2 = I then
            μ_joint.weight e else 0)
        (fun e _ => by
          split_ifs
          · exact μ_joint.nonnegative e
          · exact le_rfl)
        (Finset.mem_univ (τ, ϖ)))
      rw [ite_eq_left rfl]
      exact he_pos
    exact (hSurf.1 I hI_pos).2.1
  let bCell (ϖ : Geometry.PartSample d.toNat L m l) (z_K : Sites d L) : ℝ :=
    ∫ σ : ((partReadCells hp ϖ).setup hτ (waveAmp g)).FullLabel,
      ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ *
        (if (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ).badAt
            (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1) R (2 * η) (K.large z_K) then
          1 + (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ).localTrace (K.large z_K)
        else 0)
      ∂((partReadCells hp ϖ).setup hτ (waveAmp g)).fullMeasure
  let eCell (ϖ : Geometry.PartSample d.toNat L m l) (z_K : Sites d L) : ℝ :=
    ∫ σ : ((partReadCells hp ϖ).setup hτ (waveAmp g)).FullLabel,
      ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ *
        (if (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ).emptyAt
            (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1) R (2 * η) (K.large z_K) then
          (1 : ℝ) else 0)
      ∂((partReadCells hp ϖ).setup hτ (waveAmp g)).fullMeasure
  have hbCell_nn : ∀ ϖ z_K, 0 ≤ bCell ϖ z_K := fun ϖ z_K =>
    integral_nonneg fun σ => mul_nonneg
      (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight_nonneg σ)
      (by
        split_ifs
        · exact add_nonneg zero_le_one
            ((((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ).localTrace_nonneg _)
        · exact le_rfl)
  have heCell_nn : ∀ ϖ z_K, 0 ≤ eCell ϖ z_K := fun ϖ z_K =>
    integral_nonneg fun σ => mul_nonneg
      (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight_nonneg σ)
      (by split_ifs <;> positivity)
  have hsum_bCell : ∀ ϖ : Geometry.PartSample d.toNat L m l,
      (∑ z_K ∈ K.inside (enlarged d L q z_Q), bCell ϖ z_K) =
        ∫ σ : ((partReadCells hp ϖ).setup hτ (waveAmp g)).FullLabel,
          ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ *
            K.rawBadCharge (2 * η) (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ)
              (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1) (enlarged d L q z_Q)
          ∂((partReadCells hp ϖ).setup hτ (waveAmp g)).fullMeasure := by
    intro ϖ
    unfold Cells.rawBadCharge bCell
    simp_rw [Finset.mul_sum]
    symm
    refine integral_finsetSum _ fun z_K _ => ?_
    have hm : Measurable (fun σ : ((partReadCells hp ϖ).setup hτ (waveAmp g)).FullLabel =>
        ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ *
          (if (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ).badAt
              (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1) R (2 * η)
              (K.large z_K) then
            1 + (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ).localTrace (K.large z_K)
          else 0)) :=
      ((partReadCells hp ϖ).setup hτ (waveAmp g)).measurable_fullWeight.mul
        (Measurable.ite
          (((partReadCells hp ϖ).setup hτ (waveAmp g)).measurablePairFamily_full.measurableSet_badAt
            R (2 * η) (K.large z_K))
          (measurable_const.add
            (((partReadCells hp ϖ).setup hτ (waveAmp g)).measurablePairFamily_full.measurable_localTrace
              (K.large z_K)))
          measurable_const)
    refine (((partReadCells hp ϖ).setup hτ (waveAmp g)).integral_fullWeight.1.const_mul
        (1 + ((K.large z_K).card : ℝ))).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun σ => ?_)
    rw [norm_mul,
      Real.norm_of_nonneg (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight_nonneg σ),
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_
      (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight_nonneg σ)
    split_ifs
    · rw [Real.norm_of_nonneg (add_nonneg zero_le_one
        ((((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ).localTrace_nonneg _))]
      linarith [(((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ).localTrace_le_card
        (K.large z_K)]
    · rw [norm_zero]; exact add_nonneg zero_le_one (Nat.cast_nonneg _)
  have hsum_eCell_le : ∀ ϖ : Geometry.PartSample d.toNat L m l,
      w ^ d.toNat * (∑ z_K ∈ K.inside (enlarged d L q z_Q), eCell ϖ z_K) ≤
        (8 : ℝ) ^ d.toNat *
          (∫ σ : ((partReadCells hp ϖ).setup hτ (waveAmp g)).FullLabel,
            ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ *
              K.rawEmptyVolume (2 * η) (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ)
                (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1) (enlarged d L q z_Q)
            ∂((partReadCells hp ϖ).setup hτ (waveAmp g)).fullMeasure) := by
    intro ϖ
    have hint_z : ∀ z_K : Sites d L,
        Integrable (fun σ : ((partReadCells hp ϖ).setup hτ (waveAmp g)).FullLabel =>
          ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ *
            (if (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ).emptyAt
                (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1) R (2 * η)
                (K.large z_K) then (1 : ℝ) else 0))
          ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullMeasure := by
      intro z_K
      have hm : Measurable (fun σ : ((partReadCells hp ϖ).setup hτ (waveAmp g)).FullLabel =>
          ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ *
            (if (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ).emptyAt
                (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1) R (2 * η)
                (K.large z_K) then (1 : ℝ) else 0)) :=
        ((partReadCells hp ϖ).setup hτ (waveAmp g)).measurable_fullWeight.mul
          (Measurable.ite
            (((partReadCells hp ϖ).setup hτ (waveAmp g)).measurablePairFamily_full.measurableSet_emptyAt
              R (2 * η) (K.large z_K))
            measurable_const measurable_const)
      refine ((partReadCells hp ϖ).setup hτ (waveAmp g)).integral_fullWeight.1.mono'
        hm.aestronglyMeasurable (Filter.Eventually.of_forall fun σ => ?_)
      rw [norm_mul,
        Real.norm_of_nonneg (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight_nonneg σ)]
      split_ifs
      · rw [norm_one, mul_one]
      · rw [norm_zero, mul_zero]
        exact ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight_nonneg σ
    unfold Cells.rawEmptyVolume
    simp_rw [Finset.mul_sum]
    have hrhs_split :
        (∫ σ : ((partReadCells hp ϖ).setup hτ (waveAmp g)).FullLabel,
          (∑ z_K ∈ K.inside (enlarged d L q z_Q),
            ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ *
              (if (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ).emptyAt
                  (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1) R (2 * η)
                  (K.large z_K) then vol d R (K.box z_K) else 0))
          ∂((partReadCells hp ϖ).setup hτ (waveAmp g)).fullMeasure) =
        ∑ z_K ∈ K.inside (enlarged d L q z_Q), vol d R (K.box z_K) * eCell ϖ z_K := by
      have hterm_eq : ∀ (z_K : Sites d L)
          (σ : ((partReadCells hp ϖ).setup hτ (waveAmp g)).FullLabel),
          ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ *
            (if (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ).emptyAt
                (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1) R (2 * η)
                (K.large z_K) then vol d R (K.box z_K) else 0) =
          vol d R (K.box z_K) *
            (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ *
              (if (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ).emptyAt
                  (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1) R (2 * η)
                  (K.large z_K) then (1 : ℝ) else 0)) := by
        intro z_K σ
        split_ifs <;> ring
      simp_rw [hterm_eq]
      rw [integral_finsetSum _ fun z_K _ => (hint_z z_K).const_mul _]
      exact Finset.sum_congr rfl fun z_K _ => integral_const_mul _ _
    rw [hrhs_split]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z_K _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (w_pow_le_eight_pow_mul_vol_box hR_pos hw_nn K z_K)
      (heCell_nn ϖ z_K)
  -- Helper averaging `∑ z_K ∈ cubeActiveCells ..., F ϖ z_K` over `(shiftLaw hshift)` for fixed `ϖ`.
  have hshift_sum_le : ∀ (ϖ : Geometry.PartSample d.toNat L m l) (F : Sites d L → ℝ),
      (∀ z_K, 0 ≤ F z_K) →
      (Geometry.shiftLaw hshift).mean (fun τ_s =>
        let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
        if I.Nonempty then ∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q, F z_K else 0) ≤
      (C_prob / s₁) * ∑ z_K ∈ K.inside (enlarged d L q z_Q), F z_K := by
    intro ϖ F hF_nn
    have hpt_sub : ∀ τ_s : Geometry.ShiftSample d.toNat q,
        (let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
         if I.Nonempty then ∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q, F z_K else 0) ≤
        ∑ z_K ∈ K.inside (enlarged d L q z_Q),
          (let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
           if I.Nonempty ∧ z_K ∈ HotCubes.cubeActiveCells K q I z_Q then (1 : ℝ) else 0) *
            F z_K := by
      intro τ_s
      let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
      change (if I.Nonempty then ∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q, F z_K else 0) ≤
        ∑ z_K ∈ K.inside (enlarged d L q z_Q),
          (if I.Nonempty ∧ z_K ∈ HotCubes.cubeActiveCells K q I z_Q then (1 : ℝ) else 0) * F z_K
      by_cases hI : I.Nonempty
      · rw [ite_eq_left hI]
        have hsub := cubeActiveCells_subset_inside_enlarged D K hkq I hz_Q
        calc
          (∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q, F z_K)
              = ∑ z_K ∈ K.inside (enlarged d L q z_Q) ∩ HotCubes.cubeActiveCells K q I z_Q,
                  F z_K := by
                rw [Finset.inter_eq_right.mpr hsub]
          _ = ∑ z_K ∈ K.inside (enlarged d L q z_Q),
                if z_K ∈ HotCubes.cubeActiveCells K q I z_Q then F z_K else 0 := by
                rw [Finset.sum_ite_mem]
          _ ≤ ∑ z_K ∈ K.inside (enlarged d L q z_Q),
                (if I.Nonempty ∧ z_K ∈ HotCubes.cubeActiveCells K q I z_Q then (1 : ℝ) else 0) *
                  F z_K := by
                refine Finset.sum_le_sum fun z_K _ => ?_
                by_cases hz : z_K ∈ HotCubes.cubeActiveCells K q I z_Q
                · rw [ite_eq_left hz, ite_eq_left ⟨hI, hz⟩, one_mul]
                · rw [ite_eq_right hz, ite_eq_right (fun h => hz h.2), zero_mul]
      · rw [ite_eq_right hI]
        exact Finset.sum_nonneg fun z_K _ => mul_nonneg (by split_ifs <;> positivity) (hF_nn z_K)
    refine ((Geometry.shiftLaw hshift).mean_le fun τ_s _ => hpt_sub τ_s).trans ?_
    rw [Law.mean_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun z_K _ => ?_
    simp_rw [mul_comm _ (F z_K)]
    rw [Law.mean_scale]
    exact mul_le_mul_of_nonneg_left
      (shiftLaw_prob_mem_cubeActiveCells_le hp D hR_pos hw_nn K hS_O hshift ϖ z_Q z_K)
      (hF_nn z_K)
  refine ⟨?_, ?_⟩
  · -- First bound: `cubeB`
    dsimp only [μ_joint]
    rw [Law.mean_withUniform]
    have hpt_B : ∀ (τ_s : Geometry.ShiftSample d.toNat q),
        0 < (Geometry.shiftLaw hshift).weight τ_s →
        (∑ ϖ : Geometry.PartSample d.toNat L m l,
          let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
          if hi : I.Nonempty then
            let B_ext := JointState.ExteriorBoxes.snapped hp O (Geometry.shiftToSite τ_s) ϖ hi
            let s_side := B_ext.side τ hf_unit
            let ν := JointState.readMeasure I τ B_ext.family ↥B_ext.family
            HotCubes.cubeB ν s_side.mass K η' q I s_side.pair z_Q
          else 0) / (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ) ≤
        (∑ ϖ : Geometry.PartSample d.toNat L m l,
          cellsTypesConst d w (2 * η) *
            (let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
             if I.Nonempty then ∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q, bCell ϖ z_K else 0)) /
          (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ) := by
      intro τ_s hτ_pos
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ϖ _ => ?_) hcard_pos.le
      dsimp only
      let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
      by_cases hi : I.Nonempty
      · rw [dite_eq_left hi, ite_eq_left hi]
        have h12 := (snapped_cubeB_cubeV_le_partReadCells K hw1 hR1 hL hq hp O
          (Geometry.shiftToSite τ_s) ϖ hi (hThick_of_pos τ_s ϖ hτ_pos) hτ
          hη'0 hη'1 h2η_pos h2η_le hf_unit z_Q).1
        rw [coordAmp_unitCplxWave] at h12
        exact h12
      · rw [dite_eq_right hi, ite_eq_right hi, mul_zero]
    refine ((Geometry.shiftLaw hshift).mean_le hpt_B).trans ?_
    have hdiv_B : (fun τ_s : Geometry.ShiftSample d.toNat q =>
        (∑ ϖ : Geometry.PartSample d.toNat L m l,
          cellsTypesConst d w (2 * η) *
            (let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
             if I.Nonempty then ∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q, bCell ϖ z_K else 0)) /
          (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ)) =
        fun τ_s => (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ)⁻¹ *
          ∑ ϖ : Geometry.PartSample d.toNat L m l,
            cellsTypesConst d w (2 * η) *
              (let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
               if I.Nonempty then ∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q, bCell ϖ z_K else 0) :=
      funext fun _ => div_eq_inv_mul _ _
    rw [hdiv_B, Law.mean_scale, Law.mean_sum]
    have hper_ϖ : ∀ ϖ : Geometry.PartSample d.toNat L m l,
        (Geometry.shiftLaw hshift).mean (fun τ_s =>
          cellsTypesConst d w (2 * η) *
            (let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
             if I.Nonempty then ∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q, bCell ϖ z_K else 0)) ≤
        (C_prob * cellsTypesConst d w (2 * η) / s₁) *
          (∑ z_K ∈ K.inside (enlarged d L q z_Q), bCell ϖ z_K) := by
      intro ϖ
      rw [Law.mean_scale]
      have h1 := mul_le_mul_of_nonneg_left (hshift_sum_le ϖ (bCell ϖ) (hbCell_nn ϖ)) hCtypes_nn
      refine h1.trans_eq ?_
      ring
    calc
      ((Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ)⁻¹ *
          ∑ ϖ : Geometry.PartSample d.toNat L m l,
            (Geometry.shiftLaw hshift).mean (fun τ_s =>
              cellsTypesConst d w (2 * η) *
                (let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
                 if I.Nonempty then ∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q, bCell ϖ z_K
                 else 0)))
          ≤ (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ)⁻¹ *
              ∑ ϖ : Geometry.PartSample d.toNat L m l,
                (C_prob * cellsTypesConst d w (2 * η) / s₁) *
                  (∑ z_K ∈ K.inside (enlarged d L q z_Q), bCell ϖ z_K) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ϖ _ => hper_ϖ ϖ)
              (inv_nonneg.mpr hcard_pos.le)
      _ = (C_prob * cellsTypesConst d w (2 * η) / s₁) * smoothPartBeta hp hτ q K η g z_Q := by
            simp_rw [hsum_bCell]
            rw [← Finset.mul_sum]
            unfold smoothPartBeta
            ring
  · -- Second bound: `cubeV`
    dsimp only [μ_joint]
    rw [Law.mean_withUniform]
    let vCell (ϖ : Geometry.PartSample d.toNat L m l) (z_K : Sites d L) : ℝ :=
      2 * eCell ϖ z_K + cellsTypesConst d w (2 * η) * bCell ϖ z_K
    have hvCell_nn : ∀ ϖ z_K, 0 ≤ vCell ϖ z_K := fun ϖ z_K =>
      add_nonneg (mul_nonneg zero_le_two (heCell_nn ϖ z_K))
        (mul_nonneg hCtypes_nn (hbCell_nn ϖ z_K))
    have hpt_V : ∀ (τ_s : Geometry.ShiftSample d.toNat q),
        0 < (Geometry.shiftLaw hshift).weight τ_s →
        (∑ ϖ : Geometry.PartSample d.toNat L m l,
          let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
          if hi : I.Nonempty then
            let B_ext := JointState.ExteriorBoxes.snapped hp O (Geometry.shiftToSite τ_s) ϖ hi
            let s_side := B_ext.side τ hf_unit
            let ν := JointState.readMeasure I τ B_ext.family ↥B_ext.family
            HotCubes.cubeV ν s_side.mass K η' q I s_side.pair z_Q
          else 0) / (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ) ≤
        (∑ ϖ : Geometry.PartSample d.toNat L m l,
          w ^ (d.toNat - 1) *
            (let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
             if I.Nonempty then ∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q, vCell ϖ z_K else 0)) /
          (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ) := by
      intro τ_s hτ_pos
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ϖ _ => ?_) hcard_pos.le
      dsimp only
      let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
      by_cases hi : I.Nonempty
      · rw [dite_eq_left hi, ite_eq_left hi]
        have h12 := (snapped_cubeB_cubeV_le_partReadCells K hw1 hR1 hL hq hp O
          (Geometry.shiftToSite τ_s) ϖ hi (hThick_of_pos τ_s ϖ hτ_pos) hτ
          hη'0 hη'1 h2η_pos h2η_le hf_unit z_Q).2
        rw [coordAmp_unitCplxWave] at h12
        refine h12.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hw_nn _))
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (cubeEmptyShellCells_subset_cubeActiveCells hw1 K q I z_Q)
          (fun z_K _ _ => hvCell_nn ϖ z_K)
      · rw [dite_eq_right hi, ite_eq_right hi, mul_zero]
    refine ((Geometry.shiftLaw hshift).mean_le hpt_V).trans ?_
    have hdiv_V : (fun τ_s : Geometry.ShiftSample d.toNat q =>
        (∑ ϖ : Geometry.PartSample d.toNat L m l,
          w ^ (d.toNat - 1) *
            (let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
             if I.Nonempty then ∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q, vCell ϖ z_K else 0)) /
          (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ)) =
        fun τ_s => (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ)⁻¹ *
          ∑ ϖ : Geometry.PartSample d.toNat L m l,
            w ^ (d.toNat - 1) *
              (let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
               if I.Nonempty then ∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q, vCell ϖ z_K else 0) :=
      funext fun _ => div_eq_inv_mul _ _
    rw [hdiv_V, Law.mean_scale, Law.mean_sum]
    have hwd : w ^ (d.toNat - 1) * w = w ^ d.toNat := by
      have hd1 : 1 ≤ d.toNat := by cases d <;> decide
      conv_rhs => rw [← Nat.sub_add_cancel hd1, pow_succ]
    have hw_pos := zero_lt_one.trans_le hw1
    have hper_ϖ : ∀ ϖ : Geometry.PartSample d.toNat L m l,
        (Geometry.shiftLaw hshift).mean (fun τ_s =>
          w ^ (d.toNat - 1) *
            (let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
             if I.Nonempty then ∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q, vCell ϖ z_K else 0)) ≤
        (2 * (8 : ℝ) ^ d.toNat * (C_prob / w) / s₁) *
            (∫ σ : ((partReadCells hp ϖ).setup hτ (waveAmp g)).FullLabel,
              ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ *
                K.rawEmptyVolume (2 * η) (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ)
                  (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1) (enlarged d L q z_Q)
              ∂((partReadCells hp ϖ).setup hτ (waveAmp g)).fullMeasure) +
          (w ^ (d.toNat - 1) * C_prob * cellsTypesConst d w (2 * η) / s₁) *
            (∫ σ : ((partReadCells hp ϖ).setup hτ (waveAmp g)).FullLabel,
              ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ *
                K.rawBadCharge (2 * η) (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ)
                  (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1) (enlarged d L q z_Q)
              ∂((partReadCells hp ϖ).setup hτ (waveAmp g)).fullMeasure) := by
      intro ϖ
      rw [Law.mean_scale]
      have h1 := mul_le_mul_of_nonneg_left (hshift_sum_le ϖ (vCell ϖ) (hvCell_nn ϖ))
        (pow_nonneg hw_nn (d.toNat - 1))
      refine h1.trans ?_
      dsimp only [vCell]
      rw [Finset.sum_add_distrib]
      simp_rw [← Finset.mul_sum]
      have he_part :
          w ^ (d.toNat - 1) * ((C_prob / s₁) * (2 * ∑ z_K ∈ K.inside (enlarged d L q z_Q), eCell ϖ z_K)) ≤
          (2 * (8 : ℝ) ^ d.toNat * (C_prob / w) / s₁) *
            (∫ σ : ((partReadCells hp ϖ).setup hτ (waveAmp g)).FullLabel,
              ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ *
                K.rawEmptyVolume (2 * η) (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ)
                  (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1) (enlarged d L q z_Q)
              ∂((partReadCells hp ϖ).setup hτ (waveAmp g)).fullMeasure) := by
        calc
          w ^ (d.toNat - 1) * ((C_prob / s₁) * (2 * ∑ z_K ∈ K.inside (enlarged d L q z_Q), eCell ϖ z_K))
              = (2 * (C_prob / s₁)) *
                  (w ^ (d.toNat - 1) * ∑ z_K ∈ K.inside (enlarged d L q z_Q), eCell ϖ z_K) := by
                ring
          _ = (2 * (C_prob / s₁) / w) *
                (w ^ d.toNat * ∑ z_K ∈ K.inside (enlarged d L q z_Q), eCell ϖ z_K) := by
              rw [← hwd]
              field_simp
          _ ≤ (2 * (C_prob / s₁) / w) *
                ((8 : ℝ) ^ d.toNat *
                  (∫ σ : ((partReadCells hp ϖ).setup hτ (waveAmp g)).FullLabel,
                    ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ *
                      K.rawEmptyVolume (2 * η)
                        (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ)
                        (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1)
                        (enlarged d L q z_Q)
                    ∂((partReadCells hp ϖ).setup hτ (waveAmp g)).fullMeasure)) :=
              mul_le_mul_of_nonneg_left (hsum_eCell_le ϖ) (div_nonneg (mul_nonneg zero_le_two hCprob_nn) hw_nn)
          _ = _ := by ring
      have hb_part :
          w ^ (d.toNat - 1) *
              ((C_prob / s₁) *
                (cellsTypesConst d w (2 * η) *
                  ∑ z_K ∈ K.inside (enlarged d L q z_Q), bCell ϖ z_K)) =
            (w ^ (d.toNat - 1) * C_prob * cellsTypesConst d w (2 * η) / s₁) *
              (∫ σ : ((partReadCells hp ϖ).setup hτ (waveAmp g)).FullLabel,
                ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ *
                  K.rawBadCharge (2 * η) (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ)
                    (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1)
                    (enlarged d L q z_Q)
                ∂((partReadCells hp ϖ).setup hτ (waveAmp g)).fullMeasure) := by
        rw [hsum_bCell ϖ]
        ring
      rw [mul_add, mul_add, hb_part]
      exact add_le_add he_part le_rfl
    calc
      ((Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ)⁻¹ *
          ∑ ϖ : Geometry.PartSample d.toNat L m l,
            (Geometry.shiftLaw hshift).mean (fun τ_s =>
              w ^ (d.toNat - 1) *
                (let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
                 if I.Nonempty then ∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q, vCell ϖ z_K
                 else 0)))
          ≤ (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ)⁻¹ *
              ∑ ϖ : Geometry.PartSample d.toNat L m l,
                ((2 * (8 : ℝ) ^ d.toNat * (C_prob / w) / s₁) *
                    (∫ σ : ((partReadCells hp ϖ).setup hτ (waveAmp g)).FullLabel,
                      ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ *
                        K.rawEmptyVolume (2 * η)
                          (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ)
                          (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1)
                          (enlarged d L q z_Q)
                      ∂((partReadCells hp ϖ).setup hτ (waveAmp g)).fullMeasure) +
                  (w ^ (d.toNat - 1) * C_prob * cellsTypesConst d w (2 * η) / s₁) *
                    (∫ σ : ((partReadCells hp ϖ).setup hτ (waveAmp g)).FullLabel,
                      ((partReadCells hp ϖ).setup hτ (waveAmp g)).fullWeight σ *
                        K.rawBadCharge (2 * η)
                          (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullPair σ)
                          (((partReadCells hp ϖ).setup hτ (waveAmp g)).fullOmega σ.1)
                          (enlarged d L q z_Q)
                      ∂((partReadCells hp ϖ).setup hτ (waveAmp g)).fullMeasure)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ϖ _ => hper_ϖ ϖ)
              (inv_nonneg.mpr hcard_pos.le)
      _ = (2 * (8 : ℝ) ^ d.toNat * (C_prob / w) / s₁) * smoothPartEmpty hp hτ q K η g z_Q +
            (w ^ (d.toNat - 1) * C_prob * cellsTypesConst d w (2 * η) / s₁) *
              smoothPartBeta hp hτ q K η g z_Q := by
            rw [Finset.sum_add_distrib]
            simp_rw [← Finset.mul_sum]
            unfold smoothPartEmpty smoothPartBeta
            ring

end SurfaceShiftAveraging

end WeakExchange.ReadingMatch
