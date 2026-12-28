-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GlueRef2D
public import SquareTJ.GlueCov2D
public import SquareTJ.ReductionLaw2D
public import WeakExchange.AbsorbBudget
public import WeakExchange.ManyCollar
public import WeakExchange.PressureLimit
public import WeakExchange.CellSurface
import Mathlib

/-!
# Lemmas for the gluing in `SquareTJ.GlueLaw2D` (`SquareTJ.GlueHelpers2D`)

The gluing theorem itself is `GlueLaw2D.gluing_at_balanced_scale_2d`, in the next file. This file
proves the lemmas for it. Some of them take the bound of Theorem 3.1 or a cube budget as a
hypothesis. Proposition 6.1 is not used here.

Contents:
1. **Part 1 (`GlobalUnreadHelpers`)**: specializes `ReductionStep1_2D` trace-loss and Step 1
   exchange to `Z = Finset.univ` (`u = fun _ => .unread`), and derives the `O(1)` kinetic-energy
   bound `R² * kinetic .d2 univ ψ ≤ C_kin * vol univ` for near-ground-state reference states.
2. **Part 2 (`GlobalExcessMaster`)**: single master finite-volume inequality bounding
   `𝔼[pt.excess W R μ univ] + (1 + δ') * D_chi 1 ψ` in terms of `surfaceEnergy .d2 R (R² m) univ ψ`
   and explicit small-error terms.
3. **Part 3 (`GlobalNuBounds`)**: bounds `nuBad2D`, `nuD2D`, and `nuEmpty2D` on the sector
   reference state `Φ` via `CubeBudget`, the bound of Theorem 3.1 (a hypothesis), `step4_excess_gain_part_2d`,
   the corner-sum identities for `nuBad2D`, `nuD2D`, `nuEmpty2D` in `GlueCov2D`, and `GlueRef2D.global_rawEmptyVolume_le`.
4. **Part 4 (`BoundaryZoneAgreement`)**: proves `vEmptyNoRead2D`, `betaNoRead2D`, and
   `gamma2D_phys` agree identically for `Z = nonVoidZone .d2 L q u` and `Finset.univ` on all
   surface cubes `Q ∈ QO = surfaceCubes .d2 q O_r`.
5. **Part 5**: the limits of the rescaled slope (`rescaled_slope_near_kappa`) and of the rescaled
   pressure (`pressure_rescaled_small`).
-/

@[expose] public section
noncomputable section
namespace SquareTJ.GlueLaw2D

open Filter Topology MeasureTheory
open WeakExchange WeakExchange.Absorb WeakExchange.Outside CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D
open SquareTJ.ReductionStep1_2D SquareTJ.ReductionLaw2D
open SquareTJ.GlueRef2D SquareTJ.GlueCov2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Matrix ComplexOrder ComplexConjugate

/-! ### Part 1: Global `u = .unread` (`Z = Finset.univ`) trace-loss, Step 1 exchange, and kinetic bound -/

section GlobalUnreadHelpers

variable {L : ℕ} [NeZero L]

lemma nonVoidZone_unread {q : ℕ} (hq : 0 < q) :
    Outside.nonVoidZone .d2 L q (fun _ => Kind.unread) = Finset.univ := by
  ext x
  simp only [Outside.nonVoidZone, Outside.nonVoidCubes, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, iff_true]
  refine ⟨Outside.siteCorner q x, ⟨Outside.siteCorner_mem_corners hq x, by decide⟩, ?_⟩
  exact Outside.cube_subset_enlarged (Outside.siteCorner_mem_corners hq x)
    (Outside.mem_cube_siteCorner hq x)

lemma allowed_unread {q M : ℕ} (D : Grid .d2 L q) (J b : ℝ) (f : Wave .d2 L) :
    D.allowed J b M (fun _ => Kind.unread) f := by
  refine ⟨fun _ _ _ _ => trivial, fun _ _ h => (h (Or.inr rfl)).elim⟩

lemma weightedKinetic_const_one (R : ℝ) (f : Wave .d2 L) :
    Absorb.weightedKinetic .d2 R (fun _ => (1 : ℝ)) f = R ^ 2 * kinetic .d2 Finset.univ f :=
  Outside.weightedKinetic_one R f

lemma weightedOccupation_const_one (f : Wave .d2 L) :
    Absorb.weightedOccupation (fun _ => (1 : ℝ)) f = occupation .d2 Finset.univ f := by
  change Outside.weightedOccupation (fun _ => (1 : ℝ)) f = occupation .d2 Finset.univ f
  unfold Outside.weightedOccupation Outside.siteOccupation occupation
  simp_rw [one_pow, one_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Finset.inter_univ, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

lemma weightedOccupation_le_occupation_univ (φ : Sites .d2 L → ℝ)
    (hφ : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) (f : Wave .d2 L) :
    Absorb.weightedOccupation φ f ≤ occupation .d2 Finset.univ f := by
  rw [← weightedOccupation_const_one f]
  change Outside.weightedOccupation φ f ≤ Outside.weightedOccupation (fun _ => (1 : ℝ)) f
  unfold Outside.weightedOccupation
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (Outside.siteOccupation_nonneg x f)
  have hx := hφ x
  nlinarith [hx.1, hx.2]

lemma scalePair_const_one_localTrace (p : Pair .d2 L)
    (h : ∀ _x : Sites .d2 L, (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1) (B : Region .d2 L) :
    (Absorb.scalePair p (fun _ => (1 : ℝ)) h).localTrace B = p.localTrace B := by
  change (Outside.scalePair p (fun _ => (1 : ℝ)) h).localTrace B = p.localTrace B
  rw [Outside.scalePair_localTrace p (fun _ => (1 : ℝ)) h B]
  unfold Pair.localTrace
  refine Finset.sum_congr rfl fun x _ => by simp

lemma scalePair_const_one_qbar (p : Pair .d2 L)
    (h : ∀ _x : Sites .d2 L, (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (W : Window) (R : ℝ) (Y : Region .d2 L) :
    (Absorb.scalePair p (fun _ => (1 : ℝ)) h).qbar W R Y = p.qbar W R Y := by
  have hF : (Absorb.scalePair p (fun _ => (1 : ℝ)) h).F = p.F := by
    ext a b
    change (Outside.scalePair p (fun _ => (1 : ℝ)) h).F a b = p.F a b
    rw [Outside.scalePair_F_apply p (fun _ => (1 : ℝ)) h a.1 a.2 b]
    simp
  have hline : ∀ z, (Absorb.scalePair p (fun _ => (1 : ℝ)) h).line z = p.line z := fun _ => rfl
  unfold Pair.qbar HubbardFerro.scaleAvg Pair.shifted Pair.bondForm Pair.deltaColumn
  simp_rw [hF, hline]

private lemma partSingleMean2D_const {p' l' : ℕ} [NeZero p'] {ψ : Wave .d2 L}
    (hunit : nsq ψ = 1) (c : ℝ) :
    partSingleMean2D p' l' ψ (fun _ _ => c) = c := by
  have hP : ∀ P : PartDraw .d2 L p' l',
      (∫ ω, partSpinLabelWeight P (waveToComplex ψ) ω * c
        ∂allMeasure (Sites .d2 L) (CellIndex .d2 p')) = c := fun P => by
    rw [integral_mul_const, (integral_partSpinLabelWeight P (waveToComplex ψ)).2,
      nsq_waveToComplex, hunit, one_mul]
  change (uniformLaw (PartDraw .d2 L p' l')).mean (fun P =>
      ∫ ω, partSpinLabelWeight P (waveToComplex ψ) ω * c
        ∂allMeasure (Sites .d2 L) (CellIndex .d2 p')) = c
  rw [show (fun P : PartDraw .d2 L p' l' =>
      ∫ ω, partSpinLabelWeight P (waveToComplex ψ) ω * c
        ∂allMeasure (Sites .d2 L) (CellIndex .d2 p')) = fun _ => c from funext hP]
  exact (uniformLaw _).mean_const c

/-- Global `Z = Finset.univ` no-reading trace loss bound on `PartDraw .d2 L p' l'` (for ANY wave `ψ`). -/
lemma partSingleMean2D_univ_traceLoss_le {q p' l' : ℕ} [NeZero p']
    (D : Grid .d2 L q) (hp' : CellParams L p' l') (h2l' : 2 * l' ≤ q)
    (hL_big : 100 * l' + 6 < L) {τ R : ℝ} (hτ : 0 < τ) (hR : 0 < R) (ψ : Wave .d2 L) :
    partSingleMean2D p' l' ψ (fun P ω =>
      (partRawPair P (waveToComplex ψ) ω).localTrace (partNoReadRegion τ P Finset.univ ω)ᶜ) ≤
      (partLossConst / τ ^ 2) * ((l' : ℝ) / R) ^ 2 * (R ^ 2 * kinetic .d2 Finset.univ ψ) := by
  have h := ReductionStep1_2D.partSingleMean2D_weighted_traceLoss_le D
    (J := 1) (b := 1) (M := 0) (u := fun _ => Kind.unread) (allowed_unread D 1 1 ψ)
    hp' h2l' hL_big hτ hR (fun _ => (1 : ℝ)) (fun _ => ⟨zero_le_one, le_rfl⟩)
  dsimp only at h
  rw [nonVoidZone_unread D.positive, weightedKinetic_const_one] at h
  have hcongr : (fun (P : PartDraw .d2 L p' l') ω =>
      (Absorb.scalePair (partRawPair P (waveToComplex ψ) ω) (fun _ => (1 : ℝ))
        (fun _ => ⟨zero_le_one, le_rfl⟩)).localTrace (partNoReadRegion τ P Finset.univ ω)ᶜ) =
      fun P ω => (partRawPair P (waveToComplex ψ) ω).localTrace
        (partNoReadRegion τ P Finset.univ ω)ᶜ := by
    funext P ω; exact scalePair_const_one_localTrace _ _ _
  rwa [hcongr] at h

/-- Global `Z = Finset.univ`, `I = ∅` Step 1 exterior exchange bound on `PartDraw .d2 L p' l'`. -/
lemma partSingleMean2D_univ_exchange_step1 {q p' l' : ℕ} [NeZero p']
    (hEven : IsEvenTorusSize L) (D : Grid .d2 L q) (hp' : CellParams L p' l')
    (h2l' : 2 * l' ≤ q) (h4l' : 4 * l' + 1 < L) {τ R : ℝ} (hτ : 0 ≤ τ) (hR : 0 < R)
    (ψ : Wave .d2 L) :
    partSingleMean2D p' l' ψ (fun P ω =>
      exchangeDensity 2 * ((partNoReadRegion τ P Finset.univ ω).card : ℝ) / R ^ 2) ≤
      (exchangeDensity 2 * ((Finset.univ : Region .d2 L).card : ℝ) * nsq ψ -
        singlets .d2 Finset.univ ψ) / R ^ 2 +
      (step1ExConst2D * (τ + 1 / (l' : ℝ) + (l' : ℝ) / (q : ℝ)) + 8 / (L : ℝ)) *
        vol .d2 R (Finset.univ : Region .d2 L) * nsq ψ := by
  have hqL : q ≤ L := Nat.le_of_dvd (NeZero.pos L) D.divides
  have hnv_c : Outside.nonVoidCubes .d2 L q (fun _ => Kind.unread) = corners .d2 L q := by
    ext z; simp [Outside.nonVoidCubes]
  have hrim_empty : rim .d2 (∅ : Region .d2 L) ∪ rim .d2 (∅ : Region .d2 L)ᶜ = ∅ := by
    ext x
    simp [rim, boundary]
  have hstep1 := ReductionStep1_2D.partSingleMean2D_exterior_exchange_step1_2d
    hEven D hp' (τ := τ) (A := 0) (u := fun _ => Kind.unread)
    h2l' hqL h4l' hτ le_rfl (∅ : Region .d2 L) (corners .d2 L q) ∅
    (by rw [hnv_c])
    (by
      rw [nonVoidZone_unread D.positive, Finset.compl_empty, Finset.univ_inter]
      intro x _
      exact Finset.mem_biUnion.mpr ⟨Outside.siteCorner q x, Outside.siteCorner_mem_corners D.positive x,
        Outside.cube_subset_enlarged (Outside.siteCorner_mem_corners D.positive x)
          (Outside.mem_cube_siteCorner D.positive x)⟩)
    (Finset.empty_subset _)
    (fun x hx => by rw [hrim_empty] at hx; exact (Finset.notMem_empty x hx).elim)
    (fun z hz => (Finset.notMem_empty z hz).elim)
    ψ
  dsimp only at hstep1
  rw [nonVoidZone_unread D.positive, Finset.compl_empty] at hstep1
  simp only [Finset.inter_univ, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at hstep1
  -- Rewrite `(q : ℝ)^2 * |corners| = |univ| = L^2` and `8 * L = (8 / L) * L^2`
  have hcard_c : ((corners .d2 L q).card : ℝ) * (q : ℝ) ^ 2 = ((Finset.univ : Region .d2 L).card : ℝ) := by
    have hmul := card_corners_mul_s1_sq hR D.positive D.divides
    unfold vol at hmul
    have hR2 : (0 : ℝ) < R ^ 2 := sq_pos_of_pos hR
    have h1 : ((corners .d2 L q).card : ℝ) * ((q : ℝ) ^ 2 / R ^ 2) =
        ((Finset.univ : Region .d2 L).card : ℝ) / R ^ 2 := by
      simpa [div_pow, Dim.toNat] using hmul
    have h2 := congrArg (· * R ^ 2) h1
    field_simp [hR2.ne'] at h2
    linarith
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hcard_univ : ((Finset.univ : Region .d2 L).card : ℝ) = (L : ℝ) ^ 2 := by
    rw [Finset.card_univ, card_site]
    simp [Dim.toNat]
  have hdiv_lhs : partSingleMean2D p' l' ψ (fun P ω =>
      exchangeDensity 2 * ((partNoReadRegion τ P Finset.univ ω).card : ℝ) / R ^ 2) =
      (1 / R ^ 2) * partSingleMean2D p' l' ψ (fun P ω =>
        exchangeDensity 2 * ((partNoReadRegion τ P Finset.univ ω).card : ℝ)) := by
    rw [← partSingleMean2D_scale]
    congr 1; funext P ω; ring
  rw [hdiv_lhs]
  have hR2 : (0 : ℝ) < R ^ 2 := sq_pos_of_pos hR
  have hmul := mul_le_mul_of_nonneg_left (show
    partSingleMean2D p' l' ψ (fun P ω =>
      exchangeDensity 2 * ((partNoReadRegion τ P Finset.univ ω).card : ℝ)) ≤
    exchangeDensity 2 * ((Finset.univ : Region .d2 L).card : ℝ) * nsq ψ -
      singlets .d2 Finset.univ ψ +
    step1ExConst2D * ((τ + 1 / (l' : ℝ) + (l' : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 *
      ((corners .d2 L q).card : ℝ)) * nsq ψ + 8 * (L : ℝ) * nsq ψ by linarith only [hstep1])
    (show (0 : ℝ) ≤ 1 / R ^ 2 by positivity)
  have hvol_eq : vol .d2 R (Finset.univ : Region .d2 L) =
      ((Finset.univ : Region .d2 L).card : ℝ) / R ^ 2 := rfl
  have hrhs_eq : (1 / R ^ 2) * (exchangeDensity 2 * ((Finset.univ : Region .d2 L).card : ℝ) * nsq ψ -
      singlets .d2 Finset.univ ψ +
      step1ExConst2D * ((τ + 1 / (l' : ℝ) + (l' : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 *
        ((corners .d2 L q).card : ℝ)) * nsq ψ + 8 * (L : ℝ) * nsq ψ) =
      (exchangeDensity 2 * ((Finset.univ : Region .d2 L).card : ℝ) * nsq ψ -
        singlets .d2 Finset.univ ψ) / R ^ 2 +
      (step1ExConst2D * (τ + 1 / (l' : ℝ) + (l' : ℝ) / (q : ℝ)) + 8 / (L : ℝ)) *
        vol .d2 R (Finset.univ : Region .d2 L) * nsq ψ := by
    rw [hvol_eq]
    have hq_c : (q : ℝ) ^ 2 * ((corners .d2 L q).card : ℝ) = ((Finset.univ : Region .d2 L).card : ℝ) := by
      linarith [hcard_c]
    rw [mul_assoc _ ((q : ℝ) ^ 2), hq_c, hcard_univ]
    field_simp [hR2.ne', hL_pos.ne']
    ring
  linarith only [hmul, hrhs_eq]

/-- Uniform `O(1)` kinetic-energy constant `C_kin = 2 + (κ + 1) * ρ_*` for global reference states. -/
def C_kin_ref : ℝ := 2 + (kappaConst .d2 + 1) * rhoStarConst .d2

lemma C_kin_ref_pos : 0 < C_kin_ref := by
  unfold C_kin_ref
  have := Sec1.kappaConst_pos .d2
  have := Sec1.rhoStarConst_pos .d2
  positivity

/-- Global kinetic-energy bound `R² * kinetic .d2 univ ψ ≤ C_kin_ref * vol univ` for any normalized
state `ψ` with `surfaceEnergy .d2 R (R² * m) univ ψ ≤ vol univ`, `occupation ≤ ρ_* * vol`,
and `R² * m ≤ κ + 1`. -/
lemma kinetic_univ_le_of_surfaceEnergy {q p' l' : ℕ} [NeZero p']
    (hEven : IsEvenTorusSize L) (hL4 : 4 ≤ L) (D : Grid .d2 L q) (hp' : CellParams L p' l')
    (h2l' : 2 * l' ≤ q) (h4l' : 4 * l' + 1 < L) {τ R m : ℝ} (hτ : 0 ≤ τ) (hR : 0 < R)
    (herr1 : step1ExConst2D * (τ + 1 / (l' : ℝ) + (l' : ℝ) / (q : ℝ)) + 8 / (L : ℝ) ≤ 1)
    (hm : R ^ 2 * m ≤ kappaConst .d2 + 1)
    {ψ : Wave .d2 L} (hunit : nsq ψ = 1)
    (hocc : occupation .d2 Finset.univ ψ ≤ rhoStarConst .d2 * vol .d2 R (Finset.univ : Region .d2 L))
    (hE : surfaceEnergy .d2 R (R ^ 2 * m) Finset.univ ψ ≤ vol .d2 R (Finset.univ : Region .d2 L)) :
    R ^ 2 * kinetic .d2 Finset.univ ψ ≤ C_kin_ref * vol .d2 R (Finset.univ : Region .d2 L) := by
  have hex := partSingleMean2D_univ_exchange_step1 hEven D hp' h2l' h4l' hτ hR ψ
  have hmean_nn : 0 ≤ partSingleMean2D p' l' ψ (fun P ω =>
      exchangeDensity 2 * ((partNoReadRegion τ P Finset.univ ω).card : ℝ) / R ^ 2) := by
    unfold partSingleMean2D Law.mean
    refine Finset.sum_nonneg fun P _ => mul_nonneg ((uniformLaw _).nonnegative P)
      (integral_nonneg fun ω => mul_nonneg (partSpinLabelWeight_nonneg P _ ω) ?_)
    have h_ex : 0 < exchangeDensity 2 := Sec1.exchangeDensity_pos .d2
    positivity
  have hvol_nn : 0 ≤ vol .d2 R (Finset.univ : Region .d2 L) := by unfold vol; positivity
  rw [hunit, mul_one, mul_one] at hex
  have hex_lb : -vol .d2 R (Finset.univ : Region .d2 L) ≤
      (exchangeDensity 2 * ((Finset.univ : Region .d2 L).card : ℝ) -
        singlets .d2 Finset.univ ψ) / R ^ 2 := by
    have h1 : (step1ExConst2D * (τ + 1 / (l' : ℝ) + (l' : ℝ) / (q : ℝ)) + 8 / (L : ℝ)) *
        vol .d2 R (Finset.univ : Region .d2 L) ≤ 1 * vol .d2 R (Finset.univ : Region .d2 L) :=
      mul_le_mul_of_nonneg_right herr1 hvol_nn
    linarith only [hex, hmean_nn, h1]
  have hsurf_eq : surfaceEnergy .d2 R (R ^ 2 * m) Finset.univ ψ =
      R ^ 2 * kinetic .d2 Finset.univ ψ +
      (exchangeDensity 2 * ((Finset.univ : Region .d2 L).card : ℝ) -
        singlets .d2 Finset.univ ψ) / R ^ 2 -
      (R ^ 2 * m) * occupation .d2 Finset.univ ψ := by
    rw [surfaceEnergy_univ_eq_localGrand hL4]
    unfold localGrand
    rw [hunit, mul_one]
    simp only [Dim.toNat]
    ring
  have hocc_nn : 0 ≤ occupation .d2 Finset.univ ψ := by
    unfold occupation; exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hm_occ : (R ^ 2 * m) * occupation .d2 Finset.univ ψ ≤
      (kappaConst .d2 + 1) * rhoStarConst .d2 * vol .d2 R (Finset.univ : Region .d2 L) := by
    have hκ_nn : 0 ≤ kappaConst .d2 + 1 := by have := Sec1.kappaConst_pos .d2; linarith
    calc (R ^ 2 * m) * occupation .d2 Finset.univ ψ
        ≤ (kappaConst .d2 + 1) * occupation .d2 Finset.univ ψ :=
          mul_le_mul_of_nonneg_right hm hocc_nn
      _ ≤ (kappaConst .d2 + 1) * (rhoStarConst .d2 * vol .d2 R (Finset.univ : Region .d2 L)) :=
          mul_le_mul_of_nonneg_left hocc hκ_nn
      _ = _ := by ring
  unfold C_kin_ref
  linarith only [hE, hsurf_eq, hex_lb, hm_occ]

end GlobalUnreadHelpers

/-! ### Part 2: Master global excess + `D_chi 1` upper bound on `PartDraw .d2 L p' l'` -/

section GlobalExcessMaster

variable {L : ℕ} [NeZero L]

/-- Exact global trace split on `Finset.univ`:
`𝔼[pt.localTrace univ] + 𝔼[p_raw.localTrace Ωᶜ] = occupation .d2 univ ψ`. -/
lemma partSingleMean2D_univ_trace_split {p' l' : ℕ} [NeZero p']
    (τ : ℝ) (W : Window) (R μ : ℝ) (ψ : Wave .d2 L) :
    partSingleMean2D p' l' ψ (fun P ω =>
      (partTruncPair P (partNoReadRegion τ P Finset.univ ω) (waveToComplex ψ) ω).localTrace Finset.univ) +
    partSingleMean2D p' l' ψ (fun P ω =>
      (partRawPair P (waveToComplex ψ) ω).localTrace (partNoReadRegion τ P Finset.univ ω)ᶜ) =
    occupation .d2 Finset.univ ψ := by
  let φ_C := waveToComplex ψ
  let one : Sites .d2 L → ℝ := fun _ => 1
  let hone : ∀ x, one x ∈ Set.Icc (0 : ℝ) 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hi1 : ∀ P : PartDraw .d2 L p' l',
      Integrable (fun ω => partSpinLabelWeight P φ_C ω *
        (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).localTrace Finset.univ)
        (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P =>
    ((integrable_part_scalePair_noReadTrunc_all τ P Finset.univ φ_C one hone W R μ Finset.univ).1).congr
      (Filter.Eventually.of_forall fun ω => by dsimp only; rw [scalePair_const_one_localTrace])
  have hi2 : ∀ P : PartDraw .d2 L p' l',
      Integrable (fun ω => partSpinLabelWeight P φ_C ω *
        (partRawPair P φ_C ω).localTrace (partNoReadRegion τ P Finset.univ ω)ᶜ)
        (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P =>
    integrable_part_by_region τ P Finset.univ
      (fun Ω₀ ω => partSpinLabelWeight P φ_C ω * (partRawPair P φ_C ω).localTrace Ω₀ᶜ)
      fun Ω₀ => ((integrable_part_scalePair_rawPair_all P φ_C one hone W R μ Ω₀ᶜ).1).congr
        (Filter.Eventually.of_forall fun ω => by dsimp only; rw [scalePair_const_one_localTrace])
  rw [← partSingleMean2D_add ψ _ _ hi1 hi2]
  have hpt : (fun (P : PartDraw .d2 L p' l') ω =>
      (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).localTrace Finset.univ +
      (partRawPair P φ_C ω).localTrace (partNoReadRegion τ P Finset.univ ω)ᶜ) =
      fun P ω => (partRawPair P φ_C ω).localTrace Finset.univ := by
    funext P ω
    let Ω := partNoReadRegion τ P Finset.univ ω
    unfold Pair.localTrace
    have hdiag : ∀ x : Sites .d2 L,
        ∑ i : Fin 2, ((partTruncPair P Ω φ_C ω).Γ (x, i) (x, i)).re =
          if x ∈ Ω then ∑ i : Fin 2, ((partRawPair P φ_C ω).Γ (x, i) (x, i)).re else 0 := fun x => by
      by_cases hx : x ∈ Ω
      · rw [ite_eq_left hx]
        refine Finset.sum_congr rfl fun i _ => congrArg Complex.re ?_
        rw [partTruncPair_Γ_apply, ite_eq_left ⟨hx, hx⟩, partRawPair_Γ]
      · rw [ite_eq_right hx]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [partTruncPair_Γ_apply, ite_eq_right (fun h => hx h.1), Complex.zero_re]
    have hsum1 : (∑ x : Sites .d2 L, ∑ i : Fin 2, ((partTruncPair P Ω φ_C ω).Γ (x, i) (x, i)).re) =
        ∑ x : Sites .d2 L, if x ∈ Ω then ∑ i : Fin 2, ((partRawPair P φ_C ω).Γ (x, i) (x, i)).re else 0 :=
      Finset.sum_congr rfl fun x _ => hdiag x
    have hc_eq : (∑ x ∈ Ωᶜ, ∑ i : Fin 2, ((partRawPair P φ_C ω).Γ (x, i) (x, i)).re) =
        ∑ x : Sites .d2 L, if x ∉ Ω then ∑ i : Fin 2, ((partRawPair P φ_C ω).Γ (x, i) (x, i)).re else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x; simp
    rw [hsum1, hc_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ Ω <;> simp [hx]
  rw [hpt]
  exact partSingleMean2D_rawPair_localTrace Finset.univ ψ

/-- **Master finite-volume global excess + `D_chi 1` upper bound** on `PartDraw .d2 L p' l'`:
for any normalized wave `ψ`, any `δ' > 0`, and any `(p', l')`, combines:
- exact `Pair.excess` expansion on `Finset.univ`,
- `qbar_scalePair_partTruncPair_le_partRawPair_2d`,
- `partSingleMean2D_univ_traceLoss_le`,
- `partSingleMean2D_univ_exchange_step1`, and
- `surfaceEnergy_univ_eq_localGrand`. -/
theorem partSingleMean2D_univ_excess_add_D_chi_le {q p' l' : ℕ} [NeZero p']
    (hEven : IsEvenTorusSize L) (hL4 : 4 ≤ L) (D : Grid .d2 L q) (hp' : CellParams L p' l')
    (h2l' : 2 * l' ≤ q) (hL_big : 100 * l' + 6 < L)
    (W : Window) {τ R μ m δ' : ℝ} (hτ : 0 < τ) (hR : 0 < R) (hδ' : 0 < δ')
    {ψ : Wave .d2 L} (hunit : nsq ψ = 1) :
    let φ_C := waveToComplex ψ
    let one : Sites .d2 L → ℝ := fun _ => 1
    let hone : ∀ x, one x ∈ Set.Icc (0 : ℝ) 1 := fun _ => ⟨zero_le_one, le_rfl⟩
    let loss_bd := (partLossConst / τ ^ 2) * ((l' : ℝ) / R) ^ 2 * (R ^ 2 * kinetic .d2 Finset.univ ψ)
    partSingleMean2D p' l' ψ (fun P ω =>
      (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).excess W R μ Finset.univ) +
      (1 + δ') * D_chi p' l' W R one hone ψ ≤
      surfaceEnergy .d2 R (R ^ 2 * m) Finset.univ ψ +
      δ' * (R ^ 2 * kinetic .d2 Finset.univ ψ) +
      (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 + max 0 (R ^ 2 * μ)) * loss_bd +
      |R ^ 2 * m - R ^ 2 * μ| * occupation .d2 Finset.univ ψ +
      (step1ExConst2D * (τ + 1 / (l' : ℝ) + (l' : ℝ) / (q : ℝ)) + 8 / (L : ℝ)) *
        vol .d2 R (Finset.univ : Region .d2 L) := by
  intro φ_C one hone loss_bd
  have h4l' : 4 * l' + 1 < L := by omega
  let E_qbar := partSingleMean2D p' l' ψ (fun P ω =>
    (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).qbar W R Finset.univ)
  let E_tr := partSingleMean2D p' l' ψ (fun P ω =>
    (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).localTrace Finset.univ)
  let E_ex := partSingleMean2D p' l' ψ (fun P ω =>
    exchangeDensity 2 * ((partNoReadRegion τ P Finset.univ ω).card : ℝ) / R ^ 2)
  let E_loss := partSingleMean2D p' l' ψ (fun P ω =>
    (partRawPair P φ_C ω).localTrace (partNoReadRegion τ P Finset.univ ω)ᶜ)
  let E_raw := partSingleMean2D p' l' ψ (fun P ω =>
    (partRawPair P φ_C ω).qbar W R Finset.univ)
  -- 1. Exact expansion of `𝔼[pt.excess W R μ univ]`
  have hi_tr : ∀ P : PartDraw .d2 L p' l',
      Integrable (fun ω => partSpinLabelWeight P φ_C ω *
        (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).localTrace Finset.univ)
        (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P =>
    ((integrable_part_scalePair_noReadTrunc_all τ P Finset.univ φ_C one hone W R μ Finset.univ).1).congr
      (Filter.Eventually.of_forall fun ω => by dsimp only; rw [scalePair_const_one_localTrace])
  have hi_qbar : ∀ P : PartDraw .d2 L p' l',
      Integrable (fun ω => partSpinLabelWeight P φ_C ω *
        (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).qbar W R Finset.univ)
        (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P =>
    ((integrable_part_scalePair_noReadTrunc_all τ P Finset.univ φ_C one hone W R μ Finset.univ).2.2.1).congr
      (Filter.Eventually.of_forall fun ω => by dsimp only; rw [scalePair_const_one_qbar])
  have hi_ex : ∀ P : PartDraw .d2 L p' l',
      Integrable (fun ω => partSpinLabelWeight P φ_C ω *
        (exchangeDensity 2 * ((partNoReadRegion τ P Finset.univ ω).card : ℝ) / R ^ 2))
        (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P =>
    integrable_part_by_region τ P Finset.univ
      (fun Ω₀ ω => partSpinLabelWeight P φ_C ω * (exchangeDensity 2 * (Ω₀.card : ℝ) / R ^ 2))
      fun Ω₀ => ((integral_partSpinLabelWeight P φ_C).1.mul_const _)
  have hexcess_eq : partSingleMean2D p' l' ψ (fun P ω =>
        (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).excess W R μ Finset.univ) =
      E_qbar - (R ^ 2 * μ) * E_tr + E_ex := by
    have hrew : (fun (P : PartDraw .d2 L p' l') ω =>
        (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).excess W R μ Finset.univ) =
        fun P ω =>
          ((partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).qbar W R Finset.univ -
            (R ^ 2 * μ) * (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).localTrace Finset.univ) +
          exchangeDensity 2 * ((partNoReadRegion τ P Finset.univ ω).card : ℝ) / R ^ 2 := by
      funext P ω
      unfold Pair.excess
      rw [partTruncPair_Ω, Finset.inter_univ]; rfl
    rw [hrew,
      partSingleMean2D_add ψ _ _
        (fun P => ((hi_qbar P).sub ((hi_tr P).const_mul (R ^ 2 * μ))).congr
          (Filter.Eventually.of_forall fun ω => by dsimp only [Pi.sub_apply]; ring))
        hi_ex,
      partSingleMean2D_sub ψ _ _ hi_qbar
        (fun P => ((hi_tr P).const_mul (R ^ 2 * μ)).congr
          (Filter.Eventually.of_forall fun ω => by dsimp only; ring)),
      partSingleMean2D_scale ψ (R ^ 2 * μ)]
  -- 2. Truncation bound `E_qbar ≤ (1 + δ') * E_raw + 8 * (1 + 1 / δ') * (R / W.s)^2 * E_loss`
  have hi_raw : ∀ P : PartDraw .d2 L p' l',
      Integrable (fun ω => partSpinLabelWeight P φ_C ω *
        ((1 + δ') * (partRawPair P φ_C ω).qbar W R Finset.univ))
        (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P =>
    (((integrable_part_scalePair_rawPair_all P φ_C one hone W R μ Finset.univ).2.2.1).const_mul (1 + δ')).congr
      (Filter.Eventually.of_forall fun ω => by dsimp only; rw [scalePair_const_one_qbar]; ring)
  have hi_loss : ∀ P : PartDraw .d2 L p' l',
      Integrable (fun ω => partSpinLabelWeight P φ_C ω *
        (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 *
          (partRawPair P φ_C ω).localTrace (partNoReadRegion τ P Finset.univ ω)ᶜ))
        (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P =>
    ((integrable_part_by_region τ P Finset.univ
      (fun Ω₀ ω => partSpinLabelWeight P φ_C ω * (partRawPair P φ_C ω).localTrace Ω₀ᶜ)
      fun Ω₀ => ((integrable_part_scalePair_rawPair_all P φ_C one hone W R μ Ω₀ᶜ).1).congr
        (Filter.Eventually.of_forall fun ω => by dsimp only; rw [scalePair_const_one_localTrace])).const_mul
          (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2)).congr
      (Filter.Eventually.of_forall fun ω => by dsimp only; ring)
  have htrunc : E_qbar ≤ (1 + δ') * E_raw + 8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * E_loss := by
    have hm := partSingleMean2D_mono ψ
      (fun P ω => (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).qbar W R Finset.univ)
      (fun P ω => (1 + δ') * (partRawPair P φ_C ω).qbar W R Finset.univ +
        8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 *
          (partRawPair P φ_C ω).localTrace (partNoReadRegion τ P Finset.univ ω)ᶜ)
      hi_qbar
      (fun P => ((hi_raw P).add (hi_loss P)).congr
        (Filter.Eventually.of_forall fun ω => by dsimp only [Pi.add_apply]; ring))
      (fun P ω => by
        have h := qbar_scalePair_partTruncPair_le_partRawPair_2d W R hδ' P
          (partNoReadRegion τ P Finset.univ ω) φ_C ω one hone
        rwa [scalePair_const_one_qbar, scalePair_const_one_qbar, scalePair_const_one_localTrace] at h)
    rwa [partSingleMean2D_add ψ _ _ hi_raw hi_loss, partSingleMean2D_scale, partSingleMean2D_scale] at hm
  -- 3. Exact `D_chi` identity `E_raw = R^2 * kinetic univ ψ - D_chi 1 ψ`
  have hDchi_eq : E_raw = R ^ 2 * kinetic .d2 Finset.univ ψ - D_chi p' l' W R one hone ψ := by
    have hdef : D_chi p' l' W R one hone ψ =
        Absorb.weightedKinetic .d2 R one ψ -
          partSingleMean2D p' l' ψ (fun P ω =>
            (Absorb.scalePair (partRawPair P φ_C ω) one hone).qbar W R Finset.univ) := rfl
    rw [weightedKinetic_const_one] at hdef
    have hq_eq : partSingleMean2D p' l' ψ (fun P ω =>
          (Absorb.scalePair (partRawPair P φ_C ω) one hone).qbar W R Finset.univ) = E_raw :=
      congrArg (partSingleMean2D p' l' ψ) (funext fun P => funext fun ω => scalePair_const_one_qbar _ _ _ _ _)
    rw [hq_eq] at hdef
    linarith only [hdef]
  -- 4. Trace loss, Step 1 exchange, and `surfaceEnergy` identity
  have hloss_le : E_loss ≤ loss_bd :=
    partSingleMean2D_univ_traceLoss_le D hp' h2l' hL_big hτ hR ψ
  have hloss_nn : 0 ≤ E_loss := by
    unfold E_loss partSingleMean2D Law.mean
    exact Finset.sum_nonneg fun P _ => mul_nonneg ((uniformLaw _).nonnegative P)
      (integral_nonneg fun ω => mul_nonneg (partSpinLabelWeight_nonneg P _ ω)
        (Pair.localTrace_nonneg _ _))
  have htr_split : E_tr + E_loss = occupation .d2 Finset.univ ψ :=
    partSingleMean2D_univ_trace_split τ W R μ ψ
  have hex_le : E_ex ≤
      (exchangeDensity 2 * ((Finset.univ : Region .d2 L).card : ℝ) -
        singlets .d2 Finset.univ ψ) / R ^ 2 +
      (step1ExConst2D * (τ + 1 / (l' : ℝ) + (l' : ℝ) / (q : ℝ)) + 8 / (L : ℝ)) *
        vol .d2 R (Finset.univ : Region .d2 L) := by
    have h := partSingleMean2D_univ_exchange_step1 hEven D hp' h2l' h4l' hτ.le hR ψ
    rwa [hunit, mul_one, mul_one] at h
  have hsurf_eq : surfaceEnergy .d2 R (R ^ 2 * m) Finset.univ ψ =
      R ^ 2 * kinetic .d2 Finset.univ ψ +
      (exchangeDensity 2 * ((Finset.univ : Region .d2 L).card : ℝ) -
        singlets .d2 Finset.univ ψ) / R ^ 2 -
      (R ^ 2 * m) * occupation .d2 Finset.univ ψ := by
    rw [surfaceEnergy_univ_eq_localGrand hL4]
    unfold localGrand
    rw [hunit, mul_one]
    simp only [Dim.toNat]
    ring
  have hocc_nn : 0 ≤ occupation .d2 Finset.univ ψ := by
    unfold occupation; exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hdiff_m : (R ^ 2 * m - R ^ 2 * μ) * occupation .d2 Finset.univ ψ ≤
      |R ^ 2 * m - R ^ 2 * μ| * occupation .d2 Finset.univ ψ :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hocc_nn
  have hμ_loss : (R ^ 2 * μ) * E_loss ≤ max 0 (R ^ 2 * μ) * loss_bd := by
    calc (R ^ 2 * μ) * E_loss
        ≤ max 0 (R ^ 2 * μ) * E_loss := mul_le_mul_of_nonneg_right (le_max_right _ _) hloss_nn
      _ ≤ max 0 (R ^ 2 * μ) * loss_bd := mul_le_mul_of_nonneg_left hloss_le (le_max_left _ _)
  have hws_loss : 8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * E_loss ≤
      8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * loss_bd :=
    mul_le_mul_of_nonneg_left hloss_le (by positivity)
  have htr_term : -(R ^ 2 * μ * E_tr) =
      -(R ^ 2 * m) * occupation .d2 Finset.univ ψ +
      (R ^ 2 * m - R ^ 2 * μ) * occupation .d2 Finset.univ ψ + (R ^ 2 * μ) * E_loss := by
    have hEtr : E_tr = occupation .d2 Finset.univ ψ - E_loss := by linarith only [htr_split]
    rw [hEtr]; ring
  rw [hDchi_eq] at htrunc
  rw [hexcess_eq]
  linarith only [htr_term, htrunc, hex_le, hsurf_eq, hdiff_m, hμ_loss, hws_loss,
    show (1 + δ') * (R ^ 2 * kinetic .d2 Finset.univ ψ - D_chi p' l' W R one hone ψ) +
        (1 + δ') * D_chi p' l' W R one hone ψ =
      R ^ 2 * kinetic .d2 Finset.univ ψ + δ' * (R ^ 2 * kinetic .d2 Finset.univ ψ) by ring,
    show (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 + max 0 (R ^ 2 * μ)) * loss_bd =
      8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * loss_bd + max 0 (R ^ 2 * μ) * loss_bd by ring]

end GlobalExcessMaster

/-! ### Part 3: Global `nuBad2D`, `nuD2D`, and `nuEmpty2D` bounds on the reference state `Φ` -/

section GlobalNuBounds

variable {L : ℕ} [NeZero L]

lemma badCharge_univ_le_sum_charge {q : ℕ} (hq : 0 < q) (hL : q ∣ L)
    {R w : ℝ} (K : Cells .d2 L R w) (hkq : K.k ∣ q) (hk0 : K.offset = 0)
    (W : Window) (η C₂ : ℝ) (p : Pair .d2 L) :
    K.badCharge η p Finset.univ ≤ ∑ Q ∈ corners .d2 L q, K.charge W η C₂ q p Q := by
  have hpart : K.inside (Finset.univ : Region .d2 L) =
      (corners .d2 L q).biUnion fun Q => K.inside (cube q Q) := by
    ext c
    simp only [Cells.inside, Finset.mem_filter, Finset.subset_univ, and_true, Finset.mem_biUnion]
    constructor
    · intro hc
      refine ⟨Outside.siteCorner q c, Outside.siteCorner_mem_corners hq c, hc, ?_⟩
      intro x hx
      have hcz : c ∈ corners .d2 L K.k := by
        rcases Finset.mem_image.mp hc with ⟨z, hz, rfl⟩
        simpa [hk0] using hz
      -- `K.box c ⊆ cube q (siteCorner q c)` since `K.k ∣ q` and `c` is a `K.k`-corner
      rw [cube, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun j => ?_⟩
      have hxj : (x j - c j).val < K.k := (Finset.mem_filter.mp hx).2 j
      have hck : K.k ∣ (c j).val := (Finset.mem_filter.mp hcz).2 j
      have hq_div : ((c j).val / q) * q ≤ (c j).val := Nat.div_mul_le_self _ _
      have hrem_lt : (c j).val % q < q := Nat.mod_lt _ hq
      have hrem_dvd : K.k ∣ (c j).val % q := by
        have h1 : (c j).val = q * ((c j).val / q) + (c j).val % q := (Nat.div_add_mod _ _).symm
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hkq _)).mp (h1 ▸ hck)
      have hsum_lt_q : (c j).val % q + (x j - c j).val < q := by
        rcases hrem_dvd with ⟨a, ha⟩
        rcases hkq with ⟨b, hb⟩
        have hab : a < b := by
          by_contra hge
          have : b * K.k ≤ a * K.k := Nat.mul_le_mul_right K.k (Nat.le_of_not_lt hge)
          have : q ≤ (c j).val % q := by linarith [show q = b * K.k by linarith, show (c j).val % q = a * K.k by linarith]
          omega
        have : a * K.k + (x j - c j).val < b * K.k := by nlinarith
        linarith
      have hsum_lt_L : (c j).val % q + (x j - c j).val < L := by
        have hqL : q ≤ L := Nat.le_of_dvd (NeZero.pos L) hL
        omega
      have hdiff : x j - Outside.siteCorner q c j =
          ((((c j).val % q + (x j - c j).val : ℕ) : ZMod L)) := by
        have hdiv : ((c j).val : ZMod L) =
            ((((c j).val / q) * q : ℕ) : ZMod L) + (((c j).val % q : ℕ) : ZMod L) := by
          rw [← Nat.cast_add, mul_comm ((c j).val / q) q, Nat.div_add_mod]
        rw [ZMod.natCast_zmod_val] at hdiv
        have hx_cast : x j - c j = (((x j - c j).val : ℕ) : ZMod L) := (ZMod.natCast_zmod_val _).symm
        push_cast
        dsimp only [Outside.siteCorner]
        linear_combination hdiv + hx_cast
      rw [hdiff, ZMod.val_natCast_of_lt hsum_lt_L]
      exact hsum_lt_q
    · rintro ⟨_, _, hc, _⟩; exact hc
  have hdisj : ((corners .d2 L q) : Set (Sites .d2 L)).PairwiseDisjoint
      (fun Q => K.inside (cube q Q)) := by
    intro Q₁ hQ₁ Q₂ hQ₂ hne
    change Disjoint (K.inside (cube q Q₁)) (K.inside (cube q Q₂))
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    have hmem : c ∈ K.box c := by
      simp only [Cells.box, cube, Finset.mem_filter, Finset.mem_univ, true_and, sub_self,
        ZMod.val_zero]
      intro _; exact K.pos
    have h1 : c ∈ cube q Q₁ := (Finset.mem_filter.mp hc₁).2 hmem
    have h2 : c ∈ cube q Q₂ := (Finset.mem_filter.mp hc₂).2 hmem
    exact hne ((Whitney.eq_cornerOf_of_mem_cube hL hQ₁ h1).trans
      (Whitney.eq_cornerOf_of_mem_cube hL hQ₂ h2).symm)
  have hbad_sum : K.badCharge η p Finset.univ =
      ∑ Q ∈ corners .d2 L q, K.badCharge η p (cube q Q) := by
    unfold Cells.badCharge
    rw [hpart, Finset.sum_biUnion hdisj]
  rw [hbad_sum]
  refine Finset.sum_le_sum fun Q hQ => ?_
  have hmono : K.badCharge η p (cube q Q) ≤ K.badCharge η p (enlarged .d2 L q Q) := by
    unfold Cells.badCharge
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by
      split_ifs
      · exact add_nonneg zero_le_one (Pair.localTrace_nonneg _ _)
      · exact le_rfl)
    intro c hc
    rw [Cells.inside, Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, hc.2.trans (Outside.cube_subset_enlarged hQ)⟩
  unfold Cells.charge
  linarith [le_max_left (0 : ℝ) (p.q W R (enlarged .d2 L q Q) - C₂ * ((q : ℝ) / R) ^ Dim.d2.toNat)]

/-- Finite-volume bound on `partSingleMean2D p l ψ (untruncBadCharge K (2*η) ... univ)` for a single
translated reference state `ψ`, from `CubeBudget` + the bound of Theorem 3.1 (both hypotheses) + `part_untruncBadCharge_pointwise_le`. -/
lemma per_shift_untruncBadCharge_le {q p l : ℕ} [NeZero p]
    (hEven : IsEvenTorusSize L) (hL4 : 4 ≤ L) (D : Grid .d2 L q) (hp : CellParams L p l)
    (h2l : 2 * l ≤ q) (hL_big : 100 * l + 6 < L)
    (W : Window) {R w τ η μ m C₂ b cT c_pay c_cell ξ_T δ' ε_E : ℝ}
    (K : Cells .d2 L R w) (hkq : K.k ∣ q) (hk0 : K.offset = 0)
    (hR : 0 < R) (hw : 0 < w) (hwR : 1 ≤ w * R) (hτ : 0 < τ) (hη : 0 < η)
    (hcT : 0 < cT) (hc_cell : 0 < c_cell) (hδ' : 0 < δ')
    {T : Pair .d2 L → Sites .d2 L → ℝ}
    (hcb : CubeBudget D W (fun _ : Unit => K) μ η C₂ b cT c_pay c_cell ξ_T T)
    {ψ : Wave .d2 L} (hunit : nsq ψ = 1)
    (hE : surfaceEnergy .d2 R (R ^ 2 * m) Finset.univ ψ ≤ ε_E * vol .d2 R (Finset.univ : Region .d2 L))
    (hkin : R ^ 2 * kinetic .d2 Finset.univ ψ ≤ C_kin_ref * vol .d2 R (Finset.univ : Region .d2 L))
    (hocc : occupation .d2 Finset.univ ψ ≤ rhoStarConst .d2 * vol .d2 R (Finset.univ : Region .d2 L))
    {D_lb : ℝ}
    (hD_lb : -D_lb * vol .d2 R (Finset.univ : Region .d2 L) ≤
      D_chi p l W R (fun _ => (1 : ℝ)) (fun _ => ⟨zero_le_one, le_rfl⟩) ψ) :
    let φ_C := waveToComplex ψ
    let V := vol .d2 R (Finset.univ : Region .d2 L)
    let loss_coef := (partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 * C_kin_ref
    let ex_err := ε_E + ξ_T + (1 + δ') * D_lb + δ' * C_kin_ref +
      (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 + max 0 (R ^ 2 * μ)) * loss_coef +
      |R ^ 2 * m - R ^ 2 * μ| * rhoStarConst .d2 +
      (step1ExConst2D * (τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) + 8 / (L : ℝ))
    partSingleMean2D p l ψ (fun P ω =>
      Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
        (partRawPair P φ_C ω) Finset.univ) ≤
      (ex_err / (cT * c_cell) +
        (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) * loss_coef) * V := by
  intro φ_C V loss_coef ex_err
  have hV_nn : 0 ≤ V := by unfold V vol; positivity
  -- Pointwise lower bound `cT * c_cell * K.badCharge η pt univ - ξ_T * V ≤ pt.excess W R μ univ`
  have hpt_bud : ∀ (P : PartDraw .d2 L p l) (ω : CellIndex .d2 p → Label (Sites .d2 L)),
      cT * c_cell * K.badCharge η
        (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω) Finset.univ - ξ_T * V ≤
      (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).excess W R μ Finset.univ := by
    intro P ω
    let pt := partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω
    have h1 := badCharge_univ_le_sum_charge D.positive D.divides K hkq hk0 W η C₂ pt
    have h2 : c_cell * ∑ Q ∈ corners .d2 L q, K.charge W η C₂ q pt Q ≤
        ∑ Q ∈ corners .d2 L q, T pt Q := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun Q hQ => hcb.charge_le () pt Q hQ
    have h3 := hcb.sum_le_excess pt
    have h4 : cT * (c_cell * K.badCharge η pt Finset.univ) ≤
        cT * ∑ Q ∈ corners .d2 L q, T pt Q :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h1 hc_cell.le).trans h2) hcT.le
    linarith only [h3, h4]
  -- Pointwise `untruncBadCharge` bound
  have hpt_untrunc : ∀ (P : PartDraw .d2 L p l) (ω : CellIndex .d2 p → Label (Sites .d2 L)),
      Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
        (partRawPair P φ_C ω) Finset.univ ≤
      (1 / (cT * c_cell)) *
        ((partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).excess W R μ Finset.univ +
          ξ_T * V) +
      (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) *
        (partRawPair P φ_C ω).localTrace (partNoReadRegion τ P Finset.univ ω)ᶜ := by
    intro P ω
    have h1 := part_untruncBadCharge_pointwise_le hR hw hwR (by positivity : 0 < 2 * η)
      K P (partNoReadRegion τ P Finset.univ ω) Finset.univ φ_C ω
    dsimp only at h1
    rw [show 2 * η / 2 = η by ring] at h1
    have hsub_tr : (partRawPair P φ_C ω).localTrace
        (thicken .d2 (21 * w * R) (Finset.univ : Region .d2 L) \
          partNoReadRegion τ P Finset.univ ω) ≤
        (partRawPair P φ_C ω).localTrace (partNoReadRegion τ P Finset.univ ω)ᶜ := by
      refine Pair.localTrace_mono _ fun x hx => ?_
      rw [Finset.mem_sdiff] at hx
      exact Finset.mem_compl.mpr hx.2
    have hcb_nn : 0 ≤ (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) := by
      have := Outside.one_le_cellBadConst .d2 hw.le (by positivity : 0 < 2 * η); positivity
    have h2 := hpt_bud P ω
    have hcc : 0 < cT * c_cell := mul_pos hcT hc_cell
    have hbad_le : K.badCharge η (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω) Finset.univ ≤
        (1 / (cT * c_cell)) *
          ((partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).excess W R μ Finset.univ +
            ξ_T * V) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hcc]
      linarith only [h2]
    linarith only [h1, hbad_le, mul_le_mul_of_nonneg_left hsub_tr hcb_nn]
  -- Integrability & taking `partSingleMean2D p l ψ`
  let one : Sites .d2 L → ℝ := fun _ => 1
  let hone : ∀ x, one x ∈ Set.Icc (0 : ℝ) 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hi_ub : ∀ P : PartDraw .d2 L p l,
      Integrable (fun ω => partSpinLabelWeight P φ_C ω *
        Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
          (partRawPair P φ_C ω) Finset.univ)
        (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := fun P => by
    refine integrable_part_by_region τ P Finset.univ
      (fun Ω₀ ω => partSpinLabelWeight P φ_C ω *
        Outside.untruncBadCharge K (2 * η) Ω₀ (partRawPair P φ_C ω) Finset.univ) fun Ω₀ => ?_
    refine integrable_part_weighted_bounded P φ_C
      (measurable_part_badCharge_and_empty K η P Ω₀ Finset.univ φ_C).1
      (M := (K.origins.card : ℝ) * (1 + (torusSites .d2 L : ℝ))) fun ω => ?_
    classical
    rw [abs_of_nonneg (Finset.sum_nonneg fun z _ => by
      split_ifs
      · exact add_nonneg zero_le_one (Pair.localTrace_nonneg _ _)
      · exact le_rfl)]
    unfold Outside.untruncBadCharge
    have hle : ∑ z ∈ K.inside (Finset.univ : Region .d2 L),
        (if Outside.untruncBad R (2 * η) Ω₀ (partRawPair P φ_C ω) (K.large z)
         then 1 + (partRawPair P φ_C ω).localTrace (K.large z) else 0) ≤
        ∑ _z ∈ K.origins, (1 + (torusSites .d2 L : ℝ)) := by
      refine (Finset.sum_le_sum fun z _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun _ _ _ => by positivity)
      split_ifs
      · have htr_le : (partRawPair P φ_C ω).localTrace (K.large z) ≤ (torusSites .d2 L : ℝ) := by
          have h1 := localTrace_le_card_2d (partRawPair P φ_C ω) (K.large z)
          have h2 : (K.large z).card ≤ torusSites .d2 L := by
            simpa [Finset.card_univ, card_site, torusSites] using Finset.card_le_card (Finset.subset_univ (K.large z))
          exact h1.trans (Nat.cast_le.mpr h2)
        linarith
      · positivity
    have hconst : ∑ _z ∈ K.origins, (1 + (torusSites .d2 L : ℝ)) =
        (K.origins.card : ℝ) * (1 + (torusSites .d2 L : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    linarith only [hle, hconst]
  have hi_ex : ∀ P : PartDraw .d2 L p l,
      Integrable (fun ω => partSpinLabelWeight P φ_C ω *
        (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).excess W R μ Finset.univ)
        (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := fun P => by
    have hq := (integrable_part_scalePair_noReadTrunc_all τ P Finset.univ φ_C one hone W R μ Finset.univ).2.2.1
    have ht := (integrable_part_scalePair_noReadTrunc_all τ P Finset.univ φ_C one hone W R μ Finset.univ).1
    have hv : Integrable (fun ω => partSpinLabelWeight P φ_C ω *
        (exchangeDensity 2 * ((partNoReadRegion τ P Finset.univ ω).card : ℝ) / R ^ 2))
        (allMeasure (Sites .d2 L) (CellIndex .d2 p)) :=
      integrable_part_by_region τ P Finset.univ
        (fun Ω₀ ω => partSpinLabelWeight P φ_C ω * (exchangeDensity 2 * (Ω₀.card : ℝ) / R ^ 2))
        fun Ω₀ => (integral_partSpinLabelWeight P φ_C).1.mul_const _
    refine ((hq.sub (ht.const_mul (R ^ 2 * μ))).add hv).congr (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only [Pi.add_apply, Pi.sub_apply]
    rw [scalePair_const_one_qbar, scalePair_const_one_localTrace]
    unfold Pair.excess
    rw [partTruncPair_Ω, Finset.inter_univ]
    change _ - _ + _ = partSpinLabelWeight P φ_C ω * (_ - _ + exchangeDensity 2 * ((partNoReadRegion τ P Finset.univ ω).card : ℝ) / R ^ 2)
    ring
  have hi_const : ∀ P : PartDraw .d2 L p l,
      Integrable (fun ω => partSpinLabelWeight P φ_C ω * (ξ_T * V))
        (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := fun P =>
    (integral_partSpinLabelWeight P φ_C).1.mul_const _
  have hi_loss : ∀ P : PartDraw .d2 L p l,
      Integrable (fun ω => partSpinLabelWeight P φ_C ω *
        (partRawPair P φ_C ω).localTrace (partNoReadRegion τ P Finset.univ ω)ᶜ)
        (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := fun P =>
    integrable_part_by_region τ P Finset.univ
      (fun Ω₀ ω => partSpinLabelWeight P φ_C ω * (partRawPair P φ_C ω).localTrace Ω₀ᶜ)
      fun Ω₀ => ((integrable_part_scalePair_rawPair_all P φ_C one hone W R μ Ω₀ᶜ).1).congr
        (Filter.Eventually.of_forall fun ω => by dsimp only; rw [scalePair_const_one_localTrace])
  have hmean_const : partSingleMean2D p l ψ (fun _ _ => ξ_T * V) = ξ_T * V :=
    partSingleMean2D_const hunit (ξ_T * V)
  have hmono := partSingleMean2D_mono ψ
    (fun P ω => Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
      (partRawPair P φ_C ω) Finset.univ)
    (fun P ω => (1 / (cT * c_cell)) *
      ((partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).excess W R μ Finset.univ +
        ξ_T * V) +
      (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) *
        (partRawPair P φ_C ω).localTrace (partNoReadRegion τ P Finset.univ ω)ᶜ)
    hi_ub
    (fun P => ((((hi_ex P).add (hi_const P)).const_mul (1 / (cT * c_cell))).add
      ((hi_loss P).const_mul ((360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η)))).congr
      (Filter.Eventually.of_forall fun ω => by dsimp only [Pi.add_apply]; ring))
    hpt_untrunc
  rw [partSingleMean2D_add ψ _ _
        (fun P => (((hi_ex P).add (hi_const P)).const_mul (1 / (cT * c_cell))).congr
          (Filter.Eventually.of_forall fun ω => by dsimp only [Pi.add_apply]; ring))
        (fun P => ((hi_loss P).const_mul ((360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η))).congr
          (Filter.Eventually.of_forall fun ω => by dsimp only; ring)),
      partSingleMean2D_scale ψ (1 / (cT * c_cell)),
      partSingleMean2D_add ψ _ _ hi_ex hi_const,
      hmean_const,
      partSingleMean2D_scale ψ ((360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η))] at hmono
  -- Substitute master excess bound and loss bound
  have hmaster := partSingleMean2D_univ_excess_add_D_chi_le hEven hL4 D hp h2l hL_big W
    (μ := μ) (m := m) hτ hR hδ' hunit
  dsimp only at hmaster
  have hloss_bd : (partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 * (R ^ 2 * kinetic .d2 Finset.univ ψ) ≤
      loss_coef * V := by
    have h1 := mul_le_mul_of_nonneg_left hkin (show 0 ≤ (partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 by
      have := partLossConst_pos; positivity)
    dsimp only [loss_coef]
    linarith only [h1, show (partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 * (C_kin_ref * V) =
      (partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 * C_kin_ref * V by ring]
  have hE_loss_le : partSingleMean2D p l ψ (fun P ω =>
      (partRawPair P φ_C ω).localTrace (partNoReadRegion τ P Finset.univ ω)ᶜ) ≤ loss_coef * V :=
    (partSingleMean2D_univ_traceLoss_le D hp h2l hL_big hτ hR ψ).trans hloss_bd
  have hex_ub : partSingleMean2D p l ψ (fun P ω =>
        (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).excess W R μ Finset.univ) +
      ξ_T * V ≤ ex_err * V := by
    have hD_term := mul_le_mul_of_nonneg_left hD_lb (show (0 : ℝ) ≤ 1 + δ' by linarith)
    have hkin_term := mul_le_mul_of_nonneg_left hkin hδ'.le
    have hloss_term := mul_le_mul_of_nonneg_left hloss_bd
      (show (0 : ℝ) ≤ 8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 + max 0 (R ^ 2 * μ) from
        add_nonneg (by positivity) (le_max_left _ _))
    have hocc_term := mul_le_mul_of_nonneg_left hocc (abs_nonneg (R ^ 2 * m - R ^ 2 * μ))
    dsimp only [ex_err]
    linarith only [hmaster, hE, hD_term, hkin_term, hloss_term, hocc_term,
      show (1 + δ') * (-D_lb * V) = -((1 + δ') * D_lb * V) by ring,
      show (ε_E + ξ_T + (1 + δ') * D_lb + δ' * C_kin_ref +
        (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 + max 0 (R ^ 2 * μ)) * loss_coef +
        |R ^ 2 * m - R ^ 2 * μ| * rhoStarConst .d2 +
        (step1ExConst2D * (τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) + 8 / (L : ℝ))) * V =
        ε_E * V + ξ_T * V + (1 + δ') * D_lb * V + δ' * (C_kin_ref * V) +
        (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 + max 0 (R ^ 2 * μ)) * (loss_coef * V) +
        |R ^ 2 * m - R ^ 2 * μ| * (rhoStarConst .d2 * V) +
        (step1ExConst2D * (τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) + 8 / (L : ℝ)) * V by ring]
  have hcc : 0 < cT * c_cell := mul_pos hcT hc_cell
  have h1 := mul_le_mul_of_nonneg_left hex_ub (show (0 : ℝ) ≤ 1 / (cT * c_cell) by positivity)
  have hcb_nn : 0 ≤ (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) := by
    have := Outside.one_le_cellBadConst .d2 hw.le (by positivity : 0 < 2 * η); positivity
  have h2 := mul_le_mul_of_nonneg_left hE_loss_le hcb_nn
  linarith only [hmono, h1, h2,
    show 1 / (cT * c_cell) * (ex_err * V) +
        (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) * (loss_coef * V) =
      (ex_err / (cT * c_cell) +
        (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) * loss_coef) * V by ring]

/-- Finite-volume bound on `∑ Q ∈ corners .d2 L q, D_pos_phys p₁ l₁ q W R ψ Q` for a single
translated reference state `ψ`, from `CubeBudget` (`pt₁.excess ≥ -ξ_T * V`) +
`step4_excess_gain_part_2d` (`φ = 1`, `A = corners .d2 L q`) + `partSingleMean2D_univ_excess_add_D_chi_le`. -/
lemma per_shift_sum_D_pos_phys_le {q p₁ l₁ : ℕ} [NeZero p₁]
    (hEven : IsEvenTorusSize L) (hL4 : 4 ≤ L) (hL14 : 14 * q ≤ L)
    (D : Grid .d2 L q) (hp₁ : CellParams L p₁ l₁)
    (h2l₁ : 2 * l₁ ≤ q) (hL_big : 100 * l₁ + 6 < L)
    (W : Window) (hα0 : 0 ≤ W.α) (hα1 : W.α ≤ 1) (hst : W.stop ≤ q)
    {R w τ η μ m C₂ b cT c_pay c_cell ξ_T δ' δ_rem C_n ε_E : ℝ}
    (K : Cells .d2 L R w)
    (hR : 0 < R) (hτ : 0 < τ) (hcT : 0 < cT)
    (hδ' : 0 < δ') (hδ_rem0 : 0 ≤ δ_rem) (hδ_rem1 : δ_rem ≤ 1)
    (hCn : 0 ≤ C_n) (hε_E0 : 0 ≤ ε_E) (hξ_T0 : 0 ≤ ξ_T)
    {T : Pair .d2 L → Sites .d2 L → ℝ}
    (hcb : CubeBudget D W (fun _ : Unit => K) μ η C₂ b cT c_pay c_cell ξ_T T)
    {ψ : Wave .d2 L} (hunit : nsq ψ = 1)
    (hE : surfaceEnergy .d2 R (R ^ 2 * m) Finset.univ ψ ≤ ε_E * vol .d2 R (Finset.univ : Region .d2 L))
    (hkin : R ^ 2 * kinetic .d2 Finset.univ ψ ≤ C_kin_ref * vol .d2 R (Finset.univ : Region .d2 L))
    (hocc : occupation .d2 Finset.univ ψ ≤ rhoStarConst .d2 * vol .d2 R (Finset.univ : Region .d2 L))
    (hDrem : ∀ (A' : Finset (Sites .d2 L)), A' ⊆ corners .d2 L q →
      (∀ Q₁ ∈ A', ∀ Q₂ ∈ A', Q₁ ≠ Q₂ → 7 * q ≤ torusMaxDist Q₁ Q₂) →
      let χ_rem : Sites .d2 L → ℝ := partStep4Chi q A' none;
      let hrem : ∀ x, (1 : ℝ) * χ_rem x ∈ Set.Icc (0 : ℝ) 1 := fun x => by
        simpa only [one_mul] using partStep4Chi_mem_Icc q A' none x;
      (-δ_rem) * (Absorb.weightedKinetic .d2 R (fun x => (1 : ℝ) * χ_rem x) ψ +
          C_n * occupation .d2 Finset.univ ψ) ≤
        D_chi p₁ l₁ W R (fun x => (1 : ℝ) * χ_rem x) hrem ψ) :
    let V := vol .d2 R (Finset.univ : Region .d2 L)
    let s₁ := (q : ℝ) / R
    let loss_coef := (partLossConst / τ ^ 2) * ((l₁ : ℝ) / R) ^ 2 * C_kin_ref
    let top_err := ε_E + ξ_T + δ' * C_kin_ref +
      (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 + max 0 (R ^ 2 * μ)) * loss_coef +
      |R ^ 2 * m - R ^ 2 * μ| * rhoStarConst .d2 +
      (step1ExConst2D * (τ + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) + 8 / (L : ℝ))
    ∑ Q ∈ corners .d2 L q, D_pos_phys p₁ l₁ q W R ψ Q ≤
      441 * (top_err + δ_rem * C_kin_ref + (C_n * δ_rem) * rhoStarConst .d2 +
        (352 / s₁ ^ 2) * rhoStarConst .d2) * V := by
  intro V s₁ loss_coef top_err
  let φ_C := waveToComplex ψ
  let one : Sites .d2 L → ℝ := fun _ => 1
  let hone : ∀ x, one x ∈ Set.Icc (0 : ℝ) 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  -- 1. Lower bound `-ξ_T * V ≤ 𝔼[pt₁.excess W R μ univ]` from `CubeBudget`
  have hpt_lb : ∀ (P : PartDraw .d2 L p₁ l₁) (ω : CellIndex .d2 p₁ → Label (Sites .d2 L)),
      -(ξ_T * V) ≤ (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).excess W R μ Finset.univ := by
    intro P ω
    let pt := partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω
    have hsum_nn : 0 ≤ ∑ a ∈ corners .d2 L q, T pt a :=
      Finset.sum_nonneg fun a ha => hcb.nonneg pt a ha
    have h3 := hcb.sum_le_excess pt
    nlinarith only [h3, hsum_nn, hcT]
  have hi_ex : ∀ P : PartDraw .d2 L p₁ l₁,
      Integrable (fun ω => partSpinLabelWeight P φ_C ω *
        (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).excess W R μ Finset.univ)
        (allMeasure (Sites .d2 L) (CellIndex .d2 p₁)) := fun P => by
    have hq := (integrable_part_scalePair_noReadTrunc_all τ P Finset.univ φ_C one hone W R μ Finset.univ).2.2.1
    have ht := (integrable_part_scalePair_noReadTrunc_all τ P Finset.univ φ_C one hone W R μ Finset.univ).1
    have hv : Integrable (fun ω => partSpinLabelWeight P φ_C ω *
        (exchangeDensity 2 * ((partNoReadRegion τ P Finset.univ ω).card : ℝ) / R ^ 2))
        (allMeasure (Sites .d2 L) (CellIndex .d2 p₁)) :=
      integrable_part_by_region τ P Finset.univ
        (fun Ω₀ ω => partSpinLabelWeight P φ_C ω * (exchangeDensity 2 * (Ω₀.card : ℝ) / R ^ 2))
        fun Ω₀ => (integral_partSpinLabelWeight P φ_C).1.mul_const _
    refine ((hq.sub (ht.const_mul (R ^ 2 * μ))).add hv).congr (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only [Pi.add_apply, Pi.sub_apply]
    rw [scalePair_const_one_qbar, scalePair_const_one_localTrace]
    unfold Pair.excess
    rw [partTruncPair_Ω, Finset.inter_univ]
    change _ - _ + _ = partSpinLabelWeight P φ_C ω * (_ - _ + exchangeDensity 2 * ((partNoReadRegion τ P Finset.univ ω).card : ℝ) / R ^ 2)
    ring
  have hex_lb : -(ξ_T * V) ≤ partSingleMean2D p₁ l₁ ψ (fun P ω =>
      (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).excess W R μ Finset.univ) := by
    have hm := partSingleMean2D_mono ψ (fun _ _ => -(ξ_T * V)) _
      (fun P => (integral_partSpinLabelWeight P φ_C).1.mul_const _) hi_ex hpt_lb
    have hconst : partSingleMean2D p₁ l₁ ψ (fun _ _ => -(ξ_T * V)) = -(ξ_T * V) :=
      partSingleMean2D_const hunit (-(ξ_T * V))
    rwa [hconst] at hm
  -- 2. Master excess upper bound → `(1 + δ') * D_chi 1 ψ ≤ top_err * V`
  have hmaster := partSingleMean2D_univ_excess_add_D_chi_le hEven hL4 D hp₁ h2l₁ hL_big W
    (μ := μ) (m := m) hτ hR hδ' hunit
  dsimp only at hmaster
  have hloss_bd : (partLossConst / τ ^ 2) * ((l₁ : ℝ) / R) ^ 2 * (R ^ 2 * kinetic .d2 Finset.univ ψ) ≤
      loss_coef * V := by
    have h1 := mul_le_mul_of_nonneg_left hkin (show 0 ≤ (partLossConst / τ ^ 2) * ((l₁ : ℝ) / R) ^ 2 by
      have := partLossConst_pos; positivity)
    dsimp only [loss_coef]
    linarith only [h1, show (partLossConst / τ ^ 2) * ((l₁ : ℝ) / R) ^ 2 * (C_kin_ref * V) =
      (partLossConst / τ ^ 2) * ((l₁ : ℝ) / R) ^ 2 * C_kin_ref * V by ring]
  have hD_ub : (1 + δ') * D_chi p₁ l₁ W R one hone ψ ≤ top_err * V := by
    have hkin_term := mul_le_mul_of_nonneg_left hkin hδ'.le
    have hloss_term := mul_le_mul_of_nonneg_left hloss_bd
      (show (0 : ℝ) ≤ 8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 + max 0 (R ^ 2 * μ) from
        add_nonneg (by positivity) (le_max_left _ _))
    have hocc_term := mul_le_mul_of_nonneg_left hocc (abs_nonneg (R ^ 2 * m - R ^ 2 * μ))
    dsimp only [top_err]
    linarith only [hmaster, hex_lb, hE, hkin_term, hloss_term, hocc_term,
      show (ε_E + ξ_T + δ' * C_kin_ref +
        (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 + max 0 (R ^ 2 * μ)) * loss_coef +
        |R ^ 2 * m - R ^ 2 * μ| * rhoStarConst .d2 +
        (step1ExConst2D * (τ + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) + 8 / (L : ℝ))) * V =
        ε_E * V + ξ_T * V + δ' * (C_kin_ref * V) +
        (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 + max 0 (R ^ 2 * μ)) * (loss_coef * V) +
        |R ^ 2 * m - R ^ 2 * μ| * (rhoStarConst .d2 * V) +
        (step1ExConst2D * (τ + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) + 8 / (L : ℝ)) * V by ring]
  -- 3. Step 4 `step4_excess_gain_part_2d` with `φ = 1`, `A = corners .d2 L q`
  have hstep4 := ReductionLaw2D.step4_excess_gain_part_2d D hL14 W hα0 hα1 hst hR hδ_rem0 hδ_rem1
    (Finset.Subset.refl (corners .d2 L q)) one hone (fun _ _ _ _ => rfl) ψ hDrem
  dsimp only at hstep4
  rw [weightedKinetic_const_one] at hstep4
  have hocc_S3 : occupation .d2 (((corners .d2 L q).biUnion (neighborhood .d2 q 3)).biUnion (cube q)) ψ ≤
      occupation .d2 Finset.univ ψ := by
    unfold occupation
    refine Finset.sum_le_sum fun η _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_left (Finset.subset_univ _))
  -- Note `D_chi ≤ (1 + δ') * D_chi` whenever `0 ≤ D_chi`, or directly handle both signs!
  have hsum_nn : 0 ≤ ∑ Q ∈ corners .d2 L q, D_pos_phys p₁ l₁ q W R ψ Q :=
    Finset.sum_nonneg fun Q _ => D_pos_phys_nonneg p₁ l₁ q W R ψ Q
  have hV_nn : 0 ≤ V := by unfold V vol; positivity
  have hD_le_top : D_chi p₁ l₁ W R one hone ψ ≤ top_err * V := by
    by_cases hD0 : 0 ≤ D_chi p₁ l₁ W R one hone ψ
    · nlinarith only [hD_ub, hD0, hδ']
    · have htop_nn : 0 ≤ top_err := by
        dsimp only [top_err, loss_coef]
        have := C_kin_ref_pos
        have := partLossConst_pos
        have := step1ExConst2D_pos
        have := Sec1.rhoStarConst_pos .d2
        have hmx : 0 ≤ max 0 (R ^ 2 * μ) := le_max_left _ _
        positivity
      nlinarith only [hD0, htop_nn, hV_nn]
  have hkin_r := mul_le_mul_of_nonneg_left hkin hδ_rem0
  have hocc_352 := mul_le_mul_of_nonneg_left (hocc_S3.trans hocc) (show (0 : ℝ) ≤ 352 / s₁ ^ 2 by positivity)
  have hCn_term : (C_n * δ_rem) * occupation .d2 Finset.univ ψ ≤
      (C_n * δ_rem) * (rhoStarConst .d2 * V) :=
    mul_le_mul_of_nonneg_left hocc (mul_nonneg hCn hδ_rem0)
  linarith only [hstep4, hD_le_top, hkin_r, hocc_352, hCn_term]

lemma nuBad2D_le_of_per_shift {R w : ℝ} {p l q : ℕ} [NeZero p]
    (hR : 0 < R) (hq : 0 < q) (hp : CellParams L p l) (h2l : 2 * l ≤ L) (hL : q ∣ L)
    (K : Cells .d2 L R w) (hkq : K.k ∣ q) (hk0 : K.offset = 0)
    {τ η B_bad : ℝ} (Φ : Wave .d2 L)
    (hshift : ∀ a : Sites .d2 L,
      partSingleMean2D p l (translateWave a Φ) (fun P ω =>
        Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
          (partRawPair P (waveToComplex (translateWave a Φ)) ω) Finset.univ) ≤
        B_bad * vol .d2 R (Finset.univ : Region .d2 L)) :
    nuBad2D p l q K τ η Φ ≤ B_bad := by
  have hV_pos : 0 < vol .d2 R (Finset.univ : Region .d2 L) := by
    unfold vol
    have hL0 : 0 < (Finset.univ : Region .d2 L).card := Finset.card_pos.mpr ⟨0, Finset.mem_univ _⟩
    positivity
  have hmul : nuBad2D p l q K τ η Φ * vol .d2 R (Finset.univ : Region .d2 L) ≤
      B_bad * vol .d2 R (Finset.univ : Region .d2 L) := by
    rw [nuBad2D_mul_vol_eq hR hq hp h2l hL K hkq hk0 τ η Φ]
    exact ((Outside.unifSiteLaw .d2 L).mean_le fun a _ => hshift a).trans
      (le_of_eq ((Outside.unifSiteLaw .d2 L).mean_const _))
  exact le_of_mul_le_mul_right hmul hV_pos

lemma nuD2D_le_of_per_shift {p₁ l₁ q : ℕ} [NeZero p₁] {R B_D : ℝ}
    (hR : 0 < R) (hq : 0 < q) (hp₁ : CellParams L p₁ l₁) (h2l₁ : 2 * l₁ ≤ L) (hL : q ∣ L)
    (W : Window) (Φ : Wave .d2 L)
    (hshift : ∀ a : Sites .d2 L,
      ∑ Q ∈ corners .d2 L q, D_pos_phys p₁ l₁ q W R (translateWave a Φ) Q ≤
        B_D * vol .d2 R (Finset.univ : Region .d2 L)) :
    nuD2D p₁ l₁ q W R Φ ≤ B_D := by
  have hV_pos : 0 < vol .d2 R (Finset.univ : Region .d2 L) := by
    unfold vol
    have hL0 : 0 < (Finset.univ : Region .d2 L).card := Finset.card_pos.mpr ⟨0, Finset.mem_univ _⟩
    positivity
  have hmul : nuD2D p₁ l₁ q W R Φ * vol .d2 R (Finset.univ : Region .d2 L) ≤
      B_D * vol .d2 R (Finset.univ : Region .d2 L) := by
    rw [nuD2D_mul_vol_eq hR hq hp₁ h2l₁ hL W Φ]
    exact ((Outside.unifSiteLaw .d2 L).mean_le fun a _ => hshift a).trans
      (le_of_eq ((Outside.unifSiteLaw .d2 L).mean_const _))
  exact le_of_mul_le_mul_right hmul hV_pos

/-- Exact occupation of a normalized sector-`h` wave on `Finset.univ` equals `h`. -/
lemma occupation_univ_of_sector {h : ℕ} {ψ : Wave .d2 L}
    (hsec : sector .d2 L h ψ) (hunit : nsq ψ = 1) :
    occupation .d2 Finset.univ ψ = (h : ℝ) := by
  unfold occupation
  have h1 : ∑ η : TJConf (Sites .d2 L), ((holes η ∩ Finset.univ).card : ℝ) * ‖ψ η‖ ^ 2 =
      ∑ η : TJConf (Sites .d2 L), (h : ℝ) * ‖ψ η‖ ^ 2 := by
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [Finset.inter_univ]
    by_cases heq : (holes η).card = h
    · rw [heq]
    · rw [hsec η heq, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
  rw [h1, ← Finset.mul_sum]
  change (h : ℝ) * nsq ψ = (h : ℝ)
  rw [hunit, mul_one]

/-- Bound `K.origins.card ≤ (64 / w ^ 2) * vol .d2 R univ` from `K.size` (`w * R / 8 ≤ K.k`). -/
lemma cells_origins_card_le_vol {R w : ℝ} (hR : 0 < R) (hw : 0 < w) (K : Cells .d2 L R w) :
    (K.origins.card : ℝ) ≤ (64 / w ^ 2) * vol .d2 R (Finset.univ : Region .d2 L) := by
  have hcard : K.origins.card = (L / K.k) ^ Dim.d2.toNat := by
    unfold Cells.origins
    rw [Finset.card_image_of_injective _ (add_left_injective K.offset), card_corners .d2 K.divides]
  have hL_eq : L = K.k * (L / K.k) := (Nat.mul_div_cancel' K.divides).symm
  have hk_pos : (0 : ℝ) < K.k := Nat.cast_pos.mpr K.pos
  have hdiv : ((L / K.k : ℕ) : ℝ) = (L : ℝ) / (K.k : ℝ) := by
    rw [eq_div_iff hk_pos.ne']
    exact_mod_cast (mul_comm (L / K.k) K.k ▸ hL_eq.symm)
  have hvol : vol .d2 R (Finset.univ : Region .d2 L) = (L : ℝ) ^ 2 / R ^ 2 := by
    unfold vol; rw [Finset.card_univ, card_site]; simp [Dim.toNat]
  rw [hcard, hvol, show Dim.d2.toNat = 2 from rfl, Nat.cast_pow, hdiv, div_pow]
  have hk_ge : w * R / 8 ≤ (K.k : ℝ) := K.size.1
  have hinv : 1 / (K.k : ℝ) ≤ 8 / (w * R) := by
    rw [div_le_div_iff₀ hk_pos (by positivity)]
    linarith
  have hinv_sq : (1 / (K.k : ℝ)) ^ 2 ≤ (8 / (w * R)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hinv 2
  have hL2 : (0 : ℝ) ≤ (L : ℝ) ^ 2 := sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hinv_sq hL2
  have hlhs : (L : ℝ) ^ 2 * (1 / (K.k : ℝ)) ^ 2 = (L : ℝ) ^ 2 / (K.k : ℝ) ^ 2 := by ring
  have hrhs : (L : ℝ) ^ 2 * (8 / (w * R)) ^ 2 = (64 / w ^ 2) * ((L : ℝ) ^ 2 / R ^ 2) := by
    field_simp [hw.ne', hR.ne']; ring
  linarith only [h1, hlhs, hrhs]

/-- Global `nuEmpty2D` bound from sector hole conservation (`GlueRef2D.global_rawEmptyVolume_le`),
`GlueCov2D.nuEmpty2D_mul_vol_eq`, and `GlueCov2D.nuBad2D_mul_vol_eq`. -/
lemma nuEmpty2D_le_of_sector {R w J b τ η : ℝ} {p l q : ℕ} [NeZero p]
    (hJ : 0 < J) (hRJ : R = polaronR .d2 (4 / J)) (hR : 0 < R) (hw : 1 ≤ w)
    (_hb : 0 < b) (_hb8 : b < 1 / 8) (hη : 0 < η)
    (hq : 0 < q) (hp : CellParams L p l) (h2l : 2 * l ≤ L) (hL : q ∣ L)
    (K : Cells .d2 L R w) (hkq : K.k ∣ q) (hk0 : K.offset = 0)
    {Φ : Wave .d2 L} (hunit : nsq Φ = 1)
    (hsec : sector .d2 L ⌊cutoff .d2 J (8 * b) * (torusSites .d2 L : ℝ)⌋₊ Φ)
    (hη_small : 128 * η / rhoStarConst .d2 ≤ 2 * b)
    (hbad_small : nuBad2D p l q K τ η Φ / rhoStarConst .d2 ≤ 2 * b)
    (hV_big : 1 / (rhoStarConst .d2 * vol .d2 R (Finset.univ : Region .d2 L)) ≤ 4 * b) :
    nuEmpty2D p l q K τ η Φ ≤ 16 * b := by
  have hw0 : 0 < w := zero_lt_one.trans_le hw
  have hρ_pos : 0 < rhoStarConst .d2 := Sec1.rhoStarConst_pos .d2
  have hV_pos : 0 < vol .d2 R (Finset.univ : Region .d2 L) := by
    unfold vol
    have hL0 : 0 < (Finset.univ : Region .d2 L).card := Finset.card_pos.mpr ⟨0, Finset.mem_univ _⟩
    positivity
  let V := vol .d2 R (Finset.univ : Region .d2 L)
  -- Express `cutoff .d2 J (8 * b) * torusSites .d2 L = (1 - 8 * b) * rhoStarConst .d2 * V`
  have hcut_eq : cutoff .d2 J (8 * b) * (torusSites .d2 L : ℝ) =
      (1 - 8 * b) * rhoStarConst .d2 * V := by
    have hvol_pow : J ^ densExp .d2 = (R ^ 2)⁻¹ := by
      have h1 := WeakExchange.length_vol .d2 hJ
      rw [← hRJ] at h1
      have hd : (Dim.d2.toReal : ℝ) = 2 := by norm_num [Dim.toReal]
      rw [hd, Real.rpow_neg hR.le, Real.rpow_two] at h1
      exact h1.symm
    have hV_eq : V = (torusSites .d2 L : ℝ) / R ^ 2 := by
      unfold V vol torusSites; rw [Finset.card_univ, card_site]; rfl
    unfold cutoff
    have hde : Dim.d2.toReal / (Dim.d2.toReal + 2) = densExp .d2 := rfl
    rw [hde, hvol_pow, hV_eq]
    ring
  have hh_lb : (1 - 8 * b) * rhoStarConst .d2 * V - 1 ≤
      (⌊cutoff .d2 J (8 * b) * (torusSites .d2 L : ℝ)⌋₊ : ℝ) := by
    rw [← hcut_eq]
    linarith [Nat.lt_floor_add_one (cutoff .d2 J (8 * b) * (torusSites .d2 L : ℝ))]
  -- Per-shift `global_rawEmptyVolume_le` averaged over `P, ω`
  have hper_a : ∀ a : Sites .d2 L,
      rhoStarConst .d2 * partSingleMean2D p l (translateWave a Φ) (fun P ω =>
        Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
          (partRawPair P (waveToComplex (translateWave a Φ)) ω) Finset.univ) ≤
      8 * b * rhoStarConst .d2 * V + 1 + 2 * η * (K.origins.card : ℝ) +
      partSingleMean2D p l (translateWave a Φ) (fun P ω =>
        Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
          (partRawPair P (waveToComplex (translateWave a Φ)) ω) Finset.univ) := by
    intro a
    let ψ := translateWave a Φ
    let φ_C := waveToComplex ψ
    have hψ_unit : nsq ψ = 1 := (nsq_translateWave a Φ).trans hunit
    have hψ_sec : sector .d2 L ⌊cutoff .d2 J (8 * b) * (torusSites .d2 L : ℝ)⌋₊ ψ :=
      sector_translateWave a hsec
    have hψ_occ : occupation .d2 Finset.univ ψ =
        (⌊cutoff .d2 J (8 * b) * (torusSites .d2 L : ℝ)⌋₊ : ℝ) :=
      occupation_univ_of_sector hψ_sec hψ_unit
    -- Pointwise inequality via `global_rawEmptyVolume_le` (note `untruncEmptyVolume = rawEmptyVolume` and `untruncBadCharge = rawBadCharge`)
    have hpt : ∀ (P : PartDraw .d2 L p l) (ω : CellIndex .d2 p → Label (Sites .d2 L)),
        rhoStarConst .d2 * Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P φ_C ω) Finset.univ ≤
        rhoStarConst .d2 * V - (partRawPair P φ_C ω).localTrace Finset.univ +
          2 * η * (K.origins.card : ℝ) +
          Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P φ_C ω) Finset.univ := fun P ω => by
      have h := global_rawEmptyVolume_le hR hw0 (by positivity : 0 ≤ 2 * η) K
        (partRawPair P φ_C ω) (partNoReadRegion τ P Finset.univ ω) (Finset.subset_univ _)
      exact h
    -- Integrability of LHS and RHS terms
    have hi_emp : ∀ P : PartDraw .d2 L p l,
        Integrable (fun ω => partSpinLabelWeight P φ_C ω *
          (rhoStarConst .d2 * Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P φ_C ω) Finset.univ))
          (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := fun P => by
      refine (integrable_part_by_region τ P Finset.univ
        (fun Ω₀ ω => partSpinLabelWeight P φ_C ω *
          Outside.untruncEmptyVolume K (2 * η) Ω₀ (partRawPair P φ_C ω) Finset.univ)
        fun Ω₀ => integrable_part_weighted_bounded P φ_C
          (measurable_part_badCharge_and_empty K η P Ω₀ Finset.univ φ_C).2.2.1
          (M := (K.origins.card : ℝ) * V) fun ω => by
          classical
          rw [abs_of_nonneg (Finset.sum_nonneg fun z _ => by
            split_ifs
            · unfold vol; positivity
            · exact le_rfl)]
          unfold Outside.untruncEmptyVolume
          have hle : ∑ z ∈ K.inside (Finset.univ : Region .d2 L),
              (if Outside.untruncEmpty R (2 * η) Ω₀ (partRawPair P φ_C ω) (K.large z)
               then vol .d2 R (K.box z) else 0) ≤ ∑ _z ∈ K.origins, V := by
            refine (Finset.sum_le_sum fun z _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun _ _ _ => hV_pos.le)
            split_ifs
            · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_univ _)))
                (by positivity)
            · exact hV_pos.le
          simpa [Finset.sum_const, nsmul_eq_mul] using hle).const_mul _ |>.congr
        (Filter.Eventually.of_forall fun ω => by ring)
    have hi_const : ∀ P : PartDraw .d2 L p l,
        Integrable (fun ω => partSpinLabelWeight P φ_C ω *
          (rhoStarConst .d2 * V + 2 * η * (K.origins.card : ℝ)))
          (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := fun P =>
      (integral_partSpinLabelWeight P φ_C).1.mul_const _
    have hi_tr : ∀ P : PartDraw .d2 L p l,
        Integrable (fun ω => partSpinLabelWeight P φ_C ω * (partRawPair P φ_C ω).localTrace Finset.univ)
          (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := fun P => by
      refine integrable_part_weighted_bounded P φ_C
        (by
          unfold Pair.localTrace
          exact Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun i _ =>
            Complex.measurable_re.comp (by
              simpa [partRawPair_Γ] using measurable_partRawDensityMatrix P φ_C (x, i) (x, i)))
        (M := (torusSites .d2 L : ℝ)) fun ω => ?_
      rw [abs_of_nonneg (Pair.localTrace_nonneg _ _)]
      simpa [Finset.card_univ, card_site, torusSites] using localTrace_le_card_2d (partRawPair P φ_C ω) Finset.univ
    have hi_bad : ∀ P : PartDraw .d2 L p l,
        Integrable (fun ω => partSpinLabelWeight P φ_C ω *
          Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P φ_C ω) Finset.univ)
          (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := fun P => by
      refine integrable_part_by_region τ P Finset.univ
        (fun Ω₀ ω => partSpinLabelWeight P φ_C ω *
          Outside.untruncBadCharge K (2 * η) Ω₀ (partRawPair P φ_C ω) Finset.univ) fun Ω₀ => ?_
      refine integrable_part_weighted_bounded P φ_C
        (measurable_part_badCharge_and_empty K η P Ω₀ Finset.univ φ_C).1
        (M := (K.origins.card : ℝ) * (1 + (torusSites .d2 L : ℝ))) fun ω => ?_
      classical
      rw [abs_of_nonneg (Finset.sum_nonneg fun z _ => by
        split_ifs
        · exact add_nonneg zero_le_one (Pair.localTrace_nonneg _ _)
        · exact le_rfl)]
      unfold Outside.untruncBadCharge
      have hle : ∑ z ∈ K.inside (Finset.univ : Region .d2 L),
          (if Outside.untruncBad R (2 * η) Ω₀ (partRawPair P φ_C ω) (K.large z)
           then 1 + (partRawPair P φ_C ω).localTrace (K.large z) else 0) ≤
          ∑ _z ∈ K.origins, (1 + (torusSites .d2 L : ℝ)) := by
        refine (Finset.sum_le_sum fun z _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun _ _ _ => by positivity)
        split_ifs
        · have h1 := localTrace_le_card_2d (partRawPair P φ_C ω) (K.large z)
          have h2 : (K.large z).card ≤ torusSites .d2 L := by
            simpa [Finset.card_univ, card_site, torusSites] using Finset.card_le_card (Finset.subset_univ (K.large z))
          linarith [h1.trans (Nat.cast_le.mpr h2)]
        · positivity
      have hconst : ∑ _z ∈ K.origins, (1 + (torusSites .d2 L : ℝ)) =
          (K.origins.card : ℝ) * (1 + (torusSites .d2 L : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      linarith only [hle, hconst]
    have hm := partSingleMean2D_mono ψ
      (fun P ω => rhoStarConst .d2 * Outside.untruncEmptyVolume K (2 * η)
        (partNoReadRegion τ P Finset.univ ω) (partRawPair P φ_C ω) Finset.univ)
      (fun P ω => (rhoStarConst .d2 * V + 2 * η * (K.origins.card : ℝ) -
        (partRawPair P φ_C ω).localTrace Finset.univ) +
        Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
          (partRawPair P φ_C ω) Finset.univ)
      hi_emp
      (fun P => (((hi_const P).sub (hi_tr P)).add (hi_bad P)).congr
        (Filter.Eventually.of_forall fun ω => by dsimp only [Pi.add_apply, Pi.sub_apply]; ring))
      (fun P ω => by linarith only [hpt P ω])
    have hconst_m : partSingleMean2D p l ψ (fun _ _ => rhoStarConst .d2 * V + 2 * η * (K.origins.card : ℝ)) =
        rhoStarConst .d2 * V + 2 * η * (K.origins.card : ℝ) :=
      partSingleMean2D_const hψ_unit (rhoStarConst .d2 * V + 2 * η * (K.origins.card : ℝ))
    rw [partSingleMean2D_scale ψ (rhoStarConst .d2),
        partSingleMean2D_add ψ _ _
          (fun P => ((hi_const P).sub (hi_tr P)).congr
            (Filter.Eventually.of_forall fun ω => by dsimp only [Pi.sub_apply]; ring))
          hi_bad,
        partSingleMean2D_sub ψ _ _ hi_const hi_tr,
        hconst_m,
        partSingleMean2D_rawPair_localTrace Finset.univ ψ,
        hψ_occ] at hm
    linarith only [hm, hh_lb]
  -- Average over `a : Sites .d2 L` via `nuEmpty2D_mul_vol_eq` and `nuBad2D_mul_vol_eq`
  have havg := (Outside.unifSiteLaw .d2 L).mean_le fun a _ => hper_a a
  have hmean_lhs : (Outside.unifSiteLaw .d2 L).mean (fun a =>
      rhoStarConst .d2 * partSingleMean2D p l (translateWave a Φ) (fun P ω =>
        Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
          (partRawPair P (waveToComplex (translateWave a Φ)) ω) Finset.univ)) =
      rhoStarConst .d2 * (nuEmpty2D p l q K τ η Φ * V) := by
    rw [Law.mean_scale, nuEmpty2D_mul_vol_eq hR hq hp h2l hL K hkq hk0 τ η Φ]
  have hmean_rhs : (Outside.unifSiteLaw .d2 L).mean (fun a =>
      8 * b * rhoStarConst .d2 * V + 1 + 2 * η * (K.origins.card : ℝ) +
      partSingleMean2D p l (translateWave a Φ) (fun P ω =>
        Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
          (partRawPair P (waveToComplex (translateWave a Φ)) ω) Finset.univ)) =
      8 * b * rhoStarConst .d2 * V + 1 + 2 * η * (K.origins.card : ℝ) +
      nuBad2D p l q K τ η Φ * V := by
    unfold Law.mean
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    simp only [(Outside.unifSiteLaw .d2 L).total, one_mul]
    change (8 * b * rhoStarConst .d2 * V + 1 + 2 * η * (K.origins.card : ℝ)) +
        (Outside.unifSiteLaw .d2 L).mean _ =
      (8 * b * rhoStarConst .d2 * V + 1 + 2 * η * (K.origins.card : ℝ)) +
        nuBad2D p l q K τ η Φ * vol .d2 R (Finset.univ : Region .d2 L)
    rw [← nuBad2D_mul_vol_eq hR hq hp h2l hL K hkq hk0 τ η Φ]
  rw [hmean_lhs, hmean_rhs] at havg
  have hcard_V : (K.origins.card : ℝ) ≤ 64 * V := by
    have h1 := cells_origins_card_le_vol hR hw0 K
    have hw2 : 1 ≤ w ^ 2 := by nlinarith
    have h64 : 64 / w ^ 2 ≤ 64 := div_le_self (by norm_num) hw2
    exact h1.trans (mul_le_mul_of_nonneg_right h64 hV_pos.le)
  have hη_term : 2 * η * (K.origins.card : ℝ) ≤ 2 * b * (rhoStarConst .d2 * V) := by
    have h1 : 2 * η * (K.origins.card : ℝ) ≤ 128 * η * V := by
      have := mul_le_mul_of_nonneg_left hcard_V (by positivity : 0 ≤ 2 * η)
      linarith
    have h2 : 128 * η ≤ 2 * b * rhoStarConst .d2 := (div_le_iff₀ hρ_pos).mp hη_small
    have h3 := mul_le_mul_of_nonneg_right h2 hV_pos.le
    linarith
  have hbad_term : nuBad2D p l q K τ η Φ * V ≤ 2 * b * (rhoStarConst .d2 * V) := by
    have h1 : nuBad2D p l q K τ η Φ ≤ 2 * b * rhoStarConst .d2 := (div_le_iff₀ hρ_pos).mp hbad_small
    have h2 := mul_le_mul_of_nonneg_right h1 hV_pos.le
    linarith
  have hone_term : (1 : ℝ) ≤ 4 * b * (rhoStarConst .d2 * V) := by
    have h1 := (div_le_iff₀ (mul_pos hρ_pos hV_pos)).mp hV_big
    linarith
  have htot : nuEmpty2D p l q K τ η Φ * (rhoStarConst .d2 * V) ≤
      (16 * b) * (rhoStarConst .d2 * V) := by
    linarith only [havg, hη_term, hbad_term, hone_term]
  exact le_of_mul_le_mul_right htot (mul_pos hρ_pos hV_pos)

end GlobalNuBounds

/-! ### Part 4: Exact collar-boundary `Z = nonVoidZone` vs `Finset.univ` agreement on `QO` -/

section BoundaryZoneAgreement

variable {L : ℕ} [NeZero L]

private lemma torusMaxDist_large_le {R w : ℝ} (_hR : 0 < R) (_hw : 0 < w)
    (K : Cells .d2 L R w) {z x : Sites .d2 L} (hx : x ∈ K.large z) :
    (torusMaxDist x z : ℝ) ≤ 21 * w * R := by
  classical
  have hx' := (Finset.mem_filter.mp hx).2
  have h1 : ∀ j : Fin 2, (((min (x j - z j).val (L - (x j - z j).val)) : ℕ) : ℝ) ≤ 21 * w * R := by
    intro j
    obtain ⟨m, hm_eq, hlo, hhi⟩ := hx' j
    have hkk : (K.k : ℝ) ≤ w * R / 4 := K.size.2
    have hk1 : (1 : ℝ) ≤ K.k := Nat.one_le_cast.mpr K.pos
    have hm_abs : (|m| : ℝ) ≤ 21 * w * R := by
      rw [abs_le]
      constructor <;> linarith
    have htd : min (x j - z j).val (L - (x j - z j).val) ≤ m.natAbs := by
      have hdiff : x j - z j = (m : ZMod L) := hm_eq.symm
      rcases Int.natAbs_eq m with hpos_m | hneg_m
      · have hcast : x j - z j = ((m.natAbs : ℕ) : ZMod L) := by
          rw [hdiff, ← Int.cast_natCast, ← hpos_m]
        calc min (x j - z j).val (L - (x j - z j).val)
            ≤ (x j - z j).val := Nat.min_le_left _ _
          _ = ((m.natAbs : ℕ) : ZMod L).val := by rw [hcast]
          _ = m.natAbs % L := ZMod.val_natCast L m.natAbs
          _ ≤ m.natAbs := Nat.mod_le _ _
      · by_cases h0 : x j - z j = 0
        · simp [h0]
        · have hneg_val : L - (x j - z j).val = (z j - x j).val := by
            have h1 : (-(x j - z j)).val = L - (x j - z j).val := by
              rw [ZMod.neg_val, ite_eq_right h0]
            have h2 : -(x j - z j) = z j - x j := by ring
            rw [← h2, h1]
          have hcast : z j - x j = ((m.natAbs : ℕ) : ZMod L) := by
            have hneg : -(x j - z j) = z j - x j := by ring
            rw [← hneg, hdiff, ← Int.cast_neg, ← Int.cast_natCast]
            congr 1; omega
          calc min (x j - z j).val (L - (x j - z j).val)
              ≤ L - (x j - z j).val := Nat.min_le_right _ _
            _ = (z j - x j).val := hneg_val
            _ = ((m.natAbs : ℕ) : ZMod L).val := by rw [hcast]
            _ = m.natAbs % L := ZMod.val_natCast L m.natAbs
            _ ≤ m.natAbs := Nat.mod_le _ _
    have hm_nat : (m.natAbs : ℝ) ≤ 21 * w * R := by
      have habs : ((m.natAbs : ℕ) : ℝ) = (|m| : ℝ) := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      linarith only [habs, hm_abs]
    exact (Nat.cast_le.mpr htd).trans hm_nat
  have hsup : torusMaxDist x z = Finset.univ.sup (fun j : Fin 2 =>
      min (x j - z j).val (L - (x j - z j).val)) := rfl
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun j : Fin 2 => min (x j - z j).val (L - (x j - z j).val))
  rw [hsup, hj]
  exact h1 j

private lemma mem_enlarged_of_mem_cube_dist_lt {q : ℕ} (hq : 0 < q) (hL : q ∣ L) (hqL : q ≤ L)
    {c z x : Sites .d2 L} (hc : c ∈ corners .d2 L q) (hz : z ∈ cube q c)
    (hdist : torusMaxDist x z ≤ q) :
    x ∈ enlarged .d2 L q c := by
  have hcoord : ∀ j : Fin 2, ∃ u : ℤ, |u| ≤ (q : ℤ) ∧ x j = z j + (u : ZMod L) := by
    intro j
    have htd : min (x j - z j).val (L - (x j - z j).val) ≤ q :=
      (Finset.le_sup (f := fun i => min (x i - z i).val (L - (x i - z i).val)) (Finset.mem_univ j)).trans hdist
    by_cases hle : (x j - z j).val ≤ L - (x j - z j).val
    · have hv : (x j - z j).val ≤ q := by omega
      refine ⟨((x j - z j).val : ℤ), by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hv, ?_⟩
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]; ring
    · have h0 : x j - z j ≠ 0 := by
        intro h; rw [h, ZMod.val_zero] at hle; omega
      have hneg_val : L - (x j - z j).val = (z j - x j).val := by
        have h1 : (-(x j - z j)).val = L - (x j - z j).val := by
          rw [ZMod.neg_val, ite_eq_right h0]
        have h2 : -(x j - z j) = z j - x j := by ring
        rw [← h2, h1]
      have hv : (z j - x j).val ≤ q := by omega
      refine ⟨-((z j - x j).val : ℤ), by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hv, ?_⟩
      simp only [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]; ring
  choose u hu hxu using hcoord
  exact Outside.mem_enlarged_of_offset hc hq hL hqL hz u hu (funext hxu)

/-- For any surface cube `Q ∈ QO = surfaceCubes .d2 q O_r`, any small cell `z ∈ K.inside (enlarged Q)`,
and any site `x ∈ K.large z`, the `[J] §8.1` partition cell `partCell P (partCellOf P x)` lies
entirely inside `Outside.nonVoidZone .d2 L q u`. -/
lemma partCell_subset_nonVoidZone_of_mem_large_QO {q M r p l : ℕ} [NeZero p]
    (D : Grid .d2 L q) {R w J b : ℝ} (K : Cells .d2 L R w)
    (hp : CellParams L p l) (h2l : 2 * l ≤ q)
    (hR : 0 < R) (hw : 0 < w) (h1000 : 1000 * w * R ≤ (q : ℝ))
    (hr : 10 ≤ r) (hrM : r + 10 ≤ M)
    {u : Sites .d2 L → Kind} {g : Wave .d2 L} (hg : D.allowed J b M u g)
    {Q : Sites .d2 L} (hQ : Q ∈ surfaceCubes .d2 q (Absorb.outerRegion .d2 L q u r))
    {z : Sites .d2 L} (hz : z ∈ K.inside (enlarged .d2 L q Q))
    {x : Sites .d2 L} (hx : x ∈ K.large z)
    (P : PartDraw .d2 L p l) :
    partCell P (partCellOf P x) ⊆ Outside.nonVoidZone .d2 L q u := by
  have hqL : q ≤ L := Nat.le_of_dvd (NeZero.pos L) D.divides
  -- 1. `z ∈ K.box z ⊆ enlarged Q`, so `∃ c₁ ∈ corners, torusMaxDist c₁ Q ≤ q ∧ z ∈ cube q c₁`
  have hz_box : z ∈ K.box z := by
    simp only [Cells.box, cube, Finset.mem_filter, Finset.mem_univ, true_and, sub_self,
      ZMod.val_zero]
    intro _; exact K.pos
  have hz_enl : z ∈ enlarged .d2 L q Q := (Finset.mem_filter.mp hz).2 hz_box
  rcases Finset.mem_biUnion.mp hz_enl with ⟨c₁, hc₁_f, hz_c₁⟩
  obtain ⟨hc₁_cor, hc₁_d⟩ := Finset.mem_filter.mp hc₁_f
  -- 2. `torusMaxDist x z ≤ 21 * w * R ≤ q`, so `x ∈ enlarged c₁`
  have hxz : torusMaxDist x z ≤ q := by
    have h1 := torusMaxDist_large_le hR hw K hx
    have h2 : (torusMaxDist x z : ℝ) ≤ (q : ℝ) := h1.trans (by linarith)
    exact_mod_cast h2
  have hx_enl : x ∈ enlarged .d2 L q c₁ :=
    mem_enlarged_of_mem_cube_dist_lt D.positive D.divides hqL hc₁_cor hz_c₁ hxz
  -- 3. Hence `∃ c₂ ∈ corners, torusMaxDist c₂ c₁ ≤ q ∧ x ∈ cube q c₂`, so `c₂ = siteCorner q x`
  rcases Finset.mem_biUnion.mp hx_enl with ⟨c₂, hc₂_f, hx_c₂⟩
  obtain ⟨hc₂_cor, hc₂_d⟩ := Finset.mem_filter.mp hc₂_f
  -- 4. `torusMaxDist c₂ Q ≤ 2 * q`, so `c₂ ∈ neighborhood .d2 q 2 Q`, hence `u c₂ = .full ≠ .void`
  have hc₂_Q : torusMaxDist c₂ Q ≤ 2 * q := by
    have htri := Whitney.torusMaxDist_triangle c₂ c₁ Q
    omega
  have hQ_cor : Q ∈ corners .d2 L q := (Finset.mem_filter.mp hQ).1
  have hc₂_nb : c₂ ∈ neighborhood .d2 q 2 Q := by
    rw [Absorb.mem_neighborhood_iff D.positive D.divides hQ_cor hc₂_cor]
    exact hc₂_Q
  have hQ_B : Q ∈ Absorb.collarBoundary .d2 q (Absorb.outerRegion .d2 L q u r) :=
    Absorb.surfaceCubes_subset_collarBoundary _ hQ
  have hfull : u c₂ = Kind.full := Absorb.full_near_collarBoundary D hr hrM hg hQ_B hc₂_nb
  have hc₂_nv : c₂ ∈ Outside.nonVoidCubes .d2 L q u :=
    Finset.mem_filter.mpr ⟨hc₂_cor, by rw [hfull]; decide⟩
  -- 5. By `partCell_subset_enlarged_of_mem_cube`, `partCell P (partCellOf P x) ⊆ enlarged c₂ ⊆ nonVoidZone`
  intro y hy
  exact Finset.mem_biUnion.mpr ⟨c₂, hc₂_nv,
    partCell_subset_enlarged_of_mem_cube hp D.positive D.divides h2l hqL P hc₂_cor hx_c₂ hy⟩

/-- Agreement of `vEmptyNoRead2D` between `Z = nonVoidZone .d2 L q u` and `Finset.univ` on `QO`. -/
lemma vEmptyNoRead2D_eq_univ_on_QO {q M r p l : ℕ} [NeZero p]
    (D : Grid .d2 L q) {R w J b τ η : ℝ} (K : Cells .d2 L R w)
    (hp : CellParams L p l) (h2l : 2 * l ≤ q)
    (hR : 0 < R) (hw : 0 < w) (h1000 : 1000 * w * R ≤ (q : ℝ))
    (hr : 10 ≤ r) (hrM : r + 10 ≤ M)
    {u : Sites .d2 L → Kind} {g : Wave .d2 L} (hg : D.allowed J b M u g)
    {Q : Sites .d2 L} (hQ : Q ∈ surfaceCubes .d2 q (Absorb.outerRegion .d2 L q u r)) :
    vEmptyNoRead2D p l q K τ η (Outside.nonVoidZone .d2 L q u) g Q =
      vEmptyNoRead2D p l q K τ η Finset.univ g Q := by
  have h2lL : 2 * l ≤ L := h2l.trans (Nat.le_of_dvd (NeZero.pos L) D.divides)
  unfold vEmptyNoRead2D partSingleMean2D Law.mean
  refine Finset.sum_congr rfl fun P _ => congrArg _ <|
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => congrArg _ ?_)
  unfold Outside.untruncEmptyVolume
  refine Finset.sum_congr rfl fun z hz => ?_
  have hiff : Outside.untruncEmpty R (2 * η) (partNoReadRegion τ P (Outside.nonVoidZone .d2 L q u) ω)
        (partRawPair P (waveToComplex g) ω) (K.large z) ↔
      Outside.untruncEmpty R (2 * η) (partNoReadRegion τ P Finset.univ ω)
        (partRawPair P (waveToComplex g) ω) (K.large z) := by
    have hinter : K.large z ∩ partNoReadRegion τ P (Outside.nonVoidZone .d2 L q u) ω =
        K.large z ∩ partNoReadRegion τ P Finset.univ ω := by
      ext x
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨hx, h⟩
        have h1 := (mem_partNoReadRegion_iff hp h2lL).mp h
        exact ⟨hx, (mem_partNoReadRegion_iff hp h2lL).mpr ⟨Finset.subset_univ _, h1.2⟩⟩
      · rintro ⟨hx, h⟩
        have h1 := (mem_partNoReadRegion_iff hp h2lL).mp h
        exact ⟨hx, (mem_partNoReadRegion_iff hp h2lL).mpr
          ⟨partCell_subset_nonVoidZone_of_mem_large_QO D K hp h2l hR hw h1000 hr hrM hg hQ hz hx P,
           h1.2⟩⟩
    unfold Outside.untruncEmpty
    rw [hinter]
  by_cases h : Outside.untruncEmpty R (2 * η) (partNoReadRegion τ P (Outside.nonVoidZone .d2 L q u) ω)
      (partRawPair P (waveToComplex g) ω) (K.large z)
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

/-- Agreement of `betaNoRead2D` between `Z = nonVoidZone .d2 L q u` and `Finset.univ` on `QO`. -/
lemma betaNoRead2D_eq_univ_on_QO {q M r p l : ℕ} [NeZero p]
    (D : Grid .d2 L q) {R w J b τ η : ℝ} (K : Cells .d2 L R w)
    (hp : CellParams L p l) (h2l : 2 * l ≤ q)
    (hR : 0 < R) (hw : 0 < w) (h1000 : 1000 * w * R ≤ (q : ℝ))
    (hr : 10 ≤ r) (hrM : r + 10 ≤ M)
    {u : Sites .d2 L → Kind} {g : Wave .d2 L} (hg : D.allowed J b M u g)
    {Q : Sites .d2 L} (hQ : Q ∈ surfaceCubes .d2 q (Absorb.outerRegion .d2 L q u r)) :
    betaNoRead2D p l q K τ η (Outside.nonVoidZone .d2 L q u) g Q =
      betaNoRead2D p l q K τ η Finset.univ g Q := by
  have h2lL : 2 * l ≤ L := h2l.trans (Nat.le_of_dvd (NeZero.pos L) D.divides)
  unfold betaNoRead2D partSingleMean2D Law.mean
  refine Finset.sum_congr rfl fun P _ => congrArg _ <|
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => congrArg _ ?_)
  unfold Outside.untruncBadCharge
  refine Finset.sum_congr rfl fun z hz => ?_
  have hiff : Outside.untruncBad R (2 * η) (partNoReadRegion τ P (Outside.nonVoidZone .d2 L q u) ω)
        (partRawPair P (waveToComplex g) ω) (K.large z) ↔
      Outside.untruncBad R (2 * η) (partNoReadRegion τ P Finset.univ ω)
        (partRawPair P (waveToComplex g) ω) (K.large z) := by
    have hmem_iff : ∀ x ∈ K.large z,
        x ∈ partNoReadRegion τ P (Outside.nonVoidZone .d2 L q u) ω ↔
          x ∈ partNoReadRegion τ P Finset.univ ω := fun x hx => by
      constructor
      · intro h
        have h1 := (mem_partNoReadRegion_iff hp h2lL).mp h
        exact (mem_partNoReadRegion_iff hp h2lL).mpr ⟨Finset.subset_univ _, h1.2⟩
      · intro h
        have h1 := (mem_partNoReadRegion_iff hp h2lL).mp h
        exact (mem_partNoReadRegion_iff hp h2lL).mpr
          ⟨partCell_subset_nonVoidZone_of_mem_large_QO D K hp h2l hR hw h1000 hr hrM hg hQ hz hx P,
           h1.2⟩
    have hinter : K.large z ∩ partNoReadRegion τ P (Outside.nonVoidZone .d2 L q u) ω =
        K.large z ∩ partNoReadRegion τ P Finset.univ ω := by
      ext x; simp only [Finset.mem_inter]
      exact ⟨fun ⟨hx, h⟩ => ⟨hx, (hmem_iff x hx).mp h⟩, fun ⟨hx, h⟩ => ⟨hx, (hmem_iff x hx).mpr h⟩⟩
    have hsdiff : K.large z \ partNoReadRegion τ P (Outside.nonVoidZone .d2 L q u) ω =
        K.large z \ partNoReadRegion τ P Finset.univ ω := by
      ext x; simp only [Finset.mem_sdiff]
      exact ⟨fun ⟨hx, h⟩ => ⟨hx, mt (hmem_iff x hx).mpr h⟩, fun ⟨hx, h⟩ => ⟨hx, mt (hmem_iff x hx).mp h⟩⟩
    unfold Outside.untruncBad Outside.untruncFull Outside.untruncEmpty
    rw [hsdiff, hinter]
  by_cases h : Outside.untruncBad R (2 * η) (partNoReadRegion τ P (Outside.nonVoidZone .d2 L q u) ω)
      (partRawPair P (waveToComplex g) ω) (K.large z)
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

end BoundaryZoneAgreement

/-! ### Part 5: Limits of the rescaled slope and pressure -/

section GluingOfCubeBudgets

/-- Any supporting slope `m` at `cutoff .d2 J (8 * b)` satisfies `|R² * m - kappaConst .d2| ≤ ε`
for all sufficiently large `R = polaronR .d2 (4 / J)`. -/
lemma rescaled_slope_near_kappa {b ε : ℝ} (hb : 0 < b) (hb8 : b < 1 / 8) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ {J m : ℝ}, 0 < J → R = polaronR .d2 (4 / J) →
      Supports (energy .d2 J) (cutoff .d2 J (8 * b)) m →
      |R ^ 2 * m - kappaConst .d2| ≤ ε := by
  have hν0 : 0 < 8 * b := by linarith
  have hν1 : 8 * b < 1 := by linarith
  let ζ : ℝ := min ε (ε * (8 * b))
  have hζ : 0 < ζ := lt_min hε (mul_pos hε hν0)
  have hev : ∀ᶠ J : ℝ in 𝓝[>] 0, VolumeBounds .d2 J ζ ∧ J < 1 := by
    filter_upwards [volume_bounds .d2 hζ,
      eventually_mem_nhdsWithin.mono fun J hJ => (thermodynamic .d2 hJ).1,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with J hvb hth hJ1
    exact ⟨hvb hth, hJ1⟩
  obtain ⟨τ, hτ, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev
  let τ₁ : ℝ := min τ 1
  have hτ₁_pos : 0 < τ₁ := lt_min hτ zero_lt_one
  have hτc_pos : 0 < τ₁ ^ costExp .d2 := Real.rpow_pos_of_pos hτ₁_pos _
  let R₀ : ℝ := max 1 (Real.sqrt ((τ₁ ^ costExp .d2)⁻¹))
  filter_upwards [eventually_ge_atTop R₀] with R hR
  intro J m hJ hRJ hm
  have hR_sqrt : Real.sqrt ((τ₁ ^ costExp .d2)⁻¹) ≤ polaronR .d2 (4 / J) := by
    rw [← hRJ]; exact (le_max_right _ _).trans hR
  have hsq : (τ₁ ^ costExp .d2)⁻¹ ≤ (J ^ costExp .d2)⁻¹ := by
    calc (τ₁ ^ costExp .d2)⁻¹
        = (Real.sqrt ((τ₁ ^ costExp .d2)⁻¹)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ polaronR .d2 (4 / J) ^ 2 := pow_le_pow_left₀ (by positivity) hR_sqrt 2
      _ = (J ^ costExp .d2)⁻¹ := WeakExchange.length_sq .d2 hJ
  have hJc_pos : 0 < J ^ costExp .d2 := Real.rpow_pos_of_pos hJ _
  have hpow_le : J ^ costExp .d2 ≤ τ₁ ^ costExp .d2 := (inv_le_inv₀ hτc_pos hJc_pos).mp hsq
  have hJ_le_τ₁ : J ≤ τ₁ := by
    by_contra hgt
    exact not_lt_of_ge hpow_le (Real.rpow_lt_rpow hτ₁_pos.le (lt_of_not_ge hgt) (cost_pos .d2))
  obtain ⟨hvb, hJ1⟩ := hsub ⟨hJ, hJ_le_τ₁.trans (min_le_left _ _)⟩
  have hcut : rhoStarConst .d2 * J ^ densExp .d2 ≤ 1 := by
    have h1 : J ^ densExp .d2 ≤ 1 := Real.rpow_le_one hJ.le hJ1.le (dens_pos .d2).le
    have h2 : rhoStarConst .d2 ≤ 1 := (Sec1.rhoStar_lt_one .d2).le
    nlinarith [Sec1.rhoStarConst_pos .d2]
  have hsb := WeakExchange.support_bounds hJ hν0 hν1 hζ hcut hvb hm
  have hRm : R ^ 2 * m = (J ^ costExp .d2)⁻¹ * m := by
    rw [hRJ, WeakExchange.length_sq .d2 hJ]
  rw [hRm, abs_le]
  have hζ1 : ζ ≤ ε := min_le_left _ _
  have hζ2 : ζ / (8 * b) ≤ ε := (div_le_iff₀ hν0).mpr (min_le_right _ _)
  constructor <;> linarith [hsb.1, hsb.2, hζ1, hζ2]

/-- The rescaled site pressure `R² * R² * pressure (energy .d2 J) (cutoff .d2 J (8 * b)) m` tends
to `0` as `R = polaronR .d2 (4 / J) → ∞`, and `cutoff .d2 J (8 * b) ≤ 1` eventually. -/
lemma pressure_rescaled_small {b ε : ℝ} (hb : 0 < b) (hb8 : b < 1 / 8) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ {J m : ℝ}, 0 < J → R = polaronR .d2 (4 / J) →
      Supports (energy .d2 J) (cutoff .d2 J (8 * b)) m →
      cutoff .d2 J (8 * b) ≤ 1 ∧
      R ^ 2 * R ^ Dim.d2.toNat * pressure (energy .d2 J) (cutoff .d2 J (8 * b)) m < ε := by
  have hν0 : 0 < 8 * b := by linarith
  have hν1 : 8 * b < 1 := by linarith
  have hth : ∀ᶠ J : ℝ in 𝓝[>] 0, HasEnergyLimit .d2 J :=
    eventually_mem_nhdsWithin.mono fun J hJ => (thermodynamic .d2 hJ).1
  have hev : ∀ᶠ J : ℝ in 𝓝[>] 0,
      (∀ m, Supports (energy .d2 J) (cutoff .d2 J (8 * b)) m →
        0 ≤ pressure (energy .d2 J) (cutoff .d2 J (8 * b)) m / J ∧
        pressure (energy .d2 J) (cutoff .d2 J (8 * b)) m / J < ε) ∧ J < 1 := by
    filter_upwards [WeakExchange.pressure_small .d2 hν0 hν1 hth ε hε,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with J hp hJ1
    exact ⟨hp, hJ1⟩
  obtain ⟨τ, hτ, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev
  let τ₁ : ℝ := min τ 1
  have hτ₁_pos : 0 < τ₁ := lt_min hτ zero_lt_one
  have hτc_pos : 0 < τ₁ ^ costExp .d2 := Real.rpow_pos_of_pos hτ₁_pos _
  let R₀ : ℝ := max 1 (Real.sqrt ((τ₁ ^ costExp .d2)⁻¹))
  filter_upwards [eventually_ge_atTop R₀] with R hR
  intro J m hJ hRJ hm
  have hR_sqrt : Real.sqrt ((τ₁ ^ costExp .d2)⁻¹) ≤ polaronR .d2 (4 / J) := by
    rw [← hRJ]; exact (le_max_right _ _).trans hR
  have hsq : (τ₁ ^ costExp .d2)⁻¹ ≤ (J ^ costExp .d2)⁻¹ := by
    calc (τ₁ ^ costExp .d2)⁻¹
        = (Real.sqrt ((τ₁ ^ costExp .d2)⁻¹)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ polaronR .d2 (4 / J) ^ 2 := pow_le_pow_left₀ (by positivity) hR_sqrt 2
      _ = (J ^ costExp .d2)⁻¹ := WeakExchange.length_sq .d2 hJ
  have hJc_pos : 0 < J ^ costExp .d2 := Real.rpow_pos_of_pos hJ _
  have hpow_le : J ^ costExp .d2 ≤ τ₁ ^ costExp .d2 := (inv_le_inv₀ hτc_pos hJc_pos).mp hsq
  have hJ_le_τ₁ : J ≤ τ₁ := by
    by_contra hgt
    exact not_lt_of_ge hpow_le (Real.rpow_lt_rpow hτ₁_pos.le (lt_of_not_ge hgt) (cost_pos .d2))
  obtain ⟨hp, hJ1⟩ := hsub ⟨hJ, hJ_le_τ₁.trans (min_le_left _ _)⟩
  have hcut : cutoff .d2 J (8 * b) ≤ 1 := by
    have h1 : J ^ densExp .d2 ≤ 1 := Real.rpow_le_one hJ.le hJ1.le (dens_pos .d2).le
    have h2 : rhoStarConst .d2 ≤ 1 := (Sec1.rhoStar_lt_one .d2).le
    unfold cutoff
    have hde : Dim.d2.toReal / (Dim.d2.toReal + 2) = densExp .d2 := rfl
    rw [hde]
    have h3 : rhoStarConst .d2 * J ^ densExp .d2 ≤ 1 := by nlinarith [Sec1.rhoStarConst_pos .d2]
    nlinarith [show (0 : ℝ) ≤ 1 - 8 * b by linarith, show (0 : ℝ) ≤ rhoStarConst .d2 * J ^ densExp .d2 by
      have := Sec1.rhoStarConst_pos .d2; positivity]
  have hR4_eq : R ^ 2 * R ^ Dim.d2.toNat * pressure (energy .d2 J) (cutoff .d2 J (8 * b)) m =
      pressure (energy .d2 J) (cutoff .d2 J (8 * b)) m / J := by
    have hprod := Absorb.polaronR_sq_mul_exchange .d2 hJ
    rw [← hRJ] at hprod
    have hR0 : 0 < R := by rw [hRJ]; exact polaronR_pos .d2 (by positivity)
    have hJinv : R ^ 2 * R ^ Dim.d2.toNat = J⁻¹ := by
      have hmul := congrArg (· * R ^ Dim.d2.toNat) hprod
      rw [inv_mul_cancel₀ (pow_ne_zero _ hR0.ne')] at hmul
      field_simp [hJ.ne']
      linarith only [hmul]
    rw [hJinv, div_eq_inv_mul]
  exact ⟨hcut, hR4_eq ▸ (hp m hm).2⟩

private lemma cellSides_rpow_eventually {c₀ w : ℝ} (hc₀ : 0 < c₀) (hw0 : 0 < w) :
    ∀ᶠ R : ℝ in atTop,
      R ^ ((1 : ℝ) / 3 + 1 / 10) ≤ (smallCellSide2D R : ℝ) ∧
      (smallCellSide2D R : ℝ) ≤ R ^ ((1 : ℝ) - 1 / 10) ∧
      R ^ ((1 : ℝ) / 3 + 1 / 10) ≤ (largeCellSide2D R c₀ w : ℝ) ∧
      (largeCellSide2D R c₀ w : ℝ) ≤ R ^ ((1 : ℝ) - 1 / 10) := by
  let R_big := max (max (40 ^ 4 : ℝ) ((w / c₀ + 2) ^ 5)) ((c₀ / w + 1) ^ 10)
  filter_upwards [eventually_ge_atTop R_big] with R hR
  have hR40 : (40 : ℝ) ^ 4 ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hR16 : 16 ≤ R := by norm_num at hR40 ⊢; linarith
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith only [hR16]
  have hl_lo : R ^ ((1 : ℝ) / 3 + 1 / 10) ≤ (smallCellSide2D R : ℝ) := by
    have hpow : R ^ ((9 : ℝ) / 20) ≤ (smallCellSide2D R : ℝ) := by
      unfold smallCellSide2D Exterior.side
      have hrt : Exterior.root R ^ 9 = R ^ ((9 : ℝ) / 20) := by
        unfold Exterior.root
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
        congr 1; norm_num
      rw [← hrt]
      exact Nat.le_ceil _
    exact (Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)).trans hpow
  have hl_hi : (smallCellSide2D R : ℝ) ≤ R ^ ((1 : ℝ) - 1 / 10) := by
    have hrt1 : 1 ≤ Exterior.root R := by
      unfold Exterior.root; exact Real.one_le_rpow hR1 (by norm_num)
    have hcb := Exterior.ceil_bounds hrt1 9
    have h2 : (smallCellSide2D R : ℝ) ≤ 2 * R ^ ((9 : ℝ) / 20) := by
      unfold smallCellSide2D Exterior.side
      have hrt : Exterior.root R ^ 9 = R ^ ((9 : ℝ) / 20) := by
        unfold Exterior.root
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
        congr 1; norm_num
      rw [← hrt]; exact hcb.2
    have h2_le : (2 : ℝ) ≤ R ^ ((9 : ℝ) / 20) := by
      have hpow : (2 : ℝ) ^ 20 ≤ R ^ 9 := by
        have h16 : (16 : ℝ) ^ 9 ≤ R ^ 9 := pow_le_pow_left₀ (by norm_num) hR16 9
        norm_num at h16 ⊢; linarith
      have h20 := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 20)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast, ← Real.rpow_mul hR0.le,
          show ((20 : ℕ) : ℝ) * (1 / 20) = 1 by norm_num, Real.rpow_one,
          show ((9 : ℕ) : ℝ) * (1 / 20) = 9 / 20 by norm_num] at h20
      exact h20
    have hmul : 2 * R ^ ((9 : ℝ) / 20) ≤ R ^ ((9 : ℝ) / 20) * R ^ ((9 : ℝ) / 20) :=
      mul_le_mul_of_nonneg_right h2_le (by positivity)
    rw [← Real.rpow_add hR0] at hmul
    exact h2.trans (hmul.trans (by
      have : (9 : ℝ) / 20 + 9 / 20 = 1 - 1 / 10 := by norm_num
      rw [this]))
  have hsqrt_pos : 0 < Real.sqrt (w * R / c₀) := Real.sqrt_pos.mpr (by positivity)
  have hlo_sq : (R ^ ((1 : ℝ) / 3 + 1 / 10)) ^ 2 ≤ w * R / c₀ := by
    have h1 : (R ^ ((1 : ℝ) / 3 + 1 / 10)) ^ 2 = R ^ ((13 : ℝ) / 15) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]; congr 1; norm_num
    rw [h1]
    have h2 : c₀ / w ≤ R ^ ((2 : ℝ) / 15) := by
      have hb1 : (c₀ / w + 1) ^ 10 ≤ R := (le_max_right _ _).trans hR
      have hb2 : (c₀ / w + 1) ≤ R ^ ((1 : ℝ) / 10) := by
        have := Real.rpow_le_rpow (by positivity) hb1 (by norm_num : (0 : ℝ) ≤ 1 / 10)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            show ((10 : ℕ) : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one] at this
        exact this
      have hb3 : R ^ ((1 : ℝ) / 10) ≤ R ^ ((2 : ℝ) / 15) :=
        Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hR0.le ((13 : ℝ) / 15))
    rw [← Real.rpow_add hR0, show (2 : ℝ) / 15 + 13 / 15 = 1 by norm_num, Real.rpow_one] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ w / c₀ by positivity)
    have hlhs : w / c₀ * (c₀ / w * R ^ ((13 : ℝ) / 15)) = R ^ ((13 : ℝ) / 15) := by
      field_simp [hw0.ne', hc₀.ne']
    have hrhs : w / c₀ * R = w * R / c₀ := by ring
    linarith
  have hl1_lo : R ^ ((1 : ℝ) / 3 + 1 / 10) ≤ (largeCellSide2D R c₀ w : ℝ) := by
    unfold largeCellSide2D
    have hs : R ^ ((1 : ℝ) / 3 + 1 / 10) ≤ Real.sqrt (w * R / c₀) :=
      Real.le_sqrt_of_sq_le hlo_sq
    have hc : Real.sqrt (w * R / c₀) ≤ (⌈Real.sqrt (w * R / c₀)⌉₊ : ℝ) := Nat.le_ceil _
    push_cast
    linarith
  have hl1_hi : (largeCellSide2D R c₀ w : ℝ) ≤ R ^ ((1 : ℝ) - 1 / 10) := by
    unfold largeCellSide2D
    push_cast
    have hc : (⌈Real.sqrt (w * R / c₀)⌉₊ : ℝ) ≤ Real.sqrt (w * R / c₀) + 1 :=
      (Nat.ceil_lt_add_one hsqrt_pos.le).le
    have h1 : (w / c₀ + 2) ^ 5 ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
    have h2 : w / c₀ + 2 ≤ R ^ ((1 : ℝ) / 5) := by
      have := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((5 : ℕ) : ℝ) * (1 / 5) = 1 by norm_num, Real.rpow_one] at this
      exact this
    have h3 : Real.sqrt (w * R / c₀) ≤ R ^ ((3 : ℝ) / 5) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hsq3 : (R ^ ((3 : ℝ) / 5)) ^ 2 = R ^ ((6 : ℝ) / 5) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]; congr 1; norm_num
      rw [hsq3]
      have hmul := mul_le_mul_of_nonneg_right (show w / c₀ ≤ R ^ ((1 : ℝ) / 5) by linarith) hR0.le
      have hprod : R ^ ((1 : ℝ) / 5) * R = R ^ ((6 : ℝ) / 5) := by
        calc R ^ ((1 : ℝ) / 5) * R = R ^ ((1 : ℝ) / 5) * R ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = R ^ ((6 : ℝ) / 5) := by rw [← Real.rpow_add hR0]; congr 1; norm_num
      linarith [hmul, hprod, show w * R / c₀ = w / c₀ * R by ring]
    have h4 : 20 * (Real.sqrt (w * R / c₀) + 1) ≤ 40 * R ^ ((3 : ℝ) / 5) := by
      have h1r : (1 : ℝ) ≤ R ^ ((3 : ℝ) / 5) := Real.one_le_rpow hR1 (by norm_num)
      linarith
    have h5 : (40 : ℝ) ≤ R ^ ((3 : ℝ) / 10) := by
      have h40_10 : (40 : ℝ) ^ 10 ≤ R ^ 3 := by
        have hpow : ((40 : ℝ) ^ 4) ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ (by norm_num) hR40 3
        have h12 : (40 : ℝ) ^ 10 ≤ ((40 : ℝ) ^ 4) ^ 3 := by norm_num
        linarith
      have h10 := Real.rpow_le_rpow (by positivity) h40_10 (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast, ← Real.rpow_mul hR0.le,
          show ((10 : ℕ) : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one,
          show ((3 : ℕ) : ℝ) * (1 / 10) = 3 / 10 by norm_num] at h10
      exact h10
    have h6 : 40 * R ^ ((3 : ℝ) / 5) ≤ R ^ ((9 : ℝ) / 10) := by
      calc 40 * R ^ ((3 : ℝ) / 5) ≤ R ^ ((3 : ℝ) / 10) * R ^ ((3 : ℝ) / 5) :=
            mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = R ^ ((9 : ℝ) / 10) := by rw [← Real.rpow_add hR0]; congr 1; norm_num
    have h910 : (9 : ℝ) / 10 = 1 - 1 / 10 := by norm_num
    rw [← h910]
    linarith
  exact ⟨hl_lo, hl_hi, hl1_lo, hl1_hi⟩


end GluingOfCubeBudgets

end SquareTJ.GlueLaw2D
