-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.OutsideCut
public import WeakExchange.OutsideLabels
public import WeakExchange.OutsideCells
public import WeakExchange.OutsideSurface
public import WeakExchange.RegionExchange
public import WeakExchange.PressureLimit
public import WeakExchange.Torus
public import WeakExchange.Collar
import Mathlib

/-!
# Proposition 4.6 — The reduction on the exterior (Section 4.4)

Assembles the exterior reduction of Section 4.4 in actual physical forms on `(ℤ / Lℤ)^d` and
`(ℤ / Lℤ)^3`:
* **Step 1 (`exterior_exchange_step1`)**: unconditional exterior exchange lower bound for any
  real state `f : Wave d L` and exterior region `E = Iᶜ`, combining `RegionExchange.singlets_le_nsq`
  on `E \ Y_zone`, `RegionExchange.singlets_le_of_subset_latBox_nsq` on high-exchange read cells
  `D ⊆ (E ∩ Y_zone) \ Ω_σ`, `sum_selCellOp_read_err` on low-exchange read cells `D ⊆ Ω_σ ∩ E`,
  `HubbardDoping.Body.wall_fraction` under uniform cell shifts `unifSiteLaw d L`, and
  `thick_plane_slice_card_le` on cells cut by `∂E` or `∂Y_zone`.
* **Step 3 (`SpinLabelOneBodyFixedShift` and `step3_truncPair_qbar_le`)**: isolates the prior
  pre-reading single-wave `[II, Sections 6–9.2]` estimate at a fixed cell shift `v` as
  `SpinLabelOneBodyFixedShift`, and unconditionally proves selective-reading stability on both
  `weightedKinetic` and `weightedWallKinetic`, translation-averaging cancellation of wall hopping,
  spatial truncation from `rawPair` to `truncPair`, and Equation (4.12) for `truncPair`.
* **Proposition 4.6 (`proposition_4_6_finite` and `proposition_4_6`)**: combines Steps 1–4 into
  both the explicit finite-torus inequality (with exact `(12 * L² / R³) ‖f‖²` torus cut term) and
  the `∀ᶠ L : ℕ in atTop` thermodynamic-volume limit inequality.
* **Companion physical modules (`OutsideCut`, `OutsideLabels`, `OutsideCells`, `OutsideSurface`)**:
  re-exported here, providing the grand-canonical exterior cut (Eq. 4.8), polar/IMS kinetic and
  `qbar` cutoffs (Eqs. 4.9–4.11), selective cell-exchange readings and conditional pairs
  `rawPair`/`truncPair` (Section 4.3), local hole-outside-`Ω_σ` transport (Eq. 4.4), cell-type
  bad-charge comparison (Eq. 4.5), empty cells near full cubes pointwise and in the mean
  (Lemma 4.5), trigonometric high-kinetic cutoffs `hotPsi`/`hotPsiTilde` (Section 4.4 / Eq. 6.2),
  and the regular-grid analogue of Equation (4.7) for the auxiliary `snappedSurfaceLaw`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace Outside

open Filter Topology MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.PhaseMeasure
open HubbardCoexistence.Phys.Plaquette
open HubbardFerro HubbardSurface HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

/-! ### Part 1: `labelMean` linearity, Fubini swap, `unifSiteLaw`, and wall-bond averaging -/

section LabelMeanAlgebra

variable {d : Dim} {L l N_read : ℕ} [NeZero L] [NeZero N_read]

lemma labelMean_scale (v_law : Law (Sites d L)) (Y_zone : Region d L) (f : Wave d L)
    (c : ℝ)
    (Φ : Sites d L → (Sites d L → ZMod N_read) → (Sites d L → Label (Sites d L)) → ℝ) :
    labelMean d L l N_read v_law Y_zone f (fun v s ω => c * Φ v s ω) =
      c * labelMean d L l N_read v_law Y_zone f Φ := by
  unfold labelMean
  rw [← v_law.mean_scale]
  congr 1; funext v
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)

lemma labelMean_add (v_law : Law (Sites d L)) (Y_zone : Region d L) (f : Wave d L)
    (Φ₁ Φ₂ : Sites d L → (Sites d L → ZMod N_read) → (Sites d L → Label (Sites d L)) → ℝ)
    (h₁ : ∀ v s, Integrable
      (fun ω => spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω * Φ₁ v s ω)
      (allMeasure (Sites d L) (Sites d L)))
    (h₂ : ∀ v s, Integrable
      (fun ω => spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω * Φ₂ v s ω)
      (allMeasure (Sites d L) (Sites d L))) :
    labelMean d L l N_read v_law Y_zone f (fun v s ω => Φ₁ v s ω + Φ₂ v s ω) =
      labelMean d L l N_read v_law Y_zone f Φ₁ + labelMean d L l N_read v_law Y_zone f Φ₂ := by
  unfold labelMean
  rw [← v_law.mean_add]
  congr 1; funext v
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp_rw [mul_add]
  exact integral_add (h₁ v s) (h₂ v s)

lemma labelMean_sub (v_law : Law (Sites d L)) (Y_zone : Region d L) (f : Wave d L)
    (Φ₁ Φ₂ : Sites d L → (Sites d L → ZMod N_read) → (Sites d L → Label (Sites d L)) → ℝ)
    (h₁ : ∀ v s, Integrable
      (fun ω => spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω * Φ₁ v s ω)
      (allMeasure (Sites d L) (Sites d L)))
    (h₂ : ∀ v s, Integrable
      (fun ω => spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω * Φ₂ v s ω)
      (allMeasure (Sites d L) (Sites d L))) :
    labelMean d L l N_read v_law Y_zone f (fun v s ω => Φ₁ v s ω - Φ₂ v s ω) =
      labelMean d L l N_read v_law Y_zone f Φ₁ - labelMean d L l N_read v_law Y_zone f Φ₂ := by
  have hrew : (fun v s (ω : Sites d L → Label (Sites d L)) => Φ₁ v s ω - Φ₂ v s ω) =
      fun v s ω => Φ₁ v s ω + (-1 : ℝ) * Φ₂ v s ω := by
    funext v s ω; ring
  rw [hrew, labelMean_add v_law Y_zone f Φ₁ _ h₁
    (fun v s => by
      have heq : (fun ω => spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω *
          ((-1 : ℝ) * Φ₂ v s ω)) =
          fun ω => (-1 : ℝ) *
            (spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω * Φ₂ v s ω) := by
        funext ω; ring
      rw [heq]; exact (h₂ v s).const_mul (-1)),
    labelMean_scale]
  ring

lemma labelMean_le (v_law : Law (Sites d L)) (Y_zone : Region d L) (f : Wave d L)
    (Φ₁ Φ₂ : Sites d L → (Sites d L → ZMod N_read) → (Sites d L → Label (Sites d L)) → ℝ)
    (h₁ : ∀ v s, Integrable
      (fun ω => spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω * Φ₁ v s ω)
      (allMeasure (Sites d L) (Sites d L)))
    (h₂ : ∀ v s, Integrable
      (fun ω => spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω * Φ₂ v s ω)
      (allMeasure (Sites d L) (Sites d L)))
    (hle : ∀ v s ω, 0 < v_law.weight v → Φ₁ v s ω ≤ Φ₂ v s ω) :
    labelMean d L l N_read v_law Y_zone f Φ₁ ≤ labelMean d L l N_read v_law Y_zone f Φ₂ := by
  unfold labelMean
  refine v_law.mean_le fun v hv => Finset.sum_le_sum fun s _ => ?_
  exact integral_mono (h₁ v s) (h₂ v s) fun ω =>
    mul_le_mul_of_nonneg_left (hle v s ω hv) (spinLabelWeight_nonneg v _ ω)

/-- Fubini swap `𝔼_π[𝔼_σ[Φ]] = 𝔼_σ[𝔼_π[Φ]]` between a finite surface law `π` and `labelMean`. -/
lemma labelMean_comm_lawMean {ι : Type} [Fintype ι] (π : Law ι)
    (v_law : Law (Sites d L)) (Y_zone : Region d L) (f : Wave d L)
    (Φ : ι → Sites d L → (Sites d L → ZMod N_read) → (Sites d L → Label (Sites d L)) → ℝ)
    (hint : ∀ i v s, Integrable
      (fun ω => spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω * Φ i v s ω)
      (allMeasure (Sites d L) (Sites d L))) :
    π.mean (fun i => labelMean d L l N_read v_law Y_zone f (Φ i)) =
      labelMean d L l N_read v_law Y_zone f (fun v s ω => π.mean (fun i => Φ i v s ω)) := by
  unfold labelMean
  calc
    π.mean (fun i => v_law.mean fun v =>
        ∑ s : Sites d L → ZMod N_read,
          ∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω * Φ i v s ω
            ∂allMeasure (Sites d L) (Sites d L))
      = v_law.mean (fun v => π.mean fun i =>
          ∑ s : Sites d L → ZMod N_read,
            ∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω * Φ i v s ω
              ∂allMeasure (Sites d L) (Sites d L)) := by
        unfold Law.mean
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => by ring
    _ = v_law.mean (fun v =>
          ∑ s : Sites d L → ZMod N_read,
            ∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω *
              π.mean (fun i => Φ i v s ω) ∂allMeasure (Sites d L) (Sites d L)) := by
        congr 1; funext v
        rw [π.mean_sum Finset.univ]
        refine Finset.sum_congr rfl fun s _ => ?_
        unfold Law.mean
        have hpull : ∀ i : ι,
            π.weight i * (∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω *
              Φ i v s ω ∂allMeasure (Sites d L) (Sites d L)) =
            ∫ ω, π.weight i * (spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω *
              Φ i v s ω) ∂allMeasure (Sites d L) (Sites d L) :=
          fun i => (integral_const_mul _ _).symm
        simp_rw [hpull]
        rw [← integral_finsetSum Finset.univ fun i _ => (hint i v s).const_mul (π.weight i)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        dsimp only
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

end LabelMeanAlgebra

section UniformShiftAndWalls

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Uniform probability law on cell shifts `v ∈ Sites d L = (ℤ / Lℤ)^d`. -/
def unifSiteLaw (d : Dim) (L : ℕ) [NeZero L] : Law (Sites d L) where
  weight _ := 1 / (torusSites d L : ℝ)
  nonnegative _ := by positivity
  total := by
    rw [Finset.sum_const, Finset.card_univ, Phys.card_site, nsmul_eq_mul]
    have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
    have hN : (L : ℝ) ^ d.toNat ≠ 0 := pow_ne_zero _ hL.ne'
    unfold torusSites; push_cast; exact mul_one_div_cancel hN

/-- Under `unifSiteLaw d L`, any nearest-neighbor bond `(x, y)` is a cell-wall bond with
probability at most `1 / l` whenever `1 ≤ l` and `2 * l ≤ L`. -/
lemma bondWallProb_le {l : ℕ} (hl : 1 ≤ l) (h2lL : 2 * l ≤ L)
    {x y : Sites d L} (hadj : (torusGraph d.toNat L).Adj x y) :
    (unifSiteLaw d L).mean (fun v => if cellIdx l v x ≠ cellIdx l v y then (1 : ℝ) else 0) ≤
      1 / (l : ℝ) := by
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  have hN_eq : (torusSites d L : ℝ) = (L : ℝ) ^ d.toNat := by unfold torusSites; push_cast; rfl
  have hN : 0 < (torusSites d L : ℝ) := by rw [hN_eq]; positivity
  have hmean_eq :
      (unifSiteLaw d L).mean (fun v => if cellIdx l v x ≠ cellIdx l v y then (1 : ℝ) else 0) =
      (1 / (torusSites d L : ℝ)) *
        ((Finset.univ.filter fun v : Sites d L => cellIdx l v x ≠ cellIdx l v y).card : ℝ) := by
    unfold Law.mean unifSiteLaw
    dsimp only
    rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hmean_eq]
  obtain ⟨_, a, rfl | rfl⟩ := hadj
  · have hwf := wall_fraction (d := d.toNat) (L := L) l hl h2lL x a
    calc
      (1 / (torusSites d L : ℝ)) *
          ((Finset.univ.filter fun v : Sites d L =>
            cellIdx l v x ≠ cellIdx l v (x + Pi.single a 1)).card : ℝ)
        ≤ (1 / (torusSites d L : ℝ)) * ((L : ℝ) ^ d.toNat / (l : ℝ)) :=
          mul_le_mul_of_nonneg_left hwf (by positivity)
      _ = 1 / (l : ℝ) := by rw [hN_eq]; field_simp [hN.ne']
  · have hsym : (Finset.univ.filter fun v : Sites d L =>
        cellIdx l v (y + Pi.single a 1) ≠ cellIdx l v y) =
      Finset.univ.filter fun v : Sites d L =>
        cellIdx l v y ≠ cellIdx l v (y + Pi.single a 1) := by
      ext v; simp [ne_comm]
    rw [hsym]
    have hwf := wall_fraction (d := d.toNat) (L := L) l hl h2lL y a
    calc
      (1 / (torusSites d L : ℝ)) *
          ((Finset.univ.filter fun v : Sites d L =>
            cellIdx l v y ≠ cellIdx l v (y + Pi.single a 1)).card : ℝ)
        ≤ (1 / (torusSites d L : ℝ)) * ((L : ℝ) ^ d.toNat / (l : ℝ)) :=
          mul_le_mul_of_nonneg_left hwf (by positivity)
      _ = 1 / (l : ℝ) := by rw [hN_eq]; field_simp [hN.ne']

/-- Oriented nearest-neighbor wall bonds whose initial site belongs to `Z`. -/
def wallBondsFrom (d : Dim) (L l : ℕ) [NeZero L] (v : Sites d L) (Z : Region d L) :
    Finset (Sites d L × Sites d L) :=
  (Z ×ˢ Finset.univ).filter fun e =>
    (torusGraph d.toNat L).Adj e.1 e.2 ∧ cellIdx l v e.1 ≠ cellIdx l v e.2

lemma mean_wallBondsFrom_card_le {l : ℕ} (hl : 1 ≤ l) (h2lL : 2 * l ≤ L) (Z : Region d L) :
    (unifSiteLaw d L).mean (fun v => ((wallBondsFrom d L l v Z).card : ℝ)) ≤
      (2 * d.toReal / (l : ℝ)) * (Z.card : ℝ) := by
  let E_Z : Finset (Sites d L × Sites d L) :=
    (Z ×ˢ Finset.univ).filter fun e => (torusGraph d.toNat L).Adj e.1 e.2
  have hcard_eq : ∀ v : Sites d L, ((wallBondsFrom d L l v Z).card : ℝ) =
      ∑ e ∈ E_Z, if cellIdx l v e.1 ≠ cellIdx l v e.2 then (1 : ℝ) else 0 := by
    intro v
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext e
    simp only [wallBondsFrom, E_Z, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true]
    tauto
  simp_rw [hcard_eq]
  rw [(unifSiteLaw d L).mean_sum E_Z]
  have hEZ_le : (E_Z.card : ℝ) ≤ 2 * d.toReal * (Z.card : ℝ) := by
    have hnat : E_Z.card ≤ Z.card * (2 * d.toNat) := by
      have heq : E_Z.card = ∑ x ∈ Z,
          (Finset.univ.filter fun y : Sites d L => (torusGraph d.toNat L).Adj x y).card := by
        dsimp only [E_Z]
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.card_filter]
      rw [heq]
      calc
        ∑ x ∈ Z, (Finset.univ.filter fun y => (torusGraph d.toNat L).Adj x y).card
          ≤ ∑ _x ∈ Z, 2 * d.toNat := Finset.sum_le_sum fun x _ => torus_degLe d.toNat L x
        _ = Z.card * (2 * d.toNat) := by rw [Finset.sum_const, smul_eq_mul]
    rw [dim_toReal_eq_nat]
    have hr : (E_Z.card : ℝ) ≤ (Z.card : ℝ) * (2 * (d.toNat : ℝ)) := by exact_mod_cast hnat
    linarith
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  calc
    ∑ e ∈ E_Z, (unifSiteLaw d L).mean
        (fun v => if cellIdx l v e.1 ≠ cellIdx l v e.2 then (1 : ℝ) else 0)
      ≤ ∑ _e ∈ E_Z, (1 / (l : ℝ)) :=
        Finset.sum_le_sum fun e he => bondWallProb_le hl h2lL (Finset.mem_filter.mp he).2
    _ = (E_Z.card : ℝ) * (1 / (l : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * d.toReal * (Z.card : ℝ)) * (1 / (l : ℝ)) :=
        mul_le_mul_of_nonneg_right hEZ_le (by positivity)
    _ = (2 * d.toReal / (l : ℝ)) * (Z.card : ℝ) := by ring

/-- Rescaled cutoff-weighted hopping cost restricted to cell-wall bonds of partition shift `v`. -/
def weightedWallKinetic {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (d : Dim) {L : ℕ} [NeZero L] (l : ℕ) (v : Sites d L) (R : ℝ) (ϕ : Sites d L → ℝ)
    (g : TJConf (Sites d L) → H) : ℝ :=
  R ^ 2 * ∑ e ∈ (bonds d L Finset.univ).filter (fun e => cellIdx l v e.1 ≠ cellIdx l v e.2),
    weightedOrdCost (stdSign _) ϕ e.1 e.2 g

lemma weightedWallKinetic_nonneg {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (l : ℕ) (v : Sites d L) (R : ℝ) (ϕ : Sites d L → ℝ) (g : TJConf (Sites d L) → H) :
    0 ≤ weightedWallKinetic d l v R ϕ g :=
  mul_nonneg (sq_nonneg R) (Finset.sum_nonneg fun _ _ => weightedOrdCost_nonneg ..)

/-- Averaging `weightedWallKinetic` over `v ~ unifSiteLaw d L` gains a factor `1 / l`. -/
theorem mean_weightedWallKinetic_le {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {l : ℕ} (hl : 1 ≤ l) (h2lL : 2 * l ≤ L) (R : ℝ) (ϕ : Sites d L → ℝ)
    (g : TJConf (Sites d L) → H) :
    (unifSiteLaw d L).mean (fun v => weightedWallKinetic d l v R ϕ g) ≤
      (1 / (l : ℝ)) * weightedKinetic d R ϕ g := by
  have hrew : ∀ v : Sites d L, weightedWallKinetic d l v R ϕ g =
      R ^ 2 * ∑ e ∈ bonds d L Finset.univ,
        (if cellIdx l v e.1 ≠ cellIdx l v e.2 then (1 : ℝ) else 0) *
          weightedOrdCost (stdSign _) ϕ e.1 e.2 g := by
    intro v
    unfold weightedWallKinetic
    congr 1
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
  simp_rw [hrew, (unifSiteLaw d L).mean_scale, (unifSiteLaw d L).mean_sum (bonds d L Finset.univ)]
  unfold weightedKinetic
  rw [← mul_assoc, mul_comm (1 / (l : ℝ)) (R ^ 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg R)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  have hadj : (torusGraph d.toNat L).Adj e.1 e.2 := (Finset.mem_filter.mp he).2
  have hm : (unifSiteLaw d L).mean
      (fun v => (if cellIdx l v e.1 ≠ cellIdx l v e.2 then (1 : ℝ) else 0) *
        weightedOrdCost (stdSign _) ϕ e.1 e.2 g) =
      (unifSiteLaw d L).mean
        (fun v => if cellIdx l v e.1 ≠ cellIdx l v e.2 then (1 : ℝ) else 0) *
        weightedOrdCost (stdSign _) ϕ e.1 e.2 g := by
    unfold Law.mean
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hm]
  exact mul_le_mul_of_nonneg_right (bondWallProb_le hl h2lL hadj) (weightedOrdCost_nonneg ..)

private def wallCovDiff {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) (x y : V) : Amp V →L[ℂ] Amp V :=
  (ϕ y : ℂ) • (dia (movable x y) * sw x y) - (ϕ x : ℂ) • dia (moveSign s x y)

private lemma wallOrdCost_eq_amp {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) (x y : V) (φ : Amp V) :
    weightedOrdCost s ϕ x y (fun η => φ η) =
      ‖dia (fun η => ϕ x * bothVac x y η) φ‖ ^ 2 +
        (1 / 2) * ‖wallCovDiff s ϕ x y φ‖ ^ 2 := by
  rw [norm_dia_sq, norm_sq_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun η _ => ?_
  change _ = _ + (1 / 2) * ‖((ϕ y : ℂ) • dia (movable x y) (sw x y φ) -
    (ϕ x : ℂ) • dia (moveSign s x y) φ) η‖ ^ 2
  rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, dia_apply, dia_apply, sw_apply]
  unfold bothVac movable moveSign
  by_cases hx : η x = none <;> by_cases hy : η y = none
  · simp [hx, hy]
  · simp only [hx, hy, ne_eq, not_false_eq_true, and_self, ↓reduceIte, and_false,
      mul_zero, sq, zero_mul, zero_add, Complex.real_smul, smul_eq_mul]
    have hvec : (ϕ y : ℂ) * φ.ofLp (swapAt x y η) - ↑(ϕ x * holeSign s x y η) * φ.ofLp η =
        (ϕ y : ℂ) * (↑(1 : ℝ) * φ.ofLp (swapAt x y η)) -
          (ϕ x : ℂ) * (↑(holeSign s x y η) * φ.ofLp η) := by
      push_cast; ring
    rw [hvec]
  · simp [hx, hy]
  · simp [hx, hy]

private lemma norm_wallCovDiff_expI_le {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) {w : V → V → ℝ} {δ_tr : ℝ} (x y : V)
    (htr : ‖sw x y * exOp w * sw x y - exOp w‖ ≤ δ_tr) (φ : Amp V) :
    ‖wallCovDiff s ϕ x y (expI (exOp w) φ)‖ ≤
      ‖wallCovDiff s ϕ x y φ‖ + |ϕ x| * δ_tr * ‖vac x φ‖ := by
  have hsa := exOp_selfAdjoint w
  set w' : V → V → ℝ := fun u q => w (Equiv.swap x y u) (Equiv.swap x y q)
  have hU : sw x y * expI (exOp w) * sw x y = expI (exOp w') := by
    rw [← expI_conj (sw_mul_sw x y) (sw_mul_sw x y), sw_exOp_sw]
  have e1 : sw x y (expI (exOp w) φ) = expI (exOp w') (sw x y φ) := by
    rw [← hU]
    change _ = sw x y (expI (exOp w) ((sw x y * sw x y) φ))
    rw [sw_mul_sw]; rfl
  have c1 := congrArg (fun T : Amp V →L[ℂ] Amp V => T (sw x y φ))
    (commute_expI (dia_comm_exOp (movable_holeFun x y) w')).eq
  change dia (movable x y) (expI (exOp w') (sw x y φ)) =
    expI (exOp w') (dia (movable x y) (sw x y φ)) at c1
  have c2 := congrArg (fun T : Amp V →L[ℂ] Amp V => T φ)
    (commute_expI (dia_comm_exOp (moveSign_holeFun s x y) w)).eq
  change dia (moveSign s x y) (expI (exOp w) φ) =
    expI (exOp w) (dia (moveSign s x y) φ) at c2
  have e2 : wallCovDiff s ϕ x y (expI (exOp w) φ) =
      expI (exOp w') (wallCovDiff s ϕ x y φ) +
        (ϕ x : ℂ) • ((expI (exOp w') - expI (exOp w)) (dia (moveSign s x y) φ)) := by
    unfold wallCovDiff
    change _ = expI (exOp w') ((ϕ y : ℂ) • dia (movable x y) (sw x y φ) -
        (ϕ x : ℂ) • dia (moveSign s x y) φ) +
      (ϕ x : ℂ) • ((expI (exOp w') - expI (exOp w)) (dia (moveSign s x y) φ))
    change (ϕ y : ℂ) • dia (movable x y) (sw x y (expI (exOp w) φ)) -
        (ϕ x : ℂ) • dia (moveSign s x y) (expI (exOp w) φ) = _
    rw [e1, c1, c2, map_sub, map_smul, map_smul, sub_apply, smul_sub]
    abel
  rw [e2]
  refine (norm_add_le _ _).trans (add_le_add (norm_expI_apply (exOp_selfAdjoint w') _).le ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hδ : ‖expI (exOp w') - expI (exOp w)‖ ≤ δ_tr := by
    refine (norm_expI_sub_le (exOp_selfAdjoint w') hsa).trans ?_
    rw [← sw_exOp_sw]; exact htr
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul hδ (norm_moveSign_le s x y φ) (norm_nonneg _) ((norm_nonneg _).trans hδ))

/-- Selective-reading stability for `l * weightedWallKinetic` averaged over `v ~ unifSiteLaw d L`:
both the main term and the transport error gain `1 / l` from `bondWallProb_le`, cancelling `l`. -/
theorem mean_mul_l_sum_readWave_weightedWallKinetic_le {l N_read : ℕ} [NeZero N_read]
    (hN : 2 ≤ N_read) (hl : 1 ≤ l) (h2lL : 2 * l ≤ L) (R : ℝ) {δ' : ℝ} (hδ' : 0 < δ')
    (Y_zone : Region d L) (ϕ : Sites d L → ℝ) (f : Wave d L) :
    (unifSiteLaw d L).mean (fun v =>
      (l : ℝ) * ∑ s : Sites d L → ZMod N_read,
        weightedWallKinetic d l v R ϕ (readWave d L l N_read v Y_zone s f)) ≤
    (1 + δ') * weightedKinetic d R ϕ f +
      (1 + 1 / δ') * (64 * d.toReal) *
        (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ (2 * d.toNat)) *
        weightedOccupation ϕ f := by
  have hlL : l ≤ L := by omega
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl
  let φ : Amp (Sites d L) := cplx f
  let δ_tr : ℝ := 8 * (N_read : ℝ) / (l : ℝ) ^ d.toNat
  have hyoung : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (a + b) ^ 2 ≤ (1 + δ') * a ^ 2 + (1 + 1 / δ') * b ^ 2 := by
    intro a b _ _
    have h2 : δ' * ((1 + δ') * a ^ 2 + (1 + 1 / δ') * b ^ 2 - (a + b) ^ 2) =
        (δ' * a - b) ^ 2 := by field_simp [hδ'.ne']; ring
    exact le_of_mul_le_mul_left (by linarith [sq_nonneg (δ' * a - b)]) hδ'
  have hper_v : ∀ v : Sites d L,
      ∑ s : Sites d L → ZMod N_read,
        weightedWallKinetic d l v R ϕ (readWave d L l N_read v Y_zone s f) ≤
      (1 + δ') * weightedWallKinetic d l v R ϕ f +
        R ^ 2 * ((1 / 2) * (1 + 1 / δ') * δ_tr ^ 2) *
          ∑ e ∈ bonds d L Finset.univ,
            (if cellIdx l v e.1 ≠ cellIdx l v e.2 then (1 : ℝ) else 0) *
              (ϕ e.1 ^ 2 * siteOccupation e.1 f) := by
    intro v
    let A_op := selCellOp d L l v Y_zone
    let E_w := (bonds d L Finset.univ).filter fun e => cellIdx l v e.1 ≠ cellIdx l v e.2
    have hmeas_eq : ∀ e : Sites d L × Sites d L,
        ∑ s : Sites d L → ZMod N_read,
          weightedOrdCost (stdSign _) ϕ e.1 e.2 (readWave d L l N_read v Y_zone s f) =
        ∑ a : Sites d L → ZMod N_read, wt a ^ 2 *
          weightedOrdCost (stdSign _) ϕ e.1 e.2 (fun η => expI (gen A_op a) φ η) := by
      intro e
      have piece : ∀ (c : ℝ) (T : Amp (Sites d L) →L[ℂ] Amp (Sites d L)),
          ∑ s : Sites d L → ZMod N_read, c * ‖T (meas A_op s φ)‖ ^ 2 =
            ∑ a : Sites d L → ZMod N_read, wt a ^ 2 * (c * ‖T (expI (gen A_op a) φ)‖ ^ 2) := by
        intro c T
        rw [← Finset.mul_sum, sum_norm_map_meas, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      unfold readWave readAmp
      simp_rw [wallOrdCost_eq_amp, mul_add, Finset.sum_add_distrib]
      have p1 := piece 1 (dia (fun η => ϕ e.1 * bothVac e.1 e.2 η))
      simp only [one_mul] at p1
      rw [p1, piece (1 / 2) (wallCovDiff (stdSign _) ϕ e.1 e.2)]
    have hexpI_bond : ∀ (a : Sites d L → ZMod N_read) (e : Sites d L × Sites d L),
        weightedOrdCost (stdSign _) ϕ e.1 e.2 (fun η => expI (gen A_op a) φ η) ≤
        (1 + δ') * weightedOrdCost (stdSign _) ϕ e.1 e.2 f +
          (1 / 2) * (1 + 1 / δ') * δ_tr ^ 2 * (ϕ e.1 ^ 2 * siteOccupation e.1 f) := by
      intro a e
      let W_gen : Sites d L → Sites d L → ℝ :=
        fun p q => ∑ i, ((a i).val : ℝ) * selCellWt d L l v Y_zone i p q
      have hgen : gen A_op a = exOp W_gen := gen_exOp _ a
      rw [wallOrdCost_eq_amp, hgen]
      have hhf : HoleFun (fun η : TJConf (Sites d L) => ϕ e.1 * bothVac e.1 e.2 η) :=
        fun u q η hu hq => by dsimp only; rw [bothVac_holeFun e.1 e.2 u q η hu hq]
      rw [norm_dia_expI hhf W_gen φ]
      have htr : ‖sw e.1 e.2 * exOp W_gen * sw e.1 e.2 - exOp W_gen‖ ≤ δ_tr := by
        rw [← hgen]; exact selGen_transport_le hl hlL v Y_zone a e.1 e.2
      have hcd := norm_wallCovDiff_expI_le (stdSign _) ϕ e.1 e.2 htr φ
      have hcd_sq : ‖wallCovDiff (stdSign _) ϕ e.1 e.2 (expI (exOp W_gen) φ)‖ ^ 2 ≤
          (1 + δ') * ‖wallCovDiff (stdSign _) ϕ e.1 e.2 φ‖ ^ 2 +
            (1 + 1 / δ') * (|ϕ e.1| * δ_tr * ‖vac e.1 φ‖) ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) hcd 2).trans
          (hyoung _ _ (norm_nonneg _) (by positivity))
      have hvac_eq : ‖vac e.1 φ‖ ^ 2 = siteOccupation e.1 f := by
        rw [norm_sq_eq]; unfold siteOccupation
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [vac_apply]; split_ifs <;> simp [φ, cplx_apply]
      have hord_f : weightedOrdCost (stdSign _) ϕ e.1 e.2 f =
          ‖dia (fun η => ϕ e.1 * bothVac e.1 e.2 η) φ‖ ^ 2 +
            (1 / 2) * ‖wallCovDiff (stdSign _) ϕ e.1 e.2 φ‖ ^ 2 := by
        have hreal_eq : weightedOrdCost (stdSign _) ϕ e.1 e.2 (fun η => φ η) =
            weightedOrdCost (stdSign _) ϕ e.1 e.2 f := by
          unfold weightedOrdCost
          refine Finset.sum_congr rfl fun η _ => ?_
          by_cases h1 : η e.1 = none <;> by_cases h2 : η e.2 = none
          · simp [h1, h2, φ, cplx_apply]
          · simp only [h1, h2, ↓reduceIte]
            congr 1
            have he : ϕ e.2 • φ (swapAt e.1 e.2 η) -
                (ϕ e.1 * holeSign (stdSign _) e.1 e.2 η) • φ η =
                ((ϕ e.2 * f (swapAt e.1 e.2 η) -
                  (ϕ e.1 * holeSign (stdSign _) e.1 e.2 η) * f η : ℝ) : ℂ) := by
              simp [φ, cplx_apply]
            rw [he, Complex.norm_real]; rfl
          · simp [h1]
          · simp [h1]
        rw [← hreal_eq, wallOrdCost_eq_amp]
      rw [hord_f]
      have hdia_le : ‖dia (fun η => ϕ e.1 * bothVac e.1 e.2 η) φ‖ ^ 2 ≤
          (1 + δ') * ‖dia (fun η => ϕ e.1 * bothVac e.1 e.2 η) φ‖ ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) (by linarith)
      have hrem : (|ϕ e.1| * δ_tr * ‖vac e.1 φ‖) ^ 2 =
          δ_tr ^ 2 * (ϕ e.1 ^ 2 * siteOccupation e.1 f) := by
        rw [mul_pow, mul_pow, sq_abs, hvac_eq]; ring
      rw [hrem] at hcd_sq
      linarith
    unfold weightedWallKinetic
    change ∑ s : Sites d L → ZMod N_read, R ^ 2 * ∑ e ∈ E_w, _ ≤ _
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [hmeas_eq]
    rw [Finset.sum_comm]
    have htot :
        ∑ a : Sites d L → ZMod N_read, ∑ e ∈ E_w,
          wt a ^ 2 * weightedOrdCost (stdSign _) ϕ e.1 e.2 (fun η => expI (gen A_op a) φ η) ≤
        (1 + δ') * ∑ e ∈ E_w, weightedOrdCost (stdSign _) ϕ e.1 e.2 f +
          ((1 / 2) * (1 + 1 / δ') * δ_tr ^ 2) *
            ∑ e ∈ bonds d L Finset.univ,
              (if cellIdx l v e.1 ≠ cellIdx l v e.2 then (1 : ℝ) else 0) *
                (ϕ e.1 ^ 2 * siteOccupation e.1 f) := by
      have ha_each : ∀ a : Sites d L → ZMod N_read,
          ∑ e ∈ E_w,
            wt a ^ 2 * weightedOrdCost (stdSign _) ϕ e.1 e.2 (fun η => expI (gen A_op a) φ η) ≤
          wt a ^ 2 * ((1 + δ') * ∑ e ∈ E_w, weightedOrdCost (stdSign _) ϕ e.1 e.2 f +
            ((1 / 2) * (1 + 1 / δ') * δ_tr ^ 2) *
              ∑ e ∈ bonds d L Finset.univ,
                (if cellIdx l v e.1 ≠ cellIdx l v e.2 then (1 : ℝ) else 0) *
                  (ϕ e.1 ^ 2 * siteOccupation e.1 f)) := by
        intro a
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        refine (Finset.sum_le_sum fun e _ => hexpI_bond a e).trans (le_of_eq ?_)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        congr 2
        dsimp only [E_w]
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      refine (Finset.sum_le_sum fun a _ => ha_each a).trans (le_of_eq ?_)
      rw [← Finset.sum_mul, sum_wt_sq hN, one_mul]
    have hm := mul_le_mul_of_nonneg_left htot (sq_nonneg R)
    linarith [show R ^ 2 * ((1 + δ') * ∑ e ∈ E_w, weightedOrdCost (stdSign _) ϕ e.1 e.2 f +
        ((1 / 2) * (1 + 1 / δ') * δ_tr ^ 2) *
          ∑ e ∈ bonds d L Finset.univ,
            (if cellIdx l v e.1 ≠ cellIdx l v e.2 then (1 : ℝ) else 0) *
              (ϕ e.1 ^ 2 * siteOccupation e.1 f)) =
      (1 + δ') * (R ^ 2 * ∑ e ∈ E_w, weightedOrdCost (stdSign _) ϕ e.1 e.2 f) +
        R ^ 2 * ((1 / 2) * (1 + 1 / δ') * δ_tr ^ 2) *
          ∑ e ∈ bonds d L Finset.univ,
            (if cellIdx l v e.1 ≠ cellIdx l v e.2 then (1 : ℝ) else 0) *
              (ϕ e.1 ^ 2 * siteOccupation e.1 f) by ring]
  have hmean1 :
      (unifSiteLaw d L).mean (fun v =>
        (l : ℝ) * ∑ s : Sites d L → ZMod N_read,
          weightedWallKinetic d l v R ϕ (readWave d L l N_read v Y_zone s f)) ≤
      (l : ℝ) * (1 + δ') * (unifSiteLaw d L).mean (fun v => weightedWallKinetic d l v R ϕ f) +
        (l : ℝ) * R ^ 2 * ((1 / 2) * (1 + 1 / δ') * δ_tr ^ 2) *
          ∑ e ∈ bonds d L Finset.univ,
            (unifSiteLaw d L).mean
              (fun v => (if cellIdx l v e.1 ≠ cellIdx l v e.2 then (1 : ℝ) else 0) *
                (ϕ e.1 ^ 2 * siteOccupation e.1 f)) := by
    refine ((unifSiteLaw d L).mean_le fun v _ =>
      mul_le_mul_of_nonneg_left (hper_v v) hl_pos.le).trans (le_of_eq ?_)
    have heq_v : (fun v : Sites d L =>
        (l : ℝ) * ((1 + δ') * weightedWallKinetic d l v R ϕ f +
          R ^ 2 * ((1 / 2) * (1 + 1 / δ') * δ_tr ^ 2) *
            ∑ e ∈ bonds d L Finset.univ,
              (if cellIdx l v e.1 ≠ cellIdx l v e.2 then (1 : ℝ) else 0) *
                (ϕ e.1 ^ 2 * siteOccupation e.1 f))) =
        fun v => ((l : ℝ) * (1 + δ')) * weightedWallKinetic d l v R ϕ f +
          ((l : ℝ) * R ^ 2 * ((1 / 2) * (1 + 1 / δ') * δ_tr ^ 2)) *
            ∑ e ∈ bonds d L Finset.univ,
              (if cellIdx l v e.1 ≠ cellIdx l v e.2 then (1 : ℝ) else 0) *
                (ϕ e.1 ^ 2 * siteOccupation e.1 f) := by
      funext v; ring
    rw [heq_v, (unifSiteLaw d L).mean_add, (unifSiteLaw d L).mean_scale,
      (unifSiteLaw d L).mean_scale, (unifSiteLaw d L).mean_sum (bonds d L Finset.univ)]
  have hpart1 :
      (l : ℝ) * (1 + δ') * (unifSiteLaw d L).mean (fun v => weightedWallKinetic d l v R ϕ f) ≤
        (1 + δ') * weightedKinetic d R ϕ f := by
    have hm := mul_le_mul_of_nonneg_left (mean_weightedWallKinetic_le hl h2lL R ϕ f)
      (show 0 ≤ (l : ℝ) * (1 + δ') by positivity)
    refine hm.trans (le_of_eq ?_)
    field_simp [hl_pos.ne']
  have hpart2 :
      (l : ℝ) * R ^ 2 * ((1 / 2) * (1 + 1 / δ') * δ_tr ^ 2) *
        ∑ e ∈ bonds d L Finset.univ,
          (unifSiteLaw d L).mean
            (fun v => (if cellIdx l v e.1 ≠ cellIdx l v e.2 then (1 : ℝ) else 0) *
              (ϕ e.1 ^ 2 * siteOccupation e.1 f)) ≤
      (1 + 1 / δ') * (64 * d.toReal) *
        (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ (2 * d.toNat)) *
        weightedOccupation ϕ f := by
    have hsum_e :
        ∑ e ∈ bonds d L Finset.univ,
          (unifSiteLaw d L).mean
            (fun v => (if cellIdx l v e.1 ≠ cellIdx l v e.2 then (1 : ℝ) else 0) *
              (ϕ e.1 ^ 2 * siteOccupation e.1 f)) ≤
        (1 / (l : ℝ)) * ((2 * d.toReal) * weightedOccupation ϕ f) := by
      calc
        ∑ e ∈ bonds d L Finset.univ,
            (unifSiteLaw d L).mean
              (fun v => (if cellIdx l v e.1 ≠ cellIdx l v e.2 then (1 : ℝ) else 0) *
                (ϕ e.1 ^ 2 * siteOccupation e.1 f))
          ≤ ∑ e ∈ bonds d L Finset.univ, (1 / (l : ℝ)) * (ϕ e.1 ^ 2 * siteOccupation e.1 f) := by
            refine Finset.sum_le_sum fun e he => ?_
            have hm : (unifSiteLaw d L).mean
                (fun v => (if cellIdx l v e.1 ≠ cellIdx l v e.2 then (1 : ℝ) else 0) *
                  (ϕ e.1 ^ 2 * siteOccupation e.1 f)) =
                (unifSiteLaw d L).mean
                  (fun v => if cellIdx l v e.1 ≠ cellIdx l v e.2 then (1 : ℝ) else 0) *
                  (ϕ e.1 ^ 2 * siteOccupation e.1 f) := by
              unfold Law.mean; rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ => by ring
            rw [hm]
            exact mul_le_mul_of_nonneg_right
              (bondWallProb_le hl h2lL (Finset.mem_filter.mp he).2)
              (mul_nonneg (sq_nonneg _) (siteOccupation_nonneg e.1 f))
        _ = (1 / (l : ℝ)) * ∑ e ∈ bonds d L Finset.univ, (ϕ e.1 ^ 2 * siteOccupation e.1 f) := by
            rw [← Finset.mul_sum]
        _ ≤ (1 / (l : ℝ)) * ((2 * d.toReal) * weightedOccupation ϕ f) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            unfold bonds weightedOccupation
            rw [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
            refine Finset.sum_le_sum fun x _ => ?_
            dsimp only
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_
              (mul_nonneg (sq_nonneg _) (siteOccupation_nonneg x f))
            rw [dim_toReal_eq_nat]
            exact_mod_cast torus_degLe d.toNat L x
    refine (mul_le_mul_of_nonneg_left hsum_e (by positivity)).trans (le_of_eq ?_)
    dsimp only [δ_tr]
    rw [div_pow, mul_pow, ← pow_mul, mul_comm d.toNat 2]
    field_simp [hl_pos.ne']
    ring
  linarith

end UniformShiftAndWalls

/-! ### Part 2: Step 1 — Unconditional exterior exchange lower bound -/

section ExteriorExchangeStep1

variable {d : Dim} {L q l N_read : ℕ} [NeZero L] [NeZero N_read]

open Classical in
/-- Combinatorial slice bound: in any `q`-cube `cube q a`, the number of sites `z` whose
`j₀`-coordinate lies within `r` steps of a finite set `P ⊆ ZMod L` of hyperplanes is at most
`P.card * (2 * r + 1) * q ^ (d - 1)`. -/
lemma thick_plane_slice_card_le (q r : ℕ) (a : Sites d L) (j₀ : Fin d.toNat)
    (P : Finset (ZMod L)) :
    ((cube q a).filter fun z : Sites d L =>
      ∃ π₀ ∈ P, ∃ m : ℤ, |m| ≤ (r : ℤ) ∧ z j₀ = π₀ + (m : ZMod L)).card ≤
    P.card * (2 * r + 1) * q ^ (d.toNat - 1) := by
  let I_r : Finset ℤ := Finset.Icc (-(r : ℤ)) (r : ℤ)
  have hIr : I_r.card = 2 * r + 1 := by
    dsimp only [I_r]; rw [Int.card_Icc]; omega
  let S : Fin d.toNat → Finset (ZMod L) := fun j =>
    if j = j₀ then (P ×ˢ I_r).image (fun p => p.1 + (p.2 : ZMod L))
    else (Finset.range q).image (fun k : ℕ => a j + (k : ZMod L))
  have hsub : ((cube q a).filter fun z : Sites d L =>
      ∃ π₀ ∈ P, ∃ m : ℤ, |m| ≤ (r : ℤ) ∧ z j₀ = π₀ + (m : ZMod L)) ⊆
      Fintype.piFinset S := by
    intro z hz
    obtain ⟨hzc, π₀, hπ₀, m, hm, hzj₀⟩ := Finset.mem_filter.mp hz
    rw [Fintype.mem_piFinset]
    intro j
    by_cases hj : j = j₀
    · subst hj
      simp only [S, ↓reduceIte]
      exact Finset.mem_image.mpr ⟨(π₀, m),
        Finset.mem_product.mpr ⟨hπ₀, Finset.mem_Icc.mpr (abs_le.mp hm)⟩, hzj₀.symm⟩
    · simp only [S, hj, ↓reduceIte]
      have hlt : (z j - a j).val < q := (Finset.mem_filter.mp hzc).2 j
      refine Finset.mem_image.mpr ⟨(z j - a j).val, Finset.mem_range.mpr hlt, ?_⟩
      rw [ZMod.natCast_zmod_val]; ring
  have hSj₀ : (S j₀).card ≤ P.card * (2 * r + 1) := by
    dsimp only [S]
    rw [ite_eq_left rfl]
    exact Finset.card_image_le.trans (by rw [Finset.card_product, hIr])
  have hrest : (∏ j ∈ (Finset.univ : Finset (Fin d.toNat)).erase j₀, (S j).card) ≤
      q ^ (d.toNat - 1) := by
    have hprod_le : ∀ T : Finset (Fin d.toNat), j₀ ∉ T →
        ∏ j ∈ T, (S j).card ≤ ∏ _j ∈ T, q := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert j T hjT ih =>
        intro hj₀T
        have hne : j ≠ j₀ := fun h => hj₀T (h ▸ Finset.mem_insert_self j T)
        have hnot : j₀ ∉ T := fun h => hj₀T (Finset.mem_insert_of_mem h)
        rw [Finset.prod_insert hjT, Finset.prod_insert hjT]
        have hSj : (S j).card ≤ q := by
          dsimp only [S]; rw [ite_eq_right hne]
          exact Finset.card_image_le.trans (by rw [Finset.card_range])
        exact Nat.mul_le_mul hSj (ih hnot)
    refine (hprod_le _ (Finset.notMem_erase j₀ Finset.univ)).trans ?_
    simp [Finset.card_erase_of_mem (Finset.mem_univ j₀)]
  calc
    ((cube q a).filter fun z : Sites d L =>
        ∃ π₀ ∈ P, ∃ m : ℤ, |m| ≤ (r : ℤ) ∧ z j₀ = π₀ + (m : ZMod L)).card
      ≤ (Fintype.piFinset S).card := Finset.card_le_card hsub
    _ = ∏ j : Fin d.toNat, (S j).card := Fintype.card_piFinset S
    _ = (S j₀).card * ∏ j ∈ (Finset.univ : Finset (Fin d.toNat)).erase j₀, (S j).card :=
        (Finset.mul_prod_erase Finset.univ (fun j => (S j).card) (Finset.mem_univ j₀)).symm
    _ ≤ (P.card * (2 * r + 1)) * q ^ (d.toNat - 1) := Nat.mul_le_mul hSj₀ hrest

private lemma cube_out_coord {q : ℕ} (_hq : 0 < q) (hqL : q ≤ L) {a x : Sites d L}
    (hx : x ∈ cube q a) (j₀ : Fin d.toNat) :
    (x + (Pi.single j₀ 1 : Sites d L) ∉ cube q a → x j₀ = a j₀ + ((q - 1 : ℕ) : ZMod L)) ∧
    (x - (Pi.single j₀ 1 : Sites d L) ∉ cube q a → x j₀ = a j₀) := by
  have hlt_q : (x j₀ - a j₀).val < q := (Finset.mem_filter.mp hx).2 j₀
  by_cases hq_eq : q = L
  · subst hq_eq
    have huniv : cube q a = Finset.univ := by
      ext y; simp [cube, ZMod.val_lt]
    simp [huniv]
  · have hq_lt : q < L := lt_of_le_of_ne hqL hq_eq
    constructor
    · intro hnot
      by_cases hlt1 : (x j₀ - a j₀).val < q - 1
      · exfalso; apply hnot
        rw [cube, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun j => ?_⟩
        by_cases hj : j = j₀
        · subst hj
          let r_val := (x j - a j).val
          have hr_L : r_val + 1 < L := by omega
          have heq : (x + (Pi.single j 1 : Sites d L)) j - a j = ((r_val + 1 : ℕ) : ZMod L) := by
            simp only [Pi.add_apply, Pi.single_eq_same, Nat.cast_add, Nat.cast_one]
            dsimp only [r_val]
            rw [ZMod.natCast_zmod_val]; ring
          rw [heq, ZMod.val_natCast_of_lt hr_L]; omega
        · simpa [hj] using (Finset.mem_filter.mp hx).2 j
      · have hval_eq : (x j₀ - a j₀).val = q - 1 := by omega
        have hc : x j₀ - a j₀ = ((q - 1 : ℕ) : ZMod L) := by
          rw [← hval_eq, ZMod.natCast_zmod_val]
        linear_combination hc
    · intro hnot
      by_cases hpos1 : 1 ≤ (x j₀ - a j₀).val
      · exfalso; apply hnot
        rw [cube, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun j => ?_⟩
        by_cases hj : j = j₀
        · subst hj
          let r_val := (x j - a j).val
          have hr_L : r_val - 1 < L := by omega
          have heq : (x - (Pi.single j 1 : Sites d L)) j - a j = ((r_val - 1 : ℕ) : ZMod L) := by
            simp only [Pi.sub_apply, Pi.single_eq_same]
            rw [Nat.cast_sub hpos1, Nat.cast_one, ZMod.natCast_zmod_val]
            ring
          rw [heq, ZMod.val_natCast_of_lt hr_L]; omega
        · simpa [hj] using (Finset.mem_filter.mp hx).2 j
      · have hval0 : (x j₀ - a j₀).val = 0 := by omega
        have hc : x j₀ - a j₀ = 0 := (ZMod.val_eq_zero _).mp hval0
        linear_combination hc

private lemma boundary_biUnion_card_le {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (F : ι → Region d L) :
    (boundary d L (S.biUnion F)).card ≤ ∑ i ∈ S, (boundary d L (F i)).card := by
  have hsub : boundary d L (S.biUnion F) ⊆ S.biUnion (fun i => boundary d L (F i)) := by
    intro e he
    have hprod := (Finset.mem_filter.mp he).1
    have hadj := (Finset.mem_filter.mp he).2
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hprod
    rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
    have hyi : e.2 ∉ F i := fun h =>
      (Finset.mem_compl.mp hy) (Finset.mem_biUnion.mpr ⟨i, hi, h⟩)
    exact Finset.mem_biUnion.mpr
      ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxi, Finset.mem_compl.mpr hyi⟩, hadj⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

open Classical in
private lemma cube_boundary_card_le {q : ℕ} (hq : 0 < q) (hqL : q ≤ L) (a : Sites d L) :
    (boundary d L (cube q a)).card ≤ 2 * d.toNat * q ^ (d.toNat - 1) := by
  let F_pos : Fin d.toNat → Region d L := fun j =>
    (cube q a).filter fun x : Sites d L => x + (Pi.single j 1 : Sites d L) ∉ cube q a
  let F_neg : Fin d.toNat → Region d L := fun j =>
    (cube q a).filter fun x : Sites d L => x - (Pi.single j 1 : Sites d L) ∉ cube q a
  have hsub : boundary d L (cube q a) ⊆
      Finset.univ.biUnion fun j : Fin d.toNat =>
        ((F_pos j).image fun x : Sites d L => (x, x + (Pi.single j 1 : Sites d L))) ∪
          ((F_neg j).image fun x : Sites d L => (x, x - (Pi.single j 1 : Sites d L))) := by
    intro e he
    obtain ⟨hprod, _, j, hj | hj⟩ := Finset.mem_filter.mp he
    · obtain ⟨hx, hy⟩ := Finset.mem_product.mp hprod
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_left _ ?_⟩
      refine Finset.mem_image.mpr ⟨e.1, Finset.mem_filter.mpr ⟨hx, ?_⟩, Prod.ext rfl hj.symm⟩
      rw [← hj]; exact Finset.mem_compl.mp hy
    · obtain ⟨hx, hy⟩ := Finset.mem_product.mp hprod
      have he2 : e.2 = e.1 - (Pi.single j 1 : Sites d L) := by rw [hj, add_sub_cancel_right]
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_right _ ?_⟩
      refine Finset.mem_image.mpr ⟨e.1, Finset.mem_filter.mpr ⟨hx, ?_⟩, Prod.ext rfl he2.symm⟩
      rw [← he2]; exact Finset.mem_compl.mp hy
  have hpos_le : ∀ j : Fin d.toNat, (F_pos j).card ≤ q ^ (d.toNat - 1) := by
    intro j
    have hs : F_pos j ⊆ (cube q a).filter fun z : Sites d L =>
        ∃ π₀ ∈ ({a j + ((q - 1 : ℕ) : ZMod L)} : Finset (ZMod L)),
          ∃ m : ℤ, |m| ≤ ((0 : ℕ) : ℤ) ∧ z j = π₀ + (m : ZMod L) := by
      intro x hx
      obtain ⟨hxc, hnot⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hxc, a j + ((q - 1 : ℕ) : ZMod L), Finset.mem_singleton_self _,
        0, by simp, ?_⟩
      simpa using (cube_out_coord hq hqL hxc j).1 hnot
    refine (Finset.card_le_card hs).trans ?_
    simpa using thick_plane_slice_card_le q 0 a j {a j + ((q - 1 : ℕ) : ZMod L)}
  have hneg_le : ∀ j : Fin d.toNat, (F_neg j).card ≤ q ^ (d.toNat - 1) := by
    intro j
    have hs : F_neg j ⊆ (cube q a).filter fun z : Sites d L =>
        ∃ π₀ ∈ ({a j} : Finset (ZMod L)),
          ∃ m : ℤ, |m| ≤ ((0 : ℕ) : ℤ) ∧ z j = π₀ + (m : ZMod L) := by
      intro x hx
      obtain ⟨hxc, hnot⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hxc, a j, Finset.mem_singleton_self _, 0, by simp, ?_⟩
      simpa using (cube_out_coord hq hqL hxc j).2 hnot
    refine (Finset.card_le_card hs).trans ?_
    simpa using thick_plane_slice_card_le q 0 a j {a j}
  calc
    (boundary d L (cube q a)).card
      ≤ ∑ j : Fin d.toNat,
          (((F_pos j).image fun x : Sites d L => (x, x + (Pi.single j 1 : Sites d L))) ∪
            ((F_neg j).image fun x : Sites d L => (x, x - (Pi.single j 1 : Sites d L)))).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin d.toNat, (q ^ (d.toNat - 1) + q ^ (d.toNat - 1)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact (Finset.card_union_le _ _).trans
          (Nat.add_le_add (Finset.card_image_le.trans (hpos_le j))
            (Finset.card_image_le.trans (hneg_le j)))
    _ = 2 * d.toNat * q ^ (d.toNat - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

private lemma enlarged_boundary_card_le {q : ℕ} (hq : 0 < q) (hdiv : q ∣ L) (hqL : q ≤ L)
    {c : Sites d L} (hc : c ∈ corners d L q) :
    (boundary d L (enlarged d L q c)).card ≤ 3 ^ d.toNat * (2 * d.toNat * q ^ (d.toNat - 1)) := by
  have heq : enlarged d L q c = (enlargedCorners d L q 1 c).biUnion (cube q) := by
    simp [enlarged, enlargedCorners]
  rw [heq]
  calc
    (boundary d L ((enlargedCorners d L q 1 c).biUnion (cube q))).card
      ≤ ∑ a ∈ enlargedCorners d L q 1 c, (boundary d L (cube q a)).card :=
        boundary_biUnion_card_le _ _
    _ ≤ ∑ _a ∈ enlargedCorners d L q 1 c, 2 * d.toNat * q ^ (d.toNat - 1) :=
        Finset.sum_le_sum fun a _ => cube_boundary_card_le hq hqL a
    _ = (enlargedCorners d L q 1 c).card * (2 * d.toNat * q ^ (d.toNat - 1)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 3 ^ d.toNat * (2 * d.toNat * q ^ (d.toNat - 1)) :=
        Nat.mul_le_mul_right _ (by simpa using enlargedCorners_card_le hq hdiv 1 hc)

open Classical in
private lemma surface_boundary_card_le {q : ℕ} (hq : 0 < q)
    {A : ℝ} (_hA : 0 ≤ A) (I : Region d L) (S_surf : Finset (Sites d L))
    (hrim : ∀ x ∈ rim d I ∪ rim d Iᶜ, siteCorner q x ∈ S_surf)
    (hplanes : ∀ z ∈ S_surf, ∀ j, ((planes d I (cube q z) j).card : ℝ) ≤ A) :
    ((boundary d L Iᶜ).card : ℝ) ≤
      2 * (d.toNat : ℝ) * A * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ) := by
  let Slice : Sites d L → Fin d.toNat → Region d L := fun z j =>
    (cube q z).filter fun u : Sites d L => u j ∈ planes d I (cube q z) j
  have hsub : boundary d L Iᶜ ⊆
      S_surf.biUnion fun z =>
        Finset.univ.biUnion fun j : Fin d.toNat =>
          ((Slice z j).image fun u : Sites d L => (u, u + (Pi.single j 1 : Sites d L))) ∪
            ((Slice z j).image fun u : Sites d L => (u + (Pi.single j 1 : Sites d L), u)) := by
    intro e he
    obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp he
    obtain ⟨hx_c, hy_cc⟩ := Finset.mem_product.mp hprod
    have hx_not : e.1 ∉ I := Finset.mem_compl.mp hx_c
    have hy_in : e.2 ∈ I := by simpa using hy_cc
    have hadj_symm : (torusGraph d.toNat L).Adj e.2 e.1 := hadj.symm
    obtain ⟨_, j, hj | hj⟩ := hadj
    · have hmem_rim : e.1 ∈ rim d I ∪ rim d Iᶜ :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)
      have hz : siteCorner q e.1 ∈ S_surf := hrim e.1 hmem_rim
      have hxc : e.1 ∈ cube q (siteCorner q e.1) := mem_cube_siteCorner hq e.1
      have hpl : e.1 j ∈ planes d I (cube q (siteCorner q e.1)) j := by
        refine Finset.mem_image.mpr ⟨e.1, Finset.mem_filter.mpr ⟨hxc, ?_⟩, rfl⟩
        rw [← hj]; tauto
      exact Finset.mem_biUnion.mpr ⟨siteCorner q e.1, hz,
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨e.1, Finset.mem_filter.mpr ⟨hxc, hpl⟩, Prod.ext rfl hj.symm⟩)⟩⟩
    · have he_rev : (e.2, e.1) ∈ boundary d L I :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy_in, hx_c⟩, hadj_symm⟩
      have hmem_rim : e.2 ∈ rim d I ∪ rim d Iᶜ :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(e.2, e.1), he_rev, rfl⟩)
      have hz : siteCorner q e.2 ∈ S_surf := hrim e.2 hmem_rim
      have hyc : e.2 ∈ cube q (siteCorner q e.2) := mem_cube_siteCorner hq e.2
      have hpl : e.2 j ∈ planes d I (cube q (siteCorner q e.2)) j := by
        refine Finset.mem_image.mpr ⟨e.2, Finset.mem_filter.mpr ⟨hyc, ?_⟩, rfl⟩
        rw [← hj]; tauto
      exact Finset.mem_biUnion.mpr ⟨siteCorner q e.2, hz,
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨e.2, Finset.mem_filter.mpr ⟨hyc, hpl⟩, Prod.ext hj.symm rfl⟩)⟩⟩
  have hslice_le : ∀ (z : Sites d L) (j : Fin d.toNat),
      (Slice z j).card ≤ (planes d I (cube q z) j).card * q ^ (d.toNat - 1) := by
    intro z j
    have hs : Slice z j ⊆ (cube q z).filter fun u : Sites d L =>
        ∃ π₀ ∈ planes d I (cube q z) j,
          ∃ m : ℤ, |m| ≤ ((0 : ℕ) : ℤ) ∧ u j = π₀ + (m : ZMod L) := by
      intro u hu
      obtain ⟨huc, hupl⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨huc, u j, hupl, 0, by simp, by simp⟩
    refine (Finset.card_le_card hs).trans ?_
    simpa using thick_plane_slice_card_le q 0 z j (planes d I (cube q z) j)
  have hnat :
      (boundary d L Iᶜ).card ≤
        ∑ z ∈ S_surf, ∑ j : Fin d.toNat,
          2 * ((planes d I (cube q z) j).card * q ^ (d.toNat - 1)) := by
    refine ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans ?_
    refine Finset.sum_le_sum fun z _ => Finset.card_biUnion_le.trans ?_
    refine Finset.sum_le_sum fun j _ => ?_
    calc
      (((Slice z j).image fun u : Sites d L => (u, u + (Pi.single j 1 : Sites d L))) ∪
          ((Slice z j).image fun u : Sites d L => (u + (Pi.single j 1 : Sites d L), u))).card
        ≤ (Slice z j).card + (Slice z j).card :=
          (Finset.card_union_le _ _).trans
            (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
      _ ≤ (planes d I (cube q z) j).card * q ^ (d.toNat - 1) +
            (planes d I (cube q z) j).card * q ^ (d.toNat - 1) :=
          Nat.add_le_add (hslice_le z j) (hslice_le z j)
      _ = 2 * ((planes d I (cube q z) j).card * q ^ (d.toNat - 1)) := by ring
  calc
    ((boundary d L Iᶜ).card : ℝ)
      ≤ ∑ z ∈ S_surf, ∑ j : Fin d.toNat,
          2 * (((planes d I (cube q z) j).card : ℝ) * (q : ℝ) ^ (d.toNat - 1)) := by
        exact_mod_cast hnat
    _ ≤ ∑ _z ∈ S_surf, ∑ _j : Fin d.toNat, 2 * (A * (q : ℝ) ^ (d.toNat - 1)) := by
        refine Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hplanes z hz j) (by positivity)) (by norm_num)
    _ = 2 * (d.toNat : ℝ) * A * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

lemma siteCorner_unique_of_mem_cube {q : ℕ} (hq : 0 < q) (hdiv : q ∣ L)
    {b x : Sites d L} (hb : b ∈ corners d L q) (hx : x ∈ cube q b) :
    siteCorner q x = b := by
  funext j
  obtain ⟨M, hL_eq⟩ := hdiv
  obtain ⟨k, hbj_eq⟩ := (Finset.mem_filter.mp hb).2 j
  have hbj_lt : (b j).val < L := ZMod.val_lt (b j)
  have hk_lt : k < M := by
    by_contra hge
    push Not at hge
    have h1 : q * M ≤ q * k := Nat.mul_le_mul_left q hge
    omega
  let r := (x j - b j).val
  have hr_lt : r < q := (Finset.mem_filter.mp hx).2 j
  have hsum_lt : (b j).val + r < L := by
    have h1 : k + 1 ≤ M := hk_lt
    calc
      (b j).val + r < q * k + q := by rw [hbj_eq]; omega
      _ = q * (k + 1) := by ring
      _ ≤ q * M := Nat.mul_le_mul_left q h1
      _ = L := hL_eq.symm
  have hxj_eq : x j = (((b j).val + r : ℕ) : ZMod L) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    dsimp only [r]
    rw [ZMod.natCast_zmod_val]; ring
  have hxj_val : (x j).val = r + k * q := by
    rw [hxj_eq, ZMod.val_natCast_of_lt hsum_lt, hbj_eq]
    ring
  have hdiv_eq : ((x j).val / q) * q = (b j).val := by
    rw [hxj_val, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hr_lt, zero_add, hbj_eq, mul_comm]
  unfold siteCorner
  rw [hdiv_eq, ZMod.natCast_zmod_val]

omit [NeZero L] in
private lemma exists_manhattan_boundary_step (B : Region d L) (z : Sites d L) (hz : z ∈ B)
    (r : ℕ) :
    ∀ (N : ℕ) (u_off : Fin d.toNat → ℤ),
      (∑ j : Fin d.toNat, (u_off j).natAbs) = N →
      (∀ j, |u_off j| ≤ (r : ℤ)) →
      (z + fun j => (u_off j : ZMod L)) ∉ B →
      ∃ (j₀ : Fin d.toNat) (v₁ v₂ : Fin d.toNat → ℤ),
        (∀ j, |v₁ j| ≤ (r : ℤ)) ∧ (∀ j, |v₂ j| ≤ (r : ℤ)) ∧
        (z + fun j => (v₁ j : ZMod L)) ∈ B ∧
        (z + fun j => (v₂ j : ZMod L)) ∉ B ∧
        (v₂ = v₁ + Pi.single j₀ 1 ∨ v₁ = v₂ + Pi.single j₀ 1) := by
  intro N
  induction N with
  | zero =>
    intro u_off hsum _ hnot
    have h0 : ∀ j, u_off j = 0 := fun j =>
      Int.natAbs_eq_zero.mp ((Finset.sum_eq_zero_iff.mp hsum) j (Finset.mem_univ j))
    have heq : (z + fun j => (u_off j : ZMod L)) = z := by
      funext j; simp [h0 j]
    exact absurd hz (heq ▸ hnot)
  | succ N ih =>
    intro u_off hsum hu hnot
    have hex : ∃ j₀ ∈ (Finset.univ : Finset (Fin d.toNat)), (u_off j₀).natAbs ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ j : Fin d.toNat, (u_off j).natAbs = 0 := Finset.sum_eq_zero hall
      omega
    obtain ⟨j₀, _, hj₀⟩ := hex
    have hne0 : u_off j₀ ≠ 0 := Int.natAbs_ne_zero.mp hj₀
    let u' : Fin d.toNat → ℤ :=
      Function.update u_off j₀ (if 0 < u_off j₀ then u_off j₀ - 1 else u_off j₀ + 1)
    have hu' : ∀ j, |u' j| ≤ (r : ℤ) := by
      intro j
      by_cases hj : j = j₀
      · subst hj
        simp only [u', Function.update_self]
        have huj := abs_le.mp (hu j)
        rw [abs_le]
        split_ifs <;> omega
      · simpa [u', hj] using hu j
    have hsum' : (∑ j : Fin d.toNat, (u' j).natAbs) = N := by
      have h1 := (Finset.add_sum_erase Finset.univ (fun j => (u' j).natAbs)
        (Finset.mem_univ j₀)).symm
      have h2 := (Finset.add_sum_erase Finset.univ (fun j => (u_off j).natAbs)
        (Finset.mem_univ j₀)).symm
      have herase : ∑ j ∈ Finset.univ.erase j₀, (u' j).natAbs =
          ∑ j ∈ Finset.univ.erase j₀, (u_off j).natAbs :=
        Finset.sum_congr rfl fun j hj => by
          dsimp only [u']
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have hat : (u' j₀).natAbs + 1 = (u_off j₀).natAbs := by
        simp only [u', Function.update_self]
        split_ifs <;> omega
      omega
    have hstep : u_off = u' + Pi.single j₀ 1 ∨ u' = u_off + Pi.single j₀ 1 := by
      by_cases hpos : 0 < u_off j₀
      · left
        funext j
        by_cases hj : j = j₀
        · subst hj; simp [u', hpos]
        · simp [u', hj]
      · right
        funext j
        by_cases hj : j = j₀
        · subst hj; simp [u', hpos]
        · simp [u', hj]
    by_cases hmem : (z + fun j => (u' j : ZMod L)) ∈ B
    · exact ⟨j₀, u', u_off, hu', hu, hmem, hnot, hstep⟩
    · exact ih u' hsum' hu' hmem

open Classical in
private def cutZoneSurfSlice (d : Dim) (L q l : ℕ) [NeZero L]
    (I : Region d L) (S_surf : Finset (Sites d L)) : Region d L :=
  S_surf.biUnion fun c_p =>
    (enlargedCorners d L q 1 c_p).biUnion fun a =>
      Finset.univ.biUnion fun j₀ : Fin d.toNat =>
        (cube q a).filter fun z : Sites d L =>
          ∃ π₀ ∈ planes d I (cube q c_p) j₀,
            ∃ m : ℤ, |m| ≤ ((2 * l : ℕ) : ℤ) ∧ z j₀ = π₀ + (m : ZMod L)

open Classical in
private def cutZoneNvSlice (d : Dim) (L q l : ℕ) [NeZero L]
    (S₁ : Finset (Sites d L)) : Region d L :=
  S₁.biUnion fun c =>
    (enlargedCorners d L q 1 c).biUnion fun b_Y =>
      (enlargedCorners d L q 1 b_Y).biUnion fun a =>
        Finset.univ.biUnion fun j₀ : Fin d.toNat =>
          (cube q a).filter fun z : Sites d L =>
            ∃ π₀ ∈ ({b_Y j₀, b_Y j₀ + ((q - 1 : ℕ) : ZMod L)} : Finset (ZMod L)),
              ∃ m : ℤ, |m| ≤ ((2 * l : ℕ) : ℤ) ∧ z j₀ = π₀ + (m : ZMod L)

open Classical in
private lemma cutZone_subset_slices (D : Grid d L q) (hl : 1 ≤ l) (h2lq : 2 * l ≤ q)
    (hqL : q ≤ L) (_h4lL : 4 * l + 1 < L) {u : Sites d L → Kind}
    (I : Region d L) (S₁ S_surf : Finset (Sites d L))
    (hS₁ : S₁ ⊆ nonVoidCubes d L q u)
    (hcov : Iᶜ ∩ nonVoidZone d L q u ⊆ S₁.biUnion (enlarged d L q))
    (hrim : ∀ x ∈ rim d I ∪ rim d Iᶜ, siteCorner q x ∈ S_surf)
    (v : Sites d L) :
    ((Iᶜ ∩ nonVoidZone d L q u).filter fun z : Sites d L =>
      ¬(fullCell l v (cellIdx l v z) ⊆ Iᶜ ∩ nonVoidZone d L q u)) ⊆
      cutZoneSurfSlice d L q l I S_surf ∪ cutZoneNvSlice d L q l S₁ := by
  let E := Iᶜ
  let Y_zone := nonVoidZone d L q u
  have hlL : l ≤ L := by omega
  have h1L : 1 < L := by omega
  have hone_ne_zero : (1 : ZMod L) ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_zero, ← Nat.cast_one, ZMod.val_natCast_of_lt h1L] at hv
    omega
  intro z hz
  obtain ⟨hz_EY, hnot_sub⟩ := Finset.mem_filter.mp hz
  obtain ⟨w, hw_cell, hw_not⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨u_off, hu_off, hw_eq⟩ :=
    near_of_same_cell l hl hlL v z w (Finset.mem_filter.mp hw_cell).2.symm
  obtain ⟨j₀, v₁, v₂, hv₁, hv₂, hq₁_EY, hq₂_not, hstep⟩ :=
    exists_manhattan_boundary_step (E ∩ Y_zone) z hz_EY (2 * l) _ u_off rfl
      (by simpa [Nat.cast_mul] using hu_off) (hw_eq ▸ hw_not)
  let q₁ : Sites d L := z + fun j => (v₁ j : ZMod L)
  let q₂ : Sites d L := z + fun j => (v₂ j : ZMod L)
  change q₁ ∈ E ∩ Y_zone at hq₁_EY
  change q₂ ∉ E ∩ Y_zone at hq₂_not
  by_cases hq₂_E : q₂ ∈ E
  · refine Finset.mem_union_right _ ?_
    unfold cutZoneNvSlice
    have hq₂_nY : q₂ ∉ Y_zone := fun hY => hq₂_not (Finset.mem_inter.mpr ⟨hq₂_E, hY⟩)
    obtain ⟨c, hc_S₁, hq₁_enl⟩ := Finset.mem_biUnion.mp (hcov hq₁_EY)
    have hc_nv : c ∈ nonVoidCubes d L q u := hS₁ hc_S₁
    have henl_eq : enlarged d L q c = (enlargedCorners d L q 1 c).biUnion (cube q) := by
      simp [enlarged, enlargedCorners]
    rw [henl_eq] at hq₁_enl
    obtain ⟨b', hb'_ec, hq₁_b'⟩ := Finset.mem_biUnion.mp hq₁_enl
    have hb'_cor : b' ∈ corners d L q := (Finset.mem_filter.mp hb'_ec).1
    let b_Y := siteCorner q q₁
    have hb_eq : b_Y = b' := siteCorner_unique_of_mem_cube D.positive D.divides hb'_cor hq₁_b'
    have hb_ec : b_Y ∈ enlargedCorners d L q 1 c := hb_eq ▸ hb'_ec
    have hb_cor : b_Y ∈ corners d L q := hb_eq ▸ hb'_cor
    have hq₁_cube : q₁ ∈ cube q b_Y := hb_eq ▸ hq₁_b'
    have hcube_sub_Y : cube q b_Y ⊆ Y_zone := by
      intro y hy
      refine Finset.mem_biUnion.mpr ⟨c, hc_nv, ?_⟩
      rw [henl_eq]
      exact Finset.mem_biUnion.mpr ⟨b_Y, hb_ec, hy⟩
    have hq₂_ncube : q₂ ∉ cube q b_Y := fun h => hq₂_nY (hcube_sub_Y h)
    have hπ_mem : q₁ j₀ ∈ ({b_Y j₀, b_Y j₀ + ((q - 1 : ℕ) : ZMod L)} : Finset (ZMod L)) := by
      rcases hstep with hpos | hneg
      · have hq₂_step : q₂ = q₁ + (Pi.single j₀ 1 : Sites d L) := by
          funext j; dsimp only [q₁, q₂]
          by_cases hj : j = j₀
          · subst hj; simp [hpos]; ring
          · simp [hpos, hj]
        have hc1 := (cube_out_coord D.positive hqL hq₁_cube j₀).1 (hq₂_step ▸ hq₂_ncube)
        simp [hc1]
      · have hq₂_step : q₂ = q₁ - (Pi.single j₀ 1 : Sites d L) := by
          funext j; dsimp only [q₁, q₂]
          by_cases hj : j = j₀
          · subst hj; simp [hneg]; ring
          · simp [hneg, hj]
        have hc2 := (cube_out_coord D.positive hqL hq₁_cube j₀).2 (hq₂_step ▸ hq₂_ncube)
        simp [hc2]
    have hz_enl : z ∈ (enlargedCorners d L q 1 b_Y).biUnion (cube q) := by
      have h1 : z ∈ enlarged d L q b_Y :=
        mem_enlarged_of_offset hb_cor D.positive D.divides hqL hq₁_cube (-v₁)
          (fun j => by
            rw [Pi.neg_apply, abs_neg]
            exact (hv₁ j).trans (by exact_mod_cast h2lq))
          (by funext j; dsimp only [q₁]; simp)
      simpa [enlarged, enlargedCorners] using h1
    obtain ⟨a, ha_ec, hz_a⟩ := Finset.mem_biUnion.mp hz_enl
    refine Finset.mem_biUnion.mpr ⟨c, hc_S₁,
      Finset.mem_biUnion.mpr ⟨b_Y, hb_ec,
        Finset.mem_biUnion.mpr ⟨a, ha_ec,
          Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀,
            Finset.mem_filter.mpr ⟨hz_a, q₁ j₀, hπ_mem, -v₁ j₀, ?_, ?_⟩⟩⟩⟩⟩
    · rw [abs_neg]; simpa [Nat.cast_mul] using hv₁ j₀
    · dsimp only [q₁]; simp
  · refine Finset.mem_union_left _ ?_
    unfold cutZoneSurfSlice
    have hq₁_E : q₁ ∈ Iᶜ := (Finset.mem_inter.mp hq₁_EY).1
    have hq₂_I : q₂ ∈ I := by simpa [E] using hq₂_E
    have hadj_step : ∀ p : Sites d L, (torusGraph d.toNat L).Adj p (p + (Pi.single j₀ 1 : Sites d L)) := by
      intro p
      refine ⟨fun he => ?_, j₀, Or.inl rfl⟩
      have hj := congrFun he j₀
      simp only [Pi.add_apply, Pi.single_eq_same, left_eq_add] at hj
      exact hone_ne_zero hj
    rcases hstep with hpos | hneg
    · have hq₂_step : q₂ = q₁ + (Pi.single j₀ 1 : Sites d L) := by
        funext j; dsimp only [q₁, q₂]
        by_cases hj : j = j₀
        · subst hj; simp [hpos]; ring
        · simp [hpos, hj]
      have hbd : (q₁, q₂) ∈ boundary d L Iᶜ :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq₁_E, by simpa using hq₂_I⟩,
          hq₂_step ▸ hadj_step q₁⟩
      have hc_p : siteCorner q q₁ ∈ S_surf :=
        hrim q₁ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(q₁, q₂), hbd, rfl⟩))
      have hcp_cor : siteCorner q q₁ ∈ corners d L q := siteCorner_mem_corners D.positive q₁
      have hq₁_cube : q₁ ∈ cube q (siteCorner q q₁) := mem_cube_siteCorner D.positive q₁
      have hpl : q₁ j₀ ∈ planes d I (cube q (siteCorner q q₁)) j₀ := by
        refine Finset.mem_image.mpr ⟨q₁, Finset.mem_filter.mpr ⟨hq₁_cube, ?_⟩, rfl⟩
        have hq₁_nI : q₁ ∉ I := Finset.mem_compl.mp hq₁_E
        rw [← hq₂_step]; tauto
      have hz_enl : z ∈ (enlargedCorners d L q 1 (siteCorner q q₁)).biUnion (cube q) := by
        have h1 : z ∈ enlarged d L q (siteCorner q q₁) :=
          mem_enlarged_of_offset hcp_cor D.positive D.divides hqL hq₁_cube (-v₁)
            (fun j => by
              rw [Pi.neg_apply, abs_neg]
              exact (hv₁ j).trans (by exact_mod_cast h2lq))
            (by funext j; dsimp only [q₁]; simp)
        simpa [enlarged, enlargedCorners] using h1
      obtain ⟨a, ha_ec, hz_a⟩ := Finset.mem_biUnion.mp hz_enl
      refine Finset.mem_biUnion.mpr ⟨siteCorner q q₁, hc_p,
        Finset.mem_biUnion.mpr ⟨a, ha_ec,
          Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀,
            Finset.mem_filter.mpr ⟨hz_a, q₁ j₀, hpl, -v₁ j₀, ?_, ?_⟩⟩⟩⟩
      · rw [abs_neg]; simpa [Nat.cast_mul] using hv₁ j₀
      · dsimp only [q₁]; simp
    · have hq₁_step : q₁ = q₂ + (Pi.single j₀ 1 : Sites d L) := by
        funext j; dsimp only [q₁, q₂]
        by_cases hj : j = j₀
        · subst hj; simp [hneg]; ring
        · simp [hneg, hj]
      have hbd : (q₂, q₁) ∈ boundary d L I :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq₂_I, hq₁_E⟩,
          hq₁_step ▸ hadj_step q₂⟩
      have hc_p : siteCorner q q₂ ∈ S_surf :=
        hrim q₂ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(q₂, q₁), hbd, rfl⟩))
      have hcp_cor : siteCorner q q₂ ∈ corners d L q := siteCorner_mem_corners D.positive q₂
      have hq₂_cube : q₂ ∈ cube q (siteCorner q q₂) := mem_cube_siteCorner D.positive q₂
      have hpl : q₂ j₀ ∈ planes d I (cube q (siteCorner q q₂)) j₀ := by
        refine Finset.mem_image.mpr ⟨q₂, Finset.mem_filter.mpr ⟨hq₂_cube, ?_⟩, rfl⟩
        have hq₁_nI : q₁ ∉ I := Finset.mem_compl.mp hq₁_E
        rw [← hq₁_step]; tauto
      have hz_enl : z ∈ (enlargedCorners d L q 1 (siteCorner q q₂)).biUnion (cube q) := by
        have h1 : z ∈ enlarged d L q (siteCorner q q₂) :=
          mem_enlarged_of_offset hcp_cor D.positive D.divides hqL hq₂_cube (-v₂)
            (fun j => by
              rw [Pi.neg_apply, abs_neg]
              exact (hv₂ j).trans (by exact_mod_cast h2lq))
            (by funext j; dsimp only [q₂]; simp)
        simpa [enlarged, enlargedCorners] using h1
      obtain ⟨a, ha_ec, hz_a⟩ := Finset.mem_biUnion.mp hz_enl
      refine Finset.mem_biUnion.mpr ⟨siteCorner q q₂, hc_p,
        Finset.mem_biUnion.mpr ⟨a, ha_ec,
          Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀,
            Finset.mem_filter.mpr ⟨hz_a, q₂ j₀, hpl, -v₂ j₀, ?_, ?_⟩⟩⟩⟩
      · rw [abs_neg]; simpa [Nat.cast_mul] using hv₂ j₀
      · dsimp only [q₂]; simp

open Classical in
private lemma cutZone_card_le (D : Grid d L q) (hl : 1 ≤ l) (h2lq : 2 * l ≤ q)
    (hqL : q ≤ L) (h4lL : 4 * l + 1 < L)
    {A : ℝ} (hA : 0 ≤ A) {u : Sites d L → Kind}
    (I : Region d L) (S₁ S_surf : Finset (Sites d L))
    (hS₁ : S₁ ⊆ nonVoidCubes d L q u)
    (hcov : Iᶜ ∩ nonVoidZone d L q u ⊆ S₁.biUnion (enlarged d L q))
    (hS_surf : S_surf ⊆ corners d L q)
    (hrim : ∀ x ∈ rim d I ∪ rim d Iᶜ, siteCorner q x ∈ S_surf)
    (hplanes : ∀ z ∈ S_surf, ∀ j, ((planes d I (cube q z) j).card : ℝ) ≤ A)
    (v : Sites d L) :
    (((Iᶜ ∩ nonVoidZone d L q u).filter fun z : Sites d L =>
        ¬(fullCell l v (cellIdx l v z) ⊆ Iᶜ ∩ nonVoidZone d L q u)).card : ℝ) ≤
      (3 ^ d.toNat * 3 ^ d.toNat * (d.toNat : ℝ) * 10) *
        (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S₁.card : ℝ) +
      (3 ^ d.toNat * (d.toNat : ℝ) * 5) *
        A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ) := by
  have hsub := cutZone_subset_slices D hl h2lq hqL h4lL I S₁ S_surf hS₁ hcov hrim v
  have h5l : ((2 * (2 * l) + 1 : ℕ) : ℝ) ≤ 5 * (l : ℝ) := by
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    push_cast; linarith
  have hZ_surf_le :
      ((cutZoneSurfSlice d L q l I S_surf).card : ℝ) ≤
        (3 ^ d.toNat * (d.toNat : ℝ) * 5) *
          A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ) := by
    have hnat : (cutZoneSurfSlice d L q l I S_surf).card ≤
        ∑ c_p ∈ S_surf, 3 ^ d.toNat *
          ∑ j₀ : Fin d.toNat,
            (planes d I (cube q c_p) j₀).card * (2 * (2 * l) + 1) * q ^ (d.toNat - 1) := by
      unfold cutZoneSurfSlice
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c_p hc_p => ?_)
      refine Finset.card_biUnion_le.trans ?_
      have hec : (enlargedCorners d L q 1 c_p).card ≤ 3 ^ d.toNat := by
        simpa using enlargedCorners_card_le D.positive D.divides 1 (hS_surf hc_p)
      calc
        ∑ a ∈ enlargedCorners d L q 1 c_p,
            (Finset.univ.biUnion fun j₀ : Fin d.toNat =>
              (cube q a).filter fun z : Sites d L =>
                ∃ π₀ ∈ planes d I (cube q c_p) j₀,
                  ∃ m : ℤ, |m| ≤ ((2 * l : ℕ) : ℤ) ∧ z j₀ = π₀ + (m : ZMod L)).card
          ≤ ∑ _a ∈ enlargedCorners d L q 1 c_p,
              ∑ j₀ : Fin d.toNat,
                (planes d I (cube q c_p) j₀).card * (2 * (2 * l) + 1) * q ^ (d.toNat - 1) :=
            Finset.sum_le_sum fun a _ => Finset.card_biUnion_le.trans
              (Finset.sum_le_sum fun j₀ _ =>
                thick_plane_slice_card_le q (2 * l) a j₀ (planes d I (cube q c_p) j₀))
        _ = (enlargedCorners d L q 1 c_p).card *
              ∑ j₀ : Fin d.toNat,
                (planes d I (cube q c_p) j₀).card * (2 * (2 * l) + 1) * q ^ (d.toNat - 1) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 3 ^ d.toNat *
              ∑ j₀ : Fin d.toNat,
                (planes d I (cube q c_p) j₀).card * (2 * (2 * l) + 1) * q ^ (d.toNat - 1) :=
            Nat.mul_le_mul_right _ hec
    calc
      ((cutZoneSurfSlice d L q l I S_surf).card : ℝ)
        ≤ ∑ c_p ∈ S_surf, (3 : ℝ) ^ d.toNat *
            ∑ j₀ : Fin d.toNat,
              ((planes d I (cube q c_p) j₀).card : ℝ) *
                ((2 * (2 * l) + 1 : ℕ) : ℝ) * (q : ℝ) ^ (d.toNat - 1) := by
          exact_mod_cast hnat
      _ ≤ ∑ _c_p ∈ S_surf, (3 : ℝ) ^ d.toNat *
            ∑ _j₀ : Fin d.toNat, A * (5 * (l : ℝ)) * (q : ℝ) ^ (d.toNat - 1) := by
          refine Finset.sum_le_sum fun c_p hc_p =>
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j₀ _ => ?_)
              (pow_nonneg (by norm_num) _)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hplanes c_p hc_p j₀) h5l (Nat.cast_nonneg _) hA)
            (pow_nonneg (Nat.cast_nonneg q) _)
      _ = (3 ^ d.toNat * (d.toNat : ℝ) * 5) *
            A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hZ_nv_le :
      ((cutZoneNvSlice d L q l S₁).card : ℝ) ≤
        (3 ^ d.toNat * 3 ^ d.toNat * (d.toNat : ℝ) * 10) *
          (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S₁.card : ℝ) := by
    have hnat : (cutZoneNvSlice d L q l S₁).card ≤
        S₁.card * (3 ^ d.toNat * (3 ^ d.toNat *
          (d.toNat * (2 * (2 * (2 * l) + 1) * q ^ (d.toNat - 1))))) := by
      unfold cutZoneNvSlice
      calc
        (cutZoneNvSlice d L q l S₁).card ≤ ∑ c ∈ S₁,
            ((enlargedCorners d L q 1 c).biUnion fun b_Y =>
              (enlargedCorners d L q 1 b_Y).biUnion fun a =>
                Finset.univ.biUnion fun j₀ : Fin d.toNat =>
                  (cube q a).filter fun z : Sites d L =>
                    ∃ π₀ ∈ ({b_Y j₀, b_Y j₀ + ((q - 1 : ℕ) : ZMod L)} : Finset (ZMod L)),
                      ∃ m : ℤ, |m| ≤ ((2 * l : ℕ) : ℤ) ∧ z j₀ = π₀ + (m : ZMod L)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ S₁, 3 ^ d.toNat * (3 ^ d.toNat *
              (d.toNat * (2 * (2 * (2 * l) + 1) * q ^ (d.toNat - 1)))) := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hc_cor : c ∈ corners d L q := (Finset.mem_filter.mp (hS₁ hc)).1
          have hec_c : (enlargedCorners d L q 1 c).card ≤ 3 ^ d.toNat := by
            simpa using enlargedCorners_card_le D.positive D.divides 1 hc_cor
          refine Finset.card_biUnion_le.trans ?_
          calc
            ∑ b_Y ∈ enlargedCorners d L q 1 c,
                ((enlargedCorners d L q 1 b_Y).biUnion fun a =>
                  Finset.univ.biUnion fun j₀ : Fin d.toNat =>
                    (cube q a).filter fun z : Sites d L =>
                      ∃ π₀ ∈ ({b_Y j₀, b_Y j₀ + ((q - 1 : ℕ) : ZMod L)} : Finset (ZMod L)),
                        ∃ m : ℤ, |m| ≤ ((2 * l : ℕ) : ℤ) ∧ z j₀ = π₀ + (m : ZMod L)).card
              ≤ ∑ _b_Y ∈ enlargedCorners d L q 1 c,
                  3 ^ d.toNat * (d.toNat * (2 * (2 * (2 * l) + 1) * q ^ (d.toNat - 1))) := by
                refine Finset.sum_le_sum fun b_Y hb_Y => ?_
                have hb_cor : b_Y ∈ corners d L q := (Finset.mem_filter.mp hb_Y).1
                have hec_b : (enlargedCorners d L q 1 b_Y).card ≤ 3 ^ d.toNat := by
                  simpa using enlargedCorners_card_le D.positive D.divides 1 hb_cor
                refine Finset.card_biUnion_le.trans ?_
                calc
                  ∑ a ∈ enlargedCorners d L q 1 b_Y,
                      (Finset.univ.biUnion fun j₀ : Fin d.toNat =>
                        (cube q a).filter fun z : Sites d L =>
                          ∃ π₀ ∈ ({b_Y j₀, b_Y j₀ + ((q - 1 : ℕ) : ZMod L)} : Finset (ZMod L)),
                            ∃ m : ℤ, |m| ≤ ((2 * l : ℕ) : ℤ) ∧ z j₀ = π₀ + (m : ZMod L)).card
                    ≤ ∑ _a ∈ enlargedCorners d L q 1 b_Y,
                        d.toNat * (2 * (2 * (2 * l) + 1) * q ^ (d.toNat - 1)) := by
                      refine Finset.sum_le_sum fun a _ => Finset.card_biUnion_le.trans ?_
                      calc
                        ∑ j₀ : Fin d.toNat,
                            ((cube q a).filter fun z : Sites d L =>
                              ∃ π₀ ∈ ({b_Y j₀, b_Y j₀ + ((q - 1 : ℕ) : ZMod L)} : Finset (ZMod L)),
                                ∃ m : ℤ, |m| ≤ ((2 * l : ℕ) : ℤ) ∧ z j₀ = π₀ + (m : ZMod L)).card
                          ≤ ∑ _j₀ : Fin d.toNat,
                              2 * (2 * (2 * l) + 1) * q ^ (d.toNat - 1) := by
                            refine Finset.sum_le_sum fun j₀ _ => ?_
                            refine (thick_plane_slice_card_le q (2 * l) a j₀ _).trans ?_
                            exact Nat.mul_le_mul_right _
                              (Nat.mul_le_mul_right _ (Finset.card_insert_le _ _))
                        _ = d.toNat * (2 * (2 * (2 * l) + 1) * q ^ (d.toNat - 1)) := by
                            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
                  _ = (enlargedCorners d L q 1 b_Y).card *
                        (d.toNat * (2 * (2 * (2 * l) + 1) * q ^ (d.toNat - 1))) := by
                      rw [Finset.sum_const, smul_eq_mul]
                  _ ≤ 3 ^ d.toNat * (d.toNat * (2 * (2 * (2 * l) + 1) * q ^ (d.toNat - 1))) :=
                      Nat.mul_le_mul_right _ hec_b
            _ = (enlargedCorners d L q 1 c).card *
                  (3 ^ d.toNat * (d.toNat * (2 * (2 * (2 * l) + 1) * q ^ (d.toNat - 1)))) := by
                rw [Finset.sum_const, smul_eq_mul]
            _ ≤ 3 ^ d.toNat *
                  (3 ^ d.toNat * (d.toNat * (2 * (2 * (2 * l) + 1) * q ^ (d.toNat - 1)))) :=
                Nat.mul_le_mul_right _ hec_c
        _ = S₁.card * (3 ^ d.toNat * (3 ^ d.toNat *
              (d.toNat * (2 * (2 * (2 * l) + 1) * q ^ (d.toNat - 1))))) := by
          rw [Finset.sum_const, smul_eq_mul]
    have hreal : ((cutZoneNvSlice d L q l S₁).card : ℝ) ≤
        (S₁.card : ℝ) * ((3 : ℝ) ^ d.toNat * ((3 : ℝ) ^ d.toNat *
          ((d.toNat : ℝ) * (2 * ((2 * (2 * l) + 1 : ℕ) : ℝ) * (q : ℝ) ^ (d.toNat - 1))))) := by
      exact_mod_cast hnat
    have hZ_nv_step :
        (S₁.card : ℝ) * ((3 : ℝ) ^ d.toNat * ((3 : ℝ) ^ d.toNat *
          ((d.toNat : ℝ) * (2 * ((2 * (2 * l) + 1 : ℕ) : ℝ) * (q : ℝ) ^ (d.toNat - 1))))) ≤
        (S₁.card : ℝ) * ((3 : ℝ) ^ d.toNat * ((3 : ℝ) ^ d.toNat *
          ((d.toNat : ℝ) * (2 * (5 * (l : ℝ)) * (q : ℝ) ^ (d.toNat - 1))))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h5l zero_le_two)
                (pow_nonneg (Nat.cast_nonneg q) _))
              (Nat.cast_nonneg _))
            (pow_nonneg (by norm_num) _))
          (pow_nonneg (by norm_num) _))
        (Nat.cast_nonneg _)
    exact (hreal.trans hZ_nv_step).trans (le_of_eq (by ring))
  have hcard_u :
      (((Iᶜ ∩ nonVoidZone d L q u).filter fun z : Sites d L =>
          ¬(fullCell l v (cellIdx l v z) ⊆ Iᶜ ∩ nonVoidZone d L q u)).card : ℝ) ≤
        ((cutZoneSurfSlice d L q l I S_surf).card : ℝ) +
          ((cutZoneNvSlice d L q l S₁).card : ℝ) := by
    exact_mod_cast ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
  linarith only [hcard_u, hZ_surf_le, hZ_nv_le]

private lemma fullCell_subset_latBox (hl : 1 ≤ l) (hlL : l ≤ L) (v : Sites d L) {i : Sites d L}
    (hne : (fullCell l v i).Nonempty) :
    ∃ c : Fin d.toNat → ℤ,
      fullCell l v i ⊆ (latBox c (fun _ => 4 * l + 1)).image (BallTrial.toTorus L) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀_idx : cellIdx l v x₀ = i := (Finset.mem_filter.mp hx₀).2
  let c : Fin d.toNat → ℤ := fun j => ((x₀ j).val : ℤ) - 2 * (l : ℤ)
  refine ⟨c, fun y hy => ?_⟩
  have hsame : cellIdx l v x₀ = cellIdx l v y := hx₀_idx.trans (Finset.mem_filter.mp hy).2.symm
  obtain ⟨u_off, hu_off, hy_eq⟩ := near_of_same_cell l hl hlL v x₀ y hsame
  let z_Z : Fin d.toNat → ℤ := fun j => ((x₀ j).val : ℤ) + u_off j
  refine Finset.mem_image.mpr ⟨z_Z, ?_, ?_⟩
  · rw [ExDensity.mem_latBox]
    intro j
    have huj := abs_le.mp (hu_off j)
    dsimp only [c, z_Z]
    omega
  · funext j
    simp only [BallTrial.toTorus, z_Z]
    rw [hy_eq, Pi.add_apply, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma singlets_fullCell_sum_readWave (hN : 2 ≤ N_read)
    (v : Sites d L) (Y_zone : Region d L) {i : Sites d L}
    (hi : isReadCell d L l v Y_zone i) (f : Wave d L) :
    ∑ s : Sites d L → ZMod N_read,
      singlets d (fullCell l v i) (readWave d L l N_read v Y_zone s f) =
    singlets d (fullCell l v i) f := by
  have hs_each : ∀ s : Sites d L → ZMod N_read,
      singlets d (fullCell l v i) (readWave d L l N_read v Y_zone s f) =
        d.toReal * ((fullCell l v i).card : ℝ) *
          (⟪selCellOp d L l v Y_zone i (readAmp d L l N_read v Y_zone s f),
            readAmp d L l N_read v Y_zone s f⟫_ℂ).re := by
    intro s
    unfold readWave
    rw [singlets_fullCell_eq_selCellOp hi, ← inner_conj_symm, Complex.conj_re]
  simp_rw [hs_each, ← Finset.mul_sum]
  have hcomm := congrArg Complex.re
    (sum_inner_meas_comm (N := N_read) hN (selCellOp_selfAdjoint (l := l) v Y_zone)
      (S := selCellOp d L l v Y_zone i)
      (fun j => selCellOp_comm (l := l) v Y_zone i j) (cplx f))
  rw [Complex.re_sum] at hcomm
  unfold readAmp
  rw [hcomm, ← inner_conj_symm, Complex.conj_re, ← singlets_fullCell_eq_selCellOp hi]
  unfold singlets
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Crossover.qf_singletMat, Crossover.sngl]
  refine Finset.sum_congr rfl fun η _ => ?_
  split_ifs
  · congr 2
    change ‖((f (swapAt e.1 e.2 η) : ℝ) : ℂ) - ((f η : ℝ) : ℂ)‖ = _
    rw [← Complex.ofReal_sub, Complex.norm_real]
  · rfl

/-- **Step 1 of Proposition 4.6 (Unconditional exterior exchange lower bound):**
For any real wave `f : Wave d L`, exterior region `Iᶜ`, non-void cubes `S₁ ⊆ nonVoidCubes d L q u`
covering `Iᶜ ∩ nonVoidZone d L q u`, and surface cubes `S_surf ⊆ corners d L q` covering
`rim d I ∪ rim d Iᶜ` with plane bound `A`, the exterior exchange energy
`exchangeDensity d.toNat * Iᶜ.card * nsq f - singlets d Iᶜ f` is bounded below by
`labelMean ... (exchangeDensity d.toNat * |Ω_{v,s} ∩ Iᶜ|)` minus `C₁` times the non-void, wall,
selective-reading, and cut-cell errors on `S₁` and `S_surf`, minus the `4 d L^{d-1} ‖f‖²` torus cut. -/
theorem exterior_exchange_step1 (d : Dim) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (L q l N_read : ℕ) [NeZero L] [NeZero N_read] (_D : Grid d L q)
        {τ₀ A : ℝ} {u : Sites d L → Kind},
        2 ≤ N_read → 1 ≤ l → 2 * l ≤ q → q ≤ L → 4 * l + 1 < L →
        0 ≤ τ₀ → 0 ≤ A →
        ∀ (I : Region d L) (S₁ S_surf : Finset (Sites d L)),
        S₁ ⊆ nonVoidCubes d L q u →
        Iᶜ ∩ nonVoidZone d L q u ⊆ S₁.biUnion (enlarged d L q) →
        S_surf ⊆ corners d L q →
        (∀ x ∈ rim d I ∪ rim d Iᶜ, siteCorner q x ∈ S_surf) →
        (∀ z ∈ S_surf, ∀ j, ((planes d I (cube q z) j).card : ℝ) ≤ A) →
        ∀ (f : Wave d L),
        labelMean d L l N_read (unifSiteLaw d L) (nonVoidZone d L q u) f
          (fun v s _ => exchangeDensity d.toNat *
            (((lowExchangeRegion d L l N_read τ₀ v (nonVoidZone d L q u) s) ∩ Iᶜ).card : ℝ)) -
          C₁ * ((τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) *
            (q : ℝ) ^ d.toNat * (S₁.card : ℝ) +
            A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ)) * nsq f -
          4 * d.toReal * (L : ℝ) ^ (d.toNat - 1) * nsq f ≤
        exchangeDensity d.toNat * (Iᶜ.card : ℝ) * nsq f - singlets d Iᶜ f := by
  have hd_pos := Sec1.dim_toReal_pos d
  have ha_pos := Sec1.exchangeDensity_pos d
  let C_nv : ℝ := 13 * d.toReal * (3 : ℝ) ^ d.toNat +
    3 * (3 : ℝ) ^ d.toNat * (2 * (d.toNat : ℝ)) +
    d.toReal * ((3 : ℝ) ^ d.toNat * (3 : ℝ) ^ d.toNat * (d.toNat : ℝ) * 10)
  let C_sf : ℝ := 2 * (d.toNat : ℝ) +
    d.toReal * ((3 : ℝ) ^ d.toNat * (d.toNat : ℝ) * 5)
  refine ⟨max C_nv C_sf, by positivity, ?_⟩
  intro L q l N_read _ _ D τ₀ A u hN hl h2lq hqL h4lL hτ₀ hA
    I S₁ S_surf hS₁ hcov hS_surf hrim hplanes f
  let E := Iᶜ
  let Y_zone := nonVoidZone d L q u
  let a_ex := exchangeDensity d.toNat
  have hlL : l ≤ L := by omega
  have h2lL : 2 * l ≤ L := by omega
  have ha_div_le : a_ex / (2 * d.toReal) ≤ 1 := by
    dsimp only [a_ex]
    rw [dim_toReal_eq_nat]
    exact exchangeDensity_div_two_mul_le_one d.toNat
  -- Volume and boundary bounds on `E ∩ Y_zone` and `S₁.biUnion (enlarged d L q)`
  let U₁ : Region d L := S₁.biUnion (enlarged d L q)
  have hU₁_sub_Y : U₁ ⊆ Y_zone := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨c, hc, hxc⟩
    exact Finset.mem_biUnion.mpr ⟨c, hS₁ hc, hxc⟩
  have hEY_card_le : ((E ∩ Y_zone).card : ℝ) ≤ (3 : ℝ) ^ d.toNat * (q : ℝ) ^ d.toNat * (S₁.card : ℝ) := by
    have hnat : (E ∩ Y_zone).card ≤ S₁.card * (3 * q) ^ d.toNat := by
      calc
        (E ∩ Y_zone).card ≤ U₁.card := Finset.card_le_card hcov
        _ ≤ ∑ c ∈ S₁, (enlarged d L q c).card := Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ S₁, (3 * q) ^ d.toNat :=
            Finset.sum_le_sum fun c hc =>
              enlarged_card_le D.positive D.divides (Finset.mem_filter.mp (hS₁ hc)).1
        _ = S₁.card * (3 * q) ^ d.toNat := by rw [Finset.sum_const, smul_eq_mul]
    have hr : ((E ∩ Y_zone).card : ℝ) ≤ (S₁.card : ℝ) * (3 * (q : ℝ)) ^ d.toNat := by
      exact_mod_cast hnat
    linarith [show (S₁.card : ℝ) * (3 * (q : ℝ)) ^ d.toNat =
      (3 : ℝ) ^ d.toNat * (q : ℝ) ^ d.toNat * (S₁.card : ℝ) by rw [mul_pow]; ring]
  have hU₁_bd_le : ((boundary d L U₁).card : ℝ) ≤
      ((3 : ℝ) ^ d.toNat * (2 * (d.toNat : ℝ))) * ((l : ℝ) / (q : ℝ)) *
        (q : ℝ) ^ d.toNat * (S₁.card : ℝ) := by
    have hnat : (boundary d L U₁).card ≤
        S₁.card * (3 ^ d.toNat * (2 * d.toNat * q ^ (d.toNat - 1))) := by
      calc
        (boundary d L U₁).card ≤ ∑ c ∈ S₁, (boundary d L (enlarged d L q c)).card :=
          boundary_biUnion_card_le _ _
        _ ≤ ∑ _c ∈ S₁, 3 ^ d.toNat * (2 * d.toNat * q ^ (d.toNat - 1)) :=
          Finset.sum_le_sum fun c hc =>
            enlarged_boundary_card_le D.positive D.divides hqL
              (Finset.mem_filter.mp (hS₁ hc)).1
        _ = S₁.card * (3 ^ d.toNat * (2 * d.toNat * q ^ (d.toNat - 1))) := by
          rw [Finset.sum_const, smul_eq_mul]
    have hr : ((boundary d L U₁).card : ℝ) ≤
        ((3 : ℝ) ^ d.toNat * (2 * (d.toNat : ℝ))) *
          (q : ℝ) ^ (d.toNat - 1) * (S₁.card : ℝ) := by
      have h1 : ((boundary d L U₁).card : ℝ) ≤
          (S₁.card : ℝ) * ((3 : ℝ) ^ d.toNat * (2 * (d.toNat : ℝ) * (q : ℝ) ^ (d.toNat - 1))) := by
        exact_mod_cast hnat
      linarith
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast D.positive
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have hq_pow : (q : ℝ) ^ d.toNat = (q : ℝ) * (q : ℝ) ^ (d.toNat - 1) := by
      have hd1 : 1 ≤ d.toNat := by have := dim_two_le d; omega
      rw [← pow_succ', Nat.sub_add_cancel hd1]
    have hql : (q : ℝ) ^ (d.toNat - 1) ≤ ((l : ℝ) / (q : ℝ)) * (q : ℝ) ^ d.toNat := by
      rw [hq_pow]
      have heq : ((l : ℝ) / (q : ℝ)) * ((q : ℝ) * (q : ℝ) ^ (d.toNat - 1)) =
          (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) := by field_simp [hq_pos.ne']
      rw [heq]
      exact le_mul_of_one_le_left (by positivity) hl1
    exact hr.trans (by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hql (show 0 ≤ (3 : ℝ) ^ d.toNat * (2 * (d.toNat : ℝ)) by positivity))
        (Nat.cast_nonneg S₁.card)
      linarith)
  have hE_bd_le : ((boundary d L E).card : ℝ) ≤
      2 * (d.toNat : ℝ) * A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ) := by
    have h1 := surface_boundary_card_le D.positive hA I S_surf hrim hplanes
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    calc
      ((boundary d L E).card : ℝ)
        ≤ 2 * (d.toNat : ℝ) * A * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ) := h1
      _ = 1 * (2 * (d.toNat : ℝ) * A * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ)) := by ring
      _ ≤ (l : ℝ) * (2 * (d.toNat : ℝ) * A * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hl1 (by positivity)
      _ = 2 * (d.toNat : ℝ) * A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ) := by ring
  have hEsdiff_bd_le : ((boundary d L (E \ Y_zone)).card : ℝ) ≤
      ((boundary d L E).card : ℝ) + ((boundary d L U₁).card : ℝ) := by
    have hsub : boundary d L (E \ Y_zone) ⊆
        boundary d L E ∪ (boundary d L U₁).image Prod.swap := by
      intro e he
      obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp he
      obtain ⟨hx_sd, hy_nsd⟩ := Finset.mem_product.mp hprod
      obtain ⟨hx_E, hx_nY⟩ := Finset.mem_sdiff.mp hx_sd
      have hy_not : e.2 ∉ E \ Y_zone := Finset.mem_compl.mp hy_nsd
      by_cases hy_E : e.2 ∈ E
      · refine Finset.mem_union_right _ ?_
        have hy_Y : e.2 ∈ Y_zone := by_contra fun hn => hy_not (Finset.mem_sdiff.mpr ⟨hy_E, hn⟩)
        have hy_U₁ : e.2 ∈ U₁ := hcov (Finset.mem_inter.mpr ⟨hy_E, hy_Y⟩)
        have hx_nU₁ : e.1 ∉ U₁ := fun h => hx_nY (hU₁_sub_Y h)
        exact Finset.mem_image.mpr ⟨(e.2, e.1),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy_U₁, Finset.mem_compl.mpr hx_nU₁⟩,
            hadj.symm⟩, by cases e; rfl⟩
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx_E, Finset.mem_compl.mpr hy_E⟩, hadj⟩)
    have hnat : (boundary d L (E \ Y_zone)).card ≤
        (boundary d L E).card + (boundary d L U₁).card :=
      ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
        (Nat.add_le_add_left Finset.card_image_le _)
    exact_mod_cast hnat
  -- Fixed-shift `v` bound on `a_ex * |E| * nsq f - singlets d E f`
  have hper_v : ∀ v : Sites d L,
      (∑ s : Sites d L → ZMod N_read,
        ∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω *
          (a_ex * (((lowExchangeRegion d L l N_read τ₀ v Y_zone s) ∩ E).card : ℝ))
          ∂allMeasure (Sites d L) (Sites d L)) ≤
      (a_ex * (E.card : ℝ) * nsq f - singlets d E f) +
        (((boundary d L E).card : ℝ) + 3 * ((boundary d L U₁).card : ℝ) +
          (3 / 2) * ((wallBondsFrom d L l v (E ∩ Y_zone)).card : ℝ) +
          d.toReal * ((((E ∩ Y_zone).filter fun z =>
            ¬(fullCell l v (cellIdx l v z) ⊆ E ∩ Y_zone)).card : ℝ)) +
          d.toReal * (τ₀ + 13 / (N_read : ℝ)) * ((E ∩ Y_zone).card : ℝ) +
          4 * d.toReal * (L : ℝ) ^ (d.toNat - 1)) * nsq f := by
    intro v
    let cutZone := (E ∩ Y_zone).filter fun z => ¬(fullCell l v (cellIdx l v z) ⊆ E ∩ Y_zone)
    let goodCells := Finset.univ.filter fun i : Sites d L =>
      (fullCell l v i).Nonempty ∧ fullCell l v i ⊆ E ∩ Y_zone
    have hgood_read : ∀ i ∈ goodCells, isReadCell d L l v Y_zone i := by
      intro i hi
      obtain ⟨hne, hsub_EY⟩ := (Finset.mem_filter.mp hi).2
      exact ⟨hne, hsub_EY.trans Finset.inter_subset_right⟩
    have hgood_disj : (goodCells : Set (Sites d L)).PairwiseDisjoint (fullCell l v) := by
      intro i₁ _ i₂ _ hne
      change Disjoint (fullCell l v i₁) (fullCell l v i₂)
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
    -- Exact cardinality partition of `E`
    have hEY_part : E ∩ Y_zone = cutZone ∪ goodCells.biUnion (fullCell l v) := by
      ext z
      simp only [cutZone, goodCells, Finset.mem_union, Finset.mem_filter,
        Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · intro hz
        by_cases hsub_c : fullCell l v (cellIdx l v z) ⊆ E ∩ Y_zone
        · exact Or.inr ⟨cellIdx l v z,
            ⟨⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl⟩⟩, hsub_c⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl⟩⟩
        · exact Or.inl ⟨hz, hsub_c⟩
      · rintro (⟨hz, _⟩ | ⟨i, ⟨_, hsub_c⟩, hzi⟩)
        · exact hz
        · exact hsub_c hzi
    have hcut_disj : Disjoint cutZone (goodCells.biUnion (fullCell l v)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨i, hi, hzi⟩ := Finset.mem_biUnion.mp hz2
      have heq : cellIdx l v z = i := (Finset.mem_filter.mp hzi).2
      exact (Finset.mem_filter.mp hz1).2 (heq ▸ (Finset.mem_filter.mp hi).2.2)
    have hE_card_eq : (E.card : ℝ) =
        ((E \ Y_zone).card : ℝ) + (cutZone.card : ℝ) +
          ∑ i ∈ goodCells, ((fullCell l v i).card : ℝ) := by
      have h1 : E.card = (E \ Y_zone).card + (E ∩ Y_zone).card := by
        rw [add_comm, Finset.card_inter_add_card_sdiff]
      have h2 : (E ∩ Y_zone).card = cutZone.card + ∑ i ∈ goodCells, (fullCell l v i).card := by
        rw [hEY_part, Finset.card_union_of_disjoint hcut_disj,
          Finset.card_biUnion hgood_disj]
      rw [h1, h2]
      push_cast; ring
    have hsum_good_le : ∑ i ∈ goodCells, ((fullCell l v i).card : ℝ) ≤ ((E ∩ Y_zone).card : ℝ) := by
      have h2 : (E ∩ Y_zone).card = cutZone.card + ∑ i ∈ goodCells, (fullCell l v i).card := by
        rw [hEY_part, Finset.card_union_of_disjoint hcut_disj,
          Finset.card_biUnion hgood_disj]
      have hr : ((E ∩ Y_zone).card : ℝ) =
          (cutZone.card : ℝ) + ∑ i ∈ goodCells, ((fullCell l v i).card : ℝ) := by
        rw [h2]; push_cast; rfl
      have hc_nn : (0 : ℝ) ≤ (cutZone.card : ℝ) := Nat.cast_nonneg cutZone.card
      linarith only [hr, hc_nn]
    -- Good-cell boundaries are pairwise disjoint subsets of `wallBondsFrom d L l v (E ∩ Y_zone)`
    have hgood_bd_sum :
        ∑ i ∈ goodCells, ((boundary d L (fullCell l v i)).card : ℝ) ≤
          ((wallBondsFrom d L l v (E ∩ Y_zone)).card : ℝ) := by
      have hbd_disj :
          (goodCells : Set (Sites d L)).PairwiseDisjoint
            (fun i => boundary d L (fullCell l v i)) := by
        intro i₁ _ i₂ _ hne
        change Disjoint (boundary d L (fullCell l v i₁)) (boundary d L (fullCell l v i₂))
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        have hx₁ := (Finset.mem_product.mp (Finset.mem_filter.mp he₁).1).1
        have hx₂ := (Finset.mem_product.mp (Finset.mem_filter.mp he₂).1).1
        exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
      have hbd_sub :
          goodCells.biUnion (fun i => boundary d L (fullCell l v i)) ⊆
            wallBondsFrom d L l v (E ∩ Y_zone) := by
        intro e he
        obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp he
        obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp hei
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hprod
        have hx_EY : e.1 ∈ E ∩ Y_zone := (Finset.mem_filter.mp hi).2.2 hx
        have hxi : cellIdx l v e.1 = i := (Finset.mem_filter.mp hx).2
        have hyi : cellIdx l v e.2 ≠ i := fun h =>
          (Finset.mem_compl.mp hy) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hx_EY, Finset.mem_univ _⟩, hadj, by rw [hxi]; exact hyi.symm⟩
      have hnat : ∑ i ∈ goodCells, (boundary d L (fullCell l v i)).card ≤
          (wallBondsFrom d L l v (E ∩ Y_zone)).card := by
        rw [← Finset.card_biUnion hbd_disj]
        exact Finset.card_le_card hbd_sub
      exact_mod_cast hnat
    -- 5-way bond decomposition of `singlets d E f`
    have hsing_decomp :
        singlets d E f ≤
          singlets d (E \ Y_zone) f +
            (2 * ((boundary d L U₁).card : ℝ) +
              (1 / 2) * ((wallBondsFrom d L l v (E ∩ Y_zone)).card : ℝ) +
              d.toReal * (cutZone.card : ℝ)) * nsq f +
            ∑ i ∈ goodCells, singlets d (fullCell l v i) f := by
      -- Partition `bonds d L E`
      let B_sdiff := bonds d L (E \ Y_zone)
      let B_cross := (bonds d L E).filter fun e =>
        (e.1 ∈ E \ Y_zone ∧ e.2 ∈ E ∩ Y_zone) ∨ (e.1 ∈ E ∩ Y_zone ∧ e.2 ∈ E \ Y_zone)
      let B_wall := (bonds d L E).filter fun e =>
        e.1 ∈ E ∩ Y_zone ∧ e.2 ∈ E ∩ Y_zone ∧ cellIdx l v e.1 ≠ cellIdx l v e.2
      let B_cut := (bonds d L E).filter fun e =>
        e.1 ∈ cutZone ∧ e.2 ∈ E ∩ Y_zone ∧ cellIdx l v e.1 = cellIdx l v e.2
      have hbonds_cover :
          bonds d L E ⊆ B_sdiff ∪ B_cross ∪ B_wall ∪ B_cut ∪
            goodCells.biUnion (fun i => bonds d L (fullCell l v i)) := by
        intro e he
        obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp he
        obtain ⟨hxE, hyE⟩ := Finset.mem_product.mp hprod
        by_cases hxY : e.1 ∈ Y_zone <;> by_cases hyY : e.2 ∈ Y_zone
        · have hxEY : e.1 ∈ E ∩ Y_zone := Finset.mem_inter.mpr ⟨hxE, hxY⟩
          have hyEY : e.2 ∈ E ∩ Y_zone := Finset.mem_inter.mpr ⟨hyE, hyY⟩
          by_cases hcell : cellIdx l v e.1 = cellIdx l v e.2
          · by_cases hgood : fullCell l v (cellIdx l v e.1) ⊆ E ∩ Y_zone
            · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨cellIdx l v e.1, ?_, ?_⟩)
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩, hgood⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
                   Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcell.symm⟩⟩, hadj⟩
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨he, Finset.mem_filter.mpr ⟨hxEY, hgood⟩, hyEY, hcell⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨he, hxEY, hyEY, hcell⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,
              Or.inr ⟨Finset.mem_inter.mpr ⟨hxE, hxY⟩, Finset.mem_sdiff.mpr ⟨hyE, hyY⟩⟩⟩))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,
              Or.inl ⟨Finset.mem_sdiff.mpr ⟨hxE, hxY⟩, Finset.mem_inter.mpr ⟨hyE, hyY⟩⟩⟩))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hxE, hxY⟩, Finset.mem_sdiff.mpr ⟨hyE, hyY⟩⟩, hadj⟩))))
      have hCross_card : B_cross.card ≤ 2 * (boundary d L U₁).card := by
        have hsub_cr : B_cross ⊆ boundary d L U₁ ∪ (boundary d L U₁).image Prod.swap := by
          intro e he
          obtain ⟨heB, hcases⟩ := Finset.mem_filter.mp he
          have hadj := (Finset.mem_filter.mp heB).2
          rcases hcases with ⟨hx_sd, hy_EY⟩ | ⟨hx_EY, hy_sd⟩
          · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(e.2, e.1), ?_, by cases e; rfl⟩)
            have hy_U₁ : e.2 ∈ U₁ := hcov hy_EY
            have hx_nU₁ : e.1 ∉ U₁ := fun h => (Finset.mem_sdiff.mp hx_sd).2 (hU₁_sub_Y h)
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hy_U₁, Finset.mem_compl.mpr hx_nU₁⟩, hadj.symm⟩
          · refine Finset.mem_union_left _ ?_
            have hx_U₁ : e.1 ∈ U₁ := hcov hx_EY
            have hy_nU₁ : e.2 ∉ U₁ := fun h => (Finset.mem_sdiff.mp hy_sd).2 (hU₁_sub_Y h)
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hx_U₁, Finset.mem_compl.mpr hy_nU₁⟩, hadj⟩
        calc
          B_cross.card ≤ (boundary d L U₁).card + ((boundary d L U₁).image Prod.swap).card :=
            (Finset.card_le_card hsub_cr).trans (Finset.card_union_le _ _)
          _ ≤ (boundary d L U₁).card + (boundary d L U₁).card :=
            Nat.add_le_add_left Finset.card_image_le _
          _ = 2 * (boundary d L U₁).card := (two_mul _).symm
      have hWall_card : B_wall.card ≤ (wallBondsFrom d L l v (E ∩ Y_zone)).card := by
        refine Finset.card_le_card fun e he => ?_
        obtain ⟨heB, hxEY, _, hne⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxEY, Finset.mem_univ _⟩,
          (Finset.mem_filter.mp heB).2, hne⟩
      have hCut_card : (B_cut.card : ℝ) ≤ 2 * d.toReal * (cutZone.card : ℝ) := by
        have hsub_cut : B_cut ⊆ (cutZone ×ˢ Finset.univ).filter
            fun e => (torusGraph d.toNat L).Adj e.1 e.2 := by
          intro e he
          obtain ⟨heB, hxc, _, _⟩ := Finset.mem_filter.mp he
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxc, Finset.mem_univ _⟩,
            (Finset.mem_filter.mp heB).2⟩
        have hnat : B_cut.card ≤ cutZone.card * (2 * d.toNat) := by
          refine (Finset.card_le_card hsub_cut).trans ?_
          rw [Finset.card_filter, Finset.sum_product]
          calc
            ∑ x ∈ cutZone, ∑ y : Sites d L,
                (if (torusGraph d.toNat L).Adj x y then 1 else 0)
              = ∑ x ∈ cutZone,
                  (Finset.univ.filter fun y => (torusGraph d.toNat L).Adj x y).card :=
                Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
            _ ≤ ∑ _x ∈ cutZone, 2 * d.toNat :=
                Finset.sum_le_sum fun x _ => torus_degLe d.toNat L x
            _ = cutZone.card * (2 * d.toNat) := by rw [Finset.sum_const, smul_eq_mul]
        rw [dim_toReal_eq_nat]
        have hr : (B_cut.card : ℝ) ≤ (cutZone.card : ℝ) * (2 * (d.toNat : ℝ)) := by
          exact_mod_cast hnat
        linarith
      -- Sum `qf (singletMat e.1 e.2) f / 2` over the covering sets
      let term : Sites d L × Sites d L → ℝ := fun e => qf (singletMat e.1 e.2) f / 2
      have hterm_nn : ∀ e, 0 ≤ term e := fun e => by
        dsimp only [term]; rw [Crossover.qf_singletMat]
        exact div_nonneg (Crossover.sngl_nonneg _ _ _) (by norm_num)
      have hterm_le : ∀ e, term e ≤ (1 / 2) * nsq f := fun e => by
        dsimp only [term]; rw [Crossover.qf_singletMat]
        linarith [Crossover.sngl_le_nsq e.1 e.2 f]
      have hsum_union_le : ∀ (A₁ A₂ : Finset (Sites d L × Sites d L)),
          ∑ e ∈ A₁ ∪ A₂, term e ≤ ∑ e ∈ A₁, term e + ∑ e ∈ A₂, term e := by
        intro A₁ A₂
        have hu := Finset.sum_union_inter (s₁ := A₁) (s₂ := A₂) (f := term)
        have hi : 0 ≤ ∑ e ∈ A₁ ∩ A₂, term e := Finset.sum_nonneg fun e _ => hterm_nn e
        linarith
      have hsum_biU_good :
          ∑ e ∈ goodCells.biUnion (fun i => bonds d L (fullCell l v i)), term e ≤
            ∑ i ∈ goodCells, singlets d (fullCell l v i) f := by
        have hdisj_b :
            (goodCells : Set (Sites d L)).PairwiseDisjoint
              (fun i => bonds d L (fullCell l v i)) := by
          intro i₁ hi₁ i₂ hi₂ hne
          change Disjoint (bonds d L (fullCell l v i₁)) (bonds d L (fullCell l v i₂))
          rw [Finset.disjoint_left]
          intro e he₁ he₂
          have hx₁ := (Finset.mem_product.mp (Finset.mem_filter.mp he₁).1).1
          have hx₂ := (Finset.mem_product.mp (Finset.mem_filter.mp he₂).1).1
          exact Finset.disjoint_left.mp (hgood_disj hi₁ hi₂ hne) hx₁ hx₂
        rw [Finset.sum_biUnion hdisj_b]
        refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
        unfold singlets; dsimp only [term]; rw [Finset.sum_div]
      have hsE : singlets d E f = ∑ e ∈ bonds d L E, term e := by
        unfold singlets; dsimp only [term]; rw [Finset.sum_div]
      have hsS : singlets d (E \ Y_zone) f = ∑ e ∈ B_sdiff, term e := by
        unfold singlets; dsimp only [term, B_sdiff]; rw [Finset.sum_div]
      have hcard_bound : ∀ B_set : Finset (Sites d L × Sites d L),
          ∑ e ∈ B_set, term e ≤ (1 / 2) * (B_set.card : ℝ) * nsq f := by
        intro B_set
        calc
          ∑ e ∈ B_set, term e ≤ ∑ _e ∈ B_set, (1 / 2) * nsq f :=
            Finset.sum_le_sum fun e _ => hterm_le e
          _ = (1 / 2) * (B_set.card : ℝ) * nsq f := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hsE]
      calc
        ∑ e ∈ bonds d L E, term e
          ≤ ∑ e ∈ B_sdiff ∪ B_cross ∪ B_wall ∪ B_cut ∪
              goodCells.biUnion (fun i => bonds d L (fullCell l v i)), term e :=
            Finset.sum_le_sum_of_subset_of_nonneg hbonds_cover fun e _ _ => hterm_nn e
        _ ≤ ∑ e ∈ B_sdiff, term e + ∑ e ∈ B_cross, term e + ∑ e ∈ B_wall, term e +
              ∑ e ∈ B_cut, term e +
              ∑ e ∈ goodCells.biUnion (fun i => bonds d L (fullCell l v i)), term e := by
            have u1 := hsum_union_le (B_sdiff ∪ B_cross ∪ B_wall ∪ B_cut)
              (goodCells.biUnion fun i => bonds d L (fullCell l v i))
            have u2 := hsum_union_le (B_sdiff ∪ B_cross ∪ B_wall) B_cut
            have u3 := hsum_union_le (B_sdiff ∪ B_cross) B_wall
            have u4 := hsum_union_le B_sdiff B_cross
            linarith
        _ ≤ singlets d (E \ Y_zone) f +
              (1 / 2) * (2 * ((boundary d L U₁).card : ℝ)) * nsq f +
              (1 / 2) * ((wallBondsFrom d L l v (E ∩ Y_zone)).card : ℝ) * nsq f +
              (1 / 2) * (2 * d.toReal * (cutZone.card : ℝ)) * nsq f +
              ∑ i ∈ goodCells, singlets d (fullCell l v i) f := by
            rw [← hsS]
            have hc1 : (B_cross.card : ℝ) ≤ 2 * ((boundary d L U₁).card : ℝ) := by
              exact_mod_cast hCross_card
            have hc2 : (B_wall.card : ℝ) ≤ ((wallBondsFrom d L l v (E ∩ Y_zone)).card : ℝ) := by
              exact_mod_cast hWall_card
            have b1 := (hcard_bound B_cross).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc1 (by norm_num)) (nsq_nonneg f))
            have b2 := (hcard_bound B_wall).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc2 (by norm_num)) (nsq_nonneg f))
            have b3 := (hcard_bound B_cut).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCut_card (by norm_num))
                (nsq_nonneg f))
            linarith only [b1, b2, b3, hsum_biU_good]
        _ ≤ _ := by
            have hbd_nn : 0 ≤ ((boundary d L U₁).card : ℝ) * nsq f :=
              mul_nonneg (Nat.cast_nonneg _) (nsq_nonneg f)
            linarith only [hbd_nn]
    -- Bound `singlets d (E \ Y_zone) f` via `singlets_le_nsq`
    have hsing_sdiff :
        singlets d (E \ Y_zone) f ≤
          (a_ex * ((E \ Y_zone).card : ℝ) +
            ((boundary d L E).card : ℝ) + ((boundary d L U₁).card : ℝ) +
            4 * d.toReal * (L : ℝ) ^ (d.toNat - 1)) * nsq f := by
      refine (singlets_le_nsq d (E \ Y_zone) f).trans
        (mul_le_mul_of_nonneg_right ?_ (nsq_nonneg f))
      have h1 : a_ex / (2 * d.toReal) * ((boundary d L (E \ Y_zone)).card : ℝ) ≤
          ((boundary d L E).card : ℝ) + ((boundary d L U₁).card : ℝ) :=
        (mul_le_of_le_one_left (Nat.cast_nonneg _) ha_div_le).trans hEsdiff_bd_le
      dsimp only [a_ex] at h1 ⊢
      linarith
    -- Bound `∑ i ∈ goodCells, (a_ex * |D_i| * nsq f - singlets d D_i f)` via Case L / Case H
    have hcell_each : ∀ i ∈ goodCells,
        ∑ s : Sites d L → ZMod N_read,
          ((if readAngle (s i) ≤ τ₀ then a_ex * ((fullCell l v i).card : ℝ) else 0) *
            ‖readAmp d L l N_read v Y_zone s f‖ ^ 2) -
        (d.toReal * (τ₀ + 13 / (N_read : ℝ)) * ((fullCell l v i).card : ℝ) +
          ((boundary d L (fullCell l v i)).card : ℝ)) * nsq f ≤
        a_ex * ((fullCell l v i).card : ℝ) * nsq f - singlets d (fullCell l v i) f := by
      intro i hi
      have hrc : isReadCell d L l v Y_zone i := hgood_read i hi
      rw [← singlets_fullCell_sum_readWave hN v Y_zone hrc f]
      obtain ⟨c_box, hbox_sub⟩ := fullCell_subset_latBox hl hlL v hrc.1
      have hper_s : ∀ s : Sites d L → ZMod N_read,
          singlets d (fullCell l v i) (readWave d L l N_read v Y_zone s f) ≤
            (if readAngle (s i) ≤ τ₀ then
              d.toReal * τ₀ * ((fullCell l v i).card : ℝ) *
                ‖readAmp d L l N_read v Y_zone s f‖ ^ 2 +
              |singlets d (fullCell l v i) (readWave d L l N_read v Y_zone s f) -
                d.toReal * ((fullCell l v i).card : ℝ) * readAngle (s i) *
                  ‖readAmp d L l N_read v Y_zone s f‖ ^ 2|
             else
              (a_ex * ((fullCell l v i).card : ℝ) +
                ((boundary d L (fullCell l v i)).card : ℝ)) *
                ‖readAmp d L l N_read v Y_zone s f‖ ^ 2) := by
        intro s
        by_cases hlow : readAngle (s i) ≤ τ₀
        · rw [ite_eq_left hlow]
          have habs := le_abs_self
            (singlets d (fullCell l v i) (readWave d L l N_read v Y_zone s f) -
              d.toReal * ((fullCell l v i).card : ℝ) * readAngle (s i) *
                ‖readAmp d L l N_read v Y_zone s f‖ ^ 2)
          have hmon : d.toReal * ((fullCell l v i).card : ℝ) * readAngle (s i) *
              ‖readAmp d L l N_read v Y_zone s f‖ ^ 2 ≤
              d.toReal * τ₀ * ((fullCell l v i).card : ℝ) *
                ‖readAmp d L l N_read v Y_zone s f‖ ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_left hlow
              (mul_nonneg hd_pos.le (Nat.cast_nonneg (fullCell l v i).card))
            have h2 := mul_le_mul_of_nonneg_right h1
              (sq_nonneg ‖readAmp d L l N_read v Y_zone s f‖)
            have heq_m : d.toReal * ((fullCell l v i).card : ℝ) * τ₀ *
                ‖readAmp d L l N_read v Y_zone s f‖ ^ 2 =
                d.toReal * τ₀ * ((fullCell l v i).card : ℝ) *
                  ‖readAmp d L l N_read v Y_zone s f‖ ^ 2 := by ring
            linarith only [h2, heq_m]
          linarith only [habs, hmon]
        · rw [ite_eq_right hlow]
          have hlat := singlets_le_of_subset_latBox_nsq d (fun _ => h4lL) hbox_sub
            (readWave d L l N_read v Y_zone s f)
          rw [← norm_readAmp_sq_eq_nsq] at hlat
          refine hlat.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
          have h1 : a_ex / (2 * d.toReal) * ((boundary d L (fullCell l v i)).card : ℝ) ≤
              ((boundary d L (fullCell l v i)).card : ℝ) :=
            mul_le_of_le_one_left (Nat.cast_nonneg _) ha_div_le
          dsimp only [a_ex] at h1 ⊢
          linarith only [h1]
      have hsum_s := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hper_s s
      have hsplit_s : ∀ s : Sites d L → ZMod N_read,
          (if readAngle (s i) ≤ τ₀ then
            d.toReal * τ₀ * ((fullCell l v i).card : ℝ) *
              ‖readAmp d L l N_read v Y_zone s f‖ ^ 2 +
            |singlets d (fullCell l v i) (readWave d L l N_read v Y_zone s f) -
              d.toReal * ((fullCell l v i).card : ℝ) * readAngle (s i) *
                ‖readAmp d L l N_read v Y_zone s f‖ ^ 2|
           else
            (a_ex * ((fullCell l v i).card : ℝ) +
              ((boundary d L (fullCell l v i)).card : ℝ)) *
              ‖readAmp d L l N_read v Y_zone s f‖ ^ 2) ≤
          (a_ex * ((fullCell l v i).card : ℝ) -
            (if readAngle (s i) ≤ τ₀ then a_ex * ((fullCell l v i).card : ℝ) else 0)) *
            ‖readAmp d L l N_read v Y_zone s f‖ ^ 2 +
          (d.toReal * τ₀ * ((fullCell l v i).card : ℝ) +
            ((boundary d L (fullCell l v i)).card : ℝ)) *
            ‖readAmp d L l N_read v Y_zone s f‖ ^ 2 +
          |singlets d (fullCell l v i) (readWave d L l N_read v Y_zone s f) -
            d.toReal * ((fullCell l v i).card : ℝ) * readAngle (s i) *
              ‖readAmp d L l N_read v Y_zone s f‖ ^ 2| := by
        intro s
        have h1 : 0 ≤ d.toReal * τ₀ * ((fullCell l v i).card : ℝ) *
            ‖readAmp d L l N_read v Y_zone s f‖ ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg hd_pos.le hτ₀) (Nat.cast_nonneg _)) (sq_nonneg _)
        have h2 : 0 ≤ ((boundary d L (fullCell l v i)).card : ℝ) *
            ‖readAmp d L l N_read v Y_zone s f‖ ^ 2 :=
          mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
        have h3 : 0 ≤ |singlets d (fullCell l v i) (readWave d L l N_read v Y_zone s f) -
            d.toReal * ((fullCell l v i).card : ℝ) * readAngle (s i) *
              ‖readAmp d L l N_read v Y_zone s f‖ ^ 2| := abs_nonneg _
        by_cases hlow : readAngle (s i) ≤ τ₀
        · rw [ite_eq_left hlow, ite_eq_left hlow]
          have heq0 : (a_ex * ((fullCell l v i).card : ℝ) - a_ex * ((fullCell l v i).card : ℝ)) *
              ‖readAmp d L l N_read v Y_zone s f‖ ^ 2 +
              (d.toReal * τ₀ * ((fullCell l v i).card : ℝ) +
                ((boundary d L (fullCell l v i)).card : ℝ)) *
              ‖readAmp d L l N_read v Y_zone s f‖ ^ 2 =
            d.toReal * τ₀ * ((fullCell l v i).card : ℝ) *
              ‖readAmp d L l N_read v Y_zone s f‖ ^ 2 +
              ((boundary d L (fullCell l v i)).card : ℝ) *
              ‖readAmp d L l N_read v Y_zone s f‖ ^ 2 := by ring
          linarith only [h2, heq0]
        · rw [ite_eq_right hlow, ite_eq_right hlow]
          have heq1 : (a_ex * ((fullCell l v i).card : ℝ) - 0) *
              ‖readAmp d L l N_read v Y_zone s f‖ ^ 2 +
              (d.toReal * τ₀ * ((fullCell l v i).card : ℝ) +
                ((boundary d L (fullCell l v i)).card : ℝ)) *
              ‖readAmp d L l N_read v Y_zone s f‖ ^ 2 =
            (a_ex * ((fullCell l v i).card : ℝ) +
              ((boundary d L (fullCell l v i)).card : ℝ)) *
              ‖readAmp d L l N_read v Y_zone s f‖ ^ 2 +
              d.toReal * τ₀ * ((fullCell l v i).card : ℝ) *
              ‖readAmp d L l N_read v Y_zone s f‖ ^ 2 := by ring
          linarith only [h1, h3, heq1]
      have hsum_all := hsum_s.trans (Finset.sum_le_sum fun s _ => hsplit_s s)
      simp_rw [Finset.sum_add_distrib, sub_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum] at hsum_all
      rw [sum_readAmp_norm_sq (l := l) hN v Y_zone f] at hsum_all
      have herr := sum_selCellOp_read_err hN v Y_zone hrc f
      have halg_err : (d.toReal * τ₀ * ((fullCell l v i).card : ℝ) +
          ((boundary d L (fullCell l v i)).card : ℝ)) * nsq f +
          13 * d.toReal * ((fullCell l v i).card : ℝ) / (N_read : ℝ) * nsq f =
        (d.toReal * (τ₀ + 13 / (N_read : ℝ)) * ((fullCell l v i).card : ℝ) +
          ((boundary d L (fullCell l v i)).card : ℝ)) * nsq f := by ring
      linarith only [hsum_all, herr, halg_err]
    -- Bound `(lowExchangeRegion ∩ E).card` by `cutZone.card + ∑_{i ∈ goodCells, low} |D_i|`
    have hΩE_le : ∀ s : Sites d L → ZMod N_read,
        (((lowExchangeRegion d L l N_read τ₀ v Y_zone s) ∩ E).card : ℝ) ≤
          (cutZone.card : ℝ) +
            ∑ i ∈ goodCells,
              if readAngle (s i) ≤ τ₀ then ((fullCell l v i).card : ℝ) else 0 := by
      intro s
      let lowGood := goodCells.filter fun i => readAngle (s i) ≤ τ₀
      have hsub_Ω : (lowExchangeRegion d L l N_read τ₀ v Y_zone s) ∩ E ⊆
          cutZone ∪ lowGood.biUnion (fullCell l v) := by
        intro z hz
        obtain ⟨hz_Ω, hz_E⟩ := Finset.mem_inter.mp hz
        have hz_EY : z ∈ E ∩ Y_zone :=
          Finset.mem_inter.mpr ⟨hz_E, lowExchangeRegion_subset τ₀ v Y_zone s hz_Ω⟩
        have hlow : readAngle (s (cellIdx l v z)) ≤ τ₀ := (mem_lowExchangeRegion_iff.mp hz_Ω).2
        by_cases hsub_c : fullCell l v (cellIdx l v z) ⊆ E ∩ Y_zone
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨cellIdx l v z, ?_,
            Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl⟩⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl⟩⟩, hsub_c⟩, hlow⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz_EY, hsub_c⟩)
      have hnat : ((lowExchangeRegion d L l N_read τ₀ v Y_zone s) ∩ E).card ≤
          cutZone.card + ∑ i ∈ lowGood, (fullCell l v i).card := by
        refine ((Finset.card_le_card hsub_Ω).trans (Finset.card_union_le _ _)).trans ?_
        refine Nat.add_le_add_left ?_ _
        rw [Finset.card_biUnion (hgood_disj.subset (Finset.filter_subset _ _))]
      have hr : (((lowExchangeRegion d L l N_read τ₀ v Y_zone s) ∩ E).card : ℝ) ≤
          (cutZone.card : ℝ) + ∑ i ∈ lowGood, ((fullCell l v i).card : ℝ) := by
        exact_mod_cast hnat
      refine hr.trans (le_of_eq ?_)
      congr 1
      dsimp only [lowGood]
      rw [Finset.sum_filter]
    -- Evaluate `∫ ω` on the LHS of `hper_v` and combine!
    have hint_lhs : ∀ s : Sites d L → ZMod N_read,
        (∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω *
          (a_ex * (((lowExchangeRegion d L l N_read τ₀ v Y_zone s) ∩ E).card : ℝ))
          ∂allMeasure (Sites d L) (Sites d L)) =
        a_ex * (((lowExchangeRegion d L l N_read τ₀ v Y_zone s) ∩ E).card : ℝ) *
          ‖readAmp d L l N_read v Y_zone s f‖ ^ 2 := by
      intro s
      rw [integral_mul_const, (integral_spinLabelWeight v _).2,
        ← norm_readAmp_sq_eq_nsq, mul_comm]
    simp_rw [hint_lhs]
    have hlhs_le :
        ∑ s : Sites d L → ZMod N_read,
          a_ex * (((lowExchangeRegion d L l N_read τ₀ v Y_zone s) ∩ E).card : ℝ) *
            ‖readAmp d L l N_read v Y_zone s f‖ ^ 2 ≤
        a_ex * (cutZone.card : ℝ) * nsq f +
          ∑ i ∈ goodCells, ∑ s : Sites d L → ZMod N_read,
            (if readAngle (s i) ≤ τ₀ then a_ex * ((fullCell l v i).card : ℝ) else 0) *
              ‖readAmp d L l N_read v Y_zone s f‖ ^ 2 := by
      calc
        ∑ s : Sites d L → ZMod N_read,
            a_ex * (((lowExchangeRegion d L l N_read τ₀ v Y_zone s) ∩ E).card : ℝ) *
              ‖readAmp d L l N_read v Y_zone s f‖ ^ 2
          ≤ ∑ s : Sites d L → ZMod N_read,
              a_ex * ((cutZone.card : ℝ) +
                ∑ i ∈ goodCells,
                  if readAngle (s i) ≤ τ₀ then ((fullCell l v i).card : ℝ) else 0) *
                ‖readAmp d L l N_read v Y_zone s f‖ ^ 2 :=
            Finset.sum_le_sum fun s _ =>
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hΩE_le s) ha_pos.le) (sq_nonneg _)
        _ = a_ex * (cutZone.card : ℝ) *
              (∑ s : Sites d L → ZMod N_read, ‖readAmp d L l N_read v Y_zone s f‖ ^ 2) +
            ∑ s : Sites d L → ZMod N_read, ∑ i ∈ goodCells,
              (if readAngle (s i) ≤ τ₀ then a_ex * ((fullCell l v i).card : ℝ) else 0) *
                ‖readAmp d L l N_read v Y_zone s f‖ ^ 2 := by
            simp_rw [mul_add, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
              Finset.mul_sum, Finset.sum_mul]
            congr 1
            exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by
              split_ifs <;> ring
        _ = _ := by rw [sum_readAmp_norm_sq hN v Y_zone f, Finset.sum_comm]
    have hsum_cells := Finset.sum_le_sum hcell_each
    simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum] at hsum_cells
    have htau_le : d.toReal * (τ₀ + 13 / (N_read : ℝ)) *
        (∑ i ∈ goodCells, ((fullCell l v i).card : ℝ)) ≤
        d.toReal * (τ₀ + 13 / (N_read : ℝ)) * ((E ∩ Y_zone).card : ℝ) :=
      mul_le_mul_of_nonneg_left hsum_good_le (by positivity)
    have herr_good_le :
        (d.toReal * (τ₀ + 13 / (N_read : ℝ)) *
            (∑ i ∈ goodCells, ((fullCell l v i).card : ℝ)) +
          ∑ i ∈ goodCells, ((boundary d L (fullCell l v i)).card : ℝ)) * nsq f ≤
        (d.toReal * (τ₀ + 13 / (N_read : ℝ)) * ((E ∩ Y_zone).card : ℝ) +
          ((wallBondsFrom d L l v (E ∩ Y_zone)).card : ℝ)) * nsq f :=
      mul_le_mul_of_nonneg_right (add_le_add htau_le hgood_bd_sum) (nsq_nonneg f)
    have hvol_expand : a_ex * (E.card : ℝ) * nsq f =
        a_ex * ((E \ Y_zone).card : ℝ) * nsq f + a_ex * (cutZone.card : ℝ) * nsq f +
          (a_ex * ∑ i ∈ goodCells, ((fullCell l v i).card : ℝ)) * nsq f := by
      rw [hE_card_eq]; ring
    linarith only [hlhs_le, hsum_cells, herr_good_le, hvol_expand, hsing_decomp, hsing_sdiff]
  -- Take `(unifSiteLaw d L).mean` over `v`
  unfold labelMean
  have hmean_all := ((unifSiteLaw d L).mean_le fun v _ => hper_v v)
  rw [(unifSiteLaw d L).mean_add, (unifSiteLaw d L).mean_const] at hmean_all
  have hmean_err :
      (unifSiteLaw d L).mean (fun v =>
        (((boundary d L E).card : ℝ) + 3 * ((boundary d L U₁).card : ℝ) +
          (3 / 2) * ((wallBondsFrom d L l v (E ∩ Y_zone)).card : ℝ) +
          d.toReal * ((((E ∩ Y_zone).filter fun z =>
            ¬(fullCell l v (cellIdx l v z) ⊆ E ∩ Y_zone)).card : ℝ)) +
          d.toReal * (τ₀ + 13 / (N_read : ℝ)) * ((E ∩ Y_zone).card : ℝ) +
          4 * d.toReal * (L : ℝ) ^ (d.toNat - 1)) * nsq f) ≤
      max C_nv C_sf * ((τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) *
        (q : ℝ) ^ d.toNat * (S₁.card : ℝ) +
        A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ)) * nsq f +
      4 * d.toReal * (L : ℝ) ^ (d.toNat - 1) * nsq f := by
    have hwall_m := mean_wallBondsFrom_card_le hl h2lL (E ∩ Y_zone)
    have hcut_m : (unifSiteLaw d L).mean (fun v =>
        (((E ∩ Y_zone).filter fun z =>
          ¬(fullCell l v (cellIdx l v z) ⊆ E ∩ Y_zone)).card : ℝ)) ≤
        (3 ^ d.toNat * 3 ^ d.toNat * (d.toNat : ℝ) * 10) *
          (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S₁.card : ℝ) +
        (3 ^ d.toNat * (d.toNat : ℝ) * 5) *
          A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ) := by
      refine ((unifSiteLaw d L).mean_le fun v _ =>
        cutZone_card_le D hl h2lq hqL h4lL hA I S₁ S_surf hS₁ hcov hS_surf hrim hplanes v).trans ?_
      rw [(unifSiteLaw d L).mean_const]
    have hpull_nsq :
        (unifSiteLaw d L).mean (fun v =>
          (((boundary d L E).card : ℝ) + 3 * ((boundary d L U₁).card : ℝ) +
            (3 / 2) * ((wallBondsFrom d L l v (E ∩ Y_zone)).card : ℝ) +
            d.toReal * ((((E ∩ Y_zone).filter fun z =>
              ¬(fullCell l v (cellIdx l v z) ⊆ E ∩ Y_zone)).card : ℝ)) +
            d.toReal * (τ₀ + 13 / (N_read : ℝ)) * ((E ∩ Y_zone).card : ℝ) +
            4 * d.toReal * (L : ℝ) ^ (d.toNat - 1)) * nsq f) =
        (((boundary d L E).card : ℝ) + 3 * ((boundary d L U₁).card : ℝ) +
          (3 / 2) * (unifSiteLaw d L).mean
            (fun v => ((wallBondsFrom d L l v (E ∩ Y_zone)).card : ℝ)) +
          d.toReal * (unifSiteLaw d L).mean (fun v =>
            (((E ∩ Y_zone).filter fun z =>
              ¬(fullCell l v (cellIdx l v z) ⊆ E ∩ Y_zone)).card : ℝ)) +
          d.toReal * (τ₀ + 13 / (N_read : ℝ)) * ((E ∩ Y_zone).card : ℝ) +
          4 * d.toReal * (L : ℝ) ^ (d.toNat - 1)) * nsq f := by
      have hfun :
          (fun v => (((boundary d L E).card : ℝ) + 3 * ((boundary d L U₁).card : ℝ) +
            (3 / 2) * ((wallBondsFrom d L l v (E ∩ Y_zone)).card : ℝ) +
            d.toReal * ((((E ∩ Y_zone).filter fun z =>
              ¬(fullCell l v (cellIdx l v z) ⊆ E ∩ Y_zone)).card : ℝ)) +
            d.toReal * (τ₀ + 13 / (N_read : ℝ)) * ((E ∩ Y_zone).card : ℝ) +
            4 * d.toReal * (L : ℝ) ^ (d.toNat - 1)) * nsq f) =
          fun v => nsq f * ((((boundary d L E).card : ℝ) + 3 * ((boundary d L U₁).card : ℝ) +
              d.toReal * (τ₀ + 13 / (N_read : ℝ)) * ((E ∩ Y_zone).card : ℝ) +
              4 * d.toReal * (L : ℝ) ^ (d.toNat - 1)) +
            ((3 / 2) * ((wallBondsFrom d L l v (E ∩ Y_zone)).card : ℝ) +
              d.toReal * ((((E ∩ Y_zone).filter fun z =>
                ¬(fullCell l v (cellIdx l v z) ⊆ E ∩ Y_zone)).card : ℝ)))) := by
        funext v; ring
      rw [hfun, (unifSiteLaw d L).mean_scale, (unifSiteLaw d L).mean_add,
        (unifSiteLaw d L).mean_const, (unifSiteLaw d L).mean_add,
        (unifSiteLaw d L).mean_scale, (unifSiteLaw d L).mean_scale]
      ring
    rw [hpull_nsq]
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast D.positive
    have hq_pow : (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) = ((l : ℝ) / (q : ℝ)) * (q : ℝ) ^ d.toNat := by
      have hd1 : 1 ≤ d.toNat := by have := dim_two_le d; omega
      have hqp : (q : ℝ) ^ d.toNat = (q : ℝ) * (q : ℝ) ^ (d.toNat - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hd1]
      rw [hqp]; field_simp [hq_pos.ne']
    have hcoef_le :
        ((boundary d L E).card : ℝ) + 3 * ((boundary d L U₁).card : ℝ) +
          (3 / 2) * (unifSiteLaw d L).mean
            (fun v => ((wallBondsFrom d L l v (E ∩ Y_zone)).card : ℝ)) +
          d.toReal * (unifSiteLaw d L).mean (fun v =>
            (((E ∩ Y_zone).filter fun z =>
              ¬(fullCell l v (cellIdx l v z) ⊆ E ∩ Y_zone)).card : ℝ)) +
          d.toReal * (τ₀ + 13 / (N_read : ℝ)) * ((E ∩ Y_zone).card : ℝ) ≤
        max C_nv C_sf * ((τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) *
          (q : ℝ) ^ d.toNat * (S₁.card : ℝ) +
          A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ)) := by
      have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl
      have hN_pos : (0 : ℝ) < N_read := by exact_mod_cast (by omega : 0 < N_read)
      have hw1 : (3 / 2) * (unifSiteLaw d L).mean
          (fun v => ((wallBondsFrom d L l v (E ∩ Y_zone)).card : ℝ)) ≤
          (3 * d.toReal * (3 : ℝ) ^ d.toNat) * (1 / (l : ℝ)) *
            (q : ℝ) ^ d.toNat * (S₁.card : ℝ) := by
        calc
          (3 / 2) * (unifSiteLaw d L).mean
              (fun v => ((wallBondsFrom d L l v (E ∩ Y_zone)).card : ℝ))
            ≤ (3 / 2) * ((2 * d.toReal / (l : ℝ)) * ((E ∩ Y_zone).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hwall_m (by norm_num)
          _ ≤ (3 / 2) * ((2 * d.toReal / (l : ℝ)) *
                ((3 : ℝ) ^ d.toNat * (q : ℝ) ^ d.toNat * (S₁.card : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hEY_card_le (by positivity)) (by norm_num)
          _ = (3 * d.toReal * (3 : ℝ) ^ d.toNat) * (1 / (l : ℝ)) *
                (q : ℝ) ^ d.toNat * (S₁.card : ℝ) := by ring
      have hc1 : d.toReal * (unifSiteLaw d L).mean (fun v =>
          (((E ∩ Y_zone).filter fun z =>
            ¬(fullCell l v (cellIdx l v z) ⊆ E ∩ Y_zone)).card : ℝ)) ≤
          d.toReal * ((3 : ℝ) ^ d.toNat * (3 : ℝ) ^ d.toNat * (d.toNat : ℝ) * 10) *
            ((l : ℝ) / (q : ℝ)) * (q : ℝ) ^ d.toNat * (S₁.card : ℝ) +
          d.toReal * ((3 : ℝ) ^ d.toNat * (d.toNat : ℝ) * 5) *
            A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ) := by
        refine (mul_le_mul_of_nonneg_left hcut_m hd_pos.le).trans (le_of_eq ?_)
        linear_combination
          d.toReal * ((3 : ℝ) ^ d.toNat * (3 : ℝ) ^ d.toNat * (d.toNat : ℝ) * 10) *
            (S₁.card : ℝ) * hq_pow
      have ht1 : d.toReal * (τ₀ + 13 / (N_read : ℝ)) * ((E ∩ Y_zone).card : ℝ) ≤
          (13 * d.toReal * (3 : ℝ) ^ d.toNat) * (τ₀ + 1 / (N_read : ℝ)) *
            (q : ℝ) ^ d.toNat * (S₁.card : ℝ) := by
        have h13 : τ₀ + 13 / (N_read : ℝ) ≤ 13 * (τ₀ + 1 / (N_read : ℝ)) := by
          have hid : 13 * (τ₀ + 1 / (N_read : ℝ)) - (τ₀ + 13 / (N_read : ℝ)) = 12 * τ₀ := by
            ring
          linarith only [hτ₀, hid]
        calc
          d.toReal * (τ₀ + 13 / (N_read : ℝ)) * ((E ∩ Y_zone).card : ℝ)
            ≤ d.toReal * (13 * (τ₀ + 1 / (N_read : ℝ))) *
                ((3 : ℝ) ^ d.toNat * (q : ℝ) ^ d.toNat * (S₁.card : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h13 hd_pos.le) hEY_card_le
                (Nat.cast_nonneg _) (by positivity)
          _ = (13 * d.toReal * (3 : ℝ) ^ d.toNat) * (τ₀ + 1 / (N_read : ℝ)) *
                (q : ℝ) ^ d.toNat * (S₁.card : ℝ) := by ring
      have hnv_le_max : C_nv ≤ max C_nv C_sf := le_max_left _ _
      have hsf_le_max : C_sf ≤ max C_nv C_sf := le_max_right _ _
      have hS₁_sum :
          3 * (((3 : ℝ) ^ d.toNat * (2 * (d.toNat : ℝ))) * ((l : ℝ) / (q : ℝ)) *
            (q : ℝ) ^ d.toNat * (S₁.card : ℝ)) +
          (3 * d.toReal * (3 : ℝ) ^ d.toNat) * (1 / (l : ℝ)) *
            (q : ℝ) ^ d.toNat * (S₁.card : ℝ) +
          d.toReal * ((3 : ℝ) ^ d.toNat * (3 : ℝ) ^ d.toNat * (d.toNat : ℝ) * 10) *
            ((l : ℝ) / (q : ℝ)) * (q : ℝ) ^ d.toNat * (S₁.card : ℝ) +
          (13 * d.toReal * (3 : ℝ) ^ d.toNat) * (τ₀ + 1 / (N_read : ℝ)) *
            (q : ℝ) ^ d.toNat * (S₁.card : ℝ) ≤
          max C_nv C_sf * ((τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) *
            (q : ℝ) ^ d.toNat * (S₁.card : ℝ)) := by
        have hpos_qS : 0 ≤ (q : ℝ) ^ d.toNat * (S₁.card : ℝ) := by positivity
        have hinner :
            3 * ((3 : ℝ) ^ d.toNat * (2 * (d.toNat : ℝ))) * ((l : ℝ) / (q : ℝ)) +
            (3 * d.toReal * (3 : ℝ) ^ d.toNat) * (1 / (l : ℝ)) +
            d.toReal * ((3 : ℝ) ^ d.toNat * (3 : ℝ) ^ d.toNat * (d.toNat : ℝ) * 10) *
              ((l : ℝ) / (q : ℝ)) +
            (13 * d.toReal * (3 : ℝ) ^ d.toNat) * (τ₀ + 1 / (N_read : ℝ)) ≤
            max C_nv C_sf * (τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) := by
          have ht_nn : 0 ≤ τ₀ + 1 / (N_read : ℝ) := by positivity
          have hl_nn : 0 ≤ 1 / (l : ℝ) := by positivity
          have hq_nn : 0 ≤ (l : ℝ) / (q : ℝ) := by positivity
          have hc_a : 13 * d.toReal * (3 : ℝ) ^ d.toNat ≤ max C_nv C_sf :=
            le_trans (by
              dsimp only [C_nv]
              have hnn : 0 ≤ 3 * (3 : ℝ) ^ d.toNat * (2 * (d.toNat : ℝ)) +
                d.toReal * ((3 : ℝ) ^ d.toNat * (3 : ℝ) ^ d.toNat * (d.toNat : ℝ) * 10) := by
                positivity
              linarith only [hnn]) hnv_le_max
          have hc_b : 3 * d.toReal * (3 : ℝ) ^ d.toNat ≤ max C_nv C_sf :=
            le_trans (by
              dsimp only [C_nv]
              have hnn : 0 ≤ 10 * d.toReal * (3 : ℝ) ^ d.toNat +
                3 * (3 : ℝ) ^ d.toNat * (2 * (d.toNat : ℝ)) +
                d.toReal * ((3 : ℝ) ^ d.toNat * (3 : ℝ) ^ d.toNat * (d.toNat : ℝ) * 10) := by
                positivity
              linarith only [hnn]) hnv_le_max
          have hc_c : 3 * ((3 : ℝ) ^ d.toNat * (2 * (d.toNat : ℝ))) +
              d.toReal * ((3 : ℝ) ^ d.toNat * (3 : ℝ) ^ d.toNat * (d.toNat : ℝ) * 10) ≤
              max C_nv C_sf :=
            le_trans (by
              dsimp only [C_nv]
              have hnn : 0 ≤ 13 * d.toReal * (3 : ℝ) ^ d.toNat := by positivity
              linarith only [hnn]) hnv_le_max
          have m1 := mul_le_mul_of_nonneg_right hc_a ht_nn
          have m2 := mul_le_mul_of_nonneg_right hc_b hl_nn
          have m3 := mul_le_mul_of_nonneg_right hc_c hq_nn
          have hsum123 := add_le_add (add_le_add m1 m2) m3
          refine le_trans (le_of_eq (by ring)) (hsum123.trans (le_of_eq (by ring)))
        refine le_trans (le_of_eq ?_)
          ((mul_le_mul_of_nonneg_right hinner hpos_qS).trans (le_of_eq (by ring)))
        ring
      have hSf_sum :
          2 * (d.toNat : ℝ) * A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ) +
          d.toReal * ((3 : ℝ) ^ d.toNat * (d.toNat : ℝ) * 5) *
            A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ) ≤
          max C_nv C_sf * (A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ)) := by
        have hpos_sf : 0 ≤ A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ) := by
          positivity
        have hm := mul_le_mul_of_nonneg_right hsf_le_max hpos_sf
        have heq_sf : C_sf * (A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ)) =
            2 * (d.toNat : ℝ) * A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ) +
            d.toReal * ((3 : ℝ) ^ d.toNat * (d.toNat : ℝ) * 5) *
              A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ) := by
          dsimp only [C_sf]; ring
        rw [← heq_sf]
        exact hm
      have h3U := mul_le_mul_of_nonneg_left hU₁_bd_le (show (0 : ℝ) ≤ 3 by norm_num)
      have hadd_all := add_le_add (add_le_add (add_le_add (add_le_add hE_bd_le h3U) hw1) hc1) ht1
      have hadd_rhs := add_le_add hS₁_sum hSf_sum
      have heq_mid :
          2 * (d.toNat : ℝ) * A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ) +
          3 * (((3 : ℝ) ^ d.toNat * (2 * (d.toNat : ℝ))) * ((l : ℝ) / (q : ℝ)) *
            (q : ℝ) ^ d.toNat * (S₁.card : ℝ)) +
          (3 * d.toReal * (3 : ℝ) ^ d.toNat) * (1 / (l : ℝ)) *
            (q : ℝ) ^ d.toNat * (S₁.card : ℝ) +
          (d.toReal * ((3 : ℝ) ^ d.toNat * (3 : ℝ) ^ d.toNat * (d.toNat : ℝ) * 10) *
            ((l : ℝ) / (q : ℝ)) * (q : ℝ) ^ d.toNat * (S₁.card : ℝ) +
          d.toReal * ((3 : ℝ) ^ d.toNat * (d.toNat : ℝ) * 5) *
            A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ)) +
          (13 * d.toReal * (3 : ℝ) ^ d.toNat) * (τ₀ + 1 / (N_read : ℝ)) *
            (q : ℝ) ^ d.toNat * (S₁.card : ℝ) =
          (3 * (((3 : ℝ) ^ d.toNat * (2 * (d.toNat : ℝ))) * ((l : ℝ) / (q : ℝ)) *
            (q : ℝ) ^ d.toNat * (S₁.card : ℝ)) +
          (3 * d.toReal * (3 : ℝ) ^ d.toNat) * (1 / (l : ℝ)) *
            (q : ℝ) ^ d.toNat * (S₁.card : ℝ) +
          d.toReal * ((3 : ℝ) ^ d.toNat * (3 : ℝ) ^ d.toNat * (d.toNat : ℝ) * 10) *
            ((l : ℝ) / (q : ℝ)) * (q : ℝ) ^ d.toNat * (S₁.card : ℝ) +
          (13 * d.toReal * (3 : ℝ) ^ d.toNat) * (τ₀ + 1 / (N_read : ℝ)) *
            (q : ℝ) ^ d.toNat * (S₁.card : ℝ)) +
          (2 * (d.toNat : ℝ) * A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ) +
          d.toReal * ((3 : ℝ) ^ d.toNat * (d.toNat : ℝ) * 5) *
            A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ)) := by ring
      refine (hadd_all.trans (le_of_eq heq_mid)).trans (hadd_rhs.trans (le_of_eq (by ring)))
    have hm := mul_le_mul_of_nonneg_right hcoef_le (nsq_nonneg f)
    linarith only [hm]
  linarith only [hmean_all, hmean_err]

end ExteriorExchangeStep1

/-! ### Part 3: Step 3 — Isolated `[II]` fixed-shift input and Equation (4.12) for `truncPair` -/

section Step3OneBodyReduction

/-- Open single-wave spin-label one-body kinetic comparison of `[II, Sections 6–9.2]`
at a fixed cell-partition shift `v` on `(ℤ / Lℤ)^3`, before selective cell-exchange reading,
spatial truncation to `Ω_σ`, or translation averaging over `v`:
for every complex wave `g : TJConf (Sites .d3 L) → ℂ` and Lipschitz cutoff `ϕ : Sites .d3 L → [0, 1]`,
the `spinLabelWeight`-weighted `allMeasure` integral of `qbar` on `(scalePair (rawPair ...) ϕ hϕ)`
is bounded by `(1 + C_II * δ') * weightedKinetic .d3 R ϕ g` plus `C_II * δ' * l` times the
cell-wall hopping `weightedWallKinetic .d3 l v R ϕ g` plus an unweighted occupation error on the enlarged support. -/
def SpinLabelOneBodyFixedShift (L l : ℕ) [NeZero L] (W : Window) (R δ' C_II r L_ϕ : ℝ) : Prop :=
  ∀ (v : Sites .d3 L) (ϕ : Sites .d3 L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1)
    (A : Region .d3 L), (∀ x, ϕ x ≠ 0 → x ∈ A) →
    (∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ L_ϕ) →
    ∀ (g : TJConf (Sites .d3 L) → ℂ),
    (∫ ω, spinLabelWeight .d3 L l v g ω *
      (scalePair (rawPair .d3 L l v g ω) ϕ hϕ).qbar W R Finset.univ
      ∂allMeasure (Sites .d3 L) (Sites .d3 L)) ≤
    (1 + C_II * δ') * weightedKinetic .d3 R ϕ g +
      C_II * δ' * (l : ℝ) * weightedWallKinetic .d3 l v R ϕ g +
      C_II * δ' * occupation .d3 (thicken .d3 r A) g

/-- **Step 3 / Equation (4.12) for `truncPair` on `(ℤ / Lℤ)^3`:**
Assuming the pre-reading single-wave fixed-shift `[II]` estimate `SpinLabelOneBodyFixedShift`,
selective cell-exchange reading on `Y_zone = nonVoidZone .d3 L q u`, translation averaging over
`v ~ unifSiteLaw .d3 L`, and spatial truncation from `rawPair` to `truncPair` on
`Ω_{v,s} = lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s` unconditionally satisfy Eq. (4.12). -/
theorem step3_truncPair_qbar_le :
    ∃ C₃ : ℝ, 0 < C₃ ∧
      ∀ (L q l N_read : ℕ) [NeZero L] [NeZero N_read] (D : Grid .d3 L q) (W : Window)
        {J b τ₀ R δ' C_II r L_ϕ : ℝ} {u : Sites .d3 L → Kind},
        2 ≤ N_read → 1 ≤ l → 2 * l ≤ q → q ≤ L → 20 * (2 * l + 2) ≤ L →
        0 < τ₀ → 0 < R → 0 < δ' → δ' ≤ 1 → 0 ≤ C_II → 0 ≤ L_ϕ →
        (loopLen 3 (2 * l) : ℝ) ≤ r →
        SpinLabelOneBodyFixedShift L l W R δ' C_II r L_ϕ →
        ∀ (A : Region .d3 L) (ϕ : Sites .d3 L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1),
        (∀ x, ϕ x ≠ 0 → x ∈ A) →
        (∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ L_ϕ) →
        ∀ {f : Wave .d3 L},
        (∀ η, f η ≠ 0 → ∀ a ∈ corners .d3 L q, D.fits J b (u a) a (holes η)) →
        labelMean .d3 L l N_read (unifSiteLaw .d3 L) (nonVoidZone .d3 L q u) f
          (fun v s ω =>
            (scalePair
              (truncPair .d3 L l v
                (lowExchangeRegion .d3 L l N_read τ₀ v (nonVoidZone .d3 L q u) s)
                (readWave .d3 L l N_read v (nonVoidZone .d3 L q u) s f) ω)
              ϕ hϕ).qbar W R Finset.univ) ≤
        (1 + C₃ * (1 + C_II) * δ' +
          (C₃ / (δ' * τ₀)) * ((l : ℝ) / (W.s : ℝ)) ^ 2) * weightedKinetic .d3 R ϕ f +
        ((C₃ * (1 + C_II) / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) +
          (C₃ / (δ' * τ₀ * (N_read : ℝ))) * (R / (W.s : ℝ)) ^ 2) * weightedOccupation ϕ f +
        (C₃ * (1 + C_II) * δ' + (C₃ / (δ' * τ₀)) * (R / (W.s : ℝ)) ^ 2 * (l : ℝ) ^ 4 * L_ϕ ^ 2) *
          occupation .d3 (thicken .d3 r A) f := by
  obtain ⟨C_44, hC44, hout_44⟩ := weighted_outside_nonVoidZone_le .d3
  refine ⟨max 2500 (24 * C_44), by positivity, ?_⟩
  intro L q l N_read _ _ D W J b τ₀ R δ' C_II r L_ϕ u
    hN hl h2lq hqL hL hτ₀ hR hδ' hδ'1 hC_II hLϕ hr hII
    A ϕ hϕ hsupp hlip f hfits
  let Y_zone := nonVoidZone .d3 L q u
  let C₃ := max 2500 (24 * C_44)
  have hlL : l ≤ L := by omega
  have h2lL : 2 * l ≤ L := by omega
  have h1_inv : 1 + 1 / δ' ≤ 2 / δ' := by
    have : 1 ≤ 1 / δ' := (one_le_div hδ').mpr hδ'1
    linarith [show 1 / δ' + 1 / δ' = 2 / δ' by ring]
  have hWs_pos : (0 : ℝ) < W.s := by exact_mod_cast W.first
  -- Step 3c pointwise in `(v, s)`: integrate `qbar_scalePair_truncPair_le_rawPair` over `ω`
  have htrunc_v : ∀ v : Sites .d3 L,
      ∑ s : Sites .d3 L → ZMod N_read,
        (∫ ω, spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
          (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
            (readWave .d3 L l N_read v Y_zone s f) ω) ϕ hϕ).qbar W R Finset.univ
          ∂allMeasure (Sites .d3 L) (Sites .d3 L)) ≤
      (1 + δ') *
        ((1 + C_II * δ') *
          (∑ s : Sites .d3 L → ZMod N_read,
            weightedKinetic .d3 R ϕ (readWave .d3 L l N_read v Y_zone s f)) +
        C_II * δ' * ((l : ℝ) *
          ∑ s : Sites .d3 L → ZMod N_read,
            weightedWallKinetic .d3 l v R ϕ (readWave .d3 L l N_read v Y_zone s f)) +
        C_II * δ' * occupation .d3 (thicken .d3 r A) f) +
      (24 / δ') * (R / (W.s : ℝ)) ^ 2 *
        ((C_44 / τ₀) * ((l : ℝ) / R) ^ 2 * weightedKinetic .d3 R ϕ f +
          (C_44 / τ₀) * (l : ℝ) ^ 4 * L_ϕ ^ 2 * occupation .d3 (thicken .d3 r A) f +
          (13 / (τ₀ * (N_read : ℝ))) * weightedOccupation ϕ f) := by
    intro v
    have hper_s : ∀ s : Sites .d3 L → ZMod N_read,
        (∫ ω, spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
          (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
            (readWave .d3 L l N_read v Y_zone s f) ω) ϕ hϕ).qbar W R Finset.univ
          ∂allMeasure (Sites .d3 L) (Sites .d3 L)) ≤
        (1 + δ') *
          ((1 + C_II * δ') * weightedKinetic .d3 R ϕ (readWave .d3 L l N_read v Y_zone s f) +
            C_II * δ' * (l : ℝ) *
              weightedWallKinetic .d3 l v R ϕ (readWave .d3 L l N_read v Y_zone s f) +
            C_II * δ' * occupation .d3 (thicken .d3 r A) (readWave .d3 L l N_read v Y_zone s f)) +
        12 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 *
          (∫ ω, spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
            (scalePair (rawPair .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω) ϕ hϕ).localTrace
              (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)ᶜ
            ∂allMeasure (Sites .d3 L) (Sites .d3 L)) := by
      intro s
      let φ_s := readWave .d3 L l N_read v Y_zone s f
      let Ω_s := lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s
      have hi_tr := (integrable_spinLabelWeight_scalePair_truncPair (l := l)
        v Ω_s φ_s ϕ hϕ W R 0 Finset.univ).2.2.1
      have hi_raw := (integrable_spinLabelWeight_scalePair_rawPair (l := l)
        v φ_s ϕ hϕ W R 0 Finset.univ).2.2.1
      have hi_loc := (integrable_spinLabelWeight_scalePair_rawPair (l := l)
        v φ_s ϕ hϕ W R 0 Ω_sᶜ).1
      have hmono :
          (∫ ω, spinLabelWeight .d3 L l v φ_s ω *
            (scalePair (truncPair .d3 L l v Ω_s φ_s ω) ϕ hϕ).qbar W R Finset.univ
            ∂allMeasure (Sites .d3 L) (Sites .d3 L)) ≤
          (1 + δ') *
            (∫ ω, spinLabelWeight .d3 L l v φ_s ω *
              (scalePair (rawPair .d3 L l v φ_s ω) ϕ hϕ).qbar W R Finset.univ
              ∂allMeasure (Sites .d3 L) (Sites .d3 L)) +
          12 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 *
            (∫ ω, spinLabelWeight .d3 L l v φ_s ω *
              (scalePair (rawPair .d3 L l v φ_s ω) ϕ hϕ).localTrace Ω_sᶜ
              ∂allMeasure (Sites .d3 L) (Sites .d3 L)) := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (hi_raw.const_mul _) (hi_loc.const_mul _)]
        refine integral_mono hi_tr ((hi_raw.const_mul _).add (hi_loc.const_mul _)) fun ω => ?_
        have hq := mul_le_mul_of_nonneg_left
          (qbar_scalePair_truncPair_le_rawPair (l := l) W R hδ' v Ω_s φ_s ω ϕ hϕ)
          (spinLabelWeight_nonneg (l := l) v φ_s ω)
        linarith [show spinLabelWeight .d3 L l v φ_s ω *
            ((1 + δ') * (scalePair (rawPair .d3 L l v φ_s ω) ϕ hϕ).qbar W R Finset.univ +
              12 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 *
                (scalePair (rawPair .d3 L l v φ_s ω) ϕ hϕ).localTrace Ω_sᶜ) =
          (1 + δ') * (spinLabelWeight .d3 L l v φ_s ω *
            (scalePair (rawPair .d3 L l v φ_s ω) ϕ hϕ).qbar W R Finset.univ) +
          12 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 *
            (spinLabelWeight .d3 L l v φ_s ω *
              (scalePair (rawPair .d3 L l v φ_s ω) ϕ hϕ).localTrace Ω_sᶜ) by ring]
      exact hmono.trans (add_le_add (mul_le_mul_of_nonneg_left (hII v ϕ hϕ A hsupp hlip φ_s) (by positivity))
        le_rfl)
    have hsum_s := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hper_s s
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_s
    rw [sum_readWave_occupation (l := l) hN v Y_zone (thicken .d3 r A) f] at hsum_s
    have hout_v := hout_44 L q l N_read D hN hl h2lq hqL hL hτ₀ hR hLϕ
      (by simpa [Dim.toNat] using hr) v A ϕ hϕ hsupp
      (by simpa [Dim.toNat] using hlip) hfits
    have hout_nn : 0 ≤ ∑ s : Sites .d3 L → ZMod N_read,
        ∫ ω, spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
          (scalePair (rawPair .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω) ϕ hϕ).localTrace
            (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)ᶜ
          ∂allMeasure (Sites .d3 L) (Sites .d3 L) := by
      refine Finset.sum_nonneg fun s _ => integral_nonneg fun ω =>
        mul_nonneg (spinLabelWeight_nonneg (l := l) v _ ω) ?_
      exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
        (Complex.nonneg_iff.mp ((scalePair _ ϕ hϕ).positive.diag_nonneg (i := (x, i)))).1
    have h12 : 12 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 ≤ (24 / δ') * (R / (W.s : ℝ)) ^ 2 := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_inv (by norm_num : (0 : ℝ) ≤ 12))
        (sq_nonneg (R / (W.s : ℝ)))
      linarith [show 12 * (2 / δ') * (R / (W.s : ℝ)) ^ 2 = (24 / δ') * (R / (W.s : ℝ)) ^ 2 by ring]
    have hrem_le := mul_le_mul h12 hout_v hout_nn (by positivity)
    have hwall_assoc : C_II * δ' * (l : ℝ) *
        (∑ s : Sites .d3 L → ZMod N_read,
          weightedWallKinetic .d3 l v R ϕ (readWave .d3 L l N_read v Y_zone s f)) =
        C_II * δ' * ((l : ℝ) *
          ∑ s : Sites .d3 L → ZMod N_read,
            weightedWallKinetic .d3 l v R ϕ (readWave .d3 L l N_read v Y_zone s f)) := by ring
    linarith
  -- Bound `∑ s, weightedKinetic` for each `v` and take `(unifSiteLaw .d3 L).mean` over `v`
  unfold labelMean
  have hkin_s : ∀ v : Sites .d3 L,
      ∑ s : Sites .d3 L → ZMod N_read,
        weightedKinetic .d3 R ϕ (readWave .d3 L l N_read v Y_zone s f) ≤
      (1 + δ') * weightedKinetic .d3 R ϕ f +
        (384 / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) * weightedOccupation ϕ f := by
    intro v
    refine (sum_readWave_weightedKinetic_le hN hl hlL R hδ' v Y_zone ϕ f).trans (add_le_add le_rfl ?_)
    have hd3 : Dim.d3.toReal = 3 ∧ 2 * Dim.d3.toNat = 6 := ⟨rfl, rfl⟩
    rw [hd3.1, hd3.2]
    have hwo_nn : 0 ≤ weightedOccupation ϕ f :=
      Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (siteOccupation_nonneg x f)
    have hfac : (1 + 1 / δ') * (64 * 3) ≤ 384 / δ' := by
      have := mul_le_mul_of_nonneg_right h1_inv (by norm_num : (0 : ℝ) ≤ 192)
      linarith [show (2 / δ') * 192 = 384 / δ' by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (by positivity)) hwo_nn
  have hwall_m :
      (unifSiteLaw .d3 L).mean (fun v =>
        (l : ℝ) * ∑ s : Sites .d3 L → ZMod N_read,
          weightedWallKinetic .d3 l v R ϕ (readWave .d3 L l N_read v Y_zone s f)) ≤
      (1 + δ') * weightedKinetic .d3 R ϕ f +
        (384 / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) * weightedOccupation ϕ f := by
    refine (mean_mul_l_sum_readWave_weightedWallKinetic_le hN hl h2lL R hδ' Y_zone ϕ f).trans
      (add_le_add le_rfl ?_)
    have hd3 : Dim.d3.toReal = 3 ∧ 2 * Dim.d3.toNat = 6 := ⟨rfl, rfl⟩
    rw [hd3.1, hd3.2]
    have hwo_nn : 0 ≤ weightedOccupation ϕ f :=
      Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (siteOccupation_nonneg x f)
    have hfac : (1 + 1 / δ') * (64 * 3) ≤ 384 / δ' := by
      have := mul_le_mul_of_nonneg_right h1_inv (by norm_num : (0 : ℝ) ≤ 192)
      linarith [show (2 / δ') * 192 = 384 / δ' by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (by positivity)) hwo_nn
  have hmean_step :
      (unifSiteLaw .d3 L).mean (fun v =>
        ∑ s : Sites .d3 L → ZMod N_read,
          ∫ ω, spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
              (readWave .d3 L l N_read v Y_zone s f) ω) ϕ hϕ).qbar W R Finset.univ
            ∂allMeasure (Sites .d3 L) (Sites .d3 L)) ≤
      (1 + δ') *
        ((1 + C_II * δ') *
          ((1 + δ') * weightedKinetic .d3 R ϕ f +
            (384 / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) * weightedOccupation ϕ f) +
        C_II * δ' *
          ((1 + δ') * weightedKinetic .d3 R ϕ f +
            (384 / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) * weightedOccupation ϕ f) +
        C_II * δ' * occupation .d3 (thicken .d3 r A) f) +
      (24 / δ') * (R / (W.s : ℝ)) ^ 2 *
        ((C_44 / τ₀) * ((l : ℝ) / R) ^ 2 * weightedKinetic .d3 R ϕ f +
          (C_44 / τ₀) * (l : ℝ) ^ 4 * L_ϕ ^ 2 * occupation .d3 (thicken .d3 r A) f +
          (13 / (τ₀ * (N_read : ℝ))) * weightedOccupation ϕ f) := by
    let g_mid : Sites .d3 L → ℝ := fun v =>
      (1 + δ') *
        ((1 + C_II * δ') *
          ((1 + δ') * weightedKinetic .d3 R ϕ f +
            (384 / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) * weightedOccupation ϕ f) +
        C_II * δ' * ((l : ℝ) * ∑ s : Sites .d3 L → ZMod N_read,
          weightedWallKinetic .d3 l v R ϕ (readWave .d3 L l N_read v Y_zone s f)) +
        C_II * δ' * occupation .d3 (thicken .d3 r A) f) +
      (24 / δ') * (R / (W.s : ℝ)) ^ 2 *
        ((C_44 / τ₀) * ((l : ℝ) / R) ^ 2 * weightedKinetic .d3 R ϕ f +
          (C_44 / τ₀) * (l : ℝ) ^ 4 * L_ϕ ^ 2 * occupation .d3 (thicken .d3 r A) f +
          (13 / (τ₀ * (N_read : ℝ))) * weightedOccupation ϕ f)
    refine ((unifSiteLaw .d3 L).mean_le (g := g_mid) fun v _ => ?_).trans ?_
    · dsimp only [g_mid]
      exact (htrunc_v v).trans (add_le_add
        (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left (hkin_s v) (by positivity)) le_rfl) le_rfl)
          (by positivity)) le_rfl)
    · dsimp only [g_mid]
      have hw_le :
          (1 + δ') * (C_II * δ' *
            (unifSiteLaw .d3 L).mean (fun i =>
              (l : ℝ) * ∑ s : Sites .d3 L → ZMod N_read,
                weightedWallKinetic .d3 l i R ϕ (readWave .d3 L l N_read i Y_zone s f))) ≤
          (1 + δ') * (C_II * δ' *
            ((1 + δ') * weightedKinetic .d3 R ϕ f +
              (384 / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) *
                weightedOccupation ϕ f)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwall_m (by positivity)) (by positivity)
      rw [(unifSiteLaw .d3 L).mean_add, (unifSiteLaw .d3 L).mean_const,
        (unifSiteLaw .d3 L).mean_scale, (unifSiteLaw .d3 L).mean_add,
        (unifSiteLaw .d3 L).mean_const, (unifSiteLaw .d3 L).mean_add,
        (unifSiteLaw .d3 L).mean_const, (unifSiteLaw .d3 L).mean_scale]
      linarith only [hw_le]
  -- Simplify constants under `C₃ = max 2500 (24 * C_44)` and `0 < δ' ≤ 1`
  have hC1 : (2500 : ℝ) ≤ C₃ := le_max_left _ _
  have hC2 : 24 * C_44 ≤ C₃ := le_max_right _ _
  have hk_nn := weightedKinetic_nonneg (d := .d3) R ϕ f
  have hwo_nn : 0 ≤ weightedOccupation ϕ f :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (siteOccupation_nonneg x f)
  have hocc_nn : 0 ≤ occupation .d3 (thicken .d3 r A) f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hcancel_R : (24 / δ') * (R / (W.s : ℝ)) ^ 2 * ((C_44 / τ₀) * ((l : ℝ) / R) ^ 2) =
      (24 * C_44 / (δ' * τ₀)) * ((l : ℝ) / (W.s : ℝ)) ^ 2 := by
    field_simp [hR.ne', hWs_pos.ne', hδ'.ne', hτ₀.ne']
  have hc_kin :
      (1 + δ') * ((1 + C_II * δ') * (1 + δ') + C_II * δ' * (1 + δ')) +
        (24 * C_44 / (δ' * τ₀)) * ((l : ℝ) / (W.s : ℝ)) ^ 2 ≤
      1 + C₃ * (1 + C_II) * δ' + (C₃ / (δ' * τ₀)) * ((l : ℝ) / (W.s : ℝ)) ^ 2 := by
    have h1d_4 : (1 + δ') ^ 2 ≤ 4 := by nlinarith
    have hCδ : 0 ≤ C_II * δ' := mul_nonneg hC_II hδ'.le
    have h1 : (1 + δ') * ((1 + C_II * δ') * (1 + δ') + C_II * δ' * (1 + δ')) ≤
        1 + 8 * (1 + C_II) * δ' := by
      have hid : (1 + δ') * ((1 + C_II * δ') * (1 + δ') + C_II * δ' * (1 + δ')) =
          (1 + δ') ^ 2 + 2 * ((1 + δ') ^ 2 * (C_II * δ')) := by ring
      rw [hid]
      have h1d_3 : (1 + δ') ^ 2 ≤ 1 + 3 * δ' := by nlinarith
      have hm : (1 + δ') ^ 2 * (C_II * δ') ≤ 4 * (C_II * δ') :=
        mul_le_mul_of_nonneg_right h1d_4 hCδ
      linarith
    have h2 : 8 * (1 + C_II) * δ' ≤ C₃ * (1 + C_II) * δ' := by
      have h8 : (8 : ℝ) ≤ C₃ := by linarith [hC1]
      have hm := mul_le_mul_of_nonneg_right h8 (show 0 ≤ (1 + C_II) * δ' by positivity)
      linarith
    have h3 : (24 * C_44 / (δ' * τ₀)) * ((l : ℝ) / (W.s : ℝ)) ^ 2 ≤
        (C₃ / (δ' * τ₀)) * ((l : ℝ) / (W.s : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hC2 (by positivity)) (sq_nonneg _)
    linarith
  have ha : (1 + δ') * C_II * δ' ≤ C₃ * (1 + C_II) * δ' := by
    have hCδ : 0 ≤ C_II * δ' := mul_nonneg hC_II hδ'.le
    have hstep1 : (1 + δ') * (C_II * δ') ≤ 2 * (C_II * δ') :=
      mul_le_mul_of_nonneg_right (by linarith) hCδ
    have hstep2 : 2 * ((1 + C_II) * δ') ≤ C₃ * ((1 + C_II) * δ') :=
      mul_le_mul_of_nonneg_right (by linarith [hC1]) (by positivity)
    linarith
  have hc_wo :
        (1 + δ') * (1 + 2 * C_II * δ') * (384 / δ') *
          (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) +
        (24 / δ') * (R / (W.s : ℝ)) ^ 2 * (13 / (τ₀ * (N_read : ℝ))) ≤
        (C₃ * (1 + C_II) / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) +
        (C₃ / (δ' * τ₀ * (N_read : ℝ))) * (R / (W.s : ℝ)) ^ 2 := by
    have hb : (1 + δ') * (1 + 2 * C_II * δ') * (384 / δ') ≤ C₃ * (1 + C_II) / δ' := by
      have hnum : (1 + δ') * (1 + 2 * C_II * δ') * 384 ≤ C₃ * (1 + C_II) := by
        have hstep1 : 1 + 2 * C_II * δ' ≤ 2 * (1 + C_II) := by nlinarith
        have hstep2 : (1 + δ') * (1 + 2 * C_II * δ') ≤ 2 * (2 * (1 + C_II)) :=
          mul_le_mul (by linarith) hstep1 (by positivity) (by norm_num)
        have hstep3 : 1536 * (1 + C_II) ≤ C₃ * (1 + C_II) :=
          mul_le_mul_of_nonneg_right (by linarith [hC1]) (by positivity)
        linarith
      calc
        (1 + δ') * (1 + 2 * C_II * δ') * (384 / δ')
          = ((1 + δ') * (1 + 2 * C_II * δ') * 384) / δ' := by ring
        _ ≤ (C₃ * (1 + C_II)) / δ' := div_le_div_of_nonneg_right hnum hδ'.le
    have hc : (24 / δ') * (R / (W.s : ℝ)) ^ 2 * (13 / (τ₀ * (N_read : ℝ))) ≤
        (C₃ / (δ' * τ₀ * (N_read : ℝ))) * (R / (W.s : ℝ)) ^ 2 := by
      have h312 : (312 : ℝ) ≤ C₃ := by linarith
      calc
        (24 / δ') * (R / (W.s : ℝ)) ^ 2 * (13 / (τ₀ * (N_read : ℝ)))
          = (312 / (δ' * τ₀ * (N_read : ℝ))) * (R / (W.s : ℝ)) ^ 2 := by ring
        _ ≤ (C₃ / (δ' * τ₀ * (N_read : ℝ))) * (R / (W.s : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right h312 (by positivity)) (sq_nonneg _)
    exact add_le_add (mul_le_mul_of_nonneg_right hb (by positivity)) hc
  have hc_lip :
      (24 / δ') * (R / (W.s : ℝ)) ^ 2 * ((C_44 / τ₀) * (l : ℝ) ^ 4 * L_ϕ ^ 2) ≤
        (C₃ / (δ' * τ₀)) * (R / (W.s : ℝ)) ^ 2 * (l : ℝ) ^ 4 * L_ϕ ^ 2 := by
    calc
      (24 / δ') * (R / (W.s : ℝ)) ^ 2 * ((C_44 / τ₀) * (l : ℝ) ^ 4 * L_ϕ ^ 2)
        = ((24 * C_44) / (δ' * τ₀)) * ((R / (W.s : ℝ)) ^ 2 * (l : ℝ) ^ 4 * L_ϕ ^ 2) := by ring
      _ ≤ (C₃ / (δ' * τ₀)) * ((R / (W.s : ℝ)) ^ 2 * (l : ℝ) ^ 4 * L_ϕ ^ 2) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hC2 (by positivity)) (by positivity)
      _ = (C₃ / (δ' * τ₀)) * (R / (W.s : ℝ)) ^ 2 * (l : ℝ) ^ 4 * L_ϕ ^ 2 := by ring
  refine hmean_step.trans ?_
  have hexp_rhs :
      (1 + δ') *
        ((1 + C_II * δ') *
          ((1 + δ') * weightedKinetic .d3 R ϕ f +
            (384 / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) * weightedOccupation ϕ f) +
        C_II * δ' *
          ((1 + δ') * weightedKinetic .d3 R ϕ f +
            (384 / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) * weightedOccupation ϕ f) +
        C_II * δ' * occupation .d3 (thicken .d3 r A) f) +
      (24 / δ') * (R / (W.s : ℝ)) ^ 2 *
        ((C_44 / τ₀) * ((l : ℝ) / R) ^ 2 * weightedKinetic .d3 R ϕ f +
          (C_44 / τ₀) * (l : ℝ) ^ 4 * L_ϕ ^ 2 * occupation .d3 (thicken .d3 r A) f +
          (13 / (τ₀ * (N_read : ℝ))) * weightedOccupation ϕ f) =
      ((1 + δ') * ((1 + C_II * δ') * (1 + δ') + C_II * δ' * (1 + δ')) +
        (24 / δ') * (R / (W.s : ℝ)) ^ 2 * ((C_44 / τ₀) * ((l : ℝ) / R) ^ 2)) *
        weightedKinetic .d3 R ϕ f +
      ((1 + δ') * (1 + 2 * C_II * δ') * (384 / δ') *
          (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) +
        (24 / δ') * (R / (W.s : ℝ)) ^ 2 * (13 / (τ₀ * (N_read : ℝ)))) *
        weightedOccupation ϕ f +
      ((1 + δ') * C_II * δ' + (24 / δ') * (R / (W.s : ℝ)) ^ 2 * ((C_44 / τ₀) * (l : ℝ) ^ 4 * L_ϕ ^ 2)) *
        occupation .d3 (thicken .d3 r A) f := by ring
  rw [hexp_rhs, hcancel_R]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right hc_kin hk_nn)
    (mul_le_mul_of_nonneg_right hc_wo hwo_nn))
    (mul_le_mul_of_nonneg_right (add_le_add ha hc_lip) hocc_nn)

end Step3OneBodyReduction

/-! ### Part 4: Step 4 & Proposition 4.6 — The reduction on the exterior -/

section Proposition46

open Classical in
/-- Set `𝒮₁` of Proposition 4.6: non-void `q`-cubes `Q` whose enlarged cube `Q⁺` meets `Iᶜ`
for some outcome `I` in the support of `π`. -/
def extNonVoidCubes (d : Dim) (L q : ℕ) [NeZero L]
    (π : Law (Region d L)) (u : Sites d L → Kind) : Finset (Sites d L) :=
  (nonVoidCubes d L q u).filter fun c =>
    ∃ I : Region d L, 0 < π.weight I ∧ ((enlarged d L q c) ∩ Iᶜ).Nonempty

lemma extNonVoidCubes_subset_nonVoidCubes {d : Dim} {L q : ℕ} [NeZero L]
    (π : Law (Region d L)) (u : Sites d L → Kind) :
    extNonVoidCubes d L q π u ⊆ nonVoidCubes d L q u :=
  Finset.filter_subset _ _

lemma extNonVoidCubes_subset_corners {d : Dim} {L q : ℕ} [NeZero L]
    (π : Law (Region d L)) (u : Sites d L → Kind) :
    extNonVoidCubes d L q π u ⊆ corners d L q :=
  (extNonVoidCubes_subset_nonVoidCubes π u).trans (Finset.filter_subset _ _)

lemma inter_nonVoidZone_subset_extNonVoidCubes {d : Dim} {L q : ℕ} [NeZero L]
    (π : Law (Region d L)) (u : Sites d L → Kind) {I : Region d L} (hI : 0 < π.weight I) :
    Iᶜ ∩ nonVoidZone d L q u ⊆ (extNonVoidCubes d L q π u).biUnion (enlarged d L q) := by
  intro z hz
  obtain ⟨hz_E, hz_Y⟩ := Finset.mem_inter.mp hz
  obtain ⟨c, hc_nv, hz_enl⟩ := Finset.mem_biUnion.mp hz_Y
  refine Finset.mem_biUnion.mpr ⟨c, ?_, hz_enl⟩
  unfold extNonVoidCubes
  exact Finset.mem_filter.mpr ⟨hc_nv, I, hI, ⟨z, Finset.mem_inter.mpr ⟨hz_enl, hz_E⟩⟩⟩

private lemma exists_offset_of_torusMaxDist_le {d : Dim} {L q : ℕ} [NeZero L]
    {x y : Sites d L} (hdist : torusMaxDist x y ≤ q) :
    ∃ u_off : Fin d.toNat → ℤ,
      (∀ j, |u_off j| ≤ (q : ℤ)) ∧ y = x + fun j => (u_off j : ZMod L) := by
  have hcoord : ∀ j : Fin d.toNat, ∃ u_j : ℤ,
      |u_j| ≤ (q : ℤ) ∧ y j = x j + (u_j : ZMod L) := by
    intro j
    have hcd : Whitney.coordDist (y j) (x j) ≤ q :=
      (Whitney.coordDist_le_torusMaxDist y x j).trans
        (by simpa [Whitney.torusMaxDist_comm] using hdist)
    let δ_yx : ZMod L := y j - x j
    let d_j : ℤ := if δ_yx.val ≤ L - δ_yx.val then (δ_yx.val : ℤ) else -((L - δ_yx.val : ℕ) : ℤ)
    have hd_abs : |d_j| ≤ (Whitney.coordDist (y j) (x j) : ℤ) := by
      dsimp only [d_j]
      unfold Whitney.coordDist
      by_cases hle : δ_yx.val ≤ L - δ_yx.val
      · have hmin : min (y j - x j).val (L - (y j - x j).val) = δ_yx.val := min_eq_left hle
        rw [ite_eq_left hle, hmin, abs_of_nonneg (Nat.cast_nonneg _)]
      · have hle' : L - δ_yx.val ≤ δ_yx.val := by omega
        have hmin : min (y j - x j).val (L - (y j - x j).val) = L - δ_yx.val := min_eq_right hle'
        rw [ite_eq_right hle, hmin, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    have hd_eq : y j - x j = (d_j : ZMod L) := by
      dsimp only [d_j]
      split_ifs with hle
      · simp [δ_yx]
      · rw [Int.cast_neg, Int.cast_natCast, Nat.cast_sub (ZMod.val_lt δ_yx).le,
          ZMod.natCast_self, ZMod.natCast_zmod_val]
        dsimp only [δ_yx]; ring
    exact ⟨d_j, hd_abs.trans (by exact_mod_cast hcd), by linear_combination hd_eq⟩
  choose u_off hu_bd hu_eq using hcoord
  exact ⟨u_off, hu_bd, funext hu_eq⟩

/-- Every hole in `thicken d r A` (where `r ≤ q` and `A ⊆ {x | extProfile π x ≠ 0}`) lies in a
cube of `extNonVoidCubes d L q π u`, so both `weightedOccupation ϕ f` and
`occupation d (thicken d r A) f` are controlled by `cubeWeight D J f (extNonVoidCubes d L q π u)`. -/
lemma occupation_thicken_le_extNonVoidCubes {d : Dim} {L q : ℕ} [NeZero L]
    (D : Grid d L q) (hqL : q ≤ L) {J b r : ℝ} (hJ : 0 < J) (hr : 0 ≤ r) (hrq : r ≤ (q : ℝ))
    (π : Law (Region d L)) {u : Sites d L → Kind}
    {A : Region d L} (hA : ∀ x ∈ A, extProfile π x ≠ 0)
    {f : Wave d L}
    (hfits : ∀ η, f η ≠ 0 → ∀ a ∈ corners d L q, D.fits J b (u a) a (holes η)) :
    occupation d (thicken d r A) f ≤
      (2 : ℝ) ^ d.toNat * rhoStarConst d * width d J q ^ d.toNat *
        cubeWeight D J f (extNonVoidCubes d L q π u) ∧
    occupation d A f ≤
      (2 : ℝ) ^ d.toNat * rhoStarConst d * width d J q ^ d.toNat *
        cubeWeight D J f (extNonVoidCubes d L q π u) := by
  have hsub_occ : occupation d (thicken d r A) f ≤
      occupation d ((extNonVoidCubes d L q π u).biUnion (cube q)) f := by
    unfold occupation
    refine Finset.sum_le_sum fun η _ => ?_
    by_cases hfn : f η = 0
    · simp [hfn]
    · refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) (sq_nonneg _)
      intro y hy
      obtain ⟨hy_h, hy_th⟩ := Finset.mem_inter.mp hy
      obtain ⟨hc_nv, _⟩ := hole_mem_nonVoidZone D (hfits η hfn) hy_h
      have hc_cor : siteCorner q y ∈ corners d L q := (Finset.mem_filter.mp hc_nv).1
      have hy_cube : y ∈ cube q (siteCorner q y) := mem_cube_siteCorner D.positive y
      obtain ⟨x, hx_A, hyx_d⟩ := (Finset.mem_filter.mp hy_th).2
      have hdist_q : torusMaxDist y x ≤ q := by
        exact_mod_cast hyx_d.trans hrq
      obtain ⟨u_off, hu_bd, hx_eq⟩ := exists_offset_of_torusMaxDist_le hdist_q
      have hx_enl : x ∈ enlarged d L q (siteCorner q y) :=
        mem_enlarged_of_offset hc_cor D.positive D.divides hqL hy_cube u_off hu_bd hx_eq
      have hex_I : ∃ I : Region d L, 0 < π.weight I ∧ x ∈ Iᶜ := by
        by_contra hall
        push Not at hall
        have hsq0 : extProfile π x ^ 2 = 0 := by
          rw [extProfile_sq]
          unfold Law.mean
          refine Finset.sum_eq_zero fun I _ => ?_
          rcases (π.nonnegative I).eq_or_lt with h0 | hpos
          · rw [← h0, zero_mul]
          · simp [hall I hpos]
        exact hA x hx_A (sq_eq_zero_iff.mp hsq0)
      obtain ⟨I, hI, hx_Ic⟩ := hex_I
      have hc_S₁ : siteCorner q y ∈ extNonVoidCubes d L q π u := by
        unfold extNonVoidCubes
        exact Finset.mem_filter.mpr ⟨hc_nv, I, hI, ⟨x, Finset.mem_inter.mpr ⟨hx_enl, hx_Ic⟩⟩⟩
      exact Finset.mem_inter.mpr ⟨hy_h, Finset.mem_biUnion.mpr ⟨siteCorner q y, hc_S₁, hy_cube⟩⟩
  have hA_sub_th : A ⊆ thicken d r A := by
    intro x hx
    have h0 : (torusMaxDist x x : ℝ) = 0 := by simp [torusMaxDist]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, x, hx, h0.le.trans hr⟩
  have hocc_A : occupation d A f ≤ occupation d (thicken d r A) f := by
    simp_rw [← sum_siteOccupation_eq _ f]
    exact Finset.sum_le_sum_of_subset_of_nonneg hA_sub_th fun z _ _ => siteOccupation_nonneg z f
  have hcw := occupation_biUnion_le_cubeWeight D hJ f (extNonVoidCubes_subset_corners π u)
  exact ⟨hsub_occ.trans hcw, (hocc_A.trans hsub_occ).trans hcw⟩

private lemma prop_4_6_coeff_bounds
    {C₁ C₃ C₄₄ M_occ C_red R Ws q_r l_r N_r μ δ δ' τ₀ A C_II C_φ C_ψ s₁ cw₁ cw₂ : ℝ}
    (hC₁ : 0 < C₁) (hC₃ : 0 < C₃) (hC₄₄ : 0 < C₄₄) (hM_occ : 0 < M_occ)
    (hC_red_eq : C_red = max (max C₁ (max C₃ C₄₄))
      (max ((C₁ + C₃ + 13 * C₄₄ + 16) * (1 + M_occ)) (24 * (1 + M_occ))))
    (hRWs_one : 1 ≤ (R / Ws) ^ 2) (hl_nn : 0 ≤ l_r) (hN_pos : 0 < N_r) (hs₁_pos : 0 < s₁)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδ' : 0 < δ') (hδ'1 : δ' ≤ 1) (hτ₀ : 0 < τ₀)
    (hA : 0 ≤ A) (hC_II : 0 ≤ C_II) (hCφ : 0 ≤ C_φ) (hCψ : 0 ≤ C_ψ)
    (hcw₁ : 0 ≤ cw₁) (hcw₂ : 0 ≤ cw₂) (hR : 0 < R)
    (hkin_abs :
      (1 - δ / 2) * (1 + C_red * (1 + C_II) * δ' + (C_red / (δ' * τ₀)) * (l_r / Ws) ^ 2) +
        |R ^ 2 * μ| * (C_red / τ₀) * (l_r / R) ^ 2 ≤ 1 - δ')
    (hsmall :
      τ₀ + 1 / N_r + 1 / l_r + l_r / q_r +
        (1 + C_II) * δ' +
        ((1 + C_II) / δ') * (R ^ 2 * N_r ^ 2 / l_r ^ 6) +
        (1 + |R ^ 2 * μ|) * (1 / (δ' * τ₀ * N_r)) * (R / Ws) ^ 2 +
        (1 + |R ^ 2 * μ|) * (1 / (δ' * τ₀)) * (R / Ws) ^ 2 *
          (l_r ^ 4 * (1 + C_φ + C_ψ) ^ 2 / q_r ^ 2) ≤ δ)
    (hlq_nn : 0 ≤ 1 / l_r ∧ 0 ≤ l_r / q_r) :
    ((1 - δ / 2) *
      (1 + C₃ * (1 + C_II) * δ' + (C₃ / (δ' * τ₀)) * (l_r / Ws) ^ 2) +
      |R ^ 2 * μ| * ((C₄₄ / τ₀) * (l_r / R) ^ 2) ≤ 1 - δ') ∧
    (C₁ * (τ₀ + 1 / N_r + 1 / l_r + l_r / q_r) * s₁ ^ 3 * cw₁ +
      (1 - δ / 2) *
        ((C₃ * (1 + C_II) * δ' +
          (C₃ * (1 + C_II) / δ') * (R ^ 2 * N_r ^ 2 / l_r ^ 6) +
          (C₃ / (δ' * τ₀ * N_r)) * (R / Ws) ^ 2 +
          (C₃ / (δ' * τ₀)) * (R / Ws) ^ 2 *
            (l_r ^ 4 * (C_φ + C_ψ) ^ 2 / q_r ^ 2)) *
          (M_occ * s₁ ^ 3 * cw₁)) +
      (δ' + δ * |R ^ 2 * μ| +
        |R ^ 2 * μ| * ((C₄₄ / τ₀) * (l_r ^ 4 * (C_φ + C_ψ) ^ 2 / q_r ^ 2) +
          13 / (τ₀ * N_r))) *
        (M_occ * s₁ ^ 3 * cw₁) ≤
      C_red * (1 + |R ^ 2 * μ|) * δ * s₁ ^ 3 * cw₁) ∧
    (C₁ * A * (l_r / R) * s₁ ^ 2 * cw₂ +
      ((C_φ / 2 + 3 * C_φ ^ 2 + 6 * C_ψ ^ 2) * M_occ) * s₁ * cw₂ +
      (1 - δ / 2) * (((3 / 2) * C_φ * M_occ) * s₁ * cw₂) ≤
      C_red * (1 + C_φ + C_φ ^ 2 + C_ψ ^ 2 + A * (l_r / R) * s₁) * s₁ * cw₂) := by
  have hC₃_le : C₃ ≤ C_red := by
    rw [hC_red_eq]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hC₄₄_le : C₄₄ ≤ C_red := by
    rw [hC_red_eq]; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hC₁_le : C₁ ≤ C_red := by
    rw [hC_red_eq]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hK_big_le : (C₁ + C₃ + 13 * C₄₄ + 16) * (1 + M_occ) ≤ C_red := by
    rw [hC_red_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
  have h24_le : 24 * (1 + M_occ) ≤ C_red := by
    rw [hC_red_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hkin_total :
      (1 - δ / 2) *
        (1 + C₃ * (1 + C_II) * δ' + (C₃ / (δ' * τ₀)) * (l_r / Ws) ^ 2) +
        |R ^ 2 * μ| * ((C₄₄ / τ₀) * (l_r / R) ^ 2) ≤ 1 - δ' := by
    refine le_trans ?_ hkin_abs
    have h1mk : 0 ≤ 1 - δ / 2 := by linarith only [hδ1]
    have ha : C₃ * (1 + C_II) * δ' ≤ C_red * (1 + C_II) * δ' :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₃_le (by linarith only [hC_II])) hδ'.le
    have hb : (C₃ / (δ' * τ₀)) * (l_r / Ws) ^ 2 ≤
        (C_red / (δ' * τ₀)) * (l_r / Ws) ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC₃_le (mul_pos hδ' hτ₀).le) (sq_nonneg _)
    have hc : |R ^ 2 * μ| * ((C₄₄ / τ₀) * (l_r / R) ^ 2) ≤
        |R ^ 2 * μ| * (C_red / τ₀) * (l_r / R) ^ 2 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC₄₄_le hτ₀.le) (sq_nonneg _))
        (abs_nonneg _)
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ha) hb) h1mk) hc
  refine ⟨hkin_total, ?_, ?_⟩
  · have h1mk_le1 : 1 - δ / 2 ≤ 1 := by linarith only [hδ]
    have hsq_le : (C_φ + C_ψ) ^ 2 ≤ (1 + C_φ + C_ψ) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg hCφ hCψ) (by linarith only [hCφ, hCψ]) 2
    have hδ'_inv1 : 1 ≤ 1 / δ' := (one_le_div hδ').mpr hδ'1
    have hfac1 : 1 ≤ (1 / δ') * (R / Ws) ^ 2 :=
      one_le_mul_of_one_le_of_one_le hδ'_inv1 hRWs_one
    have hR44_lip :
        (C₄₄ / τ₀) * (l_r ^ 4 * (C_φ + C_ψ) ^ 2 / q_r ^ 2) ≤
          C₄₄ * ((1 / (δ' * τ₀)) * (R / Ws) ^ 2 *
            (l_r ^ 4 * (1 + C_φ + C_ψ) ^ 2 / q_r ^ 2)) := by
      have hbase : l_r ^ 4 * (C_φ + C_ψ) ^ 2 / q_r ^ 2 ≤
          l_r ^ 4 * (1 + C_φ + C_ψ) ^ 2 / q_r ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (pow_nonneg hl_nn 4))
          (sq_nonneg _)
      have hbase_nn : 0 ≤ l_r ^ 4 * (1 + C_φ + C_ψ) ^ 2 / q_r ^ 2 :=
        div_nonneg (mul_nonneg (pow_nonneg hl_nn 4) (sq_nonneg _)) (sq_nonneg _)
      calc
        (C₄₄ / τ₀) * (l_r ^ 4 * (C_φ + C_ψ) ^ 2 / q_r ^ 2)
          ≤ (C₄₄ / τ₀) * (l_r ^ 4 * (1 + C_φ + C_ψ) ^ 2 / q_r ^ 2) :=
            mul_le_mul_of_nonneg_left hbase (div_nonneg hC₄₄.le hτ₀.le)
        _ = (C₄₄ / τ₀) * (1 * (l_r ^ 4 * (1 + C_φ + C_ψ) ^ 2 / q_r ^ 2)) := by ring
        _ ≤ (C₄₄ / τ₀) * (((1 / δ') * (R / Ws) ^ 2) *
              (l_r ^ 4 * (1 + C_φ + C_ψ) ^ 2 / q_r ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hfac1 hbase_nn) (div_nonneg hC₄₄.le hτ₀.le)
        _ = C₄₄ * ((1 / (δ' * τ₀)) * (R / Ws) ^ 2 *
              (l_r ^ 4 * (1 + C_φ + C_ψ) ^ 2 / q_r ^ 2)) := by ring
    have hR44_N :
        13 / (τ₀ * N_r) ≤ 13 * ((1 / (δ' * τ₀ * N_r)) * (R / Ws) ^ 2) := by
      calc
        13 / (τ₀ * N_r) = (13 / (τ₀ * N_r)) * 1 := by ring
        _ ≤ (13 / (τ₀ * N_r)) * ((1 / δ') * (R / Ws) ^ 2) :=
            mul_le_mul_of_nonneg_left hfac1 (by positivity)
        _ = 13 * ((1 / (δ' * τ₀ * N_r)) * (R / Ws) ^ 2) := by ring
    let K_big : ℝ := C₁ + C₃ + 13 * C₄₄ + 16
    have hpos_cw : 0 ≤ s₁ ^ 3 * cw₁ := mul_nonneg (pow_nonneg hs₁_pos.le 3) hcw₁
    let A₁ := τ₀ + 1 / N_r + 1 / l_r + l_r / q_r
    let A₂ := (1 + C_II) * δ'
    let A₃ := ((1 + C_II) / δ') * (R ^ 2 * N_r ^ 2 / l_r ^ 6)
    let A₄ := (1 / (δ' * τ₀ * N_r)) * (R / Ws) ^ 2
    let A₅ := (1 / (δ' * τ₀)) * (R / Ws) ^ 2 * (l_r ^ 4 * (1 + C_φ + C_ψ) ^ 2 / q_r ^ 2)
    have hA₁ : 0 ≤ A₁ := add_nonneg (add_nonneg (add_nonneg hτ₀.le (by positivity)) hlq_nn.1) hlq_nn.2
    have hA₂ : 0 ≤ A₂ := mul_nonneg (by linarith only [hC_II]) hδ'.le
    have hA₃ : 0 ≤ A₃ := mul_nonneg (div_nonneg (by linarith only [hC_II]) hδ'.le)
      (div_nonneg (mul_nonneg (sq_nonneg R) (sq_nonneg N_r)) (pow_nonneg hl_nn 6))
    have hA₄ : 0 ≤ A₄ := mul_nonneg (by positivity) (sq_nonneg _)
    have hA₅ : 0 ≤ A₅ := mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (div_nonneg (mul_nonneg (pow_nonneg hl_nn 4) (sq_nonneg _)) (sq_nonneg _))
    let X_small : ℝ := A₁ + A₂ + A₃ + (1 + |R ^ 2 * μ|) * A₄ + (1 + |R ^ 2 * μ|) * A₅
    have hX_le_δ : X_small ≤ δ := by
      refine le_trans (le_of_eq ?_) hsmall
      dsimp only [X_small, A₁, A₂, A₃, A₄, A₅]; ring
    have hcoeff_S₁ :
        C₁ * A₁ +
        (1 - δ / 2) *
          ((C₃ * A₂ + C₃ * A₃ + C₃ * A₄ +
            (C₃ / (δ' * τ₀)) * (R / Ws) ^ 2 * (l_r ^ 4 * (C_φ + C_ψ) ^ 2 / q_r ^ 2)) * M_occ) +
        (δ' + δ * |R ^ 2 * μ| +
          |R ^ 2 * μ| * ((C₄₄ / τ₀) * (l_r ^ 4 * (C_φ + C_ψ) ^ 2 / q_r ^ 2) +
            13 / (τ₀ * N_r))) * M_occ ≤
        C_red * (1 + |R ^ 2 * μ|) * δ := by
      have hdrop_1mk :
          (1 - δ / 2) *
            ((C₃ * A₂ + C₃ * A₃ + C₃ * A₄ +
              (C₃ / (δ' * τ₀)) * (R / Ws) ^ 2 * (l_r ^ 4 * (C_φ + C_ψ) ^ 2 / q_r ^ 2)) * M_occ) ≤
          (C₃ * A₂ + C₃ * A₃ + C₃ * A₄ + C₃ * A₅) * M_occ := by
        have h1 : (C₃ / (δ' * τ₀)) * (R / Ws) ^ 2 * (l_r ^ 4 * (C_φ + C_ψ) ^ 2 / q_r ^ 2) ≤
            C₃ * A₅ := by
          dsimp only [A₅]
          have hbase : l_r ^ 4 * (C_φ + C_ψ) ^ 2 / q_r ^ 2 ≤
              l_r ^ 4 * (1 + C_φ + C_ψ) ^ 2 / q_r ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (pow_nonneg hl_nn 4))
              (sq_nonneg _)
          calc
            (C₃ / (δ' * τ₀)) * (R / Ws) ^ 2 * (l_r ^ 4 * (C_φ + C_ψ) ^ 2 / q_r ^ 2)
              ≤ (C₃ / (δ' * τ₀)) * (R / Ws) ^ 2 *
                  (l_r ^ 4 * (1 + C_φ + C_ψ) ^ 2 / q_r ^ 2) :=
                mul_le_mul_of_nonneg_left hbase
                  (mul_nonneg (div_nonneg hC₃.le (mul_pos hδ' hτ₀).le) (sq_nonneg _))
            _ = C₃ * ((1 / (δ' * τ₀)) * (R / Ws) ^ 2 *
                  (l_r ^ 4 * (1 + C_φ + C_ψ) ^ 2 / q_r ^ 2)) := by ring
        have hnn_sum : 0 ≤ (C₃ * A₂ + C₃ * A₃ + C₃ * A₄ +
            (C₃ / (δ' * τ₀)) * (R / Ws) ^ 2 * (l_r ^ 4 * (C_φ + C_ψ) ^ 2 / q_r ^ 2)) * M_occ :=
          mul_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hC₃.le hA₂)
            (mul_nonneg hC₃.le hA₃)) (mul_nonneg hC₃.le hA₄))
            (mul_nonneg (mul_nonneg (div_nonneg hC₃.le (mul_pos hδ' hτ₀).le) (sq_nonneg _))
              (div_nonneg (mul_nonneg (pow_nonneg hl_nn 4) (sq_nonneg _)) (sq_nonneg _)))) hM_occ.le
        exact (mul_le_of_le_one_left hnn_sum h1mk_le1).trans
          (mul_le_mul_of_nonneg_right (add_le_add le_rfl h1) hM_occ.le)
      have h44_comb :
          |R ^ 2 * μ| * ((C₄₄ / τ₀) * (l_r ^ 4 * (C_φ + C_ψ) ^ 2 / q_r ^ 2) +
            13 / (τ₀ * N_r)) ≤
          (13 * C₄₄ + 13) * (|R ^ 2 * μ| * A₅ + |R ^ 2 * μ| * A₄) := by
        have hm1 := mul_le_mul_of_nonneg_left (add_le_add hR44_lip hR44_N) (abs_nonneg (R ^ 2 * μ))
        have hma := mul_le_mul_of_nonneg_right (show C₄₄ ≤ 13 * C₄₄ + 13 by linarith only [hC₄₄])
          (mul_nonneg (abs_nonneg (R ^ 2 * μ)) hA₅)
        have hmb := mul_le_mul_of_nonneg_right (show (13 : ℝ) ≤ 13 * C₄₄ + 13 by linarith only [hC₄₄])
          (mul_nonneg (abs_nonneg (R ^ 2 * μ)) hA₄)
        refine hm1.trans ?_
        have hdist :
            |R ^ 2 * μ| * (C₄₄ * A₅ + 13 * A₄) =
              C₄₄ * (|R ^ 2 * μ| * A₅) + 13 * (|R ^ 2 * μ| * A₄) := by ring
        rw [show |R ^ 2 * μ| *
            (C₄₄ * ((1 / (δ' * τ₀)) * (R / Ws) ^ 2 * (l_r ^ 4 * (1 + C_φ + C_ψ) ^ 2 / q_r ^ 2)) +
            13 * ((1 / (δ' * τ₀ * N_r)) * (R / Ws) ^ 2)) =
            |R ^ 2 * μ| * (C₄₄ * A₅ + 13 * A₄) from rfl, hdist]
        exact (add_le_add hma hmb).trans (le_of_eq (by ring))
      have hM1 : 1 ≤ 1 + M_occ := by linarith only [hM_occ]
      have hM2 : M_occ ≤ 1 + M_occ := by linarith only []
      have hδ'_le_A₂ : δ' ≤ A₂ := by
        dsimp only [A₂]; linarith only [mul_nonneg hC_II hδ'.le]
      have hsum_K :
          C₁ * A₁ + (C₃ * A₂ + C₃ * A₃ + C₃ * A₄ + C₃ * A₅) * M_occ +
          (δ' + (13 * C₄₄ + 13) * (|R ^ 2 * μ| * A₅ + |R ^ 2 * μ| * A₄)) * M_occ ≤
          (K_big - 1) * (1 + M_occ) * X_small := by
        let K₁ := C₁ + C₃ + 13 * C₄₄ + 15
        have hK₁_pos : 0 ≤ K₁ := by dsimp only [K₁]; positivity
        have t1 : C₁ * A₁ ≤ K₁ * (1 + M_occ) * A₁ :=
          mul_le_mul_of_nonneg_right
            (le_trans (by dsimp only [K₁]; linarith only [hC₃, hC₄₄])
              (le_mul_of_one_le_right hK₁_pos hM1)) hA₁
        have t2 : (C₃ * A₂ + δ') * M_occ ≤ K₁ * (1 + M_occ) * A₂ := by
          have hs1 : C₃ * A₂ + δ' ≤ K₁ * A₂ := by
            have hc : (C₃ + 1) * A₂ ≤ K₁ * A₂ :=
              mul_le_mul_of_nonneg_right (by dsimp only [K₁]; linarith only [hC₁, hC₄₄]) hA₂
            linarith only [hδ'_le_A₂, hc]
          exact (mul_le_mul_of_nonneg_right hs1 hM_occ.le).trans
            ((mul_le_mul_of_nonneg_left hM2 (mul_nonneg hK₁_pos hA₂)).trans (le_of_eq (by ring)))
        have t3 : C₃ * A₃ * M_occ ≤ K₁ * (1 + M_occ) * A₃ := by
          have hc : C₃ * M_occ ≤ K₁ * (1 + M_occ) :=
            mul_le_mul (by dsimp only [K₁]; linarith only [hC₁, hC₄₄]) hM2 hM_occ.le hK₁_pos
          exact (le_of_eq (by ring : C₃ * A₃ * M_occ = C₃ * M_occ * A₃)).trans
            (mul_le_mul_of_nonneg_right hc hA₃)
        have hstep45 : C₃ + (13 * C₄₄ + 13) * |R ^ 2 * μ| ≤ K₁ * (1 + |R ^ 2 * μ|) := by
          have ha1 : C₃ ≤ K₁ := by dsimp only [K₁]; linarith only [hC₁, hC₄₄]
          have ha2 : (13 * C₄₄ + 13) * |R ^ 2 * μ| ≤ K₁ * |R ^ 2 * μ| :=
            mul_le_mul_of_nonneg_right (by dsimp only [K₁]; linarith only [hC₁, hC₃])
              (abs_nonneg _)
          linarith only [ha1, ha2]
        have t4 : (C₃ * A₄ + (13 * C₄₄ + 13) * (|R ^ 2 * μ| * A₄)) * M_occ ≤
            K₁ * (1 + M_occ) * ((1 + |R ^ 2 * μ|) * A₄) := by
          have hmM := mul_le_mul (mul_le_mul_of_nonneg_right hstep45 hA₄) hM2 hM_occ.le
            (mul_nonneg (mul_nonneg hK₁_pos (by positivity)) hA₄)
          exact (le_of_eq (by ring)).trans (hmM.trans (le_of_eq (by ring)))
        have t5 : (C₃ * A₅ + (13 * C₄₄ + 13) * (|R ^ 2 * μ| * A₅)) * M_occ ≤
            K₁ * (1 + M_occ) * ((1 + |R ^ 2 * μ|) * A₅) := by
          have hmM := mul_le_mul (mul_le_mul_of_nonneg_right hstep45 hA₅) hM2 hM_occ.le
            (mul_nonneg (mul_nonneg hK₁_pos (by positivity)) hA₅)
          exact (le_of_eq (by ring)).trans (hmM.trans (le_of_eq (by ring)))
        have hsum_all := add_le_add (add_le_add (add_le_add (add_le_add t1 t2) t3) t4) t5
        have hrhs : K₁ * (1 + M_occ) * A₁ + K₁ * (1 + M_occ) * A₂ + K₁ * (1 + M_occ) * A₃ +
            K₁ * (1 + M_occ) * ((1 + |R ^ 2 * μ|) * A₄) +
            K₁ * (1 + M_occ) * ((1 + |R ^ 2 * μ|) * A₅) =
            (K_big - 1) * (1 + M_occ) * X_small := by
          dsimp only [K₁, K_big, X_small]; ring
        exact (le_of_eq (by ring)).trans (hsum_all.trans (le_of_eq hrhs))
      have hX_part : (K_big - 1) * (1 + M_occ) * X_small + δ * |R ^ 2 * μ| * M_occ ≤
          K_big * (1 + M_occ) * (1 + |R ^ 2 * μ|) * δ := by
        have hk1 : 0 ≤ K_big - 1 := by dsimp only [K_big]; linarith only [hC₁, hC₃, hC₄₄]
        have hm1 := mul_le_mul_of_nonneg_left hX_le_δ
          (show 0 ≤ (K_big - 1) * (1 + M_occ) from mul_nonneg hk1 (by linarith only [hM_occ]))
        have hdiff : K_big * (1 + M_occ) * (1 + |R ^ 2 * μ|) * δ -
            ((K_big - 1) * (1 + M_occ) * δ + δ * |R ^ 2 * μ| * M_occ) =
            (1 + M_occ) * δ + ((K_big - 1) * (1 + M_occ) + 1) * (|R ^ 2 * μ| * δ) := by ring
        have hnn_d : 0 ≤ (1 + M_occ) * δ +
            ((K_big - 1) * (1 + M_occ) + 1) * (|R ^ 2 * μ| * δ) := by positivity
        linarith only [hm1, hdiff, hnn_d]
      have hCred_mul := mul_le_mul_of_nonneg_right hK_big_le
        (show 0 ≤ (1 + |R ^ 2 * μ|) * δ by positivity)
      have h44_M := mul_le_mul_of_nonneg_right h44_comb hM_occ.le
      have hexp_c :
          (δ' + δ * |R ^ 2 * μ| +
            |R ^ 2 * μ| * ((C₄₄ / τ₀) * (l_r ^ 4 * (C_φ + C_ψ) ^ 2 / q_r ^ 2) +
              13 / (τ₀ * N_r))) * M_occ ≤
          (δ' + (13 * C₄₄ + 13) * (|R ^ 2 * μ| * A₅ + |R ^ 2 * μ| * A₄)) * M_occ +
          δ * |R ^ 2 * μ| * M_occ := by
        have hd1 : (δ' + δ * |R ^ 2 * μ| +
            |R ^ 2 * μ| * ((C₄₄ / τ₀) * (l_r ^ 4 * (C_φ + C_ψ) ^ 2 / q_r ^ 2) +
              13 / (τ₀ * N_r))) * M_occ =
            δ' * M_occ + δ * |R ^ 2 * μ| * M_occ +
              |R ^ 2 * μ| * ((C₄₄ / τ₀) * (l_r ^ 4 * (C_φ + C_ψ) ^ 2 / q_r ^ 2) +
                13 / (τ₀ * N_r)) * M_occ := by ring
        have hd2 : (δ' + (13 * C₄₄ + 13) * (|R ^ 2 * μ| * A₅ + |R ^ 2 * μ| * A₄)) * M_occ +
            δ * |R ^ 2 * μ| * M_occ =
            δ' * M_occ + δ * |R ^ 2 * μ| * M_occ +
              (13 * C₄₄ + 13) * (|R ^ 2 * μ| * A₅ + |R ^ 2 * μ| * A₄) * M_occ := by ring
        linarith only [h44_M, hd1, hd2]
      have hexp_cred : K_big * (1 + M_occ) * ((1 + |R ^ 2 * μ|) * δ) =
          K_big * (1 + M_occ) * (1 + |R ^ 2 * μ|) * δ ∧
          C_red * ((1 + |R ^ 2 * μ|) * δ) = C_red * (1 + |R ^ 2 * μ|) * δ := ⟨by ring, by ring⟩
      linarith only [hdrop_1mk, hexp_c, hsum_K, hX_part, hCred_mul, hexp_cred.1, hexp_cred.2]
    have hm := mul_le_mul_of_nonneg_right hcoeff_S₁ hpos_cw
    dsimp only [A₁, A₂, A₃, A₄] at hm
    exact (le_of_eq (by ring)).trans (hm.trans (le_of_eq (by ring)))
  · have hpos_cw2 : 0 ≤ s₁ * cw₂ := mul_nonneg hs₁_pos.le hcw₂
    have h1mk_nn : 1 - δ / 2 ≤ 1 := by linarith only [hδ]
    have hRl : 0 ≤ A * (l_r / R) * s₁ :=
      mul_nonneg (mul_nonneg hA (div_nonneg hl_nn hR.le)) hs₁_pos.le
    have hinner2 :
        C₁ * A * (l_r / R) * s₁ +
          (C_φ / 2 + 3 * C_φ ^ 2 + 6 * C_ψ ^ 2) * M_occ +
          (1 - δ / 2) * ((3 / 2) * C_φ * M_occ) ≤
        C_red * (1 + C_φ + C_φ ^ 2 + C_ψ ^ 2 + A * (l_r / R) * s₁) := by
      have ha : C₁ * (A * (l_r / R) * s₁) ≤ C_red * (A * (l_r / R) * s₁) :=
        mul_le_mul_of_nonneg_right hC₁_le hRl
      have hb : (C_φ / 2 + 3 * C_φ ^ 2 + 6 * C_ψ ^ 2) * M_occ +
          (1 - δ / 2) * ((3 / 2) * C_φ * M_occ) ≤
          C_red * (1 + C_φ + C_φ ^ 2 + C_ψ ^ 2) := by
        have h1 : (1 - δ / 2) * ((3 / 2) * C_φ * M_occ) ≤ (3 / 2) * C_φ * M_occ :=
          mul_le_of_le_one_left (by positivity) h1mk_nn
        have h2 : 6 * M_occ ≤ C_red := by linarith only [h24_le, hM_occ]
        have hsum_m : (C_φ / 2 + 3 * C_φ ^ 2 + 6 * C_ψ ^ 2) * M_occ + (3 / 2) * C_φ * M_occ ≤
            6 * M_occ * (1 + C_φ + C_φ ^ 2 + C_ψ ^ 2) := by
          have hdiff : 6 * M_occ * (1 + C_φ + C_φ ^ 2 + C_ψ ^ 2) -
              ((C_φ / 2 + 3 * C_φ ^ 2 + 6 * C_ψ ^ 2) * M_occ + (3 / 2) * C_φ * M_occ) =
              M_occ * (6 + 4 * C_φ + 3 * C_φ ^ 2) := by ring
          have hnn : 0 ≤ M_occ * (6 + 4 * C_φ + 3 * C_φ ^ 2) := by positivity
          linarith only [hdiff, hnn]
        have hm2 := mul_le_mul_of_nonneg_right h2
          (show 0 ≤ 1 + C_φ + C_φ ^ 2 + C_ψ ^ 2 by positivity)
        linarith only [h1, hsum_m, hm2]
      have hdist : C_red * (1 + C_φ + C_φ ^ 2 + C_ψ ^ 2 + A * (l_r / R) * s₁) =
          C_red * (1 + C_φ + C_φ ^ 2 + C_ψ ^ 2) + C_red * (A * (l_r / R) * s₁) ∧
          C₁ * A * (l_r / R) * s₁ = C₁ * (A * (l_r / R) * s₁) := ⟨by ring, by ring⟩
      linarith only [ha, hb, hdist.1, hdist.2]
    have hm := mul_le_mul_of_nonneg_right hinner2 hpos_cw2
    exact (le_of_eq (by ring)).trans (hm.trans (le_of_eq (by ring)))

open Classical in
/-- **Proposition 4.6 (Finite-torus form on `(ℤ / Lℤ)^3`):**
Combines Step 1 (`exterior_exchange_step1`), Step 2 (`mean_kineticTouching_ge_cutoffs` and
`qbar_exterior_psi_mean_le`), Step 3 (`step3_truncPair_qbar_le` from `SpinLabelOneBodyFixedShift`),
Step 4 (`excess_step4_lower` and `mean_occupation_split`), and Fubini (`labelMean_comm_lawMean`)
for any `Grid.fits`-supported wave `f : Wave .d3 L`, surface law `π`, and cutoff partition
`ψ² + ψ̃² = 1` with `extProfile π = 1` on `supp ψ̃`. -/
theorem proposition_4_6_finite :
    ∃ C_red : ℝ, 0 < C_red ∧
      ∀ (L q l N_read : ℕ) [NeZero L] [NeZero N_read] (D : Grid .d3 L q) (W : Window)
        {J b R m μ δ δ' τ₀ A C_II C_φ C_ψ : ℝ} {u : Sites .d3 L → Kind},
        1 / 2 ≤ W.α →
        2 ≤ N_read → 1 ≤ l → 2 * l ≤ q → q ≤ L → 20 * (2 * l + 2) ≤ L →
        (loopLen 3 (2 * l) : ℝ) ≤ (q : ℝ) →
        0 < J → R = polaronR .d3 (4 / J) → (W.s : ℝ) ≤ R →
        0 < δ → δ ≤ 1 → 0 < δ' → δ' ≤ 1 → 0 < τ₀ →
        0 ≤ A → 0 ≤ C_II → 0 ≤ C_φ → 0 ≤ C_ψ →
        SpinLabelOneBodyFixedShift L l W R δ' C_II (loopLen 3 (2 * l) : ℝ) ((C_φ + C_ψ) / (q : ℝ)) →
        |m - R ^ 2 * μ| ≤ δ' →
        (1 - δ / 2) * (1 + C_red * (1 + C_II) * δ' +
            (C_red / (δ' * τ₀)) * ((l : ℝ) / (W.s : ℝ)) ^ 2) +
          |R ^ 2 * μ| * (C_red / τ₀) * ((l : ℝ) / R) ^ 2 ≤ 1 - δ' →
        τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ) +
          (1 + C_II) * δ' +
          ((1 + C_II) / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) +
          (1 + |R ^ 2 * μ|) * (1 / (δ' * τ₀ * (N_read : ℝ))) * (R / (W.s : ℝ)) ^ 2 +
          (1 + |R ^ 2 * μ|) * (1 / (δ' * τ₀)) * (R / (W.s : ℝ)) ^ 2 *
            ((l : ℝ) ^ 4 * (1 + C_φ + C_ψ) ^ 2 / (q : ℝ) ^ 2) ≤ δ →
        ∀ (π : Law (Region .d3 L))
          (ψ ψt : Sites .d3 L → ℝ) (hψ : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1),
        (∀ x, ψ x ^ 2 + ψt x ^ 2 = 1) →
        (∀ x, ψt x ≠ 0 → extProfile π x = 1) →
        ∀ (S₂ : Finset (Sites .d3 L)), S₂ ⊆ corners .d3 L q →
        (∀ I, 0 < π.weight I →
          (∀ x ∈ rim .d3 I ∪ rim .d3 Iᶜ, siteCorner q x ∈ S₂) ∧
          (∀ z ∈ S₂, ∀ j, ((planes .d3 I (cube q z) j).card : ℝ) ≤ A)) →
        (∀ x, x ∉ S₂.biUnion (cube q) →
          (∀ y, (torusGraph Dim.d3.toNat L).Adj x y →
            extProfile π y = extProfile π x ∧ ψ y = ψ x ∧ ψt y = ψt x) ∧
          (∀ a : Fin Dim.d3.toNat, ∀ t : ℕ, t < W.stop →
            extProfile π (x + (Pi.single a (t : ZMod L) : Sites .d3 L)) = extProfile π x ∧
            extProfile π (x - (Pi.single a (t : ZMod L) : Sites .d3 L)) = extProfile π x)) →
        (∀ x ∈ S₂.biUnion (cube q), ∀ y, (torusGraph Dim.d3.toNat L).Adj x y →
          |extProfile π y - extProfile π x| ≤ C_φ / (q : ℝ)) →
        (∀ x ∈ S₂.biUnion (cube q),
          |∑ y ∈ Finset.univ.filter (fun y => (torusGraph Dim.d3.toNat L).Adj x y),
            (extProfile π y ^ 2 - extProfile π x ^ 2)| ≤ C_φ / (q : ℝ) ^ 2) →
        (∀ z : Sites .d3 L, ∀ a : Fin Dim.d3.toNat,
          |extProfile π (z + (Pi.single a 1 : Sites .d3 L)) ^ 2 +
            extProfile π (z - (Pi.single a 1 : Sites .d3 L)) ^ 2 -
            2 * extProfile π z ^ 2| ≤ C_φ / (q : ℝ) ^ 2) →
        (∀ x ∈ S₂.biUnion (cube q), ∀ y, (torusGraph Dim.d3.toNat L).Adj x y →
          |ψ y - ψ x| ≤ C_ψ / (q : ℝ) ∧ |ψt y - ψt x| ≤ C_ψ / (q : ℝ)) →
        ∀ {f : Wave .d3 L},
        (∀ η, f η ≠ 0 → ∀ a ∈ corners .d3 L q, D.fits J b (u a) a (holes η)) →
        π.mean (fun I =>
          labelMean .d3 L l N_read (unifSiteLaw .d3 L) (nonVoidZone .d3 L q u) f
            (fun v s ω =>
              (1 - δ) *
                (scalePair
                  (truncPair .d3 L l v
                    (lowExchangeRegion .d3 L l N_read τ₀ v (nonVoidZone .d3 L q u) s)
                    (readWave .d3 L l N_read v (nonVoidZone .d3 L q u) s f) ω)
                  ψ hψ).excess W R μ Iᶜ +
              (δ / 4) *
                (scalePair
                  (truncPair .d3 L l v
                    (lowExchangeRegion .d3 L l N_read τ₀ v (nonVoidZone .d3 L q u) s)
                    (readWave .d3 L l N_read v (nonVoidZone .d3 L q u) s f) ω)
                  ψ hψ).q W R Iᶜ)) +
          weightedKinetic .d3 R ψt f - m * weightedOccupation ψt f -
          C_red * (1 + |R ^ 2 * μ|) * δ * ((q : ℝ) / R) ^ 3 *
            cubeWeight D J f (extNonVoidCubes .d3 L q π u) -
          C_red * (1 + C_φ + C_φ ^ 2 + C_ψ ^ 2 + A * ((l : ℝ) / R) * ((q : ℝ) / R)) *
            ((q : ℝ) / R) * cubeWeight D J f S₂ -
          (12 * (L : ℝ) ^ 2 / R ^ 3) * nsq f ≤
        π.mean (fun I => exteriorGrand .d3 R m Iᶜ f) := by
  obtain ⟨C₁, hC₁, hstep1⟩ := exterior_exchange_step1 .d3
  obtain ⟨C₃, hC₃, hstep3⟩ := step3_truncPair_qbar_le
  obtain ⟨C₄₄, hC₄₄, hout44⟩ := weighted_outside_nonVoidZone_le .d3
  have hρ3 := Sec1.rhoStarConst_pos .d3
  let M_occ : ℝ := 8 * rhoStarConst .d3
  have hM_occ : 0 < M_occ := by dsimp only [M_occ]; positivity
  let C_red : ℝ := max (max C₁ (max C₃ C₄₄))
    (max ((C₁ + C₃ + 13 * C₄₄ + 16) * (1 + M_occ)) (24 * (1 + M_occ)))
  refine ⟨C_red, by positivity, ?_⟩
  intro L q l N_read _ _ D W J b R m μ δ δ' τ₀ A C_II C_φ C_ψ u
    hα hN hl h2lq hqL hL hloop_q hJ hR_eq hWsR hδ hδ1 hδ' hδ'1 hτ₀ hA hC_II hCφ hCψ
    hII hm_slope hkin_abs hsmall
    π ψ ψt hψ hpart hsupp_ψt S₂ hS₂ hsurf_I hloc_S₂ hφ_lip hφ_lap hφ_d2 hψ_lip f hfits
  have hR : 0 < R := hR_eq ▸ polaronR_pos .d3 (show 0 < 4 / J by positivity)
  have hWs_pos : (0 : ℝ) < W.s := by exact_mod_cast W.first
  have hRWs_one : 1 ≤ (R / (W.s : ℝ)) ^ 2 := by
    have h1 : 1 ≤ R / (W.s : ℝ) := (one_le_div hWs_pos).mpr hWsR
    nlinarith
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast D.positive
  let s₁ : ℝ := (q : ℝ) / R
  have hs₁_pos : 0 < s₁ := div_pos hq_pos hR
  have hs₁R : s₁ * R = (q : ℝ) := div_mul_cancel₀ _ hR.ne'
  have hs₁_width : width .d3 J q = s₁ := by
    unfold width; dsimp only [s₁]; rw [hR_eq]
  have h4lL : 4 * l + 1 < L := by omega
  let Y_zone := nonVoidZone .d3 L q u
  let S₁ := extNonVoidCubes .d3 L q π u
  let S₂_reg := S₂.biUnion (cube q)
  let ϕ : Sites .d3 L → ℝ := fun x => extProfile π x * ψ x
  have hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨mul_nonneg (extProfile_nonneg π x) (hψ x).1,
     (mul_le_of_le_one_right (extProfile_nonneg π x) (hψ x).2).trans (extProfile_le_one π x)⟩
  open Classical in
  let A_supp : Region .d3 L := Finset.univ.filter fun x => ϕ x ≠ 0
  have hA_ext : ∀ x ∈ A_supp, extProfile π x ≠ 0 := by
    intro x hx h0
    exact (Finset.mem_filter.mp hx).2 (by dsimp only [ϕ]; rw [h0, zero_mul])
  have hϕ_lip : ∀ x y : Sites .d3 L, (torusGraph Dim.d3.toNat L).Adj x y →
      |ϕ y - ϕ x| ≤ (C_φ + C_ψ) / (q : ℝ) := by
    intro x y hadj
    by_cases hxS : x ∈ S₂_reg
    · have h1 := hφ_lip x hxS y hadj
      have h2 := (hψ_lip x hxS y hadj).1
      have hdecomp : ϕ y - ϕ x =
          (extProfile π y - extProfile π x) * ψ y + extProfile π x * (ψ y - ψ x) := by
        dsimp only [ϕ]; ring
      rw [hdecomp]
      calc
        |(extProfile π y - extProfile π x) * ψ y + extProfile π x * (ψ y - ψ x)|
          ≤ |(extProfile π y - extProfile π x) * ψ y| + |extProfile π x * (ψ y - ψ x)| :=
            abs_add_le _ _
        _ = |extProfile π y - extProfile π x| * |ψ y| + |extProfile π x| * |ψ y - ψ x| := by
            rw [abs_mul, abs_mul]
        _ ≤ (C_φ / (q : ℝ)) * 1 + 1 * (C_ψ / (q : ℝ)) := by
            refine add_le_add
              (mul_le_mul h1 (by rw [abs_of_nonneg (hψ y).1]; exact (hψ y).2)
                (abs_nonneg _) (by positivity))
              (mul_le_mul (by rw [abs_of_nonneg (extProfile_nonneg π x)]; exact extProfile_le_one π x)
                h2 (abs_nonneg _) zero_le_one)
        _ = (C_φ + C_ψ) / (q : ℝ) := by ring
    · obtain ⟨he1, he2, _⟩ := (hloc_S₂ x hxS).1 y hadj
      dsimp only [ϕ]; rw [he1, he2, sub_self, abs_zero]
      positivity
  obtain ⟨hocc_th_S₁, hocc_A_S₁⟩ :=
    occupation_thicken_le_extNonVoidCubes D hqL hJ
      (r := (loopLen 3 (2 * l) : ℝ)) (Nat.cast_nonneg _) hloop_q π hA_ext hfits
  rw [hs₁_width] at hocc_th_S₁ hocc_A_S₁
  have h23_M : (2 : ℝ) ^ Dim.d3.toNat * rhoStarConst .d3 = M_occ := by
    dsimp only [M_occ, Dim.toNat]; norm_num
  have hwo_ϕ_S₁ : weightedOccupation ϕ f ≤ M_occ * s₁ ^ 3 * cubeWeight D J f S₁ := by
    refine (weightedOccupation_le_occupation_of_supp ϕ
      (fun x => by rw [abs_of_nonneg (hϕ x).1]; exact (hϕ x).2) A_supp
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩) f).trans ?_
    rw [h23_M] at hocc_A_S₁
    exact hocc_A_S₁
  have hocc_th_S₁' :
      occupation .d3 (thicken .d3 (loopLen 3 (2 * l) : ℝ) A_supp) f ≤
        M_occ * s₁ ^ 3 * cubeWeight D J f S₁ := by
    rw [h23_M] at hocc_th_S₁
    exact hocc_th_S₁
  have hocc_S₂ : occupation .d3 S₂_reg f ≤ M_occ * s₁ ^ 3 * cubeWeight D J f S₂ := by
    have h1 := occupation_biUnion_le_cubeWeight D hJ f hS₂
    rw [hs₁_width, h23_M] at h1
    exact h1
  have hcw_S₁_nn := cubeWeight_nonneg D hJ f S₁
  have hcw_S₂_nn := cubeWeight_nonneg D hJ f S₂
  have hcard_S₁ := card_mul_nsq_le_cubeWeight D hJ f S₁
  have hcard_S₂ := card_mul_nsq_le_cubeWeight D hJ f S₂
  -- 1. Step 1 averaged over `I ~ π` and divided by `R^3`
  have h1_mean :
      labelMean .d3 L l N_read (unifSiteLaw .d3 L) Y_zone f
        (fun v s _ => π.mean (fun I =>
          exchangeDensity 3 *
            (((lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s) ∩ Iᶜ).card : ℝ) / R ^ 3)) -
      C₁ * (τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * s₁ ^ 3 *
        cubeWeight D J f S₁ -
      C₁ * A * ((l : ℝ) / R) * s₁ ^ 2 * cubeWeight D J f S₂ -
      (12 * (L : ℝ) ^ 2 / R ^ 3) * nsq f ≤
      π.mean (fun I =>
        exchangeDensity 3 * (Iᶜ.card : ℝ) / R ^ 3 * nsq f - singlets .d3 Iᶜ f / R ^ 3) := by
    have hswap1 := labelMean_comm_lawMean (l := l) (N_read := N_read) π (unifSiteLaw .d3 L) Y_zone f
      (fun I v s _ => exchangeDensity 3 *
        (((lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s) ∩ Iᶜ).card : ℝ) / R ^ 3)
      (fun I v s => ((integral_spinLabelWeight v _).1).mul_const _)
    rw [← hswap1]
    have hper_I : ∀ I : Region .d3 L, 0 < π.weight I →
        labelMean .d3 L l N_read (unifSiteLaw .d3 L) Y_zone f
          (fun v s _ => exchangeDensity 3 *
            (((lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s) ∩ Iᶜ).card : ℝ) / R ^ 3) -
        C₁ * (τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * s₁ ^ 3 *
          cubeWeight D J f S₁ -
        C₁ * A * ((l : ℝ) / R) * s₁ ^ 2 * cubeWeight D J f S₂ -
        (12 * (L : ℝ) ^ 2 / R ^ 3) * nsq f ≤
        exchangeDensity 3 * (Iᶜ.card : ℝ) / R ^ 3 * nsq f - singlets .d3 Iᶜ f / R ^ 3 := by
      intro I hI
      have hs1 := hstep1 L q l N_read D hN hl h2lq hqL h4lL hτ₀.le hA
        I S₁ S₂ (extNonVoidCubes_subset_nonVoidCubes π u)
        (inter_nonVoidZone_subset_extNonVoidCubes π u hI) hS₂
        (hsurf_I I hI).1 (hsurf_I I hI).2 f
      have hdiv := div_le_div_of_nonneg_right hs1 (pow_nonneg hR.le 3)
      have hlm_div :
          labelMean .d3 L l N_read (unifSiteLaw .d3 L) Y_zone f
            (fun v s _ => exchangeDensity 3 *
              (((lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s) ∩ Iᶜ).card : ℝ)) / R ^ 3 =
          labelMean .d3 L l N_read (unifSiteLaw .d3 L) Y_zone f
            (fun v s _ => exchangeDensity 3 *
              (((lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s) ∩ Iᶜ).card : ℝ) / R ^ 3) := by
        simp_rw [div_eq_inv_mul (a := exchangeDensity 3 * _), labelMean_scale]
        ring
      have herr1 :
          C₁ * (τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) *
            (q : ℝ) ^ 3 * ((S₁.card : ℝ) * nsq f) / R ^ 3 ≤
          C₁ * (τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * s₁ ^ 3 *
            cubeWeight D J f S₁ := by
        calc
          C₁ * (τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) *
              (q : ℝ) ^ 3 * ((S₁.card : ℝ) * nsq f) / R ^ 3
            ≤ C₁ * (τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) *
                (q : ℝ) ^ 3 * cubeWeight D J f S₁ / R ^ 3 :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hcard_S₁ (by positivity)) (by positivity)
          _ = C₁ * (τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * s₁ ^ 3 *
                cubeWeight D J f S₁ := by
              dsimp only [s₁]; rw [div_pow]; field_simp [hR.ne']
      have herr2 :
          C₁ * (A * (l : ℝ) * (q : ℝ) ^ 2 * ((S₂.card : ℝ) * nsq f)) / R ^ 3 ≤
            C₁ * A * ((l : ℝ) / R) * s₁ ^ 2 * cubeWeight D J f S₂ := by
        calc
          C₁ * (A * (l : ℝ) * (q : ℝ) ^ 2 * ((S₂.card : ℝ) * nsq f)) / R ^ 3
            ≤ C₁ * (A * (l : ℝ) * (q : ℝ) ^ 2 * cubeWeight D J f S₂) / R ^ 3 :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hcard_S₂ (by positivity)) hC₁.le) (by positivity)
          _ = C₁ * A * ((l : ℝ) / R) * s₁ ^ 2 * cubeWeight D J f S₂ := by
              dsimp only [s₁]; rw [div_pow]; field_simp [hR.ne']
      have hd3 : Dim.d3.toNat = 3 ∧ Dim.d3.toReal = 3 := ⟨rfl, rfl⟩
      simp only [hd3.1, hd3.2, show 3 - 1 = 2 from rfl] at hdiv
      have hsplit_div :
          (labelMean .d3 L l N_read (unifSiteLaw .d3 L) Y_zone f
            (fun v s _ => exchangeDensity 3 *
              (((lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s) ∩ Iᶜ).card : ℝ)) -
            C₁ * ((τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) *
              (q : ℝ) ^ 3 * (S₁.card : ℝ) +
              A * (l : ℝ) * (q : ℝ) ^ 2 * (S₂.card : ℝ)) * nsq f -
            4 * 3 * (L : ℝ) ^ 2 * nsq f) / R ^ 3 =
          labelMean .d3 L l N_read (unifSiteLaw .d3 L) Y_zone f
            (fun v s _ => exchangeDensity 3 *
              (((lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s) ∩ Iᶜ).card : ℝ)) / R ^ 3 -
          C₁ * (τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) *
            (q : ℝ) ^ 3 * ((S₁.card : ℝ) * nsq f) / R ^ 3 -
          C₁ * (A * (l : ℝ) * (q : ℝ) ^ 2 * ((S₂.card : ℝ) * nsq f)) / R ^ 3 -
          (12 * (L : ℝ) ^ 2 / R ^ 3) * nsq f := by ring
      have hrhs_div :
          (exchangeDensity 3 * (Iᶜ.card : ℝ) * nsq f - singlets .d3 Iᶜ f) / R ^ 3 =
            exchangeDensity 3 * (Iᶜ.card : ℝ) / R ^ 3 * nsq f - singlets .d3 Iᶜ f / R ^ 3 := by
        ring
      rw [hsplit_div, hlm_div, hrhs_div] at hdiv
      linarith only [hdiv, herr1, herr2]
    have hm := π.mean_le hper_I
    have hsub_mean :
        π.mean (fun I =>
          labelMean .d3 L l N_read (unifSiteLaw .d3 L) Y_zone f
            (fun v s _ => exchangeDensity 3 *
              (((lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s) ∩ Iᶜ).card : ℝ) / R ^ 3) -
          C₁ * (τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * s₁ ^ 3 *
            cubeWeight D J f S₁ -
          C₁ * A * ((l : ℝ) / R) * s₁ ^ 2 * cubeWeight D J f S₂ -
          (12 * (L : ℝ) ^ 2 / R ^ 3) * nsq f) =
        π.mean (fun I =>
          labelMean .d3 L l N_read (unifSiteLaw .d3 L) Y_zone f
            (fun v s _ => exchangeDensity 3 *
              (((lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s) ∩ Iᶜ).card : ℝ) / R ^ 3)) -
        C₁ * (τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * s₁ ^ 3 *
          cubeWeight D J f S₁ -
        C₁ * A * ((l : ℝ) / R) * s₁ ^ 2 * cubeWeight D J f S₂ -
        (12 * (L : ℝ) ^ 2 / R ^ 3) * nsq f := by
      unfold Law.mean
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, π.total, one_mul]
    rwa [hsub_mean] at hm
  -- 2. Step 2 many-body kinetic cutoffs (`mean_kineticTouching_ge_cutoffs`)
  have h2_kin :
      (1 - δ') * weightedKinetic .d3 R ϕ f + weightedKinetic .d3 R ψt f -
        ((C_φ / 2 + 3 * C_φ ^ 2 + 6 * C_ψ ^ 2) * M_occ) * s₁ * cubeWeight D J f S₂ ≤
      π.mean (fun I => R ^ 2 * kineticTouching .d3 Iᶜ f) := by
    have hk0 := mean_kineticTouching_ge_cutoffs π R hR hs₁_pos hδ'.le hCφ hCψ ψ ψt
      hpart hsupp_ψt S₂_reg
      (fun x hx y hadj => (hloc_S₂ x hx).1 y hadj)
      (fun x hx y hadj => by rw [hs₁R]; exact hφ_lip x hx y hadj)
      (fun x hx => by rw [hs₁R]; exact hφ_lap x hx)
      (fun x hx y hadj => by rw [hs₁R]; exact hψ_lip x hx y hadj) f
    have hd3 : Dim.d3.toReal = 3 := rfl
    rw [hd3] at hk0
    have herr_k :
        ((C_φ / 2 + 3 * C_φ ^ 2 + 2 * 3 * C_ψ ^ 2) / s₁ ^ 2) * occupation .d3 S₂_reg f ≤
          ((C_φ / 2 + 3 * C_φ ^ 2 + 6 * C_ψ ^ 2) * M_occ) * s₁ * cubeWeight D J f S₂ := by
      calc
        ((C_φ / 2 + 3 * C_φ ^ 2 + 2 * 3 * C_ψ ^ 2) / s₁ ^ 2) * occupation .d3 S₂_reg f
          ≤ ((C_φ / 2 + 3 * C_φ ^ 2 + 2 * 3 * C_ψ ^ 2) / s₁ ^ 2) *
              (M_occ * s₁ ^ 3 * cubeWeight D J f S₂) :=
            mul_le_mul_of_nonneg_left hocc_S₂ (by positivity)
        _ = ((C_φ / 2 + 3 * C_φ ^ 2 + 6 * C_ψ ^ 2) * M_occ) * s₁ * cubeWeight D J f S₂ := by
            field_simp [hs₁_pos.ne']; ring
    linarith only [hk0, herr_k]
  -- 3. Step 2 one-body reverse cutoff (`qbar_exterior_psi_mean_le`) + Step 3 (`step3_truncPair_qbar_le`)
  have h23_qbar :
      labelMean .d3 L l N_read (unifSiteLaw .d3 L) Y_zone f
        (fun v s ω => π.mean (fun I =>
          (scalePair
            (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
              (readWave .d3 L l N_read v Y_zone s f) ω)
            ψ hψ).qbar W R Iᶜ)) ≤
      (1 + C₃ * (1 + C_II) * δ' +
        (C₃ / (δ' * τ₀)) * ((l : ℝ) / (W.s : ℝ)) ^ 2) * weightedKinetic .d3 R ϕ f +
      (C₃ * (1 + C_II) * δ' +
        (C₃ * (1 + C_II) / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) +
        (C₃ / (δ' * τ₀ * (N_read : ℝ))) * (R / (W.s : ℝ)) ^ 2 +
        (C₃ / (δ' * τ₀)) * (R / (W.s : ℝ)) ^ 2 *
          ((l : ℝ) ^ 4 * (C_φ + C_ψ) ^ 2 / (q : ℝ) ^ 2)) *
        (M_occ * s₁ ^ 3 * cubeWeight D J f S₁) +
      ((3 / 2) * C_φ * M_occ) * s₁ * cubeWeight D J f S₂ := by
    have hqb_step2 : ∀ v s ω,
        π.mean (fun I =>
          (scalePair
            (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
              (readWave .d3 L l N_read v Y_zone s f) ω)
            ψ hψ).qbar W R Iᶜ) ≤
        (scalePair
          (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
            (readWave .d3 L l N_read v Y_zone s f) ω)
          ϕ hϕ).qbar W R Finset.univ +
        (3 / 2) * R ^ 2 * (C_φ / (q : ℝ) ^ 2) *
          (rawPair .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω).localTrace S₂_reg := by
      intro v s ω
      have hq1 := qbar_exterior_psi_mean_le π
        (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
          (readWave .d3 L l N_read v Y_zone s f) ω)
        ψ hψ W hα R (B₂ := C_φ / (q : ℝ) ^ 2) (by positivity) S₂_reg
        (fun x hx a t ht => (hloc_S₂ x hx).2 a t ht) hφ_d2
      have htr_le :
          (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
            (readWave .d3 L l N_read v Y_zone s f) ω).localTrace S₂_reg ≤
          (rawPair .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω).localTrace S₂_reg := by
        unfold Pair.localTrace
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => ?_
        rw [truncPair_Γ_apply, rawPair_Γ]
        split_ifs
        · exact le_rfl
        · simp only [Complex.zero_re]
          have hnn := (Complex.nonneg_iff.mp
            ((rawPair .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω).positive.diag_nonneg
              (i := (x, i)))).1
          rwa [rawPair_Γ] at hnn
      have hm := mul_le_mul_of_nonneg_left htr_le
        (show 0 ≤ (3 / 2) * R ^ 2 * (C_φ / (q : ℝ) ^ 2) by positivity)
      linarith only [hq1, hm]
    have hint_lhs : ∀ v s,
        Integrable (fun ω =>
          spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
            π.mean (fun I =>
              (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
                (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).qbar W R Iᶜ))
          (allMeasure (Sites .d3 L) (Sites .d3 L)) := by
      intro v s
      have heq : (fun ω =>
          spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
            π.mean (fun I =>
              (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
                (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).qbar W R Iᶜ)) =
          fun ω => ∑ I : Region .d3 L, π.weight I *
            (spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
              (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
                (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).qbar W R Iᶜ) := by
        funext ω; unfold Law.mean; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [heq]
      exact integrable_finsetSum _ fun I _ =>
        ((integrable_spinLabelWeight_scalePair_truncPair (l := l) v _ _ ψ hψ W R 0 Iᶜ).2.2.1).const_mul _
    have hint_rhs1 : ∀ v s,
        Integrable (fun ω =>
          spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
              (readWave .d3 L l N_read v Y_zone s f) ω) ϕ hϕ).qbar W R Finset.univ)
          (allMeasure (Sites .d3 L) (Sites .d3 L)) :=
      fun v s => (integrable_spinLabelWeight_scalePair_truncPair (l := l) v _ _ ϕ hϕ W R 0 Finset.univ).2.2.1
    have hint_rhs2 : ∀ v s,
        Integrable (fun ω =>
          spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
            ((3 / 2) * R ^ 2 * (C_φ / (q : ℝ) ^ 2) *
              (rawPair .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω).localTrace S₂_reg))
          (allMeasure (Sites .d3 L) (Sites .d3 L)) := by
      intro v s
      have hu1 : ∀ x : Sites .d3 L, (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        fun _ => Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩
      have h1 := ((integrable_spinLabelWeight_scalePair_rawPair (l := l) v
        (readWave .d3 L l N_read v Y_zone s f) (fun _ => 1) hu1
        W R 0 S₂_reg).1).const_mul ((3 / 2) * R ^ 2 * (C_φ / (q : ℝ) ^ 2))
      refine h1.congr (Filter.Eventually.of_forall fun ω => ?_)
      dsimp only
      rw [scalePair_localTrace]
      simp only [one_pow, one_mul, Pair.localTrace]
      ring
    have hlm_le := labelMean_le (unifSiteLaw .d3 L) Y_zone f _ _
      hint_lhs (fun v s => ((hint_rhs1 v s).add (hint_rhs2 v s)).congr
        (Filter.Eventually.of_forall fun ω => by dsimp only [Pi.add_apply]; ring))
      (fun v s ω _ => hqb_step2 v s ω)
    rw [labelMean_add (unifSiteLaw .d3 L) Y_zone f _ _ hint_rhs1 hint_rhs2,
      labelMean_scale, labelMean_rawPair_localTrace hN (unifSiteLaw .d3 L) Y_zone S₂_reg f] at hlm_le
    have hs3 := hstep3 L q l N_read D W hN hl h2lq hqL hL hτ₀ hR hδ' hδ'1 hC_II
      (L_ϕ := (C_φ + C_ψ) / (q : ℝ)) (r := (loopLen 3 (2 * l) : ℝ))
      (by positivity) le_rfl hII A_supp ϕ hϕ
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩) hϕ_lip hfits
    have hs3_S₁ :
        labelMean .d3 L l N_read (unifSiteLaw .d3 L) Y_zone f
          (fun v s ω =>
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
              (readWave .d3 L l N_read v Y_zone s f) ω) ϕ hϕ).qbar W R Finset.univ) ≤
        (1 + C₃ * (1 + C_II) * δ' +
          (C₃ / (δ' * τ₀)) * ((l : ℝ) / (W.s : ℝ)) ^ 2) * weightedKinetic .d3 R ϕ f +
        (C₃ * (1 + C_II) * δ' +
          (C₃ * (1 + C_II) / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) +
          (C₃ / (δ' * τ₀ * (N_read : ℝ))) * (R / (W.s : ℝ)) ^ 2 +
          (C₃ / (δ' * τ₀)) * (R / (W.s : ℝ)) ^ 2 *
            ((l : ℝ) ^ 4 * (C_φ + C_ψ) ^ 2 / (q : ℝ) ^ 2)) *
          (M_occ * s₁ ^ 3 * cubeWeight D J f S₁) := by
      have h1 := mul_le_mul_of_nonneg_left hwo_ϕ_S₁
        (show 0 ≤ (C₃ * (1 + C_II) / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) +
          (C₃ / (δ' * τ₀ * (N_read : ℝ))) * (R / (W.s : ℝ)) ^ 2 by positivity)
      have h2 := mul_le_mul_of_nonneg_left hocc_th_S₁'
        (show 0 ≤ C₃ * (1 + C_II) * δ' + (C₃ / (δ' * τ₀)) * (R / (W.s : ℝ)) ^ 2 *
          (l : ℝ) ^ 4 * ((C_φ + C_ψ) / (q : ℝ)) ^ 2 by positivity)
      have hdiv_sq : (C₃ / (δ' * τ₀)) * (R / (W.s : ℝ)) ^ 2 *
          (l : ℝ) ^ 4 * ((C_φ + C_ψ) / (q : ℝ)) ^ 2 =
          (C₃ / (δ' * τ₀)) * (R / (W.s : ℝ)) ^ 2 *
            ((l : ℝ) ^ 4 * (C_φ + C_ψ) ^ 2 / (q : ℝ) ^ 2) := by rw [div_pow]; ring
      rw [hdiv_sq] at hs3 h2
      linarith only [hs3, h1, h2]
    have hs2_S₂ :
        (3 / 2) * R ^ 2 * (C_φ / (q : ℝ) ^ 2) * occupation .d3 S₂_reg f ≤
          ((3 / 2) * C_φ * M_occ) * s₁ * cubeWeight D J f S₂ := by
      calc
        (3 / 2) * R ^ 2 * (C_φ / (q : ℝ) ^ 2) * occupation .d3 S₂_reg f
          ≤ (3 / 2) * R ^ 2 * (C_φ / (q : ℝ) ^ 2) * (M_occ * s₁ ^ 3 * cubeWeight D J f S₂) :=
            mul_le_mul_of_nonneg_left hocc_S₂ (by positivity)
        _ = ((3 / 2) * C_φ * M_occ) * s₁ * cubeWeight D J f S₂ := by
            dsimp only [s₁]; rw [div_pow]; field_simp [hR.ne', hq_pos.ne']
    linarith only [hlm_le, hs3_S₁, hs2_S₂]
  -- 4. Step 4 chemical-potential and `Ωᶜ` hole-count comparison
  have h4_trace_id : ∀ v s ω,
      π.mean (fun I =>
        (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
          (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).localTrace Iᶜ) +
      (scalePair (rawPair .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω) ϕ hϕ).localTrace
        (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)ᶜ =
      (scalePair (rawPair .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω) ϕ hϕ).localTrace
        Finset.univ := by
    intro v s ω
    let Ω_s := lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s
    let p_raw := rawPair .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω
    let p_tr := truncPair .d3 L l v Ω_s (readWave .d3 L l N_read v Y_zone s f) ω
    rw [mean_localTrace_compl π (scalePair p_tr ψ hψ), scalePair_scalePair]
    change (scalePair p_tr ϕ hϕ).localTrace Finset.univ +
      (scalePair p_raw ϕ hϕ).localTrace Ω_sᶜ =
      (scalePair p_raw ϕ hϕ).localTrace Finset.univ
    rw [scalePair_localTrace, scalePair_localTrace, scalePair_localTrace]
    have htr_diag : ∀ x : Sites .d3 L,
        ∑ i : Fin 2, (p_tr.Γ (x, i) (x, i)).re =
          if x ∈ Ω_s then ∑ i : Fin 2, (p_raw.Γ (x, i) (x, i)).re else 0 := by
      intro x
      by_cases hx : x ∈ Ω_s
      · simp [p_tr, p_raw, truncPair_Γ_apply, rawPair_Γ, hx]
      · simp [p_tr, truncPair_Γ_apply, hx]
    simp_rw [htr_diag]
    have hcompl_eq :
        (∑ x ∈ Ω_sᶜ, ϕ x ^ 2 * ∑ i : Fin 2, (p_raw.Γ (x, i) (x, i)).re) =
        ∑ x : Sites .d3 L, ϕ x ^ 2 *
          (if x ∉ Ω_s then ∑ i : Fin 2, (p_raw.Γ (x, i) (x, i)).re else 0) := by
      simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x; simp
    rw [hcompl_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ Ω_s <;> simp [hx]
  have hint_tr_Ic : ∀ v s,
      Integrable (fun ω =>
        spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
          π.mean (fun I =>
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
              (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).localTrace Iᶜ))
        (allMeasure (Sites .d3 L) (Sites .d3 L)) := by
    intro v s
    have heq : (fun ω =>
        spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
          π.mean (fun I =>
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
              (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).localTrace Iᶜ)) =
        fun ω => ∑ I : Region .d3 L, π.weight I *
          (spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
              (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).localTrace Iᶜ) := by
      funext ω; unfold Law.mean; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [heq]
    exact integrable_finsetSum _ fun I _ =>
      ((integrable_spinLabelWeight_scalePair_truncPair (l := l) v _ _ ψ hψ W R 0 Iᶜ).1).const_mul _
  have hint_raw_Ωc : ∀ v s,
      Integrable (fun ω =>
        spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
          (scalePair (rawPair .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω) ϕ hϕ).localTrace
            (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)ᶜ)
        (allMeasure (Sites .d3 L) (Sites .d3 L)) :=
    fun v s => (integrable_spinLabelWeight_scalePair_rawPair (l := l) v _ ϕ hϕ W R 0 _).1
  have htr_sum_eq :
      labelMean .d3 L l N_read (unifSiteLaw .d3 L) Y_zone f
        (fun v s ω => π.mean (fun I =>
          (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
            (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).localTrace Iᶜ)) +
      labelMean .d3 L l N_read (unifSiteLaw .d3 L) Y_zone f
        (fun v s ω =>
          (scalePair (rawPair .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω) ϕ hϕ).localTrace
            (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)ᶜ) =
      weightedOccupation ϕ f := by
    rw [← labelMean_add (unifSiteLaw .d3 L) Y_zone f _ _ hint_tr_Ic hint_raw_Ωc]
    simp_rw [h4_trace_id]
    exact labelMean_scalePair_rawPair_localTrace hN (unifSiteLaw .d3 L) Y_zone ϕ hϕ f
  have hΩc_nn : 0 ≤ labelMean .d3 L l N_read (unifSiteLaw .d3 L) Y_zone f
      (fun v s ω =>
        (scalePair (rawPair .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω) ϕ hϕ).localTrace
          (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)ᶜ) := by
    unfold labelMean
    refine Finset.sum_nonneg fun v _ => mul_nonneg ((unifSiteLaw .d3 L).nonnegative v)
      (Finset.sum_nonneg fun s _ => integral_nonneg fun ω =>
        mul_nonneg (spinLabelWeight_nonneg v _ ω) ?_)
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
      (Complex.nonneg_iff.mp ((scalePair _ ϕ hϕ).positive.diag_nonneg (i := (x, i)))).1
  have htr_Ic_nn : 0 ≤ labelMean .d3 L l N_read (unifSiteLaw .d3 L) Y_zone f
      (fun v s ω => π.mean (fun I =>
        (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
          (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).localTrace Iᶜ)) := by
    unfold labelMean
    refine Finset.sum_nonneg fun v _ => mul_nonneg ((unifSiteLaw .d3 L).nonnegative v)
      (Finset.sum_nonneg fun s _ => integral_nonneg fun ω =>
        mul_nonneg (spinLabelWeight_nonneg v _ ω)
          (Finset.sum_nonneg fun I _ => mul_nonneg (π.nonnegative I) ?_))
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
      (Complex.nonneg_iff.mp ((scalePair _ ψ hψ).positive.diag_nonneg (i := (x, i)))).1
  have hΩc_le :
      labelMean .d3 L l N_read (unifSiteLaw .d3 L) Y_zone f
        (fun v s ω =>
          (scalePair (rawPair .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω) ϕ hϕ).localTrace
            (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)ᶜ) ≤
      (C₄₄ / τ₀) * ((l : ℝ) / R) ^ 2 * weightedKinetic .d3 R ϕ f +
        ((C₄₄ / τ₀) * ((l : ℝ) ^ 4 * (C_φ + C_ψ) ^ 2 / (q : ℝ) ^ 2) +
          13 / (τ₀ * (N_read : ℝ))) * (M_occ * s₁ ^ 3 * cubeWeight D J f S₁) := by
    unfold labelMean
    have hper_v_44 : ∀ v : Sites .d3 L,
        (∑ s : Sites .d3 L → ZMod N_read,
          ∫ ω, spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
            (scalePair (rawPair .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω) ϕ hϕ).localTrace
              (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)ᶜ
            ∂allMeasure (Sites .d3 L) (Sites .d3 L)) ≤
        (C₄₄ / τ₀) * ((l : ℝ) / R) ^ 2 * weightedKinetic .d3 R ϕ f +
          ((C₄₄ / τ₀) * ((l : ℝ) ^ 4 * (C_φ + C_ψ) ^ 2 / (q : ℝ) ^ 2) +
            13 / (τ₀ * (N_read : ℝ))) * (M_occ * s₁ ^ 3 * cubeWeight D J f S₁) := by
      intro v
      have hv := hout44 L q l N_read D hN hl h2lq hqL hL hτ₀ hR
        (L_ϕ := (C_φ + C_ψ) / (q : ℝ)) (r := (loopLen 3 (2 * l) : ℝ))
        (by positivity) le_rfl v A_supp ϕ hϕ
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
        (by simpa [Dim.toNat] using hϕ_lip) hfits
      have h1 := mul_le_mul_of_nonneg_left hocc_th_S₁'
        (show 0 ≤ (C₄₄ / τ₀) * (l : ℝ) ^ 4 * ((C_φ + C_ψ) / (q : ℝ)) ^ 2 by positivity)
      have h2 := mul_le_mul_of_nonneg_left hwo_ϕ_S₁
        (show 0 ≤ 13 / (τ₀ * (N_read : ℝ)) by positivity)
      have hsq : (C₄₄ / τ₀) * (l : ℝ) ^ 4 * ((C_φ + C_ψ) / (q : ℝ)) ^ 2 =
          (C₄₄ / τ₀) * ((l : ℝ) ^ 4 * (C_φ + C_ψ) ^ 2 / (q : ℝ) ^ 2) := by rw [div_pow]; ring
      rw [hsq] at hv h1
      linarith only [hv, h1, h2]
    exact ((unifSiteLaw .d3 L).mean_le fun v _ => hper_v_44 v).trans
      (by rw [(unifSiteLaw .d3 L).mean_const])
  -- 5. Pointwise `excess_step4_lower` integrated via `labelMean` and swapped with `π.mean`
  have hexcess_int : ∀ I v s,
      Integrable (fun ω =>
        spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
          ((1 - δ) *
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
              (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).excess W R μ Iᶜ +
          (δ / 4) *
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
              (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).q W R Iᶜ))
        (allMeasure (Sites .d3 L) (Sites .d3 L)) := by
    intro I v s
    have hi := integrable_spinLabelWeight_scalePair_truncPair (l := l) v
      (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
      (readWave .d3 L l N_read v Y_zone s f) ψ hψ W R μ Iᶜ
    have heq : (fun ω =>
        spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
          ((1 - δ) *
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
              (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).excess W R μ Iᶜ +
          (δ / 4) *
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
              (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).q W R Iᶜ)) =
        fun ω => (1 - δ) *
          (spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
              (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).excess W R μ Iᶜ) +
          (δ / 4) *
          (spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
              (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).q W R Iᶜ) := by
      funext ω; ring
    rw [heq]
    exact (hi.2.2.2.const_mul _).add (hi.2.1.const_mul _)
  rw [labelMean_comm_lawMean π (unifSiteLaw .d3 L) Y_zone f _ hexcess_int]
  have hstep4_lm :
      labelMean .d3 L l N_read (unifSiteLaw .d3 L) Y_zone f
        (fun v s ω => π.mean (fun I =>
          (1 - δ) *
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
              (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).excess W R μ Iᶜ +
          (δ / 4) *
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
              (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).q W R Iᶜ)) ≤
      (1 - δ / 2) * labelMean .d3 L l N_read (unifSiteLaw .d3 L) Y_zone f
        (fun v s ω => π.mean (fun I =>
          (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
            (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).qbar W R Iᶜ)) -
      R ^ 2 * μ * labelMean .d3 L l N_read (unifSiteLaw .d3 L) Y_zone f
        (fun v s ω => π.mean (fun I =>
          (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
            (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).localTrace Iᶜ)) +
      δ * |R ^ 2 * μ| * labelMean .d3 L l N_read (unifSiteLaw .d3 L) Y_zone f
        (fun v s ω => π.mean (fun I =>
          (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
            (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).localTrace Iᶜ)) +
      labelMean .d3 L l N_read (unifSiteLaw .d3 L) Y_zone f
        (fun v s _ => π.mean (fun I =>
          exchangeDensity 3 *
            (((lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s) ∩ Iᶜ).card : ℝ) / R ^ 3)) := by
    have hint_lhs4 : ∀ v s,
        Integrable (fun ω =>
          spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
            π.mean (fun I =>
              (1 - δ) *
                (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
                  (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).excess W R μ Iᶜ +
              (δ / 4) *
                (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
                  (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).q W R Iᶜ))
          (allMeasure (Sites .d3 L) (Sites .d3 L)) := by
      intro v s
      have heq : (fun ω =>
          spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
            π.mean (fun I =>
              (1 - δ) *
                (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
                  (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).excess W R μ Iᶜ +
              (δ / 4) *
                (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
                  (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).q W R Iᶜ)) =
          fun ω => ∑ I : Region .d3 L, π.weight I *
            (spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
              ((1 - δ) *
                (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
                  (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).excess W R μ Iᶜ +
              (δ / 4) *
                (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
                  (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).q W R Iᶜ)) := by
        funext ω; unfold Law.mean; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [heq]
      exact integrable_finsetSum _ fun I _ => (hexcess_int I v s).const_mul _
    have hint_qb_Ic : ∀ v s,
        Integrable (fun ω =>
          spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
            π.mean (fun I =>
              (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
                (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).qbar W R Iᶜ))
          (allMeasure (Sites .d3 L) (Sites .d3 L)) := by
      intro v s
      have heq : (fun ω =>
          spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
            π.mean (fun I =>
              (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
                (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).qbar W R Iᶜ)) =
          fun ω => ∑ I : Region .d3 L, π.weight I *
            (spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
              (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
                (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).qbar W R Iᶜ) := by
        funext ω; unfold Law.mean; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [heq]
      exact integrable_finsetSum _ fun I _ =>
        ((integrable_spinLabelWeight_scalePair_truncPair (l := l) v _ _ ψ hψ W R 0 Iᶜ).2.2.1).const_mul _
    have hint_ex_Ic : ∀ v s,
        Integrable (fun ω =>
          spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
            π.mean (fun I =>
              exchangeDensity 3 *
                (((lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s) ∩ Iᶜ).card : ℝ) / R ^ 3))
          (allMeasure (Sites .d3 L) (Sites .d3 L)) :=
      fun v s => ((integral_spinLabelWeight v _).1).mul_const _
    let RHS_fn : Sites .d3 L → (Sites .d3 L → ZMod N_read) →
        (Sites .d3 L → Label (Sites .d3 L)) → ℝ :=
      fun v s ω =>
        (1 - δ / 2) * π.mean (fun I =>
          (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
            (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).qbar W R Iᶜ) +
        ((-R ^ 2 * μ + δ * |R ^ 2 * μ|) * π.mean (fun I =>
          (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
            (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).localTrace Iᶜ) +
        π.mean (fun I =>
          exchangeDensity 3 *
            (((lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s) ∩ Iᶜ).card : ℝ) / R ^ 3))
    have hint_RHS : ∀ v s,
        Integrable (fun ω =>
          spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω * RHS_fn v s ω)
          (allMeasure (Sites .d3 L) (Sites .d3 L)) := by
      intro v s
      have heq : (fun ω =>
          spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω * RHS_fn v s ω) =
          fun ω =>
            (1 - δ / 2) *
              (spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
                π.mean (fun I =>
                  (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
                    (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).qbar W R Iᶜ)) +
            ((-R ^ 2 * μ + δ * |R ^ 2 * μ|) *
              (spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
                π.mean (fun I =>
                  (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
                    (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).localTrace Iᶜ)) +
              (spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
                π.mean (fun I =>
                  exchangeDensity 3 *
                    (((lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s) ∩ Iᶜ).card : ℝ) / R ^ 3))) := by
        funext ω; dsimp only [RHS_fn]; ring
      rw [heq]
      exact ((hint_qb_Ic v s).const_mul _).add
        (((hint_tr_Ic v s).const_mul _).add (hint_ex_Ic v s))
    have hpt : ∀ v s ω,
        π.mean (fun I =>
          (1 - δ) *
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
              (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).excess W R μ Iᶜ +
          (δ / 4) *
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
              (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).q W R Iᶜ) ≤
        RHS_fn v s ω := by
      intro v s ω
      let p_ψ := scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
        (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ
      have hI_le : ∀ I : Region .d3 L, 0 < π.weight I →
          (1 - δ) * p_ψ.excess W R μ Iᶜ + (δ / 4) * p_ψ.q W R Iᶜ ≤
          (1 - δ / 2) * p_ψ.qbar W R Iᶜ +
            (-R ^ 2 * μ + δ * |R ^ 2 * μ|) * p_ψ.localTrace Iᶜ +
            exchangeDensity 3 *
              (((lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s) ∩ Iᶜ).card : ℝ) / R ^ 3 := by
        intro I _
        have hex := excess_step4_lower p_ψ W hα (μ := μ) hR hδ.le Iᶜ
        have htr_nn : 0 ≤ p_ψ.localTrace Iᶜ :=
          Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
            (Complex.nonneg_iff.mp (p_ψ.positive.diag_nonneg (i := (x, i)))).1
        have habs_μ : δ * (R ^ 2 * μ) * p_ψ.localTrace Iᶜ ≤
            δ * |R ^ 2 * μ| * p_ψ.localTrace Iᶜ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_abs_self _) hδ.le) htr_nn
        have hΩ_eq : p_ψ.Ω = lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s := by
          simp [p_ψ]
        rw [hΩ_eq] at hex
        dsimp only [Dim.toNat] at hex
        linarith only [hex, habs_μ]
      refine (π.mean_le hI_le).trans (le_of_eq ?_)
      dsimp only [RHS_fn, p_ψ]
      rw [π.mean_add, π.mean_add, π.mean_scale, π.mean_scale]
      ring
    refine (labelMean_le (unifSiteLaw .d3 L) Y_zone f _ RHS_fn
      hint_lhs4 hint_RHS (fun v s ω _ => hpt v s ω)).trans (le_of_eq ?_)
    dsimp only [RHS_fn]
    have hi1 : ∀ v s,
        Integrable (fun ω =>
          spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
            ((1 - δ / 2) * π.mean (fun I =>
              (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
                (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).qbar W R Iᶜ)))
          (allMeasure (Sites .d3 L) (Sites .d3 L)) := by
      intro v s
      simpa only [mul_left_comm] using (hint_qb_Ic v s).const_mul (1 - δ / 2)
    have hi2 : ∀ v s,
        Integrable (fun ω =>
          spinLabelWeight .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω *
            ((-R ^ 2 * μ + δ * |R ^ 2 * μ|) * π.mean (fun I =>
              (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
                (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).localTrace Iᶜ)))
          (allMeasure (Sites .d3 L) (Sites .d3 L)) := by
      intro v s
      simpa only [mul_left_comm] using (hint_tr_Ic v s).const_mul (-R ^ 2 * μ + δ * |R ^ 2 * μ|)
    rw [labelMean_add (unifSiteLaw .d3 L) Y_zone f _ _ hi1
        (fun v s => ((hi2 v s).add (hint_ex_Ic v s)).congr
          (Filter.Eventually.of_forall fun ω => by dsimp only [Pi.add_apply]; ring)),
      labelMean_add (unifSiteLaw .d3 L) Y_zone f _ _ hi2 hint_ex_Ic,
      labelMean_scale, labelMean_scale]
    ring
  -- 6. Combine `exteriorGrand`, `mean_occupation_split`, and Steps 1–4!
  have hext_mean :
      π.mean (fun I => exteriorGrand .d3 R m Iᶜ f) =
        π.mean (fun I => R ^ 2 * kineticTouching .d3 Iᶜ f) +
          π.mean (fun I =>
            exchangeDensity 3 * (Iᶜ.card : ℝ) / R ^ 3 * nsq f - singlets .d3 Iᶜ f / R ^ 3) -
          m * weightedOccupation ϕ f - m * weightedOccupation ψt f := by
    have hsplit_occ := mean_occupation_split π ψ ψt hpart hsupp_ψt f
    have h1 : π.mean (fun I => exteriorGrand .d3 R m Iᶜ f) =
        π.mean (fun I => R ^ 2 * kineticTouching .d3 Iᶜ f) +
          π.mean (fun I =>
            exchangeDensity 3 * (Iᶜ.card : ℝ) / R ^ 3 * nsq f - singlets .d3 Iᶜ f / R ^ 3) -
          m * π.mean (fun I => occupation .d3 Iᶜ f) := by
      have hfun : (fun I : Region .d3 L => exteriorGrand .d3 R m Iᶜ f) =
          fun I => (R ^ 2 * kineticTouching .d3 Iᶜ f +
            (exchangeDensity 3 * (Iᶜ.card : ℝ) / R ^ 3 * nsq f - singlets .d3 Iᶜ f / R ^ 3)) +
            (-m) * occupation .d3 Iᶜ f := by
        funext I; unfold exteriorGrand; simp only [Dim.toNat]; ring
      rw [hfun, π.mean_add, π.mean_add, π.mean_scale (-m)]
      ring
    rw [h1, hsplit_occ]
    dsimp only [ϕ]
    ring
  rw [hext_mean]
  -- Bound the chemical-potential difference `- R^2 μ * tr_Ic + δ |R^2 μ| * tr_Ic + m * wo_ϕ`
  have hchem_diff :
      -R ^ 2 * μ * labelMean .d3 L l N_read (unifSiteLaw .d3 L) Y_zone f
          (fun v s ω => π.mean (fun I =>
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
              (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).localTrace Iᶜ)) +
        δ * |R ^ 2 * μ| * labelMean .d3 L l N_read (unifSiteLaw .d3 L) Y_zone f
          (fun v s ω => π.mean (fun I =>
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
              (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).localTrace Iᶜ)) +
        m * weightedOccupation ϕ f ≤
      |R ^ 2 * μ| * ((C₄₄ / τ₀) * ((l : ℝ) / R) ^ 2) * weightedKinetic .d3 R ϕ f +
        (δ' + δ * |R ^ 2 * μ| +
          |R ^ 2 * μ| * ((C₄₄ / τ₀) * ((l : ℝ) ^ 4 * (C_φ + C_ψ) ^ 2 / (q : ℝ) ^ 2) +
            13 / (τ₀ * (N_read : ℝ)))) *
          (M_occ * s₁ ^ 3 * cubeWeight D J f S₁) := by
    let T_Ic := labelMean .d3 L l N_read (unifSiteLaw .d3 L) Y_zone f
      (fun v s ω => π.mean (fun I =>
        (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)
          (readWave .d3 L l N_read v Y_zone s f) ω) ψ hψ).localTrace Iᶜ))
    let T_Ωc := labelMean .d3 L l N_read (unifSiteLaw .d3 L) Y_zone f
      (fun v s ω =>
        (scalePair (rawPair .d3 L l v (readWave .d3 L l N_read v Y_zone s f) ω) ϕ hϕ).localTrace
          (lowExchangeRegion .d3 L l N_read τ₀ v Y_zone s)ᶜ)
    change -R ^ 2 * μ * T_Ic + δ * |R ^ 2 * μ| * T_Ic + m * weightedOccupation ϕ f ≤ _
    have hT_eq : T_Ic = weightedOccupation ϕ f - T_Ωc := by linarith only [htr_sum_eq]
    have hT_le : T_Ic ≤ weightedOccupation ϕ f := by linarith only [htr_sum_eq, hΩc_nn]
    have hwo_nn : 0 ≤ weightedOccupation ϕ f := by linarith only [htr_Ic_nn, hT_le]
    have h1 : (m - R ^ 2 * μ) * weightedOccupation ϕ f ≤ δ' * weightedOccupation ϕ f :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans hm_slope) hwo_nn
    have h2 : R ^ 2 * μ * T_Ωc ≤ |R ^ 2 * μ| * T_Ωc :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hΩc_nn
    have h3 : δ * |R ^ 2 * μ| * T_Ic ≤ δ * |R ^ 2 * μ| * weightedOccupation ϕ f :=
      mul_le_mul_of_nonneg_left hT_le (by positivity)
    have h_first : -R ^ 2 * μ * T_Ic + m * weightedOccupation ϕ f =
        (m - R ^ 2 * μ) * weightedOccupation ϕ f + R ^ 2 * μ * T_Ωc := by
      rw [hT_eq]; ring
    have hwo_mul := mul_le_mul_of_nonneg_left hwo_ϕ_S₁ (show 0 ≤ δ' + δ * |R ^ 2 * μ| by positivity)
    have h4 : -R ^ 2 * μ * T_Ic + δ * |R ^ 2 * μ| * T_Ic + m * weightedOccupation ϕ f ≤
        (δ' + δ * |R ^ 2 * μ|) * (M_occ * s₁ ^ 3 * cubeWeight D J f S₁) +
          |R ^ 2 * μ| * T_Ωc := by
      have hexp_wo : (δ' + δ * |R ^ 2 * μ|) * weightedOccupation ϕ f =
          δ' * weightedOccupation ϕ f + δ * |R ^ 2 * μ| * weightedOccupation ϕ f := by ring
      linarith only [h_first, h1, h2, h3, hwo_mul, hexp_wo]
    have h5 := mul_le_mul_of_nonneg_left hΩc_le (abs_nonneg (R ^ 2 * μ))
    have hexp_5 :
        (δ' + δ * |R ^ 2 * μ|) * (M_occ * s₁ ^ 3 * cubeWeight D J f S₁) +
          |R ^ 2 * μ| *
            ((C₄₄ / τ₀) * ((l : ℝ) / R) ^ 2 * weightedKinetic .d3 R ϕ f +
              ((C₄₄ / τ₀) * ((l : ℝ) ^ 4 * (C_φ + C_ψ) ^ 2 / (q : ℝ) ^ 2) +
                13 / (τ₀ * (N_read : ℝ))) * (M_occ * s₁ ^ 3 * cubeWeight D J f S₁)) =
        |R ^ 2 * μ| * ((C₄₄ / τ₀) * ((l : ℝ) / R) ^ 2) * weightedKinetic .d3 R ϕ f +
          (δ' + δ * |R ^ 2 * μ| +
            |R ^ 2 * μ| * ((C₄₄ / τ₀) * ((l : ℝ) ^ 4 * (C_φ + C_ψ) ^ 2 / (q : ℝ) ^ 2) +
              13 / (τ₀ * (N_read : ℝ)))) *
            (M_occ * s₁ ^ 3 * cubeWeight D J f S₁) := by ring
    linarith only [h4, h5, hexp_5]
  -- Bound the total kinetic, `S₁`, and `S₂` error coefficients via `prop_4_6_coeff_bounds`
  have hk_ϕ_nn := weightedKinetic_nonneg (d := .d3) R ϕ f
  have hN_pos : (0 : ℝ) < (N_read : ℝ) := by exact_mod_cast (by omega : 0 < N_read)
  obtain ⟨hkin_total, hS₁_total, hS₂_total⟩ :=
    prop_4_6_coeff_bounds (C_red := C_red) hC₁ hC₃ hC₄₄ hM_occ rfl hRWs_one
      (Nat.cast_nonneg l) hN_pos hs₁_pos hδ hδ1 hδ' hδ'1 hτ₀
      hA hC_II hCφ hCψ hcw_S₁_nn hcw_S₂_nn hR hkin_abs hsmall
      ⟨div_nonneg zero_le_one (Nat.cast_nonneg l), div_nonneg (Nat.cast_nonneg l) hq_pos.le⟩
  have hkin_drop := mul_le_mul_of_nonneg_right hkin_total hk_ϕ_nn
  have h1mk_nn0 : 0 ≤ 1 - δ / 2 := by linarith only [hδ1]
  have h23_scaled := mul_le_mul_of_nonneg_left h23_qbar h1mk_nn0
  have h23_dist :
      (1 - δ / 2) *
        ((1 + C₃ * (1 + C_II) * δ' +
          (C₃ / (δ' * τ₀)) * ((l : ℝ) / (W.s : ℝ)) ^ 2) * weightedKinetic .d3 R ϕ f +
        (C₃ * (1 + C_II) * δ' +
          (C₃ * (1 + C_II) / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) +
          (C₃ / (δ' * τ₀ * (N_read : ℝ))) * (R / (W.s : ℝ)) ^ 2 +
          (C₃ / (δ' * τ₀)) * (R / (W.s : ℝ)) ^ 2 *
            ((l : ℝ) ^ 4 * (C_φ + C_ψ) ^ 2 / (q : ℝ) ^ 2)) *
          (M_occ * s₁ ^ 3 * cubeWeight D J f S₁) +
        ((3 / 2) * C_φ * M_occ) * s₁ * cubeWeight D J f S₂) =
      ((1 - δ / 2) *
        (1 + C₃ * (1 + C_II) * δ' + (C₃ / (δ' * τ₀)) * ((l : ℝ) / (W.s : ℝ)) ^ 2)) *
        weightedKinetic .d3 R ϕ f +
      (1 - δ / 2) *
        ((C₃ * (1 + C_II) * δ' +
          (C₃ * (1 + C_II) / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) +
          (C₃ / (δ' * τ₀ * (N_read : ℝ))) * (R / (W.s : ℝ)) ^ 2 +
          (C₃ / (δ' * τ₀)) * (R / (W.s : ℝ)) ^ 2 *
            ((l : ℝ) ^ 4 * (C_φ + C_ψ) ^ 2 / (q : ℝ) ^ 2)) *
          (M_occ * s₁ ^ 3 * cubeWeight D J f S₁)) +
      (1 - δ / 2) * (((3 / 2) * C_φ * M_occ) * s₁ * cubeWeight D J f S₂) := by ring
  rw [h23_dist] at h23_scaled
  have hkin_sum :
      ((1 - δ / 2) *
        (1 + C₃ * (1 + C_II) * δ' + (C₃ / (δ' * τ₀)) * ((l : ℝ) / (W.s : ℝ)) ^ 2)) *
        weightedKinetic .d3 R ϕ f +
      |R ^ 2 * μ| * ((C₄₄ / τ₀) * ((l : ℝ) / R) ^ 2) * weightedKinetic .d3 R ϕ f =
      ((1 - δ / 2) *
        (1 + C₃ * (1 + C_II) * δ' + (C₃ / (δ' * τ₀)) * ((l : ℝ) / (W.s : ℝ)) ^ 2) +
        |R ^ 2 * μ| * ((C₄₄ / τ₀) * ((l : ℝ) / R) ^ 2)) *
        weightedKinetic .d3 R ϕ f := by ring
  dsimp only [s₁, S₁] at h1_mean h2_kin hstep4_lm h23_scaled hchem_diff hkin_drop hkin_sum hS₁_total hS₂_total ⊢
  linarith only [h1_mean, h2_kin, hstep4_lm, h23_scaled, hchem_diff, hkin_drop, hkin_sum, hS₁_total, hS₂_total]

open Classical in
/-- **Proposition 4.6 (`L → ∞` thermodynamic-volume form on `(ℤ / Lℤ)^3`):**
For every volume-density tolerance `ξ > 0`, eventually for all large torus periods `L`
(`∀ᶠ L : ℕ in atTop`), the finite-torus cut term `(12 * L² / R³) ‖f‖²` is absorbed into
`ξ * vol .d3 R Finset.univ * nsq f` (`o(1) V ‖f‖²` as `L → ∞`). -/
theorem proposition_4_6 :
    ∃ C_red : ℝ, 0 < C_red ∧
      ∀ (q l N_read : ℕ) [NeZero N_read] (W : Window)
        {J b R m μ δ δ' τ₀ A C_II C_φ C_ψ ξ : ℝ},
        1 / 2 ≤ W.α →
        2 ≤ N_read → 1 ≤ l → 2 * l ≤ q →
        (loopLen 3 (2 * l) : ℝ) ≤ (q : ℝ) →
        0 < J → R = polaronR .d3 (4 / J) → (W.s : ℝ) ≤ R →
        0 < δ → δ ≤ 1 → 0 < δ' → δ' ≤ 1 → 0 < τ₀ → 0 < ξ →
        0 ≤ A → 0 ≤ C_II → 0 ≤ C_φ → 0 ≤ C_ψ →
        |m - R ^ 2 * μ| ≤ δ' →
        (1 - δ / 2) * (1 + C_red * (1 + C_II) * δ' +
            (C_red / (δ' * τ₀)) * ((l : ℝ) / (W.s : ℝ)) ^ 2) +
          |R ^ 2 * μ| * (C_red / τ₀) * ((l : ℝ) / R) ^ 2 ≤ 1 - δ' →
        τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ) +
          (1 + C_II) * δ' +
          ((1 + C_II) / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) +
          (1 + |R ^ 2 * μ|) * (1 / (δ' * τ₀ * (N_read : ℝ))) * (R / (W.s : ℝ)) ^ 2 +
          (1 + |R ^ 2 * μ|) * (1 / (δ' * τ₀)) * (R / (W.s : ℝ)) ^ 2 *
            ((l : ℝ) ^ 4 * (1 + C_φ + C_ψ) ^ 2 / (q : ℝ) ^ 2) ≤ δ →
        ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (D : Grid .d3 L q) {u : Sites .d3 L → Kind},
          SpinLabelOneBodyFixedShift L l W R δ' C_II (loopLen 3 (2 * l) : ℝ) ((C_φ + C_ψ) / (q : ℝ)) →
          ∀ (π : Law (Region .d3 L))
            (ψ ψt : Sites .d3 L → ℝ) (hψ : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1),
          (∀ x, ψ x ^ 2 + ψt x ^ 2 = 1) →
          (∀ x, ψt x ≠ 0 → extProfile π x = 1) →
          ∀ (S₂ : Finset (Sites .d3 L)), S₂ ⊆ corners .d3 L q →
          (∀ I, 0 < π.weight I →
            (∀ x ∈ rim .d3 I ∪ rim .d3 Iᶜ, siteCorner q x ∈ S₂) ∧
            (∀ z ∈ S₂, ∀ j, ((planes .d3 I (cube q z) j).card : ℝ) ≤ A)) →
          (∀ x, x ∉ S₂.biUnion (cube q) →
            (∀ y, (torusGraph Dim.d3.toNat L).Adj x y →
              extProfile π y = extProfile π x ∧ ψ y = ψ x ∧ ψt y = ψt x) ∧
            (∀ a : Fin Dim.d3.toNat, ∀ t : ℕ, t < W.stop →
              extProfile π (x + (Pi.single a (t : ZMod L) : Sites .d3 L)) = extProfile π x ∧
              extProfile π (x - (Pi.single a (t : ZMod L) : Sites .d3 L)) = extProfile π x)) →
          (∀ x ∈ S₂.biUnion (cube q), ∀ y, (torusGraph Dim.d3.toNat L).Adj x y →
            |extProfile π y - extProfile π x| ≤ C_φ / (q : ℝ)) →
          (∀ x ∈ S₂.biUnion (cube q),
            |∑ y ∈ Finset.univ.filter (fun y => (torusGraph Dim.d3.toNat L).Adj x y),
              (extProfile π y ^ 2 - extProfile π x ^ 2)| ≤ C_φ / (q : ℝ) ^ 2) →
          (∀ z : Sites .d3 L, ∀ a : Fin Dim.d3.toNat,
            |extProfile π (z + (Pi.single a 1 : Sites .d3 L)) ^ 2 +
              extProfile π (z - (Pi.single a 1 : Sites .d3 L)) ^ 2 -
              2 * extProfile π z ^ 2| ≤ C_φ / (q : ℝ) ^ 2) →
          (∀ x ∈ S₂.biUnion (cube q), ∀ y, (torusGraph Dim.d3.toNat L).Adj x y →
            |ψ y - ψ x| ≤ C_ψ / (q : ℝ) ∧ |ψt y - ψt x| ≤ C_ψ / (q : ℝ)) →
          ∀ {f : Wave .d3 L},
          (∀ η, f η ≠ 0 → ∀ a ∈ corners .d3 L q, D.fits J b (u a) a (holes η)) →
          π.mean (fun I =>
            labelMean .d3 L l N_read (unifSiteLaw .d3 L) (nonVoidZone .d3 L q u) f
              (fun v s ω =>
                (1 - δ) *
                  (scalePair
                    (truncPair .d3 L l v
                      (lowExchangeRegion .d3 L l N_read τ₀ v (nonVoidZone .d3 L q u) s)
                      (readWave .d3 L l N_read v (nonVoidZone .d3 L q u) s f) ω)
                    ψ hψ).excess W R μ Iᶜ +
                (δ / 4) *
                  (scalePair
                    (truncPair .d3 L l v
                      (lowExchangeRegion .d3 L l N_read τ₀ v (nonVoidZone .d3 L q u) s)
                      (readWave .d3 L l N_read v (nonVoidZone .d3 L q u) s f) ω)
                    ψ hψ).q W R Iᶜ)) +
            weightedKinetic .d3 R ψt f - m * weightedOccupation ψt f -
            C_red * (1 + |R ^ 2 * μ|) * δ * ((q : ℝ) / R) ^ 3 *
              cubeWeight D J f (extNonVoidCubes .d3 L q π u) -
            C_red * (1 + C_φ + C_φ ^ 2 + C_ψ ^ 2 + A * ((l : ℝ) / R) * ((q : ℝ) / R)) *
              ((q : ℝ) / R) * cubeWeight D J f S₂ -
            ξ * vol .d3 R (Finset.univ : Region .d3 L) * nsq f ≤
          π.mean (fun I => exteriorGrand .d3 R m Iᶜ f) := by
  obtain ⟨C_red, hC_red, hfin⟩ := proposition_4_6_finite
  refine ⟨C_red, hC_red, ?_⟩
  intro q l N_read _ W J b R m μ δ δ' τ₀ A C_II C_φ C_ψ ξ
    hα hN hl h2lq hloop_q hJ hR_eq hWsR hδ hδ1 hδ' hδ'1 hτ₀ hξ hA hC_II hCφ hCψ
    hm_slope hkin_abs hsmall
  let L₀ : ℕ := max (max q (20 * (2 * l + 2))) (Nat.ceil (12 / ξ))
  filter_upwards [Filter.eventually_ge_atTop L₀] with L hLL₀
  intro _ D u hII π ψ ψt hψ hpart hsupp_ψt S₂ hS₂ hsurf_I hloc_S₂ hφ_lip hφ_lap hφ_d2 hψ_lip
    f hfits
  have hqL : q ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hLL₀
  have h20L : 20 * (2 * l + 2) ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hLL₀
  have hceilL : Nat.ceil (12 / ξ) ≤ L := (le_max_right _ _).trans hLL₀
  have h12_le : 12 ≤ ξ * (L : ℝ) := by
    have h1 : 12 / ξ ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceilL)
    rw [mul_comm]
    exact (div_le_iff₀ hξ).mp h1
  have hR : 0 < R := hR_eq ▸ polaronR_pos .d3 (show 0 < 4 / J by positivity)
  have hvol_eq : vol .d3 R (Finset.univ : Region .d3 L) = (L : ℝ) ^ 3 / R ^ 3 := by
    unfold vol
    rw [Finset.card_univ, Phys.card_site]
    simp [Dim.toNat]
  have hcut_le : (12 * (L : ℝ) ^ 2 / R ^ 3) * nsq f ≤
      ξ * vol .d3 R (Finset.univ : Region .d3 L) * nsq f := by
    rw [hvol_eq]
    refine mul_le_mul_of_nonneg_right ?_ (nsq_nonneg f)
    have hm := mul_le_mul_of_nonneg_right h12_le (show 0 ≤ (L : ℝ) ^ 2 / R ^ 3 by positivity)
    linarith [show 12 * ((L : ℝ) ^ 2 / R ^ 3) = 12 * (L : ℝ) ^ 2 / R ^ 3 by ring,
      show (ξ * (L : ℝ)) * ((L : ℝ) ^ 2 / R ^ 3) = ξ * ((L : ℝ) ^ 3 / R ^ 3) by ring]
  have hmain := hfin L q l N_read D W hα hN hl h2lq hqL h20L hloop_q hJ hR_eq hWsR
    hδ hδ1 hδ' hδ'1 hτ₀ hA hC_II hCφ hCψ hII hm_slope hkin_abs hsmall
    π ψ ψt hψ hpart hsupp_ψt S₂ hS₂ hsurf_I hloc_S₂ hφ_lip hφ_lap hφ_d2 hψ_lip hfits
  linarith

end Proposition46

end Outside
end WeakExchange
