-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.NoReadOutside2D
public import SquareTJ.Leaf2D
public import SquareTJ.SurfaceTexture
public import WeakExchange.ExteriorLengths
public import WeakExchange.LabelBounds
public import WeakExchange.Crude
public import WeakExchange.BalancedLimit
public import WeakExchange.JointStateCore
public import WeakExchange.ManyCollar
public import WeakExchange.SpinWallsBase
import Mathlib

/-!
# Canonical State-Level 2D Interfaces & Physical Definitions (`SquareTJ.Statements2D`)

Provides the exact physical definitions and compiled state-level statements of the paper
for `SquareTJ.Assembly2D` and downstream extensions:

1. **Two-size cell scales & literal eq. `(3.1)` scales (`B1`, `B2`)**:
   - `smallCellSide2D R = ⌈R^(9/20)⌉`, `largeCellSide2D R c₀ w = 20 ⌈(w R / c₀)^{1/2}⌉`.
   - `Eq31Pointwise c₁ R n₀ s₀ L`: literal the paper eq. `(3.1)` (`n₀ ≥ 1`, `s₀ ≥ 1`,
     `R^{1 - c₁/2} ≤ s₀ ≤ R`, `2^{n₀ + 3} s₀ ≤ L`), covering `s₀ = ⌈R^{0.96}⌉` (K:711) without
     dyadicity or `SlowScale` restrictions.
   - `Eq31Scales c₁ n₀ s₀`: Section 7–8 slow-scale diagonal family (`s₀ → ∞`, `2^{n₀} s₀ / R → 0`,
     `Balanced.SlowScale n₀ s₀`).
2. **Exact `[J] §8.1` `PartDraw` two-size no-reading spin-label experiment (`B1`)**:
   - `partCellOf P x`, `partRawPair`, `partTruncPair`, `partNoReadRegion` (`Ω_ω = ⋃ {D ⊆ Z | |B_D| ≤ τ |D|}`),
     and `partSingleMean2D` averaged uniformly over `P : PartDraw .d2 L p l` (with `CellParams L p l`)
     and Haar `allMeasure (Sites .d2 L) (CellIndex .d2 p)` — NO `cellIdx`, NO `readWave`, NO `readings R`.
   - `TwoSizeOutcome L p p₁ l l₁`, 50/50 mixture `noReadLabelMean2D`, `NoReadSample2D`,
     7 cube observables (including capped bad-cell charge), AND `NoReadSample2D.ExactCosts`
     matching 3D `WeakExchange.Exterior.ExactCosts`.
   - `betaNoRead2D` and `vEmptyNoRead2D` on the small-cell `PartDraw` law.
3. **Physical cutoff `chiHatQ` (`≤ 2/q`-Lipschitz), `D_Q`, and signed fermionic `translateWave` (`B3`)**:
   - `chiHatQ q Q = cos(chiHatAngle q Q)` on the `(3/4) q` annulus around `Q⁺ = enlarged .d2 L q Q`:
     `1` on `Q⁺`, `0` at distance `≥ 3q/4` from `Q⁺` (buffer `q/4` from `(5Q)ᶜ`), proved `2/q`-Lipschitz
     (`chiHatQ_lipschitz`) with `(1 - χ̂_Q²)^{1/2}` proved `3/q`-Lipschitz (`chiHatQ_compl_lipschitz`).
   - `D_chi`, `D_Q_phys`, `D_pos_phys`, `gamma2D_phys` on the large-cell `PartDraw` law.
   - `translateWave a Φ` with the exact fermionic pair gauge `JointState.pairGauge (stdSign _) (shiftSignRule a)`
     (`shiftSignRule a` shifted by `+a` matching `holes (translateConf a η) = (holes η).image (· + a)`),
     proved norm preservation `nsq_translateWave`, and proved hopping/kinetic/occupation covariance
     (`ordCost_translateWave`, `siteOccupation_translateWave`, `kinetic_translateWave`).
4. **General state-level statements (`B5`, `B6`)**:
   - `Theorem_3_1_Physical` (literal `(3.1)`, unrestricted `c₁ > 0`, explicit positive remainder
     `(α₂ - α) * R² * E_tr[X]` with `α₂ = 1 / (π - 1)` and exact `X = G + k_dense + k_cr` matching
     `[K]` K:206, 226–232 & `[III]` (5.7)).
   - `Prop_5_5_Physical` (literal `(3.1)`, concrete 2D near-surface energy `crudeQ2D` built directly
     from `partExtHoleAmp`, `SurfaceTexture.wideBlochDir`, `SurfaceTexture.wideTextureT`,
     `Whitney.whitneyKernel`, and `Wall.tensorSpinAt` on the joint `(τ, 𝒫)` law `section8JointLaw2D`,
     with NO 3D `CrudeSectionInputs` and NO `R²/l⁴` blowup).
   - `Prop_6_1_General` (literal `(3.1)`, `p_L` pinned via `IsLeast` to the finite-volume minimum of
     `surfaceEnergy`, internal-bond `surfaceEnergy` on both premise and conclusion).
   - `Prop_7_2_General` (`D.allowed`, slope `|R² m - κ₂| ≤ δ` covering both unperturbed and perturbed
     perturbed slopes, exact 3-step full-boundary hypothesis `Q ∈ Absorb.collarBoundary .d2 q O`,
     `X.Cubes` + general `ExactCosts`, complementary cutoff `ψt` localized in `Iᶜ`, exact `S₁/S₂/S₃`).
   - *Complex-amplitude physical interfaces (Part 7):*
     Defines `ComplexWave d L := TJConf (Sites d L) → ℂ` and provides full complex-amplitude
     physical interfaces `Theorem_3_1_Physical_Complex`, `Prop_5_5_Physical_Complex` (plus its
     mixed-state ensemble corollary `prop_5_5_physical_complex_ensemble`), `Prop_6_1_General_Complex`,
     and `Prop_7_2_General_Complex`, along with signed fermionic complex translation `translateWaveC`
     (with norm, hopping, occupation, and kinetic covariance) and exact restriction theorems showing
     that every `*_Complex` interface implies the corresponding real `Wave .d2 L` statement via
     `waveToComplex` (including `isLeast_surfaceEnergy_complex_of_real` via real/imaginary splitting).
5. **Corrected Section 7–8 comparison interfaces (`B1–B3`)** used by `SquareTJ.Assembly2D`:
   - `NoReadSpinLaw2D`, `Reduction2DEstimate2D`, `Gluing2DEstimate2D`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Statements2D

open Filter Topology MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.NoReadOutside2D SquareTJ.Leaf2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (holeVec)
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Matrix ComplexOrder ComplexConjugate

local instance instDecidableEqSites2D {L : ℕ} : DecidableEq (Sites .d2 L) :=
  inferInstanceAs (DecidableEq (Fin 2 → ZMod L))

/-! ### Part 1: Two-size cell scales and Equation `(3.1)` scales (`B2`) -/

/-- Small-cell side `l = ⌈R^λ⌉` with `λ = 9/20 ∈ (1/3, 1/2)` (the paper, §2.2 & §7.1). -/
def smallCellSide2D (R : ℝ) : ℕ := Exterior.side R

lemma smallCellSide2D_eq_ceil_rpow {R : ℝ} (hR : 0 ≤ R) :
    smallCellSide2D R = ⌈R ^ ((9 : ℝ) / 20)⌉₊ := by
  unfold smallCellSide2D Exterior.side Exterior.root
  rw [← Real.rpow_mul_natCast hR]
  norm_num

/-- Large-cell side `l₁ = 20 ⌈(w R / c₀)^{1/2}⌉ = 20 ⌈(R / ζ)^{1/2}⌉` with `ζ = c₀ / w`
(the paper, §5.2, §5.5, §7.1). -/
def largeCellSide2D (R c₀ w : ℝ) : ℕ :=
  20 * ⌈Real.sqrt (w * R / c₀)⌉₊

/-- **Literal the paper Equation `(3.1)` (`h:eq:s0`, K:214)** for arbitrary integer parameters
`(n₀, s₀, L)` at fixed `c₁ > 0` and `R`:
`1 ≤ n₀`, `1 ≤ s₀`, `R^{1 - c₁/2} ≤ s₀ ≤ R`, and `2^{n₀ + 3} s₀ ≤ L`.
Allows non-dyadic choices such as `s₀ = ⌈R^{0.96}⌉` (K:711). -/
structure Eq31Pointwise (c₁ R : ℝ) (n₀ s₀ L : ℕ) : Prop where
  n₀_pos : 1 ≤ n₀
  s₀_pos : 1 ≤ s₀
  lower : R ^ (1 - c₁ / 2) ≤ (s₀ : ℝ)
  upper : (s₀ : ℝ) ≤ R
  torus_size : 2 ^ (n₀ + 3) * s₀ ≤ L

/-- Section 7–8 slow-scale diagonal family `(n₀, s₀)` (the paper, §7.1, K:709–724):
`s₀ → ∞`, `2^{n₀} s₀ / R → 0`, `Balanced.SlowScale n₀ s₀`, and eventually `R^{1 - c₁/2} ≤ s₀ R ≤ R`. -/
structure Eq31Scales (c₁ : ℝ) (n₀ : ℕ) (s₀ : ℝ → ℕ) : Prop where
  c₁_pos : 0 < c₁
  slow : Balanced.SlowScale n₀ s₀
  grows : Tendsto s₀ atTop atTop
  sublinear : Tendsto (fun R : ℝ => ((2 ^ n₀ * s₀ R : ℕ) : ℝ) / R) atTop (𝓝 0)
  lower_upper : ∀ᶠ R : ℝ in atTop, R ^ (1 - c₁ / 2) ≤ (s₀ R : ℝ) ∧ (s₀ R : ℝ) ≤ R

lemma eq31Scales_of_slowScale {c₁ : ℝ} (hc₁ : 0 < c₁) {n₀ : ℕ} {s₀ : ℝ → ℕ}
    (hslow : Balanced.SlowScale n₀ s₀)
    (hgrows : Tendsto s₀ atTop atTop)
    (hsub : Tendsto (fun R : ℝ => ((2 ^ n₀ * s₀ R : ℕ) : ℝ) / R) atTop (𝓝 0)) :
    Eq31Scales c₁ n₀ s₀ :=
  ⟨hc₁, hslow, hgrows, hsub, hslow.2 c₁ hc₁⟩

/-- No-reading two-size geometry predicates at scales `l = smallCellSide2D R` and
`l₁ = largeCellSide2D R c₀ w` (no `readings R` parameter). -/
structure NoReadGeometry2D (R w : ℝ) (q l l₁ : ℕ) : Prop where
  pos_small : 1 ≤ l
  pos_large : 1 ≤ l₁
  fine_small : 8 * l ≤ q
  fine_large : 8 * l₁ ≤ q
  loop_small : 21 * w * R + (Plaquette.loopLen Dim.d2.toNat (2 * l) : ℝ) ≤ q
  loop_large : 21 * w * R + (Plaquette.loopLen Dim.d2.toNat (2 * l₁) : ℝ) ≤ q
  surface : 10 * w * R + 6 * (l : ℝ) ≤ q
  mesh : ((l : ℝ) / R) * ((q : ℝ) / R) ≤ 1

/-! ### Part 2: Exact `[J] §8.1` `PartDraw` two-size no-reading spin-label experiment (`B1`) -/

section PartDrawSpinLabels2D

variable {L : ℕ} [NeZero L]

/-- Complex lift of a real wave function `f : Wave .d2 L` (no spectral reading phase). -/
def waveToComplex (f : Wave .d2 L) : TJConf (Sites .d2 L) → ℂ :=
  fun η => (f η : ℂ)

/-- Uniform probability law on a finite nonempty type `α`. -/
def uniformLaw (α : Type) [Fintype α] [Nonempty α] : Law α where
  weight := fun _ => 1 / (Fintype.card α : ℝ)
  nonnegative := fun _ => by positivity
  total := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
    field_simp [hcard.ne']

/-- Unique cell index `J : CellIndex .d2 p` containing site `x` under the `[J] §8.1` partition
`P : PartDraw .d2 L p l` (when `CellParams L p l` and `2 * l ≤ L`, `biUnion_partCell` and
`partCell_pairwiseDisjoint` guarantee existence and uniqueness). -/
def partCellOf {p l : ℕ} [NeZero p] (P : PartDraw .d2 L p l) (x : Sites .d2 L) :
    CellIndex .d2 p :=
  if h : ∃ J : CellIndex .d2 p, x ∈ partCell P J then h.choose else fun _ => 0

lemma mem_partCell_partCellOf {p l : ℕ} [NeZero p] (hp : CellParams L p l) (h2l : 2 * l ≤ L)
    (P : PartDraw .d2 L p l) (x : Sites .d2 L) :
    x ∈ partCell P (partCellOf P x) := by
  have hex : ∃ J : CellIndex .d2 p, x ∈ partCell P J := by
    have hx : x ∈ (Finset.univ : Finset (CellIndex .d2 p)).biUnion (partCell P) := by
      have hcov := biUnion_partCell hp h2l P
      have hmem : x ∈ (Finset.univ : Region .d2 L) := Finset.mem_univ x
      rw [← hcov] at hmem
      convert hmem
    obtain ⟨J, _, hJ⟩ := Finset.mem_biUnion.mp hx
    exact ⟨J, hJ⟩
  simp only [partCellOf, dite_eq_left hex]
  exact hex.choose_spec

lemma partCellOf_eq_iff {p l : ℕ} [NeZero p] (hp : CellParams L p l) (h2l : 2 * l ≤ L)
    (P : PartDraw .d2 L p l) (x : Sites .d2 L) (J : CellIndex .d2 p) :
    partCellOf P x = J ↔ x ∈ partCell P J := by
  constructor
  · rintro rfl; exact mem_partCell_partCellOf hp h2l P x
  · intro hx
    by_contra hne
    exact Finset.disjoint_left.mp
      (partCell_pairwiseDisjoint hp h2l P (Finset.mem_univ _) (Finset.mem_univ _) hne)
      (mem_partCell_partCellOf hp h2l P x) hx

/-- Complex-conjugated cell spinor `χ_σ(x) = conj(dirVec(ω(partCellOf P x).1))` for a `[J] §8.1`
partition draw `P : PartDraw .d2 L p l`. -/
def partLabelSpinor {p l : ℕ} [NeZero p] (P : PartDraw .d2 L p l)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) (x : Sites .d2 L) : Spinor :=
  fun i => conj (dirVec (ω (partCellOf P x)).1 i)

lemma partLabelSpinor_unit {p l : ℕ} [NeZero p] (P : PartDraw .d2 L p l)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) (x : Sites .d2 L) :
    ∑ i : Fin 2, ‖partLabelSpinor P ω x i‖ ^ 2 = 1 := by
  have h1 : ∀ i : Fin 2, ‖partLabelSpinor P ω x i‖ ^ 2 =
      ‖dirVec (ω (partCellOf P x)).1 i‖ ^ 2 := fun i => by
    unfold partLabelSpinor; rw [Complex.norm_conj]
  simp_rw [h1]
  have hu := dirVec_unit (ω (partCellOf P x)).1
  have he : ip (dirVec (ω (partCellOf P x)).1) (dirVec (ω (partCellOf P x)).1) =
      ((∑ i : Fin 2, ‖dirVec (ω (partCellOf P x)).1 i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
      Complex.conj_mul']
    push_cast; ring
  rw [he] at hu
  exact_mod_cast hu

/-- Spin-projected hole-set amplitude `F_ω(X) = ⟨⨂_D b_{χ_D, B_D}, Ψ_X⟩` on `PartDraw .d2 L p l`. -/
def partLabelAmp {p l : ℕ} [NeZero p] (P : PartDraw .d2 L p l)
    (φ : TJConf (Sites .d2 L) → ℂ) (ω : CellIndex .d2 p → Label (Sites .d2 L))
    (X : Finset (Sites .d2 L)) : ℂ :=
  ampl (partCellOf P) X ω (holeVec φ X)

/-- Weight `W_ω = ∑_X |F_ω(X)|²` of spin label `ω` on `PartDraw .d2 L p l`. -/
def partSpinLabelWeight {p l : ℕ} [NeZero p] (P : PartDraw .d2 L p l)
    (φ : TJConf (Sites .d2 L) → ℂ) (ω : CellIndex .d2 p → Label (Sites .d2 L)) : ℝ :=
  ∑ X : Finset (Sites .d2 L), ‖partLabelAmp P φ ω X‖ ^ 2

lemma partSpinLabelWeight_nonneg {p l : ℕ} [NeZero p] (P : PartDraw .d2 L p l)
    (φ : TJConf (Sites .d2 L) → ℂ) (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    0 ≤ partSpinLabelWeight P φ ω :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Normalized antisymmetric one-hole amplitude `(W_ω)^{-1/2} amp sg F_ω Y x` on `PartDraw`. -/
def partNormOneHoleAmp {p l : ℕ} [NeZero p] (P : PartDraw .d2 L p l)
    (φ : TJConf (Sites .d2 L) → ℂ) (ω : CellIndex .d2 p → Label (Sites .d2 L))
    (Y : Finset (Sites .d2 L)) (x : Sites .d2 L) : ℂ :=
  if partSpinLabelWeight P φ ω = 0 then 0
  else ((1 / Real.sqrt (partSpinLabelWeight P φ ω) : ℝ) : ℂ) *
    amp (stdSign (Sites .d2 L)).sgn (partLabelAmp P φ ω) Y x

/-- Conditional one-body hole density matrix `Γ_σ : Kernel .d2 L` on `PartDraw .d2 L p l`. -/
def partRawDensityMatrix {p l : ℕ} [NeZero p] (P : PartDraw .d2 L p l)
    (φ : TJConf (Sites .d2 L) → ℂ) (ω : CellIndex .d2 p → Label (Sites .d2 L)) : Kernel .d2 L :=
  Matrix.of fun a b =>
    ∑ Y : Finset (Sites .d2 L),
      (partLabelSpinor P ω a.1 a.2 * partNormOneHoleAmp P φ ω Y a.1) *
        star (partLabelSpinor P ω b.1 b.2 * partNormOneHoleAmp P φ ω Y b.1)

lemma partRawDensityMatrix_isHermitian {p l : ℕ} [NeZero p] (P : PartDraw .d2 L p l)
    (φ : TJConf (Sites .d2 L) → ℂ) (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    (partRawDensityMatrix P φ ω).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, partRawDensityMatrix, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [star_mul', star_star, mul_comm]

lemma partRawDensityMatrix_posSemidef {p l : ℕ} [NeZero p] (P : PartDraw .d2 L p l)
    (φ : TJConf (Sites .d2 L) → ℂ) (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    (partRawDensityMatrix P φ ω).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨partRawDensityMatrix_isHermitian P φ ω, fun u => ?_⟩
  let z : Finset (Sites .d2 L) → ℂ := fun Y =>
    ∑ a : Orb .d2 L, star (u a) * (partLabelSpinor P ω a.1 a.2 * partNormOneHoleAmp P φ ω Y a.1)
  have heq : star u ⬝ᵥ (partRawDensityMatrix P φ ω) *ᵥ u =
      ((∑ Y : Finset (Sites .d2 L), ‖z Y‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    have hz : ∀ Y, ((‖z Y‖ ^ 2 : ℝ) : ℂ) =
        (∑ a : Orb .d2 L, star (u a) *
          (partLabelSpinor P ω a.1 a.2 * partNormOneHoleAmp P φ ω Y a.1)) *
        (∑ b : Orb .d2 L, star (partLabelSpinor P ω b.1 b.2 * partNormOneHoleAmp P φ ω Y b.1) *
          u b) := by
      intro Y
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      congr 1
      dsimp only [z]
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, Complex.star_def, Complex.conj_conj, mul_comm]
    simp_rw [hz, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, partRawDensityMatrix, Matrix.of_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun Y _ => by ring
  rw [heq, Complex.le_def]
  exact ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _,
    by simp only [Complex.zero_im, Complex.ofReal_im]⟩

lemma partRawDensityMatrix_le_spinProjection {p l : ℕ} [NeZero p] (P : PartDraw .d2 L p l)
    (φ : TJConf (Sites .d2 L) → ℂ) (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    (spinProjection (d := .d2) Finset.univ (partLabelSpinor P ω) -
      partRawDensityMatrix P φ ω).PosSemidef := by
  have hP_herm : (spinProjection (d := .d2) Finset.univ (partLabelSpinor P ω)).IsHermitian := by
    ext ⟨x, i⟩ ⟨y, j⟩
    simp only [Matrix.conjTranspose_apply, spinProjection, Matrix.of_apply, Finset.mem_univ,
      and_true, rankOneProj]
    by_cases h : y = x
    · subst h; simp [star_mul', mul_comm]
    · simp [h, Ne.symm h]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hP_herm.sub (partRawDensityMatrix_isHermitian P φ ω), fun u => ?_⟩
  let c : Sites .d2 L → ℂ := fun x => ∑ i : Fin 2, star (u (x, i)) * partLabelSpinor P ω x i
  have hPu : star u ⬝ᵥ (spinProjection (d := .d2) Finset.univ (partLabelSpinor P ω)) *ᵥ u =
      ((∑ x : Sites .d2 L, ‖c x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcx : ((‖c x‖ ^ 2 : ℝ) : ℂ) =
        (∑ i : Fin 2, star (u (x, i)) * partLabelSpinor P ω x i) *
        (∑ j : Fin 2, star (partLabelSpinor P ω x j) * u (x, j)) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      congr 1
      dsimp only [c]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, Complex.star_def, Complex.conj_conj, mul_comm]
    rw [hcx, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct, spinProjection, Matrix.of_apply, Finset.mem_univ,
      and_true, Pi.star_apply, rankOneProj]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
    simp only [↓reduceIte, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hΓu : star u ⬝ᵥ (partRawDensityMatrix P φ ω) *ᵥ u =
      ((∑ Y : Finset (Sites .d2 L), ‖∑ x : Sites .d2 L, c x * partNormOneHoleAmp P φ ω Y x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    have hz : ∀ Y,
        ((‖∑ x : Sites .d2 L, c x * partNormOneHoleAmp P φ ω Y x‖ ^ 2 : ℝ) : ℂ) =
        (∑ a : Orb .d2 L, star (u a) *
          (partLabelSpinor P ω a.1 a.2 * partNormOneHoleAmp P φ ω Y a.1)) *
        (∑ b : Orb .d2 L, star (partLabelSpinor P ω b.1 b.2 * partNormOneHoleAmp P φ ω Y b.1) *
          u b) := by
      intro Y
      have hlhs : ∑ x : Sites .d2 L, c x * partNormOneHoleAmp P φ ω Y x =
          ∑ a : Orb .d2 L, star (u a) *
            (partLabelSpinor P ω a.1 a.2 * partNormOneHoleAmp P φ ω Y a.1) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [c]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hlhs, Complex.ofReal_pow, ← Complex.mul_conj']
      congr 1
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, Complex.star_def, Complex.conj_conj, mul_comm]
    simp_rw [hz, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, partRawDensityMatrix, Matrix.of_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun Y _ => by ring
  have hpauli : ∑ Y : Finset (Sites .d2 L),
      ‖∑ x : Sites .d2 L, c x * partNormOneHoleAmp P φ ω Y x‖ ^ 2 ≤
      ∑ x : Sites .d2 L, ‖c x‖ ^ 2 := by
    by_cases hW : partSpinLabelWeight P φ ω = 0
    · have h0 : ∑ Y : Finset (Sites .d2 L),
          ‖∑ x : Sites .d2 L, c x * partNormOneHoleAmp P φ ω Y x‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun Y _ => ?_
        simp [partNormOneHoleAmp, hW]
      rw [h0]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · have hW_pos : 0 < partSpinLabelWeight P φ ω :=
        lt_of_le_of_ne (partSpinLabelWeight_nonneg P φ ω) (Ne.symm hW)
      have hpull : ∀ Y, ‖∑ x : Sites .d2 L, c x * partNormOneHoleAmp P φ ω Y x‖ ^ 2 =
          (1 / partSpinLabelWeight P φ ω) *
            ‖∑ x : Sites .d2 L, c x * amp (stdSign (Sites .d2 L)).sgn (partLabelAmp P φ ω) Y x‖ ^ 2 := by
        intro Y
        have hsum : ∑ x : Sites .d2 L, c x * partNormOneHoleAmp P φ ω Y x =
            ((1 / Real.sqrt (partSpinLabelWeight P φ ω) : ℝ) : ℂ) *
              ∑ x : Sites .d2 L, c x * amp (stdSign (Sites .d2 L)).sgn (partLabelAmp P φ ω) Y x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          unfold partNormOneHoleAmp
          rw [ite_eq_right hW]
          ring
        rw [hsum, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          div_pow, one_pow, Real.sq_sqrt hW_pos.le]
      simp_rw [hpull, ← Finset.mul_sum]
      have hpb := pauli_bound (stdSign (Sites .d2 L)).sgn (stdSign (Sites .d2 L)).sq_one
        (stdSign (Sites .d2 L)).anti (partLabelAmp P φ ω) c
      change _ ≤ (∑ x, ‖c x‖ ^ 2) * partSpinLabelWeight P φ ω at hpb
      have hdiv := mul_le_mul_of_nonneg_left hpb (show 0 ≤ 1 / partSpinLabelWeight P φ ω by positivity)
      have hrhs : (1 / partSpinLabelWeight P φ ω) *
          ((∑ x, ‖c x‖ ^ 2) * partSpinLabelWeight P φ ω) = ∑ x, ‖c x‖ ^ 2 := by
        field_simp [hW_pos.ne']
      rwa [hrhs] at hdiv
  rw [Matrix.sub_mulVec, dotProduct_sub, hPu, hΓu, ← Complex.ofReal_sub, Complex.le_def]
  exact ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; linarith,
    by simp only [Complex.zero_im, Complex.ofReal_im]⟩

/-- Raw one-body pair `(Γ_σ, P_σ)` on the `[J] §8.1` partition `P : PartDraw .d2 L p l`. -/
def partRawPair {p l : ℕ} [NeZero p] (P : PartDraw .d2 L p l)
    (φ : TJConf (Sites .d2 L) → ℂ) (ω : CellIndex .d2 p → Label (Sites .d2 L)) : Pair .d2 L where
  Ω := Finset.univ
  χ := partLabelSpinor P ω
  unit := partLabelSpinor_unit P ω
  F := posSemidefFactor (partRawDensityMatrix_posSemidef P φ ω)
  cap := by
    rw [posSemidefFactor_mul_conjTranspose]
    exact partRawDensityMatrix_le_spinProjection P φ ω

/-- Truncated one-body pair `(1_Ω Γ_σ 1_Ω, 1_Ω P_σ)` on the `[J] §8.1` partition `P`. -/
def partTruncPair {p l : ℕ} [NeZero p] (P : PartDraw .d2 L p l) (Ω : Region .d2 L)
    (φ : TJConf (Sites .d2 L) → ℂ) (ω : CellIndex .d2 p → Label (Sites .d2 L)) : Pair .d2 L :=
  (partRawPair P φ ω).truncate (Outside.regionInd Ω) (Outside.regionInd_mem_Icc Ω)

/-- **the paper Equation `(2.3)` no-reading region `Ω_ω` on the `[J] §8.1` partition `P`**:
`Ω_ω = ⋃ {D = partCell P J | D ⊆ Z ∧ |B_D ∩ D| ≤ τ |D|}` (no spectral readings). -/
def partNoReadRegion {p l : ℕ} (τ : ℝ) (P : PartDraw .d2 L p l) (Z : Region .d2 L)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) : Region .d2 L :=
  (Finset.univ : Finset (CellIndex .d2 p)).biUnion fun J =>
    let D := partCell P J
    if D ⊆ Z ∧ (((ω J).2 ∩ D).card : ℝ) ≤ τ * (D.card : ℝ) then D else ∅

/-- Single-size no-reading expectation over the **literal `[J] §8.1` random cell partition**
`P : PartDraw .d2 L p l` (uniformly distributed) and Haar spin-label measure
`allMeasure (Sites .d2 L) (CellIndex .d2 p)` (no `readWave`, pure `waveToComplex f`). -/
def partSingleMean2D (p l : ℕ) [NeZero p] (f : Wave .d2 L)
    (F : PartDraw .d2 L p l → (CellIndex .d2 p → Label (Sites .d2 L)) → ℝ) : ℝ :=
  (uniformLaw (PartDraw .d2 L p l)).mean fun P =>
    ∫ ω, partSpinLabelWeight P (waveToComplex f) ω * F P ω
      ∂(allMeasure (Sites .d2 L) (CellIndex .d2 p))

/-- Outcome `σ = (P_2, ω)` of the 50/50 two-size no-reading experiment (K:759–767):
either a small-cell `[J] §8.1` partition `(P : PartDraw .d2 L p l, ω)` or a large-cell
`[J] §8.1` partition `(P₁ : PartDraw .d2 L p₁ l₁, ω₁)`. -/
inductive TwoSizeOutcome (L p p₁ l l₁ : ℕ)
  | small (P : PartDraw .d2 L p l) (ω : CellIndex .d2 p → Label (Sites .d2 L))
  | large (P₁ : PartDraw .d2 L p₁ l₁) (ω₁ : CellIndex .d2 p₁ → Label (Sites .d2 L))

/-- Observable of the 2D two-size no-reading spin-label experiment. -/
abbrev NoReadObservable2D (L p p₁ l l₁ : ℕ) := TwoSizeOutcome L p p₁ l l₁ → ℝ

/-- Spin-label weight of a two-size outcome `o`. -/
def outcomeWeight {p p₁ l l₁ : ℕ} [NeZero p] [NeZero p₁]
    (φ : TJConf (Sites .d2 L) → ℂ) : TwoSizeOutcome L p p₁ l l₁ → ℝ
  | .small P ω => partSpinLabelWeight P φ ω
  | .large P₁ ω₁ => partSpinLabelWeight P₁ φ ω₁

/-- Raw one-body pair `(Γ_σ, P_σ)` of a two-size outcome `o`. -/
def outcomeRawPair {p p₁ l l₁ : ℕ} [NeZero p] [NeZero p₁]
    (φ : TJConf (Sites .d2 L) → ℂ) : TwoSizeOutcome L p p₁ l l₁ → Pair .d2 L
  | .small P ω => partRawPair P φ ω
  | .large P₁ ω₁ => partRawPair P₁ φ ω₁

/-- No-reading region `Ω_σ` of a two-size outcome `o`. -/
def outcomeRegion {p p₁ l l₁ : ℕ} (τ : ℝ) (Z : Region .d2 L) :
    TwoSizeOutcome L p p₁ l l₁ → Region .d2 L
  | .small P ω => partNoReadRegion τ P Z ω
  | .large P₁ ω₁ => partNoReadRegion τ P₁ Z ω₁

/-- Truncated one-body pair `(1_{Ω_σ} Γ_σ 1_{Ω_σ}, 1_{Ω_σ} P_σ)` of a two-size outcome `o`. -/
def outcomeTruncPair {p p₁ l l₁ : ℕ} [NeZero p] [NeZero p₁]
    (τ : ℝ) (Z : Region .d2 L) (φ : TJConf (Sites .d2 L) → ℂ) :
    TwoSizeOutcome L p p₁ l l₁ → Pair .d2 L
  | .small P ω => partTruncPair P (partNoReadRegion τ P Z ω) φ ω
  | .large P₁ ω₁ => partTruncPair P₁ (partNoReadRegion τ P₁ Z ω₁) φ ω₁

/-- **50/50 two-size no-reading mixture expectation `𝔼_* = ½ 𝔼_small + ½ 𝔼_large`**
on the literal `[J] §8.1` random partitions (`PartDraw .d2 L p l` and `PartDraw .d2 L p₁ l₁`)
of the paper, Section 7.1 (K:759–767). -/
def noReadLabelMean2D (p p₁ l l₁ : ℕ) [NeZero p] [NeZero p₁] (f : Wave .d2 L)
    (F : NoReadObservable2D L p p₁ l l₁) : ℝ :=
  (1 / 2 : ℝ) * partSingleMean2D p l f (fun P ω => F (.small P ω)) +
    (1 / 2 : ℝ) * partSingleMean2D p₁ l₁ f (fun P₁ ω₁ => F (.large P₁ ω₁))

/-- Finite Carathéodory sample for the 50/50 two-size no-reading `PartDraw` experiment
(no readings `s`, no `readWave`, truncation strictly via `partNoReadRegion`). -/
structure NoReadSample2D (p p₁ l l₁ : ℕ) [NeZero p] [NeZero p₁]
    (Z : Region .d2 L) (f : Wave .d2 L) where
  n : ℕ
  ν : Law (Fin n)
  outcome : Fin n → TwoSizeOutcome L p p₁ l l₁
  positive : ∀ i, 0 < outcomeWeight (waveToComplex f) (outcome i)

namespace NoReadSample2D

variable {p p₁ l l₁ : ℕ} [NeZero p] [NeZero p₁] {Z : Region .d2 L} {f : Wave .d2 L}
  (X : NoReadSample2D p p₁ l l₁ Z f)

/-- Untruncated one-body pair `(Γ_σ, P_σ)` at sample index `i`. -/
def raw (i : Fin X.n) : Pair .d2 L :=
  outcomeRawPair (waveToComplex f) (X.outcome i)

/-- No-reading truncated one-body pair `(Γ_σ|_{Ω_σ}, P_σ|_{Ω_σ})` at sample index `i`. -/
def cut (τ : ℝ) (i : Fin X.n) : Pair .d2 L :=
  outcomeTruncPair τ Z (waveToComplex f) (X.outcome i)

/-- Empirical average of a two-size no-reading observable under `X.ν`. -/
def avg (F : NoReadObservable2D L p p₁ l l₁) : ℝ :=
  X.ν.mean fun i => F (X.outcome i)

/-- Exactness of the finite sample `X` on observable `F` relative to the 50/50 `PartDraw` mean `𝔼_*`. -/
def Exact (F : NoReadObservable2D L p p₁ l l₁) : Prop :=
  X.avg F = noReadLabelMean2D p p₁ l l₁ f F

end NoReadSample2D

/-- Seven no-reading cube observables on the 50/50 two-size `PartDraw` experiment (six standard
occupancy/loss/bad-charge/empty-volume tests plus the capped bad-cell charge test). -/
def noReadCubeObs2D {R w : ℝ} {q : ℕ} (p p₁ l l₁ : ℕ) [NeZero p] [NeZero p₁]
    (D : Grid .d2 L q) (K : Cells .d2 L R w) (τ η : ℝ) (Z : Region .d2 L)
    (f : Wave .d2 L) (a : Sites .d2 L) :
    Fin 7 → NoReadObservable2D L p p₁ l l₁ :=
  ![fun o =>
      Absorb.cubeOcc (outcomeRawPair (waveToComplex f) o) D R a,
    fun o =>
      let Ω := outcomeRegion τ Z o
      (outcomeRawPair (waveToComplex f) o).localTrace (Outside.lossRegion .d2 L q R w a \ Ω),
    fun o =>
      let Ω := outcomeRegion τ Z o
      Outside.untruncBadCharge K (2 * η) Ω
        (outcomeRawPair (waveToComplex f) o) (enlarged .d2 L q a),
    fun o =>
      K.badCharge η (outcomeTruncPair τ Z (waveToComplex f) o) (enlarged .d2 L q a),
    fun o =>
      let Ω := outcomeRegion τ Z o
      Outside.untruncEmptyVolume K (2 * η) Ω
        (outcomeRawPair (waveToComplex f) o) (enlarged .d2 L q a),
    fun o =>
      K.emptyVolume η (outcomeTruncPair τ Z (waveToComplex f) o) (enlarged .d2 L q a),
    fun o =>
      min (K.badCharge η (outcomeTruncPair τ Z (waveToComplex f) o) (enlarged .d2 L q a))
        (((q : ℝ) / R) ^ 2)]

/-- Exactness of `X : NoReadSample2D p p₁ l l₁ Z f` on all seven cube observables across all cubes. -/
def NoReadSample2D.Cubes {R w : ℝ} {q p p₁ l l₁ : ℕ} [NeZero p] [NeZero p₁]
    {Z : Region .d2 L} {f : Wave .d2 L} (X : NoReadSample2D p p₁ l l₁ Z f)
    (D : Grid .d2 L q) (K : Cells .d2 L R w) (τ η : ℝ) : Prop :=
  ∀ a j, X.Exact (noReadCubeObs2D p p₁ l l₁ D K τ η Z f a j)

/-- 2D exterior reduction cost `(1 - δ) T_E(ψ Γ ψ, P) + (δ / 4) q_E(ψ Γ ψ)` for a one-body
pair `pair`, hot-core cutoff region `U`, and interior region `I` (2D analogue of
`WeakExchange.Exterior.cost`). -/
def reductionCost2D (W : Window) (q : ℕ) (R μ δ : ℝ) (pair : Pair .d2 L)
    (U I : Region .d2 L) : ℝ :=
  let t := Absorb.scalePair pair (Absorb.psiHot q U) (Absorb.psiHot_mem_Icc q U)
  (1 - δ) * t.excess W R μ Iᶜ + (δ / 4) * t.q W R Iᶜ

/-- Observable of `reductionCost2D` on the truncated no-reading pair of a `TwoSizeOutcome`. -/
def reductionCostObs2D {p p₁ l l₁ : ℕ} [NeZero p] [NeZero p₁]
    (W : Window) (q : ℕ) (R μ δ τ : ℝ) (Z : Region .d2 L) (f : Wave .d2 L)
    (Y : Region .d2 L × Region .d2 L) : NoReadObservable2D L p p₁ l l₁ :=
  fun o => reductionCost2D W q R μ δ (outcomeTruncPair τ Z (waveToComplex f) o) Y.1 Y.2

/-- **Exactness of `X` on ALL reduction costs `(U, I)`** (2D analogue of 3D
`WeakExchange.Exterior.ExactCosts`, closing the `B1/B2` sample-exactness gap). -/
def NoReadSample2D.ExactCosts {p p₁ l l₁ : ℕ} [NeZero p] [NeZero p₁]
    {Z : Region .d2 L} {f : Wave .d2 L} (X : NoReadSample2D p p₁ l l₁ Z f)
    (W : Window) (q : ℕ) (R μ δ τ : ℝ) : Prop :=
  ∀ Y : Region .d2 L × Region .d2 L, X.Exact (reductionCostObs2D W q R μ δ τ Z f Y)

/-- General-cutoff reduction cost observable for `Prop_7_2_General`. -/
def generalReductionCostObs2D {p p₁ l l₁ : ℕ} [NeZero p] [NeZero p₁]
    (W : Window) (R μ δ τ : ℝ) (Z : Region .d2 L) (f : Wave .d2 L)
    (ψ : Sites .d2 L → ℝ) (hψ : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) (I : Region .d2 L) :
    NoReadObservable2D L p p₁ l l₁ :=
  fun o =>
    let t := Absorb.scalePair (outcomeTruncPair τ Z (waveToComplex f) o) ψ hψ
    (1 - δ) * t.excess W R μ Iᶜ + (δ / 4) * t.q W R Iᶜ

/-- Small-cell no-reading bad-cell charge `β(Q)` on the `[J] §8.1` partition `PartDraw .d2 L p l`
(the paper, §6 & §7.1, K:682, 764–766). -/
def betaNoRead2D {R w : ℝ} (p l q : ℕ) [NeZero p] (K : Cells .d2 L R w) (τ η : ℝ)
    (Z : Region .d2 L) (f : Wave .d2 L) (Q : Sites .d2 L) : ℝ :=
  partSingleMean2D p l f fun P ω =>
    Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Z ω)
      (partRawPair P (waveToComplex f) ω) (enlarged .d2 L q Q)

/-- Small-cell no-reading empty-cell volume `V_∅(Q)` on the `[J] §8.1` partition `PartDraw .d2 L p l`
(the paper, §6, K:682). -/
def vEmptyNoRead2D {R w : ℝ} (p l q : ℕ) [NeZero p] (K : Cells .d2 L R w) (τ η : ℝ)
    (Z : Region .d2 L) (f : Wave .d2 L) (Q : Sites .d2 L) : ℝ :=
  partSingleMean2D p l f fun P ω =>
    Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Z ω)
      (partRawPair P (waveToComplex f) ω) (enlarged .d2 L q Q)

lemma betaNoRead2D_nonneg {R w : ℝ} (p l q : ℕ) [NeZero p] (K : Cells .d2 L R w) (τ η : ℝ)
    (Z : Region .d2 L) (f : Wave .d2 L) (Q : Sites .d2 L) :
    0 ≤ betaNoRead2D p l q K τ η Z f Q := by
  unfold betaNoRead2D partSingleMean2D Law.mean
  refine Finset.sum_nonneg fun P _ =>
    mul_nonneg ((uniformLaw (PartDraw .d2 L p l)).nonnegative P) ?_
  refine integral_nonneg fun ω => mul_nonneg (partSpinLabelWeight_nonneg P (waveToComplex f) ω) ?_
  unfold Outside.untruncBadCharge
  refine Finset.sum_nonneg fun a _ => ?_
  split_ifs
  · have htr : 0 ≤ (partRawPair P (waveToComplex f) ω).localTrace (K.large a) :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
        (Complex.nonneg_iff.mp ((partRawPair P (waveToComplex f) ω).positive.diag_nonneg (i := (x, i)))).1
    linarith
  · exact le_rfl

lemma vEmptyNoRead2D_nonneg {R w : ℝ} (hR : 0 < R) (p l q : ℕ) [NeZero p] (K : Cells .d2 L R w)
    (τ η : ℝ) (Z : Region .d2 L) (f : Wave .d2 L) (Q : Sites .d2 L) :
    0 ≤ vEmptyNoRead2D p l q K τ η Z f Q := by
  unfold vEmptyNoRead2D partSingleMean2D Law.mean
  refine Finset.sum_nonneg fun P _ =>
    mul_nonneg ((uniformLaw (PartDraw .d2 L p l)).nonnegative P) ?_
  refine integral_nonneg fun ω => mul_nonneg (partSpinLabelWeight_nonneg P (waveToComplex f) ω) ?_
  unfold Outside.untruncEmptyVolume
  refine Finset.sum_nonneg fun a _ => ?_
  split_ifs
  · unfold vol; positivity
  · exact le_rfl

end PartDrawSpinLabels2D

/-! ### Part 3: `2/q`-Lipschitz `chiHatQ`, physical `D_Q`, and signed fermionic `translateWave` (`B3`) -/

section PhysicalExcessAndTranslations

variable {L : ℕ} [NeZero L]

/-- Two-slope angle profile `θ(u) ∈ [0, π/2]` on `u ∈ [0, 1]`:
`θ(u) = 2 u` on `[0, 1/4]` (where `sin θ ≤ 1/2`, so `|(cos θ)'| ≤ 1 ≤ 3/2`) and linear from
`1/2` to `π/2` on `[1/4, 1]` (slope `(2π - 2)/3 < 3/2`), giving `|(cos θ)'| ≤ 3/2` and
`|(sin θ)'| ≤ 2` everywhere on `[0, 1]`. -/
def chiHatProfile (u : ℝ) : ℝ :=
  if u ≤ 1 / 4 then 2 * u
  else 1 / 2 + (4 / 3) * (Real.pi / 2 - 1 / 2) * (u - 1 / 4)

lemma chiHatProfile_mem_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    chiHatProfile u ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  unfold chiHatProfile
  split_ifs with h
  · constructor <;> linarith
  · constructor <;> nlinarith

lemma abs_chiHatProfile_sub_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |chiHatProfile a - chiHatProfile b| ≤ 2 * |a - b| := by
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 3.15 := Real.pi_lt_d2
  have hslope_pos : 0 ≤ (4 / 3 : ℝ) * (Real.pi / 2 - 1 / 2) := by linarith
  have hslope_le : (4 / 3 : ℝ) * (Real.pi / 2 - 1 / 2) ≤ 2 := by linarith
  have hmono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
      0 ≤ chiHatProfile y - chiHatProfile x ∧ chiHatProfile y - chiHatProfile x ≤ 2 * (y - x) := by
    intro x y hx hxy hy
    unfold chiHatProfile
    by_cases hx4 : x ≤ 1 / 4 <;> by_cases hy4 : y ≤ 1 / 4
    · rw [ite_eq_left hx4, ite_eq_left hy4]; constructor <;> linarith
    · rw [ite_eq_left hx4, ite_eq_right hy4]; constructor <;> nlinarith
    · exfalso; linarith
    · rw [ite_eq_right hx4, ite_eq_right hy4]; constructor <;> nlinarith
  rcases le_total a b with hab | hba
  · obtain ⟨h0, h2⟩ := hmono a b ha0 hab hb1
    rw [abs_sub_comm, abs_of_nonneg h0, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact h2
  · obtain ⟨h0, h2⟩ := hmono b a hb0 hba ha1
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hba)]
    exact h2

lemma abs_cos_chiHatProfile_sub_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |Real.cos (chiHatProfile a) - Real.cos (chiHatProfile b)| ≤ (3 / 2 : ℝ) * |a - b| := by
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 3.15 := Real.pi_lt_d2
  have hleft : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 / 4 →
      |Real.cos (chiHatProfile x) - Real.cos (chiHatProfile y)| ≤ (3 / 2 : ℝ) * (y - x) := by
    intro x y hx hxy hy
    have h1 : chiHatProfile x = 2 * x := ite_eq_left (hxy.trans hy)
    have h2 : chiHatProfile y = 2 * y := ite_eq_left hy
    rw [h1, h2, Real.cos_sub_cos]
    have htrig : (-2 * Real.sin ((2 * x + 2 * y) / 2) * Real.sin ((2 * x - 2 * y) / 2)) =
        2 * Real.sin (x + y) * Real.sin (y - x) := by
      have : (2 * x + 2 * y) / 2 = x + y := by ring
      have : (2 * x - 2 * y) / 2 = -(y - x) := by ring
      rw [‹(2 * x + 2 * y) / 2 = x + y›, ‹(2 * x - 2 * y) / 2 = -(y - x)›, Real.sin_neg]
      ring
    rw [htrig, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hs1 : |Real.sin (x + y)| ≤ x + y := by
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
      exact Real.sin_le (by linarith)
    have hs2 : |Real.sin (y - x)| ≤ y - x := by
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
      exact Real.sin_le (by linarith)
    have hxy_half : x + y ≤ 1 / 2 := by linarith
    calc 2 * |Real.sin (x + y)| * |Real.sin (y - x)|
        ≤ 2 * (1 / 2) * (y - x) := by
          have : 2 * |Real.sin (x + y)| ≤ 2 * (1 / 2) := by linarith
          exact mul_le_mul this hs2 (abs_nonneg _) (by positivity)
      _ ≤ (3 / 2 : ℝ) * (y - x) := by linarith
  have hright : ∀ x y : ℝ, 1 / 4 ≤ x → x ≤ y → y ≤ 1 →
      |Real.cos (chiHatProfile x) - Real.cos (chiHatProfile y)| ≤ (3 / 2 : ℝ) * (y - x) := by
    intro x y hx hxy hy
    have hcos : |Real.cos (chiHatProfile x) - Real.cos (chiHatProfile y)| ≤
        |chiHatProfile x - chiHatProfile y| := Real.abs_cos_sub_cos_le _ _
    have hdiff : chiHatProfile y - chiHatProfile x =
        (4 / 3 : ℝ) * (Real.pi / 2 - 1 / 2) * (y - x) := by
      unfold chiHatProfile
      by_cases hx4 : x ≤ 1 / 4
      · have hxeq : x = 1 / 4 := le_antisymm hx4 hx
        subst hxeq
        by_cases hy4 : y ≤ 1 / 4
        · have hyeq : y = 1 / 4 := le_antisymm hy4 hxy
          subst hyeq; simp
        · rw [ite_eq_left le_rfl, ite_eq_right hy4]; ring
      · rw [ite_eq_right hx4, ite_eq_right (by linarith : ¬ y ≤ 1 / 4)]; ring
    rw [abs_sub_comm (chiHatProfile x) (chiHatProfile y), hdiff] at hcos
    have hnn : 0 ≤ (4 / 3 : ℝ) * (Real.pi / 2 - 1 / 2) * (y - x) := by nlinarith
    rw [abs_of_nonneg hnn] at hcos
    exact hcos.trans (by nlinarith)
  have hpair : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
      |Real.cos (chiHatProfile x) - Real.cos (chiHatProfile y)| ≤ (3 / 2 : ℝ) * (y - x) := by
    intro x y hx hxy hy
    by_cases hy4 : y ≤ 1 / 4
    · exact hleft x y hx hxy hy4
    · by_cases hx4 : x ≤ 1 / 4
      · calc |Real.cos (chiHatProfile x) - Real.cos (chiHatProfile y)|
            ≤ |Real.cos (chiHatProfile x) - Real.cos (chiHatProfile (1 / 4))| +
              |Real.cos (chiHatProfile (1 / 4)) - Real.cos (chiHatProfile y)| :=
                abs_sub_le _ _ _
          _ ≤ (3 / 2 : ℝ) * (1 / 4 - x) + (3 / 2 : ℝ) * (y - 1 / 4) :=
                add_le_add (hleft x (1 / 4) hx hx4 le_rfl)
                  (hright (1 / 4) y le_rfl (by linarith) hy)
          _ = (3 / 2 : ℝ) * (y - x) := by ring
      · exact hright x y (by linarith) hxy hy
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hpair a b ha0 hab hb1
  · rw [abs_sub_comm (Real.cos _) (Real.cos _), abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hpair b a hb0 hba ha1

/-- Normalized ramp coordinate `u_Q(x) = min(1, 4 · dist(Q⁺, x) / (3 q)) ∈ [0, 1]` on the annulus
of width `(3/4) q` outside `Q⁺ = enlarged .d2 L q Q` (leaving a `(1/4) q` buffer to `(5Q)ᶜ`). -/
def chiHatParam (q : ℕ) (Q : Sites .d2 L) (x : Sites .d2 L) : ℝ :=
  min 1 ((4 * (Whitney.torusDist (enlarged .d2 L q Q) x : ℝ)) / (3 * (q : ℝ)))

lemma chiHatParam_mem_Icc (q : ℕ) (Q x : Sites .d2 L) :
    chiHatParam q Q x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold chiHatParam
  exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

/-- Angle profile `θ_Q(x) ∈ [0, π/2]` for the physical cutoff `χ̂_Q = cos θ_Q` (K:627). -/
def chiHatAngle (q : ℕ) (Q : Sites .d2 L) (x : Sites .d2 L) : ℝ :=
  chiHatProfile (chiHatParam q Q x)

/-- **Physical cube cutoff `χ̂_Q = cos(θ_Q)` of the paper, §5.5 (K:627)**:
equals `1` on `Q⁺ = enlarged .d2 L q Q`, equals `0` at distance `≥ (3/4) q` from `Q⁺`
(hence within `(1/4) q` of `(5Q)ᶜ`), takes values in `[0, 1]`, is **`≤ 2 / q`-Lipschitz**
(`chiHatQ_lipschitz`), and `(1 - χ̂_Q²)^{1/2} = sin(θ_Q)` is `≤ 3 / q`-Lipschitz
(`chiHatQ_compl_lipschitz`). -/
def chiHatQ (q : ℕ) (Q : Sites .d2 L) (x : Sites .d2 L) : ℝ :=
  Real.cos (chiHatAngle q Q x)

/-- Complementary cutoff `(1 - χ̂_Q²)^{1/2} = sin(θ_Q)`. -/
def chiHatQCompl (q : ℕ) (Q : Sites .d2 L) (x : Sites .d2 L) : ℝ :=
  Real.sin (chiHatAngle q Q x)

lemma chiHatQ_mem_Icc (q : ℕ) (Q x : Sites .d2 L) :
    chiHatQ q Q x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := chiHatProfile_mem_Icc (chiHatParam_mem_Icc q Q x).1 (chiHatParam_mem_Icc q Q x).2
  unfold chiHatQ chiHatAngle
  exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩, Real.cos_le_one _⟩

lemma chiHatQ_sq_add_compl_sq (q : ℕ) (Q x : Sites .d2 L) :
    chiHatQ q Q x ^ 2 + chiHatQCompl q Q x ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq _

lemma chiHatQ_eq_one_of_mem {q : ℕ} {Q x : Sites .d2 L} (hx : x ∈ enlarged .d2 L q Q) :
    chiHatQ q Q x = 1 := by
  have hd : Whitney.torusDist (enlarged .d2 L q Q) x = 0 :=
    Whitney.torusDist_eq_zero_of_mem hx
  simp [chiHatQ, chiHatAngle, chiHatParam, chiHatProfile, hd]

lemma chiHatQ_eq_zero_of_far {q : ℕ} (hq : 0 < q) {Q x : Sites .d2 L}
    (hfar : (3 * (q : ℝ)) / 4 ≤ (Whitney.torusDist (enlarged .d2 L q Q) x : ℝ)) :
    chiHatQ q Q x = 0 := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have h1 : 1 ≤ (4 * (Whitney.torusDist (enlarged .d2 L q Q) x : ℝ)) / (3 * (q : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hp : chiHatParam q Q x = 1 := min_eq_left h1
  unfold chiHatQ chiHatAngle
  rw [hp]
  unfold chiHatProfile
  rw [ite_eq_right (by norm_num)]
  have : 1 / 2 + 4 / 3 * (Real.pi / 2 - 1 / 2) * (1 - 1 / 4) = Real.pi / 2 := by ring
  rw [this, Real.cos_pi_div_two]

lemma abs_chiHatParam_sub_le {q : ℕ} (hq : 0 < q) (Q : Sites .d2 L)
    {x y : Sites .d2 L} (hadj : (torusGraph 2 L).Adj x y) :
    |chiHatParam q Q x - chiHatParam q Q y| ≤ 4 / (3 * (q : ℝ)) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hstep : |(Whitney.torusDist (enlarged .d2 L q Q) x : ℝ) -
      (Whitney.torusDist (enlarged .d2 L q Q) y : ℝ)| ≤ 1 := by
    have h1 := Whitney.abs_torusDist_sub_le (enlarged .d2 L q Q) x y
    rw [Whitney.torusMaxDist_of_adj hadj, Nat.cast_one] at h1
    exact h1
  unfold chiHatParam
  calc |min 1 ((4 * (Whitney.torusDist (enlarged .d2 L q Q) x : ℝ)) / (3 * (q : ℝ))) -
        min 1 ((4 * (Whitney.torusDist (enlarged .d2 L q Q) y : ℝ)) / (3 * (q : ℝ)))|
      ≤ |(4 * (Whitney.torusDist (enlarged .d2 L q Q) x : ℝ)) / (3 * (q : ℝ)) -
          (4 * (Whitney.torusDist (enlarged .d2 L q Q) y : ℝ)) / (3 * (q : ℝ))| :=
        abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp)
    _ = (4 / (3 * (q : ℝ))) * |(Whitney.torusDist (enlarged .d2 L q Q) x : ℝ) -
          (Whitney.torusDist (enlarged .d2 L q Q) y : ℝ)| := by
        rw [show (4 * (Whitney.torusDist (enlarged .d2 L q Q) x : ℝ)) / (3 * (q : ℝ)) -
            (4 * (Whitney.torusDist (enlarged .d2 L q Q) y : ℝ)) / (3 * (q : ℝ)) =
            (4 / (3 * (q : ℝ))) * ((Whitney.torusDist (enlarged .d2 L q Q) x : ℝ) -
              (Whitney.torusDist (enlarged .d2 L q Q) y : ℝ)) by ring,
          abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ 4 / (3 * (q : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ 4 / (3 * (q : ℝ)))
        simpa using this

/-- **Exact K:627 `2 / q`-Lipschitz bound** for `chiHatQ`. -/
theorem chiHatQ_lipschitz {q : ℕ} (hq : 0 < q) (Q : Sites .d2 L)
    {x y : Sites .d2 L} (hadj : (torusGraph 2 L).Adj x y) :
    |chiHatQ q Q x - chiHatQ q Q y| ≤ 2 / (q : ℝ) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  calc |chiHatQ q Q x - chiHatQ q Q y|
      ≤ (3 / 2 : ℝ) * |chiHatParam q Q x - chiHatParam q Q y| :=
        abs_cos_chiHatProfile_sub_le (chiHatParam_mem_Icc q Q x).1 (chiHatParam_mem_Icc q Q x).2
          (chiHatParam_mem_Icc q Q y).1 (chiHatParam_mem_Icc q Q y).2
    _ ≤ (3 / 2 : ℝ) * (4 / (3 * (q : ℝ))) :=
        mul_le_mul_of_nonneg_left (abs_chiHatParam_sub_le hq Q hadj) (by positivity)
    _ = 2 / (q : ℝ) := by field_simp [hq0.ne']; ring

/-- **Exact K:627 `3 / q`-Lipschitz bound** for `(1 - χ̂_Q²)^{1/2} = chiHatQCompl`. -/
theorem chiHatQ_compl_lipschitz {q : ℕ} (hq : 0 < q) (Q : Sites .d2 L)
    {x y : Sites .d2 L} (hadj : (torusGraph 2 L).Adj x y) :
    |chiHatQCompl q Q x - chiHatQCompl q Q y| ≤ 3 / (q : ℝ) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  calc |chiHatQCompl q Q x - chiHatQCompl q Q y|
      ≤ |chiHatAngle q Q x - chiHatAngle q Q y| := Real.abs_sin_sub_sin_le _ _
    _ ≤ 2 * |chiHatParam q Q x - chiHatParam q Q y| :=
        abs_chiHatProfile_sub_le (chiHatParam_mem_Icc q Q x).1 (chiHatParam_mem_Icc q Q x).2
          (chiHatParam_mem_Icc q Q y).1 (chiHatParam_mem_Icc q Q y).2
    _ ≤ 2 * (4 / (3 * (q : ℝ))) :=
        mul_le_mul_of_nonneg_left (abs_chiHatParam_sub_le hq Q hadj) (by positivity)
    _ ≤ 3 / (q : ℝ) := by
        rw [show (2 : ℝ) * (4 / (3 * (q : ℝ))) = 8 / (3 * (q : ℝ)) by ring,
          show (3 : ℝ) / (q : ℝ) = 9 / (3 * (q : ℝ)) by field_simp [hq0.ne']; ring]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- **Physical large-cell kinetic excess `D[χ f]` (the paper, §7.1, K:769–771)** on the
exact `[J] §8.1` large-cell partition law `PartDraw .d2 L p₁ l₁`. -/
def D_chi (p₁ l₁ : ℕ) [NeZero p₁] (W : Window) (R : ℝ)
    (χ : Sites .d2 L → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) (f : Wave .d2 L) : ℝ :=
  Absorb.weightedKinetic .d2 R χ f -
    partSingleMean2D p₁ l₁ f fun P₁ ω₁ =>
      (Absorb.scalePair (partRawPair P₁ (waveToComplex f) ω₁) χ hχ).qbar W R Finset.univ

/-- **Physical cube kinetic excess `D_Q(f) = D[χ̂_Q f]` (the paper, eq. `(5.4)`, K:638–640)**. -/
def D_Q_phys (p₁ l₁ q : ℕ) [NeZero p₁] (W : Window) (R : ℝ) (f : Wave .d2 L) (Q : Sites .d2 L) :
    ℝ :=
  D_chi p₁ l₁ W R (chiHatQ q Q) (chiHatQ_mem_Icc q Q) f

/-- Positive part `(D_Q)_+ = max 0 (D_Q_phys p₁ l₁ q W R f Q)`. -/
def D_pos_phys (p₁ l₁ q : ℕ) [NeZero p₁] (W : Window) (R : ℝ) (f : Wave .d2 L)
    (Q : Sites .d2 L) : ℝ :=
  max 0 (D_Q_phys p₁ l₁ q W R f Q)

lemma D_pos_phys_nonneg (p₁ l₁ q : ℕ) [NeZero p₁] (W : Window) (R : ℝ) (f : Wave .d2 L)
    (Q : Sites .d2 L) :
    0 ≤ D_pos_phys p₁ l₁ q W R f Q :=
  le_max_left 0 _

/-- Physical 2D cube charge `γ₂(Q) = β(Q) + (K_{5Q} - C₂ s₁²)_+ + (D_Q)_+`
(the paper, §6, K:680). -/
def gamma2D_phys {R w : ℝ} (p p₁ l l₁ q : ℕ) [NeZero p] [NeZero p₁] (W : Window)
    (K : Cells .d2 L R w) (τ η C₂ : ℝ) (Z : Region .d2 L) (f : Wave .d2 L) (Q : Sites .d2 L) :
    ℝ :=
  let s₁ := (q : ℝ) / R
  betaNoRead2D p l q K τ η Z f Q +
    max 0 (Absorb.cubeKinetic .d2 R q f Q - C₂ * s₁ ^ 2) +
    D_pos_phys p₁ l₁ q W R f Q

/-- Torus translation of a `t`-`J` configuration by `a ∈ (ℤ/Lℤ)²` (`holes (translateConf a η) = (holes η).image (· + a)`). -/
def translateConf (a : Sites .d2 L) (η : TJConf (Sites .d2 L)) : TJConf (Sites .d2 L) :=
  fun x => η (x - a)

/-- Shifted fermionic sign rule `s_a(x, y) = stdSign(x + a, y + a)` matching
`holes (translateConf a η) = (holes η).image (· + a)`. -/
def shiftSignRule (a : Sites .d2 L) : SignRule (Sites .d2 L) where
  sgn := fun x y => (stdSign (Sites .d2 L)).sgn (x + a) (y + a)
  anti := fun x y hxy => (stdSign (Sites .d2 L)).anti (x + a) (y + a) (by
    intro h; exact hxy (add_right_cancel h))
  sq_one := fun x y => (stdSign (Sites .d2 L)).sq_one (x + a) (y + a)

/-- Canonical `±1` multi-hole fermionic reordering sign gauge for torus translation by `a`
(`WeakExchange.JointState.pairGauge (stdSign _) (shiftSignRule a)`). -/
def translateGauge (a : Sites .d2 L) (X : Finset (Sites .d2 L)) : ℝ :=
  JointState.pairGauge (stdSign (Sites .d2 L)) (shiftSignRule a) X

lemma translateGauge_sq (a : Sites .d2 L) (X : Finset (Sites .d2 L)) :
    translateGauge a X * translateGauge a X = 1 :=
  JointState.pairGauge_sq (stdSign (Sites .d2 L)) (shiftSignRule a) X

/-- **Signed fermionic torus translation `(T_a Φ)(η) = pairGauge(a, holes η) · Φ(translateConf a η)`**
in the fixed `stdSign` convention (closing `B3b` with exact hopping/kinetic covariance). -/
def translateWave (a : Sites .d2 L) (Φ : Wave .d2 L) : Wave .d2 L :=
  fun η => translateGauge a (holes η) * Φ (translateConf a η)

lemma holes_translateConf (a : Sites .d2 L) (η : TJConf (Sites .d2 L)) :
    holes (translateConf a η) = (holes η).image (· + a) := by
  ext z
  simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hz
    have hz' : η (z - a) = none := hz
    exact ⟨z - a, hz', sub_add_cancel z a⟩
  · rintro ⟨w, hw, rfl⟩
    change η (w + a - a) = none
    rw [add_sub_cancel_right]
    exact hw

omit [NeZero L] in
lemma translateConf_swapAt (a x y : Sites .d2 L) (η : TJConf (Sites .d2 L)) :
    translateConf a (swapAt x y η) = swapAt (x + a) (y + a) (translateConf a η) := by
  funext z
  by_cases hzx : z = x + a
  · subst hzx
    simp [translateConf, Crossover.swapAt_fst]
  · by_cases hzy : z = y + a
    · subst hzy
      simp [translateConf, Crossover.swapAt_snd]
    · have h1 : z - a ≠ x := fun h => hzx (eq_add_of_sub_eq h)
      have h2 : z - a ≠ y := fun h => hzy (eq_add_of_sub_eq h)
      change swapAt x y η (z - a) = swapAt (x + a) (y + a) (translateConf a η) z
      rw [Crossover.swapAt_of_ne h1 h2, Crossover.swapAt_of_ne hzx hzy]
      rfl

lemma holeSign_translateConf (a x y : Sites .d2 L) (η : TJConf (Sites .d2 L)) :
    holeSign (stdSign (Sites .d2 L)) (x + a) (y + a) (translateConf a η) =
      holeSign (shiftSignRule a) x y η := by
  unfold holeSign
  have herase : (holes (translateConf a η)).erase (x + a) =
      ((holes η).erase x).image (· + a) := by
    rw [holes_translateConf]
    ext z
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hne, w, hw, rfl⟩
      exact ⟨w, ⟨fun h => hne (congrArg (· + a) h), hw⟩, rfl⟩
    · rintro ⟨w, ⟨hne, hw⟩, rfl⟩
      exact ⟨fun h => hne (add_right_cancel h), w, hw, rfl⟩
  rw [herase, Finset.prod_image (fun u _ v _ h => add_right_cancel h)]
  rfl

lemma nsq_translateWave (a : Sites .d2 L) (Φ : Wave .d2 L) :
    nsq (translateWave a Φ) = nsq Φ := by
  unfold nsq translateWave
  have hterm : ∀ η : TJConf (Sites .d2 L),
      ‖translateGauge a (holes η) * Φ (translateConf a η)‖ ^ 2 = ‖Φ (translateConf a η)‖ ^ 2 := by
    intro η
    rw [norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h1 : translateGauge a (holes η) ^ 2 = 1 := by
      rw [sq]; exact translateGauge_sq a (holes η)
    rw [h1, one_mul]
  simp_rw [hterm]
  let e : TJConf (Sites .d2 L) ≃ TJConf (Sites .d2 L) :=
    { toFun := translateConf a
      invFun := translateConf (-a)
      left_inv := fun η => funext fun x => by simp [translateConf]
      right_inv := fun η => funext fun x => by simp [translateConf] }
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- Exact hopping-cost covariance under signed fermionic torus translation `translateWave`. -/
lemma ordCost_translateWave (a x y : Sites .d2 L) (Φ : Wave .d2 L) :
    ordCost (stdSign (Sites .d2 L)) x y (translateWave a Φ) =
      ordCost (stdSign (Sites .d2 L)) (x + a) (y + a) Φ := by
  let e : TJConf (Sites .d2 L) ≃ TJConf (Sites .d2 L) :=
    { toFun := translateConf a
      invFun := translateConf (-a)
      left_inv := fun η => funext fun z => by simp [translateConf]
      right_inv := fun η => funext fun z => by simp [translateConf] }
  unfold ordCost
  refine Fintype.sum_equiv e _ _ fun η => ?_
  have he : e η = translateConf a η := rfl
  rw [he]
  have hx_iff : η x = none ↔ translateConf a η (x + a) = none := by simp [translateConf]
  have hy_iff : η y = none ↔ translateConf a η (y + a) = none := by simp [translateConf]
  by_cases hx : η x = none
  · rw [ite_eq_left hx, ite_eq_left (hx_iff.mp hx)]
    by_cases hy : η y = none
    · rw [ite_eq_left hy, ite_eq_left (hy_iff.mp hy)]
      unfold translateWave
      rw [norm_mul, mul_pow, Real.norm_eq_abs, sq_abs,
        show translateGauge a (holes η) ^ 2 = 1 by rw [sq]; exact translateGauge_sq a _, one_mul]
    · rw [ite_eq_right hy, ite_eq_right (mt hy_iff.mpr hy)]
      congr 1
      let g₁ := translateGauge a (holes (swapAt x y η))
      let g₀ := translateGauge a (holes η)
      have hg₁ : g₁ * g₁ = 1 := translateGauge_sq a _
      have hsign : holeSign (shiftSignRule a) x y η =
          g₁ * g₀ * holeSign (stdSign (Sites .d2 L)) x y η :=
        JointState.pairGauge_holeSign (stdSign (Sites .d2 L)) (shiftSignRule a) hx hy
      have hfac : translateWave a Φ (swapAt x y η) -
            holeSign (stdSign (Sites .d2 L)) x y η • translateWave a Φ η =
          g₁ * (Φ (swapAt (x + a) (y + a) (translateConf a η)) -
            holeSign (stdSign (Sites .d2 L)) (x + a) (y + a) (translateConf a η) •
              Φ (translateConf a η)) := by
        unfold translateWave
        rw [translateConf_swapAt, holeSign_translateConf, hsign]
        change g₁ * Φ (swapAt (x + a) (y + a) (translateConf a η)) -
            holeSign (stdSign (Sites .d2 L)) x y η * (g₀ * Φ (translateConf a η)) =
          g₁ * (Φ (swapAt (x + a) (y + a) (translateConf a η)) -
            (g₁ * g₀ * holeSign (stdSign (Sites .d2 L)) x y η) * Φ (translateConf a η))
        linear_combination
          (g₀ * holeSign (stdSign (Sites .d2 L)) x y η * Φ (translateConf a η)) * hg₁
      rw [hfac, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs,
        show g₁ ^ 2 = 1 by rw [sq]; exact hg₁, one_mul]
  · rw [ite_eq_right hx, ite_eq_right (mt hx_iff.mpr hx)]

/-- Exact site-occupation covariance under signed fermionic torus translation `translateWave`. -/
lemma siteOccupation_translateWave (a x : Sites .d2 L) (Φ : Wave .d2 L) :
    Absorb.siteOccupation x (translateWave a Φ) = Absorb.siteOccupation (x + a) Φ := by
  let e : TJConf (Sites .d2 L) ≃ TJConf (Sites .d2 L) :=
    { toFun := translateConf a
      invFun := translateConf (-a)
      left_inv := fun η => funext fun z => by simp [translateConf]
      right_inv := fun η => funext fun z => by simp [translateConf] }
  unfold Absorb.siteOccupation
  refine Fintype.sum_equiv e _ _ fun η => ?_
  have he : e η = translateConf a η := rfl
  rw [he]
  have hx_iff : η x = none ↔ translateConf a η (x + a) = none := by simp [translateConf]
  by_cases hx : η x = none
  · rw [ite_eq_left hx, ite_eq_left (hx_iff.mp hx)]
    unfold translateWave
    rw [norm_mul, mul_pow, Real.norm_eq_abs, sq_abs,
      show translateGauge a (holes η) ^ 2 = 1 by rw [sq]; exact translateGauge_sq a _, one_mul]
  · rw [ite_eq_right hx, ite_eq_right (mt hx_iff.mpr hx)]

/-- Exact local kinetic-energy covariance under signed fermionic torus translation `translateWave`. -/
lemma kinetic_translateWave (a : Sites .d2 L) (Y : Region .d2 L) (Φ : Wave .d2 L) :
    kinetic .d2 Y (translateWave a Φ) = kinetic .d2 (Y.image (· + a)) Φ := by
  unfold kinetic
  have hadj_iff : ∀ x y : Sites .d2 L,
      (torusGraph 2 L).Adj (x + a) (y + a) ↔ (torusGraph 2 L).Adj x y := fun x y => by
    simp only [torusGraph]
    constructor
    · rintro ⟨hne, j, hj | hj⟩
      · refine ⟨fun h => hne (congrArg (· + a) h), j, Or.inl ?_⟩
        funext k
        have hk : y k + a k = x k + a k + (Pi.single j (1 : ZMod L) : Fin 2 → ZMod L) k :=
          congrFun hj k
        change y k = x k + (Pi.single j (1 : ZMod L) : Fin 2 → ZMod L) k
        linear_combination hk
      · refine ⟨fun h => hne (congrArg (· + a) h), j, Or.inr ?_⟩
        funext k
        have hk : x k + a k = y k + a k + (Pi.single j (1 : ZMod L) : Fin 2 → ZMod L) k :=
          congrFun hj k
        change x k = y k + (Pi.single j (1 : ZMod L) : Fin 2 → ZMod L) k
        linear_combination hk
    · rintro ⟨hne, j, hj | hj⟩
      · refine ⟨fun h => hne (by funext k; exact add_right_cancel (congrFun h k)), j, Or.inl ?_⟩
        funext k
        have hk : y k = x k + (Pi.single j (1 : ZMod L) : Fin 2 → ZMod L) k := congrFun hj k
        change y k + a k = x k + a k + (Pi.single j (1 : ZMod L) : Fin 2 → ZMod L) k
        linear_combination hk
      · refine ⟨fun h => hne (by funext k; exact add_right_cancel (congrFun h k)), j, Or.inr ?_⟩
        funext k
        have hk : x k = y k + (Pi.single j (1 : ZMod L) : Fin 2 → ZMod L) k := congrFun hj k
        change x k + a k = y k + a k + (Pi.single j (1 : ZMod L) : Fin 2 → ZMod L) k
        linear_combination hk
  have hmap : bonds .d2 L (Y.image (· + a)) =
      (bonds .d2 L Y).image (fun e => (e.1 + a, e.2 + a)) := by
    ext ⟨u, v⟩
    simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, hadj⟩
      exact ⟨(x, y), ⟨⟨hx, hy⟩, (hadj_iff x y).mp hadj⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hadj⟩, hEq⟩
      cases hEq
      exact ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, (hadj_iff x y).mpr hadj⟩
  rw [hmap, Finset.sum_image]
  · refine Finset.sum_congr rfl fun e _ => ordCost_translateWave a e.1 e.2 Φ
  · intro e₁ _ e₂ _ h
    exact Prod.ext (add_right_cancel (congrArg Prod.fst h))
      (add_right_cancel (congrArg Prod.snd h))

/-- Translation-averaged single-cube empty-cell volume fraction
`ν_∅(Φ) = 𝔼_a [V_∅(Q_0; T_a Φ) / s₁²]` on `Q_0 = cube q 0` (exact area `s₁²`,
the paper, §6, K:682–695, using signed fermionic `translateWave`). -/
def nuEmpty2D {R w : ℝ} (p l q : ℕ) [NeZero p] (K : Cells .d2 L R w) (τ η : ℝ)
    (Φ : Wave .d2 L) : ℝ :=
  (Outside.unifSiteLaw .d2 L).mean fun a =>
    partSingleMean2D p l (translateWave a Φ) (fun P ω =>
      Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
        (partRawPair P (waveToComplex (translateWave a Φ)) ω) (cube q 0)) / ((q : ℝ) / R) ^ 2

/-- Translation-averaged single-cube bad-cell charge density
`ν_b(Φ) = 𝔼_a [β_{Q_0}(T_a Φ) / s₁²]` on `Q_0 = cube q 0` (exact area `s₁²`,
the paper, §6, K:682–695, using signed fermionic `translateWave`). -/
def nuBad2D {R w : ℝ} (p l q : ℕ) [NeZero p] (K : Cells .d2 L R w) (τ η : ℝ)
    (Φ : Wave .d2 L) : ℝ :=
  (Outside.unifSiteLaw .d2 L).mean fun a =>
    partSingleMean2D p l (translateWave a Φ) (fun P ω =>
      Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
        (partRawPair P (waveToComplex (translateWave a Φ)) ω) (cube q 0)) / ((q : ℝ) / R) ^ 2

/-- Translation-averaged large-cell kinetic excess density `ν_D(Φ) = 𝔼_a [(D_{Q_0}(T_a Φ))_+ / s₁²]`
(the paper, §6, K:680–695, using signed fermionic `translateWave`). -/
def nuD2D (p₁ l₁ q : ℕ) [NeZero p₁] (W : Window) (R : ℝ) (Φ : Wave .d2 L) : ℝ :=
  (Outside.unifSiteLaw .d2 L).mean fun a =>
    D_pos_phys p₁ l₁ q W R (translateWave a Φ) 0 / ((q : ℝ) / R) ^ 2

end PhysicalExcessAndTranslations

/-! ### Part 4: State-Level Theorem 3.1 `X` Remainder & Concrete 2D Prop. 5.5 Surface Energy (`B5`, `B6`) -/

section StateLevelAux2D

variable {L : ℕ} [NeZero L]

/-- Crowded-cell kinetic energy `k_cr(P)` of the paper §3.1 (K:206, 220–232):
exact `Absorb.weightedOrdCost` (counting both blocked destinations `χ(e.1)² ‖f η‖²` and mobile
hops with the oriented-bond factor `1/2`) restricted to internal bonds of cells `D = partCell P J`
containing `≥ 2` holes. -/
def partCrowdedKinetic (p l : ℕ) (P : PartDraw .d2 L p l)
    (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) : ℝ :=
  ∑ J : CellIndex .d2 p,
    let D := partCell P J
    ∑ e ∈ bonds .d2 L D,
      ∑ η : TJConf (Sites .d2 L),
        if 2 ≤ (holes η ∩ D).card ∧ η e.1 = none then
          (if η e.2 = none then χ e.1 ^ 2 * ‖f η‖ ^ 2
           else (1 / 2 : ℝ) *
             ‖χ e.2 • f (swapAt e.1 e.2 η) -
               (χ e.1 * holeSign (stdSign (Sites .d2 L)) e.1 e.2 η) • f η‖ ^ 2)
        else 0

/-- Transport of the cell `J` flip set when a hole hops across bond `(x, y)` inside `D`
(swapping the flipped-spin positions via `Equiv.swap x y`, matching `SingletsMove.hopFlipSet`
and `HubbardPlane.hh_ampl_swap`). -/
def swapLabelFlip {p : ℕ} (J : CellIndex .d2 p) (x y : Sites .d2 L)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) : CellIndex .d2 p → Label (Sites .d2 L) :=
  Function.update ω J ((ω J).1, (ω J).2.map (Equiv.swap x y).toEmbedding)

/-- Dense-cell spin-labeled kinetic energy `k_dense(P, ω)` of the paper §3.1 (K:195–201, 220–232):
internal bonds of 1-hole cells `D = partCell P J` with `B_D ⊆ D` and `|B_D| > 4 κ² |D|`,
including the oriented-bond factor `1/2` and spin-flip transport `swapLabelFlip J e.1 e.2 ω`. -/
def partDenseKinetic (p l : ℕ) [NeZero p] (P : PartDraw .d2 L p l) (κ : ℝ)
    (χ : Sites .d2 L → ℝ) (f : Wave .d2 L)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) : ℝ :=
  ∑ J : CellIndex .d2 p,
    let D := partCell P J
    if (ω J).2 ⊆ D ∧ 4 * κ ^ 2 * (D.card : ℝ) < ((ω J).2.card : ℝ) then
      ∑ Y : Finset (Sites .d2 L),
        if (Y ∩ D).card = 0 then
          ∑ e ∈ bonds .d2 L D,
            (1 / 2 : ℝ) *
              ‖(χ e.2 : ℂ) * amp (stdSign (Sites .d2 L)).sgn
                  (partLabelAmp P (waveToComplex f) (swapLabelFlip J e.1 e.2 ω)) Y e.2 -
                (χ e.1 : ℂ) * amp (stdSign (Sites .d2 L)).sgn
                  (partLabelAmp P (waveToComplex f) ω) Y e.1‖ ^ 2
        else 0
    else 0

/-- Site `y` is `2 b_iso`-isolated inside cell `D = partCell P J` from `B' = (ω J).2`,
other holes `Y`, and `Dᶜ` (matching `[III, §5]` / `HubbardPlane.Isolated`). -/
def partIsolated {p l : ℕ} (b_iso : ℕ) (P : PartDraw .d2 L p l) (J : CellIndex .d2 p)
    (Y : Finset (Sites .d2 L)) (ω : CellIndex .d2 p → Label (Sites .d2 L))
    (y : Sites .d2 L) : Prop :=
  ∀ z : Sites .d2 L, torusMaxDist y z ≤ 2 * b_iso →
    z ∈ partCell P J ∧ z ∉ Y ∧ (z ≠ y → z ∉ (ω J).2)

/-- Mean amplitude `m^a_{B'}(y) = ½ (g_{B' + y}(y + e_a) + g_{B' + y}(y - e_a))` of `[III, (5.6)]`
(and `HubbardPlane.meanM`), built from a base flip set `B' = (ω J).2` by placing an isolated
flipped spin at `y`. -/
def partMeanM {p l : ℕ} [NeZero p] (P : PartDraw .d2 L p l) (χ : Sites .d2 L → ℝ)
    (f : Wave .d2 L) (J : CellIndex .d2 p) (Y : Finset (Sites .d2 L))
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) (a : Fin 2) (y : Sites .d2 L) : ℂ :=
  let ωy := Function.update ω J ((ω J).1, insert y (ω J).2)
  let ea : Sites .d2 L := Pi.single a 1
  ((χ (y + ea) : ℂ) * amp (stdSign (Sites .d2 L)).sgn (partLabelAmp P (waveToComplex f) ωy) Y (y + ea) +
   (χ (y - ea) : ℂ) * amp (stdSign (Sites .d2 L)).sgn (partLabelAmp P (waveToComplex f) ωy) Y (y - ea)) / 2

open Classical in
/-- Regular-cell flipped-spin transport energy `G(P, ω) = ∑_D G_D` of the paper (K:200, 466–472)
and `[III, (5.7)]` (`HubbardPlane.gradM`): sums `‖m^a_{B'}(y + e_a) - m^a_{B'}(y)‖²` over non-crowded
cells `D = partCell P J`, base flip sets `B' = (ω J).2 ⊆ D` with `|B'| + 1 ≤ 4 κ² |D|`, and adjacent
sites `y, y + e_a ∈ D \ B'` that are `2 b_iso`-isolated from `B'`, `Y`, and `Dᶜ`. -/
def partRegularFlipG (p l b_iso : ℕ) [NeZero p] (P : PartDraw .d2 L p l) (κ : ℝ)
    (χ : Sites .d2 L → ℝ) (f : Wave .d2 L)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) : ℝ :=
  ∑ J : CellIndex .d2 p,
    let D := partCell P J
    if (ω J).2 ⊆ D ∧ ((ω J).2.card : ℝ) + 1 ≤ 4 * κ ^ 2 * (D.card : ℝ) then
      ∑ Y : Finset (Sites .d2 L),
        if (Y ∩ D).card = 0 then
          ∑ a : Fin 2, ∑ y ∈ D,
            let ea : Sites .d2 L := Pi.single a 1
            if y ∉ (ω J).2 ∧ (y + ea) ∉ (ω J).2 ∧
                partIsolated b_iso P J Y ω y ∧ partIsolated b_iso P J Y ω (y + ea) then
              ‖partMeanM P χ f J Y ω a (y + ea) - partMeanM P χ f J Y ω a y‖ ^ 2
            else 0
        else 0
    else 0

/-- Expected Theorem 3.1 positive remainder `𝔼_tr[X] = 𝔼_tr[G + k_dense + k_cr]` on the
`[J] §8.1` partition law `PartDraw .d2 L p l` with `κ = (log l)⁻³` and isolation radius `b_iso`
(the paper, K:200, 226–232). -/
def partRemainderXMean2D (p l b_iso : ℕ) [NeZero p] (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) : ℝ :=
  let κ : ℝ := (Real.log (l : ℝ))⁻¹ ^ 3
  (uniformLaw (PartDraw .d2 L p l)).mean fun P =>
    partCrowdedKinetic p l P χ f +
      ∫ ω, (partDenseKinetic p l P κ χ f ω + partRegularFlipG p l b_iso P κ χ f ω)
        ∂(allMeasure (Sites .d2 L) (CellIndex .d2 p))

lemma partRemainderXMean2D_nonneg (p l b_iso : ℕ) [NeZero p]
    (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) :
    0 ≤ partRemainderXMean2D p l b_iso χ f := by
  unfold partRemainderXMean2D Law.mean
  refine Finset.sum_nonneg fun P _ =>
    mul_nonneg ((uniformLaw (PartDraw .d2 L p l)).nonnegative P) ?_
  refine add_nonneg ?_ (integral_nonneg fun ω => add_nonneg ?_ ?_)
  · refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
    split_ifs <;> positivity
  · refine Finset.sum_nonneg fun _ _ => ?_
    dsimp only
    split_ifs
    · refine Finset.sum_nonneg fun _ _ => ?_
      split_ifs
      · exact Finset.sum_nonneg fun _ _ => by positivity
      · exact le_rfl
    · exact le_rfl
  · refine Finset.sum_nonneg fun _ _ => ?_
    dsimp only
    split_ifs
    · refine Finset.sum_nonneg fun _ _ => ?_
      split_ifs
      · refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
        split_ifs <;> positivity
      · exact le_rfl
    · exact le_rfl

/-- Wide-window direction-smoothing radius `b'(x) = max(ϱ, min(ς r(x), ς ζ R))` with
`ϱ = ⌈(R / ζ)^{1/2}⌉₊` (the paper, §5.2, K:483). -/
def wideRadius2D (ς ζ R : ℝ) (I : Region .d2 L) (x : Sites .d2 L) : ℝ :=
  let ϱ : ℝ := (Nat.ceil ((R / ζ) ^ ((1 : ℝ) / 2)) : ℝ)
  max ϱ (min (ς * (Whitney.torusDist I x : ℝ)) (ς * ζ * R))

/-- Exterior cells `D = partCell P J ⊆ Iᶜ` of a `[J] §8.1` partition `P`. -/
def partExtCells {p l : ℕ} (P : PartDraw .d2 L p l) (I : Region .d2 L) :
    Finset (CellIndex .d2 p) :=
  Finset.univ.filter fun J => partCell P J ⊆ Iᶜ

/-- Sitewise unit cell spinor `χ_ω(x)` on `E = Iᶜ` (and fixed unit spinor `![1, 0]` on `I`)
from a partial exterior spin label `ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I)`. -/
def extCellSpinor {p l : ℕ} [NeZero p] (P : PartDraw .d2 L p l) (I : Region .d2 L)
    (ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I)) (x : Sites .d2 L) : Spinor :=
  if hx : partCellOf P x ∈ partExtCells P I then
    dirVec (ω ⟨partCellOf P x, hx⟩).1
  else ![1, 0]

/-- Partial exterior one-hole amplitude `f_ω(Yhat; x)` valued in the interior spin space
`Cfg (Sites .d2 L) → ℂ`, with the exact `stdSign` antisymmetric hole-ordering sign. -/
def partExtHoleAmp {p l : ℕ} [NeZero p] (P : PartDraw .d2 L p l) (I : Region .d2 L)
    (f : Wave .d2 L) (ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I))
    (Yhat : Finset (Sites .d2 L)) (x : Sites .d2 L) : Cfg (Sites .d2 L) → ℂ :=
  if x ∈ Yhat then 0
  else ((∏ z ∈ Yhat, (stdSign (Sites .d2 L)).sgn z x : ℝ) : ℂ) •
    Wall.partAmpl (partCellOf P) (partExtCells P I) (insert x Yhat) ω
      (holeVec (waveToComplex f) (insert x Yhat))

/-- **Concrete 2D near-surface energy term `(i)`** (the paper, §5.2 & §5.5, K:483–493, 642):
near-surface texture gradient `∑_{Yhat} ∫ ∑_{e ∈ nearSurfaceBonds I Y (4 ζ R)} ‖G_ω(Yhat; e.1) - G_ω(Yhat; e.2)‖² dω`,
where `G_ω = M_ω 𝒮 F_ω` uses the wide-window Bloch direction `SurfaceTexture.wideBlochDir` and
periodic Whitney averaging `Whitney.whitneyKernel`. -/
def crudeQ2D_i {p l : ℕ} [NeZero p] (ς ζ R : ℝ) (kc : ℕ)
    (P : PartDraw .d2 L p l) (I Y : Region .d2 L) (f : Wave .d2 L) : ℝ :=
  let E := Iᶜ
  let ext := partExtCells P I
  let b' := wideRadius2D ς ζ R I
  let S := Whitney.whitneyKernel .d2 L ς kc E
  let B := Crude.nearSurfaceBonds .d2 L I Y (4 * ζ * R)
  ∑ Yhat : Finset (Sites .d2 L),
    ∫ ω,
      (let χ := extCellSpinor P I ω
       let N := SurfaceTexture.wideBlochDir E b' χ
       ∑ τ : Cfg (Sites .d2 L),
         let G := WeakExchange.directionG WeakExchange.textureCutoff E S N
           (WeakExchange.embedConjSpinor χ (fun x => partExtHoleAmp P I f ω Yhat x τ))
         ∑ e ∈ B, ‖G e.1 - G e.2‖ ^ 2)
      ∂(Wall.extLabelMeasure (Sites .d2 L) ext)

/-- **Concrete 2D near-surface energy term `(ii)`** (the paper, Lemma 5.4 & §5.5, K:600, 642):
sum over `Yhat` and surface bonds `(x, y) ∈ boundaryBondsIn I Y` (`x ∈ I, y ∈ E ∩ Y`) of:
* `∫ ‖(T_ω f_ω(Yhat; ·))(y) - ξ_ω(y) ⊗_x f_ω(Yhat; x)‖² dω` (Lemma 5.4 LHS, with
  `T_ω = SurfaceTexture.wideTextureT`) when `x, y ∉ Yhat`,
* `‖f(Yhat; x)‖²` when `y ∈ Yhat, x ∉ Yhat`, or `‖f(Yhat; y)‖²` when `x ∈ Yhat, y ∉ Yhat`. -/
def crudeQ2D_ii {p l : ℕ} [NeZero p] (ς ζ R : ℝ) (kc : ℕ)
    (P : PartDraw .d2 L p l) (I Y : Region .d2 L) (f : Wave .d2 L) : ℝ :=
  let E := Iᶜ
  let ext := partExtCells P I
  let b' := wideRadius2D ς ζ R I
  ∑ Yhat : Finset (Sites .d2 L),
    ∑ e ∈ Crude.boundaryBondsIn .d2 L I Y,
      if e.1 ∉ Yhat ∧ e.2 ∉ Yhat then
        ∫ ω,
          (let χ := extCellSpinor P I ω
           let N := SurfaceTexture.wideBlochDir E b' χ
           let ξ : Sites .d2 L → Spinor := fun z => WeakExchange.canonicalDirSpinor (N z)
           ∑ τ : Cfg (Sites .d2 L),
             ‖SurfaceTexture.wideTextureT WeakExchange.textureCutoff E ς kc b' χ ξ
                 (fun z => partExtHoleAmp P I f ω Yhat z τ) e.2 -
               Wall.tensorSpinAt e.1 (ξ e.2) (partExtHoleAmp P I f ω Yhat e.1) τ‖ ^ 2)
          ∂(Wall.extLabelMeasure (Sites .d2 L) ext)
      else if e.2 ∈ Yhat ∧ e.1 ∉ Yhat then
        sqn (holeVec (waveToComplex f) (insert e.1 Yhat))
      else if e.1 ∈ Yhat ∧ e.2 ∉ Yhat then
        sqn (holeVec (waveToComplex f) (insert e.2 Yhat))
      else 0

/-- **Concrete 2D near-surface energy term `(iii)`** (`[J] §11 (iii)`, K:642):
`R⁻²` times the hole occupation in `{x ∈ E ∩ Y : 1 ≤ r(x) ≤ 5 ζ R}`. -/
def crudeQ2D_iii (ζ R : ℝ) (I Y : Region .d2 L) (f : Wave .d2 L) : ℝ :=
  occupation .d2 (Crude.crudeLayer .d2 I Y (5 * ζ * R)) f / R ^ 2

/-- **Concrete 2D near-surface energy `q_Y = (i) + (ii) + (iii)`** of the paper §5.5 (K:642–650),
defined directly on the physical state `f : Wave .d2 L` using `SurfaceTexture.wideBlochDir`,
`SurfaceTexture.wideTextureT`, `Whitney.whitneyKernel`, and `Wall.partAmpl` (zero abstract
`CrudeFields`, zero 3D `CrudeSectionInputs`). -/
def crudeQ2D {p l : ℕ} [NeZero p] (ς ζ R : ℝ) (kc : ℕ)
    (P : PartDraw .d2 L p l) (I Y : Region .d2 L) (f : Wave .d2 L) : ℝ :=
  crudeQ2D_i ς ζ R kc P I Y f + crudeQ2D_ii ς ζ R kc P I Y f + crudeQ2D_iii ζ R I Y f

lemma crudeQ2D_nonneg {p l : ℕ} [NeZero p] (ς ζ R : ℝ) (kc : ℕ)
    (P : PartDraw .d2 L p l) (I Y : Region .d2 L) (f : Wave .d2 L) :
    0 ≤ crudeQ2D ς ζ R kc P I Y f := by
  unfold crudeQ2D crudeQ2D_i crudeQ2D_ii crudeQ2D_iii
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · refine Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => ?_
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
    split_ifs
    · exact integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · exact le_rfl
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (sq_nonneg _)

/-- Joint `(τ, 𝒫)` probability law of `[J] §8.1` and the paper §5.5: quartic surface shift `τ`
independently paired with uniform cell partition `𝒫 : PartDraw .d2 L p l`. -/
def section8JointLaw2D {q : ℕ} (hq : 2 ≤ q) (p l : ℕ) :
    Law (ShiftDraw .d2 q × PartDraw .d2 L p l) :=
  (shiftProdLaw (quarticShiftWeights_valid 2 hq)).prodUniform (PartDraw .d2 L p l)

end StateLevelAux2D

/-! ### Part 5: General State-Level Statements of Theorem 3.1, Prop. 5.5, Prop. 6.1, Prop. 7.2 (`B5`, `B6`) -/

/-- **Theorem 3.1 (`h:thm:large`, K:212–235) — physical state-level statement**:
for EVERY `c₁ > 0`, every small `δ ∈ (0, 1/4]`, every sufficiently large isolation radius
`b_iso ≥ b₀(δ)` (K:192), all `n₀, s₀, L` satisfying literal eq. `(3.1)` (`Eq31Pointwise c₁ R n₀ s₀ L`
and `n₀ ≥ δ⁻³`), every large `R`, every `l ∈ [R^{1/3 + c₁}, R^{1 - c₁}]`, every `CellParams L p l`,
and every `C_lip / q`-Lipschitz `χ : Sites .d2 L → [0, 1]`,
`D_chi p l W R χ hχ f` dominates `(α₂ - α) * R² * 𝔼_tr[X] - C δ (K[χ f] + ⟨χ f, χ f⟩ + s₁⁻² n_χ)`
where `α₂ = 1 / (π - 1)` and `𝔼_tr[X] = partRemainderXMean2D p l b_iso χ f` (K:200, 232). -/
def Theorem_3_1_Physical (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (c₁ : ℝ), 0 < c₁ →
    ∀ (C_lip : ℝ), 0 < C_lip →
    ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 4 →
      ∃ b₀ : ℕ, 2 ≤ b₀ ∧
      ∀ (b_iso : ℕ), b₀ ≤ b_iso →
        ∀ᶠ R : ℝ in atTop,
          ∀ (n₀ s₀ l q : ℕ), 1 ≤ δ ^ 3 * (n₀ : ℝ) → 1 ≤ l → 1 ≤ q →
            R ^ ((1 : ℝ) / 3 + c₁) ≤ (l : ℝ) → (l : ℝ) ≤ R ^ (1 - c₁) →
            R ≤ (q : ℝ) →
          ∀ (W : Window), W.n = n₀ → W.s = s₀ → W.α = α → W.δ = 1 / 16 →
          ∀ (L : ℕ) [NeZero L], IsEvenTorusSize L → Eq31Pointwise c₁ R n₀ s₀ L →
          ∀ (p : ℕ) [NeZero p], CellParams L p l →
          ∀ (χ : Sites .d2 L → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1),
            (∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ C_lip / (q : ℝ)) →
          ∀ (f : Wave .d2 L),
            let α₂ : ℝ := 1 / (Real.pi - 1);
            let s₁ := (q : ℝ) / R;
            let suppChi : Region .d2 L := Finset.univ.filter fun x => χ x ≠ 0;
            let n_chi := occupation .d2 (thicken .d2 R suppChi) f;
            (α₂ - α) * R ^ 2 * partRemainderXMean2D p l b_iso χ f -
              C * δ * (Absorb.weightedKinetic .d2 R χ f + Absorb.weightedOccupation χ f +
                s₁⁻¹ ^ 2 * n_chi) ≤
              D_chi p l W R χ hχ f

/-- **Proposition 5.5 (`h:prop:crude2`, K:642–650) — concrete physical 2D mean-bound statement (`B6`)**:
for `α < 1 / (π - 1)` and `c₀ ∈ (0, 1/100]`, with universal Whitney constant `ς ∈ (0, 1/4]` and
constant `C > 0`, `ζ = c₀ / w`, `s₁ ≥ ζ⁻¹`, `n₀ ≥ ζ⁻⁶`, literal eq. `(3.1)` (`Eq31Pointwise`),
and the concrete 2D near-surface energy `crudeQ2D` averaged over the joint `(τ, 𝒫)` law
`section8JointLaw2D hq p l`:
`𝔼_{τ, 𝒫}[R² * crudeQ2D ς ζ R kc P I (cube q Q) f] ≤
 (C / s₁) * ((ζ + ε R) * (K_{5Q} + n_{5Q}) + ζ⁻¹ * D_pos_phys p₁ l₁ q W R f Q)`.
Directly usable with an additional perturbation term `(iv)` on top of `crudeQ2D`. -/
def Prop_5_5_Physical (α c₀ : ℝ) : Prop :=
  α < 1 / (Real.pi - 1) → 0 < c₀ → c₀ ≤ 1 / 100 →
  ∃ ς C : ℝ, 0 < ς ∧ ς ≤ 1 / 4 ∧ 0 < C ∧
    ∀ (w : ℝ), 1 ≤ w →
      let ζ := c₀ / w;
      ∀ (n₀ : ℕ), 1 ≤ n₀ → 1 ≤ ζ ^ 6 * (n₀ : ℝ) →
      ∃ ε : ℝ → ℝ, (∀ R, 0 ≤ ε R) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ R : ℝ in atTop,
        let l := smallCellSide2D R;
        let l₁ := largeCellSide2D R c₀ w;
        ∀ (s₀ q kc : ℕ) (hq : 2 ≤ q), ζ⁻¹ ≤ (q : ℝ) / R →
          (ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ) ∧ ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R) →
        ∀ (W : Window), W.n = n₀ → W.s = s₀ → W.α = α → W.δ = 1 / 16 →
        ∀ (L : ℕ) [NeZero L], IsEvenTorusSize L → q ∣ L → 2 ^ kc ∣ L →
          Eq31Pointwise (1 / 10) R n₀ s₀ L →
        ∀ (p p₁ : ℕ) [NeZero p] [NeZero p₁], CellParams L p l → CellParams L p₁ l₁ →
        ∀ (O : Region .d2 L),
          (∃ S_O ⊆ corners .d2 L q, O = S_O.biUnion (cube q)) →
        ∀ (Q : Sites .d2 L), Q ∈ corners .d2 L q →
        ∀ (f : Wave .d2 L),
          let s₁ := (q : ℝ) / R;
          (section8JointLaw2D hq p l).mean (fun s =>
            let I := snappedBoundary p l O (shiftSite s.1) s.2
            R ^ 2 * crudeQ2D ς ζ R kc s.2 I (cube q Q) f) ≤
            (C / s₁) * ((ζ + ε R) *
              (Absorb.cubeKinetic .d2 R q f Q + occupation .d2 (Absorb.fiveCube .d2 L q Q) f) +
              ζ⁻¹ * D_pos_phys p₁ l₁ q W R f Q)

/-- **Proposition 6.1 (`h:prop:G2`, K:680–696) — general two-state joining statement (`B5`)**:
uses the internal-bond `surfaceEnergy` convention (`WeakExchange.ManyCollar`, K:681, L:357–361),
pins `p_L` via `IsLeast` to the exact finite-volume ground-state energy minimum over all normalized
`Ψ' : Wave .d2 L`, uses literal `(3.1)` (`Eq31Pointwise`), `[J] §8.1` `PartDraw` partitions (`p, p₁`),
and signed fermionic translated observables `nuEmpty2D`, `nuBad2D`, `nuD2D`. -/
def Prop_6_1_General (α c₀ : ℝ) : Prop :=
  ∃ C₂_floor : ℝ, 1 ≤ C₂_floor ∧
    ∀ (C₂ : ℝ), C₂_floor ≤ C₂ →
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧
    ∀ (w : ℝ), C₁ ≤ w →
    ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ (η : ℝ), 0 < η → η ≤ η₀ →
    ∃ Cw δμ : ℝ, 1000 * w ≤ Cw ∧ 0 < δμ ∧
    ∀ (n₀ : ℕ), Cw ≤ (n₀ : ℝ) →
    ∀ (τ : ℝ), 0 < τ →
    ∀ (S : ℝ), Cw ≤ S →
    ∀ᶠ R : ℝ in atTop,
      let l := smallCellSide2D R;
      let l₁ := largeCellSide2D R c₀ w;
      ∀ (s₀ q : ℕ) (hq : 2 ≤ q), (q : ℝ) / R ∈ Set.Icc Cw S →
      ∀ (W : Window), W.n = n₀ → W.s = s₀ → W.α = α → W.δ = 1 / 16 →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
        Eq31Pointwise (1 / 10) R n₀ s₀ L →
      ∀ (K : Cells .d2 L R w), K.k ∣ q → K.offset = 0 →
      ∀ (p p₁ : ℕ) [NeZero p] [NeZero p₁], CellParams L p l → CellParams L p₁ l₁ →
      ∀ (O : Region .d2 L),
        (∃ S_O ⊆ corners .d2 L q, O = S_O.biUnion (cube q)) →
        let π_I := Exterior.law hq p l O;
        SurfaceLaw .d2 R w 10 q O π_I →
      ∀ (m p_L ε : ℝ), |R ^ 2 * m - kappaConst .d2| ≤ δμ → p_L ≤ 1 / w ^ 2 → 0 ≤ ε → ε ≤ 1 →
      -- `p_L` is pinned to the exact finite-volume ground-state minimum under `surfaceEnergy` (`L:361`):
      IsLeast
        (Set.image (fun Ψ' : Wave .d2 L => surfaceEnergy .d2 R (R ^ 2 * m) Finset.univ Ψ')
          {Ψ' : Wave .d2 L | nsq Ψ' = 1})
        ((-p_L) * vol .d2 R (Finset.univ : Region .d2 L)) →
      ∀ (Ψ Φ : Wave .d2 L), nsq Ψ = 1 → nsq Φ = 1 →
        surfaceEnergy .d2 R (R ^ 2 * m) Finset.univ Φ ≤
          (-p_L + ε) * vol .d2 R (Finset.univ : Region .d2 L) →
        let QO := surfaceCubes .d2 q O;
        let s₁ := (q : ℝ) / R;
        let γ₂ := gamma2D_phys p p₁ l l₁ q W K τ η C₂ Finset.univ Ψ;
        (-p_L) * π_I.mean (fun I => vol .d2 R I) -
          ε * vol .d2 R (Finset.univ : Region .d2 L) -
          (C₁ / w + C₁ * nuEmpty2D p l q K τ η Φ + Cw * nuBad2D p l q K τ η Φ +
            Cw * nuD2D p₁ l₁ q W R Φ) * s₁ * (QO.card : ℝ) -
          (C₁ / s₁) * (∑ Q ∈ QO, vEmptyNoRead2D p l q K τ η Finset.univ Ψ Q) -
          (Cw / s₁) * (∑ Q ∈ QO, min (γ₂ Q) (s₁ ^ 2)) ≤
        π_I.mean (fun I => surfaceEnergy .d2 R (R ^ 2 * m) I Ψ)

/-- **Proposition 7.2 (`prop:reduction2`, K:786–798) — general exterior reduction statement (`B5`)**:
includes ALL geometric and state hypotheses of K:786–798 (`D.allowed`, slope `|R² m - κ₂| ≤ δ`
covering both unperturbed supporting slopes and perturbed slopes `m_Z`, exact 3-step
full-boundary cubes `Q ∈ Absorb.collarBoundary .d2 q O`, exactness of `X` on `Cubes` AND on the
general `(π_I, ψ)` reduction cost, complementary cutoff `ψt` localized inside `E = Iᶜ`, and exact
error-cube coverage `S₁, S₂, S₃`). -/
def Prop_7_2_General (α c₀ : ℝ) : Prop :=
  ∃ C_red1 C_red2 C_red3 c_D : ℝ,
    0 ≤ C_red1 ∧ 0 ≤ C_red2 ∧ 0 ≤ C_red3 ∧ 0 < c_D ∧
    ∀ (b : ℝ), 0 < b → b < 1 / 8 →
    ∀ (w : ℝ), 1 ≤ w →
    ∀ (η : ℝ), 0 < η →
    ∀ (M : ℕ), 20 ≤ M →
    ∀ (S : ℝ), 1000 * w ≤ S →
    ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
    ∃ (n₀ : ℕ) (τ₀ : ℝ), 1 ≤ n₀ ∧ 1 ≤ δ ^ 3 * (n₀ : ℝ) ∧ 0 < τ₀ ∧ τ₀ ≤ δ ∧
    ∀ (n : ℕ), n₀ ≤ n →
    ∀ (τ : ℝ), 0 < τ → τ ≤ τ₀ →
    ∀ (s₀ : ℝ → ℕ), Eq31Scales (1 / 10) n s₀ →
    ∀ᶠ R : ℝ in atTop,
      let l := smallCellSide2D R;
      let l₁ := largeCellSide2D R c₀ w;
      ∀ {J m : ℝ}, 0 < J → R = polaronR .d2 (4 / J) →
        |R ^ 2 * m - kappaConst .d2| ≤ δ →
      ∀ (q : ℕ) (hq : 2 ≤ q), (q : ℝ) / R ∈ Set.Icc (1000 * w) S →
        NoReadGeometry2D R w q l l₁ →
      ∀ (W : Window), W.n = n → W.s = s₀ R → W.α = α → W.δ = 1 / 16 →
      ∀ (ξ : ℝ), 0 < ξ →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      ∀ (D : Grid .d2 L q) (K : Cells .d2 L R w), K.k ∣ q → K.offset = 0 →
      ∀ (p p₁ : ℕ) [NeZero p] [NeZero p₁], CellParams L p l → CellParams L p₁ l₁ →
      ∀ (u : Sites .d2 L → Kind) (f : Wave .d2 L),
        D.allowed J b M u f → nsq f = 1 →
      ∀ (O : Region .d2 L) (π_I : Law (Region .d2 L)),
        ((O = ∅ ∧ ∀ I, 0 < π_I.weight I → I = ∅) ∨
          (π_I = Exterior.law hq p l O ∧ ∃ S_O ⊆ corners .d2 L q, O = S_O.biUnion (cube q))) →
        SurfaceLaw .d2 R w 10 q O π_I →
        -- Exact 3-step full-boundary hypothesis (K:786, `WeakExchange/AbsorbDist.lean:317–318`):
        (∀ Q ∈ Absorb.collarBoundary .d2 q O, u Q = .full) →
      ∀ (ψ ψt : Sites .d2 L → ℝ) (hψ : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1),
        (∀ x, ψt x ∈ Set.Icc (0 : ℝ) 1) →
        (∀ x, ψ x ^ 2 + ψt x ^ 2 = 1) →
        (∀ x y, (torusGraph 2 L).Adj x y → |ψ x - ψ y| ≤ 4 / (q : ℝ)) →
        (∀ x y, (torusGraph 2 L).Adj x y → |ψt x - ψt y| ≤ 4 / (q : ℝ)) →
        -- Complementary cutoff localization (`supp(ψ̃) ⊂ E` a.s., `[J] §4.4` & K:781):
        (∀ I, 0 < π_I.weight I → ∀ x, ψt x ≠ 0 → x ∈ Iᶜ) →
      ∀ (A S₁ S₂ S₃ : Finset (Sites .d2 L)),
        A ⊆ corners .d2 L q →
        (∀ Q ∈ A, ∀ x ∈ Absorb.fiveCube .d2 L q Q,
          (∀ I, 0 < π_I.weight I → x ∈ Iᶜ) ∧ ψ x = 1) →
        -- Exact `S₁` coverage (K:794): non-void cubes whose 1-neighborhood meets `E`:
        (∀ Q ∈ corners .d2 L q, u Q ≠ .void →
          (∃ I, 0 < π_I.weight I ∧ (enlarged .d2 L q Q ∩ Iᶜ).Nonempty) → Q ∈ S₁) →
        -- Exact `S₂` coverage (K:795): cubes whose 1-neighborhood has `∇φ ≠ 0` or `∇ψ ≠ 0`:
        (let φSq : Sites .d2 L → ℝ := fun x => π_I.mean (fun I => if x ∈ Iᶜ then 1 else 0);
         ∀ Q ∈ corners .d2 L q,
          (∃ x ∈ enlarged .d2 L q Q, ∃ y, (torusGraph 2 L).Adj x y ∧
            (φSq x ≠ φSq y ∨ ψ x ≠ ψ y)) → Q ∈ S₂) →
        -- Exact `S₃` coverage (K:796): cubes within distance 2 of `A`:
        (∀ Q ∈ A, neighborhood .d2 q 2 Q ⊆ S₃) →
      ∀ (X : NoReadSample2D p p₁ l l₁ (Outside.nonVoidZone .d2 L q u) f),
        let s₁ := (q : ℝ) / R;
        let μ := Balanced.balancedMu .d2 R n (s₀ R);
        X.Cubes D K τ η →
        (∀ I, 0 < π_I.weight I →
          X.Exact (generalReductionCostObs2D W R μ δ τ (Outside.nonVoidZone .d2 L q u) f ψ hψ I)) →
        π_I.mean (fun I => X.ν.mean (fun σ =>
            (1 - δ) * (Absorb.scalePair (X.cut τ σ) ψ hψ).excess W R μ Iᶜ +
            (δ / 4) * (Absorb.scalePair (X.cut τ σ) ψ hψ).q W R Iᶜ)) +
          Absorb.weightedKinetic .d2 R ψt f -
          (R ^ 2 * m) * Absorb.weightedOccupation ψt f +
          c_D * ∑ Q ∈ A, D_pos_phys p₁ l₁ q W R f Q -
          C_red1 * δ * s₁ ^ 2 * Absorb.cubeWeight D J f S₁ -
          C_red2 * Absorb.cubeWeight D J f S₂ -
          C_red3 * Absorb.cubeWeight D J f S₃ -
          ξ * vol .d2 R (Finset.univ : Region .d2 L) ≤
        π_I.mean (fun I => Absorb.exteriorGrand .d2 R (R ^ 2 * m) Iᶜ f)

/-! ### Part 6: Corrected Section 7–8 Comparison Interfaces for `SquareTJ.Assembly2D` (`B1–B3`) -/

/-- **2D no-reading 50/50 `[J] §8.1` `PartDraw` spin-label law** (Section 7.1, K:759–767):
produces a finite Carathéodory sample `X : NoReadSample2D p p₁ l l₁ (nonVoidZone .d2 L q u) g`
exact on ALL seven cube observables (`X.Cubes`) AND on ALL exterior reduction costs
(`X.ExactCosts W q R μ δ τ`), satisfying `Absorb.SpinLabelLaw` with `β = betaNoRead2D` (`C_β = 2`). -/
def NoReadSpinLaw2D (c₀ : ℝ) : Prop :=
  ∀ (C₂ : ℝ), 1 ≤ C₂ →
  ∀ (b : ℝ), 0 < b → b < 1 / 8 →
  ∀ (w : ℝ), 1 ≤ w →
  ∀ (η : ℝ), 0 < η →
  ∀ (M : ℕ), 20 ≤ M →
  ∀ (S : ℝ), 1000 * w ≤ S →
  ∀ (τ δ δ_out δ_β : ℝ), 0 < τ → 0 < δ → δ ≤ 1 / 2 → 0 < δ_out → 0 < δ_β →
  ∀ᶠ R : ℝ in atTop,
    let l := smallCellSide2D R;
    let l₁ := largeCellSide2D R c₀ w;
    ∀ {J : ℝ}, 0 < J → R = polaronR .d2 (4 / J) →
    ∀ (q : ℕ), 2 ≤ q → (q : ℝ) / R ∈ Set.Icc (1000 * w) S →
      NoReadGeometry2D R w q l l₁ →
    ∀ (W : Window) (μ : ℝ),
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∀ (D : Grid .d2 L q) (K : Cells .d2 L R w), K.k ∣ q → K.offset = 0 →
    ∀ (p p₁ : ℕ) [NeZero p] [NeZero p₁], CellParams L p l → CellParams L p₁ l₁ →
    ∀ (u : Sites .d2 L → Kind) (g : Wave .d2 L),
      D.allowed J b M u g → nsq g = 1 →
      ∃ X : NoReadSample2D p p₁ l l₁ (Outside.nonVoidZone .d2 L q u) g,
        X.Cubes D K τ η ∧
        X.ExactCosts W q R μ δ τ ∧
        Absorb.SpinLabelLaw D (fun _ => K) J b η C₂ 2 δ_out δ_β M u g
          (betaNoRead2D p l q K τ η (Outside.nonVoidZone .d2 L q u) g)
          X.ν X.raw (X.cut τ)

/-- **Corrected 2D Proposition 7.2 comparison estimate (`B1, B2, B3` fixed)**:
uses the 50/50 `[J] §8.1` `PartDraw` no-reading sample `NoReadSample2D` with BOTH `X.Cubes`
AND `X.ExactCosts W q R μ δ τ` (closing the §2.2 sample-exactness counterexample!), existential
suitably large `n_red ≥ δ⁻³` and small `τ_red ≤ δ`, `Eq31Scales`, and physical `D_pos_phys`. -/
def Reduction2DEstimate2D (α c₀ : ℝ) : Prop :=
  ∃ C_red1 C_red2 C_red3 c_D : ℝ,
    0 ≤ C_red1 ∧ 0 ≤ C_red2 ∧ 0 ≤ C_red3 ∧ 0 < c_D ∧
    ∀ (C₂ : ℝ), 1 ≤ C₂ →
    ∀ (b : ℝ), 0 < b → b < 1 / 8 →
    ∀ (w : ℝ), 1 ≤ w →
    ∀ (η : ℝ), 0 < η →
    ∀ (M : ℕ), 20 ≤ M →
    ∀ (S : ℝ), 1000 * w ≤ S →
    ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
    ∃ (n_red : ℕ) (τ_red : ℝ),
      1 ≤ n_red ∧ 1 ≤ δ ^ 3 * (n_red : ℝ) ∧ 0 < τ_red ∧ τ_red ≤ δ ∧
    ∀ (n : ℕ), n_red ≤ n →
    ∀ (τ : ℝ), 0 < τ → τ ≤ τ_red →
    ∀ (s₀ : ℝ → ℕ), Eq31Scales (1 / 10) n s₀ →
    ∀ᶠ R : ℝ in atTop,
      let l := smallCellSide2D R;
      let l₁ := largeCellSide2D R c₀ w;
      ∀ {J m : ℝ}, 0 < J → R = polaronR .d2 (4 / J) →
        Supports (energy .d2 J) (cutoff .d2 J (8 * b)) m →
      ∀ (q : ℕ) (hq : 2 ≤ q), (q : ℝ) / R ∈ Set.Icc (1000 * w) S →
        NoReadGeometry2D R w q l l₁ →
      ∀ (W : Window), W.n = n → W.s = s₀ R → W.α = α → W.δ = 1 / 16 →
      ∀ (ξ : ℝ), 0 < ξ →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      ∀ (D : Grid .d2 L q) (K : Cells .d2 L R w), K.k ∣ q → K.offset = 0 →
      ∀ (p p₁ : ℕ) [NeZero p] [NeZero p₁], CellParams L p l → CellParams L p₁ l₁ →
      ∀ (u : Sites .d2 L → Kind) (g : Wave .d2 L),
        D.allowed J b M u g → nsq g = 1 →
      ∀ (X : NoReadSample2D p p₁ l l₁ (Outside.nonVoidZone .d2 L q u) g),
        let μ := Balanced.balancedMu .d2 R n (s₀ R);
        X.Cubes D K τ η →
        X.ExactCosts W q R μ δ τ →
        ∀ r : ℕ, 10 ≤ r → r + 10 ≤ M →
          let O_r := Absorb.outerRegion .d2 L q u r;
          let π_I := Exterior.law hq p l O_r;
          let Ur := Absorb.hotCore .d2 L q M R C₂ u g r;
          let ψ_r := Absorb.psiHot q Ur;
          let hψ_r : ∀ x, ψ_r x ∈ Set.Icc (0 : ℝ) 1 := fun x => Absorb.psiHot_mem_Icc q Ur x;
          let s₁ := (q : ℝ) / R;
          ∃ (S_φ S_ψ : Finset (Sites .d2 L)),
            S_φ ⊆ Absorb.collarBoundary .d2 q O_r ∧
            S_ψ ⊆ Absorb.hotZone .d2 L q M R C₂ u g r ∧
            π_I.mean (fun I => X.ν.mean (fun σ =>
                (1 - δ) * (Absorb.scalePair (X.cut τ σ) ψ_r hψ_r).excess W R μ Iᶜ +
                (δ / 4) * (Absorb.scalePair (X.cut τ σ) ψ_r hψ_r).q W R Iᶜ)) +
              Absorb.weightedKinetic .d2 R (Absorb.psiTildeHot q Ur) g -
              (R ^ 2 * m) * Absorb.weightedOccupation (Absorb.psiTildeHot q Ur) g +
              c_D * ∑ Q ∈ activeExcessCubes L q M R C₂ u g r, D_pos_phys p₁ l₁ q W R g Q -
              C_red1 * δ * s₁ ^ 2 * Absorb.cubeWeight D J g (active .d2 L q M u) -
              C_red2 * Absorb.cubeWeight D J g S_φ -
              C_red2 * Absorb.cubeWeight D J g S_ψ -
              C_red3 * (M : ℝ) ^ 2 * D.payment J u g -
              ξ * vol .d2 R (Finset.univ : Region .d2 L) ≤
            π_I.mean (fun I => Absorb.exteriorGrand .d2 R (R ^ 2 * m) Iᶜ g)

/-- **Corrected 2D Propositions 6.1 & 7.3 comparison estimate (`B1, B2, B3` fixed)**:
uses `[J] §8.1` `PartDraw` partitions (`p, p₁`), `n ≥ n_glue ≥ C_w`, `Eq31Scales`, `τ ≤ τ_glue`,
physical `D_pos_phys`, `betaNoRead2D`, `vEmptyNoRead2D`, and signed fermionic translated
observables `nuEmpty2D`, `nuBad2D`, `nuD2D` of a normalized reference state `Φ`. -/
def Gluing2DEstimate2D (α c₀ : ℝ) : Prop :=
  ∃ H B C_nb : ℝ, 1 ≤ H ∧ 0 ≤ B ∧ 0 ≤ C_nb ∧
    ∀ C₂ : ℝ, H ≤ C₂ → ∃ a : ℝ, 1 ≤ a ∧
      ∀ b : ℝ, 0 < b → b < 1 / 8 → ∀ w : ℝ, a ≤ w →
      ∃ ρ η₀ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 0 < η₀ ∧
      ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∃ c : ℝ, 1000 * w ≤ c ∧
      ∃ n_glue : ℕ, 1 ≤ n_glue ∧ c ≤ (n_glue : ℝ) ∧
      ∀ M : ℕ, 20 ≤ M → ∀ S : ℝ, c ≤ S →
      ∀ n : ℕ, n_glue ≤ n →
      ∀ s₀ : ℝ → ℕ, Eq31Scales (1 / 10) n s₀ →
      ∀ ε : ℝ, 0 < ε → ∃ τ_glue : ℝ, 0 < τ_glue ∧ τ_glue ≤ ε ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ τ_glue →
      ∀ᶠ R : ℝ in atTop,
        let l := smallCellSide2D R;
        let l₁ := largeCellSide2D R c₀ w;
        ∀ {J m : ℝ}, 0 < J → R = polaronR .d2 (4 / J) →
          Supports (energy .d2 J) (cutoff .d2 J (8 * b)) m →
        ∀ (q : ℕ) (hq : 2 ≤ q), CorrectPeriod R ρ q → (q : ℝ) / R ∈ Set.Icc c S →
          NoReadGeometry2D R w q l l₁ →
        ∀ (W : Window), W.n = n → W.s = s₀ R → W.α = α → W.δ = 1 / 16 →
        ∀ ξ : ℝ, 0 < ξ →
        ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
        ∀ (D : Grid .d2 L q) (K : Cells .d2 L R w), K.k ∣ q → K.offset = 0 →
        ∀ (p p₁ : ℕ) [NeZero p] [NeZero p₁], CellParams L p l → CellParams L p₁ l₁ →
        ∀ h ≤ torusSites .d2 L, ∀ (u : Sites .d2 L → Kind) (g : Wave .d2 L),
          sector .d2 L h g → D.allowed J b M u g → nsq g = 1 →
        ∀ r : ℕ, 10 ≤ r → r + 10 ≤ M →
          let O_r := Absorb.outerRegion .d2 L q u r;
          let QO := surfaceCubes .d2 q O_r;
          let B_r := Absorb.collarBoundary .d2 q O_r;
          let s₁ := (q : ℝ) / R;
          let Z := Outside.nonVoidZone .d2 L q u;
          let β := betaNoRead2D p l q K τ η Z g;
          let V_empty := vEmptyNoRead2D p l q K τ η Z g;
          let γ₂ := fun z => β z + max 0 (Absorb.cubeKinetic .d2 R q g z - C₂ * s₁ ^ 2) +
            D_pos_phys p₁ l₁ q W R g z;
          let p_site := pressure (energy .d2 J) (cutoff .d2 J (8 * b)) m;
          let π_I := Exterior.law hq p l O_r;
          ∃ Φ : Wave .d2 L, nsq Φ = 1 ∧
            nuEmpty2D p l q K τ η Φ ≤ 16 * b ∧
            c * nuBad2D p l q K τ η Φ ≤ 1 / (2 * w) ∧
            c * nuD2D p₁ l₁ q W R Φ ≤ 1 / (2 * w) ∧
            (∑ Q ∈ QO, V_empty Q ≤
              B * b * s₁ ^ 2 * (B_r.card : ℝ) + C_nb * ∑ Q ∈ B_r, min (γ₂ Q) (s₁ ^ 2)) ∧
            (-(R ^ 2 * R ^ Dim.d2.toNat * p_site) * vol .d2 R O_r -
              ξ * vol .d2 R (Finset.univ : Region .d2 L) -
              (a / w + a * nuEmpty2D p l q K τ η Φ + c * nuBad2D p l q K τ η Φ +
                c * nuD2D p₁ l₁ q W R Φ) * s₁ * (QO.card : ℝ) -
              (a / s₁) * (∑ Q ∈ QO, V_empty Q) -
              (c / s₁) * (∑ Q ∈ QO, min (γ₂ Q) (s₁ ^ 2)) ≤
              π_I.mean (fun I => localGrand .d2 R (R ^ 2 * m) I g))

/-! ### Part 7: Complex-Amplitude Physical Interfaces -/

section ComplexAmplitudeInterfaces2D

/-- Complex-valued `t`-`J` wave function `TJConf (Sites d L) → ℂ`, covering all pure states
(and finite ensembles thereof) for complex Hermitian perturbations `H^Z`. -/
abbrev ComplexWave (d : Dim) (L : ℕ) := TJConf (Sites d L) → ℂ

variable {L : ℕ} [NeZero L]

/-- Single-size no-reading expectation on a complex wave function `φ : ComplexWave .d2 L`. -/
def partSingleMean2DC (p l : ℕ) [NeZero p] (φ : ComplexWave .d2 L)
    (F : PartDraw .d2 L p l → (CellIndex .d2 p → Label (Sites .d2 L)) → ℝ) : ℝ :=
  (uniformLaw (PartDraw .d2 L p l)).mean fun P =>
    ∫ ω, partSpinLabelWeight P φ ω * F P ω
      ∂(allMeasure (Sites .d2 L) (CellIndex .d2 p))

lemma partSingleMean2DC_waveToComplex (p l : ℕ) [NeZero p] (f : Wave .d2 L)
    (F : PartDraw .d2 L p l → (CellIndex .d2 p → Label (Sites .d2 L)) → ℝ) :
    partSingleMean2DC p l (waveToComplex f) F = partSingleMean2D p l f F := rfl

/-- 50/50 two-size no-reading mixture expectation on a complex wave function `φ : ComplexWave .d2 L`. -/
def noReadLabelMean2DC (p p₁ l l₁ : ℕ) [NeZero p] [NeZero p₁] (φ : ComplexWave .d2 L)
    (F : NoReadObservable2D L p p₁ l l₁) : ℝ :=
  (1 / 2 : ℝ) * partSingleMean2DC p l φ (fun P ω => F (.small P ω)) +
    (1 / 2 : ℝ) * partSingleMean2DC p₁ l₁ φ (fun P₁ ω₁ => F (.large P₁ ω₁))

lemma noReadLabelMean2DC_waveToComplex (p p₁ l l₁ : ℕ) [NeZero p] [NeZero p₁]
    (f : Wave .d2 L) (F : NoReadObservable2D L p p₁ l l₁) :
    noReadLabelMean2DC p p₁ l l₁ (waveToComplex f) F = noReadLabelMean2D p p₁ l l₁ f F := rfl

/-- Finite Carathéodory sample for the 50/50 two-size no-reading `PartDraw` experiment on a
complex wave function `φ : ComplexWave .d2 L`. -/
structure NoReadSample2DC (p p₁ l l₁ : ℕ) [NeZero p] [NeZero p₁]
    (Z : Region .d2 L) (φ : ComplexWave .d2 L) where
  n : ℕ
  ν : Law (Fin n)
  outcome : Fin n → TwoSizeOutcome L p p₁ l l₁
  positive : ∀ i, 0 < outcomeWeight φ (outcome i)

namespace NoReadSample2DC

variable {p p₁ l l₁ : ℕ} [NeZero p] [NeZero p₁] {Z : Region .d2 L} {φ : ComplexWave .d2 L}
  (X : NoReadSample2DC p p₁ l l₁ Z φ)

def raw (i : Fin X.n) : Pair .d2 L := outcomeRawPair φ (X.outcome i)

def cut (τ : ℝ) (i : Fin X.n) : Pair .d2 L := outcomeTruncPair τ Z φ (X.outcome i)

def avg (F : NoReadObservable2D L p p₁ l l₁) : ℝ := X.ν.mean fun i => F (X.outcome i)

def Exact (F : NoReadObservable2D L p p₁ l l₁) : Prop :=
  X.avg F = noReadLabelMean2DC p p₁ l l₁ φ F

end NoReadSample2DC

/-- Lift a real-wave `NoReadSample2D` directly to a complex-wave `NoReadSample2DC` on `waveToComplex f`. -/
def NoReadSample2D.toComplex {p p₁ l l₁ : ℕ} [NeZero p] [NeZero p₁]
    {Z : Region .d2 L} {f : Wave .d2 L} (X : NoReadSample2D p p₁ l l₁ Z f) :
    NoReadSample2DC p p₁ l l₁ Z (waveToComplex f) :=
  ⟨X.n, X.ν, X.outcome, X.positive⟩

/-- Seven no-reading cube observables on a complex wave function `φ : ComplexWave .d2 L`. -/
def noReadCubeObs2DC {R w : ℝ} {q : ℕ} (p p₁ l l₁ : ℕ) [NeZero p] [NeZero p₁]
    (D : Grid .d2 L q) (K : Cells .d2 L R w) (τ η : ℝ) (Z : Region .d2 L)
    (φ : ComplexWave .d2 L) (a : Sites .d2 L) :
    Fin 7 → NoReadObservable2D L p p₁ l l₁ :=
  ![fun o => Absorb.cubeOcc (outcomeRawPair φ o) D R a,
    fun o =>
      let Ω := outcomeRegion τ Z o
      (outcomeRawPair φ o).localTrace (Outside.lossRegion .d2 L q R w a \ Ω),
    fun o =>
      let Ω := outcomeRegion τ Z o
      Outside.untruncBadCharge K (2 * η) Ω (outcomeRawPair φ o) (enlarged .d2 L q a),
    fun o => K.badCharge η (outcomeTruncPair τ Z φ o) (enlarged .d2 L q a),
    fun o =>
      let Ω := outcomeRegion τ Z o
      Outside.untruncEmptyVolume K (2 * η) Ω (outcomeRawPair φ o) (enlarged .d2 L q a),
    fun o => K.emptyVolume η (outcomeTruncPair τ Z φ o) (enlarged .d2 L q a),
    fun o => min (K.badCharge η (outcomeTruncPair τ Z φ o) (enlarged .d2 L q a))
      (((q : ℝ) / R) ^ 2)]

def NoReadSample2DC.Cubes {R w : ℝ} {q p p₁ l l₁ : ℕ} [NeZero p] [NeZero p₁]
    {Z : Region .d2 L} {φ : ComplexWave .d2 L} (X : NoReadSample2DC p p₁ l l₁ Z φ)
    (D : Grid .d2 L q) (K : Cells .d2 L R w) (τ η : ℝ) : Prop :=
  ∀ a j, X.Exact (noReadCubeObs2DC p p₁ l l₁ D K τ η Z φ a j)

def generalReductionCostObs2DC {p p₁ l l₁ : ℕ} [NeZero p] [NeZero p₁]
    (W : Window) (R μ δ τ : ℝ) (Z : Region .d2 L) (φ : ComplexWave .d2 L)
    (ψ : Sites .d2 L → ℝ) (hψ : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) (I : Region .d2 L) :
    NoReadObservable2D L p p₁ l l₁ :=
  fun o =>
    let t := Absorb.scalePair (outcomeTruncPair τ Z φ o) ψ hψ
    (1 - δ) * t.excess W R μ Iᶜ + (δ / 4) * t.q W R Iᶜ

/-- Small-cell no-reading bad-cell charge `β(Q)` on a complex wave function `φ`. -/
def betaNoRead2DC {R w : ℝ} (p l q : ℕ) [NeZero p] (K : Cells .d2 L R w) (τ η : ℝ)
    (Z : Region .d2 L) (φ : ComplexWave .d2 L) (Q : Sites .d2 L) : ℝ :=
  partSingleMean2DC p l φ fun P ω =>
    Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Z ω)
      (partRawPair P φ ω) (enlarged .d2 L q Q)

/-- Small-cell no-reading empty-cell volume `V_∅(Q)` on a complex wave function `φ`. -/
def vEmptyNoRead2DC {R w : ℝ} (p l q : ℕ) [NeZero p] (K : Cells .d2 L R w) (τ η : ℝ)
    (Z : Region .d2 L) (φ : ComplexWave .d2 L) (Q : Sites .d2 L) : ℝ :=
  partSingleMean2DC p l φ fun P ω =>
    Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Z ω)
      (partRawPair P φ ω) (enlarged .d2 L q Q)

/-- Rescaled `5Q` local kinetic energy `𝒦_Q = R² k_{5Q}(φ)` on a complex wave function `φ`. -/
def cubeKineticC (R : ℝ) (q : ℕ) (φ : ComplexWave .d2 L) (Q : Sites .d2 L) : ℝ :=
  R ^ 2 * kinetic .d2 (Absorb.fiveCube .d2 L q Q) φ

/-- Physical large-cell kinetic excess `D[χ φ]` on a complex wave function `φ`. -/
def D_chiC (p₁ l₁ : ℕ) [NeZero p₁] (W : Window) (R : ℝ)
    (χ : Sites .d2 L → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) (φ : ComplexWave .d2 L) : ℝ :=
  Outside.weightedKinetic .d2 R χ φ -
    partSingleMean2DC p₁ l₁ φ fun P₁ ω₁ =>
      (Absorb.scalePair (partRawPair P₁ φ ω₁) χ hχ).qbar W R Finset.univ

def D_Q_physC (p₁ l₁ q : ℕ) [NeZero p₁] (W : Window) (R : ℝ)
    (φ : ComplexWave .d2 L) (Q : Sites .d2 L) : ℝ :=
  D_chiC p₁ l₁ W R (chiHatQ q Q) (chiHatQ_mem_Icc q Q) φ

def D_pos_physC (p₁ l₁ q : ℕ) [NeZero p₁] (W : Window) (R : ℝ)
    (φ : ComplexWave .d2 L) (Q : Sites .d2 L) : ℝ :=
  max 0 (D_Q_physC p₁ l₁ q W R φ Q)

lemma D_pos_physC_nonneg (p₁ l₁ q : ℕ) [NeZero p₁] (W : Window) (R : ℝ)
    (φ : ComplexWave .d2 L) (Q : Sites .d2 L) :
    0 ≤ D_pos_physC p₁ l₁ q W R φ Q :=
  le_max_left 0 _

def gamma2D_physC {R w : ℝ} (p p₁ l l₁ q : ℕ) [NeZero p] [NeZero p₁] (W : Window)
    (K : Cells .d2 L R w) (τ η C₂ : ℝ) (Z : Region .d2 L) (φ : ComplexWave .d2 L)
    (Q : Sites .d2 L) : ℝ :=
  let s₁ := (q : ℝ) / R
  betaNoRead2DC p l q K τ η Z φ Q +
    max 0 (cubeKineticC R q φ Q - C₂ * s₁ ^ 2) +
    D_pos_physC p₁ l₁ q W R φ Q

/-- Signed fermionic torus translation on complex wave functions (`T_a Φ`). -/
def translateWaveC (a : Sites .d2 L) (Φ : ComplexWave .d2 L) : ComplexWave .d2 L :=
  fun η => (translateGauge a (holes η) : ℂ) * Φ (translateConf a η)

lemma translateWaveC_waveToComplex (a : Sites .d2 L) (f : Wave .d2 L) :
    translateWaveC a (waveToComplex f) = waveToComplex (translateWave a f) := by
  funext η; simp [translateWaveC, translateWave, waveToComplex]

lemma nsq_translateWaveC (a : Sites .d2 L) (Φ : ComplexWave .d2 L) :
    nsq (translateWaveC a Φ) = nsq Φ := by
  unfold nsq translateWaveC
  have hterm : ∀ η : TJConf (Sites .d2 L),
      ‖(translateGauge a (holes η) : ℂ) * Φ (translateConf a η)‖ ^ 2 =
        ‖Φ (translateConf a η)‖ ^ 2 := by
    intro η
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h1 : translateGauge a (holes η) ^ 2 = 1 := by
      rw [sq]; exact translateGauge_sq a (holes η)
    rw [h1, one_mul]
  simp_rw [hterm]
  let e : TJConf (Sites .d2 L) ≃ TJConf (Sites .d2 L) :=
    { toFun := translateConf a
      invFun := translateConf (-a)
      left_inv := fun η => funext fun x => by simp [translateConf]
      right_inv := fun η => funext fun x => by simp [translateConf] }
  exact Fintype.sum_equiv e _ _ fun _ => rfl

lemma ordCost_translateWaveC (a x y : Sites .d2 L) (Φ : ComplexWave .d2 L) :
    ordCost (stdSign (Sites .d2 L)) x y (translateWaveC a Φ) =
      ordCost (stdSign (Sites .d2 L)) (x + a) (y + a) Φ := by
  let e : TJConf (Sites .d2 L) ≃ TJConf (Sites .d2 L) :=
    { toFun := translateConf a
      invFun := translateConf (-a)
      left_inv := fun η => funext fun z => by simp [translateConf]
      right_inv := fun η => funext fun z => by simp [translateConf] }
  unfold ordCost
  refine Fintype.sum_equiv e _ _ fun η => ?_
  have he : e η = translateConf a η := rfl
  rw [he]
  have hx_iff : η x = none ↔ translateConf a η (x + a) = none := by simp [translateConf]
  have hy_iff : η y = none ↔ translateConf a η (y + a) = none := by simp [translateConf]
  by_cases hx : η x = none
  · rw [ite_eq_left hx, ite_eq_left (hx_iff.mp hx)]
    by_cases hy : η y = none
    · rw [ite_eq_left hy, ite_eq_left (hy_iff.mp hy)]
      unfold translateWaveC
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        show translateGauge a (holes η) ^ 2 = 1 by rw [sq]; exact translateGauge_sq a _, one_mul]
    · rw [ite_eq_right hy, ite_eq_right (mt hy_iff.mpr hy)]
      congr 1
      let g₁ := translateGauge a (holes (swapAt x y η))
      let g₀ := translateGauge a (holes η)
      have hg₁ : g₁ * g₁ = 1 := translateGauge_sq a _
      have hg₁C : (g₁ : ℂ) * (g₁ : ℂ) = 1 := by exact_mod_cast hg₁
      have hsign : holeSign (shiftSignRule a) x y η =
          g₁ * g₀ * holeSign (stdSign (Sites .d2 L)) x y η :=
        JointState.pairGauge_holeSign (stdSign (Sites .d2 L)) (shiftSignRule a) hx hy
      have hfac : translateWaveC a Φ (swapAt x y η) -
            holeSign (stdSign (Sites .d2 L)) x y η • translateWaveC a Φ η =
          (g₁ : ℂ) * (Φ (swapAt (x + a) (y + a) (translateConf a η)) -
            holeSign (stdSign (Sites .d2 L)) (x + a) (y + a) (translateConf a η) •
              Φ (translateConf a η)) := by
        unfold translateWaveC
        rw [translateConf_swapAt, holeSign_translateConf, hsign]
        simp only [Complex.real_smul]
        push_cast
        linear_combination
          ((g₀ : ℂ) * (holeSign (stdSign (Sites .d2 L)) x y η : ℂ) * Φ (translateConf a η)) * hg₁C
      rw [hfac, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        show g₁ ^ 2 = 1 by rw [sq]; exact hg₁, one_mul]
  · rw [ite_eq_right hx, ite_eq_right (mt hx_iff.mpr hx)]

lemma siteOccupation_translateWaveC (a x : Sites .d2 L) (Φ : ComplexWave .d2 L) :
    Outside.siteOccupation x (translateWaveC a Φ) = Outside.siteOccupation (x + a) Φ := by
  let e : TJConf (Sites .d2 L) ≃ TJConf (Sites .d2 L) :=
    { toFun := translateConf a
      invFun := translateConf (-a)
      left_inv := fun η => funext fun z => by simp [translateConf]
      right_inv := fun η => funext fun z => by simp [translateConf] }
  unfold Outside.siteOccupation
  refine Fintype.sum_equiv e _ _ fun η => ?_
  have he : e η = translateConf a η := rfl
  rw [he]
  have hx_iff : η x = none ↔ translateConf a η (x + a) = none := by simp [translateConf]
  by_cases hx : η x = none
  · rw [ite_eq_left hx, ite_eq_left (hx_iff.mp hx)]
    unfold translateWaveC
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      show translateGauge a (holes η) ^ 2 = 1 by rw [sq]; exact translateGauge_sq a _, one_mul]
  · rw [ite_eq_right hx, ite_eq_right (mt hx_iff.mpr hx)]

lemma kinetic_translateWaveC (a : Sites .d2 L) (Y : Region .d2 L) (Φ : ComplexWave .d2 L) :
    kinetic .d2 Y (translateWaveC a Φ) = kinetic .d2 (Y.image (· + a)) Φ := by
  unfold kinetic
  have hadj_iff : ∀ x y : Sites .d2 L,
      (torusGraph 2 L).Adj (x + a) (y + a) ↔ (torusGraph 2 L).Adj x y := fun x y => by
    simp only [torusGraph]
    constructor
    · rintro ⟨hne, j, hj | hj⟩
      · refine ⟨fun h => hne (congrArg (· + a) h), j, Or.inl ?_⟩
        funext k
        have hk : y k + a k = x k + a k + (Pi.single j (1 : ZMod L) : Fin 2 → ZMod L) k :=
          congrFun hj k
        change y k = x k + (Pi.single j (1 : ZMod L) : Fin 2 → ZMod L) k
        linear_combination hk
      · refine ⟨fun h => hne (congrArg (· + a) h), j, Or.inr ?_⟩
        funext k
        have hk : x k + a k = y k + a k + (Pi.single j (1 : ZMod L) : Fin 2 → ZMod L) k :=
          congrFun hj k
        change x k = y k + (Pi.single j (1 : ZMod L) : Fin 2 → ZMod L) k
        linear_combination hk
    · rintro ⟨hne, j, hj | hj⟩
      · refine ⟨fun h => hne (by funext k; exact add_right_cancel (congrFun h k)), j, Or.inl ?_⟩
        funext k
        have hk : y k = x k + (Pi.single j (1 : ZMod L) : Fin 2 → ZMod L) k := congrFun hj k
        change y k + a k = x k + a k + (Pi.single j (1 : ZMod L) : Fin 2 → ZMod L) k
        linear_combination hk
      · refine ⟨fun h => hne (by funext k; exact add_right_cancel (congrFun h k)), j, Or.inr ?_⟩
        funext k
        have hk : x k = y k + (Pi.single j (1 : ZMod L) : Fin 2 → ZMod L) k := congrFun hj k
        change x k + a k = y k + a k + (Pi.single j (1 : ZMod L) : Fin 2 → ZMod L) k
        linear_combination hk
  have hmap : bonds .d2 L (Y.image (· + a)) =
      (bonds .d2 L Y).image (fun e => (e.1 + a, e.2 + a)) := by
    ext ⟨u, v⟩
    simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, hadj⟩
      exact ⟨(x, y), ⟨⟨hx, hy⟩, (hadj_iff x y).mp hadj⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hadj⟩, hEq⟩
      cases hEq
      exact ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, (hadj_iff x y).mpr hadj⟩
  rw [hmap, Finset.sum_image]
  · refine Finset.sum_congr rfl fun e _ => ordCost_translateWaveC a e.1 e.2 Φ
  · intro e₁ _ e₂ _ h
    exact Prod.ext (add_right_cancel (congrArg Prod.fst h))
      (add_right_cancel (congrArg Prod.snd h))

def nuEmpty2DC {R w : ℝ} (p l q : ℕ) [NeZero p] (K : Cells .d2 L R w) (τ η : ℝ)
    (Φ : ComplexWave .d2 L) : ℝ :=
  (Outside.unifSiteLaw .d2 L).mean fun a =>
    partSingleMean2DC p l (translateWaveC a Φ) (fun P ω =>
      Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
        (partRawPair P (translateWaveC a Φ) ω) (cube q 0)) / ((q : ℝ) / R) ^ 2

def nuBad2DC {R w : ℝ} (p l q : ℕ) [NeZero p] (K : Cells .d2 L R w) (τ η : ℝ)
    (Φ : ComplexWave .d2 L) : ℝ :=
  (Outside.unifSiteLaw .d2 L).mean fun a =>
    partSingleMean2DC p l (translateWaveC a Φ) (fun P ω =>
      Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
        (partRawPair P (translateWaveC a Φ) ω) (cube q 0)) / ((q : ℝ) / R) ^ 2

def nuD2DC (p₁ l₁ q : ℕ) [NeZero p₁] (W : Window) (R : ℝ) (Φ : ComplexWave .d2 L) : ℝ :=
  (Outside.unifSiteLaw .d2 L).mean fun a =>
    D_pos_physC p₁ l₁ q W R (translateWaveC a Φ) 0 / ((q : ℝ) / R) ^ 2

/-- Complex-amplitude crowded-cell kinetic energy `k_cr(P)` (the paper, §3.1). -/
def partCrowdedKineticC (p l : ℕ) (P : PartDraw .d2 L p l)
    (χ : Sites .d2 L → ℝ) (φ : ComplexWave .d2 L) : ℝ :=
  ∑ J : CellIndex .d2 p,
    let D := partCell P J
    ∑ e ∈ bonds .d2 L D,
      ∑ η : TJConf (Sites .d2 L),
        if 2 ≤ (holes η ∩ D).card ∧ η e.1 = none then
          (if η e.2 = none then χ e.1 ^ 2 * ‖φ η‖ ^ 2
           else (1 / 2 : ℝ) *
             ‖χ e.2 • φ (swapAt e.1 e.2 η) -
               (χ e.1 * holeSign (stdSign (Sites .d2 L)) e.1 e.2 η) • φ η‖ ^ 2)
        else 0

def partDenseKineticC (p l : ℕ) [NeZero p] (P : PartDraw .d2 L p l) (κ : ℝ)
    (χ : Sites .d2 L → ℝ) (φ : ComplexWave .d2 L)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) : ℝ :=
  ∑ J : CellIndex .d2 p,
    let D := partCell P J
    if (ω J).2 ⊆ D ∧ 4 * κ ^ 2 * (D.card : ℝ) < ((ω J).2.card : ℝ) then
      ∑ Y : Finset (Sites .d2 L),
        if (Y ∩ D).card = 0 then
          ∑ e ∈ bonds .d2 L D,
            (1 / 2 : ℝ) *
              ‖(χ e.2 : ℂ) * amp (stdSign (Sites .d2 L)).sgn
                  (partLabelAmp P φ (swapLabelFlip J e.1 e.2 ω)) Y e.2 -
                (χ e.1 : ℂ) * amp (stdSign (Sites .d2 L)).sgn
                  (partLabelAmp P φ ω) Y e.1‖ ^ 2
        else 0
    else 0

def partMeanMC {p l : ℕ} [NeZero p] (P : PartDraw .d2 L p l) (χ : Sites .d2 L → ℝ)
    (φ : ComplexWave .d2 L) (J : CellIndex .d2 p) (Y : Finset (Sites .d2 L))
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) (a : Fin 2) (y : Sites .d2 L) : ℂ :=
  let ωy := Function.update ω J ((ω J).1, insert y (ω J).2)
  let ea : Sites .d2 L := Pi.single a 1
  ((χ (y + ea) : ℂ) * amp (stdSign (Sites .d2 L)).sgn (partLabelAmp P φ ωy) Y (y + ea) +
   (χ (y - ea) : ℂ) * amp (stdSign (Sites .d2 L)).sgn (partLabelAmp P φ ωy) Y (y - ea)) / 2

open Classical in
def partRegularFlipGC (p l b_iso : ℕ) [NeZero p] (P : PartDraw .d2 L p l) (κ : ℝ)
    (χ : Sites .d2 L → ℝ) (φ : ComplexWave .d2 L)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) : ℝ :=
  ∑ J : CellIndex .d2 p,
    let D := partCell P J
    if (ω J).2 ⊆ D ∧ ((ω J).2.card : ℝ) + 1 ≤ 4 * κ ^ 2 * (D.card : ℝ) then
      ∑ Y : Finset (Sites .d2 L),
        if (Y ∩ D).card = 0 then
          ∑ a : Fin 2, ∑ y ∈ D,
            let ea : Sites .d2 L := Pi.single a 1
            if y ∉ (ω J).2 ∧ (y + ea) ∉ (ω J).2 ∧
                partIsolated b_iso P J Y ω y ∧ partIsolated b_iso P J Y ω (y + ea) then
              ‖partMeanMC P χ φ J Y ω a (y + ea) - partMeanMC P χ φ J Y ω a y‖ ^ 2
            else 0
        else 0
    else 0

def partRemainderXMean2DC (p l b_iso : ℕ) [NeZero p] (χ : Sites .d2 L → ℝ)
    (φ : ComplexWave .d2 L) : ℝ :=
  let κ : ℝ := (Real.log (l : ℝ))⁻¹ ^ 3
  (uniformLaw (PartDraw .d2 L p l)).mean fun P =>
    partCrowdedKineticC p l P χ φ +
      ∫ ω, (partDenseKineticC p l P κ χ φ ω + partRegularFlipGC p l b_iso P κ χ φ ω)
        ∂(allMeasure (Sites .d2 L) (CellIndex .d2 p))

lemma partRemainderXMean2DC_nonneg (p l b_iso : ℕ) [NeZero p]
    (χ : Sites .d2 L → ℝ) (φ : ComplexWave .d2 L) :
    0 ≤ partRemainderXMean2DC p l b_iso χ φ := by
  unfold partRemainderXMean2DC Law.mean
  refine Finset.sum_nonneg fun P _ =>
    mul_nonneg ((uniformLaw (PartDraw .d2 L p l)).nonnegative P) ?_
  refine add_nonneg ?_ (integral_nonneg fun ω => add_nonneg ?_ ?_)
  · refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
    split_ifs <;> positivity
  · refine Finset.sum_nonneg fun _ _ => ?_
    dsimp only; split_ifs
    · refine Finset.sum_nonneg fun _ _ => ?_
      split_ifs
      · exact Finset.sum_nonneg fun _ _ => by positivity
      · exact le_rfl
    · exact le_rfl
  · refine Finset.sum_nonneg fun _ _ => ?_
    dsimp only; split_ifs
    · refine Finset.sum_nonneg fun _ _ => ?_
      split_ifs
      · refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
        split_ifs <;> positivity
      · exact le_rfl
    · exact le_rfl

/-- Complex-amplitude partial exterior one-hole amplitude `f_ω(Yhat; x)` for Proposition 5.5. -/
def partExtHoleAmpC {p l : ℕ} [NeZero p] (P : PartDraw .d2 L p l) (I : Region .d2 L)
    (φ : ComplexWave .d2 L) (ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I))
    (Yhat : Finset (Sites .d2 L)) (x : Sites .d2 L) : Cfg (Sites .d2 L) → ℂ :=
  if x ∈ Yhat then 0
  else ((∏ z ∈ Yhat, (stdSign (Sites .d2 L)).sgn z x : ℝ) : ℂ) •
    Wall.partAmpl (partCellOf P) (partExtCells P I) (insert x Yhat) ω
      (holeVec φ (insert x Yhat))

def crudeQ2D_iC {p l : ℕ} [NeZero p] (ς ζ R : ℝ) (kc : ℕ)
    (P : PartDraw .d2 L p l) (I Y : Region .d2 L) (φ : ComplexWave .d2 L) : ℝ :=
  let E := Iᶜ
  let ext := partExtCells P I
  let b' := wideRadius2D ς ζ R I
  let S := Whitney.whitneyKernel .d2 L ς kc E
  let B := Crude.nearSurfaceBonds .d2 L I Y (4 * ζ * R)
  ∑ Yhat : Finset (Sites .d2 L),
    ∫ ω,
      (let χ := extCellSpinor P I ω
       let N := SurfaceTexture.wideBlochDir E b' χ
       ∑ τ : Cfg (Sites .d2 L),
         let G := WeakExchange.directionG WeakExchange.textureCutoff E S N
           (WeakExchange.embedConjSpinor χ (fun x => partExtHoleAmpC P I φ ω Yhat x τ))
         ∑ e ∈ B, ‖G e.1 - G e.2‖ ^ 2)
      ∂(Wall.extLabelMeasure (Sites .d2 L) ext)

def crudeQ2D_iiC {p l : ℕ} [NeZero p] (ς ζ R : ℝ) (kc : ℕ)
    (P : PartDraw .d2 L p l) (I Y : Region .d2 L) (φ : ComplexWave .d2 L) : ℝ :=
  let E := Iᶜ
  let ext := partExtCells P I
  let b' := wideRadius2D ς ζ R I
  ∑ Yhat : Finset (Sites .d2 L),
    ∑ e ∈ Crude.boundaryBondsIn .d2 L I Y,
      if e.1 ∉ Yhat ∧ e.2 ∉ Yhat then
        ∫ ω,
          (let χ := extCellSpinor P I ω
           let N := SurfaceTexture.wideBlochDir E b' χ
           let ξ : Sites .d2 L → Spinor := fun z => WeakExchange.canonicalDirSpinor (N z)
           ∑ τ : Cfg (Sites .d2 L),
             ‖SurfaceTexture.wideTextureT WeakExchange.textureCutoff E ς kc b' χ ξ
                 (fun z => partExtHoleAmpC P I φ ω Yhat z τ) e.2 -
               Wall.tensorSpinAt e.1 (ξ e.2) (partExtHoleAmpC P I φ ω Yhat e.1) τ‖ ^ 2)
          ∂(Wall.extLabelMeasure (Sites .d2 L) ext)
      else if e.2 ∈ Yhat ∧ e.1 ∉ Yhat then
        sqn (holeVec φ (insert e.1 Yhat))
      else if e.1 ∈ Yhat ∧ e.2 ∉ Yhat then
        sqn (holeVec φ (insert e.2 Yhat))
      else 0

def crudeQ2D_iiiC (ζ R : ℝ) (I Y : Region .d2 L) (φ : ComplexWave .d2 L) : ℝ :=
  occupation .d2 (Crude.crudeLayer .d2 I Y (5 * ζ * R)) φ / R ^ 2

def crudeQ2DC {p l : ℕ} [NeZero p] (ς ζ R : ℝ) (kc : ℕ)
    (P : PartDraw .d2 L p l) (I Y : Region .d2 L) (φ : ComplexWave .d2 L) : ℝ :=
  crudeQ2D_iC ς ζ R kc P I Y φ + crudeQ2D_iiC ς ζ R kc P I Y φ + crudeQ2D_iiiC ζ R I Y φ

lemma crudeQ2DC_nonneg {p l : ℕ} [NeZero p] (ς ζ R : ℝ) (kc : ℕ)
    (P : PartDraw .d2 L p l) (I Y : Region .d2 L) (φ : ComplexWave .d2 L) :
    0 ≤ crudeQ2DC ς ζ R kc P I Y φ := by
  unfold crudeQ2DC crudeQ2D_iC crudeQ2D_iiC crudeQ2D_iiiC
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · refine Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => ?_
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
    split_ifs
    · exact integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · exact le_rfl
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (sq_nonneg _)

/-- Complex-wave grid admissibility `D.allowed` (identical support condition on `φ η ≠ 0`). -/
def allowedC {q : ℕ} (D : Grid .d2 L q) (J b : ℝ) (M : ℕ)
    (u : Sites .d2 L → Kind) (φ : ComplexWave .d2 L) : Prop :=
  (∀ η, φ η ≠ 0 → ∀ a ∈ corners .d2 L q, D.fits J b (u a) a (holes η)) ∧
  ∀ a ∈ corners .d2 L q, ¬ (u a).rich →
    ∀ z ∈ corners .d2 L q, near (d := .d2) q M a z → u z ≠ .unread

/-- Complex-wave cube weight `∑_{a ∈ S} (‖φ‖² + ⟨D.occ a⟩_φ)`. -/
def cubeWeightC {q : ℕ} (D : Grid .d2 L q) (J : ℝ)
    (φ : ComplexWave .d2 L) (S : Finset (Sites .d2 L)) : ℝ :=
  ∑ a ∈ S, (nsq φ + ∑ ξ : TJConf (Sites .d2 L), ‖φ ξ‖ ^ 2 * D.occ J a (holes ξ))

/-! #### Exact `waveToComplex` compatibility & real/imaginary decomposition of `surfaceEnergy` -/

lemma nsq_waveToComplex_eq (f : Wave .d2 L) : nsq (waveToComplex f) = nsq f := by
  unfold nsq waveToComplex; simp

lemma occupation_waveToComplex_eq (Y : Region .d2 L) (f : Wave .d2 L) :
    occupation .d2 Y (waveToComplex f) = occupation .d2 Y f := by
  unfold occupation waveToComplex; simp

lemma ordCost_waveToComplex_eq (x y : Sites .d2 L) (f : Wave .d2 L) :
    ordCost (stdSign (Sites .d2 L)) x y (waveToComplex f) =
      ordCost (stdSign (Sites .d2 L)) x y f := by
  unfold ordCost waveToComplex
  refine Finset.sum_congr rfl fun η _ => ?_
  split_ifs
  · simp
  · congr 1
    rw [Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real]
    rfl
  · rfl

lemma kinetic_waveToComplex_eq (Y : Region .d2 L) (f : Wave .d2 L) :
    kinetic .d2 Y (waveToComplex f) = kinetic .d2 Y f := by
  unfold kinetic; exact Finset.sum_congr rfl fun e _ => ordCost_waveToComplex_eq e.1 e.2 f

lemma kineticTouching_waveToComplex_eq (E : Region .d2 L) (f : Wave .d2 L) :
    Outside.kineticTouching .d2 E (waveToComplex f) = Absorb.kineticTouching .d2 E f := by
  unfold Outside.kineticTouching Absorb.kineticTouching
  exact Finset.sum_congr rfl fun e _ => ordCost_waveToComplex_eq e.1 e.2 f

lemma singlets_waveToComplex_eq (Y : Region .d2 L) (f : Wave .d2 L) :
    singlets .d2 Y (waveToComplex f) = singlets .d2 Y f := by
  unfold singlets qf waveToComplex
  congr 1
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun t _ => ?_
  simp [Complex.inner, mul_comm]

lemma surfaceEnergy_waveToComplex_eq (R m : ℝ) (Y : Region .d2 L) (f : Wave .d2 L) :
    surfaceEnergy .d2 R m Y (waveToComplex f) = surfaceEnergy .d2 R m Y f := by
  unfold surfaceEnergy
  rw [kinetic_waveToComplex_eq, occupation_waveToComplex_eq, singlets_waveToComplex_eq]
  unfold nsq waveToComplex
  congr 2; congr 1; congr 1
  exact Finset.sum_congr (by ext x; simp) fun _ _ => by simp

lemma exteriorGrand_waveToComplex_eq (R m : ℝ) (E : Region .d2 L) (f : Wave .d2 L) :
    Outside.exteriorGrand .d2 R m E (waveToComplex f) = Absorb.exteriorGrand .d2 R m E f := by
  unfold Outside.exteriorGrand Absorb.exteriorGrand
  rw [kineticTouching_waveToComplex_eq, singlets_waveToComplex_eq, occupation_waveToComplex_eq]
  unfold nsq waveToComplex
  congr 2; congr 1; congr 1
  exact Finset.sum_congr (by ext x; simp) fun _ _ => by simp

lemma weightedOccupation_waveToComplex_eq (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) :
    Outside.weightedOccupation χ (waveToComplex f) = Absorb.weightedOccupation χ f := by
  unfold Outside.weightedOccupation Absorb.weightedOccupation Outside.siteOccupation
    Absorb.siteOccupation waveToComplex
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1; refine Finset.sum_congr rfl fun η _ => ?_
  split_ifs <;> simp

lemma weightedKinetic_waveToComplex_eq (R : ℝ) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) :
    Outside.weightedKinetic .d2 R χ (waveToComplex f) = Absorb.weightedKinetic .d2 R χ f := by
  unfold Outside.weightedKinetic Absorb.weightedKinetic Outside.weightedOrdCost
    Absorb.weightedOrdCost waveToComplex
  congr 1
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun η _ => ?_
  split_ifs
  · simp
  · congr 1
    rw [Complex.real_smul, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, Complex.norm_real]
    rfl
  · rfl

lemma cubeKineticC_waveToComplex (R : ℝ) (q : ℕ) (f : Wave .d2 L) (Q : Sites .d2 L) :
    cubeKineticC R q (waveToComplex f) Q = Absorb.cubeKinetic .d2 R q f Q := by
  unfold cubeKineticC Absorb.cubeKinetic; rw [kinetic_waveToComplex_eq]

lemma D_chiC_waveToComplex (p₁ l₁ : ℕ) [NeZero p₁] (W : Window) (R : ℝ)
    (χ : Sites .d2 L → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) (f : Wave .d2 L) :
    D_chiC p₁ l₁ W R χ hχ (waveToComplex f) = D_chi p₁ l₁ W R χ hχ f := by
  unfold D_chiC D_chi; rw [weightedKinetic_waveToComplex_eq]; rfl

lemma D_pos_physC_waveToComplex (p₁ l₁ q : ℕ) [NeZero p₁] (W : Window) (R : ℝ)
    (f : Wave .d2 L) (Q : Sites .d2 L) :
    D_pos_physC p₁ l₁ q W R (waveToComplex f) Q = D_pos_phys p₁ l₁ q W R f Q := by
  unfold D_pos_physC D_pos_phys D_Q_physC D_Q_phys; rw [D_chiC_waveToComplex]

lemma partCrowdedKineticC_waveToComplex (p l : ℕ) (P : PartDraw .d2 L p l)
    (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) :
    partCrowdedKineticC p l P χ (waveToComplex f) = partCrowdedKinetic p l P χ f := by
  unfold partCrowdedKineticC partCrowdedKinetic waveToComplex
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun e _ =>
    Finset.sum_congr rfl fun η _ => ?_
  split_ifs
  · simp
  · congr 1
    rw [Complex.real_smul, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, Complex.norm_real]
    rfl
  · rfl

lemma partDenseKineticC_waveToComplex (p l : ℕ) [NeZero p] (P : PartDraw .d2 L p l) (κ : ℝ)
    (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    partDenseKineticC p l P κ χ (waveToComplex f) ω = partDenseKinetic p l P κ χ f ω := rfl

lemma partRegularFlipGC_waveToComplex (p l b_iso : ℕ) [NeZero p] (P : PartDraw .d2 L p l) (κ : ℝ)
    (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    partRegularFlipGC p l b_iso P κ χ (waveToComplex f) ω =
      partRegularFlipG p l b_iso P κ χ f ω := rfl

lemma partRemainderXMean2DC_waveToComplex (p l b_iso : ℕ) [NeZero p]
    (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) :
    partRemainderXMean2DC p l b_iso χ (waveToComplex f) = partRemainderXMean2D p l b_iso χ f := by
  unfold partRemainderXMean2DC partRemainderXMean2D
  refine congrArg (uniformLaw (PartDraw .d2 L p l)).mean (funext fun P => ?_)
  refine congrArg₂ (· + ·) (partCrowdedKineticC_waveToComplex p l P χ f) ?_
  refine congrArg (fun g : (CellIndex .d2 p → Label (Sites .d2 L)) → ℝ =>
      ∫ ω, g ω ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) (funext fun ω => ?_)
  exact congrArg₂ (· + ·) (partDenseKineticC_waveToComplex p l P _ χ f ω)
    (partRegularFlipGC_waveToComplex p l b_iso P _ χ f ω)

lemma crudeQ2DC_waveToComplex {p l : ℕ} [NeZero p] (ς ζ R : ℝ) (kc : ℕ)
    (P : PartDraw .d2 L p l) (I Y : Region .d2 L) (f : Wave .d2 L) :
    crudeQ2DC ς ζ R kc P I Y (waveToComplex f) = crudeQ2D ς ζ R kc P I Y f := by
  unfold crudeQ2DC crudeQ2D crudeQ2D_iC crudeQ2D_i crudeQ2D_iiC crudeQ2D_ii
    crudeQ2D_iiiC crudeQ2D_iii partExtHoleAmpC partExtHoleAmp
  rw [occupation_waveToComplex_eq]

lemma allowedC_waveToComplex_iff {q : ℕ} (D : Grid .d2 L q) (J b : ℝ) (M : ℕ)
    (u : Sites .d2 L → Kind) (f : Wave .d2 L) :
    allowedC D J b M u (waveToComplex f) ↔ D.allowed J b M u f := by
  unfold allowedC Grid.allowed waveToComplex
  simp [Complex.ofReal_eq_zero]

lemma cubeWeightC_waveToComplex {q : ℕ} (D : Grid .d2 L q) (J : ℝ)
    (f : Wave .d2 L) (S : Finset (Sites .d2 L)) :
    cubeWeightC D J (waveToComplex f) S = Absorb.cubeWeight D J f S := by
  unfold cubeWeightC Absorb.cubeWeight
  refine Finset.sum_congr rfl fun a _ => ?_
  refine congrArg₂ (· + ·)
    (by unfold nsq waveToComplex; exact Finset.sum_congr (by ext x; simp) fun _ _ => by simp) ?_
  refine Finset.sum_congr (by ext x; simp) fun ξ _ => ?_; simp [waveToComplex]

/-- Real/imaginary splitting of `nsq` on `ComplexWave`. -/
lemma nsq_complex_eq_re_add_im (φ : ComplexWave .d2 L) :
    nsq φ = nsq (fun η => (φ η).re) + nsq (fun η => (φ η).im) := by
  unfold nsq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

/-- Real/imaginary splitting of the real-symmetric unperturbed `t`-`J` `surfaceEnergy`. -/
lemma surfaceEnergy_complex_eq_re_add_im (R m : ℝ) (Y : Region .d2 L) (φ : ComplexWave .d2 L) :
    surfaceEnergy .d2 R m Y φ =
      surfaceEnergy .d2 R m Y (fun η => (φ η).re) +
      surfaceEnergy .d2 R m Y (fun η => (φ η).im) := by
  have hnorm_split : ∀ z : ℂ, ‖z‖ ^ 2 = ‖z.re‖ ^ 2 + ‖z.im‖ ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  have hkin : kinetic .d2 Y φ =
      kinetic .d2 Y (fun η => (φ η).re) + kinetic .d2 Y (fun η => (φ η).im) := by
    unfold kinetic ordCost
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun η _ => ?_
    split_ifs
    · exact hnorm_split (φ η)
    · rw [hnorm_split]; simp [Complex.real_smul]; ring
    · ring
  have hocc : occupation .d2 Y φ =
      occupation .d2 Y (fun η => (φ η).re) + occupation .d2 Y (fun η => (φ η).im) := by
    unfold occupation
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [hnorm_split]; ring
  have hsing : singlets .d2 Y φ =
      singlets .d2 Y (fun η => (φ η).re) + singlets .d2 Y (fun η => (φ η).im) := by
    unfold singlets qf
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [Complex.inner]; ring
  unfold surfaceEnergy
  rw [hkin, hocc, hsing]
  unfold nsq
  have hnsq_eq : ∀ s : Finset (TJConf (Sites .d2 L)),
      (∑ η ∈ s, ‖φ η‖ ^ 2) = (∑ η ∈ s, ‖(fun η => (φ η).re) η‖ ^ 2) +
        (∑ η ∈ s, ‖(fun η => (φ η).im) η‖ ^ 2) := fun s => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun η _ => hnorm_split (φ η)
  rw [hnsq_eq]
  ring

lemma surfaceEnergy_smul_real (R m c : ℝ) (Y : Region .d2 L) (f : Wave .d2 L) :
    surfaceEnergy .d2 R m Y (fun η => c * f η) = c ^ 2 * surfaceEnergy .d2 R m Y f := by
  have hocc : occupation .d2 Y (fun η => c * f η) = c ^ 2 * occupation .d2 Y f := by
    unfold occupation; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  have hkin : kinetic .d2 Y (fun η => c * f η) = c ^ 2 * kinetic .d2 Y f := by
    unfold kinetic ordCost; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    split_ifs
    · rw [norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
    · dsimp only
      have hfac : ∀ (a b s : ℝ), c * a - s • (c * b) = c * (a - s • b) := fun a b s => by
        simp [smul_eq_mul]; ring
      rw [hfac, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
    · ring
  have hsing : singlets .d2 Y (fun η => c * f η) = c ^ 2 * singlets .d2 Y f := by
    unfold singlets qf
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [mul_assoc, mul_left_comm, mul_comm, sq]
  unfold surfaceEnergy
  rw [hkin, hocc, hsing]
  unfold nsq
  have hnsq_eq : ∀ s : Finset (TJConf (Sites .d2 L)),
      (∑ η ∈ s, ‖(fun η => c * f η) η‖ ^ 2) = c ^ 2 * ∑ η ∈ s, ‖f η‖ ^ 2 := fun s => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun η _ => by
      dsimp only; rw [norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [hnsq_eq]
  ring

/-- Because the unperturbed `t`-`J` Hamiltonian `surfaceEnergy` is real-symmetric, its ground-state
minimum over normalized real waves equals its ground-state minimum over normalized complex waves. -/
lemma isLeast_surfaceEnergy_complex_of_real {R m E₀ : ℝ} {Y : Region .d2 L}
    (hreal : IsLeast
      (Set.image (fun Ψ' : Wave .d2 L => surfaceEnergy .d2 R m Y Ψ')
        {Ψ' : Wave .d2 L | nsq Ψ' = 1}) E₀) :
    IsLeast
      (Set.image (fun Ψ' : ComplexWave .d2 L => surfaceEnergy .d2 R m Y Ψ')
        {Ψ' : ComplexWave .d2 L | nsq Ψ' = 1}) E₀ := by
  obtain ⟨⟨ψ₀, hψ₀_norm, hψ₀_eq⟩, hlb⟩ := hreal
  refine ⟨⟨waveToComplex ψ₀, ?_, ?_⟩, ?_⟩
  · change nsq (waveToComplex ψ₀) = 1
    rwa [nsq_waveToComplex_eq]
  · dsimp only at hψ₀_eq ⊢
    rwa [surfaceEnergy_waveToComplex_eq]
  rintro _ ⟨φ, hφ_norm, rfl⟩
  have hscale : ∀ f : Wave .d2 L, E₀ * nsq f ≤ surfaceEnergy .d2 R m Y f := by
    intro f
    by_cases h0 : nsq f = 0
    · have hf0 : f = 0 := by
        funext η
        have hle : ‖f η‖ ^ 2 ≤ nsq f := by
          unfold nsq
          exact Finset.single_le_sum (f := fun x => ‖f x‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ η)
        have hsq0 : ‖f η‖ ^ 2 = 0 := le_antisymm (h0 ▸ hle) (sq_nonneg _)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      subst hf0
      have h0e : surfaceEnergy .d2 R m Y (0 : Wave .d2 L) = 0 := by
        have h := surfaceEnergy_smul_real R m 0 Y (0 : Wave .d2 L)
        have hfun : (fun η : TJConf (Sites .d2 L) => (0 : ℝ) * (0 : Wave .d2 L) η) = (0 : Wave .d2 L) := by
          funext η; simp
        rw [hfun] at h
        linarith
      rw [h0, mul_zero, h0e]
    · have hpos : 0 < nsq f := lt_of_le_of_ne (nsq_nonneg f) (Ne.symm h0)
      let c : ℝ := (Real.sqrt (nsq f))⁻¹
      have hc_sq : c ^ 2 = (nsq f)⁻¹ := by
        dsimp only [c]; rw [inv_pow, Real.sq_sqrt hpos.le]
      let fn : Wave .d2 L := fun η => c * f η
      have hfn_norm : nsq fn = 1 := by
        have h1 : nsq fn = c ^ 2 * nsq f := by
          unfold fn nsq; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun η _ => ?_
          rw [norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
        rw [h1, hc_sq, inv_mul_cancel₀ hpos.ne']
      have hlb_fn : E₀ ≤ surfaceEnergy .d2 R m Y fn := hlb ⟨fn, hfn_norm, rfl⟩
      rw [surfaceEnergy_smul_real R m c Y f, hc_sq] at hlb_fn
      have hm := mul_le_mul_of_nonneg_right hlb_fn hpos.le
      rw [mul_comm ((nsq f)⁻¹), mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at hm
      exact hm
  dsimp only
  rw [surfaceEnergy_complex_eq_re_add_im]
  have hsum_norm : nsq (fun η => (φ η).re) + nsq (fun η => (φ η).im) = 1 := by
    rw [← nsq_complex_eq_re_add_im]; exact hφ_norm
  have hr := hscale (fun η => (φ η).re)
  have hi := hscale (fun η => (φ η).im)
  calc E₀ = E₀ * 1 := (mul_one E₀).symm
    _ = E₀ * (nsq (fun η => (φ η).re) + nsq (fun η => (φ η).im)) := by rw [hsum_norm]
    _ = E₀ * nsq (fun η => (φ η).re) + E₀ * nsq (fun η => (φ η).im) := by ring
    _ ≤ surfaceEnergy .d2 R m Y (fun η => (φ η).re) +
        surfaceEnergy .d2 R m Y (fun η => (φ η).im) := add_le_add hr hi

/-! #### Complex-amplitude physical statements of Theorem 3.1, Prop. 5.5, Prop. 6.1, Prop. 7.2 -/

/-- **Theorem 3.1 (`h:thm:large`, K:212–235) — complex-amplitude physical statement**. -/
def Theorem_3_1_Physical_Complex (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (c₁ : ℝ), 0 < c₁ →
    ∀ (C_lip : ℝ), 0 < C_lip →
    ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 4 →
      ∃ b₀ : ℕ, 2 ≤ b₀ ∧
      ∀ (b_iso : ℕ), b₀ ≤ b_iso →
        ∀ᶠ R : ℝ in atTop,
          ∀ (n₀ s₀ l q : ℕ), 1 ≤ δ ^ 3 * (n₀ : ℝ) → 1 ≤ l → 1 ≤ q →
            R ^ ((1 : ℝ) / 3 + c₁) ≤ (l : ℝ) → (l : ℝ) ≤ R ^ (1 - c₁) →
            R ≤ (q : ℝ) →
          ∀ (W : Window), W.n = n₀ → W.s = s₀ → W.α = α → W.δ = 1 / 16 →
          ∀ (L : ℕ) [NeZero L], IsEvenTorusSize L → Eq31Pointwise c₁ R n₀ s₀ L →
          ∀ (p : ℕ) [NeZero p], CellParams L p l →
          ∀ (χ : Sites .d2 L → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1),
            (∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ C_lip / (q : ℝ)) →
          ∀ (φ : ComplexWave .d2 L),
            let α₂ : ℝ := 1 / (Real.pi - 1);
            let s₁ := (q : ℝ) / R;
            let suppChi : Region .d2 L := Finset.univ.filter fun x => χ x ≠ 0;
            let n_chi := occupation .d2 (thicken .d2 R suppChi) φ;
            (α₂ - α) * R ^ 2 * partRemainderXMean2DC p l b_iso χ φ -
              C * δ * (Outside.weightedKinetic .d2 R χ φ + Outside.weightedOccupation χ φ +
                s₁⁻¹ ^ 2 * n_chi) ≤
              D_chiC p l W R χ hχ φ

/-- **Proposition 5.5 (`h:prop:crude2`, K:642–650) — complex-amplitude physical statement**
directly usable unchanged on arbitrary complex pure states (and mixed
ensembles via `prop_5_5_physical_complex_ensemble`). -/
def Prop_5_5_Physical_Complex (α c₀ : ℝ) : Prop :=
  α < 1 / (Real.pi - 1) → 0 < c₀ → c₀ ≤ 1 / 100 →
  ∃ ς C : ℝ, 0 < ς ∧ ς ≤ 1 / 4 ∧ 0 < C ∧
    ∀ (w : ℝ), 1 ≤ w →
      let ζ := c₀ / w;
      ∀ (n₀ : ℕ), 1 ≤ n₀ → 1 ≤ ζ ^ 6 * (n₀ : ℝ) →
      ∃ ε : ℝ → ℝ, (∀ R, 0 ≤ ε R) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ R : ℝ in atTop,
        let l := smallCellSide2D R;
        let l₁ := largeCellSide2D R c₀ w;
        ∀ (s₀ q kc : ℕ) (hq : 2 ≤ q), ζ⁻¹ ≤ (q : ℝ) / R →
          (ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ) ∧ ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R) →
        ∀ (W : Window), W.n = n₀ → W.s = s₀ → W.α = α → W.δ = 1 / 16 →
        ∀ (L : ℕ) [NeZero L], IsEvenTorusSize L → q ∣ L → 2 ^ kc ∣ L →
          Eq31Pointwise (1 / 10) R n₀ s₀ L →
        ∀ (p p₁ : ℕ) [NeZero p] [NeZero p₁], CellParams L p l → CellParams L p₁ l₁ →
        ∀ (O : Region .d2 L),
          (∃ S_O ⊆ corners .d2 L q, O = S_O.biUnion (cube q)) →
        ∀ (Q : Sites .d2 L), Q ∈ corners .d2 L q →
        ∀ (φ : ComplexWave .d2 L),
          let s₁ := (q : ℝ) / R;
          (section8JointLaw2D hq p l).mean (fun s =>
            let I := snappedBoundary p l O (shiftSite s.1) s.2
            R ^ 2 * crudeQ2DC ς ζ R kc s.2 I (cube q Q) φ) ≤
            (C / s₁) * ((ζ + ε R) *
              (cubeKineticC R q φ Q + occupation .d2 (Absorb.fiveCube .d2 L q Q) φ) +
              ζ⁻¹ * D_pos_physC p₁ l₁ q W R φ Q)

/-- **Mixed-state ensemble corollary of `Prop_5_5_Physical_Complex`** (complex mixed-state form):
for any finite convex/nonnegative ensemble `∑ k, p_k |φ_k⟩⟨φ_k|` of complex states, the expected
near-surface energy satisfies the exact same Proposition 5.5 bound. -/
lemma prop_5_5_physical_complex_ensemble {L p p₁ l l₁ q kc : ℕ}
    [NeZero L] [NeZero p] [NeZero p₁] {hq : 2 ≤ q}
    {ς ζ R C εR : ℝ} {W : Window} {O : Region .d2 L} {Q : Sites .d2 L}
    {ι : Type*} [Fintype ι] (wt : ι → ℝ) (hwt : ∀ k, 0 ≤ wt k) (φ : ι → ComplexWave .d2 L)
    (hpure : ∀ k,
      let s₁ := (q : ℝ) / R;
      (section8JointLaw2D hq p l).mean (fun s =>
        let I := snappedBoundary p l O (shiftSite s.1) s.2
        R ^ 2 * crudeQ2DC ς ζ R kc s.2 I (cube q Q) (φ k)) ≤
        (C / s₁) * ((ζ + εR) *
          (cubeKineticC R q (φ k) Q + occupation .d2 (Absorb.fiveCube .d2 L q Q) (φ k)) +
          ζ⁻¹ * D_pos_physC p₁ l₁ q W R (φ k) Q)) :
    let s₁ := (q : ℝ) / R;
    (section8JointLaw2D hq p l).mean (fun s =>
      let I := snappedBoundary p l O (shiftSite s.1) s.2
      ∑ k : ι, wt k * (R ^ 2 * crudeQ2DC ς ζ R kc s.2 I (cube q Q) (φ k))) ≤
      (C / s₁) * ((ζ + εR) *
        (∑ k : ι, wt k * (cubeKineticC R q (φ k) Q +
          occupation .d2 (Absorb.fiveCube .d2 L q Q) (φ k))) +
        ζ⁻¹ * ∑ k : ι, wt k * D_pos_physC p₁ l₁ q W R (φ k) Q) := by
  dsimp only
  have hlhs : (section8JointLaw2D hq p l).mean (fun s =>
        ∑ k : ι, wt k * (R ^ 2 * crudeQ2DC ς ζ R kc s.2
          (snappedBoundary p l O (shiftSite s.1) s.2) (cube q Q) (φ k))) =
      ∑ k : ι, wt k * (section8JointLaw2D hq p l).mean (fun s =>
        R ^ 2 * crudeQ2DC ς ζ R kc s.2
          (snappedBoundary p l O (shiftSite s.1) s.2) (cube q Q) (φ k)) := by
    unfold Law.mean
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [hlhs]
  calc ∑ k : ι, wt k * (section8JointLaw2D hq p l).mean (fun s =>
          R ^ 2 * crudeQ2DC ς ζ R kc s.2
            (snappedBoundary p l O (shiftSite s.1) s.2) (cube q Q) (φ k))
      ≤ ∑ k : ι, wt k * ((C / ((q : ℝ) / R)) * ((ζ + εR) *
          (cubeKineticC R q (φ k) Q + occupation .d2 (Absorb.fiveCube .d2 L q Q) (φ k)) +
          ζ⁻¹ * D_pos_physC p₁ l₁ q W R (φ k) Q)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpure k) (hwt k)
    _ = (C / ((q : ℝ) / R)) * ((ζ + εR) *
          (∑ k : ι, wt k * (cubeKineticC R q (φ k) Q +
            occupation .d2 (Absorb.fiveCube .d2 L q Q) (φ k))) +
          ζ⁻¹ * ∑ k : ι, wt k * D_pos_physC p₁ l₁ q W R (φ k) Q) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring

/-- **Proposition 6.1 (`h:prop:G2`, K:680–696) — complex-amplitude general joining statement**
with exact quantifier dependencies (`C₁` after `C₂`, upper bound `S` before `∀ᶠ R`). -/
def Prop_6_1_General_Complex (α c₀ : ℝ) : Prop :=
  ∃ C₂_floor : ℝ, 1 ≤ C₂_floor ∧
    ∀ (C₂ : ℝ), C₂_floor ≤ C₂ →
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧
    ∀ (w : ℝ), C₁ ≤ w →
    ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ (η : ℝ), 0 < η → η ≤ η₀ →
    ∃ Cw δμ : ℝ, 1000 * w ≤ Cw ∧ 0 < δμ ∧
    ∀ (n₀ : ℕ), Cw ≤ (n₀ : ℝ) →
    ∀ (τ : ℝ), 0 < τ →
    ∀ (S : ℝ), Cw ≤ S →
    ∀ᶠ R : ℝ in atTop,
      let l := smallCellSide2D R;
      let l₁ := largeCellSide2D R c₀ w;
      ∀ (s₀ q : ℕ) (hq : 2 ≤ q), (q : ℝ) / R ∈ Set.Icc Cw S →
      ∀ (W : Window), W.n = n₀ → W.s = s₀ → W.α = α → W.δ = 1 / 16 →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
        Eq31Pointwise (1 / 10) R n₀ s₀ L →
      ∀ (K : Cells .d2 L R w), K.k ∣ q → K.offset = 0 →
      ∀ (p p₁ : ℕ) [NeZero p] [NeZero p₁], CellParams L p l → CellParams L p₁ l₁ →
      ∀ (O : Region .d2 L),
        (∃ S_O ⊆ corners .d2 L q, O = S_O.biUnion (cube q)) →
        let π_I := Exterior.law hq p l O;
        SurfaceLaw .d2 R w 10 q O π_I →
      ∀ (m p_L ε : ℝ), |R ^ 2 * m - kappaConst .d2| ≤ δμ → p_L ≤ 1 / w ^ 2 → 0 ≤ ε → ε ≤ 1 →
      IsLeast
        (Set.image (fun Ψ' : ComplexWave .d2 L => surfaceEnergy .d2 R (R ^ 2 * m) Finset.univ Ψ')
          {Ψ' : ComplexWave .d2 L | nsq Ψ' = 1})
        ((-p_L) * vol .d2 R (Finset.univ : Region .d2 L)) →
      ∀ (Ψ Φ : ComplexWave .d2 L), nsq Ψ = 1 → nsq Φ = 1 →
        surfaceEnergy .d2 R (R ^ 2 * m) Finset.univ Φ ≤
          (-p_L + ε) * vol .d2 R (Finset.univ : Region .d2 L) →
        let QO := surfaceCubes .d2 q O;
        let s₁ := (q : ℝ) / R;
        let γ₂ := gamma2D_physC p p₁ l l₁ q W K τ η C₂ Finset.univ Ψ;
        (-p_L) * π_I.mean (fun I => vol .d2 R I) -
          ε * vol .d2 R (Finset.univ : Region .d2 L) -
          (C₁ / w + C₁ * nuEmpty2DC p l q K τ η Φ + Cw * nuBad2DC p l q K τ η Φ +
            Cw * nuD2DC p₁ l₁ q W R Φ) * s₁ * (QO.card : ℝ) -
          (C₁ / s₁) * (∑ Q ∈ QO, vEmptyNoRead2DC p l q K τ η Finset.univ Ψ Q) -
          (Cw / s₁) * (∑ Q ∈ QO, min (γ₂ Q) (s₁ ^ 2)) ≤
        π_I.mean (fun I => surfaceEnergy .d2 R (R ^ 2 * m) I Ψ)

/-- **Proposition 7.2 (`prop:reduction2`, K:786–798) — complex-amplitude general reduction statement**. -/
def Prop_7_2_General_Complex (α c₀ : ℝ) : Prop :=
  ∃ C_red1 C_red2 C_red3 c_D : ℝ,
    0 ≤ C_red1 ∧ 0 ≤ C_red2 ∧ 0 ≤ C_red3 ∧ 0 < c_D ∧
    ∀ (b : ℝ), 0 < b → b < 1 / 8 →
    ∀ (w : ℝ), 1 ≤ w →
    ∀ (η : ℝ), 0 < η →
    ∀ (M : ℕ), 20 ≤ M →
    ∀ (S : ℝ), 1000 * w ≤ S →
    ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
    ∃ (n₀ : ℕ) (τ₀ : ℝ), 1 ≤ n₀ ∧ 1 ≤ δ ^ 3 * (n₀ : ℝ) ∧ 0 < τ₀ ∧ τ₀ ≤ δ ∧
    ∀ (n : ℕ), n₀ ≤ n →
    ∀ (τ : ℝ), 0 < τ → τ ≤ τ₀ →
    ∀ (s₀ : ℝ → ℕ), Eq31Scales (1 / 10) n s₀ →
    ∀ᶠ R : ℝ in atTop,
      let l := smallCellSide2D R;
      let l₁ := largeCellSide2D R c₀ w;
      ∀ {J m : ℝ}, 0 < J → R = polaronR .d2 (4 / J) →
        |R ^ 2 * m - kappaConst .d2| ≤ δ →
      ∀ (q : ℕ) (hq : 2 ≤ q), (q : ℝ) / R ∈ Set.Icc (1000 * w) S →
        NoReadGeometry2D R w q l l₁ →
      ∀ (W : Window), W.n = n → W.s = s₀ R → W.α = α → W.δ = 1 / 16 →
      ∀ (ξ : ℝ), 0 < ξ →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      ∀ (D : Grid .d2 L q) (K : Cells .d2 L R w), K.k ∣ q → K.offset = 0 →
      ∀ (p p₁ : ℕ) [NeZero p] [NeZero p₁], CellParams L p l → CellParams L p₁ l₁ →
      ∀ (u : Sites .d2 L → Kind) (φ : ComplexWave .d2 L),
        allowedC D J b M u φ → nsq φ = 1 →
      ∀ (O : Region .d2 L) (π_I : Law (Region .d2 L)),
        ((O = ∅ ∧ ∀ I, 0 < π_I.weight I → I = ∅) ∨
          (π_I = Exterior.law hq p l O ∧ ∃ S_O ⊆ corners .d2 L q, O = S_O.biUnion (cube q))) →
        SurfaceLaw .d2 R w 10 q O π_I →
        (∀ Q ∈ Absorb.collarBoundary .d2 q O, u Q = .full) →
      ∀ (ψ ψt : Sites .d2 L → ℝ) (hψ : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1),
        (∀ x, ψt x ∈ Set.Icc (0 : ℝ) 1) →
        (∀ x, ψ x ^ 2 + ψt x ^ 2 = 1) →
        (∀ x y, (torusGraph 2 L).Adj x y → |ψ x - ψ y| ≤ 4 / (q : ℝ)) →
        (∀ x y, (torusGraph 2 L).Adj x y → |ψt x - ψt y| ≤ 4 / (q : ℝ)) →
        (∀ I, 0 < π_I.weight I → ∀ x, ψt x ≠ 0 → x ∈ Iᶜ) →
      ∀ (A S₁ S₂ S₃ : Finset (Sites .d2 L)),
        A ⊆ corners .d2 L q →
        (∀ Q ∈ A, ∀ x ∈ Absorb.fiveCube .d2 L q Q,
          (∀ I, 0 < π_I.weight I → x ∈ Iᶜ) ∧ ψ x = 1) →
        (∀ Q ∈ corners .d2 L q, u Q ≠ .void →
          (∃ I, 0 < π_I.weight I ∧ (enlarged .d2 L q Q ∩ Iᶜ).Nonempty) → Q ∈ S₁) →
        (let φSq : Sites .d2 L → ℝ := fun x => π_I.mean (fun I => if x ∈ Iᶜ then 1 else 0);
         ∀ Q ∈ corners .d2 L q,
          (∃ x ∈ enlarged .d2 L q Q, ∃ y, (torusGraph 2 L).Adj x y ∧
            (φSq x ≠ φSq y ∨ ψ x ≠ ψ y)) → Q ∈ S₂) →
        (∀ Q ∈ A, neighborhood .d2 q 2 Q ⊆ S₃) →
      ∀ (X : NoReadSample2DC p p₁ l l₁ (Outside.nonVoidZone .d2 L q u) φ),
        let s₁ := (q : ℝ) / R;
        let μ := Balanced.balancedMu .d2 R n (s₀ R);
        X.Cubes D K τ η →
        (∀ I, 0 < π_I.weight I →
          X.Exact (generalReductionCostObs2DC W R μ δ τ (Outside.nonVoidZone .d2 L q u) φ ψ hψ I)) →
        π_I.mean (fun I => X.ν.mean (fun σ =>
            (1 - δ) * (Absorb.scalePair (X.cut τ σ) ψ hψ).excess W R μ Iᶜ +
            (δ / 4) * (Absorb.scalePair (X.cut τ σ) ψ hψ).q W R Iᶜ)) +
          Outside.weightedKinetic .d2 R ψt φ -
          (R ^ 2 * m) * Outside.weightedOccupation ψt φ +
          c_D * ∑ Q ∈ A, D_pos_physC p₁ l₁ q W R φ Q -
          C_red1 * δ * s₁ ^ 2 * cubeWeightC D J φ S₁ -
          C_red2 * cubeWeightC D J φ S₂ -
          C_red3 * cubeWeightC D J φ S₃ -
          ξ * vol .d2 R (Finset.univ : Region .d2 L) ≤
        π_I.mean (fun I => Outside.exteriorGrand .d2 R (R ^ 2 * m) Iᶜ φ)

/-! #### Exact restriction theorems: every `*_Complex` interface implies its real `Wave` counterpart -/

theorem theorem_3_1_physical_of_complex {α : ℝ}
    (h : Theorem_3_1_Physical_Complex α) : Theorem_3_1_Physical α := by
  obtain ⟨C, hC, hAll⟩ := h
  refine ⟨C, hC, fun c₁ hc₁ C_lip hClip δ hδ hδ4 => ?_⟩
  obtain ⟨b₀, hb₀, hB⟩ := hAll c₁ hc₁ C_lip hClip δ hδ hδ4
  refine ⟨b₀, hb₀, fun b_iso hb => ?_⟩
  filter_upwards [hB b_iso hb] with R hR
  intro n₀ s₀ l q hn₀ hl hq hl1 hl2 hqR W hWn hWs hWα hWδ L _ hEven heq31 p _ hp χ hχ hlip f
  have h0 := hR n₀ s₀ l q hn₀ hl hq hl1 hl2 hqR W hWn hWs hWα hWδ L hEven heq31 p hp χ hχ hlip
    (waveToComplex f)
  dsimp only at h0 ⊢
  rwa [partRemainderXMean2DC_waveToComplex, weightedKinetic_waveToComplex_eq,
    weightedOccupation_waveToComplex_eq, occupation_waveToComplex_eq, D_chiC_waveToComplex] at h0

theorem prop_5_5_physical_of_complex {α c₀ : ℝ}
    (h : Prop_5_5_Physical_Complex α c₀) : Prop_5_5_Physical α c₀ := by
  intro hα hc₀ hc₀1
  obtain ⟨ς, C, hς, hς4, hC, hAll⟩ := h hα hc₀ hc₀1
  refine ⟨ς, C, hς, hς4, hC, fun w hw n₀ hn₀ hζn => ?_⟩
  obtain ⟨ε, hε_nn, hε_lim, hEv⟩ := hAll w hw n₀ hn₀ hζn
  refine ⟨ε, hε_nn, hε_lim, ?_⟩
  filter_upwards [hEv] with R hR
  intro l l₁ s₀ q kc hq hqζ hkc W hWn hWs hWα hWδ L _ hEven hqL hkcL heq31 p p₁ _ _ hp hp₁ O hO Q hQ f
  have h0 := hR s₀ q kc hq hqζ hkc W hWn hWs hWα hWδ L hEven hqL hkcL heq31 p p₁ hp hp₁ O hO Q hQ
    (waveToComplex f)
  dsimp only at h0 ⊢
  simp_rw [crudeQ2DC_waveToComplex, cubeKineticC_waveToComplex, occupation_waveToComplex_eq,
    D_pos_physC_waveToComplex] at h0
  exact h0

set_option maxHeartbeats 400000 in
theorem prop_6_1_general_of_complex {α c₀ : ℝ}
    (h : Prop_6_1_General_Complex α c₀) : Prop_6_1_General α c₀ := by
  obtain ⟨C₂_floor, hC₂f, hAll⟩ := h
  refine ⟨C₂_floor, hC₂f, fun C₂ hC₂ => ?_⟩
  obtain ⟨C₁, hC₁, hW⟩ := hAll C₂ hC₂
  refine ⟨C₁, hC₁, fun w hw => ?_⟩
  obtain ⟨η₀, hη₀, hEta⟩ := hW w hw
  refine ⟨η₀, hη₀, fun η hη hηle => ?_⟩
  obtain ⟨Cw, δμ, hCw, hδμ, hN⟩ := hEta η hη hηle
  refine ⟨Cw, δμ, hCw, hδμ, fun n₀ hn₀ τ hτ S hS => ?_⟩
  filter_upwards [hN n₀ hn₀ τ hτ S hS] with R hR
  intro l l₁ s₀ q hq hqIcc W hWn hWs hWα hWδ
  filter_upwards [hR s₀ q hq hqIcc W hWn hWs hWα hWδ] with L hL
  intro _ hEven hqL heq31 K hk hk0 p p₁ _ _ hp hp₁ O hO π_I hsurf m p_L ε hm hpL hε0 hε1 hleast
    Ψ Φ hΨ hΦ hΦE
  have h0 := hL hEven hqL heq31 K hk hk0 p p₁ hp hp₁ O hO hsurf m p_L ε hm hpL hε0 hε1
    (isLeast_surfaceEnergy_complex_of_real hleast)
    (waveToComplex Ψ) (waveToComplex Φ)
    (by rwa [nsq_waveToComplex_eq]) (by rwa [nsq_waveToComplex_eq])
    (by rwa [surfaceEnergy_waveToComplex_eq])
  have hnuE : nuEmpty2DC p l q K τ η (waveToComplex Φ) = nuEmpty2D p l q K τ η Φ :=
    congrArg (Outside.unifSiteLaw .d2 L).mean (funext fun a => by
      rw [translateWaveC_waveToComplex]; rfl)
  have hnuB : nuBad2DC p l q K τ η (waveToComplex Φ) = nuBad2D p l q K τ η Φ :=
    congrArg (Outside.unifSiteLaw .d2 L).mean (funext fun a => by
      rw [translateWaveC_waveToComplex]; rfl)
  have hnuD : nuD2DC p₁ l₁ q W R (waveToComplex Φ) = nuD2D p₁ l₁ q W R Φ :=
    congrArg (Outside.unifSiteLaw .d2 L).mean (funext fun a => by
      rw [translateWaveC_waveToComplex, D_pos_physC_waveToComplex])
  have hvE : ∀ Q, vEmptyNoRead2DC p l q K τ η Finset.univ (waveToComplex Ψ) Q =
      vEmptyNoRead2D p l q K τ η Finset.univ Ψ Q := fun _ => rfl
  have hgam : ∀ Q, gamma2D_physC p p₁ l l₁ q W K τ η C₂ Finset.univ (waveToComplex Ψ) Q =
      gamma2D_phys p p₁ l l₁ q W K τ η C₂ Finset.univ Ψ Q := fun Q => by
    unfold gamma2D_physC gamma2D_phys
    rw [cubeKineticC_waveToComplex, D_pos_physC_waveToComplex]; rfl
  dsimp only [l, l₁] at hnuE hnuB hnuD hvE hgam h0 ⊢
  rw [hnuE, hnuB, hnuD] at h0
  simp_rw [hvE, hgam, surfaceEnergy_waveToComplex_eq] at h0
  exact h0

theorem prop_7_2_general_of_complex {α c₀ : ℝ}
    (h : Prop_7_2_General_Complex α c₀) : Prop_7_2_General α c₀ := by
  obtain ⟨C₁, C₂, C₃, c_D, h1, h2, h3, hD, hAll⟩ := h
  refine ⟨C₁, C₂, C₃, c_D, h1, h2, h3, hD, fun b hb hb8 w hw η hη M hM S hS δ hδ hδ2 => ?_⟩
  obtain ⟨n₀, τ₀, hn₀, hnδ, hτ₀, hτδ, hN⟩ := hAll b hb hb8 w hw η hη M hM S hS δ hδ hδ2
  refine ⟨n₀, τ₀, hn₀, hnδ, hτ₀, hτδ, fun n hn τ hτ hτle s₀ hs₀ => ?_⟩
  filter_upwards [hN n hn τ hτ hτle s₀ hs₀] with R hR
  intro l l₁ J m hJ hRJ hm q hq hqIcc hgeo W hWn hWs hWα hWδ ξ hξ
  filter_upwards [hR hJ hRJ hm q hq hqIcc hgeo W hWn hWs hWα hWδ ξ hξ] with L hL
  intro _ hEven D K hk hk0 p p₁ _ _ hp hp₁ u f hall hunit O π_I hπ hsurf hfull
    ψ ψt hψ hψt hsq hψl hψtl hsupp A S₁ S₂ S₃ hA hA5 hS₁ hS₂ hS₃ X s₁ μ hCubes hExact
  have h0 := hL hEven D K hk hk0 p p₁ hp hp₁ u (waveToComplex f)
    ((allowedC_waveToComplex_iff D J b M u f).mpr hall) (by rwa [nsq_waveToComplex_eq])
    O π_I hπ hsurf hfull ψ ψt hψ hψt hsq hψl hψtl hsupp A S₁ S₂ S₃ hA hA5 hS₁ hS₂ hS₃
    X.toComplex hCubes hExact
  simp_rw [weightedKinetic_waveToComplex_eq, weightedOccupation_waveToComplex_eq,
    D_pos_physC_waveToComplex, cubeWeightC_waveToComplex, exteriorGrand_waveToComplex_eq] at h0
  exact h0

end ComplexAmplitudeInterfaces2D

end SquareTJ.Statements2D
