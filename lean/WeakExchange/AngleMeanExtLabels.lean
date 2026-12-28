-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.DirectionBonds
public import WeakExchange.SeparateDirection
public import WeakExchange.SpinWallsSurface
public import WeakExchange.WallEnsemble
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.AngleMean

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory Whitney
open scoped BigOperators Matrix ComplexConjugate

/-! ## Section 1: Two-cell spin-angle estimate for partial exterior labels (`ExtLabel`) -/

section ExtTwoCell

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

omit [Fintype V] [DecidableEq V] in
private lemma measurable_angle_dir_pair :
    Measurable (fun q : Label V × Label V => angle (dirVec q.1.1) (dirVec q.2.1)) := by
  have heq : (fun q : Label V × Label V => angle (dirVec q.1.1) (dirVec q.2.1)) =
      fun q => 1 - ‖conj (dirVec q.1.1 0) * dirVec q.2.1 0 +
        conj (dirVec q.1.1 1) * dirVec q.2.1 1‖ ^ 2 := by
    funext q
    simp [angle, ip, dotProduct, Fin.sum_univ_two]
  rw [heq]
  have hc1 (j : Fin 2) : Measurable (fun q : Label V × Label V => dirVec q.1.1 j) :=
    ((measurable_pi_apply j).comp measurable_dirVec).comp (measurable_fst.comp measurable_fst)
  have hc2 (j : Fin 2) : Measurable (fun q : Label V × Label V => dirVec q.2.1 j) :=
    ((measurable_pi_apply j).comp measurable_dirVec).comp (measurable_fst.comp measurable_snd)
  exact measurable_const.sub
    ((((Complex.continuous_conj.measurable.comp (hc1 0)).mul (hc2 0)).add
      ((Complex.continuous_conj.measurable.comp (hc1 1)).mul (hc2 1))).norm.pow_const 2)

/-- Equation (10.3) for partial exterior label amplitudes `Wall.partAmpl`:
integrating `‖n_{ω(i₀)} - n_{ω(i₁)}‖² ‖f_ω(X)‖²` over `Wall.extLabelMeasure V extCells`
marginalizes all other exterior cells and leaves the two-cell angle estimate on `i₀, i₁`. -/
theorem partAmpl_blochDir_sub_sq_integral_le
    (cell : V → ι) (extCells : Finset ι) (X : Finset V) (Ψ : Cfg V → ℂ)
    (i₀ i₁ : ↥extCells) {m : ℕ} (hm1 : 1 ≤ m) :
    let A₀ := cellSites cell X i₀.1
    let A₁ := cellSites cell X i₁.1
    Integrable (fun ω : Wall.ExtLabel V extCells =>
      ‖blochDir (dirVec (ω i₀).1) - blochDir (dirVec (ω i₁).1)‖ ^ 2 *
        sqn (Wall.partAmpl cell extCells X ω Ψ))
      (Wall.extLabelMeasure V extCells) ∧
    ∫ ω : Wall.ExtLabel V extCells,
      ‖blochDir (dirVec (ω i₀).1) - blochDir (dirVec (ω i₁).1)‖ ^ 2 *
        sqn (Wall.partAmpl cell extCells X ω Ψ)
      ∂Wall.extLabelMeasure V extCells ≤
      if i₀.1 = i₁.1 then 0
      else (16 / (m : ℝ)) * sqn Ψ +
        (80 / (m : ℝ) ^ 2) * pairSum (A₀ ∪ A₁) Ψ +
        (if A₀.card < m ∨ A₁.card < m then 4 * sqn Ψ else 0) := by
  intro A₀ A₁
  by_cases hii : i₀.1 = i₁.1
  · have heq_sub : i₀ = i₁ := Subtype.ext hii
    subst heq_sub
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, ↓reduceIte, integral_zero, le_rfl]
    exact ⟨integrable_const 0, trivial⟩
  · rw [ite_eq_right hii]
    have hne : i₀ ≠ i₁ := fun h => hii (congrArg Subtype.val h)
    have hd : Disjoint A₀ A₁ := Wall.cellSites_disjoint_of_ne cell X hii
    have hunit : ∀ z : Dir, ∑ j : Fin 2, ‖dirVec z j‖ ^ 2 = 1 := fun z => by
      simpa only [Fin.sum_univ_two, Complex.normSq_eq_norm_sq] using dirVec_normSq z
    let ρ : Label V → Label V → Cfg V → ℂ := fun p p' σ =>
      ((Real.sqrt (4 * angle (dirVec p.1) (dirVec p'.1)) : ℝ) : ℂ) *
        (cellVec A₀ p σ * cellVec A₁ p' σ)
    have hρ_meas : ∀ σ : Cfg V, Measurable (fun q : Label V × Label V => ρ q.1 q.2 σ) := by
      intro σ
      have hsc : Measurable (fun q : Label V × Label V =>
          ((Real.sqrt (4 * angle (dirVec q.1.1) (dirVec q.2.1)) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          (Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_angle_dir_pair))
      exact hsc.mul
        (((measurable_cellVec_label A₀ σ).comp measurable_fst).mul
          ((measurable_cellVec_label A₁ σ).comp measurable_snd))
    obtain ⟨MA₀, hMA₀0, hMA₀⟩ := cellVec_bounded A₀
    obtain ⟨MA₁, hMA₁0, hMA₁⟩ := cellVec_bounded A₁
    have hρ_bd : ∃ M : ℝ, ∀ p p' σ, ‖ρ p p' σ‖ ≤ M := by
      refine ⟨2 * (MA₀ * MA₁), fun p p' σ => ?_⟩
      dsimp only [ρ]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hang1 : angle (dirVec p.1) (dirVec p'.1) ≤ 1 := by
        unfold angle; nlinarith [sq_nonneg ‖ip (dirVec p.1) (dirVec p'.1)‖]
      have hsqrt_le : Real.sqrt (4 * angle (dirVec p.1) (dirVec p'.1)) ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by linarith)
      exact mul_le_mul hsqrt_le
        (mul_le_mul (hMA₀ p σ) (hMA₁ p' σ) (norm_nonneg _) hMA₀0)
        (by positivity) zero_le_two
    have hT₀ : ∀ k : ↥extCells, k ≠ i₀ → k ≠ i₁ →
        Disjoint (cellSites cell X k.1) (A₀ ∪ A₁) := by
      intro k hk₀ hk₁
      rw [Finset.disjoint_union_right]
      exact ⟨Wall.cellSites_disjoint_of_ne cell X (fun h => hk₀ (Subtype.ext h)),
        Wall.cellSites_disjoint_of_ne cell X (fun h => hk₁ (Subtype.ext h))⟩
    have htwo := Wall.integral_ext_two_cells cell extCells X (A₀ ∪ A₁) i₀ i₁ hne hT₀
      Ψ ρ hρ_meas hρ_bd (fun _ _ => True) MeasurableSet.univ
    simp only [ite_true] at htwo
    let S := ((Finset.univ : Finset ↥extCells).erase i₀).erase i₁
    have hT_eq : (A₀ ∪ A₁) ∪ S.biUnion (fun k => cellSites cell X k.1) =
        Wall.extSpinSites cell extCells X := by
      rw [Wall.extSpinSites_eq_biUnion]
      have hins : insert i₀ (insert i₁ S) = (Finset.univ : Finset ↥extCells) := by
        dsimp only [S]
        rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
          Finset.insert_erase (Finset.mem_univ i₀)]
      rw [← hins, Finset.biUnion_insert, Finset.biUnion_insert, ← Finset.union_assoc]
    have hpoint_ω : (fun ω : Wall.ExtLabel V extCells =>
        partNorm ((A₀ ∪ A₁) ∪ S.biUnion (fun k => cellSites cell X k.1))
          (fun σ => ρ (ω i₀) (ω i₁) σ *
            ∏ k ∈ S, cellVec (cellSites cell X k.1) (ω k) σ) Ψ) =
        fun ω : Wall.ExtLabel V extCells =>
          ‖blochDir (dirVec (ω i₀).1) - blochDir (dirVec (ω i₁).1)‖ ^ 2 *
            sqn (Wall.partAmpl cell extCells X ω Ψ) := by
      funext ω
      rw [hT_eq]
      let c : ℝ := Real.sqrt (4 * angle (dirVec (ω i₀).1) (dirVec (ω i₁).1))
      have hc_sq : c ^ 2 = ‖blochDir (dirVec (ω i₀).1) - blochDir (dirVec (ω i₁).1)‖ ^ 2 := by
        dsimp only [c]
        have hang0 : 0 ≤ 4 * angle (dirVec (ω i₀).1) (dirVec (ω i₁).1) :=
          mul_nonneg (by norm_num) (angle_dir_nonneg _ _ (dirVec_unit _) (dirVec_unit _))
        rw [Real.sq_sqrt hang0, norm_blochDir_sub_sq_eq_four_mul_angle (hunit _) (hunit _)]
      have hprod_eq : (fun σ : Cfg V =>
          ρ (ω i₀) (ω i₁) σ * ∏ k ∈ S, cellVec (cellSites cell X k.1) (ω k) σ) =
          fun σ => (c : ℂ) * Wall.extProdVec cell extCells X ω σ := by
        funext σ
        dsimp only [ρ, c, A₀, A₁, S, Wall.extProdVec]
        rw [mul_assoc]
        congr 1
        have hi_mem : i₁ ∈ (Finset.univ : Finset ↥extCells).erase i₀ :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩
        rw [← Finset.mul_prod_erase (Finset.univ : Finset ↥extCells)
            (fun k => cellVec (cellSites cell X k.1) (ω k) σ) (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase ((Finset.univ : Finset ↥extCells).erase i₀)
            (fun k => cellVec (cellSites cell X k.1) (ω k) σ) hi_mem,
          ← mul_assoc]
      rw [hprod_eq, partNorm_smul_fun, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), hc_sq, Wall.sqn_partAmpl]
    have hpoint_p : (fun p : Label V × Label V => partNorm (A₀ ∪ A₁) (ρ p.1 p.2) Ψ) =
        fun p : Label V × Label V =>
          ‖blochDir (dirVec p.1.1) - blochDir (dirVec p.2.1)‖ ^ 2 *
            partNorm (A₀ ∪ A₁) (fun σ => cellVec A₀ p.1 σ * cellVec A₁ p.2 σ) Ψ := by
      funext p
      dsimp only [ρ]
      rw [partNorm_smul_fun, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (mul_nonneg (by norm_num)
          (angle_dir_nonneg _ _ (dirVec_unit _) (dirVec_unit _))),
        norm_blochDir_sub_sq_eq_four_mul_angle (hunit _) (hunit _)]
    change Integrable (fun ω => partNorm ((A₀ ∪ A₁) ∪ S.biUnion _) _ Ψ) _ ∧ _ at htwo
    rw [hpoint_ω, hpoint_p] at htwo
    exact ⟨htwo.1, htwo.2.le.trans (two_cell_blochDir_sub_sq_integral_le hd hm1 Ψ)⟩

end ExtTwoCell

/-! ## Section 2: Actual exterior-label texture, Whitney, and angle bond functionals -/

section ActualBondFields

variable {d : Dim} {L : ℕ} [NeZero L]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Exterior-label spinor field `χ_ω(x)`, equal to `dirVec (ω ⟨cell x, hx⟩).1` on labeled
exterior cells `cell x ∈ A` and `![1, 0]` outside. -/
def extSpinor (cell : Sites d L → ι) (A : Finset ι)
    (ω : Wall.ExtLabel (Sites d L) A) (x : Sites d L) : Spinor :=
  if hx : cell x ∈ A then dirVec (ω ⟨cell x, hx⟩).1 else ![1, 0]

omit [NeZero L] [Fintype ι] in
lemma extSpinor_unit (cell : Sites d L → ι) (A : Finset ι)
    (ω : Wall.ExtLabel (Sites d L) A) (x : Sites d L) :
    ∑ j : Fin 2, ‖extSpinor cell A ω x j‖ ^ 2 = 1 := by
  unfold extSpinor
  split_ifs with hx
  · exact Wall.dirVec_norm_sq_sum (ω ⟨cell x, hx⟩).1
  · simp [Fin.sum_univ_two]

omit [NeZero L] [Fintype ι] in
lemma siteBloch_extSpinor_of_mem {cell : Sites d L → ι} {A : Finset ι}
    (ω : Wall.ExtLabel (Sites d L) A) {x : Sites d L} (hx : cell x ∈ A) :
    siteBloch (extSpinor cell A ω) x = blochDir (dirVec (ω ⟨cell x, hx⟩).1) := by
  simp [siteBloch, extSpinor, hx]

omit [NeZero L] [Fintype ι] in
lemma measurable_extSpinor (cell : Sites d L → ι) (A : Finset ι)
    (x : Sites d L) (j : Fin 2) :
    Measurable (fun ω : Wall.ExtLabel (Sites d L) A => extSpinor cell A ω x j) := by
  unfold extSpinor
  by_cases hx : cell x ∈ A
  · simp only [dite_eq_left hx]
    exact ((measurable_pi_apply j).comp measurable_dirVec).comp
      (measurable_fst.comp (measurable_pi_apply (⟨cell x, hx⟩ : ↥A)))
  · simp only [dite_eq_right hx]
    exact measurable_const

/-- Exterior spinor-valued hole amplitude `F_ω(X̂; x') = χ̄_{D(x')} ⊗ f_ω(X̂; x')` embedded in
the Hilbert space `SpinorVec (EuclideanSpace ℂ (Cfg (Sites d L)))`. -/
def extTexAmp (cell : Sites d L → ι) (A : Finset ι) (Y : Region d L)
    (g : Sites d L → Cfg (Sites d L) → ℂ)
    (ω : Wall.ExtLabel (Sites d L) A) (x' : Sites d L) :
    SpinorVec (EuclideanSpace ℂ (Cfg (Sites d L))) :=
  embedConjSpinor (extSpinor cell A ω)
    (fun z => if cell z ∈ A then WithLp.toLp 2 (Wall.partAmpl cell A (insert z Y) ω (g z)) else 0)
    x'

omit [Fintype ι] in
lemma extTexAmp_apply (cell : Sites d L → ι) (A : Finset ι) (Y : Region d L)
    (g : Sites d L → Cfg (Sites d L) → ℂ)
    (ω : Wall.ExtLabel (Sites d L) A) (x' : Sites d L) (j : Fin 2) (τ : Cfg (Sites d L)) :
    (extTexAmp cell A Y g ω x' j).ofLp τ = Wall.extSpinorVec cell A Y ω (g x') x' j τ := by
  unfold extTexAmp embedConjSpinor embedSpinor Wall.extSpinorVec extSpinor
  by_cases hx : cell x' ∈ A
  · simp [hx]
  · simp [hx]

omit [Fintype ι] in
lemma norm_extTexAmp_sq_eq (cell : Sites d L → ι) (A : Finset ι) (Y : Region d L)
    (g : Sites d L → Cfg (Sites d L) → ℂ)
    (ω : Wall.ExtLabel (Sites d L) A) (x' : Sites d L) :
    ‖extTexAmp cell A Y g ω x'‖ ^ 2 =
      Wall.spinorSqn (Wall.extSpinorVec cell A Y ω (g x') x') := by
  rw [PiLp.norm_sq_eq_of_L2]
  unfold Wall.spinorSqn sqn
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun τ _ => by rw [extTexAmp_apply]

lemma norm_extTexAmp_sq_of_mem {cell : Sites d L → ι} {A : Finset ι} (Y : Region d L)
    (g : Sites d L → Cfg (Sites d L) → ℂ)
    (ω : Wall.ExtLabel (Sites d L) A) {x' : Sites d L} (hx' : cell x' ∈ A) :
    ‖extTexAmp cell A Y g ω x'‖ ^ 2 = sqn (Wall.partAmpl cell A (insert x' Y) ω (g x')) := by
  rw [norm_extTexAmp_sq_eq, Wall.spinorSqn_extSpinorVec (g x') hx']

/-- Sectorwise integrand `‖G_ω(X̂; x) - G_ω(X̂; y)‖²` for term `(i)` of Section 11. -/
def extTexSector (E : Region d L) (ς : ℝ) (kc : ℕ)
    (cell : Sites d L → ι) (A : Finset ι) (Y : Region d L)
    (g : Sites d L → Cfg (Sites d L) → ℂ)
    (ω : Wall.ExtLabel (Sites d L) A) (x y : Sites d L) : ℝ :=
  let S := whitneyKernel d L ς kc E
  ‖textureGM E S (extSpinor cell A ω) (extTexAmp cell A Y g ω) x -
    textureGM E S (extSpinor cell A ω) (extTexAmp cell A Y g ω) y‖ ^ 2

/-- Sectorwise integrand `‖(𝒮 F_ω)(X̂; x) - (𝒮 F_ω)(X̂; y)‖²` for Lemmas 9.2 and 10.1. -/
def extWhitneySector (E : Region d L) (ς : ℝ) (kc : ℕ)
    (cell : Sites d L → ι) (A : Finset ι) (Y : Region d L)
    (g : Sites d L → Cfg (Sites d L) → ℂ)
    (ω : Wall.ExtLabel (Sites d L) A) (x y : Sites d L) : ℝ :=
  ‖whitneyS d L ς kc E (extTexAmp cell A Y g ω) x -
    whitneyS d L ς kc E (extTexAmp cell A Y g ω) y‖ ^ 2

/-- Sectorwise integrand `‖N_ω(x) - N_ω(y)‖² (𝒮 ‖F_ω(X̂; ·)‖²)(x)` for Lemmas 10.1 and 10.2. -/
def extAngleSector (E : Region d L) (ς : ℝ) (kc : ℕ)
    (cell : Sites d L → ι) (A : Finset ι) (Y : Region d L)
    (g : Sites d L → Cfg (Sites d L) → ℂ)
    (ω : Wall.ExtLabel (Sites d L) A) (x y : Sites d L) : ℝ :=
  let S := whitneyKernel d L ς kc E
  ‖textureN E S (extSpinor cell A ω) x - textureN E S (extSpinor cell A ω) y‖ ^ 2 *
    whitneyS d L ς kc E (fun x' => ‖extTexAmp cell A Y g ω x'‖ ^ 2) x

/-- Single-wave exterior-label texture-gradient bond functional (term `(i)` of Section 11). -/
def extTexPrice (E : Region d L) (ς : ℝ) (kc : ℕ)
    (cell : Sites d L → ι) (A : Finset ι)
    (ψ : TJConf (Sites d L) → ℂ) (x y : Sites d L) : ℝ :=
  ∑ Y : Region d L,
    let g := amp (stdSign _).sgn (holeVec ψ) Y
    ∫ ω : Wall.ExtLabel (Sites d L) A,
      extTexSector E ς kc cell A Y g ω x y ∂Wall.extLabelMeasure (Sites d L) A

/-- Single-wave exterior-label Whitney-gradient bond functional. -/
def extWhitneyPrice (E : Region d L) (ς : ℝ) (kc : ℕ)
    (cell : Sites d L → ι) (A : Finset ι)
    (ψ : TJConf (Sites d L) → ℂ) (x y : Sites d L) : ℝ :=
  ∑ Y : Region d L,
    let g := amp (stdSign _).sgn (holeVec ψ) Y
    ∫ ω : Wall.ExtLabel (Sites d L) A,
      extWhitneySector E ς kc cell A Y g ω x y ∂Wall.extLabelMeasure (Sites d L) A

/-- Single-wave exterior-label angle-gradient bond functional of Lemmas 10.1 and 10.2. -/
def extAnglePrice (E : Region d L) (ς : ℝ) (kc : ℕ)
    (cell : Sites d L → ι) (A : Finset ι)
    (ψ : TJConf (Sites d L) → ℂ) (x y : Sites d L) : ℝ :=
  ∑ Y : Region d L,
    let g := amp (stdSign _).sgn (holeVec ψ) Y
    ∫ ω : Wall.ExtLabel (Sites d L) A,
      extAngleSector E ς kc cell A Y g ω x y ∂Wall.extLabelMeasure (Sites d L) A

section EnsembleDefs
variable {κ H : Type} [Fintype κ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Purified exterior-label texture-gradient bond cost (`CrudeFields.texBond`). -/
def extTexEnsemble (J : H →ₗᵢ[ℝ] EuclideanSpace ℂ κ)
    (E : Region d L) (ς : ℝ) (kc : ℕ) (cell : Sites d L → ι) (A : Finset ι)
    (ψ : TJConf (Sites d L) → H) (x y : Sites d L) : ℝ :=
  ∑ r : κ, extTexPrice E ς kc cell A (Wall.component J ψ r) x y

/-- Purified exterior-label Whitney-gradient bond cost (`CrudeFields.whitneyBond`). -/
def extWhitneyEnsemble (J : H →ₗᵢ[ℝ] EuclideanSpace ℂ κ)
    (E : Region d L) (ς : ℝ) (kc : ℕ) (cell : Sites d L → ι) (A : Finset ι)
    (ψ : TJConf (Sites d L) → H) (x y : Sites d L) : ℝ :=
  ∑ r : κ, extWhitneyPrice E ς kc cell A (Wall.component J ψ r) x y

/-- Purified exterior-label angle-gradient bond cost (`CrudeFields.angleBond`). -/
def extAngleEnsemble (J : H →ₗᵢ[ℝ] EuclideanSpace ℂ κ)
    (E : Region d L) (ς : ℝ) (kc : ℕ) (cell : Sites d L → ι) (A : Finset ι)
    (ψ : TJConf (Sites d L) → H) (x y : Sites d L) : ℝ :=
  ∑ r : κ, extAnglePrice E ς kc cell A (Wall.component J ψ r) x y

omit [Fintype ι] in
lemma extWhitneyEnsemble_nonneg (J : H →ₗᵢ[ℝ] EuclideanSpace ℂ κ)
    (E : Region d L) (ς : ℝ) (kc : ℕ) (cell : Sites d L → ι) (A : Finset ι)
    (ψ : TJConf (Sites d L) → H) (x y : Sites d L) :
    0 ≤ extWhitneyEnsemble J E ς kc cell A ψ x y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => sq_nonneg _

omit [Fintype ι] in
lemma extAngleEnsemble_nonneg (J : H →ₗᵢ[ℝ] EuclideanSpace ℂ κ)
    (E : Region d L) (ς : ℝ) (kc : ℕ) (cell : Sites d L → ι) (A : Finset ι)
    (ψ : TJConf (Sites d L) → H) (x y : Sites d L) :
    0 ≤ extAngleEnsemble J E ς kc cell A ψ x y := by
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun ω => mul_nonneg (sq_nonneg _) ?_
  rw [whitneyS_eq_sum_kernel]
  exact Finset.sum_nonneg fun _ _ =>
    mul_nonneg (whitneyKernel_nonneg ς kc E x _) (sq_nonneg _)

end EnsembleDefs

/-! ## Section 3: Measurability and Integrability of Exterior-Label Sector Integrands -/

omit [Fintype ι] in
private lemma measurable_extTextureN_coord (E : Region d L) (ς : ℝ) (kc : ℕ)
    (cell : Sites d L → ι) (A : Finset ι) (x : Sites d L) (a : Fin 3) :
    Measurable (fun ω : Wall.ExtLabel (Sites d L) A =>
      textureN E (whitneyKernel d L ς kc E) (extSpinor cell A ω) x a) := by
  have hm_bloch : ∀ z : Sites d L,
      Measurable (fun ω : Wall.ExtLabel (Sites d L) A => blochVec (extSpinor cell A ω z) a) := by
    intro z
    have heq : (fun ω : Wall.ExtLabel (Sites d L) A => blochVec (extSpinor cell A ω z) a) =
        fun ω => (∑ i : Fin 2, conj (extSpinor cell A ω z i) *
          ∑ j : Fin 2, pauli a i j * extSpinor cell A ω z j).re := by
      funext ω
      simp [blochVec, dotProduct, Matrix.mulVec]
    rw [heq]
    refine Complex.continuous_re.measurable.comp
      (Finset.measurable_sum Finset.univ fun i _ => ?_)
    exact (Complex.continuous_conj.measurable.comp (measurable_extSpinor cell A z i)).mul
      (Finset.measurable_sum Finset.univ fun j _ =>
        measurable_const.mul (measurable_extSpinor cell A z j))
  have heq : (fun ω : Wall.ExtLabel (Sites d L) A =>
      textureN E (whitneyKernel d L ς kc E) (extSpinor cell A ω) x a) =
      fun ω => ∑ z ∈ E, whitneyKernel d L ς kc E x z * blochVec (extSpinor cell A ω z) a := by
    funext ω
    simp [textureN, avgOp, siteBloch]
  rw [heq]
  exact Finset.measurable_sum E fun z _ => measurable_const.mul (hm_bloch z)

private lemma measurable_extTexAmp_coord (cell : Sites d L → ι) (A : Finset ι) (Y : Region d L)
    (g : Sites d L → Cfg (Sites d L) → ℂ) (z : Sites d L) (j : Fin 2) (τ : Cfg (Sites d L)) :
    Measurable (fun ω : Wall.ExtLabel (Sites d L) A => (extTexAmp cell A Y g ω z j).ofLp τ) := by
  simp_rw [extTexAmp_apply]
  unfold Wall.extSpinorVec
  by_cases hz : cell z ∈ A
  · simp only [dite_eq_left hz]
    have hm_dir : Measurable (fun ω : Wall.ExtLabel (Sites d L) A =>
        conj (dirVec (ω ⟨cell z, hz⟩).1 j)) :=
      Complex.continuous_conj.measurable.comp
        (((measurable_pi_apply j).comp measurable_dirVec).comp
          (measurable_fst.comp (measurable_pi_apply (⟨cell z, hz⟩ : ↥A))))
    exact hm_dir.mul (Wall.measurable_partAmpl_apply cell A (insert z Y) (g z) τ)
  · simp only [dite_eq_right hz]
    exact measurable_const

private lemma measurable_whitneyS_extTexAmp_coord (E : Region d L) (ς : ℝ) (kc : ℕ)
    (cell : Sites d L → ι) (A : Finset ι) (Y : Region d L)
    (g : Sites d L → Cfg (Sites d L) → ℂ) (x : Sites d L) (j : Fin 2) (τ : Cfg (Sites d L)) :
    Measurable (fun ω : Wall.ExtLabel (Sites d L) A =>
      (whitneyS d L ς kc E (extTexAmp cell A Y g ω) x j).ofLp τ) := by
  have heq : (fun ω : Wall.ExtLabel (Sites d L) A =>
      (whitneyS d L ς kc E (extTexAmp cell A Y g ω) x j).ofLp τ) =
      fun ω => ∑ z ∈ E, (whitneyKernel d L ς kc E x z : ℂ) *
        (extTexAmp cell A Y g ω z j).ofLp τ := by
    funext ω
    rw [whitneyS_eq_sum_kernel]
    simp [Complex.real_smul]
  rw [heq]
  exact Finset.measurable_sum E fun z _ =>
    measurable_const.mul (measurable_extTexAmp_coord cell A Y g z j τ)

lemma measurable_extWhitneySector (E : Region d L) (ς : ℝ) (kc : ℕ)
    (cell : Sites d L → ι) (A : Finset ι) (Y : Region d L)
    (g : Sites d L → Cfg (Sites d L) → ℂ) (x y : Sites d L) :
    Measurable (fun ω : Wall.ExtLabel (Sites d L) A =>
      extWhitneySector E ς kc cell A Y g ω x y) := by
  have heq : (fun ω : Wall.ExtLabel (Sites d L) A => extWhitneySector E ς kc cell A Y g ω x y) =
      fun ω => ∑ j : Fin 2, ∑ τ : Cfg (Sites d L),
        ‖(whitneyS d L ς kc E (extTexAmp cell A Y g ω) x j).ofLp τ -
          (whitneyS d L ς kc E (extTexAmp cell A Y g ω) y j).ofLp τ‖ ^ 2 := by
    funext ω
    unfold extWhitneySector
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [PiLp.norm_sq_eq_of_L2]
    rfl
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun j _ =>
    Finset.measurable_sum Finset.univ fun τ _ =>
      ((measurable_whitneyS_extTexAmp_coord E ς kc cell A Y g x j τ).sub
        (measurable_whitneyS_extTexAmp_coord E ς kc cell A Y g y j τ)).norm.pow_const 2

lemma measurable_extAngleSector (E : Region d L) (ς : ℝ) (kc : ℕ)
    (cell : Sites d L → ι) (A : Finset ι) (Y : Region d L)
    (g : Sites d L → Cfg (Sites d L) → ℂ) (x y : Sites d L) :
    Measurable (fun ω : Wall.ExtLabel (Sites d L) A =>
      extAngleSector E ς kc cell A Y g ω x y) := by
  let S := whitneyKernel d L ς kc E
  have hm_N : Measurable (fun ω : Wall.ExtLabel (Sites d L) A =>
      ‖textureN E S (extSpinor cell A ω) x - textureN E S (extSpinor cell A ω) y‖ ^ 2) := by
    have heq : (fun ω : Wall.ExtLabel (Sites d L) A =>
        ‖textureN E S (extSpinor cell A ω) x - textureN E S (extSpinor cell A ω) y‖ ^ 2) =
        fun ω => ∑ a : Fin 3,
          (textureN E S (extSpinor cell A ω) x a - textureN E S (extSpinor cell A ω) y a) ^ 2 := by
      funext ω
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun a _ =>
      ((measurable_extTextureN_coord E ς kc cell A x a).sub
        (measurable_extTextureN_coord E ς kc cell A y a)).pow_const 2
  have hm_F : Measurable (fun ω : Wall.ExtLabel (Sites d L) A =>
      whitneyS d L ς kc E (fun x' => ‖extTexAmp cell A Y g ω x'‖ ^ 2) x) := by
    have heq : (fun ω : Wall.ExtLabel (Sites d L) A =>
        whitneyS d L ς kc E (fun x' => ‖extTexAmp cell A Y g ω x'‖ ^ 2) x) =
        fun ω => ∑ x' ∈ E, S x x' *
          ∑ j : Fin 2, ∑ τ : Cfg (Sites d L), ‖(extTexAmp cell A Y g ω x' j).ofLp τ‖ ^ 2 := by
      funext ω
      rw [whitneyS_eq_sum_kernel]
      refine Finset.sum_congr rfl fun x' _ => ?_
      dsimp only [S]
      simp only [smul_eq_mul, PiLp.norm_sq_eq_of_L2]
    rw [heq]
    exact Finset.measurable_sum E fun x' _ => measurable_const.mul
      (Finset.measurable_sum Finset.univ fun j _ =>
        Finset.measurable_sum Finset.univ fun τ _ =>
          (measurable_extTexAmp_coord cell A Y g x' j τ).norm.pow_const 2)
  exact hm_N.mul hm_F

lemma measurable_extTexSector (E : Region d L) (ς : ℝ) (kc : ℕ)
    (cell : Sites d L → ι) (A : Finset ι) (Y : Region d L)
    (g : Sites d L → Cfg (Sites d L) → ℂ) (x y : Sites d L) :
    Measurable (fun ω : Wall.ExtLabel (Sites d L) A =>
      extTexSector E ς kc cell A Y g ω x y) := by
  let S := whitneyKernel d L ς kc E
  have hm_N_vec : ∀ u : Sites d L, Measurable (fun ω : Wall.ExtLabel (Sites d L) A =>
      textureN E S (extSpinor cell A ω) u) := by
    intro u
    have heq : (fun ω : Wall.ExtLabel (Sites d L) A => textureN E S (extSpinor cell A ω) u) =
        fun ω => WithLp.toLp 2 (fun a : Fin 3 => textureN E S (extSpinor cell A ω) u a) := rfl
    rw [heq]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun a => measurable_extTextureN_coord E ς kc cell A u a)
  have hm_mat : ∀ (u : Sites d L) (i j : Fin 2),
      Measurable (fun ω : Wall.ExtLabel (Sites d L) A =>
        textureMat textureCutoff (textureN E S (extSpinor cell A ω) u) i j) := by
    intro u i j
    have hc : Measurable textureCutoff := (textureCutoff_contDiff (n := 1)).continuous.measurable
    have hm_norm : Measurable (fun ω : Wall.ExtLabel (Sites d L) A =>
        ‖textureN E S (extSpinor cell A ω) u‖) := (hm_N_vec u).norm
    have heq : (fun ω : Wall.ExtLabel (Sites d L) A =>
        textureMat textureCutoff (textureN E S (extSpinor cell A ω) u) i j) =
        fun ω =>
          ((textureCutoff ‖textureN E S (extSpinor cell A ω) u‖ / 2 : ℝ) : ℂ) *
              (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
            ∑ a : Fin 3,
              ((textureCutoff ‖textureN E S (extSpinor cell A ω) u‖ *
                (textureN E S (extSpinor cell A ω) u a /
                  (2 * ‖textureN E S (extSpinor cell A ω) u‖)) : ℝ) : ℂ) *
                conjPauli a i j := by
      funext ω
      rw [textureMat_eq_conjPauli_sum]
      simp [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [heq]
    refine ((Complex.continuous_ofReal.measurable.comp ((hc.comp hm_norm).div_const 2)).mul
        measurable_const).add
      (Finset.measurable_sum Finset.univ fun a _ => ?_)
    exact (Complex.continuous_ofReal.measurable.comp
      ((hc.comp hm_norm).mul
        ((measurable_extTextureN_coord E ς kc cell A u a).div
          (measurable_const.mul hm_norm)))).mul measurable_const
  have hm_GM : ∀ (u : Sites d L) (i : Fin 2) (τ : Cfg (Sites d L)),
      Measurable (fun ω : Wall.ExtLabel (Sites d L) A =>
        (textureGM E S (extSpinor cell A ω) (extTexAmp cell A Y g ω) u i).ofLp τ) := by
    intro u i τ
    have heq : (fun ω : Wall.ExtLabel (Sites d L) A =>
        (textureGM E S (extSpinor cell A ω) (extTexAmp cell A Y g ω) u i).ofLp τ) =
        fun ω => ∑ j : Fin 2,
          textureMat textureCutoff (textureN E S (extSpinor cell A ω) u) i j *
            (whitneyS d L ς kc E (extTexAmp cell A Y g ω) u j).ofLp τ := by
      funext ω
      dsimp only [textureGM, textureG, siteTextureMat, S]
      rw [whitney_application]
      simp [matActSpinor]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun j _ =>
      (hm_mat u i j).mul (measurable_whitneyS_extTexAmp_coord E ς kc cell A Y g u j τ)
  have heq : (fun ω : Wall.ExtLabel (Sites d L) A => extTexSector E ς kc cell A Y g ω x y) =
      fun ω => ∑ i : Fin 2, ∑ τ : Cfg (Sites d L),
        ‖(textureGM E S (extSpinor cell A ω) (extTexAmp cell A Y g ω) x i).ofLp τ -
          (textureGM E S (extSpinor cell A ω) (extTexAmp cell A Y g ω) y i).ofLp τ‖ ^ 2 := by
    funext ω
    unfold extTexSector
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.norm_sq_eq_of_L2]
    rfl
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i _ =>
    Finset.measurable_sum Finset.univ fun τ _ =>
      ((hm_GM x i τ).sub (hm_GM y i τ)).norm.pow_const 2

private lemma integrable_norm_extTexAmp_sq (cell : Sites d L → ι) (A : Finset ι)
    (Y : Region d L) (g : Sites d L → Cfg (Sites d L) → ℂ) (z : Sites d L) :
    Integrable (fun ω : Wall.ExtLabel (Sites d L) A => ‖extTexAmp cell A Y g ω z‖ ^ 2)
      (Wall.extLabelMeasure (Sites d L) A) := by
  by_cases hz : cell z ∈ A
  · simp_rw [norm_extTexAmp_sq_of_mem Y g _ hz]
    exact (Wall.integral_sqn_partAmpl cell A (insert z Y) (g z)).1
  · have h0 : (fun ω : Wall.ExtLabel (Sites d L) A => ‖extTexAmp cell A Y g ω z‖ ^ 2) =
        fun _ => 0 := by
      funext ω
      rw [norm_extTexAmp_sq_eq]
      simp [Wall.extSpinorVec, hz, Wall.spinorSqn, sqn]
    rw [h0]
    exact integrable_const 0

lemma integrable_extWhitneySector {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (E : Region d L) (ς : ℝ) (cell : Sites d L → ι) (A : Finset ι)
    (Y : Region d L) (g : Sites d L → Cfg (Sites d L) → ℂ) (x y : Sites d L) :
    Integrable (fun ω : Wall.ExtLabel (Sites d L) A => extWhitneySector E ς kc cell A Y g ω x y)
      (Wall.extLabelMeasure (Sites d L) A) := by
  let S := whitneyKernel d L ς kc E
  let dom : Wall.ExtLabel (Sites d L) A → ℝ := fun ω =>
    2 * ∑ z ∈ E, S x z * ‖extTexAmp cell A Y g ω z‖ ^ 2 +
      2 * ∑ z ∈ E, S y z * ‖extTexAmp cell A Y g ω z‖ ^ 2
  have hdom_int : Integrable dom (Wall.extLabelMeasure (Sites d L) A) :=
    ((integrable_finsetSum E fun z _ =>
        (integrable_norm_extTexAmp_sq cell A Y g z).const_mul (S x z)).const_mul 2).add
      ((integrable_finsetSum E fun z _ =>
        (integrable_norm_extTexAmp_sq cell A Y g z).const_mul (S y z)).const_mul 2)
  refine hdom_int.mono' (measurable_extWhitneySector E ς kc cell A Y g x y).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  have hnn : 0 ≤ extWhitneySector E ς kc cell A Y g ω x y := sq_nonneg _
  rw [Real.norm_of_nonneg hnn]
  unfold extWhitneySector
  set u := whitneyS d L ς kc E (extTexAmp cell A Y g ω) x
  set v := whitneyS d L ς kc E (extTexAmp cell A Y g ω) y
  have hsub : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  have hx := norm_whitneyS_sq_le (ς := ς) hL E (extTexAmp cell A Y g ω) x
  have hy := norm_whitneyS_sq_le (ς := ς) hL E (extTexAmp cell A Y g ω) y
  have hx' : ‖u‖ ^ 2 ≤ ∑ z ∈ E, S x z * ‖extTexAmp cell A Y g ω z‖ ^ 2 := by
    dsimp only [u, S]
    refine hx.trans_eq ?_
    rw [whitneyS_eq_sum_kernel]
    rfl
  have hy' : ‖v‖ ^ 2 ≤ ∑ z ∈ E, S y z * ‖extTexAmp cell A Y g ω z‖ ^ 2 := by
    dsimp only [v, S]
    refine hy.trans_eq ?_
    rw [whitneyS_eq_sum_kernel]
    rfl
  dsimp only [dom]
  linarith

lemma integrable_extAngleSector {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (E : Region d L) (ς : ℝ) (cell : Sites d L → ι) (A : Finset ι)
    (Y : Region d L) (g : Sites d L → Cfg (Sites d L) → ℂ) (x y : Sites d L) :
    Integrable (fun ω : Wall.ExtLabel (Sites d L) A => extAngleSector E ς kc cell A Y g ω x y)
      (Wall.extLabelMeasure (Sites d L) A) := by
  let S := whitneyKernel d L ς kc E
  have hS : IsAveragingKernel E S := (whitney_markov hL ς E).toIsAveragingKernel
  let dom : Wall.ExtLabel (Sites d L) A → ℝ := fun ω =>
    4 * ∑ z ∈ E, S x z * ‖extTexAmp cell A Y g ω z‖ ^ 2
  have hdom_int : Integrable dom (Wall.extLabelMeasure (Sites d L) A) :=
    (integrable_finsetSum E fun z _ =>
      (integrable_norm_extTexAmp_sq cell A Y g z).const_mul (S x z)).const_mul 4
  refine hdom_int.mono' (measurable_extAngleSector E ς kc cell A Y g x y).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  have havg_nn : 0 ≤ whitneyS d L ς kc E (fun x' => ‖extTexAmp cell A Y g ω x'‖ ^ 2) x := by
    rw [whitneyS_eq_sum_kernel]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (whitneyKernel_nonneg ς kc E x z) (sq_nonneg _)
  have hnn : 0 ≤ extAngleSector E ς kc cell A Y g ω x y := mul_nonneg (sq_nonneg _) havg_nn
  rw [Real.norm_of_nonneg hnn]
  have hN_le : ∀ u : Sites d L, ‖textureN E S (extSpinor cell A ω) u‖ ≤ 1 := fun u =>
    norm_textureN_le_one hS (fun z _ => extSpinor_unit cell A ω z) u
  have hN_diff : ‖textureN E S (extSpinor cell A ω) x -
      textureN E S (extSpinor cell A ω) y‖ ^ 2 ≤ 4 := by
    have h1 : ‖textureN E S (extSpinor cell A ω) x - textureN E S (extSpinor cell A ω) y‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [hN_le x, hN_le y])
    nlinarith [norm_nonneg (textureN E S (extSpinor cell A ω) x -
      textureN E S (extSpinor cell A ω) y)]
  unfold extAngleSector
  have hmul := mul_le_mul_of_nonneg_right hN_diff havg_nn
  refine hmul.trans_eq ?_
  dsimp only [dom, S]
  rw [whitneyS_eq_sum_kernel]
  rfl

omit [Fintype ι] in
private lemma extTexSector_pointwise_grad_le {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (E : Region d L) (ς : ℝ) (cell : Sites d L → ι) (A : Finset ι)
    (Y : Region d L) (g : Sites d L → Cfg (Sites d L) → ℂ)
    (ω : Wall.ExtLabel (Sites d L) A) (B : Finset (Sites d L × Sites d L)) :
    ∑ e ∈ B, extTexSector E ς kc cell A Y g ω e.1 e.2 ≤
      2 * (∑ e ∈ B, extWhitneySector E ς kc cell A Y g ω e.1 e.2) +
        648 * (∑ e ∈ B, extAngleSector E ς kc cell A Y g ω e.1 e.2) := by
  let S := whitneyKernel d L ς kc E
  have hS : IsAveragingKernel E S := (whitney_markov hL ς E).toIsAveragingKernel
  have h := direction_gradient isTextureCutoff_textureCutoff hS
    (textureN E S (extSpinor cell A ω)) (extTexAmp cell A Y g ω) B
  have h648 : (2 : ℝ) * (16 + 2) ^ 2 = 648 := by norm_num
  rw [h648] at h
  have hTex : ∀ e ∈ B,
      ‖directionG textureCutoff E S (textureN E S (extSpinor cell A ω))
          (extTexAmp cell A Y g ω) e.1 -
        directionG textureCutoff E S (textureN E S (extSpinor cell A ω))
          (extTexAmp cell A Y g ω) e.2‖ ^ 2 =
      extTexSector E ς kc cell A Y g ω e.1 e.2 := by
    intro _ _
    rfl
  have hWhit : ∀ e ∈ B,
      ‖avgOp E S (extTexAmp cell A Y g ω) e.1 - avgOp E S (extTexAmp cell A Y g ω) e.2‖ ^ 2 =
      extWhitneySector E ς kc cell A Y g ω e.1 e.2 := by
    intro e _
    dsimp only [extWhitneySector, S]
    rw [whitney_application, whitney_application]
  have hAng : ∀ e ∈ B,
      ‖textureN E S (extSpinor cell A ω) e.1 - textureN E S (extSpinor cell A ω) e.2‖ ^ 2 *
        avgOp E S (fun z => ‖extTexAmp cell A Y g ω z‖ ^ 2) e.1 =
      extAngleSector E ς kc cell A Y g ω e.1 e.2 := by
    intro e _
    dsimp only [extAngleSector, S]
    rw [whitney_application]
  rw [Finset.sum_congr rfl hTex, Finset.sum_congr rfl hWhit, Finset.sum_congr rfl hAng] at h
  exact h

lemma integrable_extTexSector {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (E : Region d L) (ς : ℝ) (cell : Sites d L → ι) (A : Finset ι)
    (Y : Region d L) (g : Sites d L → Cfg (Sites d L) → ℂ) (x y : Sites d L) :
    Integrable (fun ω : Wall.ExtLabel (Sites d L) A => extTexSector E ς kc cell A Y g ω x y)
      (Wall.extLabelMeasure (Sites d L) A) := by
  let dom : Wall.ExtLabel (Sites d L) A → ℝ := fun ω =>
    2 * extWhitneySector E ς kc cell A Y g ω x y +
      648 * extAngleSector E ς kc cell A Y g ω x y
  have hdom : Integrable dom (Wall.extLabelMeasure (Sites d L) A) :=
    ((integrable_extWhitneySector hL E ς cell A Y g x y).const_mul 2).add
      ((integrable_extAngleSector hL E ς cell A Y g x y).const_mul 648)
  refine hdom.mono' (measurable_extTexSector E ς kc cell A Y g x y).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  have hnn : 0 ≤ extTexSector E ς kc cell A Y g ω x y := sq_nonneg _
  rw [Real.norm_of_nonneg hnn]
  have h1 := extTexSector_pointwise_grad_le hL E ς cell A Y g ω {(x, y)}
  simpa only [Finset.sum_singleton, dom] using h1

/-- **Lemma 10.1 (`CrudeSectionInputs.gradG_le`) for actual exterior labels** on any bond set `B`
(including oriented near-surface bond sets `nearSurfaceBonds d L (I ω) Y (4 * ζ * R)`). -/
theorem extTexEnsemble_sum_bonds_le {κ H : Type} [Fintype κ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : H →ₗᵢ[ℝ] EuclideanSpace ℂ κ) {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (E : Region d L) (ς : ℝ) (cell : Sites d L → ι) (A : Finset ι)
    (ψ : TJConf (Sites d L) → H) (B : Finset (Sites d L × Sites d L)) :
    ∑ e ∈ B, extTexEnsemble J E ς kc cell A ψ e.1 e.2 ≤
      2 * (∑ e ∈ B, extWhitneyEnsemble J E ς kc cell A ψ e.1 e.2) +
        648 * (∑ e ∈ B, extAngleEnsemble J E ς kc cell A ψ e.1 e.2) := by
  unfold extTexEnsemble extWhitneyEnsemble extAngleEnsemble
  rw [Finset.sum_comm (s := B), Finset.sum_comm (s := B), Finset.sum_comm (s := B),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  unfold extTexPrice extWhitneyPrice extAnglePrice
  rw [Finset.sum_comm (s := B), Finset.sum_comm (s := B), Finset.sum_comm (s := B),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun Y _ => ?_
  let g := amp (stdSign _).sgn (holeVec (Wall.component J ψ r)) Y
  have hiT : ∀ e ∈ B, Integrable (fun ω => extTexSector E ς kc cell A Y g ω e.1 e.2)
      (Wall.extLabelMeasure (Sites d L) A) :=
    fun e _ => integrable_extTexSector hL E ς cell A Y g e.1 e.2
  have hiW : ∀ e ∈ B, Integrable (fun ω => extWhitneySector E ς kc cell A Y g ω e.1 e.2)
      (Wall.extLabelMeasure (Sites d L) A) :=
    fun e _ => integrable_extWhitneySector hL E ς cell A Y g e.1 e.2
  have hiA : ∀ e ∈ B, Integrable (fun ω => extAngleSector E ς kc cell A Y g ω e.1 e.2)
      (Wall.extLabelMeasure (Sites d L) A) :=
    fun e _ => integrable_extAngleSector hL E ς cell A Y g e.1 e.2
  rw [← integral_finsetSum B hiT, ← integral_finsetSum B hiW, ← integral_finsetSum B hiA,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_finsetSum B hiW).const_mul 2)
      ((integrable_finsetSum B hiA).const_mul 648)]
  exact integral_mono (integrable_finsetSum B hiT)
    (((integrable_finsetSum B hiW).const_mul 2).add
      ((integrable_finsetSum B hiA).const_mul 648))
    (fun ω => extTexSector_pointwise_grad_le hL E ς cell A Y g ω B)

/-! ## Section 4: Sharp Bondwise Exterior-Label Reduction for Lemma 10.2 -/

/-- Sharp strict-radius bondwise exterior-label integral bound for `extAnglePrice`
(the exterior-label counterpart of `DirectionBonds.integrated_whitney_bonds`). -/
theorem extAnglePrice_sum_bonds_le {ς : ℝ} {kc : ℕ} (hς₀ : 0 < ς) (hς₂ : ς ≤ 1 / 2)
    (hL : 2 ^ kc ∣ L) {E : Region d L} (hI : Eᶜ.Nonempty)
    (B : Finset (Sites d L × Sites d L)) (hB : B ⊆ bonds d L E)
    (cell : Sites d L → ι) (A : Finset ι) (hEA : ∀ x ∈ E, cell x ∈ A)
    (ψ : TJConf (Sites d L) → ℂ) {m : ℕ} (hm1 : 1 ≤ m) :
    let b := whitneyScale ς kc Eᶜ
    let K := whitneyKernel d L ς kc E
    let Z := fun x => E.filter fun z => (torusMaxDist x z : ℝ) < b x
    ∑ e ∈ B, extAnglePrice E ς kc cell A ψ e.1 e.2 ≤
      ∑ Y : Region d L,
        let g := amp (stdSign _).sgn (holeVec ψ) Y
        ∑ e ∈ B, ∑ x' ∈ Z e.1, K e.1 x' *
          ((16 * 32 ^ d.toNat / b e.1 ^ (2 + 2 * d.toNat)) *
            ∑ z ∈ Z e.1, ∑ z' ∈ Z e.2, anglePrice m cell (insert x' Y) (g x') z z') := by
  intro b K Z
  have hW := whitney_texture_input hς₀ hς₂ hL hI
  unfold extAnglePrice
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun Y _ => ?_
  let g := amp (stdSign _).sgn (holeVec ψ) Y
  have hiA : ∀ e ∈ B, Integrable (fun ω => extAngleSector E ς kc cell A Y g ω e.1 e.2)
      (Wall.extLabelMeasure (Sites d L) A) :=
    fun e _ => integrable_extAngleSector hL E ς cell A Y g e.1 e.2
  refine Finset.sum_le_sum fun e he => ?_
  rcases Finset.mem_filter.mp (hB he) with ⟨hp_prod, hadj⟩
  rcases Finset.mem_product.mp hp_prod with ⟨he1, he2⟩
  let pairTerm (x' z z' : Sites d L) (ω : Wall.ExtLabel (Sites d L) A) : ℝ :=
    ‖siteBloch (extSpinor cell A ω) z - siteBloch (extSpinor cell A ω) z'‖ ^ 2 *
      sqn (Wall.partAmpl cell A (insert x' Y) ω (g x'))
  have hpair_int : ∀ x' ∈ Z e.1, ∀ z ∈ Z e.1, ∀ z' ∈ Z e.2,
      Integrable (pairTerm x' z z') (Wall.extLabelMeasure (Sites d L) A) ∧
      ∫ ω, pairTerm x' z z' ω ∂Wall.extLabelMeasure (Sites d L) A ≤
        anglePrice m cell (insert x' Y) (g x') z z' := by
    intro x' _ z hz z' hz'
    have hzA : cell z ∈ A := hEA z (Finset.mem_filter.mp hz).1
    have hz'A : cell z' ∈ A := hEA z' (Finset.mem_filter.mp hz').1
    have hfun : pairTerm x' z z' = fun ω : Wall.ExtLabel (Sites d L) A =>
        ‖blochDir (dirVec (ω ⟨cell z, hzA⟩).1) -
          blochDir (dirVec (ω ⟨cell z', hz'A⟩).1)‖ ^ 2 *
          sqn (Wall.partAmpl cell A (insert x' Y) ω (g x')) := by
      funext ω
      dsimp only [pairTerm]
      rw [siteBloch_extSpinor_of_mem ω hzA, siteBloch_extSpinor_of_mem ω hz'A]
    rw [hfun]
    obtain ⟨hint, hbd⟩ := partAmpl_blochDir_sub_sq_integral_le cell A (insert x' Y) (g x')
      ⟨cell z, hzA⟩ ⟨cell z', hz'A⟩ hm1
    exact ⟨hint, hbd.trans_eq (by unfold anglePrice; rfl)⟩
  let C_e : ℝ := 16 * 32 ^ d.toNat / b e.1 ^ (2 + 2 * d.toNat)
  have hCe_nn : 0 ≤ C_e := by
    have := whitneyScale_pos ς kc Eᶜ e.1
    dsimp only [C_e]; positivity
  let maj_e : Wall.ExtLabel (Sites d L) A → ℝ := fun ω =>
    ∑ x' ∈ Z e.1, K e.1 x' * (C_e * ∑ z ∈ Z e.1, ∑ z' ∈ Z e.2, pairTerm x' z z' ω)
  have hmaj_int : Integrable maj_e (Wall.extLabelMeasure (Sites d L) A) :=
    integrable_finsetSum (Z e.1) fun x' hx' =>
      ((integrable_finsetSum (Z e.1) fun z hz =>
        integrable_finsetSum (Z e.2) fun z' hz' =>
          (hpair_int x' hx' z hz z' hz').1).const_mul C_e).const_mul (K e.1 x')
  have hpt : ∀ ω, extAngleSector E ς kc cell A Y g ω e.1 e.2 ≤ maj_e ω := by
    intro ω
    unfold extAngleSector
    have hdiff := hW.bond_diff_sq he1 he2 hadj (siteBloch (extSpinor cell A ω))
    have havg_eq : whitneyS d L ς kc E (fun x' => ‖extTexAmp cell A Y g ω x'‖ ^ 2) e.1 =
        ∑ x' ∈ Z e.1, K e.1 x' * sqn (Wall.partAmpl cell A (insert x' Y) ω (g x')) := by
      rw [whitneyS_eq_sum_kernel]
      simp only [smul_eq_mul]
      rw [← Finset.sum_subset (show Z e.1 ⊆ E from Finset.filter_subset _ E)]
      · refine Finset.sum_congr rfl fun x' hx' => ?_
        rw [norm_extTexAmp_sq_of_mem Y g ω (hEA x' (Finset.mem_filter.mp hx').1)]
      · intro x' hx'E hnot
        have hge : b e.1 ≤ (torusMaxDist e.1 x' : ℝ) :=
          le_of_not_gt fun hlt => hnot (Finset.mem_filter.mpr ⟨hx'E, hlt⟩)
        rw [hW.kernel_range e.1 x' hge, zero_mul]
    have havg_nn : 0 ≤ ∑ x' ∈ Z e.1, K e.1 x' *
        sqn (Wall.partAmpl cell A (insert x' Y) ω (g x')) :=
      Finset.sum_nonneg fun x' _ => mul_nonneg (hW.nonneg e.1 x') (sqn_nn _)
    rw [havg_eq]
    refine (mul_le_mul_of_nonneg_right hdiff havg_nn).trans (le_of_eq ?_)
    dsimp only [maj_e, C_e, pairTerm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    dsimp only [Z, b]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => by ring
  refine (integral_mono (hiA e he) hmaj_int hpt).trans ?_
  dsimp only [maj_e]
  rw [integral_finsetSum (Z e.1) fun x' hx' =>
    ((integrable_finsetSum (Z e.1) fun z hz =>
      integrable_finsetSum (Z e.2) fun z' hz' =>
        (hpair_int x' hx' z hz z' hz').1).const_mul C_e).const_mul (K e.1 x')]
  refine Finset.sum_le_sum fun x' hx' => ?_
  rw [integral_const_mul, integral_const_mul]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hCe_nn) (hW.nonneg e.1 x')
  rw [integral_finsetSum (Z e.1) fun z hz =>
    integrable_finsetSum (Z e.2) fun z' hz' => (hpair_int x' hx' z hz z' hz').1]
  refine Finset.sum_le_sum fun z hz => ?_
  rw [integral_finsetSum (Z e.2) fun z' hz' => (hpair_int x' hx' z hz z' hz').1]
  exact Finset.sum_le_sum fun z' hz' => (hpair_int x' hx' z hz z' hz').2

/-- Purified `H`-valued version of `extAnglePrice_sum_bonds_le`. -/
theorem extAngleEnsemble_sum_bonds_le {κ H : Type} [Fintype κ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : H →ₗᵢ[ℝ] EuclideanSpace ℂ κ)
    {ς : ℝ} {kc : ℕ} (hς₀ : 0 < ς) (hς₂ : ς ≤ 1 / 2)
    (hL : 2 ^ kc ∣ L) {E : Region d L} (hI : Eᶜ.Nonempty)
    (B : Finset (Sites d L × Sites d L)) (hB : B ⊆ bonds d L E)
    (cell : Sites d L → ι) (A : Finset ι) (hEA : ∀ x ∈ E, cell x ∈ A)
    (ψ : TJConf (Sites d L) → H) {m : ℕ} (hm1 : 1 ≤ m) :
    let b := whitneyScale ς kc Eᶜ
    let K := whitneyKernel d L ς kc E
    let Z := fun x => E.filter fun z => (torusMaxDist x z : ℝ) < b x
    ∑ e ∈ B, extAngleEnsemble J E ς kc cell A ψ e.1 e.2 ≤
      ∑ r : κ, ∑ Y : Region d L,
        let g := amp (stdSign _).sgn (holeVec (Wall.component J ψ r)) Y
        ∑ e ∈ B, ∑ x' ∈ Z e.1, K e.1 x' *
          ((16 * 32 ^ d.toNat / b e.1 ^ (2 + 2 * d.toNat)) *
            ∑ z ∈ Z e.1, ∑ z' ∈ Z e.2, anglePrice m cell (insert x' Y) (g x') z z') := by
  unfold extAngleEnsemble
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun r _ =>
    extAnglePrice_sum_bonds_le hς₀ hς₂ hL hI B hB cell A hEA (Wall.component J ψ r) hm1

end ActualBondFields
end WeakExchange.AngleMean
