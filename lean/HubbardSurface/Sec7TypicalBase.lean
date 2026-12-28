-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Defs
public import HubbardSurface.Sec1Constants
public import HubbardFerro.Hooks
public import HubbardPlane.Limit.Weight
public import HubbardTexture.Limit.Weight

/-!
# Section 7.3 & 7.4: Near-Minimal Energy States (Proposition 7.2) and Main Theorem 1.5

Formalizes Sections 7.3 and 7.4 of *Volume and surface energy of doped holes in the strongly
repulsive Hubbard model*:
- `proposition_7_2_of_inputs` (Proposition 7.2, Steps 1–5): convergence in law of the rescaled
  other-hole configuration around a typical hole to the reduced Palm determinantal point process
  with kernel (1.5), and convergence of the normalized conditional squared window spin to `1`,
  for any sequence of `h`-hole projected states with scaled density near `c_n ∈ (0, ρ_* / 2]`
  (allowing `c_n → 0`) and doping energy `Y(ρ_n) ≤ (κ_d + ε_n) h_n R_n^{-2}` (`ε_n → 0`).
- `theorem_1_5_of_inputs` (Theorem 1.5, parts (i) and (ii)): combines box localization
  (Proposition 5.1), box lower bound (Proposition 4.2), periodic state insertion (Lemma 4.1),
  energy upper bound (Section 6), Proposition 7.2, and reduced Palm DPP uniqueness to prove
  typical-hole convergence along arbitrary `H_{tJ}` ground-state sequences with
  `R → ∞`, `L / R → ∞`, `h → ∞`, and `h < ρ_* R^{-d} N`.
-/

@[expose] public section

noncomputable section

namespace HubbardSurface.Sec7

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface
open HubbardSurface.Sec1
open HubbardFerro.Hooks
open HubbardTexture (TorMom Mom)
open HubbardDoping.Spin (Cfg Op Dir Label nvec dirVec)
open HubbardFerro.Holes (matTraceNorm matHS)
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder ENNReal BoundedContinuousFunction

/-! ## Campbell–Mecke shifted window functionals and open-box window observables -/

/-- Membership in the half-open unit cube `[-1/2, 1/2)^d`. -/
def inUnitHalfOpen {d : ℕ} (u : Fin d → ℝ) : Prop :=
  ∀ j : Fin d, -(1 / 2 : ℝ) ≤ u j ∧ u j < 1 / 2

instance {d : ℕ} (u : Fin d → ℝ) : Decidable (inUnitHalfOpen u) := by
  unfold inUnitHalfOpen; infer_instance

/-- Membership of `u - u₀` in the half-open cube `[-ℓ/2, ℓ/2)^d`. -/
def inShiftedHalfOpen {d : ℕ} (ℓ : ℝ) (u₀ u : Fin d → ℝ) : Prop :=
  ∀ j : Fin d, -(ℓ / 2) ≤ u j - u₀ j ∧ u j - u₀ j < ℓ / 2

instance {d : ℕ} (ℓ : ℝ) (u₀ u : Fin d → ℝ) : Decidable (inShiftedHalfOpen ℓ u₀ u) := by
  unfold inShiftedHalfOpen; infer_instance

/-- Sub-configuration `((ξ \ {x_{i₀}}) - x_{i₀}) ∩ [-ℓ/2, ℓ/2)^d` inside `PointConfig d ℓ`
extracted from an ordered tuple `x : Fin k → Cube d (ℓ + 2)` around index `i₀`. -/
def shiftedSubConfig {d k : ℕ} (ℓ : ℝ) (x : Fin k → Cube d (ℓ + 2)) (i₀ : Fin k) :
    PointConfig d ℓ :=
  let S := (Finset.univ : Finset (Fin k)).filter fun i =>
    i ≠ i₀ ∧ inShiftedHalfOpen ℓ (x i₀).1 (x i).1
  let e := S.equivFin.symm
  ⟨S.card, Quotient.mk (symSetoid (Cube d ℓ) S.card) fun m =>
    ⟨fun j => (x (e m).1).1 j - (x i₀).1 j, fun j => by
      have hbd := ((Finset.mem_filter.mp (e m).2).2).2 j
      rw [abs_le]
      exact ⟨hbd.1, le_of_lt hbd.2⟩⟩⟩

lemma shiftedSubConfig_comp_perm {d k : ℕ} (ℓ : ℝ)
    (x : Fin k → Cube d (ℓ + 2)) (σ : Equiv.Perm (Fin k)) (i₀ : Fin k) :
    shiftedSubConfig ℓ (x ∘ σ) i₀ = shiftedSubConfig ℓ x (σ i₀) := by
  unfold shiftedSubConfig
  dsimp only [Function.comp_apply]
  let S₁ := (Finset.univ : Finset (Fin k)).filter fun i =>
    i ≠ i₀ ∧ inShiftedHalfOpen ℓ (x (σ i₀)).1 (x (σ i)).1
  let S₂ := (Finset.univ : Finset (Fin k)).filter fun i =>
    i ≠ σ i₀ ∧ inShiftedHalfOpen ℓ (x (σ i₀)).1 (x i).1
  let hbij : ↥S₁ ≃ ↥S₂ :=
    { toFun := fun p => ⟨σ p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h => (Finset.mem_filter.mp p.2).2.1 (σ.injective h),
        (Finset.mem_filter.mp p.2).2.2⟩⟩
      invFun := fun q => ⟨σ.symm q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h => (Finset.mem_filter.mp q.2).2.1 (by rw [← h, σ.apply_symm_apply]),
        by simpa [σ.apply_symm_apply] using (Finset.mem_filter.mp q.2).2.2⟩⟩
      left_inv := fun p => Subtype.ext (σ.symm_apply_apply p.1)
      right_inv := fun q => Subtype.ext (σ.apply_symm_apply q.1) }
  have hcard : S₁.card = S₂.card := by
    simpa [Fintype.card_coe] using Fintype.card_congr hbij
  refine Sigma.ext hcard ?_
  have heq_cast : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (f₁ : Fin n₁ → Cube d ℓ) (f₂ : Fin n₂ → Cube d ℓ),
      (∃ τ : Fin n₁ ≃ Fin n₂, ∀ m, f₂ (τ m) = f₁ m) →
      HEq (Quotient.mk (symSetoid (Cube d ℓ) n₁) f₁) (Quotient.mk (symSetoid (Cube d ℓ) n₂) f₂) := by
    rintro n _ rfl f₁ f₂ ⟨τ, hτ⟩
    rw [heq_eq_eq]
    apply Quotient.sound
    exact ⟨τ.symm, funext fun m => by simpa using (hτ (τ.symm m)).symm⟩
  refine heq_cast S₁.card S₂.card hcard _ _ ?_
  refine ⟨S₁.equivFin.symm.trans (hbij.trans S₂.equivFin), fun m => ?_⟩
  apply Subtype.ext
  funext j
  change (x (S₂.equivFin.symm (S₂.equivFin (hbij (S₁.equivFin.symm m)))).1).1 j -
      (x (σ i₀)).1 j =
    (x (σ (S₁.equivFin.symm m).1)).1 j - (x (σ i₀)).1 j
  rw [Equiv.symm_apply_apply]
  rfl

/-- Campbell–Mecke sum `∑_{u ∈ ξ ∩ [-1/2, 1/2)^d} Φ(((ξ \ {u}) - u) ∩ [-ℓ/2, ℓ/2)^d)`
for a complex-valued function `Φ : PointConfig d ℓ → ℂ` on `ξ : PointConfig d (ℓ + 2)`. -/
def campbellMeckeSumC {d : ℕ} (ℓ : ℝ) (Φ : PointConfig d ℓ → ℂ)
    (ξ : PointConfig d (ℓ + 2)) : ℂ :=
  Quotient.liftOn ξ.2
    (fun x : Fin ξ.1 → Cube d (ℓ + 2) =>
      ∑ i₀ : Fin ξ.1, if inUnitHalfOpen (x i₀).1 then Φ (shiftedSubConfig ℓ x i₀) else 0)
    (by
      intro x y ⟨σ, hσ⟩
      subst hσ
      refine (Equiv.sum_comp σ (fun i =>
        if inUnitHalfOpen (x i).1 then Φ (shiftedSubConfig ℓ x i) else 0)).symm.trans ?_
      refine Finset.sum_congr rfl fun i₀ _ => ?_
      dsimp only [Function.comp_apply]
      rw [shiftedSubConfig_comp_perm ℓ x σ i₀])

/-- Whether a site `z ∈ Q.sites` has coordinate distance at least `r` from both ends of every
coordinate interval of `Q` (`D_Q(z) ≥ r`). -/
def boxIsInteriorSite {d : ℕ} (Q : Box d) (r : ℕ) (z : ↥Q.sites) : Prop :=
  ∀ j : Fin d, Q.lo j + (r : ℤ) ≤ z.1 j ∧ z.1 j + (r : ℤ) < Q.lo j + (Q.side j : ℤ)

instance {d : ℕ} (Q : Box d) (r : ℕ) (z : ↥Q.sites) : Decidable (boxIsInteriorSite Q r z) := by
  unfold boxIsInteriorSite; infer_instance

/-- Half-open window `x₀ + (R [-ℓ/2, ℓ/2)^d ∩ ℤ^d)` restricted to `Q.sites`. -/
def boxWindowBox {d : ℕ} (Q : Box d) (R ℓ : ℝ) (x₀ : ↥Q.sites) : Finset ↥Q.sites :=
  Finset.univ.filter fun y : ↥Q.sites =>
    ∀ j : Fin d,
      -(ℓ * R / 2) ≤ ((y.1 j - x₀.1 j : ℤ) : ℝ) ∧
        ((y.1 j - x₀.1 j : ℤ) : ℝ) < ℓ * R / 2

/-- Rescaled point configuration of the other holes in `boxWindowBox Q R ℓ x₀`,
relative to `x₀` and divided by `R`. -/
def boxOtherWindowHoleConfig {d : ℕ} (Q : Box d) (R ℓ : ℝ) (hR : 0 < R)
    (x₀ : ↥Q.sites) (S : Finset (↥Q.sites × Fin 2)) : PointConfig d ℓ :=
  let H := (boxWindowBox Q R ℓ x₀).filter fun y =>
    y ≠ x₀ ∧ (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S
  let e := H.equivFin.symm
  ⟨H.card, Quotient.mk (symSetoid (Cube d ℓ) H.card) fun i =>
    ⟨fun j => (((e i).1.1 j - x₀.1 j : ℤ) : ℝ) / R, fun j => by
      have hy : (e i).1 ∈ boxWindowBox Q R ℓ x₀ := (Finset.mem_filter.mp (e i).2).1
      have hbd := (Finset.mem_filter.mp hy).2 j
      rw [abs_div, abs_of_pos hR, div_le_iff₀ hR, abs_le]
      exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩⟩⟩

/-- Fraction `ν_Q` of holes in an `n`-hole box state `σ` whose distance `D_Q` to `∂Q` is `< ⌈ℓ R⌉₊`
(Section 7.4). -/
def boxBoundaryHoleFrac {d : ℕ} (Q : Box d) (R ℓ : ℝ) (n : ℕ)
    (σ : Module.End ℂ (Fock (↥Q.sites × Fin 2))) : ℝ :=
  (n : ℝ)⁻¹ * ∑ S : Finset (↥Q.sites × Fin 2),
    basisProb σ S *
      (((emptySites S).filter fun z => ¬boxIsInteriorSite Q ⌈ℓ * R⌉₊ z).card : ℝ)

/-- Interior typical-hole expectation `T_Q(Φ)` of `n⁻¹ ∑_{D(x_i) ≥ ⌈ℓ R⌉₊} Φ_i` in box state `σ`
(Section 7.4, equation (7.9)). -/
def boxTypicalHoleAvg {d : ℕ} (Q : Box d) (R ℓ : ℝ) (hR : 0 < R) (n : ℕ)
    (Φ : PointConfig d ℓ → ℝ) (σ : Module.End ℂ (Fock (↥Q.sites × Fin 2))) : ℝ :=
  (n : ℝ)⁻¹ * ∑ S : Finset (↥Q.sites × Fin 2),
    basisProb σ S *
      ∑ x₀ ∈ (emptySites S).filter (fun z => boxIsInteriorSite Q ⌈ℓ * R⌉₊ z),
        Φ (boxOtherWindowHoleConfig Q R ℓ hR x₀ S)

/-- Interior typical-hole normalized squared spin `T_Q` in box state `σ` (Section 7.4). -/
def boxTypicalSpinAvg {d : ℕ} (Q : Box d) (R ℓ : ℝ) (n : ℕ)
    (σ : Module.End ℂ (Fock (↥Q.sites × Fin 2))) : ℝ :=
  ∑ X : Finset ↥Q.sites,
    holeSetProb σ X *
      ((n : ℝ)⁻¹ * ∑ x₀ ∈ X.filter (fun z => boxIsInteriorSite Q ⌈ℓ * R⌉₊ z),
        condBoxSpinSq σ X (boxWindowBox Q R ℓ x₀) /
          ((1 / 2 : ℝ) * ((boxWindowBox Q R ℓ x₀).card : ℝ)) ^ 2)

/-! ## Hypothesis Bundles for Upstream Parallel Modules -/

/-- **Hypothesis bundle for `Sec7Palm`:**
Existence and uniqueness of the reduced Palm determinantal point process `μ_palm` with kernel (1.5),
its Campbell–Mecke identity relative to the stationary Fermi DPP `μ_Xi` on `[-(ℓ+2)/2, (ℓ+2)/2]^d`,
and weak convergence on `PointConfig d ℓ` from convergence of factorial moments. -/
structure PalmInputs (d : Dim) (ℓ : ℝ) where
  μ_palm : ProbabilityMeasure (PointConfig d.toNat ℓ)
  is_palm : IsPalmDeterminantalProcess d ℓ μ_palm
  unique : ∀ ν : ProbabilityMeasure (PointConfig d.toNat ℓ),
    IsPalmDeterminantalProcess d ℓ ν → ν = μ_palm
  reducedPalmMeasure_campbell_mecke :
    ∀ (μ_Xi : ProbabilityMeasure (PointConfig d.toNat (ℓ + 2))),
      IsDeterminantalProcess d (kappaConst d) (ℓ + 2) μ_Xi →
      ∀ (n : ℕ), 1 ≤ n → ∀ (φ : (Fin n → Cube d.toNat ℓ) → ℂ), Continuous φ →
        Integrable (campbellMeckeSumC ℓ (factorialSum φ))
          (μ_Xi : Measure (PointConfig d.toNat (ℓ + 2))) ∧
        ∫ ζ, factorialSum φ ζ ∂(μ_palm : Measure (PointConfig d.toNat ℓ)) =
          ((rhoStarConst d : ℝ) : ℂ)⁻¹ *
            ∫ ξ, campbellMeckeSumC ℓ (factorialSum φ) ξ
              ∂(μ_Xi : Measure (PointConfig d.toNat (ℓ + 2)))
  tendsto_palm_of_factorialMoments :
    ∀ (μs : ℕ → ProbabilityMeasure (PointConfig d.toNat ℓ)),
      (∃ C : ℝ, 0 ≤ C ∧ ∀ (k n : ℕ), 1 ≤ n →
        ∫ ξ, (Nat.descFactorial ξ.1 n : ℝ) ∂(μs k : Measure (PointConfig d.toNat ℓ)) ≤ C ^ n) →
      (∀ (n : ℕ), 1 ≤ n → ∀ (φ : (Fin n → Cube d.toNat ℓ) → ℂ), Continuous φ →
        Tendsto (fun k => ∫ ξ, factorialSum φ ξ ∂(μs k : Measure (PointConfig d.toNat ℓ)))
          atTop (𝓝 (∫ ξ, factorialSum φ ξ ∂(μ_palm : Measure (PointConfig d.toNat ℓ))))) →
      Tendsto μs atTop (𝓝 μ_palm)

/-- **Hypothesis bundle for Lemma 7.1 (`Sec3Few.lemma_7_1`):**
Uniform-in-density measurement + retained-excess coherent-state decomposition at chemical potential
`μ = κ_d R^{-2}` for any `0 < ξ < 1`, window radius `ℓ' > 0`, and composable Hook D-2/D-3/D-5 scale
bounds `(η_bound, μ_bound)`. -/
structure Lem71Inputs (d : Dim) where
  lemma_7_1 :
    ∀ (ξ ℓ' : ℝ), 0 < ξ → ξ < 1 → 0 < ℓ' →
      ∀ (η_bound : ℕ → ℝ), (∀ k, 1 ≤ k → 0 < η_bound k) →
      ∀ (μ_bound : ℕ → ℝ → ℝ), (∀ k r, 1 ≤ k → 0 < r → 0 < μ_bound k r) →
      ∃ (R_ξ : ℝ) (n₀ : ℕ) (η_scale : ℝ),
        0 < R_ξ ∧ 1 ≤ n₀ ∧ 0 < η_scale ∧ η_scale ≤ η_bound n₀ ∧
        ∀ (L : ℕ) [NeZero L], IsEvenTorusSize L →
        ∀ (U : ℝ), 0 < U →
          let R := polaronR d U
          let μ := kappaConst d * R ^ (-2 : ℤ)
          R_ξ ≤ R → R_ξ * R ≤ (L : ℝ) →
          ∀ (h : ℕ), 1 ≤ h → h ≤ torusSites d L →
            (h : ℝ) * R ^ d.toReal / (torusSites d L : ℝ) ≤ rhoStarConst d →
          ∀ (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
            ρ.IsPositive → LinearMap.trace ℂ _ ρ = 1 →
            LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
              electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) →
            stateDopingY d L U h ρ ≤ (kappaConst d + 1) * (h : ℝ) * R ^ (-2 : ℤ) →
            μ ≤ μ_bound n₀ η_scale ∧
            ∃ (s₀ M : ℕ) (w : Fin M → ℝ)
              (ρs : Fin M → Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
              (Ωs : Fin M → Finset (Site d.toNat L))
              (nW : Fin M → ℕ)
              (center : ∀ s, Fin (nW s) → Site d.toNat L)
              (side : ∀ s, Fin (nW s) → ℝ)
              (η : ∀ s, Fin (nW s) → Site d.toNat L → ℝ)
              (mL : Fin M → ℕ)
              (pw : ∀ s, Fin (mL s) → ℝ)
              (χ_tor : ∀ s, Fin (mL s) → Site d.toNat L → Fin 2 → ℂ)
              (Γ : ∀ s, Fin (mL s) → ∀ (i : Fin (nW s)),
                let Qi := windowBox d L R (side s i / R) (center s i)
                let Ωzi := liftTorusBox d L (center s i) (Ωs s ∩ Qi)
                Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ)
              (B_flip : ∀ s, Fin (mL s) → Finset (Site d.toNat L))
              (ρ_hole : ∀ s, Fin (mL s) → Module.End ℂ (Fock (Site d.toNat L)))
              (nCell : Fin M → ℕ)
              (cellOf : ∀ s, Site d.toNat L → Fin (nCell s))
              (cellDir : ∀ s, Fin (mL s) → Fin (nCell s) → Fin 3 → ℝ),
              let Qi := fun s i => windowBox d L R (side s i / R) (center s i)
              let Ωzi := fun s i => liftTorusBox d L (center s i) (Ωs s ∩ Qi s i)
              let χ := fun s ω i (z : Fin d.toNat → ℤ) =>
                χ_tor s ω (fun j => center s i j + (z j : ZMod L))
              1 ≤ s₀ ∧
              η_scale / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ∧
              Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ≤ η_scale ∧
              (∀ s, 0 ≤ w s) ∧ (∑ s, w s = 1) ∧
              (∀ s, (ρs s).IsPositive ∧ LinearMap.trace ℂ _ (ρs s) = 1 ∧
                LinearMap.range (ρs s) ≤ projectedSpace (Site d.toNat L) ⊓
                  electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) ∧
              (∀ X : Finset (Site d.toNat L),
                holeSetProb ρ X = ∑ s, w s * holeSetProb (ρs s) X) ∧
              (∀ x y : Site d.toNat L,
                |stateExpect (spinDotOp x y) ρ - ∑ s, w s * stateExpect (spinDotOp x y) (ρs s)| ≤ ξ) ∧
              (∀ (X : Finset (Site d.toNat L)) (x y : Site d.toNat L),
                |stateExpect (holeSetProj X * spinDotOp x y * holeSetProj X) ρ -
                  ∑ s, w s * stateExpect (holeSetProj X * spinDotOp x y * holeSetProj X) (ρs s)| ≤
                  ξ * holeSetProb ρ X) ∧
              (∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) ≤ ξ * (h : ℝ)) ∧
              (∑ s, w s * ∑ ω, pw s ω * ∑ i,
                  excessX d n₀ s₀ μ (Ωzi s i) (χ s ω i) (Γ s ω i) ≤
                stateDopingY d L U h ρ - kappaConst d * (h : ℝ) * R ^ (-2 : ℤ) +
                  ξ * (torusSites d L : ℝ) * exchangeJ U) ∧
              (∀ s,
                (∀ i, 0 < side s i ∧ side s i < (L : ℝ) / 2) ∧
                (∀ i x, 0 ≤ η s i x ∧ η s i x ≤ 1) ∧
                (∀ x, ∑ i, (η s i x) ^ 2 = 1) ∧
                (∀ i x, η s i x ≠ 0 → x ∈ Qi s i) ∧
                (∑ i, ((Qi s i).card : ℝ)) / (torusSites d L : ℝ) ≤ 1 + ξ ∧
                ((Finset.univ.filter fun x : Site d.toNat L =>
                    ¬∃ i, ∀ y ∈ windowBox d L R ℓ' x, η s i y = 1).card : ℝ) /
                  (torusSites d L : ℝ) ≤ ξ ∧
                (∀ ω, 0 ≤ pw s ω) ∧ (∑ ω, pw s ω = 1) ∧
                (∀ ω x, ∑ a : Fin 2, ‖χ_tor s ω x a‖ ^ 2 = 1) ∧
                (∀ ω i, IsAdmissibleGamma (Ωzi s i) (χ s ω i) (Γ s ω i)) ∧
                (∀ ω i, VanishesOn (liftTorusBox d L (center s i) (B_flip s ω ∩ Ωs s ∩ Qi s i))
                  (Γ s ω i)) ∧
                (∀ ω, (ρ_hole s ω).IsPositive ∧
                  LinearMap.trace ℂ _ (ρ_hole s ω) = 1 ∧
                  LinearMap.range (ρ_hole s ω) ≤ electronSector (Site d.toNat L) h) ∧
                (∀ X : Finset (Site d.toNat L),
                  holeSetProb (ρs s) X = ∑ ω, pw s ω * basisProb (ρ_hole s ω) X) ∧
                (∀ ω (i : Fin (nW s)) (p q : ↥(Ωzi s i) × Fin 2),
                  let xp : Site d.toNat L := fun j => center s i j + (p.1.1 j : ZMod L)
                  let xq : Site d.toNat L := fun j => center s i j + (q.1.1 j : ZMod L)
                  Γ s ω i p q =
                    (η s i xp : ℂ) * χ_tor s ω xp p.2 *
                      LinearMap.trace ℂ (Fock (Site d.toNat L))
                        (create xq * annihilate xp * ρ_hole s ω) *
                      (η s i xq : ℂ) * conj (χ_tor s ω xq q.2)) ∧
                (∀ ω c, ∑ a : Fin 3, (cellDir s ω c a) ^ 2 = 1) ∧
                (∀ ω x, cellDir s ω (cellOf s x) = HubbardFerro.blochVec (χ_tor s ω x)) ∧
                (∀ c (x y : Site d.toNat L), cellOf s x = c → cellOf s y = c →
                  (torusMaxDist x y : ℝ) ≤ ξ * R) ∧
                (∀ ω (X : Finset (Site d.toNat L)), basisProb (ρ_hole s ω) X ≠ 0 →
                  ∀ c : Fin (nCell s),
                    2 * ((Finset.univ.filter fun x => cellOf s x = c ∧ x ∈ B_flip s ω).card) ≤
                      (Finset.univ.filter fun x => cellOf s x = c ∧ x ∉ X).card) ∧
                (∀ (X : Finset (Site d.toNat L)) (I_W : Finset (Fin (nCell s))),
                  let Dc := fun c => Finset.univ.filter fun x : Site d.toNat L => cellOf s x = c
                  let W_inner := I_W.biUnion Dc
                  (∑ ω, pw s ω * basisProb (ρ_hole s ω) X *
                    (∑ a : Fin 3,
                      (∑ c ∈ I_W,
                        ((((Dc c \ X).card : ℝ) / 2 -
                          ((Dc c ∩ B_flip s ω).card : ℝ) + 1) *
                          cellDir s ω c a)) ^ 2)) -
                    (∑ c ∈ I_W, (((Dc c \ X).card : ℝ) / 2 + 1) ^ 2) * holeSetProb (ρs s) X ≤
                  stateExpect (holeSetProj X * boxSpinSq W_inner * holeSetProj X) (ρs s)))

/-- **Hypothesis bundle for `Sec4Boxes` + `Sec5Localize` + `Sec6Upper`:**
Combines Proposition 4.2 (`prop:box`), Lemma 4.1 state-tiling (`lem:insert`), Proposition 5.1
(`prop:localize`), and the Section 6 energy upper bound (1.3). -/
structure BoxLocInputs (d : Dim) where
  prop_4_2 :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ (M ζ : ℝ), 1 ≤ M → 0 < ζ → ζ < 1 →
        ∃ R₀ : ℝ, 0 < R₀ ∧
          ∀ (U : ℝ), 0 < U → R₀ ≤ polaronR d U →
            let q := ⌈M * polaronR d U⌉₊
            ∀ (Q : Box d.toNat), (∀ j, q ≤ Q.side j ∧ Q.side j ≤ 2 * q) →
              ∀ n : ℕ, 1 ≤ n → n ≤ Q.sites.card →
                kappaConst d * (n : ℝ) + c₂ * (n : ℝ) ^ (1 - 1 / d.toReal) - ζ * (n : ℝ) ≤
                  polaronR d U ^ 2 *
                    (boxEnergy Q (exchangeJ U) n +
                      exchangeDensity d.toNat * exchangeJ U * (Q.sites.card : ℝ))
  lem_4_1_state :
    ∃ C_ins : ℝ, 0 < C_ins ∧
      ∀ (ℓ : ℝ), 0 < ℓ →
      ∀ (U : ℝ) (hU : 0 < U) (q : ℕ), 1 ≤ q →
      ∀ (Q : Box d.toNat), (∀ j, q ≤ Q.side j ∧ Q.side j ≤ 2 * q) →
      ∀ (n : ℕ) (hn1 : 1 ≤ n) (hnQ : n ≤ Q.sites.card),
      ∀ (σ : Module.End ℂ (Fock (↥Q.sites × Fin 2))),
        σ.IsPositive → LinearMap.trace ℂ _ σ = 1 →
        LinearMap.range σ ≤ projectedSpace ↥Q.sites ⊓
          electronSector (↥Q.sites × Fin 2) (Q.sites.card - n) →
      ∀ (L' : ℕ) [NeZero L'], IsEvenTorusSize L' → 2 * q < L' →
        (∀ j, 2 * Q.side j ∣ L') →
      ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmN : m * Q.sites.card ≤ torusSites d L'),
        ∃ (ρ' : Module.End ℂ (Fock (Site d.toNat L' × Fin 2)))
          (hpos' : ρ'.IsPositive)
          (htr' : LinearMap.trace ℂ _ ρ' = 1)
          (hsupp' : LinearMap.range ρ' ≤ projectedSpace (Site d.toNat L') ⊓
            electronSector (Site d.toNat L' × Fin 2) (torusSites d L' - m * n)),
          stateDopingY d L' U (m * n) ρ' ≤
            (m : ℝ) *
              (stateExpect (boxHamiltonian Q (exchangeJ U) n) σ +
                exchangeDensity d.toNat * exchangeJ U * (Q.sites.card : ℝ) +
                C_ins * exchangeJ U * (q : ℝ) ^ (d.toNat - 1)) ∧
          (∀ (Φ : PointConfig d.toNat ℓ → ℝ), Continuous Φ → (∀ ζ, |Φ ζ| ≤ 1) →
            |(∫ ζ, Φ ζ ∂(typicalHoleProcessLaw d L' (polaronR d U) ℓ (polaronR_pos d hU)
                (m * n) (Nat.mul_pos hm1 hn1)
                ((Nat.mul_le_mul_left m hnQ).trans hmN)
                ρ' hpos' htr' hsupp' : Measure (PointConfig d.toNat ℓ))) -
              boxTypicalHoleAvg Q (polaronR d U) ℓ (polaronR_pos d hU) n Φ σ| ≤
              boxBoundaryHoleFrac Q (polaronR d U) ℓ n σ) ∧
          |typicalHoleSpinNorm d L' (polaronR d U) ℓ (m * n) ρ' -
              boxTypicalSpinAvg Q (polaronR d U) ℓ n σ| ≤
            3 * boxBoundaryHoleFrac Q (polaronR d U) ℓ n σ
  prop_5_1 :
    ∃ C_loc : ℝ, 0 < C_loc ∧
      ∀ (ℓ : ℝ), 0 < ℓ →
      ∀ (L : ℕ) [NeZero L], IsEvenTorusSize L →
      ∀ (U : ℝ) (hU : 0 < U) (h : ℕ) (hh1 : 1 ≤ h) (hhN : h ≤ torusSites d L),
      ∀ (w q : ℕ), 1 ≤ w → w + ⌈ℓ * polaronR d U⌉₊ ≤ q → 2 * q < L →
      ∀ (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
        (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1)
        (hsupp : LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
          electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)),
        let R := polaronR d U
        let t := w + ⌈ℓ * R⌉₊
        ∃ (K_box M_loc : ℕ)
          (Q : Fin K_box → Box d.toNat)
          (p_loc : Fin M_loc → ℝ)
          (n_box : Fin M_loc → Fin K_box → ℕ)
          (σ_box : Fin M_loc → ∀ b, Module.End ℂ (Fock (↥(Q b).sites × Fin 2))),
          (∀ b j, q ≤ (Q b).side j ∧ (Q b).side j ≤ 2 * q) ∧
          (∀ α, 0 ≤ p_loc α) ∧ (∑ α, p_loc α = 1) ∧
          (∀ α, ∑ b, n_box α b ≤ h) ∧
          (∀ α b, n_box α b ≤ (Q b).sites.card) ∧
          (∀ α b, 1 ≤ n_box α b →
            (σ_box α b).IsPositive ∧ LinearMap.trace ℂ _ (σ_box α b) = 1 ∧
              LinearMap.range (σ_box α b) ≤ projectedSpace ↥(Q b).sites ⊓
                electronSector (↥(Q b).sites × Fin 2) ((Q b).sites.card - n_box α b)) ∧
          (∑ α, p_loc α * ((h : ℝ) - ∑ b, (n_box α b : ℝ)) ≤
            C_loc * ((w : ℝ) / (q : ℝ)) * (h : ℝ)) ∧
          (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
              (n_box α b : ℝ) * boxBoundaryHoleFrac (Q b) R ℓ (n_box α b) (σ_box α b) ≤
            C_loc * ((t : ℝ) / (q : ℝ)) * (h : ℝ)) ∧
          ((∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
              (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box α b)) (σ_box α b) +
                exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ) -
                C_loc * exchangeJ U * (q : ℝ) ^ (d.toNat - 1))) -
            C_loc * (h : ℝ) / ((w : ℝ) * (q : ℝ)) ≤
            stateDopingY d L U h ρ) ∧
          (∀ (Φ : PointConfig d.toNat ℓ → ℝ), Continuous Φ → (∀ ζ, |Φ ζ| ≤ 1) →
            |(∫ ζ, Φ ζ ∂(typicalHoleProcessLaw d L R ℓ (polaronR_pos d hU) h hh1 hhN
                ρ hpos htr hsupp : Measure (PointConfig d.toNat ℓ))) -
              (h : ℝ)⁻¹ * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
                (n_box α b : ℝ) *
                  boxTypicalHoleAvg (Q b) R ℓ (polaronR_pos d hU) (n_box α b) Φ (σ_box α b)| ≤
              C_loc * ((t : ℝ) / (q : ℝ))) ∧
          |typicalHoleSpinNorm d L R ℓ h ρ -
              (h : ℝ)⁻¹ * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
                (n_box α b : ℝ) * boxTypicalSpinAvg (Q b) R ℓ (n_box α b) (σ_box α b)| ≤
            C_loc * ((t : ℝ) / (q : ℝ))
  upper_bound :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ ζ : ℝ, 0 < ζ → ∃ U_ζ C_ζ : ℝ, 0 < U_ζ ∧ 0 < C_ζ ∧
        ∀ (L : ℕ) [NeZero L] (U : ℝ), IsEvenTorusSize L → U_ζ ≤ U →
          C_ζ * polaronR d U ≤ (L : ℝ) →
          ∀ h : ℕ, 1 ≤ h →
            (h : ℝ) < rhoStarConst d * polaronR d U ^ (-d.toReal) * (torusSites d L : ℝ) →
            polaronR d U ^ 2 * torusX d L U h ≤
              kappaConst d * (h : ℝ) + C₀ * (h : ℝ) ^ (1 - 1 / d.toReal) + ζ * (h : ℝ) ∧
            polaronR d U ^ 2 * torusY d L U h ≤
              kappaConst d * (h : ℝ) + C₀ * (h : ℝ) ^ (1 - 1 / d.toReal)

/-! ## Helper Lemmas for Section 7.4 (Theorem 1.5) -/

lemma stateExpect_spectral_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Module.End ℂ (Fock ι)) (hpos : ρ.IsPositive) :
    ∃ (k : ℕ) (w : Fin k → ℝ) (ψ : Fin k → Fock ι),
      (∀ i, 0 ≤ w i) ∧
      (∀ i, ‖ψ i‖ = 1) ∧
      (∀ i, ρ (ψ i) = (w i : ℂ) • ψ i) ∧
      (∀ A : Module.End ℂ (Fock ι),
        stateExpect A ρ = ∑ i : Fin k, w i * (⟪ψ i, A (ψ i)⟫_ℂ).re) := by
  have hsym : ρ.IsSymmetric := hpos.isSymmetric
  let k := Module.finrank ℂ (Fock ι)
  have hk : Module.finrank ℂ (Fock ι) = k := rfl
  let b : OrthonormalBasis (Fin k) ℂ (Fock ι) := hsym.eigenvectorBasis hk
  let w : Fin k → ℝ := hsym.eigenvalues hk
  refine ⟨k, w, fun i => b i, fun i => hpos.nonneg_eigenvalues hk i,
    fun i => b.orthonormal.1 i, fun i => hsym.apply_eigenvectorBasis hk i, fun A => ?_⟩
  unfold stateExpect
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis (A * ρ), Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdiag : Matrix.diag (LinearMap.toMatrix b.toBasis b.toBasis (A * ρ)) i =
      (w i : ℂ) * ⟪b i, A (b i)⟫_ℂ := by
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
      Module.End.mul_apply]
    rw [show ρ (b i) = (w i : ℂ) • b i from hsym.apply_eigenvectorBasis hk i,
      map_smul, inner_smul_right]
  rw [hdiag, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma groundEnergy_le_stateExpect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Module.End ℂ (Fock ι)) (K : Submodule ℂ (Fock ι))
    (ρ : Module.End ℂ (Fock ι))
    (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ (Fock ι) ρ = 1)
    (hsupp : LinearMap.range ρ ≤ K) :
    groundEnergy A K ≤ stateExpect A ρ := by
  obtain ⟨k, w, ψ, hw, hψ1, heig, hexp⟩ := stateExpect_spectral_decomp ρ hpos
  have hwsum : ∑ i : Fin k, w i = 1 := by
    have h1 : stateExpect (1 : Module.End ℂ (Fock ι)) ρ = 1 := by
      unfold stateExpect; rw [one_mul, htr, Complex.one_re]
    rw [hexp 1] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.End.one_apply, inner_self_eq_norm_sq_to_K, hψ1 i]
    simp
  have hbdd : BddBelow {r : ℝ | ∃ φ : Fock ι, φ ∈ K ∧ ‖φ‖ = 1 ∧ r = (⟪φ, A φ⟫_ℂ).re} := by
    refine ⟨-‖LinearMap.toContinuousLinearMap A‖, ?_⟩
    rintro r ⟨φ, _, hφ1, rfl⟩
    have h1 : |(⟪φ, A φ⟫_ℂ).re| ≤ ‖LinearMap.toContinuousLinearMap A‖ := by
      calc |(⟪φ, A φ⟫_ℂ).re| ≤ ‖⟪φ, A φ⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖φ‖ * ‖A φ‖ := norm_inner_le_norm _ _
        _ ≤ ‖φ‖ * (‖LinearMap.toContinuousLinearMap A‖ * ‖φ‖) :=
            mul_le_mul_of_nonneg_left ((LinearMap.toContinuousLinearMap A).le_opNorm φ) (norm_nonneg _)
        _ = ‖LinearMap.toContinuousLinearMap A‖ := by rw [hφ1]; ring
    exact neg_le_of_abs_le h1
  rw [hexp A]
  calc groundEnergy A K = (∑ i : Fin k, w i) * groundEnergy A K := by rw [hwsum, one_mul]
    _ = ∑ i : Fin k, w i * groundEnergy A K := Finset.sum_mul _ _ _
    _ ≤ ∑ i : Fin k, w i * (⟪ψ i, A (ψ i)⟫_ℂ).re := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hwi : w i = 0
        · simp [hwi]
        · have hmem : ψ i ∈ K := by
            have hwi_c : (w i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwi
            have heq : ψ i = (w i : ℂ)⁻¹ • ρ (ψ i) := by
              rw [heig i, inv_smul_smul₀ hwi_c]
            rw [heq]
            exact K.smul_mem _ (hsupp (LinearMap.mem_range_self ρ (ψ i)))
          exact mul_le_mul_of_nonneg_left (csInf_le hbdd ⟨ψ i, hmem, hψ1 i, rfl⟩) (hw i)

lemma stateDopingY_eq_torusY_of_isTJGround (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ)
    {ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))}
    (hgr : IsTJGround d L U h ρ) :
    stateDopingY d L U h ρ = torusY d L U h := by
  unfold stateDopingY torusY excessY torusF tJEnergy
  rw [hgr.2.2.2]
  ring

lemma boxBoundaryHoleFrac_nonneg {d : ℕ} (Q : Box d) (R ℓ : ℝ) (n : ℕ)
    {σ : Module.End ℂ (Fock (↥Q.sites × Fin 2))} (hpos : σ.IsPositive) :
    0 ≤ boxBoundaryHoleFrac Q R ℓ n σ := by
  unfold boxBoundaryHoleFrac
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun S _ => mul_nonneg (basisProb_nonneg hpos S) (Nat.cast_nonneg _))

lemma polaronR_of_U_formula (d : Dim) {R_t : ℝ} (hR : 0 < R_t) :
    0 < 4 * R_t ^ (d.toReal + 2) ∧
      polaronR d (4 * R_t ^ (d.toReal + 2)) = R_t := by
  have hd2 : 0 < d.toReal + 2 := by have := dim_toReal_pos d; linarith
  have hU : 0 < 4 * R_t ^ (d.toReal + 2) := by positivity
  refine ⟨hU, ?_⟩
  unfold polaronR exchangeJ
  have hdiv : 4 / (4 * R_t ^ (d.toReal + 2)) = (R_t ^ (d.toReal + 2))⁻¹ := by
    field_simp
  rw [hdiv, Real.inv_rpow (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le]
  have hexp : (d.toReal + 2) * (-(1 : ℝ) / (d.toReal + 2)) = -1 := by
    field_simp [hd2.ne']
  rw [hexp, Real.rpow_neg_one, inv_inv]

lemma card_box_sites_le {d : ℕ} (Q : Box d) {B : ℕ} (hside : ∀ j, Q.side j ≤ B) :
    Q.sites.card ≤ B ^ d := by
  unfold Box.sites
  rw [Fintype.card_piFinset]
  calc ∏ j : Fin d, (Finset.Ico (Q.lo j) (Q.lo j + (Q.side j : ℤ))).card
      = ∏ j : Fin d, Q.side j := by
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [Int.card_Ico]
    _ ≤ ∏ _j : Fin d, B :=
        Finset.prod_le_prod fun j _ => hside j
    _ = B ^ d := by simp

lemma polaronR_sq_mul_exchangeJ (d : Dim) {U : ℝ} (hU : 0 < U) :
    polaronR d U ^ 2 * exchangeJ U = (polaronR d U ^ d.toNat)⁻¹ := by
  have hJ : 0 < exchangeJ U := div_pos (by norm_num) hU
  have hR : 0 < polaronR d U := polaronR_pos d hU
  have hd2 : d.toReal + 2 ≠ 0 := by have := dim_toReal_pos d; linarith
  have hJ_eq : exchangeJ U = polaronR d U ^ (-(d.toReal + 2)) := by
    unfold polaronR
    rw [← Real.rpow_mul hJ.le]
    have hexp : -(1 : ℝ) / (d.toReal + 2) * -(d.toReal + 2) = 1 := by
      field_simp [hd2]
    rw [hexp, Real.rpow_one]
  have hnat : (d.toNat : ℝ) = d.toReal := by cases d <;> rfl
  rw [hJ_eq, ← Real.rpow_natCast (polaronR d U) 2, ← Real.rpow_add hR]
  have hexp2 : ((2 : ℕ) : ℝ) + -(d.toReal + 2) = -(d.toNat : ℝ) := by
    rw [hnat]; push_cast; ring
  rw [hexp2, Real.rpow_neg hR.le, Real.rpow_natCast]

/-! ## Step 1 Proved Lemmas for Proposition 7.2 (Section 7.3) -/

/-- Step 1 of Proposition 7.2 (equations (7.2)–(7.3)): choosing `ξ = (1 - ε) ε c` yields
`0 < ξ < 1`, `ξ N ≤ ε h R^d`, `E_* X(Γ) ≤ 2 ε h R^{-2}`, and `E_out ≤ ε h`. -/
lemma step1_xi_and_retained_excess_le (d : Dim) (L : ℕ) [NeZero L]
    {U : ℝ} (hU : 0 < U) (h : ℕ)
    {ε c Y_val E_exc E_out : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hc0 : 0 < c) (hc_up : c ≤ rhoStarConst d / 2)
    (hdens : |((h : ℝ) * polaronR d U ^ d.toReal) / (torusSites d L : ℝ) - c| ≤ ε * c)
    (henergy : Y_val ≤ (kappaConst d + ε) * (h : ℝ) * polaronR d U ^ (-2 : ℤ))
    (hexc_lem71 : E_exc ≤ Y_val - kappaConst d * (h : ℝ) * polaronR d U ^ (-2 : ℤ) +
      ((1 - ε) * ε * c) * (torusSites d L : ℝ) * exchangeJ U)
    (hout_lem71 : E_out ≤ ((1 - ε) * ε * c) * (h : ℝ)) :
    0 < (1 - ε) * ε * c ∧
    (1 - ε) * ε * c < 1 ∧
    ((1 - ε) * ε * c) * (torusSites d L : ℝ) ≤ ε * (h : ℝ) * polaronR d U ^ d.toReal ∧
    E_exc ≤ 2 * ε * (h : ℝ) * polaronR d U ^ (-2 : ℤ) ∧
    E_out ≤ ε * (h : ℝ) := by
  have hρ_lt1 : rhoStarConst d < 1 := rhoStar_lt_one d
  have hc_lt1 : c < 1 := by linarith
  have h1mε : 0 < 1 - ε := by linarith
  have hξ_pos : 0 < (1 - ε) * ε * c := mul_pos (mul_pos h1mε hε0) hc0
  have hξ_lt1 : (1 - ε) * ε * c < 1 := by
    have h1 : (1 - ε) * ε ≤ 1 := by nlinarith
    nlinarith
  have hN_pos : (0 : ℝ) < (torusSites d L : ℝ) := by
    unfold torusSites
    exact_mod_cast Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne L))
  have hdens_low : (1 - ε) * c ≤ ((h : ℝ) * polaronR d U ^ d.toReal) / (torusSites d L : ℝ) := by
    have h1 := (abs_le.mp hdens).1
    linarith
  have hN_bound : (1 - ε) * c * (torusSites d L : ℝ) ≤ (h : ℝ) * polaronR d U ^ d.toReal :=
    (le_div_iff₀ hN_pos).mp hdens_low
  have hξN : ((1 - ε) * ε * c) * (torusSites d L : ℝ) ≤
      ε * (h : ℝ) * polaronR d U ^ d.toReal := by
    have hm := mul_le_mul_of_nonneg_left hN_bound hε0.le
    linarith [show ε * ((1 - ε) * c * (torusSites d L : ℝ)) =
        ((1 - ε) * ε * c) * (torusSites d L : ℝ) by ring,
      show ε * ((h : ℝ) * polaronR d U ^ d.toReal) =
        ε * (h : ℝ) * polaronR d U ^ d.toReal by ring]
  have hR_pos : 0 < polaronR d U := polaronR_pos d hU
  have hnat : (d.toNat : ℝ) = d.toReal := by cases d <;> rfl
  have hRd_eq : polaronR d U ^ d.toReal = polaronR d U ^ d.toNat := by
    rw [← hnat, Real.rpow_natCast]
  have hRinv : polaronR d U ^ (-2 : ℤ) = (polaronR d U ^ 2)⁻¹ := polaronR_inv_sq d hU
  have hJR : polaronR d U ^ 2 * exchangeJ U = (polaronR d U ^ d.toNat)⁻¹ :=
    polaronR_sq_mul_exchangeJ d hU
  have hJ_pos : 0 < exchangeJ U := div_pos (by norm_num) hU
  have hξNJ : ((1 - ε) * ε * c) * (torusSites d L : ℝ) * exchangeJ U ≤
      ε * (h : ℝ) * polaronR d U ^ (-2 : ℤ) := by
    have hm := mul_le_mul_of_nonneg_right hξN hJ_pos.le
    have hrhs : ε * (h : ℝ) * polaronR d U ^ d.toReal * exchangeJ U =
        ε * (h : ℝ) * polaronR d U ^ (-2 : ℤ) := by
      rw [hRd_eq, hRinv]
      have hJ_eq : exchangeJ U = (polaronR d U ^ d.toNat)⁻¹ * (polaronR d U ^ 2)⁻¹ := by
        calc exchangeJ U = (polaronR d U ^ 2 * exchangeJ U) * (polaronR d U ^ 2)⁻¹ := by
              field_simp [hR_pos.ne']
          _ = (polaronR d U ^ d.toNat)⁻¹ * (polaronR d U ^ 2)⁻¹ := by rw [hJR]
      rw [hJ_eq]
      field_simp [hR_pos.ne']
    rwa [hrhs] at hm
  have hexc_le : E_exc ≤ 2 * ε * (h : ℝ) * polaronR d U ^ (-2 : ℤ) := by
    have hY_sub : Y_val - kappaConst d * (h : ℝ) * polaronR d U ^ (-2 : ℤ) ≤
        ε * (h : ℝ) * polaronR d U ^ (-2 : ℤ) := by
      linarith [henergy, show (kappaConst d + ε) * (h : ℝ) * polaronR d U ^ (-2 : ℤ) -
        kappaConst d * (h : ℝ) * polaronR d U ^ (-2 : ℤ) =
        ε * (h : ℝ) * polaronR d U ^ (-2 : ℤ) by ring]
    linarith [hexc_lem71, hY_sub, hξNJ]
  have hout_le : E_out ≤ ε * (h : ℝ) := by
    have h1 : (1 - ε) * c ≤ 1 := by nlinarith
    have hm := mul_le_mul_of_nonneg_right h1 (mul_nonneg hε0.le (Nat.cast_nonneg h))
    linarith [hout_lem71, show ((1 - ε) * c) * (ε * (h : ℝ)) =
      ((1 - ε) * ε * c) * (h : ℝ) by ring]
  exact ⟨hξ_pos, hξ_lt1, hξN, hexc_le, hout_le⟩

/-- Step 1 of Proposition 7.2 (plateau complement volume bound via Hook D-4):
the sum over `i` of `#{x ∈ Ω ∩ Q_i : W_{ℓ'}(x) ⊈ {η_i = 1}}` is at most `2 ξ N`. -/
lemma step1_plateau_complement_card_le (d : Dim) (L : ℕ) [NeZero L]
    {R ℓ' ξ : ℝ} (hR : 0 < R) (hℓ' : 0 < ℓ')
    {nW : ℕ} (Qi : Fin nW → Finset (Site d.toNat L))
    (η : Fin nW → Site d.toNat L → ℝ)
    (hsum : ∀ x, ∑ i : Fin nW, (η i x) ^ 2 = 1)
    (hsupp_η : ∀ i x, η i x ≠ 0 → x ∈ Qi i)
    (hvol_Q : (∑ i : Fin nW, ((Qi i).card : ℝ)) / (torusSites d L : ℝ) ≤ 1 + ξ)
    (hbad_plat : ((Finset.univ.filter fun x : Site d.toNat L =>
        ¬∃ i : Fin nW, ∀ y ∈ windowBox d L R ℓ' x, η i y = 1).card : ℝ) /
      (torusSites d L : ℝ) ≤ ξ)
    (Ω : Finset (Site d.toNat L)) :
    ∑ i : Fin nW, (((Ω ∩ Qi i).filter (fun x =>
        ¬∀ y ∈ windowBox d L R ℓ' x, η i y = 1)).card : ℝ) ≤
      2 * ξ * (torusSites d L : ℝ) := by
  have hN_pos : (0 : ℝ) < (torusSites d L : ℝ) := by
    unfold torusSites
    exact_mod_cast Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne L))
  have hself_mem : ∀ x : Site d.toNat L, x ∈ windowBox d L R ℓ' x := by
    intro x
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
    have h0 : torusCoord (x j - x j) = 0 := by
      rw [sub_self]
      unfold torusCoord
      simp
    rw [h0, Int.cast_zero, abs_zero]
    exact div_nonneg (mul_nonneg hℓ'.le hR.le) zero_le_two
  let P : Fin nW → Finset (Site d.toNat L) := fun i =>
    Finset.univ.filter fun x => ∀ y ∈ windowBox d L R ℓ' x, η i y = 1
  have hP_sub_Q : ∀ i : Fin nW, P i ⊆ Qi i := by
    intro i x hx
    have h1 : η i x = 1 := (Finset.mem_filter.mp hx).2 x (hself_mem x)
    exact hsupp_η i x (by rw [h1]; exact one_ne_zero)
  have hP_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin nW))) P := by
    have hpair := hook_D4_pairwise_disjoint_eta_eq_one η hsum
    intro i _ j _ hij
    change Disjoint (P i) (P j)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have h1 : η i x = 1 := (Finset.mem_filter.mp hxi).2 x (hself_mem x)
    have h2 : η j x = 1 := (Finset.mem_filter.mp hxj).2 x (hself_mem x)
    exact Set.disjoint_left.mp (hpair hij) h1 h2
  have hcard_union : (Finset.univ.biUnion P).card = ∑ i : Fin nW, (P i).card :=
    Finset.card_biUnion hP_disj
  let Bad := Finset.univ.filter fun x : Site d.toNat L =>
    ¬∃ i : Fin nW, ∀ y ∈ windowBox d L R ℓ' x, η i y = 1
  have huniv_le : Fintype.card (Site d.toNat L) ≤ (Finset.univ.biUnion P).card + Bad.card := by
    have hsub : (Finset.univ : Finset (Site d.toNat L)) ⊆ Finset.univ.biUnion P ∪ Bad := by
      intro x _
      by_cases hex : ∃ i : Fin nW, ∀ y ∈ windowBox d L R ℓ' x, η i y = 1
      · obtain ⟨i, hi⟩ := hex
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, hi⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hex⟩)
    calc Fintype.card (Site d.toNat L) = (Finset.univ : Finset (Site d.toNat L)).card :=
          (Finset.card_univ).symm
      _ ≤ (Finset.univ.biUnion P ∪ Bad).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.biUnion P).card + Bad.card := Finset.card_union_le _ _
  have hN_card : (Fintype.card (Site d.toNat L) : ℝ) = (torusSites d L : ℝ) := by
    unfold torusSites Site
    simp
  have hsum_P_ge : (1 - ξ) * (torusSites d L : ℝ) ≤ ∑ i : Fin nW, ((P i).card : ℝ) := by
    have hbad_le : (Bad.card : ℝ) ≤ ξ * (torusSites d L : ℝ) :=
      (div_le_iff₀ hN_pos).mp hbad_plat
    have hu : (torusSites d L : ℝ) ≤ (∑ i : Fin nW, ((P i).card : ℝ)) + (Bad.card : ℝ) := by
      have h1 : (Fintype.card (Site d.toNat L) : ℝ) ≤
          ((Finset.univ.biUnion P).card : ℝ) + (Bad.card : ℝ) := by exact_mod_cast huniv_le
      rw [hN_card, hcard_union] at h1
      simpa only [Nat.cast_sum] using h1
    linarith
  have hsum_Q_le : ∑ i : Fin nW, ((Qi i).card : ℝ) ≤ (1 + ξ) * (torusSites d L : ℝ) :=
    (div_le_iff₀ hN_pos).mp hvol_Q
  have hpt : ∀ i : Fin nW,
      (((Ω ∩ Qi i).filter (fun x => ¬∀ y ∈ windowBox d L R ℓ' x, η i y = 1)).card : ℝ) ≤
        ((Qi i).card : ℝ) - ((P i).card : ℝ) := by
    intro i
    have hsub : (Ω ∩ Qi i).filter (fun x => ¬∀ y ∈ windowBox d L R ℓ' x, η i y = 1) ⊆ Qi i \ P i := by
      intro x hx
      obtain ⟨hxΩQ, hnot⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hxΩQ).2,
        fun hxP => hnot (Finset.mem_filter.mp hxP).2⟩
    have hle1 : ((Ω ∩ Qi i).filter (fun x => ¬∀ y ∈ windowBox d L R ℓ' x, η i y = 1)).card ≤
        (Qi i \ P i).card := Finset.card_le_card hsub
    have hsd : (Qi i \ P i).card + (P i).card = (Qi i).card :=
      Finset.card_sdiff_add_card_eq_card (hP_sub_Q i)
    have hle_r : (((Ω ∩ Qi i).filter (fun x => ¬∀ y ∈ windowBox d L R ℓ' x, η i y = 1)).card : ℝ) +
        ((P i).card : ℝ) ≤ ((Qi i).card : ℝ) := by
      exact_mod_cast (Nat.add_le_add_right hle1 (P i).card).trans_eq hsd
    linarith
  calc ∑ i : Fin nW, (((Ω ∩ Qi i).filter (fun x =>
          ¬∀ y ∈ windowBox d L R ℓ' x, η i y = 1)).card : ℝ)
      ≤ ∑ i : Fin nW, (((Qi i).card : ℝ) - ((P i).card : ℝ)) := Finset.sum_le_sum fun i _ => hpt i
    _ = (∑ i : Fin nW, ((Qi i).card : ℝ)) - (∑ i : Fin nW, ((P i).card : ℝ)) :=
        Finset.sum_sub_distrib _ _
    _ ≤ (1 + ξ) * (torusSites d L : ℝ) - (1 - ξ) * (torusSites d L : ℝ) := by
        linarith [hsum_Q_le, hsum_P_ge]
    _ = 2 * ξ * (torusSites d L : ℝ) := by ring

/-- Weighted finite Cauchy–Schwarz inequality for ensemble expectations in Step 1 of
Proposition 7.2: `(∑_k p_k √(a_k b_k))^2 ≤ (∑_k p_k a_k) (∑_k p_k b_k)`. -/
lemma step1_weighted_cauchy_schwarz {ι : Type*} [Fintype ι]
    (p a b : ι → ℝ)
    (hp : ∀ k, 0 ≤ p k) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) :
    (∑ k : ι, p k * Real.sqrt (a k * b k)) ^ 2 ≤
      (∑ k : ι, p k * a k) * (∑ k : ι, p k * b k) := by
  let f : ι → ℝ := fun k => Real.sqrt (p k * a k)
  let g : ι → ℝ := fun k => Real.sqrt (p k * b k)
  have hfg : ∀ k : ι, f k * g k = p k * Real.sqrt (a k * b k) := by
    intro k
    dsimp [f, g]
    rw [← Real.sqrt_mul (mul_nonneg (hp k) (ha k))]
    have heq : (p k * a k) * (p k * b k) = p k ^ 2 * (a k * b k) := by ring
    rw [heq, Real.sqrt_mul (sq_nonneg (p k)), Real.sqrt_sq (hp k)]
  have hf2 : ∀ k : ι, f k ^ 2 = p k * a k := fun k =>
    Real.sq_sqrt (mul_nonneg (hp k) (ha k))
  have hg2 : ∀ k : ι, g k ^ 2 = p k * b k := fun k =>
    Real.sq_sqrt (mul_nonneg (hp k) (hb k))
  have hnn : 0 ≤ ∑ i : ι, ∑ j : ι, (f i * g j - f j * g i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexpand :
      (∑ i : ι, ∑ j : ι, (f i * g j - f j * g i) ^ 2) =
        2 * ((∑ i : ι, f i ^ 2) * (∑ j : ι, g j ^ 2) - (∑ i : ι, f i * g i) ^ 2) := by
    have hpt : ∀ i j : ι, (f i * g j - f j * g i) ^ 2 =
        f i ^ 2 * g j ^ 2 + f j ^ 2 * g i ^ 2 - 2 * ((f i * g i) * (f j * g j)) := by
      intro i j; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ i : ι, ∑ j : ι, f i ^ 2 * g j ^ 2) =
        (∑ i : ι, f i ^ 2) * (∑ j : ι, g j ^ 2) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have h2 : (∑ i : ι, ∑ j : ι, f j ^ 2 * g i ^ 2) =
        (∑ i : ι, f i ^ 2) * (∑ j : ι, g j ^ 2) := by
      rw [Finset.sum_comm]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    have h3 : (∑ i : ι, ∑ j : ι, 2 * ((f i * g i) * (f j * g j))) =
        2 * (∑ i : ι, f i * g i) ^ 2 := by
      simp_rw [← Finset.mul_sum]
      rw [sq, Finset.sum_mul]
    rw [h1, h2, h3]
    ring
  rw [hexpand] at hnn
  simp_rw [← hfg, ← hf2, ← hg2]
  linarith

/-- Square-root / `rpow (1 / 2)` form of weighted finite Cauchy–Schwarz for Hook D-2 and Hook D-3
ensemble averages: `∑_k p_k a_k^(1/2) b_k^(1/2) ≤ √((∑_k p_k a_k) (∑_k p_k b_k))`. -/
lemma step1_weighted_rpow_half_cs {ι : Type*} [Fintype ι]
    (p a b : ι → ℝ)
    (hp : ∀ k, 0 ≤ p k) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) :
    (∑ k : ι, p k * ((a k) ^ (1 / 2 : ℝ) * (b k) ^ (1 / 2 : ℝ))) ≤
      Real.sqrt ((∑ k : ι, p k * a k) * (∑ k : ι, p k * b k)) := by
  have hterm : ∀ k : ι,
      p k * ((a k) ^ (1 / 2 : ℝ) * (b k) ^ (1 / 2 : ℝ)) =
        p k * Real.sqrt (a k * b k) := by
    intro k
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (ha k)]
  simp_rw [hterm]
  have hnn : 0 ≤ ∑ k : ι, p k * Real.sqrt (a k * b k) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hp k) (Real.sqrt_nonneg _)
  calc ∑ k : ι, p k * Real.sqrt (a k * b k)
      = Real.sqrt ((∑ k : ι, p k * Real.sqrt (a k * b k)) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt ((∑ k : ι, p k * a k) * (∑ k : ι, p k * b k)) :=
        Real.sqrt_le_sqrt (step1_weighted_cauchy_schwarz p a b hp ha hb)

/-- Ensemble aggregation of Hook D-2 single-triple error bounds (`hsDistSq`, `impurityTrace`,
out-of-Fermi trace, and volume-vs-Fermi-trace defect): converts a pointwise bound
`E_k ≤ m * (C * (α * V_k)^(1/2) * (β * X_k)^(1/2) + C * (β * X_k))` into the ensemble bound
`∑_k p_k E_k ≤ m * C * √((α ∑_k p_k V_k) (β ∑_k p_k X_k)) + m * C * β ∑_k p_k X_k`. -/
lemma step1_ensemble_d2_error_bound {ι : Type*} [Fintype ι]
    (p V X E : ι → ℝ) (m C α β : ℝ)
    (hp : ∀ k, 0 ≤ p k) (hV : ∀ k, 0 ≤ V k) (hX : ∀ k, 0 ≤ X k)
    (hm : 0 ≤ m) (hC : 0 ≤ C) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hpt : ∀ k, E k ≤ m * (C * (α * V k) ^ (1 / 2 : ℝ) * (β * X k) ^ (1 / 2 : ℝ) +
      C * (β * X k))) :
    ∑ k : ι, p k * E k ≤
      m * C * Real.sqrt ((α * ∑ k : ι, p k * V k) * (β * ∑ k : ι, p k * X k)) +
        m * C * (β * ∑ k : ι, p k * X k) := by
  have hcs := step1_weighted_rpow_half_cs p (fun k => α * V k) (fun k => β * X k) hp
    (fun k => mul_nonneg hα (hV k)) (fun k => mul_nonneg hβ (hX k))
  have hα_sum : (∑ k : ι, p k * (α * V k)) = α * ∑ k : ι, p k * V k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  have hβ_sum : (∑ k : ι, p k * (β * X k)) = β * ∑ k : ι, p k * X k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [hα_sum, hβ_sum] at hcs
  have hsum_le : ∑ k : ι, p k * E k ≤
      m * C * (∑ k : ι, p k * ((α * V k) ^ (1 / 2 : ℝ) * (β * X k) ^ (1 / 2 : ℝ))) +
        m * C * (β * ∑ k : ι, p k * X k) := by
    calc ∑ k : ι, p k * E k
        ≤ ∑ k : ι, p k * (m * (C * (α * V k) ^ (1 / 2 : ℝ) * (β * X k) ^ (1 / 2 : ℝ) +
            C * (β * X k))) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpt k) (hp k)
      _ = m * C * (∑ k : ι, p k * ((α * V k) ^ (1 / 2 : ℝ) * (β * X k) ^ (1 / 2 : ℝ))) +
            m * C * (β * ∑ k : ι, p k * X k) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring
  exact hsum_le.trans (add_le_add_left (mul_le_mul_of_nonneg_left hcs (mul_nonneg hm hC)) _)

/-- Ensemble aggregation of Hook D-3(b) vanishing-locus volume bound: converts the single-triple
inequalities `ρ_F |B_k| ≤ H_k + C₃ ρ_F (|Ω_k| B_bd,k)^(1/2)` and `c₁ γ B_bd,k ≤ X_k` into the
ensemble bound `ρ_F ∑_k p_k |B_k| ≤ ∑_k p_k H_k + C₃ ρ_F √((∑_k p_k |Ω_k|) ((c₁ γ)⁻¹ ∑_k p_k X_k))`. -/
lemma step1_ensemble_d3_vanishing_bound {ι : Type*} [Fintype ι]
    (p V B_bd B_van H X : ι → ℝ) (ρ_F C₃ c₁ γ : ℝ)
    (hp : ∀ k, 0 ≤ p k) (hV : ∀ k, 0 ≤ V k) (hBbd : ∀ k, 0 ≤ B_bd k)
    (hρ : 0 ≤ ρ_F) (hC₃ : 0 ≤ C₃) (hc₁ : 0 < c₁) (hγ : 0 < γ)
    (hbd_le : ∀ k, c₁ * γ * B_bd k ≤ X k)
    (hvan : ∀ k, ρ_F * B_van k ≤ H k + C₃ * ρ_F * (V k * B_bd k) ^ (1 / 2 : ℝ)) :
    ρ_F * (∑ k : ι, p k * B_van k) ≤
      (∑ k : ι, p k * H k) +
        C₃ * ρ_F * Real.sqrt ((∑ k : ι, p k * V k) * ((c₁ * γ)⁻¹ * ∑ k : ι, p k * X k)) := by
  have hcs := step1_weighted_rpow_half_cs p V B_bd hp hV hBbd
  have hprod_rpow : ∀ k : ι, (V k * B_bd k) ^ (1 / 2 : ℝ) =
      (V k) ^ (1 / 2 : ℝ) * (B_bd k) ^ (1 / 2 : ℝ) := by
    intro k
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul (hV k)]
  have hB_sum : ∑ k : ι, p k * B_bd k ≤ (c₁ * γ)⁻¹ * ∑ k : ι, p k * X k := by
    have hpos : 0 < c₁ * γ := mul_pos hc₁ hγ
    have hmul : (c₁ * γ) * ∑ k : ι, p k * B_bd k ≤ ∑ k : ι, p k * X k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      calc (c₁ * γ) * (p k * B_bd k) = p k * (c₁ * γ * B_bd k) := by ring
        _ ≤ p k * X k := mul_le_mul_of_nonneg_left (hbd_le k) (hp k)
    calc ∑ k : ι, p k * B_bd k = (c₁ * γ)⁻¹ * ((c₁ * γ) * ∑ k : ι, p k * B_bd k) := by
          field_simp [hpos.ne']
      _ ≤ (c₁ * γ)⁻¹ * ∑ k : ι, p k * X k :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hpos.le)
  have hV_sum_nn : 0 ≤ ∑ k : ι, p k * V k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hp k) (hV k)
  have hcs2 : (∑ k : ι, p k * (V k * B_bd k) ^ (1 / 2 : ℝ)) ≤
      Real.sqrt ((∑ k : ι, p k * V k) * ((c₁ * γ)⁻¹ * ∑ k : ι, p k * X k)) := by
    simp_rw [hprod_rpow]
    exact hcs.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hB_sum hV_sum_nn))
  calc ρ_F * (∑ k : ι, p k * B_van k)
      = ∑ k : ι, p k * (ρ_F * B_van k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ ∑ k : ι, p k * (H k + C₃ * ρ_F * (V k * B_bd k) ^ (1 / 2 : ℝ)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hvan k) (hp k)
    _ = (∑ k : ι, p k * H k) +
          C₃ * ρ_F * (∑ k : ι, p k * (V k * B_bd k) ^ (1 / 2 : ℝ)) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (∑ k : ι, p k * H k) +
          C₃ * ρ_F * Real.sqrt ((∑ k : ι, p k * V k) * ((c₁ * γ)⁻¹ * ∑ k : ι, p k * X k)) := by
        have hm := mul_le_mul_of_nonneg_left hcs2 (mul_nonneg hC₃ hρ)
        linarith only [hm]

/-! ## Polymorphic Conditional Spin Bounds -/

lemma holeSetProj_isSymmetric {V : Type*} [Fintype V] [DecidableEq V]
    (X : Finset V) : (holeSetProj X).IsSymmetric := by
  intro ψ χ
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  dsimp [holeSetProj]
  split_ifs <;> simp

lemma holeSetProj_mul_self {V : Type*} [Fintype V] [DecidableEq V]
    (X : Finset V) : holeSetProj X * holeSetProj X = holeSetProj X := by
  ext ψ S
  dsimp [holeSetProj]
  split_ifs <;> rfl

lemma trace_holeSetProj_mul {V : Type*} [Fintype V] [DecidableEq V]
    {σ : Module.End ℂ (Fock (V × Fin 2))} (hσp : σ.IsPositive) (X : Finset V) :
    LinearMap.trace ℂ (Fock (V × Fin 2)) (holeSetProj X * σ * holeSetProj X) =
      (holeSetProb σ X : ℂ) := by
  rw [LinearMap.trace_mul_comm ℂ (holeSetProj X * σ) (holeSetProj X),
    ← mul_assoc, holeSetProj_mul_self X]
  let b0 := (EuclideanSpace.basisFun (Finset (V × Fin 2)) ℂ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℂ b0 (holeSetProj X * σ), Matrix.trace]
  unfold holeSetProb basisProb
  push_cast
  refine Finset.sum_congr rfl fun S _ => ?_
  have hdiag : Matrix.diag (LinearMap.toMatrix b0 b0 (holeSetProj X * σ)) S =
      ⟪EuclideanSpace.single S (1 : ℂ), (holeSetProj X * σ) (EuclideanSpace.single S (1 : ℂ))⟫_ℂ := by
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b0, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [hdiag, Module.End.mul_apply, ← holeSetProj_isSymmetric X]
  have hproj_single : holeSetProj X (EuclideanSpace.single S (1 : ℂ)) =
      if emptySites S = X then EuclideanSpace.single S (1 : ℂ) else 0 := by
    ext T
    dsimp [holeSetProj]
    by_cases hTS : T = S
    · subst hTS; split_ifs <;> simp
    · split_ifs <;> simp [hTS]
  rw [hproj_single]
  unfold emptySites
  split_ifs
  · have hs := hσp.1 (EuclideanSpace.single S (1 : ℂ)) (EuclideanSpace.single S (1 : ℂ))
    have hconj : conj ⟪EuclideanSpace.single S (1 : ℂ), σ (EuclideanSpace.single S (1 : ℂ))⟫_ℂ =
        ⟪EuclideanSpace.single S (1 : ℂ), σ (EuclideanSpace.single S (1 : ℂ))⟫_ℂ :=
      (inner_conj_symm _ _).trans hs
    exact Complex.ext rfl (by
      have him := congrArg Complex.im hconj
      simp only [Complex.conj_im, Complex.ofReal_im] at him ⊢
      linarith)
  · simp

lemma holeSetProb_nonneg_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    {σ : Module.End ℂ (Fock (V × Fin 2))} (hσp : σ.IsPositive) (X : Finset V) :
    0 ≤ holeSetProb σ X :=
  Finset.sum_nonneg fun S _ => by split_ifs <;> [exact basisProb_nonneg hσp S; exact le_rfl]

lemma sum_holeSetProb_eq_one_of_tr {V : Type*} [Fintype V] [DecidableEq V]
    {σ : Module.End ℂ (Fock (V × Fin 2))} (hσt : LinearMap.trace ℂ (Fock (V × Fin 2)) σ = 1) :
    ∑ X : Finset V, holeSetProb σ X = 1 := by
  unfold holeSetProb
  rw [Finset.sum_comm]
  have hpt : ∀ S : Finset (V × Fin 2),
      (∑ X : Finset V,
        if (Finset.univ.filter fun y => (y, 0) ∉ S ∧ (y, 1) ∉ S) = X then basisProb σ S else 0) =
      basisProb σ S := fun S => by simp
  simp_rw [hpt]
  exact sum_basisProb_eq_one hσt

lemma boxSpinComp_isSymmetric {V : Type*} [Fintype V] [DecidableEq V]
    (W : Finset V) (a : Fin 3) : (boxSpinComp W a).IsSymmetric := by
  intro ψ χ
  unfold boxSpinComp
  rw [LinearMap.sum_apply, LinearMap.sum_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hpauli : ∀ σ₁ τ₁ : Fin 2, conj (pauli a τ₁ σ₁) = pauli a σ₁ τ₁ := by
    intro σ₁ τ₁
    fin_cases a <;> fin_cases σ₁ <;> fin_cases τ₁ <;>
      simp [pauli, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold spinOp
  simp_rw [LinearMap.sum_apply, sum_inner, inner_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ₁ _ => ?_
  refine Finset.sum_congr rfl fun τ₁ _ => ?_
  simp only [LinearMap.smul_apply, Module.End.mul_apply, inner_smul_left, inner_smul_right]
  have hadj : ⟪create (x, τ₁) (annihilate (x, σ₁) ψ), χ⟫_ℂ =
      ⟪ψ, create (x, σ₁) (annihilate (x, τ₁) χ)⟫_ℂ := by
    unfold create
    rw [LinearMap.adjoint_inner_left, ← LinearMap.adjoint_inner_right]
  rw [hadj, map_div₀, Complex.conj_ofNat, hpauli]

lemma condBoxSpinSq_div_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {σ : Module.End ℂ (Fock (V × Fin 2))} (hσp : σ.IsPositive)
    (X W : Finset V) (hW1 : 1 ≤ W.card) :
    0 ≤ condBoxSpinSq σ X W / ((1 / 2 : ℝ) * (W.card : ℝ)) ^ 2 ∧
    condBoxSpinSq σ X W / ((1 / 2 : ℝ) * (W.card : ℝ)) ^ 2 ≤
      1 + 2 / (W.card : ℝ) ∧
    condBoxSpinSq σ X W / ((1 / 2 : ℝ) * (W.card : ℝ)) ^ 2 ≤ 3 := by
  have hW_pos : (1 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW1
  have h12_le3 : 1 + 2 / (W.card : ℝ) ≤ 3 := by
    have : 2 / (W.card : ℝ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  unfold condBoxSpinSq
  by_cases hp0 : holeSetProb σ X = 0
  · simp only [hp0, ↓reduceIte, zero_div]
    exact ⟨le_rfl, by positivity, by norm_num⟩
  · simp only [hp0, ↓reduceIte]
    have hp_pos : 0 < holeSetProb σ X :=
      lt_of_le_of_ne (holeSetProb_nonneg_of_pos hσp X) (Ne.symm hp0)
    have hpc_ne : (holeSetProb σ X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0
    let c_inv : ℂ := ((holeSetProb σ X)⁻¹ : ℝ)
    let σ_X : Module.End ℂ (Fock (V × Fin 2)) :=
      c_inv • (holeSetProj X * σ * holeSetProj X)
    have hσX_pos : σ_X.IsPositive := by
      refine ⟨?_, ?_⟩
      · intro ψ χ
        change ⟪(c_inv • (holeSetProj X * σ * holeSetProj X)) ψ, χ⟫_ℂ =
          ⟪ψ, (c_inv • (holeSetProj X * σ * holeSetProj X)) χ⟫_ℂ
        simp only [LinearMap.smul_apply, Module.End.mul_apply, inner_smul_left, inner_smul_right,
          c_inv, Complex.conj_ofReal]
        rw [holeSetProj_isSymmetric X (σ (holeSetProj X ψ)) χ,
          hσp.1 (holeSetProj X ψ) (holeSetProj X χ),
          ← holeSetProj_isSymmetric X ψ (σ (holeSetProj X χ))]
      · intro ψ
        change 0 ≤ RCLike.re ⟪(c_inv • (holeSetProj X * σ * holeSetProj X)) ψ, ψ⟫_ℂ
        simp only [LinearMap.smul_apply, Module.End.mul_apply, inner_smul_left,
          c_inv, Complex.conj_ofReal, RCLike.re_to_complex,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [holeSetProj_isSymmetric X (σ (holeSetProj X ψ)) ψ]
        have h1 := hσp.2 (holeSetProj X ψ)
        simpa only [RCLike.re_to_complex] using
          mul_nonneg (inv_nonneg.mpr hp_pos.le) h1
    have hσX_tr : LinearMap.trace ℂ (Fock (V × Fin 2)) σ_X = 1 := by
      change LinearMap.trace ℂ (Fock (V × Fin 2))
        (c_inv • (holeSetProj X * σ * holeSetProj X)) = 1
      rw [LinearMap.map_smul, trace_holeSetProj_mul hσp X, smul_eq_mul]
      dsimp [c_inv]
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hp_pos.ne', Complex.ofReal_one]
    have heq_exp : stateExpect (holeSetProj X * boxSpinSq W * holeSetProj X) σ / holeSetProb σ X =
        stateExpect (boxSpinSq W) σ_X := by
      unfold stateExpect
      change (LinearMap.trace ℂ (Fock (V × Fin 2))
          (holeSetProj X * boxSpinSq W * holeSetProj X * σ)).re / holeSetProb σ X =
        (LinearMap.trace ℂ (Fock (V × Fin 2))
          (boxSpinSq W * (c_inv • (holeSetProj X * σ * holeSetProj X)))).re
      rw [Algebra.mul_smul_comm, LinearMap.map_smul, smul_eq_mul]
      dsimp [c_inv]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have htr_eq : LinearMap.trace ℂ (Fock (V × Fin 2))
          (boxSpinSq W * (holeSetProj X * σ * holeSetProj X)) =
          LinearMap.trace ℂ (Fock (V × Fin 2))
          (holeSetProj X * boxSpinSq W * holeSetProj X * σ) := by
        have h1 : boxSpinSq W * (holeSetProj X * σ * holeSetProj X) =
            (boxSpinSq W * holeSetProj X * σ) * holeSetProj X := by simp only [mul_assoc]
        have h2 : holeSetProj X * (boxSpinSq W * holeSetProj X * σ) =
            holeSetProj X * boxSpinSq W * holeSetProj X * σ := by simp only [mul_assoc]
        rw [h1, LinearMap.trace_mul_comm ℂ, h2]
      rw [htr_eq, div_eq_mul_inv, mul_comm]
    rw [heq_exp]
    have hnn_exp : 0 ≤ stateExpect (boxSpinSq W) σ_X := by
      obtain ⟨k_m, w_m, ψ_m, hw_m, _, _, hexp_m⟩ := stateExpect_spectral_decomp σ_X hσX_pos
      rw [hexp_m (boxSpinSq W)]
      refine Finset.sum_nonneg fun i _ => mul_nonneg (hw_m i) ?_
      unfold boxSpinSq
      rw [LinearMap.sum_apply, inner_sum, Complex.re_sum]
      refine Finset.sum_nonneg fun a _ => ?_
      rw [Module.End.mul_apply, ← boxSpinComp_isSymmetric W a (ψ_m i) (boxSpinComp W a (ψ_m i))]
      simpa only [RCLike.re_to_complex] using
        (inner_self_nonneg (𝕜 := ℂ) (x := boxSpinComp W a (ψ_m i)))
    have hup_exp := (HubbardFerro.Spins.boxSpinSq_le_upper W σ_X hσX_pos hσX_tr).1
    have hup_div : stateExpect (boxSpinSq W) σ_X / ((1 / 2 : ℝ) * (W.card : ℝ)) ^ 2 ≤
        1 + 2 / (W.card : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hcalc : (1 + 2 / (W.card : ℝ)) * ((1 / 2 : ℝ) * (W.card : ℝ)) ^ 2 =
          (W.card : ℝ) / 2 * ((W.card : ℝ) / 2 + 1) := by
        field_simp [(show (W.card : ℝ) ≠ 0 by linarith)]
      linarith
    exact ⟨div_nonneg hnn_exp (sq_nonneg _), hup_div, hup_div.trans h12_le3⟩

/-! ## Torus Lift, Window Geometry, Step 1–2 Helpers, and `R₀` Threshold -/

lemma torusCoord_coe_zmod {L : ℕ} [NeZero L] (a : ZMod L) :
    ((torusCoord a : ℤ) : ZMod L) = a := by
  unfold torusCoord
  split_ifs
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, sub_zero,
      ZMod.natCast_zmod_val]

lemma windowCoord_coe_zmod {L : ℕ} [NeZero L] (a : ZMod L) :
    ((windowCoord a : ℤ) : ZMod L) = a := by
  unfold windowCoord
  split_ifs
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, sub_zero,
      ZMod.natCast_zmod_val]

lemma torusCoord_eq_of_bounds {L : ℕ} [NeZero L] {z : ℤ}
    (h1 : -(L : ℤ) < 2 * z) (h2 : 2 * z ≤ (L : ℤ)) :
    torusCoord (z : ZMod L) = z := by
  have hL_pos : 0 < L := NeZero.pos L
  by_cases hz : 0 ≤ z
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    have hnL : n < L := by omega
    have hval : ((n : ℤ) : ZMod L).val = n := by
      simpa using ZMod.val_natCast_of_lt hnL
    have hcond : 2 * n ≤ L := by omega
    unfold torusCoord
    simp only [hval, hcond, ↓reduceIte]
  · push Not at hz
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ z + (L : ℤ))
    have hmL : m < L := by omega
    have hcast : (z : ZMod L) = (m : ZMod L) := by
      have : (m : ℤ) = z + (L : ℤ) := hm.symm
      have hc := congrArg (Int.cast : ℤ → ZMod L) this
      simpa using hc.symm
    have hval : (z : ZMod L).val = m := by
      rw [hcast]; exact ZMod.val_natCast_of_lt hmL
    have hcond : ¬ (2 * m ≤ L) := by omega
    unfold torusCoord
    simp only [hval, hcond, ↓reduceIte]
    omega

lemma windowCoord_eq_of_bounds {L : ℕ} [NeZero L] {z : ℤ}
    (h1 : -(L : ℤ) ≤ 2 * z) (h2 : 2 * z < (L : ℤ)) :
    windowCoord (z : ZMod L) = z := by
  have hL_pos : 0 < L := NeZero.pos L
  by_cases hz : 0 ≤ z
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    have hnL : n < L := by omega
    have hval : ((n : ℤ) : ZMod L).val = n := by
      simpa using ZMod.val_natCast_of_lt hnL
    have hcond : 2 * n < L := by omega
    unfold windowCoord
    simp only [hval, hcond, ↓reduceIte]
  · push Not at hz
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ z + (L : ℤ))
    have hmL : m < L := by omega
    have hcast : (z : ZMod L) = (m : ZMod L) := by
      have : (m : ℤ) = z + (L : ℤ) := hm.symm
      have hc := congrArg (Int.cast : ℤ → ZMod L) this
      simpa using hc.symm
    have hval : (z : ZMod L).val = m := by
      rw [hcast]; exact ZMod.val_natCast_of_lt hmL
    have hcond : ¬ (2 * m < L) := by omega
    unfold windowCoord
    simp only [hval, hcond, ↓reduceIte]
    omega

lemma windowCoord_eq_torusCoord_of_lt {L : ℕ} [NeZero L] {a : ZMod L}
    (h : |(torusCoord a : ℝ)| < (L : ℝ) / 2 ∨ -(L : ℝ) / 2 < (windowCoord a : ℝ)) :
    windowCoord a = torusCoord a := by
  have hL_pos : 0 < L := NeZero.pos L
  rcases h with ht | hw
  · have hlt := abs_lt.mp ht
    have h1 : -(L : ℤ) < 2 * torusCoord a := by
      have : -(L : ℝ) < 2 * (torusCoord a : ℝ) := by linarith [hlt.1]
      exact_mod_cast this
    have h2 : 2 * torusCoord a < (L : ℤ) := by
      have : 2 * (torusCoord a : ℝ) < (L : ℝ) := by linarith [hlt.2]
      exact_mod_cast this
    conv_lhs => rw [← torusCoord_coe_zmod a]
    exact windowCoord_eq_of_bounds h1.le h2
  · have hw_ub : 2 * windowCoord a < (L : ℤ) := by
      unfold windowCoord
      split_ifs with hlt
      · exact_mod_cast hlt
      · have := ZMod.val_lt a
        omega
    have hw_lb : -(L : ℤ) < 2 * windowCoord a := by
      have : -(L : ℝ) < 2 * (windowCoord a : ℝ) := by linarith
      exact_mod_cast this
    conv_rhs => rw [← windowCoord_coe_zmod a]
    exact (torusCoord_eq_of_bounds hw_lb hw_ub.le).symm

lemma liftTorusBox_injOn_of_lt_half (d : Dim) (L : ℕ) [NeZero L]
    {R s_len : ℝ} (_hs_lt : s_len * R < (L : ℝ) / 2)
    (center : Site d.toNat L) :
    Set.InjOn (fun (y : Site d.toNat L) (j : Fin d.toNat) => torusCoord (y j - center j))
      (windowBox d L R s_len center : Set (Site d.toNat L)) ∧
    ∀ y ∈ windowBox d L R s_len center,
      (fun j => center j + (torusCoord (y j - center j) : ZMod L)) = y := by
  have hinv : ∀ y ∈ windowBox d L R s_len center,
      (fun j => center j + (torusCoord (y j - center j) : ZMod L)) = y := by
    intro y _
    funext j
    rw [torusCoord_coe_zmod, add_sub_cancel]
  refine ⟨fun y₁ hy₁ y₂ hy₂ heq => ?_, hinv⟩
  rw [← hinv y₁ hy₁, ← hinv y₂ hy₂]
  funext j
  exact congrArg (fun z : ℤ => center j + (z : ZMod L)) (congrFun heq j)

lemma liftTorusBox_card_and_inv (d : Dim) (L : ℕ) [NeZero L]
    {R s_len : ℝ} (hs_lt : s_len * R < (L : ℝ) / 2)
    (center : Site d.toNat L) {S : Finset (Site d.toNat L)}
    (hS : S ⊆ windowBox d L R s_len center) :
    (liftTorusBox d L center S).card = S.card ∧
    ∀ z ∈ liftTorusBox d L center S,
      (fun j => center j + (z j : ZMod L)) ∈ S ∧
      (∀ j, torusCoord (((center j + (z j : ZMod L)) - center j)) = z j) := by
  obtain ⟨hinj, _⟩ := liftTorusBox_injOn_of_lt_half d L hs_lt center
  have hinjS : Set.InjOn (fun (y : Site d.toNat L) (j : Fin d.toNat) => torusCoord (y j - center j))
      (S : Set (Site d.toNat L)) := hinj.mono hS
  refine ⟨Finset.card_image_of_injOn hinjS, fun z hz => ?_⟩
  rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
  have hyW := hS hy
  have heq : (fun j => center j + (torusCoord (y j - center j) : ZMod L)) = y := by
    funext j; rw [torusCoord_coe_zmod, add_sub_cancel]
  rw [heq]
  refine ⟨hy, fun j => ?_⟩
  have hbd := (Finset.mem_filter.mp hyW).2 j
  have hlt : |(torusCoord (y j - center j) : ℝ)| < (L : ℝ) / 2 :=
    lt_of_le_of_lt hbd (by linarith [abs_nonneg (torusCoord (y j - center j) : ℝ)])
  have hlt' := abs_lt.mp hlt
  have h1 : -(L : ℤ) < 2 * torusCoord (y j - center j) := by
    have : -(L : ℝ) < 2 * (torusCoord (y j - center j) : ℝ) := by linarith [hlt'.1]
    exact_mod_cast this
  have h2 : 2 * torusCoord (y j - center j) ≤ (L : ℤ) := by
    have : 2 * (torusCoord (y j - center j) : ℝ) < (L : ℝ) := by linarith [hlt'.2]
    exact (by exact_mod_cast this : 2 * torusCoord (y j - center j) < (L : ℤ)).le
  rw [add_sub_cancel_left]
  exact torusCoord_eq_of_bounds h1 h2

lemma typicalWindowBox_sub_windowBox (d : Dim) (L : ℕ) [NeZero L]
    {R r₁ r₂ : ℝ} (hR : 0 < R) (_hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) (hr₂L : r₂ * R < (L : ℝ) / 2)
    (x : Site d.toNat L) :
    typicalWindowBox d L R r₁ x ⊆ windowBox d L R r₂ x := by
  intro y hy
  obtain ⟨_, hbd⟩ := Finset.mem_filter.mp hy
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
  have hj := hbd j
  have h1L : -(L : ℝ) / 2 < (windowCoord (y j - x j) : ℝ) := by
    have hr1L : r₁ * R < (L : ℝ) / 2 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hr hR.le) hr₂L
    linarith [hj.1, Nat.cast_nonneg (α := ℝ) L]
  rw [← windowCoord_eq_torusCoord_of_lt (Or.inr h1L), abs_le]
  have hle : r₁ * R / 2 ≤ r₂ * R / 2 := by nlinarith
  exact ⟨by linarith [hj.1], by linarith [hj.2]⟩

lemma typicalWindowBox_shift_iff (d : Dim) (L : ℕ) [NeZero L]
    {R ℓ : ℝ} (hR : 0 < R) (_hℓ : 0 < ℓ) (hL : (ℓ + 2) * R < (L : ℝ) / 2)
    {x x₀ : Site d.toNat L} (hx₀ : x₀ ∈ typicalWindowBox d L R 1 x)
    (y : Site d.toNat L) :
    y ∈ typicalWindowBox d L R ℓ x₀ ↔
      y ∈ typicalWindowBox d L R (ℓ + 2) x ∧
        inShiftedHalfOpen ℓ
          (fun j => (windowCoord (x₀ j - x j) : ℝ) / R)
          (fun j => (windowCoord (y j - x j) : ℝ) / R) := by
  have hx₀_bd := (Finset.mem_filter.mp hx₀).2
  constructor
  · intro hy
    have hy_bd := (Finset.mem_filter.mp hy).2
    have hcoord_sum : ∀ j : Fin d.toNat,
        windowCoord (y j - x j) = windowCoord (y j - x₀ j) + windowCoord (x₀ j - x j) := by
      intro j
      let z : ℤ := windowCoord (y j - x₀ j) + windowCoord (x₀ j - x j)
      have hz_zmod : (z : ZMod L) = y j - x j := by
        dsimp [z]
        rw [Int.cast_add, windowCoord_coe_zmod, windowCoord_coe_zmod, sub_add_sub_cancel]
      have hz_lb : -(L : ℤ) ≤ 2 * z := by
        have : -(L : ℝ) < 2 * (z : ℝ) := by
          dsimp [z]; push_cast
          linarith [(hy_bd j).1, (hx₀_bd j).1, hL, hR]
        exact (by exact_mod_cast this : -(L : ℤ) < 2 * z).le
      have hz_ub : 2 * z < (L : ℤ) := by
        have : 2 * (z : ℝ) < (L : ℝ) := by
          dsimp [z]; push_cast
          linarith [(hy_bd j).2, (hx₀_bd j).2, hL, hR]
        exact_mod_cast this
      rw [← hz_zmod]
      exact windowCoord_eq_of_bounds hz_lb hz_ub
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩, fun j => ?_⟩
    · rw [hcoord_sum j]; push_cast
      exact ⟨by linarith [(hy_bd j).1, (hx₀_bd j).1], by linarith [(hy_bd j).2, (hx₀_bd j).2]⟩
    · dsimp only [inShiftedHalfOpen]
      rw [hcoord_sum j]; push_cast
      have hdiff : ((windowCoord (y j - x₀ j) : ℝ) + (windowCoord (x₀ j - x j) : ℝ)) / R -
          (windowCoord (x₀ j - x j) : ℝ) / R = (windowCoord (y j - x₀ j) : ℝ) / R := by ring
      rw [hdiff]
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ hR]; linarith [(hy_bd j).1]
      · rw [div_lt_iff₀ hR]; linarith [(hy_bd j).2]
  · rintro ⟨hyW0, hshift⟩
    have hyW0_bd := (Finset.mem_filter.mp hyW0).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
    have hsj := hshift j
    let z : ℤ := windowCoord (y j - x j) - windowCoord (x₀ j - x j)
    have hz_real : (z : ℝ) = ((windowCoord (y j - x j) : ℝ) / R -
        (windowCoord (x₀ j - x j) : ℝ) / R) * R := by
      dsimp [z]; push_cast; field_simp [hR.ne']
    have hz_bd : -(ℓ * R / 2) ≤ (z : ℝ) ∧ (z : ℝ) < ℓ * R / 2 := by
      rw [hz_real]
      exact ⟨by nlinarith [hsj.1], by nlinarith [hsj.2]⟩
    have hz_zmod : (z : ZMod L) = y j - x₀ j := by
      dsimp [z]
      rw [Int.cast_sub, windowCoord_coe_zmod, windowCoord_coe_zmod, sub_sub_sub_cancel_right]
    have hz_lb : -(L : ℤ) ≤ 2 * z := by
      have : -(L : ℝ) < 2 * (z : ℝ) := by linarith [hz_bd.1, hL, hR]
      exact (by exact_mod_cast this : -(L : ℤ) < 2 * z).le
    have hz_ub : 2 * z < (L : ℤ) := by
      have : 2 * (z : ℝ) < (L : ℝ) := by linarith [hz_bd.2, hL, hR]
      exact_mod_cast this
    have hw_eq : windowCoord (y j - x₀ j) = z := by
      rw [← hz_zmod]; exact windowCoord_eq_of_bounds hz_lb hz_ub
    rw [hw_eq]
    exact hz_bd

lemma typicalWindowBox_card_eq_zero (d : Dim) (L : ℕ) [NeZero L] (R r : ℝ)
    (x : Site d.toNat L) :
    (typicalWindowBox d L R r x).card = (typicalWindowBox d L R r 0).card := by
  refine Finset.card_bij (fun y _ => y - x)
    (fun y hy => by
      obtain ⟨_, hbd⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => by simpa using hbd j⟩)
    (fun y₁ _ y₂ _ h => sub_left_inj.mp h)
    (fun u hu => ⟨u + x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => by
      simpa using (Finset.mem_filter.mp hu).2 j⟩, add_sub_cancel_right u x⟩)

lemma typicalWindowBox_mass_transport (d : Dim) (L : ℕ) [NeZero L] (R r : ℝ)
    (X : Finset (Site d.toNat L)) (f : Site d.toNat L → ℝ) :
    ∑ x : Site d.toNat L, ∑ x₀ ∈ X ∩ typicalWindowBox d L R r x, f x₀ =
      ((typicalWindowBox d L R r 0).card : ℝ) * ∑ x₀ ∈ X, f x₀ := by
  have hswap :
      (∑ x : Site d.toNat L, ∑ x₀ ∈ X ∩ typicalWindowBox d L R r x, f x₀) =
      ∑ x₀ ∈ X, ∑ x : Site d.toNat L, if x₀ ∈ typicalWindowBox d L R r x then f x₀ else 0 := by
    have h2 : ∀ x : Site d.toNat L,
        (∑ x₀ ∈ X ∩ typicalWindowBox d L R r x, f x₀) =
          ∑ x₀ ∈ X, if x₀ ∈ typicalWindowBox d L R r x then f x₀ else 0 := fun x => by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x₀; simp [Finset.mem_inter, Finset.mem_filter]
    simp_rw [h2]
    exact Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter fun x : Site d.toNat L =>
      x₀ ∈ typicalWindowBox d L R r x).card = (typicalWindowBox d L R r 0).card := by
    refine Finset.card_bij (fun x _ => x₀ - x)
      (fun x hx => by
        have hbd := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).2).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => by simpa using hbd j⟩)
      (fun x₁ _ x₂ _ h => by
        have : -(x₀ - x₁) + x₀ = -(x₀ - x₂) + x₀ := congrArg (fun u => -u + x₀) h
        simpa using this)
      (fun u hu => ⟨x₀ - u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => by
          simpa using (Finset.mem_filter.mp hu).2 j⟩⟩, sub_sub_cancel x₀ u⟩)
  exact_mod_cast hcard

lemma typicalWindowBox_card_bounds (d : Dim) (L : ℕ) [NeZero L]
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (hrL : r * R < (L : ℝ) / 2) :
    (max 0 (r * R - 1)) ^ d.toNat ≤ ((typicalWindowBox d L R r 0).card : ℝ) ∧
    ((typicalWindowBox d L R r 0).card : ℝ) ≤ (r * R + 1) ^ d.toNat := by
  let lo : ℤ := ⌈-(r * R / 2)⌉
  let hi : ℤ := ⌈r * R / 2⌉
  let I : Finset ℤ := Finset.Ico lo hi
  let B : Finset (Fin d.toNat → ℤ) := Fintype.piFinset fun _ => I
  have hbij : (typicalWindowBox d L R r 0).card = B.card := by
    refine Finset.card_bij (fun y _ j => windowCoord (y j))
      (fun y hy => by
        have hbd := (Finset.mem_filter.mp hy).2
        refine Fintype.mem_piFinset.mpr fun j => Finset.mem_Ico.mpr ?_
        have hj := hbd j
        simp only [Pi.zero_apply, sub_zero] at hj
        exact ⟨Int.ceil_le.mpr hj.1, Int.lt_ceil.mpr hj.2⟩)
      (fun y₁ _ y₂ _ h => by
        funext j
        have hj := congrFun h j
        rw [← windowCoord_coe_zmod (y₁ j), ← windowCoord_coe_zmod (y₂ j), hj])
      (fun z hz => by
        have hzI := Fintype.mem_piFinset.mp hz
        refine ⟨fun j => (z j : ZMod L), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩, ?_⟩
        · have hzj := Finset.mem_Ico.mp (hzI j)
          have hlo : -(r * R / 2) ≤ (z j : ℝ) := by
            have h1 : (lo : ℝ) ≤ (z j : ℝ) := by exact_mod_cast hzj.1
            exact (Int.le_ceil _).trans h1
          have hhi : (z j : ℝ) < r * R / 2 := Int.lt_ceil.mp hzj.2
          have hw : windowCoord ((z j : ZMod L) - 0) = z j := by
            rw [sub_zero]
            refine windowCoord_eq_of_bounds ?_ ?_
            · have : -(L : ℝ) < 2 * (z j : ℝ) := by linarith
              exact (by exact_mod_cast this : -(L : ℤ) < 2 * z j).le
            · have : 2 * (z j : ℝ) < (L : ℝ) := by linarith
              exact_mod_cast this
          dsimp only [Pi.zero_apply]
          rw [hw]
          exact ⟨hlo, hhi⟩
        · funext j
          have hzj := Finset.mem_Ico.mp (hzI j)
          have hlo : -(r * R / 2) ≤ (z j : ℝ) := (Int.le_ceil _).trans (by exact_mod_cast hzj.1)
          have hhi : (z j : ℝ) < r * R / 2 := Int.lt_ceil.mp hzj.2
          refine windowCoord_eq_of_bounds ?_ ?_
          · have : -(L : ℝ) < 2 * (z j : ℝ) := by linarith
            exact (by exact_mod_cast this : -(L : ℤ) < 2 * z j).le
          · have : 2 * (z j : ℝ) < (L : ℝ) := by linarith
            exact_mod_cast this)
  have hBcard : B.card = I.card ^ d.toNat := by
    dsimp [B]; rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hlo_hi : lo ≤ hi := Int.ceil_mono (by nlinarith)
  have hIcard_int : (I.card : ℤ) = hi - lo := by
    dsimp [I]; rw [Int.card_Ico, Int.toNat_of_nonneg (by omega)]
  have hIcard_real : (I.card : ℝ) = (hi : ℝ) - (lo : ℝ) := by
    have : ((I.card : ℤ) : ℝ) = ((hi - lo : ℤ) : ℝ) := by rw [hIcard_int]
    simpa using this
  have hhi_lb : r * R / 2 ≤ (hi : ℝ) := Int.le_ceil _
  have hhi_ub : (hi : ℝ) < r * R / 2 + 1 := Int.ceil_lt_add_one _
  have hlo_lb : -(r * R / 2) ≤ (lo : ℝ) := Int.le_ceil _
  have hlo_ub : (lo : ℝ) < -(r * R / 2) + 1 := Int.ceil_lt_add_one _
  have hI_lb : max 0 (r * R - 1) ≤ (I.card : ℝ) := by
    refine max_le (Nat.cast_nonneg _) ?_
    rw [hIcard_real]; linarith
  have hI_ub : (I.card : ℝ) ≤ r * R + 1 := by
    rw [hIcard_real]; linarith
  rw [hbij, hBcard]
  push_cast
  exact ⟨pow_le_pow_left₀ (le_max_left _ _) hI_lb _, pow_le_pow_left₀ (Nat.cast_nonneg _) hI_ub _⟩

/-! ### Step 1–2 Fock Number Operator, `emptyOp`, and Restricted Trace Helpers -/

lemma create_mul_annihilate_same_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι) (S : Finset ι) :
    (create x * annihilate x) (EuclideanSpace.single S (1 : ℂ)) =
      if x ∈ S then EuclideanSpace.single S (1 : ℂ) else 0 := by
  refine ext_inner_right ℂ fun χ => ?_
  rw [Module.End.mul_apply, create, LinearMap.adjoint_inner_left]
  change ∑ T : Finset ι, ⟪if x ∈ T then 0 else (jwSign x T : ℂ) *
      (EuclideanSpace.single S (1 : ℂ) : Fock ι) (insert x T),
    if x ∈ T then 0 else (jwSign x T : ℂ) * χ (insert x T)⟫_ℂ = _
  by_cases hxS : x ∈ S
  · simp only [hxS, ↓reduceIte, EuclideanSpace.inner_single_left, map_one, one_mul]
    rw [Finset.sum_eq_single (S.erase x)]
    · have hnot : x ∉ S.erase x := Finset.notMem_erase x S
      simp only [hnot, ↓reduceIte, Finset.insert_erase hxS]
      have h1 : (EuclideanSpace.single S (1 : ℂ) : Fock ι) S = 1 := by simp
      rw [h1, mul_one, RCLike.inner_apply]
      have hsq : star (jwSign x (S.erase x) : ℂ) * (jwSign x (S.erase x) : ℂ) = 1 := by
        have hjsq : jwSign x (S.erase x) * jwSign x (S.erase x) = 1 := by
          unfold jwSign; rw [← Finset.prod_mul_distrib]
          refine Finset.prod_eq_one fun k _ => ?_
          unfold orbSign; split_ifs <;> norm_num
        simpa using congrArg (algebraMap ℝ ℂ) hjsq
      calc (jwSign x (S.erase x) : ℂ) * χ S * conj (jwSign x (S.erase x) : ℂ)
          = (star (jwSign x (S.erase x) : ℂ) * (jwSign x (S.erase x) : ℂ)) * χ S := by
              rw [RCLike.star_def]; ring
        _ = χ S := by rw [hsq, one_mul]
    · intro T _ hne
      by_cases hxT : x ∈ T
      · simp [hxT]
      · simp only [hxT, ↓reduceIte]
        have hne' : insert x T ≠ S := by
          intro heq; apply hne; rw [← heq, Finset.erase_insert hxT]
        have h0 : (EuclideanSpace.single S (1 : ℂ) : Fock ι) (insert x T) = 0 := by
          simp [hne']
        rw [h0, mul_zero, inner_zero_left]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hxS, ↓reduceIte, inner_zero_left]
    refine Finset.sum_eq_zero fun T _ => ?_
    by_cases hxT : x ∈ T
    · simp [hxT]
    · simp only [hxT, ↓reduceIte]
      have hne' : insert x T ≠ S := fun heq => hxS (heq ▸ Finset.mem_insert_self x T)
      have h0 : (EuclideanSpace.single S (1 : ℂ) : Fock ι) (insert x T) = 0 := by
        simp [hne']
      rw [h0, mul_zero, inner_zero_left]

lemma trace_create_mul_annihilate_eq_sum_basisProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Module.End ℂ (Fock ι)} (hpos : ρ.IsPositive) (x : ι) :
    LinearMap.trace ℂ (Fock ι) (create x * annihilate x * ρ) =
      ∑ S : Finset ι, if x ∈ S then (basisProb ρ S : ℂ) else 0 := by
  rw [LinearMap.trace_mul_comm]
  let b0 := (EuclideanSpace.basisFun (Finset ι) ℂ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℂ b0, Matrix.trace]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hdiag : Matrix.diag (LinearMap.toMatrix b0 b0 (ρ * (create x * annihilate x))) S =
      ⟪EuclideanSpace.single S (1 : ℂ),
        ρ ((create x * annihilate x) (EuclideanSpace.single S (1 : ℂ)))⟫_ℂ := by
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b0, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul,
      Module.End.mul_apply]
  rw [hdiag, create_mul_annihilate_same_single]
  by_cases hx : x ∈ S
  · simp only [hx, ↓reduceIte]
    have hs := hpos.1 (EuclideanSpace.single S (1 : ℂ)) (EuclideanSpace.single S (1 : ℂ))
    have hconj : conj ⟪EuclideanSpace.single S (1 : ℂ), ρ (EuclideanSpace.single S (1 : ℂ))⟫_ℂ =
        ⟪EuclideanSpace.single S (1 : ℂ), ρ (EuclideanSpace.single S (1 : ℂ))⟫_ℂ :=
      (inner_conj_symm _ _).trans hs
    exact Complex.ext rfl (by
      have him := congrArg Complex.im hconj
      simp only [Complex.conj_im, Complex.ofReal_im] at him ⊢
      linarith)
  · simp [hx]

lemma sum_trace_numOp_eq_sector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Module.End ℂ (Fock ι)} (hpos : ρ.IsPositive)
    (htr : LinearMap.trace ℂ (Fock ι) ρ = 1)
    {h : ℕ} (hsupp : LinearMap.range ρ ≤ electronSector ι h) :
    ∑ x : ι, (LinearMap.trace ℂ (Fock ι) (create x * annihilate x * ρ)).re = (h : ℝ) := by
  simp_rw [trace_create_mul_annihilate_eq_sum_basisProb hpos, Complex.re_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ S : Finset ι,
      (∑ x : ι, (if x ∈ S then (basisProb ρ S : ℂ) else 0).re) =
        basisProb ρ S * (h : ℝ) := by
    intro S
    have hite : ∀ x : ι, (if x ∈ S then (basisProb ρ S : ℂ) else 0).re =
        if x ∈ S then basisProb ρ S else 0 := fun x => by split_ifs <;> simp
    simp_rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_comm _ (basisProb ρ S)]
    by_cases hcard : S.card = h
    · rw [hcard]
    · have hmem := hsupp ⟨EuclideanSpace.single S (1 : ℂ), rfl⟩
      have h0 : (ρ (EuclideanSpace.single S (1 : ℂ))) S = 0 := hmem S hcard
      have hb0 : basisProb ρ S = 0 := by
        unfold basisProb
        rw [EuclideanSpace.inner_single_left, map_one, one_mul, h0, Complex.zero_re]
      simp [hb0]
  simp_rw [hterm, ← Finset.sum_mul, sum_basisProb_eq_one htr, one_mul]

lemma stateExpect_emptyOp_eq_sum_holeSetProb {V : Type*} [Fintype V] [DecidableEq V]
    {σ : Module.End ℂ (Fock (V × Fin 2))} (_hσp : σ.IsPositive) (x : V) :
    stateExpect (emptyOp x) σ = ∑ X : Finset V, if x ∈ X then holeSetProb σ X else 0 := by
  unfold stateExpect
  rw [LinearMap.trace_mul_comm]
  let b0 := (EuclideanSpace.basisFun (Finset (V × Fin 2)) ℂ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℂ b0, Matrix.trace, Complex.re_sum]
  have h1mc : ∀ (p : V × Fin 2) (S : Finset (V × Fin 2)),
      ((1 : Module.End ℂ (Fock (V × Fin 2))) - create p * annihilate p)
        (EuclideanSpace.single S (1 : ℂ)) =
      if p ∉ S then EuclideanSpace.single S (1 : ℂ) else 0 := by
    intro p S
    rw [LinearMap.sub_apply, Module.End.one_apply, create_mul_annihilate_same_single]
    by_cases hp : p ∈ S <;> simp [hp]
  have hempty_single : ∀ S : Finset (V × Fin 2),
      emptyOp x (EuclideanSpace.single S (1 : ℂ)) =
        if (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S then
          EuclideanSpace.single S (1 : ℂ)
        else 0 := by
    intro S
    unfold emptyOp
    rw [Module.End.mul_apply, h1mc (x, (1 : Fin 2)) S]
    by_cases h1 : (x, (1 : Fin 2)) ∉ S
    · have hite1 : (if (x, (1 : Fin 2)) ∉ S then EuclideanSpace.single S (1 : ℂ) else 0) =
          EuclideanSpace.single S (1 : ℂ) := by simp [h1]
      rw [hite1, h1mc (x, (0 : Fin 2)) S]
      by_cases h0 : (x, (0 : Fin 2)) ∉ S
      · simp [h0, h1]
      · simp [h0]
    · simp [h1]
  have hL : (∑ S : Finset (V × Fin 2),
      (Matrix.diag (LinearMap.toMatrix b0 b0 (σ * emptyOp x)) S).re) =
      ∑ S : Finset (V × Fin 2),
        if (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S then basisProb σ S else 0 := by
    refine Finset.sum_congr rfl fun S _ => ?_
    have hdiag : Matrix.diag (LinearMap.toMatrix b0 b0 (σ * emptyOp x)) S =
        ⟪EuclideanSpace.single S (1 : ℂ),
          σ (emptyOp x (EuclideanSpace.single S (1 : ℂ)))⟫_ℂ := by
      simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b0, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
        EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul,
        Module.End.mul_apply]
    rw [hdiag, hempty_single]
    split_ifs <;> simp [basisProb]
  rw [hL]
  unfold holeSetProb
  have hite_sum : ∀ X : Finset V,
      (if x ∈ X then
        ∑ S : Finset (V × Fin 2),
          (if (Finset.univ.filter fun y => (y, 0) ∉ S ∧ (y, 1) ∉ S) = X then basisProb σ S else 0)
      else 0) =
      ∑ S : Finset (V × Fin 2),
        if x ∈ X ∧ (Finset.univ.filter fun y => (y, 0) ∉ S ∧ (y, 1) ∉ S) = X then
          basisProb σ S
        else 0 := fun X => by
    by_cases hxX : x ∈ X <;> simp [hxX]
  simp_rw [hite_sum]
  conv_rhs =>
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hx : (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S
  · have hlhs : (if (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S then basisProb σ S else 0) =
        basisProb σ S := ite_eq_left hx
    rw [hlhs]
    rw [Finset.sum_eq_single (Finset.univ.filter fun y => (y, 0) ∉ S ∧ (y, 1) ∉ S)]
    · have hmem : x ∈ Finset.univ.filter (fun y => (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
      simp [hmem]
    · intro X _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hlhs : (if (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S then basisProb σ S else 0) = 0 :=
      ite_eq_right hx
    rw [hlhs]
    refine (Finset.sum_eq_zero fun X _ => ?_).symm
    by_cases hcond : x ∈ X ∧ (Finset.univ.filter fun y => (y, 0) ∉ S ∧ (y, 1) ∉ S) = X
    · exfalso
      have hmem : x ∈ Finset.univ.filter (fun y => (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S) := by
        rw [hcond.2]; exact hcond.1
      exact hx (Finset.mem_filter.mp hmem).2
    · exact ite_eq_right hcond

lemma step1_trace_gamma_sum_eq (d : Dim) (L : ℕ) [NeZero L] (R : ℝ)
    {nW : ℕ} (center : Fin nW → Site d.toNat L) (side : Fin nW → ℝ)
    (η : Fin nW → Site d.toNat L → ℝ)
    (hside : ∀ i, 0 < side i ∧ side i < (L : ℝ) / 2)
    (hη_sum : ∀ x, ∑ i, (η i x) ^ 2 = 1)
    (hη_supp : ∀ i x, η i x ≠ 0 → x ∈ windowBox d L R (side i / R) (center i))
    (hR : 0 < R)
    (Ω : Finset (Site d.toNat L))
    (χ_tor : Site d.toNat L → Fin 2 → ℂ)
    (hχ_unit : ∀ x, ∑ a : Fin 2, ‖χ_tor x a‖ ^ 2 = 1)
    (ρ_hole : Module.End ℂ (Fock (Site d.toNat L)))
    (Γ : ∀ i : Fin nW,
      let Qi := windowBox d L R (side i / R) (center i)
      let Ωzi := liftTorusBox d L (center i) (Ω ∩ Qi)
      Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ)
    (hΓ_def : ∀ (i : Fin nW)
      (p q : ↥(liftTorusBox d L (center i) (Ω ∩ windowBox d L R (side i / R) (center i))) × Fin 2),
      let xp : Site d.toNat L := fun j => center i j + (p.1.1 j : ZMod L)
      let xq : Site d.toNat L := fun j => center i j + (q.1.1 j : ZMod L)
      Γ i p q =
        (η i xp : ℂ) * χ_tor xp p.2 *
          LinearMap.trace ℂ (Fock (Site d.toNat L))
            (create xq * annihilate xp * ρ_hole) *
          (η i xq : ℂ) * conj (χ_tor xq q.2)) :
    ∑ i : Fin nW, (Γ i).trace.re =
      ∑ x ∈ Ω, (LinearMap.trace ℂ (Fock (Site d.toNat L)) (create x * annihilate x * ρ_hole)).re := by
  let Qi := fun i => windowBox d L R (side i / R) (center i)
  let Ωzi := fun i => liftTorusBox d L (center i) (Ω ∩ Qi i)
  have htr_i : ∀ i : Fin nW,
      (Γ i).trace.re =
        ∑ x ∈ Ω ∩ Qi i, (η i x) ^ 2 *
          (LinearMap.trace ℂ (Fock (Site d.toNat L)) (create x * annihilate x * ρ_hole)).re := by
    intro i
    rw [Matrix.trace, Fintype.sum_prod_type, Complex.re_sum]
    have hpt : ∀ z : ↥(Ωzi i),
        (∑ a : Fin 2, (Γ i).diag (z, a)).re =
          (η i (fun j => center i j + (z.1 j : ZMod L))) ^ 2 *
            (LinearMap.trace ℂ (Fock (Site d.toNat L))
              (create (fun j => center i j + (z.1 j : ZMod L)) *
                annihilate (fun j => center i j + (z.1 j : ZMod L)) * ρ_hole)).re := by
      intro z
      let xz : Site d.toNat L := fun j => center i j + (z.1 j : ZMod L)
      rw [Complex.re_sum]
      have ha : ∀ a : Fin 2, ((Γ i).diag (z, a)).re =
          (η i xz) ^ 2 * ‖χ_tor xz a‖ ^ 2 *
            (LinearMap.trace ℂ (Fock (Site d.toNat L))
              (create xz * annihilate xz * ρ_hole)).re := by
        intro a
        simp only [Matrix.diag_apply]
        rw [hΓ_def i (z, a) (z, a)]
        let tr_z : ℂ :=
          LinearMap.trace ℂ (Fock (Site d.toNat L)) (create xz * annihilate xz * ρ_hole)
        change ((η i xz : ℂ) * χ_tor xz a * tr_z * (η i xz : ℂ) * conj (χ_tor xz a)).re =
          (η i xz) ^ 2 * ‖χ_tor xz a‖ ^ 2 * tr_z.re
        have hmul : (η i xz : ℂ) * χ_tor xz a * tr_z * (η i xz : ℂ) * conj (χ_tor xz a) =
            (((η i xz) ^ 2 * ‖χ_tor xz a‖ ^ 2 : ℝ) : ℂ) * tr_z := by
          have hc : χ_tor xz a * conj (χ_tor xz a) = ((‖χ_tor xz a‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          calc (η i xz : ℂ) * χ_tor xz a * tr_z * (η i xz : ℂ) * conj (χ_tor xz a)
              = ((η i xz : ℂ) * (η i xz : ℂ)) * (χ_tor xz a * conj (χ_tor xz a)) * tr_z := by ring
            _ = (((η i xz) ^ 2 * ‖χ_tor xz a‖ ^ 2 : ℝ) : ℂ) * tr_z := by
                rw [hc]; push_cast; ring
        rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      simp_rw [ha]
      have hfactor : ∑ a : Fin 2, (η i xz) ^ 2 * ‖χ_tor xz a‖ ^ 2 *
          (LinearMap.trace ℂ (Fock (Site d.toNat L)) (create xz * annihilate xz * ρ_hole)).re =
        (η i xz) ^ 2 * (∑ a : Fin 2, ‖χ_tor xz a‖ ^ 2) *
          (LinearMap.trace ℂ (Fock (Site d.toNat L)) (create xz * annihilate xz * ρ_hole)).re := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [hfactor, hχ_unit xz, mul_one]
    simp_rw [hpt]
    rw [Finset.univ_eq_attach, Finset.sum_attach (Ωzi i) (fun z =>
      (η i (fun j => center i j + (z j : ZMod L))) ^ 2 *
        (LinearMap.trace ℂ (Fock (Site d.toNat L))
          (create (fun j => center i j + (z j : ZMod L)) *
            annihilate (fun j => center i j + (z j : ZMod L)) * ρ_hole)).re)]
    have hs_lt : (side i / R) * R < (L : ℝ) / 2 := by
      rw [div_mul_cancel₀ _ hR.ne']; exact (hside i).2
    obtain ⟨hinj, _⟩ := liftTorusBox_injOn_of_lt_half d L hs_lt (center i)
    have hinjS : Set.InjOn (fun (y : Site d.toNat L) (j : Fin d.toNat) => torusCoord (y j - center i j))
        (↑(Ω ∩ Qi i) : Set (Site d.toNat L)) := hinj.mono Finset.inter_subset_right
    dsimp only [Ωzi]
    unfold liftTorusBox
    rw [Finset.sum_image (fun y₁ hy₁ y₂ hy₂ h => hinjS hy₁ hy₂ h)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx_eq : (fun j => center i j + (torusCoord (x j - center i j) : ZMod L)) = x := by
      funext j; rw [torusCoord_coe_zmod, add_sub_cancel]
    rw [hx_eq]
  simp_rw [htr_i]
  have hext : ∀ i : Fin nW,
      (∑ x ∈ Ω ∩ Qi i, (η i x) ^ 2 *
        (LinearMap.trace ℂ (Fock (Site d.toNat L)) (create x * annihilate x * ρ_hole)).re) =
      ∑ x ∈ Ω, (η i x) ^ 2 *
        (LinearMap.trace ℂ (Fock (Site d.toNat L)) (create x * annihilate x * ρ_hole)).re := by
    intro i
    refine Finset.sum_subset Finset.inter_subset_left fun x hxΩ hxnot => ?_
    have hη0 : η i x = 0 := by
      by_contra hne
      exact hxnot (Finset.mem_inter.mpr ⟨hxΩ, hη_supp i x hne⟩)
    simp [hη0]
  simp_rw [hext]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul, hη_sum x, one_mul]

/-- Real-space Fermi matrix `F_Ω` on `↥Ω × Fin 2` with entries `δ_{a,b} F_lat(x - y)`. -/
def fermiMat (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ) (Ω : Finset (Fin d.toNat → ℤ)) :
    Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ :=
  Matrix.of fun p q =>
    if p.2 = q.2 then HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (p.1.1 - q.1.1) else 0

lemma fermiLatKernel_neg (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ) (z : Fin d.toNat → ℤ) :
    HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (-z) =
      conj (HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ z) := by
  unfold HubbardFerro.Excess.fermiLatKernel
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [map_mul, Complex.conj_ofReal, ← UnitAddTorus.mFourier_neg]

lemma fermiMat_isHermitian (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ)
    (Ω : Finset (Fin d.toNat → ℤ)) :
    (fermiMat d n₀ s₀ μ Ω).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, fermiMat, Matrix.of_apply]
  by_cases hab : q.2 = p.2
  · rw [hab]; simp only [↓reduceIte]
    rw [RCLike.star_def, ← fermiLatKernel_neg, neg_sub]
  · have hba : p.2 ≠ q.2 := fun h => hab h.symm
    simp [hab, hba]

lemma momTrace_fermiInd_eq_trace_fermiMat_mul (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ)
    (Ω : Finset (Fin d.toNat → ℤ)) (A : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) :
    momTrace (fermiInd d n₀ s₀ μ) Ω A = ((fermiMat d n₀ s₀ μ Ω) * A).trace.re := by
  have hvol_eq : (volume : Measure (TorMom d.toNat)) =
      Measure.pi (fun _ : Fin d.toNat => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
    have h1 : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
    change Measure.pi (fun _ : Fin d.toNat => (volume : Measure UnitAddCircle)) = _
    rw [h1]
  have : IsProbabilityMeasure (volume : Measure (TorMom d.toNat)) := by
    rw [hvol_eq]; infer_instance
  have hw_cont : Continuous (multiW d n₀ s₀) := by
    unfold multiW scaleAvg
    refine continuous_finsetSum _ fun a _ => continuous_const.mul <|
      continuous_finsetSum _ fun i _ => continuous_const.mul <|
        continuous_finsetSum _ fun s _ => ?_
    exact ((((UnitAddTorus.mFourier (Pi.single a (s : ℤ))).continuous).sub continuous_const).norm.pow 2).div_const _
  have hF_meas : Measurable (fermiInd d n₀ s₀ μ) := by
    unfold fermiInd
    exact Measurable.ite (isOpen_lt hw_cont continuous_const).measurableSet
      measurable_const measurable_const
  rw [momTrace]
  have hpt : ∀ p : TorMom d.toNat,
      fermiInd d n₀ s₀ μ p *
        (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
          (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * A (x, i) (y, i)).re =
      (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
        ((UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)) *
          A (x, i) (y, i)).re := by
    intro p
    rw [← Complex.re_ofReal_mul]
    congr 1
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hpt]
  have hterm_int : ∀ (x y : ↥Ω) (i : Fin 2),
      Integrable (fun p : TorMom d.toNat =>
        ((UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)) *
          A (x, i) (y, i)) := by
    intro x y i
    refine Integrable.mul_const ?_ _
    refine Integrable.of_bound
      (((UnitAddTorus.mFourier (y.1 - x.1)).continuous.measurable.mul
        (Complex.continuous_ofReal.measurable.comp hF_meas))).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul]
    have hm : ‖(UnitAddTorus.mFourier (y.1 - x.1) p : ℂ)‖ = 1 := by
      simp [UnitAddTorus.mFourier, fourier_apply]
    rw [hm, one_mul]
    unfold fermiInd; split_ifs <;> simp
  have hsum_int : Integrable (fun p : TorMom d.toNat =>
      ∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
        ((UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)) *
          A (x, i) (y, i)) :=
    integrable_finsetSum _ fun x _ =>
      integrable_finsetSum _ fun y _ =>
        integrable_finsetSum _ fun i _ => hterm_int x y i
  have hre : (∫ p : TorMom d.toNat,
        (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
          ((UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)) *
            A (x, i) (y, i)).re) =
      (∫ p : TorMom d.toNat,
        ∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
          ((UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)) *
            A (x, i) (y, i)).re :=
    Complex.reCLM.integral_comp_comm hsum_int
  rw [hre]
  have h1 : (∫ p : TorMom d.toNat, ∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
        ((UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)) *
          A (x, i) (y, i)) =
      ∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
        HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (y.1 - x.1) * A (x, i) (y, i) := by
    rw [integral_finsetSum _ fun x _ =>
      integrable_finsetSum _ fun y _ =>
        integrable_finsetSum _ fun i _ => hterm_int x y i]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun y _ =>
      integrable_finsetSum _ fun i _ => hterm_int x y i]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_finsetSum _ fun i _ => hterm_int x y i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_const]
    rfl
  have h2 : (fermiMat d n₀ s₀ μ Ω * A).trace =
      ∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
        HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (y.1 - x.1) * A (x, i) (y, i) := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    have hrow : ∀ y : ↥Ω, ∀ i : Fin 2,
        (fermiMat d n₀ s₀ μ Ω * A).diag (y, i) =
          ∑ x : ↥Ω, HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (y.1 - x.1) * A (x, i) (y, i) := by
      intro y i
      simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, fermiMat, Matrix.of_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [hrow]
    have hswap_ix :
        (∑ y : ↥Ω, ∑ i : Fin 2, ∑ x : ↥Ω,
          HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (y.1 - x.1) * A (x, i) (y, i)) =
        ∑ y : ↥Ω, ∑ x : ↥Ω, ∑ i : Fin 2,
          HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (y.1 - x.1) * A (x, i) (y, i) := by
      apply Finset.sum_congr rfl
      intro y _
      exact Finset.sum_comm
    rw [hswap_ix, Finset.sum_comm]
  rw [h1, h2]

lemma momTrace_one_eq_trace_re {d : ℕ} (Ω : Finset (Fin d → ℤ))
    (A : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) :
    momTrace (fun _ => (1 : ℝ)) Ω A = A.trace.re := by
  have hvol_eq : (volume : Measure (TorMom d)) =
      Measure.pi (fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
    have h1 : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
    change Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle)) = _
    rw [h1]
  have : IsProbabilityMeasure (volume : Measure (TorMom d)) := by
    rw [hvol_eq]; infer_instance
  have horth : ∀ k : Fin d → ℤ,
      (∫ p : TorMom d, (UnitAddTorus.mFourier k p : ℂ)) =
        if k = 0 then 1 else 0 := by
    intro k
    have h := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin d))) 0 k
    simp only [ContinuousMap.inner_toLp, UnitAddTorus.mFourier_zero, ContinuousMap.coe_one,
      Pi.one_apply, map_one, mul_one] at h
    rw [hvol_eq]
    refine Eq.trans h ?_
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk, Ne.symm hk]
  rw [momTrace]
  simp only [one_mul]
  have hcont : ∀ (x y : ↥Ω) (i : Fin 2),
      Integrable (fun p : TorMom d => (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * A (x, i) (y, i)) :=
    fun x y i =>
      ((UnitAddTorus.mFourier (y.1 - x.1)).continuous.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hsum_int : Integrable (fun p : TorMom d =>
      ∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
        (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * A (x, i) (y, i)) :=
    integrable_finsetSum _ fun x _ =>
      integrable_finsetSum _ fun y _ =>
        integrable_finsetSum _ fun i _ => hcont x y i
  have hre : (∫ p : TorMom d,
        (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
          (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * A (x, i) (y, i)).re) =
      (∫ p : TorMom d,
        ∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
          (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * A (x, i) (y, i)).re :=
    Complex.reCLM.integral_comp_comm hsum_int
  rw [hre]
  rw [integral_finsetSum _ fun x _ =>
    integrable_finsetSum _ fun y _ =>
      integrable_finsetSum _ fun i _ => hcont x y i]
  have hval : (∑ x : ↥Ω, ∫ p : TorMom d, ∑ y : ↥Ω, ∑ i : Fin 2,
        (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * A (x, i) (y, i)) = A.trace := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun y _ =>
      integrable_finsetSum _ fun i _ => hcont x y i]
    rw [Finset.sum_eq_single x]
    · rw [integral_finsetSum _ fun i _ => hcont x x i]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_mul_const, sub_self, horth 0]
      simp [Matrix.diag_apply]
    · intro y _ hyx
      rw [integral_finsetSum _ fun i _ => hcont x y i]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : y.1 - x.1 ≠ 0 := sub_ne_zero.mpr (fun h => hyx (Subtype.ext h))
      rw [integral_mul_const, horth (y.1 - x.1)]
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ x) h
  rw [hval]

lemma momTrace_one_sub_fermiInd (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ)
    (Ω : Finset (Fin d.toNat → ℤ)) (A : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) :
    momTrace (fun p => 1 - fermiInd d n₀ s₀ μ p) Ω A =
      A.trace.re - ((fermiMat d n₀ s₀ μ Ω) * A).trace.re := by
  have hvol_eq : (volume : Measure (TorMom d.toNat)) =
      Measure.pi (fun _ : Fin d.toNat => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
    have h1 : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
    change Measure.pi (fun _ : Fin d.toNat => (volume : Measure UnitAddCircle)) = _
    rw [h1]
  have : IsProbabilityMeasure (volume : Measure (TorMom d.toNat)) := by
    rw [hvol_eq]; infer_instance
  have hw_cont : Continuous (multiW d n₀ s₀) := by
    unfold multiW scaleAvg
    refine continuous_finsetSum _ fun a _ => continuous_const.mul <|
      continuous_finsetSum _ fun i _ => continuous_const.mul <|
        continuous_finsetSum _ fun s _ => ?_
    exact ((((UnitAddTorus.mFourier (Pi.single a (s : ℤ))).continuous).sub continuous_const).norm.pow 2).div_const _
  have hF_meas : Measurable (fermiInd d n₀ s₀ μ) := by
    unfold fermiInd
    exact Measurable.ite (isOpen_lt hw_cont continuous_const).measurableSet
      measurable_const measurable_const
  let g : TorMom d.toNat → ℝ := fun p =>
    (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
      (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * A (x, i) (y, i)).re
  have hg_cont : Continuous g :=
    Complex.continuous_re.comp <|
      continuous_finsetSum _ fun x _ =>
        continuous_finsetSum _ fun y _ =>
          continuous_finsetSum _ fun i _ =>
            (UnitAddTorus.mFourier (y.1 - x.1)).continuous.mul continuous_const
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
  have hi1 : Integrable (fun p => (1 : ℝ) * g p) :=
    (hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)).const_mul 1
  have hi2 : Integrable (fun p => fermiInd d n₀ s₀ μ p * g p) := by
    refine Integrable.of_bound (hF_meas.mul hg_cont.measurable).aestronglyMeasurable (max M 0)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul]
    have h1 : ‖fermiInd d n₀ s₀ μ p‖ ≤ 1 := by unfold fermiInd; split_ifs <;> simp
    have h2 : ‖g p‖ ≤ max M 0 := (hM p (Set.mem_univ p)).trans (le_max_left M 0)
    nlinarith [norm_nonneg (g p)]
  rw [← momTrace_one_eq_trace_re Ω A, ← momTrace_fermiInd_eq_trace_fermiMat_mul d n₀ s₀ μ Ω A]
  rw [momTrace, momTrace, momTrace]
  change (∫ p : TorMom d.toNat, (1 - fermiInd d n₀ s₀ μ p) * g p) =
    (∫ p : TorMom d.toNat, 1 * g p) - (∫ p : TorMom d.toNat, fermiInd d n₀ s₀ μ p * g p)
  simp_rw [sub_mul]
  exact integral_sub hi1 hi2

lemma projMat_herm_and_idem {d : ℕ} (Ω : Finset (Fin d → ℤ))
    (χ : (Fin d → ℤ) → Fin 2 → ℂ)
    (hχ : ∀ x ∈ Ω, ∑ a : Fin 2, ‖χ x a‖ ^ 2 = 1) :
    (projMat Ω χ)ᴴ = projMat Ω χ ∧
    projMat Ω χ * projMat Ω χ = projMat Ω χ ∧
    (1 - projMat Ω χ).PosSemidef := by
  have hPh : (projMat Ω χ)ᴴ = projMat Ω χ := by
    ext ⟨x, a⟩ ⟨y, b⟩
    simp only [Matrix.conjTranspose_apply, projMat, Matrix.of_apply, rankOneProj]
    by_cases hxy : y = x
    · subst hxy; simp [mul_comm]
    · have hyx : x ≠ y := fun h => hxy h.symm
      simp [hxy, hyx]
  have hPp : projMat Ω χ * projMat Ω χ = projMat Ω χ := by
    ext ⟨x, a⟩ ⟨y, b⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, projMat, Matrix.of_apply, rankOneProj]
    rw [Finset.sum_eq_single x]
    · by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte]
        have hsum : ∑ c : Fin 2, χ x.1 a * star (χ x.1 c) * (χ x.1 c * star (χ x.1 b)) =
            (∑ c : Fin 2, (star (χ x.1 c) * χ x.1 c)) * (χ x.1 a * star (χ x.1 b)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => by ring
        rw [hsum]
        have hnorm : (∑ c : Fin 2, star (χ x.1 c) * χ x.1 c) = 1 := by
          have h1 : ∀ c : Fin 2, star (χ x.1 c) * χ x.1 c = ((‖χ x.1 c‖ ^ 2 : ℝ) : ℂ) := fun c => by
            rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
          simp_rw [h1]
          exact_mod_cast hχ x.1 x.2
        rw [hnorm, one_mul]
      · simp [hxy]
    · intro z _ hzx; simp [hzx.symm]
    · intro h; exact absurd (Finset.mem_univ x) h
  have h1P : (1 - projMat Ω χ).PosSemidef := by
    have hsq : (1 - projMat Ω χ)ᴴ * (1 - projMat Ω χ) = 1 - projMat Ω χ := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh,
        sub_mul, mul_sub, one_mul, mul_one, hPp]
      abel
    rw [← hsq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  exact ⟨hPh, hPp, h1P⟩

lemma fermiMat_sub_sq_posSemidef (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ)
    (Ω : Finset (Fin d.toNat → ℤ)) :
    (fermiMat d n₀ s₀ μ Ω - fermiMat d n₀ s₀ μ Ω * fermiMat d n₀ s₀ μ Ω).PosSemidef := by
  let F_Ω := fermiMat d n₀ s₀ μ Ω
  have hFh : F_Ω.IsHermitian := fermiMat_isHermitian d n₀ s₀ μ Ω
  have hsub_h : (F_Ω - F_Ω * F_Ω).IsHermitian := by
    ext p q
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hFh.eq]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hsub_h, fun v => ?_⟩
  let μH : Measure (TorMom d.toNat) :=
    Measure.pi (fun _ : Fin d.toNat => (AddCircle.haarAddCircle : Measure UnitAddCircle))
  have : IsProbabilityMeasure μH := by
    change IsProbabilityMeasure
      (Measure.pi fun _ : Fin d.toNat => (AddCircle.haarAddCircle : Measure UnitAddCircle))
    infer_instance
  have hvol_eq : (volume : Measure (TorMom d.toNat)) = μH := by
    have h1 : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
    change Measure.pi (fun _ : Fin d.toNat => (volume : Measure UnitAddCircle)) = _
    rw [h1]
  have hw_cont : Continuous (multiW d n₀ s₀) := by
    unfold multiW scaleAvg
    refine continuous_finsetSum _ fun a _ => continuous_const.mul <|
      continuous_finsetSum _ fun i _ => continuous_const.mul <|
        continuous_finsetSum _ fun s _ => ?_
    exact ((((UnitAddTorus.mFourier (Pi.single a (s : ℤ))).continuous).sub continuous_const).norm.pow 2).div_const _
  have hF_meas : Measurable (fermiInd d n₀ s₀ μ) := by
    unfold fermiInd
    exact Measurable.ite (isOpen_lt hw_cont continuous_const).measurableSet
      measurable_const measurable_const
  -- Express both `star v ⬝ᵥ F_Ω *ᵥ v` and `star v ⬝ᵥ (F_Ω * F_Ω) *ᵥ v` via Fourier series on `μH`
  let g : Fin 2 → TorMom d.toNat → ℂ := fun a p =>
    ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ) *
      ∑ y : ↥Ω, v (y, a) * (UnitAddTorus.mFourier (-y.1) p : ℂ)
  have hg_meas : ∀ a : Fin 2, AEStronglyMeasurable (g a) μH := fun a =>
    ((Complex.continuous_ofReal.measurable.comp hF_meas).mul
      (Finset.measurable_sum _ fun y _ =>
        measurable_const.mul (UnitAddTorus.mFourier (-y.1)).continuous.measurable)).aestronglyMeasurable
  have hg_lp : ∀ a : Fin 2, MemLp (g a) 2 μH := fun a => by
    refine MemLp.of_bound (hg_meas a) (∑ y : ↥Ω, ‖v (y, a)‖) (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [g]
    rw [norm_mul]
    have h1 : ‖((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)‖ ≤ 1 := by
      unfold fermiInd; split_ifs <;> simp
    have h2 : ‖∑ y : ↥Ω, v (y, a) * (UnitAddTorus.mFourier (-y.1) p : ℂ)‖ ≤ ∑ y : ↥Ω, ‖v (y, a)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      rw [norm_mul]
      have hm : ‖(UnitAddTorus.mFourier (-y.1) p : ℂ)‖ = 1 := by
        simp [UnitAddTorus.mFourier, fourier_apply]
      rw [hm, mul_one]
    nlinarith [norm_nonneg (∑ y : ↥Ω, v (y, a) * (UnitAddTorus.mFourier (-y.1) p : ℂ))]
  have h1 : (star v ⬝ᵥ (F_Ω *ᵥ v)).re = ∑ a : Fin 2, ∫ p : TorMom d.toNat, ‖g a p‖ ^ 2 ∂μH := by
    have hexp : star v ⬝ᵥ (F_Ω *ᵥ v) =
        ∑ a : Fin 2, ∑ x : ↥Ω, ∑ y : ↥Ω,
          star (v (x, a)) * v (y, a) *
            HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (x.1 - y.1) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, F_Ω, fermiMat, Matrix.of_apply,
        Pi.star_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte]; ring
      · intro b _ hba; simp [hba.symm]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hexp, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hnorm_ga : ∀ p : TorMom d.toNat,
        ‖g a p‖ ^ 2 =
          (∑ x : ↥Ω, ∑ y : ↥Ω, star (v (x, a)) * v (y, a) *
            ((UnitAddTorus.mFourier (x.1 - y.1) p : ℂ) * ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ))).re := by
      intro p
      dsimp only [g]
      rw [norm_mul, mul_pow]
      have hFsq : ‖((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)‖ ^ 2 = fermiInd d n₀ s₀ μ p := by
        unfold fermiInd; split_ifs <;> simp
      rw [hFsq]
      have hsum_sq : ‖∑ y : ↥Ω, v (y, a) * (UnitAddTorus.mFourier (-y.1) p : ℂ)‖ ^ 2 =
          (∑ x : ↥Ω, ∑ y : ↥Ω, star (v (x, a)) * v (y, a) *
            (UnitAddTorus.mFourier (x.1 - y.1) p : ℂ)).re := by
        have hc : ‖∑ y : ↥Ω, v (y, a) * (UnitAddTorus.mFourier (-y.1) p : ℂ)‖ ^ 2 =
            (star (∑ x : ↥Ω, v (x, a) * (UnitAddTorus.mFourier (-x.1) p : ℂ)) *
              (∑ y : ↥Ω, v (y, a) * (UnitAddTorus.mFourier (-y.1) p : ℂ))).re := by
          rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        rw [hc, star_sum, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hsub : x.1 - y.1 = x.1 + (-y.1) := by abel
        rw [hsub, UnitAddTorus.mFourier_add, star_mul']
        have hm : star (UnitAddTorus.mFourier (-x.1) p : ℂ) = (UnitAddTorus.mFourier x.1 p : ℂ) := by
          rw [RCLike.star_def, ← UnitAddTorus.mFourier_neg, neg_neg]
        rw [hm]
        ring
      rw [hsum_sq, ← Complex.re_ofReal_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    simp_rw [hnorm_ga]
    have hterm_int : ∀ x y : ↥Ω,
        Integrable (fun p : TorMom d.toNat =>
          star (v (x, a)) * v (y, a) *
            ((UnitAddTorus.mFourier (x.1 - y.1) p : ℂ) * ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ))) μH := by
      intro x y
      refine Integrable.const_mul ?_ _
      refine Integrable.of_bound
        (((UnitAddTorus.mFourier (x.1 - y.1)).continuous.measurable.mul
          (Complex.continuous_ofReal.measurable.comp hF_meas))).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p => ?_)
      rw [norm_mul]
      have hm : ‖(UnitAddTorus.mFourier (x.1 - y.1) p : ℂ)‖ = 1 := by
        simp [UnitAddTorus.mFourier, fourier_apply]
      rw [hm, one_mul]; unfold fermiInd; split_ifs <;> simp
    have hsum_int : Integrable (fun p : TorMom d.toNat =>
        ∑ x : ↥Ω, ∑ y : ↥Ω, star (v (x, a)) * v (y, a) *
          ((UnitAddTorus.mFourier (x.1 - y.1) p : ℂ) * ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ))) μH :=
      integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hterm_int x y
    have hre_a : (∫ p : TorMom d.toNat,
          (∑ x : ↥Ω, ∑ y : ↥Ω, star (v (x, a)) * v (y, a) *
            ((UnitAddTorus.mFourier (x.1 - y.1) p : ℂ) * ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ))).re ∂μH) =
        (∫ p : TorMom d.toNat,
          ∑ x : ↥Ω, ∑ y : ↥Ω, star (v (x, a)) * v (y, a) *
            ((UnitAddTorus.mFourier (x.1 - y.1) p : ℂ) * ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)) ∂μH).re :=
      Complex.reCLM.integral_comp_comm hsum_int
    rw [hre_a, integral_finsetSum _ fun x _ =>
      integrable_finsetSum _ fun y _ => hterm_int x y]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun y _ => hterm_int x y]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_const_mul, ← hvol_eq]
    rfl
  have h2 : (star v ⬝ᵥ ((F_Ω * F_Ω) *ᵥ v)).re ≤ ∑ a : Fin 2, ∫ p : TorMom d.toNat, ‖g a p‖ ^ 2 ∂μH := by
    have hsq : (star v ⬝ᵥ ((F_Ω * F_Ω) *ᵥ v)).re =
        ∑ a : Fin 2, ∑ x : ↥Ω,
          ‖∫ p : TorMom d.toNat, (UnitAddTorus.mFourier x.1 p : ℂ) * g a p ∂μH‖ ^ 2 := by
      have hdot : star v ⬝ᵥ ((F_Ω * F_Ω) *ᵥ v) = star (F_Ω *ᵥ v) ⬝ᵥ (F_Ω *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec, hFh.eq]
      rw [hdot, dotProduct, Fintype.sum_prod_type]
      simp_rw [Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      congr 1
      have hFv : (F_Ω *ᵥ v) (x, a) =
          ∫ p : TorMom d.toNat, (UnitAddTorus.mFourier x.1 p : ℂ) * g a p ∂μH := by
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, F_Ω, fermiMat, Matrix.of_apply]
        have hrow : ∀ y : ↥Ω,
            (∑ b : Fin 2, (if a = b then HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (x.1 - y.1) else 0) *
              v (y, b)) =
            HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (x.1 - y.1) * v (y, a) := by
          intro y
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hba; simp [hba.symm]
          · intro h; exact absurd (Finset.mem_univ a) h
        simp_rw [hrow]
        have hterm : ∀ y : ↥Ω,
            Integrable (fun p : TorMom d.toNat =>
              v (y, a) * ((UnitAddTorus.mFourier (x.1 - y.1) p : ℂ) *
                ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ))) μH := by
          intro y
          refine Integrable.const_mul ?_ _
          refine Integrable.of_bound
            (((UnitAddTorus.mFourier (x.1 - y.1)).continuous.measurable.mul
              (Complex.continuous_ofReal.measurable.comp hF_meas))).aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun p => ?_)
          rw [norm_mul]
          have hm : ‖(UnitAddTorus.mFourier (x.1 - y.1) p : ℂ)‖ = 1 := by
            simp [UnitAddTorus.mFourier, fourier_apply]
          rw [hm, one_mul]; unfold fermiInd; split_ifs <;> simp
        have hrew : (fun p : TorMom d.toNat => (UnitAddTorus.mFourier x.1 p : ℂ) * g a p) =
            fun p => ∑ y : ↥Ω, v (y, a) *
              ((UnitAddTorus.mFourier (x.1 - y.1) p : ℂ) * ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)) := by
          funext p
          dsimp only [g]
          rw [← mul_assoc, mul_comm (UnitAddTorus.mFourier x.1 p : ℂ), mul_assoc, Finset.mul_sum,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hsub : x.1 - y.1 = x.1 + (-y.1) := by abel
          rw [hsub, UnitAddTorus.mFourier_add]
          ring
        rw [hrew, integral_finsetSum _ fun y _ => hterm y]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [integral_const_mul, ← hvol_eq, mul_comm]
        rfl
      rw [hFv]
    rw [hsq]
    refine Finset.sum_le_sum fun a _ => ?_
    let gLp : Lp ℂ 2 μH := (hg_lp a).toLp (g a)
    have hparseval := UnitAddTorus.hasSum_sq_mFourierCoeff gLp
    have hcoeff : ∀ z : Fin d.toNat → ℤ,
        UnitAddTorus.mFourierCoeff gLp z =
          ∫ p : TorMom d.toNat, (UnitAddTorus.mFourier (-z) p : ℂ) * g a p ∂μH := by
      intro z
      unfold UnitAddTorus.mFourierCoeff
      refine integral_congr_ae ?_
      filter_upwards [(hg_lp a).coeFn_toLp] with p hp
      rw [hp, smul_eq_mul]
    have hint_norm : (∫ p : TorMom d.toNat, ‖gLp p‖ ^ 2 ∂μH) =
        ∫ p : TorMom d.toNat, ‖g a p‖ ^ 2 ∂μH := by
      refine integral_congr_ae ?_
      filter_upwards [(hg_lp a).coeFn_toLp] with p hp
      rw [hp]
    simp_rw [hcoeff] at hparseval
    change HasSum (fun z : Fin d.toNat → ℤ =>
      ‖∫ p : TorMom d.toNat, (UnitAddTorus.mFourier (-z) p : ℂ) * g a p ∂μH‖ ^ 2)
      (∫ p : TorMom d.toNat, ‖gLp p‖ ^ 2 ∂μH) at hparseval
    rw [hint_norm] at hparseval
    have hparseval' : HasSum (fun z : Fin d.toNat → ℤ =>
        ‖∫ p : TorMom d.toNat, (UnitAddTorus.mFourier z p : ℂ) * g a p ∂μH‖ ^ 2)
        (∫ p : TorMom d.toNat, ‖g a p‖ ^ 2 ∂μH) :=
      (Equiv.neg (Fin d.toNat → ℤ)).hasSum_iff.mp hparseval
    rw [Finset.univ_eq_attach, Finset.sum_attach Ω (fun z =>
      ‖∫ p : TorMom d.toNat, (UnitAddTorus.mFourier z p : ℂ) * g a p ∂μH‖ ^ 2)]
    rw [← hparseval'.tsum_eq]
    exact hparseval'.summable.sum_le_tsum Ω (fun _ _ => sq_nonneg _)
  have hsub_dot : star v ⬝ᵥ ((F_Ω - F_Ω * F_Ω) *ᵥ v) =
      star v ⬝ᵥ (F_Ω *ᵥ v) - star v ⬝ᵥ ((F_Ω * F_Ω) *ᵥ v) := by
    simp only [dotProduct, Matrix.sub_mulVec, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have him_zero : (star v ⬝ᵥ ((F_Ω - F_Ω * F_Ω) *ᵥ v)).im = 0 := by
    have hconj : star (star v ⬝ᵥ ((F_Ω - F_Ω * F_Ω) *ᵥ v)) =
        star v ⬝ᵥ ((F_Ω - F_Ω * F_Ω) *ᵥ v) := by
      have h1 : ∀ p q : ↥Ω × Fin 2, star ((F_Ω - F_Ω * F_Ω) p q) = (F_Ω - F_Ω * F_Ω) q p :=
        fun p q => congrFun (congrFun hsub_h q) p
      simp only [dotProduct, Matrix.mulVec, star_sum, star_mul, Pi.star_apply, star_star,
        Finset.mul_sum, h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    have him := congrArg Complex.im hconj
    simp only [RCLike.star_def, Complex.conj_im] at him
    linarith
  change 0 ≤ star v ⬝ᵥ ((F_Ω - F_Ω * F_Ω) *ᵥ v)
  rw [Complex.nonneg_iff]
  refine ⟨?_, him_zero.symm⟩
  rw [hsub_dot, Complex.sub_re]
  linarith

lemma matHSSq_gamma_sub_fermiMat_le_hsDistSq (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ)
    (Ω : Finset (Fin d.toNat → ℤ))
    (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
    (hχ : ∀ x ∈ Ω, ∑ a : Fin 2, ‖χ x a‖ ^ 2 = 1)
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ)
    (hΓ : IsAdmissibleGamma Ω χ Γ) :
    HubbardFerro.Holes.matHSSq (Γ - fermiMat d n₀ s₀ μ Ω * projMat Ω χ) ≤
      hsDistSq d n₀ s₀ μ Ω χ Γ := by
  let F_Ω := fermiMat d n₀ s₀ μ Ω
  let P := projMat Ω χ
  obtain ⟨hPh, hPp, _⟩ := projMat_herm_and_idem Ω χ hχ
  have hPP : P * P = P := hPp
  have hFh : F_Ωᴴ = F_Ω := fermiMat_isHermitian d n₀ s₀ μ Ω
  have hΓh : Γᴴ = Γ := hΓ.1.isHermitian
  have hhs_eq : hsDistSq d n₀ s₀ μ Ω χ Γ =
      (Γ * Γ).trace.re + (F_Ω * P).trace.re -
        (F_Ω * (P * Γ)).trace.re - (F_Ω * (Γ * P)).trace.re := by
    unfold hsDistSq
    rw [momTrace_one_sub_fermiInd, momTrace_fermiInd_eq_trace_fermiMat_mul]
    have hPG : (P - Γ) * (P - Γ) = P - P * Γ - Γ * P + Γ * Γ := by
      simp only [sub_mul, mul_sub, hPP]
      abel
    have hexp : F_Ω * ((P - Γ) * (P - Γ)) =
        F_Ω * P - F_Ω * (P * Γ) - F_Ω * (Γ * P) + F_Ω * (Γ * Γ) := by
      rw [hPG]
      simp only [mul_add, mul_sub]
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      Complex.add_re, Complex.sub_re, Complex.sub_re]
    ring
  have hmat_eq : HubbardFerro.Holes.matHSSq (Γ - F_Ω * P) =
      (Γ * Γ).trace.re + (P * (F_Ω * F_Ω) * P).trace.re -
        (F_Ω * (P * Γ)).trace.re - (F_Ω * (Γ * P)).trace.re := by
    have htr : HubbardFerro.Holes.matHSSq (Γ - F_Ω * P) =
        ((Γ - F_Ω * P)ᴴ * (Γ - F_Ω * P)).trace.re := by
      unfold HubbardFerro.Holes.matHSSq
      rw [Matrix.trace, Complex.re_sum]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [htr, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hΓh, hFh, hPh]
    have hexp : (Γ - P * F_Ω) * (Γ - F_Ω * P) =
        Γ * Γ - Γ * (F_Ω * P) - (P * F_Ω) * Γ + P * (F_Ω * F_Ω) * P := by
      simp only [sub_mul, mul_sub, Matrix.mul_assoc]
      abel
    have ht1 : (Γ * (F_Ω * P)).trace = (F_Ω * (P * Γ)).trace := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    have ht2 : ((P * F_Ω) * Γ).trace = (F_Ω * (Γ * P)).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, ht1, ht2,
      Complex.add_re, Complex.sub_re, Complex.sub_re]
    ring
  have hdiff_psd : (Pᴴ * (F_Ω - F_Ω * F_Ω) * P).PosSemidef :=
    (fermiMat_sub_sq_posSemidef d n₀ s₀ μ Ω).conjTranspose_mul_mul_same P
  have htr_nn : 0 ≤ (Pᴴ * (F_Ω - F_Ω * F_Ω) * P).trace.re := by
    have htr := hdiff_psd.trace_nonneg
    rw [Complex.nonneg_iff] at htr
    exact htr.1
  have htr_sub : (Pᴴ * (F_Ω - F_Ω * F_Ω) * P).trace.re =
      (F_Ω * P).trace.re - (P * (F_Ω * F_Ω) * P).trace.re := by
    have hPH : Pᴴ = P := hPh
    rw [hPH, mul_sub, sub_mul, Matrix.trace_sub, Complex.sub_re]
    have ht : (P * F_Ω * P).trace = (F_Ω * P).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPP, Matrix.trace_mul_comm]
    rw [ht]
  linarith

/-- **Step 2 of Proposition 7.2 (single-triple restricted trace inequality):**
`Tr(1_G Γ) ≤ 2 * hsDistSq + 2 * fermiRho * |G| + impurityTrace Γ`. -/
lemma step2_trace_restrict_le (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ)
    (Ω : Finset (Fin d.toNat → ℤ))
    (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
    (hχ : ∀ x ∈ Ω, ∑ a : Fin 2, ‖χ x a‖ ^ 2 = 1)
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ)
    (hΓ : IsAdmissibleGamma Ω χ Γ)
    (G : Finset (Fin d.toNat → ℤ)) :
    (∑ x : ↥Ω, if x.1 ∈ G then ∑ a : Fin 2, (Γ (x, a) (x, a)).re else 0) ≤
      2 * hsDistSq d n₀ s₀ μ Ω χ Γ +
        2 * fermiRho d n₀ s₀ μ * (G.card : ℝ) +
        impurityTrace Γ := by
  obtain ⟨_, _, h1P⟩ := projMat_herm_and_idem Ω χ hχ
  have h1Γ : (1 - Γ).PosSemidef := by
    have heq : (1 : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) - Γ =
        (1 - projMat Ω χ) + (projMat Ω χ - Γ) := by abel
    rw [heq]
    exact h1P.add hΓ.2
  have hΓh : Γᴴ = Γ := hΓ.1.isHermitian
  have h1Γh : (1 - Γ)ᴴ = 1 - Γ := h1Γ.isHermitian
  have hsingle_dot : ∀ (M : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) (p : ↥Ω × Fin 2),
      star (Pi.single p (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single p (1 : ℂ)) = M p p := by
    intro M p
    rw [dotProduct, Finset.sum_eq_single p]
    · rw [Pi.star_apply, Pi.single_eq_same, star_one, one_mul, Matrix.mulVec, dotProduct,
        Finset.sum_eq_single p]
      · rw [Pi.single_eq_same, mul_one]
      · intro q _ hqp; rw [Pi.single_eq_of_ne hqp, mul_zero]
      · intro h; exact absurd (Finset.mem_univ p) h
    · intro q _ hqp; rw [Pi.star_apply, Pi.single_eq_of_ne hqp, star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ p) h
  have himp_psd : (Γ - Γ * Γ).PosSemidef := by
    have hid : Γ - Γ * Γ = Γᴴ * (1 - Γ) * Γ + (1 - Γ)ᴴ * Γ * (1 - Γ) := by
      rw [hΓh, h1Γh]
      simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.mul_assoc]
      abel
    rw [hid]
    exact (h1Γ.conjTranspose_mul_mul_same Γ).add (hΓ.1.conjTranspose_mul_mul_same (1 - Γ))
  have hdiag_nn : ∀ p : ↥Ω × Fin 2, 0 ≤ ((Γ - Γ * Γ) p p).re := fun p => by
    have h := himp_psd.re_dotProduct_nonneg (Pi.single p (1 : ℂ))
    simpa only [RCLike.re_to_complex, hsingle_dot (Γ - Γ * Γ) p] using h
  -- Split `Γ = Γ * Γ + (Γ - Γ * Γ)`
  have hsplit_sum :
      (∑ x : ↥Ω, if x.1 ∈ G then ∑ a : Fin 2, (Γ (x, a) (x, a)).re else 0) =
      (∑ x : ↥Ω, if x.1 ∈ G then ∑ a : Fin 2, ((Γ * Γ) (x, a) (x, a)).re else 0) +
      (∑ x : ↥Ω, if x.1 ∈ G then ∑ a : Fin 2, ((Γ - Γ * Γ) (x, a) (x, a)).re else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxG : x.1 ∈ G
    · simp only [hxG, ↓reduceIte, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [Matrix.sub_apply]
    · simp [hxG]
  have himp_le :
      (∑ x : ↥Ω, if x.1 ∈ G then ∑ a : Fin 2, ((Γ - Γ * Γ) (x, a) (x, a)).re else 0) ≤
        impurityTrace Γ := by
    unfold impurityTrace
    rw [Matrix.trace, Fintype.sum_prod_type, Complex.re_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Complex.re_sum]
    by_cases hxG : x.1 ∈ G
    · simp only [hxG, ↓reduceIte, Matrix.diag_apply]; exact le_rfl
    · simp only [hxG, ↓reduceIte]
      exact Finset.sum_nonneg fun a _ => hdiag_nn (x, a)
  let F_Ω := fermiMat d n₀ s₀ μ Ω
  let P := projMat Ω χ
  have hsq_le :
      (∑ x : ↥Ω, if x.1 ∈ G then ∑ a : Fin 2, ((Γ * Γ) (x, a) (x, a)).re else 0) ≤
        2 * HubbardFerro.Holes.matHSSq (Γ - F_Ω * P) +
          2 * fermiRho d n₀ s₀ μ * (G.card : ℝ) := by
    have hdiag_sq : ∀ p : ↥Ω × Fin 2, ((Γ * Γ) p p).re = ∑ q : ↥Ω × Fin 2, ‖Γ p q‖ ^ 2 := fun p => by
      rw [Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hsym : Γ q p = conj (Γ p q) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hΓh q) p).symm
      rw [hsym, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hnorm_ineq : ∀ p q : ↥Ω × Fin 2,
        ‖Γ p q‖ ^ 2 ≤ 2 * ‖(Γ - F_Ω * P) p q‖ ^ 2 + 2 * ‖(F_Ω * P) p q‖ ^ 2 := fun p q => by
      have h1 : ‖Γ p q‖ ≤ ‖(Γ - F_Ω * P) p q‖ + ‖(F_Ω * P) p q‖ := by
        simpa [Matrix.sub_apply] using norm_add_le ((Γ - F_Ω * P) p q) ((F_Ω * P) p q)
      nlinarith [sq_nonneg (‖(Γ - F_Ω * P) p q‖ - ‖(F_Ω * P) p q‖),
        norm_nonneg (Γ p q)]
    have hFP_row : ∀ x : ↥Ω,
        ∑ a : Fin 2, ∑ q : ↥Ω × Fin 2, ‖(F_Ω * P) (x, a) q‖ ^ 2 ≤ fermiRho d n₀ s₀ μ := by
      intro x
      have hentry : ∀ (a : Fin 2) (y : ↥Ω) (b : Fin 2),
          (F_Ω * P) (x, a) (y, b) =
            HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (x.1 - y.1) *
              (χ y.1 a * star (χ y.1 b)) := by
        intro a y b
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, F_Ω, fermiMat, P, projMat,
          Matrix.of_apply, rankOneProj]
        rw [Finset.sum_eq_single y]
        · simp only [↓reduceIte]
          rw [Finset.sum_eq_single a]
          · simp
          · intro c _ hca; simp [hca.symm]
          · intro h; exact absurd (Finset.mem_univ a) h
        · intro z _ hzy; simp [hzy]
        · intro h; exact absurd (Finset.mem_univ y) h
      simp_rw [Fintype.sum_prod_type, hentry]
      have hnorm_e : ∀ (a : Fin 2) (y : ↥Ω) (b : Fin 2),
          ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (x.1 - y.1) *
            (χ y.1 a * star (χ y.1 b))‖ ^ 2 =
          ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (x.1 - y.1)‖ ^ 2 *
            (‖χ y.1 a‖ ^ 2 * ‖χ y.1 b‖ ^ 2) := fun a y b => by
        rw [norm_mul, norm_mul, norm_star, mul_pow, mul_pow]
      simp_rw [hnorm_e, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hy_eq : ∀ y : ↥Ω,
          (∑ a : Fin 2, ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (x.1 - y.1)‖ ^ 2 *
            (‖χ y.1 a‖ ^ 2 * ∑ b : Fin 2, ‖χ y.1 b‖ ^ 2)) =
          ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (x.1 - y.1)‖ ^ 2 := fun y => by
        rw [hχ y.1 y.2]
        simp_rw [mul_one, ← Finset.mul_sum, hχ y.1 y.2, mul_one]
      simp_rw [hy_eq]
      have hdiag_F : (star (Pi.single (x, (0 : Fin 2)) (1 : ℂ)) ⬝ᵥ
          (F_Ω *ᵥ Pi.single (x, (0 : Fin 2)) (1 : ℂ))).re = fermiRho d n₀ s₀ μ := by
        rw [hsingle_dot F_Ω (x, (0 : Fin 2))]
        simp only [F_Ω, fermiMat, Matrix.of_apply, ↓reduceIte, sub_self]
        unfold HubbardFerro.Excess.fermiLatKernel fermiRho
        have h0 : ∀ p : TorMom d.toNat,
            (UnitAddTorus.mFourier (0 : Fin d.toNat → ℤ) p : ℂ) *
              ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ) = ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ) := fun p => by
          simp only [UnitAddTorus.mFourier_zero, ContinuousMap.coe_one, Pi.one_apply, one_mul]
        simp_rw [h0]
        have hw_cont : Continuous (multiW d n₀ s₀) := by
          unfold multiW scaleAvg
          refine continuous_finsetSum _ fun a _ => continuous_const.mul <|
            continuous_finsetSum _ fun i _ => continuous_const.mul <|
              continuous_finsetSum _ fun s _ => ?_
          exact ((((UnitAddTorus.mFourier (Pi.single a (s : ℤ))).continuous).sub continuous_const).norm.pow 2).div_const _
        have hF_meas : Measurable (fermiInd d n₀ s₀ μ) := by
          unfold fermiInd
          exact Measurable.ite (isOpen_lt hw_cont continuous_const).measurableSet
            measurable_const measurable_const
        have hvol_eq : (volume : Measure (TorMom d.toNat)) =
            Measure.pi (fun _ : Fin d.toNat => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
          have h1 : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
            simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
          change Measure.pi (fun _ : Fin d.toNat => (volume : Measure UnitAddCircle)) = _
          rw [h1]
        have : IsProbabilityMeasure (volume : Measure (TorMom d.toNat)) := by
          rw [hvol_eq]; infer_instance
        have hint : Integrable (fun p : TorMom d.toNat => ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)) := by
          refine Integrable.of_bound (Complex.continuous_ofReal.measurable.comp hF_meas).aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun p => ?_)
          unfold fermiInd; split_ifs <;> simp
        exact (Complex.reCLM.integral_comp_comm hint).symm
      have hdiag_F2 : (star (Pi.single (x, (0 : Fin 2)) (1 : ℂ)) ⬝ᵥ
          ((F_Ω * F_Ω) *ᵥ Pi.single (x, (0 : Fin 2)) (1 : ℂ))).re =
          ∑ y : ↥Ω, ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (x.1 - y.1)‖ ^ 2 := by
        rw [hsingle_dot (F_Ω * F_Ω) (x, (0 : Fin 2)), Matrix.mul_apply, Fintype.sum_prod_type,
          Complex.re_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Complex.re_sum, Finset.sum_eq_single (0 : Fin 2)]
        · simp only [F_Ω, fermiMat, Matrix.of_apply, ↓reduceIte]
          have hneg : y.1 - x.1 = -(x.1 - y.1) := by abel
          rw [hneg, fermiLatKernel_neg, Complex.mul_conj, Complex.ofReal_re,
            Complex.normSq_eq_norm_sq]
        · intro b _ hb0
          simp only [F_Ω, fermiMat, Matrix.of_apply, hb0.symm, ↓reduceIte, zero_mul, Complex.zero_re]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hpsd := (fermiMat_sub_sq_posSemidef d n₀ s₀ μ Ω).re_dotProduct_nonneg
        (Pi.single (x, (0 : Fin 2)) (1 : ℂ))
      have hsub_dot : star (Pi.single (x, (0 : Fin 2)) (1 : ℂ)) ⬝ᵥ
          ((F_Ω - F_Ω * F_Ω) *ᵥ Pi.single (x, (0 : Fin 2)) (1 : ℂ)) =
        star (Pi.single (x, (0 : Fin 2)) (1 : ℂ)) ⬝ᵥ
          (F_Ω *ᵥ Pi.single (x, (0 : Fin 2)) (1 : ℂ)) -
        star (Pi.single (x, (0 : Fin 2)) (1 : ℂ)) ⬝ᵥ
          ((F_Ω * F_Ω) *ᵥ Pi.single (x, (0 : Fin 2)) (1 : ℂ)) := by
        rw [hsingle_dot, hsingle_dot, hsingle_dot, Matrix.sub_apply]
      rw [RCLike.re_to_complex, hsub_dot, Complex.sub_re] at hpsd
      linarith
    have hpt_x : ∀ x : ↥Ω,
        (if x.1 ∈ G then ∑ a : Fin 2, ((Γ * Γ) (x, a) (x, a)).re else 0) ≤
        2 * (∑ a : Fin 2, ∑ q : ↥Ω × Fin 2, ‖(Γ - F_Ω * P) (x, a) q‖ ^ 2) +
          (if x.1 ∈ G then 2 * fermiRho d n₀ s₀ μ else 0) := by
      intro x
      by_cases hxG : x.1 ∈ G
      · simp only [hxG, ↓reduceIte, hdiag_sq]
        have h1 : ∑ a : Fin 2, ∑ q : ↥Ω × Fin 2, ‖Γ (x, a) q‖ ^ 2 ≤
            ∑ a : Fin 2, ∑ q : ↥Ω × Fin 2,
              (2 * ‖(Γ - F_Ω * P) (x, a) q‖ ^ 2 + 2 * ‖(F_Ω * P) (x, a) q‖ ^ 2) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun q _ => hnorm_ineq (x, a) q
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
        linarith [hFP_row x]
      · simp only [hxG, ↓reduceIte, add_zero]
        exact mul_nonneg zero_le_two
          (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun q _ => sq_nonneg _)
    calc (∑ x : ↥Ω, if x.1 ∈ G then ∑ a : Fin 2, ((Γ * Γ) (x, a) (x, a)).re else 0)
        ≤ ∑ x : ↥Ω, (2 * (∑ a : Fin 2, ∑ q : ↥Ω × Fin 2, ‖(Γ - F_Ω * P) (x, a) q‖ ^ 2) +
            (if x.1 ∈ G then 2 * fermiRho d n₀ s₀ μ else 0)) :=
          Finset.sum_le_sum fun x _ => hpt_x x
      _ = 2 * HubbardFerro.Holes.matHSSq (Γ - F_Ω * P) +
            (∑ x : ↥Ω, if x.1 ∈ G then 2 * fermiRho d n₀ s₀ μ else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1; congr 1
          unfold HubbardFerro.Holes.matHSSq
          rw [Fintype.sum_prod_type]
      _ ≤ 2 * HubbardFerro.Holes.matHSSq (Γ - F_Ω * P) +
            2 * fermiRho d n₀ s₀ μ * (G.card : ℝ) := by
          refine add_le_add_right ?_ _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm _ (2 * fermiRho d n₀ s₀ μ)]
          have hρ_nn : 0 ≤ fermiRho d n₀ s₀ μ := by
            unfold fermiRho
            refine integral_nonneg fun p => ?_
            unfold fermiInd; split_ifs <;> norm_num
          have hcard_le : ((Finset.univ.filter fun x : ↥Ω => x.1 ∈ G).card : ℝ) ≤ (G.card : ℝ) := by
            have hinj : (Finset.univ.filter fun x : ↥Ω => x.1 ∈ G).card ≤ G.card := by
              refine Finset.card_le_card_of_injOn (fun x => x.1)
                (fun x hx => (Finset.mem_filter.mp hx).2)
                (fun x₁ _ x₂ _ h => Subtype.ext h)
            exact_mod_cast hinj
          exact mul_le_mul_of_nonneg_left hcard_le (mul_nonneg zero_le_two hρ_nn)
  have hhs := matHSSq_gamma_sub_fermiMat_le_hsDistSq d n₀ s₀ μ Ω χ hχ Γ hΓ
  linarith

/-! ### Threshold `R₀(ε, c)` Construction for Proposition 7.2 -/

def prop72_lprime_raw (d : Dim) (ℓ : ℝ) (j : ℕ) : ℝ :=
  max (4 * (ℓ + 3))
    (Classical.choose
      (hook_D5_fermi_kernel_tail_small d (kappaConst d) (1 / ((j + 1 : ℕ) : ℝ))
        (kappaConst_pos d) (by positivity)))

def prop72_lprime_seq (d : Dim) (ℓ : ℝ) (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).sup' ⟨0, by simp⟩ (prop72_lprime_raw d ℓ)

lemma prop72_lprime_seq_ge_base (d : Dim) (ℓ : ℝ) (k : ℕ) :
    4 * (ℓ + 3) ≤ prop72_lprime_seq d ℓ k := by
  unfold prop72_lprime_seq
  exact (le_max_left _ _).trans
    (Finset.le_sup' (prop72_lprime_raw d ℓ) (by simp : 0 ∈ Finset.range (k + 1)))

lemma prop72_lprime_seq_ge_tail (d : Dim) (ℓ : ℝ) (k : ℕ) :
    Classical.choose
      (hook_D5_fermi_kernel_tail_small d (kappaConst d) (1 / ((k + 1 : ℕ) : ℝ))
        (kappaConst_pos d) (by positivity)) ≤ prop72_lprime_seq d ℓ k := by
  unfold prop72_lprime_seq
  exact (le_max_right _ _).trans
    (Finset.le_sup' (prop72_lprime_raw d ℓ) (by simp : k ∈ Finset.range (k + 1)))

lemma prop72_lprime_seq_mono (d : Dim) (ℓ : ℝ) :
    Monotone (prop72_lprime_seq d ℓ) := by
  intro k₁ k₂ hk
  unfold prop72_lprime_seq
  refine Finset.sup'_le _ _ fun j hj =>
    Finset.le_sup' (prop72_lprime_raw d ℓ) (Finset.mem_range.mpr ?_)
  have := Finset.mem_range.mp hj
  omega

def prop72_k_of_eps (d : Dim) (ℓ : ℝ) (ε : ℝ) : ℕ :=
  ((Finset.range (⌊ε⁻¹⌋₊ + 1)).filter fun k =>
    (prop72_lprime_seq d ℓ k) ^ (2 * d.toNat + 6) * (ε ^ (1 / 4 : ℝ)) ≤ 1).sup id

lemma prop72_k_of_eps_tendsto (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n ∧ ε n < 1) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => prop72_k_of_eps d ℓ (ε n)) atTop atTop ∧
    ∀ᶠ n in atTop,
      (prop72_lprime_seq d ℓ (prop72_k_of_eps d ℓ (ε n))) ^ (2 * d.toNat + 6) *
        ((ε n) ^ (1 / 4 : ℝ)) ≤ 1 := by
  have hquarter_lim : Tendsto (fun n => (ε n) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    have hcont := (Real.continuousAt_rpow_const (0 : ℝ) (1 / 4 : ℝ) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at hcont
    exact hcont.comp hε_lim
  have hinv_top : Tendsto (fun n => (ε n)⁻¹) atTop atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ε hε_lim
        (Filter.Eventually.of_forall fun n => (hε_pos n).1))
  have hk_top : Tendsto (fun n => prop72_k_of_eps d ℓ (ε n)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro K
    have hposL : 0 < (prop72_lprime_seq d ℓ K) ^ (2 * d.toNat + 6) := by
      have hbase : 0 < prop72_lprime_seq d ℓ K := by
        linarith [prop72_lprime_seq_ge_base d ℓ K]
      exact pow_pos hbase _
    have hev1 := hinv_top.eventually_ge_atTop (K : ℝ)
    have hev2 := (hquarter_lim.eventually
      (gt_mem_nhds (inv_pos.mpr hposL))).mono fun n hn => by
        have hm := mul_le_mul_of_nonneg_left hn.le hposL.le
        rwa [mul_inv_cancel₀ hposL.ne'] at hm
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
    refine ⟨N₀, fun n hn => ?_⟩
    obtain ⟨h1, h2⟩ := hN₀ n hn
    have hK_le : K ≤ ⌊(ε n)⁻¹⌋₊ := Nat.le_floor h1
    have hmem : K ∈ (Finset.range (⌊(ε n)⁻¹⌋₊ + 1)).filter (fun k =>
        (prop72_lprime_seq d ℓ k) ^ (2 * d.toNat + 6) * ((ε n) ^ (1 / 4 : ℝ)) ≤ 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h2⟩
    exact Finset.le_sup (f := id) hmem
  refine ⟨hk_top, ?_⟩
  have hpos0 : 0 < (prop72_lprime_seq d ℓ 0) ^ (2 * d.toNat + 6) := by
    have hbase : 0 < prop72_lprime_seq d ℓ 0 := by
      linarith [prop72_lprime_seq_ge_base d ℓ 0]
    exact pow_pos hbase _
  filter_upwards [hquarter_lim.eventually (gt_mem_nhds (inv_pos.mpr hpos0))] with n hn
  have h0_le : (prop72_lprime_seq d ℓ 0) ^ (2 * d.toNat + 6) * ((ε n) ^ (1 / 4 : ℝ)) ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hn.le hpos0.le
    rwa [mul_inv_cancel₀ hpos0.ne'] at hm
  let S := (Finset.range (⌊(ε n)⁻¹⌋₊ + 1)).filter fun k =>
    (prop72_lprime_seq d ℓ k) ^ (2 * d.toNat + 6) * ((ε n) ^ (1 / 4 : ℝ)) ≤ 1
  have h0_mem : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), h0_le⟩
  have hne : S.Nonempty := ⟨0, h0_mem⟩
  have hmax_eq : S.sup id = S.max' hne := by
    apply le_antisymm
    · exact Finset.sup_le fun k hk => Finset.le_max' S k hk
    · exact Finset.le_sup (f := id) (Finset.max'_mem S hne)
  have hmem_sup : prop72_k_of_eps d ℓ (ε n) ∈ S := by
    change S.sup id ∈ S
    rw [hmax_eq]
    exact Finset.max'_mem S hne
  exact (Finset.mem_filter.mp hmem_sup).2

/-- Bundled threshold `R₀(ε, c)` and pre-wired hook parameters `(n₀, η_scale)` for Proposition 7.2. -/
lemma prop72_exists_R0 (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ) (lem_7_1 : Lem71Inputs d) :
    ∃ (c₁_D2 C_D2 C_D3 : ℝ) (R₀ : ℝ → ℝ → ℝ),
      0 < c₁_D2 ∧ 0 < C_D2 ∧ 0 < C_D3 ∧
      (∀ ε c, 0 < R₀ ε c) ∧
      ∀ (ε c : ℝ), 0 < ε → ε < 1 → 0 < c → c ≤ rhoStarConst d / 2 →
        let ξ := (1 - ε) * ε * c
        let k := prop72_k_of_eps d ℓ ε
        let ℓ' := prop72_lprime_seq d ℓ k
        let ℓ'' := 2 * ℓ' + 4
        ∃ (n₀ : ℕ) (η_scale : ℝ),
          1 ≤ n₀ ∧ 0 < η_scale ∧
          ∀ (L : ℕ) [NeZero L], IsEvenTorusSize L →
          ∀ (U : ℝ), 0 < U →
            let R := polaronR d U
            let μ := kappaConst d * R ^ (-2 : ℤ)
            R₀ ε c ≤ R → R₀ ε c * R ≤ (L : ℝ) →
            ∀ (h : ℕ), 1 ≤ h → h ≤ torusSites d L →
              (h : ℝ) * R ^ d.toReal / (torusSites d L : ℝ) ≤ rhoStarConst d →
            ∀ (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
              ρ.IsPositive → LinearMap.trace ℂ _ ρ = 1 →
              LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
                electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) →
              stateDopingY d L U h ρ ≤ (kappaConst d + 1) * (h : ℝ) * R ^ (-2 : ℤ) →
              4 ≤ R ∧ ((k + 2 : ℕ) : ℝ) ≤ R ∧ 1 / ξ ≤ R ∧ 4 * ℓ'' ≤ (L : ℝ) / R ∧
              μ ≤ Real.pi ^ 2 / 4 ∧
              (∀ s₀ : ℕ, 1 ≤ s₀ →
                η_scale / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) →
                Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ≤ η_scale →
                (|fermiRho d n₀ s₀ μ - fermiDensity d μ| ≤
                  (1 / (((k + 2 : ℕ) : ℝ) * ℓ'' ^ d.toNat)) * fermiDensity d μ) ∧
                (R ^ d.toNat * ∑' y : Fin d.toNat → ℤ,
                  (if (ℓ' * R / 4) ^ 2 ≤ ∑ j : Fin d.toNat, ((y j : ℤ) : ℝ) ^ 2 then
                    ‖∫ p : TorMom d.toNat, (UnitAddTorus.mFourier y p : ℂ) *
                      ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)‖ ^ 2
                  else 0) ≤ 1 / ((k + 1 : ℕ) : ℝ)) ∧
                (∀ (Ω : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
                  (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
                  (∀ x ∈ Ω, ∑ a : Fin 2, ‖χ x a‖ ^ 2 = 1) →
                  IsAdmissibleGamma Ω χ Γ →
                  let X := excessX d n₀ s₀ μ Ω χ Γ
                  let B := C_D2 * (μ ^ (d.toReal / 2) * (Ω.card : ℝ)) ^ (1 / 2 : ℝ) *
                      (μ⁻¹ * X) ^ (1 / 2 : ℝ) + C_D2 * (μ⁻¹ * X)
                  c₁_D2 * μ ^ (1 + d.toReal / 2) * boundaryB d μ Ω χ +
                    c₁_D2 * turnW d n₀ s₀ Ω χ Γ ≤ X ∧
                  hsDistSq d n₀ s₀ μ Ω χ Γ ≤ B ∧
                  0 ≤ fermiRho d n₀ s₀ μ * (Ω.card : ℝ) - momTrace (fermiInd d n₀ s₀ μ) Ω Γ ∧
                  fermiRho d n₀ s₀ μ * (Ω.card : ℝ) - momTrace (fermiInd d n₀ s₀ μ) Ω Γ ≤ 3 * B ∧
                  momTrace (fun p => 1 - fermiInd d n₀ s₀ μ p) Ω Γ ≤ 3 * B ∧
                  impurityTrace Γ ≤ 3 * B ∧
                  (∀ y : Fin d.toNat → ℤ,
                    ∑' x : Fin d.toNat → ℤ, ∑ a : Fin 3,
                      (magField Ω χ (x + y) a - magField Ω χ x a) ^ 2 ≤
                      4 * (1 + μ * ∑ j : Fin d.toNat, ((y j : ℤ) : ℝ) ^ 2) *
                        boundaryB d μ Ω χ) ∧
                  (∀ B_set : Finset (Fin d.toNat → ℤ), B_set ⊆ Ω → VanishesOn B_set Γ →
                    fermiRho d n₀ s₀ μ * (B_set.card : ℝ) ≤
                      hsDistSq d n₀ s₀ μ Ω χ Γ +
                        C_D3 * fermiRho d n₀ s₀ μ *
                          ((Ω.card : ℝ) * boundaryB d μ Ω χ) ^ (1 / 2 : ℝ)))) ∧
              ∃ (s₀ M : ℕ) (w : Fin M → ℝ)
                (ρs : Fin M → Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
                (Ωs : Fin M → Finset (Site d.toNat L))
                (nW : Fin M → ℕ)
                (center : ∀ s, Fin (nW s) → Site d.toNat L)
                (side : ∀ s, Fin (nW s) → ℝ)
                (η : ∀ s, Fin (nW s) → Site d.toNat L → ℝ)
                (mL : Fin M → ℕ)
                (pw : ∀ s, Fin (mL s) → ℝ)
                (χ_tor : ∀ s, Fin (mL s) → Site d.toNat L → Fin 2 → ℂ)
                (Γ : ∀ s, Fin (mL s) → ∀ (i : Fin (nW s)),
                  let Qi := windowBox d L R (side s i / R) (center s i)
                  let Ωzi := liftTorusBox d L (center s i) (Ωs s ∩ Qi)
                  Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ)
                (B_flip : ∀ s, Fin (mL s) → Finset (Site d.toNat L))
                (ρ_hole : ∀ s, Fin (mL s) → Module.End ℂ (Fock (Site d.toNat L)))
                (nCell : Fin M → ℕ)
                (cellOf : ∀ s, Site d.toNat L → Fin (nCell s))
                (cellDir : ∀ s, Fin (mL s) → Fin (nCell s) → Fin 3 → ℝ),
                let Qi := fun s i => windowBox d L R (side s i / R) (center s i)
                let Ωzi := fun s i => liftTorusBox d L (center s i) (Ωs s ∩ Qi s i)
                let χ := fun s ω i (z : Fin d.toNat → ℤ) =>
                  χ_tor s ω (fun j => center s i j + (z j : ZMod L))
                1 ≤ s₀ ∧
                η_scale / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ∧
                Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ≤ η_scale ∧
                (∀ s, 0 ≤ w s) ∧ (∑ s, w s = 1) ∧
                (∀ s, (ρs s).IsPositive ∧ LinearMap.trace ℂ _ (ρs s) = 1 ∧
                  LinearMap.range (ρs s) ≤ projectedSpace (Site d.toNat L) ⊓
                    electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) ∧
                (∀ X : Finset (Site d.toNat L),
                  holeSetProb ρ X = ∑ s, w s * holeSetProb (ρs s) X) ∧
                (∀ x y : Site d.toNat L,
                  |stateExpect (spinDotOp x y) ρ - ∑ s, w s * stateExpect (spinDotOp x y) (ρs s)| ≤ ξ) ∧
                (∀ (X : Finset (Site d.toNat L)) (x y : Site d.toNat L),
                  |stateExpect (holeSetProj X * spinDotOp x y * holeSetProj X) ρ -
                    ∑ s, w s * stateExpect (holeSetProj X * spinDotOp x y * holeSetProj X) (ρs s)| ≤
                    ξ * holeSetProb ρ X) ∧
                (∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) ≤ ξ * (h : ℝ)) ∧
                (∑ s, w s * ∑ ω, pw s ω * ∑ i,
                    excessX d n₀ s₀ μ (Ωzi s i) (χ s ω i) (Γ s ω i) ≤
                  stateDopingY d L U h ρ - kappaConst d * (h : ℝ) * R ^ (-2 : ℤ) +
                    ξ * (torusSites d L : ℝ) * exchangeJ U) ∧
                (∀ s,
                  (∀ i, 0 < side s i ∧ side s i < (L : ℝ) / 2) ∧
                  (∀ i x, 0 ≤ η s i x ∧ η s i x ≤ 1) ∧
                  (∀ x, ∑ i, (η s i x) ^ 2 = 1) ∧
                  (∀ i x, η s i x ≠ 0 → x ∈ Qi s i) ∧
                  (∑ i, ((Qi s i).card : ℝ)) / (torusSites d L : ℝ) ≤ 1 + ξ ∧
                  ((Finset.univ.filter fun x : Site d.toNat L =>
                      ¬∃ i, ∀ y ∈ windowBox d L R ℓ'' x, η s i y = 1).card : ℝ) /
                    (torusSites d L : ℝ) ≤ ξ ∧
                  (∀ ω, 0 ≤ pw s ω) ∧ (∑ ω, pw s ω = 1) ∧
                  (∀ ω x, ∑ a : Fin 2, ‖χ_tor s ω x a‖ ^ 2 = 1) ∧
                  (∀ ω i, IsAdmissibleGamma (Ωzi s i) (χ s ω i) (Γ s ω i)) ∧
                  (∀ ω i, VanishesOn (liftTorusBox d L (center s i) (B_flip s ω ∩ Ωs s ∩ Qi s i))
                    (Γ s ω i)) ∧
                  (∀ ω, (ρ_hole s ω).IsPositive ∧
                    LinearMap.trace ℂ _ (ρ_hole s ω) = 1 ∧
                    LinearMap.range (ρ_hole s ω) ≤ electronSector (Site d.toNat L) h) ∧
                  (∀ X : Finset (Site d.toNat L),
                    holeSetProb (ρs s) X = ∑ ω, pw s ω * basisProb (ρ_hole s ω) X) ∧
                  (∀ ω (i : Fin (nW s)) (p q : ↥(Ωzi s i) × Fin 2),
                    let xp : Site d.toNat L := fun j => center s i j + (p.1.1 j : ZMod L)
                    let xq : Site d.toNat L := fun j => center s i j + (q.1.1 j : ZMod L)
                    Γ s ω i p q =
                      (η s i xp : ℂ) * χ_tor s ω xp p.2 *
                        LinearMap.trace ℂ (Fock (Site d.toNat L))
                          (create xq * annihilate xp * ρ_hole s ω) *
                        (η s i xq : ℂ) * conj (χ_tor s ω xq q.2)) ∧
                  (∀ ω c, ∑ a : Fin 3, (cellDir s ω c a) ^ 2 = 1) ∧
                  (∀ ω x, cellDir s ω (cellOf s x) = HubbardFerro.blochVec (χ_tor s ω x)) ∧
                  (∀ c (x y : Site d.toNat L), cellOf s x = c → cellOf s y = c →
                    (torusMaxDist x y : ℝ) ≤ ξ * R) ∧
                  (∀ ω (X : Finset (Site d.toNat L)), basisProb (ρ_hole s ω) X ≠ 0 →
                    ∀ c : Fin (nCell s),
                      2 * ((Finset.univ.filter fun x => cellOf s x = c ∧ x ∈ B_flip s ω).card) ≤
                        (Finset.univ.filter fun x => cellOf s x = c ∧ x ∉ X).card) ∧
                  (∀ (X : Finset (Site d.toNat L)) (I_W : Finset (Fin (nCell s))),
                    let Dc := fun c => Finset.univ.filter fun x : Site d.toNat L => cellOf s x = c
                    let W_inner := I_W.biUnion Dc
                    (∑ ω, pw s ω * basisProb (ρ_hole s ω) X *
                      (∑ a : Fin 3,
                        (∑ c ∈ I_W,
                          ((((Dc c \ X).card : ℝ) / 2 -
                            ((Dc c ∩ B_flip s ω).card : ℝ) + 1) *
                            cellDir s ω c a)) ^ 2)) -
                      (∑ c ∈ I_W, (((Dc c \ X).card : ℝ) / 2 + 1) ^ 2) * holeSetProb (ρs s) X ≤
                    stateExpect (holeSetProj X * boxSpinSq W_inner * holeSetProj X) (ρs s))) := by
  obtain ⟨c₁_D2, C_D2, hc₁_pos, hCD2_pos, hD2⟩ := hook_D2_single_triple d
  obtain ⟨C_D3, hCD3_pos, hD3⟩ := hook_D3_unnormalized_lem22 d
  have hκ_pos : 0 < kappaConst d := kappaConst_pos d
  have hρ_lt1 : rhoStarConst d < 1 := rhoStar_lt_one d
  -- For any valid `(ε, c)`, construct `R₀(ε, c) > 0` and `(n₀, η_scale)` via choice
  have hex_pair : ∀ (ε c : ℝ),
      ∃ (R_val : ℝ) (n₀ : ℕ) (η_scale : ℝ),
        0 < R_val ∧
        (0 < ε ∧ ε < 1 ∧ 0 < c ∧ c ≤ rhoStarConst d / 2 →
          let ξ := (1 - ε) * ε * c
          let k := prop72_k_of_eps d ℓ ε
          let ℓ' := prop72_lprime_seq d ℓ k
          let ℓ'' := 2 * ℓ' + 4
          1 ≤ n₀ ∧ 0 < η_scale ∧
          ∀ (L : ℕ) [NeZero L], IsEvenTorusSize L →
          ∀ (U : ℝ), 0 < U →
            let R := polaronR d U
            let μ := kappaConst d * R ^ (-2 : ℤ)
            R_val ≤ R → R_val * R ≤ (L : ℝ) →
            ∀ (h : ℕ), 1 ≤ h → h ≤ torusSites d L →
              (h : ℝ) * R ^ d.toReal / (torusSites d L : ℝ) ≤ rhoStarConst d →
            ∀ (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
              ρ.IsPositive → LinearMap.trace ℂ _ ρ = 1 →
              LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
                electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) →
              stateDopingY d L U h ρ ≤ (kappaConst d + 1) * (h : ℝ) * R ^ (-2 : ℤ) →
              4 ≤ R ∧ ((k + 2 : ℕ) : ℝ) ≤ R ∧ 1 / ξ ≤ R ∧ 4 * ℓ'' ≤ (L : ℝ) / R ∧
              μ ≤ Real.pi ^ 2 / 4 ∧
              (∀ s₀ : ℕ, 1 ≤ s₀ →
                η_scale / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) →
                Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ≤ η_scale →
                (|fermiRho d n₀ s₀ μ - fermiDensity d μ| ≤
                  (1 / (((k + 2 : ℕ) : ℝ) * ℓ'' ^ d.toNat)) * fermiDensity d μ) ∧
                (R ^ d.toNat * ∑' y : Fin d.toNat → ℤ,
                  (if (ℓ' * R / 4) ^ 2 ≤ ∑ j : Fin d.toNat, ((y j : ℤ) : ℝ) ^ 2 then
                    ‖∫ p : TorMom d.toNat, (UnitAddTorus.mFourier y p : ℂ) *
                      ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)‖ ^ 2
                  else 0) ≤ 1 / ((k + 1 : ℕ) : ℝ)) ∧
                (∀ (Ω : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
                  (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
                  (∀ x ∈ Ω, ∑ a : Fin 2, ‖χ x a‖ ^ 2 = 1) →
                  IsAdmissibleGamma Ω χ Γ →
                  let X := excessX d n₀ s₀ μ Ω χ Γ
                  let B := C_D2 * (μ ^ (d.toReal / 2) * (Ω.card : ℝ)) ^ (1 / 2 : ℝ) *
                      (μ⁻¹ * X) ^ (1 / 2 : ℝ) + C_D2 * (μ⁻¹ * X)
                  c₁_D2 * μ ^ (1 + d.toReal / 2) * boundaryB d μ Ω χ +
                    c₁_D2 * turnW d n₀ s₀ Ω χ Γ ≤ X ∧
                  hsDistSq d n₀ s₀ μ Ω χ Γ ≤ B ∧
                  0 ≤ fermiRho d n₀ s₀ μ * (Ω.card : ℝ) - momTrace (fermiInd d n₀ s₀ μ) Ω Γ ∧
                  fermiRho d n₀ s₀ μ * (Ω.card : ℝ) - momTrace (fermiInd d n₀ s₀ μ) Ω Γ ≤ 3 * B ∧
                  momTrace (fun p => 1 - fermiInd d n₀ s₀ μ p) Ω Γ ≤ 3 * B ∧
                  impurityTrace Γ ≤ 3 * B ∧
                  (∀ y : Fin d.toNat → ℤ,
                    ∑' x : Fin d.toNat → ℤ, ∑ a : Fin 3,
                      (magField Ω χ (x + y) a - magField Ω χ x a) ^ 2 ≤
                      4 * (1 + μ * ∑ j : Fin d.toNat, ((y j : ℤ) : ℝ) ^ 2) *
                        boundaryB d μ Ω χ) ∧
                  (∀ B_set : Finset (Fin d.toNat → ℤ), B_set ⊆ Ω → VanishesOn B_set Γ →
                    fermiRho d n₀ s₀ μ * (B_set.card : ℝ) ≤
                      hsDistSq d n₀ s₀ μ Ω χ Γ +
                        C_D3 * fermiRho d n₀ s₀ μ *
                          ((Ω.card : ℝ) * boundaryB d μ Ω χ) ^ (1 / 2 : ℝ)))) ∧
              ∃ (s₀ M : ℕ) (w : Fin M → ℝ)
                (ρs : Fin M → Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
                (Ωs : Fin M → Finset (Site d.toNat L))
                (nW : Fin M → ℕ)
                (center : ∀ s, Fin (nW s) → Site d.toNat L)
                (side : ∀ s, Fin (nW s) → ℝ)
                (η : ∀ s, Fin (nW s) → Site d.toNat L → ℝ)
                (mL : Fin M → ℕ)
                (pw : ∀ s, Fin (mL s) → ℝ)
                (χ_tor : ∀ s, Fin (mL s) → Site d.toNat L → Fin 2 → ℂ)
                (Γ : ∀ s, Fin (mL s) → ∀ (i : Fin (nW s)),
                  let Qi := windowBox d L R (side s i / R) (center s i)
                  let Ωzi := liftTorusBox d L (center s i) (Ωs s ∩ Qi)
                  Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ)
                (B_flip : ∀ s, Fin (mL s) → Finset (Site d.toNat L))
                (ρ_hole : ∀ s, Fin (mL s) → Module.End ℂ (Fock (Site d.toNat L)))
                (nCell : Fin M → ℕ)
                (cellOf : ∀ s, Site d.toNat L → Fin (nCell s))
                (cellDir : ∀ s, Fin (mL s) → Fin (nCell s) → Fin 3 → ℝ),
                let Qi := fun s i => windowBox d L R (side s i / R) (center s i)
                let Ωzi := fun s i => liftTorusBox d L (center s i) (Ωs s ∩ Qi s i)
                let χ := fun s ω i (z : Fin d.toNat → ℤ) =>
                  χ_tor s ω (fun j => center s i j + (z j : ZMod L))
                1 ≤ s₀ ∧
                η_scale / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ∧
                Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ≤ η_scale ∧
                (∀ s, 0 ≤ w s) ∧ (∑ s, w s = 1) ∧
                (∀ s, (ρs s).IsPositive ∧ LinearMap.trace ℂ _ (ρs s) = 1 ∧
                  LinearMap.range (ρs s) ≤ projectedSpace (Site d.toNat L) ⊓
                    electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) ∧
                (∀ X : Finset (Site d.toNat L),
                  holeSetProb ρ X = ∑ s, w s * holeSetProb (ρs s) X) ∧
                (∀ x y : Site d.toNat L,
                  |stateExpect (spinDotOp x y) ρ - ∑ s, w s * stateExpect (spinDotOp x y) (ρs s)| ≤ ξ) ∧
                (∀ (X : Finset (Site d.toNat L)) (x y : Site d.toNat L),
                  |stateExpect (holeSetProj X * spinDotOp x y * holeSetProj X) ρ -
                    ∑ s, w s * stateExpect (holeSetProj X * spinDotOp x y * holeSetProj X) (ρs s)| ≤
                    ξ * holeSetProb ρ X) ∧
                (∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) ≤ ξ * (h : ℝ)) ∧
                (∑ s, w s * ∑ ω, pw s ω * ∑ i,
                    excessX d n₀ s₀ μ (Ωzi s i) (χ s ω i) (Γ s ω i) ≤
                  stateDopingY d L U h ρ - kappaConst d * (h : ℝ) * R ^ (-2 : ℤ) +
                    ξ * (torusSites d L : ℝ) * exchangeJ U) ∧
                (∀ s,
                  (∀ i, 0 < side s i ∧ side s i < (L : ℝ) / 2) ∧
                  (∀ i x, 0 ≤ η s i x ∧ η s i x ≤ 1) ∧
                  (∀ x, ∑ i, (η s i x) ^ 2 = 1) ∧
                  (∀ i x, η s i x ≠ 0 → x ∈ Qi s i) ∧
                  (∑ i, ((Qi s i).card : ℝ)) / (torusSites d L : ℝ) ≤ 1 + ξ ∧
                  ((Finset.univ.filter fun x : Site d.toNat L =>
                      ¬∃ i, ∀ y ∈ windowBox d L R ℓ'' x, η s i y = 1).card : ℝ) /
                    (torusSites d L : ℝ) ≤ ξ ∧
                  (∀ ω, 0 ≤ pw s ω) ∧ (∑ ω, pw s ω = 1) ∧
                  (∀ ω x, ∑ a : Fin 2, ‖χ_tor s ω x a‖ ^ 2 = 1) ∧
                  (∀ ω i, IsAdmissibleGamma (Ωzi s i) (χ s ω i) (Γ s ω i)) ∧
                  (∀ ω i, VanishesOn (liftTorusBox d L (center s i) (B_flip s ω ∩ Ωs s ∩ Qi s i))
                    (Γ s ω i)) ∧
                  (∀ ω, (ρ_hole s ω).IsPositive ∧
                    LinearMap.trace ℂ _ (ρ_hole s ω) = 1 ∧
                    LinearMap.range (ρ_hole s ω) ≤ electronSector (Site d.toNat L) h) ∧
                  (∀ X : Finset (Site d.toNat L),
                    holeSetProb (ρs s) X = ∑ ω, pw s ω * basisProb (ρ_hole s ω) X) ∧
                  (∀ ω (i : Fin (nW s)) (p q : ↥(Ωzi s i) × Fin 2),
                    let xp : Site d.toNat L := fun j => center s i j + (p.1.1 j : ZMod L)
                    let xq : Site d.toNat L := fun j => center s i j + (q.1.1 j : ZMod L)
                    Γ s ω i p q =
                      (η s i xp : ℂ) * χ_tor s ω xp p.2 *
                        LinearMap.trace ℂ (Fock (Site d.toNat L))
                          (create xq * annihilate xp * ρ_hole s ω) *
                        (η s i xq : ℂ) * conj (χ_tor s ω xq q.2)) ∧
                  (∀ ω c, ∑ a : Fin 3, (cellDir s ω c a) ^ 2 = 1) ∧
                  (∀ ω x, cellDir s ω (cellOf s x) = HubbardFerro.blochVec (χ_tor s ω x)) ∧
                  (∀ c (x y : Site d.toNat L), cellOf s x = c → cellOf s y = c →
                    (torusMaxDist x y : ℝ) ≤ ξ * R) ∧
                  (∀ ω (X : Finset (Site d.toNat L)), basisProb (ρ_hole s ω) X ≠ 0 →
                    ∀ c : Fin (nCell s),
                      2 * ((Finset.univ.filter fun x => cellOf s x = c ∧ x ∈ B_flip s ω).card) ≤
                        (Finset.univ.filter fun x => cellOf s x = c ∧ x ∉ X).card) ∧
                  (∀ (X : Finset (Site d.toNat L)) (I_W : Finset (Fin (nCell s))),
                    let Dc := fun c => Finset.univ.filter fun x : Site d.toNat L => cellOf s x = c
                    let W_inner := I_W.biUnion Dc
                    (∑ ω, pw s ω * basisProb (ρ_hole s ω) X *
                      (∑ a : Fin 3,
                        (∑ c ∈ I_W,
                          ((((Dc c \ X).card : ℝ) / 2 -
                            ((Dc c ∩ B_flip s ω).card : ℝ) + 1) *
                            cellDir s ω c a)) ^ 2)) -
                      (∑ c ∈ I_W, (((Dc c \ X).card : ℝ) / 2 + 1) ^ 2) * holeSetProb (ρs s) X ≤
                    stateExpect (holeSetProj X * boxSpinSq W_inner * holeSetProj X) (ρs s)))) := by
    intro ε c
    by_cases hvalid : 0 < ε ∧ ε < 1 ∧ 0 < c ∧ c ≤ rhoStarConst d / 2
    · rcases hvalid with ⟨hε0, hε1, hc0, hc_up⟩
      let ξ : ℝ := (1 - ε) * ε * c
      have hξ0 : 0 < ξ := mul_pos (mul_pos (by linarith) hε0) hc0
      have hξ1 : ξ < 1 := by
        have h1 : (1 - ε) * ε ≤ 1 := by nlinarith
        have h2 : c < 1 := by linarith
        dsimp [ξ]; nlinarith
      let k : ℕ := prop72_k_of_eps d ℓ ε
      let ℓ' : ℝ := prop72_lprime_seq d ℓ k
      let ℓ'' : ℝ := 2 * ℓ' + 4
      have hℓ'_pos : 0 < ℓ' := by have := prop72_lprime_seq_ge_base d ℓ k; linarith
      have hℓ''_pos : 0 < ℓ'' := by dsimp [ℓ'']; linarith
      let ε_rho : ℝ := 1 / (((k + 2 : ℕ) : ℝ) * ℓ'' ^ d.toNat)
      have hε_rho : 0 < ε_rho := by dsimp [ε_rho]; positivity
      have htail_spec := (Classical.choose_spec
        (hook_D5_fermi_kernel_tail_small d (kappaConst d) (1 / ((k + 1 : ℕ) : ℝ))
          hκ_pos (by positivity))).2 ℓ' (prop72_lprime_seq_ge_tail d ℓ k)
      -- Assemble `η_bound` across D2, D3, `fermi_rho_and_negE_asymp`, and `hook_D5_fermi_kernel_tail_small`
      have hη_ex : ∀ n₀ : ℕ, ∃ η_b : ℝ, 0 < η_b ∧
          (1 ≤ n₀ →
            (∀ η : ℝ, 0 < η → η ≤ η_b →
              ∃ μ_b R_tail : ℝ, 0 < μ_b ∧ 0 < R_tail ∧
                μ_b ≤ Real.pi ^ 2 / 4 ∧
                (∀ (μ : ℝ) (s₀ : ℕ), 0 < μ → μ ≤ μ_b → 1 ≤ s₀ →
                  η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) →
                  Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ≤ η →
                  |fermiRho d n₀ s₀ μ - fermiDensity d μ| ≤ ε_rho * fermiDensity d μ ∧
                  (∀ (Ω : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
                    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
                    (∀ x ∈ Ω, ∑ a : Fin 2, ‖χ x a‖ ^ 2 = 1) →
                    IsAdmissibleGamma Ω χ Γ →
                    let X := excessX d n₀ s₀ μ Ω χ Γ
                    let B := C_D2 * (μ ^ (d.toReal / 2) * (Ω.card : ℝ)) ^ (1 / 2 : ℝ) *
                        (μ⁻¹ * X) ^ (1 / 2 : ℝ) + C_D2 * (μ⁻¹ * X)
                    c₁_D2 * μ ^ (1 + d.toReal / 2) * boundaryB d μ Ω χ +
                      c₁_D2 * turnW d n₀ s₀ Ω χ Γ ≤ X ∧
                    hsDistSq d n₀ s₀ μ Ω χ Γ ≤ B ∧
                    0 ≤ fermiRho d n₀ s₀ μ * (Ω.card : ℝ) - momTrace (fermiInd d n₀ s₀ μ) Ω Γ ∧
                    fermiRho d n₀ s₀ μ * (Ω.card : ℝ) - momTrace (fermiInd d n₀ s₀ μ) Ω Γ ≤ 3 * B ∧
                    momTrace (fun p => 1 - fermiInd d n₀ s₀ μ p) Ω Γ ≤ 3 * B ∧
                    impurityTrace Γ ≤ 3 * B ∧
                    (∀ y : Fin d.toNat → ℤ,
                      ∑' x : Fin d.toNat → ℤ, ∑ a : Fin 3,
                        (magField Ω χ (x + y) a - magField Ω χ x a) ^ 2 ≤
                        4 * (1 + μ * ∑ j : Fin d.toNat, ((y j : ℤ) : ℝ) ^ 2) *
                          boundaryB d μ Ω χ) ∧
                    (∀ B_set : Finset (Fin d.toNat → ℤ), B_set ⊆ Ω → VanishesOn B_set Γ →
                      fermiRho d n₀ s₀ μ * (B_set.card : ℝ) ≤
                        hsDistSq d n₀ s₀ μ Ω χ Γ +
                          C_D3 * fermiRho d n₀ s₀ μ *
                            ((Ω.card : ℝ) * boundaryB d μ Ω χ) ^ (1 / 2 : ℝ)))) ∧
                (∀ (R : ℝ) (s₀ : ℕ), R_tail ≤ R → 1 ≤ s₀ →
                  let μ := kappaConst d * R ^ (-2 : ℤ)
                  η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) →
                  Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ≤ η →
                  R ^ d.toNat * ∑' y : Fin d.toNat → ℤ,
                    (if (ℓ' * R / 4) ^ 2 ≤ ∑ j : Fin d.toNat, ((y j : ℤ) : ℝ) ^ 2 then
                      ‖∫ p : TorMom d.toNat, (UnitAddTorus.mFourier y p : ℂ) *
                        ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)‖ ^ 2
                    else 0) ≤ 1 / ((k + 1 : ℕ) : ℝ)))) := by
        intro n₀
        by_cases hn₀ : 1 ≤ n₀
        · obtain ⟨η₂, hη₂_pos, hη₂⟩ := hD2 n₀ hn₀
          obtain ⟨η₃, hη₃_pos, hη₃⟩ := hD3 n₀ hn₀
          obtain ⟨η_a, hηa_pos, hηa⟩ :=
            HubbardFerro.Excess.fermi_rho_and_negE_asymp d n₀ hn₀ hε_rho
          obtain ⟨η_t, hηt_pos, hηt⟩ := htail_spec n₀ hn₀
          let η_b : ℝ := min (min η₂ η₃) (min η_a η_t)
          have hηb_pos : 0 < η_b :=
            lt_min (lt_min hη₂_pos hη₃_pos) (lt_min hηa_pos hηt_pos)
          refine ⟨η_b, hηb_pos, fun _ η hη0 hηle => ?_⟩
          obtain ⟨μ₂, hμ₂_pos, hμ₂⟩ := hη₂ η hη0 (hηle.trans ((min_le_left _ _).trans (min_le_left _ _)))
          obtain ⟨μ₃, hμ₃_pos, hμ₃⟩ := hη₃ η hη0 (hηle.trans ((min_le_left _ _).trans (min_le_right _ _)))
          obtain ⟨μ_a, hμa_pos, hμa⟩ := hηa η hη0 (hηle.trans ((min_le_right _ _).trans (min_le_left _ _)))
          obtain ⟨R_t, hRt_pos, hRt⟩ := hηt η hη0 (hηle.trans ((min_le_right _ _).trans (min_le_right _ _)))
          let μ_b : ℝ := min (Real.pi ^ 2 / 4) (min (min μ₂ μ₃) μ_a)
          have hμb_pos : 0 < μ_b :=
            lt_min (by positivity) (lt_min (lt_min hμ₂_pos hμ₃_pos) hμa_pos)
          refine ⟨μ_b, R_t, hμb_pos, hRt_pos, min_le_left _ _, ?_, hRt⟩
          intro μ s₀ hμ0 hμle hs₀ hsc1 hsc2
          have hres_a := (hμa μ s₀ hμ0
            (hμle.trans ((min_le_right _ _).trans (min_le_right _ _))) hs₀ hsc1 hsc2).1
          refine ⟨hres_a, fun Ω χ Γ hχ hΓ => ?_⟩
          have hd2 := hμ₂ μ s₀ hμ0
            (hμle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
            hs₀ hsc1 hsc2 Ω χ Γ hχ hΓ
          have hd3 := hμ₃ μ s₀ hμ0
            (hμle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
            hs₀ hsc1 hsc2 Ω χ Γ hχ hΓ
          exact ⟨hd2.1, hd2.2.2.1, hd2.2.2.2.1, hd2.2.2.2.2.1, hd2.2.2.2.2.2.1,
            hd2.2.2.2.2.2.2, hd3.1, hd3.2⟩
        · exact ⟨1, one_pos, fun h => absurd h hn₀⟩
      choose η_bound hη_bound_pos hη_bound_spec using hη_ex
      have hμ_ex : ∀ (n₀ : ℕ) (r : ℝ),
          ∃ μ_b R_t : ℝ, 0 < μ_b ∧ 0 < R_t ∧
            (1 ≤ n₀ → 0 < r → r ≤ η_bound n₀ →
              μ_b ≤ Real.pi ^ 2 / 4 ∧
              (∀ (μ : ℝ) (s₀ : ℕ), 0 < μ → μ ≤ μ_b → 1 ≤ s₀ →
                r / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) →
                Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ≤ r →
                |fermiRho d n₀ s₀ μ - fermiDensity d μ| ≤ ε_rho * fermiDensity d μ ∧
                (∀ (Ω : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
                  (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
                  (∀ x ∈ Ω, ∑ a : Fin 2, ‖χ x a‖ ^ 2 = 1) →
                  IsAdmissibleGamma Ω χ Γ →
                  let X := excessX d n₀ s₀ μ Ω χ Γ
                  let B := C_D2 * (μ ^ (d.toReal / 2) * (Ω.card : ℝ)) ^ (1 / 2 : ℝ) *
                      (μ⁻¹ * X) ^ (1 / 2 : ℝ) + C_D2 * (μ⁻¹ * X)
                  c₁_D2 * μ ^ (1 + d.toReal / 2) * boundaryB d μ Ω χ +
                    c₁_D2 * turnW d n₀ s₀ Ω χ Γ ≤ X ∧
                  hsDistSq d n₀ s₀ μ Ω χ Γ ≤ B ∧
                  0 ≤ fermiRho d n₀ s₀ μ * (Ω.card : ℝ) - momTrace (fermiInd d n₀ s₀ μ) Ω Γ ∧
                  fermiRho d n₀ s₀ μ * (Ω.card : ℝ) - momTrace (fermiInd d n₀ s₀ μ) Ω Γ ≤ 3 * B ∧
                  momTrace (fun p => 1 - fermiInd d n₀ s₀ μ p) Ω Γ ≤ 3 * B ∧
                  impurityTrace Γ ≤ 3 * B ∧
                  (∀ y : Fin d.toNat → ℤ,
                    ∑' x : Fin d.toNat → ℤ, ∑ a : Fin 3,
                      (magField Ω χ (x + y) a - magField Ω χ x a) ^ 2 ≤
                      4 * (1 + μ * ∑ j : Fin d.toNat, ((y j : ℤ) : ℝ) ^ 2) *
                        boundaryB d μ Ω χ) ∧
                  (∀ B_set : Finset (Fin d.toNat → ℤ), B_set ⊆ Ω → VanishesOn B_set Γ →
                    fermiRho d n₀ s₀ μ * (B_set.card : ℝ) ≤
                      hsDistSq d n₀ s₀ μ Ω χ Γ +
                        C_D3 * fermiRho d n₀ s₀ μ *
                          ((Ω.card : ℝ) * boundaryB d μ Ω χ) ^ (1 / 2 : ℝ)))) ∧
              (∀ (R : ℝ) (s₀ : ℕ), R_t ≤ R → 1 ≤ s₀ →
                let μ := kappaConst d * R ^ (-2 : ℤ)
                r / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) →
                Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ≤ r →
                R ^ d.toNat * ∑' y : Fin d.toNat → ℤ,
                  (if (ℓ' * R / 4) ^ 2 ≤ ∑ j : Fin d.toNat, ((y j : ℤ) : ℝ) ^ 2 then
                    ‖∫ p : TorMom d.toNat, (UnitAddTorus.mFourier y p : ℂ) *
                      ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)‖ ^ 2
                  else 0) ≤ 1 / ((k + 1 : ℕ) : ℝ))) := by
        intro n₀ r
        by_cases hcond : 1 ≤ n₀ ∧ 0 < r ∧ r ≤ η_bound n₀
        · obtain ⟨μ_b, R_t, h1, h2, h3, h4, h5⟩ :=
            hη_bound_spec n₀ hcond.1 r hcond.2.1 hcond.2.2
          exact ⟨μ_b, R_t, h1, h2, fun _ _ _ => ⟨h3, h4, h5⟩⟩
        · exact ⟨1, 1, one_pos, one_pos, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hcond⟩
      choose μ_bound R_tail_fn hμ_bound_pos hR_tail_pos hμ_bound_spec using hμ_ex
      obtain ⟨R_ξ, n₀, η_scale, hRξ_pos, hn₀, hη_pos, hη_le, hlem71_apply⟩ :=
        lem_7_1.lemma_7_1 ξ ℓ'' hξ0 hξ1 hℓ''_pos η_bound (fun j _ => hη_bound_pos j)
          μ_bound (fun j r _ _ => hμ_bound_pos j r)
      let R_val : ℝ :=
        max 4 (max R_ξ (max ((k + 2 : ℕ) : ℝ)
          (max (1 / ξ) (max (4 * ℓ'') (R_tail_fn n₀ η_scale)))))
      have hR_val_pos : 0 < R_val := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (le_max_left _ _)
      refine ⟨R_val, n₀, η_scale, hR_val_pos, fun _ => ⟨hn₀, hη_pos, ?_⟩⟩
      intro L _ hLeven U hU R μ hR_ge hLR_ge h hh1 hhN hdens ρ hpos htr hsupp hen
      have hR4 : 4 ≤ R := (le_max_left _ _).trans hR_ge
      have hR_pos : 0 < R := by linarith
      have hR_Rξ : R_ξ ≤ R :=
        (((le_max_left _ _).trans (le_max_right _ _)) : R_ξ ≤ R_val).trans hR_ge
      have hR_k : ((k + 2 : ℕ) : ℝ) ≤ R :=
        (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) :
          ((k + 2 : ℕ) : ℝ) ≤ R_val).trans hR_ge
      have hR_ξinv : 1 / ξ ≤ R :=
        (((le_max_left _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) :
          1 / ξ ≤ R_val).trans hR_ge
      have hR_4ℓ : 4 * ℓ'' ≤ R_val :=
        (le_max_left _ _).trans
          ((le_max_right _ _).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      have hR_tail : R_tail_fn n₀ η_scale ≤ R :=
        (((le_max_right _ _).trans
          ((le_max_right _ _).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))) :
          R_tail_fn n₀ η_scale ≤ R_val).trans hR_ge
      have hLR_Rξ : R_ξ * R ≤ (L : ℝ) :=
        (mul_le_mul_of_nonneg_right
          (((le_max_left _ _).trans (le_max_right _ _)) : R_ξ ≤ R_val) hR_pos.le).trans hLR_ge
      have hLR_4ℓ : 4 * ℓ'' ≤ (L : ℝ) / R := by
        rw [le_div_iff₀ hR_pos]
        exact (mul_le_mul_of_nonneg_right hR_4ℓ hR_pos.le).trans hLR_ge
      obtain ⟨hμ_le, hex_71⟩ := hlem71_apply L hLeven U hU hR_Rξ hLR_Rξ h hh1 hhN hdens ρ hpos htr hsupp hen
      obtain ⟨hμ_pi, hhooks_μ, hhook_tail⟩ := hμ_bound_spec n₀ η_scale hn₀ hη_pos hη_le
      have hμ_pos : 0 < μ := by
        dsimp only [μ, R]
        rw [polaronR_inv_sq d hU]; positivity
      refine ⟨hR4, hR_k, hR_ξinv, hLR_4ℓ, hμ_le.trans hμ_pi, ?_, hex_71⟩
      intro s₀ hs₀ hsc1 hsc2
      obtain ⟨hasymp, hsingle⟩ := hhooks_μ μ s₀
        hμ_pos hμ_le hs₀ hsc1 hsc2
      have htail := hhook_tail R s₀ hR_tail hs₀ hsc1 hsc2
      exact ⟨hasymp, htail, hsingle⟩
    · exact ⟨1, 1, 1, one_pos, fun hv => absurd hv hvalid⟩
  choose R₀ n₀_fn η_fn hR₀_pos hR₀_spec using hex_pair
  refine ⟨c₁_D2, C_D2, C_D3, R₀, hc₁_pos, hCD2_pos, hCD3_pos, hR₀_pos, ?_⟩
  intro ε c hε0 hε1 hc0 hcup
  obtain ⟨hn₀, hη, hmain⟩ := hR₀_spec ε c ⟨hε0, hε1, hc0, hcup⟩
  exact ⟨n₀_fn ε c, η_fn ε c, hn₀, hη, hmain⟩

/-! ## Step 3 Part A: Continuum Ball Kernel, Finite-Rank Cover, and Window 1-RDM Bounds -/

lemma matTraceNorm_eq_sum_abs_eig {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    matTraceNorm H = ∑ i : n, |hH.eigenvalues i| := by
  unfold matTraceNorm
  have hsqH : (Hᴴ * H).IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self H).isHermitian
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hHU : H = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hHH : Hᴴ * H = U * Matrix.diagonal (fun i => ((hH.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    rw [hH.eq]
    conv_lhs => rw [hHU]
    calc (U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ) *
            (U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ)
        = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (Uᴴ * U) *
            Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
            Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) * Uᴴ := by
          rw [hU, mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((hH.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; ext i; simp [sq]
  have hchar : (Hᴴ * H).charpoly =
      ∏ i : n, (Polynomial.X - Polynomial.C ((hH.eigenvalues i ^ 2 : ℝ) : ℂ)) := by
    rw [hHH, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, one_mul, Matrix.charpoly_diagonal]
  have hroots1 : (Hᴴ * H).charpoly.roots =
      Finset.univ.val.map (fun i => (hsqH.eigenvalues i : ℂ)) :=
    hsqH.roots_charpoly_eq_eigenvalues
  have hroots2 : (Hᴴ * H).charpoly.roots =
      Finset.univ.val.map (fun i => ((hH.eigenvalues i ^ 2 : ℝ) : ℂ)) := by
    rw [hchar, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ =>
      Polynomial.X_sub_C_ne_zero _)]
    simp_rw [Polynomial.roots_X_sub_C]
    exact Multiset.bind_singleton _ _
  have hsum := congrArg (fun s : Multiset ℂ => (s.map fun z => Real.sqrt z.re).sum)
    (hroots1.symm.trans hroots2)
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re, Real.sqrt_sq_eq_abs] at hsum
  exact hsum

lemma matTraceNorm_neg {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    matTraceNorm (-A) = matTraceNorm A := by
  unfold matTraceNorm
  have h : (-A)ᴴ * (-A) = Aᴴ * A := by simp
  congr 1; funext i; congr 1
  have h1 : (Matrix.posSemidef_conjTranspose_mul_self (-A)).isHermitian.eigenvalues =
      (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues := by
    congr 1
  exact congrFun h1 i

lemma matTraceNorm_conjTranspose_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    matTraceNorm Aᴴ = matTraceNorm A := by
  rw [hA.eq]

lemma exists_herm_sign_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ∃ U : Matrix n n ℂ, Uᴴ = U ∧ U * U = 1 ∧ (U * H).trace.re = matTraceNorm H := by
  set V : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hV_l : Vᴴ * V = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hV_r : V * Vᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  let sgn : n → ℝ := fun i => if 0 ≤ hH.eigenvalues i then 1 else -1
  let D : Matrix n n ℂ := Matrix.diagonal fun i => (sgn i : ℂ)
  have hDh : Dᴴ = D := by
    ext i j; by_cases h : i = j <;> simp [D, Matrix.conjTranspose_apply, h, eq_comm]
  have hD2 : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, sgn]
      split_ifs <;> norm_num
    · simp [h]
  let U : Matrix n n ℂ := V * D * Vᴴ
  have hUh : Uᴴ = U := by
    dsimp [U]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hDh, Matrix.mul_assoc]
  have hU2 : U * U = 1 := by
    calc (V * D * Vᴴ) * (V * D * Vᴴ)
        = V * D * (Vᴴ * V) * D * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (D * D) * Vᴴ := by rw [hV_l, mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD2, mul_one, hV_r]
  have hHV : H = V * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Vᴴ := by
    simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have htr : (U * H).trace.re = matTraceNorm H := by
    rw [matTraceNorm_eq_sum_abs_eig hH]
    have hUH : U * H = V * (D * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) * Vᴴ := by
      conv_lhs => rw [hHV]
      calc (V * D * Vᴴ) * (V * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Vᴴ)
          = V * D * (Vᴴ * V) * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Vᴴ := by
            simp only [Matrix.mul_assoc]
        _ = V * (D * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) * Vᴴ := by
            rw [hV_l, mul_one]; simp only [Matrix.mul_assoc]
    rw [hUH, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV_l, one_mul,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul,
      Complex.ofReal_re, sgn]
    split_ifs with hnn
    · rw [one_mul, abs_of_nonneg hnn]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hnn)]
  exact ⟨U, hUh, hU2, htr⟩

lemma abs_re_trace_proj_mul_le_matTraceNorm {n : Type*} [Fintype n] [DecidableEq n]
    {Q H : Matrix n n ℂ} (hQh : Qᴴ = Q) (hQp : Q * Q = Q) (hH : H.IsHermitian) :
    |(Q * H).trace.re| ≤ matTraceNorm H := by
  rw [matTraceNorm_eq_sum_abs_eig hH]
  set V : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hV_l : Vᴴ * V = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hHV : H = V * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Vᴴ := by
    simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have htr : (Q * H).trace.re = ∑ i : n, hH.eigenvalues i * ((Vᴴ * Q * V) i i).re := by
    conv_lhs => rw [hHV]
    have h1 : (Q * (V * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Vᴴ)).trace =
        ((Vᴴ * Q * V) * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)).trace := by
      calc (Q * (V * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Vᴴ)).trace
          = ((Q * (V * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues))) * Vᴴ).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Vᴴ * (Q * (V * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)))).trace :=
              Matrix.trace_mul_comm _ _
        _ = ((Vᴴ * Q * V) * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)).trace := by
              simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_diagonal, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    ring
  rw [htr]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  let v : n → ℂ := fun k => V k i
  have hdiag_eq : (Vᴴ * Q * V) i i = star (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) := by
    have hQv : star v ⬝ᵥ (Q *ᵥ v) = star (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) := by
      conv_lhs => rw [← hQp, ← Matrix.mulVec_mulVec]
      rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, hQh, Matrix.dotProduct_mulVec]
    rw [← hQv]
    have h2 : (Vᴴ * Q * V) i i = (Vᴴ * (Q * V)) i i := by rw [Matrix.mul_assoc]
    rw [h2, Matrix.mul_apply, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [v, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct]
  have hnn : 0 ≤ ((Vᴴ * Q * V) i i).re := by
    rw [hdiag_eq, dotProduct, Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_nonneg _
  have h1Q : (1 - Q)ᴴ * (1 - Q) = 1 - Q := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQh, sub_mul, mul_sub,
      one_mul, mul_one, hQp]
    abel
  have hle1 : ((Vᴴ * Q * V) i i).re ≤ 1 := by
    have hsum1 : ((Vᴴ * Q * V) i i).re + ((Vᴴ * (1 - Q) * V) i i).re = 1 := by
      have hadd : (Vᴴ * Q * V) i i + (Vᴴ * (1 - Q) * V) i i = (Vᴴ * V) i i := by
        have hmat : Vᴴ * Q * V + Vᴴ * (1 - Q) * V = Vᴴ * V := by
          calc Vᴴ * Q * V + Vᴴ * (1 - Q) * V
              = Vᴴ * (Q + (1 - Q)) * V := by simp only [mul_add, add_mul]
            _ = Vᴴ * V := by rw [add_sub_cancel, mul_one]
        rw [← Matrix.add_apply, hmat]
      have hre := congrArg Complex.re hadd
      rw [hV_l, Matrix.one_apply_eq, Complex.one_re, Complex.add_re] at hre
      exact hre
    have hcomp_nn : 0 ≤ ((Vᴴ * (1 - Q) * V) i i).re := by
      have hpsd : (Vᴴ * ((1 - Q)ᴴ * (1 - Q)) * V).PosSemidef :=
        (Matrix.posSemidef_conjTranspose_mul_self (1 - Q)).conjTranspose_mul_mul_same V
      rw [h1Q] at hpsd
      have hd := hpsd.re_dotProduct_nonneg (Pi.single i (1 : ℂ))
      have hsingle : star (Pi.single i (1 : ℂ)) ⬝ᵥ ((Vᴴ * (1 - Q) * V) *ᵥ Pi.single i (1 : ℂ)) =
          (Vᴴ * (1 - Q) * V) i i := by
        rw [dotProduct, Finset.sum_eq_single i]
        · rw [Pi.star_apply, Pi.single_eq_same, star_one, one_mul, Matrix.mulVec, dotProduct,
            Finset.sum_eq_single i]
          · rw [Pi.single_eq_same, mul_one]
          · intro j _ hji; rw [Pi.single_eq_of_ne hji, mul_zero]
          · intro h; exact absurd (Finset.mem_univ i) h
        · intro j _ hji; rw [Pi.star_apply, Pi.single_eq_of_ne hji, star_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
      simpa only [RCLike.re_to_complex, hsingle] using hd
    linarith
  rw [abs_mul, abs_of_nonneg hnn]
  exact mul_le_of_le_one_right (abs_nonneg _) hle1

def txDim (d : Dim) (μ : ℝ) : TorMom d.toNat → Mom d.toNat :=
  match d with
  | .d2 => HubbardPlane.tx μ
  | .d3 => HubbardTexture.tx μ

def ballInd (d : Dim) (μ : ℝ) (t : TorMom d.toNat) : ℝ :=
  if ‖txDim d μ t‖ ^ 2 < 1 then 1 else 0

lemma ballInd_measurable (d : Dim) (μ : ℝ) : Measurable (ballInd d μ) := by
  unfold ballInd
  have htx : Measurable (txDim d μ) := by
    cases d
    · exact HubbardPlane.measurable_tx μ
    · exact HubbardTexture.measurable_tx μ
  exact Measurable.ite
    (measurableSet_lt (htx.norm.pow_const 2) measurable_const)
    measurable_const measurable_const

lemma ballInd_bounds (d : Dim) (μ : ℝ) (t : TorMom d.toNat) :
    0 ≤ ballInd d μ t ∧ ballInd d μ t ≤ 1 := by
  unfold ballInd; split_ifs <;> constructor <;> norm_num

lemma ballInd_le_fermiInd (d : Dim) {n₀ s₀ : ℕ} (hn₀ : 1 ≤ n₀) (hs₀ : 1 ≤ s₀)
    {μ : ℝ} (hμ : 0 < μ) (t : TorMom d.toNat) :
    ballInd d μ t ≤ fermiInd d n₀ s₀ μ t := by
  unfold ballInd fermiInd
  by_cases hlt : ‖txDim d μ t‖ ^ 2 < 1
  · rw [ite_eq_left hlt]
    have hw : multiW d n₀ s₀ t < μ := by
      cases d with
      | d2 =>
        have hle := HubbardPlane.wS_le hn₀ hs₀ hμ t
        change multiW .d2 n₀ s₀ t / μ ≤ ‖txDim .d2 μ t‖ ^ 2 at hle
        exact (div_lt_one hμ).mp (lt_of_le_of_lt hle hlt)
      | d3 =>
        have hle := HubbardTexture.wS_le hn₀ hs₀ hμ t
        change multiW .d3 n₀ s₀ t / μ ≤ ‖txDim .d3 μ t‖ ^ 2 at hle
        exact (div_lt_one hμ).mp (lt_of_le_of_lt hle hlt)
    rw [ite_eq_left hw]
  · rw [ite_eq_right hlt]
    split_ifs <;> norm_num

lemma fermiKernel_zero_eq (d : Dim) {m : ℝ} (hm : 0 < m) :
    fermiKernel d m 0 = (fermiDensity d m : ℂ) := by
  unfold fermiKernel
  have h0 : ∀ p : Mom d.toNat,
      (if ‖p‖ ^ 2 < m then
        Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * (0 : Fin d.toNat → ℝ) j : ℝ) : ℂ))
      else 0) =
      (Metric.ball (0 : Mom d.toNat) (Real.sqrt m)).indicator (fun _ => (1 : ℂ)) p := by
    intro p
    have hcond : ‖p‖ ^ 2 < m ↔ p ∈ Metric.ball (0 : Mom d.toNat) (Real.sqrt m) := by
      rw [Metric.mem_ball, dist_zero_right]
      constructor
      · intro h
        rw [← Real.sqrt_sq (norm_nonneg p)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) h
      · intro h
        have hsq := pow_lt_pow_left₀ h (norm_nonneg p) (by norm_num : 2 ≠ 0)
        rwa [Real.sq_sqrt hm.le] at hsq
    by_cases hp : ‖p‖ ^ 2 < m
    · rw [ite_eq_left hp, Set.indicator_of_mem (hcond.mp hp)]
      simp
    · rw [ite_eq_right hp, Set.indicator_of_notMem (fun h => hp (hcond.mpr h))]
  simp_rw [h0]
  rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, Complex.real_smul,
    mul_one]
  congr 1
  unfold HubbardPlane.momMeasure fermiDensity
  have hvol : ((ENNReal.ofReal (((2 * Real.pi) ^ d.toNat)⁻¹) •
      (volume : Measure (Mom d.toNat))).real (Metric.ball (0 : Mom d.toNat) (Real.sqrt m))) =
      ((2 * Real.pi) ^ d.toNat)⁻¹ *
        (volume : Measure (Mom d.toNat)).real (Metric.ball (0 : Mom d.toNat) (Real.sqrt m)) := by
    rw [MeasureTheory.measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  rw [hvol]
  have hrm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  cases d with
  | d2 =>
    change ((2 * Real.pi) ^ 2)⁻¹ *
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (Metric.ball 0 (Real.sqrt m)) =
      (unitBallVol .d2 / (2 * Real.pi) ^ 2) * m ^ ((2 : ℝ) / 2)
    rw [MeasureTheory.measureReal_def, EuclideanSpace.volume_ball_fin_two,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hrm.le,
      ENNReal.toReal_ofReal Real.pi_pos.le, Real.sq_sqrt hm.le]
    unfold unitBallVol
    rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    ring
  | d3 =>
    change ((2 * Real.pi) ^ 3)⁻¹ *
        (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Metric.ball 0 (Real.sqrt m)) =
      (unitBallVol .d3 / (2 * Real.pi) ^ 3) * m ^ ((3 : ℝ) / 2)
    rw [MeasureTheory.measureReal_def, EuclideanSpace.volume_ball_fin_three,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hrm.le,
      ENNReal.toReal_ofReal (by positivity)]
    have hm3 : Real.sqrt m ^ 3 = m ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hm.le]
      norm_num
    rw [hm3]
    unfold unitBallVol
    ring

lemma ballLatKernel_eq_fermiKernel (d : Dim) {m R : ℝ} (hm : 0 < m) (hR : 0 < R)
    (hμ_pi : m * R ^ (-2 : ℤ) ≤ Real.pi ^ 2 / 4) (z : Fin d.toNat → ℤ) :
    (∫ t : TorMom d.toNat,
      (UnitAddTorus.mFourier z t : ℂ) * ((ballInd d (m * R ^ (-2 : ℤ)) t : ℝ) : ℂ)) =
      ((R ^ d.toNat : ℝ) : ℂ)⁻¹ * fermiKernel d m (fun j => (z j : ℝ) / R) := by
  let μ : ℝ := m * R ^ (-2 : ℤ)
  have hμ : 0 < μ := by
    dsimp [μ]; rw [zpow_neg, zpow_two]; positivity
  have hsqrt_μ : Real.sqrt μ = Real.sqrt m / R := by
    dsimp [μ]
    rw [zpow_neg, zpow_two, ← div_eq_mul_inv, Real.sqrt_div hm.le, Real.sqrt_mul_self hR.le]
  have hpi_gt : 1 < Real.pi / Real.sqrt μ := by
    have h1 : Real.sqrt μ ≤ Real.pi / 2 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.pi / 2)]
      refine Real.sqrt_le_sqrt ?_
      have : (Real.pi / 2) ^ 2 = Real.pi ^ 2 / 4 := by ring
      rw [this]; exact hμ_pi
    rw [one_lt_div (Real.sqrt_pos.mpr hμ)]
    linarith [Real.pi_gt_three]
  let g_q : Mom d.toNat → ℂ := fun q =>
    if ‖q‖ ^ 2 < 1 then
      Complex.exp (Complex.I * ((Real.sqrt μ * ∑ j : Fin d.toNat, (z j : ℝ) * q j : ℝ) : ℂ))
    else 0
  have hg_meas : AEStronglyMeasurable g_q
      (Measure.map (txDim d μ) (volume : Measure (TorMom d.toNat))) := by
    refine (Measurable.ite (measurableSet_lt (continuous_norm.measurable.pow_const 2) measurable_const)
      ?_ measurable_const).aestronglyMeasurable
    refine Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (measurable_const.mul ?_)))
    refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
    exact (measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)
  have hpt : ∀ t : TorMom d.toNat,
      (UnitAddTorus.mFourier z t : ℂ) * ((ballInd d μ t : ℝ) : ℂ) = g_q (txDim d μ t) := by
    intro t
    dsimp only [ballInd, g_q]
    by_cases hlt : ‖txDim d μ t‖ ^ 2 < 1
    · rw [ite_eq_left hlt, ite_eq_left hlt, Complex.ofReal_one, mul_one]
      change (∏ j : Fin d.toNat, fourier (z j) (t j)) = _
      have hcoord : ∀ j : Fin d.toNat,
          fourier (z j) (t j) =
            Complex.exp (Complex.I * ((Real.sqrt μ * ((z j : ℝ) * txDim d μ t j) : ℝ) : ℂ)) := by
        intro j
        have hcoe : ((Real.sqrt μ / (2 * Real.pi) * txDim d μ t j : ℝ) : UnitAddCircle) = t j := by
          cases d
          · exact HubbardPlane.coe_tx hμ t j
          · exact HubbardTexture.coe_tx hμ t j
        rw [← hcoe, fourier_coe_apply]
        congr 1
        have := Real.pi_pos.ne'
        push_cast; field_simp
      simp_rw [hcoord, ← Complex.exp_sum, Finset.mul_sum]
      congr 1
      push_cast
      rw [Finset.mul_sum]
    · rw [ite_eq_right hlt, ite_eq_right hlt, Complex.ofReal_zero, mul_zero]
  simp_rw [show m * R ^ (-2 : ℤ) = μ from rfl, hpt]
  have htx_meas : AEMeasurable (txDim d μ) (volume : Measure (TorMom d.toNat)) := by
    cases d
    · exact (HubbardPlane.measurable_tx μ).aemeasurable
    · exact (HubbardTexture.measurable_tx μ).aemeasurable
  rw [← MeasureTheory.integral_map htx_meas hg_meas]
  have hball_in_box : ∀ q : Mom d.toNat, ‖q‖ ^ 2 < 1 →
      ∀ a : Fin d.toNat, q a ∈ Set.Ioc (-(Real.pi / Real.sqrt μ)) (Real.pi / Real.sqrt μ) := by
    intro q hq a
    have hnorm1 : ‖q‖ < 1 := by
      nlinarith [norm_nonneg q]
    have habs : |q a| ≤ ‖q‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le q a
    have hlt_pi : |q a| < Real.pi / Real.sqrt μ := lt_of_le_of_lt habs (hnorm1.trans hpi_gt)
    have hbd := abs_lt.mp hlt_pi
    exact ⟨hbd.1, hbd.2.le⟩
  have hmap_int : ∫ q, g_q q ∂(Measure.map (txDim d μ) (volume : Measure (TorMom d.toNat))) =
      ((μ ^ (d.toReal / 2) : ℝ) : ℂ) * ∫ q, g_q q ∂(HubbardPlane.momMeasure d.toNat) := by
    cases d with
    | d2 =>
      change ∫ q, g_q q ∂(Measure.map (HubbardPlane.tx μ) (volume : Measure (TorMom 2))) = _
      rw [HubbardPlane.map_tx hμ, integral_smul_measure, ENNReal.toReal_ofReal hμ.le,
        Complex.real_smul, show Dim.d2.toReal / 2 = 1 by dsimp [Dim.toReal]; norm_num, Real.rpow_one]
      congr 1
      rw [← integral_indicator (HubbardPlane.measurableSet_boxS μ)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      by_cases hq : ‖q‖ ^ 2 < 1
      · have hmem : q ∈ HubbardPlane.boxS μ := hball_in_box q hq
        exact Set.indicator_of_mem hmem g_q
      · have h0 : g_q q = 0 := ite_eq_right hq
        by_cases hb : q ∈ HubbardPlane.boxS μ
        · exact Set.indicator_of_mem hb g_q
        · exact (Set.indicator_of_notMem hb g_q).trans h0.symm
    | d3 =>
      change ∫ q, g_q q ∂(Measure.map (HubbardTexture.tx μ) (volume : Measure (TorMom 3))) = _
      rw [HubbardTexture.map_tx hμ, integral_smul_measure,
        ENNReal.toReal_ofReal (Real.rpow_nonneg hμ.le _), Complex.real_smul]
      congr 1
      rw [← integral_indicator (HubbardTexture.measurableSet_boxS μ)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      by_cases hq : ‖q‖ ^ 2 < 1
      · have hmem : q ∈ HubbardTexture.boxS μ := hball_in_box q hq
        exact Set.indicator_of_mem hmem g_q
      · have h0 : g_q q = 0 := ite_eq_right hq
        by_cases hb : q ∈ HubbardTexture.boxS μ
        · exact Set.indicator_of_mem hb g_q
        · exact (Set.indicator_of_notMem hb g_q).trans h0.symm
  rw [hmap_int]
  -- Rescale `p = (Real.sqrt m) • q` in `fermiKernel d m`
  let c : ℝ := Real.sqrt m
  have hc : 0 < c := Real.sqrt_pos.mpr hm
  let f_p : Mom d.toNat → ℂ := fun p =>
    if ‖p‖ ^ 2 < m then
      Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * ((z j : ℝ) / R) : ℝ) : ℂ))
    else 0
  have hf_meas : AEStronglyMeasurable f_p (HubbardPlane.momMeasure d.toNat) := by
    refine (Measurable.ite (measurableSet_lt (continuous_norm.measurable.pow_const 2) measurable_const)
      ?_ measurable_const).aestronglyMeasurable
    refine Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp ?_))
    refine Finset.measurable_sum _ fun j _ => ?_
    exact ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)).mul measurable_const
  have hsmul_cont : Continuous (fun q : Mom d.toNat => c • q) :=
    (continuous_const_smul_iff₀ hc.ne').mpr continuous_id
  have hsmul_m : Measurable (fun q : Mom d.toNat => c • q) := hsmul_cont.measurable
  have hsmul_map : Measure.map (fun q : Mom d.toNat => c • q) (HubbardPlane.momMeasure d.toNat) =
      ENNReal.ofReal ((c ^ d.toNat)⁻¹) • HubbardPlane.momMeasure d.toNat := by
    unfold HubbardPlane.momMeasure
    rw [Measure.map_smul _ hsmul_m.aemeasurable,
      Measure.map_addHaar_smul (volume : Measure (Mom d.toNat)) hc.ne',
      finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hc _)), smul_comm]
  have hf_comp : ∀ q : Mom d.toNat, f_p (c • q) = g_q q := by
    intro q
    dsimp only [f_p, g_q]
    have hnorm : ‖c • q‖ ^ 2 < m ↔ ‖q‖ ^ 2 < 1 := by
      rw [norm_smul, Real.norm_of_nonneg hc.le, mul_pow, Real.sq_sqrt hm.le]
      exact ⟨fun h => (mul_lt_iff_lt_one_right hm).mp h,
        fun h => (mul_lt_iff_lt_one_right hm).mpr h⟩
    by_cases hq : ‖q‖ ^ 2 < 1
    · rw [ite_eq_left (hnorm.mpr hq), ite_eq_left hq]
      congr 2; apply congrArg Complex.ofReal
      rw [hsqrt_μ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by
        change (c * q.ofLp j) * ((z j : ℝ) / R) = (Real.sqrt m / R) * ((z j : ℝ) * q.ofLp j)
        dsimp [c]; ring
    · rw [ite_eq_right (fun h => hq (hnorm.mp h)), ite_eq_right hq]
  have hfk_eq : fermiKernel d m (fun j => (z j : ℝ) / R) =
      ((c ^ d.toNat : ℝ) : ℂ) * ∫ q, g_q q ∂(HubbardPlane.momMeasure d.toNat) := by
    have hmap_f : ∫ p, f_p p ∂(Measure.map (fun q : Mom d.toNat => c • q)
        (HubbardPlane.momMeasure d.toNat)) =
        ∫ q, g_q q ∂(HubbardPlane.momMeasure d.toNat) := by
      rw [MeasureTheory.integral_map (μ := HubbardPlane.momMeasure d.toNat) hsmul_m.aemeasurable
        (by rw [hsmul_map]; exact hf_meas.smul_measure _)]
      simp_rw [hf_comp]
    rw [hsmul_map, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
      Complex.real_smul] at hmap_f
    rw [← hmap_f]
    unfold fermiKernel
    change _ = ((c ^ d.toNat : ℝ) : ℂ) *
      ((((c ^ d.toNat)⁻¹ : ℝ) : ℂ) * ∫ p, f_p p ∂(HubbardPlane.momMeasure d.toNat))
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero _ hc.ne'),
      Complex.ofReal_one, one_mul]
  rw [hfk_eq, ← mul_assoc]
  congr 1
  have hμ_pow : μ ^ (d.toReal / 2) = (R ^ d.toNat)⁻¹ * c ^ d.toNat := by
    have h1 : μ = (c / R) ^ 2 := by rw [← hsqrt_μ, Real.sq_sqrt hμ.le]
    rw [h1]
    cases d with
    | d2 =>
      simp only [Dim.toNat, Dim.toReal]
      rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
      field_simp [hR.ne']
    | d3 =>
      simp only [Dim.toNat, Dim.toReal]
      rw [← Real.rpow_natCast (c / R) 2, ← Real.rpow_mul (by positivity)]
      have hexp : ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      field_simp [hR.ne']
  rw [hμ_pow]; push_cast; rfl

/-- Continuum Fermi-ball kernel matrix `K_0` on `↥W_0`. -/
def ballMat (d : Dim) (L : ℕ) [NeZero L] (R m : ℝ) (x : Site d.toNat L)
    (W_0 : Finset (Site d.toNat L)) : Matrix ↥W_0 ↥W_0 ℂ :=
  Matrix.of fun y₁ y₂ =>
    ((R ^ d.toNat : ℝ) : ℂ)⁻¹ *
      fermiKernel d m
        (fun j => ((windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j) : ℤ) : ℝ) / R)

/-- Scalar lattice Fermi-sea matrix `K_F` on `↥W_0` in window coordinates around `x`. -/
def fermiScalarMat (d : Dim) (L : ℕ) [NeZero L] (n₀ s₀ : ℕ) (μ : ℝ)
    (x : Site d.toNat L) (W_0 : Finset (Site d.toNat L)) : Matrix ↥W_0 ↥W_0 ℂ :=
  Matrix.of fun y₁ y₂ =>
    HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ
      (fun j => windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j))

lemma windowCoord_sub_eq_torusCoord_sub (d : Dim) (L : ℕ) [NeZero L]
    {R ℓ₀ s_len : ℝ} (hℓL : ℓ₀ * R < (L : ℝ) / 2) (hsL : s_len * R < (L : ℝ) / 2)
    (x center : Site d.toNat L)
    {y₁ y₂ : Site d.toNat L}
    (hy₁ : y₁ ∈ typicalWindowBox d L R ℓ₀ x) (hy₂ : y₂ ∈ typicalWindowBox d L R ℓ₀ x)
    (hy₁Q : y₁ ∈ windowBox d L R s_len center) (hy₂Q : y₂ ∈ windowBox d L R s_len center) :
    (fun j => windowCoord (y₁ j - x j) - windowCoord (y₂ j - x j)) =
      (fun j => torusCoord (y₁ j - center j) - torusCoord (y₂ j - center j)) := by
  funext j
  have hw₁ := (Finset.mem_filter.mp hy₁).2 j
  have hw₂ := (Finset.mem_filter.mp hy₂).2 j
  have ht₁ := abs_le.mp ((Finset.mem_filter.mp hy₁Q).2 j)
  have ht₂ := abs_le.mp ((Finset.mem_filter.mp hy₂Q).2 j)
  let dw : ℤ := windowCoord (y₁ j - x j) - windowCoord (y₂ j - x j)
  let dt : ℤ := torusCoord (y₁ j - center j) - torusCoord (y₂ j - center j)
  have hcast : (dw : ZMod L) = (dt : ZMod L) := by
    dsimp [dw, dt]
    rw [Int.cast_sub, Int.cast_sub, windowCoord_coe_zmod, windowCoord_coe_zmod,
      torusCoord_coe_zmod, torusCoord_coe_zmod]
    abel
  have hdw_eq : windowCoord (dw : ZMod L) = dw := by
    refine windowCoord_eq_of_bounds ?_ ?_
    · have : -(L : ℝ) < 2 * (dw : ℝ) := by dsimp [dw]; push_cast; linarith
      exact (by exact_mod_cast this : -(L : ℤ) < 2 * dw).le
    · have : 2 * (dw : ℝ) < (L : ℝ) := by dsimp [dw]; push_cast; linarith
      exact_mod_cast this
  have hdt_eq : windowCoord (dt : ZMod L) = dt := by
    refine windowCoord_eq_of_bounds ?_ ?_
    · have : -(L : ℝ) < 2 * (dt : ℝ) := by dsimp [dt]; push_cast; linarith
      exact (by exact_mod_cast this : -(L : ℤ) < 2 * dt).le
    · have : 2 * (dt : ℝ) < (L : ℝ) := by dsimp [dt]; push_cast; linarith
      exact_mod_cast this
  change dw = dt
  rw [← hdw_eq, hcast, hdt_eq]

lemma ballMat_posSemidef_and_le_one (d : Dim) (L : ℕ) [NeZero L]
    {R m : ℝ} (hm : 0 < m) (hR : 0 < R) (hμ_pi : m * R ^ (-2 : ℤ) ≤ Real.pi ^ 2 / 4)
    (x : Site d.toNat L) (W_0 : Finset (Site d.toNat L))
    {ℓ₀ : ℝ} (_hℓL : ℓ₀ * R < (L : ℝ) / 2) (hW0 : W_0 ⊆ typicalWindowBox d L R ℓ₀ x) :
    (ballMat d L R m x W_0).PosSemidef ∧
    (1 - ballMat d L R m x W_0).PosSemidef ∧
    (ballMat d L R m x W_0).trace.re = (W_0.card : ℝ) * fermiDensity d (m * R ^ (-2 : ℤ)) := by
  let μ := m * R ^ (-2 : ℤ)
  let K_0 := ballMat d L R m x W_0
  have hvol_eq : (volume : Measure (TorMom d.toNat)) =
      Measure.pi (fun _ : Fin d.toNat => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
    have h1 : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
    change Measure.pi (fun _ : Fin d.toNat => (volume : Measure UnitAddCircle)) = _
    rw [h1]
  have : IsProbabilityMeasure (volume : Measure (TorMom d.toNat)) := by
    rw [hvol_eq]; infer_instance
  have hK_entry : ∀ y₁ y₂ : ↥W_0,
      K_0 y₁ y₂ = ∫ t : TorMom d.toNat,
        (UnitAddTorus.mFourier (fun j => windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j)) t : ℂ) *
          ((ballInd d μ t : ℝ) : ℂ) := by
    intro y₁ y₂
    dsimp only [K_0, ballMat, Matrix.of_apply, μ]
    exact (ballLatKernel_eq_fermiKernel d hm hR hμ_pi _).symm
  have hwin_inj : Function.Injective (fun y : ↥W_0 => fun j : Fin d.toNat => windowCoord (y.1 j - x j)) := by
    intro y₁ y₂ heq
    apply Subtype.ext; funext j
    have h1 := congrFun heq j
    have hc := congrArg (Int.cast : ℤ → ZMod L) h1
    rw [windowCoord_coe_zmod, windowCoord_coe_zmod] at hc
    exact sub_left_inj.mp hc
  have hKh : K_0.IsHermitian := by
    ext y₁ y₂
    rw [Matrix.conjTranspose_apply, hK_entry, hK_entry, RCLike.star_def, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [map_mul, Complex.conj_ofReal, ← UnitAddTorus.mFourier_neg]
    have hneg : -(fun j => windowCoord (y₂.1 j - x j) - windowCoord (y₁.1 j - x j)) =
        (fun j => windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j)) := by
      funext j; simp
    rw [hneg]
  have h1Kh : (1 - K_0).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hKh.eq]
  have hquad : ∀ (f : TorMom d.toNat → ℝ) (hf_meas : Measurable f)
      (hf_bd : ∀ t, 0 ≤ f t ∧ f t ≤ 1) (v : ↥W_0 → ℂ),
      (∑ y₁ : ↥W_0, ∑ y₂ : ↥W_0, star (v y₁) * v y₂ *
        ∫ t : TorMom d.toNat,
          (UnitAddTorus.mFourier (fun j => windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j)) t : ℂ) *
            ((f t : ℝ) : ℂ)) =
      (((∫ t : TorMom d.toNat, f t *
        ‖∑ y : ↥W_0, v y * (UnitAddTorus.mFourier (-(fun j => windowCoord (y.1 j - x j))) t : ℂ)‖ ^ 2) : ℝ) : ℂ) := by
    intro f hf_meas hf_bd v
    have hterm_int : ∀ y₁ y₂ : ↥W_0,
        Integrable (fun t : TorMom d.toNat =>
          star (v y₁) * v y₂ *
            ((UnitAddTorus.mFourier (fun j => windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j)) t : ℂ) *
              ((f t : ℝ) : ℂ))) := by
      intro y₁ y₂
      refine Integrable.const_mul ?_ _
      refine Integrable.of_bound
        (((UnitAddTorus.mFourier _).continuous.measurable.mul
          (Complex.continuous_ofReal.measurable.comp hf_meas))).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun t => ?_)
      rw [norm_mul]
      have hm1 : ‖(UnitAddTorus.mFourier (fun j => windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j)) t : ℂ)‖ = 1 := by
        simp [UnitAddTorus.mFourier, fourier_apply]
      rw [hm1, one_mul, Complex.norm_real, Real.norm_of_nonneg (hf_bd t).1]
      exact (hf_bd t).2
    have hpull : ∀ y₁ y₂ : ↥W_0,
        star (v y₁) * v y₂ *
          (∫ t : TorMom d.toNat,
            (UnitAddTorus.mFourier (fun j => windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j)) t : ℂ) *
              ((f t : ℝ) : ℂ)) =
        ∫ t : TorMom d.toNat,
          star (v y₁) * v y₂ *
            ((UnitAddTorus.mFourier (fun j => windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j)) t : ℂ) *
              ((f t : ℝ) : ℂ)) := fun y₁ y₂ => (integral_const_mul _ _).symm
    simp_rw [hpull]
    have hrow : ∀ y₁ : ↥W_0,
        (∑ y₂ : ↥W_0, ∫ t : TorMom d.toNat,
          star (v y₁) * v y₂ *
            ((UnitAddTorus.mFourier (fun j => windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j)) t : ℂ) *
              ((f t : ℝ) : ℂ))) =
        ∫ t : TorMom d.toNat, ∑ y₂ : ↥W_0,
          star (v y₁) * v y₂ *
            ((UnitAddTorus.mFourier (fun j => windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j)) t : ℂ) *
              ((f t : ℝ) : ℂ)) := fun y₁ =>
      (integral_finsetSum _ fun y₂ _ => hterm_int y₁ y₂).symm
    simp_rw [hrow]
    have h_ofReal : ∀ g : TorMom d.toNat → ℝ,
        (∫ t : TorMom d.toNat, (g t : ℂ)) = ((∫ t : TorMom d.toNat, g t : ℝ) : ℂ) := fun g => by
      by_cases hg : Integrable g (volume : Measure (TorMom d.toNat))
      · exact Complex.ofRealCLM.integral_comp_comm hg
      · have hgc : ¬ Integrable (fun t => (g t : ℂ)) (volume : Measure (TorMom d.toNat)) := fun h =>
          hg ((Complex.reCLM.integrable_comp h).congr
            (Filter.Eventually.of_forall fun t => Complex.ofReal_re (g t)))
        rw [integral_undef hg, integral_undef hgc, Complex.ofReal_zero]
    rw [← integral_finsetSum _ fun y₁ _ => integrable_finsetSum _ fun y₂ _ => hterm_int y₁ y₂,
      ← h_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    let S : ℂ := ∑ y : ↥W_0, v y * (UnitAddTorus.mFourier (-(fun j => windowCoord (y.1 j - x j))) t : ℂ)
    have hS : ((‖S‖ ^ 2 : ℝ) : ℂ) = star S * S := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [Complex.ofReal_mul, hS]
    dsimp only [S]
    rw [star_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    have hsub : (fun j => windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j)) =
        (fun j => windowCoord (y₁.1 j - x j)) + (-(fun j => windowCoord (y₂.1 j - x j))) := by
      funext j; simp [sub_eq_add_neg]
    rw [hsub, UnitAddTorus.mFourier_add, star_mul']
    have hm : star (UnitAddTorus.mFourier (-(fun j => windowCoord (y₁.1 j - x j))) t : ℂ) =
        (UnitAddTorus.mFourier (fun j => windowCoord (y₁.1 j - x j)) t : ℂ) := by
      rw [RCLike.star_def, ← UnitAddTorus.mFourier_neg, neg_neg]
    rw [hm]
    ring
  have hK_psd : K_0.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hKh, fun v => ?_⟩
    have hdot : star v ⬝ᵥ (K_0 *ᵥ v) =
        ∑ y₁ : ↥W_0, ∑ y₂ : ↥W_0, star (v y₁) * v y₂ * K_0 y₁ y₂ := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
      refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => by ring
    rw [hdot]
    simp_rw [hK_entry]
    rw [hquad (ballInd d μ) (ballInd_measurable d μ) (ballInd_bounds d μ) v, Complex.nonneg_iff]
    exact ⟨by simp only [Complex.ofReal_re]; exact integral_nonneg fun t =>
      mul_nonneg (ballInd_bounds d μ t).1 (sq_nonneg _), by simp⟩
  have h1K_psd : (1 - K_0).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨h1Kh, fun v => ?_⟩
    have horth : ∀ y₁ y₂ : ↥W_0,
        (if y₁ = y₂ then (1 : ℂ) else 0) =
        ∫ t : TorMom d.toNat,
          (UnitAddTorus.mFourier (fun j => windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j)) t : ℂ) *
            ((1 : ℝ) : ℂ) := by
      intro y₁ y₂
      simp only [Complex.ofReal_one, mul_one]
      have h := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin d.toNat)))
        0 (fun j => windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j))
      simp only [ContinuousMap.inner_toLp, UnitAddTorus.mFourier_zero, ContinuousMap.coe_one,
        Pi.one_apply, map_one, mul_one] at h
      rw [hvol_eq]
      refine Eq.trans ?_ h.symm
      by_cases hy : y₁ = y₂
      · subst hy; rw [ite_eq_left rfl, ite_eq_left (by funext j; simp)]
      · have hne : (0 : Fin d.toNat → ℤ) ≠
            (fun j => windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j)) := by
          intro h0
          apply hy; apply hwin_inj
          funext j
          have hj := (congrFun h0 j).symm
          simp only [Pi.zero_apply] at hj
          exact sub_eq_zero.mp hj
        simp [hy, hne]
    have hdot : star v ⬝ᵥ ((1 - K_0) *ᵥ v) =
        ∑ y₁ : ↥W_0, ∑ y₂ : ↥W_0, star (v y₁) * v y₂ *
          ∫ t : TorMom d.toNat,
            (UnitAddTorus.mFourier (fun j => windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j)) t : ℂ) *
              (((1 - ballInd d μ t : ℝ)) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.one_apply, Finset.mul_sum,
        Pi.star_apply]
      refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
      rw [horth y₁ y₂, hK_entry y₁ y₂]
      have hi1 : Integrable (fun t : TorMom d.toNat =>
          (UnitAddTorus.mFourier (fun j => windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j)) t : ℂ) *
            ((1 : ℝ) : ℂ)) :=
        ((UnitAddTorus.mFourier _).continuous.mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun t : TorMom d.toNat =>
          (UnitAddTorus.mFourier (fun j => windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j)) t : ℂ) *
            ((ballInd d μ t : ℝ) : ℂ)) := by
        refine Integrable.of_bound
          (((UnitAddTorus.mFourier _).continuous.measurable.mul
            (Complex.continuous_ofReal.measurable.comp (ballInd_measurable d μ)))).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun t => ?_)
        rw [norm_mul]
        have hm1 : ‖(UnitAddTorus.mFourier (fun j => windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j)) t : ℂ)‖ = 1 := by
          simp [UnitAddTorus.mFourier, fourier_apply]
        rw [hm1, one_mul, Complex.norm_real, Real.norm_of_nonneg (ballInd_bounds d μ t).1]
        exact (ballInd_bounds d μ t).2
      have hmul_v : ∀ A B : ℂ, star (v y₁) * ((A - B) * v y₂) =
          (star (v y₁) * v y₂) * (A - B) := fun _ _ => by ring
      rw [hmul_v, ← integral_sub hi1 hi2]
      congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      push_cast; ring
    rw [hdot, hquad (fun t => 1 - ballInd d μ t) (measurable_const.sub (ballInd_measurable d μ))
      (fun t => ⟨by linarith [(ballInd_bounds d μ t).2], by linarith [(ballInd_bounds d μ t).1]⟩) v,
      Complex.nonneg_iff]
    exact ⟨by simp only [Complex.ofReal_re]; exact integral_nonneg fun t =>
      mul_nonneg (by linarith [(ballInd_bounds d μ t).2]) (sq_nonneg _), by simp⟩
  have htr : K_0.trace.re = (W_0.card : ℝ) * fermiDensity d μ := by
    rw [Matrix.trace, Complex.re_sum]
    have hdiag : ∀ y : ↥W_0, (K_0.diag y).re = fermiDensity d μ := by
      intro y
      simp only [Matrix.diag_apply, K_0, ballMat, Matrix.of_apply, sub_self, Int.cast_zero, zero_div]
      change (((R ^ d.toNat : ℝ) : ℂ)⁻¹ * fermiKernel d m 0).re = _
      rw [fermiKernel_zero_eq d hm, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
      dsimp only [μ, fermiDensity]
      cases d with
      | d2 =>
        simp only [Dim.toNat, Dim.toReal, zpow_neg, zpow_two]
        rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one]
        field_simp [hR.ne']
      | d3 =>
        simp only [Dim.toNat, Dim.toReal, zpow_neg]
        rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast,
          Real.mul_rpow hm.le (by positivity), Real.inv_rpow (sq_nonneg R)]
        have hR3 : (R ^ 2) ^ ((3 : ℝ) / 2) = R ^ 3 := by
          rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le]; norm_num
        rw [hR3]; field_simp [hR.ne']
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  exact ⟨hK_psd, h1K_psd, htr⟩

lemma matTraceNorm_fermiScalarMat_sub_ballMat (d : Dim) (L : ℕ) [NeZero L]
    {n₀ s₀ : ℕ} (hn₀ : 1 ≤ n₀) (hs₀ : 1 ≤ s₀)
    {R m : ℝ} (hm : 0 < m) (hR : 0 < R) (hμ_pi : m * R ^ (-2 : ℤ) ≤ Real.pi ^ 2 / 4)
    (x : Site d.toNat L) (W_0 : Finset (Site d.toNat L)) :
    let μ := m * R ^ (-2 : ℤ)
    (fermiScalarMat d L n₀ s₀ μ x W_0 - ballMat d L R m x W_0).PosSemidef ∧
    (fermiScalarMat d L n₀ s₀ μ x W_0).trace.re = (W_0.card : ℝ) * fermiRho d n₀ s₀ μ ∧
    matTraceNorm (fermiScalarMat d L n₀ s₀ μ x W_0 - ballMat d L R m x W_0) =
      (W_0.card : ℝ) * (fermiRho d n₀ s₀ μ - fermiDensity d μ) := by
  intro μ
  have hμ : 0 < μ := by dsimp [μ]; rw [zpow_neg, zpow_two]; positivity
  let D := fermiScalarMat d L n₀ s₀ μ x W_0 - ballMat d L R m x W_0
  have hvol_eq : (volume : Measure (TorMom d.toNat)) =
      Measure.pi (fun _ : Fin d.toNat => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
    have h1 : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
    change Measure.pi (fun _ : Fin d.toNat => (volume : Measure UnitAddCircle)) = _
    rw [h1]
  have : IsProbabilityMeasure (volume : Measure (TorMom d.toNat)) := by
    rw [hvol_eq]; infer_instance
  have hw_cont : Continuous (multiW d n₀ s₀) := by
    unfold multiW scaleAvg
    refine continuous_finsetSum _ fun a _ => continuous_const.mul <|
      continuous_finsetSum _ fun i _ => continuous_const.mul <|
        continuous_finsetSum _ fun s _ => ?_
    exact ((((UnitAddTorus.mFourier (Pi.single a (s : ℤ))).continuous).sub continuous_const).norm.pow 2).div_const _
  have hF_meas : Measurable (fermiInd d n₀ s₀ μ) := by
    unfold fermiInd
    exact Measurable.ite (isOpen_lt hw_cont continuous_const).measurableSet
      measurable_const measurable_const
  let diffInd : TorMom d.toNat → ℝ := fun t => fermiInd d n₀ s₀ μ t - ballInd d μ t
  have hdiff_meas : Measurable diffInd := hF_meas.sub (ballInd_measurable d μ)
  have hdiff_nn : ∀ t, 0 ≤ diffInd t ∧ diffInd t ≤ 1 := fun t => by
    have hle := ballInd_le_fermiInd d hn₀ hs₀ hμ t
    have hb := ballInd_bounds d μ t
    have hf : fermiInd d n₀ s₀ μ t ≤ 1 := by unfold fermiInd; split_ifs <;> norm_num
    exact ⟨by dsimp [diffInd]; linarith, by dsimp [diffInd]; linarith⟩
  have hD_entry : ∀ y₁ y₂ : ↥W_0,
      D y₁ y₂ = ∫ t : TorMom d.toNat,
        (UnitAddTorus.mFourier (fun j => windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j)) t : ℂ) *
          ((diffInd t : ℝ) : ℂ) := by
    intro y₁ y₂
    dsimp only [D, Matrix.sub_apply, fermiScalarMat, ballMat, Matrix.of_apply]
    rw [← ballLatKernel_eq_fermiKernel d hm hR hμ_pi]
    unfold HubbardFerro.Excess.fermiLatKernel
    have hi1 : Integrable (fun t : TorMom d.toNat =>
        (UnitAddTorus.mFourier (fun j => windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j)) t : ℂ) *
          ((fermiInd d n₀ s₀ μ t : ℝ) : ℂ)) := by
      refine Integrable.of_bound
        (((UnitAddTorus.mFourier _).continuous.measurable.mul
          (Complex.continuous_ofReal.measurable.comp hF_meas))).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun t => ?_)
      rw [norm_mul]
      have hm1 : ‖(UnitAddTorus.mFourier (fun j => windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j)) t : ℂ)‖ = 1 := by
        simp [UnitAddTorus.mFourier, fourier_apply]
      rw [hm1, one_mul]; unfold fermiInd; split_ifs <;> simp
    have hi2 : Integrable (fun t : TorMom d.toNat =>
        (UnitAddTorus.mFourier (fun j => windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j)) t : ℂ) *
          ((ballInd d μ t : ℝ) : ℂ)) := by
      refine Integrable.of_bound
        (((UnitAddTorus.mFourier _).continuous.measurable.mul
          (Complex.continuous_ofReal.measurable.comp (ballInd_measurable d μ)))).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun t => ?_)
      rw [norm_mul]
      have hm1 : ‖(UnitAddTorus.mFourier (fun j => windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j)) t : ℂ)‖ = 1 := by
        simp [UnitAddTorus.mFourier, fourier_apply]
      rw [hm1, one_mul, Complex.norm_real, Real.norm_of_nonneg (ballInd_bounds d μ t).1]
      exact (ballInd_bounds d μ t).2
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [diffInd]; push_cast; ring
  have hDh : D.IsHermitian := by
    ext y₁ y₂
    rw [Matrix.conjTranspose_apply, hD_entry, hD_entry, RCLike.star_def, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [map_mul, Complex.conj_ofReal, ← UnitAddTorus.mFourier_neg]
    have hneg : -(fun j => windowCoord (y₂.1 j - x j) - windowCoord (y₁.1 j - x j)) =
        (fun j => windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j)) := by
      funext j; simp
    rw [hneg]
  have hD_psd : D.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hDh, fun v => ?_⟩
    have hterm_int : ∀ y₁ y₂ : ↥W_0,
        Integrable (fun t : TorMom d.toNat =>
          star (v y₁) * v y₂ *
            ((UnitAddTorus.mFourier (fun j => windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j)) t : ℂ) *
              ((diffInd t : ℝ) : ℂ))) := by
      intro y₁ y₂
      refine Integrable.const_mul ?_ _
      refine Integrable.of_bound
        (((UnitAddTorus.mFourier _).continuous.measurable.mul
          (Complex.continuous_ofReal.measurable.comp hdiff_meas))).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun t => ?_)
      rw [norm_mul]
      have hm1 : ‖(UnitAddTorus.mFourier (fun j => windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j)) t : ℂ)‖ = 1 := by
        simp [UnitAddTorus.mFourier, fourier_apply]
      rw [hm1, one_mul, Complex.norm_real, Real.norm_of_nonneg (hdiff_nn t).1]
      exact (hdiff_nn t).2
    have hdot : star v ⬝ᵥ (D *ᵥ v) =
        (((∫ t : TorMom d.toNat, diffInd t *
          ‖∑ y : ↥W_0, v y * (UnitAddTorus.mFourier (-(fun j => windowCoord (y.1 j - x j))) t : ℂ)‖ ^ 2) : ℝ) : ℂ) := by
      have h1 : star v ⬝ᵥ (D *ᵥ v) =
          ∑ y₁ : ↥W_0, ∑ y₂ : ↥W_0,
            ∫ t : TorMom d.toNat, star (v y₁) * v y₂ *
              ((UnitAddTorus.mFourier (fun j => windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j)) t : ℂ) *
                ((diffInd t : ℝ) : ℂ)) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
        refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
        rw [hD_entry y₁ y₂]
        have hmul_c : ∀ A : ℂ, star (v y₁) * (A * v y₂) = (star (v y₁) * v y₂) * A :=
          fun _ => by ring
        rw [hmul_c, ← integral_const_mul]
      have hrow : ∀ y₁ : ↥W_0,
          (∑ y₂ : ↥W_0, ∫ t : TorMom d.toNat,
            star (v y₁) * v y₂ *
              ((UnitAddTorus.mFourier (fun j => windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j)) t : ℂ) *
                ((diffInd t : ℝ) : ℂ))) =
          ∫ t : TorMom d.toNat, ∑ y₂ : ↥W_0,
            star (v y₁) * v y₂ *
              ((UnitAddTorus.mFourier (fun j => windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j)) t : ℂ) *
                ((diffInd t : ℝ) : ℂ)) := fun y₁ =>
        (integral_finsetSum _ fun y₂ _ => hterm_int y₁ y₂).symm
      rw [h1]
      simp_rw [hrow]
      have h_ofReal : ∀ g : TorMom d.toNat → ℝ,
          (∫ t : TorMom d.toNat, (g t : ℂ)) = ((∫ t : TorMom d.toNat, g t : ℝ) : ℂ) := fun g => by
        by_cases hg : Integrable g (volume : Measure (TorMom d.toNat))
        · exact Complex.ofRealCLM.integral_comp_comm hg
        · have hgc : ¬ Integrable (fun t => (g t : ℂ)) (volume : Measure (TorMom d.toNat)) := fun h =>
            hg ((Complex.reCLM.integrable_comp h).congr
              (Filter.Eventually.of_forall fun t => Complex.ofReal_re (g t)))
          rw [integral_undef hg, integral_undef hgc, Complex.ofReal_zero]
      rw [← integral_finsetSum _ fun y₁ _ => integrable_finsetSum _ fun y₂ _ => hterm_int y₁ y₂,
        ← h_ofReal]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      let S : ℂ := ∑ y : ↥W_0, v y * (UnitAddTorus.mFourier (-(fun j => windowCoord (y.1 j - x j))) t : ℂ)
      have hS : ((‖S‖ ^ 2 : ℝ) : ℂ) = star S * S := by
        rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [Complex.ofReal_mul, hS]
      dsimp only [S]
      rw [star_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      have hsub : (fun j => windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j)) =
          (fun j => windowCoord (y₁.1 j - x j)) + (-(fun j => windowCoord (y₂.1 j - x j))) := by
        funext j; simp [sub_eq_add_neg]
      rw [hsub, UnitAddTorus.mFourier_add, star_mul']
      have hm1 : star (UnitAddTorus.mFourier (-(fun j => windowCoord (y₁.1 j - x j))) t : ℂ) =
          (UnitAddTorus.mFourier (fun j => windowCoord (y₁.1 j - x j)) t : ℂ) := by
        rw [RCLike.star_def, ← UnitAddTorus.mFourier_neg, neg_neg]
      rw [hm1]; ring
    rw [hdot, Complex.nonneg_iff]
    exact ⟨by simp only [Complex.ofReal_re]; exact integral_nonneg fun t =>
      mul_nonneg (hdiff_nn t).1 (sq_nonneg _), by simp⟩
  have htrF : (fermiScalarMat d L n₀ s₀ μ x W_0).trace.re = (W_0.card : ℝ) * fermiRho d n₀ s₀ μ := by
    rw [Matrix.trace, Complex.re_sum]
    have hd : ∀ y : ↥W_0, ((fermiScalarMat d L n₀ s₀ μ x W_0).diag y).re = fermiRho d n₀ s₀ μ := by
      intro y
      simp only [Matrix.diag_apply, fermiScalarMat, Matrix.of_apply, sub_self]
      unfold HubbardFerro.Excess.fermiLatKernel fermiRho
      have h0 : ∀ t : TorMom d.toNat,
          (UnitAddTorus.mFourier (0 : Fin d.toNat → ℤ) t : ℂ) *
            ((fermiInd d n₀ s₀ μ t : ℝ) : ℂ) = ((fermiInd d n₀ s₀ μ t : ℝ) : ℂ) := fun t => by
        simp only [UnitAddTorus.mFourier_zero, ContinuousMap.coe_one, Pi.one_apply, one_mul]
      have hz0 : (fun _ : Fin d.toNat => (0 : ℤ)) = (0 : Fin d.toNat → ℤ) := rfl
      rw [hz0]
      simp_rw [h0]
      have hint : Integrable (fun t : TorMom d.toNat => ((fermiInd d n₀ s₀ μ t : ℝ) : ℂ)) := by
        refine Integrable.of_bound (Complex.continuous_ofReal.measurable.comp hF_meas).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun t => ?_)
        unfold fermiInd; split_ifs <;> simp
      exact (Complex.reCLM.integral_comp_comm hint).symm
    simp_rw [hd, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have htrB : (ballMat d L R m x W_0).trace.re = (W_0.card : ℝ) * fermiDensity d μ := by
    rw [Matrix.trace, Complex.re_sum]
    have hd : ∀ y : ↥W_0, ((ballMat d L R m x W_0).diag y).re = fermiDensity d μ := by
      intro y
      simp only [Matrix.diag_apply, ballMat, Matrix.of_apply, sub_self, Int.cast_zero, zero_div]
      change (((R ^ d.toNat : ℝ) : ℂ)⁻¹ * fermiKernel d m 0).re = _
      rw [fermiKernel_zero_eq d hm, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
      dsimp only [μ, fermiDensity]
      cases d with
      | d2 =>
        simp only [Dim.toNat, Dim.toReal, zpow_neg, zpow_two]
        rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one]; field_simp [hR.ne']
      | d3 =>
        simp only [Dim.toNat, Dim.toReal, zpow_neg]
        rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast,
          Real.mul_rpow hm.le (by positivity), Real.inv_rpow (sq_nonneg R)]
        have hR3 : (R ^ 2) ^ ((3 : ℝ) / 2) = R ^ 3 := by
          rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le]; norm_num
        rw [hR3]; field_simp [hR.ne']
    simp_rw [hd, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  refine ⟨hD_psd, htrF, ?_⟩
  rw [HubbardFerro.Holes.matTraceNorm_of_posSemidef hD_psd]
  dsimp only [D]
  rw [Matrix.trace_sub, Complex.sub_re, htrF, htrB]; ring

/-- Finite-rank momentum-cube cover approximation of `ballMat` in trace norm on `W_0`
with error `O(1 / M_cov)` completely independent of `R` and `L`. -/
lemma ballMat_finite_rank_approx (d : Dim) (L : ℕ) [NeZero L]
    {R m ℓ₀ : ℝ} (hR1 : 1 ≤ R) (hm : 0 < m) (hℓ₀ : 0 < ℓ₀) (hℓL : ℓ₀ * R < (L : ℝ) / 2)
    (x : Site d.toNat L)
    {M_cov : ℕ} (hM : 1 ≤ M_cov) :
    let W_0 := typicalWindowBox d L R ℓ₀ x
    ∃ B_cov : Matrix ↥W_0 (Fin d.toNat → Fin M_cov) ℂ,
      matTraceNorm (ballMat d L R m x W_0 - B_cov * B_covᴴ) ≤
        fermiDensity d m * (ℓ₀ + 1) ^ d.toNat * ((d.toNat : ℝ) * ℓ₀ * Real.sqrt m) /
          (M_cov : ℝ) := by
  intro W_0
  have hR : 0 < R := lt_of_lt_of_le one_pos hR1
  have hM_pos : (0 : ℝ) < (M_cov : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  let Δ : ℝ := 2 * Real.sqrt m / (M_cov : ℝ)
  have hΔ : 0 < Δ := div_pos (by positivity) hM_pos
  let cellSet : (Fin d.toNat → Fin M_cov) → Set (Mom d.toNat) := fun α =>
    {p : Mom d.toNat | ‖p‖ ^ 2 < m ∧
      ∀ j : Fin d.toNat,
        -Real.sqrt m + ((α j : ℕ) : ℝ) * Δ ≤ p j ∧
          p j < -Real.sqrt m + (((α j : ℕ) : ℝ) + 1) * Δ}
  have hcell_meas : ∀ α, MeasurableSet (cellSet α) := fun α => by
    have heq_set : cellSet α =
        {p : Mom d.toNat | ‖p‖ ^ 2 < m} ∩
          ⋂ (j : Fin d.toNat),
            {p : Mom d.toNat |
              -Real.sqrt m + ((α j : ℕ) : ℝ) * Δ ≤ p j ∧
                p j < -Real.sqrt m + (((α j : ℕ) : ℝ) + 1) * Δ} := by
      ext p; simp [cellSet]
    rw [heq_set]
    refine (measurableSet_lt (continuous_norm.measurable.pow_const 2) measurable_const).inter ?_
    have : Countable (Fin d.toNat) := Finite.to_countable
    refine MeasurableSet.iInter fun (j : Fin d.toNat) => ?_
    have hj : Measurable fun p : Mom d.toNat => p j :=
      (measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)
    exact (measurableSet_le measurable_const hj).inter (measurableSet_lt hj measurable_const)
  have hball_eq_ball : {p : Mom d.toNat | ‖p‖ ^ 2 < m} = Metric.ball (0 : Mom d.toNat) (Real.sqrt m) := by
    ext p
    dsimp
    rw [Metric.mem_ball, dist_zero_right]
    constructor
    · intro h; rw [← Real.sqrt_sq (norm_nonneg p)]; exact Real.sqrt_lt_sqrt (sq_nonneg _) h
    · intro h
      have hsq := pow_lt_pow_left₀ h (norm_nonneg p) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt hm.le] at hsq
  have hball_fin : HubbardPlane.momMeasure d.toNat {p : Mom d.toNat | ‖p‖ ^ 2 < m} ≠ ⊤ := by
    rw [hball_eq_ball]
    unfold HubbardPlane.momMeasure
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top MeasureTheory.measure_ball_lt_top.ne
  -- Partition of `{‖p‖^2 < m}` into `cellSet α`
  have hpart : ∀ p : Mom d.toNat, ‖p‖ ^ 2 < m →
      ∃! α : Fin d.toNat → Fin M_cov, p ∈ cellSet α := by
    intro p hp
    have hp_norm : ‖p‖ < Real.sqrt m := by
      have : p ∈ Metric.ball (0 : Mom d.toNat) (Real.sqrt m) := by rwa [← hball_eq_ball]
      simpa using this
    have hcoord_bd : ∀ j : Fin d.toNat, -Real.sqrt m ≤ p j ∧ p j < Real.sqrt m := fun j => by
      have habs : |p j| ≤ ‖p‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le p j
      have hlt : |p j| < Real.sqrt m := lt_of_le_of_lt habs hp_norm
      exact ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2⟩
    let α₀ : Fin d.toNat → Fin M_cov := fun j =>
      ⟨⌊(p j + Real.sqrt m) / Δ⌋₊, by
        have h1 : (p j + Real.sqrt m) / Δ < (M_cov : ℝ) := by
          rw [div_lt_iff₀ hΔ]
          have hmul : (M_cov : ℝ) * Δ = 2 * Real.sqrt m := by dsimp [Δ]; field_simp [hM_pos.ne']
          rw [hmul]; linarith [(hcoord_bd j).2]
        exact (Nat.floor_lt (div_nonneg (by linarith [(hcoord_bd j).1]) hΔ.le)).mpr h1⟩
    refine ⟨α₀, ⟨hp, fun j => ?_⟩, fun α hα => ?_⟩
    · have hnn : 0 ≤ (p j + Real.sqrt m) / Δ := div_nonneg (by linarith [(hcoord_bd j).1]) hΔ.le
      have hlo := (le_div_iff₀ hΔ).mp (Nat.floor_le hnn)
      have hhi := (div_lt_iff₀ hΔ).mp (Nat.lt_floor_add_one ((p j + Real.sqrt m) / Δ))
      exact ⟨by linarith, by linarith⟩
    · funext j; apply Fin.ext
      have hnn : 0 ≤ (p j + Real.sqrt m) / Δ := div_nonneg (by linarith [(hcoord_bd j).1]) hΔ.le
      have hj := hα.2 j
      have h1 : ((α j : ℕ) : ℝ) ≤ (p j + Real.sqrt m) / Δ :=
        (le_div_iff₀ hΔ).mpr (by linarith [hj.1])
      have h2 : (p j + Real.sqrt m) / Δ < ((α j : ℕ) : ℝ) + 1 :=
        (div_lt_iff₀ hΔ).mpr (by linarith [hj.2])
      exact ((Nat.floor_eq_iff hnn).mpr ⟨h1, h2⟩).symm
  let p_c : (Fin d.toNat → Fin M_cov) → Mom d.toNat := fun α =>
    WithLp.toLp 2 fun j => -Real.sqrt m + (((α j : ℕ) : ℝ) + 1 / 2) * Δ
  let w_c : (Fin d.toNat → Fin M_cov) → ℝ := fun α =>
    (HubbardPlane.momMeasure d.toNat).real (cellSet α)
  let u_y : ↥W_0 → Fin d.toNat → ℝ := fun y j =>
    (windowCoord (y.1 j - x j) : ℝ) / R
  have hu_bd : ∀ (y : ↥W_0) (j : Fin d.toNat), |u_y y j| ≤ ℓ₀ / 2 := by
    intro y j
    have hy := (Finset.mem_filter.mp y.2).2 j
    dsimp only [u_y]
    rw [abs_div, abs_of_pos hR, div_le_iff₀ hR, abs_le]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  let e_vec : Mom d.toNat → ↥W_0 → ℂ := fun p y =>
    (((Real.sqrt (R ^ d.toNat) : ℝ)⁻¹ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * u_y y j : ℝ) : ℂ))
  let B_cov : Matrix ↥W_0 (Fin d.toNat → Fin M_cov) ℂ :=
    Matrix.of fun y α => ((Real.sqrt (w_c α) : ℝ) : ℂ) * e_vec (p_c α) y
  refine ⟨B_cov, ?_⟩
  let E_mat := ballMat d L R m x W_0 - B_cov * B_covᴴ
  have hBB_entry : ∀ y₁ y₂ : ↥W_0,
      (B_cov * B_covᴴ) y₁ y₂ =
        ∑ α : Fin d.toNat → Fin M_cov, (w_c α : ℂ) * (e_vec (p_c α) y₁ * star (e_vec (p_c α) y₂)) := by
    intro y₁ y₂
    simp only [Matrix.mul_apply, B_cov, Matrix.of_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hw_nn : 0 ≤ w_c α := MeasureTheory.measureReal_nonneg
    rw [star_mul, RCLike.star_def, Complex.conj_ofReal, ← RCLike.star_def]
    have hsq : ((Real.sqrt (w_c α) : ℝ) : ℂ) * ((Real.sqrt (w_c α) : ℝ) : ℂ) = (w_c α : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hw_nn]
    linear_combination e_vec (p_c α) y₁ * star (e_vec (p_c α) y₂) * hsq
  have he_prod : ∀ (p : Mom d.toNat) (y₁ y₂ : ↥W_0),
      e_vec p y₁ * star (e_vec p y₂) =
        ((R ^ d.toNat : ℝ) : ℂ)⁻¹ *
          Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j *
            (((windowCoord (y₁.1 j - x j) - windowCoord (y₂.1 j - x j) : ℤ) : ℝ) / R) : ℝ) : ℂ)) := by
    intro p y₁ y₂
    dsimp only [e_vec, u_y]
    rw [star_mul, RCLike.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
      map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hRpow : (((Real.sqrt (R ^ d.toNat) : ℝ)⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (R ^ d.toNat) : ℝ)⁻¹ : ℝ) : ℂ) = ((R ^ d.toNat : ℝ) : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_inv]
      congr 1
      rw [← mul_inv, Real.mul_self_sqrt (pow_nonneg hR.le _)]
    have hcomm : ∀ (r e₁ e₂ : ℂ), r * e₁ * (e₂ * r) = (r * r) * (e₁ * e₂) :=
      fun _ _ _ => by ring
    rw [hcomm, hRpow, ← Complex.exp_add]
    congr 2
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hEh : E_mat.IsHermitian := by
    have hBh : (ballMat d L R m x W_0).IsHermitian := by
      ext y₁ y₂
      simp only [Matrix.conjTranspose_apply, ballMat, Matrix.of_apply]
      unfold fermiKernel
      rw [star_mul, RCLike.star_def, Complex.conj_inv, Complex.conj_ofReal, mul_comm,
        ← integral_conj]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      split_ifs with hp
      · rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
        congr 1; push_cast
        rw [neg_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      · exact map_zero _
    have hBBh : (B_cov * B_covᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    exact hBh.sub hBBh
  obtain ⟨U, hUh, hU2, hUtr⟩ := exists_herm_sign_unitary hEh
  rw [← hUtr]
  -- Express `(U * E_mat).trace` as `∑ α, ∫ p in cellSet α, ...`
  let φ_p : Mom d.toNat → ℂ := fun p => star (e_vec p) ⬝ᵥ (U *ᵥ e_vec p)
  have hφ_meas : AEStronglyMeasurable φ_p (HubbardPlane.momMeasure d.toNat) := by
    refine (Continuous.aestronglyMeasurable ?_)
    unfold φ_p
    refine continuous_finsetSum _ fun y₁ _ => ?_
    refine (Continuous.star ?_).mul (continuous_finsetSum _ fun y₂ _ => continuous_const.mul ?_)
    · dsimp only [e_vec]
      refine continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun j _ => ?_))))
      exact ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).mul continuous_const
    · dsimp only [e_vec]
      refine continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun j _ => ?_))))
      exact ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).mul continuous_const
  have he_norm_sq : ∀ p : Mom d.toNat,
      ∑ y : ↥W_0, ‖e_vec p y‖ ^ 2 ≤ (ℓ₀ + 1) ^ d.toNat := by
    intro p
    have hterm : ∀ y : ↥W_0, ‖e_vec p y‖ ^ 2 = (R ^ d.toNat)⁻¹ := fun y => by
      dsimp only [e_vec]
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
        Real.sq_sqrt (pow_nonneg hR.le _)]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hcard := (typicalWindowBox_card_bounds d L hR hℓ₀ hℓL).2
    rw [typicalWindowBox_card_eq_zero d L R ℓ₀ x]
    calc ((typicalWindowBox d L R ℓ₀ 0).card : ℝ) * (R ^ d.toNat)⁻¹
        ≤ (ℓ₀ * R + 1) ^ d.toNat * (R ^ d.toNat)⁻¹ :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ ((ℓ₀ + 1) * R) ^ d.toNat * (R ^ d.toNat)⁻¹ := by
          refine mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
      _ = (ℓ₀ + 1) ^ d.toNat := by
          rw [mul_pow, mul_inv_cancel_right₀ (pow_ne_zero _ hR.ne')]
  have he_diff_sq : ∀ (α : Fin d.toNat → Fin M_cov) (p : Mom d.toNat),
      p ∈ cellSet α →
      ∑ y : ↥W_0, ‖e_vec p y - e_vec (p_c α) y‖ ^ 2 ≤
        (ℓ₀ + 1) ^ d.toNat * ((d.toNat : ℝ) * (ℓ₀ / 2) * (Real.sqrt m / (M_cov : ℝ))) ^ 2 := by
    intro α p hp
    have hterm : ∀ y : ↥W_0,
        ‖e_vec p y - e_vec (p_c α) y‖ ^ 2 ≤
          (R ^ d.toNat)⁻¹ * ((d.toNat : ℝ) * (ℓ₀ / 2) * (Real.sqrt m / (M_cov : ℝ))) ^ 2 := by
      intro y
      dsimp only [e_vec]
      rw [← mul_sub, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
        Real.sq_sqrt (pow_nonneg hR.le _)]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (by positivity)
      let θ₁ : ℝ := ∑ j : Fin d.toNat, p j * u_y y j
      let θ₂ : ℝ := ∑ j : Fin d.toNat, p_c α j * u_y y j
      have hexp_sub : ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ ≤
          |θ₁ - θ₂| := by
        have h1 : Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ)) =
            Complex.exp (Complex.I * (θ₂ : ℂ)) *
              (Complex.exp (Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ)) - 1) := by
          rw [mul_sub, mul_one, ← Complex.exp_add]
          congr 2; push_cast; ring
        rw [h1, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
        simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ₁ - θ₂)
      refine hexp_sub.trans ?_
      have hθ : θ₁ - θ₂ = ∑ j : Fin d.toNat, (p j - p_c α j) * u_y y j := by
        dsimp only [θ₁, θ₂]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hθ]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j : Fin d.toNat, |(p j - p_c α j) * u_y y j|
          ≤ ∑ _j : Fin d.toNat, (Real.sqrt m / (M_cov : ℝ)) * (ℓ₀ / 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            have hpj : |p j - p_c α j| ≤ Real.sqrt m / (M_cov : ℝ) := by
              have hbd := hp.2 j
              have hpc : p_c α j = -Real.sqrt m + (((α j : ℕ) : ℝ) + 1 / 2) * Δ := rfl
              have hΔ2 : Δ / 2 = Real.sqrt m / (M_cov : ℝ) := by dsimp [Δ]; ring
              rw [hpc, abs_le, ← hΔ2]
              exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩
            exact mul_le_mul hpj (hu_bd y j) (abs_nonneg _) (by positivity)
        _ = (d.toNat : ℝ) * (ℓ₀ / 2) * (Real.sqrt m / (M_cov : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    calc ∑ y : ↥W_0, ‖e_vec p y - e_vec (p_c α) y‖ ^ 2
        ≤ ∑ _y : ↥W_0, (R ^ d.toNat)⁻¹ *
            ((d.toNat : ℝ) * (ℓ₀ / 2) * (Real.sqrt m / (M_cov : ℝ))) ^ 2 :=
          Finset.sum_le_sum fun y _ => hterm y
      _ = ((W_0.card : ℝ) * (R ^ d.toNat)⁻¹) *
            ((d.toNat : ℝ) * (ℓ₀ / 2) * (Real.sqrt m / (M_cov : ℝ))) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
      _ ≤ (ℓ₀ + 1) ^ d.toNat *
            ((d.toNat : ℝ) * (ℓ₀ / 2) * (Real.sqrt m / (M_cov : ℝ))) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hcard := (typicalWindowBox_card_bounds d L hR hℓ₀ hℓL).2
          rw [typicalWindowBox_card_eq_zero d L R ℓ₀ x]
          calc ((typicalWindowBox d L R ℓ₀ 0).card : ℝ) * (R ^ d.toNat)⁻¹
              ≤ ((ℓ₀ + 1) * R) ^ d.toNat * (R ^ d.toNat)⁻¹ :=
                mul_le_mul_of_nonneg_right
                  (hcard.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)) (by positivity)
            _ = (ℓ₀ + 1) ^ d.toNat := by
                rw [mul_pow, mul_inv_cancel_right₀ (pow_ne_zero _ hR.ne')]
  have hU_isom : ∀ v : ↥W_0 → ℂ, ∑ y : ↥W_0, ‖(U *ᵥ v) y‖ ^ 2 = ∑ y : ↥W_0, ‖v y‖ ^ 2 := by
    intro v
    have h1 : ∀ w : ↥W_0 → ℂ, ∑ y : ↥W_0, ‖w y‖ ^ 2 = (star w ⬝ᵥ w).re := fun w => by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h1, h1]
    congr 1
    rw [Matrix.star_mulVec, hUh, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU2,
      Matrix.vecMul_one]
  have hφ_diff_le : ∀ (α : Fin d.toNat → Fin M_cov) (p : Mom d.toNat),
      p ∈ cellSet α →
      (φ_p p - φ_p (p_c α)).re ≤
        (ℓ₀ + 1) ^ d.toNat * ((d.toNat : ℝ) * ℓ₀ * Real.sqrt m) / (M_cov : ℝ) := by
    intro α p hp
    have hsplit : φ_p p - φ_p (p_c α) =
        star (e_vec p - e_vec (p_c α)) ⬝ᵥ (U *ᵥ e_vec p) +
          star (e_vec (p_c α)) ⬝ᵥ (U *ᵥ (e_vec p - e_vec (p_c α))) := by
      dsimp only [φ_p]
      simp only [Matrix.mulVec_sub, star_sub, dotProduct_sub, sub_dotProduct]
      abel
    have hcs_dot : ∀ a b : ↥W_0 → ℂ,
        ‖star a ⬝ᵥ b‖ ≤ Real.sqrt (∑ y : ↥W_0, ‖a y‖ ^ 2) * Real.sqrt (∑ y : ↥W_0, ‖b y‖ ^ 2) := by
      intro a b
      have h1 : ‖star a ⬝ᵥ b‖ ≤ ∑ y : ↥W_0, ‖a y‖ * ‖b y‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [norm_mul, Pi.star_apply, norm_star]
      have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun y : ↥W_0 => ‖a y‖)
        (fun y : ↥W_0 => ‖b y‖)
      exact h1.trans h2
    have hnorm_le : ‖φ_p p - φ_p (p_c α)‖ ≤
        2 * Real.sqrt ((ℓ₀ + 1) ^ d.toNat) *
          (Real.sqrt ((ℓ₀ + 1) ^ d.toNat) *
            ((d.toNat : ℝ) * (ℓ₀ / 2) * (Real.sqrt m / (M_cov : ℝ)))) := by
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      have hu_ep : ∑ y : ↥W_0, ‖(U *ᵥ e_vec p) y‖ ^ 2 ≤ (ℓ₀ + 1) ^ d.toNat := by
        rw [hU_isom]; exact he_norm_sq p
      have hu_ed : ∑ y : ↥W_0, ‖(U *ᵥ (e_vec p - e_vec (p_c α))) y‖ ^ 2 ≤
          (ℓ₀ + 1) ^ d.toNat * ((d.toNat : ℝ) * (ℓ₀ / 2) * (Real.sqrt m / (M_cov : ℝ))) ^ 2 := by
        rw [hU_isom]; exact he_diff_sq α p hp
      have hb1 : ‖star (e_vec p - e_vec (p_c α)) ⬝ᵥ (U *ᵥ e_vec p)‖ ≤
          Real.sqrt ((ℓ₀ + 1) ^ d.toNat *
            ((d.toNat : ℝ) * (ℓ₀ / 2) * (Real.sqrt m / (M_cov : ℝ))) ^ 2) *
            Real.sqrt ((ℓ₀ + 1) ^ d.toNat) :=
        (hcs_dot (e_vec p - e_vec (p_c α)) (U *ᵥ e_vec p)).trans
          (mul_le_mul (Real.sqrt_le_sqrt (he_diff_sq α p hp)) (Real.sqrt_le_sqrt hu_ep)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hb2 : ‖star (e_vec (p_c α)) ⬝ᵥ (U *ᵥ (e_vec p - e_vec (p_c α)))‖ ≤
          Real.sqrt ((ℓ₀ + 1) ^ d.toNat) *
            Real.sqrt ((ℓ₀ + 1) ^ d.toNat *
              ((d.toNat : ℝ) * (ℓ₀ / 2) * (Real.sqrt m / (M_cov : ℝ))) ^ 2) :=
        (hcs_dot (e_vec (p_c α)) (U *ᵥ (e_vec p - e_vec (p_c α)))).trans
          (mul_le_mul (Real.sqrt_le_sqrt (he_norm_sq (p_c α))) (Real.sqrt_le_sqrt hu_ed)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hsq_r : Real.sqrt ((ℓ₀ + 1) ^ d.toNat *
            ((d.toNat : ℝ) * (ℓ₀ / 2) * (Real.sqrt m / (M_cov : ℝ))) ^ 2) =
          Real.sqrt ((ℓ₀ + 1) ^ d.toNat) *
            ((d.toNat : ℝ) * (ℓ₀ / 2) * (Real.sqrt m / (M_cov : ℝ))) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      rw [hsq_r] at hb1 hb2
      linarith
    refine (Complex.re_le_norm _).trans (hnorm_le.trans (le_of_eq ?_))
    have hsq1 : Real.sqrt ((ℓ₀ + 1) ^ d.toNat) * Real.sqrt ((ℓ₀ + 1) ^ d.toNat) =
        (ℓ₀ + 1) ^ d.toNat := Real.mul_self_sqrt (by positivity)
    calc 2 * Real.sqrt ((ℓ₀ + 1) ^ d.toNat) *
            (Real.sqrt ((ℓ₀ + 1) ^ d.toNat) *
              ((d.toNat : ℝ) * (ℓ₀ / 2) * (Real.sqrt m / (M_cov : ℝ))))
        = (Real.sqrt ((ℓ₀ + 1) ^ d.toNat) * Real.sqrt ((ℓ₀ + 1) ^ d.toNat)) *
            (2 * ((d.toNat : ℝ) * (ℓ₀ / 2) * (Real.sqrt m / (M_cov : ℝ)))) := by ring
      _ = (ℓ₀ + 1) ^ d.toNat * ((d.toNat : ℝ) * ℓ₀ * Real.sqrt m) / (M_cov : ℝ) := by
          rw [hsq1]; ring
  have hφ_bd : ∀ p : Mom d.toNat, ‖φ_p p‖ ≤ (ℓ₀ + 1) ^ d.toNat := fun p => by
    dsimp only [φ_p]
    have h1 : ‖star (e_vec p) ⬝ᵥ (U *ᵥ e_vec p)‖ ≤
        ∑ y : ↥W_0, ‖e_vec p y‖ * ‖(U *ᵥ e_vec p) y‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => by
        rw [norm_mul, Pi.star_apply, norm_star])
    refine h1.trans ((Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _).trans ?_)
    rw [hU_isom]
    calc Real.sqrt (∑ x : ↥W_0, ‖e_vec p x‖ ^ 2) * Real.sqrt (∑ y : ↥W_0, ‖e_vec p y‖ ^ 2)
        ≤ Real.sqrt ((ℓ₀ + 1) ^ d.toNat) * Real.sqrt ((ℓ₀ + 1) ^ d.toNat) :=
          mul_le_mul (Real.sqrt_le_sqrt (he_norm_sq p)) (Real.sqrt_le_sqrt (he_norm_sq p))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = (ℓ₀ + 1) ^ d.toNat := Real.mul_self_sqrt (by positivity)
  have hφ_int_ball : IntegrableOn φ_p {p : Mom d.toNat | ‖p‖ ^ 2 < m}
      (HubbardPlane.momMeasure d.toNat) := by
    refine Integrable.mono'
      (integrableOn_const (C := (ℓ₀ + 1) ^ d.toNat) hball_fin)
      hφ_meas.restrict
      (Filter.Eventually.of_forall fun p => hφ_bd p)
  have hφ_int_cell : ∀ α, IntegrableOn φ_p (cellSet α) (HubbardPlane.momMeasure d.toNat) :=
    fun α => hφ_int_ball.mono_set (fun _ hp => hp.1)
  -- Match `(U * ballMat).trace` with `∫ p in {‖p‖^2 < m}, φ_p p`
  have htr_ball : (U * ballMat d L R m x W_0).trace =
      ∫ p in {p : Mom d.toNat | ‖p‖ ^ 2 < m}, φ_p p ∂(HubbardPlane.momMeasure d.toNat) := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    have hentry : ∀ y₁ y₂ : ↥W_0,
        U y₁ y₂ * (ballMat d L R m x W_0) y₂ y₁ =
          ∫ p in {p : Mom d.toNat | ‖p‖ ^ 2 < m},
            U y₁ y₂ * (e_vec p y₂ * star (e_vec p y₁)) ∂(HubbardPlane.momMeasure d.toNat) := by
      intro y₁ y₂
      simp only [ballMat, Matrix.of_apply, he_prod, ← mul_assoc]
      rw [integral_const_mul]
      congr 1
      unfold fermiKernel
      rw [← integral_indicator (measurableSet_lt (continuous_norm.measurable.pow_const 2) measurable_const)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      by_cases hp : ‖p‖ ^ 2 < m
      · have hmem : p ∈ {q : Mom d.toNat | ‖q‖ ^ 2 < m} := hp
        rw [Set.indicator_of_mem hmem]; dsimp only; rw [ite_eq_left hp]
      · have hnot : p ∉ {q : Mom d.toNat | ‖q‖ ^ 2 < m} := hp
        rw [Set.indicator_of_notMem hnot]; dsimp only; rw [ite_eq_right hp]
    simp_rw [hentry]
    have hint_pair : ∀ y₁ y₂ : ↥W_0,
        IntegrableOn (fun p => U y₁ y₂ * (e_vec p y₂ * star (e_vec p y₁)))
          {p : Mom d.toNat | ‖p‖ ^ 2 < m} (HubbardPlane.momMeasure d.toNat) := by
      intro y₁ y₂
      refine Integrable.const_mul ?_ _
      refine Integrable.mono'
        (integrableOn_const (C := (R ^ d.toNat)⁻¹) hball_fin)
        ?_
        (Filter.Eventually.of_forall fun p => by
          rw [he_prod, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
            norm_inv, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hR.le _)])
      refine Continuous.aestronglyMeasurable ?_
      dsimp only [e_vec]
      exact (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun j _ =>
          ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).mul continuous_const))))).mul
        (Continuous.star (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun j _ =>
            ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).mul continuous_const))))))
    have h1 : ∀ y₁ : ↥W_0,
        (∑ y₂ : ↥W_0, ∫ p in {p : Mom d.toNat | ‖p‖ ^ 2 < m},
          U y₁ y₂ * (e_vec p y₂ * star (e_vec p y₁)) ∂(HubbardPlane.momMeasure d.toNat)) =
        ∫ p in {p : Mom d.toNat | ‖p‖ ^ 2 < m},
          ∑ y₂ : ↥W_0, U y₁ y₂ * (e_vec p y₂ * star (e_vec p y₁))
          ∂(HubbardPlane.momMeasure d.toNat) := fun y₁ =>
      (integral_finsetSum _ fun y₂ _ => hint_pair y₁ y₂).symm
    simp_rw [h1]
    rw [← integral_finsetSum _ fun y₁ _ => integrable_finsetSum _ fun y₂ _ => hint_pair y₁ y₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [φ_p, dotProduct, Matrix.mulVec, Pi.star_apply]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ _ => by ring
  have htr_cov : (U * (B_cov * B_covᴴ)).trace =
      ∑ α : Fin d.toNat → Fin M_cov, (w_c α : ℂ) * φ_p (p_c α) := by
    have hcyc : (U * (B_cov * B_covᴴ)).trace = (B_covᴴ * (U * B_cov)).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    rw [hcyc, Matrix.trace]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, B_cov,
      Matrix.of_apply, φ_p, dotProduct, Matrix.mulVec, Pi.star_apply]
    have hw_nn : 0 ≤ w_c α := MeasureTheory.measureReal_nonneg
    have hsq : ((Real.sqrt (w_c α) : ℝ) : ℂ) * ((Real.sqrt (w_c α) : ℝ) : ℂ) = (w_c α : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hw_nn]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [star_mul, RCLike.star_def, Complex.conj_ofReal, ← RCLike.star_def,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ _ =>
      by linear_combination star (e_vec (p_c α) y₁) * (U y₁ y₂ * e_vec (p_c α) y₂) * hsq
  -- Decompose `{‖p‖^2 < m}` integral into `∑ α, ∫ p in cellSet α, ...`
  have hind_part : ∀ (E_fn : Mom d.toNat → ℂ),
      ({p : Mom d.toNat | ‖p‖ ^ 2 < m}).indicator E_fn =
        fun p => ∑ α : Fin d.toNat → Fin M_cov, (cellSet α).indicator E_fn p := by
    intro E_fn; funext p
    by_cases hp : ‖p‖ ^ 2 < m
    · have hmem : p ∈ {q : Mom d.toNat | ‖q‖ ^ 2 < m} := hp
      rw [Set.indicator_of_mem hmem]
      obtain ⟨α₀, hα₀, huniq⟩ := hpart p hp
      rw [Finset.sum_eq_single α₀]
      · exact (Set.indicator_of_mem hα₀ E_fn).symm
      · intro α _ hne
        exact Set.indicator_of_notMem (fun h => hne (huniq α h)) E_fn
      · intro h; exact absurd (Finset.mem_univ α₀) h
    · have hnot : p ∉ {q : Mom d.toNat | ‖q‖ ^ 2 < m} := hp
      rw [Set.indicator_of_notMem hnot]
      refine (Finset.sum_eq_zero fun α _ => ?_).symm
      exact Set.indicator_of_notMem (fun h => hp h.1) E_fn
  have hball_sum_int :
      (∫ p in {p : Mom d.toNat | ‖p‖ ^ 2 < m}, φ_p p ∂(HubbardPlane.momMeasure d.toNat)) =
      ∑ α : Fin d.toNat → Fin M_cov,
        ∫ p in cellSet α, φ_p p ∂(HubbardPlane.momMeasure d.toNat) := by
    rw [← integral_indicator (measurableSet_lt (continuous_norm.measurable.pow_const 2) measurable_const),
      hind_part φ_p,
      integral_finsetSum _ fun α _ => (hφ_int_cell α).integrable_indicator (hcell_meas α)]
    refine Finset.sum_congr rfl fun α _ => integral_indicator (hcell_meas α)
  have hw_sum : ∑ α : Fin d.toNat → Fin M_cov, w_c α = fermiDensity d m := by
    have h1 : (∫ _p in {p : Mom d.toNat | ‖p‖ ^ 2 < m}, (1 : ℂ) ∂(HubbardPlane.momMeasure d.toNat)) =
        ∑ α : Fin d.toNat → Fin M_cov,
          ∫ _p in cellSet α, (1 : ℂ) ∂(HubbardPlane.momMeasure d.toNat) := by
      rw [← integral_indicator (measurableSet_lt (continuous_norm.measurable.pow_const 2) measurable_const),
        hind_part (fun _ => (1 : ℂ)),
        integral_finsetSum _ fun α _ =>
          ((integrableOn_const hball_fin).mono_set (fun _ hp => hp.1)).integrable_indicator
            (hcell_meas α)]
      refine Finset.sum_congr rfl fun α _ => integral_indicator (hcell_meas α)
    have hL : (∫ _p in {p : Mom d.toNat | ‖p‖ ^ 2 < m}, (1 : ℂ) ∂(HubbardPlane.momMeasure d.toNat)) =
        fermiKernel d m 0 := by
      unfold fermiKernel
      rw [← integral_indicator (measurableSet_lt (continuous_norm.measurable.pow_const 2) measurable_const)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      by_cases hp : ‖p‖ ^ 2 < m
      · have hmem : p ∈ {q : Mom d.toNat | ‖q‖ ^ 2 < m} := hp
        rw [Set.indicator_of_mem hmem]; dsimp only; rw [ite_eq_left hp]; simp
      · have hnot : p ∉ {q : Mom d.toNat | ‖q‖ ^ 2 < m} := hp
        rw [Set.indicator_of_notMem hnot]; dsimp only; rw [ite_eq_right hp]
    rw [hL, fermiKernel_zero_eq d hm] at h1
    have hR_sum : (∑ α : Fin d.toNat → Fin M_cov,
          ∫ _p in cellSet α, (1 : ℂ) ∂(HubbardPlane.momMeasure d.toNat)) =
        ((∑ α : Fin d.toNat → Fin M_cov, w_c α : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [setIntegral_const, Complex.real_smul, mul_one]
    rw [hR_sum] at h1
    exact (Complex.ofReal_inj.mp h1).symm
  dsimp only [E_mat]
  rw [mul_sub, Matrix.trace_sub, htr_ball, htr_cov, hball_sum_int, ← Finset.sum_sub_distrib,
    Complex.re_sum]
  let B_lip : ℝ := (ℓ₀ + 1) ^ d.toNat * ((d.toNat : ℝ) * ℓ₀ * Real.sqrt m) / (M_cov : ℝ)
  have hcell_bound : ∀ α : Fin d.toNat → Fin M_cov,
      ((∫ p in cellSet α, φ_p p ∂(HubbardPlane.momMeasure d.toNat)) -
        (w_c α : ℂ) * φ_p (p_c α)).re ≤ w_c α * B_lip := by
    intro α
    have hcell_fin : HubbardPlane.momMeasure d.toNat (cellSet α) ≠ ⊤ :=
      ne_top_of_le_ne_top hball_fin (MeasureTheory.measure_mono (fun _ hp => hp.1))
    have hc_int : IntegrableOn (fun _ => φ_p (p_c α)) (cellSet α)
        (HubbardPlane.momMeasure d.toNat) := integrableOn_const hcell_fin
    have hconst_eq : (w_c α : ℂ) * φ_p (p_c α) =
        ∫ _p in cellSet α, φ_p (p_c α) ∂(HubbardPlane.momMeasure d.toNat) := by
      rw [setIntegral_const, Complex.real_smul]
    rw [hconst_eq, ← integral_sub (hφ_int_cell α) hc_int]
    have hdiff_int : IntegrableOn (fun p => φ_p p - φ_p (p_c α)) (cellSet α)
        (HubbardPlane.momMeasure d.toNat) := (hφ_int_cell α).sub hc_int
    have hre : ((∫ p in cellSet α, (φ_p p - φ_p (p_c α)) ∂(HubbardPlane.momMeasure d.toNat))).re =
        ∫ p in cellSet α, (φ_p p - φ_p (p_c α)).re ∂(HubbardPlane.momMeasure d.toNat) :=
      (Complex.reCLM.integral_comp_comm hdiff_int).symm
    rw [hre]
    have hmono : ∫ p in cellSet α, (φ_p p - φ_p (p_c α)).re ∂(HubbardPlane.momMeasure d.toNat) ≤
        ∫ _p in cellSet α, B_lip ∂(HubbardPlane.momMeasure d.toNat) := by
      refine MeasureTheory.setIntegral_mono_on (Complex.reCLM.integrable_comp hdiff_int)
        (integrableOn_const hcell_fin) (hcell_meas α) fun p hp => hφ_diff_le α p hp
    rw [setIntegral_const, smul_eq_mul] at hmono
    exact hmono
  calc ∑ α : Fin d.toNat → Fin M_cov,
          ((∫ p in cellSet α, φ_p p ∂(HubbardPlane.momMeasure d.toNat)) -
            (w_c α : ℂ) * φ_p (p_c α)).re
      ≤ ∑ α : Fin d.toNat → Fin M_cov, w_c α * B_lip :=
        Finset.sum_le_sum fun α _ => hcell_bound α
    _ = (∑ α : Fin d.toNat → Fin M_cov, w_c α) * B_lip := (Finset.sum_mul _ _ _).symm
    _ = fermiDensity d m * (ℓ₀ + 1) ^ d.toNat * ((d.toNat : ℝ) * ℓ₀ * Real.sqrt m) /
          (M_cov : ℝ) := by
        rw [hw_sum]; dsimp only [B_lip]; ring

lemma hasSum_fermiLatKernel_sq_aux (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ) :
    HasSum (fun z : Fin d.toNat → ℤ =>
      ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ z‖ ^ 2) (fermiRho d n₀ s₀ μ) := by
  have hvol_eq : (volume : Measure (TorMom d.toNat)) =
      Measure.pi (fun _ : Fin d.toNat => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
    have h1 : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
    change Measure.pi (fun _ : Fin d.toNat => (volume : Measure UnitAddCircle)) = _
    rw [h1]
  let μH : Measure (TorMom d.toNat) :=
    Measure.pi (fun _ : Fin d.toNat => (AddCircle.haarAddCircle : Measure UnitAddCircle))
  have : IsProbabilityMeasure μH := by
    change IsProbabilityMeasure
      (Measure.pi fun _ : Fin d.toNat => (AddCircle.haarAddCircle : Measure UnitAddCircle))
    infer_instance
  have hw_cont : Continuous (multiW d n₀ s₀) := by
    unfold multiW scaleAvg
    refine continuous_finsetSum _ fun a _ => continuous_const.mul <|
      continuous_finsetSum _ fun i _ => continuous_const.mul <|
        continuous_finsetSum _ fun s _ => ?_
    exact ((((UnitAddTorus.mFourier (Pi.single a (s : ℤ))).continuous).sub
      continuous_const).norm.pow 2).div_const _
  have hF_meas : Measurable (fermiInd d n₀ s₀ μ) := by
    unfold fermiInd
    exact Measurable.ite (isOpen_lt hw_cont continuous_const).measurableSet
      measurable_const measurable_const
  let f : TorMom d.toNat → ℂ := fun p => ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)
  have hf_lp : MemLp f 2 μH := by
    refine MemLp.of_bound
      (Complex.continuous_ofReal.measurable.comp hF_meas).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => ?_)
    dsimp [f]; unfold fermiInd; split_ifs <;> simp
  let fLp : Lp ℂ 2 μH := hf_lp.toLp f
  have hparseval := UnitAddTorus.hasSum_sq_mFourierCoeff fLp
  have hcoeff : ∀ n : Fin d.toNat → ℤ,
      UnitAddTorus.mFourierCoeff fLp n = HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (-n) := by
    intro n
    unfold UnitAddTorus.mFourierCoeff HubbardFerro.Excess.fermiLatKernel
    rw [hvol_eq]
    refine integral_congr_ae ?_
    filter_upwards [hf_lp.coeFn_toLp] with p hp
    rw [hp, smul_eq_mul]
  have hint_eq : (∫ t : TorMom d.toNat, ‖fLp t‖ ^ 2 ∂μH) = fermiRho d n₀ s₀ μ := by
    unfold fermiRho
    rw [hvol_eq]
    refine integral_congr_ae ?_
    filter_upwards [hf_lp.coeFn_toLp] with p hp
    rw [hp]; dsimp [f]; unfold fermiInd; split_ifs <;> simp
  simp_rw [hcoeff] at hparseval
  change HasSum (fun i : Fin d.toNat → ℤ =>
    ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (-i)‖ ^ 2)
    (∫ t : TorMom d.toNat, ‖fLp t‖ ^ 2 ∂μH) at hparseval
  rw [hint_eq] at hparseval
  exact (Equiv.neg (Fin d.toNat → ℤ)).hasSum_iff.mp hparseval

/-! ### Local CAR algebra identities for gauge-rotated and mode-selected Fock states -/

lemma orbSign_sq_aux {ι : Type*} [Fintype ι] [DecidableEq ι] (k i : ι) :
    orbSign k i * orbSign k i = 1 := by
  unfold orbSign; split_ifs <;> norm_num

lemma orbSign_mul_symm_aux {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    orbSign i j * orbSign j i = -1 := by
  unfold orbSign
  have hne : Fintype.equivFin ι i ≠ Fintype.equivFin ι j :=
    fun h => hij ((Fintype.equivFin ι).injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le)]; norm_num
  · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_left h]; norm_num

lemma orbSign_add_symm_aux {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    orbSign i j + orbSign j i = 0 := by
  unfold orbSign
  have hne : Fintype.equivFin ι i ≠ Fintype.equivFin ι j :=
    fun h => hij ((Fintype.equivFin ι).injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le)]; norm_num
  · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_left h]; norm_num

lemma jwSign_sq_aux {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (S : Finset ι) :
    jwSign i S * jwSign i S = 1 := by
  unfold jwSign; rw [← Finset.prod_mul_distrib]; simp [orbSign_sq_aux]

lemma jwSign_insert_aux {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ι} {S : Finset ι}
    (hk : k ∉ S) (i : ι) :
    jwSign i (insert k S) = orbSign k i * jwSign i S := by
  unfold jwSign; exact Finset.prod_insert hk

lemma create_apply_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (ψ : Fock ι) (S : Finset ι) :
    create i ψ S = if i ∈ S then (jwSign i (S.erase i) : ℂ) * ψ (S.erase i) else 0 := by
  have h1 : ⟪EuclideanSpace.single S (1 : ℂ), create i ψ⟫_ℂ = create i ψ S := by
    simp [EuclideanSpace.inner_single_left]
  rw [← h1, create, LinearMap.adjoint_inner_right, PiLp.inner_apply]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, Finset.sum_eq_single (S.erase i)]
    · have hnot : i ∉ S.erase i := Finset.notMem_erase i S
      change ⟪if i ∈ S.erase i then 0 else (jwSign i (S.erase i) : ℂ) *
        (EuclideanSpace.single S (1 : ℂ) : Fock ι) (insert i (S.erase i)), ψ (S.erase i)⟫_ℂ = _
      rw [ite_eq_right hnot, Finset.insert_erase hi]
      have hs : (EuclideanSpace.single S (1 : ℂ) : Fock ι) S = 1 := by simp
      rw [hs, mul_one, RCLike.inner_apply, mul_comm]
      have hconj : conj (jwSign i (S.erase i) : ℂ) = (jwSign i (S.erase i) : ℂ) :=
        Complex.conj_ofReal (jwSign i (S.erase i))
      rw [hconj]
    · intro T _ hne
      change ⟪if i ∈ T then 0 else (jwSign i T : ℂ) *
        (EuclideanSpace.single S (1 : ℂ) : Fock ι) (insert i T), ψ T⟫_ℂ = 0
      by_cases hiT : i ∈ T
      · simp [hiT]
      · rw [ite_eq_right hiT]
        have hne' : insert i T ≠ S := fun heq => hne (by rw [← heq, Finset.erase_insert hiT])
        have h0 : (EuclideanSpace.single S (1 : ℂ) : Fock ι) (insert i T) = 0 := by simp [hne']
        rw [h0, mul_zero, inner_zero_left]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun T _ => ?_
    change ⟪if i ∈ T then 0 else (jwSign i T : ℂ) *
      (EuclideanSpace.single S (1 : ℂ) : Fock ι) (insert i T), ψ T⟫_ℂ = 0
    by_cases hiT : i ∈ T
    · simp [hiT]
    · rw [ite_eq_right hiT]
      have hne' : insert i T ≠ S := fun heq => hi (heq ▸ Finset.mem_insert_self i T)
      have h0 : (EuclideanSpace.single S (1 : ℂ) : Fock ι) (insert i T) = 0 := by simp [hne']
      rw [h0, mul_zero, inner_zero_left]

lemma annihilate_anticomm_aux {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    annihilate i * annihilate j + annihilate j * annihilate i = 0 := by
  refine LinearMap.ext fun ψ => ?_
  ext S
  change (if i ∈ S then 0 else (jwSign i S : ℂ) * annihilate j ψ (insert i S)) +
    (if j ∈ S then 0 else (jwSign j S : ℂ) * annihilate i ψ (insert j S)) = 0
  change (if i ∈ S then 0 else (jwSign i S : ℂ) *
      (if j ∈ insert i S then 0 else (jwSign j (insert i S) : ℂ) * ψ (insert j (insert i S)))) +
    (if j ∈ S then 0 else (jwSign j S : ℂ) *
      (if i ∈ insert j S then 0 else (jwSign i (insert j S) : ℂ) * ψ (insert i (insert j S)))) = 0
  by_cases hij : i = j
  · subst hij; by_cases hi : i ∈ S <;> simp [hi]
  · by_cases hi : i ∈ S
    · simp [hi, Finset.mem_insert_of_mem hi]
    · by_cases hj : j ∈ S
      · simp [hi, hj, Finset.mem_insert_of_mem hj]
      · have hj' : j ∉ insert i S := by simp [Ne.symm hij, hj]
        have hi' : i ∉ insert j S := by simp [hij, hi]
        simp only [hi, hj, hj', hi', ↓reduceIte]
        rw [Finset.insert_comm j i S, jwSign_insert_aux hi j, jwSign_insert_aux hj i]
        push_cast
        have hadd : (orbSign i j : ℂ) + (orbSign j i : ℂ) = 0 := by
          exact_mod_cast orbSign_add_symm_aux hij
        calc (jwSign i S : ℂ) * (((orbSign i j : ℂ) * (jwSign j S : ℂ)) * ψ (insert i (insert j S))) +
              (jwSign j S : ℂ) * (((orbSign j i : ℂ) * (jwSign i S : ℂ)) * ψ (insert i (insert j S)))
            = ((orbSign i j : ℂ) + (orbSign j i : ℂ)) *
                ((jwSign i S : ℂ) * (jwSign j S : ℂ) * ψ (insert i (insert j S))) := by ring
          _ = 0 := by rw [hadd, zero_mul]

lemma create_anticomm_aux {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    create i * create j + create j * create i = 0 := by
  have h := congrArg LinearMap.adjoint (annihilate_anticomm_aux j i)
  rw [map_add, map_zero] at h
  change LinearMap.adjoint (annihilate j ∘ₗ annihilate i) +
      LinearMap.adjoint (annihilate i ∘ₗ annihilate j) = 0 at h
  rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp] at h
  exact h

lemma annihilate_create_anticomm_aux {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    annihilate i * create j + create j * annihilate i =
      if i = j then (1 : Module.End ℂ (Fock ι)) else 0 := by
  refine LinearMap.ext fun ψ => ?_
  ext S
  simp only [LinearMap.add_apply, Module.End.mul_apply, WithLp.ofLp_add, Pi.add_apply]
  change (if i ∈ S then 0 else (jwSign i S : ℂ) * create j ψ (insert i S)) +
    create j (annihilate i ψ) S = _
  rw [create_apply_aux, create_apply_aux]
  change (if i ∈ S then 0 else (jwSign i S : ℂ) *
      (if j ∈ insert i S then (jwSign j ((insert i S).erase j) : ℂ) * ψ ((insert i S).erase j) else 0)) +
    (if j ∈ S then (jwSign j (S.erase j) : ℂ) *
      (if i ∈ S.erase j then 0 else (jwSign i (S.erase j) : ℂ) * ψ (insert i (S.erase j))) else 0) = _
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Module.End.one_apply]
    by_cases hi : i ∈ S
    · have hi' : i ∉ S.erase i := Finset.notMem_erase i S
      simp only [hi, hi', ↓reduceIte, zero_add, Finset.insert_erase hi]
      have hsq : (jwSign i (S.erase i) : ℂ) * (jwSign i (S.erase i) : ℂ) = 1 := by
        exact_mod_cast jwSign_sq_aux i (S.erase i)
      rw [← mul_assoc, hsq, one_mul]
    · have hi' : i ∈ insert i S := Finset.mem_insert_self i S
      simp only [hi, hi', ↓reduceIte, add_zero, Finset.erase_insert hi]
      have hsq : (jwSign i S : ℂ) * (jwSign i S : ℂ) = 1 := by
        exact_mod_cast jwSign_sq_aux i S
      rw [← mul_assoc, hsq, one_mul]
  · simp only [hij, ↓reduceIte, LinearMap.zero_apply, WithLp.ofLp_zero, Pi.zero_apply]
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · have hi' : i ∈ S.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
        simp [hi, hj, hi']
      · simp [hi, hj]
    · by_cases hj : j ∈ S
      · have hj' : j ∈ insert i S := Finset.mem_insert_of_mem hj
        have hi' : i ∉ S.erase j := fun h => hi (Finset.mem_of_mem_erase h)
        have heq : (insert i S).erase j = insert i (S.erase j) := by
          ext x; simp only [Finset.mem_erase, Finset.mem_insert]
          exact ⟨fun ⟨hxj, hx⟩ => hx.elim Or.inl (fun h => Or.inr ⟨hxj, h⟩),
            fun hx => hx.elim (fun h => ⟨h ▸ hij, Or.inl h⟩) (fun ⟨hxj, h⟩ => ⟨hxj, Or.inr h⟩)⟩
        have hS : S = insert j (S.erase j) := (Finset.insert_erase hj).symm
        have hjw1 : jwSign i S = orbSign j i * jwSign i (S.erase j) := by
          conv_lhs => rw [hS]
          exact jwSign_insert_aux (Finset.notMem_erase j S) i
        have hjw2 : jwSign j (insert i (S.erase j)) = orbSign i j * jwSign j (S.erase j) :=
          jwSign_insert_aux hi' j
        simp only [hi, hj, hj', hi', ↓reduceIte, heq, hjw1, hjw2]
        push_cast
        have hmul : (orbSign i j : ℂ) * (orbSign j i : ℂ) = -1 := by
          exact_mod_cast orbSign_mul_symm_aux hij
        calc ((orbSign j i : ℂ) * (jwSign i (S.erase j) : ℂ)) *
                (((orbSign i j : ℂ) * (jwSign j (S.erase j) : ℂ)) * ψ (insert i (S.erase j))) +
              (jwSign j (S.erase j) : ℂ) *
                ((jwSign i (S.erase j) : ℂ) * ψ (insert i (S.erase j)))
            = ((orbSign i j : ℂ) * (orbSign j i : ℂ) + 1) *
                ((jwSign i (S.erase j) : ℂ) * (jwSign j (S.erase j) : ℂ) *
                  ψ (insert i (S.erase j))) := by ring
          _ = 0 := by rw [hmul]; ring
      · have hj' : j ∉ insert i S := by simp [Ne.symm hij, hj]
        simp [hi, hj, hj']

/-- Gauge-rotated hole 1-RDM `0 ≤ γ ≤ 1` on `↥W'` for any spinless Fock state `ρ_hole`. -/
lemma gauge_window_oneRDM_posSemidef_and_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (W' : Finset V) (u : ↥W' → ℂ) (hu : ∀ y : ↥W', ‖u y‖ = 1)
    (ρ_hole : Module.End ℂ (Fock V)) (hpos : ρ_hole.IsPositive)
    (htr : LinearMap.trace ℂ (Fock V) ρ_hole = 1) :
    let γ : Matrix ↥W' ↥W' ℂ := Matrix.of fun y₁ y₂ =>
      star (u y₁) * u y₂ * LinearMap.trace ℂ (Fock V) (create y₂.1 * annihilate y₁.1 * ρ_hole)
    γ.PosSemidef ∧ (1 - γ).PosSemidef := by
  intro γ
  have hsym : ρ_hole.IsSymmetric := hpos.isSymmetric
  let n_dim := Module.finrank ℂ (Fock V)
  have hn_dim : Module.finrank ℂ (Fock V) = n_dim := rfl
  let b_onb : OrthonormalBasis (Fin n_dim) ℂ (Fock V) := hsym.eigenvectorBasis hn_dim
  let w_eig : Fin n_dim → ℝ := hsym.eigenvalues hn_dim
  have hw_eig_nn : ∀ j, 0 ≤ w_eig j := fun j => hpos.nonneg_eigenvalues hn_dim j
  have htr_c : ∀ A : Module.End ℂ (Fock V),
      LinearMap.trace ℂ (Fock V) (A * ρ_hole) =
        ∑ j : Fin n_dim, (w_eig j : ℂ) * ⟪b_onb j, A (b_onb j)⟫_ℂ := by
    intro A
    rw [LinearMap.trace_eq_matrix_trace ℂ b_onb.toBasis (A * ρ_hole), Matrix.trace]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
      Module.End.mul_apply]
    rw [show ρ_hole (b_onb j) = (w_eig j : ℂ) • b_onb j from
      hsym.apply_eigenvectorBasis hn_dim j, map_smul, inner_smul_right]
  let A_op : (↥W' → ℂ) → Module.End ℂ (Fock V) := fun c =>
    ∑ y : ↥W', (star (u y) * c y) • annihilate y.1
  let C_op : (↥W' → ℂ) → Module.End ℂ (Fock V) := fun c =>
    ∑ y : ↥W', (u y * star (c y)) • create y.1
  have hadj_A : ∀ c, LinearMap.adjoint (A_op c) = C_op c := by
    intro c
    dsimp only [A_op, C_op]
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smulₛₗ, RCLike.star_def.symm, star_mul, star_star, mul_comm (star (c y)) (u y)]
    rfl
  have hquad_γ : ∀ c : ↥W' → ℂ,
      star c ⬝ᵥ (γ *ᵥ c) = LinearMap.trace ℂ (Fock V) (C_op (star c) * A_op (star c) * ρ_hole) := by
    intro c
    dsimp only [C_op, A_op, γ]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_star, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => by ring
  have hγ_h : γ.IsHermitian := by
    ext y₁ y₂
    simp only [Matrix.conjTranspose_apply, γ, Matrix.of_apply]
    have htr_adj : star (LinearMap.trace ℂ (Fock V) (create y₁.1 * annihilate y₂.1 * ρ_hole)) =
        LinearMap.trace ℂ (Fock V) (create y₂.1 * annihilate y₁.1 * ρ_hole) := by
      rw [htr_c, htr_c, star_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul, RCLike.star_def, Complex.conj_ofReal, mul_comm]
      congr 1
      rw [inner_conj_symm, Module.End.mul_apply, create, LinearMap.adjoint_inner_left]
      change ⟪annihilate y₂.1 (b_onb j), annihilate y₁.1 (b_onb j)⟫_ℂ =
        ⟪b_onb j, (create y₂.1 * annihilate y₁.1) (b_onb j)⟫_ℂ
      rw [Module.End.mul_apply, create, LinearMap.adjoint_inner_right]
    rw [star_mul, star_mul, star_star, ← htr_adj]
    ring
  have hγ_psd : γ.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hγ_h, fun c => ?_⟩
    rw [hquad_γ c, htr_c]
    have hsum_real : (∑ j : Fin n_dim, (w_eig j : ℂ) *
          ⟪b_onb j, (C_op (star c) * A_op (star c)) (b_onb j)⟫_ℂ) =
        (((∑ j : Fin n_dim, w_eig j * ‖A_op (star c) (b_onb j)‖ ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.ofReal_mul, Module.End.mul_apply, ← hadj_A (star c),
        LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    rw [hsum_real, Complex.nonneg_iff]
    exact ⟨by simp only [Complex.ofReal_re]; exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (hw_eig_nn j) (sq_nonneg _), (Complex.ofReal_im _).symm⟩
  have h1γ_h : (1 - γ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hγ_h.eq]
  have h1γ_psd : (1 - γ).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨h1γ_h, fun c => ?_⟩
    have hcar : A_op (star c) * C_op (star c) + C_op (star c) * A_op (star c) =
        (star c ⬝ᵥ c) • (1 : Module.End ℂ (Fock V)) := by
      dsimp only [A_op, C_op]
      calc (∑ y₁ : ↥W', (star (u y₁) * star (c y₁)) • annihilate y₁.1) *
              (∑ y₂ : ↥W', (u y₂ * star (star c y₂)) • create y₂.1) +
            (∑ y₂ : ↥W', (u y₂ * star (star c y₂)) • create y₂.1) *
              (∑ y₁ : ↥W', (star (u y₁) * star (c y₁)) • annihilate y₁.1)
          = ∑ y₁ : ↥W', ∑ y₂ : ↥W',
              ((star (u y₁) * u y₂) * (star (c y₁) * c y₂)) •
                (annihilate y₁.1 * create y₂.1 + create y₂.1 * annihilate y₁.1) := by
              rw [Finset.sum_mul, Finset.sum_mul]
              simp_rw [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
                Pi.star_apply, star_star]
              conv_lhs => arg 2; rw [Finset.sum_comm]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun y₁ _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun y₂ _ => ?_
              have hsc1 : star (u y₁) * star (c y₁) * (u y₂ * c y₂) =
                  (star (u y₁) * u y₂) * (star (c y₁) * c y₂) := by ring
              have hsc2 : u y₂ * c y₂ * (star (u y₁) * star (c y₁)) =
                  (star (u y₁) * u y₂) * (star (c y₁) * c y₂) := by ring
              rw [hsc1, hsc2, ← smul_add]
        _ = ∑ y₁ : ↥W', (star (c y₁) * c y₁) • (1 : Module.End ℂ (Fock V)) := by
              refine Finset.sum_congr rfl fun y₁ _ => ?_
              rw [Finset.sum_eq_single y₁]
              · rw [annihilate_create_anticomm_aux, ite_eq_left rfl]
                have hu1 : star (u y₁) * u y₁ = 1 := by
                  rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
                    hu y₁, one_pow, Complex.ofReal_one]
                rw [hu1, one_mul]
              · intro y₂ _ hne
                have hne_val : y₁.1 ≠ y₂.1 := fun h => hne (Subtype.ext h.symm)
                rw [annihilate_create_anticomm_aux, ite_eq_right hne_val, smul_zero]
              · intro h; exact absurd (Finset.mem_univ y₁) h
        _ = (star c ⬝ᵥ c) • (1 : Module.End ℂ (Fock V)) := by
              rw [← Finset.sum_smul]; rfl
    have hsub : star c ⬝ᵥ ((1 - γ) *ᵥ c) =
        LinearMap.trace ℂ (Fock V) (A_op (star c) * C_op (star c) * ρ_hole) := by
      have hdot_sub : star c ⬝ᵥ ((1 - γ) *ᵥ c) = star c ⬝ᵥ c - star c ⬝ᵥ (γ *ᵥ c) := by
        simp only [dotProduct, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, mul_sub,
          Finset.sum_sub_distrib]
      rw [hdot_sub, hquad_γ c]
      have htr_car := congrArg (fun M => LinearMap.trace ℂ (Fock V) (M * ρ_hole)) hcar
      simp only [add_mul, Algebra.smul_mul_assoc, one_mul, map_add, map_smul, htr,
        smul_eq_mul, mul_one] at htr_car
      linear_combination htr_car.symm
    rw [hsub, htr_c]
    have hsum_real : (∑ j : Fin n_dim, (w_eig j : ℂ) *
          ⟪b_onb j, (A_op (star c) * C_op (star c)) (b_onb j)⟫_ℂ) =
        (((∑ j : Fin n_dim, w_eig j * ‖C_op (star c) (b_onb j)‖ ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.ofReal_mul, Module.End.mul_apply, ← LinearMap.adjoint_adjoint (A_op (star c)),
        hadj_A (star c), LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    rw [hsum_real, Complex.nonneg_iff]
    exact ⟨by simp only [Complex.ofReal_re]; exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (hw_eig_nn j) (sq_nonneg _), (Complex.ofReal_im _).symm⟩
  exact ⟨hγ_psd, h1γ_psd⟩


end HubbardSurface.Sec7
