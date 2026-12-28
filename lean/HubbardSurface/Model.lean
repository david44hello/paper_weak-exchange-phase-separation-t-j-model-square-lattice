-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Model

/-!
# Compared definitions for the volume and surface energy bounds

Identical to the `namespace HubbardSurface` definitions in `RegistryChallenge.lean`.
-/

@[expose] public section

noncomputable section

namespace HubbardSurface

section WindowModel
set_option backward.proofsInPublic true

-- Use the same numerical and scalar-action instances in both modules.
local instance two_neZero : NeZero (1 + 1 : ℕ) := Nat.instNeZeroSucc
local instance two_lower : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder ENNReal

/-- Hubbard ground energy `E_{-h}` with `N + h` electrons on `(ℤ / Lℤ)^d`. -/
def torusEMinus (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ) : ℝ :=
  hubbardEnergy (torusGraph d.toNat L) U (torusSites d L + h)

lemma polaronR_pos (d : Dim) {U : ℝ} (hU : 0 < U) : 0 < polaronR d U := by
  unfold polaronR exchangeJ
  exact Real.rpow_pos_of_pos (div_pos (by norm_num) hU) _

/-- Maximum-norm distance `|x - y|_∞` on the torus `(ℤ / Lℤ)^d`. -/
def torusMaxDist {d L : ℕ} (x y : Site d L) : ℕ :=
  Finset.univ.sup fun j : Fin d => min (x j - y j).val (L - (x j - y j).val)

/-- Set of empty sites (holes) in an occupation configuration `S`. -/
def emptySites {V : Type*} [Fintype V] [DecidableEq V] (S : Finset (V × Fin 2)) : Finset V :=
  Finset.univ.filter fun x : V => (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S

/-- Number of holes of `S` within maximum-norm distance `r` of `x` (counting `x` itself if empty). -/
def nearbyHoleCount {d L : ℕ} [NeZero L] (r : ℝ) (S : Finset (Site d L × Fin 2)) (x : Site d L) : ℕ :=
  ((emptySites S).filter fun y => (torusMaxDist x y : ℝ) ≤ r).card

/-- Number of holes of `S` that have strictly fewer than `H` holes within distance `r`. -/
def isolatedHoleCount {d L : ℕ} [NeZero L] (r H : ℝ) (S : Finset (Site d L × Fin 2)) : ℕ :=
  ((emptySites S).filter fun x => (nearbyHoleCount r S x : ℝ) < H).card

/-- Expected number of holes in state `ρ` with fewer than `H` holes within maximum-norm distance `r`. -/
def expectedIsolatedHoles {d L : ℕ} [NeZero L] (r H : ℝ)
    (ρ : Module.End ℂ (Fock (Site d L × Fin 2))) : ℝ :=
  ∑ S : Finset (Site d L × Fin 2), basisProb ρ S * (isolatedHoleCount r H S : ℝ)

/-- Half-open symmetric integer representative of `a : ZMod L` in `[-L/2, L/2)`. -/
def windowCoord {L : ℕ} (a : ZMod L) : ℤ :=
  if 2 * a.val < L then (a.val : ℤ) else (a.val : ℤ) - (L : ℤ)

/-- The half-open box `W = x₀ + (R [-ℓ/2, ℓ/2)^d ∩ ℤ^d)` of side `ℓ R` around `x₀` on `(ℤ / Lℤ)^d`. -/
def typicalWindowBox (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (x₀ : Site d.toNat L) :
    Finset (Site d.toNat L) :=
  Finset.univ.filter fun y =>
    ∀ j : Fin d.toNat,
      -(ℓ * R / 2) ≤ (windowCoord (y j - x₀ j) : ℝ) ∧
        (windowCoord (y j - x₀ j) : ℝ) < ℓ * R / 2

/-- Rescaled point configuration of the other holes in `W = typicalWindowBox d L R ℓ x₀`. -/
def otherWindowHoleConfig (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (hR : 0 < R)
    (x₀ : Site d.toNat L) (S : Finset (Site d.toNat L × Fin 2)) : PointConfig d.toNat ℓ :=
  let H := (typicalWindowBox d L R ℓ x₀).filter fun y =>
    y ≠ x₀ ∧ (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S
  let e := H.equivFin.symm
  ⟨H.card, Quotient.mk (symSetoid (Cube d.toNat ℓ) H.card) fun i =>
    ⟨fun j => (windowCoord ((e i).1 j - x₀ j) : ℝ) / R, fun j => by
      have hy : (e i).1 ∈ typicalWindowBox d L R ℓ x₀ := (Finset.mem_filter.mp (e i).2).1
      have hbd := (Finset.mem_filter.mp hy).2 j
      rw [abs_div, abs_of_pos hR, div_le_iff₀ hR, abs_le]
      exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩⟩⟩

lemma finset_sum_measure_univ' {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) : (∑ i ∈ s, μ i) Set.univ = ∑ i ∈ s, μ i Set.univ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Measure.add_apply, ih]

lemma fin_two_values : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

lemma card_emptySites_of_noDouble' {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (V × Fin 2)} (hnd : NoDouble S) :
    (emptySites S).card + S.card = Fintype.card V := by
  classical
  have hdisj : Disjoint (emptySites S) (S.image Prod.fst) := by
    rw [Finset.disjoint_left]
    intro x hx himg
    rcases Finset.mem_image.mp himg with ⟨⟨y, σ⟩, hmem, rfl⟩
    have hxe := (Finset.mem_filter.mp hx).2
    rcases fin_two_values σ with rfl | rfl
    · exact hxe.1 hmem
    · exact hxe.2 hmem
  have hunion : emptySites S ∪ S.image Prod.fst = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    rw [Finset.mem_union, Finset.mem_image]
    by_cases h0 : (x, (0 : Fin 2)) ∈ S
    · exact Or.inr ⟨(x, 0), h0, rfl⟩
    · by_cases h1 : (x, (1 : Fin 2)) ∈ S
      · exact Or.inr ⟨(x, 1), h1, rfl⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h1⟩)
  have hinj : Set.InjOn Prod.fst (S : Set (V × Fin 2)) := by
    rintro ⟨x₁, σ₁⟩ h₁ ⟨x₂, σ₂⟩ h₂ (hxeq : x₁ = x₂)
    subst hxeq
    rcases fin_two_values σ₁ with rfl | rfl <;>
      rcases fin_two_values σ₂ with rfl | rfl
    · rfl
    · exact absurd ⟨h₁, h₂⟩ (hnd x₁)
    · exact absurd ⟨h₂, h₁⟩ (hnd x₁)
    · rfl
  have hcard_img : (S.image Prod.fst).card = S.card := Finset.card_image_of_injOn hinj
  rw [← hcard_img, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

lemma basisProb_eq_zero_of_not_mem_range' {V : Type*} [Fintype V] [DecidableEq V]
    {h : ℕ} {ρ : Module.End ℂ (Fock (V × Fin 2))}
    (hsupp : LinearMap.range ρ ≤ projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V - h))
    {S : Finset (V × Fin 2)} (hbad : ¬NoDouble S ∨ S.card ≠ Fintype.card V - h) :
    basisProb ρ S = 0 := by
  unfold basisProb
  have hmem := hsupp ⟨EuclideanSpace.single S (1 : ℂ), rfl⟩
  have hval : (ρ (EuclideanSpace.single S (1 : ℂ))) S = 0 := by
    rcases hbad with hnd | hcard
    · exact hmem.1 S hnd
    · exact hmem.2 S hcard
  have hinner : ⟪EuclideanSpace.single S (1 : ℂ), ρ (EuclideanSpace.single S (1 : ℂ))⟫_ℂ = 0 := by
    rw [EuclideanSpace.inner_single_left, map_one, one_mul, hval]
  rw [hinner, Complex.zero_re]

lemma en_tower : IsScalarTower ℝ≥0∞ ℝ≥0∞ ℝ≥0∞ := inferInstance

local instance scalarMeasure {α : Type*} [MeasurableSpace α] : SMul ℝ≥0∞ (Measure α) :=
  @Measure.instSMul α ℝ≥0∞ _ _ en_tower

lemma weighted_dirac_mass {α : Type*} [MeasurableSpace α] (w : ℝ≥0∞) (x : α) :
    (w • Measure.dirac x) Set.univ = w := by
  rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]

/-- Law of the rescaled positions of the other holes in `W = typicalWindowBox d L R ℓ x₀`
around a uniformly chosen hole `x₀` in an `h`-hole projected state `ρ`. -/
def typicalHoleProcessLaw (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (hR : 0 < R) (h : ℕ)
    (hh1 : 1 ≤ h) (hhN : h ≤ torusSites d L)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
    (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1)
    (hsupp : LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
      electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) :
    ProbabilityMeasure (PointConfig d.toNat ℓ) :=
  ⟨∑ S : Finset (Site d.toNat L × Fin 2), ∑ x₀ ∈ emptySites S,
      ENNReal.ofReal (basisProb ρ S / (h : ℝ)) •
        Measure.dirac (otherWindowHoleConfig d L R ℓ hR x₀ S), by
    constructor
    rw [finset_sum_measure_univ']
    simp_rw [finset_sum_measure_univ', weighted_dirac_mass]
    have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh1
    have hcardV : Fintype.card (Site d.toNat L) = torusSites d L := by
      unfold Site torusSites
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hterm : ∀ S : Finset (Site d.toNat L × Fin 2),
        ∑ _x₀ ∈ emptySites S, ENNReal.ofReal (basisProb ρ S / (h : ℝ)) =
          ENNReal.ofReal (basisProb ρ S) := by
      intro S
      by_cases hgood : NoDouble S ∧ S.card = torusSites d L - h
      · have hempty : (emptySites S).card = h := by
          have hsum := card_emptySites_of_noDouble' hgood.1
          rw [hcardV, hgood.2] at hsum
          exact Nat.add_right_cancel (hsum.trans (Nat.add_sub_of_le hhN).symm)
        rw [Finset.sum_const, hempty, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ hhpos.ne']
      · have hbad : ¬NoDouble S ∨ S.card ≠ Fintype.card (Site d.toNat L) - h := by
          rw [hcardV]; exact not_and_or.mp hgood
        have hz := basisProb_eq_zero_of_not_mem_range' (hcardV ▸ hsupp) hbad
        simp [hz]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ => basisProb_nonneg hpos S),
      sum_basisProb_eq_one htr, ENNReal.ofReal_one]⟩

/-- The reduced Palm kernel `F_∞(y, y') - ρ_*^{-1} F_∞(y, 0) F_∞(0, y')` of equation (1.5). -/
def palmKernel (d : Dim) (y y' : Fin d.toNat → ℝ) : ℂ :=
  fermiKernel d (kappaConst d) (fun j => y j - y' j) -
    ((rhoStarConst d : ℝ) : ℂ)⁻¹ *
      fermiKernel d (kappaConst d) y *
      fermiKernel d (kappaConst d) (fun j => -y' j)

/-- Characterization of the reduced Palm determinantal point process of `1(-Δ < κ_d)` at `0`. -/
def IsPalmDeterminantalProcess (d : Dim) (ℓ : ℝ)
    (μ : ProbabilityMeasure (PointConfig d.toNat ℓ)) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (φ : (Fin n → Cube d.toNat ℓ) → ℂ), Continuous φ →
    Integrable (factorialSum φ) (μ : Measure (PointConfig d.toNat ℓ)) ∧
    ∫ ξ, factorialSum φ ξ ∂(μ : Measure (PointConfig d.toNat ℓ)) =
      ∫ y : Fin n → Cube d.toNat ℓ,
        φ y * (Matrix.of fun a b : Fin n => palmKernel d (y a).1 (y b).1).det
        ∂(Measure.pi fun _ : Fin n => cubeMeasure d.toNat ℓ)

/-- Orthogonal projection `P_X` onto the configurations whose exact set of empty sites is `X`. -/
def holeSetProj {V : Type*} [Fintype V] [DecidableEq V] (X : Finset V) :
    Module.End ℂ (Fock (V × Fin 2)) where
  toFun ψ := WithLp.toLp 2 fun S => if emptySites S = X then ψ S else 0
  map_add' ψ χ := by
    ext S
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' z ψ := by
    ext S
    simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp

/-- Conditional expectation `⟨S_W^2⟩_X` of the squared total spin of `W` given that the holes are at `X`. -/
def condBoxSpinSq {V : Type*} [Fintype V] [DecidableEq V]
    (ρ : Module.End ℂ (Fock (V × Fin 2))) (X W : Finset V) : ℝ :=
  if holeSetProb ρ X = 0 then 0
  else stateExpect (holeSetProj X * boxSpinSq W * holeSetProj X) ρ / holeSetProb ρ X

/-- Expected normalized squared spin `((1/2)|W|)^{-2} E⟨S_W^2⟩_X` around a typical hole `x₀ ∈ X`. -/
def typicalHoleSpinNorm (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (h : ℕ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : ℝ :=
  ∑ X : Finset (Site d.toNat L),
    holeSetProb ρ X *
      ((h : ℝ)⁻¹ * ∑ x₀ ∈ X,
        condBoxSpinSq ρ X (typicalWindowBox d L R ℓ x₀) /
          ((1 / 2 : ℝ) * ((typicalWindowBox d L R ℓ x₀).card : ℝ)) ^ 2)

end WindowModel
end HubbardSurface
