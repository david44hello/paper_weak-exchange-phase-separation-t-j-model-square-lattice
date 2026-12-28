-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Local
public import WeakExchange.OneBody
public import WeakExchange.Surface
public import WeakExchange.Cut
public import WeakExchange.Truncate
public import WeakExchange.Ellipticity
import Mathlib

/-!
# Exterior energy cutoffs and one-body functional comparisons (Section 4.4, Step 2 and Step 4)

Defines the exterior grand energy `exteriorGrand` (including all nearest-neighbor hopping bonds
meeting the exterior `E = Iᶜ`), the cutoff-weighted many-body kinetic functional `weightedKinetic`
and occupation `weightedOccupation`, and the support-preserving one-body density scaling
`scalePair`. Proves:
* Equation (4.8) (`exterior_grand_cut`): `𝒢_Λ(f) ≥ 𝒢_I(f) + 𝒢'_E(f) - R⁻ᵈ |∂I| ‖f‖²`.
* Equation (4.10) (`mean_kineticTouching_ge_cutoffs`): polar identity, summation by parts, and
  IMS decomposition for `𝔼[R² k'_E(f)] ≥ (1 - δ') 𝒦[φ ψ f] + 𝒦[ψ̃ f] - C s₁⁻² ⟨n_{𝒮₂}⟩`.
* Equation (4.11) (`qbar_exterior_mean_le`): reverse polar cutoff for `Pair.qbar` in three
  dimensions whenever `1 / 2 ≤ W.α`.
* Step 4 one-body algebraic splitting (`excess_step4_lower`) using `Pair.qbar_bounds`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace Outside

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardTexture (sq2 IsProj)
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

/-! ### Part 1: Exterior kinetic energy and Equation (4.8) -/

section ExteriorCut

variable {d : Dim} {L : ℕ} [NeZero L]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Oriented nearest-neighbor bonds on the torus with at least one endpoint in `E`. -/
def bondsTouching (d : Dim) (L : ℕ) [NeZero L] (E : Region d L) :
    Finset (Sites d L × Sites d L) :=
  (Finset.univ ×ˢ Finset.univ).filter fun e =>
    (torusGraph d.toNat L).Adj e.1 e.2 ∧ (e.1 ∈ E ∨ e.2 ∈ E)

lemma mem_bondsTouching {E : Region d L} {e : Sites d L × Sites d L} :
    e ∈ bondsTouching d L E ↔
      (torusGraph d.toNat L).Adj e.1 e.2 ∧ (e.1 ∈ E ∨ e.2 ∈ E) := by
  simp [bondsTouching]

lemma bonds_disjoint_bondsTouching_compl (I : Region d L) :
    Disjoint (bonds d L I) (bondsTouching d L Iᶜ) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  rw [bonds, Finset.mem_filter, Finset.mem_product] at he₁
  rw [mem_bondsTouching] at he₂
  rcases he₂.2 with h1 | h2
  · exact (Finset.mem_compl.mp h1) he₁.1.1
  · exact (Finset.mem_compl.mp h2) he₁.1.2

lemma bonds_union_bondsTouching_compl (I : Region d L) :
    bonds d L I ∪ bondsTouching d L Iᶜ = bonds d L Finset.univ := by
  ext e
  simp only [Finset.mem_union, bonds, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, and_self, true_and, mem_bondsTouching, Finset.mem_compl]
  tauto

/-- Kinetic energy `k'_E(f)` of all bonds meeting `E`. -/
def kineticTouching (d : Dim) {L : ℕ} [NeZero L] (E : Region d L)
    (f : TJConf (Sites d L) → H) : ℝ :=
  ∑ e ∈ bondsTouching d L E, ordCost (stdSign _) e.1 e.2 f

lemma kineticTouching_nonneg (E : Region d L) (f : TJConf (Sites d L) → H) :
    0 ≤ kineticTouching d E f :=
  Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Exclusion.ordTerm_nonneg _ _ _ _ _

lemma kinetic_le_kineticTouching (E : Region d L) (f : TJConf (Sites d L) → H) :
    kinetic d E f ≤ kineticTouching d E f := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) (fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => Exclusion.ordTerm_nonneg _ _ _ _ _)
  rw [bonds, Finset.mem_filter, Finset.mem_product] at he
  exact mem_bondsTouching.mpr ⟨he.2, Or.inl he.1.1⟩

lemma kinetic_add_kineticTouching_compl (I : Region d L) (f : TJConf (Sites d L) → H) :
    kinetic d I f + kineticTouching d Iᶜ f = kinetic d Finset.univ f := by
  unfold kinetic kineticTouching
  rw [← Finset.sum_union (bonds_disjoint_bondsTouching_compl I),
    bonds_union_bondsTouching_compl I]

/-- Exterior grand energy `𝒢'_E(f)` of Section 4.4, retaining all hopping bonds that meet `E`. -/
def exteriorGrand (d : Dim) {L : ℕ} [NeZero L] (R m : ℝ) (E : Region d L)
    (f : TJConf (Sites d L) → H) : ℝ :=
  R ^ 2 * kineticTouching d E f + exchangeDensity d.toNat * E.card / R ^ d.toNat * nsq f -
    singlets d E f / R ^ d.toNat - m * occupation d E f

lemma localGrand_le_exteriorGrand {R : ℝ} (m : ℝ) (E : Region d L)
    (f : TJConf (Sites d L) → H) :
    localGrand d R m E f ≤ exteriorGrand d R m E f := by
  unfold localGrand exteriorGrand
  have hk := mul_le_mul_of_nonneg_left (kinetic_le_kineticTouching E f) (sq_nonneg R)
  linarith

/-- **Equation (4.8):** Splitting `Λ = I ∪ E` (`E = Iᶜ`) retains all boundary hopping bonds
in `exteriorGrand d R m Iᶜ f`, losing at most the singlet expectation across `∂I`. -/
theorem exterior_grand_cut (d : Dim) (R m : ℝ) (hr : 0 < R) (I : Region d L)
    (f : TJConf (Sites d L) → H) :
    localGrand d R m I f + exteriorGrand d R m Iᶜ f -
      (boundary d L I).card * nsq f / R ^ d.toNat ≤ localGrand d R m Finset.univ f := by
  have hvol : (I.card : ℝ) + Iᶜ.card = (Finset.univ : Finset (Sites d L)).card := by
    exact_mod_cast (by simp : I.card + Iᶜ.card = (Finset.univ : Finset (Sites d L)).card)
  have hs := div_le_div_of_nonneg_right (singlets_cut d I f) (pow_nonneg hr.le d.toNat)
  have hk := congrArg (R ^ 2 * ·) (kinetic_add_kineticTouching_compl I f)
  rw [mul_add] at hk
  unfold localGrand exteriorGrand
  rw [← occupation_cut d I, ← hvol]
  simp only [div_eq_mul_inv] at hs ⊢
  linarith only [hs, hk]

end ExteriorCut

/-! ### Part 2: Many-body polar identity, IMS split, and Equation (4.10) -/

section ManyBodyCutoffs

variable {d : Dim} {L : ℕ} [NeZero L]
variable {H : Type} [NormedAddCommGroup H]

/-- Sitewise vacancy weight `⟨n_x⟩_f = ∑_{η_x = none} ‖f η‖²`. -/
def siteOccupation {V : Type*} [Fintype V] [DecidableEq V] (x : V) (f : TJConf V → H) : ℝ :=
  ∑ η, if η x = none then ‖f η‖ ^ 2 else 0

lemma siteOccupation_nonneg {V : Type*} [Fintype V] [DecidableEq V] (x : V) (f : TJConf V → H) :
    0 ≤ siteOccupation x f :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

lemma sum_siteOccupation_eq (Y : Region d L) (f : TJConf (Sites d L) → H) :
    ∑ x ∈ Y, siteOccupation x f = occupation d Y f := by
  unfold siteOccupation occupation
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hset : Y.filter (fun x => η x = none) = Y ∩ holes η := by
    ext x
    simp [Finset.mem_inter]
  rw [hset, Finset.inter_comm]

/-- Weighted hole occupation `⟨φ f, φ f⟩ = ∑_x φ(x)² ⟨n_x⟩_f = ∑_η (∑_{x ∈ holes η} φ(x)²) ‖f η‖²`. -/
def weightedOccupation {V : Type*} [Fintype V] [DecidableEq V] (φ : V → ℝ) (f : TJConf V → H) : ℝ :=
  ∑ x, φ x ^ 2 * siteOccupation x f

lemma weightedOccupation_nonneg {V : Type*} [Fintype V] [DecidableEq V] (φ : V → ℝ) (f : TJConf V → H) :
    0 ≤ weightedOccupation φ f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (siteOccupation_nonneg x f)

lemma weightedOccupation_eq_blockCount {V : Type*} [Fintype V] [DecidableEq V]
    (φ : V → ℝ) (f : TJConf V → H) :
    weightedOccupation φ f = ∑ η, blockCount φ (holes η) * ‖f η‖ ^ 2 := by
  unfold weightedOccupation siteOccupation blockCount
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun x _ => rfl
  ext x
  simp

lemma weightedOccupation_le_occupation_of_supp (φ : Sites d L → ℝ)
    (hφ : ∀ x, |φ x| ≤ 1) (S : Region d L) (hs : ∀ x, φ x ≠ 0 → x ∈ S)
    (f : TJConf (Sites d L) → H) :
    weightedOccupation φ f ≤ occupation d S f := by
  rw [← sum_siteOccupation_eq S f]
  unfold weightedOccupation
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_le_sum fun x _ => ?_
    have h1 : φ x ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hφ x)
    exact mul_le_of_le_one_left (siteOccupation_nonneg x f) h1
  · intro x _ hxS
    have h0 : φ x = 0 := by_contra fun hne => hxS (hs x hne)
    simp [h0]

/-- Exterior profile `φ(x) = √(ℙ_π(x ∈ Iᶜ))` associated to a surface law `π`. -/
def extProfile (π : Law (Region d L)) (x : Sites d L) : ℝ :=
  Real.sqrt (π.mean fun I => if x ∈ Iᶜ then (1 : ℝ) else 0)

lemma extProfile_nonneg (π : Law (Region d L)) (x : Sites d L) :
    0 ≤ extProfile π x := Real.sqrt_nonneg _

lemma extProfile_sq (π : Law (Region d L)) (x : Sites d L) :
    extProfile π x ^ 2 = π.mean fun I => if x ∈ Iᶜ then (1 : ℝ) else 0 := by
  refine Real.sq_sqrt ?_
  exact Finset.sum_nonneg fun I _ =>
    mul_nonneg (π.nonnegative I) (by dsimp only; split_ifs <;> norm_num)

lemma extProfile_le_one (π : Law (Region d L)) (x : Sites d L) :
    extProfile π x ≤ 1 := by
  refine Real.sqrt_le_one.mpr ?_
  calc
    π.mean (fun I => if x ∈ Iᶜ then (1 : ℝ) else 0) ≤ π.mean (fun _ => (1 : ℝ)) :=
      π.mean_le fun I _ => by split_ifs <;> norm_num
    _ = 1 := π.mean_const 1

lemma extProfile_mem_Icc (π : Law (Region d L)) (x : Sites d L) :
    extProfile π x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨extProfile_nonneg π x, extProfile_le_one π x⟩

lemma mean_occupation_compl (π : Law (Region d L)) (f : TJConf (Sites d L) → H) :
    π.mean (fun I => occupation d Iᶜ f) = weightedOccupation (extProfile π) f := by
  have hI : ∀ I : Region d L, occupation d Iᶜ f =
      ∑ x : Sites d L, (if x ∈ Iᶜ then (1 : ℝ) else 0) * siteOccupation x f := by
    intro I
    rw [← sum_siteOccupation_eq Iᶜ f]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [hI, π.mean_sum Finset.univ, weightedOccupation, extProfile_sq]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold Law.mean
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun I _ => by ring

/-- Exact hole-count splitting of Step 4: `𝔼[n_E(f)] = ⟨φ ψ f, φ ψ f⟩ + ⟨ψ̃ f, ψ̃ f⟩`
whenever `ψ² + ψ̃² = 1` and `φ = 1` on `supp ψ̃`. -/
theorem mean_occupation_split (π : Law (Region d L)) (ψ ψt : Sites d L → ℝ)
    (hpart : ∀ x, ψ x ^ 2 + ψt x ^ 2 = 1)
    (hsupp : ∀ x, ψt x ≠ 0 → extProfile π x = 1)
    (f : TJConf (Sites d L) → H) :
    π.mean (fun I => occupation d Iᶜ f) =
      weightedOccupation (fun x => extProfile π x * ψ x) f + weightedOccupation ψt f := by
  rw [mean_occupation_compl]
  unfold weightedOccupation
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  by_cases h0 : ψt x = 0
  · have hψ1 : ψ x ^ 2 = 1 := by linarith [hpart x, sq_eq_zero_iff.mpr h0]
    rw [h0, mul_pow, hψ1]
    ring
  · rw [hsupp x h0, one_mul]
    linear_combination siteOccupation x f * (hpart x).symm

private def bothVacProb {V : Type*} [Fintype V] [DecidableEq V] (x y : V) (f : TJConf V → H) : ℝ :=
  ∑ η, if η x = none ∧ η y = none then ‖f η‖ ^ 2 else 0

private lemma bothVacProb_comm {V : Type*} [Fintype V] [DecidableEq V]
    (x y : V) (f : TJConf V → H) :
    bothVacProb x y f = bothVacProb y x f := by
  unfold bothVacProb
  exact Finset.sum_congr rfl fun η _ => by simp [and_comm]

private lemma bothVacProb_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (x y : V) (f : TJConf V → H) :
    0 ≤ bothVacProb x y f :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

private lemma sum_hop_self {V : Type*} [Fintype V] [DecidableEq V]
    (x y : V) (f : TJConf V → H) :
    (∑ η, if η x = none ∧ η y ≠ none then ‖f η‖ ^ 2 else 0) =
      siteOccupation x f - bothVacProb x y f := by
  unfold siteOccupation bothVacProb
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases hx : η x = none <;> by_cases hy : η y = none <;> simp [hx, hy]

private lemma sum_hop_swap {V : Type*} [Fintype V] [DecidableEq V] (x y : V) (f : TJConf V → H) :
    (∑ η, if η x = none ∧ η y ≠ none then ‖f (swapAt x y η)‖ ^ 2 else 0) =
      siteOccupation y f - bothVacProb x y f := by
  have hinv : Function.Involutive (swapAt x y : TJConf V → TJConf V) :=
    CubeTrial.swapAt_swapAt x y
  calc
    (∑ η, if η x = none ∧ η y ≠ none then ‖f (swapAt x y η)‖ ^ 2 else 0)
      = ∑ ζ, if (swapAt x y ζ) x = none ∧ (swapAt x y ζ) y ≠ none then
          ‖f (swapAt x y (swapAt x y ζ))‖ ^ 2 else 0 :=
        (Equiv.sum_comp hinv.toPerm _).symm
    _ = ∑ ζ, if ζ y = none ∧ ζ x ≠ none then ‖f ζ‖ ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun ζ _ => ?_
        rw [hinv ζ, Compare.swapAt_left, Compare.swapAt_right]
    _ = siteOccupation y f - bothVacProb y x f := sum_hop_self y x f
    _ = siteOccupation y f - bothVacProb x y f := by rw [bothVacProb_comm]

private lemma holeSign_sq_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (u v : V) (η : TJConf V) :
    holeSign s u v η ^ 2 = 1 := by
  unfold holeSign
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun z _ => ?_
  calc
    (s.sgn z u * s.sgn z v) ^ 2 = (s.sgn z u * s.sgn z u) * (s.sgn z v * s.sgn z v) := by ring
    _ = 1 * 1 := by rw [s.sq_one, s.sq_one]
    _ = 1 := one_mul 1

variable [InnerProductSpace ℝ H]

/-- Ordered bond hopping cost for the one-hole amplitude multiplied by `φ`. -/
def weightedOrdCost {V : Type*} [Fintype V] [DecidableEq V] (s : SignRule V)
      (φ : V → ℝ) (x y : V) (f : TJConf V → H) : ℝ :=
  ∑ η, if η x = none then
      (if η y = none then φ x ^ 2 * ‖f η‖ ^ 2
       else (1 / 2) * ‖φ y • f (swapAt x y η) - (φ x * holeSign s x y η) • f η‖ ^ 2)
    else 0

lemma weightedOrdCost_nonneg {V : Type*} [Fintype V] [DecidableEq V] (s : SignRule V)
    (φ : V → ℝ) (x y : V) (f : TJConf V → H) :
    0 ≤ weightedOrdCost s φ x y f :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

@[simp] lemma weightedOrdCost_one {V : Type*} [Fintype V] [DecidableEq V] (s : SignRule V)
    (x y : V) (f : TJConf V → H) :
    weightedOrdCost s (fun _ => 1) x y f = ordCost s x y f := by
  unfold weightedOrdCost ordCost
  refine Finset.sum_congr rfl fun η _ => ?_
  split_ifs <;> simp

/-- Rescaled weighted kinetic energy `𝒦[φ f]` of Section 4.4. -/
def weightedKinetic (d : Dim) {L : ℕ} [NeZero L] (R : ℝ) (φ : Sites d L → ℝ)
    (f : TJConf (Sites d L) → H) : ℝ :=
  R ^ 2 * ∑ e ∈ bonds d L Finset.univ, weightedOrdCost (stdSign _) φ e.1 e.2 f

lemma weightedKinetic_nonneg (R : ℝ) (φ : Sites d L → ℝ) (f : TJConf (Sites d L) → H) :
    0 ≤ weightedKinetic d R φ f :=
  mul_nonneg (sq_nonneg R) (Finset.sum_nonneg fun _ _ => weightedOrdCost_nonneg _ _ _ _ _)

@[simp] lemma weightedKinetic_one (R : ℝ) (f : TJConf (Sites d L) → H) :
    weightedKinetic d R (fun _ => 1) f = R ^ 2 * kinetic d Finset.univ f := by
  simp [weightedKinetic, kinetic]

/-- Exact polar identity (4.9) in any real inner product space. -/
lemma polar_norm_sq (a b : ℝ) (v₁ v₂ : H) :
    a * b * ‖v₁ - v₂‖ ^ 2 =
      ‖b • v₁ - a • v₂‖ ^ 2 -
        (1 / 2) * (b ^ 2 - a ^ 2) * (‖v₁‖ ^ 2 - ‖v₂‖ ^ 2) -
        (1 / 2) * (a - b) ^ 2 * (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-- Exact IMS identity for a pair of weights with `a₁² + a₂² = 1` and `b₁² + b₂² = 1`. -/
lemma ims_norm_sq {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ^ 2 + a₂ ^ 2 = 1) (hb : b₁ ^ 2 + b₂ ^ 2 = 1)
    (u w : H) :
    ‖b₁ • u - a₁ • w‖ ^ 2 + ‖b₂ • u - a₂ • w‖ ^ 2 ≤
      ‖u - w‖ ^ 2 + (1 / 2) * ((b₁ - a₁) ^ 2 + (b₂ - a₂) ^ 2) * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
  have hid : ‖b₁ • u - a₁ • w‖ ^ 2 + ‖b₂ • u - a₂ • w‖ ^ 2 =
      ‖u - w‖ ^ 2 + ((b₁ - a₁) ^ 2 + (b₂ - a₂) ^ 2) * ⟪u, w⟫_ℝ := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real,
      norm_smul, norm_smul, norm_smul, norm_smul,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs, sq_abs]
    linear_combination ‖u‖ ^ 2 * hb + ‖w‖ ^ 2 * ha - ⟪u, w⟫_ℝ * (ha + hb)
  have hcs : ⟪u, w⟫_ℝ ≤ (‖u‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
    have h1 := (le_abs_self ⟪u, w⟫_ℝ).trans (abs_real_inner_le_norm u w)
    nlinarith [sq_nonneg (‖u‖ - ‖w‖)]
  have hnn : 0 ≤ (b₁ - a₁) ^ 2 + (b₂ - a₂) ^ 2 := by positivity
  rw [hid]
  linarith [mul_le_mul_of_nonneg_left hcs hnn]

private lemma ordCost_weighted_pair_lower {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (φ : V → ℝ) (x y : V) {P : ℝ}
    (hφx : 0 ≤ φ x) (hφy : 0 ≤ φ y)
    (hP_avg : (φ x ^ 2 + φ y ^ 2) / 2 ≤ P)
    (f : TJConf V → H) :
    P * (ordCost s x y f + ordCost s y x f) ≥
      weightedOrdCost s φ x y f + weightedOrdCost s φ y x f -
        (1 / 4) * (φ y ^ 2 - φ x ^ 2) * (siteOccupation y f - siteOccupation x f) -
        (1 / 4) * (φ x - φ y) ^ 2 * (siteOccupation y f + siteOccupation x f) -
        (1 / 4) * (φ x ^ 2 - φ y ^ 2) * (siteOccupation x f - siteOccupation y f) -
        (1 / 4) * (φ y - φ x) ^ 2 * (siteOccupation x f + siteOccupation y f) := by
  have hP_prod : φ x * φ y ≤ P := by
    nlinarith [sq_nonneg (φ x - φ y), hP_avg]
  have hsplit_ord : ∀ u v : V, ordCost s u v f = bothVacProb u v f +
      ∑ η, if η u = none ∧ η v ≠ none then
        (1 / 2) * ‖f (swapAt u v η) - holeSign s u v η • f η‖ ^ 2 else 0 := by
    intro u v
    unfold ordCost bothVacProb
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun η _ => ?_
    by_cases hu : η u = none <;> by_cases hv : η v = none <;> simp [hu, hv]
  have hsplit_w : ∀ u v : V, weightedOrdCost s φ u v f = φ u ^ 2 * bothVacProb u v f +
      ∑ η, if η u = none ∧ η v ≠ none then
        (1 / 2) * ‖φ v • f (swapAt u v η) - (φ u * holeSign s u v η) • f η‖ ^ 2 else 0 := by
    intro u v
    unfold weightedOrdCost bothVacProb
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun η _ => ?_
    by_cases hu : η u = none <;> by_cases hv : η v = none <;> simp [hu, hv]
  have hhop : ∀ (u v : V), 0 ≤ φ u → 0 ≤ φ v → φ u * φ v ≤ P →
      P * (∑ η, if η u = none ∧ η v ≠ none then
        (1 / 2) * ‖f (swapAt u v η) - holeSign s u v η • f η‖ ^ 2 else 0) ≥
      (∑ η, if η u = none ∧ η v ≠ none then
        (1 / 2) * ‖φ v • f (swapAt u v η) - (φ u * holeSign s u v η) • f η‖ ^ 2 else 0) -
      (1 / 4) * (φ v ^ 2 - φ u ^ 2) * (siteOccupation v f - siteOccupation u f) -
      (1 / 4) * (φ u - φ v) ^ 2 * (siteOccupation v f + siteOccupation u f) := by
    intro u v _ _ hPuv
    have hnn : 0 ≤ ∑ η, if η u = none ∧ η v ≠ none then
        (1 / 2) * ‖f (swapAt u v η) - holeSign s u v η • f η‖ ^ 2 else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have hmul : φ u * φ v * (∑ η, if η u = none ∧ η v ≠ none then
        (1 / 2) * ‖f (swapAt u v η) - holeSign s u v η • f η‖ ^ 2 else 0) ≤
      P * (∑ η, if η u = none ∧ η v ≠ none then
        (1 / 2) * ‖f (swapAt u v η) - holeSign s u v η • f η‖ ^ 2 else 0) :=
      mul_le_mul_of_nonneg_right hPuv hnn
    have hpol : φ u * φ v * (∑ η, if η u = none ∧ η v ≠ none then
        (1 / 2) * ‖f (swapAt u v η) - holeSign s u v η • f η‖ ^ 2 else 0) =
      (∑ η, if η u = none ∧ η v ≠ none then
        (1 / 2) * ‖φ v • f (swapAt u v η) - (φ u * holeSign s u v η) • f η‖ ^ 2 else 0) -
      (1 / 4) * (φ v ^ 2 - φ u ^ 2) * (siteOccupation v f - siteOccupation u f) -
      (1 / 4) * (φ u - φ v) ^ 2 *
        (siteOccupation v f + siteOccupation u f - 2 * bothVacProb u v f) := by
      have hterm : ∀ η : TJConf V,
          φ u * φ v * (if η u = none ∧ η v ≠ none then
            (1 / 2) * ‖f (swapAt u v η) - holeSign s u v η • f η‖ ^ 2 else 0) =
          (if η u = none ∧ η v ≠ none then
            (1 / 2) * ‖φ v • f (swapAt u v η) - (φ u * holeSign s u v η) • f η‖ ^ 2 else 0) -
          (1 / 4) * (φ v ^ 2 - φ u ^ 2) *
            ((if η u = none ∧ η v ≠ none then ‖f (swapAt u v η)‖ ^ 2 else 0) -
             (if η u = none ∧ η v ≠ none then ‖f η‖ ^ 2 else 0)) -
          (1 / 4) * (φ u - φ v) ^ 2 *
            ((if η u = none ∧ η v ≠ none then ‖f (swapAt u v η)‖ ^ 2 else 0) +
             (if η u = none ∧ η v ≠ none then ‖f η‖ ^ 2 else 0)) := by
        intro η
        by_cases huv : η u = none ∧ η v ≠ none
        · simp only [ite_eq_left huv]
          have hpol₀ := polar_norm_sq (φ u) (φ v) (f (swapAt u v η)) (holeSign s u v η • f η)
          have hsmul : (φ u : ℝ) • (holeSign s u v η • f η) = (φ u * holeSign s u v η) • f η :=
            smul_smul _ _ _
          have hns : ‖holeSign s u v η • f η‖ ^ 2 = ‖f η‖ ^ 2 := by
            rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, holeSign_sq_eq_one, one_mul]
          rw [hsmul, hns] at hpol₀
          linarith
        · simp [huv]
      rw [Finset.mul_sum]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, sum_hop_swap u v f, sum_hop_self u v f]
      ring
    have hbv := bothVacProb_nonneg u v f
    have hsq := sq_nonneg (φ u - φ v)
    nlinarith
  have h1 := hhop x y hφx hφy hP_prod
  have h2 := hhop y x hφy hφx (by rw [mul_comm]; exact hP_prod)
  have hbv_eq := bothVacProb_comm x y f
  have hbv_nn := bothVacProb_nonneg x y f
  rw [hsplit_ord x y, hsplit_ord y x, hsplit_w x y, hsplit_w y x, ← hbv_eq]
  nlinarith

/-- Summation-by-parts lower bound on `𝔼_π[R² k'_{Iᶜ}(f)]` in terms of `𝒦[φ f]`, with zero
factor loss on the main kinetic form and boundary cost supported solely where `∇φ ≠ 0`. -/
theorem mean_kineticTouching_ge_weighted (π : Law (Region d L)) (R : ℝ)
    (f : TJConf (Sites d L) → H) :
    let φ := extProfile π
    weightedKinetic d R φ f +
      (R ^ 2 / 2) * ∑ x : Sites d L, siteOccupation x f *
        (∑ y ∈ Finset.univ.filter (fun y => (torusGraph d.toNat L).Adj x y),
          ((φ y ^ 2 - φ x ^ 2) - (φ y - φ x) ^ 2)) ≤
      π.mean (fun I => R ^ 2 * kineticTouching d Iᶜ f) := by
  intro φ
  let P : Sites d L × Sites d L → ℝ := fun e =>
    π.mean (fun I => if e.1 ∈ Iᶜ ∨ e.2 ∈ Iᶜ then (1 : ℝ) else 0)
  have hmean_eq : π.mean (fun I => R ^ 2 * kineticTouching d Iᶜ f) =
      R ^ 2 * ∑ e ∈ bonds d L Finset.univ, P e * ordCost (stdSign _) e.1 e.2 f := by
    rw [π.mean_scale]
    congr 1
    have hI : ∀ I : Region d L, kineticTouching d Iᶜ f =
        ∑ e ∈ bonds d L Finset.univ,
          (if e.1 ∈ Iᶜ ∨ e.2 ∈ Iᶜ then (1 : ℝ) else 0) * ordCost (stdSign _) e.1 e.2 f := by
      intro I
      unfold kineticTouching bondsTouching bonds
      simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.filter_filter]
    simp_rw [hI, π.mean_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold P Law.mean
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun I _ => by ring
  rw [hmean_eq]
  unfold weightedKinetic
  have hswap_bonds : ∀ g : Sites d L × Sites d L → ℝ,
      ∑ e ∈ bonds d L Finset.univ, g (e.2, e.1) = ∑ e ∈ bonds d L Finset.univ, g e := by
    intro g
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
    · intro e he
      rw [bonds, Finset.mem_filter] at he ⊢
      exact ⟨by simp, he.2.symm⟩
    · intro e he
      rw [bonds, Finset.mem_filter] at he ⊢
      exact ⟨by simp, he.2.symm⟩
    · intro e _; cases e; rfl
    · intro e _; cases e; rfl
    · intro e _; rfl
  have hP_symm : ∀ e : Sites d L × Sites d L, P (e.2, e.1) = P e := by
    intro e
    unfold P
    congr 1
    funext I
    simp [or_comm]
  have hP_avg : ∀ e : Sites d L × Sites d L, (φ e.1 ^ 2 + φ e.2 ^ 2) / 2 ≤ P e := by
    intro e
    have h1 : φ e.1 ^ 2 ≤ P e := by
      dsimp only [φ]
      rw [extProfile_sq]
      exact π.mean_le fun I _ => by
        by_cases h : e.1 ∈ Iᶜ <;> simp [h]
        split_ifs <;> norm_num
    have h2 : φ e.2 ^ 2 ≤ P e := by
      dsimp only [φ]
      rw [extProfile_sq]
      exact π.mean_le fun I _ => by
        by_cases h : e.2 ∈ Iᶜ <;> simp [h]
        split_ifs <;> norm_num
    linarith
  have hdouble : 2 * ∑ e ∈ bonds d L Finset.univ, P e * ordCost (stdSign _) e.1 e.2 f =
      ∑ e ∈ bonds d L Finset.univ,
        P e * (ordCost (stdSign _) e.1 e.2 f + ordCost (stdSign _) e.2 e.1 f) := by
    have hrev := hswap_bonds (fun e => P e * ordCost (stdSign _) e.1 e.2 f)
    simp_rw [hP_symm] at hrev
    rw [two_mul]
    conv_lhs => arg 2; rw [← hrev]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hpair_sum : ∑ e ∈ bonds d L Finset.univ,
      P e * (ordCost (stdSign _) e.1 e.2 f + ordCost (stdSign _) e.2 e.1 f) ≥
      2 * ∑ e ∈ bonds d L Finset.univ, weightedOrdCost (stdSign _) φ e.1 e.2 f +
        ∑ x : Sites d L, siteOccupation x f *
          (∑ y ∈ Finset.univ.filter (fun y => (torusGraph d.toNat L).Adj x y),
            ((φ y ^ 2 - φ x ^ 2) - (φ y - φ x) ^ 2)) := by
    have hstep := Finset.sum_le_sum (s := bonds d L Finset.univ) fun e _ =>
      ordCost_weighted_pair_lower (stdSign _) φ e.1 e.2 (extProfile_nonneg π e.1)
        (extProfile_nonneg π e.2) (hP_avg e) f
    have hw_symm := hswap_bonds (fun e => weightedOrdCost (stdSign _) φ e.1 e.2 f)
    have hrem_eq : ∑ e ∈ bonds d L Finset.univ,
        (-(1 / 4) * (φ e.2 ^ 2 - φ e.1 ^ 2) * (siteOccupation e.2 f - siteOccupation e.1 f) -
         (1 / 4) * (φ e.1 - φ e.2) ^ 2 * (siteOccupation e.2 f + siteOccupation e.1 f) -
         (1 / 4) * (φ e.1 ^ 2 - φ e.2 ^ 2) * (siteOccupation e.1 f - siteOccupation e.2 f) -
         (1 / 4) * (φ e.2 - φ e.1) ^ 2 * (siteOccupation e.1 f + siteOccupation e.2 f)) =
        ∑ x : Sites d L, siteOccupation x f *
          (∑ y ∈ Finset.univ.filter (fun y => (torusGraph d.toNat L).Adj x y),
            ((φ y ^ 2 - φ x ^ 2) - (φ y - φ x) ^ 2)) := by
      have halg : ∀ e : Sites d L × Sites d L,
          (-(1 / 4) * (φ e.2 ^ 2 - φ e.1 ^ 2) * (siteOccupation e.2 f - siteOccupation e.1 f) -
           (1 / 4) * (φ e.1 - φ e.2) ^ 2 * (siteOccupation e.2 f + siteOccupation e.1 f) -
           (1 / 4) * (φ e.1 ^ 2 - φ e.2 ^ 2) * (siteOccupation e.1 f - siteOccupation e.2 f) -
           (1 / 4) * (φ e.2 - φ e.1) ^ 2 * (siteOccupation e.1 f + siteOccupation e.2 f)) =
          (1 / 2) * (siteOccupation e.1 f * ((φ e.2 ^ 2 - φ e.1 ^ 2) - (φ e.2 - φ e.1) ^ 2)) +
          (1 / 2) * (siteOccupation e.2 f * ((φ e.1 ^ 2 - φ e.2 ^ 2) - (φ e.1 - φ e.2) ^ 2)) := by
        intro e; ring
      simp_rw [halg, Finset.sum_add_distrib]
      have h2eq := hswap_bonds (fun e =>
        (1 / 2) * (siteOccupation e.1 f * ((φ e.2 ^ 2 - φ e.1 ^ 2) - (φ e.2 - φ e.1) ^ 2)))
      dsimp only [Prod.swap] at h2eq
      rw [h2eq]
      have hsum1 : ∑ e ∈ bonds d L Finset.univ,
          siteOccupation e.1 f * ((φ e.2 ^ 2 - φ e.1 ^ 2) - (φ e.2 - φ e.1) ^ 2) =
          ∑ x : Sites d L, siteOccupation x f *
            (∑ y ∈ Finset.univ.filter (fun y => (torusGraph d.toNat L).Adj x y),
              ((φ y ^ 2 - φ x ^ 2) - (φ y - φ x) ^ 2)) := by
        unfold bonds
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_filter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      rw [← Finset.sum_add_distrib]
      calc
        ∑ x ∈ bonds d L Finset.univ,
            ((1 / 2) * (siteOccupation x.1 f * ((φ x.2 ^ 2 - φ x.1 ^ 2) - (φ x.2 - φ x.1) ^ 2)) +
             (1 / 2) * (siteOccupation x.1 f * ((φ x.2 ^ 2 - φ x.1 ^ 2) - (φ x.2 - φ x.1) ^ 2)))
          = ∑ e ∈ bonds d L Finset.univ,
              siteOccupation e.1 f * ((φ e.2 ^ 2 - φ e.1 ^ 2) - (φ e.2 - φ e.1) ^ 2) :=
            Finset.sum_congr rfl fun e _ => by ring
        _ = _ := hsum1
    have hsplit_lhs : ∀ e : Sites d L × Sites d L,
        weightedOrdCost (stdSign _) φ e.1 e.2 f + weightedOrdCost (stdSign _) φ e.2 e.1 f -
          (1 / 4) * (φ e.2 ^ 2 - φ e.1 ^ 2) * (siteOccupation e.2 f - siteOccupation e.1 f) -
          (1 / 4) * (φ e.1 - φ e.2) ^ 2 * (siteOccupation e.2 f + siteOccupation e.1 f) -
          (1 / 4) * (φ e.1 ^ 2 - φ e.2 ^ 2) * (siteOccupation e.1 f - siteOccupation e.2 f) -
          (1 / 4) * (φ e.2 - φ e.1) ^ 2 * (siteOccupation e.1 f + siteOccupation e.2 f) =
        weightedOrdCost (stdSign _) φ e.1 e.2 f + weightedOrdCost (stdSign _) φ e.2 e.1 f +
          (-(1 / 4) * (φ e.2 ^ 2 - φ e.1 ^ 2) * (siteOccupation e.2 f - siteOccupation e.1 f) -
           (1 / 4) * (φ e.1 - φ e.2) ^ 2 * (siteOccupation e.2 f + siteOccupation e.1 f) -
           (1 / 4) * (φ e.1 ^ 2 - φ e.2 ^ 2) * (siteOccupation e.1 f - siteOccupation e.2 f) -
           (1 / 4) * (φ e.2 - φ e.1) ^ 2 * (siteOccupation e.1 f + siteOccupation e.2 f)) :=
      fun _ => by ring
    simp_rw [hsplit_lhs, Finset.sum_add_distrib] at hstep
    dsimp only [Prod.swap] at hw_symm
    rw [hw_symm, hrem_eq] at hstep
    linarith
  have hmul := mul_le_mul_of_nonneg_left hpair_sum (show 0 ≤ R ^ 2 / 2 by positivity)
  rw [← hdouble] at hmul
  linarith

/-- Many-body IMS partition of `𝒦[φ f]` along `ψ² + ψ̃² = 1` with `|φ| ≤ 1`. -/
theorem weightedKinetic_ims (R : ℝ) (φ ψ ψt : Sites d L → ℝ)
    (hφ : ∀ x, |φ x| ≤ 1) (hpart : ∀ x, ψ x ^ 2 + ψt x ^ 2 = 1)
    (f : TJConf (Sites d L) → H) :
    weightedKinetic d R (fun x => φ x * ψ x) f +
      weightedKinetic d R (fun x => φ x * ψt x) f -
      (R ^ 2 / 2) * ∑ x : Sites d L, siteOccupation x f *
        (∑ y ∈ Finset.univ.filter (fun y => (torusGraph d.toNat L).Adj x y),
          ((ψ y - ψ x) ^ 2 + (ψt y - ψt x) ^ 2)) ≤
      weightedKinetic d R φ f := by
  have hφ_sq : ∀ x, φ x ^ 2 ≤ 1 := fun x => by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hφ x)
  have hbond : ∀ e ∈ bonds d L Finset.univ,
      weightedOrdCost (stdSign _) (fun x => φ x * ψ x) e.1 e.2 f +
        weightedOrdCost (stdSign _) (fun x => φ x * ψt x) e.1 e.2 f ≤
      weightedOrdCost (stdSign _) φ e.1 e.2 f +
        (1 / 4) * ((ψ e.2 - ψ e.1) ^ 2 + (ψt e.2 - ψt e.1) ^ 2) *
          (siteOccupation e.2 f + siteOccupation e.1 f) := by
    intro e _
    rcases e with ⟨x, y⟩
    have hsplit : ∀ g : Sites d L → ℝ, weightedOrdCost (stdSign _) g x y f =
        g x ^ 2 * bothVacProb x y f +
        ∑ η, if η x = none ∧ η y ≠ none then
          (1 / 2) * ‖g y • f (swapAt x y η) - (g x * holeSign (stdSign _) x y η) • f η‖ ^ 2 else 0 := by
      intro g
      unfold weightedOrdCost bothVacProb
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun η _ => ?_
      by_cases hx : η x = none <;> by_cases hy : η y = none <;> simp [hx, hy]
    rw [hsplit (fun z => φ z * ψ z), hsplit (fun z => φ z * ψt z), hsplit φ]
    have hbv : (φ x * ψ x) ^ 2 * bothVacProb x y f + (φ x * ψt x) ^ 2 * bothVacProb x y f =
        φ x ^ 2 * bothVacProb x y f := by
      linear_combination φ x ^ 2 * bothVacProb x y f * hpart x
    have hhop : ∀ η : TJConf (Sites d L),
        (if η x = none ∧ η y ≠ none then
          (1 / 2) * ‖(φ y * ψ y) • f (swapAt x y η) -
            ((φ x * ψ x) * holeSign (stdSign _) x y η) • f η‖ ^ 2 else 0) +
        (if η x = none ∧ η y ≠ none then
          (1 / 2) * ‖(φ y * ψt y) • f (swapAt x y η) -
            ((φ x * ψt x) * holeSign (stdSign _) x y η) • f η‖ ^ 2 else 0) ≤
        (if η x = none ∧ η y ≠ none then
          (1 / 2) * ‖φ y • f (swapAt x y η) -
            (φ x * holeSign (stdSign _) x y η) • f η‖ ^ 2 else 0) +
        (1 / 4) * ((ψ y - ψ x) ^ 2 + (ψt y - ψt x) ^ 2) *
          ((if η x = none ∧ η y ≠ none then ‖f (swapAt x y η)‖ ^ 2 else 0) +
           (if η x = none ∧ η y ≠ none then ‖f η‖ ^ 2 else 0)) := by
      intro η
      by_cases hxy : η x = none ∧ η y ≠ none
      · simp only [ite_eq_left hxy]
        let u : H := φ y • f (swapAt x y η)
        let w : H := (φ x * holeSign (stdSign _) x y η) • f η
        have hims := ims_norm_sq (hpart x) (hpart y) u w
        have he1 : ψ y • u - ψ x • w =
            (φ y * ψ y) • f (swapAt x y η) - ((φ x * ψ x) * holeSign (stdSign _) x y η) • f η := by
          dsimp only [u, w]
          rw [smul_smul, smul_smul]
          congr 1 <;> [rw [mul_comm (ψ y)]; rw [show ψ x * (φ x * holeSign (stdSign _) x y η) =
            (φ x * ψ x) * holeSign (stdSign _) x y η by ring]]
        have he2 : ψt y • u - ψt x • w =
            (φ y * ψt y) • f (swapAt x y η) - ((φ x * ψt x) * holeSign (stdSign _) x y η) • f η := by
          dsimp only [u, w]
          rw [smul_smul, smul_smul]
          congr 1 <;> [rw [mul_comm (ψt y)]; rw [show ψt x * (φ x * holeSign (stdSign _) x y η) =
            (φ x * ψt x) * holeSign (stdSign _) x y η by ring]]
        rw [he1, he2] at hims
        have hu_le : ‖u‖ ^ 2 ≤ ‖f (swapAt x y η)‖ ^ 2 := by
          dsimp only [u]
          rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
          exact mul_le_of_le_one_left (sq_nonneg _) (hφ_sq y)
        have hw_le : ‖w‖ ^ 2 ≤ ‖f η‖ ^ 2 := by
          dsimp only [w]
          rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, holeSign_sq_eq_one, mul_one]
          exact mul_le_of_le_one_left (sq_nonneg _) (hφ_sq x)
        have hnn' : 0 ≤ (ψ y - ψ x) ^ 2 + (ψt y - ψt x) ^ 2 := by positivity
        have hsum_le := mul_le_mul_of_nonneg_left (add_le_add hu_le hw_le) hnn'
        linarith
      · simp [hxy]
    have hsum_hop := Finset.sum_le_sum (s := Finset.univ) fun η _ => hhop η
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      sum_hop_swap x y f, sum_hop_self x y f] at hsum_hop
    have hbv_nn := bothVacProb_nonneg x y f
    have hnn' : 0 ≤ (ψ y - ψ x) ^ 2 + (ψt y - ψt x) ^ 2 := by positivity
    nlinarith
  have hsum := Finset.sum_le_sum hbond
  simp_rw [Finset.sum_add_distrib] at hsum
  have hswap_bonds : ∀ g : Sites d L × Sites d L → ℝ,
      ∑ e ∈ bonds d L Finset.univ, g (e.2, e.1) = ∑ e ∈ bonds d L Finset.univ, g e := by
    intro g
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_
      (fun e _ => by cases e; rfl) (fun e _ => by cases e; rfl) (fun _ _ => rfl)
    · intro e he; rw [bonds, Finset.mem_filter] at he ⊢; exact ⟨by simp, he.2.symm⟩
    · intro e he; rw [bonds, Finset.mem_filter] at he ⊢; exact ⟨by simp, he.2.symm⟩
  have hrem_eq : ∑ e ∈ bonds d L Finset.univ,
      (1 / 4) * ((ψ e.2 - ψ e.1) ^ 2 + (ψt e.2 - ψt e.1) ^ 2) *
        (siteOccupation e.2 f + siteOccupation e.1 f) =
      (1 / 2) * ∑ x : Sites d L, siteOccupation x f *
        (∑ y ∈ Finset.univ.filter (fun y => (torusGraph d.toNat L).Adj x y),
          ((ψ y - ψ x) ^ 2 + (ψt y - ψt x) ^ 2)) := by
    have halg : ∀ e : Sites d L × Sites d L,
        (1 / 4) * ((ψ e.2 - ψ e.1) ^ 2 + (ψt e.2 - ψt e.1) ^ 2) *
          (siteOccupation e.2 f + siteOccupation e.1 f) =
        (1 / 4) * (siteOccupation e.2 f * ((ψ e.1 - ψ e.2) ^ 2 + (ψt e.1 - ψt e.2) ^ 2)) +
        (1 / 4) * (siteOccupation e.1 f * ((ψ e.2 - ψ e.1) ^ 2 + (ψt e.2 - ψt e.1) ^ 2)) :=
      fun _ => by ring
    refine (Finset.sum_congr rfl fun e _ => halg e).trans ?_
    rw [Finset.sum_add_distrib]
    have hrev := hswap_bonds (fun e =>
      (1 / 4) * (siteOccupation e.1 f * ((ψ e.2 - ψ e.1) ^ 2 + (ψt e.2 - ψt e.1) ^ 2)))
    dsimp only [Prod.swap] at hrev
    rw [hrev, ← Finset.sum_add_distrib]
    calc
      ∑ e ∈ bonds d L Finset.univ,
          ((1 / 4) * (siteOccupation e.1 f * ((ψ e.2 - ψ e.1) ^ 2 + (ψt e.2 - ψt e.1) ^ 2)) +
           (1 / 4) * (siteOccupation e.1 f * ((ψ e.2 - ψ e.1) ^ 2 + (ψt e.2 - ψt e.1) ^ 2)))
        = (1 / 2) * ∑ e ∈ bonds d L Finset.univ,
            siteOccupation e.1 f * ((ψ e.2 - ψ e.1) ^ 2 + (ψt e.2 - ψt e.1) ^ 2) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          congr 1
          conv_lhs =>
            unfold bonds
            rw [Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter]
  rw [hrem_eq] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (sq_nonneg R)
  unfold weightedKinetic
  linarith

/-- **Equation (4.10):** Exterior cutoff and high-kinetic-zone separation for any state `f`,
surface law `π`, Lipschitz cutoffs `ψ, ψ̃` with `ψ² + ψ̃² = 1` and `extProfile π = 1` on `supp ψ̃`,
localized to `S₂`. -/
theorem mean_kineticTouching_ge_cutoffs (π : Law (Region d L)) (R : ℝ)
    {δ' C_φ C_ψ s₁ : ℝ} (hR : 0 < R) (hs₁ : 0 < s₁) (hδ' : 0 ≤ δ')
    (_hCφ : 0 ≤ C_φ) (_hCψ : 0 ≤ C_ψ)
    (ψ ψt : Sites d L → ℝ) (hpart : ∀ x, ψ x ^ 2 + ψt x ^ 2 = 1)
    (hsupp : ∀ x, ψt x ≠ 0 → extProfile π x = 1)
    (S₂ : Region d L)
    (hloc : ∀ x, x ∉ S₂ →
      ∀ y, (torusGraph d.toNat L).Adj x y →
        extProfile π y = extProfile π x ∧ ψ y = ψ x ∧ ψt y = ψt x)
    (hφ_lip : ∀ x ∈ S₂, ∀ y, (torusGraph d.toNat L).Adj x y →
      |extProfile π y - extProfile π x| ≤ C_φ / (s₁ * R))
    (hφ_lap : ∀ x ∈ S₂,
      |∑ y ∈ Finset.univ.filter (fun y => (torusGraph d.toNat L).Adj x y),
        (extProfile π y ^ 2 - extProfile π x ^ 2)| ≤ C_φ / (s₁ * R) ^ 2)
    (hψ_lip : ∀ x ∈ S₂, ∀ y, (torusGraph d.toNat L).Adj x y →
      |ψ y - ψ x| ≤ C_ψ / (s₁ * R) ∧ |ψt y - ψt x| ≤ C_ψ / (s₁ * R))
    (f : TJConf (Sites d L) → H) :
    (1 - δ') * weightedKinetic d R (fun x => extProfile π x * ψ x) f +
      weightedKinetic d R ψt f -
      ((C_φ / 2 + d.toReal * C_φ ^ 2 + 2 * d.toReal * C_ψ ^ 2) / s₁ ^ 2) * occupation d S₂ f ≤
      π.mean (fun I => R ^ 2 * kineticTouching d Iᶜ f) := by
  let φ := extProfile π
  have h1 := mean_kineticTouching_ge_weighted π R f
  have hφ_abs : ∀ x, |φ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (extProfile_nonneg π x)]
    exact extProfile_le_one π x
  have h2 := weightedKinetic_ims R φ ψ ψt hφ_abs hpart f
  have hψt_eq : (fun x => φ x * ψt x) = ψt := by
    funext x
    by_cases h0 : ψt x = 0
    · simp [h0]
    · change extProfile π x * ψt x = ψt x
      rw [hsupp x h0, one_mul]
  rw [hψt_eq] at h2
  have hdrop : (1 - δ') * weightedKinetic d R (fun x => φ x * ψ x) f ≤
      weightedKinetic d R (fun x => φ x * ψ x) f := by
    have hnn := weightedKinetic_nonneg (d := d) R (fun x => φ x * ψ x) f
    linarith [mul_nonneg hδ' hnn]
  have hdeg : ∀ x : Sites d L,
      ((Finset.univ.filter (fun y => (torusGraph d.toNat L).Adj x y)).card : ℝ) ≤
        2 * d.toReal := by
    intro x
    have hc : (Finset.univ.filter (fun y => (torusGraph d.toNat L).Adj x y)).card ≤
        2 * d.toNat := torus_degLe d.toNat L x
    have hd : (d.toNat : ℝ) = d.toReal := by cases d <;> norm_num [Dim.toNat, Dim.toReal]
    rw [← hd]
    exact_mod_cast hc
  have herr :
      (R ^ 2 / 2) * ∑ x : Sites d L, siteOccupation x f *
        (∑ y ∈ Finset.univ.filter (fun y => (torusGraph d.toNat L).Adj x y),
          ((ψ y - ψ x) ^ 2 + (ψt y - ψt x) ^ 2)) -
      (R ^ 2 / 2) * ∑ x : Sites d L, siteOccupation x f *
        (∑ y ∈ Finset.univ.filter (fun y => (torusGraph d.toNat L).Adj x y),
          ((φ y ^ 2 - φ x ^ 2) - (φ y - φ x) ^ 2)) ≤
      ((C_φ / 2 + d.toReal * C_φ ^ 2 + 2 * d.toReal * C_ψ ^ 2) / s₁ ^ 2) *
        occupation d S₂ f := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hpoint_sub : ∀ x : Sites d L,
        siteOccupation x f *
          (∑ y ∈ Finset.univ.filter (fun y => (torusGraph d.toNat L).Adj x y),
            ((ψ y - ψ x) ^ 2 + (ψt y - ψt x) ^ 2)) -
        siteOccupation x f *
          (∑ y ∈ Finset.univ.filter (fun y => (torusGraph d.toNat L).Adj x y),
            ((φ y ^ 2 - φ x ^ 2) - (φ y - φ x) ^ 2)) =
        siteOccupation x f *
          (∑ y ∈ Finset.univ.filter (fun y => (torusGraph d.toNat L).Adj x y),
            ((ψ y - ψ x) ^ 2 + (ψt y - ψt x) ^ 2) -
           ∑ y ∈ Finset.univ.filter (fun y => (torusGraph d.toNat L).Adj x y),
            ((φ y ^ 2 - φ x ^ 2) - (φ y - φ x) ^ 2)) := fun _ => (mul_sub _ _ _).symm
    simp_rw [hpoint_sub]
    rw [← sum_siteOccupation_eq S₂ f, Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ S₂)]
    · refine Finset.sum_le_sum fun x hxS => ?_
      let N := Finset.univ.filter (fun y => (torusGraph d.toNat L).Adj x y)
      have hψ_sum : ∑ y ∈ N, ((ψ y - ψ x) ^ 2 + (ψt y - ψt x) ^ 2) ≤
          2 * d.toReal * (2 * (C_ψ / (s₁ * R)) ^ 2) := by
        calc
          ∑ y ∈ N, ((ψ y - ψ x) ^ 2 + (ψt y - ψt x) ^ 2)
            ≤ ∑ _y ∈ N, (2 * (C_ψ / (s₁ * R)) ^ 2) := by
              refine Finset.sum_le_sum fun y hy => ?_
              obtain ⟨h1', h2'⟩ := hψ_lip x hxS y (Finset.mem_filter.mp hy).2
              have s1 : (ψ y - ψ x) ^ 2 ≤ (C_ψ / (s₁ * R)) ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1' 2
              have s2 : (ψt y - ψt x) ^ 2 ≤ (C_ψ / (s₁ * R)) ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2' 2
              linarith
          _ = (N.card : ℝ) * (2 * (C_ψ / (s₁ * R)) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * d.toReal * (2 * (C_ψ / (s₁ * R)) ^ 2) :=
              mul_le_mul_of_nonneg_right (hdeg x) (by positivity)
      have hφ_sq_sum : ∑ y ∈ N, (φ y - φ x) ^ 2 ≤
          2 * d.toReal * (C_φ / (s₁ * R)) ^ 2 := by
        calc
          ∑ y ∈ N, (φ y - φ x) ^ 2 ≤ ∑ _y ∈ N, (C_φ / (s₁ * R)) ^ 2 := by
            refine Finset.sum_le_sum fun y hy => ?_
            have h1' := hφ_lip x hxS y (Finset.mem_filter.mp hy).2
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) h1' 2
          _ = (N.card : ℝ) * (C_φ / (s₁ * R)) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * d.toReal * (C_φ / (s₁ * R)) ^ 2 :=
            mul_le_mul_of_nonneg_right (hdeg x) (by positivity)
      have hφ_lap_le : -(∑ y ∈ N, (φ y ^ 2 - φ x ^ 2)) ≤ C_φ / (s₁ * R) ^ 2 :=
        (neg_le_abs _).trans (hφ_lap x hxS)
      have htot_x : ∑ y ∈ N, ((ψ y - ψ x) ^ 2 + (ψt y - ψt x) ^ 2) -
          ∑ y ∈ N, ((φ y ^ 2 - φ x ^ 2) - (φ y - φ x) ^ 2) ≤
          C_φ / (s₁ * R) ^ 2 + 2 * d.toReal * (C_φ / (s₁ * R)) ^ 2 +
            2 * d.toReal * (2 * (C_ψ / (s₁ * R)) ^ 2) := by
        rw [Finset.sum_sub_distrib]
        linarith
      have hscale : (R ^ 2 / 2) * (C_φ / (s₁ * R) ^ 2 + 2 * d.toReal * (C_φ / (s₁ * R)) ^ 2 +
          2 * d.toReal * (2 * (C_ψ / (s₁ * R)) ^ 2)) =
          (C_φ / 2 + d.toReal * C_φ ^ 2 + 2 * d.toReal * C_ψ ^ 2) / s₁ ^ 2 := by
        field_simp [hR.ne', hs₁.ne']
      have hocc_nn := siteOccupation_nonneg x f
      calc
        (R ^ 2 / 2) * (siteOccupation x f *
          (∑ y ∈ N, ((ψ y - ψ x) ^ 2 + (ψt y - ψt x) ^ 2) -
           ∑ y ∈ N, ((φ y ^ 2 - φ x ^ 2) - (φ y - φ x) ^ 2)))
          = siteOccupation x f * ((R ^ 2 / 2) *
            (∑ y ∈ N, ((ψ y - ψ x) ^ 2 + (ψt y - ψt x) ^ 2) -
             ∑ y ∈ N, ((φ y ^ 2 - φ x ^ 2) - (φ y - φ x) ^ 2))) := by ring
        _ ≤ siteOccupation x f * ((R ^ 2 / 2) *
            (C_φ / (s₁ * R) ^ 2 + 2 * d.toReal * (C_φ / (s₁ * R)) ^ 2 +
              2 * d.toReal * (2 * (C_ψ / (s₁ * R)) ^ 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left htot_x (by positivity)) hocc_nn
        _ = ((C_φ / 2 + d.toReal * C_φ ^ 2 + 2 * d.toReal * C_ψ ^ 2) / s₁ ^ 2) *
            siteOccupation x f := by rw [hscale]; ring
    · intro x _ hxS
      have hzero1 : ∑ y ∈ Finset.univ.filter (fun y => (torusGraph d.toNat L).Adj x y),
          ((ψ y - ψ x) ^ 2 + (ψt y - ψt x) ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun y hy => ?_
        obtain ⟨_, h1', h2'⟩ := hloc x hxS y (Finset.mem_filter.mp hy).2
        simp [h1', h2']
      have hzero2 : ∑ y ∈ Finset.univ.filter (fun y => (torusGraph d.toNat L).Adj x y),
          ((φ y ^ 2 - φ x ^ 2) - (φ y - φ x) ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun y hy => ?_
        obtain ⟨h0', _, _⟩ := hloc x hxS y (Finset.mem_filter.mp hy).2
        simp [φ, h0']
      simp [hzero1, hzero2]
  dsimp only at h1
  linarith only [h1, h2, hdrop, herr]

end ManyBodyCutoffs

/-! ### Part 3: Support-preserving one-body scaling, Equation (4.11), and Step 4 -/

section OneBodyCutoffs

variable {d : Dim} {L : ℕ} [NeZero L]

private lemma full_cut_identity (p : Pair d L) (u : Sites d L → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) :
    let D := Pair.multiplier d L u
    let E := Pair.multiplier d L (fun x => Real.sqrt (1 - u x ^ 2))
    let P := spinProjection (d := d) p.Ω p.χ
    P = D * P * Dᴴ + E * P * Eᴴ := by
  dsimp only
  ext ⟨x, i⟩ ⟨y, j⟩
  rw [Matrix.add_apply, Pair.multiplier_entry, Pair.multiplier_entry]
  by_cases hxy : x = y
  · subst hxy
    have hsq : (u x : ℂ) ^ 2 + (Real.sqrt (1 - u x ^ 2) : ℂ) ^ 2 = 1 := by
      norm_cast
      rw [Real.sq_sqrt (by nlinarith [(hu x).1, (hu x).2])]
      ring
    by_cases hx : x ∈ p.Ω
    · simp only [spinProjection, hx, and_self, Matrix.of_apply, ↓reduceIte]
      linear_combination (rankOneProj (p.χ x) i j) * hsq.symm
    · simp [spinProjection, hx]
  · simp [spinProjection, hxy]

/-- Multiply the rows of `p.F` by `u : Sites d L → [0, 1]` while keeping `p.Ω` and `p.χ`
unchanged, modelling `(u Γ u, P)` in Section 4.4 and Section 5. -/
def scalePair (p : Pair d L) (u : Sites d L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) :
    Pair d L where
  Ω := p.Ω
  χ := p.χ
  unit := p.unit
  F := Pair.multiplier d L u * p.F
  cap := by
    rw [full_cut_identity p u hu]
    let D := Pair.multiplier d L u
    let E := Pair.multiplier d L (fun x => Real.sqrt (1 - u x ^ 2))
    have h := (p.cap.mul_mul_conjTranspose_same D).add
      (p.proj_positive.mul_mul_conjTranspose_same E)
    rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_eq_add_sub] at h
    rw [Matrix.conjTranspose_mul]
    simpa only [D, E, Matrix.mul_assoc] using h

@[simp] lemma scalePair_Ω (p : Pair d L) (u : Sites d L → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) : (scalePair p u hu).Ω = p.Ω := rfl

@[simp] lemma scalePair_χ (p : Pair d L) (u : Sites d L → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) : (scalePair p u hu).χ = p.χ := rfl

lemma scalePair_F_apply (p : Pair d L) (u : Sites d L → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) (x : Sites d L) (i : Fin 2) (k : Orb d L) :
    (scalePair p u hu).F (x, i) k = (u x : ℂ) * p.F (x, i) k := by
  simp [scalePair, Pair.multiplier, Matrix.diagonal_mul]

lemma scalePair_Γ_apply (p : Pair d L) (u : Sites d L → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) (a b : Orb d L) :
    (scalePair p u hu).Γ a b = (u a.1 : ℂ) * p.Γ a b * (u b.1 : ℂ) := by
  rw [← Pair.multiplier_entry (d := d) u p.Γ a b]
  simp only [Pair.Γ, scalePair, Matrix.conjTranspose_mul, Matrix.mul_assoc]

@[simp] lemma scalePair_siteP (p : Pair d L) (u : Sites d L → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) (x : Sites d L) :
    (scalePair p u hu).siteP x = p.siteP x := rfl

@[simp] lemma scalePair_line (p : Pair d L) (u : Sites d L → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) (x : Sites d L) :
    (scalePair p u hu).line x = p.line x := rfl

lemma scalePair_localTrace (p : Pair d L) (u : Sites d L → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) (Y : Region d L) :
    (scalePair p u hu).localTrace Y =
      ∑ x ∈ Y, u x ^ 2 * ∑ i, (p.Γ (x, i) (x, i)).re := by
  unfold Pair.localTrace
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scalePair_Γ_apply]
  have h : (u x : ℂ) * p.Γ (x, i) (x, i) * (u x : ℂ) =
      ((u x ^ 2 : ℝ) : ℂ) * p.Γ (x, i) (x, i) := by push_cast; ring
  rw [h, Complex.re_ofReal_mul]

lemma scalePair_localTrace_le (p : Pair d L) (u : Sites d L → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) (Y : Region d L) :
    (scalePair p u hu).localTrace Y ≤ p.localTrace Y := by
  rw [scalePair_localTrace, Pair.localTrace]
  refine Finset.sum_le_sum fun x _ => ?_
  have hdiag : 0 ≤ ∑ i, (p.Γ (x, i) (x, i)).re :=
    Finset.sum_nonneg fun i _ =>
      (Complex.nonneg_iff.mp (p.positive.diag_nonneg (i := (x, i)))).1
  have hu2 : u x ^ 2 ≤ 1 := pow_le_one₀ (hu x).1 (hu x).2
  exact mul_le_of_le_one_left hdiag hu2

lemma scalePair_scalePair (p : Pair d L) (v u : Sites d L → ℝ)
    (hv : ∀ x, v x ∈ Set.Icc (0 : ℝ) 1) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) :
    scalePair (scalePair p v hv) u hu =
      scalePair p (fun x => u x * v x) (fun x =>
        ⟨mul_nonneg (hu x).1 (hv x).1, mul_le_of_le_one_right (hu x).1 (hv x).2 |>.trans (hu x).2⟩) := by
  cases p
  simp only [scalePair, ← Matrix.mul_assoc]
  congr 1
  ext ⟨x, i⟩ ⟨y, j⟩
  by_cases h : (x, i) = (y, j)
  · cases Prod.mk.inj h
    simp [Pair.multiplier]
  · simp [Pair.multiplier]

lemma mean_localTrace_compl (π : Law (Region d L)) (p : Pair d L) :
    π.mean (fun I => p.localTrace Iᶜ) =
      (scalePair p (extProfile π) (extProfile_mem_Icc π)).localTrace Finset.univ := by
  rw [scalePair_localTrace]
  have hI : ∀ I : Region d L, p.localTrace Iᶜ =
      ∑ x : Sites d L, (if x ∈ Iᶜ then (1 : ℝ) else 0) * ∑ i, (p.Γ (x, i) (x, i)).re := by
    intro I
    unfold Pair.localTrace
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [hI, π.mean_sum Finset.univ, extProfile_sq]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold Law.mean
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun I _ => by ring

/-- In three dimensions, `p.cap` implies that every column of `p.F` at site `x` lies in the
range of the orthogonal projection `p.line x = p.siteP x`. -/
lemma line_mulVec_F_d3 (p : Pair .d3 L) (x : Sites .d3 L) (k : Orb .d3 L) :
    p.line x *ᵥ (fun i => p.F (x, i) k) = fun i => p.F (x, i) k := by
  let P : Matrix (Fin 2) (Fin 2) ℂ := p.line x
  have hP : IsProj P := p.line_isProj x
  let Q : Matrix (Fin 2) (Fin 2) ℂ := 1 - P
  have hQh : Qᴴ = Q := by
    dsimp only [Q]; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.1]
  have hPQ : P * Q = 0 := by
    dsimp only [Q]; rw [Matrix.mul_sub, Matrix.mul_one, hP.2, sub_self]
  have hQ0 : Q *ᵥ (fun i => p.F (x, i) k) = 0 := by
    funext i₀
    let v : Orb .d3 L → ℂ := fun z => if z.1 = x then Q z.2 i₀ else 0
    have hPv : spinProjection (d := .d3) p.Ω p.χ *ᵥ v = 0 := by
      funext ⟨z, j⟩
      simp only [Matrix.mulVec, dotProduct, spinProjection, Matrix.of_apply, v]
      rw [Fintype.sum_prod_type]
      by_cases hzx : z = x
      · subst hzx
        rw [Finset.sum_eq_single z (fun y _ hy => by simp [hy.symm]) (by simp)]
        by_cases hz : z ∈ p.Ω
        · simp only [hz, and_self, ↓reduceIte]
          have hPeq : rankOneProj (p.χ z) = P := by
            simp [P, Pair.line, Pair.siteP, hz]
          rw [hPeq]
          change (P * Q) j i₀ = 0
          rw [hPQ]; rfl
        · simp [hz]
      · refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun l _ => ?_
        by_cases hyz : z = y
        · subst hyz; simp [hzx]
        · simp [hyz]
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp p.cap).2 v
    rw [Matrix.sub_mulVec, hPv, zero_sub, dotProduct_neg, Complex.le_def] at hpsd
    have hre : (star v ⬝ᵥ ((p.F * p.Fᴴ) *ᵥ v)).re ≤ 0 := by
      simpa using hpsd.1
    have hsum_sq : (star v ⬝ᵥ ((p.F * p.Fᴴ) *ᵥ v)).re =
        ∑ m : Orb .d3 L, ‖(p.Fᴴ *ᵥ v) m‖ ^ 2 := by
      have hst : star (p.Fᴴ *ᵥ v) = star v ᵥ* p.F := by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hst]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hsum_sq] at hre
    have hm0 : ‖(p.Fᴴ *ᵥ v) k‖ ^ 2 = 0 :=
      le_antisymm
        ((Finset.single_le_sum (fun m _ => sq_nonneg ‖(p.Fᴴ *ᵥ v) m‖) (Finset.mem_univ k)).trans hre)
        (sq_nonneg _)
    have hFk : (p.Fᴴ *ᵥ v) k = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hm0)
    have hexp : (p.Fᴴ *ᵥ v) k = star ((Q *ᵥ (fun i => p.F (x, i) k)) i₀) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, v]
      rw [Fintype.sum_prod_type,
        Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
      simp only [↓reduceIte]
      rw [star_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul']
      have hQji : Q j i₀ = star (Q i₀ j) := by
        have := congrFun (congrFun hQh j) i₀
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hQji, mul_comm]
    rw [hexp, star_eq_zero] at hFk
    exact hFk
  have hsub : (1 - P) *ᵥ (fun i => p.F (x, i) k) = 0 := hQ0
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub
  exact hsub.symm

private lemma sq2_real_polar (a b : ℝ) (z₁ z₂ : Spinor) :
    a * b * sq2 (z₁ - z₂) + (1 / 2) * (b ^ 2 - a ^ 2) * (sq2 z₁ - sq2 z₂) ≤
      sq2 ((b : ℂ) • z₁ - (a : ℂ) • z₂) := by
  have hid : sq2 ((b : ℂ) • z₁ - (a : ℂ) • z₂) =
      a * b * sq2 (z₁ - z₂) + (1 / 2) * (b ^ 2 - a ^ 2) * (sq2 z₁ - sq2 z₂) +
      (1 / 2) * (b - a) ^ 2 * (sq2 z₁ + sq2 z₂) := by
    simp only [sq2, Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hid]
  have h1 := HubbardTexture.sq2_nonneg z₁
  have h2 := HubbardTexture.sq2_nonneg z₂
  have h3 := sq_nonneg (b - a)
  nlinarith

private lemma sq2_smul_c (c : ℂ) (v : Spinor) : sq2 (c • v) = ‖c‖ ^ 2 * sq2 v := by
  simp only [sq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma sq2_orth_proj {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : IsProj P) (v : Spinor) :
    sq2 v = sq2 (P *ᵥ v) + sq2 ((1 - P) *ᵥ v) := by
  have h := HubbardPlane.sq2_sub_proj hP v
  have hsub : (1 - P) *ᵥ v = v - P *ᵥ v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [hsub]
  change sq2 v = sq2 (P *ᵥ v) + HubbardPlane.sq2 (v - P *ᵥ v)
  rw [h]
  unfold HubbardPlane.sq2 sq2
  ring

private lemma bondForm_d3_decomp {P₁ P₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hP₁ : IsProj P₁) (hP₂ : IsProj P₂) (α : ℝ)
    {u w : Spinor} (hu : P₁ *ᵥ u = u) (hw : P₂ *ᵥ w = w) :
    α * sq2 (w - u) + (1 - α) / 2 * (sq2 (P₁ *ᵥ (w - u)) + sq2 (P₂ *ᵥ (w - u))) =
      (1 / 2) * (sq2 (w - P₂ *ᵥ u) + sq2 (P₁ *ᵥ w - u) +
        α * (sq2 ((1 - P₂) *ᵥ u) + sq2 ((1 - P₁) *ᵥ w))) := by
  have ho₁ := sq2_orth_proj hP₁ (w - u)
  have ho₂ := sq2_orth_proj hP₂ (w - u)
  have hp₁ : P₁ *ᵥ (w - u) = P₁ *ᵥ w - u := by rw [Matrix.mulVec_sub, hu]
  have hp₂ : P₂ *ᵥ (w - u) = w - P₂ *ᵥ u := by rw [Matrix.mulVec_sub, hw]
  have hq₁ : (1 - P₁) *ᵥ (w - u) = (1 - P₁) *ᵥ w := by
    have hu0 : (1 - P₁) *ᵥ u = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hu, sub_self]
    rw [Matrix.mulVec_sub, hu0, sub_zero]
  have hq₂ : sq2 ((1 - P₂) *ᵥ (w - u)) = sq2 ((1 - P₂) *ᵥ u) := by
    have hw0 : (1 - P₂) *ᵥ w = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hw, sub_self]
    have h : (1 - P₂) *ᵥ (w - u) = -((1 - P₂) *ᵥ u) := by
      rw [Matrix.mulVec_sub, hw0, zero_sub]
    rw [h]
    simp [sq2]
  rw [hp₁, hq₁] at ho₁
  rw [hp₂, hq₂] at ho₂
  rw [hp₁, hp₂]
  linear_combination (α / 2) * ho₁ + (α / 2) * ho₂

private lemma scalePair_bondForm_polar_d3 (p : Pair .d3 L) (W : Window) (hα : 1 / 2 ≤ W.α)
    (φ : Sites .d3 L → ℝ) (hφ : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (x y : Sites .d3 L) (k : Orb .d3 L) {Pxy : ℝ}
    (hP0 : 0 ≤ Pxy) (hPx : Pxy ≤ φ x ^ 2) (hPy : Pxy ≤ φ y ^ 2) :
    let u : Spinor := fun i => p.F (x, i) k
    let w : Spinor := fun i => p.F (y, i) k
    Pxy * p.bondForm W x y (p.deltaColumn x y k) +
      (1 / 2) * (φ y ^ 2 - φ x ^ 2) * (sq2 w - sq2 u) ≤
      (scalePair p φ hφ).bondForm W x y ((scalePair p φ hφ).deltaColumn x y k) := by
  intro u w
  let P₁ := p.line x
  let P₂ := p.line y
  have hP₁ : IsProj P₁ := p.line_isProj x
  have hP₂ : IsProj P₂ := p.line_isProj y
  have hu : P₁ *ᵥ u = u := line_mulVec_F_d3 p x k
  have hw : P₂ *ᵥ w = w := line_mulVec_F_d3 p y k
  have hdel : p.deltaColumn x y k = w - u := rfl
  have hdel_φ : (scalePair p φ hφ).deltaColumn x y k = (φ y : ℂ) • w - (φ x : ℂ) • u := by
    funext i
    simp [Pair.deltaColumn, scalePair_F_apply, u, w]
  have hu_φ : P₁ *ᵥ ((φ x : ℂ) • u) = (φ x : ℂ) • u := by
    rw [Matrix.mulVec_smul, hu]
  have hw_φ : P₂ *ᵥ ((φ y : ℂ) • w) = (φ y : ℂ) • w := by
    rw [Matrix.mulVec_smul, hw]
  have hnot2 : ¬((Dim.d3 : Dim) = .d2 ∧ W.δ ^ 2 < HubbardPlane.projDist (p.line x) (p.line y)) := by
    simp
  have hb₁ : p.bondForm W x y (p.deltaColumn x y k) =
      (1 / 2) * (sq2 (w - P₂ *ᵥ u) + sq2 (P₁ *ᵥ w - u) +
        W.α * (sq2 ((1 - P₂) *ᵥ u) + sq2 ((1 - P₁) *ᵥ w))) := by
    unfold Pair.bondForm
    rw [ite_eq_right hnot2, hdel]
    exact bondForm_d3_decomp hP₁ hP₂ W.α hu hw
  have hb₂ : (scalePair p φ hφ).bondForm W x y ((scalePair p φ hφ).deltaColumn x y k) =
      (1 / 2) * (sq2 ((φ y : ℂ) • w - (φ x : ℂ) • (P₂ *ᵥ u)) +
        sq2 ((φ y : ℂ) • (P₁ *ᵥ w) - (φ x : ℂ) • u) +
        W.α * (φ x ^ 2 * sq2 ((1 - P₂) *ᵥ u) + φ y ^ 2 * sq2 ((1 - P₁) *ᵥ w))) := by
    unfold Pair.bondForm
    rw [scalePair_line, scalePair_line, ite_eq_right hnot2, hdel_φ,
      bondForm_d3_decomp hP₁ hP₂ W.α hu_φ hw_φ]
    have hs1 : sq2 ((1 - P₂) *ᵥ ((φ x : ℂ) • u)) = φ x ^ 2 * sq2 ((1 - P₂) *ᵥ u) := by
      rw [Matrix.mulVec_smul, sq2_smul_c, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hs2 : sq2 ((1 - P₁) *ᵥ ((φ y : ℂ) • w)) = φ y ^ 2 * sq2 ((1 - P₁) *ᵥ w) := by
      rw [Matrix.mulVec_smul, sq2_smul_c, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hs1, hs2]
  rw [hb₁, hb₂]
  have hp1 := sq2_real_polar (φ x) (φ y) w (P₂ *ᵥ u)
  have hp2 := sq2_real_polar (φ x) (φ y) (P₁ *ᵥ w) u
  have ho_u := sq2_orth_proj hP₂ u
  have ho_w := sq2_orth_proj hP₁ w
  have hP_prod : Pxy ≤ φ x * φ y := by
    have hmul : Pxy * Pxy ≤ φ x ^ 2 * φ y ^ 2 := mul_le_mul hPx hPy hP0 (sq_nonneg _)
    have hnn : 0 ≤ φ x * φ y := mul_nonneg (hφ x).1 (hφ y).1
    nlinarith [sq_nonneg (Pxy - φ x * φ y)]
  let A₁ := sq2 ((1 - P₂) *ᵥ u)
  let A₂ := sq2 ((1 - P₁) *ᵥ w)
  have hA₁_nn : 0 ≤ A₁ := HubbardTexture.sq2_nonneg _
  have hA₂_nn : 0 ≤ A₂ := HubbardTexture.sq2_nonneg _
  have hD_nn : 0 ≤ sq2 (w - P₂ *ᵥ u) + sq2 (P₁ *ᵥ w - u) :=
    add_nonneg (HubbardTexture.sq2_nonneg _) (HubbardTexture.sq2_nonneg _)
  have hA_comp : (1 / 4) * (φ y ^ 2 - φ x ^ 2) * (A₁ - A₂) +
      (W.α / 2) * (φ x ^ 2 * A₁ + φ y ^ 2 * A₂) ≥
      (W.α / 2) * Pxy * (A₁ + A₂) := by
    rcases le_total (φ x) (φ y) with hxy | hyx
    · have hsq_le : φ x ^ 2 ≤ φ y ^ 2 := pow_le_pow_left₀ (hφ x).1 hxy 2
      have hdiff_nn : 0 ≤ φ y ^ 2 - φ x ^ 2 := sub_nonneg.mpr hsq_le
      have hdiff_le : φ y ^ 2 - φ x ^ 2 ≤ φ y ^ 2 - Pxy := by linarith
      have hc1 : (W.α / 2) * Pxy * A₁ ≤
          (W.α / 2) * (φ x ^ 2 * A₁) + (1 / 4) * (φ y ^ 2 - φ x ^ 2) * A₁ := by
        have hm1 : (W.α / 2) * (Pxy * A₁) ≤ (W.α / 2) * (φ x ^ 2 * A₁) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPx hA₁_nn) (by linarith)
        have hm2 : 0 ≤ (1 / 4) * (φ y ^ 2 - φ x ^ 2) * A₁ := by positivity
        linarith
      have hc2 : (1 / 4) * (φ y ^ 2 - φ x ^ 2) * A₂ ≤ (W.α / 2) * (φ y ^ 2 - Pxy) * A₂ := by
        have hm1 : (1 / 4) * (φ y ^ 2 - φ x ^ 2) ≤ (W.α / 2) * (φ y ^ 2 - Pxy) :=
          mul_le_mul (by linarith) hdiff_le hdiff_nn (by linarith)
        exact mul_le_mul_of_nonneg_right hm1 hA₂_nn
      linarith
    · have hsq_le : φ y ^ 2 ≤ φ x ^ 2 := pow_le_pow_left₀ (hφ y).1 hyx 2
      have hdiff_nn : 0 ≤ φ x ^ 2 - φ y ^ 2 := sub_nonneg.mpr hsq_le
      have hdiff_le : φ x ^ 2 - φ y ^ 2 ≤ φ x ^ 2 - Pxy := by linarith
      have hc1 : (W.α / 2) * Pxy * A₂ ≤
          (W.α / 2) * (φ y ^ 2 * A₂) + (1 / 4) * (φ x ^ 2 - φ y ^ 2) * A₂ := by
        have hm1 : (W.α / 2) * (Pxy * A₂) ≤ (W.α / 2) * (φ y ^ 2 * A₂) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPy hA₂_nn) (by linarith)
        have hm2 : 0 ≤ (1 / 4) * (φ x ^ 2 - φ y ^ 2) * A₂ := by positivity
        linarith
      have hc2 : (1 / 4) * (φ x ^ 2 - φ y ^ 2) * A₁ ≤ (W.α / 2) * (φ x ^ 2 - Pxy) * A₁ := by
        have hm1 : (1 / 4) * (φ x ^ 2 - φ y ^ 2) ≤ (W.α / 2) * (φ x ^ 2 - Pxy) :=
          mul_le_mul (by linarith) hdiff_le hdiff_nn (by linarith)
        exact mul_le_mul_of_nonneg_right hm1 hA₁_nn
      linarith
  have hprod_comp := mul_le_mul_of_nonneg_right hP_prod hD_nn
  change Pxy * ((1 / 2) * (sq2 (w - P₂ *ᵥ u) + sq2 (P₁ *ᵥ w - u) + W.α * (A₁ + A₂))) +
    (1 / 2) * (φ y ^ 2 - φ x ^ 2) * (sq2 w - sq2 u) ≤
    (1 / 2) * (sq2 ((φ y : ℂ) • w - (φ x : ℂ) • (P₂ *ᵥ u)) +
      sq2 ((φ y : ℂ) • (P₁ *ᵥ w) - (φ x : ℂ) • u) + W.α * (φ x ^ 2 * A₁ + φ y ^ 2 * A₂))
  have hsub_uw : (1 / 2) * (φ y ^ 2 - φ x ^ 2) * (sq2 w - sq2 (P₂ *ᵥ u)) +
      (1 / 2) * (φ y ^ 2 - φ x ^ 2) * (sq2 (P₁ *ᵥ w) - sq2 u) =
      (1 / 2) * (φ y ^ 2 - φ x ^ 2) * (2 * (sq2 w - sq2 u) + A₁ - A₂) := by
    change _ = (1 / 2) * (φ y ^ 2 - φ x ^ 2) *
      (2 * (sq2 w - sq2 u) + sq2 ((1 - P₂) *ᵥ u) - sq2 ((1 - P₁) *ᵥ w))
    rw [ho_u, ho_w]
    ring
  linarith [hp1, hp2, hsub_uw, hA_comp, hprod_comp]

/-- Discrete second difference along shift `t` is bounded by `t²` times the unit-step second
difference bound on the interval between `x - (t - 1) e_a` and `x + (t - 1) e_a`. -/
lemma second_diff_step_bound {G : Type*} [AddCommGroup G] (Φ : G → ℝ) (e : G)
    {B : ℝ} (_hB : 0 ≤ B) (x : G) :
    ∀ t : ℕ, (∀ k : ℤ, |k| < (t : ℤ) → |Φ (x + k • e + e) + Φ (x + k • e - e) - 2 * Φ (x + k • e)| ≤ B) →
      |Φ (x + (t : ℕ) • e) + Φ (x - (t : ℕ) • e) - 2 * Φ x| ≤ (t : ℝ) ^ 2 * B := by
  let D : ℕ → ℝ := fun s => Φ (x + s • e) + Φ (x - s • e) - 2 * Φ x
  have hrec : ∀ s : ℕ, D (s + 1) - D s =
      (if s = 0 then 0 else D s - D (s - 1)) +
      (if s = 0 then Φ (x + e) + Φ (x - e) - 2 * Φ x
       else (Φ (x + (s : ℤ) • e + e) + Φ (x + (s : ℤ) • e - e) - 2 * Φ (x + (s : ℤ) • e)) +
            (Φ (x + (-(s : ℤ)) • e + e) + Φ (x + (-(s : ℤ)) • e - e) - 2 * Φ (x + (-(s : ℤ)) • e))) := by
    intro s
    cases s with
    | zero =>
      simp only [↓reduceIte, zero_add, D, zero_nsmul, add_zero, sub_zero, one_nsmul]
      ring
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, D]
      have hp1 : x + (m + 1 + 1 : ℕ) • e = x + ((m + 1 : ℕ) : ℤ) • e + e := by
        rw [← natCast_zsmul, Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul, add_assoc]
      have hp0 : x + (m + 1 : ℕ) • e = x + ((m + 1 : ℕ) : ℤ) • e := by
        rw [← natCast_zsmul]
      have hp_1 : x + m • e = x + ((m + 1 : ℕ) : ℤ) • e - e := by
        rw [← natCast_zsmul, Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
        abel
      have hm1 : x - (m + 1 + 1 : ℕ) • e = x + (-((m + 1 : ℕ) : ℤ)) • e - e := by
        rw [← natCast_zsmul, Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul, neg_zsmul]
        abel
      have hm0 : x - (m + 1 : ℕ) • e = x + (-((m + 1 : ℕ) : ℤ)) • e := by
        rw [← natCast_zsmul, neg_zsmul]
        abel
      have hm_1 : x - m • e = x + (-((m + 1 : ℕ) : ℤ)) • e + e := by
        rw [← natCast_zsmul, Nat.cast_add, Nat.cast_one, neg_add_rev, add_zsmul,
          neg_zsmul, neg_zsmul, one_zsmul]
        abel
      rw [hp1, hp0, hp_1, hm1, hm0, hm_1]
      ring
  have haux : ∀ t : ℕ,
      (∀ k : ℤ, |k| < (t : ℤ) → |Φ (x + k • e + e) + Φ (x + k • e - e) - 2 * Φ (x + k • e)| ≤ B) →
      |D t| ≤ (t : ℝ) ^ 2 * B ∧ (t = 0 ∨ |D t - D (t - 1)| ≤ (2 * (t : ℝ) - 1) * B) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨?_, Or.inl rfl⟩
      have hD0 : D 0 = 0 := by
        simp only [D, zero_nsmul, add_zero, sub_zero]
        ring
      rw [hD0]
      simp
    | succ s ih =>
      intro hloc
      obtain ⟨hDs, hΔs⟩ := ih (fun k hk => hloc k (hk.trans (by omega)))
      have hΔ_next : |D (s + 1) - D s| ≤ (2 * ((s + 1 : ℕ) : ℝ) - 1) * B := by
        rw [hrec s]
        cases s with
        | zero =>
          simp only [↓reduceIte, zero_add]
          have h0 := hloc 0 (by norm_num)
          simp only [zero_zsmul, add_zero] at h0
          push_cast
          linarith
        | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hprev : |D (m + 1) - D m| ≤ (2 * ((m + 1 : ℕ) : ℝ) - 1) * B :=
            hΔs.resolve_left (Nat.succ_ne_zero m)
          have hp := hloc ((m + 1 : ℕ) : ℤ) (by rw [abs_of_nonneg (by positivity)]; omega)
          have hm := hloc (-((m + 1 : ℕ) : ℤ)) (by rw [abs_neg, abs_of_nonneg (by positivity)]; omega)
          calc
            |(D (m + 1) - D m) +
              ((Φ (x + ((m + 1 : ℕ) : ℤ) • e + e) + Φ (x + ((m + 1 : ℕ) : ℤ) • e - e) -
                  2 * Φ (x + ((m + 1 : ℕ) : ℤ) • e)) +
               (Φ (x + (-((m + 1 : ℕ) : ℤ)) • e + e) + Φ (x + (-((m + 1 : ℕ) : ℤ)) • e - e) -
                  2 * Φ (x + (-((m + 1 : ℕ) : ℤ)) • e)))|
              ≤ |D (m + 1) - D m| +
                (|Φ (x + ((m + 1 : ℕ) : ℤ) • e + e) + Φ (x + ((m + 1 : ℕ) : ℤ) • e - e) -
                    2 * Φ (x + ((m + 1 : ℕ) : ℤ) • e)| +
                 |Φ (x + (-((m + 1 : ℕ) : ℤ)) • e + e) + Φ (x + (-((m + 1 : ℕ) : ℤ)) • e - e) -
                    2 * Φ (x + (-((m + 1 : ℕ) : ℤ)) • e)|) :=
                (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
            _ ≤ (2 * ((m + 1 : ℕ) : ℝ) - 1) * B + (B + B) :=
                add_le_add hprev (add_le_add hp hm)
            _ = (2 * ((m + 1 + 1 : ℕ) : ℝ) - 1) * B := by push_cast; ring
      refine ⟨?_, Or.inr hΔ_next⟩
      calc
        |D (s + 1)| = |D s + (D (s + 1) - D s)| := by ring_nf
        _ ≤ |D s| + |D (s + 1) - D s| := abs_add_le _ _
        _ ≤ (s : ℝ) ^ 2 * B + (2 * ((s + 1 : ℕ) : ℝ) - 1) * B := add_le_add hDs hΔ_next
        _ = ((s + 1 : ℕ) : ℝ) ^ 2 * B := by push_cast; ring
  exact fun t ht => (haux t ht).1

private lemma qbar_shifted_weighted_le (p : Pair .d3 L) (W : Window) (hα : 1 / 2 ≤ W.α)
    (R : ℝ) (φ : Sites .d3 L → ℝ) (hφ : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    {B₂ : ℝ} (hB₂ : 0 ≤ B₂) (S₂ : Region .d3 L)
    (a : Fin Dim.d3.toNat) {t : ℕ} (ht1 : 1 ≤ t)
    (hconst_t : ∀ x, x ∉ S₂ →
      φ (x + (Pi.single a (t : ZMod L) : Sites .d3 L)) = φ x ∧
      φ (x - (Pi.single a (t : ZMod L) : Sites .d3 L)) = φ x)
    (hdiff₂ : ∀ z : Sites .d3 L,
      |φ (z + (Pi.single a 1 : Sites .d3 L)) ^ 2 +
        φ (z - (Pi.single a 1 : Sites .d3 L)) ^ 2 -
        2 * φ z ^ 2| ≤ B₂)
    (Pxy : Sites .d3 L → ℝ) (hP0 : ∀ x, 0 ≤ Pxy x)
    (hPx : ∀ x, Pxy x ≤ φ x ^ 2)
    (hPy : ∀ x, Pxy x ≤ φ (x + (Pi.single a (t : ZMod L) : Sites .d3 L)) ^ 2) :
    (R / (t : ℝ)) ^ 2 * (∑ x : Sites .d3 L, Pxy x *
      ∑ k : Orb .d3 L, p.bondForm W x (x + (Pi.single a (t : ZMod L) : Sites .d3 L))
        (p.deltaColumn x (x + (Pi.single a (t : ZMod L) : Sites .d3 L)) k)) -
      (1 / 2) * R ^ 2 * B₂ * p.localTrace S₂ ≤
    (scalePair p φ hφ).shifted Finset.univ R ((scalePair p φ hφ).bondForm W) a t := by
  let e1 : Sites .d3 L := Pi.single a 1
  let v : Sites .d3 L := Pi.single a (t : ZMod L)
  have hv_eq : v = t • e1 := by
    funext j
    by_cases hj : j = a
    · subst hj; simp [v, e1]
    · simp [v, e1, hj]
  let m : Sites .d3 L → ℝ := fun x => ∑ i, (p.Γ (x, i) (x, i)).re
  have hm_nn : ∀ x, 0 ≤ m x := fun x =>
    Finset.sum_nonneg fun i _ =>
      (Complex.nonneg_iff.mp (p.positive.diag_nonneg (i := (x, i)))).1
  have hpoint : ∀ x : Sites .d3 L,
      Pxy x * (∑ k, p.bondForm W x (x + v) (p.deltaColumn x (x + v) k)) +
        (1 / 2) * (φ (x + v) ^ 2 - φ x ^ 2) * (m (x + v) - m x) ≤
      ∑ k, (scalePair p φ hφ).bondForm W x (x + v)
        ((scalePair p φ hφ).deltaColumn x (x + v) k) := by
    intro x
    have hsum_k := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
      scalePair_bondForm_polar_d3 p W hα φ hφ x (x + v) k (hP0 x) (hPx x) (hPy x)
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      p.row_identity] at hsum_k
    exact hsum_k
  have hsum_x := Finset.sum_le_sum (s := Finset.univ) fun x _ => hpoint x
  rw [Finset.sum_add_distrib] at hsum_x
  have hsbp : ∑ x : Sites .d3 L, (1 / 2) * (φ (x + v) ^ 2 - φ x ^ 2) * (m (x + v) - m x) =
      -(1 / 2) * ∑ x : Sites .d3 L, (φ (x + v) ^ 2 + φ (x - v) ^ 2 - 2 * φ x ^ 2) * m x := by
    have hshift : ∑ x : Sites .d3 L, (φ (x + v) ^ 2 - φ x ^ 2) * m (x + v) =
        ∑ z : Sites .d3 L, (φ z ^ 2 - φ (z - v) ^ 2) * m z := by
      refine (Finset.sum_congr rfl fun x _ => ?_).trans
        (Equiv.sum_comp (Equiv.addRight v) (fun z => (φ z ^ 2 - φ (z - v) ^ 2) * m z))
      change (φ (x + v) ^ 2 - φ x ^ 2) * m (x + v) =
        (φ (x + v) ^ 2 - φ ((x + v) - v) ^ 2) * m (x + v)
      rw [add_sub_cancel_right]
    have hexp : ∑ x : Sites .d3 L, (1 / 2) * (φ (x + v) ^ 2 - φ x ^ 2) * (m (x + v) - m x) =
        (1 / 2) * (∑ x, (φ (x + v) ^ 2 - φ x ^ 2) * m (x + v) -
          ∑ x, (φ (x + v) ^ 2 - φ x ^ 2) * m x) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hexp, hshift, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hd2_bound : ∑ x : Sites .d3 L, (φ (x + v) ^ 2 + φ (x - v) ^ 2 - 2 * φ x ^ 2) * m x ≤
      (t : ℝ) ^ 2 * B₂ * p.localTrace S₂ := by
    unfold Pair.localTrace
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ S₂)]
    · refine Finset.sum_le_sum fun x _ => ?_
      have hstep := second_diff_step_bound (fun z => φ z ^ 2) e1 hB₂ x t
        (fun k _ => hdiff₂ (x + k • e1))
      rw [← hv_eq] at hstep
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hstep) (hm_nn x)
    · intro x _ hxS
      obtain ⟨hc1, hc2⟩ := hconst_t x hxS
      change (φ (x + v) ^ 2 + φ (x - v) ^ 2 - 2 * φ x ^ 2) * m x = 0
      rw [hc1, hc2]
      ring
  have ht_ne : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  have hmul := mul_le_mul_of_nonneg_left hsum_x (sq_nonneg (R / (t : ℝ)))
  have hmul2 := mul_le_mul_of_nonneg_left hd2_bound
    (show 0 ≤ (1 / 2) * (R / (t : ℝ)) ^ 2 by positivity)
  have hcancel : (1 / 2) * (R / (t : ℝ)) ^ 2 * ((t : ℝ) ^ 2 * B₂ * p.localTrace S₂) =
      (1 / 2) * R ^ 2 * B₂ * p.localTrace S₂ := by
    field_simp [ht_ne]
  rw [hsbp] at hmul
  rw [hcancel] at hmul2
  have hrhs : (scalePair p φ hφ).shifted Finset.univ R ((scalePair p φ hφ).bondForm W) a t =
      (R / (t : ℝ)) ^ 2 * ∑ x : Sites .d3 L, ∑ k : Orb .d3 L,
        (scalePair p φ hφ).bondForm W x (x + v) ((scalePair p φ hφ).deltaColumn x (x + v) k) := by
    unfold Pair.shifted
    simp only [Finset.mem_univ, ↓reduceIte]
    rfl
  rw [hrhs]
  linarith

/-- **Equation (4.11):** Reverse polar cutoff inequality for `Pair.qbar` in three dimensions
when `1 / 2 ≤ W.α`. Applying this to `scalePair p ψ hψ` yields the exact Step 2 inequality for
`R² 𝒬̄(φ ψ Γ ψ φ)` versus `𝔼_π[R² 𝒬̄_{Iᶜ}(ψ Γ ψ)]`. -/
theorem qbar_exterior_mean_le (π : Law (Region .d3 L)) (p : Pair .d3 L)
    (W : Window) (hα : 1 / 2 ≤ W.α) (R : ℝ)
    {B₂ : ℝ} (hB₂ : 0 ≤ B₂) (S₂ : Region .d3 L)
    (hconst : ∀ x, x ∉ S₂ → ∀ a : Fin Dim.d3.toNat, ∀ t : ℕ, t < W.stop →
      extProfile π (x + (Pi.single a (t : ZMod L) : Sites .d3 L)) = extProfile π x ∧
      extProfile π (x - (Pi.single a (t : ZMod L) : Sites .d3 L)) = extProfile π x)
    (hdiff₂ : ∀ z : Sites .d3 L, ∀ a : Fin Dim.d3.toNat,
      |extProfile π (z + (Pi.single a 1 : Sites .d3 L)) ^ 2 +
        extProfile π (z - (Pi.single a 1 : Sites .d3 L)) ^ 2 -
        2 * extProfile π z ^ 2| ≤ B₂) :
    π.mean (fun I => p.qbar W R Iᶜ) - (3 / 2) * R ^ 2 * B₂ * p.localTrace S₂ ≤
      (scalePair p (extProfile π) (extProfile_mem_Icc π)).qbar W R Finset.univ := by
  have hshift_each : ∀ (a : Fin Dim.d3.toNat) (t : ℕ), 1 ≤ t → t < W.stop →
      π.mean (fun I => p.shifted Iᶜ R (p.bondForm W) a t) -
        (1 / 2) * R ^ 2 * B₂ * p.localTrace S₂ ≤
      (scalePair p (extProfile π) (extProfile_mem_Icc π)).shifted Finset.univ R
        ((scalePair p (extProfile π) (extProfile_mem_Icc π)).bondForm W) a t := by
    intro a t ht1 ht_stop
    let v : Sites .d3 L := Pi.single a (t : ZMod L)
    let Pxy : Sites .d3 L → ℝ := fun x =>
      π.mean (fun I => if x ∈ Iᶜ ∧ x + v ∈ Iᶜ then (1 : ℝ) else 0)
    have hmean_sh : π.mean (fun I => p.shifted Iᶜ R (p.bondForm W) a t) =
        (R / (t : ℝ)) ^ 2 * ∑ x : Sites .d3 L, Pxy x *
          ∑ k : Orb .d3 L, p.bondForm W x (x + v) (p.deltaColumn x (x + v) k) := by
      have hI : ∀ I : Region .d3 L, p.shifted Iᶜ R (p.bondForm W) a t =
          (R / (t : ℝ)) ^ 2 * ∑ x : Sites .d3 L,
            (if x ∈ Iᶜ ∧ x + v ∈ Iᶜ then (1 : ℝ) else 0) *
              ∑ k : Orb .d3 L, p.bondForm W x (x + v) (p.deltaColumn x (x + v) k) := by
        intro I
        unfold Pair.shifted
        congr 1
        symm
        rw [← Finset.sum_subset (Finset.subset_univ Iᶜ)]
        · refine Finset.sum_congr rfl fun x hx => ?_
          by_cases hy : x + v ∈ Iᶜ <;> simp [hx, hy, v]
        · intro x _ hx; simp [hx]
      simp_rw [hI, π.mean_scale, π.mean_sum Finset.univ]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold Pxy Law.mean
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun I _ => by ring
    rw [hmean_sh]
    have hP0 : ∀ x, 0 ≤ Pxy x := fun x =>
      Finset.sum_nonneg fun I _ =>
        mul_nonneg (π.nonnegative I) (by dsimp only; split_ifs <;> norm_num)
    have hPx : ∀ x, Pxy x ≤ extProfile π x ^ 2 := fun x => by
      dsimp only [Pxy]; rw [extProfile_sq]
      exact π.mean_le fun I _ => by
        by_cases hx : x ∈ Iᶜ <;> by_cases hy : x + v ∈ Iᶜ <;> simp [hx, hy]
    have hPy : ∀ x, Pxy x ≤ extProfile π (x + v) ^ 2 := fun x => by
      dsimp only [Pxy]; rw [extProfile_sq]
      exact π.mean_le fun I _ => by
        by_cases hx : x ∈ Iᶜ <;> by_cases hy : x + v ∈ Iᶜ <;> simp [hx, hy]
    exact qbar_shifted_weighted_le p W hα R (extProfile π) (extProfile_mem_Icc π)
      hB₂ S₂ a ht1 (fun x hxS => hconst x hxS a t ht_stop) (fun z => hdiff₂ z a)
      Pxy hP0 hPx hPy
  unfold Pair.qbar
  rw [π.mean_sum Finset.univ]
  have ha_each : ∀ a : Fin Dim.d3.toNat,
      π.mean (fun I => HubbardFerro.scaleAvg W.n W.s (p.shifted Iᶜ R (p.bondForm W) a)) -
        (1 / 2) * R ^ 2 * B₂ * p.localTrace S₂ ≤
      HubbardFerro.scaleAvg W.n W.s
        ((scalePair p (extProfile π) (extProfile_mem_Icc π)).shifted Finset.univ R
          ((scalePair p (extProfile π) (extProfile_mem_Icc π)).bondForm W) a) := by
    intro a
    have hmean_avg : π.mean (fun I => HubbardFerro.scaleAvg W.n W.s (p.shifted Iᶜ R (p.bondForm W) a)) =
        HubbardFerro.scaleAvg W.n W.s (fun t => π.mean (fun I => p.shifted Iᶜ R (p.bondForm W) a t)) := by
      unfold HubbardFerro.scaleAvg
      rw [π.mean_scale, π.mean_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [π.mean_scale, π.mean_sum]
    rw [hmean_avg]
    let A : ℝ := (1 / 2) * R ^ 2 * B₂ * p.localTrace S₂
    have haff := HubbardTexture.scaleAvg_affine W.n W.s W.blocks W.first
      (fun t => π.mean (fun I => p.shifted Iᶜ R (p.bondForm W) a t)) 1 (-A)
    simp only [one_mul, ← sub_eq_add_neg] at haff
    change HubbardTexture.scaleAvg W.n W.s (fun t => π.mean (fun I => p.shifted Iᶜ R (p.bondForm W) a t)) - A ≤
      HubbardTexture.scaleAvg W.n W.s
        ((scalePair p (extProfile π) (extProfile_mem_Icc π)).shifted Finset.univ R
          ((scalePair p (extProfile π) (extProfile_mem_Icc π)).bondForm W) a)
    rw [← haff]
    exact HubbardTexture.scaleAvg_mono W.n W.s fun t htlo hthi =>
      hshift_each a t (W.first.trans htlo) hthi
  have hsum_a := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin Dim.d3.toNat))) fun a _ => ha_each a
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum_a
  have hd3 : (Dim.d3.toNat : ℝ) = 3 := rfl
  rw [hd3] at hsum_a
  linarith

/-- Corollary of `qbar_exterior_mean_le` applied to `scalePair p ψ hψ` (Equation 4.11 in the exact
form `(φ ψ Γ ψ φ)` versus `𝔼_π[𝒬̄_{Iᶜ}(ψ Γ ψ)]`). -/
theorem qbar_exterior_psi_mean_le (π : Law (Region .d3 L)) (p : Pair .d3 L)
    (ψ : Sites .d3 L → ℝ) (hψ : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1)
    (W : Window) (hα : 1 / 2 ≤ W.α) (R : ℝ)
    {B₂ : ℝ} (hB₂ : 0 ≤ B₂) (S₂ : Region .d3 L)
    (hconst : ∀ x, x ∉ S₂ → ∀ a : Fin Dim.d3.toNat, ∀ t : ℕ, t < W.stop →
      extProfile π (x + (Pi.single a (t : ZMod L) : Sites .d3 L)) = extProfile π x ∧
      extProfile π (x - (Pi.single a (t : ZMod L) : Sites .d3 L)) = extProfile π x)
    (hdiff₂ : ∀ z : Sites .d3 L, ∀ a : Fin Dim.d3.toNat,
      |extProfile π (z + (Pi.single a 1 : Sites .d3 L)) ^ 2 +
        extProfile π (z - (Pi.single a 1 : Sites .d3 L)) ^ 2 -
        2 * extProfile π z ^ 2| ≤ B₂) :
    let hφψ : ∀ x, extProfile π x * ψ x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
      ⟨mul_nonneg (extProfile_nonneg π x) (hψ x).1,
       (mul_le_of_le_one_right (extProfile_nonneg π x) (hψ x).2).trans (extProfile_le_one π x)⟩
    π.mean (fun I => (scalePair p ψ hψ).qbar W R Iᶜ) -
      (3 / 2) * R ^ 2 * B₂ * p.localTrace S₂ ≤
      (scalePair p (fun x => extProfile π x * ψ x) hφψ).qbar W R Finset.univ := by
  intro hφψ
  have h1 := qbar_exterior_mean_le π (scalePair p ψ hψ) W hα R hB₂ S₂ hconst hdiff₂
  rw [scalePair_scalePair] at h1
  have htr : (scalePair p ψ hψ).localTrace S₂ ≤ p.localTrace S₂ :=
    scalePair_localTrace_le p ψ hψ S₂
  have hcoeff : 0 ≤ (3 / 2) * R ^ 2 * B₂ := by positivity
  linarith [mul_le_mul_of_nonneg_left htr hcoeff]

/-- **Step 4 algebraic comparison** (`(1 - δ/2) H - κ_R n + A ≥ (1 - δ) 𝒯_E + (δ/4) q_E - δ κ_R n`):
extracts `(δ / 4) q_E` using `Pair.qbar_bounds` whenever `1 / 2 ≤ W.α` and `0 ≤ δ ≤ 2`. -/
theorem excess_step4_lower (p : Pair d L) (W : Window) (hα : 1 / 2 ≤ W.α)
    {R μ δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ) (E : Region d L) :
    (1 - δ) * p.excess W R μ E + (δ / 4) * p.q W R E - δ * (R ^ 2 * μ) * p.localTrace E ≤
      (1 - δ / 2) * p.qbar W R E - R ^ 2 * μ * p.localTrace E +
        exchangeDensity d.toNat * (p.Ω ∩ E).card / R ^ d.toNat := by
  have hq_nn : 0 ≤ p.q W R E := by
    unfold Pair.q
    refine Finset.sum_nonneg fun a _ => HubbardTexture.scaleAvg_nonneg W.n W.s fun t => ?_
    unfold Pair.shifted
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => by
      dsimp only
      split_ifs
      · exact Finset.sum_nonneg fun k _ => HubbardTexture.sq2_nonneg _
      · exact le_rfl)
  have hqb : (1 / 2) * p.q W R E ≤ p.qbar W R E :=
    (mul_le_mul_of_nonneg_right hα hq_nn).trans (p.qbar_bounds W R E).1
  have hA_nn : 0 ≤ exchangeDensity d.toNat * ((p.Ω ∩ E).card : ℝ) / R ^ d.toNat := by
    have := Sec1.exchangeDensity_pos d
    positivity
  unfold Pair.excess
  nlinarith

/-- Retain three quarters of the δ margin in qbar. This also applies to
planar windows whose ellipticity parameter lies strictly below one half. -/
theorem excess_step4_quarter_loss (p : Pair d L) (W : Window) (hα : 1 / 3 ≤ W.α)
    {R μ δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ) (E : Region d L) :
    (1 - δ) * p.excess W R μ E + (δ / 4) * p.q W R E - δ * (R ^ 2 * μ) * p.localTrace E ≤
      (1 - δ / 4) * p.qbar W R E - R ^ 2 * μ * p.localTrace E +
        exchangeDensity d.toNat * (p.Ω ∩ E).card / R ^ d.toNat := by
  have hq_nn : 0 ≤ p.q W R E := by
    unfold Pair.q
    refine Finset.sum_nonneg fun a _ => HubbardTexture.scaleAvg_nonneg W.n W.s fun t => ?_
    unfold Pair.shifted
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => by
      dsimp only
      split_ifs
      · exact Finset.sum_nonneg fun k _ => HubbardTexture.sq2_nonneg _
      · exact le_rfl)
  have hqb : (1 / 3) * p.q W R E ≤ p.qbar W R E :=
    (mul_le_mul_of_nonneg_right hα hq_nn).trans (p.qbar_bounds W R E).1
  have hA_nn : 0 ≤ exchangeDensity d.toNat * ((p.Ω ∩ E).card : ℝ) / R ^ d.toNat := by
    have := Sec1.exchangeDensity_pos d
    positivity
  unfold Pair.excess
  nlinarith

end OneBodyCutoffs

end Outside
end WeakExchange
