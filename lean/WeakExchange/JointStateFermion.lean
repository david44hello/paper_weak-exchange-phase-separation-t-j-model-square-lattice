-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SingleSpin
public import HubbardCoexistence.Phys.Tensor.Join
public import HubbardDoping.Body.Slater
import Mathlib

/-!
# Finite fermionic second quantization and defect isometries

This module develops the finite-dimensional CAR algebra primitives needed for the
joint-state construction in Section 13.3 (Lemma 13.1):

1. Rotated creation and annihilation operators `rotCre` and `rotAnn` on `Fock ι`,
   their canonical anticommutation relations, and the exact agreement between
   `annihilate` and `HubbardDoping.Body.amp (stdSign ι).sgn`.
2. Second quantization `secondQuant V : Fock α →ₗ[ℂ] Fock β` of any single-particle
   matrix `V : Matrix β α ℂ`, intertwining `create` with `rotCre`, and — when
   `Vᴴ * V = 1` — preserving inner products, intertwining `annihilate` with
   `rotAnn`, transforming local `annihilate b` by `∑ a, V b a • annihilate a`,
   conjugating one-particle density matrices by `V · Vᴴ`, and pinning boundary modes.
3. Fermionic wedge product `fockWedge : Fock α₁ → Fock α₂ → Fock (α₁ ⊕ α₂)` and
   its coordinate extraction `unwrapWedge`, handling all Jordan-Wigner signs between
   disjoint orbital blocks algebraically without depending on `Fintype.equivFin`
   choices on sum types.
4. Stinespring/Naimark defect isometry `V g = (A g, (1 - Aᴴ A)^{1/2} g)` for the
   three-channel contraction `A = (A₁, A₂, A₃)` with `A₁ A₁ᴴ + A₂ A₂ᴴ + A₃ A₃ᴴ ≤ 1`.

The measurable Slater mixture is constructed in `JointSlater`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace JointState

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro
open HubbardDoping.Body (amp)
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

/-! ## Section 1: Rotated CAR operators and vacuum on `Fock ι` -/

section CAR

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Vacuum state `|∅⟩` in `Fock ι`. -/
def fockVac (ι : Type*) [Fintype ι] [DecidableEq ι] : Fock ι :=
  EuclideanSpace.single (∅ : Finset ι) (1 : ℂ)

/-- Basis ket `|S⟩` in `Fock ι`. -/
def fockKet (S : Finset ι) : Fock ι :=
  EuclideanSpace.single S (1 : ℂ)

@[simp] lemma fockKet_empty : fockKet (∅ : Finset ι) = fockVac ι := rfl

lemma fockKet_apply (S T : Finset ι) :
    fockKet S T = if T = S then (1 : ℂ) else 0 := by
  by_cases h : T = S
  · subst h; simp [fockKet, EuclideanSpace.single]
  · simp [fockKet, EuclideanSpace.single, h]

lemma fockVac_apply (T : Finset ι) :
    fockVac ι T = if T = ∅ then (1 : ℂ) else 0 :=
  fockKet_apply ∅ T

lemma fock_decomp (ψ : Fock ι) :
    ψ = ∑ S : Finset ι, ψ S • fockKet S := by
  ext T
  have hsum : (∑ S : Finset ι, ψ S • fockKet S) T = ∑ S : Finset ι, ψ S * fockKet S T := by
    simp [WithLp.ofLp_sum, smul_eq_mul]
  rw [hsum]
  simp [fockKet_apply]

lemma inner_fockKet_left (S : Finset ι) (ψ : Fock ι) :
    ⟪fockKet S, ψ⟫_ℂ = ψ S := by
  change ⟪EuclideanSpace.single S (1 : ℂ), ψ⟫_ℂ = ψ S
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]

lemma inner_fockKet_right (ψ : Fock ι) (S : Finset ι) :
    ⟪ψ, fockKet S⟫_ℂ = conj (ψ S) := by
  change ⟪ψ, EuclideanSpace.single S (1 : ℂ)⟫_ℂ = conj (ψ S)
  rw [EuclideanSpace.inner_single_right, one_mul]

lemma inner_fockKet (S T : Finset ι) :
    ⟪fockKet S, fockKet T⟫_ℂ = if T = S then 1 else 0 := by
  rw [inner_fockKet_left, fockKet_apply]
  by_cases h : T = S
  · subst h; simp
  · have h' : S ≠ T := Ne.symm h
    simp [h, h']

@[simp] lemma norm_fockVac : ‖fockVac ι‖ = 1 := by
  have h := inner_fockKet (∅ : Finset ι) ∅
  rw [fockKet_empty, inner_self_eq_norm_sq_to_K, ite_eq_left rfl] at h
  have hr := congrArg Complex.re h
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.one_re] at hr
  nlinarith [norm_nonneg (fockVac ι)]

@[simp] lemma annihilate_fockVac (i : ι) : annihilate i (fockVac ι) = 0 := by
  ext S
  rw [annihilate_apply, fockVac_apply]
  simp

lemma create_fockKet (a : ι) (S : Finset ι) :
    create a (fockKet S) = if a ∈ S then 0 else (jwSign a S : ℂ) • fockKet (insert a S) := by
  ext T
  by_cases ha : a ∈ S
  · rw [ite_eq_left ha, create_apply, fockKet_apply]
    simp only [WithLp.ofLp_zero, Pi.zero_apply]
    by_cases haT : a ∈ T
    · have hne : T.erase a ≠ S := fun h => by
        rw [← h] at ha
        exact Finset.notMem_erase a T ha
      simp [haT, hne]
    · simp [haT]
  · rw [ite_eq_right ha, create_apply]
    have hrhs : ((jwSign a S : ℂ) • fockKet (insert a S)) T =
        (jwSign a S : ℂ) * fockKet (insert a S) T := by simp
    rw [hrhs, fockKet_apply, fockKet_apply]
    by_cases haT : a ∈ T
    · rw [ite_eq_left haT]
      by_cases hTS : T.erase a = S
      · have hTins : T = insert a S := by rw [← hTS, Finset.insert_erase haT]
        rw [ite_eq_left hTS, ite_eq_left hTins, hTS, mul_one]
      · have hTins : T ≠ insert a S := fun h => hTS (h ▸ Finset.erase_insert ha)
        rw [ite_eq_right hTS, ite_eq_right hTins, mul_zero, mul_zero]
    · have hTins : T ≠ insert a S := fun h => haT (h ▸ Finset.mem_insert_self a S)
      rw [ite_eq_right haT, ite_eq_right hTins, mul_zero]

lemma annihilate_fockKet (a : ι) (S : Finset ι) :
    annihilate a (fockKet S) =
      if a ∈ S then (jwSign a (S.erase a) : ℂ) • fockKet (S.erase a) else 0 := by
  ext T
  rw [annihilate_apply, fockKet_apply]
  by_cases ha : a ∈ S
  · rw [ite_eq_left ha]
    have hrhs : ((jwSign a (S.erase a) : ℂ) • fockKet (S.erase a)) T =
        (jwSign a (S.erase a) : ℂ) * fockKet (S.erase a) T := by simp
    rw [hrhs, fockKet_apply]
    by_cases haT : a ∈ T
    · have hne : T ≠ S.erase a := fun h => Finset.notMem_erase a S (h ▸ haT)
      simp [haT, hne]
    · by_cases hTS : insert a T = S
      · have hTe : T = S.erase a := by rw [← hTS, Finset.erase_insert haT]
        rw [ite_eq_right haT, ite_eq_left hTS, ite_eq_left hTe, hTe, mul_one]
      · have hTe : T ≠ S.erase a := fun h => hTS (h ▸ Finset.insert_erase ha)
        rw [ite_eq_right haT, ite_eq_right hTS, ite_eq_right hTe, mul_zero, mul_zero]
  · rw [ite_eq_right ha]
    simp only [WithLp.ofLp_zero, Pi.zero_apply]
    by_cases haT : a ∈ T
    · simp [haT]
    · have hne : insert a T ≠ S := fun h => ha (h ▸ Finset.mem_insert_self a T)
      simp [haT, hne]

omit [DecidableEq ι] in
lemma orbSign_eq_stdSign (k i : ι) : orbSign k i = (stdSign ι).sgn k i := rfl

omit [DecidableEq ι] in
lemma jwSign_eq_prod_stdSign (i : ι) (S : Finset ι) :
    jwSign i S = ∏ k ∈ S, (stdSign ι).sgn k i := rfl

/-- `annihilate i ψ Y` coincides with `HubbardDoping.Body.amp (stdSign ι).sgn ψ Y i`. -/
lemma annihilate_apply_eq_amp (i : ι) (ψ : Fock ι) (Y : Finset ι) :
    annihilate i ψ Y = amp (stdSign ι).sgn (fun S => ψ S) Y i := by
  rw [annihilate_apply]
  unfold amp
  by_cases hi : i ∈ Y
  · simp [hi]
  · simp [hi, jwSign_eq_prod_stdSign, smul_eq_mul]

omit [DecidableEq ι] in
lemma orbSign_sq (k i : ι) : orbSign k i * orbSign k i = 1 :=
  (stdSign ι).sq_one k i

omit [DecidableEq ι] in
lemma orbSign_mul_symm {i j : ι} (hij : i ≠ j) :
    orbSign i j * orbSign j i = -1 := by
  rw [orbSign_eq_stdSign, orbSign_eq_stdSign, (stdSign ι).anti i j hij, mul_neg,
    (stdSign ι).sq_one i j]

omit [DecidableEq ι] in
lemma orbSign_add_symm {i j : ι} (hij : i ≠ j) :
    orbSign i j + orbSign j i = 0 := by
  rw [orbSign_eq_stdSign, orbSign_eq_stdSign, (stdSign ι).anti i j hij, add_neg_cancel]

lemma jwSign_insert {k : ι} {S : Finset ι} (hk : k ∉ S) (i : ι) :
    jwSign i (insert k S) = orbSign k i * jwSign i S := by
  unfold jwSign
  exact Finset.prod_insert hk

lemma annihilate_anticomm (i j : ι) :
    annihilate i * annihilate j + annihilate j * annihilate i = 0 := by
  refine LinearMap.ext fun ψ => ?_
  ext S
  have hadd : ((annihilate i * annihilate j + annihilate j * annihilate i) ψ) S =
      annihilate i (annihilate j ψ) S + annihilate j (annihilate i ψ) S := by
    simp [LinearMap.add_apply, Module.End.mul_apply]
  rw [hadd]
  change _ = (0 : ℂ)
  rw [annihilate_apply, annihilate_apply, annihilate_apply, annihilate_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ S <;> simp [hi]
  · by_cases hi : i ∈ S
    · simp [hi, Finset.mem_insert_of_mem hi]
    · by_cases hj : j ∈ S
      · simp [hi, hj, Finset.mem_insert_of_mem hj]
      · have hj' : j ∉ insert i S := by simp [Ne.symm hij, hj]
        have hi' : i ∉ insert j S := by simp [hij, hi]
        simp only [hi, hj, hj', hi', ↓reduceIte]
        rw [Finset.insert_comm j i S, jwSign_insert hi j, jwSign_insert hj i]
        push_cast
        have h0 : (orbSign i j : ℂ) + (orbSign j i : ℂ) = 0 := by
          exact_mod_cast orbSign_add_symm hij
        linear_combination ((jwSign i S : ℂ) * (jwSign j S : ℂ) * ψ (insert i (insert j S))) * h0

lemma create_anticomm (i j : ι) :
    create i * create j + create j * create i = 0 := by
  have h := congrArg LinearMap.adjoint (annihilate_anticomm j i)
  rw [map_add, map_zero] at h
  change LinearMap.adjoint (annihilate j ∘ₗ annihilate i) +
      LinearMap.adjoint (annihilate i ∘ₗ annihilate j) = 0 at h
  rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp] at h
  exact h

lemma create_mul_self (i : ι) : create i * create i = 0 := by
  have h := create_anticomm i i
  have h2 : (2 : ℂ) • (create i * create i) = 0 := by rw [two_smul]; exact h
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

lemma annihilate_create_anticomm (i j : ι) :
    annihilate i * create j + create j * annihilate i =
      if i = j then (1 : Module.End ℂ (Fock ι)) else 0 := by
  refine LinearMap.ext fun ψ => ?_
  ext S
  have hadd : ((annihilate i * create j + create j * annihilate i) ψ) S =
      annihilate i (create j ψ) S + create j (annihilate i ψ) S := by
    simp [LinearMap.add_apply, Module.End.mul_apply]
  rw [hadd, annihilate_apply, create_apply, create_apply, annihilate_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Module.End.one_apply]
    by_cases hi : i ∈ S
    · have hi' : i ∉ S.erase i := Finset.notMem_erase i S
      simp only [hi, hi', ↓reduceIte, zero_add, Finset.insert_erase hi]
      have hsq : (jwSign i (S.erase i) : ℂ) * (jwSign i (S.erase i) : ℂ) = 1 := by
        exact_mod_cast jwSign_mul_self i (S.erase i)
      rw [← mul_assoc, hsq, one_mul]
    · have hi' : i ∈ insert i S := Finset.mem_insert_self i S
      simp only [hi, hi', ↓reduceIte, add_zero, Finset.erase_insert hi]
      have hsq : (jwSign i S : ℂ) * (jwSign i S : ℂ) = 1 := by
        exact_mod_cast jwSign_mul_self i S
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
          ext x
          simp only [Finset.mem_erase, Finset.mem_insert]
          aesop
        have hS : S = insert j (S.erase j) := (Finset.insert_erase hj).symm
        have hjw1 : jwSign i S = orbSign j i * jwSign i (S.erase j) := by
          conv_lhs => rw [hS]
          exact jwSign_insert (Finset.notMem_erase j S) i
        have hjw2 : jwSign j (insert i (S.erase j)) = orbSign i j * jwSign j (S.erase j) :=
          jwSign_insert hi' j
        simp only [hi, hj, hj', hi', ↓reduceIte, heq, hjw1, hjw2]
        push_cast
        have hmul : (orbSign i j : ℂ) * (orbSign j i : ℂ) = -1 := by
          exact_mod_cast orbSign_mul_symm hij
        linear_combination ((jwSign i (S.erase j) : ℂ) * (jwSign j (S.erase j) : ℂ) *
          ψ (insert i (S.erase j))) * hmul
      · have hj' : j ∉ insert i S := by simp [Ne.symm hij, hj]
        simp [hi, hj, hj']

/-- Rotated annihilation operator `a(g) = ∑_i conj(g_i) c_i`. -/
def rotAnn (g : ι → ℂ) : Module.End ℂ (Fock ι) :=
  ∑ i : ι, star (g i) • annihilate i

/-- Rotated creation operator `a†(g) = ∑_i g_i c_i†`. -/
def rotCre (g : ι → ℂ) : Module.End ℂ (Fock ι) :=
  ∑ i : ι, g i • create i

@[simp] lemma rotAnn_zero : rotAnn (0 : ι → ℂ) = 0 := by
  simp [rotAnn]

@[simp] lemma rotCre_zero : rotCre (0 : ι → ℂ) = 0 := by
  simp [rotCre]

lemma rotCre_add (g h : ι → ℂ) : rotCre (g + h) = rotCre g + rotCre h := by
  simp [rotCre, add_smul, Finset.sum_add_distrib]

lemma rotAnn_add (g h : ι → ℂ) : rotAnn (g + h) = rotAnn g + rotAnn h := by
  simp [rotAnn, add_smul, Finset.sum_add_distrib]

lemma rotAnn_sub (g h : ι → ℂ) : rotAnn (g - h) = rotAnn g - rotAnn h := by
  simp [rotAnn, sub_smul, Finset.sum_sub_distrib]

lemma rotCre_smul (c : ℂ) (g : ι → ℂ) : rotCre (c • g) = c • rotCre g := by
  simp [rotCre, Finset.smul_sum, smul_smul]

lemma rotAnn_smul (c : ℂ) (g : ι → ℂ) : rotAnn (c • g) = star c • rotAnn g := by
  simp [rotAnn, Finset.smul_sum, smul_smul]

lemma rotCre_single (i : ι) : rotCre (Pi.single i (1 : ℂ)) = create i := by
  simp [rotCre, Pi.single_apply]

lemma rotAnn_single (i : ι) : rotAnn (Pi.single i (1 : ℂ)) = annihilate i := by
  simp [rotAnn, Pi.single_apply]

@[simp] lemma rotAnn_fockVac (g : ι → ℂ) : rotAnn g (fockVac ι) = 0 := by
  simp [rotAnn, LinearMap.sum_apply]

lemma adjoint_rotAnn (g : ι → ℂ) : LinearMap.adjoint (rotAnn g) = rotCre g := by
  unfold rotAnn rotCre
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smulₛₗ]
  simp [create]

lemma adjoint_rotCre (g : ι → ℂ) : LinearMap.adjoint (rotCre g) = rotAnn g := by
  rw [← adjoint_rotAnn, LinearMap.adjoint_adjoint]

lemma rotAnn_anticomm (g h : ι → ℂ) :
    rotAnn g * rotAnn h + rotAnn h * rotAnn g = 0 := by
  unfold rotAnn
  calc (∑ i : ι, star (g i) • annihilate i) * (∑ j : ι, star (h j) • annihilate j) +
        (∑ j : ι, star (h j) • annihilate j) * (∑ i : ι, star (g i) • annihilate i)
      = (∑ i : ι, ∑ j : ι, (star (g i) * star (h j)) • (annihilate i * annihilate j)) +
        (∑ i : ι, ∑ j : ι, (star (g i) * star (h j)) • (annihilate j * annihilate i)) := by
          congr 1
          · rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
          · rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
              mul_comm (star (h _)) (star (g _))]
            exact Finset.sum_comm
    _ = ∑ i : ι, ∑ j : ι,
          (star (g i) * star (h j)) • (annihilate i * annihilate j + annihilate j * annihilate i) := by
          simp_rw [← Finset.sum_add_distrib, ← smul_add]
    _ = 0 := by simp [annihilate_anticomm]

lemma rotCre_anticomm (g h : ι → ℂ) :
    rotCre g * rotCre h + rotCre h * rotCre g = 0 := by
  have h0 := congrArg LinearMap.adjoint (rotAnn_anticomm h g)
  rw [map_add, map_zero] at h0
  change LinearMap.adjoint (rotAnn h ∘ₗ rotAnn g) +
      LinearMap.adjoint (rotAnn g ∘ₗ rotAnn h) = 0 at h0
  rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp, adjoint_rotAnn, adjoint_rotAnn] at h0
  exact h0

lemma rotCre_mul_self (g : ι → ℂ) : rotCre g * rotCre g = 0 := by
  have h := rotCre_anticomm g g
  have h2 : (2 : ℂ) • (rotCre g * rotCre g) = 0 := by
    rw [two_smul]; exact h
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

lemma rotAnn_rotCre_anticomm (g h : ι → ℂ) :
    rotAnn g * rotCre h + rotCre h * rotAnn g =
      (star g ⬝ᵥ h) • (1 : Module.End ℂ (Fock ι)) := by
  unfold rotAnn rotCre
  calc (∑ i : ι, star (g i) • annihilate i) * (∑ j : ι, h j • create j) +
        (∑ j : ι, h j • create j) * (∑ i : ι, star (g i) • annihilate i)
      = (∑ i : ι, ∑ j : ι, (star (g i) * h j) • (annihilate i * create j)) +
        (∑ i : ι, ∑ j : ι, (star (g i) * h j) • (create j * annihilate i)) := by
          congr 1
          · rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
          · rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
              mul_comm (h _) (star (g _))]
            exact Finset.sum_comm
    _ = ∑ i : ι, ∑ j : ι,
          (star (g i) * h j) • (annihilate i * create j + create j * annihilate i) := by
          simp_rw [← Finset.sum_add_distrib, ← smul_add]
    _ = ∑ i : ι, (star (g i) * h i) • (1 : Module.End ℂ (Fock ι)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [annihilate_create_anticomm]
          simp
    _ = (star g ⬝ᵥ h) • (1 : Module.End ℂ (Fock ι)) := by
          rw [← Finset.sum_smul]
          rfl

lemma rotCre_sector {g : ι → ℂ} {k : ℕ} {ψ : Fock ι}
    (hψ : ∀ S : Finset ι, S.card ≠ k → ψ S = 0) :
    ∀ T : Finset ι, T.card ≠ k + 1 → (rotCre g ψ) T = 0 := by
  intro T hT
  have hsum : (rotCre g ψ) T = ∑ i : ι, g i * (create i ψ) T := by
    unfold rotCre
    rw [LinearMap.sum_apply]
    simp [WithLp.ofLp_sum, smul_eq_mul]
  rw [hsum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [create_apply]
  by_cases hi : i ∈ T
  · have hcard : (T.erase i).card ≠ k := by
      have := Finset.card_erase_add_one hi
      omega
    simp [hi, hψ _ hcard]
  · simp [hi]

end CAR

/-! ## Section 2: Second quantization `secondQuant V : Fock α →ₗ[ℂ] Fock β` -/

section SecondQuant

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Ordered product of rotated creation operators `∏_{k < m, a_k ∈ S} a†(V · a_k)` along the
canonical enumeration `Fintype.equivFin α`. -/
def creUpTo (V : Matrix β α ℂ) :
    ∀ (m : ℕ), m ≤ Fintype.card α → Finset α → Module.End ℂ (Fock β)
  | 0, _, _ => 1
  | m + 1, hm, S =>
      let a := (Fintype.equivFin α).symm ⟨m, hm⟩
      creUpTo V m (Nat.le_of_succ_le hm) S *
        if a ∈ S then rotCre (fun b => V b a) else 1

@[simp] lemma creUpTo_zero (V : Matrix β α ℂ) (hm : 0 ≤ Fintype.card α) (S : Finset α) :
    creUpTo V 0 hm S = 1 := rfl

lemma creUpTo_succ (V : Matrix β α ℂ) (m : ℕ) (hm : m + 1 ≤ Fintype.card α) (S : Finset α) :
    creUpTo V (m + 1) hm S =
      creUpTo V m (Nat.le_of_succ_le hm) S *
        if (Fintype.equivFin α).symm ⟨m, hm⟩ ∈ S then
          rotCre (fun b => V b ((Fintype.equivFin α).symm ⟨m, hm⟩))
        else 1 := rfl

def prefixSign (a : α) (m : ℕ) (S : Finset α) : ℝ :=
  ∏ z ∈ S.filter (fun z => (Fintype.equivFin α z).val < m), orbSign z a

omit [DecidableEq α] in
lemma prefixSign_zero (a : α) (S : Finset α) : prefixSign a 0 S = 1 := by
  simp [prefixSign]

omit [DecidableEq α] in
lemma prefixSign_full (a : α) (S : Finset α) :
    prefixSign a (Fintype.card α) S = jwSign a S := by
  unfold prefixSign jwSign
  congr 1
  ext z
  simp

omit [DecidableEq α] in
lemma prefixSign_eq_jwSign_of_le (a : α) {m : ℕ}
    (hka : (Fintype.equivFin α a).val ≤ m) (S : Finset α) :
    prefixSign a m S = jwSign a S := by
  unfold prefixSign jwSign
  refine Finset.prod_subset (Finset.filter_subset _ S) ?_
  intro z hz hnot
  simp only [Finset.mem_filter, hz, true_and, not_lt] at hnot
  have hge : ¬(Fintype.equivFin α z < Fintype.equivFin α a) := by
    rw [Fin.lt_def]; omega
  simp [orbSign, hge]

lemma prefixSign_succ {a : α} {m : ℕ} (hm : m + 1 ≤ Fintype.card α)
    (hlt : m < (Fintype.equivFin α a).val) (S : Finset α) :
    let am := (Fintype.equivFin α).symm ⟨m, hm⟩
    prefixSign a (m + 1) S = (if am ∈ S then -1 else 1) * prefixSign a m S := by
  intro am
  have ham_val : (Fintype.equivFin α am).val = m := by
    simp [am]
  have ham_orb : orbSign am a = -1 := by
    unfold orbSign
    have hlt' : Fintype.equivFin α am < Fintype.equivFin α a := by
      rw [Fin.lt_def, ham_val]; exact hlt
    rw [ite_eq_left hlt']
  by_cases hmem : am ∈ S
  · have hfil : S.filter (fun z => (Fintype.equivFin α z).val < m + 1) =
        insert am (S.filter (fun z => (Fintype.equivFin α z).val < m)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hz, hzm⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hzm with h1 | h1
        · exact Or.inr ⟨hz, h1⟩
        · left
          apply (Fintype.equivFin α).injective
          ext; rw [h1, ham_val]
      · rintro (rfl | ⟨hz, hzm⟩)
        · exact ⟨hmem, by rw [ham_val]; omega⟩
        · exact ⟨hz, by omega⟩
    have hnot : am ∉ S.filter (fun z => (Fintype.equivFin α z).val < m) := by
      simp [ham_val]
    unfold prefixSign
    rw [hfil, Finset.prod_insert hnot, ite_eq_left hmem, ham_orb]
  · have hfil : S.filter (fun z => (Fintype.equivFin α z).val < m + 1) =
        S.filter (fun z => (Fintype.equivFin α z).val < m) := by
      ext z
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨hz, hzm⟩ => ⟨hz, ?_⟩, fun ⟨hz, hzm⟩ => ⟨hz, by omega⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hzm with h1 | h1
      · exact h1
      · exfalso
        apply hmem
        have : z = am := by
          apply (Fintype.equivFin α).injective
          ext; rw [h1, ham_val]
        rwa [← this]
    unfold prefixSign
    rw [hfil, ite_eq_right hmem, one_mul]

/-- Commuting a creation operator `rotCre w` past `creUpTo V m hm S`. -/
lemma rotCre_mul_creUpTo_comm (V : Matrix β α ℂ) (w : β → ℂ) :
    ∀ (m : ℕ) (hm : m ≤ Fintype.card α) (S : Finset α),
      rotCre w * creUpTo V m hm S =
        ((-1 : ℂ) ^ (S.filter (fun z => (Fintype.equivFin α z).val < m)).card) •
          (creUpTo V m hm S * rotCre w)
  | 0, _, _ => by simp [creUpTo]
  | m + 1, hm, S => by
      let am := (Fintype.equivFin α).symm ⟨m, hm⟩
      have ham_val : (Fintype.equivFin α am).val = m := by simp [am]
      rw [creUpTo_succ, ← mul_assoc, rotCre_mul_creUpTo_comm V w m (Nat.le_of_succ_le hm) S]
      change ((-1 : ℂ) ^ (S.filter (fun z => (Fintype.equivFin α z).val < m)).card) •
          (creUpTo V m (Nat.le_of_succ_le hm) S * rotCre w) *
          (if am ∈ S then rotCre (fun b => V b am) else 1) =
        ((-1 : ℂ) ^ (S.filter (fun z => (Fintype.equivFin α z).val < m + 1)).card) •
          ((creUpTo V m (Nat.le_of_succ_le hm) S *
            if am ∈ S then rotCre (fun b => V b am) else 1) * rotCre w)
      by_cases hmem : am ∈ S
      · have hfil : (S.filter (fun z => (Fintype.equivFin α z).val < m + 1)).card =
            (S.filter (fun z => (Fintype.equivFin α z).val < m)).card + 1 := by
          have heq : S.filter (fun z => (Fintype.equivFin α z).val < m + 1) =
              insert am (S.filter (fun z => (Fintype.equivFin α z).val < m)) := by
            ext z; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hz, hzm⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hzm with h1 | h1
              · exact Or.inr ⟨hz, h1⟩
              · left; apply (Fintype.equivFin α).injective; ext; rw [h1, ham_val]
            · rintro (rfl | ⟨hz, hzm⟩)
              · exact ⟨hmem, by rw [ham_val]; omega⟩
              · exact ⟨hz, by omega⟩
          rw [heq, Finset.card_insert_of_notMem (by simp [ham_val])]
        have hac : rotCre w * rotCre (fun b => V b am) =
            -(rotCre (fun b => V b am) * rotCre w) :=
          eq_neg_of_add_eq_zero_left (rotCre_anticomm w _)
        rw [ite_eq_left hmem, hfil, pow_succ, mul_neg_one, Algebra.smul_mul_assoc,
          mul_assoc (creUpTo V m _ S), hac, mul_neg, smul_neg, ← neg_smul, ← mul_assoc]
      · have hfil : S.filter (fun z => (Fintype.equivFin α z).val < m + 1) =
            S.filter (fun z => (Fintype.equivFin α z).val < m) := by
          ext z; simp only [Finset.mem_filter]
          refine ⟨fun ⟨hz, hzm⟩ => ⟨hz, ?_⟩, fun ⟨hz, hzm⟩ => ⟨hz, by omega⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hzm with h1 | h1
          · exact h1
          · exfalso; apply hmem
            have : z = am := by apply (Fintype.equivFin α).injective; ext; rw [h1, ham_val]
            rwa [← this]
        rw [ite_eq_right hmem, hfil, mul_one, mul_one]

/-- Left action of `rotCre (V · a)` on `creUpTo V m hm S`: moves `a` into its canonical slot
with exact Jordan-Wigner sign `jwSign a S`. -/
lemma rotCre_col_mul_creUpTo (V : Matrix β α ℂ) (a : α) :
    ∀ (m : ℕ) (hm : m ≤ Fintype.card α) (S : Finset α),
      rotCre (fun b => V b a) * creUpTo V m hm S =
        if (Fintype.equivFin α a).val < m then
          if a ∈ S then 0
          else (prefixSign a m S : ℂ) • creUpTo V m hm (insert a S)
        else
          (prefixSign a m S : ℂ) • (creUpTo V m hm S * rotCre (fun b => V b a))
  | 0, _, S => by
      simp [creUpTo, prefixSign_zero]
  | m + 1, hm, S => by
      let am := (Fintype.equivFin α).symm ⟨m, hm⟩
      have ham_val : (Fintype.equivFin α am).val = m := by simp [am]
      have ih := rotCre_col_mul_creUpTo V a m (Nat.le_of_succ_le hm) S
      change rotCre (fun b => V b a) * (creUpTo V m (Nat.le_of_succ_le hm) S *
        if am ∈ S then rotCre (fun b => V b am) else 1) = _
      rw [← mul_assoc, ih]
      rcases lt_trichotomy (Fintype.equivFin α a).val m with hlt | heq | hgt
      · have hlt' : (Fintype.equivFin α a).val < m + 1 := by omega
        have hne : am ≠ a := by
          intro h; subst h; omega
        rw [ite_eq_left hlt, ite_eq_left hlt']
        by_cases haS : a ∈ S
        · simp [haS]
        · rw [ite_eq_right haS, ite_eq_right haS,
            prefixSign_eq_jwSign_of_le a (Nat.le_of_lt hlt) S,
            prefixSign_eq_jwSign_of_le a (Nat.le_of_lt hlt') S,
            Algebra.smul_mul_assoc]
          have hmem_ins : am ∈ insert a S ↔ am ∈ S := by simp [hne]
          rw [creUpTo_succ]
          change (jwSign a S : ℂ) •
              (creUpTo V m (Nat.le_of_succ_le hm) (insert a S) *
                if am ∈ S then rotCre (fun b => V b am) else 1) =
            (jwSign a S : ℂ) •
              (creUpTo V m (Nat.le_of_succ_le hm) (insert a S) *
                if am ∈ insert a S then rotCre (fun b => V b am) else 1)
          simp [hmem_ins]
      · have hlt' : (Fintype.equivFin α a).val < m + 1 := by omega
        have hnotlt : ¬((Fintype.equivFin α a).val < m) := by omega
        have ha_eq : am = a := by
          apply (Fintype.equivFin α).injective
          ext; rw [ham_val, heq]
        rw [ite_eq_right hnotlt, ite_eq_left hlt', Algebra.smul_mul_assoc, mul_assoc]
        subst ha_eq
        have hpref : prefixSign am (m + 1) S = prefixSign am m S := by
          have hm1 : (Fintype.equivFin α am).val ≤ m := by omega
          have hm2 : (Fintype.equivFin α am).val ≤ m + 1 := by omega
          rw [prefixSign_eq_jwSign_of_le am hm1 S, prefixSign_eq_jwSign_of_le am hm2 S]
        by_cases haS : am ∈ S
        · rw [ite_eq_left haS, ite_eq_left haS, rotCre_mul_self, mul_zero, smul_zero]
        · have hpre_ins : creUpTo V m (Nat.le_of_succ_le hm) (insert am S) =
              creUpTo V m (Nat.le_of_succ_le hm) S := by
            have : ∀ (k : ℕ) (hk : k ≤ m),
                creUpTo V k (hk.trans (Nat.le_of_succ_le hm)) (insert am S) =
                  creUpTo V k (hk.trans (Nat.le_of_succ_le hm)) S := by
              intro k
              induction k with
              | zero => intro _; rfl
              | succ k ihk =>
                intro hk
                let ak := (Fintype.equivFin α).symm ⟨k, hk.trans (Nat.le_of_succ_le hm)⟩
                have hne : ak ≠ am := by
                  intro h
                  have := congrArg (fun x => (Fintype.equivFin α x).val) h
                  simp [ak, heq] at this
                  omega
                rw [creUpTo_succ, creUpTo_succ, ihk (Nat.le_of_succ_le hk)]
                change creUpTo V k _ S * (if ak ∈ insert am S then _ else 1) =
                  creUpTo V k _ S * (if ak ∈ S then _ else 1)
                simp [hne]
            exact this m le_rfl
          rw [ite_eq_right haS, ite_eq_right haS, mul_one, hpref, creUpTo_succ]
          congr 1
          change _ = creUpTo V m (Nat.le_of_succ_le hm) (insert am S) *
            if am ∈ insert am S then rotCre (fun b => V b am) else 1
          rw [hpre_ins, ite_eq_left (Finset.mem_insert_self am S)]
      · have hnotlt : ¬((Fintype.equivFin α a).val < m) := by omega
        have hnotlt' : ¬((Fintype.equivFin α a).val < m + 1) := by omega
        rw [ite_eq_right hnotlt, ite_eq_right hnotlt', prefixSign_succ hm hgt S, creUpTo_succ]
        by_cases hmem : am ∈ S
        · have hac : rotCre (fun b => V b a) * rotCre (fun b => V b am) =
              -(rotCre (fun b => V b am) * rotCre (fun b => V b a)) :=
            eq_neg_of_add_eq_zero_left (rotCre_anticomm _ _)
          have hsgn : (if am ∈ S then (-1 : ℝ) else 1) = -1 := ite_eq_left hmem
          change ((prefixSign a m S : ℂ) •
              (creUpTo V m (Nat.le_of_succ_le hm) S * rotCre (fun b => V b a))) *
              (if am ∈ S then rotCre (fun b => V b am) else 1) =
            (((if am ∈ S then (-1 : ℝ) else 1) * prefixSign a m S : ℝ) : ℂ) •
              ((creUpTo V m (Nat.le_of_succ_le hm) S *
                if am ∈ S then rotCre (fun b => V b am) else 1) *
                rotCre (fun b => V b a))
          rw [ite_eq_left hmem, hsgn, neg_one_mul, Complex.ofReal_neg, neg_smul,
            Algebra.smul_mul_assoc, mul_assoc (creUpTo V m _ S), hac,
            mul_neg, smul_neg, mul_assoc]
        · have hsgn : (if am ∈ S then (-1 : ℝ) else 1) = 1 := ite_eq_right hmem
          change ((prefixSign a m S : ℂ) •
              (creUpTo V m (Nat.le_of_succ_le hm) S * rotCre (fun b => V b a))) *
              (if am ∈ S then rotCre (fun b => V b am) else 1) =
            (((if am ∈ S then (-1 : ℝ) else 1) * prefixSign a m S : ℝ) : ℂ) •
              ((creUpTo V m (Nat.le_of_succ_le hm) S *
                if am ∈ S then rotCre (fun b => V b am) else 1) *
                rotCre (fun b => V b a))
          rw [ite_eq_right hmem, hsgn, one_mul, mul_one, mul_one]

/-- Full-range creation identity on `creUpTo V (Fintype.card α) le_rfl S`. -/
theorem rotCre_col_mul_creUpTo_full (V : Matrix β α ℂ) (a : α) (S : Finset α) :
    rotCre (fun b => V b a) * creUpTo V (Fintype.card α) le_rfl S =
      if a ∈ S then 0
      else (jwSign a S : ℂ) • creUpTo V (Fintype.card α) le_rfl (insert a S) := by
  rw [rotCre_col_mul_creUpTo V a (Fintype.card α) le_rfl S,
    ite_eq_left (Fintype.equivFin α a).isLt, prefixSign_full]

/-- Any `rotAnn w` orthogonal to every column of `V` anticommutes past `creUpTo V`. -/
lemma rotAnn_mul_creUpTo_of_orth (V : Matrix β α ℂ) (w : β → ℂ)
    (horth : ∀ a : α, star w ⬝ᵥ (fun b => V b a) = 0) :
    ∀ (m : ℕ) (hm : m ≤ Fintype.card α) (S : Finset α),
      rotAnn w * creUpTo V m hm S =
        ((-1 : ℂ) ^ (S.filter (fun z => (Fintype.equivFin α z).val < m)).card) •
          (creUpTo V m hm S * rotAnn w)
  | 0, _, _ => by simp [creUpTo]
  | m + 1, hm, S => by
      let am := (Fintype.equivFin α).symm ⟨m, hm⟩
      have ham_val : (Fintype.equivFin α am).val = m := by simp [am]
      rw [creUpTo_succ, ← mul_assoc, rotAnn_mul_creUpTo_of_orth V w horth m (Nat.le_of_succ_le hm) S]
      change ((-1 : ℂ) ^ (S.filter (fun z => (Fintype.equivFin α z).val < m)).card) •
          (creUpTo V m (Nat.le_of_succ_le hm) S * rotAnn w) *
          (if am ∈ S then rotCre (fun b => V b am) else 1) =
        ((-1 : ℂ) ^ (S.filter (fun z => (Fintype.equivFin α z).val < m + 1)).card) •
          ((creUpTo V m (Nat.le_of_succ_le hm) S *
            if am ∈ S then rotCre (fun b => V b am) else 1) * rotAnn w)
      by_cases hmem : am ∈ S
      · have hfil : (S.filter (fun z => (Fintype.equivFin α z).val < m + 1)).card =
            (S.filter (fun z => (Fintype.equivFin α z).val < m)).card + 1 := by
          have heq : S.filter (fun z => (Fintype.equivFin α z).val < m + 1) =
              insert am (S.filter (fun z => (Fintype.equivFin α z).val < m)) := by
            ext z; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hz, hzm⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hzm with h1 | h1
              · exact Or.inr ⟨hz, h1⟩
              · left; apply (Fintype.equivFin α).injective; ext; rw [h1, ham_val]
            · rintro (rfl | ⟨hz, hzm⟩)
              · exact ⟨hmem, by rw [ham_val]; omega⟩
              · exact ⟨hz, by omega⟩
          rw [heq, Finset.card_insert_of_notMem (by simp [ham_val])]
        have hac0 : rotAnn w * rotCre (fun b => V b am) +
            rotCre (fun b => V b am) * rotAnn w = 0 := by
          rw [rotAnn_rotCre_anticomm, horth am, zero_smul]
        have hac : rotAnn w * rotCre (fun b => V b am) =
            -(rotCre (fun b => V b am) * rotAnn w) :=
          eq_neg_of_add_eq_zero_left hac0
        rw [ite_eq_left hmem, hfil, pow_succ, mul_neg_one, Algebra.smul_mul_assoc,
          mul_assoc (creUpTo V m _ S), hac, mul_neg, smul_neg, ← neg_smul, ← mul_assoc]
      · have hfil : S.filter (fun z => (Fintype.equivFin α z).val < m + 1) =
            S.filter (fun z => (Fintype.equivFin α z).val < m) := by
          ext z; simp only [Finset.mem_filter]
          refine ⟨fun ⟨hz, hzm⟩ => ⟨hz, ?_⟩, fun ⟨hz, hzm⟩ => ⟨hz, by omega⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hzm with h1 | h1
          · exact h1
          · exfalso; apply hmem
            have : z = am := by apply (Fintype.equivFin α).injective; ext; rw [h1, ham_val]
            rwa [← this]
        rw [ite_eq_right hmem, hfil, mul_one, mul_one]

/-- When `V = 1`, `creUpTo 1 (Fintype.card α) le_rfl S` acting on `|∅⟩` gives `|S⟩`. -/
lemma creUpTo_one_fockVac (S : Finset α) :
    creUpTo (1 : Matrix α α ℂ) (Fintype.card α) le_rfl S (fockVac α) = fockKet S := by
  induction S using Finset.induction_on with
  | empty =>
    have h0 : ∀ (m : ℕ) (hm : m ≤ Fintype.card α),
        creUpTo (1 : Matrix α α ℂ) m hm ∅ = 1 := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        change creUpTo (1 : Matrix α α ℂ) m _ ∅ * (if _ ∈ (∅ : Finset α) then _ else 1) = 1
        rw [ih (Nat.le_of_succ_le hm), ite_eq_right (Finset.notMem_empty _), mul_one]
    rw [h0]; rfl
  | @insert a S ha ih =>
    have hcol : (fun b : α => (1 : Matrix α α ℂ) b a) = Pi.single a (1 : ℂ) := by
      funext b; simp [Matrix.one_apply, Pi.single_apply]
    have hstep := congrArg (fun T : Module.End ℂ (Fock α) => T (fockVac α))
      (rotCre_col_mul_creUpTo_full (1 : Matrix α α ℂ) a S)
    rw [ite_eq_right ha, hcol, rotCre_single] at hstep
    simp only [Module.End.mul_apply, LinearMap.smul_apply] at hstep
    rw [ih, create_fockKet, ite_eq_right ha] at hstep
    have hsq : (jwSign a S : ℂ) * (jwSign a S : ℂ) = 1 := by
      exact_mod_cast jwSign_mul_self a S
    have hmul := congrArg ((jwSign a S : ℂ) • ·) hstep
    simp only [smul_smul, hsq, one_smul] at hmul
    exact hmul.symm

/-- Second quantization `Γ(V) : Fock α →ₗ[ℂ] Fock β` of any single-particle matrix `V`. -/
def secondQuant (V : Matrix β α ℂ) : Fock α →ₗ[ℂ] Fock β where
  toFun ψ := ∑ S : Finset α, ψ S • creUpTo V (Fintype.card α) le_rfl S (fockVac β)
  map_add' ψ χ := by
    simp only [WithLp.ofLp_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c ψ := by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.smul_sum, mul_smul]

@[simp] lemma secondQuant_fockKet (V : Matrix β α ℂ) (S : Finset α) :
    secondQuant V (fockKet S) = creUpTo V (Fintype.card α) le_rfl S (fockVac β) := by
  unfold secondQuant
  simp only [LinearMap.coe_mk, AddHom.coe_mk, fockKet_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

@[simp] lemma secondQuant_fockVac (V : Matrix β α ℂ) :
    secondQuant V (fockVac α) = fockVac β := by
  rw [← fockKet_empty, secondQuant_fockKet]
  have h0 : ∀ (m : ℕ) (hm : m ≤ Fintype.card α), creUpTo V m hm ∅ = 1 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      change creUpTo V m _ ∅ * (if _ ∈ (∅ : Finset α) then _ else 1) = 1
      rw [ih (Nat.le_of_succ_le hm), ite_eq_right (Finset.notMem_empty _), mul_one]
  rw [h0]; rfl

@[simp] lemma secondQuant_one (ψ : Fock α) :
    secondQuant (1 : Matrix α α ℂ) ψ = ψ := by
  conv_rhs => rw [fock_decomp ψ]
  unfold secondQuant
  simp only [LinearMap.coe_mk, AddHom.coe_mk, creUpTo_one_fockVac]

/-- Intertwining of creation operators: `a†(V · a) (Γ(V) ψ) = Γ(V) (c_a† ψ)`. -/
theorem rotCre_secondQuant (V : Matrix β α ℂ) (a : α) (ψ : Fock α) :
    rotCre (fun b => V b a) (secondQuant V ψ) = secondQuant V (create a ψ) := by
  conv_lhs => rw [fock_decomp ψ]
  conv_rhs => rw [fock_decomp ψ]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1
  rw [secondQuant_fockKet, create_fockKet]
  have h := congrArg (fun T : Module.End ℂ (Fock β) => T (fockVac β))
    (rotCre_col_mul_creUpTo_full V a S)
  simp only [Module.End.mul_apply] at h
  rw [h]
  by_cases ha : a ∈ S
  · simp [ha]
  · simp [ha, secondQuant_fockKet]

lemma secondQuant_fockKet_sector (V : Matrix β α ℂ) (S : Finset α) :
    ∀ T : Finset β, T.card ≠ S.card → (secondQuant V (fockKet S)) T = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro T hT
    have hne : T ≠ ∅ := fun h => hT (by simp [h])
    simp [fockVac_apply, hne]
  | @insert a S ha ih =>
    intro T hT
    rw [Finset.card_insert_of_notMem ha] at hT
    have hcre : secondQuant V (fockKet (insert a S)) =
        (jwSign a S : ℂ) • rotCre (fun b => V b a) (secondQuant V (fockKet S)) := by
      have h1 := rotCre_secondQuant V a (fockKet S)
      rw [create_fockKet, ite_eq_right ha, map_smul] at h1
      have hsq : (jwSign a S : ℂ) * (jwSign a S : ℂ) = 1 := by
        exact_mod_cast jwSign_mul_self a S
      have hmul := congrArg ((jwSign a S : ℂ) • ·) h1
      simp only [smul_smul, hsq, one_smul] at hmul
      exact hmul.symm
    rw [hcre]
    have h0 := rotCre_sector (g := fun b => V b a) ih T hT
    change (jwSign a S : ℂ) * (rotCre (fun b => V b a) (secondQuant V (fockKet S))) T = 0
    rw [h0, mul_zero]

/-- `secondQuant V` preserves every fixed-particle-number sector. -/
theorem secondQuant_sector (V : Matrix β α ℂ) {k : ℕ} {ψ : Fock α}
    (hψ : ∀ S : Finset α, S.card ≠ k → ψ S = 0) :
    ∀ T : Finset β, T.card ≠ k → (secondQuant V ψ) T = 0 := by
  intro T hT
  rw [fock_decomp ψ, map_sum]
  have hsum : (∑ S : Finset α, (secondQuant V) (ψ S • fockKet S)) T =
      ∑ S : Finset α, ψ S * (secondQuant V (fockKet S)) T := by
    simp [WithLp.ofLp_sum, smul_eq_mul]
  rw [hsum]
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases hS : S.card = k
  · rw [secondQuant_fockKet_sector V S T (by omega), mul_zero]
  · rw [hψ S hS, zero_mul]

omit [Fintype α] [DecidableEq β] in
/-- Column inner product of an isometric matrix `Vᴴ * V = 1`. -/
lemma col_dotProduct_of_isometry {V : Matrix β α ℂ} (hV : Vᴴ * V = 1) (a₁ a₂ : α) :
    star (fun b => V b a₁) ⬝ᵥ (fun b => V b a₂) = if a₁ = a₂ then 1 else 0 := by
  have h := congrFun (congrFun hV a₁) a₂
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.one_apply] using h

/-- Intertwining of annihilation operators for an isometry `Vᴴ * V = 1`:
`a(V · a) (Γ(V) ψ) = Γ(V) (c_a ψ)`. -/
theorem rotAnn_secondQuant {V : Matrix β α ℂ} (hV : Vᴴ * V = 1) (a : α) (ψ : Fock α) :
    rotAnn (fun b => V b a) (secondQuant V ψ) = secondQuant V (annihilate a ψ) := by
  suffices hket : ∀ S : Finset α,
      rotAnn (fun b => V b a) (secondQuant V (fockKet S)) =
        secondQuant V (annihilate a (fockKet S)) by
    conv_lhs => rw [fock_decomp ψ]
    conv_rhs => rw [fock_decomp ψ]
    simp only [map_sum, map_smul, hket]
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert a' S ha' ih =>
    have hsq : (jwSign a' S : ℂ) * (jwSign a' S : ℂ) = 1 := by
      exact_mod_cast jwSign_mul_self a' S
    have hket_ins : fockKet (insert a' S) = (jwSign a' S : ℂ) • create a' (fockKet S) := by
      rw [create_fockKet, ite_eq_right ha', smul_smul, hsq, one_smul]
    rw [hket_ins, map_smul, map_smul, map_smul, map_smul, ← rotCre_secondQuant]
    congr 1
    have hac1 := congrArg (fun T : Module.End ℂ (Fock β) => T (secondQuant V (fockKet S)))
      (rotAnn_rotCre_anticomm (fun b => V b a) (fun b => V b a'))
    simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply,
      Module.End.one_apply, col_dotProduct_of_isometry hV a a'] at hac1
    have hac2 := congrArg (fun T : Module.End ℂ (Fock α) => T (fockKet S))
      (annihilate_create_anticomm a a')
    simp only [LinearMap.add_apply, Module.End.mul_apply] at hac2
    have hsub1 : rotAnn (fun b => V b a) (rotCre (fun b => V b a') (secondQuant V (fockKet S))) =
        (if a = a' then (1 : ℂ) else 0) • secondQuant V (fockKet S) -
          rotCre (fun b => V b a') (rotAnn (fun b => V b a) (secondQuant V (fockKet S))) :=
      eq_sub_of_add_eq hac1
    rw [hsub1, ih, rotCre_secondQuant, ← map_smul, ← map_sub]
    congr 1
    refine (eq_sub_of_add_eq (hac2.trans ?_)).symm
    by_cases haa : a = a' <;> simp [haa]

/-- **Isometry of `secondQuant V`**: when `Vᴴ * V = 1`, `Γ(V)` preserves inner products on Fock space. -/
theorem secondQuant_inner {V : Matrix β α ℂ} (hV : Vᴴ * V = 1) (ψ₁ ψ₂ : Fock α) :
    ⟪secondQuant V ψ₁, secondQuant V ψ₂⟫_ℂ = ⟪ψ₁, ψ₂⟫_ℂ := by
  suffices hket : ∀ (S : Finset α) (χ : Fock α),
      ⟪secondQuant V (fockKet S), secondQuant V χ⟫_ℂ = ⟪fockKet S, χ⟫_ℂ by
    conv_lhs => rw [fock_decomp ψ₁, map_sum]
    conv_rhs => rw [fock_decomp ψ₁]
    rw [sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [map_smul, inner_smul_left, inner_smul_left, hket]
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro χ
    rw [fockKet_empty, secondQuant_fockVac,
      ← fockKet_empty (ι := β), ← fockKet_empty (ι := α),
      inner_fockKet_left, inner_fockKet_left]
    rw [fock_decomp χ, map_sum]
    have hsum1 : (∑ T : Finset α, (secondQuant V) (χ T • fockKet T)) ∅ =
        ∑ T : Finset α, χ T * (secondQuant V (fockKet T)) ∅ := by
      simp [WithLp.ofLp_sum, smul_eq_mul]
    have hsum2 : (∑ T : Finset α, χ T • fockKet T) ∅ =
        ∑ T : Finset α, χ T * fockKet T ∅ := by
      simp [WithLp.ofLp_sum, smul_eq_mul]
    rw [hsum1, hsum2]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hT : T = ∅
    · subst hT; simp [fockVac_apply]
    · have hc : (∅ : Finset β).card ≠ T.card := by
        intro h; exact hT (Finset.card_eq_zero.mp h.symm)
      rw [secondQuant_fockKet_sector V T ∅ hc, fockKet_apply, ite_eq_right (Ne.symm hT)]
  | @insert a S ha ih =>
    intro χ
    have hsq : (jwSign a S : ℂ) * (jwSign a S : ℂ) = 1 := by
      exact_mod_cast jwSign_mul_self a S
    have hket_ins : fockKet (insert a S) = (jwSign a S : ℂ) • create a (fockKet S) := by
      rw [create_fockKet, ite_eq_right ha, smul_smul, hsq, one_smul]
    rw [hket_ins, map_smul, inner_smul_left, inner_smul_left]
    congr 1
    rw [← rotCre_secondQuant, ← adjoint_rotAnn, LinearMap.adjoint_inner_left,
      rotAnn_secondQuant hV, ih]
    rw [create, LinearMap.adjoint_inner_left]

theorem secondQuant_norm {V : Matrix β α ℂ} (hV : Vᴴ * V = 1) (ψ : Fock α) :
    ‖secondQuant V ψ‖ = ‖ψ‖ := by
  have h := secondQuant_inner hV ψ ψ
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have hr := congrArg Complex.re h
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] at hr
  nlinarith [norm_nonneg (secondQuant V ψ), norm_nonneg ψ]

/-- **Local annihilation identity on the output Fock space**:
for any isometry `V` (`Vᴴ * V = 1`) and any output orbital `b : β`,
`annihilate b (secondQuant V ψ) = secondQuant V (∑ a : α, V b a • annihilate a ψ)`. -/
theorem annihilate_secondQuant {V : Matrix β α ℂ} (hV : Vᴴ * V = 1) (b : β) (ψ : Fock α) :
    annihilate b (secondQuant V ψ) = secondQuant V (∑ a : α, V b a • annihilate a ψ) := by
  let eb : β → ℂ := Pi.single b (1 : ℂ)
  let wpar : β → ℂ := fun b' => ∑ a : α, conj (V b a) * V b' a
  let wperp : β → ℂ := eb - wpar
  have horth : ∀ a₀ : α, star wperp ⬝ᵥ (fun b' => V b' a₀) = 0 := by
    intro a₀
    have h1 : star eb ⬝ᵥ (fun b' => V b' a₀) = V b a₀ := by
      simp [eb, dotProduct, Pi.single_apply]
    have h2 : star wpar ⬝ᵥ (fun b' => V b' a₀) = V b a₀ := by
      calc star wpar ⬝ᵥ (fun b' => V b' a₀)
          = ∑ b' : β, (∑ a : α, V b a * conj (V b' a)) * V b' a₀ := by
            simp [wpar, dotProduct]
        _ = ∑ a : α, V b a * (star (fun b' => V b' a) ⬝ᵥ (fun b' => V b' a₀)) := by
            simp_rw [Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.mul_sum]
            rfl
        _ = V b a₀ := by
            simp [col_dotProduct_of_isometry hV]
    change star (eb - wpar) ⬝ᵥ (fun b' => V b' a₀) = 0
    rw [star_sub, sub_dotProduct, h1, h2, sub_self]
  have hperp_zero : rotAnn wperp (secondQuant V ψ) = 0 := by
    rw [fock_decomp ψ]
    simp only [map_sum, map_smul]
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [secondQuant_fockKet]
    have h := congrArg (fun T : Module.End ℂ (Fock β) => T (fockVac β))
      (rotAnn_mul_creUpTo_of_orth V wperp horth (Fintype.card α) le_rfl S)
    simp only [Module.End.mul_apply, LinearMap.smul_apply, rotAnn_fockVac, map_zero,
      smul_zero] at h
    rw [h, smul_zero]
  have hwpar_op : rotAnn wpar = ∑ a : α, V b a • rotAnn (fun b' => V b' a) := by
    have hw : wpar = ∑ a : α, conj (V b a) • (fun b' => V b' a) := by
      funext b'
      simp [wpar, smul_eq_mul]
    rw [hw]
    have hlin : ∀ (s : Finset α),
        rotAnn (∑ a ∈ s, conj (V b a) • (fun b' => V b' a)) =
          ∑ a ∈ s, V b a • rotAnn (fun b' => V b' a) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, rotAnn_add, rotAnn_smul,
          RCLike.star_def, Complex.conj_conj, ih]
    exact hlin Finset.univ
  have heb : rotAnn eb = rotAnn wpar + rotAnn wperp := by
    have : eb = wpar + wperp := by simp [wperp]
    rw [this, rotAnn_add]
  rw [← rotAnn_single b]
  change rotAnn eb (secondQuant V ψ) = _
  rw [heb, LinearMap.add_apply, hperp_zero, add_zero, hwpar_op, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [LinearMap.smul_apply, map_smul, rotAnn_secondQuant hV]

/-- Functoriality of `secondQuant`: `Γ(W * V) = Γ(W) ∘ Γ(V)` for all matrices `W` and `V`. -/
theorem secondQuant_mul {γ : Type*} [Fintype γ] [DecidableEq γ]
    (W : Matrix γ β ℂ) (V : Matrix β α ℂ) (ψ : Fock α) :
    secondQuant (W * V) ψ = secondQuant W (secondQuant V ψ) := by
  suffices hket : ∀ S : Finset α,
      secondQuant (W * V) (fockKet S) = secondQuant W (secondQuant V (fockKet S)) by
    conv_lhs => rw [fock_decomp ψ]
    conv_rhs => rw [fock_decomp ψ]
    simp only [map_sum, map_smul, hket]
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert a S ha ih =>
    have hsq : (jwSign a S : ℂ) * (jwSign a S : ℂ) = 1 := by
      exact_mod_cast jwSign_mul_self a S
    have hket_ins : fockKet (insert a S) = (jwSign a S : ℂ) • create a (fockKet S) := by
      rw [create_fockKet, ite_eq_right ha, smul_smul, hsq, one_smul]
    rw [hket_ins, map_smul, map_smul, map_smul, ← rotCre_secondQuant, ← rotCre_secondQuant, ih]
    congr 1
    have hlin : secondQuant W (rotCre (fun b => V b a) (secondQuant V (fockKet S))) =
        rotCre (fun c => (W * V) c a) (secondQuant W (secondQuant V (fockKet S))) := by
      unfold rotCre
      rw [LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
      simp_rw [LinearMap.smul_apply, map_smul, ← rotCre_secondQuant]
      unfold rotCre
      simp_rw [LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul,
        Matrix.mul_apply, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
      rw [mul_comm]
    exact hlin.symm

/-- **One-particle density matrix transformation under `secondQuant V`**:
for `Vᴴ * V = 1`, `γ_{Γ(V) ψ} = V * γ_ψ * Vᴴ` where `γ_ψ a₁ a₂ = ⟪annihilate a₂ ψ, annihilate a₁ ψ⟫_ℂ`. -/
theorem oneRDM_secondQuant {V : Matrix β α ℂ} (hV : Vᴴ * V = 1) (ψ : Fock α) (b₁ b₂ : β) :
    ⟪annihilate b₂ (secondQuant V ψ), annihilate b₁ (secondQuant V ψ)⟫_ℂ =
      ∑ a₁ : α, ∑ a₂ : α,
        V b₁ a₁ * ⟪annihilate a₂ ψ, annihilate a₁ ψ⟫_ℂ * conj (V b₂ a₂) := by
  rw [annihilate_secondQuant hV b₂ ψ, annihilate_secondQuant hV b₁ ψ, secondQuant_inner hV,
    sum_inner]
  simp_rw [inner_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
  rw [inner_smul_left, inner_smul_right]
  ring

omit [Fintype α] in
/-- If `V` is an isometry (`Vᴴ * V = 1`) and row `b₀` of `V` is `δ_{a, a₀}`, then column `a₀`
of `V` is `δ_{b, b₀}`. -/
lemma isometry_col_of_row_delta {V : Matrix β α ℂ} (hV : Vᴴ * V = 1)
    {b₀ : β} {a₀ : α} (hrow : ∀ a : α, V b₀ a = if a = a₀ then 1 else 0) :
    ∀ b : β, V b a₀ = if b = b₀ then 1 else 0 := by
  have hcol1 := congrArg Complex.re (col_dotProduct_of_isometry hV a₀ a₀)
  simp only [↓reduceIte, Complex.one_re, dotProduct, Pi.star_apply, RCLike.star_def,
    Complex.re_sum] at hcol1
  have hnorm_re : ∀ z : ℂ, (conj z * z).re = ‖z‖ ^ 2 := fun z => by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp_rw [hnorm_re] at hcol1
  have hb₀ : V b₀ a₀ = 1 := by simp [hrow a₀]
  have hsplit := Finset.add_sum_erase Finset.univ (fun b : β => ‖V b a₀‖ ^ 2) (Finset.mem_univ b₀)
  rw [hcol1, hb₀, norm_one, one_pow] at hsplit
  have herase : ∑ b ∈ Finset.univ.erase b₀, ‖V b a₀‖ ^ 2 = 0 := by linarith
  intro b
  by_cases hb : b = b₀
  · subst hb; simp [hb₀]
  · rw [ite_eq_right hb]
    have hle : ‖V b a₀‖ ^ 2 ≤ ∑ b' ∈ Finset.univ.erase b₀, ‖V b' a₀‖ ^ 2 :=
      Finset.single_le_sum (f := fun b' : β => ‖V b' a₀‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩)
    rw [herase] at hle
    have h0 : ‖V b a₀‖ = 0 := by nlinarith [norm_nonneg (V b a₀)]
    exact norm_eq_zero.mp h0

/-- Pinned-row annihilation intertwining: if row `b₀` of an isometry `V` is `δ_{a, a₀}`,
then `annihilate b₀ (secondQuant V ψ) = secondQuant V (annihilate a₀ ψ)`. -/
theorem annihilate_secondQuant_of_row_delta {V : Matrix β α ℂ} (hV : Vᴴ * V = 1)
    {b₀ : β} {a₀ : α} (hrow : ∀ a : α, V b₀ a = if a = a₀ then 1 else 0) (ψ : Fock α) :
    annihilate b₀ (secondQuant V ψ) = secondQuant V (annihilate a₀ ψ) := by
  rw [annihilate_secondQuant hV b₀ ψ]
  simp [hrow]

/-- Pinned-row creation intertwining: if row `b₀` of an isometry `V` is `δ_{a, a₀}`,
then `create b₀ (secondQuant V ψ) = secondQuant V (create a₀ ψ)`. -/
theorem create_secondQuant_of_row_delta {V : Matrix β α ℂ} (hV : Vᴴ * V = 1)
    {b₀ : β} {a₀ : α} (hrow : ∀ a : α, V b₀ a = if a = a₀ then 1 else 0) (ψ : Fock α) :
    create b₀ (secondQuant V ψ) = secondQuant V (create a₀ ψ) := by
  have hcol : (fun b : β => V b a₀) = Pi.single b₀ (1 : ℂ) := by
    funext b
    rw [isometry_col_of_row_delta hV hrow b, Pi.single_apply]
  rw [← rotCre_single b₀, ← hcol, rotCre_secondQuant]

/-- Zero-row vanishing: if row `b₀` of an isometry `V` vanishes, then `annihilate b₀ (secondQuant V ψ) = 0`. -/
theorem annihilate_secondQuant_eq_zero_of_row_zero {V : Matrix β α ℂ} (hV : Vᴴ * V = 1)
    {b₀ : β} (hrow : ∀ a : α, V b₀ a = 0) (ψ : Fock α) :
    annihilate b₀ (secondQuant V ψ) = 0 := by
  rw [annihilate_secondQuant hV b₀ ψ]
  simp [hrow]

/-- If `annihilate b₀ Φ = 0`, then `Φ` has zero amplitude on every configuration containing `b₀`. -/
lemma apply_eq_zero_of_annihilate_eq_zero {Φ : Fock β} {b₀ : β}
    (h : annihilate b₀ Φ = 0) {T : Finset β} (hb₀ : b₀ ∈ T) :
    Φ T = 0 := by
  have h0 : (annihilate b₀ Φ) (T.erase b₀) = 0 := by simp [h]
  rw [annihilate_apply, ite_eq_right (Finset.notMem_erase b₀ T), Finset.insert_erase hb₀] at h0
  have hne : (jwSign b₀ (T.erase b₀) : ℂ) ≠ 0 := by
    intro hc
    have hsq := jwSign_mul_self b₀ (T.erase b₀)
    have hr : jwSign b₀ (T.erase b₀) = 0 := Complex.ofReal_eq_zero.mp hc
    rw [hr, mul_zero] at hsq
    norm_num at hsq
  exact (mul_eq_zero.mp h0).resolve_left hne

/-- Fermion-number parity power `((-1) ^ (|S| * k))` on `Fock α`. -/
def parityPow (k : ℕ) : Fock α →ₗ[ℂ] Fock α where
  toFun ψ := WithLp.toLp 2 (fun S : Finset α => ((-1 : ℂ) ^ (S.card * k)) * ψ S)
  map_add' ψ χ := by
    ext S
    change ((-1 : ℂ) ^ (S.card * k)) * (ψ S + χ S) =
      ((-1 : ℂ) ^ (S.card * k)) * ψ S + ((-1 : ℂ) ^ (S.card * k)) * χ S
    ring
  map_smul' c ψ := by
    ext S
    change ((-1 : ℂ) ^ (S.card * k)) * (c * ψ S) = c * (((-1 : ℂ) ^ (S.card * k)) * ψ S)
    ring

omit [DecidableEq α] in
@[simp] lemma parityPow_apply (k : ℕ) (ψ : Fock α) (S : Finset α) :
    parityPow k ψ S = ((-1 : ℂ) ^ (S.card * k)) * ψ S := rfl

omit [DecidableEq α] in
@[simp] lemma parityPow_zero (ψ : Fock α) : parityPow 0 ψ = ψ := by
  ext S; simp

lemma parityPow_fockKet (k : ℕ) (S : Finset α) :
    parityPow k (fockKet S) = ((-1 : ℂ) ^ (S.card * k)) • fockKet S := by
  ext T
  rw [parityPow_apply]
  change ((-1 : ℂ) ^ (T.card * k)) * fockKet S T = ((-1 : ℂ) ^ (S.card * k)) * fockKet S T
  rw [fockKet_apply]
  by_cases hTS : T = S
  · subst hTS; rfl
  · simp [hTS]

omit [DecidableEq α] in
lemma parityPow_add (k₁ k₂ : ℕ) (ψ : Fock α) :
    parityPow (k₁ + k₂) ψ = parityPow k₁ (parityPow k₂ ψ) := by
  ext S
  simp only [parityPow_apply, mul_add, pow_add]
  ring

omit [DecidableEq α] in
lemma parityPow_two_mul (k : ℕ) (ψ : Fock α) :
    parityPow (2 * k) ψ = ψ := by
  ext S
  have h1 : (-1 : ℂ) ^ (S.card * (2 * k)) = 1 := by
    rw [show S.card * (2 * k) = 2 * (S.card * k) by ring, pow_mul]
    norm_num
  simp [h1]

omit [DecidableEq α] in
@[simp] lemma parityPow_idem (k : ℕ) (ψ : Fock α) :
    parityPow k (parityPow k ψ) = ψ := by
  rw [← parityPow_add, ← two_mul, parityPow_two_mul]

omit [DecidableEq α] in
lemma parityPow_inner (k : ℕ) (ψ₁ ψ₂ : Fock α) :
    ⟪parityPow k ψ₁, parityPow k ψ₂⟫_ℂ = ⟪ψ₁, ψ₂⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [parityPow_apply, RCLike.inner_apply, map_mul, map_pow, map_neg, map_one]
  have hsq : (-1 : ℂ) ^ (S.card * k) * (-1 : ℂ) ^ (S.card * k) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  linear_combination (conj (ψ₁ S) * ψ₂ S) * hsq

omit [DecidableEq α] in
@[simp] lemma parityPow_norm (k : ℕ) (ψ : Fock α) :
    ‖parityPow k ψ‖ = ‖ψ‖ := by
  have h := parityPow_inner k ψ ψ
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have hr := congrArg Complex.re h
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] at hr
  nlinarith [norm_nonneg (parityPow k ψ), norm_nonneg ψ]

lemma annihilate_parityPow (k : ℕ) (a : α) (ψ : Fock α) :
    annihilate a (parityPow k ψ) = ((-1 : ℂ) ^ k) • parityPow k (annihilate a ψ) := by
  ext S
  have hrhs : (((-1 : ℂ) ^ k) • parityPow k (annihilate a ψ)) S =
      ((-1 : ℂ) ^ k) * (parityPow k (annihilate a ψ) S) := by simp
  rw [hrhs, parityPow_apply, annihilate_apply, annihilate_apply]
  by_cases ha : a ∈ S
  · simp [ha]
  · simp only [ite_eq_right ha, parityPow_apply, Finset.card_insert_of_notMem ha,
      Nat.add_mul, one_mul, pow_add]
    ring

lemma create_parityPow (k : ℕ) (a : α) (ψ : Fock α) :
    create a (parityPow k ψ) = ((-1 : ℂ) ^ k) • parityPow k (create a ψ) := by
  ext S
  have hrhs : (((-1 : ℂ) ^ k) • parityPow k (create a ψ)) S =
      ((-1 : ℂ) ^ k) * (parityPow k (create a ψ) S) := by simp
  rw [hrhs, parityPow_apply, create_apply, create_apply]
  by_cases ha : a ∈ S
  · have hcard : S.card = (S.erase a).card + 1 := (Finset.card_erase_add_one ha).symm
    have hk2 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    simp only [ite_eq_left ha, parityPow_apply]
    rw [hcard, Nat.add_mul, one_mul, pow_add]
    linear_combination (-(jwSign a (S.erase a) : ℂ) * ψ (S.erase a) *
      (-1 : ℂ) ^ ((S.erase a).card * k)) * hk2
  · simp [ha]

lemma parityPow_secondQuant (V : Matrix β α ℂ) (k : ℕ) (ψ : Fock α) :
    parityPow k (secondQuant V ψ) = secondQuant V (parityPow k ψ) := by
  conv_lhs => rw [fock_decomp ψ]
  conv_rhs => rw [fock_decomp ψ]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [parityPow_fockKet, map_smul]
  congr 1
  ext T
  rw [parityPow_apply]
  have hrhs : (((-1 : ℂ) ^ (S.card * k)) • secondQuant V (fockKet S)) T =
      ((-1 : ℂ) ^ (S.card * k)) * (secondQuant V (fockKet S) T) := by simp [smul_eq_mul]
  rw [hrhs]
  by_cases hcard : T.card = S.card
  · rw [hcard]
  · rw [secondQuant_fockKet_sector V S T hcard, mul_zero, mul_zero]

end SecondQuant

/-! ## Section 3: Fermionic wedge product `fockWedge` and `unwrapWedge` on `Fock (α₁ ⊕ α₂)` -/

section FockWedge

variable {α₁ α₂ : Type*} [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂]

/-- Block inclusion matrix `α₁ → α₁ ⊕ α₂`. -/
def inlMat (α₁ α₂ : Type*) [DecidableEq α₁] [DecidableEq α₂] : Matrix (α₁ ⊕ α₂) α₁ ℂ :=
  Matrix.of fun b a₁ => if b = Sum.inl a₁ then 1 else 0

/-- Block inclusion matrix `α₂ → α₁ ⊕ α₂`. -/
def inrMat (α₁ α₂ : Type*) [DecidableEq α₁] [DecidableEq α₂] : Matrix (α₁ ⊕ α₂) α₂ ℂ :=
  Matrix.of fun b a₂ => if b = Sum.inr a₂ then 1 else 0

omit [Fintype α₁] [Fintype α₂] in
lemma inlMat_col (a₁ : α₁) :
    (fun b : α₁ ⊕ α₂ => inlMat α₁ α₂ b a₁) = Pi.single (Sum.inl a₁) (1 : ℂ) := by
  funext b; simp [inlMat, Pi.single_apply]

omit [Fintype α₁] [Fintype α₂] in
lemma inrMat_col (a₂ : α₂) :
    (fun b : α₁ ⊕ α₂ => inrMat α₁ α₂ b a₂) = Pi.single (Sum.inr a₂) (1 : ℂ) := by
  funext b; simp [inrMat, Pi.single_apply]

lemma inlMat_conjTranspose_mul_self :
    (inlMat α₁ α₂)ᴴ * inlMat α₁ α₂ = 1 := by
  ext a a'
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [inlMat, Matrix.one_apply, eq_comm]

lemma inrMat_conjTranspose_mul_self :
    (inrMat α₁ α₂)ᴴ * inrMat α₁ α₂ = 1 := by
  ext a a'
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [inrMat, Matrix.one_apply, eq_comm]

/-- Fermionic wedge product `u₁ ∧ u₂ ∈ Fock (α₁ ⊕ α₂)` placing all `Sum.inl` creation operators
to the left of all `Sum.inr` creation operators. -/
def fockWedge : Fock α₁ →ₗ[ℂ] Fock α₂ →ₗ[ℂ] Fock (α₁ ⊕ α₂) where
  toFun u₁ :=
    { toFun := fun u₂ =>
        ∑ S₁ : Finset α₁,
          u₁ S₁ • creUpTo (inlMat α₁ α₂) (Fintype.card α₁) le_rfl S₁
            (secondQuant (inrMat α₁ α₂) u₂)
      map_add' := fun u₂ v₂ => by
        simp only [map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c u₂ => by
        simp only [map_smul, smul_comm _ c, Finset.smul_sum, RingHom.id_apply] }
  map_add' u₁ v₁ := by
    refine LinearMap.ext fun u₂ => ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, WithLp.ofLp_add,
      Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c u₁ := by
    refine LinearMap.ext fun u₂ => ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

@[simp] lemma fockWedge_add_left (u₁ v₁ : Fock α₁) (u₂ : Fock α₂) :
    fockWedge (u₁ + v₁) u₂ = fockWedge u₁ u₂ + fockWedge v₁ u₂ := by
  rw [map_add, LinearMap.add_apply]

@[simp] lemma fockWedge_smul_left (c : ℂ) (u₁ : Fock α₁) (u₂ : Fock α₂) :
    fockWedge (c • u₁) u₂ = c • fockWedge u₁ u₂ := by
  rw [map_smul, LinearMap.smul_apply]

@[simp] lemma fockWedge_zero_left (u₂ : Fock α₂) :
    fockWedge (0 : Fock α₁) u₂ = 0 := by
  rw [map_zero, LinearMap.zero_apply]

lemma fockWedge_sum_left {κ : Type*} (s : Finset κ) (f : κ → Fock α₁) (u₂ : Fock α₂) :
    fockWedge (∑ i ∈ s, f i) u₂ = ∑ i ∈ s, fockWedge (f i) u₂ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, fockWedge_add_left, ih]

lemma fockWedge_sum_right {κ : Type*} (s : Finset κ) (u₁ : Fock α₁) (g : κ → Fock α₂) :
    fockWedge u₁ (∑ i ∈ s, g i) = ∑ i ∈ s, fockWedge u₁ (g i) :=
  map_sum (fockWedge u₁) g s

@[simp] lemma fockWedge_fockKet_left (S₁ : Finset α₁) (u₂ : Fock α₂) :
    fockWedge (fockKet S₁) u₂ =
      creUpTo (inlMat α₁ α₂) (Fintype.card α₁) le_rfl S₁ (secondQuant (inrMat α₁ α₂) u₂) := by
  unfold fockWedge
  simp only [LinearMap.coe_mk, AddHom.coe_mk, fockKet_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

@[simp] lemma fockWedge_fockVac_left (u₂ : Fock α₂) :
    fockWedge (fockVac α₁) u₂ = secondQuant (inrMat α₁ α₂) u₂ := by
  rw [← fockKet_empty, fockWedge_fockKet_left]
  have h0 : ∀ (m : ℕ) (hm : m ≤ Fintype.card α₁), creUpTo (inlMat α₁ α₂) m hm ∅ = 1 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      change creUpTo (inlMat α₁ α₂) m _ ∅ * (if _ ∈ (∅ : Finset α₁) then _ else 1) = 1
      rw [ih (Nat.le_of_succ_le hm), ite_eq_right (Finset.notMem_empty _), mul_one]
  rw [h0]; rfl

@[simp] lemma fockWedge_fockVac_right (u₁ : Fock α₁) :
    fockWedge u₁ (fockVac α₂) = secondQuant (inlMat α₁ α₂) u₁ := by
  simp only [fockWedge, LinearMap.coe_mk, AddHom.coe_mk, secondQuant_fockVac]
  rfl

@[simp] lemma fockWedge_fockVac :
    fockWedge (fockVac α₁) (fockVac α₂) = fockVac (α₁ ⊕ α₂) := by
  rw [fockWedge_fockVac_left, secondQuant_fockVac]

lemma create_inl_fockWedge (a₁ : α₁) (u₁ : Fock α₁) (u₂ : Fock α₂) :
    create (Sum.inl a₁) (fockWedge u₁ u₂) = fockWedge (create a₁ u₁) u₂ := by
  conv_lhs => rw [fock_decomp u₁]
  conv_rhs => rw [fock_decomp u₁]
  rw [fockWedge_sum_left, map_sum, map_sum, fockWedge_sum_left]
  refine Finset.sum_congr rfl fun S₁ _ => ?_
  rw [fockWedge_smul_left, map_smul, map_smul, fockWedge_smul_left]
  congr 1
  rw [fockWedge_fockKet_left, create_fockKet, ← rotCre_single (Sum.inl a₁), ← inlMat_col a₁]
  have h := congrArg (fun T : Module.End ℂ (Fock (α₁ ⊕ α₂)) =>
    T (secondQuant (inrMat α₁ α₂) u₂))
    (rotCre_col_mul_creUpTo_full (inlMat α₁ α₂) a₁ S₁)
  simp only [Module.End.mul_apply] at h
  rw [h]
  by_cases ha : a₁ ∈ S₁
  · rw [ite_eq_left ha, ite_eq_left ha, LinearMap.zero_apply, fockWedge_zero_left]
  · rw [ite_eq_right ha, ite_eq_right ha, LinearMap.smul_apply, fockWedge_smul_left,
      fockWedge_fockKet_left]

lemma create_inr_fockWedge (a₂ : α₂) (u₁ : Fock α₁) (u₂ : Fock α₂) :
    create (Sum.inr a₂) (fockWedge u₁ u₂) = fockWedge (parityPow 1 u₁) (create a₂ u₂) := by
  conv_lhs => rw [fock_decomp u₁]
  conv_rhs => rw [fock_decomp u₁]
  rw [fockWedge_sum_left, map_sum, map_sum, fockWedge_sum_left]
  refine Finset.sum_congr rfl fun S₁ _ => ?_
  rw [fockWedge_smul_left, map_smul, map_smul, fockWedge_smul_left]
  congr 1
  rw [fockWedge_fockKet_left, parityPow_fockKet, mul_one, fockWedge_smul_left,
    fockWedge_fockKet_left, ← rotCre_single (Sum.inr a₂), ← inrMat_col a₂]
  have h := congrArg (fun T : Module.End ℂ (Fock (α₁ ⊕ α₂)) =>
    T (secondQuant (inrMat α₁ α₂) u₂))
    (rotCre_mul_creUpTo_comm (inlMat α₁ α₂) (fun b => inrMat α₁ α₂ b a₂)
      (Fintype.card α₁) le_rfl S₁)
  have hfil : S₁.filter (fun z => (Fintype.equivFin α₁ z).val < Fintype.card α₁) = S₁ := by
    ext z; simp
  rw [hfil] at h
  simp only [Module.End.mul_apply, LinearMap.smul_apply, rotCre_secondQuant] at h
  exact h

lemma annihilate_inl_fockWedge (a₁ : α₁) (u₁ : Fock α₁) (u₂ : Fock α₂) :
    annihilate (Sum.inl a₁) (fockWedge u₁ u₂) = fockWedge (annihilate a₁ u₁) u₂ := by
  suffices hket : ∀ S₁ : Finset α₁,
      annihilate (Sum.inl a₁) (fockWedge (fockKet S₁) u₂) =
        fockWedge (annihilate a₁ (fockKet S₁)) u₂ by
    conv_lhs => rw [fock_decomp u₁]
    conv_rhs => rw [fock_decomp u₁]
    rw [fockWedge_sum_left, map_sum, map_sum, fockWedge_sum_left]
    refine Finset.sum_congr rfl fun S₁ _ => ?_
    rw [fockWedge_smul_left, map_smul, map_smul, fockWedge_smul_left, hket]
  intro S₁
  induction S₁ using Finset.induction_on with
  | empty =>
    rw [fockKet_empty, annihilate_fockVac, fockWedge_zero_left, fockWedge_fockVac_left]
    have hrow : ∀ a₂ : α₂, inrMat α₁ α₂ (Sum.inl a₁) a₂ = 0 := fun _ => by simp [inrMat]
    exact annihilate_secondQuant_eq_zero_of_row_zero inrMat_conjTranspose_mul_self hrow u₂
  | @insert a₁' S₁ ha₁' ih =>
    have hsq : (jwSign a₁' S₁ : ℂ) * (jwSign a₁' S₁ : ℂ) = 1 := by
      exact_mod_cast jwSign_mul_self a₁' S₁
    have hket_ins : fockKet (insert a₁' S₁) = (jwSign a₁' S₁ : ℂ) • create a₁' (fockKet S₁) := by
      rw [create_fockKet, ite_eq_right ha₁', smul_smul, hsq, one_smul]
    rw [hket_ins, fockWedge_smul_left, map_smul, map_smul, fockWedge_smul_left,
      ← create_inl_fockWedge]
    congr 1
    have hac1 := congrArg (fun T : Module.End ℂ (Fock (α₁ ⊕ α₂)) =>
      T (fockWedge (fockKet S₁) u₂))
      (annihilate_create_anticomm (Sum.inl a₁ : α₁ ⊕ α₂) (Sum.inl a₁'))
    have hac2 := congrArg (fun T : Module.End ℂ (Fock α₁) => T (fockKet S₁))
      (annihilate_create_anticomm a₁ a₁')
    simp only [LinearMap.add_apply, Module.End.mul_apply, Sum.inl.injEq] at hac1 hac2
    have hsub1 := eq_sub_of_add_eq hac1
    have hsub2 := eq_sub_of_add_eq hac2
    rw [hsub1, hsub2, ih, create_inl_fockWedge, map_sub, LinearMap.sub_apply]
    by_cases haa : a₁ = a₁' <;> simp [haa]

lemma annihilate_inr_fockWedge (a₂ : α₂) (u₁ : Fock α₁) (u₂ : Fock α₂) :
    annihilate (Sum.inr a₂) (fockWedge u₁ u₂) = fockWedge (parityPow 1 u₁) (annihilate a₂ u₂) := by
  conv_lhs => rw [fock_decomp u₁]
  conv_rhs => rw [fock_decomp u₁]
  rw [fockWedge_sum_left, map_sum, map_sum, fockWedge_sum_left]
  refine Finset.sum_congr rfl fun S₁ _ => ?_
  rw [fockWedge_smul_left, map_smul, map_smul, fockWedge_smul_left]
  congr 1
  rw [fockWedge_fockKet_left, parityPow_fockKet, mul_one, fockWedge_smul_left,
    fockWedge_fockKet_left, ← rotAnn_single (Sum.inr a₂)]
  have horth : ∀ a₁ : α₁,
      star (Pi.single (Sum.inr a₂ : α₁ ⊕ α₂) (1 : ℂ)) ⬝ᵥ (fun b => inlMat α₁ α₂ b a₁) = 0 := by
    intro a₁
    simp [dotProduct, Pi.single_apply, inlMat]
  have h := congrArg (fun T : Module.End ℂ (Fock (α₁ ⊕ α₂)) =>
    T (secondQuant (inrMat α₁ α₂) u₂))
    (rotAnn_mul_creUpTo_of_orth (inlMat α₁ α₂) (Pi.single (Sum.inr a₂) (1 : ℂ))
      horth (Fintype.card α₁) le_rfl S₁)
  have hfil : S₁.filter (fun z => (Fintype.equivFin α₁ z).val < Fintype.card α₁) = S₁ := by
    ext z; simp
  rw [hfil] at h
  simp only [Module.End.mul_apply, LinearMap.smul_apply] at h
  rw [h, rotAnn_single]
  have hrow : ∀ a₂' : α₂, inrMat α₁ α₂ (Sum.inr a₂) a₂' = if a₂' = a₂ then 1 else 0 := by
    intro a₂'; simp [inrMat, eq_comm]
  rw [annihilate_secondQuant_of_row_delta inrMat_conjTranspose_mul_self hrow]

/-- Every basis wedge `fockWedge (fockKet S₁) (fockKet S₂)` is a `±1` multiple of
`fockKet (Tensor.joinS (Equiv.refl _) S₁ S₂)`. -/
lemma exists_wedgeSign (S₁ : Finset α₁) (S₂ : Finset α₂) :
    ∃ ε : ℝ, ε * ε = 1 ∧
      fockWedge (fockKet S₁) (fockKet S₂) =
        (ε : ℂ) • fockKet (Tensor.joinS (Equiv.refl _) S₁ S₂) := by
  induction S₁ using Finset.induction_on with
  | empty =>
    induction S₂ using Finset.induction_on with
    | empty =>
      refine ⟨1, one_mul 1, ?_⟩
      have hemp : Tensor.joinS (Equiv.refl (α₁ ⊕ α₂)) (∅ : Finset α₁) (∅ : Finset α₂) = ∅ := by
        ext x; simp [Tensor.joinS]
      rw [hemp, fockKet_empty, fockKet_empty, fockWedge_fockVac, fockKet_empty]
      simp
    | @insert a₂ S₂ ha₂ ih₂ =>
      obtain ⟨ε, hε, heq⟩ := ih₂
      have hsq : (jwSign a₂ S₂ : ℂ) * (jwSign a₂ S₂ : ℂ) = 1 := by
        exact_mod_cast jwSign_mul_self a₂ S₂
      have hket_ins : fockKet (insert a₂ S₂) = (jwSign a₂ S₂ : ℂ) • create a₂ (fockKet S₂) := by
        rw [create_fockKet, ite_eq_right ha₂, smul_smul, hsq, one_smul]
      have hpar : parityPow 1 (fockKet (∅ : Finset α₁)) = fockKet (∅ : Finset α₁) := by
        rw [parityPow_fockKet]; simp
      have hstep : fockWedge (fockKet (∅ : Finset α₁)) (fockKet (insert a₂ S₂)) =
          (jwSign a₂ S₂ : ℂ) •
            create (Sum.inr a₂) (fockWedge (fockKet (∅ : Finset α₁)) (fockKet S₂)) := by
        rw [hket_ins, map_smul, create_inr_fockWedge, hpar]
      have hnot : (Sum.inr a₂ : α₁ ⊕ α₂) ∉ Tensor.joinS (Equiv.refl (α₁ ⊕ α₂)) ∅ S₂ := by
        change (Equiv.refl (α₁ ⊕ α₂)) (Sum.inr a₂) ∉ _
        rw [Tensor.inr_mem_joinS]; exact ha₂
      have hins : insert (Sum.inr a₂ : α₁ ⊕ α₂) (Tensor.joinS (Equiv.refl (α₁ ⊕ α₂)) ∅ S₂) =
          Tensor.joinS (Equiv.refl (α₁ ⊕ α₂)) ∅ (insert a₂ S₂) :=
        Tensor.insert_right (Equiv.refl (α₁ ⊕ α₂)) ∅ S₂ a₂
      let η : ℝ := jwSign a₂ S₂ * ε *
        jwSign (Sum.inr a₂) (Tensor.joinS (Equiv.refl (α₁ ⊕ α₂)) ∅ S₂)
      refine ⟨η, ?_, ?_⟩
      · dsimp only [η]
        have h1 := jwSign_mul_self a₂ S₂
        have h2 := jwSign_mul_self (Sum.inr a₂) (Tensor.joinS (Equiv.refl (α₁ ⊕ α₂)) ∅ S₂)
        linear_combination (ε * ε * (jwSign (Sum.inr a₂) (Tensor.joinS (Equiv.refl (α₁ ⊕ α₂)) ∅ S₂) *
          jwSign (Sum.inr a₂) (Tensor.joinS (Equiv.refl (α₁ ⊕ α₂)) ∅ S₂))) * h1 +
          (jwSign (Sum.inr a₂) (Tensor.joinS (Equiv.refl (α₁ ⊕ α₂)) ∅ S₂) *
            jwSign (Sum.inr a₂) (Tensor.joinS (Equiv.refl (α₁ ⊕ α₂)) ∅ S₂)) * hε + h2
      · rw [hstep, heq, map_smul, create_fockKet, ite_eq_right hnot, hins, smul_smul, smul_smul]
        dsimp only [η]
        push_cast
        rfl
  | @insert a₁ S₁ ha₁ ih₁ =>
    obtain ⟨ε, hε, heq⟩ := ih₁
    have hsq : (jwSign a₁ S₁ : ℂ) * (jwSign a₁ S₁ : ℂ) = 1 := by
      exact_mod_cast jwSign_mul_self a₁ S₁
    have hket_ins : fockKet (insert a₁ S₁) = (jwSign a₁ S₁ : ℂ) • create a₁ (fockKet S₁) := by
      rw [create_fockKet, ite_eq_right ha₁, smul_smul, hsq, one_smul]
    have hstep : fockWedge (fockKet (insert a₁ S₁)) (fockKet S₂) =
        (jwSign a₁ S₁ : ℂ) • create (Sum.inl a₁) (fockWedge (fockKet S₁) (fockKet S₂)) := by
      rw [hket_ins, map_smul, LinearMap.smul_apply, create_inl_fockWedge]
    have hnot : (Sum.inl a₁ : α₁ ⊕ α₂) ∉ Tensor.joinS (Equiv.refl _) S₁ S₂ := by
      change (Equiv.refl _) (Sum.inl a₁) ∉ _
      rw [Tensor.inl_mem_joinS]; exact ha₁
    have hins : insert (Sum.inl a₁ : α₁ ⊕ α₂) (Tensor.joinS (Equiv.refl _) S₁ S₂) =
        Tensor.joinS (Equiv.refl _) (insert a₁ S₁) S₂ :=
      Tensor.insert_left (Equiv.refl _) S₁ S₂ a₁
    let η : ℝ := jwSign a₁ S₁ * ε * jwSign (Sum.inl a₁) (Tensor.joinS (Equiv.refl _) S₁ S₂)
    refine ⟨η, ?_, ?_⟩
    · dsimp only [η]
      have h1 := jwSign_mul_self a₁ S₁
      have h2 := jwSign_mul_self (Sum.inl a₁) (Tensor.joinS (Equiv.refl _) S₁ S₂)
      linear_combination (ε * ε * (jwSign (Sum.inl a₁) (Tensor.joinS (Equiv.refl _) S₁ S₂) *
        jwSign (Sum.inl a₁) (Tensor.joinS (Equiv.refl _) S₁ S₂))) * h1 +
        (jwSign (Sum.inl a₁) (Tensor.joinS (Equiv.refl _) S₁ S₂) *
          jwSign (Sum.inl a₁) (Tensor.joinS (Equiv.refl _) S₁ S₂)) * hε + h2
    · rw [hstep, heq, map_smul, create_fockKet, ite_eq_right hnot, hins, smul_smul, smul_smul]
      dsimp only [η]
      push_cast
      rfl

lemma fockWedge_fockKet_inner (S₁ T₁ : Finset α₁) (S₂ T₂ : Finset α₂) :
    ⟪fockWedge (fockKet S₁) (fockKet S₂), fockWedge (fockKet T₁) (fockKet T₂)⟫_ℂ =
      if T₁ = S₁ ∧ T₂ = S₂ then 1 else 0 := by
  by_cases h : T₁ = S₁ ∧ T₂ = S₂
  · obtain ⟨h1, h2⟩ := h
    subst T₁; subst T₂
    rw [ite_eq_left ⟨rfl, rfl⟩]
    obtain ⟨ε, hε, heq⟩ := exists_wedgeSign S₁ S₂
    rw [heq, inner_smul_left, inner_smul_right, inner_fockKet, ite_eq_left rfl,
      Complex.conj_ofReal, mul_one]
    exact_mod_cast hε
  · rw [ite_eq_right h]
    obtain ⟨εS, _, heqS⟩ := exists_wedgeSign S₁ S₂
    obtain ⟨εT, _, heqT⟩ := exists_wedgeSign T₁ T₂
    have hne : Tensor.joinS (Equiv.refl _) T₁ T₂ ≠ Tensor.joinS (Equiv.refl _) S₁ S₂ := by
      rwa [ne_eq, Tensor.joinS_inj]
    rw [heqS, heqT, inner_smul_left, inner_smul_right, inner_fockKet, ite_eq_right hne,
      mul_zero, mul_zero]

/-- **Inner product factorization of `fockWedge`**:
`⟪u₁ ∧ u₂, v₁ ∧ v₂⟫_ℂ = ⟪u₁, v₁⟫_ℂ * ⟪u₂, v₂⟫_ℂ`. -/
theorem fockWedge_inner (u₁ v₁ : Fock α₁) (u₂ v₂ : Fock α₂) :
    ⟪fockWedge u₁ u₂, fockWedge v₁ v₂⟫_ℂ = ⟪u₁, v₁⟫_ℂ * ⟪u₂, v₂⟫_ℂ := by
  conv_lhs => rw [fock_decomp u₁, fock_decomp u₂, fock_decomp v₁, fock_decomp v₂]
  simp_rw [fockWedge_sum_left, fockWedge_smul_left, fockWedge_sum_right, map_smul]
  rw [sum_inner]
  simp_rw [inner_smul_left, sum_inner, inner_smul_left,
    inner_sum, inner_smul_right, inner_sum, inner_smul_right]
  simp_rw [fockWedge_fockKet_inner]
  have h1 : ⟪u₁, v₁⟫_ℂ = ∑ S₁ : Finset α₁, conj (u₁ S₁) * v₁ S₁ := by
    rw [PiLp.inner_apply]; simp [RCLike.inner_apply, mul_comm]
  have h2 : ⟪u₂, v₂⟫_ℂ = ∑ S₂ : Finset α₂, conj (u₂ S₂) * v₂ S₂ := by
    rw [PiLp.inner_apply]; simp [RCLike.inner_apply, mul_comm]
  rw [h1, h2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S₁ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S₂ _ => ?_
  have hinner : ∀ T₁ : Finset α₁,
      (∑ T₂ : Finset α₂, v₂ T₂ * if T₁ = S₁ ∧ T₂ = S₂ then (1 : ℂ) else 0) =
        if T₁ = S₁ then v₂ S₂ else 0 := by
    intro T₁
    by_cases hT₁ : T₁ = S₁
    · subst hT₁; simp [mul_ite]
    · simp [hT₁]
  simp_rw [hinner]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

theorem fockWedge_norm (u₁ : Fock α₁) (u₂ : Fock α₂) :
    ‖fockWedge u₁ u₂‖ = ‖u₁‖ * ‖u₂‖ := by
  have h := fockWedge_inner u₁ u₁ u₂ u₂
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have hr := congrArg Complex.re h
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re] at hr
  nlinarith [norm_nonneg (fockWedge u₁ u₂), mul_nonneg (norm_nonneg u₁) (norm_nonneg u₂)]

/-- **Block-diagonal second quantization on `fockWedge`**:
`Γ(V₁ ⊕ V₂)(u₁ ∧ u₂) = Γ(V₁)(u₁) ∧ Γ(V₂)(u₂)` for all single-particle matrices `V₁` and `V₂`. -/
theorem secondQuant_fromBlocks_fockWedge
    {β₁ β₂ : Type*} [Fintype β₁] [DecidableEq β₁] [Fintype β₂] [DecidableEq β₂]
    (V₁ : Matrix β₁ α₁ ℂ) (V₂ : Matrix β₂ α₂ ℂ) (u₁ : Fock α₁) (u₂ : Fock α₂) :
    secondQuant (Matrix.fromBlocks V₁ 0 0 V₂) (fockWedge u₁ u₂) =
      fockWedge (secondQuant V₁ u₁) (secondQuant V₂ u₂) := by
  have hcol_inl : ∀ a₁ : α₁,
      rotCre (fun b : β₁ ⊕ β₂ => (Matrix.fromBlocks V₁ 0 0 V₂) b (Sum.inl a₁)) =
        ∑ b₁ : β₁, V₁ b₁ a₁ • create (Sum.inl b₁) := by
    intro a₁
    unfold rotCre
    rw [Fintype.sum_sum_type]
    simp
  have hcol_inr : ∀ a₂ : α₂,
      rotCre (fun b : β₁ ⊕ β₂ => (Matrix.fromBlocks V₁ 0 0 V₂) b (Sum.inr a₂)) =
        ∑ b₂ : β₂, V₂ b₂ a₂ • create (Sum.inr b₂) := by
    intro a₂
    unfold rotCre
    rw [Fintype.sum_sum_type]
    simp
  suffices hket : ∀ (S₁ : Finset α₁) (S₂ : Finset α₂),
      secondQuant (Matrix.fromBlocks V₁ 0 0 V₂) (fockWedge (fockKet S₁) (fockKet S₂)) =
        fockWedge (secondQuant V₁ (fockKet S₁)) (secondQuant V₂ (fockKet S₂)) by
    conv_lhs => rw [fock_decomp u₁, fock_decomp u₂]
    conv_rhs => rw [fock_decomp u₁, fock_decomp u₂]
    rw [fockWedge_sum_left, map_sum, map_sum, fockWedge_sum_left]
    refine Finset.sum_congr rfl fun S₁ _ => ?_
    rw [fockWedge_smul_left, map_smul, map_smul, fockWedge_smul_left]
    congr 1
    rw [fockWedge_sum_right, map_sum, map_sum, fockWedge_sum_right]
    refine Finset.sum_congr rfl fun S₂ _ => ?_
    rw [map_smul, map_smul, map_smul, map_smul, hket]
  intro S₁ S₂
  induction S₁ using Finset.induction_on with
  | empty =>
    induction S₂ using Finset.induction_on with
    | empty =>
      simp
    | @insert a₂ S₂ ha₂ ih₂ =>
      have hsq : (jwSign a₂ S₂ : ℂ) * (jwSign a₂ S₂ : ℂ) = 1 := by
        exact_mod_cast jwSign_mul_self a₂ S₂
      have hket_ins : fockKet (insert a₂ S₂) = (jwSign a₂ S₂ : ℂ) • create a₂ (fockKet S₂) := by
        rw [create_fockKet, ite_eq_right ha₂, smul_smul, hsq, one_smul]
      have hpar_α : parityPow 1 (fockKet (∅ : Finset α₁)) = fockKet (∅ : Finset α₁) := by
        rw [parityPow_fockKet]; simp
      have hpar_β : parityPow 1 (fockVac β₁) = fockVac β₁ := by
        rw [← fockKet_empty, parityPow_fockKet]; simp
      have hcre_α : fockWedge (fockKet (∅ : Finset α₁)) (create a₂ (fockKet S₂)) =
          create (Sum.inr a₂) (fockWedge (fockKet (∅ : Finset α₁)) (fockKet S₂)) := by
        rw [create_inr_fockWedge, hpar_α]
      rw [hket_ins, map_smul, map_smul, map_smul, map_smul, hcre_α,
        ← rotCre_secondQuant, hcol_inr, ih₂, fockKet_empty, secondQuant_fockVac]
      congr 1
      rw [LinearMap.sum_apply, ← rotCre_secondQuant, rotCre, LinearMap.sum_apply,
        fockWedge_sum_right]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, create_inr_fockWedge, hpar_β]
  | @insert a₁ S₁ ha₁ ih₁ =>
    have hsq : (jwSign a₁ S₁ : ℂ) * (jwSign a₁ S₁ : ℂ) = 1 := by
      exact_mod_cast jwSign_mul_self a₁ S₁
    have hket_ins : fockKet (insert a₁ S₁) = (jwSign a₁ S₁ : ℂ) • create a₁ (fockKet S₁) := by
      rw [create_fockKet, ite_eq_right ha₁, smul_smul, hsq, one_smul]
    rw [hket_ins, fockWedge_smul_left, map_smul, map_smul, fockWedge_smul_left,
      ← create_inl_fockWedge, ← rotCre_secondQuant, hcol_inl, ih₁, ← rotCre_secondQuant]
    congr 1
    rw [LinearMap.sum_apply, rotCre, LinearMap.sum_apply, fockWedge_sum_left]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, fockWedge_smul_left, create_inl_fockWedge]

/-- Coordinate extraction `⟨S₁ ∧ S₂ | Ψ⟩` of a Fock vector `Ψ ∈ Fock (α₁ ⊕ α₂)`. -/
def unwrapWedge (Ψ : Fock (α₁ ⊕ α₂)) (S₁ : Finset α₁) (S₂ : Finset α₂) : ℂ :=
  ⟪fockWedge (fockKet S₁) (fockKet S₂), Ψ⟫_ℂ

@[simp] lemma unwrapWedge_zero (S₁ : Finset α₁) (S₂ : Finset α₂) :
    unwrapWedge (0 : Fock (α₁ ⊕ α₂)) S₁ S₂ = 0 := by
  simp [unwrapWedge]

lemma unwrapWedge_add (Ψ₁ Ψ₂ : Fock (α₁ ⊕ α₂)) (S₁ : Finset α₁) (S₂ : Finset α₂) :
    unwrapWedge (Ψ₁ + Ψ₂) S₁ S₂ = unwrapWedge Ψ₁ S₁ S₂ + unwrapWedge Ψ₂ S₁ S₂ :=
  inner_add_right _ _ _

lemma unwrapWedge_sub (Ψ₁ Ψ₂ : Fock (α₁ ⊕ α₂)) (S₁ : Finset α₁) (S₂ : Finset α₂) :
    unwrapWedge (Ψ₁ - Ψ₂) S₁ S₂ = unwrapWedge Ψ₁ S₁ S₂ - unwrapWedge Ψ₂ S₁ S₂ :=
  inner_sub_right _ _ _

lemma unwrapWedge_smul (c : ℂ) (Ψ : Fock (α₁ ⊕ α₂)) (S₁ : Finset α₁) (S₂ : Finset α₂) :
    unwrapWedge (c • Ψ) S₁ S₂ = c * unwrapWedge Ψ S₁ S₂ :=
  inner_smul_right _ _ _

@[simp] lemma unwrapWedge_fockWedge (u₁ : Fock α₁) (u₂ : Fock α₂)
    (S₁ : Finset α₁) (S₂ : Finset α₂) :
    unwrapWedge (fockWedge u₁ u₂) S₁ S₂ = u₁ S₁ * u₂ S₂ := by
  rw [unwrapWedge, fockWedge_inner, inner_fockKet_left, inner_fockKet_left]

/-- **Parseval identity for `unwrapWedge`** across the bipartite Fock decomposition. -/
theorem sum_unwrapWedge_conj_mul (Ψ₁ Ψ₂ : Fock (α₁ ⊕ α₂)) :
    (∑ S₁ : Finset α₁, ∑ S₂ : Finset α₂,
      conj (unwrapWedge Ψ₁ S₁ S₂) * unwrapWedge Ψ₂ S₁ S₂) = ⟪Ψ₁, Ψ₂⟫_ℂ := by
  have hterm : ∀ (S₁ : Finset α₁) (S₂ : Finset α₂),
      conj (unwrapWedge Ψ₁ S₁ S₂) * unwrapWedge Ψ₂ S₁ S₂ =
        conj (Ψ₁ (Tensor.joinS (Equiv.refl _) S₁ S₂)) *
          Ψ₂ (Tensor.joinS (Equiv.refl _) S₁ S₂) := by
    intro S₁ S₂
    obtain ⟨ε, hε, heq⟩ := exists_wedgeSign S₁ S₂
    simp only [unwrapWedge, heq, inner_smul_left, inner_fockKet_left,
      Complex.conj_ofReal, map_mul]
    have hsq : (ε : ℂ) * (ε : ℂ) = 1 := by exact_mod_cast hε
    linear_combination (conj (Ψ₁ (Tensor.joinS (Equiv.refl _) S₁ S₂)) *
      Ψ₂ (Tensor.joinS (Equiv.refl _) S₁ S₂)) * hsq
  simp_rw [hterm]
  rw [← Fintype.sum_prod_type']
  let e : Finset α₁ × Finset α₂ ≃ Finset (α₁ ⊕ α₂) :=
    Equiv.ofBijective (fun p => Tensor.joinS (Equiv.refl _) p.1 p.2)
      ⟨fun p q h => Prod.ext (Tensor.joinS_inj _ |>.mp h).1 (Tensor.joinS_inj _ |>.mp h).2,
        fun R => by
          obtain ⟨S₁, S₂, hR⟩ := Tensor.exists_joinS (Equiv.refl _) R
          exact ⟨(S₁, S₂), hR⟩⟩
  calc (∑ p : Finset α₁ × Finset α₂,
          conj (Ψ₁ (e p)) * Ψ₂ (e p))
      = ∑ R : Finset (α₁ ⊕ α₂), conj (Ψ₁ R) * Ψ₂ R :=
        Equiv.sum_comp e (fun R => conj (Ψ₁ R) * Ψ₂ R)
    _ = ⟪Ψ₁, Ψ₂⟫_ℂ := by
        rw [PiLp.inner_apply]; simp [RCLike.inner_apply, mul_comm]

theorem sum_unwrapWedge_norm_sq (Ψ : Fock (α₁ ⊕ α₂)) :
    (∑ S₁ : Finset α₁, ∑ S₂ : Finset α₂, ‖unwrapWedge Ψ S₁ S₂‖ ^ 2) = ‖Ψ‖ ^ 2 := by
  have h := congrArg Complex.re (sum_unwrapWedge_conj_mul Ψ Ψ)
  rw [inner_self_eq_norm_sq_to_K] at h
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.re_sum] at h
  rw [← h]
  refine Finset.sum_congr rfl fun S₁ _ => Finset.sum_congr rfl fun S₂ _ => ?_
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- **Hole-amplitude identity on the left block**:
`unwrapWedge (annihilate (Sum.inl a₁) Ψ) S₁ S₂ = amp (stdSign α₁).sgn (fun T₁ => unwrapWedge Ψ T₁ S₂) S₁ a₁`. -/
theorem unwrapWedge_annihilate_inl (a₁ : α₁) (Ψ : Fock (α₁ ⊕ α₂))
    (S₁ : Finset α₁) (S₂ : Finset α₂) :
    unwrapWedge (annihilate (Sum.inl a₁) Ψ) S₁ S₂ =
      amp (stdSign α₁).sgn (fun T₁ => unwrapWedge Ψ T₁ S₂) S₁ a₁ := by
  unfold unwrapWedge
  rw [show ⟪fockWedge (fockKet S₁) (fockKet S₂), annihilate (Sum.inl a₁) Ψ⟫_ℂ =
    ⟪create (Sum.inl a₁) (fockWedge (fockKet S₁) (fockKet S₂)), Ψ⟫_ℂ from
      (LinearMap.adjoint_inner_left _ _ _).symm,
    create_inl_fockWedge, create_fockKet]
  unfold amp
  by_cases ha : a₁ ∈ S₁
  · simp [ha]
  · rw [ite_eq_right ha, ite_eq_right ha, fockWedge_smul_left, inner_smul_left,
      Complex.conj_ofReal, jwSign_eq_prod_stdSign]
    rfl

/-- Number operator `create (Sum.inl a₁) * annihilate (Sum.inl a₁)` under `unwrapWedge` selects
`a₁ ∈ S₁`. -/
theorem unwrapWedge_num_inl (a₁ : α₁) (Ψ : Fock (α₁ ⊕ α₂))
    (S₁ : Finset α₁) (S₂ : Finset α₂) :
    unwrapWedge (create (Sum.inl a₁) (annihilate (Sum.inl a₁) Ψ)) S₁ S₂ =
      if a₁ ∈ S₁ then unwrapWedge Ψ S₁ S₂ else 0 := by
  unfold unwrapWedge
  have hadj : ⟪fockWedge (fockKet S₁) (fockKet S₂),
      create (Sum.inl a₁) (annihilate (Sum.inl a₁) Ψ)⟫_ℂ =
    ⟪create (Sum.inl a₁) (annihilate (Sum.inl a₁) (fockWedge (fockKet S₁) (fockKet S₂))), Ψ⟫_ℂ := by
    rw [create, LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_left]
  rw [hadj, annihilate_inl_fockWedge, create_inl_fockWedge, annihilate_fockKet]
  by_cases ha : a₁ ∈ S₁
  · have hnot : a₁ ∉ S₁.erase a₁ := Finset.notMem_erase a₁ S₁
    have hsq : (jwSign a₁ (S₁.erase a₁) : ℂ) * (jwSign a₁ (S₁.erase a₁) : ℂ) = 1 := by
      exact_mod_cast jwSign_mul_self a₁ (S₁.erase a₁)
    rw [ite_eq_left ha, ite_eq_left ha, map_smul, create_fockKet, ite_eq_right hnot,
      Finset.insert_erase ha, smul_smul, hsq, one_smul]
  · simp [ha]

/-- Complement number operator `(1 - create (Sum.inl a₁) * annihilate (Sum.inl a₁))` under
`unwrapWedge` selects `a₁ ∉ S₁`. -/
theorem unwrapWedge_compl_num_inl (a₁ : α₁) (Ψ : Fock (α₁ ⊕ α₂))
    (S₁ : Finset α₁) (S₂ : Finset α₂) :
    unwrapWedge (Ψ - create (Sum.inl a₁) (annihilate (Sum.inl a₁) Ψ)) S₁ S₂ =
      if a₁ ∉ S₁ then unwrapWedge Ψ S₁ S₂ else 0 := by
  rw [unwrapWedge_sub, unwrapWedge_num_inl]
  by_cases ha : a₁ ∈ S₁ <;> simp [ha]

/-- If `annihilate (Sum.inl a₁) Ψ = 0`, then `unwrapWedge Ψ S₁ S₂ = 0` whenever `a₁ ∈ S₁`. -/
lemma unwrapWedge_eq_zero_of_annihilate_inl_eq_zero {Ψ : Fock (α₁ ⊕ α₂)} {a₁ : α₁}
    (h : annihilate (Sum.inl a₁) Ψ = 0) {S₁ : Finset α₁} (ha₁ : a₁ ∈ S₁) (S₂ : Finset α₂) :
    unwrapWedge Ψ S₁ S₂ = 0 := by
  have h1 := unwrapWedge_num_inl a₁ Ψ S₁ S₂
  rw [ite_eq_left ha₁, h, map_zero, unwrapWedge_zero] at h1
  exact h1.symm

end FockWedge

/-! ## Section 4: Three-channel contractions and Stinespring/Naimark defect isometry -/

section DefectIsometry

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Rectangular contraction duality**: if `1 - A * Aᴴ ≥ 0`, then `1 - Aᴴ * A ≥ 0`. -/
theorem posSemidef_one_sub_conjTranspose_mul_of_mul_conjTranspose
    {A : Matrix m n ℂ} (h : (1 - A * Aᴴ).PosSemidef) :
    (1 - Aᴴ * A).PosSemidef := by
  let H : Matrix n n ℂ := Aᴴ * A
  have hH : H.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  let U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have heig_le : ∀ i : n, hH.eigenvalues i ≤ 1 := by
    intro i
    let μ : ℝ := hH.eigenvalues i
    change μ ≤ 1
    rcases le_or_gt μ 0 with hle | hpos
    · linarith
    · let v : n → ℂ := ⇑(hH.eigenvectorBasis i)
      let y : m → ℂ := A *ᵥ v
      have hHv : H *ᵥ v = (μ : ℂ) • v := by
        simpa [H, v, μ, RCLike.ofReal_eq_complex_ofReal] using hH.mulVec_eigenvectorBasis i
      have hv_unit : star v ⬝ᵥ v = 1 := by
        have h1 := hH.eigenvectorBasis.orthonormal.1 i
        have h2 : ⟪hH.eigenvectorBasis i, hH.eigenvectorBasis i⟫_ℂ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, h1, RCLike.ofReal_one, one_pow]
        rw [PiLp.inner_apply] at h2
        calc star v ⬝ᵥ v
            = ∑ x : n, v x * conj (v x) := by
              simp [dotProduct, Pi.star_apply, mul_comm]
          _ = 1 := h2
      have hy_sq : star y ⬝ᵥ y = (μ : ℂ) := by
        calc star y ⬝ᵥ y
            = star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := rfl
          _ = star v ⬝ᵥ (H *ᵥ v) := by
              rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]
          _ = (μ : ℂ) * (star v ⬝ᵥ v) := by rw [hHv, dotProduct_smul, smul_eq_mul]
          _ = (μ : ℂ) := by rw [hv_unit, mul_one]
      have h1y : (1 - A * Aᴴ) *ᵥ y = ((1 - μ : ℝ) : ℂ) • y := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]
        have hAAy : (A * Aᴴ) *ᵥ y = (μ : ℂ) • y := by
          change (A * Aᴴ) *ᵥ (A *ᵥ v) = _
          rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec v Aᴴ A, hHv,
            Matrix.mulVec_smul]
        rw [hAAy]
        funext r
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub,
          Complex.ofReal_one]
        ring
      have hnn := h.re_dotProduct_nonneg y
      rw [h1y, dotProduct_smul, smul_eq_mul, hy_sq, ← Complex.ofReal_mul,
        RCLike.re_eq_complex_re, Complex.ofReal_re] at hnn
      nlinarith
  let d : n → ℂ := fun i => ((1 - hH.eigenvalues i : ℝ) : ℂ)
  have hd_psd : (Matrix.diagonal d).PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i => ?_
    change (0 : ℂ) ≤ ((1 - hH.eigenvalues i : ℝ) : ℂ)
    rw [Complex.nonneg_iff]
    exact ⟨by rw [Complex.ofReal_re]; exact sub_nonneg.mpr (heig_le i), (Complex.ofReal_im _).symm⟩
  have hspec : H = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  have hdecomp : 1 - H = U * Matrix.diagonal d * Uᴴ := by
    rw [hspec, ← hUU]
    calc U * Uᴴ - U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ
        = U * (1 - Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) * Uᴴ := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
      _ = U * Matrix.diagonal d * Uᴴ := by
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij; simp [d]
          · simp [d, hij]
  rw [hdecomp]
  exact hd_psd.mul_mul_conjTranspose_same U

/-- Hermitian positive semidefinite square root `B^{1/2}` of a PSD matrix `B`. -/
def hermSqrt {B : Matrix n n ℂ} (hB : B.PosSemidef) : Matrix n n ℂ :=
  posSemidefFactor hB * (hB.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ

lemma hermSqrt_isHermitian {B : Matrix n n ℂ} (hB : B.PosSemidef) :
    (hermSqrt hB).IsHermitian := by
  let U : Matrix n n ℂ := (hB.1.eigenvectorUnitary : Matrix n n ℂ)
  let D : Matrix n n ℂ :=
    Matrix.diagonal (fun i => ((Real.sqrt (hB.1.eigenvalues i) : ℝ) : ℂ))
  have hDh : Dᴴ = D := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij]
  change (U * D * Uᴴ)ᴴ = U * D * Uᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hDh, Matrix.mul_assoc]

lemma hermSqrt_conjTranspose_mul_self {B : Matrix n n ℂ} (hB : B.PosSemidef) :
    (hermSqrt hB)ᴴ * hermSqrt hB = B := by
  let U : Matrix n n ℂ := (hB.1.eigenvectorUnitary : Matrix n n ℂ)
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hB.1.eigenvectorUnitary
  rw [(hermSqrt_isHermitian hB).eq]
  unfold hermSqrt
  change (posSemidefFactor hB * Uᴴ) * (posSemidefFactor hB * Uᴴ) = B
  have hcomm : posSemidefFactor hB * Uᴴ * (posSemidefFactor hB * Uᴴ) =
      posSemidefFactor hB * (posSemidefFactor hB)ᴴ := by
    unfold posSemidefFactor
    change U * _ * Uᴴ * (U * _ * Uᴴ) = U * _ * (U * _)ᴴ
    let D : Matrix n n ℂ :=
      Matrix.diagonal (fun i => ((Real.sqrt (hB.1.eigenvalues i) : ℝ) : ℂ))
    have hDh : Dᴴ = D := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [D]
      · simp [D, hij, Ne.symm hij]
    have hUHU : Uᴴ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        Unitary.coe_star_mul_self hB.1.eigenvectorUnitary
    rw [Matrix.conjTranspose_mul, hDh]
    calc U * D * Uᴴ * (U * D * Uᴴ)
        = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * D * (D * Uᴴ) := by rw [hUHU, Matrix.mul_one, Matrix.mul_assoc]
  rw [hcomm]
  exact posSemidefFactor_mul_conjTranspose hB

/-- Stinespring/Naimark defect isometry `V g = (A g, (1 - Aᴴ A)^{1/2} g)` of Section 13.3. -/
def defectIsometry {A : Matrix m n ℂ} (hA : (1 - Aᴴ * A).PosSemidef) :
    Matrix (m ⊕ n) n ℂ :=
  Matrix.of fun b j =>
    match b with
    | Sum.inl i => A i j
    | Sum.inr k => hermSqrt hA k j

omit [DecidableEq m] in
@[simp] lemma defectIsometry_inl {A : Matrix m n ℂ} (hA : (1 - Aᴴ * A).PosSemidef)
    (i : m) (j : n) :
    defectIsometry hA (Sum.inl i) j = A i j := rfl

omit [DecidableEq m] in
@[simp] lemma defectIsometry_inr {A : Matrix m n ℂ} (hA : (1 - Aᴴ * A).PosSemidef)
    (k : n) (j : n) :
    defectIsometry hA (Sum.inr k) j = hermSqrt hA k j := rfl

omit [DecidableEq m] in
/-- **`defectIsometry hA` is an exact isometry (`Vᴴ * V = 1`).** -/
theorem defectIsometry_conjTranspose_mul_self {A : Matrix m n ℂ}
    (hA : (1 - Aᴴ * A).PosSemidef) :
    (defectIsometry hA)ᴴ * defectIsometry hA = 1 := by
  ext j₁ j₂
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  change (∑ i : m, (Aᴴ) j₁ i * A i j₂) +
      (∑ k : n, ((hermSqrt hA)ᴴ) j₁ k * hermSqrt hA k j₂) = (1 : Matrix n n ℂ) j₁ j₂
  rw [← Matrix.mul_apply, ← Matrix.mul_apply, hermSqrt_conjTranspose_mul_self hA,
    ← Matrix.add_apply, add_sub_cancel]

/-- Three-channel row block matrix `A = (A₁ | A₂ | A₃) : Matrix m ((n₁ ⊕ n₂) ⊕ n₃) ℂ`. -/
def threeChannelMat {n₁ n₂ n₃ : Type*}
    (A₁ : Matrix m n₁ ℂ) (A₂ : Matrix m n₂ ℂ) (A₃ : Matrix m n₃ ℂ) :
    Matrix m ((n₁ ⊕ n₂) ⊕ n₃) ℂ :=
  Matrix.of fun i a =>
    match a with
    | Sum.inl (Sum.inl j₁) => A₁ i j₁
    | Sum.inl (Sum.inr j₂) => A₂ i j₂
    | Sum.inr j₃ => A₃ i j₃

omit [Fintype m] [DecidableEq m] in
@[simp] lemma threeChannelMat_inl_inl {n₁ n₂ n₃ : Type*}
    (A₁ : Matrix m n₁ ℂ) (A₂ : Matrix m n₂ ℂ) (A₃ : Matrix m n₃ ℂ) (i : m) (j₁ : n₁) :
    threeChannelMat A₁ A₂ A₃ i (Sum.inl (Sum.inl j₁)) = A₁ i j₁ := rfl

omit [Fintype m] [DecidableEq m] in
@[simp] lemma threeChannelMat_inl_inr {n₁ n₂ n₃ : Type*}
    (A₁ : Matrix m n₁ ℂ) (A₂ : Matrix m n₂ ℂ) (A₃ : Matrix m n₃ ℂ) (i : m) (j₂ : n₂) :
    threeChannelMat A₁ A₂ A₃ i (Sum.inl (Sum.inr j₂)) = A₂ i j₂ := rfl

omit [Fintype m] [DecidableEq m] in
@[simp] lemma threeChannelMat_inr {n₁ n₂ n₃ : Type*}
    (A₁ : Matrix m n₁ ℂ) (A₂ : Matrix m n₂ ℂ) (A₃ : Matrix m n₃ ℂ) (i : m) (j₃ : n₃) :
    threeChannelMat A₁ A₂ A₃ i (Sum.inr j₃) = A₃ i j₃ := rfl

omit [Fintype m] [DecidableEq m] in
/-- `A * Aᴴ = A₁ * A₁ᴴ + A₂ * A₂ᴴ + A₃ * A₃ᴴ` for `A = threeChannelMat A₁ A₂ A₃`. -/
theorem threeChannelMat_mul_conjTranspose {n₁ n₂ n₃ : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype n₃]
    (A₁ : Matrix m n₁ ℂ) (A₂ : Matrix m n₂ ℂ) (A₃ : Matrix m n₃ ℂ) :
    threeChannelMat A₁ A₂ A₃ * (threeChannelMat A₁ A₂ A₃)ᴴ =
      A₁ * A₁ᴴ + A₂ * A₂ᴴ + A₃ * A₃ᴴ := by
  ext i₁ i₂
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [Matrix.mul_apply, Matrix.add_apply]

omit [DecidableEq n] in
/-- If `T : Matrix m n ℂ` is an `ℓ²` contraction (`1 - T * Tᴴ ≥ 0`) and `φ : m → ℝ`,
then `(Diag(φ) * T) * (Diag(φ) * T)ᴴ ≤ Diag(φ²)`, i.e.,
`Matrix.diagonal (fun i => ((φ i ^ 2 : ℝ) : ℂ)) - (D * T) * (D * T)ᴴ` is PSD. -/
lemma posSemidef_diag_sq_sub_mul_conjTranspose
    {T : Matrix m n ℂ} (hT : (1 - T * Tᴴ).PosSemidef) (φ : m → ℝ) :
    let D : Matrix m m ℂ := Matrix.diagonal (fun i => (φ i : ℂ))
    (Matrix.diagonal (fun i => ((φ i ^ 2 : ℝ) : ℂ)) - (D * T) * (D * T)ᴴ).PosSemidef := by
  intro D
  have hDh : Dᴴ = D := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij]
  have hDD : D * 1 * Dᴴ = Matrix.diagonal (fun i => ((φ i ^ 2 : ℝ) : ℂ)) := by
    rw [Matrix.mul_one, hDh, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; push_cast; ring
  have hrew : Matrix.diagonal (fun i => ((φ i ^ 2 : ℝ) : ℂ)) - (D * T) * (D * T)ᴴ =
      D * (1 - T * Tᴴ) * Dᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hDD, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hrew]
  exact hT.mul_mul_conjTranspose_same D

end DefectIsometry

end JointState
end WeakExchange
