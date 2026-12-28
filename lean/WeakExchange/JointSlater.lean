-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointSpectrum
public import WeakExchange.JointStateFermion
import Mathlib

/-! # Explicit Slater determinants and independent occupations for the sea -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def seaInput {γ : Matrix ι ι ℂ} (h : γ.PosSemidef) (h' : (1-γ).PosSemidef) : SeaInput ι :=
  ⟨fun i j => γ i j,h,h'⟩

def seaWeight (a : SeaInput ι) (S : Finset ι) : ℝ :=
  (∏ m ∈ S, ((seaSpectrum a).2 m).val) * (∏ m ∈ Sᶜ, (1 - ((seaSpectrum a).2 m).val))

/-- The exterior product of the selected columns of the same orthonormal frame. -/
def seaDet (a : SeaInput ι) (S : Finset ι) : Fock ι :=
  secondQuant (frame (seaSpectrum a)) (fockKet S)

theorem seaDet_slater (a : SeaInput ι) :
    ∃ U : Matrix ι ι ℂ, Uᴴ * U = 1 ∧
      ∀ S, seaDet a S = creUpTo U (Fintype.card ι) le_rfl S (fockVac ι) :=
  ⟨frame (seaSpectrum a),(seaSpectrum_spec a).1,fun S => secondQuant_fockKet _ S⟩

lemma oneRDM_ket (S : Finset ι) (i j : ι) :
    ⟪annihilate j (fockKet S), annihilate i (fockKet S)⟫_ℂ =
      if j = i ∧ i ∈ S then 1 else 0 := by
  rw [annihilate_fockKet,annihilate_fockKet]
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · rw [ite_eq_left hj,ite_eq_left hi,inner_smul_left,inner_smul_right,
        Complex.conj_ofReal,inner_fockKet]
      by_cases he : j = i
      · subst j
        simp only [hi, and_self, ↓reduceIte, mul_one]
        exact_mod_cast jwSign_mul_self i (S.erase i)
      · have hn : S.erase i ≠ S.erase j := fun h =>
          Finset.notMem_erase j S (h ▸ Finset.mem_erase.mpr ⟨he,hj⟩)
        simp [he,hn]
    · have hn : j ≠ i := fun e => hj (e.symm ▸ hi)
      simp [hj,hn]
  · simp [hi]

lemma oneRDM_slater {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (S : Finset ι) (i j : ι) :
    ⟪annihilate j (secondQuant U (fockKet S)), annihilate i (secondQuant U (fockKet S))⟫_ℂ =
      ∑ m ∈ S, U i m * conj (U j m) := by
  rw [oneRDM_secondQuant hU]
  simp_rw [oneRDM_ket,ite_and, mul_ite, mul_zero, ite_mul, zero_mul, mul_one]
  simp

private lemma sum_powerset_prod_compl {α : Type*} [DecidableEq α]
    (T : Finset α) (a b : α → ℝ) :
    (∑ S ∈ T.powerset, (∏ m ∈ S, a m) * (∏ m ∈ T \ S, b m)) =
      ∏ m ∈ T, (a m + b m) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.prod_insert hx, ← ih, add_mul, Finset.mul_sum, Finset.mul_sum]
      conv_rhs => rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun S hS => ?_
        have hST : S ⊆ T := Finset.mem_powerset.mp hS
        have hxS : x ∉ S := fun h => hx (hST h)
        have hsdiff : insert x T \ S = insert x (T \ S) := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_insert]
          aesop
        have hxTS : x ∉ T \ S := fun h => hx (Finset.mem_sdiff.mp h).1
        rw [hsdiff, Finset.prod_insert hxTS]
        ring
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun S hS => ?_
          have hST : S ⊆ T := Finset.mem_powerset.mp hS
          have hxS : x ∉ S := fun h => hx (hST h)
          have hsdiff : insert x T \ insert x S = T \ S := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert]
            aesop
          rw [Finset.prod_insert hxS, hsdiff]
          ring
        · intro S₁ h₁ S₂ h₂ heq
          have hx₁ : x ∉ S₁ := fun h => hx (Finset.mem_powerset.mp h₁ h)
          have hx₂ : x ∉ S₂ := fun h => hx (Finset.mem_powerset.mp h₂ h)
          have h : (insert x S₁).erase x = (insert x S₂).erase x :=
            congrArg (fun U => U.erase x) heq
          rwa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] at h
    · rw [Finset.disjoint_left]
      intro U hU₁ hU₂
      have hxU₁ : x ∉ U := fun h => hx (Finset.mem_powerset.mp hU₁ h)
      rcases Finset.mem_image.mp hU₂ with ⟨S, _, rfl⟩
      exact hxU₁ (Finset.mem_insert_self x S)

private lemma sum_powerset_mem_prod_compl {α : Type*} [DecidableEq α]
    (T : Finset α) {m₀ : α} (hm₀ : m₀ ∈ T) (a b : α → ℝ) :
    (∑ S ∈ T.powerset, if m₀ ∈ S then (∏ m ∈ S, a m) * (∏ m ∈ T \ S, b m) else 0) =
      a m₀ * ∏ m ∈ T.erase m₀, (a m + b m) := by
  have hT : T = insert m₀ (T.erase m₀) := (Finset.insert_erase hm₀).symm
  let T' := T.erase m₀
  have hm₀' : m₀ ∉ T' := Finset.notMem_erase m₀ T
  conv_lhs => rw [hT]
  change (∑ S ∈ (insert m₀ T').powerset,
      if m₀ ∈ S then (∏ m ∈ S, a m) * (∏ m ∈ insert m₀ T' \ S, b m) else 0) =
    a m₀ * ∏ m ∈ T', (a m + b m)
  rw [Finset.powerset_insert, Finset.sum_union]
  · have hleft : (∑ S ∈ T'.powerset,
        if m₀ ∈ S then (∏ m ∈ S, a m) * (∏ m ∈ insert m₀ T' \ S, b m) else 0) = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have hnot : m₀ ∉ S := fun h => hm₀' (Finset.mem_powerset.mp hS h)
      exact ite_eq_right hnot
    rw [hleft, zero_add, Finset.sum_image]
    · rw [← sum_powerset_prod_compl T' a b, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hST : S ⊆ T' := Finset.mem_powerset.mp hS
      have hm₀S : m₀ ∉ S := fun h => hm₀' (hST h)
      have hsdiff : insert m₀ T' \ insert m₀ S = T' \ S := by
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        by_cases hzm : z = m₀
        · subst hzm; simp [hm₀']
        · simp [hzm]
      rw [ite_eq_left (Finset.mem_insert_self m₀ S), Finset.prod_insert hm₀S, hsdiff, mul_assoc]
    · intro S₁ h₁ S₂ h₂ heq
      have hx₁ : m₀ ∉ S₁ := fun h => hm₀' (Finset.mem_powerset.mp h₁ h)
      have hx₂ : m₀ ∉ S₂ := fun h => hm₀' (Finset.mem_powerset.mp h₂ h)
      have h : (insert m₀ S₁).erase m₀ = (insert m₀ S₂).erase m₀ :=
        congrArg (fun U => U.erase m₀) heq
      rwa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] at h
  · rw [Finset.disjoint_left]
    intro U hU₁ hU₂
    have hxU₁ : m₀ ∉ U := fun h => hm₀' (Finset.mem_powerset.mp hU₁ h)
    rcases Finset.mem_image.mp hU₂ with ⟨S, _, rfl⟩
    exact hxU₁ (Finset.mem_insert_self m₀ S)

/-- Slater states with fixed particle numbers and Bernoulli weights
realize the prescribed one-particle matrix. -/
theorem sea_spec (a : SeaInput ι) :
    (∀ S, 0 ≤ seaWeight a S) ∧
    (∑ S, seaWeight a S) = 1 ∧
    (∀ S T : Finset ι, T.card ≠ S.card → seaDet a S T = 0) ∧
    (∀ S, ‖seaDet a S‖ = 1) ∧
    (∀ S i, ⟪seaDet a S, annihilate i (seaDet a S)⟫_ℂ = 0) ∧
    ∀ i j, (∑ S, (seaWeight a S : ℂ) *
      ⟪annihilate j (seaDet a S), annihilate i (seaDet a S)⟫_ℂ) = a.val i j := by
  let U := frame (seaSpectrum a)
  let lam : ι → ℝ := fun i => ((seaSpectrum a).2 i).val
  have hlam_nn : ∀ m, 0 ≤ lam m := fun m => ((seaSpectrum a).2 m).property.1
  have hlam_le : ∀ m, lam m ≤ 1 := fun m => ((seaSpectrum a).2 m).property.2
  let w : Finset ι → ℝ := fun S => (∏ m ∈ S, lam m) * (∏ m ∈ Sᶜ, (1 - lam m))
  have hw_nn : ∀ S : Finset ι, 0 ≤ w S := fun S =>
    mul_nonneg (Finset.prod_nonneg fun m _ => hlam_nn m)
      (Finset.prod_nonneg fun m _ => sub_nonneg.mpr (hlam_le m))
  have hw_sum : (∑ S : Finset ι, w S) = 1 := by
    have hpow : (Finset.univ : Finset (Finset ι)) = (Finset.univ : Finset ι).powerset := by
      ext S; simp
    have hcompl : ∀ S : Finset ι, Sᶜ = Finset.univ \ S := fun S => by ext m; simp
    calc (∑ S : Finset ι, w S)
        = ∑ S ∈ (Finset.univ : Finset ι).powerset,
            (∏ m ∈ S, lam m) * (∏ m ∈ Finset.univ \ S, (1 - lam m)) := by
          rw [← hpow]
          exact Finset.sum_congr rfl fun S _ => by simp [w, hcompl S]
      _ = ∏ m ∈ (Finset.univ : Finset ι), (lam m + (1 - lam m)) :=
          sum_powerset_prod_compl Finset.univ lam (fun m => 1 - lam m)
      _ = 1 := Finset.prod_eq_one fun m _ => by ring
  have hw_marg : ∀ m₀ : ι, (∑ S : Finset ι, if m₀ ∈ S then w S else 0) = lam m₀ := by
    intro m₀
    have hpow : (Finset.univ : Finset (Finset ι)) = (Finset.univ : Finset ι).powerset := by
      ext S; simp
    have hcompl : ∀ S : Finset ι, Sᶜ = Finset.univ \ S := fun S => by ext m; simp
    calc (∑ S : Finset ι, if m₀ ∈ S then w S else 0)
        = ∑ S ∈ (Finset.univ : Finset ι).powerset,
            if m₀ ∈ S then (∏ m ∈ S, lam m) * (∏ m ∈ Finset.univ \ S, (1 - lam m)) else 0 := by
          rw [← hpow]
          exact Finset.sum_congr rfl fun S _ => by simp [w, hcompl S]
      _ = lam m₀ * ∏ m ∈ (Finset.univ : Finset ι).erase m₀, (lam m + (1 - lam m)) :=
          sum_powerset_mem_prod_compl Finset.univ (Finset.mem_univ m₀) lam (fun m => 1 - lam m)
      _ = lam m₀ := by
          rw [Finset.prod_eq_one fun m _ => by ring, mul_one]
  let F := seaDet a
  have hU : Uᴴ * U = 1 := (seaSpectrum_spec a).1
  have hF (S : Finset ι) : ∀ T : Finset ι, T.card ≠ S.card → F S T = 0 :=
    secondQuant_fockKet_sector U S
  refine ⟨hw_nn,hw_sum,hF,?_,?_,?_⟩
  · intro S
    change ‖secondQuant U (fockKet S)‖ = 1
    rw [secondQuant_norm hU]
    simp [fockKet]
  · intro S i
    change ⟪F S, annihilate i (F S)⟫_ℂ = 0
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun T _ => ?_
    simp only [RCLike.inner_apply, annihilate_apply]
    by_cases hi : i ∈ T
    · simp [hi]
    · by_cases hcard : T.card = S.card
      · have hne : (insert i T).card ≠ S.card := by
          rw [Finset.card_insert_of_notMem hi]; omega
        simp [hi, hF S (insert i T) hne]
      · simp [hF S T hcard]
  · intro i j
    change (∑ S, (w S : ℂ) * ⟪annihilate j (F S), annihilate i (F S)⟫_ℂ) = _
    have hr (S) : ⟪annihilate j (F S), annihilate i (F S)⟫_ℂ = ∑ m ∈ S, U i m * conj (U j m) := oneRDM_slater hU S i j
    simp_rw [hr]
    have hrew : ∀ S : Finset ι,
        (w S : ℂ) * (∑ m ∈ S, U i m * conj (U j m)) =
          ∑ m : ι, (if m ∈ S then (w S : ℂ) else 0) * (U i m * conj (U j m)) := by
      intro S
      rw [Finset.mul_sum]
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext m; simp
    simp_rw [hrew]
    rw [Finset.sum_comm]
    have hsum_m : (∑ m : ι, ∑ S : Finset ι,
          (if m ∈ S then (w S : ℂ) else 0) * (U i m * conj (U j m))) =
        ∑ m : ι, U i m * (lam m : ℂ) * conj (U j m) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_mul]
      have hmC : (∑ S : Finset ι, if m ∈ S then (w S : ℂ) else 0) = (lam m : ℂ) := by
        rw [← hw_marg m, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hms : m ∈ S <;> simp [hms]
      rw [hmC]
      ring
    rw [hsum_m]
    exact (seaSpectrum_spec a).2 i j

end WeakExchange.JointState
