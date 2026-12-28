-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Defs
public import HubbardFerro.Defs
public import HubbardCoexistence.Phys.PhaseCells
public import HubbardCoexistence.Phys.PhaseSplit
public import HubbardCoexistence.Phys.CubeTrial
public import HubbardDoping.Body.Windows
public import HubbardDoping.Main.Trial
import HubbardCoexistence.Phys.PhaseMeasure.Abstract
import HubbardCoexistence.Phys.PhaseMeasure.Hopping
import HubbardCoexistence.Phys.PhaseMeasure.Cells
import HubbardCoexistence.Phys.PhaseMeasure.Window

/-!
# Cell-Exchange Deficit Measurement (Hook E1)

Finite-volume commuting block singlet measurement on arbitrary projected `h`-hole density
operators `ρ`, preserving hole positions, nearly preserving spin correlations and kinetic
energy, localizing holes to low-exchange cells `Ω_s`, and giving the exchange deficit lower bound.
-/

@[expose] public section

noncomputable section

namespace HubbardSurface.CellMeas

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface HubbardDoping HubbardDoping.Body
open scoped BigOperators InnerProductSpace Matrix ComplexOrder
private lemma dim_toReal_eq (d : Dim) : d.toReal = (d.toNat : ℝ) := by
  cases d <;> norm_num [Dim.toReal, Dim.toNat]

private lemma torusF_eq_eTJ (d : Dim) (L : ℕ) [NeZero L] (heven : Even L) (U : ℝ) (h : ℕ)
    (hh : h ≤ torusSites d L) :
    torusF d L U h = HubbardCoexistence.Phys.eTJ (torusGraph d.toNat L) (exchangeJ U) h := by
  have hcard : Fintype.card (Site d.toNat L) = torusSites d L := by
    unfold Site torusSites
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  unfold torusF
  rw [← hcard]
  exact HubbardCoexistence.Phys.tJEnergy_eq (torusGraph d.toNat L)
    (HubbardCoexistence.Phys.torus_bipartite d.toNat L heven) (exchangeJ U) h (by omega)

private lemma tJOp_eq_K_sub (d : Dim) (L : ℕ) [NeZero L] (J : ℝ) (h : ℕ) :
    tJOp (torusGraph d.toNat L) J =
      torusKOp d L h - ((2 * d.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _) -
        (J : ℂ) • exchangeOp (torusGraph d.toNat L) := by
  unfold torusKOp tJOp exchangeOp
  rw [add_sub_cancel_right]
  have hcoef : ((J / 2 : ℝ) : ℂ) = (J : ℂ) * ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [smul_smul, hcoef]

private lemma stateExpect_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B ρ : Module.End ℂ (Fock ι)) :
    stateExpect (A - B) ρ = stateExpect A ρ - stateExpect B ρ := by
  unfold stateExpect
  rw [sub_mul, map_sub, Complex.sub_re]

private lemma stateExpect_real_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (A ρ : Module.End ℂ (Fock ι)) :
    stateExpect ((r : ℂ) • A) ρ = r * stateExpect A ρ := by
  unfold stateExpect
  rw [smul_mul_assoc, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]

private lemma stateExpect_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Module.End ℂ (Fock ι)} (htr : LinearMap.trace ℂ (Fock ι) ρ = 1) :
    stateExpect (1 : Module.End ℂ (Fock ι)) ρ = 1 := by
  unfold stateExpect
  rw [one_mul, htr, Complex.one_re]

lemma stateExpect_tJOp_eq (d : Dim) (L : ℕ) [NeZero L] (J : ℝ) (h : ℕ)
    {ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))}
    (htr : LinearMap.trace ℂ (Fock (Site d.toNat L × Fin 2)) ρ = 1) :
    stateExpect (tJOp (torusGraph d.toNat L) J) ρ =
      stateExpect (torusKOp d L h) ρ - 2 * d.toReal * (h : ℝ) -
        J * stateExpect (exchangeOp (torusGraph d.toNat L)) ρ := by
  rw [tJOp_eq_K_sub d L J h, stateExpect_sub, stateExpect_sub,
      stateExpect_real_smul, stateExpect_real_smul, stateExpect_one htr, mul_one]

private lemma hopping_zero_on_undoped_torus (d L : ℕ) [NeZero L]
    {ψ : Fock (Site d L × Fin 2)}
    (hψ : ψ ∈ projectedSpace (Site d L) ⊓
      electronSector (Site d L × Fin 2) (Fintype.card (Site d L))) :
    (projectionOp (Site d L) * hoppingOp (torusGraph d L) * projectionOp (Site d L)) ψ = 0 := by
  have hproj : ψ ∈ projectedSpace (Site d L) := (Submodule.mem_inf.mp hψ).1
  have hsec : ψ ∈ electronSector (Site d L × Fin 2) (Fintype.card (Site d L)) :=
    (Submodule.mem_inf.mp hψ).2
  ext T
  rw [Module.End.mul_apply, Module.End.mul_apply,
      HubbardCoexistence.Phys.projectionOp_eq_self hproj]
  change (if NoDouble T then (hoppingOp (torusGraph d L) ψ) T else 0) = 0
  split_ifs with hT
  · let eT : Fock (Site d L × Fin 2) := WithLp.toLp 2 fun S => if S = T then (1 : ℂ) else 0
    have heT : ∀ χ : Fock (Site d L × Fin 2), ⟪eT, χ⟫_ℂ = χ T := by
      intro χ
      rw [PiLp.inner_apply, Finset.sum_eq_single T]
      · simp [eT, RCLike.inner_apply]
      · intro S _ hST
        simp [eT, hST]
      · intro h
        exact absurd (Finset.mem_univ T) h
    rw [← heT]
    unfold hoppingOp
    rw [LinearMap.neg_apply, inner_neg_right, neg_eq_zero, heT,
        HubbardCoexistence.Phys.end_sum_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [HubbardCoexistence.Phys.end_sum_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs with hadj
    · rw [HubbardCoexistence.Phys.end_sum_apply]
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [Module.End.mul_apply, HubbardCoexistence.Phys.create_apply,
          HubbardCoexistence.Phys.annihilate_apply]
      split_ifs with hxT hyT
      · simp
      · set S := insert (y, σ) (T.erase (x, σ))
        have hzero : ψ S = 0 := by
          by_contra hne
          have hS_noD : NoDouble S := by
            by_contra hbad
            exact hne (hproj S hbad)
          have hS_card : S.card = Fintype.card (Site d L) := by
            by_contra hbad
            exact hne (hsec S hbad)
          have hinj : Set.InjOn Prod.fst (S : Set (Site d L × Fin 2)) := by
            rintro ⟨z₁, τ₁⟩ h₁ ⟨z₂, τ₂⟩ h₂ hzeq
            dsimp only at hzeq
            subst hzeq
            congr 1
            by_contra hτ
            exact HubbardCoexistence.Phys.not_noDouble_of_mem hτ
              (Finset.mem_coe.mp h₁) (Finset.mem_coe.mp h₂) hS_noD
          have hsub : S.image Prod.fst ⊆ Finset.univ.erase x := by
            intro z hz
            rw [Finset.mem_image] at hz
            rcases hz with ⟨⟨z', τ⟩, hmem, rfl⟩
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            intro hzx
            dsimp only at hzx
            rw [hzx] at hmem
            rcases Finset.mem_insert.mp hmem with heq | hmem'
            · exact hadj.1 (Prod.mk.inj heq).1
            · have hne_pair : (x, τ) ≠ (x, σ) := (Finset.mem_erase.mp hmem').1
              have hmemT : (x, τ) ∈ T := (Finset.mem_erase.mp hmem').2
              have hτσ : τ ≠ σ := fun h => hne_pair (by rw [h])
              exact HubbardCoexistence.Phys.not_noDouble_of_mem hτσ hmemT hxT hT
          have hcard_img : (S.image Prod.fst).card = S.card :=
            Finset.card_image_of_injOn hinj
          have hcard_le : S.card ≤ (Finset.univ.erase x).card := by
            rw [← hcard_img]
            exact Finset.card_le_card hsub
          have hcard_erase : (Finset.univ.erase x).card = Fintype.card (Site d L) - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
          have hVpos : 0 < Fintype.card (Site d L) := Fintype.card_pos_iff.mpr ⟨x⟩
          omega
        rw [hzero, mul_zero, mul_zero]
      · rfl
    · simp
  · rfl

lemma torusF_zero_eq_neg_mul_undopedMax (d : Dim) (L : ℕ) [NeZero L]
    (U : ℝ) (hU : 0 < U) :
    torusF d L U 0 = -(exchangeJ U * undopedMax (torusGraph d.toNat L)) := by
  have hJ_pos : 0 < exchangeJ U := div_pos (by norm_num) hU
  have hcard : Fintype.card (Site d.toNat L) = torusSites d L := by
    unfold Site torusSites
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  set K := projectedSpace (Site d.toNat L) ⊓
    electronSector (Site d.toNat L × Fin 2) (Fintype.card (Site d.toNat L))
  have hK_eq : projectedSpace (Site d.toNat L) ⊓
      electronSector (Site d.toNat L × Fin 2) (torusSites d L - 0) = K := by
    simp only [K, Nat.sub_zero, hcard]
  have htJ_on_K : ∀ ψ ∈ K,
      tJOp (torusGraph d.toNat L) (exchangeJ U) ψ =
        ((exchangeJ U : ℝ) : ℂ) • ((-exchangeOp (torusGraph d.toNat L)) ψ) := by
    intro ψ hψ
    have hhop := hopping_zero_on_undoped_torus d.toNat L hψ
    have hsub : tJOp (torusGraph d.toNat L) (exchangeJ U) =
        projectionOp (Site d.toNat L) * hoppingOp (torusGraph d.toNat L) *
          projectionOp (Site d.toNat L) -
        ((exchangeJ U : ℝ) : ℂ) • exchangeOp (torusGraph d.toNat L) := by
      unfold tJOp exchangeOp
      have hcoef : ((exchangeJ U / 2 : ℝ) : ℂ) =
          ((exchangeJ U : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [smul_smul, hcoef]
    rw [hsub, LinearMap.sub_apply, hhop, zero_sub, LinearMap.smul_apply,
        LinearMap.neg_apply, smul_neg]
  set E₁ : Set ℝ := {r : ℝ | ∃ ψ : Fock (Site d.toNat L × Fin 2),
    ψ ∈ K ∧ ‖ψ‖ = 1 ∧ r = (⟪ψ, (-exchangeOp (torusGraph d.toNat L)) ψ⟫_ℂ).re}
  set E₂ : Set ℝ := {r : ℝ | ∃ ψ : Fock (Site d.toNat L × Fin 2),
    ψ ∈ K ∧ ‖ψ‖ = 1 ∧ r = (⟪ψ, tJOp (torusGraph d.toNat L) (exchangeJ U) ψ⟫_ℂ).re}
  have hE_rel : ∀ r : ℝ, r ∈ E₂ ↔ ∃ r₁ ∈ E₁, r = exchangeJ U * r₁ := by
    intro r
    constructor
    · rintro ⟨ψ, hψK, hψ1, rfl⟩
      refine ⟨(⟪ψ, (-exchangeOp (torusGraph d.toNat L)) ψ⟫_ℂ).re, ⟨ψ, hψK, hψ1, rfl⟩, ?_⟩
      rw [htJ_on_K ψ hψK, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
    · rintro ⟨r₁, ⟨ψ, hψK, hψ1, rfl⟩, rfl⟩
      refine ⟨ψ, hψK, hψ1, ?_⟩
      rw [htJ_on_K ψ hψK, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
  let eB : Finset (Site d.toNat L × Fin 2) → Fock (Site d.toNat L × Fin 2) := fun S =>
    WithLp.toLp 2 fun T => if T = S then (1 : ℂ) else 0
  have heB : ∀ (S : Finset (Site d.toNat L × Fin 2)) (χ : Fock (Site d.toNat L × Fin 2)),
      ⟪eB S, χ⟫_ℂ = χ S := by
    intro S χ
    rw [PiLp.inner_apply, Finset.sum_eq_single S]
    · simp [eB, RCLike.inner_apply]
    · intro T _ hTS
      simp [eB, hTS]
    · intro h
      exact absurd (Finset.mem_univ S) h
  set S₀ : Finset (Site d.toNat L × Fin 2) := Finset.univ.image fun z => (z, (0 : Fin 2))
  have hψ₀_mem : eB S₀ ∈ K := by
    rw [Submodule.mem_inf]
    constructor
    · intro T hT
      have hTS : T ≠ S₀ := by
        intro heq; subst heq; apply hT; intro x ⟨_, h1⟩
        simp only [S₀, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at h1
        rcases h1 with ⟨_, _, h01⟩
        exact absurd h01 (by decide)
      simp [eB, hTS]
    · intro T hT
      have hS0card : S₀.card = Fintype.card (Site d.toNat L) := by
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_univ]
      have hTS : T ≠ S₀ := fun heq => hT (heq ▸ hS0card)
      simp [eB, hTS]
  have hψ₀_norm : ‖eB S₀‖ = 1 := by
    have hsq : ‖eB S₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single S₀]
      · simp [eB]
      · intro T _ hTS
        simp [eB, hTS]
      · intro h
        exact absurd (Finset.mem_univ S₀) h
    nlinarith [norm_nonneg (eB S₀)]
  have hE₁_ne : E₁.Nonempty := ⟨_, eB S₀, hψ₀_mem, hψ₀_norm, rfl⟩
  have hE₂_ne : E₂.Nonempty := by
    obtain ⟨r₁, hr₁⟩ := hE₁_ne
    exact ⟨exchangeJ U * r₁, (hE_rel _).mpr ⟨r₁, hr₁, rfl⟩⟩
  have hE₁_bdd : BddBelow E₁ := by
    refine ⟨-(∑ S : Finset (Site d.toNat L × Fin 2), ‖(-exchangeOp (torusGraph d.toNat L)) (eB S)‖), ?_⟩
    rintro r ⟨ψ, _, hψ1, rfl⟩
    have hdecomp : ψ = ∑ S : Finset (Site d.toNat L × Fin 2), (ψ S) • eB S := by
      ext T
      rw [← heB T (∑ S, (ψ S) • eB S), inner_sum, Finset.sum_eq_single T]
      · rw [inner_smul_right, heB T (eB T)]
        simp [eB]
      · intro S _ hST
        rw [inner_smul_right, heB T (eB S)]
        simp [eB, Ne.symm hST]
      · intro h
        exact absurd (Finset.mem_univ T) h
    have hcoord : ∀ S, ‖ψ S‖ ≤ 1 := by
      intro S
      have hsq : ‖ψ S‖ ^ 2 ≤ 1 := by
        rw [← one_pow 2, ← hψ1, EuclideanSpace.norm_sq_eq]
        exact Finset.single_le_sum (fun T _ => sq_nonneg ‖ψ T‖) (Finset.mem_univ S)
      nlinarith [norm_nonneg (ψ S)]
    have hnorm : ‖(-exchangeOp (torusGraph d.toNat L)) ψ‖ ≤
        ∑ S, ‖(-exchangeOp (torusGraph d.toNat L)) (eB S)‖ := by
      conv_lhs => rw [hdecomp]
      rw [map_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
      rw [map_smul, norm_smul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hcoord S) (norm_nonneg _)
    have h1 : |(⟪ψ, (-exchangeOp (torusGraph d.toNat L)) ψ⟫_ℂ).re| ≤
        ∑ S, ‖(-exchangeOp (torusGraph d.toNat L)) (eB S)‖ := by
      calc |(⟪ψ, (-exchangeOp (torusGraph d.toNat L)) ψ⟫_ℂ).re|
          ≤ ‖⟪ψ, (-exchangeOp (torusGraph d.toNat L)) ψ⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖ψ‖ * ‖(-exchangeOp (torusGraph d.toNat L)) ψ‖ := norm_inner_le_norm _ _
        _ = ‖(-exchangeOp (torusGraph d.toNat L)) ψ‖ := by rw [hψ1, one_mul]
        _ ≤ ∑ S, ‖(-exchangeOp (torusGraph d.toNat L)) (eB S)‖ := hnorm
    exact neg_le_of_abs_le h1
  have hE₂_bdd : BddBelow E₂ := by
    obtain ⟨B, hB⟩ := hE₁_bdd
    refine ⟨exchangeJ U * B, ?_⟩
    intro r hr
    obtain ⟨r₁, hr₁, rfl⟩ := (hE_rel r).mp hr
    exact mul_le_mul_of_nonneg_left (hB hr₁) hJ_pos.le
  have hsInf_eq : sInf E₂ = exchangeJ U * sInf E₁ := by
    apply le_antisymm
    · have h1 : sInf E₂ / exchangeJ U ≤ sInf E₁ := by
        refine le_csInf hE₁_ne fun r₁ hr₁ => ?_
        rw [div_le_iff₀ hJ_pos]
        have := csInf_le hE₂_bdd ((hE_rel (exchangeJ U * r₁)).mpr ⟨r₁, hr₁, rfl⟩)
        linarith
      have h2 := (div_le_iff₀ hJ_pos).mp h1
      linarith
    · refine le_csInf hE₂_ne fun r hr => ?_
      obtain ⟨r₁, hr₁, rfl⟩ := (hE_rel r).mp hr
      exact mul_le_mul_of_nonneg_left (csInf_le hE₁_bdd hr₁) hJ_pos.le
  unfold torusF tJEnergy undopedMax
  rw [hK_eq]
  change sInf E₂ = -(exchangeJ U * -sInf E₁)
  rw [hsInf_eq]
  ring

private lemma exMax_le_undopedMax_torus (d : Dim) (L : ℕ) [NeZero L] (hL : IsEvenTorusSize L) :
    HubbardCoexistence.Phys.exMax (torusGraph d.toNat L) ≤ undopedMax (torusGraph d.toNat L) := by
  exact le_of_eq (HubbardCoexistence.Phys.undopedMax_eq (torusGraph d.toNat L)
    (HubbardCoexistence.Phys.torus_bipartite d.toNat L hL.2)).symm

/-- Undoped `t-J` ground energy upper bound `F_0 + a N J ≤ C N J / L` via `torus_exMax`. -/
lemma torusF_zero_upper (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (U : ℝ), IsEvenTorusSize L → 0 < U →
      torusF d L U 0 + exchangeDensity d.toNat * ((torusSites d L : ℝ) * exchangeJ U) ≤
        C * ((torusSites d L : ℝ) * exchangeJ U) / (L : ℝ) := by
  have hd1 : 1 ≤ d.toNat := by cases d <;> decide
  obtain ⟨C, hCpos, hC⟩ := HubbardCoexistence.Phys.torus_exMax d.toNat hd1
  refine ⟨C, hCpos, fun L _ U hL hU => ?_⟩
  have hL3 : 3 ≤ L := by have := hL.1; omega
  have hJ_pos : 0 < exchangeJ U := div_pos (by norm_num) hU
  have hF0 := torusF_zero_eq_neg_mul_undopedMax d L U hU
  have hex := exMax_le_undopedMax_torus d L hL
  have hbd := hC L hL3
  have hdiff : exchangeDensity d.toNat * (L : ℝ) ^ d.toNat -
      HubbardCoexistence.Phys.exMax (torusGraph d.toNat L) ≤
      C * (L : ℝ) ^ d.toNat / (L : ℝ) := by
    have := (abs_le.mp hbd).1
    linarith
  have hN : (torusSites d L : ℝ) = (L : ℝ) ^ d.toNat := by
    unfold torusSites; push_cast; rfl
  rw [hF0, hN]
  have hmul : exchangeJ U * (exchangeDensity d.toNat * (L : ℝ) ^ d.toNat -
      undopedMax (torusGraph d.toNat L)) ≤
      exchangeJ U * (C * (L : ℝ) ^ d.toNat / (L : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ hJ_pos.le
    linarith
  have hlhs : -(exchangeJ U * undopedMax (torusGraph d.toNat L)) +
      exchangeDensity d.toNat * ((L : ℝ) ^ d.toNat * exchangeJ U) =
      exchangeJ U * (exchangeDensity d.toNat * (L : ℝ) ^ d.toNat -
        undopedMax (torusGraph d.toNat L)) := by ring
  have hrhs : C * ((L : ℝ) ^ d.toNat * exchangeJ U) / (L : ℝ) =
      exchangeJ U * (C * (L : ℝ) ^ d.toNat / (L : ℝ)) := by ring
  linarith

private lemma stateExpect_zero_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Module.End ℂ (Fock ι)) :
    stateExpect A 0 = 0 := by
  unfold stateExpect
  simp

private lemma stateExpect_add_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A ρ₁ ρ₂ : Module.End ℂ (Fock ι)) :
    stateExpect A (ρ₁ + ρ₂) = stateExpect A ρ₁ + stateExpect A ρ₂ := by
  unfold stateExpect
  rw [mul_add, map_add, Complex.add_re]

private lemma stateExpect_real_smul_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A ρ : Module.End ℂ (Fock ι)) (r : ℝ) :
    stateExpect A ((r : ℂ) • ρ) = r * stateExpect A ρ := by
  unfold stateExpect
  rw [mul_smul_comm, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]

lemma stateExpect_sum_real_smul {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (A : Module.End ℂ (Fock ι)) (s : Finset α) (p : α → ℝ) (ρ : α → Module.End ℂ (Fock ι)) :
    stateExpect A (∑ a ∈ s, (p a : ℂ) • ρ a) = ∑ a ∈ s, p a * stateExpect A (ρ a) := by
  induction s using Finset.induction_on with
  | empty => simp [stateExpect_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, stateExpect_add_right,
        stateExpect_real_smul_right, ih]

private lemma basisProb_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    basisProb (0 : Module.End ℂ (Fock ι)) S = 0 := by
  unfold basisProb
  simp

private lemma basisProb_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ₁ ρ₂ : Module.End ℂ (Fock ι)) (S : Finset ι) :
    basisProb (ρ₁ + ρ₂) S = basisProb ρ₁ S + basisProb ρ₂ S := by
  unfold basisProb
  rw [LinearMap.add_apply, inner_add_right, Complex.add_re]

private lemma basisProb_real_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (ρ : Module.End ℂ (Fock ι)) (S : Finset ι) :
    basisProb ((r : ℂ) • ρ) S = r * basisProb ρ S := by
  unfold basisProb
  rw [LinearMap.smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]

private lemma basisProb_sum_real_smul {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (s : Finset α) (p : α → ℝ) (ρ : α → Module.End ℂ (Fock ι)) (S : Finset ι) :
    basisProb (∑ a ∈ s, (p a : ℂ) • ρ a) S = ∑ a ∈ s, p a * basisProb (ρ a) S := by
  induction s using Finset.induction_on with
  | empty => simp [basisProb_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, basisProb_add, basisProb_real_smul, ih]

lemma holeSetProb_sum_real_smul {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (s : Finset α) (p : α → ℝ) (ρ : α → Module.End ℂ (Fock (V × Fin 2))) (X : Finset V) :
    holeSetProb (∑ a ∈ s, (p a : ℂ) • ρ a) X = ∑ a ∈ s, p a * holeSetProb (ρ a) X := by
  unfold holeSetProb
  simp_rw [basisProb_sum_real_smul]
  have hite : ∀ S : Finset (V × Fin 2),
      (if (Finset.univ.filter fun y : V => (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S) = X
        then ∑ a ∈ s, p a * basisProb (ρ a) S else 0) =
      ∑ a ∈ s, p a * (if (Finset.univ.filter fun y : V => (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S) = X
        then basisProb (ρ a) S else 0) := by
    intro S
    split_ifs
    · rfl
    · simp
  simp_rw [hite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum]

private lemma sum_mul_sqrt_le {α : Type*} (s : Finset α) (p f : α → ℝ)
    (hp : ∀ a ∈ s, 0 ≤ p a) (hp1 : ∑ a ∈ s, p a = 1) (hf : ∀ a ∈ s, 0 ≤ f a) :
    ∑ a ∈ s, p a * Real.sqrt (f a) ≤ Real.sqrt (∑ a ∈ s, p a * f a) := by
  have hnn : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, p a * p b * (Real.sqrt (f a) - Real.sqrt (f b)) ^ 2 :=
    Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb =>
      mul_nonneg (mul_nonneg (hp a ha) (hp b hb)) (sq_nonneg _)
  have hexp : ∑ a ∈ s, ∑ b ∈ s, p a * p b * (Real.sqrt (f a) - Real.sqrt (f b)) ^ 2 =
      2 * (∑ a ∈ s, p a) * (∑ a ∈ s, p a * f a) -
        2 * (∑ a ∈ s, p a * Real.sqrt (f a)) ^ 2 := by
    have hterm : ∀ a ∈ s, ∀ b ∈ s,
        p a * p b * (Real.sqrt (f a) - Real.sqrt (f b)) ^ 2 =
          (p a * f a) * p b + p a * (p b * f b) -
            2 * ((p a * Real.sqrt (f a)) * (p b * Real.sqrt (f b))) := by
      intro a ha b hb
      have hsqa : Real.sqrt (f a) ^ 2 = f a := Real.sq_sqrt (hf a ha)
      have hsqb : Real.sqrt (f b) ^ 2 = f b := Real.sq_sqrt (hf b hb)
      calc p a * p b * (Real.sqrt (f a) - Real.sqrt (f b)) ^ 2
          = p a * p b * Real.sqrt (f a) ^ 2 + p a * p b * Real.sqrt (f b) ^ 2 -
              2 * ((p a * Real.sqrt (f a)) * (p b * Real.sqrt (f b))) := by ring
        _ = (p a * f a) * p b + p a * (p b * f b) -
              2 * ((p a * Real.sqrt (f a)) * (p b * Real.sqrt (f b))) := by rw [hsqa, hsqb]; ring
    have hsum1 : ∑ a ∈ s, ∑ b ∈ s, p a * p b * (Real.sqrt (f a) - Real.sqrt (f b)) ^ 2 =
        ∑ a ∈ s, ∑ b ∈ s, ((p a * f a) * p b + p a * (p b * f b) -
          2 * ((p a * Real.sqrt (f a)) * (p b * Real.sqrt (f b)))) :=
      Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hterm a ha b hb
    rw [hsum1]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hp1, mul_one] at hexp
  have hsq : (∑ a ∈ s, p a * Real.sqrt (f a)) ^ 2 ≤ ∑ a ∈ s, p a * f a := by linarith
  exact Real.le_sqrt_of_sq_le hsq

lemma density_spectral_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Submodule ℂ (Fock ι)} {ρ : Module.End ℂ (Fock ι)}
    (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ (Fock ι) ρ = 1)
    (hrange : LinearMap.range ρ ≤ K) :
    ∃ (k : ℕ) (p : Fin k → ℝ) (ψ : Fin k → Fock ι),
      (∀ a, 0 ≤ p a) ∧ (∑ a, p a = 1) ∧
      (∀ a, ‖ψ a‖ = 1 ∧ ψ a ∈ K) ∧
      ρ = ∑ a, (p a : ℂ) • HubbardCoexistence.Phys.pureOp (ψ a) := by
  have hsym : ρ.IsSymmetric := hpos.isSymmetric
  set n := Module.finrank ℂ (Fock ι) with hn
  set b : OrthonormalBasis (Fin n) ℂ (Fock ι) := hsym.eigenvectorBasis hn.symm
  set w : Fin n → ℝ := hsym.eigenvalues hn.symm
  have hb : ∀ i, ρ (b i) = (w i : ℂ) • b i := fun i => hsym.apply_eigenvectorBasis hn.symm i
  have hb1 : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  have hw : ∀ i, 0 ≤ w i := fun i => hpos.nonneg_eigenvalues hn.symm i
  have hpure_apply : ∀ (φ χ : Fock ι),
      HubbardCoexistence.Phys.pureOp φ χ = ⟪φ, χ⟫_ℂ • φ := fun _ _ => rfl
  have hdec : ρ = ∑ i, (w i : ℂ) • HubbardCoexistence.Phys.pureOp (b i) := by
    refine b.toBasis.ext fun j => ?_
    rw [OrthonormalBasis.coe_toBasis, hb, LinearMap.sum_apply, Finset.sum_eq_single j]
    · rw [LinearMap.smul_apply, hpure_apply, inner_self_eq_norm_sq_to_K, hb1]
      simp
    · intro i _ hij
      rw [LinearMap.smul_apply, hpure_apply, b.orthonormal.2 hij, zero_smul, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have htr_pure : ∀ φ : Fock ι,
      LinearMap.trace ℂ (Fock ι) (HubbardCoexistence.Phys.pureOp φ) = ⟪φ, φ⟫_ℂ := by
    intro φ
    have h : HubbardCoexistence.Phys.pureOp φ = (innerₛₗ ℂ φ).smulRight φ := by
      ext1 χ
      simp [HubbardCoexistence.Phys.pureOp]
    rw [h, LinearMap.trace_smulRight]
    simp
  have hsum : ∑ i, w i = 1 := by
    have h1 : LinearMap.trace ℂ (Fock ι) ρ = ∑ i, (w i : ℂ) := by
      conv_lhs => rw [hdec]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, htr_pure, inner_self_eq_norm_sq_to_K, hb1]
      simp
    rw [htr] at h1
    have h2 : ((∑ i, w i : ℝ) : ℂ) = (1 : ℂ) := by
      push_cast
      exact h1.symm
    exact_mod_cast h2
  have hmem : ∀ i, 0 < w i → b i ∈ K := by
    intro i hi
    refine hrange ⟨((w i : ℂ))⁻¹ • b i, ?_⟩
    rw [map_smul, hb, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hi.ne'), one_smul]
  obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < w i := by
    by_contra h
    push_neg at h
    have h0 : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h i) (hw i)
    linarith
  refine ⟨n, w, fun i => if 0 < w i then b i else b i₀, hw, hsum, ?_, ?_⟩
  · intro a
    dsimp only
    split_ifs with ha
    · exact ⟨hb1 a, hmem a ha⟩
    · exact ⟨hb1 i₀, hmem i₀ hi₀⟩
  · rw [hdec]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    split_ifs with ha
    · rfl
    · have hwa : w a = 0 := le_antisymm (not_lt.mp ha) (hw a)
      simp [hwa]

private lemma fock_sub_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ χ : Fock ι) (T : Finset ι) : (ψ - χ) T = ψ T - χ T := by
  let eT : Fock ι := WithLp.toLp 2 fun S => if S = T then (1 : ℂ) else 0
  have heT : ∀ φ : Fock ι, ⟪eT, φ⟫_ℂ = φ T := by
    intro φ
    rw [PiLp.inner_apply, Finset.sum_eq_single T]
    · simp [eT, RCLike.inner_apply]
    · intro S _ hST
      simp [eT, hST]
    · intro h
      exact absurd (Finset.mem_univ T) h
  rw [← heT, inner_sub_right, heT, heT]

private lemma fock_smul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) (ψ : Fock ι) (T : Finset ι) : (c • ψ) T = c * ψ T := by
  let eT : Fock ι := WithLp.toLp 2 fun S => if S = T then (1 : ℂ) else 0
  have heT : ∀ φ : Fock ι, ⟪eT, φ⟫_ℂ = φ T := by
    intro φ
    rw [PiLp.inner_apply, Finset.sum_eq_single T]
    · simp [eT, RCLike.inner_apply]
    · intro S _ hST
      simp [eT, hST]
    · intro h
      exact absurd (Finset.mem_univ T) h
  rw [← heT, inner_smul_right, heT]

lemma stateExpect_pureOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Module.End ℂ (Fock ι)) (φ : Fock ι) :
    stateExpect A (HubbardCoexistence.Phys.pureOp φ) = (⟪φ, A φ⟫_ℂ).re := by
  unfold stateExpect
  have h : A * HubbardCoexistence.Phys.pureOp φ = (innerₛₗ ℂ φ).smulRight (A φ) := by
    ext1 χ
    change A (⟪φ, χ⟫_ℂ • φ) = ⟪φ, χ⟫_ℂ • A φ
    exact map_smul A _ _
  rw [h, LinearMap.trace_smulRight]
  simp

private lemma emptyOp_apply {V : Type*} [Fintype V] [DecidableEq V]
    (x : V) (ψ : Fock (V × Fin 2)) (T : Finset (V × Fin 2)) :
    (emptyOp x ψ) T = if (x, (0 : Fin 2)) ∉ T ∧ (x, (1 : Fin 2)) ∉ T then ψ T else 0 := by
  unfold emptyOp
  rw [Module.End.mul_apply, LinearMap.sub_apply, fock_sub_apply]
  change (((1 : Module.End ℂ (Fock (V × Fin 2))) -
        create (x, (1 : Fin 2)) * annihilate (x, (1 : Fin 2))) ψ) T -
      ((create (x, (0 : Fin 2)) * annihilate (x, (0 : Fin 2)))
        (((1 : Module.End ℂ (Fock (V × Fin 2))) -
          create (x, (1 : Fin 2)) * annihilate (x, (1 : Fin 2))) ψ)) T = _
  rw [HubbardCoexistence.Phys.create_annihilate_self_apply, LinearMap.sub_apply, fock_sub_apply]
  have hone : (1 : Module.End ℂ (Fock (V × Fin 2))) ψ = ψ := rfl
  rw [hone, HubbardCoexistence.Phys.create_annihilate_self_apply]
  by_cases h0 : (x, (0 : Fin 2)) ∈ T <;> by_cases h1 : (x, (1 : Fin 2)) ∈ T <;> simp [h0, h1]

private lemma stateExpect_emptyOp_pureOp {V : Type*} [Fintype V] [DecidableEq V]
    (x : V) (ψ : Fock (V × Fin 2)) :
    stateExpect (emptyOp x) (HubbardCoexistence.Phys.pureOp ψ) =
      ∑ S : Finset (V × Fin 2),
        if (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S then ‖ψ S‖ ^ 2 else 0 := by
  rw [stateExpect_pureOp, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [emptyOp_apply]
  split_ifs
  · have h2 : ⟪ψ S, ψ S⟫_ℂ = ((‖ψ S‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      simp
    rw [h2, Complex.ofReal_re]
  · simp

private lemma stateExpect_emptyOp_pureOp_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (x : V) (ψ : Fock (V × Fin 2)) :
    0 ≤ stateExpect (emptyOp x) (HubbardCoexistence.Phys.pureOp ψ) := by
  rw [stateExpect_emptyOp_pureOp]
  exact Finset.sum_nonneg fun S _ => by split_ifs <;> positivity

private lemma spinOp_eval {V : Type*} [Fintype V] [DecidableEq V]
    (a : Fin 3) (x : V) (ψ : Fock (V × Fin 2)) (T : Finset (V × Fin 2)) :
    (spinOp a x ψ) T =
      ∑ σ : Fin 2, ∑ τ : Fin 2, (pauli a σ τ / 2) *
        if (x, σ) ∈ T then
          (jwSign (x, σ) (T.erase (x, σ)) : ℂ) *
            (if (x, τ) ∈ T.erase (x, σ) then 0
             else (jwSign (x, τ) (T.erase (x, σ)) : ℂ) * ψ (insert (x, τ) (T.erase (x, σ))))
        else 0 := by
  unfold spinOp
  rw [HubbardCoexistence.Phys.end_sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [HubbardCoexistence.Phys.end_sum_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [LinearMap.smul_apply, fock_smul_apply, Module.End.mul_apply,
      HubbardCoexistence.Phys.create_apply, HubbardCoexistence.Phys.annihilate_apply]

private lemma spinOp_mem_projected {V : Type*} [Fintype V] [DecidableEq V]
    (a : Fin 3) (x : V) {ψ : Fock (V × Fin 2)} (hψ : ψ ∈ projectedSpace V) :
    spinOp a x ψ ∈ projectedSpace V := by
  intro T hT
  rw [spinOp_eval]
  refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun τ _ => ?_
  split_ifs with hσ hτ
  · simp
  · have hbad : ¬NoDouble (insert (x, τ) (T.erase (x, σ))) := by
      intro hnd
      apply hT
      intro z ⟨hz0, hz1⟩
      by_cases hzx : z = x
      · subst hzx
        have hστ : σ = τ := by
          by_contra hne
          have hτT : (z, τ) ∈ T := match τ with | 0 => hz0 | 1 => hz1
          have hmem : (z, τ) ∈ T.erase (z, σ) := Finset.mem_erase.mpr
            ⟨fun h => hne (Prod.mk.inj h).2.symm, hτT⟩
          exact hτ hmem
        subst hστ
        rw [Finset.insert_erase hσ] at hnd
        exact hnd z ⟨hz0, hz1⟩
      · have h0 : (z, (0 : Fin 2)) ∈ insert (x, τ) (T.erase (x, σ)) :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hzx (Prod.mk.inj h).1, hz0⟩)
        have h1 : (z, (1 : Fin 2)) ∈ insert (x, τ) (T.erase (x, σ)) :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hzx (Prod.mk.inj h).1, hz1⟩)
        exact hnd z ⟨h0, h1⟩
    rw [hψ _ hbad]
    simp
  · simp

private lemma spinOp_eval_of_empty {V : Type*} [Fintype V] [DecidableEq V]
    (a : Fin 3) (x : V) (ψ : Fock (V × Fin 2)) {T : Finset (V × Fin 2)}
    (h0 : (x, (0 : Fin 2)) ∉ T) (h1 : (x, (1 : Fin 2)) ∉ T) :
    (spinOp a x ψ) T = 0 := by
  rw [spinOp_eval]
  refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun τ _ => ?_
  have hnot : (x, σ) ∉ T := match σ with | 0 => h0 | 1 => h1
  simp [hnot]

private lemma spinOp_eval_of_single_zero {V : Type*} [Fintype V] [DecidableEq V]
    (a : Fin 3) (x : V) (ψ : Fock (V × Fin 2)) {T : Finset (V × Fin 2)}
    (h0 : (x, (0 : Fin 2)) ∈ T) (h1 : (x, (1 : Fin 2)) ∉ T) :
    (spinOp a x ψ) T =
      (pauli a 0 0 / 2) * ψ T +
        (pauli a 0 1 / 2) *
          ((jwSign (x, (0 : Fin 2)) (T.erase (x, (0 : Fin 2))) : ℂ) *
            (jwSign (x, (1 : Fin 2)) (T.erase (x, (0 : Fin 2))) : ℂ)) *
          ψ (insert (x, (1 : Fin 2)) (T.erase (x, (0 : Fin 2)))) := by
  rw [spinOp_eval, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have h0e : (x, (0 : Fin 2)) ∉ T.erase (x, (0 : Fin 2)) := fun hm => (Finset.mem_erase.mp hm).1 rfl
  have h1e : (x, (1 : Fin 2)) ∉ T.erase (x, (0 : Fin 2)) := fun hm => h1 (Finset.mem_erase.mp hm).2
  have hjw0 : (jwSign (x, (0 : Fin 2)) (T.erase (x, (0 : Fin 2))) : ℂ) *
      (jwSign (x, (0 : Fin 2)) (T.erase (x, (0 : Fin 2))) : ℂ) = 1 := by
    exact_mod_cast HubbardCoexistence.Phys.jwSign_mul_self (x, (0 : Fin 2)) (T.erase (x, (0 : Fin 2)))
  have hterm0 : (jwSign (x, (0 : Fin 2)) (T.erase (x, (0 : Fin 2))) : ℂ) *
      ((jwSign (x, (0 : Fin 2)) (T.erase (x, (0 : Fin 2))) : ℂ) * ψ T) = ψ T := by
    rw [← mul_assoc, hjw0, one_mul]
  simp only [h0, h1, h0e, h1e, Finset.insert_erase h0, ↓reduceIte, mul_zero, add_zero]
  rw [hterm0]
  ring

private lemma spinOp_eval_of_single_one {V : Type*} [Fintype V] [DecidableEq V]
    (a : Fin 3) (x : V) (ψ : Fock (V × Fin 2)) {T : Finset (V × Fin 2)}
    (h0 : (x, (0 : Fin 2)) ∉ T) (h1 : (x, (1 : Fin 2)) ∈ T) :
    (spinOp a x ψ) T =
      (pauli a 1 0 / 2) *
          ((jwSign (x, (1 : Fin 2)) (T.erase (x, (1 : Fin 2))) : ℂ) *
            (jwSign (x, (0 : Fin 2)) (T.erase (x, (1 : Fin 2))) : ℂ)) *
          ψ (insert (x, (0 : Fin 2)) (T.erase (x, (1 : Fin 2)))) +
        (pauli a 1 1 / 2) * ψ T := by
  rw [spinOp_eval, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have h1e : (x, (1 : Fin 2)) ∉ T.erase (x, (1 : Fin 2)) := fun hm => (Finset.mem_erase.mp hm).1 rfl
  have h0e : (x, (0 : Fin 2)) ∉ T.erase (x, (1 : Fin 2)) := fun hm => h0 (Finset.mem_erase.mp hm).2
  have hjw1 : (jwSign (x, (1 : Fin 2)) (T.erase (x, (1 : Fin 2))) : ℂ) *
      (jwSign (x, (1 : Fin 2)) (T.erase (x, (1 : Fin 2))) : ℂ) = 1 := by
    exact_mod_cast HubbardCoexistence.Phys.jwSign_mul_self (x, (1 : Fin 2)) (T.erase (x, (1 : Fin 2)))
  have hterm1 : (jwSign (x, (1 : Fin 2)) (T.erase (x, (1 : Fin 2))) : ℂ) *
      ((jwSign (x, (1 : Fin 2)) (T.erase (x, (1 : Fin 2))) : ℂ) * ψ T) = ψ T := by
    rw [← mul_assoc, hjw1, one_mul]
  simp only [h0, h1, h0e, h1e, Finset.insert_erase h1, ↓reduceIte, mul_zero, zero_add]
  rw [hterm1]
  ring

private lemma spinDotOp_diag_on_projected {V : Type*} [Fintype V] [DecidableEq V]
    (x : V) {ψ : Fock (V × Fin 2)} (hψ : ψ ∈ projectedSpace V) :
    spinDotOp x x ψ = ((3 / 4 : ℝ) : ℂ) • (ψ - emptyOp x ψ) := by
  have hp0 : pauli 0 0 0 = 0 ∧ pauli 0 0 1 = 1 ∧ pauli 0 1 0 = 1 ∧ pauli 0 1 1 = 0 := by simp [pauli]
  have hp1 : pauli 1 0 0 = 0 ∧ pauli 1 0 1 = -Complex.I ∧ pauli 1 1 0 = Complex.I ∧ pauli 1 1 1 = 0 := by simp [pauli]
  have hp2 : pauli 2 0 0 = 1 ∧ pauli 2 0 1 = 0 ∧ pauli 2 1 0 = 0 ∧ pauli 2 1 1 = -1 := by simp [pauli]
  ext T
  rw [fock_smul_apply, fock_sub_apply, emptyOp_apply]
  unfold spinDotOp
  rw [HubbardCoexistence.Phys.end_sum_apply]
  by_cases hnd : NoDouble T
  · by_cases h0 : (x, (0 : Fin 2)) ∈ T
    · have h1 : (x, (1 : Fin 2)) ∉ T := fun h1 => hnd x ⟨h0, h1⟩
      set S := T.erase (x, (0 : Fin 2))
      set T' := insert (x, (1 : Fin 2)) S
      set s0 : ℂ := (jwSign (x, (0 : Fin 2)) S : ℂ)
      set s1 : ℂ := (jwSign (x, (1 : Fin 2)) S : ℂ)
      have h01 : (x, (0 : Fin 2)) ≠ (x, (1 : Fin 2)) := fun h => absurd (Prod.mk.inj h).2 (by decide)
      have h1T' : (x, (1 : Fin 2)) ∈ T' := Finset.mem_insert_self _ _
      have h0T' : (x, (0 : Fin 2)) ∉ T' := by
        intro hm
        rcases Finset.mem_insert.mp hm with heq | hmem
        · exact h01 heq
        · exact (Finset.mem_erase.mp hmem).1 rfl
      have h1S : (x, (1 : Fin 2)) ∉ S := fun hm => h1 (Finset.mem_erase.mp hm).2
      have hT'e : T'.erase (x, (1 : Fin 2)) = S := Finset.erase_insert h1S
      have hins0 : insert (x, (0 : Fin 2)) S = T := Finset.insert_erase h0
      have hjw0 : s0 * s0 = 1 := by
        change (jwSign (x, (0 : Fin 2)) S : ℂ) * (jwSign (x, (0 : Fin 2)) S : ℂ) = 1
        rw [← Complex.ofReal_mul, HubbardCoexistence.Phys.jwSign_mul_self, Complex.ofReal_one]
      have hjw1 : s1 * s1 = 1 := by
        change (jwSign (x, (1 : Fin 2)) S : ℂ) * (jwSign (x, (1 : Fin 2)) S : ℂ) = 1
        rw [← Complex.ofReal_mul, HubbardCoexistence.Phys.jwSign_mul_self, Complex.ofReal_one]
      have hss : (s0 * s1) * (s1 * s0) = 1 := by
        calc (s0 * s1) * (s1 * s0) = (s0 * s0) * (s1 * s1) := by ring
          _ = 1 := by rw [hjw0, hjw1, mul_one]
      have hterm : ∀ a : Fin 3,
          ((spinOp a x * spinOp a x) ψ) T =
            (pauli a 0 0 / 2) * ((pauli a 0 0 / 2) * ψ T + (pauli a 0 1 / 2) * (s0 * s1) * ψ T') +
            (pauli a 0 1 / 2) * (s0 * s1) *
              ((pauli a 1 0 / 2) * (s1 * s0) * ψ T + (pauli a 1 1 / 2) * ψ T') := fun a => by
        rw [Module.End.mul_apply, spinOp_eval_of_single_zero a x (spinOp a x ψ) h0 h1,
            spinOp_eval_of_single_zero a x ψ h0 h1, spinOp_eval_of_single_one a x ψ h0T' h1T',
            hT'e, hins0]
      have ha0 : ((spinOp 0 x * spinOp 0 x) ψ) T = (1 / 4 : ℂ) * ψ T := by
        rw [hterm 0, hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2]
        calc (0 / 2) * ((0 / 2) * ψ T + (1 / 2) * (s0 * s1) * ψ T') +
              (1 / 2) * (s0 * s1) * ((1 / 2) * (s1 * s0) * ψ T + (0 / 2) * ψ T')
            = (1 / 4 : ℂ) * ((s0 * s1) * (s1 * s0)) * ψ T := by ring
          _ = (1 / 4 : ℂ) * ψ T := by rw [hss, mul_one]
      have ha1 : ((spinOp 1 x * spinOp 1 x) ψ) T = (1 / 4 : ℂ) * ψ T := by
        rw [hterm 1, hp1.1, hp1.2.1, hp1.2.2.1, hp1.2.2.2]
        calc (0 / 2) * ((0 / 2) * ψ T + (-Complex.I / 2) * (s0 * s1) * ψ T') +
              (-Complex.I / 2) * (s0 * s1) * ((Complex.I / 2) * (s1 * s0) * ψ T + (0 / 2) * ψ T')
            = -(Complex.I * Complex.I) / 4 * ((s0 * s1) * (s1 * s0)) * ψ T := by ring
          _ = (1 / 4 : ℂ) * ψ T := by rw [Complex.I_mul_I, hss]; ring
      have ha2 : ((spinOp 2 x * spinOp 2 x) ψ) T = (1 / 4 : ℂ) * ψ T := by
        rw [hterm 2, hp2.1, hp2.2.1, hp2.2.2.1, hp2.2.2.2]; ring
      have hne_emp : ¬((x, (0 : Fin 2)) ∉ T ∧ (x, (1 : Fin 2)) ∉ T) := fun h => h.1 h0
      rw [Fin.sum_univ_three, ha0, ha1, ha2, if_neg hne_emp, sub_zero]
      push_cast; ring
    · by_cases h1 : (x, (1 : Fin 2)) ∈ T
      · set S := T.erase (x, (1 : Fin 2))
        set T' := insert (x, (0 : Fin 2)) S
        set s0 : ℂ := (jwSign (x, (0 : Fin 2)) S : ℂ)
        set s1 : ℂ := (jwSign (x, (1 : Fin 2)) S : ℂ)
        have h10 : (x, (1 : Fin 2)) ≠ (x, (0 : Fin 2)) := fun h => absurd (Prod.mk.inj h).2 (by decide)
        have h0T' : (x, (0 : Fin 2)) ∈ T' := Finset.mem_insert_self _ _
        have h1T' : (x, (1 : Fin 2)) ∉ T' := by
          intro hm
          rcases Finset.mem_insert.mp hm with heq | hmem
          · exact h10 heq
          · exact (Finset.mem_erase.mp hmem).1 rfl
        have h0S : (x, (0 : Fin 2)) ∉ S := fun hm => h0 (Finset.mem_erase.mp hm).2
        have hT'e : T'.erase (x, (0 : Fin 2)) = S := Finset.erase_insert h0S
        have hins1 : insert (x, (1 : Fin 2)) S = T := Finset.insert_erase h1
        have hjw0 : s0 * s0 = 1 := by
          change (jwSign (x, (0 : Fin 2)) S : ℂ) * (jwSign (x, (0 : Fin 2)) S : ℂ) = 1
          rw [← Complex.ofReal_mul, HubbardCoexistence.Phys.jwSign_mul_self, Complex.ofReal_one]
        have hjw1 : s1 * s1 = 1 := by
          change (jwSign (x, (1 : Fin 2)) S : ℂ) * (jwSign (x, (1 : Fin 2)) S : ℂ) = 1
          rw [← Complex.ofReal_mul, HubbardCoexistence.Phys.jwSign_mul_self, Complex.ofReal_one]
        have hss : (s1 * s0) * (s0 * s1) = 1 := by
          calc (s1 * s0) * (s0 * s1) = (s0 * s0) * (s1 * s1) := by ring
            _ = 1 := by rw [hjw0, hjw1, mul_one]
        have hterm : ∀ a : Fin 3,
            ((spinOp a x * spinOp a x) ψ) T =
              (pauli a 1 0 / 2) * (s1 * s0) *
                ((pauli a 0 0 / 2) * ψ T' + (pauli a 0 1 / 2) * (s0 * s1) * ψ T) +
              (pauli a 1 1 / 2) *
                ((pauli a 1 0 / 2) * (s1 * s0) * ψ T' + (pauli a 1 1 / 2) * ψ T) := fun a => by
          rw [Module.End.mul_apply, spinOp_eval_of_single_one a x (spinOp a x ψ) h0 h1,
              spinOp_eval_of_single_zero a x ψ h0T' h1T', spinOp_eval_of_single_one a x ψ h0 h1,
              hT'e, hins1]
        have ha0 : ((spinOp 0 x * spinOp 0 x) ψ) T = (1 / 4 : ℂ) * ψ T := by
          rw [hterm 0, hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2]
          calc (1 / 2) * (s1 * s0) * ((0 / 2) * ψ T' + (1 / 2) * (s0 * s1) * ψ T) +
                (0 / 2) * ((1 / 2) * (s1 * s0) * ψ T' + (0 / 2) * ψ T)
              = (1 / 4 : ℂ) * ((s1 * s0) * (s0 * s1)) * ψ T := by ring
            _ = (1 / 4 : ℂ) * ψ T := by rw [hss, mul_one]
        have ha1 : ((spinOp 1 x * spinOp 1 x) ψ) T = (1 / 4 : ℂ) * ψ T := by
          rw [hterm 1, hp1.1, hp1.2.1, hp1.2.2.1, hp1.2.2.2]
          calc (Complex.I / 2) * (s1 * s0) * ((0 / 2) * ψ T' + (-Complex.I / 2) * (s0 * s1) * ψ T) +
                (0 / 2) * ((Complex.I / 2) * (s1 * s0) * ψ T' + (0 / 2) * ψ T)
              = -(Complex.I * Complex.I) / 4 * ((s1 * s0) * (s0 * s1)) * ψ T := by ring
            _ = (1 / 4 : ℂ) * ψ T := by rw [Complex.I_mul_I, hss]; ring
        have ha2 : ((spinOp 2 x * spinOp 2 x) ψ) T = (1 / 4 : ℂ) * ψ T := by
          rw [hterm 2, hp2.1, hp2.2.1, hp2.2.2.1, hp2.2.2.2]; ring
        have hne_emp : ¬((x, (0 : Fin 2)) ∉ T ∧ (x, (1 : Fin 2)) ∉ T) := fun h => h.2 h1
        rw [Fin.sum_univ_three, ha0, ha1, ha2, if_neg hne_emp, sub_zero]
        push_cast; ring
      · have hlhs : ∑ a : Fin 3, ((spinOp a x * spinOp a x) ψ) T = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [Module.End.mul_apply]
          exact spinOp_eval_of_empty a x (spinOp a x ψ) h0 h1
        rw [hlhs, if_pos ⟨h0, h1⟩, sub_self, mul_zero]
  · have hzero : ψ T = 0 := hψ T hnd
    have hlhs : ∑ a : Fin 3, ((spinOp a x * spinOp a x) ψ) T = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Module.End.mul_apply]
      exact spinOp_mem_projected a x (spinOp_mem_projected a x hψ) T hnd
    rw [hlhs, hzero]
    simp

private lemma stateExpect_spinDotOp_diag {V : Type*} [Fintype V] [DecidableEq V]
    (x : V) {ψ : Fock (V × Fin 2)} (hψ1 : ‖ψ‖ = 1) (hψ : ψ ∈ projectedSpace V) :
    stateExpect (spinDotOp x x) (HubbardCoexistence.Phys.pureOp ψ) =
      (3 / 4 : ℝ) * (1 - stateExpect (emptyOp x) (HubbardCoexistence.Phys.pureOp ψ)) := by
  have hnorm : ⟪ψ, ψ⟫_ℂ = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hψ1]
    simp
  rw [stateExpect_pureOp, spinDotOp_diag_on_projected x hψ, inner_smul_right,
      inner_sub_right, hnorm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.sub_re, Complex.one_re, ← stateExpect_pureOp]

private lemma exists_global_vacancyGauge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hb : HubbardCoexistence.Phys.Bipartite G) :
    ∃ g : HubbardCoexistence.Phys.TJConf V → ℝ,
      HubbardCoexistence.Phys.IsVacancyGauge G g ∧
      (∀ x y η σ τ, x ≠ y → η x = some τ → η y = some σ → τ ≠ σ →
        HubbardCoexistence.Phys.hopAmp (HubbardCoexistence.Phys.stdSign (V × Fin 2))
          (y, τ) (x, τ)
          (HubbardCoexistence.Phys.hopTo (x, σ) (y, σ) (HubbardCoexistence.Phys.emb η)) *
        HubbardCoexistence.Phys.hopAmp (HubbardCoexistence.Phys.stdSign (V × Fin 2))
          (x, σ) (y, σ) (HubbardCoexistence.Phys.emb η) =
        -(g (HubbardCoexistence.Phys.swapAt x y η) * g η)) := by
  open HubbardCoexistence.Phys in
  obtain ⟨ε, hε⟩ := hb
  set s := stdSign (V × Fin 2)
  set s' := stdSign V
  obtain ⟨gF, hgF, hhop⟩ := exists_hopGauge (liftSign s') s
  let w : V → ℝ := fun z => colSign s' z * colourSign ε z
  have hw : ∀ z, w z * w z = 1 := fun z => by
    linear_combination (colourSign ε z * colourSign ε z) * colSign_mul_self s' z +
      colourSign_mul_self ε z
  let gV : Finset V → ℝ := fun T => ∏ z ∈ T, w z
  have hgV : ∀ T, gV T * gV T = 1 := fun T => prod_mul_self_eq_one T w hw
  let g : TJConf V → ℝ := fun η => gF (emb η) * gV (holes η)
  have hg_sq : ∀ η, g η * g η = 1 := fun η => by
    dsimp only [g]
    linear_combination (gV (holes η) * gV (holes η)) * hgF (emb η) + hgV (holes η)
  have hg_hop : ∀ x y η σ, G.Adj x y → η x = none → η y = some σ →
      hopAmp s (x, σ) (y, σ) (emb η) = g (swapAt x y η) * g η * holeSign s' x y η := by
    intro x y η σ hadj hx hy
    have hxS : (x, σ) ∉ emb η := by simp [mem_emb, hx]
    have hyS : (y, σ) ∈ emb η := by simp [mem_emb, hy]
    have hxh : x ∈ holes η := by simp [mem_holes, hx]
    have hyh : y ∉ holes η := by simp [mem_holes, hy]
    have h1 : gV (holes (swapAt x y η)) * gV (holes η) = w y * w x := by
      rw [holes_swapAt_hop hx (by simp [hy])]
      exact prod_hopTo_mul w hw hxh hyh
    have h2 : hopAmp s' x y (holes η)ᶜ * holeSign s' x y η = -(colSign s' y * colSign s' x) := by
      rw [holeSign_eq_hopAmp]
      exact hopAmp_compl s' hxh hyh
    have h3 : holeSign s' x y η * holeSign s' x y η = 1 := by
      rw [holeSign_eq_hopAmp]; exact hopAmp_mul_self _ _ _ _
    have h4 : hopAmp s' x y (holes η)ᶜ =
        gV (holes (swapAt x y η)) * gV (holes η) * holeSign s' x y η := by
      have h5 := colourSign_mul_of_ne (hε x y hadj)
      rw [h1]
      change _ = colSign s' y * colourSign ε y * (colSign s' x * colourSign ε x) * _
      linear_combination (-hopAmp s' x y (holes η)ᶜ) * h3 + holeSign s' x y η * h2 -
        (holeSign s' x y η * colSign s' y * colSign s' x) * h5
    change _ = gF (emb (swapAt x y η)) * gV (holes (swapAt x y η)) * (gF (emb η) * gV (holes η)) * _
    rw [hhop _ _ _ hyS hxS, hopAmp_liftSign s' hx hy, emb_swapAt_hop hx hy, h4]
    ring
  have hg_ex : ∀ x y η σ τ, x ≠ y → η x = some τ → η y = some σ → τ ≠ σ →
      hopAmp s (y, τ) (x, τ) (hopTo (x, σ) (y, σ) (emb η)) * hopAmp s (x, σ) (y, σ) (emb η) =
        -(g (swapAt x y η) * g η) := by
    intro x y η σ τ hxy hx hy hτσ
    have hxS : (x, σ) ∉ emb η := by simpa [mem_emb, hx] using hτσ
    have hyS : (y, σ) ∈ emb η := by simp [mem_emb, hy]
    have hxS' : (x, τ) ∈ hopTo (x, σ) (y, σ) (emb η) := by
      simp [hopTo, mem_emb, hx, hxy]
    have hyS' : (y, τ) ∉ hopTo (x, σ) (y, σ) (emb η) := by
      simp [hopTo, mem_emb, hy, hxy.symm, hτσ, hτσ.symm]
    have h1 := hopAmp_liftSign_exchange s' hxy hx hy hτσ
    change _ = -(gF (emb (swapAt x y η)) * gV (holes (swapAt x y η)) * (gF (emb η) * gV (holes η)))
    rw [hhop _ _ _ hyS hxS, hhop _ _ _ hxS' hyS', emb_swapAt_exchange hxy hx hy hτσ,
      holes_swapAt_exchange (by simp [hx]) (by simp [hy])]
    have h2 := hgF (hopTo (x, σ) (y, σ) (emb η))
    have h3 := hgV (holes η)
    set A := gF (hopTo (y, τ) (x, τ) (hopTo (x, σ) (y, σ) (emb η)))
    set B := gF (hopTo (x, σ) (y, σ) (emb η))
    set C := gF (emb η)
    linear_combination (A * C * (B * B)) * h1 - (A * C) * h2 + (A * C) * h3
  exact ⟨g, ⟨hg_sq, hg_hop, fun x y η σ τ hadj => hg_ex x y η σ τ (G.ne_of_adj hadj)⟩, hg_ex⟩

private lemma exchange_term_any {V : Type*} [Fintype V] [DecidableEq V]
    {g : HubbardCoexistence.Phys.TJConf V → ℝ}
    (hg_sq : ∀ η, g η * g η = 1)
    (hg_ex : ∀ x y η σ τ, x ≠ y → η x = some τ → η y = some σ → τ ≠ σ →
      HubbardCoexistence.Phys.hopAmp (HubbardCoexistence.Phys.stdSign (V × Fin 2))
        (y, τ) (x, τ)
        (HubbardCoexistence.Phys.hopTo (x, σ) (y, σ) (HubbardCoexistence.Phys.emb η)) *
      HubbardCoexistence.Phys.hopAmp (HubbardCoexistence.Phys.stdSign (V × Fin 2))
        (x, σ) (y, σ) (HubbardCoexistence.Phys.emb η) =
      -(g (HubbardCoexistence.Phys.swapAt x y η) * g η))
    (ψ : Fock (V × Fin 2)) {x y : V} (hxy : x ≠ y)
    (η' : HubbardCoexistence.Phys.TJConf V) (σ τ : Fin 2) :
    ((create (x, σ) * annihilate (x, τ)) * (create (y, τ) * annihilate (y, σ))) ψ
        (HubbardCoexistence.Phys.emb η') =
      if η' x = some σ ∧ η' y = some τ then
        ((g η' * g (HubbardCoexistence.Phys.swapAt x y η') : ℝ) : ℂ) *
          ψ (HubbardCoexistence.Phys.emb (HubbardCoexistence.Phys.swapAt x y η'))
      else 0 := by
  open HubbardCoexistence.Phys in
  rw [Module.End.mul_apply]
  by_cases hστ : σ = τ
  · subst hστ
    rw [create_annihilate_self_apply, create_annihilate_self_apply]
    simp only [mem_emb]
    by_cases hx : η' x = some σ
    · by_cases hy : η' y = some σ
      · have hsw : swapAt x y η' = η' := by
          funext z
          by_cases hzx : z = x
          · subst hzx; rw [swapAt_left, hx, hy]
          · by_cases hzy : z = y
            · subst hzy; rw [swapAt_right, hx, hy]
            · exact swapAt_of_ne hzx hzy η'
        rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left ⟨hx, hy⟩, hsw, hg_sq, Complex.ofReal_one,
          one_mul]
      · rw [ite_eq_left hx, ite_eq_right hy, ite_eq_right fun h => hy h.2]
    · rw [ite_eq_right hx, ite_eq_right fun h => hx h.1]
  · have h1 : ((x, σ) : V × Fin 2) ≠ (x, τ) := fun h => hστ (Prod.ext_iff.mp h).2
    have h2 : ((y, τ) : V × Fin 2) ≠ (y, σ) := fun h => hστ (Prod.ext_iff.mp h).2.symm
    have h3 : ∀ ρ ρ' : Fin 2, ((y, ρ) : V × Fin 2) ≠ (x, ρ') := fun ρ ρ' h =>
      hxy (Prod.ext_iff.mp h).1.symm
    have hmem : ∀ ρ : Fin 2, (y, ρ) ∈ hopTo (x, τ) (x, σ) (emb η') ↔ η' y = some ρ := by
      intro ρ
      simp [hopTo, h3, mem_emb]
    rw [create_annihilate_apply h1, create_annihilate_apply h2]
    simp only [mem_emb, hmem]
    by_cases hx : η' x = some σ
    · by_cases hy : η' y = some τ
      · have hσS : (x, σ) ∈ emb η' := (mem_emb _ _ _).mpr hx
        have hτS : (y, τ) ∈ emb η' := (mem_emb _ _ _).mpr hy
        have hτx : (x, τ) ∉ emb η' := by rw [mem_emb, hx]; simpa using hστ
        have hσy : (y, σ) ∉ emb η' := by rw [mem_emb, hy]; simpa using Ne.symm hστ
        have hamp := hopAmp_exchange (stdSign (V × Fin 2)) hτS hσS hσy hτx (h3 σ τ) (h3 τ σ)
        have hgauge := hg_ex y x η' σ τ hxy.symm hy hx (Ne.symm hστ)
        rw [ite_eq_left ⟨hx, by rw [hx]; simpa using hστ⟩,
          ite_eq_left ⟨hy, by rw [hy]; simpa using Ne.symm hστ⟩, ite_eq_left ⟨hx, hy⟩,
          hopTo_exchange h2.symm (h3 τ τ).symm,
          ← emb_swapAt_exchange hxy.symm hy hx (Ne.symm hστ), swapAt_comm y x, ← mul_assoc,
          ← Complex.ofReal_mul]
        rw [swapAt_comm y x] at hgauge
        congr 2
        linear_combination hamp - hgauge
      · simp [hy]
    · rw [ite_eq_right fun h => hx h.1, ite_eq_right fun h => hx h.1]

private def toAmp {V : Type*} [Fintype V] [DecidableEq V]
    (g : HubbardCoexistence.Phys.TJConf V → ℝ) (ψ : Fock (V × Fin 2)) :
    HubbardCoexistence.Phys.Measurement.Amp V :=
  WithLp.toLp 2 fun η => (g η : ℂ) * ψ (HubbardCoexistence.Phys.emb η)

private def fromAmp {V : Type*} [Fintype V] [DecidableEq V]
    (g : HubbardCoexistence.Phys.TJConf V → ℝ)
    (χ : HubbardCoexistence.Phys.Measurement.Amp V) : Fock (V × Fin 2) :=
  WithLp.toLp 2 (Function.extend HubbardCoexistence.Phys.emb (fun η => (g η : ℂ) * χ η) 0)

private lemma fromAmp_emb {V : Type*} [Fintype V] [DecidableEq V]
    (g : HubbardCoexistence.Phys.TJConf V → ℝ)
    (χ : HubbardCoexistence.Phys.Measurement.Amp V) (η : HubbardCoexistence.Phys.TJConf V) :
    fromAmp g χ (HubbardCoexistence.Phys.emb η) = (g η : ℂ) * χ η :=
  HubbardCoexistence.Phys.emb_injective.extend_apply (fun η => (g η : ℂ) * χ η)
    (0 : Finset (V × Fin 2) → ℂ) η

private lemma fromAmp_not_mem {V : Type*} [Fintype V] [DecidableEq V]
    (g : HubbardCoexistence.Phys.TJConf V → ℝ)
    (χ : HubbardCoexistence.Phys.Measurement.Amp V) {S : Finset (V × Fin 2)}
    (hS : S ∉ Set.range (HubbardCoexistence.Phys.emb (V := V))) :
    fromAmp g χ S = 0 :=
  Function.extend_apply' (fun η => (g η : ℂ) * χ η) (0 : Finset (V × Fin 2) → ℂ) S hS

private lemma fromAmp_mem_projected {V : Type*} [Fintype V] [DecidableEq V]
    (g : HubbardCoexistence.Phys.TJConf V → ℝ)
    (χ : HubbardCoexistence.Phys.Measurement.Amp V) :
    fromAmp g χ ∈ projectedSpace V := by
  intro S hS
  refine fromAmp_not_mem g χ ?_
  rintro ⟨η, rfl⟩
  exact hS (HubbardCoexistence.Phys.noDouble_emb η)

private lemma fromAmp_mem_sector {V : Type*} [Fintype V] [DecidableEq V]
    (g : HubbardCoexistence.Phys.TJConf V → ℝ)
    {χ : HubbardCoexistence.Phys.Measurement.Amp V} {h : ℕ}
    (hh : h ≤ Fintype.card V)
    (hsupp : HubbardCoexistence.Phys.SuppOn (fun η => (HubbardCoexistence.Phys.holes η).card = h)
      fun η => χ η) :
    fromAmp g χ ∈ electronSector (V × Fin 2) (Fintype.card V - h) := by
  intro S hS
  by_cases hnd : NoDouble S
  · obtain ⟨η, rfl⟩ := HubbardCoexistence.Phys.exists_emb_of_noDouble hnd
    have hcard := HubbardCoexistence.Phys.card_emb η
    have hne : (HubbardCoexistence.Phys.holes η).card ≠ h := by omega
    have h0 : χ η = 0 := hsupp η hne
    rw [fromAmp_emb, h0, mul_zero]
  · exact fromAmp_mem_projected g χ S hnd

private lemma fromAmp_toAmp {V : Type*} [Fintype V] [DecidableEq V]
    {g : HubbardCoexistence.Phys.TJConf V → ℝ} (hg : ∀ η, g η * g η = 1)
    {ψ : Fock (V × Fin 2)} (hψ : ψ ∈ projectedSpace V) :
    fromAmp g (toAmp g ψ) = ψ := by
  ext S
  by_cases hnd : NoDouble S
  · obtain ⟨η, rfl⟩ := HubbardCoexistence.Phys.exists_emb_of_noDouble hnd
    rw [fromAmp_emb]
    change (g η : ℂ) * ((g η : ℂ) * ψ (HubbardCoexistence.Phys.emb η)) = _
    rw [← mul_assoc, ← Complex.ofReal_mul, hg, Complex.ofReal_one, one_mul]
  · rw [fromAmp_mem_projected g _ S hnd, hψ S hnd]

private lemma norm_fromAmp_sq {V : Type*} [Fintype V] [DecidableEq V]
    {g : HubbardCoexistence.Phys.TJConf V → ℝ} (hg : ∀ η, g η * g η = 1)
    (χ : HubbardCoexistence.Phys.Measurement.Amp V) :
    ‖fromAmp g χ‖ ^ 2 = ‖χ‖ ^ 2 := by
  have hgabs : ∀ η, ‖(g η : ℂ)‖ ^ 2 = 1 := fun η => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq, hg]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  symm
  refine Fintype.sum_of_injective HubbardCoexistence.Phys.emb HubbardCoexistence.Phys.emb_injective
    _ _ (fun S hS => by simp [fromAmp_not_mem g χ hS]) fun η => ?_
  rw [fromAmp_emb, norm_mul, mul_pow, hgabs, one_mul]

lemma pureOp_isPositive {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Fock ι) :
    (HubbardCoexistence.Phys.pureOp φ).IsPositive := by
  constructor
  · intro u v
    change ⟪⟪φ, u⟫_ℂ • φ, v⟫_ℂ = ⟪u, ⟪φ, v⟫_ℂ • φ⟫_ℂ
    rw [inner_smul_left, inner_smul_right]
    change starRingEnd ℂ ⟪φ, u⟫_ℂ * ⟪φ, v⟫_ℂ = ⟪φ, v⟫_ℂ * ⟪u, φ⟫_ℂ
    rw [inner_conj_symm, mul_comm]
  · intro u
    change (0 : ℝ) ≤ (⟪⟪φ, u⟫_ℂ • φ, u⟫_ℂ).re
    rw [inner_smul_left]
    change (0 : ℝ) ≤ (starRingEnd ℂ ⟪φ, u⟫_ℂ * ⟪φ, u⟫_ℂ).re
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    positivity

lemma pureOp_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : Fock ι} (hφ : ‖φ‖ = 1) :
    LinearMap.trace ℂ (Fock ι) (HubbardCoexistence.Phys.pureOp φ) = 1 := by
  have h : HubbardCoexistence.Phys.pureOp φ = (innerₛₗ ℂ φ).smulRight φ := by
    ext1 χ; rfl
  rw [h, LinearMap.trace_smulRight]
  change ⟪φ, φ⟫_ℂ = 1
  rw [inner_self_eq_norm_sq_to_K, hφ]
  simp

lemma pureOp_range_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Submodule ℂ (Fock ι)} {φ : Fock ι} (hφ : φ ∈ K) :
    LinearMap.range (HubbardCoexistence.Phys.pureOp φ) ≤ K := by
  rintro _ ⟨χ, rfl⟩
  exact K.smul_mem _ hφ

private lemma basisProb_pureOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : Fock ι) (S : Finset ι) :
    basisProb (HubbardCoexistence.Phys.pureOp φ) S = ‖φ S‖ ^ 2 := by
  unfold basisProb
  change (⟪EuclideanSpace.single S (1 : ℂ),
      ⟪φ, EuclideanSpace.single S (1 : ℂ)⟫_ℂ • φ⟫_ℂ).re = ‖φ S‖ ^ 2
  rw [inner_smul_right, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      map_one, one_mul, one_mul, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma holeSetProb_pureOp_fromAmp {V : Type*} [Fintype V] [DecidableEq V]
    {g : HubbardCoexistence.Phys.TJConf V → ℝ} (hg : ∀ η, g η * g η = 1)
    (χ : HubbardCoexistence.Phys.Measurement.Amp V) (X : Finset V) :
    holeSetProb (HubbardCoexistence.Phys.pureOp (fromAmp g χ)) X =
      ‖HubbardCoexistence.Phys.PhaseMeasure.dia
        (fun η : HubbardCoexistence.Phys.TJConf V =>
          if HubbardCoexistence.Phys.holes η = X then 1 else 0) χ‖ ^ 2 := by
  have hgabs : ∀ η, ‖(g η : ℂ)‖ ^ 2 = 1 := fun η => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq, hg]
  unfold holeSetProb
  simp_rw [basisProb_pureOp]
  rw [HubbardCoexistence.Phys.PhaseMeasure.norm_dia_sq]
  symm
  refine Fintype.sum_of_injective HubbardCoexistence.Phys.emb HubbardCoexistence.Phys.emb_injective
    _ _ (fun S hS => by simp [fromAmp_not_mem g χ hS]) fun η => ?_
  have hfilt : (Finset.univ.filter fun y : V =>
      (y, (0 : Fin 2)) ∉ HubbardCoexistence.Phys.emb η ∧
        (y, (1 : Fin 2)) ∉ HubbardCoexistence.Phys.emb η) = HubbardCoexistence.Phys.holes η := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, HubbardCoexistence.Phys.mem_emb,
      HubbardCoexistence.Phys.mem_holes]
    cases hy : η y with
    | none => simp
    | some σ =>
      rcases (by decide : ∀ ρ : Fin 2, ρ = 0 ∨ ρ = 1) σ with rfl | rfl <;> simp
  rw [hfilt, fromAmp_emb, norm_mul, mul_pow, hgabs, one_mul]
  split_ifs <;> simp

private lemma holeSetProj_fromAmp {V : Type*} [Fintype V] [DecidableEq V]
    (g : HubbardCoexistence.Phys.TJConf V → ℝ)
    (χ : HubbardCoexistence.Phys.Measurement.Amp V) (X : Finset V) :
    holeSetProj X (fromAmp g χ) =
      fromAmp g (HubbardCoexistence.Phys.PhaseMeasure.dia
        (fun η : HubbardCoexistence.Phys.TJConf V =>
          if HubbardCoexistence.Phys.holes η = X then 1 else 0) χ) := by
  ext S
  change (if emptySites S = X then fromAmp g χ S else 0) = _
  by_cases hS : ∃ η : HubbardCoexistence.Phys.TJConf V, HubbardCoexistence.Phys.emb η = S
  · rcases hS with ⟨η, rfl⟩
    have hemp : emptySites (HubbardCoexistence.Phys.emb η) = HubbardCoexistence.Phys.holes η := by
      ext y
      simp only [emptySites, Finset.mem_filter, Finset.mem_univ, true_and,
        HubbardCoexistence.Phys.mem_emb, HubbardCoexistence.Phys.mem_holes]
      cases hy : η y with
      | none => simp
      | some σ =>
        rcases (by decide : ∀ ρ : Fin 2, ρ = 0 ∨ ρ = 1) σ with rfl | rfl <;> simp
    rw [hemp, fromAmp_emb, fromAmp_emb, HubbardCoexistence.Phys.PhaseMeasure.dia_apply]
    split_ifs <;> simp
  · rw [fromAmp_not_mem g χ hS, fromAmp_not_mem g _ hS]
    split_ifs <;> rfl

private lemma stateExpect_holeSetProj_mul_pureOp {V : Type*} [Fintype V] [DecidableEq V]
    (X : Finset V) (B : Module.End ℂ (Fock (V × Fin 2))) (ψ : Fock (V × Fin 2)) :
    stateExpect (holeSetProj X * B * holeSetProj X) (HubbardCoexistence.Phys.pureOp ψ) =
      stateExpect B (HubbardCoexistence.Phys.pureOp (holeSetProj X ψ)) := by
  rw [stateExpect_pureOp, stateExpect_pureOp, Module.End.mul_apply, Module.End.mul_apply]
  congr 1
  simp only [PiLp.inner_apply, Complex.inner]
  refine Finset.sum_congr rfl fun S _ => ?_
  change (if emptySites S = X then B (holeSetProj X ψ) S else 0) * (starRingEnd ℂ) (ψ S) =
    B (holeSetProj X ψ) S * (starRingEnd ℂ) (if emptySites S = X then ψ S else 0)
  split_ifs <;> simp

private lemma emptyOp_pureOp_fromAmp {V : Type*} [Fintype V] [DecidableEq V]
    {g : HubbardCoexistence.Phys.TJConf V → ℝ} (hg : ∀ η, g η * g η = 1)
    (χ : HubbardCoexistence.Phys.Measurement.Amp V) (x : V) :
    stateExpect (emptyOp x) (HubbardCoexistence.Phys.pureOp (fromAmp g χ)) =
      HubbardCoexistence.Phys.vacProb x (fun η => χ η) := by
  have hgabs : ∀ η, ‖(g η : ℂ)‖ ^ 2 = 1 := fun η => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq, hg]
  rw [stateExpect_emptyOp_pureOp]
  unfold HubbardCoexistence.Phys.vacProb
  symm
  refine Fintype.sum_of_injective HubbardCoexistence.Phys.emb HubbardCoexistence.Phys.emb_injective
    _ _ (fun S hS => by simp [fromAmp_not_mem g χ hS]) fun η => ?_
  have hemp : ((x, (0 : Fin 2)) ∉ HubbardCoexistence.Phys.emb η ∧
      (x, (1 : Fin 2)) ∉ HubbardCoexistence.Phys.emb η) ↔ η x = none := by
    simp only [HubbardCoexistence.Phys.mem_emb]
    cases hx : η x with
    | none => simp
    | some σ =>
      rcases (by decide : ∀ ρ : Fin 2, ρ = 0 ∨ ρ = 1) σ with rfl | rfl <;> simp
  rw [fromAmp_emb, norm_mul, mul_pow, hgabs, one_mul]
  by_cases hx : η x = none
  · rw [if_pos hx, if_pos (hemp.mpr hx)]
  · rw [if_neg hx, if_neg (fun h => hx (hemp.mp h))]

private lemma tJOp_pureOp_fromAmp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {g : HubbardCoexistence.Phys.TJConf V → ℝ} (hg : HubbardCoexistence.Phys.IsVacancyGauge G g)
    (J : ℝ) (χ : HubbardCoexistence.Phys.Measurement.Amp V) :
    stateExpect (tJOp G J) (HubbardCoexistence.Phys.pureOp (fromAmp g χ)) =
      HubbardCoexistence.Phys.qf (HubbardCoexistence.Phys.tjMat (HubbardCoexistence.Phys.stdSign V) G J)
        (fun η => χ η) := by
  rw [stateExpect_pureOp, PiLp.inner_apply, Complex.re_sum]
  symm
  refine Fintype.sum_of_injective HubbardCoexistence.Phys.emb HubbardCoexistence.Phys.emb_injective
    _ _ (fun S hS => by simp [fromAmp_not_mem g χ hS]) fun η' => ?_
  rw [HubbardCoexistence.Phys.tJOp_apply hg J (fromAmp_mem_projected g χ) η', inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [fromAmp_emb, fromAmp_emb]
  have h1 : g η' * g η' = 1 := hg.sq_one η'
  have h2 : g η * g η = 1 := hg.sq_one η
  have hkey : ((g η' * g η * HubbardCoexistence.Phys.tjMat (HubbardCoexistence.Phys.stdSign V) G J η' η : ℝ) : ℂ) *
      ((g η : ℂ) * χ η) =
      ((g η' * HubbardCoexistence.Phys.tjMat (HubbardCoexistence.Phys.stdSign V) G J η' η : ℝ) : ℂ) * χ η := by
    have h2c : (g η : ℂ) * (g η : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, h2, Complex.ofReal_one]
    simp only [Complex.ofReal_mul]
    linear_combination (g η' : ℂ) *
      (HubbardCoexistence.Phys.tjMat (HubbardCoexistence.Phys.stdSign V) G J η' η : ℂ) * χ η * h2c
  rw [hkey]
  simp only [Complex.inner, RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  have hmul : g η' * g η' = 1 := h1
  linear_combination
    -(HubbardCoexistence.Phys.tjMat (HubbardCoexistence.Phys.stdSign V) G J η' η *
      ((χ η).re * (χ η').re + (χ η).im * (χ η').im)) * hmul

private lemma spinDotOp_offdiag_pureOp_fromAmp {V : Type*} [Fintype V] [DecidableEq V]
    {g : HubbardCoexistence.Phys.TJConf V → ℝ}
    (hg_sq : ∀ η, g η * g η = 1)
    (hg_ex : ∀ x y η σ τ, x ≠ y → η x = some τ → η y = some σ → τ ≠ σ →
      HubbardCoexistence.Phys.hopAmp (HubbardCoexistence.Phys.stdSign (V × Fin 2))
        (y, τ) (x, τ)
        (HubbardCoexistence.Phys.hopTo (x, σ) (y, σ) (HubbardCoexistence.Phys.emb η)) *
      HubbardCoexistence.Phys.hopAmp (HubbardCoexistence.Phys.stdSign (V × Fin 2))
        (x, σ) (y, σ) (HubbardCoexistence.Phys.emb η) =
      -(g (HubbardCoexistence.Phys.swapAt x y η) * g η))
    (χ : HubbardCoexistence.Phys.Measurement.Amp V) {x y : V} (hxy : x ≠ y) :
    stateExpect (spinDotOp x y) (HubbardCoexistence.Phys.pureOp (fromAmp g χ)) =
      (1 / 4 : ℝ) *
        ‖HubbardCoexistence.Phys.PhaseMeasure.dia
          (fun η : HubbardCoexistence.Phys.TJConf V => if η x ≠ none ∧ η y ≠ none then 1 else 0) χ‖ ^ 2 -
      (⟪HubbardCoexistence.Phys.Measurement.sing x y χ, χ⟫_ℂ).re := by
  have hsing_re : (⟪HubbardCoexistence.Phys.Measurement.sing x y χ, χ⟫_ℂ).re =
      (⟪χ, HubbardCoexistence.Phys.Measurement.sing x y χ⟫_ℂ).re := by
    rw [HubbardCoexistence.Phys.Measurement.sing_symm]
  rw [hsing_re, stateExpect_pureOp, PiLp.inner_apply, Complex.re_sum,
      HubbardCoexistence.Phys.PhaseMeasure.norm_dia_sq, PiLp.inner_apply, Complex.re_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
  symm
  refine Fintype.sum_of_injective HubbardCoexistence.Phys.emb HubbardCoexistence.Phys.emb_injective
    _ _ (fun S hS => by simp [fromAmp_not_mem g χ hS]) fun η' => ?_
  have hsum : ∑ σ : Fin 2, ∑ τ : Fin 2,
      ((create (x, σ) * annihilate (x, τ)) * (create (y, τ) * annihilate (y, σ)))
        (fromAmp g χ) (HubbardCoexistence.Phys.emb η') =
      if η' x ≠ none ∧ η' y ≠ none then
        ((g η' * g (HubbardCoexistence.Phys.swapAt x y η') : ℝ) : ℂ) *
          fromAmp g χ (HubbardCoexistence.Phys.emb (HubbardCoexistence.Phys.swapAt x y η'))
      else 0 := by
    simp_rw [exchange_term_any hg_sq hg_ex (fromAmp g χ) hxy η']
    cases hx : η' x with
    | none => simp
    | some σ₀ =>
      cases hy : η' y with
      | none => simp
      | some τ₀ => simp [ite_and]
  have happ : spinDotOp x y (fromAmp g χ) (HubbardCoexistence.Phys.emb η') =
      if η' x ≠ none ∧ η' y ≠ none then
        (g η' : ℂ) * ((1 / 2 : ℂ) * χ (HubbardCoexistence.Phys.swapAt x y η') - (1 / 4 : ℂ) * χ η')
      else 0 := by
    unfold spinDotOp
    rw [HubbardCoexistence.Phys.spin_dot]
    simp only [LinearMap.sub_apply, PiLp.sub_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
      HubbardCoexistence.Phys.end_sum_apply, hsum]
    rw [Module.End.mul_apply, HubbardCoexistence.Phys.siteNumber_apply,
        HubbardCoexistence.Phys.siteNumber_apply, HubbardCoexistence.Phys.siteOcc_emb,
        HubbardCoexistence.Phys.siteOcc_emb, fromAmp_emb, fromAmp_emb]
    by_cases hocc : η' x ≠ none ∧ η' y ≠ none
    · have hsq : (g (HubbardCoexistence.Phys.swapAt x y η') : ℂ) *
          (g (HubbardCoexistence.Phys.swapAt x y η') : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, hg_sq, Complex.ofReal_one]
      simp only [ite_eq_left hocc, ite_eq_right hocc.1, ite_eq_right hocc.2, Complex.ofReal_mul]
      linear_combination (1 / 2 : ℂ) * (g η' : ℂ) * χ (HubbardCoexistence.Phys.swapAt x y η') * hsq
    · simp only [ite_eq_right hocc]
      by_cases hx : η' x = none
      · simp [hx]
      · have hy : η' y = none := by by_contra hy; exact hocc ⟨hx, hy⟩
        simp [hy]
  rw [happ, fromAmp_emb, HubbardCoexistence.Phys.Measurement.sing_apply]
  by_cases hocc : η' x ≠ none ∧ η' y ≠ none
  · simp only [ite_eq_left hocc]
    have hg1 : g η' * g η' = 1 := hg_sq η'
    have hnorm : ‖χ η'‖ ^ 2 = (χ η').re * (χ η').re + (χ η').im * (χ η').im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    rw [one_pow, one_mul, hnorm]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im]
    linear_combination
      (-(1 / 2) * ((χ (HubbardCoexistence.Phys.swapAt x y η')).re * (χ η').re +
        (χ (HubbardCoexistence.Phys.swapAt x y η')).im * (χ η').im) +
        (1 / 4) * ((χ η').re * (χ η').re + (χ η').im * (χ η').im)) * hg1
  · simp only [ite_eq_right hocc]
    simp

private lemma sing_comm_away {d L : ℕ} [NeZero L] (x y : Site d L)
    (w : Site d L → Site d L → ℝ) :
    Commute (HubbardCoexistence.Phys.Measurement.sing x y)
      (HubbardCoexistence.Phys.Measurement.exOp
        (HubbardCoexistence.Phys.PhaseMeasure.awayWt ({x, y} : Finset (Site d L)) w)) := by
  refine Commute.sum_right _ _ _ fun u _ => Commute.sum_right _ _ _ fun v _ => ?_
  by_cases h : u ∈ ({x, y} : Finset (Site d L)) ∨ v ∈ ({x, y} : Finset (Site d L))
  · have e : (HubbardCoexistence.Phys.PhaseMeasure.awayWt ({x, y} : Finset (Site d L)) w u v : ℂ) •
        (HubbardCoexistence.Phys.Measurement.sing u v :
          HubbardCoexistence.Phys.Measurement.Amp (Site d L) →L[ℂ]
            HubbardCoexistence.Phys.Measurement.Amp (Site d L)) = 0 := by
      unfold HubbardCoexistence.Phys.PhaseMeasure.awayWt
      rw [if_pos h, Complex.ofReal_zero]; ext φ η; exact zero_mul _
    rw [e]; exact Commute.zero_right _
  · push_neg at h
    have h1 : u ≠ x ∧ u ≠ y := by simpa using h.1
    have h2 : v ≠ x ∧ v ≠ y := by simpa using h.2
    exact (HubbardCoexistence.Phys.Measurement.sing_comm_sing h1.1 h1.2 h2.1 h2.2).smul_right _

private lemma exchange_bound_of_cells {d : Dim} {L l q M : ℕ} [NeZero L]
    {η₁ C C_cell C_sum : ℝ}
    (hL3 : 3 ≤ L) (hl : 1 ≤ l) (hlL : l ≤ L) (hq0 : (0 : ℝ) < (q : ℝ))
    (hη₁ : 0 < η₁) (hCcell : 0 < C_cell) (hCge : C_cell + C_sum ≤ C)
    (Φ : HubbardCoexistence.Phys.Measurement.Amp (Site d.toNat L))
    (Φs : Fin M → HubbardCoexistence.Phys.Measurement.Amp (Site d.toNat L))
    (r : Fin M → (Fin d.toNat → Fin (L + 1)) → ℝ)
    (hΦnsq : HubbardCoexistence.Phys.nsq (fun η => Φ η) = 1)
    (hw1 : ∑ s : Fin M, ‖Φs s‖ ^ 2 = 1)
    (Hcell : ∀ (i : Fin d.toNat → Fin (L + 1)) (φ : HubbardCoexistence.Phys.TJConf (Site d.toNat L) → ℂ),
      0 ≤ HubbardCoexistence.Phys.cellSinglets l i φ ∧
      HubbardCoexistence.Phys.cellSinglets l i φ ≤
        (exchangeDensity d.toNat + C_cell / (l : ℝ)) *
          (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) * HubbardCoexistence.Phys.nsq φ)
    (hsum_cells : HubbardCoexistence.Phys.qf (HubbardCoexistence.Phys.exchangeMat (torusGraph d.toNat L))
        (fun η => Φ η) ≤
      ∑ i, HubbardCoexistence.Phys.cellSinglets l i (fun η => Φ η) +
        C_sum * (torusSites d L : ℝ) / (l : ℝ))
    (hcell_pres : ∀ i,
      HubbardCoexistence.Phys.cellSinglets l i (fun η => Φ η) =
        ∑ s, HubbardCoexistence.Phys.cellSinglets l i (fun η => Φs s η))
    (hcell_err : ∀ i,
      ∑ s, |HubbardCoexistence.Phys.cellSinglets l i (fun η => Φs s η) -
          r s i * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) * ‖Φs s‖ ^ 2| ≤
        C / (q : ℝ) * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ)) :
    let Ωs : Fin M → Finset (Site d.toNat L) :=
      fun s => Finset.univ.filter fun x : Site d.toNat L =>
        r s (HubbardCoexistence.Phys.torCell l x) < η₁ / 2
    HubbardCoexistence.Phys.qf (HubbardCoexistence.Phys.exchangeMat (torusGraph d.toNat L))
        (fun η => Φ η) ≤
      exchangeDensity d.toNat * (torusSites d L : ℝ) -
        (exchangeDensity d.toNat - η₁) * ∑ s, ‖Φs s‖ ^ 2 * ((Ωs s).card : ℝ) +
        C * (torusSites d L : ℝ) * (1 / (l : ℝ) + 1 / (q : ℝ)) := by
  intro Ωs
  have hl0 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hcard_sites : Fintype.card (Site d.toNat L) = torusSites d L := by
    unfold Site torusSites
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hsum_card_all :
      ∑ i : Fin d.toNat → Fin (L + 1), (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) =
        (torusSites d L : ℝ) := by
    have h1 : ∀ i, (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) =
        ∑ x : Site d.toNat L, if HubbardCoexistence.Phys.torCell l x = i then (1 : ℝ) else 0 := by
      intro i
      unfold HubbardCoexistence.Phys.cellCard
      rw [Finset.card_filter]; push_cast; rfl
    simp_rw [h1]
    rw [Finset.sum_comm]
    simp [Finset.card_univ, hcard_sites]
  have hsum_card_Ω : ∀ s : Fin M,
      ∑ i ∈ (Finset.univ.filter fun i : Fin d.toNat → Fin (L + 1) => r s i < η₁ / 2),
        (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) = ((Ωs s).card : ℝ) := by
    intro s
    set Is := Finset.univ.filter fun i : Fin d.toNat → Fin (L + 1) => r s i < η₁ / 2
    have h1 : ∀ i, (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) =
        ∑ x : Site d.toNat L, if HubbardCoexistence.Phys.torCell l x = i then (1 : ℝ) else 0 := by
      intro i
      unfold HubbardCoexistence.Phys.cellCard
      rw [Finset.card_filter]; push_cast; rfl
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ x : Site d.toNat L,
        ∑ i ∈ Is, (if HubbardCoexistence.Phys.torCell l x = i then (1 : ℝ) else 0) =
        if r s (HubbardCoexistence.Phys.torCell l x) < η₁ / 2 then (1 : ℝ) else 0 := by
      intro x
      rw [Finset.sum_ite_eq]
      simp [Is]
    simp_rw [h2]
    unfold Ωs
    rw [Finset.card_filter]; push_cast; rfl
  let err : Fin M → (Fin d.toNat → Fin (L + 1)) → ℝ := fun s i =>
    |HubbardCoexistence.Phys.cellSinglets l i (fun η => Φs s η) -
      r s i * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) * ‖Φs s‖ ^ 2|
  have hstep_s : ∀ s : Fin M,
      ∑ i, HubbardCoexistence.Phys.cellSinglets l i (fun η => Φs s η) ≤
        ‖Φs s‖ ^ 2 * (exchangeDensity d.toNat * (torusSites d L : ℝ) -
          (exchangeDensity d.toNat - η₁) * ((Ωs s).card : ℝ) +
          C_cell / (l : ℝ) * (torusSites d L : ℝ)) + ∑ i, err s i := by
    intro s
    set Is := Finset.univ.filter fun i : Fin d.toNat → Fin (L + 1) => r s i < η₁ / 2
    rw [← Finset.sum_add_sum_compl Is]
    have hlow : ∑ i ∈ Is, HubbardCoexistence.Phys.cellSinglets l i (fun η => Φs s η) ≤
        ∑ i ∈ Is, (η₁ * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) * ‖Φs s‖ ^ 2 + err s i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hri : r s i < η₁ / 2 := (Finset.mem_filter.mp hi).2
      have hri' : r s i ≤ η₁ := by linarith
      have hmul : r s i * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) * ‖Φs s‖ ^ 2 ≤
          η₁ * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) * ‖Φs s‖ ^ 2 := by
        have hnn : 0 ≤ (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) * ‖Φs s‖ ^ 2 := by
          positivity
        nlinarith
      have habs := le_abs_self (HubbardCoexistence.Phys.cellSinglets l i (fun η => Φs s η) -
          r s i * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) * ‖Φs s‖ ^ 2)
      dsimp only [err]; linarith
    have hhigh : ∑ i ∈ Isᶜ, HubbardCoexistence.Phys.cellSinglets l i (fun η => Φs s η) ≤
        ∑ i ∈ Isᶜ, (exchangeDensity d.toNat + C_cell / (l : ℝ)) *
          (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) * ‖Φs s‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hbd := (Hcell i (fun η => Φs s η)).2
      have hnsq_eq : HubbardCoexistence.Phys.nsq (fun η => Φs s η) = ‖Φs s‖ ^ 2 := by
        unfold HubbardCoexistence.Phys.nsq
        exact (HubbardCoexistence.Phys.Measurement.norm_sq_eq (Φs s)).symm
      rwa [hnsq_eq] at hbd
    have hcompl_card : ∑ i ∈ Isᶜ, (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) =
        (torusSites d L : ℝ) - ((Ωs s).card : ℝ) := by
      have hadd := Finset.sum_add_sum_compl Is
        (fun i => (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ))
      rw [hsum_card_all, hsum_card_Ω s] at hadd
      linarith
    have hlow_eval : ∑ i ∈ Is,
        (η₁ * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) * ‖Φs s‖ ^ 2 + err s i) ≤
        ‖Φs s‖ ^ 2 * (η₁ * ((Ωs s).card : ℝ)) + ∑ i, err s i := by
      rw [Finset.sum_add_distrib]
      refine add_le_add ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => abs_nonneg _)
      have heq : ∑ i ∈ Is, η₁ * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) * ‖Φs s‖ ^ 2 =
          ‖Φs s‖ ^ 2 * (η₁ * ∑ i ∈ Is, (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [heq, hsum_card_Ω s]
    have hhigh_eval : ∑ i ∈ Isᶜ,
        (exchangeDensity d.toNat + C_cell / (l : ℝ)) *
          (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) * ‖Φs s‖ ^ 2 =
        ‖Φs s‖ ^ 2 * ((exchangeDensity d.toNat + C_cell / (l : ℝ)) *
          ((torusSites d L : ℝ) - ((Ωs s).card : ℝ))) := by
      rw [← hcompl_card, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hdrop : ‖Φs s‖ ^ 2 * (η₁ * ((Ωs s).card : ℝ)) +
        ‖Φs s‖ ^ 2 * ((exchangeDensity d.toNat + C_cell / (l : ℝ)) *
          ((torusSites d L : ℝ) - ((Ωs s).card : ℝ))) ≤
        ‖Φs s‖ ^ 2 * (exchangeDensity d.toNat * (torusSites d L : ℝ) -
          (exchangeDensity d.toNat - η₁) * ((Ωs s).card : ℝ) +
          C_cell / (l : ℝ) * (torusSites d L : ℝ)) := by
      have hnn : 0 ≤ ‖Φs s‖ ^ 2 * (C_cell / (l : ℝ) * ((Ωs s).card : ℝ)) := by positivity
      linarith
    linarith
  have htot_cells :
      ∑ i, HubbardCoexistence.Phys.cellSinglets l i (fun η => Φ η) ≤
        exchangeDensity d.toNat * (torusSites d L : ℝ) -
          (exchangeDensity d.toNat - η₁) * ∑ s, ‖Φs s‖ ^ 2 * ((Ωs s).card : ℝ) +
          C_cell * (torusSites d L : ℝ) / (l : ℝ) + C / (q : ℝ) * (torusSites d L : ℝ) := by
    simp_rw [hcell_pres]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun s _ => hstep_s s).trans ?_
    rw [Finset.sum_add_distrib]
    have hfirst :
        ∑ s, ‖Φs s‖ ^ 2 * (exchangeDensity d.toNat * (torusSites d L : ℝ) -
          (exchangeDensity d.toNat - η₁) * ((Ωs s).card : ℝ) +
          C_cell / (l : ℝ) * (torusSites d L : ℝ)) =
        exchangeDensity d.toNat * (torusSites d L : ℝ) -
          (exchangeDensity d.toNat - η₁) * ∑ s, ‖Φs s‖ ^ 2 * ((Ωs s).card : ℝ) +
          C_cell * (torusSites d L : ℝ) / (l : ℝ) := by
      have hterm : ∀ s,
          ‖Φs s‖ ^ 2 * (exchangeDensity d.toNat * (torusSites d L : ℝ) -
            (exchangeDensity d.toNat - η₁) * ((Ωs s).card : ℝ) +
            C_cell / (l : ℝ) * (torusSites d L : ℝ)) =
          ‖Φs s‖ ^ 2 * (exchangeDensity d.toNat * (torusSites d L : ℝ) +
            C_cell * (torusSites d L : ℝ) / (l : ℝ)) -
          (exchangeDensity d.toNat - η₁) * (‖Φs s‖ ^ 2 * ((Ωs s).card : ℝ)) := fun s => by ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hw1, one_mul]
      ring
    have hsecond : ∑ s, ∑ i, err s i ≤ C / (q : ℝ) * (torusSites d L : ℝ) := by
      rw [Finset.sum_comm]
      calc ∑ i, ∑ s, err s i
          ≤ ∑ i, C / (q : ℝ) * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) :=
            Finset.sum_le_sum fun i _ => hcell_err i
        _ = C / (q : ℝ) * (torusSites d L : ℝ) := by rw [← Finset.mul_sum, hsum_card_all]
    linarith
  have hcomb : C_cell * (torusSites d L : ℝ) / (l : ℝ) +
      C_sum * (torusSites d L : ℝ) / (l : ℝ) + C / (q : ℝ) * (torusSites d L : ℝ) ≤
      C * (torusSites d L : ℝ) * (1 / (l : ℝ) + 1 / (q : ℝ)) := by
    have hNnn : (0 : ℝ) ≤ (torusSites d L : ℝ) := Nat.cast_nonneg _
    have hl_term : (C_cell + C_sum) * ((torusSites d L : ℝ) / (l : ℝ)) ≤
        C * ((torusSites d L : ℝ) / (l : ℝ)) :=
      mul_le_mul_of_nonneg_right hCge (by positivity)
    have heq1 : C_cell * (torusSites d L : ℝ) / (l : ℝ) + C_sum * (torusSites d L : ℝ) / (l : ℝ) =
        (C_cell + C_sum) * ((torusSites d L : ℝ) / (l : ℝ)) := by ring
    have heq2 : C * (torusSites d L : ℝ) * (1 / (l : ℝ) + 1 / (q : ℝ)) =
        C * ((torusSites d L : ℝ) / (l : ℝ)) + C / (q : ℝ) * (torusSites d L : ℝ) := by ring
    linarith
  linarith

private lemma pure_torus_measurement (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L l q h : ℕ) [NeZero L] (η₁ : ℝ)
        (ψ : Fock (Site d.toNat L × Fin 2)),
        IsEvenTorusSize L → 1 ≤ l → 100 * l ≤ L → 1 ≤ q →
        1 ≤ h → h ≤ torusSites d L →
        0 < η₁ → η₁ < exchangeDensity d.toNat →
        ‖ψ‖ = 1 →
        ψ ∈ projectedSpace (Site d.toNat L) ⊓
          electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) →
        0 ≤ stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp ψ) ∧
        ∃ (M : ℕ) (w : Fin M → ℝ)
          (ρs : Fin M → Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
          (Ωs : Fin M → Finset (Site d.toNat L)),
          (∀ s, 0 ≤ w s) ∧ (∑ s, w s = 1) ∧
          (∀ s, (ρs s).IsPositive ∧ LinearMap.trace ℂ _ (ρs s) = 1 ∧
            LinearMap.range (ρs s) ≤ projectedSpace (Site d.toNat L) ⊓
              electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) ∧
          (∀ X : Finset (Site d.toNat L),
            holeSetProb (HubbardCoexistence.Phys.pureOp ψ) X = ∑ s, w s * holeSetProb (ρs s) X) ∧
          (∀ x y : Site d.toNat L,
            |stateExpect (spinDotOp x y) (HubbardCoexistence.Phys.pureOp ψ) -
              ∑ s, w s * stateExpect (spinDotOp x y) (ρs s)| ≤
              C * (q : ℝ) / (l : ℝ) ^ d.toNat) ∧
          (∀ (X : Finset (Site d.toNat L)) (x y : Site d.toNat L),
            |stateExpect (holeSetProj X * spinDotOp x y * holeSetProj X)
                (HubbardCoexistence.Phys.pureOp ψ) -
              ∑ s, w s * stateExpect (holeSetProj X * spinDotOp x y * holeSetProj X) (ρs s)| ≤
              (C * (q : ℝ) / (l : ℝ) ^ d.toNat) *
                holeSetProb (HubbardCoexistence.Phys.pureOp ψ) X) ∧
          (∑ s, w s * stateExpect (torusKOp d L h) (ρs s) ≤
            (Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp ψ)) +
              C * (q : ℝ) / (l : ℝ) ^ d.toNat * Real.sqrt (h : ℝ)) ^ 2) ∧
          (∀ s x, 0 ≤ stateExpect (emptyOp x) (ρs s)) ∧
          (∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) ≤
            (2 / η₁) * (C * (l : ℝ) ^ 2 *
              stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp ψ) +
              C / (q : ℝ) * (h : ℝ))) ∧
          (stateExpect (exchangeOp (torusGraph d.toNat L)) (HubbardCoexistence.Phys.pureOp ψ) ≤
            exchangeDensity d.toNat * (torusSites d L : ℝ) -
              (exchangeDensity d.toNat - η₁) * ∑ s, w s * ((Ωs s).card : ℝ) +
              C * (torusSites d L : ℝ) * (1 / (l : ℝ) + 1 / (q : ℝ))) := by
  have hd2 : 2 ≤ d.toNat := by cases d <;> decide
  have hd1 : 1 ≤ d.toNat := by omega
  have hd0 : (0 : ℝ) < (d.toNat : ℝ) := by exact_mod_cast hd1
  have hd1' : (1 : ℝ) ≤ (d.toNat : ℝ) := by exact_mod_cast hd1
  have hdreal : d.toReal = (d.toNat : ℝ) := dim_toReal_eq d
  obtain ⟨C₁, hC₁, hleak⟩ := HubbardCoexistence.Phys.PhaseMeasure.sum_vac_torOp_le d.toNat hd2
  obtain ⟨C_cell, hCcell, Hcell⟩ := HubbardCoexistence.Phys.cellSinglets_le d.toNat hd1
  obtain ⟨C_sum, hCsum, Hsum⟩ := HubbardCoexistence.Phys.sum_cellSinglets d.toNat
  set C : ℝ := 16 * (d.toNat : ℝ) + C₁ + C_cell + C_sum + 16 with hCdef
  refine ⟨C, by positivity, ?_⟩
  intro L l q h _ η₁ ψ hL hl h100l hq hh1 hhN hη₁ hη₁a hψ1 hψ
  have hL3 : 3 ≤ L := by have := hL.1; omega
  have hlL : l ≤ L := by omega
  have hl0 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hN2 : 2 ≤ q + 1 := by omega
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hNq : ((q + 1 : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by push_cast; linarith
  have hcard_sites : Fintype.card (Site d.toNat L) = torusSites d L := by
    unfold Site torusSites
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hN_eq : (torusSites d L : ℝ) = (L : ℝ) ^ d.toNat := by
    unfold torusSites; push_cast; rfl
  have hproj : ψ ∈ projectedSpace (Site d.toNat L) := (Submodule.mem_inf.mp hψ).1
  have hsec : ψ ∈ electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) :=
    (Submodule.mem_inf.mp hψ).2
  obtain ⟨g, hg, hg_ex⟩ := exists_global_vacancyGauge (torusGraph d.toNat L)
    (HubbardCoexistence.Phys.torus_bipartite d.toNat L hL.2)
  set Φ : HubbardCoexistence.Phys.Measurement.Amp (Site d.toNat L) := toAmp g ψ with hΦdef
  have hfrom_Φ : fromAmp g Φ = ψ := fromAmp_toAmp hg.sq_one hproj
  have hΦnorm_sq : ‖Φ‖ ^ 2 = 1 := by
    have h1 := norm_fromAmp_sq hg.sq_one Φ
    rw [hfrom_Φ, hψ1, one_pow] at h1
    exact h1.symm
  have hΦnsq : HubbardCoexistence.Phys.nsq (fun η => Φ η) = 1 := by
    unfold HubbardCoexistence.Phys.nsq
    rw [← HubbardCoexistence.Phys.Measurement.norm_sq_eq Φ, hΦnorm_sq]
  have hΦsupp : HubbardCoexistence.Phys.SuppOn
      (fun η => (HubbardCoexistence.Phys.holes η).card = h) (fun η => Φ η) := by
    intro η hη
    have hcard := HubbardCoexistence.Phys.card_emb η
    have hne : (HubbardCoexistence.Phys.emb η).card ≠ torusSites d L - h := by omega
    change (g η : ℂ) * ψ (HubbardCoexistence.Phys.emb η) = 0
    rw [hsec _ hne, mul_zero]
  -- Identities relating Fock expectations of `fromAmp g χ` to `Amp` quantities.
  have hK_fromAmp : ∀ χ : HubbardCoexistence.Phys.Measurement.Amp (Site d.toNat L),
      HubbardCoexistence.Phys.SuppOn (fun η => (HubbardCoexistence.Phys.holes η).card = h)
        (fun η => χ η) →
      stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (fromAmp g χ)) =
        HubbardCoexistence.Phys.kin (HubbardCoexistence.Phys.stdSign _) (torusGraph d.toNat L)
          (fun η => χ η) := by
    intro χ hχ
    have htJ0 := tJOp_pureOp_fromAmp hg 0 χ
    have hqf0 := HubbardCoexistence.Phys.Split.qf_tj hL3 (HubbardCoexistence.Phys.stdSign _) 0 h hχ
    rw [zero_mul, sub_zero] at hqf0
    have hKsub : torusKOp d L h =
        tJOp (torusGraph d.toNat L) 0 + ((2 * d.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _) := by
      unfold torusKOp tJOp
      simp
    have h1 : stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (fromAmp g χ)) =
        stateExpect (tJOp (torusGraph d.toNat L) 0) (HubbardCoexistence.Phys.pureOp (fromAmp g χ)) +
          2 * d.toReal * (h : ℝ) * ‖fromAmp g χ‖ ^ 2 := by
      have hinner_self : ⟪fromAmp g χ, fromAmp g χ⟫_ℂ = ((‖fromAmp g χ‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [hKsub, stateExpect_pureOp, LinearMap.add_apply, inner_add_right, Complex.add_re,
          ← stateExpect_pureOp, LinearMap.smul_apply, Module.End.one_apply, inner_smul_right,
          hinner_self, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h1, htJ0, hqf0, norm_fromAmp_sq hg.sq_one χ,
        HubbardCoexistence.Phys.Measurement.norm_sq_eq χ, hdreal]
    unfold HubbardCoexistence.Phys.nsq
    ring
  have hEx_fromAmp : ∀ χ : HubbardCoexistence.Phys.Measurement.Amp (Site d.toNat L),
      stateExpect (exchangeOp (torusGraph d.toNat L)) (HubbardCoexistence.Phys.pureOp (fromAmp g χ)) =
        HubbardCoexistence.Phys.qf (HubbardCoexistence.Phys.exchangeMat (torusGraph d.toNat L))
          (fun η => χ η) := by
    intro χ
    have h0 := tJOp_pureOp_fromAmp hg 0 χ
    have h1 := tJOp_pureOp_fromAmp hg 1 χ
    have hsub_op : exchangeOp (torusGraph d.toNat L) =
        tJOp (torusGraph d.toNat L) 0 - tJOp (torusGraph d.toNat L) 1 := by
      unfold tJOp exchangeOp
      simp
    have hsub_qf : HubbardCoexistence.Phys.qf
        (HubbardCoexistence.Phys.tjMat (HubbardCoexistence.Phys.stdSign _) (torusGraph d.toNat L) 0)
        (fun η => χ η) -
      HubbardCoexistence.Phys.qf
        (HubbardCoexistence.Phys.tjMat (HubbardCoexistence.Phys.stdSign _) (torusGraph d.toNat L) 1)
        (fun η => χ η) =
      HubbardCoexistence.Phys.qf (HubbardCoexistence.Phys.exchangeMat (torusGraph d.toNat L))
        (fun η => χ η) := by
      unfold HubbardCoexistence.Phys.qf HubbardCoexistence.Phys.tjMat
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun η' _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun η _ => by ring
    rw [hsub_op, stateExpect_sub, h0, h1, hsub_qf]
  have hKψ_eq : stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp ψ) =
      HubbardCoexistence.Phys.kin (HubbardCoexistence.Phys.stdSign _) (torusGraph d.toNat L)
        (fun η => Φ η) := by
    rw [← hfrom_Φ]; exact hK_fromAmp Φ hΦsupp
  have hKψ_nn : 0 ≤ stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp ψ) := by
    rw [hKψ_eq]
    exact HubbardCoexistence.Phys.Split.kin_nonneg _ _
  refine ⟨hKψ_nn, ?_⟩
  -- Build the measurement ensemble using `meas A ω Φ`.
  set A := HubbardCoexistence.Phys.PhaseMeasure.torOp d.toNat L l with hA
  have hsa : ∀ i, IsSelfAdjoint (A i) := HubbardCoexistence.Phys.PhaseMeasure.torOp_selfAdjoint
  have hcm : ∀ i j, Commute (A i) (A j) := HubbardCoexistence.Phys.PhaseMeasure.torOp_comm
  have hvA : ∀ (x : Site d.toNat L) i, Commute (HubbardCoexistence.Phys.Measurement.vac x) (A i) :=
    fun x i => HubbardCoexistence.Phys.Measurement.vac_comm_exOp x _
  let ι := (Fin d.toNat → Fin (L + 1)) → ZMod (q + 1)
  let M := Fintype.card ι
  let e : Fin M ≃ ι := (Fintype.equivFin ι).symm
  have hre : ∀ {N' : Type} [AddCommMonoid N'] (F : ι → N'), ∑ s : Fin M, F (e s) = ∑ ω : ι, F ω :=
    fun F => e.sum_comp F
  let Φs : Fin M → HubbardCoexistence.Phys.Measurement.Amp (Site d.toNat L) :=
    fun s => HubbardCoexistence.Phys.Measurement.meas A (e s) Φ
  let w : Fin M → ℝ := fun s => ‖Φs s‖ ^ 2
  let ψs : Fin M → Fock (Site d.toNat L × Fin 2) := fun s =>
    if 0 < w s then (((Real.sqrt (w s))⁻¹ : ℝ) : ℂ) • fromAmp g (Φs s) else ψ
  let ρs : Fin M → Module.End ℂ (Fock (Site d.toNat L × Fin 2)) :=
    fun s => HubbardCoexistence.Phys.pureOp (ψs s)
  let r : Fin M → (Fin d.toNat → Fin (L + 1)) → ℝ :=
    fun s i => (d.toNat : ℝ) * HubbardCoexistence.Phys.Measurement.readAngle (e s i)
  let Ωs : Fin M → Finset (Site d.toNat L) :=
    fun s => Finset.univ.filter fun x : Site d.toNat L =>
      r s (HubbardCoexistence.Phys.torCell l x) < η₁ / 2
  have hΦs_supp : ∀ s, HubbardCoexistence.Phys.SuppOn
      (fun η => (HubbardCoexistence.Phys.holes η).card = h) (fun η => Φs s η) :=
    fun s => HubbardCoexistence.Phys.PhaseMeasure.suppOn_meas
      (HubbardCoexistence.Phys.PhaseMeasure.torWt d.toNat L l) (e s) hΦsupp
  have hw0 : ∀ s, 0 ≤ w s := fun s => sq_nonneg _
  have hw1 : ∑ s, w s = 1 := by
    change ∑ s, ‖HubbardCoexistence.Phys.Measurement.meas A (e s) Φ‖ ^ 2 = 1
    rw [hre fun ω => ‖HubbardCoexistence.Phys.Measurement.meas A ω Φ‖ ^ 2,
        HubbardCoexistence.Phys.Measurement.sum_norm_meas (N := q + 1) hN2 hsa Φ, hΦnorm_sq]
  have hψs_spec : ∀ s, ‖ψs s‖ = 1 ∧
      ψs s ∈ projectedSpace (Site d.toNat L) ⊓
        electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) := by
    intro s
    dsimp only [ψs]
    split_ifs with hws
    · have hnorm_f : ‖fromAmp g (Φs s)‖ = Real.sqrt (w s) := by
        have hsq : ‖fromAmp g (Φs s)‖ ^ 2 = w s := norm_fromAmp_sq hg.sq_one (Φs s)
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      have hsqrt_pos : 0 < Real.sqrt (w s) := Real.sqrt_pos.mpr hws
      refine ⟨?_, ?_⟩
      · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt_pos),
            hnorm_f, inv_mul_cancel₀ hsqrt_pos.ne']
      · rw [Submodule.mem_inf]
        refine ⟨Submodule.smul_mem _ _ (fromAmp_mem_projected g (Φs s)), ?_⟩
        rw [← hcard_sites]
        exact Submodule.smul_mem _ _ (fromAmp_mem_sector g (by omega) (hΦs_supp s))
    · exact ⟨hψ1, hψ⟩
  have hw_stateExpect : ∀ (B : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) (s : Fin M),
      w s * stateExpect B (ρs s) =
        stateExpect B (HubbardCoexistence.Phys.pureOp (fromAmp g (Φs s))) := by
    intro B s
    dsimp only [ρs, ψs]
    split_ifs with hws
    · rw [stateExpect_pureOp, stateExpect_pureOp, map_smul, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hsq : (Real.sqrt (w s))⁻¹ * (Real.sqrt (w s))⁻¹ = (w s)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hws.le]
      rw [hsq, ← mul_assoc, mul_inv_cancel₀ hws.ne', one_mul]
    · have hws0 : w s = 0 := le_antisymm (not_lt.mp hws) (hw0 s)
      have hΦ0 : Φs s = 0 := by
        have : ‖Φs s‖ ^ 2 = 0 := hws0
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
      have hfrom0 : fromAmp g (Φs s) = 0 := by
        have hsq : ‖fromAmp g (Φs s)‖ ^ 2 = 0 := by
          rw [norm_fromAmp_sq hg.sq_one, hΦ0, norm_zero, zero_pow two_ne_zero]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      rw [hws0, zero_mul, hfrom0, stateExpect_pureOp, map_zero, inner_zero_left, Complex.zero_re]
  have hw_holeSetProb : ∀ (X : Finset (Site d.toNat L)) (s : Fin M),
      w s * holeSetProb (ρs s) X =
        holeSetProb (HubbardCoexistence.Phys.pureOp (fromAmp g (Φs s))) X := by
    intro X s
    dsimp only [ρs, ψs]
    split_ifs with hws
    · unfold holeSetProb
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs
      · rw [basisProb_pureOp, basisProb_pureOp, fock_smul_apply, norm_mul, mul_pow,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hws)),
            inv_pow, Real.sq_sqrt hws.le, ← mul_assoc, mul_inv_cancel₀ hws.ne', one_mul]
      · simp
    · have hws0 : w s = 0 := le_antisymm (not_lt.mp hws) (hw0 s)
      have hΦ0 : Φs s = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hws0)
      have hfrom0 : fromAmp g (Φs s) = 0 := by
        have hsq : ‖fromAmp g (Φs s)‖ ^ 2 = 0 := by
          rw [norm_fromAmp_sq hg.sq_one, hΦ0, norm_zero, zero_pow two_ne_zero]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      rw [hws0, zero_mul, hfrom0]
      unfold holeSetProb
      symm
      refine Finset.sum_eq_zero fun S _ => ?_
      split_ifs
      · rw [basisProb_pureOp, PiLp.zero_apply, norm_zero, zero_pow two_ne_zero]
      · rfl
  have h13 : (d.toNat : ℝ) * (13 / ((q + 1 : ℕ) : ℝ)) ≤ C / (q : ℝ) := by
    have h1 : 13 / ((q + 1 : ℕ) : ℝ) ≤ 13 / (q : ℝ) := by
      push_cast
      exact div_le_div_of_nonneg_left (by norm_num) hq0 (by linarith)
    calc (d.toNat : ℝ) * (13 / ((q + 1 : ℕ) : ℝ))
        ≤ (d.toNat : ℝ) * (13 / (q : ℝ)) := mul_le_mul_of_nonneg_left h1 hd0.le
      _ = 13 * (d.toNat : ℝ) / (q : ℝ) := by ring
      _ ≤ C / (q : ℝ) := by gcongr; linarith
  refine ⟨M, w, ρs, Ωs, hw0, hw1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. Valid density operators in `projectedSpace ⊓ electronSector (N - h)`.
  · intro s
    exact ⟨pureOp_isPositive (ψs s), pureOp_trace (hψs_spec s).1, pureOp_range_le (hψs_spec s).2⟩
  -- 2. Exact preservation of `holeSetProb`.
  · intro X
    simp_rw [hw_holeSetProb X, holeSetProb_pureOp_fromAmp hg.sq_one]
    rw [← hfrom_Φ, holeSetProb_pureOp_fromAmp hg.sq_one]
    have hcX : HubbardCoexistence.Phys.PhaseMeasure.HoleFun
        (fun η : HubbardCoexistence.Phys.TJConf (Site d.toNat L) =>
          if HubbardCoexistence.Phys.holes η = X then 1 else 0) :=
      HubbardCoexistence.Phys.PhaseMeasure.holeFun_comp fun Y => if Y = X then 1 else 0
    have hcomm : ∀ i, Commute (HubbardCoexistence.Phys.PhaseMeasure.dia
        (fun η : HubbardCoexistence.Phys.TJConf (Site d.toNat L) =>
          if HubbardCoexistence.Phys.holes η = X then 1 else 0)) (A i) :=
      fun i => HubbardCoexistence.Phys.PhaseMeasure.dia_comm_exOp hcX _
    have hstep : ∀ s : Fin M,
        ‖HubbardCoexistence.Phys.PhaseMeasure.dia
          (fun η : HubbardCoexistence.Phys.TJConf (Site d.toNat L) =>
            if HubbardCoexistence.Phys.holes η = X then 1 else 0) (Φs s)‖ ^ 2 =
        ‖HubbardCoexistence.Phys.Measurement.meas A (e s)
          (HubbardCoexistence.Phys.PhaseMeasure.dia
            (fun η : HubbardCoexistence.Phys.TJConf (Site d.toNat L) =>
              if HubbardCoexistence.Phys.holes η = X then 1 else 0) Φ)‖ ^ 2 := fun s => by
      dsimp only [Φs]
      rw [HubbardCoexistence.Phys.Measurement.commute_meas hcomm]
    simp_rw [hstep]
    rw [hre fun ω => ‖HubbardCoexistence.Phys.Measurement.meas A ω
          (HubbardCoexistence.Phys.PhaseMeasure.dia
            (fun η : HubbardCoexistence.Phys.TJConf (Site d.toNat L) =>
              if HubbardCoexistence.Phys.holes η = X then 1 else 0) Φ)‖ ^ 2,
        HubbardCoexistence.Phys.Measurement.sum_norm_meas (N := q + 1) hN2 hsa]
  -- 3. Spin-dot expectation stability `≤ C q / l^d`.
  · intro x y
    simp_rw [hw_stateExpect (spinDotOp x y)]
    by_cases hxy : x = y
    · subst hxy
      have hdiag : ∀ χ : HubbardCoexistence.Phys.Measurement.Amp (Site d.toNat L),
          stateExpect (spinDotOp x x) (HubbardCoexistence.Phys.pureOp (fromAmp g χ)) =
            (3 / 4 : ℝ) * (‖χ‖ ^ 2 - HubbardCoexistence.Phys.vacProb x (fun η => χ η)) := by
        intro χ
        have hinner_self : ⟪fromAmp g χ, fromAmp g χ⟫_ℂ = ((‖fromAmp g χ‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
        rw [stateExpect_pureOp, spinDotOp_diag_on_projected x (fromAmp_mem_projected g χ),
            inner_smul_right, inner_sub_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, Complex.sub_re, hinner_self, Complex.ofReal_re,
            ← stateExpect_pureOp, emptyOp_pureOp_fromAmp hg.sq_one, norm_fromAmp_sq hg.sq_one]
      have hvac_sum : ∑ s, HubbardCoexistence.Phys.vacProb x (fun η => Φs s η) =
          HubbardCoexistence.Phys.vacProb x (fun η => Φ η) := by
        simp_rw [HubbardCoexistence.Phys.PhaseMeasure.vacProb_eq]
        have hstep : ∀ s : Fin M,
            ‖HubbardCoexistence.Phys.Measurement.vac x (Φs s)‖ ^ 2 =
            ‖HubbardCoexistence.Phys.Measurement.meas A (e s)
              (HubbardCoexistence.Phys.Measurement.vac x Φ)‖ ^ 2 := fun s => by
          dsimp only [Φs]
          rw [HubbardCoexistence.Phys.Measurement.commute_meas (hvA x)]
        simp_rw [hstep]
        rw [hre fun ω => ‖HubbardCoexistence.Phys.Measurement.meas A ω
              (HubbardCoexistence.Phys.Measurement.vac x Φ)‖ ^ 2,
            HubbardCoexistence.Phys.Measurement.sum_norm_meas (N := q + 1) hN2 hsa]
      rw [← hfrom_Φ, hdiag Φ]
      simp_rw [hdiag (Φs _)]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hvac_sum]
      have hsum_w : ∑ s, ‖Φs s‖ ^ 2 = ‖Φ‖ ^ 2 := by rw [hΦnorm_sq]; exact hw1
      rw [hsum_w, sub_self, abs_zero]
      positivity
    · rw [← hfrom_Φ, spinDotOp_offdiag_pureOp_fromAmp hg.sq_one hg_ex Φ hxy]
      simp_rw [spinDotOp_offdiag_pureOp_fromAmp hg.sq_one hg_ex (Φs _) hxy]
      let cxy : HubbardCoexistence.Phys.TJConf (Site d.toNat L) → ℝ :=
        fun η => if η x ≠ none ∧ η y ≠ none then 1 else 0
      have hcxy_eq : cxy = fun η => if x ∉ HubbardCoexistence.Phys.holes η ∧
          y ∉ HubbardCoexistence.Phys.holes η then 1 else 0 := by
        funext η
        change (if η x ≠ none ∧ η y ≠ none then (1 : ℝ) else 0) =
          if x ∉ HubbardCoexistence.Phys.holes η ∧ y ∉ HubbardCoexistence.Phys.holes η then 1 else 0
        simp only [HubbardCoexistence.Phys.mem_holes]
      have hcomm : ∀ i, Commute (HubbardCoexistence.Phys.PhaseMeasure.dia cxy) (A i) := by
        rw [hcxy_eq]
        exact fun i => HubbardCoexistence.Phys.PhaseMeasure.dia_comm_exOp
          (HubbardCoexistence.Phys.PhaseMeasure.holeFun_comp fun Y => if x ∉ Y ∧ y ∉ Y then 1 else 0) _
      have hocc_sum : ∑ s, ‖HubbardCoexistence.Phys.PhaseMeasure.dia cxy (Φs s)‖ ^ 2 =
          ‖HubbardCoexistence.Phys.PhaseMeasure.dia cxy Φ‖ ^ 2 := by
        have hstep : ∀ s : Fin M,
            ‖HubbardCoexistence.Phys.PhaseMeasure.dia cxy (Φs s)‖ ^ 2 =
            ‖HubbardCoexistence.Phys.Measurement.meas A (e s)
              (HubbardCoexistence.Phys.PhaseMeasure.dia cxy Φ)‖ ^ 2 := fun s => by
          dsimp only [Φs]
          rw [HubbardCoexistence.Phys.Measurement.commute_meas hcomm]
        simp_rw [hstep]
        rw [hre fun ω => ‖HubbardCoexistence.Phys.Measurement.meas A ω
              (HubbardCoexistence.Phys.PhaseMeasure.dia cxy Φ)‖ ^ 2,
            HubbardCoexistence.Phys.Measurement.sum_norm_meas (N := q + 1) hN2 hsa]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hocc_sum]
      have hcancel :
          ((1 / 4 : ℝ) * ‖HubbardCoexistence.Phys.PhaseMeasure.dia cxy Φ‖ ^ 2 -
            (⟪HubbardCoexistence.Phys.Measurement.sing x y Φ, Φ⟫_ℂ).re) -
          ((1 / 4 : ℝ) * ‖HubbardCoexistence.Phys.PhaseMeasure.dia cxy Φ‖ ^ 2 -
            ∑ s, (⟪HubbardCoexistence.Phys.Measurement.sing x y (Φs s), Φs s⟫_ℂ).re) =
          (∑ s, ⟪HubbardCoexistence.Phys.Measurement.sing x y (Φs s), Φs s⟫_ℂ -
            ⟪HubbardCoexistence.Phys.Measurement.sing x y Φ, Φ⟫_ℂ).re := by
        rw [Complex.sub_re, Complex.re_sum]
        ring
      rw [hcancel]
      have hre_le : |(∑ s, ⟪HubbardCoexistence.Phys.Measurement.sing x y (Φs s), Φs s⟫_ℂ -
            ⟪HubbardCoexistence.Phys.Measurement.sing x y Φ, Φ⟫_ℂ).re| ≤
          ‖∑ ω : ι, ⟪HubbardCoexistence.Phys.Measurement.sing x y
              (HubbardCoexistence.Phys.Measurement.meas A ω Φ),
              HubbardCoexistence.Phys.Measurement.meas A ω Φ⟫_ℂ -
            ⟪HubbardCoexistence.Phys.Measurement.sing x y Φ, Φ⟫_ℂ‖ := by
        rw [← hre fun ω => ⟪HubbardCoexistence.Phys.Measurement.sing x y
              (HubbardCoexistence.Phys.Measurement.meas A ω Φ),
              HubbardCoexistence.Phys.Measurement.meas A ω Φ⟫_ℂ]
        exact Complex.abs_re_le_norm _
      refine hre_le.trans ?_
      have hTcard : (({x, y} : Finset (Site d.toNat L)).card : ℝ) ≤ 2 := by
        exact_mod_cast (Finset.card_le_two (a := x) (b := y))
      have hK : (0 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * (1 / (2 * (d.toNat : ℝ) * (l : ℝ) ^ d.toNat)) := by
        positivity
      refine (HubbardCoexistence.Phys.PhaseMeasure.norm_sum_inner_meas_sub_le (N := q + 1) hN2 hsa
        (HubbardCoexistence.Phys.Measurement.norm_sing_le x y)
        (ε := 2 * (({x, y} : Finset (Site d.toNat L)).card : ℝ) *
          (((2 * d.toNat : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) *
            (1 / (2 * (d.toNat : ℝ) * (l : ℝ) ^ d.toNat)))))
        (fun a => ?_) Φ).trans ?_
      · refine ⟨HubbardCoexistence.Phys.Measurement.exOp
            (HubbardCoexistence.Phys.PhaseMeasure.awayWt ({x, y} : Finset (Site d.toNat L))
              (HubbardCoexistence.Phys.PhaseMeasure.genWt l a)),
          HubbardCoexistence.Phys.Measurement.exOp_selfAdjoint _,
          sing_comm_away x y (HubbardCoexistence.Phys.PhaseMeasure.genWt l a), ?_⟩
        rw [hA, HubbardCoexistence.Phys.PhaseMeasure.gen_eq]
        exact HubbardCoexistence.Phys.PhaseMeasure.norm_sub_away_le (torusGraph d.toNat L)
          (HubbardCoexistence.Phys.torus_degLe d.toNat L) hK
          (HubbardCoexistence.Phys.PhaseMeasure.genWt_nonneg a)
          (HubbardCoexistence.Phys.PhaseMeasure.genWt_le hd1 hl hlL a)
          (HubbardCoexistence.Phys.PhaseMeasure.genWt_zero a) _
      · rw [hΦnorm_sq, mul_one]
        calc 2 * (2 * (({x, y} : Finset (Site d.toNat L)).card : ℝ) *
              (((2 * d.toNat : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) *
                (1 / (2 * (d.toNat : ℝ) * (l : ℝ) ^ d.toNat)))))
            = 4 * (({x, y} : Finset (Site d.toNat L)).card : ℝ) *
                ((q + 1 : ℕ) : ℝ) / (l : ℝ) ^ d.toNat := by
              push_cast; field_simp; ring
          _ ≤ 4 * 2 * (2 * (q : ℝ)) / (l : ℝ) ^ d.toNat := by gcongr
          _ = 16 * (q : ℝ) / (l : ℝ) ^ d.toNat := by ring
          _ ≤ C * (q : ℝ) / (l : ℝ) ^ d.toNat := by gcongr; linarith
  -- 3b. Conditional spin-dot expectation stability `≤ (C q / l^d) * holeSetProb (pureOp ψ) X`.
  · intro X x y
    let indX : HubbardCoexistence.Phys.TJConf (Site d.toNat L) → ℝ :=
      fun η => if HubbardCoexistence.Phys.holes η = X then 1 else 0
    have hcX : HubbardCoexistence.Phys.PhaseMeasure.HoleFun indX :=
      HubbardCoexistence.Phys.PhaseMeasure.holeFun_comp fun Y => if Y = X then 1 else 0
    have hcommX : ∀ i, Commute (HubbardCoexistence.Phys.PhaseMeasure.dia indX) (A i) :=
      fun i => HubbardCoexistence.Phys.PhaseMeasure.dia_comm_exOp hcX _
    let ΦX : HubbardCoexistence.Phys.Measurement.Amp (Site d.toNat L) :=
      HubbardCoexistence.Phys.PhaseMeasure.dia indX Φ
    have hΦX_norm : ‖ΦX‖ ^ 2 = holeSetProb (HubbardCoexistence.Phys.pureOp ψ) X := by
      rw [← hfrom_Φ, holeSetProb_pureOp_fromAmp hg.sq_one]
    have hΦXs : ∀ s : Fin M,
        HubbardCoexistence.Phys.PhaseMeasure.dia indX (Φs s) =
          HubbardCoexistence.Phys.Measurement.meas A (e s) ΦX := fun s => by
      dsimp only [Φs, ΦX]
      exact HubbardCoexistence.Phys.Measurement.commute_meas hcommX (e s) Φ
    have hlhs_eq : stateExpect (holeSetProj X * spinDotOp x y * holeSetProj X)
          (HubbardCoexistence.Phys.pureOp ψ) =
        stateExpect (spinDotOp x y) (HubbardCoexistence.Phys.pureOp (fromAmp g ΦX)) := by
      rw [stateExpect_holeSetProj_mul_pureOp, ← hfrom_Φ, holeSetProj_fromAmp]
    have hrhs_eq : ∀ s : Fin M,
        w s * stateExpect (holeSetProj X * spinDotOp x y * holeSetProj X) (ρs s) =
          stateExpect (spinDotOp x y)
            (HubbardCoexistence.Phys.pureOp (fromAmp g (HubbardCoexistence.Phys.Measurement.meas A (e s) ΦX))) :=
      fun s => by
        rw [hw_stateExpect, stateExpect_holeSetProj_mul_pureOp, holeSetProj_fromAmp, hΦXs s]
    rw [hlhs_eq]
    simp_rw [hrhs_eq]
    by_cases hxy : x = y
    · subst hxy
      have hdiag : ∀ χ : HubbardCoexistence.Phys.Measurement.Amp (Site d.toNat L),
          stateExpect (spinDotOp x x) (HubbardCoexistence.Phys.pureOp (fromAmp g χ)) =
            (3 / 4 : ℝ) * (‖χ‖ ^ 2 - HubbardCoexistence.Phys.vacProb x (fun η => χ η)) := by
        intro χ
        have hinner_self : ⟪fromAmp g χ, fromAmp g χ⟫_ℂ = ((‖fromAmp g χ‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
        rw [stateExpect_pureOp, spinDotOp_diag_on_projected x (fromAmp_mem_projected g χ),
            inner_smul_right, inner_sub_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, Complex.sub_re, hinner_self, Complex.ofReal_re,
            ← stateExpect_pureOp, emptyOp_pureOp_fromAmp hg.sq_one, norm_fromAmp_sq hg.sq_one]
      have hsum_norm : ∑ s : Fin M,
            ‖HubbardCoexistence.Phys.Measurement.meas A (e s) ΦX‖ ^ 2 = ‖ΦX‖ ^ 2 := by
        rw [hre fun ω => ‖HubbardCoexistence.Phys.Measurement.meas A ω ΦX‖ ^ 2,
            HubbardCoexistence.Phys.Measurement.sum_norm_meas (N := q + 1) hN2 hsa ΦX]
      have hvac_sum : ∑ s : Fin M,
            HubbardCoexistence.Phys.vacProb x
              (fun η => HubbardCoexistence.Phys.Measurement.meas A (e s) ΦX η) =
          HubbardCoexistence.Phys.vacProb x (fun η => ΦX η) := by
        simp_rw [HubbardCoexistence.Phys.PhaseMeasure.vacProb_eq]
        have hstep : ∀ s : Fin M,
            ‖HubbardCoexistence.Phys.Measurement.vac x
                (HubbardCoexistence.Phys.Measurement.meas A (e s) ΦX)‖ ^ 2 =
            ‖HubbardCoexistence.Phys.Measurement.meas A (e s)
              (HubbardCoexistence.Phys.Measurement.vac x ΦX)‖ ^ 2 := fun s => by
          rw [HubbardCoexistence.Phys.Measurement.commute_meas (hvA x)]
        simp_rw [hstep]
        rw [hre fun ω => ‖HubbardCoexistence.Phys.Measurement.meas A ω
              (HubbardCoexistence.Phys.Measurement.vac x ΦX)‖ ^ 2,
            HubbardCoexistence.Phys.Measurement.sum_norm_meas (N := q + 1) hN2 hsa]
      rw [hdiag ΦX]
      simp_rw [hdiag (HubbardCoexistence.Phys.Measurement.meas A (e _) ΦX)]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum_norm, hvac_sum, sub_self, abs_zero]
      rw [← hΦX_norm]
      positivity
    · rw [spinDotOp_offdiag_pureOp_fromAmp hg.sq_one hg_ex ΦX hxy]
      simp_rw [spinDotOp_offdiag_pureOp_fromAmp hg.sq_one hg_ex
        (HubbardCoexistence.Phys.Measurement.meas A (e _) ΦX) hxy]
      let cxy : HubbardCoexistence.Phys.TJConf (Site d.toNat L) → ℝ :=
        fun η => if η x ≠ none ∧ η y ≠ none then 1 else 0
      have hcxy_eq : cxy = fun η => if x ∉ HubbardCoexistence.Phys.holes η ∧
          y ∉ HubbardCoexistence.Phys.holes η then 1 else 0 := by
        funext η
        change (if η x ≠ none ∧ η y ≠ none then (1 : ℝ) else 0) =
          if x ∉ HubbardCoexistence.Phys.holes η ∧ y ∉ HubbardCoexistence.Phys.holes η then 1 else 0
        simp only [HubbardCoexistence.Phys.mem_holes]
      have hcomm : ∀ i, Commute (HubbardCoexistence.Phys.PhaseMeasure.dia cxy) (A i) := by
        rw [hcxy_eq]
        exact fun i => HubbardCoexistence.Phys.PhaseMeasure.dia_comm_exOp
          (HubbardCoexistence.Phys.PhaseMeasure.holeFun_comp fun Y => if x ∉ Y ∧ y ∉ Y then 1 else 0) _
      have hocc_sum : ∑ s : Fin M,
            ‖HubbardCoexistence.Phys.PhaseMeasure.dia cxy
                (HubbardCoexistence.Phys.Measurement.meas A (e s) ΦX)‖ ^ 2 =
          ‖HubbardCoexistence.Phys.PhaseMeasure.dia cxy ΦX‖ ^ 2 := by
        have hstep : ∀ s : Fin M,
            ‖HubbardCoexistence.Phys.PhaseMeasure.dia cxy
                (HubbardCoexistence.Phys.Measurement.meas A (e s) ΦX)‖ ^ 2 =
            ‖HubbardCoexistence.Phys.Measurement.meas A (e s)
              (HubbardCoexistence.Phys.PhaseMeasure.dia cxy ΦX)‖ ^ 2 := fun s => by
          rw [HubbardCoexistence.Phys.Measurement.commute_meas hcomm]
        simp_rw [hstep]
        rw [hre fun ω => ‖HubbardCoexistence.Phys.Measurement.meas A ω
              (HubbardCoexistence.Phys.PhaseMeasure.dia cxy ΦX)‖ ^ 2,
            HubbardCoexistence.Phys.Measurement.sum_norm_meas (N := q + 1) hN2 hsa]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hocc_sum]
      have hcancel :
          ((1 / 4 : ℝ) * ‖HubbardCoexistence.Phys.PhaseMeasure.dia cxy ΦX‖ ^ 2 -
            (⟪HubbardCoexistence.Phys.Measurement.sing x y ΦX, ΦX⟫_ℂ).re) -
          ((1 / 4 : ℝ) * ‖HubbardCoexistence.Phys.PhaseMeasure.dia cxy ΦX‖ ^ 2 -
            ∑ s, (⟪HubbardCoexistence.Phys.Measurement.sing x y
                (HubbardCoexistence.Phys.Measurement.meas A (e s) ΦX),
                HubbardCoexistence.Phys.Measurement.meas A (e s) ΦX⟫_ℂ).re) =
          (∑ s, ⟪HubbardCoexistence.Phys.Measurement.sing x y
                (HubbardCoexistence.Phys.Measurement.meas A (e s) ΦX),
                HubbardCoexistence.Phys.Measurement.meas A (e s) ΦX⟫_ℂ -
            ⟪HubbardCoexistence.Phys.Measurement.sing x y ΦX, ΦX⟫_ℂ).re := by
        rw [Complex.sub_re, Complex.re_sum]
        ring
      rw [hcancel]
      have hre_le : |(∑ s, ⟪HubbardCoexistence.Phys.Measurement.sing x y
              (HubbardCoexistence.Phys.Measurement.meas A (e s) ΦX),
              HubbardCoexistence.Phys.Measurement.meas A (e s) ΦX⟫_ℂ -
            ⟪HubbardCoexistence.Phys.Measurement.sing x y ΦX, ΦX⟫_ℂ).re| ≤
          ‖∑ ω : ι, ⟪HubbardCoexistence.Phys.Measurement.sing x y
              (HubbardCoexistence.Phys.Measurement.meas A ω ΦX),
              HubbardCoexistence.Phys.Measurement.meas A ω ΦX⟫_ℂ -
            ⟪HubbardCoexistence.Phys.Measurement.sing x y ΦX, ΦX⟫_ℂ‖ := by
        rw [← hre fun ω => ⟪HubbardCoexistence.Phys.Measurement.sing x y
              (HubbardCoexistence.Phys.Measurement.meas A ω ΦX),
              HubbardCoexistence.Phys.Measurement.meas A ω ΦX⟫_ℂ]
        exact Complex.abs_re_le_norm _
      refine hre_le.trans ?_
      have hTcard : (({x, y} : Finset (Site d.toNat L)).card : ℝ) ≤ 2 := by
        exact_mod_cast (Finset.card_le_two (a := x) (b := y))
      have hK : (0 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * (1 / (2 * (d.toNat : ℝ) * (l : ℝ) ^ d.toNat)) := by
        positivity
      refine (HubbardCoexistence.Phys.PhaseMeasure.norm_sum_inner_meas_sub_le (N := q + 1) hN2 hsa
        (HubbardCoexistence.Phys.Measurement.norm_sing_le x y)
        (ε := 2 * (({x, y} : Finset (Site d.toNat L)).card : ℝ) *
          (((2 * d.toNat : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) *
            (1 / (2 * (d.toNat : ℝ) * (l : ℝ) ^ d.toNat)))))
        (fun a => ?_) ΦX).trans ?_
      · refine ⟨HubbardCoexistence.Phys.Measurement.exOp
            (HubbardCoexistence.Phys.PhaseMeasure.awayWt ({x, y} : Finset (Site d.toNat L))
              (HubbardCoexistence.Phys.PhaseMeasure.genWt l a)),
          HubbardCoexistence.Phys.Measurement.exOp_selfAdjoint _,
          sing_comm_away x y (HubbardCoexistence.Phys.PhaseMeasure.genWt l a), ?_⟩
        rw [hA, HubbardCoexistence.Phys.PhaseMeasure.gen_eq]
        exact HubbardCoexistence.Phys.PhaseMeasure.norm_sub_away_le (torusGraph d.toNat L)
          (HubbardCoexistence.Phys.torus_degLe d.toNat L) hK
          (HubbardCoexistence.Phys.PhaseMeasure.genWt_nonneg a)
          (HubbardCoexistence.Phys.PhaseMeasure.genWt_le hd1 hl hlL a)
          (HubbardCoexistence.Phys.PhaseMeasure.genWt_zero a) _
      · rw [hΦX_norm]
        refine mul_le_mul_of_nonneg_right ?_ (by rw [← hΦX_norm]; positivity)
        calc 2 * (2 * (({x, y} : Finset (Site d.toNat L)).card : ℝ) *
              (((2 * d.toNat : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) *
                (1 / (2 * (d.toNat : ℝ) * (l : ℝ) ^ d.toNat)))))
            = 4 * (({x, y} : Finset (Site d.toNat L)).card : ℝ) *
                ((q + 1 : ℕ) : ℝ) / (l : ℝ) ^ d.toNat := by
              push_cast; field_simp; ring
          _ ≤ 4 * 2 * (2 * (q : ℝ)) / (l : ℝ) ^ d.toNat := by gcongr
          _ = 16 * (q : ℝ) / (l : ℝ) ^ d.toNat := by ring
          _ ≤ C * (q : ℝ) / (l : ℝ) ^ d.toNat := by gcongr; linarith
  -- 4. Kinetic energy upper bound.
  · simp_rw [hw_stateExpect (torusKOp d L h)]
    have hK_eq_s : ∀ s, stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (fromAmp g (Φs s))) =
        HubbardCoexistence.Phys.kin (HubbardCoexistence.Phys.stdSign _) (torusGraph d.toNat L)
          (fun η => Φs s η) := fun s => hK_fromAmp (Φs s) (hΦs_supp s)
    simp_rw [hK_eq_s, hKψ_eq]
    rw [hre fun ω => HubbardCoexistence.Phys.kin (HubbardCoexistence.Phys.stdSign _)
          (torusGraph d.toNat L) (fun η => HubbardCoexistence.Phys.Measurement.meas A ω Φ η)]
    refine (HubbardCoexistence.Phys.PhaseMeasure.sum_kin_meas (s := HubbardCoexistence.Phys.stdSign _)
      (HubbardCoexistence.Phys.torus_degLe d.toNat L) hN2
      (HubbardCoexistence.Phys.PhaseMeasure.torWt d.toNat L l)
      (δ := 8 * ((q + 1 : ℕ) : ℝ) / (l : ℝ) ^ d.toNat) (by positivity)
      (fun a x y => HubbardCoexistence.Phys.PhaseMeasure.gen_transport_le hd1 hl hlL a x y)
      hΦsupp).trans ?_
    refine pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ?_) 2
    have he : (((2 * d.toNat : ℕ) : ℝ) / 2 * ((h : ℝ) * ‖Φ‖ ^ 2)) = (d.toNat : ℝ) * (h : ℝ) := by
      rw [hΦnorm_sq]; push_cast; ring
    have hsq : Real.sqrt (d.toNat : ℝ) ≤ (d.toNat : ℝ) := by
      rw [Real.sqrt_le_left hd0.le]; nlinarith
    rw [he, Real.sqrt_mul hd0.le]
    calc 8 * ((q + 1 : ℕ) : ℝ) / (l : ℝ) ^ d.toNat * (Real.sqrt (d.toNat : ℝ) * Real.sqrt (h : ℝ))
        ≤ 8 * (2 * (q : ℝ)) / (l : ℝ) ^ d.toNat * ((d.toNat : ℝ) * Real.sqrt (h : ℝ)) := by gcongr
      _ = 16 * (d.toNat : ℝ) * (q : ℝ) / (l : ℝ) ^ d.toNat * Real.sqrt (h : ℝ) := by ring
      _ ≤ C * (q : ℝ) / (l : ℝ) ^ d.toNat * Real.sqrt (h : ℝ) := by gcongr; linarith
  -- 5. Nonnegativity of `emptyOp` expectations.
  · intro s x
    exact stateExpect_emptyOp_pureOp_nonneg x (ψs s)
  -- 6. Leakage of vacancies outside `Ωs s`.
  · have hleak_tot :
        ∑ s, ∑ x : Site d.toNat L,
          HubbardCoexistence.Phys.vacProb x (fun η => Φs s η) *
            r s (HubbardCoexistence.Phys.torCell l x) ≤
        C * (l : ℝ) ^ 2 * stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp ψ) +
          C / (q : ℝ) * (h : ℝ) := by
      rw [hKψ_eq, hre fun ω => ∑ x : Site d.toNat L,
            HubbardCoexistence.Phys.vacProb x
              (fun η => HubbardCoexistence.Phys.Measurement.meas A ω Φ η) *
              ((d.toNat : ℝ) * HubbardCoexistence.Phys.Measurement.readAngle
                (ω (HubbardCoexistence.Phys.torCell l x))),
          Finset.sum_comm]
      have h1 : ∀ x : Site d.toNat L,
          ∑ ω : ι, HubbardCoexistence.Phys.vacProb x
              (fun η => HubbardCoexistence.Phys.Measurement.meas A ω Φ η) *
              ((d.toNat : ℝ) * HubbardCoexistence.Phys.Measurement.readAngle
                (ω (HubbardCoexistence.Phys.torCell l x))) ≤
          (d.toNat : ℝ) * (⟪HubbardCoexistence.Phys.Measurement.vac x Φ,
              A (HubbardCoexistence.Phys.torCell l x)
                (HubbardCoexistence.Phys.Measurement.vac x Φ)⟫_ℂ).re +
            C / (q : ℝ) * ‖HubbardCoexistence.Phys.Measurement.vac x Φ‖ ^ 2 := by
        intro x
        have he : ∀ ω : ι,
            HubbardCoexistence.Phys.vacProb x
              (fun η => HubbardCoexistence.Phys.Measurement.meas A ω Φ η) *
              ((d.toNat : ℝ) * HubbardCoexistence.Phys.Measurement.readAngle
                (ω (HubbardCoexistence.Phys.torCell l x))) =
            (d.toNat : ℝ) * (HubbardCoexistence.Phys.Measurement.readAngle
                (ω (HubbardCoexistence.Phys.torCell l x)) *
              ‖HubbardCoexistence.Phys.Measurement.meas A ω
                (HubbardCoexistence.Phys.Measurement.vac x Φ)‖ ^ 2) := by
          intro ω
          rw [HubbardCoexistence.Phys.PhaseMeasure.vacProb_eq,
              HubbardCoexistence.Phys.Measurement.commute_meas (hvA x)]; ring
        simp_rw [he]
        rw [← Finset.mul_sum]
        have h2 := (abs_le.mp (HubbardCoexistence.Phys.Measurement.reading_mean (N := q + 1) hN2
          hsa hcm (HubbardCoexistence.Phys.torCell l x)
          (HubbardCoexistence.Phys.PhaseMeasure.torOp_nonneg _)
          (HubbardCoexistence.Phys.PhaseMeasure.torOp_le_one _)
          (HubbardCoexistence.Phys.Measurement.vac x Φ))).2
        have h3 := mul_le_mul_of_nonneg_left h2 hd0.le
        have h4 := mul_le_mul_of_nonneg_right h13 (sq_nonneg ‖HubbardCoexistence.Phys.Measurement.vac x Φ‖)
        linarith
      refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum (s := Finset.univ) (a := C / (q : ℝ)),
          HubbardCoexistence.Phys.PhaseMeasure.sum_vac_card hΦsupp, hΦnorm_sq, mul_one]
      refine add_le_add ((hleak L l (HubbardCoexistence.Phys.stdSign _) Φ hl h100l).trans ?_) le_rfl
      have hk : 0 ≤ HubbardCoexistence.Phys.kin (HubbardCoexistence.Phys.stdSign _)
          (torusGraph d.toNat L) (fun η => Φ η) :=
        HubbardCoexistence.Phys.Split.kin_nonneg _ _
      gcongr
      linarith
    have hmarkov :
        ∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) ≤
        (2 / η₁) * ∑ s, ∑ x : Site d.toNat L,
          HubbardCoexistence.Phys.vacProb x (fun η => Φs s η) *
            r s (HubbardCoexistence.Phys.torCell l x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      calc ∑ x ∈ (Ωs s)ᶜ, w s * stateExpect (emptyOp x) (ρs s)
          = ∑ x ∈ (Ωs s)ᶜ, HubbardCoexistence.Phys.vacProb x (fun η => Φs s η) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [hw_stateExpect (emptyOp x) s, emptyOp_pureOp_fromAmp hg.sq_one]
        _ ≤ ∑ x ∈ (Ωs s)ᶜ,
              (2 / η₁) * (HubbardCoexistence.Phys.vacProb x (fun η => Φs s η) *
                r s (HubbardCoexistence.Phys.torCell l x)) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hge : η₁ / 2 ≤ r s (HubbardCoexistence.Phys.torCell l x) := by
              have hnot : ¬(r s (HubbardCoexistence.Phys.torCell l x) < η₁ / 2) := by
                simpa [Ωs] using hx
              exact not_lt.mp hnot
            have h1le : 1 ≤ (2 / η₁) * r s (HubbardCoexistence.Phys.torCell l x) := by
              have hmul := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ 2 / η₁)
              have heq : (2 / η₁) * (η₁ / 2) = 1 := by field_simp [hη₁.ne']
              linarith
            have hvp : 0 ≤ HubbardCoexistence.Phys.vacProb x (fun η => Φs s η) :=
              HubbardCoexistence.Phys.Split.vacProb_nonneg _ _
            have hmul := mul_le_mul_of_nonneg_left h1le hvp
            linarith
        _ ≤ ∑ x : Site d.toNat L,
              (2 / η₁) * (HubbardCoexistence.Phys.vacProb x (fun η => Φs s η) *
                r s (HubbardCoexistence.Phys.torCell l x)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => ?_
            have hvp : 0 ≤ HubbardCoexistence.Phys.vacProb x (fun η => Φs s η) :=
              HubbardCoexistence.Phys.Split.vacProb_nonneg _ _
            have hr0 : 0 ≤ r s (HubbardCoexistence.Phys.torCell l x) :=
              mul_nonneg hd0.le (HubbardCoexistence.Phys.Measurement.readAngle_nonneg _)
            positivity
    exact hmarkov.trans (mul_le_mul_of_nonneg_left hleak_tot (by positivity))
  -- 7. Exchange energy upper bound in terms of `∑ s, w s * |Ωs s|`.
  · rw [← hfrom_Φ, hEx_fromAmp Φ]
    have hsum_cells := (Hsum L l (fun η => Φ η) hL3 hl hlL).2
    rw [hΦnsq, mul_one, ← hN_eq] at hsum_cells
    have hcell_eq : ∀ (i : Fin d.toNat → Fin (L + 1))
        (χ : HubbardCoexistence.Phys.Measurement.Amp (Site d.toNat L)),
        HubbardCoexistence.Phys.cellSinglets l i (fun η => χ η) =
          (d.toNat : ℝ) * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) *
            (⟪χ, A i χ⟫_ℂ).re :=
      fun i χ => HubbardCoexistence.Phys.PhaseMeasure.cellSinglets_eq hd1 i χ
    have hcell_pres : ∀ i,
        HubbardCoexistence.Phys.cellSinglets l i (fun η => Φ η) =
        ∑ s, HubbardCoexistence.Phys.cellSinglets l i (fun η => Φs s η) := by
      intro i
      symm
      rw [hre fun ω => HubbardCoexistence.Phys.cellSinglets l i
            (fun η => HubbardCoexistence.Phys.Measurement.meas A ω Φ η)]
      have h1 := congrArg Complex.re
        (HubbardCoexistence.Phys.PhaseMeasure.sum_inner_meas_comm (N := q + 1) hN2 hsa (hcm i) Φ)
      rw [Complex.re_sum] at h1
      have h2 : ∀ χ : HubbardCoexistence.Phys.Measurement.Amp (Site d.toNat L),
          (⟪A i χ, χ⟫_ℂ).re = (⟪χ, A i χ⟫_ℂ).re := fun χ => by
        rw [← inner_conj_symm, Complex.conj_re]
      simp_rw [h2] at h1
      simp_rw [hcell_eq]
      rw [← Finset.mul_sum, h1]
    have hcell_err : ∀ i,
        ∑ s, |HubbardCoexistence.Phys.cellSinglets l i (fun η => Φs s η) -
            r s i * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) * w s| ≤
          C / (q : ℝ) * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) := by
      intro i
      have h1 := HubbardCoexistence.Phys.PhaseMeasure.sum_expect_err (N := q + 1) hN2 hsa hcm i
        (HubbardCoexistence.Phys.PhaseMeasure.torOp_nonneg i)
        (HubbardCoexistence.Phys.PhaseMeasure.torOp_le_one i) Φ
      rw [hΦnorm_sq, mul_one] at h1
      rw [hre fun ω => |HubbardCoexistence.Phys.cellSinglets l i
            (fun η => HubbardCoexistence.Phys.Measurement.meas A ω Φ η) -
            (d.toNat : ℝ) * HubbardCoexistence.Phys.Measurement.readAngle (ω i) *
              (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) *
              ‖HubbardCoexistence.Phys.Measurement.meas A ω Φ‖ ^ 2|]
      have h2 : ∀ ω : ι,
          |HubbardCoexistence.Phys.cellSinglets l i
            (fun η => HubbardCoexistence.Phys.Measurement.meas A ω Φ η) -
            (d.toNat : ℝ) * HubbardCoexistence.Phys.Measurement.readAngle (ω i) *
              (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) *
              ‖HubbardCoexistence.Phys.Measurement.meas A ω Φ‖ ^ 2| =
          (d.toNat : ℝ) * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) *
            |(⟪HubbardCoexistence.Phys.Measurement.meas A ω Φ,
                A i (HubbardCoexistence.Phys.Measurement.meas A ω Φ)⟫_ℂ).re -
              HubbardCoexistence.Phys.Measurement.readAngle (ω i) *
                ‖HubbardCoexistence.Phys.Measurement.meas A ω Φ‖ ^ 2| := by
        intro ω
        rw [hcell_eq, ← abs_of_nonneg (by positivity :
              (0 : ℝ) ≤ (d.toNat : ℝ) * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ)),
            ← abs_mul, abs_of_nonneg (by positivity :
              (0 : ℝ) ≤ (d.toNat : ℝ) * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ))]
        congr 1; ring
      simp_rw [h2]
      rw [← Finset.mul_sum]
      calc _ ≤ (d.toNat : ℝ) * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) *
              (13 / ((q + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((d.toNat : ℝ) * (13 / ((q + 1 : ℕ) : ℝ))) *
              (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) := by ring
        _ ≤ (C / (q : ℝ)) * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) :=
            mul_le_mul_of_nonneg_right h13 (by positivity)
    exact exchange_bound_of_cells hL3 hl hlL hq0 hη₁ hCcell (by linarith) Φ Φs r hΦnsq hw1
      (fun i φ => Hcell L l i φ hL3 hl hlL) hsum_cells hcell_pres hcell_err

/-- Finite-volume block singlet measurement on a projected `h`-hole density operator `ρ`,
including conditional-on-hole-configuration spin-dot stability. -/
theorem cell_exchange_deficit_lower_bound_cond (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L l q h : ℕ) [NeZero L] (η₁ : ℝ)
        (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
        IsEvenTorusSize L → 1 ≤ l → 100 * l ≤ L → 1 ≤ q →
        1 ≤ h → h ≤ torusSites d L →
        0 < η₁ → η₁ < exchangeDensity d.toNat →
        ρ.IsPositive → LinearMap.trace ℂ (Fock (Site d.toNat L × Fin 2)) ρ = 1 →
        LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
          electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) →
        0 ≤ stateExpect (torusKOp d L h) ρ ∧
        ∃ (M : ℕ) (w : Fin M → ℝ)
          (ρs : Fin M → Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
          (Ωs : Fin M → Finset (Site d.toNat L)),
          (∀ s, 0 ≤ w s) ∧ (∑ s, w s = 1) ∧
          (∀ s, (ρs s).IsPositive ∧ LinearMap.trace ℂ _ (ρs s) = 1 ∧
            LinearMap.range (ρs s) ≤ projectedSpace (Site d.toNat L) ⊓
              electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) ∧
          (∀ X : Finset (Site d.toNat L), holeSetProb ρ X = ∑ s, w s * holeSetProb (ρs s) X) ∧
          (∀ x y : Site d.toNat L,
            |stateExpect (spinDotOp x y) ρ - ∑ s, w s * stateExpect (spinDotOp x y) (ρs s)| ≤
              C * (q : ℝ) / (l : ℝ) ^ d.toNat) ∧
          (∀ (X : Finset (Site d.toNat L)) (x y : Site d.toNat L),
            |stateExpect (holeSetProj X * spinDotOp x y * holeSetProj X) ρ -
              ∑ s, w s * stateExpect (holeSetProj X * spinDotOp x y * holeSetProj X) (ρs s)| ≤
              (C * (q : ℝ) / (l : ℝ) ^ d.toNat) * holeSetProb ρ X) ∧
          (∑ s, w s * stateExpect (torusKOp d L h) (ρs s) ≤
            (Real.sqrt (stateExpect (torusKOp d L h) ρ) +
              C * (q : ℝ) / (l : ℝ) ^ d.toNat * Real.sqrt (h : ℝ)) ^ 2) ∧
          (∀ s x, 0 ≤ stateExpect (emptyOp x) (ρs s)) ∧
          (∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) ≤
            (2 / η₁) * (C * (l : ℝ) ^ 2 * stateExpect (torusKOp d L h) ρ + C / (q : ℝ) * (h : ℝ))) ∧
          (stateExpect (exchangeOp (torusGraph d.toNat L)) ρ ≤
            exchangeDensity d.toNat * (torusSites d L : ℝ) -
              (exchangeDensity d.toNat - η₁) * ∑ s, w s * ((Ωs s).card : ℝ) +
              C * (torusSites d L : ℝ) * (1 / (l : ℝ) + 1 / (q : ℝ))) := by
  obtain ⟨C, hCpos, hpure⟩ := pure_torus_measurement d
  refine ⟨C, hCpos, fun L l q h _ η₁ ρ hL hl h100l hq hh1 hhN hη₁ hη₁a hpos htr hrange => ?_⟩
  obtain ⟨k, p, ψ, hp0, hp1, hψ, hρeq⟩ := density_spectral_decomp hpos htr hrange
  have hstep : ∀ a : Fin k,
      0 ≤ stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)) ∧
      ∃ (M : ℕ) (w : Fin M → ℝ)
        (ρs : Fin M → Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
        (Ωs : Fin M → Finset (Site d.toNat L)),
        (∀ s, 0 ≤ w s) ∧ (∑ s, w s = 1) ∧
        (∀ s, (ρs s).IsPositive ∧ LinearMap.trace ℂ _ (ρs s) = 1 ∧
          LinearMap.range (ρs s) ≤ projectedSpace (Site d.toNat L) ⊓
            electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) ∧
        (∀ X : Finset (Site d.toNat L),
          holeSetProb (HubbardCoexistence.Phys.pureOp (ψ a)) X = ∑ s, w s * holeSetProb (ρs s) X) ∧
        (∀ x y : Site d.toNat L,
          |stateExpect (spinDotOp x y) (HubbardCoexistence.Phys.pureOp (ψ a)) -
            ∑ s, w s * stateExpect (spinDotOp x y) (ρs s)| ≤
            C * (q : ℝ) / (l : ℝ) ^ d.toNat) ∧
        (∀ (X : Finset (Site d.toNat L)) (x y : Site d.toNat L),
          |stateExpect (holeSetProj X * spinDotOp x y * holeSetProj X)
              (HubbardCoexistence.Phys.pureOp (ψ a)) -
            ∑ s, w s * stateExpect (holeSetProj X * spinDotOp x y * holeSetProj X) (ρs s)| ≤
            (C * (q : ℝ) / (l : ℝ) ^ d.toNat) *
              holeSetProb (HubbardCoexistence.Phys.pureOp (ψ a)) X) ∧
        (∑ s, w s * stateExpect (torusKOp d L h) (ρs s) ≤
          (Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a))) +
            C * (q : ℝ) / (l : ℝ) ^ d.toNat * Real.sqrt (h : ℝ)) ^ 2) ∧
        (∀ s x, 0 ≤ stateExpect (emptyOp x) (ρs s)) ∧
        (∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) ≤
          (2 / η₁) * (C * (l : ℝ) ^ 2 *
            stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)) +
            C / (q : ℝ) * (h : ℝ))) ∧
        (stateExpect (exchangeOp (torusGraph d.toNat L)) (HubbardCoexistence.Phys.pureOp (ψ a)) ≤
          exchangeDensity d.toNat * (torusSites d L : ℝ) -
            (exchangeDensity d.toNat - η₁) * ∑ s, w s * ((Ωs s).card : ℝ) +
            C * (torusSites d L : ℝ) * (1 / (l : ℝ) + 1 / (q : ℝ))) :=
    fun a => hpure L l q h η₁ (ψ a) hL hl h100l hq hh1 hhN hη₁ hη₁a (hψ a).1 (hψ a).2
  let M_a : Fin k → ℕ := fun a => (hstep a).2.choose
  let w_a : ∀ a : Fin k, Fin (M_a a) → ℝ := fun a => (hstep a).2.choose_spec.choose
  let ρs_a : ∀ a : Fin k, Fin (M_a a) → Module.End ℂ (Fock (Site d.toNat L × Fin 2)) :=
    fun a => (hstep a).2.choose_spec.choose_spec.choose
  let Ωs_a : ∀ a : Fin k, Fin (M_a a) → Finset (Site d.toNat L) :=
    fun a => (hstep a).2.choose_spec.choose_spec.choose_spec.choose
  have hspec : ∀ a : Fin k,
      (∀ s, 0 ≤ w_a a s) ∧ (∑ s, w_a a s = 1) ∧
      (∀ s, (ρs_a a s).IsPositive ∧ LinearMap.trace ℂ _ (ρs_a a s) = 1 ∧
        LinearMap.range (ρs_a a s) ≤ projectedSpace (Site d.toNat L) ⊓
          electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) ∧
      (∀ X : Finset (Site d.toNat L),
        holeSetProb (HubbardCoexistence.Phys.pureOp (ψ a)) X = ∑ s, w_a a s * holeSetProb (ρs_a a s) X) ∧
      (∀ x y : Site d.toNat L,
        |stateExpect (spinDotOp x y) (HubbardCoexistence.Phys.pureOp (ψ a)) -
          ∑ s, w_a a s * stateExpect (spinDotOp x y) (ρs_a a s)| ≤
          C * (q : ℝ) / (l : ℝ) ^ d.toNat) ∧
      (∀ (X : Finset (Site d.toNat L)) (x y : Site d.toNat L),
        |stateExpect (holeSetProj X * spinDotOp x y * holeSetProj X)
            (HubbardCoexistence.Phys.pureOp (ψ a)) -
          ∑ s, w_a a s * stateExpect (holeSetProj X * spinDotOp x y * holeSetProj X) (ρs_a a s)| ≤
          (C * (q : ℝ) / (l : ℝ) ^ d.toNat) *
            holeSetProb (HubbardCoexistence.Phys.pureOp (ψ a)) X) ∧
      (∑ s, w_a a s * stateExpect (torusKOp d L h) (ρs_a a s) ≤
        (Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a))) +
          C * (q : ℝ) / (l : ℝ) ^ d.toNat * Real.sqrt (h : ℝ)) ^ 2) ∧
      (∀ s x, 0 ≤ stateExpect (emptyOp x) (ρs_a a s)) ∧
      (∑ s, w_a a s * ∑ x ∈ (Ωs_a a s)ᶜ, stateExpect (emptyOp x) (ρs_a a s) ≤
        (2 / η₁) * (C * (l : ℝ) ^ 2 *
          stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)) +
          C / (q : ℝ) * (h : ℝ))) ∧
      (stateExpect (exchangeOp (torusGraph d.toNat L)) (HubbardCoexistence.Phys.pureOp (ψ a)) ≤
        exchangeDensity d.toNat * (torusSites d L : ℝ) -
          (exchangeDensity d.toNat - η₁) * ∑ s, w_a a s * ((Ωs_a a s).card : ℝ) +
          C * (torusSites d L : ℝ) * (1 / (l : ℝ) + 1 / (q : ℝ))) :=
    fun a => (hstep a).2.choose_spec.choose_spec.choose_spec.choose_spec
  have hKρ_eq : stateExpect (torusKOp d L h) ρ =
      ∑ a : Fin k, p a * stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)) := by
    rw [hρeq, stateExpect_sum_real_smul]
  have hKρ0 : 0 ≤ stateExpect (torusKOp d L h) ρ := by
    rw [hKρ_eq]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (hp0 a) (hstep a).1
  refine ⟨hKρ0, ?_⟩
  let ι := Σ a : Fin k, Fin (M_a a)
  let M_tot := Fintype.card ι
  let e : Fin M_tot ≃ ι := (Fintype.equivFin ι).symm
  let W : Fin M_tot → ℝ := fun s => p (e s).1 * w_a (e s).1 (e s).2
  let R : Fin M_tot → Module.End ℂ (Fock (Site d.toNat L × Fin 2)) :=
    fun s => ρs_a (e s).1 (e s).2
  let O : Fin M_tot → Finset (Site d.toNat L) := fun s => Ωs_a (e s).1 (e s).2
  have hsum_e : ∀ g : (a : Fin k) → Fin (M_a a) → ℝ,
      ∑ s : Fin M_tot, g (e s).1 (e s).2 = ∑ a : Fin k, ∑ t : Fin (M_a a), g a t := by
    intro g
    rw [Equiv.sum_comp e (fun z : ι => g z.1 z.2), Fintype.sum_sigma]
  refine ⟨M_tot, W, R, O, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    exact mul_nonneg (hp0 (e s).1) ((hspec (e s).1).1 (e s).2)
  · rw [hsum_e (fun a t => p a * w_a a t)]
    have h1 : ∀ a : Fin k, ∑ t : Fin (M_a a), p a * w_a a t = p a := fun a => by
      rw [← Finset.mul_sum, (hspec a).2.1, mul_one]
    simp_rw [h1]
    exact hp1
  · intro s
    exact (hspec (e s).1).2.2.1 (e s).2
  · intro X
    rw [hρeq, holeSetProb_sum_real_smul,
        hsum_e (fun a t => (p a * w_a a t) * holeSetProb (ρs_a a t) X)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [(hspec a).2.2.2.1 X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  · intro x y
    rw [hρeq, stateExpect_sum_real_smul,
        hsum_e (fun a t => (p a * w_a a t) * stateExpect (spinDotOp x y) (ρs_a a t))]
    have hdiff :
        ∑ a : Fin k, p a * stateExpect (spinDotOp x y) (HubbardCoexistence.Phys.pureOp (ψ a)) -
          ∑ a : Fin k, ∑ t : Fin (M_a a), (p a * w_a a t) * stateExpect (spinDotOp x y) (ρs_a a t) =
        ∑ a : Fin k, p a * (stateExpect (spinDotOp x y) (HubbardCoexistence.Phys.pureOp (ψ a)) -
          ∑ t : Fin (M_a a), w_a a t * stateExpect (spinDotOp x y) (ρs_a a t)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hdiff]
    calc |∑ a : Fin k, p a * (stateExpect (spinDotOp x y) (HubbardCoexistence.Phys.pureOp (ψ a)) -
            ∑ t : Fin (M_a a), w_a a t * stateExpect (spinDotOp x y) (ρs_a a t))|
        ≤ ∑ a : Fin k, |p a * (stateExpect (spinDotOp x y) (HubbardCoexistence.Phys.pureOp (ψ a)) -
            ∑ t : Fin (M_a a), w_a a t * stateExpect (spinDotOp x y) (ρs_a a t))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : Fin k, p a * |stateExpect (spinDotOp x y) (HubbardCoexistence.Phys.pureOp (ψ a)) -
            ∑ t : Fin (M_a a), w_a a t * stateExpect (spinDotOp x y) (ρs_a a t)| := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [abs_mul, abs_of_nonneg (hp0 a)]
      _ ≤ ∑ a : Fin k, p a * (C * (q : ℝ) / (l : ℝ) ^ d.toNat) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ((hspec a).2.2.2.2.1 x y) (hp0 a)
      _ = C * (q : ℝ) / (l : ℝ) ^ d.toNat := by
          rw [← Finset.sum_mul, hp1, one_mul]
  · intro X x y
    let B := holeSetProj X * spinDotOp x y * holeSetProj X
    change |stateExpect B ρ - ∑ s : Fin M_tot, W s * stateExpect B (R s)| ≤ _
    rw [hρeq, stateExpect_sum_real_smul, holeSetProb_sum_real_smul,
        hsum_e (fun a t => (p a * w_a a t) * stateExpect B (ρs_a a t))]
    have hdiff :
        ∑ a : Fin k, p a * stateExpect B (HubbardCoexistence.Phys.pureOp (ψ a)) -
          ∑ a : Fin k, ∑ t : Fin (M_a a), (p a * w_a a t) * stateExpect B (ρs_a a t) =
        ∑ a : Fin k, p a * (stateExpect B (HubbardCoexistence.Phys.pureOp (ψ a)) -
          ∑ t : Fin (M_a a), w_a a t * stateExpect B (ρs_a a t)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hdiff]
    calc |∑ a : Fin k, p a * (stateExpect B (HubbardCoexistence.Phys.pureOp (ψ a)) -
            ∑ t : Fin (M_a a), w_a a t * stateExpect B (ρs_a a t))|
        ≤ ∑ a : Fin k, |p a * (stateExpect B (HubbardCoexistence.Phys.pureOp (ψ a)) -
            ∑ t : Fin (M_a a), w_a a t * stateExpect B (ρs_a a t))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : Fin k, p a * |stateExpect B (HubbardCoexistence.Phys.pureOp (ψ a)) -
            ∑ t : Fin (M_a a), w_a a t * stateExpect B (ρs_a a t)| := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [abs_mul, abs_of_nonneg (hp0 a)]
      _ ≤ ∑ a : Fin k, p a * ((C * (q : ℝ) / (l : ℝ) ^ d.toNat) *
            holeSetProb (HubbardCoexistence.Phys.pureOp (ψ a)) X) :=
          Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left ((hspec a).2.2.2.2.2.1 X x y) (hp0 a)
      _ = (C * (q : ℝ) / (l : ℝ) ^ d.toNat) *
            ∑ a : Fin k, p a * holeSetProb (HubbardCoexistence.Phys.pureOp (ψ a)) X := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
  · let B : ℝ := C * (q : ℝ) / (l : ℝ) ^ d.toNat * Real.sqrt (h : ℝ)
    have hB0 : 0 ≤ B := by positivity
    rw [hsum_e (fun a t => (p a * w_a a t) * stateExpect (torusKOp d L h) (ρs_a a t))]
    have h1 :
        ∑ a : Fin k, ∑ t : Fin (M_a a), (p a * w_a a t) * stateExpect (torusKOp d L h) (ρs_a a t) ≤
        ∑ a : Fin k, p a *
          (Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a))) + B) ^ 2 := by
      refine Finset.sum_le_sum fun a _ => ?_
      have heq : ∑ t : Fin (M_a a), (p a * w_a a t) * stateExpect (torusKOp d L h) (ρs_a a t) =
          p a * ∑ t : Fin (M_a a), w_a a t * stateExpect (torusKOp d L h) (ρs_a a t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (hspec a).2.2.2.2.2.2.1 (hp0 a)
    have h2 :
        ∑ a : Fin k, p a *
          (Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a))) + B) ^ 2 =
        stateExpect (torusKOp d L h) ρ +
          2 * B * (∑ a : Fin k, p a *
            Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)))) +
          B ^ 2 := by
      have hterm : ∀ a : Fin k,
          p a * (Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a))) + B) ^ 2 =
            p a * stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)) +
              2 * B * (p a *
                Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)))) +
              p a * B ^ 2 := by
        intro a
        have hsq := Real.sq_sqrt (hstep a).1
        calc p a * (Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a))) + B) ^ 2
            = p a * Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a))) ^ 2 +
                2 * B * (p a *
                  Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)))) +
                p a * B ^ 2 := by ring
          _ = p a * stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)) +
                2 * B * (p a *
                  Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)))) +
                p a * B ^ 2 := by rw [hsq]
      simp only [hterm, Finset.sum_add_distrib]
      rw [← Finset.mul_sum, ← Finset.sum_mul, hp1, one_mul, hKρ_eq]
    have hjensen :
        ∑ a : Fin k, p a *
          Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a))) ≤
        Real.sqrt (stateExpect (torusKOp d L h) ρ) := by
      rw [hKρ_eq]
      exact sum_mul_sqrt_le Finset.univ p
        (fun a => stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)))
        (fun a _ => hp0 a) hp1 (fun a _ => (hstep a).1)
    have h3 : (Real.sqrt (stateExpect (torusKOp d L h) ρ) + B) ^ 2 =
        stateExpect (torusKOp d L h) ρ + 2 * B * Real.sqrt (stateExpect (torusKOp d L h) ρ) + B ^ 2 := by
      have hsq := Real.sq_sqrt hKρ0
      nlinarith
    have h4 :
        2 * B * (∑ a : Fin k, p a *
          Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)))) ≤
        2 * B * Real.sqrt (stateExpect (torusKOp d L h) ρ) :=
      mul_le_mul_of_nonneg_left hjensen (by positivity)
    linarith only [h1, h2, h3, h4]
  · intro s x
    exact (hspec (e s).1).2.2.2.2.2.2.2.1 (e s).2 x
  · rw [hsum_e (fun a t => (p a * w_a a t) * ∑ x ∈ (Ωs_a a t)ᶜ, stateExpect (emptyOp x) (ρs_a a t))]
    have h1 :
        ∑ a : Fin k, ∑ t : Fin (M_a a), (p a * w_a a t) * ∑ x ∈ (Ωs_a a t)ᶜ, stateExpect (emptyOp x) (ρs_a a t) ≤
        ∑ a : Fin k, p a * ((2 / η₁) * (C * (l : ℝ) ^ 2 *
          stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)) + C / (q : ℝ) * (h : ℝ))) := by
      refine Finset.sum_le_sum fun a _ => ?_
      have heq : ∑ t : Fin (M_a a), (p a * w_a a t) * ∑ x ∈ (Ωs_a a t)ᶜ, stateExpect (emptyOp x) (ρs_a a t) =
          p a * ∑ t : Fin (M_a a), w_a a t * ∑ x ∈ (Ωs_a a t)ᶜ, stateExpect (emptyOp x) (ρs_a a t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (hspec a).2.2.2.2.2.2.2.2.1 (hp0 a)
    have h2 :
        ∑ a : Fin k, p a * ((2 / η₁) * (C * (l : ℝ) ^ 2 *
          stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)) + C / (q : ℝ) * (h : ℝ))) =
        (2 / η₁) * (C * (l : ℝ) ^ 2 * stateExpect (torusKOp d L h) ρ + C / (q : ℝ) * (h : ℝ)) := by
      have hterm : ∀ a : Fin k,
          p a * ((2 / η₁) * (C * (l : ℝ) ^ 2 *
            stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)) + C / (q : ℝ) * (h : ℝ))) =
          (2 / η₁) * (C * (l : ℝ) ^ 2) *
            (p a * stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a))) +
          p a * ((2 / η₁) * (C / (q : ℝ) * (h : ℝ))) := fun a => by ring
      simp only [hterm, Finset.sum_add_distrib]
      rw [← Finset.mul_sum, ← Finset.sum_mul, hp1, one_mul, ← hKρ_eq]
      ring
    linarith only [h1, h2]
  · rw [hρeq, stateExpect_sum_real_smul, hsum_e (fun a t => (p a * w_a a t) * ((Ωs_a a t).card : ℝ))]
    have h1 :
        ∑ a : Fin k, p a * stateExpect (exchangeOp (torusGraph d.toNat L)) (HubbardCoexistence.Phys.pureOp (ψ a)) ≤
        ∑ a : Fin k, p a * (exchangeDensity d.toNat * (torusSites d L : ℝ) -
          (exchangeDensity d.toNat - η₁) * ∑ t : Fin (M_a a), w_a a t * ((Ωs_a a t).card : ℝ) +
          C * (torusSites d L : ℝ) * (1 / (l : ℝ) + 1 / (q : ℝ))) :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hspec a).2.2.2.2.2.2.2.2.2 (hp0 a)
    have h2 :
        ∑ a : Fin k, p a * (exchangeDensity d.toNat * (torusSites d L : ℝ) -
          (exchangeDensity d.toNat - η₁) * ∑ t : Fin (M_a a), w_a a t * ((Ωs_a a t).card : ℝ) +
          C * (torusSites d L : ℝ) * (1 / (l : ℝ) + 1 / (q : ℝ))) =
        exchangeDensity d.toNat * (torusSites d L : ℝ) -
          (exchangeDensity d.toNat - η₁) *
            ∑ a : Fin k, ∑ t : Fin (M_a a), (p a * w_a a t) * ((Ωs_a a t).card : ℝ) +
          C * (torusSites d L : ℝ) * (1 / (l : ℝ) + 1 / (q : ℝ)) := by
      have hterm : ∀ a : Fin k,
          p a * (exchangeDensity d.toNat * (torusSites d L : ℝ) -
            (exchangeDensity d.toNat - η₁) * ∑ t : Fin (M_a a), w_a a t * ((Ωs_a a t).card : ℝ) +
            C * (torusSites d L : ℝ) * (1 / (l : ℝ) + 1 / (q : ℝ))) =
          p a * (exchangeDensity d.toNat * (torusSites d L : ℝ) +
            C * (torusSites d L : ℝ) * (1 / (l : ℝ) + 1 / (q : ℝ))) -
          (exchangeDensity d.toNat - η₁) *
            (∑ t : Fin (M_a a), (p a * w_a a t) * ((Ωs_a a t).card : ℝ)) := by
        intro a
        have hmul : p a * ∑ t : Fin (M_a a), w_a a t * ((Ωs_a a t).card : ℝ) =
            ∑ t : Fin (M_a a), (p a * w_a a t) * ((Ωs_a a t).card : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
        rw [mul_add, mul_sub, show p a * ((exchangeDensity d.toNat - η₁) *
              ∑ t : Fin (M_a a), w_a a t * ((Ωs_a a t).card : ℝ)) =
            (exchangeDensity d.toNat - η₁) *
              (p a * ∑ t : Fin (M_a a), w_a a t * ((Ωs_a a t).card : ℝ)) by ring, hmul]
        ring
      simp only [hterm, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hp1, one_mul]
      ring
    linarith only [h1, h2]

/-- Finite-volume block singlet measurement on a projected `h`-hole density operator `ρ`. -/
theorem cell_exchange_deficit_lower_bound (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L l q h : ℕ) [NeZero L] (η₁ : ℝ)
        (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
        IsEvenTorusSize L → 1 ≤ l → 100 * l ≤ L → 1 ≤ q →
        1 ≤ h → h ≤ torusSites d L →
        0 < η₁ → η₁ < exchangeDensity d.toNat →
        ρ.IsPositive → LinearMap.trace ℂ (Fock (Site d.toNat L × Fin 2)) ρ = 1 →
        LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
          electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) →
        0 ≤ stateExpect (torusKOp d L h) ρ ∧
        ∃ (M : ℕ) (w : Fin M → ℝ)
          (ρs : Fin M → Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
          (Ωs : Fin M → Finset (Site d.toNat L)),
          (∀ s, 0 ≤ w s) ∧ (∑ s, w s = 1) ∧
          (∀ s, (ρs s).IsPositive ∧ LinearMap.trace ℂ _ (ρs s) = 1 ∧
            LinearMap.range (ρs s) ≤ projectedSpace (Site d.toNat L) ⊓
              electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) ∧
          (∀ X : Finset (Site d.toNat L), holeSetProb ρ X = ∑ s, w s * holeSetProb (ρs s) X) ∧
          (∀ x y : Site d.toNat L,
            |stateExpect (spinDotOp x y) ρ - ∑ s, w s * stateExpect (spinDotOp x y) (ρs s)| ≤
              C * (q : ℝ) / (l : ℝ) ^ d.toNat) ∧
          (∑ s, w s * stateExpect (torusKOp d L h) (ρs s) ≤
            (Real.sqrt (stateExpect (torusKOp d L h) ρ) +
              C * (q : ℝ) / (l : ℝ) ^ d.toNat * Real.sqrt (h : ℝ)) ^ 2) ∧
          (∀ s x, 0 ≤ stateExpect (emptyOp x) (ρs s)) ∧
          (∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) ≤
            (2 / η₁) * (C * (l : ℝ) ^ 2 * stateExpect (torusKOp d L h) ρ + C / (q : ℝ) * (h : ℝ))) ∧
          (stateExpect (exchangeOp (torusGraph d.toNat L)) ρ ≤
            exchangeDensity d.toNat * (torusSites d L : ℝ) -
              (exchangeDensity d.toNat - η₁) * ∑ s, w s * ((Ωs s).card : ℝ) +
              C * (torusSites d L : ℝ) * (1 / (l : ℝ) + 1 / (q : ℝ))) := by
  obtain ⟨C, hCpos, hmeas⟩ := cell_exchange_deficit_lower_bound_cond d
  refine ⟨C, hCpos, fun L l q h _ η₁ ρ hL hl h100l hq hh1 hhN hη₁ hη₁a hpos htr hrange => ?_⟩
  obtain ⟨hK0, M, w, ρs, Ωs, hw0, hw1, hρs, hhole, hspin, _, hkin, hp0, hpout, hexch⟩ :=
    hmeas L l q h η₁ ρ hL hl h100l hq hh1 hhN hη₁ hη₁a hpos htr hrange
  exact ⟨hK0, M, w, ρs, Ωs, hw0, hw1, hρs, hhole, hspin, hkin, hp0, hpout, hexch⟩

/-- Converting the cell-exchange upper bound plus `F_0 + a N J ≤ C N J / L` into a doping-energy
lower bound for `stateDopingY`, including conditional-on-hole-configuration spin-dot stability. -/
theorem tJ_doping_lower_of_cell_meas_cond (d : Dim) :
    ∃ C_ex : ℝ, 0 < C_ex ∧
      ∀ (L l q h : ℕ) [NeZero L] (U τ : ℝ)
        (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
        IsEvenTorusSize L → 0 < U → 1 ≤ l → 100 * l ≤ L → 1 ≤ q →
        1 ≤ h → h ≤ torusSites d L →
        0 < τ → τ < exchangeDensity d.toNat →
        ρ.IsPositive → LinearMap.trace ℂ _ ρ = 1 →
        LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
          electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) →
        0 ≤ stateExpect (torusKOp d L h) ρ ∧
        ∃ (M : ℕ) (w : Fin M → ℝ)
          (ρs : Fin M → Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
          (Ωs : Fin M → Finset (Site d.toNat L)),
          (∀ s, 0 ≤ w s) ∧ (∑ s, w s = 1) ∧
          (∀ s, (ρs s).IsPositive ∧ LinearMap.trace ℂ _ (ρs s) = 1 ∧
            LinearMap.range (ρs s) ≤ projectedSpace (Site d.toNat L) ⊓
              electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) ∧
          (∀ X : Finset (Site d.toNat L), holeSetProb ρ X = ∑ s, w s * holeSetProb (ρs s) X) ∧
          (∀ x y : Site d.toNat L,
            |stateExpect (spinDotOp x y) ρ - ∑ s, w s * stateExpect (spinDotOp x y) (ρs s)| ≤
              C_ex * (q : ℝ) / (l : ℝ) ^ d.toNat) ∧
          (∀ (X : Finset (Site d.toNat L)) (x y : Site d.toNat L),
            |stateExpect (holeSetProj X * spinDotOp x y * holeSetProj X) ρ -
              ∑ s, w s * stateExpect (holeSetProj X * spinDotOp x y * holeSetProj X) (ρs s)| ≤
              (C_ex * (q : ℝ) / (l : ℝ) ^ d.toNat) * holeSetProb ρ X) ∧
          (∑ s, w s * stateExpect (torusKOp d L h) (ρs s) ≤
            (Real.sqrt (stateExpect (torusKOp d L h) ρ) +
              C_ex * (q : ℝ) / (l : ℝ) ^ d.toNat * Real.sqrt (h : ℝ)) ^ 2) ∧
          (∀ s x, 0 ≤ stateExpect (emptyOp x) (ρs s)) ∧
          (∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) ≤
            (2 / τ) * (C_ex * (l : ℝ) ^ 2 * stateExpect (torusKOp d L h) ρ +
              C_ex / (q : ℝ) * (h : ℝ))) ∧
          (stateExpect (torusKOp d L h) ρ +
              exchangeJ U * ((exchangeDensity d.toNat - τ) * ∑ s, w s * ((Ωs s).card : ℝ) -
                C_ex * (torusSites d L : ℝ) * (1 / (l : ℝ) + 1 / (q : ℝ))) ≤
            stateDopingY d L U h ρ) := by
  obtain ⟨C₁, hC₁, hmeas⟩ := cell_exchange_deficit_lower_bound_cond d
  obtain ⟨C₂, hC₂, hF0⟩ := torusF_zero_upper d
  refine ⟨C₁ + C₂, by positivity, fun L l q h _ U τ ρ hL hU hl h100l hq hh1 hhN hτ hτa hpos htr hrange => ?_⟩
  obtain ⟨hK0, M, w, ρs, Ωs, hw0, hw1, hρs, hhole, hspin, hcond, hkin, hp0, hpout, hexch⟩ :=
    hmeas L l q h τ ρ hL hl h100l hq hh1 hhN hτ hτa hpos htr hrange
  refine ⟨hK0, M, w, ρs, Ωs, hw0, hw1, hρs, hhole, ?_, ?_, ?_, hp0, ?_, ?_⟩
  · intro x y
    exact (hspin x y).trans (by gcongr; linarith)
  · intro X x y
    have hXnn : 0 ≤ holeSetProb ρ X := by
      unfold holeSetProb
      refine Finset.sum_nonneg fun S _ => ?_
      split_ifs
      · exact basisProb_nonneg hpos S
      · exact le_rfl
    exact (hcond X x y).trans (mul_le_mul_of_nonneg_right (by gcongr; linarith) hXnn)
  · refine hkin.trans ?_
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    gcongr; linarith
  · refine hpout.trans ?_
    gcongr <;> linarith
  · have hJpos : 0 < exchangeJ U := div_pos (by norm_num) hU
    have hF0_bd := hF0 L U hL hU
    have hY_eq : stateDopingY d L U h ρ =
        stateExpect (torusKOp d L h) ρ - exchangeJ U * stateExpect (exchangeOp (torusGraph d.toNat L)) ρ -
          torusF d L U 0 := by
      unfold stateDopingY
      rw [stateExpect_tJOp_eq d L (exchangeJ U) h htr]; ring
    have hl_le_L : (l : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : l ≤ L)
    have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hinv_L : (1 : ℝ) / (L : ℝ) ≤ 1 / (l : ℝ) := one_div_le_one_div_of_le hl_pos hl_le_L
    have hN_nn : (0 : ℝ) ≤ (torusSites d L : ℝ) := Nat.cast_nonneg _
    have hF0_bd' : -torusF d L U 0 ≥
        exchangeDensity d.toNat * ((torusSites d L : ℝ) * exchangeJ U) -
          C₂ * ((torusSites d L : ℝ) * exchangeJ U) * (1 / (l : ℝ)) := by
      have h1 : C₂ * ((torusSites d L : ℝ) * exchangeJ U) / (L : ℝ) ≤
          C₂ * ((torusSites d L : ℝ) * exchangeJ U) * (1 / (l : ℝ)) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hinv_L (by positivity)
      linarith
    have hex_mul := mul_le_mul_of_nonneg_left hexch hJpos.le
    have hq_nn : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
    have hC2_q : 0 ≤ C₂ * (torusSites d L : ℝ) * exchangeJ U * (1 / (q : ℝ)) := by positivity
    rw [hY_eq]
    nlinarith only [hF0_bd', hex_mul, hC2_q]

/-- Converting the cell-exchange upper bound plus `F_0 + a N J ≤ C N J / L` into a doping-energy
lower bound for `stateDopingY`. -/
theorem tJ_doping_lower_of_cell_meas (d : Dim) :
    ∃ C_ex : ℝ, 0 < C_ex ∧
      ∀ (L l q h : ℕ) [NeZero L] (U τ : ℝ)
        (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
        IsEvenTorusSize L → 0 < U → 1 ≤ l → 100 * l ≤ L → 1 ≤ q →
        1 ≤ h → h ≤ torusSites d L →
        0 < τ → τ < exchangeDensity d.toNat →
        ρ.IsPositive → LinearMap.trace ℂ _ ρ = 1 →
        LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
          electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) →
        0 ≤ stateExpect (torusKOp d L h) ρ ∧
        ∃ (M : ℕ) (w : Fin M → ℝ)
          (ρs : Fin M → Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
          (Ωs : Fin M → Finset (Site d.toNat L)),
          (∀ s, 0 ≤ w s) ∧ (∑ s, w s = 1) ∧
          (∀ s, (ρs s).IsPositive ∧ LinearMap.trace ℂ _ (ρs s) = 1 ∧
            LinearMap.range (ρs s) ≤ projectedSpace (Site d.toNat L) ⊓
              electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) ∧
          (∀ X : Finset (Site d.toNat L), holeSetProb ρ X = ∑ s, w s * holeSetProb (ρs s) X) ∧
          (∀ x y : Site d.toNat L,
            |stateExpect (spinDotOp x y) ρ - ∑ s, w s * stateExpect (spinDotOp x y) (ρs s)| ≤
              C_ex * (q : ℝ) / (l : ℝ) ^ d.toNat) ∧
          (∑ s, w s * stateExpect (torusKOp d L h) (ρs s) ≤
            (Real.sqrt (stateExpect (torusKOp d L h) ρ) +
              C_ex * (q : ℝ) / (l : ℝ) ^ d.toNat * Real.sqrt (h : ℝ)) ^ 2) ∧
          (∀ s x, 0 ≤ stateExpect (emptyOp x) (ρs s)) ∧
          (∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) ≤
            (2 / τ) * (C_ex * (l : ℝ) ^ 2 * stateExpect (torusKOp d L h) ρ +
              C_ex / (q : ℝ) * (h : ℝ))) ∧
          (stateExpect (torusKOp d L h) ρ +
              exchangeJ U * ((exchangeDensity d.toNat - τ) * ∑ s, w s * ((Ωs s).card : ℝ) -
                C_ex * (torusSites d L : ℝ) * (1 / (l : ℝ) + 1 / (q : ℝ))) ≤
            stateDopingY d L U h ρ) := by
  obtain ⟨C_ex, hC_ex, hdop⟩ := tJ_doping_lower_of_cell_meas_cond d
  refine ⟨C_ex, hC_ex, fun L l q h _ U τ ρ hL hU hl h100l hq hh1 hhN hτ hτa hpos htr hrange => ?_⟩
  obtain ⟨hK0, M, w, ρs, Ωs, hw0, hw1, hρs, hhole, hspin, _, hkin, hp0, hpout, hexch⟩ :=
    hdop L l q h U τ ρ hL hU hl h100l hq hh1 hhN hτ hτa hpos htr hrange
  exact ⟨hK0, M, w, ρs, Ωs, hw0, hw1, hρs, hhole, hspin, hkin, hp0, hpout, hexch⟩

/-- For any projected density operator `ρ` on an even torus, `⟨∑ P_{xy}⟩_ρ ≤ A(Λ)` (`D ≥ 0`). -/
theorem stateExpect_exchangeOp_le_undopedMax (d : Dim) (L : ℕ) [NeZero L]
    (hL : IsEvenTorusSize L)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
    (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1)
    (hsupp : LinearMap.range ρ ≤ projectedSpace (Site d.toNat L)) :
    stateExpect (exchangeOp (torusGraph d.toNat L)) ρ ≤ undopedMax (torusGraph d.toNat L) := by
  have hsym := hpos.1
  let n := Module.finrank ℂ (Fock (Site d.toNat L × Fin 2))
  let eb := hsym.eigenvectorBasis (hn := rfl)
  let ev := hsym.eigenvalues (hn := rfl)
  obtain ⟨g, hg1, hg2, hg3⟩ := HubbardCoexistence.Phys.vacancy_gauge (torusGraph d.toNat L)
    (HubbardCoexistence.Phys.torus_bipartite d.toNat L hL.2)
    (HubbardCoexistence.Phys.stdSign (Site d.toNat L × Fin 2))
    (HubbardCoexistence.Phys.stdSign (Site d.toNat L))
  have hg : HubbardCoexistence.Phys.IsVacancyGauge (torusGraph d.toNat L) g := ⟨hg1, hg2, hg3⟩
  have hEx_fromAmp : ∀ χ : HubbardCoexistence.Phys.Measurement.Amp (Site d.toNat L),
      stateExpect (exchangeOp (torusGraph d.toNat L)) (HubbardCoexistence.Phys.pureOp (fromAmp g χ)) =
        HubbardCoexistence.Phys.qf (HubbardCoexistence.Phys.exchangeMat (torusGraph d.toNat L))
          (fun η => χ η) := fun χ => by
    have h0 := tJOp_pureOp_fromAmp hg 0 χ
    have h1 := tJOp_pureOp_fromAmp hg 1 χ
    have hsub_op : exchangeOp (torusGraph d.toNat L) =
        tJOp (torusGraph d.toNat L) 0 - tJOp (torusGraph d.toNat L) 1 := by
      unfold tJOp exchangeOp; simp
    have hsub_qf : HubbardCoexistence.Phys.qf
        (HubbardCoexistence.Phys.tjMat (HubbardCoexistence.Phys.stdSign _) (torusGraph d.toNat L) 0)
        (fun η => χ η) -
      HubbardCoexistence.Phys.qf
        (HubbardCoexistence.Phys.tjMat (HubbardCoexistence.Phys.stdSign _) (torusGraph d.toNat L) 1)
        (fun η => χ η) =
      HubbardCoexistence.Phys.qf (HubbardCoexistence.Phys.exchangeMat (torusGraph d.toNat L))
        (fun η => χ η) := by
      unfold HubbardCoexistence.Phys.qf HubbardCoexistence.Phys.tjMat
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun η' _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun η _ => by ring
    rw [hsub_op, stateExpect_sub, h0, h1, hsub_qf]
  have hpure : ∀ ψ : Fock (Site d.toNat L × Fin 2),
      ψ ∈ projectedSpace (Site d.toNat L) → ‖ψ‖ = 1 →
      stateExpect (exchangeOp (torusGraph d.toNat L)) (HubbardCoexistence.Phys.pureOp ψ) ≤
        undopedMax (torusGraph d.toNat L) := fun ψ hψ hnorm => by
    let Φ := toAmp g ψ
    have hfrom : fromAmp g Φ = ψ := fromAmp_toAmp hg.sq_one hψ
    have hnsq : HubbardCoexistence.Phys.nsq (fun η => Φ η) = 1 := by
      have h1 := norm_fromAmp_sq hg.sq_one Φ
      rw [hfrom, hnorm, one_pow] at h1
      simpa [HubbardCoexistence.Phys.nsq, HubbardCoexistence.Phys.Measurement.norm_sq_eq] using h1.symm
    rw [← hfrom, hEx_fromAmp Φ]
    have hle := HubbardCoexistence.Phys.Measurement.qf_exchange_le_exMax_complex (torusGraph d.toNat L) (fun η => Φ η)
    rw [hnsq, mul_one] at hle
    exact hle.trans (exMax_le_undopedMax_torus d L hL)
  -- Spectral expansion of `stateExpect (exchangeOp _) ρ`
  have hev_nn : ∀ k : Fin n, 0 ≤ ev k := fun k => by
    have h1 := hpos.re_inner_nonneg_right (eb k)
    rw [hsym.apply_eigenvectorBasis, RCLike.ofReal_eq_complex_ofReal, inner_smul_right,
      inner_self_eq_norm_sq_to_K, eb.orthonormal.1 k] at h1
    simpa using h1
  have hev_sum : ∑ k : Fin n, ev k = 1 := by
    have h1 : (LinearMap.trace ℂ _ ρ).re = 1 := by rw [htr]; simp
    rw [LinearMap.trace_eq_matrix_trace ℂ eb.toBasis ρ, Matrix.trace, Complex.re_sum] at h1
    have hterm : ∀ k : Fin n,
        ((LinearMap.toMatrix eb.toBasis eb.toBasis ρ) k k).re = ev k := fun k => by
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, hsym.apply_eigenvectorBasis,
        RCLike.ofReal_eq_complex_ofReal, OrthonormalBasis.repr_apply_apply,
        inner_smul_right, inner_self_eq_norm_sq_to_K, eb.orthonormal.1 k]
      simp [ev]
    simpa [Matrix.diag_apply, hterm] using h1
  have hex_eq : stateExpect (exchangeOp (torusGraph d.toNat L)) ρ =
      ∑ k : Fin n, ev k * stateExpect (exchangeOp (torusGraph d.toNat L))
        (HubbardCoexistence.Phys.pureOp (eb k)) := by
    conv_lhs => unfold stateExpect
    rw [LinearMap.trace_eq_matrix_trace ℂ eb.toBasis (exchangeOp (torusGraph d.toNat L) * ρ),
      Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : (exchangeOp (torusGraph d.toNat L) * ρ) (eb k) =
        ((ev k : ℝ) : ℂ) • exchangeOp (torusGraph d.toNat L) (eb k) := by
      rw [Module.End.mul_apply, hsym.apply_eigenvectorBasis, RCLike.ofReal_eq_complex_ofReal, map_smul]
    rw [stateExpect_pureOp]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, h1, OrthonormalBasis.repr_apply_apply,
      inner_smul_right, Complex.re_ofReal_mul]
  rw [hex_eq]
  calc ∑ k : Fin n, ev k * stateExpect (exchangeOp (torusGraph d.toNat L))
          (HubbardCoexistence.Phys.pureOp (eb k))
      ≤ ∑ k : Fin n, ev k * undopedMax (torusGraph d.toNat L) := by
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases h0 : ev k = 0
        · simp [h0]
        · have hpos_k : 0 < ev k := lt_of_le_of_ne (hev_nn k) (Ne.symm h0)
          have hmem : eb k ∈ projectedSpace (Site d.toNat L) := by
            refine hsupp ⟨((ev k)⁻¹ : ℂ) • eb k, ?_⟩
            rw [map_smul, hsym.apply_eigenvectorBasis, smul_smul, RCLike.ofReal_eq_complex_ofReal,
              inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos_k.ne'), one_smul]
          exact mul_le_mul_of_nonneg_left (hpure (eb k) hmem (eb.orthonormal.1 k)) (hev_nn k)
    _ = undopedMax (torusGraph d.toNat L) := by rw [← Finset.sum_mul, hev_sum, one_mul]

/-- Exact nonnegativity of exchange deficit `D ≥ 0`, giving `⟨K⟩_ρ ≤ Y(ρ)`. -/
theorem stateExpect_torusKOp_le_stateDopingY (d : Dim) (L h : ℕ) [NeZero L] (U : ℝ)
    (hL : IsEvenTorusSize L) (hU : 0 < U)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
    (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1)
    (hsupp : LinearMap.range ρ ≤ projectedSpace (Site d.toNat L)) :
    stateExpect (torusKOp d L h) ρ ≤ stateDopingY d L U h ρ := by
  have hJ : 0 < exchangeJ U := div_pos (by norm_num) hU
  have hY : stateDopingY d L U h ρ =
      stateExpect (torusKOp d L h) ρ +
        exchangeJ U * (undopedMax (torusGraph d.toNat L) -
          stateExpect (exchangeOp (torusGraph d.toNat L)) ρ) := by
    unfold stateDopingY
    rw [stateExpect_tJOp_eq d L (exchangeJ U) h htr, torusF_zero_eq_neg_mul_undopedMax d L U hU]
    ring
  rw [hY]
  have hD := sub_nonneg.mpr (stateExpect_exchangeOp_le_undopedMax d L hL ρ hpos htr hsupp)
  have := mul_nonneg hJ.le hD
  linarith

/-- For any `δ > 0` and `h ≤ N`, there exists a pure projected `h`-hole state `ρ` with
`stateDopingY d L U h ρ ≤ torusY d L U h + δ`. -/
theorem exists_near_ground_pure (d : Dim) (L h : ℕ) [NeZero L] (U δ : ℝ)
    (hhN : h ≤ torusSites d L) (hδ : 0 < δ) :
    ∃ ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2)),
      ρ.IsPositive ∧ LinearMap.trace ℂ _ ρ = 1 ∧
      LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
        electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) ∧
      stateDopingY d L U h ρ ≤ torusY d L U h + δ := by
  have hcardV : (Finset.univ : Finset (Site d.toNat L)).card = torusSites d L := by
    rw [Finset.card_univ]; unfold Site torusSites; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  obtain ⟨S₀, _, hS₀card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Site d.toNat L)))
    (n := torusSites d L - h) (by rw [hcardV]; omega)
  let S : Finset (Site d.toNat L × Fin 2) := S₀.image fun x => (x, (0 : Fin 2))
  have hS_card : S.card = torusSites d L - h := by
    rw [Finset.card_image_of_injective _ (fun x y hxy => (Prod.mk.inj hxy).1), hS₀card]
  have hS_nd : NoDouble S := by
    intro x ⟨_, h1⟩
    rcases Finset.mem_image.mp h1 with ⟨y, _, hy⟩
    exact absurd (Prod.mk.inj hy).2 (by decide)
  let eS : Fock (Site d.toNat L × Fin 2) := EuclideanSpace.single S (1 : ℂ)
  have heS_norm : ‖eS‖ = 1 := by simp [eS]
  have heS_mem : eS ∈ projectedSpace (Site d.toNat L) ⊓
      electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) := by
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · intro T hT
      have hne : T ≠ S := fun h => hT (h ▸ hS_nd)
      simp [eS, EuclideanSpace.single, PiLp.single_apply, hne]
    · intro T hT
      have hne : T ≠ S := fun h => hT (h ▸ hS_card)
      simp [eS, EuclideanSpace.single, PiLp.single_apply, hne]
  let E : Set ℝ :=
    {r : ℝ | ∃ ψ : Fock (Site d.toNat L × Fin 2),
      ψ ∈ projectedSpace (Site d.toNat L) ⊓
        electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) ∧
      ‖ψ‖ = 1 ∧ r = (⟪ψ, tJOp (torusGraph d.toNat L) (exchangeJ U) ψ⟫_ℂ).re}
  have hE_ne : E.Nonempty := ⟨_, eS, heS_mem, heS_norm, rfl⟩
  have hF_eq : torusF d L U h = sInf E := rfl
  obtain ⟨r, ⟨ψ, hψmem, hψnorm, rfl⟩, hrlt⟩ := exists_lt_of_csInf_lt hE_ne (by linarith : sInf E < sInf E + δ)
  refine ⟨HubbardCoexistence.Phys.pureOp ψ, pureOp_isPositive ψ, pureOp_trace hψnorm,
    pureOp_range_le hψmem, ?_⟩
  have hYeq : torusY d L U h = torusF d L U h - torusF d L U 0 + 2 * d.toReal * (h : ℝ) := rfl
  unfold stateDopingY
  rw [stateExpect_pureOp, hYeq, hF_eq]
  linarith

end HubbardSurface.CellMeas
