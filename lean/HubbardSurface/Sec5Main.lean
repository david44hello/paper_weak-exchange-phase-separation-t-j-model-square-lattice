-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Defs
public import HubbardSurface.Sec1Constants
public import HubbardSurface.Sec3Few
public import HubbardSurface.Sec4Boxes
public import HubbardSurface.Sec5Localize
public import HubbardSurface.Sec6Upper
public import HubbardSurface.Sec7Typical
public import HubbardSurface.CellMeas
public import HubbardCoexistence.Paper.Statements

/-!
# Section 5 Assembly, Theorem 1.1, Corollaries 1.2–1.4 & 1.6, and `BoxLocInputs`

Lifts `Sec5.proposition_5_1_pure` to arbitrary mixed density operators (`proposition_5_1_core` and
`proposition_5_1`), proves the energy lower bound (1.2), assembles Theorem 1.1 and Corollaries 1.2,
1.3, 1.4, and 1.6, and packages `BoxLocInputs d` for Theorem 1.5 (`Sec7Typical`).
-/

@[expose] public section

noncomputable section

namespace HubbardSurface.Sec5Main

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface
open HubbardCoexistence.Phys (Conf)
open HubbardSurface.Sec1 HubbardSurface.Sec3 HubbardSurface.Sec4 HubbardSurface.Sec5
open HubbardSurface.Sec6 HubbardSurface.CellMeas
open scoped BigOperators InnerProductSpace Matrix ComplexOrder ENNReal

/-! ## Helper lemmas for convex combinations and mixed-state linearity -/

private lemma holeSetProb_props {V : Type*} [Fintype V] [DecidableEq V]
    {h : ℕ} {ρ : Module.End ℂ (Fock (V × Fin 2))}
    (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1)
    (hsupp : LinearMap.range ρ ≤ projectedSpace V ⊓
      electronSector (V × Fin 2) (Fintype.card V - h))
    (hhN : h ≤ Fintype.card V) :
    (∀ X : Finset V, 0 ≤ holeSetProb ρ X) ∧
    (∑ X : Finset V, holeSetProb ρ X = 1) ∧
    (∀ X : Finset V, holeSetProb ρ X ≠ 0 → X.card = h) := by
  have hnn : ∀ X : Finset V, 0 ≤ holeSetProb ρ X := fun X =>
    Finset.sum_nonneg fun S _ => by
      split_ifs; exacts [basisProb_nonneg hpos S, le_rfl]
  have hsum : ∑ X : Finset V, holeSetProb ρ X = 1 := by
    unfold holeSetProb
    rw [Finset.sum_comm]
    have h1 : ∀ S : Finset (V × Fin 2),
        (∑ X : Finset V,
          if (Finset.univ.filter fun y : V => (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S) = X
          then basisProb ρ S else 0) = basisProb ρ S := fun S => by
      rw [Finset.sum_eq_single (emptySites S)]
      · simp [emptySites]
      · intro X _ hX; exact ite_eq_right (Ne.symm hX)
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [h1]
    exact sum_basisProb_eq_one htr
  have hcard : ∀ X : Finset V, holeSetProb ρ X ≠ 0 → X.card = h := by
    intro X hne
    by_contra hX
    apply hne
    unfold holeSetProb
    refine Finset.sum_eq_zero fun S _ => ?_
    split_ifs with hS
    · have hS_eq : emptySites S = X := hS
      by_cases hgood : NoDouble S ∧ S.card = Fintype.card V - h
      · have hdisj : Disjoint (emptySites S) (S.image Prod.fst) := by
          rw [Finset.disjoint_left]
          intro x hx himg
          rcases Finset.mem_image.mp himg with ⟨⟨y, σ⟩, hmem, rfl⟩
          have hxe := (Finset.mem_filter.mp hx).2
          fin_cases σ
          · exact hxe.1 hmem
          · exact hxe.2 hmem
        have hunion : emptySites S ∪ S.image Prod.fst = Finset.univ := by
          ext x
          simp only [Finset.mem_union, Finset.mem_univ, iff_true, emptySites, Finset.mem_filter,
            Finset.mem_image, Prod.exists, true_and]
          by_cases h0 : (x, (0 : Fin 2)) ∈ S
          · exact Or.inr ⟨x, 0, h0, rfl⟩
          · by_cases h1 : (x, (1 : Fin 2)) ∈ S
            · exact Or.inr ⟨x, 1, h1, rfl⟩
            · exact Or.inl ⟨h0, h1⟩
        have hinj : Set.InjOn Prod.fst (S : Set (V × Fin 2)) := by
          rintro ⟨x₁, σ₁⟩ h₁ ⟨x₂, σ₂⟩ h₂ (hxeq : x₁ = x₂)
          subst hxeq
          fin_cases σ₁ <;> fin_cases σ₂
          · rfl
          · exact absurd ⟨h₁, h₂⟩ (hgood.1 x₁)
          · exact absurd ⟨h₂, h₁⟩ (hgood.1 x₁)
          · rfl
        have htot : (emptySites S).card + S.card = Fintype.card V := by
          rw [← Finset.card_image_of_injOn hinj, ← Finset.card_union_of_disjoint hdisj, hunion,
            Finset.card_univ]
        rw [hS_eq, hgood.2] at htot
        omega
      · unfold basisProb
        have hmem := hsupp ⟨EuclideanSpace.single S (1 : ℂ), rfl⟩
        have hval : (ρ (EuclideanSpace.single S (1 : ℂ))) S = 0 := by
          by_cases hnd : NoDouble S
          · have hsc : S.card ≠ Fintype.card V - h := fun hc => hgood ⟨hnd, hc⟩
            exact hmem.2 S hsc
          · exact hmem.1 S hnd
        have hinner : ⟪EuclideanSpace.single S (1 : ℂ), ρ (EuclideanSpace.single S (1 : ℂ))⟫_ℂ = 0 := by
          rw [EuclideanSpace.inner_single_left, map_one, one_mul, hval]
        rw [hinner, Complex.zero_re]
    · rfl
  exact ⟨hnn, hsum, hcard⟩

private lemma basisProb_sum_real_smul {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : α → ℝ) (ρ : α → Module.End ℂ (Fock ι)) (S : Finset ι) :
    basisProb (∑ a : α, (p a : ℂ) • ρ a) S = ∑ a : α, p a * basisProb (ρ a) S := by
  unfold basisProb
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma expectedIsolatedHoles_sum_real_smul {d L : ℕ} [NeZero L] {α : Type*} [Fintype α]
    (r H : ℝ) (p : α → ℝ) (ρ : α → Module.End ℂ (Fock (Site d L × Fin 2))) :
    expectedIsolatedHoles r H (∑ a : α, (p a : ℂ) • ρ a) =
      ∑ a : α, p a * expectedIsolatedHoles r H (ρ a) := by
  unfold expectedIsolatedHoles
  simp_rw [basisProb_sum_real_smul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by ring

private lemma stateDopingY_sum_real_smul (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ)
    {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (hp1 : ∑ a : α, p a = 1)
    (ρ : α → Module.End ℂ (Fock (Site d.toNat L × Fin 2))) :
    stateDopingY d L U h (∑ a : α, (p a : ℂ) • ρ a) =
      ∑ a : α, p a * stateDopingY d L U h (ρ a) := by
  unfold stateDopingY
  rw [CellMeas.stateExpect_sum_real_smul]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hp1, one_mul]

private lemma typicalHoleSpinNorm_sum_real_smul (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (h : ℕ)
    {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (ρ : α → Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
    (hpos : ∀ a, (ρ a).IsPositive) (hp0 : ∀ a, 0 ≤ p a) :
    typicalHoleSpinNorm d L R ℓ h (∑ a : α, (p a : ℂ) • ρ a) =
      ∑ a : α, p a * typicalHoleSpinNorm d L R ℓ h (ρ a) := by
  have hρ_pos : (∑ a : α, (p a : ℂ) • ρ a).IsPositive := by
    refine ⟨?_, ?_⟩
    · intro x y
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, sum_inner,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      exact Finset.sum_congr rfl fun a _ => by rw [(hpos a).isSymmetric x y]
    · intro x
      change 0 ≤ (⟪(∑ a : α, (p a : ℂ) • ρ a) x, x⟫_ℂ).re
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_smul_left,
        Complex.conj_ofReal, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      exact Finset.sum_nonneg fun a _ => mul_nonneg (hp0 a) ((hpos a).re_inner_nonneg_left x)
  have hrewrite : ∀ (σ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
      σ.IsPositive →
      typicalHoleSpinNorm d L R ℓ h σ =
        ∑ X : Finset (Site d.toNat L), (h : ℝ)⁻¹ * ∑ x₀ ∈ X,
          stateExpect (holeSetProj X * boxSpinSq (typicalWindowBox d L R ℓ x₀) * holeSetProj X) σ /
            ((1 / 2 : ℝ) * ((typicalWindowBox d L R ℓ x₀).card : ℝ)) ^ 2 := by
    intro σ hσ
    unfold typicalHoleSpinNorm
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [← mul_assoc, mul_comm (holeSetProb σ X), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x₀ _ => ?_
    rw [← mul_div_assoc, holeSetProb_mul_condBoxSpinSq_eq σ hσ X (typicalWindowBox d L R ℓ x₀)]
  rw [hrewrite _ hρ_pos]
  simp_rw [hrewrite _ (hpos _)]
  trans ∑ X : Finset (Site d.toNat L), ∑ a : α,
      p a * ((h : ℝ)⁻¹ * ∑ x₀ ∈ X,
        stateExpect (holeSetProj X * boxSpinSq (typicalWindowBox d L R ℓ x₀) * holeSetProj X) (ρ a) /
          ((1 / 2 : ℝ) * ((typicalWindowBox d L R ℓ x₀).card : ℝ)) ^ 2)
  · refine Finset.sum_congr rfl fun X _ => ?_
    have hexp_sum : ∀ x₀ ∈ X,
        stateExpect (holeSetProj X * boxSpinSq (typicalWindowBox d L R ℓ x₀) * holeSetProj X)
          (∑ a : α, (p a : ℂ) • ρ a) =
        ∑ a : α, p a * stateExpect (holeSetProj X * boxSpinSq (typicalWindowBox d L R ℓ x₀) * holeSetProj X) (ρ a) :=
      fun _ _ => by rw [CellMeas.stateExpect_sum_real_smul]
    rw [Finset.sum_congr rfl fun x₀ hx₀ => by rw [hexp_sum x₀ hx₀, Finset.sum_div]]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₀ _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm

private lemma rpow_subadditive_sum_pos {ι : Type*} (s : Finset ι) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i) ^ θ ≤ ∑ i ∈ s, (f i) ^ θ := by
  by_cases hsum0 : ∑ i ∈ s, f i = 0
  · rw [hsum0, Real.zero_rpow hθ0.ne']
    exact Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hf i hi) θ
  · have hSpos : 0 < ∑ i ∈ s, f i :=
      lt_of_le_of_ne (Finset.sum_nonneg hf) (Ne.symm hsum0)
    have h1 : ∑ i ∈ s, f i / (∑ j ∈ s, f j) ≤ ∑ i ∈ s, (f i / (∑ j ∈ s, f j)) ^ θ := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hfi_nn : 0 ≤ f i / (∑ j ∈ s, f j) := div_nonneg (hf i hi) hSpos.le
      have hfi_le1 : f i / (∑ j ∈ s, f j) ≤ 1 := by
        rw [div_le_one hSpos]
        exact Finset.single_le_sum hf hi
      have h := Real.rpow_le_rpow_of_exponent_ge' hfi_nn hfi_le1 hθ0.le hθ1
      rwa [Real.rpow_one] at h
    have hsum1 : ∑ i ∈ s, f i / (∑ j ∈ s, f j) = 1 := by
      rw [← Finset.sum_div, div_self hSpos.ne']
    rw [hsum1] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hSpos.le θ)
    rw [one_mul, Finset.sum_mul] at hmul
    refine hmul.trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
    rw [Real.div_rpow (hf i hi) hSpos.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hSpos θ).ne']

/-! ## Mixed-State Proposition 5.1 (`prop:localize`) -/

set_option maxHeartbeats 800000 in
/-- Full mixed-state box localization (Proposition 5.1, general `w ≤ t ≤ q`), supporting both
`t = w` (lower bound & Corollary 1.4) and `t = w + ⌈ℓ R⌉₊` (Theorem 1.5). -/
theorem proposition_5_1_core (d : Dim) :
    ∃ C_loc : ℝ, 0 < C_loc ∧
      ∀ (L q w t h : ℕ) [NeZero L] (U : ℝ),
        IsEvenTorusSize L → (hU : 0 < U) →
        1 ≤ w → w ≤ t → t ≤ q → 2 * q < L →
        (hh1 : 1 ≤ h) → (hhN : h ≤ torusSites d L) →
        ∀ (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
          (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1)
          (hsupp : LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
            electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)),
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
          (∀ H : ℝ,
            expectedIsolatedHoles ((2 * q : ℕ) : ℝ) H ρ ≤
              ∑ α, p_loc α * (((h : ℝ) - ∑ b, (n_box α b : ℝ)) +
                ∑ b with (n_box α b : ℝ) < H, (n_box α b : ℝ))) ∧
          ((∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
              (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box α b)) (σ_box α b) +
                exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ) -
                C_loc * exchangeJ U * (q : ℝ) ^ (d.toNat - 1))) -
            C_loc * (h : ℝ) / ((w : ℝ) * (q : ℝ)) ≤
            stateDopingY d L U h ρ) ∧
          (∀ (ℓ : ℝ), 0 < ℓ → w + ⌈ℓ * polaronR d U⌉₊ ≤ t →
            let R := polaronR d U
            (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
                (n_box α b : ℝ) * boxBoundaryHoleFrac (Q b) R ℓ (n_box α b) (σ_box α b) ≤
              C_loc * ((t : ℝ) / (q : ℝ)) * (h : ℝ)) ∧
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
              C_loc * ((t : ℝ) / (q : ℝ))) := by
  obtain ⟨C_ex, hCex_pos, hpure⟩ := proposition_5_1_pure d
  let C_loc : ℝ := max C_ex (max (36 * (d.toNat : ℝ)) (12 * (Real.pi / 2) ^ 2 * (d.toNat : ℝ) ^ 2))
  have hCloc_pos : 0 < C_loc := lt_of_lt_of_le hCex_pos (le_max_left _ _)
  refine ⟨C_loc, hCloc_pos, ?_⟩
  intro L q w t h _ U hL hU hw hwt htq h2q hh1 hhN ρ hpos htr hsupp
  have hq : 1 ≤ q := le_trans hw (le_trans hwt htq)
  have hd : 0 < d.toNat := by cases d <;> decide
  have hcard_Site : Fintype.card (Site d.toNat L) = torusSites d L := by
    unfold Site torusSites; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hsupp' : LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
      electronSector (Site d.toNat L × Fin 2) (Fintype.card (Site d.toNat L) - h) := by
    rwa [hcard_Site]
  obtain ⟨hpX_nn, hpX_sum, hpX_supp⟩ := holeSetProb_props hpos htr hsupp' (hcard_Site ▸ hhN)
  obtain ⟨s, hs_drop, hs_grad, hs_wall⟩ :=
    exists_good_shift hd hw hwt htq h2q hh1 (holeSetProb ρ) hpX_nn hpX_sum hpX_supp
  -- Spectral decomposition of `ρ = ∑ a, p a • pureOp (ψ a)`
  obtain ⟨k, p_a, ψ_a, hpa0, hpa1, hψa, hρeq⟩ :=
    CellMeas.density_spectral_decomp hpos htr hsupp
  let B := Fin d.toNat → Fin (L / q)
  let K_box := Fintype.card B
  let eB : B ≃ Fin K_box := Fintype.equivFin B
  let Q : Fin K_box → Box d.toNat := fun b => shiftedBox L q hq h2q s (eB.symm b)
  -- Apply `proposition_5_1_pure` at the SAME shift `s` to each eigenvector `ψ_a a`
  have hstep : ∀ a : Fin k,
      let ρa := HubbardCoexistence.Phys.pureOp (ψ_a a)
      ∃ (M_pure : ℕ)
        (p_loc : Fin M_pure → ℝ)
        (n_box : Fin M_pure → Fin K_box → ℕ)
        (σ_box : Fin M_pure → ∀ b, Module.End ℂ (Fock (↥(Q b).sites × Fin 2))),
        (∀ α, 0 ≤ p_loc α) ∧ (∑ α, p_loc α = 1) ∧
        (∀ α, ∑ b, n_box α b ≤ h) ∧
        (∀ α b, n_box α b ≤ (Q b).sites.card) ∧
        (∀ α b, 1 ≤ n_box α b →
          (σ_box α b).IsPositive ∧ LinearMap.trace ℂ _ (σ_box α b) = 1 ∧
            LinearMap.range (σ_box α b) ≤ projectedSpace ↥(Q b).sites ⊓
              electronSector (↥(Q b).sites × Fin 2) ((Q b).sites.card - n_box α b)) ∧
        (∑ α, p_loc α * ((h : ℝ) - ∑ b, (n_box α b : ℝ)) =
          ∑ X : Finset (Site d.toNat L), holeSetProb ρa X * ∑ x ∈ X, cutEta' q w s x ^ 2) ∧
        (∀ H : ℝ,
          expectedIsolatedHoles ((2 * q : ℕ) : ℝ) H ρa ≤
            ∑ α, p_loc α * (((h : ℝ) - ∑ b, (n_box α b : ℝ)) +
              ∑ b with (n_box α b : ℝ) < H, (n_box α b : ℝ))) ∧
        (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
            (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box α b)) (σ_box α b) +
              exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ) -
              C_ex * exchangeJ U * (q : ℝ) ^ (d.toNat - 1)) ≤
          stateDopingY d L U h ρa +
            (1 / 2 : ℝ) * ∑ X : Finset (Site d.toNat L), holeSetProb ρa X *
              ∑ x ∈ X, ∑ y : Site d.toNat L,
                if (torusGraph d.toNat L).Adj x y then
                  ((cutEta q w s x - cutEta q w s y) ^ 2 +
                    (cutEta' q w s x - cutEta' q w s y) ^ 2)
                else 0) ∧
        (∀ (ℓ : ℝ), 0 < ℓ → w + ⌈ℓ * polaronR d U⌉₊ ≤ t →
          let R := polaronR d U
          let hR := polaronR_pos d hU
          (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
              (n_box α b : ℝ) * boxBoundaryHoleFrac (Q b) R ℓ (n_box α b) (σ_box α b) ≤
            ∑ X : Finset (Site d.toNat L), holeSetProb ρa X *
              ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ)) ∧
          (∀ (Φ : PointConfig d.toNat ℓ → ℝ), (∀ ζ, |Φ ζ| ≤ 1) →
            |(h : ℝ)⁻¹ * (∑ S : Conf (Site d.toNat L), basisProb ρa S *
                ∑ x₀ ∈ emptySites S, Φ (otherWindowHoleConfig d L R ℓ hR x₀ S)) -
              (h : ℝ)⁻¹ * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
                (n_box α b : ℝ) * boxTypicalHoleAvg (Q b) R ℓ hR (n_box α b) Φ (σ_box α b)| ≤
              2 * (h : ℝ)⁻¹ * ∑ X : Finset (Site d.toNat L), holeSetProb ρa X *
                ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ)) ∧
          (|typicalHoleSpinNorm d L R ℓ h ρa -
              (h : ℝ)⁻¹ * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
                (n_box α b : ℝ) * boxTypicalSpinAvg (Q b) R ℓ (n_box α b) (σ_box α b)| ≤
            6 * (h : ℝ)⁻¹ * ∑ X : Finset (Site d.toNat L), holeSetProb ρa X *
              ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ))) :=
    fun a => hpure L q w t h U hL hU hw hwt htq h2q hh1 hhN s (ψ_a a)
      (Submodule.mem_inf.mp (hψa a).2).1 (Submodule.mem_inf.mp (hψa a).2).2 (hψa a).1
  choose M_a p_loc_a n_box_a σ_box_a hspec using hstep
  let ι := Σ a : Fin k, Fin (M_a a)
  let M_loc := Fintype.card ι
  let e : Fin M_loc ≃ ι := (Fintype.equivFin ι).symm
  let p_loc : Fin M_loc → ℝ := fun α => p_a (e α).1 * p_loc_a (e α).1 (e α).2
  let n_box : Fin M_loc → Fin K_box → ℕ := fun α b => n_box_a (e α).1 (e α).2 b
  let σ_box : Fin M_loc → ∀ b, Module.End ℂ (Fock (↥(Q b).sites × Fin 2)) :=
    fun α b => σ_box_a (e α).1 (e α).2 b
  have hsum_e : ∀ f : (a : Fin k) → Fin (M_a a) → ℝ,
      ∑ α : Fin M_loc, f (e α).1 (e α).2 = ∑ a : Fin k, ∑ β : Fin (M_a a), f a β := by
    intro f; rw [Equiv.sum_comp e (fun z : ι => f z.1 z.2), Fintype.sum_sigma]
  have hlin_hole : ∀ g : Finset (Site d.toNat L) → ℝ,
      ∑ a : Fin k, p_a a * ∑ X, holeSetProb (HubbardCoexistence.Phys.pureOp (ψ_a a)) X * g X =
      ∑ X, holeSetProb ρ X * g X := by
    intro g
    rw [hρeq]
    simp_rw [CellMeas.holeSetProb_sum_real_smul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ => by ring
  refine ⟨K_box, M_loc, Q, p_loc, n_box, σ_box, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Box side bounds `[q, 2q]`
    intro b j
    exact intervalSide_bounds hq h2q (eB.symm b j).2
  · -- `0 ≤ p_loc α`
    intro α; exact mul_nonneg (hpa0 _) ((hspec _).1 _)
  · -- `∑ α, p_loc α = 1`
    have h1 := hsum_e (fun a β => p_a a * p_loc_a a β)
    dsimp only [p_loc]
    rw [h1]
    have h1a : ∀ a : Fin k, ∑ β : Fin (M_a a), p_loc_a a β = 1 := fun a => (hspec a).2.1
    simp_rw [← Finset.mul_sum, h1a, mul_one]
    exact hpa1
  · -- `∑ b, n_box α b ≤ h`
    intro α; exact (hspec (e α).1).2.2.1 (e α).2
  · -- `n_box α b ≤ (Q b).sites.card`
    intro α b; exact (hspec (e α).1).2.2.2.1 (e α).2 b
  · -- State validity
    intro α b hnb; exact (hspec (e α).1).2.2.2.2.1 (e α).2 b hnb
  · -- Dropped holes bound
    have hrew : ∑ α, p_loc α * ((h : ℝ) - ∑ b, (n_box α b : ℝ)) =
        ∑ a, p_a a * ∑ β, p_loc_a a β * ((h : ℝ) - ∑ b, (n_box_a a β b : ℝ)) := by
      have h1 := hsum_e (fun a β => (p_a a * p_loc_a a β) * ((h : ℝ) - ∑ b, (n_box_a a β b : ℝ)))
      dsimp only [p_loc, n_box]
      rw [h1]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => by ring
    rw [hrew]
    have hdrop_a : ∀ a : Fin k,
        ∑ β, p_loc_a a β * ((h : ℝ) - ∑ b, (n_box_a a β b : ℝ)) =
        ∑ X : Finset (Site d.toNat L), holeSetProb (HubbardCoexistence.Phys.pureOp (ψ_a a)) X *
          ∑ x ∈ X, cutEta' q w s x ^ 2 := fun a => (hspec a).2.2.2.2.2.1
    simp_rw [hdrop_a]
    rw [hlin_hole]
    refine hs_drop.trans ?_
    have hC1 : 6 * (d.toNat : ℝ) ≤ C_loc :=
      le_trans (by linarith [Nat.cast_nonneg (α := ℝ) d.toNat])
        ((le_max_left _ _).trans (le_max_right _ _))
    gcongr
  · -- Isolated holes bound
    intro H
    rw [hρeq, expectedIsolatedHoles_sum_real_smul]
    have hrew : ∑ α, p_loc α * (((h : ℝ) - ∑ b, (n_box α b : ℝ)) +
          ∑ b with (n_box α b : ℝ) < H, (n_box α b : ℝ)) =
        ∑ a, p_a a * ∑ β, p_loc_a a β * (((h : ℝ) - ∑ b, (n_box_a a β b : ℝ)) +
          ∑ b with (n_box_a a β b : ℝ) < H, (n_box_a a β b : ℝ)) := by
      have h1 := hsum_e (fun a β => (p_a a * p_loc_a a β) * (((h : ℝ) - ∑ b, (n_box_a a β b : ℝ)) +
          ∑ b with (n_box_a a β b : ℝ) < H, (n_box_a a β b : ℝ)))
      change ∑ α, (p_a (e α).1 * p_loc_a (e α).1 (e α).2) * _ = _
      rw [h1]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => by ring
    rw [hrew]
    exact Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left ((hspec a).2.2.2.2.2.2.1 H) (hpa0 a)
  · -- Energy lower bound
    have hJ_nn : 0 ≤ exchangeJ U := by unfold exchangeJ; positivity
    have hCex_le : C_ex ≤ C_loc := le_max_left _ _
    have hCgrad_le : 12 * (Real.pi / 2) ^ 2 * (d.toNat : ℝ) ^ 2 ≤ C_loc :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hrew : ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
          (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box α b)) (σ_box α b) +
            exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ) -
            C_loc * exchangeJ U * (q : ℝ) ^ (d.toNat - 1)) ≤
        ∑ a, p_a a * ∑ β, p_loc_a a β * ∑ b with 1 ≤ n_box_a a β b,
          (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box_a a β b)) (σ_box_a a β b) +
            exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ) -
            C_ex * exchangeJ U * (q : ℝ) ^ (d.toNat - 1)) := by
      have h1 := hsum_e (fun a β => (p_a a * p_loc_a a β) * ∑ b with 1 ≤ n_box_a a β b,
        (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box_a a β b)) (σ_box_a a β b) +
          exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ) -
          C_loc * exchangeJ U * (q : ℝ) ^ (d.toNat - 1)))
      change ∑ α, (p_a (e α).1 * p_loc_a (e α).1 (e α).2) * _ ≤ _
      rw [h1]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun β _ => ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun b _ => by gcongr) ((hspec a).1 β)) (hpa0 a)
    have hsum_le : ∑ a, p_a a * ∑ β, p_loc_a a β * ∑ b with 1 ≤ n_box_a a β b,
          (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box_a a β b)) (σ_box_a a β b) +
            exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ) -
            C_ex * exchangeJ U * (q : ℝ) ^ (d.toNat - 1)) ≤
        stateDopingY d L U h ρ +
          (1 / 2 : ℝ) * ∑ X : Finset (Site d.toNat L), holeSetProb ρ X *
            ∑ x ∈ X, ∑ y : Site d.toNat L,
              if (torusGraph d.toNat L).Adj x y then
                ((cutEta q w s x - cutEta q w s y) ^ 2 +
                  (cutEta' q w s x - cutEta' q w s y) ^ 2)
              else 0 := by
      calc _ ≤ ∑ a, p_a a * (stateDopingY d L U h (HubbardCoexistence.Phys.pureOp (ψ_a a)) +
              (1 / 2 : ℝ) * ∑ X : Finset (Site d.toNat L),
                holeSetProb (HubbardCoexistence.Phys.pureOp (ψ_a a)) X *
                ∑ x ∈ X, ∑ y : Site d.toNat L,
                  if (torusGraph d.toNat L).Adj x y then
                    ((cutEta q w s x - cutEta q w s y) ^ 2 +
                      (cutEta' q w s x - cutEta' q w s y) ^ 2)
                  else 0) :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hspec a).2.2.2.2.2.2.2.1 (hpa0 a)
        _ = stateDopingY d L U h ρ +
              (1 / 2 : ℝ) * ∑ X : Finset (Site d.toNat L), holeSetProb ρ X *
                ∑ x ∈ X, ∑ y : Site d.toNat L,
                  if (torusGraph d.toNat L).Adj x y then
                    ((cutEta q w s x - cutEta q w s y) ^ 2 +
                      (cutEta' q w s x - cutEta' q w s y) ^ 2)
                  else 0 := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · rw [hρeq, stateDopingY_sum_real_smul d L U h p_a hpa1]
            · rw [← hlin_hole, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => by ring
    have hgrad_err : (1 / 2 : ℝ) * ∑ X : Finset (Site d.toNat L), holeSetProb ρ X *
          ∑ x ∈ X, ∑ y : Site d.toNat L,
            (if (torusGraph d.toNat L).Adj x y then
              ((cutEta q w s x - cutEta q w s y) ^ 2 +
                (cutEta' q w s x - cutEta' q w s y) ^ 2)
            else 0) ≤ C_loc * (h : ℝ) / ((w : ℝ) * (q : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hs_grad (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have h2 : (1 / 2 : ℝ) * (24 * (Real.pi / 2) ^ 2 * (d.toNat : ℝ) ^ 2 *
          ((h : ℝ) / ((w : ℝ) * (q : ℝ)))) =
          (12 * (Real.pi / 2) ^ 2 * (d.toNat : ℝ) ^ 2) * ((h : ℝ) / ((w : ℝ) * (q : ℝ))) := by ring
      have h3 : (12 * (Real.pi / 2) ^ 2 * (d.toNat : ℝ) ^ 2) * ((h : ℝ) / ((w : ℝ) * (q : ℝ))) ≤
          C_loc * ((h : ℝ) / ((w : ℝ) * (q : ℝ))) := by gcongr
      rw [mul_div_assoc]
      linarith only [h1, h2, h3]
    linarith only [hrew, hsum_le, hgrad_err]
  · -- Window observables for any `ℓ > 0` with `w + ⌈ℓ R⌉₊ ≤ t`
    intro ℓ hℓ hwtℓ R
    have hR := polaronR_pos d hU
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
    have hC36 : 36 * (d.toNat : ℝ) ≤ C_loc := (le_max_left _ _).trans (le_max_right _ _)
    refine ⟨?_, ?_, ?_⟩
    · -- Boundary hole fraction
      have hrew : ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
            (n_box α b : ℝ) * boxBoundaryHoleFrac (Q b) R ℓ (n_box α b) (σ_box α b) =
          ∑ a, p_a a * ∑ β, p_loc_a a β * ∑ b with 1 ≤ n_box_a a β b,
            (n_box_a a β b : ℝ) * boxBoundaryHoleFrac (Q b) R ℓ (n_box_a a β b) (σ_box_a a β b) := by
        have h1 := hsum_e (fun a β => (p_a a * p_loc_a a β) * ∑ b with 1 ≤ n_box_a a β b,
          (n_box_a a β b : ℝ) * boxBoundaryHoleFrac (Q b) R ℓ (n_box_a a β b) (σ_box_a a β b))
        dsimp only [p_loc, n_box, σ_box]
        rw [h1]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => by ring
      rw [hrew]
      have h1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left ((hspec a).2.2.2.2.2.2.2.2 ℓ hℓ hwtℓ).1 (hpa0 a)
      rw [hlin_hole (fun X => ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ))] at h1
      refine h1.trans (hs_wall.trans ?_)
      have hC6 : 6 * (d.toNat : ℝ) ≤ C_loc := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) d.toNat]) hC36
      gcongr
    · -- Typical hole process observable
      intro Φ hΦc hΦ1
      rw [integral_typicalHoleProcessLaw hR hh1 hhN ρ hpos htr hsupp Φ hΦc hΦ1]
      have htor_lin : (h : ℝ)⁻¹ * ∑ S : Conf (Site d.toNat L), basisProb ρ S *
            ∑ x₀ ∈ emptySites S, Φ (otherWindowHoleConfig d L R ℓ hR x₀ S) =
          ∑ a, p_a a * ((h : ℝ)⁻¹ * ∑ S : Conf (Site d.toNat L),
            basisProb (HubbardCoexistence.Phys.pureOp (ψ_a a)) S *
            ∑ x₀ ∈ emptySites S, Φ (otherWindowHoleConfig d L R ℓ hR x₀ S)) := by
        rw [hρeq]
        simp_rw [basisProb_sum_real_smul, Finset.sum_mul]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => by ring
      have hbox_lin : (h : ℝ)⁻¹ * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
            (n_box α b : ℝ) * boxTypicalHoleAvg (Q b) R ℓ hR (n_box α b) Φ (σ_box α b) =
          ∑ a, p_a a * ((h : ℝ)⁻¹ * ∑ β, p_loc_a a β * ∑ b with 1 ≤ n_box_a a β b,
            (n_box_a a β b : ℝ) * boxTypicalHoleAvg (Q b) R ℓ hR (n_box_a a β b) Φ (σ_box_a a β b)) := by
        have h1 := hsum_e (fun a β => (p_a a * p_loc_a a β) * ∑ b with 1 ≤ n_box_a a β b,
          (n_box_a a β b : ℝ) * boxTypicalHoleAvg (Q b) R ℓ hR (n_box_a a β b) Φ (σ_box_a a β b))
        dsimp only [p_loc, n_box, σ_box]
        rw [h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => by ring
      rw [htor_lin, hbox_lin, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ a, |p_a a * _ - p_a a * _|
          = ∑ a, p_a a * |_ - _| := Finset.sum_congr rfl fun a _ => by
            rw [← mul_sub, abs_mul, abs_of_nonneg (hpa0 a)]
        _ ≤ ∑ a, p_a a * (2 * (h : ℝ)⁻¹ * ∑ X, holeSetProb (HubbardCoexistence.Phys.pureOp (ψ_a a)) X *
              ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ)) :=
            Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (((hspec a).2.2.2.2.2.2.2.2 ℓ hℓ hwtℓ).2.1 Φ hΦ1) (hpa0 a)
        _ = 2 * (h : ℝ)⁻¹ * ∑ X, holeSetProb ρ X *
              ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ) := by
            rw [← hlin_hole (fun X => ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ)),
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
        _ ≤ 2 * (h : ℝ)⁻¹ * (6 * (d.toNat : ℝ) * ((t : ℝ) / (q : ℝ)) * (h : ℝ)) :=
            mul_le_mul_of_nonneg_left hs_wall (by positivity)
        _ = 12 * (d.toNat : ℝ) * ((t : ℝ) / (q : ℝ)) := by field_simp [hh_pos.ne']; ring
        _ ≤ C_loc * ((t : ℝ) / (q : ℝ)) := by
            have hC12 : 12 * (d.toNat : ℝ) ≤ C_loc :=
              le_trans (by linarith [Nat.cast_nonneg (α := ℝ) d.toNat]) hC36
            gcongr
    · -- Typical hole spin norm
      have htor_lin : typicalHoleSpinNorm d L R ℓ h ρ =
          ∑ a, p_a a * typicalHoleSpinNorm d L R ℓ h (HubbardCoexistence.Phys.pureOp (ψ_a a)) := by
        rw [hρeq]
        exact typicalHoleSpinNorm_sum_real_smul d L R ℓ h p_a
          (fun a => HubbardCoexistence.Phys.pureOp (ψ_a a))
          (fun a => CellMeas.pureOp_isPositive (ψ_a a)) hpa0
      have hbox_lin : (h : ℝ)⁻¹ * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
            (n_box α b : ℝ) * boxTypicalSpinAvg (Q b) R ℓ (n_box α b) (σ_box α b) =
          ∑ a, p_a a * ((h : ℝ)⁻¹ * ∑ β, p_loc_a a β * ∑ b with 1 ≤ n_box_a a β b,
            (n_box_a a β b : ℝ) * boxTypicalSpinAvg (Q b) R ℓ (n_box_a a β b) (σ_box_a a β b)) := by
        have h1 := hsum_e (fun a β => (p_a a * p_loc_a a β) * ∑ b with 1 ≤ n_box_a a β b,
          (n_box_a a β b : ℝ) * boxTypicalSpinAvg (Q b) R ℓ (n_box_a a β b) (σ_box_a a β b))
        dsimp only [p_loc, n_box, σ_box]
        rw [h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => by ring
      rw [htor_lin, hbox_lin, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ a, |p_a a * _ - p_a a * _|
          = ∑ a, p_a a * |_ - _| := Finset.sum_congr rfl fun a _ => by
            rw [← mul_sub, abs_mul, abs_of_nonneg (hpa0 a)]
        _ ≤ ∑ a, p_a a * (6 * (h : ℝ)⁻¹ * ∑ X, holeSetProb (HubbardCoexistence.Phys.pureOp (ψ_a a)) X *
              ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ)) :=
            Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (((hspec a).2.2.2.2.2.2.2.2 ℓ hℓ hwtℓ).2.2) (hpa0 a)
        _ = 6 * (h : ℝ)⁻¹ * ∑ X, holeSetProb ρ X *
              ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ) := by
            rw [← hlin_hole (fun X => ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ)),
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
        _ ≤ 6 * (h : ℝ)⁻¹ * (6 * (d.toNat : ℝ) * ((t : ℝ) / (q : ℝ)) * (h : ℝ)) :=
            mul_le_mul_of_nonneg_left hs_wall (by positivity)
        _ = 36 * (d.toNat : ℝ) * ((t : ℝ) / (q : ℝ)) := by field_simp [hh_pos.ne']; ring
        _ ≤ C_loc * ((t : ℝ) / (q : ℝ)) := by gcongr

/-- **Proposition 5.1 (`prop:localize`)** in the exact signature of `Sec7.BoxLocInputs.prop_5_1`. -/
theorem proposition_5_1 (d : Dim) :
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
            C_loc * ((t : ℝ) / (q : ℝ)) := by
  obtain ⟨C_loc, hCloc, hcore⟩ := proposition_5_1_core d
  refine ⟨C_loc, hCloc, fun ℓ hℓ L _ hL U hU h hh1 hhN w q hw hwtq h2q ρ hpos htr hsupp => ?_⟩
  obtain ⟨K_box, M_loc, Q, p_loc, n_box, σ_box, hQ, hp0, hp1, hnsum, hnQ, hσ, hdrop, _, henergy, hwin⟩ :=
    hcore L q w (w + ⌈ℓ * polaronR d U⌉₊) h U hL hU hw (Nat.le_add_right _ _) hwtq h2q hh1 hhN ρ hpos htr hsupp
  obtain ⟨hbf, hth, hts⟩ := hwin ℓ hℓ le_rfl
  exact ⟨K_box, M_loc, Q, p_loc, n_box, σ_box, hQ, hp0, hp1, hnsum, hnQ, hσ, hdrop, hbf, henergy, hth, hts⟩

/-! ## Proposition 4.2 (`prop:box`) instantiated with Proposition 3.1 (`Sec3Few`) -/

theorem proposition_4_2 (d : Dim) :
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
                      exchangeDensity d.toNat * exchangeJ U * (Q.sites.card : ℝ)) := by
  obtain ⟨c₂, hc₂, hfew⟩ := Sec3.proposition_3_1 d
  exact ⟨c₂, hc₂, Sec4.proposition_4_2_of_few d c₂ hc₂ hfew⟩

/-! ## Helper: `boxEnergy Q J n ≤ stateExpect (boxHamiltonian Q J n) σ` -/

private lemma boxEnergy_le_stateExpect {d : ℕ} (Q : Box d) (J : ℝ) (n : ℕ)
    (σ : Module.End ℂ (Fock (↥Q.sites × Fin 2)))
    (hpos : σ.IsPositive) (htr : LinearMap.trace ℂ _ σ = 1)
    (hsupp : LinearMap.range σ ≤ projectedSpace ↥Q.sites ⊓
      electronSector (↥Q.sites × Fin 2) (Q.sites.card - n)) :
    boxEnergy Q J n ≤ stateExpect (boxHamiltonian Q J n) σ := by
  obtain ⟨k, w, ψ, hw, hw1, hψ, hdec⟩ := CellMeas.density_spectral_decomp hpos htr hsupp
  rw [hdec, CellMeas.stateExpect_sum_real_smul]
  have hbdd : BddBelow {r : ℝ | ∃ φ : Fock (↥Q.sites × Fin 2),
      φ ∈ projectedSpace ↥Q.sites ⊓ electronSector (↥Q.sites × Fin 2) (Q.sites.card - n) ∧
      ‖φ‖ = 1 ∧ r = (⟪φ, boxHamiltonian Q J n φ⟫_ℂ).re} := by
    refine ⟨-‖LinearMap.toContinuousLinearMap (boxHamiltonian Q J n)‖, ?_⟩
    rintro r ⟨φ, _, hφ1, rfl⟩
    have h1 : |(⟪φ, boxHamiltonian Q J n φ⟫_ℂ).re| ≤
        ‖LinearMap.toContinuousLinearMap (boxHamiltonian Q J n)‖ := by
      calc |(⟪φ, boxHamiltonian Q J n φ⟫_ℂ).re|
          ≤ ‖⟪φ, boxHamiltonian Q J n φ⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖φ‖ * ‖boxHamiltonian Q J n φ‖ := norm_inner_le_norm _ _
        _ ≤ ‖φ‖ * (‖LinearMap.toContinuousLinearMap (boxHamiltonian Q J n)‖ * ‖φ‖) :=
            mul_le_mul_of_nonneg_left
              ((LinearMap.toContinuousLinearMap (boxHamiltonian Q J n)).le_opNorm φ) (norm_nonneg _)
        _ = ‖LinearMap.toContinuousLinearMap (boxHamiltonian Q J n)‖ := by rw [hφ1]; ring
    exact neg_le_of_abs_le h1
  calc boxEnergy Q J n = (∑ i, w i) * boxEnergy Q J n := by rw [hw1, one_mul]
    _ = ∑ i, w i * boxEnergy Q J n := Finset.sum_mul _ _ _
    _ ≤ ∑ i, w i * stateExpect (boxHamiltonian Q J n) (HubbardCoexistence.Phys.pureOp (ψ i)) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
        rw [CellMeas.stateExpect_pureOp]
        exact csInf_le hbdd ⟨ψ i, (hψ i).2, (hψ i).1, rfl⟩

/-! ## Helper: `R^2 * J * q^{d-1}` and `R^2 / (w * q)` bounds -/

private lemma polaronR_sq_mul_J_eq (d : Dim) {U : ℝ} (hU : 0 < U) :
    polaronR d U ^ 2 * exchangeJ U = (polaronR d U ^ d.toNat)⁻¹ := by
  have hJ : 0 < exchangeJ U := div_pos (by norm_num) hU
  have hR : 0 < polaronR d U := polaronR_pos d hU
  have hd2 : d.toReal + 2 ≠ 0 := by have := dim_toReal_pos d; linarith
  have hJ_eq : exchangeJ U = polaronR d U ^ (-(d.toReal + 2)) := by
    unfold polaronR
    rw [← Real.rpow_mul hJ.le]
    have hexp : -(1 : ℝ) / (d.toReal + 2) * -(d.toReal + 2) = 1 := by field_simp [hd2]
    rw [hexp, Real.rpow_one]
  have hnat : (d.toNat : ℝ) = d.toReal := by cases d <;> rfl
  rw [hJ_eq, ← Real.rpow_natCast (polaronR d U) 2, ← Real.rpow_add hR]
  have hexp2 : ((2 : ℕ) : ℝ) + -(d.toReal + 2) = -(d.toNat : ℝ) := by rw [hnat]; push_cast; ring
  rw [hexp2, Real.rpow_neg hR.le, Real.rpow_natCast]

private lemma U_eq_four_polaronR_pow (d : Dim) {U : ℝ} (hU : 0 < U) :
    U = 4 * polaronR d U ^ (d.toReal + 2) := by
  unfold polaronR exchangeJ
  rw [← Real.rpow_mul (div_nonneg (by norm_num) hU.le)]
  have hd2 : d.toReal + 2 ≠ 0 := by have := dim_toReal_pos d; linarith
  have hexp : -(1 : ℝ) / (d.toReal + 2) * (d.toReal + 2) = -1 := by field_simp [hd2]
  rw [hexp, Real.rpow_neg_one, inv_div]; field_simp

private lemma polaronR_sq_mul_J_mul_q_pow_le (d : Dim) {U M : ℝ} (hU : 0 < U)
    (hM : 1 ≤ M) (hR1 : 1 ≤ polaronR d U) :
    polaronR d U ^ 2 * exchangeJ U * (⌈M * polaronR d U⌉₊ : ℝ) ^ (d.toNat - 1) ≤
      (2 * M) ^ (d.toNat - 1) / polaronR d U := by
  have hR_pos : 0 < polaronR d U := lt_of_lt_of_le zero_lt_one hR1
  have hq_le : (⌈M * polaronR d U⌉₊ : ℝ) ≤ 2 * M * polaronR d U := by
    have h1 : (⌈M * polaronR d U⌉₊ : ℝ) < M * polaronR d U + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    nlinarith
  rw [polaronR_sq_mul_J_eq d hU]
  have hpow : (⌈M * polaronR d U⌉₊ : ℝ) ^ (d.toNat - 1) ≤ (2 * M * polaronR d U) ^ (d.toNat - 1) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hq_le _
  have hRsplit : polaronR d U ^ d.toNat = polaronR d U ^ (d.toNat - 1) * polaronR d U := by
    cases d <;> simp [Dim.toNat, pow_succ]
  calc (polaronR d U ^ d.toNat)⁻¹ * (⌈M * polaronR d U⌉₊ : ℝ) ^ (d.toNat - 1)
      ≤ (polaronR d U ^ d.toNat)⁻¹ * (2 * M * polaronR d U) ^ (d.toNat - 1) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (2 * M) ^ (d.toNat - 1) / polaronR d U := by
        rw [mul_pow, hRsplit]; field_simp [hR_pos.ne']

/-! ## Equation (5.x / `eq:sumboxes`): Localization + Box Lower Bound Master Inequality -/

/-- Master box-sum inequality (`eq:sumboxes`) combining Proposition 5.1 (at `t = w`) with
Proposition 4.2 on an arbitrary projected `h`-hole state `ρ`, for any `M ≥ 1`, `0 < ζ_box < 1`,
`q = ⌈M R⌉₊`, and `1 ≤ w ≤ q`. -/
lemma localized_sum_boxes_lower (d : Dim) :
    ∃ (c₂ C_loc : ℝ), 0 < c₂ ∧ 0 < C_loc ∧
      ∀ (M ζ_box : ℝ), 1 ≤ M → 0 < ζ_box → ζ_box < 1 →
        ∃ R₀ : ℝ, 1 ≤ R₀ ∧
          ∀ (L h w : ℕ) [NeZero L] (U : ℝ)
            (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
            IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U →
            let R := polaronR d U
            let q := ⌈M * R⌉₊
            1 ≤ w → w ≤ q → 2 * q < L →
            1 ≤ h → h ≤ torusSites d L →
            ρ.IsPositive → LinearMap.trace ℂ _ ρ = 1 →
            LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
              electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) →
            ∃ (K_box M_loc : ℕ)
              (p_loc : Fin M_loc → ℝ)
              (n_box : Fin M_loc → Fin K_box → ℕ),
              (∀ α, 0 ≤ p_loc α) ∧ (∑ α, p_loc α = 1) ∧
              (∀ α, ∑ b, n_box α b ≤ h) ∧
              (∑ α, p_loc α * ((h : ℝ) - ∑ b, (n_box α b : ℝ)) ≤
                C_loc * ((w : ℝ) / (q : ℝ)) * (h : ℝ)) ∧
              (∀ H : ℝ,
                expectedIsolatedHoles ((2 * q : ℕ) : ℝ) H ρ ≤
                  ∑ α, p_loc α * (((h : ℝ) - ∑ b, (n_box α b : ℝ)) +
                    ∑ b with (n_box α b : ℝ) < H, (n_box α b : ℝ))) ∧
              (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
                  (kappaConst d * (n_box α b : ℝ) +
                    c₂ * (n_box α b : ℝ) ^ (1 - 1 / d.toReal)) -
                (ζ_box + C_loc * (2 * M) ^ (d.toNat - 1) / R +
                  C_loc * R ^ 2 / ((w : ℝ) * (q : ℝ))) * (h : ℝ) ≤
                R ^ 2 * stateDopingY d L U h ρ) := by
  obtain ⟨c₂, hc₂, hprop42⟩ := proposition_4_2 d
  obtain ⟨C_loc, hCloc, hprop51⟩ := proposition_5_1_core d
  refine ⟨c₂, C_loc, hc₂, hCloc, fun M ζ_box hM hζ0 hζ1 => ?_⟩
  obtain ⟨R₁, hR₁, hbox⟩ := hprop42 M ζ_box hM hζ0 hζ1
  refine ⟨max 1 R₁, le_max_left _ _, ?_⟩
  intro L h w _ U ρ hL hU hR_ge R q hw hwq h2q hh1 hhN hpos htr hsupp
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR_ge
  have hRR₁ : R₁ ≤ R := (le_max_right _ _).trans hR_ge
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  obtain ⟨K_box, M_loc, Q, p_loc, n_box, σ_box, hQ, hp0, hp1, hnsum, hnQ, hσ, hdrop, hiso, henergy, _⟩ :=
    hprop51 L q w w h U hL hU hw le_rfl hwq h2q hh1 hhN ρ hpos htr hsupp
  refine ⟨K_box, M_loc, p_loc, n_box, hp0, hp1, hnsum, hdrop, hiso, ?_⟩
  have hmul_en := mul_le_mul_of_nonneg_left henergy (sq_nonneg R)
  have hterm : ∀ α : Fin M_loc,
      ∑ b with 1 ≤ n_box α b,
        (kappaConst d * (n_box α b : ℝ) + c₂ * (n_box α b : ℝ) ^ (1 - 1 / d.toReal)) -
        (ζ_box + C_loc * (2 * M) ^ (d.toNat - 1) / R) * (h : ℝ) ≤
      R ^ 2 * ∑ b with 1 ≤ n_box α b,
        (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box α b)) (σ_box α b) +
          exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ) -
          C_loc * exchangeJ U * (q : ℝ) ^ (d.toNat - 1)) := by
    intro α
    rw [Finset.mul_sum]
    have hpt : ∀ b ∈ Finset.univ.filter (fun b : Fin K_box => 1 ≤ n_box α b),
        (kappaConst d * (n_box α b : ℝ) + c₂ * (n_box α b : ℝ) ^ (1 - 1 / d.toReal) -
          ζ_box * (n_box α b : ℝ) -
          C_loc * ((2 * M) ^ (d.toNat - 1) / R)) ≤
        R ^ 2 * (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box α b)) (σ_box α b) +
          exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ) -
          C_loc * exchangeJ U * (q : ℝ) ^ (d.toNat - 1)) := by
      intro b hb
      have hnb1 : 1 ≤ n_box α b := (Finset.mem_filter.mp hb).2
      have h42 := hbox U hU hRR₁ (Q b) (hQ b) (n_box α b) hnb1 (hnQ α b)
      have hEn_le := boxEnergy_le_stateExpect (Q b) (exchangeJ U) (n_box α b) (σ_box α b)
        (hσ α b hnb1).1 (hσ α b hnb1).2.1 (hσ α b hnb1).2.2
      have hbdry := polaronR_sq_mul_J_mul_q_pow_le d hU hM hR1
      have h1 : R ^ 2 * (boxEnergy (Q b) (exchangeJ U) (n_box α b) +
            exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ)) ≤
          R ^ 2 * (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box α b)) (σ_box α b) +
            exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg R)
      have h2 : R ^ 2 * (C_loc * exchangeJ U * (q : ℝ) ^ (d.toNat - 1)) ≤
          C_loc * ((2 * M) ^ (d.toNat - 1) / R) := by
        have heq : R ^ 2 * (C_loc * exchangeJ U * (q : ℝ) ^ (d.toNat - 1)) =
            C_loc * (R ^ 2 * exchangeJ U * (q : ℝ) ^ (d.toNat - 1)) := by ring
        rw [heq]; exact mul_le_mul_of_nonneg_left hbdry hCloc.le
      linarith
    have hsum_pt := Finset.sum_le_sum hpt
    have hcard_occ : ((Finset.univ.filter (fun b : Fin K_box => 1 ≤ n_box α b)).card : ℝ) ≤ (h : ℝ) := by
      have hnat : (Finset.univ.filter (fun b : Fin K_box => 1 ≤ n_box α b)).card ≤ h := by
        calc (Finset.univ.filter (fun b : Fin K_box => 1 ≤ n_box α b)).card
            = ∑ _b ∈ Finset.univ.filter (fun b : Fin K_box => 1 ≤ n_box α b), 1 := by simp
          _ ≤ ∑ b ∈ Finset.univ.filter (fun b : Fin K_box => 1 ≤ n_box α b), n_box α b :=
              Finset.sum_le_sum fun b hb => (Finset.mem_filter.mp hb).2
          _ ≤ ∑ b : Fin K_box, n_box α b := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ ≤ h := hnsum α
      exact_mod_cast hnat
    have hnsum_le : (∑ b with 1 ≤ n_box α b, (n_box α b : ℝ)) ≤ (h : ℝ) := by
      have hnat : ∑ b with 1 ≤ n_box α b, n_box α b ≤ h :=
        (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (hnsum α)
      exact_mod_cast hnat
    have hsplit : ∑ b with 1 ≤ n_box α b,
        (kappaConst d * (n_box α b : ℝ) + c₂ * (n_box α b : ℝ) ^ (1 - 1 / d.toReal) -
          ζ_box * (n_box α b : ℝ) - C_loc * ((2 * M) ^ (d.toNat - 1) / R)) =
      (∑ b with 1 ≤ n_box α b,
          (kappaConst d * (n_box α b : ℝ) + c₂ * (n_box α b : ℝ) ^ (1 - 1 / d.toReal))) -
        ζ_box * (∑ b with 1 ≤ n_box α b, (n_box α b : ℝ)) -
        C_loc * ((2 * M) ^ (d.toNat - 1) / R) *
          ((Finset.univ.filter (fun b : Fin K_box => 1 ≤ n_box α b)).card : ℝ) := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsplit] at hsum_pt
    have h3 : ζ_box * (∑ b with 1 ≤ n_box α b, (n_box α b : ℝ)) ≤ ζ_box * (h : ℝ) :=
      mul_le_mul_of_nonneg_left hnsum_le hζ0.le
    have h4 : C_loc * ((2 * M) ^ (d.toNat - 1) / R) *
        ((Finset.univ.filter (fun b : Fin K_box => 1 ≤ n_box α b)).card : ℝ) ≤
        C_loc * ((2 * M) ^ (d.toNat - 1) / R) * (h : ℝ) :=
      mul_le_mul_of_nonneg_left hcard_occ (by positivity)
    linarith only [hsum_pt, h3, h4,
      show (ζ_box + C_loc * (2 * M) ^ (d.toNat - 1) / R) * (h : ℝ) =
        ζ_box * (h : ℝ) + C_loc * ((2 * M) ^ (d.toNat - 1) / R) * (h : ℝ) by ring]
  have havg := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hterm α) (hp0 α)
  have havg_lhs : ∑ α, p_loc α * (∑ b with 1 ≤ n_box α b,
      (kappaConst d * (n_box α b : ℝ) + c₂ * (n_box α b : ℝ) ^ (1 - 1 / d.toReal)) -
      (ζ_box + C_loc * (2 * M) ^ (d.toNat - 1) / R) * (h : ℝ)) =
    (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
      (kappaConst d * (n_box α b : ℝ) + c₂ * (n_box α b : ℝ) ^ (1 - 1 / d.toReal))) -
      (ζ_box + C_loc * (2 * M) ^ (d.toNat - 1) / R) * (h : ℝ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
  have hrhs_eq : ∑ α, p_loc α * (R ^ 2 * ∑ b with 1 ≤ n_box α b,
      (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box α b)) (σ_box α b) +
        exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ) -
        C_loc * exchangeJ U * (q : ℝ) ^ (d.toNat - 1))) =
      R ^ 2 * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
      (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box α b)) (σ_box α b) +
        exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ) -
        C_loc * exchangeJ U * (q : ℝ) ^ (d.toNat - 1)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => by ring
  rw [havg_lhs, hrhs_eq] at havg
  have hgrad_eq : R ^ 2 * (C_loc * (h : ℝ) / ((w : ℝ) * (q : ℝ))) =
      C_loc * R ^ 2 / ((w : ℝ) * (q : ℝ)) * (h : ℝ) := by ring
  linarith only [havg, hmul_en, hgrad_eq,
    show R ^ 2 * ((∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
        (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box α b)) (σ_box α b) +
          exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ) -
          C_loc * exchangeJ U * (q : ℝ) ^ (d.toNat - 1))) -
      C_loc * (h : ℝ) / ((w : ℝ) * (q : ℝ))) =
      R ^ 2 * (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
        (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box α b)) (σ_box α b) +
          exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ) -
          C_loc * exchangeJ U * (q : ℝ) ^ (d.toNat - 1))) -
      R ^ 2 * (C_loc * (h : ℝ) / ((w : ℝ) * (q : ℝ))) by ring,
    show (ζ_box + C_loc * (2 * M) ^ (d.toNat - 1) / R +
      C_loc * R ^ 2 / ((w : ℝ) * (q : ℝ))) * (h : ℝ) =
      (ζ_box + C_loc * (2 * M) ^ (d.toNat - 1) / R) * (h : ℝ) +
      C_loc * R ^ 2 / ((w : ℝ) * (q : ℝ)) * (h : ℝ) by ring]

/-! ## Lower bound (1.2), Theorem 1.1, and Corollaries 1.2, 1.3, 1.6 -/

set_option maxHeartbeats 800000 in
/-- **Lower bound (1.2)** for both `X_h` and `Y_h`, for all `1 ≤ h ≤ N`. -/
theorem energy_lower_bound (d : Dim) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ ζ : ℝ, 0 < ζ → ∃ U_ζ C_ζ : ℝ, 0 < U_ζ ∧ 0 < C_ζ ∧
        ∀ (L : ℕ) [NeZero L] (U : ℝ), IsEvenTorusSize L → U_ζ ≤ U →
          C_ζ * polaronR d U ≤ (L : ℝ) →
          ∀ h : ℕ, 1 ≤ h → h ≤ torusSites d L →
            ∀ Z : ℝ, Z = torusX d L U h ∨ Z = torusY d L U h →
              kappaConst d * (h : ℝ) + c₀ * (h : ℝ) ^ (1 - 1 / d.toReal) - ζ * (h : ℝ) ≤
                polaronR d U ^ 2 * Z := by
  obtain ⟨c₂, C_loc, hc₂, hCloc, hboxes⟩ := localized_sum_boxes_lower d
  obtain ⟨U_cmp, C_cmp, hUcmp, hCcmp, hcmp⟩ := HubbardCoexistence.theorem_1_2_uniform_comparison d
  have hκ_pos := kappaConst_pos d
  have hd_ge2 : (2 : ℝ) ≤ d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hd_pos := dim_toReal_pos d
  have hθ0 : 0 < 1 - 1 / d.toReal := by rw [sub_pos, div_lt_one hd_pos]; linarith
  have hθ1 : 1 - 1 / d.toReal ≤ 1 := by linarith [div_nonneg zero_le_one hd_pos.le]
  refine ⟨c₂, hc₂, fun ζ hζ => ?_⟩
  let ζ' : ℝ := min ζ (1 / 2)
  have hζ'0 : 0 < ζ' := lt_min hζ (by norm_num)
  have hζ'1 : ζ' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hζ'_le : ζ' ≤ ζ := min_le_left _ _
  -- Choose `M ≥ 1` so `(κ_d + c₂) * 2 C_loc M^{-1/2} + C_loc M^{-3/2} ≤ ζ' / 4`
  let K_M : ℝ := 2 * (kappaConst d + c₂) * C_loc + C_loc
  have hKM_pos : 0 < K_M := by positivity
  let M : ℝ := max 4 ((4 * K_M / ζ') ^ 2)
  have hM4 : 4 ≤ M := le_max_left _ _
  have hM1 : 1 ≤ M := by linarith
  have hM_sqrt : 4 * K_M / ζ' ≤ Real.sqrt M := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact le_max_right _ _
  obtain ⟨R₁, hR₁, hbox_M⟩ := hboxes M (ζ' / 4) hM1 (by positivity) (by linarith)
  -- Choose `R_min` large enough for `R₁`, `R ≥ 2`, `C_loc (2M)^{d-1} / R ≤ ζ'/8`,
  -- `w ≤ q` (from `M^{1/2} R + 1 ≤ M R`), and `C_cmp R^{-2/(d+1)} ≤ ζ'/4`
  let R_min : ℝ := max R₁ (max 4 (max (8 * C_loc * (2 * M) ^ (d.toNat - 1) / ζ')
    ((4 * C_cmp / ζ') ^ ((d.toReal + 1) / 2) + 1)))
  have hRmin_pos : 0 < R_min := by positivity
  let U_ζ : ℝ := max U_cmp (4 * R_min ^ (d.toReal + 2))
  let C_ζ : ℝ := 4 * M + 2
  refine ⟨U_ζ, C_ζ, by positivity, by positivity, fun L _ U hL hU hLR h hh1 hhN Z hZ => ?_⟩
  have hU_cmp : U_cmp ≤ U := (le_max_left _ _).trans hU
  have hU_pos : 0 < U := lt_of_lt_of_le hUcmp hU_cmp
  set R := polaronR d U
  have hR_pos : 0 < R := polaronR_pos d hU_pos
  have hR_ge : R_min ≤ R := by
    have h1 : 4 * R_min ^ (d.toReal + 2) ≤ U := (le_max_right _ _).trans hU
    rw [U_eq_four_polaronR_pow d hU_pos] at h1
    have hpow : R_min ^ (d.toReal + 2) ≤ R ^ (d.toReal + 2) := by linarith
    have h2 := Real.rpow_le_rpow (by positivity) hpow (by positivity : 0 ≤ (1 : ℝ) / (d.toReal + 2))
    rw [← Real.rpow_mul hRmin_pos.le, ← Real.rpow_mul hR_pos.le] at h2
    have hexp : (d.toReal + 2) * ((1 : ℝ) / (d.toReal + 2)) = 1 := by
      field_simp [(show d.toReal + 2 ≠ 0 by linarith)]
    rwa [hexp, Real.rpow_one, Real.rpow_one] at h2
  have hR_R1 : R₁ ≤ R := (le_max_left _ _).trans hR_ge
  have hR_4 : 4 ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR_ge
  have hR_bdry : 8 * C_loc * (2 * M) ^ (d.toNat - 1) / ζ' ≤ R :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hR_ge
  have hR_cmp : (4 * C_cmp / ζ') ^ ((d.toReal + 1) / 2) ≤ R := by
    have := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hR_ge
    linarith
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
  -- First prove the lower bound for `Y_h` with `3 * ζ' / 4`!
  have hY_lb : kappaConst d * (h : ℝ) + c₂ * (h : ℝ) ^ (1 - 1 / d.toReal) - (3 * ζ' / 4) * (h : ℝ) ≤
      R ^ 2 * torusY d L U h := by
    let q : ℕ := ⌈M * R⌉₊
    let w : ℕ := ⌈Real.sqrt M * R⌉₊
    have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
    have hwq : w ≤ q := by
      refine Nat.ceil_mono ?_
      have hsq : Real.sqrt M ≤ M := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      exact mul_le_mul_of_nonneg_right hsq hR_pos.le
    have h2qL : 2 * q < L := by
      have hq_lt : (q : ℝ) < M * R + 1 := Nat.ceil_lt_add_one (by positivity)
      have : (2 * q : ℝ) < (L : ℝ) := by dsimp only [C_ζ] at hLR; nlinarith
      exact_mod_cast this
    -- Pick a near-ground state `ρ` with `stateDopingY ρ ≤ torusY + (ζ'/8) h / R^2`
    have hδ : 0 < (ζ' / 8) * (h : ℝ) / R ^ 2 := by positivity
    obtain ⟨ρ, hpos, htr, hsupp, hρY⟩ :=
      CellMeas.exists_near_ground_pure d L h U ((ζ' / 8) * (h : ℝ) / R ^ 2) hhN hδ
    obtain ⟨K_box, M_loc, p_loc, n_box, hp0, hp1, hnsum, hdrop, _, hsum_lb⟩ :=
      hbox_M L h w U ρ hL hU_pos hR_R1 hw1 hwq h2qL hh1 hhN hpos htr hsupp
    -- Concavity: `∑_{n ≥ 1} n^{1 - 1/d} ≥ (∑ n)^{1 - 1/d} ≥ (∑ n) * h^{-1/d}`
    have hsurf_alpha : ∀ α : Fin M_loc,
        (∑ b, (n_box α b : ℝ)) * (h : ℝ) ^ (-(1 / d.toReal)) ≤
          ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) ^ (1 - 1 / d.toReal) := by
      intro α
      set S_α : ℝ := ∑ b, (n_box α b : ℝ)
      have hS_nn : 0 ≤ S_α := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hS_le : S_α ≤ (h : ℝ) := by dsimp only [S_α]; exact_mod_cast hnsum α
      have hS_eq : ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) = S_α := by
        dsimp only [S_α]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hb => ?_
        have h0 : n_box α b = 0 := by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb; omega
        simp [h0]
      have h1 : S_α ^ (1 - 1 / d.toReal) ≤
          ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) ^ (1 - 1 / d.toReal) := by
        rw [← hS_eq]
        exact rpow_subadditive_sum_pos _ hθ0 hθ1 _ (fun _ _ => Nat.cast_nonneg _)
      have h2 : S_α * (h : ℝ) ^ (-(1 / d.toReal)) ≤ S_α ^ (1 - 1 / d.toReal) := by
        by_cases hS0 : S_α = 0
        · rw [hS0, zero_mul, Real.zero_rpow hθ0.ne']
        · have hSpos : 0 < S_α := lt_of_le_of_ne hS_nn (Ne.symm hS0)
          have hpow : (h : ℝ) ^ (-(1 / d.toReal)) ≤ S_α ^ (-(1 / d.toReal)) := by
            rw [Real.rpow_neg hh_pos.le, Real.rpow_neg hSpos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hSpos _)
              (Real.rpow_le_rpow hSpos.le hS_le (by positivity))
          calc S_α * (h : ℝ) ^ (-(1 / d.toReal))
              ≤ S_α * S_α ^ (-(1 / d.toReal)) := mul_le_mul_of_nonneg_left hpow hSpos.le
            _ = S_α ^ (1 : ℝ) * S_α ^ (-(1 / d.toReal)) := by rw [Real.rpow_one]
            _ = S_α ^ (1 - 1 / d.toReal) := by rw [← Real.rpow_add hSpos, sub_eq_add_neg]
      exact h2.trans h1
    have hsum_all_eq : ∀ α, ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) = ∑ b, (n_box α b : ℝ) := by
      intro α; refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hb => ?_
      have : n_box α b = 0 := by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb; omega
      simp [this]
    -- Combine with `E(h - S) ≤ C_loc (w/q) h ≤ 2 C_loc M^{-1/2} h`
    have hw_div_q : (w : ℝ) / (q : ℝ) ≤ 2 / Real.sqrt M := by
      have hw_lt : (w : ℝ) < Real.sqrt M * R + 1 := Nat.ceil_lt_add_one (by positivity)
      have hq_ge : M * R ≤ (q : ℝ) := Nat.le_ceil _
      have hsqM : 1 ≤ Real.sqrt M := by rw [Real.le_sqrt zero_le_one (by positivity)]; linarith only [hM4]
      have hw_le2 : (w : ℝ) ≤ 2 * Real.sqrt M * R := by nlinarith only [hw_lt, hsqM, hR_4]
      have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by positivity) hq_ge
      rw [div_le_div_iff₀ hq_pos (Real.sqrt_pos.mpr (by positivity))]
      have hsq : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt (by positivity)
      nlinarith only [hw_le2, hq_ge, hsq, hsqM, hR_4]
    have hR2_div_wq : R ^ 2 / ((w : ℝ) * (q : ℝ)) ≤ 1 / (M * Real.sqrt M) := by
      have hw_ge : Real.sqrt M * R ≤ (w : ℝ) := Nat.le_ceil _
      have hq_ge : M * R ≤ (q : ℝ) := Nat.le_ceil _
      have hprod : M * Real.sqrt M * R ^ 2 ≤ (w : ℝ) * (q : ℝ) := by
        have := mul_le_mul hw_ge hq_ge (by positivity) (by positivity)
        linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hM_err : (kappaConst d + c₂) * (C_loc * ((w : ℝ) / (q : ℝ))) +
        C_loc * (R ^ 2 / ((w : ℝ) * (q : ℝ))) ≤ ζ' / 4 := by
      have hinv1 : 1 / (M * Real.sqrt M) ≤ 1 / Real.sqrt M := by
        rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr (by positivity))]
        nlinarith only [hM1, Real.sqrt_pos.mpr (show 0 < M by positivity)]
      have hle : (kappaConst d + c₂) * (C_loc * ((w : ℝ) / (q : ℝ))) +
          C_loc * (R ^ 2 / ((w : ℝ) * (q : ℝ))) ≤ K_M / Real.sqrt M := by
        have h1 : (kappaConst d + c₂) * (C_loc * ((w : ℝ) / (q : ℝ))) ≤
            (kappaConst d + c₂) * (C_loc * (2 / Real.sqrt M)) := by gcongr
        have h2 : C_loc * (R ^ 2 / ((w : ℝ) * (q : ℝ))) ≤ C_loc * (1 / Real.sqrt M) :=
          mul_le_mul_of_nonneg_left (hR2_div_wq.trans hinv1) hCloc.le
        have hkm : (kappaConst d + c₂) * (C_loc * (2 / Real.sqrt M)) + C_loc * (1 / Real.sqrt M) =
            K_M / Real.sqrt M := by dsimp only [K_M]; ring
        linarith only [h1, h2, hkm]
      have hK_le : K_M / Real.sqrt M ≤ ζ' / 4 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        have := (div_le_iff₀ hζ'0).mp hM_sqrt
        linarith only [this]
      exact hle.trans hK_le
    have hbdry_err : C_loc * (2 * M) ^ (d.toNat - 1) / R ≤ ζ' / 8 := by
      rw [div_le_iff₀ hR_pos]
      have := (div_le_iff₀ hζ'0).mp hR_bdry
      linarith only [this]
    have hneg_le1 : (h : ℝ) ^ (-(1 / d.toReal)) ≤ 1 := by
      rw [Real.rpow_neg hh_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast hh1) (by positivity))
    have hh_rpow : (h : ℝ) * (h : ℝ) ^ (-(1 / d.toReal)) = (h : ℝ) ^ (1 - 1 / d.toReal) := by
      conv_lhs => left; rw [← Real.rpow_one (h : ℝ)]
      rw [← Real.rpow_add hh_pos, sub_eq_add_neg]
    -- Lower bound the averaged sum
    have havg_ge : kappaConst d * (h : ℝ) + c₂ * (h : ℝ) ^ (1 - 1 / d.toReal) -
        (kappaConst d + c₂) * (C_loc * ((w : ℝ) / (q : ℝ))) * (h : ℝ) ≤
        ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
          (kappaConst d * (n_box α b : ℝ) + c₂ * (n_box α b : ℝ) ^ (1 - 1 / d.toReal)) := by
      have hpt : ∀ α : Fin M_loc,
          (kappaConst d + c₂ * (h : ℝ) ^ (-(1 / d.toReal))) * (∑ b, (n_box α b : ℝ)) ≤
          ∑ b with 1 ≤ n_box α b,
            (kappaConst d * (n_box α b : ℝ) + c₂ * (n_box α b : ℝ) ^ (1 - 1 / d.toReal)) := by
        intro α
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_all_eq α]
        have h1 := mul_le_mul_of_nonneg_left (hsurf_alpha α) hc₂.le
        linarith
      have hsum1 := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hpt α) (hp0 α)
      have hES : (h : ℝ) - C_loc * ((w : ℝ) / (q : ℝ)) * (h : ℝ) ≤
          ∑ α, p_loc α * ∑ b, (n_box α b : ℝ) := by
        have hdiff : ∑ α, p_loc α * ((h : ℝ) - ∑ b, (n_box α b : ℝ)) =
            (h : ℝ) - ∑ α, p_loc α * ∑ b, (n_box α b : ℝ) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
        linarith
      have hcoeff_nn : 0 ≤ kappaConst d + c₂ * (h : ℝ) ^ (-(1 / d.toReal)) := by positivity
      have hcoeff_le : kappaConst d + c₂ * (h : ℝ) ^ (-(1 / d.toReal)) ≤ kappaConst d + c₂ := by
        nlinarith
      have h2 := mul_le_mul_of_nonneg_left hES hcoeff_nn
      have hrew_l : ∑ α, p_loc α * ((kappaConst d + c₂ * (h : ℝ) ^ (-(1 / d.toReal))) *
          ∑ b, (n_box α b : ℝ)) =
          (kappaConst d + c₂ * (h : ℝ) ^ (-(1 / d.toReal))) *
            ∑ α, p_loc α * ∑ b, (n_box α b : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => by ring
      rw [hrew_l] at hsum1
      have h3 : (kappaConst d + c₂ * (h : ℝ) ^ (-(1 / d.toReal))) *
          (C_loc * ((w : ℝ) / (q : ℝ)) * (h : ℝ)) ≤
          (kappaConst d + c₂) * (C_loc * ((w : ℝ) / (q : ℝ))) * (h : ℝ) := by
        have hnn : 0 ≤ C_loc * ((w : ℝ) / (q : ℝ)) * (h : ℝ) := by positivity
        nlinarith
      have h4 : (kappaConst d + c₂ * (h : ℝ) ^ (-(1 / d.toReal))) * (h : ℝ) =
          kappaConst d * (h : ℝ) + c₂ * (h : ℝ) ^ (1 - 1 / d.toReal) := by
        rw [add_mul, mul_assoc, mul_comm ((h : ℝ) ^ _), hh_rpow]
      linarith
    have hρY_scaled : R ^ 2 * stateDopingY d L U h ρ ≤ R ^ 2 * torusY d L U h + (ζ' / 8) * (h : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hρY (sq_nonneg R)
      have h2 : R ^ 2 * ((ζ' / 8) * (h : ℝ) / R ^ 2) = (ζ' / 8) * (h : ℝ) := by
        field_simp [hR_pos.ne']
      linarith
    have hR2wq_eq : C_loc * R ^ 2 / ((w : ℝ) * (q : ℝ)) = C_loc * (R ^ 2 / ((w : ℝ) * (q : ℝ))) := by ring
    rw [hR2wq_eq] at hsum_lb
    have hcomb : (ζ' / 4 + C_loc * (2 * M) ^ (d.toNat - 1) / R +
        C_loc * (R ^ 2 / ((w : ℝ) * (q : ℝ))) +
        (kappaConst d + c₂) * (C_loc * ((w : ℝ) / (q : ℝ)))) * (h : ℝ) ≤
        (5 / 8 : ℝ) * ζ' * (h : ℝ) := by
      have h1 : ζ' / 4 + C_loc * (2 * M) ^ (d.toNat - 1) / R +
          C_loc * (R ^ 2 / ((w : ℝ) * (q : ℝ))) +
          (kappaConst d + c₂) * (C_loc * ((w : ℝ) / (q : ℝ))) ≤ (5 / 8 : ℝ) * ζ' := by
        linarith only [hM_err, hbdry_err]
      exact mul_le_mul_of_nonneg_right h1 hh_pos.le
    linarith only [havg_ge, hsum_lb, hρY_scaled, hcomb,
      show (ζ' / 4 + C_loc * (2 * M) ^ (d.toNat - 1) / R +
          C_loc * (R ^ 2 / ((w : ℝ) * (q : ℝ))) +
          (kappaConst d + c₂) * (C_loc * ((w : ℝ) / (q : ℝ)))) * (h : ℝ) =
        (ζ' / 4 + C_loc * (2 * M) ^ (d.toNat - 1) / R +
          C_loc * (R ^ 2 / ((w : ℝ) * (q : ℝ)))) * (h : ℝ) +
        (kappaConst d + c₂) * (C_loc * ((w : ℝ) / (q : ℝ))) * (h : ℝ) by ring]
  rcases hZ with rfl | rfl
  · -- `Z = torusX`: use `hcmp` (`|X_h - Y_h| ≤ C_cmp h U^{-2/(d+1)}`)
    have hXY := hcmp L U h hL hU_cmp hh1 hhN
    have hXge : torusY d L U h - C_cmp * (h : ℝ) * U ^ (-(2 : ℝ) / (d.toReal + 1)) ≤ torusX d L U h := by
      linarith only [(abs_le.mp hXY).1]
    have hRU : R ^ 2 * U ^ (-(2 : ℝ) / (d.toReal + 1)) ≤ R ^ (-(2 : ℝ) / (d.toReal + 1)) := by
      rw [U_eq_four_polaronR_pow d hU_pos,
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg hR_pos.le _),
        ← Real.rpow_mul hR_pos.le]
      have h4le : (4 : ℝ) ^ (-(2 : ℝ) / (d.toReal + 1)) ≤ 1 := by
        rw [show -(2 : ℝ) / (d.toReal + 1) = -(2 / (d.toReal + 1)) by ring, Real.rpow_neg (by norm_num)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (by positivity))
      have hexp : 2 + (d.toReal + 2) * (-(2 : ℝ) / (d.toReal + 1)) = -(2 : ℝ) / (d.toReal + 1) := by
        field_simp [(show d.toReal + 1 ≠ 0 by linarith)]; ring
      calc R ^ 2 * ((4 : ℝ) ^ (-(2 : ℝ) / (d.toReal + 1)) * R ^ ((d.toReal + 2) * (-(2 : ℝ) / (d.toReal + 1))))
          = (4 : ℝ) ^ (-(2 : ℝ) / (d.toReal + 1)) * (R ^ (2 : ℝ) * R ^ ((d.toReal + 2) * (-(2 : ℝ) / (d.toReal + 1)))) := by
            rw [Real.rpow_two]; ring
        _ = (4 : ℝ) ^ (-(2 : ℝ) / (d.toReal + 1)) * R ^ (-(2 : ℝ) / (d.toReal + 1)) := by
            rw [← Real.rpow_add hR_pos, hexp]
        _ ≤ 1 * R ^ (-(2 : ℝ) / (d.toReal + 1)) :=
            mul_le_mul_of_nonneg_right h4le (Real.rpow_nonneg hR_pos.le _)
        _ = R ^ (-(2 : ℝ) / (d.toReal + 1)) := one_mul _
    have hCcmp_err : C_cmp * R ^ (-(2 : ℝ) / (d.toReal + 1)) ≤ ζ' / 4 := by
      have hpow := Real.rpow_le_rpow (by positivity) hR_cmp (by positivity : 0 ≤ (2 : ℝ) / (d.toReal + 1))
      rw [← Real.rpow_mul (by positivity)] at hpow
      have hexp : (d.toReal + 1) / 2 * (2 / (d.toReal + 1)) = 1 := by
        field_simp [(show d.toReal + 1 ≠ 0 by linarith)]
      rw [hexp, Real.rpow_one] at hpow
      rw [show -(2 : ℝ) / (d.toReal + 1) = -(2 / (d.toReal + 1)) by ring, Real.rpow_neg hR_pos.le]
      have hinv : (R ^ (2 / (d.toReal + 1)))⁻¹ ≤ (4 * C_cmp / ζ')⁻¹ := inv_anti₀ (by positivity) hpow
      calc C_cmp * (R ^ (2 / (d.toReal + 1)))⁻¹
          ≤ C_cmp * (4 * C_cmp / ζ')⁻¹ := mul_le_mul_of_nonneg_left hinv hCcmp.le
        _ = ζ' / 4 := by field_simp [hCcmp.ne', hζ'0.ne']
    have hmul := mul_le_mul_of_nonneg_left hXge (sq_nonneg R)
    have herr : R ^ 2 * (C_cmp * (h : ℝ) * U ^ (-(2 : ℝ) / (d.toReal + 1))) ≤ (ζ' / 4) * (h : ℝ) := by
      calc R ^ 2 * (C_cmp * (h : ℝ) * U ^ (-(2 : ℝ) / (d.toReal + 1)))
          = C_cmp * (R ^ 2 * U ^ (-(2 : ℝ) / (d.toReal + 1))) * (h : ℝ) := by ring
        _ ≤ C_cmp * R ^ (-(2 : ℝ) / (d.toReal + 1)) * (h : ℝ) := by gcongr
        _ ≤ (ζ' / 4) * (h : ℝ) := mul_le_mul_of_nonneg_right hCcmp_err hh_pos.le
    nlinarith
  · -- `Z = torusY`
    nlinarith

/-- **Theorem 1.1 (Volume and surface bounds for `X_h` and `Y_h`).** -/
theorem theorem_1_1_proved (d : Dim) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ < C₀ ∧
      ∀ ζ : ℝ, 0 < ζ → ∃ U_ζ C_ζ : ℝ, 0 < U_ζ ∧ 0 < C_ζ ∧
        ∀ (L : ℕ) [NeZero L] (U : ℝ), IsEvenTorusSize L → U_ζ ≤ U →
          C_ζ * polaronR d U ≤ (L : ℝ) →
          (∀ h : ℕ, 1 ≤ h → h ≤ torusSites d L →
            ∀ Z : ℝ, Z = torusX d L U h ∨ Z = torusY d L U h →
              kappaConst d * (h : ℝ) + c₀ * (h : ℝ) ^ (1 - 1 / d.toReal) - ζ * (h : ℝ) ≤
                polaronR d U ^ 2 * Z) ∧
          (∀ h : ℕ, 1 ≤ h →
            (h : ℝ) < rhoStarConst d * polaronR d U ^ (-d.toReal) * (torusSites d L : ℝ) →
              polaronR d U ^ 2 * torusX d L U h ≤
                kappaConst d * (h : ℝ) + C₀ * (h : ℝ) ^ (1 - 1 / d.toReal) + ζ * (h : ℝ) ∧
              polaronR d U ^ 2 * torusY d L U h ≤
                kappaConst d * (h : ℝ) + C₀ * (h : ℝ) ^ (1 - 1 / d.toReal)) := by
  obtain ⟨c₀, hc₀, hlo⟩ := energy_lower_bound d
  obtain ⟨C₁, hC₁, hup⟩ := Sec6.energy_upper_bound d
  let C₀ : ℝ := max C₁ (c₀ + 1)
  refine ⟨c₀, C₀, hc₀, lt_of_lt_of_le (by linarith) (le_max_right _ _), fun ζ hζ => ?_⟩
  obtain ⟨U₁, C_ζ₁, hU₁, hC_ζ₁, hlo'⟩ := hlo ζ hζ
  obtain ⟨U₂, C_ζ₂, hU₂, hC_ζ₂, hup'⟩ := hup ζ hζ
  refine ⟨max U₁ U₂, max C_ζ₁ C_ζ₂, lt_max_of_lt_left hU₁, lt_max_of_lt_left hC_ζ₁,
    fun L _ U hL hU hLR => ?_⟩
  have hU_pos : 0 < U := lt_of_lt_of_le (lt_max_of_lt_left hU₁) hU
  have hR_nn : 0 ≤ polaronR d U := (polaronR_pos d hU_pos).le
  have hLR₁ : C_ζ₁ * polaronR d U ≤ (L : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hR_nn).trans hLR
  have hLR₂ : C_ζ₂ * polaronR d U ≤ (L : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hR_nn).trans hLR
  refine ⟨hlo' L U hL ((le_max_left _ _).trans hU) hLR₁, fun h hh1 hhlt => ?_⟩
  obtain ⟨hX, hY⟩ := hup' L U hL ((le_max_right _ _).trans hU) hLR₂ h hh1 hhlt
  have hC1_le : C₁ ≤ C₀ := le_max_left _ _
  have hr_nn : 0 ≤ (h : ℝ) ^ (1 - 1 / d.toReal) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact ⟨by nlinarith, by nlinarith⟩

/-- **Corollary 1.2 (Every low doping at fixed repulsion).** -/
theorem corollary_1_2_proved (d : Dim) (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ U_ζ : ℝ, 0 < U_ζ ∧ ∀ U : ℝ, U_ζ ≤ U →
      ∀ (L h : ℕ → ℕ) [∀ n, NeZero (L n)],
        (∀ n, IsEvenTorusSize (L n)) →
        Tendsto L atTop atTop →
        Tendsto h atTop atTop →
        (∀ n, 1 ≤ h n ∧
          (h n : ℝ) < rhoStarConst d * polaronR d U ^ (-d.toReal) * (torusSites d (L n) : ℝ)) →
        let fX := fun n => polaronR d U ^ 2 * torusX d (L n) U (h n) / (h n : ℝ)
        let fY := fun n => polaronR d U ^ 2 * torusY d (L n) U (h n) / (h n : ℝ)
        (Filter.IsBoundedUnder (· ≤ ·) atTop fX ∧ Filter.IsBoundedUnder (· ≥ ·) atTop fX ∧
          kappaConst d - ζ ≤ Filter.liminf fX atTop ∧
          Filter.liminf fX atTop ≤ Filter.limsup fX atTop ∧
          Filter.limsup fX atTop ≤ kappaConst d + ζ) ∧
        (Filter.IsBoundedUnder (· ≤ ·) atTop fY ∧ Filter.IsBoundedUnder (· ≥ ·) atTop fY ∧
          kappaConst d - ζ ≤ Filter.liminf fY atTop ∧
          Filter.liminf fY atTop ≤ Filter.limsup fY atTop ∧
          Filter.limsup fY atTop ≤ kappaConst d + ζ) :=
  Sec1.corollary_1_2_of_main d (theorem_1_1_proved d) (Sec1.rhoStar_lt_one d) ζ hζ

/-- **Corollary 1.3 (A fixed number of holes).** -/
theorem corollary_1_3_proved (d : Dim) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ < C₀ ∧
      ∀ (j : ℕ), 1 ≤ j →
        ∀ (L : ℕ → ℕ) [∀ n, NeZero (L n)] (U : ℕ → ℝ),
          (∀ n, IsEvenTorusSize (L n)) →
          (∀ n, 0 < U n) →
          Tendsto (fun n => polaronR d (U n)) atTop atTop →
          Tendsto (fun n => (L n : ℝ) / polaronR d (U n)) atTop atTop →
          let fX := fun n => polaronR d (U n) ^ 2 * torusX d (L n) (U n) j
          let fY := fun n => polaronR d (U n) ^ 2 * torusY d (L n) (U n) j
          (Filter.IsBoundedUnder (· ≤ ·) atTop fX ∧ Filter.IsBoundedUnder (· ≥ ·) atTop fX ∧
            kappaConst d * (j : ℝ) + c₀ * (j : ℝ) ^ (1 - 1 / d.toReal) ≤ Filter.liminf fX atTop ∧
            Filter.liminf fX atTop ≤ Filter.limsup fX atTop ∧
            Filter.limsup fX atTop ≤ kappaConst d * (j : ℝ) + C₀ * (j : ℝ) ^ (1 - 1 / d.toReal)) ∧
          (Filter.IsBoundedUnder (· ≤ ·) atTop fY ∧ Filter.IsBoundedUnder (· ≥ ·) atTop fY ∧
            kappaConst d * (j : ℝ) + c₀ * (j : ℝ) ^ (1 - 1 / d.toReal) ≤ Filter.liminf fY atTop ∧
            Filter.liminf fY atTop ≤ Filter.limsup fY atTop ∧
            Filter.limsup fY atTop ≤ kappaConst d * (j : ℝ) + C₀ * (j : ℝ) ^ (1 - 1 / d.toReal)) :=
  Sec1.corollary_1_3_of_main d (theorem_1_1_proved d) (Sec1.rhoStar_lt_one d)

/-- **Corollary 1.6 (The jump of the chemical potential at half filling).** -/
theorem corollary_1_6_proved (d : Dim) (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ U_ζ : ℝ, 0 < U_ζ ∧ ∀ U : ℝ, U_ζ ≤ U →
      ∀ (L h : ℕ → ℕ) [∀ n, NeZero (L n)],
        (∀ n, IsEvenTorusSize (L n)) →
        Tendsto L atTop atTop →
        Tendsto h atTop atTop →
        Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 0) →
        ∀ᶠ n : ℕ in atTop,
          |(torusE d (L n) U (h n) + torusEMinus d (L n) U (h n) - 2 * torusE d (L n) U 0) /
              (h n : ℝ) -
            (U - 4 * d.toReal + 2 * kappaConst d * polaronR d U ^ (-2 : ℤ))| ≤
            3 * ζ * polaronR d U ^ (-2 : ℤ) :=
  Sec1.corollary_1_6_of_fixed d
    (fun ζ' hζ' => by
      obtain ⟨U_ζ, hU_ζ, hfix⟩ := corollary_1_2_proved d ζ' hζ'
      exact ⟨U_ζ, hU_ζ, fun U hU L h _ hL hLtop hhtop hh => (hfix U hU L h hL hLtop hhtop hh).1⟩)
    ζ hζ

/-! ## Corollary 1.4 (`cor:clusters`, Section 7.1, parts (a) and (b)) -/

private lemma expectedIsolatedHoles_anti {d L : ℕ} [NeZero L] {r₁ r₂ H : ℝ} (hr : r₁ ≤ r₂)
    {ρ : Module.End ℂ (Fock (Site d L × Fin 2))} (hpos : ρ.IsPositive) :
    expectedIsolatedHoles r₂ H ρ ≤ expectedIsolatedHoles r₁ H ρ := by
  unfold expectedIsolatedHoles
  refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ (basisProb_nonneg hpos S)
  exact_mod_cast Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, lt_of_le_of_lt ?_ hx.2⟩
    exact_mod_cast Finset.card_le_card (fun y hy => by
      simp only [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, hy.2.trans hr⟩))

private lemma expectedIsolatedHoles_zero_of_lt_one {d L : ℕ} [NeZero L] {r H : ℝ}
    (hr : 0 ≤ r) (hH : H ≤ 1) (ρ : Module.End ℂ (Fock (Site d L × Fin 2))) :
    expectedIsolatedHoles r H ρ = 0 := by
  unfold expectedIsolatedHoles
  refine Finset.sum_eq_zero fun S _ => ?_
  have h0 : isolatedHoleCount r H S = 0 := by
    rw [isolatedHoleCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    push Not
    have hmem : x ∈ (emptySites S).filter (fun y => (torusMaxDist x y : ℝ) ≤ r) := by
      refine Finset.mem_filter.mpr ⟨hx, ?_⟩
      have hxx : torusMaxDist x x = 0 := by
        unfold torusMaxDist
        exact Nat.eq_zero_of_le_zero (Finset.sup_le fun j _ => by simp)
      rw [hxx, Nat.cast_zero]; exact hr
    have hge1 : 1 ≤ nearbyHoleCount r S x := Finset.card_pos.mpr ⟨x, hmem⟩
    have hge1' : (1 : ℝ) ≤ (nearbyHoleCount r S x : ℝ) := by exact_mod_cast hge1
    linarith
  simp [h0]

private lemma sum_lt_H_le_H_rpow_mul {ι : Type*} (s : Finset ι) (d : Dim) {H : ℝ} (hH : 0 ≤ H)
    (n : ι → ℕ) :
    ∑ b ∈ s.filter (fun b => (n b : ℝ) < H), (n b : ℝ) ≤
      H ^ (1 / d.toReal) * ∑ b ∈ s.filter (fun b => 1 ≤ n b), (n b : ℝ) ^ (1 - 1 / d.toReal) := by
  have hd_pos := dim_toReal_pos d
  rw [Finset.mul_sum]
  calc ∑ b ∈ s.filter (fun b => (n b : ℝ) < H), (n b : ℝ)
      = ∑ b ∈ (s.filter (fun b => (n b : ℝ) < H)).filter (fun b => 1 ≤ n b), (n b : ℝ) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun b hb hnot => ?_
        simp only [Finset.mem_filter, not_and] at hnot
        have : ¬1 ≤ n b := hnot (Finset.mem_filter.mp hb)
        have : n b = 0 := by omega
        simp [this]
    _ ≤ ∑ b ∈ (s.filter (fun b => (n b : ℝ) < H)).filter (fun b => 1 ≤ n b),
          H ^ (1 / d.toReal) * (n b : ℝ) ^ (1 - 1 / d.toReal) := by
        refine Finset.sum_le_sum fun b hb => ?_
        simp only [Finset.mem_filter] at hb
        have hnpos : (0 : ℝ) < (n b : ℝ) := by exact_mod_cast hb.2
        have hpow : (n b : ℝ) ^ (1 / d.toReal) ≤ H ^ (1 / d.toReal) :=
          Real.rpow_le_rpow hnpos.le hb.1.2.le (by positivity)
        have hsplit : (n b : ℝ) = (n b : ℝ) ^ (1 / d.toReal) * (n b : ℝ) ^ (1 - 1 / d.toReal) := by
          rw [← Real.rpow_add hnpos, add_sub_cancel, Real.rpow_one]
        conv_lhs => rw [hsplit]
        exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hnpos.le _)
    _ ≤ ∑ b ∈ s.filter (fun b => 1 ≤ n b), H ^ (1 / d.toReal) * (n b : ℝ) ^ (1 - 1 / d.toReal) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro b hb
        simp only [Finset.mem_filter] at hb ⊢
        exact ⟨hb.1.1, hb.2⟩

set_option maxHeartbeats 800000 in
/-- **Corollary 1.4 (Clusters in `H_{tJ}` ground states, parts (a) and (b)).** -/
theorem corollary_1_4_proved (d : Dim) :
    (∀ (H : ℕ), 1 ≤ H → ∀ ζ : ℝ, 0 < ζ →
      ∃ (R₀ M : ℝ) (h₀ : ℕ), 0 < R₀ ∧ 0 < M ∧
        ∀ (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ)
          (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
          IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U → M * polaronR d U ≤ (L : ℝ) →
          h₀ ≤ h → h ≤ torusSites d L →
          (h : ℝ) < rhoStarConst d * polaronR d U ^ (-d.toReal) * (torusSites d L : ℝ) →
          IsTJGround d L U h ρ →
          expectedIsolatedHoles (M * polaronR d U) (H : ℝ) ρ ≤ ζ * (h : ℝ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ), 1 ≤ j → ∃ R_j : ℝ, 0 < R_j ∧
      ∀ (L : ℕ) [NeZero L] (U : ℝ)
        (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
        IsEvenTorusSize L → 0 < U → R_j ≤ polaronR d U → R_j * polaronR d U ≤ (L : ℝ) →
        j ≤ torusSites d L → IsTJGround d L U j ρ →
        ∀ ε : ℝ, 0 < ε →
          expectedIsolatedHoles (C * (j : ℝ) ^ (1 / d.toReal) * polaronR d U) (ε * (j : ℝ)) ρ ≤
            C * ε ^ (1 / d.toReal) * (j : ℝ)) := by
  obtain ⟨c₂, C_loc, hc₂, hCloc, hboxes⟩ := localized_sum_boxes_lower d
  obtain ⟨C₀, hC₀, hup⟩ := Sec6.energy_upper_bound d
  obtain ⟨U_up, C_up, hUup, hCup, hup_bd⟩ := hup 1 zero_lt_one
  have hκ_pos := kappaConst_pos d
  have hρ_pos := rhoStarConst_pos d
  have hd_pos := dim_toReal_pos d
  have hd_ge2 : (2 : ℝ) ≤ d.toReal := by cases d <;> norm_num [Dim.toReal]
  constructor
  · -- Part (a)
    intro H hH1 ζ hζ
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
    have hHpow_pos : 0 < (H : ℝ) ^ (1 / d.toReal) := Real.rpow_pos_of_pos hH_pos _
    let ζ' : ℝ := min (1 / 2) (c₂ * ζ / (4 * (H : ℝ) ^ (1 / d.toReal)))
    have hζ'0 : 0 < ζ' := lt_min (by norm_num) (by positivity)
    have hζ'1 : ζ' < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let K_M : ℝ := 2 * kappaConst d * C_loc + C_loc
    have hKM_pos : 0 < K_M := by positivity
    let M₁ : ℝ := max 4 (max ((8 * C_loc / ζ) ^ 2) ((4 * K_M / ζ') ^ 2))
    have hM₁4 : 4 ≤ M₁ := le_max_left _ _
    have hM₁1 : 1 ≤ M₁ := by linarith
    obtain ⟨R₁, hR₁, hbox_M₁⟩ := hboxes M₁ (ζ' / 4) hM₁1 (by positivity) (by linarith)
    let R_up : ℝ := (U_up / 4) ^ ((1 : ℝ) / (d.toReal + 2)) + 1
    let R₀ : ℝ := max R₁ (max 4 (max R_up (4 * C_loc * (2 * M₁) ^ (d.toNat - 1) / ζ')))
    let M : ℝ := max (4 * M₁ + 2) C_up
    let h₀ : ℕ := max 1 (Nat.ceil ((4 * C₀ * (H : ℝ) ^ (1 / d.toReal) / (c₂ * ζ)) ^ d.toReal))
    refine ⟨R₀, M, h₀, by positivity, by positivity, ?_⟩
    intro L _ U h ρ hL hU hR_ge hLR hh₀ hhN hhlt hgr
    set R := polaronR d U
    have hR_R1 : R₁ ≤ R := (le_max_left _ _).trans hR_ge
    have hR4 : 4 ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR_ge
    have hR_up : R_up ≤ R := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hR_ge
    have hR_bdry : 4 * C_loc * (2 * M₁) ^ (d.toNat - 1) / ζ' ≤ R :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hR_ge
    have hR_pos : 0 < R := by linarith
    have hh1 : 1 ≤ h := (le_max_left _ _).trans hh₀
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
    have hU_ge_up : U_up ≤ U := by
      rw [U_eq_four_polaronR_pow d hU]
      have h1 : (U_up / 4) ^ ((1 : ℝ) / (d.toReal + 2)) ≤ R := by dsimp only [R_up] at hR_up; linarith
      have hpow := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ d.toReal + 2)
      rw [← Real.rpow_mul (by positivity)] at hpow
      have hexp : (1 : ℝ) / (d.toReal + 2) * (d.toReal + 2) = 1 := by
        field_simp [(show d.toReal + 2 ≠ 0 by linarith)]
      rw [hexp, Real.rpow_one] at hpow
      linarith
    have hLR_up : C_up * R ≤ (L : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hR_pos.le).trans hLR
    have hY_up := (hup_bd L U hL hU_ge_up hLR_up h hh1 hhlt).2
    let q : ℕ := ⌈M₁ * R⌉₊
    let w : ℕ := ⌈Real.sqrt M₁ * R⌉₊
    have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
    have hwq : w ≤ q := Nat.ceil_mono (mul_le_mul_of_nonneg_right
      (by rw [Real.sqrt_le_left (by positivity)]; nlinarith) hR_pos.le)
    have hq_lt : (q : ℝ) < M₁ * R + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2q_le_MR : ((2 * q : ℕ) : ℝ) ≤ M * R := by
      have h1 : (4 * M₁ + 2) * R ≤ M * R := mul_le_mul_of_nonneg_right (le_max_left _ _) hR_pos.le
      push_cast; nlinarith
    have h2qL : 2 * q < L := by
      have h1 : (4 * M₁ + 2) * R ≤ (L : ℝ) :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hR_pos.le).trans hLR
      have : (2 * q : ℝ) < (L : ℝ) := by nlinarith
      exact_mod_cast this
    obtain ⟨K_box, M_loc, p_loc, n_box, hp0, hp1, hnsum, hdrop, hiso, hsum_lb⟩ :=
      hbox_M₁ L h w U ρ hL hU hR_R1 hw1 hwq h2qL hh1 hhN hgr.1 hgr.2.1 hgr.2.2.1
    have hYeq : stateDopingY d L U h ρ = torusY d L U h := by
      unfold stateDopingY torusY excessY torusF tJEnergy; rw [hgr.2.2.2]; ring
    rw [hYeq] at hsum_lb
    have hw_div_q : (w : ℝ) / (q : ℝ) ≤ 2 / Real.sqrt M₁ := by
      have hw_lt : (w : ℝ) < Real.sqrt M₁ * R + 1 := Nat.ceil_lt_add_one (by positivity)
      have hq_ge : M₁ * R ≤ (q : ℝ) := Nat.le_ceil _
      have hsqM : 1 ≤ Real.sqrt M₁ := by rw [Real.le_sqrt zero_le_one (by positivity)]; linarith
      have hw_le2 : (w : ℝ) ≤ 2 * Real.sqrt M₁ * R := by nlinarith
      have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by positivity) hq_ge
      rw [div_le_div_iff₀ hq_pos (Real.sqrt_pos.mpr (by positivity))]
      have hsq : Real.sqrt M₁ * Real.sqrt M₁ = M₁ := Real.mul_self_sqrt (by positivity)
      nlinarith
    have hR2_div_wq : R ^ 2 / ((w : ℝ) * (q : ℝ)) ≤ 1 / Real.sqrt M₁ := by
      have hw_ge : Real.sqrt M₁ * R ≤ (w : ℝ) := Nat.le_ceil _
      have hq_ge : M₁ * R ≤ (q : ℝ) := Nat.le_ceil _
      have hprod : Real.sqrt M₁ * R ^ 2 ≤ (w : ℝ) * (q : ℝ) := by
        have h1 := mul_le_mul hw_ge hq_ge (by positivity) (by positivity)
        have h2 : Real.sqrt M₁ * R ^ 2 ≤ Real.sqrt M₁ * R * (M₁ * R) := by
          have hsq_pos : 0 < Real.sqrt M₁ * R ^ 2 := by positivity
          nlinarith only [hM₁1, hsq_pos, show Real.sqrt M₁ * R * (M₁ * R) = M₁ * (Real.sqrt M₁ * R ^ 2) by ring]
        linarith only [h1, h2]
      rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr (by positivity))]
      linarith only [hprod, show R ^ 2 * Real.sqrt M₁ = Real.sqrt M₁ * R ^ 2 by ring]
    have hM1_sq_drop : 8 * C_loc / ζ ≤ Real.sqrt M₁ := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      exact (le_max_left _ _).trans (le_max_right _ _)
    have hM1_sq_en : 4 * K_M / ζ' ≤ Real.sqrt M₁ := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      exact (le_max_right _ _).trans (le_max_right _ _)
    have hdrop_le : C_loc * ((w : ℝ) / (q : ℝ)) ≤ ζ / 4 := by
      have h1 : C_loc * ((w : ℝ) / (q : ℝ)) ≤ 2 * C_loc / Real.sqrt M₁ := by
        have hmul := mul_le_mul_of_nonneg_left hw_div_q hCloc.le
        have heq : C_loc * (2 / Real.sqrt M₁) = 2 * C_loc / Real.sqrt M₁ := by ring
        linarith only [hmul, heq]
      have h2 : 2 * C_loc / Real.sqrt M₁ ≤ ζ / 4 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        have h3 := (div_le_iff₀ hζ).mp hM1_sq_drop
        linarith only [h3, show (ζ / 4) * Real.sqrt M₁ = (1 / 4 : ℝ) * (Real.sqrt M₁ * ζ) by ring]
      exact h1.trans h2
    have hEn_err : kappaConst d * (C_loc * ((w : ℝ) / (q : ℝ))) +
        C_loc * R ^ 2 / ((w : ℝ) * (q : ℝ)) + C_loc * (2 * M₁) ^ (d.toNat - 1) / R ≤ 3 * ζ' / 4 := by
      have h1 : kappaConst d * (C_loc * ((w : ℝ) / (q : ℝ))) + C_loc * R ^ 2 / ((w : ℝ) * (q : ℝ)) ≤
          K_M / Real.sqrt M₁ := by
        have ha : C_loc * R ^ 2 / ((w : ℝ) * (q : ℝ)) = C_loc * (R ^ 2 / ((w : ℝ) * (q : ℝ))) := by ring
        rw [ha]
        have hb := mul_le_mul_of_nonneg_left hw_div_q (mul_nonneg hκ_pos.le hCloc.le)
        have hc := mul_le_mul_of_nonneg_left hR2_div_wq hCloc.le
        have hkm : kappaConst d * (C_loc * (2 / Real.sqrt M₁)) + C_loc * (1 / Real.sqrt M₁) =
            K_M / Real.sqrt M₁ := by dsimp only [K_M]; ring
        linarith only [hb, hc, hkm]
      have h2 : K_M / Real.sqrt M₁ ≤ ζ' / 4 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        have h3 := (div_le_iff₀ hζ'0).mp hM1_sq_en
        linarith only [h3, show (ζ' / 4) * Real.sqrt M₁ = (1 / 4 : ℝ) * (Real.sqrt M₁ * ζ') by ring]
      have h3 : C_loc * (2 * M₁) ^ (d.toNat - 1) / R ≤ ζ' / 4 := by
        rw [div_le_iff₀ hR_pos]
        have h4 := (div_le_iff₀ hζ'0).mp hR_bdry
        linarith only [h4, show (ζ' / 4) * R = (1 / 4 : ℝ) * (R * ζ') by ring]
      linarith only [h1, h2, h3, hζ'0]
    -- Extract `c₂ * E ∑_{n ≥ 1} n^{1 - 1/d} ≤ C₀ h^{1 - 1/d} + ζ' h`
    have hsurf_bound : c₂ * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
          (n_box α b : ℝ) ^ (1 - 1 / d.toReal) ≤
        C₀ * (h : ℝ) ^ (1 - 1 / d.toReal) + ζ' * (h : ℝ) := by
      have hsplit : ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
            (kappaConst d * (n_box α b : ℝ) + c₂ * (n_box α b : ℝ) ^ (1 - 1 / d.toReal)) =
          kappaConst d * (∑ α, p_loc α * ∑ b, (n_box α b : ℝ)) +
          c₂ * (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) ^ (1 - 1 / d.toReal)) := by
        have hsum_eq : ∀ α, ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) = ∑ b, (n_box α b : ℝ) := by
          intro α; refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hb => ?_
          have : n_box α b = 0 := by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb; omega
          simp [this]
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_eq, mul_add, Finset.sum_add_distrib]
        congr 1 <;> (rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => by ring)
      rw [hsplit] at hsum_lb
      have hES : (h : ℝ) - C_loc * ((w : ℝ) / (q : ℝ)) * (h : ℝ) ≤
          ∑ α, p_loc α * ∑ b, (n_box α b : ℝ) := by
        have hd : ∑ α, p_loc α * ((h : ℝ) - ∑ b, (n_box α b : ℝ)) =
            (h : ℝ) - ∑ α, p_loc α * ∑ b, (n_box α b : ℝ) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
        linarith
      have hκ_ES := mul_le_mul_of_nonneg_left hES hκ_pos.le
      nlinarith
    -- Apply `expectedIsolatedHoles_anti` + `hiso H` + `sum_lt_H_le_H_rpow_mul`
    calc expectedIsolatedHoles (M * R) (H : ℝ) ρ
        ≤ expectedIsolatedHoles ((2 * q : ℕ) : ℝ) (H : ℝ) ρ :=
          expectedIsolatedHoles_anti h2q_le_MR hgr.1
      _ ≤ ∑ α, p_loc α * (((h : ℝ) - ∑ b, (n_box α b : ℝ)) +
            ∑ b with (n_box α b : ℝ) < (H : ℝ), (n_box α b : ℝ)) := hiso (H : ℝ)
      _ ≤ C_loc * ((w : ℝ) / (q : ℝ)) * (h : ℝ) +
            (H : ℝ) ^ (1 / d.toReal) * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
              (n_box α b : ℝ) ^ (1 - 1 / d.toReal) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          refine add_le_add hdrop ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun α _ => ?_
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (sum_lt_H_le_H_rpow_mul Finset.univ d hH_pos.le (n_box α)) (hp0 α)
      _ ≤ (ζ / 4) * (h : ℝ) +
            (H : ℝ) ^ (1 / d.toReal) * ((C₀ * (h : ℝ) ^ (1 - 1 / d.toReal) + ζ' * (h : ℝ)) / c₂) := by
          have h1 : C_loc * ((w : ℝ) / (q : ℝ)) * (h : ℝ) ≤ (ζ / 4) * (h : ℝ) :=
            mul_le_mul_of_nonneg_right hdrop_le hh_pos.le
          have h2 : ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) ^ (1 - 1 / d.toReal) ≤
              (C₀ * (h : ℝ) ^ (1 - 1 / d.toReal) + ζ' * (h : ℝ)) / c₂ :=
            (le_div_iff₀ hc₂).mpr (by linarith)
          exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hHpow_pos.le)
      _ ≤ ζ * (h : ℝ) := by
          have hterm1 : (H : ℝ) ^ (1 / d.toReal) * (ζ' * (h : ℝ) / c₂) ≤ (ζ / 4) * (h : ℝ) := by
            have h1 : ζ' ≤ c₂ * ζ / (4 * (H : ℝ) ^ (1 / d.toReal)) := min_le_right _ _
            have h2 : (H : ℝ) ^ (1 / d.toReal) * ζ' / c₂ ≤ ζ / 4 := by
              rw [div_le_iff₀ hc₂]
              have h3 := (le_div_iff₀ (by positivity : 0 < 4 * (H : ℝ) ^ (1 / d.toReal))).mp h1
              linarith
            have h4 : (H : ℝ) ^ (1 / d.toReal) * (ζ' * (h : ℝ) / c₂) =
                ((H : ℝ) ^ (1 / d.toReal) * ζ' / c₂) * (h : ℝ) := by ring
            rw [h4]; exact mul_le_mul_of_nonneg_right h2 hh_pos.le
          have hterm2 : (H : ℝ) ^ (1 / d.toReal) * (C₀ * (h : ℝ) ^ (1 - 1 / d.toReal) / c₂) ≤
              (ζ / 4) * (h : ℝ) := by
            have hh_ge : (4 * C₀ * (H : ℝ) ^ (1 / d.toReal) / (c₂ * ζ)) ^ d.toReal ≤ (h : ℝ) := by
              have h1 : (Nat.ceil ((4 * C₀ * (H : ℝ) ^ (1 / d.toReal) / (c₂ * ζ)) ^ d.toReal) : ℝ) ≤ (h : ℝ) := by
                exact_mod_cast (le_max_right _ _).trans hh₀
              exact (Nat.le_ceil _).trans h1
            have hpow := Real.rpow_le_rpow (by positivity) hh_ge (by positivity : 0 ≤ 1 / d.toReal)
            rw [← Real.rpow_mul (by positivity)] at hpow
            have hexp : d.toReal * (1 / d.toReal) = 1 := by field_simp [hd_pos.ne']
            rw [hexp, Real.rpow_one] at hpow
            have hfrac : C₀ * (H : ℝ) ^ (1 / d.toReal) / c₂ ≤ (ζ / 4) * (h : ℝ) ^ (1 / d.toReal) := by
              have h1 := (div_le_iff₀ (by positivity : 0 < c₂ * ζ)).mp hpow
              rw [div_le_iff₀ hc₂]
              linarith only [h1,
                show (ζ / 4) * (h : ℝ) ^ (1 / d.toReal) * c₂ =
                  (1 / 4 : ℝ) * ((h : ℝ) ^ (1 / d.toReal) * (c₂ * ζ)) by ring]
            have hsplit_h : (h : ℝ) ^ (1 / d.toReal) * (h : ℝ) ^ (1 - 1 / d.toReal) = (h : ℝ) := by
              rw [← Real.rpow_add hh_pos, add_sub_cancel, Real.rpow_one]
            have h3 := mul_le_mul_of_nonneg_right hfrac (Real.rpow_nonneg hh_pos.le (1 - 1 / d.toReal))
            have hl : (H : ℝ) ^ (1 / d.toReal) * (C₀ * (h : ℝ) ^ (1 - 1 / d.toReal) / c₂) =
                (C₀ * (H : ℝ) ^ (1 / d.toReal) / c₂) * (h : ℝ) ^ (1 - 1 / d.toReal) := by ring
            have hr : (ζ / 4) * (h : ℝ) ^ (1 / d.toReal) * (h : ℝ) ^ (1 - 1 / d.toReal) =
                (ζ / 4) * (h : ℝ) := by rw [mul_assoc, hsplit_h]
            linarith
          have hadd_div : (C₀ * (h : ℝ) ^ (1 - 1 / d.toReal) + ζ' * (h : ℝ)) / c₂ =
              C₀ * (h : ℝ) ^ (1 - 1 / d.toReal) / c₂ + ζ' * (h : ℝ) / c₂ := add_div _ _ _
          rw [hadd_div, mul_add]
          linarith only [hterm1, hterm2, mul_pos hζ hh_pos]
  · -- Part (b)
    let C : ℝ := max 4 (2 * C_loc + (C₀ + 2 * kappaConst d * C_loc + C_loc + 2) / c₂)
    refine ⟨C, by positivity, fun j hj1 => ?_⟩
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    let M_j : ℝ := (j : ℝ) ^ (1 / d.toReal)
    have hMj1 : 1 ≤ M_j := Real.one_le_rpow (by exact_mod_cast hj1) (by positivity)
    let ζ_j : ℝ := (1 / 2 : ℝ) * (j : ℝ) ^ (-(1 / d.toReal))
    have hζj0 : 0 < ζ_j := by positivity
    have hζj1 : ζ_j < 1 := by
      have h1 : (j : ℝ) ^ (-(1 / d.toReal)) ≤ 1 := by
        rw [Real.rpow_neg hj_pos.le]
        exact inv_le_one_of_one_le₀ hMj1
      dsimp only [ζ_j]; linarith
    obtain ⟨R₁, hR₁, hbox_j⟩ := hboxes M_j ζ_j hMj1 hζj0 hζj1
    let R_up : ℝ := (U_up / 4) ^ ((1 : ℝ) / (d.toReal + 2)) + 1
    let R_j : ℝ := max R₁ (max 4 (max R_up (max C_up (max (4 * M_j + 2)
      (max (((j : ℝ) / rhoStarConst d) ^ (1 / d.toReal) + 1)
        (2 * C_loc * (2 * M_j) ^ (d.toNat - 1) * M_j))))))
    refine ⟨R_j, by positivity, fun L _ U ρ hL hU hR_ge hLR hjN hgr ε hε => ?_⟩
    set R := polaronR d U
    have hR_R1 : R₁ ≤ R := (le_max_left _ _).trans hR_ge
    have hR4 : 4 ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR_ge
    have hR_pos : 0 < R := by linarith
    by_cases hεj : ε * (j : ℝ) < 1
    · rw [expectedIsolatedHoles_zero_of_lt_one (by positivity) hεj.le ρ]
      positivity
    · push Not at hεj
      have hU_ge_up : U_up ≤ U := by
        have hR_up : R_up ≤ R :=
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hR_ge
        rw [U_eq_four_polaronR_pow d hU]
        have h1 : (U_up / 4) ^ ((1 : ℝ) / (d.toReal + 2)) ≤ R := by dsimp only [R_up] at hR_up; linarith
        have hpow := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ d.toReal + 2)
        rw [← Real.rpow_mul (by positivity)] at hpow
        have hexp : (1 : ℝ) / (d.toReal + 2) * (d.toReal + 2) = 1 := by
          field_simp [(show d.toReal + 2 ≠ 0 by linarith)]
        rw [hexp, Real.rpow_one] at hpow
        linarith
      have hLR_up : C_up * R ≤ (L : ℝ) := by
        have h1 : C_up ≤ R_j :=
          (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        exact (mul_le_mul_of_nonneg_right h1 hR_pos.le).trans hLR
      have hjlt : (j : ℝ) < rhoStarConst d * R ^ (-d.toReal) * (torusSites d L : ℝ) := by
        have h1 : ((j : ℝ) / rhoStarConst d) ^ (1 / d.toReal) < R_j := by
          have h1' : ((j : ℝ) / rhoStarConst d) ^ (1 / d.toReal) + 1 ≤ R_j :=
            (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
              ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
          linarith only [h1']
        have h2 : ((j : ℝ) / rhoStarConst d) ^ (1 / d.toReal) * R < (L : ℝ) :=
          (mul_lt_mul_of_pos_right h1 hR_pos).trans_le hLR
        have hpow := Real.rpow_lt_rpow (by positivity) h2 hd_pos
        rw [Real.mul_rpow (by positivity) hR_pos.le, ← Real.rpow_mul (by positivity)] at hpow
        have hexp : (1 / d.toReal) * d.toReal = 1 := by field_simp [hd_pos.ne']
        rw [hexp, Real.rpow_one] at hpow
        have hN : (torusSites d L : ℝ) = (L : ℝ) ^ d.toReal := by
          have hnat : (d.toNat : ℝ) = d.toReal := by cases d <;> rfl
          unfold torusSites; rw [Nat.cast_pow, ← Real.rpow_natCast, hnat]
        rw [hN]
        have hmul := mul_lt_mul_of_pos_left hpow (mul_pos hρ_pos (Real.rpow_pos_of_pos hR_pos (-d.toReal)))
        have hcancel : rhoStarConst d * R ^ (-d.toReal) * ((j : ℝ) / rhoStarConst d * R ^ d.toReal) = (j : ℝ) := by
          have hR1' : R ^ (-d.toReal) * R ^ d.toReal = 1 := by rw [← Real.rpow_add hR_pos]; simp
          calc rhoStarConst d * R ^ (-d.toReal) * ((j : ℝ) / rhoStarConst d * R ^ d.toReal)
              = (rhoStarConst d * ((j : ℝ) / rhoStarConst d)) * (R ^ (-d.toReal) * R ^ d.toReal) := by ring
            _ = (j : ℝ) := by rw [mul_div_cancel₀ _ hρ_pos.ne', hR1', mul_one]
        linarith
      have hY_up := (hup_bd L U hL hU_ge_up hLR_up j hj1 hjlt).2
      let q : ℕ := ⌈M_j * R⌉₊
      let w : ℕ := ⌈R⌉₊
      have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hR_pos).ne'
      have hwq : w ≤ q := Nat.ceil_mono (by nlinarith)
      have hq_lt : (q : ℝ) < M_j * R + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2q_le : ((2 * q : ℕ) : ℝ) ≤ C * M_j * R := by
        have hC4 : (4 : ℝ) ≤ C := le_max_left _ _
        have h1 : ((2 * q : ℕ) : ℝ) ≤ 4 * M_j * R := by push_cast; nlinarith
        nlinarith [mul_pos (show 0 < M_j by positivity) hR_pos]
      have h2qL : 2 * q < L := by
        have h1 : 4 * M_j + 2 ≤ R_j :=
          (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans (le_max_right _ _))))
        have h2 : (4 * M_j + 2) * R ≤ (L : ℝ) := (mul_le_mul_of_nonneg_right h1 hR_pos.le).trans hLR
        have : (2 * q : ℝ) < (L : ℝ) := by nlinarith
        exact_mod_cast this
      obtain ⟨K_box, M_loc, p_loc, n_box, hp0, hp1, hnsum, hdrop, hiso, hsum_lb⟩ :=
        hbox_j L j w U ρ hL hU hR_R1 hw1 hwq h2qL hj1 hjN hgr.1 hgr.2.1 hgr.2.2.1
      have hYeq : stateDopingY d L U j ρ = torusY d L U j := by
        unfold stateDopingY torusY excessY torusF tJEnergy; rw [hgr.2.2.2]; ring
      rw [hYeq] at hsum_lb
      have hj_rpow : (j : ℝ) / M_j = (j : ℝ) ^ (1 - 1 / d.toReal) := by
        dsimp only [M_j]
        rw [div_eq_mul_inv, ← Real.rpow_neg hj_pos.le]
        conv_lhs => left; rw [← Real.rpow_one (j : ℝ)]
        rw [← Real.rpow_add hj_pos, sub_eq_add_neg]
      have hζj_mul : ζ_j * (j : ℝ) = (1 / 2 : ℝ) * (j : ℝ) ^ (1 - 1 / d.toReal) := by
        have h1 : (j : ℝ) * (j : ℝ) ^ (-(1 / d.toReal)) = (j : ℝ) ^ (1 - 1 / d.toReal) := by
          conv_lhs => left; rw [← Real.rpow_one (j : ℝ)]
          rw [← Real.rpow_add hj_pos, sub_eq_add_neg]
        dsimp only [ζ_j]
        rw [mul_assoc, mul_comm ((j : ℝ) ^ _), h1]
      have hw_div_q : (w : ℝ) / (q : ℝ) ≤ 2 / M_j := by
        have hw_lt : (w : ℝ) < R + 1 := Nat.ceil_lt_add_one hR_pos.le
        have hq_ge : M_j * R ≤ (q : ℝ) := Nat.le_ceil _
        have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by positivity) hq_ge
        rw [div_le_div_iff₀ hq_pos (by positivity)]
        nlinarith only [hw_lt, hq_ge, hR4, hMj1]
      have hR2_div_wq : R ^ 2 / ((w : ℝ) * (q : ℝ)) ≤ 1 / M_j := by
        have hw_ge : R ≤ (w : ℝ) := Nat.le_ceil _
        have hq_ge : M_j * R ≤ (q : ℝ) := Nat.le_ceil _
        have hprod : M_j * R ^ 2 ≤ (w : ℝ) * (q : ℝ) := by
          have := mul_le_mul hw_ge hq_ge (by positivity : 0 ≤ M_j * R) (by positivity)
          linarith only [this, show R * (M_j * R) = M_j * R ^ 2 by ring]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [hprod]
      have hbdry_j : C_loc * (2 * M_j) ^ (d.toNat - 1) / R ≤ 1 / (2 * M_j) := by
        have h1 : 2 * C_loc * (2 * M_j) ^ (d.toNat - 1) * M_j ≤ R :=
          ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hR_ge
        rw [div_le_div_iff₀ hR_pos (by positivity)]
        linarith
      have hdrop_j : C_loc * ((w : ℝ) / (q : ℝ)) * (j : ℝ) ≤ 2 * C_loc * (j : ℝ) ^ (1 - 1 / d.toReal) := by
        calc C_loc * ((w : ℝ) / (q : ℝ)) * (j : ℝ)
            ≤ C_loc * (2 / M_j) * (j : ℝ) := by gcongr
          _ = 2 * C_loc * ((j : ℝ) / M_j) := by ring
          _ = 2 * C_loc * (j : ℝ) ^ (1 - 1 / d.toReal) := by rw [hj_rpow]
      have hsurf_j : c₂ * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
            (n_box α b : ℝ) ^ (1 - 1 / d.toReal) ≤
          (C₀ + 2 * kappaConst d * C_loc + C_loc + 2) * (j : ℝ) ^ (1 - 1 / d.toReal) := by
        have hsplit : ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
              (kappaConst d * (n_box α b : ℝ) + c₂ * (n_box α b : ℝ) ^ (1 - 1 / d.toReal)) =
            kappaConst d * (∑ α, p_loc α * ∑ b, (n_box α b : ℝ)) +
            c₂ * (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) ^ (1 - 1 / d.toReal)) := by
          have hsum_eq : ∀ α, ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) = ∑ b, (n_box α b : ℝ) := by
            intro α; refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hb => ?_
            have : n_box α b = 0 := by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb; omega
            simp [this]
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_eq, mul_add, Finset.sum_add_distrib]
          congr 1 <;> (rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => by ring)
        rw [hsplit] at hsum_lb
        have hES : (j : ℝ) - 2 * C_loc * (j : ℝ) ^ (1 - 1 / d.toReal) ≤
            ∑ α, p_loc α * ∑ b, (n_box α b : ℝ) := by
          have hd : ∑ α, p_loc α * ((j : ℝ) - ∑ b, (n_box α b : ℝ)) =
              (j : ℝ) - ∑ α, p_loc α * ∑ b, (n_box α b : ℝ) := by
            calc ∑ α, p_loc α * ((j : ℝ) - ∑ b, (n_box α b : ℝ))
                = ∑ α, (p_loc α * (j : ℝ) - p_loc α * ∑ b, (n_box α b : ℝ)) :=
                  Finset.sum_congr rfl fun α _ => mul_sub _ _ _
              _ = (∑ α, p_loc α) * (j : ℝ) - ∑ α, p_loc α * ∑ b, (n_box α b : ℝ) := by
                  rw [Finset.sum_sub_distrib, Finset.sum_mul]
              _ = (j : ℝ) - ∑ α, p_loc α * ∑ b, (n_box α b : ℝ) := by rw [hp1, one_mul]
          linarith only [hd, hdrop, hdrop_j]
        have hκ_ES := mul_le_mul_of_nonneg_left hES hκ_pos.le
        have herr_tot : (ζ_j + C_loc * (2 * M_j) ^ (d.toNat - 1) / R +
            C_loc * R ^ 2 / ((w : ℝ) * (q : ℝ))) * (j : ℝ) ≤
            (C_loc + 1) * (j : ℝ) ^ (1 - 1 / d.toReal) := by
          have h1 : C_loc * (2 * M_j) ^ (d.toNat - 1) / R * (j : ℝ) ≤ (1 / 2 : ℝ) * (j : ℝ) ^ (1 - 1 / d.toReal) := by
            calc C_loc * (2 * M_j) ^ (d.toNat - 1) / R * (j : ℝ)
                ≤ (1 / (2 * M_j)) * (j : ℝ) := mul_le_mul_of_nonneg_right hbdry_j hj_pos.le
              _ = (1 / 2 : ℝ) * ((j : ℝ) / M_j) := by ring
              _ = (1 / 2 : ℝ) * (j : ℝ) ^ (1 - 1 / d.toReal) := by rw [hj_rpow]
          have h2 : C_loc * R ^ 2 / ((w : ℝ) * (q : ℝ)) * (j : ℝ) ≤ C_loc * (j : ℝ) ^ (1 - 1 / d.toReal) := by
            have ha : C_loc * R ^ 2 / ((w : ℝ) * (q : ℝ)) * (j : ℝ) =
                C_loc * (R ^ 2 / ((w : ℝ) * (q : ℝ))) * (j : ℝ) := by ring
            rw [ha]
            calc C_loc * (R ^ 2 / ((w : ℝ) * (q : ℝ))) * (j : ℝ)
                ≤ C_loc * (1 / M_j) * (j : ℝ) := by gcongr
              _ = C_loc * ((j : ℝ) / M_j) := by ring
              _ = C_loc * (j : ℝ) ^ (1 - 1 / d.toReal) := by rw [hj_rpow]
          linarith only [hζj_mul, h1, h2,
            show (ζ_j + C_loc * (2 * M_j) ^ (d.toNat - 1) / R +
                C_loc * R ^ 2 / ((w : ℝ) * (q : ℝ))) * (j : ℝ) =
              ζ_j * (j : ℝ) + C_loc * (2 * M_j) ^ (d.toNat - 1) / R * (j : ℝ) +
              C_loc * R ^ 2 / ((w : ℝ) * (q : ℝ)) * (j : ℝ) by ring]
        have hj_rpow_nn : 0 ≤ (j : ℝ) ^ (1 - 1 / d.toReal) := Real.rpow_nonneg hj_pos.le _
        linarith only [hsum_lb, hY_up, hκ_ES, herr_tot, hj_rpow_nn]
      have hεj_rpow : (ε * (j : ℝ)) ^ (1 / d.toReal) * (j : ℝ) ^ (1 - 1 / d.toReal) =
          ε ^ (1 / d.toReal) * (j : ℝ) := by
        rw [Real.mul_rpow hε.le hj_pos.le, mul_assoc, ← Real.rpow_add hj_pos, add_sub_cancel, Real.rpow_one]
      have hj_le_εj : (j : ℝ) ^ (1 - 1 / d.toReal) ≤ ε ^ (1 / d.toReal) * (j : ℝ) := by
        have h1 : (1 : ℝ) ≤ (ε * (j : ℝ)) ^ (1 / d.toReal) :=
          Real.one_le_rpow hεj (by positivity)
        calc (j : ℝ) ^ (1 - 1 / d.toReal)
            = 1 * (j : ℝ) ^ (1 - 1 / d.toReal) := (one_mul _).symm
          _ ≤ (ε * (j : ℝ)) ^ (1 / d.toReal) * (j : ℝ) ^ (1 - 1 / d.toReal) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hj_pos.le _)
          _ = ε ^ (1 / d.toReal) * (j : ℝ) := hεj_rpow
      calc expectedIsolatedHoles (C * M_j * R) (ε * (j : ℝ)) ρ
          ≤ expectedIsolatedHoles ((2 * q : ℕ) : ℝ) (ε * (j : ℝ)) ρ :=
            expectedIsolatedHoles_anti h2q_le hgr.1
        _ ≤ ∑ α, p_loc α * (((j : ℝ) - ∑ b, (n_box α b : ℝ)) +
              ∑ b with (n_box α b : ℝ) < ε * (j : ℝ), (n_box α b : ℝ)) := hiso (ε * (j : ℝ))
        _ ≤ 2 * C_loc * (j : ℝ) ^ (1 - 1 / d.toReal) +
              (ε * (j : ℝ)) ^ (1 / d.toReal) * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
                (n_box α b : ℝ) ^ (1 - 1 / d.toReal) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            refine add_le_add (hdrop.trans hdrop_j) ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun α _ => ?_
            rw [mul_left_comm]
            exact mul_le_mul_of_nonneg_left
              (sum_lt_H_le_H_rpow_mul Finset.univ d (by positivity) (n_box α)) (hp0 α)
        _ ≤ 2 * C_loc * (j : ℝ) ^ (1 - 1 / d.toReal) +
              (ε * (j : ℝ)) ^ (1 / d.toReal) *
                ((C₀ + 2 * kappaConst d * C_loc + C_loc + 2) / c₂ * (j : ℝ) ^ (1 - 1 / d.toReal)) := by
            have h1 : ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) ^ (1 - 1 / d.toReal) ≤
                (C₀ + 2 * kappaConst d * C_loc + C_loc + 2) / c₂ * (j : ℝ) ^ (1 - 1 / d.toReal) := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hc₂]; linarith
            exact add_le_add le_rfl
              (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (mul_nonneg hε.le hj_pos.le) _))
        _ = 2 * C_loc * (j : ℝ) ^ (1 - 1 / d.toReal) +
              ((C₀ + 2 * kappaConst d * C_loc + C_loc + 2) / c₂) * (ε ^ (1 / d.toReal) * (j : ℝ)) := by
            rw [← mul_left_comm, hεj_rpow]
        _ ≤ (2 * C_loc + (C₀ + 2 * kappaConst d * C_loc + C_loc + 2) / c₂) *
              (ε ^ (1 / d.toReal) * (j : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hj_le_εj (by positivity : 0 ≤ 2 * C_loc)
            linarith
        _ ≤ C * ε ^ (1 / d.toReal) * (j : ℝ) := by
            have hC_ge : 2 * C_loc + (C₀ + 2 * kappaConst d * C_loc + C_loc + 2) / c₂ ≤ C :=
              le_max_right _ _
            have h1 := mul_le_mul_of_nonneg_right hC_ge (by positivity : 0 ≤ ε ^ (1 / d.toReal) * (j : ℝ))
            linarith

/-! ## Wrapper `lemma_4_1_state_boxloc` and `BoxLocInputs d` for Theorem 1.5 -/

/-- Disjoint regular grid translates of a box `Q` inside a torus `L'` when `2 * Q.side j ∣ L'`
and `m * |Q| ≤ L'^d`. -/
private lemma exists_disjoint_grid_shifts {d L' m : ℕ} [NeZero L'] (Q : Box d)
    (hdiv : ∀ j, 2 * Q.side j ∣ L') (hm : m * Q.sites.card ≤ L' ^ d) :
    ∃ shifts : Fin m → Site d L',
      Pairwise fun i₁ i₂ => Disjoint
        (Q.sites.image fun x => shifts i₁ + toTorus L' x)
        (Q.sites.image fun x => shifts i₂ + toTorus L' x) := by
  let k : Fin d → ℕ := fun j => L' / Q.side j
  have hk_mul : ∀ j, k j * Q.side j = L' := fun j =>
    Nat.div_mul_cancel (dvd_trans (dvd_mul_left (Q.side j) 2) (hdiv j))
  have hQ_card : Q.sites.card = ∏ j : Fin d, Q.side j := by
    rw [Sec4.box_sites_eq_latBox, HubbardCoexistence.Phys.ExDensity.card_latBox]
  have hprod_k : m ≤ ∏ j : Fin d, k j := by
    have hprod_eq : (∏ j : Fin d, k j) * Q.sites.card = L' ^ d := by
      rw [hQ_card, ← Finset.prod_mul_distrib]
      simp [hk_mul]
    have hQ_pos : 0 < Q.sites.card := by
      rw [hQ_card]; exact Finset.prod_pos fun j _ => Q.side_pos j
    nlinarith
  let e : Fin (Fintype.card (∀ j : Fin d, Fin (k j))) ≃ (∀ j : Fin d, Fin (k j)) :=
    (Fintype.equivFin (∀ j : Fin d, Fin (k j))).symm
  have hcard_e : Fintype.card (∀ j : Fin d, Fin (k j)) = ∏ j : Fin d, k j := by
    simp [Fintype.card_pi, Fintype.card_fin]
  let grid : Fin m → ∀ j : Fin d, Fin (k j) := fun i =>
    e ⟨i.1, by rw [hcard_e]; exact lt_of_lt_of_le i.2 hprod_k⟩
  have hgrid_inj : Function.Injective grid := by
    intro i₁ i₂ heq
    have h1 := e.injective heq
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  let shifts : Fin m → Site d L' := fun i j =>
    (((grid i j).1 * Q.side j : ℕ) : ZMod L') - (Q.lo j : ZMod L')
  refine ⟨shifts, fun i₁ i₂ hne => Finset.disjoint_left.mpr fun y hy₁ hy₂ => ?_⟩
  rcases Finset.mem_image.mp hy₁ with ⟨x₁, hx₁, rfl⟩
  rcases Finset.mem_image.mp hy₂ with ⟨x₂, hx₂, heq⟩
  have hdiff : ∃ j : Fin d, grid i₁ j ≠ grid i₂ j := by
    by_contra hall; push Not at hall
    exact hne (hgrid_inj (funext hall))
  rcases hdiff with ⟨j, hgj⟩
  have heqj := congrFun heq j
  have hx1j := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hx₁ j)
  have hx2j := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hx₂ j)
  let r₁ : ℕ := (x₁ j - Q.lo j).toNat
  let r₂ : ℕ := (x₂ j - Q.lo j).toNat
  have hr₁_lt : r₁ < Q.side j := by omega
  have hr₂_lt : r₂ < Q.side j := by omega
  have hcast : ∀ (i : Fin m) (x : Fin d → ℤ) (hx : Q.lo j ≤ x j),
      shifts i j + toTorus L' x j = ((((grid i j).1 * Q.side j + (x j - Q.lo j).toNat : ℕ)) : ZMod L') := by
    intro i x hx
    dsimp only [shifts, toTorus]
    rw [Nat.cast_add]
    have h1 : (x j : ZMod L') - (Q.lo j : ZMod L') = (((x j - Q.lo j).toNat : ℕ) : ZMod L') := by
      have hz : ((x j - Q.lo j).toNat : ℤ) = x j - Q.lo j := Int.toNat_of_nonneg (by omega)
      rw [← Int.cast_natCast, hz, Int.cast_sub]
    linear_combination h1
  simp only [Pi.add_apply] at heqj
  rw [hcast i₁ x₁ hx1j.1, hcast i₂ x₂ hx2j.1] at heqj
  have hlt1 : (grid i₁ j).1 * Q.side j + r₁ < L' := by
    calc (grid i₁ j).1 * Q.side j + r₁ < (grid i₁ j).1 * Q.side j + Q.side j := by omega
      _ = ((grid i₁ j).1 + 1) * Q.side j := by ring
      _ ≤ k j * Q.side j := Nat.mul_le_mul_right _ (grid i₁ j).2
      _ = L' := hk_mul j
  have hlt2 : (grid i₂ j).1 * Q.side j + r₂ < L' := by
    calc (grid i₂ j).1 * Q.side j + r₂ < (grid i₂ j).1 * Q.side j + Q.side j := by omega
      _ = ((grid i₂ j).1 + 1) * Q.side j := by ring
      _ ≤ k j * Q.side j := Nat.mul_le_mul_right _ (grid i₂ j).2
      _ = L' := hk_mul j
  have hval := congrArg ZMod.val heqj
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt2, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1] at hval
  have hs_pos : 0 < Q.side j := Q.side_pos j
  have hdiv1 : ((grid i₁ j).1 * Q.side j + r₁) / Q.side j = (grid i₁ j).1 := by
    rw [mul_comm _ (Q.side j), Nat.mul_add_div hs_pos, Nat.div_eq_of_lt hr₁_lt, add_zero]
  have hdiv2 : ((grid i₂ j).1 * Q.side j + r₂) / Q.side j = (grid i₂ j).1 := by
    rw [mul_comm _ (Q.side j), Nat.mul_add_div hs_pos, Nat.div_eq_of_lt hr₂_lt, add_zero]
  exact hgj (Fin.ext (by rw [← hdiv1, ← hval, hdiv2]))

/-- Window matching for an interior site of a shifted box `shifts i + toTorus L' Q`. -/
private lemma shifted_box_window_eq {d : Dim} {L' : ℕ} [NeZero L'] {R ℓ : ℝ}
    (hR : 0 < R) (hℓ : 0 < ℓ) (Q : Box d.toNat) (hside : ∀ j, 2 * Q.side j ≤ L')
    (shift : Site d.toNat L') (u₀ : ↥Q.sites)
    (hint : boxIsInteriorSite Q ⌈ℓ * R⌉₊ u₀) :
    typicalWindowBox d L' R ℓ (shift + toTorus L' u₀.1) =
      (boxWindowBox Q R ℓ u₀).image (fun v : ↥Q.sites => shift + toTorus L' v.1) ∧
    ∀ v ∈ boxWindowBox Q R ℓ u₀, ∀ j : Fin d.toNat,
      windowCoord ((shift + toTorus L' v.1) j - (shift + toTorus L' u₀.1) j) =
        v.1 j - u₀.1 j := by
  have hwc_v : ∀ v ∈ boxWindowBox Q R ℓ u₀, ∀ j : Fin d.toNat,
      windowCoord ((shift + toTorus L' v.1) j - (shift + toTorus L' u₀.1) j) = v.1 j - u₀.1 j := by
    intro v hv j
    have hv_mem := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp v.2 j)
    have hu_mem := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp u₀.2 j)
    have hsub : (shift + toTorus L' v.1) j - (shift + toTorus L' u₀.1) j =
        ((v.1 j - u₀.1 j : ℤ) : ZMod L') := by
      simp [toTorus, Int.cast_sub]
    rw [hsub]
    have hL'_ge : 2 * (Q.side j : ℤ) ≤ (L' : ℤ) := by exact_mod_cast hside j
    have hlo : -(L' : ℤ) ≤ 2 * (v.1 j - u₀.1 j) := by omega
    have hhi : 2 * (v.1 j - u₀.1 j) < (L' : ℤ) := by omega
    exact windowCoord_intCast hlo hhi
  refine ⟨?_, hwc_v⟩
  ext y
  simp only [Finset.mem_image, typicalWindowBox, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hy
    let k : Fin d.toNat → ℤ := fun j => windowCoord (y j - (shift + toTorus L' u₀.1) j)
    let v : Fin d.toNat → ℤ := fun j => u₀.1 j + k j
    have hv_in : v ∈ Q.sites := by
      refine Fintype.mem_piFinset.mpr fun j => Finset.mem_Ico.mpr ?_
      have hbd := hy j
      have hint_j := hint j
      have hceil_ge : ℓ * R ≤ (⌈ℓ * R⌉₊ : ℝ) := Nat.le_ceil _
      have hkj_lo : -(⌈ℓ * R⌉₊ : ℤ) ≤ k j := by
        have h1 : -((⌈ℓ * R⌉₊ : ℤ) : ℝ) ≤ (k j : ℝ) := by
          have : -(ℓ * R / 2) ≤ (k j : ℝ) := hbd.1
          have : 0 < ℓ * R := mul_pos hℓ hR
          push_cast; linarith
        exact_mod_cast h1
      have hkj_hi : k j ≤ (⌈ℓ * R⌉₊ : ℤ) := by
        have h1 : (k j : ℝ) < ((⌈ℓ * R⌉₊ : ℤ) : ℝ) := by
          have : (k j : ℝ) < ℓ * R / 2 := hbd.2
          have : 0 < ℓ * R := mul_pos hℓ hR
          push_cast; linarith
        exact_mod_cast h1.le
      dsimp only [v]
      omega
    refine ⟨⟨v, hv_in⟩, ?_, ?_⟩
    · rw [boxWindowBox, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun j => ?_⟩
      have hsub : v j - u₀.1 j = k j := by dsimp only [v]; ring
      rw [hsub]; exact hy j
    · funext j
      have hcast : (k j : ZMod L') = y j - (shift + toTorus L' u₀.1) j := by
        dsimp only [k, windowCoord]
        split_ifs
        · exact_mod_cast ZMod.natCast_zmod_val _
        · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, sub_zero,
            ZMod.natCast_zmod_val]
      simp only [Pi.add_apply, toTorus, v, Int.cast_add, hcast]
      abel
  · rintro ⟨v, hv, rfl⟩ j
    rw [hwc_v v hv j]
    exact (Finset.mem_filter.mp hv).2 j

private lemma pointConfig_eq_of_bij' {d : ℕ} {ℓ : ℝ} {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (f₁ : Fin n₁ → Cube d ℓ) (f₂ : Fin n₂ → Cube d ℓ) (σ : Fin n₁ ≃ Fin n₂)
    (hσ : ∀ i, f₁ i = f₂ (σ i)) :
    (⟨n₁, Quotient.mk (symSetoid (Cube d ℓ) n₁) f₁⟩ : PointConfig d ℓ) =
      ⟨n₂, Quotient.mk (symSetoid (Cube d ℓ) n₂) f₂⟩ := by
  subst hn
  refine Sigma.ext rfl (heq_of_eq (Quotient.sound ⟨σ.symm, funext fun i => ?_⟩))
  simpa using hσ (σ.symm i)

/-- **Lemma 4.1 state-tiling wrapper** matching `Sec7.BoxLocInputs.lem_4_1_state` verbatim. -/
theorem lemma_4_1_state_boxloc (d : Dim) :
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
            3 * boxBoundaryHoleFrac Q (polaronR d U) ℓ n σ := by
  obtain ⟨C_ins, hC_ins, hlem41⟩ := Sec4.lemma_4_1_state d
  refine ⟨C_ins, hC_ins, fun ℓ hℓ U hU q hq Q hQ n hn1 hnQ σ hpos htr hsupp L' _ hL' h2qL' hdiv m hm1 hmN => ?_⟩
  obtain ⟨shifts, hdisj⟩ := exists_disjoint_grid_shifts Q hdiv hmN
  obtain ⟨ρ', hmn_le, hpos', htr', hsupp', hen', hholes_sub, hmarg_basis, hmarg_spin⟩ :=
    hlem41 q m n L' U Q shifts σ hq hQ hm1 hn1 hnQ hL' h2qL' hU hdisj hpos htr hsupp
  refine ⟨ρ', hpos', htr', hsupp', hen', ?_, ?_⟩
  · -- Typical-hole process observable bound
    intro Φ hΦc hΦ1
    set R := polaronR d U
    have hR := polaronR_pos d hU
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hside_le : ∀ j, 2 * Q.side j ≤ L' := fun j =>
      Nat.le_of_dvd (NeZero.pos L') (hdiv j)
    have hside_lt : ∀ j, Q.side j < L' := fun j => lt_of_le_of_lt (hQ j).2 h2qL'
    rw [integral_typicalHoleProcessLaw hR (Nat.mul_pos hm1 hn1)
      ((Nat.mul_le_mul_left m hnQ).trans hmN) ρ' hpos' htr' hsupp' Φ hΦc hΦ1]
    -- Partition `emptySites S` across the `m` disjoint box images
    let img : Fin m → Finset (Site d.toNat L') := fun i => Q.sites.image fun x => shifts i + toTorus L' x
    let pullS : Fin m → Conf (Site d.toNat L') → Conf ↥Q.sites := fun i S =>
      Finset.univ.filter fun p : ↥Q.sites × Fin 2 => (shifts i + toTorus L' p.1.1, p.2) ∈ S
    have hinj_i : ∀ i : Fin m, Function.Injective (fun u : ↥Q.sites => shifts i + toTorus L' u.1) := by
      intro i u₁ u₂ heq
      apply Subtype.ext
      have h1 : toTorus L' u₁.1 = toTorus L' u₂.1 := add_left_cancel heq
      exact box_toTorus_injOn Q hside_lt u₁.2 u₂.2 h1
    have hsplit_S : ∀ S : Conf (Site d.toNat L'), basisProb ρ' S ≠ 0 →
        ∑ x₀ ∈ emptySites S, Φ (otherWindowHoleConfig d L' R ℓ hR x₀ S) =
        ∑ i : Fin m, ∑ u₀ ∈ emptySites (pullS i S),
          Φ (otherWindowHoleConfig d L' R ℓ hR (shifts i + toTorus L' u₀.1) S) := by
      intro S hS0
      have hsub := hholes_sub S hS0
      have hpart : emptySites S = Finset.univ.biUnion fun i : Fin m =>
          (emptySites (pullS i S)).image (fun u : ↥Q.sites => shifts i + toTorus L' u.1) := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          emptySites, pullS, Finset.mem_filter]
        constructor
        · intro hx
          rcases Finset.mem_biUnion.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)) with
            ⟨i, _, hxi⟩
          rcases Finset.mem_image.mp hxi with ⟨v, hv, rfl⟩
          exact ⟨i, ⟨v, hv⟩, hx, rfl⟩
        · rintro ⟨i, u, hu, rfl⟩; exact hu
      rw [hpart, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_image fun u₁ _ u₂ _ h => hinj_i i h
      · intro i₁ _ i₂ _ hne
        refine Disjoint.mono ?_ ?_ (hdisj hne) <;>
          (intro x hx; rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩; exact Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩)
    -- Match interior sites: `otherWindowHoleConfig ... (shifts i + toTorus L' u₀) S = boxOtherWindowHoleConfig ... u₀ (pullS i S)`
    have hmatch_int : ∀ (i : Fin m) (S : Conf (Site d.toNat L')) (u₀ : ↥Q.sites),
        boxIsInteriorSite Q ⌈ℓ * R⌉₊ u₀ →
        otherWindowHoleConfig d L' R ℓ hR (shifts i + toTorus L' u₀.1) S =
          boxOtherWindowHoleConfig Q R ℓ hR u₀ (pullS i S) := by
      intro i S u₀ hint
      obtain ⟨hwin_eq, hwc_eq⟩ := shifted_box_window_eq hR hℓ Q hside_le (shifts i) u₀ hint
      let H_tor := (typicalWindowBox d L' R ℓ (shifts i + toTorus L' u₀.1)).filter fun y =>
        y ≠ shifts i + toTorus L' u₀.1 ∧ (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S
      let H_box := (boxWindowBox Q R ℓ u₀).filter fun v =>
        v ≠ u₀ ∧ (v, (0 : Fin 2)) ∉ pullS i S ∧ (v, (1 : Fin 2)) ∉ pullS i S
      let emb_i : ↥Q.sites ↪ Site d.toNat L' := ⟨fun u => shifts i + toTorus L' u.1, hinj_i i⟩
      have hH_eq : H_tor = H_box.image emb_i := by
        ext y
        simp only [H_tor, H_box, Finset.mem_filter, Finset.mem_image, pullS, emb_i,
          Function.Embedding.coeFn_mk, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hy, hne, h0, h1⟩
          rw [hwin_eq, Finset.mem_image] at hy
          rcases hy with ⟨v, hv, rfl⟩
          exact ⟨v, ⟨hv, fun h => hne (by rw [h]), h0, h1⟩, rfl⟩
        · rintro ⟨v, ⟨hv, hne, h0, h1⟩, rfl⟩
          exact ⟨by rw [hwin_eq]; exact Finset.mem_image.mpr ⟨v, hv, rfl⟩,
            fun h => hne (hinj_i i h), h0, h1⟩
      have hcard : H_tor.card = H_box.card := by
        rw [hH_eq, Finset.card_image_of_injective _ emb_i.injective]
      have hmem_inv : ∀ y : ↥H_tor, ∃ v ∈ H_box, emb_i v = y.1 := fun y =>
        Finset.mem_image.mp (by rw [← hH_eq]; exact y.2)
      let eH : ↥H_tor ≃ ↥H_box :=
        { toFun := fun y => ⟨Classical.choose (hmem_inv y), (Classical.choose_spec (hmem_inv y)).1⟩
          invFun := fun v => ⟨emb_i v.1, by rw [hH_eq]; exact Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩⟩
          left_inv := fun y => Subtype.ext (Classical.choose_spec (hmem_inv y)).2
          right_inv := fun v => Subtype.ext (emb_i.injective (Classical.choose_spec (hmem_inv ⟨emb_i v.1,
            by rw [hH_eq]; exact Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩⟩)).2) }
      let σ_eq : Fin H_tor.card ≃ Fin H_box.card := H_tor.equivFin.symm.trans (eH.trans H_box.equivFin)
      unfold otherWindowHoleConfig boxOtherWindowHoleConfig
      refine pointConfig_eq_of_bij' hcard _ _ σ_eq fun idx => ?_
      apply Subtype.ext; funext j
      have hpt : emb_i (H_box.equivFin.symm (σ_eq idx)).1 = (H_tor.equivFin.symm idx).1 := by
        dsimp only [σ_eq, Equiv.trans_apply]
        rw [Equiv.symm_apply_apply]
        exact (Classical.choose_spec (hmem_inv (H_tor.equivFin.symm idx))).2
      have hv_mem : (H_box.equivFin.symm (σ_eq idx)).1 ∈ boxWindowBox Q R ℓ u₀ :=
        (Finset.mem_filter.mp (H_box.equivFin.symm (σ_eq idx)).2).1
      change (windowCoord ((H_tor.equivFin.symm idx).1 j - (shifts i + toTorus L' u₀.1) j) : ℝ) / R =
        (((H_box.equivFin.symm (σ_eq idx)).1.1 j - u₀.1 j : ℤ) : ℝ) / R
      rw [← hpt]
      exact congrArg (fun z : ℤ => (z : ℝ) / R) (hwc_eq _ hv_mem j)
    -- Rewrite the torus average as `(1/m) ∑ i, (1/n) ∑ S, basisProb ρ' S * (interior + boundary)`
    have htor_eq : ((m * n : ℕ) : ℝ)⁻¹ * ∑ S : Conf (Site d.toNat L'), basisProb ρ' S *
          ∑ x₀ ∈ emptySites S, Φ (otherWindowHoleConfig d L' R ℓ hR x₀ S) =
        boxTypicalHoleAvg Q R ℓ hR n Φ σ +
        (m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ S : Conf (Site d.toNat L'), basisProb ρ' S *
          ∑ u₀ ∈ (emptySites (pullS i S)).filter (fun z => ¬boxIsInteriorSite Q ⌈ℓ * R⌉₊ z),
            Φ (otherWindowHoleConfig d L' R ℓ hR (shifts i + toTorus L' u₀.1) S) := by
      have hsum_split : ∑ S : Conf (Site d.toNat L'), basisProb ρ' S *
            ∑ x₀ ∈ emptySites S, Φ (otherWindowHoleConfig d L' R ℓ hR x₀ S) =
          ∑ i : Fin m, (∑ S : Conf (Site d.toNat L'), basisProb ρ' S *
            ∑ u₀ ∈ (emptySites (pullS i S)).filter (fun z => boxIsInteriorSite Q ⌈ℓ * R⌉₊ z),
              Φ (boxOtherWindowHoleConfig Q R ℓ hR u₀ (pullS i S)) +
            ∑ S : Conf (Site d.toNat L'), basisProb ρ' S *
            ∑ u₀ ∈ (emptySites (pullS i S)).filter (fun z => ¬boxIsInteriorSite Q ⌈ℓ * R⌉₊ z),
              Φ (otherWindowHoleConfig d L' R ℓ hR (shifts i + toTorus L' u₀.1) S)) := by
        trans ∑ S : Conf (Site d.toNat L'), ∑ i : Fin m, basisProb ρ' S *
            ∑ u₀ ∈ emptySites (pullS i S),
              Φ (otherWindowHoleConfig d L' R ℓ hR (shifts i + toTorus L' u₀.1) S)
        · refine Finset.sum_congr rfl fun S _ => ?_
          by_cases hS0 : basisProb ρ' S = 0
          · simp [hS0]
          · rw [hsplit_S S hS0, Finset.mul_sum]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← mul_add]; congr 1
          rw [← Finset.sum_filter_add_sum_filter_not (emptySites (pullS i S))
            (fun z => boxIsInteriorSite Q ⌈ℓ * R⌉₊ z)]
          congr 1
          refine Finset.sum_congr rfl fun u₀ hu₀ => ?_
          rw [hmatch_int i S u₀ (Finset.mem_filter.mp hu₀).2]
      have hint_i : ∀ i : Fin m,
          (n : ℝ)⁻¹ * ∑ S : Conf (Site d.toNat L'), basisProb ρ' S *
            ∑ u₀ ∈ (emptySites (pullS i S)).filter (fun z => boxIsInteriorSite Q ⌈ℓ * R⌉₊ z),
              Φ (boxOtherWindowHoleConfig Q R ℓ hR u₀ (pullS i S)) =
          boxTypicalHoleAvg Q R ℓ hR n Φ σ := by
        intro i; unfold boxTypicalHoleAvg; congr 1
        rw [← Finset.sum_fiberwise_of_maps_to (g := pullS i) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun S_Q _ => ?_
        have h1 : ∑ S ∈ Finset.univ.filter (fun S => pullS i S = S_Q), basisProb ρ' S *
            ∑ u₀ ∈ (emptySites (pullS i S)).filter (fun z => boxIsInteriorSite Q ⌈ℓ * R⌉₊ z),
              Φ (boxOtherWindowHoleConfig Q R ℓ hR u₀ (pullS i S)) =
            (∑ S ∈ Finset.univ.filter (fun S => pullS i S = S_Q), basisProb ρ' S) *
            ∑ u₀ ∈ (emptySites S_Q).filter (fun z => boxIsInteriorSite Q ⌈ℓ * R⌉₊ z),
              Φ (boxOtherWindowHoleConfig Q R ℓ hR u₀ S_Q) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [(Finset.mem_filter.mp hS).2]
        rw [h1, hmarg_basis i S_Q]
      rw [hsum_split, Nat.cast_mul, mul_inv, mul_assoc, Finset.mul_sum, Finset.mul_sum]
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
      have havg_int : ∑ i : Fin m, (m : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ S : Conf (Site d.toNat L'), basisProb ρ' S *
          ∑ u₀ ∈ (emptySites (pullS i S)).filter (fun z => boxIsInteriorSite Q ⌈ℓ * R⌉₊ z),
            Φ (boxOtherWindowHoleConfig Q R ℓ hR u₀ (pullS i S))) =
          boxTypicalHoleAvg Q R ℓ hR n Φ σ := by
        simp_rw [hint_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]
      rw [havg_int, ← Finset.mul_sum]
    rw [htor_eq, add_sub_cancel_left]
    -- Bound the boundary remainder by `boxBoundaryHoleFrac`
    have hbdry_i : ∀ i : Fin m,
        |(n : ℝ)⁻¹ * ∑ S : Conf (Site d.toNat L'), basisProb ρ' S *
          ∑ u₀ ∈ (emptySites (pullS i S)).filter (fun z => ¬boxIsInteriorSite Q ⌈ℓ * R⌉₊ z),
            Φ (otherWindowHoleConfig d L' R ℓ hR (shifts i + toTorus L' u₀.1) S)| ≤
        boxBoundaryHoleFrac Q R ℓ n σ := by
      intro i
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      unfold boxBoundaryHoleFrac
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ S : Conf (Site d.toNat L'), |basisProb ρ' S *
              ∑ u₀ ∈ (emptySites (pullS i S)).filter (fun z => ¬boxIsInteriorSite Q ⌈ℓ * R⌉₊ z), _|
          ≤ ∑ S : Conf (Site d.toNat L'), basisProb ρ' S *
              (((emptySites (pullS i S)).filter (fun z => ¬boxIsInteriorSite Q ⌈ℓ * R⌉₊ z)).card : ℝ) := by
            refine Finset.sum_le_sum fun S _ => ?_
            rw [abs_mul, abs_of_nonneg (basisProb_nonneg hpos' S)]
            refine mul_le_mul_of_nonneg_left ?_ (basisProb_nonneg hpos' S)
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ u₀ ∈ (emptySites (pullS i S)).filter (fun z => ¬boxIsInteriorSite Q ⌈ℓ * R⌉₊ z), |Φ _|
                ≤ ∑ _u₀ ∈ (emptySites (pullS i S)).filter (fun z => ¬boxIsInteriorSite Q ⌈ℓ * R⌉₊ z), (1 : ℝ) :=
                  Finset.sum_le_sum fun _ _ => hΦ1 _
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = ∑ S_Q : Conf ↥Q.sites, basisProb σ S_Q *
              (((emptySites S_Q).filter (fun z => ¬boxIsInteriorSite Q ⌈ℓ * R⌉₊ z)).card : ℝ) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := pullS i) (t := Finset.univ)
              (fun _ _ => Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun S_Q _ => ?_
            have h1 : ∑ S ∈ Finset.univ.filter (fun S => pullS i S = S_Q), basisProb ρ' S *
                (((emptySites (pullS i S)).filter (fun z => ¬boxIsInteriorSite Q ⌈ℓ * R⌉₊ z)).card : ℝ) =
                (∑ S ∈ Finset.univ.filter (fun S => pullS i S = S_Q), basisProb ρ' S) *
                (((emptySites S_Q).filter (fun z => ¬boxIsInteriorSite Q ⌈ℓ * R⌉₊ z)).card : ℝ) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]
            rw [h1, hmarg_basis i S_Q]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    calc (m : ℝ)⁻¹ * |∑ i : Fin m, _|
        ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, |_| := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, boxBoundaryHoleFrac Q R ℓ n σ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hbdry_i i) (by positivity)
      _ = boxBoundaryHoleFrac Q R ℓ n σ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hm_pos.ne']
  · -- Typical-hole spin norm bound
    set R := polaronR d U
    have hR := polaronR_pos d hU
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hside_le : ∀ j, 2 * Q.side j ≤ L' := fun j => Nat.le_of_dvd (NeZero.pos L') (hdiv j)
    have hside_lt : ∀ j, Q.side j < L' := fun j => lt_of_le_of_lt (hQ j).2 h2qL'
    let pullX : Fin m → Finset (Site d.toNat L') → Finset ↥Q.sites := fun i X =>
      Finset.univ.filter fun u : ↥Q.sites => shifts i + toTorus L' u.1 ∈ X
    have hinj_i : ∀ i : Fin m, Function.Injective (fun u : ↥Q.sites => shifts i + toTorus L' u.1) := by
      intro i u₁ u₂ heq
      apply Subtype.ext
      exact box_toTorus_injOn Q hside_lt u₁.2 u₂.2 (add_left_cancel heq)
    have hX_sub : ∀ X : Finset (Site d.toNat L'), holeSetProb ρ' X ≠ 0 →
        X ⊆ Finset.univ.biUnion fun i : Fin m => Q.sites.image fun x => shifts i + toTorus L' x := by
      intro X hX0
      by_contra hnot
      apply hX0; unfold holeSetProb
      refine Finset.sum_eq_zero fun S _ => ?_
      split_ifs with hS
      · by_contra hS0
        exact hnot (hS ▸ hholes_sub S hS0)
      · rfl
    have hsplit_X : ∀ X : Finset (Site d.toNat L'), holeSetProb ρ' X ≠ 0 →
        X = Finset.univ.biUnion fun i : Fin m =>
          (pullX i X).image (fun u : ↥Q.sites => shifts i + toTorus L' u.1) := by
      intro X hX0
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, pullX, Finset.mem_filter]
      constructor
      · intro hx
        rcases Finset.mem_biUnion.mp (hX_sub X hX0 hx) with ⟨i, _, hxi⟩
        rcases Finset.mem_image.mp hxi with ⟨v, hv, rfl⟩
        exact ⟨i, ⟨v, hv⟩, hx, rfl⟩
      · rintro ⟨i, u, hu, rfl⟩; exact hu
    -- Decompose `typicalHoleSpinNorm ρ'` into `boxTypicalSpinAvg σ` + boundary remainder
    have htor_eq : typicalHoleSpinNorm d L' R ℓ (m * n) ρ' =
        boxTypicalSpinAvg Q R ℓ n σ +
        (m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ X : Finset (Site d.toNat L'),
          ∑ u₀ ∈ (pullX i X).filter (fun z => ¬boxIsInteriorSite Q ⌈ℓ * R⌉₊ z),
            holeSetProb ρ' X *
              condBoxSpinSq ρ' X (typicalWindowBox d L' R ℓ (shifts i + toTorus L' u₀.1)) /
              ((1 / 2 : ℝ) * ((typicalWindowBox d L' R ℓ (shifts i + toTorus L' u₀.1)).card : ℝ)) ^ 2 := by
      unfold typicalHoleSpinNorm
      have h1 : ∑ X : Finset (Site d.toNat L'), holeSetProb ρ' X *
            (((m * n : ℕ) : ℝ)⁻¹ * ∑ x₀ ∈ X,
              condBoxSpinSq ρ' X (typicalWindowBox d L' R ℓ x₀) /
                ((1 / 2 : ℝ) * ((typicalWindowBox d L' R ℓ x₀).card : ℝ)) ^ 2) =
          (m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * (
            ∑ X : Finset (Site d.toNat L'),
              ∑ u₀ ∈ (pullX i X).filter (fun z => boxIsInteriorSite Q ⌈ℓ * R⌉₊ z),
                holeSetProb ρ' X *
                  condBoxSpinSq ρ' X (typicalWindowBox d L' R ℓ (shifts i + toTorus L' u₀.1)) /
                  ((1 / 2 : ℝ) * ((typicalWindowBox d L' R ℓ (shifts i + toTorus L' u₀.1)).card : ℝ)) ^ 2 +
            ∑ X : Finset (Site d.toNat L'),
              ∑ u₀ ∈ (pullX i X).filter (fun z => ¬boxIsInteriorSite Q ⌈ℓ * R⌉₊ z),
                holeSetProb ρ' X *
                  condBoxSpinSq ρ' X (typicalWindowBox d L' R ℓ (shifts i + toTorus L' u₀.1)) /
                  ((1 / 2 : ℝ) * ((typicalWindowBox d L' R ℓ (shifts i + toTorus L' u₀.1)).card : ℝ)) ^ 2) := by
        have hstep : ∀ X : Finset (Site d.toNat L'),
            holeSetProb ρ' X * (((m * n : ℕ) : ℝ)⁻¹ * ∑ x₀ ∈ X,
              condBoxSpinSq ρ' X (typicalWindowBox d L' R ℓ x₀) /
                ((1 / 2 : ℝ) * ((typicalWindowBox d L' R ℓ x₀).card : ℝ)) ^ 2) =
            (m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ u₀ ∈ pullX i X,
              holeSetProb ρ' X *
                condBoxSpinSq ρ' X (typicalWindowBox d L' R ℓ (shifts i + toTorus L' u₀.1)) /
                ((1 / 2 : ℝ) * ((typicalWindowBox d L' R ℓ (shifts i + toTorus L' u₀.1)).card : ℝ)) ^ 2 := by
          intro X
          by_cases hX0 : holeSetProb ρ' X = 0
          · simp [hX0]
          · rw [Nat.cast_mul, mul_inv, mul_comm (m : ℝ)⁻¹]
            have hsum_dom : ∑ x₀ ∈ X,
                condBoxSpinSq ρ' X (typicalWindowBox d L' R ℓ x₀) /
                  ((1 / 2 : ℝ) * ((typicalWindowBox d L' R ℓ x₀).card : ℝ)) ^ 2 =
                ∑ i : Fin m, ∑ u₀ ∈ pullX i X,
                  condBoxSpinSq ρ' X (typicalWindowBox d L' R ℓ (shifts i + toTorus L' u₀.1)) /
                    ((1 / 2 : ℝ) * ((typicalWindowBox d L' R ℓ (shifts i + toTorus L' u₀.1)).card : ℝ)) ^ 2 := by
              rw [Finset.sum_congr (hsplit_X X hX0) fun _ _ => rfl, Finset.sum_biUnion]
              · refine Finset.sum_congr rfl fun i _ => Finset.sum_image fun u₁ _ u₂ _ h => hinj_i i h
              · intro i₁ _ i₂ _ hne
                refine Disjoint.mono ?_ ?_ (hdisj hne) <;>
                  (intro x hx; rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩; exact Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩)
            rw [hsum_dom]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u₀ _ => by ring
        simp_rw [hstep]
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun X _ => ?_
        exact (Finset.sum_filter_add_sum_filter_not (pullX i X) (fun z => boxIsInteriorSite Q ⌈ℓ * R⌉₊ z) _).symm
      rw [h1]
      have hint_i : ∀ i : Fin m,
          (n : ℝ)⁻¹ * ∑ X : Finset (Site d.toNat L'),
            ∑ u₀ ∈ (pullX i X).filter (fun z => boxIsInteriorSite Q ⌈ℓ * R⌉₊ z),
              holeSetProb ρ' X *
                condBoxSpinSq ρ' X (typicalWindowBox d L' R ℓ (shifts i + toTorus L' u₀.1)) /
                ((1 / 2 : ℝ) * ((typicalWindowBox d L' R ℓ (shifts i + toTorus L' u₀.1)).card : ℝ)) ^ 2 =
          boxTypicalSpinAvg Q R ℓ n σ := by
        intro i
        rw [← Finset.sum_fiberwise_of_maps_to (g := pullX i) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        unfold boxTypicalSpinAvg
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun X_Q _ => ?_
        have hswap : ∑ X ∈ Finset.univ.filter (fun X => pullX i X = X_Q),
            ∑ u₀ ∈ (pullX i X).filter (fun z => boxIsInteriorSite Q ⌈ℓ * R⌉₊ z),
              holeSetProb ρ' X *
                condBoxSpinSq ρ' X (typicalWindowBox d L' R ℓ (shifts i + toTorus L' u₀.1)) /
                ((1 / 2 : ℝ) * ((typicalWindowBox d L' R ℓ (shifts i + toTorus L' u₀.1)).card : ℝ)) ^ 2 =
            ∑ u₀ ∈ X_Q.filter (fun z => boxIsInteriorSite Q ⌈ℓ * R⌉₊ z),
              (∑ X ∈ Finset.univ.filter (fun X => pullX i X = X_Q),
                holeSetProb ρ' X * condBoxSpinSq ρ' X
                  ((boxWindowBox Q R ℓ u₀).image fun v : ↥Q.sites => shifts i + toTorus L' v.1)) /
                ((1 / 2 : ℝ) * ((boxWindowBox Q R ℓ u₀).card : ℝ)) ^ 2 := by
          have hrew : ∀ X ∈ Finset.univ.filter (fun X => pullX i X = X_Q),
              ∑ u₀ ∈ (pullX i X).filter (fun z => boxIsInteriorSite Q ⌈ℓ * R⌉₊ z),
                holeSetProb ρ' X *
                  condBoxSpinSq ρ' X (typicalWindowBox d L' R ℓ (shifts i + toTorus L' u₀.1)) /
                  ((1 / 2 : ℝ) * ((typicalWindowBox d L' R ℓ (shifts i + toTorus L' u₀.1)).card : ℝ)) ^ 2 =
              ∑ u₀ ∈ X_Q.filter (fun z => boxIsInteriorSite Q ⌈ℓ * R⌉₊ z),
                holeSetProb ρ' X *
                  condBoxSpinSq ρ' X ((boxWindowBox Q R ℓ u₀).image fun v : ↥Q.sites => shifts i + toTorus L' v.1) /
                  ((1 / 2 : ℝ) * ((boxWindowBox Q R ℓ u₀).card : ℝ)) ^ 2 := by
            intro X hX
            rw [(Finset.mem_filter.mp hX).2]
            refine Finset.sum_congr rfl fun u₀ hu₀ => ?_
            have hweq := (shifted_box_window_eq hR hℓ Q hside_le (shifts i) u₀ (Finset.mem_filter.mp hu₀).2).1
            rw [hweq, Finset.card_image_of_injective _ (hinj_i i)]
          rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
          refine Finset.sum_congr rfl fun u₀ _ => (Finset.sum_div _ _ _).symm
        rw [hswap]
        conv_rhs => rw [← mul_assoc, mul_comm (holeSetProb σ X_Q), mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun u₀ _ => ?_
        rw [hmarg_spin i X_Q (boxWindowBox Q R ℓ u₀)]; ring
      simp_rw [mul_add, Finset.sum_add_distrib, hint_i]
      rw [mul_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ hm_pos.ne']
    rw [htor_eq, add_sub_cancel_left]
    -- Bound the nonneg boundary spin remainder by `3 * boxBoundaryHoleFrac`
    have hW_card1 : ∀ x₀ : Site d.toNat L', 1 ≤ (typicalWindowBox d L' R ℓ x₀).card := fun x₀ => by
      refine Finset.card_pos.mpr ⟨x₀, ?_⟩
      rw [typicalWindowBox, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun j => ?_⟩
      have h0 : windowCoord (x₀ j - x₀ j) = 0 := by
        rw [sub_self]; unfold windowCoord
        have hL0 : 0 < L' := NeZero.pos L'
        rw [ZMod.val_zero, mul_zero, ite_eq_left hL0]; simp
      rw [h0, Int.cast_zero]; exact ⟨by linarith [mul_pos hℓ hR], by positivity⟩
    have hbdry_i : ∀ i : Fin m,
        0 ≤ (n : ℝ)⁻¹ * ∑ X : Finset (Site d.toNat L'),
          ∑ u₀ ∈ (pullX i X).filter (fun z => ¬boxIsInteriorSite Q ⌈ℓ * R⌉₊ z),
            holeSetProb ρ' X *
              condBoxSpinSq ρ' X (typicalWindowBox d L' R ℓ (shifts i + toTorus L' u₀.1)) /
              ((1 / 2 : ℝ) * ((typicalWindowBox d L' R ℓ (shifts i + toTorus L' u₀.1)).card : ℝ)) ^ 2 ∧
        (n : ℝ)⁻¹ * ∑ X : Finset (Site d.toNat L'),
          ∑ u₀ ∈ (pullX i X).filter (fun z => ¬boxIsInteriorSite Q ⌈ℓ * R⌉₊ z),
            holeSetProb ρ' X *
              condBoxSpinSq ρ' X (typicalWindowBox d L' R ℓ (shifts i + toTorus L' u₀.1)) /
              ((1 / 2 : ℝ) * ((typicalWindowBox d L' R ℓ (shifts i + toTorus L' u₀.1)).card : ℝ)) ^ 2 ≤
          3 * boxBoundaryHoleFrac Q R ℓ n σ := by
      intro i
      have hpX_nn : ∀ X, 0 ≤ holeSetProb ρ' X := fun X =>
        Finset.sum_nonneg fun S _ => by split_ifs; exacts [basisProb_nonneg hpos' S, le_rfl]
      constructor
      · refine mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun X _ =>
          Finset.sum_nonneg fun u₀ _ => ?_)
        rw [mul_div_assoc]
        exact mul_nonneg (hpX_nn X)
          (condBoxSpinSq_div_bounds ρ' hpos' X _ (hW_card1 _)).1
      · have hle3 : ∑ X : Finset (Site d.toNat L'),
            ∑ u₀ ∈ (pullX i X).filter (fun z => ¬boxIsInteriorSite Q ⌈ℓ * R⌉₊ z),
              holeSetProb ρ' X *
                condBoxSpinSq ρ' X (typicalWindowBox d L' R ℓ (shifts i + toTorus L' u₀.1)) /
                ((1 / 2 : ℝ) * ((typicalWindowBox d L' R ℓ (shifts i + toTorus L' u₀.1)).card : ℝ)) ^ 2 ≤
            3 * ∑ X : Finset (Site d.toNat L'), holeSetProb ρ' X *
              (((pullX i X).filter (fun z => ¬boxIsInteriorSite Q ⌈ℓ * R⌉₊ z)).card : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun X _ => ?_
          calc ∑ u₀ ∈ (pullX i X).filter (fun z => ¬boxIsInteriorSite Q ⌈ℓ * R⌉₊ z), _
              ≤ ∑ _u₀ ∈ (pullX i X).filter (fun z => ¬boxIsInteriorSite Q ⌈ℓ * R⌉₊ z),
                  (3 * holeSetProb ρ' X) := by
                refine Finset.sum_le_sum fun u₀ _ => ?_
                have h3 := (condBoxSpinSq_div_bounds ρ' hpos' X
                  (typicalWindowBox d L' R ℓ (shifts i + toTorus L' u₀.1))
                  (hW_card1 (shifts i + toTorus L' u₀.1))).2
                calc holeSetProb ρ' X * condBoxSpinSq ρ' X _ / _
                    = holeSetProb ρ' X * (condBoxSpinSq ρ' X _ / _) := mul_div_assoc _ _ _
                  _ ≤ holeSetProb ρ' X * 3 := mul_le_mul_of_nonneg_left h3 (hpX_nn X)
                  _ = 3 * holeSetProb ρ' X := mul_comm _ _
            _ = 3 * (holeSetProb ρ' X *
                  (((pullX i X).filter (fun z => ¬boxIsInteriorSite Q ⌈ℓ * R⌉₊ z)).card : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
        have hsum_eq_bf : ∑ X : Finset (Site d.toNat L'), holeSetProb ρ' X *
              (((pullX i X).filter (fun z => ¬boxIsInteriorSite Q ⌈ℓ * R⌉₊ z)).card : ℝ) =
            ∑ S_Q : Conf ↥Q.sites, basisProb σ S_Q *
              (((emptySites S_Q).filter (fun z => ¬boxIsInteriorSite Q ⌈ℓ * R⌉₊ z)).card : ℝ) := by
          let pullS : Conf (Site d.toNat L') → Conf ↥Q.sites := fun S =>
            Finset.univ.filter fun p : ↥Q.sites × Fin 2 => (shifts i + toTorus L' p.1.1, p.2) ∈ S
          have hpull_emp : ∀ S : Conf (Site d.toNat L'), pullX i (emptySites S) = emptySites (pullS S) := by
            intro S; ext u
            simp only [pullX, emptySites, pullS, Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 : ∑ X : Finset (Site d.toNat L'), holeSetProb ρ' X *
                (((pullX i X).filter (fun z => ¬boxIsInteriorSite Q ⌈ℓ * R⌉₊ z)).card : ℝ) =
              ∑ S : Conf (Site d.toNat L'), basisProb ρ' S *
                (((emptySites (pullS S)).filter (fun z => ¬boxIsInteriorSite Q ⌈ℓ * R⌉₊ z)).card : ℝ) := by
            unfold holeSetProb
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.sum_eq_single (emptySites S)]
            · change (if emptySites S = emptySites S then basisProb ρ' S else 0) * _ = _
              rw [ite_eq_left rfl, hpull_emp S]
            · intro X _ hX
              change (if emptySites S = X then basisProb ρ' S else 0) * _ = 0
              rw [ite_eq_right (Ne.symm hX), zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := pullS) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun S_Q _ => ?_
          have h2 : ∑ S ∈ Finset.univ.filter (fun S => pullS S = S_Q), basisProb ρ' S *
              (((emptySites (pullS S)).filter (fun z => ¬boxIsInteriorSite Q ⌈ℓ * R⌉₊ z)).card : ℝ) =
              (∑ S ∈ Finset.univ.filter (fun S => pullS S = S_Q), basisProb ρ' S) *
              (((emptySites S_Q).filter (fun z => ¬boxIsInteriorSite Q ⌈ℓ * R⌉₊ z)).card : ℝ) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]
          rw [h2, hmarg_basis i S_Q]
        unfold boxBoundaryHoleFrac
        rw [hsum_eq_bf] at hle3
        have hmul := mul_le_mul_of_nonneg_left hle3 (inv_nonneg.mpr hn_pos.le)
        linarith
    have hnn_tot : 0 ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, _ :=
      mul_nonneg (inv_nonneg.mpr hm_pos.le) (Finset.sum_nonneg fun i _ => (hbdry_i i).1)
    rw [abs_of_nonneg hnn_tot]
    calc (m : ℝ)⁻¹ * ∑ i : Fin m, _
        ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, (3 * boxBoundaryHoleFrac Q R ℓ n σ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hbdry_i i).2) (by positivity)
      _ = 3 * boxBoundaryHoleFrac Q R ℓ n σ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hm_pos.ne']

/-- Complete `Sec7.BoxLocInputs d` bundle for Theorem 1.5 (`Sec7Typical`). -/
theorem boxLocInputs (d : Dim) : Sec7.BoxLocInputs d where
  prop_4_2 := proposition_4_2 d
  lem_4_1_state := lemma_4_1_state_boxloc d
  prop_5_1 := proposition_5_1 d
  upper_bound := Sec6.energy_upper_bound d

end HubbardSurface.Sec5Main
