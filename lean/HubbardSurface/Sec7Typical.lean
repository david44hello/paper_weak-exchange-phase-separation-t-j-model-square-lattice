-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Sec7SpinLimit

/-!
# Section 7.3 & 7.4: Near-Minimal Energy States (Proposition 7.2) and Main Theorem 1.5

The law of the other holes follows from the retained ensemble in
`Sec7VolumeConclusion`. The same ensemble yields the spin limit in
`Sec7SpinLimit`.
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

/-! ## Proposition 7.2 (`prop:near`, Section 7.3) -/

/-- **Proposition 7.2 (States with nearly the smallest energy, parts (i) and (ii)).** -/
theorem proposition_7_2_of_inputs (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (lem_7_1 : Lem71Inputs d) (palm_dpp : PalmInputs d ℓ) :
    ∃ R₀ : ℝ → ℝ → ℝ, (∀ ε c, 0 < R₀ ε c) ∧
      ∀ (L : ℕ → ℕ) [∀ n, NeZero (L n)]
        (_hL : ∀ n, IsEvenTorusSize (L n))
        (U : ℕ → ℝ) (hU : ∀ n, 0 < U n)
        (h : ℕ → ℕ) (hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n))
        (ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
        (hpos : ∀ n, (ρ n).IsPositive)
        (htr : ∀ n, LinearMap.trace ℂ _ (ρ n) = 1)
        (hsupp : ∀ n, LinearMap.range (ρ n) ≤ projectedSpace (Site d.toNat (L n)) ⊓
          electronSector (Site d.toNat (L n) × Fin 2) (torusSites d (L n) - h n))
        (ε c : ℕ → ℝ)
        (_hε_pos : ∀ n, 0 < ε n ∧ ε n < 1)
        (_hε_lim : Tendsto ε atTop (𝓝 0))
        (_hc : ∀ n, 0 < c n ∧ c n ≤ rhoStarConst d / 2)
        (_hR : ∀ n, R₀ (ε n) (c n) ≤ polaronR d (U n))
        (_hLR : ∀ n, R₀ (ε n) (c n) * polaronR d (U n) ≤ (L n : ℝ))
        (_hdens : ∀ n, |((h n : ℝ) * polaronR d (U n) ^ d.toReal) /
            (torusSites d (L n) : ℝ) - c n| ≤ ε n * c n)
        (_henergy : ∀ n, stateDopingY d (L n) (U n) (h n) (ρ n) ≤
            (kappaConst d + ε n) * (h n : ℝ) * polaronR d (U n) ^ (-2 : ℤ)),
        Tendsto (fun n =>
            typicalHoleProcessLaw d (L n) (polaronR d (U n)) ℓ (polaronR_pos d (hU n))
              (h n) (hh n).1 (hh n).2 (ρ n) (hpos n) (htr n) (hsupp n))
          atTop (𝓝 palm_dpp.μ_palm) ∧
        Tendsto (fun n =>
            typicalHoleSpinNorm d (L n) (polaronR d (U n)) ℓ (h n) (ρ n))
          atTop (𝓝 1) := by
  obtain ⟨R₀, hbase, hpart⟩ := proposition_7_2_holes d ℓ hℓ lem_7_1 palm_dpp
  refine ⟨R₀, hbase, ?_⟩
  intro L inst hL U hU h hh ρ hp htr hs ε c hε he hc hR hLR hd hY
  obtain ⟨hlaw, hr, hlr, A, hρ, hξ, ha⟩ :=
    hpart L hL U hU h hh ρ hp htr hs ε c hε he hc hR hLR hd hY
  refine ⟨hlaw, ?_⟩
  have hξ0 : Tendsto (fun n => (A n).ξ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun n => (A n).hξ.le) hξ
  have hp' : ∀ n, (A n).ρ.IsPositive := fun n => by rw [hρ n]; exact hp n
  have hspin := ha.spin_limit hℓ hr hlr hp' hξ0 palm_dpp.μ_palm palm_dpp.is_palm
  exact hspin.congr fun n => by rw [hρ n]

/-- Uniform box-interior convergence claim (equation (7.9) of Section 7.4) derived by periodic
box insertion (`lem_4_1_state`) and contradiction against `proposition_7_2_of_inputs`. -/
private lemma good_box_observable_approx (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (lem_7_1 : Lem71Inputs d) (palm_dpp : PalmInputs d ℓ) (box_loc : BoxLocInputs d) :
    (∀ (Φ : PointConfig d.toNat ℓ → ℝ), Continuous Φ → (∀ ζ, |Φ ζ| ≤ 1) →
      ∀ δ : ℝ, 0 < δ →
        ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
          ∃ R_M : ℝ, 0 < R_M ∧
            ∀ (U : ℝ) (hU : 0 < U), R_M ≤ polaronR d U →
              ∀ (Q : Box d.toNat),
                (∀ j, ⌈(((k + 3 : ℕ) : ℝ) ^ 4) * polaronR d U⌉₊ ≤ Q.side j ∧
                  Q.side j ≤ 2 * ⌈(((k + 3 : ℕ) : ℝ) ^ 4) * polaronR d U⌉₊) →
              ∀ (n : ℕ), 1 ≤ n → n ≤ Q.sites.card →
              ∀ (σ : Module.End ℂ (Fock (↥Q.sites × Fin 2))),
                σ.IsPositive → LinearMap.trace ℂ _ σ = 1 →
                LinearMap.range σ ≤ projectedSpace ↥Q.sites ⊓
                  electronSector (↥Q.sites × Fin 2) (Q.sites.card - n) →
                polaronR d U ^ 2 / (n : ℝ) *
                    (stateExpect (boxHamiltonian Q (exchangeJ U) n) σ +
                      exchangeDensity d.toNat * exchangeJ U * (Q.sites.card : ℝ)) ≤
                  kappaConst d + 1 / ((k + 3 : ℕ) : ℝ) →
                |boxTypicalHoleAvg Q (polaronR d U) ℓ (polaronR_pos d hU) n Φ σ -
                    ∫ ζ, Φ ζ ∂(palm_dpp.μ_palm : Measure (PointConfig d.toNat ℓ))| ≤
                  1 * boxBoundaryHoleFrac Q (polaronR d U) ℓ n σ + δ) ∧
    (∀ δ : ℝ, 0 < δ →
      ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
        ∃ R_M : ℝ, 0 < R_M ∧
          ∀ (U : ℝ) (_hU : 0 < U), R_M ≤ polaronR d U →
            ∀ (Q : Box d.toNat),
              (∀ j, ⌈(((k + 3 : ℕ) : ℝ) ^ 4) * polaronR d U⌉₊ ≤ Q.side j ∧
                Q.side j ≤ 2 * ⌈(((k + 3 : ℕ) : ℝ) ^ 4) * polaronR d U⌉₊) →
            ∀ (n : ℕ), 1 ≤ n → n ≤ Q.sites.card →
            ∀ (σ : Module.End ℂ (Fock (↥Q.sites × Fin 2))),
              σ.IsPositive → LinearMap.trace ℂ _ σ = 1 →
              LinearMap.range σ ≤ projectedSpace ↥Q.sites ⊓
                electronSector (↥Q.sites × Fin 2) (Q.sites.card - n) →
              polaronR d U ^ 2 / (n : ℝ) *
                  (stateExpect (boxHamiltonian Q (exchangeJ U) n) σ +
                    exchangeDensity d.toNat * exchangeJ U * (Q.sites.card : ℝ)) ≤
                kappaConst d + 1 / ((k + 3 : ℕ) : ℝ) →
              |boxTypicalSpinAvg Q (polaronR d U) ℓ n σ - 1| ≤
                3 * boxBoundaryHoleFrac Q (polaronR d U) ℓ n σ + δ) := by
  obtain ⟨R₀, hR₀_pos, hprop72⟩ := proposition_7_2_of_inputs d ℓ hℓ lem_7_1 palm_dpp
  obtain ⟨C_ins, hCins_pos, hlem41⟩ := box_loc.lem_4_1_state
  have hρ_pos : 0 < rhoStarConst d := rhoStarConst_pos d
  have hnat : (d.toNat : ℝ) = d.toReal := by cases d <;> rfl
  have hd1 : 1 ≤ d.toNat := by cases d <;> decide
  -- Unified contradiction argument for both hole test functions and spin
  have hcommon :
      ∀ (B_mult : ℝ) (obs_tor : ∀ (L' : ℕ) [NeZero L'] (U : ℝ) (hU : 0 < U) (h' : ℕ)
          (hh1 : 1 ≤ h') (hhN : h' ≤ torusSites d L')
          (ρ' : Module.End ℂ (Fock (Site d.toNat L' × Fin 2)))
          (hpos' : ρ'.IsPositive) (htr' : LinearMap.trace ℂ _ ρ' = 1)
          (hsupp' : LinearMap.range ρ' ≤ projectedSpace (Site d.toNat L') ⊓
            electronSector (Site d.toNat L' × Fin 2) (torusSites d L' - h')), ℝ)
        (obs_box : ∀ (Q : Box d.toNat) (U : ℝ) (hU : 0 < U) (n : ℕ)
          (σ : Module.End ℂ (Fock (↥Q.sites × Fin 2))), ℝ)
        (target : ℝ),
        (∀ (L' : ℕ → ℕ) [∀ m, NeZero (L' m)] (hL' : ∀ m, IsEvenTorusSize (L' m))
          (U' : ℕ → ℝ) (hU' : ∀ m, 0 < U' m)
          (h' : ℕ → ℕ) (hh' : ∀ m, 1 ≤ h' m ∧ h' m ≤ torusSites d (L' m))
          (ρ' : ∀ m, Module.End ℂ (Fock (Site d.toNat (L' m) × Fin 2)))
          (hpos' : ∀ m, (ρ' m).IsPositive) (htr' : ∀ m, LinearMap.trace ℂ _ (ρ' m) = 1)
          (hsupp' : ∀ m, LinearMap.range (ρ' m) ≤ projectedSpace (Site d.toNat (L' m)) ⊓
            electronSector (Site d.toNat (L' m) × Fin 2) (torusSites d (L' m) - h' m))
          (ε' c' : ℕ → ℝ)
          (hε'_pos : ∀ m, 0 < ε' m ∧ ε' m < 1) (hε'_lim : Tendsto ε' atTop (𝓝 0))
          (hc' : ∀ m, 0 < c' m ∧ c' m ≤ rhoStarConst d / 2)
          (hR' : ∀ m, R₀ (ε' m) (c' m) ≤ polaronR d (U' m))
          (hLR' : ∀ m, R₀ (ε' m) (c' m) * polaronR d (U' m) ≤ (L' m : ℝ))
          (hdens' : ∀ m, |((h' m : ℝ) * polaronR d (U' m) ^ d.toReal) /
              (torusSites d (L' m) : ℝ) - c' m| ≤ ε' m * c' m)
          (hen' : ∀ m, stateDopingY d (L' m) (U' m) (h' m) (ρ' m) ≤
              (kappaConst d + ε' m) * (h' m : ℝ) * polaronR d (U' m) ^ (-2 : ℤ)),
          Tendsto (fun m => obs_tor (L' m) (U' m) (hU' m) (h' m) (hh' m).1 (hh' m).2
            (ρ' m) (hpos' m) (htr' m) (hsupp' m)) atTop (𝓝 target)) →
        (∀ (U : ℝ) (hU : 0 < U) (q : ℕ) (hq1 : 1 ≤ q)
          (Q : Box d.toNat) (hQ : ∀ j, q ≤ Q.side j ∧ Q.side j ≤ 2 * q)
          (n : ℕ) (hn1 : 1 ≤ n) (hnQ : n ≤ Q.sites.card)
          (σ : Module.End ℂ (Fock (↥Q.sites × Fin 2)))
          (hσpos : σ.IsPositive) (hσtr : LinearMap.trace ℂ _ σ = 1)
          (hσsupp : LinearMap.range σ ≤ projectedSpace ↥Q.sites ⊓
            electronSector (↥Q.sites × Fin 2) (Q.sites.card - n))
          (L' : ℕ) [NeZero L'], IsEvenTorusSize L' → 2 * q < L' →
          (∀ j, 2 * Q.side j ∣ L') →
          ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmN : m * Q.sites.card ≤ torusSites d L'),
          ∃ (ρ' : Module.End ℂ (Fock (Site d.toNat L' × Fin 2)))
            (hpos' : ρ'.IsPositive) (htr' : LinearMap.trace ℂ _ ρ' = 1)
            (hsupp' : LinearMap.range ρ' ≤ projectedSpace (Site d.toNat L') ⊓
              electronSector (Site d.toNat L' × Fin 2) (torusSites d L' - m * n)),
            stateDopingY d L' U (m * n) ρ' ≤
              (m : ℝ) *
                (stateExpect (boxHamiltonian Q (exchangeJ U) n) σ +
                  exchangeDensity d.toNat * exchangeJ U * (Q.sites.card : ℝ) +
                  C_ins * exchangeJ U * (q : ℝ) ^ (d.toNat - 1)) ∧
            |obs_tor L' U hU (m * n) (Nat.mul_pos hm1 hn1)
                ((Nat.mul_le_mul_left m hnQ).trans hmN) ρ' hpos' htr' hsupp' -
              obs_box Q U hU n σ| ≤
              B_mult * boxBoundaryHoleFrac Q (polaronR d U) ℓ n σ) →
        ∀ δ : ℝ, 0 < δ →
          ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
            ∃ R_M : ℝ, 0 < R_M ∧
              ∀ (U : ℝ) (hU : 0 < U), R_M ≤ polaronR d U →
                ∀ (Q : Box d.toNat),
                  (∀ j, ⌈(((k + 3 : ℕ) : ℝ) ^ 4) * polaronR d U⌉₊ ≤ Q.side j ∧
                    Q.side j ≤ 2 * ⌈(((k + 3 : ℕ) : ℝ) ^ 4) * polaronR d U⌉₊) →
                ∀ (n : ℕ), 1 ≤ n → n ≤ Q.sites.card →
                ∀ (σ : Module.End ℂ (Fock (↥Q.sites × Fin 2))),
                  σ.IsPositive → LinearMap.trace ℂ _ σ = 1 →
                  LinearMap.range σ ≤ projectedSpace ↥Q.sites ⊓
                    electronSector (↥Q.sites × Fin 2) (Q.sites.card - n) →
                  polaronR d U ^ 2 / (n : ℝ) *
                      (stateExpect (boxHamiltonian Q (exchangeJ U) n) σ +
                        exchangeDensity d.toNat * exchangeJ U * (Q.sites.card : ℝ)) ≤
                    kappaConst d + 1 / ((k + 3 : ℕ) : ℝ) →
                  |obs_box Q U hU n σ - target| ≤
                    B_mult * boxBoundaryHoleFrac Q (polaronR d U) ℓ n σ + δ := by
    intro B_mult obs_tor obs_box target hconv hins δ hδ
    by_contra hnot
    push Not at hnot
    -- Extract a strictly increasing sequence `k_seq m ≥ m` failing every `R_M`
    have hstep : ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
        ∀ R_M : ℝ, 0 < R_M →
          ∃ (U : ℝ) (hU : 0 < U), R_M ≤ polaronR d U ∧
            ∃ (Q : Box d.toNat),
              (∀ j, ⌈(((k + 3 : ℕ) : ℝ) ^ 4) * polaronR d U⌉₊ ≤ Q.side j ∧
                Q.side j ≤ 2 * ⌈(((k + 3 : ℕ) : ℝ) ^ 4) * polaronR d U⌉₊) ∧
              ∃ (n : ℕ), 1 ≤ n ∧ n ≤ Q.sites.card ∧
                ∃ (σ : Module.End ℂ (Fock (↥Q.sites × Fin 2))),
                  σ.IsPositive ∧ LinearMap.trace ℂ _ σ = 1 ∧
                  LinearMap.range σ ≤ projectedSpace ↥Q.sites ⊓
                    electronSector (↥Q.sites × Fin 2) (Q.sites.card - n) ∧
                  polaronR d U ^ 2 / (n : ℝ) *
                      (stateExpect (boxHamiltonian Q (exchangeJ U) n) σ +
                        exchangeDensity d.toNat * exchangeJ U * (Q.sites.card : ℝ)) ≤
                    kappaConst d + 1 / ((k + 3 : ℕ) : ℝ) ∧
                  B_mult * boxBoundaryHoleFrac Q (polaronR d U) ℓ n σ + δ <
                    |obs_box Q U hU n σ - target| := by
      intro K
      obtain ⟨k, hk, hall⟩ := hnot K
      exact ⟨k, hk, fun R_M hRM => hall R_M hRM⟩
    let kSeq : ℕ → ℕ := fun m => Classical.choose (hstep m)
    have hk_ge : ∀ m, m ≤ kSeq m := fun m => (Classical.choose_spec (hstep m)).1
    let sSeq : ℕ → ℝ := fun m => ((kSeq m + 3 : ℕ) : ℝ)
    have hs_pos : ∀ m, 3 ≤ sSeq m := fun m => by
      dsimp only [sSeq]; exact_mod_cast (by omega : 3 ≤ kSeq m + 3)
    let εSeq : ℕ → ℝ := fun m => 2 / sSeq m
    have hε_bounds : ∀ m, 0 < εSeq m ∧ εSeq m < 1 := fun m => by
      have hs3 := hs_pos m
      refine ⟨by dsimp [εSeq]; positivity, ?_⟩
      dsimp [εSeq]; rw [div_lt_one (by linarith)]; linarith
    have hε_tend : Tendsto εSeq atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have hs_top : Tendsto sSeq atTop atTop :=
        Filter.tendsto_atTop_mono (fun m => by
          dsimp [sSeq]; exact_mod_cast (le_trans (hk_ge m) (Nat.le_add_right _ 3))) h1
      simpa [εSeq, div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hs_top)
    let cSeq : ℕ → ℝ := fun m => min ((4 * sSeq m ^ 4) ^ (-((d.toNat : ℝ)))) (rhoStarConst d / 2)
    have hc_bounds : ∀ m, 0 < cSeq m ∧ cSeq m ≤ rhoStarConst d / 2 := fun m => by
      have hs3 := hs_pos m
      refine ⟨lt_min (Real.rpow_pos_of_pos (by positivity) _) (by positivity), min_le_right _ _⟩
    let RMin : ℕ → ℝ := fun m =>
      max 2 (max (R₀ (εSeq m) (cSeq m)) (C_ins * (2 * sSeq m ^ 4) ^ (d.toNat - 1) * sSeq m + 1))
    have hRMin_pos : ∀ m, 0 < RMin m := fun m => lt_of_lt_of_le two_pos (le_max_left _ _)
    have hfail := fun m => (Classical.choose_spec (hstep m)).2 (RMin m) (hRMin_pos m)
    choose USeq hUSeq hRSeq_ge QSeq hQSeq nSeq hn1Seq hnQSeq σSeq hσpos hσtr hσsupp hrQ hbad using hfail
    let RSeq : ℕ → ℝ := fun m => polaronR d (USeq m)
    let qSeq : ℕ → ℕ := fun m => ⌈sSeq m ^ 4 * RSeq m⌉₊
    have hR_ge2 : ∀ m, 2 ≤ RSeq m := fun m => (le_max_left _ _).trans (hRSeq_ge m)
    have hq_pos : ∀ m, 1 ≤ qSeq m := fun m => by
      dsimp [qSeq]
      have : 0 < sSeq m ^ 4 * RSeq m := by have := hs_pos m; have := hR_ge2 m; positivity
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr this).ne'
    have hq_upper : ∀ m, (qSeq m : ℝ) ≤ 2 * sSeq m ^ 4 * RSeq m := fun m => by
      have hs3 := hs_pos m
      have hR2 := hR_ge2 m
      have h1 : (qSeq m : ℝ) < sSeq m ^ 4 * RSeq m + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (1 : ℝ) ≤ sSeq m ^ 4 * RSeq m := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hs3 4]
      linarith
    have hQcard_le : ∀ m, (QSeq m).sites.card ≤ (2 * qSeq m) ^ d.toNat := fun m =>
      card_box_sites_le (QSeq m) (fun j => (hQSeq m j).2)
    have hQcard_real : ∀ m, ((QSeq m).sites.card : ℝ) ≤ (4 * sSeq m ^ 4 * RSeq m) ^ d.toNat := fun m => by
      calc ((QSeq m).sites.card : ℝ) ≤ ((2 * qSeq m : ℕ) : ℝ) ^ d.toNat := by
            exact_mod_cast hQcard_le m
        _ = (2 * (qSeq m : ℝ)) ^ d.toNat := by push_cast; rfl
        _ ≤ (2 * (2 * sSeq m ^ 4 * RSeq m)) ^ d.toNat :=
            pow_le_pow_left₀ (by positivity) (by linarith [hq_upper m]) _
        _ = (4 * sSeq m ^ 4 * RSeq m) ^ d.toNat := by ring
    -- Base even period `P_m = 4 * ∏_j side_j`
    let PSeq : ℕ → ℕ := fun m => 4 * ∏ j : Fin d.toNat, (QSeq m).side j
    have hP_ge4 : ∀ m, 4 ≤ PSeq m := fun m => by
      have hprod : 1 ≤ ∏ j : Fin d.toNat, (QSeq m).side j :=
        Finset.one_le_prod fun j _ => (QSeq m).side_pos j
      dsimp [PSeq]; omega
    -- Scale multiplier `S_m` making `L'_m = P_m * S_m` large enough for both `L' ≥ R₀ R` and density error
    let SSeq : ℕ → ℕ := fun m =>
      max 2 (max ⌈R₀ (εSeq m) (cSeq m) * RSeq m⌉₊
        (⌈((nSeq m : ℝ) * RSeq m ^ d.toNat / (εSeq m * cSeq m))⌉₊ + 2 * qSeq m + 1))
    let L'Seq : ℕ → ℕ := fun m => PSeq m * SSeq m
    have hL'_ge4 : ∀ m, 4 ≤ L'Seq m := fun m => by
      have h1 := hP_ge4 m
      have h2 : 2 ≤ SSeq m := le_max_left _ _
      dsimp [L'Seq]; nlinarith
    have _hL'_ne : ∀ m, NeZero (L'Seq m) := fun m => ⟨by have := hL'_ge4 m; omega⟩
    have hL'_even : ∀ m, IsEvenTorusSize (L'Seq m) := fun m =>
      ⟨hL'_ge4 m, ⟨2 * (∏ j, (QSeq m).side j) * SSeq m, by dsimp [L'Seq, PSeq]; ring⟩⟩
    have hL'_gt_2q : ∀ m, 2 * qSeq m < L'Seq m := fun m => by
      have h1 := hP_ge4 m
      have h2 : 2 * qSeq m + 1 ≤ SSeq m := by
        have : ⌈((nSeq m : ℝ) * RSeq m ^ d.toNat / (εSeq m * cSeq m))⌉₊ + 2 * qSeq m + 1 ≤ SSeq m :=
          (le_max_right _ _).trans (le_max_right _ _)
        omega
      dsimp [L'Seq]; nlinarith
    have hL'_dvd : ∀ m j, 2 * (QSeq m).side j ∣ L'Seq m := fun m j => by
      refine ⟨2 * (∏ i ∈ Finset.univ.erase j, (QSeq m).side i) * SSeq m, ?_⟩
      dsimp [L'Seq, PSeq]
      have hsplit := (Finset.mul_prod_erase Finset.univ (fun i => (QSeq m).side i) (Finset.mem_univ j)).symm
      calc (4 * ∏ i : Fin d.toNat, (QSeq m).side i) * SSeq m
          = (4 * ((QSeq m).side j * ∏ i ∈ Finset.univ.erase j, (QSeq m).side i)) * SSeq m := by
            rw [← hsplit]
        _ = 2 * (QSeq m).side j * (2 * (∏ i ∈ Finset.univ.erase j, (QSeq m).side i) * SSeq m) := by
            ring
    -- Number of copies `m_copy` of `QSeq m`
    let mCopy : ℕ → ℕ := fun m =>
      ⌈cSeq m * (RSeq m ^ d.toNat)⁻¹ * (torusSites d (L'Seq m) : ℝ) / (nSeq m : ℝ)⌉₊
    have hmCopy_pos : ∀ m, 1 ≤ mCopy m := fun m => by
      dsimp [mCopy]
      have hc0 := (hc_bounds m).1
      have hR0 : 0 < RSeq m := lt_of_lt_of_le two_pos (hR_ge2 m)
      have hN0 : (0 : ℝ) < (torusSites d (L'Seq m) : ℝ) := by
        unfold torusSites; have := hL'_ge4 m; positivity
      have hn0 : (0 : ℝ) < (nSeq m : ℝ) := by exact_mod_cast hn1Seq m
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
    have hL'_ge_S : ∀ m, (SSeq m : ℝ) ≤ (L'Seq m : ℝ) := fun m => by
      have h1 : SSeq m ≤ PSeq m * SSeq m := by
        simpa only [one_mul] using
          Nat.mul_le_mul_right (SSeq m) (by have := hP_ge4 m; omega : 1 ≤ PSeq m)
      exact_mod_cast h1
    have hN'_ge_S : ∀ m, (SSeq m : ℝ) ≤ (torusSites d (L'Seq m) : ℝ) := fun m => by
      unfold torusSites
      calc (SSeq m : ℝ) ≤ (L'Seq m : ℝ) := hL'_ge_S m
        _ = (L'Seq m : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (L'Seq m : ℝ) ^ d.toNat := pow_le_pow_right₀ (by have := hL'_ge4 m; exact_mod_cast (by omega : 1 ≤ L'Seq m)) hd1
        _ = ((L'Seq m ^ d.toNat : ℕ) : ℝ) := by push_cast; rfl
    have hnR_div_N : ∀ m, (nSeq m : ℝ) * RSeq m ^ d.toNat / (torusSites d (L'Seq m) : ℝ) ≤
        εSeq m * cSeq m := fun m => by
      have hεc : 0 < εSeq m * cSeq m := mul_pos (hε_bounds m).1 (hc_bounds m).1
      have hS_ge : (nSeq m : ℝ) * RSeq m ^ d.toNat / (εSeq m * cSeq m) ≤ (SSeq m : ℝ) := by
        let M_ceil := ⌈(nSeq m : ℝ) * RSeq m ^ d.toNat / (εSeq m * cSeq m)⌉₊
        have h1 : (nSeq m : ℝ) * RSeq m ^ d.toNat / (εSeq m * cSeq m) ≤ (M_ceil : ℝ) := Nat.le_ceil _
        have h2 : M_ceil ≤ SSeq m :=
          (Nat.le_add_right M_ceil (2 * qSeq m + 1)).trans
            ((le_max_right _ _).trans (le_max_right 2 _))
        exact h1.trans (by exact_mod_cast h2)
      have hN_ge := hS_ge.trans (hN'_ge_S m)
      have hN0 : (0 : ℝ) < (torusSites d (L'Seq m) : ℝ) := by
        unfold torusSites; have := hL'_ge4 m; positivity
      rw [div_le_iff₀ hN0]
      rw [div_le_iff₀ hεc] at hN_ge
      nlinarith
    have hmCopy_fit : ∀ m, mCopy m * (QSeq m).sites.card ≤ torusSites d (L'Seq m) := fun m => by
      have hR0 : 0 < RSeq m := lt_of_lt_of_le two_pos (hR_ge2 m)
      have hc_box : cSeq m ≤ ((4 * sSeq m ^ 4) ^ d.toNat)⁻¹ := by
        calc cSeq m ≤ (4 * sSeq m ^ 4) ^ (-((d.toNat : ℝ))) := min_le_left _ _
          _ = ((4 * sSeq m ^ 4) ^ d.toNat)⁻¹ := by
              rw [Real.rpow_neg (by have := hs_pos m; positivity), Real.rpow_natCast]
      have h1n : (1 : ℝ) ≤ (nSeq m : ℝ) := by exact_mod_cast hn1Seq m
      have hdvd_N : (QSeq m).sites.card ∣ torusSites d (L'Seq m) := by
        have hcardQ : (QSeq m).sites.card = ∏ j : Fin d.toNat, (QSeq m).side j := by
          unfold Box.sites; rw [Fintype.card_piFinset]
          exact Finset.prod_congr rfl fun j _ => by simp [Int.card_Ico]
        rw [hcardQ]
        unfold torusSites
        have hP_dvd : (∏ j : Fin d.toNat, (QSeq m).side j) ∣ L'Seq m :=
          ⟨4 * SSeq m, by dsimp [L'Seq, PSeq]; ring⟩
        exact dvd_trans hP_dvd (dvd_pow_self _ (by cases d <;> decide))
      obtain ⟨K_tiles, hK_tiles⟩ := hdvd_N
      have hle_K : cSeq m * (RSeq m ^ d.toNat)⁻¹ * (torusSites d (L'Seq m) : ℝ) / (nSeq m : ℝ) ≤
          (K_tiles : ℝ) := by
        have hQ_pos : (0 : ℝ) < ((QSeq m).sites.card : ℝ) := by
          have := lt_of_lt_of_le Nat.zero_lt_one ((hn1Seq m).trans (hnQSeq m))
          exact_mod_cast this
        have hcr : cSeq m * (RSeq m ^ d.toNat)⁻¹ ≤ ((QSeq m).sites.card : ℝ)⁻¹ := by
          have hQr := hQcard_real m
          have h4s_pos : 0 < 4 * sSeq m ^ 4 := by have := hs_pos m; positivity
          calc cSeq m * (RSeq m ^ d.toNat)⁻¹
              ≤ ((4 * sSeq m ^ 4) ^ d.toNat)⁻¹ * (RSeq m ^ d.toNat)⁻¹ :=
                mul_le_mul_of_nonneg_right hc_box (by positivity)
            _ = ((4 * sSeq m ^ 4 * RSeq m) ^ d.toNat)⁻¹ := by
                field_simp [h4s_pos.ne', hR0.ne']; exact mul_pow _ _ _
            _ ≤ ((QSeq m).sites.card : ℝ)⁻¹ := inv_anti₀ hQ_pos hQr
        calc cSeq m * (RSeq m ^ d.toNat)⁻¹ * (torusSites d (L'Seq m) : ℝ) / (nSeq m : ℝ)
            ≤ cSeq m * (RSeq m ^ d.toNat)⁻¹ * (torusSites d (L'Seq m) : ℝ) / 1 :=
              div_le_div_of_nonneg_left (by have := (hc_bounds m).1; positivity) zero_lt_one h1n
          _ ≤ ((QSeq m).sites.card : ℝ)⁻¹ * (torusSites d (L'Seq m) : ℝ) := by
              rw [div_one]; exact mul_le_mul_of_nonneg_right hcr (Nat.cast_nonneg _)
          _ = (K_tiles : ℝ) := by
              rw [hK_tiles]; push_cast; rw [inv_mul_cancel_left₀ hQ_pos.ne']
      have hm_le_K : mCopy m ≤ K_tiles := Nat.ceil_le.mpr hle_K
      rw [hK_tiles, mul_comm ((QSeq m).sites.card) K_tiles]
      exact Nat.mul_le_mul_right _ hm_le_K
    -- Apply `hins` to construct the periodic tiled state `ρ'_m` on `L'Seq m`
    have htile := fun m => hins (USeq m) (hUSeq m) (qSeq m) (hq_pos m) (QSeq m) (hQSeq m)
      (nSeq m) (hn1Seq m) (hnQSeq m) (σSeq m) (hσpos m) (hσtr m) (hσsupp m)
      (L'Seq m) (hL'_even m) (hL'_gt_2q m) (hL'_dvd m) (mCopy m) (hmCopy_pos m) (hmCopy_fit m)
    choose ρ'Seq hpos'Seq htr'Seq hsupp'Seq hen'Seq hobs'Seq using htile
    let h'Seq : ℕ → ℕ := fun m => mCopy m * nSeq m
    have hh'Seq : ∀ m, 1 ≤ h'Seq m ∧ h'Seq m ≤ torusSites d (L'Seq m) := fun m =>
      ⟨Nat.mul_pos (hmCopy_pos m) (hn1Seq m),
        (Nat.mul_le_mul_left (mCopy m) (hnQSeq m)).trans (hmCopy_fit m)⟩
    have hR'_ok : ∀ m, R₀ (εSeq m) (cSeq m) ≤ RSeq m := fun m =>
      ((le_max_left _ _).trans (le_max_right _ _)).trans (hRSeq_ge m)
    have hLR'_ok : ∀ m, R₀ (εSeq m) (cSeq m) * RSeq m ≤ (L'Seq m : ℝ) := fun m => by
      have h1 : R₀ (εSeq m) (cSeq m) * RSeq m ≤ (⌈R₀ (εSeq m) (cSeq m) * RSeq m⌉₊ : ℝ) :=
        Nat.le_ceil _
      have h2 : (⌈R₀ (εSeq m) (cSeq m) * RSeq m⌉₊ : ℝ) ≤ (SSeq m : ℝ) := by
        exact_mod_cast (le_max_left _ _).trans (le_max_right 2 _)
      exact (h1.trans h2).trans (hL'_ge_S m)
    have hdens'_ok : ∀ m,
        |((h'Seq m : ℝ) * RSeq m ^ d.toReal) / (torusSites d (L'Seq m) : ℝ) - cSeq m| ≤
          εSeq m * cSeq m := fun m => by
      have hR0 : 0 < RSeq m := lt_of_lt_of_le two_pos (hR_ge2 m)
      have hn0 : (0 : ℝ) < (nSeq m : ℝ) := by exact_mod_cast hn1Seq m
      have hN0 : (0 : ℝ) < (torusSites d (L'Seq m) : ℝ) := by
        unfold torusSites; have := hL'_ge4 m; positivity
      have hRpow : RSeq m ^ d.toReal = RSeq m ^ d.toNat := by
        rw [← hnat, Real.rpow_natCast]
      rw [hRpow]
      have hge : cSeq m ≤ ((h'Seq m : ℝ) * RSeq m ^ d.toNat) / (torusSites d (L'Seq m) : ℝ) := by
        have hceil : cSeq m * (RSeq m ^ d.toNat)⁻¹ * (torusSites d (L'Seq m) : ℝ) / (nSeq m : ℝ) ≤
            (mCopy m : ℝ) := Nat.le_ceil _
        rw [div_le_iff₀ hn0] at hceil
        rw [le_div_iff₀ hN0]
        dsimp [h'Seq]; push_cast
        have hcancel : cSeq m * (RSeq m ^ d.toNat)⁻¹ * (torusSites d (L'Seq m) : ℝ) * RSeq m ^ d.toNat =
            cSeq m * (torusSites d (L'Seq m) : ℝ) := by
          field_simp [hR0.ne']
        nlinarith [mul_le_mul_of_nonneg_right hceil (pow_nonneg hR0.le d.toNat), hcancel]
      have hle : ((h'Seq m : ℝ) * RSeq m ^ d.toNat) / (torusSites d (L'Seq m) : ℝ) ≤
          cSeq m + (nSeq m : ℝ) * RSeq m ^ d.toNat / (torusSites d (L'Seq m) : ℝ) := by
        have hlt : (mCopy m : ℝ) ≤
            cSeq m * (RSeq m ^ d.toNat)⁻¹ * (torusSites d (L'Seq m) : ℝ) / (nSeq m : ℝ) + 1 :=
          (Nat.ceil_lt_add_one (by have := (hc_bounds m).1; positivity)).le
        have hmul := mul_le_mul_of_nonneg_right hlt hn0.le
        rw [add_mul, div_mul_cancel₀ _ hn0.ne', one_mul] at hmul
        have hmul2 := mul_le_mul_of_nonneg_right hmul (pow_nonneg hR0.le d.toNat)
        have hdiv := div_le_div_of_nonneg_right hmul2 hN0.le
        dsimp [h'Seq]; push_cast
        refine hdiv.trans (le_of_eq ?_)
        field_simp [hR0.ne', hN0.ne']
      rw [abs_le]
      exact ⟨by linarith [ mul_pos (hε_bounds m).1 (hc_bounds m).1 ],
        by linarith [hnR_div_N m]⟩
    have hen'_ok : ∀ m, stateDopingY d (L'Seq m) (USeq m) (h'Seq m) (ρ'Seq m) ≤
        (kappaConst d + εSeq m) * (h'Seq m : ℝ) * RSeq m ^ (-2 : ℤ) := fun m => by
      have hR0 : 0 < RSeq m := lt_of_lt_of_le two_pos (hR_ge2 m)
      have hn0 : (0 : ℝ) < (nSeq m : ℝ) := by exact_mod_cast hn1Seq m
      have hm0 : (0 : ℝ) < (mCopy m : ℝ) := by exact_mod_cast hmCopy_pos m
      have hRinv : RSeq m ^ (-2 : ℤ) = (RSeq m ^ 2)⁻¹ := polaronR_inv_sq d (hUSeq m)
      have hJ_R : RSeq m ^ 2 * exchangeJ (USeq m) = (RSeq m ^ d.toNat)⁻¹ :=
        polaronR_sq_mul_exchangeJ d (hUSeq m)
      have hsurf : RSeq m ^ 2 * (C_ins * exchangeJ (USeq m) * (qSeq m : ℝ) ^ (d.toNat - 1)) /
          (nSeq m : ℝ) ≤ 1 / sSeq m := by
        have h1n : (1 : ℝ) ≤ (nSeq m : ℝ) := by exact_mod_cast hn1Seq m
        have hqpow : (qSeq m : ℝ) ^ (d.toNat - 1) ≤ (2 * sSeq m ^ 4) ^ (d.toNat - 1) * RSeq m ^ (d.toNat - 1) := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hq_upper m) _
        have hRsplit : RSeq m ^ (d.toNat - 1) * (RSeq m ^ d.toNat)⁻¹ = (RSeq m)⁻¹ := by
          field_simp [hR0.ne']
          rw [← pow_succ, Nat.sub_add_cancel hd1]
        have hR_large : C_ins * (2 * sSeq m ^ 4) ^ (d.toNat - 1) * sSeq m ≤ RSeq m := by
          have := ((le_max_right _ _).trans (le_max_right 2 _)).trans (hRSeq_ge m)
          linarith
        calc RSeq m ^ 2 * (C_ins * exchangeJ (USeq m) * (qSeq m : ℝ) ^ (d.toNat - 1)) / (nSeq m : ℝ)
            ≤ RSeq m ^ 2 * (C_ins * exchangeJ (USeq m) * (qSeq m : ℝ) ^ (d.toNat - 1)) / 1 :=
              div_le_div_of_nonneg_left (by have := div_pos (by norm_num : (0 : ℝ) < 4) (hUSeq m); unfold exchangeJ at *; positivity) zero_lt_one h1n
          _ = C_ins * (RSeq m ^ 2 * exchangeJ (USeq m)) * (qSeq m : ℝ) ^ (d.toNat - 1) := by ring
          _ ≤ C_ins * (RSeq m ^ d.toNat)⁻¹ * ((2 * sSeq m ^ 4) ^ (d.toNat - 1) * RSeq m ^ (d.toNat - 1)) := by
              rw [hJ_R]; exact mul_le_mul_of_nonneg_left hqpow (by positivity)
          _ = C_ins * (2 * sSeq m ^ 4) ^ (d.toNat - 1) * (RSeq m ^ (d.toNat - 1) * (RSeq m ^ d.toNat)⁻¹) := by ring
          _ = C_ins * (2 * sSeq m ^ 4) ^ (d.toNat - 1) / RSeq m := by rw [hRsplit, div_eq_mul_inv]
          _ ≤ 1 / sSeq m := by
              rw [div_le_div_iff₀ hR0 (by linarith [hs_pos m])]
              linarith
      have hr_tot : RSeq m ^ 2 / (nSeq m : ℝ) *
          (stateExpect (boxHamiltonian (QSeq m) (exchangeJ (USeq m)) (nSeq m)) (σSeq m) +
            exchangeDensity d.toNat * exchangeJ (USeq m) * ((QSeq m).sites.card : ℝ) +
            C_ins * exchangeJ (USeq m) * (qSeq m : ℝ) ^ (d.toNat - 1)) ≤
          kappaConst d + εSeq m := by
        have hsplit : RSeq m ^ 2 / (nSeq m : ℝ) *
            (stateExpect (boxHamiltonian (QSeq m) (exchangeJ (USeq m)) (nSeq m)) (σSeq m) +
              exchangeDensity d.toNat * exchangeJ (USeq m) * ((QSeq m).sites.card : ℝ) +
              C_ins * exchangeJ (USeq m) * (qSeq m : ℝ) ^ (d.toNat - 1)) =
            RSeq m ^ 2 / (nSeq m : ℝ) *
              (stateExpect (boxHamiltonian (QSeq m) (exchangeJ (USeq m)) (nSeq m)) (σSeq m) +
                exchangeDensity d.toNat * exchangeJ (USeq m) * ((QSeq m).sites.card : ℝ)) +
            RSeq m ^ 2 * (C_ins * exchangeJ (USeq m) * (qSeq m : ℝ) ^ (d.toNat - 1)) / (nSeq m : ℝ) := by
          ring
        rw [hsplit]
        have hε_eq : εSeq m = 1 / sSeq m + 1 / sSeq m := by dsimp [εSeq]; ring
        linarith [hrQ m, hsurf]
      calc stateDopingY d (L'Seq m) (USeq m) (h'Seq m) (ρ'Seq m)
          ≤ (mCopy m : ℝ) *
              (stateExpect (boxHamiltonian (QSeq m) (exchangeJ (USeq m)) (nSeq m)) (σSeq m) +
                exchangeDensity d.toNat * exchangeJ (USeq m) * ((QSeq m).sites.card : ℝ) +
                C_ins * exchangeJ (USeq m) * (qSeq m : ℝ) ^ (d.toNat - 1)) := hen'Seq m
        _ = ((mCopy m : ℝ) * (nSeq m : ℝ) * (RSeq m ^ 2)⁻¹) *
              (RSeq m ^ 2 / (nSeq m : ℝ) *
                (stateExpect (boxHamiltonian (QSeq m) (exchangeJ (USeq m)) (nSeq m)) (σSeq m) +
                  exchangeDensity d.toNat * exchangeJ (USeq m) * ((QSeq m).sites.card : ℝ) +
                  C_ins * exchangeJ (USeq m) * (qSeq m : ℝ) ^ (d.toNat - 1))) := by
              field_simp [hn0.ne', hR0.ne']
        _ ≤ ((mCopy m : ℝ) * (nSeq m : ℝ) * (RSeq m ^ 2)⁻¹) * (kappaConst d + εSeq m) :=
              mul_le_mul_of_nonneg_left hr_tot (by positivity)
        _ = (kappaConst d + εSeq m) * (h'Seq m : ℝ) * RSeq m ^ (-2 : ℤ) := by
              rw [hRinv]; dsimp [h'Seq]; push_cast; ring
    have htend := hconv L'Seq hL'_even USeq hUSeq h'Seq hh'Seq ρ'Seq hpos'Seq htr'Seq hsupp'Seq
      εSeq cSeq hε_bounds hε_tend hc_bounds hR'_ok hLR'_ok hdens'_ok hen'_ok
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨M₀, hM₀⟩ := htend (δ / 2) (by positivity)
    have hclose := hM₀ M₀ le_rfl
    rw [Real.dist_eq] at hclose
    have htri : |obs_box (QSeq M₀) (USeq M₀) (hUSeq M₀) (nSeq M₀) (σSeq M₀) - target| ≤
        B_mult * boxBoundaryHoleFrac (QSeq M₀) (RSeq M₀) ℓ (nSeq M₀) (σSeq M₀) + δ / 2 := by
      have h1 := hobs'Seq M₀
      have h2 := abs_sub_le (obs_box (QSeq M₀) (USeq M₀) (hUSeq M₀) (nSeq M₀) (σSeq M₀))
        (obs_tor (L'Seq M₀) (USeq M₀) (hUSeq M₀) (h'Seq M₀) (hh'Seq M₀).1 (hh'Seq M₀).2
          (ρ'Seq M₀) (hpos'Seq M₀) (htr'Seq M₀) (hsupp'Seq M₀)) target
      rw [abs_sub_comm] at h1
      linarith [hclose.le]
    linarith [hbad M₀]
  refine ⟨fun Φ hΦc hΦ1 δ hδ => ?_, fun δ hδ => ?_⟩
  · refine hcommon 1
      (fun L' _ U hU h' hh1 hhN ρ' hpos' htr' hsupp' =>
        ∫ ζ, Φ ζ ∂(typicalHoleProcessLaw d L' (polaronR d U) ℓ (polaronR_pos d hU)
          h' hh1 hhN ρ' hpos' htr' hsupp' : Measure (PointConfig d.toNat ℓ)))
      (fun Q U hU n σ => boxTypicalHoleAvg Q (polaronR d U) ℓ (polaronR_pos d hU) n Φ σ)
      (∫ ζ, Φ ζ ∂(palm_dpp.μ_palm : Measure (PointConfig d.toNat ℓ)))
      (fun L' _ hL' U' hU' h' hh' ρ' hpos' htr' hsupp' ε' c' hε'0 hε'l hc' hR' hLR' hdens' hen' => by
        let Φb : PointConfig d.toNat ℓ →ᵇ ℝ :=
          ⟨⟨Φ, hΦc⟩, 2, fun x y => by
            rw [Real.dist_eq]
            have h1 := abs_sub_le (Φ x) 0 (Φ y)
            rw [sub_zero, zero_sub, abs_neg] at h1
            linarith [h1, hΦ1 x, hΦ1 y]⟩
        have hlaw := (hprop72 L' hL' U' hU' h' hh' ρ' hpos' htr' hsupp'
          ε' c' hε'0 hε'l hc' hR' hLR' hdens' hen').1
        exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlaw) Φb)
      (fun U hU q hq1 Q hQ n hn1 hnQ σ hσp hσt hσs L' _ hL' h2q hdvd m hm1 hmN => by
        obtain ⟨ρ', hp', ht', hs', hen', hΦ', _⟩ :=
          hlem41 ℓ hℓ U hU q hq1 Q hQ n hn1 hnQ σ hσp hσt hσs L' hL' h2q hdvd m hm1 hmN
        exact ⟨ρ', hp', ht', hs', hen', by simpa only [one_mul] using hΦ' Φ hΦc hΦ1⟩)
      δ hδ
  · refine hcommon 3
      (fun L' _ U _ h' _ _ ρ' _ _ _ => typicalHoleSpinNorm d L' (polaronR d U) ℓ h' ρ')
      (fun Q U _ n σ => boxTypicalSpinAvg Q (polaronR d U) ℓ n σ)
      1
      (fun L' _ hL' U' hU' h' hh' ρ' hpos' htr' hsupp' ε' c' hε'0 hε'l hc' hR' hLR' hdens' hen' =>
        (hprop72 L' hL' U' hU' h' hh' ρ' hpos' htr' hsupp'
          ε' c' hε'0 hε'l hc' hR' hLR' hdens' hen').2)
      (fun U hU q hq1 Q hQ n hn1 hnQ σ hσp hσt hσs L' _ hL' h2q hdvd m hm1 hmN => by
        obtain ⟨ρ', hp', ht', hs', hen', _, hsp'⟩ :=
          hlem41 ℓ hℓ U hU q hq1 Q hQ n hn1 hnQ σ hσp hσt hσs L' hL' h2q hdvd m hm1 hmN
        exact ⟨ρ', hp', ht', hs', hen', hsp'⟩)
      δ hδ

/-! ## Box Observable Bounds -/

private lemma boxTypicalHoleAvg_abs_le {d : ℕ} (Q : Box d) (R ℓ : ℝ) (hR : 0 < R)
    {n' : ℕ} (hn' : 1 ≤ n') (hnQ' : n' ≤ Q.sites.card)
    {Ψ : PointConfig d ℓ → ℝ} (hΨ1 : ∀ ζ, |Ψ ζ| ≤ 1)
    {σ : Module.End ℂ (Fock (↥Q.sites × Fin 2))}
    (hσp : σ.IsPositive) (hσt : LinearMap.trace ℂ (Fock (↥Q.sites × Fin 2)) σ = 1)
    (hσs : LinearMap.range σ ≤ projectedSpace ↥Q.sites ⊓
      electronSector (↥Q.sites × Fin 2) (Q.sites.card - n')) :
    |boxTypicalHoleAvg Q R ℓ hR n' Ψ σ| ≤ 1 := by
  have hσs' : LinearMap.range σ ≤ projectedSpace ↥Q.sites ⊓
      electronSector (↥Q.sites × Fin 2) (Fintype.card ↥Q.sites - n') := by
    rwa [Fintype.card_coe]
  unfold boxTypicalHoleAvg
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n'))]
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast hn'
  rw [inv_mul_le_iff₀ hn'_pos, mul_one]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ S, |basisProb σ S *
        ∑ x₀ ∈ (emptySites S).filter (fun z => boxIsInteriorSite Q ⌈ℓ * R⌉₊ z),
          Ψ (boxOtherWindowHoleConfig Q R ℓ hR x₀ S)|
      ≤ ∑ S, basisProb σ S * (n' : ℝ) := by
        refine Finset.sum_le_sum fun S _ => ?_
        rw [abs_mul, abs_of_nonneg (basisProb_nonneg hσp S)]
        by_cases hprob0 : basisProb σ S = 0
        · simp [hprob0]
        · refine mul_le_mul_of_nonneg_left ?_ (basisProb_nonneg hσp S)
          have hgoodS : NoDouble S ∧ S.card = Fintype.card ↥Q.sites - n' := by
            by_contra hbad
            have hbad' : ¬NoDouble S ∨ S.card ≠ Fintype.card ↥Q.sites - n' := by tauto
            exact hprob0 (basisProb_eq_zero_of_not_mem_range hσs' hbad')
          have hempty_card : (emptySites S).card = n' := by
            have hsum := card_emptySites_of_noDouble hgoodS.1
            rw [hgoodS.2, Fintype.card_coe] at hsum
            omega
          let FS := (emptySites S).filter (fun z => boxIsInteriorSite Q ⌈ℓ * R⌉₊ z)
          calc |∑ x₀ ∈ FS, Ψ (boxOtherWindowHoleConfig Q R ℓ hR x₀ S)|
              ≤ ∑ x₀ ∈ FS, |Ψ (boxOtherWindowHoleConfig Q R ℓ hR x₀ S)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _x₀ ∈ FS, (1 : ℝ) := Finset.sum_le_sum fun x₀ _ => hΨ1 _
            _ = (FS.card : ℝ) := by simp
            _ ≤ ((emptySites S).card : ℝ) := by
                exact_mod_cast
                  Finset.card_filter_le (emptySites S) (fun z => boxIsInteriorSite Q ⌈ℓ * R⌉₊ z)
            _ = (n' : ℝ) := by rw [hempty_card]
    _ = (n' : ℝ) := by rw [← Finset.sum_mul, sum_basisProb_eq_one hσt, one_mul]

private lemma boxTypicalSpinAvg_abs_le {d : ℕ} (Q : Box d) {R' ℓ : ℝ}
    (hR' : 0 < R') (hℓ : 0 < ℓ) {n' : ℕ} (hn' : 1 ≤ n') (hnQ' : n' ≤ Q.sites.card)
    {σ : Module.End ℂ (Fock (↥Q.sites × Fin 2))}
    (hσp : σ.IsPositive) (hσt : LinearMap.trace ℂ (Fock (↥Q.sites × Fin 2)) σ = 1)
    (hσs : LinearMap.range σ ≤ projectedSpace ↥Q.sites ⊓
      electronSector (↥Q.sites × Fin 2) (Q.sites.card - n')) :
    |boxTypicalSpinAvg Q R' ℓ n' σ| ≤ 3 := by
  have hσs' : LinearMap.range σ ≤ projectedSpace ↥Q.sites ⊓
      electronSector (↥Q.sites × Fin 2) (Fintype.card ↥Q.sites - n') := by
    rwa [Fintype.card_coe]
  have hW_card_ge1 : ∀ x₀ : ↥Q.sites, 1 ≤ (boxWindowBox Q R' ℓ x₀).card := by
    intro x₀
    refine Finset.one_le_card.mpr ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩⟩
    simp only [sub_self, Int.cast_zero]
    exact ⟨by linarith [mul_pos hℓ hR'], by linarith [mul_pos hℓ hR']⟩
  have hspin_nn : 0 ≤ boxTypicalSpinAvg Q R' ℓ n' σ := by
    unfold boxTypicalSpinAvg
    refine Finset.sum_nonneg fun X _ => mul_nonneg (holeSetProb_nonneg_of_pos hσp X)
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n'))
        (Finset.sum_nonneg fun x₀ _ => (condBoxSpinSq_div_bounds hσp X _ (hW_card_ge1 x₀)).1))
  rw [abs_of_nonneg hspin_nn]
  unfold boxTypicalSpinAvg
  calc ∑ X : Finset ↥Q.sites, holeSetProb σ X *
        ((n' : ℝ)⁻¹ * ∑ x₀ ∈ X.filter (fun z => boxIsInteriorSite Q ⌈ℓ * R'⌉₊ z),
          condBoxSpinSq σ X (boxWindowBox Q R' ℓ x₀) /
            ((1 / 2 : ℝ) * ((boxWindowBox Q R' ℓ x₀).card : ℝ)) ^ 2)
      ≤ ∑ X : Finset ↥Q.sites, holeSetProb σ X * 3 := by
        refine Finset.sum_le_sum fun X _ => ?_
        by_cases hp0 : holeSetProb σ X = 0
        · simp [hp0]
        · refine mul_le_mul_of_nonneg_left ?_ (holeSetProb_nonneg_of_pos hσp X)
          obtain ⟨S, _, hS_ne⟩ : ∃ S ∈ (Finset.univ : Finset (Finset (↥Q.sites × Fin 2))),
              (if (Finset.univ.filter fun y => (y, 0) ∉ S ∧ (y, 1) ∉ S) = X then basisProb σ S else 0) ≠ 0 :=
            Finset.exists_ne_zero_of_sum_ne_zero hp0
          rw [ite_ne_right_iff] at hS_ne
          obtain ⟨hSX, hS_ne⟩ := hS_ne
          have hgoodS : NoDouble S ∧ S.card = Fintype.card ↥Q.sites - n' := by
            by_contra hbad
            have hbad' : ¬NoDouble S ∨ S.card ≠ Fintype.card ↥Q.sites - n' := by tauto
            exact hS_ne (basisProb_eq_zero_of_not_mem_range hσs' hbad')
          have hXcard : X.card = n' := by
            have h1 : emptySites S = X := hSX
            have hsum := card_emptySites_of_noDouble hgoodS.1
            rw [h1, hgoodS.2, Fintype.card_coe] at hsum
            omega
          have hn'_pos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast hn'
          rw [inv_mul_le_iff₀ hn'_pos]
          let FX := X.filter (fun z => boxIsInteriorSite Q ⌈ℓ * R'⌉₊ z)
          calc ∑ x₀ ∈ FX,
                condBoxSpinSq σ X (boxWindowBox Q R' ℓ x₀) /
                  ((1 / 2 : ℝ) * ((boxWindowBox Q R' ℓ x₀).card : ℝ)) ^ 2
              ≤ ∑ _x₀ ∈ FX, (3 : ℝ) :=
                Finset.sum_le_sum fun x₀ _ =>
                  (condBoxSpinSq_div_bounds hσp X _ (hW_card_ge1 x₀)).2.2
            _ = (FX.card : ℝ) * 3 := by simp
            _ ≤ (X.card : ℝ) * 3 :=
                mul_le_mul_of_nonneg_right
                  (by exact_mod_cast Finset.card_filter_le X (fun z => boxIsInteriorSite Q ⌈ℓ * R'⌉₊ z))
                  (by norm_num)
            _ = (n' : ℝ) * 3 := by rw [hXcard]
    _ = 3 := by rw [← Finset.sum_mul, sum_holeSetProb_eq_one_of_tr hσt, one_mul]

/-! ## Theorem 1.5 (`thm:typical`, Section 7.4) -/

/-- Algebraic bad-box hole weight bound (equation (7.8) of Section 7.4). -/
private lemma bad_boxes_hole_bound {K_box M_loc : ℕ}
    {κ C_loc s : ℝ} {h_n : ℕ}
    (hκ : 0 < κ) (hCloc : 0 < C_loc) (hs : 3 ≤ s)
    (p_loc : Fin M_loc → ℝ) (n_box : Fin M_loc → Fin K_box → ℕ)
    (rBox : Fin M_loc → Fin K_box → ℝ)
    (hp_nn : ∀ α, 0 ≤ p_loc α) (hp_sum : ∑ α, p_loc α = 1)
    (hn_le_h : ∀ α, ∑ b, n_box α b ≤ h_n)
    (hr_low : ∀ α b, 1 ≤ n_box α b → κ - 1 / s ^ 2 ≤ rBox α b)
    (hsum_nr : ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) * rBox α b ≤
      (κ + (2 + 2 * C_loc) / s ^ 2) * (h_n : ℝ))
    (hsum_n_ge : (1 - 2 * C_loc / s ^ 2) * (h_n : ℝ) ≤
      ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ)) :
    ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b ∧ ¬(rBox α b ≤ κ + 1 / s), (n_box α b : ℝ) ≤
      ((4 + 4 * C_loc * (κ + 1)) / s) * (h_n : ℝ) := by
  have hmarkov :
      (1 / s) * (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b ∧ ¬(rBox α b ≤ κ + 1 / s), (n_box α b : ℝ)) ≤
      ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
        (n_box α b : ℝ) * (rBox α b - (κ - 1 / s ^ 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [← mul_assoc, mul_comm (1 / s) (p_loc α), mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hp_nn α)
    calc ∑ b with 1 ≤ n_box α b ∧ ¬(rBox α b ≤ κ + 1 / s), (1 / s) * (n_box α b : ℝ)
        ≤ ∑ b with 1 ≤ n_box α b ∧ ¬(rBox α b ≤ κ + 1 / s),
            (n_box α b : ℝ) * (rBox α b - (κ - 1 / s ^ 2)) := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hnotg : κ + 1 / s < rBox α b := lt_of_not_ge (Finset.mem_filter.mp hb).2.2
          have : 1 / s ≤ rBox α b - (κ - 1 / s ^ 2) := by
            have : (0 : ℝ) ≤ 1 / s ^ 2 := by positivity
            linarith
          nlinarith [Nat.cast_nonneg (α := ℝ) (n_box α b)]
      _ ≤ ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) * (rBox α b - (κ - 1 / s ^ 2)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.1⟩)
            fun b hb _ => mul_nonneg (Nat.cast_nonneg _)
              (sub_nonneg.mpr (hr_low α b (Finset.mem_filter.mp hb).2))
  have hrhs_expand :
      (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) * (rBox α b - (κ - 1 / s ^ 2))) =
      (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) * rBox α b) -
      (κ - 1 / s ^ 2) * (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← mul_assoc, mul_comm (κ - 1 / s ^ 2) (p_loc α), mul_assoc, ← mul_sub]
    refine congrArg (p_loc α * ·) ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hrhs_le :
      (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) * (rBox α b - (κ - 1 / s ^ 2))) ≤
      ((4 + 4 * C_loc * (κ + 1)) / s ^ 2) * (h_n : ℝ) := by
    rw [hrhs_expand]
    by_cases hκ_sign : 0 ≤ κ - 1 / s ^ 2
    · have h1 := mul_le_mul_of_nonneg_left hsum_n_ge hκ_sign
      have halg : (κ + (2 + 2 * C_loc) / s ^ 2) - (κ - 1 / s ^ 2) * (1 - 2 * C_loc / s ^ 2) ≤
          (4 + 4 * C_loc * (κ + 1)) / s ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have : ((κ + (2 + 2 * C_loc) / s ^ 2) - (κ - 1 / s ^ 2) * (1 - 2 * C_loc / s ^ 2)) * s ^ 2 =
            3 + 2 * C_loc + 2 * C_loc * κ - 2 * C_loc / s ^ 2 := by
          field_simp [(show s ≠ 0 by linarith)]; ring
        rw [this]
        have hck : 0 ≤ C_loc * κ := by positivity
        have hdiv_nn : 0 ≤ 2 * C_loc / s ^ 2 := by positivity
        nlinarith
      have h3 := mul_le_mul_of_nonneg_right halg (Nat.cast_nonneg h_n)
      linarith only [hsum_nr, h1, h3]
    · have hκ_lt : κ < 1 / s ^ 2 := by linarith
      have hsum_n_le : ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) ≤ (h_n : ℝ) := by
        calc ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ)
            ≤ ∑ α, p_loc α * (h_n : ℝ) := by
              refine Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ?_ (hp_nn α)
              have hle : ∑ b with 1 ≤ n_box α b, n_box α b ≤ h_n :=
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun _ _ _ => Nat.zero_le _)).trans (hn_le_h α)
              exact_mod_cast hle
          _ = (h_n : ℝ) := by rw [← Finset.sum_mul, hp_sum, one_mul]
      have h2 : -(κ - 1 / s ^ 2) * (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ)) ≤
          (1 / s ^ 2) * (h_n : ℝ) := by
        have : -(κ - 1 / s ^ 2) ≤ 1 / s ^ 2 := by linarith
        exact mul_le_mul this hsum_n_le (Finset.sum_nonneg fun α _ =>
          mul_nonneg (hp_nn α) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)) (by positivity)
      have h3 : κ + (2 + 2 * C_loc) / s ^ 2 + 1 / s ^ 2 ≤ (4 + 4 * C_loc * (κ + 1)) / s ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have hrew : (κ + (2 + 2 * C_loc) / s ^ 2 + 1 / s ^ 2) * s ^ 2 = κ * s ^ 2 + 3 + 2 * C_loc := by
          field_simp [(show s ≠ 0 by linarith)]; ring
        rw [hrew]
        have hκs : κ * s ^ 2 ≤ 1 := by
          rw [lt_div_iff₀ (by positivity)] at hκ_lt; linarith
        have hck : 0 ≤ C_loc * κ := by positivity
        nlinarith
      have h4 := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg h_n)
      linarith only [hsum_nr, h2, h4]
  have hmul_s := mul_le_mul_of_nonneg_left (hmarkov.trans hrhs_le) (by linarith : (0 : ℝ) ≤ s)
  have hl : s * ((1 / s) * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b ∧ ¬(rBox α b ≤ κ + 1 / s), (n_box α b : ℝ)) =
      ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b ∧ ¬(rBox α b ≤ κ + 1 / s), (n_box α b : ℝ) := by
    field_simp [(show s ≠ 0 by linarith)]
  have hr : s * (((4 + 4 * C_loc * (κ + 1)) / s ^ 2) * (h_n : ℝ)) =
      ((4 + 4 * C_loc * (κ + 1)) / s) * (h_n : ℝ) := by
    field_simp [(show s ≠ 0 by linarith)]
  linarith only [hmul_s, hl, hr]

/-- Algebraic energy sum bound in localized boxes (Section 7.4). -/
private lemma localized_sum_nr_bound {K_box M_loc : ℕ}
    {d_nat : ℕ} (hd1 : 1 ≤ d_nat)
    {κ C_loc s R Y_val J_val : ℝ} {q w h_n : ℕ}
    (hCloc_pos : 0 < C_loc) (hs4_ge81 : 81 ≤ s ^ 4) (hs2_pos : 0 < s ^ 2)
    (hR_pos : 0 < R) (hq_pos_r : (0 : ℝ) < (q : ℝ))
    (hq_ge : s ^ 4 * R ≤ (q : ℝ)) (hw_ge : s ^ 2 * R ≤ (w : ℝ)) (hw1 : 1 ≤ w)
    (hq_upper : (q : ℝ) ≤ 2 * s ^ 4 * R)
    (hR_surf : C_loc * (2 * s ^ 4) ^ (d_nat - 1) * s ^ 2 ≤ R)
    (hJ_R : R ^ 2 * J_val = (R ^ d_nat)⁻¹)
    (p_loc : Fin M_loc → ℝ) (n_box : Fin M_loc → Fin K_box → ℕ)
    (eBox : Fin M_loc → Fin K_box → ℝ)
    (hp_nn : ∀ α, 0 ≤ p_loc α) (hp_sum : ∑ α, p_loc α = 1)
    (hn_le_h : ∀ α, ∑ b, n_box α b ≤ h_n)
    (hen_loc : (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
        (eBox α b - C_loc * J_val * (q : ℝ) ^ (d_nat - 1))) -
      C_loc * (h_n : ℝ) / ((w : ℝ) * (q : ℝ)) ≤ Y_val)
    (hRY_le : R ^ 2 * Y_val ≤ (κ + 1 / s ^ 2) * (h_n : ℝ)) :
    let rBox := fun α b => if 1 ≤ n_box α b then R ^ 2 / (n_box α b : ℝ) * eBox α b else 0
    ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) * rBox α b ≤
      (κ + (2 + 2 * C_loc) / s ^ 2) * (h_n : ℝ) := by
  intro rBox
  have hmul_R2 := mul_le_mul_of_nonneg_left hen_loc (sq_nonneg R)
  have hq_surf : R ^ 2 * (C_loc * J_val * (q : ℝ) ^ (d_nat - 1)) ≤ 1 / s ^ 2 := by
    have hqpow : (q : ℝ) ^ (d_nat - 1) ≤ (2 * s ^ 4) ^ (d_nat - 1) * R ^ (d_nat - 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hq_upper _
    have hRsplit : R ^ (d_nat - 1) * (R ^ d_nat)⁻¹ = R⁻¹ := by
      field_simp [hR_pos.ne']
      rw [← pow_succ, Nat.sub_add_cancel hd1]
    calc R ^ 2 * (C_loc * J_val * (q : ℝ) ^ (d_nat - 1))
        = C_loc * (R ^ 2 * J_val) * (q : ℝ) ^ (d_nat - 1) := by ring
      _ ≤ C_loc * (R ^ d_nat)⁻¹ * ((2 * s ^ 4) ^ (d_nat - 1) * R ^ (d_nat - 1)) := by
          rw [hJ_R]
          exact mul_le_mul_of_nonneg_left hqpow
            (mul_nonneg hCloc_pos.le (inv_nonneg.mpr (pow_nonneg hR_pos.le _)))
      _ = C_loc * (2 * s ^ 4) ^ (d_nat - 1) * (R ^ (d_nat - 1) * (R ^ d_nat)⁻¹) := by ring
      _ = C_loc * (2 * s ^ 4) ^ (d_nat - 1) / R := by rw [hRsplit, div_eq_mul_inv]
      _ ≤ 1 / s ^ 2 := by
          rw [div_le_div_iff₀ hR_pos hs2_pos]
          linarith only [hR_surf]
  have hR2_wq : R ^ 2 * (C_loc * (h_n : ℝ) / ((w : ℝ) * (q : ℝ))) ≤ (C_loc / s ^ 2) * (h_n : ℝ) := by
    have hw_pos_r : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw1
    have hwq_pos : 0 < (w : ℝ) * (q : ℝ) := mul_pos hw_pos_r hq_pos_r
    have hs4_pos : 0 < s ^ 4 := by linarith only [hs4_ge81]
    have h1 : s ^ 6 * R ^ 2 ≤ (w : ℝ) * (q : ℝ) := by
      calc s ^ 6 * R ^ 2 = (s ^ 2 * R) * (s ^ 4 * R) := by ring
        _ ≤ (w : ℝ) * (q : ℝ) :=
          mul_le_mul hw_ge hq_ge (mul_nonneg hs4_pos.le hR_pos.le) hw_pos_r.le
    have h2 : R ^ 2 / ((w : ℝ) * (q : ℝ)) ≤ 1 / s ^ 2 := by
      rw [div_le_div_iff₀ hwq_pos hs2_pos]
      have hs26 : s ^ 2 ≤ s ^ 6 := by
        calc s ^ 2 = s ^ 2 * 1 := (mul_one _).symm
          _ ≤ s ^ 2 * s ^ 4 := mul_le_mul_of_nonneg_left (by linarith only [hs4_ge81]) hs2_pos.le
          _ = s ^ 6 := by ring
      nlinarith only [h1, hs26, sq_nonneg R]
    calc R ^ 2 * (C_loc * (h_n : ℝ) / ((w : ℝ) * (q : ℝ)))
        = C_loc * (R ^ 2 / ((w : ℝ) * (q : ℝ))) * (h_n : ℝ) := by ring
      _ ≤ C_loc * (1 / s ^ 2) * (h_n : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hCloc_pos.le) (Nat.cast_nonneg _)
      _ = (C_loc / s ^ 2) * (h_n : ℝ) := by ring
  have hbox_cnt : ∀ α, ((Finset.univ.filter fun b : Fin K_box => 1 ≤ n_box α b).card : ℝ) ≤ (h_n : ℝ) := by
    intro α
    have h1 : (Finset.univ.filter fun b : Fin K_box => 1 ≤ n_box α b).card ≤ ∑ b, n_box α b := by
      calc (Finset.univ.filter fun b => 1 ≤ n_box α b).card
          = ∑ b with 1 ≤ n_box α b, 1 := by simp
        _ ≤ ∑ b with 1 ≤ n_box α b, n_box α b :=
            Finset.sum_le_sum fun b hb => (Finset.mem_filter.mp hb).2
        _ ≤ ∑ b, n_box α b :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    exact_mod_cast h1.trans (hn_le_h α)
  have hlhs_eq :
      ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
        ((n_box α b : ℝ) * rBox α b - R ^ 2 * (C_loc * J_val * (q : ℝ) ^ (d_nat - 1))) =
      R ^ 2 * (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
        (eBox α b - C_loc * J_val * (q : ℝ) ^ (d_nat - 1))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← mul_assoc (R ^ 2) (p_loc α), mul_comm (R ^ 2) (p_loc α), mul_assoc (p_loc α) (R ^ 2)]
    refine congrArg (p_loc α * ·) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hnb := (Finset.mem_filter.mp hb).2
    have hnb0 : (n_box α b : ℝ) ≠ 0 := by exact_mod_cast (by omega : n_box α b ≠ 0)
    dsimp only [rBox]
    simp only [hnb, ↓reduceIte]
    field_simp [hnb0]
  have hsurf_tot :
      ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
        R ^ 2 * (C_loc * J_val * (q : ℝ) ^ (d_nat - 1)) ≤
      (1 / s ^ 2) * (h_n : ℝ) := by
    calc ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
          R ^ 2 * (C_loc * J_val * (q : ℝ) ^ (d_nat - 1))
        ≤ ∑ α, p_loc α * (((Finset.univ.filter fun b => 1 ≤ n_box α b).card : ℝ) * (1 / s ^ 2)) := by
          refine Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ?_ (hp_nn α)
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left hq_surf (Nat.cast_nonneg _)
      _ ≤ ∑ α, p_loc α * ((h_n : ℝ) * (1 / s ^ 2)) :=
          Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hbox_cnt α) (div_nonneg zero_le_one hs2_pos.le)) (hp_nn α)
      _ = (1 / s ^ 2) * (h_n : ℝ) := by rw [← Finset.sum_mul, hp_sum]; ring
  have hsub_sum :
      (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) * rBox α b) -
      (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, R ^ 2 * (C_loc * J_val * (q : ℝ) ^ (d_nat - 1))) =
      ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
        ((n_box α b : ℝ) * rBox α b - R ^ 2 * (C_loc * J_val * (q : ℝ) ^ (d_nat - 1))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← mul_sub, Finset.sum_sub_distrib]
  have h1 : (0 : ℝ) ≤ (C_loc / s ^ 2) * (h_n : ℝ) :=
    mul_nonneg (div_nonneg hCloc_pos.le hs2_pos.le) (Nat.cast_nonneg _)
  have hmR : R ^ 2 * (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
        (eBox α b - C_loc * J_val * (q : ℝ) ^ (d_nat - 1))) -
      R ^ 2 * (C_loc * (h_n : ℝ) / ((w : ℝ) * (q : ℝ))) ≤ R ^ 2 * Y_val := by
    simpa only [mul_sub] using hmul_R2
  have halg : (κ + 1 / s ^ 2) * (h_n : ℝ) + (C_loc / s ^ 2) * (h_n : ℝ) + (1 / s ^ 2) * (h_n : ℝ) +
      (C_loc / s ^ 2) * (h_n : ℝ) = (κ + (2 + 2 * C_loc) / s ^ 2) * (h_n : ℝ) := by
    field_simp [hs2_pos.ne']; ring
  linarith only [hmR, hRY_le, hR2_wq, hlhs_eq, hsurf_tot, hsub_sum, h1, halg]

/-- Algebraic observable triangle-inequality assembly over good/bad localized boxes (Section 7.4). -/
private lemma localized_triangle_assembly {K_box M_loc : ℕ}
    {κ C_loc B_bound B_mult s ε C_err obs_val target t_div_q w_div_q : ℝ} {h_n : ℕ}
    (hCloc_pos : 0 < C_loc) (hB_pos : 0 < B_bound) (hBm : 0 ≤ B_mult)
    (hs_ge3 : 3 ≤ s) (hs2_pos : 0 < s ^ 2) (hε : 0 < ε) (hh1 : 1 ≤ h_n)
    (htarget_le : |target| ≤ B_bound)
    (hCerr_ge : 2 * B_bound * (4 + 4 * C_loc * (κ + 1)) +
      2 * B_mult * C_loc + B_bound * (2 * C_loc) + 2 * C_loc ≤ C_err)
    (hCerr_div_s : C_err / s ≤ ε / 4)
    (hw_div_q : w_div_q ≤ 2 / s ^ 2) (ht_div_q : t_div_q ≤ 2 / s ^ 2)
    (p_loc : Fin M_loc → ℝ) (n_box : Fin M_loc → Fin K_box → ℕ)
    (rBox bndFrac boxObs : Fin M_loc → Fin K_box → ℝ)
    (hp_nn : ∀ α, 0 ≤ p_loc α) (hp_sum : ∑ α, p_loc α = 1)
    (hn_le_h : ∀ α, ∑ b, n_box α b ≤ h_n)
    (hbnd_nn : ∀ α b, 1 ≤ n_box α b → 0 ≤ bndFrac α b)
    (hbox_bd : ∀ α b, 1 ≤ n_box α b → |boxObs α b| ≤ B_bound)
    (hbox_good : ∀ α b, 1 ≤ n_box α b → rBox α b ≤ κ + 1 / s →
      |boxObs α b - target| ≤ B_mult * bndFrac α b + ε / 4)
    (hdrop : ∑ α, p_loc α * ((h_n : ℝ) - ∑ b, (n_box α b : ℝ)) ≤ C_loc * w_div_q * (h_n : ℝ))
    (hbnd : ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) * bndFrac α b ≤
      C_loc * t_div_q * (h_n : ℝ))
    (hobs_loc : |obs_val - (h_n : ℝ)⁻¹ * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
      (n_box α b : ℝ) * boxObs α b| ≤ C_loc * t_div_q)
    (hbad_holes : ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b ∧ ¬(rBox α b ≤ κ + 1 / s), (n_box α b : ℝ) ≤
      ((4 + 4 * C_loc * (κ + 1)) / s) * (h_n : ℝ)) :
    dist obs_val target < ε := by
  let isGood (α : Fin M_loc) (b : Fin K_box) : Prop := rBox α b ≤ κ + 1 / s
  let _ : DecidableRel isGood := fun α b => by unfold isGood; infer_instance
  rw [Real.dist_eq]
  have hh_pos : (0 : ℝ) < (h_n : ℝ) := by exact_mod_cast hh1
  have hsplit_target :
      (h_n : ℝ)⁻¹ * (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) * boxObs α b) - target =
      (h_n : ℝ)⁻¹ * (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) * (boxObs α b - target)) -
      (h_n : ℝ)⁻¹ * (∑ α, p_loc α * ((h_n : ℝ) - ∑ b, (n_box α b : ℝ))) * target := by
    have hsum_eq : ∀ α, (∑ b with 1 ≤ n_box α b, (n_box α b : ℝ)) = ∑ b, (n_box α b : ℝ) := by
      intro α
      refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hnot => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      have : n_box α b = 0 := by omega
      simp [this]
    have h1 : ∑ α, p_loc α * ((h_n : ℝ) - ∑ b, (n_box α b : ℝ)) =
        (h_n : ℝ) - ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) := by
      simp_rw [← hsum_eq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
    have h2 : ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) * (boxObs α b - target) =
        (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) * boxObs α b) -
        (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ)) * target := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [mul_assoc, ← mul_sub]
      refine congrArg (p_loc α * ·) ?_
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [h1, h2]
    field_simp [hh_pos.ne']
    ring
  have hbox_err :
      |∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) * (boxObs α b - target)| ≤
      2 * B_bound * (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b ∧ ¬isGood α b, (n_box α b : ℝ)) +
      B_mult * (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) * bndFrac α b) +
      (ε / 4) * (h_n : ℝ) := by
    have hpt : ∀ α,
        |∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) * (boxObs α b - target)| ≤
        2 * B_bound * (∑ b with 1 ≤ n_box α b ∧ ¬isGood α b, (n_box α b : ℝ)) +
        B_mult * (∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) * bndFrac α b) +
        (ε / 4) * (∑ b with 1 ≤ n_box α b, (n_box α b : ℝ)) := by
      intro α
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hpt_b : ∀ b ∈ Finset.univ.filter (fun b => 1 ≤ n_box α b),
          |(n_box α b : ℝ) * (boxObs α b - target)| ≤
          2 * B_bound * (if ¬isGood α b then (n_box α b : ℝ) else 0) +
          B_mult * ((n_box α b : ℝ) * bndFrac α b) + (ε / 4) * (n_box α b : ℝ) := by
        intro b hb
        have hnb := (Finset.mem_filter.mp hb).2
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hν_nn := hbnd_nn α b hnb
        by_cases hg : isGood α b
        · simp only [hg, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
          have hm1 := mul_le_mul_of_nonneg_left (hbox_good α b hnb hg) (Nat.cast_nonneg (n_box α b))
          have hm4 : (n_box α b : ℝ) * (B_mult * bndFrac α b + ε / 4) =
              B_mult * ((n_box α b : ℝ) * bndFrac α b) + (ε / 4) * (n_box α b : ℝ) := by ring
          linarith only [hm1, hm4]
        · simp only [hg, not_false_eq_true, ↓reduceIte]
          have habs : |boxObs α b - target| ≤ 2 * B_bound := by
            have h1 := abs_sub_le (boxObs α b) 0 target
            rw [sub_zero, zero_sub, abs_neg] at h1
            linarith only [h1, hbox_bd α b hnb, htarget_le]
          have hbm_nn : 0 ≤ B_mult * ((n_box α b : ℝ) * bndFrac α b) :=
            mul_nonneg hBm (mul_nonneg (Nat.cast_nonneg _) hν_nn)
          have hm1 := mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg (n_box α b))
          have hm2 : 0 ≤ (ε / 4) * (n_box α b : ℝ) :=
            mul_nonneg (div_nonneg hε.le (by norm_num)) (Nat.cast_nonneg _)
          have hm3 : (n_box α b : ℝ) * (2 * B_bound) = 2 * B_bound * (n_box α b : ℝ) := by ring
          linarith only [hm1, hm2, hm3, hbm_nn]
      refine (Finset.sum_le_sum hpt_b).trans ?_
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hbad_if : (∑ b with 1 ≤ n_box α b, if ¬isGood α b then (n_box α b : ℝ) else 0) =
          ∑ b with 1 ≤ n_box α b ∧ ¬isGood α b, (n_box α b : ℝ) := by
        rw [← Finset.sum_filter, Finset.filter_filter]
      rw [hbad_if]
    calc |∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) * (boxObs α b - target)|
        ≤ ∑ α, p_loc α * |∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) * (boxObs α b - target)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
          rw [abs_mul, abs_of_nonneg (hp_nn α)]
      _ ≤ ∑ α, p_loc α *
            (2 * B_bound * (∑ b with 1 ≤ n_box α b ∧ ¬isGood α b, (n_box α b : ℝ)) +
             B_mult * (∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) * bndFrac α b) +
             (ε / 4) * (h_n : ℝ)) := by
          refine Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ?_ (hp_nn α)
          have hle_h : (∑ b with 1 ≤ n_box α b, (n_box α b : ℝ)) ≤ (h_n : ℝ) := by
            have h1 : ∑ b with 1 ≤ n_box α b, n_box α b ≤ h_n :=
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ => Nat.zero_le _)).trans (hn_le_h α)
            exact_mod_cast h1
          have hm := mul_le_mul_of_nonneg_left hle_h (div_nonneg hε.le (by norm_num : (0 : ℝ) ≤ 4))
          linarith only [hpt α, hm]
      _ = 2 * B_bound * (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b ∧ ¬isGood α b, (n_box α b : ℝ)) +
          B_mult * (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) * bndFrac α b) +
          (ε / 4) * (h_n : ℝ) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          have h1 : (∑ α, p_loc α * (2 * B_bound * ∑ b with 1 ≤ n_box α b ∧ ¬isGood α b, (n_box α b : ℝ))) =
              2 * B_bound * (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b ∧ ¬isGood α b, (n_box α b : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => by ring
          have h2 : (∑ α, p_loc α * (B_mult * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) * bndFrac α b)) =
              B_mult * (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) * bndFrac α b) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => by ring
          have h3 : (∑ α, p_loc α * ((ε / 4) * (h_n : ℝ))) = (ε / 4) * (h_n : ℝ) := by
            rw [← Finset.sum_mul, hp_sum, one_mul]
          rw [h1, h2, h3]
  have hdrop_term :
      |(h_n : ℝ)⁻¹ * (∑ α, p_loc α * ((h_n : ℝ) - ∑ b, (n_box α b : ℝ))) * target| ≤
      B_bound * (2 * C_loc / s ^ 2) := by
    have hnn : 0 ≤ ∑ α, p_loc α * ((h_n : ℝ) - ∑ b, (n_box α b : ℝ)) :=
      Finset.sum_nonneg fun α _ => mul_nonneg (hp_nn α)
        (sub_nonneg.mpr (by exact_mod_cast hn_le_h α))
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hh_pos), abs_of_nonneg hnn]
    have h1 : (h_n : ℝ)⁻¹ * (∑ α, p_loc α * ((h_n : ℝ) - ∑ b, (n_box α b : ℝ))) ≤
        2 * C_loc / s ^ 2 := by
      rw [inv_mul_le_iff₀ hh_pos]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_div_q hCloc_pos.le) hh_pos.le
      linarith only [hdrop, this, show C_loc * (2 / s ^ 2) * (h_n : ℝ) = (2 * C_loc / s ^ 2) * (h_n : ℝ) by ring]
    calc (h_n : ℝ)⁻¹ * (∑ α, p_loc α * ((h_n : ℝ) - ∑ b, (n_box α b : ℝ))) * |target|
        ≤ (2 * C_loc / s ^ 2) * B_bound :=
          mul_le_mul h1 htarget_le (abs_nonneg _)
            (div_nonneg (mul_nonneg zero_le_two hCloc_pos.le) hs2_pos.le)
      _ = B_bound * (2 * C_loc / s ^ 2) := mul_comm _ _
  have hs_pos : 0 < s := by linarith only [hs_ge3]
  have hs2_le_s : 1 / s ^ 2 ≤ 1 / s := by
    rw [div_le_div_iff₀ hs2_pos hs_pos]
    nlinarith only [hs_ge3]
  have htri1 := abs_sub_le obs_val
    ((h_n : ℝ)⁻¹ * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) * boxObs α b) target
  rw [hsplit_target] at htri1
  have htri2 := abs_sub_le
    ((h_n : ℝ)⁻¹ * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) * (boxObs α b - target))
    0
    ((h_n : ℝ)⁻¹ * (∑ α, p_loc α * ((h_n : ℝ) - ∑ b, (n_box α b : ℝ))) * target)
  rw [sub_zero, zero_sub, abs_neg] at htri2
  have hdiv_h :
      |(h_n : ℝ)⁻¹ * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) * (boxObs α b - target)| ≤
      2 * B_bound * ((4 + 4 * C_loc * (κ + 1)) / s) + B_mult * (2 * C_loc / s ^ 2) + ε / 4 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hh_pos), inv_mul_le_iff₀ hh_pos]
    have hbnd' : ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) * bndFrac α b ≤
        (2 * C_loc / s ^ 2) * (h_n : ℝ) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_div_q hCloc_pos.le) hh_pos.le
      linarith only [hbnd, this, show C_loc * (2 / s ^ 2) * (h_n : ℝ) = (2 * C_loc / s ^ 2) * (h_n : ℝ) by ring]
    have h1 := mul_le_mul_of_nonneg_left hbad_holes (mul_nonneg zero_le_two hB_pos.le)
    have h2 := mul_le_mul_of_nonneg_left hbnd' hBm
    have hrew : (2 * B_bound * ((4 + 4 * C_loc * (κ + 1)) / s) +
        B_mult * (2 * C_loc / s ^ 2) + ε / 4) * (h_n : ℝ) =
        2 * B_bound * (((4 + 4 * C_loc * (κ + 1)) / s) * (h_n : ℝ)) +
        B_mult * ((2 * C_loc / s ^ 2) * (h_n : ℝ)) + (ε / 4) * (h_n : ℝ) := by ring
    change |∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) * (boxObs α b - target)| ≤ _
    linarith only [hbox_err, h1, h2, hrew]
  have hloc_err : C_loc * t_div_q ≤ 2 * C_loc / s ^ 2 := by
    have := mul_le_mul_of_nonneg_left ht_div_q hCloc_pos.le
    linarith only [this, show C_loc * (2 / s ^ 2) = 2 * C_loc / s ^ 2 by ring]
  have ha : 2 * C_loc / s ^ 2 ≤ 2 * C_loc / s := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hs2_le_s (mul_nonneg zero_le_two hCloc_pos.le)
  have hb : B_mult * (2 * C_loc / s ^ 2) ≤ B_mult * (2 * C_loc / s) := mul_le_mul_of_nonneg_left ha hBm
  have hc : B_bound * (2 * C_loc / s ^ 2) ≤ B_bound * (2 * C_loc / s) := mul_le_mul_of_nonneg_left ha hB_pos.le
  have hd_eq :
      2 * C_loc / s + (2 * B_bound * ((4 + 4 * C_loc * (κ + 1)) / s) + B_mult * (2 * C_loc / s)) +
        B_bound * (2 * C_loc / s) =
      (2 * B_bound * (4 + 4 * C_loc * (κ + 1)) + 2 * B_mult * C_loc + B_bound * (2 * C_loc) + 2 * C_loc) / s := by
    ring
  have hce : (2 * B_bound * (4 + 4 * C_loc * (κ + 1)) + 2 * B_mult * C_loc + B_bound * (2 * C_loc) + 2 * C_loc) / s ≤
      C_err / s := div_le_div_of_nonneg_right hCerr_ge hs_pos.le
  linarith only [hobs_loc, hloc_err, htri1, htri2, hdiv_h, hdrop_term, ha, hb, hc, hd_eq, hce, hCerr_div_s, hε]

private lemma localized_observable_tendsto (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (box_loc : BoxLocInputs d)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (hL : ∀ n, IsEvenTorusSize (L n))
    (U : ℕ → ℝ) (hU : ∀ n, 0 < U n)
    (h : ℕ → ℕ)
    (hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n) ∧
      (h n : ℝ) < rhoStarConst d * polaronR d (U n) ^ (-d.toReal) * (torusSites d (L n) : ℝ))
    (ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
    (hground : ∀ n, IsTJGround d (L n) (U n) (h n) (ρ n))
    (hR : Tendsto (fun n => polaronR d (U n)) atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / polaronR d (U n)) atTop atTop)
    (hh_top : Tendsto h atTop atTop)
    {C_loc : ℝ} (hCloc_pos : 0 < C_loc)
    (B_bound B_mult : ℝ)
    (obs_seq : ℕ → ℝ)
    (obs_box : ∀ (Q : Box d.toNat) (U : ℝ) (_hU : 0 < U) (_n : ℕ)
      (_σ : Module.End ℂ (Fock (↥Q.sites × Fin 2))), ℝ)
    (target : ℝ)
    (hB1 : 1 ≤ B_bound) (hBm : 0 ≤ B_mult) (htarget_le : |target| ≤ B_bound)
    (hobs_le : ∀ (Q : Box d.toNat) (U' : ℝ) (hU' : 0 < U') (n' : ℕ)
      (σ : Module.End ℂ (Fock (↥Q.sites × Fin 2))),
      1 ≤ n' → n' ≤ Q.sites.card →
      σ.IsPositive → LinearMap.trace ℂ _ σ = 1 →
      LinearMap.range σ ≤ projectedSpace ↥Q.sites ⊓
        electronSector (↥Q.sites × Fin 2) (Q.sites.card - n') →
      |obs_box Q U' hU' n' σ| ≤ B_bound)
    (hloc_n : ∀ (n : ℕ) (w q : ℕ), 1 ≤ w → w + ⌈ℓ * polaronR d (U n)⌉₊ ≤ q → 2 * q < L n →
      ∃ (K_box M_loc : ℕ)
        (Q : Fin K_box → Box d.toNat)
        (p_loc : Fin M_loc → ℝ)
        (n_box : Fin M_loc → Fin K_box → ℕ)
        (σ_box : Fin M_loc → ∀ b, Module.End ℂ (Fock (↥(Q b).sites × Fin 2))),
        (∀ b j, q ≤ (Q b).side j ∧ (Q b).side j ≤ 2 * q) ∧
        (∀ α, 0 ≤ p_loc α) ∧ (∑ α, p_loc α = 1) ∧
        (∀ α, ∑ b, n_box α b ≤ h n) ∧
        (∀ α b, n_box α b ≤ (Q b).sites.card) ∧
        (∀ α b, 1 ≤ n_box α b →
          (σ_box α b).IsPositive ∧ LinearMap.trace ℂ _ (σ_box α b) = 1 ∧
            LinearMap.range (σ_box α b) ≤ projectedSpace ↥(Q b).sites ⊓
              electronSector (↥(Q b).sites × Fin 2) ((Q b).sites.card - n_box α b)) ∧
        (∑ α, p_loc α * ((h n : ℝ) - ∑ b, (n_box α b : ℝ)) ≤
          C_loc * ((w : ℝ) / (q : ℝ)) * (h n : ℝ)) ∧
        (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
            (n_box α b : ℝ) * boxBoundaryHoleFrac (Q b) (polaronR d (U n)) ℓ (n_box α b) (σ_box α b) ≤
          C_loc * (((w + ⌈ℓ * polaronR d (U n)⌉₊ : ℕ) : ℝ) / (q : ℝ)) * (h n : ℝ)) ∧
        ((∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
            (stateExpect (boxHamiltonian (Q b) (exchangeJ (U n)) (n_box α b)) (σ_box α b) +
              exchangeDensity d.toNat * exchangeJ (U n) * ((Q b).sites.card : ℝ) -
              C_loc * exchangeJ (U n) * (q : ℝ) ^ (d.toNat - 1))) -
          C_loc * (h n : ℝ) / ((w : ℝ) * (q : ℝ)) ≤
          stateDopingY d (L n) (U n) (h n) (ρ n)) ∧
        |obs_seq n -
            (h n : ℝ)⁻¹ * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
              (n_box α b : ℝ) * obs_box (Q b) (U n) (hU n) (n_box α b) (σ_box α b)| ≤
          C_loc * (((w + ⌈ℓ * polaronR d (U n)⌉₊ : ℕ) : ℝ) / (q : ℝ)))
    (hgood_k : ∀ δ : ℝ, 0 < δ →
      ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
        ∃ R_M : ℝ, 0 < R_M ∧
          ∀ (U' : ℝ) (hU' : 0 < U'), R_M ≤ polaronR d U' →
            ∀ (Q : Box d.toNat),
              (∀ j, ⌈(((k + 3 : ℕ) : ℝ) ^ 4) * polaronR d U'⌉₊ ≤ Q.side j ∧
                Q.side j ≤ 2 * ⌈(((k + 3 : ℕ) : ℝ) ^ 4) * polaronR d U'⌉₊) →
            ∀ (n' : ℕ), 1 ≤ n' → n' ≤ Q.sites.card →
            ∀ (σ : Module.End ℂ (Fock (↥Q.sites × Fin 2))),
              σ.IsPositive → LinearMap.trace ℂ _ σ = 1 →
              LinearMap.range σ ≤ projectedSpace ↥Q.sites ⊓
                electronSector (↥Q.sites × Fin 2) (Q.sites.card - n') →
              polaronR d U' ^ 2 / (n' : ℝ) *
                  (stateExpect (boxHamiltonian Q (exchangeJ U') n') σ +
                    exchangeDensity d.toNat * exchangeJ U' * (Q.sites.card : ℝ)) ≤
                kappaConst d + 1 / ((k + 3 : ℕ) : ℝ) →
              |obs_box Q U' hU' n' σ - target| ≤
                B_mult * boxBoundaryHoleFrac Q (polaronR d U') ℓ n' σ + δ) :
    Tendsto obs_seq atTop (𝓝 target) := by
  obtain ⟨c₂, hc₂_pos, hprop42⟩ := box_loc.prop_4_2
  obtain ⟨C₀, hC₀_pos, hupper⟩ := box_loc.upper_bound
  obtain ⟨U_up, C_up, hUup_pos, hCup_pos, hY_up⟩ := hupper 1 one_pos
  have hd_pos : 0 < d.toReal := dim_toReal_pos d
  have hd1 : 1 ≤ d.toNat := by cases d <;> decide
  have hκ_pos : 0 < kappaConst d := kappaConst_pos d
  have hB_pos : 0 < B_bound := lt_of_lt_of_le one_pos hB1
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := hgood_k (ε / 4) (by positivity)
  obtain ⟨C_err, hCerr_pos, hCerr_ge⟩ :
      ∃ C_err : ℝ, 0 < C_err ∧
        2 * B_bound * (4 + 4 * C_loc * (kappaConst d + 1)) +
          2 * B_mult * C_loc + B_bound * (2 * C_loc) + 2 * C_loc ≤ C_err := by
    refine ⟨2 * B_bound * (4 + 4 * C_loc * (kappaConst d + 1)) +
      2 * (B_mult + 1) * C_loc + B_bound * (2 * C_loc) + 2 * C_loc + ℓ + 4, by positivity, by linarith⟩
  obtain ⟨k, hk_K₀, hk_err⟩ : ∃ k : ℕ, K₀ ≤ k ∧ ⌈4 * C_err / ε⌉₊ + ⌈ℓ⌉₊ + 4 ≤ k :=
    ⟨max K₀ (⌈4 * C_err / ε⌉₊ + ⌈ℓ⌉₊ + 4), le_max_left _ _, le_max_right _ _⟩
  let s : ℝ := ((k + 3 : ℕ) : ℝ)
  have hs_ge3 : 3 ≤ s := by dsimp [s]; exact_mod_cast (by omega : 3 ≤ k + 3)
  have hs2_ge9 : 9 ≤ s ^ 2 := by nlinarith [hs_ge3]
  have hs4_ge81 : 81 ≤ s ^ 4 := by nlinarith [hs2_ge9]
  have hs_ge_ℓ : ℓ + 3 ≤ s := by
    have h1 : (⌈ℓ⌉₊ : ℝ) + 3 ≤ s := by
      dsimp [s]; exact_mod_cast (by omega : ⌈ℓ⌉₊ + 3 ≤ k + 3)
    linarith [Nat.le_ceil ℓ]
  have hs_large : 4 * C_err / ε ≤ s := by
    have h1 : (⌈4 * C_err / ε⌉₊ : ℝ) ≤ s := by
      dsimp [s]; exact_mod_cast (by omega : ⌈4 * C_err / ε⌉₊ ≤ k + 3)
    exact (Nat.le_ceil _).trans h1
  have hCerr_div_s : C_err / s ≤ ε / 4 := by
    rw [div_le_iff₀ (by linarith)]; rw [div_le_iff₀ hε] at hs_large; linarith
  obtain ⟨R_M, hRM_pos, hgood⟩ := hK₀ k hk_K₀
  have hs_inv_lt1 : 0 < 1 / s ^ 2 ∧ 1 / s ^ 2 < 1 := by
    refine ⟨by positivity, ?_⟩; rw [div_lt_one (by positivity)]; nlinarith
  obtain ⟨R₀_box, hR₀box_pos, hbox42⟩ :=
    hprop42 (s ^ 4) (1 / s ^ 2) (by linarith [hs4_ge81]) hs_inv_lt1.1 hs_inv_lt1.2
  have hU_ev : ∀ᶠ n in atTop, U_up ≤ U n := by
    filter_upwards [hR.eventually_gt_atTop (polaronR d U_up + 1)] with n hn
    by_contra hlt
    have hlt' : U n < U_up := lt_of_not_ge hlt
    have hJ_le : exchangeJ U_up ≤ exchangeJ (U n) :=
      div_le_div_of_nonneg_left (by norm_num) (hU n) hlt'.le
    have hJn_nn : 0 ≤ exchangeJ (U n) := div_nonneg (by norm_num) (hU n).le
    have hJup_pos : 0 < exchangeJ U_up := div_pos (by norm_num) hUup_pos
    have hR_le : polaronR d (U n) ≤ polaronR d U_up := by
      unfold polaronR
      rw [show (-1 : ℝ) / (d.toReal + 2) = -(1 / (d.toReal + 2)) by ring,
        Real.rpow_neg hJn_nn, Real.rpow_neg hJup_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hJup_pos _)
        (Real.rpow_le_rpow hJup_pos.le hJ_le (by positivity))
    linarith
  have hh_ev : ∀ᶠ n in atTop, C₀ * (h n : ℝ) ^ (-(1 / d.toReal)) ≤ 1 / s ^ 2 := by
    have hpow_zero : Tendsto (fun n => C₀ * ((h n : ℝ)) ^ (-(1 / d.toReal))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => (h n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hh_top
      have h2 : Tendsto (fun x : ℝ => x ^ (-(1 / d.toReal))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (div_pos one_pos hd_pos)
      simpa using tendsto_const_nhds.mul (h2.comp h1)
    exact (hpow_zero.eventually (gt_mem_nhds hs_inv_lt1.1)).mono fun _ hlt => hlt.le
  let R_thresh : ℝ :=
    max 4 (max R_M (max R₀_box (C_loc * (2 * s ^ 4) ^ (d.toNat - 1) * s ^ 2 + 1)))
  let LR_thresh : ℝ := max C_up (5 * s ^ 4 + 4)
  have h_ev := ((hR.eventually_ge_atTop R_thresh).and
    ((hLR.eventually_ge_atTop LR_thresh).and (hU_ev.and hh_ev)))
  rw [Filter.eventually_atTop] at h_ev
  obtain ⟨N₀, hN₀⟩ := h_ev
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨hRn_ge, hLRn_ge, hUn_ge, hhn_pow⟩ := hN₀ n hn
  let R := polaronR d (U n)
  have hR_ge4 : 4 ≤ R := (le_max_left _ _).trans hRn_ge
  have hR_pos : 0 < R := by linarith
  have hR_RM : R_M ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hRn_ge
  have hR_box : R₀_box ≤ R :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hRn_ge
  have hR_surf : C_loc * (2 * s ^ 4) ^ (d.toNat - 1) * s ^ 2 ≤ R := by
    have := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hRn_ge
    linarith
  let q : ℕ := ⌈s ^ 4 * R⌉₊
  let w : ℕ := ⌈s ^ 2 * R⌉₊
  let t : ℕ := w + ⌈ℓ * R⌉₊
  have hs2_pos : 0 < s ^ 2 := by linarith only [hs2_ge9]
  have hs4R_ge1 : (1 : ℝ) ≤ s ^ 4 * R := by nlinarith only [hs4_ge81, hR_ge4]
  have hw1 : 1 ≤ w :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hs2_pos hR_pos)).ne'
  have hq_ge : s ^ 4 * R ≤ (q : ℝ) := Nat.le_ceil _
  have hw_ge : s ^ 2 * R ≤ (w : ℝ) := Nat.le_ceil _
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := by linarith only [hq_ge, hs4R_ge1]
  have hw_lt1 : (w : ℝ) < s ^ 2 * R + 1 := Nat.ceil_lt_add_one (mul_nonneg hs2_pos.le hR_pos.le)
  have hℓ_lt1 : (⌈ℓ * R⌉₊ : ℝ) < ℓ * R + 1 := Nat.ceil_lt_add_one (mul_nonneg hℓ.le hR_pos.le)
  have ht_le_q : w + ⌈ℓ * R⌉₊ ≤ q := by
    have h1 : s ^ 2 + ℓ + 1 ≤ s ^ 4 := by nlinarith only [hs_ge3, hs2_ge9, hs_ge_ℓ]
    have h2 : (s ^ 2 + ℓ) * R + 2 ≤ (s ^ 2 + ℓ + 1) * R := by linarith
    have h3 := mul_le_mul_of_nonneg_right h1 hR_pos.le
    have hsum_q : ((w + ⌈ℓ * R⌉₊ : ℕ) : ℝ) ≤ (q : ℝ) := by
      push_cast; linarith only [hw_lt1, hℓ_lt1, h2, h3, hq_ge]
    exact_mod_cast hsum_q
  have hq_upper : (q : ℝ) ≤ 2 * s ^ 4 * R := by
    have h1 : (q : ℝ) < s ^ 4 * R + 1 := Nat.ceil_lt_add_one (by linarith only [hs4R_ge1])
    linarith only [h1, hs4R_ge1]
  have h2q_lt_L : 2 * q < L n := by
    have hLR1 : 5 * s ^ 4 + 4 ≤ (L n : ℝ) / R := (le_max_right _ _).trans hLRn_ge
    rw [le_div_iff₀ hR_pos] at hLR1
    have h2q_r : ((2 * q : ℕ) : ℝ) < (L n : ℝ) := by
      push_cast; nlinarith only [hLR1, hq_upper, hs4_ge81, hR_ge4]
    exact_mod_cast h2q_r
  have hw_div_q : (w : ℝ) / (q : ℝ) ≤ 2 / s ^ 2 := by
    have hw_lt : (w : ℝ) ≤ 2 * s ^ 2 * R := by nlinarith only [hw_lt1, hs2_ge9, hR_ge4]
    rw [div_le_div_iff₀ hq_pos_r hs2_pos]
    have hprod1 : (w : ℝ) * s ^ 2 ≤ (2 * s ^ 2 * R) * s ^ 2 :=
      mul_le_mul_of_nonneg_right hw_lt hs2_pos.le
    have hprod2 : 2 * (s ^ 4 * R) ≤ 2 * (q : ℝ) := by linarith only [hq_ge]
    have heq : (2 * s ^ 2 * R) * s ^ 2 = 2 * (s ^ 4 * R) := by ring
    linarith only [hprod1, hprod2, heq]
  have ht_div_q : ((w + ⌈ℓ * R⌉₊ : ℕ) : ℝ) / (q : ℝ) ≤ 2 / s ^ 2 := by
    have ht_le : ((w + ⌈ℓ * R⌉₊ : ℕ) : ℝ) ≤ 2 * s ^ 2 * R := by
      push_cast
      have h3 : ℓ + 1 ≤ s ^ 2 := by nlinarith only [hs_ge3, hs2_ge9, hs_ge_ℓ]
      nlinarith only [hw_lt1, hℓ_lt1, h3, hR_ge4]
    rw [div_le_div_iff₀ hq_pos_r hs2_pos]
    have hprod1 : ((w + ⌈ℓ * R⌉₊ : ℕ) : ℝ) * s ^ 2 ≤ (2 * s ^ 2 * R) * s ^ 2 :=
      mul_le_mul_of_nonneg_right ht_le hs2_pos.le
    have hprod2 : 2 * (s ^ 4 * R) ≤ 2 * (q : ℝ) := by linarith only [hq_ge]
    have heq : (2 * s ^ 2 * R) * s ^ 2 = 2 * (s ^ 4 * R) := by ring
    linarith only [hprod1, hprod2, heq]
  obtain ⟨K_box, M_loc, Q, p_loc, n_box, σ_box, hQ_side, hp_nn, hp_sum, hn_le_h, hn_le_Q,
    hσ_ok, hdrop, hbnd, hen_loc, hobs_loc⟩ := hloc_n n w q hw1 ht_le_q h2q_lt_L
  have hLR_up : C_up * R ≤ (L n : ℝ) := by
    have h1 : C_up ≤ (L n : ℝ) / R := (le_max_left _ _).trans hLRn_ge
    rwa [le_div_iff₀ hR_pos] at h1
  have hRY_le : R ^ 2 * stateDopingY d (L n) (U n) (h n) (ρ n) ≤
      (kappaConst d + 1 / s ^ 2) * (h n : ℝ) := by
    rw [stateDopingY_eq_torusY_of_isTJGround d (L n) (U n) (h n) (hground n)]
    have hup := (hY_up (L n) (U n) (hL n) hUn_ge hLR_up (h n) (hh n).1 (hh n).2.2).2
    have hpow_eq : (h n : ℝ) ^ (1 - 1 / d.toReal) = (h n : ℝ) ^ (-(1 / d.toReal)) * (h n : ℝ) := by
      have hh_pos : (0 : ℝ) < (h n : ℝ) := by exact_mod_cast (hh n).1
      rw [← Real.rpow_add_one hh_pos.ne']
      congr 1; ring
    rw [hpow_eq, ← mul_assoc] at hup
    have hmul := mul_le_mul_of_nonneg_right hhn_pow (Nat.cast_nonneg (h n))
    linarith only [hup, hmul]
  let eBox (α : Fin M_loc) (b : Fin K_box) : ℝ :=
    stateExpect (boxHamiltonian (Q b) (exchangeJ (U n)) (n_box α b)) (σ_box α b) +
      exchangeDensity d.toNat * exchangeJ (U n) * ((Q b).sites.card : ℝ)
  let rBox (α : Fin M_loc) (b : Fin K_box) : ℝ :=
    if 1 ≤ n_box α b then R ^ 2 / (n_box α b : ℝ) * eBox α b else 0
  have hrBox_lower : ∀ α b, 1 ≤ n_box α b → kappaConst d - 1 / s ^ 2 ≤ rBox α b := by
    intro α b hnb
    dsimp only [rBox]; simp only [hnb, ↓reduceIte]
    have hvar := groundEnergy_le_stateExpect
      (boxHamiltonian (Q b) (exchangeJ (U n)) (n_box α b)) _ (σ_box α b)
      (hσ_ok α b hnb).1 (hσ_ok α b hnb).2.1 (hσ_ok α b hnb).2.2
    have h42 := hbox42 (U n) (hU n) hR_box (Q b) (hQ_side b) (n_box α b) hnb (hn_le_Q α b)
    have hnb_pos : (0 : ℝ) < (n_box α b : ℝ) := by exact_mod_cast hnb
    have hsurf_nn : 0 ≤ c₂ * (n_box α b : ℝ) ^ (1 - 1 / d.toReal) :=
      mul_nonneg hc₂_pos.le (Real.rpow_nonneg hnb_pos.le _)
    have hle1 : (kappaConst d - 1 / s ^ 2) * (n_box α b : ℝ) ≤ R ^ 2 * eBox α b := by
      dsimp only [eBox]; unfold boxEnergy at h42
      have hm := mul_le_mul_of_nonneg_left hvar (sq_nonneg R)
      linarith only [h42, hsurf_nn, hm]
    calc kappaConst d - 1 / s ^ 2
        = ((kappaConst d - 1 / s ^ 2) * (n_box α b : ℝ)) / (n_box α b : ℝ) := by
          rw [mul_div_cancel_right₀ _ hnb_pos.ne']
      _ ≤ (R ^ 2 * eBox α b) / (n_box α b : ℝ) := div_le_div_of_nonneg_right hle1 hnb_pos.le
      _ = R ^ 2 / (n_box α b : ℝ) * eBox α b := by ring
  have hsum_nr_le := localized_sum_nr_bound hd1 hCloc_pos hs4_ge81 hs2_pos hR_pos hq_pos_r
    hq_ge hw_ge hw1 hq_upper hR_surf (polaronR_sq_mul_exchangeJ d (hU n))
    p_loc n_box eBox hp_nn hp_sum hn_le_h hen_loc hRY_le
  have hsum_n_ge : (1 - 2 * C_loc / s ^ 2) * (h n : ℝ) ≤
      ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) := by
    have hsum_eq : ∀ α, (∑ b with 1 ≤ n_box α b, (n_box α b : ℝ)) = ∑ b, (n_box α b : ℝ) := by
      intro α
      refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hnot => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      have h0 : n_box α b = 0 := by omega
      simp [h0]
    simp_rw [hsum_eq]
    have h1 : (h n : ℝ) - ∑ α, p_loc α * ∑ b, (n_box α b : ℝ) =
        ∑ α, p_loc α * ((h n : ℝ) - ∑ b, (n_box α b : ℝ)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
    have h2 : C_loc * ((w : ℝ) / (q : ℝ)) * (h n : ℝ) ≤ (2 * C_loc / s ^ 2) * (h n : ℝ) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_div_q hCloc_pos.le)
        (Nat.cast_nonneg (h n))
      linarith only [this, show C_loc * (2 / s ^ 2) * (h n : ℝ) = (2 * C_loc / s ^ 2) * (h n : ℝ) by ring]
    have h3 : (1 - 2 * C_loc / s ^ 2) * (h n : ℝ) = (h n : ℝ) - (2 * C_loc / s ^ 2) * (h n : ℝ) := by ring
    linarith only [hdrop, h1, h2, h3]
  have hbad_holes := bad_boxes_hole_bound hκ_pos hCloc_pos hs_ge3 p_loc n_box rBox
    hp_nn hp_sum hn_le_h hrBox_lower hsum_nr_le hsum_n_ge
  exact localized_triangle_assembly hCloc_pos hB_pos hBm hs_ge3 hs2_pos hε (hh n).1 htarget_le
    hCerr_ge hCerr_div_s hw_div_q ht_div_q p_loc n_box rBox
    (fun α b => boxBoundaryHoleFrac (Q b) R ℓ (n_box α b) (σ_box α b))
    (fun α b => obs_box (Q b) (U n) (hU n) (n_box α b) (σ_box α b))
    hp_nn hp_sum hn_le_h
    (fun α b hnb => boxBoundaryHoleFrac_nonneg (Q b) R ℓ (n_box α b) (hσ_ok α b hnb).1)
    (fun α b hnb => hobs_le (Q b) (U n) (hU n) (n_box α b) (σ_box α b) hnb (hn_le_Q α b)
      (hσ_ok α b hnb).1 (hσ_ok α b hnb).2.1 (hσ_ok α b hnb).2.2)
    (fun α b hnb hg => hgood (U n) (hU n) hR_RM (Q b) (hQ_side b) (n_box α b) hnb
      (hn_le_Q α b) (σ_box α b) (hσ_ok α b hnb).1 (hσ_ok α b hnb).2.1 (hσ_ok α b hnb).2.2
      (by simpa only [rBox, eBox, hnb, ↓reduceIte] using hg))
    hdrop hbnd hobs_loc hbad_holes

/-- **Theorem 1.5 (The neighborhood of a typical hole in `H_{tJ}`, parts (i) and (ii)).**
Proves the exact conclusion of `RegistryChallenge.theorem_1_5` from `Lem71Inputs`, `PalmInputs`,
and `BoxLocInputs`. -/
theorem theorem_1_5_of_inputs (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (lem_7_1 : Lem71Inputs d) (palm_dpp : PalmInputs d ℓ) (box_loc : BoxLocInputs d)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (hL : ∀ n, IsEvenTorusSize (L n))
    (U : ℕ → ℝ) (hU : ∀ n, 0 < U n)
    (h : ℕ → ℕ)
    (hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n) ∧
      (h n : ℝ) < rhoStarConst d * polaronR d (U n) ^ (-d.toReal) * (torusSites d (L n) : ℝ))
    (ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
    (hground : ∀ n, IsTJGround d (L n) (U n) (h n) (ρ n))
    (hR : Tendsto (fun n => polaronR d (U n)) atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / polaronR d (U n)) atTop atTop)
    (hh_top : Tendsto h atTop atTop) :
    ∃! μ_palm : ProbabilityMeasure (PointConfig d.toNat ℓ),
      IsPalmDeterminantalProcess d ℓ μ_palm ∧
      Tendsto (fun n =>
          typicalHoleProcessLaw d (L n) (polaronR d (U n)) ℓ (polaronR_pos d (hU n))
            (h n) (hh n).1 (hh n).2.1 (ρ n) (hground n).1 (hground n).2.1 (hground n).2.2.1)
        atTop (𝓝 μ_palm) ∧
      Tendsto (fun n =>
          typicalHoleSpinNorm d (L n) (polaronR d (U n)) ℓ (h n) (ρ n))
        atTop (𝓝 1) := by
  obtain ⟨hgood_hole, hgood_spin⟩ := good_box_observable_approx d ℓ hℓ lem_7_1 palm_dpp box_loc
  obtain ⟨C_loc, hCloc_pos, hprop51⟩ := box_loc.prop_5_1
  refine ⟨palm_dpp.μ_palm, ⟨palm_dpp.is_palm, ?_, ?_⟩, fun ν hν => palm_dpp.unique ν hν.1⟩
  · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro Φ
    let M_Φ : ℝ := ‖Φ‖ + 1
    have hMΦ_pos : 0 < M_Φ := by dsimp [M_Φ]; positivity
    let Ψ : PointConfig d.toNat ℓ → ℝ := fun ζ => Φ ζ / M_Φ
    have hΨc : Continuous Ψ := Φ.continuous.div_const M_Φ
    have hΨ1 : ∀ ζ, |Ψ ζ| ≤ 1 := fun ζ => by
      dsimp [Ψ, M_Φ]
      rw [abs_div, abs_of_pos hMΦ_pos, div_le_one hMΦ_pos]
      have hbd := Φ.norm_coe_le_norm ζ
      rw [Real.norm_eq_abs] at hbd
      linarith
    have htarget_le : |∫ ζ, Ψ ζ ∂(palm_dpp.μ_palm : Measure (PointConfig d.toNat ℓ))| ≤ 1 := by
      have hle := MeasureTheory.norm_integral_le_of_norm_le_const (f := Ψ)
        (μ := (palm_dpp.μ_palm : Measure (PointConfig d.toNat ℓ))) (C := 1)
        (Filter.Eventually.of_forall fun ζ => by rw [Real.norm_eq_abs]; exact hΨ1 ζ)
      simpa [Real.norm_eq_abs, MeasureTheory.Measure.real] using hle
    have hΨ_tend : Tendsto (fun n =>
        ∫ ζ, Ψ ζ ∂(typicalHoleProcessLaw d (L n) (polaronR d (U n)) ℓ (polaronR_pos d (hU n))
          (h n) (hh n).1 (hh n).2.1 (ρ n) (hground n).1 (hground n).2.1 (hground n).2.2.1 :
          Measure (PointConfig d.toNat ℓ)))
        atTop (𝓝 (∫ ζ, Ψ ζ ∂(palm_dpp.μ_palm : Measure (PointConfig d.toNat ℓ)))) :=
      localized_observable_tendsto d ℓ hℓ box_loc L hL U hU h hh ρ hground hR hLR hh_top
        hCloc_pos 1 1 _
        (fun Q U' hU' n' σ => boxTypicalHoleAvg Q (polaronR d U') ℓ (polaronR_pos d hU') n' Ψ σ)
        _ le_rfl zero_le_one htarget_le
        (fun Q U' hU' n' σ hn' hnQ' hσp hσt hσs =>
          boxTypicalHoleAvg_abs_le Q (polaronR d U') ℓ (polaronR_pos d hU') hn' hnQ' hΨ1 hσp hσt hσs)
        (fun n w q hw1 htq h2q => by
          obtain ⟨K_box, M_loc, Q, p_loc, n_box, σ_box, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _⟩ :=
            hprop51 ℓ hℓ (L n) (hL n) (U n) (hU n) (h n) (hh n).1 (hh n).2.1 w q hw1 htq h2q
              (ρ n) (hground n).1 (hground n).2.1 (hground n).2.2.1
          exact ⟨K_box, M_loc, Q, p_loc, n_box, σ_box, h1, h2, h3, h4, h5, h6, h7, h8, h9,
            h10 Ψ hΨc hΨ1⟩)
        (hgood_hole Ψ hΨc hΨ1)
    have hmul := hΨ_tend.const_mul M_Φ
    have heq_lim : M_Φ * ∫ ζ, Ψ ζ ∂(palm_dpp.μ_palm : Measure _) =
        ∫ ζ, Φ ζ ∂(palm_dpp.μ_palm : Measure _) := by
      dsimp [Ψ]
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
      exact mul_div_cancel₀ _ hMΦ_pos.ne'
    rw [heq_lim] at hmul
    refine hmul.congr' (Filter.Eventually.of_forall fun n => ?_)
    dsimp [Ψ]
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
    exact mul_div_cancel₀ _ hMΦ_pos.ne'
  · exact localized_observable_tendsto d ℓ hℓ box_loc L hL U hU h hh ρ hground hR hLR hh_top
      hCloc_pos 3 3 _
      (fun Q U' _ n' σ => boxTypicalSpinAvg Q (polaronR d U') ℓ n' σ)
      1 (by norm_num) (by norm_num) (by norm_num)
      (fun Q U' hU' n' σ hn' hnQ' hσp hσt hσs =>
        boxTypicalSpinAvg_abs_le Q (polaronR_pos d hU') hℓ hn' hnQ' hσp hσt hσs)
      (fun n w q hw1 htq h2q => by
        obtain ⟨K_box, M_loc, Q, p_loc, n_box, σ_box, h1, h2, h3, h4, h5, h6, h7, h8, h9, _, h11⟩ :=
          hprop51 ℓ hℓ (L n) (hL n) (U n) (hU n) (h n) (hh n).1 (hh n).2.1 w q hw1 htq h2q
            (ρ n) (hground n).1 (hground n).2.1 (hground n).2.2.1
        exact ⟨K_box, M_loc, Q, p_loc, n_box, σ_box, h1, h2, h3, h4, h5, h6, h7, h8, h9, h11⟩)
      hgood_spin

end HubbardSurface.Sec7
