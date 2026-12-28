-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.AbsorbGain
public import WeakExchange.TorusPrices
import Mathlib

/-! # Instantiating the Section 6 cube budget at the balanced torus scales -/

@[expose] public section
noncomputable section
namespace WeakExchange.Absorb
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface Filter Topology

/-- One common grid of cells with zero offset is used for all spin labels.
The threshold C₂ can be increased after obtaining the fixed floor. -/
theorem torus_cube_budgets_with (d : Dim) (T : Balanced.ScaleTest) :
    ∃ C₂ c b₀ cp : ℝ, 0 < C₂ ∧ 0 < c ∧ 0 < b₀ ∧ b₀ ≤ 1/8 ∧ 0 < cp ∧
    ∃ s : ℕ → ℝ → ℕ, (∀ n : ℕ, 1 ≤ n →
      T.passes n (s n) ∧ Balanced.SlowScale n (s n) ∧ Tendsto (s n) atTop atTop ∧
      Tendsto (fun R : ℝ => ((2^n*s n R:ℕ):ℝ)/R) atTop (𝓝 0) ∧
      (∀ R, ∃ m : ℕ, s n R = 2^m) ∧
      Tendsto (fun R : ℝ => R^2 * Balanced.balancedMu d R n (s n R)) atTop (𝓝 (kappaConst d)) ∧
      Tendsto (fun R : ℝ => R^d.toNat * fermiRho d n (s n R) (Balanced.balancedMu d R n (s n R)))
        atTop (𝓝 (rhoStarConst d))) ∧
    ∀ b : ℝ, 0 < b → b ≤ b₀ → ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ η w : ℝ, 0 < η → η ≤ η₀ → 1 ≤ w →
    ∃ c₀ S : ℝ, 0 < c₀ ∧ 1 ≤ S ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ᶠ R : ℝ in atTop, ∀ (μ : ℝ) (W : Window), W.n = n → W.s = s n R →
      1 - thetaVal d ≤ W.α → balanced d R μ W.n W.s →
    ∀ q : ℕ, 0 < q → S ≤ (q:ℝ)/R → ∀ ε : ℝ, 0 < ε →

    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (K : Cells d L R w) (D : Grid d L q),
      K.offset = 0 → ∀ (C : ℝ), (3:ℝ)^d.toNat*C₂ ≤ C →
      ∀ (α : Type), CubeBudget D W (fun _ : α => K) μ η C b c cp c₀ ε
        (fun p => Period.budget p K W μ η C₂ c₀ q) := by
  obtain ⟨C₂,c,b₀,cp,hC,hc,hb,hb',hp,s,hs,h⟩ := Period.torus_prices_with d T
  refine ⟨C₂,c,b₀,cp,hC,hc,hb,hb',hp,s,hs,?_⟩
  intro b hpos hb₀
  obtain ⟨η₀,hη,h₁⟩ := h b hpos hb₀
  refine ⟨η₀,hη,?_⟩
  intro η w he he' hw
  obtain ⟨c₀,S,hc₀,hS,h₂⟩ := h₁ η w he he' hw
  refine ⟨c₀,S,hc₀,hS,?_⟩
  intro n hn
  filter_upwards [h₂ n hn,eventually_gt_atTop (0:ℝ)] with R h₃ hR
  intro μ W hN hs' ha hbal q hq hq' ε hε
  filter_upwards [h₃ μ W hN hs' ha hbal q hq hq' ε hε] with L h₄
  intro _ K D hK C hC' α
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro p a _
    exact (mul_nonneg hc₀.le (p.gammaCube_nonneg W R η C₂ q K.k K.large a)).trans
      ((h₄ p K D).2.1 a)
  · intro p
    have hvol : vol d R (Finset.univ : Region d L) = (torusSites d L:ℝ)/R^d.toNat := by
      rw [vol,Finset.card_univ,card_site]
      rfl
    rw [hvol,sub_le_iff_le_add]
    exact (h₄ p K D).2.2
  · intro _ p a ha
    have hle : C₂ ≤ C / (3:ℝ)^d.toNat := (le_div_iff₀' (by positivity)).mpr hC'
    have hcharge := Period.charge_of_budget p K hK D W η hc₀.le hle hR (h₄ p K D).2.1 ha
    rwa [mul_div_cancel₀ _ (by positivity : (3:ℝ)^d.toNat ≠ 0)] at hcharge
  · intro p
    exact (h₄ p K D).1.1
  · intro p a ha z hz hd
    refine (h₄ p K D).1.2.1 a ha z ?_
    rw [mem_neighborhood_iff D.positive D.divides ha hz,Whitney.torusMaxDist_comm,one_mul]
    exact hd
  · intro p
    exact (h₄ p K D).1.2.2

theorem torus_cube_budgets (d : Dim) :
    ∃ C₂ c b₀ cp : ℝ, 0 < C₂ ∧ 0 < c ∧ 0 < b₀ ∧ b₀ ≤ 1/8 ∧ 0 < cp ∧
    ∃ s : ℕ → ℝ → ℕ, (∀ n : ℕ, 1 ≤ n →
      Balanced.SlowScale n (s n) ∧ Tendsto (s n) atTop atTop ∧
      Tendsto (fun R : ℝ => ((2^n*s n R:ℕ):ℝ)/R) atTop (𝓝 0) ∧
      (∀ R, ∃ m : ℕ, s n R = 2^m) ∧
      Tendsto (fun R : ℝ => R^2 * Balanced.balancedMu d R n (s n R)) atTop (𝓝 (kappaConst d)) ∧
      Tendsto (fun R : ℝ => R^d.toNat * fermiRho d n (s n R) (Balanced.balancedMu d R n (s n R)))
        atTop (𝓝 (rhoStarConst d))) ∧
    ∀ b : ℝ, 0 < b → b ≤ b₀ → ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ η w : ℝ, 0 < η → η ≤ η₀ → 1 ≤ w →
    ∃ c₀ S : ℝ, 0 < c₀ ∧ 1 ≤ S ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ᶠ R : ℝ in atTop, ∀ (μ : ℝ) (W : Window), W.n = n → W.s = s n R →
      1 - thetaVal d ≤ W.α → balanced d R μ W.n W.s →
    ∀ q : ℕ, 0 < q → S ≤ (q:ℝ)/R → ∀ ε : ℝ, 0 < ε →

    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (K : Cells d L R w) (D : Grid d L q),
      K.offset = 0 → ∀ (C : ℝ), (3:ℝ)^d.toNat*C₂ ≤ C →
      ∀ (α : Type), CubeBudget D W (fun _ : α => K) μ η C b c cp c₀ ε
        (fun p => Period.budget p K W μ η C₂ c₀ q) := by
  obtain ⟨C,c,b,p,hC,hc,hb,hb',hp,s,hs,h⟩ := torus_cube_budgets_with d Balanced.ScaleTest.trivial
  exact ⟨C,c,b,p,hC,hc,hb,hb',hp,s,fun n hn => (hs n hn).2,h⟩

end WeakExchange.Absorb
