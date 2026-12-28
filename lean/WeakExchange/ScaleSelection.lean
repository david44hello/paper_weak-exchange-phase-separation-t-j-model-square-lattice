-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ExteriorInputs
public import WeakExchange.ScaleTest
import Mathlib

/-! # Choosing the pre-reading estimate on the balanced scale -/

@[expose] public section
noncomputable section
namespace WeakExchange.Exterior
open HubbardCoexistence HubbardFerro HubbardSurface Filter Topology

def onWindow (α CII δ : ℝ) (n : ℕ) (R : ℝ) (s : ℕ) :=
  ∀ W : Window, W.n = n → W.s = s → W.α = α → W.δ = 1/16 →
    ∀ q : ℕ, R ≤ (q:ℝ) → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
      IsEvenTorusSize L → q ∣ L → fixed L q (side R) W R δ CII

/-- The constant and block count are independent of B. All later choices,
including the threshold for R, may depend on the bound B on R/s. -/
def FixedAtRatio (α : ℝ) : Prop :=
  ∃ CII : ℝ, 0 ≤ CII ∧ ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∃ n : ℕ, 1 ≤ n ∧
      ∀ B : ℝ, 1 ≤ B → ∀ᶠ R : ℝ in atTop, ∀ s : ℕ, R ≤ B * s →
        onWindow α CII δ n R s

def ScheduledEstimate (α : ℝ) (T : Balanced.ScaleTest) : Prop :=
  ∃ CII : ℝ, 0 ≤ CII ∧ ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∃ n : ℕ, 1 ≤ n ∧
      ∀ s : ℝ → ℕ, T.passes n s → Balanced.SlowScale n s → Tendsto s atTop atTop →
        Tendsto (fun R : ℝ => ((2^n*s R:ℕ):ℝ)/R) atTop (𝓝 0) →
        (∀ R, ∃ j : ℕ, s R = 2^j) →
        ∀ᶠ R : ℝ in atTop, onWindow α CII δ n R (s R)

theorem schedule_of_fixed {α : ℝ} (h : FixedEstimate α) :
    ScheduledEstimate α Balanced.ScaleTest.trivial := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro ε he
  obtain ⟨δ,hd,hde,n,hn,h⟩ := h ε he
  exact ⟨δ,hd,hde,n,hn,fun s _ => h s⟩

/-- Use a separate test at accuracy 1/(k+1). Repeated choices of the same
block count impose all their tests on a single scale. -/
theorem schedule_of_ratio {α : ℝ} (h : FixedAtRatio α) :
    ∃ T : Balanced.ScaleTest, ScheduledEstimate α T := by
  obtain ⟨C,hC,h⟩ := h
  choose δ hd hde n hn hwin using
    (fun k : ℕ => h (1 / ((k:ℝ)+1)) (by positivity))
  let T : Balanced.ScaleTest :=
    { holds := fun m k R s => m = n k → onWindow α C (δ k) (n k) R s
      uniform := by
        intro m k _ B hb
        filter_upwards [hwin k B hb] with R hr
        exact fun s hs _ => hr s hs }
  refine ⟨T,C,hC,?_⟩
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have hε : 1 / ((k:ℝ)+1) ≤ ε := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ he).mp (by linarith)
  refine ⟨δ k,hd k,(hde k).trans hε,n k,hn k,?_⟩
  intro s hp _ _ _ _
  filter_upwards [hp k] with R hr
  exact hr rfl

end WeakExchange.Exterior
