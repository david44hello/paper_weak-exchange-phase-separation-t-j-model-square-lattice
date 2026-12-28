-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ExteriorJoin
public import WeakExchange.ExteriorPeriods
public import WeakExchange.AbsorbBudget
import Mathlib

/-! # The three comparison estimates used by the main theorem -/

@[expose] public section
noncomputable section
namespace WeakExchange.Exterior
open CellSurface Absorb HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open scoped BigOperators

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w A C₂ : ℝ}
  {u : Sites d L → Kind} {f : Wave d L}

open Filter Topology

/-- The pre-reading estimate is needed before averaging over translations.
Its constants and the number of dyadic blocks precede the large-R threshold.
The paper works strictly between 0.653 and α₃. The implication below also allows
0.653 if its estimate can be proved. The unused planar threshold is fixed at 1/16. -/
def FixedEstimate (α : ℝ) : Prop :=
  ∃ CII : ℝ, 0 ≤ CII ∧ ∀ ε : ℝ, 0 < ε →
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ ε ∧ ∃ n : ℕ, 1 ≤ n ∧
      ∀ s : ℝ → ℕ, Balanced.SlowScale n s → Tendsto s atTop atTop →
        Tendsto (fun R : ℝ => ((2^n*s R:ℕ):ℝ)/R) atTop (𝓝 0) →
        (∀ R, ∃ j : ℕ, s R = 2^j) →
      ∀ᶠ R : ℝ in atTop, ∀ W : Window, W.n = n → W.s = s R → W.α = α → W.δ = 1/16 →
        ∀ q : ℕ, R ≤ (q:ℝ) → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
          IsEvenTorusSize L → q ∣ L → fixed L q (side R) W R δ' CII

/-- The Section 7 comparison with exactly the two continuous observables of
the phase measurement. It includes any cost of matching that measurement.
The constant c and the base width are fixed before the desired accuracy. -/
def GluingEstimate : Prop :=
  ∃ H : ℝ, 1 ≤ H ∧ ∀ C₂ : ℝ, H ≤ C₂ → ∃ a : ℝ, 1 ≤ a ∧
    ∀ b : ℝ, 0 < b → b < 1/8 → ∀ w : ℝ, a ≤ w →
    ∃ ρ η₀ : ℝ, 0 < ρ ∧ ρ ≤ 1/2 ∧ 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ c : ℝ, 1000*w ≤ c ∧ ∀ M : ℕ, 20 ≤ M → ∀ S : ℝ, c ≤ S →
    ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧ τ ≤ ε ∧
    ∀ᶠ R : ℝ in atTop, ∀ {J m : ℝ}, 0 < J → R = polaronR .d3 (4/J) →
      Supports (energy .d3 J) (cutoff .d3 J (8*b)) m →
      ∀ (q : ℕ) (hq : 2 ≤ q), CorrectPeriod R ρ q → (q:ℝ)/R ∈ Set.Icc c S →
      Geometry R w q (side R) (readings R) →
      ∀ ξ : ℝ, 0 < ξ →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] [NeZero (readings R)], IsEvenTorusSize L →
      ∀ (D : Grid .d3 L q) (K : Cells .d3 L R w), K.k ∣ q → K.offset = 0 →
      ∀ p : ℕ, CellParams L p (side R) →
      ∀ h ≤ torusSites .d3 L, ∀ (u : Sites .d3 L → Kind) (g : Wave .d3 L),
      sector .d3 L h g → D.allowed J b M u g → nsq g = 1 →
      ∀ r : ℕ, 10 ≤ r → r+10 ≤ M →
        Comparison q (side R) (readings R) K b η τ a C₂ c (R^2*m)
          (R^2 * R^Dim.d3.toNat * pressure (energy .d3 J) (cutoff .d3 J (8*b)) m)
          ξ u g r (law hq p (side R) (outerRegion .d3 L q u r))

/-- Section 15.1 only on the complement draws of the chosen surface.
In particular these sets have the additional grid structure. -/
def ReplacementEstimate (α : ℝ) : Prop :=
  ∃ H : ℝ, 1 ≤ H ∧ ∀ C₂ : ℝ, H ≤ C₂ → ∃ a : ℝ, 1 ≤ a ∧
    ∀ w : ℝ, a ≤ w →
    ∃ ρ η₀ : ℝ, 0 < ρ ∧ ρ ≤ 1/2 ∧ 0 < η₀ ∧
    ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ c : ℝ, 1000*w ≤ c ∧
    ∀ S : ℝ, c ≤ S → ∀ ε : ℝ, 0 < ε →
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∀ (q : ℕ) (hq : 2 ≤ q), CorrectPeriod R ρ q → (q:ℝ)/R ∈ Set.Icc c S →
      ∀ W : Window, W.α = α → W.δ = 1/16 → R₀ ≤ W.s → (W.stop:ℝ)/R ≤ 1/R₀ →
      ∀ μ : ℝ, 0 < μ → balanced .d3 R μ W.n W.s → ∀ ξ : ℝ, 0 < ξ →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
      ∀ (K : Cells .d3 L R w), K.k ∣ q → K.offset = 0 →
      ∀ p : ℕ, CellParams L p (side R) → ∀ O : Region .d3 L,
      let π := law hq p (side R) O
      SurfaceLaw .d3 R w 10 q O π →
      ∀ t : Pair .d3 L, Pair.Replacement W K μ η a C₂ c ε ξ q O π.complRegion t

theorem replacement_of_one_body {α : ℝ}
    (h : ∀ C₂ : ℝ, 1 ≤ C₂ → OneBodyLaw .d3 α (1/16) 10 C₂) :
    ReplacementEstimate α := by
  refine ⟨1,le_rfl,?_⟩
  intro C₂ hC₂
  obtain ⟨a,ha,h₁⟩ := h C₂ hC₂
  refine ⟨a,ha,?_⟩
  intro w hw
  obtain ⟨ρ,hρ,hρ',η₀,hη,h₂⟩ := h₁ w hw
  refine ⟨ρ,η₀,hρ,hρ',hη,?_⟩
  intro η he he'
  obtain ⟨c,hc,h₃⟩ := h₂ η he he'
  refine ⟨c,hc,?_⟩
  intro S hs ε hε
  obtain ⟨R₀,hR₀,h₄⟩ := h₃ S hs ε hε
  refine ⟨R₀,hR₀,?_⟩
  intro R hR q hq hp hwid W ha' hd hwe hstop μ hpos hbal ξ hξ
  filter_upwards [h₄ R hR q hp hwid W ha' hd hwe hstop μ hpos hbal ξ hξ] with L hL
  intro _ hEven hdvd K _ _ p _ O π hs
  exact hL hEven hdvd K O π.complRegion (surfaceLaw_complRegion hs)

end WeakExchange.Exterior
