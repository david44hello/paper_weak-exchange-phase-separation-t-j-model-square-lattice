-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Statements2D
import Mathlib

/-!
# Proposition 5.5 for bounded base lengths (`SquareTJ.Prop55Bounded`)

`Prop_5_5_Physical` chooses the error function and the threshold in `R` before the base length `q`,
with no upper bound on `q / R`. The paper says only "for large `R`". `Prop_5_5_Bounded` lets both
depend on an upper bound `S` for `q / R`. This is the weaker statement, and it is all that the
joining of Proposition 6.1 needs, where `q / R ≤ S` with `S` chosen before `R`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Statements2D

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.CellSurface
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open Filter Topology
open scoped BigOperators

/-- **Proposition 5.5 for bounded base lengths.** Word for word `Prop_5_5_Physical`, except that the
error function and the threshold in `R` may depend on a bound `S` for `q / R`. -/
def Prop_5_5_Bounded (α c₀ : ℝ) : Prop :=
  α < 1 / (Real.pi - 1) → 0 < c₀ → c₀ ≤ 1 / 100 →
  ∃ ς C : ℝ, 0 < ς ∧ ς ≤ 1 / 4 ∧ 0 < C ∧
    ∀ (w : ℝ), 1 ≤ w →
      let ζ := c₀ / w;
      ∀ (n₀ : ℕ), 1 ≤ n₀ → 1 ≤ ζ ^ 6 * (n₀ : ℝ) →
      ∀ S : ℝ,
      ∃ ε : ℝ → ℝ, (∀ R, 0 ≤ ε R) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ R : ℝ in atTop,
        let l := smallCellSide2D R;
        let l₁ := largeCellSide2D R c₀ w;
        ∀ (s₀ q kc : ℕ) (hq : 2 ≤ q), ζ⁻¹ ≤ (q : ℝ) / R → (q : ℝ) / R ≤ S →
          (ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ) ∧ ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R) →
        ∀ (W : Window), W.n = n₀ → W.s = s₀ → W.α = α → W.δ = 1 / 16 →
        ∀ (L : ℕ) [NeZero L], IsEvenTorusSize L → q ∣ L → 2 ^ kc ∣ L →
          Eq31Pointwise (1 / 10) R n₀ s₀ L →
        ∀ (p p₁ : ℕ) [NeZero p] [NeZero p₁], CellParams L p l → CellParams L p₁ l₁ →
        ∀ (O : Region .d2 L),
          (∃ S_O ⊆ corners .d2 L q, O = S_O.biUnion (cube q)) →
        ∀ (Q : Sites .d2 L), Q ∈ corners .d2 L q →
        ∀ (f : Wave .d2 L),
          let s₁ := (q : ℝ) / R;
          (section8JointLaw2D hq p l).mean (fun s =>
            let I := snappedBoundary p l O (shiftSite s.1) s.2
            R ^ 2 * crudeQ2D ς ζ R kc s.2 I (cube q Q) f) ≤
            (C / s₁) * ((ζ + ε R) *
              (Absorb.cubeKinetic .d2 R q f Q + occupation .d2 (Absorb.fiveCube .d2 L q Q) f) +
              ζ⁻¹ * D_pos_phys p₁ l₁ q W R f Q)

/-- The uniform statement contains the bounded one. -/
theorem prop_5_5_bounded_of_physical {α c₀ : ℝ} (h : Prop_5_5_Physical α c₀) :
    Prop_5_5_Bounded α c₀ := by
  intro hα h0 h1
  obtain ⟨ς, C, hς, hς', hC, h⟩ := h hα h0 h1
  refine ⟨ς, C, hς, hς', hC, fun w hw n₀ hn hn' S => ?_⟩
  obtain ⟨ε, hε, hlim, h⟩ := h w hw n₀ hn hn'
  refine ⟨ε, hε, hlim, ?_⟩
  filter_upwards [h] with R hR
  intro l l₁ s₀ q kc hq hlow _
  exact hR s₀ q kc hq hlow

end SquareTJ.Statements2D
