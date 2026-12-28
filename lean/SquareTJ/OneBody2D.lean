-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Leaf2D
public import WeakExchange.OneCollar
import Mathlib

/-!
# Proposition 7.4 (`prop:one2`): One-body collar in two dimensions

Proved here: the part of Proposition 7.4 that follows `[J]`, Prop. 15.1, namely the treatment of the
empty cells and of the lost density. It is `WeakExchange.one_collar .d2`, with the charge
`pairedCharge2D` of this paper, which contains `(D_Q)_+ ≥ 0`.

Hypotheses: the one-body replacement (`Pair.Replacement`), which is the conclusion of `[J]`,
Prop. 15.1, and the bounds for the occupation of the cubes and for the lost density. The second
theorem gets the replacement from `WeakExchange.OneBodyLaw .d2`, again a hypothesis.

Missing here: the proof of the replacement for `d = 2`, which is the content of Remark 6.2.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.OneBody2D

open SquareTJ.Leaf2D WeakExchange WeakExchange.Absorb
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

/-- **Proposition 7.4 (`prop:one2`) in a finite volume, with the one-body replacement as hypothesis**:
directly wraps `WeakExchange.one_collar .d2` and upgrades the boundary payment charge to the
2D charge `γ₂(Q) + E_* min(γ_Q(Γ, P), s₁²)`, where `γ₂(Q) = β(Q) + (K_{5Q} - C₂ s₁²)_+ + (D_Q)_+`.
Because `(D_Q)_+ ≥ 0`, every cube's charge increases monotonically, so `one_collar .d2` applies
without modification. -/
theorem prop_7_4_one_collar_2D :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
      ∀ {ι : Type} [Fintype ι] (π : Law ι) {L q : ℕ} [NeZero L] (D : Grid .d2 L q)
      {R w : ℝ} (K : Cells .d2 L R w) (W : Window) (p : ι → Pair .d2 L)
      (b μ η C₁ C₂ Cw ε ξ : ℝ) (β D_pos : Sites .d2 L → ℝ) (f : Wave .d2 L)
      (t : ι → Sites .d2 L → ℝ) (O : Region .d2 L) (ρ : Law (Region .d2 L)),
      0 < R → 1 ≤ w → w ≤ 3 * ((q : ℝ) / R) → 0 ≤ b → 0 ≤ η → η ≤ b →
      0 ≤ C₁ → 0 ≤ Cw → 0 ≤ ε → nsq f = 1 →
      (∀ z, 0 ≤ β z) → (∀ z, 0 ≤ D_pos z) →
      (∀ i, Pair.Replacement W K μ η C₁ (9 * C₂) Cw ε ξ q O ρ (p i)) →
      let S := neighborCover .d2 q (surfaceCubes .d2 q O)
      let s := (q : ℝ) / R
      let γ₂ := fun z => β z + max 0 (cubeKinetic .d2 R q f z - C₂ * s ^ 2) + D_pos z
      let g₂ := pairedCharge2D W (fun _ => K) η C₂ q π p β D_pos f
      (∀ i, 0 < π.weight i → ∀ x ∈ S, 0 ≤ t i x ∧ 1 - b - t i x ≤ (p i).cubeOcc D R x) →
      (∀ x ∈ S, γ₂ x < s ^ 2 → π.mean (fun i => t i x) ≤ b) →
      ∃ r : ι → Region .d2 L → Pair .d2 L,
        (∀ i I, 0 < ρ.weight I → Pair.preserves R (p i) (r i I) I ∧
          Pair.joinsSea W R μ w (r i I) I) ∧
        (∀ z, g₂ z ∈ Set.Icc (0 : ℝ) (2 * s ^ 2)) ∧
        π.mean (fun i => ρ.mean fun I => (r i I).excess W R μ Finset.univ) ≤
          π.mean (fun i => ρ.mean fun I => (p i).excess W R μ I + ε * (p i).q W R I) +
          ξ * vol .d2 R (Finset.univ : Region .d2 L) +
          collarPayment .d2 s w b (C₁ * (1 + B)) (C₁ * C * 3 ^ Dim.d2.toNat + Cw) S g₂ := by
  obtain ⟨B, C, hB, hC, hone⟩ := WeakExchange.one_collar .d2
  refine ⟨B, C, hB, hC, ?_⟩
  intro ι _ π L q _ D R w K W p b μ η C₁ C₂ Cw ε ξ β D_pos f t O ρ
    hR hw hw' hb hη hη' hC1 hCw hε hf hβ hD hrep S s γ₂ g₂ ht hl
  have hγ₂_nn : ∀ z, 0 ≤ γ₂ z := fun z => by
    dsimp only [γ₂]
    linarith [hβ z, le_max_left (0 : ℝ) (cubeKinetic .d2 R q f z - C₂ * s ^ 2), hD z]
  have hg_eq : K.pairedCharge W π p η (9 * C₂) q γ₂ = g₂ := by
    funext z
    simp only [Cells.pairedCharge, g₂, pairedCharge2D, stateGamma, γ₂, s, hf, mul_one, Dim.toNat]
  obtain ⟨r, hpr, hgb, hineq⟩ :=
    hone π D K W p b μ η C₁ (9 * C₂) Cw ε ξ γ₂ t O ρ
      hR hw hw' hb hη hη' hC1 hCw hε hγ₂_nn hrep ht
      (fun x hx hlt => hl x hx (by simpa [Dim.toNat] using hlt))
  rw [hg_eq] at hgb hineq
  exact ⟨r, hpr, fun z => by simpa [Dim.toNat] using hgb z, hineq⟩

/-- **Asymptotic Proposition 7.4 (`prop:one2`) from `WeakExchange.OneBodyLaw .d2`**:
takes `OneBodyLaw .d2 α δ A C₂` strictly as an **explicit typed hypothesis** (Remark 6.2 /
and instantiates `Pair.Replacement` for every label `i` at all large even tori. -/
theorem replacement_family_of_oneBodyLaw_2D
    {α δ A C₂ : ℝ} (hOne : OneBodyLaw .d2 α δ A C₂) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ w : ℝ, C₁ ≤ w → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧
    ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ Cw : ℝ, 1000 * w ≤ Cw ∧
    ∀ S : ℝ, Cw ≤ S → ∀ ε : ℝ, 0 < ε →
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
    ∀ q : ℕ, CorrectPeriod R ρ q → (q : ℝ) / R ∈ Set.Icc Cw S →
    ∀ W : Window, W.α = α → W.δ = δ → R₀ ≤ W.s → (W.stop : ℝ) / R ≤ 1 / R₀ →
    ∀ μ : ℝ, 0 < μ → balanced .d2 R μ W.n W.s →
    ∀ ξ : ℝ, 0 < ξ → ∀ᶠ L : ℕ in Filter.atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
    ∀ K : Cells .d2 L R w, ∀ O : Region .d2 L, ∀ π : Law (Region .d2 L),
      SurfaceLaw .d2 R w A q O π →
      ∀ {ι : Type} [Fintype ι] (p : ι → Pair .d2 L),
        ∀ i, Pair.Replacement W K μ η C₁ C₂ Cw ε ξ q O π (p i) := by
  obtain ⟨C₁, hC1, h1⟩ := hOne
  refine ⟨C₁, hC1, fun w hw => ?_⟩
  obtain ⟨ρ, hρ0, hρ2, η₀, hη0, h2⟩ := h1 w hw
  refine ⟨ρ, hρ0, hρ2, η₀, hη0, fun η hη1 hη2 => ?_⟩
  obtain ⟨Cw, hCw, h3⟩ := h2 η hη1 hη2
  refine ⟨Cw, hCw, fun S hS ε hε => ?_⟩
  obtain ⟨R₀, hR0, h4⟩ := h3 S hS ε hε
  refine ⟨R₀, hR0, fun R hR q hper hq W hWα hWδ hWs hWstop μ hμ hbal ξ hξ => ?_⟩
  filter_upwards [h4 R hR q hper hq W hWα hWδ hWs hWstop μ hμ hbal ξ hξ] with L hL
  intro _ hEven hqL K O π hSurf ι _ p i
  exact hL hEven hqL K O π hSurf (p i)

end SquareTJ.OneBody2D
