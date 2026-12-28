-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FixedFamily
import all HubbardTexture.Body.Window
import all HubbardTexture.Body.Bracket
import Mathlib

/-! # The fixed-shift bound in terms of the weighted one-hole bracket -/

@[expose] public section
noncomputable section
namespace WeakExchange.FixedShift
open Outside TruncatedPair HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open HubbardTexture (sq2 formA T3 torQ torQbar cbar Flipped bracket)
open scoped Matrix ComplexOrder BigOperators ComplexConjugate

variable {L l : ℕ} [NeZero L]

variable (v : Sites .d3 L) (g : TJConf (Sites .d3 L) → ℂ)
  (ϕ : Sites .d3 L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0:ℝ) 1)
  (ω : Sites .d3 L → Label (Sites .d3 L))

def charge (b l : ℕ) (κ δ w β₁ : ℝ) (v : Sites .d3 L)
    (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ)
    (ω : Sites .d3 L → Label (Sites .d3 L)) : ℝ :=
  ∑ Y : Region .d3 L, bracket b κ δ w β₁ l v Y ω (amplAt l v Y (family g ϕ Y) ω)

theorem integrable_charge {b : ℕ} (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8*b+4 ≤ L)
    (κ δ w β₁ : ℝ) :
    Integrable (charge b l κ δ w β₁ v g ϕ) (allMeasure (Sites .d3 L) (Sites .d3 L)) := by
  exact integrable_finsetSum Finset.univ fun Y _ =>
    (HubbardTexture.br_one b l hb hl hL v δ κ w β₁ Y (family g ϕ Y) (family_valid g ϕ Y)).1

def Bound (C δ κ w β₁ ε : ℝ) (b l L : ℕ) [NeZero L] (W : Window) :=
  ∀ (v : Sites .d3 L) (Y : Region .d3 L) (ω : Sites .d3 L → Label (Sites .d3 L))
    (β : Sites .d3 L → ℂ), (∀ x, Flipped l v ω x → β x = 0) →
      torQbar W.n W.s (cbar l v ω) (fun x i => cbar l v ω x i * β x) ≤
        (1+C*δ) * bracket b κ δ w β₁ l v Y ω β + C*δ*ε^2 * ∑ x, ‖β x‖^2

theorem available :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / C →
    ∃ n : ℕ, 1 ≤ n ∧ ∀ A : ℝ, 1 ≤ A →
    ∃ (b : ℕ) (Cw : ℝ), 1 ≤ b ∧ 0 < Cw ∧ ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ ε₀ C₂ : ℝ, 0 < ε₀ ∧ 0 < C₂ ∧
    ∀ (ε w β₁ : ℝ) (W : Window) (l L : ℕ) [NeZero L], W.n = n →
      0 < ε → ε ≤ ε₀ → 1 / (W.s : ℝ)^2 ≤ A * ε^2 →
      2^(n+2)*W.s ≤ L → C₂ ≤ l → C₂*l ≤ L →
      0 < w → w ≤ 1 → Cw ≤ w*l → C₂*ε*l ≤ 1 → C₂*ε ≤ β₁ →
      Bound C δ κ w β₁ ε b l L W := by
  obtain ⟨C,hC,hh⟩ := HubbardTexture.one_body
  refine ⟨C,hC,?_⟩
  intro δ hd hd'
  obtain ⟨n,hn,hh⟩ := hh δ hd hd'
  refine ⟨n,hn,?_⟩
  intro A hA
  obtain ⟨b,Cw,hb,hCw,κ₀,hκ₀,hh⟩ := hh A hA
  refine ⟨b,Cw,hb,hCw,κ₀,hκ₀,?_⟩
  intro κ hk hk'
  obtain ⟨ε₀,C₂,hε₀,hC₂,h⟩ := hh κ hk hk'
  refine ⟨ε₀,C₂,hε₀,hC₂,?_⟩
  intro ε w β₁ W l L _ hn' he he' hs hL hl hlL hw hw' hwl hel heβ
  subst n
  exact fun v Y ω β h0 => (h ε w β₁ W.s l L v Y ω β he he' W.first hs hL hl hlL hw hw'
    hwl hel heβ h0).2

theorem averaged_bound {W : Window} (hα : W.α = HubbardTexture.alpha0) (R : ℝ)
    {b : ℕ} {κ δ w β₁ C ε : ℝ} (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8*b+4 ≤ L)
    (h : Bound C δ κ w β₁ ε b l L W) :
    (∫ ω, spinLabelWeight .d3 L l v g ω *
      (scalePair (rawPair .d3 L l v g ω) ϕ hϕ).qbar W R Finset.univ
        ∂allMeasure (Sites .d3 L) (Sites .d3 L)) ≤
      (1+C*δ) * (R^2 * ∫ ω, charge b l κ δ w β₁ v g ϕ ω
        ∂allMeasure (Sites .d3 L) (Sites .d3 L)) + C*δ*(R*ε)^2 * weightedOccupation ϕ g := by
  have hi := integrable_spinLabelWeight_scalePair_rawPair (l := l) v g ϕ hϕ W R 0 Finset.univ
  have hch := ((integrable_charge v g ϕ hb hl hL κ δ w β₁).const_mul (R^2)).const_mul (1+C*δ)
  have hm := hi.1.const_mul (C*δ*(R*ε)^2)
  rw [← mean_mass v g ϕ hϕ l,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add hch hm]
  refine integral_mono hi.2.2.1 (hch.add hm) fun ω => ?_
  dsimp only
  rw [family_energy v g ϕ hϕ ω W hα R,← family_mass]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun Y _ =>
    h v Y ω _ (family_flip v g ϕ ω Y))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hsum
  refine (mul_le_mul_of_nonneg_left hsum (sq_nonneg R)).trans (le_of_eq ?_)
  unfold charge
  ring!

end WeakExchange.FixedShift
