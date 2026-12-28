-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FixedFactor
import Mathlib

/-! # Applying the prior one-hole comparison to every conditional label -/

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

lemma beta_flip (Y : Region .d3 L) (x : Sites .d3 L) (hx : Flipped l v ω x) :
    beta l v g ϕ ω Y x = 0 := by
  classical
  let cell := cellIdx l v
  let X := insert x Y
  have hbad : ¬ (ω (cell x)).2 ⊆ cellSites cell X (cell x) := by
    intro hs
    have hm : x ∈ cellSites cell X (cell x) := hs hx
    exact (Finset.mem_filter.mp hm).2.2 (Finset.mem_insert_self x Y)
  have hzero : labelAmp .d3 L l v g ω (insert x Y) = 0 := by
    unfold labelAmp ampl
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hz : (∏ i, cellVec (cellSites cell X i) (ω i) σ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (cell x)) (by simp [cellVec,hbad])
    unfold X cell at hz
    simp [hz]
  simp [beta,normOneHoleAmp,amp,hzero]

lemma beta_mass :
    ∑ Y : Region .d3 L, ∑ x, ‖beta l v g ϕ ω Y x‖^2 =
      (scalePair (rawPair .d3 L l v g ω) ϕ hϕ).localTrace Finset.univ := by
  rw [Finset.sum_comm,scalePair_localTrace]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [rawPair_site_diag,Finset.mul_sum]
  exact Finset.sum_congr rfl fun Y _ => by simp [beta,mul_pow]

lemma mean_mass (l : ℕ) :
    (∫ ω, spinLabelWeight .d3 L l v g ω *
      (scalePair (rawPair .d3 L l v g ω) ϕ hϕ).localTrace Finset.univ
        ∂allMeasure (Sites .d3 L) (Sites .d3 L)) = weightedOccupation ϕ g := by
  simp_rw [scalePair_localTrace,spinLabelWeight_mul_rawPair_trace]
  rw [weightedOccupation_eq_blockCount]
  exact (integral_labelAmp_holes_expect (l := l) v g (blockCount ϕ)).2

def price (b l : ℕ) (κ δ w β₁ R : ℝ) (v : Sites .d3 L) (g : TJConf (Sites .d3 L) → ℂ)
    (ϕ : Sites .d3 L → ℝ) (ω : Sites .d3 L → Label (Sites .d3 L)) :=
  R^2 * ∑ Y : Region .d3 L, bracket b κ δ w β₁ l v Y ω (beta l v g ϕ ω Y)

/-- At the common coefficient 0.653 the signed one-body comparison applies
termwise. The average of its bracket for a spatially weighted wave remains
to be controlled. The A and ε dependence here is exactly that of one_body. -/
theorem measured_one_body :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / C →
    ∃ n : ℕ, 1 ≤ n ∧ ∀ A : ℝ, 1 ≤ A →
    ∃ (b : ℕ) (Cw : ℝ), 1 ≤ b ∧ 0 < Cw ∧ ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ ε₀ C₂ : ℝ, 0 < ε₀ ∧ 0 < C₂ ∧
    ∀ (R ε w β₁ : ℝ) (W : Window) (l L : ℕ) [NeZero L],
      W.α = HubbardTexture.alpha0 → W.n = n →
      0 < ε → ε ≤ ε₀ → 1 / (W.s : ℝ)^2 ≤ A * ε^2 →
      2^(n+2)*W.s ≤ L → C₂ ≤ l → C₂*l ≤ L →
      0 < w → w ≤ 1 → Cw ≤ w*l → C₂*ε*l ≤ 1 → C₂*ε ≤ β₁ →
      ∀ (v : Sites .d3 L) (g : TJConf (Sites .d3 L) → ℂ)
        (ϕ : Sites .d3 L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0:ℝ) 1)
        (ω : Sites .d3 L → Label (Sites .d3 L)),
      let P := scalePair (rawPair .d3 L l v g ω) ϕ hϕ
      0 ≤ price b l κ δ w β₁ R v g ϕ ω ∧
      P.qbar W R Finset.univ ≤ (1+C*δ)*price b l κ δ w β₁ R v g ϕ ω +
        C*δ*(R*ε)^2 * P.localTrace Finset.univ := by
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
  intro R ε w β₁ W l L _ hα hn' he he' hs hL hl hlL hw hw' hwl hel heβ v g ϕ hϕ ω P
  have hy (Y : Region .d3 L) := h ε w β₁ W.s l L v Y ω (beta l v g ϕ ω Y)
    he he' W.first hs hL hl hlL hw hw' hwl hel heβ (beta_flip v g ϕ ω Y)
  refine ⟨mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun Y _ => (hy Y).1),?_⟩
  have hu := Finset.sum_le_sum (s := Finset.univ) fun Y _ => (hy Y).2
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hu
  unfold P price
  rw [qbar_eq W hα,hn',← beta_mass]
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg R)).trans (le_of_eq ?_)
  ring!

end WeakExchange.FixedShift
