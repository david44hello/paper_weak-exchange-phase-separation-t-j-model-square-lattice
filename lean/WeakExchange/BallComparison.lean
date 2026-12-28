-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ThinShell
import Mathlib

/-! # A local trace-norm gap uniform over the multiscale discretization -/

@[expose] public section
noncomputable section
namespace WeakExchange.Tails
open HubbardCoexistence HubbardFerro HubbardFerro.Holes HubbardSurface MeasureTheory Filter
open scoped Matrix Topology

variable {d : Dim} {R V M C τ ε δ κ : ℝ}
  {A B Ω : Finset (Lattice d)} {χ : Lattice d → Fin 2 → ℂ} {ξ : Fin 2 → ℂ}

lemma choose_small {f : ℝ → ℝ} (hc : Continuous f) (h : f 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ f r < ε := by
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hc.continuousWithinAt
  exact (eventually_mem_nhdsWithin.and (ht.eventually (gt_mem_nhds h))).exists

lemma scale_cap {x c t : ℝ} (hc : 0 ≤ c) (ht : 0 < t)
    (hx : x ≤ t / (1+c)) : c*x ≤ t := by
  refine (mul_le_mul_of_nonneg_left hx hc).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

def spinError (R : ℝ) (B Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ)
    (ξ : Fin 2 → ℂ) : ℝ :=
  (((B \ Ω).card:ℝ) + ∑ y ∈ B, ∑ j, (blochVec (χ y) j - blochVec ξ j)^2) / R^d.toNat

lemma spinError_nonneg (hR : 0 < R) : 0 ≤ spinError R B Ω χ ξ := by
  unfold spinError
  exact div_nonneg (add_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)

lemma choose_collar (d : Dim) (C : ℝ) (hV : 0 ≤ V) (ht : 0 < τ) :
    ∃ (g : ℝ) (N : ℕ), 0 < g ∧ ∀ v E : ℝ, 0 ≤ v → v ≤ V → 0 ≤ E → E ≤ g →
      2 * Real.sqrt (v * (2 * 3 ^ d.toNat * C^2)) * Real.sqrt (fieldLoss d C v N E) ≤ τ := by
  let f := fun x : ℝ => 2 * Real.sqrt (V * (2 * 3 ^ d.toNat * C^2)) *
    Real.sqrt (V*C^2 * (x + 4 * 3 ^ d.toNat * x))
  obtain ⟨g,hg,hg'⟩ := choose_small (f := f) (by unfold f; fun_prop) (by simpa [f] using ht)
  obtain ⟨N,hN⟩ := exists_nat_gt g⁻¹
  have hdist : (1+(N:ℝ))⁻¹ ≤ g := by
    rw [inv_le_comm₀ (by positivity) hg]
    linarith
  refine ⟨g,N,hg,?_⟩
  intro v E hv hv' he he'
  refine le_trans ?_ hg'.le
  unfold f fieldLoss
  gcongr

lemma trace_path {ι : Type*} [Fintype ι] [DecidableEq ι] {U V W X : Matrix ι ι ℂ}
    {a b c : ℝ} (h₁ : matTraceNorm (U-V) ≤ a) (h₂ : matTraceNorm (V-W) ≤ b)
    (h₃ : matTraceNorm (W-X) ≤ c) : matTraceNorm (U-X) ≤ a+b+c := by
  rw [show U-X = ((U-V)+(V-W))+(W-X) by abel]
  exact (matTraceNorm_add_le _ _).trans (add_le_add
    ((matTraceNorm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)

lemma small_shell_cost {ρ : ℝ} (hV : 0 ≤ V) (hτ : 0 < τ) (hR : 0 < R)
    (hA : (A.card:ℝ) / R^d.toNat ≤ V) (hρ : ρ ≤ τ / (1+V)) :
    (A.card:ℝ) / R^d.toNat * ρ ≤ τ :=
  (mul_le_mul_of_nonneg_left hρ (by positivity : 0 ≤ (A.card:ℝ) / R^d.toNat)).trans
    ((mul_le_mul_of_nonneg_right hA (by positivity)).trans (scale_cap hV hτ le_rfl))

lemma spectral_error_cap {D c₁ c₂ t x : ℝ} (hτ : 0 < τ) (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) (h₁ : D ≤ τ / (1+c₁)) (h₂ : D ≤ τ / (1+c₂))
    (hx : x ≤ τ) (ht : t ≤ M) :
    2 * Real.sqrt t * Real.sqrt (2*c₁*D + 4*x) +
        Real.sqrt (2*c₁*D + 4*x)^2 + c₂*D ≤
    2 * Real.sqrt M * Real.sqrt (6*τ) + Real.sqrt (6*τ)^2 + τ := by
  have hh : 2*c₁*D + 4*x ≤ 6*τ := by linarith [scale_cap hc₁ hτ h₁]
  exact add_le_add (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) (by norm_num))
      (Real.sqrt_le_sqrt hh) (by positivity) (by positivity))
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hh) _)) (scale_cap hc₂ hτ h₂)

/-- For a given mass and volume bound on A, the weighted spectral defect
on A and the spin/volume error on B need only be smaller than a fixed
positive gap. The collar, gap and mesh threshold are chosen before n. -/
theorem ball_comparison (d : Dim) (M : ℝ) (hV : 0 ≤ V) (hk : 0 < κ) (hε : 0 < ε) :
    ∃ (N : ℕ) (g u : ℝ), 0 < g ∧ 0 < u ∧
    ∀ (R μ : ℝ) (n s : ℕ), 1 ≤ R → 1 ≤ n → 1 ≤ s → 2*κ < (Real.pi*R)^2 →
    ((2 ^ n * s : ℕ) : ℝ) / R ≤ u → |R^2*μ-κ| ≤ u →
    ∀ (A B Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ)
      (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) (ξ : Fin 2 → ℂ),
      (A.card:ℝ) / R^d.toNat ≤ V → hasCollar R N A B →
      IsAdmissibleGamma Ω χ Γ → (∀ x, ∑ i, ‖χ x i‖ ^ 2 = 1) → (∑ i, ‖ξ i‖^2 = 1) →
      latTrace A Γ ≤ M → weightedDefect R μ n s A Ω χ Γ ≤ g → spinError R B Ω χ ξ ≤ g →
      matTraceNorm (compress A (ContinuousLinearMap.id ℂ _) Γ - latticeBall A R κ ξ) ≤ ε := by
  let f := fun x : ℝ => 2 * Real.sqrt M * Real.sqrt (6*x) + Real.sqrt (6*x)^2 + x + x + x
  obtain ⟨τ,hτ,hτ'⟩ := choose_small (f := f) (by unfold f; fun_prop) (by simpa [f] using hε)
  obtain ⟨δ,hδ,hd,hρ⟩ := thin_shell_choice d hk (by positivity : 0 < τ/(1+V))
  obtain ⟨ϑ,hϑ⟩ := cut_between (by positivity : 0 < κ+2*δ)
    (by linarith : κ+2*δ < κ+3*δ)
  obtain ⟨C₁,C₂,hc₁,hc₂,hspec⟩ := spectral_comparison d hϑ hδ (by positivity : 0 < 2*κ)
  obtain ⟨C,u,hs,hu,hl⟩ := lower_decay d hk hδ hd hϑ
  obtain ⟨v,hv,hsh⟩ := thin_shell d hk hδ hd hϑ
  obtain ⟨g,N,hg,hN⟩ := choose_collar d C hV hτ
  refine ⟨N,min g (min (τ/(1+C₁)) (τ/(1+C₂))),min δ (min 1 (min u v)),
    by positivity,by positivity,?_⟩
  intro R μ n s hR hn hs' hπ hmesh hκ A B Ω χ Γ ξ ha hcol hΓ hχ hξ htr hD hE
  have hr : 0 < R := by linarith
  have hmem := (abs_le.mp (hκ.trans (min_le_left _ _)))
  have hmesh' := le_min_iff.mp (le_min_iff.mp hmesh).2
  have hstep := (div_le_iff₀ hr).mp hmesh'.1
  push_cast at hstep
  rw [one_mul] at hstep
  have hg' := le_min_iff.mp (le_min_iff.mp hD).2
  obtain ⟨hband,hsea⟩ := hsh R n s hr hn hs' (le_min_iff.mp hmesh'.2).2 (by linarith)
  have hmass := small_shell_cost hV hτ hr ha hρ.le
  have hx : (A.card:ℝ) * (∫ p, stripProfile d R n s ϑ (2*κ) p ^ 2) ≤ τ := by
    refine le_trans ?_ hmass
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hband (by positivity))
    rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  have h₁ := hspec n s R μ hn hs' hr hstep (by linarith [hmem.1]) (by linarith [hmem.2])
    (by linarith [hmem.2]) (by linarith [hmem.1]) Ω χ Γ hΓ (fun x _ => hχ x) A
  dsimp only at h₁
  rw [mul_assoc (4:ℝ) (A.card:ℝ)] at h₁
  have h₂ := constant_spin (Ω := Ω) (continuous_lower hϑ d R n s κ)
    (hl R n s hr hn hs' (le_min_iff.mp hmesh'.2).1) hR hs.le hcol hχ hξ
  have h₂' := hN _ _ (by positivity) ha (spinError_nonneg hr) (le_min_iff.mp hE).1
  refine le_trans ?_ hτ'.le
  exact trace_path (h₁.trans (spectral_error_cap hτ hc₁ hc₂ hg'.1 hg'.2 hx htr))
    (h₂.trans h₂') ((hsea A ξ hξ).trans hmass)

end WeakExchange.Tails
