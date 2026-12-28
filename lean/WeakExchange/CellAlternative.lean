-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FieldSteps
import Mathlib

/-! # The empty-cell alternative and the geometric part of the full-cell alternative -/

@[expose] public section
noncomputable section
namespace WeakExchange.Tails
open HubbardCoexistence HubbardFerro HubbardSurface

lemma latTrace_inter {d : Dim} (A Ω : Finset (Lattice d))
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) :
    latTrace (A ∩ Ω) Γ = latTrace A Γ := by
  unfold latTrace
  exact Finset.sum_congr rfl fun y _ => by simp [y.property]

/-- For small weighted defect a box is empty, or its spin field and occupied
volume fit a full box. The density-matrix trace distance in the second case
is a separate estimate. Here χ is unit even outside Ω. -/
theorem cell_alternative (d : Dim) {w V : ℝ} (hw : 0 ≤ w) (hV : 0 ≤ V) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → ∃ η₀ : ℝ, 0 < η₀ ∧
        ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ μ₀ : ℝ, 0 < μ₀ ∧
          ∀ (μ R : ℝ) (s : ℕ),
            0 < μ → μ ≤ μ₀ → 16 ≤ R → 1 ≤ s →
            η / 2 ≤ Real.sqrt μ * (2 ^ n * s) →
            Real.sqrt μ * (2 ^ n * s) ≤ η →
            kappaConst d / 2 ≤ R ^ 2 * μ → R ^ 2 * μ ≤ kappaConst d + 1 / 2 →
            ∀ (Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ)
              (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
              (∀ x, ∑ i, ‖χ x i‖ ^ 2 = 1) → IsAdmissibleGamma Ω χ Γ →
              ∀ (A K : Finset (Lattice d)) (k : Lattice d),
                k ∈ K → A.Nonempty → (A.card:ℝ)/R^d.toNat ≤ V →
                (∀ x ∈ A, closeTo (w*R) x k) →
                let D := weightedDefect R μ n s K Ω χ Γ
                (((A ∩ Ω).card:ℝ)/R^d.toNat ≤ C*D ∧ latTrace A Γ ≤ C*D) ∨
                (((A \ Ω).card:ℝ)/R^d.toNat ≤ C*D ∧
                  ∃ ξ : Fin 2 → ℂ, (∑ i, ‖ξ i‖ ^ 2 = 1) ∧
                    (∑ x ∈ A, ∑ a, (blochVec (χ x) a - blochVec ξ a)^2) / R^d.toNat ≤ C*D) := by
  obtain ⟨C₁,C₂,h₁,h₂,htr⟩ := trace_cell_estimate d
  obtain ⟨F,hF,hbox⟩ := field_box d hw hV
  let C := 4*F + C₁*F + C₂*(1+w)^(4*d.toNat)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,fun n hn => ?_⟩
  obtain ⟨η₀,hη₀,he⟩ := htr n hn
  refine ⟨η₀,hη₀,fun η hη hη' => ?_⟩
  obtain ⟨μ₀,hμ₀,hm⟩ := he η hη hη'
  refine ⟨μ₀,hμ₀,?_⟩
  intro μ R s hμ hμ' hR hs hlo hhi hκ₀ hκ Ω χ Γ hχ hg A K k hk hA hvol hx D
  have hr : 0 < R := by linarith
  have hd : 0 ≤ D := weightedDefect_nonneg hr hg
  have hc' : 4*F ≤ C := by
    unfold C
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have hfd : F*D ≤ C*D := mul_le_mul_of_nonneg_right (by linarith) hd
  obtain ⟨z,_,hz⟩ := hbox (μ := μ) (n := n) (s := s) hR hg hk hA hvol hx
  rcases geometric_dichotomy hr hχ hz with hsmall|⟨hfill,ξ,hunit,halign⟩
  · refine Or.inl ⟨hsmall.trans hfd,?_⟩
    rw [← latTrace_inter A Ω Γ]
    rcases (A ∩ Ω).eq_empty_or_nonempty with hemp|hne
    · rw [hemp]
      simp only [latTrace,Finset.notMem_empty,↓reduceIte,Finset.sum_const_zero]
      positivity
    have ht := (hm μ R s hμ hμ' (by linarith) hs hlo hhi hκ₀ hκ Ω χ Γ
      (fun x _ => hχ x) hg (A ∩ Ω) K w (F*D) hne ⟨k,hk⟩ hw (by positivity)
      hsmall (fun x hx' => (hx x (Finset.mem_inter.mp hx').1).dist_le hk)).1
    refine ht.trans ?_
    change C₁*(F*D) + C₂*(1+w)^(4*d.toNat)*D ≤ C*D
    unfold C
    linarith only [mul_nonneg hF.le hd]
  · refine Or.inr ⟨hfill.trans hfd,ξ,hunit,halign.trans ?_⟩
    change 4*(F*D) ≤ C*D
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc' hd

end WeakExchange.Tails
