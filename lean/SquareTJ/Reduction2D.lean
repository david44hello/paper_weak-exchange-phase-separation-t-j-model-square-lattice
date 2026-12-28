-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CutQ2
public import SquareTJ.Model
import Mathlib

/-!
# Proposition 7.2 (`prop:reduction2`): arithmetic of Steps 3, 4 and 5

Every theorem of this file is about real numbers, or about weights on a finite set. No state occurs.

Proved here:
1. `step3_halves_inequality`: equation `(7.8)`. The bound of Theorem 3.1 for the small cells is a
   hypothesis.
2. `step4_greedy_class_select`: one of `K` classes has at least `1 / K` of the total weight.
3. `step4_excess_gain_D`: equation `(7.9)`. The partition of unity and the bound of Theorem 3.1 for the
   large cells are hypotheses.
4. `step5_alpha_excess_split`: the inequality of Step 5, for every `α ≥ 0.466` (`alphaMin2D`).
5. `prop_7_2_reduction2_assembly`: the final inequality. The results of Steps 1 to 4 are hypotheses.

Missing: the proof of these hypotheses for a state. For the regions and cut-offs of Section 8 it is in
`SquareTJ.ReductionLaw2D`, where Theorem 3.1 remains a hypothesis. The printed Proposition 7.2, for
general regions and cut-offs, is `Statements2D.Prop_7_2_General` and is not proved.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Reduction2D

open SquareTJ.CutQ2
open scoped BigOperators

/-- **Step 3, Equation `(7.8)`**, for real numbers:
with `Q_star = (1/2) Q_small + (1/2) Q_large` (equal weights on small and large cells) and
`D_phi = K_phi - Q_large`, if `(1 + δ') K_phi ≥ Q_small - C₀ δ' n_phi` (Theorem 3.1 for small cells),
then `(1 + δ') K_phi ≥ Q_star + (1/2) D_phi - (C₀ / 2) δ' n_phi`. -/
theorem step3_halves_inequality
    {δ' C₀ K_phi Q_small Q_large n_phi : ℝ}
    (hδ' : 0 ≤ δ') (hK : 0 ≤ K_phi)
    (hsmall : Q_small - C₀ * δ' * n_phi ≤ (1 + δ') * K_phi) :
    let Q_star := (1 / 2 : ℝ) * Q_small + (1 / 2 : ℝ) * Q_large
    let D_phi := K_phi - Q_large
    Q_star + (1 / 2 : ℝ) * D_phi - (C₀ / 2) * δ' * n_phi ≤ (1 + δ') * K_phi := by
  intro Q_star D_phi
  have h1 : Q_star + (1 / 2 : ℝ) * D_phi = (1 / 2 : ℝ) * Q_small + (1 / 2 : ℝ) * K_phi := by
    dsimp only [Q_star, D_phi]; ring
  nlinarith [h1, hsmall, mul_nonneg hδ' hK]

/-- **Step 4 greedy coloring selection**:
if `A = ⋃_{c : Fin K} cls c` (`K ≥ 1`) and `w Q ≥ 0` for all `Q`, then there exists a class
`c : Fin K` such that `(1 / K) * ∑_{Q ∈ A} w Q ≤ ∑_{Q ∈ cls c} w Q`. -/
theorem step4_greedy_class_select {α : Type*} [DecidableEq α] {K : ℕ} (hK : 0 < K)
    (A : Finset α) (cls : Fin K → Finset α)
    (hcov : ∀ Q ∈ A, ∃ c : Fin K, Q ∈ cls c)
    (hsub : ∀ c : Fin K, cls c ⊆ A)
    (w : α → ℝ) (hw : ∀ Q, 0 ≤ w Q) :
    ∃ c : Fin K, (1 / (K : ℝ)) * ∑ Q ∈ A, w Q ≤ ∑ Q ∈ cls c, w Q := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hsum_le : ∑ Q ∈ A, w Q ≤ ∑ c : Fin K, ∑ Q ∈ cls c, w Q := by
    calc ∑ Q ∈ A, w Q
        ≤ ∑ Q ∈ Finset.univ.biUnion cls, w Q := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun Q _ _ => hw Q)
          intro Q hQ
          obtain ⟨c, hc⟩ := hcov Q hQ
          exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hc⟩
      _ ≤ ∑ c : Fin K, ∑ Q ∈ cls c, w Q := by
          have hbi : ∀ s : Finset (Fin K),
              ∑ Q ∈ s.biUnion cls, w Q ≤ ∑ c ∈ s, ∑ Q ∈ cls c, w Q := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.biUnion_insert, Finset.sum_insert ha]
              have hun : ∑ Q ∈ cls a ∪ s.biUnion cls, w Q ≤
                  ∑ Q ∈ cls a, w Q + ∑ Q ∈ s.biUnion cls, w Q := by
                have hiu := Finset.sum_union_inter (s₁ := cls a) (s₂ := s.biUnion cls) (f := w)
                have hnn : 0 ≤ ∑ Q ∈ cls a ∩ s.biUnion cls, w Q :=
                  Finset.sum_nonneg fun Q _ => hw Q
                linarith
              linarith
          exact hbi Finset.univ
  have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
    ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  obtain ⟨c_max, _, hc_max⟩ :=
    Finset.exists_max_image Finset.univ (fun c : Fin K => ∑ Q ∈ cls c, w Q) hne
  refine ⟨c_max, ?_⟩
  have hbound : ∑ c : Fin K, ∑ Q ∈ cls c, w Q ≤ (K : ℝ) * ∑ Q ∈ cls c_max, w Q := by
    calc ∑ c : Fin K, ∑ Q ∈ cls c, w Q
        ≤ ∑ _c : Fin K, ∑ Q ∈ cls c_max, w Q :=
          Finset.sum_le_sum fun c _ => hc_max c (Finset.mem_univ c)
      _ = (K : ℝ) * ∑ Q ∈ cls c_max, w Q := by simp
  have hle : ∑ Q ∈ A, w Q ≤ (K : ℝ) * ∑ Q ∈ cls c_max, w Q := hsum_le.trans hbound
  rw [one_div, inv_mul_le_iff₀ hKpos]
  exact hle

/-- **Step 4, Equation `(7.9)`**, for real numbers:
the hypotheses `D[φ f] ≥ ∑_{Q ∈ A'} (D_Q)_+ + D[χ' φ f] - C₃ #_u S₃`,
`D[χ' φ f] ≥ -δ' (K[χ' φ f] + C_n n_φ)`, `K[χ' φ f] ≤ K[φ f] + C₃ #_u S₃`, and
`∑_{Q ∈ A'} (D_Q)_+ ≥ c_cls ∑_{Q ∈ A} (D_Q)_+` give `(7.9)` for `0 ≤ δ' ≤ 1`. -/
theorem step4_excess_gain_D
    {c_cls δ' C₃ C_n D_phi D_rem K_phi K_rem sum_A sum_Ap n_phi S3 : ℝ}
    (hδ'0 : 0 ≤ δ') (hδ'1 : δ' ≤ 1) (hC3 : 0 ≤ C₃) (hS3 : 0 ≤ S3)
    (hclass : c_cls * sum_A ≤ sum_Ap)
    (hsplit : sum_Ap + D_rem - C₃ * S3 ≤ D_phi)
    (hDrem : -δ' * (K_rem + C_n * n_phi) ≤ D_rem)
    (hKrem : K_rem ≤ K_phi + C₃ * S3) :
    c_cls * sum_A - δ' * K_phi - (C_n * δ') * n_phi - (2 * C₃) * S3 ≤ D_phi := by
  have h1 : -δ' * (K_phi + C₃ * S3) ≤ -δ' * K_rem := by nlinarith
  have h2 : -δ' * (C₃ * S3) ≥ -(C₃ * S3) := by nlinarith [mul_nonneg hC3 hS3]
  linarith

/-- **Step 5 algebraic identity & `α ≥ 0.466` bound**:
for any `α ≥ 0.466` (`alphaMin2D`), `δ ≥ 0`, and `H ≥ α * q_E` (`q_E ≥ 0`):
`(1 - δ/4) H - κ_R n + A ≥ (1 - δ) (H - κ_R n + A) + (δ / 4) q_E + δ (A - κ_R n)`.
Notice `(3/4) * 0.466 = 0.3495 ≥ 0.25 = 1/4`, so `α < 1/2` works with room to spare! -/
theorem step5_alpha_excess_split
    {α δ H q_E κ_R n A : ℝ}
    (hα : alphaMin2D ≤ α) (hδ : 0 ≤ δ) (hq : 0 ≤ q_E) (hHq : α * q_E ≤ H) :
    (1 - δ) * (H - κ_R * n + A) + (δ / 4) * q_E + δ * (A - κ_R * n) ≤
      (1 - δ / 4) * H - κ_R * n + A := by
  have hid : (1 - δ / 4) * H - κ_R * n + A =
      (1 - δ) * (H - κ_R * n + A) + (3 / 4 : ℝ) * δ * H + δ * (A - κ_R * n) := by ring
  rw [hid]
  have hα3 : (1 / 3 : ℝ) ≤ α := by
    have : (0.466 : ℝ) ≤ α := hα
    linarith
  have hH3 : (1 / 3 : ℝ) * q_E ≤ H := (mul_le_mul_of_nonneg_right hα3 hq).trans hHq
  have hstep : (δ / 4) * q_E ≤ (3 / 4 : ℝ) * δ * H := by nlinarith
  linarith

/-- **Final arithmetic step of Proposition 7.2 (`prop:reduction2`)**, for real numbers only.
The results of Steps 1 to 4 (exchange, `(7.6)`, `(7.7)`, `(7.8)`, `(7.9)`) are hypotheses. They are
combined with `step5_alpha_excess_split`,
for `0 < δ ≤ 1/2`, `0 < δ' ≤ δ / 20`, and `α ≥ 0.466`. -/
theorem prop_7_2_reduction2_assembly
    {α δ δ' C_cut c_cls C₃ C_ex C_s1 C_s2 κ_R m : ℝ}
    {kE K_phi K_tilde H q_E D_phi sum_A n_tilde n_E A_vol G_E S1 S2 S3 : ℝ}
    (hα : alphaMin2D ≤ α)
    (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hδ'0 : 0 < δ') (hδ' : δ' ≤ δ / 20)
    (_hCcut : 0 ≤ C_cut) (hCcut_small : C_cut * δ' ≤ δ / 16)
    (_hKphi : 0 ≤ K_phi) (hq : 0 ≤ q_E) (hHq : α * q_E ≤ H) (hH : 0 ≤ H) (hA : 0 ≤ A_vol)
    (hS1 : 0 ≤ S1) (hS2 : 0 ≤ S2) (hS3 : 0 ≤ S3)
    (hsumA : 0 ≤ c_cls * sum_A) (hCs1 : 0 ≤ C_s1) (hCs2 : 0 ≤ C_s2) (hC3 : 0 ≤ C₃)
    -- Step 2 kinetic cut-off `(7.7a)`
    (hcut_k : (1 - δ') * K_phi + K_tilde - C_s2 * S2 ≤ kE)
    -- Step 3 + Step 2 `bar{\mathcal Q}` cut-off `(7.7)+(7.8)` combined
    (hstep3 : (1 - C_cut * δ') * H + (1 / 2 : ℝ) * D_phi - C_s1 * δ * S1 - C_s2 * S2 ≤
      (1 + δ') * K_phi)
    -- Step 4 excess gain `(7.9)`
    (hstep4 : c_cls * sum_A - δ' * K_phi - C_s1 * δ * S1 - C₃ * S3 ≤ D_phi)
    -- Step 1 + Step 5 grand energy assembly: `G_E = kE + A_vol - ex - m * (n_E + n_tilde)`
    (hGE : kE + A_vol - κ_R * n_E - m * n_tilde - C_ex * δ * S1 ≤ G_E)
    (hkn : κ_R * n_E ≤ C_s1 * S1) :
    (1 - δ) * (H - κ_R * n_E + A_vol) + (δ / 4) * q_E +
      K_tilde - m * n_tilde + (c_cls / 4) * sum_A -
      (C_ex + 3 * C_s1) * δ * S1 - 2 * C_s2 * S2 - C₃ * S3 ≤ G_E := by
  have h1 : (1 - C_cut * δ') * H + (c_cls / 2) * sum_A -
      ((3 / 2 : ℝ) * C_s1 * δ * S1 + C_s2 * S2 + (C₃ / 2) * S3) ≤
      (1 + (3 / 2 : ℝ) * δ') * K_phi := by linarith [hstep3, hstep4]
  have hcoef_pos : (0 : ℝ) < 1 + (3 / 2 : ℝ) * δ' := by linarith
  have hratio : (1 - δ') / (1 + (3 / 2 : ℝ) * δ') ≥ 1 - 3 * δ' := by
    rw [ge_iff_le, le_div_iff₀ hcoef_pos]
    nlinarith
  have hratio_le1 : (1 - δ') / (1 + (3 / 2 : ℝ) * δ') ≤ 1 := by
    rw [div_le_one hcoef_pos]; linarith
  have hratio_gehalf : (1 / 2 : ℝ) ≤ (1 - δ') / (1 + (3 / 2 : ℝ) * δ') := by
    rw [le_div_iff₀ hcoef_pos]; linarith
  have hK_lower : ((1 - δ') / (1 + (3 / 2 : ℝ) * δ')) *
      ((1 - C_cut * δ') * H + (c_cls / 2) * sum_A -
        ((3 / 2 : ℝ) * C_s1 * δ * S1 + C_s2 * S2 + (C₃ / 2) * S3)) ≤
      (1 - δ') * K_phi := by
    have hm := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ (1 - δ') / (1 + (3 / 2 : ℝ) * δ'))
    refine hm.trans (le_of_eq ?_)
    field_simp [hcoef_pos.ne']
  have hH_coef : 1 - δ / 4 ≤ ((1 - δ') / (1 + (3 / 2 : ℝ) * δ')) * (1 - C_cut * δ') := by
    have h1' : (1 - 3 * δ') * (1 - C_cut * δ') ≤
        ((1 - δ') / (1 + (3 / 2 : ℝ) * δ')) * (1 - C_cut * δ') :=
      mul_le_mul_of_nonneg_right hratio (by linarith)
    have h2' : 1 - δ / 4 ≤ (1 - 3 * δ') * (1 - C_cut * δ') := by nlinarith
    exact h2'.trans h1'
  have hH_term : (1 - δ / 4) * H ≤
      ((1 - δ') / (1 + (3 / 2 : ℝ) * δ')) * (1 - C_cut * δ') * H :=
    mul_le_mul_of_nonneg_right hH_coef hH
  have hA_term : (c_cls / 4) * sum_A ≤
      ((1 - δ') / (1 + (3 / 2 : ℝ) * δ')) * ((c_cls / 2) * sum_A) := by
    have h1' : (1 / 2 : ℝ) * ((c_cls / 2) * sum_A) ≤
        ((1 - δ') / (1 + (3 / 2 : ℝ) * δ')) * ((c_cls / 2) * sum_A) :=
      mul_le_mul_of_nonneg_right hratio_gehalf (by linarith)
    linarith
  have herr_nn : 0 ≤ (3 / 2 : ℝ) * C_s1 * δ * S1 + C_s2 * S2 + (C₃ / 2) * S3 := by positivity
  have herr_term : ((1 - δ') / (1 + (3 / 2 : ℝ) * δ')) *
      ((3 / 2 : ℝ) * C_s1 * δ * S1 + C_s2 * S2 + (C₃ / 2) * S3) ≤
      (3 / 2 : ℝ) * C_s1 * δ * S1 + C_s2 * S2 + (C₃ / 2) * S3 :=
    mul_le_of_le_one_left herr_nn hratio_le1
  have hkE_lower : (1 - δ / 4) * H + (c_cls / 4) * sum_A + K_tilde -
      (3 / 2 : ℝ) * C_s1 * δ * S1 - 2 * C_s2 * S2 - (C₃ / 2) * S3 ≤ kE := by
    have hexp : ((1 - δ') / (1 + (3 / 2 : ℝ) * δ')) *
        ((1 - C_cut * δ') * H + (c_cls / 2) * sum_A -
          ((3 / 2 : ℝ) * C_s1 * δ * S1 + C_s2 * S2 + (C₃ / 2) * S3)) =
        ((1 - δ') / (1 + (3 / 2 : ℝ) * δ')) * (1 - C_cut * δ') * H +
        ((1 - δ') / (1 + (3 / 2 : ℝ) * δ')) * ((c_cls / 2) * sum_A) -
        ((1 - δ') / (1 + (3 / 2 : ℝ) * δ')) *
          ((3 / 2 : ℝ) * C_s1 * δ * S1 + C_s2 * S2 + (C₃ / 2) * S3) := by ring
    linarith [hcut_k, hK_lower, hexp, hH_term, hA_term, herr_term]
  have hstep5 := step5_alpha_excess_split hα hδ0.le hq hHq (κ_R := κ_R) (n := n_E) (A := A_vol)
  have hδA : 0 ≤ δ * A_vol := mul_nonneg hδ0.le hA
  have hδkn : δ * (κ_R * n_E) ≤ δ * (C_s1 * S1) := mul_le_mul_of_nonneg_left hkn hδ0.le
  have hC3S3 : 0 ≤ (C₃ / 2) * S3 := by positivity
  have hCs1S1 : 0 ≤ (1 / 2 : ℝ) * C_s1 * δ * S1 := by positivity
  linarith [hGE, hkE_lower, hstep5, hδA, hδkn, hC3S3, hCs1S1]

end SquareTJ.Reduction2D
