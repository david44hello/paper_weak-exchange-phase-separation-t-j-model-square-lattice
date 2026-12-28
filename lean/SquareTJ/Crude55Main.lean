-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Crude55Reduce
import Mathlib

/-!
# Proposition 5.5 from its lemmas (`SquareTJ.Crude55Main`)

`prop_5_5_physical_of_lemmas_and_theorem_3_1` proves `Prop_5_5_Physical α c₀` from Lemma 5.1
(`AngleBound`), Lemma 5.3 (`GradBound`), Lemma 5.4 (`HopBound`), Proposition 4.1 (`SingletBound`)
and Theorem 3.1 (`Theorem_3_1_Physical α`).
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Crude55

open Filter Topology MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

/-- The sum of the three terms, for fixed parameters. -/
lemma three_terms {CG CA CII ζ εG εA εH s K n Dp gi ga gii giii : ℝ}
    (hCG : 0 ≤ CG) (hCA : 0 ≤ CA) (hCII : 0 ≤ CII) (hζ : 0 ≤ ζ) (hεG : 0 ≤ εG) (hεA : 0 ≤ εA)
    (hεH : 0 ≤ εH) (hs : 0 < s) (hK : 0 ≤ K) (hn : 0 ≤ n) (hDp : 0 ≤ Dp)
    (hg : gi ≤ CG / s * ((ζ + εG) * (K + n))) (ha : ga ≤ CA / s * ((ζ + εA) * (K + n)))
    (h2 : gii ≤ CII / s * ((ζ + εH) * (K + n) + Dp)) (h3 : giii ≤ 2500 / s * (ζ * n)) :
    2 * gi + 648 * ga + gii + giii ≤
      (2 * CG + 648 * CA + CII + 2500) / s * ((ζ + (εG + εA + εH)) * (K + n) + Dp) := by
  obtain ⟨B, hBdef⟩ : ∃ B, B = (ζ + (εG + εA + εH)) * (K + n) := ⟨_, rfl⟩
  have hKn : 0 ≤ K + n := by linarith
  have hB : 0 ≤ B := by rw [hBdef]; positivity
  have h1 : (ζ + εG) * (K + n) ≤ B := by
    rw [hBdef]; exact mul_le_mul_of_nonneg_right (by linarith) hKn
  have h4 : (ζ + εA) * (K + n) ≤ B := by
    rw [hBdef]; exact mul_le_mul_of_nonneg_right (by linarith) hKn
  have h5 : (ζ + εH) * (K + n) ≤ B := by
    rw [hBdef]; exact mul_le_mul_of_nonneg_right (by linarith) hKn
  have h6 : ζ * n ≤ B := by
    rw [hBdef]; exact mul_le_mul (by linarith) (by linarith) hn (by positivity)
  have hg' := hg.trans (mul_le_mul_of_nonneg_left (h1.trans (le_add_of_nonneg_right hDp))
    (show 0 ≤ CG / s by positivity))
  have ha' := ha.trans (mul_le_mul_of_nonneg_left (h4.trans (le_add_of_nonneg_right hDp))
    (show 0 ≤ CA / s by positivity))
  have h2' := h2.trans (mul_le_mul_of_nonneg_left (add_le_add h5 (le_refl Dp))
    (show 0 ≤ CII / s by positivity))
  have h3' := h3.trans (mul_le_mul_of_nonneg_left (h6.trans (le_add_of_nonneg_right hDp))
    (show 0 ≤ 2500 / s by positivity))
  rw [← hBdef]
  have hexp : (2 * CG + 648 * CA + CII + 2500) / s * (B + Dp) =
      2 * (CG / s * (B + Dp)) + 648 * (CA / s * (B + Dp)) + CII / s * (B + Dp) +
        2500 / s * (B + Dp) := by ring
  rw [hexp]
  linarith

/-- **Proposition 5.5** from the bounds for its three terms. -/
theorem prop_5_5_physical_of_terms {α c₀ : ℝ} (hG : GradBound) (hA : AngleBound)
    (hII : α < 1 / (Real.pi - 1) → TermIIBound α) : Prop_5_5_Physical α c₀ := by
  intro hα hc₀ hc₀1
  obtain ⟨ςG, hςG0, hςG4, hG⟩ := hG
  obtain ⟨ςA, hςA0, hςA4, hA⟩ := hA
  obtain ⟨CII, hCII, hII⟩ := hII hα
  set ς := min ςG ςA
  have hς0 : 0 < ς := lt_min hςG0 hςA0
  have hς4 : ς ≤ 1 / 4 := (min_le_left _ _).trans hςG4
  obtain ⟨CG, hCG, hG⟩ := hG ς hς0 (min_le_left _ _)
  obtain ⟨CA, hCA, hA⟩ := hA ς hς0 (min_le_right _ _)
  refine ⟨ς, 2 * CG + 648 * CA + CII + 2500, hς0, hς4, by positivity, ?_⟩
  intro w hw ζ n₀ hn₀ hn₀ζ
  have hw0 : 0 < w := by linarith
  have hζ : 0 < ζ := div_pos hc₀ hw0
  have hζ1 : ζ ≤ 1 / 100 := (div_le_self hc₀.le hw).trans hc₀1
  obtain ⟨εG, hεG0, hεG, hG⟩ := hG ζ hζ hζ1
  obtain ⟨εA, hεA0, hεA, hA⟩ := hA ζ hζ hζ1
  have hII := hII ς hς0 hς4 ζ hζ hζ1 n₀ hn₀ζ
  refine ⟨fun R => εG R + εA R + |hopErr R|, fun R => by
    have h1 := hεG0 R
    have h2 := hεA0 R
    positivity, by simpa using (hεG.add hεA).add tendsto_hopErr.abs, ?_⟩
  filter_upwards [hG, hA, hII, eventually_ge_atTop (1 : ℝ), small_le_window hζ (by linarith),
    windowSide_small hζ 8] with R hGR hAR hIIR hR1 hlϱ hϱR
  intro l l₁ s₀ q kc hq hqR hkc W hWn hWs hWα hWδ L _ hLeven hqL hkcL h31p p p₁ _ _ hp hp₁ O hO
    Q hQ f s₁
  obtain ⟨S_O, hSO, rfl⟩ := hO
  have hl₁ : l₁ = 20 * windowSide ζ R := largeCellSide2D_eq R c₀ w
  rw [hl₁] at hp₁ ⊢
  have hR0 : 0 < R := by linarith
  have hq0 : 0 < q := by omega
  have hqq : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  have hs₁ : 0 < s₁ := by positivity
  have hinv : (100 : ℝ) ≤ ζ⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hζ]
    linarith
  have hqR100 : 100 * R ≤ (q : ℝ) := (le_div_iff₀ hR0).mp (hinv.trans hqR)
  have hlq : 8 * l ≤ q := by
    have h1 : (l : ℝ) ≤ (windowSide ζ R : ℝ) := by exact_mod_cast hlϱ
    have h2 : ((8 * l : ℕ) : ℝ) ≤ (q : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  set π := section8JointLaw2D (L := L) hq p l
  set K := kinetic .d2 (Absorb.fiveCube .d2 L q Q) f
  set n := occupation .d2 (Absorb.fiveCube .d2 L q Q) f
  have hK0 : 0 ≤ K := Crude.kinetic_nonneg .d2 _ f
  have hn0 : 0 ≤ n := Crude.occupation_nonneg .d2 _ f
  have hg := hGR q kc hq hqR hkc.1 hkc.2 L p hqL hkcL hp S_O hSO Q hQ f
  have ha := hAR q kc hq hqR hkc.1 hkc.2 L p hqL hkcL hp S_O hSO Q hQ f
  have h2 := hIIR s₀ q kc hq hqR W hWn hWs hWα hWδ L hLeven hqL hkcL h31p p p₁ hp hp₁ S_O hSO Q
    hQ f
  have h3 := term_iii_mean_le hq hp hqL hlq hSO (cube q Q) f hζ.le hR0 (by nlinarith)
  have hocc : occupation .d2 (cube q Q) f ≤ n := by
    refine Crude.occupation_mono ?_ f
    exact ((Crude.self_subset_thicken (r := (q : ℝ)) hqq.le (cube q Q)).trans
      (Crude.thicken_cube_subset_enlarged hq0 hqL hQ le_rfl)).trans
        (Absorb.enlarged_subset_fiveCube hq0 hqL hQ)
  set gi := π.mean (fun s => gradSum ς ζ R kc s.2 (surf p l (S_O.biUnion (cube q)) s) (cube q Q) f)
  set ga := π.mean (fun s => angleSum ς ζ R kc s.2 (surf p l (S_O.biUnion (cube q)) s) (cube q Q) f)
  set gii := π.mean (fun s => crudeQ2D_ii ς ζ R kc s.2 (surf p l (S_O.biUnion (cube q)) s)
    (cube q Q) f)
  set giii := π.mean (fun s => crudeQ2D_iii ζ R (surf p l (S_O.biUnion (cube q)) s) (cube q Q) f)
  have hR2 : (0 : ℝ) < R ^ 2 := by positivity
  have hRK : R ^ 2 * (K + n / R ^ 2) = R ^ 2 * K + n := by field_simp
  have hg' : R ^ 2 * gi ≤ CG / s₁ * ((ζ + εG R) * (R ^ 2 * K + n)) := by
    rw [← hRK]
    exact (mul_le_mul_of_nonneg_left hg hR2.le).trans (le_of_eq (by ring))
  have ha' : R ^ 2 * ga ≤ CA / s₁ * ((ζ + εA R) * (R ^ 2 * K + n)) := by
    rw [← hRK]
    exact (mul_le_mul_of_nonneg_left ha hR2.le).trans (le_of_eq (by ring))
  have h3' : R ^ 2 * giii ≤ 2500 / s₁ * (ζ * n) := by
    have h4 := mul_le_mul_of_nonneg_left hocc (show 0 ≤ 2500 / s₁ * ζ by positivity)
    refine (mul_le_mul_of_nonneg_left h3 hR2.le).trans (le_trans (le_of_eq ?_) (h4.trans
      (le_of_eq (by ring))))
    change R ^ 2 * _ = 2500 / ((q : ℝ) / R) * ζ * _
    field_simp
  have h2' : R ^ 2 * gii ≤ CII / s₁ * ((ζ + |hopErr R|) * (R ^ 2 * K + n) +
      ζ⁻¹ * D_pos_phys p₁ (20 * windowSide ζ R) q W R f Q) := by
    rw [abs_of_nonneg (hopErr_nonneg hR0.le)]
    exact h2
  have hD := D_pos_phys_nonneg p₁ (20 * windowSide ζ R) q W R f Q
  have hfin := three_terms hCG.le hCA.le hCII.le hζ.le (hεG0 R) (hεA0 R) (abs_nonneg (hopErr R))
    hs₁ (show 0 ≤ R ^ 2 * K by positivity) hn0
    (show 0 ≤ ζ⁻¹ * D_pos_phys p₁ (20 * windowSide ζ R) q W R f Q by positivity) hg' ha' h2' h3'
  refine le_trans ?_ hfin
  have hpt : ∀ s : Draw L q p l,
      R ^ 2 * crudeQ2D ς ζ R kc s.2 (surf p l (S_O.biUnion (cube q)) s) (cube q Q) f ≤
        R ^ 2 * ((2 * gradSum ς ζ R kc s.2 (surf p l (S_O.biUnion (cube q)) s) (cube q Q) f +
          648 * angleSum ς ζ R kc s.2 (surf p l (S_O.biUnion (cube q)) s) (cube q Q) f) +
          crudeQ2D_ii ς ζ R kc s.2 (surf p l (S_O.biUnion (cube q)) s) (cube q Q) f +
          crudeQ2D_iii ζ R (surf p l (S_O.biUnion (cube q)) s) (cube q Q) f) := by
    intro s
    refine mul_le_mul_of_nonneg_left ?_ hR2.le
    unfold crudeQ2D
    exact add_le_add (add_le_add (crudeQ2D_i_le s.2 _ hkcL ζ R (cube q Q) f) le_rfl) le_rfl
  refine (π.mean_le fun s _ => hpt s).trans (le_of_eq ?_)
  rw [π.mean_scale, π.mean_add, π.mean_add, π.mean_add, π.mean_scale, π.mean_scale]
  ring

/-- **Proposition 5.5 (`h:prop:crude2`)** from Lemmas 5.1, 5.3, 5.4, Proposition 4.1 and
Theorem 3.1. -/
theorem prop_5_5_physical_of_lemmas_and_theorem_3_1 {α c₀ : ℝ} (hA : AngleBound)
    (hG : GradBound) (hH : HopBound) (hS : SingletBound) (h31 : Theorem_3_1_Physical α) :
    Prop_5_5_Physical α c₀ :=
  prop_5_5_physical_of_terms hG hA fun hα => termIIBound_of_lemmas_and_theorem_3_1 hα hH hS h31

/-- **Proposition 5.5** from Lemmas 5.1, 5.3, 5.4, Proposition 4.1 and Theorem 3.1 with any
coefficient `a₃₁ > 0`. -/
theorem prop_5_5_physical_of_lemmas_and_theorem_3_1_coeff {α a₃₁ c₀ : ℝ} (hA : AngleBound)
    (hG : GradBound) (hH : HopBound) (hS : SingletBound) (ha₃₁ : 0 < a₃₁)
    (h31 : Theorem_3_1_Coeff α a₃₁) : Prop_5_5_Physical α c₀ :=
  prop_5_5_physical_of_terms hG hA fun _ =>
    termIIBound_of_lemmas_and_theorem_3_1_coeff hH hS ha₃₁ h31

end SquareTJ.Crude55
