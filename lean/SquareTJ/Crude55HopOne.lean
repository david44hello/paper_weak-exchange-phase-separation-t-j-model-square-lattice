-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Crude55Rho
import all WeakExchange.SpinWallsSurface
import Mathlib

/-!
# Lemma 5.4 for fixed background holes (`SquareTJ.Crude55HopOne`)

The three parts of the paper: the hop, the direction of the window, and the error of the amplitude
before the hop, on an arbitrary finite set of sites with arbitrary weights of the cells.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Crude55

open HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory WeakExchange WeakExchange.Wall
open scoped BigOperators Matrix ComplexConjugate

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- The left side of Lemma 5.4 for one label. -/
def hopErrVec (cell : V → ι) (ext : Finset ι) (Y : Finset V) (x y : V) (i₀ : ↥ext)
    (w : ↥ext → ℝ) (Ψ Φ : Cfg V → ℂ) (ω : ExtLabel V ext) (τ : Cfg V) : ℂ :=
  let N := winN w (fun i => dirVec (ω i).1)
  let ξ := canonicalDirSpinor N
  ((textureCutoff ‖N‖ : ℝ) : ℂ) * comp (dirVec (ω i₀).1) ξ * partAmpl cell ext (insert y Y) ω Φ τ -
    tensorSpinAt x ξ (partAmpl cell ext (insert x Y) ω Ψ) τ

lemma canonical_unit (N : BlochDir) : nsqv (canonicalDirSpinor N) = 1 := by
  have h := canonicalDirSpinor_unit N
  rw [Fin.sum_univ_two] at h
  exact h

lemma canonical_ip (N : BlochDir) : ip (canonicalDirSpinor N) (canonicalDirSpinor N) = 1 := by
  have h2 : ip (canonicalDirSpinor N) (canonicalDirSpinor N) =
      ((∑ i : Fin 2, ‖canonicalDirSpinor N i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
      Complex.conj_mul']
    push_cast
    ring
  rw [h2, canonicalDirSpinor_unit, Complex.ofReal_one]

lemma cutoff_comp_le (N : BlochDir) (z : Dir) :
    ‖((textureCutoff ‖N‖ : ℝ) : ℂ) * comp (dirVec z) (canonicalDirSpinor N)‖ ^ 2 ≤ 1 := by
  have hθ : ‖((textureCutoff ‖N‖ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (textureCutoff_nonneg _)]
    exact textureCutoff_le_one _
  have hc := (comp_sq_le (dirVec z) (canonicalDirSpinor N) (dirVec_unit z)).trans
    (canonical_unit N).le
  rw [norm_mul, mul_pow]
  exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hθ)).trans hc

/-- The error of the hop, multiplied with the window spinor. -/
lemma tensor_rho (x : V) (χ ξ : Fin 2 → ℂ) (hξ : nsqv ξ = 1) (Φ f : Cfg V → ℂ) :
    ∑ τ : Cfg V, ‖ξ (τ x) * (comp χ (atSite x Φ τ) - f (Function.update τ x 0))‖ ^ 2 =
      rhoSq x χ Φ f := by
  rw [sum_site_split x fun τ =>
    ‖ξ (τ x) * (comp χ (atSite x Φ τ) - f (Function.update τ x 0))‖ ^ 2]
  unfold rhoSq
  refine Finset.sum_congr rfl fun τ _ => ?_
  split_ifs with hτ
  · have hup : ∀ j : Fin 2, atSite x Φ (Function.update τ x j) = atSite x Φ τ := by
      intro j
      funext k
      unfold atSite
      rw [Function.update_idem]
    have h0 : Function.update τ x 0 = τ := by rw [← hτ, Function.update_eq_self]
    simp only [hup, Function.update_self, Function.update_idem, h0, norm_mul, mul_pow]
    rw [← add_mul]
    change nsqv ξ * _ = _
    rw [hξ, one_mul]
  · rfl

/-- The three parts for one label. -/
lemma hopErrVec_le (cell : V → ι) (ext : Finset ι) (Y : Finset V) (x y : V) (i₀ : ↥ext)
    {w : ↥ext → ℝ} (hw1 : ∑ i, w i = 1) (Ψ Φ : Cfg V → ℂ) (ω : ExtLabel V ext) :
    sqn (hopErrVec cell ext Y x y i₀ w Ψ Φ ω) ≤
      3 * sqn (partAmpl cell ext (insert y Y) ω (hopFromTo Ψ Φ x y)) +
        384 * labelE x w (fun i => dirVec (ω i).1)
          (partAmpl cell ext (insert y Y) ω (fun σ => Ψ (swapCfg x y σ))) +
        3 * rhoSq x (dirVec (ω i₀).1)
          (partAmpl cell ext (insert y Y) ω (fun σ => Ψ (swapCfg x y σ)))
          (partAmpl cell ext (insert x Y) ω Ψ) := by
  set N := winN w (fun i => dirVec (ω i).1) with hNdef
  set ξ := canonicalDirSpinor N with hξdef
  set χ := dirVec (ω i₀).1
  set c : ℂ := ((textureCutoff ‖N‖ : ℝ) : ℂ) * comp χ ξ with hc
  set H := partAmpl cell ext (insert y Y) ω (hopFromTo Ψ Φ x y)
  set Φ' := partAmpl cell ext (insert y Y) ω (fun σ => Ψ (swapCfg x y σ))
  set f := partAmpl cell ext (insert x Y) ω Ψ
  have hsplit : ∀ τ, hopErrVec cell ext Y x y i₀ w Ψ Φ ω τ =
      c * H τ + (c * Φ' τ - ξ (τ x) * comp χ (atSite x Φ' τ)) +
        ξ (τ x) * (comp χ (atSite x Φ' τ) - f (Function.update τ x 0)) := by
    intro τ
    have h1 : H τ = partAmpl cell ext (insert y Y) ω Φ τ - Φ' τ :=
      congrFun (partAmpl_sub cell ext (insert y Y) ω Φ (fun σ => Ψ (swapCfg x y σ))) τ
    rw [h1]
    change c * partAmpl cell ext (insert y Y) ω Φ τ - ξ (τ x) * f (Function.update τ x 0) = _
    ring
  have h3 : ∀ a b d : ℂ, ‖a + b + d‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖d‖ ^ 2 := by
    intro a b d
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add₃_le (a := a) (b := b) (c := d)) 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖d‖), sq_nonneg (‖b‖ - ‖d‖)]
  have hA : ∑ τ, ‖c * H τ‖ ^ 2 ≤ sqn H := by
    unfold sqn
    refine Finset.sum_le_sum fun τ _ => ?_
    rw [norm_mul, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (cutoff_comp_le N (ω i₀).1)
  have hB : ∑ τ, ‖c * Φ' τ - ξ (τ x) * comp χ (atSite x Φ' τ)‖ ^ 2 ≤
      128 * labelE x w (fun i => dirVec (ω i).1) Φ' :=
    labelE_ge x hw1 (fun i => dirVec_unit _) χ (dirVec_unit _) Φ'
  have hC := tensor_rho x χ ξ (canonical_unit N) Φ' f
  calc sqn (hopErrVec cell ext Y x y i₀ w Ψ Φ ω)
      ≤ ∑ τ, (3 * ‖c * H τ‖ ^ 2 + 3 * ‖c * Φ' τ - ξ (τ x) * comp χ (atSite x Φ' τ)‖ ^ 2 +
          3 * ‖ξ (τ x) * (comp χ (atSite x Φ' τ) - f (Function.update τ x 0))‖ ^ 2) := by
        unfold sqn
        refine Finset.sum_le_sum fun τ _ => ?_
        rw [hsplit]
        exact h3 _ _ _
    _ = 3 * ∑ τ, ‖c * H τ‖ ^ 2 + 3 * ∑ τ, ‖c * Φ' τ - ξ (τ x) * comp χ (atSite x Φ' τ)‖ ^ 2 +
          3 * rhoSq x χ Φ' f := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum, hC]
    _ ≤ _ := by linarith

/-- **Lemma 5.4 for fixed background holes**, if the cell of `y` has enough spins. -/
theorem hop_one (cell : V → ι) (ext : Finset ι) (Y : Finset V) {x y : V}
    (hxI : cell x ∉ ext) (hyE : cell y ∈ ext) (hyY : y ∉ Y) (Ψ Φ : Cfg V → ℂ)
    (hΨ : Dummy (insert x Y) Ψ) {w : ↥ext → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {W₀ m : ℝ} (hW : ∀ i, w i ≤ W₀) (hm : 16 ≤ m) (G : Finset ↥ext)
    (hG : ∀ i ∈ G, m ≤ ((cellSites cell (insert y Y) i.1).card : ℝ))
    (hG₀ : (⟨cell y, hyE⟩ : ↥ext) ∈ G) :
    ∫ ω : ExtLabel V ext, sqn (hopErrVec cell ext Y x y ⟨cell y, hyE⟩ w Ψ Φ ω)
        ∂extLabelMeasure V ext ≤
      3 * sqn (hopFromTo Ψ Φ x y) +
        384 * ((W₀ * (3 / m) + (3 / m) ^ 2 / 2 + 4 * ∑ i, w i * (if i ∈ G then 0 else 1)) * sqn Ψ +
          2000 / m * ∑ i ∈ G, w i * siteSing (cellSites cell (insert y Y) i.1) y Ψ) +
        3 * (100 / m ^ 2 * sqn Ψ +
          2000 / m * siteSing (cellSites cell (insert y Y) (cell y)) y Ψ) := by
  set i₀ : ↥ext := ⟨cell y, hyE⟩
  set Ψ' : Cfg V → ℂ := fun σ => Ψ (swapCfg x y σ)
  have hm1 : 1 ≤ m := by linarith
  have hcard := hG i₀ hG₀
  have hA16 : 16 ≤ (cellSites cell (insert y Y) (cell y)).card := by
    exact_mod_cast hm.trans hcard
  obtain ⟨hiL, hbL⟩ := labelE_mean cell ext (insert y Y) hxI hw hw1 hW hm1 G hG Ψ'
  obtain ⟨hiR, hbR⟩ := rho_mean cell ext Y hxI hyE hyY Ψ hΨ hA16
  obtain ⟨hiH, heH⟩ := integral_sqn_partAmpl cell ext (insert y Y) (hopFromTo Ψ Φ x y)
  have hN : sqn Ψ' = sqn Ψ := sqn_swapCfg Ψ x y
  have hsing : ∀ i : ↥ext, siteSing (cellSites cell (insert y Y) i.1) x Ψ' =
      siteSing (cellSites cell (insert y Y) i.1) y Ψ := by
    intro i
    unfold siteSing
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp1 := (Finset.mem_filter.mp hp).2
    have hpx : x ≠ p := fun h => hxI (h ▸ hp1.1 ▸ i.2)
    have hpy : y ≠ p := fun h => hp1.2 (h ▸ Finset.mem_insert_self y Y)
    unfold HubbardDoping.Spin.pairE
    simp only [← Finset.sum_div]
    congr 1
    rw [← sum_swapCfg' x y (fun τ => ‖Ψ τ - Ψ (swapCfg y p τ)‖ ^ 2)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hcomm : swapCfg x y (swapCfg x p τ) = swapCfg y p (swapCfg x y τ) := by
      funext z
      simp only [swapCfg, Function.comp_apply]
      congr 1
      simp only [Equiv.swap_apply_def]
      split_ifs <;> simp_all
    rw [show Ψ' (swapCfg x p τ) = Ψ (swapCfg x y (swapCfg x p τ)) from rfl, hcomm]
  have hdom : Integrable (fun ω : ExtLabel V ext =>
      3 * sqn (partAmpl cell ext (insert y Y) ω (hopFromTo Ψ Φ x y)) +
        384 * labelE x w (fun i => dirVec (ω i).1) (partAmpl cell ext (insert y Y) ω Ψ') +
        3 * rhoSq x (dirVec (ω i₀).1) (partAmpl cell ext (insert y Y) ω Ψ')
          (partAmpl cell ext (insert x Y) ω Ψ)) (extLabelMeasure V ext) :=
    ((hiH.const_mul 3).add (hiL.const_mul 384)).add (hiR.const_mul 3)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => sqn_nn _) hdom
    (Filter.Eventually.of_forall fun ω => hopErrVec_le cell ext Y x y i₀ hw1 Ψ Φ ω)).trans ?_
  have heq : ∫ ω : ExtLabel V ext,
      (3 * sqn (partAmpl cell ext (insert y Y) ω (hopFromTo Ψ Φ x y)) +
        384 * labelE x w (fun i => dirVec (ω i).1) (partAmpl cell ext (insert y Y) ω Ψ') +
        3 * rhoSq x (dirVec (ω i₀).1) (partAmpl cell ext (insert y Y) ω Ψ')
          (partAmpl cell ext (insert x Y) ω Ψ)) ∂extLabelMeasure V ext = _ :=
    (integral_add ((hiH.const_mul 3).add (hiL.const_mul 384)) (hiR.const_mul 3)).trans
      (congrArg₂ (· + ·) ((integral_add (hiH.const_mul 3) (hiL.const_mul 384)).trans
        (congrArg₂ (· + ·) (integral_const_mul _ _) (integral_const_mul _ _)))
        (integral_const_mul _ _))
  rw [heq, heH]
  rw [hN] at hbL
  simp_rw [hsing] at hbL
  have hm0 : 0 < m := by linarith
  have h1 : 100 / ((cellSites cell (insert y Y) (cell y)).card : ℝ) ^ 2 * sqn Ψ ≤
      100 / m ^ 2 * sqn Ψ :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ hm0.le hcard 2)) (sqn_nn Ψ)
  have h2 : 2000 / ((cellSites cell (insert y Y) (cell y)).card : ℝ) *
      siteSing (cellSites cell (insert y Y) (cell y)) y Ψ ≤
      2000 / m * siteSing (cellSites cell (insert y Y) (cell y)) y Ψ :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hm0 hcard)
      (siteSing_nonneg _ _ _)
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbL (by norm_num)))
    (mul_le_mul_of_nonneg_left (hbR.trans (add_le_add h1 h2)) (by norm_num))

/-- The simple bound, used if there is another hole nearby. -/
theorem hop_crude (cell : V → ι) (ext : Finset ι) (Y : Finset V) {x y : V} (i₀ : ↥ext)
    (w : ↥ext → ℝ) (Ψ Φ : Cfg V → ℂ) (hxI : cell x ∉ ext)
    (hΨ : Dummy (insert x Y) Ψ) :
    ∫ ω : ExtLabel V ext, sqn (hopErrVec cell ext Y x y i₀ w Ψ Φ ω) ∂extLabelMeasure V ext ≤
      4 * sqn (hopFromTo Ψ Φ x y) + 6 * sqn Ψ := by
  obtain ⟨hiP, heP⟩ := integral_sqn_partAmpl cell ext (insert y Y) Φ
  obtain ⟨hiQ, heQ⟩ := integral_sqn_partAmpl cell ext (insert x Y) Ψ
  have hpt : ∀ ω : ExtLabel V ext, sqn (hopErrVec cell ext Y x y i₀ w Ψ Φ ω) ≤
      2 * sqn (partAmpl cell ext (insert y Y) ω Φ) +
        2 * sqn (partAmpl cell ext (insert x Y) ω Ψ) := by
    intro ω
    set N := winN w (fun i => dirVec (ω i).1)
    have hdummy : ∀ τ : Cfg V, τ x ≠ 0 → partAmpl cell ext (insert x Y) ω Ψ τ = 0 :=
      fun τ hne => dummy_partAmpl hΨ τ
        ⟨x, Finset.mem_union_right _ (Finset.mem_insert_self x Y), hne⟩
    have hten : sqn (tensorSpinAt x (canonicalDirSpinor N)
        (partAmpl cell ext (insert x Y) ω Ψ)) = sqn (partAmpl cell ext (insert x Y) ω Ψ) :=
      sqn_tensorSpinAt x _ (canonicalDirSpinor_unit N) _ hdummy
    have h1 := sqn_sub_le (fun τ => ((textureCutoff ‖N‖ : ℝ) : ℂ) *
      comp (dirVec (ω i₀).1) (canonicalDirSpinor N) * partAmpl cell ext (insert y Y) ω Φ τ)
      (tensorSpinAt x (canonicalDirSpinor N) (partAmpl cell ext (insert x Y) ω Ψ))
    rw [hten] at h1
    have h2 : sqn (fun τ => ((textureCutoff ‖N‖ : ℝ) : ℂ) *
        comp (dirVec (ω i₀).1) (canonicalDirSpinor N) * partAmpl cell ext (insert y Y) ω Φ τ) ≤
        sqn (partAmpl cell ext (insert y Y) ω Φ) := by
      unfold sqn
      refine Finset.sum_le_sum fun τ _ => ?_
      rw [norm_mul, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (cutoff_comp_le N (ω i₀).1)
    exact h1.trans (by linarith)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => sqn_nn _)
    ((hiP.const_mul 2).add (hiQ.const_mul 2)) (Filter.Eventually.of_forall hpt)).trans ?_
  have heq : ∫ ω : ExtLabel V ext, (2 * sqn (partAmpl cell ext (insert y Y) ω Φ) +
        2 * sqn (partAmpl cell ext (insert x Y) ω Ψ)) ∂extLabelMeasure V ext =
      2 * sqn Φ + 2 * sqn Ψ := by
    rw [integral_add (hiP.const_mul 2) (hiQ.const_mul 2), integral_const_mul, integral_const_mul,
      heP, heQ]
  refine heq.le.trans ?_
  have hΦ : sqn Φ ≤ 2 * sqn (hopFromTo Ψ Φ x y) + 2 * sqn Ψ := by
    have h1 := sqn_add_le (hopFromTo Ψ Φ x y) (fun σ => Ψ (swapCfg x y σ))
    have h2 : (fun σ => hopFromTo Ψ Φ x y σ + Ψ (swapCfg x y σ)) = Φ := by
      funext σ
      unfold hopFromTo
      ring
    rw [h2, sqn_swapCfg] at h1
    linarith
  linarith

end SquareTJ.Crude55
