-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Crude55Point
import Mathlib

/-!
# The mean of the pointwise bound of Lemma 5.4 (`SquareTJ.Crude55Mean`)
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Crude55

open HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory WeakExchange WeakExchange.Wall
open scoped BigOperators Matrix ComplexConjugate

section Pairs
variable {V : Type} [Fintype V] [DecidableEq V]

lemma sum_swapCfg (p q : V) (F : Cfg V → ℝ) : ∑ τ, F (swapCfg p q τ) = ∑ τ, F τ :=
  Fintype.sum_bijective (swapCfg p q)
    (Function.Involutive.bijective fun τ => by
      funext z
      simp [swapCfg]) _ _ fun _ => rfl

/-- A singlet on `p, q` costs at most the singlets of both sites with a third one. -/
lemma pairE_triangle {s p q : V} (hsp : s ≠ p) (hsq : s ≠ q) (hpq : p ≠ q) (Ψ : Cfg V → ℂ) :
    HubbardDoping.Spin.pairE p q Ψ ≤ 8 * HubbardDoping.Spin.pairE s p Ψ + 2 * HubbardDoping.Spin.pairE s q Ψ := by
  have hthree : ∀ τ : Cfg V,
      swapCfg s p (swapCfg s q (swapCfg s p τ)) = swapCfg p q τ := by
    intro τ
    funext z
    simp only [swapCfg, Function.comp_apply]
    congr 1
    simp only [Equiv.swap_apply_def]
    split_ifs <;> simp_all
  have hpt : ∀ τ : Cfg V, ‖Ψ τ - Ψ (swapCfg p q τ)‖ ^ 2 ≤
      4 * ‖Ψ τ - Ψ (swapCfg s p τ)‖ ^ 2 +
        2 * ‖Ψ (swapCfg s p τ) - Ψ (swapCfg s q (swapCfg s p τ))‖ ^ 2 +
        4 * ‖Ψ (swapCfg s q (swapCfg s p τ)) -
          Ψ (swapCfg s p (swapCfg s q (swapCfg s p τ)))‖ ^ 2 := by
    intro τ
    rw [hthree]
    set a := Ψ τ - Ψ (swapCfg s p τ)
    set b := Ψ (swapCfg s p τ) - Ψ (swapCfg s q (swapCfg s p τ))
    set c := Ψ (swapCfg s q (swapCfg s p τ)) - Ψ (swapCfg p q τ)
    have he : Ψ τ - Ψ (swapCfg p q τ) = a + b + c := by
      simp only [a, b, c]
      ring
    have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := norm_add₃_le
    rw [he]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (2 * ‖a‖ - ‖b‖), sq_nonneg (2 * ‖c‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖)]
  have hsum := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) => hpt τ
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum,
    sum_swapCfg s p (fun τ => ‖Ψ τ - Ψ (swapCfg s q τ)‖ ^ 2),
    sum_swapCfg s p (fun τ => ‖Ψ (swapCfg s q τ) - Ψ (swapCfg s p (swapCfg s q τ))‖ ^ 2),
    sum_swapCfg s q (fun τ => ‖Ψ τ - Ψ (swapCfg s p τ)‖ ^ 2)] at hsum
  unfold HubbardDoping.Spin.pairE
  simp only [← Finset.sum_div]
  linarith

lemma pairSum_le (A : Finset V) (s : V) (hs : s ∉ A) (Ψ : Cfg V → ℂ) :
    pairSum A Ψ ≤ 10 * (A.card : ℝ) * siteSing A s Ψ := by
  have hne : ∀ p ∈ A, s ≠ p := fun p hp h => hs (h ▸ hp)
  have h1 : ∀ p ∈ A, ∑ q ∈ A.erase p, HubbardDoping.Spin.pairE p q Ψ ≤
      8 * (A.card : ℝ) * HubbardDoping.Spin.pairE s p Ψ + 2 * siteSing A s Ψ := by
    intro p hp
    calc ∑ q ∈ A.erase p, HubbardDoping.Spin.pairE p q Ψ
        ≤ ∑ q ∈ A.erase p, (8 * HubbardDoping.Spin.pairE s p Ψ + 2 * HubbardDoping.Spin.pairE s q Ψ) :=
          Finset.sum_le_sum fun q hq => pairE_triangle (hne p hp)
            (hne q (Finset.mem_of_mem_erase hq)) (Finset.ne_of_mem_erase hq).symm Ψ
      _ ≤ ∑ q ∈ A, (8 * HubbardDoping.Spin.pairE s p Ψ + 2 * HubbardDoping.Spin.pairE s q Ψ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun q _ _ => by
            have := spinPairE_nn s p Ψ
            have := spinPairE_nn s q Ψ
            positivity
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          unfold siteSing
          ring
  unfold pairSum
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  unfold siteSing
  ring

lemma manyW_le_siteSing (A : Finset V) (s : V) (hs : s ∉ A) (Ψ : Cfg V → ℂ) {m : ℝ}
    (hm : 1 ≤ m) (hA : m ≤ (A.card : ℝ)) :
    manyW A Ψ ≤ 160 / m * siteSing A s Ψ := by
  have hA1 : 1 ≤ A.card := by exact_mod_cast hm.trans hA
  have hA0 : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA1
  have hT := siteSing_nonneg A s Ψ
  calc manyW A Ψ ≤ 16 / (A.card : ℝ) ^ 2 * pairSum A Ψ := manyW_le A Ψ hA1
    _ ≤ 16 / (A.card : ℝ) ^ 2 * (10 * (A.card : ℝ) * siteSing A s Ψ) :=
        mul_le_mul_of_nonneg_left (pairSum_le A s hs Ψ) (by positivity)
    _ = 160 / (A.card : ℝ) * siteSing A s Ψ := by
        field_simp
        ring
    _ ≤ 160 / m * siteSing A s Ψ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by linarith) hA) hT

end Pairs

section Mean
variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- **The mean over the labels of the pointwise bound.** The cells in `G` have at least `m` spins.
The other cells enter with their total weight only. -/
theorem labelE_mean (cell : V → ι) (ext : Finset ι) (X : Finset V) {s : V} (hs : cell s ∉ ext)
    {w : ↥ext → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {W₀ m : ℝ} (hW : ∀ i, w i ≤ W₀)
    (hm : 1 ≤ m) (G : Finset ↥ext) (hG : ∀ i ∈ G, m ≤ ((cellSites cell X i.1).card : ℝ))
    (Ψ : Cfg V → ℂ) :
    Integrable (fun ω : ExtLabel V ext =>
      labelE s w (fun i => dirVec (ω i).1) (partAmpl cell ext X ω Ψ)) (extLabelMeasure V ext) ∧
    ∫ ω : ExtLabel V ext, labelE s w (fun i => dirVec (ω i).1) (partAmpl cell ext X ω Ψ)
        ∂extLabelMeasure V ext ≤
      (W₀ * (3 / m) + (3 / m) ^ 2 / 2 + 4 * ∑ i, w i * (if i ∈ G then 0 else 1)) * sqn Ψ +
        2000 / m * ∑ i ∈ G, w i * siteSing (cellSites cell X i.1) s Ψ := by
  set A : ↥ext → Finset V := fun i => cellSites cell X i.1 with hAdef
  set μ := extLabelMeasure V ext
  have hsA : ∀ i, s ∉ A i := fun i h => by
    have h1 := (Finset.mem_filter.mp h).2.1
    exact hs (h1 ▸ i.2)
  have hdisj : ∀ i j : ↥ext, i ≠ j → Disjoint (A i) (A j) := fun i j hij =>
    cellSites_disjoint_of_ne cell X fun h => hij (Subtype.ext h)
  have hopp := fun i : ↥ext => opp_integral cell ext X hs i Ψ
  let t : ↥ext → ↥ext → ℝ := fun i j =>
    ∫ ω : ExtLabel V ext, angle (dirVec (ω i).1) (dirVec (ω j).1) *
      sqn (partAmpl cell ext X ω Ψ) ∂μ
  have hself : ∀ z : Dir, angle (dirVec z) (dirVec z) = 0 := fun z => by
    unfold angle
    rw [dirVec_unit z]
    norm_num
  have hang : ∀ i j : ↥ext, Integrable (fun ω : ExtLabel V ext =>
      angle (dirVec (ω i).1) (dirVec (ω j).1) * sqn (partAmpl cell ext X ω Ψ)) μ := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp_rw [hself, zero_mul]
      exact integrable_zero _ _ _
    · exact (angle_integral cell ext X hij Ψ).1
  have h1 : Integrable (fun ω : ExtLabel V ext =>
      2 * ∑ i, w i * oppW s (dirVec (ω i).1) (partAmpl cell ext X ω Ψ)) μ :=
    (integrable_finsetSum _ fun i _ => (hopp i).1.const_mul (w i)).const_mul 2
  have h2 : Integrable (fun ω : ExtLabel V ext =>
      ∑ i, ∑ j, w i * w j * (angle (dirVec (ω i).1) (dirVec (ω j).1) *
        sqn (partAmpl cell ext X ω Ψ))) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hang i j).const_mul (w i * w j)
  refine ⟨h1.sub h2, ?_⟩
  let g : ↥ext → ℝ := fun i =>
    ∫ ω : ExtLabel V ext, oppW s (dirVec (ω i).1) (partAmpl cell ext X ω Ψ) ∂μ
  have hval : ∫ ω : ExtLabel V ext, labelE s w (fun i => dirVec (ω i).1)
      (partAmpl cell ext X ω Ψ) ∂μ = 2 * ∑ i, w i * g i - ∑ i, ∑ j, w i * w j * t i j := by
    unfold labelE
    rw [integral_sub h1 h2, integral_const_mul,
      integral_finsetSum _ fun i _ => (hopp i).1.const_mul (w i),
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (hang i j).const_mul (w i * w j)]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => (hang i j).const_mul (w i * w j)]
      exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  rw [hval]
  have hN := sqn_nn Ψ
  have h3m : 0 ≤ 3 / m := by positivity
  let T : ↥ext → ℝ := fun i => if i ∈ G then 3 / m * siteSing (A i) s Ψ else 0
  let M : ↥ext → ℝ := fun i => if i ∈ G then 3 * manyW (A i) Ψ else 0
  let b : ↥ext → ℝ := fun i => if i ∈ G then 0 else 1
  have hM : ∀ i, 0 ≤ M i := fun i => by
    dsimp only [M]
    split_ifs
    · exact mul_nonneg (by norm_num) (manyW_nonneg _ _)
    · exact le_rfl
  have hb : ∀ i, 0 ≤ b i := fun i => by dsimp only [b]; split_ifs <;> norm_num
  have hcomb := combine_sum (w := w) (a := fun i => firstW (A i) Ψ) (g := g) (T := T) (M := M)
    (b := b) (t := t) (N := sqn Ψ) (W₀ := W₀) (θ := 3 / m) hw hw1 hW hN h3m
    (fun i => firstW_nonneg _ _) hM hb
    (fun i => by
      have hgi : g i = ∫ p : Label V, partNorm (insert s (A i)) (flippedVec (A i) s p) Ψ
          ∂labelMeasure V := (hopp i).2
      dsimp only [T, M, b]
      by_cases hi : i ∈ G
      · simp only [ite_eq_left hi, mul_zero, add_zero]
        have hA1 : 1 ≤ (A i).card := by exact_mod_cast hm.trans (hG i hi)
        have h3 := flipped_upper (A i) s (hsA i) hA1 Ψ
        have h4 : 3 / ((A i).card : ℝ) * siteSing (A i) s Ψ ≤ 3 / m * siteSing (A i) s Ψ :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by norm_num) (by linarith) (hG i hi))
            (siteSing_nonneg _ _ _)
        rw [hgi]
        linarith [manyW_nonneg (A i) Ψ]
      · simp only [ite_eq_right hi, mul_one, add_zero]
        obtain ⟨p1, p2, p3⟩ := product_resolution (A i) s (hsA i) Ψ
        have h5 : 0 ≤ ∫ p : Label V, partNorm (insert s (A i)) (alignVec (A i) s p) Ψ
            ∂labelMeasure V := integral_nonneg fun p => partNorm_nn _ _ _
        rw [hgi]
        linarith [firstW_nonneg (A i) Ψ])
    (fun i => by
      dsimp only [M, b]
      by_cases hi : i ∈ G
      · simp only [ite_eq_left hi, mul_zero, add_zero]
        linarith [firstW_le (A i) Ψ hm (hG i hi), manyW_nonneg (A i) Ψ]
      · simp only [ite_eq_right hi, mul_one, add_zero]
        have h3 : 0 ≤ 3 / m * sqn Ψ := by positivity
        linarith [firstW_le_sqn (A i) Ψ])
    (fun i => by
      dsimp only [t]
      simp_rw [hself, zero_mul]
      rw [integral_zero])
    (fun i j hij => by
      have hlow : 1 / 2 * (firstW (A i) Ψ + firstW (A j) Ψ - secondW (A i) (A j) Ψ) ≤ t i j := by
        refine (angle_lower (hdisj i j hij) Ψ).trans (le_of_eq ?_)
        exact (angle_integral cell ext X hij Ψ).2.symm
      have hsec : secondW (A i) (A j) Ψ ≤
          (3 / m) ^ 2 * sqn Ψ + M i + M j + sqn Ψ * b i + sqn Ψ * b j := by
        have hMi := hM i
        have hMj := hM j
        have hbi : 0 ≤ sqn Ψ * b i := mul_nonneg hN (hb i)
        have hbj : 0 ≤ sqn Ψ * b j := mul_nonneg hN (hb j)
        have h6 : 0 ≤ (3 / m) ^ 2 * sqn Ψ := by positivity
        by_cases hi : i ∈ G
        · by_cases hj : j ∈ G
          · have h7 := secondW_le (hdisj i j hij) Ψ hm (hG i hi) (hG j hj)
            have e1 : M i = 3 * manyW (A i) Ψ := ite_eq_left hi
            have e2 : M j = 3 * manyW (A j) Ψ := ite_eq_left hj
            rw [e1, e2]
            linarith [manyW_nonneg (A j) Ψ]
          · have e1 : b j = 1 := ite_eq_right hj
            rw [e1] at hbj ⊢
            linarith [secondW_le_sqn (A i) (A j) Ψ]
        · have e1 : b i = 1 := ite_eq_right hi
          rw [e1] at hbi ⊢
          linarith [secondW_le_sqn (A i) (A j) Ψ]
      linarith)
  refine hcomb.trans ?_
  have hite : ∀ F : ↥ext → ℝ, ∑ i, w i * (if i ∈ G then F i else 0) = ∑ i ∈ G, w i * F i := by
    intro F
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ G)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun i => ¬ i ∈ G) fun i hi => by
      rw [ite_eq_right (Finset.mem_filter.mp hi).2, mul_zero], add_zero]
    have hfil : (Finset.univ.filter fun i => i ∈ G) = G := by ext i; simp
    rw [hfil]
    exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left hi]
  set S := ∑ i ∈ G, w i * siteSing (A i) s Ψ
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (siteSing_nonneg _ _ _)
  have hTsum : ∑ i, w i * T i = 3 / m * S := by
    rw [hite (fun i => 3 / m * siteSing (A i) s Ψ), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hMsum : ∑ i, w i * M i ≤ 480 / m * S := by
    rw [hite (fun i => 3 * manyW (A i) Ψ), Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have h8 := manyW_le_siteSing (A i) s (hsA i) Ψ hm (hG i hi)
    calc w i * (3 * manyW (A i) Ψ) ≤ w i * (3 * (160 / m * siteSing (A i) s Ψ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (hw i)
      _ = 480 / m * (w i * siteSing (A i) s Ψ) := by ring
  rw [hTsum]
  have h9 : 2 * (3 / m * S) + 4 * (480 / m * S) ≤ 2000 / m * S := by
    have h10 : 2 * (3 / m * S) + 4 * (480 / m * S) = 1926 / m * S := by ring
    rw [h10]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (by linarith)) hS
  change _ ≤ (W₀ * (3 / m) + (3 / m) ^ 2 / 2 + 4 * ∑ i, w i * b i) * sqn Ψ + 2000 / m * S
  nlinarith

end Mean

end SquareTJ.Crude55
