-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Crude55Flip
public import WeakExchange.SpinWallsSurface
import all HubbardDoping.Body.Labels
import all WeakExchange.TextureSpin
import Mathlib

/-!
# The mean over the labels of the window direction (`SquareTJ.Crude55Labels`)

For weights `w` with the sum one on the exterior cells and a spin at `s` outside of these cells,
`2 ∑ w_i g_i - ∑ w_i w_j t_ij` is the expectation of `(1 + |N|²) / 2 - N·σ_s`, where `g_i` is the
weight with the spin at `s` opposite to the direction of the cell `i` and `t_ij` is the angle of two
cells. Its mean over the labels contains no term of first order in the uncertainty of one cell.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Crude55

open HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory WeakExchange WeakExchange.Wall
open scoped BigOperators Matrix ComplexConjugate

/-! ### The cancellation of the terms of first order -/

lemma double_sum_const {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw1 : ∑ i, w i = 1) (c : ι → ℝ)
    (k : ℝ) : ∑ i, ∑ j, w i * w j * (c i + c j + k) = 2 * ∑ i, w i * c i + k := by
  have h1 : ∀ i, ∑ j, w i * w j * (c i + c j + k) =
      w i * c i + w i * (∑ j, w j * c j) + w i * k := by
    intro i
    have h2 : ∀ j, w i * w j * (c i + c j + k) =
        (w i * c i) * w j + w i * (w j * c j) + (w i * k) * w j := fun j => by ring
    simp_rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum, hw1, mul_one]
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
  ring

/-- The terms of first order in the uncertainties `a` cancel. -/
theorem combine_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {w a g T M b : ι → ℝ}
    {t : ι → ι → ℝ} {N W₀ θ : ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hW : ∀ i, w i ≤ W₀)
    (hN : 0 ≤ N) (hθ : 0 ≤ θ) (ha : ∀ i, 0 ≤ a i) (hM : ∀ i, 0 ≤ M i) (hb : ∀ i, 0 ≤ b i)
    (hg : ∀ i, g i ≤ 1 / 2 * a i + T i + M i + N * b i)
    (haθ : ∀ i, a i ≤ θ * N + M i + N * b i) (hdiag : ∀ i, 0 ≤ t i i)
    (ht : ∀ i j, i ≠ j → 1 / 2 * (a i + a j) -
      1 / 2 * (θ ^ 2 * N + M i + M j + N * b i + N * b j) ≤ t i j) :
    2 * ∑ i, w i * g i - ∑ i, ∑ j, w i * w j * t i j ≤
      (W₀ * θ + θ ^ 2 / 2) * N + 2 * ∑ i, w i * T i + 4 * ∑ i, w i * M i +
        4 * N * ∑ i, w i * b i := by
  have hw1' : ∀ i, w i ≤ 1 := fun i =>
    (Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)).trans hw1.le
  set c : ι → ℝ := fun i => 1 / 2 * a i - 1 / 2 * M i - 1 / 2 * (N * b i)
  have hpair : ∀ i j, w i * w j * (c i + c j + -(θ ^ 2 * N / 2)) -
      (if i = j then w i * w i * a i else 0) ≤ w i * w j * t i j := by
    intro i j
    have hww : 0 ≤ w i * w j := mul_nonneg (hw i) (hw j)
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      have h1 : 0 ≤ w i * w i * t i i := mul_nonneg hww (hdiag i)
      have h2 : w i * w i * (c i + c i + -(θ ^ 2 * N / 2)) ≤ w i * w i * a i := by
        refine mul_le_mul_of_nonneg_left ?_ hww
        have h3 := hM i
        have h4 : 0 ≤ N * b i := mul_nonneg hN (hb i)
        have h5 : 0 ≤ θ ^ 2 * N := by positivity
        dsimp only [c]
        linarith
      linarith
    · rw [ite_eq_right hij, sub_zero]
      refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (ht i j hij)) hww
      dsimp only [c]
      ring
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpair i j
  simp_rw [Finset.sum_sub_distrib] at hsum
  rw [double_sum_const hw1] at hsum
  have hdiagsum : ∑ i, ∑ j, (if i = j then w i * w i * a i else 0) = ∑ i, w i * w i * a i :=
    Finset.sum_congr rfl fun i _ => by simp
  rw [hdiagsum] at hsum
  have hsq : ∑ i, w i * w i * a i ≤
      W₀ * θ * N + ∑ i, w i * M i + N * ∑ i, w i * b i := by
    have h1 : ∀ i, w i * w i * a i ≤ W₀ * θ * N * w i + w i * M i + N * (w i * b i) := by
      intro i
      have h2 : w i * a i ≤ W₀ * (θ * N) + M i + N * b i := by
        have h3 := mul_le_mul_of_nonneg_left (haθ i) (hw i)
        have h4 : w i * (θ * N) ≤ W₀ * (θ * N) := mul_le_mul_of_nonneg_right (hW i) (by positivity)
        have h5 : w i * M i ≤ M i := mul_le_of_le_one_left (hM i) (hw1' i)
        have h6 : w i * (N * b i) ≤ N * b i :=
          mul_le_of_le_one_left (mul_nonneg hN (hb i)) (hw1' i)
        nlinarith
      have h7 := mul_le_mul_of_nonneg_left h2 (hw i)
      nlinarith
    refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1,
      mul_one]
  have hgsum : ∑ i, w i * g i ≤
      1 / 2 * ∑ i, w i * a i + ∑ i, w i * T i + ∑ i, w i * M i + N * ∑ i, w i * b i := by
    have h1 : ∀ i, w i * g i ≤
        1 / 2 * (w i * a i) + w i * T i + w i * M i + N * (w i * b i) := fun i => by
      have := mul_le_mul_of_nonneg_left (hg i) (hw i)
      nlinarith
    refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hc : ∑ i, w i * c i =
      1 / 2 * ∑ i, w i * a i - 1 / 2 * ∑ i, w i * M i - 1 / 2 * (N * ∑ i, w i * b i) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by dsimp only [c]; ring
  rw [hc] at hsum
  nlinarith

/-! ### Bounds for the uncertainties -/

section Weights
variable {V : Type} [Fintype V] [DecidableEq V]

lemma firstW_nonneg (A : Finset V) (Ψ : Cfg V → ℂ) : 0 ≤ firstW A Ψ :=
  Finset.sum_nonneg fun ν _ => mul_nonneg (eOf_pos A ν).le (sqn_nn _)

lemma firstW_le_sqn (A : Finset V) (Ψ : Cfg V → ℂ) : firstW A Ψ ≤ sqn Ψ := by
  rw [← sum_sqn_secPart A Ψ]
  exact Finset.sum_le_sum fun ν _ => mul_le_of_le_one_left (sqn_nn _) (eOf_le_one A ν)

lemma eOf_le_split {A : Finset V} {m : ℝ} (hm : 1 ≤ m) (hA : m ≤ (A.card : ℝ)) (ν : ℕ) :
    eOf A ν ≤ 3 / m + (if A.card < 8 * ν then 1 else 0) := by
  have hA1 : 1 ≤ A.card := by exact_mod_cast hm.trans hA
  have h3 : 0 ≤ 3 / m := by positivity
  split_ifs with h
  · linarith [eOf_le_one A ν]
  · have h1 := eOf_few hA1 (not_lt.mp h)
    have h2 : 3 / (A.card : ℝ) ≤ 3 / m := div_le_div_of_nonneg_left (by norm_num) (by linarith) hA
    linarith

lemma firstW_le (A : Finset V) (Ψ : Cfg V → ℂ) {m : ℝ} (hm : 1 ≤ m) (hA : m ≤ (A.card : ℝ)) :
    firstW A Ψ ≤ 3 / m * sqn Ψ + manyW A Ψ := by
  unfold firstW manyW
  rw [← sum_sqn_secPart A Ψ, Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ν _ => ?_
  have h := mul_le_mul_of_nonneg_right (eOf_le_split hm hA ν) (sqn_nn (secPart A ν Ψ))
  refine h.trans (le_of_eq ?_)
  split_ifs <;> ring

lemma secondW_le_sqn (A A' : Finset V) (Ψ : Cfg V → ℂ) : secondW A A' Ψ ≤ sqn Ψ := by
  calc secondW A A' Ψ ≤ ∑ ν ∈ Finset.range (A.card / 2 + 1),
        ∑ ν' ∈ Finset.range (A'.card / 2 + 1), sqn (secPart A ν (secPart A' ν' Ψ)) := by
        refine Finset.sum_le_sum fun ν _ => Finset.sum_le_sum fun ν' _ =>
          mul_le_of_le_one_left (sqn_nn _) ?_
        exact (mul_le_of_le_one_left (eOf_pos A' ν').le (eOf_le_one A ν)).trans (eOf_le_one A' ν')
    _ = sqn Ψ := by
        rw [Finset.sum_comm]
        simp_rw [sum_sqn_secPart]

lemma secondW_le {A A' : Finset V} (hd : Disjoint A A') (Ψ : Cfg V → ℂ) {m : ℝ} (hm : 1 ≤ m)
    (hA : m ≤ (A.card : ℝ)) (hA' : m ≤ (A'.card : ℝ)) :
    secondW A A' Ψ ≤ (3 / m) ^ 2 * sqn Ψ + 3 * manyW A Ψ + manyW A' Ψ := by
  have h3 : 0 ≤ 3 / m := by positivity
  have h33 : 3 / m ≤ 3 := div_le_self (by norm_num) hm
  have h1 : secondW A A' Ψ ≤ 3 / m * firstW A Ψ + manyW A' Ψ := by
    rw [← sum_first_left Ψ hd]
    have hmany : manyW A' Ψ = ∑ ν ∈ Finset.range (A.card / 2 + 1),
        ∑ ν' ∈ Finset.range (A'.card / 2 + 1),
          if A'.card < 8 * ν' then sqn (secPart A ν (secPart A' ν' Ψ)) else 0 := by
      rw [Finset.sum_comm]
      unfold manyW
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ν' _ => ?_
      split_ifs
      · rw [sum_sqn_secPart]
      · simp
    rw [hmany]
    unfold secondW
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ν _ => Finset.sum_le_sum fun ν' _ => ?_
    set S := sqn (secPart A ν (secPart A' ν' Ψ))
    have hS : 0 ≤ S := sqn_nn _
    have he := eOf_pos A ν
    have h4 := mul_le_mul_of_nonneg_left (eOf_le_split hm hA' ν') he.le
    have h5 := mul_le_mul_of_nonneg_right h4 hS
    refine h5.trans ?_
    split_ifs
    · have h6 : eOf A ν * S ≤ S := mul_le_of_le_one_left hS (eOf_le_one A ν)
      nlinarith
    · linarith
  have h2 := mul_le_mul_of_nonneg_left (firstW_le A Ψ hm hA) h3
  have h4 := mul_le_mul_of_nonneg_right h33 (manyW_nonneg A Ψ)
  nlinarith

/-- The weight of the sectors with many flipped sites is bounded by the singlets in the cell. -/
lemma manyW_le (A : Finset V) (Ψ : Cfg V → ℂ) (hA : 1 ≤ A.card) :
    manyW A Ψ ≤ 16 / (A.card : ℝ) ^ 2 * pairSum A Ψ := by
  have hA' : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA
  have hres : pairSum A Ψ = ∑ ν ∈ Finset.range (A.card / 2 + 1),
      quad (pairOpSum A * spinProj A (A.card - 2 * ν)) Ψ := by
    rw [← quad_pairOpSum_eq_pairSum, ← quad_finset_sum_op, ← Finset.mul_sum,
      (spinProj_facts A).2.2.2, mul_one]
  have hnn : ∀ ν, 0 ≤ quad (pairOpSum A * spinProj A (A.card - 2 * ν)) Ψ := fun ν =>
    quad_pairOpSum_mul_proj_nonneg ((spinProj_facts A).1 _).1 ((spinProj_facts A).1 _).2.1
      (spinProj_commute_pairOpSum_of_subset (Finset.Subset.refl A) _) Ψ
  unfold manyW
  rw [hres, Finset.mul_sum]
  refine (Finset.sum_le_sum fun ν hν => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun ν _ _ => mul_nonneg (by positivity) (hnn ν))
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hν
  have hν2 : 2 * ν ≤ A.card := by have := Finset.mem_range.mp h1; omega
  set k := A.card - 2 * ν with hk
  set a : ℝ := (k : ℝ) / 2
  have hP := (spinProj_facts A).1 k
  have heig : pairOpSum A * spinProj A k =
      (((((A.card : ℝ) / 2) * ((A.card : ℝ) / 2 + 1) - a * (a + 1) : ℝ)) : ℂ) • spinProj A k := by
    rw [pairOpSum_eq_sub_totSq A, sub_mul, smul_mul_assoc, one_mul, hP.2.2, ← sub_smul]
    congr 1
    dsimp only [a]
    push_cast
    ring
  rw [sqn_secPart, ← hk, heig, quad_real_smul_op, ← mul_assoc]
  refine le_mul_of_one_le_left (quad_proj_nonneg_op _ hP.1 hP.2.1 Ψ) ?_
  have ha : a = (A.card : ℝ) / 2 - ν := by
    dsimp only [a]
    rw [hk, Nat.cast_sub hν2]
    push_cast
    ring
  have hνr : (A.card : ℝ) / 8 ≤ (ν : ℝ) := by
    have h3 : (A.card : ℝ) < 8 * (ν : ℝ) := by exact_mod_cast h2
    linarith
  have hνh : (ν : ℝ) ≤ (A.card : ℝ) / 2 := by
    have h3 : 2 * (ν : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hν2
    linarith
  have hgap : (A.card : ℝ) ^ 2 / 16 ≤
      ((A.card : ℝ) / 2) * ((A.card : ℝ) / 2 + 1) - a * (a + 1) := by
    rw [ha]
    nlinarith
  calc (1 : ℝ) = 16 / (A.card : ℝ) ^ 2 * ((A.card : ℝ) ^ 2 / 16) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hgap (by positivity)

end Weights

/-! ### The integrals over all labels -/

section Integrals
variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
variable (cell : V → ι) (ext : Finset ι) (X : Finset V)

/-- The weight of a vector with the spin at `s` opposite to `χ`. -/
def oppW (s : V) (χ : Fin 2 → ℂ) (Φ : Cfg V → ℂ) : ℝ := partNorm {s} (fun σ => perp χ (σ s)) Φ

lemma partNorm_extend {T : Finset V} {s : V} (hs : s ∉ T) (ρ Ψ : Cfg V → ℂ) (b : Fin 2 → ℂ) :
    partNorm {s} (fun σ => b (σ s)) (partialInner T ρ Ψ) =
      partNorm (insert s T) (fun σ => ρ σ * b (σ s)) Ψ := by
  have h := partNorm_union {s} T (Finset.disjoint_singleton_left.mpr hs) ρ (fun σ => b (σ s)) Ψ
    (fun σ τ hst => by rw [hst s (Finset.mem_singleton_self s)])
  rw [Finset.insert_eq, Finset.union_comm]
  exact h.symm

lemma extProd_split (ω : ExtLabel V ext) (i : ↥ext) (σ : Cfg V) :
    extProdVec cell ext X ω σ = cellVec (cellSites cell X i.1) (ω i) σ *
      ∏ k ∈ (Finset.univ : Finset ↥ext).erase i, cellVec (cellSites cell X k.1) (ω k) σ := by
  unfold extProdVec
  change _ = (fun k : ↥ext => cellVec (cellSites cell X k.1) (ω k) σ) i * _
  generalize (fun k : ↥ext => cellVec (cellSites cell X k.1) (ω k) σ) = F
  exact (Finset.mul_prod_erase Finset.univ F (Finset.mem_univ i)).symm

lemma extSites_split (i : ↥ext) :
    extSpinSites cell ext X = cellSites cell X i.1 ∪
      ((Finset.univ : Finset ↥ext).erase i).biUnion (fun k => cellSites cell X k.1) := by
  rw [extSpinSites_eq_biUnion]
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ i), Finset.biUnion_insert]

/-- The mean of the weight with the spin at `s` opposite to the direction of one cell. -/
theorem opp_integral {s : V} (hs : cell s ∉ ext) (i : ↥ext) (Ψ : Cfg V → ℂ) :
    Integrable (fun ω => oppW s (dirVec (ω i).1) (partAmpl cell ext X ω Ψ))
      (extLabelMeasure V ext) ∧
    ∫ ω, oppW s (dirVec (ω i).1) (partAmpl cell ext X ω Ψ) ∂extLabelMeasure V ext =
      ∫ p : Label V, partNorm (insert s (cellSites cell X i.1))
        (flippedVec (cellSites cell X i.1) s p) Ψ ∂labelMeasure V := by
  set A := cellSites cell X i.1
  set S := (Finset.univ : Finset ↥ext).erase i
  have hsT : s ∉ extSpinSites cell ext X := fun h => hs (mem_extSpinSites_iff.mp h).1
  have hsk : ∀ k : ↥ext, s ∉ cellSites cell X k.1 := fun k h => by
    have h1 := (Finset.mem_filter.mp h).2.1
    exact hs (h1 ▸ k.2)
  have hbd : ∃ M : ℝ, ∀ p σ, ‖flippedVec A s p σ‖ ≤ M := by
    obtain ⟨M, hM0, hM⟩ := cellVec_bounded A
    refine ⟨M, fun p σ => ?_⟩
    unfold flippedVec
    rw [norm_mul]
    have hp : ‖perp (dirVec p.1) (σ s)‖ ≤ 1 := by
      have hsum := dirVec_norm_sq_sum p.1
      rw [Fin.sum_univ_two] at hsum
      have h01 : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
      rcases h01 (σ s) with h0 | h1
      · rw [h0]
        change ‖-conj (dirVec p.1 1)‖ ≤ 1
        rw [norm_neg, RCLike.norm_conj]
        nlinarith [norm_nonneg (dirVec p.1 1), sq_nonneg ‖dirVec p.1 0‖]
      · rw [h1]
        change ‖conj (dirVec p.1 0)‖ ≤ 1
        rw [RCLike.norm_conj]
        nlinarith [norm_nonneg (dirVec p.1 0), sq_nonneg ‖dirVec p.1 1‖]
    exact (mul_le_of_le_one_right (norm_nonneg _) hp).trans (hM p σ)
  have hdisj : ∀ k : ↥ext, k ≠ i → Disjoint (cellSites cell X k.1) (insert s A) := by
    intro k hk
    rw [Finset.disjoint_insert_right]
    exact ⟨hsk k, cellSites_disjoint_of_ne cell X fun h => hk (Subtype.ext h)⟩
  have h := integral_ext_one_cell cell ext X (insert s A) i hdisj Ψ (flippedVec A s)
    (measurable_flippedVec A s) hbd (fun _ => True) (by simp)
  simp only [ite_true] at h
  have hfun : (fun ω : ExtLabel V ext => oppW s (dirVec (ω i).1) (partAmpl cell ext X ω Ψ)) =
      fun ω => partNorm (insert s A ∪ S.biUnion (fun k => cellSites cell X k.1))
        (fun σ => flippedVec A s (ω i) σ *
          ∏ k ∈ S, cellVec (cellSites cell X k.1) (ω k) σ) Ψ := by
    funext ω
    unfold oppW partAmpl
    rw [partNorm_extend hsT, extSites_split cell ext X i, Finset.insert_union]
    congr 1
    funext σ
    rw [extProd_split cell ext X ω i]
    unfold flippedVec
    ring
  rw [hfun]
  exact h

/-- The mean of the angle of two cells. -/
theorem angle_integral {i j : ↥ext} (hij : i ≠ j) (Ψ : Cfg V → ℂ) :
    Integrable (fun ω => angle (dirVec (ω i).1) (dirVec (ω j).1) *
        sqn (partAmpl cell ext X ω Ψ)) (extLabelMeasure V ext) ∧
    ∫ ω, angle (dirVec (ω i).1) (dirVec (ω j).1) * sqn (partAmpl cell ext X ω Ψ)
        ∂extLabelMeasure V ext =
      ∫ p : Label V × Label V, angle (dirVec p.1.1) (dirVec p.2.1) *
        partNorm (cellSites cell X i.1 ∪ cellSites cell X j.1)
          (fun σ => cellVec (cellSites cell X i.1) p.1 σ *
            cellVec (cellSites cell X j.1) p.2 σ) Ψ
        ∂((labelMeasure V).prod (labelMeasure V)) := by
  set A := cellSites cell X i.1
  set A' := cellSites cell X j.1
  set S := ((Finset.univ : Finset ↥ext).erase i).erase j
  have hang0 : ∀ z z' : Dir, 0 ≤ angle (dirVec z) (dirVec z') ∧
      angle (dirVec z) (dirVec z') ≤ 1 := by
    intro z z'
    have hlag := lagrange_dir z z'
    unfold angle
    exact ⟨by nlinarith [sq_nonneg ‖det2 (dirVec z) (dirVec z')‖],
      by nlinarith [sq_nonneg ‖ip (dirVec z) (dirVec z')‖]⟩
  let ρ : Label V → Label V → Cfg V → ℂ := fun p p' σ =>
    ((Real.sqrt (angle (dirVec p.1) (dirVec p'.1)) : ℝ) : ℂ) * (cellVec A p σ * cellVec A' p' σ)
  have hρm : ∀ σ, Measurable fun q : Label V × Label V => ρ q.1 q.2 σ := fun σ =>
    (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp (measurable_angle_dir
        (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)))).mul
      (((measurable_cellVec_label A σ).comp measurable_fst).mul
        ((measurable_cellVec_label A' σ).comp measurable_snd))
  have hρb : ∃ M : ℝ, ∀ p p' σ, ‖ρ p p' σ‖ ≤ M := by
    obtain ⟨M₁, hM₁0, hM₁⟩ := cellVec_bounded A
    obtain ⟨M₂, _, hM₂⟩ := cellVec_bounded A'
    refine ⟨M₁ * M₂, fun p p' σ => ?_⟩
    dsimp only [ρ]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      norm_mul]
    have hs1 : Real.sqrt (angle (dirVec p.1) (dirVec p'.1)) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (hang0 p.1 p'.1).2
    exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hs1).trans
      (mul_le_mul (hM₁ p σ) (hM₂ p' σ) (norm_nonneg _) hM₁0)
  have hdisj : ∀ k : ↥ext, k ≠ i → k ≠ j → Disjoint (cellSites cell X k.1) (A ∪ A') := by
    intro k hk hk'
    rw [Finset.disjoint_union_right]
    exact ⟨cellSites_disjoint_of_ne cell X fun h => hk (Subtype.ext h),
      cellSites_disjoint_of_ne cell X fun h => hk' (Subtype.ext h)⟩
  have h := integral_ext_two_cells cell ext X (A ∪ A') i j hij hdisj Ψ ρ hρm hρb
    (fun _ _ => True) (by simp)
  simp only [ite_true] at h
  have hsq : ∀ p p' : Label V, ‖((Real.sqrt (angle (dirVec p.1) (dirVec p'.1)) : ℝ) : ℂ)‖ ^ 2 =
      angle (dirVec p.1) (dirVec p'.1) := fun p p' => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hang0 p.1 p'.1).1]
  have hj : j ∈ (Finset.univ : Finset ↥ext).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hfun : (fun ω : ExtLabel V ext => angle (dirVec (ω i).1) (dirVec (ω j).1) *
        sqn (partAmpl cell ext X ω Ψ)) =
      fun ω => partNorm (A ∪ A' ∪ S.biUnion (fun k => cellSites cell X k.1))
        (fun σ => ρ (ω i) (ω j) σ *
          ∏ k ∈ S, cellVec (cellSites cell X k.1) (ω k) σ) Ψ := by
    funext ω
    have hT : extSpinSites cell ext X =
        A ∪ A' ∪ S.biUnion (fun k => cellSites cell X k.1) := by
      rw [extSites_split cell ext X i]
      conv_lhs => rw [← Finset.insert_erase hj, Finset.biUnion_insert]
      rw [Finset.union_assoc]
    rw [sqn_partAmpl, hT, ← hsq, ← partNorm_smul_fun]
    congr 1
    funext σ
    rw [extProd_split cell ext X ω i, ← Finset.mul_prod_erase _ _ hj]
    dsimp only [ρ]
    ring
  rw [hfun]
  refine ⟨h.1, h.2.trans (integral_congr_ae (Filter.Eventually.of_forall fun p => ?_))⟩
  dsimp only [ρ]
  rw [partNorm_smul_fun, hsq]

end Integrals

end SquareTJ.Crude55
