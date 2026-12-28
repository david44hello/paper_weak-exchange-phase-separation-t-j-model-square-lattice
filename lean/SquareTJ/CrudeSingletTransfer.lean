-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeSingletTransferOne
import Mathlib

/-!
# Transfer, part 5: the state on the torus (`SquareTJ.CrudeSinglet.transfer`)

The singlets and the kinetic energy of the state are sums over the sets `Y` of the other holes, and
the bounds for one cell and one set `Y` are added up.
-/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace SquareTJ.CrudeSinglet

open MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D
open SquareTJ.SingletsInside SquareTJ.SingletsMove SquareTJ.SingletsSmallSet
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (holeVec mkConf)
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators

section State

variable {L : ℕ} [NeZero L]

/-- The state with the weight of the hole at `x` or at `y`. -/
def pairWave (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) (x y : Sites .d2 L)
    (η : TJConf (Sites .d2 L)) : ℂ :=
  (if η x = none then (χ x : ℂ) else (χ y : ℂ)) * waveToComplex f η

lemma ordCost_pairWave (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) (x y : Sites .d2 L) :
    ordCost (stdSign (Sites .d2 L)) x y (pairWave χ f x y) =
      Absorb.weightedOrdCost (stdSign (Sites .d2 L)) χ x y f := by
  unfold ordCost Absorb.weightedOrdCost
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases hx : η x = none
  · rw [ite_eq_left hx, ite_eq_left hx]
    by_cases hy : η y = none
    · rw [ite_eq_left hy, ite_eq_left hy]
      unfold pairWave waveToComplex
      rw [ite_eq_left hx, norm_mul, mul_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    · rw [ite_eq_right hy, ite_eq_right hy]
      have hs : (swapAt x y η) x = η y := by simp [swapAt]
      unfold pairWave waveToComplex
      rw [hs, ite_eq_right hy, ite_eq_left hx]
      congr 2
      rw [← Complex.norm_real]
      congr 1
      simp only [Complex.real_smul, smul_eq_mul]
      push_cast
      ring
  · rw [ite_eq_right hx, ite_eq_right hx]

/-- The kinetic energy of one bond. -/
theorem sum_hop_le (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) {x y : Sites .d2 L} (hxy : x ≠ y) :
    ∑ Y : Finset (Sites .d2 L), (if x ∉ Y ∧ y ∉ Y then
      sqn (fun σ => hv χ f Y x σ - hv χ f Y y (swapCfg x y σ)) else 0) ≤
      2 * Absorb.weightedOrdCost (stdSign (Sites .d2 L)) χ x y f := by
  rw [← ordCost_pairWave, HubbardDoping.ordCost_eq _ _ hxy, Finset.mul_sum]
  refine Finset.sum_le_sum fun Y _ => ?_
  by_cases hx : x ∈ Y
  · simp [hx]
  by_cases hy : y ∈ Y
  · simp only [hx, hy, not_false_eq_true, not_true_eq_false, and_false, ite_false, ite_true]
    unfold sqn
    positivity
  simp only [hx, hy, not_false_eq_true, and_self, ite_true, ite_false]
  refine le_of_eq ?_
  rw [← mul_assoc]
  norm_num
  unfold sqn
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h1 : amp (stdSign (Sites .d2 L)).sgn (holeVec (pairWave χ f x y)) Y x σ = hv χ f Y x σ := by
    unfold hv
    rw [HubbardDoping.amp_apply _ _ hx, HubbardDoping.amp_apply _ _ hx, HubbardDoping.holeVec_eq,
      HubbardDoping.holeVec_eq]
    split_ifs
    · unfold pairWave
      rw [ite_eq_left (HubbardDoping.mkConf_eq_none.2 (Finset.mem_insert_self x Y))]
      ring
    · ring
  have h2 : ∀ τ, amp (stdSign (Sites .d2 L)).sgn (holeVec (pairWave χ f x y)) Y y τ =
      hv χ f Y y τ := by
    intro τ
    unfold hv
    rw [HubbardDoping.amp_apply _ _ hy, HubbardDoping.amp_apply _ _ hy, HubbardDoping.holeVec_eq,
      HubbardDoping.holeVec_eq]
    split_ifs
    · unfold pairWave
      rw [ite_eq_right (fun h => ?_)]
      · ring
      · rcases Finset.mem_insert.1 (HubbardDoping.mkConf_eq_none.1 h) with h | h
        · exact hxy h
        · exact hx h
    · ring
  rw [h1, h2, norm_sub_rev]

lemma pairE_hv (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) (Y : Finset (Sites .d2 L))
    (x y z : Sites .d2 L) :
    pairE y z (hv χ f Y x) =
      χ x ^ 2 * pairE y z (amp (stdSign (Sites .d2 L)).sgn (holeVec (waveToComplex f)) Y x) := by
  unfold pairE hv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← mul_sub, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-- The singlets next to a hole that is alone in the set `D`. -/
theorem singletIn_alone (f : Wave .d2 L) (D : Finset (Sites .d2 L)) {x y z : Sites .d2 L}
    (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hxy : x ≠ y) (hxz : x ≠ z) :
    singletIn y z (fun η => η x = none ∧ (holes η ∩ D).card = 1) f =
      ∑ Y : Finset (Sites .d2 L), if (Y ∩ D).card = 0 then
        pairE y z (amp (stdSign (Sites .d2 L)).sgn (holeVec (waveToComplex f)) Y x) else 0 := by
  have h1 : ∀ Y : Finset (Sites .d2 L), (if (Y ∩ D).card = 0 then
        pairE y z (amp (stdSign (Sites .d2 L)).sgn (holeVec (waveToComplex f)) Y x) else 0) =
      if x ∈ Y then 0 else (fun X => if ((X.erase x) ∩ D).card = 0 then
        pairE y z (holeVec (waveToComplex f) X) else 0) (insert x Y) := by
    intro Y
    rw [HubbardDoping.pairE_amp]
    by_cases hxY : x ∈ Y
    · simp [hxY]
    · simp only [hxY, ite_false, Finset.erase_insert hxY]
  rw [Finset.sum_congr rfl fun Y _ => h1 Y, HubbardDoping.sum_insert_flip x fun X =>
    if ((X.erase x) ∩ D).card = 0 then pairE y z (holeVec (waveToComplex f) X) else 0]
  unfold singletIn
  rw [HubbardDoping.sum_conf]
  refine Finset.sum_congr rfl fun X _ => ?_
  simp only [ne_eq, HubbardDoping.mkConf_eq_none, HubbardDoping.holes_mkConf]
  by_cases hxX : x ∈ X
  swap
  · simp [hxX]
  have hcard : (X ∩ D).card = ((X.erase x) ∩ D).card + 1 := by
    have h2 : X ∩ D = insert x ((X.erase x) ∩ D) := by
      ext w
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨h3, h4⟩
        by_cases hw : w = x
        · exact Or.inl hw
        · exact Or.inr ⟨⟨hw, h3⟩, h4⟩
      · rintro (h3 | ⟨⟨-, h3⟩, h4⟩)
        · rw [h3]; exact ⟨hxX, hx⟩
        · exact ⟨h3, h4⟩
    rw [h2, Finset.card_insert_of_notMem (by simp)]
  by_cases h0 : ((X.erase x) ∩ D).card = 0
  swap
  · have h3 : ¬ (X ∩ D).card = 1 := by omega
    simp only [h0, h3, hxX, and_false, false_and, ite_false, ite_self,
      Finset.sum_const_zero]
  have hn : ∀ w ∈ D, x ≠ w → w ∉ X := fun w hw hne hwX =>
    Finset.notMem_empty w (Finset.card_eq_zero.1 h0 ▸
      Finset.mem_inter.2 ⟨Finset.mem_erase.2 ⟨hne.symm, hwX⟩, hw⟩)
  have hyX := hn y hy hxy
  have hzX := hn z hz hxz
  have h3 : (X ∩ D).card = 1 := by omega
  simp only [hxX, h0, h3, hyX, hzX, not_false_eq_true, and_self, ite_true, pairE]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [HubbardDoping.holeVec_swap (waveToComplex f) (HubbardDoping.swap_mem_of_notMem hyX hzX),
    HubbardDoping.holeVec_eq]
  split_ifs
  · unfold waveToComplex
    rw [← Complex.ofReal_sub, Complex.norm_real, norm_sub_rev]
  · simp

lemma singletIn_self (y : Sites .d2 L) (Q : TJConf (Sites .d2 L) → Prop) [DecidablePred Q]
    (f : Wave .d2 L) : singletIn y y Q f = 0 := by
  unfold singletIn
  refine Finset.sum_eq_zero fun η _ => ?_
  have h : swapAt y y η = η := by funext w; simp [swapAt]
  rw [h]; simp

/-- The singlets of one bond in the cell, with the weight. -/
theorem sum_singlets_eq (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) (D : Finset (Sites .d2 L))
    {x y : Sites .d2 L} (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≠ y) :
    χ x ^ 2 / (D.card : ℝ) * ∑ z ∈ D,
        singletIn y z (fun η => η x = none ∧ (holes η ∩ D).card = 1) f =
      ∑ Y : Finset (Sites .d2 L), if (Y ∩ D).card = 0 then
        1 / (D.card : ℝ) * ∑ z ∈ (D.erase x).erase y, pairE y z (hv χ f Y x) else 0 := by
  have h1 : ∑ z ∈ D, singletIn y z (fun η => η x = none ∧ (holes η ∩ D).card = 1) f =
      ∑ z ∈ (D.erase x).erase y,
        singletIn y z (fun η => η x = none ∧ (holes η ∩ D).card = 1) f := by
    symm
    refine Finset.sum_subset ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      fun z hz hz' => ?_
    by_cases h2 : z = y
    · rw [h2]; exact singletIn_self y _ f
    · have h3 : z = x := by
        by_contra h3
        exact hz' (Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h3, hz⟩⟩)
      subst h3
      unfold singletIn
      refine Finset.sum_eq_zero fun η _ => ite_eq_right ?_
      rintro ⟨⟨h4, -⟩, -, h5⟩
      exact h5 h4
  have h2 : ∀ z ∈ (D.erase x).erase y,
      singletIn y z (fun η => η x = none ∧ (holes η ∩ D).card = 1) f =
      ∑ Y : Finset (Sites .d2 L), if (Y ∩ D).card = 0 then
        pairE y z (amp (stdSign (Sites .d2 L)).sgn (holeVec (waveToComplex f)) Y x) else 0 := by
    intro z hz
    have hz1 := Finset.mem_of_mem_erase hz
    exact singletIn_alone f D hx hy (Finset.mem_of_mem_erase hz1) hxy
      (Finset.ne_of_mem_erase hz1).symm
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  split_ifs
  · simp only [pairE_hv]
    rw [← Finset.mul_sum]
    ring
  · simp

end State

section Total

variable {L p l : ℕ} [NeZero L] [NeZero p]

/-- The left side for one cell and one set of other holes. -/
theorem sum_pairs_le (hp : CellParams L p l) (h3 : 3 ≤ l) (h100 : 100 * l ≤ L)
    (P : PartDraw .d2 L p l) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L)
    (J : CellIndex .d2 p) (Y : Finset (Sites .d2 L)) (hY : (Y ∩ partCell P J).card = 0) :
    ∑ e ∈ bonds .d2 L (partCell P J), 1 / ((partCell P J).card : ℝ) *
        ∑ z ∈ ((partCell P J).erase e.1).erase e.2, pairE e.2 z (hv χ f Y e.1) ≤
      ∫ ω, singT P J Y (hv χ f Y) ω ∂allMeasure (Sites .d2 L) (CellIndex .d2 p) := by
  have h2l : 2 * l ≤ L := by omega
  have hcard : 2 ≤ (partCell P J).card := by
    have hs := cL_size hp h3 P J
    rw [card_cell hp h100 P J]
    have h4 := hs.lo₁
    have h5 := hs.lo₂
    nlinarith
  have i1 : ∀ e : Sites .d2 L × Sites .d2 L, Integrable (fun ω => if e.2 ∈ (ω J).2 then
      ‖ampl (partCellOf P) (insert e.1 Y) ω (hv χ f Y e.1)‖ ^ 2 else 0)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := fun e =>
    (BdR.ite (measurableSet_flips fun b : CellIndex .d2 p → Finset (Sites .d2 L) => e.2 ∈ b J)
      (Bd_ampl (ι := CellIndex .d2 p) (partCellOf P) (insert e.1 Y) (hv χ f Y e.1)).sq
      (BdR.const 0)).integrable (μ := allMeasure (Sites .d2 L) (CellIndex .d2 p))
  have i2 : ∀ e : Sites .d2 L × Sites .d2 L, Integrable (fun ω =>
      ((ω J).2.card : ℝ) / ((partCell P J).card : ℝ) *
      ‖ampl (partCellOf P) (insert e.1 Y) ω (hv χ f Y e.1)‖ ^ 2)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := fun e =>
    ((BdR_flips J fun B : Finset (Sites .d2 L) =>
        (B.card : ℝ) / ((partCell P J).card : ℝ)).mul
      (Bd_ampl (ι := CellIndex .d2 p) (partCellOf P) (insert e.1 Y) (hv χ f Y e.1)).sq).integrable
      (μ := allMeasure (Sites .d2 L) (CellIndex .d2 p))
  have hval : ∫ ω, singT P J Y (hv χ f Y) ω ∂allMeasure (Sites .d2 L) (CellIndex .d2 p) =
      ∑ e ∈ bonds .d2 L (partCell P J),
        (∫ ω, (if e.2 ∈ (ω J).2 then
            ‖ampl (partCellOf P) (insert e.1 Y) ω (hv χ f Y e.1)‖ ^ 2 else 0)
            ∂allMeasure (Sites .d2 L) (CellIndex .d2 p) +
          ∫ ω, ((ω J).2.card : ℝ) / ((partCell P J).card : ℝ) *
            ‖ampl (partCellOf P) (insert e.1 Y) ω (hv χ f Y e.1)‖ ^ 2
            ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) := by
    unfold singT amplH
    have a1 := integral_finsetSum (bonds .d2 L (partCell P J)) fun e _ => (i1 e).add (i2 e)
    simp only [Pi.add_apply] at a1
    rw [a1]
    exact Finset.sum_congr rfl fun e _ => integral_add (i1 e) (i2 e)
  rw [hval]
  refine Finset.sum_le_sum fun e he => ?_
  obtain ⟨he1, he2⟩ := Finset.mem_filter.1 he
  obtain ⟨hx, hy⟩ := Finset.mem_product.1 he1
  have hA := cellSites_alone hp h100 P J Y hY e.1
  have h := singlet_le_integral (partCellOf P) (insert e.1 Y) (hv χ f Y e.1)
    (hv_dummy χ f Y e.1) J (partCell P J) (by rw [hA]; exact Finset.erase_subset _ _) hcard e.2
    (by rw [hA]; exact Finset.mem_erase.2 ⟨he2.1.symm, hy⟩)
  rw [hA] at h
  exact h

/-- Bonds of different cells are different. -/
lemma sum_cells_bonds_le (hp : CellParams L p l) (h100 : 100 * l ≤ L) (P : PartDraw .d2 L p l)
    (F : Sites .d2 L × Sites .d2 L → ℝ) (hF : ∀ e, 0 ≤ F e) :
    ∑ J, ∑ e ∈ bonds .d2 L (partCell P J), F e ≤ ∑ e ∈ bonds .d2 L Finset.univ, F e := by
  classical
  have h2l : 2 * l ≤ L := by omega
  have h1 : ∀ J, ∑ e ∈ bonds .d2 L (partCell P J), F e ≤
      ∑ e ∈ bonds .d2 L Finset.univ, if J = partCellOf P e.1 then F e else 0 := by
    intro J
    have hsub : bonds .d2 L (partCell P J) ⊆ bonds .d2 L Finset.univ := by
      intro e he
      exact Finset.mem_filter.2 ⟨by simp, (Finset.mem_filter.1 he).2⟩
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun e he => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => by split_ifs <;> simp [hF])
    have hx := (Finset.mem_product.1 (Finset.mem_filter.1 he).1).1
    rw [ite_eq_left ((partCellOf_eq_iff hp h2l P e.1 J).2 hx).symm]
  refine (Finset.sum_le_sum fun J _ => h1 J).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [Finset.sum_ite_eq' Finset.univ (partCellOf P e.1) fun _ => F e]
  simp

lemma integral_sum_cells (P : PartDraw .d2 L p l)
    (T : CellIndex .d2 p → Finset (Sites .d2 L) → (CellIndex .d2 p → Label (Sites .d2 L)) → ℝ)
    (hT : ∀ J Y, BdR (T J Y)) :
    BdR (fun ω => ∑ J, ∑ Y, if (Y ∩ partCell P J).card = 0 then T J Y ω else 0) ∧
    ∫ ω, (∑ J, ∑ Y, if (Y ∩ partCell P J).card = 0 then T J Y ω else 0)
        ∂allMeasure (Sites .d2 L) (CellIndex .d2 p) =
      ∑ J, ∑ Y, if (Y ∩ partCell P J).card = 0 then
        ∫ ω, T J Y ω ∂allMeasure (Sites .d2 L) (CellIndex .d2 p) else 0 := by
  have h1 : ∀ J Y, BdR fun ω => if (Y ∩ partCell P J).card = 0 then T J Y ω else 0 := by
    intro J Y
    split_ifs
    · exact hT J Y
    · exact BdR.const 0
  refine ⟨BdR.sum _ fun J _ => BdR.sum _ fun Y _ => h1 J Y, ?_⟩
  rw [integral_finsetSum _ fun J _ => (BdR.sum _ fun Y _ => h1 J Y).integrable]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [integral_finsetSum _ fun Y _ => (h1 J Y).integrable]
  refine Finset.sum_congr rfl fun Y _ => ?_
  split_ifs
  · rfl
  · simp

/-- **From one cell to the state**, for one draw of the partition. -/
theorem transfer : Transfer := by
  intro C δ b l hC hδ hb h3 hcell p L _ _ hp h100 χ _ f P
  set κ : ℝ := (Real.log (l : ℝ))⁻¹ ^ 3 with hκ
  obtain ⟨bG, eG⟩ := integral_sum_cells P (fun J Y => regT b P κ χ f J Y)
    fun J Y => BdR_regT b P κ χ f J Y
  obtain ⟨bD, eD⟩ := integral_sum_cells P (fun J Y => denT P κ χ f J Y)
    fun J Y => BdR_denT P κ χ f J Y
  have fG : (fun ω => ∑ J, ∑ Y, if (Y ∩ partCell P J).card = 0 then regT b P κ χ f J Y ω else 0) =
      partRegularFlipG p l b P κ χ f := funext fun ω => (regular_eq b P κ χ f ω).symm
  have fD : (fun ω => ∑ J, ∑ Y, if (Y ∩ partCell P J).card = 0 then denT P κ χ f J Y ω else 0) =
      partDenseKinetic p l P κ χ f := funext fun ω => (dense_eq P κ χ f ω).symm
  rw [fG] at bG eG
  rw [fD] at bD eD
  rw [integral_add bD.integrable bG.integrable]
  set IG := ∫ ω, partRegularFlipG p l b P κ χ f ω ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)
    with hIG
  set ID := ∫ ω, partDenseKinetic p l P κ χ f ω ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)
    with hID
  set K := ∑ e ∈ bonds .d2 L Finset.univ, Absorb.weightedOrdCost (stdSign _) χ e.1 e.2 f with hK
  -- the left side
  have hleft : aloneSing P χ f ≤ ∑ J, ∑ Y, if (Y ∩ partCell P J).card = 0 then
      ∫ ω, singT P J Y (hv χ f Y) ω ∂allMeasure (Sites .d2 L) (CellIndex .d2 p) else 0 := by
    unfold aloneSing
    refine Finset.sum_le_sum fun J _ => ?_
    have h1 : ∀ e ∈ bonds .d2 L (partCell P J),
        χ e.1 ^ 2 / ((partCell P J).card : ℝ) * ∑ z ∈ partCell P J,
          singletIn e.2 z (fun η => η e.1 = none ∧ (holes η ∩ partCell P J).card = 1) f =
        ∑ Y : Finset (Sites .d2 L), if (Y ∩ partCell P J).card = 0 then
          1 / ((partCell P J).card : ℝ) * ∑ z ∈ ((partCell P J).erase e.1).erase e.2,
            pairE e.2 z (hv χ f Y e.1) else 0 := by
      intro e he
      obtain ⟨he1, he2⟩ := Finset.mem_filter.1 he
      obtain ⟨hx, hy⟩ := Finset.mem_product.1 he1
      exact sum_singlets_eq χ f (partCell P J) hx hy he2.1
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_le_sum fun Y _ => ?_
    by_cases hY : (Y ∩ partCell P J).card = 0
    · simp only [hY, ite_true]
      exact sum_pairs_le hp h3 h100 P χ f J Y hY
    · simp [hY]
  -- the bound for each cell and each set
  have hmid : (∑ J, ∑ Y, if (Y ∩ partCell P J).card = 0 then
      ∫ ω, singT P J Y (hv χ f Y) ω ∂allMeasure (Sites .d2 L) (CellIndex .d2 p) else 0) ≤
      ∑ J, ∑ Y, 4 * C * (l : ℝ) ^ 2 * ((if (Y ∩ partCell P J).card = 0 then
          ∫ ω, regT b P κ χ f J Y ω ∂allMeasure (Sites .d2 L) (CellIndex .d2 p) else 0) +
        2 * (if (Y ∩ partCell P J).card = 0 then
          ∫ ω, denT P κ χ f J Y ω ∂allMeasure (Sites .d2 L) (CellIndex .d2 p) else 0) +
        δ * (if (Y ∩ partCell P J).card = 0 then ∑ e ∈ bonds .d2 L (partCell P J),
            sqn (fun σ => hv χ f Y e.1 σ - hv χ f Y e.2 (swapCfg e.1 e.2 σ)) else 0)) := by
    refine Finset.sum_le_sum fun J _ => Finset.sum_le_sum fun Y _ => ?_
    by_cases hY : (Y ∩ partCell P J).card = 0
    · simp only [hY, ite_true]
      exact integral_cell_le hC hδ hb h3 hcell hp h100 P χ f J Y hY
    · simp [hY]
  -- the kinetic energy
  have hkin : (∑ J, ∑ Y : Finset (Sites .d2 L), if (Y ∩ partCell P J).card = 0 then
      ∑ e ∈ bonds .d2 L (partCell P J),
        sqn (fun σ => hv χ f Y e.1 σ - hv χ f Y e.2 (swapCfg e.1 e.2 σ)) else 0) ≤ 2 * K := by
    have h1 : ∀ J, (∑ Y : Finset (Sites .d2 L), if (Y ∩ partCell P J).card = 0 then
        ∑ e ∈ bonds .d2 L (partCell P J),
          sqn (fun σ => hv χ f Y e.1 σ - hv χ f Y e.2 (swapCfg e.1 e.2 σ)) else 0) ≤
        ∑ e ∈ bonds .d2 L (partCell P J),
          2 * Absorb.weightedOrdCost (stdSign _) χ e.1 e.2 f := by
      intro J
      have h2 : ∀ Y : Finset (Sites .d2 L), (if (Y ∩ partCell P J).card = 0 then
          ∑ e ∈ bonds .d2 L (partCell P J),
            sqn (fun σ => hv χ f Y e.1 σ - hv χ f Y e.2 (swapCfg e.1 e.2 σ)) else 0) ≤
          ∑ e ∈ bonds .d2 L (partCell P J), if e.1 ∉ Y ∧ e.2 ∉ Y then
            sqn (fun σ => hv χ f Y e.1 σ - hv χ f Y e.2 (swapCfg e.1 e.2 σ)) else 0 := by
        intro Y
        split_ifs with hY
        · refine Finset.sum_le_sum fun e he => ?_
          obtain ⟨hx, hy⟩ := Finset.mem_product.1 (Finset.mem_filter.1 he).1
          have hn : ∀ z ∈ partCell P J, z ∉ Y := fun z hz hzY =>
            Finset.notMem_empty _ (Finset.card_eq_zero.1 hY ▸ Finset.mem_inter.2 ⟨hzY, hz⟩)
          rw [ite_eq_left ⟨hn _ hx, hn _ hy⟩]
        · refine Finset.sum_nonneg fun e _ => ?_
          split_ifs
          · unfold sqn; positivity
          · exact le_rfl
      refine (Finset.sum_le_sum fun Y _ => h2 Y).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun e he => ?_
      exact sum_hop_le χ f (Finset.mem_filter.1 he).2.1
    refine (Finset.sum_le_sum fun J _ => h1 J).trans ?_
    refine (sum_cells_bonds_le hp h100 P
      (fun e => 2 * Absorb.weightedOrdCost (stdSign _) χ e.1 e.2 f) fun e =>
        mul_nonneg (by norm_num) (Absorb.weightedOrdCost_nonneg _ _ _ _ _)).trans ?_
    rw [hK, Finset.mul_sum]
  have hsum : (∑ J, ∑ Y, 4 * C * (l : ℝ) ^ 2 * ((if (Y ∩ partCell P J).card = 0 then
          ∫ ω, regT b P κ χ f J Y ω ∂allMeasure (Sites .d2 L) (CellIndex .d2 p) else 0) +
        2 * (if (Y ∩ partCell P J).card = 0 then
          ∫ ω, denT P κ χ f J Y ω ∂allMeasure (Sites .d2 L) (CellIndex .d2 p) else 0) +
        δ * (if (Y ∩ partCell P J).card = 0 then ∑ e ∈ bonds .d2 L (partCell P J),
            sqn (fun σ => hv χ f Y e.1 σ - hv χ f Y e.2 (swapCfg e.1 e.2 σ)) else 0))) =
      4 * C * (l : ℝ) ^ 2 * (IG + 2 * ID +
        δ * ∑ J, ∑ Y : Finset (Sites .d2 L), if (Y ∩ partCell P J).card = 0 then
          ∑ e ∈ bonds .d2 L (partCell P J),
            sqn (fun σ => hv χ f Y e.1 σ - hv χ f Y e.2 (swapCfg e.1 e.2 σ)) else 0) := by
    rw [eG, eD]
    simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  have hIG0 : 0 ≤ IG := integral_nonneg fun ω => by
    show 0 ≤ partRegularFlipG p l b P κ χ f ω
    rw [regular_eq]
    exact Finset.sum_nonneg fun J _ => Finset.sum_nonneg fun Y _ => by
      split_ifs
      · exact regT_nonneg b P κ χ f J Y ω
      · exact le_rfl
  refine hleft.trans (hmid.trans ?_)
  rw [hsum]
  have hl : 0 ≤ 4 * C * (l : ℝ) ^ 2 := by positivity
  have h9 := mul_le_mul_of_nonneg_left hkin hδ
  calc 4 * C * (l : ℝ) ^ 2 * (IG + 2 * ID + _) ≤
        4 * C * (l : ℝ) ^ 2 * (2 * (ID + IG + δ * K)) :=
        mul_le_mul_of_nonneg_left (by linarith) hl
    _ = 8 * C * (l : ℝ) ^ 2 * (ID + IG + δ * K) := by ring

end Total

end SquareTJ.CrudeSinglet
