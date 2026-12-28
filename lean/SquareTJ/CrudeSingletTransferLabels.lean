-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeSingletDefs
import all HubbardDoping.Spin.OneCell
import all HubbardDoping.Body.Labels
import all HubbardPlane.Flip.Hops
import Mathlib

/-!
# Transfer, part 1: labels of all cells (`SquareTJ.CrudeSinglet`)

For a map `cell : V → ι` and a vector `Ψ` with dummy spins at `X`:
* `split_integral`: the integral over all labels is the integral over the labels with an empty set
  in the cell `J`, of the sum over all sets `B` in this cell;
* `singlet_le_integral`: equations (4.1) and (4.2) for one cell of the product;
* `ampl_zero_sum`, `ampl_eq_zero_of_card`: the two properties in `CellAmp`;
* `ampl_hop`: the difference of the amplitudes along a hop.
-/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace SquareTJ.CrudeSinglet

open MeasureTheory
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- The label `ω` with the set `B` in the cell `J`. -/
def setL (J : ι) (ω : ι → Label V) (B : Finset V) : ι → Label V :=
  Function.update ω J ((ω J).1, B)

lemma setL_self (J : ι) (ω : ι → Label V) (B : Finset V) : setL J ω B J = ((ω J).1, B) := by
  unfold setL; rw [Function.update_self]

lemma setL_other (J : ι) (ω : ι → Label V) (B : Finset V) {i : ι} (hi : i ≠ J) :
    setL J ω B i = ω i := by
  unfold setL; rw [Function.update_of_ne hi]

lemma setL_eq_self (J : ι) (ω : ι → Label V) : setL J ω (ω J).2 = ω := by
  unfold setL
  exact Function.update_eq_self J ω

lemma setL_setL (J : ι) (ω : ι → Label V) (B B' : Finset V) :
    setL J (setL J ω B) B' = setL J ω B' := by
  unfold setL
  rw [Function.update_self, Function.update_idem]

instance finite_labelMeasure : IsFiniteMeasure (labelMeasure V) := by
  unfold labelMeasure; infer_instance

instance finite_allMeasure : IsFiniteMeasure (allMeasure V ι) := by
  unfold allMeasure; infer_instance

/-- The symmetric difference with `C` in the cell `J`. -/
def togL (J : ι) (C : Finset V) (ω : ι → Label V) : ι → Label V :=
  fun i => (if i = J then Prod.map id (fun B => symmDiff B C) else id) (ω i)

lemma togL_eq (J : ι) (C : Finset V) (ω : ι → Label V) :
    togL J C ω = setL J ω (symmDiff (ω J).2 C) := by
  funext i
  by_cases hi : i = J
  · subst hi
    rw [setL_self]
    unfold togL
    rw [ite_eq_left rfl]
    rfl
  · rw [setL_other J ω _ hi]
    unfold togL
    rw [ite_eq_right hi]
    rfl

lemma togL_inv (J : ι) (C : Finset V) : Function.Involutive (togL (V := V) J C) := by
  intro ω
  rw [togL_eq, togL_eq, setL_self, setL_setL]
  have h : symmDiff (symmDiff (ω J).2 C) C = (ω J).2 := symmDiff_symmDiff_cancel_right C (ω J).2
  rw [h, setL_eq_self]

lemma togL_mp (J : ι) (C : Finset V) :
    MeasurePreserving (togL (V := V) J C) (allMeasure V ι) (allMeasure V ι) := by
  have hinv : Function.Involutive fun B : Finset V => symmDiff B C := fun B =>
    symmDiff_symmDiff_cancel_right C B
  have ht : MeasurePreserving (fun B : Finset V => symmDiff B C) Measure.count Measure.count := by
    refine ⟨measurable_from_top, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply measurable_from_top hs,
      ← Set.image_eq_preimage_of_inverse hinv.leftInverse hinv.rightInverse]
    exact Measure.count_injective_image hinv.injective s
  have hp : MeasurePreserving (Prod.map id fun B : Finset V => symmDiff B C) (labelMeasure V)
      (labelMeasure V) := by
    unfold labelMeasure
    exact (MeasurePreserving.id dirMeasure).prod ht
  unfold allMeasure
  refine measurePreserving_pi (fun _ : ι => labelMeasure V) (fun _ : ι => labelMeasure V)
    (f := fun i => if i = J then Prod.map id (fun B => symmDiff B C) else id) fun i => ?_
  by_cases hi : i = J
  · rw [ite_eq_left hi]; exact hp
  · rw [ite_eq_right hi]; exact MeasurePreserving.id _

lemma togL_emb (J : ι) (C : Finset V) : MeasurableEmbedding (togL (V := V) J C) := by
  let E : (ι → Label V) ≃ᵐ (ι → Label V) :=
    ⟨(togL_inv (V := V) J C).toPerm _, (togL_mp J C).measurable, (togL_mp J C).measurable⟩
  exact E.measurableEmbedding

lemma measurableSet_flips (p : (ι → Finset V) → Prop) :
    MeasurableSet {ω : ι → Label V | p fun i => (ω i).2} := by
  have hm : Measurable fun (ω : ι → Label V) (i : ι) => (ω i).2 :=
    measurable_pi_iff.2 fun i => measurable_snd.comp (measurable_pi_apply i)
  have hs : MeasurableSet {b : ι → Finset V | p b} := (Set.toFinite _).measurableSet
  exact hm hs

lemma integral_setL (J : ι) (B : Finset V) (Φ : (ι → Label V) → ℝ)
    (hΦ : Integrable Φ (allMeasure V ι)) :
    Integrable (fun ω => if (ω J).2 = ∅ then Φ (setL J ω B) else 0) (allMeasure V ι) ∧
    ∫ ω, (if (ω J).2 = ∅ then Φ (setL J ω B) else 0) ∂allMeasure V ι =
      ∫ ω, (if (ω J).2 = B then Φ ω else 0) ∂allMeasure V ι := by
  have hF : (fun ω : ι → Label V => if (ω J).2 = ∅ then Φ (setL J ω B) else 0) =
      (fun ω => if (ω J).2 = B then Φ ω else 0) ∘ togL J B := by
    funext ω
    simp only [Function.comp, togL_eq, setL_self]
    by_cases h : (ω J).2 = ∅
    · have h1 : symmDiff (ω J).2 B = B := by rw [h]; exact bot_symmDiff B
      rw [ite_eq_left h, h1, ite_eq_left rfl]
    · have h1 : ¬ symmDiff (ω J).2 B = B := fun h' => h (symmDiff_eq_right.1 h')
      rw [ite_eq_right h, ite_eq_right h1]
  have hi : Integrable (fun ω => if (ω J).2 = B then Φ ω else 0) (allMeasure V ι) := by
    refine (hΦ.indicator (measurableSet_flips fun b => b J = B)).congr ?_
    filter_upwards [] with ω
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [hF]
  exact ⟨((togL_mp J B).integrable_comp_emb (togL_emb J B)).2 hi,
    (togL_mp J B).integral_comp (togL_emb J B) (fun ω => if (ω J).2 = B then Φ ω else 0)⟩

/-- **The rule for one cell.** -/
theorem split_integral (J : ι) (Φ : (ι → Label V) → ℝ) (hΦ : Integrable Φ (allMeasure V ι)) :
    Integrable (fun ω => if (ω J).2 = ∅ then ∑ B, Φ (setL J ω B) else 0) (allMeasure V ι) ∧
    ∫ ω, (if (ω J).2 = ∅ then ∑ B, Φ (setL J ω B) else 0) ∂allMeasure V ι =
      ∫ ω, Φ ω ∂allMeasure V ι := by
  have h1 : (fun ω : ι → Label V => if (ω J).2 = ∅ then ∑ B, Φ (setL J ω B) else 0) =
      fun ω => ∑ B, if (ω J).2 = ∅ then Φ (setL J ω B) else 0 := by
    funext ω
    split_ifs <;> simp
  have h2 : ∀ ω : ι → Label V, Φ ω = ∑ B, if (ω J).2 = B then Φ ω else 0 := fun ω => by
    rw [Finset.sum_ite_eq]; simp
  have hi : ∀ B, Integrable (fun ω : ι → Label V => if (ω J).2 = B then Φ ω else 0)
      (allMeasure V ι) := fun B => by
    refine (hΦ.indicator (measurableSet_flips fun b => b J = B)).congr ?_
    filter_upwards [] with ω
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [h1]
  refine ⟨integrable_finsetSum _ fun B _ => (integral_setL J B Φ hΦ).1, ?_⟩
  rw [integral_finsetSum _ fun B _ => (integral_setL J B Φ hΦ).1]
  rw [show (∫ ω, Φ ω ∂allMeasure V ι) = ∫ ω, ∑ B, (if (ω J).2 = B then Φ ω else 0) ∂allMeasure V ι
    from integral_congr_ae (Filter.Eventually.of_forall h2)]
  rw [integral_finsetSum _ fun B _ => hi B]
  exact Finset.sum_congr rfl fun B _ => (integral_setL J B Φ hΦ).2

/-! ### Bounded measurable functions -/

/-- Bounded and measurable. -/
def Bd {Ω : Type} [MeasurableSpace Ω] (F : Ω → ℂ) : Prop := Measurable F ∧ ∃ M : ℝ, ∀ ω, ‖F ω‖ ≤ M

section Bounded
variable {Ω : Type} [MeasurableSpace Ω] {F G : Ω → ℂ}

lemma Bd.sub (hF : Bd F) (hG : Bd G) : Bd fun ω => F ω - G ω := by
  obtain ⟨hF, M, hM⟩ := hF
  obtain ⟨hG, N, hN⟩ := hG
  exact ⟨hF.sub hG, M + N, fun ω => (norm_sub_le _ _).trans (add_le_add (hM ω) (hN ω))⟩

lemma Bd.add (hF : Bd F) (hG : Bd G) : Bd fun ω => F ω + G ω := by
  obtain ⟨hF, M, hM⟩ := hF
  obtain ⟨hG, N, hN⟩ := hG
  exact ⟨hF.add hG, M + N, fun ω => (norm_add_le _ _).trans (add_le_add (hM ω) (hN ω))⟩

lemma Bd.mul_const (hF : Bd F) (c : ℂ) : Bd fun ω => F ω * c := by
  obtain ⟨hF, M, hM⟩ := hF
  refine ⟨hF.mul_const c, M * ‖c‖, fun ω => ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hM ω) (norm_nonneg c)

lemma Bd.integrable (hF : Bd F) {μ : Measure Ω} [IsFiniteMeasure μ] {p : Ω → Prop}
    [DecidablePred p] (hp : MeasurableSet {ω | p ω}) :
    Integrable (fun ω => if p ω then ‖F ω‖ ^ 2 else 0) μ := by
  obtain ⟨hF, M, hM⟩ := hF
  have h : Integrable (fun ω => ‖F ω‖ ^ 2) μ := by
    refine Integrable.of_bound (C := M ^ 2) (hF.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM ω) 2
  refine (h.indicator hp).congr ?_
  filter_upwards [] with ω
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]

end Bounded

/-! ### Amplitudes -/

lemma Bd_ampl (cell : V → ι) (X : Finset V) (Ψ : Cfg V → ℂ) :
    Bd fun ω : ι → Label V => ampl cell X ω Ψ := by
  refine ⟨measurable_ampl cell X Ψ, ?_⟩
  choose M hM0 hM using fun i => cellVec_uniform_bound (cellSites cell X i)
  refine ⟨∑ σ : Cfg V, (∏ i, M i) * ‖Ψ σ‖, fun ω => ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [norm_mul, RCLike.norm_conj, norm_prod]
  exact mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hM i _ _) (norm_nonneg _)

/-- A map of labels which changes the set in one cell by a function of the set. -/
lemma measurable_setL (J : ι) (φ : Finset V → Finset V) :
    Measurable fun ω : ι → Label V => setL J ω (φ (ω J).2) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases hi : i = J
  · subst hi
    simp only [setL_self]
    have h : Measurable φ := measurable_from_top
    exact ((measurable_fst.comp (measurable_pi_apply i))).prodMk
      (h.comp (measurable_snd.comp (measurable_pi_apply i)))
  · simp only [setL_other J _ _ hi]
    exact measurable_pi_apply i

lemma Bd_ampl_setL (cell : V → ι) (X : Finset V) (Ψ : Cfg V → ℂ) (J : ι)
    (φ : Finset V → Finset V) :
    Bd fun ω : ι → Label V => ampl cell X (setL J ω (φ (ω J).2)) Ψ := by
  obtain ⟨h, M, hM⟩ := Bd_ampl (ι := ι) cell X Ψ
  exact ⟨h.comp (measurable_setL J φ), M, fun ω => hM _⟩

lemma ampl_eq_zero_of_cellVec (cell : V → ι) (X : Finset V) (ω : ι → Label V) (Ψ : Cfg V → ℂ)
    (J : ι) (h : ¬((ω J).2 ⊆ cellSites cell X J ∧ 2 * (ω J).2.card ≤ (cellSites cell X J).card)) :
    ampl cell X ω Ψ = 0 := by
  unfold ampl
  refine Finset.sum_eq_zero fun σ _ => ?_
  have h0 : cellVec (cellSites cell X J) (ω J) σ = 0 := by
    unfold cellVec
    rw [ite_eq_right h]; rfl
  rw [Finset.prod_eq_zero (Finset.mem_univ J) h0, map_zero, zero_mul]

/-- The sum over the place of one flipped spin vanishes. -/
theorem ampl_zero_sum (cell : V → ι) (X : Finset V) (ω : ι → Label V) (Ψ : Cfg V → ℂ) (J : ι)
    (B : Finset V) :
    ∑ s ∈ cellSites cell X J \ B, ampl cell X (setL J ω (insert s B)) Ψ = 0 := by
  classical
  by_cases hB : B ⊆ cellSites cell X J ∧ 2 * B.card < (cellSites cell X J).card
  · unfold ampl
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [← Finset.sum_mul, ← map_sum]
    have h : ∀ s ∈ cellSites cell X J \ B,
        (∏ i, cellVec (cellSites cell X i) (setL J ω (insert s B) i) σ) =
          cellVec (cellSites cell X J) ((ω J).1, insert s B) σ *
            ∏ i ∈ Finset.univ.erase J, cellVec (cellSites cell X i) (ω i) σ := by
      intro s _
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ J), setL_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [setL_other J ω _ (Finset.ne_of_mem_erase hi)]
    rw [Finset.sum_congr rfl h, ← Finset.sum_mul,
      HubbardPlane.sum_cellVec_insert (cellSites cell X J) (ω J).1 B hB.1 hB.2 σ]
    simp
  · refine Finset.sum_eq_zero fun s hs => ?_
    obtain ⟨hsA, hsB⟩ := Finset.mem_sdiff.1 hs
    refine ampl_eq_zero_of_cellVec cell X _ Ψ J fun h => hB ?_
    rw [setL_self] at h
    have h1 : B ⊆ cellSites cell X J := (Finset.subset_insert s B).trans h.1
    have h2 := h.2
    simp only [Finset.card_insert_of_notMem hsB] at h2
    exact ⟨h1, by omega⟩

/-- The difference of the amplitudes along the hop between `x` and `y`. -/
theorem ampl_hop (cell : V → ι) (Y : Finset V) {x y : V} (hc : cell x = cell y) (hx : x ∉ Y)
    (hy : y ∉ Y) (ω : ι → Label V) (Ψ Φ : Cfg V → ℂ) :
    ampl cell (insert x Y) ω (fun σ => Ψ σ - Φ (swapCfg x y σ)) =
      ampl cell (insert x Y) ω Ψ -
        ampl cell (insert y Y)
          (setL (cell x) ω ((ω (cell x)).2.map (Equiv.swap x y).toEmbedding)) Φ := by
  rw [HubbardPlane.hh_ampl_sub]
  congr 1
  have h := HubbardPlane.hh_ampl_swap cell x y (HubbardPlane.hh_cell_swap hc) (insert x Y) ω Φ
  have hmap : (insert x Y).map (Equiv.swap x y).toEmbedding = insert y Y := by
    rw [Finset.map_insert, HubbardPlane.hh_map_fix hx hy]
    congr 1
    exact Equiv.swap_apply_left x y
  rw [hmap, HubbardPlane.hh_ren cell (insert y Y) hc ω
    (setL (cell x) ω ((ω (cell x)).2.map (Equiv.swap x y).toEmbedding))
    (fun i hi => (setL_other _ ω _ hi).symm) (by rw [setL_self]) (by rw [setL_self]) Φ] at h
  exact h

/-! ### Singlets -/

/-- **Equations (4.1) and (4.2)** for the cell `J` of the product. -/
theorem singlet_le_integral (cell : V → ι) (X : Finset V) (Ψ : Cfg V → ℂ) (hΨ : Dummy X Ψ) (J : ι)
    (D : Finset V) (hAD : cellSites cell X J ⊆ D) (hD : 2 ≤ D.card) (y : V)
    (hy : y ∈ cellSites cell X J) :
    (1 / (D.card : ℝ)) * ∑ z ∈ (cellSites cell X J).erase y, pairE y z Ψ ≤
      ∫ ω, (if y ∈ (ω J).2 then ‖ampl cell X ω Ψ‖ ^ 2 else 0) ∂allMeasure V ι +
      ∫ ω, ((ω J).2.card : ℝ) / (D.card : ℝ) * ‖ampl cell X ω Ψ‖ ^ 2 ∂allMeasure V ι := by
  classical
  set A := cellSites cell X J with hA
  set S : Op V := ∑ z ∈ A.erase y, pairOp y z with hS
  have h1 : ∑ z ∈ A.erase y, pairE y z Ψ = quad S Ψ := by
    rw [hS, oneCell_quad_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    exact ((pairOp_proj (Finset.ne_of_mem_erase hz).symm).2.2 Ψ).symm
  have h2 : quad S Ψ = ∑ ν ∈ Finset.range (A.card / 2 + 1),
      quad (S * spinProj A (A.card - 2 * ν)) Ψ := by
    rw [← oneCell_quad_sum, ← Finset.mul_sum, (spinProj_facts A).2.2.2, mul_one]
  have h3 : ∫ ω, (if y ∈ (ω J).2 then ‖ampl cell X ω Ψ‖ ^ 2 else 0) ∂allMeasure V ι =
      ∑ ν ∈ Finset.range (A.card / 2 + 1), ∑ B ∈ A.powersetCard ν,
        if y ∈ B then ∫ z, partNorm A (cellVec A (z, B)) Ψ ∂dirMeasure else 0 := by
    have hm : MeasurableSet {q : Label V | y ∈ q.2} :=
      measurable_snd (show MeasurableSet {B : Finset V | y ∈ B} from by trivial)
    rw [(integral_one_cell cell X Ψ hΨ J (fun q => y ∈ q.2) hm).2,
      ← oneCell_integral_set_filter A Ψ (fun B => y ∈ B)]
  have hν : ∀ ν : ℕ, Integrable (fun ω => if (ω J).2.card = ν then ‖ampl cell X ω Ψ‖ ^ 2 else 0)
      (allMeasure V ι) ∧ (ν ∈ Finset.range (A.card / 2 + 1) →
      ∫ ω, (if (ω J).2.card = ν then ‖ampl cell X ω Ψ‖ ^ 2 else 0) ∂allMeasure V ι =
        quad (spinProj A (A.card - 2 * ν)) Ψ) := by
    intro ν
    have hm : MeasurableSet {q : Label V | q.2.card = ν} :=
      measurable_snd (show MeasurableSet {B : Finset V | B.card = ν} from by trivial)
    have h := integral_one_cell cell X Ψ hΨ J (fun q => q.2.card = ν) hm
    refine ⟨h.1, fun hr => ?_⟩
    rw [h.2, oneCell_integral_card_filter A Ψ (fun n => n = ν), Finset.sum_ite_eq' _ ν,
      ite_eq_left hr]
  have h4 : ∫ ω, ((ω J).2.card : ℝ) / (D.card : ℝ) * ‖ampl cell X ω Ψ‖ ^ 2 ∂allMeasure V ι =
      ∑ ν ∈ Finset.range (A.card / 2 + 1), (ν : ℝ) / (D.card : ℝ) *
        quad (spinProj A (A.card - 2 * ν)) Ψ := by
    have hp : ∀ ω : ι → Label V, ((ω J).2.card : ℝ) / (D.card : ℝ) * ‖ampl cell X ω Ψ‖ ^ 2 =
        ∑ ν ∈ Finset.range (A.card / 2 + 1), (ν : ℝ) / (D.card : ℝ) *
          (if (ω J).2.card = ν then ‖ampl cell X ω Ψ‖ ^ 2 else 0) := by
      intro ω
      simp only [mul_ite, mul_zero]
      rw [Finset.sum_ite_eq]
      by_cases hr : (ω J).2.card ∈ Finset.range (A.card / 2 + 1)
      · rw [ite_eq_left hr]
      · rw [ite_eq_right hr, ampl_eq_zero_of_cellVec cell X ω Ψ J]
        · simp
        · rintro ⟨-, h⟩
          exact hr (Finset.mem_range.2 (by rw [← hA] at h; omega))
    rw [integral_congr_ae (Filter.Eventually.of_forall hp),
      integral_finsetSum _ fun ν _ => (hν ν).1.const_mul _]
    refine Finset.sum_congr rfl fun ν hr => ?_
    rw [integral_const_mul, (hν ν).2 hr]
  rw [h1, h2, h3, h4, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ν hr => ?_
  have hr' := Finset.mem_range.1 hr
  exact SquareTJ.Singlets.singlet_sector_div_card_le D A hAD hD y hy ν (by omega) Ψ

/-! ### Hops, integrated -/

section Family

variable (cell : V → ι) (Y : Finset V) (h : V → Cfg V → ℂ)

/-- The amplitude for the hole at `x`. -/
def amplH (ω : ι → Label V) (x : V) : ℂ := ampl cell (insert x Y) ω (h x)

lemma Bd_hop (J : ι) (x y : V) : Bd fun ω : ι → Label V =>
    amplH cell Y h (setL J ω ((ω J).2.map (Equiv.swap x y).toEmbedding)) y -
      amplH cell Y h ω x :=
  (Bd_ampl_setL cell (insert y Y) (h y) J fun B => B.map (Equiv.swap x y).toEmbedding).sub
    (Bd_ampl cell (insert x Y) (h x))

/-- The kinetic energy of one bond is the integral over the labels. -/
theorem integral_hop {x y : V} (hc : cell x = cell y) (hx : x ∉ Y) (hy : y ∉ Y)
    (hd : ∀ z, Dummy (insert z Y) (h z)) :
    ∫ ω, ‖amplH cell Y h (setL (cell x) ω ((ω (cell x)).2.map (Equiv.swap x y).toEmbedding)) y -
      amplH cell Y h ω x‖ ^ 2 ∂allMeasure V ι =
      sqn fun σ => h x σ - h y (swapCfg x y σ) := by
  have hdum : Dummy (insert x Y) fun σ => h x σ - h y (swapCfg x y σ) := by
    intro σ hσ
    have h1 : h x σ = 0 := hd x σ hσ
    have h2 : h y (swapCfg x y σ) = 0 := by
      apply hd y
      obtain ⟨z, hz, hz0⟩ := hσ
      rcases Finset.mem_insert.1 hz with h' | h'
      · refine ⟨y, Finset.mem_insert_self _ _, ?_⟩
        show σ (Equiv.swap x y y) ≠ 0
        rw [Equiv.swap_apply_right, ← h']
        exact hz0
      · refine ⟨z, Finset.mem_insert_of_mem h', ?_⟩
        show σ (Equiv.swap x y z) ≠ 0
        rw [Equiv.swap_apply_of_ne_of_ne (fun h'' : z = x => hx (by rw [← h'']; exact h'))
          (fun h'' : z = y => hy (by rw [← h'']; exact h'))]
        exact hz0
    show h x σ - h y (swapCfg x y σ) = 0
    rw [h1, h2, sub_zero]
  rw [← (integral_ampl cell (insert x Y) _ hdum).2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  show _ = ‖ampl cell (insert x Y) ω (fun σ => h x σ - h y (swapCfg x y σ))‖ ^ 2
  rw [ampl_hop cell Y hc hx hy ω (h x) (h y), norm_sub_rev]
  rfl

end Family

end SquareTJ.CrudeSinglet
