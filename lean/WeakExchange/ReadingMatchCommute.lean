-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ExteriorMany
public import WeakExchange.SmoothLabels
import Mathlib

/-!
# Commutation, common pre-spin refinement, and threshold monotonicity of exchange readings

Compares the phase-measurement exchange operators (`Outside.selCellOp`, `Measurement.meas`)
and the smooth functional-calculus exchange operators (`Reading.cellExMat`,
`LocalReading.smoothOp`), proving:
* exact factor-of-`d` normalization identity between `Reading.cellExMat` and `Outside.selCellOp`
  on every read cell;
* exact operator commutation between `Outside.selCellOp` / `Measurement.meas` and
  `LocalReading.smoothOp` on any family of cells of the same partition, together with a
  general symmetric sequential composition `LocalReading.seq` yielding their common pre-spin
  quantum refinement and exact two-sided marginals on singlet-commuting observables;
* monotonicity of `fullAt`, `emptyAt`, `eFull`, `eEmpty`, `rawEmptyVolume`, and `Exterior.empty`
  and antitonicity of `badAt`, `eBad`, `rawBadCharge`, and `Exterior.beta` under threshold
  enlargement.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.ReadingMatch

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.PhaseMeasure
open HubbardFerro HubbardSurface HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate

/-! ## Section 1: Sequential composition and commuting common refinement of `LocalReading` -/

section JointLocalReading

variable {V J₁ J₂ : Type} [Fintype V] [DecidableEq V] [Fintype J₁] [Fintype J₂]

/-- Sequential composition of two local readings on the same region `U`. -/
def seqLocalReading {U : Finset V} (M₁ : LocalReading U J₁) (M₂ : LocalReading U J₂) :
    LocalReading U (J₁ × J₂) where
  apply p ψ := M₂.apply p.2 (M₁.apply p.1 ψ)
  norm_sq ψ := by
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun j₁ _ => M₂.norm_sq (M₁.apply j₁ ψ)).trans (M₁.norm_sq ψ)
  preserves S hS ψ := by
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun j₁ _ => M₂.preserves S hS (M₁.apply j₁ ψ)).trans
      (M₁.preserves S hS ψ)

/-- Summing out the second reading in `seqLocalReading M₁ M₂` recovers `M₁` on norms
and on expectations of any singlet-commuting observable `S`. -/
theorem seqLocalReading_marginal_fst {U : Finset V}
    (M₁ : LocalReading U J₁) (M₂ : LocalReading U J₂)
    (j₁ : J₁) (ψ : Amp V) :
    (∑ j₂ : J₂, ‖(seqLocalReading M₁ M₂).apply (j₁, j₂) ψ‖ ^ 2) = ‖M₁.apply j₁ ψ‖ ^ 2 ∧
      ∀ (S : Amp V →L[ℂ] Amp V), (∀ u ∈ U, ∀ v ∈ U, Commute S (sing u v)) →
        (∑ j₂ : J₂, ⟪S ((seqLocalReading M₁ M₂).apply (j₁, j₂) ψ),
          (seqLocalReading M₁ M₂).apply (j₁, j₂) ψ⟫_ℂ) =
        ⟪S (M₁.apply j₁ ψ), M₁.apply j₁ ψ⟫_ℂ :=
  ⟨M₂.norm_sq (M₁.apply j₁ ψ), fun S hS => M₂.preserves S hS (M₁.apply j₁ ψ)⟩

/-- When `M₁` and `M₂` commute outcome-by-outcome, summing out the first reading in
`seqLocalReading M₁ M₂` recovers `M₂` on norms and on singlet-commuting expectations. -/
theorem seqLocalReading_marginal_snd_of_comm {U : Finset V}
    (M₁ : LocalReading U J₁) (M₂ : LocalReading U J₂)
    (hcomm : ∀ j₁ j₂ (φ : Amp V), M₂.apply j₂ (M₁.apply j₁ φ) = M₁.apply j₁ (M₂.apply j₂ φ))
    (j₂ : J₂) (ψ : Amp V) :
    (∑ j₁ : J₁, ‖(seqLocalReading M₁ M₂).apply (j₁, j₂) ψ‖ ^ 2) = ‖M₂.apply j₂ ψ‖ ^ 2 ∧
      ∀ (S : Amp V →L[ℂ] Amp V), (∀ u ∈ U, ∀ v ∈ U, Commute S (sing u v)) →
        (∑ j₁ : J₁, ⟪S ((seqLocalReading M₁ M₂).apply (j₁, j₂) ψ),
          (seqLocalReading M₁ M₂).apply (j₁, j₂) ψ⟫_ℂ) =
        ⟪S (M₂.apply j₂ ψ), M₂.apply j₂ ψ⟫_ℂ := by
  refine ⟨?_, fun S hS => ?_⟩
  · simp_rw [seqLocalReading, hcomm _ j₂ ψ]
    exact M₁.norm_sq (M₂.apply j₂ ψ)
  · simp_rw [seqLocalReading, hcomm _ j₂ ψ]
    exact M₁.preserves S hS (M₂.apply j₂ ψ)

end JointLocalReading

/-! ## Section 2: Exact factor-of-`d` normalization identity and phase-smooth commutation -/

section PhaseSmoothCommute

variable {d : Dim} {L l : ℕ} [NeZero L]

/-- On any read cell `D = fullCell l v i` (`isReadCell d L l v Y_zone i`), the smooth cell-exchange
operator `realOp (cellExMat (torusGraph d.toNat L) D)` equals `d.toReal` times the phase-reading
operator `Outside.selCellOp d L l v Y_zone i`. -/
theorem realOp_cellExMat_eq_dim_smul_selCellOp
    (v : Sites d L) (Y_zone : Region d L) {i : Sites d L}
    (hi : Outside.isReadCell d L l v Y_zone i) :
    LocalReading.realOp (Reading.cellExMat (torusGraph d.toNat L) (fullCell l v i)) =
      (d.toReal : ℂ) • Outside.selCellOp d L l v Y_zone i := by
  have hd_ne : d.toReal ≠ 0 := (Sec1.dim_toReal_pos d).ne'
  let D := fullCell l v i
  rw [LocalReading.realOp_cell]
  unfold Outside.selCellOp exOp
  have hsub : (∑ u ∈ D, ∑ w ∈ D,
        if (torusGraph d.toNat L).Adj u w then
          (((2 * (D.card : ℝ))⁻¹ : ℝ) : ℂ) • (sing u w : Amp (Sites d L) →L[ℂ] Amp (Sites d L))
        else 0) =
      ∑ u : Sites d L, ∑ w : Sites d L,
        (d.toReal : ℂ) • ((Outside.selCellWt d L l v Y_zone i u w : ℂ) •
          (sing u w : Amp (Sites d L) →L[ℂ] Amp (Sites d L))) := by
    rw [← Finset.sum_subset (Finset.subset_univ D)]
    · refine Finset.sum_congr rfl fun u hu => ?_
      have hui : cellIdx l v u = i := (Finset.mem_filter.mp hu).2
      rw [← Finset.sum_subset (Finset.subset_univ D)]
      · refine Finset.sum_congr rfl fun w hw => ?_
        have hwi : cellIdx l v w = i := (Finset.mem_filter.mp hw).2
        unfold Outside.selCellWt Outside.cellExWt
        rw [ite_eq_left hi]
        by_cases hadj : (torusGraph d.toNat L).Adj u w
        · have hcond : (torusGraph d.toNat L).Adj u w ∧
              cellIdx l v u = i ∧ cellIdx l v w = i := ⟨hadj, hui, hwi⟩
          rw [ite_eq_left hadj, ite_eq_left hcond, smul_smul]
          congr 1
          push_cast
          dsimp [D]
          have hd_c : (d.toReal : ℂ) ≠ 0 := by exact_mod_cast hd_ne
          field_simp [hd_c]
        · have hcond : ¬((torusGraph d.toNat L).Adj u w ∧
              cellIdx l v u = i ∧ cellIdx l v w = i) := fun h => hadj h.1
          rw [ite_eq_right hadj, ite_eq_right hcond, smul_smul,
            Complex.ofReal_zero, mul_zero, zero_smul ℂ (sing u w)]
      · intro w _ hw
        have hwi : cellIdx l v w ≠ i :=
          fun h => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩)
        have h0 : Outside.selCellWt d L l v Y_zone i u w = 0 := by
          unfold Outside.selCellWt Outside.cellExWt
          simp [hi, hwi]
        rw [h0, smul_smul, Complex.ofReal_zero, mul_zero, zero_smul ℂ (sing u w)]
    · intro u _ hu
      have hui : cellIdx l v u ≠ i :=
        fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
      refine Finset.sum_eq_zero fun w _ => ?_
      have h0 : Outside.selCellWt d L l v Y_zone i u w = 0 := by
        unfold Outside.selCellWt Outside.cellExWt
        simp [hi, hui]
      rw [h0, smul_smul, Complex.ofReal_zero, mul_zero, zero_smul ℂ (sing u w)]
  calc
    (((2 * (D.card : ℝ))⁻¹ : ℝ) : ℂ) •
        (∑ u ∈ D, ∑ w ∈ D,
          if (torusGraph d.toNat L).Adj u w then
            (sing u w : Amp (Sites d L) →L[ℂ] Amp (Sites d L))
          else 0)
      = ∑ u ∈ D, ∑ w ∈ D,
          if (torusGraph d.toNat L).Adj u w then
            (((2 * (D.card : ℝ))⁻¹ : ℝ) : ℂ) • (sing u w : Amp (Sites d L) →L[ℂ] Amp (Sites d L))
          else 0 := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs <;> simp [_root_.smul_zero]
    _ = ∑ u : Sites d L, ∑ w : Sites d L,
          (d.toReal : ℂ) • ((Outside.selCellWt d L l v Y_zone i u w : ℂ) •
            (sing u w : Amp (Sites d L) →L[ℂ] Amp (Sites d L))) := hsub
    _ = (d.toReal : ℂ) •
          (∑ u : Sites d L, ∑ w : Sites d L,
            (Outside.selCellWt d L l v Y_zone i u w : ℂ) • sing u w) := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun u _ => (Finset.smul_sum ..).symm

/-- Outside read cells (`¬ isReadCell`), `Outside.selCellOp` is zero; on read cells it is
`d⁻¹` times `realOp (cellExMat ...)`. -/
theorem selCellOp_eq_inv_dim_smul_realOp_cellExMat
    (v : Sites d L) (Y_zone : Region d L) (i : Sites d L) :
    Outside.selCellOp d L l v Y_zone i =
      if Outside.isReadCell d L l v Y_zone i then
        (((d.toReal)⁻¹ : ℝ) : ℂ) •
          LocalReading.realOp (Reading.cellExMat (torusGraph d.toNat L) (fullCell l v i))
      else 0 := by
  by_cases hi : Outside.isReadCell d L l v Y_zone i
  · rw [ite_eq_left hi, realOp_cellExMat_eq_dim_smul_selCellOp v Y_zone hi, smul_smul]
    have hd_ne : d.toReal ≠ 0 := (Sec1.dim_toReal_pos d).ne'
    have h1 : (((d.toReal)⁻¹ : ℝ) : ℂ) * (d.toReal : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hd_ne, Complex.ofReal_one]
    rw [h1, one_smul]
  · rw [ite_eq_right hi]
    unfold Outside.selCellOp exOp
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun w _ => ?_
    have h0 : Outside.selCellWt d L l v Y_zone i u w = 0 := by
      unfold Outside.selCellWt
      exact ite_eq_right hi
    rw [h0, Complex.ofReal_zero, zero_smul ℂ (sing u w)]

/-- Every selective cell-exchange operator `Outside.selCellOp d L l v Y_zone i` commutes with
`LocalReading.realOp (Reading.cellExMat (torusGraph d.toNat L) (fullCell l v j))` for all `i, j`
of the same regular partition `(l, v)` (including `i = j`). -/
lemma commute_selCellOp_realOp_fullCell
    (v : Sites d L) (Y_zone : Region d L) (i j : Sites d L) :
    Commute (Outside.selCellOp d L l v Y_zone i)
      (LocalReading.realOp (Reading.cellExMat (torusGraph d.toNat L) (fullCell l v j))) := by
  rw [selCellOp_eq_inv_dim_smul_realOp_cellExMat]
  by_cases hi : Outside.isReadCell d L l v Y_zone i
  · rw [ite_eq_left hi]
    apply Commute.smul_left
    by_cases hij : i = j
    · subst hij
      exact Commute.refl _
    · rw [LocalReading.realOp_cell, LocalReading.realOp_cell]
      apply Commute.smul_left
      apply Commute.smul_right
      refine Commute.sum_left _ _ _ fun u₁ hu₁ => Commute.sum_left _ _ _ fun u₂ hu₂ => ?_
      refine Commute.sum_right _ _ _ fun w₁ hw₁ => Commute.sum_right _ _ _ fun w₂ hw₂ => ?_
      split_ifs with h1 h2
      · have hne : ∀ p ∈ fullCell l v i, ∀ q ∈ fullCell l v j, q ≠ p := by
          intro p hp q hq heq
          subst heq
          exact hij ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2)
        exact sing_comm_sing (hne u₁ hu₁ w₁ hw₁) (hne u₂ hu₂ w₁ hw₁)
          (hne u₁ hu₁ w₂ hw₂) (hne u₂ hu₂ w₂ hw₂)
      · exact Commute.zero_right _
      · exact Commute.zero_left _
      · exact Commute.zero_left _
  · rw [ite_eq_right hi]
    exact Commute.zero_left _

/-- If every `D ∈ P` is a cell `fullCell l v j` of the partition `(l, v)` and `P` is pairwise
disjoint, then every `Outside.selCellOp d L l v Y_zone i` commutes with every smooth reading
operator `LocalReading.smoothOp τ P s_sm`. -/
theorem commute_selCellOp_smoothOp
    {τ : ℝ} {P : Finset (Region d L)}
    (hP : (P : Set (Region d L)).PairwiseDisjoint id)
    (v : Sites d L) (hcells : ∀ D ∈ P, ∃ j : Sites d L, D = fullCell l v j)
    (Y_zone : Region d L) (i : Sites d L) (s_sm : Reading.ReadOutcome d L τ P) :
    Commute (Outside.selCellOp d L l v Y_zone i) (LocalReading.smoothOp τ P s_sm) := by
  let S := Outside.selCellOp d L l v Y_zone i
  let f := fun D => Reading.torusReadTheta τ (Reading.extendWindow s_sm D)
  let A := Reading.cellExMat (torusGraph d.toNat L)
  have hcomm : ∀ D ∈ P, Commute S (LocalReading.realOp (A D)) := by
    intro D hD
    obtain ⟨j, rfl⟩ := hcells D hD
    exact commute_selCellOp_realOp_fullCell v Y_zone i j
  have hc : ∀ D ∈ P, Commute S (LocalReading.realOp (Reading.realCfc (f D) (A D))) := by
    intro D hD
    unfold LocalReading.realOp
    rw [Reading.realCfc_map_ofReal _ (Reading.cellExMat_isSymm _ _),
      Reading.toEuclideanCLM_cfc _ _
        (Reading.isSelfAdjoint_map_ofReal (Reading.cellExMat_isSymm _ _))
        (Reading.readTheta_contDiff _ _ _).continuous]
    exact ((hcomm D hD).symm.cfc_real _).symm
  unfold LocalReading.smoothOp Reading.readConfMat
  rw [dite_eq_left hP]
  refine P.noncommProd_induction _ _ (fun M => Commute S (LocalReading.realOp M)) ?_ ?_ hc
  · intro M₁ M₂ h₁ h₂
    rw [LocalReading.realOp_mul]
    exact h₁.mul_right h₂
  · have he : LocalReading.realOp
        (1 : Matrix (TJConf (Sites d L)) (TJConf (Sites d L)) ℝ) = 1 := by
      unfold LocalReading.realOp
      have heq : (1 : Matrix (TJConf (Sites d L)) (TJConf (Sites d L)) ℝ).map
          Complex.ofReal = 1 := by
        ext a b; simp [Matrix.one_apply, apply_ite Complex.ofReal]
      rw [heq, map_one]
    rw [he]
    exact Commute.one_right _

/-- Exact outcome-by-outcome commutation between the phase-measurement Kraus operator
`Measurement.meas (Outside.selCellOp d L l v Y_zone) s_ph` (`Outside.readAmp`) and the smooth
functional-calculus Kraus operator `LocalReading.smoothOp τ P s_sm` on any cell subfamily `P`
of the same regular partition `(l, v)`. -/
theorem smoothOp_meas_selCellOp_comm
    {N : ℕ} [NeZero N] {τ : ℝ} {P : Finset (Region d L)}
    (hP : (P : Set (Region d L)).PairwiseDisjoint id)
    (v : Sites d L) (hcells : ∀ D ∈ P, ∃ j : Sites d L, D = fullCell l v j)
    (Y_zone : Region d L)
    (s_ph : Sites d L → ZMod N) (s_sm : Reading.ReadOutcome d L τ P)
    (ψ : Amp (Sites d L)) :
    LocalReading.smoothOp τ P s_sm
        (meas (Outside.selCellOp d L l v Y_zone) s_ph ψ) =
      meas (Outside.selCellOp d L l v Y_zone) s_ph
        (LocalReading.smoothOp τ P s_sm ψ) :=
  commute_meas (fun i => (commute_selCellOp_smoothOp hP v hcells Y_zone i s_sm).symm) s_ph ψ

/-- `Outside.selCellWt` packaged as a `LocalReading` on `Y_zone`. -/
def selectivePhaseReading {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (v : Sites d L) (Y_zone : Region d L) :
    LocalReading Y_zone (Sites d L → ZMod N) :=
  LocalReading.phase hN Y_zone (Outside.selCellWt d L l v Y_zone) (by
    intro i x y hne
    unfold Outside.selCellWt Outside.cellExWt at hne
    by_cases hi : Outside.isReadCell d L l v Y_zone i
    · rw [ite_eq_left hi] at hne
      by_cases hc : (torusGraph d.toNat L).Adj x y ∧ cellIdx l v x = i ∧ cellIdx l v y = i
      · exact ⟨hi.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hc.2.1⟩),
          hi.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hc.2.2⟩)⟩
      · exact (hne (ite_eq_right hc)).elim
    · exact (hne (ite_eq_right hi)).elim)

lemma selectivePhaseReading_apply_cplx {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (v : Sites d L) (Y_zone : Region d L) (s : Sites d L → ZMod N) (f : Wave d L) :
    (selectivePhaseReading (l := l) hN v Y_zone).apply s (cplx f) =
      Outside.readAmp d L l N v Y_zone s f := rfl

variable {Y_zone : Region d L}

/-- Commuting common pre-spin quantum refinement of the selective phase reading and smooth reading
on `Y_zone` whenever every `D ∈ P` is a cell `fullCell l v j ⊆ Y_zone`. Both marginals on norms
and on all observables commuting with singlets in `Y_zone` (including all hole-position
observables) agree identically with the separate phase and smooth readings. -/
def jointPhaseSmoothReading {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {τ : ℝ} (hτ : 0 < τ) {P : Finset (Region d L)}
    (hP : (P : Set (Region d L)).PairwiseDisjoint id)
    (hPY : ∀ D ∈ P, D ⊆ Y_zone)
    (v : Sites d L) :
    LocalReading Y_zone ((Sites d L → ZMod N) × Reading.ReadOutcome d L τ P) :=
  seqLocalReading (selectivePhaseReading (l := l) hN v Y_zone)
    (LocalReading.smooth hτ hP hPY)

theorem jointPhaseSmoothReading_marginals {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {τ : ℝ} (hτ : 0 < τ) {P : Finset (Region d L)}
    (hP : (P : Set (Region d L)).PairwiseDisjoint id)
    (hPY : ∀ D ∈ P, D ⊆ Y_zone)
    (v : Sites d L) (hcells : ∀ D ∈ P, ∃ j : Sites d L, D = fullCell l v j)
    (ψ : Amp (Sites d L)) :
    let J := jointPhaseSmoothReading (l := l) hN hτ hP hPY v
    (∀ s_ph, (∑ s_sm, ‖J.apply (s_ph, s_sm) ψ‖ ^ 2) =
        ‖meas (Outside.selCellOp d L l v Y_zone) s_ph ψ‖ ^ 2) ∧
    (∀ s_sm, (∑ s_ph, ‖J.apply (s_ph, s_sm) ψ‖ ^ 2) =
        ‖LocalReading.smoothOp τ P s_sm ψ‖ ^ 2) ∧
    (∀ (S : Amp (Sites d L) →L[ℂ] Amp (Sites d L)),
      (∀ u ∈ Y_zone, ∀ w ∈ Y_zone, Commute S (sing u w)) →
      (∀ s_ph, (∑ s_sm, ⟪S (J.apply (s_ph, s_sm) ψ), J.apply (s_ph, s_sm) ψ⟫_ℂ) =
          ⟪S (meas (Outside.selCellOp d L l v Y_zone) s_ph ψ),
            meas (Outside.selCellOp d L l v Y_zone) s_ph ψ⟫_ℂ) ∧
      (∀ s_sm, (∑ s_ph, ⟪S (J.apply (s_ph, s_sm) ψ), J.apply (s_ph, s_sm) ψ⟫_ℂ) =
          ⟪S (LocalReading.smoothOp τ P s_sm ψ),
            LocalReading.smoothOp τ P s_sm ψ⟫_ℂ)) := by
  intro J
  have hcomm : ∀ s_ph s_sm (φ : Amp (Sites d L)),
      (LocalReading.smooth hτ hP hPY).apply s_sm
        ((selectivePhaseReading (l := l) hN v Y_zone).apply s_ph φ) =
      (selectivePhaseReading (l := l) hN v Y_zone).apply s_ph
        ((LocalReading.smooth hτ hP hPY).apply s_sm φ) :=
    fun s_ph s_sm φ => smoothOp_meas_selCellOp_comm hP v hcells Y_zone s_ph s_sm φ
  refine ⟨fun s_ph => (seqLocalReading_marginal_fst _ _ s_ph ψ).1,
    fun s_sm => (seqLocalReading_marginal_snd_of_comm _ _ hcomm s_sm ψ).1,
    fun S hS =>
      ⟨fun s_ph => (seqLocalReading_marginal_fst _ _ s_ph ψ).2 S hS,
       fun s_sm => (seqLocalReading_marginal_snd_of_comm _ _ hcomm s_sm ψ).2 S hS⟩⟩

end PhaseSmoothCommute

/-! ## Section 3: Enlarged-threshold monotonicity of cell predicates and raw observables -/

section ThresholdMonotonicity

variable {d : Dim} {L : ℕ} [NeZero L]

lemma fullAt_mono_eta (p : Pair d L) (Ω B : Region d L) (R : ℝ)
    {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) (h : p.fullAt Ω R η₁ B) :
    p.fullAt Ω R η₂ B := by
  rcases h with ⟨h1, χ, hχ, h2, h3⟩
  exact ⟨h1.trans hη, χ, hχ, h2.trans hη, h3.trans hη⟩

lemma emptyAt_mono_eta (p : Pair d L) (Ω B : Region d L) (R : ℝ)
    {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) (h : p.emptyAt Ω R η₁ B) :
    p.emptyAt Ω R η₂ B :=
  ⟨h.1.trans hη, h.2.trans hη⟩

lemma badAt_anti_eta (p : Pair d L) (Ω B : Region d L) (R : ℝ)
    {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) (h : p.badAt Ω R η₂ B) :
    p.badAt Ω R η₁ B :=
  ⟨fun hf => h.1 (fullAt_mono_eta p Ω B R hη hf),
   fun he => h.2 (emptyAt_mono_eta p Ω B R hη he)⟩

lemma eFull_mono_eta (p : Pair d L) (E B : Region d L) (R : ℝ)
    {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) (h : p.eFull R η₁ E B) :
    p.eFull R η₂ E B := by
  rcases h with ⟨χ, hχ, h1, h2⟩
  exact ⟨χ, hχ, h1.trans hη, h2.trans hη⟩

lemma eEmpty_mono_eta (p : Pair d L) (E B : Region d L)
    {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) (h : p.eEmpty η₁ E B) :
    p.eEmpty η₂ E B :=
  h.trans hη

lemma eBad_anti_eta (p : Pair d L) (E B : Region d L) (R : ℝ)
    {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) (h : p.eBad R η₂ E B) :
    p.eBad R η₁ E B :=
  ⟨fun hf => h.1 (eFull_mono_eta p E B R hη hf),
   fun he => h.2 (eEmpty_mono_eta p E B hη he)⟩

/-- Enlarging the cell threshold `η` decreases `K.rawBadCharge`. -/
theorem rawBadCharge_anti_eta {R w : ℝ} (K : Cells d L R w)
    {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) (p : Pair d L) (Ω Y : Region d L) :
    K.rawBadCharge η₂ p Ω Y ≤ K.rawBadCharge η₁ p Ω Y := by
  classical
  unfold Cells.rawBadCharge
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases h2 : p.badAt Ω R η₂ (K.large z)
  · rw [ite_eq_left h2, ite_eq_left (badAt_anti_eta p Ω (K.large z) R hη h2)]
  · rw [ite_eq_right h2]
    split_ifs
    · exact add_nonneg zero_le_one (p.localTrace_nonneg _)
    · exact le_rfl

/-- Enlarging the cell threshold `η` increases `K.rawEmptyVolume` (`R > 0`). -/
theorem rawEmptyVolume_mono_eta {R w : ℝ} (hR : 0 < R) (K : Cells d L R w)
    {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) (p : Pair d L) (Ω Y : Region d L) :
    K.rawEmptyVolume η₁ p Ω Y ≤ K.rawEmptyVolume η₂ p Ω Y := by
  classical
  unfold Cells.rawEmptyVolume
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases h1 : p.emptyAt Ω R η₁ (K.large z)
  · rw [ite_eq_left h1, ite_eq_left (emptyAt_mono_eta p Ω (K.large z) R hη h1)]
  · rw [ite_eq_right h1]
    split_ifs
    · unfold vol; positivity
    · exact le_rfl

/-- `Outside.untruncBadCharge` coincides definitionally/extensionally with `Cells.rawBadCharge`. -/
lemma untruncBadCharge_eq_rawBadCharge {R w : ℝ} (K : Cells d L R w) (η : ℝ)
    (Ω : Region d L) (p : Pair d L) (Y : Region d L) :
    Outside.untruncBadCharge K η Ω p Y = K.rawBadCharge η p Ω Y := rfl

/-- `Outside.untruncEmptyVolume` coincides with `Cells.rawEmptyVolume`. -/
lemma untruncEmptyVolume_eq_rawEmptyVolume {R w : ℝ} (K : Cells d L R w) (η : ℝ)
    (Ω : Region d L) (p : Pair d L) (Y : Region d L) :
    Outside.untruncEmptyVolume K η Ω p Y = K.rawEmptyVolume η p Ω Y := rfl

/-- Enlarging `η` decreases `Exterior.beta`. -/
theorem exterior_beta_anti_eta {q l N : ℕ} [NeZero N] {R w : ℝ}
    (K : Cells d L R w) (τ : ℝ) {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂)
    (u : Sites d L → Kind) (f : Wave d L) (a : Sites d L) :
    Exterior.beta q l N K τ η₂ u f a ≤ Exterior.beta q l N K τ η₁ u f a := by
  unfold Exterior.beta Outside.betaMean
  let Z := Outside.nonVoidZone d L q u
  refine Outside.labelMean_le (Outside.unifSiteLaw d L) Z f _ _
    (fun v s => Outside.integrable_spinLabelWeight_untruncBadCharge K (2 * η₂) v _ _ _)
    (fun v s => Outside.integrable_spinLabelWeight_untruncBadCharge K (2 * η₁) v _ _ _)
    fun v s ω _ => ?_
  unfold Outside.betaObs
  rw [untruncBadCharge_eq_rawBadCharge, untruncBadCharge_eq_rawBadCharge]
  exact rawBadCharge_anti_eta K (by linarith) _ _ _

/-- Enlarging `η` increases `Exterior.empty` (`R > 0`). -/
theorem exterior_empty_mono_eta {q l N : ℕ} [NeZero N] {R w : ℝ} (hR : 0 < R)
    (K : Cells d L R w) (τ : ℝ) {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂)
    (u : Sites d L → Kind) (f : Wave d L) (a : Sites d L) :
    Exterior.empty q l N K τ η₁ u f a ≤ Exterior.empty q l N K τ η₂ u f a := by
  unfold Exterior.empty
  let Z := Outside.nonVoidZone d L q u
  refine Outside.labelMean_le (Outside.unifSiteLaw d L) Z f _ _
    (fun v s => Outside.integrable_spinLabelWeight_untruncEmptyVolume hR K (2 * η₁) v _ _ _)
    (fun v s => Outside.integrable_spinLabelWeight_untruncEmptyVolume hR K (2 * η₂) v _ _ _)
    fun v s ω _ => ?_
  unfold Outside.vEmptyObs
  rw [untruncEmptyVolume_eq_rawEmptyVolume, untruncEmptyVolume_eq_rawEmptyVolume]
  exact rawEmptyVolume_mono_eta hR K (by linarith) _ _ _

end ThresholdMonotonicity

end WeakExchange.ReadingMatch
