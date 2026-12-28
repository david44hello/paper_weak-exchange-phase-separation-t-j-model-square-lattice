-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CollarFarStrip2D
import Mathlib

/-! # Retained holes on arbitrary exterior cells in Section 15 -/

@[expose] public section
noncomputable section
namespace SquareTJ.Collar2D.SparseKeep
open WeakExchange WeakExchange.TruncatedPair WeakExchange.HotCubes

open HubbardCoexistence HubbardFerro HubbardSurface GluePrice HotCubes TruncatedPair
open scoped BigOperators Matrix

variable {d : Dim} {L kc : ℕ} [NeZero L] {R w ς ζ μ η : ℝ}
  {I Y : Region d L}

/-- An extension of the exterior scalar multiplier through the interface.
The two regions can be chosen independently. -/
def weight (R w : ℝ) (I N S₀ : Region d L) (x : Sites d L) : ℝ :=
  keepWeight R w I N x * globalChiS R S₀ x

lemma weight_range (R w : ℝ) (I N S₀ : Region d L) (x : Sites d L) :
    0 ≤ weight R w I N S₀ x ∧ weight R w I N S₀ x ≤ 1 := by
  have hk := keepWeight_mem_Icc R w I N x
  have hc := globalChiS_mem_Icc R S₀ x
  exact ⟨mul_nonneg hk.1 hc.1, (mul_le_of_le_one_right hk.1 hc.2).trans hk.2⟩

lemma weight_step (hr : 0 < R) (hw : 2 ≤ w) (I N S₀ : Region d L)
    (a : Fin d.toNat) (x : Sites d L) :
    |R * (weight R w I N S₀ (x + Pi.single a 1) - weight R w I N S₀ x)| ≤
      hotKeepLipConst := by
  let y := x + Pi.single a 1
  have hxy : torusMaxDist x y ≤ 1 := torusMaxDist_add_single_le_one x a
  have hp := abs_mul_sub_mul_le_of_Icc (keepWeight_mem_Icc R w I N x)
    (globalChiS_mem_Icc R S₀ y) (a₂ := keepWeight R w I N y) (b₁ := globalChiS R S₀ x)
  rw [abs_mul, abs_of_pos hr, abs_sub_comm]
  refine (mul_le_mul_of_nonneg_left hp hr.le).trans ?_
  rw [mul_add]
  exact add_le_add (keepWeight_lipschitz_global hr hw I N hxy)
    (globalChiS_lipschitz_step hr S₀ hxy)

/-- The unmodulated Whitney factor on the exterior. -/
def smooth (ς : ℝ) (kc : ℕ) (I : Region d L) (p : Pair d L) : Kernel d L :=
  smoothedFactor d ς kc Iᶜ
    (fun x => textureMatrix WeakExchange.textureCutoff
      (Whitney.whitneyS d L ς kc Iᶜ (fun y => blochVec (p.χ y)) x)) p.F

lemma retained_exterior (hi : I.Nonempty) (R w ς : ℝ) (kc : ℕ)
    (N S₀ : Region d L) (p : Pair d L) {x : Sites d L} (hx : x ∈ Iᶜ)
    (i : Fin 2) (k : Orb d L) :
    retained R w ς kc I N S₀ p (x,i) k =
      (scalarSiteDiag d L (weight R w I N S₀) * smooth ς kc I p) (x,i) k := by
  have hφ : collarPhi R w I N x = keepWeight R w I N x := by
    simp only [collarPhi, ite_eq_left hx, intDist_eq hi, g_eq, keepWeight]
    rfl
  rw [retained, kernel, PatchSlow.retainedFactor_exterior_eq_smoothedFactor
    isRadialCutoff_smooth ς kc I _ _ p hx, scalarSiteDiag_mul_apply,
    scalarSiteDiag_mul_apply, hφ, HotNearQ.interiorCutoff_eq_globalChiS, mul_comm (globalChiS R S₀ x)]
  rfl

/-- Every forward bond based in this set has both endpoints in the exterior. -/
theorem retained_grad_eq (hi : I.Nonempty) (R w ς : ℝ) (kc : ℕ)
    (N S₀ : Region d L) (p : Pair d L) {r : ℝ} (hr : 1 < r)
    (hY : Y ⊆ away d r I) :
    smoothedGradEnergy d R Y (retained R w ς kc I N S₀ p) =
      smoothedGradEnergy d R Y (scalarSiteDiag d L (weight R w I N S₀) * smooth ς kc I p) := by
  unfold smoothedGradEnergy
  refine congrArg (R^2 * ·) (Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun x hx => ?_)
  have hx' : x ∈ away d r (Iᶜ)ᶜ := by rw [compl_compl]; exact hY hx
  have he := mem_of_away_compl (zero_lt_one.trans hr) hx'
  have he' := mem_of_away_compl (sub_pos.mpr hr) (step_mem_away_of_away hx' a)
  simp only [retained_exterior hi R w ς kc N S₀ p he, retained_exterior hi R w ς kc N S₀ p he']

private lemma smooth_bounds (hR : 1 ≤ R) (hw : 2 ≤ w)
    (hς : 0 < ς) (hs : ς ≤ 1) (hζ : 0 < ζ) (hζR : 2 ≤ ζ * R)
    (hL : 2 ^ kc ∣ L) (hlo : ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ))
    (hhi : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R) (hreach : ((2 ^ kc : ℕ) : ℝ) + 1 ≤ R)
    (K : Cells d L R w) (z : Sites d L) (I : Region d L) (p : Pair d L) :
    let A := K.box z ∩ away d ((7/2) * ζ * R) I
    let G := smooth ς kc I p
    let cK := (2 : ℝ) ^ (d.toNat + 1) / (ς * ζ)
    smoothedMass d A G ≤ p.localTrace (K.large z ∩ Iᶜ) ∧
    smoothedGradEnergy d R A G ≤
      (d.toNat : ℝ) * (((16 : ℝ) + 5) * cK) ^ 2 * p.localTrace (K.large z ∩ Iᶜ) := by
  intro A G cK
  have hr := zero_lt_one.trans_le hR
  have hB : A ⊆ away d (R + 1) (K.large z)ᶜ := by
    refine Finset.inter_subset_left.trans ((K.box_subset_away_large_compl z).trans ?_)
    exact away_mono_dist (by linarith only [hR, mul_le_mul_of_nonneg_right hw hr.le]) _
  have hE : A ⊆ away d (3 * ζ * R + 1) (Iᶜ)ᶜ := by
    rw [compl_compl]
    exact Finset.inter_subset_right.trans (away_mono_dist (by linarith only [hζR]) _)
  have hn : ∀ y ∈ K.large z ∩ Iᶜ, WeakExchange.euclidNorm3 (blochVec (p.χ y)) ≤ 1 :=
    fun y _ => (euclidNorm3_blochVec_unit (p.unit y)).le
  rw [p.localTrace_eq_re_trace_block]
  constructor
  · have hB' := hB.trans (away_mono_dist
      (show ((2 ^ kc : ℕ) : ℝ) ≤ R + 1 by linarith only [hreach]) _)
    exact arbitrary_cell_mass_le (ς := ς) (E := Iᶜ) hL hB'
      (fun x _ ψ => textureMatrix_contracts textureCutoff_mem_Icc
        (fun _ hu => textureCutoff_eq_zero hu) _ ψ) p.F
  · exact arbitrary_cell_grad_le (Lϑ := 16) hς hs hζ hr (by linarith only [hζR]) (by norm_num)
      textureCutoff_mem_Icc (fun _ hu => textureCutoff_eq_zero hu) abs_textureCutoff_sub_le
      hL hlo hhi hreach hB hE hn p.F

/-- Modulate only after fixing the Whitney scale. The parameter of
`cellHoleExcess` here specifies the summation set, independently of the kernel. -/
private lemma modulated_bound (hr : 0 < R) (hw : 2 ≤ w) (ζ : ℝ)
    (K : Cells d L R w) (z : Sites d L) (I N S₀ : Region d L) (G : Kernel d L) :
    let A := K.box z ∩ away d ((7/2) * ζ * R) I
    smoothedGradEnergy d R A (scalarSiteDiag d L (weight R w I N S₀) * G) ≤
      2 * smoothedGradEnergy d R A G +
        2 * (d.toNat : ℝ) * hotKeepLipConst ^ 2 * smoothedMass d A G := by
  have h := cellHoleExcess_le_simple (ζ := 7/8 * ζ) (μ := 0) (z_K := z)
    hr hotKeepLipConst_nonneg K I G (weight_range R w I N S₀)
    (fun a x _ => weight_step hr hw I N S₀ a x)
  simpa only [cellHoleExcess, show (4 : ℝ) * (7/8 * ζ) = 7/2 * ζ by ring,
    zero_mul, sub_zero, abs_zero, add_zero] using h

/-- A uniform constant for the gradient and for the retained part of the price. -/
lemma hotSimpleConst_pos (d : Dim) (ς ζ : ℝ) : 0 < hotSimpleConst d ς ζ 16 := by
  unfold hotSimpleConst
  positivity

/-- The gradient on any subset of the far cell is paid by the trace in the
exterior part of the enlarged cell. The half-layer covers the one-step shift. -/
theorem retained_grad_le_of_reach (hi : I.Nonempty) (hR : 1 ≤ R) (hw : 2 ≤ w)
    (hς : 0 < ς) (hs : ς ≤ 1) (hζ : 0 < ζ) (hrζ : 2 / ζ ≤ R)
    (hL : 2 ^ kc ∣ L) (hlo : ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ))
    (hhi : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R) (hreach : ((2 ^ kc : ℕ) : ℝ) + 1 ≤ R)
    (K : Cells d L R w) (z : Sites d L) (N S₀ : Region d L) (p : Pair d L)
    (hY : Y ⊆ K.box z ∩ away d ((7/2) * ζ * R) I) :
    smoothedGradEnergy d R Y (retained R w ς kc I N S₀ p) ≤
      hotSimpleConst d ς ζ 16 * p.localTrace (K.large z ∩ Iᶜ) := by
  let A := K.box z ∩ away d ((7/2) * ζ * R) I
  have hζR : 2 ≤ ζ * R := by rw [mul_comm]; exact (div_le_iff₀ hζ).mp hrζ
  have hsub : smoothedGradEnergy d R Y (retained R w ς kc I N S₀ p) ≤
      smoothedGradEnergy d R A (retained R w ς kc I N S₀ p) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ =>
      Finset.sum_le_sum_of_subset_of_nonneg hY fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg R)
  refine hsub.trans ?_
  rw [retained_grad_eq hi R w ς kc N S₀ p (show 1 < 7/2 * ζ * R by linarith only [hζR])
    Finset.inter_subset_right]
  obtain ⟨hm, hg⟩ := smooth_bounds hR hw hς hs hζ hζR hL hlo hhi hreach K z I p
  refine (modulated_bound (zero_lt_one.trans_le hR) hw ζ K z I N S₀ (smooth ς kc I p)).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hg zero_le_two)
    (mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤
      2 * (d.toNat : ℝ) * hotKeepLipConst ^ 2))).trans ?_
  unfold hotSimpleConst
  dsimp only
  linarith only [NearSurface.localTrace_nonneg p (K.large z ∩ Iᶜ)]

/-- Section 15 arbitrary-cell gradient estimate with the same scale hypotheses
as the simple cell bounds, on the complement of the closed `7 ζ R / 2` layer. -/
theorem retained_grad_le (hi : I.Nonempty) (hw : 2 ≤ w)
    (hς : 0 < ς) (hs : ς ≤ 1) (hζ : 0 < ζ) (hz : ζ ≤ 1/200) (hrζ : 2 / ζ ≤ R)
    (hL : 2 ^ kc ∣ L) (hlo : ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ))
    (hhi : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (K : Cells d L R w) (z : Sites d L) (N S₀ : Region d L) (p : Pair d L)
    (hY : Y ⊆ K.box z ∩ (Iᶜ \ thicken d ((7/2) * ζ * R) I)) :
    smoothedGradEnergy d R Y (retained R w ς kc I N S₀ p) ≤
      hotSimpleConst d ς ζ 16 * p.localTrace (K.large z) := by
  have hr := (div_pos two_pos hζ).trans_le hrζ
  have hlarge : 400 ≤ R := by
    linarith only [(div_le_iff₀ hζ).mp hrζ, mul_le_mul_of_nonneg_right hz hr.le]
  have hreach : ((2 ^ kc : ℕ) : ℝ) + 1 ≤ R := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul hs hz hζ.le zero_le_one) hr.le
    linarith only [h, hhi, hlarge]
  have hy : Y ⊆ K.box z ∩ away d ((7/2) * ζ * R) I := by
    intro x hx
    obtain ⟨hb, he⟩ := Finset.mem_inter.mp (hY hx)
    refine Finset.mem_inter.mpr ⟨hb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro y hy
    exact le_of_not_ge fun h => (Finset.mem_sdiff.mp he).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy, h⟩)
  exact (retained_grad_le_of_reach hi (by linarith only [hlarge]) hw hς hs hζ hrζ hL hlo hhi
    hreach K z N S₀ p hy).trans (mul_le_mul_of_nonneg_left
      (NearSurface.localTrace_mono p Finset.inter_subset_left) (hotSimpleConst_nonneg _ _ _ _))

section Price

open JointState
open scoped Classical

variable {J : Region .d2 L}

/-- The retained part of a cell price. The chemical potential can only lower
the upper bound, so no upper bound on `R^2 * μ` is needed. -/
theorem farPrice_le_trace (hi : J.Nonempty) (hsc : SpinScales .d2 L R w ς ζ η kc)
    (hrζ : 2 / ζ ≤ R) (hμ : 0 ≤ μ) (K : Cells .d2 L R w) (z : Sites .d2 L)
    (N S₀ : Region .d2 L) (p : Pair .d2 L) :
    farPrice R μ (retained R w ς kc J N S₀ p) (farBox K J ζ z) ≤
      hotSimpleConst .d2 ς ζ 16 * p.localTrace (K.large z) := by
  have hg := retained_grad_le_of_reach hi hsc.hR (by linarith only [hsc.hw]) hsc.hς
    hsc.small.le hsc.hζ hrζ hsc.divides hsc.lower hsc.upper hsc.reach
    K z N S₀ p (farBox_away K J ζ z)
  have hm : 0 ≤ smoothedMass .d2 (farBox K J ζ z) (retained R w ς kc J N S₀ p) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact (sub_le_self _ (mul_nonneg (mul_nonneg (sq_nonneg R) hμ) hm)).trans
    (hg.trans (mul_le_mul_of_nonneg_left (NearSurface.localTrace_mono p Finset.inter_subset_left)
      (hotSimpleConst_nonneg _ _ _ _)))

theorem farPrice_le_of_empty (hi : J.Nonempty) (hsc : SpinScales .d2 L R w ς ζ η kc)
    (hrζ : 2 / ζ ≤ R) (hμ : 0 ≤ μ) (K : Cells .d2 L R w) (z : Sites .d2 L)
    (N S₀ : Region .d2 L) (p : Pair .d2 L) (he : p.empty R η (K.large z)) :
    farPrice R μ (retained R w ς kc J N S₀ p) (farBox K J ζ z) ≤
      hotSimpleConst .d2 ς ζ 16 * η :=
  (farPrice_le_trace hi hsc hrζ hμ K z N S₀ p).trans
    (mul_le_mul_of_nonneg_left he.2 (hotSimpleConst_nonneg _ _ _ _))

theorem farPrice_le_one_of_empty (hi : J.Nonempty) (hsc : SpinScales .d2 L R w ς ζ η kc)
    (hrζ : 2 / ζ ≤ R) (hμ : 0 ≤ μ) (hη : η ≤ (hotSimpleConst .d2 ς ζ 16)⁻¹)
    (K : Cells .d2 L R w) (z : Sites .d2 L) (N S₀ : Region .d2 L)
    (p : Pair .d2 L) (he : p.empty R η (K.large z)) :
    farPrice R μ (retained R w ς kc J N S₀ p) (farBox K J ζ z) ≤ 1 := by
  have hc := hotSimpleConst_pos .d2 ς ζ
  exact (farPrice_le_of_empty hi hsc hrζ hμ K z N S₀ p he).trans
    ((mul_le_mul_of_nonneg_left hη hc.le).trans_eq (mul_inv_cancel₀ hc.ne'))

/-- In particular this pays for the retained holes on a bad cell. -/
theorem cellPrice_le_trace_add_sea (hi : J.Nonempty) (hsc : SpinScales .d2 L R w ς ζ η kc)
    (hrζ : 2 / ζ ≤ R) (hμ : 0 ≤ μ) (K : Cells .d2 L R w) (z : Sites .d2 L)
    (N S₀ : Region .d2 L) (p : Pair .d2 L) (u : Spinor) :
    cellPrice K μ ς ζ kc J N S₀ p u z ≤
      hotSimpleConst .d2 ς ζ 16 * p.localTrace (K.large z) +
        localSea K J N u (collarTexDir J (kernel ς kc J) p u) z :=
  add_le_add (farPrice_le_trace hi hsc hrζ hμ K z N S₀ p) le_rfl

theorem cellPrice_le_of_empty (hi : J.Nonempty) (hsc : SpinScales .d2 L R w ς ζ η kc)
    (hrζ : 2 / ζ ≤ R) (hμ : 0 ≤ μ) (K : Cells .d2 L R w) (z : Sites .d2 L)
    (N S₀ : Region .d2 L) (p : Pair .d2 L) (u : Spinor) (he : p.empty R η (K.large z)) :
    cellPrice K μ ς ζ kc J N S₀ p u z ≤
      hotSimpleConst .d2 ς ζ 16 * η +
        localSea K J N u (collarTexDir J (kernel ς kc J) p u) z :=
  add_le_add (farPrice_le_of_empty hi hsc hrζ hμ K z N S₀ p he) le_rfl

/-- The two charges have the summands of `badCost` and `emptyCost`, respectively.
The sea term is left intact. -/
theorem cellPrice_le_of_nonfull (hi : J.Nonempty) (hsc : SpinScales .d2 L R w ς ζ η kc)
    (hrζ : 2 / ζ ≤ R) (hμ : 0 ≤ μ) (hη : η ≤ (hotSimpleConst .d2 ς ζ 16)⁻¹)
    (K : Cells .d2 L R w) (z : Sites .d2 L) (N S₀ : Region .d2 L)
    (p : Pair .d2 L) (u : Spinor) (hf : ¬p.full R η (K.large z)) :
    cellPrice K μ ς ζ kc J N S₀ p u z ≤
      hotSimpleConst .d2 ς ζ 16 *
        (if p.bad R η (K.large z) then 1 + p.localTrace (K.large z) else 0) +
      (if p.empty R η (K.large z) then w^(Dim.d2.toNat-1) else 0) +
      localSea K J N u (collarTexDir J (kernel ς kc J) p u) z := by
  unfold cellPrice
  refine add_le_add ?_ le_rfl
  by_cases he : p.empty R η (K.large z)
  · have hn : ¬p.bad R η (K.large z) := fun hb => hb.2 he
    rw [ite_eq_right hn, ite_eq_left he, mul_zero, zero_add]
    exact (farPrice_le_one_of_empty hi hsc hrζ hμ hη K z N S₀ p he).trans
      (one_le_pow₀ (by linarith only [hsc.hw]))
  · have hb : p.bad R η (K.large z) := ⟨hf, he⟩
    rw [ite_eq_left hb, ite_eq_right he, add_zero]
    exact (farPrice_le_trace hi hsc hrζ hμ K z N S₀ p).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
        (hotSimpleConst_nonneg _ _ _ _))

end Price

end SquareTJ.Collar2D.SparseKeep
