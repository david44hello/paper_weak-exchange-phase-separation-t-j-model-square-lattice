-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullKeepPrice
public import SquareTJ.CollarRegularCell2D
import Mathlib

/-! # Specialization to the far box in the one-body cell price -/

@[expose] public section
noncomputable section
namespace SquareTJ.Collar2D.TruncatedPair.FullKeep
open WeakExchange WeakExchange.TruncatedPair WeakExchange.TruncatedPair.FullKeep
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice HotCubes JointState

variable {d : Dim} {L q kc : ℕ} [NeZero L] {R w ζ ς η μ : ℝ}

/-- The scale hypotheses used by the cell sum already include the size,
divisibility and dyadic assumptions of the full-cell lemma. -/
theorem cell_thresholds (d : Dim) (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς ≤ 1)
    (hζ : 0 < ζ) (hζw : ζ*w ≤ 1/100) :
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 1 ≤ R₀ ∧
      ∀ {L q kc : ℕ} [NeZero L] {R η μ : ℝ}, R₀ ≤ R → 1000*w*R ≤ q → 2*q < L →
        η ≤ η₀ → |R^2*μ - kappaConst d| ≤ δ → SpinScales d L R w ς ζ η kc →
        Bound d L R w ς ζ η μ kc := by
  obtain ⟨η₀,δ,R₀,hη₀,hδ,hR₀,h⟩ := thresholds d (by linarith : 2 ≤ w) hς hs hζ hζw
  refine ⟨η₀,δ,R₀,hη₀,hδ,hR₀,?_⟩
  intro L q kc _ R η μ hR hq h2q hη hμ hsc
  have hL : 80*w*R ≤ (L:ℝ) := by
    have hqL : (q:ℝ) ≤ L := Nat.cast_le.mpr (by omega)
    have hwR := mul_nonneg (show 0 ≤ w by linarith) (zero_le_one.trans hsc.hR)
    linarith only [hqL, hq, hwR]
  exact h hR hL hη hμ hsc.divides hsc.lower hsc.upper

section Geometry

variable {K : Cells d L R w} {z : Sites d L} {I H Y : Region d L}

/-- On a cell outside the 20w zone, the exterior-rim cutoff is one on
both endpoints of all forward edges. The non-full set N stays unchanged. -/
theorem target_eq (hi : I.Nonempty) (hR : 1 ≤ R) (hw : 1 ≤ w) (hζR : 1 ≤ ζ*R)
    (hz : z ∈ farHotCells K q I H) (N : Region d L)
    (hY : Y ⊆ K.box z ∩ away d ((7/2)*ζ*R) I) :
    targetBulkEnergy d R (weight R w I N (hotBoundary d R q Iᶜ H)) Y =
      targetBulkEnergy d R (keepWeight R w I N) Y := by
  have he (x : Sites d L) (hx : x ∈ thicken d (2*R) (K.box z))
      (hd : x ∈ away d (2*ζ*R) I) :
      weight R w I N (hotBoundary d R q Iᶜ H) x = keepWeight R w I N x := by
    have hfar := notMem_thicken_15w_of_farHotCell hR hw K q I H hz hx
    rw [weight_eq hi (exterior hζR hd), globalChiS_eq_one_of_far_hot hR hw q Iᶜ H hfar, mul_one]
  unfold targetBulkEnergy
  refine congrArg (· / R^d.toNat) (Finset.sum_congr rfl fun x hx => ?_)
  obtain ⟨hk,hd⟩ := Finset.mem_inter.mp (hY hx)
  obtain ⟨hx₀,hx₁⟩ := endpoints hζR hd
  have hxk : x ∈ thicken d (2*R) (K.box z) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hk, by
      rw [torusMaxDist_self', Nat.cast_zero]
      linarith⟩
  rw [he x hxk hx₀]
  refine congrArg (_ + ·) (congrArg (rhoStarConst d * ·) (Finset.sum_congr rfl fun a _ => ?_))
  have hyk : x + Pi.single a 1 ∈ thicken d (2*R) (K.box z) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hk, by
      rw [torusMaxDist_comm']
      exact (Nat.cast_le_one.mpr (torusMaxDist_add_single_le_one x a)).trans (by linarith)⟩
  rw [he _ hyk (hx₁ a)]

end Geometry

variable {K : Cells .d2 L R w} {z : Sites .d2 L} {p : Pair .d2 L}
  {I H : Region .d2 L}

/-- All full cells, with the exact product of the two cutoffs. -/
theorem box_le (hb : Bound .d2 L R w ς ζ η μ kc) (hi : I.Nonempty)
    (K : Cells .d2 L R w) (z : Sites .d2 L) (p : Pair .d2 L)
    (hf : p.full R η (K.large z)) (N S₀ : Region .d2 L) :
    farPrice R μ (retained R w ς kc I N S₀ p) (farBox K I ζ z) ≤
      targetBulkEnergy .d2 R (weight R w I N S₀) (farBox K I ζ z) + 1 := by
  simpa only [Dim.toNat, show 2 - 2 = 0 by rfl, pow_zero] using
    hb K z p hf I N S₀ _ hi (farBox_away K I ζ z)

/-- The exact retained-factor premise of `regular_price` for arbitrary N. -/
theorem far_le (hb : Bound .d2 L R w ς ζ η μ kc) (hsc : SpinScales .d2 L R w ς ζ η kc)
    (hi : I.Nonempty) (hz : z ∈ farHotCells K q I H)
    (hf : p.full R η (K.large z)) (N : Region .d2 L) :
    farPrice R μ (retained R w ς kc I N (hotBoundary .d2 R q Iᶜ H) p) (farBox K I ζ z) ≤
      targetBulkEnergy .d2 R (keepWeight R w I N) (farBox K I ζ z) + 1 := by
  rw [← target_eq hi hsc.hR (by linarith [hsc.hw]) hsc.thick hz N (farBox_away K I ζ z)]
  exact box_le hb hi K z p hf N _

/-- Full cells including exceptions in the spatial sum. The scalar is the actual
retention amplitude and the derivative constant is independent of w. -/
theorem exceptional_le (hb : Bound .d2 L R w ς ζ η μ kc)
    (hsc : SpinScales .d2 L R w ς ζ η kc) (hi : I.Nonempty)
    (K : Cells .d2 L R w) (z : Sites .d2 L) (p : Pair .d2 L)
    (hf : p.full R η (K.large z)) (q : ℕ) (H : Region .d2 L) :
    let N := hotNonFullRegion K q I (PatchSlow.fullNonfullRegion K η I p) H
    let S₀ := hotBoundary .d2 R q Iᶜ H
    let φ := weight R w I N S₀
    let Y := farBox K I ζ z
    farPrice R μ (retained R w ς kc I N S₀ p) Y ≤ targetBulkEnergy .d2 R φ Y + 1 ∧
      (∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ a : Fin Dim.d2.toNat, ∀ x ∈ Y, |R * (φ (x + Pi.single a 1) - φ x)| ≤
        hotKeepLipConst := by
  intro N S₀ φ Y
  exact ⟨box_le hb hi K z p hf N S₀, weight_mem_Icc hi R w N S₀,
    weight_lipschitz hi (zero_lt_one.trans_le hsc.hR) (by linarith [hsc.hw]) hsc.thick
      ((farBox_away K I ζ z).trans Finset.inter_subset_right) N S₀⟩

end SquareTJ.Collar2D.TruncatedPair.FullKeep
