-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CollarRegularBalance2D
import Mathlib

/-! # Full cells away from non-full neighbors and antipodal directions -/

@[expose] public section
noncomputable section
namespace SquareTJ.Collar2D.TruncatedPair
open WeakExchange WeakExchange.TruncatedPair
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState
open HubbardTexture (sq2)
open scoped BigOperators

variable {L q : ℕ} [NeZero L] {R w ζ : ℝ} {I N : Region .d2 L}


lemma edge_of_shallow (hR : 1 ≤ R) (hw : 24 ≤ w) {x : Sites .d2 L}
    (hζ : ζ ≤ 1/200) (hx : x ∈ thicken .d2 ((7/2)*ζ*R) I) (u : Spinor)
    (n : Sites .d2 L → Fin 3 → ℝ) (a : Fin Dim.d2.toNat) :
    sideBond R w u I N n x (x + Pi.single a 1) = 0 := by
  let y := x + Pi.single a 1
  have hr := zero_lt_one.trans_le hR
  have hwp : 0 < w := by linarith
  obtain ⟨z,hz,hxz⟩ := (Finset.mem_filter.mp hx).2
  have hd : rescaledDist R I x ≤ (7/2)*ζ :=
    (div_le_iff₀ hr).mpr ((Nat.cast_le.mpr (distSet_le_of_mem x hz)).trans hxz)
  have he : (torusMaxDist x y:ℝ)/R ≤ 1 := (div_le_one hr).mpr
    ((Nat.cast_le_one.mpr (torusMaxDist_add_single_le_one x a)).trans hR)
  have hl := (abs_le.mp ((abs_rescaledDist_sub_le hr I x y).trans he)).1
  have hx0 := seaWeightOne_of_le_w hwp (blochVec u) N n
    (show rescaledDist R I x ≤ w by linarith)
  have hy0 := seaWeightOne_of_le_w hwp (blochVec u) N n
    (show rescaledDist R I y ≤ w by linarith)
  change sideBond R w u I N n x y = 0
  simp [sideBond,seaBondTerm,hx0,hy0]

/-- The local estimate for the retained factor is needed only with the
ordinary weight on a regular cell. All gradients of the sea and the
width of the lost strip are charged here. -/
theorem regular_price (K : Cells .d2 L R w) (z : Sites .d2 L)
    (hR : 1 ≤ R) (hw : 24 ≤ w) (hζ : 0 < ζ) (hz : ζ ≤ 1/200)
    (hζw : ζ*w ≤ 1/100) (hrζ : 2/ζ ≤ R) (h2q : 2*q < L) (hq : 1000*w*R ≤ q)
    (hplanes : ∀ z : Sites .d2 L, ∀ j, ((planes .d2 I (cube q z) j).card:ℝ) ≤ 10)
    {μ ς : ℝ} {kc : ℕ} (S₀ : Region .d2 L) (p : Pair .d2 L) {u : Spinor}
    (hu : sq2 u = 1)
    (hdir : ∀ x ∈ farBox K I ζ z, ∀ a : Fin Dim.d2.toNat,
      FieldControl R w I N (collarTexDir I (kernel ς kc I) p u) x a)
    (hg : ∀ x ∈ farBox K I ζ z, ∀ a : Fin Dim.d2.toNat,
      Side.regularBond R w N (blochVec u) (collarTexDir I (kernel ς kc I) p u) x
        (x + Pi.single a 1))
    (hf : farPrice R μ (retained R w ς kc I N S₀ p) (farBox K I ζ z) ≤
      targetBulkEnergy .d2 R (keepWeight R w I N) (farBox K I ζ z) + 1) :
    cellPrice K μ ς ζ kc I N S₀ p u z ≤ regularFactor := by
  have hr := zero_lt_one.trans_le hR
  have hwp : 0 < w := by linarith
  have hn := collarTexDir_norm_sq I (kernel ς kc I) p hu
  refine regular_balance K z _ _ _ _ hr hwp hf ?_ ?_ ?_
    (strip_volume K hr (by linarith) hζ hζw hrζ h2q hq hplanes z)
  · intro x hx a
    have h := hg x hx a
    rw [abs_mul,abs_of_pos hr,abs_sub_comm]
    refine (keepWeight_lipschitz_good hr hwp I N (torusMaxDist_add_single_le_one x a)
      h.1 h.2.1).trans ?_
    rw [div_le_div_iff₀ (by positivity) hwp]
    nlinarith [Real.pi_lt_four]
  · intro x hx
    have h := hg x hx (⟨0,by decide⟩ : Fin Dim.d2.toNat)
    exact keepWeight_sq_add_seaWeightOne_sq_eq_one hwp h.1 h.2.2
  · intro x hx a
    by_cases ht : x ∈ thicken .d2 ((7/2)*ζ*R) I
    · rw [edge_of_shallow hR hw hz ht]
      exact div_nonneg (edgeCap_pos _).le (sq_nonneg _)
    obtain ⟨hK,hx⟩ := Finset.mem_inter.mp hx
    have hy : x ∈ farBox K I ζ z := Finset.mem_inter.mpr
      ⟨hK,Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hx).1,ht⟩,hx⟩⟩
    exact (Side.bond_cap_field hR hw (hdir x hy a) hu hn).2 (hg x hy a)

end SquareTJ.Collar2D.TruncatedPair
