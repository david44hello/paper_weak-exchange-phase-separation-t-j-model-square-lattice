-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointFreeCells
public import WeakExchange.JointSeaPrice
import Mathlib

/-! # A measurable spin field with the prescribed turn and exact near phases -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

open MeasureTheory Whitney Reading
local instance instDecidableEqSitesJTurn {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

open GluePrice

lemma measurable_projLift (u : Spinor) : Measurable (projLift u) := by
  have hc : Continuous fun y => blochProj y *ᵥ u := by
    refine continuous_pi fun i => ?_
    simp only [Matrix.mulVec,dotProduct,blochProj,pauliVec,Matrix.smul_apply,
      Matrix.add_apply, Matrix.sum_apply, smul_eq_mul]
    fun_prop
  have hsq : Continuous (fun y => sq2 (blochProj y *ᵥ u)) := by
    unfold sq2
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hc).norm.pow _
  exact (Complex.continuous_ofReal.measurable.comp hsq.sqrt.measurable.inv).smul hc.measurable

lemma measurable_turn (u : Spinor) (t : ℝ) :
    Measurable (fun y => turnSpinor u y t) := by
  have hv : Continuous fun y => vecNorm (y + blochVec u) := by
    unfold vecNorm vecNormSq
    simp only [Pi.add_apply]
    fun_prop
  have hβ := Real.continuous_arccos.comp (hv.div_const 2)
  have hcoeff (s : ℝ) : Measurable (fun y => (arcCoeff s
      (Real.arccos (vecNorm (y + blochVec u) / 2)) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_const.mul (Real.continuous_sinc.comp (continuous_const.mul hβ)).measurable).div
        (Real.continuous_sinc.comp hβ).measurable)
  exact Measurable.ite (isClosed_le hv continuous_const).measurableSet measurable_const
    (((hcoeff (1-t)).smul measurable_const).add ((hcoeff t).smul (measurable_projLift u)))

namespace Side
variable (s : Side W τ P ι κ)
omit [Fintype ι] [DecidableEq ι]

def dir (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) (x : Sites d L) : Fin 3 → ℝ :=
  blochVec (s.spin ς kc ω x)

lemma spin_unit (hς : 0 < ς) (kc : ℕ) (ω : ReadSpace W τ P ι) (x : Sites d L) :
    sq2 (s.spin ς kc ω x) = 1 :=
  (whitneySpin_spec s.nonempty hς kc s.cell ω.2).unit x

lemma dir_unit (hς : 0 < ς) (kc : ℕ) (ω : ReadSpace W τ P ι) (x : Sites d L) :
    vecNormSq (s.dir ς kc ω x) = 1 := spin_dir_unit (s.spin_unit hς kc ω x)

lemma mDir (ς : ℝ) (kc : ℕ) (x : Sites d L) : Measurable (fun ω => s.dir ς kc ω x) :=
  (continuous_pi fun i => continuous_blochVec_apply i).measurable.comp
    (measurable_pi_iff.mpr (s.mSpin ς kc x))

/-- Keep the actual Whitney phase at depth at most 2w. In the transition
region the phase may change, since only the sea sees these sites. -/
def turned (R w ς : ℝ) (kc : ℕ) (u : Spinor) (ω : ReadSpace W τ P ι) (x : Sites d L) : Spinor :=
  if depth R W x ≤ 2*w then s.spin ς kc ω x
  else turnSpinor u (s.dir ς kc ω x) (ramp01 (3 - depth R W x / w))

lemma turned_unit (R w : ℝ) (hς : 0 < ς) (kc : ℕ) {u : Spinor} (hu : sq2 u = 1)
    (ω : ReadSpace W τ P ι) (x : Sites d L) : sq2 (s.turned R w ς kc u ω x) = 1 := by
  unfold turned
  split
  · exact s.spin_unit hς kc ω x
  · exact turnSpinor_sq2 hu (s.dir_unit hς kc ω x) _

lemma mTurned (R w ς : ℝ) (kc : ℕ) (u : Spinor) (x : Sites d L) :
    Measurable fun ω => s.turned R w ς kc u ω x := by
  by_cases h : depth R W x ≤ 2*w
  · simp only [turned,ite_eq_left h]
    exact measurable_pi_iff.mpr (s.mSpin ς kc x)
  · simp only [turned,ite_eq_right h]
    exact (measurable_turn u _).comp (s.mDir ς kc x)

lemma turned_dir (R : ℝ) (hw : 0 < w) (hς : 0 < ς) (kc : ℕ) {u : Spinor} (hu : sq2 u = 1)
    (ω : ReadSpace W τ P ι) (x : Sites d L) :
    blochVec (s.turned R w ς kc u ω x) = turnedDirOne R w u W (s.dir ς kc ω) x := by
  rw [turned,depth_eq s.nonempty]
  split
  · next h => exact (turnedDirOne_of_le_two_w hw hu (s.dir_unit hς kc ω) h).symm
  · next h =>
      rw [turnedDirOne,ite_eq_right (fun ht => h ht.1)]
      rfl

def withCutoffs (R w ς : ℝ) (kc : ℕ) (u : Spinor) (N : ReadSpace W τ P ι → Region d L)
    (hN : ∀ z, MeasurableSet {ω | z ∈ N ω}) : Side W τ P ι κ where
  nonempty := s.nonempty
  outside := s.outside
  disjoint := s.disjoint
  cell := s.cell
  wave := s.wave
  unit := s.unit
  g := fun ω => gWeight R (N ω)
  gp := fun ω => gpWeight w (blochVec u) (s.dir ς kc ω)
  bound := fun _ _ => ⟨gWeight_mem_Icc ..,gpWeight_mem_Icc ..⟩
  meas := by
    intro x
    refine ⟨measurable_region_eval hN (fun T => gWeight R T x),?_⟩
    have hc : Continuous (fun y => ramp01 (w * vecNorm (y + blochVec u) - 1)) := by
      unfold ramp01 vecNorm vecNormSq
      simp only [Pi.add_apply]
      fun_prop
    exact hc.measurable.comp (s.mDir ς kc x)

end Side
end WeakExchange.JointState
