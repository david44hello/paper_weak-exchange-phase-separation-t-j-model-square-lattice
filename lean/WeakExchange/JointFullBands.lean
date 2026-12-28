-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointReadPair
import Mathlib

/-! # Selecting the measured exterior cells and their reference directions -/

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
local instance instDecidableEqSitesJFullBands {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

open GluePrice

def activeBoxes (K : Cells d L R w) (W : Region d L) :=
  K.origins.filter fun z => ∃ x ∈ K.box z, x ∉ W ∧ rescaledDist R W x ≤ 5*w

namespace Side
variable (s : Side W τ P ι κ)

variable {η ζ : ℝ}

open Classical in
def nonfull (K : Cells d L R w) (η : ℝ) (ω : ReadSpace W τ P ι) : Region d L :=
  ((activeBoxes K W).filter fun z => ¬(s.pair ω).eFull R η Wᶜ (K.large z)).biUnion K.box

lemma mNonfull (K : Cells d L R w) (η : ℝ) (x : Sites d L) :
    MeasurableSet {ω | x ∈ s.nonfull K η ω} := by
  classical
  have he : {ω | x ∈ s.nonfull K η ω} =
      ⋃ z : {z // z ∈ activeBoxes K W ∧ x ∈ K.box z},
        {ω | ¬(s.pair ω).eFull R η Wᶜ (K.large z.val)} := by
    ext ω
    simp only [nonfull,Set.mem_ofPred_eq,Finset.mem_biUnion,Finset.mem_filter,Set.mem_iUnion]
    constructor
    · rintro ⟨z,⟨hz,h⟩,hx⟩
      exact ⟨⟨z,hz,hx⟩,h⟩
    · rintro ⟨⟨z,hz,hx⟩,h⟩
      exact ⟨z,⟨hz,h⟩,hx⟩
  rw [he]
  exact MeasurableSet.iUnion fun z => (s.mPair.measurableSet_eFull R η Wᶜ (K.large z.val)).compl

lemma full_at {K : Cells d L R w} {ω : ReadSpace W τ P ι} {x : Sites d L}
    (hx : x ∉ s.nonfull K η ω) (hxW : x ∉ W) (hu : rescaledDist R W x ≤ 5*w) :
    ∃ z ∈ activeBoxes K W, x ∈ K.box z ∧ (s.pair ω).eFull R η Wᶜ (K.large z) := by
  classical
  have hx' : x ∈ K.origins.biUnion K.box := by rw [cells_origins_biUnion_box]; simp
  obtain ⟨z,hz,hxz⟩ := Finset.mem_biUnion.mp hx'
  have hz' : z ∈ activeBoxes K W := Finset.mem_filter.mpr ⟨hz,x,hxz,hxW,hu⟩
  exact ⟨z,hz',hxz,Classical.byContradiction fun hn =>
    hx (Finset.mem_biUnion.mpr ⟨z,Finset.mem_filter.mpr ⟨hz',hn⟩,hxz⟩)⟩

def original (ω : ReadSpace W τ P ι) (x : Sites d L) :=
  blochVec (labelSpinor Wᶜ s.cell ω.2 x)

def mean (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) :=
  whitneyS d L ς kc Wᶜ (s.original ω)

/-- Recover the unconjugated spin estimate for the physical direction
from the conjugated hole spin in the one-body density. -/
lemma full_spin {ω : ReadSpace W τ P ι} {B : Region d L}
    (hf : (s.pair ω).eFull R η Wᶜ B) :
    ∃ p : Fin 3 → ℝ, euclidNorm3 p = 1 ∧
      (∑ x ∈ B ∩ Wᶜ, ∑ j, (s.original ω x j - p j)^2) / R^d.toNat ≤ η := by
  obtain ⟨u,hu,h,_⟩ := hf
  refine ⟨blochVec (star u),euclidNorm3_blochVec_unit (star_spinor_unit hu),?_⟩
  have eq (x) : blochVec ((s.pair ω).χ x) = spinReflect (s.original ω x) :=
    blochVec_star _
  have hp : spinReflect (blochVec (star u)) = blochVec u := by
    rw [← blochVec_star,star_star]
  rw [← hp] at h
  simpa only [eq,spinReflect_sq] using h

omit [Fintype ι] [DecidableEq ι] in
lemma dir_normalized (hς : 0 < ς) {ω : ReadSpace W τ P ι} {x : Sites d L} (hx : x ∈ Wᶜ)
    (hn : 3/4 ≤ euclidNorm3 (s.mean ς kc ω x)) :
    s.dir ς kc ω x = unitVec3 (s.mean ς kc ω x) := by
  let M := textureN Wᶜ (whitneyKernel d L ς kc Wᶜ) (labelSpinor Wᶜ s.cell ω.2) x
  have he : s.mean ς kc ω x = M.ofLp := (textureN_ofLp Wᶜ ς kc _ x).symm
  rw [he,euclidNorm3_ofLp] at hn
  have hd : blochDir (s.spin ς kc ω x) = ‖M‖⁻¹ • M :=
    (whitneySpin_spec s.nonempty hς kc s.cell ω.2).direction x hx (by change 1/2 < ‖M‖; linarith)
  rw [he]
  funext a
  change blochDir (s.spin ς kc ω x) a = _
  rw [hd]
  simp [unitVec3,euclidNorm3_ofLp,div_eq_inv_mul]

end Side
end WeakExchange.JointState
