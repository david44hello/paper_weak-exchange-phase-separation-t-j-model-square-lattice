-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeApplyPaths
public import WeakExchange.WallEnsemble
public import WeakExchange.SurfaceReadings
public import WeakExchange.JointWhitneyData
import Mathlib

/-! # Section 11 integrands with partial exterior labels

The remaining spin configurations have counting measure. They are kept as
a Euclidean factor, so that their squared norm agrees with the Section 8
quantity `sqn`. The other holes are indexed by the unordered set `Y`. -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney
open scoped ComplexConjugate

variable {d : Dim} {L : ℕ} [NeZero L]
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

abbrev Labels (d : Dim) (L : ℕ) (A : Finset ι) := ExtLabel (Sites d L) A
abbrev μ (d : Dim) (L : ℕ) [NeZero L] (A : Finset ι) := extLabelMeasure (Sites d L) A

abbrev Sector (d : Dim) (L : ℕ) := Sites d L → Cfg (Sites d L) → ℂ

def sector (ψ : TJConf (Sites d L) → ℂ) (Y : Region d L) : Sector d L :=
  amp (stdSign _).sgn (holeVec ψ) Y

lemma sector_valid (ψ : TJConf (Sites d L) → ℂ) (Y : Region d L) :
    IsHoleFamily Y (sector ψ Y) := isHoleFamily_amp_holeVec _ _ _

variable (c : Sites d L → ι) (A : Finset ι)

def chi (ω : Labels d L A) (x : Sites d L) : Spinor :=
  if hx : c x ∈ A then dirVec (ω ⟨c x,hx⟩).1 else ![1,0]

def field (Y : Region d L) (g : Sector d L) (ω : Labels d L A) (x : Sites d L) :
    SpinorVec (EuclideanSpace ℂ (Cfg (Sites d L))) :=
  WithLp.toLp 2 (fun j => WithLp.toLp 2 (extSpinorVec c A Y ω (g x) x j))

def stopped (Y : Region d L) (ω : Labels d L A) (x : Sites d L) : Prop :=
  x ∈ Y ∨ ∃ hx : c x ∈ A, x ∈ (ω ⟨c x,hx⟩).2

def cross (x y : Sites d L) : Prop := c x ≠ c y

instance : DecidableRel (cross c) := fun _ _ => by unfold cross; infer_instance

section Raw
open Classical

variable (Y : Region d L) (g : Sector d L)

def marked (ω : Labels d L A) (x : Sites d L) : ℝ :=
  if ExtMarked d c A Y ω (g x) x then sqn (partAmpl c A (insert x Y) ω (g x)) else 0

def allowed (ω : Labels d L A) (x y : Sites d L) : ℝ :=
  if hx : c x ∈ A then if hy : c y ∈ A then
    if x ∉ Y ∧ y ∉ Y ∧ x ∉ (ω ⟨c x,hx⟩).2 ∧ y ∉ (ω ⟨c y,hy⟩).2 then
      spinorSqn (fun j τ =>
        extSpinorVec c A Y ω (g y) y j τ - extSpinorVec c A Y ω (g x) x j τ)
    else 0
  else 0 else 0

def free (ω : Labels d L A) (x y : Sites d L) : ℝ :=
  if c x = c y then allowed c A Y g ω x y else 0

lemma marked_nn (ω : Labels d L A) (x : Sites d L) : 0 ≤ marked c A Y g ω x := by
  unfold marked
  split
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact le_rfl

omit [Fintype ι] in
lemma allowed_nn (ω : Labels d L A) (x y : Sites d L) : 0 ≤ allowed c A Y g ω x y := by
  unfold allowed
  split_ifs <;> try exact le_rfl
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype ι] in
lemma free_nn (ω : Labels d L A) (x y : Sites d L) : 0 ≤ free c A Y g ω x y := by
  unfold free
  split
  · exact allowed_nn ..
  · exact le_rfl

lemma field_stopped (hg : IsHoleFamily Y g) (ω : Labels d L A) (x : Sites d L)
    (hx : stopped c A Y ω x) : field c A Y g ω x = 0 := by
  have he : extSpinorVec c A Y ω (g x) x = 0 := by
    rcases hx with h|⟨hx,h⟩
    · rw [hg.1 x h]
      funext j σ
      simp [extSpinorVec, partAmpl_zero]
    · exact extSpinorVec_eq_zero_of_flipped _ hx h
  ext j σ
  simp [field,he]

lemma field_sq (ω : Labels d L A) (x : Sites d L) (hx : c x ∈ A) :
    ‖field c A Y g ω x‖ ^ 2 = sqn (partAmpl c A (insert x Y) ω (g x)) := by
  rw [← spinorSqn_extSpinorVec (Y := Y) (g x) hx]
  simp only [field, PiLp.norm_sq_eq_of_L2, spinorSqn, sqn]

omit [Fintype ι] in
lemma field_allowed (ω : Labels d L A) {x y : Sites d L}
    (hx : c x ∈ A) (hy : c y ∈ A) (hsx : ¬ stopped c A Y ω x) (hsy : ¬ stopped c A Y ω y) :
    ‖field c A Y g ω x - field c A Y g ω y‖ ^ 2 = allowed c A Y g ω x y := by
  have ht : x ∉ Y ∧ y ∉ Y ∧ x ∉ (ω ⟨c x,hx⟩).2 ∧ y ∉ (ω ⟨c y,hy⟩).2 :=
    ⟨fun h => hsx (.inl h), fun h => hsy (.inl h),
     fun h => hsx (.inr ⟨hx,h⟩), fun h => hsy (.inr ⟨hy,h⟩)⟩
  rw [norm_sub_rev, allowed, dite_eq_left hx, dite_eq_left hy, ite_eq_left ht]
  simp only [field, PiLp.norm_sq_eq_of_L2, spinorSqn, sqn, PiLp.sub_apply]

lemma field_marked {I : Region d L} (ω : Labels d L A) (hE : ∀ x, x ∈ Iᶜ ↔ c x ∈ A)
    (x : Sites d L) (hx : Paths.IsMarkedSite (torusGraph d.toNat L) Iᶜ
      (stopped c A Y ω) (field c A Y g ω) x) :
    ‖field c A Y g ω x‖ ^ 2 = marked c A Y g ω x := by
  obtain ⟨hx,_,_,y,hy,hadj,hstop⟩ := hx
  have hx' := (hE x).mp hx
  have hy' := (hE y).mp hy
  have hm : HasMarkedNeighbor d c A Y ω x := by
    refine ⟨hx',y,hadj,hy',?_⟩
    rcases hstop with h|⟨_,h⟩
    · exact .inl h
    · exact .inr h
  rw [marked, ite_extMarked_eq_ite_hasMarkedNeighbor, ite_eq_left hm, field_sq c A Y g ω x hx']

end Raw

variable (I : Region d L) (ς : ℝ) (kc : ℕ)

abbrev kernel := whitneyKernel d L ς kc Iᶜ

def whit (Y : Region d L) (g : Sector d L) (ω : Labels d L A) (x y : Sites d L) : ℝ :=
  let SF := avgOp Iᶜ (kernel I ς kc) (field c A Y g ω)
  ‖SF x - SF y‖ ^ 2

def angle (Y : Region d L) (g : Sector d L) (ω : Labels d L A) (x y : Sites d L) : ℝ :=
  let N := textureN Iᶜ (kernel I ς kc) (chi c A ω)
  ‖N x - N y‖ ^ 2 * avgOp Iᶜ (kernel I ς kc) (fun z => ‖field c A Y g ω z‖ ^ 2) x

def tex (Y : Region d L) (g : Sector d L) (ω : Labels d L A) (x y : Sites d L) : ℝ :=
  let G := textureGM Iᶜ (kernel I ς kc) (chi c A ω) (field c A Y g ω)
  ‖G x - G y‖ ^ 2

omit [Fintype ι] in
lemma angle_nn (Y : Region d L) (g : Sector d L) (ω : Labels d L A) (x y : Sites d L) :
    0 ≤ angle c A I ς kc Y g ω x y :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ =>
    smul_nonneg (whitneyKernel_nonneg ..) (sq_nonneg _))

end WeakExchange.CrudeApply
