-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeApplyStripCross
import Mathlib

/-! # The sector-wise Whitney row equals the glued Fock row up to a common phase -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply.Strip

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney JointState Reading
open scoped ComplexConjugate Matrix

open HubbardTexture (sq2)

variable {d : Dim} {L : ℕ} [NeZero L] {W : Region d L}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {c : Sites d L → ι} {A : Finset ι}
    {τ : ℝ} {P : Finset (Region d L)}
    (s : Side W τ P ↥A κ) (hc : ∀ y : ↥Wᶜ, (s.cell y).val = c y.val)
    (hE : ∀ x, x ∈ Wᶜ ↔ c x ∈ A)
    {ς : ℝ} (kc : ℕ) (ω : ReadSpace W τ P ↥A)

abbrev stateAt := readWave d τ P ω.1 s.wave
abbrev piece (i : κ) (X : Region d L) := sector (fun η => stateAt s ω η i) X
abbrev Gjoint (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ↥A)
    (i : κ) (a : TJConf ↥W) (T : Finset ↥Wᶜ) :=
  weightedG Wᶜ (kernel W ς kc) (labelSpinor Wᶜ s.cell ω.2)
    (fun _ => 1) (s.f ω i a) T

omit [Fintype ι] in
lemma joint_row (hς : 0 < ς) (i : κ) (a : TJConf ↥W) (T : Finset ↥Wᶜ)
    (x : ↥Wᶜ) (j : Fin 2) :
    Gjoint s ς kc ω i a T x.val j =
      star (s.spin ς kc ω x.val j) *
        ∑ y : ↥Wᶜ, s.T Wᶜ ς kc ω x y * annihilate y (s.f ω i a) T := by
  let v := extendAmp Wᶜ (fun y => annihilate y (s.f ω i a) T)
  have he : (∑ y : ↥Wᶜ, s.T Wᶜ ς kc ω x y * annihilate y (s.f ω i a) T) =
      textureTM Wᶜ (kernel W ς kc) (labelSpinor Wᶜ s.cell ω.2) (s.spin ς kc ω) v x.val := by
    rw [← textureRows_apply (X := Wᶜ) (x := x) v]
    exact Finset.sum_congr rfl fun y _ => by
      simp only [v,extendAmp,dite_eq_left y.property]
      rfl
  rw [he]
  unfold Gjoint weightedG
  simp only [Complex.ofReal_one,one_smul,textureGM]
  rw [textureG_eq_star_spinor_smul_textureT isTextureCutoff_textureCutoff
    (whitneySpin_spec s.nonempty hς kc s.cell ω.2) _ x.property]
  rfl

omit [Fintype ι] in
include hE in
lemma row_component (ς : ℝ) (X : Region d L) (i : κ) (x : ↥Wᶜ) (j : Fin 2)
    (ρ : Cfg (Sites d L)) :
    rowG s c ς kc ω X (piece s ω i X) x.val j ρ =
      star (s.spin ς kc ω x.val j) * ∑ y : ↥Wᶜ,
        s.T Wᶜ ς kc ω x y * active c A W ω.2 (stateAt s ω) i X y.val ρ := by
  rw [rowG,dite_eq_left x.property]
  simp only [embedSpinor,WithLp.ofLp_smul,WithLp.ofLp_sum,Pi.smul_apply,
    Pi.star_apply,Finset.sum_apply,smul_eq_mul]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun y _ => ?_)
  rw [partialVec,ite_eq_left ((hE y.val).mp y.property)]
  rfl

include hE in
lemma row_zero (ς : ℝ) (X : Region d L) (i : κ) (x : ↥Wᶜ) (j : Fin 2)
    (ρ : Cfg (Sites d L)) (hn : ∃ z ∈ Wᶜ ∪ X, ρ z ≠ 0) :
    rowG s c ς kc ω X (piece s ω i X) x.val j ρ = 0 := by
  rw [row_component s hE]
  simp only [active_zero hE ω.2 (stateAt s ω) i X _ ρ hn,mul_zero,Finset.sum_const_zero]

include hc hE in
lemma row_phase (hς : 0 < ς) (i : κ) (S : Finset ↥W) (T : Finset ↥Wᶜ)
    (σ : Cfg ↥W) (hs : ∀ z ∈ S, σ z = 0) (x : ↥Wᶜ) (j : Fin 2) :
    let X := whole W S T
    phase W X * rowG s c ς kc ω X (piece s ω i X) x.val j (stitch W σ 0) =
      (-1:ℂ)^S.card * Gjoint s ς kc ω i (mkConf S σ) T x.val j := by
  intro X
  rw [row_component s hE,joint_row s kc ω hς,mul_left_comm,
    mul_left_comm ((-1:ℂ)^S.card)]
  refine congrArg (star (s.spin ς kc ω x.val j) * ·) ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_left_comm,mul_left_comm ((-1:ℂ)^S.card)]
  exact congrArg (_ * ·) (active_right hc hE ω.2 (stateAt s ω) i S T σ hs y)

include hc hE in
theorem row_square (hς : 0 < ς) (i : κ) (x y : ↥Wᶜ) (j : Fin 2) :
    (∑ X, ∑ ρ, ‖rowG s c ς kc ω X (piece s ω i X) x.val j ρ -
      rowG s c ς kc ω X (piece s ω i X) y.val j ρ‖^2) =
    ∑ a, ∑ T, ‖Gjoint s ς kc ω i a T y.val j - Gjoint s ς kc ω i a T x.val j‖^2 := by
  refine sum_sectors W _ _ ?_ ?_
  · intro X ρ hn
    simp [row_zero s hE kc ω ς X i x j ρ hn,row_zero s hE kc ω ς X i y j ρ hn]
  · intro S T σ hs
    rw [← phase_norm W (whole W S T),mul_sub,row_phase s hc hE kc ω hς i S T σ hs x j,
      row_phase s hc hE kc ω hς i S T σ hs y j,← mul_sub,norm_mul,parity_unit,one_mul,
      norm_sub_rev]

include hc hE in
theorem bond_eq (hς : 0 < ς) (x y : ↥Wᶜ) :
    sectors s ω (fun X g => ‖rowG s c ς kc ω X g x.val - rowG s c ς kc ω X g y.val‖^2) =
      s.bond ς kc ω (fun _ => 1) x.val y.val := by
  unfold sectors Side.bond exteriorPair
  rw [Finset.sum_comm (s := (Finset.univ : Finset (TJConf ↥W)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [PiLp.norm_sq_eq_of_L2, PiLp.sub_apply, sq2, Pi.sub_apply]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Finset ↥Wᶜ)))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (TJConf ↥W)))]
  exact Finset.sum_congr rfl fun j _ => row_square s hc hE kc ω hς i x y j

end WeakExchange.CrudeApply.Strip
