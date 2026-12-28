-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeApplySide
import Mathlib

/-! # Factor the measured gradients through the actual Whitney spin and rows -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney JointState Reading WeakExchange.Geometry
open scoped ComplexConjugate

variable {d : Dim} {L kc l : ℕ} [NeZero L] {ς : ℝ} {I : Region d L}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]


variable {c : Sites d L → ι} {A : Finset ι} {τ : ℝ} {P : Finset (Region d L)}
  (s : Side I τ P ↥A κ)
  (hc : ∀ x : ↥Iᶜ, (s.cell x).val = c x.val)
  (hE : ∀ x, x ∈ Iᶜ ↔ c x ∈ A)

omit [Fintype ι] in
include hc hE in
lemma chi_side (ω : ReadSpace I τ P ↥A) :
    chi c A (liftLabels Iᶜ ω.2) = labelSpinor Iᶜ s.cell ω.2 := by
  funext x
  by_cases hx : x ∈ Iᶜ
  · have hx' := (hE x).mp hx
    have ht : s.cell ⟨x,hx⟩ = ⟨c x,hx'⟩ := Subtype.ext (hc _)
    rw [chi,dite_eq_left hx',labelSpinor,dite_eq_left hx,ht]
    rfl
  · have hn : c x ∉ A := mt (hE x).mpr hx
    simp [chi,labelSpinor,hx,hn]

omit [Fintype ι] in
include hc hE in
theorem face_spin (hς : 0 < ς) (hs : ς < 1) (kc : ℕ)
    (ω : ReadSpace I τ P ↥A) {e : Sites d L × Sites d L} (he : e ∈ boundary d L I) :
    s.spin ς kc ω e.2 = chi c A (liftLabels Iᶜ ω.2) e.2 := by
  rw [chi_side s hc hE]
  exact (whitneySpin_spec s.nonempty hς kc s.cell ω.2).boundary _ (boundary_strip hς hs he)

def partialVec (c : Sites d L → ι) (A : Finset ι) (X : Region d L)
    (g : Sector d L) (ω : Labels d L A) (x : Sites d L) :
    EuclideanSpace ℂ (Cfg (Sites d L)) :=
  if c x ∈ A then WithLp.toLp 2 (partAmpl c A (insert x X) ω (g x)) else 0

omit [Fintype ι] in
lemma field_factor (c : Sites d L → ι) (A : Finset ι) (X : Region d L)
    (g : Sector d L) (ω : Labels d L A) :
    field c A X g ω = embedConjSpinor (chi c A ω) (partialVec c A X g ω) := by
  funext x
  ext i σ
  by_cases hx : c x ∈ A <;>
    simp [field,extSpinorVec,embedConjSpinor,embedSpinor,chi,partialVec,hx]

omit [NeZero L] in
lemma texture_rows_vector {β : Type} [Fintype β] (X E : Region d L)
    (S : Sites d L → Sites d L → ℝ) (χ ξ : Sites d L → Spinor)
    (v : Sites d L → EuclideanSpace ℂ β) (x : ↥X) :
    textureTM E S χ ξ v x.val =
      ∑ y : ↥E, textureRows X E S χ ξ x y • v y.val := by
  ext σ
  have hh := textureRows_apply (E := E) (S := S) (χ := χ) (ξ := ξ)
    (fun y => v y σ) x
  simpa only [textureTM,textureT,spinorInner,avgOp,embedConjSpinor,embedSpinor,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, Matrix.mulVec,
    dotProduct, smul_eq_mul] using hh.symm

omit [Fintype ι] in
include hc hE in
/-- For each purification coordinate, each other-hole set and each coherent
label the texture vector is the spin of this side times its actual row
applied to the partial amplitude vector. -/
theorem texture_side (hς : 0 < ς) (kc : ℕ) (ω : ReadSpace I τ P ↥A)
    (X : Region d L) (g : Sector d L) {U : Region d L} (x : ↥U) (hx : x.val ∈ Iᶜ) :
    let p := liftLabels Iᶜ ω.2
    textureGM Iᶜ (kernel I ς kc) (chi c A p) (field c A X g p) x.val =
      embedSpinor (star (s.spin ς kc ω x.val))
        (∑ y : ↥Iᶜ, s.T U ς kc ω x y • partialVec c A X g p y.val) := by
  intro p
  have hh : chi c A p = labelSpinor Iᶜ s.cell ω.2 := chi_side s hc hE ω
  rw [field_factor,hh,textureGM, textureG_eq_star_spinor_smul_textureT
    isTextureCutoff_textureCutoff (whitneySpin_spec s.nonempty hς kc s.cell ω.2) _ hx]
  exact congrArg (embedSpinor (star (s.spin ς kc ω x.val)))
    (texture_rows_vector U Iᶜ (kernel I ς kc) (labelSpinor Iᶜ s.cell ω.2)
      (s.spin ς kc ω) (partialVec c A X g p) x)

/-- The cube charge evaluated using the exchange wave belonging to this
side. Neither spatial mask participates in the hot decision. -/
def sideQ (s : Side I τ P ↥A κ) (c : Sites d L → ι) (Y : Region d L)
    (ς ζ R : ℝ) (kc : ℕ) (ω : ReadSpace I τ P ↥A) :=
  readQ I c A Y ς ζ R kc s.wave ω

include hE in
theorem sideQ_integral (hl : 5 ≤ l) (hp : IsCellPartition d l c A)
    (hd : 2^kc ∣ L) (Y : Region d L) (ς ζ R : ℝ) :
    Integrable (sideQ s c Y ς ζ R kc) (readMeasure I τ P ↥A) ∧
    (∫ ω, sideQ s c Y ς ζ R kc ω ∂readMeasure I τ P ↥A) =
      qOn I c A Y ς ζ R kc τ P s.wave :=
  readQ_integral hE hl hp hd Y ς ζ R τ P s.wave

end WeakExchange.CrudeApply
