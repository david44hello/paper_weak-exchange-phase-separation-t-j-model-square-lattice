-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexMesh
public import WeakExchange.TypesSpin
import Mathlib

/-! # Integration over spin labels on unused cell indices -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex

open MeasureTheory HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped Classical ComplexConjugate Matrix

namespace Pad

variable {V ι κ : Type}

/-- The indices left unused by the embedding. -/
abbrev Extra (e : ι → κ) := {k : κ // k ∉ Set.range e}

variable {e : ι → κ}

/-- Enumerate the larger index type with the compact indices first. -/
def indices (he : Function.Injective e) : ι ⊕ Extra e ≃ κ :=
  (Equiv.sumCongr (Equiv.ofInjective e he) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range e))

/-- Assemble padded labels from independent compact and unused coordinates. -/
def join (he : Function.Injective e) :
    ((ι → Label V) × (Extra e → Label V)) ≃ᵐ (κ → Label V) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ Extra e => Label V)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : κ => Label V) (indices he))

lemma join_left (he : Function.Injective e) (ω : ι → Label V) (b : Extra e → Label V) (i : ι) :
    join he (ω, b) (e i) = ω i := by
  change join he (ω, b) (indices he (.inl i)) = _
  simp only [join, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_apply]
  rfl

lemma join_right (he : Function.Injective e) (ω : ι → Label V) (b : Extra e → Label V)
    (k : Extra e) : join he (ω, b) k.val = b k := by
  change join he (ω, b) (indices he (.inr k)) = _
  simp only [join, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_apply]
  rfl

variable [Fintype V] [DecidableEq V] [Fintype ι] [Fintype κ]

lemma join_preserving (he : Function.Injective e) :
    MeasurePreserving (join (V := V) he)
      ((allMeasure V ι).prod (allMeasure V (Extra e))) (allMeasure V κ) := by
  have h : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : κ => Label V) (indices he))
      (allMeasure V (ι ⊕ Extra e)) (allMeasure V κ) :=
    ⟨(MeasurableEquiv.piCongrLeft _ _).measurable,
      Measure.pi_map_piCongrLeft (indices he) (fun _ : κ => labelMeasure V)⟩
  exact h.comp (measurePreserving_sumPiEquivProdPi
    (fun _ : ι ⊕ Extra e => labelMeasure V)).symm

/-- The empty-cell vector has precisely one allowed flip set. -/
lemma cellVec_empty (p : Label V) (σ : Cfg V) :
    cellVec ∅ p σ = if p.2 = ∅ then 1 else 0 := by
  have hproj : spinProj (∅ : Finset V) 0 = 1 := by
    simpa using (spinProj_facts (∅ : Finset V)).2.2.2
  by_cases h : p.2 = ∅ <;> simp [cellVec, h, hproj, prodVec]

/-- Valid labels on the empty cells all have empty flip set. -/
def Good (b : κ → Label V) : Prop := ∀ k, (b k).2 = ∅

/-- Squared norm of the entire empty-cell factor. -/
def mass (b : κ → Label V) : ℝ := if Good b then 1 else 0

omit [Fintype V] [DecidableEq V] [Fintype κ] in
lemma mass_good {b : κ → Label V} (h : Good b) : mass b = 1 := ite_eq_left h

omit [Fintype V] [DecidableEq V] [Fintype κ] in
lemma mass_bad {b : κ → Label V} (h : ¬Good b) : mass b = 0 := ite_eq_right h

lemma integral_mass :
    (∫ b, mass b ∂allMeasure V κ) = 1 := by
  let f : Label V → ℝ := fun p => if p.2 = ∅ then 1 else 0
  have h1 : ∫ p, f p ∂labelMeasure V = 1 := by
    have h := integral_prod_mul (μ := dirMeasure) (ν := (Measure.count : Measure (Finset V)))
      (fun _ => (1 : ℝ)) (fun B => if B = ∅ then 1 else 0)
    simpa [labelMeasure, f, integral_count] using h
  have hm : mass (V := V) (κ := κ) = fun b => ∏ k, f (b k) := by
    funext b
    by_cases h : Good b
    · simp [mass_good h, f, h _]
    · rw [mass_bad h]
      unfold Good at h
      obtain ⟨k, hk⟩ := not_forall.mp h
      exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [f, hk])).symm
  rw [hm, allMeasure, integral_fintype_prod_eq_prod (fun _ : κ => f)]
  simp [h1]

lemma integrable_mass : Integrable mass (allMeasure V κ) := by
  by_contra h
  exact one_ne_zero (integral_mass.symm.trans (integral_undef h))

/-- Empty coordinates either leave the amplitude unchanged or force it to vanish. -/
theorem ampl_join [DecidableEq ι] [DecidableEq κ] (he : Function.Injective e) (cell : V → ι) (X : Finset V)
    (ω : ι → Label V) (b : Extra e → Label V) (Ψ : Cfg V → ℂ) :
    ampl (e ∘ cell) X (join he (ω, b)) Ψ =
      if Good b then ampl cell X ω Ψ else 0 := by
  have hleft (i : ι) : cellSites (e ∘ cell) X (e i) = cellSites cell X i := by
    ext y
    simp [cellSites, he.eq_iff]
  have hright (k : Extra e) : cellSites (e ∘ cell) X k.val = ∅ := by
    ext y
    have hk : e (cell y) ≠ k.val := fun h => k.property ⟨_, h⟩
    simp [cellSites, hk]
  have hprod (σ : Cfg V) :
      (∏ k, cellVec (cellSites (e ∘ cell) X k) (join he (ω, b) k) σ) =
        (∏ i, cellVec (cellSites cell X i) (ω i) σ) *
          ∏ k, if (b k).2 = ∅ then (1 : ℂ) else 0 := by
    rw [← (indices he).prod_comp, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      change cellVec (cellSites (e ∘ cell) X (e i)) (join he (ω, b) (e i)) σ = _
      rw [hleft, join_left]
    · refine Finset.prod_congr rfl fun k _ => ?_
      change cellVec (cellSites (e ∘ cell) X k.val) (join he (ω, b) k.val) σ = _
      rw [hright, join_right, cellVec_empty]
  by_cases h : Good b
  · simp [ampl, hprod, h, h _]
  · have hz : (∏ k, if (b k).2 = ∅ then (1 : ℂ) else 0) = 0 := by
      obtain ⟨k, hk⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)
    simp [ampl, hprod, h, hz]

/-- Integrating out unused coordinates preserves integrability in both directions
and the value of the real integral, including for a nonintegrable observable. -/
theorem transport (he : Function.Injective e) (F : (κ → Label V) → ℝ) (G : (ι → Label V) → ℝ)
    (h : ∀ ω b, F (join he (ω, b)) = if Good b then G ω else 0) :
    (Integrable F (allMeasure V κ) ↔ Integrable G (allMeasure V ι)) ∧
    (∫ ω, F ω ∂allMeasure V κ) = ∫ ω, G ω ∂allMeasure V ι := by
  have mp := join_preserving (V := V) he
  have hfg : F ∘ join he = fun z => G z.1 * mass z.2 := by
    funext ⟨ω, b⟩
    simp only [Function.comp_apply, h, mass, mul_ite, mul_one, mul_zero]
  constructor
  · rw [← mp.integrable_comp_emb (join he).measurableEmbedding, hfg]
    constructor
    · intro hf
      simpa only [integral_const_mul, integral_mass, mul_one] using hf.integral_prod_left
    · intro hg
      exact hg.mul_prod integrable_mass
  · rw [← mp.integral_comp' F]
    change (∫ z, (F ∘ join he) z ∂(allMeasure V ι).prod (allMeasure V (Extra e))) = _
    rw [hfg, integral_prod_mul, integral_mass, mul_one]

end Pad
end WeakExchange.Flex
