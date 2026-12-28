-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeApplyLabels
import Mathlib

/-! # Read-space observables for the interface and the texture -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney JointState Reading
open scoped ComplexConjugate

variable {d : Dim} {L kc l : ℕ} [NeZero L] {ς : ℝ} {I : Region d L}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]


variable (c : Sites d L → ι) (A : Finset ι) (hE : ∀ x, x ∈ Iᶜ ↔ c x ∈ A)

/-- The same quadratic interface observable also applies to blocked hops.
Dummy spins make insertion of the unit spinor isometric. -/
def face (X : Region d L) (g : Sector d L) (ω : Labels d L A) (x y : Sites d L) : ℝ :=
  sqn (fun σ => partAmpl c A (insert y X) ω (g y) σ -
    tensorSpinAt x (chi c A ω y) (partAmpl c A (insert x X) ω (g x)) σ)

lemma face_price (hl : 5 ≤ l) (hp : IsCellPartition d l c A) (X : Region d L)
    (g : Sector d L) (hg : IsHoleFamily X g) {x y : Sites d L}
    (hx : c x ∉ A) (hy : c y ∈ A) (ha : (torusGraph d.toNat L).Adj x y) :
    Integrable (fun ω => face c A X g ω x y) (μ d L A) ∧
    (∫ ω, face c A X g ω x y ∂μ d L A) =
      if y ∈ X then sqn (g x)
      else if x ∈ X then sqn (g y)
      else ∫ ω, face c A X g ω x y ∂μ d L A := by
  by_cases hyx : y ∈ X
  · have he (ω : Labels d L A) :
        face c A X g ω x y = sqn (partAmpl c A (insert x X) ω (g x)) := by
      rw [← sqn_tensorSpinAt x (chi c A ω y) (by
        rw [chi, dite_eq_left hy]; exact dirVec_norm_sq_sum _) _
        (fun σ h => dummy_partAmpl (hg.2 x) σ
          ⟨x,Finset.mem_union_right _ (Finset.mem_insert_self ..),h⟩)]
      simp [face,hg.1 y hyx,partAmpl_zero,sqn]
    simp only [he,ite_eq_left hyx]
    exact integral_sqn_partAmpl ..
  rw [ite_eq_right hyx]
  by_cases hxx : x ∈ X
  · have he (ω : Labels d L A) :
        face c A X g ω x y = sqn (partAmpl c A (insert y X) ω (g y)) := by
      simp [face,hg.1 x hxx,partAmpl_zero,tensorSpinAt]
    simp only [he,ite_eq_left hxx]
    exact integral_sqn_partAmpl ..
  rw [ite_eq_right hxx]
  obtain ⟨_,_,hb⟩ := lemma_8_5_surface d
  refine ⟨?_,rfl⟩
  simp only [face,chi,dite_eq_left hy]
  exact (hb l c A X (g x) (g y) x y hy hl hp hx ha hxx hyx (hg.2 x)).1

/-- Sum a sector integrand at an exterior label, retaining the purification. -/
def obs (I : Region d L) (A : Finset ι) (ψ : State d L κ)
    (T : Region d L → Sector d L → Labels d L A → ℝ) (ω : ↥A → Label ↥Iᶜ) : ℝ :=
  ∑ r : κ, ∑ X : Region d L, T X (sector (fun η => ψ η r) X) (liftLabels Iᶜ ω)

omit [Fintype ι] [DecidableEq ι] in
lemma obs_total (I : Region d L) (ψ : State d L κ)
    (T : Region d L → Sector d L → Labels d L A → ℝ)
    (hi : ∀ X g, IsHoleFamily X g →
      Integrable (fun ω => T X g (liftLabels Iᶜ ω)) (partialLabelMeasure I ↥A) ∧
      (∫ ω, T X g (liftLabels Iᶜ ω) ∂partialLabelMeasure I ↥A) = ∫ ω, T X g ω ∂μ d L A) :
    Integrable (obs I A ψ T) (partialLabelMeasure I ↥A) ∧
      (∫ ω, obs I A ψ T ω ∂partialLabelMeasure I ↥A) = total A ψ T := by
  have h (r : κ) (X : Region d L) := hi X _ (sector_valid (fun η => ψ η r) X)
  unfold obs total
  refine ⟨integrable_finsetSum _ (fun r _ => integrable_finsetSum _ fun X _ => (h r X).1),?_⟩
  rw [integral_finsetSum _ (fun r _ => integrable_finsetSum _ fun X _ => (h r X).1)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_finsetSum _ (fun X _ => (h r X).1)]
  exact Finset.sum_congr rfl fun X _ => (h r X).2

variable (ψ : State d L κ)

include hE in
lemma face_obs (hl : 5 ≤ l) (hp : IsCellPartition d l c A) {x y : Sites d L}
    (hx : x ∈ I) (hy : y ∈ Iᶜ) (ha : (torusGraph d.toNat L).Adj x y) :
    let F := obs I A ψ (fun X g ω => face c A X g ω x y)
    Integrable F (partialLabelMeasure I ↥A) ∧
      (∫ ω, F ω ∂partialLabelMeasure I ↥A) = edge c A ψ x y := by
  have hx' : c x ∉ A := fun h => Finset.mem_compl.mp ((hE x).mpr h) hx
  have hy' := (hE y).mp hy
  have hf (X g) (hg : IsHoleFamily X g) := face_price c A hl hp X g hg hx' hy' ha
  have hh := obs_total A I ψ (fun X g ω => face c A X g ω x y) (by
    intro X g hg
    refine label_integral Iᶜ (hf X g hg).1 fun ω hbad => ?_
    simp [face,part_bad c A hE ω hbad,sqn,tensorSpinAt])
  refine ⟨hh.1,hh.2.trans ?_⟩
  rw [edge,dite_eq_left hy']
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun X _ => ?_
  have ht := (hf X _ (sector_valid (fun η => ψ η r) X)).2
  simpa only [face,chi,dite_eq_left hy',sector] using ht

include hE in
lemma site_obs {x : Sites d L} (hx : x ∈ Iᶜ) :
    let F := obs I A ψ (fun X g ω => ‖field c A X g ω x‖^2)
    Integrable F (partialLabelMeasure I ↥A) ∧
      (∫ ω, F ω ∂partialLabelMeasure I ↥A) = Exclusion.siteWt ψ x := by
  have hx' := (hE x).mp hx
  have hh := obs_total A I ψ (fun X g ω => ‖field c A X g ω x‖^2) (by
    intro X g _
    refine label_integral (β := ↥A) Iᶜ (f := fun ω => ‖field c A X g ω x‖^2) ?_
      fun ω hbad => ?_
    · simp only [field_sq c A X g _ x hx']
      exact (integral_sqn_partAmpl c A (insert x X) (g x)).1
    · simp [field_bad c A hE ω hbad])
  refine ⟨hh.1,hh.2.trans ?_⟩
  let J := (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℂ κ)).toLinearIsometry
  refine Eq.trans ?_ (sum_component_site J ψ x)
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Eq.trans ?_ (sum_sqn_site (stdSign _) (component J ψ r) x)
  refine Finset.sum_congr rfl fun X _ => ?_
  simp only [field_sq c A X _ _ x hx']
  exact (integral_sqn_partAmpl c A (insert x X) (sector (component J ψ r) X x)).2

end WeakExchange.CrudeApply
