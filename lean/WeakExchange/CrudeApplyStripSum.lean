-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeApplyStripAmp
import Mathlib

/-! # Reindexing the active amplitudes in the two regions -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply.Strip

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney JointState Reading
open scoped ComplexConjugate Matrix

variable {d : Dim} {L : ℕ} [NeZero L] {W : Region d L}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {c : Sites d L → ι} {A : Finset ι} {u : ↥Wᶜ → ↥A}
  (hc : ∀ y : ↥Wᶜ, (u y).val = c y.val)
  (hE : ∀ x, x ∈ Wᶜ ↔ c x ∈ A)

/-- Sum over all other-hole sectors and ambient spin configurations.
Only configurations padded by zero on the exterior can contribute. -/
theorem sum_sectors (W : Region d L) (f : Region d L → Cfg (Sites d L) → ℝ)
    (g : TJConf ↥W → Finset ↥Wᶜ → ℝ)
    (hz : ∀ X ρ, (∃ z ∈ Wᶜ ∪ X, ρ z ≠ 0) → f X ρ = 0)
    (h : ∀ (S : Finset ↥W) (T : Finset ↥Wᶜ) (σ : Cfg ↥W),
      (∀ x ∈ S, σ x = 0) → f (whole W S T) (stitch W σ 0) = g (mkConf S σ) T) :
    ∑ X, ∑ ρ, f X ρ = ∑ a, ∑ T, g a T := by
  rw [sum_whole W,sum_conf]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hh (T : Finset ↥Wᶜ) :
      ∑ ρ, f (whole W S T) ρ = ∑ σ, f (whole W S T) (stitch W σ 0) :=
    sum_pad W _ fun ρ ⟨y,hy⟩ => hz _ ρ ⟨_,Finset.mem_union_left _ y.property,hy⟩
  simp_rw [hh]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hs : ∀ x ∈ S, σ x = 0
  · rw [ite_eq_left hs]
    exact Finset.sum_congr rfl fun T _ => h S T σ hs
  rw [ite_eq_right hs]
  push Not at hs
  obtain ⟨x,hx,hn⟩ := hs
  exact Finset.sum_eq_zero fun T _ => hz _ _ ⟨x.val,
    Finset.mem_union_right _ ((left_mem W S T x).mpr hx),by rwa [stitch_l]⟩

variable (ω : ↥A → Label ↥Wᶜ) (ψ : State d L κ) (i : κ)
    (S : Finset ↥W) (T : Finset ↥Wᶜ)

include hE in
lemma active_zero (X : Region d L) (x : Sites d L) (ρ : Cfg (Sites d L))
    (hn : ∃ z ∈ Wᶜ ∪ X, ρ z ≠ 0) :
    active c A W ω ψ i X x ρ = 0 := by
  obtain ⟨z,hz,hn⟩ := hn
  refine dummy_partAmpl ((sector_valid (fun η => ψ η i) X).2 x) ρ ⟨z,?_,hn⟩
  rcases Finset.mem_union.mp hz with hz|hz
  · exact Finset.mem_union_left _ (mem_extRegion_iff.mpr ((hE _).mp hz))
  · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hz)

lemma parity_unit (n : ℕ) : ‖(-1:ℂ)^n‖ = 1 := by simp

lemma phase_norm (W X : Region d L) (v : ℂ) :
    ‖phase W X * v‖ = ‖v‖ := by rw [norm_mul,phase_unit,one_mul]

include hc hE in
theorem site_sum (y : ↥Wᶜ) :
    ∑ X, sqn (active c A W ω ψ i X y.val) =
    ∑ a, ∑ T, ‖annihilate y (partialLabelFock W u ω ψ i a) T‖^2 := by
  unfold sqn
  refine sum_sectors W _ _ ?_ ?_
  · intro X ρ hn
    simp [active_zero hE ω ψ i X y.val ρ hn]
  · intro S T σ hs
    rw [← phase_norm W (whole W S T),active_right hc hE ω ψ i S T σ hs y,
      norm_mul,parity_unit,one_mul]

lemma update_stitch (σ : Cfg ↥W) (x : ↥W) (j : Fin 2) :
    Function.update (stitch W σ 0) x.val j = stitch W (Function.update σ x j) 0 := by
  funext z
  obtain ⟨z,rfl⟩ := (regionEquiv W).surjective z
  rcases z with z | z
  · by_cases he : z = x
    · subst z; simp
    · simp [he,show z.val ≠ x.val from fun h => he (Subtype.ext h)]
  · simp [(lr W x z).symm]

omit [NeZero L] in
lemma mkConf_update (S : Finset ↥W) (σ : Cfg ↥W) (x : ↥W) :
    mkConf (insert x S) (Function.update σ x 0) = Function.update (mkConf S σ) x none := by
  funext z
  by_cases he : z = x
  · simp [he,mkConf]
  · simp [he,mkConf]

include hc hE in
lemma tensor_active (σ : Cfg ↥W) (hs : ∀ z ∈ S, σ z = 0) (x : ↥W) (v : Spinor) :
    let a := mkConf S σ
    phase W (whole W S T) * tensorSpinAt x.val v
        (active c A W ω ψ i (whole W S T) x.val) (stitch W σ 0) =
      if a x = none then 0 else
        v ((a x).getD 0) * ((jwSign x S : ℂ) *
          partialLabelFock W u ω ψ i (Function.update a x none) T) := by
  intro a
  by_cases hx : x ∈ S
  · have he : a x = none := mkConf_eq_none.mpr hx
    have hz : sector (fun η => ψ η i) (whole W S T) x.val = 0 :=
      (sector_valid _ _).1 _ ((left_mem W S T x).mpr hx)
    simp [he,tensorSpinAt,active,hz,partAmpl_zero]
  · have he : a x = some (σ x) := by simp [a,mkConf,hx]
    have hs' (z) (hz : z ∈ S) : Function.update σ x 0 z = 0 := by
      rw [Function.update_of_ne (show z ≠ x from by rintro rfl; contradiction),hs z hz]
    rw [he,ite_eq_right (by simp),Option.getD_some,tensorSpinAt,stitch_l,
      update_stitch,mul_left_comm,active_left hc hE ω ψ i S T _ hs' x hx
        (Function.update_self ..),mkConf_update]

end WeakExchange.CrudeApply.Strip
