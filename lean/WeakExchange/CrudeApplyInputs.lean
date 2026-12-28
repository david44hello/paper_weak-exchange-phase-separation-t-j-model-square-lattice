-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeApplyRead
import Mathlib

/-! # All crude inputs except the specified angle estimate -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney Reading
open scoped ComplexConjugate

variable {d : Dim} {L kc l : ℕ} [NeZero L] {ς : ℝ} {I : Region d L}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]


/-- Choose the dimension-only constants from the proved Section 8 theorem. -/
def constants (d : Dim) (Cgeo Cang τ : ℝ) : CrudeConsts where
  C_geo := Cgeo
  C_read := readBondConst d 1 τ
  C_free := 1
  C_mark := (ensemble_prices d).choose
  C_wall := (ensemble_prices d).choose_spec.choose
  C_edge := (ensemble_prices d).choose_spec.choose_spec.choose
  C_path := pathConst d
  C_N := 648
  C_ang := Cang

lemma constants_valid (d : Dim) {Cgeo Cang : ℝ} (hg : 0 ≤ Cgeo) (ha : 0 ≤ Cang) (τ : ℝ) :
    (constants d Cgeo Cang τ).Valid := by
  have h := (ensemble_prices d).choose_spec.choose_spec.choose_spec
  exact ⟨hg,readBondConst_nonneg d zero_lt_one τ,zero_le_one,h.1.le,h.2.1.le,
    h.2.2.1.le,le_trans (by norm_num : (0:ℝ) ≤ 3) (three_le_pathConst d),
    by change (0:ℝ) ≤ 648; norm_num,ha⟩

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {π : Law Ω}
  {I₀ : Ω → Region d L} {c : Ω → Sites d L → ι} {A : Ω → Finset ι}
  {P : Ω → Finset (Region d L)} {Y : Region d L}
  {ζ R s τ Cgeo Cang : ℝ} {ψ : State d L κ}

set_option maxHeartbeats 650000 in
/-- Every field in Sections 8 through 11 except the averaged angle inequality
is discharged here. In particular the path and gradient inequalities are
for the same `field` and the same `kernel`. -/
theorem section_inputs (Cgeo : ℝ) (hl : 5 ≤ l)
    (hL : 2^kc ∣ L) (hL2 : 2 ≤ L) (hς : 0 < ς) (hs : ς ≤ 1/6)
    (hE : ∀ a, 0 < π.weight a → ∀ x, x ∈ (I₀ a)ᶜ ↔ c a x ∈ A a)
    (hp : ∀ a, 0 < π.weight a → IsCellPartition d l (c a) (A a))
    (hsp : ∀ a, 0 < π.weight a → Paths.HasWallSpacing l (cross (c a)))
    (hang : AngleMean π I₀ c A P Y Cang ς ζ s R kc l τ ψ) :
    CrudeSectionInputs d π I₀ (fun a => cross (c a)) Y (constants d Cgeo Cang τ)
      ς ζ s R kc l (fields I₀ c A ς kc (paddedRead τ P ψ)) ψ (paddedRead τ P ψ) := by
  let f := paddedRead τ P ψ
  have prices (a) (ha : 0 < π.weight a) (t : Outcomes τ P) :=
    (ensemble_prices d).choose_spec.choose_spec.choose_spec.2.2.2
      (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℂ κ)).toLinearIsometry
      (f a t) (c a) (A a) hl (hp a ha)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a _ t x y
    exact total_nn (A a) (f a t) (fun X g ω => whit (c a) (A a) (I₀ a) ς kc X g ω x y)
      fun _ _ _ => sq_nonneg _
  · intro a ha t e he
    obtain ⟨hxy,hadj⟩ := Finset.mem_filter.mp he
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    have hx' := (hE a ha _).mp hx
    have hy' := (hE a ha _).mp hy
    simp only [fields, constants, one_mul]
    rw [total_free _ _ _ _ _ hx' hy']
    split
    · rename_i hc
      exact (prices a ha t).2.1 _ _ hx' hy' hc hadj.1
    · exact add_nonneg (Plaquette.ordCost_nonneg ..) (Plaquette.ordCost_nonneg ..)
  · intro a ha t x _
    exact (prices a ha t).1 x
  · intro a ha t e he hw
    obtain ⟨hxy,hadj⟩ := Finset.mem_filter.mp he
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    have hx' := (hE a ha _).mp hx
    have hy' := (hE a ha _).mp hy
    simp only [fields]
    rw [total_allowed _ _ _ _ _ hx' hy']
    exact (prices a ha t).2.2.1 _ _ hx' hy' hw hadj
  · intro a ha t e he
    obtain ⟨hxy,hadj⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp he).1
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    have hx' : c a e.1 ∉ A a := fun h => Finset.mem_compl.mp ((hE a ha _).mpr h) hx
    have hy' := (hE a ha _).mp hy
    simp only [fields, edge, dite_eq_left hy']
    exact (prices a ha t).2.2.2 _ _ hy' hx' hadj
  · intro a ha hi t U hu
    exact integrated_paths (c a) (A a) (f a t) (hE a ha) hl (hp a ha) (hsp a ha)
      hL hL2 hς hs hi hu
  · intro a ha t B
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun e _ =>
      total_grad (c a) (A a) (f a t) (hE a ha) hL ς e.1 e.2
  · intro a _ t x y
    exact total_nn (A a) (f a t) (fun X g ω => angle (c a) (A a) (I₀ a) ς kc X g ω x y)
      fun _ _ _ => angle_nn ..
  · intro Ystar
    have he (a) : (∑ t, singleAngle (I₀ a) (c a) (A a) Y ς ζ R kc (paddedRead τ P ψ a t)) =
        ∑ t : ReadOutcome d L τ (P a),
          singleAngle (I₀ a) (c a) (A a) Y ς ζ R kc (readWave d τ (P a) t ψ) :=
      paddedRead_sum τ P ψ a _ (singleAngle_zero ..)
    unfold AngleMean at hang
    simp_rw [← he] at hang
    exact hang

end WeakExchange.CrudeApply
