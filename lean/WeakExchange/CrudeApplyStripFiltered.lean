-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeApplyStripCap
import Mathlib

/-! # Matching the modulated near gradient and raw density in the hot estimates -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply.Strip

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney JointState Reading
open scoped ComplexConjugate Matrix

open HubbardTexture (sq2)
open HotCubes
variable {d : Dim} {L : ℕ} [NeZero L] {W : Region d L}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {τ : ℝ} {P : Finset (Region d L)}
    (s : Side W τ P ι κ)
    {q kc : ℕ} {R w ς ζ : ℝ} {O : Region d L}
    (ω : ReadSpace W τ P ι)
lemma diagonal_raw (x : Sites d L) :
    ∑ j : Fin 2, ((s.raw ω * (s.raw ω)ᴴ) (x,j) (x,j)).re = vacancy s ω x := by
  have h (z : ℂ) : (z * star z).re = ‖z‖^2 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,h]
  rw [Finset.sum_comm]
  by_cases hx : x ∈ Wᶜ
  · have hu (t : Side.Column W κ) :
        ∑ j, ‖s.raw ω (x,j) t‖^2 = ‖annihilate ⟨x,hx⟩ (s.f ω t.2.1 t.1) t.2.2‖^2 := by
      simp only [Side.raw,Matrix.of_apply,extendAmp,dite_eq_left hx,norm_mul,mul_pow]
      change (∑ j, ‖s.χ ω x j‖^2 * ‖annihilate ⟨x,hx⟩ (s.f ω t.2.1 t.1) t.2.2‖^2) = _
      rw [← Finset.sum_mul,s.χ_unit,one_mul]
    simp only [hu,vacancy,dite_eq_left hx,Side.Column,Fintype.sum_prod_type,PiLp.norm_sq_eq_of_L2]
  · simp only [Side.raw,Matrix.of_apply,extendAmp,dite_eq_right hx,vacancy,mul_zero,
      norm_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero]

lemma column_mul (ς : ℝ) (kc : ℕ) (φ : Sites d L → ℝ)
    (x : Sites d L) (j : Fin 2) (t : Side.Column W κ) :
    (φ x:ℂ) * s.filtered ς kc ω (x,j) t =
      weightedG Wᶜ (whitneyKernel d L ς kc Wᶜ) (labelSpinor Wᶜ s.cell ω.2)
        φ (s.f ω t.2.1 t.1) t.2.2 x j := by
  rw [← s.filtered_column ς kc ω φ x j t, scalarSiteDiag,Matrix.diagonal_mul]

lemma bond_columns (ς : ℝ) (kc : ℕ) (φ : Sites d L → ℝ) (x y : Sites d L) :
    (∑ j, ∑ t, ‖(φ y:ℂ) * s.filtered ς kc ω (y,j) t -
      (φ x:ℂ) * s.filtered ς kc ω (x,j) t‖^2) = s.bond ς kc ω φ x y := by
  simp only [column_mul]
  rw [Finset.sum_comm]
  simp only [Side.Column,Fintype.sum_prod_type,Side.bond,exteriorPair,sq2,Pi.sub_apply]

lemma bond_columns_one (ς : ℝ) (kc : ℕ) (x y : Sites d L) :
    (∑ j, ∑ t, ‖s.filtered ς kc ω (y,j) t - s.filtered ς kc ω (x,j) t‖^2) =
      s.bond ς kc ω (fun _ => 1) x y := by
  simpa only [Complex.ofReal_one,one_mul] using bond_columns s ω ς kc (fun _ => 1) x y

omit [Fintype ι] [DecidableEq ι] in
lemma matrix_contracts (ς : ℝ) (kc : ℕ) (x : Sites d L) (v : Spinor) :
    sq2 (s.matrixField ς kc ω x *ᵥ v) ≤ sq2 v :=
  textureMatrix_contracts textureCutoff_mem_Icc (fun _ => textureCutoff_eq_zero) _ _

theorem near_modified
    (hq : 0 < q) (hd : q ∣ L) (hR : 2 ≤ R) (hw : 1 ≤ w)
    (hz : 0 < ζ) (hz' : ζ ≤ 1/100) (hzR : 4*ζ+1/R ≤ 1)
    (hς : 0 < ς) (hs : ς ≤ 1) (hL : 2^kc ∣ L)
    (hac : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hloc : ∀ z ∈ corners d L q,
      ((cube q z) ∩ thicken d (10*w*R) (rim d W ∪ rim d Wᶜ)).Nonempty →
        z ∈ surfaceCubes d q O)
    (K : Cells d L R w) (N : Region d L) (Q B : Sites d L → ℝ) :
    let H := hotCubes d q R O Q B
    let φ := hotKeepWeight K q W N H
    (∑ e ∈ nearSurfaceBonds d L W Finset.univ (4*ζ*R), s.bond ς kc ω φ e.1 e.2) ≤
      ∑ z ∈ coldCubes d q R O Q B,
        (2 * (∑ e ∈ nearSurfaceBonds d L W (cube q z) (4*ζ*R),
          s.bond ς kc ω (fun _ => 1) e.1 e.2) +
         (9 * (d.toNat:ℝ) * Real.pi^2 / R^2) *
           ∑ x ∈ crudeLayer d W (cube q z) (5*ζ*R), vacancy s ω x) := by
  intro H φ
  have hb := nearSurface_attenuated_sum_le (𝔑_orig := N) hq hd hR hw hz hz' hzR hς hs hL hac
    K s.nonempty hloc Q B (matrix_contracts s ω ς kc) (s.raw ω)
  let U := nearSurfaceBonds d L W Finset.univ (4*ζ*R)
  let B₀ := (surfaceCubes d q O).biUnion fun z => nearSurfaceBonds d L W (cube q z) (4*ζ*R)
  have he : U = B₀ := by
    ext e
    constructor
    · intro he
      have ht := covered_start hq hd (by linarith : 0 < R) (by linarith : 4*ζ ≤ 10*w)
        hloc e he s.nonempty
      obtain ⟨z,hz,hx,_⟩ := ht
      obtain ⟨hm,ha⟩ := Finset.mem_filter.mp he
      exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_filter.mpr
        ⟨hm,mem_crudeLayer_iff.mpr ⟨hx,(mem_crudeLayer_iff.mp ha).2⟩⟩⟩
    · intro he
      obtain ⟨z,_,he⟩ := Finset.mem_biUnion.mp he
      obtain ⟨hm,ha⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨hm,mem_crudeLayer_iff.mpr
        ⟨Finset.mem_univ _,(mem_crudeLayer_iff.mp ha).2⟩⟩
  change (∑ e ∈ U, _) ≤ _
  rw [he]
  simp only [← bond_columns_one,← bond_columns s ω ς kc φ,← diagonal_raw]
  exact hb

end WeakExchange.CrudeApply.Strip
