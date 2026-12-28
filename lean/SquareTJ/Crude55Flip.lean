-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Crude55Angle
public import HubbardTexture.Angle.Flip
import all HubbardTexture.Angle.Frames
import all HubbardTexture.Angle.Flip
import all HubbardDoping.Spin.Wall
import all WeakExchange.TextureSpin
import Mathlib

/-!
# The angle between one spin and the direction of a cell (`SquareTJ.Crude55Flip`)

For a spin at `s` outside of the cell `A` the weight of the labels with the spin at `s` opposite to
the direction of `A` is at most one half of the uncertainty `firstW A` of this direction, plus the
singlets of `s` with `A` and the weight of the labels with many flipped sites.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Crude55

open HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory
open scoped BigOperators Matrix ComplexConjugate

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The singlets of `s` with the sites of `A`. -/
def siteSing (A : Finset V) (s : V) (Ψ : Cfg V → ℂ) : ℝ := ∑ p ∈ A, pairE s p Ψ

/-- The weight of the sectors with more than `|A| / 8` flipped sites. -/
def manyW (A : Finset V) (Ψ : Cfg V → ℂ) : ℝ :=
  ∑ ν ∈ (Finset.range (A.card / 2 + 1)).filter (fun ν => A.card < 8 * ν), sqn (secPart A ν Ψ)

lemma siteSing_nonneg (A : Finset V) (s : V) (Ψ : Cfg V → ℂ) : 0 ≤ siteSing A s Ψ :=
  Finset.sum_nonneg fun q _ => spinPairE_nn s q Ψ

lemma manyW_nonneg (A : Finset V) (Ψ : Cfg V → ℂ) : 0 ≤ manyW A Ψ :=
  Finset.sum_nonneg fun _ _ => sqn_nn _

lemma siteSing_eq (A : Finset V) (s : V) (hs : s ∉ A) (Ψ : Cfg V → ℂ) :
    siteSing A s Ψ = quad (∑ p ∈ A, pairOp s p) Ψ := by
  unfold siteSing
  rw [WeakExchange.quad_finset_sum_op]
  exact Finset.sum_congr rfl fun p hp =>
    ((pairOp_proj (fun h : s = p => hs (h ▸ hp))).2.2 Ψ).symm

lemma siteSing_spin (A : Finset V) (s : V) (hs : s ∉ A) (Ψ : Cfg V → ℂ) :
    quad (∑ a : Fin 3, spinA {s} a * spinA A a) Ψ =
      (A.card : ℝ) / 4 * sqn Ψ - siteSing A s Ψ := by
  rw [siteSing_eq A s hs, sum_pairOp_site A s hs, WeakExchange.quad_sub_op]
  have h : ((A.card : ℂ) / 4) • (1 : Op V) = (((A.card : ℝ) / 4 : ℝ) : ℂ) • (1 : Op V) := by
    push_cast
    rfl
  rw [h, WeakExchange.quad_real_smul_op, WeakExchange.quad_one_eq_sqn]
  ring

lemma spinDot_commute (A : Finset V) (s : V) (hs : s ∉ A) (k : ℕ) :
    Commute (spinProj A k) (∑ a : Fin 3, spinA {s} a * spinA A a) :=
  Commute.sum_right _ _ _ fun a _ =>
    (WeakExchange.spinProj_commute_spinA_of_disjoint
      (Finset.disjoint_singleton_right.mpr hs) k a).mul_right (spinA_commute_spinProj A k a)

/-- The singlets with `s` split over the sectors of `A`. -/
lemma sum_siteSing_secPart (A : Finset V) (s : V) (hs : s ∉ A) (Ψ : Cfg V → ℂ) :
    ∑ ν ∈ Finset.range (A.card / 2 + 1), siteSing A s (secPart A ν Ψ) = siteSing A s Ψ := by
  have h1 : ∀ Φ : Cfg V → ℂ, siteSing A s Φ =
      (A.card : ℝ) / 4 * sqn Φ - quad (∑ a : Fin 3, spinA {s} a * spinA A a) Φ := fun Φ => by
    rw [siteSing_spin A s hs]
    ring
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_sqn_secPart]
  congr 1
  set D : Op V := ∑ a : Fin 3, spinA {s} a * spinA A a
  have h2 : ∀ ν, quad D (secPart A ν Ψ) = quad (D * spinProj A (A.card - 2 * ν)) Ψ := by
    intro ν
    have hP := (spinProj_facts A).1 (A.card - 2 * ν)
    unfold secPart
    rw [← WeakExchange.quad_conj_selfAdjoint _ D hP.1, (spinDot_commute A s hs _).eq, mul_assoc,
      hP.2.1]
  simp_rw [h2]
  rw [← WeakExchange.quad_finset_sum_op, ← Finset.mul_sum, (spinProj_facts A).2.2.2, mul_one]

/-- The sum over the flipped sets of one size, for one direction. -/
private lemma flippedVec_sum (A : Finset V) (s : V) (hs : s ∉ A) {ν : ℕ} (hν : 2 * ν ≤ A.card) (z : Dir)
    (Ψ : Cfg V → ℂ) :
    ∑ B ∈ A.powersetCard ν, partNorm (insert s A) (flippedVec A s (z, B)) Ψ =
      (((A.card - 2 * ν : ℕ) : ℝ) + 1) * quad (topFlip A s ν (dirVec z)) Ψ := by
  set k := A.card - 2 * ν with hk
  have hχ : ip (dirVec z) (dirVec z) = 1 := dirVec_unit z
  set b : ℝ := Real.sqrt ((k : ℝ) + 1)
  set M : Op V := (b : ℂ) • spinProj A k
  have hSM : Supp (insert s A) M := fun σ τ h => by
    have h0 := (supp_spinProj A k).mono (Finset.subset_insert s A) σ τ h
    simp only [M, Matrix.smul_apply, h0, smul_zero]
  have hvec : ∀ B ∈ A.powersetCard ν, partNorm (insert s A) (flippedVec A s (z, B)) Ψ =
      partNorm (insert s A) (M *ᵥ withSpin A s (dirVec z) (perp (dirVec z)) B) Ψ := by
    intro B hB
    obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.1 hB
    rw [flippedVec_eq hs z B h1 k (by omega), Matrix.smul_mulVec]
  rw [Finset.sum_congr rfl hvec, frame_one hs hSM, topFlip_eq A s hs hχ ν]
  set d := siteOp s (Matrix.vecMulVec (perp (dirVec z)) (star (perp (dirVec z))))
  set W := weightProj A (dirVec z) ν
  have hP := (spinProj_facts A).1 k
  have hPW : Commute (spinProj A k) W :=
    spinProj_commute A k _ (weightProj_facts A (dirVec z) hχ ν).2.2.2
  have hPd : Commute (spinProj A k) d := (com_out_spinProj A k s hs _).symm
  have hstar : star M = (b : ℂ) • spinProj A k := by
    simp only [M, star_smul, hP.1.star_eq, RCLike.star_def, Complex.conj_ofReal]
  have hb : (b : ℂ) * (b : ℂ) = ((((k : ℝ) + 1 : ℝ)) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  have hM : M * (W * d) * star M = ((((k : ℝ) + 1 : ℝ)) : ℂ) • (topProj A (dirVec z) ν * d) := by
    have h1 : spinProj A k * (W * d) * spinProj A k = topProj A (dirVec z) ν * d := by
      rw [topProj, ← hk, mul_assoc, ((hPW.mul_right hPd).symm).eq, ← mul_assoc, hP.2.1, ← mul_assoc]
    rw [hstar]
    simp only [M, smul_mul_assoc, mul_smul_comm, smul_smul, hb]
    rw [h1]
  rw [hM, WeakExchange.quad_real_smul_op]

/-- The integral over the direction for `ν` flipped sites. -/
private lemma flippedVec_dir (A : Finset V) (s : V) (hs : s ∉ A) {ν : ℕ} (hν : 2 * ν ≤ A.card)
    (Ψ : Cfg V → ℂ) :
    (((A.card - 2 * ν : ℕ) : ℝ) + 1) * ∫ z, quad (topFlip A s ν (dirVec z)) Ψ ∂dirMeasure =
      1 / 2 * sqn (secPart A ν Ψ) - eOf A ν * ((A.card : ℝ) / 4 * sqn (secPart A ν Ψ) -
        siteSing A s (secPart A ν Ψ)) := by
  set k := A.card - 2 * ν with hk
  have c1 := cont_topProj A ν
  have c2 : ∀ a, Continuous fun χ : Fin 2 → ℂ => (nvec χ a : ℂ) • topProj A χ ν :=
    fun a => cont_smulM (cont_nvecC a) c1
  have c3 : ∀ a, Continuous fun χ : Fin 2 → ℂ => spinA {s} a * ((nvec χ a : ℂ) • topProj A χ ν) :=
    fun a => continuous_const.mul (c2 a)
  have i1 : Integrable (fun z : Dir => quad (topProj A (dirVec z) ν) Ψ) dirMeasure :=
    integrable_dir (cont_quad c1 Ψ)
  have i3 : ∀ a, Integrable (fun z : Dir =>
      quad (spinA {s} a * ((nvec (dirVec z) a : ℂ) • topProj A (dirVec z) ν)) Ψ) dirMeasure :=
    fun a => integrable_dir (cont_quad (c3 a) Ψ)
  have e0 : ∀ z : Dir, quad (topFlip A s ν (dirVec z)) Ψ =
      1 / 2 * quad (topProj A (dirVec z) ν) Ψ -
        ∑ a, quad (spinA {s} a * ((nvec (dirVec z) a : ℂ) • topProj A (dirVec z) ν)) Ψ := by
    intro z
    rw [topFlip, WeakExchange.quad_sub_op, WeakExchange.quad_real_smul_op,
      WeakExchange.quad_finset_sum_op]
  simp_rw [e0]
  rw [integral_sub (i1.const_mul _) (integrable_finsetSum _ fun a _ => i3 a), integral_const_mul,
    integral_finsetSum _ fun a _ => i3 a, int_dir (M := fun χ => topProj A χ ν) c1,
    mint_top A ν hν k (by omega), WeakExchange.quad_real_smul_op]
  have e1 : ∀ a, ∫ z, quad (spinA {s} a * ((nvec (dirVec z) a : ℂ) • topProj A (dirVec z) ν)) Ψ
      ∂dirMeasure = (((k : ℝ) + 1) * ((k : ℝ) / 2 + 1))⁻¹ *
        quad (spinA {s} a * spinA A a * spinProj A k) Ψ := by
    intro a
    rw [int_dir (M := fun χ => spinA {s} a * ((nvec χ a : ℂ) • topProj A χ ν)) (c3 a),
      mint_const_mul _ (c2 a), mint_top_one A ν hν k (by omega) a, mul_smul_comm,
      WeakExchange.quad_real_smul_op, mul_assoc]
  rw [Finset.sum_congr rfl fun a _ => e1 a, ← Finset.mul_sum, ← WeakExchange.quad_finset_sum_op,
    ← Finset.sum_mul]
  have hP := (spinProj_facts A).1 k
  have e2 : quad ((∑ a, spinA {s} a * spinA A a) * spinProj A k) Ψ =
      (A.card : ℝ) / 4 * sqn (secPart A ν Ψ) - siteSing A s (secPart A ν Ψ) := by
    rw [← siteSing_spin A s hs]
    unfold secPart
    rw [← hk, ← WeakExchange.quad_conj_selfAdjoint _ _ hP.1, (spinDot_commute A s hs k).eq,
      mul_assoc, hP.2.1]
  rw [e2, sqn_secPart A ν Ψ, ← hk]
  unfold eOf
  rw [← hk]
  have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (k : ℝ) / 2 + 1 := by positivity
  field_simp

/-- The bound for one sector: half of the uncertainty and the singlets. -/
lemma sector_flip_le (A : Finset V) (s : V) (ν : ℕ) (Φ : Cfg V → ℂ) :
    1 / 2 * sqn Φ - eOf A ν * ((A.card : ℝ) / 4 * sqn Φ - siteSing A s Φ) ≤
      1 / 2 * (eOf A ν * sqn Φ) + eOf A ν * siteSing A s Φ := by
  have he := eOf_pos A ν
  have h0 := sqn_nn Φ
  have hk : (((A.card - 2 * ν : ℕ) : ℝ)) ≤ (A.card : ℝ) := by exact_mod_cast Nat.sub_le _ _
  have h1 : eOf A ν * (((A.card - 2 * ν : ℕ) : ℝ) / 2) ≤ eOf A ν * ((A.card : ℝ) / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) he.le
  rw [eOf_mul] at h1
  nlinarith [mul_le_mul_of_nonneg_right h1 h0]

/-- The bound for one sector with many flipped sites. -/
lemma sector_flip_le_one (A : Finset V) (s : V) (hs : s ∉ A) (ν : ℕ) (Ψ : Cfg V → ℂ) :
    1 / 2 * sqn (secPart A ν Ψ) - eOf A ν * ((A.card : ℝ) / 4 * sqn (secPart A ν Ψ) -
      siteSing A s (secPart A ν Ψ)) ≤ sqn (secPart A ν Ψ) := by
  set Φ := secPart A ν Ψ
  have he := eOf_pos A ν
  have h0 := sqn_nn Φ
  have hneg := SurfaceHop.sigma_dot_spinA_ge_neg A s hs (A.card - 2 * ν) Φ (secPart_idem A ν Ψ)
  have h2 : ∑ a : Fin 3, siteOp s (sigma a) * spinA A a =
      ((2 : ℝ) : ℂ) • ∑ a : Fin 3, spinA {s} a * spinA A a := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hs1 : spinA {s} a = (1 / 2 : ℂ) • siteOp s (sigma a) := by
      unfold spinA
      rw [Finset.sum_singleton]
      ext σ τ
      simp only [siteOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [hs1, Matrix.smul_mul, smul_smul]
    norm_num
  rw [h2, WeakExchange.quad_real_smul_op, siteSing_spin A s hs] at hneg
  have h3 : eOf A ν * (((A.card - 2 * ν : ℕ) : ℝ) / 2 + 1) = 1 := by
    unfold eOf
    field_simp
  have h4 := mul_le_mul_of_nonneg_left hneg he.le
  have h5 : eOf A ν * -((((A.card - 2 * ν : ℕ) : ℝ) / 2 + 1) * sqn Φ) = -sqn Φ := by
    rw [mul_neg, ← mul_assoc, h3, one_mul]
  rw [h5] at h4
  nlinarith

lemma eOf_few {A : Finset V} {ν : ℕ} (hA : 1 ≤ A.card) (h : 8 * ν ≤ A.card) :
    eOf A ν ≤ 3 / (A.card : ℝ) := by
  have hA' : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA
  have hk : (3 : ℝ) / 4 * (A.card : ℝ) ≤ ((A.card - 2 * ν : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    have h1 : 8 * (ν : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast h
    push_cast
    linarith
  unfold eOf
  rw [div_le_div_iff₀ (by positivity) hA']
  linarith

/-- **The angle of one spin to a cell.** -/
theorem flipped_upper (A : Finset V) (s : V) (hs : s ∉ A) (hA : 1 ≤ A.card) (Ψ : Cfg V → ℂ) :
    ∫ p : Label V, partNorm (insert s A) (flippedVec A s p) Ψ ∂labelMeasure V ≤
      1 / 2 * firstW A Ψ + 3 / (A.card : ℝ) * siteSing A s Ψ + manyW A Ψ := by
  have hint := (product_resolution A s hs Ψ).2.1
  have hcount : IsFiniteMeasure (Measure.count : Measure (Finset V)) := inferInstance
  have hsec : ∫ p : Label V, partNorm (insert s A) (flippedVec A s p) Ψ ∂labelMeasure V =
      ∫ z, ∑ B : Finset V, partNorm (insert s A) (flippedVec A s (z, B)) Ψ ∂dirMeasure := by
    unfold labelMeasure at hint ⊢
    rw [integral_prod _ hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    exact integral_count _
  have hz : ∀ z : Dir, ∑ B : Finset V, partNorm (insert s A) (flippedVec A s (z, B)) Ψ =
      ∑ ν ∈ Finset.range (A.card / 2 + 1),
        (((A.card - 2 * ν : ℕ) : ℝ) + 1) * quad (topFlip A s ν (dirVec z)) Ψ := by
    intro z
    rw [WeakExchange.sum_finset_by_card A
      (fun B => partNorm (insert s A) (flippedVec A s (z, B)) Ψ)]
    · refine Finset.sum_congr rfl fun ν hν => flippedVec_sum A s hs ?_ z Ψ
      have := Finset.mem_range.mp hν
      omega
    · intro B hB
      have h0 : flippedVec A s (z, B) = fun _ => 0 := by
        funext σ
        have hc : cellVec A (z, B) = 0 := ite_eq_right hB
        simp [flippedVec, hc]
      rw [h0]
      simp [partNorm]
  rw [hsec]
  simp_rw [hz]
  have hi : ∀ ν ∈ Finset.range (A.card / 2 + 1), Integrable (fun z : Dir =>
      (((A.card - 2 * ν : ℕ) : ℝ) + 1) * quad (topFlip A s ν (dirVec z)) Ψ) dirMeasure :=
    fun ν _ => (integrable_dir (cont_quad (cont_topFlip A s ν) Ψ)).const_mul _
  rw [integral_finsetSum _ hi]
  have hterm : ∀ ν ∈ Finset.range (A.card / 2 + 1),
      ∫ z, (((A.card - 2 * ν : ℕ) : ℝ) + 1) * quad (topFlip A s ν (dirVec z)) Ψ ∂dirMeasure ≤
        1 / 2 * (eOf A ν * sqn (secPart A ν Ψ)) +
          3 / (A.card : ℝ) * siteSing A s (secPart A ν Ψ) +
          (if A.card < 8 * ν then sqn (secPart A ν Ψ) else 0) := by
    intro ν hν
    have h2 : 2 * ν ≤ A.card := by have := Finset.mem_range.mp hν; omega
    rw [integral_const_mul, flippedVec_dir A s hs h2 Ψ]
    have hT := siteSing_nonneg A s (secPart A ν Ψ)
    have h0 := sqn_nn (secPart A ν Ψ)
    have he := eOf_pos A ν
    have h3 : 0 ≤ 3 / (A.card : ℝ) * siteSing A s (secPart A ν Ψ) := by positivity
    by_cases hm : A.card < 8 * ν
    · rw [ite_eq_left hm]
      have h4 : 0 ≤ 1 / 2 * (eOf A ν * sqn (secPart A ν Ψ)) := by positivity
      linarith [sector_flip_le_one A s hs ν Ψ]
    · rw [ite_eq_right hm, add_zero]
      refine (sector_flip_le A s ν _).trans (add_le_add le_rfl ?_)
      exact mul_le_mul_of_nonneg_right (eOf_few hA (by omega)) hT
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_siteSing_secPart A s hs, ← Finset.sum_filter]
  rfl

end SquareTJ.Crude55
