-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradDefs
public import WeakExchange.NearSurfaceFields
public import WeakExchange.WhitneyTexture
import Mathlib

/-!
# Differences of the average by differences of the field (`CrudeGradWhitney`)

For two neighbors the difference of `𝒮F` is bounded by the mean of `‖F(z) - F(z')‖² / b²` over the
points `z, z'` in a box whose side is of the order of the local scale `b`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open Filter Topology MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

variable {L : ℕ} [NeZero L]

section Total
variable {ι : Type} [Fintype ι] [DecidableEq ι] (c : Sites .d2 L → ι) (A : Finset ι)
  (Y : Region .d2 L) (g : CrudeApply.Sector .d2 L)

lemma int_field_sq (z : Sites .d2 L) :
    Integrable (fun ω => ‖CrudeApply.field c A Y g ω z‖ ^ 2) (CrudeApply.μ .d2 L A) := by
  by_cases hz : c z ∈ A
  · simp only [CrudeApply.field_sq c A Y g _ z hz]
    exact (Wall.integral_sqn_partAmpl c A (insert z Y) (g z)).1
  · have h0 : (fun ω => ‖CrudeApply.field c A Y g ω z‖ ^ 2) = fun _ => 0 := by
      funext ω
      have : CrudeApply.field c A Y g ω z = 0 := by
        ext j σ
        simp [CrudeApply.field, Wall.extSpinorVec, hz]
      simp [this]
    rw [h0]
    exact integrable_zero _ _ _

lemma int_diff (x y : Sites .d2 L) :
    Integrable (fun ω => ‖CrudeApply.field c A Y g ω x - CrudeApply.field c A Y g ω y‖ ^ 2)
      (CrudeApply.μ .d2 L A) := by
  refine (((int_field_sq c A Y g x).add (int_field_sq c A Y g y)).const_mul 2).mono'
    ((((CrudeApply.meas_field c A Y g x).sub (CrudeApply.meas_field c A Y g y)).norm.pow_const
      2).aestronglyMeasurable) (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change _ ≤ 2 * (‖CrudeApply.field c A Y g ω x‖ ^ 2 + ‖CrudeApply.field c A Y g ω y‖ ^ 2)
  have ht := pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le (CrudeApply.field c A Y g ω x) (CrudeApply.field c A Y g ω y)) 2
  nlinarith only [ht,
    sq_nonneg (‖CrudeApply.field c A Y g ω x‖ - ‖CrudeApply.field c A Y g ω y‖)]

omit [Fintype ι] [DecidableEq ι] in
lemma total_le (ψ : TJConf (Sites .d2 L) → EuclideanSpace ℂ Unit)
    {T T' : Region .d2 L → CrudeApply.Sector .d2 L → CrudeApply.Labels .d2 L A → ℝ}
    (hi : ∀ Y g, Integrable (T Y g) (CrudeApply.μ .d2 L A))
    (hi' : ∀ Y g, Integrable (T' Y g) (CrudeApply.μ .d2 L A))
    (h : ∀ Y g ω, T Y g ω ≤ T' Y g ω) :
    CrudeApply.total A ψ T ≤ CrudeApply.total A ψ T' :=
  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun Y _ =>
    integral_mono (hi Y _) (hi' Y _) (h Y _)

omit [Fintype ι] [DecidableEq ι] in
lemma total_sum (ψ : TJConf (Sites .d2 L) → EuclideanSpace ℂ Unit) {α : Type} (S : Finset α)
    (k : ℝ) (T : α → Region .d2 L → CrudeApply.Sector .d2 L → CrudeApply.Labels .d2 L A → ℝ)
    (hi : ∀ a Y g, Integrable (T a Y g) (CrudeApply.μ .d2 L A)) :
    CrudeApply.total A ψ (fun Y g ω => k * ∑ a ∈ S, T a Y g ω) =
      k * ∑ a ∈ S, CrudeApply.total A ψ (T a) := by
  unfold CrudeApply.total
  have h1 (r : Unit) (Y : Region .d2 L) :
      (∫ ω, k * ∑ a ∈ S, T a Y (CrudeApply.sector (fun η => ψ η r) Y) ω ∂CrudeApply.μ .d2 L A) =
        ∑ a ∈ S, k * ∫ ω, T a Y (CrudeApply.sector (fun η => ψ η r) Y) ω ∂CrudeApply.μ .d2 L A := by
    rw [integral_const_mul, integral_finsetSum _ fun a _ => hi a Y _, Finset.mul_sum]
  simp only [h1]
  simp only [Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_comm

end Total

lemma sum_swap_four {α β γ δ : Type*} (A : Finset α) (B : Finset β) (C : Finset γ) (D : Finset δ)
    (h : α → β → γ → δ → ℝ) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, h a b c d =
      ∑ c ∈ C, ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, h a b c d :=
  calc _ = ∑ a ∈ A, ∑ c ∈ C, ∑ d ∈ D, ∑ b ∈ B, h a b c d := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c ∈ C, ∑ a ∈ A, ∑ d ∈ D, ∑ b ∈ B, h a b c d := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- The bound of `whitneyS_complex_axis_sub_sq_le` for vectors. -/
lemma avg_axis_le {T : Type} [Fintype T] {ς : ℝ} (hς : 0 < ς) (hς4 : ς ≤ 1 / 4) {kc : ℕ}
    (hkc : 2 ^ kc ∣ L) {I : Region .d2 L} (hI : I.Nonempty) {x : Sites .d2 L} (hx : x ∈ Iᶜ)
    (a : Fin Dim.d2.toNat) (hx' : x + axis a 1 ∈ Iᶜ)
    (F : Sites .d2 L → SpinorVec (EuclideanSpace ℂ T)) :
    let b := Whitney.whitneyScale ς kc I x
    let S := Whitney.whitneyKernel .d2 L ς kc Iᶜ
    ‖avgOp Iᶜ S F x - avgOp Iᶜ S F (x + axis a 1)‖ ^ 2 ≤ 16384 / b ^ 6 *
      ∑ z ∈ Finset.univ.filter (fun z : Sites .d2 L => (torusMaxDist x z : ℝ) < b),
        ∑ z' ∈ Finset.univ.filter (fun z' : Sites .d2 L => (torusMaxDist x z' : ℝ) < 4 * b),
          ‖F z - F z'‖ ^ 2 := by
  intro b S
  have hb1 : 1 ≤ b := Whitney.one_le_whitneyScale ς kc I x
  have hcomp (y : Sites .d2 L) (j : Fin 2) (τ : T) :
      ((avgOp Iᶜ S F y).ofLp j).ofLp τ =
        Whitney.whitneyS .d2 L ς kc Iᶜ (fun z => ((F z).ofLp j).ofLp τ) y := by
    rw [← whitney_application]
    simp only [avgOp, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply]
    rfl
  have hnorm (v : SpinorVec (EuclideanSpace ℂ T)) :
      ‖v‖ ^ 2 = ∑ j : Fin 2, ∑ τ : T, ‖(v.ofLp j).ofLp τ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [EuclideanSpace.norm_sq_eq]
  have hone (j : Fin 2) (τ : T) := NearSurface.whitneyS_complex_axis_sub_sq_le (d := .d2) hς hς4 hkc hI hx a
    (s := 1) hx' (by push_cast; linarith) (fun z => ((F z).ofLp j).ofLp τ)
  have hk : (16 * (32 : ℝ) ^ (Dim.d2).toNat * ((1 : ℕ) : ℝ) ^ 2 / b ^ (2 * (Dim.d2).toNat + 2)) =
      16384 / b ^ 6 := by norm_num [Dim.toNat]
  rw [hnorm]
  calc _ = ∑ j : Fin 2, ∑ τ : T, ‖Whitney.whitneyS .d2 L ς kc Iᶜ
        (fun z => ((F z).ofLp j).ofLp τ) x - Whitney.whitneyS .d2 L ς kc Iᶜ
        (fun z => ((F z).ofLp j).ofLp τ) (x + axis a 1)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun τ _ => ?_
        rw [← hcomp, ← hcomp]
        rfl
    _ ≤ ∑ j : Fin 2, ∑ τ : T, 16384 / b ^ 6 *
        ∑ z ∈ Finset.univ.filter (fun z : Sites .d2 L => (torusMaxDist x z : ℝ) < b),
          ∑ z' ∈ Finset.univ.filter (fun z' : Sites .d2 L => (torusMaxDist x z' : ℝ) < 4 * b),
            ‖((F z).ofLp j).ofLp τ - ((F z').ofLp j).ofLp τ‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun τ _ => ?_
        have h := hone j τ
        rw [show Whitney.whitneyScale ς kc I x = b from rfl, hk] at h
        exact h
    _ = _ := by
        simp only [← Finset.mul_sum, hnorm]
        congr 1
        rw [sum_swap_four]
        rfl

variable {p l : ℕ} [NeZero p] (P : PartDraw .d2 L p l) (I : Region .d2 L) (f : Wave .d2 L)

lemma diffAt_nonneg (x y : Sites .d2 L) : 0 ≤ diffAt P I f x y :=
  CrudeApply.total_nn _ _ _ fun _ _ _ => sq_nonneg _

lemma diffAt_symm (x y : Sites .d2 L) : diffAt P I f x y = diffAt P I f y x := by
  unfold diffAt
  simp only [norm_sub_rev]

lemma diffAt_four (z₀ z₁ z₂ z₃ z₄ : Sites .d2 L) :
    diffAt P I f z₀ z₄ ≤ 4 * (diffAt P I f z₀ z₁ + diffAt P I f z₁ z₂ + diffAt P I f z₂ z₃ +
      diffAt P I f z₃ z₄) := by
  let c := partCellOf P
  let A := partExtCells P I
  let u : Fin 4 → Sites .d2 L := ![z₀, z₁, z₂, z₃]
  let w : Fin 4 → Sites .d2 L := ![z₁, z₂, z₃, z₄]
  have h := total_sum A (cplx f) (Finset.univ : Finset (Fin 4)) 4
    (fun i Y g ω => ‖CrudeApply.field c A Y g ω (u i) - CrudeApply.field c A Y g ω (w i)‖ ^ 2)
    (fun i Y g => int_diff c A Y g (u i) (w i))
  have hs : 4 * (diffAt P I f z₀ z₁ + diffAt P I f z₁ z₂ + diffAt P I f z₂ z₃ +
      diffAt P I f z₃ z₄) = 4 * ∑ i : Fin 4, diffAt P I f (u i) (w i) := by
    simp [Fin.sum_univ_four, u, w]
  rw [hs]
  refine le_trans ?_ h.le
  refine total_le A (cplx f) (fun Y g => int_diff c A Y g z₀ z₄)
    (fun Y g => (integrable_finsetSum _ fun i _ => int_diff c A Y g (u i) (w i)).const_mul 4)
    fun Y g ω => ?_
  simp only [Fin.sum_univ_four, u, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set F := CrudeApply.field c A Y g ω
  have ht : ‖F z₀ - F z₄‖ ≤ ‖F z₀ - F z₁‖ + ‖F z₁ - F z₂‖ + ‖F z₂ - F z₃‖ + ‖F z₃ - F z₄‖ := by
    have e : F z₀ - F z₄ = (F z₀ - F z₁) + (F z₁ - F z₂) + (F z₂ - F z₃) + (F z₃ - F z₄) := by abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
  nlinarith [sq_nonneg (‖F z₀ - F z₁‖ - ‖F z₁ - F z₂‖), sq_nonneg (‖F z₀ - F z₁‖ - ‖F z₂ - F z₃‖),
    sq_nonneg (‖F z₀ - F z₁‖ - ‖F z₃ - F z₄‖), sq_nonneg (‖F z₁ - F z₂‖ - ‖F z₂ - F z₃‖),
    sq_nonneg (‖F z₁ - F z₂‖ - ‖F z₃ - F z₄‖), sq_nonneg (‖F z₂ - F z₃‖ - ‖F z₃ - F z₄‖)]

/-- The difference of `𝒮F` over one bond by the differences of `F` in a box. -/
theorem gradAt_le_box (hE : ∀ x, x ∈ Iᶜ ↔ partCellOf P x ∈ partExtCells P I) {ς : ℝ}
    (hς : 0 < ς) (hς4 : ς ≤ 1 / 4) {kc : ℕ} (hkc : 2 ^ kc ∣ L) (hI : I.Nonempty)
    {x : Sites .d2 L} (hx : x ∈ Iᶜ) (a : Fin Dim.d2.toNat) (hx' : x + axis a 1 ∈ Iᶜ) :
    let b := Whitney.whitneyScale ς kc I x
    gradAt P I ς kc f x (x + axis a 1) ≤ 16384 / b ^ 6 *
      ∑ z ∈ Finset.univ.filter (fun z : Sites .d2 L => (torusMaxDist x z : ℝ) < b),
        ∑ z' ∈ Finset.univ.filter (fun z' : Sites .d2 L => (torusMaxDist x z' : ℝ) < 4 * b),
          diffAt P I f z z' := by
  intro b
  let c := partCellOf P
  let A := partExtCells P I
  let S := (Finset.univ.filter (fun z : Sites .d2 L => (torusMaxDist x z : ℝ) < b)) ×ˢ
    (Finset.univ.filter (fun z' : Sites .d2 L => (torusMaxDist x z' : ℝ) < 4 * b))
  have h := total_sum A (cplx f) S (16384 / b ^ 6)
    (fun e Y g ω => ‖CrudeApply.field c A Y g ω e.1 - CrudeApply.field c A Y g ω e.2‖ ^ 2)
    (fun e Y g => int_diff c A Y g e.1 e.2)
  have hs : ∑ z ∈ Finset.univ.filter (fun z : Sites .d2 L => (torusMaxDist x z : ℝ) < b),
        ∑ z' ∈ Finset.univ.filter (fun z' : Sites .d2 L => (torusMaxDist x z' : ℝ) < 4 * b),
          diffAt P I f z z' = ∑ e ∈ S, diffAt P I f e.1 e.2 :=
    (Finset.sum_product _ _ fun e => diffAt P I f e.1 e.2).symm
  rw [hs]
  refine le_trans ?_ h.le
  refine total_le A (cplx f) (fun Y g => CrudeApply.int_whit c A Y g hE hkc ς x _)
    (fun Y g => (integrable_finsetSum _ fun e _ => int_diff c A Y g e.1 e.2).const_mul _)
    fun Y g ω => ?_
  refine (avg_axis_le hς hς4 hkc hI hx a hx' (CrudeApply.field c A Y g ω)).trans (le_of_eq ?_)
  rw [Finset.sum_product]

end SquareTJ.CrudeGrad
