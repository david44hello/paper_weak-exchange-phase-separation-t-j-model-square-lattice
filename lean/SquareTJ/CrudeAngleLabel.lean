-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeAngleWindow
public import SquareTJ.Crude55TermI
import Mathlib

/-!
# The integral over the labels in Lemma 5.1 (`SquareTJ.CrudeAngleLabel`)

For one draw of the surface and the partition, `angleSum` is at most the sum of the two-cell
prices over the window of every bond, with the weights of the Whitney kernel.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeAngle

open MeasureTheory
open WeakExchange CellSurface AngleMean
open SquareTJ SquareTJ.Statements2D SquareTJ.SurfaceTexture SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (holeVec)
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators

variable {L : ℕ} [NeZero L]

/-! ## Real states as complex states -/

/-- The real numbers as a real subspace of a one-dimensional complex space. -/
def realEmb : ℝ →ₗᵢ[ℝ] EuclideanSpace ℂ Unit where
  toFun t := WithLp.toLp 2 fun _ => (t : ℂ)
  map_add' s t := by ext; simp
  map_smul' s t := by ext; simp
  norm_map' t := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

omit [NeZero L] in
lemma component_realEmb (f : Wave .d2 L) :
    Wall.component realEmb f () = waveToComplex f := rfl

/-- The two-cell prices of a real state, summed over the other holes. -/
lemma sum_anglePrice_le {ι : Type} [Fintype ι] [DecidableEq ι] {l : ℕ} (hl : 2 ≤ l)
    {cell : Sites .d2 L → ι} {A : Finset ι} (hp : Wall.IsCellPartition .d2 l cell A)
    {z z' : Sites .d2 L} (hz : cell z ∈ A) (hz' : cell z' ∈ A) (x : Sites .d2 L)
    (f : Wave .d2 L) :
    ∑ Y : Region .d2 L, anglePrice ((l ^ 2 + 1) / 2) cell (insert x Y)
      (amp (stdSign _).sgn (holeVec (waveToComplex f)) Y x) z z' ≤
      cellPairPrice .d2 l cell f x z z' := by
  have h := sum_ensemble_anglePrice_le_cellPairPrice realEmb hl hp hz hz' x f
  dsimp only at h
  rw [Finset.univ_unique, Finset.sum_singleton] at h
  exact h

/-! ## Phases do not change the prices -/

lemma sqn_unit {c : ℂ} (hc : ‖c‖ = 1) (Ψ : Cfg (Sites .d2 L) → ℂ) : sqn (c • Ψ) = sqn Ψ := by
  simp [sqn, hc]

lemma pairSum_unit {c : ℂ} (hc : ‖c‖ = 1) (T : Region .d2 L) (Ψ : Cfg (Sites .d2 L) → ℂ) :
    pairSum T (c • Ψ) = pairSum T Ψ := by
  unfold pairSum pairE
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun τ _ => ?_
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, hc, one_mul]

lemma anglePrice_unit {ι : Type} [DecidableEq ι] {c : ℂ} (hc : ‖c‖ = 1) (m : ℕ)
    (cell : Sites .d2 L → ι) (X : Region .d2 L) (Ψ : Cfg (Sites .d2 L) → ℂ)
    (z w : Sites .d2 L) :
    anglePrice m cell X (c • Ψ) z w = anglePrice m cell X Ψ z w := by
  unfold anglePrice
  simp only [sqn_unit hc, pairSum_unit hc]

lemma anglePrice_zero {ι : Type} [DecidableEq ι] (m : ℕ)
    (cell : Sites .d2 L → ι) (X : Region .d2 L) (z w : Sites .d2 L) :
    anglePrice m cell X (0 : Cfg (Sites .d2 L) → ℂ) z w = 0 := by
  simp [anglePrice, sqn, pairSum, pairE]

/-! ## The integral for one pair of sites -/

section Draw

variable {p l : ℕ} [NeZero p] (P : PartDraw .d2 L p l) (I : Region .d2 L) (f : Wave .d2 L)

/-- The measure on the labels of the exterior cells. -/
abbrev labels : Measure (Wall.ExtLabel (Sites .d2 L) (partExtCells P I)) :=
  Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I)

/-- The weight of the hole at `x` for one label and given other holes. -/
def ampSq (Y : Region .d2 L) (x : Sites .d2 L)
    (ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I)) : ℝ :=
  ∑ τ : Cfg (Sites .d2 L), ‖partExtHoleAmp P I f ω Y x τ‖ ^ 2

/-- The direction of the cell of `z`. -/
def dirAt (z : Sites .d2 L) (ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I)) : BlochDir :=
  blochDir (extCellSpinor P I ω z)

theorem pair_integral {m : ℕ} (hm : 1 ≤ m) {z z' : Sites .d2 L}
    (hz : partCellOf P z ∈ partExtCells P I) (hz' : partCellOf P z' ∈ partExtCells P I)
    (Y : Region .d2 L) (x : Sites .d2 L) :
    Integrable (fun ω => ‖dirAt P I z ω - dirAt P I z' ω‖ ^ 2 * ampSq P I f Y x ω) (labels P I) ∧
    ∫ ω, ‖dirAt P I z ω - dirAt P I z' ω‖ ^ 2 * ampSq P I f Y x ω ∂(labels P I) ≤
      anglePrice m (partCellOf P) (insert x Y)
        (amp (stdSign _).sgn (holeVec (waveToComplex f)) Y x) z z' := by
  by_cases hx : x ∈ Y
  · have h0 : ∀ ω, ampSq P I f Y x ω = 0 := fun ω => by simp [ampSq, partExtHoleAmp, hx]
    have h1 : amp (stdSign (Sites .d2 L)).sgn (holeVec (waveToComplex f)) Y x = 0 := by
      simp [amp, hx]
    simp only [h0, mul_zero, h1, anglePrice_zero, integral_zero, le_rfl, and_true]
    exact integrable_zero _ _ _
  · have hc := sgn_prod_norm Y x
    have h0 : ∀ ω, ampSq P I f Y x ω =
        sqn (Wall.partAmpl (partCellOf P) (partExtCells P I) (insert x Y) ω
          (holeVec (waveToComplex f) (insert x Y))) := by
      intro ω
      unfold ampSq sqn
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [partExtHoleAmp, ite_eq_right hx, Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]
      rfl
    have h1 : amp (stdSign (Sites .d2 L)).sgn (holeVec (waveToComplex f)) Y x =
        ((∏ w ∈ Y, (stdSign (Sites .d2 L)).sgn w x : ℝ) : ℂ) •
          holeVec (waveToComplex f) (insert x Y) := by
      simp [amp, hx]
    have hd : ∀ (w : Sites .d2 L) (hw : partCellOf P w ∈ partExtCells P I) ω,
        dirAt P I w ω = blochDir (dirVec (ω ⟨partCellOf P w, hw⟩).1) := by
      intro w hw ω
      simp only [dirAt, extCellSpinor, dite_eq_left hw]
    have h := partAmpl_blochDir_sub_sq_integral_le (partCellOf P) (partExtCells P I) (insert x Y)
      (holeVec (waveToComplex f) (insert x Y)) ⟨partCellOf P z, hz⟩ ⟨partCellOf P z', hz'⟩ hm
    simp only [h0, h1, anglePrice_unit hc, hd z hz, hd z' hz']
    exact h

/-! ## All bonds of one draw -/

/-- An integrable function with a bound for its integral. -/
def Bd (g : Wall.ExtLabel (Sites .d2 L) (partExtCells P I) → ℝ) (c : ℝ) : Prop :=
  Integrable g (labels P I) ∧ ∫ ω, g ω ∂(labels P I) ≤ c

variable {P I} in
omit [NeZero p] in
lemma Bd.sum {α : Type*} {s : Finset α}
    {g : α → Wall.ExtLabel (Sites .d2 L) (partExtCells P I) → ℝ} {c : α → ℝ}
    (h : ∀ a ∈ s, Bd P I (g a) (c a)) : Bd P I (fun ω => ∑ a ∈ s, g a ω) (∑ a ∈ s, c a) := by
  refine ⟨integrable_finsetSum _ fun a ha => (h a ha).1, ?_⟩
  rw [integral_finsetSum _ fun a ha => (h a ha).1]
  exact Finset.sum_le_sum fun a ha => (h a ha).2

variable {P I} in
omit [NeZero p] in
lemma Bd.mul {g : Wall.ExtLabel (Sites .d2 L) (partExtCells P I) → ℝ} {c k : ℝ} (hk : 0 ≤ k)
    (h : Bd P I g c) : Bd P I (fun ω => k * g ω) (k * c) := by
  refine ⟨h.1.const_mul k, ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.2 hk

/-- The window of a site. -/
def win (E : Region .d2 L) (b' : Sites .d2 L → ℝ) (x : Sites .d2 L) : Region .d2 L :=
  E.filter fun z => (torusMaxDist z x : ℝ) ≤ 2 * b' x

/-- The gradient bound of `wideWeight_properties`. -/
def WinGrad (C : ℝ) (E : Region .d2 L) (b' : Sites .d2 L → ℝ) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, torusMaxDist x y ≤ 1 → ∀ n : Sites .d2 L → Fin 3 → ℝ,
    ∑ a : Fin 3, (wideBloch E b' n x a - wideBloch E b' n y a) ^ 2 ≤
      (C / (b' x) ^ 2) * ((1 / (((win E b' x).card : ℝ) ^ 2)) *
        ∑ z ∈ win E b' x, ∑ z' ∈ win E b' x, ∑ a : Fin 3, (n z a - n z' a) ^ 2)

/-- The mean price of a hole at `x'` for the bonds at `x`. -/
def winPrice (l : ℕ) (P : PartDraw .d2 L p l) (E : Region .d2 L) (b' : Sites .d2 L → ℝ)
    (f : Wave .d2 L) (x x' : Sites .d2 L) : ℝ :=
  1 / (((win E b' x).card : ℝ) ^ 2) *
    ∑ z ∈ win E b' x, ∑ z' ∈ win E b' x, cellPairPrice .d2 l (partCellOf P) f x' z z'

theorem angleSum_le_prices {C ς ζ R : ℝ} {kc : ℕ} (hC : 0 ≤ C) (hkc : 2 ^ kc ∣ L) (hl : 2 ≤ l)
    (hE : ∀ x ∈ Iᶜ, partCellOf P x ∈ partExtCells P I)
    (hp : Wall.IsCellPartition .d2 l (partCellOf P) (partExtCells P I))
    (hwin : WinGrad C Iᶜ (wideRadius2D ς ζ R I)) (Y : Region .d2 L) :
    angleSum ς ζ R kc P I Y f ≤
      ∑ e ∈ Crude.nearSurfaceBonds .d2 L I Y (4 * ζ * R), ∑ x' ∈ Iᶜ,
        Whitney.whitneyKernel .d2 L ς kc Iᶜ e.1 x' *
          (C / (wideRadius2D ς ζ R I e.1) ^ 2 *
            winPrice l P Iᶜ (wideRadius2D ς ζ R I) f e.1 x') := by
  have hS := (whitney_markov hkc ς Iᶜ).toIsAveragingKernel
  set S := Whitney.whitneyKernel .d2 L ς kc Iᶜ
  set b' := wideRadius2D ς ζ R I
  set B := Crude.nearSurfaceBonds .d2 L I Y (4 * ζ * R)
  let m := (l ^ 2 + 1) / 2
  have hm : 1 ≤ m := by
    have : 2 ^ 2 ≤ l ^ 2 := Nat.pow_le_pow_left hl 2
    dsimp only [m]
    omega
  let K : Sites .d2 L → ℝ := fun x => C / (b' x) ^ 2 * (1 / (((win Iᶜ b' x).card : ℝ) ^ 2))
  have hK : ∀ x, 0 ≤ K x := fun x => by dsimp only [K]; positivity
  let pr : Region .d2 L → Sites .d2 L → Sites .d2 L → Sites .d2 L → ℝ := fun Yhat x' z z' =>
    anglePrice m (partCellOf P) (insert x' Yhat)
      (amp (stdSign _).sgn (holeVec (waveToComplex f)) Yhat x') z z'
  have hwinE : ∀ x, ∀ z ∈ win Iᶜ b' x, partCellOf P z ∈ partExtCells P I :=
    fun x z hz => hE z (Finset.mem_filter.mp hz).1
  -- one set of other holes
  have hone : ∀ Yhat : Region .d2 L,
      ∫ ω, angleTerm P I ς ζ R kc Y f Yhat ω ∂(labels P I) ≤
        ∑ e ∈ B, ∑ x' ∈ Iᶜ, S e.1 x' * (K e.1 *
          ∑ z ∈ win Iᶜ b' e.1, ∑ z' ∈ win Iᶜ b' e.1, pr Yhat x' z z') := by
    intro Yhat
    have hbd : Bd P I (fun ω => ∑ e ∈ B, ∑ x' ∈ Iᶜ, S e.1 x' * (K e.1 *
          ∑ z ∈ win Iᶜ b' e.1, ∑ z' ∈ win Iᶜ b' e.1,
            ‖dirAt P I z ω - dirAt P I z' ω‖ ^ 2 * ampSq P I f Yhat x' ω))
        (∑ e ∈ B, ∑ x' ∈ Iᶜ, S e.1 x' * (K e.1 *
          ∑ z ∈ win Iᶜ b' e.1, ∑ z' ∈ win Iᶜ b' e.1, pr Yhat x' z z')) :=
      Bd.sum fun e _ => Bd.sum fun x' _ => Bd.mul (hS.nonneg _ _) <| Bd.mul (hK _) <|
        Bd.sum fun z hz => Bd.sum fun z' hz' =>
          pair_integral P I f hm (hwinE _ z hz) (hwinE _ z' hz') Yhat x'
    refine le_trans (integral_mono (integrable_angleTerm P I hkc ζ R Y f Yhat) hbd.1
      fun ω => ?_) hbd.2
    dsimp only
    unfold angleTerm
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun e he => ?_
    have heB := (Finset.mem_filter.mp he).1
    have he1 := (Finset.mem_filter.mp heB).1
    have hadj := (Finset.mem_filter.mp heB).2
    have h1 := (Finset.mem_product.mp he1).1
    have h2 := (Finset.mem_product.mp he1).2
    have hgrad : ‖wideBlochDir Iᶜ b' (extCellSpinor P I ω) e.1 -
        wideBlochDir Iᶜ b' (extCellSpinor P I ω) e.2‖ ^ 2 ≤
        K e.1 * ∑ z ∈ win Iᶜ b' e.1, ∑ z' ∈ win Iᶜ b' e.1,
          ‖dirAt P I z ω - dirAt P I z' ω‖ ^ 2 := by
      have h := hwin e.1 h1 e.2 h2 (GluePrice.torusMaxDist_le_one_of_adj hadj)
        (fun z a => blochDir (extCellSpinor P I ω z) a)
      have hl' : ‖wideBlochDir Iᶜ b' (extCellSpinor P I ω) e.1 -
          wideBlochDir Iᶜ b' (extCellSpinor P I ω) e.2‖ ^ 2 =
          ∑ a : Fin 3, (wideBloch Iᶜ b' (fun z a => blochDir (extCellSpinor P I ω z) a) e.1 a -
            wideBloch Iᶜ b' (fun z a => blochDir (extCellSpinor P I ω z) a) e.2 a) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        rfl
      have hr : ∀ z z', ‖dirAt P I z ω - dirAt P I z' ω‖ ^ 2 =
          ∑ a : Fin 3, (blochDir (extCellSpinor P I ω z) a -
            blochDir (extCellSpinor P I ω z') a) ^ 2 := by
        intro z z'
        rw [EuclideanSpace.real_norm_sq_eq]
        rfl
      rw [hl']
      simp only [hr]
      refine h.trans (le_of_eq ?_)
      dsimp only [K]
      ring
    set A := ‖wideBlochDir Iᶜ b' (extCellSpinor P I ω) e.1 -
        wideBlochDir Iᶜ b' (extCellSpinor P I ω) e.2‖ ^ 2
    set Gr := ∑ z ∈ win Iᶜ b' e.1, ∑ z' ∈ win Iᶜ b' e.1, ‖dirAt P I z ω - dirAt P I z' ω‖ ^ 2
    simp_rw [norm_sq_embed]
    simp only [avgOp, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun x' _ => ?_
    have hnn : 0 ≤ ampSq P I f Yhat x' ω := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum : ∑ z ∈ win Iᶜ b' e.1, ∑ z' ∈ win Iᶜ b' e.1,
        ‖dirAt P I z ω - dirAt P I z' ω‖ ^ 2 * ampSq P I f Yhat x' ω =
        Gr * ampSq P I f Yhat x' ω := by
      simp only [Gr, Finset.sum_mul]
    rw [← Finset.mul_sum, hsum]
    calc A * (S e.1 x' * ampSq P I f Yhat x' ω)
        = S e.1 x' * (A * ampSq P I f Yhat x' ω) := by ring
      _ ≤ S e.1 x' * (K e.1 * Gr * ampSq P I f Yhat x' ω) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgrad hnn) (hS.nonneg _ _)
      _ = _ := by ring
  have hstart : angleSum ς ζ R kc P I Y f =
      ∑ Yhat : Region .d2 L, ∫ ω, angleTerm P I ς ζ R kc Y f Yhat ω ∂(labels P I) := rfl
  rw [hstart]
  refine (Finset.sum_le_sum fun Yhat _ => hone Yhat).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x' _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hS.nonneg _ _)
  rw [← Finset.mul_sum]
  have hsw : ∑ Yhat : Region .d2 L, ∑ z ∈ win Iᶜ b' e.1, ∑ z' ∈ win Iᶜ b' e.1, pr Yhat x' z z' ≤
      ∑ z ∈ win Iᶜ b' e.1, ∑ z' ∈ win Iᶜ b' e.1, cellPairPrice .d2 l (partCellOf P) f x' z z' := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun z hz => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun z' hz' =>
      sum_anglePrice_le hl hp (hwinE _ z hz) (hwinE _ z' hz') x' f
  refine (mul_le_mul_of_nonneg_left hsw (hK _)).trans (le_of_eq ?_)
  dsimp only [K, winPrice]
  ring

end Draw

end SquareTJ.CrudeAngle
