-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradLaw
public import SquareTJ.Crude55TermI
public import WeakExchange.CrudeApplyCosts
public import WeakExchange.WallEnsemble
import Mathlib

/-!
# Paths that stop, for the concrete state (`CrudeGradPaths`)

`gradSum` of Lemma 5.3 is a sum over bonds of `gradAt`. For a set of sites next to the surface the
path estimate of the three-dimensional paper (Lemma 9.2 of [J]) and the prices of Lemmas 8.3 and
8.4 hold in two dimensions, one draw at a time.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open Filter Topology MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (holeVec)
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators ComplexConjugate

variable {L : ℕ} [NeZero L] {p l : ℕ} [NeZero p]

/-- The state with one auxiliary coordinate. -/
def cplx (f : Wave .d2 L) : TJConf (Sites .d2 L) → EuclideanSpace ℂ Unit :=
  fun η => WithLp.toLp 2 fun _ => waveToComplex f η

/-- The real numbers in the space of the auxiliary coordinate. -/
def toCplx : ℝ →ₗᵢ[ℝ] EuclideanSpace ℂ Unit where
  toFun r := WithLp.toLp 2 fun _ => (r : ℂ)
  map_add' a b := by ext; simp
  map_smul' a b := by ext; simp
  norm_map' r := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

omit [NeZero L] in
lemma component_eq (f : Wave .d2 L) (r : Unit) :
    Wall.component toCplx f r = fun η => cplx f η r := rfl

/-- The amplitude `F_ω` of the background `Yhat` as a function of the hole. -/
def fieldAt (P : PartDraw .d2 L p l) (I : Region .d2 L) (f : Wave .d2 L)
    (Yhat : Region .d2 L) (ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I))
    (x : Sites .d2 L) : SpinorVec (EuclideanSpace ℂ (Cfg (Sites .d2 L))) :=
  CrudeApply.field (partCellOf P) (partExtCells P I) Yhat
    (CrudeApply.sector (waveToComplex f) Yhat) ω x

/-- The sum over the background and the labels of `‖𝒮F(x) - 𝒮F(y)‖²`. -/
def gradAt (P : PartDraw .d2 L p l) (I : Region .d2 L) (ς : ℝ) (kc : ℕ) (f : Wave .d2 L)
    (x y : Sites .d2 L) : ℝ :=
  CrudeApply.total (partExtCells P I) (cplx f)
    (fun Y g ω => CrudeApply.whit (partCellOf P) (partExtCells P I) I ς kc Y g ω x y)

lemma partAmpl_smul' {ι : Type} [DecidableEq ι] (c : Sites .d2 L → ι) (A : Finset ι)
    (X : Region .d2 L) (ω : Wall.ExtLabel (Sites .d2 L) A) (a : ℂ)
    (v : Cfg (Sites .d2 L) → ℂ) (τ : Cfg (Sites .d2 L)) :
    Wall.partAmpl c A X ω (a • v) τ = a * Wall.partAmpl c A X ω v τ := by
  simp only [Wall.partAmpl, Wall.partialInner, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    split_ifs
    · ring
    · simp
  · simp

lemma field_apply (P : PartDraw .d2 L p l) (I : Region .d2 L) (f : Wave .d2 L)
    (Yhat : Region .d2 L) (ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I))
    {x : Sites .d2 L} (hx : partCellOf P x ∈ partExtCells P I) (j : Fin 2)
    (τ : Cfg (Sites .d2 L)) :
    ((fieldAt P I f Yhat ω x).ofLp j).ofLp τ =
      (embedConjSpinor (extCellSpinor P I ω) (fun z => partExtHoleAmp P I f ω Yhat z τ) x).ofLp j := by
  simp only [fieldAt, CrudeApply.field, Wall.extSpinorVec, dite_eq_left hx, embedConjSpinor,
    embedSpinor, Pi.star_apply, smul_eq_mul, extCellSpinor, CrudeApply.sector, amp, partExtHoleAmp]
  by_cases hY : x ∈ Yhat
  · simp [hY, Wall.partAmpl_zero]
  · simp only [ite_eq_right hY, Pi.smul_apply, smul_eq_mul]
    rw [partAmpl_smul']
    rfl

omit [NeZero L] in
/-- The norm of a sum in the big space is the sum of the norms over the other spins. -/
lemma norm_sq_split {T : Type} [Fintype T] {E : Region .d2 L} (a : Sites .d2 L → ℝ)
    (F : Sites .d2 L → SpinorVec (EuclideanSpace ℂ T)) (G : T → Sites .d2 L → SpinorVec ℂ)
    (h : ∀ z ∈ E, ∀ j τ, ((F z).ofLp j).ofLp τ = (G τ z).ofLp j) :
    ‖∑ z ∈ E, a z • F z‖ ^ 2 = ∑ τ, ‖∑ z ∈ E, a z • G τ z‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [EuclideanSpace.norm_sq_eq, PiLp.norm_sq_eq_of_L2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun j _ => ?_
  congr 2
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl fun z hz => by rw [h z hz j τ]

omit [NeZero L] in
lemma avg_sub {H : Type*} [AddCommGroup H] [Module ℝ H] (E : Region .d2 L)
    (S : Sites .d2 L → Sites .d2 L → ℝ) (F : Sites .d2 L → H) (x y : Sites .d2 L) :
    avgOp E S F x - avgOp E S F y = ∑ z ∈ E, (S x z - S y z) • F z := by
  simp only [avgOp, ← Finset.sum_sub_distrib, sub_smul]

variable (P : PartDraw .d2 L p l) (I : Region .d2 L)

lemma whit_eq (hE : ∀ x, x ∈ Iᶜ ↔ partCellOf P x ∈ partExtCells P I) (ς : ℝ) (kc : ℕ)
    (f : Wave .d2 L) (Yhat : Region .d2 L)
    (ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I)) (x y : Sites .d2 L) :
    CrudeApply.whit (partCellOf P) (partExtCells P I) I ς kc Yhat
        (CrudeApply.sector (waveToComplex f) Yhat) ω x y =
      ∑ τ : Cfg (Sites .d2 L),
        ‖avgOp Iᶜ (Whitney.whitneyKernel .d2 L ς kc Iᶜ) (embedConjSpinor (extCellSpinor P I ω)
            (fun z => partExtHoleAmp P I f ω Yhat z τ)) x -
          avgOp Iᶜ (Whitney.whitneyKernel .d2 L ς kc Iᶜ) (embedConjSpinor (extCellSpinor P I ω)
            (fun z => partExtHoleAmp P I f ω Yhat z τ)) y‖ ^ 2 := by
  simp only [CrudeApply.whit, avg_sub]
  exact norm_sq_split _ _ _ fun z hz j τ => field_apply P I f Yhat ω ((hE z).mp hz) j τ

/-- `gradSum` is a sum over bonds. -/
theorem gradSum_eq (hE : ∀ x, x ∈ Iᶜ ↔ partCellOf P x ∈ partExtCells P I) {ς : ℝ} {kc : ℕ}
    (hkc : 2 ^ kc ∣ L) (ζ R : ℝ) (Y : Region .d2 L) (f : Wave .d2 L) :
    gradSum ς ζ R kc P I Y f =
      ∑ e ∈ Crude.nearSurfaceBonds .d2 L I Y (4 * ζ * R), gradAt P I ς kc f e.1 e.2 := by
  simp only [gradAt, CrudeApply.total, Finset.univ_unique, Finset.sum_singleton]
  rw [Finset.sum_comm]
  unfold gradSum
  refine Finset.sum_congr rfl fun Yhat _ => ?_
  rw [← integral_finsetSum _ fun e _ => CrudeApply.int_whit (partCellOf P) (partExtCells P I) Yhat
    _ hE hkc ς e.1 e.2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => (whit_eq P I hE ς kc f Yhat ω e.1 e.2).symm

lemma gradAt_nonneg (ς : ℝ) (kc : ℕ) (f : Wave .d2 L) (x y : Sites .d2 L) :
    0 ≤ gradAt P I ς kc f x y :=
  CrudeApply.total_nn _ _ _ fun _ _ _ => sq_nonneg _

/-- The price of a wall bond (Lemma 8.4 of [J] in two dimensions). -/
def wallPrice (l : ℕ) (x y : Sites .d2 L) (f : Wave .d2 L) : ℝ :=
  ordCost (stdSign _) x y f + ordCost (stdSign _) y x f +
    Exclusion.siteWt f x / (l : ℝ) ^ 2 + Crude.sigmaAt .d2 l x f + Crude.sigmaAt .d2 l y f

/-- **Paths that stop**, for one draw and a set `U` of sites outside of `I`. -/
theorem paths_le : ∃ K : ℝ, 1 ≤ K ∧ ∀ {L : ℕ} [NeZero L] {p l : ℕ} [NeZero p]
    (P : PartDraw .d2 L p l) (I : Region .d2 L) {ς : ℝ} {kc : ℕ},
    CellParams L p l → 5 ≤ l → 2 * l < L → CellAdapted P I → I.Nonempty → 2 ^ kc ∣ L →
    0 < ς → ς ≤ 1 / 6 → ∀ {U : Region .d2 L}, U ⊆ Iᶜ → ∀ f : Wave .d2 L,
    let near := Crude.withinWhitney .d2 ς kc I (CrudeApply.pathConst .d2) U
    ∑ e ∈ bonds .d2 L U, gradAt P I ς kc f e.1 e.2 ≤
      K * ((∑ e ∈ (bonds .d2 L Iᶜ).filter (fun e => near e.1 ∧ near e.2),
            (ordCost (stdSign _) e.1 e.2 f + ordCost (stdSign _) e.2 e.1 f)) +
          (∑ x ∈ Iᶜ.filter near, 1 / Whitney.whitneyScale ς kc I x * Crude.sigmaAt .d2 l x f) +
          ∑ e ∈ (bonds .d2 L Iᶜ).filter
            (fun e => CrudeApply.cross (partCellOf P) e.1 e.2 ∧ near e.1),
            (1 / Whitney.whitneyScale ς kc I e.1 + 1 / (l : ℝ)) * wallPrice l e.1 e.2 f) := by
  obtain ⟨Cm, Cw, Ce, hCm, hCw, -, hprices⟩ := Wall.ensemble_prices .d2
  have hCp : (3 : ℝ) ≤ CrudeApply.pathConst .d2 := CrudeApply.three_le_pathConst _
  set Cp := CrudeApply.pathConst .d2
  refine ⟨Cp * (1 + Cm + Cw), by nlinarith, ?_⟩
  intro L _ p l _ P I ς kc hp hl h2l hI hIne hkc hς hς6 U hU f near
  have hE := mem_ext_iff hp h2l.le hI
  have hpart := partition hp h2l.le P (partExtCells P I)
  obtain ⟨hmark, hfree, hwall, -⟩ := hprices toCplx f (partCellOf P) (partExtCells P I) hl hpart
  have hL2 : 2 ≤ L := by omega
  have h := CrudeApply.integrated_paths (partCellOf P) (partExtCells P I) (cplx f) hE hl hpart
    (spacing hp h2l P) hkc hL2 hς hς6 hIne hU
  refine h.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have hb (x : Sites .d2 L) : 0 ≤ 1 / Whitney.whitneyScale ς kc I x :=
    div_nonneg zero_le_one (Whitney.whitneyScale_pos ς kc I x).le
  have hl0 : (0 : ℝ) ≤ 1 / (l : ℝ) := by positivity
  have mem {e : Sites .d2 L × Sites .d2 L} (he : e ∈ bonds .d2 L Iᶜ) :
      partCellOf P e.1 ∈ partExtCells P I ∧ partCellOf P e.2 ∈ partExtCells P I ∧
        (torusGraph 2 L).Adj e.1 e.2 := by
    obtain ⟨hxy, hadj⟩ := Finset.mem_filter.mp he
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    exact ⟨(hE _).mp hx, (hE _).mp hy, hadj⟩
  have hordc (x y : Sites .d2 L) :
      0 ≤ ordCost (stdSign _) x y f + ordCost (stdSign _) y x f :=
    add_nonneg (Plaquette.ordCost_nonneg ..) (Plaquette.ordCost_nonneg ..)
  have hsig (x : Sites .d2 L) : 0 ≤ Crude.sigmaAt .d2 l x f := Crude.sigmaAt_nonneg ..
  have hsw (x : Sites .d2 L) : 0 ≤ Exclusion.siteWt f x := Crude.siteWt_nonneg f x
  have hwp (x y : Sites .d2 L) : 0 ≤ wallPrice l x y f := by
    have := hordc x y; have := hsig x; have := hsig y; have := hsw x
    unfold wallPrice; positivity
  have h1 : ∑ e ∈ (bonds .d2 L Iᶜ).filter (fun e => near e.1 ∧ near e.2),
      CrudeApply.total (partExtCells P I) (cplx f)
        (fun Y g ω => CrudeApply.free (partCellOf P) (partExtCells P I) Y g ω e.1 e.2) ≤
      ∑ e ∈ (bonds .d2 L Iᶜ).filter (fun e => near e.1 ∧ near e.2),
        (ordCost (stdSign _) e.1 e.2 f + ordCost (stdSign _) e.2 e.1 f) := by
    refine Finset.sum_le_sum fun e he => ?_
    obtain ⟨hx, hy, hadj⟩ := mem (Finset.mem_filter.mp he).1
    rw [CrudeApply.total_free _ _ _ _ _ hx hy]
    split
    · rename_i hc
      exact hfree _ _ hx hy hc hadj.1
    · exact hordc _ _
  have h2 : ∑ x ∈ Iᶜ.filter near, 1 / Whitney.whitneyScale ς kc I x *
      CrudeApply.total (partExtCells P I) (cplx f)
        (fun Y g ω => CrudeApply.marked (partCellOf P) (partExtCells P I) Y g ω x) ≤
      Cm * ∑ x ∈ Iᶜ.filter near, 1 / Whitney.whitneyScale ς kc I x * Crude.sigmaAt .d2 l x f := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hmark x) (hb x)
  have h3 : ∑ e ∈ (bonds .d2 L Iᶜ).filter
        (fun e => CrudeApply.cross (partCellOf P) e.1 e.2 ∧ near e.1),
      (1 / Whitney.whitneyScale ς kc I e.1 + 1 / (l : ℝ)) *
        CrudeApply.total (partExtCells P I) (cplx f)
          (fun Y g ω => CrudeApply.allowed (partCellOf P) (partExtCells P I) Y g ω e.1 e.2) ≤
      Cw * ∑ e ∈ (bonds .d2 L Iᶜ).filter
        (fun e => CrudeApply.cross (partCellOf P) e.1 e.2 ∧ near e.1),
        (1 / Whitney.whitneyScale ς kc I e.1 + 1 / (l : ℝ)) * wallPrice l e.1 e.2 f := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    obtain ⟨he1, hw, -⟩ := Finset.mem_filter.mp he
    obtain ⟨hx, hy, hadj⟩ := mem he1
    rw [CrudeApply.total_allowed _ _ _ _ _ hx hy, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hwall _ _ hx hy hw hadj) (add_nonneg (hb _) hl0)
  have s1 : 0 ≤ ∑ e ∈ (bonds .d2 L Iᶜ).filter (fun e => near e.1 ∧ near e.2),
      (ordCost (stdSign _) e.1 e.2 f + ordCost (stdSign _) e.2 e.1 f) :=
    Finset.sum_nonneg fun e _ => hordc _ _
  have s2 : 0 ≤ ∑ x ∈ Iᶜ.filter near,
      1 / Whitney.whitneyScale ς kc I x * Crude.sigmaAt .d2 l x f :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hb x) (hsig x)
  have s3 : 0 ≤ ∑ e ∈ (bonds .d2 L Iᶜ).filter
        (fun e => CrudeApply.cross (partCellOf P) e.1 e.2 ∧ near e.1),
      (1 / Whitney.whitneyScale ς kc I e.1 + 1 / (l : ℝ)) * wallPrice l e.1 e.2 f :=
    Finset.sum_nonneg fun e _ => mul_nonneg (add_nonneg (hb _) hl0) (hwp _ _)
  refine (add_le_add (add_le_add h1 h2) h3).trans ?_
  nlinarith [mul_nonneg hCm.le s1, mul_nonneg hCm.le s3, mul_nonneg hCw.le s1,
    mul_nonneg hCw.le s2]

end SquareTJ.CrudeGrad
