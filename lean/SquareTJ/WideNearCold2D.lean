-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideFull2D
public import SquareTJ.WideNearBond2D
public import WeakExchange.JointHotCutNear
public import WeakExchange.HotCubesPrice
import Mathlib

/-!
# Near bonds and surface bonds of the modified side, paid by cold cubes
(`SquareTJ.WideNearCold2D`)

At a fixed reading, the gradient of the retained exterior amplitude in the strip next to the
surface and the crossing energy, both with the hot cutoff, are at most a constant times the local
price `wideLocal` of the cold cubes. The direction of the wide window enters only through the
matrix field of the smoothed amplitude, which is a contraction at every site.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Wide.Near

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.HotCubes WeakExchange.Crude
open WeakExchange.CrudeApply.Strip
open SquareTJ SquareTJ.Statements2D SquareTJ.SurfaceTexture SquareTJ.WideJoin2D SquareTJ.WideCells2D
open SquareTJ.WideFull2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesWideNearCold2D {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L] {I : Region .d2 L} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {τ : ℝ} {P : Finset (Region .d2 L)} (s : Side I τ P ι κ) (ω : ReadSpace I τ P ι)
    {q kc : ℕ} {R w ζ ς : ℝ} {O : Region .d2 L}

/-- One exterior bond of the smoothed amplitude with the weight `φ`. -/
def nearPair (ς ζ R : ℝ) (kc : ℕ) (φ : Sites .d2 L → ℝ) (x y : Sites .d2 L) : ℝ :=
  wideExteriorPair I ς kc (wideRadius2D ς ζ R I) (labelSpinor Iᶜ s.cell ω.2) φ (s.f ω) x y

/-- One surface bond with the attenuated transfer of the wide window. -/
def crossPair (ς ζ R : ℝ) (e : Sites .d2 L × Sites .d2 L) : ℝ :=
  if h : e.1 ∈ I ∧ e.2 ∈ Iᶜ then
    ∑ i, crossCost (sideWideSpin s ς ζ R ω e.2) (sideWideMult s ς ζ R ω e.2)
      ⟨e.1, h.1⟩ ⟨e.2, h.2⟩ (s.f ω i) else 0

/-- One surface bond with the hot cutoff at both ends. -/
def cutCross (ς ζ R : ℝ) (S : Region .d2 L) (e : Sites .d2 L × Sites .d2 L) : ℝ :=
  if h : e.1 ∈ I ∧ e.2 ∈ Iᶜ then
    ∑ i, cutBond (s.f ω i) (sideWideSpin s ς ζ R ω e.2) (sideWideMult s ς ζ R ω e.2)
      ⟨e.1, h.1⟩ ⟨e.2, h.2⟩ (globalChiS R S e.1) (globalChiS R S e.2) else 0

/-- Local price of a region: near bonds, surface bonds and the occupation of the layer. -/
def wideLocal (ς ζ R : ℝ) (kc : ℕ) (Y : Region .d2 L) : ℝ :=
  (∑ e ∈ nearSurfaceBonds .d2 L I Y (4 * ζ * R), nearPair s ω ς ζ R kc (fun _ => 1) e.1 e.2) +
  (∑ e ∈ boundaryBondsIn .d2 L I Y, crossPair s ω ς ζ R e) +
  (∑ x ∈ crudeLayer .d2 I Y (5 * ζ * R), JointHotCut.density s ω x) / R ^ 2

lemma nearPair_nonneg (φ : Sites .d2 L → ℝ) (x y : Sites .d2 L) :
    0 ≤ nearPair s ω ς ζ R kc φ x y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    HubbardTexture.sq2_nonneg _

lemma crossPair_nonneg (e : Sites .d2 L × Sites .d2 L) : 0 ≤ crossPair s ω ς ζ R e := by
  unfold crossPair
  split
  · exact Finset.sum_nonneg fun i _ =>
      JointHotCut.cross_nonneg _ _ (sideWideSpin_unit s ς ζ R ω e.2) _ _ _
  · exact le_rfl

omit [Fintype ι] [DecidableEq ι] in
lemma mult_le_one (x : Sites .d2 L) : ‖sideWideMult s ς ζ R ω x‖ ≤ 1 :=
  wideBoundaryMult_norm_le_one _ _ (fun z => labelSpinor_unit _ _ _ z) x

/-! ### Near bonds -/

lemma wide_column_mul (φ : Sites .d2 L → ℝ) (x : Sites .d2 L) (j : Fin 2) (t : Side.Column I κ) :
    (φ x : ℂ) * sideWideFiltered s ς ζ R kc ω (x, j) t =
      wideWeightedG Iᶜ ς kc (wideRadius2D ς ζ R I) (labelSpinor Iᶜ s.cell ω.2)
        φ (s.f ω t.2.1 t.1) t.2.2 x j := by
  rw [← sideWideFiltered_column s ς ζ R kc ω φ x j t, scalarSiteDiag, Matrix.diagonal_mul]

lemma wide_bond_columns (φ : Sites .d2 L → ℝ) (x y : Sites .d2 L) :
    (∑ j, ∑ t, ‖(φ y : ℂ) * sideWideFiltered s ς ζ R kc ω (y, j) t -
      (φ x : ℂ) * sideWideFiltered s ς ζ R kc ω (x, j) t‖ ^ 2) = nearPair s ω ς ζ R kc φ x y := by
  simp only [wide_column_mul]
  rw [Finset.sum_comm]
  simp only [Side.Column, Fintype.sum_prod_type, nearPair, wideExteriorPair, sq2, Pi.sub_apply]

lemma wide_bond_columns_one (x y : Sites .d2 L) :
    (∑ j, ∑ t, ‖sideWideFiltered s ς ζ R kc ω (y, j) t -
      sideWideFiltered s ς ζ R kc ω (x, j) t‖ ^ 2) = nearPair s ω ς ζ R kc (fun _ => 1) x y := by
  simpa only [Complex.ofReal_one, one_mul] using
    wide_bond_columns (kc := kc) (ς := ς) (ζ := ζ) (R := R) s ω (fun _ => 1) x y

omit [Fintype ι] [DecidableEq ι] in
/-- Whatever the direction of the window is, its matrix field contracts every spinor. -/
lemma wide_matrix_contracts (x : Sites .d2 L) (v : Spinor) :
    sq2 (sideWideMatrixField s ς ζ R ω x *ᵥ v) ≤ sq2 v :=
  textureMatrix_contracts textureCutoff_mem_Icc (fun _ => textureCutoff_eq_zero) _ _

omit [Fintype ι] [DecidableEq ι] in
/-- On the strip the retention equals one, for the original and for the enlarged region. -/
lemma keep_on_strip (hR : 0 < R) (hw : 1 ≤ w) (hzR : 4 * ζ + 1 / R ≤ 1) (K : Cells .d2 L R w)
    (N H : Region .d2 L) (q : ℕ) {e : Sites .d2 L × Sites .d2 L}
    (he : e ∈ nearSurfaceBonds .d2 L I Finset.univ (4 * ζ * R)) :
    (s.keep R w ω e.1 = 1 ∧ s.keep R w ω e.2 = 1) ∧
    hotKeepWeight K q I N H e.1 = globalChiS R (hotBoundary .d2 R q I H) e.1 ∧
    hotKeepWeight K q I N H e.2 = globalChiS R (hotBoundary .d2 R q I H) e.2 := by
  obtain ⟨hm, ha⟩ := Finset.mem_filter.mp he
  have h1 : 0 < 1 / R := by positivity
  have hx : depth R I e.1 ≤ 4 * ζ := (div_le_iff₀ hR).mpr (mem_crudeLayer_iff.mp ha).2.2
  have hy := depth_step (W := I) hR (Finset.mem_filter.mp hm).2.symm
  have hx' : GluePrice.rescaledDist R I e.1 ≤ 4 * ζ := by rwa [← depth_eq s.nonempty]
  have hy' : GluePrice.rescaledDist R I e.2 ≤ 4 * ζ + 1 / R := by
    rw [← depth_eq s.nonempty]; linarith
  refine ⟨⟨keepWeight_eq_one_of_le_one hw (s.bound ω e.1).1.2 (by linarith),
    keepWeight_eq_one_of_le_one hw (s.bound ω e.2).1.2 (by linarith)⟩, ?_, ?_⟩
  · dsimp only [hotKeepWeight]
    rw [GluePrice.keepWeight_of_le_one hw _ (hx'.trans (by linarith)), one_mul]
  · dsimp only [hotKeepWeight]
    rw [GluePrice.keepWeight_of_le_one hw _ (hy'.trans hzR), one_mul]

variable (hq : 0 < q) (hd : q ∣ L) (hR : 2 ≤ R) (hw : 1 ≤ w)
    (hz : 0 < ζ) (hz' : ζ ≤ 1 / 100) (hzR : 4 * ζ + 1 / R ≤ 1)
    (hς : 0 < ς) (hs : ς ≤ 1) (hL : 2 ^ kc ∣ L) (hac : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hloc : ∀ z ∈ corners .d2 L q,
      ((cube q z) ∩ thicken .d2 (10 * w * R) (rim .d2 I ∪ rim .d2 Iᶜ)).Nonempty →
        z ∈ surfaceCubes .d2 q O)
    (K : Cells .d2 L R w) (Q B : Sites .d2 L → ℝ)

include hq hd hR hw hz hz' hzR hς hs hL hac hloc K in
/-- The near bonds with the hot cutoff are paid by near bonds and layers of cold cubes. -/
theorem near_cold :
    let S := hotBoundary .d2 R q I (hotCubes .d2 q R O Q B)
    (∑ e ∈ nearSurfaceBonds .d2 L I Finset.univ (4 * ζ * R),
        nearPair s ω ς ζ R kc (fun x => s.keep R w ω x * globalChiS R S x) e.1 e.2) ≤
      ∑ z ∈ coldCubes .d2 q R O Q B,
        (2 * (∑ e ∈ nearSurfaceBonds .d2 L I (cube q z) (4 * ζ * R),
          nearPair s ω ς ζ R kc (fun _ => 1) e.1 e.2) +
         (9 * (Dim.d2.toNat : ℝ) * Real.pi ^ 2 / R ^ 2) *
           ∑ x ∈ crudeLayer .d2 I (cube q z) (5 * ζ * R), JointHotCut.density s ω x) := by
  intro S
  let H := hotCubes .d2 q R O Q B
  let φ := hotKeepWeight K q I ∅ H
  have hr : 0 < R := by linarith
  have hb := nearSurface_attenuated_sum_le (𝔑_orig := ∅) hq hd hR hw hz hz' hzR hς hs hL hac
    K s.nonempty hloc Q B (wide_matrix_contracts (ς := ς) (ζ := ζ) (R := R) s ω) (s.raw ω)
  let U := nearSurfaceBonds .d2 L I Finset.univ (4 * ζ * R)
  let B₀ := (surfaceCubes .d2 q O).biUnion fun z => nearSurfaceBonds .d2 L I (cube q z) (4 * ζ * R)
  have he : U = B₀ := by
    ext e
    constructor
    · intro he
      obtain ⟨z, hz, hx, _⟩ := covered_start hq hd hr (by linarith : 4 * ζ ≤ 10 * w)
        hloc e he s.nonempty
      obtain ⟨hm, ha⟩ := Finset.mem_filter.mp he
      exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr
        ⟨hm, mem_crudeLayer_iff.mpr ⟨hx, (mem_crudeLayer_iff.mp ha).2⟩⟩⟩
    · intro he
      obtain ⟨z, _, he⟩ := Finset.mem_biUnion.mp he
      obtain ⟨hm, ha⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨hm, mem_crudeLayer_iff.mpr
        ⟨Finset.mem_univ _, (mem_crudeLayer_iff.mp ha).2⟩⟩
  have hφ : (∑ e ∈ U, nearPair s ω ς ζ R kc (fun x => s.keep R w ω x * globalChiS R S x) e.1 e.2) =
      ∑ e ∈ U, nearPair s ω ς ζ R kc φ e.1 e.2 := by
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := keep_on_strip s ω hr hw hzR K ∅ H q he
    simp only [nearPair, wideExteriorPair, wideWeightedG, h₁, h₂, one_mul, φ, h₃, h₄]
    rfl
  change (∑ e ∈ U, _) ≤ _
  rw [hφ, he, Finset.sum_congr rfl fun e _ => (wide_bond_columns s ω φ e.1 e.2).symm]
  simp only [← JointHotCut.vacancy_eq, ← diagonal_raw, ← wide_bond_columns_one]
  exact hb

/-! ### Surface bonds -/

include hq hd hR hw hloc in
/-- The surface bonds with the hot cutoff are paid by surface bonds and layers of cold cubes. -/
theorem cross_cold (hzL : 1 ≤ 5 * ζ * R) :
    let S := hotBoundary .d2 R q I (hotCubes .d2 q R O Q B)
    (∑ e ∈ boundary .d2 L I, cutCross s ω ς ζ R S e) ≤
      ∑ z ∈ coldCubes .d2 q R O Q B,
        (2 * (∑ e ∈ boundaryBondsIn .d2 L I (cube q z), crossPair s ω ς ζ R e) +
         (2 * (Dim.d2.toNat : ℝ) * ((9 * Real.pi ^ 2 / 2) / R ^ 2)) *
           ∑ x ∈ crudeLayer .d2 I (cube q z) (5 * ζ * R), JointHotCut.density s ω x) := by
  intro S
  refine interface_attenuated_sum_le hq hd (by linarith) (by linarith) hzL hloc Q B
    (edge₀ := fun x y => crossPair s ω ς ζ R (x, y))
    (edge_S := fun x y => cutCross s ω ς ζ R S (x, y)) (wt_E := JointHotCut.density s ω)
    (fun x y => crossPair_nonneg s ω (x, y)) (JointHotCut.density_nonneg s ω) ?_ ?_
  · rintro e _ S' ⟨h₁, h₂⟩
    unfold cutCross
    have h₁' : globalChiS R S e.1 = 0 := h₁
    have h₂' : globalChiS R S e.2 = 0 := h₂
    split
    · exact Finset.sum_eq_zero fun i _ => by rw [h₁', h₂', cutBond_zero]
    · rfl
  · intro e he S'
    have hm := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    change cutCross s ω ς ζ R S (e.1, e.2) ≤ 2 * crossPair s ω ς ζ R (e.1, e.2) +
      2 * (globalChiS R S e.2 - globalChiS R S e.1) ^ 2 * JointHotCut.density s ω e.2
    unfold cutCross crossPair JointHotCut.density
    rw [dite_eq_left (show e.1 ∈ I ∧ e.2 ∈ Iᶜ from hm), dite_eq_left (show e.1 ∈ I ∧ e.2 ∈ Iᶜ from hm),
      dite_eq_left hm.2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hc := globalChiS_mem_Icc R S e.1
    exact Finset.sum_le_sum fun i _ => cutBond_le (s.f ω i) _ (sideWideSpin_unit s ς ζ R ω e.2)
      (mult_le_one s ω e.2) _ _ (pow_le_one₀ hc.1 hc.2) _

/-! ### Both together -/

include hq hd hR hw hz hz' hzR hς hs hL hac hloc K in
/-- Near bonds and surface bonds of the modified side cost only cold cubes. -/
theorem near_cross_cold (hzL : 1 ≤ 5 * ζ * R) :
    let S := hotBoundary .d2 R q I (hotCubes .d2 q R O Q B)
    (∑ e ∈ nearSurfaceBonds .d2 L I Finset.univ (4 * ζ * R),
        nearPair s ω ς ζ R kc (fun x => s.keep R w ω x * globalChiS R S x) e.1 e.2) +
      (∑ e ∈ boundary .d2 L I, cutCross s ω ς ζ R S e) ≤
      2 * nearConst .d2 * ∑ z ∈ coldCubes .d2 q R O Q B, wideLocal s ω ς ζ R kc (cube q z) := by
  intro S
  have h₁ := near_cold s ω hq hd hR hw hz hz' hzR hς hs hL hac hloc K Q B
  have h₂ := cross_cold (ς := ς) s ω hq hd hR hw hloc Q B hzL
  refine (add_le_add h₁ h₂).trans ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have hn := nearConst_nn .d2
  have hc₁ : (2 : ℝ) ≤ nearConst .d2 := le_max_left _ _
  have hc₂ : 9 * (Dim.d2.toNat : ℝ) * Real.pi ^ 2 ≤ nearConst .d2 := le_max_right _ _
  have ha : 0 ≤ ∑ e ∈ nearSurfaceBonds .d2 L I (cube q z) (4 * ζ * R),
      nearPair s ω ς ζ R kc (fun _ => 1) e.1 e.2 :=
    Finset.sum_nonneg fun _ _ => nearPair_nonneg s ω _ _ _
  have hb : 0 ≤ ∑ e ∈ boundaryBondsIn .d2 L I (cube q z), crossPair s ω ς ζ R e :=
    Finset.sum_nonneg fun _ _ => crossPair_nonneg s ω _
  have hv : 0 ≤ (∑ x ∈ crudeLayer .d2 I (cube q z) (5 * ζ * R), JointHotCut.density s ω x) / R ^ 2 :=
    div_nonneg (Finset.sum_nonneg fun _ _ => JointHotCut.density_nonneg s ω _) (sq_nonneg R)
  have e₁ := mul_le_mul_of_nonneg_right hc₁ ha
  have e₂ := mul_le_mul_of_nonneg_right hc₁ hb
  have e₃ := mul_le_mul_of_nonneg_right hc₂ hv
  have f₁ := mul_nonneg hn ha
  have f₂ := mul_nonneg hn hb
  unfold wideLocal
  have g₁ : (9 * (Dim.d2.toNat : ℝ) * Real.pi ^ 2 / R ^ 2) *
      (∑ x ∈ crudeLayer .d2 I (cube q z) (5 * ζ * R), JointHotCut.density s ω x) =
      9 * (Dim.d2.toNat : ℝ) * Real.pi ^ 2 *
        ((∑ x ∈ crudeLayer .d2 I (cube q z) (5 * ζ * R), JointHotCut.density s ω x) / R ^ 2) := by ring
  have g₂ : (2 * (Dim.d2.toNat : ℝ) * ((9 * Real.pi ^ 2 / 2) / R ^ 2)) *
      (∑ x ∈ crudeLayer .d2 I (cube q z) (5 * ζ * R), JointHotCut.density s ω x) =
      9 * (Dim.d2.toNat : ℝ) * Real.pi ^ 2 *
        ((∑ x ∈ crudeLayer .d2 I (cube q z) (5 * ζ * R), JointHotCut.density s ω x) / R ^ 2) := by ring
  rw [g₁, g₂]
  linarith only [e₁, e₂, e₃, f₁, f₂]

end SquareTJ.Wide.Near
