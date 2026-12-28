-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeLocalTerms
public import SquareTJ.Crude55Reduce
import Mathlib

/-!
# Locality of the near-surface energy (`SquareTJ.CrudeLocalMain`)

`crudeLocal2D` proves `CrudeLocal2D`: the near-surface energy `crudeQ2D ς ζ R kc P I Y f` depends on
the surface `I` only at sites within `5 R` of `Y`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeLocal

open MeasureTheory
open WeakExchange CellSurface WeakExchange.Wall
open SquareTJ SquareTJ.Statements2D SquareTJ.SurfaceTexture SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators ComplexConjugate

variable {L : ℕ} [NeZero L] {p l : ℕ} [NeZero p]

lemma nearN_congr {q q' : Sites .d2 L → Sites .d2 L → ℝ} {x : Sites .d2 L}
    (hq : ∀ z, q x z = q' x z) (E₀ : Region .d2 L) (χ : Sites .d2 L → Spinor) :
    nearN q E₀ χ x = nearN q' E₀ χ x :=
  Finset.sum_congr rfl fun z _ => by rw [hq z]

lemma gradCoef_congr {S S' q q' : Sites .d2 L → Sites .d2 L → ℝ} {x : Sites .d2 L}
    (hS : ∀ z, S x z = S' x z) (hq : ∀ z, q x z = q' x z) (E₀ : Region .d2 L)
    (χ : Sites .d2 L → Spinor) (j : Fin 2) (z : Sites .d2 L) :
    gradCoef S q E₀ χ x j z = gradCoef S' q' E₀ χ x j z := by
  unfold gradCoef
  rw [nearN_congr hq E₀ χ, hS z]

/-- The near sites of a surface. -/
def nearSites (R : ℝ) (Y I : Region .d2 L) : Region .d2 L :=
  Iᶜ.filter fun z => ∃ y ∈ Y, (torusMaxDist z y : ℝ) ≤ 2 * R

lemma nearSites_eq {R : ℝ} (hR : 0 ≤ R) {Y I I' : Region .d2 L} (h : AgreeNear (5 * R) Y I I') :
    nearSites R Y I = nearSites R Y I' := by
  ext z
  simp only [nearSites, Finset.mem_filter, Finset.mem_compl]
  constructor
  · rintro ⟨h1, y, hy, hz⟩
    exact ⟨fun h2 => h1 ((h y hy z (by linarith)).mpr h2), y, hy, hz⟩
  · rintro ⟨h1, y, hy, hz⟩
    exact ⟨fun h2 => h1 ((h y hy z (by linarith)).mp h2), y, hy, hz⟩

lemma nearData (hp : CellParams L p l) (h2l : 2 * l ≤ L) {P : PartDraw .d2 L p l}
    {I : Region .d2 L} (hI : CellAdapted P I) (R : ℝ) (Y : Region .d2 L) :
    NearData P I (nearSites R Y I) ((nearSites R Y I).image (partCellOf P)) where
  sub := Finset.filter_subset _ _
  cells z hz := Finset.mem_image_of_mem _ hz
  ext := by
    intro J hJ
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hJ
    exact (CrudeGrad.mem_ext_iff hp h2l hI z).mp (Finset.mem_filter.mp hz).1

/-- The data at one site next to `Y`, for one surface: the supports of the two kernels. -/
lemma supports {ς ζ R : ℝ} (hς : 0 < ς) (hς4 : ς ≤ 1 / 4) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1 / 100)
    (hR : 1 ≤ R) {kc : ℕ} (hL : 2 ^ kc ∣ L) (hkc : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hw : (windowSide ζ R : ℝ) ≤ ς * ζ * R) (Y I : Region .d2 L) {x y : Sites .d2 L} (hy : y ∈ Y)
    (hx : (torusMaxDist x y : ℝ) ≤ 1) :
    0 < wideRadius2D ς ζ R I x ∧ wideRadius2D ς ζ R I x ≤ R ∧
    ∀ z ∈ Iᶜ, z ∉ nearSites R Y I → Whitney.whitneyKernel .d2 L ς kc Iᶜ x z = 0 ∧
      wideWeight Iᶜ (wideRadius2D ς ζ R I) x z = 0 := by
  have hsmall : ς * ζ * R ≤ R := by
    have h1 : ς * ζ ≤ 1 := by nlinarith
    nlinarith
  have hpos : (0 : ℝ) < (windowSide ζ R : ℝ) := by
    have h1 : 0 < windowSide ζ R := Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast h1
  obtain ⟨h1, h2⟩ := radius_bounds ς ζ R I (B := ς * ζ * R) hw le_rfl x
  have hb0 : 0 < wideRadius2D ς ζ R I x := by linarith
  refine ⟨hb0, h2.trans hsmall, fun z hz hnot => ?_⟩
  have hfar : ∀ {t : ℝ}, t ≤ R → ¬ (torusMaxDist z x : ℝ) ≤ t := by
    intro t ht hle
    refine hnot (Finset.mem_filter.mpr ⟨hz, y, hy, ?_⟩)
    have h3 : (torusMaxDist z y : ℝ) ≤ torusMaxDist z x + torusMaxDist x y := by
      exact_mod_cast Whitney.torusMaxDist_triangle z x y
    linarith
  constructor
  · by_contra hne
    have h3 := kernel_support hL hne
    exact hfar (hkc.trans hsmall) (by exact_mod_cast h3)
  · by_contra hne
    exact hfar (h2.trans hsmall) (weight_support hb0 hne)

/-- The two kernels at a site next to `Y` whose distance from the surface is small. -/
lemma kernels_agree {ς ζ R : ℝ} (hς : 0 < ς) (hς4 : ς ≤ 1 / 4) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1 / 100)
    (hR : 1 ≤ R) {kc : ℕ} (hL : 2 ^ kc ∣ L) (hkc : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hw : (windowSide ζ R : ℝ) ≤ ς * ζ * R) {Y I I' : Region .d2 L}
    (h : AgreeNear (5 * R) Y I I') {x y : Sites .d2 L} (hy : y ∈ Y)
    (hx : (torusMaxDist x y : ℝ) ≤ 1) (hne : I.Nonempty)
    (hd : (Whitney.torusDist I x : ℝ) ≤ 4 * R) (z : Sites .d2 L) :
    Whitney.whitneyKernel .d2 L ς kc Iᶜ x z = Whitney.whitneyKernel .d2 L ς kc I'ᶜ x z ∧
      wideWeight Iᶜ (wideRadius2D ς ζ R I) x z =
        wideWeight I'ᶜ (wideRadius2D ς ζ R I') x z := by
  have hball : BallAgree (4 * R) x I I' := ball_of_near h hy hx (by linarith)
  have hdist := (dist_eq_of_agree hball hne hd).2
  have hb : wideRadius2D ς ζ R I x = wideRadius2D ς ζ R I' x := by
    unfold wideRadius2D
    rw [hdist]
  obtain ⟨hb0, hbR, _⟩ := supports hς hς4 hζ hζ1 hR hL hkc hw Y I hy hx
  have hr : ((2 ^ kc : ℕ) : ℝ) / ς + ((2 ^ kc : ℕ) : ℝ) ≤ 4 * R := by
    have h1 : ((2 ^ kc : ℕ) : ℝ) / ς ≤ ζ * R := by
      rw [div_le_iff₀ hς]
      linarith
    have h2 : ς * ζ * R ≤ R := by
      have h3 : ς * ζ ≤ 1 := by nlinarith
      nlinarith
    nlinarith
  refine ⟨kernel_local hς hL hr hball.compl z, weight_local hb hb0 (fun u hu => ?_) z⟩
  exact hball.compl u (by linarith)

/-- **Locality of `crudeQ2D`.** -/
theorem crudeLocal2D : CrudeLocal2D := by
  intro ς ζ R hς hς4 hζ hζ1 hR L p l kc _ _ hp h2l hL hkc hw P I I' hI hI' Y h f
  have hR0 : 0 < R := by linarith
  have hE : nearSites R Y I = nearSites R Y I' := nearSites_eq hR0.le h
  have hζR : 4 * ζ * R ≤ 5 * R := by nlinarith
  have D := nearData hp h2l hI R Y
  have D' := nearData hp h2l hI' R Y
  rw [← hE] at D'
  have hself : ∀ y : Sites .d2 L, (torusMaxDist y y : ℝ) ≤ 1 := fun y => by
    rw [torusMaxDist_self_eq]
    norm_num
  have hsupI := fun {x y : Sites .d2 L} (hy : y ∈ Y) (hx : (torusMaxDist x y : ℝ) ≤ 1) =>
    (supports hς hς4 hζ hζ1 hR hL hkc hw Y I hy hx).2.2
  have hsupI' := fun {x y : Sites .d2 L} (hy : y ∈ Y) (hx : (torusMaxDist x y : ℝ) ≤ 1) =>
    (supports hς hς4 hζ hζ1 hR hL hkc hw Y I' hy hx).2.2
  rw [← hE] at hsupI'
  -- term (i)
  have hBeq : Crude.nearSurfaceBonds .d2 L I Y (4 * ζ * R) =
      Crude.nearSurfaceBonds .d2 L I' Y (4 * ζ * R) := nearBonds_local h hζR (by linarith)
  have hbond : ∀ e ∈ Crude.nearSurfaceBonds .d2 L I Y (4 * ζ * R),
      e.1 ∈ Y ∧ (torusMaxDist e.2 e.1 : ℝ) ≤ 1 ∧ I.Nonempty ∧
        (Whitney.torusDist I e.1 : ℝ) ≤ 4 * R ∧ (Whitney.torusDist I e.2 : ℝ) ≤ 4 * R := by
    intro e he
    obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
    have hadj := (Finset.mem_filter.mp he1).2
    obtain ⟨hY, hlo, hhi⟩ := Crude.mem_crudeLayer_iff.mp he2
    have h1 : (torusMaxDist e.2 e.1 : ℝ) ≤ 1 := by
      rw [Whitney.torusMaxDist_of_adj hadj.symm, Nat.cast_one]
    have h2 := Whitney.abs_torusDist_sub_le I e.2 e.1
    have h3 := (abs_le.mp h2).2
    have h4 : 4 * ζ * R ≤ R := by nlinarith
    exact ⟨hY, h1, (Crude.one_le_torusDist_iff.mp hlo).1, by linarith, by linarith⟩
  have hi : crudeQ2D_i ς ζ R kc P I Y f = crudeQ2D_i ς ζ R kc P I' Y f := by
    unfold crudeQ2D_i
    refine Finset.sum_congr rfl fun Yhat _ => ?_
    have h1 := grad_near D (ς := ς) (ζ := ζ) (R := R) (kc := kc) Y f Yhat
      (fun e he z hz hz' => ⟨(hsupI (hbond e he).1 (hself e.1) z hz hz').1,
        (hsupI (hbond e he).1 (hbond e he).2.1 z hz hz').1⟩)
      (fun e he z hz hz' => ⟨(hsupI (hbond e he).1 (hself e.1) z hz hz').2,
        (hsupI (hbond e he).1 (hbond e he).2.1 z hz hz').2⟩)
    have h2 := grad_near D' (ς := ς) (ζ := ζ) (R := R) (kc := kc) Y f Yhat
      (fun e he z hz hz' => by
        rw [← hBeq] at he
        exact ⟨(hsupI' (hbond e he).1 (hself e.1) z hz hz').1,
          (hsupI' (hbond e he).1 (hbond e he).2.1 z hz hz').1⟩)
      (fun e he z hz hz' => by
        rw [← hBeq] at he
        exact ⟨(hsupI' (hbond e he).1 (hself e.1) z hz hz').2,
          (hsupI' (hbond e he).1 (hbond e he).2.1 z hz hz').2⟩)
    refine h1.trans (Eq.trans ?_ h2.symm)
    rw [← hBeq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    refine Finset.sum_congr rfl fun a ha => ?_
    have hae := (Finset.mem_product.mp ha).1
    obtain ⟨b1, b2, b3, b4, b5⟩ := hbond a.1 hae
    have k1 := kernels_agree hς hς4 hζ hζ1 hR hL hkc hw h b1 (hself a.1.1) b3 b4
    have k2 := kernels_agree hς hς4 hζ hζ1 hR hL hkc hw h b1 b2 b3 b5
    refine congrArg sqn (funext fun σ => ?_)
    unfold gradVec
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [gradCoef_congr (fun z => (k1 z).1) (fun z => (k1 z).2),
      gradCoef_congr (fun z => (k2 z).1) (fun z => (k2 z).2)]
  -- term (ii)
  have hSeq : Crude.boundaryBondsIn .d2 L I Y = Crude.boundaryBondsIn .d2 L I' Y :=
    boundary_local h (by linarith)
  have hwin1 : 1 ≤ windowSide ζ R := Nat.ceil_pos.mpr (by positivity)
  have hii : crudeQ2D_ii ς ζ R kc P I Y f = crudeQ2D_ii ς ζ R kc P I' Y f := by
    rw [crudeQ2D_ii_eq, crudeQ2D_ii_eq, ← hSeq]
    refine Finset.sum_congr rfl fun e he => ?_
    have he' := he
    rw [hSeq] at he'
    obtain ⟨hb, hyY⟩ := Finset.mem_filter.mp he
    obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp hb
    obtain ⟨hx, hyc⟩ := Finset.mem_product.mp hprod
    obtain ⟨hx', hyc'⟩ := Finset.mem_product.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp he').1).1
    have hy := Finset.mem_compl.mp hyc
    have hy' := Finset.mem_compl.mp hyc'
    obtain ⟨hd, _⟩ := radius_at ς ζ R hς hς4 hx hy hadj hwin1
    obtain ⟨hd', _⟩ := radius_at ς ζ R hς hς4 hx' hy' hadj hwin1
    have hyE : e.2 ∈ nearSites R Y I := Finset.mem_filter.mpr ⟨hyc, e.2, hyY, by
      linarith [hself e.2]⟩
    rw [hopBond_eq, hopBond_eq]
    refine Finset.sum_congr rfl fun Yhat _ => ?_
    by_cases hc : e.1 ∉ Yhat ∧ e.2 ∉ Yhat
    · rw [hop_near D hp h2l hI hς hς4 hx hyE hd f Yhat hc.1 hc.2
          (fun z hz hz' => (hsupI hyY (hself e.2) z hz hz').2),
        hop_near D' hp h2l hI' hς hς4 hx' hyE hd' f Yhat hc.1 hc.2
          (fun z hz hz' => (hsupI' hyY (hself e.2) z hz hz').2)]
      have k := kernels_agree hς hς4 hζ hζ1 hR hL hkc hw h hyY (hself e.2) ⟨e.1, hx⟩
        (by rw [hd]; push_cast; linarith)
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      dsimp only
      rw [nearN_congr fun z => (k z).2]
    · unfold hopTerm
      rw [ite_eq_right hc, ite_eq_right hc]
  -- term (iii)
  have hiii : crudeQ2D_iii ζ R I Y f = crudeQ2D_iii ζ R I' Y f := by
    unfold crudeQ2D_iii
    rw [layer_local h (by nlinarith : 5 * ζ * R ≤ 5 * R)]
  unfold crudeQ2D
  rw [hi, hii, hiii]

end SquareTJ.CrudeLocal
