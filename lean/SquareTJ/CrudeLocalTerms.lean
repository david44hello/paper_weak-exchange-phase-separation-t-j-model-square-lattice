-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeLocalAmp
public import SquareTJ.CrudeLocalGeo
public import SquareTJ.Crude55HopFinal
import all SquareTJ.WideStrip2D
import Mathlib

/-!
# The integrals of `crudeQ2D` over the labels of the near cells (`SquareTJ.CrudeLocalTerms`)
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

/-- The amplitude at `z` with all signs, before the labels are read. -/
abbrev holeAmp (f : Wave .d2 L) (Y : Finset (Sites .d2 L)) (z : Sites .d2 L) :
    Cfg (Sites .d2 L) → ℂ := amp (stdSign (Sites .d2 L)).sgn (holeVec (waveToComplex f)) Y z

/-- The spinors of the cells in `A₀`. -/
def nearSpinor (P : PartDraw .d2 L p l) (A₀ : Finset (CellIndex .d2 p))
    (ω : ExtLabel (Sites .d2 L) A₀) (z : Sites .d2 L) : Spinor :=
  if hz : partCellOf P z ∈ A₀ then dirVec (ω ⟨partCellOf P z, hz⟩).1 else ![1, 0]

/-- The window direction from the sites in `E₀`. -/
def nearN (q : Sites .d2 L → Sites .d2 L → ℝ) (E₀ : Region .d2 L) (χ : Sites .d2 L → Spinor)
    (x : Sites .d2 L) : BlochDir := ∑ z ∈ E₀, q x z • blochDir (χ z)

/-- Near sites and near cells of a surface. -/
structure NearData (P : PartDraw .d2 L p l) (I E₀ : Region .d2 L)
    (A₀ : Finset (CellIndex .d2 p)) : Prop where
  sub : E₀ ⊆ Iᶜ
  cells : ∀ z ∈ E₀, partCellOf P z ∈ A₀
  ext : A₀ ⊆ partExtCells P I

section One
variable {P : PartDraw .d2 L p l} {I E₀ : Region .d2 L} {A₀ : Finset (CellIndex .d2 p)}
  (D : NearData P I E₀ A₀)
include D

lemma spinor_join (ω : ExtLabel (Sites .d2 L) A₀)
    (b : ExtLabel (Sites .d2 L) (partExtCells P I \ A₀)) {z : Sites .d2 L}
    (hz : partCellOf P z ∈ A₀) :
    extCellSpinor P I (joinL D.ext (ω, b)) z = nearSpinor P A₀ ω z := by
  unfold extCellSpinor nearSpinor
  rw [dite_eq_left (D.ext hz), dite_eq_left hz]
  exact congrArg (fun q : Label (Sites .d2 L) => dirVec q.1) (joinL_near D.ext ω b ⟨_, hz⟩)

lemma direction_join (β : Sites .d2 L → ℝ) (x : Sites .d2 L)
    (hq : ∀ z ∈ Iᶜ, z ∉ E₀ → wideWeight Iᶜ β x z = 0) (ω : ExtLabel (Sites .d2 L) A₀)
    (b : ExtLabel (Sites .d2 L) (partExtCells P I \ A₀)) :
    wideBlochDir Iᶜ β (extCellSpinor P I (joinL D.ext (ω, b))) x =
      nearN (wideWeight Iᶜ β) E₀ (nearSpinor P A₀ ω) x := by
  rw [wideBlochDir_eq]
  unfold nearN
  rw [← Finset.sum_subset D.sub fun z hz hz' => by rw [hq z hz hz', zero_smul]]
  exact Finset.sum_congr rfl fun z hz => by rw [spinor_join D ω b (D.cells z hz)]

lemma cell_notMem {z : Sites .d2 L} (hz : partCellOf P z ∈ A₀) :
    partCellOf P z ∉ partExtCells P I \ A₀ := fun h => (Finset.mem_sdiff.mp h).2 hz

/-! ### The hop -/

/-- The vector of term (ii) for the labels of the cells in `A`. -/
def hopVec (P : PartDraw .d2 L p l) (A : Finset (CellIndex .d2 p)) (Y : Finset (Sites .d2 L))
    (x y : Sites .d2 L) (f : Wave .d2 L) (N : BlochDir) (χ : Spinor)
    (ω : ExtLabel (Sites .d2 L) A) (τ : Cfg (Sites .d2 L)) : ℂ :=
  ((textureCutoff ‖N‖ : ℝ) : ℂ) * comp χ (canonicalDirSpinor N) *
      partAmpl (partCellOf P) A (insert y Y) ω (holeAmp f Y y) τ -
    tensorSpinAt x (canonicalDirSpinor N)
      (partAmpl (partCellOf P) A (insert x Y) ω (holeAmp f Y x)) τ

lemma hopVec_join {x y : Sites .d2 L} (hx : partCellOf P x ∉ partExtCells P I)
    (hy : partCellOf P y ∈ A₀) (Y : Finset (Sites .d2 L)) (f : Wave .d2 L) (N : BlochDir)
    (χ : Spinor) (ω : ExtLabel (Sites .d2 L) A₀)
    (b : ExtLabel (Sites .d2 L) (partExtCells P I \ A₀)) :
    hopVec P (partExtCells P I) Y x y f N χ (joinL D.ext (ω, b)) =
      partAmpl (partCellOf P) (partExtCells P I \ A₀) Y b (hopVec P A₀ Y x y f N χ ω) := by
  have hxf : partCellOf P x ∉ partExtCells P I \ A₀ := fun h => hx (Finset.mem_sdiff.mp h).1
  have hxT : x ∉ extSpinSites (partCellOf P) (partExtCells P I \ A₀) Y := fun h =>
    hxf (mem_extSpinSites_iff.mp h).1
  have hρ : ∀ σ τ : Cfg (Sites .d2 L),
      (∀ z ∈ extSpinSites (partCellOf P) (partExtCells P I \ A₀) Y, σ z = τ z) →
      extProdVec (partCellOf P) (partExtCells P I \ A₀) Y b σ =
        extProdVec (partCellOf P) (partExtCells P I \ A₀) Y b τ := by
    intro σ τ hst
    unfold extProdVec
    refine Finset.prod_congr rfl fun k _ => HubbardTexture.cellVec_congr _ _ _ _ fun u hu =>
      hst u ?_
    rw [extSpinSites_eq_biUnion]
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hu⟩
  funext τ
  set c : ℂ := ((textureCutoff ‖N‖ : ℝ) : ℂ) * comp χ (canonicalDirSpinor N) with hc
  have h1 := partAmpl_sub (partCellOf P) (partExtCells P I \ A₀) Y b
    (fun σ => c * partAmpl (partCellOf P) A₀ (insert y Y) ω (holeAmp f Y y) σ)
    (tensorSpinAt x (canonicalDirSpinor N)
      (partAmpl (partCellOf P) A₀ (insert x Y) ω (holeAmp f Y x)))
  have h2 : partAmpl (partCellOf P) (partExtCells P I \ A₀) Y b
      (fun σ => c * partAmpl (partCellOf P) A₀ (insert y Y) ω (holeAmp f Y y) σ) τ =
      c * partAmpl (partCellOf P) (partExtCells P I \ A₀) Y b
        (partAmpl (partCellOf P) A₀ (insert y Y) ω (holeAmp f Y y)) τ :=
    congrFun (partialInner_smul_right _ _ c _) τ
  have h3 : partAmpl (partCellOf P) (partExtCells P I \ A₀) Y b
      (tensorSpinAt x (canonicalDirSpinor N)
        (partAmpl (partCellOf P) A₀ (insert x Y) ω (holeAmp f Y x))) =
      tensorSpinAt x (canonicalDirSpinor N) (partAmpl (partCellOf P) (partExtCells P I \ A₀) Y b
        (partAmpl (partCellOf P) A₀ (insert x Y) ω (holeAmp f Y x))) :=
    partialInner_tensor hxT hρ _ _
  have h4 := congrFun h1 τ
  rw [h2, h3] at h4
  refine Eq.trans ?_ h4.symm
  unfold hopVec
  rw [partAmpl_join D.ext (partCellOf P) Y (cell_notMem D hy),
    partAmpl_join D.ext (partCellOf P) Y hxf]

/-- Term (ii) for one bond and one set of background holes depends on the near labels only. -/
theorem hop_near (hp : CellParams L p l) (h2l : 2 * l ≤ L) (hI : CellAdapted P I) {ς ζ R : ℝ}
    {kc : ℕ} {x y : Sites .d2 L} (hς : 0 < ς) (hς4 : ς ≤ 1 / 4) (hx : x ∈ I)
    (hyE : y ∈ E₀) (hd : Whitney.torusDist I y = 1) (f : Wave .d2 L)
    (Y : Finset (Sites .d2 L)) (hxY : x ∉ Y) (hyY : y ∉ Y)
    (hq : ∀ z ∈ Iᶜ, z ∉ E₀ → wideWeight Iᶜ (wideRadius2D ς ζ R I) y z = 0) :
    hopTerm ς ζ R kc P I f x y Y =
      ∫ ω, sqn (hopVec P A₀ Y x y f
        (nearN (wideWeight Iᶜ (wideRadius2D ς ζ R I)) E₀ (nearSpinor P A₀ ω) y)
        (nearSpinor P A₀ ω y) ω) ∂extLabelMeasure (Sites .d2 L) A₀ := by
  have hyI : y ∉ I := Finset.mem_compl.mp (D.sub hyE)
  have hyA := D.cells y hyE
  have hxext : partCellOf P x ∉ partExtCells P I := fun h =>
    (Finset.mem_compl.mp ((CrudeGrad.mem_ext_iff hp h2l hI x).mpr h)) hx
  unfold hopTerm
  rw [ite_eq_left ⟨hxY, hyY⟩]
  have hint := WideStrip2D.crudeQ2D_ii_integrand_integrable ς ζ R kc P I f Y (x, y)
  have h := integral_far D.ext (partCellOf P) Y _ hint ({()} : Finset Unit)
    (fun _ ω => hopVec P A₀ Y x y f
        (nearN (wideWeight Iᶜ (wideRadius2D ς ζ R I)) E₀ (nearSpinor P A₀ ω) y)
        (nearSpinor P A₀ ω y) ω) (fun ω b => ?_)
  · simp only [Finset.sum_singleton] at h
    exact h
  · rw [Finset.sum_singleton]
    have h1 := integrand_eq hp h2l hI (ζ := ζ) (R := R) (kc := kc) hς hς4 hx hyI hd
      (D.ext hyA) f Y (joinL D.ext (ω, b))
    refine Eq.trans h1 ?_
    have h2 : hopErrVec (partCellOf P) (partExtCells P I) Y x y ⟨partCellOf P y, D.ext hyA⟩
        (cellWt P I (wideRadius2D ς ζ R I) y) (holeAmp f Y x) (holeAmp f Y y)
        (joinL D.ext (ω, b)) =
        hopVec P (partExtCells P I) Y x y f
          (nearN (wideWeight Iᶜ (wideRadius2D ς ζ R I)) E₀ (nearSpinor P A₀ ω) y)
          (nearSpinor P A₀ ω y) (joinL D.ext (ω, b)) := by
      rw [← direction_join D (wideRadius2D ς ζ R I) y hq ω b,
        winN_cellWt hp h2l hI (wideRadius2D ς ζ R I) y, ← spinor_join D ω b hyA]
      have h3 : extCellSpinor P I (joinL D.ext (ω, b)) y =
          dirVec (joinL D.ext (ω, b) ⟨partCellOf P y, D.ext hyA⟩).1 := dite_eq_left (D.ext hyA)
      rw [h3]
      rfl
    rw [h2, hopVec_join D hxext hyA]

/-! ### The gradient -/

/-- The coefficient of the amplitude at `z` in the component `j` of the field at `x`. -/
def gradCoef (S q : Sites .d2 L → Sites .d2 L → ℝ) (E₀ : Region .d2 L) (χ : Sites .d2 L → Spinor)
    (x : Sites .d2 L) (j : Fin 2) (z : Sites .d2 L) : ℂ :=
  ∑ k : Fin 2, textureMat textureCutoff (nearN q E₀ χ x) j k * ((S x z : ℂ) * conj (χ z k))

/-- The vector of term (i) for one bond and one component. -/
def gradVec (P : PartDraw .d2 L p l) (A₀ : Finset (CellIndex .d2 p)) (E₀ : Region .d2 L)
    (S q : Sites .d2 L → Sites .d2 L → ℝ) (Y : Finset (Sites .d2 L)) (f : Wave .d2 L)
    (a : (Sites .d2 L × Sites .d2 L) × Fin 2) (ω : ExtLabel (Sites .d2 L) A₀)
    (σ : Cfg (Sites .d2 L)) : ℂ :=
  ∑ z ∈ E₀, (gradCoef S q E₀ (nearSpinor P A₀ ω) a.1.1 a.2 z -
    gradCoef S q E₀ (nearSpinor P A₀ ω) a.1.2 a.2 z) *
      partAmpl (partCellOf P) A₀ (insert z Y) ω (holeAmp f Y z) σ

lemma field_join (S : Sites .d2 L → Sites .d2 L → ℝ) (β : Sites .d2 L → ℝ) (x : Sites .d2 L)
    (hS : ∀ z ∈ Iᶜ, z ∉ E₀ → S x z = 0)
    (hq : ∀ z ∈ Iᶜ, z ∉ E₀ → wideWeight Iᶜ β x z = 0) (f : Wave .d2 L)
    (Y : Finset (Sites .d2 L)) (ω : ExtLabel (Sites .d2 L) A₀)
    (b : ExtLabel (Sites .d2 L) (partExtCells P I \ A₀)) (τ : Cfg (Sites .d2 L)) (j : Fin 2) :
    (directionG textureCutoff Iᶜ S
        (wideBlochDir Iᶜ β (extCellSpinor P I (joinL D.ext (ω, b))))
        (embedConjSpinor (extCellSpinor P I (joinL D.ext (ω, b)))
          (fun z => partExtHoleAmp P I f (joinL D.ext (ω, b)) Y z τ)) x).ofLp j =
      ∑ z ∈ E₀, gradCoef S (wideWeight Iᶜ β) E₀ (nearSpinor P A₀ ω) x j z *
        partAmpl (partCellOf P) (partExtCells P I \ A₀) Y b
          (partAmpl (partCellOf P) A₀ (insert z Y) ω (holeAmp f Y z)) τ := by
  have h1 : (directionG textureCutoff Iᶜ S
        (wideBlochDir Iᶜ β (extCellSpinor P I (joinL D.ext (ω, b))))
        (embedConjSpinor (extCellSpinor P I (joinL D.ext (ω, b)))
          (fun z => partExtHoleAmp P I f (joinL D.ext (ω, b)) Y z τ)) x).ofLp j =
      ∑ k : Fin 2, textureMat textureCutoff
        (wideBlochDir Iᶜ β (extCellSpinor P I (joinL D.ext (ω, b))) x) j k *
          ∑ z ∈ Iᶜ, (S x z : ℂ) * (conj (extCellSpinor P I (joinL D.ext (ω, b)) z k) *
            partExtHoleAmp P I f (joinL D.ext (ω, b)) Y z τ) := by
    simp only [directionG, matActSpinor_apply, avgOp, embedConjSpinor, embedSpinor,
      WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, Finset.sum_apply,
      Complex.real_smul, smul_eq_mul, Pi.star_apply, RCLike.star_def]
  rw [h1, direction_join D β x hq ω b]
  have h2 : ∀ k : Fin 2, ∑ z ∈ Iᶜ, (S x z : ℂ) *
      (conj (extCellSpinor P I (joinL D.ext (ω, b)) z k) *
        partExtHoleAmp P I f (joinL D.ext (ω, b)) Y z τ) =
      ∑ z ∈ E₀, (S x z : ℂ) * (conj (nearSpinor P A₀ ω z k) *
        partAmpl (partCellOf P) (partExtCells P I \ A₀) Y b
          (partAmpl (partCellOf P) A₀ (insert z Y) ω (holeAmp f Y z)) τ) := by
    intro k
    rw [← Finset.sum_subset D.sub fun z hz hz' => by
      rw [hS z hz hz', Complex.ofReal_zero, zero_mul]]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [spinor_join D ω b (D.cells z hz), partExtHoleAmp_eq,
      partAmpl_join D.ext (partCellOf P) Y (cell_notMem D (D.cells z hz))]
  simp_rw [h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold gradCoef
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Term (i) for one set of background holes depends on the near labels only. -/
theorem grad_near {ς ζ R : ℝ} {kc : ℕ} (Z : Region .d2 L) (f : Wave .d2 L)
    (Y : Finset (Sites .d2 L))
    (hS : ∀ e ∈ Crude.nearSurfaceBonds .d2 L I Z (4 * ζ * R), ∀ z ∈ Iᶜ, z ∉ E₀ →
      Whitney.whitneyKernel .d2 L ς kc Iᶜ e.1 z = 0 ∧
        Whitney.whitneyKernel .d2 L ς kc Iᶜ e.2 z = 0)
    (hq : ∀ e ∈ Crude.nearSurfaceBonds .d2 L I Z (4 * ζ * R), ∀ z ∈ Iᶜ, z ∉ E₀ →
      wideWeight Iᶜ (wideRadius2D ς ζ R I) e.1 z = 0 ∧
        wideWeight Iᶜ (wideRadius2D ς ζ R I) e.2 z = 0) :
    (∫ ω : ExtLabel (Sites .d2 L) (partExtCells P I),
      ∑ τ : Cfg (Sites .d2 L), ∑ e ∈ Crude.nearSurfaceBonds .d2 L I Z (4 * ζ * R),
        ‖directionG textureCutoff Iᶜ (Whitney.whitneyKernel .d2 L ς kc Iᶜ)
            (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω))
            (embedConjSpinor (extCellSpinor P I ω) (fun x => partExtHoleAmp P I f ω Y x τ)) e.1 -
          directionG textureCutoff Iᶜ (Whitney.whitneyKernel .d2 L ς kc Iᶜ)
            (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω))
            (embedConjSpinor (extCellSpinor P I ω)
              (fun x => partExtHoleAmp P I f ω Y x τ)) e.2‖ ^ 2
      ∂extLabelMeasure (Sites .d2 L) (partExtCells P I)) =
    ∫ ω, ∑ a ∈ Crude.nearSurfaceBonds .d2 L I Z (4 * ζ * R) ×ˢ (Finset.univ : Finset (Fin 2)),
      sqn (gradVec P A₀ E₀ (Whitney.whitneyKernel .d2 L ς kc Iᶜ)
        (wideWeight Iᶜ (wideRadius2D ς ζ R I)) Y f a ω)
      ∂extLabelMeasure (Sites .d2 L) A₀ := by
  refine integral_far D.ext (partCellOf P) Y _
    (WideStrip2D.crudeQ2D_i_integrand_integrable ς ζ R kc P I Z f Y) _ _ fun ω b => ?_
  rw [Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  have hvec : ∀ j : Fin 2, partAmpl (partCellOf P) (partExtCells P I \ A₀) Y b
      (gradVec P A₀ E₀ (Whitney.whitneyKernel .d2 L ς kc Iᶜ)
        (wideWeight Iᶜ (wideRadius2D ς ζ R I)) Y f (e, j) ω) = fun τ =>
      ∑ z ∈ E₀, (gradCoef (Whitney.whitneyKernel .d2 L ς kc Iᶜ)
          (wideWeight Iᶜ (wideRadius2D ς ζ R I)) E₀ (nearSpinor P A₀ ω) e.1 j z -
        gradCoef (Whitney.whitneyKernel .d2 L ς kc Iᶜ)
          (wideWeight Iᶜ (wideRadius2D ς ζ R I)) E₀ (nearSpinor P A₀ ω) e.2 j z) *
        partAmpl (partCellOf P) (partExtCells P I \ A₀) Y b
          (partAmpl (partCellOf P) A₀ (insert z Y) ω (holeAmp f Y z)) τ := fun j =>
    partialInner_sum _ _ E₀ _ _
  simp_rw [hvec]
  unfold sqn
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PiLp.sub_apply,
    field_join D _ _ e.1 (fun z hz hz' => (hS e he z hz hz').1)
      (fun z hz hz' => (hq e he z hz hz').1) f Y ω b τ j,
    field_join D _ _ e.2 (fun z hz hz' => (hS e he z hz hz').2)
      (fun z hz hz' => (hq e he z hz hz').2) f Y ω b τ j, ← Finset.sum_sub_distrib]
  simp_rw [sub_mul]

end One

end SquareTJ.CrudeLocal
