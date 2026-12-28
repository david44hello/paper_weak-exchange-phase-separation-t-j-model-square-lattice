-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Prop61FrameShiftLab
import Mathlib

/-!
# Translation of the near-surface energy (`SquareTJ.Prop61FrameShiftCrude`)

`crudeQ2D` of a translated wave is `crudeQ2D` of the wave for the translated cells, surface and
region, for translations by corners of the dyadic grid of length `2 ^ kc`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Prop61Frame

open MeasureTheory WeakExchange WeakExchange.CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.GlueCov2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open scoped BigOperators ComplexConjugate

local instance instDecidableEqSitesFrameCru {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L]

section Linear
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

lemma avgOp_smul (E : Region .d2 L) (S : Sites .d2 L → Sites .d2 L → ℝ) (s : ℂ)
    (χ : Sites .d2 L → Spinor) (g : Sites .d2 L → H) (x : Sites .d2 L) :
    avgOp E S (embedConjSpinor χ fun y => s • g y) x = s • avgOp E S (embedConjSpinor χ g) x := by
  unfold avgOp
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [smul_comm s (S x y)]
  refine congrArg (S x y • ·) ?_
  unfold embedConjSpinor embedSpinor
  ext i
  simp only [PiLp.smul_apply]
  exact smul_comm _ _ _

lemma directionG_smul (ϑ : ℝ → ℝ) (E : Region .d2 L) (S : Sites .d2 L → Sites .d2 L → ℝ)
    (N : Sites .d2 L → BlochDir) (s : ℂ) (χ : Sites .d2 L → Spinor) (g : Sites .d2 L → H)
    (x : Sites .d2 L) :
    directionG ϑ E S N (embedConjSpinor χ fun y => s • g y) x =
      s • directionG ϑ E S N (embedConjSpinor χ g) x := by
  unfold directionG
  rw [avgOp_smul]
  ext i
  simp only [matActSpinor_apply, PiLp.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

lemma directionT_smul (ϑ : ℝ → ℝ) (E : Region .d2 L) (S : Sites .d2 L → Sites .d2 L → ℝ)
    (N : Sites .d2 L → BlochDir) (s : ℂ) (χ ξ : Sites .d2 L → Spinor) (g : Sites .d2 L → H)
    (x : Sites .d2 L) :
    directionT ϑ E S N χ ξ (fun y => s • g y) x = s • directionT ϑ E S N χ ξ g x := by
  unfold directionT
  rw [avgOp_smul, smul_comm s]
  refine congrArg (((ϑ ‖N x‖ : ℝ) : ℂ) • ·) ?_
  unfold spinorInner
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [PiLp.smul_apply]; exact smul_comm _ _ _

variable {E : Region .d2 L} {a : Sites .d2 L} {S S' : Sites .d2 L → Sites .d2 L → ℝ}
  {N N' : Sites .d2 L → BlochDir} {χ χ' ξ ξ' : Sites .d2 L → Spinor} {g g' : Sites .d2 L → H}

lemma directionG_shift (ϑ : ℝ → ℝ) (hS : ∀ x y, S' (x + a) (y + a) = S x y)
    (hN : ∀ x, N' (x + a) = N x) (hχ : ∀ x, χ' (x + a) = χ x) (hg : ∀ x, g' (x + a) = g x)
    (x : Sites .d2 L) :
    directionG ϑ (shiftRegion E a) S' N' (embedConjSpinor χ' g') (x + a) =
      directionG ϑ E S N (embedConjSpinor χ g) x := by
  unfold directionG
  rw [hN, avgOp_shift hS (F := embedConjSpinor χ g) fun y => by
    unfold embedConjSpinor; rw [hχ, hg]]

lemma directionT_shift (ϑ : ℝ → ℝ) (hS : ∀ x y, S' (x + a) (y + a) = S x y)
    (hN : ∀ x, N' (x + a) = N x) (hχ : ∀ x, χ' (x + a) = χ x) (hξ : ∀ x, ξ' (x + a) = ξ x)
    (hg : ∀ x, g' (x + a) = g x) (x : Sites .d2 L) :
    directionT ϑ (shiftRegion E a) S' N' χ' ξ' g' (x + a) = directionT ϑ E S N χ ξ g x := by
  unfold directionT
  rw [hN, hξ, avgOp_shift hS (F := embedConjSpinor χ g) fun y => by
    unfold embedConjSpinor; rw [hχ, hg]]

end Linear

/-! ## The three terms for a general cell map -/

section General
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Integrand of the gradient term. -/
def gradInt (E : Region .d2 L) (S : Sites .d2 L → Sites .d2 L → ℝ) (b : Sites .d2 L → ℝ)
    (B : Finset (Sites .d2 L × Sites .d2 L)) (c : Sites .d2 L → ι) (ext : Finset ι)
    (f : Wave .d2 L) (Y : Finset (Sites .d2 L)) (ω : Wall.ExtLabel (Sites .d2 L) ext) : ℝ :=
  ∑ τ : Cfg (Sites .d2 L), ∑ e ∈ B,
    ‖directionG textureCutoff E S (SurfaceTexture.wideBlochDir E b (shSpin c ext ω))
        (embedConjSpinor (shSpin c ext ω) (fun x => shAmp c ext f ω Y x τ)) e.1 -
      directionG textureCutoff E S (SurfaceTexture.wideBlochDir E b (shSpin c ext ω))
        (embedConjSpinor (shSpin c ext ω) (fun x => shAmp c ext f ω Y x τ)) e.2‖ ^ 2

/-- Integrand of the surface hopping term. -/
def hopInt (E : Region .d2 L) (S : Sites .d2 L → Sites .d2 L → ℝ) (b : Sites .d2 L → ℝ)
    (c : Sites .d2 L → ι) (ext : Finset ι) (f : Wave .d2 L) (Y : Finset (Sites .d2 L))
    (e : Sites .d2 L × Sites .d2 L) (ω : Wall.ExtLabel (Sites .d2 L) ext) : ℝ :=
  ∑ τ : Cfg (Sites .d2 L),
    ‖directionT textureCutoff E S (SurfaceTexture.wideBlochDir E b (shSpin c ext ω))
        (shSpin c ext ω)
        (fun z => canonicalDirSpinor (SurfaceTexture.wideBlochDir E b (shSpin c ext ω) z))
        (fun z => shAmp c ext f ω Y z τ) e.2 -
      Wall.tensorSpinAt e.1
        (canonicalDirSpinor (SurfaceTexture.wideBlochDir E b (shSpin c ext ω) e.2))
        (shAmp c ext f ω Y e.1) τ‖ ^ 2

variable {E : Region .d2 L} {S S' : Sites .d2 L → Sites .d2 L → ℝ} {b b' : Sites .d2 L → ℝ}
  {B B' : Finset (Sites .d2 L × Sites .d2 L)} {c c' : Sites .d2 L → ι} {a : Sites .d2 L}

lemma norm_gauge (a : Sites .d2 L) (X : Finset (Sites .d2 L)) :
    ‖(translateGauge a X : ℂ)‖ ^ 2 = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]; exact translateGauge_sq a X

lemma sum_bonds_shift (hB : ∀ x y, (x + a, y + a) ∈ B' ↔ (x, y) ∈ B)
    (F : Sites .d2 L × Sites .d2 L → ℝ) :
    ∑ e ∈ B', F e = ∑ e ∈ B, F (e.1 + a, e.2 + a) := by
  symm
  refine Finset.sum_bij' (fun e _ => (e.1 + a, e.2 + a)) (fun e _ => (e.1 - a, e.2 - a))
    (fun e he => (hB e.1 e.2).mpr he) (fun e he => (hB _ _).mp (by
      rw [sub_add_cancel, sub_add_cancel]; exact he))
    (fun e _ => by simp) (fun e _ => by simp) (fun e _ => rfl)

lemma gradInt_shift (hS : ∀ x y, S' (x + a) (y + a) = S x y) (hb : ∀ x, b' (x + a) = b x)
    (hB : ∀ x y, (x + a, y + a) ∈ B' ↔ (x, y) ∈ B) (hc : ∀ x, c' (x + a) = c x) (ext : Finset ι)
    (f : Wave .d2 L) (Y : Finset (Sites .d2 L)) (ω : Wall.ExtLabel (Sites .d2 L) ext) :
    gradInt (shiftRegion E a) S' b' B' c' ext f (Y.image (· + a)) (extShift ext a ω) =
      gradInt E S b B c ext (translateWave a f) Y ω := by
  unfold gradInt
  symm
  refine Fintype.sum_equiv (cfgShift a) _ _ fun τ => ?_
  rw [sum_bonds_shift hB]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hsp := shSpin_shift hc ext ω
  have key : ∀ x, directionG textureCutoff (shiftRegion E a) S'
      (SurfaceTexture.wideBlochDir (shiftRegion E a) b' (shSpin c' ext (extShift ext a ω)))
      (embedConjSpinor (shSpin c' ext (extShift ext a ω))
        (fun x => shAmp c' ext f (extShift ext a ω) (Y.image (· + a)) x (cfgShift a τ))) (x + a) =
      (translateGauge a Y : ℂ) • directionG textureCutoff E S
        (SurfaceTexture.wideBlochDir E b (shSpin c ext ω))
        (embedConjSpinor (shSpin c ext ω)
          (fun x => shAmp c ext (translateWave a f) ω Y x τ)) x := fun x => by
    rw [← directionG_smul]
    exact directionG_shift textureCutoff hS (wideBlochDir_shift hb hsp) hsp
      (fun y => shAmp_shift hc ext f ω Y y τ) x
  rw [key, key, ← smul_sub, norm_smul, mul_pow, norm_gauge, one_mul]

lemma hopInt_shift (hS : ∀ x y, S' (x + a) (y + a) = S x y) (hb : ∀ x, b' (x + a) = b x)
    (hc : ∀ x, c' (x + a) = c x) (ext : Finset ι) (f : Wave .d2 L) (Y : Finset (Sites .d2 L))
    (e : Sites .d2 L × Sites .d2 L) (ω : Wall.ExtLabel (Sites .d2 L) ext) :
    hopInt (shiftRegion E a) S' b' c' ext f (Y.image (· + a)) (e.1 + a, e.2 + a)
        (extShift ext a ω) = hopInt E S b c ext (translateWave a f) Y e ω := by
  unfold hopInt
  symm
  refine Fintype.sum_equiv (cfgShift a) _ _ fun τ => ?_
  have hsp := shSpin_shift hc ext ω
  have hN := wideBlochDir_shift (E := E) hb hsp
  have h1 : directionT textureCutoff (shiftRegion E a) S'
      (SurfaceTexture.wideBlochDir (shiftRegion E a) b' (shSpin c' ext (extShift ext a ω)))
      (shSpin c' ext (extShift ext a ω))
      (fun z => canonicalDirSpinor (SurfaceTexture.wideBlochDir (shiftRegion E a) b'
        (shSpin c' ext (extShift ext a ω)) z))
      (fun z => shAmp c' ext f (extShift ext a ω) (Y.image (· + a)) z (cfgShift a τ)) (e.2 + a) =
      (translateGauge a Y : ℂ) • directionT textureCutoff E S
        (SurfaceTexture.wideBlochDir E b (shSpin c ext ω)) (shSpin c ext ω)
        (fun z => canonicalDirSpinor (SurfaceTexture.wideBlochDir E b (shSpin c ext ω) z))
        (fun z => shAmp c ext (translateWave a f) ω Y z τ) e.2 := by
    rw [← directionT_smul]
    exact directionT_shift textureCutoff hS hN hsp (fun x => congrArg canonicalDirSpinor (hN x))
      (fun y => shAmp_shift hc ext f ω Y y τ) e.2
  have hup : Function.update (cfgShift a τ) (e.1 + a) 0 =
      cfgShift a (Function.update τ e.1 0) := by
    funext x
    rw [cfgShift_apply]
    by_cases hx : x = e.1 + a
    · subst hx; rw [Function.update_self, add_sub_cancel_right, Function.update_self]
    · rw [Function.update_of_ne hx, Function.update_of_ne fun h => hx (by rw [← h]; abel),
        cfgShift_apply]
  have h2 : Wall.tensorSpinAt (e.1 + a)
      (canonicalDirSpinor (SurfaceTexture.wideBlochDir (shiftRegion E a) b'
        (shSpin c' ext (extShift ext a ω)) (e.2 + a)))
      (shAmp c' ext f (extShift ext a ω) (Y.image (· + a)) (e.1 + a)) (cfgShift a τ) =
      (translateGauge a Y : ℂ) • Wall.tensorSpinAt e.1
        (canonicalDirSpinor (SurfaceTexture.wideBlochDir E b (shSpin c ext ω) e.2))
        (shAmp c ext (translateWave a f) ω Y e.1) τ := by
    unfold Wall.tensorSpinAt
    rw [hup, shAmp_shift hc, hN, cfgShift_add, smul_eq_mul]
    ring
  exact (by rw [h1, h2, ← smul_sub, norm_smul, mul_pow, norm_gauge, one_mul] :
    ‖_ - _‖ ^ 2 = ‖_ - _‖ ^ 2).symm

end General

lemma sqn_holeVec_shift (a : Sites .d2 L) (f : Wave .d2 L) (X : Finset (Sites .d2 L)) :
    sqn (holeVec (waveToComplex (translateWave a f)) X) =
      sqn (holeVec (waveToComplex f) (X.image (· + a))) := by
  unfold sqn
  refine Fintype.sum_equiv (cfgShift a) _ _ fun σ => ?_
  rw [holeVec_shift, norm_mul, mul_pow, norm_gauge, one_mul]

lemma occupation_shift (a : Sites .d2 L) (f : Wave .d2 L) (Y : Region .d2 L) :
    occupation .d2 Y (translateWave a f) = occupation .d2 (shiftRegion Y a) f := by
  let e : TJConf (Sites .d2 L) ≃ TJConf (Sites .d2 L) :=
    { toFun := translateConf a
      invFun := translateConf (-a)
      left_inv := fun η => funext fun z => by simp [translateConf]
      right_inv := fun η => funext fun z => by simp [translateConf] }
  unfold occupation
  refine Fintype.sum_equiv e _ _ fun η => ?_
  have he : e η = translateConf a η := rfl
  have hset : holes (translateConf a η) ∩ shiftRegion Y a = shiftRegion (holes η ∩ Y) a := by
    rw [holes_translateConf]
    ext x
    simp only [Finset.mem_inter, mem_shiftRegion]
    refine and_congr_left fun _ => ⟨fun h => ?_, fun h => Finset.mem_image.mpr ⟨x - a, h, sub_add_cancel x a⟩⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    rwa [add_sub_cancel_right]
  rw [he, hset, card_shift]
  unfold translateWave
  rw [norm_mul, mul_pow, Real.norm_eq_abs, sq_abs,
    show translateGauge a (holes η) ^ 2 = 1 by rw [sq]; exact translateGauge_sq a _, one_mul]

section Geometry
variable (a : Sites .d2 L) (I Y : Region .d2 L) (m : ℝ)

lemma mem_crudeLayer_shift (x : Sites .d2 L) :
    x + a ∈ Crude.crudeLayer .d2 (shiftRegion I a) (shiftRegion Y a) m ↔
      x ∈ Crude.crudeLayer .d2 I Y m := by
  rw [Crude.mem_crudeLayer_iff, Crude.mem_crudeLayer_iff, torusDist_shift, add_mem_shift]

lemma crudeLayer_shift :
    Crude.crudeLayer .d2 (shiftRegion I a) (shiftRegion Y a) m =
      shiftRegion (Crude.crudeLayer .d2 I Y m) a := by
  ext x
  have := mem_crudeLayer_shift a I Y m (x - a)
  rw [sub_add_cancel] at this
  rw [this, mem_shiftRegion]

lemma mem_nearSurfaceBonds_shift (x y : Sites .d2 L) :
    (x + a, y + a) ∈ Crude.nearSurfaceBonds .d2 L (shiftRegion I a) (shiftRegion Y a) m ↔
      (x, y) ∈ Crude.nearSurfaceBonds .d2 L I Y m := by
  simp only [Crude.nearSurfaceBonds, bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
    add_mem_shift, mem_crudeLayer_shift, adj_add]

lemma mem_boundaryBondsIn_shift (x y : Sites .d2 L) :
    (x + a, y + a) ∈ Crude.boundaryBondsIn .d2 L (shiftRegion I a) (shiftRegion Y a) ↔
      (x, y) ∈ Crude.boundaryBondsIn .d2 L I Y := by
  simp only [Crude.boundaryBondsIn, boundary, Finset.mem_filter, Finset.mem_product,
    Finset.mem_compl, add_mem_shift, adj_add]

lemma partExtCells_shift {p l : ℕ} (P : PartDraw .d2 L p l) :
    partExtCells (shiftPartDraw a P) (shiftRegion I a) = partExtCells P I := by
  ext J
  simp only [partExtCells, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [partCell_shiftPartDraw]
  constructor
  · intro h x hx
    have h1 := h (Finset.mem_image_of_mem _ hx)
    rw [Finset.mem_compl] at h1 ⊢
    exact fun hI => h1 (add_mem_shift.mpr hI)
  · intro h z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_compl]
    exact fun hI => Finset.mem_compl.mp (h hx) (add_mem_shift.mp hI)

end Geometry

/-- **Translation covariance of the near-surface energy.** -/
theorem crudeQ2D_shift {p l kc : ℕ} [NeZero p] (ς ζ R : ℝ) (hp : CellParams L p l) (h2l : 2 * l ≤ L)
    (hkL : 2 ^ kc ∣ L) {a : Sites .d2 L} (ha : a ∈ corners .d2 L (2 ^ kc))
    (P : PartDraw .d2 L p l) (I Y : Region .d2 L) (f : Wave .d2 L) :
    crudeQ2D ς ζ R kc P I Y (translateWave a f) =
      crudeQ2D ς ζ R kc (shiftPartDraw a P) (shiftRegion I a) (shiftRegion Y a) f := by
  have hS := whitneyKernel_shift hkL ha ς Iᶜ
  rw [shiftRegion_compl] at hS
  have hb := wideRadius_shift ς ζ R I a
  have hc := partCellOf_shiftPartDraw hp h2l a P
  have hext := partExtCells_shift a I P
  have h1 : crudeQ2D_i ς ζ R kc P I Y (translateWave a f) =
      crudeQ2D_i ς ζ R kc (shiftPartDraw a P) (shiftRegion I a) (shiftRegion Y a) f := by
    change (∑ X : Finset (Sites .d2 L), ∫ ω, gradInt Iᶜ (Whitney.whitneyKernel .d2 L ς kc Iᶜ)
        (wideRadius2D ς ζ R I) (Crude.nearSurfaceBonds .d2 L I Y (4 * ζ * R)) (partCellOf P)
        (partExtCells P I) (translateWave a f) X ω ∂_) =
      ∑ X : Finset (Sites .d2 L), ∫ ω, gradInt (shiftRegion I a)ᶜ
        (Whitney.whitneyKernel .d2 L ς kc (shiftRegion I a)ᶜ) (wideRadius2D ς ζ R (shiftRegion I a))
        (Crude.nearSurfaceBonds .d2 L (shiftRegion I a) (shiftRegion Y a) (4 * ζ * R))
        (partCellOf (shiftPartDraw a P)) (partExtCells (shiftPartDraw a P) (shiftRegion I a)) f X ω ∂_
    rw [hext]
    refine Fintype.sum_equiv (shiftFinset a) _ _ fun X => ?_
    refine Eq.trans ?_ ((measurePreserving_extShift (partExtCells P I) a).integral_comp' _)
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    rw [← shiftRegion_compl] at hS ⊢
    exact (gradInt_shift hS hb (mem_nearSurfaceBonds_shift a I Y (4 * ζ * R)) hc _ f X ω).symm
  have h2 : crudeQ2D_ii ς ζ R kc P I Y (translateWave a f) =
      crudeQ2D_ii ς ζ R kc (shiftPartDraw a P) (shiftRegion I a) (shiftRegion Y a) f := by
    change (∑ X : Finset (Sites .d2 L), ∑ e ∈ Crude.boundaryBondsIn .d2 L I Y,
        if e.1 ∉ X ∧ e.2 ∉ X then ∫ ω, hopInt Iᶜ (Whitney.whitneyKernel .d2 L ς kc Iᶜ)
          (wideRadius2D ς ζ R I) (partCellOf P) (partExtCells P I) (translateWave a f) X e ω ∂_
        else if e.2 ∈ X ∧ e.1 ∉ X then
          sqn (holeVec (waveToComplex (translateWave a f)) (insert e.1 X))
        else if e.1 ∈ X ∧ e.2 ∉ X then
          sqn (holeVec (waveToComplex (translateWave a f)) (insert e.2 X)) else 0) =
      ∑ X : Finset (Sites .d2 L), ∑ e ∈ Crude.boundaryBondsIn .d2 L (shiftRegion I a) (shiftRegion Y a),
        if e.1 ∉ X ∧ e.2 ∉ X then ∫ ω, hopInt (shiftRegion I a)ᶜ
          (Whitney.whitneyKernel .d2 L ς kc (shiftRegion I a)ᶜ)
          (wideRadius2D ς ζ R (shiftRegion I a)) (partCellOf (shiftPartDraw a P))
          (partExtCells (shiftPartDraw a P) (shiftRegion I a)) f X e ω ∂_
        else if e.2 ∈ X ∧ e.1 ∉ X then sqn (holeVec (waveToComplex f) (insert e.1 X))
        else if e.1 ∈ X ∧ e.2 ∉ X then sqn (holeVec (waveToComplex f) (insert e.2 X)) else 0
    rw [hext]
    refine Fintype.sum_equiv (shiftFinset a) _ _ fun X => ?_
    have hmem : ∀ x, x + a ∈ shiftFinset a X ↔ x ∈ X := fun x =>
      (mem_image_add (S := X) (a := a) (x := x + a)).trans (by rw [add_sub_cancel_right])
    have hins : ∀ x, insert (x + a) (shiftFinset a X) = (insert x X).image (· + a) := fun x =>
      (Finset.image_insert (· + a) x X).symm
    rw [sum_bonds_shift (mem_boundaryBondsIn_shift a I Y)]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [hmem, hins, sqn_holeVec_shift]
    refine if_congr Iff.rfl ?_ rfl
    refine Eq.trans ?_ ((measurePreserving_extShift (partExtCells P I) a).integral_comp' _)
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    rw [← shiftRegion_compl] at hS ⊢
    exact (hopInt_shift hS hb hc _ f X e ω).symm
  have h3 : crudeQ2D_iii ζ R I Y (translateWave a f) =
      crudeQ2D_iii ζ R (shiftRegion I a) (shiftRegion Y a) f := by
    unfold crudeQ2D_iii
    rw [occupation_shift, crudeLayer_shift]
  unfold crudeQ2D
  rw [h1, h2, h3]

end SquareTJ.Prop61Frame
