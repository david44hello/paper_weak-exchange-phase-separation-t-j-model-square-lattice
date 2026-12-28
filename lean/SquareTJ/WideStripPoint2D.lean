-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideStripAmp2D
import Mathlib

/-!
# Pointwise bound of the 2D wide-window strip by the integrands of `crudeQ2D`
(`SquareTJ.WideStripPoint2D`)

For every exterior label the strip energy of a real wave is at most the sum of the integrands
`stripTermI` and `stripTermII` of `crudeQ2D_i` and `crudeQ2D_ii`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.WideStrip2D

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.Whitney WeakExchange.Reading
open WeakExchange.CellSurface WeakExchange.Wall WeakExchange.Crude
open SquareTJ SquareTJ.Statements2D SquareTJ.SurfaceTexture SquareTJ.WideJoin2D SquareTJ.WideCells2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (holeVec mkConf holes_mkConf holeVec_eq holeVec_dummy)
open HubbardDoping.Body (allMeasure ampl cellSites)
open HubbardDoping.Spin (Cfg Label dirMeasure labelMeasure cellVec prodVec flipVec
  spinProj totSq spinA siteOp spinProj_facts dirVec dirVec_unit measurable_dirVec sqn ip)
open HubbardTexture (sq2)
open scoped BigOperators Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesWideStripPoint2D {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L]

/-- Holes and interior spins determine the interior configuration and the exterior holes. -/
lemma joinHoles_intCfg_injective (I : Region .d2 L) :
    Function.Injective (fun p : TJConf ↥I × Finset ↥Iᶜ => (joinHoles I p.1 p.2, intCfg I p.1)) := by
  rintro ⟨ζ₁, Y₁⟩ ⟨ζ₂, Y₂⟩ heq
  have hX : joinHoles I ζ₁ Y₁ = joinHoles I ζ₂ Y₂ := congrArg Prod.fst heq
  have hτ : intCfg I ζ₁ = intCfg I ζ₂ := congrArg Prod.snd heq
  have hY : Y₁ = Y₂ := by
    ext y
    rw [← mem_joinHoles_right_iff I ζ₁ y Y₁, hX, mem_joinHoles_right_iff I ζ₂ y Y₂]
  have hζ : ζ₁ = ζ₂ := by
    funext x
    have hm : x ∈ holes ζ₁ ↔ x ∈ holes ζ₂ := by
      rw [← mem_joinHoles_left_iff I ζ₁ x Y₁, hX, mem_joinHoles_left_iff I ζ₂ x Y₂]
    by_cases h1 : ζ₁ x = none
    · have h2 : ζ₂ x = none := (Finset.mem_filter.mp (hm.mp (by simp [holes, h1]))).2
      rw [h1, h2]
    · have h2 : ζ₂ x ≠ none := fun h2 => h1 (Finset.mem_filter.mp (hm.mpr (by simp [holes, h2]))).2
      obtain ⟨t₁, ht₁⟩ := Option.ne_none_iff_exists'.mp h1
      obtain ⟨t₂, ht₂⟩ := Option.ne_none_iff_exists'.mp h2
      have hval := congrFun hτ x.1
      simp only [intCfg, dite_eq_left x.2, ht₁, ht₂, Option.getD_some] at hval
      rw [ht₁, ht₂, hval]
  exact Prod.ext hζ hY

lemma pairGauge_norm_eq_one (I X : Region .d2 L) :
    ‖(pairGauge (stdSign (Sites .d2 L)) (regionGlueSign I) X : ℂ)‖ = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hsq := pairGauge_sq (stdSign (Sites .d2 L)) (regionGlueSign I) X
  nlinarith [sq_abs (pairGauge (stdSign (Sites .d2 L)) (regionGlueSign I) X),
    abs_nonneg (pairGauge (stdSign (Sites .d2 L)) (regionGlueSign I) X)]

/-! ### Integrands -/

section Integrands

variable {p l : ℕ} [NeZero p]

/-- Smoothed direction field of one exterior label at fixed holes and interior spins. -/
def stripField (ς ζ R : ℝ) (kc : ℕ) (P : PartDraw .d2 L p l) (I : Region .d2 L) (f : Wave .d2 L)
    (ω' : Wall.ExtLabel (Sites .d2 L) (partExtCells P I)) (Yhat : Finset (Sites .d2 L))
    (τ : Cfg (Sites .d2 L)) : Sites .d2 L → SpinorVec ℂ :=
  directionG textureCutoff Iᶜ (whitneyKernel .d2 L ς kc Iᶜ)
    (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω'))
    (embedConjSpinor (extCellSpinor P I ω') (fun x => partExtHoleAmp P I f ω' Yhat x τ))

/-- Near-surface gradient at fixed holes and interior spins. -/
def stripGrad (ς ζ R : ℝ) (kc : ℕ) (P : PartDraw .d2 L p l) (I : Region .d2 L) (f : Wave .d2 L)
    (ω' : Wall.ExtLabel (Sites .d2 L) (partExtCells P I))
    (q : Finset (Sites .d2 L) × Cfg (Sites .d2 L)) : ℝ :=
  ∑ e ∈ nearSurfaceBonds .d2 L I Finset.univ (4 * ζ * R),
    ‖stripField ς ζ R kc P I f ω' q.1 q.2 e.1 - stripField ς ζ R kc P I f ω' q.1 q.2 e.2‖ ^ 2

/-- Integrand of `crudeQ2D_i`, summed over the hole sets. -/
def stripTermI (ς ζ R : ℝ) (kc : ℕ) (P : PartDraw .d2 L p l) (I : Region .d2 L) (f : Wave .d2 L)
    (ω' : Wall.ExtLabel (Sites .d2 L) (partExtCells P I)) : ℝ :=
  ∑ Yhat : Finset (Sites .d2 L), ∑ τ : Cfg (Sites .d2 L), stripGrad ς ζ R kc P I f ω' (Yhat, τ)

/-- Unit spinor field of the wide window on the exterior. -/
def stripSpin (ς ζ R : ℝ) (P : PartDraw .d2 L p l) (I : Region .d2 L)
    (ω' : Wall.ExtLabel (Sites .d2 L) (partExtCells P I)) (z : Sites .d2 L) : Spinor :=
  canonicalDirSpinor (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω') z)

/-- Hop through one surface bond when both ends are free. -/
def stripHop (ς ζ R : ℝ) (kc : ℕ) (P : PartDraw .d2 L p l) (I : Region .d2 L) (f : Wave .d2 L)
    (ω' : Wall.ExtLabel (Sites .d2 L) (partExtCells P I)) (e : Sites .d2 L × Sites .d2 L)
    (q : Finset (Sites .d2 L) × Cfg (Sites .d2 L)) : ℝ :=
  ‖wideTextureT textureCutoff Iᶜ ς kc (wideRadius2D ς ζ R I) (extCellSpinor P I ω')
      (stripSpin ς ζ R P I ω') (fun z => partExtHoleAmp P I f ω' q.1 z q.2) e.2 -
    Wall.tensorSpinAt e.1 (stripSpin ς ζ R P I ω' e.2) (partExtHoleAmp P I f ω' q.1 e.1) q.2‖ ^ 2

/-- Label amplitude of a hole set. -/
def stripAmpl (P : PartDraw .d2 L p l) (I : Region .d2 L) (f : Wave .d2 L)
    (ω' : Wall.ExtLabel (Sites .d2 L) (partExtCells P I)) (X : Finset (Sites .d2 L)) :
    Cfg (Sites .d2 L) → ℂ :=
  Wall.partAmpl (partCellOf P) (partExtCells P I) X ω' (holeVec (waveToComplex f) X)

/-- One bond of the integrand of `crudeQ2D_ii` at fixed holes. -/
def stripBond (ς ζ R : ℝ) (kc : ℕ) (P : PartDraw .d2 L p l) (I : Region .d2 L) (f : Wave .d2 L)
    (ω' : Wall.ExtLabel (Sites .d2 L) (partExtCells P I)) (e : Sites .d2 L × Sites .d2 L)
    (Yhat : Finset (Sites .d2 L)) : ℝ :=
  if e.1 ∉ Yhat ∧ e.2 ∉ Yhat then ∑ τ : Cfg (Sites .d2 L), stripHop ς ζ R kc P I f ω' e (Yhat, τ)
  else if e.2 ∈ Yhat ∧ e.1 ∉ Yhat then sqn (stripAmpl P I f ω' (insert e.1 Yhat))
  else if e.1 ∈ Yhat ∧ e.2 ∉ Yhat then sqn (stripAmpl P I f ω' (insert e.2 Yhat))
  else 0

/-- Integrand of `crudeQ2D_ii`, summed over the hole sets. -/
def stripTermII (ς ζ R : ℝ) (kc : ℕ) (P : PartDraw .d2 L p l) (I : Region .d2 L) (f : Wave .d2 L)
    (ω' : Wall.ExtLabel (Sites .d2 L) (partExtCells P I)) : ℝ :=
  ∑ Yhat : Finset (Sites .d2 L), ∑ e ∈ boundaryBondsIn .d2 L I Finset.univ,
    stripBond ς ζ R kc P I f ω' e Yhat

end Integrands

/-! ### The near-surface gradient -/

section Gradient

variable {p l : ℕ} [NeZero p] (hp : CellParams L p l) (h2l : 2 * l ≤ L) (P : PartDraw .d2 L p l)
  {I : Region .d2 L} (hI_ne : I.Nonempty)
  (hI_cells : ∀ J : CellIndex .d2 p, partCell P J ⊆ I ∨ partCell P J ⊆ Iᶜ)

omit [NeZero L] in
lemma directionG_smul (ϑ : ℝ → ℝ) (E : Region .d2 L) (S : Sites .d2 L → Sites .d2 L → ℝ)
    (N : Sites .d2 L → BlochDir) (c : ℂ) {u v : Sites .d2 L → SpinorVec ℂ}
    (huv : ∀ x ∈ E, u x = c • v x) (z : Sites .d2 L) :
    directionG ϑ E S N u z = c • directionG ϑ E S N v z := by
  have havg : avgOp E S u z = c • avgOp E S v z := by
    unfold avgOp
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [huv y hy, smul_comm]
  unfold directionG
  rw [havg]
  ext j
  simp only [matActSpinor_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Unimodular factor between the Fock and the one-hole description of the exterior. -/
def stripPhase (I : Region .d2 L) (a : TJConf ↥I) (Y : Finset ↥Iᶜ) : ℂ :=
  ((-1 : ℂ) ^ (holes a).card) *
    (pairGauge (stdSign (Sites .d2 L)) (regionGlueSign I) (joinHoles I a Y) : ℂ)

lemma stripPhase_norm (I : Region .d2 L) (a : TJConf ↥I) (Y : Finset ↥Iᶜ) :
    ‖stripPhase I a Y‖ = 1 := by
  unfold stripPhase
  rw [norm_mul, pairGauge_norm_eq_one, norm_pow, norm_neg, norm_one, one_pow, one_mul]

lemma wideWeightedG_fock_eq (ς ζ R : ℝ) (kc : ℕ) (f : Wave .d2 L)
    (ω : ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family → Label ↥Iᶜ)
    (a : TJConf ↥I) (Y : Finset ↥Iᶜ) (z : Sites .d2 L) :
    wideWeightedG Iᶜ ς kc (wideRadius2D ς ζ R I)
        (labelSpinor Iᶜ (exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).index ω) (fun _ => 1)
        (partialLabelFock I (exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).index ω
          (realWaveLift f) () a) Y z =
      stripPhase I a Y •
        (stripField ς ζ R kc P I f (liftExtLabel hp h2l P hI_ne hI_cells ω) (joinHoles I a Y)
          (intCfg I a) z).ofLp := by
  unfold wideWeightedG stripField
  rw [labelSpinor_eq_extCellSpinor hp h2l P hI_ne hI_cells ω, Complex.ofReal_one, one_smul]
  rw [directionG_smul textureCutoff Iᶜ _ _ (stripPhase I a Y)
    (v := embedConjSpinor (extCellSpinor P I (liftExtLabel hp h2l P hI_ne hI_cells ω))
      (fun x => partExtHoleAmp P I f (liftExtLabel hp h2l P hI_ne hI_cells ω)
        (joinHoles I a Y) x (intCfg I a))) ?_ z]
  · rfl
  · intro x hx
    have hann := annihilate_partialLabelFock_eq_partExtHoleAmp hp h2l P hI_ne hI_cells ω f a ⟨x, hx⟩ Y
    ext j
    simp only [embedConjSpinor, embedSpinor, extendAmp, dite_eq_left hx, PiLp.smul_apply,
      smul_eq_mul]
    dsimp only at hann
    rw [hann]
    unfold stripPhase
    ring

lemma strip_grad_match (ς ζ R : ℝ) (kc : ℕ) (f : Wave .d2 L)
    (ω : ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family → Label ↥Iᶜ)
    (a : TJConf ↥I) (Y : Finset ↥Iᶜ) (e : Sites .d2 L × Sites .d2 L) :
    sq2 (wideWeightedG Iᶜ ς kc (wideRadius2D ς ζ R I)
          (labelSpinor Iᶜ (exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).index ω) (fun _ => 1)
          (partialLabelFock I (exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).index ω
            (realWaveLift f) () a) Y e.2 -
        wideWeightedG Iᶜ ς kc (wideRadius2D ς ζ R I)
          (labelSpinor Iᶜ (exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).index ω) (fun _ => 1)
          (partialLabelFock I (exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).index ω
            (realWaveLift f) () a) Y e.1) =
      ‖stripField ς ζ R kc P I f (liftExtLabel hp h2l P hI_ne hI_cells ω) (joinHoles I a Y)
          (intCfg I a) e.1 -
        stripField ς ζ R kc P I f (liftExtLabel hp h2l P hI_ne hI_cells ω) (joinHoles I a Y)
          (intCfg I a) e.2‖ ^ 2 := by
  rw [wideWeightedG_fock_eq, wideWeightedG_fock_eq, ← smul_sub, sq2_smul, stripPhase_norm,
    one_pow, one_mul, norm_sub_rev, PiLp.norm_sq_eq_of_L2]
  rfl

/-- The gradient part of the strip is at most the integrand of `crudeQ2D_i`. -/
theorem strip_gradient_le (ς ζ R : ℝ) (kc : ℕ) (f : Wave .d2 L)
    (ω : ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family → Label ↥Iᶜ) :
    (∑ e ∈ nearSurfaceBonds .d2 L I Finset.univ (4 * ζ * R),
        wideExteriorPair I ς kc (wideRadius2D ς ζ R I)
          (labelSpinor Iᶜ (exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).index ω) (fun _ => 1)
          (partialLabelFock I (exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).index ω
            (realWaveLift f)) e.1 e.2) ≤
      stripTermI ς ζ R kc P I f (liftExtLabel hp h2l P hI_ne hI_cells ω) := by
  have hstep : (∑ e ∈ nearSurfaceBonds .d2 L I Finset.univ (4 * ζ * R),
        wideExteriorPair I ς kc (wideRadius2D ς ζ R I)
          (labelSpinor Iᶜ (exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).index ω) (fun _ => 1)
          (partialLabelFock I (exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).index ω
            (realWaveLift f)) e.1 e.2) =
      ∑ q : TJConf ↥I × Finset ↥Iᶜ,
        stripGrad ς ζ R kc P I f (liftExtLabel hp h2l P hI_ne hI_cells ω)
          (joinHoles I q.1 q.2, intCfg I q.1) := by
    have hpair : ∀ e : Sites .d2 L × Sites .d2 L,
        wideExteriorPair I ς kc (wideRadius2D ς ζ R I)
          (labelSpinor Iᶜ (exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).index ω) (fun _ => 1)
          (partialLabelFock I (exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).index ω
            (realWaveLift f)) e.1 e.2 =
        ∑ q : TJConf ↥I × Finset ↥Iᶜ,
          ‖stripField ς ζ R kc P I f (liftExtLabel hp h2l P hI_ne hI_cells ω) (joinHoles I q.1 q.2)
              (intCfg I q.1) e.1 -
            stripField ς ζ R kc P I f (liftExtLabel hp h2l P hI_ne hI_cells ω) (joinHoles I q.1 q.2)
              (intCfg I q.1) e.2‖ ^ 2 := fun e => by
      unfold wideExteriorPair
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine (Fintype.sum_unique (ι := Unit) _).trans ?_
      exact Finset.sum_congr rfl fun Y _ => strip_grad_match hp h2l P hI_ne hI_cells ς ζ R kc f ω a Y e
    rw [Finset.sum_congr rfl fun e _ => hpair e, Finset.sum_comm]
    rfl
  rw [hstep]
  unfold stripTermI
  rw [← Fintype.sum_prod_type',
    ← Finset.sum_image (f := stripGrad ς ζ R kc P I f (liftExtLabel hp h2l P hI_ne hI_cells ω))
      (g := fun q : TJConf ↥I × Finset ↥Iᶜ => (joinHoles I q.1 q.2, intCfg I q.1))
      (fun q₁ _ q₂ _ heq => joinHoles_intCfg_injective I heq)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

end Gradient

/-! ### The surface bonds -/

section SurfaceBonds

/-- Splitting of one vacancy term by the occupation of the exterior end of the bond. -/
lemma crossSquares_split {B E : Type} [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E]
    (v : Spinor) (t : ℂ) (x : B) (y : E) (u : TJConf B → Fock E) (a : TJConf B) :
    crossSquares v t x y u a + ‖annihilate y (u a)‖ ^ 2 =
      (∑ Y : Finset E, if y ∈ Y then 0 else ∑ s : Fin 2,
        ‖((-1 : ℂ) ^ ((holes a).erase x).card) *
            (t * annihilate y (u (Function.update a x (some s))) Y) -
          v s * ((jwSign x ((holes a).erase x) : ℂ) * u a Y)‖ ^ 2) +
      (∑ Y : Finset E, if y ∈ Y then ‖u a Y‖ ^ 2 else 0) +
      (∑ Y : Finset E, if y ∈ Y then 0 else ‖annihilate y (u a) Y‖ ^ 2) := by
  unfold crossSquares
  rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Y _ => ?_
  by_cases hy : y ∈ Y
  · simp [hy, annihilate_apply]
  · simp [hy]

variable {p l : ℕ} [NeZero p] (hp : CellParams L p l) (h2l : 2 * l ≤ L) (P : PartDraw .d2 L p l)
  {I : Region .d2 L} (hI_ne : I.Nonempty)
  (hI_cells : ∀ J : CellIndex .d2 p, partCell P J ⊆ I ∨ partCell P J ⊆ Iᶜ)

/-- At a surface bond the transfer operator is multiplication by the attenuated weight. -/
lemma wideTextureT_boundary {ς : ℝ} (hς : 0 < ς) (hς1 : ς < 1) (kc : ℕ)
    (b' : Sites .d2 L → ℝ) (χ : Sites .d2 L → Spinor) {e : Sites .d2 L × Sites .d2 L}
    (he : e ∈ boundary .d2 L I) (h1 : e.1 ∈ I) (h2 : e.2 ∈ Iᶜ) (g : Sites .d2 L → ℂ) :
    wideTextureT textureCutoff Iᶜ ς kc b' χ (fun z => canonicalDirSpinor (wideBlochDir Iᶜ b' χ z))
        g e.2 = wideBoundaryMult Iᶜ b' χ e.2 * g e.2 := by
  have hid : IsIdentityAt Iᶜ (whitneyKernel .d2 L ς kc Iᶜ) e.2 := by
    have hb := boundary_strip hς hς1 he
    exact WeakExchange.whitney_identity_at hς (by rw [compl_compl]; exact ⟨e.1, h1⟩) h2
      (by rw [compl_compl]; exact (Finset.mem_filter.mp hb).2)
  change wideTextureT textureCutoff Iᶜ ς kc b' χ (wideSpin Iᶜ b' χ) g (⟨e.2, h2⟩ : ↥Iᶜ).1 = _
  rw [← wideTextureRows_apply (X := Iᶜ) (E := Iᶜ) ς kc b' χ g ⟨e.2, h2⟩]
  unfold Matrix.mulVec dotProduct
  rw [Finset.sum_eq_single ⟨e.2, h2⟩]
  · beta_reduce
    rw [wideTextureRows_delta (x := ⟨e.2, h2⟩) b' χ hid ⟨e.2, h2⟩, ite_eq_left rfl]
  · intro z _ hne
    beta_reduce
    rw [wideTextureRows_delta (x := ⟨e.2, h2⟩) b' χ hid z,
      ite_eq_right (fun heq => hne (Subtype.ext heq)), zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

omit [NeZero L] in
lemma holes_update_some (a : TJConf ↥I) (x : ↥I) (s : Fin 2) :
    holes (Function.update a x (some s)) = (holes a).erase x := by
  ext z
  simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  by_cases hz : z = x
  · subst hz; simp
  · simp [hz]

/-- One free hop through the surface, in the Fock and in the one-hole description. -/
lemma strip_hop_match {ς : ℝ} (hς : 0 < ς) (hς1 : ς < 1) (ζ R : ℝ) (kc : ℕ) (f : Wave .d2 L)
    (ω : ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family → Label ↥Iᶜ)
    {e : Sites .d2 L × Sites .d2 L} (he : e ∈ boundary .d2 L I) (h1 : e.1 ∈ I) (h2 : e.2 ∈ Iᶜ)
    (a : TJConf ↥I) (ha : a ⟨e.1, h1⟩ = none) (Y : Finset ↥Iᶜ) (s : Fin 2) :
    ‖((-1 : ℂ) ^ ((holes a).erase ⟨e.1, h1⟩).card) *
        (wideBoundaryMult Iᶜ (wideRadius2D ς ζ R I)
            (extCellSpinor P I (liftExtLabel hp h2l P hI_ne hI_cells ω)) e.2 *
          annihilate ⟨e.2, h2⟩
            (partialLabelFock I (exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).index ω
              (realWaveLift f) () (Function.update a ⟨e.1, h1⟩ (some s))) Y) -
      stripSpin ς ζ R P I (liftExtLabel hp h2l P hI_ne hI_cells ω) e.2 s *
        ((jwSign ⟨e.1, h1⟩ ((holes a).erase ⟨e.1, h1⟩) : ℂ) *
          partialLabelFock I (exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).index ω
            (realWaveLift f) () a Y)‖ ^ 2 =
      stripHop ς ζ R kc P I f (liftExtLabel hp h2l P hI_ne hI_cells ω) e
        (joinHoles I (Function.update a ⟨e.1, h1⟩ (some s)) Y,
          intCfg I (Function.update a ⟨e.1, h1⟩ (some s))) := by
  have hann := annihilate_partialLabelFock_eq_partExtHoleAmp hp h2l P hI_ne hI_cells ω f
    (Function.update a ⟨e.1, h1⟩ (some s)) ⟨e.2, h2⟩ Y
  have hint := interior_partialLabelFock_eq_partExtHoleAmp hp h2l P hI_ne hI_cells ω f a
    ⟨e.1, h1⟩ ha Y
  dsimp only at hann hint
  have hjoin : Tensor.joinS (regionEquiv I) ((holes a).erase ⟨e.1, h1⟩) Y =
      joinHoles I (Function.update a ⟨e.1, h1⟩ (some s)) Y := by
    unfold joinHoles; rw [holes_update_some]
  rw [hjoin] at hint
  rw [holes_update_some] at hann
  have hτ : Function.update (intCfg I (Function.update a ⟨e.1, h1⟩ (some s))) e.1 0 =
      intCfg I a := by
    funext z
    by_cases hze : z = e.1
    · subst hze; simp [intCfg, h1, ha]
    · have hzx : ∀ hz : z ∈ I, (⟨z, hz⟩ : ↥I) ≠ ⟨e.1, h1⟩ :=
        fun hz h => hze (congrArg Subtype.val h)
      by_cases hzI : z ∈ I
      · simp [intCfg, hzI, hze, hzx hzI]
      · simp [intCfg, hzI, hze]
  have hτs : intCfg I (Function.update a ⟨e.1, h1⟩ (some s)) e.1 = s := by simp [intCfg, h1]
  have hneg : ((-1 : ℂ) ^ ((holes a).erase ⟨e.1, h1⟩).card) *
      ((-1 : ℂ) ^ ((holes a).erase ⟨e.1, h1⟩).card) = 1 := by
    rw [← mul_pow]; simp
  have hT := wideTextureT_boundary (I := I) hς hς1 kc (wideRadius2D ς ζ R I)
    (extCellSpinor P I (liftExtLabel hp h2l P hI_ne hI_cells ω)) he h1 h2
    (fun z => partExtHoleAmp P I f (liftExtLabel hp h2l P hI_ne hI_cells ω)
      (joinHoles I (Function.update a ⟨e.1, h1⟩ (some s)) Y) z
      (intCfg I (Function.update a ⟨e.1, h1⟩ (some s))))
  unfold stripHop
  dsimp only
  rw [show stripSpin ς ζ R P I (liftExtLabel hp h2l P hI_ne hI_cells ω) =
    fun z => canonicalDirSpinor (wideBlochDir Iᶜ (wideRadius2D ς ζ R I)
      (extCellSpinor P I (liftExtLabel hp h2l P hI_ne hI_cells ω)) z) from rfl, hT]
  unfold Wall.tensorSpinAt
  rw [hτs, hτ, hann, hint]
  have key : ∀ (σ m g A v B : ℂ), σ * σ = 1 → ‖g‖ = 1 →
      ‖σ * (m * (σ * g * A)) - v * (g * B)‖ ^ 2 = ‖m * A - v * B‖ ^ 2 := by
    intro σ m g A v B hσ hg
    rw [show σ * (m * (σ * g * A)) - v * (g * B) = g * (m * A - v * B) by
      linear_combination (m * g * A) * hσ, norm_mul, hg, one_mul]
  exact key _ _ _ _ _ _ hneg (pairGauge_norm_eq_one I _)

omit [NeZero L] in
/-- A nonnegative sum along an injection into pairs of admissible holes and spins. -/
lemma sum_injection_le {κ : Type} (dom : Finset κ)
    (m : κ → Finset (Sites .d2 L) × Cfg (Sites .d2 L)) (hm : Set.InjOn m dom)
    (good : Finset (Sites .d2 L) → Prop) [DecidablePred good] (hgood : ∀ k ∈ dom, good (m k).1)
    [Fintype (Sites .d2 L)]
    (h : Finset (Sites .d2 L) × Cfg (Sites .d2 L) → ℝ) (hnn : ∀ q, 0 ≤ h q) :
    ∑ k ∈ dom, h (m k) ≤
      ∑ Yhat : Finset (Sites .d2 L), if good Yhat then ∑ τ : Cfg (Sites .d2 L), h (Yhat, τ) else 0 := by
  rw [← Finset.sum_image (f := h) (g := m) hm, ← Finset.sum_filter, ← Finset.sum_product]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun q _ _ => hnn q
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq
  exact Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood k hk⟩, Finset.mem_univ _⟩

/-- Both ends of the bond are free. -/
lemma strip_free_le (ς ζ R : ℝ) (kc : ℕ) (f : Wave .d2 L)
    (ω : ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family → Label ↥Iᶜ)
    {e : Sites .d2 L × Sites .d2 L} (h1 : e.1 ∈ I) (h2 : e.2 ∈ Iᶜ) :
    (∑ a : TJConf ↥I, if a ⟨e.1, h1⟩ = none then
      ∑ Y : Finset ↥Iᶜ, if (⟨e.2, h2⟩ : ↥Iᶜ) ∈ Y then 0 else ∑ s : Fin 2,
        stripHop ς ζ R kc P I f (liftExtLabel hp h2l P hI_ne hI_cells ω) e
          (joinHoles I (Function.update a ⟨e.1, h1⟩ (some s)) Y,
            intCfg I (Function.update a ⟨e.1, h1⟩ (some s))) else 0) ≤
      ∑ Yhat : Finset (Sites .d2 L), if e.1 ∉ Yhat ∧ e.2 ∉ Yhat then
        ∑ τ : Cfg (Sites .d2 L),
          stripHop ς ζ R kc P I f (liftExtLabel hp h2l P hI_ne hI_cells ω) e (Yhat, τ) else 0 := by
  let dom := (Finset.univ.filter fun a : TJConf ↥I => a ⟨e.1, h1⟩ = none) ×ˢ
    (Finset.univ.filter fun Y : Finset ↥Iᶜ => (⟨e.2, h2⟩ : ↥Iᶜ) ∉ Y) ×ˢ (Finset.univ : Finset (Fin 2))
  let m : TJConf ↥I × Finset ↥Iᶜ × Fin 2 → Finset (Sites .d2 L) × Cfg (Sites .d2 L) :=
    fun k => (joinHoles I (Function.update k.1 ⟨e.1, h1⟩ (some k.2.2)) k.2.1,
      intCfg I (Function.update k.1 ⟨e.1, h1⟩ (some k.2.2)))
  have hinj : Set.InjOn m dom := by
    intro k₁ hk₁ k₂ hk₂ heq
    have ha₁ : k₁.1 ⟨e.1, h1⟩ = none := (Finset.mem_filter.mp (Finset.mem_product.mp hk₁).1).2
    have ha₂ : k₂.1 ⟨e.1, h1⟩ = none := (Finset.mem_filter.mp (Finset.mem_product.mp hk₂).1).2
    have hpair := joinHoles_intCfg_injective I (a₁ := (Function.update k₁.1 ⟨e.1, h1⟩ (some k₁.2.2), k₁.2.1))
      (a₂ := (Function.update k₂.1 ⟨e.1, h1⟩ (some k₂.2.2), k₂.2.1)) heq
    have hupd := congrArg Prod.fst hpair
    have hY : k₁.2.1 = k₂.2.1 := congrArg Prod.snd hpair
    dsimp only at hupd
    have hs : k₁.2.2 = k₂.2.2 := by simpa using congrFun hupd ⟨e.1, h1⟩
    have ha : k₁.1 = k₂.1 := by
      funext z
      by_cases hz : z = ⟨e.1, h1⟩
      · subst hz; rw [ha₁, ha₂]
      · simpa [hz] using congrFun hupd z
    exact Prod.ext ha (Prod.ext hY hs)
  have hgood : ∀ k ∈ dom, e.1 ∉ (m k).1 ∧ e.2 ∉ (m k).1 := by
    intro k hk
    have hy : (⟨e.2, h2⟩ : ↥Iᶜ) ∉ k.2.1 :=
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hk).2).1).2
    refine ⟨fun h => ?_, fun h => hy ((mem_joinHoles_right_iff I _ ⟨e.2, h2⟩ _).mp h)⟩
    have := (mem_joinHoles_left_iff I _ ⟨e.1, h1⟩ _).mp h
    simp [holes] at this
  refine le_trans (le_of_eq ?_) (sum_injection_le dom m hinj (fun Yhat => e.1 ∉ Yhat ∧ e.2 ∉ Yhat)
    hgood (stripHop ς ζ R kc P I f (liftExtLabel hp h2l P hI_ne hI_cells ω) e) fun _ => sq_nonneg _)
  rw [Finset.sum_product, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · rw [Finset.sum_product, Finset.sum_filter]
    refine Finset.sum_congr rfl fun Y _ => ?_
    by_cases hy : (⟨e.2, h2⟩ : ↥Iᶜ) ∈ Y
    · simp [hy]
    · simp only [hy, not_false_eq_true, ↓reduceIte]
      rfl
  · rfl

/-- The exterior end is a hole. -/
lemma strip_exterior_hole_le (f : Wave .d2 L)
    (ω : ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family → Label ↥Iᶜ)
    {e : Sites .d2 L × Sites .d2 L} (h1 : e.1 ∈ I) (h2 : e.2 ∈ Iᶜ) :
    (∑ a : TJConf ↥I, if a ⟨e.1, h1⟩ = none then
      ∑ Y : Finset ↥Iᶜ, if (⟨e.2, h2⟩ : ↥Iᶜ) ∈ Y then
        ‖partialLabelFock I (exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).index ω
          (realWaveLift f) () a Y‖ ^ 2 else 0 else 0) ≤
      ∑ Yhat : Finset (Sites .d2 L), if e.2 ∈ Yhat ∧ e.1 ∉ Yhat then
        sqn (stripAmpl P I f (liftExtLabel hp h2l P hI_ne hI_cells ω) (insert e.1 Yhat)) else 0 := by
  let dom := (Finset.univ.filter fun a : TJConf ↥I => a ⟨e.1, h1⟩ = none) ×ˢ
    (Finset.univ.filter fun Y : Finset ↥Iᶜ => (⟨e.2, h2⟩ : ↥Iᶜ) ∈ Y)
  let m : TJConf ↥I × Finset ↥Iᶜ → Finset (Sites .d2 L) × Cfg (Sites .d2 L) :=
    fun k => ((joinHoles I k.1 k.2).erase e.1, intCfg I k.1)
  have hmem : ∀ k ∈ dom, e.1 ∈ joinHoles I k.1 k.2 := fun k hk =>
    (mem_joinHoles_left_iff I k.1 ⟨e.1, h1⟩ k.2).mpr
      (by simpa [holes] using (Finset.mem_filter.mp (Finset.mem_product.mp hk).1).2)
  have hinj : Set.InjOn m dom := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hX : joinHoles I k₁.1 k₁.2 = joinHoles I k₂.1 k₂.2 := by
      rw [← Finset.insert_erase (hmem k₁ hk₁), ← Finset.insert_erase (hmem k₂ hk₂)]
      exact congrArg (insert e.1) (congrArg Prod.fst heq)
    have hc : intCfg I k₁.1 = intCfg I k₂.1 := congrArg Prod.snd heq
    exact joinHoles_intCfg_injective I (Prod.ext hX hc)
  have hne : e.2 ≠ e.1 := fun h => Finset.mem_compl.mp h2 (h ▸ h1)
  have hgood : ∀ k ∈ dom, e.2 ∈ (m k).1 ∧ e.1 ∉ (m k).1 := fun k hk =>
    ⟨Finset.mem_erase.mpr ⟨hne, (mem_joinHoles_right_iff I k.1 ⟨e.2, h2⟩ k.2).mpr
      (Finset.mem_filter.mp (Finset.mem_product.mp hk).2).2⟩, Finset.notMem_erase _ _⟩
  refine le_trans (le_of_eq ?_) (sum_injection_le dom m hinj (fun Yhat => e.2 ∈ Yhat ∧ e.1 ∉ Yhat)
    hgood (fun q => ‖stripAmpl P I f (liftExtLabel hp h2l P hI_ne hI_cells ω) (insert e.1 q.1) q.2‖ ^ 2)
    fun _ => sq_nonneg _)
  rw [Finset.sum_product, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with ha
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun Y _ => ?_
    split_ifs with hy
    · have he1 : e.1 ∈ joinHoles I a Y :=
        (mem_joinHoles_left_iff I a ⟨e.1, h1⟩ Y).mpr (by simp [holes, ha])
      rw [partialLabelFock_eq_partAmpl hp h2l P hI_ne hI_cells ω f a Y, norm_mul,
        pairGauge_norm_eq_one, one_mul]
      simp only [m, stripAmpl, Finset.insert_erase he1]
    · rfl
  · rfl

/-- The interior end is a hole and the exterior end is annihilated. -/
lemma strip_interior_hole_le (f : Wave .d2 L)
    (ω : ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family → Label ↥Iᶜ)
    {e : Sites .d2 L × Sites .d2 L} (h1 : e.1 ∈ I) (h2 : e.2 ∈ Iᶜ) :
    (∑ a : TJConf ↥I, if a ⟨e.1, h1⟩ = none then
      ∑ Y : Finset ↥Iᶜ, if (⟨e.2, h2⟩ : ↥Iᶜ) ∈ Y then 0 else
        ‖annihilate ⟨e.2, h2⟩
          (partialLabelFock I (exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).index ω
            (realWaveLift f) () a) Y‖ ^ 2 else 0) ≤
      ∑ Yhat : Finset (Sites .d2 L), if e.1 ∈ Yhat ∧ e.2 ∉ Yhat then
        sqn (stripAmpl P I f (liftExtLabel hp h2l P hI_ne hI_cells ω) (insert e.2 Yhat)) else 0 := by
  let dom := (Finset.univ.filter fun a : TJConf ↥I => a ⟨e.1, h1⟩ = none) ×ˢ
    (Finset.univ.filter fun Y : Finset ↥Iᶜ => (⟨e.2, h2⟩ : ↥Iᶜ) ∉ Y)
  let m : TJConf ↥I × Finset ↥Iᶜ → Finset (Sites .d2 L) × Cfg (Sites .d2 L) :=
    fun k => (joinHoles I k.1 k.2, intCfg I k.1)
  have hgood : ∀ k ∈ dom, e.1 ∈ (m k).1 ∧ e.2 ∉ (m k).1 := fun k hk =>
    ⟨(mem_joinHoles_left_iff I k.1 ⟨e.1, h1⟩ k.2).mpr
      (by simpa [holes] using (Finset.mem_filter.mp (Finset.mem_product.mp hk).1).2),
      fun h => (Finset.mem_filter.mp (Finset.mem_product.mp hk).2).2
        ((mem_joinHoles_right_iff I k.1 ⟨e.2, h2⟩ k.2).mp h)⟩
  refine le_trans (le_of_eq ?_) (sum_injection_le dom m
    (fun _ _ _ _ heq => joinHoles_intCfg_injective I heq) (fun Yhat => e.1 ∈ Yhat ∧ e.2 ∉ Yhat)
    hgood (fun q => ‖stripAmpl P I f (liftExtLabel hp h2l P hI_ne hI_cells ω) (insert e.2 q.1) q.2‖ ^ 2)
    fun _ => sq_nonneg _)
  rw [Finset.sum_product, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with ha
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun Y _ => ?_
    by_cases hy : (⟨e.2, h2⟩ : ↥Iᶜ) ∈ Y
    · simp [hy]
    · have hj : ‖(jwSign (⟨e.2, h2⟩ : ↥Iᶜ) Y : ℂ)‖ = 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have hsq := jwSign_mul_self (⟨e.2, h2⟩ : ↥Iᶜ) Y
        nlinarith [sq_abs (jwSign (⟨e.2, h2⟩ : ↥Iᶜ) Y), abs_nonneg (jwSign (⟨e.2, h2⟩ : ↥Iᶜ) Y)]
      simp only [hy, not_false_eq_true, ↓reduceIte, annihilate_apply]
      rw [partialLabelFock_eq_partAmpl hp h2l P hI_ne hI_cells ω f a (insert ⟨e.2, h2⟩ Y),
        joinHoles_insert_right, norm_mul, norm_mul, hj, pairGauge_norm_eq_one, one_mul, one_mul]
      rfl
  · rfl

/-- One surface bond of the strip is at most one bond of the integrand of `crudeQ2D_ii`. -/
lemma strip_bond_le {ς : ℝ} (hς : 0 < ς) (hς1 : ς < 1) (ζ R : ℝ) (kc : ℕ) (f : Wave .d2 L)
    (ω : ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family → Label ↥Iᶜ)
    {e : Sites .d2 L × Sites .d2 L} (he : e ∈ boundary .d2 L I) (h1 : e.1 ∈ I) (h2 : e.2 ∈ Iᶜ) :
    crossCost (stripSpin ς ζ R P I (liftExtLabel hp h2l P hI_ne hI_cells ω) e.2)
        (wideBoundaryMult Iᶜ (wideRadius2D ς ζ R I)
          (extCellSpinor P I (liftExtLabel hp h2l P hI_ne hI_cells ω)) e.2)
        ⟨e.1, h1⟩ ⟨e.2, h2⟩
        (partialLabelFock I (exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).index ω
          (realWaveLift f) ()) ≤
      ∑ Yhat : Finset (Sites .d2 L),
        stripBond ς ζ R kc P I f (liftExtLabel hp h2l P hI_ne hI_cells ω) e Yhat := by
  have hχ : ∀ z, sq2 (extCellSpinor P I (liftExtLabel hp h2l P hI_ne hI_cells ω) z) = 1 := fun z => by
    unfold extCellSpinor
    split_ifs
    · exact (sq2_eq_one_iff_ip _).mpr (dirVec_unit _)
    · simp [sq2, Fin.sum_univ_two]
  refine (crossCost_le _ (canonicalDirSpinor_unit _)
    (wideBoundaryMult_norm_le_one Iᶜ (wideRadius2D ς ζ R I) hχ e.2) _ _ _).trans ?_
  have hbond : ∀ Yhat : Finset (Sites .d2 L),
      stripBond ς ζ R kc P I f (liftExtLabel hp h2l P hI_ne hI_cells ω) e Yhat =
        (if e.1 ∉ Yhat ∧ e.2 ∉ Yhat then ∑ τ : Cfg (Sites .d2 L),
          stripHop ς ζ R kc P I f (liftExtLabel hp h2l P hI_ne hI_cells ω) e (Yhat, τ) else 0) +
        (if e.2 ∈ Yhat ∧ e.1 ∉ Yhat then
          sqn (stripAmpl P I f (liftExtLabel hp h2l P hI_ne hI_cells ω) (insert e.1 Yhat)) else 0) +
        (if e.1 ∈ Yhat ∧ e.2 ∉ Yhat then
          sqn (stripAmpl P I f (liftExtLabel hp h2l P hI_ne hI_cells ω) (insert e.2 Yhat)) else 0) := by
    intro Yhat
    unfold stripBond
    by_cases hm1 : e.1 ∈ Yhat <;> by_cases hm2 : e.2 ∈ Yhat <;> simp [hm1, hm2]
  rw [Finset.sum_congr rfl fun Yhat _ => hbond Yhat, Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add
    (strip_free_le hp h2l P hI_ne hI_cells ς ζ R kc f ω h1 h2)
    (strip_exterior_hole_le hp h2l P hI_ne hI_cells f ω h1 h2))
    (strip_interior_hole_le hp h2l P hI_ne hI_cells f ω h1 h2))
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ⟨e.1, h1⟩ = none
  · simp only [ite_eq_left ha]
    rw [crossSquares_split]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) rfl
    refine Finset.sum_congr rfl fun Y _ => ?_
    split_ifs
    · rfl
    · exact Finset.sum_congr rfl fun s _ =>
        strip_hop_match hp h2l P hI_ne hI_cells hς hς1 ζ R kc f ω he h1 h2 a ha Y s
  · simp only [ite_eq_right ha, add_zero]

/-- The surface-bond part of the strip is at most the integrand of `crudeQ2D_ii`. -/
theorem strip_surface_le {ς : ℝ} (hς : 0 < ς) (hς1 : ς < 1) (ζ R : ℝ) (kc : ℕ) (f : Wave .d2 L)
    (ω : ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family → Label ↥Iᶜ) :
    scaledBoundarySum
        (partialLabelFock I (exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).index ω (realWaveLift f))
        (stripSpin ς ζ R P I (liftExtLabel hp h2l P hI_ne hI_cells ω))
        (wideBoundaryMult Iᶜ (wideRadius2D ς ζ R I)
          (extCellSpinor P I (liftExtLabel hp h2l P hI_ne hI_cells ω))) ≤
      stripTermII ς ζ R kc P I f (liftExtLabel hp h2l P hI_ne hI_cells ω) := by
  have hbd : boundaryBondsIn .d2 L I Finset.univ = boundary .d2 L I := by
    ext e; simp [boundaryBondsIn]
  unfold scaledBoundarySum stripTermII
  rw [hbd, Finset.sum_comm]
  refine Finset.sum_le_sum fun e he => ?_
  have hm := Finset.mem_product.mp (Finset.mem_filter.mp he).1
  rw [dite_eq_left hm]
  exact (le_of_eq (Fintype.sum_unique (ι := Unit) _)).trans
    (strip_bond_le hp h2l P hI_ne hI_cells hς hς1 ζ R kc f ω he hm.1 hm.2)

end SurfaceBonds

end SquareTJ.WideStrip2D
