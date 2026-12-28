-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideStripMeasure2D
import Mathlib

/-!
# Sector lift of a real wave for the 2D wide-window strip (`SquareTJ.WideStripLift2D`)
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

local instance instDecidableEqSitesWideStripLift2D {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L]

/-! ### Part 3: Canonical `SectorMixture` lift of a real `Wave .d2 L` -/

section RealWaveLift

/-- Trivial `Unit`-indexed complex lift of a real wave `f : Wave .d2 L`. -/
def realWaveLift (f : Wave .d2 L) : TJConf (Sites .d2 L) → EuclideanSpace ℂ Unit :=
  fun η => WithLp.toLp 2 (fun _ => (f η : ℂ))

/-- Canonical `SectorMixture` lift of any real wave `f : Wave .d2 L`, splitting coordinates by
total hole number `h ∈ Fin (Fintype.card (Sites .d2 L) + 1)`. -/
def realWaveSectorLift (f : Wave .d2 L) :
    TJConf (Sites .d2 L) → EuclideanSpace ℂ (Fin (Fintype.card (Sites .d2 L) + 1)) :=
  fun η => WithLp.toLp 2 fun h => if (holes η).card = h.val then (f η : ℂ) else 0

lemma realWaveSectorLift_sectorMixture (f : Wave .d2 L) :
    SectorMixture (realWaveSectorLift f) := by
  intro h
  refine ⟨h.val, fun η hne => ?_⟩
  simp [realWaveSectorLift, hne]

omit [NeZero L] in
lemma realWaveLift_norm_sq (f : Wave .d2 L) (η : TJConf (Sites .d2 L)) :
    ‖realWaveLift f η‖ ^ 2 = (f η) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [realWaveLift, Complex.norm_real]

lemma realWaveSectorLift_norm_sq (f : Wave .d2 L) (η : TJConf (Sites .d2 L)) :
    ‖realWaveSectorLift f η‖ ^ 2 = (f η) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hlt : (holes η).card < Fintype.card (Sites .d2 L) + 1 :=
    Nat.lt_succ_of_le (Finset.card_le_univ _)
  rw [Finset.sum_eq_single ⟨(holes η).card, hlt⟩]
  · simp [realWaveSectorLift, Complex.norm_real]
  · intro h _ hne
    have hval : (holes η).card ≠ h.val := fun he => hne (Fin.ext he.symm)
    simp [realWaveSectorLift, hval]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma realWaveLift_nsq (f : Wave .d2 L) : nsq (realWaveLift f) = nsq f := by
  unfold nsq
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [realWaveLift_norm_sq, Real.norm_eq_abs, sq_abs]

lemma realWaveSectorLift_nsq (f : Wave .d2 L) : nsq (realWaveSectorLift f) = nsq f := by
  unfold nsq
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [realWaveSectorLift_norm_sq, Real.norm_eq_abs, sq_abs]

lemma realWaveSectorLift_inner_of_same_holes (f : Wave .d2 L) {η₁ η₂ : TJConf (Sites .d2 L)}
    (hcard : (holes η₁).card = (holes η₂).card) :
    ⟪realWaveSectorLift f η₁, realWaveSectorLift f η₂⟫_ℝ = f η₁ * f η₂ := by
  rw [PiLp.inner_apply]
  have hlt : (holes η₁).card < Fintype.card (Sites .d2 L) + 1 :=
    Nat.lt_succ_of_le (Finset.card_le_univ _)
  rw [Finset.sum_eq_single ⟨(holes η₁).card, hlt⟩]
  · simp [realWaveSectorLift, hcard, Complex.inner, mul_comm]
  · intro h _ hne
    have hval : (holes η₁).card ≠ h.val := fun he => hne (Fin.ext he.symm)
    simp [realWaveSectorLift, hval]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma realWaveSectorLift_occupation (W : Region .d2 L) (f : Wave .d2 L) :
    occupation .d2 W (realWaveSectorLift f) = occupation .d2 W f := by
  unfold occupation
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [realWaveSectorLift_norm_sq, Real.norm_eq_abs, sq_abs]

lemma realWaveSectorLift_kinetic (W : Region .d2 L) (f : Wave .d2 L) :
    kinetic .d2 W (realWaveSectorLift f) = kinetic .d2 W f := by
  unfold kinetic ordCost
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun η _ => ?_
  split_ifs with hx hy
  · rw [realWaveSectorLift_norm_sq, Real.norm_eq_abs, sq_abs]
  · have hcard : (holes (swapAt e.1 e.2 η)).card = (holes η).card := by
      have : holes (swapAt e.1 e.2 η) = (holes η).image (Equiv.swap e.1 e.2) := by
        ext z
        simp only [Finset.mem_image]
        have hm : ∀ (ζ : TJConf (Sites .d2 L)) (y : Sites .d2 L), y ∈ holes ζ ↔ ζ y = none :=
          fun ζ y => by simp [holes]
        rw [hm]
        constructor
        · intro hz
          exact ⟨Equiv.swap e.1 e.2 z, (hm η _).mpr hz, Equiv.swap_apply_self _ _ _⟩
        · rintro ⟨w, hw, rfl⟩
          change η (Equiv.swap e.1 e.2 (Equiv.swap e.1 e.2 w)) = none
          rw [Equiv.swap_apply_self]
          exact (hm η w).mp hw
      rw [this, Finset.card_image_of_injective _ (Equiv.swap e.1 e.2).injective]
    congr 1
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      realWaveSectorLift_norm_sq, inner_smul_right, inner_smul_right,
      realWaveSectorLift_inner_of_same_holes f hcard]
    simp only [Real.norm_eq_abs, mul_pow, realWaveSectorLift_norm_sq, sq_abs,
      RCLike.inner_apply, conj_trivial]
    ring
  · rfl

lemma realWaveSectorLift_singlets (W : Region .d2 L) (f : Wave .d2 L) :
    singlets .d2 W (realWaveSectorLift f) = singlets .d2 W f := by
  unfold singlets qf
  congr 1
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun η₁ _ =>
    Finset.sum_congr rfl fun η₂ _ => ?_
  by_cases h0 : singletMat e.1 e.2 η₁ η₂ = 0
  · simp [h0]
  · have hheq : holes η₁ = holes η₂ := by
      unfold singletMat at h0
      by_cases h1 : η₂ e.1 ≠ none ∧ η₂ e.2 ≠ none
      · rw [ite_eq_left h1] at h0
        by_cases h2 : η₁ = η₂
        · rw [h2]
        · by_cases h3 : η₁ = swapAt e.1 e.2 η₂
          · rw [h3]
            have hm : ∀ (ζ : TJConf (Sites .d2 L)) (y : Sites .d2 L), y ∈ holes ζ ↔ ζ y = none :=
              fun ζ y => by simp [holes]
            ext z
            rw [hm, hm]
            change η₂ (Equiv.swap e.1 e.2 z) = none ↔ η₂ z = none
            by_cases hz1 : z = e.1
            · subst hz1; rw [Equiv.swap_apply_left]; simp [h1.1, h1.2]
            · by_cases hz2 : z = e.2
              · subst hz2; rw [Equiv.swap_apply_right]; simp [h1.1, h1.2]
              · rw [Equiv.swap_apply_of_ne_of_ne hz1 hz2]
          · exfalso; apply h0; simp [h2, h3]
      · rw [ite_eq_right h1] at h0; exact absurd rfl h0
    rw [realWaveSectorLift_inner_of_same_holes f (congrArg Finset.card hheq)]
    simp [mul_comm]

lemma realWaveSectorLift_surfaceEnergy (R μ : ℝ) (W : Region .d2 L) (f : Wave .d2 L) :
    surfaceEnergy .d2 R μ W (realWaveSectorLift f) = surfaceEnergy .d2 R μ W f := by
  unfold surfaceEnergy
  rw [realWaveSectorLift_kinetic, realWaveSectorLift_occupation,
    realWaveSectorLift_singlets, realWaveSectorLift_nsq]

/-- For fixed `(ζ, Y)`, `partialLabelFock` on `realWaveSectorLift f` vanishes for every sector
coordinate `h` except `h.val = (holes ζ).card + Y.card`, where it equals `partialLabelFock` on
`realWaveLift f`. -/
lemma partialLabelFock_realWaveSectorLift {W : Region .d2 L} {ι : Type}
    [Fintype ι] [DecidableEq ι] (cell : ↥Wᶜ → ι) (ω : ι → Label ↥Wᶜ)
    (f : Wave .d2 L) (h : Fin (Fintype.card (Sites .d2 L) + 1))
    (ζ : TJConf ↥W) (Y : Finset ↥Wᶜ) :
    partialLabelFock W cell ω (realWaveSectorLift f) h ζ Y =
      if (holes ζ).card + Y.card = h.val then
        partialLabelFock W cell ω (realWaveLift f) () ζ Y
      else 0 := by
  change ampl cell Y ω (holeVec (partialSliceWave W (realWaveSectorLift f) h ζ) Y) = _
  have hvec : holeVec (partialSliceWave W (realWaveSectorLift f) h ζ) Y =
      if (holes ζ).card + Y.card = h.val then
        holeVec (partialSliceWave W (realWaveLift f) () ζ) Y
      else 0 := by
    funext σ
    by_cases hdum : ∀ y ∈ Y, σ y = 0
    · rw [holeVec_eq, ite_eq_left hdum]
      have hcard : (holes (Tensor.joinT (regionEquiv W) ζ (mkConf Y σ))).card =
          (holes ζ).card + Y.card := by
        rw [Tensor.holes_joinT, Tensor.card_joinS, holes_mkConf]
      by_cases hh : (holes ζ).card + Y.card = h.val
      · simp only [ite_eq_left hh, holeVec_eq, ite_eq_left hdum, partialSliceWave,
          realWaveSectorLift, realWaveLift, WithLp.ofLp_toLp, hcard]
      · simp only [ite_eq_right hh, Pi.zero_apply, partialSliceWave, realWaveSectorLift,
          WithLp.ofLp_toLp, hcard, mul_zero]
    · by_cases hh : (holes ζ).card + Y.card = h.val
      · simp only [ite_eq_left hh, holeVec_eq, ite_eq_right hdum]
      · simp only [ite_eq_right hh, holeVec_eq, ite_eq_right hdum, Pi.zero_apply]
  rw [hvec]
  split_ifs
  · rfl
  · unfold ampl; simp

omit [NeZero L] in
lemma directionG_zero_field (ϑ : ℝ → ℝ) (E : Region .d2 L)
    (S : Sites .d2 L → Sites .d2 L → ℝ) (N : Sites .d2 L → BlochDir) (x : Sites .d2 L) :
    directionG ϑ E S N (0 : Sites .d2 L → SpinorVec ℂ) x = 0 := by
  ext j
  simp [directionG, matActSpinor_apply, avgOp]

lemma sideWideStrip_realWaveSectorLift {p l : ℕ} (hp : CellParams L p l) (h2l : 2 * l ≤ L)
    (P : PartDraw .d2 L p l) {I : Region .d2 L} (hI_ne : I.Nonempty)
    (hI_cells : ∀ J : CellIndex .d2 p, partCell P J ⊆ I ∨ partCell P J ⊆ Iᶜ)
    (R ζ ς : ℝ) (kc : ℕ) {f : Wave .d2 L} (hf : nsq f = 1)
    (ω : ReadSpace I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family) :
    let B := exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells
    sideWideStrip (B.noRead 1 ((realWaveSectorLift_nsq f).trans hf)) R ζ ς kc ω =
      sideWideStrip (B.noRead 1 ((realWaveLift_nsq f).trans hf)) R ζ ς kc ω := by
  intro B
  let sSec := B.noRead 1 ((realWaveSectorLift_nsq f).trans hf)
  let sUnit := B.noRead 1 ((realWaveLift_nsq f).trans hf)
  have hf_sec : sSec.f ω = partialLabelFock I B.index ω.2 (realWaveSectorLift f) :=
    B.noRead_fock 1 _ ω
  have hf_unit : sUnit.f ω = partialLabelFock I B.index ω.2 (realWaveLift f) :=
    B.noRead_fock 1 _ ω
  have hann_sec : ∀ (h : Fin (Fintype.card (Sites .d2 L) + 1)) (a : TJConf ↥I)
      (y : ↥Iᶜ) (Y : Finset ↥Iᶜ),
      annihilate y (sSec.f ω h a) Y =
        if (holes a).card + Y.card + 1 = h.val then annihilate y (sUnit.f ω () a) Y else 0 := by
    intro h a y Y
    rw [hf_sec, hf_unit, annihilate_apply, annihilate_apply]
    by_cases hy : y ∈ Y
    · simp [hy]
    · simp only [ite_eq_right hy, partialLabelFock_realWaveSectorLift,
        Finset.card_insert_of_notMem hy, add_assoc]
      split_ifs <;> simp
  have hwg_sec : ∀ (h : Fin (Fintype.card (Sites .d2 L) + 1)) (a : TJConf ↥I)
      (Y : Finset ↥Iᶜ) (x : Sites .d2 L),
      wideWeightedG Iᶜ ς kc (wideRadius2D ς ζ R I) (labelSpinor Iᶜ B.index ω.2) (fun _ => 1)
        (sSec.f ω h a) Y x =
      if (holes a).card + Y.card + 1 = h.val then
        wideWeightedG Iᶜ ς kc (wideRadius2D ς ζ R I) (labelSpinor Iᶜ B.index ω.2) (fun _ => 1)
          (sUnit.f ω () a) Y x
      else 0 := by
    intro h a Y x
    by_cases hh : (holes a).card + Y.card + 1 = h.val
    · rw [ite_eq_left hh]
      unfold wideWeightedG
      have hext : extendAmp Iᶜ (fun z => annihilate z (sSec.f ω h a) Y) =
          extendAmp Iᶜ (fun z => annihilate z (sUnit.f ω () a) Y) := by
        funext z; unfold extendAmp
        by_cases hz : z ∈ Iᶜ
        · simp only [dite_eq_left hz, hann_sec, ite_eq_left hh]
        · simp only [dite_eq_right hz]
      dsimp only
      rw [hext]
    · rw [ite_eq_right hh]
      unfold wideWeightedG
      have hext : extendAmp Iᶜ (fun z => annihilate z (sSec.f ω h a) Y) = 0 := by
        funext z; unfold extendAmp
        by_cases hz : z ∈ Iᶜ
        · simp only [dite_eq_left hz, hann_sec, ite_eq_right hh]; rfl
        · simp only [dite_eq_right hz]; rfl
      dsimp only
      rw [hext]
      have h0 : embedConjSpinor (labelSpinor Iᶜ B.index ω.2) (0 : Sites .d2 L → ℂ) = 0 := by
        funext z; ext j; simp [embedConjSpinor, embedSpinor]
      rw [h0, directionG_zero_field]; simp
  unfold sideWideStrip
  congr 1
  · refine Finset.sum_congr rfl fun e _ => ?_
    unfold wideExteriorPair
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (Fintype.card (Sites .d2 L) + 1))))]
    simp only [Fintype.sum_unique]
    refine Finset.sum_congr rfl fun Y _ => ?_
    change (∑ h : Fin (Fintype.card (Sites .d2 L) + 1),
        sq2 (wideWeightedG Iᶜ ς kc (wideRadius2D ς ζ R I) (labelSpinor Iᶜ B.index ω.2) (fun _ => 1)
          (sSec.f ω h a) Y e.2 -
          wideWeightedG Iᶜ ς kc (wideRadius2D ς ζ R I) (labelSpinor Iᶜ B.index ω.2) (fun _ => 1)
          (sSec.f ω h a) Y e.1)) =
      sq2 (wideWeightedG Iᶜ ς kc (wideRadius2D ς ζ R I) (labelSpinor Iᶜ B.index ω.2) (fun _ => 1)
        (sUnit.f ω () a) Y e.2 -
        wideWeightedG Iᶜ ς kc (wideRadius2D ς ζ R I) (labelSpinor Iᶜ B.index ω.2) (fun _ => 1)
        (sUnit.f ω () a) Y e.1)
    by_cases hlt : (holes a).card + Y.card + 1 < Fintype.card (Sites .d2 L) + 1
    · rw [Finset.sum_eq_single ⟨(holes a).card + Y.card + 1, hlt⟩]
      · rw [hwg_sec, hwg_sec, ite_eq_left rfl, ite_eq_left rfl]
      · intro h _ hne
        have hv : (holes a).card + Y.card + 1 ≠ h.val := fun he => hne (Fin.ext he.symm)
        rw [hwg_sec, hwg_sec, ite_eq_right hv, ite_eq_right hv]; simp [sq2]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hzero_u : ∀ z : ↥Iᶜ, annihilate z (sUnit.f ω () a) Y = 0 := by
        intro z
        rw [annihilate_apply]
        by_cases hz : z ∈ Y
        · simp [hz]
        · have hbig : Fintype.card (Sites .d2 L) < (holes a).card + (insert z Y).card := by
            rw [Finset.card_insert_of_notMem hz]; omega
          have hle : (holes a).card + (insert z Y).card ≤ Fintype.card (Sites .d2 L) := by
            have := Finset.card_le_univ (Tensor.joinS (regionEquiv I) (holes a) (insert z Y))
            rwa [Tensor.card_joinS] at this
          omega
      have hwg_u0 : ∀ x, wideWeightedG Iᶜ ς kc (wideRadius2D ς ζ R I) (labelSpinor Iᶜ B.index ω.2)
          (fun _ => 1) (sUnit.f ω () a) Y x = 0 := fun x => by
        unfold wideWeightedG
        have hext : extendAmp Iᶜ (fun z => annihilate z (sUnit.f ω () a) Y) = 0 := by
          funext z; unfold extendAmp
          split_ifs
          · exact hzero_u _
          · rfl
        dsimp only
        rw [hext]
        have h0 : embedConjSpinor (labelSpinor Iᶜ B.index ω.2) (0 : Sites .d2 L → ℂ) = 0 := by
          funext z; ext j; simp [embedConjSpinor, embedSpinor]
        rw [h0, directionG_zero_field]; simp
      rw [hwg_u0, hwg_u0, sub_self]
      have hsq0 : sq2 (0 : Spinor) = 0 := by simp [sq2]
      rw [hsq0]
      refine Finset.sum_eq_zero fun h _ => ?_
      have hv : (holes a).card + Y.card + 1 ≠ h.val := by have := h.isLt; omega
      rw [hwg_sec, hwg_sec, ite_eq_right hv, ite_eq_right hv]; simp [sq2]
  · unfold scaledBoundarySum
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs with he
    · have hv : sq2 (sideWideSpin sUnit ς ζ R ω e.2) = 1 := sideWideSpin_unit sUnit ς ζ R ω e.2
      refine Eq.trans ?_ (Fintype.sum_unique (ι := Unit) _).symm
      change (∑ h : Fin (Fintype.card (Sites .d2 L) + 1),
          crossCost (sideWideSpin sUnit ς ζ R ω e.2) (sideWideMult sUnit ς ζ R ω e.2)
            ⟨e.1, he.1⟩ ⟨e.2, he.2⟩ (sSec.f ω h)) =
        crossCost (sideWideSpin sUnit ς ζ R ω e.2) (sideWideMult sUnit ς ζ R ω e.2)
            ⟨e.1, he.1⟩ ⟨e.2, he.2⟩ (sUnit.f ω ())
      simp only [crossCost_eq (sideWideSpin sUnit ς ζ R ω e.2) hv]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a ⟨e.1, he.1⟩ = none
      · simp only [ite_eq_left ha]
        rw [Finset.sum_add_distrib]
        congr 1
        · unfold crossSquares
          conv_lhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun Y _ => ?_
          have hlt : (holes a).card + Y.card < Fintype.card (Sites .d2 L) + 1 := by
            have := Finset.card_le_univ (Tensor.joinS (regionEquiv I) (holes a) Y)
            rw [Tensor.card_joinS] at this; omega
          rw [Finset.sum_eq_single ⟨(holes a).card + Y.card, hlt⟩]
          · by_cases hy : (⟨e.2, he.2⟩ : ↥Iᶜ) ∈ Y
            · simp [hy, hf_sec, hf_unit, partialLabelFock_realWaveSectorLift]
            · simp only [ite_eq_right hy]
              refine Finset.sum_congr rfl fun s _ => ?_
              have hupd_card : (holes (Function.update a ⟨e.1, he.1⟩ (some s))).card + Y.card + 1 =
                  (holes a).card + Y.card := by
                have hholes : holes (Function.update a ⟨e.1, he.1⟩ (some s)) =
                    (holes a).erase ⟨e.1, he.1⟩ := by
                  ext z; simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                  by_cases hz : z = ⟨e.1, he.1⟩
                  · subst hz; simp
                  · simp [hz]
                rw [hholes, Finset.card_erase_of_mem (by simp [holes, ha])]
                have hpos : 0 < (holes a).card := Finset.card_pos.mpr ⟨⟨e.1, he.1⟩, by simp [holes, ha]⟩
                omega
              simp only [PiLp.smul_apply, smul_eq_mul, hann_sec, hupd_card, ite_true]
              simp only [hf_sec, hf_unit, partialLabelFock_realWaveSectorLift, ite_true]
          · intro h _ hne
            have hv0 : (holes a).card + Y.card ≠ h.val := fun heq => hne (Fin.ext heq.symm)
            by_cases hy : (⟨e.2, he.2⟩ : ↥Iᶜ) ∈ Y
            · simp [hy, hf_sec, partialLabelFock_realWaveSectorLift, hv0]
            · simp only [ite_eq_right hy]
              refine Finset.sum_eq_zero fun s _ => ?_
              have hupd_card : (holes (Function.update a ⟨e.1, he.1⟩ (some s))).card + Y.card + 1 =
                  (holes a).card + Y.card := by
                have hholes : holes (Function.update a ⟨e.1, he.1⟩ (some s)) =
                    (holes a).erase ⟨e.1, he.1⟩ := by
                  ext z; simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                  by_cases hz : z = ⟨e.1, he.1⟩
                  · subst hz; simp
                  · simp [hz]
                rw [hholes, Finset.card_erase_of_mem (by simp [holes, ha])]
                have hpos : 0 < (holes a).card := Finset.card_pos.mpr ⟨⟨e.1, he.1⟩, by simp [holes, ha]⟩
                omega
              simp only [PiLp.smul_apply, smul_eq_mul, hann_sec, hupd_card, ite_eq_right hv0]
              simp [hf_sec, partialLabelFock_realWaveSectorLift, hv0]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [PiLp.norm_sq_eq_of_L2, PiLp.smul_apply, smul_eq_mul]
          conv_lhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun Y _ => ?_
          by_cases hlt : (holes a).card + Y.card + 1 < Fintype.card (Sites .d2 L) + 1
          · rw [Finset.sum_eq_single ⟨(holes a).card + Y.card + 1, hlt⟩]
            · simp [hann_sec]
            · intro h _ hne
              have hv0 : (holes a).card + Y.card + 1 ≠ h.val := fun heq => hne (Fin.ext heq.symm)
              simp [hann_sec, hv0]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · have hzero : annihilate ⟨e.2, he.2⟩ (sUnit.f ω () a) Y = 0 := by
              rw [annihilate_apply]
              by_cases hy : (⟨e.2, he.2⟩ : ↥Iᶜ) ∈ Y
              · simp [hy]
              · have hle : (holes a).card + (insert (⟨e.2, he.2⟩ : ↥Iᶜ) Y).card ≤
                    Fintype.card (Sites .d2 L) := by
                  have := Finset.card_le_univ (Tensor.joinS (regionEquiv I) (holes a) (insert ⟨e.2, he.2⟩ Y))
                  rwa [Tensor.card_joinS] at this
                rw [Finset.card_insert_of_notMem hy] at hle; omega
            rw [hzero, mul_zero, norm_zero, zero_pow (by norm_num)]
            refine Finset.sum_eq_zero fun h _ => ?_
            have hv0 : (holes a).card + Y.card + 1 ≠ h.val := by have := h.isLt; omega
            simp [hann_sec, hv0]
      · simp only [ite_eq_right ha, Finset.sum_const_zero]
    · rfl

end RealWaveLift

end SquareTJ.WideStrip2D
