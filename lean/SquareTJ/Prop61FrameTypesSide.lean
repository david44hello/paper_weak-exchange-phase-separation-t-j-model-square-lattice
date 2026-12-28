-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Prop61FrameLabels
public import SquareTJ.WideStripPoint2D
public import WeakExchange.LabelMasks
public import WeakExchange.ReadingMatchBridge
import Mathlib

/-!
# The exterior side without readings as a conditional measurement (`SquareTJ.Prop61FrameTypesSide`)

The mass and the one-hole pair of the side without readings of a real wave agree with the weight
and the pair of the exterior labels in `SpinMeasurementSetup.noReadings`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Prop61Frame

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.WideStrip2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardCoexistence.Phys.Measurement
open HubbardFerro HubbardSurface
open HubbardDoping (holeVec)
open HubbardDoping.Body (allMeasure amp)
open HubbardDoping.Spin (Cfg Label dirVec)
open scoped BigOperators InnerProductSpace ComplexConjugate

local instance instDecidableEqSitesFrameTypesSide {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L] {p l : ℕ} [NeZero p]

/-- The labels of all cells without readings, for one real wave. -/
def plain (P : PartDraw .d2 L p l) (I : Region .d2 L) (f : Wave .d2 L) :
    SpinMeasurementSetup .d2 L :=
  SpinMeasurementSetup.noReadings (partCellOf P) (partExtCells P I)
    (fun _ : Unit => (WithLp.toLp 2 (waveToComplex f) : Amp (Sites .d2 L)))

/-- The partial label amplitude of a hole set. -/
abbrev extAmp (P : PartDraw .d2 L p l) (I : Region .d2 L) (f : Wave .d2 L)
    (ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I)) (X : Finset (Sites .d2 L)) :
    Cfg (Sites .d2 L) → ℂ :=
  Wall.partAmpl (partCellOf P) (partExtCells P I) X ω (holeVec (waveToComplex f) X)

variable (P : PartDraw .d2 L p l) (I : Region .d2 L) (f : Wave .d2 L)

/-- The amplitude vanishes unless the spins are dummies on the exterior and on the holes. -/
lemma extAmp_eq_zero {ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I)}
    {X : Finset (Sites .d2 L)} {τ : Cfg (Sites .d2 L)}
    (h : ∃ z, (partCellOf P z ∈ partExtCells P I ∨ z ∈ X) ∧ τ z ≠ 0) : extAmp P I f ω X τ = 0 := by
  obtain ⟨z, hz, hne⟩ := h
  unfold extAmp Wall.partAmpl Wall.partialInner
  by_cases hT : ∀ y ∈ Wall.extSpinSites (partCellOf P) (partExtCells P I) X, τ y = 0
  · rw [ite_eq_left hT]
    have hzT : z ∉ Wall.extSpinSites (partCellOf P) (partExtCells P I) X := fun h => hne (hT z h)
    have hzX : z ∈ X := by
      rcases hz with h1 | h1
      · by_contra h2
        exact hzT (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, h2⟩)
      · exact h1
    refine Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with hσ
    · have h0 : holeVec (waveToComplex f) X σ = 0 := by
        unfold holeVec
        exact ite_eq_right fun hd => hne ((hσ z hzT).symm.trans (hd z hzX))
      rw [h0, mul_zero]
    · rfl
  · exact ite_eq_right hT

/-- Exterior amplitudes of the setup without readings. -/
lemma plain_locAmp (s : (plain P I f).ReadE → ZMod (plain P I f).N)
    (ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I)) (r : Unit) (τ : Cfg (Sites .d2 L))
    (X : Finset (Sites .d2 L)) :
    (plain P I f).locAmp (s, ω) (r, τ) X = extAmp P I f ω X τ := by
  change locHoleAmp (partCellOf P) (Finset.univ.filter fun x => partCellOf P x ∈ partExtCells P I)
    (partExtCells P I) ω (WithLp.toLp 2 (waveToComplex f)) τ X = _
  by_cases h : ∃ z, (partCellOf P z ∈ partExtCells P I ∨ z ∈ X) ∧ τ z ≠ 0
  · rw [extAmp_eq_zero P I f h]
    unfold locHoleAmp
    by_cases hE : ∀ z ∈ Finset.univ.filter (fun x => partCellOf P x ∈ partExtCells P I), τ z = 0
    · rw [ite_eq_left hE]
      obtain ⟨z, hz, hne⟩ := h
      have hzE : z ∉ Finset.univ.filter (fun x => partCellOf P x ∈ partExtCells P I) :=
        fun h1 => hne (hE z h1)
      have hzX : z ∈ X := hz.resolve_left fun h1 =>
        hzE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      refine Finset.sum_eq_zero fun σ _ => ?_
      split_ifs with hσ
      · have h0 : toHoleCfg X (WithLp.toLp 2 (waveToComplex f)) σ = 0 := by
          unfold toHoleCfg
          exact ite_eq_right fun hd => hne ((hσ z hzE).symm.trans (hd z hzX))
        rw [h0, mul_zero]
      · rfl
    · exact ite_eq_right hE
  · push Not at h
    have hE : ∀ z ∈ Finset.univ.filter (fun x => partCellOf P x ∈ partExtCells P I), τ z = 0 :=
      fun z hz => h z (Or.inl (Finset.mem_filter.mp hz).2)
    have hT : ∀ y ∈ Wall.extSpinSites (partCellOf P) (partExtCells P I) X, τ y = 0 := fun y hy =>
      hE y (Finset.mem_sdiff.mp hy).1
    unfold locHoleAmp extAmp Wall.partAmpl Wall.partialInner
    rw [ite_eq_left hE, ite_eq_left hT]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hd : ∀ z ∈ X, σ z = 0
    · have hiff : (∀ z, z ∉ Finset.univ.filter (fun x => partCellOf P x ∈ partExtCells P I) →
          σ z = τ z) ↔
          ∀ y, y ∉ Wall.extSpinSites (partCellOf P) (partExtCells P I) X → σ y = τ y := by
        constructor
        · intro h1 y hy
          by_cases hyE : y ∈ Finset.univ.filter (fun x => partCellOf P x ∈ partExtCells P I)
          · have hyX : y ∈ X := by
              by_contra h2; exact hy (Finset.mem_sdiff.mpr ⟨hyE, h2⟩)
            rw [hd y hyX, h y (Or.inr hyX)]
          · exact h1 y hyE
        · intro h1 z hz
          exact h1 z fun h2 => hz (Finset.mem_sdiff.mp h2).1
      by_cases h1 : ∀ z, z ∉ Finset.univ.filter (fun x => partCellOf P x ∈ partExtCells P I) →
          σ z = τ z
      · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]; rfl
      · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]
    · have h0 : toHoleCfg X (WithLp.toLp 2 (waveToComplex f)) σ = 0 := ite_eq_right hd
      have h0' : holeVec (waveToComplex f) X σ = 0 := ite_eq_right hd
      rw [h0, h0', mul_zero, mul_zero]
      simp

variable {P I f}

/-- Sums over interior configurations and exterior holes as sums over hole sets and spins. -/
lemma sum_interior_eq {M : Type} [AddCommMonoid M]
    (G : Finset (Sites .d2 L) → Cfg (Sites .d2 L) → M)
    (hG : ∀ X τ, (∃ z, (z ∈ Iᶜ ∨ z ∈ X) ∧ τ z ≠ 0) → G X τ = 0) :
    (∑ a : TJConf ↥I, ∑ Y : Finset ↥Iᶜ, G (joinHoles I a Y) (intCfg I a)) =
      ∑ τ : Cfg (Sites .d2 L), ∑ X : Finset (Sites .d2 L), G X τ := by
  rw [← Fintype.sum_prod_type' (f := fun (a : TJConf ↥I) (Y : Finset ↥Iᶜ) =>
    G (joinHoles I a Y) (intCfg I a)), Finset.sum_comm,
    ← Fintype.sum_prod_type' (f := fun X τ => G X τ)]
  rw [← Finset.sum_image (s := Finset.univ)
    (g := fun q : TJConf ↥I × Finset ↥Iᶜ => (joinHoles I q.1 q.2, intCfg I q.1))
    (f := fun q : Finset (Sites .d2 L) × Cfg (Sites .d2 L) => G q.1 q.2)
    (fun q₁ _ q₂ _ heq => joinHoles_intCfg_injective I heq)]
  refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => hG q.1 q.2 ?_
  by_contra hcon
  push Not at hcon
  apply hq
  let a : TJConf ↥I := fun x => if x.1 ∈ q.1 then none else some (q.2 x.1)
  let Y : Finset ↥Iᶜ := Finset.univ.filter fun y => y.1 ∈ q.1
  refine Finset.mem_image.mpr ⟨(a, Y), Finset.mem_univ _, Prod.ext ?_ ?_⟩
  · ext z
    by_cases hz : z ∈ I
    · rw [show z = (⟨z, hz⟩ : ↥I).1 from rfl, mem_joinHoles_left_iff]
      simp [holes, a]
    · have hz' : z ∈ Iᶜ := Finset.mem_compl.mpr hz
      rw [show z = (⟨z, hz'⟩ : ↥Iᶜ).1 from rfl, mem_joinHoles_right_iff]
      simp [Y]
  · funext z
    by_cases hz : z ∈ I
    · by_cases hzq : z ∈ q.1
      · have h0 := hcon z (Or.inr hzq)
        simp [intCfg, hz, a, hzq, h0]
      · simp [intCfg, hz, a, hzq]
    · have h0 := hcon z (Or.inl (Finset.mem_compl.mpr hz))
      simp [intCfg, hz, h0]

/-- One-hole amplitude of the partial label amplitudes. -/
lemma amp_extAmp (ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I)) (τ : Cfg (Sites .d2 L))
    (X : Finset (Sites .d2 L)) (x : Sites .d2 L) :
    amp (stdSign (Sites .d2 L)).sgn (fun X => extAmp P I f ω X τ) X x =
      partExtHoleAmp P I f ω X x τ := by
  unfold amp partExtHoleAmp
  split_ifs <;> rfl

section Side

variable (h : DrawOK p l P I f)

omit [NeZero p] in
/-- Fock amplitude of the side at one sector. -/
lemma side_f (ω : ReadSpace I 1 ∅ ↥(exteriorBoxesOfPartDraw h.1 h.2.1 P h.2.2.1 h.2.2.2.1).family)
    (k : Fin (Fintype.card (Sites .d2 L) + 1)) (a : TJConf ↥I) (Y : Finset ↥Iᶜ) :
    (drawSide P I f h).f ω k a Y =
      if (holes a).card + Y.card = k.val then
        partialLabelFock I (exteriorBoxesOfPartDraw h.1 h.2.1 P h.2.2.1 h.2.2.2.1).index ω.2
          (realWaveLift f) () a Y else 0 := by
  have h1 : (drawSide P I f h).f ω =
      partialLabelFock I (exteriorBoxesOfPartDraw h.1 h.2.1 P h.2.2.1 h.2.2.2.1).index ω.2
        (realWaveSectorLift f) := ExteriorBoxes.noRead_fock _ 1 _ ω
  rw [h1, partialLabelFock_realWaveSectorLift]

lemma card_holes_le (a : TJConf ↥I) (Y : Finset ↥Iᶜ) :
    (holes a).card + Y.card < Fintype.card (Sites .d2 L) + 1 := by
  have := Finset.card_le_univ (Tensor.joinS (regionEquiv I) (holes a) Y)
  rw [Tensor.card_joinS] at this
  omega

/-- The sectors add up to the unsectored value for products of amplitudes with the same number. -/
lemma sum_sector {M : Type} [AddCommMonoid M] {n : ℕ} (hn : n < Fintype.card (Sites .d2 L) + 1)
    (x : M) : (∑ k : Fin (Fintype.card (Sites .d2 L) + 1), if n = k.val then x else 0) = x := by
  rw [Finset.sum_eq_single ⟨n, hn⟩]
  · simp
  · intro k _ hk
    exact ite_eq_right fun he => hk (Fin.ext he.symm)
  · intro hk; exact (hk (Finset.mem_univ _)).elim

/-- The mass of the side is the weight of the exterior label. -/
lemma side_mass
    (ω : ReadSpace I 1 ∅ ↥(exteriorBoxesOfPartDraw h.1 h.2.1 P h.2.2.1 h.2.2.2.1).family)
    (s : (plain P I f).ReadE → ZMod (plain P I f).N) :
    (drawSide P I f h).mass ω = (plain P I f).locWeight
      (s, liftExtLabel h.1 h.2.1 P h.2.2.1 h.2.2.2.1 ω.2) := by
  let ω' := liftExtLabel h.1 h.2.1 P h.2.2.1 h.2.2.2.1 ω.2
  have hL : (drawSide P I f h).mass ω =
      ∑ a : TJConf ↥I, ∑ Y : Finset ↥Iᶜ, ‖extAmp P I f ω' (joinHoles I a Y) (intCfg I a)‖ ^ 2 := by
    change (∑ a, ∑ k, ‖(drawSide P I f h).f ω k a‖ ^ 2) = _
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [PiLp.norm_sq_eq_of_L2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ => ?_
    have h1 : ∀ k : Fin (Fintype.card (Sites .d2 L) + 1), ‖(drawSide P I f h).f ω k a Y‖ ^ 2 =
        if (holes a).card + Y.card = k.val then
          ‖extAmp P I f ω' (joinHoles I a Y) (intCfg I a)‖ ^ 2 else 0 := by
      intro k
      rw [side_f h ω k a Y]
      split_ifs
      · rw [partialLabelFock_eq_partAmpl h.1 h.2.1 P h.2.2.1 h.2.2.2.1 ω.2 f a Y, norm_mul,
          pairGauge_norm_eq_one, one_mul]
      · simp
    rw [Finset.sum_congr rfl fun k _ => h1 k, sum_sector (card_holes_le a Y)]
  have hR : (plain P I f).locWeight (s, ω') =
      ∑ τ : Cfg (Sites .d2 L), ∑ X : Finset (Sites .d2 L), ‖extAmp P I f ω' X τ‖ ^ 2 := by
    change holeWeight ((plain P I f).locAmp (s, ω')) = _
    unfold holeWeight
    refine (Fintype.sum_prod_type _).trans ((Fintype.sum_unique (ι := Unit) _).trans ?_)
    exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun X _ => by
      rw [plain_locAmp]
  rw [hL, hR]
  refine sum_interior_eq (fun X τ => ‖extAmp P I f ω' X τ‖ ^ 2) fun X τ hz => ?_
  obtain ⟨z, hz, hne⟩ := hz
  rw [extAmp_eq_zero P I f ⟨z, hz.imp_left fun h1 =>
    (mem_partExtCells_iff_mem_compl h.1 h.2.1 P h.2.2.2.1 z).mpr h1, hne⟩]
  simp

/-- One-hole correlations of the side and of the exterior label. -/
lemma side_corr
    (ω : ReadSpace I 1 ∅ ↥(exteriorBoxesOfPartDraw h.1 h.2.1 P h.2.2.1 h.2.2.2.1).family)
    (s : (plain P I f).ReadE → ZMod (plain P I f).N) (x y : ↥Iᶜ) :
    (∑ t : TJConf ↥I × Fin (Fintype.card (Sites .d2 L) + 1), ∑ Y : Finset (Sites .d2 L),
      amp (stdSign (Sites .d2 L)).sgn ((drawSide P I f h).embedded ω t) Y x.1 *
        conj (amp (stdSign (Sites .d2 L)).sgn ((drawSide P I f h).embedded ω t) Y y.1)) =
      ∑ r : Unit × Cfg (Sites .d2 L), ∑ X : Finset (Sites .d2 L),
        amp (stdSign (Sites .d2 L)).sgn ((plain P I f).locAmp
          (s, liftExtLabel h.1 h.2.1 P h.2.2.1 h.2.2.2.1 ω.2) r) X x.1 *
        conj (amp (stdSign (Sites .d2 L)).sgn ((plain P I f).locAmp
          (s, liftExtLabel h.1 h.2.1 P h.2.2.1 h.2.2.2.1 ω.2) r) X y.1) := by
  let ω' := liftExtLabel h.1 h.2.1 P h.2.2.1 h.2.2.2.1 ω.2
  let B := exteriorBoxesOfPartDraw h.1 h.2.1 P h.2.2.1 h.2.2.2.1
  let g : Finset (Sites .d2 L) → Cfg (Sites .d2 L) → ℂ := fun X τ =>
    partExtHoleAmp P I f ω' X x.1 τ * conj (partExtHoleAmp P I f ω' X y.1 τ)
  have hann : ∀ (z : ↥Iᶜ) (k : Fin (Fintype.card (Sites .d2 L) + 1)) (a : TJConf ↥I)
      (Y : Finset ↥Iᶜ), annihilate z ((drawSide P I f h).f ω k a) Y =
        if (holes a).card + Y.card + 1 = k.val then
          annihilate z (partialLabelFock I B.index ω.2 (realWaveLift f) () a) Y else 0 := by
    intro z k a Y
    rw [annihilate_apply, annihilate_apply]
    by_cases hz : z ∈ Y
    · simp [hz]
    · simp only [ite_eq_right hz]
      rw [side_f h ω k a (insert z Y), Finset.card_insert_of_notMem hz, ← add_assoc]
      by_cases hk : (holes a).card + Y.card + 1 = k.val
      · rw [ite_eq_left hk, ite_eq_left hk]
      · rw [ite_eq_right hk, ite_eq_right hk, mul_zero]
  have hL : (∑ t : TJConf ↥I × Fin (Fintype.card (Sites .d2 L) + 1), ∑ Y : Finset (Sites .d2 L),
      amp (stdSign (Sites .d2 L)).sgn ((drawSide P I f h).embedded ω t) Y x.1 *
        conj (amp (stdSign (Sites .d2 L)).sgn ((drawSide P I f h).embedded ω t) Y y.1)) =
      ∑ a : TJConf ↥I, ∑ Y : Finset ↥Iᶜ, g (joinHoles I a Y) (intCfg I a) := by
    refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun a _ => ?_)
    have h1 : ∀ k : Fin (Fintype.card (Sites .d2 L) + 1),
        (∑ Y : Finset (Sites .d2 L),
          amp (stdSign (Sites .d2 L)).sgn ((drawSide P I f h).embedded ω (a, k)) Y x.1 *
            conj (amp (stdSign (Sites .d2 L)).sgn ((drawSide P I f h).embedded ω (a, k)) Y y.1)) =
        ∑ Y : Finset ↥Iᶜ, if (holes a).card + Y.card + 1 = k.val then
          g (joinHoles I a Y) (intCfg I a) else 0 := by
      intro k
      refine (exterior_correlation ((drawSide P I f h).f ω k a) x y).trans ?_
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun Y _ => ?_
      rw [RCLike.inner_apply, hann x k a Y, hann y k a Y]
      split_ifs
      · have hx := annihilate_partialLabelFock_eq_partExtHoleAmp h.1 h.2.1 P h.2.2.1 h.2.2.2.1 ω.2 f
          a x Y
        have hy := annihilate_partialLabelFock_eq_partExtHoleAmp h.1 h.2.1 P h.2.2.1 h.2.2.2.1 ω.2 f
          a y Y
        dsimp only at hx hy
        rw [hx, hy]
        have hu := stripPhase_norm I a Y
        have hu2 : stripPhase I a Y * conj (stripPhase I a Y) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
        change stripPhase I a Y * partExtHoleAmp P I f ω' (joinHoles I a Y) x.1 (intCfg I a) *
          conj (stripPhase I a Y * partExtHoleAmp P I f ω' (joinHoles I a Y) y.1 (intCfg I a)) = _
        rw [map_mul]
        dsimp only [g]
        linear_combination (partExtHoleAmp P I f ω' (joinHoles I a Y) x.1 (intCfg I a) *
          conj (partExtHoleAmp P I f ω' (joinHoles I a Y) y.1 (intCfg I a))) * hu2
      · simp
    rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ => ?_
    by_cases hlt : (holes a).card + Y.card + 1 < Fintype.card (Sites .d2 L) + 1
    · exact sum_sector hlt _
    · have hz : partExtHoleAmp P I f ω' (joinHoles I a Y) x.1 (intCfg I a) = 0 := by
        have hcard : (joinHoles I a Y).card = (holes a).card + Y.card := Tensor.card_joinS _ _ _
        unfold partExtHoleAmp
        have hx : x.1 ∈ joinHoles I a Y := by
          have huniv : joinHoles I a Y = Finset.univ :=
            Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by omega))
          rw [huniv]; exact Finset.mem_univ _
        rw [ite_eq_left hx]; rfl
      dsimp only [g]
      rw [hz, zero_mul]
      simp
  rw [hL, sum_interior_eq g fun X τ hz => ?_]
  · refine Eq.symm ((Fintype.sum_prod_type _).trans ((Fintype.sum_unique (ι := Unit) _).trans ?_))
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun X _ => ?_
    have hfun : (plain P I f).locAmp (s, ω') ((() : Unit), τ) = fun X => extAmp P I f ω' X τ :=
      funext fun X => plain_locAmp P I f s ω' () τ X
    change amp (stdSign (Sites .d2 L)).sgn ((plain P I f).locAmp (s, ω') ((() : Unit), τ)) X x.1 *
      conj (amp (stdSign (Sites .d2 L)).sgn ((plain P I f).locAmp (s, ω') ((() : Unit), τ)) X y.1) = _
    dsimp only [g]
    rw [hfun, amp_extAmp, amp_extAmp]
  · obtain ⟨z, hz, hne⟩ := hz
    dsimp only [g]
    have h0 : partExtHoleAmp P I f ω' X x.1 τ = 0 := by
      unfold partExtHoleAmp
      by_cases hx : x.1 ∈ X
      · rw [ite_eq_left hx]; rfl
      · rw [ite_eq_right hx]
        have h1 : extAmp P I f ω' (insert x.1 X) τ = 0 := extAmp_eq_zero P I f
          ⟨z, hz.imp (fun h1 => (mem_partExtCells_iff_mem_compl h.1 h.2.1 P h.2.2.2.1 z).mpr h1)
            (Finset.mem_insert_of_mem), hne⟩
        change _ * extAmp P I f ω' (insert x.1 X) τ = 0
        rw [h1, mul_zero]
    rw [h0, zero_mul]

end Side

end SquareTJ.Prop61Frame
