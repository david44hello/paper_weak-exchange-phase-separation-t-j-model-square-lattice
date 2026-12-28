-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideStrip2D
import all SquareTJ.WideStrip2D
import Mathlib

/-!
# Single bonds of the strip of a real wave (`SquareTJ.WideNearLift2D`)

For the sector lift of a real wave, one exterior bond and one surface bond have the same energy as
for the wave itself. Their label integrals are at most the corresponding bonds of `crudeQ2D_i` and
`crudeQ2D_ii`. In contrast to `wide_strip_le_crudeQ2D` this holds on every set of bonds, so it can
be used cube by cube.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Wide.Near

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.Whitney WeakExchange.Reading
open WeakExchange.CellSurface WeakExchange.Wall WeakExchange.Crude
open SquareTJ SquareTJ.Statements2D SquareTJ.SurfaceTexture SquareTJ.WideJoin2D SquareTJ.WideCells2D
open SquareTJ.WideStrip2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (holeVec mkConf holes_mkConf holeVec_eq holeVec_dummy)
open HubbardDoping.Body (allMeasure ampl cellSites)
open HubbardDoping.Spin (Cfg Label dirMeasure labelMeasure cellVec prodVec flipVec
  spinProj totSq spinA siteOp spinProj_facts dirVec dirVec_unit measurable_dirVec sqn ip)
open HubbardTexture (sq2)
open scoped BigOperators Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesWideNearLift2D {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L]

/-! ### From the sector lift to the plain lift -/

section Sectors

variable {I : Region .d2 L} {ι : Type} [Fintype ι] [DecidableEq ι] (cell : ↥Iᶜ → ι)
    (ω : ι → Label ↥Iᶜ) (f : Wave .d2 L)

lemma annihilate_sector (h : Fin (Fintype.card (Sites .d2 L) + 1)) (a : TJConf ↥I) (y : ↥Iᶜ)
    (Y : Finset ↥Iᶜ) :
    annihilate y (partialLabelFock I cell ω (realWaveSectorLift f) h a) Y =
      if (holes a).card + Y.card + 1 = h.val then
        annihilate y (partialLabelFock I cell ω (realWaveLift f) () a) Y else 0 := by
  rw [annihilate_apply, annihilate_apply]
  by_cases hy : y ∈ Y
  · simp [hy]
  · simp only [ite_eq_right hy, partialLabelFock_realWaveSectorLift,
      Finset.card_insert_of_notMem hy, add_assoc]
    split_ifs <;> simp

/-- With too many holes for the lattice every annihilated amplitude vanishes. -/
lemma annihilate_full {u : TJConf ↥I → Fock ↥Iᶜ} (a : TJConf ↥I) (Y : Finset ↥Iᶜ)
    (hbig : ¬ (holes a).card + Y.card + 1 < Fintype.card (Sites .d2 L) + 1) (y : ↥Iᶜ) :
    annihilate y (u a) Y = 0 := by
  rw [annihilate_apply]
  by_cases hy : y ∈ Y
  · simp [hy]
  · have hle : (holes a).card + (insert y Y).card ≤ Fintype.card (Sites .d2 L) := by
      have := Finset.card_le_univ (Tensor.joinS (regionEquiv I) (holes a) (insert y Y))
      rwa [Tensor.card_joinS] at this
    rw [Finset.card_insert_of_notMem hy] at hle
    omega

lemma wideWeightedG_zero {ς : ℝ} {kc : ℕ} (b' : Sites .d2 L → ℝ) (χ : Sites .d2 L → Spinor)
    (u : Fock ↥Iᶜ) (Y : Finset ↥Iᶜ) (hu : ∀ y : ↥Iᶜ, annihilate y u Y = 0) (x : Sites .d2 L) :
    wideWeightedG Iᶜ ς kc b' χ (fun _ => 1) u Y x = 0 := by
  unfold wideWeightedG
  have hext : extendAmp Iᶜ (fun z => annihilate z u Y) = 0 := by
    funext z
    unfold extendAmp
    split_ifs
    · exact hu _
    · rfl
  dsimp only
  rw [hext]
  have h0 : embedConjSpinor χ (0 : Sites .d2 L → ℂ) = 0 := by
    funext z; ext j; simp [embedConjSpinor, embedSpinor]
  rw [h0, directionG_zero_field]
  simp

lemma wideWeightedG_sector {ς : ℝ} {kc : ℕ} (b' : Sites .d2 L → ℝ) (χ : Sites .d2 L → Spinor)
    (h : Fin (Fintype.card (Sites .d2 L) + 1)) (a : TJConf ↥I) (Y : Finset ↥Iᶜ) (x : Sites .d2 L) :
    wideWeightedG Iᶜ ς kc b' χ (fun _ => 1)
        (partialLabelFock I cell ω (realWaveSectorLift f) h a) Y x =
      if (holes a).card + Y.card + 1 = h.val then
        wideWeightedG Iᶜ ς kc b' χ (fun _ => 1)
          (partialLabelFock I cell ω (realWaveLift f) () a) Y x else 0 := by
  by_cases hh : (holes a).card + Y.card + 1 = h.val
  · rw [ite_eq_left hh]
    unfold wideWeightedG
    have hext : extendAmp Iᶜ (fun z => annihilate z
          (partialLabelFock I cell ω (realWaveSectorLift f) h a) Y) =
        extendAmp Iᶜ (fun z => annihilate z (partialLabelFock I cell ω (realWaveLift f) () a) Y) := by
      funext z
      unfold extendAmp
      by_cases hz : z ∈ Iᶜ
      · simp only [dite_eq_left hz, annihilate_sector, ite_eq_left hh]
      · simp only [dite_eq_right hz]
    dsimp only
    rw [hext]
  · rw [ite_eq_right hh]
    exact wideWeightedG_zero b' χ _ Y (fun y => by rw [annihilate_sector, ite_eq_right hh]) x

/-- One exterior bond of the sector lift. -/
lemma wideExteriorPair_sector {ς : ℝ} {kc : ℕ} (b' : Sites .d2 L → ℝ) (χ : Sites .d2 L → Spinor)
    (x y : Sites .d2 L) :
    wideExteriorPair I ς kc b' χ (fun _ => 1) (partialLabelFock I cell ω (realWaveSectorLift f)) x y =
      wideExteriorPair I ς kc b' χ (fun _ => 1) (partialLabelFock I cell ω (realWaveLift f)) x y := by
  unfold wideExteriorPair
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Eq.trans ?_ (Fintype.sum_unique (ι := Unit) _).symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Y _ => ?_
  by_cases hlt : (holes a).card + Y.card + 1 < Fintype.card (Sites .d2 L) + 1
  · rw [Finset.sum_eq_single ⟨(holes a).card + Y.card + 1, hlt⟩]
    · rw [wideWeightedG_sector, wideWeightedG_sector, ite_eq_left rfl, ite_eq_left rfl]
    · intro h _ hne
      have hv : (holes a).card + Y.card + 1 ≠ h.val := fun he => hne (Fin.ext he.symm)
      rw [wideWeightedG_sector, wideWeightedG_sector, ite_eq_right hv, ite_eq_right hv]
      simp [sq2]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hu : ∀ z, wideWeightedG Iᶜ ς kc b' χ (fun _ => 1)
        (partialLabelFock I cell ω (realWaveLift f) default a) Y z = 0 :=
      wideWeightedG_zero b' χ _ Y (annihilate_full a Y hlt)
    rw [hu, hu, sub_self]
    have hsq0 : sq2 (0 : Spinor) = 0 := by simp [sq2]
    rw [hsq0]
    refine Finset.sum_eq_zero fun h _ => ?_
    have hv : (holes a).card + Y.card + 1 ≠ h.val := by have := h.isLt; omega
    rw [wideWeightedG_sector, wideWeightedG_sector, ite_eq_right hv, ite_eq_right hv]
    simp [sq2]

lemma holes_update_card (a : TJConf ↥I) (x : ↥I) (ha : a x = none) (s : Fin 2) (Y : Finset ↥Iᶜ) :
    (holes (Function.update a x (some s))).card + Y.card + 1 = (holes a).card + Y.card := by
  rw [holes_update_some, Finset.card_erase_of_mem (by simp [holes, ha])]
  have hpos : 0 < (holes a).card := Finset.card_pos.mpr ⟨x, by simp [holes, ha]⟩
  omega

/-- One surface bond of the sector lift. -/
lemma crossCost_sector (v : Spinor) (hv : sq2 v = 1) (t : ℂ) (x : ↥I) (y : ↥Iᶜ) :
    (∑ h, crossCost v t x y (partialLabelFock I cell ω (realWaveSectorLift f) h)) =
      crossCost v t x y (partialLabelFock I cell ω (realWaveLift f) ()) := by
  simp only [crossCost_eq v hv]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a x = none
  · simp only [ite_eq_left ha]
    rw [Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · unfold crossSquares
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Y _ => ?_
      have hlt : (holes a).card + Y.card < Fintype.card (Sites .d2 L) + 1 := by
        have := Finset.card_le_univ (Tensor.joinS (regionEquiv I) (holes a) Y)
        rw [Tensor.card_joinS] at this; omega
      rw [Finset.sum_eq_single ⟨(holes a).card + Y.card, hlt⟩]
      · by_cases hy : y ∈ Y
        · simp [hy, partialLabelFock_realWaveSectorLift]
        · simp only [ite_eq_right hy]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [PiLp.smul_apply, smul_eq_mul, annihilate_sector, holes_update_card a x ha s Y,
            ite_true]
          simp only [partialLabelFock_realWaveSectorLift, ite_true]
      · intro h _ hne
        have hv0 : (holes a).card + Y.card ≠ h.val := fun heq => hne (Fin.ext heq.symm)
        by_cases hy : y ∈ Y
        · simp [hy, partialLabelFock_realWaveSectorLift, hv0]
        · simp only [ite_eq_right hy]
          refine Finset.sum_eq_zero fun s _ => ?_
          simp only [PiLp.smul_apply, smul_eq_mul, annihilate_sector, holes_update_card a x ha s Y,
            ite_eq_right hv0]
          simp [partialLabelFock_realWaveSectorLift, hv0]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [PiLp.norm_sq_eq_of_L2, PiLp.smul_apply, smul_eq_mul]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Y _ => ?_
      by_cases hlt : (holes a).card + Y.card + 1 < Fintype.card (Sites .d2 L) + 1
      · rw [Finset.sum_eq_single ⟨(holes a).card + Y.card + 1, hlt⟩]
        · simp [annihilate_sector]
        · intro h _ hne
          have hv0 : (holes a).card + Y.card + 1 ≠ h.val := fun heq => hne (Fin.ext heq.symm)
          simp [annihilate_sector, hv0]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [annihilate_full a Y hlt y, mul_zero, norm_zero, zero_pow (by norm_num)]
        refine Finset.sum_eq_zero fun h _ => ?_
        have hv0 : (holes a).card + Y.card + 1 ≠ h.val := by have := h.isLt; omega
        simp [annihilate_sector, hv0]
  · simp only [ite_eq_right ha, Finset.sum_const_zero]

end Sectors

/-! ### Sets of bonds against the integrands of the crude price -/

section Bonds

variable {p l : ℕ} [NeZero p] (hp : CellParams L p l) (h2l : 2 * l ≤ L) (P : PartDraw .d2 L p l)
  {I : Region .d2 L} (hI_ne : I.Nonempty)
  (hI_cells : ∀ J : CellIndex .d2 p, partCell P J ⊆ I ∨ partCell P J ⊆ Iᶜ)

/-- Near-surface gradient on the bonds of `Y`, summed over holes and interior spins. -/
def gradOn (ς ζ R : ℝ) (kc : ℕ) (I Y : Region .d2 L) (f : Wave .d2 L)
    (ω' : Wall.ExtLabel (Sites .d2 L) (partExtCells P I)) : ℝ :=
  ∑ Yhat : Finset (Sites .d2 L), ∑ τ : Cfg (Sites .d2 L),
    ∑ e ∈ nearSurfaceBonds .d2 L I Y (4 * ζ * R),
      ‖stripField ς ζ R kc P I f ω' Yhat τ e.1 - stripField ς ζ R kc P I f ω' Yhat τ e.2‖ ^ 2

/-- Surface bonds of `Y`, summed over holes. -/
def bondsOn (ς ζ R : ℝ) (kc : ℕ) (I Y : Region .d2 L) (f : Wave .d2 L)
    (ω' : Wall.ExtLabel (Sites .d2 L) (partExtCells P I)) : ℝ :=
  ∑ Yhat : Finset (Sites .d2 L), ∑ e ∈ boundaryBondsIn .d2 L I Y, stripBond ς ζ R kc P I f ω' e Yhat

lemma stripBond_nonneg (ς ζ R : ℝ) (kc : ℕ) (f : Wave .d2 L)
    (ω' : Wall.ExtLabel (Sites .d2 L) (partExtCells P I)) (e : Sites .d2 L × Sites .d2 L)
    (Yhat : Finset (Sites .d2 L)) : 0 ≤ stripBond ς ζ R kc P I f ω' e Yhat := by
  unfold stripBond
  split_ifs
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact le_rfl

/-- The near bonds of `Y` at one label. -/
theorem near_on_le (ς ζ R : ℝ) (kc : ℕ) (Y : Region .d2 L) (f : Wave .d2 L)
    (ω : ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family → Label ↥Iᶜ) :
    (∑ e ∈ nearSurfaceBonds .d2 L I Y (4 * ζ * R),
        wideExteriorPair I ς kc (wideRadius2D ς ζ R I)
          (labelSpinor Iᶜ (exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).index ω) (fun _ => 1)
          (partialLabelFock I (exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).index ω
            (realWaveLift f)) e.1 e.2) ≤
      gradOn P ς ζ R kc I Y f (liftExtLabel hp h2l P hI_ne hI_cells ω) := by
  let F : Finset (Sites .d2 L) × Cfg (Sites .d2 L) → ℝ := fun q =>
    ∑ e ∈ nearSurfaceBonds .d2 L I Y (4 * ζ * R),
      ‖stripField ς ζ R kc P I f (liftExtLabel hp h2l P hI_ne hI_cells ω) q.1 q.2 e.1 -
        stripField ς ζ R kc P I f (liftExtLabel hp h2l P hI_ne hI_cells ω) q.1 q.2 e.2‖ ^ 2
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
    exact Finset.sum_congr rfl fun Y' _ =>
      strip_grad_match hp h2l P hI_ne hI_cells ς ζ R kc f ω a Y' e
  rw [Finset.sum_congr rfl fun e _ => hpair e, Finset.sum_comm]
  change (∑ q : TJConf ↥I × Finset ↥Iᶜ, F (joinHoles I q.1 q.2, intCfg I q.1)) ≤ _
  unfold gradOn
  rw [← Fintype.sum_prod_type', ← Finset.sum_image (f := F)
      (g := fun q : TJConf ↥I × Finset ↥Iᶜ => (joinHoles I q.1 q.2, intCfg I q.1))
      (fun q₁ _ q₂ _ heq => joinHoles_intCfg_injective I heq)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma gradOn_integrable (ς ζ R : ℝ) (kc : ℕ) (Y : Region .d2 L) (f : Wave .d2 L) :
    Integrable (gradOn P ς ζ R kc I Y f)
      (Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I)) :=
  integrable_finsetSum _ fun Yhat _ => crudeQ2D_i_integrand_integrable ς ζ R kc P I Y f Yhat

lemma integral_gradOn (ς ζ R : ℝ) (kc : ℕ) (Y : Region .d2 L) (f : Wave .d2 L) :
    (∫ ω', gradOn P ς ζ R kc I Y f ω' ∂Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I)) =
      crudeQ2D_i ς ζ R kc P I Y f :=
  integral_finsetSum _ fun Yhat _ => crudeQ2D_i_integrand_integrable ς ζ R kc P I Y f Yhat

lemma bondsOn_integrable (ς ζ R : ℝ) (kc : ℕ) (Y : Region .d2 L) (f : Wave .d2 L) :
    Integrable (bondsOn P ς ζ R kc I Y f)
      (Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I)) :=
  integrable_finsetSum _ fun Yhat _ => integrable_finsetSum _ fun e _ =>
    stripBond_integrable P ς ζ R kc f e Yhat

lemma integral_bondsOn (ς ζ R : ℝ) (kc : ℕ) (Y : Region .d2 L) (f : Wave .d2 L) :
    (∫ ω', bondsOn P ς ζ R kc I Y f ω' ∂Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I)) =
      crudeQ2D_ii ς ζ R kc P I Y f := by
  unfold bondsOn crudeQ2D_ii
  rw [integral_finsetSum _ fun Yhat _ => integrable_finsetSum _ fun e _ =>
    stripBond_integrable P ς ζ R kc f e Yhat]
  refine Finset.sum_congr rfl fun Yhat _ => ?_
  rw [integral_finsetSum _ fun e _ => stripBond_integrable P ς ζ R kc f e Yhat]
  exact Finset.sum_congr rfl fun e _ => integral_stripBond P ς ζ R kc f e Yhat

include hp h2l hI_cells in
lemma gradOn_eq_zero_of_leaves (ς ζ R : ℝ) (kc : ℕ) (Y : Region .d2 L) (f : Wave .d2 L)
    (ω' : Wall.ExtLabel (Sites .d2 L) (partExtCells P I))
    (hex : ∃ j : ↥(partExtCells P I), ¬ (ω' j).2 ⊆ Iᶜ) : gradOn P ς ζ R kc I Y f ω' = 0 := by
  have h := stripTermI_eq_zero_of_leaves hp h2l P hI_cells ς ζ R kc f ω' hex
  refine le_antisymm (le_trans ?_ h.le) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine Finset.sum_le_sum fun Yhat _ => Finset.sum_le_sum fun τ _ =>
    Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun _ _ _ => sq_nonneg _
  obtain ⟨hb, ha⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨hb, mem_crudeLayer_iff.mpr
    ⟨Finset.mem_univ _, (mem_crudeLayer_iff.mp ha).2⟩⟩

include hp h2l hI_cells in
lemma bondsOn_eq_zero_of_leaves (ς ζ R : ℝ) (kc : ℕ) (Y : Region .d2 L) (f : Wave .d2 L)
    (ω' : Wall.ExtLabel (Sites .d2 L) (partExtCells P I))
    (hex : ∃ j : ↥(partExtCells P I), ¬ (ω' j).2 ⊆ Iᶜ) : bondsOn P ς ζ R kc I Y f ω' = 0 := by
  have h := stripTermII_eq_zero_of_leaves hp h2l P hI_cells ς ζ R kc f ω' hex
  refine le_antisymm (le_trans ?_ h.le) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    stripBond_nonneg P ς ζ R kc f ω' _ _)
  refine Finset.sum_le_sum fun Yhat _ =>
    Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun _ _ _ =>
      stripBond_nonneg P ς ζ R kc f ω' _ _
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, Finset.mem_univ _⟩

end Bonds

end SquareTJ.Wide.Near
