-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideCellPrice2D
import Mathlib

/-!
# Full cells and their mean over the direction grid, wide window (`SquareTJ.WideCellFull2D`)

The estimates of Sections 13 and 14 of the three-dimensional case, for the direction and the
one-body factor of the wide window in the plane.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Wide.Cell

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.Whitney WeakExchange.Reading
open WeakExchange.GluePrice WeakExchange.HotCubes
open SquareTJ SquareTJ.Statements2D SquareTJ.SurfaceTexture SquareTJ.WideJoin2D SquareTJ.WideCells2D
open SquareTJ.WideFull2D
open HubbardCoexistence HubbardFerro HubbardSurface
open HubbardTexture (sq2)
open scoped BigOperators Matrix InnerProductSpace ComplexConjugate ComplexOrder
open scoped Classical

local instance instDecidableEqSitesWideCellFull2D {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L q l kc : ℕ} [NeZero L] {R w A ρ ζ ς η μ τ : ℝ}
  {K : Cells .d2 L R w} {I N H O Q J J' : Region .d2 L} {P : Finset (Region .d2 L)}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {n : Sites .d2 L → Fin 3 → ℝ} {φ : Sites .d2 L → ℝ} {u : Spinor} {x y z t : Sites .d2 L} {p : Pair .d2 L}

namespace FullCharge
open WeakExchange.FullCharge

/-! ### FullChargeGeometry -/

/-- A single physical reference spin controls the whole box. It comes
from the conjugated measured pair and is independent of the sea grid. -/
theorem regular_off_cap (s : WSide R ζ I τ P ι κ) (H : SpinScales L R w ς ζ η kc)
    (K : Cells .d2 L R w) (ω : ReadSpace I τ P ι)
    (hf : (s.pair ω).eFull R η Iᶜ (K.large z))
    (hfar : K.box z ⊆ away .d2 (2*R) (s.nonfull K η ω)) :
    ∃ v : Fin 3 → ℝ, ∀ i : SpinGrid.Index w, 3/w < vecNorm (v + SpinGrid.dir w i) →
      HotRegular.IsRegularCell K ζ (blochVec (SpinGrid.spin w i)) I
        (s.nonfull K η ω) (s.dir ς kc ω) z := by
  obtain ⟨v,hv,hspin⟩ := s.full_spin hf
  have hw := H.hw
  have hw0 : 0 < w := by linarith
  have hr := zero_lt_one.trans_le H.hR
  refine ⟨v,fun i hi => ⟨hfar,?_⟩⟩
  intro x hx _ hd
  have hxx : (torusMaxDist x x : ℝ)/R ≤ w/16 := by
    rw [torusMaxDist_self',Nat.cast_zero,zero_div]
    positivity
  have hn : vecNorm (s.dir ς kc ω x - v) ≤ 3/w^3 :=
    s.near_direction H hv hspin (near_box hr (by linarith) hx hxx) hd
  have hs : 3/w^3 ≤ 1/w := by
    field_simp
    nlinarith
  have hh := (abs_le.mp (abs_vecNorm_sub_le (s.dir ς kc ω x + SpinGrid.dir w i)
    (v + SpinGrid.dir w i))).1
  rw [add_sub_add_right_eq_sub] at hh
  rw [SpinGrid.spin_dir hw0 i,mul_comm,← div_le_iff₀ hw0]
  linarith only [hh,hi,hn,hs,show 3/w = 1/w + 2/w by ring]

/-! ### FullChargeCap -/

theorem spatial_le (s : WSide R ζ I τ P ι κ) (H : SpinScales L R w ς ζ η kc)
    (hζ : 3*ζ+1/R ≤ w) (hμ : |μ - kappaConst .d2| ≤ 1) (hu : sq2 u = 1)
    (K : Cells .d2 L R w) (ω : ReadSpace I τ P ι) (l : ℕ) (z : Sites .d2 L) :
    boxSpatial K μ (freeRate .d2 l) u I (s.nonfull K η ω) P (s.dir ς kc ω) z ≤
      spatialFactor .d2 * w^Dim.d2.toNat := by
  have hr := zero_lt_one.trans_le H.hR
  have hw : 0 < w := by linarith only [H.hw]
  have hp : highPrice .d2 μ ≤ exchangeDensity Dim.d2.toNat + 64 * Dim.d2.toNat * edgeCap .d2 :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (HotRegular.seaCap_le_sixty_four .d2 hμ) (Nat.cast_nonneg _))
      (edgeCap_pos .d2).le)
  have h0 := (s.box_cap H K ω hζ hu (le_refl 0) μ z).trans
    (mul_le_mul_of_nonneg_right hp (pow_nonneg hw.le _))
  have hf := free_loss_le K hr hw l (freeBand R w I (s.nonfull K η ω) P) z
  unfold spatialFactor
  rw [add_mul]
  refine le_trans (le_of_eq ?_) (add_le_add h0 hf)
  unfold boxSpatial vol
  ring

/-- Direction-uniform bound, also valid on touching cells. The only
smallness thresholds are obtained from the measured full-cell theorem. -/
theorem volume_thresholds {c : ℝ} (hw : 24 ≤ w) (hς : 0 < ς)
    (hs : ς < 1) (hc : 0 < c) (hc' : c ≤ 1/100) :
    let ζ := c/w
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 1 ≤ R₀ ∧
      ∀ {L : ℕ} [NeZero L] {R η μ : ℝ},
        R₀ ≤ R → 80*w*R ≤ (L:ℝ) → η ≤ η₀ → |μ - kappaConst .d2| ≤ δ →
        ∀ {kc : ℕ}, SpinScales L R w ς ζ η kc →
        ∀ {I : Region .d2 L} {P : Finset (Region .d2 L)} {τ : ℝ} {ι κ : Type}
          [Fintype ι] [DecidableEq ι] [Fintype κ] (s : WSide R ζ I τ P ι κ)
          (K : Cells .d2 L R w) {u : Spinor}, sq2 u = 1 →
          ∀ (ω : ReadSpace I τ P ι) (l : ℕ) (z : Sites .d2 L),
            (s.pair ω).eFull R η Iᶜ (K.large z) →
            s.localCost ς μ η (freeRate .d2 l) kc u K ω z ≤
              s.mass ω * (volumeFactor .d2 * w^Dim.d2.toNat) := by
  intro ζ
  have hw2 : 2 ≤ w := by linarith
  obtain ⟨η₀,δ,R₀,he,hδ,hR₀,hfull⟩ := wide_full_measured_price_2d hw2 hς hs.le hc hc'
  refine ⟨η₀,min 1 δ,R₀,he,lt_min zero_lt_one hδ,hR₀,?_⟩
  intro L _ R η μ hR hL hη hμ kc H I P τ ι κ _ _ _ s K u hu ω l z hf
  obtain ⟨hm,hm'⟩ := le_min_iff.mp hμ
  have hr := zero_lt_one.trans_le H.hR
  have hζ : 3*ζ+1/R ≤ w := by
    have hz : ζ ≤ 1/200 := by
      dsimp only [ζ]
      rw [div_le_iff₀ (by linarith : 0 < w)]
      linarith
    linarith only [hz,hw,(div_le_one hr).mpr H.hR]
  have hm0 : 0 ≤ s.mass ω := nsqSide_nonneg _
  let Y := K.box z ∩ deepSites R w ζ I
  have hy : Y ⊆ K.box z ∩ away .d2 (4*ζ*R) (Iᶜ)ᶜ :=
    Finset.inter_subset_inter_left (deep_away s.nonempty hr)
  have hmpr := hfull hR hL hη hm' H.divides H.lower H.upper s K ω z hf Y hy
  have hb := bulk_le K hr hw2 (z := z) (Y := Y) Finset.inter_subset_left I
    (s.nonfull K η ω)
  have hw' : (1:ℝ) ≤ w^Dim.d2.toNat := one_le_pow₀ (by linarith)
  have hkeep := hmpr.trans (mul_le_mul_of_nonneg_left (add_le_add hb hw') hm0)
  have hsea := mul_le_mul_of_nonneg_left (spatial_le s H hζ hm hu K ω l z) hm0
  unfold WSide.localCost sideWideLocalCost Side.retention volumeFactor
  exact (add_le_add hkeep hsea).trans_eq (by ring)


/-- The regular full cell of the plane, with the wide direction. -/
theorem regular_thresholds {c : ℝ} (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1) (hc : 0 < c)
    (hc' : c ≤ 1/100) :
    let ζ := c/w
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 1 ≤ R₀ ∧
      ∀ {L : ℕ} [NeZero L] {R η μ : ℝ},
        R₀ ≤ R → 80*w*R ≤ (L:ℝ) → η ≤ η₀ → |μ - kappaConst .d2| ≤ δ →
        ∀ {q l kc : ℕ}, q ≤ L → 2*q < L → w*R ≤ (q:ℝ) → SpinScales L R w ς ζ η kc →
        ∀ {I : Region .d2 L} {P : Finset (Region .d2 L)} {τ A : ℝ} {ι κ : Type}
          [Fintype ι] [DecidableEq ι] [Fintype κ] (s : WSide R ζ I τ P ι κ)
          (K : Cells .d2 L R w) {u : Spinor}, sq2 u = 1 →
          (∀ z : Sites .d2 L, ∀ j : Fin Dim.d2.toNat, ((planes .d2 I (cube q z) j).card:ℝ) ≤ A) →
          ∀ (ω : ReadSpace I τ P ι) (z : Sites .d2 L),
            (s.pair ω).eFull R η Iᶜ (K.large z) →
            HotRegular.IsRegularCell K ζ (blochVec u) I (s.nonfull K η ω) (s.dir ς kc ω) z →
            s.localCost ς μ η (freeRate .d2 l) kc u K ω z ≤
              s.mass ω * (HotRegular.regularFullCellConst .d2 * (1+A) * w^(Dim.d2.toNat-2)) := by
  intro ζ
  have hw2 : 2 ≤ w := by linarith
  have hw0 : 0 < w := by linarith
  obtain ⟨η₁,δ₁,R₁,hη₁,hδ₁,hR₁,hfull⟩ := wide_full_measured_price_2d hw2 hς hs.le hc hc'
  refine ⟨η₁,min 1 δ₁,max (2/ζ) R₁,hη₁,lt_min zero_lt_one hδ₁,hR₁.trans (le_max_right _ _),?_⟩
  intro L _ R η μ hR hL hη hμ q l kc hqL h2q hwq H I P τ A ι κ _ _ _ s K u hu hp ω z hf hreg
  have hRζ : 2/ζ ≤ R := (le_max_left _ _).trans hR
  have hR' : R₁ ≤ R := (le_max_right _ _).trans hR
  have hμ₁ : |μ - kappaConst .d2| ≤ 1 := hμ.trans (min_le_left _ _)
  have hμ₂ : |μ - kappaConst .d2| ≤ δ₁ := hμ.trans (min_le_right _ _)
  have hζ0 : 0 < ζ := div_pos hc hw0
  have hR1 : 1 ≤ R := H.hR
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  rw [localCost_eq_mass_mul_cellCollarExcess s l kc hR1 hw2 hζ0 hu K ω z]
  let Y := K.box z ∩ away .d2 (4*ζ*R) I
  let φ := s.retention K η ω
  have hY : Y ⊆ K.box z ∩ away .d2 (4*ζ*R) (Iᶜ)ᶜ := by
    simp only [Y,compl_compl]; exact Finset.Subset.rfl
  have hmp := hfull hR' hL hη hμ₂ H.divides H.lower H.upper s K ω z hf Y hY
  have heq : sideWideMeasuredPrice s ς ζ R μ kc ω Y φ =
      s.mass ω * cellHoleExcess K ζ μ I (factor ς ζ R kc I (s.pair ω)) φ z :=
    measuredPrice_eq s hR0.le ς μ kc ω Y φ
  dsimp only at hmp
  rw [heq] at hmp
  have h3 : 3*ζ+1/R ≤ w := by
    have hz : ζ ≤ 1/200 := by
      dsimp only [ζ]; rw [div_le_iff₀ hw0]; linarith
    linarith [(div_le_one hR0).mpr hR1]
  have hstep : ∀ x ∈ K.box z ∩ Iᶜ, rescaledDist R I x ≤ 5*w → ∀ a : Fin Dim.d2.toNat,
      (seaWeightOne R w (blochVec u) I (s.nonfull K η ω) (s.dir ς kc ω) x ≠ 0 ∨
        seaWeightOne R w (blochVec u) I (s.nonfull K η ω) (s.dir ς kc ω) (x + Pi.single a 1) ≠ 0) →
      R * vecNorm (s.dir ς kc ω (x + Pi.single a 1) - s.dir ς kc ω x) ≤ 3/w^3 := by
    intro x hx hu5 a hψ
    have hxo : x ∈ outerBand R w I := Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hx).2,hu5⟩
    have hgt : w < rescaledDist R I x ∨ w < rescaledDist R I (x + Pi.single a 1) := by
      rcases hψ with h|h
      · refine Or.inl ?_
        by_contra hle; push Not at hle
        exact h (seaWeightOne_of_le_w hw0 _ _ _ hle)
      · refine Or.inr ?_
        by_contra hle; push Not at hle
        exact h (seaWeightOne_of_le_w hw0 _ _ _ hle)
    have hg1 : gWeight R (s.nonfull K η ω) x = 1 :=
      gWeight_eq_one_of_far hR0 (Finset.mem_filter.mp (hreg.1 (Finset.mem_inter.mp hx).1)).2
    rw [vecNorm_sub_comm]
    exact wide_dir_step_2d s H K ω h3 hxo a hgt (Or.inl (by rw [hg1]; exact one_ne_zero))
  have hcancel := HotRegular.regularCell_targetBulk_add_sea_add_exchange_le_pow (l := l)
    hqL h2q hw2 hc (hc'.trans (by norm_num)) hRζ hwq
    le_rfl (by simp; positivity) (seaCap_nonneg .d2 μ)
    K hu (Or.inl s.nonempty) hp (WSide.dir_unit s ς kc ω) P hreg hstep
  have hρ := HotRegular.seaCap_le_sixty_four .d2 hμ₁
  have hfac := HotRegular.regularCancelFactor_mono .d2 hρ
  have hA : 0 ≤ A := (Nat.cast_nonneg _).trans (hp 0 ⟨0,by decide⟩)
  have hm0 : 0 ≤ s.mass ω := nsqSide_nonneg _
  have hcm := mul_le_mul_of_nonneg_left hcancel hm0
  have hw1 : (1:ℝ) ≤ 1 * (1+A) * w^(Dim.d2.toNat-2) := by simp [Dim.toNat]; exact hA
  unfold cellCollarExcess HotRegular.regularFullCellConst HotRegular.regularFullCellFactor
  have hcap : HotRegular.regularCancelFactor .d2 (seaCap .d2 μ) * (1+A) * w^(Dim.d2.toNat-2) ≤
      HotRegular.regularCancelFactor .d2 64 * (1+A) * w^(Dim.d2.toNat-2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (by linarith)) (pow_nonneg hw0.le _)
  have h1 := mul_le_mul_of_nonneg_left hcap hm0
  have h2 := mul_le_mul_of_nonneg_left hw1 hm0
  dsimp only [Y,φ,Side.retention] at hmp hcm ⊢
  linarith [hmp,hcm,h1,h2]

/-! ### FullChargeMean -/

/-- One threshold choice works simultaneously for every exterior, reading,
partition and active full cell. The second conclusion is needed only away
from the original nonfull region. -/
def CellBounds (L : ℕ) [NeZero L] (R w ς ζ η μ : ℝ) (q kc : ℕ) : Prop :=
  ∀ {I : Region .d2 L} {P : Finset (Region .d2 L)} {τ A : ℝ} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] (s : WSide R ζ I τ P ι κ)
    (K : Cells .d2 L R w) (l : ℕ),
    (∀ t : Sites .d2 L, ∀ j : Fin Dim.d2.toNat, ((planes .d2 I (cube q t) j).card:ℝ) ≤ A) →
    ∀ (ω : ReadSpace I τ P ι) (z : Sites .d2 L),
      (s.pair ω).eFull R η Iᶜ (K.large z) →
      let f := fun i => s.localCost ς μ η (freeRate .d2 l) kc (SpinGrid.spin w i) K ω z
      (∀ i, f i ≤ s.mass ω * (volumeFactor .d2 * w^Dim.d2.toNat)) ∧
      (K.box z ⊆ away .d2 (2*R) (origNonFullRegion K η I (s.pair ω)) →
        (SpinGrid.law w).mean f ≤ s.mass ω * (priceFactor .d2 A * w^(Dim.d2.toNat-2)))

theorem cell_thresholds (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1)
    (hζ : 0 < ζ) (hζw : ζ*w ≤ 1/100) :
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 2 ≤ R₀ ∧ 2*η₀ < rhoStarConst .d2 ∧ δ ≤ 1 ∧
      2/ζ ≤ R₀ ∧
      ∀ {L q kc : ℕ} [NeZero L] {R η μ : ℝ},
        R₀ ≤ R → 40*w*R ≤ (q:ℝ) → 2*q < L → η ≤ η₀ → |μ - kappaConst .d2| ≤ δ →
        SpinScales L R w ς ζ η kc → CellBounds L R w ς ζ η μ q kc := by
  have hw0 : 0 < w := by linarith
  obtain ⟨e₁,δ₁,r₁,he₁,hδ₁,_,hvol⟩ :=
    volume_thresholds hw hς hs (mul_pos hζ hw0) hζw
  obtain ⟨e₂,δ₂,r₂,he₂,hδ₂,_,hreg⟩ :=
    regular_thresholds hw hς hs (mul_pos hζ hw0) hζw
  rw [mul_div_cancel_right₀ ζ hw0.ne'] at hvol hreg
  have hρ := Sec1.rhoStarConst_pos .d2
  refine ⟨min (rhoStarConst .d2 / 4) (min e₁ e₂),min 1 (min δ₁ δ₂),
    max 2 (max (2/ζ) (max r₁ r₂)),by positivity,by positivity,le_max_left _ _,
    ?_,min_le_left _ _,(le_max_left _ _).trans (le_max_right _ _),?_⟩
  · linarith only [hρ,min_le_left (rhoStarConst .d2 / 4) (min e₁ e₂)]
  intro L q kc _ R η μ hR hq h2q hη hμ H
  obtain ⟨hr,_,hr₁,hr₂⟩ := (show 2 ≤ R ∧ 2/ζ ≤ R ∧ r₁ ≤ R ∧ r₂ ≤ R by
    simpa only [max_le_iff] using hR)
  obtain ⟨_,hη₁,hη₂⟩ := (show η ≤ rhoStarConst .d2 / 4 ∧ η ≤ e₁ ∧ η ≤ e₂ by
    simpa only [le_min_iff] using hη)
  obtain ⟨_,hm₁,hm₂⟩ := (show |μ-kappaConst .d2| ≤ 1 ∧ |μ-kappaConst .d2| ≤ δ₁ ∧
    |μ-kappaConst .d2| ≤ δ₂ by simpa only [le_min_iff] using hμ)
  have hL : 80*w*R ≤ (L:ℝ) := by
    have ht : 2*(q:ℝ) < L := by exact_mod_cast h2q
    linarith only [ht,hq]
  have hwq : w*R ≤ (q:ℝ) := by linarith only [hq,Nat.cast_nonneg (α := ℝ) q]
  intro I P τ A ι κ _ _ _ s K l hp ω z hf f
  have hv (i : SpinGrid.Index w) : f i ≤ s.mass ω * (volumeFactor .d2 * w^Dim.d2.toNat) :=
    hvol hr₁ hL hη₁ hm₁ H s K (SpinGrid.spin_unit w i) ω l z hf
  refine ⟨hv,fun hfar => ?_⟩
  rw [← HotRegular.nonfull_eq_origNonFullRegion] at hfar
  obtain ⟨v,hv'⟩ := regular_off_cap s H K ω hf hfar
  have ha := planes_nonneg hp
  have hg := HotRegular.regularFullCellConst_pos .d2
  unfold FullCharge.priceFactor
  refine mean_cap_le .d2 hw0 (nsqSide_nonneg _) (by positivity)
    (volumeFactor_pos .d2).le f v hv fun i hi => ?_
  exact hreg hr₂ hL hη₂ hm₂ (l := l) (by omega) h2q hwq H s K (SpinGrid.spin_unit w i)
    hp ω z hf (hv' i hi)

/-! ### FullChargeSum -/

/-- First sum before imposing any thickness hypothesis on the exterior. -/
theorem mean_full_le_adjacent (s : WSide R ζ I τ P ι κ) (K : Cells .d2 L R w)
    (hw : 0 < w) (hb : CellBounds L R w ς ζ η μ q kc)
    (hp : ∀ t : Sites .d2 L, ∀ j : Fin Dim.d2.toNat, ((planes .d2 I (cube q t) j).card:ℝ) ≤ A)
    (ω : ReadSpace I τ P ι) (l : ℕ) :
    (SpinGrid.law w).mean (fun i => ∑ z ∈ fullBoxes K η I (s.pair ω),
      s.localCost ς μ η (freeRate .d2 l) kc (SpinGrid.spin w i) K ω z) ≤
      s.mass ω * (priceFactor .d2 A * w^(Dim.d2.toNat-2) * (fullBoxes K η I (s.pair ω)).card +
        volumeFactor .d2 * w^Dim.d2.toNat * (adjacentFull K η I (s.pair ω)).card) := by
  let F := fullBoxes K η I (s.pair ω)
  let T (z : Sites .d2 L) := ¬ K.box z ⊆ away .d2 (2*R) (origNonFullRegion K η I (s.pair ω))
  let C := s.mass ω * (priceFactor .d2 A * w^(Dim.d2.toNat-2))
  let B := s.mass ω * (volumeFactor .d2 * w^Dim.d2.toNat)
  have hm : 0 ≤ s.mass ω := nsqSide_nonneg _
  have hc : 0 ≤ C := mul_nonneg hm
    (mul_nonneg (priceFactor_pos .d2 (planes_nonneg hp)).le (pow_nonneg hw.le _))
  rw [Law.mean_sum]
  calc
    _ ≤ ∑ z ∈ F, (C + if T z then B else 0) := by
      refine Finset.sum_le_sum fun z hz => ?_
      obtain ⟨hv,hr⟩ := hb s K l hp ω z (Finset.mem_filter.mp hz).2
      by_cases h : T z
      · rw [ite_eq_left h]
        exact ((SpinGrid.law w).mean_const_le fun i _ => hv i).trans (le_add_of_nonneg_left hc)
      rw [ite_eq_right h,add_zero]
      exact hr (not_not.mp h)
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
        nsmul_eq_mul,nsmul_eq_mul]
      have ht : F.filter T = adjacentFull K η I (s.pair ω) := rfl
      rw [ht]
      unfold C B F
      ring

/-- The active full-cell sum after the direction average. The same grid
index is used in all summands. The coefficient of each bad box already

includes the maximum multiplicity of the assignment. -/
theorem mean_full_le (s : WSide R ζ I τ P ι κ) (K : Cells .d2 L R w)
    (hr : 1 ≤ R) (hw : 24 ≤ w) (hq : 40*w*R ≤ (q:ℝ))
    (ht : ThickBoxes .d2 q Iᶜ) (he : 2*η < rhoStarConst .d2)
    (hb : CellBounds L R w ς ζ η μ q kc)
    (hp : ∀ t : Sites .d2 L, ∀ j : Fin Dim.d2.toNat, ((planes .d2 I (cube q t) j).card:ℝ) ≤ A)
    (ω : ReadSpace I τ P ι) (l : ℕ) :
    (SpinGrid.law w).mean (fun i =>
      ∑ z ∈ (activeBoxes K I).filter (fun z => (s.pair ω).eFull R η Iᶜ (K.large z)),
        s.localCost ς μ η (freeRate .d2 l) kc (SpinGrid.spin w i) K ω z) ≤
      s.mass ω * (priceFactor .d2 A * w^(Dim.d2.toNat-2) * (fullBoxes K η I (s.pair ω)).card +
        badFactor .d2 w * (badBoxes K η I (s.pair ω)).card) := by
  have hw0 : 0 < w := by linarith
  have hm : 0 ≤ s.mass ω := nsqSide_nonneg _
  refine (mean_full_le_adjacent s K hw0 hb hp ω l).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hm)
  have hv := volumeFactor_pos .d2
  have ha := Nat.cast_le (α := ℝ) |>.mpr (card_adjacentFull_le K hr hw hq ht he (s.pair ω))
  rw [Nat.cast_mul] at ha
  unfold badFactor
  rw [mul_assoc (volumeFactor .d2 * w^Dim.d2.toNat)]
  exact mul_le_mul_of_nonneg_left ha (by positivity)

/-! ### FullChargeSurface -/

theorem mean_full_le_surface (s : WSide R ζ I τ P ι κ) (K : Cells .d2 L R w)
    (hr : 2 ≤ R) (hw : 24 ≤ w) (hq : 40*w*R ≤ (q:ℝ)) (h2q : 2*q < L)
    (ht : ThickBoxes .d2 q Iᶜ) (he : 2*η < rhoStarConst .d2)
    (hb : CellBounds L R w ς ζ η μ q kc)
    (hp : ∀ t : Sites .d2 L, ∀ j : Fin Dim.d2.toNat, ((planes .d2 I (cube q t) j).card:ℝ) ≤ A)
    (hloc : ExceptionMap.Localized R w q O I)
    (ω : ReadSpace I τ P ι) (l : ℕ) :
    (SpinGrid.law w).mean (fun i =>
      ∑ z ∈ (activeBoxes K I).filter (fun z => (s.pair ω).eFull R η Iᶜ (K.large z)),
        s.localCost ς μ η (freeRate .d2 l) kc (SpinGrid.spin w i) K ω z) ≤
      s.mass ω * ∑ t ∈ surfaceCubes .d2 q O,
        (badFactor .d2 w * badSample K η q I (s.pair ω) t +
          areaFactor .d2 A / w * ((q:ℝ)/R)^(Dim.d2.toNat-1)) := by
  have hr0 : 0 < R := by linarith
  have hw0 : 0 < w := by linarith
  have hq0 : 0 < q := Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) hq)
  have h6 : 6*w*R ≤ (q:ℝ) := by linarith only [hq,Nat.cast_nonneg (α := ℝ) q]
  have hm : 0 ≤ s.mass ω := nsqSide_nonneg _
  exact (mean_full_le s K (by linarith) hw hq ht he hb hp ω l).trans
    (mul_le_mul_of_nonneg_left (count_le_surface K η (s.pair ω) hr (by linarith)
      h6 h2q hp fun _ ha => ExceptionMap.exists_surface_cube K hr0 hq0 s.nonempty hloc ha) hm)

end FullCharge

end SquareTJ.Wide.Cell
