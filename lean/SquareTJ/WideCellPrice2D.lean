-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideCellHole2D
import Mathlib

/-!
# Bad and empty cells, wide window (`SquareTJ.WideCellPrice2D`)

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

local instance instDecidableEqSitesWideCellPrice2D {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L q l kc : ℕ} [NeZero L] {R w A ρ ζ ς η μ τ : ℝ}
  {K : Cells .d2 L R w} {I N H O Q J J' : Region .d2 L} {P : Finset (Region .d2 L)}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {n : Sites .d2 L → Fin 3 → ℝ} {φ : Sites .d2 L → ℝ} {u : Spinor} {x y z t : Sites .d2 L} {p : Pair .d2 L}

namespace FullKeepMany
open WeakExchange.FullKeepMany

/-! ### FullKeepManyPrice -/

/-- Shared non-full estimate for the original and enlarged non-full regions. -/
theorem nonfull_collar_le (g : Geometry K I P q l A) (s : Scales I R ς ζ μ kc)
    (hu : sq2 u = 1) (hn : ∀ t, vecNormSq (n t) = 1) (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64)
    (c : Cutoff R w I N φ) (hsub : K.box z ⊆ N) (p : Pair .d2 L) :
    cellCollarExcess K l ζ μ 0 ρ I (factor ς ζ R kc I p) φ
      (seaWeightOne R w (blochVec u) I N n) (turnedDirOne R w u I n)
      (antiferroCells R w I N P) z ≤
    hotSimpleConst .d2 (ς/16) ζ 16 * p.localTrace (K.large z ∩ Iᶜ) +
      3 * nonFullSeaExConst .d2 * (1+A) * w^(Dim.d2.toNat-1) := by
  rw [cellCollarExcess,add_assoc]
  exact add_le_add (hole_le s (by linarith only [g.hw]) c K z p)
    (spatial_le g hu hn hρ h64 hsub)

/-- The E-bad price uses the exterior trace on the enlarged box. -/
theorem bad_collar_le (g : Geometry K I P q l A) (s : Scales I R ς ζ μ kc)
    (hu : sq2 u = 1) (hn : ∀ t, vecNormSq (n t) = 1) (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64)
    (c : Cutoff R w I N φ) (hN : origNonFullRegion K η I p ⊆ N)
    (hz : z ∈ activeCells K I) (hb : p.eBad R η Iᶜ (K.large z)) :
    cellCollarExcess K l ζ μ 0 ρ I (factor ς ζ R kc I p) φ
      (seaWeightOne R w (blochVec u) I N n) (turnedDirOne R w u I n)
      (antiferroCells R w I N P) z ≤
    badFactor .d2 w (ς/16) ζ A * (1 + p.localTrace (K.large z ∩ Iᶜ)) := by
  refine (nonfull_collar_le g s hu hn hρ h64 c (box_subset hz hb.1 hN) p).trans ?_
  have hA := g.A_nonneg
  have hw : 0 < w := by linarith only [g.hw]
  have := nonFullSeaExConst_pos .d2
  have ht : 0 ≤ 3 * nonFullSeaExConst .d2 * (1+A) * w^(Dim.d2.toNat-1) := by positivity
  unfold badFactor
  linarith only [hotSimpleConst_nonneg .d2 (ς/16) ζ 16,
    mul_nonneg ht (p.localTrace_nonneg (K.large z ∩ Iᶜ))]

/-- No charge for holes off the shell. In particular the order w^(.d2-1)
term is paid only on boxes counted by the empty-shell statistic. -/
theorem empty_collar_le (g : Geometry K I P q l A) (s : Scales I R ς ζ μ kc)
    (hu : sq2 u = 1) (hn : ∀ t, vecNormSq (n t) = 1) (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64)
    (c : Cutoff R w I N φ) (hN : origNonFullRegion K η I p ⊆ N)
    (hz : z ∈ activeCells K I) (he : p.eEmpty η Iᶜ (K.large z))
    (hvol : 1 ≤ vol .d2 R (K.large z ∩ Iᶜ)) (hη : η ≤ tolerance .d2 (ς/16) ζ) :
    cellCollarExcess K l ζ μ 0 ρ I (factor ς ζ R kc I p) φ
      (seaWeightOne R w (blochVec u) I N n) (turnedDirOne R w u I n)
      (antiferroCells R w I N P) z ≤ emptyPrice K I A l z := by
  obtain ⟨hsep,hsmall⟩ := tolerance_spec hη
  have hsub := box_subset hz (fun hf => p.not_eFull_and_eEmpty hvol hsep ⟨hf,he⟩) hN
  have hw : 1 ≤ w := by linarith only [g.hw]
  have hr : 1 ≤ R := by linarith only [g.hR]
  unfold emptyPrice
  split
  · refine (nonfull_collar_le g s hu hn hρ h64 c hsub p).trans ?_
    have hh := (mul_le_mul_of_nonneg_left he (hotSimpleConst_nonneg .d2 (ς/16) ζ 16)).trans hsmall
    unfold shellFactor
    linarith only [hh,one_le_pow₀ hw (n := Dim.d2.toNat-1),
      remainder_nonneg .d2 (zero_lt_one.trans_le hr) (zero_lt_one.trans_le hw) l]
  · next hs =>
    rw [cellCollarExcess,add_assoc,hole_off_shell hr s.hζ hsub hs c,zero_add,zero_add]
    exact spatial_off_shell g hu hn hρ h64 hsub hs

/-! ### FullKeepManyHot -/

/-- The actual modified excess on the measured side, with arbitrary
normalized one-body input and direction field. -/
def hotPrice (K : Cells .d2 L R w) (l q kc : ℕ) (ς ζ η μ ρ : ℝ) (u : Spinor)
    (I H : Region .d2 L) (p : Pair .d2 L) (n : Sites .d2 L → Fin 3 → ℝ)
    (P : Finset (Region .d2 L)) (z : Sites .d2 L) :=
  let N := origNonFullRegion K η I p
  cellCollarExcess K l ζ μ 0 ρ I (factor ς ζ R kc I p) (hotKeepWeight K q I N H)
    (hotSeaWeightOne K q (blochVec u) I N n H) (turnedDirOne R w u I n)
    (antiferroCells R w I (hotNonFullRegion K q I N H) P) z

theorem bad_hot_le (g : Geometry K I P q l A) (sc : Scales I R ς ζ μ kc)
    (hu : sq2 u = 1) (hn : ∀ t, vecNormSq (n t) = 1) (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64)
    (H : Region .d2 L) (hz : z ∈ activeCells K I) (hb : p.eBad R η Iᶜ (K.large z)) :
    hotPrice K l q kc ς ζ η μ ρ u I H p n P z ≤
      badFactor .d2 w (ς/16) ζ A * (1 + p.localTrace (K.large z ∩ Iᶜ)) :=
  bad_collar_le g sc hu hn hρ h64
    (hot_cutoff (by linarith only [g.hR]) (by linarith only [g.hw]) K q I
      (origNonFullRegion K η I p) H) Finset.subset_union_left hz hb

theorem empty_hot_le (g : Geometry K I P q l A) (sc : Scales I R ς ζ μ kc)
    (hu : sq2 u = 1) (hn : ∀ t, vecNormSq (n t) = 1) (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64)
    (H : Region .d2 L) (hz : z ∈ activeCells K I) (he : p.eEmpty η Iᶜ (K.large z))
    (hvol : 1 ≤ vol .d2 R (K.large z ∩ Iᶜ)) (hη : η ≤ tolerance .d2 (ς/16) ζ) :
    hotPrice K l q kc ς ζ η μ ρ u I H p n P z ≤ emptyPrice K I A l z :=
  empty_collar_le g sc hu hn hρ h64
    (hot_cutoff (by linarith only [g.hR]) (by linarith only [g.hw]) K q I
      (origNonFullRegion K η I p) H) Finset.subset_union_left hz he hvol hη

/-- A box wholly served by hot cubes incurs no local trace cost,
even for an E-bad input. -/
theorem inside_hot_le (g : Geometry K I P q l A) (hi : I.Nonempty)
    (hu : sq2 u = 1) (hn : ∀ t, vecNormSq (n t) = 1) (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64)
    (hz : z ∈ activeCells K I) (hot : InsideHot K q I H z)
    (hζR : 1 ≤ ζ*R) (ς η μ : ℝ) (kc : ℕ) (p : Pair .d2 L) :
    hotPrice K l q kc ς ζ η μ ρ u I H p n P z ≤
      3 * nonFullSeaExConst .d2 * (1+A) * w^(Dim.d2.toNat-1) := by
  have hr : 1 ≤ R := by linarith only [g.hR]
  have hw : 1 ≤ w := by linarith only [g.hw]
  unfold hotPrice
  rw [cellCollarExcess,hot.hole_zero hi hr hw hζR,zero_add]
  exact spatial_le g hu hn hρ h64
    (hot.box_subset hz (zero_lt_one.trans_le hr) (zero_lt_one.trans_le hw) (origNonFullRegion K η I p))

/-! ### FullKeepManySmall -/

private lemma small_le_shell (g : Geometry K I P q l A) :
    1 + 4 * Dim.d2.toReal ≤ shellFactor .d2 A * w^(Dim.d2.toNat-1) := by
  have hn := nonFullSeaExConst_pos .d2
  have hl := mul_le_mul_of_nonneg_left (show 1 ≤ 1+A by linarith only [g.A_nonneg]) hn.le
  have hd : Dim.d2.toReal = (Dim.d2.toNat : ℝ) := by norm_num [Dim.toReal,Dim.toNat]
  have hd' : 16 * (Dim.d2.toNat:ℝ) ≤ nonFullSeaExConst .d2 := by
    have := seaThetaGradConst_pos .d2
    unfold nonFullSeaExConst
    exact le_trans (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4))
      (le_add_of_nonneg_right (by positivity))
  refine le_trans ?_ (le_mul_of_one_le_right (shellFactor_pos g.A_nonneg .d2).le
    (one_le_pow₀ (by linarith only [g.hw] : 1 ≤ w)))
  unfold shellFactor
  linarith only [hd,hd',hl,hn]

/-- Active empty boxes of either construction, including boxes with a
small exterior sliver for which E-full and E-empty need not be disjoint. -/
theorem empty_collar_le_active {φ : Sites .d2 L → ℝ} (g : Geometry K I P q l A)
    (sc : Scales I R ς ζ μ kc) (hu : sq2 u = 1) (hn : ∀ t, vecNormSq (n t) = 1)
    (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64) (c : Cutoff R w I N φ)
    (hN : origNonFullRegion K η I p ⊆ N) (hz : z ∈ activeCells K I)
    (he : p.eEmpty η Iᶜ (K.large z)) (hη : η ≤ tolerance .d2 (ς/16) ζ) :
    cellCollarExcess K l ζ μ 0 ρ I (factor ς ζ R kc I p) φ
      (seaWeightOne R w (blochVec u) I N n) (turnedDirOne R w u I n)
      (antiferroCells R w I N P) z ≤ emptyPrice K I A l z := by
  rcases le_or_gt 1 (vol .d2 R (K.large z ∩ Iᶜ)) with hv|hv
  · exact empty_collar_le g sc hu hn hρ h64 c hN hz he hv hη
  obtain ⟨_,x,hx,hi,_⟩ := Finset.mem_filter.mp hz
  have hs : MeetsShell K I z :=
    ⟨x,hx,hi,Or.inl (le_of_not_gt fun h => hv.not_ge (vol_of_deep g hx h))⟩
  have hh := (hole_le sc (by linarith only [g.hw]) c K z p).trans
    ((mul_le_mul_of_nonneg_left he (hotSimpleConst_nonneg .d2 (ς/16) ζ 16)).trans (tolerance_spec hη).2)
  rw [cellCollarExcess,add_assoc,emptyPrice,ite_eq_left hs]
  refine (add_le_add hh (small_spatial g hv ρ u N n)).trans ?_
  exact (small_le_shell g).trans (le_add_of_nonneg_right
    (remainder_nonneg .d2 (by linarith only [g.hR]) (by linarith only [g.hw]) l))

/-! ### FullKeepManySum -/

theorem empty_hot_le_active (g : Geometry K I P q l A) (sc : Scales I R ς ζ μ kc)
    (hu : sq2 u = 1) (hn : ∀ t, vecNormSq (n t) = 1) (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64)
    (H : Region .d2 L) (hz : z ∈ activeCells K I) (he : p.eEmpty η Iᶜ (K.large z))
    (hη : η ≤ tolerance .d2 (ς/16) ζ) :
    hotPrice K l q kc ς ζ η μ ρ u I H p n P z ≤ emptyPrice K I A l z :=
  empty_collar_le_active g sc hu hn hρ h64
    (hot_cutoff (by linarith only [g.hR]) (by linarith only [g.hw]) K q I
      (origNonFullRegion K η I p) H) Finset.subset_union_left hz he hη

theorem hot_allocation (g : Geometry K I P q l A) (sc : Scales I R ς ζ μ kc)
    (hu : sq2 u = 1) (hn : ∀ t, vecNormSq (n t) = 1) (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64)
    (hi : I.Nonempty) (hη : η ≤ tolerance .d2 (ς/16) ζ) (cover : Covers R w q I Q) (hH : H ⊆ Q)
    (hz : z ∈ origNonFullCells K η I p) :
    ∃ t ∈ Q, hotPrice K l q kc ς ζ η μ ρ u I H p n P z ≤ entry K q l I η (ς/16) ζ A p H t z := by
  have hr : 0 < R := by linarith only [g.hR]
  have hw : 0 < w := by linarith only [g.hw]
  have hrem := remainder_nonneg .d2 hr hw l
  obtain ⟨ha,hf⟩ := Finset.mem_filter.mp hz
  by_cases he : p.eEmpty η Iᶜ (K.large z)
  · obtain ⟨t,ht,hpay⟩ := empty_allocation g cover ha he H (ς/16) ζ
    exact ⟨t,ht,(empty_hot_le_active g sc hu hn hρ h64 H ha he hη).trans hpay⟩
  obtain ⟨hor,x,hx,hI,h5⟩ := Finset.mem_filter.mp ha
  by_cases hot : InsideHot K q I H z
  · obtain ⟨t,ht,hxt⟩ := Finset.mem_biUnion.mp (hot x hx hI h5)
    have hact : z ∈ cubeActiveCells K q I t :=
      Finset.mem_filter.mpr ⟨hor,x,Finset.mem_inter.mpr ⟨hx,hxt⟩,hI,h5⟩
    have hζR : 1 ≤ ζ*R := by linarith only [(div_le_iff₀ sc.hζ).mp sc.large]
    refine ⟨t,hH ht,(inside_hot_le g hi hu hn hρ h64 ha hot hζR ς η μ kc p).trans
      (le_trans ?_ (entry_base_le g hact η (ς/16) ζ p H))⟩
    rw [baseEntry,ite_eq_left ht,shellFactor]
    linarith only [hrem,pow_nonneg hw.le (Dim.d2.toNat-1)]
  · unfold InsideHot at hot
    push Not at hot
    obtain ⟨y,hy,hyI,hy5,hout⟩ := hot
    obtain ⟨t,ht,hyt⟩ := cover y hyI hy5
    have hc : t ∉ H := fun h => hout (Finset.mem_biUnion.mpr ⟨t,h,hyt⟩)
    have hact : z ∈ cubeActiveCells K q I t :=
      Finset.mem_filter.mpr ⟨hor,y,Finset.mem_inter.mpr ⟨hy,hyt⟩,hyI,hy5⟩
    have hb : p.eBad R η Iᶜ (K.large z) := ⟨hf,he⟩
    refine ⟨t,ht,(bad_hot_le g sc hu hn hρ h64 H ha hb).trans
      (le_trans ?_ (entry_base_le g hact η (ς/16) ζ p H))⟩
    rw [baseEntry,ite_eq_right hc,badWeight,ite_eq_left hb]
    exact le_add_of_nonneg_right hrem

/-- Sum a non-full subfamily, with no alignment assumption between the
small-cell grid and the surface cubes. -/
theorem hot_sum_le (g : Geometry K I P q l A) (sc : Scales I R ς ζ μ kc)
    (hu : sq2 u = 1) (hn : ∀ t, vecNormSq (n t) = 1) (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64)
    (hi : I.Nonempty) (hη : η ≤ tolerance .d2 (ς/16) ζ) (cover : Covers R w q I Q) (hH : H ⊆ Q)
    (h6 : 6*w*R ≤ q) (hsmall : (2*(l:ℝ)+6)*w ≤ R)
    {Z : Region .d2 L} (hZ : Z ⊆ origNonFullCells K η I p) :
    ∑ z ∈ Z, hotPrice K l q kc ς ζ η μ ρ u I H p n P z ≤
      ∑ t ∈ Q, cubeBudget K q I η (ς/16) ζ A p H t := by
  let f := entry K q l I η (ς/16) ζ A p H
  calc
    _ ≤ ∑ z ∈ Z, ∑ t ∈ Q, f t z := by
      refine Finset.sum_le_sum fun z hz => ?_
      obtain ⟨t,ht,hpay⟩ := hot_allocation g sc hu hn hρ h64 hi hη cover hH (hZ hz)
      exact hpay.trans (Finset.single_le_sum (f := fun t => f t z)
        (fun t _ => entry_nonneg g η (ς/16) ζ p H t z) ht)
    _ = ∑ t ∈ Q, ∑ z ∈ Z, f t z := Finset.sum_comm
    _ ≤ _ := by
      refine Finset.sum_le_sum fun t _ => le_trans ?_ (sum_entry_le g h6 hsmall η (ς/16) ζ p H t)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun z _ _ => entry_nonneg g η (ς/16) ζ p H t z)

/-! ### FullKeepMany -/

lemma hotPrice_empty (hr : 1 ≤ R) (hw : 1 ≤ w) (K : Cells .d2 L R w) (l q kc : ℕ)
    (ς ζ η μ ρ : ℝ) (u : Spinor) (I : Region .d2 L) (p : Pair .d2 L)
    (n : Sites .d2 L → Fin 3 → ℝ) (P : Finset (Region .d2 L)) (z : Sites .d2 L) :
    let N := origNonFullRegion K η I p
    hotPrice K l q kc ς ζ η μ ρ u I ∅ p n P z =
      cellCollarExcess K l ζ μ 0 ρ I (factor ς ζ R kc I p) (GluePrice.keepWeight R w I N)
        (seaWeightOne R w (blochVec u) I N n) (turnedDirOne R w u I n)
        (antiferroCells R w I N P) z := by
  intro N
  have hn : hotNonFullRegion K q I N ∅ = N := by
    simp [hotNonFullRegion,hotForcedCells,thicken,hotRegion]
  have he : hotKeepWeight K q I N ∅ = GluePrice.keepWeight R w I N := by
    funext x
    have hfar : x ∉ thicken .d2 (15*w*R) (hotRegion q (∅ : Region .d2 L)) := by
      simp [thicken,hotRegion]
    rw [hotKeepWeight,hn,globalChiS_eq_one_of_far_hot hr hw q I ∅ hfar,mul_one]
  have hsea : hotSeaWeightOne K q (blochVec u) I N n ∅ = seaWeightOne R w (blochVec u) I N n := by
    funext x
    rw [hotSeaWeightOne,hn]
  simp only [hotPrice,show origNonFullRegion K η I p = N from rfl,he,hsea,hn]

lemma localCost_eq_empty_hot (s : WSide R ζ I τ P ι κ) (g : Geometry K I P q l A) (sc : Scales I R ς ζ μ kc)
    (hu : sq2 u = 1) (η : ℝ) (ω : ReadSpace I τ P ι) (z : Sites .d2 L) :
    s.localCost ς μ η (freeRate .d2 l) kc u K ω z = s.mass ω *
      hotPrice K l q kc ς ζ η μ (seaCap .d2 μ) u I ∅ (s.pair ω) (s.dir ς kc ω) P z := by
  have hr : 1 ≤ R := by linarith only [g.hR]
  have hw : 2 ≤ w := by linarith only [g.hw]
  rw [localCost_eq_mass_mul_cellCollarExcess s l kc hr hw sc.hζ hu K ω z,
    Side.retention,HotRegular.nonfull_eq_origNonFullRegion,
    hotPrice_empty hr (by linarith only [hw])]

/-- The active-box bound needs no exterior-volume lower bound. -/
theorem empty_localCost_le_active (s : WSide R ζ I τ P ι κ) (g : Geometry K I P q l A) (sc : Scales I R ς ζ μ kc)
    (hu : sq2 u = 1) (ω : ReadSpace I τ P ι) (hz : z ∈ activeBoxes K I)
    (he : (s.pair ω).eEmpty η Iᶜ (K.large z)) (hη : η ≤ tolerance .d2 (ς/16) ζ) :
    s.localCost ς μ η (freeRate .d2 l) kc u K ω z ≤ s.mass ω * emptyPrice K I A l z := by
  rw [localCost_eq_empty_hot s g sc hu]
  have hm : 0 ≤ s.mass ω := nsqSide_nonneg _
  exact mul_le_mul_of_nonneg_left (empty_hot_le_active g sc hu (s.dir_unit ς kc ω)
    (seaCap_nonneg .d2 μ) (HotRegular.seaCap_le_sixty_four .d2 sc.close) ∅ hz he hη) hm

/-- Sum the actual measured local costs on any subfamily of non-full cells. -/
theorem nonfull_localCost_sum_le (s : WSide R ζ I τ P ι κ) (g : Geometry K I P q l A) (sc : Scales I R ς ζ μ kc)
    (hu : sq2 u = 1) (hη : η ≤ tolerance .d2 (ς/16) ζ) (cover : Covers R w q I Q)
    (h6 : 6*w*R ≤ q) (hsmall : (2*(l:ℝ)+6)*w ≤ R)
    (ω : ReadSpace I τ P ι) {Z : Region .d2 L} (hZ : Z ⊆ origNonFullCells K η I (s.pair ω)) :
    ∑ z ∈ Z, s.localCost ς μ η (freeRate .d2 l) kc u K ω z ≤
      s.mass ω * ∑ t ∈ Q, cubeBudget K q I η (ς/16) ζ A (s.pair ω) ∅ t := by
  have hm : 0 ≤ s.mass ω := nsqSide_nonneg _
  simp_rw [localCost_eq_empty_hot s g sc hu, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hot_sum_le g sc hu (s.dir_unit ς kc ω)
    (seaCap_nonneg .d2 μ) (HotRegular.seaCap_le_sixty_four .d2 sc.close) s.nonempty hη cover
    (Finset.empty_subset Q) h6 hsmall hZ) hm

/-- Only the near strip and E-full boxes remain after paying for the
non-full part of the Section 13 comparison. -/
theorem cost_le_strip_full_budget (s : WSide R ζ I τ P ι κ) (g : Geometry K I P q l A) (sc : Scales I R ς ζ μ kc)
    (hu : sq2 u = 1) (hη : η ≤ tolerance .d2 (ς/16) ζ) (cover : Covers R w q I Q)
    (h6 : 6*w*R ≤ q) (hsmall : (2*(l:ℝ)+6)*w ≤ R)
    (J J' : Region .d2 L) (hμ : 0 ≤ μ) (hD : deepSites R w ζ I ⊆ layer J J')
    (he : layer J J' ⊆ Iᶜ) (ω : ReadSpace I τ P ι) :
    s.cost J J' w ς μ (freeRate .d2 l) kc u (s.nonfull K η) (s.mNonfull K η) ω ≤
      R^2 * s.strip ς kc ω +
      ((∑ z ∈ (activeBoxes K I).filter (fun z => (s.pair ω).eFull R η Iᶜ (K.large z)),
          s.localCost ς μ η (freeRate .d2 l) kc u K ω z) +
        s.mass ω * ∑ t ∈ Q, cubeBudget K q I η (ς/16) ζ A (s.pair ω) ∅ t) := by
  have hr : 1 ≤ R := by linarith only [g.hR]
  have hz : 4*ζ+1/R ≤ 1 := by
    have ht : 1/R ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) g.hR
    linarith only [ht,sc.narrow]
  refine (s.cost_le hμ hr (by linarith only [g.hw]) hz sc.hς hu kc hD he K η
    (freeRate .d2 l) ω).trans (add_le_add le_rfl ?_)
  rw [← Finset.sum_filter_add_sum_filter_not (activeBoxes K I)
    (fun z => (s.pair ω).eFull R η Iᶜ (K.large z))]
  exact add_le_add le_rfl (nonfull_localCost_sum_le s g sc hu hη cover h6 hsmall ω
    (Finset.Subset.refl _))

/-- The non-full part of the one-sided comparison with the exterior
partition and surface cubes used by the snapped construction. -/
theorem exterior_cost (B : ExteriorBoxes l I) (r : WSide R ζ I τ B.family ι κ)
    (K : Cells .d2 L R w) (hsc : SpinScales L R w ς ζ η kc)
    (hu : sq2 u = 1) (hμ : 0 ≤ μ) (hm : |μ-kappaConst .d2| ≤ 1)
    (hζw : ζ*w ≤ 1/100) (hRζ : 2/ζ ≤ R) (hη : η ≤ tolerance .d2 (ς/16) ζ)
    (h2q : 2*q < L) (hd : q ∣ L) (h6 : 6*w*R ≤ q)
    (hl : w^2 ≤ (l:ℝ)) (hsmall : (2*(l:ℝ)+6)*w ≤ R)
    (hplanes : ∀ t : Sites .d2 L, ∀ j : Fin Dim.d2.toNat, ((planes .d2 I (cube q t) j).card:ℝ) ≤ A)
    (O : Region .d2 L) (hloc : ∀ t ∈ corners .d2 L q,
      (cube q t ∩ thicken .d2 (10*w*R) (rim .d2 I ∪ rim .d2 Iᶜ)).Nonempty →
        t ∈ surfaceCubes .d2 q O)
    (J J' : Region .d2 L) (hD : deepSites R w ζ I ⊆ layer J J')
    (he : layer J J' ⊆ Iᶜ) (ω : ReadSpace I τ B.family ι) :
    r.cost J J' w ς μ (freeRate .d2 l) kc u (r.nonfull K η) (r.mNonfull K η) ω ≤
      R^2 * r.strip ς kc ω +
      ((∑ z ∈ (activeBoxes K I).filter (fun z => (r.pair ω).eFull R η Iᶜ (K.large z)),
          r.localCost ς μ η (freeRate .d2 l) kc u K ω z) +
        r.mass ω * ∑ t ∈ surfaceCubes .d2 q O, cubeBudget K q I η (ς/16) ζ A (r.pair ω) ∅ t) := by
  have sc := scales_of_spin hsc B.nonempty hζw hRζ hm
  have hr : 2 ≤ R := by
    have h := mul_le_mul_of_nonneg_right sc.narrow (zero_le_one.trans hsc.hR)
    linarith only [h,hsc.thick]
  have g := geometry_of_exteriorBoxes K B hr (by linarith only [hsc.hw]) h2q h6 hl hsmall hplanes
  exact cost_le_strip_full_budget r g sc hu hη (covers_surface g hd B.nonempty hloc)
    h6 hsmall J J' hμ hD he ω

end FullKeepMany

end SquareTJ.Wide.Cell
