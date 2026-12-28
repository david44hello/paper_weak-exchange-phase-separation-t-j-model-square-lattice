-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideCellFull2D
import Mathlib

/-!
# Full cells near hot cubes, wide window (`SquareTJ.WideCellHot2D`)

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

local instance instDecidableEqSitesWideCellHot2D {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L q l kc : ℕ} [NeZero L] {R w A ρ ζ ς η μ τ : ℝ}
  {K : Cells .d2 L R w} {I N H O Q J J' : Region .d2 L} {P : Finset (Region .d2 L)}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {n : Sites .d2 L → Fin 3 → ℝ} {φ : Sites .d2 L → ℝ} {u : Spinor} {x y z t : Sites .d2 L} {p : Pair .d2 L}

namespace ForcedFull
open WeakExchange.ForcedFull WeakExchange.FullKeepMany

/-! ### ForcedFullBase -/

theorem far_eq (g : FullKeepMany.Geometry K I P q l A)
    (hz : z ∈ farHotCells K q I H) (kc : ℕ) (ς ζ η μ ρ : ℝ) (u : Spinor)
    (p : Pair .d2 L) (n : Sites .d2 L → Fin 3 → ℝ) :
    FullKeepMany.hotPrice K l q kc ς ζ η μ ρ u I H p n P z =
      FullKeepMany.hotPrice K l q kc ς ζ η μ ρ u I ∅ p n P z := by
  have hr : 1 ≤ R := by linarith only [g.hR]
  have hw : 1 ≤ w := by linarith only [g.hw]
  rw [FullKeepMany.hotPrice_empty hr hw]
  exact farHotCell_collarExcess_eq hr hw K l q ζ μ 0 ρ (blochVec u) I
    (origNonFullRegion K η I p) n (turnedDirOne R w u I n) (factor ς ζ R kc I p)
    H P (diam_le g) hz

/-- The signed measured price, with the mass of the reading included exactly once. -/
def cost (s : WSide R ζ I τ P ι κ) (K : Cells .d2 L R w) (l q kc : ℕ)
    (ς ζ η μ : ℝ) (H : Region .d2 L) (ω : ReadSpace I τ P ι) (z : Sites .d2 L)
    (i : SpinGrid.Index w) :=
  s.mass ω * FullKeepMany.hotPrice K l q kc ς ζ η μ (seaCap .d2 μ) (SpinGrid.spin w i) I H
    (s.pair ω) (s.dir ς kc ω) P z

theorem far_cost_eq (s : WSide R ζ I τ P ι κ) (g : FullKeepMany.Geometry K I P q l A)
    (sc : Scales I R ς ζ μ kc) (ω : ReadSpace I τ P ι) (η : ℝ)
    (hz : z ∈ farHotCells K q I H) (i : SpinGrid.Index w) :
    cost s K l q kc ς ζ η μ H ω z i =
      s.localCost ς μ η (freeRate .d2 l) kc (SpinGrid.spin w i) K ω z := by
  rw [cost,far_eq g hz,FullKeepMany.localCost_eq_empty_hot s g sc (SpinGrid.spin_unit w i)]


/-- Estimate of the holes on a full cell, uniform in the cutoff. -/
def HoleBound {L : ℕ} [NeZero L] (I : Region .d2 L) (R w ς ζ η μ : ℝ) (kc : ℕ) : Prop :=
  ∀ (K : Cells .d2 L R w) (N : Region .d2 L) (p : Pair .d2 L) (z : Sites .d2 L),
    p.eFull R η Iᶜ (K.large z) → ∀ φ : Sites .d2 L → ℝ, Cutoff R w I N φ →
      cellHoleExcess K ζ μ I (factor ς ζ R kc I p) φ z ≤
        targetBulkEnergy .d2 R φ (K.box z ∩ away .d2 (4*ζ*R) I) + w^(Dim.d2.toNat-2)

theorem hole_thresholds (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1)
    (hζ : 0 < ζ) (hz : ζ*w ≤ 1/100) :
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 1 ≤ R₀ ∧
      ∀ {L kc : ℕ} [NeZero L] {R η μ : ℝ},
        R₀ ≤ R → 80*w*R ≤ (L:ℝ) → η ≤ η₀ → |μ - kappaConst .d2| ≤ δ →
        SpinScales L R w ς ζ η kc →
        ∀ I : Region .d2 L, I.Nonempty → HoleBound I R w ς ζ η μ kc := by
  have hw0 : 0 < w := by linarith
  obtain ⟨e,b,r,he,hb,hr,h⟩ := hole_full_thresholds (by linarith : 2 ≤ w) hς hs.le
    (mul_pos hζ hw0) hz
  rw [mul_div_cancel_right₀ ζ hw0.ne'] at h
  refine ⟨e,b,r,he,hb,hr,?_⟩
  intro L kc _ R η μ hR hL hη hμ S I hI K N p z hf φ c
  have ha := h hR hL hη hμ S.divides S.lower S.upper hI p K z hf φ c
    (K.box z ∩ away .d2 (4*ζ*R) I) (by rw [compl_compl])
  refine le_trans ?_ (ha.trans_eq ?_)
  · exact le_rfl
  · simp [Dim.toNat]

/-! ### ForcedFullBonds -/

theorem bonds_of_subset (s : WSide R ζ I τ P ι κ) (S : SpinScales L R w ς ζ η kc)
    (hz : ζ ≤ 1/200) (K : Cells .d2 L R w) (ω : ReadSpace I τ P ι)
    (hsub : s.nonfull K η ω ⊆ N) (hu : sq2 u = 1) :
    Bonds R w u I N (s.dir ς kc ω) := by
  have hr := zero_lt_one.trans_le S.hR
  have hw : 0 < w := by linarith only [S.hw]
  have hζ : 3*ζ + 1/R ≤ w := by
    linarith only [hz,S.hw,(div_le_one hr).mpr S.hR]
  intro x hx a y
  by_cases ht : rescaledDist R I x ≤ 5*w
  · have hf : FieldControl R w I N (s.dir ς kc ω) x a := by
      intro hdepth hg
      exact wide_dir_step_2d s S K ω hζ (Finset.mem_filter.mpr ⟨hx,ht⟩) a hdepth
        (hg.imp (g_support hr hsub) (g_support hr hsub))
    exact Side.bond_cap_field S.hR S.hw hf hu (s.dir_unit ς kc ω)
  have hy : (torusMaxDist x y : ℝ) ≤ R :=
    (Nat.cast_le_one.mpr (torusMaxDist_add_single_le_one x a)).trans S.hR
  have hx' : Far R w I x := by unfold Far; linarith only [ht,S.hw]
  have hy' : Far R w I y := by
    unfold Far
    linarith only [ht,S.hw,(abs_le.mp (depth_step hr I hy)).2]
  rw [hx'.side_zero hy' hw hu (s.dir_unit ς kc ω) N]
  exact ⟨(edgeCap_pos .d2).le,fun _ => div_nonneg (edgeCap_pos .d2).le (sq_nonneg _)⟩

/-- The reference direction comes from the original measured pair, before forcing.
In particular the cap is the same for every choice of hot cubes. -/
theorem aligned_off_cap (s : WSide R ζ I τ P ι κ) (S : SpinScales L R w ς ζ η kc)
    (hz : ζ ≤ 1/200) (K : Cells .d2 L R w) (ω : ReadSpace I τ P ι)
    (hf : (s.pair ω).eFull R η Iᶜ (K.large z)) :
    ∃ v : Fin 3 → ℝ, ∀ i : SpinGrid.Index w, 3/w < vecNorm (v + SpinGrid.dir w i) →
      Aligned K I z (SpinGrid.spin w i) (s.dir ς kc ω) := by
  obtain ⟨v,hv,hspin⟩ := s.full_spin hf
  have hw := S.hw
  have hw0 : 0 < w := by linarith
  have hr := zero_lt_one.trans_le S.hR
  refine ⟨v,fun i hi x hx hd => gpWeight_eq_one_of_ge ?_⟩
  have hxx : (torusMaxDist x x : ℝ)/R ≤ w/16 := by
    rw [torusMaxDist_self',Nat.cast_zero,zero_div]
    positivity
  have hn : vecNorm (s.dir ς kc ω x - v) ≤ 3/w^3 :=
    s.near_direction S hv hspin (near_box hr (by linarith) (Finset.mem_inter.mp hx).1 hxx)
      (by linarith only [hd,hz])
  have hs : 3/w^3 ≤ 1/w := by
    field_simp
    nlinarith
  have hh := (abs_le.mp (abs_vecNorm_sub_le (s.dir ς kc ω x + SpinGrid.dir w i)
    (v + SpinGrid.dir w i))).1
  rw [add_sub_add_right_eq_sub] at hh
  rw [SpinGrid.spin_dir hw0 i,mul_comm,← div_le_iff₀ hw0]
  linarith only [hh,hi,hn,hs,show 3/w = 1/w + 2/w by ring]

/-! ### ForcedFullPoint -/

/-! ### ForcedFullCell -/

/-- Reattach the measured full-cell error to either signed model estimate. -/
lemma collar_le (hb : HoleBound I R w ς ζ η μ kc)
    (hf : p.eFull R η Iᶜ (K.large z)) (c : Cutoff R w I N φ) {B : ℝ}
    (hm : targetBulkEnergy .d2 R φ (K.box z ∩ away .d2 (4*ζ*R) I) +
      spatial K l ρ u I N n P z ≤ B) :
    cellCollarExcess K l ζ μ 0 ρ I (factor ς ζ R kc I p) φ
      (seaWeightOne R w (blochVec u) I N n) (turnedDirOne R w u I n)
      (antiferroCells R w I N P) z ≤ B + w^(Dim.d2.toNat-2) := by
  rw [cellCollarExcess,add_assoc]
  refine (add_le_add (hb K N p z hf φ c) le_rfl).trans ?_
  rw [add_right_comm]
  exact add_le_add hm le_rfl

theorem hot_volume_le (g : FullKeepMany.Geometry K I P q l A)
    (hb : HoleBound I R w ς ζ η μ kc) (hζ : 0 < ζ)
    (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64) (hf : p.eFull R η Iᶜ (K.large z))
    (b : Bonds R w u I (hotNonFullRegion K q I (origNonFullRegion K η I p) H) n) :
    FullKeepMany.hotPrice K l q kc ς ζ η μ ρ u I H p n P z ≤ volumeCost .d2 * w^Dim.d2.toNat := by
  have hw : 1 ≤ w := by linarith only [g.hw]
  have c := hot_cutoff (by linarith only [g.hR] : 0 < R)
    (by linarith only [g.hw] : 2 ≤ w) K q I (origNonFullRegion K η I p) H
  refine (collar_le hb hf c (crude_model g hζ hρ h64 b c z)).trans ?_
  rw [volumeCost,add_mul,one_mul]
  exact add_le_add le_rfl (pow_le_pow_right₀ hw (Nat.sub_le _ _))

theorem forced_le (g : FullKeepMany.Geometry K I P q l A)
    (hb : HoleBound I R w ς ζ η μ kc) (hζ : 0 < ζ)
    (hu : sq2 u = 1) (hn : ∀ t, vecNormSq (n t) = 1) (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64)
    (hf : p.eFull R η Iᶜ (K.large z)) (hz : z ∈ hotForcedCells K q I H) :
    FullKeepMany.hotPrice K l q kc ς ζ η μ ρ u I H p n P z ≤ areaCost .d2 A * w^(Dim.d2.toNat-1) := by
  have hw : 1 ≤ w := by linarith only [g.hw]
  have c := hot_cutoff (by linarith only [g.hR] : 0 < R)
    (by linarith only [g.hw] : 2 ≤ w) K q I (origNonFullRegion K η I p) H
  have hsub : K.box z ⊆ hotNonFullRegion K q I (origNonFullRegion K η I p) H :=
    fun _ hx => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z,hz,hx⟩)
  refine (collar_le hb hf c (forced_model g hζ hu hn hρ h64 hsub c)).trans ?_
  rw [areaCost,add_mul,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (pow_nonneg (zero_le_one.trans hw) _)) (pow_le_pow_right₀ hw (by omega))

/-- This also covers original full boxes touching an original bad box. -/
theorem hot_aligned_le (g : FullKeepMany.Geometry K I P q l A)
    (hb : HoleBound I R w ς ζ η μ kc) (hζ : 0 < ζ) (hz : ζ ≤ 1/200)
    (hu : sq2 u = 1) (hn : ∀ t, vecNormSq (n t) = 1) (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64)
    (hf : p.eFull R η Iᶜ (K.large z)) (ha : z ∈ activeCells K I)
    (b : Bonds R w u I (hotNonFullRegion K q I (origNonFullRegion K η I p) H) n)
    (al : Aligned K I z u n) :
    FullKeepMany.hotPrice K l q kc ς ζ η μ ρ u I H p n P z ≤ areaCost .d2 A * w^(Dim.d2.toNat-1) := by
  by_cases h : z ∈ hotForcedCells K q I H
  · exact forced_le g hb hζ hu hn hρ h64 hf h
  have hr : 1 ≤ R := by linarith only [g.hR]
  have hw : 2 ≤ w := by linarith only [g.hw]
  let M := origNonFullRegion K η I p
  have h10 : ¬ (K.box z ∩ thicken .d2 (10*w*R) (hotRegion q H)).Nonempty :=
    fun h' => h (Finset.mem_filter.mpr ⟨ha,h'⟩)
  have he := HotRegular.hotCollarExcess_eq_of_disjoint_hot10w hr hw K l q ζ μ 0 ρ
    (blochVec u) I M n (turnedDirOne R w u I n) (factor ς ζ R kc I p) H P h10
  have c := ordinary_cutoff (zero_lt_one.trans_le hr) hw I (hotNonFullRegion K q I M H)
  have hm := unforced_model g hζ hz hρ h64 (unforced_disjoint ha hf h) b al
  refine le_trans (le_of_eq he) ((collar_le hb hf c hm).trans ?_)
  rw [areaCost,add_mul,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (pow_nonneg (by linarith : 0 ≤ w) _)) (pow_le_pow_right₀ (by linarith) (by omega))

/-! ### ForcedFullMean -/

/-- Both bounds are for the actual hot price, with no positivity assumption on it. -/
theorem cell_cap (s : WSide R ζ I τ P ι κ) (g : FullKeepMany.Geometry K I P q l A)
    (S : SpinScales L R w ς ζ η kc) (sc : Scales I R ς ζ μ kc)
    (hb : HoleBound I R w ς ζ η μ kc) (ω : ReadSpace I τ P ι) (H : Region .d2 L)
    (ha : z ∈ activeCells K I) (hf : (s.pair ω).eFull R η Iᶜ (K.large z)) :
    let f := cost s K l q kc ς ζ η μ H ω z
    (∀ i, f i ≤ s.mass ω * (volumeCost .d2 * w^Dim.d2.toNat)) ∧
    ∃ v : Fin 3 → ℝ, ∀ i : SpinGrid.Index w, 3/w < vecNorm (v + SpinGrid.dir w i) →
      f i ≤ s.mass ω * (areaCost .d2 A * w^(Dim.d2.toNat-1)) := by
  intro f
  have hm : 0 ≤ s.mass ω := nsqSide_nonneg _
  have hρ := seaCap_nonneg .d2 μ
  have h64 := HotRegular.seaCap_le_sixty_four .d2 sc.close
  have hs : s.nonfull K η ω ⊆ hotNonFullRegion K q I (origNonFullRegion K η I (s.pair ω)) H := by
    rw [HotRegular.nonfull_eq_origNonFullRegion]
    exact Finset.subset_union_left
  have b := fun i => bonds_of_subset s S sc.narrow K ω hs (SpinGrid.spin_unit w i)
  refine ⟨fun i => mul_le_mul_of_nonneg_left (hot_volume_le g hb S.hζ hρ h64 hf (b i)) hm,?_⟩
  obtain ⟨v,hv⟩ := aligned_off_cap s S sc.narrow K ω hf
  exact ⟨v,fun i hi => mul_le_mul_of_nonneg_left
    (hot_aligned_le g hb S.hζ sc.narrow (SpinGrid.spin_unit w i) (s.dir_unit ς kc ω)
      hρ h64 hf ha (b i) (hv i hi)) hm⟩

theorem mean_cell_le (s : WSide R ζ I τ P ι κ) (g : FullKeepMany.Geometry K I P q l A)
    (S : SpinScales L R w ς ζ η kc) (sc : Scales I R ς ζ μ kc)
    (hb : HoleBound I R w ς ζ η μ kc) (ω : ReadSpace I τ P ι) (H : Region .d2 L)
    (ha : z ∈ activeCells K I) (hf : (s.pair ω).eFull R η Iᶜ (K.large z)) :
    (SpinGrid.law w).mean (cost s K l q kc ς ζ η μ H ω z) ≤
      s.mass ω * (meanFactor .d2 A w * w^(Dim.d2.toNat-1)) := by
  obtain ⟨hv,v,hr⟩ := cell_cap s g S sc hb ω H ha hf
  have hw : 0 < w := by linarith only [g.hw]
  have he : w^(Dim.d2.toNat-1) = w * w^(Dim.d2.toNat-2) := by
    rw [← pow_succ',show Dim.d2.toNat-2+1 = Dim.d2.toNat-1 by decide]
  refine (FullCharge.mean_cap_le .d2 hw (nsqSide_nonneg _)
    (mul_nonneg (areaCost_nonneg .d2 g.A_nonneg) hw.le) (volumeCost_nonneg .d2)
    _ v hv (fun i hi => by rw [mul_assoc (areaCost .d2 A),← he]; exact hr i hi)).trans_eq ?_
  rw [meanFactor,he]
  field_simp

/-- The spin index is shared by the whole signed sum. In dimension three
the right side is a constant times the sum of the hot cube areas. -/
theorem mean_near_le (s : WSide R ζ I τ P ι κ) (g : FullKeepMany.Geometry K I P q l A)
    (hq : 21*w*R ≤ (q:ℝ)) (S : SpinScales L R w ς ζ η kc)
    (sc : Scales I R ς ζ μ kc) (hb : HoleBound I R w ς ζ η μ kc)
    (ω : ReadSpace I τ P ι) (H : Region .d2 L) :
    (SpinGrid.law w).mean (fun i => ∑ z ∈ nearFull K η q I H (s.pair ω),
      cost s K l q kc ς ζ η μ H ω z i) ≤
      s.mass ω * (hotAreaFactor .d2 A * ((q:ℝ)/R)^(Dim.d2.toNat-1) * H.card) := by
  rw [Law.mean_sum]
  let Y := nearFull K η q I H (s.pair ω)
  have hy : Y ⊆ nearHotCells K q I H := Finset.filter_subset _ _
  calc
    _ ≤ ∑ _ ∈ Y, s.mass ω * (meanFactor .d2 A w * w^(Dim.d2.toNat-1)) := by
      refine Finset.sum_le_sum fun z hz => ?_
      exact mean_cell_le s g S sc hb ω H (Finset.mem_filter.mp (hy hz)).1
        (Finset.mem_filter.mp hz).2
    _ = s.mass ω * (meanFactor .d2 A w * w^(Dim.d2.toNat-1) * Y.card) := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (near_area_le g hq hy) (nsqSide_nonneg _)

/-! ### ForcedFullSum -/

/-- Average far full boxes on their own. Adding omitted near boxes to a signed
sum could reverse an inequality, so only nonnegative allowances are counted. -/
theorem mean_far_le (s : WSide R ζ I τ P ι κ) (g : FullKeepMany.Geometry K I P q l A)
    (hw : 24 ≤ w) (hq : 40*w*R ≤ (q:ℝ)) (sc : Scales I R ς ζ μ kc)
    (ht : ThickBoxes .d2 q Iᶜ) (he : 2*η < rhoStarConst .d2)
    (hb : FullCharge.CellBounds L R w ς ζ η μ q kc)
    (loc : ExceptionMap.Localized R w q O I) (ω : ReadSpace I τ P ι) (H : Region .d2 L) :
    (SpinGrid.law w).mean (fun i => ∑ z ∈ farFull K η q I H (s.pair ω),
      cost s K l q kc ς ζ η μ H ω z i) ≤
      s.mass ω * ∑ t ∈ surfaceCubes .d2 q O \ H,
        (FullCharge.badFactor .d2 w * badSample K η q I (s.pair ω) t +
          FullCharge.areaFactor .d2 A / w * ((q:ℝ)/R)^(Dim.d2.toNat-1)) := by
  let F := farFull K η q I H (s.pair ω)
  let T (z : Sites .d2 L) := ¬ K.box z ⊆ away .d2 (2*R) (origNonFullRegion K η I (s.pair ω))
  let C := FullCharge.priceFactor .d2 A * w^(Dim.d2.toNat-2)
  let B := FullCharge.volumeFactor .d2 * w^Dim.d2.toNat
  have hm : 0 ≤ s.mass ω := nsqSide_nonneg _
  have hw0 : 0 < w := by linarith
  have hc : 0 ≤ C := mul_nonneg (FullCharge.priceFactor_pos .d2 g.A_nonneg).le (by positivity)
  have hv0 : 0 ≤ B := mul_nonneg (FullCharge.volumeFactor_pos .d2).le (by positivity)
  have h6 : 6*w*R ≤ (q:ℝ) := by linarith only [hq,Nat.cast_nonneg (α := ℝ) q]
  have had := Nat.cast_le (α := ℝ) |>.mpr
    (farAdjacent_card K (by linarith only [g.hR]) hw hq ht he H (s.pair ω))
  rw [Nat.cast_mul] at had
  rw [Law.mean_sum]
  calc
    _ ≤ ∑ z ∈ F, s.mass ω * (C + if T z then B else 0) := by
      refine Finset.sum_le_sum fun z hz => ?_
      obtain ⟨hfar,hf⟩ := Finset.mem_filter.mp hz
      obtain ⟨hv,hr⟩ := hb s K l g.planes_le ω z hf
      have heq : cost s K l q kc ς ζ η μ H ω z = fun i =>
          s.localCost ς μ η (freeRate .d2 l) kc (SpinGrid.spin w i) K ω z :=
        funext (far_cost_eq s g sc ω η hfar)
      rw [heq]
      by_cases h : T z
      · rw [ite_eq_left h]
        exact ((SpinGrid.law w).mean_const_le fun i _ => hv i).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hc) hm)
      rw [ite_eq_right h,add_zero]
      exact hr (not_not.mp h)
    _ = s.mass ω * (C * F.card + B * (farAdjacent K η q I H (s.pair ω)).card) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_filter,
        Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
      rw [show F.filter T = farAdjacent K η q I H (s.pair ω) from rfl]
      ring
    _ ≤ s.mass ω * (C * F.card +
        FullCharge.badFactor .d2 w * (coldBad K η q I H (s.pair ω)).card) := by
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hm
      rw [FullCharge.badFactor,mul_assoc (FullCharge.volumeFactor .d2 * w^Dim.d2.toNat)]
      exact mul_le_mul_of_nonneg_left had hv0
    _ ≤ _ := mul_le_mul_of_nonneg_left (cold_count_le g s.nonempty loc h6 η H (s.pair ω)) hm

def fullCost (s : WSide R ζ I τ P ι κ) (K : Cells .d2 L R w) (l q kc : ℕ)
    (ς ζ η μ : ℝ) (H : Region .d2 L) (i : SpinGrid.Index w) (ω : ReadSpace I τ P ι) :=
  ∑ z ∈ FullCharge.fullBoxes K η I (s.pair ω), cost s K l q kc ς ζ η μ H ω z i

/-- The hot area term has no dependence on w in its coefficient. Only cold
surface cubes retain the ordinary bad-sample and area-over-w terms. -/
theorem mean_full_le (s : WSide R ζ I τ P ι κ) (g : FullKeepMany.Geometry K I P q l A)
    (hq : 40*w*R ≤ (q:ℝ)) (S : SpinScales L R w ς ζ η kc)
    (sc : Scales I R ς ζ μ kc) (ht : ThickBoxes .d2 q Iᶜ) (he : 2*η < rhoStarConst .d2)
    (hb : HoleBound I R w ς ζ η μ kc) (hc : FullCharge.CellBounds L R w ς ζ η μ q kc)
    (loc : ExceptionMap.Localized R w q O I) (ω : ReadSpace I τ P ι) (H : Region .d2 L) :
    (SpinGrid.law w).mean (fun i => fullCost s K l q kc ς ζ η μ H i ω) ≤
      s.mass ω * (hotAreaFactor .d2 A * ((q:ℝ)/R)^(Dim.d2.toNat-1) * H.card +
        ∑ t ∈ surfaceCubes .d2 q O \ H,
          (FullCharge.badFactor .d2 w * badSample K η q I (s.pair ω) t +
           FullCharge.areaFactor .d2 A / w * ((q:ℝ)/R)^(Dim.d2.toNat-1))) := by
  have h21 : 21*w*R ≤ (q:ℝ) := by linarith only [hq,Nat.cast_nonneg (α := ℝ) q]
  unfold fullCost
  simp_rw [sum_split K I H (s.pair ω) η q]
  rw [Law.mean_add,mul_add]
  exact add_le_add (mean_near_le s g h21 S sc hb ω H)
    (mean_far_le s g S.hw hq sc ht he hc loc ω H)

end ForcedFull

end SquareTJ.Wide.Cell
