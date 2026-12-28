-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ForcedFullCold
import Mathlib

/-! # Full measured boxes at a fixed exterior reading -/

@[expose] public section
noncomputable section
namespace WeakExchange.ForcedFull
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes FullKeepMany
open HubbardTexture (sq2)
open scoped Classical

variable {d : Dim} {L q l kc : ℕ} [NeZero L] {R w A ρ ζ ς η μ τ : ℝ}
  {K : Cells d L R w} {I N H : Region d L} {P : Finset (Region d L)}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {n : Sites d L → Fin 3 → ℝ} {u : Spinor} {x y z : Sites d L} {p : Pair d L}

variable {O : Region d L}

/-- Average far full boxes on their own. Adding omitted near boxes to a signed
sum could reverse an inequality, so only nonnegative allowances are counted. -/
theorem mean_far_le (s : Side I τ P ι κ) (g : FullKeepMany.Geometry K I P q l A)
    (hw : 24 ≤ w) (hq : 40*w*R ≤ (q:ℝ)) (sc : Scales d L R ς ζ μ kc)
    (ht : ThickBoxes d q Iᶜ) (he : 2*η < rhoStarConst d)
    (hb : FullCharge.CellBounds d L R w ς ζ η μ q kc)
    (loc : ExceptionMap.Localized R w q O I) (ω : ReadSpace I τ P ι) (H : Region d L) :
    (SpinGrid.law w).mean (fun i => ∑ z ∈ farFull K η q I H (s.pair ω),
      cost s K l q kc ς ζ η μ H ω z i) ≤
      s.mass ω * ∑ t ∈ surfaceCubes d q O \ H,
        (FullCharge.badFactor d w * badSample K η q I (s.pair ω) t +
          FullCharge.areaFactor d A / w * ((q:ℝ)/R)^(d.toNat-1)) := by
  let F := farFull K η q I H (s.pair ω)
  let T (z : Sites d L) := ¬ K.box z ⊆ away d (2*R) (origNonFullRegion K η I (s.pair ω))
  let C := FullCharge.priceFactor d A * w^(d.toNat-2)
  let B := FullCharge.volumeFactor d * w^d.toNat
  have hm : 0 ≤ s.mass ω := nsqSide_nonneg _
  have hw0 : 0 < w := by linarith
  have hc : 0 ≤ C := mul_nonneg (FullCharge.priceFactor_pos d g.A_nonneg).le (by positivity)
  have hv0 : 0 ≤ B := mul_nonneg (FullCharge.volumeFactor_pos d).le (by positivity)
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
          s.localCost ς ζ μ η (freeRate d l) kc (SpinGrid.spin w i) K ω z :=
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
        FullCharge.badFactor d w * (coldBad K η q I H (s.pair ω)).card) := by
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hm
      rw [FullCharge.badFactor,mul_assoc (FullCharge.volumeFactor d * w^d.toNat)]
      exact mul_le_mul_of_nonneg_left had hv0
    _ ≤ _ := mul_le_mul_of_nonneg_left (cold_count_le g s.nonempty loc h6 η H (s.pair ω)) hm

lemma sum_split (K : Cells d L R w) (I H : Region d L) (p : Pair d L)
    (η : ℝ) (q : ℕ) (f : Sites d L → ℝ) :
    ∑ z ∈ FullCharge.fullBoxes K η I p, f z =
      (∑ z ∈ nearFull K η q I H p, f z) + ∑ z ∈ farFull K η q I H p, f z := by
  have he : FullCharge.fullBoxes K η I p = nearFull K η q I H p ∪ farFull K η q I H p := by
    unfold FullCharge.fullBoxes nearFull farFull
    rw [HotRegular.activeBoxes_eq_activeCells,← nearHotCells_union_farHotCells K q I H,
      Finset.filter_union]
  have hd : Disjoint (nearFull K η q I H p) (farFull K η q I H p) :=
    (disjoint_nearHotCells_farHotCells K q I H).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [he,Finset.sum_union hd]

def fullCost (s : Side I τ P ι κ) (K : Cells d L R w) (l q kc : ℕ)
    (ς ζ η μ : ℝ) (H : Region d L) (i : SpinGrid.Index w) (ω : ReadSpace I τ P ι) :=
  ∑ z ∈ FullCharge.fullBoxes K η I (s.pair ω), cost s K l q kc ς ζ η μ H ω z i

/-- The hot area term has no dependence on w in its coefficient. Only cold
surface cubes retain the ordinary bad-sample and area-over-w terms. -/
theorem mean_full_le (s : Side I τ P ι κ) (g : FullKeepMany.Geometry K I P q l A)
    (hq : 40*w*R ≤ (q:ℝ)) (S : SpinScales d L R w ς ζ η kc)
    (sc : Scales d L R ς ζ μ kc) (ht : ThickBoxes d q Iᶜ) (he : 2*η < rhoStarConst d)
    (hb : HoleBound d L R w ς ζ η μ kc) (hc : FullCharge.CellBounds d L R w ς ζ η μ q kc)
    (loc : ExceptionMap.Localized R w q O I) (ω : ReadSpace I τ P ι) (H : Region d L) :
    (SpinGrid.law w).mean (fun i => fullCost s K l q kc ς ζ η μ H i ω) ≤
      s.mass ω * (hotAreaFactor d A * ((q:ℝ)/R)^(d.toNat-1) * H.card +
        ∑ t ∈ surfaceCubes d q O \ H,
          (FullCharge.badFactor d w * badSample K η q I (s.pair ω) t +
           FullCharge.areaFactor d A / w * ((q:ℝ)/R)^(d.toNat-1))) := by
  have h21 : 21*w*R ≤ (q:ℝ) := by linarith only [hq,Nat.cast_nonneg (α := ℝ) q]
  unfold fullCost
  simp_rw [sum_split K I H (s.pair ω) η q]
  rw [Law.mean_add,mul_add]
  exact add_le_add (mean_near_le s g h21 S sc hb ω H)
    (mean_far_le s g S.hw hq sc ht he hc loc ω H)

end WeakExchange.ForcedFull
