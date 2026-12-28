-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullChargeSum
import Mathlib

/-! # Payment on surface cubes in the many-body comparison -/

@[expose] public section
noncomputable section
namespace WeakExchange.FullCharge
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open HubbardTexture (sq2)
open scoped Classical

variable {d : Dim} {L q l kc : ℕ} [NeZero L] {R w A ς ζ η μ τ : ℝ}
  {K : Cells d L R w} {I : Region d L} {P : Finset (Region d L)}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {x z : Sites d L} {p : Pair d L} {u : Spinor}

variable {O Q : Region d L}

/-- The coefficient of the area divided by w is independent of w and
of the measurement scales. -/
def areaFactor (d : Dim) (A : ℝ) := activeCellsConst d * A * priceFactor d A

lemma areaFactor_nonneg (d : Dim) (ha : 0 ≤ A) : 0 ≤ areaFactor d A :=
  mul_nonneg (mul_nonneg (activeCellsConst_pos d).le ha) (priceFactor_pos d ha).le

omit [NeZero L] in
/-- A full box may straddle several surface cubes. For upper bounds
on counts it suffices to cover it once. -/
lemma card_le_sum_of_cover (S Q : Region d L) (T : Sites d L → Region d L)
    (h : ∀ z ∈ S, ∃ t ∈ Q, z ∈ T t) :
    (S.card : ℝ) ≤ ∑ t ∈ Q, ((T t).card : ℝ) := by
  have hs : S ⊆ Q.biUnion T := fun z hz => Finset.mem_biUnion.mpr (h z hz)
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr ((Finset.card_le_card hs).trans Finset.card_biUnion_le)

/-- The trace in the bad-cell statistic is taken on the exterior only. -/
lemma badBoxes_le (K : Cells d L R w) (η : ℝ) (p : Pair d L)
    (cover : ∀ z ∈ activeBoxes K I, ∃ t ∈ Q, z ∈ cubeActiveCells K q I t) :
    ((badBoxes K η I p).card : ℝ) ≤ ∑ t ∈ Q, badSample K η q I p t := by
  let T := fun t => (cubeActiveCells K q I t).filter fun z => p.eBad R η Iᶜ (K.large z)
  have h : ∀ z ∈ badBoxes K η I p, ∃ t ∈ Q, z ∈ T t := by
    intro z hz
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hz
    obtain ⟨t,ht,hzt⟩ := cover z ha
    exact ⟨t,ht,Finset.mem_filter.mpr ⟨hzt,hb⟩⟩
  refine (card_le_sum_of_cover _ _ T h).trans (Finset.sum_le_sum fun t _ => ?_)
  unfold T badSample
  rw [← Finset.sum_boole]
  refine Finset.sum_le_sum fun z _ => ?_
  split
  · exact le_add_of_nonneg_right (NearSurface.localTrace_nonneg p _)
  · exact le_rfl

lemma area_le (K : Cells d L R w) (hr : 2 ≤ R) (hw : 1 ≤ w) (h6 : 6*w*R ≤ q)
    (h2q : 2*q < L)
    (hp : ∀ t : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q t) j).card:ℝ) ≤ A)
    (t : Sites d L) :
    priceFactor d A * w^(d.toNat-2) * (cubeActiveCells K q I t).card ≤
      areaFactor d A / w * ((q:ℝ)/R)^(d.toNat-1) := by
  have hw0 := zero_lt_one.trans_le hw
  have hr0 : 0 < R := by linarith
  have hq : 0 < q := Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) h6)
  have hc := card_activeCells_cube_le hq (by omega) h2q hr hw h6 K hp t
  have hfac := priceFactor_pos d (planes_nonneg hp)
  refine (mul_le_mul_of_nonneg_left hc
    (show 0 ≤ priceFactor d A * w^(d.toNat-2) by positivity)).trans_eq ?_
  have hd : 2 ≤ d.toNat := by cases d <;> decide
  have he : w^(d.toNat-1) = w^(d.toNat-2) * w := by
    rw [← pow_succ,show d.toNat-2+1 = d.toNat-1 by omega]
  unfold areaFactor
  rw [div_pow ((q:ℝ)/R) w,he]
  field_simp

/-- The two charges use the same covering cubes. A bad box is paid for
on a cube meeting that box, even when the full neighbor lies across a face. -/
theorem count_le_surface (K : Cells d L R w) (η : ℝ) (p : Pair d L)
    (hr : 2 ≤ R) (hw : 1 ≤ w) (h6 : 6*w*R ≤ q) (h2q : 2*q < L)
    (hp : ∀ t : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q t) j).card:ℝ) ≤ A)
    (cover : ∀ z ∈ activeBoxes K I, ∃ t ∈ Q, z ∈ cubeActiveCells K q I t) :
    priceFactor d A * w^(d.toNat-2) * (fullBoxes K η I p).card +
        badFactor d w * (badBoxes K η I p).card ≤
      ∑ t ∈ Q, (badFactor d w * badSample K η q I p t +
        areaFactor d A / w * ((q:ℝ)/R)^(d.toNat-1)) := by
  have hw0 := zero_lt_one.trans_le hw
  have hfac := priceFactor_pos d (planes_nonneg hp)
  have hc := card_le_sum_of_cover (fullBoxes K η I p) Q (cubeActiveCells K q I)
    (fun z hz => cover z (Finset.mem_filter.mp hz).1)
  rw [Finset.sum_add_distrib,add_comm,← Finset.mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left (badBoxes_le K η p cover)
    (badFactor_nonneg d hw0.le)) ?_
  refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ => area_le K hr hw h6 h2q hp t

theorem mean_full_le_surface (s : Side I τ P ι κ) (K : Cells d L R w)
    (hr : 2 ≤ R) (hw : 24 ≤ w) (hq : 40*w*R ≤ (q:ℝ)) (h2q : 2*q < L)
    (ht : ThickBoxes d q Iᶜ) (he : 2*η < rhoStarConst d)
    (hb : CellBounds d L R w ς ζ η μ q kc)
    (hp : ∀ t : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q t) j).card:ℝ) ≤ A)
    (hloc : ExceptionMap.Localized R w q O I)
    (ω : ReadSpace I τ P ι) (l : ℕ) :
    (SpinGrid.law w).mean (fun i =>
      ∑ z ∈ (activeBoxes K I).filter (fun z => (s.pair ω).eFull R η Iᶜ (K.large z)),
        s.localCost ς ζ μ η (freeRate d l) kc (SpinGrid.spin w i) K ω z) ≤
      s.mass ω * ∑ t ∈ surfaceCubes d q O,
        (badFactor d w * badSample K η q I (s.pair ω) t +
          areaFactor d A / w * ((q:ℝ)/R)^(d.toNat-1)) := by
  have hr0 : 0 < R := by linarith
  have hw0 : 0 < w := by linarith
  have hq0 : 0 < q := Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) hq)
  have h6 : 6*w*R ≤ (q:ℝ) := by linarith only [hq,Nat.cast_nonneg (α := ℝ) q]
  have hm : 0 ≤ s.mass ω := nsqSide_nonneg _
  exact (mean_full_le s K (by linarith) hw hq ht he hb hp ω l).trans
    (mul_le_mul_of_nonneg_left (count_le_surface K η (s.pair ω) hr (by linarith)
      h6 h2q hp fun _ ha => ExceptionMap.exists_surface_cube K hr0 hq0 s.nonempty hloc ha) hm)

end WeakExchange.FullCharge
