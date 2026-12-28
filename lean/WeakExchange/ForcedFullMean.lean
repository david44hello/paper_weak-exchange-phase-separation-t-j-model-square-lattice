-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ForcedFullCell
import Mathlib

/-! # Spin average and charging near full boxes to hot cube area -/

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

/-- Per-cell coefficient of area, with the averaged cap term kept separate. -/
def meanFactor (d : Dim) (A w : ℝ) := areaCost d A + 256 * volumeCost d / w

def hotAreaFactor (d : Dim) (A : ℝ) :=
  nearHotCellsConst d * A * (areaCost d A + 256 * volumeCost d)

lemma meanFactor_nonneg (d : Dim) (ha : 0 ≤ A) (hw : 0 < w) : 0 ≤ meanFactor d A w :=
  add_nonneg (areaCost_nonneg d ha) (div_nonneg
    (mul_nonneg (by norm_num) (volumeCost_nonneg d)) hw.le)

def nearFull (K : Cells d L R w) (η : ℝ) (q : ℕ) (I H : Region d L) (p : Pair d L) :=
  (nearHotCells K q I H).filter fun z => p.eFull R η Iᶜ (K.large z)

def farFull (K : Cells d L R w) (η : ℝ) (q : ℕ) (I H : Region d L) (p : Pair d L) :=
  (farHotCells K q I H).filter fun z => p.eFull R η Iᶜ (K.large z)

/-- Both bounds are for the actual hot price, with no positivity assumption on it. -/
theorem cell_cap (s : Side I τ P ι κ) (g : FullKeepMany.Geometry K I P q l A)
    (S : SpinScales d L R w ς ζ η kc) (sc : Scales d L R ς ζ μ kc)
    (hb : HoleBound d L R w ς ζ η μ kc) (ω : ReadSpace I τ P ι) (H : Region d L)
    (ha : z ∈ activeCells K I) (hf : (s.pair ω).eFull R η Iᶜ (K.large z)) :
    let f := cost s K l q kc ς ζ η μ H ω z
    (∀ i, f i ≤ s.mass ω * (volumeCost d * w^d.toNat)) ∧
    ∃ v : Fin 3 → ℝ, ∀ i : SpinGrid.Index w, 3/w < vecNorm (v + SpinGrid.dir w i) →
      f i ≤ s.mass ω * (areaCost d A * w^(d.toNat-1)) := by
  intro f
  have hm : 0 ≤ s.mass ω := nsqSide_nonneg _
  have hρ := seaCap_nonneg d μ
  have h64 := HotRegular.seaCap_le_sixty_four d sc.close
  have hs : s.nonfull K η ω ⊆ hotNonFullRegion K q I (origNonFullRegion K η I (s.pair ω)) H := by
    rw [HotRegular.nonfull_eq_origNonFullRegion]
    exact Finset.subset_union_left
  have b := fun i => bonds_of_subset s S sc.narrow K ω hs (SpinGrid.spin_unit w i)
  refine ⟨fun i => mul_le_mul_of_nonneg_left (hot_volume_le g hb S.hζ hρ h64 hf (b i)) hm,?_⟩
  obtain ⟨v,hv⟩ := aligned_off_cap s S sc.narrow K ω hf
  exact ⟨v,fun i hi => mul_le_mul_of_nonneg_left
    (hot_aligned_le g hb S.hζ sc.narrow (SpinGrid.spin_unit w i) (s.dir_unit S.hς kc ω)
      hρ h64 hf ha (b i) (hv i hi)) hm⟩

theorem mean_cell_le (s : Side I τ P ι κ) (g : FullKeepMany.Geometry K I P q l A)
    (S : SpinScales d L R w ς ζ η kc) (sc : Scales d L R ς ζ μ kc)
    (hb : HoleBound d L R w ς ζ η μ kc) (ω : ReadSpace I τ P ι) (H : Region d L)
    (ha : z ∈ activeCells K I) (hf : (s.pair ω).eFull R η Iᶜ (K.large z)) :
    (SpinGrid.law w).mean (cost s K l q kc ς ζ η μ H ω z) ≤
      s.mass ω * (meanFactor d A w * w^(d.toNat-1)) := by
  obtain ⟨hv,v,hr⟩ := cell_cap s g S sc hb ω H ha hf
  have hw : 0 < w := by linarith only [g.hw]
  have he : w^(d.toNat-1) = w * w^(d.toNat-2) := by
    rw [← pow_succ',show d.toNat-2+1 = d.toNat-1 by cases d <;> decide]
  refine (FullCharge.mean_cap_le d hw (nsqSide_nonneg _)
    (mul_nonneg (areaCost_nonneg d g.A_nonneg) hw.le) (volumeCost_nonneg d)
    _ v hv (fun i hi => by rw [mul_assoc (areaCost d A),← he]; exact hr i hi)).trans_eq ?_
  rw [meanFactor,he]
  field_simp

/-- Charge any subset of near cells to hot cubes, independently of the reading. -/
lemma near_area_le (g : FullKeepMany.Geometry K I P q l A) (hq : 21*w*R ≤ (q:ℝ))
    {Y : Region d L} (hy : Y ⊆ nearHotCells K q I H) :
    meanFactor d A w * w^(d.toNat-1) * Y.card ≤
      hotAreaFactor d A * ((q:ℝ)/R)^(d.toNat-1) * H.card := by
  have hw : 1 ≤ w := by linarith only [g.hw]
  have hw0 := zero_lt_one.trans_le hw
  have hA := g.A_nonneg
  have hvol := volumeCost_nonneg d
  have hm := meanFactor_nonneg d hA hw0
  have hc := (Nat.cast_le.mpr (Finset.card_le_card hy) : (Y.card:ℝ) ≤ _).trans
    (card_nearHotCells_le g.q_pos (by have := g.h2q; omega) g.h2q g.hR hw hq K g.planes_le H)
  have he : meanFactor d A w ≤ areaCost d A + 256*volumeCost d :=
    add_le_add le_rfl (div_le_self (by positivity) hw)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right he (by positivity)) hc
    (Nat.cast_nonneg _) (mul_nonneg (hm.trans he) (by positivity))).trans_eq ?_
  unfold hotAreaFactor
  rw [div_pow ((q:ℝ)/R) w]
  field_simp

/-- The spin index is shared by the whole signed sum. In dimension three
the right side is a constant times the sum of the hot cube areas. -/
theorem mean_near_le (s : Side I τ P ι κ) (g : FullKeepMany.Geometry K I P q l A)
    (hq : 21*w*R ≤ (q:ℝ)) (S : SpinScales d L R w ς ζ η kc)
    (sc : Scales d L R ς ζ μ kc) (hb : HoleBound d L R w ς ζ η μ kc)
    (ω : ReadSpace I τ P ι) (H : Region d L) :
    (SpinGrid.law w).mean (fun i => ∑ z ∈ nearFull K η q I H (s.pair ω),
      cost s K l q kc ς ζ η μ H ω z i) ≤
      s.mass ω * (hotAreaFactor d A * ((q:ℝ)/R)^(d.toNat-1) * H.card) := by
  rw [Law.mean_sum]
  let Y := nearFull K η q I H (s.pair ω)
  have hy : Y ⊆ nearHotCells K q I H := Finset.filter_subset _ _
  calc
    _ ≤ ∑ _ ∈ Y, s.mass ω * (meanFactor d A w * w^(d.toNat-1)) := by
      refine Finset.sum_le_sum fun z hz => ?_
      exact mean_cell_le s g S sc hb ω H (Finset.mem_filter.mp (hy hz)).1
        (Finset.mem_filter.mp hz).2
    _ = s.mass ω * (meanFactor d A w * w^(d.toNat-1) * Y.card) := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (near_area_le g hq hy) (nsqSide_nonneg _)

end WeakExchange.ForcedFull
