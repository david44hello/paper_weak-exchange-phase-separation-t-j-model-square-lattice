-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ForcedFull
public import WeakExchange.FullChargeBudget
import Mathlib

/-! # Hot and cold prices for the whole active family -/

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

variable {Q O : Region d L} {t : Sites d L}

/-- The coefficient for a hot cube absorbs the non-full area remainder
using w ≥ 1. It is independent of w and the Whitney scales. -/
def totalHotFactor (d : Dim) (A : ℝ) :=
  hotAreaFactor d A + FullKeepMany.hotFactor d A + activeCellsConst d * A * rateFactor d

lemma totalHotFactor_nonneg (d : Dim) (ha : 0 ≤ A) : 0 ≤ totalHotFactor d A := by
  have := activeCellsConst_pos d
  have := rateFactor_pos d
  have := nearHotCellsConst_pos d
  have := areaCost_nonneg d ha
  have := volumeCost_nonneg d
  have := shellFactor_pos ha d
  unfold totalHotFactor hotAreaFactor FullKeepMany.hotFactor
  positivity

def hotSample (K : Cells d L R w) (q : ℕ) (I : Region d L) (η A : ℝ)
    (p : Pair d L) (t : Sites d L) :=
  totalHotFactor d A * ((q:ℝ)/R)^(d.toNat-1) + shellFactor d A * emptySample K η q I p t

lemma hot_sample_le (hr : 0 < R) (hw : 1 ≤ w) (ha : 0 ≤ A) (K : Cells d L R w)
    (I : Region d L) (η ς ζ : ℝ) (p : Pair d L) (ht : t ∈ H) (q : ℕ) :
    hotAreaFactor d A * ((q:ℝ)/R)^(d.toNat-1) + cubeBudget K q I η ς ζ A p H t ≤
      hotSample K q I η A p t := by
  have := activeCellsConst_pos d
  have := rateFactor_pos d
  have hrate : cubeRate d A w ≤ activeCellsConst d * A * rateFactor d :=
    div_le_self (by positivity) hw
  rw [cubeBudget,ite_eq_left ht,hotSample,totalHotFactor]
  linarith only [mul_le_mul_of_nonneg_right hrate
    (by positivity : 0 ≤ ((q:ℝ)/R)^(d.toNat-1))]

lemma cold_sample_eq (K : Cells d L R w) (I : Region d L) (η ς ζ A : ℝ)
    (p : Pair d L) (ht : t ∉ H) (q : ℕ) :
    (FullCharge.badFactor d w * badSample K η q I p t +
      FullCharge.areaFactor d A / w * ((q:ℝ)/R)^(d.toNat-1)) +
      cubeBudget K q I η ς ζ A p H t = FullCharge.sampleBudget K q I η ς ζ A p t := by
  rw [← FullCharge.budget_eq]
  simp only [cubeBudget,ite_eq_right ht,Finset.notMem_empty,ite_false]

/-- Split the non-full budget once, then combine it with the full-box
charges. Both subfamilies use the same hot set and the same reading. -/
theorem all_budget_le (hr : 0 < R) (hw : 1 ≤ w) (ha : 0 ≤ A)
    (K : Cells d L R w) (I : Region d L) (η ς ζ : ℝ) (p : Pair d L)
    (hH : H ⊆ Q) (q : ℕ) :
    (hotAreaFactor d A * ((q:ℝ)/R)^(d.toNat-1) * H.card +
      ∑ t ∈ Q \ H, (FullCharge.badFactor d w * badSample K η q I p t +
        FullCharge.areaFactor d A / w * ((q:ℝ)/R)^(d.toNat-1))) +
      (∑ t ∈ Q, cubeBudget K q I η ς ζ A p H t) ≤
    (∑ t ∈ H, hotSample K q I η A p t) +
      ∑ t ∈ Q \ H, FullCharge.sampleBudget K q I η ς ζ A p t := by
  have he : hotAreaFactor d A * ((q:ℝ)/R)^(d.toNat-1) * H.card =
      ∑ _ ∈ H, hotAreaFactor d A * ((q:ℝ)/R)^(d.toNat-1) := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  rw [he,← Finset.sum_sdiff hH (f := cubeBudget K q I η ς ζ A p H),
    add_comm (∑ t ∈ Q \ H, cubeBudget K q I η ς ζ A p H t),
    add_add_add_comm,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact add_le_add (Finset.sum_le_sum fun _ ht => hot_sample_le hr hw ha K I η ς ζ p ht q)
    (Finset.sum_le_sum fun _ ht => (cold_sample_eq K I η ς ζ A p (Finset.mem_sdiff.mp ht).2 q).le)

end WeakExchange.ForcedFull
