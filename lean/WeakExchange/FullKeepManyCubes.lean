-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullKeepManyRate
public import WeakExchange.FullKeepManyHot
import Mathlib

/-! # Allocation of bad and empty charges to the surface cubes -/

@[expose] public section
noncomputable section
namespace WeakExchange.FullKeepMany
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open HubbardTexture (sq2)
open scoped Classical

variable {d : Dim} {L q l kc : ℕ} [NeZero L] {R w A ρ ζ ς η μ : ℝ}
  {K : Cells d L R w} {I N : Region d L} {P : Finset (Region d L)}
  {n : Sites d L → Fin 3 → ℝ} {u : Spinor} {x y z : Sites d L} {p : Pair d L}

variable {H Q : Region d L} {t : Sites d L}

def badWeight (K : Cells d L R w) (I : Region d L) (η : ℝ) (p : Pair d L) (z : Sites d L) :=
  if p.eBad R η Iᶜ (K.large z) then 1 + p.localTrace (K.large z ∩ Iᶜ) else 0

def baseEntry (K : Cells d L R w) (I : Region d L) (η ς ζ A : ℝ)
    (p : Pair d L) (H : Region d L) (t z : Sites d L) :=
  if t ∈ H then shellFactor d A * w^(d.toNat-1)
  else badFactor d w ς ζ A * badWeight K I η p z

def shellBoxes (K : Cells d L R w) (q : ℕ) (I : Region d L) (η : ℝ) (p : Pair d L)
    (t : Sites d L) :=
  (cubeEmptyShellCells K q I t).filter fun z => p.eEmpty η Iᶜ (K.large z)

/-- A nonnegative allocation using only the two existing sample statistics
and one uniform term for active boxes. -/
def entry (K : Cells d L R w) (q l : ℕ) (I : Region d L) (η ς ζ A : ℝ)
    (p : Pair d L) (H : Region d L) (t z : Sites d L) :=
  (if z ∈ cubeActiveCells K q I t then baseEntry K I η ς ζ A p H t z + remainder d R w l
    else 0) +
  (if z ∈ shellBoxes K q I η p t then shellFactor d A * w^(d.toNat-1) else 0)

/-- The bad trace is charged only on cold cubes. -/
def cubeBudget (K : Cells d L R w) (q : ℕ) (I : Region d L) (η ς ζ A : ℝ)
    (p : Pair d L) (H : Region d L) (t : Sites d L) :=
  (if t ∈ H then hotFactor d A * ((q:ℝ)/R)^(d.toNat-1)
    else badFactor d w ς ζ A * badSample K η q I p t) +
  cubeRate d A w * ((q:ℝ)/R)^(d.toNat-1) + shellFactor d A * emptySample K η q I p t

lemma baseEntry_nonneg (hA : 0 ≤ A) (hw : 0 < w) (K : Cells d L R w)
    (I : Region d L) (η ς ζ : ℝ) (p : Pair d L) (H : Region d L) (t z : Sites d L) :
    0 ≤ baseEntry K I η ς ζ A p H t z := by
  have h := shellFactor_pos hA d
  unfold baseEntry
  split
  · positivity
  · refine mul_nonneg (badFactor_pos hA hw d ς ζ).le ?_
    unfold badWeight
    split
    · exact add_nonneg zero_le_one (p.localTrace_nonneg _)
    · exact le_rfl

lemma entry_nonneg (g : Geometry K I P q l A) (η ς ζ : ℝ) (p : Pair d L) (H : Region d L)
    (t z : Sites d L) : 0 ≤ entry K q l I η ς ζ A p H t z := by
  have hr : 0 < R := by linarith only [g.hR]
  have hw : 0 < w := by linarith only [g.hw]
  have hs := shellFactor_pos g.A_nonneg d
  unfold entry
  refine add_nonneg ?_ ?_
  · split
    · exact add_nonneg (baseEntry_nonneg g.A_nonneg hw K I η ς ζ p H t z)
        (remainder_nonneg d hr hw l)
    · exact le_rfl
  · split <;> positivity

theorem sum_entry_le (g : Geometry K I P q l A) (h6 : 6*w*R ≤ q)
    (hsmall : (2*(l:ℝ)+6)*w ≤ R) (η ς ζ : ℝ) (p : Pair d L) (H : Region d L)
    (t : Sites d L) :
    ∑ z : Sites d L, entry K q l I η ς ζ A p H t z ≤ cubeBudget K q I η ς ζ A p H t := by
  unfold entry cubeBudget
  rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
  refine add_le_add (add_le_add ?_ (cube_remainder_le g h6 hsmall t)) ?_
  · by_cases ht : t ∈ H
    · simp only [baseEntry,ite_eq_left ht,Finset.sum_const,nsmul_eq_mul]
      exact card_bound g h6 t _ (shellFactor_pos g.A_nonneg d).le
    · simp only [baseEntry,ite_eq_right ht,← Finset.mul_sum]
      exact le_rfl
  · unfold shellBoxes emptySample
    exact le_of_eq (by ring)

end WeakExchange.FullKeepMany
