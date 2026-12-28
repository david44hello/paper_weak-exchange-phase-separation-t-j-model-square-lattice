-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31Hops
import all SquareTJ.Large31Hops
import Mathlib

/-!
# The energy inside of the cells, split into regular and other cells (`SquareTJ.Large31Split`)

This is Proposition 4.3 with the part `X` that is kept in Theorem 3.1. A condition `P I n` on a cell `I` and on the number `n` of its
flipped sites is given, for example "no other hole in the cell, and `n ≤ 4 κ² |D|`". On the labels with this condition the
sharp inequality holds, with the energy `G` of the flipped spins. The energy on all other labels, that is of the dense and of the
crowded cells, is kept completely.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open MeasureTheory

variable [Mesh] {L : ℕ} [NeZero L]

/-- The condition for the cell of `x`, for the label `ω` itself. -/
def Sec (l : ℕ) (v : T2 L) (P : T2 L → ℕ → Prop) (ω : T2 L → Label (T2 L)) (x : T2 L) : Prop :=
  P (cellIdx l v x) (ω (cellIdx l v x)).2.card

/-- The condition for the cell of `x`, for a label to which one flipped site is added. -/
def Sec1 (l : ℕ) (v : T2 L) (P : T2 L → ℕ → Prop) (ω : T2 L → Label (T2 L)) (x : T2 L) : Prop :=
  P (cellIdx l v x) ((ω (cellIdx l v x)).2.card + 1)

open Classical in
/-- The free energy in the cells with the condition. -/
def freeP (l : ℕ) (v : T2 L) (P : T2 L → ℕ → Prop) (ω : T2 L → Label (T2 L)) (β : T2 L → ℂ) : ℝ :=
  ∑ a, ∑ x, if Sec l v P ω x then (if freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0) else 0

open Classical in
/-- The dipole energy in the cells with the condition. -/
def dipP (b l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (P : T2 L → ℕ → Prop) (ω : T2 L → Label (T2 L)) (β : T2 L → ℂ) : ℝ :=
  ∑ a, ∑ y, if Flipped l v ω y then (if Sec l v P ω y then (if Isolated b l v Y ω y then
    ‖β (y + ee a) - β (y - ee a)‖ ^ 2 else 0) else 0) else 0

open Classical in
/-- The energy `G` of the flipped spins in the cells with the condition. -/
def gradP (b l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (P : T2 L → ℕ → Prop) (g : T2 L → Cfg (T2 L) → ℂ)
    (ω : T2 L → Label (T2 L)) : ℝ :=
  ∑ a, ∑ y, if Sec1 l v P ω y then (if ¬Flipped l v ω y ∧ ¬Flipped l v ω (y + ee a) ∧ Isolated b l v Y ω y ∧
    Isolated b l v Y ω (y + ee a) then ‖meanM l v Y g ω a (y + ee a) - meanM l v Y g ω a y‖ ^ 2 else 0) else 0

open Classical in
/-- The energy of the hops in the cells without the condition: free hops, and hops onto flipped sites. -/
def restP (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (P : T2 L → ℕ → Prop) (g : T2 L → Cfg (T2 L) → ℂ)
    (ω : T2 L → Label (T2 L)) : ℝ :=
  ∑ a, ∑ x, ((if Sec l v P ω x then 0 else
      (if freeBond l v ω a x then ‖amplAt l v Y g ω (x + ee a) - amplAt l v Y g ω x‖ ^ 2 else 0)) +
    if Sec1 l v P ω x then 0 else (if cellIdx l v x = cellIdx l v (x + ee a) then
      (if ¬Flipped l v ω x ∧ ¬Flipped l v ω (x + ee a) then
        ‖amplAt l v Y g (addFlip l v ω (x + ee a)) x - amplAt l v Y g (addFlip l v ω x) (x + ee a)‖ ^ 2 else 0) else 0))

variable (b l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (P : T2 L → ℕ → Prop) (g : T2 L → Cfg (T2 L) → ℂ)

omit [NeZero L] in
lemma sec1_congr {ω : T2 L → Label (T2 L)} {x y : T2 L} (h : cellIdx l v x = cellIdx l v y) :
    Sec1 l v P ω x ↔ Sec1 l v P ω y := by unfold Sec1; rw [h]

lemma sec_add (ω : T2 L → Label (T2 L)) (y : T2 L) (hy : ¬Flipped l v ω y) :
    Sec l v P (addFlip l v ω y) y ↔ Sec1 l v P ω y := by
  unfold Sec Sec1 addFlip
  rw [Function.update_self]
  have : (insert y (ω (cellIdx l v y)).2).card = (ω (cellIdx l v y)).2.card + 1 := Finset.card_insert_of_notMem hy
  rw [this]

open Classical in
/-- The pointwise inequality, with the condition. -/
private lemma gle_sec (hb : 1 ≤ b) (a : Fin 2) (y : T2 L) (ω : T2 L → Label (T2 L)) :
    alpha2 * (if Sec1 l v P ω y then hhG b l v Y g a y ω else 0) ≤
      (if Sec1 l v P ω y then hhQ l v Y g a y ω else 0) +
        kap0 * (((if Sec1 l v P ω y then hhD b l v Y g a y ω else 0) +
          (if Sec1 l v P ω (y + ee a) then hhD b l v Y g a (y + ee a) ω else 0)) / 2) := by
  have q0 := hhQ_nonneg l v Y g a y ω
  have d0 := hhD_nonneg b l v Y g a y ω
  have d1 := hhD_nonneg b l v Y g a (y + ee a) ω
  have r : 0 ≤ (if Sec1 l v P ω y then hhQ l v Y g a y ω else 0) +
        kap0 * (((if Sec1 l v P ω y then hhD b l v Y g a y ω else 0) +
          (if Sec1 l v P ω (y + ee a) then hhD b l v Y g a (y + ee a) ω else 0)) / 2) := by
    refine hh_pos ?_ ?_ ?_ <;> split_ifs <;> first | assumption | exact le_rfl
  by_cases h : ¬Flipped l v ω y ∧ ¬Flipped l v ω (y + ee a) ∧ Isolated b l v Y ω y ∧ Isolated b l v Y ω (y + ee a)
  · have hcell : cellIdx l v y = cellIdx l v (y + ee a) := (h.2.2.1 _ (hh_near b hb y a)).1.symm
    by_cases hs : Sec1 l v P ω y
    · rw [ite_eq_left hs, ite_eq_left hs, ite_eq_left hs, ite_eq_left ((sec1_congr l v P hcell).1 hs)]
      exact hh_Gle b l v Y g hb a y ω
    · rw [ite_eq_right hs, mul_zero]
      exact r
  · have h0 : hhG b l v Y g a y ω = 0 := by unfold hhG; rw [ite_eq_right h]
    rw [h0, ite_self, mul_zero]
    exact r

open Classical in
/-- **Proposition 4.3 with the kept part**, for fixed positions `Y` of the other holes. -/
theorem energy_split (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8 * b + 4 ≤ L) (hg : IsHoleFamily Y g) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Integrable (fun ω => freeP l v P ω (amplAt l v Y g ω)) (allMeasure _ _) ∧
    Integrable (fun ω => dipP b l v Y P ω (amplAt l v Y g ω)) (allMeasure _ _) ∧
    Integrable (fun ω => gradP b l v Y P g ω) (allMeasure _ _) ∧
    Integrable (fun ω => restP l v Y P g ω) (allMeasure _ _) ∧
    ∫ ω, freeP l v P ω (amplAt l v Y g ω) ∂allMeasure _ _ -
        (1 - δ) * kap0 * ∫ ω, dipP b l v Y P ω (amplAt l v Y g ω) ∂allMeasure _ _ +
        (1 - δ) * alpha2 * ∫ ω, gradP b l v Y P g ω ∂allMeasure _ _ +
        ∫ ω, restP l v Y P g ω ∂allMeasure _ _ ≤
      ∑ a, ∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then sqn (hopVec g a x) else 0 := by
  have mS : ∀ x : T2 L, MeasurableSet {ω : T2 L → Label (T2 L) | Sec l v P ω x} := fun x =>
    hh_measB fun B => P (cellIdx l v x) (B (cellIdx l v x)).card
  have mS1 : ∀ x : T2 L, MeasurableSet {ω : T2 L → Label (T2 L) | Sec1 l v P ω x} := fun x =>
    hh_measB fun B => P (cellIdx l v x) ((B (cellIdx l v x)).card + 1)
  -- one bond
  have key : ∀ a x, Integrable (fun ω => hhP1 l v Y g a x ω) (allMeasure (T2 L) (T2 L)) ∧
      Integrable (fun ω => hhQ l v Y g a x ω) (allMeasure (T2 L) (T2 L)) ∧
      (if cellIdx l v x = cellIdx l v (x + ee a) then sqn (hopVec g a x) else 0) =
        ∫ ω, hhP1 l v Y g a x ω ∂allMeasure (T2 L) (T2 L) + ∫ ω, hhQ l v Y g a x ω ∂allMeasure (T2 L) (T2 L) := by
    intro a x
    by_cases hx : cellIdx l v x = cellIdx l v (x + ee a)
    · have e : (fun ω => hhQ l v Y g a x ω) = fun ω => hV l v Y g x (x + ee a) ω := funext fun ω => ite_eq_left hx
      rw [e, ite_eq_left hx]
      exact in_cell_identity l hl (by omega) v Y g hg a x hx
    · have e : (fun ω => hhQ l v Y g a x ω) = fun _ => 0 := funext fun ω => ite_eq_right hx
      have e' : (fun ω => hhP1 l v Y g a x ω) = fun _ => 0 := funext fun ω => ite_eq_right fun h => hx h.1
      rw [e, e', ite_eq_right hx, integral_zero, add_zero]
      exact ⟨integrable_zero _ _ _, integrable_zero _ _ _, rfl⟩
  have cut : ∀ (p : (T2 L → Label (T2 L)) → Prop) (_ : MeasurableSet {ω | p ω}) (f : (T2 L → Label (T2 L)) → ℝ)
      (_ : Integrable f (allMeasure (T2 L) (T2 L))),
      Integrable (fun ω => if p ω then f ω else 0) (allMeasure (T2 L) (T2 L)) ∧
      Integrable (fun ω => if p ω then 0 else f ω) (allMeasure (T2 L) (T2 L)) ∧
      ∫ ω, f ω ∂allMeasure (T2 L) (T2 L) = ∫ ω, (if p ω then f ω else 0) ∂allMeasure (T2 L) (T2 L) +
        ∫ ω, (if p ω then 0 else f ω) ∂allMeasure (T2 L) (T2 L) := by
    intro p hp f hf
    have h1 : Integrable (fun ω => if p ω then f ω else 0) (allMeasure (T2 L) (T2 L)) := hh_ite hp hf
    have e : (fun ω => if p ω then 0 else f ω) = fun ω => f ω - if p ω then f ω else 0 := by
      funext ω; by_cases h : p ω <;> simp [h]
    have h2 : Integrable (fun ω => if p ω then 0 else f ω) (allMeasure (T2 L) (T2 L)) := by rw [e]; exact hf.sub h1
    refine ⟨h1, h2, ?_⟩
    rw [e, integral_sub hf h1]; ring
  have hsum : ∀ F : Fin 2 → T2 L → (T2 L → Label (T2 L)) → ℝ, (∀ a x, Integrable (fun ω => F a x ω) (allMeasure (T2 L) (T2 L))) →
      Integrable (fun ω => ∑ a, ∑ x, F a x ω) (allMeasure (T2 L) (T2 L)) ∧
      ∫ ω, ∑ a, ∑ x, F a x ω ∂allMeasure (T2 L) (T2 L) = ∑ a, ∑ x, ∫ ω, F a x ω ∂allMeasure (T2 L) (T2 L) := by
    intro F h
    have h' := fun a => integrable_finsetSum Finset.univ fun x _ => h a x
    refine ⟨integrable_finsetSum _ fun a _ => h' a, ?_⟩
    rw [integral_finsetSum _ fun a _ => h' a]
    exact Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun x _ => h a x
  -- the four energies
  have cP := fun a x => cut (fun ω => Sec l v P ω x) (mS x) _ (key a x).1
  have cQ := fun a x => cut (fun ω => Sec1 l v P ω x) (mS1 x) _ (key a x).2.1
  have cD := fun a x => cut (fun ω => Sec1 l v P ω x) (mS1 x) _ (hhD_int b l v Y g hg a x)
  have cG := fun a x => cut (fun ω => Sec1 l v P ω x) (mS1 x) _ (hhG_int b l v Y g hg a x)
  obtain ⟨iF, eF⟩ := hsum (fun a x ω => if Sec l v P ω x then hhP1 l v Y g a x ω else 0) fun a x => (cP a x).1
  obtain ⟨iQ, eQ⟩ := hsum (fun a x ω => if Sec1 l v P ω x then hhQ l v Y g a x ω else 0) fun a x => (cQ a x).1
  obtain ⟨iD, eD⟩ := hsum (fun a x ω => if Sec1 l v P ω x then hhD b l v Y g a x ω else 0) fun a x => (cD a x).1
  obtain ⟨iG, eG⟩ := hsum (fun a x ω => if Sec1 l v P ω x then hhG b l v Y g a x ω else 0) fun a x => (cG a x).1
  obtain ⟨iR, eR⟩ := hsum (fun a x ω => (if Sec l v P ω x then 0 else hhP1 l v Y g a x ω) +
    if Sec1 l v P ω x then 0 else hhQ l v Y g a x ω) fun a x => (cP a x).2.1.add (cQ a x).2.1
  -- the dipoles
  have hiso : ∀ (ω : T2 L → Label (T2 L)) (y : T2 L), Isolated b l v Y (addFlip l v ω y) y ↔ Isolated b l v Y ω y := by
    intro ω y
    refine forall_congr' fun z => imp_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    exact imp_congr_right fun hz => not_congr (hh_fl_other l v ω hz)
  have hdip : ∀ a y, Integrable (fun ω => if Flipped l v ω y then (if Sec l v P ω y then (if Isolated b l v Y ω y then
        ‖amplAt l v Y g ω (y + ee a) - amplAt l v Y g ω (y - ee a)‖ ^ 2 else 0) else 0) else 0) (allMeasure (T2 L) (T2 L)) ∧
      ∫ ω, (if Sec1 l v P ω y then hhD b l v Y g a y ω else 0) ∂allMeasure (T2 L) (T2 L) =
        ∫ ω, (if Flipped l v ω y then (if Sec l v P ω y then (if Isolated b l v Y ω y then
          ‖amplAt l v Y g ω (y + ee a) - amplAt l v Y g ω (y - ee a)‖ ^ 2 else 0) else 0) else 0) ∂allMeasure (T2 L) (T2 L) := by
    intro a y
    have h1 : Integrable (fun ω => if Flipped l v ω y then (if Sec l v P ω y then (if Isolated b l v Y ω y then
        ‖amplAt l v Y g ω (y + ee a) - amplAt l v Y g ω (y - ee a)‖ ^ 2 else 0) else 0) else 0) (allMeasure (T2 L) (T2 L)) :=
      hh_ite (hh_measB fun B => y ∈ B (cellIdx l v y)) (hh_ite (mS y)
        (hh_ite (hh_isoB b l v Y y) ((hh_sq_A l v Y g hg (y + ee a)).sub (hh_sq_A l v Y g hg (y - ee a))).2))
    refine ⟨h1, ?_⟩
    have h := (hh_shift l v y (fun ω => if Sec l v P ω y then (if Isolated b l v Y ω y then
      ‖amplAt l v Y g ω (y + ee a) - amplAt l v Y g ω (y - ee a)‖ ^ 2 else 0) else 0) h1).2
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    beta_reduce
    unfold hhD
    by_cases c1 : Flipped l v ω y
    · rw [ite_eq_right (not_not.2 c1), ite_eq_right (fun c : ¬Flipped l v ω y ∧ _ => c.1 c1), ite_self]
    · rw [ite_eq_left c1]
      by_cases c3 : Sec1 l v P ω y
      · rw [ite_eq_left c3, ite_eq_left ((sec_add l v P ω y c1).2 c3)]
        by_cases c2 : Isolated b l v Y ω y
        · rw [ite_eq_left ((hiso ω y).2 c2), ite_eq_left ⟨c1, c2⟩]
        · rw [ite_eq_right fun c => c2 ((hiso ω y).1 c), ite_eq_right fun c => c2 c.2]
      · rw [ite_eq_right c3, ite_eq_right fun c => c3 ((sec_add l v P ω y c1).1 c)]
  obtain ⟨iDip, eDip⟩ := hsum (fun a y ω => if Flipped l v ω y then (if Sec l v P ω y then (if Isolated b l v Y ω y then
        ‖amplAt l v Y g ω (y + ee a) - amplAt l v Y g ω (y - ee a)‖ ^ 2 else 0) else 0) else 0) fun a y => (hdip a y).1
  have eDD : ∫ ω, dipP b l v Y P ω (amplAt l v Y g ω) ∂allMeasure (T2 L) (T2 L) =
      ∫ ω, ∑ a, ∑ x, (if Sec1 l v P ω x then hhD b l v Y g a x ω else 0) ∂allMeasure (T2 L) (T2 L) := by
    rw [eD]
    refine eDip.trans ?_
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => (hdip a y).2.symm
  refine ⟨iF, iDip, iG, iR, ?_⟩
  -- the pointwise inequality, integrated
  have hpt : ∀ ω, alpha2 * ∑ a, ∑ y, (if Sec1 l v P ω y then hhG b l v Y g a y ω else 0) ≤
      ∑ a, ∑ y, (if Sec1 l v P ω y then hhQ l v Y g a y ω else 0) +
        kap0 * ∑ a, ∑ y, (if Sec1 l v P ω y then hhD b l v Y g a y ω else 0) := by
    intro ω
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have hs : ∑ y, (if Sec1 l v P ω (y + ee a) then hhD b l v Y g a (y + ee a) ω else 0) =
        ∑ y, (if Sec1 l v P ω y then hhD b l v Y g a y ω else 0) :=
      Equiv.sum_comp (Equiv.addRight (ee a : T2 L)) fun y => if Sec1 l v P ω y then hhD b l v Y g a y ω else 0
    have h := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => gle_sec b l v Y P g hb a y ω
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, hs,
      add_self_div_two] at h
    exact h
  have hint : alpha2 * ∫ ω, gradP b l v Y P g ω ∂allMeasure (T2 L) (T2 L) ≤
      ∫ ω, ∑ a, ∑ y, (if Sec1 l v P ω y then hhQ l v Y g a y ω else 0) ∂allMeasure (T2 L) (T2 L) +
        kap0 * ∫ ω, dipP b l v Y P ω (amplAt l v Y g ω) ∂allMeasure (T2 L) (T2 L) := by
    rw [eDD, ← integral_const_mul, ← integral_const_mul, ← integral_add iQ (iD.const_mul kap0)]
    exact integral_mono (iG.const_mul alpha2) (iQ.add (iD.const_mul kap0)) hpt
  have hQ0 : 0 ≤ ∫ ω, ∑ a, ∑ y, (if Sec1 l v P ω y then hhQ l v Y g a y ω else 0) ∂allMeasure (T2 L) (T2 L) :=
    integral_nonneg fun ω => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun y _ => by
      split_ifs
      · exact hhQ_nonneg l v Y g a y ω
      · exact le_rfl
  have htot : (∑ a, ∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then sqn (hopVec g a x) else 0) =
      ∫ ω, freeP l v P ω (amplAt l v Y g ω) ∂allMeasure (T2 L) (T2 L) +
        ∫ ω, ∑ a, ∑ y, (if Sec1 l v P ω y then hhQ l v Y g a y ω else 0) ∂allMeasure (T2 L) (T2 L) +
        ∫ ω, restP l v Y P g ω ∂allMeasure (T2 L) (T2 L) := by
    have e1 : ∫ ω, restP l v Y P g ω ∂allMeasure (T2 L) (T2 L) =
        ∑ a, ∑ x, ∫ ω, ((if Sec l v P ω x then 0 else hhP1 l v Y g a x ω) +
          if Sec1 l v P ω x then 0 else hhQ l v Y g a x ω) ∂allMeasure (T2 L) (T2 L) := eR
    have e2 : ∫ ω, freeP l v P ω (amplAt l v Y g ω) ∂allMeasure (T2 L) (T2 L) =
        ∑ a, ∑ x, ∫ ω, (if Sec l v P ω x then hhP1 l v Y g a x ω else 0) ∂allMeasure (T2 L) (T2 L) := eF
    rw [e1, e2, eQ, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [(key a x).2.2, (cP a x).2.2, (cQ a x).2.2, integral_add (cP a x).2.1 (cQ a x).2.1]
    ring
  rw [htot]
  have h1 := mul_le_mul_of_nonneg_left hint (sub_nonneg.2 hδ1)
  have h2 := mul_nonneg hδ hQ0
  nlinarith [h1, h2]

end SquareTJ.Large31
