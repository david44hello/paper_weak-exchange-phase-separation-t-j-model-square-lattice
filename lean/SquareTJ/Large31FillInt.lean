-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31FillMean
public import SquareTJ.Large31JumpLabelHop
import Mathlib

/-!
# The sum of the jumps is integrable, and `GapSum` (`SquareTJ.Large31FillInt`)

For fixed sets of flipped sites `jumpTotal` is a finite sum of squares of linear combinations of the amplitudes, and these are square
integrable. The label takes only finitely many values of its flipped sites.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open MeasureTheory
open scoped BigOperators

section General
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma memLp_fill (N : Finset ℕ) (K : ℕ) (A : ℕ → Ω → ℂ) (hA : ∀ p, MemLp (A p) 2 μ) (i : ℕ) :
    MemLp (fun ω => Fill.fill N K (fun p => A p ω) i) 2 μ := by
  unfold Fill.fill
  exact (memLp_finsetSum _ fun x _ => hA x).const_mul _

/-- The jumps of the filled function on one line, for fixed bad sites. -/
lemma integrable_jumps (N : Finset ℕ) (K m : ℕ) (A : ℕ → Ω → ℂ) (hA : ∀ p, MemLp (A p) 2 μ) :
    Integrable (fun ω => ∑ i ∈ Fill.jset N K (fun p => A p ω) m,
      ‖Fill.fill N K (fun p => A p ω) (i + 1) - Fill.fill N K (fun p => A p ω) i‖ ^ 2 / 2 ^ Fill.jlev N K i) μ := by
  classical
  have e : (fun ω => ∑ i ∈ Fill.jset N K (fun p => A p ω) m,
      ‖Fill.fill N K (fun p => A p ω) (i + 1) - Fill.fill N K (fun p => A p ω) i‖ ^ 2 / 2 ^ Fill.jlev N K i) =
      fun ω => ∑ i ∈ (Finset.range m).filter (fun i => 1 ≤ Fill.jlev N K i),
        ‖Fill.fill N K (fun p => A p ω) (i + 1) - Fill.fill N K (fun p => A p ω) i‖ ^ 2 / 2 ^ Fill.jlev N K i := by
    funext ω
    refine Finset.sum_subset (fun i hi => ?_) (fun i hi hi' => ?_)
    · obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hi
      exact Finset.mem_filter.2 ⟨h1, h2⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
      have h3 : Fill.fill N K (fun p => A p ω) (i + 1) = Fill.fill N K (fun p => A p ω) i := by
        by_contra hc
        exact hi' (Finset.mem_filter.2 ⟨h1, h2, hc⟩)
      rw [h3, sub_self, norm_zero]
      simp
  rw [e]
  refine integrable_finsetSum _ fun i _ => Integrable.div_const ?_ _
  have h := (memLp_fill N K A hA (i + 1)).sub (memLp_fill N K A hA i)
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h

end General

section Labels
variable [Mesh] {L : ℕ} [NeZero L]

lemma memLp_amplAt (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (hg : IsHoleFamily Y g) (x : T2 L) :
    MemLp (fun ω => amplAt l v Y g ω x) 2 (allMeasure (T2 L) (T2 L)) := by
  have h1 := measurable_amplAt l v Y g x
  refine (memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).2 ?_
  exact (integral_ampl (cellIdx l v) (insert x Y) (g x) (hg.2 x)).1

/-- `jumpTotal` is integrable, for every square integrable function `U` and every condition on the flipped sites. -/
theorem integrable_jumpTotal (l : ℕ) (v : T2 L) (a : Fin 2) (K : ℕ) (bad : (T2 L → Finset (T2 L)) → T2 L → Prop)
    (U : (T2 L → Label (T2 L)) → T2 L → ℂ) (hU : ∀ x, MemLp (fun ω => U ω x) 2 (allMeasure (T2 L) (T2 L))) :
    Integrable (fun ω => jumpTotal l v a K (bad fun I => (ω I).2) (U ω)) (allMeasure (T2 L) (T2 L)) := by
  classical
  have h1 : ∀ β : T2 L → Finset (T2 L), Integrable (fun ω => jumpTotal l v a K (bad β) (U ω)) (allMeasure (T2 L) (T2 L)) := by
    intro β
    unfold jumpTotal
    refine integrable_finsetSum _ fun s _ => ?_
    by_cases h : cellPos l v a s = 0 ∧ 4 * (lineBad l v a K (bad β) s).card ≤ 2 ^ (K - 1)
    · simp only [ite_eq_left h]
      exact integrable_jumps _ K _ (fun p ω => U ω (onLine l v a s p)) fun p => hU _
    · simp only [ite_eq_right h]
      exact integrable_zero _ _ _
  have e : (fun ω => jumpTotal l v a K (bad fun I => (ω I).2) (U ω)) = fun ω => ∑ β : T2 L → Finset (T2 L),
      Set.indicator {ω : T2 L → Label (T2 L) | (fun I => (ω I).2) = β} (fun ω => jumpTotal l v a K (bad β) (U ω)) ω := by
    funext ω
    rw [Finset.sum_eq_single (fun I => (ω I).2)]
    · symm
      exact Set.indicator_of_mem (show ω ∈ {ω' : T2 L → Label (T2 L) | (fun I => (ω' I).2) = fun I => (ω I).2} from rfl) _
    · intro β _ hβ
      have hn : ω ∉ {ω' : T2 L → Label (T2 L) | (fun I => (ω' I).2) = β} := fun h => hβ (Eq.symm h)
      exact Set.indicator_of_notMem hn _
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [e]
  refine integrable_finsetSum _ fun β _ => (h1 β).indicator ?_
  exact measurable_flips fun B => B = β

end Labels

/-- **Equation (3.8) for the free part.** -/
theorem gapSum : GapSum := by
  obtain ⟨C, hC, H⟩ := gap_sum_bound
  refine ⟨C, hC, ?_⟩
  intro _ L _ l K a f bad hl hL hK hK' hf hbad
  exact ⟨fun v Y => integrable_jumpTotal l v a K (bad v Y) (fun ω => amplAt l v Y (f Y) ω) fun x => memLp_amplAt l v Y (f Y) (hf Y) x,
    H L l K a f bad hl hL hK hK' hf hbad⟩

end SquareTJ.Large31
