-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ForcedFullAllBudget
import Mathlib

/-! # Shared spin average over every active box -/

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

open MeasureTheory
variable {O : Region d L}

/-- The surface localization hypothesis covers every active exterior point.
No alignment between the cell origins and the q-grid is required. -/
lemma covers_localized (hr : 0 < R) (hq : 0 < q) (hi : I.Nonempty)
    (loc : ExceptionMap.Localized R w q O I) :
    Covers R w q I (surfaceCubes d q O) := by
  intro x hx hu
  have hall : x ∈ (corners d L q).biUnion (cube q) := by
    rw [GluePrice.corners_biUnion_cube hq]
    exact Finset.mem_univ _
  obtain ⟨t,ht,hxt⟩ := Finset.mem_biUnion.mp hall
  refine ⟨t,loc t ht ⟨x,Finset.mem_inter.mpr ⟨hxt,?_⟩⟩,hxt⟩
  obtain ⟨u,hu',he⟩ := exists_mem_rim_eq_distSet hi hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ x,u,Finset.mem_union_left _ hu',?_⟩
  rw [he]
  have h : (distSet x I : ℝ) ≤ 5*w*R := (div_le_iff₀ hr).mp hu
  linarith only [h,Nat.cast_nonneg (α := ℝ) (distSet x I)]

variable (s : Side I τ P ι κ)

/-- Mass times the actual signed hot price, with one spin for all active boxes. -/
def allCost (K : Cells d L R w) (l q kc : ℕ) (ς ζ η μ : ℝ) (H : Region d L)
    (i : SpinGrid.Index w) (ω : ReadSpace I τ P ι) :=
  s.mass ω * ∑ z ∈ activeBoxes K I,
    hotPrice K l q kc ς ζ η μ (seaCap d μ) (SpinGrid.spin w i) I H
      (s.pair ω) (s.dir ς kc ω) P z

theorem all_integrable (K : Cells d L R w) (l q : ℕ) (H : Region d L)
    (S : SpinScales d L R w ς ζ η kc) (sc : Scales d L R ς ζ μ kc)
    (hτ : 0 < τ) (i : SpinGrid.Index w) :
    Integrable (allCost s K l q kc ς ζ η μ H i) (readMeasure I τ P ι) := by
  have he : allCost s K l q kc ς ζ η μ H i = fun ω =>
      ∑ z ∈ activeBoxes K I, cost s K l q kc ς ζ η μ H ω z i := by
    funext ω
    rw [allCost,Finset.mul_sum]
    rfl
  rw [he]
  exact integrable_finsetSum _ fun z _ => cost_integrable s K l q H S sc hτ z i

/-- The complementary filters use the original classification, including
originally full boxes forced into the enlarged non-full region. -/
lemma all_le_full_add (g : FullKeepMany.Geometry K I P q l A)
    (S : SpinScales d L R w ς ζ η kc) (sc : Scales d L R ς ζ μ kc)
    (hη : η ≤ tolerance d ς ζ) (cover : Covers R w q I (surfaceCubes d q O))
    (hH : H ⊆ surfaceCubes d q O) (h6 : 6*w*R ≤ q) (hsmall : (2*(l:ℝ)+6)*w ≤ R)
    (ω : ReadSpace I τ P ι) (i : SpinGrid.Index w) :
    allCost s K l q kc ς ζ η μ H i ω ≤
      fullCost s K l q kc ς ζ η μ H i ω +
        s.mass ω * ∑ t ∈ surfaceCubes d q O, cubeBudget K q I η ς ζ A (s.pair ω) H t := by
  rw [allCost,← Finset.sum_filter_add_sum_filter_not (activeBoxes K I)
    (fun z => (s.pair ω).eFull R η Iᶜ (K.large z)),mul_add,Finset.mul_sum]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (nsqSide_nonneg _))
  exact FullKeepMany.hot_sum_le g sc (SpinGrid.spin_unit w i) (s.dir_unit S.hς kc ω)
    (seaCap_nonneg d μ) (HotRegular.seaCap_le_sixty_four d sc.close) s.nonempty hη
    cover hH h6 hsmall (Finset.Subset.refl _)

/-- At fixed reading only cold cubes can receive the bad sample.
The empty shell charge applies on both sides of the split. -/
theorem mean_all_le (g : FullKeepMany.Geometry K I P q l A)
    (hq : 40*w*R ≤ (q:ℝ)) (hsmall : (2*(l:ℝ)+6)*w ≤ R)
    (S : SpinScales d L R w ς ζ η kc) (sc : Scales d L R ς ζ μ kc)
    (ht : ThickBoxes d q Iᶜ) (hη : η ≤ tolerance d ς ζ)
    (hb : HoleBound d L R w ς ζ η μ kc) (hc : FullCharge.CellBounds d L R w ς ζ η μ q kc)
    (loc : ExceptionMap.Localized R w q O I) (hH : H ⊆ surfaceCubes d q O)
    (ω : ReadSpace I τ P ι) :
    (SpinGrid.law w).mean (fun i => allCost s K l q kc ς ζ η μ H i ω) ≤
      s.mass ω * ((∑ t ∈ H, hotSample K q I η A (s.pair ω) t) +
        ∑ t ∈ surfaceCubes d q O \ H, FullCharge.sampleBudget K q I η ς ζ A (s.pair ω) t) := by
  have hr := zero_lt_one.trans_le S.hR
  have h6 : 6*w*R ≤ (q:ℝ) := by linarith only [hq,Nat.cast_nonneg (α := ℝ) q]
  have cover := covers_localized hr g.q_pos s.nonempty loc
  have h := (SpinGrid.law w).mean_le fun i _ =>
    all_le_full_add s g S sc hη cover hH h6 hsmall ω i
  rw [Law.mean_add,Law.mean_const] at h
  have hf := mean_full_le s g hq S sc ht (tolerance_spec hη).1 hb hc loc ω H
  refine h.trans ((add_le_add hf le_rfl).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (all_budget_le hr (by linarith only [S.hw]) g.A_nonneg
    K I η ς ζ (s.pair ω) hH q) (nsqSide_nonneg _)

end WeakExchange.ForcedFull
