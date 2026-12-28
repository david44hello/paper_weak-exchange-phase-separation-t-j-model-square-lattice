-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullKeepManyCubes
public import WeakExchange.FullKeepManySmall
import Mathlib

/-! # Summing many-body non-full cells over a cover of the active band -/

@[expose] public section
noncomputable section
namespace WeakExchange.FullKeepMany
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open HubbardTexture (sq2)
open scoped Classical

variable {d : Dim} {L q l kc : ℕ} [NeZero L] {R w A ρ ζ ς η μ : ℝ}
  {K : Cells d L R w} {I N : Region d L} {P : Finset (Region d L)}
  {n : Sites d L → Fin 3 → ℝ} {u : Spinor} {x y z : Sites d L} {p : Pair d L}

variable {Q H O : Region d L} {t : Sites d L}

/-- Only coverage of the active exterior band is needed. The small cells
may straddle several q-cubes. -/
def Covers (R w : ℝ) (q : ℕ) (I Q : Region d L) : Prop :=
  ∀ x ∉ I, rescaledDist R I x ≤ 5*w → ∃ t ∈ Q, x ∈ cube q t

lemma covers_surface (g : Geometry K I P q l A) (hd : q ∣ L) (hi : I.Nonempty)
    (hloc : ∀ t ∈ corners d L q,
      (cube q t ∩ thicken d (10*w*R) (rim d I ∪ rim d Iᶜ)).Nonempty →
        t ∈ surfaceCubes d q O) :
    Covers R w q I (surfaceCubes d q O) := by
  intro x hx hu
  obtain ⟨t,ht,hx',_⟩ := mem_surfaceCubes_of_rescaledDist_le g.q_pos hd
    (by linarith only [g.hR] : 0 < R) hi hloc hx (by linarith only [hu,g.hw])
  exact ⟨t,ht,hx'⟩

lemma entry_base_le (g : Geometry K I P q l A) (hz : z ∈ cubeActiveCells K q I t)
    (η ς ζ : ℝ) (p : Pair d L) (H : Region d L) :
    baseEntry K I η ς ζ A p H t z + remainder d R w l ≤ entry K q l I η ς ζ A p H t z := by
  have hw : 0 < w := by linarith only [g.hw]
  have := shellFactor_pos g.A_nonneg d
  rw [entry,ite_eq_left hz]
  exact le_add_of_nonneg_right (by split <;> positivity)

lemma empty_allocation (g : Geometry K I P q l A) (cover : Covers R w q I Q)
    (hz : z ∈ activeCells K I) (he : p.eEmpty η Iᶜ (K.large z))
    (H : Region d L) (ς ζ : ℝ) :
    ∃ t ∈ Q, emptyPrice K I A l z ≤ entry K q l I η ς ζ A p H t z := by
  have hw : 0 < w := by linarith only [g.hw]
  obtain ⟨hor,x,hx,hI,h5⟩ := Finset.mem_filter.mp hz
  by_cases hs : MeetsShell K I z
  · obtain ⟨y,hy,hyI,hShell⟩ := hs
    have hy5 : rescaledDist R I y ≤ 5*w := by
      rcases hShell with h|h <;> linarith [g.hw]
    obtain ⟨t,ht,hyt⟩ := cover y hyI hy5
    have hact : z ∈ cubeActiveCells K q I t :=
      Finset.mem_filter.mpr ⟨hor,y,Finset.mem_inter.mpr ⟨hy,hyt⟩,hyI,hy5⟩
    have hbox : z ∈ shellBoxes K q I η p t := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hor,y,Finset.mem_inter.mpr ⟨hy,hyt⟩,hyI,hShell⟩,he⟩
    refine ⟨t,ht,?_⟩
    rw [emptyPrice,ite_eq_left (show MeetsShell K I z from ⟨y,hy,hyI,hShell⟩),
      entry,ite_eq_left hact,ite_eq_left hbox]
    linarith only [baseEntry_nonneg g.A_nonneg hw K I η ς ζ p H t z]
  · obtain ⟨t,ht,hxt⟩ := cover x hI h5
    have hact : z ∈ cubeActiveCells K q I t :=
      Finset.mem_filter.mpr ⟨hor,x,Finset.mem_inter.mpr ⟨hx,hxt⟩,hI,h5⟩
    refine ⟨t,ht,le_trans ?_ (entry_base_le g hact η ς ζ p H)⟩
    rw [emptyPrice,ite_eq_right hs,zero_add]
    exact le_add_of_nonneg_left (baseEntry_nonneg g.A_nonneg hw K I η ς ζ p H t z)

theorem empty_hot_le_active (g : Geometry K I P q l A) (sc : Scales d L R ς ζ μ kc)
    (hu : sq2 u = 1) (hn : ∀ t, vecNormSq (n t) = 1) (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64)
    (H : Region d L) (hz : z ∈ activeCells K I) (he : p.eEmpty η Iᶜ (K.large z))
    (hη : η ≤ tolerance d ς ζ) :
    hotPrice K l q kc ς ζ η μ ρ u I H p n P z ≤ emptyPrice K I A l z :=
  empty_collar_le_active g sc hu hn hρ h64
    (hot_cutoff (by linarith only [g.hR]) (by linarith only [g.hw]) K q I
      (origNonFullRegion K η I p) H) Finset.subset_union_left hz he hη

theorem hot_allocation (g : Geometry K I P q l A) (sc : Scales d L R ς ζ μ kc)
    (hu : sq2 u = 1) (hn : ∀ t, vecNormSq (n t) = 1) (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64)
    (hi : I.Nonempty) (hη : η ≤ tolerance d ς ζ) (cover : Covers R w q I Q) (hH : H ⊆ Q)
    (hz : z ∈ origNonFullCells K η I p) :
    ∃ t ∈ Q, hotPrice K l q kc ς ζ η μ ρ u I H p n P z ≤ entry K q l I η ς ζ A p H t z := by
  have hr : 0 < R := by linarith only [g.hR]
  have hw : 0 < w := by linarith only [g.hw]
  have hrem := remainder_nonneg d hr hw l
  obtain ⟨ha,hf⟩ := Finset.mem_filter.mp hz
  by_cases he : p.eEmpty η Iᶜ (K.large z)
  · obtain ⟨t,ht,hpay⟩ := empty_allocation g cover ha he H ς ζ
    exact ⟨t,ht,(empty_hot_le_active g sc hu hn hρ h64 H ha he hη).trans hpay⟩
  obtain ⟨hor,x,hx,hI,h5⟩ := Finset.mem_filter.mp ha
  by_cases hot : InsideHot K q I H z
  · obtain ⟨t,ht,hxt⟩ := Finset.mem_biUnion.mp (hot x hx hI h5)
    have hact : z ∈ cubeActiveCells K q I t :=
      Finset.mem_filter.mpr ⟨hor,x,Finset.mem_inter.mpr ⟨hx,hxt⟩,hI,h5⟩
    have hζR : 1 ≤ ζ*R := by linarith only [(div_le_iff₀ sc.hζ).mp sc.large]
    refine ⟨t,hH ht,(inside_hot_le g hi hu hn hρ h64 ha hot hζR ς η μ kc p).trans
      (le_trans ?_ (entry_base_le g hact η ς ζ p H))⟩
    rw [baseEntry,ite_eq_left ht,shellFactor]
    linarith only [hrem,pow_nonneg hw.le (d.toNat-1)]
  · unfold InsideHot at hot
    push Not at hot
    obtain ⟨y,hy,hyI,hy5,hout⟩ := hot
    obtain ⟨t,ht,hyt⟩ := cover y hyI hy5
    have hc : t ∉ H := fun h => hout (Finset.mem_biUnion.mpr ⟨t,h,hyt⟩)
    have hact : z ∈ cubeActiveCells K q I t :=
      Finset.mem_filter.mpr ⟨hor,y,Finset.mem_inter.mpr ⟨hy,hyt⟩,hyI,hy5⟩
    have hb : p.eBad R η Iᶜ (K.large z) := ⟨hf,he⟩
    refine ⟨t,ht,(bad_hot_le g sc hu hn hρ h64 H ha hb).trans
      (le_trans ?_ (entry_base_le g hact η ς ζ p H))⟩
    rw [baseEntry,ite_eq_right hc,badWeight,ite_eq_left hb]
    exact le_add_of_nonneg_right hrem

/-- Sum a non-full subfamily, with no alignment assumption between the
small-cell grid and the surface cubes. -/
theorem hot_sum_le (g : Geometry K I P q l A) (sc : Scales d L R ς ζ μ kc)
    (hu : sq2 u = 1) (hn : ∀ t, vecNormSq (n t) = 1) (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64)
    (hi : I.Nonempty) (hη : η ≤ tolerance d ς ζ) (cover : Covers R w q I Q) (hH : H ⊆ Q)
    (h6 : 6*w*R ≤ q) (hsmall : (2*(l:ℝ)+6)*w ≤ R)
    {Z : Region d L} (hZ : Z ⊆ origNonFullCells K η I p) :
    ∑ z ∈ Z, hotPrice K l q kc ς ζ η μ ρ u I H p n P z ≤
      ∑ t ∈ Q, cubeBudget K q I η ς ζ A p H t := by
  let f := entry K q l I η ς ζ A p H
  calc
    _ ≤ ∑ z ∈ Z, ∑ t ∈ Q, f t z := by
      refine Finset.sum_le_sum fun z hz => ?_
      obtain ⟨t,ht,hpay⟩ := hot_allocation g sc hu hn hρ h64 hi hη cover hH (hZ hz)
      exact hpay.trans (Finset.single_le_sum (f := fun t => f t z)
        (fun t _ => entry_nonneg g η ς ζ p H t z) ht)
    _ = ∑ t ∈ Q, ∑ z ∈ Z, f t z := Finset.sum_comm
    _ ≤ _ := by
      refine Finset.sum_le_sum fun t _ => le_trans ?_ (sum_entry_le g h6 hsmall η ς ζ p H t)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun z _ _ => entry_nonneg g η ς ζ p H t z)

end WeakExchange.FullKeepMany
