-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ForcedFullMean
public import WeakExchange.FullChargeSurface
import Mathlib

/-! # Far boxes and their bad neighbors use only cold cubes -/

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

variable {O : Region d L} {a b : Sites d L}

def coldBad (K : Cells d L R w) (η : ℝ) (q : ℕ) (I H : Region d L) (p : Pair d L) :=
  (FullCharge.badBoxes K η I p).filter fun z => Disjoint (K.box z) (hotRegion q H)

def farAdjacent (K : Cells d L R w) (η : ℝ) (q : ℕ) (I H : Region d L) (p : Pair d L) :=
  (farFull K η q I H p).filter fun z =>
    ¬ K.box z ⊆ away d (2*R) (origNonFullRegion K η I p)

/-- A one-cell grid shift from a far cell still misses every hot cube.
The grid offset need not vanish. -/
lemma neighbor_disjoint (ha : a ∈ farHotCells K q I H) (hb : a ∈ neighborhood d K.k 1 b) :
    Disjoint (K.box b) (hotRegion q H) := by
  have ht : torusMaxDist a b ≤ 1 * K.k := by
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hb
    exact step_distance b fun i => Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk i)
  refine Finset.disjoint_left.mpr fun x hx hh => (Finset.mem_filter.mp ha).2
    ⟨a,Finset.mem_inter.mpr ⟨Whitney.self_mem_cube K.pos a,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hh,?_⟩⟩⟩
  have hd : torusMaxDist a x ≤ 1*K.k + K.k :=
    (GluePrice.torusMaxDist_triangle a b x).trans (Nat.add_le_add ht
      (GluePrice.torusMaxDist_le_of_mem_cube (Whitney.self_mem_cube K.pos b) hx))
  have hd' : (torusMaxDist a x:ℝ) ≤ 1*(K.k:ℝ)+K.k := by exact_mod_cast hd
  linarith only [hd',K.size.2,Nat.cast_nonneg (α := ℝ) K.k]

theorem farAdjacent_card (K : Cells d L R w) (hr : 1 ≤ R) (hw : 24 ≤ w)
    (hq : 40*w*R ≤ (q:ℝ)) (ht : ThickBoxes d q Iᶜ) (he : 2*η < rhoStarConst d)
    (H : Region d L) (p : Pair d L) :
    (farAdjacent K η q I H p).card ≤
      (3^d.toNat - 1) * (coldBad K η q I H p).card := by
  let B := coldBad K η q I H p
  have hs : farAdjacent K η q I H p ⊆ B.biUnion fun b => (neighborhood d K.k 1 b).erase b := by
    intro a ha
    obtain ⟨ha',hn⟩ := Finset.mem_filter.mp ha
    obtain ⟨hfar,hf⟩ := Finset.mem_filter.mp ha'
    have had : a ∈ FullCharge.adjacentFull K η I p := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hfar).1,hf⟩,hn⟩
    obtain ⟨b,hb,hab⟩ := Finset.mem_biUnion.mp
      (FullCharge.adjacentFull_subset K hr hw hq ht he p had)
    exact Finset.mem_biUnion.mpr ⟨b,Finset.mem_filter.mpr
      ⟨hb,neighbor_disjoint hfar (Finset.mem_erase.mp hab).2⟩,hab⟩
  refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _ ∈ B, (3^d.toNat - 1) := by
      refine Finset.sum_le_sum fun b _ => ?_
      rw [Finset.card_erase_of_mem (Absorb.mem_neighborhood_self K.k 1 b)]
      exact Nat.sub_le_sub_right (neighborhood_card (d := d) (q := K.k) (r := 1) b) 1
    _ = _ := by rw [Finset.sum_const,smul_eq_mul,mul_comm]

lemma cold_cover (g : FullKeepMany.Geometry K I P q l A) (hi : I.Nonempty)
    (loc : ExceptionMap.Localized R w q O I) (ha : a ∈ activeCells K I)
    (hd : Disjoint (K.box a) (hotRegion q H)) :
    ∃ t ∈ surfaceCubes d q O \ H, a ∈ cubeActiveCells K q I t := by
  obtain ⟨t,ht,hat⟩ := ExceptionMap.exists_surface_cube K
    (by linarith only [g.hR]) g.q_pos hi loc ha
  refine ⟨t,Finset.mem_sdiff.mpr ⟨ht,fun h => ?_⟩,hat⟩
  obtain ⟨_,x,hx,_⟩ := Finset.mem_filter.mp hat
  obtain ⟨hk,hxt⟩ := Finset.mem_inter.mp hx
  exact Finset.disjoint_left.mp hd hk (Finset.mem_biUnion.mpr ⟨t,h,hxt⟩)

lemma coldBad_le (g : FullKeepMany.Geometry K I P q l A) (hi : I.Nonempty)
    (loc : ExceptionMap.Localized R w q O I) (η : ℝ) (H : Region d L) (p : Pair d L) :
    ((coldBad K η q I H p).card:ℝ) ≤
      ∑ t ∈ surfaceCubes d q O \ H, badSample K η q I p t := by
  let T := fun t => (cubeActiveCells K q I t).filter fun z => p.eBad R η Iᶜ (K.large z)
  have h : ∀ z ∈ coldBad K η q I H p, ∃ t ∈ surfaceCubes d q O \ H, z ∈ T t := by
    intro z hz
    obtain ⟨hb,hd⟩ := Finset.mem_filter.mp hz
    obtain ⟨ha,hbad⟩ := Finset.mem_filter.mp hb
    obtain ⟨t,ht,hzt⟩ := cold_cover g hi loc ha hd
    exact ⟨t,ht,Finset.mem_filter.mpr ⟨hzt,hbad⟩⟩
  refine (FullCharge.card_le_sum_of_cover _ _ T h).trans (Finset.sum_le_sum fun t _ => ?_)
  unfold T badSample
  rw [← Finset.sum_boole]
  refine Finset.sum_le_sum fun z _ => ?_
  split
  · exact le_add_of_nonneg_right (NearSurface.localTrace_nonneg p _)
  · exact le_rfl

/-- Same ordinary coefficients for the surface cubes left after deleting H. -/
theorem cold_count_le (g : FullKeepMany.Geometry K I P q l A) (hi : I.Nonempty)
    (loc : ExceptionMap.Localized R w q O I) (h6 : 6*w*R ≤ (q:ℝ))
    (η : ℝ) (H : Region d L) (p : Pair d L) :
    FullCharge.priceFactor d A * w^(d.toNat-2) * (farFull K η q I H p).card +
      FullCharge.badFactor d w * (coldBad K η q I H p).card ≤
      ∑ t ∈ surfaceCubes d q O \ H, (FullCharge.badFactor d w * badSample K η q I p t +
        FullCharge.areaFactor d A / w * ((q:ℝ)/R)^(d.toNat-1)) := by
  have hw : 0 < w := by linarith only [g.hw]
  have hp := FullCharge.priceFactor_pos d g.A_nonneg
  have hc := FullCharge.card_le_sum_of_cover (farFull K η q I H p) (surfaceCubes d q O \ H)
    (cubeActiveCells K q I) (by
      intro z hz
      have hf := (Finset.mem_filter.mp hz).1
      exact cold_cover g hi loc (Finset.mem_filter.mp hf).1
        (neighbor_disjoint hf (Absorb.mem_neighborhood_self K.k 1 z)))
  rw [Finset.sum_add_distrib,add_comm,← Finset.mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left (coldBad_le g hi loc η H p)
    (FullCharge.badFactor_nonneg d hw.le)) ?_
  refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ =>
    FullCharge.area_le K g.hR (by linarith only [g.hw]) h6 g.h2q g.planes_le t

end WeakExchange.ForcedFull
