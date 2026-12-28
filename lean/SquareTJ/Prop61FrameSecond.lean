-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Prop61FrameHits
public import SquareTJ.Prop61FrameShape
public import SquareTJ.Prop61FrameSign
public import SquareTJ.Prop61FrameSplit
public import SquareTJ.CrudeLocalDefs
import Mathlib

/-!
# The strip price of the second surface (`SquareTJ.Prop61FrameSecond`)

`SecondStrip2D` from the locality of the near-surface energy. A cube splits into at most 36 parts.
On each part the second surface is near a translate, by a vector with entries `± T`, of the
snapped surface of a union of cubes. The translated part lies in at most nine cubes.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Prop61Frame

open MeasureTheory WeakExchange WeakExchange.CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.GlueCov2D SquareTJ.GlueRef2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

local instance instDecidableEqSitesFrameSec {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L] {q p l T kc : ℕ} [NeZero p]

lemma dvd_val_int {k : ℕ} (hkL : k ∣ L) {n : ℤ} (hn : (k : ℤ) ∣ n) : k ∣ ((n : ℤ) : ZMod L).val := by
  have hv : ((((n : ℤ) : ZMod L).val : ℕ) : ℤ) = n % (L : ℤ) := ZMod.val_intCast n
  have h : (k : ℤ) ∣ (((n : ℤ) : ZMod L).val : ℤ) := by
    rw [hv, Int.emod_def]
    exact dvd_sub hn ((Int.natCast_dvd_natCast.mpr hkL).mul_right _)
  exact_mod_cast h

lemma mem_corners_int {k : ℕ} (hkL : k ∣ L) (n : Fin 2 → ℤ) (hn : ∀ j, (k : ℤ) ∣ n j) :
    (fun j => ((n j : ℤ) : ZMod L) : Sites .d2 L) ∈ corners .d2 L k :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => dvd_val_int hkL (hn j)⟩

/-- The four vectors with entries `± T`. -/
def signVec (T : ℕ) (ε : Fin 2 → Bool) : Sites .d2 L :=
  fun j => (((if ε j then (T : ℤ) else -(T : ℤ)) : ℤ) : ZMod L)

lemma exists_signVec (q T : ℕ) (z : Sites .d2 L) : ∃ ε, sgVec q T z = signVec T ε := by
  refine ⟨fun j => !decide (2 * ((z j).val % q) < q), funext fun j => ?_⟩
  unfold sgVec sg signVec
  by_cases h : 2 * ((z j).val % q) < q
  · simp [h]
  · simp [h]

lemma signVec_mem (hkL : 2 ^ kc ∣ L) (hkT : 2 ^ kc ∣ T) (ε : Fin 2 → Bool) :
    (signVec T ε : Sites .d2 L) ∈ corners .d2 L (2 ^ kc) := by
  refine mem_corners_int hkL _ fun j => ?_
  have h : ((2 ^ kc : ℕ) : ℤ) ∣ (T : ℤ) := Int.natCast_dvd_natCast.mpr hkT
  split_ifs
  · exact h
  · exact (dvd_neg).mpr h

lemma add_cubeOff_mem (hqL : q ∣ L) {Q : Sites .d2 L} (hQ : Q ∈ corners .d2 L q)
    (e : Fin 2 → Fin 3) : Q + cubeOff q e ∈ corners .d2 L q :=
  mem_corners_add_of_dvd (dvd_refl q) hqL hQ (mem_corners_int hqL _ fun j => dvd_mul_left _ _)

/-- A site lies in the snapped region if and only if the corner of its cell does. -/
lemma mem_snapped (hp : CellParams L p l) (h2l : 2 * l ≤ L) (O : Region .d2 L) (v : Sites .d2 L)
    (P : PartDraw .d2 L p l) (u : Sites .d2 L) :
    u ∈ snappedBoundary p l O v P ↔ partCorner P (partCellOf P u) - v ∈ O := by
  rw [← mem_shiftRegion]
  unfold snappedBoundary snapRegion
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨J, hJ, huJ⟩
    rw [(partCellOf_eq_iff hp h2l P u J).mpr huJ]
    exact (Finset.mem_filter.mp hJ).2
  · exact fun h => ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
      mem_partCell_partCellOf hp h2l P u⟩

lemma dist_corner (hp : CellParams L p l) (h2l : 2 * l ≤ L) (P : PartDraw .d2 L p l)
    (u : Sites .d2 L) : torusMaxDist u (partCorner P (partCellOf P u)) < 2 * l := by
  have h : u ∈ snappedBoundary p l {partCorner P (partCellOf P u)} 0 P :=
    (mem_snapped hp h2l _ 0 P u).mpr (by rw [sub_zero]; exact Finset.mem_singleton_self _)
  obtain ⟨a, ha, hd⟩ := snappedBoundary_approx_in hp h
  rwa [Finset.mem_singleton.mp ha, add_zero] at hd

/-- Snapped surfaces are covariant. -/
lemma snapped_shift (O : Region .d2 L) (v a : Sites .d2 L) (P : PartDraw .d2 L p l) :
    shiftRegion (snappedBoundary p l O v P) a = snappedBoundary p l O (v + a) (shiftPartDraw a P) := by
  ext x
  rw [mem_shiftRegion]
  unfold snappedBoundary snapRegion
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_shiftRegion,
    partCorner_shiftPartDraw]
  refine exists_congr fun J => and_congr (by rw [show partCorner P J + a - (v + a) =
    partCorner P J - v by abel]) ?_
  rw [partCell_shiftPartDraw]
  exact ⟨fun h => Finset.mem_image.mpr ⟨x - a, h, sub_add_cancel x a⟩, fun h => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    rwa [add_sub_cancel_right]⟩

open Classical in
/-- Index set of the union of cubes which gives the second surface near the cube `h`. -/
def freeCubes (q : ℕ) (S : Finset (Sites .d2 L)) (h : Sites .d2 L) : Finset (Sites .d2 L) :=
  (corners .d2 L q).filter fun c => ¬ blocked S h c

lemma freeCubes_subset (q : ℕ) (S : Finset (Sites .d2 L)) (h : Sites .d2 L) :
    freeCubes q S h ⊆ corners .d2 L q := by
  classical
  exact Finset.filter_subset _ _

lemma mem_freeCubes {S : Finset (Sites .d2 L)} {h c : Sites .d2 L} :
    c ∈ freeCubes q S h ↔ c ∈ corners .d2 L q ∧ ¬ blocked S h c := by
  classical
  exact Finset.mem_filter

open Classical in
/-- Part of a cube on which the base point `x - v` has cube `h` and vector `w`. -/
def cubePart (q T : ℕ) (Q v h w : Sites .d2 L) : Region .d2 L :=
  (cube q Q).filter fun x => Whitney.cornerOf (d := .d2) q (x - v) = h ∧ sgVec q T (x - v) = w

/-- On one part the second surface is a translate of a snapped union of cubes. -/
lemma agree_part {R : ℝ} (hq : 0 < q) (hqL : q ∣ L) (hp : CellParams L p l) (h2l : 2 * l ≤ L)
    (hR : 1 ≤ R) (hl : (l : ℝ) ≤ R) (hT : 10 * R ≤ (T : ℝ)) (hTq : 16 * T ≤ q) (hTL : T < L)
    {S : Finset (Sites .d2 L)} (hS : S ⊆ corners .d2 L q) (P : PartDraw .d2 L p l)
    (Q v h w : Sites .d2 L) :
    CrudeLocal.AgreeNear (5 * R) (cubePart q T Q v h w)
      (snappedBoundary p l (Geometry.outerSet T (S.biUnion (cube q))) v P)
      (snappedBoundary p l ((freeCubes q S h).biUnion (cube q)) (v + -w) P) := by
  intro y hy u hu
  obtain ⟨-, hyh, hyw⟩ := Finset.mem_filter.mp hy
  rw [mem_snapped hp h2l, mem_snapped hp h2l]
  set k := partCorner P (partCellOf P u) with hk
  have hd1 : torusMaxDist u k < 2 * l := dist_corner hp h2l P u
  have hT1 : 1 ≤ T := by
    have : (1 : ℝ) ≤ (T : ℝ) := by linarith
    exact_mod_cast this
  have hd2 : torusMaxDist (y - v) (k - v) ≤ T - 1 := by
    have h1 : torusMaxDist (y - v) (k - v) = torusMaxDist y k := by
      rw [← maxDist_add (y - v) (k - v) v, sub_add_cancel, sub_add_cancel]
    have h2 := Whitney.torusMaxDist_triangle (d := .d2) y u k
    rw [Whitney.torusMaxDist_comm (d := .d2) y u] at h2
    rw [h1]
    have h3 : ((torusMaxDist y k : ℕ) : ℝ) ≤ (torusMaxDist u y : ℝ) + (torusMaxDist u k : ℝ) := by
      exact_mod_cast h2
    have h4 : (torusMaxDist u k : ℝ) + 1 ≤ 2 * (l : ℝ) := by exact_mod_cast hd1
    have h5 : ((torusMaxDist y k : ℕ) : ℝ) + 1 ≤ (T : ℝ) := by linarith
    have h6 : torusMaxDist y k + 1 ≤ T := by exact_mod_cast h5
    omega
  rw [mem_outerSet_iff hq hqL hTL (by omega : T - 1 < T) (by omega) hS hd2, hyh, hyw,
    show k - (v + -w) = k - v + w by abel,
    mem_biUnion_cube hq hqL (freeCubes_subset q S h), mem_freeCubes]
  exact ⟨fun h => ⟨Whitney.cornerOf_mem_corners (d := .d2) _, h⟩, fun h => h.2⟩

/-- Index of a summand: cube of the base point, vector, and cube of the translated part. -/
abbrev PartIndex : Type := ((Fin 2 → Fin 3) × (Fin 2 → Bool)) × (Fin 2 → Fin 3)

/-- One draw: the price of the second surface is at most the sum of 324 prices of translates. -/
lemma second_draw_le {ς ζ R : ℝ} (hloc : CrudeLocal.CrudeLocal2D) (hq : 0 < q) (hqL : q ∣ L)
    (hp : CellParams L p l) (h2l : 2 * l ≤ L) (hς : 0 < ς) (hς' : ς ≤ 1 / 4) (hζ : 0 < ζ)
    (hζ' : ζ ≤ 1 / 100) (hR : 1 ≤ R) (hl : (l : ℝ) ≤ R) (hT : 10 * R ≤ (T : ℝ)) (hTq : 16 * T ≤ q)
    (hTL : T < L) (hkT : 2 ^ kc ∣ T) (hkL : 2 ^ kc ∣ L) (hk : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hwin : (Nat.ceil ((R / ζ) ^ ((1 : ℝ) / 2)) : ℝ) ≤ ς * ζ * R) {S : Finset (Sites .d2 L)}
    (hS : S ⊆ corners .d2 L q) {Q : Sites .d2 L} (hQ : Q ∈ corners .d2 L q) (t : ShiftDraw .d2 q)
    (P : PartDraw .d2 L p l) (f : Wave .d2 L) :
    crudeQ2D ς ζ R kc P (snappedBoundary p l (Geometry.outerSet T (S.biUnion (cube q)))
        (shiftSite t) P) (cube q Q) f ≤
      ∑ i : PartIndex, crudeQ2D ς ζ R kc ((shiftPartDraw (-(signVec T i.1.2))).symm P)
        (snappedBoundary p l ((freeCubes q S (Q + cubeOff q i.1.1)).biUnion (cube q)) (shiftSite t)
          ((shiftPartDraw (-(signVec T i.1.2))).symm P))
        (cube q (Q + cubeOff q i.2)) (translateWave (-(signVec T i.1.2)) f) := by
  set v : Sites .d2 L := shiftSite t with hv
  have hTq' : T ≤ q := by omega
  have hadapt : ∀ (O : Region .d2 L) (w : Sites .d2 L),
      Crude55.CellAdapted P (snappedBoundary p l O w P) := fun O w J =>
    WideStrip2D.snappedBoundary_cells hp h2l O w P J
  refine (crudeQ2D_cover P _ hkL ζ R (Finset.univ : Finset ((Fin 2 → Fin 3) × (Fin 2 → Bool)))
    (Z := fun k => cubePart q T Q v (Q + cubeOff q k.1) (signVec T k.2)) (fun x hx => ?_) f).trans ?_
  · obtain ⟨e, he⟩ := cornerOf_near hq hqL (v := -v) hQ hx fun j =>
      ⟨-((t j).val : ℤ), by rw [abs_neg, Nat.abs_cast]; exact_mod_cast (t j).isLt.le, by
        rw [Int.cast_neg, Int.cast_natCast]; rfl⟩
    obtain ⟨ε, hε⟩ := exists_signVec q T (x - v)
    exact ⟨(e, ε), Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨hx, by rw [sub_eq_add_neg]; exact he, hε⟩⟩
  · rw [Fintype.sum_prod_type (f := fun i : PartIndex => _)]
    refine Finset.sum_le_sum fun k _ => ?_
    set a : Sites .d2 L := -(signVec T k.2) with ha
    have hac : a ∈ corners .d2 L (2 ^ kc) := neg_mem_corners hkL (signVec_mem hkL hkT k.2)
    have h1 := hloc ς ζ R hς hς' hζ hζ' hR L p l kc hp h2l hkL hk hwin P _ _
      (hadapt (Geometry.outerSet T (S.biUnion (cube q))) v)
      (hadapt ((freeCubes q S (Q + cubeOff q k.1)).biUnion (cube q)) (v + a))
      (cubePart q T Q v (Q + cubeOff q k.1) (signVec T k.2))
      (agree_part hq hqL hp h2l hR hl hT hTq hTL hS P Q v (Q + cubeOff q k.1) (signVec T k.2)) f
    rw [h1]
    refine (crudeQ2D_cover P _ hkL ζ R (Finset.univ : Finset (Fin 2 → Fin 3))
      (Z := fun e => shiftRegion (cube q (Q + cubeOff q e)) a) (fun x hx => ?_) f).trans
        (le_of_eq (Finset.sum_congr rfl fun e _ => ?_))
    · obtain ⟨e, he⟩ := cornerOf_near hq hqL (v := signVec T k.2) hQ (Finset.mem_filter.mp hx).1
        fun j => ⟨_, by
          split_ifs
          · rw [Nat.abs_cast]; exact_mod_cast hTq'
          · rw [abs_neg, Nat.abs_cast]; exact_mod_cast hTq', rfl⟩
      refine ⟨e, Finset.mem_univ _, mem_shiftRegion.mpr ?_⟩
      rw [ha, sub_neg_eq_add, ← he]
      exact Whitney.mem_cube_cornerOf (d := .d2) hq _
    · have h2 := crudeQ2D_shift ς ζ R hp h2l hkL hac ((shiftPartDraw a).symm P)
        (snappedBoundary p l ((freeCubes q S (Q + cubeOff q k.1)).biUnion (cube q)) v
          ((shiftPartDraw a).symm P)) (cube q (Q + cubeOff q e)) f
      rw [snapped_shift, Equiv.apply_symm_apply] at h2
      exact h2.symm

lemma mean_sum_le {ι κ : Type} [Fintype ι] [Fintype κ] (π : Law ι) {F : ι → ℝ} {G : κ → ι → ℝ}
    (h : ∀ i, F i ≤ ∑ k, G k i) : π.mean F ≤ ∑ k, π.mean (G k) := by
  refine (π.mean_le fun i _ => h i).trans (le_of_eq ?_)
  unfold Law.mean
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _

/-- The uniform cell partition may be translated. -/
lemma joint_mean_reindex (hq : 2 ≤ q) (σ : PartDraw .d2 L p l ≃ PartDraw .d2 L p l)
    (F : ShiftDraw .d2 q → PartDraw .d2 L p l → ℝ) :
    (section8JointLaw2D hq p l).mean (fun s => F s.1 (σ s.2)) =
      (section8JointLaw2D hq p l).mean (fun s => F s.1 s.2) :=
  Fintype.sum_equiv ((Equiv.refl _).prodCongr σ) _ _ fun _ => rfl

/-- **The strip price of the second surface**, from the locality of the near-surface energy. -/
theorem secondStrip2D_of_local (hloc : CrudeLocal.CrudeLocal2D) : SecondStrip2D := by
  refine ⟨(Fintype.card PartIndex : ℝ), Nat.cast_pos.mpr Fintype.card_pos, ?_⟩
  intro ς ζ R L _ q p l kc T _ hq hς hς' hζ hζ' hR2 hp hl hqL h2q hRq hT hTq hkT hkq hk1 hk2 hζR
    hwin Φ hΦ M hM hall S hS Q hQ
  have hq0 : 0 < q := by omega
  have hR1 : 1 ≤ R := by linarith
  have hlq : l ≤ q := by
    have : (l : ℝ) ≤ (q : ℝ) := by linarith
    exact_mod_cast this
  have h2l : 2 * l ≤ L := by omega
  have hTL : T < L := by omega
  have hkL : 2 ^ kc ∣ L := hkq.trans hqL
  let A : PartIndex → Sites .d2 L := fun i => -(signVec T i.1.2)
  let F : PartIndex → Wave .d2 L → ℝ := fun i g => (section8JointLaw2D hq p l).mean fun s =>
    R ^ 2 * crudeQ2D ς ζ R kc s.2 (snappedBoundary p l
      ((freeCubes q S (Q + cubeOff q i.1.1)).biUnion (cube q)) (shiftSite s.1) s.2)
      (cube q (Q + cubeOff q i.2)) g
  have hF : ∀ i, (Outside.unifSiteLaw .d2 L).mean (fun b => F i (translateWave b Φ)) ≤ M := fun i =>
    hall _ (freeCubes_subset q S _) _ (add_cubeOff_mem hqL hQ i.2)
  have hstep : ∀ b : Sites .d2 L, (section8JointLaw2D hq p l).mean (fun s =>
      R ^ 2 * crudeQ2D ς ζ R kc s.2 (snappedBoundary p l
        (Geometry.outerSet T (S.biUnion (cube q))) (shiftSite s.1) s.2)
        (cube q Q) (translateWave b Φ)) ≤ ∑ i : PartIndex, F i (translateWave (b + A i) Φ) := by
    intro b
    refine (mean_sum_le _ (G := fun (i : PartIndex) s => R ^ 2 * crudeQ2D ς ζ R kc
      ((shiftPartDraw (A i)).symm s.2) (snappedBoundary p l
        ((freeCubes q S (Q + cubeOff q i.1.1)).biUnion (cube q)) (shiftSite s.1)
          ((shiftPartDraw (A i)).symm s.2)) (cube q (Q + cubeOff q i.2))
        (translateWave (A i) (translateWave b Φ))) fun s => ?_).trans
      (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (second_draw_le hloc hq0 hqL hp h2l hς hς' hζ hζ' hR1 hl hT hTq
        hTL hkT hkL hk2 hwin hS hQ s.1 s.2 (translateWave b Φ)) (sq_nonneg R)
    · obtain ⟨s, hs, htw⟩ := translateWave_add_eq_smul b (A i) Φ
      refine (joint_mean_reindex hq (shiftPartDraw (A i)).symm fun t P => R ^ 2 * crudeQ2D ς ζ R kc P
        (snappedBoundary p l ((freeCubes q S (Q + cubeOff q i.1.1)).biUnion (cube q)) (shiftSite t) P)
        (cube q (Q + cubeOff q i.2)) (translateWave (A i) (translateWave b Φ))).trans ?_
      change _ = (section8JointLaw2D hq p l).mean _
      rw [htw]
      refine congrArg (section8JointLaw2D hq p l).mean (funext fun z => ?_)
      rw [crudeQ2D_sign _ _ _ _ _ _ _ hs]
  refine (mean_sum_le _ (G := fun (i : PartIndex) b => F i (translateWave (b + A i) Φ)) hstep).trans ?_
  calc ∑ i : PartIndex, (Outside.unifSiteLaw .d2 L).mean (fun b => F i (translateWave (b + A i) Φ))
      ≤ ∑ _i : PartIndex, M := by
        refine Finset.sum_le_sum fun i _ => le_trans (le_of_eq ?_) (hF i)
        exact Fintype.sum_equiv (Equiv.addRight (A i)) _ _ fun b => rfl
    _ = (Fintype.card PartIndex : ℝ) * M := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

end SquareTJ.Prop61Frame
