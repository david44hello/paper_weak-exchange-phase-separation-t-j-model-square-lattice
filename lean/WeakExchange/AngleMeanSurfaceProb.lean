-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.AngleMeanSmallScale
public import WeakExchange.SurfaceGeometry
public import WeakExchange.Placement
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.AngleMean

open HubbardCoexistence HubbardFerro HubbardSurface
open scoped BigOperators

/-! ## Section 1: Metric and non-cutting plane bridges between `Whitney` and `Geometry` -/

section GeometryBridges

variable {d : Dim} {L : ℕ} [NeZero L]

omit [NeZero L] in
lemma torusDist_eq_distToSet (I : Region d L) (x : Sites d L) :
    Whitney.torusDist I x = Geometry.distToSet x I := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · simp [Whitney.torusDist, Geometry.distToSet]
  · obtain ⟨z₁, hz₁, heq₁⟩ := Whitney.exists_mem_torusDist hI x
    obtain ⟨z₂, hz₂, heq₂⟩ := Geometry.exists_mem_torusMaxDist_eq x hI
    apply le_antisymm
    · exact (Whitney.torusDist_le_of_mem hz₂).trans_eq heq₂
    · exact (Geometry.distToSet_le_of_mem x hz₁).trans_eq heq₁.symm

/-- If `(i, p)` realizes `distToSet x I = r` (`1 ≤ r`) and both endpoints of a bond `(z, z')`
lie within sup-norm distance `r - 2` of `x` (`torusMaxDist x z + 2 ≤ r` and
`torusMaxDist x z' + 2 ≤ r`), then the hyperplane `(i, p)` cannot cut `(z, z')`. -/
theorem not_cutsBond_of_torusMaxDist_add_two_le
    {I : Region d L} {Q : Geometry.PlaneGrid d.toNat L}
    {x z z' : Sites d L} {r : ℕ} {i : Fin d.toNat} {p : ZMod L}
    (hreal : Geometry.RealizesDist I Q x r i p) (hr : 1 ≤ r)
    (hxz : torusMaxDist x z + 2 ≤ r) (hxz' : torusMaxDist x z' + 2 ≤ r) :
    ¬ Geometry.CutsBond i p z z' := by
  obtain ⟨_, _, y, _, hxy, hbranch⟩ := hreal
  have h2r : 2 * r ≤ L := by
    rw [← hxy]
    exact Geometry.torusMaxDist_two_mul_le_L x y
  have hr2 : 2 ≤ r := by omega
  have hr_lt_L : r < L := by omega
  intro hcut
  have hclose : Geometry.circleDist (x i) p ≤ r - 2 := by
    rcases hcut with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · have hc : Geometry.circleDist (x i) (z' i) ≤ torusMaxDist x z' :=
        (Geometry.torusMaxDist_le_iff x z' (torusMaxDist x z')).mp le_rfl i
      omega
    · have hc : Geometry.circleDist (x i) (z i) ≤ torusMaxDist x z :=
        (Geometry.torusMaxDist_le_iff x z (torusMaxDist x z)).mp le_rfl i
      omega
  rcases hbranch with ⟨_, hp⟩ | ⟨_, hp⟩
  · have hcd : Geometry.circleDist (x i) p = r := by
      rw [Geometry.circleDist_comm]
      unfold Geometry.circleDist
      have hsub : p - x i = (r : ZMod L) := by rw [hp]; abel
      rw [hsub, ZMod.val_natCast_of_lt hr_lt_L]
      omega
    omega
  · have hcd : Geometry.circleDist (x i) p = r - 1 := by
      unfold Geometry.circleDist
      have hsub : x i - p = ((r - 1 : ℕ) : ZMod L) := by rw [hp]; abel
      rw [hsub, ZMod.val_natCast_of_lt (by omega)]
      omega
    omega

end GeometryBridges

/-! ## Section 2: Concrete cell map `partCellMap` and `Wall.IsCellPartition` -/

section CellPartitionBridge

variable {d : Dim} {L m l : ℕ} [NeZero L]

lemma exists_cell_of_site (hp : Geometry.ValidCellParams L m l)
    (ω : Geometry.PartSample d.toNat L m l) (x : Sites d L) :
    ∃ J : Geometry.CellIdx d.toNat m, x ∈ Geometry.cell L m l ω J := by
  have hmem : x ∈ Finset.univ.biUnion (Geometry.cell L m l ω) := by
    rw [Geometry.biUnion_cell hp ω]
    exact Finset.mem_univ x
  obtain ⟨J, _, hJ⟩ := Finset.mem_biUnion.mp hmem
  exact ⟨J, hJ⟩

/-- Canonical cell-index assignment `Sites d L → Geometry.CellIdx d.toNat m` associated to a
Section 8.1 random partition sample `ω : Geometry.PartSample d.toNat L m l`. -/
def partCellMap (d : Dim) {L m l : ℕ} [NeZero L]
    (hp : Geometry.ValidCellParams L m l)
    (ω : Geometry.PartSample d.toNat L m l) (x : Sites d L) :
    Geometry.CellIdx d.toNat m :=
  (exists_cell_of_site hp ω x).choose

lemma mem_cell_partCellMap (hp : Geometry.ValidCellParams L m l)
    (ω : Geometry.PartSample d.toNat L m l) (x : Sites d L) :
    x ∈ Geometry.cell L m l ω (partCellMap d hp ω x) :=
  (exists_cell_of_site hp ω x).choose_spec

lemma partCellMap_eq_iff (hp : Geometry.ValidCellParams L m l)
    (ω : Geometry.PartSample d.toNat L m l) (x : Sites d L)
    (J : Geometry.CellIdx d.toNat m) :
    partCellMap d hp ω x = J ↔ x ∈ Geometry.cell L m l ω J := by
  constructor
  · rintro rfl
    exact mem_cell_partCellMap hp ω x
  · intro hxJ
    by_contra hne
    exact Finset.disjoint_left.mp
      (Geometry.cell_pairwiseDisjoint hp ω (Finset.mem_univ _) (Finset.mem_univ _) hne)
      (mem_cell_partCellMap hp ω x) hxJ

lemma cellOf_partCellMap (hp : Geometry.ValidCellParams L m l)
    (ω : Geometry.PartSample d.toNat L m l) (J : Geometry.CellIdx d.toNat m) :
    Wall.cellOf (partCellMap d hp ω) J = Geometry.cell L m l ω J := by
  ext x
  simp [Wall.cellOf, partCellMap_eq_iff]

lemma torusMaxDist_le_two_l_of_mem_cell (hp : Geometry.ValidCellParams L m l)
    (ω : Geometry.PartSample d.toNat L m l) (J : Geometry.CellIdx d.toNat m)
    {z w : Sites d L} (hz : z ∈ Geometry.cell L m l ω J) (hw : w ∈ Geometry.cell L m l ω J) :
    torusMaxDist z w ≤ 2 * l := by
  rw [Geometry.torusMaxDist_le_iff]
  intro i
  have hzi : (z i - Geometry.coordEnd L m l (ω i) (J i)).val < 2 * l := by
    have h1 := (Geometry.mem_cell_iff ω J z).mp hz i
    rw [Geometry.coordCell, Geometry.mem_torusIco] at h1
    exact lt_of_lt_of_le h1 (Geometry.coordLen_bounds hp (ω i).1 (J i)).2
  have hwi : (w i - Geometry.coordEnd L m l (ω i) (J i)).val < 2 * l := by
    have h1 := (Geometry.mem_cell_iff ω J w).mp hw i
    rw [Geometry.coordCell, Geometry.mem_torusIco] at h1
    exact lt_of_lt_of_le h1 (Geometry.coordLen_bounds hp (ω i).1 (J i)).2
  set c := Geometry.coordEnd L m l (ω i) (J i)
  by_cases hcmp : (w i - c).val ≤ (z i - c).val
  · unfold Geometry.circleDist
    refine (min_le_left _ _).trans ?_
    have heq : z i - w i = (z i - c) - (w i - c) := by abel
    rw [heq, ZMod.val_sub hcmp]
    omega
  · rw [Geometry.circleDist_comm]
    unfold Geometry.circleDist
    refine (min_le_left _ _).trans ?_
    have hlt := Nat.lt_of_not_le hcmp
    have heq : w i - z i = (w i - c) - (z i - c) := by abel
    rw [heq, ZMod.val_sub hlt.le]
    omega

/-- Every Section 8.1 partition sample `ω` satisfies `Wall.IsCellPartition` for any subset `A`
of cell indices. -/
theorem partCellMap_isCellPartition (hp : Geometry.ValidCellParams L m l)
    (ω : Geometry.PartSample d.toNat L m l)
    (A : Finset (Geometry.CellIdx d.toNat m)) :
    Wall.IsCellPartition d l (partCellMap d hp ω) A where
  card_lo x _ := by
    rw [cellOf_partCellMap]
    exact (Geometry.card_cell_bounds hp ω _).1
  card_hi x _ := by
    rw [cellOf_partCellMap]
    exact (Geometry.card_cell_bounds hp ω _).2
  diam_le z w _ hzw := by
    have hz := mem_cell_partCellMap hp ω z
    have hw : w ∈ Geometry.cell L m l ω (partCellMap d hp ω z) :=
      (partCellMap_eq_iff hp ω w _).mp hzw.symm
    exact torusMaxDist_le_two_l_of_mem_cell hp ω _ hz hw

lemma partCellMap_ne_iff_isWallBond (hp : Geometry.ValidCellParams L m l)
    (ω : Geometry.PartSample d.toNat L m l)
    {z z' : Sites d L} (hadj : (torusGraph d.toNat L).Adj z z') :
    partCellMap d hp ω z ≠ partCellMap d hp ω z' ↔ Geometry.IsWallBond ω z z' := by
  unfold Geometry.IsWallBond
  simp only [hadj, true_and]
  refine not_congr ⟨?_, ?_⟩
  · intro heq
    exact ⟨partCellMap d hp ω z, mem_cell_partCellMap hp ω z,
      (partCellMap_eq_iff hp ω z' _).mp heq.symm⟩
  · rintro ⟨J, hzJ, hz'J⟩
    rw [(partCellMap_eq_iff hp ω z J).mpr hzJ, (partCellMap_eq_iff hp ω z' J).mpr hz'J]

/-- Exterior cell set `(Iᶜ).image (partCellMap d hp ω)` for any snapped surface `I`, with every
such cell lying entirely inside `Iᶜ`. -/
lemma snappedSurface_extCells_subset (hp : Geometry.ValidCellParams L m l)
    (O : Region d L) (v : Sites d L) (ω : Geometry.PartSample d.toNat L m l) :
    let I := Geometry.snappedSurface m l O v ω
    let A := Iᶜ.image (partCellMap d hp ω)
    (∀ x ∈ Iᶜ, partCellMap d hp ω x ∈ A) ∧
    (∀ J ∈ A, Wall.cellOf (partCellMap d hp ω) J ⊆ Iᶜ) := by
  intro I A
  refine ⟨fun x hx => Finset.mem_image_of_mem _ hx, fun J hJ => ?_⟩
  rcases Finset.mem_image.mp hJ with ⟨x, hxE, rfl⟩
  rw [cellOf_partCellMap]
  intro y hy
  refine Finset.mem_compl.mpr fun hyI => Finset.mem_compl.mp hxE ?_
  dsimp only [I] at hyI ⊢
  rcases Finset.mem_biUnion.mp hyI with ⟨J', hJ', hyJ'⟩
  have hJJ' : partCellMap d hp ω x = J' := by
    rw [← (partCellMap_eq_iff hp ω y (partCellMap d hp ω x)).mpr hy,
      (partCellMap_eq_iff hp ω y J').mpr hyJ']
  exact Finset.mem_biUnion.mpr ⟨J', hJ', hJJ' ▸ mem_cell_partCellMap hp ω x⟩

end CellPartitionBridge

/-! ## Section 3: Unconditional `AngleSurfaceCellLaw` for `snappedSurface` and `secondSurface` -/

section ConcreteSurfaceCellLaws

variable {d : Dim} {L q m l h T : ℕ} [NeZero L]

/-- Joint `WeakExchange.Law` on `Geometry.SurfaceSample d.toNat L q m l` for any bounded-density
shift law `hw` paired with the uniform distribution on `PartSample`. -/
def surfaceSampleLaw {M : ℝ} {weights : Fin d.toNat → Fin q → ℝ}
    (hw : Geometry.IsBoundedShiftLaw d.toNat q M weights) :
    Law (Geometry.SurfaceSample d.toNat L q m l) :=
  (Geometry.shiftLaw hw).withUniform (Geometry.PartSample d.toNat L m l)

lemma surfaceSampleLaw_event_eq {M : ℝ} {weights : Fin d.toNat → Fin q → ℝ}
    (hw : Geometry.IsBoundedShiftLaw d.toNat q M weights)
    (P : Geometry.SurfaceSample d.toNat L q m l → Prop) [DecidablePred P] :
    (surfaceSampleLaw (L := L) (m := m) (l := l) hw).mean
        (fun s => if P s then (1 : ℝ) else 0) =
      Geometry.surfaceProb (Ω := Geometry.PartSample d.toNat L m l) weights P := by
  unfold surfaceSampleLaw
  rw [Law.mean_withUniform]
  refine Finset.sum_congr rfl fun τ _ => ?_
  dsimp only [Geometry.shiftLaw]
  rw [Geometry.uniformProb_eq_expect_ite]
  rfl

private lemma shiftLaw_bound_nonneg (hq : 0 < q) {M : ℝ} {weights : Fin d.toNat → Fin q → ℝ}
    (hw : Geometry.IsBoundedShiftLaw d.toNat q M weights) :
    0 ≤ M := by
  let i₀ : Fin d.toNat := ⟨0, Whitney.dim_toNat_pos d⟩
  have h0 : 0 ≤ M / (q : ℝ) := (hw.nonneg i₀ ⟨0, hq⟩).trans (hw.le_bound i₀ ⟨0, hq⟩)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have := mul_nonneg h0 hq_pos.le
  rwa [div_mul_cancel₀ _ hq_pos.ne'] at this

/-- **Unconditional `AngleSurfaceCellLaw` for the Section 8.1 primary snapped surface `I`**
(`Geometry.snappedSurface`) under any bounded-density shift law `hw` (including the uniform shift
law with `M = 1` and the Section 4.4 quartic shift law `quarticIsBoundedShiftLaw` with `M = 2`),
whenever `0 < s₁ * R ≤ q`. -/
theorem snappedSurface_angleSurfaceCellLaw
    (hp : Geometry.ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {G : Geometry.PlaneGrid d.toNat L} (hgap : G.HasMinGap h)
    (hqh : q ≤ 2 * h) (hlq : 8 * l ≤ q)
    {O : Region d L} (hO : G.IsBoxUnion O)
    {M s₁ R : ℝ} {weights : Fin d.toNat → Fin q → ℝ}
    (hw : Geometry.IsBoundedShiftLaw d.toNat q M weights)
    (hs₁ : 0 < s₁) (hR : 0 < R) (hq_lo : s₁ * R ≤ (q : ℝ)) :
    AngleSurfaceCellLaw d
      (surfaceSampleLaw (L := L) (m := m) (l := l) hw)
      (fun s => Geometry.snappedSurface m l O (Geometry.shiftToSite s.1) s.2)
      (fun s x y => partCellMap d hp s.2 x ≠ partCellMap d hp s.2 y)
      (1024 * (d.toNat : ℝ) * M / 11) s₁ R l := by
  have hM_nn : 0 ≤ M := shiftLaw_bound_nonneg (d := d) hq hw
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hp.l_pos
  have hsR_pos : 0 < s₁ * R := mul_pos hs₁ hR
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h2l_h : 2 * l ≤ h := by omega
  set C_geo : ℝ := 1024 * (d.toNat : ℝ) * M / 11
  refine
    { C_geo_nonneg := by dsimp only [C_geo]; positivity
      wall_symm := fun _ _ _ _ hne => hne.symm
      layer_prob := fun x r hr => ?_
      wall_prob := fun x y hadj r hr => ?_
      near_wall_prob := fun x z z' hadj r hr hxz hxz' => ?_ }
  · simp_rw [torusDist_eq_distToSet]
    rw [surfaceSampleLaw_event_eq]
    refine (Geometry.prob_distToSet_snappedSurface_le_weighted hp hq hqL hgap hqh hlq hO hw
      x hr).trans ?_
    have h128 : 128 * (d.toNat : ℝ) * M / (11 * (q : ℝ)) ≤
        C_geo / (q : ℝ) := by
      dsimp only [C_geo]
      rw [div_div]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    exact h128.trans (div_le_div_of_nonneg_left (by dsimp [C_geo]; positivity) hsR_pos hq_lo)
  · simp_rw [Finset.mem_compl, torusDist_eq_distToSet, partCellMap_ne_iff_isWallBond hp _ hadj]
    rw [surfaceSampleLaw_event_eq]
    refine (Geometry.prob_distToSet_and_wallBond_at_x_le_weighted hp hq hqL hgap hqh hlq hO hw
      hadj hr).trans ?_
    have heq : 1024 * (d.toNat : ℝ) * M / (11 * (q : ℝ) * (l : ℝ)) =
        C_geo / ((q : ℝ) * (l : ℝ)) := by
      dsimp only [C_geo]; ring
    rw [heq]
    exact div_le_div_of_nonneg_left (by dsimp [C_geo]; positivity)
      (mul_pos hsR_pos hl_pos) (mul_le_mul_of_nonneg_right hq_lo hl_pos.le)
  · simp_rw [Finset.mem_compl, torusDist_eq_distToSet, partCellMap_ne_iff_isWallBond hp _ hadj]
    rw [surfaceSampleLaw_event_eq]
    refine (Geometry.surfaceProb_mono hw (Q := fun s =>
        let I_s := Geometry.snappedSurface m l O (Geometry.shiftToSite s.1) s.2
        let Q_s := (G.shift (Geometry.shiftToSite s.1)).snap m l s.2
        z ∉ I_s ∧ z' ∉ I_s ∧ Geometry.IsWallBond s.2 z z' ∧
          (if z = x then Geometry.distToSet x I_s = r
           else ∃ i : Fin d.toNat, ∃ p : ZMod L,
             Geometry.RealizesDist I_s Q_s x r i p ∧ ¬ Geometry.CutsBond i p z z')) ?_).trans ?_
    · intro s ⟨hzE, hz'E, hd, hwb⟩
      refine ⟨hzE, hz'E, hwb, ?_⟩
      by_cases hzx : z = x
      · rw [ite_eq_left hzx]; exact hd
      · rw [ite_eq_right hzx]
        have hI_box := Geometry.snappedSurface_isBoxUnion hp s.2
          (fun i p hp' => h2l_h.trans (hgap i p hp')) hO (Geometry.shiftToSite s.1)
        obtain ⟨i, p, _, hreal⟩ := Geometry.exists_plane_realizesDist hI_box hr hd
        exact ⟨i, p, hreal, not_cutsBond_of_torusMaxDist_add_two_le hreal hr hxz hxz'⟩
    · refine (Geometry.lemma_8_1_c_wallBond_snappedSurface_weighted hp hq hqL hgap hqh hlq hO hw
        x hr hadj).trans ?_
      have heq : 1024 * (d.toNat : ℝ) * M / (11 * (q : ℝ) * (l : ℝ)) =
          C_geo / ((q : ℝ) * (l : ℝ)) := by
        dsimp only [C_geo]; ring
      rw [heq]
      exact div_le_div_of_nonneg_left (by dsimp [C_geo]; positivity)
        (mul_pos hsR_pos hl_pos) (mul_le_mul_of_nonneg_right hq_lo hl_pos.le)

/-- **Unconditional `AngleSurfaceCellLaw` for the Section 8.1 shifted second surface `I'`**
(`Geometry.secondSurface`) under any bounded-density shift law `hw`, whenever `0 < s₁ * R ≤ q`. -/
theorem secondSurface_angleSurfaceCellLaw
    (hp : Geometry.ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {G : Geometry.PlaneGrid d.toNat L} (hgap : G.HasMinGap h)
    (hqh : q ≤ 2 * h) (hlT : l ≤ T) (hTq : 16 * T ≤ q)
    {O : Region d L} (hO : G.IsBoxUnion O)
    {M s₁ R : ℝ} {weights : Fin d.toNat → Fin q → ℝ}
    (hw : Geometry.IsBoundedShiftLaw d.toNat q M weights)
    (hs₁ : 0 < s₁) (hR : 0 < R) (hq_lo : s₁ * R ≤ (q : ℝ)) :
    AngleSurfaceCellLaw d
      (surfaceSampleLaw (L := L) (m := m) (l := l) hw)
      (fun s => Geometry.secondSurface m l T O (Geometry.shiftToSite s.1) s.2)
      (fun s x y => partCellMap d hp s.2 x ≠ partCellMap d hp s.2 y)
      (2048 * (d.toNat : ℝ) * M / 11) s₁ R l := by
  have hM_nn : 0 ≤ M := shiftLaw_bound_nonneg (d := d) hq hw
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hp.l_pos
  have hsR_pos : 0 < s₁ * R := mul_pos hs₁ hR
  have h4T : 4 * T ≤ h := by omega
  set C_geo : ℝ := 2048 * (d.toNat : ℝ) * M / 11
  refine
    { C_geo_nonneg := by dsimp only [C_geo]; positivity
      wall_symm := fun _ _ _ _ hne => hne.symm
      layer_prob := fun x r hr => ?_
      wall_prob := fun x y hadj r hr => ?_
      near_wall_prob := fun x z z' hadj r hr hxz hxz' => ?_ }
  · simp_rw [torusDist_eq_distToSet]
    rw [surfaceSampleLaw_event_eq]
    refine (Geometry.prob_distToSet_secondSurface_le_weighted hp hq hqL hgap hqh hlT hTq hO hw
      x hr).trans ?_
    have h256 : 256 * (d.toNat : ℝ) * M / (11 * (q : ℝ)) ≤
        C_geo / (q : ℝ) := by
      dsimp only [C_geo]
      rw [div_div]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    exact h256.trans (div_le_div_of_nonneg_left (by dsimp [C_geo]; positivity) hsR_pos hq_lo)
  · simp_rw [Finset.mem_compl, torusDist_eq_distToSet, partCellMap_ne_iff_isWallBond hp _ hadj]
    rw [surfaceSampleLaw_event_eq]
    refine (Geometry.surfaceProb_mono hw (Q := fun s =>
        let I' := Geometry.secondSurface m l T O (Geometry.shiftToSite s.1) s.2
        let Q' := ((G.shift (Geometry.shiftToSite s.1)).secondGrid T).snap m l s.2
        x ∉ I' ∧ y ∉ I' ∧ Geometry.IsWallBond s.2 x y ∧
          (if x = x then Geometry.distToSet x I' = r
           else ∃ i : Fin d.toNat, ∃ p : ZMod L,
             Geometry.RealizesDist I' Q' x r i p ∧ ¬ Geometry.CutsBond i p x y))
      fun s ⟨hxE, hyE, hd, hwb⟩ => ⟨hxE, hyE, hwb, by simp [hd]⟩).trans ?_
    refine (Geometry.lemma_8_1_c_wallBond_secondSurface_weighted hp hq hqL hgap hqh hlT hTq hO hw
      x hr hadj).trans ?_
    have heq : 2048 * (d.toNat : ℝ) * M / (11 * (q : ℝ) * (l : ℝ)) =
        C_geo / ((q : ℝ) * (l : ℝ)) := by
      dsimp only [C_geo]; ring
    rw [heq]
    exact div_le_div_of_nonneg_left (by dsimp [C_geo]; positivity)
      (mul_pos hsR_pos hl_pos) (mul_le_mul_of_nonneg_right hq_lo hl_pos.le)
  · simp_rw [Finset.mem_compl, torusDist_eq_distToSet, partCellMap_ne_iff_isWallBond hp _ hadj]
    rw [surfaceSampleLaw_event_eq]
    refine (Geometry.surfaceProb_mono hw (Q := fun s =>
        let I' := Geometry.secondSurface m l T O (Geometry.shiftToSite s.1) s.2
        let Q' := ((G.shift (Geometry.shiftToSite s.1)).secondGrid T).snap m l s.2
        z ∉ I' ∧ z' ∉ I' ∧ Geometry.IsWallBond s.2 z z' ∧
          (if z = x then Geometry.distToSet x I' = r
           else ∃ i : Fin d.toNat, ∃ p : ZMod L,
             Geometry.RealizesDist I' Q' x r i p ∧ ¬ Geometry.CutsBond i p z z')) ?_).trans ?_
    · intro s ⟨hzE, hz'E, hd, hwb⟩
      refine ⟨hzE, hz'E, hwb, ?_⟩
      by_cases hzx : z = x
      · rw [ite_eq_left hzx]; exact hd
      · rw [ite_eq_right hzx]
        have hI'_box := Geometry.secondSurface_isBoxUnion hp s.2 hgap hlT h4T hO
          (Geometry.shiftToSite s.1)
        obtain ⟨i, p, _, hreal⟩ := Geometry.exists_plane_realizesDist hI'_box hr hd
        exact ⟨i, p, hreal, not_cutsBond_of_torusMaxDist_add_two_le hreal hr hxz hxz'⟩
    · refine (Geometry.lemma_8_1_c_wallBond_secondSurface_weighted hp hq hqL hgap hqh hlT hTq hO hw
        x hr hadj).trans ?_
      have heq : 2048 * (d.toNat : ℝ) * M / (11 * (q : ℝ) * (l : ℝ)) =
          C_geo / ((q : ℝ) * (l : ℝ)) := by
        dsimp only [C_geo]; ring
      rw [heq]
      exact div_le_div_of_nonneg_left (by dsimp [C_geo]; positivity)
        (mul_pos hsR_pos hl_pos) (mul_le_mul_of_nonneg_right hq_lo hl_pos.le)

end ConcreteSurfaceCellLaws
end WeakExchange.AngleMean
