-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CellSurface
public import WeakExchange.Placement
import Mathlib

/-!
# Instantiating `SurfaceLaw` on `Geometry.placement` and `Geometry.secondSurface`

Connects `WeakExchange.CellSurface` to `WeakExchange.Placement` and
`WeakExchange.SurfaceGeometry`, proving `WeakExchange.SurfaceLaw` in both
dimensions `d = 2` and `d = 3` directly for `Geometry.placement`, its
complement `(Geometry.placement m l hw O).complRegion` (`= Geometry.placement m l hw Oᶜ`),
the shifted second surface `secondPlacement` (`Geometry.secondSurface`), and
its complement, as well as the Section 4.4 quartic shift law `quarticIsBoundedShiftLaw`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace CellSurface

open HubbardCoexistence HubbardFerro HubbardSurface WeakExchange.Geometry

/-! ## Section 1: Bridges between parameter and shift-weight predicates -/

lemma validCellParams_iff_cellParams {L m l : ℕ} :
    ValidCellParams L m l ↔ CellParams L m l :=
  ⟨fun h => ⟨h.l_pos, h.m_pos, h.lower, h.upper⟩,
    fun h => ⟨h.l_pos, h.m_pos, h.lower, h.upper⟩⟩

lemma isBoundedShiftLaw_iff_shiftWeights {D q : ℕ} {M : ℝ} {w : Fin D → Fin q → ℝ} :
    IsBoundedShiftLaw D q M w ↔ ShiftWeights D q M w :=
  ⟨fun h => ⟨h.nonneg, h.sum_one, h.le_bound⟩,
    fun h => ⟨h.nonneg, h.sum_one, h.le_bound⟩⟩

/-- The Section 4.4 quartic shift law `τ_i ~ t^2 (1 - t)^2` satisfies
`Geometry.IsBoundedShiftLaw D q 2`. -/
theorem quarticIsBoundedShiftLaw (D : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    IsBoundedShiftLaw D q 2 (quarticShiftWeights D q) :=
  isBoundedShiftLaw_iff_shiftWeights.mpr (quarticShiftWeights_valid D hq)

private lemma law_image_eq_map {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α]
    (π : Law ι) (f : ι → α) :
    π.image f = π.map f := rfl

private lemma thickBoxes_of_torusBoxes {d : Dim} {L q : ℕ} [NeZero L]
    (hq4L : q ≤ 4 * L) {I : Region d L}
    (hBs : ∃ Bs : Finset (Geometry.TorusBox d.toNat L),
      I = Bs.biUnion Geometry.TorusBox.sites ∧
      ∀ B ∈ Bs, ∀ i : Fin d.toNat, q ≤ 4 * B.side i) :
    ThickBoxes d q I := by
  obtain ⟨Bs, hI_eq, hside⟩ := hBs
  refine thickBoxes_of_box_cover hq4L fun x hxI => ?_
  rw [hI_eq, Finset.mem_biUnion] at hxI
  obtain ⟨B, hB_mem, hxB⟩ := hxI
  let B' : TorBox d L := ⟨B.corner, B.side⟩
  have hsites : B'.sites = B.sites := rfl
  refine ⟨B', hsites ▸ hxB, ?_, hside B hB_mem⟩
  rw [hsites, hI_eq]
  intro y hy
  exact Finset.mem_biUnion.mpr ⟨B, hB_mem, hy⟩

private lemma planes_card_le_planesMeetingCube {d : Dim} {L q : ℕ} [NeZero L]
    {Q : PlaneGrid d.toNat L} {I : Region d L} (hI : Q.IsBoxUnion I)
    (z : Sites d L) (j : Fin d.toNat) :
    (planes d I (cube q z) j).card ≤ (planesMeetingCube Q q z).card := by
  obtain ⟨S, hS, rfl⟩ := hI
  let f : ZMod L → Fin d.toNat × ZMod L := fun u => (j, u + 1)
  have hinj : Function.Injective f := fun u₁ u₂ h =>
    add_right_cancel (Prod.mk.inj h).2
  have hsub : (planes d (S.biUnion fun a => (Q.box a).sites) (cube q z) j).image f ⊆
      planesMeetingCube Q q z := by
    intro pair hpair
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hpair
    obtain ⟨x, hx_filt, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hx_cube, hx_chg⟩ := Finset.mem_filter.mp hx_filt
    have hcov : x ∈ Q.corners.biUnion (fun a => (Q.box a).sites) := by
      rw [Q.biUnion_box]; exact Finset.mem_univ x
    obtain ⟨a, haC, hxa⟩ := Finset.mem_biUnion.mp hcov
    have hmem_iff : ∀ y ∈ (Q.box a).sites,
        y ∈ S.biUnion (fun b => (Q.box b).sites) ↔ a ∈ S := by
      intro y hya
      simp only [Finset.mem_biUnion]
      constructor
      · rintro ⟨b, hbS, hyb⟩
        have hba : b = a := by
          by_contra hba
          exact Finset.disjoint_left.mp (Q.box_pairwiseDisjoint (hS hbS) haC hba) hyb hya
        rwa [← hba]
      · intro haS
        exact ⟨a, haS, hya⟩
    let x' := x + Pi.single j 1
    have hx'_not : x' ∉ (Q.box a).sites := fun hx'a =>
      hx_chg ((hmem_iff x hxa).trans (hmem_iff x' hx'a).symm)
    have hxj_in : x j ∈ planeInterval (Q.planes j) (Q.nonempty j) (a j) :=
      (Q.mem_box_sites_iff a x).mp hxa j
    have hxj1_not : x j + 1 ∉ planeInterval (Q.planes j) (Q.nonempty j) (a j) := by
      intro hseg
      apply hx'_not
      rw [Q.mem_box_sites_iff]
      intro i
      by_cases hij : i = j
      · subst hij; simpa [x'] using hseg
      · have hxi : x' i = x i := by simp [x', Pi.single_eq_of_ne hij]
        rw [hxi]; exact (Q.mem_box_sites_iff a x).mp hxa i
    -- Stepping `+1` out of `planeInterval` lands on `a j + planeGap ∈ Q.planes j`.
    rw [planeInterval, mem_torusIco] at hxj_in hxj1_not
    let g := planeGap (Q.planes j) (Q.nonempty j) (a j)
    have hg_lt : g < L := by
      by_contra! hge
      exact hxj1_not ((ZMod.val_lt _).trans_le hge)
    have hxj_step : (x j - a j).val + 1 = g := by
      by_contra hne_g
      have hlt_g : (x j - a j).val + 1 < g := by omega
      have heq : (x j + 1) - a j = (((((x j - a j).val + 1 : ℕ) : ZMod L))) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]; abel
      rw [heq, ZMod.val_natCast_of_lt (hlt_g.trans hg_lt)] at hxj1_not
      exact hxj1_not hlt_g
    have hxj1_mem : x j + 1 ∈ Q.planes j := by
      have hrew : x j + 1 = a j + (g : ZMod L) := by
        rw [← hxj_step, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]; abel
      rw [hrew]
      exact add_planeGap_mem (Q.nonempty j) (Fintype.mem_piFinset.mp haC j)
    have hxj1_ico : x j + 1 ∈ torusIco (z j) (q + 1) := by
      rw [mem_torusIco]
      have hxz : (x j - z j).val < q := (Finset.mem_filter.mp hx_cube).2 j
      by_cases hwrap : (x j - z j).val + 1 < L
      · have heq : (x j + 1) - z j = (((((x j - z j).val + 1 : ℕ) : ZMod L))) := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]; abel
        rw [heq, ZMod.val_natCast_of_lt hwrap]; omega
      · have hL_le : L ≤ (x j - z j).val + 1 := Nat.le_of_not_lt hwrap
        exact (ZMod.val_lt _).trans_le (by omega)
    dsimp [f]
    unfold planesMeetingCube
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
      Finset.mem_image.mpr ⟨x j + 1, Finset.mem_inter.mpr ⟨hxj1_mem, hxj1_ico⟩, rfl⟩⟩
  calc (planes d (S.biUnion fun a => (Q.box a).sites) (cube q z) j).card
      = ((planes d (S.biUnion fun a => (Q.box a).sites) (cube q z) j).image f).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (planesMeetingCube Q q z).card := Finset.card_le_card hsub

/-! ## Section 2: `SurfaceLaw` for `Geometry.placement` and its complement -/

/-- Exact complement identity for `Geometry.placement`: taking region complements
gives `Geometry.placement` on `Oᶜ`. -/
theorem placement_complRegion {d : Dim} {L q m l : ℕ} [NeZero L]
    (hp : ValidCellParams L m l)
    {M : ℝ} {weights : Fin d.toNat → Fin q → ℝ}
    (hw : IsBoundedShiftLaw d.toNat q M weights) (O : Region d L) :
    (Geometry.placement m l hw O).complRegion = Geometry.placement m l hw Oᶜ := by
  unfold Geometry.placement Law.complRegion
  rw [law_image_eq_map, law_image_eq_map]
  unfold Law.map
  simp only [Law.mk.injEq]
  funext I
  refine Finset.sum_congr rfl fun e _ => ?_
  have heq : (snappedSurface m l O (shiftToSite e.1) e.2 = Iᶜ) ↔
      ((snappedSurface m l O (shiftToSite e.1) e.2)ᶜ = I) :=
    ⟨fun h => by rw [h, compl_compl], fun h => by rw [← h, compl_compl]⟩
  simp only [heq, compl_snappedSurface hp O (shiftToSite e.1) e.2]

/-- **`SurfaceLaw` for `Geometry.placement` in dimensions 2 and 3.** -/
theorem placement_surfaceLaw {d : Dim} {L q m l h : ℕ} [NeZero L] {R w M A : ℝ}
    (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {G : PlaneGrid d.toNat L} (hgap : G.HasMinGap h) (hqh : q ≤ 2 * h) (hlq : 8 * l ≤ q)
    (hcollar : 10 * w * R + 6 * (l : ℝ) ≤ (q : ℝ))
    {O : Region d L} (hO : G.IsBoxUnion O)
    {weights : Fin d.toNat → Fin q → ℝ} (hw : IsBoundedShiftLaw d.toNat q M weights)
    (hA_pl : 4 * (d.toNat : ℝ) ≤ A) (hAM : 64 * M / 11 ≤ A) :
    SurfaceLaw d R w A q O (Geometry.placement m l hw O) := by
  have hl1 := hp.l_pos
  have h2l_h : 2 * l ≤ h := by omega
  have h2l_L : 2 * l ≤ L := by omega
  have hL3 : 3 ≤ L := hp.three_le_L h2l_L
  have hq4L : q ≤ 4 * L := by omega
  refine ⟨fun I hpos => ?_, fun x j => ?_⟩
  · unfold Geometry.placement at hpos
    rw [law_image_eq_map] at hpos
    obtain ⟨⟨τ, ω⟩, _, rfl⟩ := (Law.weight_map_pos_iff _ _ I).mp hpos
    dsimp only
    obtain ⟨hBs_I, hBs_Ic⟩ :=
      snappedSurface_box_union_sides hp ω hgap hqh hlq hO (shiftToSite τ)
    refine ⟨thickBoxes_of_torusBoxes hq4L hBs_I, thickBoxes_of_torusBoxes hq4L hBs_Ic,
      fun z j => ?_, fun z hz hne => ?_⟩
    · have hI_box := snappedSurface_isBoxUnion hp ω
        (fun i p hp' => h2l_h.trans (hgap i p hp')) hO (shiftToSite τ)
      have hcard_nat :
          (planes d (snappedSurface m l O (shiftToSite τ) ω) (cube q z) j).card ≤
            4 * d.toNat :=
        (planes_card_le_planesMeetingCube hI_box z j).trans
          (card_planesMeetingCube_snapped_le hp ω hgap hq hqh hlq (shiftToSite τ) z)
      exact (Nat.cast_le.mpr hcard_nat).trans (by push_cast; exact hA_pl)
    · refine collar_localized_of_shift_approx (v := shiftToSite τ)
        (by omega : 2 ≤ L) hq (D := 2 * l) (by omega)
        (by push_cast; linarith)
        (fun i => by
          dsimp [shiftToSite]
          rw [ZMod.val_natCast_of_lt ((τ i).isLt.trans_le hqL)]
          exact (τ i).isLt)
        (fun u hu => by
          obtain ⟨y, hy, hdist⟩ := exists_mem_shiftSet_lt_two_l_of_mem_snappedSurface hp hu
          exact ⟨y - shiftToSite τ, mem_shiftSet.mp hy, by simpa [sub_add_cancel] using hdist⟩)
        (fun u hu => by
          obtain ⟨y, hy, hdist⟩ := exists_not_mem_shiftSet_lt_two_l_of_not_mem_snappedSurface hp hu
          exact ⟨y - shiftToSite τ, fun h => hy (mem_shiftSet.mpr h),
            by simpa [sub_add_cancel] using hdist⟩)
        hz hne
  · have _ : Fact (1 < L) := ⟨by omega⟩
    have hadj : (torusGraph d.toNat L).Adj x (x + Pi.single j 1) := by
      refine ⟨fun he => ?_, j, Or.inl rfl⟩
      have hv := congrFun he j
      simp [one_ne_zero] at hv
    refine (placement_cut hp hq hqL hgap hqh hlq hO hw hadj).trans ?_
    rw [show 64 * M / (11 * (q : ℝ)) = (64 * M / 11) / (q : ℝ) by ring]
    exact div_le_div_of_nonneg_right hAM (Nat.cast_nonneg q)

/-- **Complement `SurfaceLaw` for `Geometry.placement` (`E = Iᶜ` / `Oᶜ`).** -/
theorem placement_compl_surfaceLaw {d : Dim} {L q m l h : ℕ} [NeZero L] {R w M A : ℝ}
    (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {G : PlaneGrid d.toNat L} (hgap : G.HasMinGap h) (hqh : q ≤ 2 * h) (hlq : 8 * l ≤ q)
    (hcollar : 10 * w * R + 6 * (l : ℝ) ≤ (q : ℝ))
    {O : Region d L} (hO : G.IsBoxUnion O)
    {weights : Fin d.toNat → Fin q → ℝ} (hw : IsBoundedShiftLaw d.toNat q M weights)
    (hA_pl : 4 * (d.toNat : ℝ) ≤ A) (hAM : 64 * M / 11 ≤ A) :
    SurfaceLaw d R w A q O ((Geometry.placement m l hw O).complRegion) ∧
      SurfaceLaw d R w A q O ((Geometry.placement m l hw O).image (·ᶜ)) ∧
      SurfaceLaw d R w A q O (Geometry.placement m l hw Oᶜ) := by
  have hmain := placement_surfaceLaw hp hq hqL hgap hqh hlq hcollar hO hw hA_pl hAM
  have hc := surfaceLaw_complRegion hmain
  have himg : (Geometry.placement m l hw O).image (·ᶜ) =
      (Geometry.placement m l hw O).complRegion := by
    rw [law_image_eq_map, ← Law.complRegion_eq_map]
  have hoc := placement_complRegion hp hw O
  exact ⟨hc, himg ▸ hc, hoc ▸ hc⟩

/-! ## Section 3: `SurfaceLaw` for the shifted second surface `I'` and its complement `E'` -/

/-- Probability law on `Region d L` of the shifted second surface
`I' = Geometry.secondSurface m l T O (shiftToSite τ) ω'` of Section 8.1. -/
def secondPlacement {d : Dim} {L q : ℕ} [NeZero L] (m l T : ℕ)
    {M : ℝ} {weights : Fin d.toNat → Fin q → ℝ}
    (hw : IsBoundedShiftLaw d.toNat q M weights) (O : Region d L) : Law (Region d L) :=
  ((Geometry.shiftLaw hw).withUniform (PartSample d.toNat L m l)).image
    (fun e => secondSurface m l T O (shiftToSite e.1) e.2)

/-- `secondPlacement m l T hw O` equals `Geometry.placement m l hw (outerSet T O)`. -/
lemma secondPlacement_eq_placement_outerSet {d : Dim} {L q : ℕ} [NeZero L] (m l T : ℕ)
    {M : ℝ} {weights : Fin d.toNat → Fin q → ℝ}
    (hw : IsBoundedShiftLaw d.toNat q M weights) (O : Region d L) :
    secondPlacement m l T hw O = Geometry.placement m l hw (outerSet T O) := rfl

/-- **`SurfaceLaw` for the second surface `I'` (`secondPlacement`) and its complement `E' = I'ᶜ`.** -/
theorem secondPlacement_surfaceLaw {d : Dim} {L q m l h T : ℕ} [NeZero L] {R w M A : ℝ}
    (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {G : PlaneGrid d.toNat L} (hgap : G.HasMinGap h) (hqh : q ≤ 2 * h)
    (hlT : l ≤ T) (hTq : 16 * T ≤ q)
    (hcollar : 10 * w * R + 3 * ((T + 2 * l : ℕ) : ℝ) ≤ (q : ℝ))
    {O : Region d L} (hO : G.IsBoxUnion O)
    {weights : Fin d.toNat → Fin q → ℝ} (hw : IsBoundedShiftLaw d.toNat q M weights)
    (hA_pl : 8 * (d.toNat : ℝ) ≤ A) (hAM : 128 * M / 11 ≤ A) :
    SurfaceLaw d R w A q O (secondPlacement m l T hw O) ∧
      SurfaceLaw d R w A q O ((secondPlacement m l T hw O).complRegion) := by
  have hl1 := hp.l_pos
  have hT1 : 1 ≤ T := hl1.trans hlT
  have h4T : 4 * T ≤ h := by omega
  have h8l_q : 8 * l ≤ q := by omega
  have h2l_L : 2 * l ≤ L := by omega
  have hL3 : 3 ≤ L := hp.three_le_L h2l_L
  have hq4L : q ≤ 4 * L := by omega
  have hmain : SurfaceLaw d R w A q O (secondPlacement m l T hw O) := by
    refine ⟨fun I' hpos => ?_, fun x j => ?_⟩
    · unfold secondPlacement at hpos
      rw [law_image_eq_map] at hpos
      obtain ⟨⟨τ, ω'⟩, _, rfl⟩ := (Law.weight_map_pos_iff _ _ I').mp hpos
      dsimp only
      obtain ⟨hBs_I', hBs_Ec'⟩ :=
        secondSurface_box_union_sides hp ω' hgap hqh hlT hTq hO (shiftToSite τ)
      refine ⟨thickBoxes_of_torusBoxes hq4L hBs_I', thickBoxes_of_torusBoxes hq4L hBs_Ec',
        fun z j => ?_, fun z hz hne => ?_⟩
      · have hI'_box := secondSurface_isBoxUnion hp ω' hgap hlT h4T hO (shiftToSite τ)
        have hcard_nat :
            (planes d (secondSurface m l T O (shiftToSite τ) ω') (cube q z) j).card ≤
              8 * d.toNat :=
          (planes_card_le_planesMeetingCube hI'_box z j).trans
            (card_planesMeetingCube_second_le hp ω' hgap hq hqh h8l_q (shiftToSite τ) z)
        exact (Nat.cast_le.mpr hcard_nat).trans (by push_cast; exact hA_pl)
      · -- Localize via `Oᶜ` and `surfaceCubes d q Oᶜ = surfaceCubes d q O`.
        rw [← surfaceCubes_compl q O]
        refine collar_localized_of_shift_approx (v := shiftToSite τ)
          (by omega : 2 ≤ L) hq (D := T + 2 * l) (by omega)
          hcollar
          (fun i => by
            dsimp [shiftToSite]
            rw [ZMod.val_natCast_of_lt ((τ i).isLt.trans_le hqL)]
            exact (τ i).isLt)
          (fun u hu => by
            obtain ⟨y, hy, hdist⟩ := exists_mem_shiftSet_lt_two_l_of_mem_snappedSurface hp hu
            have hy_out : y - shiftToSite τ ∈ outerSet T O := mem_shiftSet.mp hy
            have hy_Oc : y - shiftToSite τ ∈ Oᶜ := by
              rw [Finset.mem_compl]
              intro hyO
              have hgt : T < torusMaxDist (y - shiftToSite τ) (y - shiftToSite τ) :=
                (Finset.mem_filter.mp hy_out).2 _ hyO
              rw [Geometry.torusMaxDist_self] at hgt
              omega
            exact ⟨y - shiftToSite τ, hy_Oc,
              by simpa [sub_add_cancel] using hdist.trans_le (Nat.le_add_left _ T)⟩)
          (fun u hu => by
            obtain ⟨y, hy, hdist⟩ := exists_not_mem_shiftSet_lt_two_l_of_not_mem_snappedSurface hp hu
            have hy_not_out : y - shiftToSite τ ∉ outerSet T O := fun h => hy (mem_shiftSet.mpr h)
            rw [outerSet_eq_compl_thickenedSet, Finset.mem_compl, not_not] at hy_not_out
            obtain ⟨_, b, hbO, hyb⟩ := Finset.mem_filter.mp hy_not_out
            have hbv_dist : torusMaxDist y (b + shiftToSite τ) ≤ T := by
              have hsh := torusMaxDist_add_right' (y - shiftToSite τ) b (shiftToSite τ)
              rw [sub_add_cancel] at hsh
              exact hsh.trans_le hyb
            have hub_dist : torusMaxDist u (b + shiftToSite τ) < T + 2 * l := by
              have htr := torusMaxDist_triangle' u y (b + shiftToSite τ)
              omega
            exact ⟨b, by simp [hbO], hub_dist⟩)
          hz hne
    · have _ : Fact (1 < L) := ⟨by omega⟩
      have hadj : (torusGraph d.toNat L).Adj x (x + Pi.single j 1) := by
        refine ⟨fun he => ?_, j, Or.inl rfl⟩
        have hv := congrFun he j
        simp [one_ne_zero] at hv
      rw [secondPlacement_eq_placement_outerSet]
      have heq_ite : ∀ I : Region d L,
          (if x ∈ I ↔ x + Pi.single j 1 ∈ I then (0 : ℝ) else 1) =
            if (x ∈ I ∧ x + Pi.single j 1 ∉ I) ∨
               (x ∉ I ∧ x + Pi.single j 1 ∈ I) then 1 else 0 := by
        intro I
        by_cases hx : x ∈ I <;> by_cases hy : x + Pi.single j 1 ∈ I <;> simp [hx, hy]
      simp_rw [heq_ite]
      rw [placement_event]
      refine (prob_bond_connects_secondSurface_le_weighted hp hq hqL hgap hqh hlT hTq hO hw hadj).trans ?_
      rw [show 128 * M / (11 * (q : ℝ)) = (128 * M / 11) / (q : ℝ) by ring]
      exact div_le_div_of_nonneg_right hAM (Nat.cast_nonneg q)
  exact ⟨hmain, surfaceLaw_complRegion hmain⟩

/-- Expected rescaled volume of the complement law `(Geometry.placement m l hw O).complRegion`
equals `vol d R Oᶜ`. -/
theorem placement_compl_volume {d : Dim} {L q m l : ℕ} [NeZero L] (R : ℝ)
    (hp : ValidCellParams L m l)
    {M : ℝ} {weights : Fin d.toNat → Fin q → ℝ}
    (hw : IsBoundedShiftLaw d.toNat q M weights) (O : Region d L) :
    (Geometry.placement m l hw O).complRegion.mean (vol d R) = vol d R Oᶜ := by
  rw [placement_complRegion hp hw O]
  exact placement_volume R hp hw Oᶜ

private lemma dim_toNat_le_three (d : Dim) : d.toNat ≤ 3 := by
  cases d <;> simp [Dim.toNat]

/-- Direct Section 4.4 / Section 5 specialization of `Geometry.placement` on any union
`O = S.biUnion (cube q)` of `q`-grid cubes (`S ⊆ corners d L q`, `q ∣ L`) and its complement
under the quartic shift law `τ_i ~ t^2 (1 - t)^2` with surface constant `A = 12`. -/
theorem placement_quartic_cornerCubeUnion_surfaceLaw {d : Dim} {L q m l : ℕ} [NeZero L]
    {R w : ℝ} (hp : ValidCellParams L m l) (hdvd : q ∣ L) (hlq : 8 * l ≤ q)
    (hcollar : 10 * w * R + 6 * (l : ℝ) ≤ (q : ℝ))
    {S : Finset (Sites d L)} (hS : S ⊆ corners d L q) :
    let O := S.biUnion (cube q)
    let hw := quarticIsBoundedShiftLaw d.toNat (by have := hp.l_pos; omega : 2 ≤ q)
    SurfaceLaw d R w 12 q O (Geometry.placement m l hw O) ∧
      SurfaceLaw d R w 12 q O ((Geometry.placement m l hw O).complRegion) ∧
      SurfaceLaw d R w 12 q O (Geometry.placement m l hw Oᶜ) ∧
      (Geometry.placement m l hw O).mean (vol d R) = vol d R O ∧
      (Geometry.placement m l hw O).complRegion.mean (vol d R) = vol d R Oᶜ := by
  have hl1 := hp.l_pos
  have hq : 0 < q := by omega
  have hq2 : 2 ≤ q := by omega
  have hqL : q ≤ L := Nat.le_of_dvd (NeZero.pos L) hdvd
  have hgap : (cornerPlaneGrid d.toNat L q).HasMinGap q := cornerPlaneGrid_hasMinGap hq hdvd
  have hqh : q ≤ 2 * q := by omega
  have hO : (cornerPlaneGrid d.toNat L q).IsBoxUnion (S.biUnion (cube q)) :=
    cornerPlaneGrid_isBoxUnion d hq hdvd hS
  have hd3 : (d.toNat : ℝ) ≤ 3 := by exact_mod_cast dim_toNat_le_three d
  have hA_pl : 4 * (d.toNat : ℝ) ≤ 12 := by linarith
  have hAM : (64 : ℝ) * 2 / 11 ≤ 12 := by norm_num
  let hw := quarticIsBoundedShiftLaw d.toNat hq2
  let O := S.biUnion (cube q)
  have hmain := placement_surfaceLaw hp hq hqL hgap hqh hlq hcollar hO hw hA_pl hAM
  have hcompl := placement_compl_surfaceLaw hp hq hqL hgap hqh hlq hcollar hO hw hA_pl hAM
  exact ⟨hmain, hcompl.1, hcompl.2.2, placement_volume R hp hw O,
    placement_compl_volume R hp hw O⟩

/-- Packaged `Geometry.placement` `SurfaceLaw` existence for large `L` (`2 * q ≤ L`, `q ∣ L`,
`16 ≤ q`) under `1000 * w * R ≤ q`, producing `m, l` with `ValidCellParams L m l` so that
`Geometry.placement m l hw O` and its complement satisfy `SurfaceLaw d R w 12 q O` and have
exact expected volumes `vol d R O` and `vol d R Oᶜ`. -/
theorem exists_placement_surfaceLaw_large_L {d : Dim} {L q : ℕ} [NeZero L] {R w : ℝ}
    (hq16 : 16 ≤ q) (h2qL : 2 * q ≤ L) (hdvd : q ∣ L)
    (hwRq : 1000 * w * R ≤ (q : ℝ))
    {S : Finset (Sites d L)} (hS : S ⊆ corners d L q) :
    let O := S.biUnion (cube q)
    let hw := quarticIsBoundedShiftLaw d.toNat (by omega : 2 ≤ q)
    ∃ m l : ℕ, ∃ _ : ValidCellParams L m l,
      SurfaceLaw d R w 12 q O (Geometry.placement m l hw O) ∧
      SurfaceLaw d R w 12 q O ((Geometry.placement m l hw O).complRegion) ∧
      SurfaceLaw d R w 12 q Oᶜ ((Geometry.placement m l hw O).complRegion) ∧
      (Geometry.placement m l hw O).mean (vol d R) = vol d R O ∧
      (Geometry.placement m l hw O).complRegion.mean (vol d R) = vol d R Oᶜ := by
  let l := q / 16
  have hl1 : 1 ≤ l := by omega
  have h16l : 16 * l ≤ q := Nat.mul_div_le q 16
  have hlq : 8 * l ≤ q := by omega
  have h17l : 17 * l ≤ L := by omega
  obtain ⟨m, hp_cell⟩ := exists_cellParams hl1 h17l
  have hp : ValidCellParams L m l := validCellParams_iff_cellParams.mpr hp_cell
  have hcollar : 10 * w * R + 6 * (l : ℝ) ≤ (q : ℝ) := by
    have hw1 : 10 * w * R = 10 * (w * R) := by ring
    have hw2 : 1000 * w * R = 1000 * (w * R) := by ring
    have h16r : 16 * (l : ℝ) ≤ (q : ℝ) := by exact_mod_cast h16l
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    linarith
  obtain ⟨h1, h2, _, hv1, hv2⟩ :=
    placement_quartic_cornerCubeUnion_surfaceLaw (R := R) (w := w) hp hdvd hlq hcollar hS
  exact ⟨m, l, hp, h1, h2, surfaceLaw_complRegion_compl h1, hv1, hv2⟩

end CellSurface
end WeakExchange
