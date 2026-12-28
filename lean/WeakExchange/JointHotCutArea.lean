-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.RemovalSnapped
public import WeakExchange.HotCubesGeometry
public import WeakExchange.CellSurfacePlacement
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.JointHotCut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open JointState HotCubes
open WeakExchange.Geometry

/- The plane-count bridge used in CellSurfacePlacement is private there.
We use the same injection for a fixed shift, with no probability restriction. -/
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

variable {d : Dim} {L q m l : ℕ} [NeZero L]

theorem snapped_planes (hq : 0 < q) (hd : q ∣ L) (hl : 8*l ≤ q) (hp : ValidCellParams L m l)
    {D : Region d L} (hD : D ⊆ corners d L q) (v : Sites d L)
    (ω : PartSample d.toNat L m l) (z : Sites d L) (j : Fin d.toNat) :
    ((planes d (snappedSurface m l (D.biUnion (cube q)) v ω) (cube q z) j).card : ℝ)
      ≤ 4 * (d.toNat : ℝ) := by
  have hg := cornerPlaneGrid_hasMinGap (d := d.toNat) hq hd
  have hi := snappedSurface_isBoxUnion hp ω
    (fun i p hx => (show 2*l ≤ q by omega).trans (hg i p hx))
    (cornerPlaneGrid_isBoxUnion d hq hd hD) v
  exact_mod_cast (planes_card_le_planesMeetingCube (q := q) hi z j).trans
    (card_planesMeetingCube_snapped_le hp ω hg hq (by omega : q ≤ 2*q) hl v z)

/-- The area coefficient depends only on dimension and the upper chemical potential. -/
def areaCost (d : Dim) (M : ℝ) : ℝ :=
  (manyBodyLostConst d M * hotSlabVolConst d + hotUnitCubesConst d) * (4 * d.toNat)

/-- Interior part of Lemma 14.2, for every shift, partition and hot family.
The estimate also works for the empty family, with zero charge. -/
theorem hot_interior (d : Dim) (M : ℝ) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧
      ∀ {L : ℕ} [NeZero L] {R μ : ℝ}, R₀ ≤ R → μ ≤ M →
      ∀ {q m l : ℕ}, 14*R ≤ (q:ℝ) → 8*l ≤ q → q ∣ L → 2*q < L → ValidCellParams L m l →
      ∀ (D : Region d L), D ⊆ corners d L q →
      ∀ (v : Sites d L) (ω : PartSample d.toNat L m l) (H : Region d L)
        (σ : Fin 2) {κ : Type} [Fintype κ] (f : TJConf (Sites d L) → EuclideanSpace ℂ κ),
      nsq f = 1 → SectorMixture f →
      let I := snappedSurface m l (D.biUnion (cube q)) v ω
      let S := hotBoundary d R q I H
      let g := removeHolesEuclidean (stdSign (Sites d L)) σ (thetaS d R S I) f
      nsq g = 1 ∧ SectorMixture g ∧
      SuppOn (fun η => Disjoint (holes η) (I.filter fun x => scaledDist R S x ≤ 3)) g ∧
      surfaceEnergy d R μ I g ≤ surfaceEnergy d R μ I f +
        areaCost d M * ((q:ℝ)/R)^(d.toNat-1) * H.card := by
  obtain ⟨R₀,h₀,h⟩ := lemma_14_1_snapped d M (ε := 1) zero_lt_one
  refine ⟨R₀,h₀,?_⟩
  intro L _ R μ hR hμ q m l hq hl hd h2 hp D hD v ω H σ κ _ f hn hf I S g
  have hr := h₀.trans hR
  have hq' : 0 < q := by exact_mod_cast (show (0:ℝ) < q by linarith)
  have hpl := snapped_planes hq' hd hl hp hD v ω
  have hv := lostSites_hotBoundary_vol_le hq' (by omega) h2 hr hq hpl H
  have hu := unitCubesMeeting_hotBoundary_card_le hq' (by omega) h2 hr hq hpl H
  obtain ⟨hgn,hgs,hcut,he⟩ := h hR hμ (by linarith : 8*R ≤ q) hl hd hp D hD v ω S σ f hn hf
  refine ⟨hgn,hgs,hcut,he.trans ?_⟩
  have hc : 0 ≤ manyBodyLostConst d M := by unfold manyBodyLostConst; positivity
  rw [one_mul,add_assoc]
  refine add_le_add le_rfl ((add_le_add (mul_le_mul_of_nonneg_left hv hc) hu).trans_eq ?_)
  unfold areaCost
  ring

end WeakExchange.JointHotCut
