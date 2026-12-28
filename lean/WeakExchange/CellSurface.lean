-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CellSurfaceCoord
public import WeakExchange.Collar
import Mathlib

/-!
# Geometric `SurfaceLaw` for the random boundary of Section 8 and its complement

Constructs the `WeakExchange.SurfaceLaw` interface of `WeakExchange.Collar` in
both dimensions `d = 2` and `d = 3` for the snapped random boundary `I` of
Section 8 (`O + τ` with every hyperplane moved in positive direction to the next
end of an independent jittered cell partition `𝒫`) and for its complement `E = Iᶜ`.

Main results:
* `SurfaceLaw.complRegion`, `SurfaceLaw.complRegion_compl`, `SurfaceLaw.map_compl`:
  closure of `SurfaceLaw` under taking region complements `I ↦ Iᶜ`.
* `thickBoxes_of_box_cover`: `ThickBoxes` from any covering by periodic rectangular
  boxes of sides `s_i` satisfying `q ≤ 4 * s_i`.
* `card_planes_le_of_gridUnion`: `Collar.planes` cardinality bound inside any test
  cube `cube q z` for unions of boxes of a periodic coordinate plane grid.
* `exists_mem_rim_le_torusMaxDist`, `collar_localized_of_shift_approx`: shortest-arc
  torus geodesic walk and localization of the `10 * w * R` collar to `surfaceCubes d q O`.
* `section8Law`, `section8ComplLaw`, `section8_surfaceLaw`, `section8_compl_surfaceLaw`:
  `SurfaceLaw` and exact expected volume for the Section 8 random boundary and its
  complement under any bounded-density independent shift law, with specializations
  to the Section 4.4 quartic shift law `t^2 (1 - t)^2` (`A = 10`), the uniform shift
  law (`A = 5`), and `q`-grid cube unions on `corners d L q`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence

/-! ## Section 1: Probability law combinators and complement symmetry of `SurfaceLaw` -/

namespace Law
variable {ι α : Type} [Fintype ι] [Fintype α]

/-- Pushforward of a finite probability law along `f : ι → α`. -/
def map [DecidableEq α] (π : Law ι) (f : ι → α) : Law α where
  weight a := ∑ i, if f i = a then π.weight i else 0
  nonnegative a := Finset.sum_nonneg fun i _ => by
    split_ifs
    · exact π.nonnegative i
    · exact le_rfl
  total := by
    rw [Finset.sum_comm]
    simp [π.total]

lemma mean_map [DecidableEq α] (π : Law ι) (f : ι → α) (g : α → ℝ) :
    (π.map f).mean g = π.mean (fun i => g (f i)) := by
  simp only [map, mean, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by simp

lemma weight_map_pos_iff [DecidableEq α] (π : Law ι) (f : ι → α) (a : α) :
    0 < (π.map f).weight a ↔ ∃ i, 0 < π.weight i ∧ f i = a := by
  unfold map
  dsimp only
  constructor
  · intro hpos
    by_contra! hall
    have hzero : (∑ i : ι, if f i = a then π.weight i else 0) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => ?_
      split_ifs with hfi
      · exact le_antisymm (by by_contra! hp; exact hall i hp hfi) (π.nonnegative i) |> le_of_eq
      · exact le_rfl
    linarith
  · rintro ⟨i₀, hi₀, rfl⟩
    have hle : π.weight i₀ ≤ ∑ i : ι, if f i = f i₀ then π.weight i else 0 := by
      have hsingle := Finset.single_le_sum
        (f := fun i : ι => if f i = f i₀ then π.weight i else 0)
        (fun i _ => by split_ifs; exact π.nonnegative i; exact le_rfl)
        (Finset.mem_univ i₀)
      simpa using hsingle
    exact hi₀.trans_le hle

/-- Independent product of `π : Law ι` with the uniform distribution on a nonempty `Fintype`. -/
def prodUniform (π : Law ι) (β : Type) [Fintype β] [Nonempty β] : Law (ι × β) where
  weight z := π.weight z.1 / (Fintype.card β : ℝ)
  nonnegative z := div_nonneg (π.nonnegative z.1) (Nat.cast_nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    have hne : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hne, π.total]

lemma mean_prodUniform (π : Law ι) (β : Type) [Fintype β] [Nonempty β] (g : ι × β → ℝ) :
    (π.prodUniform β).mean g =
      π.mean (fun i => (∑ b : β, g (i, b)) / (Fintype.card β : ℝ)) := by
  rw [mean, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [prodUniform, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma weight_prodUniform_pos_iff (π : Law ι) (β : Type) [Fintype β] [Nonempty β] (z : ι × β) :
    0 < (π.prodUniform β).weight z ↔ 0 < π.weight z.1 := by
  unfold prodUniform
  dsimp only
  have hpos : (0 : ℝ) < (Fintype.card β : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact ⟨fun h => by nlinarith [mul_pos h hpos, div_mul_cancel₀ (π.weight z.1) hpos.ne'],
    fun h => div_pos h hpos⟩

/-- Pushforward of a region law under complement `I ↦ Iᶜ`. -/
def complRegion {d : Dim} {L : ℕ} [NeZero L] (π : Law (Region d L)) : Law (Region d L) where
  weight I := π.weight Iᶜ
  nonnegative I := π.nonnegative Iᶜ
  total := by
    let e : Region d L ≃ Region d L := ⟨(·ᶜ), (·ᶜ), compl_compl, compl_compl⟩
    exact (Equiv.sum_comp e π.weight).trans π.total

lemma complRegion_eq_map {d : Dim} {L : ℕ} [NeZero L] (π : Law (Region d L)) :
    π.complRegion = π.map (·ᶜ) := by
  cases π with
  | mk weight nonnegative total =>
    simp only [complRegion, map, Law.mk.injEq]
    funext I
    have heq : ∀ J : Region d L, (Jᶜ = I) ↔ (J = Iᶜ) :=
      fun J => ⟨fun h => by rw [← h, compl_compl], fun h => by rw [h, compl_compl]⟩
    simp [heq]

@[simp]
lemma complRegion_complRegion {d : Dim} {L : ℕ} [NeZero L] (π : Law (Region d L)) :
    π.complRegion.complRegion = π := by
  cases π
  simp [complRegion, compl_compl]

lemma mean_complRegion {d : Dim} {L : ℕ} [NeZero L] (π : Law (Region d L))
    (g : Region d L → ℝ) :
    π.complRegion.mean g = π.mean (fun I => g Iᶜ) := by
  rw [complRegion_eq_map, mean_map]

end Law

namespace CellSurface

open HubbardCoexistence HubbardFerro HubbardSurface

section ComplementSymmetry
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Indicator changes along `j` are identical for `I` and `Iᶜ`. -/
@[simp]
lemma planes_compl (I B : Region d L) (j : Fin d.toNat) :
    planes d Iᶜ B j = planes d I B j := by
  unfold planes
  congr 1
  ext x
  simp [not_iff_not]

@[simp]
lemma rim_union_compl_comm (Y : Region d L) :
    rim d Yᶜ ∪ rim d (Yᶜ)ᶜ = rim d Y ∪ rim d Yᶜ := by
  rw [compl_compl, Finset.union_comm]

/-- `surfaceCubes` is invariant under replacing `O` by `Oᶜ`. -/
@[simp]
lemma surfaceCubes_compl (q : ℕ) (O : Region d L) :
    surfaceCubes d q Oᶜ = surfaceCubes d q O := by
  unfold surfaceCubes
  simp_rw [rim_union_compl_comm]

/-- Any `SurfaceLaw` for `O` induces a `SurfaceLaw` for `O` on the complement law `π.complRegion`. -/
theorem surfaceLaw_complRegion {R w A : ℝ} {q : ℕ} {O : Region d L}
    {π : Law (Region d L)} (h : SurfaceLaw d R w A q O π) :
    SurfaceLaw d R w A q O π.complRegion := by
  refine ⟨fun I hpos => ?_, fun x j => ?_⟩
  · obtain ⟨hI, hIc, hpl, hloc⟩ := h.1 Iᶜ hpos
    rw [compl_compl] at hIc
    refine ⟨hIc, hI, fun z k => ?_, fun z hz hne => hloc z hz ?_⟩
    · simpa only [planes_compl] using hpl z k
    · simpa only [rim_union_compl_comm] using hne
  · rw [π.mean_complRegion]
    have hfun : (fun I : Region d L => if x ∈ Iᶜ ↔ x + Pi.single j 1 ∈ Iᶜ then (0 : ℝ) else 1) =
        (fun I : Region d L => if x ∈ I ↔ x + Pi.single j 1 ∈ I then (0 : ℝ) else 1) := by
      funext I
      simp [not_iff_not]
    rw [hfun]
    exact h.2 x j

/-- Complement `SurfaceLaw` indexed by `Oᶜ`. -/
theorem surfaceLaw_complRegion_compl {R w A : ℝ} {q : ℕ} {O : Region d L}
    {π : Law (Region d L)} (h : SurfaceLaw d R w A q O π) :
    SurfaceLaw d R w A q Oᶜ π.complRegion := by
  obtain ⟨h1, h2⟩ := surfaceLaw_complRegion h
  refine ⟨fun I hpos => ?_, h2⟩
  obtain ⟨ha, hb, hc, hd⟩ := h1 I hpos
  refine ⟨ha, hb, hc, fun z hz hne => ?_⟩
  rw [surfaceCubes_compl]
  exact hd z hz hne

/-- Complement `SurfaceLaw` written directly with `π.map (·ᶜ)`. -/
theorem surfaceLaw_map_compl {R w A : ℝ} {q : ℕ} {O : Region d L}
    {π : Law (Region d L)} (h : SurfaceLaw d R w A q O π) :
    SurfaceLaw d R w A q O (π.map (·ᶜ)) := by
  rw [← Law.complRegion_eq_map]
  exact surfaceLaw_complRegion h

end ComplementSymmetry

/-! ## Section 2: General criteria for `ThickBoxes`, `planes`, and collar localization -/

/-- A periodic rectangular box `∏_i [corner i, corner i + side i)` on `Sites d L`. -/
structure TorBox (d : Dim) (L : ℕ) where
  corner : Sites d L
  side : Fin d.toNat → ℕ

/-- Sites belonging to `B : TorBox d L`. -/
def TorBox.sites {d : Dim} {L : ℕ} [NeZero L] (B : TorBox d L) : Region d L :=
  Finset.univ.filter fun x => ∀ i : Fin d.toNat, (x i - B.corner i).val < B.side i

lemma TorBox.mem_sites_iff {d : Dim} {L : ℕ} [NeZero L] (B : TorBox d L) (x : Sites d L) :
    x ∈ B.sites ↔ ∀ i : Fin d.toNat, x i ∈ torIco (B.corner i) (B.side i) := by
  simp [TorBox.sites]

/-- Covering a region by periodic rectangular boxes whose sides satisfy `q ≤ 4 * B.side i`
implies `ThickBoxes d q I` whenever `q ≤ 4 * L`. -/
theorem thickBoxes_of_box_cover {d : Dim} {L q : ℕ} [NeZero L] (hq4L : q ≤ 4 * L)
    {I : Region d L}
    (hcov : ∀ x ∈ I, ∃ B : TorBox d L, x ∈ B.sites ∧ B.sites ⊆ I ∧ ∀ i, q ≤ 4 * B.side i) :
    ThickBoxes d q I := by
  intro x hxI
  obtain ⟨B, hxB, hBI, hside⟩ := hcov x hxI
  rw [TorBox.mem_sites_iff] at hxB
  let s' : Fin d.toNat → ℕ := fun i => min (B.side i) L
  have hs'_pos : ∀ i, 1 ≤ s' i := fun i =>
    le_min (Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (mem_torIco.mp (hxB i))))
      (Nat.succ_le_of_lt (NeZero.pos L))
  have hs'_le_L : ∀ i, s' i ≤ L := fun i => min_le_right _ _
  have hs'_4 : ∀ i, q ≤ 4 * s' i := fun i => by
    dsimp [s']
    rcases le_total (B.side i) L with h1 | h2
    · rw [min_eq_left h1]; exact hside i
    · rw [min_eq_right h2]; exact hq4L
  have hne_fin : (Finset.univ : Finset (Fin d.toNat)).Nonempty :=
    ⟨⟨0, by have := dim_two_le d; omega⟩, Finset.mem_univ _⟩
  let b : ℕ := Finset.univ.inf' hne_fin s'
  have hb_pos : 1 ≤ b := (Finset.le_inf'_iff _ _).mpr fun i _ => hs'_pos i
  have hb_le_s' : ∀ i, b ≤ s' i := fun i => Finset.inf'_le s' (Finset.mem_univ i)
  have hb_le_L : b ≤ L := (hb_le_s' ⟨0, by have := dim_two_le d; omega⟩).trans (hs'_le_L _)
  have hq_4b : q ≤ 4 * b := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne_fin s'
    rw [show b = s' i₀ from hi₀]
    exact hs'_4 i₀
  have h1D (i : Fin d.toNat) :
      ∃ a_i : ZMod L, x i ∈ torIco a_i b ∧ torIco a_i b ⊆ torIco (B.corner i) (s' i) := by
    have hx_s' : x i ∈ torIco (B.corner i) (s' i) :=
      mem_torIco.mpr (lt_min (mem_torIco.mp (hxB i)) (ZMod.val_lt _))
    exact exists_sub_torIco hb_pos (hb_le_s' i) (hs'_le_L i) hx_s'
  choose a hxa hsub_a using h1D
  refine ⟨a, b, hq_4b, hb_le_L, ?_, fun y hy => hBI ?_⟩
  · rw [cube, Finset.mem_filter]
    exact ⟨Finset.mem_univ x, fun i => mem_torIco.mp (hxa i)⟩
  · rw [cube, Finset.mem_filter] at hy
    rw [TorBox.mem_sites_iff]
    intro i
    have hy_s' := hsub_a i (mem_torIco.mpr (hy.2 i))
    exact mem_torIco.mpr ((mem_torIco.mp hy_s').trans_le (min_le_left _ _))

/-- Coordinate hyperplane grid on `Sites d L`. -/
abbrev TorusGrid (d : Dim) (L : ℕ) : Type := Fin d.toNat → Finset (ZMod L)

/-- Every coordinate plane set of `G` is nonempty and has minimum cyclic gap `h`. -/
def IsTorusGrid {d : Dim} {L : ℕ} (h : ℕ) (G : TorusGrid d L) : Prop :=
  ∀ i : Fin d.toNat, IsPlaneSet h (G i)

def gridCorners {d : Dim} {L : ℕ} (G : TorusGrid d L) : Finset (Sites d L) :=
  Fintype.piFinset G

def gridBox {d : Dim} {L : ℕ} [NeZero L] (G : TorusGrid d L) (a : Sites d L) : TorBox d L where
  corner := a
  side i := planeStep (G i) (a i)

lemma mem_gridBox_sites_iff {d : Dim} {L : ℕ} [NeZero L] (G : TorusGrid d L) (a x : Sites d L) :
    x ∈ (gridBox G a).sites ↔ ∀ i : Fin d.toNat, x i ∈ planeSeg (G i) (a i) := by
  simp [gridBox, TorBox.mem_sites_iff, planeSeg]

lemma gridBox_pairwiseDisjoint {d : Dim} {L : ℕ} [NeZero L] (G : TorusGrid d L) :
    (gridCorners G : Set (Sites d L)).PairwiseDisjoint (fun a => (gridBox G a).sites) := by
  intro a₁ ha₁ a₂ ha₂ hne
  change Disjoint (gridBox G a₁).sites (gridBox G a₂).sites
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  funext i
  by_contra hi
  exact Finset.disjoint_left.mp
    (planeSeg_pairwiseDisjoint (G i)
      (Fintype.mem_piFinset.mp ha₁ i) (Fintype.mem_piFinset.mp ha₂ i) hi)
    ((mem_gridBox_sites_iff G a₁ x).mp hx₁ i)
    ((mem_gridBox_sites_iff G a₂ x).mp hx₂ i)

lemma biUnion_gridBox {d : Dim} {L : ℕ} [NeZero L] (G : TorusGrid d L)
    (hne : ∀ i, (G i).Nonempty) :
    (gridCorners G).biUnion (fun a => (gridBox G a).sites) = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
  have h1D (i : Fin d.toNat) : ∃ p ∈ G i, x i ∈ planeSeg (G i) p := by
    have hx : x i ∈ (G i).biUnion (planeSeg (G i)) := by
      rw [biUnion_planeSeg (hne i)]; exact Finset.mem_univ _
    exact Finset.mem_biUnion.mp hx
  choose a ha_mem ha_seg using h1D
  exact ⟨a, Fintype.mem_piFinset.mpr ha_mem, (mem_gridBox_sites_iff G a x).mpr ha_seg⟩

/-- `U` is a union of grid boxes of `G`. -/
def IsGridUnion {d : Dim} {L : ℕ} [NeZero L] (G : TorusGrid d L) (U : Region d L) : Prop :=
  ∃ S ⊆ gridCorners G, U = S.biUnion (fun a => (gridBox G a).sites)

lemma IsGridUnion.compl {d : Dim} {L : ℕ} [NeZero L] {G : TorusGrid d L}
    (hne : ∀ i, (G i).Nonempty) {U : Region d L} (hU : IsGridUnion G U) :
    IsGridUnion G Uᶜ := by
  obtain ⟨S, hS, rfl⟩ := hU
  refine ⟨gridCorners G \ S, Finset.sdiff_subset, ?_⟩
  ext x
  have hcov : x ∈ (gridCorners G).biUnion (fun a => (gridBox G a).sites) := by
    rw [biUnion_gridBox G hne]; exact Finset.mem_univ x
  obtain ⟨a₀, ha₀, hxa₀⟩ := Finset.mem_biUnion.mp hcov
  have huniq : ∀ b ∈ gridCorners G, x ∈ (gridBox G b).sites → b = a₀ := by
    intro b hb hxb
    by_contra hba
    exact Finset.disjoint_left.mp (gridBox_pairwiseDisjoint G hb ha₀ hba) hxb hxa₀
  simp only [Finset.mem_compl, Finset.mem_biUnion, Finset.mem_sdiff]
  constructor
  · intro hnot
    exact ⟨a₀, ⟨ha₀, fun haS => hnot ⟨a₀, haS, hxa₀⟩⟩, hxa₀⟩
  · rintro ⟨b, ⟨hbC, hbS⟩, hxb⟩ ⟨c, hcS, hxc⟩
    exact hbS ((huniq b hbC hxb).trans (huniq c (hS hcS) hxc).symm ▸ hcS)

/-- Every outgoing plane coordinate `u ∈ planes d I (cube q z) j` of a grid union `I`
satisfies `u + 1 ∈ G j ∩ torIco (z j + 1) q`. -/
lemma planes_image_add_one_subset {d : Dim} {L : ℕ} [NeZero L]
    {G : TorusGrid d L} (hne : ∀ i, (G i).Nonempty)
    {I : Region d L} (hI : IsGridUnion G I) (q : ℕ) (z : Sites d L) (j : Fin d.toNat) :
    (planes d I (cube q z) j).image (· + 1) ⊆ G j ∩ torIco (z j + 1) q := by
  obtain ⟨S, hS, rfl⟩ := hI
  intro v hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨x, hx_filt, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨hx_cube, hx_chg⟩ := Finset.mem_filter.mp hx_filt
  have hcov : x ∈ (gridCorners G).biUnion (fun a => (gridBox G a).sites) := by
    rw [biUnion_gridBox G hne]; exact Finset.mem_univ x
  obtain ⟨a, haC, hxa⟩ := Finset.mem_biUnion.mp hcov
  have hmem_iff : ∀ y ∈ (gridBox G a).sites,
      y ∈ S.biUnion (fun b => (gridBox G b).sites) ↔ a ∈ S := by
    intro y hya
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨b, hbS, hyb⟩
      have hba : b = a := by
        by_contra hba
        exact Finset.disjoint_left.mp (gridBox_pairwiseDisjoint G (hS hbS) haC hba) hyb hya
      rwa [← hba]
    · intro haS
      exact ⟨a, haS, hya⟩
  let x' := x + Pi.single j 1
  have hx'_not_a : x' ∉ (gridBox G a).sites := by
    intro hx'a
    exact hx_chg ((hmem_iff x hxa).trans (hmem_iff x' hx'a).symm)
  have hx'_not_seg : x j + 1 ∉ planeSeg (G j) (a j) := by
    intro hseg
    apply hx'_not_a
    rw [mem_gridBox_sites_iff]
    intro i
    by_cases hij : i = j
    · subst hij
      simpa [x'] using hseg
    · have hxi : x' i = x i := by simp [x', Pi.single_eq_of_ne hij]
      rw [hxi]
      exact (mem_gridBox_sites_iff G a x).mp hxa i
  have hxj1_mem : x j + 1 ∈ G j :=
    add_one_mem_of_not_mem_planeSeg ((mem_gridBox_sites_iff G a x).mp hxa j) hx'_not_seg
  have hxj1_ico : x j + 1 ∈ torIco (z j + 1) q := by
    rw [mem_torIco]
    have hsub : (x j + 1) - (z j + 1) = x j - z j := by abel
    rw [hsub]
    exact (Finset.mem_filter.mp hx_cube).2 j
  exact Finset.mem_inter.mpr ⟨hxj1_mem, hxj1_ico⟩

/-- Bounding `Collar.planes` inside any `q`-cube for a grid union of minimum gap `g₀`. -/
theorem card_planes_le_of_gridUnion {d : Dim} {L g₀ q k : ℕ} [NeZero L]
    {G : TorusGrid d L} (hG : IsTorusGrid g₀ G) (hg₀ : 0 < g₀) (hqk : q ≤ k * g₀)
    {I : Region d L} (hI : IsGridUnion G I) (z : Sites d L) (j : Fin d.toNat) :
    (planes d I (cube q z) j).card ≤ k := by
  calc (planes d I (cube q z) j).card
      = ((planes d I (cube q z) j).image (· + 1)).card :=
        (Finset.card_image_of_injective _ (add_left_injective (1 : ZMod L))).symm
    _ ≤ (G j ∩ torIco (z j + 1) q).card :=
        Finset.card_le_card (planes_image_add_one_subset (fun i => (hG i).nonempty) hI q z j)
    _ ≤ k := (hG j).card_inter_torIco_le hg₀ (z j + 1) hqk

/-! ### Torus maximum-norm metric, shortest-arc boundary walk, and collar localization -/

section CollarLocalization
variable {d : Dim} {L : ℕ} [NeZero L]

/-- One-dimensional periodic distance on `ZMod L`. -/
def coordDist (a b : ZMod L) : ℕ :=
  min (a - b).val (L - (a - b).val)

omit [NeZero L] in
lemma torusMaxDist_eq_sup_coordDist (x y : Sites d L) :
    torusMaxDist x y = Finset.univ.sup (fun j : Fin d.toNat => coordDist (x j) (y j)) := rfl

omit [NeZero L] in
lemma torusMaxDist_le_iff_coordDist (x y : Sites d L) (r : ℕ) :
    torusMaxDist x y ≤ r ↔ ∀ j : Fin d.toNat, coordDist (x j) (y j) ≤ r := by
  rw [torusMaxDist_eq_sup_coordDist, Finset.sup_le_iff]
  simp

omit [NeZero L] in
lemma coordDist_le_torusMaxDist (x y : Sites d L) (j : Fin d.toNat) :
    coordDist (x j) (y j) ≤ torusMaxDist x y :=
  Finset.le_sup (f := fun i : Fin d.toNat => coordDist (x i) (y i)) (Finset.mem_univ j)

omit [NeZero L] in
@[simp]
lemma coordDist_self (a : ZMod L) : coordDist a a = 0 := by
  simp [coordDist]

private lemma min_val_neg (v : ZMod L) :
    min (-v).val (L - (-v).val) = min v.val (L - v.val) := by
  by_cases hv : v = 0
  · simp [hv]
  · let _ : NeZero v := ⟨hv⟩
    rw [ZMod.val_neg_of_ne_zero]
    have := ZMod.val_lt v
    omega

lemma coordDist_comm (a b : ZMod L) : coordDist a b = coordDist b a := by
  unfold coordDist
  rw [show b - a = -(a - b) by abel]
  exact (min_val_neg (a - b)).symm

lemma coordDist_eq_zero_iff {a b : ZMod L} : coordDist a b = 0 ↔ a = b := by
  unfold coordDist
  have hlt := ZMod.val_lt (a - b)
  constructor
  · intro h0
    have hv : (a - b).val = 0 := by omega
    exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hv)
  · rintro rfl; simp

private lemma min_val_add_le (u v : ZMod L) :
    min (u + v).val (L - (u + v).val) ≤ u.val + v.val := by
  rw [ZMod.val_add]
  exact (min_le_left _ _).trans (Nat.mod_le _ _)

private lemma min_val_sub_le (u w : ZMod L) :
    min (u - w).val (L - (u - w).val) ≤ u.val + w.val := by
  rcases le_total w.val u.val with hwu | huw
  · have hlt : u.val - w.val < L := by have := ZMod.val_lt u; omega
    have hcast : (((u.val - w.val : ℕ) : ZMod L)) = u - w := by
      rw [Nat.cast_sub hwu, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hval : (u - w).val = u.val - w.val := by
      rw [← hcast, ZMod.val_natCast_of_lt hlt]
    exact (min_le_left _ _).trans (by omega)
  · rw [show u - w = -(w - u) by abel, min_val_neg]
    have hlt : w.val - u.val < L := by have := ZMod.val_lt w; omega
    have hcast : (((w.val - u.val : ℕ) : ZMod L)) = w - u := by
      rw [Nat.cast_sub huw, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hval : (w - u).val = w.val - u.val := by
      rw [← hcast, ZMod.val_natCast_of_lt hlt]
    exact (min_le_left _ _).trans (by omega)

lemma coordDist_triangle (a b c : ZMod L) :
    coordDist a c ≤ coordDist a b + coordDist b c := by
  unfold coordDist
  set u := a - b
  set v := b - c
  rw [show a - c = u + v by dsimp [u, v]; abel]
  by_cases hu : u.val ≤ L - u.val
  · rw [Nat.min_eq_left hu]
    by_cases hv : v.val ≤ L - v.val
    · rw [Nat.min_eq_left hv]
      exact min_val_add_le u v
    · rw [Nat.min_eq_right (le_of_not_ge hv)]
      have hv0 : v ≠ 0 := fun h => hv (by simp [h])
      let _ : NeZero v := ⟨hv0⟩
      rw [← ZMod.val_neg_of_ne_zero v, show u + v = u - (-v) by abel]
      exact min_val_sub_le u (-v)
  · rw [Nat.min_eq_right (le_of_not_ge hu)]
    have hu0 : u ≠ 0 := fun h => hu (by simp [h])
    let _ : NeZero u := ⟨hu0⟩
    by_cases hv : v.val ≤ L - v.val
    · rw [Nat.min_eq_left hv, ← ZMod.val_neg_of_ne_zero u,
        show u + v = v - (-u) by abel, add_comm]
      exact min_val_sub_le v (-u)
    · rw [Nat.min_eq_right (le_of_not_ge hv)]
      have hv0 : v ≠ 0 := fun h => hv (by simp [h])
      let _ : NeZero v := ⟨hv0⟩
      rw [← ZMod.val_neg_of_ne_zero u, ← ZMod.val_neg_of_ne_zero v,
        show u + v = -((-u) + (-v)) by abel, min_val_neg]
      exact min_val_add_le (-u) (-v)

lemma torusMaxDist_comm' (x y : Sites d L) : torusMaxDist x y = torusMaxDist y x := by
  simp only [torusMaxDist_eq_sup_coordDist, coordDist_comm]

lemma torusMaxDist_triangle' (x y z : Sites d L) :
    torusMaxDist x z ≤ torusMaxDist x y + torusMaxDist y z := by
  rw [torusMaxDist_le_iff_coordDist]
  intro j
  exact (coordDist_triangle (x j) (y j) (z j)).trans
    (Nat.add_le_add (coordDist_le_torusMaxDist x y j) (coordDist_le_torusMaxDist y z j))

omit [NeZero L] in
lemma torusMaxDist_add_right' (x y v : Sites d L) :
    torusMaxDist (x + v) (y + v) = torusMaxDist x y := by
  simp only [torusMaxDist_eq_sup_coordDist, coordDist, Pi.add_apply, add_sub_add_right_eq_sub]

lemma torusMaxDist_le_one_of_adj {x y : Sites d L}
    (hadj : (torusGraph d.toNat L).Adj x y) :
    torusMaxDist x y ≤ 1 := by
  have hone_le : (1 : ZMod L).val ≤ 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast]
    exact Nat.mod_le 1 L
  rw [torusMaxDist_le_iff_coordDist]
  obtain ⟨_, j₀, hstep | hstep⟩ := hadj
  · intro j
    by_cases hj : j = j₀
    · subst hj
      rw [coordDist_comm]
      unfold coordDist
      have hsub : y j - x j = 1 := by rw [hstep]; simp
      rw [hsub]
      exact (min_le_left _ _).trans hone_le
    · have heq : y j = x j := by rw [hstep]; simp [Pi.single_eq_of_ne hj]
      rw [heq, coordDist_self]; omega
  · intro j
    by_cases hj : j = j₀
    · subst hj
      unfold coordDist
      have hsub : x j - y j = 1 := by rw [hstep]; simp
      rw [hsub]
      exact (min_le_left _ _).trans hone_le
    · have heq : x j = y j := by rw [hstep]; simp [Pi.single_eq_of_ne hj]
      rw [heq, coordDist_self]; omega

/-- Walking along a shortest coordinate geodesic on `torusGraph d.toNat L` (`2 ≤ L`)
from `a ∈ O` to `b ∉ O` hits an outgoing boundary site `w ∈ rim d O` with
`torusMaxDist a w ≤ torusMaxDist a b`. -/
theorem exists_mem_rim_le_torusMaxDist (hL : 2 ≤ L) {O : Region d L}
    {a b : Sites d L} (ha : a ∈ O) (hb : b ∉ O) :
    ∃ w ∈ rim d O, torusMaxDist a w ≤ torusMaxDist a b := by
  have _ : Fact (1 < L) := ⟨by omega⟩
  have h1_ne : (1 : ZMod L) ≠ 0 := one_ne_zero
  let L1 : Sites d L → ℕ := fun x => ∑ i : Fin d.toNat, coordDist (x i) (b i)
  suffices hstrong : ∀ n : ℕ, ∀ x : Sites d L, L1 x = n → x ∈ O →
      ∃ w ∈ rim d O, ∀ i : Fin d.toNat, coordDist (x i) (w i) ≤ coordDist (x i) (b i) by
    obtain ⟨w, hw_rim, hw_coord⟩ := hstrong (L1 a) a rfl ha
    refine ⟨w, hw_rim, (torusMaxDist_le_iff_coordDist a w _).mpr fun i => ?_⟩
    exact (hw_coord i).trans (coordDist_le_torusMaxDist a b i)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hxn hxO
    by_cases hn0 : n = 0
    · exfalso
      have hsum0 : ∑ i : Fin d.toNat, coordDist (x i) (b i) = 0 := hxn.trans hn0
      have hxb : x = b := by
        funext i
        have hi0 : coordDist (x i) (b i) = 0 :=
          Nat.eq_zero_of_le_zero
            (Finset.single_le_sum (f := fun j => coordDist (x j) (b j))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i) |>.trans hsum0.le)
        exact coordDist_eq_zero_iff.mp hi0
      exact hb (hxb ▸ hxO)
    · have hex_i : ∃ i₀ : Fin d.toNat, 0 < coordDist (x i₀) (b i₀) := by
        by_contra! hall0
        have : ∑ i : Fin d.toNat, coordDist (x i) (b i) = 0 :=
          Finset.sum_eq_zero fun i _ => Nat.le_zero.mp (hall0 i)
        exact hn0 (hxn.symm.trans this)
      obtain ⟨i₀, hi₀_pos⟩ := hex_i
      have hne_i₀ : b i₀ ≠ x i₀ := fun he => by
        rw [he, coordDist_self] at hi₀_pos; omega
      let d₀ := (b i₀ - x i₀).val
      have hd₀_pos : 0 < d₀ := ZMod.val_pos.mpr (sub_ne_zero.mpr hne_i₀)
      have hd₀_lt : d₀ < L := ZMod.val_lt _
      let _ : NeZero (b i₀ - x i₀) := ⟨sub_ne_zero.mpr hne_i₀⟩
      have hxb_val : (x i₀ - b i₀).val = L - d₀ := by
        have : x i₀ - b i₀ = -(b i₀ - x i₀) := by abel
        rw [this, ZMod.val_neg_of_ne_zero]
      have hcd_eq : coordDist (x i₀) (b i₀) = min (L - d₀) d₀ := by
        unfold coordDist
        rw [hxb_val, show L - (L - d₀) = d₀ by omega]
      -- Choose `x'` one lattice step closer to `b` along `i₀`.
      have hstep_exists : ∃ x' : Sites d L,
          (torusGraph d.toNat L).Adj x x' ∧
          coordDist (x i₀) (x' i₀) = 1 ∧
          coordDist (x' i₀) (b i₀) + 1 = coordDist (x i₀) (b i₀) ∧
          ∀ i : Fin d.toNat, i ≠ i₀ → x' i = x i := by
        by_cases hcmp : d₀ ≤ L - d₀
        · let x' := x + Pi.single i₀ 1
          have hxx'_ne : x ≠ x' := fun he => by
            have hv := congrFun he i₀
            simp [x', h1_ne] at hv
          have hadj : (torusGraph d.toNat L).Adj x x' :=
            ⟨hxx'_ne, i₀, Or.inl rfl⟩
          have hcd_x : coordDist (x i₀) (b i₀) = d₀ := by
            rw [hcd_eq, Nat.min_eq_right hcmp]
          have hcd_step : coordDist (x i₀) (x' i₀) = 1 := by
            rw [coordDist_comm]; unfold coordDist
            have : x' i₀ - x i₀ = 1 := by simp [x']
            rw [this, ZMod.val_one]
            omega
          have hbx'_eq : b i₀ - x' i₀ = ((((d₀ - 1 : ℕ) : ZMod L))) := by
            dsimp [x', d₀]
            rw [Nat.cast_sub hd₀_pos, ZMod.natCast_zmod_val, Nat.cast_one]
            simp; abel
          have hbx'_val : (b i₀ - x' i₀).val = d₀ - 1 := by
            rw [hbx'_eq, ZMod.val_natCast_of_lt (by omega)]
          have hcd_x' : coordDist (x' i₀) (b i₀) = d₀ - 1 := by
            rw [coordDist_comm]; unfold coordDist
            rw [hbx'_val]
            omega
          refine ⟨x', hadj, hcd_step, by omega, fun i hi => by simp [x', Pi.single_eq_of_ne hi]⟩
        · let x' := x - Pi.single i₀ 1
          have hstep_rev : x = x' + Pi.single i₀ 1 := by simp [x']
          have hxx'_ne : x ≠ x' := fun he => by
            have hv := congrFun he i₀
            simp [x', sub_eq_add_neg, h1_ne] at hv
          have hadj : (torusGraph d.toNat L).Adj x x' :=
            ⟨hxx'_ne, i₀, Or.inr hstep_rev⟩
          have hcd_x : coordDist (x i₀) (b i₀) = L - d₀ := by
            rw [hcd_eq, Nat.min_eq_left (by omega)]
          have hcd_step : coordDist (x i₀) (x' i₀) = 1 := by
            unfold coordDist
            have : x i₀ - x' i₀ = 1 := by simp [x']
            rw [this, ZMod.val_one]
            omega
          have hx'b_eq : x' i₀ - b i₀ = ((((L - d₀ - 1 : ℕ) : ZMod L))) := by
            have h1 : 1 ≤ L - d₀ := by omega
            rw [Nat.cast_sub h1, ← hxb_val, ZMod.natCast_zmod_val, Nat.cast_one]
            dsimp [x']; simp; abel
          have hx'b_val : (x' i₀ - b i₀).val = L - d₀ - 1 := by
            rw [hx'b_eq, ZMod.val_natCast_of_lt (by omega)]
          have hcd_x' : coordDist (x' i₀) (b i₀) = L - d₀ - 1 := by
            unfold coordDist
            rw [hx'b_val]
            omega
          refine ⟨x', hadj, hcd_step, by omega, fun i hi => by simp [x', Pi.single_eq_of_ne hi]⟩
      obtain ⟨x', hadj, hcd_step, hcd_dec, hother⟩ := hstep_exists
      by_cases hx'O : x' ∈ O
      · have hL1_lt : L1 x' < n := by
          rw [← hxn]
          dsimp [L1]
          rw [← Finset.add_sum_erase Finset.univ (fun i => coordDist (x' i) (b i)) (Finset.mem_univ i₀),
              ← Finset.add_sum_erase Finset.univ (fun i => coordDist (x i) (b i)) (Finset.mem_univ i₀)]
          have her : ∑ i ∈ Finset.univ.erase i₀, coordDist (x' i) (b i) =
              ∑ i ∈ Finset.univ.erase i₀, coordDist (x i) (b i) :=
            Finset.sum_congr rfl fun i hi => by rw [hother i (Finset.ne_of_mem_erase hi)]
          rw [her]
          omega
        obtain ⟨w, hw_rim, hw_le⟩ := ih (L1 x') hL1_lt x' rfl hx'O
        refine ⟨w, hw_rim, fun i => ?_⟩
        by_cases hi : i = i₀
        · subst hi
          calc coordDist (x i) (w i)
              ≤ coordDist (x i) (x' i) + coordDist (x' i) (w i) := coordDist_triangle _ _ _
            _ ≤ 1 + coordDist (x' i) (b i) := by rw [hcd_step]; exact Nat.add_le_add_left (hw_le i) 1
            _ = coordDist (x i) (b i) := by omega
        · rw [← hother i hi]
          exact (hw_le i).trans_eq (by rw [hother i hi])
      · have hmem_bd : (x, x') ∈ boundary d L O :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxO, Finset.mem_compl.mpr hx'O⟩, hadj⟩
        have hx_rim : x ∈ rim d O := Finset.mem_image.mpr ⟨(x, x'), hmem_bd, rfl⟩
        exact ⟨x, hx_rim, fun i => by rw [coordDist_self]; exact Nat.zero_le _⟩

/-- General collar localization criterion: if `I` approximates `O + v` within `< D` on
both sides (where `∀ i, (v i).val < q` and `1 ≤ D`) and `10 * w * R + 3 * D ≤ q`, then
every `q`-corner whose `q`-cube meets the `10 * w * R` collar of `I` belongs to
`surfaceCubes d q O`. -/
theorem collar_localized_of_shift_approx (hL : 2 ≤ L) {q D : ℕ} {R w : ℝ}
    (hq : 0 < q) (hD : 1 ≤ D) (hscale : 10 * w * R + 3 * (D : ℝ) ≤ (q : ℝ))
    {O I : Region d L} {v : Sites d L} (hv : ∀ i, (v i).val < q)
    (hin : ∀ u ∈ I, ∃ a ∈ O, torusMaxDist u (a + v) < D)
    (hout : ∀ u, u ∉ I → ∃ b, b ∉ O ∧ torusMaxDist u (b + v) < D)
    {z : Sites d L} (hz : z ∈ corners d L q)
    (hne : ((cube q z) ∩ thicken d (10 * w * R) (rim d I ∪ rim d Iᶜ)).Nonempty) :
    z ∈ surfaceCubes d q O := by
  obtain ⟨x, hx_inter⟩ := hne
  obtain ⟨hx_cube, hx_th⟩ := Finset.mem_inter.mp hx_inter
  obtain ⟨_, y, hy_union, hxy⟩ := Finset.mem_filter.mp hx_th
  -- Extract an adjacent boundary pair `(u₁, u₂)` with `u₁ ∈ I`, `u₂ ∉ I`, `dist(y, u₁) ≤ 1`, `dist(u₁, u₂) ≤ 1`.
  have hpair : ∃ u₁ ∈ I, ∃ u₂, u₂ ∉ I ∧ torusMaxDist y u₁ ≤ 1 ∧ torusMaxDist u₁ u₂ ≤ 1 := by
    rcases Finset.mem_union.mp hy_union with hyI | hyIc
    · obtain ⟨⟨u₁, u₂⟩, hbd, rfl⟩ := Finset.mem_image.mp hyI
      obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp hbd
      obtain ⟨hu₁, hu₂⟩ := Finset.mem_product.mp hprod
      refine ⟨u₁, hu₁, u₂, Finset.mem_compl.mp hu₂, ?_, torusMaxDist_le_one_of_adj hadj⟩
      simp [torusMaxDist_eq_sup_coordDist]
    · obtain ⟨⟨u₂, u₁⟩, hbd, rfl⟩ := Finset.mem_image.mp hyIc
      obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp hbd
      obtain ⟨hu₂, hu₁⟩ := Finset.mem_product.mp hprod
      rw [compl_compl] at hu₁
      exact ⟨u₁, hu₁, u₂, Finset.mem_compl.mp hu₂,
        torusMaxDist_le_one_of_adj hadj, torusMaxDist_le_one_of_adj hadj.symm⟩
  obtain ⟨u₁, hu₁, u₂, hu₂, hyu₁, hu₁₂⟩ := hpair
  obtain ⟨a, haO, hua⟩ := hin u₁ hu₁
  obtain ⟨b, hbO, hub⟩ := hout u₂ hu₂
  have hab_dist : torusMaxDist a b ≤ 2 * D - 1 := by
    rw [← torusMaxDist_add_right' a b v]
    have h1 := torusMaxDist_triangle' (a + v) u₁ (b + v)
    have h2 := torusMaxDist_triangle' u₁ u₂ (b + v)
    rw [torusMaxDist_comm' (a + v) u₁] at h1
    omega
  obtain ⟨w₀, hw₀_rim, haw₀⟩ := exists_mem_rim_le_torusMaxDist hL haO hbO
  have hv_dist : torusMaxDist (a + v) a ≤ q - 1 := by
    rw [torusMaxDist_le_iff_coordDist]
    intro i
    unfold coordDist
    have hsub : (a + v) i - a i = v i := by simp
    rw [hsub]
    exact (min_le_left _ _).trans (by have := hv i; omega)
  have hxw₀_nat : torusMaxDist x w₀ ≤ torusMaxDist x y + (q + 3 * D - 2) := by
    have t1 := torusMaxDist_triangle' x y w₀
    have t2 := torusMaxDist_triangle' y u₁ w₀
    have t3 := torusMaxDist_triangle' u₁ (a + v) w₀
    have t4 := torusMaxDist_triangle' (a + v) a w₀
    have := haw₀.trans hab_dist
    omega
  have hxw₀_real : (torusMaxDist x w₀ : ℝ) ≤ 2 * (q : ℝ) := by
    have hnat_cast : (torusMaxDist x w₀ : ℝ) ≤
        (torusMaxDist x y : ℝ) + ((q + 3 * D - 2 : ℕ) : ℝ) := by
      exact_mod_cast hxw₀_nat
    have hsub_le : ((q + 3 * D - 2 : ℕ) : ℝ) ≤ (q : ℝ) + 3 * (D : ℝ) := by
      have : q + 3 * D - 2 ≤ q + 3 * D := Nat.sub_le _ _
      exact (Nat.cast_le.mpr this).trans_eq (by push_cast; ring)
    linarith
  refine Finset.mem_filter.mpr ⟨hz, ⟨x, Finset.mem_inter.mpr ⟨hx_cube, ?_⟩⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, w₀, Finset.mem_union_left _ hw₀_rim, hxw₀_real⟩

end CollarLocalization

/-! ## Section 3: The actual Section 8 random boundary and its complement in dimensions 2 and 3 -/

/-- Finite uniform sample space for the `d`-dimensional cell partition `𝒫` of Section 8.1. -/
abbrev PartDraw (d : Dim) (L m l : ℕ) : Type :=
  Fin d.toNat → CoordDraw L m l

/-- Torus coordinate cell index `J ∈ (Fin m)^d` of `𝒫`. -/
abbrev CellIndex (d : Dim) (m : ℕ) : Type :=
  Fin d.toNat → Fin m

/-- Lattice shift sample `τ ∈ [0, q)^d`. -/
abbrev ShiftDraw (d : Dim) (q : ℕ) : Type :=
  Fin d.toNat → Fin q

/-- Torus translation site `shiftSite τ` with coordinates `((τ i).val : ZMod L)`. -/
def shiftSite {d : Dim} {L q : ℕ} (τ : ShiftDraw d q) : Sites d L :=
  fun i => ((τ i).val : ZMod L)

/-- Translated region `O + v` on `Sites d L`. -/
def shiftRegion {d : Dim} {L : ℕ} [NeZero L] (O : Region d L) (v : Sites d L) : Region d L :=
  O.image (· + v)

@[simp]
lemma mem_shiftRegion {d : Dim} {L : ℕ} [NeZero L] {O : Region d L} {v x : Sites d L} :
    x ∈ shiftRegion O v ↔ x - v ∈ O := by
  simp only [shiftRegion, Finset.mem_image]
  exact ⟨fun ⟨y, hy, hyx⟩ => by simpa [← hyx] using hy,
    fun hx => ⟨x - v, hx, by abel⟩⟩

lemma shiftRegion_compl {d : Dim} {L : ℕ} [NeZero L] (O : Region d L) (v : Sites d L) :
    shiftRegion Oᶜ v = (shiftRegion O v)ᶜ := by
  ext x; simp

/-- Base corner `partCorner ω J` of cell `J` in torus coordinates. -/
def partCorner {d : Dim} {L m l : ℕ} (ω : PartDraw d L m l) (J : CellIndex d m) : Sites d L :=
  fun i => endPt L m l (ω i) (J i)

/-- The `J`-th cell `D` of `ω` on `Sites d L`. -/
def partCell {d : Dim} {L m l : ℕ} [NeZero L] (ω : PartDraw d L m l) (J : CellIndex d m) :
    Region d L :=
  Finset.univ.filter fun x => ∀ i : Fin d.toNat, x i ∈ coordCell L m l (ω i) (J i)

lemma mem_partCell_iff {d : Dim} {L m l : ℕ} [NeZero L] (ω : PartDraw d L m l)
    (J : CellIndex d m) (x : Sites d L) :
    x ∈ partCell ω J ↔ ∀ i : Fin d.toNat, x i ∈ coordCell L m l (ω i) (J i) := by
  simp [partCell]

lemma partCell_pairwiseDisjoint {d : Dim} {L m l : ℕ} [NeZero L]
    (hp : CellParams L m l) (h2l : 2 * l ≤ L) (ω : PartDraw d L m l) :
    (↑(Finset.univ : Finset (CellIndex d m)) : Set (CellIndex d m)).PairwiseDisjoint
      (partCell ω) := by
  intro J₁ _ J₂ _ hne
  change Disjoint (partCell ω J₁) (partCell ω J₂)
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  funext i
  by_contra hi
  exact Finset.disjoint_left.mp
    (coordCell_pairwiseDisjoint hp h2l (ω i) (Finset.mem_univ _) (Finset.mem_univ _) hi)
    ((mem_partCell_iff ω J₁ x).mp hx₁ i) ((mem_partCell_iff ω J₂ x).mp hx₂ i)

lemma biUnion_partCell {d : Dim} {L m l : ℕ} [NeZero L]
    (hp : CellParams L m l) (h2l : 2 * l ≤ L) (ω : PartDraw d L m l) :
    (Finset.univ : Finset (CellIndex d m)).biUnion (partCell ω) = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  have h1D (i : Fin d.toNat) : ∃ j : Fin m, x i ∈ coordCell L m l (ω i) j := by
    have hx : x i ∈ Finset.univ.biUnion (coordCell L m l (ω i)) := by
      rw [biUnion_coordCell hp h2l]; exact Finset.mem_univ _
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
    exact ⟨j, hj⟩
  choose J hJ using h1D
  exact ⟨J, (mem_partCell_iff ω J x).mpr hJ⟩

/-- Translation of `PartDraw` by `v : Sites d L`. -/
def shiftPartDraw {d : Dim} {L m l : ℕ} (v : Sites d L) :
    PartDraw d L m l ≃ PartDraw d L m l :=
  Equiv.piCongrRight fun i => shiftCoordDraw (v i)

lemma partCorner_shiftPartDraw {d : Dim} {L m l : ℕ}
    (v : Sites d L) (ω : PartDraw d L m l) (J : CellIndex d m) :
    partCorner (shiftPartDraw v ω) J = partCorner ω J + v :=
  funext fun i => endPt_shiftCoordDraw (v i) (ω i) (J i)

lemma partCell_shiftPartDraw {d : Dim} {L m l : ℕ} [NeZero L]
    (v : Sites d L) (ω : PartDraw d L m l) (J : CellIndex d m) :
    partCell (shiftPartDraw v ω) J = (partCell ω J).image (· + v) := by
  ext x
  have happly : ∀ i, (shiftPartDraw v ω) i = shiftCoordDraw (v i) (ω i) := fun _ => rfl
  simp only [mem_partCell_iff, happly, coordCell_shiftCoordDraw, Finset.mem_image]
  constructor
  · intro hx
    refine ⟨x - v, fun i => ?_, by abel⟩
    obtain ⟨y, hy, hyx⟩ := hx i
    have : x i - v i = y := by
      have h' : y + v i - v i = x i - v i := congrArg (· - v i) hyx
      simpa using h'.symm
    simpa [Pi.sub_apply, this] using hy
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨y i, hy i, rfl⟩

/-- Union of all random cells `D` of `ω` whose base corner lies in `U`. -/
def snapRegion {d : Dim} {L : ℕ} [NeZero L] (m l : ℕ) (ω : PartDraw d L m l)
    (U : Region d L) : Region d L :=
  (Finset.univ.filter fun J : CellIndex d m => partCorner ω J ∈ U).biUnion (partCell ω)

/-- The Section 8 snapped random boundary `I` obtained from `O + v` by moving each
hyperplane in positive direction to the next cell end of `ω`. -/
def snappedBoundary {d : Dim} {L : ℕ} [NeZero L] (m l : ℕ)
    (O : Region d L) (v : Sites d L) (ω : PartDraw d L m l) : Region d L :=
  snapRegion m l ω (shiftRegion O v)

lemma snapRegion_biUnion {d : Dim} {L m l : ℕ} [NeZero L] {ι : Type*} [DecidableEq ι]
    (ω : PartDraw d L m l) (s : Finset ι) (f : ι → Region d L) :
    snapRegion m l ω (s.biUnion f) = s.biUnion (fun a => snapRegion m l ω (f a)) := by
  ext x
  simp only [snapRegion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨J, ⟨a, ha, hJa⟩, hxJ⟩ => ⟨a, ha, J, hJa, hxJ⟩,
    fun ⟨a, ha, J, hJa, hxJ⟩ => ⟨J, ⟨a, ha, hJa⟩, hxJ⟩⟩

lemma snapRegion_compl {d : Dim} {L m l : ℕ} [NeZero L]
    (hp : CellParams L m l) (h2l : 2 * l ≤ L) (ω : PartDraw d L m l) (U : Region d L) :
    snapRegion m l ω Uᶜ = (snapRegion m l ω U)ᶜ := by
  ext x
  have hcov : x ∈ (Finset.univ : Finset (CellIndex d m)).biUnion (partCell ω) := by
    rw [biUnion_partCell hp h2l]; exact Finset.mem_univ x
  obtain ⟨J₀, _, hxJ₀⟩ := Finset.mem_biUnion.mp hcov
  have huniq : ∀ J : CellIndex d m, x ∈ partCell ω J → J = J₀ := by
    intro J hxJ
    by_contra hne
    exact Finset.disjoint_left.mp
      (partCell_pairwiseDisjoint hp h2l ω (Finset.mem_univ J) (Finset.mem_univ J₀) hne)
      hxJ hxJ₀
  simp only [snapRegion, Finset.mem_compl, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨J, hJU, hxJ⟩ ⟨J', hJ'U, hxJ'⟩
    rw [huniq J hxJ] at hJU
    rw [huniq J' hxJ'] at hJ'U
    exact hJU hJ'U
  · intro hnot
    exact ⟨J₀, fun hJ₀ => hnot ⟨J₀, hJ₀, hxJ₀⟩, hxJ₀⟩

/-- Exact complement identity: the exterior `E = Iᶜ` of `snappedBoundary` for `O`
is the `snappedBoundary` for `Oᶜ`. -/
@[simp]
lemma compl_snappedBoundary {d : Dim} {L m l : ℕ} [NeZero L]
    (hp : CellParams L m l) (h2l : 2 * l ≤ L)
    (O : Region d L) (v : Sites d L) (ω : PartDraw d L m l) :
    (snappedBoundary m l O v ω)ᶜ = snappedBoundary m l Oᶜ v ω := by
  unfold snappedBoundary
  rw [shiftRegion_compl, snapRegion_compl hp h2l]

/-- Translate a coordinate grid `G` by `v : Sites d L`. -/
def shiftGrid {d : Dim} {L : ℕ} (G : TorusGrid d L) (v : Sites d L) : TorusGrid d L :=
  fun i => (G i).image (· + v i)

/-- Move every hyperplane of `G` in positive direction to the next cell end of `ω`. -/
def snapGrid {d : Dim} {L m l : ℕ} [NeZero L] (hp : CellParams L m l)
    (G : TorusGrid d L) (ω : PartDraw d L m l) : TorusGrid d L :=
  fun i => (G i).image (snapNext L m l hp (ω i))

lemma shiftGrid_isTorusGrid {d : Dim} {L h : ℕ} {G : TorusGrid d L}
    (hG : IsTorusGrid h G) (v : Sites d L) :
    IsTorusGrid h (shiftGrid G v) :=
  fun i => (hG i).shift (v i)

lemma snapGrid_isTorusGrid {d : Dim} {L m l h : ℕ} [NeZero L]
    (hp : CellParams L m l) (h2l_h : 2 * l ≤ h)
    {G : TorusGrid d L} (hG : IsTorusGrid h G) (ω : PartDraw d L m l) :
    IsTorusGrid (h - (2 * l - 1)) (snapGrid hp G ω) :=
  fun i => (hG i).snap hp h2l_h (ω i)

lemma gridBox_shift {d : Dim} {L : ℕ} [NeZero L] (G : TorusGrid d L) (v a : Sites d L) :
    (gridBox (shiftGrid G v) (a + v)).sites = shiftRegion (gridBox G a).sites v := by
  ext x
  rw [mem_shiftRegion, mem_gridBox_sites_iff, mem_gridBox_sites_iff]
  refine forall_congr' fun i => ?_
  dsimp [shiftGrid]
  rw [planeSeg, planeSeg, planeStep_shift (G i) (v i) (a i), mem_torIco, mem_torIco]
  have : x i - (a i + v i) = x i - v i - a i := by abel
  rw [this]

lemma shiftGrid_isGridUnion {d : Dim} {L : ℕ} [NeZero L] {G : TorusGrid d L}
    {O : Region d L} (hO : IsGridUnion G O) (v : Sites d L) :
    IsGridUnion (shiftGrid G v) (shiftRegion O v) := by
  obtain ⟨S, hS, rfl⟩ := hO
  refine ⟨S.image (· + v), ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    rw [gridCorners, Fintype.mem_piFinset]
    exact fun i => Finset.mem_image_of_mem _ (Fintype.mem_piFinset.mp (hS ha) i)
  · ext x
    simp only [mem_shiftRegion, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, hxa⟩
      refine ⟨a + v, ⟨a, ha, rfl⟩, ?_⟩
      rw [gridBox_shift G v a, mem_shiftRegion]; exact hxa
    · rintro ⟨_, ⟨a, ha, rfl⟩, hxb⟩
      rw [gridBox_shift G v a, mem_shiftRegion] at hxb
      exact ⟨a, ha, hxb⟩

/-- Moving the endpoints of a single grid box `gridBox G a` (`a ∈ gridCorners G`) to the
next cell ends of `ω` yields `snapRegion m l ω (gridBox G a).sites`. -/
lemma gridBox_snap_eq_snapRegion {d : Dim} {L m l h : ℕ} [NeZero L]
    (hp : CellParams L m l) (h2l_h : 2 * l ≤ h) (ω : PartDraw d L m l)
    {G : TorusGrid d L} (hG : IsTorusGrid h G) {a : Sites d L} (ha : a ∈ gridCorners G) :
    (gridBox (snapGrid hp G ω) (fun i => snapNext L m l hp (ω i) (a i))).sites =
      snapRegion m l ω (gridBox G a).sites := by
  ext x
  rw [mem_gridBox_sites_iff]
  have h1D : ∀ i : Fin d.toNat,
      x i ∈ planeSeg (snapGrid hp G ω i) (snapNext L m l hp (ω i) (a i)) ↔
      ∃ j : Fin m, endPt L m l (ω i) j ∈ planeSeg (G i) (a i) ∧
        x i ∈ coordCell L m l (ω i) j := by
    intro i
    dsimp [snapGrid]
    rw [planeSeg_snap_eq_biUnion_coordCell hp h2l_h (ω i) (hG i)
      (Fintype.mem_piFinset.mp ha i)]
    simp
  simp_rw [h1D]
  simp only [snapRegion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_gridBox_sites_iff, mem_partCell_iff, partCorner]
  exact ⟨fun hx => by choose J hJ1 hJ2 using hx; exact ⟨J, hJ1, hJ2⟩,
    fun ⟨J, hJ1, hJ2⟩ i => ⟨J i, hJ1 i, hJ2 i⟩⟩

/-- `snappedBoundary m l O v ω` is a union of grid boxes of the snapped plane grid
`snapGrid hp (shiftGrid G v) ω`, matching Section 8.1 (`O + τ` with planes moved to
the next cell ends). -/
theorem snappedBoundary_isGridUnion {d : Dim} {L m l h : ℕ} [NeZero L]
    (hp : CellParams L m l) (h2l_h : 2 * l ≤ h) (ω : PartDraw d L m l)
    {G : TorusGrid d L} (hG : IsTorusGrid h G)
    {O : Region d L} (hO : IsGridUnion G O) (v : Sites d L) :
    IsGridUnion (snapGrid hp (shiftGrid G v) ω) (snappedBoundary m l O v ω) := by
  obtain ⟨S, hS, hOv⟩ := shiftGrid_isGridUnion hO v
  have hGv : IsTorusGrid h (shiftGrid G v) := shiftGrid_isTorusGrid hG v
  refine ⟨S.image (fun a i => snapNext L m l hp (ω i) (a i)), ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    rw [gridCorners, Fintype.mem_piFinset]
    exact fun i => Finset.mem_image_of_mem _ (Fintype.mem_piFinset.mp (hS ha) i)
  · unfold snappedBoundary
    rw [hOv, snapRegion_biUnion]
    have hbi : (S.image (fun a i => snapNext L m l hp (ω i) (a i))).biUnion
        (fun a => (gridBox (snapGrid hp (shiftGrid G v) ω) a).sites) =
      S.biUnion (fun a => (gridBox (snapGrid hp (shiftGrid G v) ω)
        (fun i => snapNext L m l hp (ω i) (a i))).sites) := by
      ext x; simp
    rw [hbi]
    refine Finset.biUnion_congr rfl fun a ha => ?_
    exact (gridBox_snap_eq_snapRegion hp h2l_h ω hGv (hS ha)).symm

/-- Every site of `snappedBoundary m l O v ω` lies within `< 2 * l` of `O + v`. -/
lemma snappedBoundary_approx_in {d : Dim} {L m l : ℕ} [NeZero L]
    (hp : CellParams L m l) {O : Region d L} {v : Sites d L} {ω : PartDraw d L m l}
    {u : Sites d L} (hu : u ∈ snappedBoundary m l O v ω) :
    ∃ a ∈ O, torusMaxDist u (a + v) < 2 * l := by
  obtain ⟨J, hJ, huJ⟩ := Finset.mem_biUnion.mp hu
  have hc_in : partCorner ω J ∈ shiftRegion O v := (Finset.mem_filter.mp hJ).2
  let a := partCorner ω J - v
  have haO : a ∈ O := mem_shiftRegion.mp hc_in
  have hav : a + v = partCorner ω J := sub_add_cancel _ _
  refine ⟨a, haO, ?_⟩
  rw [hav]
  have hl1 := hp.l_pos
  have hle : torusMaxDist u (partCorner ω J) ≤ 2 * l - 1 := by
    rw [torusMaxDist_le_iff_coordDist]
    intro i
    have hui := mem_torIco.mp ((mem_partCell_iff ω J u).mp huJ i)
    have hlen := (cellLen_bounds hp (ω i).1 (J i)).2
    unfold coordDist partCorner
    have hmin := min_le_left (u i - endPt L m l (ω i) (J i)).val
      (L - (u i - endPt L m l (ω i) (J i)).val)
    omega
  omega

/-- Every site outside `snappedBoundary m l O v ω` lies within `< 2 * l` of `(O + v)ᶜ`. -/
lemma snappedBoundary_approx_out {d : Dim} {L m l : ℕ} [NeZero L]
    (hp : CellParams L m l) (h2l : 2 * l ≤ L) {O : Region d L} {v : Sites d L}
    {ω : PartDraw d L m l} {u : Sites d L} (hu : u ∉ snappedBoundary m l O v ω) :
    ∃ b, b ∉ O ∧ torusMaxDist u (b + v) < 2 * l := by
  have huc : u ∈ snappedBoundary m l Oᶜ v ω := by
    rw [← compl_snappedBoundary hp h2l]
    exact Finset.mem_compl.mpr hu
  obtain ⟨b, hbOc, hdist⟩ := snappedBoundary_approx_in hp huc
  exact ⟨b, Finset.mem_compl.mp hbOc, hdist⟩

/-- Lemma 8.1(a) in `ThickBoxes` form for both `I = snappedBoundary m l O v ω` and `Iᶜ`. -/
theorem snappedBoundary_thickBoxes {d : Dim} {L q m l h : ℕ} [NeZero L]
    (hp : CellParams L m l) (hqL : q ≤ L) (hqh : q ≤ 2 * h) (hlq : 8 * l ≤ q)
    {G : TorusGrid d L} (hG : IsTorusGrid h G)
    {O : Region d L} (hO : IsGridUnion G O) (v : Sites d L) (ω : PartDraw d L m l) :
    ThickBoxes d q (snappedBoundary m l O v ω) ∧
      ThickBoxes d q (snappedBoundary m l O v ω)ᶜ := by
  have hl1 := hp.l_pos
  have h2l_h : 2 * l ≤ h := by omega
  have h2l_L : 2 * l ≤ L := by omega
  have hq4L : q ≤ 4 * L := by omega
  have hQ : IsTorusGrid (h - (2 * l - 1)) (snapGrid hp (shiftGrid G v) ω) :=
    snapGrid_isTorusGrid hp h2l_h (shiftGrid_isTorusGrid hG v) ω
  have hthick : ∀ {U : Region d L}, IsGridUnion (snapGrid hp (shiftGrid G v) ω) U →
      ThickBoxes d q U := by
    intro U ⟨S, hS, hU_eq⟩
    refine thickBoxes_of_box_cover hq4L fun x hxU => ?_
    rw [hU_eq, Finset.mem_biUnion] at hxU
    obtain ⟨b, hbS, hxb⟩ := hxU
    refine ⟨gridBox (snapGrid hp (shiftGrid G v) ω) b, hxb, ?_, fun i => ?_⟩
    · intro y hy
      rw [hU_eq]
      exact Finset.mem_biUnion.mpr ⟨b, hbS, hy⟩
    · have hbi : b i ∈ snapGrid hp (shiftGrid G v) ω i := Fintype.mem_piFinset.mp (hS hbS) i
      have hstep : h - (2 * l - 1) ≤ (gridBox (snapGrid hp (shiftGrid G v) ω) b).side i :=
        (hQ i).le_planeStep hbi
      omega
  have hI_grid := snappedBoundary_isGridUnion hp h2l_h ω hG hO v
  exact ⟨hthick hI_grid, hthick (hI_grid.compl fun i => (hQ i).nonempty)⟩

/-! ### Joint law `section8Law`, expected volume, bond probability, and `SurfaceLaw` -/

/-- Joint probability law on `Region d L` of `I = snappedBoundary m l O (shiftSite τ) ω`,
with `τ` drawn from `shiftProdLaw hw` and `ω` drawn uniformly and independently from
`PartDraw d L m l`. -/
def section8Law {d : Dim} {L q : ℕ} [NeZero L] (m l : ℕ)
    {M : ℝ} {weights : Fin d.toNat → Fin q → ℝ} (hw : ShiftWeights d.toNat q M weights)
    (O : Region d L) : Law (Region d L) :=
  ((shiftProdLaw hw).prodUniform (PartDraw d L m l)).map
    (fun s => snappedBoundary m l O (shiftSite s.1) s.2)

/-- Complement law `E = Iᶜ` of `section8Law`. -/
def section8ComplLaw {d : Dim} {L q : ℕ} [NeZero L] (m l : ℕ)
    {M : ℝ} {weights : Fin d.toNat → Fin q → ℝ} (hw : ShiftWeights d.toNat q M weights)
    (O : Region d L) : Law (Region d L) :=
  (section8Law m l hw O).complRegion

/-- Exact distributional identity: the complement law for `O` equals `section8Law` for `Oᶜ`. -/
theorem section8ComplLaw_eq_compl {d : Dim} {L q m l : ℕ} [NeZero L]
    (hp : CellParams L m l) (h2l : 2 * l ≤ L)
    {M : ℝ} {weights : Fin d.toNat → Fin q → ℝ} (hw : ShiftWeights d.toNat q M weights)
    (O : Region d L) :
    section8ComplLaw m l hw O = section8Law m l hw Oᶜ := by
  unfold section8ComplLaw section8Law Law.complRegion Law.map
  simp only [Law.mk.injEq]
  funext I
  refine Finset.sum_congr rfl fun s _ => ?_
  have heq : (snappedBoundary m l O (shiftSite s.1) s.2 = Iᶜ) ↔
      ((snappedBoundary m l O (shiftSite s.1) s.2)ᶜ = I) :=
    ⟨fun h => by rw [h, compl_compl], fun h => by rw [← h, compl_compl]⟩
  simp only [heq, compl_snappedBoundary hp h2l]

/-- Stationarity of `PartDraw` gives exact mean cardinality `O.card` for every shift `v`. -/
lemma sum_partDraw_snappedBoundary_card {d : Dim} {L m l : ℕ} [NeZero L]
    (hp : CellParams L m l) (h2l : 2 * l ≤ L) (O : Region d L) (v : Sites d L) :
    ∑ ω : PartDraw d L m l, (snappedBoundary m l O v ω).card =
      O.card * Fintype.card (PartDraw d L m l) := by
  let U := shiftRegion O v
  have hU_card : U.card = O.card :=
    Finset.card_image_of_injective O (add_left_injective v)
  have hsnap_card : ∀ ω : PartDraw d L m l,
      (snapRegion m l ω U).card =
        ∑ J : CellIndex d m, if partCorner ω J ∈ U then (partCell ω J).card else 0 := by
    intro ω
    rw [snapRegion, ← Finset.sum_filter]
    exact Finset.card_biUnion fun J₁ _ J₂ _ hne =>
      partCell_pairwiseDisjoint hp h2l ω (Finset.mem_univ J₁) (Finset.mem_univ J₂) hne
  have hall_shifts : ∀ ω : PartDraw d L m l,
      ∑ z : Sites d L, (snapRegion m l (shiftPartDraw z ω) U).card =
        U.card * Fintype.card (Sites d L) := by
    intro ω
    simp_rw [hsnap_card, partCorner_shiftPartDraw, partCell_shiftPartDraw,
      Finset.card_image_of_injective _ (add_left_injective _)]
    rw [Finset.sum_comm]
    have htot : ∑ J : CellIndex d m, (partCell ω J).card = Fintype.card (Sites d L) := by
      rw [← Finset.card_biUnion (partCell_pairwiseDisjoint hp h2l ω),
        biUnion_partCell hp h2l ω, Finset.card_univ]
    rw [← htot, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    have he := Equiv.sum_comp (Equiv.addLeft (partCorner ω J))
      (fun x : Sites d L => if x ∈ U then (partCell ω J).card else 0)
    refine he.trans ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, smul_eq_mul]
  apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := Sites d L))
  calc Fintype.card (Sites d L) * ∑ ω : PartDraw d L m l, (snapRegion m l ω U).card
      = ∑ z : Sites d L, ∑ ω : PartDraw d L m l, (snapRegion m l (shiftPartDraw z ω) U).card := by
        simp_rw [Equiv.sum_comp (shiftPartDraw _) (fun ω => (snapRegion m l ω U).card),
          Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = ∑ _ω : PartDraw d L m l, U.card * Fintype.card (Sites d L) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ω _ => hall_shifts ω
    _ = O.card * Fintype.card (PartDraw d L m l) * Fintype.card (Sites d L) := by
        rw [hU_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        ring
    _ = Fintype.card (Sites d L) * (O.card * Fintype.card (PartDraw d L m l)) := by ring

/-- Exact expected volume `(section8Law m l hw O).mean (vol d R) = vol d R O`. -/
theorem section8Law_mean_vol {d : Dim} {L q m l : ℕ} [NeZero L]
    (hp : CellParams L m l) (h2l : 2 * l ≤ L) (R : ℝ)
    {M : ℝ} {weights : Fin d.toNat → Fin q → ℝ} (hw : ShiftWeights d.toNat q M weights)
    (O : Region d L) :
    (section8Law m l hw O).mean (vol d R) = vol d R O := by
  unfold section8Law
  rw [Law.mean_map, Law.mean_prodUniform]
  have hper_τ : ∀ τ : ShiftDraw d q,
      (∑ ω : PartDraw d L m l, vol d R (snappedBoundary m l O (shiftSite τ) ω)) /
        (Fintype.card (PartDraw d L m l) : ℝ) = vol d R O := by
    intro τ
    unfold vol
    rw [← Finset.sum_div, ← Nat.cast_sum,
      sum_partDraw_snappedBoundary_card hp h2l O (shiftSite τ), Nat.cast_mul]
    have hne : (Fintype.card (PartDraw d L m l) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
  simp_rw [hper_τ, Law.mean_const]

/-- Marginal uniform expectation of a single coordinate `j` on `PartDraw d L m l`. -/
private lemma partDraw_expect_coord {d : Dim} {L m l : ℕ} [NeZero L]
    (j : Fin d.toNat) (f : CoordDraw L m l → ℝ) :
    (∑ ω : PartDraw d L m l, f (ω j)) / (Fintype.card (PartDraw d L m l) : ℝ) =
      (∑ c : CoordDraw L m l, f c) / (Fintype.card (CoordDraw L m l) : ℝ) := by
  have hne_c : (Fintype.card (CoordDraw L m l) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let u : Fin d.toNat → CoordDraw L m l → ℝ :=
    fun _ _ => 1 / (Fintype.card (CoordDraw L m l) : ℝ)
  have hu : ShiftWeights d.toNat (Fintype.card (CoordDraw L m l)) 1
      (fun _ _ => 1 / (Fintype.card (CoordDraw L m l) : ℝ)) :=
    uniformShiftWeights_valid d.toNat Fintype.card_pos
  -- Direct product factorization over `Fin d.toNat → CoordDraw L m l`:
  let g : Fin d.toNat → CoordDraw L m l → ℝ := fun i c => if i = j then f c else 1
  have hprod : ∀ ω : PartDraw d L m l, f (ω j) = ∏ i : Fin d.toNat, g i (ω i) := by
    intro ω
    rw [← Finset.mul_prod_erase Finset.univ (fun i => g i (ω i)) (Finset.mem_univ j)]
    have her : ∏ i ∈ Finset.univ.erase j, g i (ω i) = 1 :=
      Finset.prod_eq_one fun i hi => by simp [g, (Finset.mem_erase.mp hi).1]
    simp [g, her]
  have hsum_eq : ∑ ω : PartDraw d L m l, f (ω j) =
      (∑ c : CoordDraw L m l, f c) *
        ((Fintype.card (CoordDraw L m l) : ℝ) ^ (d.toNat - 1)) := by
    simp_rw [hprod, ← Fintype.prod_sum]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => ∑ c : CoordDraw L m l, g i c)
      (Finset.mem_univ j)]
    have her : ∏ i ∈ Finset.univ.erase j, (∑ c : CoordDraw L m l, g i c) =
        (Fintype.card (CoordDraw L m l) : ℝ) ^ (d.toNat - 1) := by
      have hconst : ∀ i ∈ Finset.univ.erase j,
          (∑ c : CoordDraw L m l, g i c) = (Fintype.card (CoordDraw L m l) : ℝ) := by
        intro i hi
        simp [g, (Finset.mem_erase.mp hi).1]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_fin]
    rw [her]
    simp [g]
  have hcard_all : (Fintype.card (PartDraw d L m l) : ℝ) =
      (Fintype.card (CoordDraw L m l) : ℝ) *
        (Fintype.card (CoordDraw L m l) : ℝ) ^ (d.toNat - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← pow_succ',
      Nat.sub_add_cancel (by have := dim_two_le d; omega)]
  rw [hsum_eq, hcard_all, mul_div_mul_right _ _ (pow_ne_zero _ hne_c)]

/-- Bond-cutting probability bound `≤ 48 * M / (11 * q)` for `section8Law`. -/
theorem section8Law_bond_prob_le {d : Dim} {L q m l h : ℕ} [NeZero L]
    (hp : CellParams L m l) (hq : 0 < q) (hqL : q ≤ L) (hqh : q ≤ 2 * h) (hlq : 8 * l ≤ q)
    {G : TorusGrid d L} (hG : IsTorusGrid h G)
    {O : Region d L} (hO : IsGridUnion G O)
    {M : ℝ} {weights : Fin d.toNat → Fin q → ℝ} (hw : ShiftWeights d.toNat q M weights)
    (x : Sites d L) (j : Fin d.toNat) :
    (section8Law m l hw O).mean
      (fun I => if x ∈ I ↔ x + Pi.single j 1 ∈ I then 0 else 1) ≤
      (48 * M / 11) / (q : ℝ) := by
  have hl1 := hp.l_pos
  have h2l_h : 2 * l ≤ h := by omega
  have h2l_L : 2 * l ≤ L := by omega
  let y : ZMod L := x j + 1
  -- Pointwise decoupled upper bound in `(τ, ω)`:
  -- cutting `(x, x + e_j)` implies `y ∈ snapGrid hp (shiftGrid G (shiftSite τ)) ω j`,
  -- which implies `(∃ p ∈ G j, (y - (p + τ j)).val < 2 * l)` AND `y ∈ endSet L m l (ω j)`.
  let Eτ : Fin q → ℝ := fun k =>
    if ∃ p ∈ G j, (y - (p + (k.val : ZMod L))).val < 2 * l then 1 else 0
  let Eω : CoordDraw L m l → ℝ := fun c =>
    if y ∈ endSet L m l c then 1 else 0
  have hpt : ∀ τ : ShiftDraw d q, ∀ ω : PartDraw d L m l,
      (if x ∈ snappedBoundary m l O (shiftSite τ) ω ↔
          x + Pi.single j 1 ∈ snappedBoundary m l O (shiftSite τ) ω
       then (0 : ℝ) else 1) ≤ Eτ (τ j) * Eω (ω j) := by
    intro τ ω
    by_cases hiff : x ∈ snappedBoundary m l O (shiftSite τ) ω ↔
        x + Pi.single j 1 ∈ snappedBoundary m l O (shiftSite τ) ω
    · simp only [hiff, ↓reduceIte]
      have h1 : 0 ≤ Eτ (τ j) := by dsimp [Eτ]; split_ifs <;> norm_num
      have h2 : 0 ≤ Eω (ω j) := by dsimp [Eω]; split_ifs <;> norm_num
      exact mul_nonneg h1 h2
    · simp only [hiff, ↓reduceIte]
      let I := snappedBoundary m l O (shiftSite τ) ω
      have hx_cube : x ∈ cube 1 x := by
        rw [cube, Finset.mem_filter]
        exact ⟨Finset.mem_univ x, fun i => by simp⟩
      have hxj_pl : x j ∈ planes d I (cube 1 x) j :=
        Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx_cube, hiff⟩, rfl⟩
      have hQ : IsTorusGrid (h - (2 * l - 1)) (snapGrid hp (shiftGrid G (shiftSite τ)) ω) :=
        snapGrid_isTorusGrid hp h2l_h (shiftGrid_isTorusGrid hG (shiftSite τ)) ω
      have hI_grid := snappedBoundary_isGridUnion hp h2l_h ω hG hO (shiftSite τ)
      have hy_snap : y ∈ snapGrid hp (shiftGrid G (shiftSite τ)) ω j := by
        have hmem := planes_image_add_one_subset (fun i => (hQ i).nonempty) hI_grid 1 x j
          (Finset.mem_image_of_mem (· + 1) hxj_pl)
        exact (Finset.mem_inter.mp hmem).1
      obtain ⟨p_sh, hp_sh, hy_eq⟩ := Finset.mem_image.mp hy_snap
      obtain ⟨p, hpG, rfl⟩ := Finset.mem_image.mp hp_sh
      have hy_end : y ∈ endSet L m l (ω j) := by
        rw [← hy_eq]; exact snapNext_mem_endSet hp (ω j) _
      have hy_off : (y - (p + ((τ j).val : ZMod L))).val < 2 * l := by
        rw [← hy_eq]
        change (snapNext L m l hp (ω j) (p + ((τ j).val : ZMod L)) -
          (p + ((τ j).val : ZMod L))).val < 2 * l
        rw [snapNext_sub_val hp h2l_L]
        exact snapOffset_lt_two_l hp h2l_L (ω j) _
      have hEτ1 : Eτ (τ j) = 1 := by dsimp [Eτ]; exact ite_eq_left ⟨p, hpG, hy_off⟩
      have hEω1 : Eω (ω j) = 1 := by dsimp [Eω]; exact ite_eq_left hy_end
      rw [hEτ1, hEω1, mul_one]
  unfold section8Law
  rw [Law.mean_map]
  refine (((shiftProdLaw hw).prodUniform (PartDraw d L m l)).mean_le fun s _ =>
    hpt s.1 s.2).trans ?_
  rw [Law.mean_prodUniform]
  have hfact : ∀ τ : ShiftDraw d q,
      (∑ ω : PartDraw d L m l, Eτ (τ j) * Eω (ω j)) / (Fintype.card (PartDraw d L m l) : ℝ) =
        Eτ (τ j) * ((∑ c : CoordDraw L m l, Eω c) / (Fintype.card (CoordDraw L m l) : ℝ)) := by
    intro τ
    rw [← Finset.mul_sum, mul_div_assoc, partDraw_expect_coord j Eω]
  simp_rw [hfact]
  let P_end := (∑ c : CoordDraw L m l, Eω c) / (Fintype.card (CoordDraw L m l) : ℝ)
  have hPend_nn : 0 ≤ P_end := by
    dsimp [P_end, Eω]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)
  have hPend_le : P_end ≤ 8 / (11 * (l : ℝ)) := by
    dsimp [P_end, Eω]
    have hsum_boole : (∑ c : CoordDraw L m l, if y ∈ endSet L m l c then (1 : ℝ) else 0) =
        (((Finset.univ : Finset (CoordDraw L m l)).filter
          (fun c => y ∈ endSet L m l c)).card : ℝ) := by
      simp [Finset.sum_boole]
    rw [hsum_boole]
    exact prob_mem_endSet_le hp y
  have hmean_comm : (shiftProdLaw hw).mean (fun τ => Eτ (τ j) * P_end) =
      P_end * (shiftProdLaw hw).mean (fun τ => Eτ (τ j)) := by
    have : (fun τ : ShiftDraw d q => Eτ (τ j) * P_end) = (fun τ => P_end * Eτ (τ j)) :=
      funext fun _ => mul_comm _ _
    rw [this, Law.mean_scale]
  rw [hmean_comm, shiftProdLaw_mean_coord hw j Eτ]
  have hτ_le : ∑ k : Fin q, weights j k * Eτ k ≤ 6 * M * (l : ℝ) / (q : ℝ) :=
    shift_near_plane_prob_le hq hqL hl1 hqh hlq (hG j) (hw.nonneg j) (hw.le_bound j) y
  have hτ_nn : 0 ≤ ∑ k : Fin q, weights j k * Eτ k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hw.nonneg j k) (by dsimp [Eτ]; split_ifs <;> norm_num)
  have hM_nn : 0 ≤ 6 * M * (l : ℝ) / (q : ℝ) := hτ_nn.trans hτ_le
  have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc P_end * ∑ k : Fin q, weights j k * Eτ k
      ≤ (8 / (11 * (l : ℝ))) * (6 * M * (l : ℝ) / (q : ℝ)) :=
        mul_le_mul hPend_le hτ_le hτ_nn (by positivity)
    _ = (48 * M / 11) / (q : ℝ) := by field_simp; ring

/-- **Main Theorem (`SurfaceLaw` for the Section 8 random boundary):**
For both dimensions `d = .d2` and `d = .d3`, `section8Law m l hw O` satisfies
`WeakExchange.SurfaceLaw d R w A q O` whenever `max 4 (48 * M / 11) ≤ A` and
`10 * w * R + 6 * l ≤ q`. -/
theorem section8_surfaceLaw {d : Dim} {L q m l h : ℕ} [NeZero L] {R w M A : ℝ}
    (hp : CellParams L m l) (hq : 0 < q) (hqL : q ≤ L) (hqh : q ≤ 2 * h) (hlq : 8 * l ≤ q)
    (hcollar : 10 * w * R + 6 * (l : ℝ) ≤ (q : ℝ))
    {G : TorusGrid d L} (hG : IsTorusGrid h G)
    {O : Region d L} (hO : IsGridUnion G O)
    {weights : Fin d.toNat → Fin q → ℝ} (hw : ShiftWeights d.toNat q M weights)
    (hA4 : 4 ≤ A) (hAM : 48 * M / 11 ≤ A) :
    SurfaceLaw d R w A q O (section8Law m l hw O) := by
  have hl1 := hp.l_pos
  have h2l_h : 2 * l ≤ h := by omega
  have h2l_L : 2 * l ≤ L := by omega
  have hL2 : 2 ≤ L := by have := hp.three_le_L h2l_L; omega
  refine ⟨fun I hpos => ?_, fun x j => ?_⟩
  · unfold section8Law at hpos
    obtain ⟨⟨τ, ω⟩, _, rfl⟩ := (Law.weight_map_pos_iff _ _ I).mp hpos
    dsimp only
    obtain ⟨hI_tb, hIc_tb⟩ := snappedBoundary_thickBoxes hp hqL hqh hlq hG hO (shiftSite τ) ω
    refine ⟨hI_tb, hIc_tb, fun z j => ?_, fun z hz hne => ?_⟩
    · have hQ : IsTorusGrid (h - (2 * l - 1)) (snapGrid hp (shiftGrid G (shiftSite τ)) ω) :=
        snapGrid_isTorusGrid hp h2l_h (shiftGrid_isTorusGrid hG (shiftSite τ)) ω
      have hI_grid := snappedBoundary_isGridUnion hp h2l_h ω hG hO (shiftSite τ)
      have hcard_nat :
          (planes d (snappedBoundary m l O (shiftSite τ) ω) (cube q z) j).card ≤ 4 :=
        card_planes_le_of_gridUnion hQ (by omega) (by omega) hI_grid z j
      exact (Nat.cast_le.mpr hcard_nat).trans hA4
    · refine collar_localized_of_shift_approx hL2 hq (D := 2 * l) (by omega)
        (by push_cast; linarith)
        (fun i => by
          dsimp [shiftSite]
          rw [ZMod.val_natCast_of_lt ((τ i).isLt.trans_le hqL)]
          exact (τ i).isLt)
        (fun u hu => snappedBoundary_approx_in hp hu)
        (fun u hu => snappedBoundary_approx_out hp h2l_L hu)
        hz hne
  · refine (section8Law_bond_prob_le hp hq hqL hqh hlq hG hO hw x j).trans ?_
    exact div_le_div_of_nonneg_right hAM (Nat.cast_nonneg q)

/-- **Complement `SurfaceLaw`:** the exterior law `section8ComplLaw m l hw O`
(`= section8Law m l hw Oᶜ`) also satisfies `SurfaceLaw d R w A q O` (and for `Oᶜ`). -/
theorem section8_compl_surfaceLaw {d : Dim} {L q m l h : ℕ} [NeZero L] {R w M A : ℝ}
    (hp : CellParams L m l) (hq : 0 < q) (hqL : q ≤ L) (hqh : q ≤ 2 * h) (hlq : 8 * l ≤ q)
    (hcollar : 10 * w * R + 6 * (l : ℝ) ≤ (q : ℝ))
    {G : TorusGrid d L} (hG : IsTorusGrid h G)
    {O : Region d L} (hO : IsGridUnion G O)
    {weights : Fin d.toNat → Fin q → ℝ} (hw : ShiftWeights d.toNat q M weights)
    (hA4 : 4 ≤ A) (hAM : 48 * M / 11 ≤ A) :
    SurfaceLaw d R w A q O (section8ComplLaw m l hw O) ∧
      SurfaceLaw d R w A q Oᶜ (section8ComplLaw m l hw O) ∧
      SurfaceLaw d R w A q O (section8Law m l hw Oᶜ) := by
  have hmain := section8_surfaceLaw hp hq hqL hqh hlq hcollar hG hO hw hA4 hAM
  have hc1 := surfaceLaw_complRegion hmain
  have hc2 := surfaceLaw_complRegion_compl hmain
  have heq := section8ComplLaw_eq_compl hp (by have := hp.l_pos; omega) hw O
  exact ⟨hc1, hc2, heq ▸ hc1⟩

/-! ### Explicit instantiations: Section 4.4 quartic shift law, uniform shift law, and `q`-grid cube unions -/

/-- `SurfaceLaw` for the Section 4.4 quartic shift law `τ_i ~ t^2 (1 - t)^2`
and its complement with absolute surface constant `A = 10`. -/
theorem section8_quartic_surfaceLaw {d : Dim} {L q m l h : ℕ} [NeZero L] {R w : ℝ}
    (hp : CellParams L m l) (hqL : q ≤ L) (hqh : q ≤ 2 * h) (hlq : 8 * l ≤ q)
    (hcollar : 10 * w * R + 6 * (l : ℝ) ≤ (q : ℝ))
    {G : TorusGrid d L} (hG : IsTorusGrid h G)
    {O : Region d L} (hO : IsGridUnion G O) :
    let hw := quarticShiftWeights_valid d.toNat (by have := hp.l_pos; omega : 2 ≤ q)
    SurfaceLaw d R w 10 q O (section8Law m l hw O) ∧
      SurfaceLaw d R w 10 q O (section8ComplLaw m l hw O) ∧
      (section8Law m l hw O).mean (vol d R) = vol d R O := by
  have hl1 := hp.l_pos
  have hq2 : 2 ≤ q := by omega
  have hq0 : 0 < q := by omega
  have h2l_L : 2 * l ≤ L := by omega
  let hw := quarticShiftWeights_valid d.toNat hq2
  refine ⟨section8_surfaceLaw hp hq0 hqL hqh hlq hcollar hG hO hw
      (by norm_num) (by norm_num),
    (section8_compl_surfaceLaw hp hq0 hqL hqh hlq hcollar hG hO hw
      (by norm_num) (by norm_num)).1,
    section8Law_mean_vol hp h2l_L R hw O⟩

/-- `SurfaceLaw` for the uniform shift law on `[0, q)^d` and its complement
with absolute surface constant `A = 5`. -/
theorem section8_uniform_surfaceLaw {d : Dim} {L q m l h : ℕ} [NeZero L] {R w : ℝ}
    (hp : CellParams L m l) (hqL : q ≤ L) (hqh : q ≤ 2 * h) (hlq : 8 * l ≤ q)
    (hcollar : 10 * w * R + 6 * (l : ℝ) ≤ (q : ℝ))
    {G : TorusGrid d L} (hG : IsTorusGrid h G)
    {O : Region d L} (hO : IsGridUnion G O) :
    let hw := uniformShiftWeights_valid d.toNat (by have := hp.l_pos; omega : 0 < q)
    SurfaceLaw d R w 5 q O (section8Law m l hw O) ∧
      SurfaceLaw d R w 5 q O (section8ComplLaw m l hw O) ∧
      (section8Law m l hw O).mean (vol d R) = vol d R O := by
  have hl1 := hp.l_pos
  have hq0 : 0 < q := by omega
  have h2l_L : 2 * l ≤ L := by omega
  let hw := uniformShiftWeights_valid d.toNat hq0
  refine ⟨section8_surfaceLaw hp hq0 hqL hqh hlq hcollar hG hO hw
      (by norm_num) (by norm_num),
    (section8_compl_surfaceLaw hp hq0 hqL hqh hlq hcollar hG hO hw
      (by norm_num) (by norm_num)).1,
    section8Law_mean_vol hp h2l_L R hw O⟩

/-- The `q`-periodic plane grid corresponding to `WeakExchange.corners d L q`. -/
def cornerTorusGrid (d : Dim) (L q : ℕ) [NeZero L] : TorusGrid d L :=
  fun _ => Finset.univ.filter fun z : ZMod L => q ∣ z.val

lemma cornerTorusGrid_isTorusGrid (d : Dim) {L q : ℕ} [NeZero L] (hdvd : q ∣ L) :
    IsTorusGrid q (cornerTorusGrid d L q) := by
  have hq : 0 < q := pos_of_dvd_L hdvd
  have hqL : q ≤ L := Nat.le_of_dvd (NeZero.pos L) hdvd
  intro i
  refine ⟨⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simp⟩⟩, hqL, ?_⟩
  intro p₁ hp₁ p₂ hp₂ hne
  have hd : q ∣ (p₂ - p₁).val :=
    divides_difference hdvd (Finset.mem_filter.mp hp₂).2 (Finset.mem_filter.mp hp₁).2
  exact Nat.le_of_dvd (ZMod.val_pos.mpr (sub_ne_zero.mpr hne.symm)) hd

lemma cornerTorusGrid_planeStep (d : Dim) {L q : ℕ} [NeZero L] (hdvd : q ∣ L)
    (i : Fin d.toNat) {z : ZMod L} (hz : z ∈ cornerTorusGrid d L q i) :
    planeStep (cornerTorusGrid d L q i) z = q := by
  have hG := cornerTorusGrid_isTorusGrid d hdvd i
  have hq : 0 < q := pos_of_dvd_L hdvd
  have hqL : q ≤ L := Nat.le_of_dvd (NeZero.pos L) hdvd
  rcases hqL.eq_or_lt with rfl | hlt
  · exact le_antisymm (planeStep_le_L _ _) (hG.le_planeStep hz)
  · let w := z + (q : ZMod L)
    have hw_val : (w - z).val = q := by
      dsimp [w]; rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hlt]
    have hw_ne : w ≠ z := fun he => by rw [he, sub_self, ZMod.val_zero] at hw_val; omega
    have hw_mem : w ∈ cornerTorusGrid d L q i := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
      dsimp [w]
      rw [ZMod.val_add, ZMod.val_natCast_of_lt hlt]
      obtain ⟨k, hk⟩ := hdvd
      obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hz).2
      rw [ha, hk, show q * a + q = q * (a + 1) by ring, Nat.mul_mod_mul_left]
      exact ⟨(a + 1) % k, rfl⟩
    exact le_antisymm ((planeStep_le_sub hw_mem hw_ne).trans hw_val.le) (hG.le_planeStep hz)

lemma cornerTorusGrid_isGridUnion (d : Dim) {L q : ℕ} [NeZero L] (hdvd : q ∣ L)
    {S : Finset (Sites d L)} (hS : S ⊆ corners d L q) :
    IsGridUnion (cornerTorusGrid d L q) (S.biUnion (cube q)) := by
  have hcorners : gridCorners (cornerTorusGrid d L q) = corners d L q := by
    ext z; simp [gridCorners, cornerTorusGrid, corners, Fintype.mem_piFinset]
  refine ⟨S, hcorners ▸ hS, Finset.biUnion_congr rfl fun a ha => ?_⟩
  have haC : a ∈ gridCorners (cornerTorusGrid d L q) := hcorners ▸ hS ha
  ext x
  rw [cube, Finset.mem_filter, mem_gridBox_sites_iff]
  simp only [Finset.mem_univ, true_and, planeSeg, mem_torIco]
  refine forall_congr' fun i => ?_
  rw [cornerTorusGrid_planeStep d hdvd i (Fintype.mem_piFinset.mp haC i)]

/-- Direct `SurfaceLaw` specialization for any union `O = S.biUnion (cube q)` of `q`-grid
cubes (`S ⊆ corners d L q`, `q ∣ L`) and its complement, as used in Sections 4.4, 5, and 6. -/
theorem cornerCubeUnion_surfaceLaw {d : Dim} {L q m l : ℕ} [NeZero L] {R w M A : ℝ}
    (hp : CellParams L m l) (hdvd : q ∣ L) (hlq : 8 * l ≤ q)
    (hcollar : 10 * w * R + 6 * (l : ℝ) ≤ (q : ℝ))
    {S : Finset (Sites d L)} (hS : S ⊆ corners d L q)
    {weights : Fin d.toNat → Fin q → ℝ} (hw : ShiftWeights d.toNat q M weights)
    (hA4 : 4 ≤ A) (hAM : 48 * M / 11 ≤ A) :
    let O := S.biUnion (cube q)
    SurfaceLaw d R w A q O (section8Law m l hw O) ∧
      SurfaceLaw d R w A q O (section8ComplLaw m l hw O) ∧
      SurfaceLaw d R w A q O (section8Law m l hw Oᶜ) ∧
      (section8Law m l hw O).mean (vol d R) = vol d R O := by
  have hq : 0 < q := pos_of_dvd_L hdvd
  have hqL : q ≤ L := Nat.le_of_dvd (NeZero.pos L) hdvd
  have h2l_L : 2 * l ≤ L := by have := hp.l_pos; omega
  have hG := cornerTorusGrid_isTorusGrid d hdvd
  have hO := cornerTorusGrid_isGridUnion d hdvd hS
  have hqh : q ≤ 2 * q := by omega
  refine ⟨section8_surfaceLaw hp hq hqL hqh hlq hcollar hG hO hw hA4 hAM,
    (section8_compl_surfaceLaw hp hq hqL hqh hlq hcollar hG hO hw hA4 hAM).1,
    (section8_compl_surfaceLaw hp hq hqL hqh hlq hcollar hG hO hw hA4 hAM).2.2,
    section8Law_mean_vol hp h2l_L R hw _⟩

/-- Direct Section 4.4 / Section 5 specialization: `SurfaceLaw` with `A = 10` for any
union `O = S.biUnion (cube q)` of `q`-grid cubes (`S ⊆ corners d L q`, `q ∣ L`) and its
complement under the quartic shift law `τ_i ~ t^2 (1 - t)^2`. -/
theorem cornerCubeUnion_quartic_surfaceLaw {d : Dim} {L q m l : ℕ} [NeZero L] {R w : ℝ}
    (hp : CellParams L m l) (hdvd : q ∣ L) (hlq : 8 * l ≤ q)
    (hcollar : 10 * w * R + 6 * (l : ℝ) ≤ (q : ℝ))
    {S : Finset (Sites d L)} (hS : S ⊆ corners d L q) :
    let O := S.biUnion (cube q)
    let hw := quarticShiftWeights_valid d.toNat (by have := hp.l_pos; omega : 2 ≤ q)
    SurfaceLaw d R w 10 q O (section8Law m l hw O) ∧
      SurfaceLaw d R w 10 q O (section8ComplLaw m l hw O) ∧
      SurfaceLaw d R w 10 q O (section8Law m l hw Oᶜ) ∧
      (section8Law m l hw O).mean (vol d R) = vol d R O :=
  cornerCubeUnion_surfaceLaw hp hdvd hlq hcollar hS
    (quarticShiftWeights_valid d.toNat (by have := hp.l_pos; omega))
    (by norm_num) (by norm_num)

/-- Expected rescaled volume of the complement law `section8ComplLaw m l hw O` equals `vol d R Oᶜ`. -/
theorem section8ComplLaw_mean_vol {d : Dim} {L q m l : ℕ} [NeZero L]
    (hp : CellParams L m l) (h2l : 2 * l ≤ L) (R : ℝ)
    {M : ℝ} {weights : Fin d.toNat → Fin q → ℝ} (hw : ShiftWeights d.toNat q M weights)
    (O : Region d L) :
    (section8ComplLaw m l hw O).mean (vol d R) = vol d R Oᶜ := by
  rw [section8ComplLaw_eq_compl hp h2l hw O]
  exact section8Law_mean_vol hp h2l R hw Oᶜ

/-- Packaged Section 8 `SurfaceLaw` existence for large `L` (`2 * q ≤ L`, `q ∣ L`, `16 ≤ q`)
under the `OneBodyLaw` scale regime `1000 * w * R ≤ q`, producing both the interior law `π`
and complement law `π.complRegion` with surface constant `A = 10` and exact expected volumes. -/
theorem exists_section8_surfaceLaw_large_L {d : Dim} {L q : ℕ} [NeZero L] {R w : ℝ}
    (hq16 : 16 ≤ q) (h2qL : 2 * q ≤ L) (hdvd : q ∣ L)
    (hwRq : 1000 * w * R ≤ (q : ℝ))
    {S : Finset (Sites d L)} (hS : S ⊆ corners d L q) :
    let O := S.biUnion (cube q)
    ∃ π : Law (Region d L),
      SurfaceLaw d R w 10 q O π ∧
      SurfaceLaw d R w 10 q O π.complRegion ∧
      SurfaceLaw d R w 10 q Oᶜ π.complRegion ∧
      π.mean (vol d R) = vol d R O ∧
      π.complRegion.mean (vol d R) = vol d R Oᶜ := by
  let l := q / 16
  have hl1 : 1 ≤ l := by omega
  have h16l : 16 * l ≤ q := Nat.mul_div_le q 16
  have hlq : 8 * l ≤ q := by omega
  have h17l : 17 * l ≤ L := by omega
  have h2l_L : 2 * l ≤ L := by omega
  obtain ⟨m, hp⟩ := exists_cellParams hl1 h17l
  have hcollar : 10 * w * R + 6 * (l : ℝ) ≤ (q : ℝ) := by
    have hw1 : 10 * w * R = 10 * (w * R) := by ring
    have hw2 : 1000 * w * R = 1000 * (w * R) := by ring
    have h16r : 16 * (l : ℝ) ≤ (q : ℝ) := by exact_mod_cast h16l
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    linarith
  let hw := quarticShiftWeights_valid d.toNat (by omega : 2 ≤ q)
  let O := S.biUnion (cube q)
  obtain ⟨h1, h2, _, hvol⟩ :=
    cornerCubeUnion_quartic_surfaceLaw (R := R) (w := w) hp hdvd hlq hcollar hS
  refine ⟨section8Law m l hw O, h1, h2, surfaceLaw_complRegion_compl h1, hvol, ?_⟩
  exact section8ComplLaw_mean_vol hp h2l_L R hw O

end CellSurface
end WeakExchange
