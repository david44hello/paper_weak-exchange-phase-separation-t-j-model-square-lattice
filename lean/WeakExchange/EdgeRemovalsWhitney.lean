-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.EdgeRemovalsBoxes
import Mathlib

/-!
# Whitney octree box decomposition inside `I`

Decomposes any region `I` given as a disjoint union of rectangular torus boxes of
side at least `2^{k₀}` into pairwise disjoint sub-boxes `W ⊆ I` of aspect ratio at
most `2`:
- stopped Whitney boxes `(m, W)` at depths `0 ≤ m ≤ k₀ - k_min` on which `4 - v` is
  comparable to `2^{-m}`, whose `2^{-4m}`-weighted sum is bounded by `O(|{x ∈ I : v < 4}| + #S)`,
- and unstopped bottom boxes at scale `2^{k_min}` lying in the thin remainder layer
  near `v = 4` (or outside `v ≤ 4`).

Taking `k_min = 0` yields the box decomposition of Lemma 14.1; taking `2^{k_min} ≍ 4 s_*`
yields the box decomposition of Equation (15.1) in Section 15.3.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface
open scoped BigOperators

/-! ### Rectangular boxes on the torus -/

/-- A half-open rectangular box `corner + ∏_j [0, side j)` on `Site D L`. -/
structure TorBox (D L : ℕ) where
  corner : Site D L
  side : Fin D → ℕ
  deriving DecidableEq

namespace TorBox

section Basic

variable {D L : ℕ}

/-- Finite set of torus sites belonging to `B`. -/
def sites (B : TorBox D L) : Finset (Site D L) :=
  (boxIdx B.side).image (boxPt B.corner)

lemma card_sites (B : TorBox D L) (hL : ∀ j, B.side j ≤ L) :
    B.sites.card = ∏ j : Fin D, B.side j := by
  rw [sites, Finset.card_image_of_injOn (Exclusion.boxPt_injOn B.corner hL),
    boxIdx, Fintype.card_piFinset]
  simp

lemma sites_nonempty (B : TorBox D L) (hpos : ∀ j, 1 ≤ B.side j) :
    B.sites.Nonempty := by
  refine ⟨boxPt B.corner (fun _ => 0), Finset.mem_image.mpr ⟨fun _ => 0, ?_, rfl⟩⟩
  rw [Exclusion.mem_boxIdx]
  exact fun j => hpos j

lemma torusMaxDist_le [NeZero L] (B : TorBox D L) {M : ℕ} (hM : ∀ j, B.side j ≤ M)
    {x y : Site D L} (hx : x ∈ B.sites) (hy : y ∈ B.sites) :
    torusMaxDist x y ≤ M := by
  rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
  rw [Exclusion.mem_boxIdx] at hv hw
  rw [torusMaxDist_eq_sup_removal]
  refine Finset.sup_le fun j _ => ?_
  have hdiff : boxPt B.corner v j - boxPt B.corner w j =
      (((v j : ℤ) - (w j : ℤ) : ℤ) : ZMod L) := by
    simp [boxPt]
  rw [hdiff]
  refine (zmodNorm_intCast_le _).trans ?_
  have hvj := (hv j).trans_le (hM j)
  have hwj := (hw j).trans_le (hM j)
  omega

lemma sites_of_const_eq_cube [NeZero L] {q : ℕ} (hq : q ≤ L) (a : Site D L) :
    (TorBox.mk a (fun _ => q)).sites = cube q a := by
  ext y
  simp only [sites, Finset.mem_image, Exclusion.mem_boxIdx, cube, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hv, rfl⟩ j
    have hsub : boxPt a v j - a j = (v j : ZMod L) := by simp [boxPt]
    rw [hsub, ZMod.val_natCast_of_lt ((hv j).trans_le hq)]
    exact hv j
  · intro hy
    refine ⟨fun j => (y j - a j).val, hy, ?_⟩
    funext j
    simp [boxPt]

end Basic

/-! ### Initial tiling of a large box into sub-boxes with sides in `[s₀, 2 s₀]` -/

section Tile

def tileStart (s₀ r : ℕ) : ℕ := r * s₀

def tileLen (s₀ m r : ℕ) : ℕ :=
  if r + 1 < m / s₀ then s₀ else m - r * s₀

def tileIdx (s₀ m t : ℕ) : ℕ :=
  min (t / s₀) (m / s₀ - 1)

lemma tileLen_bounds {s₀ m r : ℕ} (hs₀ : 1 ≤ s₀) (_hm : s₀ ≤ m) (hr : r < m / s₀) :
    s₀ ≤ tileLen s₀ m r ∧ tileLen s₀ m r ≤ 2 * s₀ := by
  unfold tileLen
  by_cases hlt : r + 1 < m / s₀
  · rw [ite_eq_left hlt]
    omega
  · rw [ite_eq_right hlt]
    have heq : r + 1 = m / s₀ := by omega
    have hdiv := Nat.div_add_mod m s₀
    have hmod := Nat.mod_lt m hs₀
    have hmul : s₀ * (m / s₀) = r * s₀ + s₀ := by
      rw [← heq]; ring
    omega

lemma tileIdx_lt {s₀ m : ℕ} (hs₀ : 1 ≤ s₀) (hm : s₀ ≤ m) (t : ℕ) :
    tileIdx s₀ m t < m / s₀ := by
  have hq : 1 ≤ m / s₀ := Nat.div_pos hm hs₀
  unfold tileIdx
  exact (min_le_right _ _).trans_lt (by omega)

lemma tileIdx_range {s₀ m t : ℕ} (hs₀ : 1 ≤ s₀) (hm : s₀ ≤ m) (ht : t < m) :
    tileStart s₀ (tileIdx s₀ m t) ≤ t ∧
      t < tileStart s₀ (tileIdx s₀ m t) + tileLen s₀ m (tileIdx s₀ m t) := by
  have hq : 1 ≤ m / s₀ := Nat.div_pos hm hs₀
  unfold tileStart tileLen tileIdx
  by_cases hlt : t / s₀ < m / s₀ - 1
  · have hmin : min (t / s₀) (m / s₀ - 1) = t / s₀ := min_eq_left hlt.le
    rw [hmin, ite_eq_left (by omega)]
    have hdiv := Nat.div_add_mod t s₀
    have hmod := Nat.mod_lt t hs₀
    have hmul : (t / s₀) * s₀ = s₀ * (t / s₀) := mul_comm _ _
    omega
  · have hmin : min (t / s₀) (m / s₀ - 1) = m / s₀ - 1 := min_eq_right (by omega)
    rw [hmin, ite_eq_right (by omega)]
    have hle1 : (m / s₀ - 1) * s₀ ≤ (t / s₀) * s₀ := Nat.mul_le_mul_right s₀ (by omega)
    have hle2 : (t / s₀) * s₀ ≤ t := Nat.div_mul_le_self t s₀
    omega

lemma tileIdx_unique {s₀ m r t : ℕ} (hs₀ : 1 ≤ s₀) (_hm : s₀ ≤ m)
    (hr : r < m / s₀) (h1 : tileStart s₀ r ≤ t) (h2 : t < tileStart s₀ r + tileLen s₀ m r) :
    r = tileIdx s₀ m t := by
  unfold tileStart at h1
  unfold tileStart tileLen at h2
  unfold tileIdx
  by_cases hlt : r + 1 < m / s₀
  · rw [ite_eq_left hlt] at h2
    have hdiv_ge : r ≤ t / s₀ := (Nat.le_div_iff_mul_le hs₀).mpr h1
    have hdiv_lt : t / s₀ < r + 1 := (Nat.div_lt_iff_lt_mul hs₀).mpr (by linarith)
    have hdiv_eq : t / s₀ = r := by omega
    rw [hdiv_eq, min_eq_left (by omega)]
  · have hr_eq : r = m / s₀ - 1 := by omega
    have hdiv_ge : r ≤ t / s₀ := (Nat.le_div_iff_mul_le hs₀).mpr h1
    rw [hr_eq] at hdiv_ge ⊢
    exact (min_eq_right hdiv_ge).symm

/-- Grid of tile indices inside `B`. -/
def tileGrid {D L : ℕ} (s₀ : ℕ) (B : TorBox D L) : Finset (Fin D → ℕ) :=
  Fintype.piFinset fun j : Fin D => Finset.range (B.side j / s₀)

/-- Sub-box at tile index `r`. -/
def subTile {D L : ℕ} (s₀ : ℕ) (B : TorBox D L) (r : Fin D → ℕ) : TorBox D L where
  corner := fun j => B.corner j + ((tileStart s₀ (r j) : ℕ) : ZMod L)
  side := fun j => tileLen s₀ (B.side j) (r j)

lemma subTile_side_bounds {D L : ℕ} {s₀ : ℕ} (hs₀ : 1 ≤ s₀) {B : TorBox D L}
    (hB : ∀ j, s₀ ≤ B.side j) (hBL : ∀ j, B.side j ≤ L)
    {r : Fin D → ℕ} (hr : r ∈ tileGrid s₀ B) (j : Fin D) :
    s₀ ≤ (subTile s₀ B r).side j ∧
      (subTile s₀ B r).side j ≤ 2 * s₀ ∧
      (subTile s₀ B r).side j ≤ L := by
  have hrj : r j < B.side j / s₀ := Finset.mem_range.mp (Fintype.mem_piFinset.mp hr j)
  obtain ⟨h1, h2⟩ := tileLen_bounds hs₀ (hB j) hrj
  refine ⟨h1, h2, ?_⟩
  dsimp only [subTile, tileLen]
  split_ifs
  · exact (hB j).trans (hBL j)
  · exact (Nat.sub_le _ _).trans (hBL j)

lemma subTile_disjoint {D L : ℕ} {s₀ : ℕ} (hs₀ : 1 ≤ s₀) {B : TorBox D L}
    (hB : ∀ j, s₀ ≤ B.side j) (hBL : ∀ j, B.side j ≤ L)
    {r₁ r₂ : Fin D → ℕ} (hr₁ : r₁ ∈ tileGrid s₀ B) (hr₂ : r₂ ∈ tileGrid s₀ B)
    (hne : r₁ ≠ r₂) :
    Disjoint (subTile s₀ B r₁).sites (subTile s₀ B r₂).sites := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases Finset.mem_image.mp hx₁ with ⟨u₁, hu₁, he₁⟩
  rcases Finset.mem_image.mp hx₂ with ⟨u₂, hu₂, he₂⟩
  rw [Exclusion.mem_boxIdx] at hu₁ hu₂
  let v₁ : Fin D → ℕ := fun j => tileStart s₀ (r₁ j) + u₁ j
  let v₂ : Fin D → ℕ := fun j => tileStart s₀ (r₂ j) + u₂ j
  have hv₁ : v₁ ∈ boxIdx B.side := by
    rw [Exclusion.mem_boxIdx]
    intro j
    have hrj : r₁ j < B.side j / s₀ := Finset.mem_range.mp (Fintype.mem_piFinset.mp hr₁ j)
    have hu := hu₁ j
    dsimp only [v₁, subTile, tileStart, tileLen] at hu ⊢
    by_cases hlt : r₁ j + 1 < B.side j / s₀
    · rw [ite_eq_left hlt] at hu
      have hmul : (r₁ j + 1) * s₀ ≤ (B.side j / s₀) * s₀ := Nat.mul_le_mul_right s₀ hlt.le
      have hdiv := Nat.div_mul_le_self (B.side j) s₀
      linarith
    · rw [ite_eq_right hlt] at hu
      have hle : r₁ j * s₀ ≤ (B.side j / s₀) * s₀ := Nat.mul_le_mul_right s₀ hrj.le
      have hdiv := Nat.div_mul_le_self (B.side j) s₀
      omega
  have hv₂ : v₂ ∈ boxIdx B.side := by
    rw [Exclusion.mem_boxIdx]
    intro j
    have hrj : r₂ j < B.side j / s₀ := Finset.mem_range.mp (Fintype.mem_piFinset.mp hr₂ j)
    have hu := hu₂ j
    dsimp only [v₂, subTile, tileStart, tileLen] at hu ⊢
    by_cases hlt : r₂ j + 1 < B.side j / s₀
    · rw [ite_eq_left hlt] at hu
      have hmul : (r₂ j + 1) * s₀ ≤ (B.side j / s₀) * s₀ := Nat.mul_le_mul_right s₀ hlt.le
      have hdiv := Nat.div_mul_le_self (B.side j) s₀
      linarith
    · rw [ite_eq_right hlt] at hu
      have hle : r₂ j * s₀ ≤ (B.side j / s₀) * s₀ := Nat.mul_le_mul_right s₀ hrj.le
      have hdiv := Nat.div_mul_le_self (B.side j) s₀
      omega
  have hpt_eq : boxPt B.corner v₁ = boxPt B.corner v₂ := by
    calc boxPt B.corner v₁ = boxPt (subTile s₀ B r₁).corner u₁ := by
          funext j; simp [boxPt, subTile, v₁, add_assoc]
      _ = x := he₁
      _ = boxPt (subTile s₀ B r₂).corner u₂ := he₂.symm
      _ = boxPt B.corner v₂ := by
          funext j; simp [boxPt, subTile, v₂, add_assoc]
  have hv_eq : v₁ = v₂ := Exclusion.boxPt_injOn B.corner hBL hv₁ hv₂ hpt_eq
  apply hne
  funext j
  have hr₁j : r₁ j < B.side j / s₀ := Finset.mem_range.mp (Fintype.mem_piFinset.mp hr₁ j)
  have hr₂j : r₂ j < B.side j / s₀ := Finset.mem_range.mp (Fintype.mem_piFinset.mp hr₂ j)
  have hj_eq : tileStart s₀ (r₁ j) + u₁ j = tileStart s₀ (r₂ j) + u₂ j := congrFun hv_eq j
  have hu1' : u₁ j < tileLen s₀ (B.side j) (r₁ j) := hu₁ j
  have hu2' : u₂ j < tileLen s₀ (B.side j) (r₂ j) := hu₂ j
  have h1 := tileIdx_unique hs₀ (hB j) hr₁j (Nat.le_add_right _ _)
    (Nat.add_lt_add_left hu1' _)
  have h2 := tileIdx_unique hs₀ (hB j) hr₂j (Nat.le_add_right _ _)
    (Nat.add_lt_add_left hu2' _)
  rw [h1, hj_eq, ← h2]

lemma biUnion_subTile {D L : ℕ} {s₀ : ℕ} (hs₀ : 1 ≤ s₀) {B : TorBox D L}
    (hB : ∀ j, s₀ ≤ B.side j) :
    (tileGrid s₀ B).biUnion (fun r => (subTile s₀ B r).sites) = B.sites := by
  ext x
  simp only [Finset.mem_biUnion, sites, Finset.mem_image]
  constructor
  · rintro ⟨r, hr, u, hu, rfl⟩
    rw [Exclusion.mem_boxIdx] at hu
    refine ⟨fun j => tileStart s₀ (r j) + u j, ?_, ?_⟩
    · rw [Exclusion.mem_boxIdx]
      intro j
      have hrj : r j < B.side j / s₀ := Finset.mem_range.mp (Fintype.mem_piFinset.mp hr j)
      have huj := hu j
      dsimp only [subTile, tileStart, tileLen] at huj ⊢
      by_cases hlt : r j + 1 < B.side j / s₀
      · rw [ite_eq_left hlt] at huj
        have hmul : (r j + 1) * s₀ ≤ (B.side j / s₀) * s₀ := Nat.mul_le_mul_right s₀ hlt.le
        have hdiv := Nat.div_mul_le_self (B.side j) s₀
        linarith
      · rw [ite_eq_right hlt] at huj
        have hle : r j * s₀ ≤ (B.side j / s₀) * s₀ := Nat.mul_le_mul_right s₀ hrj.le
        have hdiv := Nat.div_mul_le_self (B.side j) s₀
        omega
    · funext j; simp [boxPt, subTile, add_assoc]
  · rintro ⟨v, hv, rfl⟩
    rw [Exclusion.mem_boxIdx] at hv
    let r : Fin D → ℕ := fun j => tileIdx s₀ (B.side j) (v j)
    let u : Fin D → ℕ := fun j => v j - tileStart s₀ (r j)
    refine ⟨r, ?_, u, ?_, ?_⟩
    · refine Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr ?_
      exact tileIdx_lt hs₀ (hB j) (v j)
    · rw [Exclusion.mem_boxIdx]
      intro j
      obtain ⟨h1, h2⟩ := tileIdx_range hs₀ (hB j) (hv j)
      dsimp only [u, r, subTile]
      omega
    · funext j
      obtain ⟨h1, _⟩ := tileIdx_range hs₀ (hB j) (hv j)
      dsimp only [boxPt, subTile, u, r]
      rw [Nat.cast_sub h1]
      ring

/-- Tile `B` into a `Finset` of `TorBox`es with sides in `[s₀, 2 s₀]`. -/
def tile {D L : ℕ} (s₀ : ℕ) (B : TorBox D L) : Finset (TorBox D L) :=
  (tileGrid s₀ B).image (subTile s₀ B)

lemma tile_injOn {D L : ℕ} {s₀ : ℕ} (hs₀ : 1 ≤ s₀) {B : TorBox D L}
    (hB : ∀ j, s₀ ≤ B.side j) (hBL : ∀ j, B.side j ≤ L) :
    Set.InjOn (subTile s₀ B) (tileGrid s₀ B : Set (Fin D → ℕ)) := by
  intro r₁ hr₁ r₂ hr₂ heq
  by_contra hne
  have hdisj := subTile_disjoint hs₀ hB hBL hr₁ hr₂ hne
  rw [heq, Finset.disjoint_self_iff_empty] at hdisj
  have hne_sites : (subTile s₀ B r₂).sites.Nonempty :=
    sites_nonempty _ fun j => hs₀.trans (subTile_side_bounds hs₀ hB hBL hr₂ j).1
  exact hne_sites.ne_empty hdisj

lemma tile_pairwiseDisjoint {D L : ℕ} {s₀ : ℕ} (hs₀ : 1 ≤ s₀) {B : TorBox D L}
    (hB : ∀ j, s₀ ≤ B.side j) (hBL : ∀ j, B.side j ≤ L) :
    (tile s₀ B : Set (TorBox D L)).PairwiseDisjoint sites := by
  intro W₁ hW₁ W₂ hW₂ hne
  rcases Finset.mem_image.mp hW₁ with ⟨r₁, hr₁, rfl⟩
  rcases Finset.mem_image.mp hW₂ with ⟨r₂, hr₂, rfl⟩
  exact subTile_disjoint hs₀ hB hBL hr₁ hr₂ (fun h => hne (congrArg _ h))

lemma tile_biUnion {D L : ℕ} {s₀ : ℕ} (hs₀ : 1 ≤ s₀) {B : TorBox D L}
    (hB : ∀ j, s₀ ≤ B.side j) :
    (tile s₀ B).biUnion sites = B.sites := by
  rw [tile, Finset.image_biUnion]
  exact biUnion_subTile hs₀ hB

lemma tile_side_bounds {D L : ℕ} {s₀ : ℕ} (hs₀ : 1 ≤ s₀) {B : TorBox D L}
    (hB : ∀ j, s₀ ≤ B.side j) (hBL : ∀ j, B.side j ≤ L)
    {W : TorBox D L} (hW : W ∈ tile s₀ B) (j : Fin D) :
    s₀ ≤ W.side j ∧ W.side j ≤ 2 * s₀ ∧ W.side j ≤ L := by
  rcases Finset.mem_image.mp hW with ⟨r, hr, rfl⟩
  exact subTile_side_bounds hs₀ hB hBL hr j

end Tile

/-! ### Octree child bisection preserving `[2^k, 2^{k+1}]` -/

section Child

/-- Child sub-box indexed by `ε : Fin D → Bool`. -/
def child {D L : ℕ} (W : TorBox D L) (ε : Fin D → Bool) : TorBox D L where
  corner := fun j => W.corner j + ((if ε j then W.side j / 2 else 0 : ℕ) : ZMod L)
  side := fun j => if ε j then W.side j - W.side j / 2 else W.side j / 2

lemma child_side_bounds {D L k : ℕ} {W : TorBox D L}
    (hlo : ∀ j, 2 ^ (k + 1) ≤ W.side j) (hhi : ∀ j, W.side j ≤ 2 ^ (k + 2))
    (hL : ∀ j, W.side j ≤ L) (ε : Fin D → Bool) (j : Fin D) :
    2 ^ k ≤ (W.child ε).side j ∧ (W.child ε).side j ≤ 2 ^ (k + 1) ∧ (W.child ε).side j ≤ L := by
  have h1 := hlo j
  have h2 := hhi j
  have h3 := hL j
  have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hp2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
  dsimp only [child]
  by_cases hε : ε j <;> simp [hε] <;> omega

lemma child_disjoint {D L : ℕ} {W : TorBox D L} (hL : ∀ j, W.side j ≤ L)
    {ε₁ ε₂ : Fin D → Bool} (hne : ε₁ ≠ ε₂) :
    Disjoint (W.child ε₁).sites (W.child ε₂).sites := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases Finset.mem_image.mp hx₁ with ⟨u₁, hu₁, he₁⟩
  rcases Finset.mem_image.mp hx₂ with ⟨u₂, hu₂, he₂⟩
  rw [Exclusion.mem_boxIdx] at hu₁ hu₂
  let v₁ : Fin D → ℕ := fun j => (if ε₁ j then W.side j / 2 else 0) + u₁ j
  let v₂ : Fin D → ℕ := fun j => (if ε₂ j then W.side j / 2 else 0) + u₂ j
  have hv₁ : v₁ ∈ boxIdx W.side := by
    rw [Exclusion.mem_boxIdx]; intro j
    have h := hu₁ j; dsimp only [v₁, child] at h ⊢
    by_cases hε : ε₁ j <;> simp [hε] at h ⊢ <;> omega
  have hv₂ : v₂ ∈ boxIdx W.side := by
    rw [Exclusion.mem_boxIdx]; intro j
    have h := hu₂ j; dsimp only [v₂, child] at h ⊢
    by_cases hε : ε₂ j <;> simp [hε] at h ⊢ <;> omega
  have hpt : boxPt W.corner v₁ = boxPt W.corner v₂ := by
    calc boxPt W.corner v₁ = boxPt (W.child ε₁).corner u₁ := by
          funext j; simp [boxPt, child, v₁, add_assoc]
      _ = x := he₁
      _ = boxPt (W.child ε₂).corner u₂ := he₂.symm
      _ = boxPt W.corner v₂ := by
          funext j; simp [boxPt, child, v₂, add_assoc]
  have hv_eq : v₁ = v₂ := Exclusion.boxPt_injOn W.corner hL hv₁ hv₂ hpt
  apply hne
  funext j
  have hj_eq : v₁ j = v₂ j := congrFun hv_eq j
  have h1 := hu₁ j
  have h2 := hu₂ j
  dsimp only [v₁, v₂, child] at hj_eq h1 h2
  by_cases hb1 : ε₁ j <;> by_cases hb2 : ε₂ j <;> simp [hb1, hb2] at hj_eq h1 h2 ⊢ <;> omega

lemma biUnion_child {D L : ℕ} (W : TorBox D L) :
    (Finset.univ : Finset (Fin D → Bool)).biUnion (fun ε => (W.child ε).sites) = W.sites := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, sites, Finset.mem_image]
  constructor
  · rintro ⟨ε, u, hu, rfl⟩
    rw [Exclusion.mem_boxIdx] at hu
    refine ⟨fun j => (if ε j then W.side j / 2 else 0) + u j, ?_, ?_⟩
    · rw [Exclusion.mem_boxIdx]; intro j
      have h := hu j; dsimp only [child] at h
      by_cases hε : ε j <;> simp [hε] at h ⊢ <;> omega
    · funext j; simp [boxPt, child, add_assoc]
  · rintro ⟨v, hv, rfl⟩
    rw [Exclusion.mem_boxIdx] at hv
    let ε : Fin D → Bool := fun j => decide (W.side j / 2 ≤ v j)
    let u : Fin D → ℕ := fun j => v j - (if ε j then W.side j / 2 else 0)
    refine ⟨ε, u, ?_, ?_⟩
    · rw [Exclusion.mem_boxIdx]; intro j
      have hvj := hv j
      dsimp only [u, ε, child]
      by_cases hle : W.side j / 2 ≤ v j <;> simp [hle] <;> omega
    · funext j
      dsimp only [boxPt, child, u, ε]
      by_cases hle : W.side j / 2 ≤ v j
      · simp [hle, Nat.cast_sub hle]
      · simp [hle]

end Child

end TorBox

/-! ### Disjoint box decompositions and lost-site comparability -/

/-- A region `I ⊆ Sites d L` expressed as a pairwise disjoint union of rectangular torus boxes
with all side lengths in `[q₀, L]`. -/
structure BoxDecomposition (d : Dim) (L : ℕ) [NeZero L]
    (q₀ : ℕ) (I : Finset (Sites d L)) where
  boxes : Finset (TorBox d.toNat L)
  side_ge : ∀ B ∈ boxes, ∀ j, q₀ ≤ B.side j
  side_le : ∀ B ∈ boxes, ∀ j, B.side j ≤ L
  pairwiseDisjoint : (boxes : Set (TorBox d.toNat L)).PairwiseDisjoint TorBox.sites
  union_eq : boxes.biUnion TorBox.sites = I

namespace BoxDecomposition

def ofSingleBox (d : Dim) {L q₀ : ℕ} [NeZero L] (B : TorBox d.toNat L)
    (hge : ∀ j, q₀ ≤ B.side j) (hle : ∀ j, B.side j ≤ L) :
    BoxDecomposition d L q₀ B.sites where
  boxes := {B}
  side_ge := by simp [hge]
  side_le := by simp [hle]
  pairwiseDisjoint := by simp
  union_eq := by simp

/-- Converse comparability: when every point of `S` lies within distance `unitSide R` of `I`
(in particular when `S ⊆ I` or `S` lies on the inner or outer lattice boundary of `I`),
and `I` is a disjoint union of boxes of side at least `3 * unitSide R`, the number `#S` of unit
cubes meeting `S` is bounded by a dimensional constant times the lost volume `|{x ∈ I : v < 4}|`. -/
theorem unitCubes_card_le_lostSites {d : Dim} {L q₀ : ℕ} [NeZero L]
    {R : ℝ} (hR : 1 ≤ R) {I : Finset (Sites d L)}
    (decomp : BoxDecomposition d L q₀ I) (hq₀ : 3 * unitSide R ≤ q₀)
    {S : Finset (Sites d L)}
    (hS_near : ∀ z ∈ S, ∃ w ∈ I, torusMaxDist z w ≤ unitSide R) :
    ((unitCubesMeeting d L R S).card : ℝ) ≤
      (16 : ℝ) ^ d.toNat * (((lostSites d R S I).card : ℝ) / R ^ d.toNat) := by
  let q := unitSide R
  have hq1 : 1 ≤ q := le_max_left 1 _
  have hR0 : 0 < R := by linarith
  -- For each a ∈ unitCubesMeeting, construct a sub-box W_a ⊆ lostSites of side q within 3q of a
  have hex_subbox : ∀ a : Sites d L,
      ∃ W : TorBox d.toNat L,
        (a ∈ unitCubesMeeting d L R S →
          (∀ j, W.side j = q) ∧ W.sites ⊆ lostSites d R S I ∧
          ∀ x ∈ W.sites, torusMaxDist x a ≤ 3 * q) := by
    intro a
    by_cases ha : a ∈ unitCubesMeeting d L R S
    · obtain ⟨_, z, hz⟩ := Finset.mem_filter.mp ha
      obtain ⟨hza, hzS⟩ := Finset.mem_inter.mp hz
      obtain ⟨w, hwI, hzw⟩ := hS_near z hzS
      rw [← decomp.union_eq] at hwI
      obtain ⟨B, hB, hwB⟩ := Finset.mem_biUnion.mp hwI
      rcases Finset.mem_image.mp hwB with ⟨v₀, hv₀, rfl⟩
      rw [Exclusion.mem_boxIdx] at hv₀
      have hBs_ge : ∀ j, 3 * q ≤ B.side j := fun j => hq₀.trans (decomp.side_ge B hB j)
      let start (j : Fin d.toNat) : ℕ := if v₀ j + q ≤ B.side j then v₀ j else v₀ j + 1 - q
      let W : TorBox d.toNat L :=
        { corner := fun j => B.corner j + ((start j : ℕ) : ZMod L)
          side := fun _ => q }
      refine ⟨W, fun _ => ⟨fun _ => rfl, ?_, ?_⟩⟩
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        rw [Exclusion.mem_boxIdx] at hu
        have hxI : boxPt W.corner u ∈ I := by
          rw [← decomp.union_eq]
          refine Finset.mem_biUnion.mpr ⟨B, hB, Finset.mem_image.mpr ⟨fun j => start j + u j, ?_, ?_⟩⟩
          · rw [Exclusion.mem_boxIdx]
            intro j
            have hvj := hv₀ j
            have huj := hu j
            have hbj := hBs_ge j
            dsimp only [start, W] at huj ⊢
            by_cases hcond : v₀ j + q ≤ B.side j <;> simp [hcond] <;> omega
          · funext j; simp [boxPt, W, add_assoc]
        have hxw : torusMaxDist (boxPt W.corner u) (boxPt B.corner v₀) ≤ q - 1 := by
          rw [torusMaxDist_eq_sup_removal]
          refine Finset.sup_le fun j _ => ?_
          have hdiff : boxPt W.corner u j - boxPt B.corner v₀ j =
              ((((start j + u j : ℕ) : ℤ) - (v₀ j : ℤ) : ℤ) : ZMod L) := by
            simp [boxPt, W, Int.cast_sub, Int.cast_natCast, Int.cast_add]; ring
          rw [hdiff]
          refine (zmodNorm_intCast_le _).trans ?_
          have hvj := hv₀ j
          have huj := hu j
          have hbj := hBs_ge j
          dsimp only [start, W] at huj ⊢
          by_cases hcond : v₀ j + q ≤ B.side j <;> simp [hcond] <;> omega
        have hxz : torusMaxDist (boxPt W.corner u) z ≤ 2 * q - 1 := by
          have htr := torusMaxDist_triangle_removal (boxPt W.corner u) (boxPt B.corner v₀) z
          rw [torusMaxDist_comm_removal z _] at hzw
          omega
        refine Finset.mem_filter.mpr ⟨hxI, ?_⟩
        have hSne : S.Nonempty := ⟨z, hzS⟩
        rw [scaledDist_eq_div hSne, div_lt_iff₀ hR0]
        have hsd : siteDist S (boxPt W.corner u) ≤ 2 * q - 1 :=
          (siteDist_le_of_mem hzS _).trans hxz
        have hsdR : (siteDist S (boxPt W.corner u) : ℝ) ≤ (2 * (q : ℝ) - 1) := by
          have h1 : 1 ≤ 2 * q := by omega
          exact_mod_cast hsd
        have hq_lt : (q : ℝ) < R + 1 := by
          have h1 : 1 ≤ ⌈R⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hR0).ne'
          have h2 : q = ⌈R⌉₊ := max_eq_right h1
          rw [h2]
          exact Nat.ceil_lt_add_one hR0.le
        linarith
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        rw [Exclusion.mem_boxIdx] at hu
        have hxw : torusMaxDist (boxPt W.corner u) (boxPt B.corner v₀) ≤ q - 1 := by
          rw [torusMaxDist_eq_sup_removal]
          refine Finset.sup_le fun j _ => ?_
          have hdiff : boxPt W.corner u j - boxPt B.corner v₀ j =
              ((((start j + u j : ℕ) : ℤ) - (v₀ j : ℤ) : ℤ) : ZMod L) := by
            simp [boxPt, W, Int.cast_sub, Int.cast_natCast, Int.cast_add]; ring
          rw [hdiff]
          refine (zmodNorm_intCast_le _).trans ?_
          have hvj := hv₀ j
          have huj := hu j
          have hbj := hBs_ge j
          dsimp only [start, W] at huj ⊢
          by_cases hcond : v₀ j + q ≤ B.side j <;> simp [hcond] <;> omega
        have hza_dist : torusMaxDist z a ≤ q := by
          rw [torusMaxDist_eq_sup_removal]
          refine Finset.sup_le fun j _ => ?_
          exact (min_le_left _ _).trans ((Finset.mem_filter.mp hza).2 j).le
        have h1 := torusMaxDist_triangle_removal (boxPt W.corner u) (boxPt B.corner v₀) z
        have h2 := torusMaxDist_triangle_removal (boxPt W.corner u) z a
        rw [torusMaxDist_comm_removal z _] at hzw
        omega
    · exact ⟨⟨0, fun _ => 0⟩, fun h => (ha h).elim⟩
  choose W_of hW_spec using hex_subbox
  have hW_side : ∀ a ∈ unitCubesMeeting d L R S, ∀ j, (W_of a).side j = q :=
    fun a ha => (hW_spec a ha).1
  have hW_sub : ∀ a ∈ unitCubesMeeting d L R S, (W_of a).sites ⊆ lostSites d R S I :=
    fun a ha => (hW_spec a ha).2.1
  have hW_dist : ∀ a ∈ unitCubesMeeting d L R S, ∀ x ∈ (W_of a).sites, torusMaxDist x a ≤ 3 * q :=
    fun a ha => (hW_spec a ha).2.2
  -- For any fixed x, at most 16^d origins a ∈ unitGridOrigins satisfy torusMaxDist x a ≤ 3 * q
  have horig_le : ∀ x : Sites d L,
      ((unitCubesMeeting d L R S).filter fun a => torusMaxDist x a ≤ 3 * q).card ≤
        16 ^ d.toNat := by
    intro x
    let K1D (j : Fin d.toNat) : Finset ℕ :=
      (Finset.range ((L - 1) / q + 1)).filter fun k =>
        zmodNorm (x j - ((k * q : ℕ) : ZMod L)) ≤ 3 * q
    let cand1D (j : Fin d.toNat) : Finset (ZMod L) :=
      (K1D j).image fun k => ((k * q : ℕ) : ZMod L)
    have hcand_card : ∀ j : Fin d.toNat, (cand1D j).card ≤ 16 := by
      intro j
      refine Finset.card_image_le.trans ?_
      let K_lo := (K1D j).erase ((L - 1) / q)
      let slice (k : ℕ) : Finset (ZMod L) :=
        (Finset.range q).image fun r => (((k * q + r : ℕ)) : ZMod L)
      let nearSet : Finset (ZMod L) :=
        (Finset.Icc (-(4 * (q : ℤ))) (4 * (q : ℤ))).image fun m : ℤ => x j - (m : ZMod L)
      have hnear_card : nearSet.card ≤ 9 * q := by
        refine Finset.card_image_le.trans ?_
        rw [Int.card_Icc]
        omega
      have hk_lt_L : ∀ k ∈ K_lo, ∀ r < q, k * q + r < L := by
        intro k hk r hr
        have hne : k ≠ (L - 1) / q := (Finset.mem_erase.mp hk).1
        have hlt : k < (L - 1) / q + 1 :=
          Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).1
        have hk1 : k + 1 ≤ (L - 1) / q := by omega
        have hmul : (k + 1) * q ≤ ((L - 1) / q) * q := Nat.mul_le_mul_right q hk1
        have hexp : (k + 1) * q = k * q + q := by ring
        have hdiv := Nat.div_mul_le_self (L - 1) q
        have hL0 : 0 < L := NeZero.pos L
        omega
      have hslice_card : ∀ k ∈ K_lo, (slice k).card = q := by
        intro k hk
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro r₁ hr₁ r₂ hr₂ heq
        have hv1 := ZMod.val_natCast_of_lt (hk_lt_L k hk r₁ (Finset.mem_range.mp hr₁))
        have hv2 := ZMod.val_natCast_of_lt (hk_lt_L k hk r₂ (Finset.mem_range.mp hr₂))
        have hveq : (((k * q + r₁ : ℕ) : ZMod L)).val = (((k * q + r₂ : ℕ) : ZMod L)).val :=
          congrArg ZMod.val heq
        omega
      have hslice_disj : (K_lo : Set ℕ).PairwiseDisjoint slice := by
        intro k₁ hk₁ k₂ hk₂ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro u hu₁ hu₂
        rcases Finset.mem_image.mp hu₁ with ⟨r₁, hr₁, he₁⟩
        rcases Finset.mem_image.mp hu₂ with ⟨r₂, hr₂, he₂⟩
        have hr₁_lt : r₁ < q := Finset.mem_range.mp hr₁
        have hr₂_lt : r₂ < q := Finset.mem_range.mp hr₂
        have hv1 : u.val = k₁ * q + r₁ := by
          rw [← he₁]; exact ZMod.val_natCast_of_lt (hk_lt_L k₁ hk₁ r₁ hr₁_lt)
        have hv2 : u.val = k₂ * q + r₂ := by
          rw [← he₂]; exact ZMod.val_natCast_of_lt (hk_lt_L k₂ hk₂ r₂ hr₂_lt)
        have hdiv1 : u.val / q = k₁ := by
          rw [hv1, mul_comm k₁ q, Nat.mul_add_div hq1,
            Nat.div_eq_zero_iff.mpr (Or.inr hr₁_lt), add_zero]
        have hdiv2 : u.val / q = k₂ := by
          rw [hv2, mul_comm k₂ q, Nat.mul_add_div hq1,
            Nat.div_eq_zero_iff.mpr (Or.inr hr₂_lt), add_zero]
        exact hne (hdiv1.symm.trans hdiv2)
      have hslice_sub : K_lo.biUnion slice ⊆ nearSet := by
        refine Finset.biUnion_subset.mpr fun k hk u hu => ?_
        rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
        have hr_lt : r < q := Finset.mem_range.mp hr
        have hknorm : zmodNorm (x j - ((k * q : ℕ) : ZMod L)) ≤ 3 * q :=
          (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2
        have hsplit : x j - (((k * q + r : ℕ)) : ZMod L) =
            (x j - ((k * q : ℕ) : ZMod L)) + (-(r : ZMod L)) := by push_cast; ring
        have hunorm : zmodNorm (x j - (((k * q + r : ℕ)) : ZMod L)) ≤ 4 * q := by
          rw [hsplit]
          have hrnorm : zmodNorm (-(r : ZMod L)) ≤ q := by
            rw [zmodNorm_neg]; exact (zmodNorm_natCast_le r).trans hr_lt.le
          exact (zmodNorm_add_le _ _).trans (by omega)
        obtain ⟨m, hm_cast, hm_abs⟩ := exists_int_eq_zmodNorm (x j - (((k * q + r : ℕ)) : ZMod L))
        refine Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ?_, ?_⟩
        · have : m.natAbs ≤ 4 * q := hm_abs.trans_le hunorm
          omega
        · rw [hm_cast]; ring
      have hKlo_mul : K_lo.card * q ≤ 9 * q := by
        have h1 : (K_lo.biUnion slice).card = K_lo.card * q := by
          rw [Finset.card_biUnion hslice_disj, Finset.sum_congr rfl hslice_card,
            Finset.sum_const, smul_eq_mul]
        rw [← h1]
        exact (Finset.card_le_card hslice_sub).trans hnear_card
      have hKlo_card : K_lo.card ≤ 9 := Nat.le_of_mul_le_mul_right hKlo_mul hq1
      have hK1D_sub : K1D j ⊆ insert ((L - 1) / q) K_lo := by
        intro k hk
        by_cases h : k = (L - 1) / q <;> simp [K_lo, h, hk]
      have hK1D_card : (K1D j).card ≤ K_lo.card + 1 :=
        (Finset.card_le_card hK1D_sub).trans (Finset.card_insert_le _ _)
      omega
    have hsub_cand :
        ((unitCubesMeeting d L R S).filter fun a => torusMaxDist x a ≤ 3 * q) ⊆
          Fintype.piFinset cand1D := by
      intro a ha
      obtain ⟨haU, hdist⟩ := Finset.mem_filter.mp ha
      have haG : a ∈ unitGridOrigins d L R := (Finset.mem_filter.mp haU).1
      refine Fintype.mem_piFinset.mpr fun j => ?_
      have haj := Fintype.mem_piFinset.mp haG j
      rcases Finset.mem_image.mp haj with ⟨k, hk_range, ha_eq⟩
      refine Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hk_range, ?_⟩, ha_eq⟩
      rw [ha_eq]
      exact (Finset.le_sup (f := fun i => zmodNorm (x i - a i)) (Finset.mem_univ j)).trans hdist
    refine (Finset.card_le_card hsub_cand).trans ?_
    rw [Fintype.card_piFinset]
    calc (∏ j : Fin d.toNat, (cand1D j).card)
        ≤ ∏ _j : Fin d.toNat, 16 := Finset.prod_le_prod fun j _ => hcand_card j
      _ = 16 ^ d.toNat := by simp
  -- Double counting pairs (a, x) with a ∈ unitCubesMeeting and x ∈ (W_of a).sites ⊆ lostSites
  by_cases hIempty : decomp.boxes = ∅
  · have hI0 : I = ∅ := by rw [← decomp.union_eq, hIempty]; simp
    have hS0 : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      obtain ⟨w, hwI, _⟩ := hS_near z hz
      simp [hI0] at hwI
    have hU0 : unitCubesMeeting d L R S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      obtain ⟨_, z, hz⟩ := Finset.mem_filter.mp ha
      simp [hS0] at hz
    rw [hU0]; simp; positivity
  · obtain ⟨B₀, hB₀⟩ := Finset.nonempty_iff_ne_empty.mpr hIempty
    have hqL' : q ≤ L := by
      have h1 := hq₀.trans (decomp.side_ge B₀ hB₀ ⟨0, by cases d <;> decide⟩)
      have h2 := decomp.side_le B₀ hB₀ ⟨0, by cases d <;> decide⟩
      omega
    have hcount_nat :
        (unitCubesMeeting d L R S).card * q ^ d.toNat ≤
          (lostSites d R S I).card * 16 ^ d.toNat := by
      calc (unitCubesMeeting d L R S).card * q ^ d.toNat
          = ∑ _a ∈ unitCubesMeeting d L R S, q ^ d.toNat := by simp
        _ = ∑ a ∈ unitCubesMeeting d L R S, (W_of a).sites.card := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [(W_of a).card_sites (fun j => (hW_side a ha j).trans_le hqL')]
            simp [hW_side a ha]
        _ = ∑ a ∈ unitCubesMeeting d L R S, ∑ x ∈ lostSites d R S I,
              if x ∈ (W_of a).sites then 1 else 0 := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (hW_sub a ha), Finset.sum_const, smul_eq_mul, mul_one]
        _ = ∑ x ∈ lostSites d R S I, ∑ a ∈ unitCubesMeeting d L R S,
              if x ∈ (W_of a).sites then 1 else 0 := Finset.sum_comm
        _ ≤ ∑ x ∈ lostSites d R S I,
              ((unitCubesMeeting d L R S).filter fun a => torusMaxDist x a ≤ 3 * q).card := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            refine Finset.card_le_card fun a ha => ?_
            obtain ⟨haU, hxW⟩ := Finset.mem_filter.mp ha
            exact Finset.mem_filter.mpr ⟨haU, hW_dist a haU x hxW⟩
        _ ≤ ∑ _x ∈ lostSites d R S I, 16 ^ d.toNat :=
            Finset.sum_le_sum fun x _ => horig_le x
        _ = (lostSites d R S I).card * 16 ^ d.toNat := by simp
    have hcount_real :
        ((unitCubesMeeting d L R S).card : ℝ) * (q : ℝ) ^ d.toNat ≤
          ((lostSites d R S I).card : ℝ) * (16 : ℝ) ^ d.toNat := by
      exact_mod_cast hcount_nat
    have hRq : R ^ d.toNat ≤ (q : ℝ) ^ d.toNat :=
      pow_le_pow_left₀ hR0.le (le_unitSide R) d.toNat
    rw [← mul_div_assoc, le_div_iff₀ (pow_pos hR0 d.toNat)]
    calc ((unitCubesMeeting d L R S).card : ℝ) * R ^ d.toNat
        ≤ ((unitCubesMeeting d L R S).card : ℝ) * (q : ℝ) ^ d.toNat :=
          mul_le_mul_of_nonneg_left hRq (Nat.cast_nonneg _)
      _ ≤ ((lostSites d R S I).card : ℝ) * (16 : ℝ) ^ d.toNat := hcount_real
      _ = (16 : ℝ) ^ d.toNat * ((lostSites d R S I).card : ℝ) := mul_comm _ _

end BoxDecomposition

/-! ### Recursive Whitney octree and dyadic box-sum theorem -/

section Octree

/-- Recursive stopped boxes `(depth, W)` of the octree. -/
def octreeStopped {D L : ℕ} (stopPred : ℕ → TorBox D L → Bool) :
    ℕ → ℕ → TorBox D L → Finset (ℕ × TorBox D L)
  | 0, m, W => if stopPred m W then {(m, W)} else ∅
  | s + 1, m, W =>
      if stopPred m W then {(m, W)}
      else (Finset.univ : Finset (Fin D → Bool)).biUnion
        fun ε => octreeStopped stopPred s (m + 1) (W.child ε)

/-- Recursive unstopped bottom boxes `W` of the octree. -/
def octreeRem {D L : ℕ} (stopPred : ℕ → TorBox D L → Bool) :
    ℕ → ℕ → TorBox D L → Finset (TorBox D L)
  | 0, m, W => if stopPred m W then ∅ else {W}
  | s + 1, m, W =>
      if stopPred m W then ∅
      else (Finset.univ : Finset (Fin D → Bool)).biUnion
        fun ε => octreeRem stopPred s (m + 1) (W.child ε)

lemma octree_partition {D L : ℕ} (stopPred : ℕ → TorBox D L → Bool)
    (steps m k_min : ℕ) (W : TorBox D L)
    (hlo : ∀ j, 2 ^ (k_min + steps) ≤ W.side j)
    (hhi : ∀ j, W.side j ≤ 2 ^ (k_min + steps + 1))
    (hL : ∀ j, W.side j ≤ L) :
    ((octreeStopped stopPred steps m W : Set (ℕ × TorBox D L)).PairwiseDisjoint
      fun q => q.2.sites) ∧
    ((octreeRem stopPred steps m W : Set (TorBox D L)).PairwiseDisjoint TorBox.sites) ∧
    Disjoint ((octreeStopped stopPred steps m W).biUnion fun q => q.2.sites)
      ((octreeRem stopPred steps m W).biUnion TorBox.sites) ∧
    ((octreeStopped stopPred steps m W).biUnion fun q => q.2.sites) ∪
      ((octreeRem stopPred steps m W).biUnion TorBox.sites) = W.sites := by
  induction steps generalizing m W with
  | zero =>
    by_cases hs : stopPred m W = true
    · simp [octreeStopped, octreeRem, hs, Set.pairwiseDisjoint_singleton]
    · simp [octreeStopped, octreeRem, hs, Set.pairwiseDisjoint_singleton]
  | succ s ih =>
    by_cases hs : stopPred m W = true
    · simp [octreeStopped, octreeRem, hs, Set.pairwiseDisjoint_singleton]
    · simp only [octreeStopped, octreeRem, hs, Bool.false_eq_true, ite_false]
      have hchild_bounds : ∀ ε : Fin D → Bool,
          (∀ j, 2 ^ (k_min + s) ≤ (W.child ε).side j) ∧
          (∀ j, (W.child ε).side j ≤ 2 ^ (k_min + s + 1)) ∧
          (∀ j, (W.child ε).side j ≤ L) := by
        intro ε
        have hb := fun j => W.child_side_bounds
          (fun i => by rw [show k_min + s + 1 = k_min + (s + 1) by omega]; exact hlo i)
          (fun i => by rw [show k_min + s + 2 = k_min + (s + 1) + 1 by omega]; exact hhi i) hL ε j
        exact ⟨fun j => (hb j).1, fun j => (hb j).2.1, fun j => (hb j).2.2⟩
      have hih : ∀ ε : Fin D → Bool,
          ((octreeStopped stopPred s (m + 1) (W.child ε) : Set (ℕ × TorBox D L)).PairwiseDisjoint
            fun q => q.2.sites) ∧
          ((octreeRem stopPred s (m + 1) (W.child ε) : Set (TorBox D L)).PairwiseDisjoint TorBox.sites) ∧
          Disjoint ((octreeStopped stopPred s (m + 1) (W.child ε)).biUnion fun q => q.2.sites)
            ((octreeRem stopPred s (m + 1) (W.child ε)).biUnion TorBox.sites) ∧
          ((octreeStopped stopPred s (m + 1) (W.child ε)).biUnion fun q => q.2.sites) ∪
            ((octreeRem stopPred s (m + 1) (W.child ε)).biUnion TorBox.sites) = (W.child ε).sites :=
        fun ε => ih (m + 1) (W.child ε) (hchild_bounds ε).1 (hchild_bounds ε).2.1 (hchild_bounds ε).2.2
      have hsub_stopped : ∀ (ε : Fin D → Bool) {q : ℕ × TorBox D L},
          q ∈ octreeStopped stopPred s (m + 1) (W.child ε) → q.2.sites ⊆ (W.child ε).sites := by
        intro ε q hq
        rw [← (hih ε).2.2.2]
        exact (Finset.subset_biUnion_of_mem (fun p : ℕ × TorBox D L => p.2.sites) hq).trans
          Finset.subset_union_left
      have hsub_rem : ∀ (ε : Fin D → Bool) {W' : TorBox D L},
          W' ∈ octreeRem stopPred s (m + 1) (W.child ε) → W'.sites ⊆ (W.child ε).sites := by
        intro ε W' hW'
        rw [← (hih ε).2.2.2]
        exact (Finset.subset_biUnion_of_mem TorBox.sites hW').trans
          Finset.subset_union_right
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro q₁ hq₁ q₂ hq₂ hne
        rw [Finset.mem_coe, Finset.mem_biUnion] at hq₁ hq₂
        rcases hq₁ with ⟨ε₁, _, hq₁⟩
        rcases hq₂ with ⟨ε₂, _, hq₂⟩
        by_cases hε : ε₁ = ε₂
        · subst hε; exact (hih ε₁).1 hq₁ hq₂ hne
        · exact (W.child_disjoint hL hε).mono (hsub_stopped ε₁ hq₁) (hsub_stopped ε₂ hq₂)
      · intro W₁ hW₁ W₂ hW₂ hne
        rw [Finset.mem_coe, Finset.mem_biUnion] at hW₁ hW₂
        rcases hW₁ with ⟨ε₁, _, hW₁⟩
        rcases hW₂ with ⟨ε₂, _, hW₂⟩
        by_cases hε : ε₁ = ε₂
        · subst hε; exact (hih ε₁).2.1 hW₁ hW₂ hne
        · exact (W.child_disjoint hL hε).mono (hsub_rem ε₁ hW₁) (hsub_rem ε₂ hW₂)
      · rw [Finset.biUnion_biUnion, Finset.biUnion_biUnion, Finset.disjoint_biUnion_left]
        intro ε₁ _
        rw [Finset.disjoint_biUnion_right]
        intro ε₂ _
        by_cases hε : ε₁ = ε₂
        · subst hε; exact (hih ε₁).2.2.1
        · refine (W.child_disjoint hL hε).mono ?_ ?_
          · rw [← (hih ε₁).2.2.2]; exact Finset.subset_union_left
          · rw [← (hih ε₂).2.2.2]; exact Finset.subset_union_right
      · rw [Finset.biUnion_biUnion, Finset.biUnion_biUnion]
        ext x
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        rw [← W.biUnion_child, Finset.mem_biUnion]
        simp only [Finset.mem_univ, true_and]
        constructor
        · rintro (⟨ε, h⟩ | ⟨ε, h⟩)
          · refine ⟨ε, ?_⟩; rw [← (hih ε).2.2.2]; exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr h)
          · refine ⟨ε, ?_⟩; rw [← (hih ε).2.2.2]; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr h)
        · rintro ⟨ε, hx⟩
          rw [← (hih ε).2.2.2, Finset.mem_union] at hx
          rcases hx with hx | hx
          · exact Or.inl ⟨ε, Finset.mem_biUnion.mp hx⟩
          · exact Or.inr ⟨ε, Finset.mem_biUnion.mp hx⟩

lemma octreeStopped_spec {D L : ℕ} (stopPred : ℕ → TorBox D L → Bool)
    (steps m k_min : ℕ) (W : TorBox D L)
    (hlo : ∀ j, 2 ^ (k_min + steps) ≤ W.side j)
    (hhi : ∀ j, W.side j ≤ 2 ^ (k_min + steps + 1))
    (hL : ∀ j, W.side j ≤ L)
    {q : ℕ × TorBox D L} (hq : q ∈ octreeStopped stopPred steps m W) :
    m ≤ q.1 ∧ q.1 ≤ m + steps ∧ stopPred q.1 q.2 = true ∧
    (∀ j, 2 ^ (k_min + (m + steps - q.1)) ≤ q.2.side j ∧
      q.2.side j ≤ 2 ^ (k_min + (m + steps - q.1) + 1) ∧ q.2.side j ≤ L) ∧
    (m < q.1 → ∃ W_anc : TorBox D L, q.2.sites ⊆ W_anc.sites ∧
      stopPred (q.1 - 1) W_anc = false ∧
      ∀ j, W_anc.side j ≤ 2 ^ (k_min + (m + steps - q.1) + 2)) := by
  induction steps generalizing m W with
  | zero =>
    by_cases hs : stopPred m W = true
    · simp only [octreeStopped, hs, ite_true, Finset.mem_singleton] at hq
      subst hq
      refine ⟨le_rfl, by omega, hs, fun j => ?_, fun hlt => (lt_irrefl m hlt).elim⟩
      simpa using ⟨hlo j, hhi j, hL j⟩
    · simp [octreeStopped, hs] at hq
  | succ s ih =>
    by_cases hs : stopPred m W = true
    · simp only [octreeStopped, hs, ite_true, Finset.mem_singleton] at hq
      subst hq
      refine ⟨le_rfl, by omega, hs, fun j => ?_, fun hlt => (lt_irrefl m hlt).elim⟩
      have heq : m + (s + 1) - m = s + 1 := by omega
      rw [heq]
      exact ⟨hlo j, hhi j, hL j⟩
    · simp only [octreeStopped, hs, Bool.false_eq_true, ite_false,
        Finset.mem_biUnion, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨ε, hqε⟩
      have hb := fun j => W.child_side_bounds
        (fun i => by rw [show k_min + s + 1 = k_min + (s + 1) by omega]; exact hlo i)
        (fun i => by rw [show k_min + s + 2 = k_min + (s + 1) + 1 by omega]; exact hhi i) hL ε j
      obtain ⟨hm1, hm2, hsp, hside, hanc⟩ := ih (m + 1) (W.child ε)
        (fun j => (hb j).1) (fun j => (hb j).2.1) (fun j => (hb j).2.2) hqε
      have hsub_eq : m + (s + 1) - q.1 = (m + 1) + s - q.1 := by omega
      refine ⟨by omega, by omega, hsp, fun j => by rw [hsub_eq]; exact hside j, fun _ => ?_⟩
      rcases eq_or_lt_of_le hm1 with heq | hgt
      · -- q.1 = m + 1, so q Stopped right at W.child ε, and W itself is the parent!
        have hq_eq : q.2 = W.child ε := by
          cases s with
          | zero =>
            simp only [octreeStopped] at hqε
            split_ifs at hqε with hsp'
            · exact congrArg Prod.snd (Finset.mem_singleton.mp hqε)
            · simp at hqε
          | succ s' =>
            simp only [octreeStopped] at hqε
            by_cases hsp' : stopPred (m + 1) (W.child ε) = true
            · rw [ite_eq_left hsp'] at hqε
              exact congrArg Prod.snd (Finset.mem_singleton.mp hqε)
            · rw [ite_eq_right hsp', Finset.mem_biUnion] at hqε
              rcases hqε with ⟨ε', _, hqε'⟩
              -- Any node in child ε' has depth ≥ m + 2, contradicting q.1 = m + 1!
              exfalso
              have hge2 : m + 2 ≤ q.1 := by
                clear ih
                have haux : ∀ (st d0 : ℕ) (B : TorBox D L) {p : ℕ × TorBox D L},
                    p ∈ octreeStopped stopPred st d0 B → d0 ≤ p.1 := by
                  intro st
                  induction st with
                  | zero =>
                    intro d0 B p hp
                    simp only [octreeStopped] at hp
                    split_ifs at hp with h
                    · rw [Finset.mem_singleton] at hp; subst hp; exact le_rfl
                    · simp at hp
                  | succ st' ih' =>
                    intro d0 B p hp
                    simp only [octreeStopped] at hp
                    split_ifs at hp with h
                    · rw [Finset.mem_singleton] at hp; subst hp; exact le_rfl
                    · obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp hp
                      exact Nat.le_of_succ_le (ih' (d0 + 1) (B.child e) he)
                exact haux s' (m + 2) ((W.child ε).child ε') hqε'
              omega
        refine ⟨W, ?_, ?_, ?_⟩
        · rw [hq_eq, ← W.biUnion_child]
          exact Finset.subset_biUnion_of_mem (fun e => (W.child e).sites) (Finset.mem_univ ε)
        · have : q.1 - 1 = m := by omega
          rwa [this, Bool.eq_false_iff]
        · intro j
          have : k_min + (m + (s + 1) - q.1) + 2 = k_min + (s + 1) + 1 := by omega
          rw [this]
          exact hhi j
      · obtain ⟨W_anc, hsub, hfalse, hanc_hi⟩ := hanc hgt
        refine ⟨W_anc, hsub, hfalse, fun j => ?_⟩
        rw [hsub_eq]
        exact hanc_hi j

lemma octreeRem_spec {D L : ℕ} (stopPred : ℕ → TorBox D L → Bool)
    (steps m k_min : ℕ) (W : TorBox D L)
    (hlo : ∀ j, 2 ^ (k_min + steps) ≤ W.side j)
    (hhi : ∀ j, W.side j ≤ 2 ^ (k_min + steps + 1))
    (hL : ∀ j, W.side j ≤ L)
    {W' : TorBox D L} (hW' : W' ∈ octreeRem stopPred steps m W) :
    stopPred (m + steps) W' = false ∧
    ∀ j, 2 ^ k_min ≤ W'.side j ∧ W'.side j ≤ 2 ^ (k_min + 1) ∧ W'.side j ≤ L := by
  induction steps generalizing m W with
  | zero =>
    by_cases hs : stopPred m W = true
    · simp [octreeRem, hs] at hW'
    · simp only [octreeRem, hs, Bool.false_eq_true, ite_false, Finset.mem_singleton] at hW'
      subst hW'
      exact ⟨Bool.eq_false_iff.mpr hs, fun j => by simpa using ⟨hlo j, hhi j, hL j⟩⟩
  | succ s ih =>
    by_cases hs : stopPred m W = true
    · simp [octreeRem, hs] at hW'
    · simp only [octreeRem, hs, Bool.false_eq_true, ite_false,
        Finset.mem_biUnion, Finset.mem_univ, true_and] at hW'
      rcases hW' with ⟨ε, hW'ε⟩
      have hb := fun j => W.child_side_bounds
        (fun i => by rw [show k_min + s + 1 = k_min + (s + 1) by omega]; exact hlo i)
        (fun i => by rw [show k_min + s + 2 = k_min + (s + 1) + 1 by omega]; exact hhi i) hL ε j
      have hres := ih (m + 1) (W.child ε)
        (fun j => (hb j).1) (fun j => (hb j).2.1) (fun j => (hb j).2.2) hW'ε
      rwa [show m + (s + 1) = m + 1 + s by omega]

/-! ### Full Whitney decomposition theorem on `I` -/

/-- Stopping predicate for the Whitney octree at depth `m`. -/
def whitneyStop (d : Dim) {L : ℕ} [NeZero L] (R : ℝ)
    (S : Finset (Sites d L)) (m : ℕ) (W : TorBox d.toNat L) : Bool :=
  decide (∀ x ∈ W.sites, (1 / 2 : ℝ) ^ (m + 1) ≤ clamp01 (4 - scaledDist R S x))

/-- Main Whitney decomposition theorem for any `BoxDecomposition d L (2 ^ k₀) I`
with `4 ≤ p`, `k_min ≤ k₀`, `2 ^ k₀ ≤ (1/2)^p * R < 2 ^ (k₀ + 1)`, and `2 ≤ R`. -/
theorem whitney_decomposition_exists (d : Dim) {L : ℕ} [NeZero L]
    {p k_min k₀ : ℕ} (hp : 4 ≤ p) (hk : k_min ≤ k₀)
    {R : ℝ} (hR2 : 2 ≤ R)
    (hk₀_lo : (2 ^ k₀ : ℝ) ≤ (1 / 2 : ℝ) ^ p * R)
    (hk₀_hi : (1 / 2 : ℝ) ^ p * R < (2 ^ (k₀ + 1) : ℝ))
    (S I : Finset (Sites d L))
    (decomp : BoxDecomposition d L (2 ^ k₀) I) :
    ∃ (stopped : Finset (ℕ × TorBox d.toNat L))
      (remBoxes : Finset (TorBox d.toNat L)),
      -- 1. Pairwise disjoint partition of I
      ((stopped : Set (ℕ × TorBox d.toNat L)).PairwiseDisjoint fun q => q.2.sites) ∧
      ((remBoxes : Set (TorBox d.toNat L)).PairwiseDisjoint TorBox.sites) ∧
      Disjoint (stopped.biUnion fun q => q.2.sites) (remBoxes.biUnion TorBox.sites) ∧
      (stopped.biUnion fun q => q.2.sites) ∪ (remBoxes.biUnion TorBox.sites) = I ∧
      -- 2. Stopped box bounds
      (∀ q ∈ stopped,
        q.1 ≤ k₀ - k_min ∧
        q.2.sites ⊆ lostSites d R S I ∧
        (∀ j, 2 ^ (k₀ - q.1) ≤ q.2.side j ∧
          q.2.side j ≤ 2 ^ (k₀ - q.1 + 1) ∧ q.2.side j ≤ L) ∧
        (∀ x ∈ q.2.sites,
          (1 / 2 : ℝ) ^ (q.1 + 1) ≤ clamp01 (4 - scaledDist R S x) ∧
          clamp01 (4 - scaledDist R S x) ≤ 2 * (1 / 2 : ℝ) ^ q.1)) ∧
      -- 3. Dyadic fourth-power box sum bound
      (∑ q ∈ stopped, ((1 / 2 : ℝ) ^ q.1) ^ 4 ≤
        (4 : ℝ) ^ ((p + 1) * d.toNat) *
          (((lostSites d R S I).card : ℝ) / R ^ d.toNat +
            (2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) *
              ((unitCubesMeeting d L R S).card : ℝ))) ∧
      -- 4. Unstopped bottom boxes at scale k_min
      (∀ W ∈ remBoxes,
        (∀ j, 2 ^ k_min ≤ W.side j ∧ W.side j ≤ 2 ^ (k_min + 1) ∧ W.side j ≤ L) ∧
        ∃ x₀ ∈ W.sites, clamp01 (4 - scaledDist R S x₀) < (1 / 2 : ℝ) ^ (k₀ - k_min + 1)) := by
  have hR0 : 0 < R := by linarith
  let s₀ := 2 ^ k₀
  have hs₀ : 1 ≤ s₀ := Nat.one_le_pow k₀ 2 (by norm_num)
  let steps := k₀ - k_min
  have hk_add : k_min + steps = k₀ := by omega
  let rootBoxes : Finset (TorBox d.toNat L) :=
    decomp.boxes.biUnion (TorBox.tile s₀)
  have hroot_disj : (rootBoxes : Set (TorBox d.toNat L)).PairwiseDisjoint TorBox.sites := by
    intro W₁ hW₁ W₂ hW₂ hne
    rw [Finset.mem_coe, Finset.mem_biUnion] at hW₁ hW₂
    rcases hW₁ with ⟨B₁, hB₁, hW₁⟩
    rcases hW₂ with ⟨B₂, hB₂, hW₂⟩
    by_cases hB : B₁ = B₂
    · subst hB
      exact TorBox.tile_pairwiseDisjoint hs₀ (decomp.side_ge B₁ hB₁)
        (decomp.side_le B₁ hB₁) hW₁ hW₂ hne
    · have hsub1 : W₁.sites ⊆ B₁.sites := by
        rw [← TorBox.tile_biUnion hs₀ (decomp.side_ge B₁ hB₁)]
        exact Finset.subset_biUnion_of_mem TorBox.sites hW₁
      have hsub2 : W₂.sites ⊆ B₂.sites := by
        rw [← TorBox.tile_biUnion hs₀ (decomp.side_ge B₂ hB₂)]
        exact Finset.subset_biUnion_of_mem TorBox.sites hW₂
      exact (decomp.pairwiseDisjoint hB₁ hB₂ hB).mono hsub1 hsub2
  have hroot_union : rootBoxes.biUnion TorBox.sites = I := by
    dsimp only [rootBoxes]
    rw [Finset.biUnion_biUnion]
    conv_rhs => rw [← decomp.union_eq]
    exact Finset.biUnion_congr rfl fun B hB => TorBox.tile_biUnion hs₀ (decomp.side_ge B hB)
  have hroot_bounds : ∀ W ∈ rootBoxes, ∀ j,
      2 ^ (k_min + steps) ≤ W.side j ∧
      W.side j ≤ 2 ^ (k_min + steps + 1) ∧ W.side j ≤ L := by
    intro W hW j
    rcases Finset.mem_biUnion.mp hW with ⟨B, hB, hWB⟩
    have hb := TorBox.tile_side_bounds hs₀ (decomp.side_ge B hB) (decomp.side_le B hB) hWB j
    rw [hk_add]
    have h2 : 2 * s₀ = 2 ^ (k₀ + 1) := by dsimp [s₀]; ring
    exact ⟨hb.1, h2 ▸ hb.2.1, hb.2.2⟩
  let sp := whitneyStop d R S
  let stopped : Finset (ℕ × TorBox d.toNat L) :=
    rootBoxes.biUnion (octreeStopped sp steps 0)
  let remBoxes : Finset (TorBox d.toNat L) :=
    rootBoxes.biUnion (octreeRem sp steps 0)
  have hoct : ∀ W ∈ rootBoxes,
      ((octreeStopped sp steps 0 W : Set (ℕ × TorBox d.toNat L)).PairwiseDisjoint fun q => q.2.sites) ∧
      ((octreeRem sp steps 0 W : Set (TorBox d.toNat L)).PairwiseDisjoint TorBox.sites) ∧
      Disjoint ((octreeStopped sp steps 0 W).biUnion fun q => q.2.sites)
        ((octreeRem sp steps 0 W).biUnion TorBox.sites) ∧
      ((octreeStopped sp steps 0 W).biUnion fun q => q.2.sites) ∪
        ((octreeRem sp steps 0 W).biUnion TorBox.sites) = W.sites :=
    fun W hW => octree_partition sp steps 0 k_min W
      (fun j => (hroot_bounds W hW j).1) (fun j => (hroot_bounds W hW j).2.1)
      (fun j => (hroot_bounds W hW j).2.2)
  have hsub_st : ∀ {W : TorBox d.toNat L} (hW : W ∈ rootBoxes) {q : ℕ × TorBox d.toNat L},
      q ∈ octreeStopped sp steps 0 W → q.2.sites ⊆ W.sites := by
    intro W hW q hq
    rw [← (hoct W hW).2.2.2]
    exact (Finset.subset_biUnion_of_mem (fun r : ℕ × TorBox d.toNat L => r.2.sites) hq).trans
      Finset.subset_union_left
  have hsub_rm : ∀ {W : TorBox d.toNat L} (hW : W ∈ rootBoxes) {W' : TorBox d.toNat L},
      W' ∈ octreeRem sp steps 0 W → W'.sites ⊆ W.sites := by
    intro W hW W' hW'
    rw [← (hoct W hW).2.2.2]
    exact (Finset.subset_biUnion_of_mem TorBox.sites hW').trans Finset.subset_union_right
  have hst_disj : (stopped : Set (ℕ × TorBox d.toNat L)).PairwiseDisjoint (fun q => q.2.sites) := by
    intro q₁ hq₁ q₂ hq₂ hne
    rw [Finset.mem_coe, Finset.mem_biUnion] at hq₁ hq₂
    rcases hq₁ with ⟨W₁, hW₁, hq₁⟩
    rcases hq₂ with ⟨W₂, hW₂, hq₂⟩
    by_cases hW : W₁ = W₂
    · subst hW; exact (hoct W₁ hW₁).1 hq₁ hq₂ hne
    · exact (hroot_disj hW₁ hW₂ hW).mono (hsub_st hW₁ hq₁) (hsub_st hW₂ hq₂)
  have hrm_disj : (remBoxes : Set (TorBox d.toNat L)).PairwiseDisjoint TorBox.sites := by
    intro W'₁ h₁ W'₂ h₂ hne
    rw [Finset.mem_coe, Finset.mem_biUnion] at h₁ h₂
    rcases h₁ with ⟨W₁, hW₁, h₁⟩
    rcases h₂ with ⟨W₂, hW₂, h₂⟩
    by_cases hW : W₁ = W₂
    · subst hW; exact (hoct W₁ hW₁).2.1 h₁ h₂ hne
    · exact (hroot_disj hW₁ hW₂ hW).mono (hsub_rm hW₁ h₁) (hsub_rm hW₂ h₂)
  have hst_rm_disj : Disjoint (stopped.biUnion fun q => q.2.sites)
      (remBoxes.biUnion TorBox.sites) := by
    rw [Finset.disjoint_biUnion_left]
    intro q hq
    rw [Finset.disjoint_biUnion_right]
    intro W' hW'
    rcases Finset.mem_biUnion.mp hq with ⟨W₁, hW₁, hq₁⟩
    rcases Finset.mem_biUnion.mp hW' with ⟨W₂, hW₂, hW'₂⟩
    by_cases hW : W₁ = W₂
    · subst hW
      exact (hoct W₁ hW₁).2.2.1.mono
        (Finset.subset_biUnion_of_mem (fun r : ℕ × TorBox d.toNat L => r.2.sites) hq₁)
        (Finset.subset_biUnion_of_mem TorBox.sites hW'₂)
    · exact (hroot_disj hW₁ hW₂ hW).mono (hsub_st hW₁ hq₁) (hsub_rm hW₂ hW'₂)
  have hunion_all : (stopped.biUnion fun q => q.2.sites) ∪
      (remBoxes.biUnion TorBox.sites) = I := by
    rw [← hroot_union]
    ext x
    simp only [stopped, remBoxes, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (⟨q, ⟨W, hW, hqW⟩, hxq⟩ | ⟨W', ⟨W, hW, hWW⟩, hxW'⟩)
      · exact ⟨W, hW, hsub_st hW hqW hxq⟩
      · exact ⟨W, hW, hsub_rm hW hWW hxW'⟩
    · rintro ⟨W, hW, hxW⟩
      rw [← (hoct W hW).2.2.2, Finset.mem_union] at hxW
      rcases hxW with hx | hx
      · rcases Finset.mem_biUnion.mp hx with ⟨q, hqW, hxq⟩
        exact Or.inl ⟨q, ⟨W, hW, hqW⟩, hxq⟩
      · rcases Finset.mem_biUnion.mp hx with ⟨W', hWW, hxW'⟩
        exact Or.inr ⟨W', ⟨W, hW, hWW⟩, hxW'⟩
  -- Stopped box specifications
  have hstopped_props : ∀ q ∈ stopped,
      q.1 ≤ k₀ - k_min ∧
      q.2.sites ⊆ lostSites d R S I ∧
      (∀ j, 2 ^ (k₀ - q.1) ≤ q.2.side j ∧
        q.2.side j ≤ 2 ^ (k₀ - q.1 + 1) ∧ q.2.side j ≤ L) ∧
      (∀ x ∈ q.2.sites,
        (1 / 2 : ℝ) ^ (q.1 + 1) ≤ clamp01 (4 - scaledDist R S x) ∧
        clamp01 (4 - scaledDist R S x) ≤ 2 * (1 / 2 : ℝ) ^ q.1) := by
    intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨W, hW, hqW⟩
    obtain ⟨_, hq_le, hsp_true, hside, hanc⟩ := octreeStopped_spec sp steps 0 k_min W
      (fun j => (hroot_bounds W hW j).1) (fun j => (hroot_bounds W hW j).2.1)
      (fun j => (hroot_bounds W hW j).2.2) hqW
    simp only [zero_add] at hq_le hside hanc
    have hk_eq : k_min + (steps - q.1) = k₀ - q.1 := by omega
    rw [hk_eq] at hside hanc
    have hlo_clamp : ∀ x ∈ q.2.sites,
        (1 / 2 : ℝ) ^ (q.1 + 1) ≤ clamp01 (4 - scaledDist R S x) :=
      of_decide_eq_true hsp_true
    have hsub_lost : q.2.sites ⊆ lostSites d R S I := by
      intro x hx
      have hxI : x ∈ I := by
        rw [← hunion_all]
        exact Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨q, hq, hx⟩)
      refine Finset.mem_filter.mpr ⟨hxI, ?_⟩
      by_contra hge4
      have h0 : clamp01 (4 - scaledDist R S x) = 0 :=
        clamp01_of_nonpos (by linarith)
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (q.1 + 1) := by positivity
      linarith [hlo_clamp x hx]
    have hhi_clamp : ∀ x ∈ q.2.sites,
        clamp01 (4 - scaledDist R S x) ≤ 2 * (1 / 2 : ℝ) ^ q.1 := by
      intro x hx
      rcases Nat.eq_zero_or_pos q.1 with hm0 | hmpos
      · rw [hm0, pow_zero, mul_one]
        exact (clamp01_le_one _).trans (by norm_num)
      · obtain ⟨W_anc, hsub_anc, hanc_false, hanc_side⟩ := hanc hmpos
        have hnot : ¬ (∀ y ∈ W_anc.sites,
            (1 / 2 : ℝ) ^ ((q.1 - 1) + 1) ≤ clamp01 (4 - scaledDist R S y)) :=
          of_decide_eq_false hanc_false
        push Not at hnot
        obtain ⟨x₀, hx₀, hx₀_lt⟩ := hnot
        have hm1 : q.1 - 1 + 1 = q.1 := by omega
        rw [hm1] at hx₀_lt
        have hdist : torusMaxDist x x₀ ≤ 2 ^ (k₀ - q.1 + 2) :=
          W_anc.torusMaxDist_le hanc_side (hsub_anc hx) hx₀
        have hv_diff : |scaledDist R S x - scaledDist R S x₀| ≤
            (2 ^ (k₀ - q.1 + 2) : ℝ) / R := by
          refine (abs_scaledDist_sub_le hR0 S x x₀).trans ?_
          refine div_le_div_of_nonneg_right ?_ hR0.le
          exact_mod_cast hdist
        have h2pow : (2 ^ (k₀ - q.1 + 2) : ℝ) / R ≤ (1 / 2 : ℝ) ^ q.1 := by
          have hp4 : (1 / 2 : ℝ) ^ p ≤ (1 / 2 : ℝ) ^ 4 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hp
          have h1 : (2 ^ (k₀ - q.1 + 2) : ℝ) =
              4 * (2 ^ k₀ : ℝ) * (1 / 2 : ℝ) ^ q.1 := by
            have hkq : q.1 ≤ k₀ := hq_le.trans (Nat.sub_le _ _)
            have hexp : (2 : ℝ) ^ k₀ = (2 : ℝ) ^ (k₀ - q.1) * (2 : ℝ) ^ q.1 := by
              rw [← pow_add, Nat.sub_add_cancel hkq]
            rw [pow_add, hexp]
            have hinv : (2 : ℝ) ^ q.1 * (1 / 2 : ℝ) ^ q.1 = 1 := by
              rw [← mul_pow]; norm_num
            calc (2 : ℝ) ^ (k₀ - q.1) * (2 : ℝ) ^ 2
                = 4 * (2 : ℝ) ^ (k₀ - q.1) * ((2 : ℝ) ^ q.1 * (1 / 2 : ℝ) ^ q.1) := by
                  rw [hinv]; ring
              _ = 4 * ((2 : ℝ) ^ (k₀ - q.1) * (2 : ℝ) ^ q.1) * (1 / 2 : ℝ) ^ q.1 := by ring
          rw [div_le_iff₀ hR0, h1]
          have h2 : 4 * (2 ^ k₀ : ℝ) ≤ R := by
            calc 4 * (2 ^ k₀ : ℝ) ≤ 4 * ((1 / 2 : ℝ) ^ p * R) :=
                  mul_le_mul_of_nonneg_left hk₀_lo (by norm_num)
              _ ≤ 4 * ((1 / 2 : ℝ) ^ 4 * R) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp4 hR0.le) (by norm_num)
              _ ≤ R := by linarith
          nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ q.1 by positivity]
        have hclamp_diff : clamp01 (4 - scaledDist R S x) -
            clamp01 (4 - scaledDist R S x₀) ≤ (1 / 2 : ℝ) ^ q.1 := by
          have hc := abs_clamp01_sub_le (4 - scaledDist R S x) (4 - scaledDist R S x₀)
          have heq : (4 - scaledDist R S x) - (4 - scaledDist R S x₀) =
              -(scaledDist R S x - scaledDist R S x₀) := by ring
          rw [heq, abs_neg] at hc
          exact (le_abs_self _).trans (hc.trans (hv_diff.trans h2pow))
        linarith
    exact ⟨hq_le, hsub_lost, hside, fun x hx => ⟨hlo_clamp x hx, hhi_clamp x hx⟩⟩
  -- Dyadic fourth-power box sum bound
  have hdyadic_sum :
      ∑ q ∈ stopped, ((1 / 2 : ℝ) ^ q.1) ^ 4 ≤
        (4 : ℝ) ^ ((p + 1) * d.toNat) *
          (((lostSites d R S I).card : ℝ) / R ^ d.toNat +
            (2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) *
              ((unitCubesMeeting d L R S).card : ℝ)) := by
    let C_vol : ℝ := (2 : ℝ) ^ ((p + 1) * d.toNat)
    -- Every stopped box (m, W) has W.sites.card ≥ (2 ^ (k₀ - m))^d ≥ R^d / (C_vol * 2^(m * d))
    have hbox_card : ∀ q ∈ stopped,
        R ^ d.toNat * ((1 / 2 : ℝ) ^ q.1) ^ d.toNat ≤
          C_vol * (q.2.sites.card : ℝ) := by
      intro q hq
      obtain ⟨hq_le, _, hside, _⟩ := hstopped_props q hq
      have hcard_eq := q.2.card_sites (fun j => (hside j).2.2)
      have hcard_ge : (2 ^ (k₀ - q.1)) ^ d.toNat ≤ q.2.sites.card := by
        rw [hcard_eq]
        simpa using (Finset.prod_le_prod fun j _ => (hside j).1 :
          ∏ _j : Fin d.toNat, 2 ^ (k₀ - q.1) ≤ ∏ j : Fin d.toNat, q.2.side j)
      have hcardR : ((2 : ℝ) ^ (k₀ - q.1)) ^ d.toNat ≤ (q.2.sites.card : ℝ) := by
        exact_mod_cast hcard_ge
      have hbase : R * (1 / 2 : ℝ) ^ q.1 ≤ (2 : ℝ) ^ (p + 1) * (2 : ℝ) ^ (k₀ - q.1) := by
        have hkq : q.1 ≤ k₀ := hq_le.trans (Nat.sub_le _ _)
        have hexp : (2 : ℝ) ^ (k₀ + 1) = 2 * (2 : ℝ) ^ (k₀ - q.1) * (2 : ℝ) ^ q.1 := by
          have : k₀ + 1 = (k₀ - q.1) + q.1 + 1 := by omega
          rw [this, pow_succ, pow_add]; ring
        have h1 : (1 / 2 : ℝ) ^ p * R ≤ 2 * (2 : ℝ) ^ (k₀ - q.1) * (2 : ℝ) ^ q.1 :=
          hk₀_hi.le.trans_eq hexp
        have hmul := mul_le_mul_of_nonneg_left h1
          (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ p * (1 / 2 : ℝ) ^ q.1)
        have hp_cancel : (2 : ℝ) ^ p * (1 / 2 : ℝ) ^ p = 1 := by
          rw [← mul_pow]; norm_num
        have hq_cancel : (2 : ℝ) ^ q.1 * (1 / 2 : ℝ) ^ q.1 = 1 := by
          rw [← mul_pow]; norm_num
        have hrewL : (2 : ℝ) ^ p * (1 / 2 : ℝ) ^ q.1 * ((1 / 2 : ℝ) ^ p * R) =
            R * (1 / 2 : ℝ) ^ q.1 := by
          linear_combination (R * (1 / 2 : ℝ) ^ q.1) * hp_cancel
        have hrewR : (2 : ℝ) ^ p * (1 / 2 : ℝ) ^ q.1 *
            (2 * (2 : ℝ) ^ (k₀ - q.1) * (2 : ℝ) ^ q.1) =
            (2 : ℝ) ^ (p + 1) * (2 : ℝ) ^ (k₀ - q.1) := by
          rw [pow_succ]
          linear_combination ((2 : ℝ) ^ p * 2 * (2 : ℝ) ^ (k₀ - q.1)) * hq_cancel
        linarith
      have hpow_base := pow_le_pow_left₀ (by positivity) hbase d.toNat
      have hCvol_eq : ((2 : ℝ) ^ (p + 1)) ^ d.toNat = C_vol := by
        dsimp only [C_vol]; rw [← pow_mul]
      rw [mul_pow, mul_pow, hCvol_eq] at hpow_base
      exact hpow_base.trans (mul_le_mul_of_nonneg_left hcardR (by positivity))
    -- Group stopped boxes into m = 0 and 1 ≤ m ≤ steps
    let st0 := stopped.filter fun q => q.1 = 0
    let stPos (m : ℕ) := stopped.filter fun q => q.1 = m
    have hsum0 : ∑ q ∈ st0, ((1 / 2 : ℝ) ^ q.1) ^ 4 ≤
        C_vol * (((lostSites d R S I).card : ℝ) / R ^ d.toNat) := by
      rw [mul_div_assoc', le_div_iff₀ (pow_pos hR0 d.toNat)]
      have h1 : (∑ q ∈ st0, ((1 / 2 : ℝ) ^ q.1) ^ 4) * R ^ d.toNat =
          ∑ q ∈ st0, R ^ d.toNat * ((1 / 2 : ℝ) ^ q.1) ^ d.toNat := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hm0 : q.1 = 0 := (Finset.mem_filter.mp hq).2
        simp [hm0]
      rw [h1]
      calc (∑ q ∈ st0, R ^ d.toNat * ((1 / 2 : ℝ) ^ q.1) ^ d.toNat)
          ≤ ∑ q ∈ st0, C_vol * (q.2.sites.card : ℝ) :=
            Finset.sum_le_sum fun q hq => hbox_card q (Finset.mem_filter.mp hq).1
        _ = C_vol * ((∑ q ∈ st0, q.2.sites.card : ℕ) : ℝ) := by
            rw [← Finset.mul_sum]; push_cast; rfl
        _ ≤ C_vol * ((lostSites d R S I).card : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hdisj0 : (st0 : Set (ℕ × TorBox d.toNat L)).PairwiseDisjoint (fun q => q.2.sites) :=
              hst_disj.subset (Finset.filter_subset _ _)
            rw [← Finset.card_biUnion hdisj0]
            exact_mod_cast Finset.card_le_card (Finset.biUnion_subset.mpr fun q hq =>
              (hstopped_props q (Finset.mem_filter.mp hq).1).2.1)
    -- For each m ≥ 1, every x ∈ W.sites for (m, W) ∈ stPos m lies in torus shell [K₁, K₂]
    have hsum_m : ∀ m ∈ Finset.Icc 1 steps,
        ∑ q ∈ stPos m, ((1 / 2 : ℝ) ^ q.1) ^ 4 ≤
          C_vol * ((2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) *
            ((unitCubesMeeting d L R S).card : ℝ)) * (6 * (1 / 4 : ℝ) ^ m) := by
      intro m hm
      obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm
      let K₁ : ℕ := ⌊(4 - 2 * (1 / 2 : ℝ) ^ m) * R⌋₊
      let K₂ : ℕ := ⌈4 * R⌉₊
      have h2m_le : 2 * (1 / 2 : ℝ) ^ m ≤ 1 := by
        have : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hm1
        linarith
      have hK1_ge : unitSide R ≤ K₁ := by
        have h1 : 1 ≤ ⌈R⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hR0).ne'
        have hq_eq : unitSide R = ⌈R⌉₊ := max_eq_right h1
        rw [hq_eq]
        have hceil_lt : (⌈R⌉₊ : ℝ) < R + 1 := Nat.ceil_lt_add_one hR0.le
        have h3R : 3 * R ≤ (4 - 2 * (1 / 2 : ℝ) ^ m) * R :=
          mul_le_mul_of_nonneg_right (by linarith) hR0.le
        have hfloor_gt : (4 - 2 * (1 / 2 : ℝ) ^ m) * R - 1 < (K₁ : ℝ) :=
          Nat.sub_one_lt_floor _
        have hlt_real : (⌈R⌉₊ : ℝ) < (K₁ : ℝ) + 1 := by linarith
        have hlt_nat : ⌈R⌉₊ < K₁ + 1 := by exact_mod_cast hlt_real
        omega
      have hK12 : K₁ ≤ K₂ :=
        (Nat.floor_le_of_le (Nat.le_ceil _)).trans
          (Nat.ceil_mono (mul_le_mul_of_nonneg_right
            (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m by positivity]) hR0.le))
      have hK2_5 : K₂ ≤ 5 * unitSide R := by
        have h2 : K₂ ≤ 4 * unitSide R :=
          Nat.ceil_le.mpr (by push_cast; exact mul_le_mul_of_nonneg_left (le_unitSide R) (by norm_num))
        omega
      have hwidth : ((K₂ + 1 - K₁ : ℕ) : ℝ) ≤ 3 * R * (1 / 2 : ℝ) ^ m * 2 := by
        -- Notice for 2^m ≤ R (which holds for m ≤ k₀ since 2^k₀ ≤ 2^(-p) R ≤ R/16!):
        have hm_k₀ : m ≤ k₀ := (Finset.mem_Icc.mp hm).2.trans (Nat.sub_le _ _)
        have h2m_R : (2 : ℝ) ^ m ≤ (1 / 16 : ℝ) * R := by
          have h1 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ k₀ :=
            pow_le_pow_right₀ (by norm_num) hm_k₀
          have hp4 : (1 / 2 : ℝ) ^ p ≤ 1 / 16 :=
            (pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hp).trans (by norm_num)
          calc (2 : ℝ) ^ m ≤ (2 : ℝ) ^ k₀ := h1
            _ ≤ (1 / 2 : ℝ) ^ p * R := hk₀_lo
            _ ≤ (1 / 16 : ℝ) * R := mul_le_mul_of_nonneg_right hp4 hR0.le
        have hR_2m : 1 ≤ R * (1 / 2 : ℝ) ^ m / 16 := by
          have hinv : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by
            rw [← mul_pow]; norm_num
          have hm1' := mul_le_mul_of_nonneg_right h2m_R (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m)
          rw [hinv] at hm1'
          linarith
        have hK2_lt : (K₂ : ℝ) < 4 * R + 1 := Nat.ceil_lt_add_one (by positivity)
        have hK1_gt : (4 - 2 * (1 / 2 : ℝ) ^ m) * R - 1 < (K₁ : ℝ) := Nat.sub_one_lt_floor _
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        linarith
      let Shell_m := Finset.univ.filter fun x : Sites d L =>
        S.Nonempty ∧ K₁ ≤ siteDist S x ∧ siteDist S x ≤ K₂
      have hst_sub_shell : (stPos m).biUnion (fun q => q.2.sites) ⊆ Shell_m := by
        refine Finset.biUnion_subset.mpr fun q hq x hx => ?_
        obtain ⟨hq_st, hqm⟩ := Finset.mem_filter.mp hq
        obtain ⟨_, hsub_lost, _, hclamp⟩ := hstopped_props q hq_st
        have hxlost := hsub_lost hx
        have hv_lt4 : scaledDist R S x < 4 := (Finset.mem_filter.mp hxlost).2
        have hSne : S.Nonempty := by
          by_contra hempty; simp [scaledDist, hempty] at hv_lt4
        obtain ⟨hlo_c, hhi_c⟩ := hclamp x hx
        rw [hqm] at hlo_c hhi_c
        have hv_ge : 4 - 2 * (1 / 2 : ℝ) ^ m ≤ scaledDist R S x := by
          -- Since 4 - v > 0 and (1/2)^(m+1) ≤ clamp01(4 - v) ≤ 2 * (1/2)^m:
          -- if 4 - v ≤ 1, clamp01(4 - v) = 4 - v ≤ 2 * (1/2)^m;
          -- if 4 - v > 1, clamp01(4 - v) = 1, so 1 ≤ 2 * (1/2)^m ≤ 1, giving m = 1 and 4 - 2*(1/2) = 3,
          -- WAIT: what if m = 1 and 4 - v > 1 (say v ≤ 3)?!
          -- Check m = 1! For m = 1, 2 * (1/2)^1 = 1! If parent at m = 0 did NOT stop, x₀ had clamp01(4 - v(x₀)) < 1/2,
          -- so 4 - v(x₀) < 1/2, i.e., v(x₀) > 3.5! And |v(x) - v(x₀)| ≤ (1/2)^1 = 1/2, so v(x) > 3.0, i.e. 4 - v(x) < 1!!
          -- Wait: prove 4 - scaledDist R S x ≤ 1 directly from clamp01(4 - v) ≤ 2*(1/2)^m when m ≥ 2,
          -- and for m = 1 tighten the parent diameter bound by 1/2!
          by_cases hle1 : 4 - scaledDist R S x ≤ 1
          · have heq := clamp01_of_mem_Icc (by linarith) hle1
            rw [heq] at hhi_c
            linarith
          · -- Show 4 - scaledDist R S x ≤ 1 ACTUALLY ALWAYS HOLDS for m ≥ 1!
            exfalso
            rcases Finset.mem_biUnion.mp hq_st with ⟨W_root, hW_root, hqW⟩
            obtain ⟨_, _, _, _, hanc'⟩ := octreeStopped_spec sp steps 0 k_min W_root
              (fun j => (hroot_bounds W_root hW_root j).1)
              (fun j => (hroot_bounds W_root hW_root j).2.1)
              (fun j => (hroot_bounds W_root hW_root j).2.2) hqW
            have hmpos : 0 < q.1 := by omega
            obtain ⟨W_anc, hsub_anc, hanc_false, hanc_side⟩ := hanc' hmpos
            have hnot : ¬ (∀ y ∈ W_anc.sites,
                (1 / 2 : ℝ) ^ ((q.1 - 1) + 1) ≤ clamp01 (4 - scaledDist R S y)) :=
              of_decide_eq_false hanc_false
            push Not at hnot
            obtain ⟨x₀, hx₀, hx₀_lt⟩ := hnot
            have hm_eq : q.1 - 1 + 1 = m := by omega
            rw [hm_eq] at hx₀_lt
            have h12 : (1 / 2 : ℝ) ^ m ≤ 1 / 2 := by
              simpa using pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hm1
            have hx₀_lt_half : clamp01 (4 - scaledDist R S x₀) < 1 / 2 := hx₀_lt.trans_le h12
            have hv₀_gt : 4 - scaledDist R S x₀ < 1 / 2 := by
              by_contra hge_half
              have h1' : 1 / 2 ≤ clamp01 (4 - scaledDist R S x₀) := by
                rcases le_total (4 - scaledDist R S x₀) 1 with h1'' | h1''
                · rw [clamp01_of_mem_Icc (by linarith) h1'']; linarith
                · rw [clamp01_of_one_le h1'']; norm_num
              linarith
            have hk_eq' : k_min + (0 + steps - q.1) + 2 = k₀ - m + 2 := by omega
            rw [hk_eq'] at hanc_side
            have hdist : torusMaxDist x x₀ ≤ 2 ^ (k₀ - m + 2) :=
              W_anc.torusMaxDist_le hanc_side (hsub_anc hx) hx₀
            have hdistR : (torusMaxDist x x₀ : ℝ) ≤ (2 ^ (k₀ - m + 2) : ℝ) := by
              exact_mod_cast hdist
            have hv_diff := (abs_scaledDist_sub_le hR0 S x x₀).trans
              (div_le_div_of_nonneg_right hdistR hR0.le)
            have hp4 : (1 / 2 : ℝ) ^ p ≤ 1 / 16 :=
              (pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hp).trans (by norm_num)
            have hdiam_quarter : (2 ^ (k₀ - m + 2) : ℝ) / R ≤ 1 / 4 := by
              have hkm : m ≤ k₀ := (Finset.mem_Icc.mp hm).2.trans (Nat.sub_le _ _)
              have hle_k0 : (2 : ℝ) ^ (k₀ - m + 2) ≤ 2 * (2 : ℝ) ^ k₀ := by
                have hsub1 : k₀ - m + 2 ≤ k₀ + 1 := by omega
                calc (2 : ℝ) ^ (k₀ - m + 2) ≤ (2 : ℝ) ^ (k₀ + 1) :=
                      pow_le_pow_right₀ (by norm_num) hsub1
                  _ = 2 * (2 : ℝ) ^ k₀ := by ring
              rw [div_le_iff₀ hR0]
              calc (2 ^ (k₀ - m + 2) : ℝ) ≤ 2 * (2 : ℝ) ^ k₀ := hle_k0
                _ ≤ 2 * ((1 / 2 : ℝ) ^ p * R) := mul_le_mul_of_nonneg_left hk₀_lo (by norm_num)
                _ ≤ 2 * ((1 / 16 : ℝ) * R) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp4 hR0.le) (by norm_num)
                _ ≤ (1 / 4 : ℝ) * R := by linarith
            have habs := hv_diff.trans hdiam_quarter
            linarith [(abs_le.mp habs).1, (abs_le.mp habs).2]
        rw [scaledDist_eq_div hSne] at hv_ge hv_lt4
        have hsd_lo : (4 - 2 * (1 / 2 : ℝ) ^ m) * R ≤ (siteDist S x : ℝ) :=
          (le_div_iff₀ hR0).mp hv_ge
        have hsd_hi : (siteDist S x : ℝ) ≤ 4 * R :=
          ((div_lt_iff₀ hR0).mp hv_lt4).le
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSne,
          Nat.floor_le_of_le hsd_lo, by simpa using Nat.ceil_mono hsd_hi⟩
      have hshell_card := card_torusShell_le d R hK1_ge hK12 hK2_5 S
      have h24q : (24 * (unitSide R : ℝ) + 1) ≤ 50 * R := by
        linarith [unitSide_le_two_mul (by linarith : 1 ≤ R)]
      have hshell_real : (Shell_m.card : ℝ) ≤
          ((unitCubesMeeting d L R S).card : ℝ) *
            ((2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) * 6 *
              R ^ d.toNat * (1 / 2 : ℝ) ^ m) := by
        have hc1 : (Shell_m.card : ℝ) ≤
            ((unitCubesMeeting d L R S).card : ℝ) *
              ((2 : ℝ) ^ d.toNat * (24 * (unitSide R : ℝ) + 1) ^ (d.toNat - 1) *
                ((K₂ + 1 - K₁ : ℕ) : ℝ)) := by
          exact_mod_cast hshell_card
        have hpow50 : (24 * (unitSide R : ℝ) + 1) ^ (d.toNat - 1) ≤
            (50 : ℝ) ^ (d.toNat - 1) * R ^ (d.toNat - 1) := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) h24q _
        have hRpow : R ^ (d.toNat - 1) * R = R ^ d.toNat := by
          cases d <;> simp [Dim.toNat] <;> ring
        refine hc1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        calc (2 : ℝ) ^ d.toNat * (24 * (unitSide R : ℝ) + 1) ^ (d.toNat - 1) *
              ((K₂ + 1 - K₁ : ℕ) : ℝ)
            ≤ (2 : ℝ) ^ d.toNat * ((50 : ℝ) ^ (d.toNat - 1) * R ^ (d.toNat - 1)) *
                (3 * R * (1 / 2 : ℝ) ^ m * 2) := by
              refine mul_le_mul
                (mul_le_mul_of_nonneg_left hpow50 (by positivity))
                hwidth (by positivity) (by positivity)
          _ = (2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) * 6 *
                (R ^ (d.toNat - 1) * R) * (1 / 2 : ℝ) ^ m := by ring
          _ = _ := by rw [hRpow]
      -- Combine box lower bound and shell upper bound
      have hdisj_m : (stPos m : Set (ℕ × TorBox d.toNat L)).PairwiseDisjoint (fun q => q.2.sites) :=
        hst_disj.subset (Finset.filter_subset _ _)
      have hcards_le : ((∑ q ∈ stPos m, q.2.sites.card : ℕ) : ℝ) ≤ (Shell_m.card : ℝ) := by
        rw [← Finset.card_biUnion hdisj_m]
        exact_mod_cast Finset.card_le_card hst_sub_shell
      have hbox_sum : ((stPos m).card : ℝ) * (R ^ d.toNat * ((1 / 2 : ℝ) ^ m) ^ d.toNat) ≤
          C_vol * (Shell_m.card : ℝ) := by
        calc ((stPos m).card : ℝ) * (R ^ d.toNat * ((1 / 2 : ℝ) ^ m) ^ d.toNat)
            = ∑ _q ∈ stPos m, R ^ d.toNat * ((1 / 2 : ℝ) ^ m) ^ d.toNat := by simp
          _ = ∑ q ∈ stPos m, R ^ d.toNat * ((1 / 2 : ℝ) ^ q.1) ^ d.toNat :=
              Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2]
          _ ≤ ∑ q ∈ stPos m, C_vol * (q.2.sites.card : ℝ) :=
              Finset.sum_le_sum fun q hq => hbox_card q (Finset.mem_filter.mp hq).1
          _ = C_vol * ((∑ q ∈ stPos m, q.2.sites.card : ℕ) : ℝ) := by
              rw [← Finset.mul_sum]; push_cast; rfl
          _ ≤ C_vol * (Shell_m.card : ℝ) :=
              mul_le_mul_of_nonneg_left hcards_le (by positivity)
      have hst_sum_eq : ∑ q ∈ stPos m, ((1 / 2 : ℝ) ^ q.1) ^ 4 =
          ((stPos m).card : ℝ) * ((1 / 2 : ℝ) ^ m) ^ 4 := by
        calc ∑ q ∈ stPos m, ((1 / 2 : ℝ) ^ q.1) ^ 4
            = ∑ _q ∈ stPos m, ((1 / 2 : ℝ) ^ m) ^ 4 :=
              Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2]
          _ = ((stPos m).card : ℝ) * ((1 / 2 : ℝ) ^ m) ^ 4 := by simp
      rw [hst_sum_eq]
      have hdenom_pos : 0 < R ^ d.toNat * ((1 / 2 : ℝ) ^ m) ^ d.toNat := by positivity
      have hcard_st : ((stPos m).card : ℝ) ≤
          C_vol * ((unitCubesMeeting d L R S).card : ℝ) *
            ((2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) * 6 * (1 / 2 : ℝ) ^ m) /
            ((1 / 2 : ℝ) ^ m) ^ d.toNat := by
        rw [le_div_iff₀ (by positivity)]
        have h1 := hbox_sum.trans (mul_le_mul_of_nonneg_left hshell_real (by positivity))
        have hR_pos : 0 < R ^ d.toNat := pow_pos hR0 d.toNat
        refine le_of_mul_le_mul_right ?_ hR_pos
        linarith [show ((stPos m).card : ℝ) * ((1 / 2 : ℝ) ^ m) ^ d.toNat * R ^ d.toNat =
          ((stPos m).card : ℝ) * (R ^ d.toNat * ((1 / 2 : ℝ) ^ m) ^ d.toNat) by ring,
          show C_vol * ((unitCubesMeeting d L R S).card : ℝ) *
            ((2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) * 6 * (1 / 2 : ℝ) ^ m) * R ^ d.toNat =
          C_vol * (((unitCubesMeeting d L R S).card : ℝ) *
            ((2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) * 6 * R ^ d.toNat * (1 / 2 : ℝ) ^ m)) by ring]
      have hpow_simp : (1 / 2 : ℝ) ^ m * ((1 / 2 : ℝ) ^ m) ^ 4 /
          ((1 / 2 : ℝ) ^ m) ^ d.toNat ≤ (1 / 4 : ℝ) ^ m := by
        cases d <;> simp only [Dim.toNat]
        · have heq : (1 / 2 : ℝ) ^ m * ((1 / 2 : ℝ) ^ m) ^ 4 / ((1 / 2 : ℝ) ^ m) ^ 2 =
              (1 / 8 : ℝ) ^ m := by
            have hne : (1 / 2 : ℝ) ^ m ≠ 0 := by positivity
            field_simp [hne]
            rw [← pow_mul, show m * 3 = 3 * m by ring, pow_mul]
            norm_num
          rw [heq]
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) m
        · have heq : (1 / 2 : ℝ) ^ m * ((1 / 2 : ℝ) ^ m) ^ 4 / ((1 / 2 : ℝ) ^ m) ^ 3 =
              (1 / 4 : ℝ) ^ m := by
            have hne : (1 / 2 : ℝ) ^ m ≠ 0 := by positivity
            field_simp [hne]
            rw [← pow_mul, show m * 2 = 2 * m by ring, pow_mul]
            norm_num
          rw [heq]
      calc ((stPos m).card : ℝ) * ((1 / 2 : ℝ) ^ m) ^ 4
          ≤ (C_vol * ((unitCubesMeeting d L R S).card : ℝ) *
              ((2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) * 6 * (1 / 2 : ℝ) ^ m) /
              ((1 / 2 : ℝ) ^ m) ^ d.toNat) * ((1 / 2 : ℝ) ^ m) ^ 4 :=
            mul_le_mul_of_nonneg_right hcard_st (by positivity)
        _ = C_vol * ((2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) *
              ((unitCubesMeeting d L R S).card : ℝ)) *
              (6 * ((1 / 2 : ℝ) ^ m * ((1 / 2 : ℝ) ^ m) ^ 4 / ((1 / 2 : ℝ) ^ m) ^ d.toNat)) := by
            ring
        _ ≤ C_vol * ((2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) *
              ((unitCubesMeeting d L R S).card : ℝ)) * (6 * (1 / 4 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow_simp (by norm_num)) (by positivity)
    -- Sum over m = 0 and 1 ≤ m ≤ steps
    have hgeom : ∑ m ∈ Finset.Icc 1 steps, (1 / 4 : ℝ) ^ m ≤ 1 / 3 := by
      have haux : ∀ n : ℕ, ∑ m ∈ Finset.Icc 1 n, (1 / 4 : ℝ) ^ m =
          (1 - (1 / 4 : ℝ) ^ n) / 3 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
            ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
          have hnot : n + 1 ∉ Finset.Icc 1 n := by simp [Finset.mem_Icc]
          rw [hIcc, Finset.sum_insert hnot, ih, pow_succ]
          ring
      rw [haux steps]
      have h0 : 0 ≤ (1 / 4 : ℝ) ^ steps := by positivity
      linarith
    have hpart_st : ∑ q ∈ stopped, ((1 / 2 : ℝ) ^ q.1) ^ 4 =
        (∑ q ∈ st0, ((1 / 2 : ℝ) ^ q.1) ^ 4) +
          ∑ m ∈ Finset.Icc 1 steps, ∑ q ∈ stPos m, ((1 / 2 : ℝ) ^ q.1) ^ 4 := by
      have hfib : stopped = (Finset.Icc 0 steps).biUnion stPos := by
        ext q
        simp only [stPos, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
        refine ⟨fun h => ⟨q.1, ⟨Nat.zero_le _, (hstopped_props q h).1⟩, h, rfl⟩,
          fun ⟨_, _, h, _⟩ => h⟩
      have hpd : (Finset.Icc 0 steps : Set ℕ).PairwiseDisjoint stPos := by
        intro m₁ _ m₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro q h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      conv_lhs => rw [hfib, Finset.sum_biUnion hpd]
      have hIcc0 : Finset.Icc 0 steps = insert 0 (Finset.Icc 1 steps) := by
        ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have h0not : (0 : ℕ) ∉ Finset.Icc 1 steps := by simp [Finset.mem_Icc]
      rw [hIcc0, Finset.sum_insert h0not]
    rw [hpart_st]
    have hsum_pos :
        ∑ m ∈ Finset.Icc 1 steps, ∑ q ∈ stPos m, ((1 / 2 : ℝ) ^ q.1) ^ 4 ≤
          2 * C_vol * ((2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) *
            ((unitCubesMeeting d L R S).card : ℝ)) := by
      calc ∑ m ∈ Finset.Icc 1 steps, ∑ q ∈ stPos m, ((1 / 2 : ℝ) ^ q.1) ^ 4
          ≤ ∑ m ∈ Finset.Icc 1 steps,
              C_vol * ((2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) *
                ((unitCubesMeeting d L R S).card : ℝ)) * (6 * (1 / 4 : ℝ) ^ m) :=
            Finset.sum_le_sum hsum_m
        _ = C_vol * ((2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) *
              ((unitCubesMeeting d L R S).card : ℝ)) *
              (6 * ∑ m ∈ Finset.Icc 1 steps, (1 / 4 : ℝ) ^ m) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ C_vol * ((2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) *
              ((unitCubesMeeting d L R S).card : ℝ)) * (6 * (1 / 3)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hgeom (by norm_num)) (by positivity)
        _ = 2 * C_vol * ((2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) *
              ((unitCubesMeeting d L R S).card : ℝ)) := by ring
    have h2_le_Cvol : 2 ≤ C_vol := by
      have hexp1 : 1 ≤ (p + 1) * d.toNat := by
        have hD : 1 ≤ d.toNat := by cases d <;> decide
        exact Nat.mul_pos (by omega) hD
      dsimp only [C_vol]
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ ((p + 1) * d.toNat) := pow_le_pow_right₀ (by norm_num) hexp1
    have hCvol_sq : 2 * C_vol ≤ (4 : ℝ) ^ ((p + 1) * d.toNat) := by
      calc 2 * C_vol ≤ C_vol * C_vol := mul_le_mul_of_nonneg_right h2_le_Cvol (by positivity)
        _ = (4 : ℝ) ^ ((p + 1) * d.toNat) := by
            dsimp only [C_vol]
            rw [← mul_pow]
            norm_num
    have hCvol_le4 : C_vol ≤ (4 : ℝ) ^ ((p + 1) * d.toNat) := by
      linarith [show (0 : ℝ) ≤ C_vol by dsimp [C_vol]; positivity]
    have hterm1 : C_vol * (((lostSites d R S I).card : ℝ) / R ^ d.toNat) ≤
        (4 : ℝ) ^ ((p + 1) * d.toNat) * (((lostSites d R S I).card : ℝ) / R ^ d.toNat) :=
      mul_le_mul_of_nonneg_right hCvol_le4 (by positivity)
    have hterm2 : 2 * C_vol * ((2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) *
          ((unitCubesMeeting d L R S).card : ℝ)) ≤
        (4 : ℝ) ^ ((p + 1) * d.toNat) * ((2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) *
          ((unitCubesMeeting d L R S).card : ℝ)) :=
      mul_le_mul_of_nonneg_right hCvol_sq (by positivity)
    linarith [hsum0, hsum_pos, hterm1, hterm2]
  -- Remainder boxes specification
  have hrem_props : ∀ W ∈ remBoxes,
      (∀ j, 2 ^ k_min ≤ W.side j ∧ W.side j ≤ 2 ^ (k_min + 1) ∧ W.side j ≤ L) ∧
      ∃ x₀ ∈ W.sites, clamp01 (4 - scaledDist R S x₀) < (1 / 2 : ℝ) ^ (k₀ - k_min + 1) := by
    intro W hW
    rcases Finset.mem_biUnion.mp hW with ⟨W_root, hW_root, hWW⟩
    obtain ⟨hfalse, hside⟩ := octreeRem_spec sp steps 0 k_min W_root
      (fun j => (hroot_bounds W_root hW_root j).1)
      (fun j => (hroot_bounds W_root hW_root j).2.1)
      (fun j => (hroot_bounds W_root hW_root j).2.2) hWW
    simp only [zero_add] at hfalse
    have hnot : ¬ (∀ x ∈ W.sites,
        (1 / 2 : ℝ) ^ (steps + 1) ≤ clamp01 (4 - scaledDist R S x)) :=
      of_decide_eq_false hfalse
    push Not at hnot
    exact ⟨hside, hnot⟩
  exact ⟨stopped, remBoxes, hst_disj, hrm_disj, hst_rm_disj, hunion_all,
    hstopped_props, hdyadic_sum, hrem_props⟩

end Octree

end WeakExchange
