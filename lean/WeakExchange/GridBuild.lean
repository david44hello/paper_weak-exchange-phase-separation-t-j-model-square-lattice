-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GridBuild1D
public import WeakExchange.ScaledPrice
import Mathlib

/-!
# Symmetric product cutoffs and grid existence in dimensions 2 and 3

Factorized cosine-sine cutoffs on `(ZMod L)^d` built from the one-dimensional
periodic ramp in `WeakExchange.GridBuild1D`. Both dimensions `d = 2` and `d = 3`
share the same definitions.

Main results:
* `symGrid`: explicit `Grid d L q` with symmetric product cutoffs for `2 * q ≤ L` and `q ∣ L`.
* `grid_nonempty`: `Nonempty (Grid d L q)` for `4 * q ≤ L` and `q ∣ L` (and more generally `q ∣ L`).
* `blockCutoff`, `blockCutoff_sq_eq_sum`, `blockCutoff_partition`: coarser block cutoffs
  whose squares sum the base cube cutoffs inside each block.
* `faceLayer`, `card_faceLayer_le`, `card_faceLayer_le_sq`, `blockCutoff_rel`: outer face
  localization of thickness one outside which `χ y ≤ 2 * χ x` holds along every torus bond,
  together with direct price bounds via `Price.lean` and `ScaledPrice.lean`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

/-- Symmetric product cutoff for a base cube `[a, a + q)^d` on the torus. -/
def gridCutoff (d : Dim) (L q : ℕ) (a x : Sites d L) : ℝ :=
  ∏ i : Fin d.toNat, cutoff1D L q (a i) (x i)

/-- Symmetric product cutoff for a block `[a, a + b)^d` with transition layers
of width `q / 4` matching the base grid of side `q`. -/
def blockCutoff (d : Dim) (L q b : ℕ) (a x : Sites d L) : ℝ :=
  ∏ i : Fin d.toNat, blockCutoff1D L q b (a i) (x i)

/-- Coordinate-`j` outer boundary slice of a block cutoff `[a, a + b)^d`. -/
def faceSlice (d : Dim) (L q b : ℕ) [NeZero L] (a : Sites d L) (j : Fin d.toNat) :
    Finset (Sites d L) :=
  if L ≤ b then ∅
  else Fintype.piFinset
    (Function.update (fun i : Fin d.toNat => supp1D L b (q / 4) (a i)) j (face1D L q b (a j)))

/-- Thin outer boundary shell outside which `χ y ≤ 2 * χ x` holds on every torus bond. -/
def faceLayer (d : Dim) (L q b : ℕ) [NeZero L] (a : Sites d L) : Finset (Sites d L) :=
  Finset.univ.biUnion (faceSlice d L q b a)

section BasicHelpers

lemma dim_two_le (d : Dim) : 2 ≤ d.toNat := by
  cases d <;> decide

lemma pos_of_dvd_torus {L q : ℕ} [NeZero L] (hL : q ∣ L) : 0 < q :=
  Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_dvd_iff] at hL
    exact NeZero.ne L hL

lemma corners_eq_piFinset (d : Dim) (L q : ℕ) [NeZero L] :
    corners d L q = Fintype.piFinset fun _ : Fin d.toNat => corners1D L q := by
  ext z
  simp [corners, corners1D, Fintype.mem_piFinset]

lemma card_corners (d : Dim) {L q : ℕ} [NeZero L] (hL : q ∣ L) :
    (corners d L q).card = (L / q) ^ d.toNat := by
  have hq := pos_of_dvd_torus hL
  rw [corners_eq_piFinset, Fintype.card_piFinset_const, card_corners1D hq hL]

lemma torusGraph_degLe (D L : ℕ) [NeZero L] : DegLe (torusGraph D L) (2 * D) := by
  intro x
  let pos : Finset (Site D L) := (Finset.univ : Finset (Fin D)).image fun j => x + Pi.single j 1
  let neg : Finset (Site D L) := (Finset.univ : Finset (Fin D)).image fun j => x - Pi.single j 1
  refine (Finset.card_le_card (t := pos ∪ neg) ?_).trans ?_
  · intro y hy
    obtain ⟨_, j, h | h⟩ := (Finset.mem_filter.mp hy).2
    · exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h.symm⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩)
      rw [h, add_sub_cancel_right]
  · refine (Finset.card_union_le pos neg).trans ?_
    have hp : pos.card ≤ D := Finset.card_image_le.trans (by simp)
    have hn : neg.card ≤ D := Finset.card_image_le.trans (by simp)
    omega

private lemma adj_coord_step {D L : ℕ} {x y : Site D L}
    (hadj : (torusGraph D L).Adj x y) :
    ∃ j : Fin D, (y j = x j + 1 ∨ x j = y j + 1) ∧ ∀ i : Fin D, i ≠ j → y i = x i := by
  obtain ⟨_, j, h | h⟩ := hadj
  · refine ⟨j, Or.inl ?_, fun i hij => ?_⟩
    · simp [h]
    · simp [h, Pi.single_eq_of_ne hij]
  · refine ⟨j, Or.inr ?_, fun i hij => ?_⟩
    · simp [h]
    · simp [h, Pi.single_eq_of_ne hij]

end BasicHelpers

section ProductGrid
variable {d : Dim} {L q b : ℕ} [NeZero L]

lemma blockCutoff_self (hL : q ∣ L) (h2q : 2 * q ≤ L) (a x : Sites d L) :
    blockCutoff d L q q a x = gridCutoff d L q a x := by
  have hq := pos_of_dvd_torus hL
  unfold blockCutoff gridCutoff
  exact Finset.prod_congr rfl fun i _ => blockCutoff1D_self h2q hq (a i) (x i)

/-- Reflection symmetry of the product cutoff across the center of `[a, a + q)^d`. -/
lemma gridCutoff_symm (hL : q ∣ L) (h2q : 2 * q ≤ L) (a u : Sites d L) :
    gridCutoff d L q a (fun i => a i + (((q - 1 : ℕ) : ZMod L) - u i)) =
      gridCutoff d L q a (fun i => a i + u i) := by
  have hq := pos_of_dvd_torus hL
  unfold gridCutoff
  exact Finset.prod_congr rfl fun i _ => cutoff1D_symm hq h2q (a i) (u i)

/-- Reflection symmetry of the product cutoff in any single coordinate direction. -/
lemma gridCutoff_symm_coord (hL : q ∣ L) (h2q : 2 * q ≤ L)
    (a x : Sites d L) (j : Fin d.toNat) :
    gridCutoff d L q a (Function.update x j (a j + (((q - 1 : ℕ) : ZMod L) - (x j - a j)))) =
      gridCutoff d L q a x := by
  have hq := pos_of_dvd_torus hL
  unfold gridCutoff
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hij : i = j
  · subst hij
    rw [Function.update_self]
    simpa only [add_sub_cancel] using cutoff1D_symm hq h2q (a i) (x i - a i)
  · rw [Function.update_of_ne hij]

lemma blockCutoff_mem_Icc (hqb : q ∣ b) (hbL : b ∣ L) (a x : Sites d L) :
    blockCutoff d L q b a x ∈ Set.Icc (0 : ℝ) 1 := by
  have hq := pos_of_dvd_torus (hqb.trans hbL)
  unfold blockCutoff
  refine ⟨Finset.prod_nonneg fun i _ => (blockCutoff1D_mem_Icc hq hqb hbL (a i) (x i)).1,
    Finset.prod_le_one₀ (fun i _ => (blockCutoff1D_mem_Icc hq hqb hbL (a i) (x i)).1)
      (fun i _ => (blockCutoff1D_mem_Icc hq hqb hbL (a i) (x i)).2)⟩

lemma gridCutoff_mem_Icc (hL : q ∣ L) (h2q : 2 * q ≤ L) (a x : Sites d L) :
    gridCutoff d L q a x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← blockCutoff_self hL h2q]
  exact blockCutoff_mem_Icc (dvd_refl q) hL a x

lemma blockCutoff_regular (hqb : q ∣ b) (hbL : b ∣ L) (a x y : Sites d L)
    (hadj : (torusGraph d.toNat L).Adj x y) :
    |blockCutoff d L q b a x - blockCutoff d L q b a y| ≤ 8 / (q : ℝ) := by
  have hq := pos_of_dvd_torus (hqb.trans hbL)
  obtain ⟨j, hstep, hother⟩ := adj_coord_step hadj
  unfold blockCutoff
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hrest_eq : ∏ i ∈ Finset.univ.erase j, blockCutoff1D L q b (a i) (y i) =
      ∏ i ∈ Finset.univ.erase j, blockCutoff1D L q b (a i) (x i) :=
    Finset.prod_congr rfl fun i hi => by rw [hother i (Finset.ne_of_mem_erase hi)]
  rw [hrest_eq, ← sub_mul, abs_mul]
  set P := ∏ i ∈ Finset.univ.erase j, blockCutoff1D L q b (a i) (x i)
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ =>
    (blockCutoff1D_mem_Icc hq hqb hbL (a i) (x i)).1
  have hP1 : P ≤ 1 := Finset.prod_le_one₀
    (fun i _ => (blockCutoff1D_mem_Icc hq hqb hbL (a i) (x i)).1)
    (fun i _ => (blockCutoff1D_mem_Icc hq hqb hbL (a i) (x i)).2)
  rw [abs_of_nonneg hP0]
  refine (mul_le_of_le_one_right (abs_nonneg _) hP1).trans ?_
  rcases hstep with hyx | hxy
  · rw [hyx, abs_sub_comm]
    exact blockCutoff1D_step hq hqb hbL (a j) (x j)
  · rw [hxy]
    exact blockCutoff1D_step hq hqb hbL (a j) (y j)

lemma gridCutoff_regular (hL : q ∣ L) (h2q : 2 * q ≤ L) (a x y : Sites d L)
    (hadj : (torusGraph d.toNat L).Adj x y) :
    |gridCutoff d L q a x - gridCutoff d L q a y| ≤ 8 / (q : ℝ) := by
  rw [← blockCutoff_self hL h2q, ← blockCutoff_self hL h2q]
  exact blockCutoff_regular (dvd_refl q) hL a x y hadj

lemma gridCutoff_partition (hL : q ∣ L) (h2q : 2 * q ≤ L) (x : Sites d L) :
    ∑ a ∈ corners d L q, gridCutoff d L q a x ^ 2 = 1 := by
  have hq := pos_of_dvd_torus hL
  calc ∑ a ∈ corners d L q, gridCutoff d L q a x ^ 2
      = ∑ a ∈ Fintype.piFinset (fun _ : Fin d.toNat => corners1D L q),
          ∏ i : Fin d.toNat, cutoff1D L q (a i) (x i) ^ 2 := by
        rw [corners_eq_piFinset]
        refine Finset.sum_congr rfl fun a _ => ?_
        unfold gridCutoff
        rw [← Finset.prod_pow]
    _ = ∏ i : Fin d.toNat, ∑ c ∈ corners1D L q, cutoff1D L q c (x i) ^ 2 :=
        Finset.sum_prod_piFinset (corners1D L q) (fun i c => cutoff1D L q c (x i) ^ 2)
    _ = 1 := Finset.prod_eq_one fun i _ => cutoff1D_partition hq hL h2q (x i)

/-- Mass identity via translation invariance across corner orbits and pointwise partition,
with no evaluation of trigonometric sums. -/
lemma gridCutoff_mass (hL : q ∣ L) (h2q : 2 * q ≤ L) (a : Sites d L) :
    ∑ x : Sites d L, gridCutoff d L q a x ^ 2 = (q : ℝ) ^ d.toNat := by
  have hq := pos_of_dvd_torus hL
  have htrans : ∀ c : Sites d L,
      ∑ x : Sites d L, gridCutoff d L q c x ^ 2 =
        ∑ u : Sites d L, gridCutoff d L q 0 u ^ 2 := by
    intro c
    have hrewrite : ∀ x : Sites d L, gridCutoff d L q c x = gridCutoff d L q 0 (x - c) := by
      intro x
      unfold gridCutoff cutoff1D
      refine Finset.prod_congr rfl fun i _ => ?_
      simp
    simp_rw [hrewrite]
    have hcomp := (Equiv.subRight c).sum_comp (fun u : Sites d L => gridCutoff d L q 0 u ^ 2)
    simpa only [Equiv.subRight_apply] using hcomp
  have htot : ∑ c ∈ corners d L q, ∑ x : Sites d L, gridCutoff d L q c x ^ 2 =
      (L : ℝ) ^ d.toNat := by
    rw [Finset.sum_comm]
    calc ∑ x : Sites d L, ∑ c ∈ corners d L q, gridCutoff d L q c x ^ 2
        = ∑ _x : Sites d L, (1 : ℝ) :=
            Finset.sum_congr rfl fun x _ => gridCutoff_partition hL h2q x
      _ = (L : ℝ) ^ d.toNat := by simp [Sites, Site, ZMod.card]
  have hconst : ∑ c ∈ corners d L q, ∑ x : Sites d L, gridCutoff d L q c x ^ 2 =
      (((L / q) ^ d.toNat : ℕ) : ℝ) * ∑ u : Sites d L, gridCutoff d L q 0 u ^ 2 := by
    calc ∑ c ∈ corners d L q, ∑ x : Sites d L, gridCutoff d L q c x ^ 2
        = ∑ _c ∈ corners d L q, ∑ u : Sites d L, gridCutoff d L q 0 u ^ 2 :=
            Finset.sum_congr rfl fun c _ => htrans c
      _ = _ := by rw [Finset.sum_const, card_corners d hL, nsmul_eq_mul]
  have hLq_pos : 0 < L / q := Nat.div_pos (Nat.le_of_dvd (NeZero.pos L) hL) hq
  have hcard_ne : (((L / q) ^ d.toNat : ℕ) : ℝ) ≠ 0 := by positivity
  have hL_pow : (L : ℝ) ^ d.toNat =
      (((L / q) ^ d.toNat : ℕ) : ℝ) * (q : ℝ) ^ d.toNat := by
    push_cast
    rw [← mul_pow]
    congr 1
    exact_mod_cast (Nat.div_mul_cancel hL).symm
  rw [htrans a]
  apply mul_left_cancel₀ hcard_ne
  rw [← hconst, htot, hL_pow]

lemma gridCutoff_onCube (hL : q ∣ L) (h2q : 2 * q ≤ L) (a x : Sites d L)
    (hx : x ∈ cube q a) :
    1 / (2 : ℝ) ^ d.toNat ≤ gridCutoff d L q a x ^ 2 := by
  have hq := pos_of_dvd_torus hL
  have hx' := (Finset.mem_filter.mp hx).2
  unfold gridCutoff
  rw [← Finset.prod_pow]
  calc 1 / (2 : ℝ) ^ d.toNat
      = ((1 : ℝ) / 2) ^ d.toNat := (one_div_pow (2 : ℝ) d.toNat).symm
    _ = ∏ _i : Fin d.toNat, ((1 : ℝ) / 2) := by simp
    _ ≤ ∏ i : Fin d.toNat, cutoff1D L q (a i) (x i) ^ 2 :=
        Finset.prod_le_prod₀ (fun _ _ => by norm_num)
          (fun i _ => cutoff1D_on_interval hq h2q (a i) (x i) (hx' i))

lemma gridCutoff_support (hL : q ∣ L) (h2q : 2 * q ≤ L) (a x : Sites d L)
    (hne : gridCutoff d L q a x ≠ 0) :
    ∃ y ∈ cube q a, 4 * torusMaxDist x y ≤ q := by
  have hq := pos_of_dvd_torus hL
  unfold gridCutoff at hne
  rw [Finset.prod_ne_zero_iff] at hne
  choose y hy_in hy_dist using fun i : Fin d.toNat =>
    cutoff1D_support hq h2q (a i) (x i) (hne i (Finset.mem_univ i))
  refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_in⟩, ?_⟩
  have hsup : torusMaxDist x y ≤ q / 4 := by
    unfold torusMaxDist
    exact Finset.sup_le fun i _ => hy_dist i
  omega

lemma gridCutoff_overlap (hL : q ∣ L) (h2q : 2 * q ≤ L) (x : Sites d L) :
    ((corners d L q).filter fun a => gridCutoff d L q a x ≠ 0).card ≤ 2 ^ d.toNat := by
  have hq := pos_of_dvd_torus hL
  have heq : ((corners d L q).filter fun a => gridCutoff d L q a x ≠ 0) =
      Fintype.piFinset (fun i : Fin d.toNat =>
        (corners1D L q).filter fun c => cutoff1D L q c (x i) ≠ 0) := by
    ext a
    simp only [Finset.mem_filter, corners_eq_piFinset, Fintype.mem_piFinset,
      gridCutoff, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left, forall_and]
  rw [heq, Fintype.card_piFinset]
  calc ∏ i : Fin d.toNat, ((corners1D L q).filter fun c => cutoff1D L q c (x i) ≠ 0).card
      ≤ ∏ _i : Fin d.toNat, 2 := Finset.prod_le_prod fun i _ => cutoff1D_overlap hq hL h2q (x i)
    _ = 2 ^ d.toNat := by simp

/-- Explicit symmetric product-cutoff `Grid d L q` for `q ∣ L` and `2 * q ≤ L`. -/
def symGrid (d : Dim) (L q : ℕ) [NeZero L]
    (hL : q ∣ L) (h2q : 2 * q ≤ L) : Grid d L q where
  positive := pos_of_dvd_torus hL
  divides := hL
  χ := gridCutoff d L q
  range := fun a _ x => gridCutoff_mem_Icc hL h2q a x
  partition := gridCutoff_partition hL h2q
  mass := fun a _ => gridCutoff_mass hL h2q a
  onCube := fun a _ x hx => gridCutoff_onCube hL h2q a x hx
  support := fun a _ x hne => gridCutoff_support hL h2q a x hne
  overlap := gridCutoff_overlap hL h2q
  regular := fun a _ x y hadj => gridCutoff_regular hL h2q a x y hadj

/-- Trivial single-cube `Grid d L L` when `q = L`, completing all divisors `q ∣ L`. -/
def fullTorusGrid (d : Dim) (L : ℕ) [NeZero L] : Grid d L L where
  positive := NeZero.pos L
  divides := dvd_refl L
  χ := fun _ _ => 1
  range := fun _ _ _ => ⟨zero_le_one, le_rfl⟩
  partition := fun _ => by
    have h0 : corners d L L = {0} := by
      ext z
      simp only [corners, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        funext i
        have hz : (z i).val = 0 := Nat.eq_zero_of_dvd_of_lt (h i) (z i).val_lt
        exact (ZMod.val_eq_zero (z i)).mp hz
      · rintro rfl i
        simp
    rw [h0, Finset.sum_singleton, one_pow]
  mass := fun _ _ => by simp [Sites, Site, ZMod.card]
  onCube := fun _ _ _ _ => by
    rw [one_pow]
    exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by positivity)
  support := fun _ _ x _ =>
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => (x j - _).val_lt⟩, by
      have : torusMaxDist x x = 0 := by
        unfold torusMaxDist
        simp
      rw [this, mul_zero]
      exact Nat.zero_le L⟩
  overlap := fun _ => by
    have hsub : ((corners d L L).filter fun _ => (1 : ℝ) ≠ 0) ⊆ {0} := by
      intro z hz
      rw [Finset.mem_singleton]
      have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
      funext i
      exact (ZMod.val_eq_zero (z i)).mp (Nat.eq_zero_of_dvd_of_lt (h i) (z i).val_lt)
    exact (Finset.card_le_card hsub).trans
      (by rw [Finset.card_singleton]; exact Nat.one_le_two_pow)
  regular := fun _ _ _ _ _ => by
    simp only [sub_self, abs_zero]
    positivity

/-- Nonemptiness of `Grid d L q` under `4 * q ≤ L` and `q ∣ L`. -/
theorem grid_nonempty (d : Dim) (L q : ℕ) [NeZero L]
    (h4q : 4 * q ≤ L) (hL : q ∣ L) :
    Nonempty (Grid d L q) :=
  ⟨symGrid d L q hL (by omega)⟩

/-- Nonemptiness of `Grid d L q` under `2 * q ≤ L` and `q ∣ L`. -/
theorem grid_nonempty_of_two_mul_le (d : Dim) (L q : ℕ) [NeZero L]
    (h2q : 2 * q ≤ L) (hL : q ∣ L) :
    Nonempty (Grid d L q) :=
  ⟨symGrid d L q hL h2q⟩

/-- Nonemptiness of `Grid d L q` for every divisor `q ∣ L`. -/
theorem grid_nonempty_of_dvd (d : Dim) (L q : ℕ) [NeZero L] (hL : q ∣ L) :
    Nonempty (Grid d L q) := by
  by_cases h2q : 2 * q ≤ L
  · exact ⟨symGrid d L q hL h2q⟩
  · obtain ⟨k, hk⟩ := hL
    have hk0 : k ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hk
      exact NeZero.ne L hk
    have hk_lt2 : k < 2 := by
      by_contra hge
      have hge' : 2 ≤ k := by omega
      have hmul : 2 * q ≤ L := by
        calc 2 * q = q * 2 := mul_comm 2 q
        _ ≤ q * k := Nat.mul_le_mul_left q hge'
        _ = L := hk.symm
      exact h2q hmul
    have hk1 : k = 1 := by omega
    rw [hk1, mul_one] at hk
    rw [← hk]
    exact ⟨fullTorusGrid d L⟩

end ProductGrid

section BlockHierarchyAndPrice
variable {d : Dim} {L q b : ℕ} [NeZero L]

/-- A base cube `cube q c` with corner `c ∈ corners d L q` lies inside a coarser block
`cube b a` with corner `a ∈ corners d L b` if and only if `c ∈ cube b a`. -/
lemma cube_subset_cube_iff (hqb : q ∣ b) (hbL : b ∣ L)
    {a c : Sites d L} (ha : a ∈ corners d L b) (hc : c ∈ corners d L q) :
    cube q c ⊆ cube b a ↔ c ∈ cube b a := by
  have hL : q ∣ L := hqb.trans hbL
  have hq : 0 < q := pos_of_dvd_torus hL
  constructor
  · intro hsub
    apply hsub
    simp [cube, hq]
  · intro hc_in y hy
    simp only [cube, Finset.mem_filter, Finset.mem_univ, true_and] at hc_in hy ⊢
    intro j
    have ha_q : q ∣ (a j).val := hqb.trans ((Finset.mem_filter.mp ha).2 j)
    have hc_q : q ∣ (c j).val := (Finset.mem_filter.mp hc).2 j
    have hdvd : q ∣ (c j - a j).val := divides_difference hL hc_q ha_q
    have hlt_b : (c j - a j).val < b := hc_in j
    have hstep_b : (c j - a j).val + q ≤ b := by
      obtain ⟨k1, hk1⟩ := hdvd
      obtain ⟨k2, hk2⟩ := hqb
      have hlt' : q * k1 < q * k2 := by rw [← hk1, ← hk2]; exact hlt_b
      have hle' : k1 + 1 ≤ k2 := Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left hlt')
      calc (c j - a j).val + q = q * k1 + q := by rw [hk1]
      _ = q * (k1 + 1) := by ring
      _ ≤ q * k2 := Nat.mul_le_mul_left q hle'
      _ = b := hk2.symm
    have hb_le_L : b ≤ L := Nat.le_of_dvd (NeZero.pos L) hbL
    have hyc : (y j - c j).val < q := hy j
    have heq : y j - a j = (y j - c j) + (c j - a j) := by abel
    rw [heq, ZMod.val_add_of_lt (by omega)]
    omega

/-- Squaring a `d`-dimensional block cutoff equals the sum of squared base cube cutoffs
over all base cubes `Q ⊆ B`. -/
theorem blockCutoff_sq_eq_sum (h2q : 2 * q ≤ L) (hqb : q ∣ b) (hbL : b ∣ L)
    {a : Sites d L} (ha : a ∈ corners d L b) (x : Sites d L) :
    blockCutoff d L q b a x ^ 2 =
      ∑ c ∈ (corners d L q).filter (fun c => c ∈ cube b a), gridCutoff d L q c x ^ 2 := by
  have hL : q ∣ L := hqb.trans hbL
  have hq : 0 < q := pos_of_dvd_torus hL
  have hfilt : (corners d L q).filter (fun c => c ∈ cube b a) =
      Fintype.piFinset (fun i : Fin d.toNat =>
        (corners1D L q).filter (fun c => (c - a i).val < b)) := by
    ext c
    simp [corners_eq_piFinset, cube, Fintype.mem_piFinset, forall_and]
  rw [hfilt]
  calc blockCutoff d L q b a x ^ 2
      = ∏ i : Fin d.toNat, blockCutoff1D L q b (a i) (x i) ^ 2 := by
          unfold blockCutoff; rw [← Finset.prod_pow]
    _ = ∏ i : Fin d.toNat,
          ∑ c ∈ (corners1D L q).filter (fun c => (c - a i).val < b),
            cutoff1D L q c (x i) ^ 2 := by
          refine Finset.prod_congr rfl fun i _ => ?_
          have hai : a i ∈ corners1D L b :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2 i⟩
          exact blockCutoff1D_sq_eq_sum hq h2q hqb hbL hai (x i)
    _ = ∑ c ∈ Fintype.piFinset (fun i : Fin d.toNat =>
          (corners1D L q).filter (fun c => (c - a i).val < b)),
          gridCutoff d L q c x ^ 2 := by
          rw [Finset.prod_univ_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          unfold gridCutoff
          rw [Finset.prod_pow]

/-- Coarser block cutoffs form a square partition of unity at every block scale `b`. -/
theorem blockCutoff_partition (h2q : 2 * q ≤ L) (hqb : q ∣ b) (hbL : b ∣ L)
    (x : Sites d L) :
    ∑ a ∈ corners d L b, blockCutoff d L q b a x ^ 2 = 1 := by
  have hq : 0 < q := pos_of_dvd_torus (hqb.trans hbL)
  calc ∑ a ∈ corners d L b, blockCutoff d L q b a x ^ 2
      = ∑ a ∈ Fintype.piFinset (fun _ : Fin d.toNat => corners1D L b),
          ∏ i : Fin d.toNat, blockCutoff1D L q b (a i) (x i) ^ 2 := by
        rw [corners_eq_piFinset]
        refine Finset.sum_congr rfl fun a _ => ?_
        unfold blockCutoff; rw [← Finset.prod_pow]
    _ = ∏ i : Fin d.toNat, ∑ c ∈ corners1D L b, blockCutoff1D L q b c (x i) ^ 2 :=
        Finset.sum_prod_piFinset (corners1D L b) (fun i c => blockCutoff1D L q b c (x i) ^ 2)
    _ = 1 := Finset.prod_eq_one fun i _ => blockCutoff1D_partition hq h2q hqb hbL (x i)

/-- Relative neighbor bound away from the thin outer boundary shell `faceLayer`,
directly matching hypothesis `hrel` of `Price.block_price`. -/
theorem blockCutoff_rel (hqb : q ∣ b) (hbL : b ∣ L) (a x y : Sites d L)
    (hadj : (torusGraph d.toNat L).Adj x y) (hx : x ∉ faceLayer d L q b a) :
    blockCutoff d L q b a y ≤ 2 * blockCutoff d L q b a x := by
  have hq : 0 < q := pos_of_dvd_torus (hqb.trans hbL)
  by_cases hge : L ≤ b
  · have hone : ∀ z : Sites d L, blockCutoff d L q b a z = 1 := by
      intro z
      unfold blockCutoff blockCutoff1D
      simp [ite_eq_left hge]
    rw [hone y, hone x]
    norm_num
  · obtain ⟨j, hstep, hother⟩ := adj_coord_step hadj
    by_cases hall : ∀ i ∈ Finset.univ.erase j, x i ∈ supp1D L b (q / 4) (a i)
    · have hxj : x j ∉ face1D L q b (a j) := by
        intro hmem
        apply hx
        unfold faceLayer faceSlice
        rw [Finset.mem_biUnion]
        refine ⟨j, Finset.mem_univ j, ?_⟩
        rw [ite_eq_right hge, Fintype.mem_piFinset]
        intro i
        by_cases hij : i = j
        · subst hij; simpa using hmem
        · rw [Function.update_of_ne hij]
          exact hall i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
      have h1D := blockCutoff1D_rel hq hqb hbL (a j) (x j) (y j) hstep hxj
      unfold blockCutoff
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hrest : ∏ i ∈ Finset.univ.erase j, blockCutoff1D L q b (a i) (y i) =
          ∏ i ∈ Finset.univ.erase j, blockCutoff1D L q b (a i) (x i) :=
        Finset.prod_congr rfl fun i hi => by rw [hother i (Finset.ne_of_mem_erase hi)]
      rw [hrest, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1D
        (Finset.prod_nonneg fun i _ => (blockCutoff1D_mem_Icc hq hqb hbL (a i) (x i)).1)
    · push Not at hall
      obtain ⟨i, hi_erase, hi_not⟩ := hall
      have hij : i ≠ j := Finset.ne_of_mem_erase hi_erase
      have hramp0 : rampIndex L b (q / 4) (x i - a i) = 0 := by
        by_contra hne
        exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      have hy0 : blockCutoff1D L q b (a i) (y i) = 0 := by
        rw [hother i hij]
        unfold blockCutoff1D
        rw [ite_eq_right hge, hramp0, trigRamp_zero]
      have hprody : blockCutoff d L q b a y = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hy0
      rw [hprody]
      exact mul_nonneg zero_le_two (blockCutoff_mem_Icc hqb hbL a x).1

/-- Exact surface-area bound on `faceLayer d L q b a`. -/
theorem card_faceLayer_le (hqb : q ∣ b) (hbL : b ∣ L) (a : Sites d L) :
    (faceLayer d L q b a).card ≤
      2 * d.toNat * (b + 2 * (q / 4)) ^ (d.toNat - 1) := by
  have hq : 0 < q := pos_of_dvd_torus (hqb.trans hbL)
  have hb_pos : 0 < b := pos_of_dvd_torus hbL
  by_cases hge : L ≤ b
  · have hempty : faceLayer d L q b a = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x
      simp [faceLayer, faceSlice, ite_eq_left hge]
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  · have hlt : b < L := by omega
    have hqb_le : q ≤ b := Nat.le_of_dvd hb_pos hqb
    obtain ⟨k, hk⟩ := hbL
    have hk_lt : b * 1 < b * k := by rw [mul_one, ← hk]; exact hlt
    have hk2 : 2 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left hk_lt)
    have h2b : 2 * b ≤ L := by
      calc 2 * b = b * 2 := mul_comm 2 b
      _ ≤ b * k := Nat.mul_le_mul_left b hk2
      _ = L := hk.symm
    have hslice : ∀ j : Fin d.toNat,
        (faceSlice d L q b a j).card ≤ 2 * (b + 2 * (q / 4)) ^ (d.toNat - 1) := by
      intro j
      unfold faceSlice
      rw [ite_eq_right hge, Fintype.card_piFinset,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
      have hrest : ∏ i ∈ Finset.univ.erase j,
          (Function.update (fun i : Fin d.toNat => supp1D L b (q / 4) (a i))
            j (face1D L q b (a j)) i).card =
          (b + 2 * (q / 4)) ^ (d.toNat - 1) := by
        calc ∏ i ∈ Finset.univ.erase j, _
            = ∏ _i ∈ Finset.univ.erase j, (b + 2 * (q / 4)) := by
                refine Finset.prod_congr rfl fun i hi => ?_
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
                exact card_supp1D (by omega) (by omega) (a i)
          _ = (b + 2 * (q / 4)) ^ (d.toNat - 1) := by
                rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
                  Finset.card_univ, Fintype.card_fin]
      rw [hrest]
      exact Nat.mul_le_mul_right _ (card_face1D (a j))
    calc (faceLayer d L q b a).card
        ≤ ∑ j : Fin d.toNat, (faceSlice d L q b a j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin d.toNat, 2 * (b + 2 * (q / 4)) ^ (d.toNat - 1) :=
          Finset.sum_le_sum fun j _ => hslice j
      _ = 2 * d.toNat * (b + 2 * (q / 4)) ^ (d.toNat - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring

/-- Dimension-uniform quadratic area bound on `faceLayer` matching `ScaledPrice.lean`
with constant `C = 24` in both `d = 2` and `d = 3`. -/
theorem card_faceLayer_le_sq (hqb : q ∣ b) (hbL : b ∣ L) (a : Sites d L) :
    (faceLayer d L q b a).card ≤ 24 * b ^ 2 := by
  have hb_pos : 0 < b := pos_of_dvd_torus hbL
  have hqb_le : q ≤ b := Nat.le_of_dvd hb_pos hqb
  have h2r : b + 2 * (q / 4) ≤ 2 * b := by omega
  refine (card_faceLayer_le hqb hbL a).trans ?_
  cases d with
  | d2 =>
    change 2 * 2 * (b + 2 * (q / 4)) ^ 1 ≤ 24 * b ^ 2
    calc 2 * 2 * (b + 2 * (q / 4)) ^ 1
        = 4 * (b + 2 * (q / 4)) := by ring
      _ ≤ 4 * (2 * b) := Nat.mul_le_mul_left 4 h2r
      _ ≤ 24 * b ^ 2 := by nlinarith
  | d3 =>
    change 2 * 3 * (b + 2 * (q / 4)) ^ 2 ≤ 24 * b ^ 2
    calc 2 * 3 * (b + 2 * (q / 4)) ^ 2
        ≤ 2 * 3 * (2 * b) ^ 2 := Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left h2r 2)
      _ = 24 * b ^ 2 := by ring

/-- Direct specialization of `Price.block_price` to `blockCutoff` on `torusGraph d.toNat L`
using the localized outer face shell `faceLayer`. -/
theorem blockCutoff_price (hqb : q ∣ b) (hbL : b ∣ L) (a : Sites d L)
    (X : Finset (Sites d L)) {B A : ℝ} {α : ℝ → ℝ} (hB : 0 < B)
    (hα : LocalSlope α (blockCount (blockCutoff d L q b a) X / B)
      (2 * (8 / (q : ℝ)) / B) A) :
    hopPrice (torusGraph d.toNat L)
      (fun Y => α (blockCount (blockCutoff d L q b a) Y / B)) X ≤
      (2 * d.toNat : ℕ) * ((A / B) ^ 2 * (9 * (8 / (q : ℝ)) ^ 2)) *
        (blockCount (blockCutoff d L q b a) X +
          (faceLayer d L q b a).card * (8 / (q : ℝ)) ^ 2) :=
  block_price (torusGraph_degLe d.toNat L) (blockCutoff d L q b a) X (faceLayer d L q b a)
    hB (blockCutoff_mem_Icc hqb hbL a)
    (fun x y hadj => by rw [abs_sub_comm]; exact blockCutoff_regular hqb hbL a x y hadj)
    (fun x y hadj hx => blockCutoff_rel hqb hbL a x y hadj hx)
    hα

/-- Direct specialization of `ScaledPrice.normalized_price` to `blockCutoff` on
`torusGraph d.toNat L` (with `q = s * R`, `b = ℓ * R`, degree `2 * d.toNat`, and `C = 24`). -/
theorem blockCutoff_normalized_price (hqb : q ∣ b) (hbL : b ∣ L) (a : Sites d L)
    (X : Finset (Sites d L)) {s R ℓ ρ A : ℝ} {α : ℝ → ℝ}
    (hs : 1 ≤ s) (hR : 1 ≤ R) (hℓ : s ≤ ℓ) (hρ : 0 < ρ)
    (hsR : s * R = (q : ℝ)) (hℓR : ℓ * R = (b : ℝ))
    (hα : LocalSlope α (blockCount (blockCutoff d L q b a) X / (ρ * ℓ ^ d.toNat))
      (2 * (24 / (s * R)) / (ρ * ℓ ^ d.toNat)) A)
    (hu : blockCount (blockCutoff d L q b a) X / (ρ * ℓ ^ d.toNat) ≤ 4) :
    R ^ 2 * hopPrice (torusGraph d.toNat L)
      (fun Y => α (blockCount (blockCutoff d L q b a) Y / (ρ * ℓ ^ d.toNat))) X ≤
      (9 * (2 * d.toNat : ℕ) * (24 : ℝ) ^ 2 * (4 * ρ + (24 : ℝ) ^ 3) / ρ ^ 2) *
        A ^ 2 / (ℓ ^ d.toNat * s ^ 2) := by
  have hS : ((faceLayer d L q b a).card : ℝ) ≤ (24 : ℝ) * (ℓ * R) ^ 2 := by
    rw [hℓR]
    exact_mod_cast card_faceLayer_le_sq hqb hbL a
  have he : ∀ x y, (torusGraph d.toNat L).Adj x y →
      |blockCutoff d L q b a y - blockCutoff d L q b a x| ≤ (24 : ℝ) / (s * R) := by
    intro x y hadj
    rw [hsR, abs_sub_comm]
    refine (blockCutoff_regular hqb hbL a x y hadj).trans ?_
    gcongr
    norm_num
  exact normalized_price (torusGraph_degLe d.toNat L) (blockCutoff d L q b a)
    X (faceLayer d L q b a) (dim_two_le d) hs hR hℓ (by norm_num) hρ hS
    (blockCutoff_mem_Icc hqb hbL a) he
    (fun x y hadj hx => blockCutoff_rel hqb hbL a x y hadj hx) hα hu

/-- Direct specialization of `ScaledPrice.cube_price` to `gridCutoff` on
`torusGraph d.toNat L` (with `q = s * R`, degree `2 * d.toNat`, and `C = 24`). -/
theorem gridCutoff_cube_price (hL : q ∣ L) (h2q : 2 * q ≤ L) (a : Sites d L)
    (X : Finset (Sites d L)) {s R A : ℝ} {α : ℝ → ℝ}
    (hs : 1 ≤ s) (hR : 1 ≤ R) (hsR : s * R = (q : ℝ))
    (hα : LocalSlope α (blockCount (gridCutoff d L q a) X)
      (2 * (24 / (s * R))) A) :
    R ^ 2 * hopPrice (torusGraph d.toNat L)
      (fun Y => α (blockCount (gridCutoff d L q a) Y)) X ≤
      9 * (2 * d.toNat : ℕ) * (24 : ℝ) ^ 2 * A ^ 2 *
        (blockCount (gridCutoff d L q a) X + (24 : ℝ) ^ 3) / s ^ 2 := by
  have heq : gridCutoff d L q a = blockCutoff d L q q a := by
    funext x; exact (blockCutoff_self hL h2q a x).symm
  rw [heq] at hα ⊢
  have hS : ((faceLayer d L q q a).card : ℝ) ≤ (24 : ℝ) * (s * R) ^ 2 := by
    rw [hsR]
    exact_mod_cast card_faceLayer_le_sq (dvd_refl q) hL a
  have he : ∀ x y, (torusGraph d.toNat L).Adj x y →
      |blockCutoff d L q q a y - blockCutoff d L q q a x| ≤ (24 : ℝ) / (s * R) := by
    intro x y hadj
    rw [hsR, abs_sub_comm]
    refine (blockCutoff_regular (dvd_refl q) hL a x y hadj).trans ?_
    gcongr
    norm_num
  exact cube_price (torusGraph_degLe d.toNat L) (blockCutoff d L q q a)
    X (faceLayer d L q q a) hs hR (by norm_num) hS
    (blockCutoff_mem_Icc (dvd_refl q) hL a) he
    (fun x y hadj hx => blockCutoff_rel (dvd_refl q) hL a x y hadj hx) hα

/-- Equivalence of `gridCutoff` with its square-root normalized form. -/
lemma gridCutoff_eq_sqrt_norm (hL : q ∣ L) (h2q : 2 * q ≤ L) (a x : Sites d L) :
    gridCutoff d L q a x =
      gridCutoff d L q a x / Real.sqrt (∑ c ∈ corners d L q, gridCutoff d L q c x ^ 2) := by
  rw [gridCutoff_partition hL h2q x, Real.sqrt_one, div_one]

/-- Number of sub-blocks of side `b₁` contained in a coarser block `cube b₂ a`. -/
lemma card_subcorners {b₁ b₂ : ℕ} (hb₁₂ : b₁ ∣ b₂) (hb₂L : b₂ ∣ L)
    {a : Sites d L} (ha : a ∈ corners d L b₂) :
    ((corners d L b₁).filter (fun m => m ∈ cube b₂ a)).card = (b₂ / b₁) ^ d.toNat := by
  have hfilt : (corners d L b₁).filter (fun m => m ∈ cube b₂ a) =
      Fintype.piFinset (fun i : Fin d.toNat =>
        (corners1D L b₁).filter (fun m => (m - a i).val < b₂)) := by
    ext m
    simp [corners_eq_piFinset, cube, Fintype.mem_piFinset, forall_and]
  rw [hfilt, Fintype.card_piFinset]
  calc ∏ i : Fin d.toNat, ((corners1D L b₁).filter (fun m => (m - a i).val < b₂)).card
      = ∏ _i : Fin d.toNat, (b₂ / b₁) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          have hai : a i ∈ corners1D L b₂ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2 i⟩
          exact card_subcorners1D hb₁₂ hb₂L hai
    _ = (b₂ / b₁) ^ d.toNat := by simp

/-- Hierarchical subdivision of squared `d`-dimensional block cutoffs across any
intermediate block scale `b₁ ∣ b₂`. -/
theorem blockCutoff_sq_eq_sum_subblocks {b₁ b₂ : ℕ} (h2q : 2 * q ≤ L)
    (hqb₁ : q ∣ b₁) (hb₁₂ : b₁ ∣ b₂) (hb₂L : b₂ ∣ L)
    {a : Sites d L} (ha : a ∈ corners d L b₂) (x : Sites d L) :
    blockCutoff d L q b₂ a x ^ 2 =
      ∑ m ∈ (corners d L b₁).filter (fun m => m ∈ cube b₂ a),
        blockCutoff d L q b₁ m x ^ 2 := by
  have hq : 0 < q := pos_of_dvd_torus ((hqb₁.trans hb₁₂).trans hb₂L)
  have hfilt : (corners d L b₁).filter (fun m => m ∈ cube b₂ a) =
      Fintype.piFinset (fun i : Fin d.toNat =>
        (corners1D L b₁).filter (fun m => (m - a i).val < b₂)) := by
    ext m
    simp [corners_eq_piFinset, cube, Fintype.mem_piFinset, forall_and]
  rw [hfilt]
  calc blockCutoff d L q b₂ a x ^ 2
      = ∏ i : Fin d.toNat, blockCutoff1D L q b₂ (a i) (x i) ^ 2 := by
          unfold blockCutoff; rw [← Finset.prod_pow]
    _ = ∏ i : Fin d.toNat,
          ∑ m ∈ (corners1D L b₁).filter (fun m => (m - a i).val < b₂),
            blockCutoff1D L q b₁ m (x i) ^ 2 := by
          refine Finset.prod_congr rfl fun i _ => ?_
          have hai : a i ∈ corners1D L b₂ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2 i⟩
          exact blockCutoff1D_sq_eq_sum_subblocks hq h2q hqb₁ hb₁₂ hb₂L hai (x i)
    _ = ∑ m ∈ Fintype.piFinset (fun i : Fin d.toNat =>
          (corners1D L b₁).filter (fun m => (m - a i).val < b₂)),
          blockCutoff d L q b₁ m x ^ 2 := by
          rw [Finset.prod_univ_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          unfold blockCutoff
          rw [Finset.prod_pow]

/-- Smoothed hole count of a block equals the sum of smoothed hole counts of its sub-blocks. -/
theorem blockCount_blockCutoff_subblocks {b₁ b₂ : ℕ} (h2q : 2 * q ≤ L)
    (hqb₁ : q ∣ b₁) (hb₁₂ : b₁ ∣ b₂) (hb₂L : b₂ ∣ L)
    {a : Sites d L} (ha : a ∈ corners d L b₂) (X : Finset (Sites d L)) :
    blockCount (blockCutoff d L q b₂ a) X =
      ∑ m ∈ (corners d L b₁).filter (fun m => m ∈ cube b₂ a),
        blockCount (blockCutoff d L q b₁ m) X := by
  unfold blockCount
  calc ∑ x ∈ X, blockCutoff d L q b₂ a x ^ 2
      = ∑ x ∈ X, ∑ m ∈ (corners d L b₁).filter (fun m => m ∈ cube b₂ a),
          blockCutoff d L q b₁ m x ^ 2 :=
        Finset.sum_congr rfl fun x _ =>
          blockCutoff_sq_eq_sum_subblocks h2q hqb₁ hb₁₂ hb₂L ha x
    _ = _ := Finset.sum_comm

/-- Smoothed hole count of a block equals the sum of smoothed hole counts of its base cubes. -/
theorem blockCount_blockCutoff_eq_sum (h2q : 2 * q ≤ L) (hqb : q ∣ b) (hbL : b ∣ L)
    {a : Sites d L} (ha : a ∈ corners d L b) (X : Finset (Sites d L)) :
    blockCount (blockCutoff d L q b a) X =
      ∑ c ∈ (corners d L q).filter (fun c => c ∈ cube b a),
        blockCount (gridCutoff d L q c) X := by
  have hL : q ∣ L := hqb.trans hbL
  rw [blockCount_blockCutoff_subblocks h2q (dvd_refl q) hqb hbL ha X]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold blockCount
  exact Finset.sum_congr rfl fun x _ => by rw [blockCutoff_self hL h2q c x]

/-- Total squared mass of any block cutoff `blockCutoff d L q b a` is `b^d`. -/
theorem blockCutoff_mass (h2q : 2 * q ≤ L) (hqb : q ∣ b) (hbL : b ∣ L)
    {a : Sites d L} (ha : a ∈ corners d L b) :
    ∑ x : Sites d L, blockCutoff d L q b a x ^ 2 = (b : ℝ) ^ d.toNat := by
  have hL : q ∣ L := hqb.trans hbL
  calc ∑ x : Sites d L, blockCutoff d L q b a x ^ 2
      = ∑ x : Sites d L, ∑ c ∈ (corners d L q).filter (fun c => c ∈ cube b a),
          gridCutoff d L q c x ^ 2 :=
        Finset.sum_congr rfl fun x _ => blockCutoff_sq_eq_sum h2q hqb hbL ha x
    _ = ∑ c ∈ (corners d L q).filter (fun c => c ∈ cube b a),
          ∑ x : Sites d L, gridCutoff d L q c x ^ 2 := Finset.sum_comm
    _ = ∑ _c ∈ (corners d L q).filter (fun c => c ∈ cube b a), (q : ℝ) ^ d.toNat :=
        Finset.sum_congr rfl fun c _ => gridCutoff_mass hL h2q c
    _ = (b : ℝ) ^ d.toNat := by
        rw [Finset.sum_const, card_subcorners hqb hbL ha, nsmul_eq_mul]
        push_cast
        rw [← mul_pow]
        congr 1
        exact_mod_cast Nat.div_mul_cancel hqb

/-- Localization for occupied/void cube reads (Section 3.4(iii)): whenever a function of
`blockCount (gridCutoff d L q a)` has nonzero `hopPrice` at hole configuration `X` (for `4 ≤ q`),
`X` intersects `cube q c` for some corner `c` within periodic maximum distance `q` of `a`
(hence `c` cannot be labeled `.void`, by `Grid.void_empty`). -/
theorem hopPrice_gridCutoff_ne_zero_exists_near (hq4 : 4 ≤ q) (hL : q ∣ L) (h2q : 2 * q ≤ L)
    {a : Sites d L} (ha : a ∈ corners d L q) (g : ℝ → ℝ) (X : Finset (Sites d L))
    (hne : hopPrice (torusGraph d.toNat L)
      (fun Y => g (blockCount (gridCutoff d L q a) Y)) X ≠ 0) :
    ∃ c ∈ corners d L q, torusMaxDist c a ≤ q ∧ ¬ Disjoint (cube q c) X := by
  have hq : 0 < q := by omega
  have hex : ∃ x y : Sites d L, (torusGraph d.toNat L).Adj x y ∧ x ∈ X ∧ y ∉ X ∧
      (g (blockCount (gridCutoff d L q a) (insert y (X.erase x))) -
        g (blockCount (gridCutoff d L q a) X)) ^ 2 ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hne
    unfold hopPrice
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    split_ifs with hcond
    · exact hnone x y hcond.1 hcond.2.1 hcond.2.2
    · rfl
  obtain ⟨x, y, hadj, hx, hy, hdiff⟩ := hex
  have hcount_ne : blockCount (gridCutoff d L q a) (insert y (X.erase x)) ≠
      blockCount (gridCutoff d L q a) X := by
    intro heq
    exact hdiff (by rw [heq, sub_self, sq, mul_zero])
  have hsq_ne : gridCutoff d L q a y ^ 2 - gridCutoff d L q a x ^ 2 ≠ 0 := by
    rw [← move_count (gridCutoff d L q a) hx hy]
    exact sub_ne_zero.mpr hcount_ne
  have hact : gridCutoff d L q a x ≠ 0 ∨ x ∈ faceLayer d L q q a := by
    by_contra hboth
    push Not at hboth
    obtain ⟨hx0, hnot_face⟩ := hboth
    have hrel := blockCutoff_rel (dvd_refl q) hL a x y hadj hnot_face
    rw [blockCutoff_self hL h2q a y, blockCutoff_self hL h2q a x, hx0, mul_zero] at hrel
    have hy0 : gridCutoff d L q a y = 0 :=
      le_antisymm hrel (gridCutoff_mem_Icc hL h2q a y).1
    exact hsq_ne (by rw [hx0, hy0, sub_self])
  have hcoord : ∀ i : Fin d.toNat,
      rampIndex L q (q / 4) (x i - a i) ≠ 0 ∨ x i ∈ face1D L q q (a i) := by
    intro i
    rcases hact with hgx | hface
    · left
      unfold gridCutoff at hgx
      have hi := (Finset.prod_ne_zero_iff.mp hgx) i (Finset.mem_univ i)
      intro hr0
      apply hi
      unfold cutoff1D
      rw [hr0, trigRamp_zero]
    · unfold faceLayer faceSlice at hface
      rw [Finset.mem_biUnion] at hface
      obtain ⟨j, _, hj⟩ := hface
      rw [ite_eq_right (show ¬ L ≤ q by omega), Fintype.mem_piFinset] at hj
      by_cases hij : i = j
      · right
        subst hij
        simpa using hj i
      · left
        have hmem := hj i
        rw [Function.update_of_ne hij] at hmem
        exact (Finset.mem_filter.mp hmem).2
  let c : Sites d L := fun i => baseCorner1D q (x i)
  have hc_mem : c ∈ corners d L q :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i =>
      (Finset.mem_filter.mp (baseCorner1D_mem (L := L) hq (x i)).1).2⟩
  have hx_cube : x ∈ cube q c :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i =>
      (baseCorner1D_mem (L := L) hq (x i)).2.2⟩
  refine ⟨c, hc_mem, ?_, Finset.not_disjoint_iff.mpr ⟨x, hx_cube, hx⟩⟩
  unfold torusMaxDist
  refine Finset.sup_le fun i _ => ?_
  have hai : a i ∈ corners1D L q :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2 i⟩
  exact baseCorner1D_dist_le hq4 hL h2q hai (hcoord i)

end BlockHierarchyAndPrice
end WeakExchange
