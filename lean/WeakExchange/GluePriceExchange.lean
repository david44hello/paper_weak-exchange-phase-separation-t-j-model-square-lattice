-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GluePriceWeights
public import WeakExchange.Cut
public import WeakExchange.PadEnergy
public import WeakExchange.RegionExchange
public import WeakExchange.SurfaceGeometry
import Mathlib

/-!
# Section 13 shell geometry, cell antiferromagnet, and glued exchange energy bounds

Establishes:
1. **Plane-bounded shell, active-cell, and boundary estimates** (`card_shell_cube_le`,
   `vol_rescaledShell_cube_le`, `card_activeCells_cube_le`, `card_boundary_le_surfaceCubes`)
   in general dimension `d ∈ {2, 3}` directly from the coordinate-plane bound
   `((planes d I (cube q z) j).card : ℝ) ≤ A`;
2. **Two-surface layer distance sum lower bound** (`snapped_second_distSet_sum_ge`) for
   Section 13.1 equation (`g:eq:uu`);
3. **Antiferromagnetic trial states on hole-free partition cells `D ⊂ 𝔄`**
   (`exists_torusBox_antiferromagnet`, `exists_randomCell_antiferromagnet`) achieving
   `singlets d D η_D ≥ (a - 4 d / l) |D|`;
4. **Glued exchange energy comparison** (`exchangeExcess_glued_le`) bounding the torus exchange
   excess of `Ξ` minus the interior exchange excesses of `Ψ` on `I` and `Φ` on `I'` by
   `a vol(ℒ \ 𝒜_tot) + (4 d / l) vol(𝒜_tot) + (a / (2 d)) (|∂I| + |∂I'|) / R^d`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace GluePrice

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

/-! ## Section 1: Grid-corner and cell-origin partitions of `Sites d L` -/

lemma corners_biUnion_cube {d : Dim} {L q : ℕ} [NeZero L] (hq : 0 < q) :
    (corners d L q).biUnion (cube q) = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
  let z : Sites d L := fun i => ((((x i).val / q * q : ℕ)) : ZMod L)
  have hz_lt : ∀ i : Fin d.toNat, (x i).val / q * q < L := fun i =>
    lt_of_le_of_lt (Nat.div_mul_le_self (x i).val q) (ZMod.val_lt (x i))
  refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun i => ?_⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun i => ?_⟩⟩
  · dsimp [z]
    rw [ZMod.val_natCast_of_lt (hz_lt i)]
    exact dvd_mul_left q _
  · dsimp [z]
    set a : ℕ := (x i).val / q * q
    set r : ℕ := (x i).val % q
    have hr_lt : r < q := Nat.mod_lt _ hq
    have hdecomp : (x i).val = a + r := by
      dsimp [a, r]; rw [mul_comm, Nat.div_add_mod]
    have heq : x i - (a : ZMod L) = (r : ZMod L) := by
      have hx_cast : x i = (((a + r : ℕ)) : ZMod L) := by
        rw [← hdecomp, ZMod.natCast_zmod_val]
      rw [hx_cast, Nat.cast_add, add_sub_cancel_left]
    have hrL : r < L := lt_of_le_of_lt (Nat.mod_le _ _) (ZMod.val_lt (x i))
    rw [heq, ZMod.val_natCast_of_lt hrL]
    exact hr_lt

lemma corners_cube_eq_corner {d : Dim} {L q : ℕ} [NeZero L]
    (hq : 0 < q) (hdvd : q ∣ L) {z x : Sites d L}
    (hz : z ∈ corners d L q) (hx : x ∈ cube q z) :
    ∀ i : Fin d.toNat, (z i).val = (x i).val / q * q := by
  intro i
  have hzi_dvd : q ∣ (z i).val := (Finset.mem_filter.mp hz).2 i
  obtain ⟨m, hm⟩ := hzi_dvd
  obtain ⟨M, hM⟩ := hdvd
  have hzi_lt : (z i).val < L := ZMod.val_lt (z i)
  have hmM : m < M := by
    by_contra hge; push Not at hge
    have : q * M ≤ q * m := Nat.mul_le_mul_left q hge
    omega
  let r : ℕ := (x i - z i).val
  have hr_lt : r < q := (Finset.mem_filter.mp hx).2 i
  have hsum_lt : (z i).val + r < L := by
    have : q * m + q ≤ q * M := by
      have : m + 1 ≤ M := hmM
      calc q * m + q = q * (m + 1) := by ring
        _ ≤ q * M := Nat.mul_le_mul_left q this
    omega
  set zv : ℕ := (z i).val
  have hxi_eq : x i = (((zv + r : ℕ)) : ZMod L) := by
    have h1 : (z i : ZMod L) = (zv : ZMod L) := (ZMod.natCast_zmod_val (z i)).symm
    have h2 : x i - z i = (r : ZMod L) := (ZMod.natCast_zmod_val (x i - z i)).symm
    calc x i = z i + (x i - z i) := by abel
      _ = (zv : ZMod L) + (r : ZMod L) := by rw [h2, h1]
      _ = (((zv + r : ℕ)) : ZMod L) := (Nat.cast_add _ _).symm
  have hxi_val : (x i).val = q * m + r := by
    rw [hxi_eq, ZMod.val_natCast_of_lt hsum_lt, hm]
  rw [hxi_val, hm, mul_comm q m, add_comm (m * q) r, Nat.add_mul_div_right _ _ hq,
    Nat.div_eq_of_lt hr_lt, zero_add]

lemma corners_cube_pairwiseDisjoint {d : Dim} {L q : ℕ} [NeZero L]
    (hq : 0 < q) (hdvd : q ∣ L) :
    Set.PairwiseDisjoint (corners d L q : Set (Sites d L)) (cube q) := by
  intro z₁ hz₁ z₂ hz₂ hne
  apply Finset.disjoint_left.mpr
  intro x hx₁ hx₂
  apply hne
  funext i
  apply ZMod.val_injective L
  rw [corners_cube_eq_corner hq hdvd hz₁ hx₁ i, corners_cube_eq_corner hq hdvd hz₂ hx₂ i]

lemma cells_box_pairwiseDisjoint {d : Dim} {L : ℕ} [NeZero L] {R w : ℝ}
    (K : Cells d L R w) :
    Set.PairwiseDisjoint (K.origins : Set (Sites d L)) K.box := by
  intro z₁ hz₁ z₂ hz₂ hne
  apply Finset.disjoint_left.mpr
  intro x hx₁ hx₂
  obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hz₁
  obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hz₂
  apply hne
  have h1 : x - K.offset ∈ cube K.k c₁ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
    have h := (Finset.mem_filter.mp hx₁).2 i
    have heq : (x - K.offset) i - c₁ i = x i - (c₁ + K.offset) i := by
      simp only [Pi.sub_apply, Pi.add_apply]; abel
    rwa [heq]
  have h2 : x - K.offset ∈ cube K.k c₂ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
    have h := (Finset.mem_filter.mp hx₂).2 i
    have heq : (x - K.offset) i - c₂ i = x i - (c₂ + K.offset) i := by
      simp only [Pi.sub_apply, Pi.add_apply]; abel
    rwa [heq]
  have hcc : c₁ = c₂ := by
    by_contra hne_c
    exact Finset.disjoint_left.mp
      (corners_cube_pairwiseDisjoint K.pos K.divides hc₁ hc₂ hne_c) h1 h2
  rw [hcc]

lemma cells_origins_biUnion_box {d : Dim} {L : ℕ} [NeZero L] {R w : ℝ}
    (K : Cells d L R w) :
    K.origins.biUnion K.box = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
  have hx : x - K.offset ∈ (corners d L K.k).biUnion (cube K.k) := by
    rw [corners_biUnion_cube K.pos]; exact Finset.mem_univ _
  obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hx
  refine ⟨c + K.offset, Finset.mem_image_of_mem _ hc,
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun i => ?_⟩⟩
  have h := (Finset.mem_filter.mp hxc).2 i
  have heq : x i - (c + K.offset) i = (x - K.offset) i - c i := by
    simp only [Pi.sub_apply, Pi.add_apply]; abel
  rwa [heq]

/-! ## Section 2: Plane-bounded shell, active-cell, and boundary estimates -/

lemma planes_compl {d : Dim} {L : ℕ} [NeZero L] (I B : Region d L) (j : Fin d.toNat) :
    planes d Iᶜ B j = planes d I B j := by
  unfold planes
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_compl]
  tauto

lemma planes_mono {d : Dim} {L : ℕ} [NeZero L] (I : Region d L)
    {B₁ B₂ : Region d L} (h : B₁ ⊆ B₂) (j : Fin d.toNat) :
    planes d I B₁ j ⊆ planes d I B₂ j := by
  unfold planes
  exact Finset.image_subset_image (Finset.filter_subset_filter _ h)

lemma planes_biUnion_subset {d : Dim} {L : ℕ} [NeZero L] {α : Type*} [DecidableEq α]
    (I : Region d L) (S : Finset α) (f : α → Region d L) (j : Fin d.toNat) :
    planes d I (S.biUnion f) j ⊆ S.biUnion (fun s => planes d I (f s) j) := by
  intro p hp
  unfold planes at hp
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hxU, hflip⟩ := Finset.mem_filter.mp hx
  obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hxU
  exact Finset.mem_biUnion.mpr
    ⟨s, hs, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxs, hflip⟩, rfl⟩⟩

/-- Three-point coordinate offset `-q, 0, +q` on `ZMod L`. -/
def shiftStep {L : ℕ} (q : ℕ) : Fin 3 → ZMod L
  | 0 => -(q : ZMod L)
  | 1 => 0
  | 2 => (q : ZMod L)

/-- Shifted `q`-cube corners covering a `q`-thickening of `cube m c` (`m ≤ q`). -/
def shift3 {d : Dim} {L : ℕ} (c : Sites d L) (q : ℕ)
    (s : Fin d.toNat → Fin 3) : Sites d L :=
  fun i => c i + shiftStep q (s i)

lemma thicken_cube_subset_three_shifts {d : Dim} {L q m : ℕ} [NeZero L]
    (hqL : q ≤ L) (hmq : m ≤ q) {r : ℝ} (hrq : r ≤ (q : ℝ)) (c : Sites d L) :
    thicken d r (cube m c) ⊆
      (Finset.univ : Finset (Fin d.toNat → Fin 3)).biUnion
        (fun s => cube q (shift3 c q s)) := by
  intro x hx
  obtain ⟨y, hy_cube, hxy_r⟩ := (Finset.mem_filter.mp hx).2
  have hxy : torusMaxDist x y ≤ q := by
    have : (torusMaxDist x y : ℝ) ≤ (q : ℝ) := hxy_r.trans hrq
    exact_mod_cast this
  have hy_lt : ∀ i : Fin d.toNat, (y i - c i).val < m := (Finset.mem_filter.mp hy_cube).2
  have hcoord : ∀ i : Fin d.toNat, ∃ k : Fin 3,
      (x i - (c i + shiftStep q k)).val < q := by
    intro i
    let a : ℕ := (y i - c i).val
    have ha_lt_q : a < q := lt_of_lt_of_le (hy_lt i) hmq
    have hyc : y i - c i = (a : ZMod L) := (ZMod.natCast_zmod_val (y i - c i)).symm
    let v : ℕ := (x i - y i).val
    have hv_lt_L : v < L := ZMod.val_lt (x i - y i)
    have hmin_q : min v (L - v) ≤ q :=
      (Finset.le_sup (f := fun j : Fin d.toNat =>
        min (x j - y j).val (L - (x j - y j).val)) (Finset.mem_univ i)).trans hxy
    by_cases hv : v ≤ q
    · have hxy_eq : x i - y i = (v : ZMod L) := (ZMod.natCast_zmod_val (x i - y i)).symm
      by_cases hab : a + v < q
      · refine ⟨1, ?_⟩
        have heq : x i - (c i + shiftStep q 1) = (((a + v : ℕ)) : ZMod L) := by
          dsimp [shiftStep]
          calc x i - (c i + 0) = (y i - c i) + (x i - y i) := by abel
            _ = (a : ZMod L) + (v : ZMod L) := by rw [hyc, hxy_eq]
            _ = (((a + v : ℕ)) : ZMod L) := (Nat.cast_add a v).symm
        rw [heq, ZMod.val_natCast_of_lt (hab.trans_le hqL)]
        exact hab
      · refine ⟨2, ?_⟩
        let t : ℕ := a + v - q
        have ht_lt : t < q := by omega
        have ht_eq : a + v = q + t := by omega
        have heq : x i - (c i + shiftStep q 2) = (t : ZMod L) := by
          dsimp [shiftStep]
          calc x i - (c i + (q : ZMod L))
              = (y i - c i) + (x i - y i) - (q : ZMod L) := by abel
            _ = (((a + v : ℕ)) : ZMod L) - (q : ZMod L) := by rw [hyc, hxy_eq, Nat.cast_add]
            _ = (t : ZMod L) := by rw [ht_eq, Nat.cast_add]; ring
        rw [heq, ZMod.val_natCast_of_lt (ht_lt.trans_le hqL)]
        exact ht_lt
    · have hLv : L - v ≤ q := by omega
      let b : ℕ := L - v
      have hb_le_q : b ≤ q := hLv
      have hxy_eq : x i - y i = -(b : ZMod L) := by
        have hsub : ((L - v : ℕ) : ZMod L) = -(x i - y i) := by
          dsimp [v]
          rw [Nat.cast_sub hv_lt_L.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
        have hneg := congrArg Neg.neg hsub
        simpa [b] using hneg.symm
      by_cases hba : b ≤ a
      · refine ⟨1, ?_⟩
        let t : ℕ := a - b
        have ht_lt : t < q := by omega
        have ht_eq : a = b + t := by omega
        have heq : x i - (c i + shiftStep q 1) = (t : ZMod L) := by
          dsimp [shiftStep]
          calc x i - (c i + 0) = (y i - c i) + (x i - y i) := by abel
            _ = (a : ZMod L) - (b : ZMod L) := by rw [hyc, hxy_eq]; abel
            _ = (t : ZMod L) := by rw [ht_eq, Nat.cast_add]; ring
        rw [heq, ZMod.val_natCast_of_lt (ht_lt.trans_le hqL)]
        exact ht_lt
      · refine ⟨0, ?_⟩
        let t : ℕ := q + a - b
        have ht_lt : t < q := by omega
        have ht_eq : q + a = b + t := by omega
        have heq : x i - (c i + shiftStep q 0) = (t : ZMod L) := by
          dsimp [shiftStep]
          have hqa : (q : ZMod L) + (a : ZMod L) = (b : ZMod L) + (t : ZMod L) := by
            have hc := congrArg (Nat.cast : ℕ → ZMod L) ht_eq
            simpa only [Nat.cast_add] using hc
          calc x i - (c i + -(q : ZMod L))
              = ((q : ZMod L) + (y i - c i)) + (x i - y i) := by abel
            _ = ((q : ZMod L) + (a : ZMod L)) - (b : ZMod L) := by rw [hyc, hxy_eq]; abel
            _ = (t : ZMod L) := by rw [hqa]; ring
        rw [heq, ZMod.val_natCast_of_lt (ht_lt.trans_le hqL)]
        exact ht_lt
  choose s hs using hcoord
  exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s,
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, hs⟩⟩

lemma card_planes_thicken_cube_le {d : Dim} {L q m : ℕ} [NeZero L]
    (hqL : q ≤ L) (hmq : m ≤ q) {r A : ℝ} (hrq : r ≤ (q : ℝ))
    {I : Region d L}
    (hplanes : ∀ z : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q z) j).card : ℝ) ≤ A)
    (c : Sites d L) (j : Fin d.toNat) :
    ((planes d I (thicken d r (cube m c)) j).card : ℝ) ≤ (3 : ℝ) ^ d.toNat * A := by
  have hsub := (planes_mono I (thicken_cube_subset_three_shifts hqL hmq hrq c) j).trans
    (planes_biUnion_subset I Finset.univ (fun s => cube q (shift3 c q s)) j)
  have hnat : (planes d I (thicken d r (cube m c)) j).card ≤
      ∑ s : Fin d.toNat → Fin 3, (planes d I (cube q (shift3 c q s)) j).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc ((planes d I (thicken d r (cube m c)) j).card : ℝ)
      ≤ ∑ s : Fin d.toNat → Fin 3, ((planes d I (cube q (shift3 c q s)) j).card : ℝ) := by
        exact_mod_cast hnat
    _ ≤ ∑ _s : Fin d.toNat → Fin 3, A := Finset.sum_le_sum fun s _ => hplanes _ j
    _ = (3 : ℝ) ^ d.toNat * A := by simp

lemma card_cube_slice_le {d : Dim} {L m : ℕ} [NeZero L] (hm : 1 ≤ m) (hmL : m ≤ L)
    (c : Sites d L) (j : Fin d.toNat) (p₀ : ZMod L) :
    ((cube m c).filter fun x => x j = p₀).card ≤ m ^ (d.toNat - 1) := by
  let F := (cube m c).filter fun x => x j = p₀
  let g : Fin m × Sites d L → Sites d L :=
    fun p => Function.update p.2 j (c j + ((p.1.val : ℕ) : ZMod L))
  have hg_mem : ∀ p ∈ (Finset.univ : Finset (Fin m)) ×ˢ F, g p ∈ cube m c := by
    intro ⟨k, x⟩ hp
    have hx := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
    by_cases hij : i = j
    · subst hij
      simp only [g, Function.update_self, add_sub_cancel_left]
      rw [ZMod.val_natCast_of_lt (k.isLt.trans_le hmL)]
      exact k.isLt
    · simp only [g, Function.update_of_ne hij]
      exact (Finset.mem_filter.mp hx).2 i
  have hg_inj : Set.InjOn g ↑((Finset.univ : Finset (Fin m)) ×ˢ F) := by
    intro ⟨k₁, x₁⟩ hp₁ ⟨k₂, x₂⟩ hp₂ hgeq
    have hx₁ : x₁ j = p₀ := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).2
    have hx₂ : x₂ j = p₀ := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).2
    have hj_eq := congrFun hgeq j
    simp only [g, Function.update_self] at hj_eq
    have hcast : ((k₁.val : ℕ) : ZMod L) = ((k₂.val : ℕ) : ZMod L) := add_left_cancel hj_eq
    have hk_eq : k₁ = k₂ := by
      apply Fin.ext
      have h1 := ZMod.val_natCast_of_lt (k₁.isLt.trans_le hmL)
      have h2 := ZMod.val_natCast_of_lt (k₂.isLt.trans_le hmL)
      rw [← h1, ← h2, hcast]
    have hx_eq : x₁ = x₂ := by
      funext i
      by_cases hij : i = j
      · subst hij; exact hx₁.trans hx₂.symm
      · have hi := congrFun hgeq i
        simpa only [g, Function.update_of_ne hij] using hi
    exact Prod.ext hk_eq hx_eq
  have hcard_prod : m * F.card ≤ m * m ^ (d.toNat - 1) := by
    calc m * F.card
        = ((Finset.univ : Finset (Fin m)) ×ˢ F).card := by simp
      _ = (((Finset.univ : Finset (Fin m)) ×ˢ F).image g).card :=
          (Finset.card_image_of_injOn hg_inj).symm
      _ ≤ (cube m c).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr hg_mem)
      _ = m ^ d.toNat := Cells.card_cube_eq hmL c
      _ = m * m ^ (d.toNat - 1) := by
          have hd1 : 1 ≤ d.toNat := by cases d <;> decide
          conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ, mul_comm]
  exact Nat.le_of_mul_le_mul_left hcard_prod (by omega)

private lemma exists_coord_flip {n : ℕ} {P : ℕ → Prop}
    (h0 : P 0) (hn : ¬P n) : ∃ k < n, P k ∧ ¬P (k + 1) := by
  induction n with
  | zero => exact (hn h0).elim
  | succ m ih =>
    by_cases hm : P m
    · exact ⟨m, Nat.lt_succ_self m, hm, hn⟩
    · obtain ⟨k, hk, hPk, hPk1⟩ := ih hm
      exact ⟨k, Nat.lt_succ_of_lt hk, hPk, hPk1⟩

/-- **Discrete exterior shell cardinality bound in a subcube `cube m c`** (`m ≤ q ≤ L`):
if at most `A` planes of `I` in each direction meet any `q`-cube, then for `1 ≤ r₁ ≤ r₂ ≤ q`
with `2 * r₂ < L`, the shell `{x ∈ cube m c ∩ Iᶜ | r₁ ≤ distSet x I ≤ r₂}` has at most
`2 d 3^d A (r₂ - r₁ + 1) m^{d - 1}` lattice sites. -/
theorem card_shell_cube_le {d : Dim} {L q m r₁ r₂ : ℕ} [NeZero L]
    (hqL : q ≤ L) (hm : 1 ≤ m) (hmq : m ≤ q)
    (hr₁ : 1 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂q : r₂ ≤ q) (h2r₂ : 2 * r₂ < L)
    {A : ℝ} {I : Region d L}
    (hplanes : ∀ z : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q z) j).card : ℝ) ≤ A)
    (c : Sites d L) :
    (((cube m c).filter fun x => x ∉ I ∧ r₁ ≤ distSet x I ∧ distSet x I ≤ r₂).card : ℝ) ≤
      2 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A *
        ((r₂ - r₁ + 1 : ℕ) : ℝ) * (m : ℝ) ^ (d.toNat - 1) := by
  have hj₀ : Fin d.toNat := ⟨0, by cases d <;> decide⟩
  have hA_nn : 0 ≤ A := (Nat.cast_nonneg _).trans (hplanes 0 hj₀)
  let S := (cube m c).filter fun x => x ∉ I ∧ r₁ ≤ distSet x I ∧ distSet x I ≤ r₂
  by_cases hI : I.Nonempty
  · let T := thicken d (r₂ : ℝ) (cube m c)
    let target : Fin d.toNat → ZMod L → ℕ → Bool → ZMod L :=
      fun j p r₀ b => if b then p + (r₀ : ZMod L) else p + 1 - (r₀ : ZMod L)
    have hcover : S ⊆
        (Finset.univ : Finset (Fin d.toNat)).biUnion fun j =>
          (planes d I T j).biUnion fun p =>
            (Finset.Icc r₁ r₂).biUnion fun r₀ =>
              ({true, false} : Finset Bool).biUnion fun b =>
                (cube m c).filter fun x => x j = target j p r₀ b := by
      intro x hxS
      obtain ⟨hx_cube, _, hlo, hhi⟩ := Finset.mem_filter.mp hxS
      let r₀ : ℕ := distSet x I
      have hr₀_ge1 : 1 ≤ r₀ := hr₁.trans hlo
      have hr₀_le : r₀ ≤ r₂ := hhi
      have h2r₀ : 2 * r₀ < L := by omega
      obtain ⟨y, hyI, hxy⟩ := exists_mem_distSet_eq x hI
      have hxy_r₀ : torusMaxDist x y = r₀ := hxy
      let y' : Sites d L := fun i =>
        if zmodDist (x i) (y i) = r₀ then
          if (x i - y i).val = r₀ then y i + 1 else y i - 1
        else y i
      have hy'_dist : ∀ i : Fin d.toNat, zmodDist (x i) (y' i) ≤ r₀ - 1 := by
        intro i
        have hi_le : zmodDist (x i) (y i) ≤ r₀ := by
          rw [← hxy_r₀]
          exact Finset.le_sup (f := fun j : Fin d.toNat =>
            min (x j - y j).val (L - (x j - y j).val)) (Finset.mem_univ i)
        dsimp only [y']
        by_cases hzi : zmodDist (x i) (y i) = r₀
        · rw [ite_eq_left hzi]
          by_cases hvi : (x i - y i).val = r₀
          · rw [ite_eq_left hvi]
            have hdiff : x i - (y i + 1) = (((r₀ - 1 : ℕ)) : ZMod L) := by
              have hxy_cast : x i - y i = (r₀ : ZMod L) := by
                rw [← hvi, ZMod.natCast_zmod_val]
              have hr₀_split : (r₀ : ZMod L) = (((r₀ - 1 : ℕ)) : ZMod L) + 1 := by
                have hnat : r₀ = (r₀ - 1) + 1 := by omega
                have hc := congrArg (Nat.cast : ℕ → ZMod L) hnat
                simpa only [Nat.cast_add, Nat.cast_one] using hc
              calc x i - (y i + 1) = (x i - y i) - 1 := by abel
                _ = (((r₀ - 1 : ℕ)) : ZMod L) := by rw [hxy_cast, hr₀_split]; ring
            unfold zmodDist
            rw [hdiff, ZMod.val_natCast_of_lt (by omega)]
            exact min_le_left _ _
          · rw [ite_eq_right hvi]
            have hLvi : L - (x i - y i).val = r₀ := by
              unfold zmodDist at hzi
              omega
            have hyx_cast : y i - x i = (r₀ : ZMod L) := by
              have hlt : (x i - y i).val < L := ZMod.val_lt _
              have hsub : ((L - (x i - y i).val : ℕ) : ZMod L) = -(x i - y i) := by
                rw [Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
              rw [← hLvi, hsub]
              abel
            have hdiff : (y i - 1) - x i = (((r₀ - 1 : ℕ)) : ZMod L) := by
              have hr₀_split : (r₀ : ZMod L) = (((r₀ - 1 : ℕ)) : ZMod L) + 1 := by
                have hnat : r₀ = (r₀ - 1) + 1 := by omega
                have hc := congrArg (Nat.cast : ℕ → ZMod L) hnat
                simpa only [Nat.cast_add, Nat.cast_one] using hc
              calc (y i - 1) - x i = (y i - x i) - 1 := by abel
                _ = (((r₀ - 1 : ℕ)) : ZMod L) := by rw [hyx_cast, hr₀_split]; ring
            rw [zmodDist_comm]
            unfold zmodDist
            rw [hdiff, ZMod.val_natCast_of_lt (by omega)]
            exact min_le_left _ _
        · rw [ite_eq_right hzi]
          omega
      have hy'_max : torusMaxDist x y' ≤ r₀ - 1 := by
        unfold torusMaxDist
        exact Finset.sup_le fun i _ => hy'_dist i
      have hy'_notMem : y' ∉ I := by
        intro hy'I
        have hle := distSet_le_of_mem x hy'I
        change r₀ ≤ torusMaxDist x y' at hle
        omega
      let w : ℕ → Sites d L := fun k i => if i.val < k then y' i else y i
      have hw0 : w 0 = y := by funext i; simp [w]
      have hwd : w d.toNat = y' := by funext i; simp [w, i.isLt]
      obtain ⟨k, hk_lt, hwk_in, hwk1_out⟩ :=
        exists_coord_flip (P := fun k => w k ∈ I) (by rwa [hw0]) (by rwa [hwd])
      let j : Fin d.toNat := ⟨k, hk_lt⟩
      have hw_in_T : ∀ n : ℕ, w n ∈ T := by
        intro n
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx_cube, ?_⟩
        rw [torusMaxDist_comm']
        have hle_r₀ : torusMaxDist x (w n) ≤ r₀ := by
          unfold torusMaxDist
          refine Finset.sup_le fun i _ => ?_
          change zmodDist (x i) (if i.val < n then y' i else y i) ≤ r₀
          split_ifs
          · exact (hy'_dist i).trans (by omega)
          · rw [← hxy_r₀]
            exact Finset.le_sup (f := fun t : Fin d.toNat =>
              min (x t - y t).val (L - (x t - y t).val)) (Finset.mem_univ i)
        have : torusMaxDist x (w n) ≤ r₂ := hle_r₀.trans hr₀_le
        exact_mod_cast this
      have hy'j_ne : y' j ≠ y j := by
        intro heq
        have hweq : w (k + 1) = w k := by
          funext i
          dsimp only [w]
          by_cases hik : i.val = k
          · have hij : i = j := Fin.ext hik
            subst hij
            simp [heq]
          · have hiff : (i.val < k + 1) ↔ (i.val < k) := by omega
            simp [hiff]
        rw [hweq] at hwk1_out
        exact hwk1_out hwk_in
      have hzj_eq : zmodDist (x j) (y j) = r₀ := by
        by_contra hne
        apply hy'j_ne
        dsimp [y']
        rw [ite_eq_right hne]
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
      by_cases hvj : (x j - y j).val = r₀
      · have hy'j : y' j = y j + 1 := by
          dsimp [y']; rw [ite_eq_left hzj_eq, ite_eq_left hvj]
        have hstep : w (k + 1) = w k + Pi.single j 1 := by
          funext i
          dsimp only [w, Pi.add_apply]
          by_cases hij : i = j
          · subst hij
            have h1 : ¬ (j.val < j.val) := Nat.lt_irrefl _
            have h2 : j.val < j.val + 1 := Nat.lt_succ_self _
            simp only [j, h1, h2, ↓reduceIte, Pi.single_eq_same, hy'j]
          · have hik : i.val ≠ k := fun h => hij (Fin.ext h)
            have hiff : (i.val < k + 1) ↔ (i.val < k) := by omega
            simp only [Pi.single_eq_of_ne hij, add_zero, hiff]
        have hwk_j : w k j = y j := by
          dsimp [w, j]; rw [ite_eq_right (Nat.lt_irrefl k)]
        have hp_mem : y j ∈ planes d I T j := by
          rw [← hwk_j]
          refine Finset.mem_image.mpr ⟨w k, Finset.mem_filter.mpr ⟨hw_in_T k, ?_⟩, rfl⟩
          rw [← hstep]
          tauto
        have hxj : x j = target j (y j) r₀ true := by
          dsimp [target]
          have : x j - y j = (r₀ : ZMod L) := by rw [← hvj, ZMod.natCast_zmod_val]
          calc x j = y j + (x j - y j) := by abel
            _ = y j + (r₀ : ZMod L) := by rw [this]
        refine Finset.mem_biUnion.mpr ⟨y j, hp_mem,
          Finset.mem_biUnion.mpr ⟨r₀, Finset.mem_Icc.mpr ⟨hlo, hhi⟩,
            Finset.mem_biUnion.mpr ⟨true, by simp,
              Finset.mem_filter.mpr ⟨hx_cube, hxj⟩⟩⟩⟩
      · have hy'j : y' j = y j - 1 := by
          dsimp [y']; rw [ite_eq_left hzj_eq, ite_eq_right hvj]
        have hLvj : L - (x j - y j).val = r₀ := by
          unfold zmodDist at hzj_eq; omega
        have hyx_cast : y j - x j = (r₀ : ZMod L) := by
          have hlt : (x j - y j).val < L := ZMod.val_lt _
          have hsub : ((L - (x j - y j).val : ℕ) : ZMod L) = -(x j - y j) := by
            rw [Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
          rw [← hLvj, hsub]; abel
        have hstep : w k = w (k + 1) + Pi.single j 1 := by
          funext i
          dsimp only [w, Pi.add_apply]
          by_cases hij : i = j
          · subst hij
            have h1 : ¬ (j.val < j.val) := Nat.lt_irrefl _
            have h2 : j.val < j.val + 1 := Nat.lt_succ_self _
            simp only [j, h1, h2, ↓reduceIte, Pi.single_eq_same, hy'j, sub_add_cancel]
          · have hik : i.val ≠ k := fun h => hij (Fin.ext h)
            have hiff : (i.val < k + 1) ↔ (i.val < k) := by omega
            simp only [Pi.single_eq_of_ne hij, add_zero, hiff]
        have hwk1_j : w (k + 1) j = y j - 1 := by
          dsimp [w, j]; rw [ite_eq_left (Nat.lt_succ_self k), hy'j]
        have hp_mem : y j - 1 ∈ planes d I T j := by
          rw [← hwk1_j]
          refine Finset.mem_image.mpr ⟨w (k + 1), Finset.mem_filter.mpr ⟨hw_in_T (k + 1), ?_⟩, rfl⟩
          rw [← hstep]
          tauto
        have hxj : x j = target j (y j - 1) r₀ false := by
          dsimp [target]
          calc x j = y j - (y j - x j) := by abel
            _ = (y j - 1) + 1 - (r₀ : ZMod L) := by rw [hyx_cast]; ring
        refine Finset.mem_biUnion.mpr ⟨y j - 1, hp_mem,
          Finset.mem_biUnion.mpr ⟨r₀, Finset.mem_Icc.mpr ⟨hlo, hhi⟩,
            Finset.mem_biUnion.mpr ⟨false, by simp,
              Finset.mem_filter.mpr ⟨hx_cube, hxj⟩⟩⟩⟩
    have hcard_bool : ({true, false} : Finset Bool).card = 2 := by decide
    have hcard_Icc : (Finset.Icc r₁ r₂).card = r₂ - r₁ + 1 := by
      rw [Nat.card_Icc]; omega
    have hnat : S.card ≤
        ∑ j : Fin d.toNat, (planes d I T j).card * ((r₂ - r₁ + 1) * (2 * m ^ (d.toNat - 1))) := by
      refine (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans ?_)
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 : ∀ p ∈ planes d I T j,
          ((Finset.Icc r₁ r₂).biUnion fun r₀ =>
            ({true, false} : Finset Bool).biUnion fun b =>
              (cube m c).filter fun x => x j = target j p r₀ b).card ≤
            (r₂ - r₁ + 1) * (2 * m ^ (d.toNat - 1)) := by
        intro p _
        have h2 : ∀ r₀ ∈ Finset.Icc r₁ r₂,
            (({true, false} : Finset Bool).biUnion fun b =>
              (cube m c).filter fun x => x j = target j p r₀ b).card ≤
              2 * m ^ (d.toNat - 1) := by
          intro r₀ _
          refine Finset.card_biUnion_le.trans ?_
          calc ∑ b ∈ ({true, false} : Finset Bool),
                ((cube m c).filter fun x => x j = target j p r₀ b).card
              ≤ ∑ _b ∈ ({true, false} : Finset Bool), m ^ (d.toNat - 1) :=
                Finset.sum_le_sum fun b _ => card_cube_slice_le hm (hmq.trans hqL) c j _
            _ = 2 * m ^ (d.toNat - 1) := by rw [Finset.sum_const, hcard_bool, smul_eq_mul]
        refine Finset.card_biUnion_le.trans ?_
        calc ∑ r₀ ∈ Finset.Icc r₁ r₂, _
            ≤ ∑ _r₀ ∈ Finset.Icc r₁ r₂, (2 * m ^ (d.toNat - 1)) := Finset.sum_le_sum h2
          _ = (r₂ - r₁ + 1) * (2 * m ^ (d.toNat - 1)) := by
              rw [Finset.sum_const, hcard_Icc, smul_eq_mul]
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ p ∈ planes d I T j, _
          ≤ ∑ _p ∈ planes d I T j, ((r₂ - r₁ + 1) * (2 * m ^ (d.toNat - 1))) := Finset.sum_le_sum h1
        _ = (planes d I T j).card * ((r₂ - r₁ + 1) * (2 * m ^ (d.toNat - 1))) := by
            rw [Finset.sum_const, smul_eq_mul]
    have hreal : (S.card : ℝ) ≤
        ∑ j : Fin d.toNat, ((planes d I T j).card : ℝ) *
          (((r₂ - r₁ + 1 : ℕ) : ℝ) * (2 * (m : ℝ) ^ (d.toNat - 1))) := by
      exact_mod_cast hnat
    have hr₂qR : (r₂ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr₂q
    calc (S.card : ℝ)
        ≤ ∑ j : Fin d.toNat, ((planes d I T j).card : ℝ) *
            (((r₂ - r₁ + 1 : ℕ) : ℝ) * (2 * (m : ℝ) ^ (d.toNat - 1))) := hreal
      _ ≤ ∑ _j : Fin d.toNat, ((3 : ℝ) ^ d.toNat * A) *
            (((r₂ - r₁ + 1 : ℕ) : ℝ) * (2 * (m : ℝ) ^ (d.toNat - 1))) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right
              (card_planes_thicken_cube_le hqL hmq hr₂qR hplanes c j) (by positivity)
      _ = 2 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A *
            ((r₂ - r₁ + 1 : ℕ) : ℝ) * (m : ℝ) ^ (d.toNat - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  · have hemp : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hhi := (Finset.mem_filter.mp hx).2.2.2
      simp only [distSet, hI, ↓reduceDIte] at hhi
      omega
    change (S.card : ℝ) ≤ _
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity

/-- **Rescaled volume bound on an exterior distance shell in `cube m c`**:
for `0 < R`, `0 ≤ a ≤ b`, `b * R ≤ q`, `2 * q < L`, and `1 ≤ m ≤ q`,
`vol d R {x ∈ cube m c ∩ Iᶜ | a ≤ u(x) ≤ b} ≤ 2 d 3^d A (b - a + 2 / R) (m / R)^{d - 1}`. -/
theorem vol_rescaledShell_cube_le {d : Dim} {L q m : ℕ} [NeZero L]
    (hqL : q ≤ L) (h2q : 2 * q < L) (hm : 1 ≤ m) (hmq : m ≤ q)
    {R a b A : ℝ} (hR : 0 < R) (ha : 0 ≤ a) (hab : a ≤ b) (hbq : b * R ≤ (q : ℝ))
    {I : Region d L}
    (hplanes : ∀ z : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q z) j).card : ℝ) ≤ A)
    (c : Sites d L) :
    vol d R ((cube m c).filter fun x =>
        x ∉ I ∧ a ≤ rescaledDist R I x ∧ rescaledDist R I x ≤ b) ≤
      2 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A *
        (b - a + 2 / R) * ((m : ℝ) / R) ^ (d.toNat - 1) := by
  have hj₀ : Fin d.toNat := ⟨0, by cases d <;> decide⟩
  have hA_nn : 0 ≤ A := (Nat.cast_nonneg _).trans (hplanes 0 hj₀)
  have hb : 0 ≤ b := ha.trans hab
  let r₁ : ℕ := max 1 ⌈a * R⌉₊
  let r₂ : ℕ := ⌊b * R⌋₊
  let S := (cube m c).filter fun x => x ∉ I ∧ a ≤ rescaledDist R I x ∧ rescaledDist R I x ≤ b
  have hsub : S ⊆ (cube m c).filter fun x => x ∉ I ∧ r₁ ≤ distSet x I ∧ distSet x I ≤ r₂ := by
    intro x hx
    obtain ⟨hxc, hxI, hlo, hhi⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hxc, hxI, max_le (distSet_pos_of_notMem hxI) ?_, ?_⟩
    · exact Nat.ceil_le.mpr ((le_div_iff₀ hR).mp hlo)
    · exact Nat.le_floor ((div_le_iff₀ hR).mp hhi)
  by_cases hr₁₂ : r₁ ≤ r₂
  · have hr₁_ge1 : 1 ≤ r₁ := le_max_left 1 _
    have hr₂_le_q : r₂ ≤ q := by
      have : (r₂ : ℝ) ≤ (q : ℝ) := (Nat.floor_le (by positivity)).trans hbq
      exact_mod_cast this
    have hcard := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (card_shell_cube_le hqL hm hmq hr₁_ge1 hr₁₂ hr₂_le_q (by omega) hplanes c)
    have hspan : ((r₂ - r₁ + 1 : ℕ) : ℝ) ≤ (b - a + 2 / R) * R := by
      have hr₂R : (r₂ : ℝ) ≤ b * R := Nat.floor_le (by positivity)
      have hr₁R : a * R ≤ (r₁ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
      have hcast : ((r₂ - r₁ + 1 : ℕ) : ℝ) = (r₂ : ℝ) - (r₁ : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hr₁₂, Nat.cast_one]
      have hmul : (b - a + 2 / R) * R = (b - a) * R + 2 := by field_simp [hR.ne']
      linarith
    have hd1 : 1 ≤ d.toNat := by cases d <;> decide
    have hRd : R ^ d.toNat = R * R ^ (d.toNat - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ, mul_comm]
    unfold vol
    calc (S.card : ℝ) / R ^ d.toNat
        ≤ (2 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A *
            ((r₂ - r₁ + 1 : ℕ) : ℝ) * (m : ℝ) ^ (d.toNat - 1)) / R ^ d.toNat :=
          div_le_div_of_nonneg_right hcard (pow_nonneg hR.le _)
      _ ≤ (2 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A *
            ((b - a + 2 / R) * R) * (m : ℝ) ^ (d.toNat - 1)) / R ^ d.toNat :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hspan (by positivity)) (by positivity))
            (pow_nonneg hR.le _)
      _ = 2 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A *
            (b - a + 2 / R) * ((m : ℝ) / R) ^ (d.toNat - 1) := by
          rw [hRd, div_pow]
          have hR_ne := hR.ne'
          have hRd1_ne : R ^ (d.toNat - 1) ≠ 0 := pow_ne_zero _ hR_ne
          field_simp [hR_ne, hRd1_ne]
  · have hemp : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hx' := Finset.mem_filter.mp (hsub hx)
      omega
    unfold vol
    change (S.card : ℝ) / R ^ d.toNat ≤ _
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    have : 0 ≤ b - a + 2 / R := add_nonneg (sub_nonneg.mpr hab) (by positivity)
    positivity

/-- Explicit dimension-only constant for the active-cell count per surface `q`-cube:
`activeCellsConst d = 18 * d * 9^d * 8^d`. -/
def activeCellsConst (d : Dim) : ℝ :=
  18 * (d.toNat : ℝ) * (9 : ℝ) ^ d.toNat * (8 : ℝ) ^ d.toNat

lemma activeCellsConst_pos (d : Dim) : 0 < activeCellsConst d := by
  have hd : 0 < (d.toNat : ℝ) := by cases d <;> norm_num [Dim.toNat]
  unfold activeCellsConst
  positivity

lemma torusMaxDist_le_of_mem_cube {d : Dim} {L m : ℕ} [NeZero L]
    {c x y : Sites d L} (hx : x ∈ cube m c) (hy : y ∈ cube m c) :
    torusMaxDist x y ≤ m := by
  unfold torusMaxDist
  refine Finset.sup_le fun i _ => ?_
  have hxi : (x i - c i).val < m := (Finset.mem_filter.mp hx).2 i
  have hyi : (y i - c i).val < m := (Finset.mem_filter.mp hy).2 i
  by_cases hle : (y i - c i).val ≤ (x i - c i).val
  · have hsub : x i - y i = (x i - c i) - (y i - c i) := by abel
    refine (min_le_left _ _).trans ?_
    rw [hsub, ZMod.val_sub hle]
    omega
  · rw [show min (x i - y i).val (L - (x i - y i).val) = zmodDist (x i) (y i) from rfl,
      zmodDist_comm]
    have hsub : y i - x i = (y i - c i) - (x i - c i) := by abel
    refine (min_le_left _ _).trans ?_
    rw [hsub, ZMod.val_sub (by omega)]
    omega

/-- **Active cell count per cube `cube q z_Q` in general dimension `d ∈ {2, 3}`**:
the number of cells `z_K ∈ K.origins` meeting `cube q z_Q ∩ Iᶜ ∩ {u ≤ 5 w}` is at most
`activeCellsConst d * A * ((q / R) / w)^{d - 1}`. -/
theorem card_activeCells_cube_le {d : Dim} {L q : ℕ} [NeZero L]
    (hq : 1 ≤ q) (hqL : q ≤ L) (h2q : 2 * q < L)
    {R w A : ℝ} (hR : 2 ≤ R) (hw : 1 ≤ w) (h6wq : 6 * w * R ≤ (q : ℝ))
    (K : Cells d L R w)
    {I : Region d L}
    (hplanes : ∀ z : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q z) j).card : ℝ) ≤ A)
    (z_Q : Sites d L) :
    (((K.origins.filter fun z_K =>
        ∃ x ∈ K.box z_K ∩ cube q z_Q, x ∉ I ∧ rescaledDist R I x ≤ 5 * w).card : ℝ)) ≤
      activeCellsConst d * A * (((q : ℝ) / R) / w) ^ (d.toNat - 1) := by
  have hR_pos : 0 < R := by linarith
  have hw_pos : 0 < w := by linarith
  have hk_le_q : K.k ≤ q := by
    have : (K.k : ℝ) ≤ (q : ℝ) := K.size.2.trans (by nlinarith)
    exact_mod_cast this
  let Act := K.origins.filter fun z_K =>
    ∃ x ∈ K.box z_K ∩ cube q z_Q, x ∉ I ∧ rescaledDist R I x ≤ 5 * w
  let U := (Finset.univ : Finset (Fin d.toNat → Fin 3)).biUnion fun s =>
    let z' := shift3 z_Q q s
    ((cube q z').filter fun y => y ∉ I ∧ 0 ≤ rescaledDist R I y ∧ rescaledDist R I y ≤ 6 * w) ∪
    ((cube q z').filter fun y => y ∉ Iᶜ ∧ 0 ≤ rescaledDist R Iᶜ y ∧ rescaledDist R Iᶜ y ≤ w)
  have hAct_sub : Act.biUnion K.box ⊆ U := by
    intro y hy
    obtain ⟨z_K, hz_K, hyK⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨_, x₀, hx₀_inter, hx₀_notI, hx₀_u⟩ := Finset.mem_filter.mp hz_K
    obtain ⟨hx₀K, hx₀Q⟩ := Finset.mem_inter.mp hx₀_inter
    have hyx₀ : torusMaxDist y x₀ ≤ K.k := torusMaxDist_le_of_mem_cube hyK hx₀K
    have hy_th : y ∈ thicken d (K.k : ℝ) (cube q z_Q) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, x₀, hx₀Q, by exact_mod_cast hyx₀⟩
    have hkR_q : (K.k : ℝ) ≤ (q : ℝ) := by exact_mod_cast hk_le_q
    have hy_shifts := thicken_cube_subset_three_shifts hqL le_rfl hkR_q z_Q hy_th
    obtain ⟨s, _, hys⟩ := Finset.mem_biUnion.mp hy_shifts
    refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, ?_⟩
    by_cases hyI : y ∈ I
    · apply Finset.mem_union_right
      have hy_notIc : y ∉ Iᶜ := by simp [hyI]
      have hx₀Ic : x₀ ∈ Iᶜ := Finset.mem_compl.mpr hx₀_notI
      have hdist_Ic : distSet y Iᶜ ≤ K.k := (distSet_le_of_mem y hx₀Ic).trans hyx₀
      have hu_Ic : rescaledDist R Iᶜ y ≤ w := by
        unfold rescaledDist
        have h1 : (distSet y Iᶜ : ℝ) ≤ (K.k : ℝ) := by exact_mod_cast hdist_Ic
        have h2 : (K.k : ℝ) ≤ w * R := K.size.2.trans (by nlinarith)
        exact (div_le_iff₀ hR_pos).mpr (h1.trans h2)
      exact Finset.mem_filter.mpr ⟨hys, hy_notIc, rescaledDist_nonneg hR_pos Iᶜ y, hu_Ic⟩
    · apply Finset.mem_union_left
      have hu_diff := abs_rescaledDist_sub_le hR_pos I y x₀
      have h1 : (torusMaxDist y x₀ : ℝ) / R ≤ w := by
        rw [div_le_iff₀ hR_pos]
        have ha : (torusMaxDist y x₀ : ℝ) ≤ (K.k : ℝ) := by exact_mod_cast hyx₀
        exact ha.trans (K.size.2.trans (by nlinarith))
      have hu_y : rescaledDist R I y ≤ 6 * w := by
        have := (abs_le.mp hu_diff).2
        linarith
      exact Finset.mem_filter.mpr ⟨hys, hyI, rescaledDist_nonneg hR_pos I y, hu_y⟩
  have hdisj_Act : Set.PairwiseDisjoint (Act : Set (Sites d L)) K.box :=
    cells_box_pairwiseDisjoint K |>.subset (Finset.filter_subset _ _)
  have hvol_lo : (Act.card : ℝ) * (w / 8) ^ d.toNat ≤ vol d R (Act.biUnion K.box) := by
    unfold vol
    rw [Finset.card_biUnion hdisj_Act]
    have hbox_lo : ∀ z_K ∈ Act, (w * R / 8) ^ d.toNat ≤ ((K.box z_K).card : ℝ) := by
      intro z_K _
      have hkL : K.k ≤ L := hk_le_q.trans hqL
      unfold Cells.box
      rw [Cells.card_cube_eq hkL z_K, Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) K.size.1 _
    rw [le_div_iff₀ (pow_pos hR_pos _)]
    calc (Act.card : ℝ) * (w / 8) ^ d.toNat * R ^ d.toNat
        = ∑ _z ∈ Act, (w * R / 8) ^ d.toNat := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc, ← mul_pow]
          ring
      _ ≤ ∑ z_K ∈ Act, ((K.box z_K).card : ℝ) := Finset.sum_le_sum hbox_lo
      _ = ((∑ z_K ∈ Act, (K.box z_K).card : ℕ) : ℝ) := (Nat.cast_sum _ _).symm
  have hvol_U : vol d R U ≤
      (3 : ℝ) ^ d.toNat *
        (18 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A * w * ((q : ℝ) / R) ^ (d.toNat - 1)) := by
    have hplanes_Ic : ∀ z : Sites d L, ∀ j : Fin d.toNat,
        ((planes d Iᶜ (cube q z) j).card : ℝ) ≤ A := by
      intro z j; rw [planes_compl]; exact hplanes z j
    have hU_nat : U.card ≤ ∑ s : Fin d.toNat → Fin 3,
        (((cube q (shift3 z_Q q s)).filter fun y =>
            y ∉ I ∧ 0 ≤ rescaledDist R I y ∧ rescaledDist R I y ≤ 6 * w).card +
          ((cube q (shift3 z_Q q s)).filter fun y =>
            y ∉ Iᶜ ∧ 0 ≤ rescaledDist R Iᶜ y ∧ rescaledDist R Iᶜ y ≤ w).card) :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s _ => Finset.card_union_le _ _)
    have hvol_sum : vol d R U ≤ ∑ s : Fin d.toNat → Fin 3,
        (vol d R ((cube q (shift3 z_Q q s)).filter fun y =>
            y ∉ I ∧ 0 ≤ rescaledDist R I y ∧ rescaledDist R I y ≤ 6 * w) +
          vol d R ((cube q (shift3 z_Q q s)).filter fun y =>
            y ∉ Iᶜ ∧ 0 ≤ rescaledDist R Iᶜ y ∧ rescaledDist R Iᶜ y ≤ w)) := by
      unfold vol
      simp_rw [← add_div]
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg hR_pos.le _)
      exact_mod_cast hU_nat
    refine hvol_sum.trans ?_
    have hper_s : ∀ s : Fin d.toNat → Fin 3,
        vol d R ((cube q (shift3 z_Q q s)).filter fun y =>
            y ∉ I ∧ 0 ≤ rescaledDist R I y ∧ rescaledDist R I y ≤ 6 * w) +
          vol d R ((cube q (shift3 z_Q q s)).filter fun y =>
            y ∉ Iᶜ ∧ 0 ≤ rescaledDist R Iᶜ y ∧ rescaledDist R Iᶜ y ≤ w) ≤
        18 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A * w * ((q : ℝ) / R) ^ (d.toNat - 1) := by
      intro s
      have h1 := vol_rescaledShell_cube_le hqL h2q hq le_rfl hR_pos le_rfl
        (by positivity : (0 : ℝ) ≤ 6 * w) h6wq hplanes (shift3 z_Q q s)
      have h2 := vol_rescaledShell_cube_le hqL h2q hq le_rfl hR_pos le_rfl
        hw_pos.le (by linarith : w * R ≤ (q : ℝ)) hplanes_Ic (shift3 z_Q q s)
      have h2R_le_w : 2 / R ≤ w := (div_le_iff₀ hR_pos).mpr (by nlinarith)
      have hj₀ : Fin d.toNat := ⟨0, by cases d <;> decide⟩
      have hA_nn : 0 ≤ A := (Nat.cast_nonneg _).trans (hplanes 0 hj₀)
      have h1' : 2 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A * (6 * w - 0 + 2 / R) *
          ((q : ℝ) / R) ^ (d.toNat - 1) ≤
          14 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A * w * ((q : ℝ) / R) ^ (d.toNat - 1) := by
        have : 6 * w - 0 + 2 / R ≤ 7 * w := by linarith
        nlinarith [show 0 ≤ (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A *
          ((q : ℝ) / R) ^ (d.toNat - 1) by positivity]
      have h2' : 2 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A * (w - 0 + 2 / R) *
          ((q : ℝ) / R) ^ (d.toNat - 1) ≤
          4 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A * w * ((q : ℝ) / R) ^ (d.toNat - 1) := by
        have : w - 0 + 2 / R ≤ 2 * w := by linarith
        nlinarith [show 0 ≤ (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A *
          ((q : ℝ) / R) ^ (d.toNat - 1) by positivity]
      linarith
    calc ∑ s : Fin d.toNat → Fin 3, _
        ≤ ∑ _s : Fin d.toNat → Fin 3,
            (18 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A * w * ((q : ℝ) / R) ^ (d.toNat - 1)) :=
          Finset.sum_le_sum fun s _ => hper_s s
      _ = (3 : ℝ) ^ d.toNat *
            (18 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A * w * ((q : ℝ) / R) ^ (d.toNat - 1)) := by
          simp
  have hvol_mono : vol d R (Act.biUnion K.box) ≤ vol d R U := by
    unfold vol
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card hAct_sub)) (pow_nonneg hR_pos.le _)
  have hcomb := hvol_lo.trans (hvol_mono.trans hvol_U)
  have hd1 : 1 ≤ d.toNat := by cases d <;> decide
  have hw8_pos : 0 < (w / 8) ^ d.toNat := pow_pos (by positivity) _
  rw [← le_div_iff₀ hw8_pos] at hcomb
  refine hcomb.trans (le_of_eq ?_)
  unfold activeCellsConst
  have h9 : ((3 : ℝ) ^ d.toNat) ^ 2 = (9 : ℝ) ^ d.toNat := by
    rw [sq, ← mul_pow]; norm_num
  have hw_split : w ^ d.toNat = w * w ^ (d.toNat - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ, mul_comm]
  rw [div_pow (w : ℝ) 8, div_pow ((q : ℝ) / R) w, hw_split]
  have hw_ne := hw_pos.ne'
  have hwd1_ne : w ^ (d.toNat - 1) ≠ 0 := pow_ne_zero _ hw_ne
  field_simp [hw_ne, hwd1_ne]
  rw [h9]
  ring

/-- Boundary bonds of `I` originating in a `q`-cube `cube q z_Q` number at most
`4 d² 3^d A q^{d - 1}`. -/
lemma card_boundary_cube_le {d : Dim} {L q : ℕ} [NeZero L]
    (hq : 1 ≤ q) (hqL : q ≤ L) (hL3 : 3 ≤ L)
    {A : ℝ} {I : Region d L}
    (hplanes : ∀ z : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q z) j).card : ℝ) ≤ A)
    (z_Q : Sites d L) :
    (((boundary d L I).filter fun e => e.1 ∈ cube q z_Q).card : ℝ) ≤
      4 * (d.toNat : ℝ) ^ 2 * (3 : ℝ) ^ d.toNat * A * (q : ℝ) ^ (d.toNat - 1) := by
  let S_x := (cube q z_Q).filter fun x => x ∉ Iᶜ ∧ 1 ≤ distSet x Iᶜ ∧ distSet x Iᶜ ≤ 1
  let step : Fin d.toNat ⊕ Fin d.toNat → Sites d L → Sites d L
    | Sum.inl j, x => x + Pi.single j 1
    | Sum.inr j, x => x - Pi.single j 1
  have hsub : ((boundary d L I).filter fun e => e.1 ∈ cube q z_Q) ⊆
      (S_x ×ˢ (Finset.univ : Finset (Fin d.toNat ⊕ Fin d.toNat))).image
        (fun p => (p.1, step p.2 p.1)) := by
    intro ⟨x, y⟩ he
    obtain ⟨hb, hxQ⟩ := Finset.mem_filter.mp he
    obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp hb
    obtain ⟨hxI, hyIc⟩ := Finset.mem_product.mp hprod
    have hxy1 : torusMaxDist x y ≤ 1 := torusMaxDist_le_one_of_adj hadj
    have hx_notIc : x ∉ Iᶜ := by simp [hxI]
    have hx_dist1 : distSet x Iᶜ ≤ 1 := (distSet_le_of_mem x hyIc).trans hxy1
    have hxS : x ∈ S_x :=
      Finset.mem_filter.mpr ⟨hxQ, hx_notIc, distSet_pos_of_notMem hx_notIc, hx_dist1⟩
    rcases hadj with ⟨_, j, hxy | hyx⟩
    · dsimp only at hxy
      refine Finset.mem_image.mpr
        ⟨(x, Sum.inl j), Finset.mem_product.mpr ⟨hxS, Finset.mem_univ _⟩, ?_⟩
      simp [step, hxy]
    · dsimp only at hyx
      refine Finset.mem_image.mpr
        ⟨(x, Sum.inr j), Finset.mem_product.mpr ⟨hxS, Finset.mem_univ _⟩, ?_⟩
      simp [step, hyx]
  have hcard_nat : ((boundary d L I).filter fun e => e.1 ∈ cube q z_Q).card ≤
      S_x.card * (2 * d.toNat) := by
    calc ((boundary d L I).filter fun e => e.1 ∈ cube q z_Q).card
        ≤ ((S_x ×ˢ (Finset.univ : Finset (Fin d.toNat ⊕ Fin d.toNat))).image _).card :=
          Finset.card_le_card hsub
      _ ≤ (S_x ×ˢ (Finset.univ : Finset (Fin d.toNat ⊕ Fin d.toNat))).card :=
          Finset.card_image_le
      _ = S_x.card * (2 * d.toNat) := by simp [two_mul]
  have hplanes_Ic : ∀ z : Sites d L, ∀ j : Fin d.toNat,
      ((planes d Iᶜ (cube q z) j).card : ℝ) ≤ A := by
    intro z j; rw [planes_compl]; exact hplanes z j
  have hSx := card_shell_cube_le hqL hq le_rfl le_rfl le_rfl hq (by omega) hplanes_Ic z_Q
  calc (((boundary d L I).filter fun e => e.1 ∈ cube q z_Q).card : ℝ)
      ≤ (S_x.card : ℝ) * (2 * (d.toNat : ℝ)) := by exact_mod_cast hcard_nat
    _ ≤ (2 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A *
          ((1 - 1 + 1 : ℕ) : ℝ) * (q : ℝ) ^ (d.toNat - 1)) * (2 * (d.toNat : ℝ)) :=
        mul_le_mul_of_nonneg_right hSx (by positivity)
    _ = 4 * (d.toNat : ℝ) ^ 2 * (3 : ℝ) ^ d.toNat * A * (q : ℝ) ^ (d.toNat - 1) := by
        norm_num; ring

/-- Total boundary bond count `|∂I|` localized to `S` (such as `surfaceCubes d q O`):
`((boundary d L I).card : ℝ) ≤ 4 d² 3^d A |S| q^{d - 1}`. -/
theorem card_boundary_le_surfaceCubes {d : Dim} {L q : ℕ} [NeZero L]
    (hq : 1 ≤ q) (hqL : q ≤ L) (hL3 : 3 ≤ L)
    {A : ℝ} {I : Region d L}
    (hplanes : ∀ z : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q z) j).card : ℝ) ≤ A)
    {S : Finset (Sites d L)}
    (hloc : ∀ z ∈ corners d L q, (cube q z ∩ rim d I).Nonempty → z ∈ S) :
    ((boundary d L I).card : ℝ) ≤
      4 * (d.toNat : ℝ) ^ 2 * (3 : ℝ) ^ d.toNat * A *
        (S.card : ℝ) * (q : ℝ) ^ (d.toNat - 1) := by
  have hcover : boundary d L I ⊆
      S.biUnion (fun z => (boundary d L I).filter fun e => e.1 ∈ cube q z) := by
    intro e he
    have he1_rim : e.1 ∈ rim d I := Finset.mem_image_of_mem _ he
    have he1_univ : e.1 ∈ (corners d L q).biUnion (cube q) := by
      rw [corners_biUnion_cube (by omega)]; exact Finset.mem_univ _
    obtain ⟨z, hz_cor, he1_cube⟩ := Finset.mem_biUnion.mp he1_univ
    have hzS : z ∈ S := hloc z hz_cor ⟨e.1, Finset.mem_inter.mpr ⟨he1_cube, he1_rim⟩⟩
    exact Finset.mem_biUnion.mpr ⟨z, hzS, Finset.mem_filter.mpr ⟨he, he1_cube⟩⟩
  have hnat : (boundary d L I).card ≤
      ∑ z ∈ S, ((boundary d L I).filter fun e => e.1 ∈ cube q z).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  calc ((boundary d L I).card : ℝ)
      ≤ ∑ z ∈ S, (((boundary d L I).filter fun e => e.1 ∈ cube q z).card : ℝ) := by
        exact_mod_cast hnat
    _ ≤ ∑ _z ∈ S,
          (4 * (d.toNat : ℝ) ^ 2 * (3 : ℝ) ^ d.toNat * A * (q : ℝ) ^ (d.toNat - 1)) :=
        Finset.sum_le_sum fun z _ => card_boundary_cube_le hq hqL hL3 hplanes z
    _ = 4 * (d.toNat : ℝ) ^ 2 * (3 : ℝ) ^ d.toNat * A *
          (S.card : ℝ) * (q : ℝ) ^ (d.toNat - 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-! ## Section 3: Equation (`g:eq:uu`) lower bound for snapped two-surface separation -/

/-- For the Section 8.1--13.1 primary snapped surface `I = snappedSurface m l O v ω` and second
surface `I' = secondSurface m l T O v ω'` (assuming both are nonempty), every torus site `x`
satisfies `T + 3 ≤ distSet x I + distSet x I' + 4 * l`. -/
theorem snapped_second_distSet_sum_ge {d : Dim} {L m l T : ℕ} [NeZero L]
    (hp : Geometry.ValidCellParams L m l)
    (O : Region d L) (v : Sites d L)
    (ω ω' : Geometry.PartSample d.toNat L m l)
    (hI : (Geometry.snappedSurface m l O v ω).Nonempty)
    (hI' : (Geometry.secondSurface m l T O v ω').Nonempty)
    (x : Sites d L) :
    T + 3 ≤ distSet x (Geometry.snappedSurface m l O v ω) +
      distSet x (Geometry.secondSurface m l T O v ω') + 4 * l := by
  let I := Geometry.snappedSurface m l O v ω
  let I' := Geometry.secondSurface m l T O v ω'
  obtain ⟨z, hzI, hxz⟩ := exists_mem_distSet_eq x hI
  obtain ⟨z', hz'I', hxz'⟩ := exists_mem_distSet_eq x hI'
  obtain ⟨z₀, hz₀, hzz₀⟩ :=
    Geometry.exists_mem_shiftSet_lt_two_l_of_mem_snappedSurface hp hzI
  have hz'_snap : z' ∈ Geometry.snappedSurface m l (Geometry.outerSet T O) v ω' := hz'I'
  obtain ⟨z'₀, hz'₀, hz'z'₀⟩ :=
    Geometry.exists_mem_shiftSet_lt_two_l_of_mem_snappedSurface hp hz'_snap
  rw [← Geometry.outerSet_shiftSet] at hz'₀
  have hT_lt : T < torusMaxDist z'₀ z₀ :=
    (Finset.mem_filter.mp hz'₀).2 z₀ hz₀
  have htri : torusMaxDist z'₀ z₀ ≤
      torusMaxDist z'₀ z' + torusMaxDist z' x + torusMaxDist x z + torusMaxDist z z₀ := by
    calc torusMaxDist z'₀ z₀
        ≤ torusMaxDist z'₀ z' + torusMaxDist z' z₀ := torusMaxDist_triangle z'₀ z' z₀
      _ ≤ torusMaxDist z'₀ z' + (torusMaxDist z' x + torusMaxDist x z₀) :=
          Nat.add_le_add_left (torusMaxDist_triangle z' x z₀) _
      _ ≤ torusMaxDist z'₀ z' + (torusMaxDist z' x + (torusMaxDist x z + torusMaxDist z z₀)) :=
          Nat.add_le_add_left (Nat.add_le_add_left (torusMaxDist_triangle x z z₀) _) _
      _ = torusMaxDist z'₀ z' + torusMaxDist z' x + torusMaxDist x z + torusMaxDist z z₀ := by
          omega
  rw [torusMaxDist_comm' z'₀ z', torusMaxDist_comm' z' x, hxz, hxz'] at htri
  have hl1 := hp.l_pos
  omega

/-! ## Section 4: Antiferromagnetic trial states on hole-free partition cells `D ⊂ 𝔄` -/

/-- **Unconditional existence of the Section 13.2 cell antiferromagnet `η_D` (`D ⊂ 𝔄`)**:
for every periodic box `B : Geometry.TorusBox d.toNat L` (`D = B.sites`) with sides in `[l, 2 l]`,
`1 ≤ l`, and `2 * l + 2 ≤ L`, there exists an undoped unit-norm torus wave `η_D : Wave d L`
achieving `singlets d D η_D ≥ (a - 4 d / l) |D|`. -/
theorem exists_torusBox_antiferromagnet {d : Dim} {L l : ℕ} [NeZero L]
    (hl : 1 ≤ l) (hL : 2 * l + 2 ≤ L)
    (B : Geometry.TorusBox d.toNat L)
    (hside : ∀ i : Fin d.toNat, l ≤ B.side i ∧ B.side i ≤ 2 * l) :
    let D : Region d L := B.sites
    ∃ η_D : Wave d L,
      SuppOn (fun ξ => (holes ξ).card = 0) η_D ∧
      nsq η_D = 1 ∧
      (exchangeDensity d.toNat - 4 * d.toReal / (l : ℝ)) * (D.card : ℝ) ≤
        singlets d D η_D := by
  intro D
  let G_D := subGraph (torusGraph d.toNat L) (· ∈ D)
  obtain ⟨ψ, hψ_supp, hψ_norm, hψ_ex⟩ := ExDensity.exists_exMax G_D
  let e : ↥D ↪ Sites d L := Function.Embedding.subtype (· ∈ D)
  let η_D : Wave d L := Pad.liftWave e ψ
  refine ⟨η_D, Pad.lift_sector e hψ_supp, (Pad.lift_norm e ψ).trans hψ_norm, ?_⟩
  have hsing_pair : ∀ u v : ↥D,
      qf (singletMat (e u) (e v)) η_D = qf (singletMat u v) ψ := by
    intro u v
    dsimp [η_D]
    rw [Pad.lift_qf]
    congr 1
    funext ξ ζ
    simp only [singletMat, Pad.put_apply, Pad.put_swap, (Pad.put_inj e).eq_iff]
  have hsing_eq : singlets d D η_D = exMax G_D := by
    rw [← hψ_ex, ExDensity.qf_exchangeMat]
    unfold singlets bonds
    rw [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹, ← one_div]
    congr 1
    rw [Finset.sum_filter, Finset.sum_product, ← Finset.sum_coe_sort D]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_coe_sort D]
    refine Finset.sum_congr rfl fun v _ => ?_
    change (if G_D.Adj u v then qf (singletMat (e u) (e v)) η_D else 0) = _
    split_ifs
    · exact hsing_pair u v
    · rfl
  let S₀ : Finset (Fin d.toNat → ℤ) := latBox (0 : Fin d.toNat → ℤ) B.side
  let toD : {u // u ∈ S₀} → ↥D := fun u =>
    ⟨fun i => B.corner i + (u.1 i : ZMod L), by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
      have hui := ExDensity.mem_latBox.mp u.2 i
      have h0 : 0 ≤ u.1 i := by simpa using hui.1
      have hlt_side : (u.1 i).toNat < B.side i := by
        have : u.1 i < (B.side i : ℤ) := by simpa using hui.2
        omega
      have hcast : (u.1 i : ZMod L) = (((u.1 i).toNat : ℕ) : ZMod L) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
      have hlt_L : (u.1 i).toNat < L := lt_of_lt_of_le hlt_side ((hside i).2.trans (by omega))
      rw [add_sub_cancel_left, hcast, ZMod.val_natCast_of_lt hlt_L]
      exact hlt_side⟩
  let fromD : ↥D → {u // u ∈ S₀} := fun x =>
    ⟨fun i => ((x.1 i - B.corner i).val : ℤ), by
      rw [ExDensity.mem_latBox]
      intro i
      have hxi : (x.1 i - B.corner i).val < B.side i := (Finset.mem_filter.mp x.2).2 i
      dsimp only [Pi.zero_apply]
      rw [zero_add]
      exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hxi⟩⟩
  let φ : {u // u ∈ S₀} ≃ ↥D :=
    { toFun := toD
      invFun := fromD
      left_inv := fun u => by
        apply Subtype.ext; funext i
        dsimp only [toD, fromD]
        have hui := ExDensity.mem_latBox.mp u.2 i
        have h0 : 0 ≤ u.1 i := by simpa using hui.1
        have hlt_L : (u.1 i).toNat < L := by
          have : u.1 i < (B.side i : ℤ) := by simpa using hui.2
          have := (hside i).2
          omega
        have hcast : (u.1 i : ZMod L) = (((u.1 i).toNat : ℕ) : ZMod L) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
        rw [add_sub_cancel_left, hcast, ZMod.val_natCast_of_lt hlt_L, Int.toNat_of_nonneg h0]
      right_inv := fun x => by
        apply Subtype.ext; funext i
        dsimp only [toD, fromD]
        rw [Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel] }
  have hex_congr : exMax (regionGraph S₀) = exMax G_D := by
    refine ExDensity.exMax_congr φ fun u v => ?_
    constructor
    · intro hadj
      have hne_u : u ≠ v := (regionGraph S₀).ne_of_adj hadj
      have hne_φ : (φ u).1 ≠ (φ v).1 := fun h => hne_u (φ.injective (Subtype.ext h))
      refine ⟨hne_φ, ?_⟩
      rcases hadj with ⟨j, h | h⟩
      · refine ⟨j, Or.inl ?_⟩
        funext i
        change B.corner i + (v.1 i : ZMod L) =
          (B.corner i + (u.1 i : ZMod L)) + (Pi.single j (1 : ZMod L) : Sites d L) i
        have hi := congrFun h i
        simp only [Pi.add_apply] at hi
        rw [hi, Int.cast_add]
        by_cases hij : i = j
        · subst hij; simp [add_assoc]
        · simp [Pi.single_eq_of_ne hij]
      · refine ⟨j, Or.inr ?_⟩
        funext i
        change B.corner i + (u.1 i : ZMod L) =
          (B.corner i + (v.1 i : ZMod L)) + (Pi.single j (1 : ZMod L) : Sites d L) i
        have hi := congrFun h i
        simp only [Pi.add_apply] at hi
        rw [hi, Int.cast_add]
        by_cases hij : i = j
        · subst hij; simp [add_assoc]
        · simp [Pi.single_eq_of_ne hij]
    · rintro ⟨_, j, h | h⟩
      · refine ⟨j, Or.inl ?_⟩
        funext i
        have hi := congrFun h i
        change B.corner i + (v.1 i : ZMod L) =
          (B.corner i + (u.1 i : ZMod L)) + (Pi.single j (1 : ZMod L) : Sites d L) i at hi
        have hcast : (v.1 i : ZMod L) = ((u.1 i + (Pi.single j (1 : ℤ) : Fin d.toNat → ℤ) i : ℤ) : ZMod L) := by
          rw [Int.cast_add]
          by_cases hij : i = j
          · subst hij
            simp only [Pi.single_eq_same, Int.cast_one] at hi ⊢
            exact add_left_cancel (hi.trans (add_assoc _ _ _))
          · simp only [Pi.single_eq_of_ne hij, add_zero, Int.cast_zero] at hi ⊢
            exact add_left_cancel hi
        obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).mp hcast.symm
        have hui := ExDensity.mem_latBox.mp u.2 i
        have hvi := ExDensity.mem_latBox.mp v.2 i
        have hpi : 0 ≤ (Pi.single j (1 : ℤ) : Fin d.toNat → ℤ) i ∧
            (Pi.single j (1 : ℤ) : Fin d.toNat → ℤ) i ≤ 1 := by
          by_cases hij : i = j <;> simp [hij]
        have hbs := (hside i).2
        have hk0 : k = 0 := by
          by_contra hkne
          rcases lt_or_gt_of_ne hkne with hlt | hgt
          · have : k ≤ -1 := by omega
            nlinarith [hui.1, hui.2, hvi.1, hvi.2, hpi.1, hpi.2]
          · have : 1 ≤ k := by omega
            nlinarith [hui.1, hui.2, hvi.1, hvi.2, hpi.1, hpi.2]
        rw [hk0, mul_zero] at hk
        dsimp only [Pi.add_apply]
        omega
      · refine ⟨j, Or.inr ?_⟩
        funext i
        have hi := congrFun h i
        change B.corner i + (u.1 i : ZMod L) =
          (B.corner i + (v.1 i : ZMod L)) + (Pi.single j (1 : ZMod L) : Sites d L) i at hi
        have hcast : (u.1 i : ZMod L) = ((v.1 i + (Pi.single j (1 : ℤ) : Fin d.toNat → ℤ) i : ℤ) : ZMod L) := by
          rw [Int.cast_add]
          by_cases hij : i = j
          · subst hij
            simp only [Pi.single_eq_same, Int.cast_one] at hi ⊢
            exact add_left_cancel (hi.trans (add_assoc _ _ _))
          · simp only [Pi.single_eq_of_ne hij, add_zero, Int.cast_zero] at hi ⊢
            exact add_left_cancel hi
        obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).mp hcast.symm
        have hui := ExDensity.mem_latBox.mp u.2 i
        have hvi := ExDensity.mem_latBox.mp v.2 i
        have hpi : 0 ≤ (Pi.single j (1 : ℤ) : Fin d.toNat → ℤ) i ∧
            (Pi.single j (1 : ℤ) : Fin d.toNat → ℤ) i ≤ 1 := by
          by_cases hij : i = j <;> simp [hij]
        have hbs := (hside i).2
        have hk0 : k = 0 := by
          by_contra hkne
          rcases lt_or_gt_of_ne hkne with hlt | hgt
          · have : k ≤ -1 := by omega
            nlinarith [hui.1, hui.2, hvi.1, hvi.2, hpi.1, hpi.2]
          · have : 1 ≤ k := by omega
            nlinarith [hui.1, hui.2, hvi.1, hvi.2, hpi.1, hpi.2]
        rw [hk0, mul_zero] at hk
        dsimp only [Pi.add_apply]
        omega
  have hcard_eq : S₀.card = D.card := by
    have h := Fintype.card_congr φ
    simpa using h
  have hbox := ExDensity.boxDensity_mul_le' (0 : Fin d.toNat → ℤ) hl (fun j => (hside j).1)
  rw [← exchangeDensity_eq d.toNat] at hbox
  change exchangeDensity d.toNat * (S₀.card : ℝ) ≤
    exMax (regionGraph S₀) + 4 * (d.toNat : ℝ) / (l : ℝ) * (S₀.card : ℝ) at hbox
  have hd_cast : (d.toNat : ℝ) = d.toReal := by cases d <;> norm_num [Dim.toNat, Dim.toReal]
  rw [hsing_eq, ← hex_congr, ← hcard_eq, ← hd_cast]
  linarith

/-- Direct specialization of `exists_torusBox_antiferromagnet` to every Section 8.1 random
partition cell `Geometry.cell L m l ω J`. -/
theorem exists_randomCell_antiferromagnet {d : Dim} {L m l : ℕ} [NeZero L]
    (hp : Geometry.ValidCellParams L m l) (hL : 2 * l + 2 ≤ L)
    (ω : Geometry.PartSample d.toNat L m l) (J : Geometry.CellIdx d.toNat m) :
    let D : Region d L := Geometry.cell L m l ω J
    ∃ η_D : Wave d L,
      SuppOn (fun ξ => (holes ξ).card = 0) η_D ∧
      nsq η_D = 1 ∧
      (exchangeDensity d.toNat - 4 * d.toReal / (l : ℝ)) * (D.card : ℝ) ≤
        singlets d D η_D :=
  exists_torusBox_antiferromagnet hp.l_pos hL
    (Geometry.cellBox L m l ω J) (Geometry.cellSide_bounds hp ω J)

/-! ## Section 5: Exchange energy comparison for the glued state `Ξ` -/

/-- Rescaled exchange excess `(a / d * (|bonds(Y)| / 2) * nsq f - singlets d Y f) / R^d`
appearing in `surfaceEnergy d R μ Y f`. -/
def exchangeExcess (d : Dim) {L : ℕ} [NeZero L]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (R : ℝ) (Y : Region d L) (f : TJConf (Sites d L) → H) : ℝ :=
  (exchangeDensity d.toNat / d.toReal * ((bonds d L Y).card / (2 : ℝ)) * nsq f -
    singlets d Y f) / R ^ d.toNat

lemma surfaceEnergy_eq_kin_occ_add_exchangeExcess (d : Dim) {L : ℕ} [NeZero L]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (R μ : ℝ) (Y : Region d L) (f : TJConf (Sites d L) → H) :
    surfaceEnergy d R μ Y f =
      R ^ 2 * kinetic d Y f - μ * occupation d Y f + exchangeExcess d R Y f := rfl

lemma singlets_superadd_disjoint (d : Dim) {L : ℕ} [NeZero L]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (g : ι → Region d L)
    (hdisj : Set.PairwiseDisjoint (S : Set ι) g)
    {Y : Region d L} (hsub : ∀ i ∈ S, g i ⊆ Y)
    (f : TJConf (Sites d L) → H) :
    ∑ i ∈ S, singlets d (g i) f ≤ singlets d Y f := by
  have hb_disj : Set.PairwiseDisjoint (S : Set ι) (fun i => bonds d L (g i)) := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro e hei hej
    have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp hei).1).1
    have h2 := (Finset.mem_product.mp (Finset.mem_filter.mp hej).1).1
    exact Finset.disjoint_left.mp (hdisj hi hj hne) h1 h2
  have hb_sub : S.biUnion (fun i => bonds d L (g i)) ⊆ bonds d L Y := by
    intro e he
    obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp he
    obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp hei
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprod
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hsub i hi h1, hsub i hi h2⟩, hadj⟩
  unfold singlets
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  rw [← Finset.sum_biUnion hb_disj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hb_sub
    fun e _ _ => Compare.qf_singletMat_nonneg e.1 e.2 f

/-- **Exchange part of Lemma 13.2 (`g:lem:price`, general dimension `d ∈ {2, 3}`)**:
for disjoint interior regions `I, I' : Region d L` (`ℒ = (I ∪ I')ᶜ`), any pairwise-disjoint family
`𝒜` of hole-free cells `D ⊆ ℒ` carrying antiferromagnetic trial states (`singlets d D Ξ ≥ (a - 4d/l)|D|`),
and unit-norm states `Ψ, Φ, Ξ` with `singlets d I Ψ ≤ singlets d I Ξ` and
`singlets d I' Φ ≤ singlets d I' Ξ`, the rescaled exchange excess difference satisfies
`exchangeExcess(Λ, Ξ) - exchangeExcess(I, Ψ) - exchangeExcess(I', Φ) ≤
  a vol(ℒ \ 𝒜_tot) + (4 d / l) vol(𝒜_tot) + (a / (2 d)) (|∂I| + |∂I'|) / R^d`. -/
theorem exchangeExcess_glued_le {d : Dim} {L l : ℕ} [NeZero L]
    {H₁ H₂ H : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hL : 4 ≤ L) {R : ℝ} (hR : 0 < R)
    {I I' : Region d L} (hII' : Disjoint I I')
    (𝒜 : Finset (Region d L))
    (h𝒜_disj : Set.PairwiseDisjoint (𝒜 : Set (Region d L)) id)
    (h𝒜_sub : ∀ D ∈ 𝒜, D ⊆ (I ∪ I')ᶜ)
    {Ψ : TJConf (Sites d L) → H₁} (hΨ : nsq Ψ = 1)
    {Φ : TJConf (Sites d L) → H₂} (hΦ : nsq Φ = 1)
    {Ξ : TJConf (Sites d L) → H} (hΞ : nsq Ξ = 1)
    (hsing_I : singlets d I Ψ ≤ singlets d I Ξ)
    (hsing_I' : singlets d I' Φ ≤ singlets d I' Ξ)
    (hsing_𝒜 : ∀ D ∈ 𝒜,
      (exchangeDensity d.toNat - 4 * d.toReal / (l : ℝ)) * (D.card : ℝ) ≤ singlets d D Ξ) :
    let ℒ := (I ∪ I')ᶜ
    let A_tot := 𝒜.biUnion id
    exchangeExcess d R Finset.univ Ξ - exchangeExcess d R I Ψ - exchangeExcess d R I' Φ ≤
      exchangeDensity d.toNat * vol d R (ℒ \ A_tot) +
        (4 * d.toReal / (l : ℝ)) * vol d R A_tot +
        (exchangeDensity d.toNat / (2 * d.toReal)) *
          (((boundary d L I).card : ℝ) + ((boundary d L I').card : ℝ)) / R ^ d.toNat := by
  intro ℒ A_tot
  have hd_pos := Sec1.dim_toReal_pos d
  have hRd_pos : 0 < R ^ d.toNat := pow_pos hR _
  have hA_sub_ℒ : A_tot ⊆ ℒ := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := Finset.mem_biUnion.mp hx
    exact h𝒜_sub D hD hxD
  have hA_card : (∑ D ∈ 𝒜, (D.card : ℝ)) = (A_tot.card : ℝ) := by
    have : A_tot.card = ∑ D ∈ 𝒜, D.card := Finset.card_biUnion h𝒜_disj
    exact_mod_cast this.symm
  -- Pairwise disjointness of `I`, `I'`, and `A_tot`:
  let reg3 : Fin 3 → Region d L
    | 0 => I
    | 1 => I'
    | 2 => A_tot
  have hdisj3 : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) reg3 := by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hII'
    · apply Finset.disjoint_left.mpr
      intro x hxI hxA
      exact (Finset.mem_compl.mp (hA_sub_ℒ hxA)) (Finset.mem_union_left _ hxI)
    · exact hII'.symm
    · exact (hij rfl).elim
    · apply Finset.disjoint_left.mpr
      intro x hxI' hxA
      exact (Finset.mem_compl.mp (hA_sub_ℒ hxA)) (Finset.mem_union_right _ hxI')
    · apply Finset.disjoint_left.mpr
      intro x hxA hxI
      exact (Finset.mem_compl.mp (hA_sub_ℒ hxA)) (Finset.mem_union_left _ hxI)
    · apply Finset.disjoint_left.mpr
      intro x hxA hxI'
      exact (Finset.mem_compl.mp (hA_sub_ℒ hxA)) (Finset.mem_union_right _ hxI')
    · exact (hij rfl).elim
  have hsing_Atot :
      (exchangeDensity d.toNat - 4 * d.toReal / (l : ℝ)) * (A_tot.card : ℝ) ≤
        singlets d A_tot Ξ := by
    calc (exchangeDensity d.toNat - 4 * d.toReal / (l : ℝ)) * (A_tot.card : ℝ)
        = ∑ D ∈ 𝒜, (exchangeDensity d.toNat - 4 * d.toReal / (l : ℝ)) * (D.card : ℝ) := by
          rw [← Finset.mul_sum, hA_card]
      _ ≤ ∑ D ∈ 𝒜, singlets d D Ξ := Finset.sum_le_sum hsing_𝒜
      _ ≤ singlets d A_tot Ξ :=
          singlets_superadd_disjoint d 𝒜 id h𝒜_disj
            (fun D hD x hx => Finset.mem_biUnion.mpr ⟨D, hD, hx⟩) Ξ
  have hsing_univ :
      singlets d I Ψ + singlets d I' Φ +
        (exchangeDensity d.toNat - 4 * d.toReal / (l : ℝ)) * (A_tot.card : ℝ) ≤
      singlets d Finset.univ Ξ := by
    have h3 := singlets_superadd_disjoint d (Finset.univ : Finset (Fin 3)) reg3 hdisj3
      (fun _ _ => Finset.subset_univ _) Ξ
    rw [Fin.sum_univ_three] at h3
    dsimp [reg3] at h3
    linarith
  -- Background bond counts via `Cut.internal_count`:
  have hbdry_univ : boundary d L (Finset.univ : Region d L) = ∅ := by
    ext e; simp [boundary]
  have hbg_fn : ∀ Y : Region d L,
      exchangeDensity d.toNat / d.toReal * ((bonds d L Y).card / (2 : ℝ)) =
        exchangeDensity d.toNat * (Y.card : ℝ) -
          (exchangeDensity d.toNat / (2 * d.toReal)) * ((boundary d L Y).card : ℝ) := by
    intro Y
    have hc := internal_count d hL Y
    field_simp [hd_pos.ne']
    linarith only [congrArg (exchangeDensity d.toNat * ·) hc]
  have hbg_univ :
      exchangeDensity d.toNat / d.toReal *
        ((bonds d L (Finset.univ : Region d L)).card / (2 : ℝ)) =
      exchangeDensity d.toNat * ((Finset.univ : Region d L).card : ℝ) := by
    rw [hbg_fn Finset.univ, hbdry_univ, Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero]
  have hcard_univ :
      ((Finset.univ : Region d L).card : ℝ) = (I.card : ℝ) + (I'.card : ℝ) + (ℒ.card : ℝ) := by
    have h1 : (I ∪ I').card + ℒ.card = (Finset.univ : Region d L).card :=
      Finset.card_add_card_compl (I ∪ I')
    have h2 : (I ∪ I').card = I.card + I'.card := Finset.card_union_of_disjoint hII'
    exact_mod_cast (h2 ▸ h1).symm
  have hcard_sdiff : (ℒ.card : ℝ) - (A_tot.card : ℝ) = ((ℒ \ A_tot).card : ℝ) := by
    have h := Finset.card_sdiff_add_card_eq_card hA_sub_ℒ
    have hR' : ((ℒ \ A_tot).card : ℝ) + (A_tot.card : ℝ) = (ℒ.card : ℝ) := by exact_mod_cast h
    linarith
  have hsdiff_a :
      exchangeDensity d.toNat * (ℒ.card : ℝ) - exchangeDensity d.toNat * (A_tot.card : ℝ) =
        exchangeDensity d.toNat * ((ℒ \ A_tot).card : ℝ) := by
    rw [← mul_sub, hcard_sdiff]
  rw [sub_mul] at hsing_univ
  unfold exchangeExcess vol
  rw [hΨ, hΦ, hΞ, mul_one, mul_one, mul_one, hbg_univ, hbg_fn I, hbg_fn I', hcard_univ]
  have hnum :
      (exchangeDensity d.toNat * ((I.card : ℝ) + (I'.card : ℝ) + (ℒ.card : ℝ)) -
        singlets d Finset.univ Ξ) -
      (exchangeDensity d.toNat * (I.card : ℝ) -
        exchangeDensity d.toNat / (2 * d.toReal) * ((boundary d L I).card : ℝ) -
        singlets d I Ψ) -
      (exchangeDensity d.toNat * (I'.card : ℝ) -
        exchangeDensity d.toNat / (2 * d.toReal) * ((boundary d L I').card : ℝ) -
        singlets d I' Φ) ≤
      exchangeDensity d.toNat * ((ℒ \ A_tot).card : ℝ) +
        (4 * d.toReal / (l : ℝ)) * (A_tot.card : ℝ) +
        (exchangeDensity d.toNat / (2 * d.toReal)) *
          (((boundary d L I).card : ℝ) + ((boundary d L I').card : ℝ)) := by
    linarith [hsing_univ, hsdiff_a]
  calc _ = ((exchangeDensity d.toNat * ((I.card : ℝ) + (I'.card : ℝ) + (ℒ.card : ℝ)) -
            singlets d Finset.univ Ξ) -
          (exchangeDensity d.toNat * (I.card : ℝ) -
            exchangeDensity d.toNat / (2 * d.toReal) * ((boundary d L I).card : ℝ) -
            singlets d I Ψ) -
          (exchangeDensity d.toNat * (I'.card : ℝ) -
            exchangeDensity d.toNat / (2 * d.toReal) * ((boundary d L I').card : ℝ) -
            singlets d I' Φ)) / R ^ d.toNat := by ring
    _ ≤ (exchangeDensity d.toNat * ((ℒ \ A_tot).card : ℝ) +
          (4 * d.toReal / (l : ℝ)) * (A_tot.card : ℝ) +
          (exchangeDensity d.toNat / (2 * d.toReal)) *
            (((boundary d L I).card : ℝ) + ((boundary d L I').card : ℝ))) / R ^ d.toNat :=
        div_le_div_of_nonneg_right hnum hRd_pos.le
    _ = _ := by ring

end GluePrice
end WeakExchange
