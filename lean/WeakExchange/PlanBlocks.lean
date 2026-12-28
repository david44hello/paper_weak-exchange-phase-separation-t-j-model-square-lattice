-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Grid
public import WeakExchange.Neighbors
public import WeakExchange.Scales
import Mathlib

/-!
# Multi-scale 4-adic blocks on periodic grids

Base cubes have level zero and lattice side `q`. Blocks of level `j` have
side `q * 4 ^ j` and are indexed by their corners on the torus. When `q * 4 ^ k`
divides `L`, aligned blocks at every level `j ≤ k` do not wrap across zero in
representative coordinates, form pairwise disjoint partitions of the base
corners, and carry smoothed cutoffs whose squares sum the base cutoffs.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open HubbardCoexistence HubbardFerro HubbardSurface HubbardCoexistence.Phys

/-- Lattice side length of a block at 0-indexed level `j`, with ratio four. -/
def blockSide (q j : ℕ) : ℕ := q * 4 ^ j

@[simp] lemma blockSide_zero (q : ℕ) : blockSide q 0 = q := by
  simp [blockSide]

lemma blockSide_succ (q j : ℕ) : blockSide q (j + 1) = blockSide q j * 4 := by
  simp [blockSide, pow_succ, mul_assoc]

lemma blockSide_pos {q : ℕ} (hq : 0 < q) (j : ℕ) : 0 < blockSide q j := by
  unfold blockSide; positivity

lemma dvd_blockSide (q j : ℕ) : q ∣ blockSide q j :=
  dvd_mul_right q (4 ^ j)

lemma blockSide_dvd_of_le (q : ℕ) {i j : ℕ} (hij : i ≤ j) :
    blockSide q i ∣ blockSide q j :=
  mul_dvd_mul_left q (pow_dvd_pow 4 hij)

lemma blockSide_dvd_of_top {q L j k : ℕ} (hjk : j ≤ k) (hL : q * 4 ^ k ∣ L) :
    blockSide q j ∣ L :=
  (blockSide_dvd_of_le q hjk).trans hL

lemma width_blockSide (d : Dim) (J : ℝ) (q j : ℕ) :
    width d J (blockSide q j) = Scale.length (width d J q) j := by
  unfold width blockSide Scale.length
  push_cast
  ring

section Aligned

variable {d : Dim} {L : ℕ} [NeZero L]

lemma pos_of_dvd_L {Q : ℕ} (hL : Q ∣ L) : 0 < Q := by
  rcases Nat.eq_zero_or_pos Q with rfl | hpos
  · exact (NeZero.ne L (zero_dvd_iff.mp hL)).elim
  · exact hpos

lemma corner_val_add_le {Q : ℕ} (hL : Q ∣ L) {b : Sites d L}
    (hb : b ∈ corners d L Q) (c : Fin d.toNat) :
    (b c).val + Q ≤ L := by
  have hQ : 0 < Q := pos_of_dvd_L hL
  obtain ⟨m, hm⟩ := hL
  obtain ⟨n, hn⟩ := (Finset.mem_filter.mp hb).2 c
  have hlt : Q * n < Q * m := by rw [← hn, ← hm]; exact ZMod.val_lt (b c)
  have hnm : n + 1 ≤ m := Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left hlt)
  calc (b c).val + Q = Q * (n + 1) := by rw [hn, mul_add, mul_one]
    _ ≤ Q * m := Nat.mul_le_mul_left Q hnm
    _ = L := hm.symm

/-- When `Q ∣ L` and `b` is a `Q`-corner, `cube Q b` is an interval in `[0, L)`
without periodic wrap-around. -/
lemma mem_cube_of_corner {Q : ℕ} (hL : Q ∣ L) {b : Sites d L}
    (hb : b ∈ corners d L Q) (y : Sites d L) :
    y ∈ cube Q b ↔ ∀ c, (b c).val ≤ (y c).val ∧ (y c).val < (b c).val + Q := by
  rw [cube, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  refine forall_congr' fun c => ?_
  have hbL : (b c).val + Q ≤ L := corner_val_add_le hL hb c
  have hyL : (y c).val < L := ZMod.val_lt (y c)
  by_cases hle : (b c).val ≤ (y c).val
  · have hsub : y c - b c = (((y c).val - (b c).val : ℕ) : ZMod L) := by
      rw [sub_eq_iff_eq_add]
      symm
      calc (((y c).val - (b c).val : ℕ) : ZMod L) + b c
          = (((y c).val - (b c).val : ℕ) : ZMod L) + (((b c).val : ℕ) : ZMod L) := by
            rw [ZMod.natCast_zmod_val]
        _ = (((y c).val - (b c).val + (b c).val : ℕ) : ZMod L) := (Nat.cast_add _ _).symm
        _ = y c := by rw [Nat.sub_add_cancel hle, ZMod.natCast_zmod_val]
    have hval : (y c - b c).val = (y c).val - (b c).val := by
      rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    omega
  · have hsub : y c - b c = (((L + (y c).val - (b c).val : ℕ)) : ZMod L) := by
      rw [sub_eq_iff_eq_add]
      symm
      calc (((L + (y c).val - (b c).val : ℕ)) : ZMod L) + b c
          = (((L + (y c).val - (b c).val : ℕ)) : ZMod L) + (((b c).val : ℕ) : ZMod L) := by
            rw [ZMod.natCast_zmod_val]
        _ = (((L + (y c).val - (b c).val + (b c).val : ℕ)) : ZMod L) := (Nat.cast_add _ _).symm
        _ = y c := by
            rw [Nat.sub_add_cancel (by omega), Nat.cast_add, ZMod.natCast_self, zero_add,
              ZMod.natCast_zmod_val]
    have hval : (y c - b c).val = L + (y c).val - (b c).val := by
      rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    omega

/-- The unique `Q`-corner whose `Q`-cube contains `x`. -/
def cornerOf (d : Dim) (L Q : ℕ) [NeZero L] (x : Sites d L) : Sites d L :=
  fun c => (((x c).val / Q * Q : ℕ) : ZMod L)

lemma cornerOf_val {Q : ℕ} (x : Sites d L) (c : Fin d.toNat) :
    (cornerOf d L Q x c).val = (x c).val / Q * Q := by
  unfold cornerOf
  have hle : (x c).val / Q * Q < L :=
    (Nat.div_mul_le_self (x c).val Q).trans_lt (ZMod.val_lt (x c))
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hle]

lemma cornerOf_mem_corners (Q : ℕ) (x : Sites d L) :
    cornerOf d L Q x ∈ corners d L Q := by
  rw [corners, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun c => ?_⟩
  rw [cornerOf_val]
  exact dvd_mul_left Q _

lemma mem_cube_cornerOf {Q : ℕ} (hL : Q ∣ L) (x : Sites d L) :
    x ∈ cube Q (cornerOf d L Q x) := by
  have hQ : 0 < Q := pos_of_dvd_L hL
  rw [mem_cube_of_corner hL (cornerOf_mem_corners Q x)]
  intro c
  rw [cornerOf_val]
  refine ⟨Nat.div_mul_le_self _ _, ?_⟩
  have hmod := Nat.div_add_mod (x c).val Q
  have hlt := Nat.mod_lt (x c).val hQ
  nlinarith

lemma cornerOf_eq_iff {Q : ℕ} (hL : Q ∣ L) (x : Sites d L) {b : Sites d L}
    (hb : b ∈ corners d L Q) :
    cornerOf d L Q x = b ↔ x ∈ cube Q b := by
  have hQ : 0 < Q := pos_of_dvd_L hL
  constructor
  · rintro rfl
    exact mem_cube_cornerOf hL x
  · intro hx
    rw [mem_cube_of_corner hL hb] at hx
    funext c
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hb).2 c
    have hc := hx c
    have hdiv : (x c).val / Q = k := by
      apply Nat.div_eq_of_lt_le
      · rw [mul_comm]; exact hk ▸ hc.1
      · rw [add_mul, one_mul, mul_comm k Q]; exact hk ▸ hc.2
    apply ZMod.val_injective L
    rw [cornerOf_val, hdiv, hk, mul_comm]

lemma cornerOf_self {Q : ℕ} (hL : Q ∣ L) {b : Sites d L} (hb : b ∈ corners d L Q) :
    cornerOf d L Q b = b := by
  rw [cornerOf_eq_iff hL b hb, mem_cube_of_corner hL hb]
  have hQ : 0 < Q := pos_of_dvd_L hL
  exact fun c => ⟨le_rfl, by omega⟩

lemma cornerOf_idem {Q₁ Q₂ : ℕ} (h12 : Q₁ ∣ Q₂) (h2L : Q₂ ∣ L) (x : Sites d L) :
    cornerOf d L Q₂ (cornerOf d L Q₁ x) = cornerOf d L Q₂ x := by
  rw [cornerOf_eq_iff h2L _ (cornerOf_mem_corners Q₂ x),
    mem_cube_of_corner h2L (cornerOf_mem_corners Q₂ x)]
  have hQ₁ : 0 < Q₁ := pos_of_dvd_L (h12.trans h2L)
  intro c
  rw [cornerOf_val, cornerOf_val]
  obtain ⟨m, rfl⟩ := h12
  have hlo : (x c).val / (Q₁ * m) * (Q₁ * m) ≤ (x c).val := Nat.div_mul_le_self _ _
  have hdiv : (x c).val / (Q₁ * m) * m ≤ (x c).val / Q₁ := by
    rw [Nat.le_div_iff_mul_le hQ₁]
    calc (x c).val / (Q₁ * m) * m * Q₁
        = (x c).val / (Q₁ * m) * (Q₁ * m) := by ring
      _ ≤ (x c).val := hlo
  refine ⟨by calc (x c).val / (Q₁ * m) * (Q₁ * m)
        = (x c).val / (Q₁ * m) * m * Q₁ := by ring
      _ ≤ (x c).val / Q₁ * Q₁ := Nat.mul_le_mul_right Q₁ hdiv, ?_⟩
  have hmod := Nat.div_add_mod (x c).val (Q₁ * m)
  have hlt := Nat.mod_lt (x c).val (pos_of_dvd_L h2L)
  exact (Nat.div_mul_le_self (x c).val Q₁).trans_lt (by nlinarith)

/-- All `Q₁`-corners contained in the `Q₂`-cube at `b`. -/
def subCorners (d : Dim) (L Q₁ Q₂ : ℕ) [NeZero L] (b : Sites d L) : Finset (Sites d L) :=
  (corners d L Q₁).filter fun a => a ∈ cube Q₂ b

lemma subCorners_subset {Q₁ Q₂ : ℕ} (b : Sites d L) :
    subCorners d L Q₁ Q₂ b ⊆ corners d L Q₁ :=
  Finset.filter_subset _ _

lemma mem_subCorners_iff {Q₁ Q₂ : ℕ} (h2L : Q₂ ∣ L) {a b : Sites d L}
    (hb : b ∈ corners d L Q₂) :
    a ∈ subCorners d L Q₁ Q₂ b ↔ a ∈ corners d L Q₁ ∧ cornerOf d L Q₂ a = b := by
  rw [subCorners, Finset.mem_filter, cornerOf_eq_iff h2L a hb]

lemma subCorners_self {Q : ℕ} (hL : Q ∣ L) {b : Sites d L} (hb : b ∈ corners d L Q) :
    subCorners d L Q Q b = {b} := by
  ext a
  rw [mem_subCorners_iff hL hb, Finset.mem_singleton]
  constructor
  · rintro ⟨ha, h⟩
    rw [← h, cornerOf_self hL ha]
  · rintro rfl
    exact ⟨hb, cornerOf_self hL hb⟩

lemma subCorners_disjoint {Q₁ Q₂ : ℕ} (h2L : Q₂ ∣ L) :
    (corners d L Q₂ : Set (Sites d L)).PairwiseDisjoint (subCorners d L Q₁ Q₂) := by
  intro b₁ hb₁ b₂ hb₂ hne
  refine Finset.disjoint_left.mpr fun a ha₁ ha₂ => ?_
  rw [mem_subCorners_iff h2L hb₁] at ha₁
  rw [mem_subCorners_iff h2L hb₂] at ha₂
  exact hne (ha₁.2.symm.trans ha₂.2)

lemma subCorners_disjoint_on {Q₁ Q₂ : ℕ} (h2L : Q₂ ∣ L) {S : Finset (Sites d L)}
    (hS : S ⊆ corners d L Q₂) :
    (S : Set (Sites d L)).PairwiseDisjoint (subCorners d L Q₁ Q₂) :=
  (subCorners_disjoint h2L).subset hS

lemma biUnion_subCorners {Q₁ Q₂ : ℕ} (h2L : Q₂ ∣ L) :
    (corners d L Q₂).biUnion (subCorners d L Q₁ Q₂) = corners d L Q₁ := by
  ext a
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨b, _, ha⟩
    exact (Finset.mem_filter.mp ha).1
  · intro ha
    exact ⟨cornerOf d L Q₂ a, cornerOf_mem_corners Q₂ a,
      (mem_subCorners_iff h2L (cornerOf_mem_corners Q₂ a)).mpr ⟨ha, rfl⟩⟩

lemma biUnion_subCorners_trans {Q₁ Q₂ Q₃ : ℕ} (h23 : Q₂ ∣ Q₃) (h3L : Q₃ ∣ L)
    {b₃ : Sites d L} (hb₃ : b₃ ∈ corners d L Q₃) :
    (subCorners d L Q₂ Q₃ b₃).biUnion (subCorners d L Q₁ Q₂) = subCorners d L Q₁ Q₃ b₃ := by
  have h2L : Q₂ ∣ L := h23.trans h3L
  ext a
  rw [Finset.mem_biUnion, mem_subCorners_iff h3L hb₃]
  constructor
  · rintro ⟨b₂, hb₂, ha⟩
    have hb₂' := (mem_subCorners_iff h3L hb₃).mp hb₂
    have ha' := (mem_subCorners_iff h2L hb₂'.1).mp ha
    exact ⟨ha'.1, by rw [← hb₂'.2, ← ha'.2, cornerOf_idem h23 h3L a]⟩
  · rintro ⟨ha, hca⟩
    let b₂ := cornerOf d L Q₂ a
    have hb₂ : b₂ ∈ corners d L Q₂ := cornerOf_mem_corners Q₂ a
    refine ⟨b₂, (mem_subCorners_iff h3L hb₃).mpr ⟨hb₂, ?_⟩,
      (mem_subCorners_iff h2L hb₂).mpr ⟨ha, rfl⟩⟩
    rw [cornerOf_idem h23 h3L a, hca]

lemma card_subCorners {Q₁ Q₂ : ℕ} (h12 : Q₁ ∣ Q₂) (h2L : Q₂ ∣ L)
    {b : Sites d L} (hb : b ∈ corners d L Q₂) :
    (subCorners d L Q₁ Q₂ b).card = (Q₂ / Q₁) ^ d.toNat := by
  have hQ₁ : 0 < Q₁ := pos_of_dvd_L (h12.trans h2L)
  let m := Q₂ / Q₁
  have hmQ : m * Q₁ = Q₂ := Nat.div_mul_cancel h12
  let S : Finset (Fin d.toNat → ℕ) := Fintype.piFinset fun _ => Finset.range m
  let g : (Fin d.toNat → ℕ) → Sites d L :=
    fun v c => (((b c).val + v c * Q₁ : ℕ) : ZMod L)
  have hgval : ∀ v ∈ S, ∀ c, (g v c).val = (b c).val + v c * Q₁ := by
    intro v hv c
    have hvc : v c < m := Finset.mem_range.mp (Fintype.mem_piFinset.mp hv c)
    have hlt : (b c).val + v c * Q₁ < L := by
      have h1 : v c * Q₁ < Q₂ := by
        rw [← hmQ]
        exact Nat.mul_lt_mul_of_pos_right hvc hQ₁
      have h2 := corner_val_add_le h2L hb c
      omega
    dsimp only [g]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hcardS : S.card = m ^ d.toNat := by
    simp [S]
  rw [← hcardS]
  symm
  refine Finset.card_bij (fun v _ => g v) ?_ ?_ ?_
  · intro v hv
    rw [subCorners, Finset.mem_filter, mem_cube_of_corner h2L hb]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_⟩, fun c => ?_⟩
    · rw [hgval v hv c]
      exact dvd_add (h12.trans ((Finset.mem_filter.mp hb).2 c)) (dvd_mul_left Q₁ _)
    · rw [hgval v hv c]
      have hvc : v c < m := Finset.mem_range.mp (Fintype.mem_piFinset.mp hv c)
      have h1 : v c * Q₁ < Q₂ := by
        rw [← hmQ]
        exact Nat.mul_lt_mul_of_pos_right hvc hQ₁
      omega
  · intro v₁ hv₁ v₂ hv₂ heq
    funext c
    have hval := congrArg (fun x : Sites d L => (x c).val) heq
    rw [hgval v₁ hv₁ c, hgval v₂ hv₂ c] at hval
    exact Nat.eq_of_mul_eq_mul_right hQ₁ (Nat.add_left_cancel hval)
  · intro a ha
    rw [subCorners, Finset.mem_filter, mem_cube_of_corner h2L hb] at ha
    let v : Fin d.toNat → ℕ := fun c => ((a c).val - (b c).val) / Q₁
    have hvmul : ∀ c, v c * Q₁ = (a c).val - (b c).val := by
      intro c
      exact Nat.div_mul_cancel (Nat.dvd_sub ((Finset.mem_filter.mp ha.1).2 c)
        (h12.trans ((Finset.mem_filter.mp hb).2 c)))
    have hvS : v ∈ S := by
      rw [Fintype.mem_piFinset]
      intro c
      rw [Finset.mem_range]
      have hlt : v c * Q₁ < m * Q₁ := by
        rw [hvmul c, hmQ]
        have hc := ha.2 c
        omega
      exact (Nat.mul_lt_mul_right hQ₁).mp hlt
    refine ⟨v, hvS, ?_⟩
    funext c
    apply ZMod.val_injective L
    rw [hgval v hvS c, hvmul c, Nat.add_sub_cancel' (ha.2 c).1]

lemma card_block_corners {Q : ℕ} (hL : Q ∣ L) :
    (corners d L Q).card = (L / Q) ^ d.toNat := by
  have hz : (0 : Sites d L) ∈ corners d L L := by
    rw [corners, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun _ => by simp⟩
  have hsub : subCorners d L Q L 0 = corners d L Q := by
    ext a
    simp only [subCorners, Finset.mem_filter, cube, Pi.zero_apply, sub_zero,
      ZMod.val_lt, implies_true, Finset.mem_univ, and_self, and_true]
  rw [← hsub]
  exact card_subCorners hL (dvd_refl L) hz

/-- Base cube corners inside a block `b` of level `j`. -/
def baseCubes (d : Dim) (L q j : ℕ) [NeZero L] (b : Sites d L) : Finset (Sites d L) :=
  subCorners d L q (blockSide q j) b

/-- Level-`j` child block corners inside a level-`(j+1)` block `b'`. -/
def childBlocks (d : Dim) (L q j : ℕ) [NeZero L] (b' : Sites d L) : Finset (Sites d L) :=
  subCorners d L (blockSide q j) (blockSide q (j + 1)) b'

/-- Level-`j` blocks whose closures meet block `b` (including `b` itself). -/
def neighborBlocks (d : Dim) (L q j : ℕ) [NeZero L] (b : Sites d L) : Finset (Sites d L) :=
  (corners d L (blockSide q j)).filter fun b' => torusMaxDist b' b ≤ blockSide q j

/-- Base cube corners in the `3B` neighborhood of a level-`j` block `b`. -/
def cubes3 (d : Dim) (L q j : ℕ) [NeZero L] (b : Sites d L) : Finset (Sites d L) :=
  (neighborBlocks d L q j b).biUnion (baseCubes d L q j)

lemma baseCubes_subset {q j : ℕ} (b : Sites d L) :
    baseCubes d L q j b ⊆ corners d L q :=
  subCorners_subset b

lemma cubes3_subset {q j : ℕ} (b : Sites d L) :
    cubes3 d L q j b ⊆ corners d L q := by
  intro a ha
  rcases Finset.mem_biUnion.mp ha with ⟨b', _, ha'⟩
  exact baseCubes_subset b' ha'

lemma childBlocks_subset {q j : ℕ} (b' : Sites d L) :
    childBlocks d L q j b' ⊆ corners d L (blockSide q j) :=
  subCorners_subset b'

lemma baseCubes_zero {q : ℕ} (hL : q ∣ L) {a : Sites d L} (ha : a ∈ corners d L q) :
    baseCubes d L q 0 a = {a} := by
  simpa [baseCubes] using subCorners_self hL ha

lemma biUnion_childBlocks_baseCubes {q j : ℕ} (hL : blockSide q (j + 1) ∣ L)
    {b' : Sites d L} (hb' : b' ∈ corners d L (blockSide q (j + 1))) :
    (childBlocks d L q j b').biUnion (baseCubes d L q j) = baseCubes d L q (j + 1) b' :=
  biUnion_subCorners_trans (blockSide_dvd_of_le q (Nat.le_succ j)) hL hb'

lemma card_baseCubes {q j : ℕ} (hL : blockSide q j ∣ L) {b : Sites d L}
    (hb : b ∈ corners d L (blockSide q j)) :
    (baseCubes d L q j b).card = (4 ^ j) ^ d.toNat := by
  have hq : 0 < q := pos_of_dvd_L ((dvd_blockSide q j).trans hL)
  rw [baseCubes, card_subCorners (dvd_blockSide q j) hL hb]
  unfold blockSide
  rw [Nat.mul_div_cancel_left _ hq]

lemma card_childBlocks {q j : ℕ} (hL : blockSide q (j + 1) ∣ L) {b' : Sites d L}
    (hb' : b' ∈ corners d L (blockSide q (j + 1))) :
    (childBlocks d L q j b').card = 4 ^ d.toNat := by
  have hQj : 0 < blockSide q j := pos_of_dvd_L ((blockSide_dvd_of_le q (Nat.le_succ j)).trans hL)
  rw [childBlocks, card_subCorners (blockSide_dvd_of_le q (Nat.le_succ j)) hL hb',
    blockSide_succ, Nat.mul_div_cancel_left _ hQj]

lemma torusMaxDist_comm (x y : Sites d L) : torusMaxDist x y = torusMaxDist y x := by
  unfold torusMaxDist
  refine Finset.sup_congr rfl fun c _ => ?_
  by_cases h : x c = y c
  · simp [h]
  · have hne : x c - y c ≠ 0 := sub_ne_zero.mpr h
    let _ : NeZero (x c - y c) := ⟨hne⟩
    have hneg : y c - x c = -(x c - y c) := by abel
    rw [hneg, ZMod.val_neg_of_ne_zero, Nat.sub_sub_self (ZMod.val_lt _).le, min_comm]

lemma self_mem_neighborBlocks {q j : ℕ} {b : Sites d L}
    (hb : b ∈ corners d L (blockSide q j)) :
    b ∈ neighborBlocks d L q j b := by
  rw [neighborBlocks, Finset.mem_filter]
  refine ⟨hb, ?_⟩
  unfold torusMaxDist
  apply Finset.sup_le
  intro _ _
  simp

lemma baseCubes_subset_cubes3 {q j : ℕ} {b : Sites d L}
    (hb : b ∈ corners d L (blockSide q j)) :
    baseCubes d L q j b ⊆ cubes3 d L q j b :=
  Finset.subset_biUnion_of_mem (baseCubes d L q j) (self_mem_neighborBlocks hb)

lemma sub_baseCubes_subset_cubes3 {q j : ℕ} {b b'' : Sites d L}
    (hb'' : b'' ∈ neighborBlocks d L q j b) :
    baseCubes d L q j b'' ⊆ cubes3 d L q j b :=
  Finset.subset_biUnion_of_mem (baseCubes d L q j) hb''

lemma mem_neighborBlocks_comm {q j : ℕ} {b₁ b₂ : Sites d L}
    (hb₁ : b₁ ∈ corners d L (blockSide q j)) (hb₂ : b₂ ∈ corners d L (blockSide q j)) :
    b₁ ∈ neighborBlocks d L q j b₂ ↔ b₂ ∈ neighborBlocks d L q j b₁ := by
  simp only [neighborBlocks, Finset.mem_filter, hb₁, hb₂, true_and, torusMaxDist_comm]

lemma card_neighborBlocks_le {q j : ℕ} (hL : blockSide q j ∣ L) {b : Sites d L}
    (hb : b ∈ corners d L (blockSide q j)) :
    (neighborBlocks d L q j b).card ≤ 3 ^ d.toNat := by
  have hQ : 0 < blockSide q j := pos_of_dvd_L hL
  have hsub : neighborBlocks d L q j b ⊆ neighborhood d (blockSide q j) 1 b := by
    intro b' hb'
    obtain ⟨hb'c, hdist⟩ := Finset.mem_filter.mp hb'
    obtain ⟨v, hv, rfl⟩ := near_offset (r := 1) hQ hL hb'c hb (by simpa [near] using hdist)
    exact Finset.mem_image.mpr ⟨v, Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_Icc.mpr (hv i), rfl⟩
  exact (Finset.card_le_card hsub).trans
    (by simpa using neighborhood_card (q := blockSide q j) (r := 1) b)

lemma mem_cubes3_iff {q j : ℕ} (hL : blockSide q j ∣ L) {a b : Sites d L}
    (hb : b ∈ corners d L (blockSide q j)) :
    a ∈ cubes3 d L q j b ↔
      a ∈ corners d L q ∧ b ∈ neighborBlocks d L q j (cornerOf d L (blockSide q j) a) := by
  rw [cubes3, Finset.mem_biUnion]
  constructor
  · rintro ⟨b', hb', ha⟩
    have hb'c : b' ∈ corners d L (blockSide q j) := (Finset.mem_filter.mp hb').1
    obtain ⟨haq, rfl⟩ := (mem_subCorners_iff hL hb'c).mp ha
    exact ⟨haq, (mem_neighborBlocks_comm hb'c hb).mp hb'⟩
  · rintro ⟨haq, hb'⟩
    let b' := cornerOf d L (blockSide q j) a
    have hb'c : b' ∈ corners d L (blockSide q j) := cornerOf_mem_corners _ a
    exact ⟨b', (mem_neighborBlocks_comm hb hb'c).mp hb',
      (mem_subCorners_iff hL hb'c).mpr ⟨haq, rfl⟩⟩

end Aligned

namespace Grid

variable {d : Dim} {L q : ℕ} [NeZero L] (D : Grid d L q)

/-- Block cutoff function `χ_B` at level `j`, defined by `χ_B^2 = ∑_{Q ⊂ B} χ_Q^2`. -/
def blockChi (j : ℕ) (b x : Sites d L) : ℝ :=
  Real.sqrt (∑ a ∈ baseCubes d L q j b, D.χ a x ^ 2)

/-- Smoothed occupancy fraction `u_B` of a level-`j` block `b`. -/
def blockOcc (J : ℝ) (j : ℕ) (b : Sites d L) (X : Finset (Sites d L)) : ℝ :=
  blockCount (D.blockChi j b) X /
    (rhoStarConst d * width d J (blockSide q j) ^ d.toNat)

/-- Local contour payment restricted to base cubes in `A`. -/
def payOn (J : ℝ) (u : Sites d L → Kind) (X : Finset (Sites d L))
    (A : Finset (Sites d L)) : ℝ :=
  (∑ a ∈ A, if (u a).mixed then 1 + D.occ J a X else 0) +
  (∑ a ∈ A, ∑ z ∈ A, if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q
    then (1 : ℝ) else 0) +
  ((A.filter fun a => u a = .occupied).card : ℝ) / width d J q ^ d.toNat

lemma blockChi_sq (j : ℕ) (b x : Sites d L) :
    D.blockChi j b x ^ 2 = ∑ a ∈ baseCubes d L q j b, D.χ a x ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma blockChi_range (j : ℕ) (b x : Sites d L) :
    D.blockChi j b x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  rw [← Real.sqrt_one]
  apply Real.sqrt_le_sqrt
  calc ∑ a ∈ baseCubes d L q j b, D.χ a x ^ 2
      ≤ ∑ a ∈ corners d L q, D.χ a x ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (baseCubes_subset b) fun _ _ _ => sq_nonneg _
    _ = 1 := D.partition x

lemma blockChi_zero {a : Sites d L} (ha : a ∈ corners d L q) :
    D.blockChi 0 a = D.χ a := by
  funext x
  unfold blockChi
  rw [baseCubes_zero D.divides ha, Finset.sum_singleton,
    Real.sqrt_sq (D.range a ha x).1]

lemma blockCount_blockChi (j : ℕ) (b : Sites d L) (X : Finset (Sites d L)) :
    blockCount (D.blockChi j b) X =
      ∑ a ∈ baseCubes d L q j b, blockCount (D.χ a) X := by
  unfold blockCount
  simp_rw [D.blockChi_sq]
  exact Finset.sum_comm

lemma blockOcc_zero (J : ℝ) {a : Sites d L} (ha : a ∈ corners d L q)
    (X : Finset (Sites d L)) :
    D.blockOcc J 0 a X = D.occ J a X := by
  simp [blockOcc, occ, D.blockChi_zero ha]

lemma blockOcc_nonneg {J : ℝ} (hJ : 0 < J) (j : ℕ) (b : Sites d L)
    (X : Finset (Sites d L)) :
    0 ≤ D.blockOcc J j b X := by
  have hρ := Sec1.rhoStarConst_pos d
  have hr := polaronR_pos d (show 0 < 4 / J by positivity)
  have hQ : 0 < blockSide q j := blockSide_pos D.positive j
  have hn : 0 ≤ blockCount (D.blockChi j b) X :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold blockOcc width
  positivity

lemma sum_occ_baseCubes {J : ℝ} (hJ : 0 < J) (j : ℕ) (b : Sites d L)
    (X : Finset (Sites d L)) :
    ∑ a ∈ baseCubes d L q j b, D.occ J a X =
      ((4 ^ j) ^ d.toNat : ℝ) * D.blockOcc J j b X := by
  have hρ := (Sec1.rhoStarConst_pos d).ne'
  have hr := (polaronR_pos d (show 0 < 4 / J by positivity)).ne'
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr D.positive.ne'
  unfold occ blockOcc
  rw [← Finset.sum_div, D.blockCount_blockChi, width_blockSide]
  unfold Scale.length width
  have hw : (q : ℝ) / polaronR d (4 / J) ≠ 0 := div_ne_zero hq hr
  field_simp
  ring

lemma sum_blockCount_top {k : ℕ} (hL : blockSide q k ∣ L) (X : Finset (Sites d L)) :
    ∑ b ∈ corners d L (blockSide q k), blockCount (D.blockChi k b) X = (X.card : ℝ) := by
  simp_rw [D.blockCount_blockChi, baseCubes]
  rw [← Finset.sum_biUnion (subCorners_disjoint hL), biUnion_subCorners hL]
  unfold blockCount
  rw [Finset.sum_comm]
  calc ∑ x ∈ X, ∑ a ∈ corners d L q, D.χ a x ^ 2
      = ∑ _x ∈ X, (1 : ℝ) := Finset.sum_congr rfl fun x _ => D.partition x
    _ = (X.card : ℝ) := by simp

lemma sum_blockOcc_top {J : ℝ} (hJ : 0 < J) {k : ℕ} (hL : blockSide q k ∣ L)
    (X : Finset (Sites d L)) :
    ∑ b ∈ corners d L (blockSide q k), D.blockOcc J k b X =
      ((corners d L (blockSide q k)).card : ℝ) *
        ((X.card : ℝ) / (rhoStarConst d * J ^ densExp d * (torusSites d L : ℝ))) := by
  have hρ := (Sec1.rhoStarConst_pos d).ne'
  have hr_pos := polaronR_pos d (show 0 < 4 / J by positivity)
  have hQ : 0 < blockSide q k := pos_of_dvd_L hL
  unfold blockOcc
  rw [← Finset.sum_div, D.sum_blockCount_top hL, card_block_corners hL]
  have hmul : ((L / blockSide q k : ℕ) : ℝ) * (blockSide q k : ℝ) = (L : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hL
  have hvol : J ^ densExp d * (torusSites d L : ℝ) =
      ((L : ℝ) / polaronR d (4 / J)) ^ d.toNat := by
    rw [← length_vol d hJ]
    have hd : d.toReal = (d.toNat : ℝ) := by cases d <;> rfl
    rw [hd, Real.rpow_neg hr_pos.le, Real.rpow_natCast]
    unfold torusSites
    rw [div_pow, Nat.cast_pow]
    ring
  rw [mul_assoc (rhoStarConst d), hvol]
  unfold width
  push_cast
  have hpow : ((L / blockSide q k : ℕ) : ℝ) ^ d.toNat *
      ((blockSide q k : ℝ) / polaronR d (4 / J)) ^ d.toNat =
      ((L : ℝ) / polaronR d (4 / J)) ^ d.toNat := by
    rw [← mul_pow, mul_div_assoc', hmul]
  have hden : ((L : ℝ) / polaronR d (4 / J)) ^ d.toNat ≠ 0 := by
    have : 0 < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
    positivity
  have hQne : ((blockSide q k : ℝ) / polaronR d (4 / J)) ^ d.toNat ≠ 0 := by positivity
  rw [div_eq_iff (mul_ne_zero hρ hQne)]
  calc (X.card : ℝ)
      = (X.card : ℝ) / (rhoStarConst d * ((L : ℝ) / polaronR d (4 / J)) ^ d.toNat) *
          (rhoStarConst d * ((L : ℝ) / polaronR d (4 / J)) ^ d.toNat) := by
        rw [div_mul_cancel₀ _ (mul_ne_zero hρ hden)]
    _ = ((L / blockSide q k : ℕ) : ℝ) ^ d.toNat *
          ((X.card : ℝ) / (rhoStarConst d * ((L : ℝ) / polaronR d (4 / J)) ^ d.toNat)) *
          (rhoStarConst d * ((blockSide q k : ℝ) / polaronR d (4 / J)) ^ d.toNat) := by
        rw [← hpow]; ring

@[simp] lemma payOn_corners (J : ℝ) (u : Sites d L → Kind) (X : Finset (Sites d L)) :
    D.payOn J u X (corners d L q) = D.pay J u X := rfl

lemma payOn_nonneg {J : ℝ} (hJ : 0 < J) (u : Sites d L → Kind)
    (X A : Finset (Sites d L)) :
    0 ≤ D.payOn J u X A := by
  have hr := polaronR_pos d (show 0 < 4 / J by positivity)
  have hρ := Sec1.rhoStarConst_pos d
  have hocc (a : Sites d L) : 0 ≤ D.occ J a X := by
    have hn : 0 ≤ blockCount (D.χ a) X := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold occ width; positivity
  unfold payOn
  refine add_nonneg (add_nonneg (Finset.sum_nonneg fun a _ => ?_)
    (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun z _ => ?_)) ?_
  · split <;> [exact add_nonneg zero_le_one (hocc a); exact le_rfl]
  · split <;> norm_num
  · unfold width; positivity

lemma payOn_mono {J : ℝ} (hJ : 0 < J) (u : Sites d L → Kind)
    (X : Finset (Sites d L)) {A₁ A₂ : Finset (Sites d L)} (hsub : A₁ ⊆ A₂) :
    D.payOn J u X A₁ ≤ D.payOn J u X A₂ := by
  have hr := polaronR_pos d (show 0 < 4 / J by positivity)
  have hρ := Sec1.rhoStarConst_pos d
  have hocc (a : Sites d L) : 0 ≤ D.occ J a X := by
    have hn : 0 ≤ blockCount (D.χ a) X := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold occ width; positivity
  unfold payOn
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => ?_
    split <;> [exact add_nonneg zero_le_one (hocc a); exact le_rfl]
  · refine (Finset.sum_le_sum fun a _ =>
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => by split <;> norm_num).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ =>
      Finset.sum_nonneg fun z _ => by split <;> norm_num
  · apply div_le_div_of_nonneg_right _ (by unfold width; positivity)
    exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hsub))

lemma sum_payOn_disjoint {J : ℝ} (hJ : 0 < J) (u : Sites d L → Kind)
    (X : Finset (Sites d L)) {ι : Type*} (I : Finset ι) (A : ι → Finset (Sites d L))
    (B : Finset (Sites d L)) (hd : (I : Set ι).PairwiseDisjoint A)
    (hsub : ∀ i ∈ I, A i ⊆ B) :
    ∑ i ∈ I, D.payOn J u X (A i) ≤ D.payOn J u X B := by
  have hr := polaronR_pos d (show 0 < 4 / J by positivity)
  have hρ := Sec1.rhoStarConst_pos d
  have hocc (a : Sites d L) : 0 ≤ D.occ J a X := by
    have hn : 0 ≤ blockCount (D.χ a) X := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold occ width; positivity
  have hbi : I.biUnion A ⊆ B := Finset.biUnion_subset.mpr hsub
  unfold payOn
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [← Finset.sum_biUnion hd]
    refine Finset.sum_le_sum_of_subset_of_nonneg hbi fun a _ _ => ?_
    split <;> [exact add_nonneg zero_le_one (hocc a); exact le_rfl]
  · calc ∑ i ∈ I, ∑ a ∈ A i, ∑ z ∈ A i,
          (if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q then (1 : ℝ) else 0)
        ≤ ∑ i ∈ I, ∑ a ∈ A i, ∑ z ∈ B,
          (if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun a _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (hsub i hi) fun _ _ _ => by split <;> norm_num
      _ = ∑ a ∈ I.biUnion A, ∑ z ∈ B,
          (if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q then (1 : ℝ) else 0) := by
          rw [Finset.sum_biUnion hd]
      _ ≤ ∑ a ∈ B, ∑ z ∈ B,
          (if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q then (1 : ℝ) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hbi fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => by split <;> norm_num
  · rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (by unfold width; positivity)
    rw [← Nat.cast_sum]
    apply Nat.cast_le.mpr
    have hdisj : (I : Set ι).PairwiseDisjoint (fun i => (A i).filter fun a => u a = .occupied) :=
      fun i hi j hj hne => (hd hi hj hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.card_biUnion hdisj]
    refine Finset.card_le_card fun a ha => ?_
    rcases Finset.mem_biUnion.mp ha with ⟨i, hi, hai⟩
    rw [Finset.mem_filter] at hai ⊢
    exact ⟨hsub i hi hai.1, hai.2⟩

lemma sum_payOn_cubes3 {J : ℝ} (hJ : 0 < J) {j : ℕ} (hL : blockSide q j ∣ L)
    (u : Sites d L → Kind) (X : Finset (Sites d L)) :
    ∑ b ∈ corners d L (blockSide q j), D.payOn J u X (cubes3 d L q j b) ≤
      (3 ^ d.toNat : ℝ) * D.pay J u X := by
  have hr := polaronR_pos d (show 0 < 4 / J by positivity)
  have hρ := Sec1.rhoStarConst_pos d
  have hocc (a : Sites d L) : 0 ≤ D.occ J a X := by
    have hn : 0 ≤ blockCount (D.χ a) X := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold occ width; positivity
  let Bset := corners d L (blockSide q j)
  let Q := corners d L q
  have hov (g : Sites d L → ℝ) (hg : ∀ a ∈ Q, 0 ≤ g a) :
      ∑ b ∈ Bset, ∑ a ∈ cubes3 d L q j b, g a ≤ (3 ^ d.toNat : ℝ) * ∑ a ∈ Q, g a := by
    calc ∑ b ∈ Bset, ∑ a ∈ cubes3 d L q j b, g a
        = ∑ b ∈ Bset, ∑ a ∈ Q, if a ∈ cubes3 d L q j b then g a else 0 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (cubes3_subset b)]
      _ = ∑ a ∈ Q, ∑ b ∈ Bset, if a ∈ cubes3 d L q j b then g a else 0 := Finset.sum_comm
      _ ≤ ∑ a ∈ Q, (3 ^ d.toNat : ℝ) * g a := by
          refine Finset.sum_le_sum fun a ha => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (hg a ha)
          have hsub : Bset.filter (fun b => a ∈ cubes3 d L q j b) ⊆
              neighborBlocks d L q j (cornerOf d L (blockSide q j) a) := by
            intro b hb
            obtain ⟨hbB, hab⟩ := Finset.mem_filter.mp hb
            exact ((mem_cubes3_iff hL hbB).mp hab).2
          exact_mod_cast (Finset.card_le_card hsub).trans
            (card_neighborBlocks_le hL (cornerOf_mem_corners _ a))
      _ = (3 ^ d.toNat : ℝ) * ∑ a ∈ Q, g a := by rw [← Finset.mul_sum]
  unfold payOn pay
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, mul_add]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact hov _ fun a _ => by split <;> [exact add_nonneg zero_le_one (hocc a); exact le_rfl]
  · calc ∑ b ∈ Bset, ∑ a ∈ cubes3 d L q j b, ∑ z ∈ cubes3 d L q j b,
          (if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q then (1 : ℝ) else 0)
        ≤ ∑ b ∈ Bset, ∑ a ∈ cubes3 d L q j b, ∑ z ∈ Q,
          (if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (cubes3_subset b) fun _ _ _ =>
              by split <;> norm_num
      _ ≤ (3 ^ d.toNat : ℝ) * ∑ a ∈ Q, ∑ z ∈ Q,
          (if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q then (1 : ℝ) else 0) :=
          hov _ fun a _ => Finset.sum_nonneg fun z _ => by split <;> norm_num
  · rw [← Finset.sum_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by unfold width; positivity)
    have hrew (S : Finset (Sites d L)) :
        ((S.filter fun a => u a = .occupied).card : ℝ) =
          ∑ a ∈ S, if u a = .occupied then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hrew]
    exact hov _ fun _ _ => by split <;> norm_num

end Grid

end WeakExchange
