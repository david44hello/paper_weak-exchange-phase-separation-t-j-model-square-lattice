-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CellBudgetOsc
public import WeakExchange.OneBody
public import WeakExchange.CellMask
public import WeakExchange.Neighbors
public import HubbardSurface.Sec7Palm
import Mathlib

/-!
# Cell partitions, torus neighborhoods, trace-norm diagonal bounds, and cube density

Connects periodic cell grids (`corners d L m`, `cube m c`) with base cubes (`Grid d L q`),
transfers the shift-oscillation lower bound (4.5) to `threeCube d L q a`, bounds the spatial
tail `(1 + dist(x, supp χ_Q) / R)^(-4d)` outside `threeCube d L q a`, and proves the finite-sum
cell-by-cell density comparison between `Tr(χ_Q Γ χ_Q) / (ρ_* s₁^d)` and `s₁^(-d) ∫ χ_Q^2 1_Ω`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators Matrix ComplexConjugate ComplexOrder Classical

/-! ### Torus cube neighborhoods and periodic cell partitions -/

/-- Union of all base cubes at cube-step distance at most `r` from corner `a`. -/
def nearCube (d : Dim) (L q r : ℕ) [NeZero L] (a : Sites d L) : Finset (Sites d L) :=
  (neighborhood d q r a).biUnion (cube q)

/-- `3Q`, the union of `Q` and its neighbors (`r = 1`). -/
def threeCube (d : Dim) (L q : ℕ) [NeZero L] (a : Sites d L) : Finset (Sites d L) :=
  nearCube d L q 1 a

/-- `5Q`, the union of cubes at distance at most `2` from `Q` (`r = 2`). -/
def fiveCube (d : Dim) (L q : ℕ) [NeZero L] (a : Sites d L) : Finset (Sites d L) :=
  nearCube d L q 2 a

lemma cube_card {D L : ℕ} [NeZero L] (m : ℕ) (hm : m ≤ L) (z : Site D L) :
    (cube m z).card = m ^ D := by
  have h1 : (cube m z).card = (Finset.univ : Finset (Fin D → Fin m)).card := by
    symm
    refine Finset.card_bij (fun (u : Fin D → Fin m) _ => fun j => z j + ((u j : ℕ) : ZMod L))
      (fun u _ => ?_) (fun u₁ _ u₂ _ h => ?_) (fun y hy => ?_)
    · rw [cube, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun j => ?_⟩
      simp only [add_sub_cancel_left]
      rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (u j).isLt hm)]
      exact (u j).isLt
    · funext j
      have hj : ((u₁ j : ℕ) : ZMod L) = ((u₂ j : ℕ) : ZMod L) :=
        add_left_cancel (congrFun h j)
      have hv := congrArg ZMod.val hj
      rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (u₁ j).isLt hm),
          ZMod.val_natCast_of_lt (lt_of_lt_of_le (u₂ j).isLt hm)] at hv
      exact Fin.ext hv
    · rw [cube, Finset.mem_filter] at hy
      refine ⟨fun j => ⟨(y j - z j).val, hy.2 j⟩, Finset.mem_univ _, ?_⟩
      funext j
      simp only [ZMod.natCast_zmod_val, add_sub_cancel]
  rw [h1, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

lemma mem_cube_self {D L : ℕ} [NeZero L] {q : ℕ} (hq : 0 < q) (a : Site D L) :
    a ∈ cube q a := by
  rw [cube, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, fun _ => by simp [hq]⟩

/-- Corner of the unique periodic cell of side `m` containing `x`. -/
def cellCorner {d : Dim} {L : ℕ} [NeZero L] (m : ℕ) (x : Sites d L) : Sites d L :=
  fun j => ((((x j).val / m) * m : ℕ) : ZMod L)

lemma cellCorner_mem {d : Dim} {L m : ℕ} [NeZero L] (x : Sites d L) :
    cellCorner m x ∈ corners d L m := by
  rw [corners, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun j => ?_⟩
  unfold cellCorner
  have hlt : ((x j).val / m) * m < L :=
    lt_of_le_of_lt (Nat.div_mul_le_self (x j).val m) (ZMod.val_lt (x j))
  rw [ZMod.val_natCast_of_lt hlt]
  exact dvd_mul_left m ((x j).val / m)

lemma mem_cube_iff_cellCorner {d : Dim} {L m : ℕ} [NeZero L] (hm : 0 < m) (hL : m ∣ L)
    {c : Sites d L} (hc : c ∈ corners d L m) (x : Sites d L) :
    x ∈ cube m c ↔ cellCorner m x = c := by
  constructor
  · intro hx
    funext j
    have hc_dvd : m ∣ (c j).val := (Finset.mem_filter.mp hc).2 j
    obtain ⟨k, hk⟩ := hc_dvd
    obtain ⟨K, hK⟩ := hL
    have hcj_lt : (c j).val < L := ZMod.val_lt (c j)
    have hkK : k + 1 ≤ K := by nlinarith
    let r := (x j - c j).val
    have hr_lt : r < m := (Finset.mem_filter.mp hx).2 j
    have hsum_lt : (c j).val + r < L := by nlinarith
    have hx_eq : x j = (((c j).val + r : ℕ) : ZMod L) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_sub_cancel]
    have hval : (x j).val = (c j).val + r := by
      rw [hx_eq, ZMod.val_natCast_of_lt hsum_lt]
    have hquot : (x j).val / m = k := by
      rw [hval, hk, mul_comm m k, add_comm, Nat.add_mul_div_right _ _ hm,
        Nat.div_eq_zero_iff.mpr (Or.inr hr_lt), zero_add]
    unfold cellCorner
    rw [hquot, mul_comm k m, ← hk, ZMod.natCast_zmod_val]
  · rintro rfl
    rw [cube, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun j => ?_⟩
    have hdiv := Nat.div_add_mod' (x j).val m
    have hrem : (x j).val % m < m := Nat.mod_lt _ hm
    have hremL : (x j).val % m < L := lt_of_le_of_lt (Nat.mod_le _ _) (ZMod.val_lt (x j))
    have hsub : x j - cellCorner m x j = (((x j).val % m : ℕ) : ZMod L) := by
      unfold cellCorner
      rw [sub_eq_iff_eq_add', ← Nat.cast_add, hdiv, ZMod.natCast_zmod_val]
    rw [hsub, ZMod.val_natCast_of_lt hremL]
    exact hrem

lemma cells_pairwiseDisjoint {d : Dim} {L m : ℕ} [NeZero L] (hm : 0 < m) (hL : m ∣ L) :
    ((corners d L m : Finset (Sites d L)) : Set (Sites d L)).PairwiseDisjoint (cube m) := by
  intro c₁ hc₁ c₂ hc₂ hne
  show Disjoint (cube m c₁) (cube m c₂)
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  have e₁ := (mem_cube_iff_cellCorner hm hL hc₁ x).mp hx₁
  have e₂ := (mem_cube_iff_cellCorner hm hL hc₂ x).mp hx₂
  exact hne (e₁.symm.trans e₂)

lemma cells_biUnion_univ {d : Dim} {L m : ℕ} [NeZero L] (hm : 0 < m) (hL : m ∣ L) :
    (corners d L m).biUnion (cube m) = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
  exact ⟨cellCorner m x, cellCorner_mem x,
    (mem_cube_iff_cellCorner hm hL (cellCorner_mem x) x).mpr rfl⟩

lemma sum_univ_eq_sum_cells {d : Dim} {L m : ℕ} [NeZero L] (hm : 0 < m) (hL : m ∣ L)
    (g : Sites d L → ℝ) :
    ∑ x : Sites d L, g x = ∑ c ∈ corners d L m, ∑ x ∈ cube m c, g x := by
  rw [← cells_biUnion_univ hm hL, Finset.sum_biUnion (cells_pairwiseDisjoint hm hL)]

lemma corners_card {d : Dim} {L m : ℕ} [NeZero L] (hm : 0 < m) (hL : m ∣ L) :
    (corners d L m).card = (L / m) ^ d.toNat := by
  have hmL : m ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) hL
  have htot : (Finset.univ : Finset (Sites d L)).card = L ^ d.toNat := by
    rw [Finset.card_univ, card_site]
  have hpart : (Finset.univ : Finset (Sites d L)).card =
      (corners d L m).card * m ^ d.toNat := by
    rw [← cells_biUnion_univ hm hL, Finset.card_biUnion (cells_pairwiseDisjoint hm hL)]
    simp_rw [cube_card m hmL, Finset.sum_const, smul_eq_mul]
  have hLm : L = (L / m) * m := (Nat.div_mul_cancel hL).symm
  have hpow : L ^ d.toNat = (L / m) ^ d.toNat * m ^ d.toNat := by
    conv_lhs => rw [hLm, Nat.mul_pow]
  rw [htot, hpow] at hpart
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hm) hpart.symm

lemma mem_neighborhood_self {d : Dim} {L : ℕ} [NeZero L] (q r : ℕ) (a : Sites d L) :
    a ∈ neighborhood d q r a := by
  unfold neighborhood
  refine Finset.mem_image.mpr ⟨0, Fintype.mem_piFinset.mpr fun _ =>
    Finset.mem_Icc.mpr ⟨by simp, by simp⟩, ?_⟩
  funext i; simp [stepBy]

lemma cube_subset_nearCube {d : Dim} {L : ℕ} [NeZero L] (q r : ℕ) (a : Sites d L) :
    cube q a ⊆ nearCube d L q r a :=
  Finset.subset_biUnion_of_mem (cube q) (mem_neighborhood_self q r a)

lemma neighborhood_subset_corners {d : Dim} {L q : ℕ} [NeZero L] (r : ℕ) (hL : q ∣ L)
    {a : Sites d L} (ha : a ∈ corners d L q) :
    neighborhood d q r a ⊆ corners d L q := by
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
  exact step_corner hL ha k

lemma fiveCube_eq_biUnion_threeCube {d : Dim} {L q : ℕ} [NeZero L] (a : Sites d L) :
    fiveCube d L q a = (neighborhood d q 1 a).biUnion (threeCube d L q) := by
  ext x
  simp only [fiveCube, threeCube, nearCube, Finset.mem_biUnion]
  constructor
  · rintro ⟨z, hz, hxz⟩
    rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
    let k₁ : Fin d.toNat → ℤ := fun i => max (-1) (min 1 (k i))
    let k₂ : Fin d.toNat → ℤ := fun i => k i - k₁ i
    have hk₁ : ∀ i, -(1 : ℤ) ≤ k₁ i ∧ k₁ i ≤ 1 := fun i => by dsimp [k₁]; omega
    have hk₂ : ∀ i, -(1 : ℤ) ≤ k₂ i ∧ k₂ i ≤ 1 := fun i => by
      have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk i)
      dsimp [k₂, k₁]; omega
    have hstep : stepBy q (stepBy q a k₁) k₂ = stepBy q a k := by
      funext i
      simp only [stepBy, k₂, Int.cast_sub]
      ring
    refine ⟨stepBy q a k₁, Finset.mem_image.mpr ⟨k₁, Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_Icc.mpr (hk₁ i), rfl⟩, stepBy q a k, ?_, hxz⟩
    rw [← hstep]
    exact Finset.mem_image.mpr ⟨k₂, Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_Icc.mpr (hk₂ i), rfl⟩
  · rintro ⟨a', ha', z, hz, hxz⟩
    rcases Finset.mem_image.mp ha' with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨k₂, hk₂, rfl⟩
    have hstep : stepBy q (stepBy q a k₁) k₂ = stepBy q a (k₁ + k₂) := by
      funext i
      simp only [stepBy, Pi.add_apply, Int.cast_add]
      ring
    rw [hstep] at hxz
    refine ⟨stepBy q a (k₁ + k₂), Finset.mem_image.mpr ⟨k₁ + k₂,
      Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_, rfl⟩, hxz⟩
    have h1 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk₁ i)
    have h2 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk₂ i)
    simp only [Pi.add_apply]
    omega

/-- Every site within periodic max-distance `q` of `cube q a` lies in `threeCube d L q a`. -/
lemma near_cube_subset_threeCube {d : Dim} {L q : ℕ} [NeZero L] (hq : 0 < q) (hqL : q ≤ L)
    {a x y : Sites d L} (hy : y ∈ cube q a) (hdist : torusMaxDist x y ≤ q) :
    x ∈ threeCube d L q a := by
  have hoff : ∀ i : Fin d.toNat, ∃ δ : ℤ, -(q : ℤ) ≤ δ ∧ δ ≤ (q : ℤ) ∧
      x i - y i = (δ : ZMod L) := by
    intro i
    have hi : min (x i - y i).val (L - (x i - y i).val) ≤ q * 1 := by
      rw [mul_one]
      exact (Finset.le_sup (f := fun j => min (x j - y j).val (L - (x j - y j).val))
        (Finset.mem_univ i)).trans hdist
    obtain ⟨δ, h1, h2, he⟩ := signed_offset (q := 1) (r := q) (x i - y i)
      zero_lt_one (one_dvd L) (one_dvd _) hi
    exact ⟨δ, h1, h2, by simpa using he⟩
  choose δ hδ1 hδ2 hδe using hoff
  let u (i : Fin d.toNat) : ℕ := (y i - a i).val
  have hu_lt : ∀ i, u i < q := (Finset.mem_filter.mp hy).2
  let s (i : Fin d.toNat) : ℤ := (u i : ℤ) + δ i
  let k (i : Fin d.toNat) : ℤ := if s i < 0 then -1 else if s i < (q : ℤ) then 0 else 1
  have hk_bd : ∀ i, -(1 : ℤ) ≤ k i ∧ k i ≤ 1 := fun i => by dsimp [k]; split_ifs <;> omega
  refine Finset.mem_biUnion.mpr ⟨stepBy q a k, Finset.mem_image.mpr ⟨k,
    Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (hk_bd i), rfl⟩, ?_⟩
  rw [cube, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun i => ?_⟩
  let w : ℤ := s i - (q : ℤ) * k i
  have hw0 : 0 ≤ w := by
    have := hu_lt i; have := hδ1 i; have := hδ2 i
    dsimp [w, s, k]; split_ifs <;> omega
  have hwq : w < (q : ℤ) := by
    have := hu_lt i; have := hδ1 i; have := hδ2 i
    dsimp [w, s, k]; split_ifs <;> omega
  have heq : x i - stepBy q a k i = ((w.toNat : ℕ) : ZMod L) := by
    have hw_cast : ((w.toNat : ℕ) : ZMod L) = (w : ZMod L) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hw0]
    rw [hw_cast]
    dsimp [w, s, stepBy]
    have hy_eq : ((u i : ℕ) : ZMod L) = y i - a i := ZMod.natCast_zmod_val _
    push_cast
    rw [hy_eq, ← hδe i]
    ring
  have hw_lt_q : w.toNat < q := by omega
  rw [heq, ZMod.val_natCast_of_lt (lt_of_lt_of_le hw_lt_q hqL)]
  exact hw_lt_q

lemma supp_chi_subset_threeCube {d : Dim} {L q : ℕ} [NeZero L] (D : Grid d L q)
    {a : Sites d L} (ha : a ∈ corners d L q) {x : Sites d L} (hχ : D.χ a x ≠ 0) :
    x ∈ threeCube d L q a := by
  obtain ⟨y, hy, hdist⟩ := D.support a ha x hχ
  have hqL : q ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) D.divides
  exact near_cube_subset_threeCube D.positive hqL hy (by omega)

lemma supp_chi_subset_fiveCube {d : Dim} {L q : ℕ} [NeZero L] (D : Grid d L q)
    {a a' : Sites d L} (ha : a ∈ corners d L q) (ha' : a' ∈ neighborhood d q 1 a)
    {x : Sites d L} (hχ : D.χ a' x ≠ 0) :
    x ∈ fiveCube d L q a := by
  have ha'_corner : a' ∈ corners d L q := neighborhood_subset_corners 1 D.divides ha ha'
  have hx3 := supp_chi_subset_threeCube D ha'_corner hχ
  rw [fiveCube_eq_biUnion_threeCube]
  exact Finset.mem_biUnion.mpr ⟨a', ha', hx3⟩

lemma nearCube_eq_cube {d : Dim} {L q r : ℕ} [NeZero L] (hq : 0 < q)
    (hrL : (2 * r + 1) * q ≤ L) (a : Sites d L) :
    nearCube d L q r a = cube ((2 * r + 1) * q) (stepBy q a fun _ => -(r : ℤ)) := by
  let c_r := stepBy q a fun _ => -(r : ℤ)
  ext x
  simp only [nearCube, neighborhood, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, hx⟩
    rw [cube, Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, fun i => ?_⟩
    have hki := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk i)
    let m_i : ℕ := (k i + (r : ℤ)).toNat
    have hm_le : m_i ≤ 2 * r := by dsimp [m_i]; omega
    let u_i : ℕ := (x i - stepBy q a k i).val
    have hu_lt : u_i < q := hx.2 i
    have htot_lt : m_i * q + u_i < (2 * r + 1) * q := by nlinarith
    have heq : x i - c_r i = ((m_i * q + u_i : ℕ) : ZMod L) := by
      have hm_z : ((m_i : ℕ) : ℤ) = k i + (r : ℤ) := Int.toNat_of_nonneg (by omega)
      have hm_cast : ((m_i : ℕ) : ZMod L) = (k i : ZMod L) + (r : ZMod L) := by
        rw [← Int.cast_natCast, hm_z]; push_cast; rfl
      have hu_cast : ((u_i : ℕ) : ZMod L) = x i - stepBy q a k i := ZMod.natCast_zmod_val _
      push_cast
      rw [hm_cast, hu_cast]
      dsimp [c_r, stepBy]
      simp only [Int.cast_neg, Int.cast_natCast]
      ring
    rw [heq, ZMod.val_natCast_of_lt (lt_of_lt_of_le htot_lt hrL)]
    exact htot_lt
  · intro hx
    rw [cube, Finset.mem_filter] at hx
    let v (i : Fin d.toNat) : ℕ := (x i - c_r i).val
    let m (i : Fin d.toNat) : ℕ := v i / q
    let u (i : Fin d.toNat) : ℕ := v i % q
    let k (i : Fin d.toNat) : ℤ := (m i : ℤ) - (r : ℤ)
    have hm_le : ∀ i, m i ≤ 2 * r := fun i => by
      have hvi : v i < (2 * r + 1) * q := hx.2 i
      have hdiv := Nat.div_add_mod (v i) q
      dsimp [m]
      by_contra hgt
      have hge : 2 * r + 1 ≤ v i / q := by omega
      have hmul : (2 * r + 1) * q ≤ q * (v i / q) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left q hge
      omega
    have hk_mem : k ∈ Fintype.piFinset fun _ : Fin d.toNat => Finset.Icc (-(r : ℤ)) (r : ℤ) := by
      rw [Fintype.mem_piFinset]
      intro i
      have := hm_le i
      rw [Finset.mem_Icc]
      dsimp [k]; omega
    refine ⟨stepBy q a k, ⟨k, hk_mem, rfl⟩, ?_⟩
    rw [cube, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i => ?_⟩
    have hu_lt : u i < q := Nat.mod_lt _ hq
    have hqL : q ≤ L := le_trans (Nat.le_mul_of_pos_left q (by omega)) hrL
    have heq : x i - stepBy q a k i = ((u i : ℕ) : ZMod L) := by
      have hv_eq : q * m i + u i = v i := Nat.div_add_mod (v i) q
      have hv_cast : ((v i : ℕ) : ZMod L) = x i - c_r i := ZMod.natCast_zmod_val _
      have hsum_cast : ((q : ZMod L) * (m i : ZMod L)) + ((u i : ℕ) : ZMod L) = x i - c_r i := by
        rw [← hv_cast, ← hv_eq]; push_cast; ring
      dsimp [stepBy, c_r, k] at hsum_cast ⊢
      simp only [Int.cast_neg, Int.cast_natCast, Int.cast_sub] at hsum_cast ⊢
      linear_combination -hsum_cast
    rw [heq, ZMod.val_natCast_of_lt (lt_of_lt_of_le hu_lt hqL)]
    exact hu_lt

lemma threeCube_eq_cube {d : Dim} {L q : ℕ} [NeZero L] (hq : 0 < q) (h3q : 3 * q ≤ L)
    (a : Sites d L) :
    threeCube d L q a = cube (3 * q) (stepBy q a fun _ => -1) :=
  nearCube_eq_cube hq h3q a

/-! ### Cell counts meeting `cube` and `nearCube` -/

lemma cells_meeting_cube_card_le {d : Dim} {L m q : ℕ} [NeZero L]
    (hm : 0 < m) (hmL : m ∣ L) (a' : Sites d L) :
    (((corners d L m).filter fun c => (cube m c ∩ cube q a').Nonempty).card : ℝ) ≤
      ((q : ℝ) / (m : ℝ) + 2) ^ d.toNat := by
  obtain ⟨S, hS_def⟩ : ∃ S : Finset (Sites d L),
      ((corners d L m).filter fun c => (cube m c ∩ cube q a').Nonempty) = S := ⟨_, rfl⟩
  rw [hS_def]
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  by_cases hbig : q + 2 * m ≤ L
  · let z : Sites d L := fun j => a' j - (m : ZMod L)
    have hsub : S.biUnion (cube m) ⊆ cube (q + 2 * m) z := by
      intro y hy
      rw [Finset.mem_biUnion] at hy
      obtain ⟨c, hcS, hyc⟩ := hy
      rw [← hS_def, Finset.mem_filter] at hcS
      obtain ⟨_, x, hx_inter⟩ := hcS
      obtain ⟨hxc, hxq⟩ := Finset.mem_inter.mp hx_inter
      rw [cube, Finset.mem_filter] at hxc hxq hyc ⊢
      refine ⟨Finset.mem_univ _, fun j => ?_⟩
      let u := (x j - a' j).val
      let v := (x j - c j).val
      let w := (y j - c j).val
      have hu : u < q := hxq.2 j
      have hv : v < m := hxc.2 j
      have hw : w < m := hyc.2 j
      let t : ℕ := u + w + m - v
      have ht_lt : t < q + 2 * m := by dsimp [t]; omega
      have heq : y j - z j = ((t : ℕ) : ZMod L) := by
        have ht_add : (t : ZMod L) + (v : ZMod L) =
            (u : ZMod L) + (w : ZMod L) + (m : ZMod L) := by
          rw [← Nat.cast_add, show t + v = u + w + m by dsimp [t]; omega]
          push_cast; ring
        have hu_c : (u : ZMod L) = x j - a' j := ZMod.natCast_zmod_val _
        have hv_c : (v : ZMod L) = x j - c j := ZMod.natCast_zmod_val _
        have hw_c : (w : ZMod L) = y j - c j := ZMod.natCast_zmod_val _
        rw [hu_c, hv_c, hw_c] at ht_add
        dsimp [z]
        linear_combination -ht_add
      rw [heq, ZMod.val_natCast_of_lt (lt_of_lt_of_le ht_lt hbig)]
      exact ht_lt
    have hdisj : ((S : Finset (Sites d L)) : Set (Sites d L)).PairwiseDisjoint (cube m) := by
      intro c₁ hc₁ c₂ hc₂ hne
      have h1 : c₁ ∈ corners d L m := by
        have h' : c₁ ∈ S := hc₁
        rw [← hS_def, Finset.mem_filter] at h'; exact h'.1
      have h2 : c₂ ∈ corners d L m := by
        have h' : c₂ ∈ S := hc₂
        rw [← hS_def, Finset.mem_filter] at h'; exact h'.1
      exact cells_pairwiseDisjoint hm hmL h1 h2 hne
    have hm_le_L : m ≤ L := by omega
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, cube_card (q + 2 * m) hbig z] at hcard_le
    simp_rw [cube_card m hm_le_L, Finset.sum_const, smul_eq_mul] at hcard_le
    have hcard_r : (S.card : ℝ) * (m : ℝ) ^ d.toNat ≤ ((q : ℝ) + 2 * (m : ℝ)) ^ d.toNat := by
      exact_mod_cast hcard_le
    rw [← le_div_iff₀ (pow_pos hm_pos_r _), ← div_pow] at hcard_r
    have hdiv_eq : ((q : ℝ) + 2 * (m : ℝ)) / (m : ℝ) = (q : ℝ) / (m : ℝ) + 2 := by
      field_simp [hm_pos_r.ne']
    rwa [hdiv_eq] at hcard_r
  · push Not at hbig
    have hsub : S ⊆ corners d L m := by rw [← hS_def]; exact Finset.filter_subset _ _
    have hle1 : S.card ≤ (L / m) ^ d.toNat :=
      (Finset.card_le_card hsub).trans (corners_card hm hmL).le
    have hle1_r : (S.card : ℝ) ≤ ((L / m : ℕ) : ℝ) ^ d.toNat := by exact_mod_cast hle1
    have hdiv_le : ((L / m : ℕ) : ℝ) ≤ (q : ℝ) / (m : ℝ) + 2 := by
      have h1 : ((L / m : ℕ) : ℝ) * (m : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self L m
      have h2 : (L : ℝ) ≤ (q : ℝ) + 2 * (m : ℝ) := by exact_mod_cast hbig.le
      have h3 : (q : ℝ) + 2 * (m : ℝ) = ((q : ℝ) / (m : ℝ) + 2) * (m : ℝ) := by
        field_simp [hm_pos_r.ne']
      exact le_of_mul_le_mul_right (h1.trans (h2.trans_eq h3)) hm_pos_r
    exact hle1_r.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv_le _)

lemma cells_meeting_nearCube_card_le {d : Dim} {L m q : ℕ} [NeZero L]
    (hm : 0 < m) (hmL : m ∣ L) (r : ℕ) (a : Sites d L) :
    (((corners d L m).filter fun c => (cube m c ∩ nearCube d L q r a).Nonempty).card : ℝ) ≤
      ((2 : ℝ) * r + 1) ^ d.toNat * ((q : ℝ) / (m : ℝ) + 2) ^ d.toNat := by
  have hsub : ((corners d L m).filter fun c => (cube m c ∩ nearCube d L q r a).Nonempty) ⊆
      (neighborhood d q r a).biUnion fun a' =>
        (corners d L m).filter fun c => (cube m c ∩ cube q a').Nonempty := by
    intro c hc
    rw [Finset.mem_filter] at hc
    obtain ⟨hc_cor, x, hx⟩ := hc
    obtain ⟨hxc, hxn⟩ := Finset.mem_inter.mp hx
    obtain ⟨a', ha', hxa'⟩ := Finset.mem_biUnion.mp hxn
    exact Finset.mem_biUnion.mpr ⟨a', ha',
      Finset.mem_filter.mpr ⟨hc_cor, x, Finset.mem_inter.mpr ⟨hxc, hxa'⟩⟩⟩
  have h1 : (((corners d L m).filter fun c =>
      (cube m c ∩ nearCube d L q r a).Nonempty).card : ℝ) ≤
      ∑ a' ∈ neighborhood d q r a,
        (((corners d L m).filter fun c => (cube m c ∩ cube q a').Nonempty).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  refine h1.trans ?_
  calc ∑ a' ∈ neighborhood d q r a,
        (((corners d L m).filter fun c => (cube m c ∩ cube q a').Nonempty).card : ℝ)
      ≤ ∑ _a' ∈ neighborhood d q r a, ((q : ℝ) / (m : ℝ) + 2) ^ d.toNat :=
        Finset.sum_le_sum fun a' _ => cells_meeting_cube_card_le hm hmL a'
    _ = ((neighborhood d q r a).card : ℝ) * ((q : ℝ) / (m : ℝ) + 2) ^ d.toNat := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 : ℝ) * r + 1) ^ d.toNat * ((q : ℝ) / (m : ℝ) + 2) ^ d.toNat := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hnc := neighborhood_card (d := d) (q := q) (r := r) a
        exact_mod_cast hnc

lemma cells_meeting_nearCube_le_scale {d : Dim} {L m q : ℕ} [NeZero L]
    (hm : 0 < m) (hmL : m ∣ L) {R : ℝ} (hR : 0 < R)
    (hmR : R / 8 ≤ (m : ℝ)) (hs₁ : 1 ≤ (q : ℝ) / R) (r : ℕ) (a : Sites d L) :
    (((corners d L m).filter fun c => (cube m c ∩ nearCube d L q r a).Nonempty).card : ℝ) ≤
      ((10 : ℝ) * (2 * (r : ℝ) + 1)) ^ d.toNat * ((q : ℝ) / R) ^ d.toNat := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hqm : (q : ℝ) / (m : ℝ) + 2 ≤ 10 * ((q : ℝ) / R) := by
    have h1 : (q : ℝ) / (m : ℝ) ≤ 8 * ((q : ℝ) / R) := by
      rw [div_le_iff₀ hm_pos]
      have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      calc (q : ℝ) = ((q : ℝ) / R) * (8 * (R / 8)) := by field_simp [hR.ne']
        _ ≤ ((q : ℝ) / R) * (8 * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hq_nn hR.le)
        _ = 8 * ((q : ℝ) / R) * (m : ℝ) := by ring
    linarith
  calc (((corners d L m).filter fun c => (cube m c ∩ nearCube d L q r a).Nonempty).card : ℝ)
      ≤ ((2 : ℝ) * r + 1) ^ d.toNat * ((q : ℝ) / (m : ℝ) + 2) ^ d.toNat :=
        cells_meeting_nearCube_card_le hm hmL r a
    _ ≤ ((2 : ℝ) * r + 1) ^ d.toNat * (10 * ((q : ℝ) / R)) ^ d.toNat :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hqm _) (by positivity)
    _ = ((10 : ℝ) * (2 * (r : ℝ) + 1)) ^ d.toNat * ((q : ℝ) / R) ^ d.toNat := by
        rw [mul_pow, ← mul_assoc, ← mul_pow]
        ring

/-! ### Torus distance triangle inequality and dyadic tail bound outside `3Q` -/

private lemma zmod_symm_dist_neg {L : ℕ} [NeZero L] (u : ZMod L) :
    min (-u).val (L - (-u).val) = min u.val (L - u.val) := by
  by_cases hu : u = 0
  · subst hu; simp
  · have hpos : 0 < u.val := Nat.pos_of_ne_zero fun h => hu ((ZMod.val_eq_zero u).mp h)
    have hlt : u.val < L := ZMod.val_lt u
    have hcast : ((L - u.val : ℕ) : ZMod L) = -u := by
      rw [Nat.cast_sub hlt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
    have hval : (-u).val = L - u.val := by
      rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
    rw [hval, show L - (L - u.val) = u.val by omega, min_comm]

private lemma zmod_symm_dist_add {L : ℕ} [NeZero L] (u v : ZMod L) :
    min (u + v).val (L - (u + v).val) ≤
      min u.val (L - u.val) + min v.val (L - v.val) := by
  have hu : u.val < L := ZMod.val_lt u
  have hv : v.val < L := ZMod.val_lt v
  have hcast : ((u.val + v.val : ℕ) : ZMod L) = u + v := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  by_cases hsum : u.val + v.val < L
  · have hval : (u + v).val = u.val + v.val := by
      rw [← hcast, ZMod.val_natCast_of_lt hsum]
    rw [hval]; omega
  · have hlt2 : u.val + v.val - L < L := by omega
    have hcast2 : ((u.val + v.val - L : ℕ) : ZMod L) = u + v := by
      have heq : (u.val + v.val - L) + L = u.val + v.val := by omega
      have hc : (((u.val + v.val - L) + L : ℕ) : ZMod L) = u + v := by rw [heq, hcast]
      rwa [Nat.cast_add, ZMod.natCast_self, add_zero] at hc
    have hval : (u + v).val = u.val + v.val - L := by
      rw [← hcast2, ZMod.val_natCast_of_lt hlt2]
    rw [hval]; omega

lemma torusMaxDist_self {D L : ℕ} [NeZero L] (x : Site D L) :
    torusMaxDist x x = 0 := by
  unfold torusMaxDist
  apply Nat.eq_zero_of_le_zero
  exact Finset.sup_le fun j _ => by simp

lemma torusMaxDist_comm_cell {D L : ℕ} [NeZero L] (x y : Site D L) :
    torusMaxDist x y = torusMaxDist y x := by
  unfold torusMaxDist
  refine Finset.sup_congr rfl fun j _ => ?_
  have hneg : y j - x j = -(x j - y j) := by ring
  rw [hneg, zmod_symm_dist_neg]

lemma torusMaxDist_triangle {D L : ℕ} [NeZero L] (x y z : Site D L) :
    torusMaxDist x z ≤ torusMaxDist x y + torusMaxDist y z := by
  unfold torusMaxDist
  refine Finset.sup_le fun j _ => ?_
  have hadd : x j - z j = (x j - y j) + (y j - z j) := by ring
  rw [hadd]
  refine (zmod_symm_dist_add (x j - y j) (y j - z j)).trans (add_le_add ?_ ?_)
  · exact Finset.le_sup (f := fun i => min (x i - y i).val (L - (x i - y i).val))
      (Finset.mem_univ j)
  · exact Finset.le_sup (f := fun i => min (y i - z i).val (L - (y i - z i).val))
      (Finset.mem_univ j)

/-- Periodic `ℓ^∞` distance from `x` to a finite set `A ⊆ (ℤ / Lℤ)^D`. -/
def torusSetDist {D L : ℕ} (x : Site D L) (A : Finset (Site D L)) : ℕ :=
  if h : A.Nonempty then A.inf' h (torusMaxDist x) else 0

/-- Polynomial decay weight `(1 + dist(x, A) / R)^(-4d)` on the torus. -/
def torusWeight {d : Dim} {L : ℕ} (R : ℝ) (A : Finset (Sites d L)) (x : Sites d L) : ℝ :=
  (1 + (torusSetDist x A : ℝ) / R) ^ (-(4 * (d.toNat : ℝ)))

lemma torusWeight_nonneg {d : Dim} {L : ℕ} {R : ℝ} (hR : 0 < R)
    (A : Finset (Sites d L)) (x : Sites d L) :
    0 ≤ torusWeight R A x := by
  unfold torusWeight
  exact Real.rpow_nonneg (by positivity) _

lemma torusWeight_le_one {d : Dim} {L : ℕ} {R : ℝ} (hR : 0 < R)
    (A : Finset (Sites d L)) (x : Sites d L) :
    torusWeight R A x ≤ 1 := by
  unfold torusWeight
  have h1 : (1 : ℝ) ≤ 1 + (torusSetDist x A : ℝ) / R :=
    le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hR.le)
  have hexp : -(4 * (d.toNat : ℝ)) ≤ 0 := by
    have : (0 : ℝ) ≤ 4 * (d.toNat : ℝ) := by positivity
    linarith
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 hexp

private lemma sum_half_pow_le_two (M : ℕ) :
    ∑ n ∈ Finset.range M, ((1 / 2 : ℝ) ^ n) ≤ 2 := by
  have hexact : ∀ k : ℕ, ∑ n ∈ Finset.range k, ((1 / 2 : ℝ) ^ n) = 2 - 2 * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hexact M]
  have hnn : 0 ≤ 2 * (1 / 2 : ℝ) ^ M := by positivity
  linarith

/-- **Lemma 4.4(c) dyadic tail bound:** the rescaled sum of `(1 + dist(x, supp χ_Q) / R)^(-4d)`
over `x ∉ threeCube d L q a` is at most `2 * 405^d / s₁^(2d)` for `s₁ = q / R ≥ 1`. -/
theorem torusTail_outside_threeCube_le {d : Dim} {L q : ℕ} [NeZero L]
    (D : Grid d L q) {a : Sites d L} (ha : a ∈ corners d L q)
    {R : ℝ} (hR : 0 < R) (hs₁ : 1 ≤ (q : ℝ) / R) :
    (∑ x ∈ (threeCube d L q a)ᶜ,
      torusWeight R (Finset.univ.filter fun z => D.χ a z ≠ 0) x) / R ^ d.toNat ≤
      2 * (405 : ℝ) ^ d.toNat / ((q : ℝ) / R) ^ (2 * d.toNat) := by
  have hq : 0 < q := D.positive
  have hqL : q ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) D.divides
  obtain ⟨A, hA_def⟩ : ∃ A : Finset (Sites d L),
      (Finset.univ.filter fun z => D.χ a z ≠ 0) = A := ⟨_, rfl⟩
  have ha_mem_A : a ∈ A := by
    rw [← hA_def, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun h0 => ?_⟩
    have hlo := D.onCube a ha a (mem_cube_self hq a)
    rw [h0, zero_pow two_ne_zero] at hlo
    have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ d.toNat := by positivity
    linarith
  have hA_ne : A.Nonempty := ⟨a, ha_mem_A⟩
  obtain ⟨U, hU_def⟩ : ∃ U : Finset (Sites d L), (threeCube d L q a)ᶜ = U := ⟨_, rfl⟩
  have hU_dist : ∀ x ∈ U, q < torusMaxDist x a ∧ torusMaxDist x a ≤ 3 * torusSetDist x A ∧
      torusMaxDist x a ≤ L := by
    intro x hx
    rw [← hU_def, Finset.mem_compl] at hx
    have hgt : q < torusMaxDist x a := by
      by_contra hle
      push Not at hle
      exact hx (near_cube_subset_threeCube hq hqL (mem_cube_self hq a) hle)
    have hleL : torusMaxDist x a ≤ L :=
      Finset.sup_le fun j _ => (min_le_right _ _).trans (Nat.sub_le L _)
    have h3 : torusMaxDist x a ≤ 3 * torusSetDist x A := by
      unfold torusSetDist
      rw [dite_eq_left hA_ne]
      obtain ⟨z, hzA, hinf⟩ := Finset.exists_mem_eq_inf' hA_ne (torusMaxDist x)
      rw [hinf]
      have hχz : D.χ a z ≠ 0 := by rw [← hA_def, Finset.mem_filter] at hzA; exact hzA.2
      obtain ⟨y, hy_cube, hzy4⟩ := D.support a ha z hχz
      have hxy_gt : q < torusMaxDist x y := by
        by_contra hxy_le
        push Not at hxy_le
        exact hx (near_cube_subset_threeCube hq hqL hy_cube hxy_le)
      have hya_le : torusMaxDist y a ≤ q := by
        refine Finset.sup_le fun j _ => (min_le_left _ _).trans ?_
        exact ((Finset.mem_filter.mp hy_cube).2 j).le
      have htr1 : torusMaxDist x y ≤ torusMaxDist x z + torusMaxDist z y :=
        torusMaxDist_triangle x z y
      have htr2 : torusMaxDist x a ≤ torusMaxDist x z + (torusMaxDist z y + torusMaxDist y a) :=
        (torusMaxDist_triangle x z a).trans
          (Nat.add_le_add_left (torusMaxDist_triangle z y a) _)
      omega
    exact ⟨hgt, h3, hleL⟩
  let M : ℕ := Nat.log 2 L + 1
  let shell (n : ℕ) : Finset (Sites d L) :=
    U.filter fun x => Nat.log 2 (torusMaxDist x a / q) = n
  have hshell_disj : ((Finset.range M : Finset ℕ) : Set ℕ).PairwiseDisjoint shell := by
    intro n₁ _ n₂ _ hne
    show Disjoint (shell n₁) (shell n₂)
    rw [Finset.disjoint_left]
    intro x h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hshell_union : (Finset.range M).biUnion shell = U := by
    ext x
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨n, _, hx⟩; exact (Finset.mem_filter.mp hx).1
    · intro hx
      obtain ⟨_, _, hleL⟩ := hU_dist x hx
      have hlog_le : Nat.log 2 (torusMaxDist x a / q) ≤ Nat.log 2 L :=
        Nat.log_mono_right ((Nat.div_le_self _ _).trans hleL)
      exact ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le hlog_le),
        Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  rw [hA_def, hU_def, ← hshell_union, Finset.sum_biUnion hshell_disj, Finset.sum_div]
  set s₁ : ℝ := (q : ℝ) / R
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le zero_lt_one hs₁
  have hd1 : 1 ≤ d.toNat := by cases d <;> decide
  have hshell_bound : ∀ n ∈ Finset.range M,
      (∑ x ∈ shell n, torusWeight R A x) / R ^ d.toNat ≤
        ((405 : ℝ) ^ d.toNat / s₁ ^ (2 * d.toNat)) * ((1 / 2 : ℝ) ^ n) := by
    intro n _
    have hpt : ∀ x ∈ shell n,
        torusWeight R A x ≤
          (3 : ℝ) ^ (4 * d.toNat) / ((2 : ℝ) ^ (n * (4 * d.toNat)) * s₁ ^ (4 * d.toNat)) := by
      intro x hx
      obtain ⟨hxU, hn⟩ := Finset.mem_filter.mp hx
      obtain ⟨hgt, h3, _⟩ := hU_dist x hxU
      have hdiv_pos : torusMaxDist x a / q ≠ 0 :=
        Nat.ne_zero_of_lt (Nat.div_pos hgt.le hq)
      have hpow_le : 2 ^ n ≤ torusMaxDist x a / q := by
        rw [← hn]; exact Nat.pow_log_le_self 2 hdiv_pos
      have hdist_lo : 2 ^ n * q ≤ 3 * torusSetDist x A :=
        (Nat.mul_le_mul_right q hpow_le).trans ((Nat.div_mul_le_self _ _).trans h3)
      have hdist_r : (2 : ℝ) ^ n * (q : ℝ) ≤ 3 * (torusSetDist x A : ℝ) := by
        exact_mod_cast hdist_lo
      have hbase_lo : (2 : ℝ) ^ n * s₁ / 3 ≤ 1 + (torusSetDist x A : ℝ) / R := by
        have h1 : (2 : ℝ) ^ n * s₁ / 3 ≤ (torusSetDist x A : ℝ) / R := by
          dsimp [s₁]
          have heq : (2 : ℝ) ^ n * ((q : ℝ) / R) / 3 = ((2 : ℝ) ^ n * (q : ℝ) / 3) / R := by ring
          rw [heq]
          refine div_le_div_of_nonneg_right ?_ hR.le
          linarith
        linarith
      unfold torusWeight
      rw [show -(4 * (d.toNat : ℝ)) = -((4 * d.toNat : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg (by positivity), Real.rpow_natCast]
      have hpow4 : ((2 : ℝ) ^ n * s₁ / 3) ^ (4 * d.toNat) ≤
          (1 + (torusSetDist x A : ℝ) / R) ^ (4 * d.toNat) :=
        pow_le_pow_left₀ (by positivity) hbase_lo _
      refine (inv_anti₀ (by positivity) hpow4).trans (le_of_eq ?_)
      rw [div_pow, mul_pow, ← pow_mul, inv_div]
    have hcard_shell : ((shell n).card : ℝ) / R ^ d.toNat ≤
        (5 : ℝ) ^ d.toNat * (2 : ℝ) ^ (n * d.toNat) * s₁ ^ d.toNat := by
      have hsub : shell n ⊆ neighborhood d 1 (2 ^ (n + 1) * q) a := by
        intro x hx
        obtain ⟨hxU, hn⟩ := Finset.mem_filter.mp hx
        have hlt_pow : torusMaxDist x a / q < 2 ^ (n + 1) := by
          rw [← hn]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
        have hdm := Nat.div_add_mod (torusMaxDist x a) q
        have hmod := Nat.mod_lt (torusMaxDist x a) hq
        have hdist_le : torusMaxDist x a ≤ (2 ^ (n + 1) * q) * 1 := by nlinarith
        have hx1 : x ∈ corners d L 1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => one_dvd _⟩
        have ha1 : a ∈ corners d L 1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => one_dvd _⟩
        obtain ⟨k, hk, hxk⟩ :=
          near_offset (q := 1) (r := 2 ^ (n + 1) * q) zero_lt_one (one_dvd L) hx1 ha1 hdist_le
        exact Finset.mem_image.mpr ⟨k, Fintype.mem_piFinset.mpr fun i =>
          Finset.mem_Icc.mpr (hk i), hxk.symm⟩
      have hc1 : (shell n).card ≤ (5 * 2 ^ n * q) ^ d.toNat := by
        refine (Finset.card_le_card hsub).trans ((neighborhood_card a).trans ?_)
        have h2n_pos : 1 ≤ 2 ^ n * q := Nat.mul_pos (Nat.pow_pos (by decide)) hq
        have h5 : 2 * (2 ^ (n + 1) * q) + 1 ≤ 5 * 2 ^ n * q := by
          rw [pow_succ]; nlinarith
        exact Nat.pow_le_pow_left h5 _
      have hc1_r : ((shell n).card : ℝ) ≤ ((5 : ℝ) * (2 : ℝ) ^ n * (q : ℝ)) ^ d.toNat := by
        exact_mod_cast hc1
      refine (div_le_div_of_nonneg_right hc1_r (by positivity)).trans (le_of_eq ?_)
      dsimp [s₁]
      rw [mul_pow, mul_pow, ← pow_mul, mul_div_assoc, div_pow]
    have hsum_le : (∑ x ∈ shell n, torusWeight R A x) / R ^ d.toNat ≤
        (((shell n).card : ℝ) / R ^ d.toNat) *
          ((3 : ℝ) ^ (4 * d.toNat) / ((2 : ℝ) ^ (n * (4 * d.toNat)) * s₁ ^ (4 * d.toNat))) := by
      have h1 := Finset.sum_le_sum hpt
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    refine hsum_le.trans ?_
    refine (mul_le_mul_of_nonneg_right hcard_shell (by positivity)).trans ?_
    have h405 : (5 : ℝ) ^ d.toNat * (3 : ℝ) ^ (4 * d.toNat) = (405 : ℝ) ^ d.toNat := by
      rw [pow_mul, ← mul_pow]; norm_num
    have hs_pow : s₁ ^ d.toNat * s₁ ^ (2 * d.toNat) ≤ s₁ ^ (4 * d.toNat) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hs₁ (by omega)
    have h2_pow : (2 : ℝ) ^ (n * d.toNat) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n * (4 * d.toNat)) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    have hrew : ((5 : ℝ) ^ d.toNat * (2 : ℝ) ^ (n * d.toNat) * s₁ ^ d.toNat) *
        ((3 : ℝ) ^ (4 * d.toNat) / ((2 : ℝ) ^ (n * (4 * d.toNat)) * s₁ ^ (4 * d.toNat))) =
        ((5 : ℝ) ^ d.toNat * (3 : ℝ) ^ (4 * d.toNat)) *
          (((2 : ℝ) ^ (n * d.toNat) * s₁ ^ d.toNat) /
            ((2 : ℝ) ^ (n * (4 * d.toNat)) * s₁ ^ (4 * d.toNat))) := by
      ring
    rw [hrew, h405, div_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hmul := mul_le_mul h2_pow hs_pow (by positivity) (by positivity)
    linarith [show ((2 : ℝ) ^ (n * d.toNat) * s₁ ^ d.toNat) * (s₁ ^ (2 * d.toNat) * (2 : ℝ) ^ n) =
        ((2 : ℝ) ^ (n * d.toNat) * (2 : ℝ) ^ n) * (s₁ ^ d.toNat * s₁ ^ (2 * d.toNat)) by ring]
  calc ∑ n ∈ Finset.range M, (∑ x ∈ shell n, torusWeight R A x) / R ^ d.toNat
      ≤ ∑ n ∈ Finset.range M, ((405 : ℝ) ^ d.toNat / s₁ ^ (2 * d.toNat)) * ((1 / 2 : ℝ) ^ n) :=
        Finset.sum_le_sum hshell_bound
    _ = ((405 : ℝ) ^ d.toNat / s₁ ^ (2 * d.toNat)) *
          ∑ n ∈ Finset.range M, ((1 / 2 : ℝ) ^ n) := (Finset.mul_sum _ _ _).symm
    _ ≤ ((405 : ℝ) ^ d.toNat / s₁ ^ (2 * d.toNat)) * 2 :=
          mul_le_mul_of_nonneg_left (sum_half_pow_le_two M) (by positivity)
    _ = 2 * (405 : ℝ) ^ d.toNat / s₁ ^ (2 * d.toNat) := by ring

/-! ### Diagonal trace-norm bound for square matrices -/

/-- For every finite complex square matrix `B`, the sum of `|(B i i).re|` over the diagonal
is bounded by the trace norm `Holes.matTraceNorm B`. -/
theorem sum_abs_diag_re_le_matTraceNorm {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) :
    ∑ i : n, |(B i i).re| ≤ Holes.matTraceNorm B := by
  let U : Matrix n n ℂ := Matrix.diagonal fun i => if 0 ≤ (B i i).re then (1 : ℂ) else -1
  have hUB_trace : (U * B).trace.re = ∑ i : n, |(B i i).re| := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [U, Matrix.diag_apply, Matrix.diagonal_mul]
    by_cases h : 0 ≤ (B i i).re
    · rw [ite_eq_left h, one_mul, abs_of_nonneg h]
    · rw [ite_eq_right h, neg_one_mul, Complex.neg_re, abs_of_neg (lt_of_not_ge h)]
  rw [← hUB_trace]
  let hBB := (Matrix.posSemidef_conjTranspose_mul_self B).isHermitian
  let V := hBB.eigenvectorUnitary
  let Vm : Matrix n n ℂ := (V : Matrix n n ℂ)
  have hV_mul_r : Vm * Vmᴴ = 1 := Unitary.coe_mul_star_self V
  have hV_mul_l : Vmᴴ * Vm = 1 := Unitary.coe_star_mul_self V
  have htr : (U * B).trace = ∑ j : n, (Vmᴴ * U * B * Vm) j j := by
    have h1 : (U * B).trace = (Vmᴴ * U * B * Vm).trace := by
      calc (U * B).trace = (U * B * 1).trace := by rw [Matrix.mul_one]
        _ = ((U * B * Vm) * Vmᴴ).trace := by rw [← hV_mul_r]; simp only [Matrix.mul_assoc]
        _ = (Vmᴴ * (U * B * Vm)).trace := Matrix.trace_mul_comm _ _
        _ = (Vmᴴ * U * B * Vm).trace := by simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace]; rfl
  rw [htr, Complex.re_sum]
  unfold Holes.matTraceNorm
  refine Finset.sum_le_sum fun j _ => ?_
  let v : n → ℂ := fun i => Vm i j
  let x : n → ℂ := Uᴴ *ᵥ v
  let y : n → ℂ := B *ᵥ v
  have hentry : (Vmᴴ * U * B * Vm) j j = star x ⬝ᵥ y := by
    have h1 : Vmᴴ * U * B * Vm = (Vmᴴ * U) * (B * Vm) := by simp only [Matrix.mul_assoc]
    rw [h1, Matrix.mul_apply, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    simp only [x, v, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
      Pi.star_apply, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hcs : ‖star x ⬝ᵥ y‖ ≤ Real.sqrt (∑ k : n, ‖x k‖ ^ 2) * Real.sqrt (∑ k : n, ‖y k‖ ^ 2) := by
    have h1 : ‖star x ⬝ᵥ y‖ ≤ ∑ k : n, ‖x k‖ * ‖y k‖ := by
      calc ‖∑ k : n, star (x k) * y k‖ ≤ ∑ k : n, ‖star (x k) * y k‖ := norm_sum_le _ _
        _ = ∑ k : n, ‖x k‖ * ‖y k‖ :=
            Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_star]
    have h2 : (∑ k : n, ‖x k‖ * ‖y k‖) ^ 2 ≤
        (∑ k : n, ‖x k‖ ^ 2) * (∑ k : n, ‖y k‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖x k‖) (fun k => ‖y k‖)
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact h1.trans (Real.le_sqrt_of_sq_le h2)
  have hx_eq_one : ∑ k : n, ‖x k‖ ^ 2 = 1 := by
    have hxk : ∀ k : n, ‖x k‖ = ‖v k‖ := fun k => by
      have hU_apply : x k = star (if 0 ≤ (B k k).re then (1 : ℂ) else -1) * v k := by
        simp [x, U, Matrix.mulVec_diagonal]
      rw [hU_apply, norm_mul, norm_star]
      by_cases hk : 0 ≤ (B k k).re <;> simp [hk]
    simp_rw [hxk]
    have hvv1 : (star v ⬝ᵥ v).re = ∑ k : n, ‖v k‖ ^ 2 := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    have hvv2 : star v ⬝ᵥ v = (Vmᴴ * Vm) j j := by
      simp [v, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [← hvv1, hvv2, hV_mul_l, Matrix.one_apply_eq, Complex.one_re]
  have hy_eq : ∑ k : n, ‖y k‖ ^ 2 = hBB.eigenvalues j := by
    have hyy : (star y ⬝ᵥ y).re = ∑ k : n, ‖y k‖ ^ 2 := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [← hyy]
    have h1 : star y ⬝ᵥ y = (Vmᴴ * (Bᴴ * B) * Vm) j j := by
      have h2 : star y ⬝ᵥ y = star v ⬝ᵥ (Bᴴ * B) *ᵥ v := by
        simp only [y]
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          Matrix.dotProduct_mulVec]
      rw [h2, show (Vmᴴ * (Bᴴ * B) * Vm) j j = (Vmᴴ * ((Bᴴ * B) * Vm)) j j by
        rw [Matrix.mul_assoc], Matrix.mul_apply, dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [v, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct]
    have hdiag : Vmᴴ * (Bᴴ * B) * Vm = Matrix.diagonal (RCLike.ofReal ∘ hBB.eigenvalues) := by
      have hspec := hBB.conjStarAlgAut_star_eigenvectorUnitary
      simpa [Vm, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] using hspec
    rw [h1, hdiag, Matrix.diagonal_apply_eq]
    simp
  calc ((Vmᴴ * U * B * Vm) j j).re ≤ ‖(Vmᴴ * U * B * Vm) j j‖ := Complex.re_le_norm _
    _ = ‖star x ⬝ᵥ y‖ := by rw [hentry]
    _ ≤ Real.sqrt (∑ k : n, ‖x k‖ ^ 2) * Real.sqrt (∑ k : n, ‖y k‖ ^ 2) := hcs
    _ = Real.sqrt (hBB.eigenvalues j) := by rw [hx_eq_one, Real.sqrt_one, one_mul, hy_eq]

/-! ### Torus magnetization oscillation and cell-by-cell density bounds on `Pair` -/

namespace Pair

variable {d : Dim} {L : ℕ} [NeZero L] (p : Pair d L)

/-- Torus magnetization field `1_Ω(x) n(x) ∈ ℝ³` of a one-body pair `p`. -/
def torusMag (x : Sites d L) (j : Fin 3) : ℝ :=
  if x ∈ p.Ω then blochVec (p.χ x) j else 0

/-- Local unit-cube rescaled shift oscillation at site `x` on the torus. -/
def localOsc (R : ℝ) (x : Sites d L) : ℝ :=
  (∑ y ∈ shifts d R,
    let x' : Sites d L := fun i => x i + (y i : ZMod L)
    ∑ j : Fin 3, (p.torusMag x' j - p.torusMag x j) ^ 2) / R ^ d.toNat

/-- Internal unit-cube rescaled shift oscillation inside a torus subset `Y`. -/
def torusBoxOsc (R : ℝ) (Y : Finset (Sites d L)) : ℝ :=
  (∑ x ∈ Y, ∑ y ∈ shifts d R,
    let x' : Sites d L := fun i => x i + (y i : ZMod L)
    if x' ∈ Y then ∑ j : Fin 3, (p.torusMag x' j - p.torusMag x j) ^ 2 else 0) /
    (R ^ d.toNat) ^ 2

lemma torusBoxOsc_nonneg (R : ℝ) (Y : Finset (Sites d L)) :
    0 ≤ p.torusBoxOsc R Y := by
  unfold torusBoxOsc
  refine div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_) (sq_nonneg _)
  dsimp only
  split_ifs
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact le_rfl

lemma torusBoxOsc_le_sum_localOsc (R : ℝ) (Y : Finset (Sites d L)) :
    p.torusBoxOsc R Y ≤ (∑ x ∈ Y, p.localOsc R x) / R ^ d.toNat := by
  unfold torusBoxOsc localOsc
  rw [← Finset.sum_div, div_div, ← sq]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ =>
    Finset.sum_le_sum fun y _ => ?_) (sq_nonneg _)
  dsimp only
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Transfer of equation (4.5) (`magBoxOsc_latBox_lower`) to any non-wrapping torus cube
`cube M z` (`M ≤ L`) with `4 ≤ R ≤ M`. -/
theorem torusBoxOsc_cube_lower (d : Dim) :
    ∃ c_osc : ℝ, 0 < c_osc ∧
      ∀ {L : ℕ} [NeZero L] (p : Pair d L) (z : Sites d L) (M : ℕ), M ≤ L →
        ∀ (R : ℝ), 4 ≤ R → R ≤ (M : ℝ) →
          let Q := cube M z
          let v₀ := min (((Q ∩ p.Ω).card : ℝ) / R ^ d.toNat) (((Q \ p.Ω).card : ℝ) / R ^ d.toNat)
          c_osc * min v₀ (v₀ ^ ((d.toReal - 1) / d.toReal)) ≤ p.torusBoxOsc R Q := by
  obtain ⟨c_osc, hc, hlat⟩ := magBoxOsc_latBox_lower d
  refine ⟨c_osc, hc, fun {L} _ p z M hML R hR4 hRM => ?_⟩
  obtain ⟨B₀, hB₀_def⟩ : ∃ B₀ : Finset (Lattice d),
      latBox (0 : Lattice d) (fun _ => M) = B₀ := ⟨_, rfl⟩
  let φ (u : Lattice d) : Sites d L := fun j => z j + (u j : ZMod L)
  let ψ (x : Sites d L) : Lattice d := fun j => ((x j - z j).val : ℤ)
  have hmemB₀ : ∀ u : Lattice d, u ∈ B₀ ↔ ∀ j, 0 ≤ u j ∧ u j < (M : ℤ) := by
    intro u; simp [← hB₀_def, latBox, Fintype.mem_piFinset]
  have hφ_mem : ∀ u ∈ B₀, φ u ∈ cube M z := by
    intro u hu
    rw [cube, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun j => ?_⟩
    obtain ⟨h0, hlt⟩ := (hmemB₀ u).mp hu j
    have hcast : (u j : ZMod L) = (((u j).toNat : ℕ) : ZMod L) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    have hnat_lt : (u j).toNat < M := by omega
    simp only [φ, add_sub_cancel_left, hcast]
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le hnat_lt hML)]
    exact hnat_lt
  have hψ_mem : ∀ x ∈ cube M z, ψ x ∈ B₀ := by
    intro x hx
    rw [hmemB₀]
    intro j
    have hlt := (Finset.mem_filter.mp hx).2 j
    dsimp [ψ]
    omega
  have hψφ : ∀ u ∈ B₀, ψ (φ u) = u := by
    intro u hu
    funext j
    obtain ⟨h0, hlt⟩ := (hmemB₀ u).mp hu j
    have hcast : (u j : ZMod L) = (((u j).toNat : ℕ) : ZMod L) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    have hnat_lt : (u j).toNat < M := by omega
    simp only [ψ, φ, add_sub_cancel_left, hcast]
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le hnat_lt hML)]
    exact Int.toNat_of_nonneg h0
  have hφψ : ∀ x ∈ cube M z, φ (ψ x) = x := by
    intro x _
    funext j
    simp [φ, ψ]
  obtain ⟨Ω₀, hΩ₀_def⟩ : ∃ Ω₀ : Finset (Lattice d),
      (B₀.filter fun u => φ u ∈ p.Ω) = Ω₀ := ⟨_, rfl⟩
  let χ₀ (u : Lattice d) : Spinor := p.χ (φ u)
  have hΩ₀_mem : ∀ u, u ∈ Ω₀ ↔ u ∈ B₀ ∧ φ u ∈ p.Ω := by
    intro u; rw [← hΩ₀_def, Finset.mem_filter]
  have hcard_in : (B₀ ∩ Ω₀).card = (cube M z ∩ p.Ω).card := by
    refine Finset.card_bij (fun u _ => φ u) (fun u hu => ?_)
      (fun u₁ h₁ u₂ h₂ heq => ?_) (fun x hx => ?_)
    · obtain ⟨huB, huΩ⟩ := Finset.mem_inter.mp hu
      exact Finset.mem_inter.mpr ⟨hφ_mem u huB, ((hΩ₀_mem u).mp huΩ).2⟩
    · have h1 := (Finset.mem_inter.mp h₁).1
      have h2 := (Finset.mem_inter.mp h₂).1
      rw [← hψφ u₁ h1, ← hψφ u₂ h2, heq]
    · obtain ⟨hxQ, hxΩ⟩ := Finset.mem_inter.mp hx
      have huB := hψ_mem x hxQ
      refine ⟨ψ x, Finset.mem_inter.mpr ⟨huB, (hΩ₀_mem (ψ x)).mpr ⟨huB, ?_⟩⟩, hφψ x hxQ⟩
      rwa [hφψ x hxQ]
  have hcard_out : (B₀ \ Ω₀).card = (cube M z \ p.Ω).card := by
    refine Finset.card_bij (fun u _ => φ u) (fun u hu => ?_)
      (fun u₁ h₁ u₂ h₂ heq => ?_) (fun x hx => ?_)
    · obtain ⟨huB, huΩ⟩ := Finset.mem_sdiff.mp hu
      exact Finset.mem_sdiff.mpr ⟨hφ_mem u huB, fun h => huΩ ((hΩ₀_mem u).mpr ⟨huB, h⟩)⟩
    · have h1 := (Finset.mem_sdiff.mp h₁).1
      have h2 := (Finset.mem_sdiff.mp h₂).1
      rw [← hψφ u₁ h1, ← hψφ u₂ h2, heq]
    · obtain ⟨hxQ, hxΩ⟩ := Finset.mem_sdiff.mp hx
      have huB := hψ_mem x hxQ
      refine ⟨ψ x, Finset.mem_sdiff.mpr ⟨huB, fun h => hxΩ ?_⟩, hφψ x hxQ⟩
      have h2 := ((hΩ₀_mem (ψ x)).mp h).2
      rwa [hφψ x hxQ] at h2
  have hmag_eq : ∀ u ∈ B₀, ∀ j : Fin 3, magField Ω₀ χ₀ u j = p.torusMag (φ u) j := by
    intro u hu j
    unfold magField torusMag
    have hiff : u ∈ Ω₀ ↔ φ u ∈ p.Ω := (hΩ₀_mem u).trans (and_iff_right hu)
    by_cases h : φ u ∈ p.Ω
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hu' => h (hiff.mp hu')), ite_eq_right h]
  have hosc_le : magBoxOsc d R B₀ Ω₀ χ₀ ≤ p.torusBoxOsc R (cube M z) := by
    unfold magBoxOsc torusBoxOsc
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have hbij : ∑ x ∈ cube M z, (∑ y ∈ shifts d R,
        let x' : Sites d L := fun i => x i + (y i : ZMod L)
        if x' ∈ cube M z then ∑ j : Fin 3, (p.torusMag x' j - p.torusMag x j) ^ 2 else 0) =
        ∑ u ∈ B₀, (∑ y ∈ shifts d R,
          let x' : Sites d L := fun i => φ u i + (y i : ZMod L)
          if x' ∈ cube M z then ∑ j : Fin 3, (p.torusMag x' j - p.torusMag (φ u) j) ^ 2 else 0) := by
      symm
      exact Finset.sum_nbij' φ ψ hφ_mem hψ_mem hψφ hφψ (fun _ _ => rfl)
    rw [hbij]
    refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun y _ => ?_
    have hφ_add : (fun i => φ u i + (y i : ZMod L)) = φ (u + y) := by
      funext i; simp [φ, add_assoc]
    dsimp only
    rw [hφ_add]
    by_cases huy : u + y ∈ B₀
    · rw [ite_eq_left huy, ite_eq_left (hφ_mem (u + y) huy)]
      refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
      rw [hmag_eq (u + y) huy j, hmag_eq u hu j]
    · rw [ite_eq_right huy]
      split_ifs
      · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      · exact le_rfl
  have hlat_B₀ := hlat 0 M R hR4 hRM Ω₀ χ₀ (fun u _ => p.unit (φ u))
  change c_osc * min _ _ ≤ _ at hlat_B₀ ⊢
  rw [hB₀_def, hcard_in, hcard_out] at hlat_B₀
  exact hlat_B₀.trans hosc_le

/-- Equation (4.5) on `threeCube d L q a` when `3 * q ≤ L` and `4 ≤ R ≤ 3 * q`. -/
theorem torusBoxOsc_threeCube_lower (d : Dim) :
    ∃ c_osc : ℝ, 0 < c_osc ∧
      ∀ {L q : ℕ} [NeZero L], 0 < q → 3 * q ≤ L →
        ∀ (p : Pair d L) (a : Sites d L) (R : ℝ), 4 ≤ R → R ≤ 3 * (q : ℝ) →
          let Q3 := threeCube d L q a
          let v₀ := min (((Q3 ∩ p.Ω).card : ℝ) / R ^ d.toNat) (((Q3 \ p.Ω).card : ℝ) / R ^ d.toNat)
          c_osc * min v₀ (v₀ ^ ((d.toReal - 1) / d.toReal)) ≤ p.torusBoxOsc R Q3 := by
  obtain ⟨c_osc, hc, hcube⟩ := torusBoxOsc_cube_lower d
  refine ⟨c_osc, hc, fun {L q} _ hq h3q p a R hR4 hR3q => ?_⟩
  change c_osc * min _ _ ≤ _
  rw [threeCube_eq_cube hq h3q a]
  exact hcube p (stepBy q a fun _ => -1) (3 * q) h3q R hR4 (by exact_mod_cast (by push_cast; exact hR3q))

/-! ### Diagonal bounds on `p.Γ` and `ballKernel` and cell-by-cell density estimates -/

private lemma single_quad_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (k : ι) :
    let e : ι → ℂ := Pi.single k 1
    star e ⬝ᵥ M *ᵥ e = M k k := by
  intro e
  rw [dotProduct, Finset.sum_eq_single k]
  · simp only [e, Pi.star_apply, Pi.single_eq_same, star_one, one_mul, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro b _ hb; simp [e, Pi.single_eq_of_ne hb]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma gamma_diag_nonneg (x : Sites d L) (s : Fin 2) :
    0 ≤ (p.Γ (x, s) (x, s)).re := by
  let e : Orb d L → ℂ := Pi.single (x, s) 1
  have hnn := p.positive.re_dotProduct_nonneg e
  have hev : star e ⬝ᵥ p.Γ *ᵥ e = p.Γ (x, s) (x, s) := single_quad_eval p.Γ (x, s)
  rwa [hev, RCLike.re_to_complex] at hnn

lemma site_density_nonneg (x : Sites d L) :
    0 ≤ ∑ s : Fin 2, (p.Γ (x, s) (x, s)).re :=
  Finset.sum_nonneg fun s _ => p.gamma_diag_nonneg x s

lemma site_density_le_indicator (x : Sites d L) :
    ∑ s : Fin 2, (p.Γ (x, s) (x, s)).re ≤ if x ∈ p.Ω then 1 else 0 := by
  have hle : ∀ s : Fin 2, (p.Γ (x, s) (x, s)).re ≤ (spinProjection p.Ω p.χ (x, s) (x, s)).re := by
    intro s
    let e : Orb d L → ℂ := Pi.single (x, s) 1
    have hnn := p.cap.re_dotProduct_nonneg e
    have hev : star e ⬝ᵥ (spinProjection p.Ω p.χ - p.F * p.Fᴴ) *ᵥ e =
        spinProjection p.Ω p.χ (x, s) (x, s) - p.Γ (x, s) (x, s) := by
      rw [single_quad_eval]; rfl
    rw [hev, RCLike.re_to_complex, Complex.sub_re] at hnn
    linarith
  refine (Finset.sum_le_sum fun s _ => hle s).trans (le_of_eq ?_)
  by_cases hx : x ∈ p.Ω
  · rw [ite_eq_left hx, ← p.unit x]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [spinProjection, Matrix.of_apply, true_and, hx, ↓reduceIte, rankOneProj]
    rw [mul_comm, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  · rw [ite_eq_right hx]
    refine Finset.sum_eq_zero fun s _ => ?_
    simp [spinProjection, hx]

lemma ballKernel_diag_sum_re {R : ℝ} (_hR : 0 < R) {χ : Spinor}
    (hχ : ∑ s : Fin 2, ‖χ s‖ ^ 2 = 1) (x : Sites d L) :
    ∑ s : Fin 2, (ballKernel d L R χ (x, s) (x, s)).re = rhoStarConst d / R ^ d.toNat := by
  have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hwin0 : windowCoord (0 : ZMod L) = 0 := by
    unfold windowCoord
    rw [ZMod.val_zero, mul_zero, ite_eq_left hLpos]
    rfl
  have harg0 : (fun a : Fin d.toNat => (windowCoord (x a - x a) : ℝ) / R) = 0 := by
    funext a
    rw [sub_self, hwin0, Int.cast_zero, zero_div, Pi.zero_apply]
  have hterm : ∀ s : Fin 2,
      (ballKernel d L R χ (x, s) (x, s)).re = ‖χ s‖ ^ 2 * (rhoStarConst d / R ^ d.toNat) := by
    intro s
    unfold ballKernel
    simp only [Matrix.of_apply]
    rw [harg0, Sec7Palm.fermiKernel_zero_eq_rhoStar d]
    have hr1 : rankOneProj χ s s = ((‖χ s‖ ^ 2 : ℝ) : ℂ) := by
      simp only [rankOneProj, Matrix.of_apply]
      rw [mul_comm, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hr1, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div,
      Complex.ofReal_re, mul_div_assoc]
  simp_rw [hterm, ← Finset.sum_mul, hχ, one_mul]

/-- Weighted trace `Tr(g Γ) = ∑_x g(x) ∑_s Re Γ((x,s),(x,s))`. -/
def weightedTrace (g : Sites d L → ℝ) : ℝ :=
  ∑ x : Sites d L, g x * ∑ s : Fin 2, (p.Γ (x, s) (x, s)).re

/-- Smoothed cube hole density `u = Tr(χ_Q Γ χ_Q) / (ρ_* s₁^d)` with `s₁ = q / R`. -/
def cubeOcc {q : ℕ} (D : Grid d L q) (R : ℝ) (a : Sites d L) : ℝ :=
  p.weightedTrace (fun x => D.χ a x ^ 2) / (rhoStarConst d * ((q : ℝ) / R) ^ d.toNat)

/-- Smoothed `Ω`-fraction `u_Ω = s₁^(-d) ∫ χ_Q^2 1_Ω = (∑_{x ∈ Ω} χ_Q(x)^2) / q^d`. -/
def omegaOcc {q : ℕ} (D : Grid d L q) (a : Sites d L) : ℝ :=
  (∑ x ∈ p.Ω, D.χ a x ^ 2) / (q : ℝ) ^ d.toNat

/-- Bad-cell budget `∑_{K bad, K ∩ Y ≠ ∅} (1 + Tr(1_{B_K} Γ))`. -/
def badCells (R η : ℝ) (m : ℕ) (B : Sites d L → Finset (Sites d L))
    (Y : Finset (Sites d L)) : ℝ :=
  ∑ c ∈ (corners d L m).filter (fun c => (cube m c ∩ Y).Nonempty ∧ p.bad R η (B c)),
    (1 + p.localTrace (B c))

/-- Intersecting-cell charge for a separate low-exchange region. -/
def badCellsAt (Ω : Region d L) (R η : ℝ) (m : ℕ) (B : Sites d L → Finset (Sites d L))
    (Y : Finset (Sites d L)) : ℝ :=
  ∑ c ∈ (corners d L m).filter (fun c => (cube m c ∩ Y).Nonempty ∧ p.badAt Ω R η (B c)),
    (1 + p.localTrace (B c))

lemma localTrace_nonneg (Y : Finset (Sites d L)) : 0 ≤ p.localTrace Y :=
  Finset.sum_nonneg fun x _ => p.site_density_nonneg x

lemma localTrace_mono {Y₁ Y₂ : Finset (Sites d L)} (h : Y₁ ⊆ Y₂) :
    p.localTrace Y₁ ≤ p.localTrace Y₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ => p.site_density_nonneg x

lemma badCells_nonneg (R η : ℝ) (m : ℕ) (B : Sites d L → Finset (Sites d L))
    (Y : Finset (Sites d L)) : 0 ≤ p.badCells R η m B Y :=
  Finset.sum_nonneg fun c _ => add_nonneg zero_le_one (p.localTrace_nonneg (B c))

lemma omegaOcc_nonneg {q : ℕ} (D : Grid d L q) (a : Sites d L) :
    0 ≤ p.omegaOcc D a :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

lemma omegaOcc_le_one {q : ℕ} (D : Grid d L q) {a : Sites d L} (ha : a ∈ corners d L q) :
    p.omegaOcc D a ≤ 1 := by
  unfold omegaOcc
  have hq : (0 : ℝ) < (q : ℝ) ^ d.toNat := by have := D.positive; positivity
  rw [div_le_one hq, ← D.mass a ha]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

lemma cubeOcc_nonneg {q : ℕ} (D : Grid d L q) {R : ℝ} (hR : 0 < R) (a : Sites d L) :
    0 ≤ p.cubeOcc D R a := by
  have hρ := Sec1.rhoStarConst_pos d
  have hq := D.positive
  unfold cubeOcc weightedTrace
  refine div_nonneg (Finset.sum_nonneg fun x _ =>
    mul_nonneg (sq_nonneg _) (p.site_density_nonneg x)) (by positivity)

/-- On any full cell `K ⊆ B`, a weight `0 ≤ g ≤ 1` satisfies
`|∑_{x ∈ K} g(x) ρ_Γ(x) - (ρ_* / R^d) ∑_{x ∈ K} g(x)| ≤ η`. -/
lemma full_cell_gamma_sub_rhoStar_abs_le {R η : ℝ} (hR : 0 < R)
    {K B : Finset (Sites d L)} (hKB : K ⊆ B) (hfull : p.full R η B)
    {g : Sites d L → ℝ} (hg0 : ∀ x ∈ K, 0 ≤ g x) (hg1 : ∀ x ∈ K, g x ≤ 1) :
    |(∑ x ∈ K, g x * ∑ s : Fin 2, (p.Γ (x, s) (x, s)).re) -
        (rhoStarConst d / R ^ d.toNat) * (∑ x ∈ K, g x)| ≤ η := by
  obtain ⟨_, χ, hχ_unit, _, htn⟩ := hfull
  have hdiff_eq : (∑ x ∈ K, g x * ∑ s : Fin 2, (p.Γ (x, s) (x, s)).re) -
      (rhoStarConst d / R ^ d.toNat) * (∑ x ∈ K, g x) =
      ∑ x ∈ K, g x * ∑ s : Fin 2, ((p.Γ - ballKernel d L R χ) (x, s) (x, s)).re := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_comm (rhoStarConst d / R ^ d.toNat) (g x), ← mul_sub,
      ← ballKernel_diag_sum_re hR hχ_unit x, ← Finset.sum_sub_distrib]
    rfl
  rw [hdiff_eq]
  calc |∑ x ∈ K, g x * ∑ s : Fin 2, ((p.Γ - ballKernel d L R χ) (x, s) (x, s)).re|
      ≤ ∑ x ∈ K, |g x * ∑ s : Fin 2, ((p.Γ - ballKernel d L R χ) (x, s) (x, s)).re| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ K, ∑ s : Fin 2, |((p.Γ - ballKernel d L R χ) (x, s) (x, s)).re| := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [abs_mul, abs_of_nonneg (hg0 x hx)]
        calc g x * |∑ s : Fin 2, ((p.Γ - ballKernel d L R χ) (x, s) (x, s)).re|
            ≤ 1 * |∑ s : Fin 2, ((p.Γ - ballKernel d L R χ) (x, s) (x, s)).re| :=
              mul_le_mul_of_nonneg_right (hg1 x hx) (abs_nonneg _)
          _ ≤ ∑ s : Fin 2, |((p.Γ - ballKernel d L R χ) (x, s) (x, s)).re| := by
              rw [one_mul]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ B, ∑ s : Fin 2, |((block (d := d) B (p.Γ - ballKernel d L R χ)) (x, s) (x, s)).re| := by
        have h1 : ∑ x ∈ K, ∑ s : Fin 2, |((p.Γ - ballKernel d L R χ) (x, s) (x, s)).re| =
            ∑ x ∈ K, ∑ s : Fin 2,
              |((block (d := d) B (p.Γ - ballKernel d L R χ)) (x, s) (x, s)).re| := by
          refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun s _ => ?_
          have hxB := hKB hx
          simp [block, hxB]
        rw [h1]
        exact Finset.sum_le_sum_of_subset_of_nonneg hKB
          fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    _ ≤ ∑ i : Orb d L, |((block (d := d) B (p.Γ - ballKernel d L R χ)) i i).re| := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
          fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    _ ≤ Holes.matTraceNorm (block (d := d) B (p.Γ - ballKernel d L R χ)) :=
        sum_abs_diag_re_le_matTraceNorm _
    _ ≤ η := htn

/-- Finite-sum cell-by-cell comparison between `p.weightedTrace g` and
`(ρ_* / R^d) ∑_{x ∈ p.Ω} g x` for any weight `0 ≤ g ≤ 1` supported on `Y`. -/
theorem weightedTrace_sub_omega_bounds {R η : ℝ} (hR : 0 < R) (hη : 0 ≤ η)
    {m : ℕ} (hm : 0 < m) (hmL : m ∣ L)
    (B : Sites d L → Finset (Sites d L)) (hB : ∀ c ∈ corners d L m, cube m c ⊆ B c)
    (Y : Finset (Sites d L)) {g : Sites d L → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) (hgsupp : ∀ x, x ∉ Y → g x = 0) :
    let N_Y := (((corners d L m).filter fun c => (cube m c ∩ Y).Nonempty).card : ℝ)
    p.weightedTrace g - (rhoStarConst d / R ^ d.toNat) * (∑ x ∈ p.Ω, g x) ≤
      2 * η * N_Y + p.badCells R η m B Y ∧
    (rhoStarConst d / R ^ d.toNat) * (∑ x ∈ p.Ω, g x) - p.weightedTrace g ≤
      2 * η * N_Y + ((m : ℝ) / R) ^ d.toNat * p.badCells R η m B Y := by
  have hρ_pos := Sec1.rhoStarConst_pos d
  have hρ_lt := Sec1.rhoStar_lt_one d
  have hm_le_L : m ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) hmL
  let hΩ (x : Sites d L) : ℝ := if x ∈ p.Ω then g x else 0
  have hsum_Ω : (∑ x ∈ p.Ω, g x) = ∑ x : Sites d L, hΩ x := by
    dsimp [hΩ]; rw [Finset.sum_ite_mem, Finset.univ_inter]
  let cellDiff (c : Sites d L) : ℝ :=
    ∑ x ∈ cube m c, (g x * (∑ s : Fin 2, (p.Γ (x, s) (x, s)).re) -
      (rhoStarConst d / R ^ d.toNat) * hΩ x)
  have htot_eq : p.weightedTrace g - (rhoStarConst d / R ^ d.toNat) * (∑ x ∈ p.Ω, g x) =
      ∑ c ∈ corners d L m, cellDiff c := by
    unfold weightedTrace
    rw [hsum_Ω, Finset.mul_sum, ← Finset.sum_sub_distrib, sum_univ_eq_sum_cells hm hmL]
  let activeC := (corners d L m).filter fun c => (cube m c ∩ Y).Nonempty
  have hzero_off : ∀ c ∈ corners d L m, c ∉ activeC → cellDiff c = 0 := by
    intro c hc hnot
    have hemp : Disjoint (cube m c) Y := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hc, Finset.nonempty_iff_ne_empty.mpr hne⟩)
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxY : x ∉ Y := Finset.disjoint_left.mp hemp hx
    have hg_z := hgsupp x hxY
    simp [hΩ, hg_z]
  have hrestrict : ∑ c ∈ corners d L m, cellDiff c = ∑ c ∈ activeC, cellDiff c := by
    symm
    exact Finset.sum_subset (Finset.filter_subset _ _) fun c hc hnot => hzero_off c hc hnot
  have hrestrict_neg : ∑ c ∈ corners d L m, (-cellDiff c) = ∑ c ∈ activeC, (-cellDiff c) := by
    symm
    exact Finset.sum_subset (Finset.filter_subset _ _) fun c hc hnot => by
      rw [hzero_off c hc hnot, neg_zero]
  have hcell_Split : ∀ c,
      cellDiff c = (∑ x ∈ cube m c, g x * ∑ s : Fin 2, (p.Γ (x, s) (x, s)).re) -
        (rhoStarConst d / R ^ d.toNat) * (∑ x ∈ cube m c ∩ p.Ω, g x) := by
    intro c
    dsimp [cellDiff, hΩ]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_mem]
  have hγ_le_tr : ∀ c ∈ corners d L m,
      ∑ x ∈ cube m c, g x * ∑ s : Fin 2, (p.Γ (x, s) (x, s)).re ≤ p.localTrace (B c) := by
    intro c hc
    calc ∑ x ∈ cube m c, g x * ∑ s : Fin 2, (p.Γ (x, s) (x, s)).re
        ≤ ∑ x ∈ cube m c, 1 * ∑ s : Fin 2, (p.Γ (x, s) (x, s)).re :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hg1 x) (p.site_density_nonneg x)
      _ = p.localTrace (cube m c) := by simp [localTrace]
      _ ≤ p.localTrace (B c) := p.localTrace_mono (hB c hc)
  have hcell_bounds : ∀ c ∈ activeC,
      cellDiff c ≤ (if p.bad R η (B c) then 0 else 2 * η) +
        (if p.bad R η (B c) then 1 + p.localTrace (B c) else 0) ∧
      -cellDiff c ≤ (if p.bad R η (B c) then 0 else 2 * η) +
        ((m : ℝ) / R) ^ d.toNat * (if p.bad R η (B c) then 1 + p.localTrace (B c) else 0) := by
    intro c hcA
    have hc : c ∈ corners d L m := (Finset.mem_filter.mp hcA).1
    by_cases hfull : p.full R η (B c)
    · have hnbad : ¬ p.bad R η (B c) := fun hb => hb.1 hfull
      have hfull_abs := p.full_cell_gamma_sub_rhoStar_abs_le hR (hB c hc) hfull
        (fun x _ => hg0 x) (fun x _ => hg1 x)
      have hsdiff_le : (rhoStarConst d / R ^ d.toNat) * (∑ x ∈ cube m c \ p.Ω, g x) ≤ η := by
        have h1 : ∑ x ∈ cube m c \ p.Ω, g x ≤ ((B c \ p.Ω).card : ℝ) := by
          calc ∑ x ∈ cube m c \ p.Ω, g x ≤ ∑ _x ∈ cube m c \ p.Ω, (1 : ℝ) :=
                Finset.sum_le_sum fun x _ => hg1 x
            _ = ((cube m c \ p.Ω).card : ℝ) := by simp
            _ ≤ ((B c \ p.Ω).card : ℝ) := by
                exact_mod_cast Finset.card_le_card (Finset.sdiff_subset_sdiff (hB c hc)
                  (Finset.Subset.refl _))
        calc (rhoStarConst d / R ^ d.toNat) * (∑ x ∈ cube m c \ p.Ω, g x)
            ≤ (1 / R ^ d.toNat) * ((B c \ p.Ω).card : ℝ) :=
              mul_le_mul (div_le_div_of_nonneg_right hρ_lt.le (by positivity)) h1
                (Finset.sum_nonneg fun x _ => hg0 x) (by positivity)
          _ = ((B c \ p.Ω).card : ℝ) / R ^ d.toNat := one_div_mul_eq_div _ _
          _ ≤ η := hfull.1
      have hsplit_K : ∑ x ∈ cube m c, g x =
          (∑ x ∈ cube m c ∩ p.Ω, g x) + (∑ x ∈ cube m c \ p.Ω, g x) := by
        have hdisj : Disjoint (cube m c ∩ p.Ω) (cube m c \ p.Ω) := by
          rw [Finset.disjoint_left]
          intro z h1 h2
          exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        have hunion : (cube m c ∩ p.Ω) ∪ (cube m c \ p.Ω) = cube m c := by
          ext z
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          tauto
        rw [← Finset.sum_union hdisj, hunion]
      have hsdiff_nn : 0 ≤ (rhoStarConst d / R ^ d.toNat) * (∑ x ∈ cube m c \ p.Ω, g x) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hg0 x)
      have habs := abs_le.mp hfull_abs
      rw [hcell_Split c, ite_eq_right hnbad, ite_eq_right hnbad]
      rw [hsplit_K, mul_add] at habs
      exact ⟨by linarith, by linarith⟩
    · by_cases hemp : p.empty R η (B c)
      · have hnbad : ¬ p.bad R η (B c) := fun hb => hb.2 hemp
        have h1 : ∑ x ∈ cube m c, g x * ∑ s : Fin 2, (p.Γ (x, s) (x, s)).re ≤ η :=
          (hγ_le_tr c hc).trans hemp.2
        have h1_nn : 0 ≤ ∑ x ∈ cube m c, g x * ∑ s : Fin 2, (p.Γ (x, s) (x, s)).re :=
          Finset.sum_nonneg fun x _ => mul_nonneg (hg0 x) (p.site_density_nonneg x)
        have h2 : (rhoStarConst d / R ^ d.toNat) * (∑ x ∈ cube m c ∩ p.Ω, g x) ≤ η := by
          have hc_le : ∑ x ∈ cube m c ∩ p.Ω, g x ≤ ((B c ∩ p.Ω).card : ℝ) := by
            calc ∑ x ∈ cube m c ∩ p.Ω, g x ≤ ∑ _x ∈ cube m c ∩ p.Ω, (1 : ℝ) :=
                  Finset.sum_le_sum fun x _ => hg1 x
              _ = ((cube m c ∩ p.Ω).card : ℝ) := by simp
              _ ≤ ((B c ∩ p.Ω).card : ℝ) := by
                  exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_right (hB c hc))
          calc (rhoStarConst d / R ^ d.toNat) * (∑ x ∈ cube m c ∩ p.Ω, g x)
              ≤ (1 / R ^ d.toNat) * ((B c ∩ p.Ω).card : ℝ) :=
                mul_le_mul (div_le_div_of_nonneg_right hρ_lt.le (by positivity)) hc_le
                  (Finset.sum_nonneg fun x _ => hg0 x) (by positivity)
            _ = ((B c ∩ p.Ω).card : ℝ) / R ^ d.toNat := one_div_mul_eq_div _ _
            _ ≤ η := hemp.1
        have h2_nn : 0 ≤ (rhoStarConst d / R ^ d.toNat) * (∑ x ∈ cube m c ∩ p.Ω, g x) :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hg0 x)
        rw [hcell_Split c, ite_eq_right hnbad, ite_eq_right hnbad]
        exact ⟨by linarith, by linarith⟩
      · have hbad : p.bad R η (B c) := ⟨hfull, hemp⟩
        rw [hcell_Split c, ite_eq_left hbad, ite_eq_left hbad]
        have h1 := hγ_le_tr c hc
        have h1_nn : 0 ≤ ∑ x ∈ cube m c, g x * ∑ s : Fin 2, (p.Γ (x, s) (x, s)).re :=
          Finset.sum_nonneg fun x _ => mul_nonneg (hg0 x) (p.site_density_nonneg x)
        have h2_nn : 0 ≤ (rhoStarConst d / R ^ d.toNat) * (∑ x ∈ cube m c ∩ p.Ω, g x) :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hg0 x)
        have h2_hi : (rhoStarConst d / R ^ d.toNat) * (∑ x ∈ cube m c ∩ p.Ω, g x) ≤
            ((m : ℝ) / R) ^ d.toNat * (1 + p.localTrace (B c)) := by
          have hc_le : ∑ x ∈ cube m c ∩ p.Ω, g x ≤ (m : ℝ) ^ d.toNat := by
            calc ∑ x ∈ cube m c ∩ p.Ω, g x ≤ ∑ _x ∈ cube m c, (1 : ℝ) :=
                  (Finset.sum_le_sum fun x _ => hg1 x).trans
                    (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
                      fun _ _ _ => zero_le_one)
              _ = ((cube m c).card : ℝ) := by simp
              _ = (m : ℝ) ^ d.toNat := by rw [cube_card m hm_le_L c]; push_cast; rfl
          calc (rhoStarConst d / R ^ d.toNat) * (∑ x ∈ cube m c ∩ p.Ω, g x)
              ≤ (1 / R ^ d.toNat) * (m : ℝ) ^ d.toNat :=
                mul_le_mul (div_le_div_of_nonneg_right hρ_lt.le (by positivity)) hc_le
                  (Finset.sum_nonneg fun x _ => hg0 x) (by positivity)
            _ = ((m : ℝ) / R) ^ d.toNat * 1 := by rw [div_pow]; ring
            _ ≤ ((m : ℝ) / R) ^ d.toNat * (1 + p.localTrace (B c)) :=
                mul_le_mul_of_nonneg_left
                  (le_add_of_nonneg_right (p.localTrace_nonneg (B c))) (by positivity)
        exact ⟨by linarith, by linarith⟩
  have hbad_sum : ∑ c ∈ activeC, (if p.bad R η (B c) then 1 + p.localTrace (B c) else 0) =
      p.badCells R η m B Y := by
    unfold badCells
    rw [← Finset.sum_filter]
    congr 1
    ext c
    simp [activeC, Finset.mem_filter, and_assoc]
  have heta_sum : ∑ c ∈ activeC, (if p.bad R η (B c) then (0 : ℝ) else 2 * η) ≤
      2 * η * (activeC.card : ℝ) := by
    calc ∑ c ∈ activeC, (if p.bad R η (B c) then (0 : ℝ) else 2 * η)
        ≤ ∑ _c ∈ activeC, 2 * η :=
          Finset.sum_le_sum fun c _ => by split_ifs <;> linarith
      _ = 2 * η * (activeC.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  constructor
  · rw [htot_eq, hrestrict]
    calc ∑ c ∈ activeC, cellDiff c
        ≤ ∑ c ∈ activeC, ((if p.bad R η (B c) then 0 else 2 * η) +
            (if p.bad R η (B c) then 1 + p.localTrace (B c) else 0)) :=
          Finset.sum_le_sum fun c hc => (hcell_bounds c hc).1
      _ = (∑ c ∈ activeC, (if p.bad R η (B c) then 0 else 2 * η)) + p.badCells R η m B Y := by
          rw [Finset.sum_add_distrib, hbad_sum]
      _ ≤ 2 * η * (activeC.card : ℝ) + p.badCells R η m B Y :=
          add_le_add heta_sum le_rfl
  · have hneg_eq : (rhoStarConst d / R ^ d.toNat) * (∑ x ∈ p.Ω, g x) - p.weightedTrace g =
        ∑ c ∈ activeC, (-cellDiff c) := by
      rw [← hrestrict_neg, Finset.sum_neg_distrib, ← htot_eq]; ring
    rw [hneg_eq]
    calc ∑ c ∈ activeC, (-cellDiff c)
        ≤ ∑ c ∈ activeC, ((if p.bad R η (B c) then 0 else 2 * η) +
            ((m : ℝ) / R) ^ d.toNat *
              (if p.bad R η (B c) then 1 + p.localTrace (B c) else 0)) :=
          Finset.sum_le_sum fun c hc => (hcell_bounds c hc).2
      _ = (∑ c ∈ activeC, (if p.bad R η (B c) then 0 else 2 * η)) +
            ((m : ℝ) / R) ^ d.toNat * p.badCells R η m B Y := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hbad_sum]
      _ ≤ 2 * η * (activeC.card : ℝ) + ((m : ℝ) / R) ^ d.toNat * p.badCells R η m B Y :=
          add_le_add heta_sum le_rfl

/-- Cube-level smoothed density vs `Ω`-fraction inequality on `Q = cube q a`:
`u - u_Ω ≤ (2 * 30^d / ρ_*) η + badCells(3Q) / (ρ_* s₁^d)` and
`|u - u_Ω| ≤ (2 * 30^d / ρ_*) η + w^d * badCells(3Q) / (ρ_* s₁^d)` for `R / 8 ≤ m ≤ w * R`
and `w ≥ 1`, `s₁ = q / R ≥ 1`. -/
theorem cubeOcc_sub_omegaOcc_bounds {q m : ℕ} (D : Grid d L q)
    {a : Sites d L} (ha : a ∈ corners d L q)
    {R η w : ℝ} (hR : 0 < R) (hη : 0 ≤ η) (hw1 : 1 ≤ w)
    (hm : 0 < m) (hmL : m ∣ L) (hm_lo : R / 8 ≤ (m : ℝ)) (hm_hi : (m : ℝ) ≤ w * R)
    (hs₁ : 1 ≤ (q : ℝ) / R)
    (B : Sites d L → Finset (Sites d L)) (hB : ∀ c ∈ corners d L m, cube m c ⊆ B c) :
    let s₁ := (q : ℝ) / R
    p.cubeOcc D R a - p.omegaOcc D a ≤
      (2 * (30 : ℝ) ^ d.toNat / rhoStarConst d) * η +
        p.badCells R η m B (threeCube d L q a) / (rhoStarConst d * s₁ ^ d.toNat) ∧
    |p.cubeOcc D R a - p.omegaOcc D a| ≤
      (2 * (30 : ℝ) ^ d.toNat / rhoStarConst d) * η +
        (w ^ d.toNat / (rhoStarConst d * s₁ ^ d.toNat)) *
          p.badCells R η m B (threeCube d L q a) := by
  have hρ := Sec1.rhoStarConst_pos d
  set s₁ : ℝ := (q : ℝ) / R
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le zero_lt_one hs₁
  have hden_pos : 0 < rhoStarConst d * s₁ ^ d.toNat := by positivity
  have hg0 : ∀ x, 0 ≤ D.χ a x ^ 2 := fun _ => sq_nonneg _
  have hg1 : ∀ x, D.χ a x ^ 2 ≤ 1 := fun x => by
    obtain ⟨h0, h1⟩ := D.range a ha x
    nlinarith
  have hgsupp : ∀ x, x ∉ threeCube d L q a → D.χ a x ^ 2 = 0 := by
    intro x hx
    by_contra hne
    exact hx (supp_chi_subset_threeCube D ha (fun h0 => hne (by rw [h0, sq, mul_zero])))
  obtain ⟨hup, hdn⟩ := p.weightedTrace_sub_omega_bounds hR hη hm hmL B hB
    (threeCube d L q a) hg0 hg1 hgsupp
  have hN_le : (((corners d L m).filter fun c =>
      (cube m c ∩ threeCube d L q a).Nonempty).card : ℝ) ≤
      (30 : ℝ) ^ d.toNat * s₁ ^ d.toNat := by
    have h1 := cells_meeting_nearCube_le_scale (d := d) hm hmL hR hm_lo hs₁ 1 a
    have h30 : ((10 : ℝ) * (2 * ((1 : ℕ) : ℝ) + 1)) = 30 := by norm_num
    dsimp only [threeCube, s₁]
    rwa [h30] at h1
  have hdiff_id : p.cubeOcc D R a - p.omegaOcc D a =
      (p.weightedTrace (fun x => D.χ a x ^ 2) -
        (rhoStarConst d / R ^ d.toNat) * (∑ x ∈ p.Ω, D.χ a x ^ 2)) /
        (rhoStarConst d * s₁ ^ d.toNat) := by
    unfold cubeOcc omegaOcc
    dsimp [s₁]
    rw [sub_div, div_pow]
    congr 1
    field_simp [hR.ne', hρ.ne']
  have h2η_nn : 0 ≤ 2 * η := by linarith
  have hup' : p.cubeOcc D R a - p.omegaOcc D a ≤
      (2 * (30 : ℝ) ^ d.toNat / rhoStarConst d) * η +
        p.badCells R η m B (threeCube d L q a) / (rhoStarConst d * s₁ ^ d.toNat) := by
    rw [hdiff_id]
    have h2 : p.weightedTrace (fun x => D.χ a x ^ 2) -
        (rhoStarConst d / R ^ d.toNat) * (∑ x ∈ p.Ω, D.χ a x ^ 2) ≤
        2 * η * ((30 : ℝ) ^ d.toNat * s₁ ^ d.toNat) +
          p.badCells R η m B (threeCube d L q a) :=
      hup.trans (add_le_add (mul_le_mul_of_nonneg_left hN_le h2η_nn) le_rfl)
    refine (div_le_div_of_nonneg_right h2 hden_pos.le).trans (le_of_eq ?_)
    have hs1_ne : s₁ ^ d.toNat ≠ 0 := (pow_pos hs₁_pos _).ne'
    field_simp [hρ.ne', hs1_ne]
  refine ⟨hup', abs_le.mpr ⟨?_, ?_⟩⟩
  · have hmw : ((m : ℝ) / R) ^ d.toNat ≤ w ^ d.toNat :=
      pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hR).mpr hm_hi) _
    have h2 : (rhoStarConst d / R ^ d.toNat) * (∑ x ∈ p.Ω, D.χ a x ^ 2) -
        p.weightedTrace (fun x => D.χ a x ^ 2) ≤
        2 * η * ((30 : ℝ) ^ d.toNat * s₁ ^ d.toNat) +
          w ^ d.toNat * p.badCells R η m B (threeCube d L q a) :=
      hdn.trans (add_le_add (mul_le_mul_of_nonneg_left hN_le h2η_nn)
        (mul_le_mul_of_nonneg_right hmw (p.badCells_nonneg R η m B _)))
    have h3 : -(p.cubeOcc D R a - p.omegaOcc D a) ≤
        (2 * (30 : ℝ) ^ d.toNat / rhoStarConst d) * η +
          (w ^ d.toNat / (rhoStarConst d * s₁ ^ d.toNat)) *
            p.badCells R η m B (threeCube d L q a) := by
      have hneg_id : -(p.cubeOcc D R a - p.omegaOcc D a) =
          ((rhoStarConst d / R ^ d.toNat) * (∑ x ∈ p.Ω, D.χ a x ^ 2) -
            p.weightedTrace (fun x => D.χ a x ^ 2)) /
            (rhoStarConst d * s₁ ^ d.toNat) := by
        rw [hdiff_id, ← neg_div, neg_sub]
      rw [hneg_id]
      refine (div_le_div_of_nonneg_right h2 hden_pos.le).trans (le_of_eq ?_)
      have hs1_ne : s₁ ^ d.toNat ≠ 0 := (pow_pos hs₁_pos _).ne'
      field_simp [hρ.ne', hs1_ne]
    linarith
  · refine hup'.trans (add_le_add le_rfl ?_)
    have hw_pow : (1 : ℝ) ≤ w ^ d.toNat := one_le_pow₀ hw1
    have hbad_nn := p.badCells_nonneg R η m B (threeCube d L q a)
    have h1 : p.badCells R η m B (threeCube d L q a) ≤
        w ^ d.toNat * p.badCells R η m B (threeCube d L q a) :=
      le_mul_of_one_le_left hbad_nn hw_pow
    refine (div_le_div_of_nonneg_right h1 hden_pos.le).trans (le_of_eq ?_)
    ring

/-- Finite-sum cell-by-cell empty-cell volume inequality (core of Lemma 4.5):
for any weight `0 ≤ g ≤ 1` supported on `Y`, the weighted volume of empty cells is bounded by
`∑_x g(x) (ρ_*/R^d - ρ_Γ(x)) + η * #{cells meeting Y} + badCells(Y)`. -/
theorem empty_cells_weighted_le {Ω : Region d L} (hΩ : Ω ⊆ p.Ω) {R η : ℝ} (hR : 0 < R) (hη : 0 ≤ η)
    {m : ℕ} (hm : 0 < m) (hmL : m ∣ L)
    (B : Sites d L → Finset (Sites d L)) (hB : ∀ c ∈ corners d L m, cube m c ⊆ B c)
    (Y : Finset (Sites d L)) {g : Sites d L → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) (hgsupp : ∀ x, x ∉ Y → g x = 0) :
    (rhoStarConst d / R ^ d.toNat) *
        (∑ c ∈ (corners d L m).filter (fun c => p.emptyAt Ω R η (B c)), ∑ x ∈ cube m c, g x) ≤
      ((rhoStarConst d / R ^ d.toNat) * (∑ x : Sites d L, g x) - p.weightedTrace g) +
        η * (((corners d L m).filter fun c => (cube m c ∩ Y).Nonempty).card : ℝ) +
        p.badCellsAt Ω R η m B Y := by
  let activeC := (corners d L m).filter fun c => (cube m c ∩ Y).Nonempty
  let cellVal (c : Sites d L) : ℝ :=
    ∑ x ∈ cube m c, g x * (rhoStarConst d / R ^ d.toNat - ∑ s : Fin 2, (p.Γ (x, s) (x, s)).re)
  have hzero_g : ∀ c ∈ corners d L m, c ∉ activeC → ∀ x ∈ cube m c, g x = 0 := by
    intro c hc hnot x hx
    have hemp : Disjoint (cube m c) Y := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hc, Finset.nonempty_iff_ne_empty.mpr hne⟩)
    exact hgsupp x (Finset.disjoint_left.mp hemp hx)
  have htot_eq : (rhoStarConst d / R ^ d.toNat) * (∑ x : Sites d L, g x) - p.weightedTrace g =
      ∑ c ∈ activeC, cellVal c := by
    unfold weightedTrace
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have h1 : (∑ x : Sites d L, ((rhoStarConst d / R ^ d.toNat) * g x -
        g x * ∑ s : Fin 2, (p.Γ (x, s) (x, s)).re)) =
        ∑ c ∈ corners d L m, cellVal c := by
      rw [sum_univ_eq_sum_cells hm hmL]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => by ring
    rw [h1]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun c hc hnot => ?_
    exact Finset.sum_eq_zero fun x hx => by simp [hzero_g c hc hnot x hx]
  have hemp_restrict :
      (∑ c ∈ (corners d L m).filter (fun c => p.emptyAt Ω R η (B c)), ∑ x ∈ cube m c, g x) =
      ∑ c ∈ activeC, if p.emptyAt Ω R η (B c) then ∑ x ∈ cube m c, g x else 0 := by
    rw [← Finset.sum_filter]
    have hsub : activeC.filter (fun c => p.emptyAt Ω R η (B c)) ⊆
        (corners d L m).filter (fun c => p.emptyAt Ω R η (B c)) := by
      intro c hc
      simp only [activeC, Finset.mem_filter] at hc ⊢
      exact ⟨hc.1.1, hc.2⟩
    symm
    refine Finset.sum_subset hsub fun c hc hnot => ?_
    obtain ⟨hc_cor, hce⟩ := Finset.mem_filter.mp hc
    have hnotA : c ∉ activeC := fun hA => hnot (Finset.mem_filter.mpr ⟨hA, hce⟩)
    exact Finset.sum_eq_zero fun x hx => hzero_g c hc_cor hnotA x hx
  have hcell_lo : ∀ c ∈ activeC,
      (rhoStarConst d / R ^ d.toNat) * (if p.emptyAt Ω R η (B c) then ∑ x ∈ cube m c, g x else 0) ≤
        cellVal c + (if p.badAt Ω R η (B c) then 0 else η) +
          (if p.badAt Ω R η (B c) then 1 + p.localTrace (B c) else 0) := by
    intro c hcA
    have hc : c ∈ corners d L m := (Finset.mem_filter.mp hcA).1
    have hcv_split : cellVal c =
        (rhoStarConst d / R ^ d.toNat) * (∑ x ∈ cube m c, g x) -
          ∑ x ∈ cube m c, g x * ∑ s : Fin 2, (p.Γ (x, s) (x, s)).re := by
      dsimp [cellVal]
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm]
    have hγ_tr : ∑ x ∈ cube m c, g x * ∑ s : Fin 2, (p.Γ (x, s) (x, s)).re ≤ p.localTrace (B c) := by
      calc ∑ x ∈ cube m c, g x * ∑ s : Fin 2, (p.Γ (x, s) (x, s)).re
          ≤ ∑ x ∈ cube m c, 1 * ∑ s : Fin 2, (p.Γ (x, s) (x, s)).re :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hg1 x) (p.site_density_nonneg x)
        _ = p.localTrace (cube m c) := by simp [localTrace]
        _ ≤ p.localTrace (B c) := p.localTrace_mono (hB c hc)
    by_cases hemp : p.emptyAt Ω R η (B c)
    · have hnbad : ¬ p.badAt Ω R η (B c) := fun hb => hb.2 hemp
      rw [ite_eq_left hemp, ite_eq_right hnbad, ite_eq_right hnbad, hcv_split]
      have hle_η : ∑ x ∈ cube m c, g x * ∑ s : Fin 2, (p.Γ (x, s) (x, s)).re ≤ η :=
        hγ_tr.trans hemp.2
      linarith
    · rw [ite_eq_right hemp, mul_zero]
      by_cases hfull : p.fullAt Ω R η (B c)
      · have hnbad : ¬ p.badAt Ω R η (B c) := fun hb => hb.1 hfull
        rw [ite_eq_right hnbad, ite_eq_right hnbad, hcv_split]
        have habs := abs_le.mp (p.full_cell_gamma_sub_rhoStar_abs_le hR (hB c hc) (p.full_of_fullAt hΩ hR hfull)
          (fun x _ => hg0 x) (fun x _ => hg1 x))
        linarith
      · have hbad : p.badAt Ω R η (B c) := ⟨hfull, hemp⟩
        rw [ite_eq_left hbad, ite_eq_left hbad, hcv_split]
        have hg_nn : 0 ≤ (rhoStarConst d / R ^ d.toNat) * (∑ x ∈ cube m c, g x) := by
          have := Sec1.rhoStarConst_pos d
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hg0 x)
        linarith
  rw [hemp_restrict, Finset.mul_sum, htot_eq]
  have hbad_sum : ∑ c ∈ activeC, (if p.badAt Ω R η (B c) then 1 + p.localTrace (B c) else 0) =
      p.badCellsAt Ω R η m B Y := by
    unfold badCellsAt
    rw [← Finset.sum_filter]
    congr 1; ext c; simp [activeC, Finset.mem_filter, and_assoc]
  have heta_sum : ∑ c ∈ activeC, (if p.badAt Ω R η (B c) then (0 : ℝ) else η) ≤
      η * (activeC.card : ℝ) := by
    calc ∑ c ∈ activeC, (if p.badAt Ω R η (B c) then (0 : ℝ) else η)
        ≤ ∑ _c ∈ activeC, η := Finset.sum_le_sum fun c _ => by split_ifs <;> linarith
      _ = η * (activeC.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc ∑ c ∈ activeC, (rhoStarConst d / R ^ d.toNat) *
        (if p.emptyAt Ω R η (B c) then ∑ x ∈ cube m c, g x else 0)
      ≤ ∑ c ∈ activeC, (cellVal c + (if p.badAt Ω R η (B c) then 0 else η) +
          (if p.badAt Ω R η (B c) then 1 + p.localTrace (B c) else 0)) :=
        Finset.sum_le_sum hcell_lo
    _ = (∑ c ∈ activeC, cellVal c) +
          (∑ c ∈ activeC, (if p.badAt Ω R η (B c) then 0 else η)) + p.badCellsAt Ω R η m B Y := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hbad_sum]
    _ ≤ (∑ c ∈ activeC, cellVal c) + η * (activeC.card : ℝ) + p.badCellsAt Ω R η m B Y :=
        add_le_add (add_le_add le_rfl heta_sum) le_rfl

end Pair
end WeakExchange
