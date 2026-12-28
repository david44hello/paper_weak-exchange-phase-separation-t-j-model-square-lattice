-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.OutsideCut
public import WeakExchange.Grid
public import WeakExchange.Leaf
public import WeakExchange.Neighbors
public import WeakExchange.SingleSpin
public import HubbardCoexistence.Phys.PhaseMeasure.Cells
public import HubbardCoexistence.Phys.PhaseMeasure.Hopping
public import HubbardCoexistence.Phys.PhaseMeasure.Abstract
public import HubbardDoping.Main.Bridge
public import HubbardDoping.Body.Cells
import Mathlib

/-!
# Exterior spin and density labels (Section 4.3)

Constructs the selective cell-exchange readings on the non-void zone `𝒴` (`nonVoidZone`),
the spin-label resolution over `allMeasure`, and the actual one-body density pairs
`rawPair` (`(Γ_σ, P_σ)` with `Ω = Λ`) and `truncPair` (`(1_{Ω_σ} Γ_σ 1_{Ω_σ}, 1_{Ω_σ} P_σ)`)
attached to a physical state `f : Wave d L`.

Proves:
* Every hole of a `Grid.allowed` state lies in `nonVoidZone d L q u`, and when `2 * l ≤ q ≤ L`
  every cell containing a hole is selectively read (`fullCell_hole_isReadCell`).
* Selective cell-exchange measurement commutes with all hole-set observables (`HoleFun`),
  conserving norm, hole sector, `Grid.fits` support, `occupation`, and `weightedOccupation`,
  while concentrating cell singlets near `readAngle` on every read cell `D ⊆ 𝒴`.
* `HubbardDoping.Body.pauli_bound` and `SingleSpin.posSemidefFactor` yield genuine `Pair d L`
  instances `rawPair` and `truncPair` whose weighted site traces equal the conditional hole
  block counts (`rawPair_weighted_trace_eq`), inheriting all leaf occupancy bounds pointwise
  on every outcome of positive weight.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace Outside

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.PhaseMeasure
open HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open HubbardTexture (sq2)
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

/-! ### Part 1: Non-void zone `𝒴` and grid-cell containment -/

section NonVoidZone

variable {d : Dim} {L q : ℕ} [NeZero L]

lemma dim_toReal_eq_nat (d : Dim) : d.toReal = (d.toNat : ℝ) := by
  cases d <;> norm_num [Dim.toReal, Dim.toNat]

/-- Cube corners of `corners d L q` whose leaf kind is not `.void`. -/
def nonVoidCubes (d : Dim) (L q : ℕ) [NeZero L] (u : Sites d L → Kind) :
    Finset (Sites d L) :=
  (corners d L q).filter fun c => u c ≠ .void

/-- The non-void zone `𝒴 = ⋃_{u(Q) ≠ void} Q⁺` of Section 4.3, where `Q⁺ = enlarged d L q c`. -/
def nonVoidZone (d : Dim) (L q : ℕ) [NeZero L] (u : Sites d L → Kind) : Region d L :=
  (nonVoidCubes d L q u).biUnion (enlarged d L q)

/-- Unique `q`-grid corner containing site `x` when `0 < q` and `q ∣ L`. -/
def siteCorner (q : ℕ) (x : Sites d L) : Sites d L :=
  fun j => ((((x j).val / q) * q : ℕ) : ZMod L)

lemma siteCorner_mem_corners (_hq : 0 < q) (x : Sites d L) :
    siteCorner q x ∈ corners d L q := by
  rw [corners, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun j => ?_⟩
  have hle : ((x j).val / q) * q ≤ (x j).val := Nat.div_mul_le_self _ _
  have hlt : ((x j).val / q) * q < L := lt_of_le_of_lt hle (ZMod.val_lt (x j))
  simp only [siteCorner, ZMod.val_natCast_of_lt hlt]
  exact dvd_mul_left q ((x j).val / q)

lemma mem_cube_siteCorner (hq : 0 < q) (x : Sites d L) :
    x ∈ cube q (siteCorner q x) := by
  rw [cube, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun j => ?_⟩
  have hle : ((x j).val / q) * q ≤ (x j).val := Nat.div_mul_le_self _ _
  have hmod_lt : (x j).val % q < q := Nat.mod_lt _ hq
  have hmod_L : (x j).val % q < L :=
    lt_of_le_of_lt (Nat.mod_le (x j).val q) (ZMod.val_lt (x j))
  have hdiff : x j - siteCorner q x j = (((x j).val % q : ℕ) : ZMod L) := by
    have hdiv := (Nat.div_add_mod (x j).val q).symm
    have hcast : ((x j).val : ZMod L) =
        ((((x j).val / q) * q : ℕ) : ZMod L) + (((x j).val % q : ℕ) : ZMod L) := by
      rw [← Nat.cast_add, mul_comm ((x j).val / q) q, ← hdiv]
    rw [ZMod.natCast_zmod_val] at hcast
    dsimp only [siteCorner]
    linear_combination hcast
  rw [hdiff, ZMod.val_natCast_of_lt hmod_L]
  exact hmod_lt

lemma cube_subset_enlarged {c : Sites d L} (hc : c ∈ corners d L q) :
    cube q c ⊆ enlarged d L q c := by
  intro x hx
  rw [enlarged, Finset.mem_biUnion]
  refine ⟨c, Finset.mem_filter.mpr ⟨hc, ?_⟩, hx⟩
  simp [torusMaxDist]

lemma enlarged_card_le (hq : 0 < q) (hL : q ∣ L) {z : Sites d L}
    (hz : z ∈ corners d L q) :
    (enlarged d L q z).card ≤ (3 * q) ^ d.toNat := by
  have hsub : ((corners d L q).filter fun a => torusMaxDist a z ≤ q) ⊆
      neighborhood d q 1 z := by
    intro a ha
    obtain ⟨ha_c, ha_d⟩ := Finset.mem_filter.mp ha
    have hnear : near (d := d) q 1 a z := by simpa [near] using ha_d
    obtain ⟨k, hk, rfl⟩ := near_offset hq hL ha_c hz hnear
    exact Finset.mem_image.mpr ⟨k, Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_Icc.mpr (hk i), rfl⟩
  have hcube_le : ∀ a : Sites d L, (cube q a).card ≤ q ^ d.toNat := by
    intro a
    let S : Fin d.toNat → Finset (ZMod L) :=
      fun j => (Finset.range q).image fun r : ℕ => a j + (r : ZMod L)
    have hsub_c : cube q a ⊆ Fintype.piFinset S := by
      intro x hx
      rw [Fintype.mem_piFinset]
      intro j
      have hxj := (Finset.mem_filter.mp hx).2 j
      refine Finset.mem_image.mpr ⟨(x j - a j).val, Finset.mem_range.mpr hxj, ?_⟩
      rw [ZMod.natCast_zmod_val]; ring
    have hprod_le : ∀ u : Finset (Fin d.toNat), ∏ j ∈ u, (S j).card ≤ ∏ _j ∈ u, q := by
      intro u
      induction u using Finset.induction_on with
      | empty => simp
      | @insert j u hj ih =>
        rw [Finset.prod_insert hj, Finset.prod_insert hj]
        exact Nat.mul_le_mul (Finset.card_image_le.trans (by simp)) ih
    calc
      (cube q a).card ≤ (Fintype.piFinset S).card := Finset.card_le_card hsub_c
      _ = ∏ j : Fin d.toNat, (S j).card := Fintype.card_piFinset S
      _ ≤ ∏ _j : Fin d.toNat, q := hprod_le Finset.univ
      _ = q ^ d.toNat := by simp
  calc
    (enlarged d L q z).card
      ≤ ∑ a ∈ (corners d L q).filter (fun a => torusMaxDist a z ≤ q), (cube q a).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ (corners d L q).filter (fun a => torusMaxDist a z ≤ q), q ^ d.toNat :=
        Finset.sum_le_sum fun a _ => hcube_le a
    _ = ((corners d L q).filter (fun a => torusMaxDist a z ≤ q)).card * q ^ d.toNat := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (neighborhood d q 1 z).card * q ^ d.toNat :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ 3 ^ d.toNat * q ^ d.toNat :=
        Nat.mul_le_mul_right _ (by simpa using neighborhood_card (d := d) (q := q) (r := 1) z)
    _ = (3 * q) ^ d.toNat := (Nat.mul_pow 3 q d.toNat).symm

/-- Volume bound `|𝒴| ≤ (3 q)^d #nonVoidCubes`. -/
lemma nonVoidZone_card_le (hq : 0 < q) (hL : q ∣ L) (u : Sites d L → Kind) :
    (nonVoidZone d L q u).card ≤ (nonVoidCubes d L q u).card * (3 * q) ^ d.toNat := by
  calc
    (nonVoidZone d L q u).card
      ≤ ∑ c ∈ nonVoidCubes d L q u, (enlarged d L q c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ nonVoidCubes d L q u, (3 * q) ^ d.toNat :=
        Finset.sum_le_sum fun c hc => enlarged_card_le hq hL (Finset.mem_filter.mp hc).1
    _ = (nonVoidCubes d L q u).card * (3 * q) ^ d.toNat := by rw [Finset.sum_const, smul_eq_mul]

/-- Any point within coordinate offset `≤ q` of `x ∈ cube q c` (`c ∈ corners d L q`, `q ≤ L`)
belongs to `enlarged d L q c`. -/
lemma mem_enlarged_of_offset {c x y : Sites d L} (hc : c ∈ corners d L q)
    (_hq : 0 < q) (hL : q ∣ L) (hqL : q ≤ L) (hx : x ∈ cube q c)
    (u_off : Fin d.toNat → ℤ) (hu_off : ∀ j, |u_off j| ≤ (q : ℤ))
    (hy : y = x + fun j => (u_off j : ZMod L)) :
    y ∈ enlarged d L q c := by
  let r : Fin d.toNat → ℕ := fun j => (x j - c j).val
  have hr_lt : ∀ j, r j < q := fun j => (Finset.mem_filter.mp hx).2 j
  have hxr : ∀ j, x j = c j + (r j : ZMod L) := fun j => by
    dsimp only [r]
    rw [ZMod.natCast_zmod_val]; ring
  let m : Fin d.toNat → ℤ := fun j => (r j : ℤ) + u_off j
  let k : Fin d.toNat → ℤ := fun j =>
    if m j < 0 then -1 else if m j < (q : ℤ) then 0 else 1
  have hk_bd : ∀ j, -(1 : ℤ) ≤ k j ∧ k j ≤ 1 := fun j => by
    dsimp only [k]; split_ifs <;> omega
  let c' := stepBy q c k
  have hc'_c : c' ∈ corners d L q := step_corner hL hc k
  have hc'_d : torusMaxDist c' c ≤ q := by
    simpa [near] using step_distance (d := d) (q := q) (r := 1) c hk_bd
  have hy_cube : y ∈ cube q c' := by
    rw [cube, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun j => ?_⟩
    let rem : ℕ := (m j - (q : ℤ) * k j).toNat
    have hm_lo : -(q : ℤ) ≤ m j := by
      have := (abs_le.mp (hu_off j)).1
      dsimp only [m]; omega
    have hm_hi : m j < 2 * (q : ℤ) := by
      have := (abs_le.mp (hu_off j)).2
      have := hr_lt j
      dsimp only [m]; omega
    have hrem_bounds : 0 ≤ m j - (q : ℤ) * k j ∧ m j - (q : ℤ) * k j < (q : ℤ) := by
      dsimp only [k]
      split_ifs with h1 h2
      · constructor <;> omega
      · constructor <;> omega
      · constructor <;> omega
    have hrem_lt_q : rem < q := by
      dsimp only [rem]; omega
    have hrem_lt_L : rem < L := lt_of_lt_of_le hrem_lt_q hqL
    have hy_diff : y j - c' j = (rem : ZMod L) := by
      have hint : (rem : ℤ) = m j - (q : ℤ) * k j := Int.toNat_of_nonneg hrem_bounds.1
      have hcast : ((rem : ℕ) : ZMod L) = ((rem : ℤ) : ZMod L) := by simp
      rw [hcast, hint, hy]
      simp only [Pi.add_apply, hxr j, c', stepBy, m, Int.cast_sub, Int.cast_add,
        Int.cast_mul, Int.cast_natCast]
      ring
    rw [hy_diff, ZMod.val_natCast_of_lt hrem_lt_L]
    exact hrem_lt_q
  exact Finset.mem_biUnion.mpr ⟨c', Finset.mem_filter.mpr ⟨hc'_c, hc'_d⟩, hy_cube⟩

/-- When `1 ≤ l`, `2 * l ≤ q`, and `q ≤ L`, the entire cell `fullCell l v (cellIdx l v x)`
containing `x ∈ cube q c` (`c ∈ corners d L q`) lies inside `enlarged d L q c`. -/
lemma fullCell_subset_enlarged_of_mem_cube {l : ℕ} {v c x : Sites d L}
    (hc : c ∈ corners d L q) (hq : 0 < q) (hL : q ∣ L)
    (hl : 1 ≤ l) (h2l : 2 * l ≤ q) (hqL : q ≤ L) (hx : x ∈ cube q c) :
    fullCell l v (cellIdx l v x) ⊆ enlarged d L q c := by
  intro y hy
  have hlL : l ≤ L := by omega
  have hsame : cellIdx l v x = cellIdx l v y := (Finset.mem_filter.mp hy).2.symm
  obtain ⟨u_off, hu_off, hy_eq⟩ := near_of_same_cell l hl hlL v x y hsame
  exact mem_enlarged_of_offset hc hq hL hqL hx u_off
    (fun j => (hu_off j).trans (by exact_mod_cast h2l)) hy_eq

/-- Every hole in a configuration `X` satisfying `D.fits J b (u a) a X` across `corners d L q`
belongs to `cube q (siteCorner q x)` for a non-void corner, and hence to `nonVoidZone d L q u`. -/
lemma hole_mem_nonVoidZone (D : Grid d L q) {J b : ℝ} {u : Sites d L → Kind}
    {X : Finset (Sites d L)} (hfits : ∀ a ∈ corners d L q, D.fits J b (u a) a X)
    {x : Sites d L} (hx : x ∈ X) :
    siteCorner q x ∈ nonVoidCubes d L q u ∧ x ∈ nonVoidZone d L q u := by
  have hc : siteCorner q x ∈ corners d L q := siteCorner_mem_corners D.positive x
  have hxc : x ∈ cube q (siteCorner q x) := mem_cube_siteCorner D.positive x
  have hnv : u (siteCorner q x) ≠ .void := by
    intro hvoid
    have hfit_c := hfits (siteCorner q x) hc
    rw [hvoid] at hfit_c
    exact Finset.disjoint_left.mp (D.void_empty hc hfit_c) hxc hx
  have hc_nv : siteCorner q x ∈ nonVoidCubes d L q u :=
    Finset.mem_filter.mpr ⟨hc, hnv⟩
  exact ⟨hc_nv, Finset.mem_biUnion.mpr ⟨siteCorner q x, hc_nv, cube_subset_enlarged hc hxc⟩⟩

lemma occupation_compl_nonVoidZone_eq_zero (D : Grid d L q) {J b : ℝ}
    {u : Sites d L → Kind} {f : Wave d L}
    (hfits : ∀ η, f η ≠ 0 → ∀ a ∈ corners d L q, D.fits J b (u a) a (holes η)) :
    occupation d (nonVoidZone d L q u)ᶜ f = 0 := by
  unfold occupation
  refine Finset.sum_eq_zero fun η _ => ?_
  by_cases hf0 : f η = 0
  · simp [hf0]
  · have hemp : holes η ∩ (nonVoidZone d L q u)ᶜ = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_compl, Finset.notMem_empty, iff_false, not_and]
      intro hx
      exact not_not.mpr (hole_mem_nonVoidZone D (hfits η hf0) hx).2
    simp [hemp]

end NonVoidZone

/-! ### Part 2: Selective cell-exchange readings and `HoleFun` commutation -/

section SelectiveReading

variable {d : Dim} {L l N_read : ℕ} [NeZero L]

/-- Cell `i` is selectively read when it is nonempty and completely contained in `Y_zone`. -/
def isReadCell (d : Dim) (L l : ℕ) [NeZero L] (v : Sites d L)
    (Y_zone : Region d L) (i : Sites d L) : Prop :=
  (fullCell l v i).Nonempty ∧ fullCell l v i ⊆ Y_zone

instance instDecidablePredIsReadCell (d : Dim) (L l : ℕ) [NeZero L]
    (v : Sites d L) (Y_zone : Region d L) :
    DecidablePred (isReadCell d L l v Y_zone) :=
  fun i => by unfold isReadCell; infer_instance

lemma fullCell_hole_isReadCell {q : ℕ} (D : Grid d L q) {J b : ℝ}
    {u : Sites d L → Kind} {X : Finset (Sites d L)}
    (hfits : ∀ a ∈ corners d L q, D.fits J b (u a) a X)
    (hl : 1 ≤ l) (h2l : 2 * l ≤ q) (hqL : q ≤ L)
    (v : Sites d L) {x : Sites d L} (hx : x ∈ X) :
    isReadCell d L l v (nonVoidZone d L q u) (cellIdx l v x) := by
  obtain ⟨hc_nv, _⟩ := hole_mem_nonVoidZone D hfits hx
  have hc : siteCorner q x ∈ corners d L q := (Finset.mem_filter.mp hc_nv).1
  have hxc : x ∈ cube q (siteCorner q x) := mem_cube_siteCorner D.positive x
  refine ⟨⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩, ?_⟩
  intro y hy
  exact Finset.mem_biUnion.mpr ⟨siteCorner q x, hc_nv,
    fullCell_subset_enlarged_of_mem_cube hc D.positive D.divides hl h2l hqL hxc hy⟩

/-- Exchange weights of `fullCell l v i`, normalized by `2 * d * |fullCell l v i|`. -/
def cellExWt (d : Dim) (L l : ℕ) [NeZero L] (v i x y : Sites d L) : ℝ :=
  if (torusGraph d.toNat L).Adj x y ∧ cellIdx l v x = i ∧ cellIdx l v y = i then
    1 / (2 * d.toReal * ((fullCell l v i).card : ℝ))
  else 0

/-- Selective exchange weights: `cellExWt` on read cells `D ⊆ Y_zone`, and `0` otherwise. -/
def selCellWt (d : Dim) (L l : ℕ) [NeZero L] (v : Sites d L)
    (Y_zone : Region d L) (i x y : Sites d L) : ℝ :=
  if isReadCell d L l v Y_zone i then cellExWt d L l v i x y else 0

/-- Selective cell-exchange operator measured in Section 4.3. -/
def selCellOp (d : Dim) (L l : ℕ) [NeZero L] (v : Sites d L)
    (Y_zone : Region d L) (i : Sites d L) :
    Amp (Sites d L) →L[ℂ] Amp (Sites d L) :=
  exOp (selCellWt d L l v Y_zone i)

lemma cellExWt_nonneg (v i x y : Sites d L) :
    0 ≤ cellExWt d L l v i x y := by
  have hd := Sec1.dim_toReal_pos d
  unfold cellExWt
  split_ifs <;> positivity

lemma selCellWt_nonneg (v : Sites d L) (Y_zone : Region d L) (i x y : Sites d L) :
    0 ≤ selCellWt d L l v Y_zone i x y := by
  unfold selCellWt
  split_ifs
  · exact cellExWt_nonneg v i x y
  · exact le_rfl

lemma cellExWt_le (hl : 1 ≤ l) (hlL : l ≤ L) (v i x y : Sites d L) :
    cellExWt d L l v i x y ≤ 1 / (2 * d.toReal * (l : ℝ) ^ d.toNat) := by
  have hd := Sec1.dim_toReal_pos d
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  unfold cellExWt
  split_ifs with h
  · have hc : (l : ℝ) ^ d.toNat ≤ ((fullCell l v i).card : ℝ) := by
      rw [← h.2.1]
      exact_mod_cast (card_fullCell l hl hlL v x).1
    gcongr
  · positivity

lemma selCellWt_le (hl : 1 ≤ l) (hlL : l ≤ L) (v : Sites d L) (Y_zone : Region d L)
    (i x y : Sites d L) :
    selCellWt d L l v Y_zone i x y ≤ 1 / (2 * d.toReal * (l : ℝ) ^ d.toNat) := by
  have hd := Sec1.dim_toReal_pos d
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  unfold selCellWt
  split_ifs
  · exact cellExWt_le hl hlL v i x y
  · positivity

lemma sum_cellExWt_le (v i : Sites d L) :
    ∑ x : Sites d L, ∑ y : Sites d L, cellExWt d L l v i x y ≤ 1 := by
  have hd_pos := Sec1.dim_toReal_pos d
  set c : ℝ := ((fullCell l v i).card : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  have hK : 0 ≤ 1 / (2 * d.toReal * c) := by positivity
  have hrow : ∀ x : Sites d L, ∑ y : Sites d L, cellExWt d L l v i x y ≤
      (if cellIdx l v x = i then (1 : ℝ) else 0) * (2 * d.toReal * (1 / (2 * d.toReal * c))) := by
    intro x
    by_cases hx : cellIdx l v x = i
    · rw [ite_eq_left hx, one_mul]
      calc
        ∑ y : Sites d L, cellExWt d L l v i x y
          ≤ ∑ y : Sites d L, if (torusGraph d.toNat L).Adj x y then 1 / (2 * d.toReal * c) else 0 := by
            refine Finset.sum_le_sum fun y _ => ?_
            unfold cellExWt
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd h1.1 h2
            · exact hK
            · exact le_rfl
        _ = ((Finset.univ.filter fun y => (torusGraph d.toNat L).Adj x y).card : ℝ) *
              (1 / (2 * d.toReal * c)) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * d.toReal) * (1 / (2 * d.toReal * c)) := by
            refine mul_le_mul_of_nonneg_right ?_ hK
            rw [dim_toReal_eq_nat]
            exact_mod_cast torus_degLe d.toNat L x
    · rw [ite_eq_right hx, zero_mul]
      exact (Finset.sum_eq_zero fun y _ => ite_eq_right fun h => hx h.2.1).le
  have hcount : ∑ x : Sites d L, (if cellIdx l v x = i then (1 : ℝ) else 0) = c := by
    rw [hc, fullCell, Finset.card_filter]; push_cast; rfl
  refine (Finset.sum_le_sum fun x _ => hrow x).trans ?_
  rw [← Finset.sum_mul, hcount]
  calc
    c * (2 * d.toReal * (1 / (2 * d.toReal * c))) = (2 * d.toReal * c) / (2 * d.toReal * c) := by ring
    _ ≤ 1 := div_self_le_one _

lemma sum_selCellWt_le (v : Sites d L) (Y_zone : Region d L) (i : Sites d L) :
    ∑ x : Sites d L, ∑ y : Sites d L, selCellWt d L l v Y_zone i x y ≤ 1 := by
  unfold selCellWt
  by_cases hi : isReadCell d L l v Y_zone i
  · simp_rw [ite_eq_left hi]
    exact sum_cellExWt_le v i
  · simp [hi]

lemma selCellOp_selfAdjoint (v : Sites d L) (Y_zone : Region d L) (i : Sites d L) :
    IsSelfAdjoint (selCellOp d L l v Y_zone i) :=
  exOp_selfAdjoint _

lemma selCellOp_comm (v : Sites d L) (Y_zone : Region d L) (i j : Sites d L) :
    Commute (selCellOp d L l v Y_zone i) (selCellOp d L l v Y_zone j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  refine exOp_comm_exOp fun x y u w h1 h2 => ?_
  have ha : cellIdx l v x = i ∧ cellIdx l v y = i := by
    by_contra h
    apply h1
    unfold selCellWt cellExWt
    split_ifs with hr hc
    · exact absurd hc.2 h
    · rfl
    · rfl
  have hb : cellIdx l v u = j ∧ cellIdx l v w = j := by
    by_contra h
    apply h2
    unfold selCellWt cellExWt
    split_ifs with hr hc
    · exact absurd hc.2 h
    · rfl
    · rfl
  have key : ∀ p q : Sites d L, cellIdx l v p = j → cellIdx l v q = i → p ≠ q := by
    rintro p q hp hq rfl; exact hij (hq.symm.trans hp)
  exact ⟨key _ _ hb.1 ha.1, key _ _ hb.1 ha.2, key _ _ hb.2 ha.1, key _ _ hb.2 ha.2⟩

lemma selCellOp_nonneg (v : Sites d L) (Y_zone : Region d L) (i : Sites d L)
    (φ : Amp (Sites d L)) :
    0 ≤ (⟪φ, selCellOp d L l v Y_zone i φ⟫_ℂ).re := by
  unfold selCellOp
  rw [re_inner_exOp]
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (selCellWt_nonneg v Y_zone i x y) (Crossover.sngl_nonneg _ _ _)

lemma selCellOp_le_one (v : Sites d L) (Y_zone : Region d L) (i : Sites d L)
    (φ : Amp (Sites d L)) :
    (⟪φ, selCellOp d L l v Y_zone i φ⟫_ℂ).re ≤ ‖φ‖ ^ 2 := by
  unfold selCellOp
  rw [re_inner_exOp]
  calc
    _ ≤ ∑ x, ∑ y, selCellWt d L l v Y_zone i x y * ‖φ‖ ^ 2 := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (selCellWt_nonneg v Y_zone i x y)
      rw [norm_sq_eq]; exact Crossover.sngl_le_nsq _ _ _
    _ = (∑ x, ∑ y, selCellWt d L l v Y_zone i x y) * ‖φ‖ ^ 2 := by simp_rw [Finset.sum_mul]
    _ ≤ 1 * ‖φ‖ ^ 2 := mul_le_mul_of_nonneg_right (sum_selCellWt_le v Y_zone i) (by positivity)
    _ = ‖φ‖ ^ 2 := one_mul _

/-- On any read cell `i`, `singlets d (fullCell l v i)` equals `d * |D| * Re ⟨φ, selCellOp i φ⟩`. -/
lemma singlets_fullCell_eq_selCellOp {v : Sites d L} {Y_zone : Region d L} {i : Sites d L}
    (hi : isReadCell d L l v Y_zone i) (φ : Amp (Sites d L)) :
    singlets d (fullCell l v i) (fun η => φ η) =
      d.toReal * ((fullCell l v i).card : ℝ) * (⟪φ, selCellOp d L l v Y_zone i φ⟫_ℂ).re := by
  have hd_ne : d.toReal ≠ 0 := (Sec1.dim_toReal_pos d).ne'
  have hc_ne : ((fullCell l v i).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hi.1).ne'
  unfold selCellOp singlets
  rw [re_inner_exOp]
  simp_rw [Crossover.qf_singletMat]
  rw [bonds, Finset.sum_filter, Finset.sum_product, div_eq_mul_inv]
  have hsum : (∑ x ∈ fullCell l v i, ∑ y ∈ fullCell l v i,
        if (torusGraph d.toNat L).Adj (x, y).1 (x, y).2 then
          Crossover.sngl (x, y).1 (x, y).2 (fun η => φ η) else 0) =
      ∑ x : Sites d L, ∑ y : Sites d L,
        if (torusGraph d.toNat L).Adj x y ∧ cellIdx l v x = i ∧ cellIdx l v y = i then
          Crossover.sngl x y (fun η => φ η) else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ (fullCell l v i))]
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hxi : cellIdx l v x = i := (Finset.mem_filter.mp hx).2
      rw [← Finset.sum_subset (Finset.subset_univ (fullCell l v i))]
      · refine Finset.sum_congr rfl fun y hy => ?_
        have hyi : cellIdx l v y = i := (Finset.mem_filter.mp hy).2
        simp [hxi, hyi]
      · intro y _ hy
        have hyi : cellIdx l v y ≠ i := fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
        simp [hyi]
    · intro x _ hx
      have hxi : cellIdx l v x ≠ i := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
      exact Finset.sum_eq_zero fun y _ => by simp [hxi]
  rw [hsum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold selCellWt cellExWt
  rw [ite_eq_left hi]
  split_ifs with h
  · field_simp [hd_ne, hc_ne]
  · simp

/-- Generator transport bound for selective cell readings (`≤ 8 N_read / l^d`). -/
lemma selGen_transport_le (hl : 1 ≤ l) (hlL : l ≤ L) [NeZero N_read]
    (v : Sites d L) (Y_zone : Region d L)
    (a : Sites d L → ZMod N_read) (x y : Sites d L) :
    ‖sw x y * gen (selCellOp d L l v Y_zone) a * sw x y -
      gen (selCellOp d L l v Y_zone) a‖ ≤
      8 * (N_read : ℝ) / (l : ℝ) ^ d.toNat := by
  have hd_pos := Sec1.dim_toReal_pos d
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  let W_gen : Sites d L → Sites d L → ℝ :=
    fun p q => ∑ i, ((a i).val : ℝ) * selCellWt d L l v Y_zone i p q
  have hgen : gen (selCellOp d L l v Y_zone) a = exOp W_gen := gen_exOp _ a
  rw [hgen]
  have hw_nn : ∀ p q, 0 ≤ W_gen p q := fun p q =>
    Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (selCellWt_nonneg v Y_zone i p q)
  have hw_eq : ∀ p q, W_gen p q =
      ((a (cellIdx l v p)).val : ℝ) * selCellWt d L l v Y_zone (cellIdx l v p) p q := by
    intro p q
    refine Finset.sum_eq_single (cellIdx l v p) (fun i _ hi => ?_) (by simp)
    have h0 : selCellWt d L l v Y_zone i p q = 0 := by
      unfold selCellWt cellExWt
      split_ifs with hr hc
      · exact absurd hc.2.1.symm hi
      · rfl
      · rfl
    rw [h0, mul_zero]
  have hw_zero : ∀ p q, ¬(torusGraph d.toNat L).Adj p q → W_gen p q = 0 := by
    intro p q hna
    rw [hw_eq]
    have h0 : selCellWt d L l v Y_zone (cellIdx l v p) p q = 0 := by
      unfold selCellWt cellExWt
      split_ifs with hr hc
      · exact absurd hc.1 hna
      · rfl
      · rfl
    rw [h0, mul_zero]
  have hw_le : ∀ p q, W_gen p q ≤ (N_read : ℝ) * (1 / (2 * d.toReal * (l : ℝ) ^ d.toNat)) := by
    intro p q
    rw [hw_eq]
    refine mul_le_mul ?_ (selCellWt_le hl hlL v Y_zone _ p q)
      (selCellWt_nonneg v Y_zone _ p q) (by positivity)
    exact_mod_cast (ZMod.val_lt _).le
  have key := norm_transport_le (torusGraph d.toNat L) (Δ := 2 * d.toNat) (torus_degLe d.toNat L)
    (w := W_gen) (W := (N_read : ℝ) * (1 / (2 * d.toReal * (l : ℝ) ^ d.toNat)))
    (by positivity) hw_nn hw_le hw_zero x y
  refine key.trans (le_of_eq ?_)
  push_cast
  rw [← dim_toReal_eq_nat]
  field_simp

/-- Complex amplitude after selective reading of cells `D ⊆ Y_zone` with outcome `s`. -/
def readAmp (d : Dim) (L l N_read : ℕ) [NeZero L] [NeZero N_read]
    (v : Sites d L) (Y_zone : Region d L) (s : Sites d L → ZMod N_read)
    (f : Wave d L) : Amp (Sites d L) :=
  meas (selCellOp d L l v Y_zone) s (cplx f)

/-- Underlying configuration function `TJConf (Sites d L) → ℂ` of `readAmp`. -/
def readWave (d : Dim) (L l N_read : ℕ) [NeZero L] [NeZero N_read]
    (v : Sites d L) (Y_zone : Region d L) (s : Sites d L → ZMod N_read)
    (f : Wave d L) : TJConf (Sites d L) → ℂ :=
  fun η => readAmp d L l N_read v Y_zone s f η

/-- Read cells `D ⊆ Y_zone` whose outcome satisfies `readAngle (s i) ≤ τ₀`. -/
def lowExchangeCells (d : Dim) (L l N_read : ℕ) [NeZero L] (τ₀ : ℝ)
    (v : Sites d L) (Y_zone : Region d L) (s : Sites d L → ZMod N_read) :
    Finset (Sites d L) :=
  Finset.univ.filter fun i => isReadCell d L l v Y_zone i ∧ readAngle (s i) ≤ τ₀

/-- The low-exchange region `Ω_{v,s} ⊆ Y_zone` formed by the union of read low-exchange cells. -/
def lowExchangeRegion (d : Dim) (L l N_read : ℕ) [NeZero L] (τ₀ : ℝ)
    (v : Sites d L) (Y_zone : Region d L) (s : Sites d L → ZMod N_read) : Region d L :=
  (lowExchangeCells d L l N_read τ₀ v Y_zone s).biUnion (fullCell l v)

lemma lowExchangeRegion_subset (τ₀ : ℝ) (v : Sites d L) (Y_zone : Region d L)
    (s : Sites d L → ZMod N_read) :
    lowExchangeRegion d L l N_read τ₀ v Y_zone s ⊆ Y_zone := by
  intro x hx
  rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
  exact (Finset.mem_filter.mp hi).2.1.2 hxi

lemma mem_lowExchangeRegion_iff {τ₀ : ℝ} {v : Sites d L} {Y_zone : Region d L}
    {s : Sites d L → ZMod N_read} {x : Sites d L} :
    x ∈ lowExchangeRegion d L l N_read τ₀ v Y_zone s ↔
      isReadCell d L l v Y_zone (cellIdx l v x) ∧ readAngle (s (cellIdx l v x)) ≤ τ₀ := by
  rw [lowExchangeRegion, Finset.mem_biUnion]
  constructor
  · rintro ⟨i, hi, hxi⟩
    have heq : cellIdx l v x = i := (Finset.mem_filter.mp hxi).2
    rw [heq]
    exact (Finset.mem_filter.mp hi).2
  · intro h
    exact ⟨cellIdx l v x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

lemma norm_readAmp_sq_eq_nsq [NeZero N_read] (v : Sites d L) (Y_zone : Region d L)
    (s : Sites d L → ZMod N_read) (f : Wave d L) :
    ‖readAmp d L l N_read v Y_zone s f‖ ^ 2 = nsq (readWave d L l N_read v Y_zone s f) :=
  norm_sq_eq _

/-- Norm conservation across selective reading outcomes. -/
theorem sum_readAmp_norm_sq [NeZero N_read] (hN : 2 ≤ N_read)
    (v : Sites d L) (Y_zone : Region d L) (f : Wave d L) :
    ∑ s : Sites d L → ZMod N_read, ‖readAmp d L l N_read v Y_zone s f‖ ^ 2 = nsq f := by
  unfold readAmp
  rw [sum_norm_meas hN (selCellOp_selfAdjoint v Y_zone), norm_cplx]

/-- Selective reading accuracy on any read cell `D = fullCell l v i ⊆ Y_zone`. -/
theorem sum_selCellOp_read_err [NeZero N_read] (hN : 2 ≤ N_read)
    (v : Sites d L) (Y_zone : Region d L) {i : Sites d L}
    (hi : isReadCell d L l v Y_zone i) (f : Wave d L) :
    ∑ s : Sites d L → ZMod N_read,
      |singlets d (fullCell l v i) (readWave d L l N_read v Y_zone s f) -
        d.toReal * ((fullCell l v i).card : ℝ) * readAngle (s i) *
          ‖readAmp d L l N_read v Y_zone s f‖ ^ 2| ≤
      13 * d.toReal * ((fullCell l v i).card : ℝ) / (N_read : ℝ) * nsq f := by
  have hd_nn : 0 ≤ d.toReal * ((fullCell l v i).card : ℝ) := by
    have := Sec1.dim_toReal_pos d; positivity
  have herr := sum_expect_err (N := N_read) hN (selCellOp_selfAdjoint (l := l) v Y_zone)
    (selCellOp_comm (l := l) v Y_zone) i (selCellOp_nonneg (l := l) v Y_zone i)
    (selCellOp_le_one (l := l) v Y_zone i) (cplx f)
  rw [norm_cplx] at herr
  have hmul := mul_le_mul_of_nonneg_left herr hd_nn
  rw [Finset.mul_sum] at hmul
  refine (le_of_eq ?_).trans (hmul.trans (le_of_eq (by ring)))
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold readWave readAmp
  rw [singlets_fullCell_eq_selCellOp hi]
  have hfac : d.toReal * ((fullCell l v i).card : ℝ) *
        (⟪meas (selCellOp d L l v Y_zone) s (cplx f),
          selCellOp d L l v Y_zone i (meas (selCellOp d L l v Y_zone) s (cplx f))⟫_ℂ).re -
      d.toReal * ((fullCell l v i).card : ℝ) * readAngle (s i) *
        ‖meas (selCellOp d L l v Y_zone) s (cplx f)‖ ^ 2 =
      (d.toReal * ((fullCell l v i).card : ℝ)) *
        ((⟪meas (selCellOp d L l v Y_zone) s (cplx f),
          selCellOp d L l v Y_zone i (meas (selCellOp d L l v Y_zone) s (cplx f))⟫_ℂ).re -
          readAngle (s i) * ‖meas (selCellOp d L l v Y_zone) s (cplx f)‖ ^ 2) := by
    ring
  rw [hfac, abs_mul, abs_of_nonneg hd_nn]

lemma dia_comm_selCellOp {c : TJConf (Sites d L) → ℝ} (hc : HoleFun c)
    (v : Sites d L) (Y_zone : Region d L) (i : Sites d L) :
    Commute (dia c) (selCellOp d L l v Y_zone i) :=
  dia_comm_exOp hc _

/-- Any configuration support property depending only on `holes η` is preserved by `readWave`. -/
lemma readWave_eq_zero_of_holes [NeZero N_read] (P : Finset (Sites d L) → Prop)
    [DecidablePred P] (v : Sites d L) (Y_zone : Region d L)
    (s : Sites d L → ZMod N_read) {f : Wave d L}
    (hf : ∀ η, ¬P (holes η) → f η = 0) :
    ∀ η, ¬P (holes η) → readWave d L l N_read v Y_zone s f η = 0 := by
  let c : TJConf (Sites d L) → ℝ := fun η => if P (holes η) then 1 else 0
  have hcf : HoleFun c := holeFun_comp fun X => if P X then 1 else 0
  have h1 : dia c (cplx f) = cplx f := by
    ext η
    rw [dia_apply, cplx_apply]
    by_cases hη : P (holes η)
    · simp [c, hη]
    · simp [c, hη, hf η hη]
  have h2 := commute_meas (A := selCellOp d L l v Y_zone)
    (fun i => dia_comm_selCellOp hcf v Y_zone i) s (cplx f)
  rw [h1] at h2
  intro η hη
  unfold readWave readAmp
  rw [← h2, dia_apply]
  simp [c, hη]

lemma readWave_suppOn_sector [NeZero N_read] {h : ℕ} (v : Sites d L) (Y_zone : Region d L)
    (s : Sites d L → ZMod N_read) {f : Wave d L} (hf : sector d L h f) :
    SuppOn (fun η => (holes η).card = h) (readWave d L l N_read v Y_zone s f) :=
  readWave_eq_zero_of_holes (fun X => X.card = h) v Y_zone s hf

lemma readWave_fits [NeZero N_read] {q : ℕ} (D : Grid d L q) {J b : ℝ}
    {u : Sites d L → Kind} (v : Sites d L) (Y_zone : Region d L)
    (s : Sites d L → ZMod N_read) {f : Wave d L}
    (hfits : ∀ η, f η ≠ 0 → ∀ a ∈ corners d L q, D.fits J b (u a) a (holes η)) :
    ∀ η, readWave d L l N_read v Y_zone s f η ≠ 0 →
      ∀ a ∈ corners d L q, D.fits J b (u a) a (holes η) := by
  classical
  intro η hne
  by_contra hnot
  refine hne (readWave_eq_zero_of_holes
    (fun X => ∀ a ∈ corners d L q, D.fits J b (u a) a X) v Y_zone s ?_ η hnot)
  intro ζ hζ
  by_contra hfz
  exact hζ (hfits ζ hfz)

/-- Exact conservation of the expectation of every hole-set observable `g (holes η)`
under selective cell-exchange readings (`2 ≤ N_read`). -/
theorem sum_readWave_holes_expect [NeZero N_read] (hN : 2 ≤ N_read)
    (v : Sites d L) (Y_zone : Region d L) (g : Finset (Sites d L) → ℝ) (f : Wave d L) :
    ∑ s : Sites d L → ZMod N_read,
      ∑ η, g (holes η) * ‖readWave d L l N_read v Y_zone s f η‖ ^ 2 =
    ∑ η, g (holes η) * ‖f η‖ ^ 2 := by
  let c : TJConf (Sites d L) → ℝ := fun η => g (holes η)
  have hcf : HoleFun c := holeFun_comp g
  have hre : ∀ ψ : Amp (Sites d L),
      (⟪dia c ψ, ψ⟫_ℂ).re = ∑ η, g (holes η) * ‖ψ η‖ ^ 2 := by
    intro ψ
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [Pi.star_apply, dia_apply, star_mul', RCLike.star_def, Complex.conj_ofReal]
    have h1 : ψ.ofLp η * ((c η : ℂ) * conj (ψ.ofLp η)) =
        (c η : ℂ) * (ψ.ofLp η * conj (ψ.ofLp η)) := by ring
    rw [h1, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hcomm := sum_inner_meas_comm (N := N_read) hN (selCellOp_selfAdjoint (l := l) v Y_zone)
    (S := dia c) (fun i => dia_comm_selCellOp (l := l) hcf v Y_zone i) (cplx f)
  have hcomm_re := congrArg Complex.re hcomm
  rw [Complex.re_sum] at hcomm_re
  simp_rw [hre] at hcomm_re
  refine hcomm_re.trans ?_
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [cplx_apply, Complex.norm_real]

lemma sum_readWave_occupation [NeZero N_read] (hN : 2 ≤ N_read)
    (v : Sites d L) (Y_zone Y : Region d L) (f : Wave d L) :
    ∑ s : Sites d L → ZMod N_read, occupation d Y (readWave d L l N_read v Y_zone s f) =
      occupation d Y f :=
  sum_readWave_holes_expect hN v Y_zone (fun X => ((X ∩ Y).card : ℝ)) f

lemma sum_readWave_weightedOccupation [NeZero N_read] (hN : 2 ≤ N_read)
    (v : Sites d L) (Y_zone : Region d L) (φ : Sites d L → ℝ) (f : Wave d L) :
    ∑ s : Sites d L → ZMod N_read,
      weightedOccupation φ (readWave d L l N_read v Y_zone s f) =
      weightedOccupation φ f := by
  simp_rw [weightedOccupation_eq_blockCount]
  exact sum_readWave_holes_expect hN v Y_zone (blockCount φ) f

end SelectiveReading

/-! ### Part 3: Spin-label resolution, one-body pairs `(Γ_σ, P_σ)`, and conditional means -/

section SpinLabels

variable {d : Dim} {L l : ℕ} [NeZero L]

/-- Complex-conjugated cell spinor `χ_σ(x) = conj(dirVec(ω(cellIdx l v x).1))`. -/
def labelSpinor (d : Dim) (L l : ℕ) [NeZero L] (v : Sites d L)
    (ω : Sites d L → Label (Sites d L)) (x : Sites d L) : Spinor :=
  fun i => conj (dirVec (ω (cellIdx l v x)).1 i)

lemma labelSpinor_unit (d : Dim) (L l : ℕ) [NeZero L] (v : Sites d L)
    (ω : Sites d L → Label (Sites d L)) (x : Sites d L) :
    ∑ i : Fin 2, ‖labelSpinor d L l v ω x i‖ ^ 2 = 1 := by
  have h1 : ∀ i : Fin 2, ‖labelSpinor d L l v ω x i‖ ^ 2 =
      ‖dirVec (ω (cellIdx l v x)).1 i‖ ^ 2 := fun i => by
    unfold labelSpinor; rw [Complex.norm_conj]
  simp_rw [h1]
  have hu := dirVec_unit (ω (cellIdx l v x)).1
  have he : ip (dirVec (ω (cellIdx l v x)).1) (dirVec (ω (cellIdx l v x)).1) =
      ((∑ i : Fin 2, ‖dirVec (ω (cellIdx l v x)).1 i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
      Complex.conj_mul']
    push_cast; ring
  rw [he] at hu
  exact_mod_cast hu

lemma measurable_labelSpinor (v : Sites d L) (x : Sites d L) (i : Fin 2) :
    Measurable (fun ω : Sites d L → Label (Sites d L) => labelSpinor d L l v ω x i) := by
  unfold labelSpinor
  refine Complex.continuous_conj.measurable.comp ?_
  refine ((continuous_apply i : Continuous fun z : Fin 2 → ℂ => z i).measurable).comp ?_
  exact measurable_dirVec.comp (measurable_fst.comp (measurable_pi_apply (cellIdx l v x)))

/-- Spin-projected hole-set amplitude `F_ω(X) = ⟨⨂_D b_{χ_D, B_D}, Ψ_X⟩`. -/
def labelAmp (d : Dim) (L l : ℕ) [NeZero L] (v : Sites d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L))
    (X : Finset (Sites d L)) : ℂ :=
  ampl (cellIdx l v) X ω (holeVec φ X)

/-- Weight `W_ω = ∑_X |F_ω(X)|²` of the spin label `ω` in the wave `φ`. -/
def spinLabelWeight (d : Dim) (L l : ℕ) [NeZero L] (v : Sites d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L)) : ℝ :=
  ∑ X : Finset (Sites d L), ‖labelAmp d L l v φ ω X‖ ^ 2

lemma spinLabelWeight_nonneg (v : Sites d L) (φ : TJConf (Sites d L) → ℂ)
    (ω : Sites d L → Label (Sites d L)) :
    0 ≤ spinLabelWeight d L l v φ ω :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma labelAmp_eq_zero_of_holes {P : Finset (Sites d L) → Prop}
    {φ : TJConf (Sites d L) → ℂ} (hφ : ∀ η, ¬P (holes η) → φ η = 0)
    (v : Sites d L) (ω : Sites d L → Label (Sites d L))
    {X : Finset (Sites d L)} (hX : ¬P X) :
    labelAmp d L l v φ ω X = 0 := by
  have hvec : holeVec φ X = 0 := by
    funext σ
    rw [holeVec_eq]
    split_ifs with h
    · exact hφ (mkConf X σ) (by rwa [holes_mkConf])
    · rfl
  simp [labelAmp, ampl, hvec]

lemma isFiniteMeasure_allMeasure (d : Dim) (L : ℕ) [NeZero L] :
    IsFiniteMeasure (allMeasure (Sites d L) (Sites d L)) := by
  have : IsFiniteMeasure (labelMeasure (Sites d L)) := by
    unfold labelMeasure; infer_instance
  unfold allMeasure; infer_instance

private lemma prod_le_prod_real {α : Type*} [DecidableEq α] (s : Finset α)
    (f g : α → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfs : ∀ b ∈ s, 0 ≤ f b := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hfgs : ∀ b ∈ s, f b ≤ g b := fun b hb => hfg b (Finset.mem_insert_of_mem hb)
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul hfga (ih hfs hfgs) (Finset.prod_nonneg hfs) (hfa.trans hfga)

private lemma norm_dirVec_coord_le_one (z : Dir) (i : Fin 2) : ‖dirVec z i‖ ≤ 1 := by
  have hu := dirVec_unit z
  have he : ip (dirVec z) (dirVec z) = ((∑ j : Fin 2, ‖dirVec z j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, Complex.conj_mul']
    push_cast; ring
  rw [he] at hu
  have h1 : ∑ j : Fin 2, ‖dirVec z j‖ ^ 2 = 1 := by exact_mod_cast hu
  have hle : ‖dirVec z i‖ ^ 2 ≤ 1 := by
    rw [← h1]
    exact Finset.single_le_sum (f := fun j : Fin 2 => ‖dirVec z j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [norm_nonneg (dirVec z i)]

private lemma norm_flipVec_dirVec_le_one {V : Type*} [DecidableEq V]
    (z : Dir) (B : Finset V) (y : V) (i : Fin 2) :
    ‖flipVec (dirVec z) B y i‖ ≤ 1 := by
  unfold flipVec
  split_ifs
  · fin_cases i
    · simpa [perp] using norm_dirVec_coord_le_one z 1
    · simpa [perp] using norm_dirVec_coord_le_one z 0
  · exact norm_dirVec_coord_le_one z i

private lemma cellVec_entry_measurable_bounded {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) :
    (∀ σ : Cfg V, Measurable fun p : Label V => cellVec A p σ) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ (p : Label V) (σ : Cfg V), ‖cellVec A p σ‖ ≤ M := by
  have hmeas_flip : ∀ (B : Finset V) (y : V) (j : Fin 2),
      Measurable (fun z : Dir => flipVec (dirVec z) B y j) := by
    intro B y j
    have hc : ∀ k : Fin 2, Measurable (fun z : Dir => dirVec z k) := fun k =>
      ((continuous_apply k : Continuous fun w : Fin 2 → ℂ => w k).measurable).comp measurable_dirVec
    unfold flipVec
    by_cases hy : y ∈ B
    · simp_rw [ite_eq_left hy]
      fin_cases j
      · exact (Complex.continuous_conj.measurable.comp (hc 1)).neg
      · exact Complex.continuous_conj.measurable.comp (hc 0)
    · simp_rw [ite_eq_right hy]; exact hc j
  refine ⟨fun σ => ?_, ?_⟩
  · have hdecomp : (fun p : Label V => cellVec A p σ) =
        fun p => ∑ B : Finset V, (if p.2 = B then (1 : ℂ) else 0) * cellVec A (p.1, B) σ := by
      funext p
      rw [Finset.sum_eq_single p.2 (fun B _ hB => by simp [Ne.symm hB]) (by simp)]
      simp
    rw [hdecomp]
    refine Finset.measurable_sum _ fun B _ => ?_
    have h1 : Measurable (fun p : Label V => if p.2 = B then (1 : ℂ) else 0) :=
      Measurable.ite ((measurableSet_singleton B).preimage measurable_snd)
        measurable_const measurable_const
    have h2 : Measurable (fun p : Label V => cellVec A (p.1, B) σ) := by
      unfold cellVec
      dsimp only
      by_cases hp : B ⊆ A ∧ 2 * B.card ≤ A.card
      · simp only [ite_eq_left hp, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
        refine measurable_const.mul (Finset.measurable_sum _ fun τ _ => ?_)
        refine measurable_const.mul ?_
        unfold prodVec
        exact Finset.measurable_prod _ fun y _ => (hmeas_flip B y (τ y)).comp measurable_fst
      · simp only [ite_eq_right hp]; exact measurable_const
    exact h1.mul h2
  · let C : Finset V → Cfg V → ℝ := fun B σ =>
      Real.sqrt ((A.card - 2 * B.card : ℕ) + 1) *
        ∑ τ : Cfg V, ‖spinProj A (A.card - 2 * B.card) σ τ‖
    have hC0 : ∀ B σ, 0 ≤ C B σ := fun B σ =>
      mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    let M : ℝ := ∑ B : Finset V, ∑ σ : Cfg V, C B σ
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun B _ => Finset.sum_nonneg fun σ _ => hC0 B σ
    refine ⟨M, hM0, fun p σ => ?_⟩
    by_cases hp : p.2 ⊆ A ∧ 2 * p.2.card ≤ A.card
    · have hprod : ∀ τ : Cfg V, ‖prodVec A (dirVec p.1) p.2 τ‖ ≤ 1 := fun τ => by
        unfold prodVec
        rw [norm_prod]
        calc
          ∏ y ∈ A, ‖flipVec (dirVec p.1) p.2 y (τ y)‖ ≤ ∏ _y ∈ A, (1 : ℝ) :=
            prod_le_prod_real A _ _ (fun _ _ => norm_nonneg _) fun y _ =>
              norm_flipVec_dirVec_le_one p.1 p.2 y (τ y)
          _ = 1 := by simp
      have hmv : ‖(spinProj A (A.card - 2 * p.2.card) *ᵥ prodVec A (dirVec p.1) p.2) σ‖ ≤
          ∑ τ : Cfg V, ‖spinProj A (A.card - 2 * p.2.card) σ τ‖ := by
        change ‖∑ τ, spinProj A (A.card - 2 * p.2.card) σ τ * prodVec A (dirVec p.1) p.2 τ‖ ≤ _
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hprod τ)
      have hcel : ‖cellVec A p σ‖ ≤ C p.2 σ := by
        simp only [cellVec, ite_eq_left hp, Pi.smul_apply, smul_eq_mul, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_left hmv (Real.sqrt_nonneg _)
      refine hcel.trans ?_
      calc
        C p.2 σ ≤ ∑ τ : Cfg V, C p.2 τ := Finset.single_le_sum (fun τ _ => hC0 p.2 τ) (Finset.mem_univ σ)
        _ ≤ M := Finset.single_le_sum
            (fun B _ => Finset.sum_nonneg fun τ _ => hC0 B τ) (Finset.mem_univ p.2)
    · simpa [cellVec, hp] using hM0

lemma measurable_labelAmp_bounded (v : Sites d L) (φ : TJConf (Sites d L) → ℂ)
    (X : Finset (Sites d L)) :
    Measurable (fun ω : Sites d L → Label (Sites d L) => labelAmp d L l v φ ω X) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, ‖labelAmp d L l v φ ω X‖ ≤ M := by
  have hh (k : Sites d L) := cellVec_entry_measurable_bounded (cellSites (cellIdx l v) X k)
  choose hmeas hbound using hh
  choose Mk hMk0 hMk using hbound
  refine ⟨?_, ?_⟩
  · unfold labelAmp ampl
    refine Finset.measurable_sum _ fun σ _ => ?_
    refine (Complex.continuous_conj.measurable.comp ?_).mul measurable_const
    exact Finset.measurable_prod _ fun k _ => (hmeas k σ).comp (measurable_pi_apply k)
  · refine ⟨∑ σ : Cfg (Sites d L), (∏ k : Sites d L, Mk k) * ‖holeVec φ X σ‖,
      Finset.sum_nonneg fun σ _ =>
        mul_nonneg (Finset.prod_nonneg fun k _ => hMk0 k) (norm_nonneg _), fun ω => ?_⟩
    unfold labelAmp ampl
    calc
      ‖∑ σ, conj (∏ k, cellVec (cellSites (cellIdx l v) X k) (ω k) σ) * holeVec φ X σ‖
        ≤ ∑ σ, ‖conj (∏ k, cellVec (cellSites (cellIdx l v) X k) (ω k) σ) * holeVec φ X σ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ σ, (∏ k, Mk k) * ‖holeVec φ X σ‖ := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [norm_mul, Complex.norm_conj, norm_prod]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact prod_le_prod_real Finset.univ _ _ (fun _ _ => norm_nonneg _)
            fun k _ => hMk k (ω k) σ

lemma measurable_spinLabelWeight (v : Sites d L) (φ : TJConf (Sites d L) → ℂ) :
    Measurable (fun ω : Sites d L → Label (Sites d L) => spinLabelWeight d L l v φ ω) := by
  unfold spinLabelWeight
  exact Finset.measurable_sum _ fun X _ =>
    ((measurable_labelAmp_bounded v φ X).1.norm).pow_const 2

/-- Resolution of unity for any hole-set observable `g X` across `allMeasure`. -/
theorem integral_labelAmp_holes_expect (v : Sites d L) (φ : TJConf (Sites d L) → ℂ)
    (g : Finset (Sites d L) → ℝ) :
    Integrable (fun ω => ∑ X : Finset (Sites d L), g X * ‖labelAmp d L l v φ ω X‖ ^ 2)
      (allMeasure (Sites d L) (Sites d L)) ∧
    (∫ ω, (∑ X : Finset (Sites d L), g X * ‖labelAmp d L l v φ ω X‖ ^ 2)
      ∂allMeasure (Sites d L) (Sites d L)) =
      ∑ η : TJConf (Sites d L), g (holes η) * ‖φ η‖ ^ 2 := by
  have hi : ∀ X : Finset (Sites d L),
      Integrable (fun ω => g X * ‖labelAmp d L l v φ ω X‖ ^ 2)
        (allMeasure (Sites d L) (Sites d L)) ∧
      (∫ ω, g X * ‖labelAmp d L l v φ ω X‖ ^ 2 ∂allMeasure (Sites d L) (Sites d L)) =
        g X * sqn (holeVec φ X) := by
    intro X
    obtain ⟨h1, h2⟩ := integral_ampl (cellIdx l v) X (holeVec φ X) (holeVec_dummy φ X)
    refine ⟨h1.const_mul (g X), ?_⟩
    unfold labelAmp
    rw [integral_const_mul, h2]
  have hsum_int : Integrable
      (fun ω => ∑ X ∈ (Finset.univ : Finset (Finset (Sites d L))),
        g X * ‖labelAmp d L l v φ ω X‖ ^ 2)
      (allMeasure (Sites d L) (Sites d L)) :=
    integrable_finsetSum _ fun X _ => (hi X).1
  refine ⟨hsum_int, ?_⟩
  rw [integral_finsetSum _ fun X _ => (hi X).1]
  simp_rw [(hi _).2]
  rw [sum_conf]
  refine Finset.sum_congr rfl fun X _ => ?_
  simp only [holes_mkConf, sqn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [holeVec_eq]
  split_ifs <;> simp

theorem integral_spinLabelWeight (v : Sites d L) (φ : TJConf (Sites d L) → ℂ) :
    Integrable (spinLabelWeight d L l v φ) (allMeasure (Sites d L) (Sites d L)) ∧
    (∫ ω, spinLabelWeight d L l v φ ω ∂allMeasure (Sites d L) (Sites d L)) = nsq φ := by
  have h := integral_labelAmp_holes_expect (l := l) v φ (fun _ => 1)
  simp only [one_mul] at h
  exact h

/-- Normalized antisymmetric one-hole amplitude `(W_ω)^{-1/2} amp sg F_ω Y x` (zero when `W_ω = 0`). -/
def normOneHoleAmp (d : Dim) (L l : ℕ) [NeZero L] (v : Sites d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L))
    (Y : Finset (Sites d L)) (x : Sites d L) : ℂ :=
  if spinLabelWeight d L l v φ ω = 0 then 0
  else ((1 / Real.sqrt (spinLabelWeight d L l v φ ω) : ℝ) : ℂ) *
    amp (stdSign (Sites d L)).sgn (labelAmp d L l v φ ω) Y x

/-- Conditional one-body hole density matrix `Γ_σ : Kernel d L` on `Orb d L`. -/
def rawDensityMatrix (d : Dim) (L l : ℕ) [NeZero L] (v : Sites d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L)) : Kernel d L :=
  Matrix.of fun p q =>
    ∑ Y : Finset (Sites d L),
      (labelSpinor d L l v ω p.1 p.2 * normOneHoleAmp d L l v φ ω Y p.1) *
        star (labelSpinor d L l v ω q.1 q.2 * normOneHoleAmp d L l v φ ω Y q.1)

lemma rawDensityMatrix_isHermitian (v : Sites d L) (φ : TJConf (Sites d L) → ℂ)
    (ω : Sites d L → Label (Sites d L)) :
    (rawDensityMatrix d L l v φ ω).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, rawDensityMatrix, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [star_mul', star_star, mul_comm]

lemma rawDensityMatrix_posSemidef (d : Dim) (L l : ℕ) [NeZero L] (v : Sites d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L)) :
    (rawDensityMatrix d L l v φ ω).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨rawDensityMatrix_isHermitian v φ ω, fun u => ?_⟩
  let z : Finset (Sites d L) → ℂ := fun Y =>
    ∑ p : Orb d L, star (u p) * (labelSpinor d L l v ω p.1 p.2 * normOneHoleAmp d L l v φ ω Y p.1)
  have heq : star u ⬝ᵥ (rawDensityMatrix d L l v φ ω) *ᵥ u =
      ((∑ Y : Finset (Sites d L), ‖z Y‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    have hz : ∀ Y, ((‖z Y‖ ^ 2 : ℝ) : ℂ) =
        (∑ p : Orb d L, star (u p) *
          (labelSpinor d L l v ω p.1 p.2 * normOneHoleAmp d L l v φ ω Y p.1)) *
        (∑ q : Orb d L, star (labelSpinor d L l v ω q.1 q.2 * normOneHoleAmp d L l v φ ω Y q.1) *
          u q) := by
      intro Y
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      congr 1
      dsimp only [z]
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_mul, Complex.star_def, Complex.conj_conj, mul_comm]
    simp_rw [hz, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, rawDensityMatrix, Matrix.of_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun Y _ => by ring
  rw [heq, Complex.le_def]
  exact ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _,
    by simp only [Complex.zero_im, Complex.ofReal_im]⟩

lemma rawDensityMatrix_le_spinProjection (d : Dim) (L l : ℕ) [NeZero L] (v : Sites d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L)) :
    (spinProjection (d := d) Finset.univ (labelSpinor d L l v ω) -
      rawDensityMatrix d L l v φ ω).PosSemidef := by
  have hP_herm : (spinProjection (d := d) Finset.univ (labelSpinor d L l v ω)).IsHermitian := by
    ext ⟨x, i⟩ ⟨y, j⟩
    simp only [Matrix.conjTranspose_apply, spinProjection, Matrix.of_apply, Finset.mem_univ,
      and_true, rankOneProj]
    by_cases h : y = x
    · subst h; simp [star_mul', mul_comm]
    · simp [h, Ne.symm h]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hP_herm.sub (rawDensityMatrix_isHermitian v φ ω), fun u => ?_⟩
  let c : Sites d L → ℂ := fun x => ∑ i : Fin 2, star (u (x, i)) * labelSpinor d L l v ω x i
  have hPu : star u ⬝ᵥ (spinProjection (d := d) Finset.univ (labelSpinor d L l v ω)) *ᵥ u =
      ((∑ x : Sites d L, ‖c x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcx : ((‖c x‖ ^ 2 : ℝ) : ℂ) =
        (∑ i : Fin 2, star (u (x, i)) * labelSpinor d L l v ω x i) *
        (∑ j : Fin 2, star (labelSpinor d L l v ω x j) * u (x, j)) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      congr 1
      dsimp only [c]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, Complex.star_def, Complex.conj_conj, mul_comm]
    rw [hcx, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct, spinProjection, Matrix.of_apply, Finset.mem_univ,
      and_true, Pi.star_apply, rankOneProj]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
    simp only [↓reduceIte, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hΓu : star u ⬝ᵥ (rawDensityMatrix d L l v φ ω) *ᵥ u =
      ((∑ Y : Finset (Sites d L), ‖∑ x : Sites d L, c x * normOneHoleAmp d L l v φ ω Y x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    have hz : ∀ Y,
        ((‖∑ x : Sites d L, c x * normOneHoleAmp d L l v φ ω Y x‖ ^ 2 : ℝ) : ℂ) =
        (∑ p : Orb d L, star (u p) *
          (labelSpinor d L l v ω p.1 p.2 * normOneHoleAmp d L l v φ ω Y p.1)) *
        (∑ q : Orb d L, star (labelSpinor d L l v ω q.1 q.2 * normOneHoleAmp d L l v φ ω Y q.1) *
          u q) := by
      intro Y
      have hlhs : ∑ x : Sites d L, c x * normOneHoleAmp d L l v φ ω Y x =
          ∑ p : Orb d L, star (u p) *
            (labelSpinor d L l v ω p.1 p.2 * normOneHoleAmp d L l v φ ω Y p.1) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [c]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hlhs, Complex.ofReal_pow, ← Complex.mul_conj']
      congr 1
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_mul, Complex.star_def, Complex.conj_conj, mul_comm]
    simp_rw [hz, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, rawDensityMatrix, Matrix.of_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun Y _ => by ring
  have hpauli : ∑ Y : Finset (Sites d L),
      ‖∑ x : Sites d L, c x * normOneHoleAmp d L l v φ ω Y x‖ ^ 2 ≤
      ∑ x : Sites d L, ‖c x‖ ^ 2 := by
    by_cases hW : spinLabelWeight d L l v φ ω = 0
    · have h0 : ∑ Y : Finset (Sites d L),
          ‖∑ x : Sites d L, c x * normOneHoleAmp d L l v φ ω Y x‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun Y _ => ?_
        simp [normOneHoleAmp, hW]
      rw [h0]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · have hW_pos : 0 < spinLabelWeight d L l v φ ω :=
        lt_of_le_of_ne (spinLabelWeight_nonneg v φ ω) (Ne.symm hW)
      have hpull : ∀ Y, ‖∑ x : Sites d L, c x * normOneHoleAmp d L l v φ ω Y x‖ ^ 2 =
          (1 / spinLabelWeight d L l v φ ω) *
            ‖∑ x : Sites d L, c x * amp (stdSign (Sites d L)).sgn (labelAmp d L l v φ ω) Y x‖ ^ 2 := by
        intro Y
        have hsum : ∑ x : Sites d L, c x * normOneHoleAmp d L l v φ ω Y x =
            ((1 / Real.sqrt (spinLabelWeight d L l v φ ω) : ℝ) : ℂ) *
              ∑ x : Sites d L, c x * amp (stdSign (Sites d L)).sgn (labelAmp d L l v φ ω) Y x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          unfold normOneHoleAmp
          rw [ite_eq_right hW]
          ring
        rw [hsum, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          div_pow, one_pow, Real.sq_sqrt hW_pos.le]
      simp_rw [hpull, ← Finset.mul_sum]
      have hpb := pauli_bound (stdSign (Sites d L)).sgn (stdSign (Sites d L)).sq_one
        (stdSign (Sites d L)).anti (labelAmp d L l v φ ω) c
      change _ ≤ (∑ x, ‖c x‖ ^ 2) * spinLabelWeight d L l v φ ω at hpb
      have hdiv := mul_le_mul_of_nonneg_left hpb (show 0 ≤ 1 / spinLabelWeight d L l v φ ω by positivity)
      have hrhs : (1 / spinLabelWeight d L l v φ ω) *
          ((∑ x, ‖c x‖ ^ 2) * spinLabelWeight d L l v φ ω) = ∑ x, ‖c x‖ ^ 2 := by
        field_simp [hW_pos.ne']
      rwa [hrhs] at hdiv
  rw [Matrix.sub_mulVec, dotProduct_sub, hPu, hΓu, ← Complex.ofReal_sub, Complex.le_def]
  exact ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; linarith,
    by simp only [Complex.zero_im, Complex.ofReal_im]⟩

/-- The raw conditional one-body pair `(Γ_σ, P_σ)` with full support `Ω = Finset.univ`. -/
def rawPair (d : Dim) (L l : ℕ) [NeZero L] (v : Sites d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L)) : Pair d L where
  Ω := Finset.univ
  χ := labelSpinor d L l v ω
  unit := labelSpinor_unit d L l v ω
  F := posSemidefFactor (rawDensityMatrix_posSemidef d L l v φ ω)
  cap := by
    rw [posSemidefFactor_mul_conjTranspose]
    exact rawDensityMatrix_le_spinProjection d L l v φ ω

@[simp] lemma rawPair_Ω (v : Sites d L) (φ : TJConf (Sites d L) → ℂ)
    (ω : Sites d L → Label (Sites d L)) :
    (rawPair d L l v φ ω).Ω = Finset.univ := rfl

@[simp] lemma rawPair_χ (v : Sites d L) (φ : TJConf (Sites d L) → ℂ)
    (ω : Sites d L → Label (Sites d L)) :
    (rawPair d L l v φ ω).χ = labelSpinor d L l v ω := rfl

@[simp] lemma rawPair_Γ (v : Sites d L) (φ : TJConf (Sites d L) → ℂ)
    (ω : Sites d L → Label (Sites d L)) :
    (rawPair d L l v φ ω).Γ = rawDensityMatrix d L l v φ ω :=
  posSemidefFactor_mul_conjTranspose (rawDensityMatrix_posSemidef d L l v φ ω)

/-- Indicator `1_Ω : Sites d L → ℝ`. -/
def regionInd (Ω : Region d L) (x : Sites d L) : ℝ :=
  if x ∈ Ω then 1 else 0

omit [NeZero L] in
lemma regionInd_mem_Icc (Ω : Region d L) (x : Sites d L) :
    regionInd Ω x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold regionInd; split_ifs <;> constructor <;> norm_num

/-- The low-exchange truncated pair `(1_Ω Γ_σ 1_Ω, 1_Ω P_σ)` of Section 4.3, with support `Ω`. -/
def truncPair (d : Dim) (L l : ℕ) [NeZero L] (v : Sites d L) (Ω : Region d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L)) : Pair d L :=
  (rawPair d L l v φ ω).truncate (regionInd Ω) (regionInd_mem_Icc Ω)

@[simp] lemma truncPair_Ω (v : Sites d L) (Ω : Region d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L)) :
    (truncPair d L l v Ω φ ω).Ω = Ω := by
  ext x
  simp [truncPair, Pair.truncate, regionInd]

@[simp] lemma truncPair_χ (v : Sites d L) (Ω : Region d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L)) :
    (truncPair d L l v Ω φ ω).χ = labelSpinor d L l v ω := rfl

lemma truncPair_Γ_apply (v : Sites d L) (Ω : Region d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L))
    (a b : Orb d L) :
    (truncPair d L l v Ω φ ω).Γ a b =
      if a.1 ∈ Ω ∧ b.1 ∈ Ω then rawDensityMatrix d L l v φ ω a b else 0 := by
  unfold truncPair
  rw [Pair.truncate_kernel, rawPair_Γ]
  unfold regionInd
  by_cases ha : a.1 ∈ Ω <;> by_cases hb : b.1 ∈ Ω <;> simp [ha, hb]

/-! ### Part 4: Conditional hole-density identities and pointwise leaf bounds -/

lemma rawPair_site_diag (v : Sites d L) (φ : TJConf (Sites d L) → ℂ)
    (ω : Sites d L → Label (Sites d L)) (x : Sites d L) :
    ∑ i : Fin 2, ((rawPair d L l v φ ω).Γ (x, i) (x, i)).re =
      ∑ Y : Finset (Sites d L), ‖normOneHoleAmp d L l v φ ω Y x‖ ^ 2 := by
  rw [rawPair_Γ]
  simp only [rawDensityMatrix, Matrix.of_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Y _ => ?_
  have h1 : ∀ i : Fin 2,
      ((labelSpinor d L l v ω x i * normOneHoleAmp d L l v φ ω Y x) *
        star (labelSpinor d L l v ω x i * normOneHoleAmp d L l v φ ω Y x)).re =
      ‖labelSpinor d L l v ω x i‖ ^ 2 * ‖normOneHoleAmp d L l v φ ω Y x‖ ^ 2 := by
    intro i
    rw [RCLike.star_def, Complex.mul_conj', norm_mul,
      ← Complex.ofReal_pow, Complex.ofReal_re, mul_pow]
  simp_rw [h1, ← Finset.sum_mul, labelSpinor_unit, one_mul]

/-- Weighted trace of `W_ω • rawPair.Γ` equals the `F_ω`-weighted sum of `∑_{x ∈ X} w(x)`,
holding for every `ω` (including `W_ω = 0`) with no division. -/
theorem spinLabelWeight_mul_rawPair_trace (v : Sites d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L))
    (w : Sites d L → ℝ) :
    spinLabelWeight d L l v φ ω *
      (∑ x : Sites d L, w x * ∑ i : Fin 2, ((rawPair d L l v φ ω).Γ (x, i) (x, i)).re) =
    ∑ X : Finset (Sites d L), (∑ x ∈ X, w x) * ‖labelAmp d L l v φ ω X‖ ^ 2 := by
  simp_rw [rawPair_site_diag]
  by_cases hW : spinLabelWeight d L l v φ ω = 0
  · rw [hW, zero_mul]
    have heach : ∀ X : Finset (Sites d L), ‖labelAmp d L l v φ ω X‖ ^ 2 = 0 := fun X =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hW X (Finset.mem_univ X)
    simp [heach]
  · have hW_pos : 0 < spinLabelWeight d L l v φ ω :=
      lt_of_le_of_ne (spinLabelWeight_nonneg v φ ω) (Ne.symm hW)
    have hnorm : ∀ Y x, ‖normOneHoleAmp d L l v φ ω Y x‖ ^ 2 =
        (1 / spinLabelWeight d L l v φ ω) *
          ‖amp (stdSign (Sites d L)).sgn (labelAmp d L l v φ ω) Y x‖ ^ 2 := by
      intro Y x
      unfold normOneHoleAmp
      rw [ite_eq_right hW, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        div_pow, one_pow, Real.sq_sqrt hW_pos.le]
    simp_rw [hnorm, ← Finset.mul_sum]
    have hpull : ∑ x : Sites d L, w x *
        ((1 / spinLabelWeight d L l v φ ω) *
          ∑ Y, ‖amp (stdSign (Sites d L)).sgn (labelAmp d L l v φ ω) Y x‖ ^ 2) =
        (1 / spinLabelWeight d L l v φ ω) *
          ∑ Y : Finset (Sites d L), ∑ x : Sites d L,
            w x * ‖amp (stdSign (Sites d L)).sgn (labelAmp d L l v φ ω) Y x‖ ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun Y _ => by ring
    rw [hpull, sum_amp_sq (stdSign (Sites d L)).sgn (stdSign (Sites d L)).sq_one
      (labelAmp d L l v φ ω) w]
    field_simp [hW_pos.ne']

/-- Pointwise conditional trace identity when `0 < spinLabelWeight d L l v φ ω`. -/
theorem rawPair_weighted_trace_eq (v : Sites d L)
    (φ : TJConf (Sites d L) → ℂ) {ω : Sites d L → Label (Sites d L)}
    (hW : 0 < spinLabelWeight d L l v φ ω) (w : Sites d L → ℝ) :
    ∑ x : Sites d L, w x * ∑ i : Fin 2, ((rawPair d L l v φ ω).Γ (x, i) (x, i)).re =
      (1 / spinLabelWeight d L l v φ ω) *
        ∑ X : Finset (Sites d L), (∑ x ∈ X, w x) * ‖labelAmp d L l v φ ω X‖ ^ 2 := by
  have hid := spinLabelWeight_mul_rawPair_trace (l := l) v φ ω w
  rw [← hid]
  field_simp [hW.ne']

/-- Pointwise preservation of any linear lower/upper bound on `blockCount χ_a X` in `rawPair`
for every label `ω` of positive weight. -/
theorem rawPair_blockCount_bounds {χ_a : Sites d L → ℝ} {lo hi : ℝ}
    (v : Sites d L) {φ : TJConf (Sites d L) → ℂ}
    (hsupp : ∀ η, φ η ≠ 0 → lo ≤ blockCount χ_a (holes η) ∧ blockCount χ_a (holes η) ≤ hi)
    {ω : Sites d L → Label (Sites d L)} (hW : 0 < spinLabelWeight d L l v φ ω) :
    lo ≤ ∑ x : Sites d L, χ_a x ^ 2 * ∑ i : Fin 2, ((rawPair d L l v φ ω).Γ (x, i) (x, i)).re ∧
      ∑ x : Sites d L, χ_a x ^ 2 * ∑ i : Fin 2, ((rawPair d L l v φ ω).Γ (x, i) (x, i)).re ≤ hi := by
  rw [rawPair_weighted_trace_eq v φ hW (fun x => χ_a x ^ 2)]
  have heach : ∀ X : Finset (Sites d L),
      lo * ‖labelAmp d L l v φ ω X‖ ^ 2 ≤ (∑ x ∈ X, χ_a x ^ 2) * ‖labelAmp d L l v φ ω X‖ ^ 2 ∧
      (∑ x ∈ X, χ_a x ^ 2) * ‖labelAmp d L l v φ ω X‖ ^ 2 ≤ hi * ‖labelAmp d L l v φ ω X‖ ^ 2 := by
    intro X
    by_cases hP : lo ≤ blockCount χ_a X ∧ blockCount χ_a X ≤ hi
    · exact ⟨mul_le_mul_of_nonneg_right hP.1 (sq_nonneg _),
        mul_le_mul_of_nonneg_right hP.2 (sq_nonneg _)⟩
    · have h0 : labelAmp d L l v φ ω X = 0 :=
        labelAmp_eq_zero_of_holes
          (P := fun Z => lo ≤ blockCount χ_a Z ∧ blockCount χ_a Z ≤ hi)
          (fun η hnot => by_contra fun hne => hnot (hsupp η hne)) v ω hP
      simp [h0]
  have hlo := Finset.sum_le_sum (s := Finset.univ) fun X _ => (heach X).1
  have hhi := Finset.sum_le_sum (s := Finset.univ) fun X _ => (heach X).2
  rw [← Finset.mul_sum] at hlo hhi
  change lo * spinLabelWeight d L l v φ ω ≤ _ at hlo
  change _ ≤ hi * spinLabelWeight d L l v φ ω at hhi
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hlo (show 0 ≤ 1 / spinLabelWeight d L l v φ ω by positivity)
    rwa [show (1 / spinLabelWeight d L l v φ ω) * (lo * spinLabelWeight d L l v φ ω) = lo by
      field_simp [hW.ne']] at h1
  · have h1 := mul_le_mul_of_nonneg_left hhi (show 0 ≤ 1 / spinLabelWeight d L l v φ ω by positivity)
    rwa [show (1 / spinLabelWeight d L l v φ ω) * (hi * spinLabelWeight d L l v φ ω) = hi by
      field_simp [hW.ne']] at h1

/-- For each positive-weight outcome `(v, ω)`, the support condition on `f`
gives the occupancy bounds for every full cube of `rawPair` in Lemma 4.5. -/
theorem rawPair_fits_full_of_support {q : ℕ} (D : Grid d L q)
    {J b : ℝ} (hJ : 0 < J) {u : Sites d L → Kind} {f : TJConf (Sites d L) → ℂ}
    (hfits : ∀ η, f η ≠ 0 → ∀ a ∈ corners d L q, D.fits J b (u a) a (holes η))
    {a : Sites d L} (ha : a ∈ corners d L q) (hfull : u a = .full)
    (v : Sites d L)
    {ω : Sites d L → Label (Sites d L)}
    (hW : 0 < spinLabelWeight d L l v f ω) :
    let m₀ := rhoStarConst d * width d J q ^ d.toNat
    (1 - b) * m₀ ≤
      ∑ x : Sites d L, D.χ a x ^ 2 *
        ∑ i : Fin 2, ((rawPair d L l v f ω).Γ (x, i) (x, i)).re ∧
    ∑ x : Sites d L, D.χ a x ^ 2 *
        ∑ i : Fin 2, ((rawPair d L l v f ω).Γ (x, i) (x, i)).re ≤
      (2 + b) * m₀ := by
  intro m₀
  have hm₀_pos : 0 < m₀ := by
    have hρ := Sec1.rhoStarConst_pos d
    have hR := polaronR_pos d (show 0 < 4 / J by positivity)
    have hq : (0 : ℝ) < q := by exact_mod_cast D.positive
    dsimp only [m₀, width]; positivity
  refine rawPair_blockCount_bounds v ?_ hW
  intro η hne
  have hfit_a := hfits η hne a ha
  rw [hfull] at hfit_a
  simp only [Grid.fits, Grid.occ] at hfit_a
  exact ⟨(le_div_iff₀ hm₀_pos).mp hfit_a.1, (div_le_iff₀ hm₀_pos).mp hfit_a.2⟩

/-- Specialization to the phase measurement. -/
theorem rawPair_fits_full {N_read q : ℕ} [NeZero N_read] (D : Grid d L q)
    {J b : ℝ} (hJ : 0 < J) {u : Sites d L → Kind} {f : Wave d L}
    (hfits : ∀ η, f η ≠ 0 → ∀ a ∈ corners d L q, D.fits J b (u a) a (holes η))
    {a : Sites d L} (ha : a ∈ corners d L q) (hfull : u a = .full)
    (v : Sites d L) (Y_zone : Region d L) (s : Sites d L → ZMod N_read)
    {ω : Sites d L → Label (Sites d L)}
    (hW : 0 < spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω) :
    let m₀ := rhoStarConst d * width d J q ^ d.toNat
    (1 - b) * m₀ ≤
      ∑ x : Sites d L, D.χ a x ^ 2 *
        ∑ i : Fin 2, ((rawPair d L l v (readWave d L l N_read v Y_zone s f) ω).Γ (x, i) (x, i)).re ∧
    ∑ x : Sites d L, D.χ a x ^ 2 *
        ∑ i : Fin 2, ((rawPair d L l v (readWave d L l N_read v Y_zone s f) ω).Γ (x, i) (x, i)).re ≤
      (2 + b) * m₀ := by
  exact rawPair_fits_full_of_support D hJ (readWave_fits D v Y_zone s hfits) ha hfull v hW

/-! ### Part 5: `Γ`-invariance and `allMeasure` integrability of one-body functionals -/

/-- The column-sum of `sq2 (M *ᵥ p.deltaColumn x y k)` depends on `p` solely through `p.Γ`. -/
lemma sum_sq2_mulVec_deltaColumn (p : Pair d L) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (x y : Sites d L) :
    ∑ k : Orb d L, sq2 (M *ᵥ p.deltaColumn x y k) =
      ∑ i : Fin 2, (∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
        M i j₁ * star (M i j₂) *
          (p.Γ (y, j₁) (y, j₂) - p.Γ (y, j₁) (x, j₂) -
           p.Γ (x, j₁) (y, j₂) + p.Γ (x, j₁) (x, j₂))).re := by
  unfold sq2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hterm : ∀ k : Orb d L,
      ‖(M *ᵥ p.deltaColumn x y k) i‖ ^ 2 =
      (∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
        M i j₁ * star (M i j₂) *
          ((p.F (y, j₁) k - p.F (x, j₁) k) * star (p.F (y, j₂) k - p.F (x, j₂) k))).re := by
    intro k
    have hexp : ((‖(M *ᵥ p.deltaColumn x y k) i‖ ^ 2 : ℝ) : ℂ) =
        ((M *ᵥ p.deltaColumn x y k) i) * star ((M *ᵥ p.deltaColumn x y k) i) := by
      rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have hre := congrArg Complex.re hexp
    rw [Complex.ofReal_re] at hre
    rw [hre]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Pair.deltaColumn, star_sum, star_mul',
      Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by ring
  simp_rw [hterm, ← Complex.re_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₂ _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  simp only [Pair.Γ, Matrix.mul_apply, Matrix.conjTranspose_apply, star_sub]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma sum_sq2_deltaColumn (p : Pair d L) (x y : Sites d L) :
    ∑ k : Orb d L, sq2 (p.deltaColumn x y k) =
      ∑ i : Fin 2,
        ((p.Γ (y, i) (y, i)).re - (p.Γ (y, i) (x, i)).re -
         (p.Γ (x, i) (y, i)).re + (p.Γ (x, i) (x, i)).re) := by
  have h := sum_sq2_mulVec_deltaColumn p (1 : Matrix (Fin 2) (Fin 2) ℂ) x y
  simp only [Matrix.one_mulVec] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j₁ _ hj₁ => by simp [Ne.symm hj₁]) (by simp),
    Finset.sum_eq_single i (fun j₂ _ hj₂ => by simp [Ne.symm hj₂]) (by simp)]
  simp

lemma measurable_weighted_rawDensityMatrix (v : Sites d L)
    (φ : TJConf (Sites d L) → ℂ) (a b : Orb d L) :
    Measurable (fun ω : Sites d L → Label (Sites d L) =>
      ((spinLabelWeight d L l v φ ω : ℝ) : ℂ) * rawDensityMatrix d L l v φ ω a b) := by
  have heq : ∀ ω, ((spinLabelWeight d L l v φ ω : ℝ) : ℂ) * rawDensityMatrix d L l v φ ω a b =
      ∑ Y : Finset (Sites d L),
        (labelSpinor d L l v ω a.1 a.2 *
          amp (stdSign (Sites d L)).sgn (labelAmp d L l v φ ω) Y a.1) *
        star (labelSpinor d L l v ω b.1 b.2 *
          amp (stdSign (Sites d L)).sgn (labelAmp d L l v φ ω) Y b.1) := by
    intro ω
    by_cases hW : spinLabelWeight d L l v φ ω = 0
    · rw [hW, Complex.ofReal_zero, zero_mul]
      have hX0 : ∀ X, labelAmp d L l v φ ω X = 0 := fun X => by
        have hsq : ‖labelAmp d L l v φ ω X‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hW X (Finset.mem_univ X)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      refine (Finset.sum_eq_zero fun Y _ => ?_).symm
      unfold amp
      split_ifs <;> simp [hX0]
    · have hW_pos : 0 < spinLabelWeight d L l v φ ω :=
        lt_of_le_of_ne (spinLabelWeight_nonneg v φ ω) (Ne.symm hW)
      simp only [rawDensityMatrix, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Y _ => ?_
      unfold normOneHoleAmp
      rw [ite_eq_right hW,ite_eq_right hW]
      simp only [star_mul', RCLike.star_def, Complex.conj_ofReal]
      have hcancel : ((spinLabelWeight d L l v φ ω : ℝ) : ℂ) *
          ((1 / Real.sqrt (spinLabelWeight d L l v φ ω) : ℝ) : ℂ) *
          ((1 / Real.sqrt (spinLabelWeight d L l v φ ω) : ℝ) : ℂ) = 1 := by
        norm_cast
        rw [mul_assoc, one_div, ← mul_inv, Real.mul_self_sqrt hW_pos.le,
          mul_inv_cancel₀ hW_pos.ne']
      linear_combination
        (labelSpinor d L l v ω a.1 a.2 *
          amp (stdSign (Sites d L)).sgn (labelAmp d L l v φ ω) Y a.1) *
        (conj (labelSpinor d L l v ω b.1 b.2) *
          conj (amp (stdSign (Sites d L)).sgn (labelAmp d L l v φ ω) Y b.1)) * hcancel
  simp_rw [heq]
  have hamp_meas : ∀ Y x, Measurable (fun ω : Sites d L → Label (Sites d L) =>
      amp (stdSign (Sites d L)).sgn (labelAmp d L l v φ ω) Y x) := by
    intro Y x
    unfold amp
    by_cases hx : x ∈ Y
    · simp only [ite_eq_left hx]; exact measurable_const
    · simp only [ite_eq_right hx, smul_eq_mul]
      exact measurable_const.mul (measurable_labelAmp_bounded v φ (insert x Y)).1
  refine Finset.measurable_sum _ fun Y _ => ?_
  refine ((measurable_labelSpinor v a.1 a.2).mul (hamp_meas Y a.1)).mul ?_
  exact Complex.continuous_conj.measurable.comp
    ((measurable_labelSpinor v b.1 b.2).mul (hamp_meas Y b.1))

lemma measurable_rawDensityMatrix (v : Sites d L)
    (φ : TJConf (Sites d L) → ℂ) (a b : Orb d L) :
    Measurable (fun ω : Sites d L → Label (Sites d L) => rawDensityMatrix d L l v φ ω a b) := by
  let G : (Sites d L → Label (Sites d L)) → ℂ := fun ω =>
    ((spinLabelWeight d L l v φ ω : ℝ) : ℂ) * rawDensityMatrix d L l v φ ω a b
  have hGm : Measurable G := measurable_weighted_rawDensityMatrix v φ a b
  have heq : (fun ω => rawDensityMatrix d L l v φ ω a b) =
      fun ω => if spinLabelWeight d L l v φ ω = 0 then 0
        else (((spinLabelWeight d L l v φ ω)⁻¹ : ℝ) : ℂ) * G ω := by
    funext ω
    by_cases hW : spinLabelWeight d L l v φ ω = 0
    · simp [rawDensityMatrix, normOneHoleAmp, hW]
    · dsimp only [G]
      rw [ite_eq_right hW, ← mul_assoc, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hW, Complex.ofReal_one, one_mul]
  rw [heq]
  refine Measurable.ite
    ((measurableSet_singleton (0 : ℝ)).preimage (measurable_spinLabelWeight v φ))
    measurable_const ?_
  exact (Complex.continuous_ofReal.measurable.comp
    (measurable_spinLabelWeight v φ).inv).mul hGm

/-- Joint expectation `𝔼_σ[Φ(v, s, ω)]` over cell-shift `v ~ v_law`, selective cell-exchange
outcome `s : Sites d L → ZMod N_read`, and spin label `ω ~ allMeasure`, weighted by `W_{v,s,ω}`. -/
def labelMean (d : Dim) (L l N_read : ℕ) [NeZero L] [NeZero N_read]
    (v_law : Law (Sites d L)) (Y_zone : Region d L) (f : Wave d L)
    (Φ : Sites d L → (Sites d L → ZMod N_read) →
      (Sites d L → Label (Sites d L)) → ℝ) : ℝ :=
  v_law.mean fun v =>
    ∑ s : Sites d L → ZMod N_read,
      ∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω * Φ v s ω
        ∂allMeasure (Sites d L) (Sites d L)

theorem labelMean_const {N_read : ℕ} [NeZero N_read] (hN : 2 ≤ N_read)
    (v_law : Law (Sites d L)) (Y_zone : Region d L) (f : Wave d L) (c : ℝ) :
    labelMean d L l N_read v_law Y_zone f (fun _ _ _ => c) = c * nsq f := by
  unfold labelMean
  have hv : ∀ v : Sites d L,
      (∑ s : Sites d L → ZMod N_read,
        ∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω * c
          ∂allMeasure (Sites d L) (Sites d L)) = c * nsq f := by
    intro v
    have hs : ∀ s : Sites d L → ZMod N_read,
        (∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω * c
          ∂allMeasure (Sites d L) (Sites d L)) =
        c * ‖readAmp d L l N_read v Y_zone s f‖ ^ 2 := by
      intro s
      rw [integral_mul_const, (integral_spinLabelWeight v _).2,
        ← norm_readAmp_sq_eq_nsq, mul_comm]
    simp_rw [hs, ← Finset.mul_sum, sum_readAmp_norm_sq hN]
  simp_rw [hv]
  exact v_law.mean_const _

theorem labelMean_rawPair_localTrace {N_read : ℕ} [NeZero N_read] (hN : 2 ≤ N_read)
    (v_law : Law (Sites d L)) (Y_zone B : Region d L) (f : Wave d L) :
    labelMean d L l N_read v_law Y_zone f
      (fun v s ω => (rawPair d L l v (readWave d L l N_read v Y_zone s f) ω).localTrace B) =
    occupation d B f := by
  unfold labelMean
  have hv : ∀ v : Sites d L,
      (∑ s : Sites d L → ZMod N_read,
        ∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω *
          (rawPair d L l v (readWave d L l N_read v Y_zone s f) ω).localTrace B
          ∂allMeasure (Sites d L) (Sites d L)) = occupation d B f := by
    intro v
    have hs : ∀ s : Sites d L → ZMod N_read,
        (∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω *
          (rawPair d L l v (readWave d L l N_read v Y_zone s f) ω).localTrace B
          ∂allMeasure (Sites d L) (Sites d L)) =
        occupation d B (readWave d L l N_read v Y_zone s f) := by
      intro s
      let φ := readWave d L l N_read v Y_zone s f
      have htr : ∀ ω, spinLabelWeight d L l v φ ω * (rawPair d L l v φ ω).localTrace B =
          ∑ X : Finset (Sites d L), ((X ∩ B).card : ℝ) * ‖labelAmp d L l v φ ω X‖ ^ 2 := by
        intro ω
        have h1 : (rawPair d L l v φ ω).localTrace B =
            ∑ x : Sites d L, (if x ∈ B then (1 : ℝ) else 0) *
              ∑ i : Fin 2, ((rawPair d L l v φ ω).Γ (x, i) (x, i)).re := by
          unfold Pair.localTrace
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
        rw [h1, spinLabelWeight_mul_rawPair_trace]
        refine Finset.sum_congr rfl fun X _ => ?_
        congr 1
        simp only [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hint_eq : (∫ ω, spinLabelWeight d L l v φ ω * (rawPair d L l v φ ω).localTrace B
          ∂allMeasure (Sites d L) (Sites d L)) =
          ∫ ω, (∑ X : Finset (Sites d L), ((X ∩ B).card : ℝ) * ‖labelAmp d L l v φ ω X‖ ^ 2)
            ∂allMeasure (Sites d L) (Sites d L) :=
        integral_congr_ae (Filter.Eventually.of_forall htr)
      exact hint_eq.trans (integral_labelAmp_holes_expect (l := l) v φ (fun X => ((X ∩ B).card : ℝ))).2
    exact (Finset.sum_congr rfl fun s _ => hs s).trans
      (sum_readWave_occupation (l := l) hN v Y_zone B f)
  have hmean_eq : v_law.mean (fun v =>
      ∑ s : Sites d L → ZMod N_read,
        ∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω *
          (rawPair d L l v (readWave d L l N_read v Y_zone s f) ω).localTrace B
          ∂allMeasure (Sites d L) (Sites d L)) =
      v_law.mean (fun _ => occupation d B f) := by
    congr 1; funext v; exact hv v
  exact hmean_eq.trans (v_law.mean_const _)

theorem labelMean_scalePair_rawPair_localTrace {N_read : ℕ} [NeZero N_read] (hN : 2 ≤ N_read)
    (v_law : Law (Sites d L)) (Y_zone : Region d L)
    (u : Sites d L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) (f : Wave d L) :
    labelMean d L l N_read v_law Y_zone f
      (fun v s ω => (scalePair (rawPair d L l v (readWave d L l N_read v Y_zone s f) ω) u hu).localTrace
        Finset.univ) =
    weightedOccupation u f := by
  unfold labelMean
  have hv : ∀ v : Sites d L,
      (∑ s : Sites d L → ZMod N_read,
        ∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω *
          (scalePair (rawPair d L l v (readWave d L l N_read v Y_zone s f) ω) u hu).localTrace Finset.univ
          ∂allMeasure (Sites d L) (Sites d L)) = weightedOccupation u f := by
    intro v
    have hs : ∀ s : Sites d L → ZMod N_read,
        (∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω *
          (scalePair (rawPair d L l v (readWave d L l N_read v Y_zone s f) ω) u hu).localTrace Finset.univ
          ∂allMeasure (Sites d L) (Sites d L)) =
        weightedOccupation u (readWave d L l N_read v Y_zone s f) := by
      intro s
      let φ := readWave d L l N_read v Y_zone s f
      have htr : ∀ ω, spinLabelWeight d L l v φ ω *
          (scalePair (rawPair d L l v φ ω) u hu).localTrace Finset.univ =
          ∑ X : Finset (Sites d L), blockCount u X * ‖labelAmp d L l v φ ω X‖ ^ 2 := by
        intro ω
        rw [scalePair_localTrace, spinLabelWeight_mul_rawPair_trace]
        rfl
      have hint_eq : (∫ ω, spinLabelWeight d L l v φ ω *
          (scalePair (rawPair d L l v φ ω) u hu).localTrace Finset.univ
          ∂allMeasure (Sites d L) (Sites d L)) =
          ∫ ω, (∑ X : Finset (Sites d L), blockCount u X * ‖labelAmp d L l v φ ω X‖ ^ 2)
            ∂allMeasure (Sites d L) (Sites d L) :=
        integral_congr_ae (Filter.Eventually.of_forall htr)
      rw [hint_eq, (integral_labelAmp_holes_expect (l := l) v φ (blockCount u)).2,
        weightedOccupation_eq_blockCount]
    exact (Finset.sum_congr rfl fun s _ => hs s).trans
      (sum_readWave_weightedOccupation (l := l) hN v Y_zone u f)
  have hmean_eq : v_law.mean (fun v =>
      ∑ s : Sites d L → ZMod N_read,
        ∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω *
          (scalePair (rawPair d L l v (readWave d L l N_read v Y_zone s f) ω) u hu).localTrace Finset.univ
          ∂allMeasure (Sites d L) (Sites d L)) =
      v_law.mean (fun _ => weightedOccupation u f) := by
    congr 1; funext v; exact hv v
  exact hmean_eq.trans (v_law.mean_const _)

end SpinLabels

end Outside
end WeakExchange
