-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Sec7Flip
import all HubbardFerro.Typical.Section41Front

/-!
# Cells in the spin window

Removing cells that straddle the faces leaves at least the half-open window
shrunk by one cell diameter on each face. We use the same inner set for
every coherent label belonging to the measurement outcome.
-/

@[expose] public section
noncomputable section

namespace HubbardSurface.Sec7

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface.Sec1
open HubbardTexture (TorMom)
open scoped BigOperators InnerProductSpace Matrix ComplexOrder ComplexConjugate ENNReal


private lemma coord_le_dist {d L : ℕ} [NeZero L] (x y : Site d L) (j : Fin d) :
    |(torusCoord (x j - y j) : ℝ)| ≤ (torusMaxDist x y : ℝ) := by
  have he (a : ZMod L) : |torusCoord a| = ((min a.val (L - a.val) : ℕ) : ℤ) := by
    have hv := ZMod.val_lt a
    unfold torusCoord
    split_ifs
    · rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_nonpos (by omega)]; omega
  have hle : min (x j - y j).val (L - (x j - y j).val) ≤ torusMaxDist x y :=
    Finset.le_sup (f := fun i => min (x i - y i).val (L - (x i - y i).val)) (Finset.mem_univ j)
  rw [← Int.cast_abs, he, Int.cast_natCast]
  exact_mod_cast hle

lemma window_self (d : Dim) (L : ℕ) [NeZero L] {R ℓ : ℝ} (hR : 0 < R) (hℓ : 0 < ℓ)
    (x : Site d.toNat L) : x ∈ typicalWindowBox d L R ℓ x := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
  have h0 : windowCoord (0 : ZMod L) = 0 := by simp [windowCoord, NeZero.pos L]
  rw [sub_self, h0, Int.cast_zero]
  exact ⟨neg_nonpos.mpr (by positivity), by positivity⟩

private lemma nearby_in_window (d : Dim) (L : ℕ) [NeZero L] {R ℓ ξ : ℝ}
    (hL : ℓ * R < (L : ℝ) / 2) {x y z : Site d.toNat L}
    (hy : y ∈ typicalWindowBox d L R (ℓ - 2 * ξ) x) (hd : (torusMaxDist z y : ℝ) ≤ ξ * R) :
    z ∈ typicalWindowBox d L R ℓ x := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
  let b := torusCoord (z j - y j) + windowCoord (y j - x j)
  have hb : (b : ZMod L) = z j - x j := by
    unfold b
    rw [Int.cast_add, torusCoord_coe_zmod, windowCoord_coe_zmod, sub_add_sub_cancel]
  have hj := (Finset.mem_filter.mp hy).2 j
  have hv := abs_le.mp ((coord_le_dist z y j).trans hd)
  have ht : -(ℓ * R / 2) ≤ (b : ℝ) ∧ (b : ℝ) < ℓ * R / 2 := by
    unfold b; push_cast; constructor <;> linarith [hj.1, hj.2, hv.1, hv.2]
  have h1 : -(L : ℤ) ≤ 2 * b := by
    have : -(L : ℝ) ≤ 2 * (b : ℝ) := by linarith [ht.1, Nat.cast_nonneg (α := ℝ) L]
    exact_mod_cast this
  have h2 : 2 * b < (L : ℤ) := by
    have : 2 * (b : ℝ) < (L : ℝ) := by linarith [ht.2, Nat.cast_nonneg (α := ℝ) L]
    exact_mod_cast this
  rw [← hb, windowCoord_eq_of_bounds h1 h2]
  exact ht

namespace Retained

variable {d : Dim} {L : ℕ} [NeZero L] {R : ℝ} {h : ℕ} (A : Retained d L R h)


def cell (s : Fin A.M) (c : Fin (A.nCell s)) :=
  Finset.univ.filter fun x => A.cellOf s x = c
def inside (s : Fin A.M) (W : Finset (Site d.toNat L)) :=
  Finset.univ.filter fun c => (A.cell s c).Nonempty ∧ A.cell s c ⊆ W
def innerSites (s : Fin A.M) (W : Finset (Site d.toNat L)) :=
  (A.inside s W).biUnion (A.cell s)

lemma cell_of_mem {s : Fin A.M} {c : Fin (A.nCell s)} {z : Site d.toNat L}
    (hz : z ∈ A.cell s c) : A.cellOf s z = c := (Finset.mem_filter.mp hz).2

lemma cell_properties (s : Fin A.M) :
    (∀ ω c, ∑ a : Fin 3, (A.cellDir s ω c a) ^ 2 = 1) ∧
    (∀ ω x, A.cellDir s ω (A.cellOf s x) = blochVec (A.χ_tor s ω x)) ∧
    (∀ c (x y : Site d.toNat L), A.cellOf s x = c → A.cellOf s y = c →
      (torusMaxDist x y : ℝ) ≤ A.ξ * R) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, h2, h3, _⟩ := A.cells s
  exact ⟨h1, h2, h3⟩

lemma disjoint_cells (s : Fin A.M) (W : Finset (Site d.toNat L)) :
    Set.PairwiseDisjoint (A.inside s W) (A.cell s) := by
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  exact fun _ hi hj => hij ((A.cell_of_mem hi).symm.trans (A.cell_of_mem hj))

lemma inner_subset (s : Fin A.M) (W : Finset (Site d.toNat L)) :
    A.innerSites s W ⊆ W := by
  intro y hy
  obtain ⟨c, hc, hm⟩ := Finset.mem_biUnion.mp hy
  exact (Finset.mem_filter.mp hc).2.2 hm

lemma cell_card_le (s : Fin A.M) (c : Fin (A.nCell s)) :
    ((A.cell s c).card : ℝ) ≤ (2 * A.ξ * R + 1) ^ d.toNat := by
  have hR := A.Rpos
  have hξ := A.hξ
  by_cases hne : (A.cell s c).Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hsub : A.cell s c ⊆ windowBox d L R (2 * A.ξ) x := by
      intro y hy
      have hd := (A.cell_properties s).2.2 c y x (A.cell_of_mem hy) (A.cell_of_mem hx)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j =>
        (coord_le_dist y x j).trans (by linarith)⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (HubbardFerro.Assembly.windowBox_card_bounds d L hR.le (by positivity) x).1
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

lemma inner_contains (s : Fin A.M) {ℓ : ℝ} (hL : ℓ * R < (L : ℝ) / 2) (x : Site d.toNat L) :
    typicalWindowBox d L R (ℓ - 2 * A.ξ) x ⊆ A.innerSites s (typicalWindowBox d L R ℓ x) := by
  intro y hy
  have hmem : y ∈ A.cell s (A.cellOf s y) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  refine Finset.mem_biUnion.mpr ⟨A.cellOf s y, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ⟨y, hmem⟩, ?_⟩, hmem⟩
  intro z hz
  exact nearby_in_window d L hL hy
    ((A.cell_properties s).2.2 _ z y (A.cell_of_mem hz) rfl)

def shellBound (ℓ : ℝ) :=
  ((typicalWindowBox d L R ℓ 0).card : ℝ) - (max 0 ((ℓ - 2 * A.ξ) * R - 1)) ^ d.toNat

lemma missing_le (s : Fin A.M) {ℓ : ℝ} (hξ : 2 * A.ξ < ℓ) (hL : ℓ * R < (L : ℝ) / 2)
    (x : Site d.toNat L) :
    let W := typicalWindowBox d L R ℓ x
    ((W \ A.innerSites s W).card : ℝ) ≤ A.shellBound ℓ := by
  intro W
  have hL' : (ℓ - 2 * A.ξ) * R < (L : ℝ) / 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith [A.hξ]) A.Rpos.le) hL
  have hlo := (typicalWindowBox_card_bounds d L A.Rpos (sub_pos.mpr hξ) hL').1
  have hi : ((typicalWindowBox d L R (ℓ - 2 * A.ξ) x).card : ℝ) ≤ (A.innerSites s W).card :=
    Nat.cast_le.mpr (Finset.card_le_card (A.inner_contains s hL x))
  rw [typicalWindowBox_card_eq_zero] at hi
  rw [Finset.card_sdiff_of_subset (A.inner_subset s W),
    Nat.cast_sub (Finset.card_le_card (A.inner_subset s W))]
  unfold shellBound
  rw [← typicalWindowBox_card_eq_zero d L R ℓ x]
  exact sub_le_sub_left (hlo.trans hi) _

lemma inside_size (s : Fin A.M) (W : Finset (Site d.toNat L)) :
    ∑ c ∈ A.inside s W, ((A.cell s c).card : ℝ) = ((A.innerSites s W).card : ℝ) := by
  rw [innerSites, Finset.card_biUnion (A.disjoint_cells s W), Nat.cast_sum]

lemma cell_penalty_le (s : Fin A.M) (W X : Finset (Site d.toNat L)) :
    (∑ c ∈ A.inside s W, (((A.cell s c \ X).card : ℝ) / 2 + 1) ^ 2) ≤
      3 * (2 * A.ξ * R + 1) ^ d.toNat * W.card := by
  have hξ := A.hξ
  have hr := A.Rpos
  calc
    _ ≤ ∑ c ∈ A.inside s W, 3 * (2 * A.ξ * R + 1) ^ d.toNat * ((A.cell s c).card : ℝ) := by
      refine Finset.sum_le_sum fun c hc => ?_
      have hpos : (1 : ℝ) ≤ (A.cell s c).card :=
        Nat.one_le_cast.mpr (Finset.card_pos.mpr (Finset.mem_filter.mp hc).2.1)
      have hle : ((A.cell s c \ X).card : ℝ) ≤ (A.cell s c).card :=
        Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
      refine (pow_le_pow_left₀ (by positivity)
        (show ((A.cell s c \ X).card : ℝ) / 2 + 1 ≤ 3 / 2 * ((A.cell s c).card : ℝ) by
          linarith) 2).trans ?_
      nlinarith [mul_le_mul_of_nonneg_right (A.cell_card_le s c) (Nat.cast_nonneg (A.cell s c).card)]
    _ ≤ _ := by
      rw [← Finset.mul_sum, A.inside_size]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card (A.inner_subset s W)))
        (by positivity)

end Retained
/-- At fixed tolerance the inner windows miss a negligible fraction, and no
individual cell or fixed number of holes occupies a significant fraction. -/
structure ThinCells {d : Dim} {L : ℕ} [NeZero L] {R : ℝ} {h : ℕ}
    (A : Retained d L R h) (ℓ β K : ℝ) : Prop where
  small : A.ξ ≤ β
  large : K ≤ β * ((typicalWindowBox d L R ℓ 0).card : ℝ)
  volume : ℓ ^ d.toNat / 2 ≤
    (R ^ d.toNat)⁻¹ * ((typicalWindowBox d L R ℓ 0).card : ℝ)
  cell : (2 * A.ξ * R + 1) ^ d.toNat ≤ β * ((typicalWindowBox d L R ℓ 0).card : ℝ)
  shell : ∀ s x, let W := typicalWindowBox d L R ℓ x
    ((W \ A.innerSites s W).card : ℝ) ≤ β * W.card

lemma inverse_volume_zero (d : Dim) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    Tendsto (fun n => (R n ^ d.toNat)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop
    (show d.toNat ≠ 0 by cases d <;> decide)).comp hR)

namespace RegularSequence
variable {d : Dim} {L : ℕ → ℕ} [∀ n, NeZero (L n)] {R : ℕ → ℝ} {h : ℕ → ℕ}
  {A : ∀ n, Retained d (L n) (R n) (h n)}

variable {ℓ : ℝ} (H : RegularSequence d ℓ A)

lemma thin_cells (hℓ : 0 < ℓ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n) atTop atTop)
    (hξ : Tendsto (fun n => (A n).ξ) atTop (𝓝 0))
    {β : ℝ} (hβ : 0 < β) (K : ℝ) : ∀ᶠ n in atTop, ThinCells (A n) ℓ β K := by
  let r (n : ℕ) := (R n ^ d.toNat)⁻¹
  let m (n : ℕ) : ℝ := (typicalWindowBox d (L n) (R n) ℓ 0).card
  have hm : Tendsto (fun n => r n * m n) atTop (𝓝 (ℓ ^ d.toNat)) :=
    typicalWindow_scaled_card_tendsto d hℓ L R (fun n => (A n).Rpos) hR hLR
  have hi := tendsto_inv_atTop_zero.comp hR
  have hcell : Tendsto (fun n => r n * (2 * (A n).ξ * R n + 1) ^ d.toNat) atTop (𝓝 0) := by
    have ht := ((hξ.const_mul 2).add hi).pow d.toNat
    rw [mul_zero, zero_add, zero_pow (show d.toNat ≠ 0 by cases d <;> decide)] at ht
    refine ht.congr fun n => ?_
    have hp := (A n).Rpos
    unfold r
    rw [inv_mul_eq_div, ← div_pow, add_div, mul_div_cancel_right₀ _ hp.ne', one_div]
    rfl
  have hs : Tendsto (fun n => r n * (A n).shellBound ℓ) atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := ℓ) |>.sub (hξ.const_mul 2)).sub hi
    have hmax := (ht.max (tendsto_const_nhds (x := (0 : ℝ)))).pow d.toNat
    rw [mul_zero, sub_zero, sub_zero, max_eq_left hℓ.le] at hmax
    have had := hm.sub hmax
    rw [sub_self] at had
    refine had.congr fun n => ?_
    have hp := (A n).Rpos
    unfold Retained.shellBound
    rw [mul_sub]
    congr 1
    change max (ℓ - 2 * (A n).ξ - (R n)⁻¹) 0 ^ d.toNat =
      (R n ^ d.toNat)⁻¹ * (max 0 ((ℓ - 2 * (A n).ξ) * R n - 1)) ^ d.toNat
    rw [inv_mul_eq_div, ← div_pow, ← max_div_div_right hp.le, zero_div,
      sub_div, mul_div_cancel_right₀ _ hp.ne', one_div, max_comm]
  let δ := β * (ℓ ^ d.toNat / 2)
  have hδ : 0 < δ := by unfold δ; positivity
  have hk := (inverse_volume_zero d hR).mul_const K
  rw [zero_mul] at hk
  filter_upwards [hm.eventually (lt_mem_nhds (half_lt_self (pow_pos hℓ _))),
    hcell.eventually (gt_mem_nhds hδ), hs.eventually (gt_mem_nhds hδ),
    hk.eventually (gt_mem_nhds hδ), hξ.eventually (gt_mem_nhds hβ),
    hξ.eventually (gt_mem_nhds (half_pos hℓ)), hLR.eventually_gt_atTop (2 * ℓ)]
    with n hmn hcn hsn hkn hbn hx hl
  have hr : 0 < r n := inv_pos.mpr (pow_pos (A n).Rpos _)
  have hlim : δ ≤ r n * (β * m n) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hmn.le hβ.le
  refine ⟨hbn.le, le_of_mul_le_mul_left (hkn.le.trans hlim) hr, hmn.le,
    le_of_mul_le_mul_left (hcn.le.trans hlim) hr, ?_⟩
  intro s x W
  have hL : ℓ * R n < (L n : ℝ) / 2 := by linarith [(lt_div_iff₀ (A n).Rpos).mp hl]
  refine ((A n).missing_le s (by linarith : 2 * (A n).ξ < ℓ) hL x).trans ?_
  unfold W
  rw [typicalWindowBox_card_eq_zero]
  exact le_of_mul_le_mul_left (hsn.le.trans hlim) hr

end RegularSequence

end HubbardSurface.Sec7
