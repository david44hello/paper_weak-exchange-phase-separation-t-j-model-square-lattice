-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeAngleSpin
public import WeakExchange.AngleMeanCorrelation
import Mathlib

/-!
# The mean of the two-cell price over a window (`SquareTJ.CrudeAngleWindow`)

Second step of Lemma 5.1. For a hole at `x` and a window `B` with at least `c β²` sites, the mean
over `z, z' ∈ B` of the price for the difference of the directions of the cells of `z` and `z'`
is at most `32 l⁻² n(x) + C σ_β(x)`, where `σ_β` is `Crude.sigmaAt` at the scale `β`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeAngle

open WeakExchange CellSurface AngleMean
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

variable {L : ℕ} [NeZero L]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- A sum over the cells of the sites of `B` counts every site at most `M` times. -/
lemma sum_cells_le {cell : Sites .d2 L → ι} {B W : Region .d2 L} {M : ℝ} (hM0 : 0 ≤ M)
    (hW : ∀ z ∈ B, Wall.cellOf cell (cell z) ⊆ W)
    (hM : ∀ z ∈ B, ((Wall.cellOf cell (cell z)).card : ℝ) ≤ M)
    {g : Sites .d2 L → ℝ} (hg : ∀ p, 0 ≤ g p) :
    ∑ z ∈ B, ∑ p ∈ Wall.cellOf cell (cell z), g p ≤ M * ∑ p ∈ W, g p := by
  classical
  have h1 : ∀ z ∈ B, ∑ p ∈ Wall.cellOf cell (cell z), g p =
      ∑ p ∈ W, if cell p = cell z then g p else 0 := by
    intro z hz
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [Wall.cellOf, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨hW z hz (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩), h⟩
    · exact fun h => h.2
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hg p)
  rcases (B.filter fun z => cell p = cell z).eq_empty_or_nonempty with h0 | ⟨z, hz⟩
  · rw [h0, Finset.card_empty, Nat.cast_zero]
    exact hM0
  · obtain ⟨hzB, hpz⟩ := Finset.mem_filter.mp hz
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hM z hzB)
    intro w hw
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ w, ((Finset.mem_filter.mp hw).2).symm.trans hpz⟩

omit [Fintype ι] in
/-- A crowded cell near `x` contains another hole near `x`. -/
lemma crowded_le_close {l h b ρ : ℕ} (hh : 2 ≤ h) {cell : Sites .d2 L → ι} {x z : Sites .d2 L}
    (hdiam : ∀ w, cell z = cell w → torusMaxDist z w ≤ 2 * l)
    (hxz : torusMaxDist x z ≤ ρ) (hb : ρ + 2 * l ≤ b) (f : Wave .d2 L) :
    crowdedCellHoleWt .d2 cell h x (cell z) f ≤ Crude.closeHoleWt .d2 b x f := by
  unfold crowdedCellHoleWt Crude.closeHoleWt
  refine Finset.sum_le_sum fun η _ => ?_
  by_cases hc : η x = none ∧ h ≤ (Wall.cellOf cell (cell z) ∩ holes η).card
  · rw [ite_eq_left hc]
    have herase : 0 < ((Wall.cellOf cell (cell z) ∩ holes η).erase x).card := by
      have h1 := Finset.pred_card_le_card_erase (s := Wall.cellOf cell (cell z) ∩ holes η) (a := x)
      have h2 := hc.2
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp herase
    obtain ⟨hwx, hwS⟩ := Finset.mem_erase.mp hw
    obtain ⟨hwc, hwh⟩ := Finset.mem_inter.mp hwS
    have hzw := hdiam w ((Finset.mem_filter.mp hwc).2).symm
    have hxw := (Wall.torusMaxDist_triangle x z w).trans (add_le_add hxz hzw)
    rw [ite_eq_left ⟨hc.1, w, hwh, hwx, hxw.trans hb⟩]
  · rw [ite_eq_right hc]
    split_ifs <;> positivity

/-- The four sums of `cellPairPrice` over a window. -/
theorem window_mean_le {l β ρ : ℕ} (hl : 2 ≤ l) (hβ : ρ + 2 * l ≤ 4 * β)
    {cell : Sites .d2 L → ι} {A : Finset ι} (hp : Wall.IsCellPartition .d2 l cell A)
    {x : Sites .d2 L} {B : Region .d2 L} (hA : ∀ z ∈ B, cell z ∈ A)
    (hB : ∀ z ∈ B, torusMaxDist x z ≤ ρ) (hc : 2 ≤ B.card) (f : Wave .d2 L) :
    ∑ z ∈ B, ∑ z' ∈ B, cellPairPrice .d2 l cell f x z z' ≤
      (B.card : ℝ) ^ 2 * (32 * (Exclusion.siteWt f x / (l : ℝ) ^ 2)) +
        256000 * (∑ p ∈ thicken .d2 (4 * (β : ℝ)) {x}, ∑ q ∈ thicken .d2 (4 * (β : ℝ)) {x},
          sing x p q f) +
        92168 * (B.card : ℝ) ^ 2 * Crude.closeHoleWt .d2 (4 * β) x f := by
  classical
  set W := thicken .d2 (4 * (β : ℝ)) {x} with hWdef
  set H := Crude.closeHoleWt .d2 (4 * β) x f with hHdef
  set T := ∑ p ∈ W, ∑ q ∈ W, sing x p q f with hTdef
  set n : ℝ := (B.card : ℝ) with hndef
  let D : Sites .d2 L → Region .d2 L := fun z => Wall.cellOf cell (cell z)
  have hn : 0 < n := by
    have : (2 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hc
    linarith
  have hM4 : (0 : ℝ) ≤ 4 * (l : ℝ) ^ 2 := by positivity
  have hH : 0 ≤ H := Crude.closeHoleWt_nonneg _ x f
  have hl0 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hdiam : ∀ z ∈ B, ∀ w, cell z = cell w → torusMaxDist z w ≤ 2 * l :=
    fun z hz w hw => hp.diam_le z w (hA z hz) hw
  have hnear : ∀ z ∈ B, ∀ p ∈ D z, torusMaxDist x p ≤ 4 * β := by
    intro z hz p hpz
    exact ((Wall.torusMaxDist_triangle x z p).trans
      (add_le_add (hB z hz) (hdiam z hz p ((Finset.mem_filter.mp hpz).2).symm))).trans hβ
  have hW : ∀ z ∈ B, D z ⊆ W := by
    intro z hz p hpz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, x, Finset.mem_singleton_self x, ?_⟩
    have h := hnear z hz p hpz
    rw [Wall.torusMaxDist_comm] at h
    exact_mod_cast h
  have hBW : B ⊆ W := by
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, x, Finset.mem_singleton_self x, ?_⟩
    have h := (hB z hz).trans (show ρ ≤ 4 * β by omega)
    rw [Wall.torusMaxDist_comm] at h
    exact_mod_cast h
  have hM : ∀ z ∈ B, ((D z).card : ℝ) ≤ 4 * (l : ℝ) ^ 2 := by
    intro z hz
    have h := hp.card_hi z (hA z hz)
    have h' : (D z).card ≤ (2 * l) ^ 2 := h
    calc ((D z).card : ℝ) ≤ (((2 * l) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr h'
      _ = 4 * (l : ℝ) ^ 2 := by push_cast; ring
  have hS := fun p q => sing_nonneg x p q f
  -- two different cells
  have hcross : ∑ z ∈ B, ∑ z' ∈ B, ∑ p ∈ D z, ∑ q ∈ D z', sing x p q f ≤
      16 * (l : ℝ) ^ 4 * T := by
    have h1 : ∀ z ∈ B, ∑ z' ∈ B, ∑ p ∈ D z, ∑ q ∈ D z', sing x p q f =
        ∑ p ∈ D z, ∑ z' ∈ B, ∑ q ∈ D z', sing x p q f := fun z _ => Finset.sum_comm
    rw [Finset.sum_congr rfl h1]
    refine (sum_cells_le (cell := cell) hM4 hW hM (g := fun p => ∑ z' ∈ B, ∑ q ∈ D z', sing x p q f)
      fun p => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun q _ => hS p q).trans ?_
    have h2 : ∑ p ∈ W, ∑ z' ∈ B, ∑ q ∈ D z', sing x p q f ≤
        ∑ p ∈ W, 4 * (l : ℝ) ^ 2 * ∑ q ∈ W, sing x p q f :=
      Finset.sum_le_sum fun p _ =>
        sum_cells_le (cell := cell) hM4 hW hM (g := fun q => sing x p q f) (hS p)
    rw [← Finset.mul_sum] at h2
    calc _ ≤ 4 * (l : ℝ) ^ 2 * (4 * (l : ℝ) ^ 2 * T) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hcross' : ∑ z ∈ B, ∑ z' ∈ B, ∑ p ∈ D z', ∑ q ∈ D z, sing x p q f ≤
      16 * (l : ℝ) ^ 4 * T := by
    rw [Finset.sum_comm]
    exact hcross
  -- one cell
  let G : Sites .d2 L → ℝ := fun p => ∑ u ∈ B, sing x p u f
  have hG : ∀ p, 0 ≤ G p := fun p => Finset.sum_nonneg fun u _ => hS p u
  have hGT : ∑ p ∈ W, G p ≤ T :=
    Finset.sum_le_sum fun p _ =>
      Finset.sum_le_sum_of_subset_of_nonneg hBW fun q _ _ => hS p q
  have hone : ∀ z ∈ B, ∑ p ∈ D z, ∑ q ∈ D z, sing x p q f ≤
      96 * (l : ℝ) ^ 2 / n * (∑ p ∈ D z, G p) + 144 * (l : ℝ) ^ 4 * H := by
    intro z hz
    have hGz : 0 ≤ ∑ p ∈ D z, G p := Finset.sum_nonneg fun p _ => hG p
    have h1 : ∀ p ∈ D z, ∀ q ∈ D z, sing x p q f ≤ 12 / n * (G p + G q) + 9 * H := by
      intro p hpz q hqz
      refine (sing_window (b := 4 * β) (B := B) (fun u hu => (hB u hu).trans (by omega)) hc
        (hnear z hz p hpz) (hnear z hz q hqz) f).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib]
    have h2 := Finset.sum_le_sum fun p hpz => Finset.sum_le_sum fun q hqz => h1 p hpz q hqz
    refine h2.trans ?_
    have h3 : ∑ p ∈ D z, ∑ q ∈ D z, (12 / n * (G p + G q) + 9 * H) =
        24 / n * ((D z).card : ℝ) * (∑ p ∈ D z, G p) + 9 * ((D z).card : ℝ) ^ 2 * H := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_add]
      ring
    rw [h3]
    have hc0 : (0 : ℝ) ≤ ((D z).card : ℝ) := Nat.cast_nonneg _
    refine add_le_add ?_ ?_
    · refine mul_le_mul_of_nonneg_right ?_ hGz
      calc 24 / n * ((D z).card : ℝ) ≤ 24 / n * (4 * (l : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (hM z hz) (by positivity)
        _ = _ := by ring
    · refine mul_le_mul_of_nonneg_right ?_ hH
      have := pow_le_pow_left₀ hc0 (hM z hz) 2
      nlinarith
  have hsame : ∑ z ∈ B, ∑ _z' ∈ B, ∑ p ∈ D z, ∑ q ∈ D z, sing x p q f ≤
      384 * (l : ℝ) ^ 4 * T + 144 * (l : ℝ) ^ 4 * n ^ 2 * H := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    have h1 := Finset.sum_le_sum hone
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h1
    have h2 := (sum_cells_le (cell := cell) hM4 hW hM hG).trans
      (mul_le_mul_of_nonneg_left hGT (by positivity))
    have h3 : 96 * (l : ℝ) ^ 2 / n * (∑ z ∈ B, ∑ p ∈ D z, G p) ≤
        96 * (l : ℝ) ^ 2 / n * (4 * (l : ℝ) ^ 2 * T) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    calc n * ∑ z ∈ B, ∑ p ∈ D z, ∑ q ∈ D z, sing x p q f
        ≤ n * (96 * (l : ℝ) ^ 2 / n * (4 * (l : ℝ) ^ 2 * T) + n * (144 * (l : ℝ) ^ 4 * H)) :=
          mul_le_mul_of_nonneg_left (h1.trans (add_le_add_left h3 _)) hn.le
      _ = _ := by field_simp; ring
  have hsame' : ∑ _z ∈ B, ∑ z' ∈ B, ∑ p ∈ D z', ∑ q ∈ D z', sing x p q f ≤
      384 * (l : ℝ) ^ 4 * T + 144 * (l : ℝ) ^ 4 * n ^ 2 * H := by
    rw [Finset.sum_comm]
    exact hsame
  -- crowded cells
  have hcr : ∀ z ∈ B, crowdedCellHoleWt .d2 cell (l ^ 2 / 2) x (cell z) f ≤ H := by
    intro z hz
    refine crowded_le_close (ρ := ρ) (l := l) ?_ (hdiam z hz) (hB z hz) hβ f
    have : 2 ^ 2 ≤ l ^ 2 := Nat.pow_le_pow_left hl 2
    omega
  have hprice : ∀ z ∈ B, ∀ z' ∈ B, cellPairPrice .d2 l cell f x z z' ≤
      32 * (Exclusion.siteWt f x / (l : ℝ) ^ 2) + 320 / (l : ℝ) ^ 4 *
        ((∑ p ∈ D z, ∑ q ∈ D z, sing x p q f) + (∑ p ∈ D z', ∑ q ∈ D z', sing x p q f) +
          (∑ p ∈ D z, ∑ q ∈ D z', sing x p q f) + (∑ p ∈ D z', ∑ q ∈ D z, sing x p q f)) +
        8 * H := by
    intro z hz z' hz'
    have hn1 : 0 ≤ Exclusion.siteWt f x := Crude.siteWt_nonneg f x
    have hn2 : ∀ U V : Region .d2 L, 0 ≤ ∑ p ∈ U, ∑ q ∈ V, sing x p q f := fun U V =>
      Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => hS p q
    unfold cellPairPrice
    split_ifs with h
    · have h1 := hn2 (D z) (D z)
      have h2 := hn2 (D z') (D z')
      have h3 := hn2 (D z) (D z')
      have h4 := hn2 (D z') (D z)
      positivity
    · have h1 := hcr z hz
      have h2 := hcr z' hz'
      change 32 * (Exclusion.siteWt f x / (l : ℝ) ^ 2) + 320 / (l : ℝ) ^ 4 * _ +
        4 * (crowdedCellHoleWt .d2 cell (l ^ 2 / 2) x (cell z) f +
          crowdedCellHoleWt .d2 cell (l ^ 2 / 2) x (cell z') f) ≤ _
      refine add_le_add le_rfl ?_
      linarith
  refine (Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun z' hz' =>
    hprice z hz z' hz').trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, nsmul_eq_mul] at hsame hsame' ⊢
  have hl4 : (0 : ℝ) < 320 / (l : ℝ) ^ 4 := by positivity
  have hsum := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add hsame hsame') hcross) hcross') hl4.le
  have heq : 320 / (l : ℝ) ^ 4 * (384 * (l : ℝ) ^ 4 * T + 144 * (l : ℝ) ^ 4 * n ^ 2 * H +
      (384 * (l : ℝ) ^ 4 * T + 144 * (l : ℝ) ^ 4 * n ^ 2 * H) + 16 * (l : ℝ) ^ 4 * T +
      16 * (l : ℝ) ^ 4 * T) = 256000 * T + 92160 * n ^ 2 * H := by
    field_simp
    ring
  rw [heq] at hsum
  nlinarith [hsum]

end SquareTJ.CrudeAngle
