-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Crude55HopOne
public import SquareTJ.Crude55TermI
public import SquareTJ.CrudeGradLaw
import Mathlib

/-!
# Lemma 5.4 on the torus for fixed background holes (`SquareTJ.Crude55HopTorus`)
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Crude55

open MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.SurfaceTexture
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators ComplexConjugate

variable {L : ℕ} [NeZero L] {p l : ℕ} [NeZero p]

/-- The weight of one exterior cell in the window of `y`. -/
def cellWt (P : PartDraw .d2 L p l) (I : Region .d2 L) (b' : Sites .d2 L → ℝ) (y : Sites .d2 L)
    (i : ↥(partExtCells P I)) : ℝ :=
  ∑ z ∈ Iᶜ.filter (fun z => partCellOf P z = i.1), wideWeight Iᶜ b' y z

section Draw
variable (hp : CellParams L p l) (h2l : 2 * l ≤ L) {P : PartDraw .d2 L p l} {I : Region .d2 L}
  (hI : CellAdapted P I)
include hp h2l hI

lemma sum_over_cells {M : Type*} [AddCommMonoid M] (F : Sites .d2 L → M) :
    ∑ i : ↥(partExtCells P I), ∑ z ∈ Iᶜ.filter (fun z => partCellOf P z = i.1), F z =
      ∑ z ∈ Iᶜ, F z := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hmem := (CrudeGrad.mem_ext_iff hp h2l hI z).mp hz
  rw [Finset.sum_eq_single (⟨partCellOf P z, hmem⟩ : ↥(partExtCells P I))]
  · simp
  · intro i _ hne
    exact ite_eq_right fun h => hne (Subtype.ext h.symm)
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma winN_cellWt (b' : Sites .d2 L → ℝ) (y : Sites .d2 L)
    (ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I)) :
    wideBlochDir Iᶜ b' (extCellSpinor P I ω) y =
      winN (cellWt P I b' y) (fun i => dirVec (ω i).1) := by
  rw [wideBlochDir_eq]
  unfold winN cellWt
  simp_rw [Finset.sum_smul]
  rw [← sum_over_cells hp h2l hI (fun z => wideWeight Iᶜ b' y z • blochDir (extCellSpinor P I ω z))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z hz => ?_
  have hz2 := (Finset.mem_filter.mp hz).2
  have hmem : partCellOf P z ∈ partExtCells P I := hz2 ▸ i.2
  have h1 : extCellSpinor P I ω z = dirVec (ω i).1 := by
    unfold extCellSpinor
    rw [dite_eq_left hmem]
    have h2 : (⟨partCellOf P z, hmem⟩ : ↥(partExtCells P I)) = i := Subtype.ext hz2
    rw [h2]
  rw [h1]

lemma sum_cellWt (b' : Sites .d2 L → ℝ) (y : Sites .d2 L) :
    ∑ i, cellWt P I b' y i = ∑ z ∈ Iᶜ, wideWeight Iᶜ b' y z :=
  sum_over_cells hp h2l hI (fun z => wideWeight Iᶜ b' y z)

omit hI in
lemma cellWt_le {b' : Sites .d2 L → ℝ} {y : Sites .d2 L} {q : ℝ} (hq : 0 ≤ q)
    (hle : ∀ z ∈ Iᶜ, wideWeight Iᶜ b' y z ≤ q) (i : ↥(partExtCells P I)) :
    cellWt P I b' y i ≤ 4 * (l : ℝ) ^ 2 * q := by
  unfold cellWt
  have hcard : ((Iᶜ.filter (fun z => partCellOf P z = i.1)).card : ℝ) ≤ 4 * (l : ℝ) ^ 2 := by
    rcases (Iᶜ.filter (fun z => partCellOf P z = i.1)).eq_empty_or_nonempty with h0 | ⟨z, hz⟩
    · rw [h0, Finset.card_empty, Nat.cast_zero]
      positivity
    · have hz2 := (Finset.mem_filter.mp hz).2
      have h1 := (CrudeGrad.partition hp h2l P Finset.univ).card_hi z (Finset.mem_univ _)
      have hsub : Iᶜ.filter (fun z => partCellOf P z = i.1) ⊆
          Wall.cellOf (partCellOf P) (partCellOf P z) := by
        intro u hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2.trans hz2.symm⟩
      have h2 : (((2 * l) ^ 2 : ℕ) : ℝ) = 4 * (l : ℝ) ^ 2 := by push_cast; ring
      rw [← h2]
      exact_mod_cast (Finset.card_le_card hsub).trans h1
  calc _ ≤ ∑ _z ∈ Iᶜ.filter (fun z => partCellOf P z = i.1), q :=
        Finset.sum_le_sum fun z hz => hle z (Finset.mem_filter.mp hz).1
    _ = ((Iᶜ.filter (fun z => partCellOf P z = i.1)).card : ℝ) * q := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hq

end Draw

/-- The singlets of `y` with `z`, if both carry a spin. -/
def pE (x y : Sites .d2 L) (Y : Finset (Sites .d2 L)) (Ψ : Cfg (Sites .d2 L) → ℂ)
    (z : Sites .d2 L) : ℝ :=
  if y ≠ z ∧ y ∉ insert x Y ∧ z ∉ insert x Y then HubbardDoping.Spin.pairE y z Ψ else 0

lemma pE_nonneg (x y : Sites .d2 L) (Y : Finset (Sites .d2 L))
    (Ψ : Cfg (Sites .d2 L) → ℂ) (z : Sites .d2 L) : 0 ≤ pE x y Y Ψ z := by
  unfold pE
  split_ifs
  · exact HubbardTexture.spinPairE_nn y z Ψ
  · exact le_rfl

/-- The holes near `x` that have another hole nearby. -/
def closeSet (l ϱ : ℕ) (x : Sites .d2 L) (Y : Finset (Sites .d2 L)) : Finset (Sites .d2 L) :=
  (thicken .d2 (4 * (ϱ : ℝ)) {x}).filter fun z =>
    z ∈ Y ∧ ∃ u ∈ Y, u ≠ z ∧ torusMaxDist z u ≤ 4 * l

/-- The right side of Lemma 5.4 for fixed background holes. -/
def hopRhs (l ϱ : ℕ) (x y : Sites .d2 L) (Y : Finset (Sites .d2 L))
    (Ψ Φ : Cfg (Sites .d2 L) → ℂ) : ℝ :=
  sqn (Wall.hopFromTo Ψ Φ x y) + (1 / (l : ℝ) ^ 4 + 1 / (ϱ : ℝ) ^ 2) * sqn Ψ +
    (if ∃ z ∈ Y, torusMaxDist x z ≤ 4 * l then sqn Ψ else 0) +
    1 / (ϱ : ℝ) ^ 2 * (((closeSet l ϱ x Y).card : ℝ) * sqn Ψ) +
    1 / (ϱ : ℝ) ^ 2 * ∑ z ∈ thicken .d2 (4 * (ϱ : ℝ)) {y}, pE x y Y Ψ z +
    1 / (l : ℝ) ^ 2 * ∑ z ∈ thicken .d2 (4 * (l : ℝ)) {x}, pE x y Y Ψ z

/-- **Lemma 5.4 for fixed background holes on the torus.** -/
theorem hop_background (hp : CellParams L p l) (h2l : 2 * l ≤ L) {P : PartDraw .d2 L p l}
    {I : Region .d2 L} (hI : CellAdapted P I) (hl : 6 ≤ l) {ϱ : ℕ} (hlϱ : l ≤ ϱ)
    {x y : Sites .d2 L} (hx : x ∈ I) (hy : y ∉ I) (hadj : (torusGraph 2 L).Adj x y)
    (hyE : partCellOf P y ∈ partExtCells P I)
    {b' : Sites .d2 L → ℝ} {Cw : ℝ} (hCw : 0 < Cw)
    (hq0 : ∀ z ∈ Iᶜ, 0 ≤ wideWeight Iᶜ b' y z)
    (hq1 : ∀ z ∈ Iᶜ, wideWeight Iᶜ b' y z ≤ Cw / (ϱ : ℝ) ^ 2)
    (hsum : ∑ z ∈ Iᶜ, wideWeight Iᶜ b' y z = 1)
    (hsupp : ∀ z ∈ Iᶜ, wideWeight Iᶜ b' y z ≠ 0 → torusMaxDist z y ≤ ϱ)
    (Y : Finset (Sites .d2 L)) (hyY : y ∉ Y) (Ψ Φ : Cfg (Sites .d2 L) → ℂ)
    (hΨ : Dummy (insert x Y) Ψ) :
    ∫ ω, sqn (hopErrVec (partCellOf P) (partExtCells P I) Y x y ⟨partCellOf P y, hyE⟩
        (cellWt P I b' y) Ψ Φ ω)
        ∂(Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I)) ≤
      10000000 * (Cw + 1) * hopRhs l ϱ x y Y Ψ Φ := by
  set cell := partCellOf P
  set ext := partExtCells P I
  set w := cellWt P I b' y
  have hpart := CrudeGrad.partition hp h2l P (Finset.univ : Finset (CellIndex .d2 p))
  have hmemE : ∀ z, z ∈ Iᶜ ↔ cell z ∈ ext := CrudeGrad.mem_ext_iff hp h2l hI
  have hxI : cell x ∉ ext := fun h => (Finset.mem_compl.mp ((hmemE x).mpr h)) hx
  have hl6 : (6 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < (l : ℝ) := by linarith
  have hϱl : (l : ℝ) ≤ (ϱ : ℝ) := by exact_mod_cast hlϱ
  have hϱ0 : (0 : ℝ) < (ϱ : ℝ) := by linarith
  have hN := HubbardTexture.sqn_nn Ψ
  have hH := HubbardTexture.sqn_nn (Wall.hopFromTo Ψ Φ x y)
  have hxy1 : torusMaxDist x y ≤ 1 := (Whitney.torusMaxDist_of_adj hadj).le
  have hyx1 : torusMaxDist y x ≤ 1 := (Whitney.torusMaxDist_of_adj hadj.symm).le
  have hSW : 0 ≤ ∑ z ∈ thicken .d2 (4 * (ϱ : ℝ)) {y}, pE x y Y Ψ z :=
    Finset.sum_nonneg fun z _ => pE_nonneg x y Y Ψ z
  have hSL : 0 ≤ ∑ z ∈ thicken .d2 (4 * (l : ℝ)) {x}, pE x y Y Ψ z :=
    Finset.sum_nonneg fun z _ => pE_nonneg x y Y Ψ z
  have hK : (1 : ℝ) ≤ Cw + 1 := by linarith
  by_cases hclose : ∃ z ∈ Y, torusMaxDist x z ≤ 4 * l
  · refine (hop_crude cell ext Y ⟨cell y, hyE⟩ w Ψ Φ hxI hΨ).trans ?_
    unfold hopRhs
    rw [ite_eq_left hclose]
    have h1 : 0 ≤ (1 / (l : ℝ) ^ 4 + 1 / (ϱ : ℝ) ^ 2) * sqn Ψ := by positivity
    have h2 : 0 ≤ 1 / (ϱ : ℝ) ^ 2 * (((closeSet l ϱ x Y).card : ℝ) * sqn Ψ) := by positivity
    have h3 : 0 ≤ 1 / (ϱ : ℝ) ^ 2 * ∑ z ∈ thicken .d2 (4 * (ϱ : ℝ)) {y}, pE x y Y Ψ z := by
      positivity
    have h4 : 0 ≤ 1 / (l : ℝ) ^ 2 * ∑ z ∈ thicken .d2 (4 * (l : ℝ)) {x}, pE x y Y Ψ z := by
      positivity
    have h5 : 4 * sqn (Wall.hopFromTo Ψ Φ x y) + 6 * sqn Ψ ≤ 10000000 * 1 *
        (sqn (Wall.hopFromTo Ψ Φ x y) + (1 / (l : ℝ) ^ 4 + 1 / (ϱ : ℝ) ^ 2) * sqn Ψ + sqn Ψ +
          1 / (ϱ : ℝ) ^ 2 * (((closeSet l ϱ x Y).card : ℝ) * sqn Ψ) +
          1 / (ϱ : ℝ) ^ 2 * ∑ z ∈ thicken .d2 (4 * (ϱ : ℝ)) {y}, pE x y Y Ψ z +
          1 / (l : ℝ) ^ 2 * ∑ z ∈ thicken .d2 (4 * (l : ℝ)) {x}, pE x y Y Ψ z) := by
      linarith
    refine h5.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith
  -- no other hole near `x`
  set m : ℝ := (l : ℝ) ^ 2 / 2 with hmdef
  have hm : 16 ≤ m := by rw [hmdef]; nlinarith
  set G : Finset ↥ext := Finset.univ.filter fun i =>
    m ≤ ((cellSites cell (insert y Y) i.1).card : ℝ) with hGdef
  have hG : ∀ i ∈ G, m ≤ ((cellSites cell (insert y Y) i.1).card : ℝ) := fun i hi =>
    (Finset.mem_filter.mp hi).2
  -- sizes and distances of the cells
  have hcellOf : ∀ (i : CellIndex .d2 p) (z : Sites .d2 L), cell z = i →
      (l : ℝ) ^ 2 ≤ ((Wall.cellOf cell i).card : ℝ) := by
    intro i z hz
    subst hz
    have h1 := hpart.card_lo z (Finset.mem_univ _)
    exact_mod_cast h1
  have hdiam : ∀ z u : Sites .d2 L, cell z = cell u → torusMaxDist z u ≤ 2 * l := fun z u h =>
    hpart.diam_le z u (Finset.mem_univ _) h
  have hG₀ : (⟨cell y, hyE⟩ : ↥ext) ∈ G := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hsub : (Wall.cellOf cell (cell y)).erase y ⊆ cellSites cell (insert y Y) (cell y) := by
      intro z hz
      obtain ⟨hzy, hz1⟩ := Finset.mem_erase.mp hz
      have hz2 := (Finset.mem_filter.mp hz1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz2, fun h => ?_⟩
      rcases Finset.mem_insert.mp h with h3 | h3
      · exact hzy h3
      · refine hclose ⟨z, h3, ?_⟩
        have h4 := Whitney.torusMaxDist_triangle x y z
        have h5 := hdiam y z hz2.symm
        omega
    have h1 := Finset.card_le_card hsub
    have hymem : y ∈ Wall.cellOf cell (cell y) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, rfl⟩
    rw [Finset.card_erase_of_mem hymem] at h1
    have h2 := hcellOf (cell y) y rfl
    have h3 : ((Wall.cellOf cell (cell y)).card : ℝ) ≤
        ((cellSites cell (insert y Y) (cell y)).card : ℝ) + 1 := by
      have h4 : (Wall.cellOf cell (cell y)).card ≤
          (cellSites cell (insert y Y) (cell y)).card + 1 := by omega
      exact_mod_cast h4
    change m ≤ ((cellSites cell (insert y Y) (cell y)).card : ℝ)
    rw [hmdef]
    nlinarith
  have hw0 : ∀ i, 0 ≤ w i := fun i => Finset.sum_nonneg fun z hz =>
    hq0 z (Finset.mem_filter.mp hz).1
  have hw1 : ∑ i, w i = 1 := (sum_cellWt hp h2l hI b' y).trans hsum
  have hwle : ∀ i, w i ≤ 4 * (l : ℝ) ^ 2 * (Cw / (ϱ : ℝ) ^ 2) := fun i =>
    cellWt_le hp h2l (by positivity) hq1 i
  -- a cell with a positive weight is near `y`
  have hnear : ∀ i : ↥ext, w i ≠ 0 → ∀ z, cell z = i.1 → torusMaxDist z y ≤ 3 * ϱ := by
    intro i hi z hz
    obtain ⟨u, hu, hu0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    obtain ⟨huE, huc⟩ := Finset.mem_filter.mp hu
    have h1 := hsupp u huE hu0
    have h2 := hdiam z u (hz.trans huc.symm)
    have h3 := Whitney.torusMaxDist_triangle z u y
    omega
  have hin : ∀ z, torusMaxDist z y ≤ 3 * ϱ → z ∈ thicken .d2 (4 * (ϱ : ℝ)) {x} := by
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, x, Finset.mem_singleton_self x, ?_⟩
    have h1 := Whitney.torusMaxDist_triangle z y x
    have h2 : torusMaxDist z x ≤ 4 * ϱ := by omega
    exact_mod_cast h2
  have hin' : ∀ z, torusMaxDist z y ≤ 3 * ϱ → z ∈ thicken .d2 (4 * (ϱ : ℝ)) {y} := by
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, y, Finset.mem_singleton_self y, ?_⟩
    have h2 : torusMaxDist z y ≤ 4 * ϱ := by omega
    exact_mod_cast h2
  -- the cells with few spins
  have hbad : ∑ i, w i * (if i ∈ G then 0 else 1) ≤
      8 * Cw / (ϱ : ℝ) ^ 2 * ((closeSet l ϱ x Y).card : ℝ) := by
    have hone : ∀ i : ↥ext, w i * (if i ∈ G then 0 else 1) ≤ 8 * Cw / (ϱ : ℝ) ^ 2 *
        (((closeSet l ϱ x Y).filter fun z => cell z = i.1).card : ℝ) := by
      intro i
      by_cases hiG : i ∈ G
      · rw [ite_eq_left hiG, mul_zero]
        positivity
      rw [ite_eq_right hiG, mul_one]
      by_cases hi0 : w i = 0
      · rw [hi0]
        positivity
      obtain ⟨u, hu, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi0
      have huc := (Finset.mem_filter.mp hu).2
      have hne : cell y ≠ i.1 := fun h => hiG (by
        have h1 : (⟨cell y, hyE⟩ : ↥ext) = i := Subtype.ext h
        rw [← h1]
        exact hG₀)
      have hfew : ((cellSites cell (insert y Y) i.1).card : ℝ) < m := by
        by_contra h
        exact hiG (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp h⟩)
      set Hi := (Wall.cellOf cell i.1).filter fun z => z ∈ Y with hHi
      have hsplit : (Wall.cellOf cell i.1).card ≤
          (cellSites cell (insert y Y) i.1).card + Hi.card := by
        rw [← Finset.card_filter_add_card_filter_not (s := Wall.cellOf cell i.1)
          (fun z => z ∈ Y), add_comm]
        refine Nat.add_le_add_right (Finset.card_le_card fun z hz => ?_) _
        obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
        have hz3 := (Finset.mem_filter.mp hz1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz3, fun h => ?_⟩
        rcases Finset.mem_insert.mp h with h4 | h4
        · exact hne (h4 ▸ hz3)
        · exact hz2 h4
      have hbig := hcellOf i.1 u huc
      have hHcard : m ≤ (Hi.card : ℝ) := by
        have h1 : ((Wall.cellOf cell i.1).card : ℝ) ≤
            ((cellSites cell (insert y Y) i.1).card : ℝ) + (Hi.card : ℝ) := by
          exact_mod_cast hsplit
        rw [hmdef] at hfew ⊢
        linarith
      have hH2 : 1 < Hi.card := by
        have : (1 : ℝ) < (Hi.card : ℝ) := by linarith
        exact_mod_cast this
      have hsub : Hi ⊆ (closeSet l ϱ x Y).filter fun z => cell z = i.1 := by
        intro z hz
        obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
        have hz3 := (Finset.mem_filter.mp hz1).2
        obtain ⟨u', hu', hne'⟩ := Finset.exists_mem_ne hH2 z
        obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu'
        have hu3 := (Finset.mem_filter.mp hu1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨hin z (hnear i hi0 z hz3), hz2, u', hu2, hne', ?_⟩, hz3⟩
        have := hdiam z u' (hz3.trans hu3.symm)
        omega
      have hc : (Hi.card : ℝ) ≤
          (((closeSet l ϱ x Y).filter fun z => cell z = i.1).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      calc w i ≤ 4 * (l : ℝ) ^ 2 * (Cw / (ϱ : ℝ) ^ 2) := hwle i
        _ = 8 * Cw / (ϱ : ℝ) ^ 2 * m := by rw [hmdef]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hHcard.trans hc) (by positivity)
    refine (Finset.sum_le_sum fun i _ => hone i).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset ↥ext)
        (fun i : ↥ext => (closeSet l ϱ x Y).filter fun z => cell z = i.1) := by
      intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun z hz hz' => hij (Subtype.ext ?_)
      exact (Finset.mem_filter.mp hz).2.symm.trans (Finset.mem_filter.mp hz').2
    have h1 : ∑ i : ↥ext, (((closeSet l ϱ x Y).filter fun z => cell z = i.1).card : ℝ) =
        (((Finset.univ : Finset ↥ext).biUnion fun i =>
          (closeSet l ϱ x Y).filter fun z => cell z = i.1).card : ℝ) := by
      rw [Finset.card_biUnion fun i hi j hj hij => hdisj hi hj hij]
      push_cast
      rfl
    rw [h1]
    refine Nat.cast_le.mpr (Finset.card_le_card fun z hz => ?_)
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hz
    exact (Finset.mem_filter.mp hi).1
  -- the singlets with the cells of the window
  have hpEeq : ∀ i : ↥ext, ∀ z ∈ cellSites cell (insert y Y) i.1,
      HubbardDoping.Spin.pairE y z Ψ = pE x y Y Ψ z := by
    intro i z hz
    obtain ⟨hz1, hz2⟩ := (Finset.mem_filter.mp hz).2
    unfold pE
    rw [ite_eq_left]
    refine ⟨fun h => hz2 (h ▸ Finset.mem_insert_self y Y), fun h => ?_, fun h => ?_⟩
    · rcases Finset.mem_insert.mp h with h3 | h3
      · exact hadj.1 h3.symm
      · exact hyY h3
    · rcases Finset.mem_insert.mp h with h3 | h3
      · exact hxI (h3 ▸ hz1 ▸ i.2)
      · exact hz2 (Finset.mem_insert_of_mem h3)
  have hsing : ∑ i ∈ G, w i * siteSing (cellSites cell (insert y Y) i.1) y Ψ ≤
      4 * (l : ℝ) ^ 2 * (Cw / (ϱ : ℝ) ^ 2) *
        ∑ z ∈ thicken .d2 (4 * (ϱ : ℝ)) {y}, pE x y Y Ψ z := by
    have hone : ∀ i : ↥ext, w i * siteSing (cellSites cell (insert y Y) i.1) y Ψ ≤
        4 * (l : ℝ) ^ 2 * (Cw / (ϱ : ℝ) ^ 2) *
          ∑ z ∈ (thicken .d2 (4 * (ϱ : ℝ)) {y}).filter (fun z => cell z = i.1), pE x y Y Ψ z := by
      intro i
      have hrhs : 0 ≤ ∑ z ∈ (thicken .d2 (4 * (ϱ : ℝ)) {y}).filter (fun z => cell z = i.1),
          pE x y Y Ψ z := Finset.sum_nonneg fun z _ => pE_nonneg x y Y Ψ z
      by_cases hi0 : w i = 0
      · rw [hi0, zero_mul]
        positivity
      refine mul_le_mul (hwle i) ?_ (siteSing_nonneg _ _ _) (by positivity)
      unfold siteSing
      rw [Finset.sum_congr rfl (hpEeq i)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_)
        fun z _ _ => pE_nonneg x y Y Ψ z
      have hz1 := (Finset.mem_filter.mp hz).2.1
      exact Finset.mem_filter.mpr ⟨hin' z (hnear i hi0 z hz1), hz1⟩
    calc _ ≤ ∑ i : ↥ext, w i * siteSing (cellSites cell (insert y Y) i.1) y Ψ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G) fun i _ _ =>
            mul_nonneg (hw0 i) (siteSing_nonneg _ _ _)
      _ ≤ _ := Finset.sum_le_sum fun i _ => hone i
      _ = 4 * (l : ℝ) ^ 2 * (Cw / (ϱ : ℝ) ^ 2) * ∑ i : ↥ext,
          ∑ z ∈ (thicken .d2 (4 * (ϱ : ℝ)) {y}).filter (fun z => cell z = i.1), pE x y Y Ψ z := by
          rw [Finset.mul_sum]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Finset.sum_biUnion]
          · refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_)
              fun z _ _ => pE_nonneg x y Y Ψ z
            obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hz
            exact (Finset.mem_filter.mp hi).1
          · intro i _ j _ hij
            refine Finset.disjoint_left.mpr fun z hz hz' => hij (Subtype.ext ?_)
            exact (Finset.mem_filter.mp hz).2.symm.trans (Finset.mem_filter.mp hz').2
  have hsing₀ : siteSing (cellSites cell (insert y Y) (cell y)) y Ψ ≤
      ∑ z ∈ thicken .d2 (4 * (l : ℝ)) {x}, pE x y Y Ψ z := by
    unfold siteSing
    rw [Finset.sum_congr rfl (hpEeq ⟨cell y, hyE⟩)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_)
      fun z _ _ => pE_nonneg x y Y Ψ z
    have hz1 : cell z = cell y := (Finset.mem_filter.mp hz).2.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, x, Finset.mem_singleton_self x, ?_⟩
    have h1 := hdiam z y hz1
    have h2 := Whitney.torusMaxDist_triangle z y x
    have h3 : torusMaxDist z x ≤ 4 * l := by omega
    exact_mod_cast h3
  have hmain := hop_one cell ext Y hxI hyE hyY Ψ Φ hΨ hw0 hw1 hwle hm G hG hG₀
  refine hmain.trans ?_
  unfold hopRhs
  rw [ite_eq_right hclose, add_zero]
  have hZ0 : (0 : ℝ) ≤ ((closeSet l ϱ x Y).card : ℝ) := Nat.cast_nonneg _
  generalize (∑ z ∈ thicken .d2 (4 * (ϱ : ℝ)) {y}, pE x y Y Ψ z) = SW at *
  generalize (∑ z ∈ thicken .d2 (4 * (l : ℝ)) {x}, pE x y Y Ψ z) = SL at *
  generalize ((closeSet l ϱ x Y).card : ℝ) = Z at *
  generalize (∑ i ∈ G, w i * siteSing (cellSites cell (insert y Y) i.1) y Ψ) = SG at *
  generalize (∑ i, w i * (if i ∈ G then 0 else 1)) = B at *
  generalize siteSing (cellSites cell (insert y Y) (cell y)) y Ψ = S0 at *
  generalize sqn (Wall.hopFromTo Ψ Φ x y) = H at *
  generalize sqn Ψ = N at *
  have e1 : 4 * (l : ℝ) ^ 2 * (Cw / (ϱ : ℝ) ^ 2) * (3 / m) = 24 * Cw * (1 / (ϱ : ℝ) ^ 2) := by
    rw [hmdef]; field_simp; ring
  have e2 : (3 / m) ^ 2 / 2 = 18 * (1 / (l : ℝ) ^ 4) := by
    rw [hmdef]; field_simp; ring
  have e3 : 100 / m ^ 2 = 400 * (1 / (l : ℝ) ^ 4) := by rw [hmdef]; field_simp; ring
  have e4 : 2000 / m = 4000 * (1 / (l : ℝ) ^ 2) := by rw [hmdef]; field_simp; ring
  have e5 : 4000 * (1 / (l : ℝ) ^ 2) * (4 * (l : ℝ) ^ 2 * (Cw / (ϱ : ℝ) ^ 2) * SW) =
      16000 * Cw * (1 / (ϱ : ℝ) ^ 2 * SW) := by field_simp; ring
  have hG' : 4000 * (1 / (l : ℝ) ^ 2) * SG ≤ 16000 * Cw * (1 / (ϱ : ℝ) ^ 2 * SW) := by
    rw [← e5]
    exact mul_le_mul_of_nonneg_left hsing (by positivity)
  have hB' : B * N ≤ 8 * Cw * (1 / (ϱ : ℝ) ^ 2 * (Z * N)) := by
    have h1 := mul_le_mul_of_nonneg_right hbad hN
    refine h1.trans (le_of_eq ?_)
    ring
  have hS0 : 4000 * (1 / (l : ℝ) ^ 2) * S0 ≤ 4000 * (1 / (l : ℝ) ^ 2 * SL) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsing₀ (by positivity))
      (by norm_num)
  rw [e1, e2, e3, e4]
  obtain ⟨a, ha⟩ : ∃ a, a = 1 / (ϱ : ℝ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 1 / (l : ℝ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 / (l : ℝ) ^ 4 := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  rw [← ha, ← hb] at hG'
  rw [← ha] at hB'
  rw [← hb] at hS0
  rw [← ha, ← hb, ← hc]
  have t1 : 0 ≤ a * N := by positivity
  have t2 : 0 ≤ c * N := by positivity
  have t3 : 0 ≤ a * (Z * N) := by positivity
  have t4 : 0 ≤ a * SW := by positivity
  have t5 : 0 ≤ b * SL := by positivity
  have u0 : 0 ≤ Cw * H := by positivity
  have u1 : 0 ≤ Cw * (a * N) := by positivity
  have u2 : 0 ≤ Cw * (c * N) := by positivity
  have u3 : 0 ≤ Cw * (a * (Z * N)) := by positivity
  have u4 : 0 ≤ Cw * (a * SW) := by positivity
  have u5 : 0 ≤ Cw * (b * SL) := by positivity
  have hleft : 3 * H + 384 * ((24 * Cw * a + 18 * c + 4 * B) * N + 4000 * b * SG) +
      3 * (400 * c * N + 4000 * b * S0) =
      3 * H + 9216 * (Cw * (a * N)) + 8112 * (c * N) + 1536 * (B * N) +
        384 * (4000 * b * SG) + 3 * (4000 * b * S0) := by ring
  have hright : 10000000 * (Cw + 1) *
      (H + (c + a) * N + a * (Z * N) + a * SW + b * SL) =
      10000000 * (Cw * H + H + Cw * (c * N) + c * N + Cw * (a * N) + a * N +
        Cw * (a * (Z * N)) + a * (Z * N) + Cw * (a * SW) + a * SW + Cw * (b * SL) + b * SL) := by
    ring
  rw [hleft, hright]
  linarith

end SquareTJ.Crude55
