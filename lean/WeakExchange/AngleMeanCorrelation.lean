-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.AngleMeanExtLabels
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.AngleMean

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory Whitney
open scoped BigOperators

/-! ## Section 1: Crowded-cell hole-position observable and `IsCellPartition` properties -/

section CrowdedObservable

variable {d : Dim} {L : ℕ} [NeZero L]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Weight of a hole at `x'` in configuration `η` for which cell `i` contains at least
`h_crowd` holes (`1(D_i has at least h_crowd holes)` in Equation (10.3)). -/
def crowdedCellHoleWt (d : Dim) {L : ℕ} [NeZero L] {ι : Type} [DecidableEq ι]
    {H : Type} [NormedAddCommGroup H]
    (cell : Sites d L → ι) (h_crowd : ℕ) (x' : Sites d L) (i : ι)
    (ψ : TJConf (Sites d L) → H) : ℝ :=
  ∑ η : TJConf (Sites d L),
    if η x' = none ∧ h_crowd ≤ (Wall.cellOf cell i ∩ holes η).card then ‖ψ η‖ ^ 2 else 0

omit [Fintype ι] in
lemma crowdedCellHoleWt_nonneg {H : Type} [NormedAddCommGroup H]
    (cell : Sites d L → ι) (h_crowd : ℕ) (x' : Sites d L) (i : ι)
    (ψ : TJConf (Sites d L) → H) :
    0 ≤ crowdedCellHoleWt d cell h_crowd x' i ψ :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

omit [Fintype ι] in
lemma sum_component_crowdedCellHoleWt {κ H : Type} [Fintype κ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : H →ₗᵢ[ℝ] EuclideanSpace ℂ κ) (ψ : TJConf (Sites d L) → H)
    (cell : Sites d L → ι) (h_crowd : ℕ) (x' : Sites d L) (i : ι) :
    ∑ r : κ, crowdedCellHoleWt d cell h_crowd x' i (Wall.component J ψ r) =
      crowdedCellHoleWt d cell h_crowd x' i ψ := by
  unfold crowdedCellHoleWt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases h : η x' = none ∧ h_crowd ≤ (Wall.cellOf cell i ∩ holes η).card <;>
    simp [h, Wall.sum_component_norm]

omit [Fintype ι] in
lemma sum_readings_crowdedCellHoleWt {Rd H : Type} [Fintype Rd] [NormedAddCommGroup H]
    {fS : Rd → TJConf (Sites d L) → H} {f₀ : TJConf (Sites d L) → H}
    (hnorm : Crude.PreservesHoles fS f₀)
    (cell : Sites d L → ι) (h_crowd : ℕ) (x' : Sites d L) (i : ι) :
    ∑ s : Rd, crowdedCellHoleWt d cell h_crowd x' i (fS s) =
      crowdedCellHoleWt d cell h_crowd x' i f₀ := by
  simpa only [crowdedCellHoleWt, Exclusion.mem_holes, ite_mul, one_mul, zero_mul] using
    hnorm (fun X => if x' ∈ X ∧ h_crowd ≤ (Wall.cellOf cell i ∩ X).card then 1 else 0)

/-- When `h_crowd ≥ 2` and `dist(x', z) ≤ 2 l`, a cell `D(z)` with at least `h_crowd` holes
must contain at least one hole distinct from `x'`, which lies within `4 l` of `x'`. -/
lemma crowdedCellHoleWt_le_closeHoleWt {H : Type} [NormedAddCommGroup H]
    {l h_crowd : ℕ} (hcrowd : 2 ≤ h_crowd)
    {cell : Sites d L → ι} {A : Finset ι} (hp : Wall.IsCellPartition d l cell A)
    {x' z : Sites d L} (hzA : cell z ∈ A) (hxz : torusMaxDist x' z ≤ 2 * l)
    (ψ : TJConf (Sites d L) → H) :
    crowdedCellHoleWt d cell h_crowd x' (cell z) ψ ≤ Crude.closeHoleWt d (4 * l) x' ψ := by
  unfold crowdedCellHoleWt Crude.closeHoleWt
  refine Finset.sum_le_sum fun η _ => ?_
  by_cases h : η x' = none ∧ h_crowd ≤ (Wall.cellOf cell (cell z) ∩ holes η).card
  · rw [ite_eq_left h]
    let S := Wall.cellOf cell (cell z) ∩ holes η
    have hcard2 : 2 ≤ S.card := hcrowd.trans h.2
    have herase_pos : 0 < (S.erase x').card := by
      have h1 := Finset.pred_card_le_card_erase (s := S) (a := x')
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp herase_pos
    rcases Finset.mem_erase.mp hw with ⟨hw_ne, hwS⟩
    rcases Finset.mem_inter.mp hwS with ⟨hw_cell, hw_hole⟩
    have hcw : cell z = cell w := ((Finset.mem_filter.mp hw_cell).2).symm
    have hzw : torusMaxDist z w ≤ 2 * l := hp.diam_le z w hzA hcw
    have hxw : torusMaxDist x' w ≤ 4 * l :=
      (Wall.torusMaxDist_triangle x' z w).trans (by omega)
    have hcond : η x' = none ∧ ∃ w ∈ holes η, w ≠ x' ∧ torusMaxDist x' w ≤ 4 * l :=
      ⟨h.1, w, hw_hole, hw_ne, hxw⟩
    rw [ite_eq_left hcond]
  · rw [ite_eq_right h]
    split_ifs <;> positivity

lemma sum_holeSector_crowded_le
    {l : ℕ} {cell : Sites d L → ι} {A : Finset ι} (hp : Wall.IsCellPartition d l cell A)
    {z z' : Sites d L} (hzA : cell z ∈ A) (hz'A : cell z' ∈ A)
    (x' : Sites d L) (ψ : TJConf (Sites d L) → ℂ) :
    let m := (l ^ d.toNat + 1) / 2
    ∑ Y : Region d L,
      (if (cellSites cell (insert x' Y) (cell z)).card < m ∨
          (cellSites cell (insert x' Y) (cell z')).card < m then
        sqn (amp (stdSign _).sgn (holeVec ψ) Y x')
       else 0) ≤
      crowdedCellHoleWt d cell (l ^ d.toNat / 2) x' (cell z) ψ +
        crowdedCellHoleWt d cell (l ^ d.toNat / 2) x' (cell z') ψ := by
  intro m
  have hcell_crowd : ∀ (w : Sites d L), cell w ∈ A → ∀ X : Region d L,
      (cellSites cell X (cell w)).card < m →
        l ^ d.toNat / 2 ≤ (Wall.cellOf cell (cell w) ∩ X).card := by
    intro w hwA X hlt
    have hlo : l ^ d.toNat ≤ (Wall.cellOf cell (cell w)).card := hp.card_lo w hwA
    have hsdiff : Body.cellSites cell X (cell w) = Wall.cellOf cell (cell w) \ X := by
      ext u
      simp [Body.cellSites, Wall.cellOf]
    rw [hsdiff] at hlt
    have hpart : (Wall.cellOf cell (cell w) \ X).card +
        (Wall.cellOf cell (cell w) ∩ X).card = (Wall.cellOf cell (cell w)).card :=
      Finset.card_sdiff_add_card_inter _ _
    dsimp only [m] at hlt
    omega
  have hsingle : ∀ (w : Sites d L), cell w ∈ A →
      ∑ Y : Region d L,
        (if (cellSites cell (insert x' Y) (cell w)).card < m then
          sqn (amp (stdSign _).sgn (holeVec ψ) Y x')
         else 0) ≤
        crowdedCellHoleWt d cell (l ^ d.toNat / 2) x' (cell w) ψ := by
    intro w hwA
    let C : Region d L → Prop := fun X =>
      l ^ d.toNat / 2 ≤ (Wall.cellOf cell (cell w) ∩ X).card
    have hle1 : ∑ Y : Region d L,
        (if (cellSites cell (insert x' Y) (cell w)).card < m then
          sqn (amp (stdSign _).sgn (holeVec ψ) Y x')
         else 0) ≤
        ∑ Y : Region d L,
          if x' ∈ Y then 0 else if C (insert x' Y) then sqn (holeVec ψ (insert x' Y)) else 0 := by
      refine Finset.sum_le_sum fun Y _ => ?_
      rw [sqn_amp]
      by_cases hx'Y : x' ∈ Y
      · simp [hx'Y]
      · simp only [hx'Y, ↓reduceIte]
        by_cases hlt : (cellSites cell (insert x' Y) (cell w)).card < m
        · rw [ite_eq_left hlt, ite_eq_left (hcell_crowd w hwA (insert x' Y) hlt)]
        · rw [ite_eq_right hlt]
          split_ifs <;> [exact sqn_nn _; exact le_rfl]
    refine hle1.trans_eq ?_
    rw [sum_insert_flip x' (fun X => if C X then sqn (holeVec ψ X) else 0)]
    simp_rw [← ite_and]
    rw [sum_sets ψ (fun X => x' ∈ X ∧ C X)]
    simp only [crowdedCellHoleWt, C, Exclusion.mem_holes]
  calc
    ∑ Y : Region d L,
        (if (cellSites cell (insert x' Y) (cell z)).card < m ∨
            (cellSites cell (insert x' Y) (cell z')).card < m then
          sqn (amp (stdSign _).sgn (holeVec ψ) Y x')
         else 0)
      ≤ ∑ Y : Region d L,
          ((if (cellSites cell (insert x' Y) (cell z)).card < m then
              sqn (amp (stdSign _).sgn (holeVec ψ) Y x') else 0) +
            (if (cellSites cell (insert x' Y) (cell z')).card < m then
              sqn (amp (stdSign _).sgn (holeVec ψ) Y x') else 0)) := by
        refine Finset.sum_le_sum fun Y _ => ?_
        have hnn := sqn_nn (amp (stdSign _).sgn (holeVec ψ) Y x')
        by_cases h1 : (cellSites cell (insert x' Y) (cell z)).card < m <;>
          by_cases h2 : (cellSites cell (insert x' Y) (cell z')).card < m <;>
          simp [h1, h2, hnn]
    _ = (∑ Y : Region d L,
          if (cellSites cell (insert x' Y) (cell z)).card < m then
            sqn (amp (stdSign _).sgn (holeVec ψ) Y x') else 0) +
        (∑ Y : Region d L,
          if (cellSites cell (insert x' Y) (cell z')).card < m then
            sqn (amp (stdSign _).sgn (holeVec ψ) Y x') else 0) := Finset.sum_add_distrib
    _ ≤ crowdedCellHoleWt d cell (l ^ d.toNat / 2) x' (cell z) ψ +
        crowdedCellHoleWt d cell (l ^ d.toNat / 2) x' (cell z') ψ :=
      add_le_add (hsingle z hzA) (hsingle z' hz'A)

end CrowdedObservable

/-! ## Section 2: Physical two-cell correlation cost `cellPairPrice` -/

section CellPairPrice

variable {d : Dim} {L : ℕ} [NeZero L]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Physical two-cell spin-angle cost after summing Equation (10.3) over hole sectors and
purification components, splitting the singlet sum into same-cell (`D×D`, `D'×D'`) and
cross-cell (`D×D'`, `D'×D`) blocks. -/
def cellPairPrice (d : Dim) {L : ℕ} [NeZero L] {ι : Type} [DecidableEq ι]
    {H : Type} [NormedAddCommGroup H]
    (l : ℕ) (cell : Sites d L → ι) (ψ : TJConf (Sites d L) → H)
    (x' z z' : Sites d L) : ℝ :=
  if cell z = cell z' then 0
  else
    32 * (Exclusion.siteWt ψ x' / (l : ℝ) ^ d.toNat) +
    (320 / (l : ℝ) ^ (2 * d.toNat)) *
      ((∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ Wall.cellOf cell (cell z),
          singletIn p q (fun η => η x' = none) ψ) +
        (∑ p ∈ Wall.cellOf cell (cell z'), ∑ q ∈ Wall.cellOf cell (cell z'),
          singletIn p q (fun η => η x' = none) ψ) +
        (∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ Wall.cellOf cell (cell z'),
          singletIn p q (fun η => η x' = none) ψ) +
        (∑ p ∈ Wall.cellOf cell (cell z'), ∑ q ∈ Wall.cellOf cell (cell z),
          singletIn p q (fun η => η x' = none) ψ)) +
    4 * (crowdedCellHoleWt d cell (l ^ d.toNat / 2) x' (cell z) ψ +
      crowdedCellHoleWt d cell (l ^ d.toNat / 2) x' (cell z') ψ)

omit [Fintype ι] in
lemma cellPairPrice_nonneg {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (l : ℕ) (cell : Sites d L → ι) (ψ : TJConf (Sites d L) → H) (x' z z' : Sites d L) :
    0 ≤ cellPairPrice d l cell ψ x' z z' := by
  unfold cellPairPrice
  split_ifs
  · exact le_rfl
  · have := Crude.siteWt_nonneg ψ x'
    have hs : ∀ (U V : Region d L),
        0 ≤ ∑ p ∈ U, ∑ q ∈ V, singletIn p q (fun η => η x' = none) ψ :=
      fun U V => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Crude.singletIn_nonneg _ _ _ ψ
    have hc1 := crowdedCellHoleWt_nonneg (d := d) cell (l ^ d.toNat / 2) x' (cell z) ψ
    have hc2 := crowdedCellHoleWt_nonneg (d := d) cell (l ^ d.toNat / 2) x' (cell z') ψ
    have := hs (Wall.cellOf cell (cell z)) (Wall.cellOf cell (cell z))
    have := hs (Wall.cellOf cell (cell z')) (Wall.cellOf cell (cell z'))
    have := hs (Wall.cellOf cell (cell z)) (Wall.cellOf cell (cell z'))
    have := hs (Wall.cellOf cell (cell z')) (Wall.cellOf cell (cell z))
    positivity

omit [Fintype ι] in
private lemma sum_holeSector_pairSum_two_cells (cell : Sites d L → ι)
    {z z' : Sites d L} (hzz' : cell z ≠ cell z')
    (x' : Sites d L) (ψ : TJConf (Sites d L) → ℂ) :
    ∑ Y : Region d L,
      pairSum (cellSites cell (insert x' Y) (cell z) ∪
        cellSites cell (insert x' Y) (cell z'))
        (amp (stdSign _).sgn (holeVec ψ) Y x') =
    (∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ Wall.cellOf cell (cell z),
        singletIn p q (fun η => η x' = none) ψ) +
      (∑ p ∈ Wall.cellOf cell (cell z'), ∑ q ∈ Wall.cellOf cell (cell z'),
        singletIn p q (fun η => η x' = none) ψ) +
      (∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ Wall.cellOf cell (cell z'),
        singletIn p q (fun η => η x' = none) ψ) +
      (∑ p ∈ Wall.cellOf cell (cell z'), ∑ q ∈ Wall.cellOf cell (cell z),
        singletIn p q (fun η => η x' = none) ψ) := by
  let D₀ := Wall.cellOf cell (cell z)
  let D₁ := Wall.cellOf cell (cell z')
  have hdisj : Disjoint D₀ D₁ := by
    rw [Finset.disjoint_left]
    intro u hu₀ hu₁
    exact hzz' (((Finset.mem_filter.mp hu₀).2).symm.trans (Finset.mem_filter.mp hu₁).2)
  have hU_eq : ∀ Y : Region d L,
      Body.cellSites cell (insert x' Y) (cell z) ∪ Body.cellSites cell (insert x' Y) (cell z') =
        (D₀ ∪ D₁) \ insert x' Y := by
    intro Y
    ext u
    simp only [Finset.mem_union, Body.cellSites, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, D₀, D₁, Wall.cellOf]
    tauto
  have hrewrite : ∀ Y : Region d L,
      pairSum (cellSites cell (insert x' Y) (cell z) ∪
        cellSites cell (insert x' Y) (cell z'))
        (amp (stdSign _).sgn (holeVec ψ) Y x') =
      ∑ p ∈ D₀ ∪ D₁, ∑ q ∈ D₀ ∪ D₁,
        if p ≠ q ∧ p ∉ insert x' Y ∧ q ∉ insert x' Y then
          pairE p q (amp (stdSign _).sgn (holeVec ψ) Y x')
        else 0 := by
    intro Y
    rw [hU_eq Y]
    unfold pairSum
    have houter : ((D₀ ∪ D₁) \ insert x' Y) = (D₀ ∪ D₁).filter (fun p => p ∉ insert x' Y) := by
      ext p; simp [Finset.mem_sdiff]
    rw [houter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p ∉ insert x' Y
    · rw [ite_eq_left hp]
      have hinner : (((D₀ ∪ D₁).filter (fun u => u ∉ insert x' Y)).erase p) =
          (D₀ ∪ D₁).filter (fun q => p ≠ q ∧ p ∉ insert x' Y ∧ q ∉ insert x' Y) := by
        ext q
        simp [hp, ne_comm, and_assoc, and_comm]
      rw [hinner, Finset.sum_filter]
    · rw [ite_eq_right hp]
      symm
      exact Finset.sum_eq_zero fun q _ => ite_eq_right fun h => hp h.2.1
  simp_rw [hrewrite]
  rw [Finset.sum_comm]
  have hsum_union : ∑ p ∈ D₀ ∪ D₁, ∑ Y : Region d L, ∑ q ∈ D₀ ∪ D₁,
      (if p ≠ q ∧ p ∉ insert x' Y ∧ q ∉ insert x' Y then
        pairE p q (amp (stdSign _).sgn (holeVec ψ) Y x') else 0) =
      ∑ p ∈ D₀ ∪ D₁, ∑ q ∈ D₀ ∪ D₁, singletIn p q (fun η => η x' = none) ψ := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Wall.sum_pair_cost (stdSign _) ψ x' p q
  rw [hsum_union, Finset.sum_union hdisj,
    Finset.sum_congr rfl (fun p (_ : p ∈ D₀) => Finset.sum_union hdisj),
    Finset.sum_congr rfl (fun p (_ : p ∈ D₁) => Finset.sum_union hdisj),
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

lemma four_le_l_pow_dim {l : ℕ} (hl : 2 ≤ l) : 4 ≤ l ^ d.toNat := by
  have hd : 2 ≤ d.toNat := Crude.dim_two_le_toNat d
  calc
    4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ d.toNat := Nat.pow_le_pow_right (by norm_num) hd
    _ ≤ l ^ d.toNat := Nat.pow_le_pow_left hl d.toNat

lemma one_le_half_succ_l_pow {l : ℕ} (hl : 2 ≤ l) :
    1 ≤ (l ^ d.toNat + 1) / 2 := by
  have := four_le_l_pow_dim (d := d) hl
  omega

/-- Summing `anglePrice` over all hole sectors `Y` and all purification coordinates `r : κ`
at `m = (l^d + 1) / 2` yields `cellPairPrice`. -/
theorem sum_ensemble_anglePrice_le_cellPairPrice
    {κ H : Type} [Fintype κ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : H →ₗᵢ[ℝ] EuclideanSpace ℂ κ)
    {l : ℕ} (hl : 2 ≤ l) {cell : Sites d L → ι} {A : Finset ι}
    (hp : Wall.IsCellPartition d l cell A)
    {z z' : Sites d L} (hzA : cell z ∈ A) (hz'A : cell z' ∈ A)
    (x' : Sites d L) (ψ : TJConf (Sites d L) → H) :
    let m := (l ^ d.toNat + 1) / 2
    ∑ r : κ, ∑ Y : Region d L,
      anglePrice m cell (insert x' Y)
        (amp (stdSign _).sgn (holeVec (Wall.component J ψ r)) Y x') z z' ≤
      cellPairPrice d l cell ψ x' z z' := by
  intro m
  by_cases hzz' : cell z = cell z'
  · simp [anglePrice, cellPairPrice, hzz']
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by
      exact_mod_cast (one_le_half_succ_l_pow (d := d) hl)
    have hld_pos : (0 : ℝ) < (l : ℝ) ^ d.toNat := by
      have : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
      positivity
    have hld_le_2m : (l : ℝ) ^ d.toNat ≤ 2 * (m : ℝ) := by
      have hnat : l ^ d.toNat ≤ 2 * m := by dsimp only [m]; omega
      exact_mod_cast hnat
    have h16 : 16 / (m : ℝ) ≤ 32 / (l : ℝ) ^ d.toNat := by
      rw [div_le_div_iff₀ hm_pos hld_pos]
      linarith
    have h80 : 80 / (m : ℝ) ^ 2 ≤ 320 / (l : ℝ) ^ (2 * d.toNat) := by
      have hsq : ((l : ℝ) ^ d.toNat) ^ 2 ≤ (2 * (m : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hld_pos.le hld_le_2m 2
      have hpow : (l : ℝ) ^ (2 * d.toNat) = ((l : ℝ) ^ d.toNat) ^ 2 := by
        rw [mul_comm, pow_mul]
      rw [hpow, div_le_div_iff₀ (pow_pos hm_pos 2) (pow_pos hld_pos 2)]
      nlinarith
    have hr_each : ∀ r : κ,
        ∑ Y : Region d L,
          anglePrice m cell (insert x' Y)
            (amp (stdSign _).sgn (holeVec (Wall.component J ψ r)) Y x') z z' ≤
          cellPairPrice d l cell (Wall.component J ψ r) x' z z' := by
      intro r
      let ψr := Wall.component J ψ r
      unfold anglePrice cellPairPrice
      simp only [ite_eq_right hzz']
      have hsplit : ∑ Y : Region d L,
          (16 / (m : ℝ) * sqn (amp (stdSign _).sgn (holeVec ψr) Y x') +
            80 / (m : ℝ) ^ 2 *
              pairSum (cellSites cell (insert x' Y) (cell z) ∪
                cellSites cell (insert x' Y) (cell z'))
                (amp (stdSign _).sgn (holeVec ψr) Y x') +
            (if (cellSites cell (insert x' Y) (cell z)).card < m ∨
                (cellSites cell (insert x' Y) (cell z')).card < m then
              4 * sqn (amp (stdSign _).sgn (holeVec ψr) Y x') else 0)) =
          (16 / (m : ℝ)) * Exclusion.siteWt ψr x' +
            (80 / (m : ℝ) ^ 2) *
              (∑ Y : Region d L,
                pairSum (cellSites cell (insert x' Y) (cell z) ∪
                  cellSites cell (insert x' Y) (cell z'))
                  (amp (stdSign _).sgn (holeVec ψr) Y x')) +
            4 * (∑ Y : Region d L,
              if (cellSites cell (insert x' Y) (cell z)).card < m ∨
                  (cellSites cell (insert x' Y) (cell z')).card < m then
                sqn (amp (stdSign _).sgn (holeVec ψr) Y x') else 0) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Wall.sum_sqn_site]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Y _ => ?_
        split_ifs <;> ring
      rw [hsplit, sum_holeSector_pairSum_two_cells cell hzz' x' ψr]
      have hsite_nn := Crude.siteWt_nonneg ψr x'
      have hsing_nn : 0 ≤
          (∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ Wall.cellOf cell (cell z),
              singletIn p q (fun η => η x' = none) ψr) +
            (∑ p ∈ Wall.cellOf cell (cell z'), ∑ q ∈ Wall.cellOf cell (cell z'),
              singletIn p q (fun η => η x' = none) ψr) +
            (∑ p ∈ Wall.cellOf cell (cell z), ∑ q ∈ Wall.cellOf cell (cell z'),
              singletIn p q (fun η => η x' = none) ψr) +
            (∑ p ∈ Wall.cellOf cell (cell z'), ∑ q ∈ Wall.cellOf cell (cell z),
              singletIn p q (fun η => η x' = none) ψr) := by
        refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;>
          exact Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => Crude.singletIn_nonneg _ _ _ ψr
      have hcr := sum_holeSector_crowded_le hp hzA hz'A x' ψr
      have h1 : (16 / (m : ℝ)) * Exclusion.siteWt ψr x' ≤
          32 * (Exclusion.siteWt ψr x' / (l : ℝ) ^ d.toNat) := by
        rw [show 32 * (Exclusion.siteWt ψr x' / (l : ℝ) ^ d.toNat) =
            (32 / (l : ℝ) ^ d.toNat) * Exclusion.siteWt ψr x' by ring]
        exact mul_le_mul_of_nonneg_right h16 hsite_nn
      linarith [mul_le_mul_of_nonneg_right h80 hsing_nn]
    refine (Finset.sum_le_sum fun r _ => hr_each r).trans_eq ?_
    have ha (U V : Region d L) :
        ∑ r : κ, ∑ p ∈ U, ∑ q ∈ V,
          singletIn p q (fun η => η x' = none) (Wall.component J ψ r) =
        ∑ p ∈ U, ∑ q ∈ V, singletIn p q (fun η => η x' = none) ψ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => Wall.sum_component_pair J ψ x' p q
    unfold cellPairPrice
    simp only [ite_eq_right hzz', Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
      Wall.sum_component_site, ha, sum_component_crowdedCellHoleWt]

/-- Small-scale (`dist(x', z), dist(x', z') ≤ 2 l`) bound reducing `cellPairPrice` directly to
`Exclusion.siteWt ψ x' / l^d` and `Crude.sigmaAt d l x' ψ`. -/
theorem cellPairPrice_le_smallScale {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {l : ℕ} (hl : 2 ≤ l) {cell : Sites d L → ι} {A : Finset ι}
    (hp : Wall.IsCellPartition d l cell A)
    {x' z z' : Sites d L} (hzA : cell z ∈ A) (hz'A : cell z' ∈ A)
    (hxz : torusMaxDist x' z ≤ 2 * l) (hxz' : torusMaxDist x' z' ≤ 2 * l)
    (ψ : TJConf (Sites d L) → H) :
    cellPairPrice d l cell ψ x' z z' ≤
      if cell z = cell z' then 0
      else 32 * (Exclusion.siteWt ψ x' / (l : ℝ) ^ d.toNat) + 328 * Crude.sigmaAt d l x' ψ := by
  unfold cellPairPrice
  by_cases hzz' : cell z = cell z'
  · simp [hzz']
  · simp only [ite_eq_right hzz']
    let D₀ := Wall.cellOf cell (cell z)
    let D₁ := Wall.cellOf cell (cell z')
    let B4l := thicken d (4 * (l : ℝ)) {x'}
    have hdisj : Disjoint D₀ D₁ := by
      rw [Finset.disjoint_left]
      intro u hu₀ hu₁
      exact hzz' (((Finset.mem_filter.mp hu₀).2).symm.trans (Finset.mem_filter.mp hu₁).2)
    have hsub₀ : D₀ ⊆ B4l := by
      intro p hp₀
      have hcp : cell z = cell p := ((Finset.mem_filter.mp hp₀).2).symm
      have hzp : torusMaxDist z p ≤ 2 * l := hp.diam_le z p hzA hcp
      have hxp : (torusMaxDist p x' : ℝ) ≤ 4 * (l : ℝ) := by
        have hnat : torusMaxDist x' p ≤ 4 * l :=
          (Wall.torusMaxDist_triangle x' z p).trans (by omega)
        rw [Wall.torusMaxDist_comm] at hnat
        exact_mod_cast hnat
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, x', Finset.mem_singleton_self x', hxp⟩
    have hsub₁ : D₁ ⊆ B4l := by
      intro p hp₁
      have hcp : cell z' = cell p := ((Finset.mem_filter.mp hp₁).2).symm
      have hzp : torusMaxDist z' p ≤ 2 * l := hp.diam_le z' p hz'A hcp
      have hxp : (torusMaxDist p x' : ℝ) ≤ 4 * (l : ℝ) := by
        have hnat : torusMaxDist x' p ≤ 4 * l :=
          (Wall.torusMaxDist_triangle x' z' p).trans (by omega)
        rw [Wall.torusMaxDist_comm] at hnat
        exact_mod_cast hnat
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, x', Finset.mem_singleton_self x', hxp⟩
    have hsub_u : D₀ ∪ D₁ ⊆ B4l := Finset.union_subset hsub₀ hsub₁
    have hsing_union :
        (∑ p ∈ D₀, ∑ q ∈ D₀, singletIn p q (fun η => η x' = none) ψ) +
          (∑ p ∈ D₁, ∑ q ∈ D₁, singletIn p q (fun η => η x' = none) ψ) +
          (∑ p ∈ D₀, ∑ q ∈ D₁, singletIn p q (fun η => η x' = none) ψ) +
          (∑ p ∈ D₁, ∑ q ∈ D₀, singletIn p q (fun η => η x' = none) ψ) =
        ∑ p ∈ D₀ ∪ D₁, ∑ q ∈ D₀ ∪ D₁, singletIn p q (fun η => η x' = none) ψ := by
      rw [Finset.sum_union hdisj,
        Finset.sum_congr rfl (fun p (_ : p ∈ D₀) => Finset.sum_union hdisj),
        Finset.sum_congr rfl (fun p (_ : p ∈ D₁) => Finset.sum_union hdisj),
        Finset.sum_add_distrib, Finset.sum_add_distrib]
      ring
    have hsing_le : ∑ p ∈ D₀ ∪ D₁, ∑ q ∈ D₀ ∪ D₁, singletIn p q (fun η => η x' = none) ψ ≤
        ∑ p ∈ B4l, ∑ q ∈ B4l, singletIn p q (fun η => η x' = none) ψ := by
      refine (Finset.sum_le_sum fun p _ =>
        Finset.sum_le_sum_of_subset_of_nonneg hsub_u
          fun _ _ _ => Crude.singletIn_nonneg _ _ _ ψ).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_u
        fun _ _ _ => Finset.sum_nonneg fun _ _ => Crude.singletIn_nonneg _ _ _ ψ
    have hcrowd2 : 2 ≤ l ^ d.toNat / 2 := by
      have := four_le_l_pow_dim (d := d) hl
      omega
    have hcr₀ := crowdedCellHoleWt_le_closeHoleWt hcrowd2 hp hzA hxz ψ
    have hcr₁ := crowdedCellHoleWt_le_closeHoleWt hcrowd2 hp hz'A hxz' ψ
    have hs1_nn : 0 ≤ (1 / (l : ℝ) ^ d.toNat) *
        (∑ y ∈ thicken d 1 {x'}, ∑ p ∈ B4l, singletIn y p (fun η => η x' = none) ψ) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Crude.singletIn_nonneg _ _ _ ψ)
    have hs2_nn : 0 ≤ (1 / (l : ℝ) ^ (2 * d.toNat)) *
        (∑ p ∈ B4l, ∑ q ∈ B4l, singletIn p q (fun η => η x' = none) ψ) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Crude.singletIn_nonneg _ _ _ ψ)
    have hs3_nn : 0 ≤ Crude.closeHoleWt d (4 * l) x' ψ := Crude.closeHoleWt_nonneg _ x' ψ
    have hmul_sing := mul_le_mul_of_nonneg_left (hsing_union.le.trans hsing_le)
      (by positivity : 0 ≤ 320 / (l : ℝ) ^ (2 * d.toNat))
    unfold Crude.sigmaAt
    dsimp only [D₀, D₁, B4l] at hmul_sing hs1_nn hs2_nn ⊢
    rw [show (320 / (l : ℝ) ^ (2 * d.toNat)) *
        (∑ p ∈ thicken d (4 * (l : ℝ)) {x'}, ∑ q ∈ thicken d (4 * (l : ℝ)) {x'},
          singletIn p q (fun η => η x' = none) ψ) =
        320 * ((1 / (l : ℝ) ^ (2 * d.toNat)) *
          (∑ p ∈ thicken d (4 * (l : ℝ)) {x'}, ∑ q ∈ thicken d (4 * (l : ℝ)) {x'},
            singletIn p q (fun η => η x' = none) ψ)) by ring] at hmul_sing
    linarith

/-- Sharp bondwise exterior-label bound combined with hole-sector and purification summation. -/
theorem extAngleEnsemble_sum_bonds_le_cellPairPrice
    {κ H : Type} [Fintype κ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : H →ₗᵢ[ℝ] EuclideanSpace ℂ κ)
    {ς : ℝ} {kc l : ℕ} (hς₀ : 0 < ς) (hς₂ : ς ≤ 1 / 2)
    (hL : 2 ^ kc ∣ L) (hl : 2 ≤ l)
    {E : Region d L} (hI : Eᶜ.Nonempty)
    (B : Finset (Sites d L × Sites d L)) (hB : B ⊆ bonds d L E)
    {cell : Sites d L → ι} {A : Finset ι} (hEA : ∀ x ∈ E, cell x ∈ A)
    (hp : Wall.IsCellPartition d l cell A)
    (ψ : TJConf (Sites d L) → H) :
    let b := whitneyScale ς kc Eᶜ
    let K := whitneyKernel d L ς kc E
    let Z := fun x => E.filter fun z => (torusMaxDist x z : ℝ) < b x
    ∑ e ∈ B, extAngleEnsemble J E ς kc cell A ψ e.1 e.2 ≤
      ∑ e ∈ B, ∑ x' ∈ Z e.1, K e.1 x' *
        ((16 * 32 ^ d.toNat / b e.1 ^ (2 + 2 * d.toNat)) *
          ∑ z ∈ Z e.1, ∑ z' ∈ Z e.2, cellPairPrice d l cell ψ x' z z') := by
  intro b K Z
  let m := (l ^ d.toNat + 1) / 2
  have hm1 : 1 ≤ m := one_le_half_succ_l_pow (d := d) hl
  refine (extAngleEnsemble_sum_bonds_le J hς₀ hς₂ hL hI B hB cell A hEA ψ hm1).trans ?_
  let f (r : κ) (Y : Region d L) (x' z z' : Sites d L) : ℝ :=
    anglePrice m cell (insert x' Y)
      (amp (stdSign _).sgn (holeVec (Wall.component J ψ r)) Y x') z z'
  have hpush2 {α : Type} (S : Finset α) (g : κ → Region d L → α → ℝ) :
      (∑ r : κ, ∑ Y : Region d L, ∑ a ∈ S, g r Y a) =
        ∑ a ∈ S, ∑ r : κ, ∑ Y : Region d L, g r Y a := by
    simp_rw [Finset.sum_comm (t := S)]
  have hswap :
      (∑ r : κ, ∑ Y : Region d L, ∑ e ∈ B, ∑ x' ∈ Z e.1,
        K e.1 x' * ((16 * 32 ^ d.toNat / b e.1 ^ (2 + 2 * d.toNat)) *
          ∑ z ∈ Z e.1, ∑ z' ∈ Z e.2, f r Y x' z z')) =
      ∑ e ∈ B, ∑ x' ∈ Z e.1, K e.1 x' * ((16 * 32 ^ d.toNat / b e.1 ^ (2 + 2 * d.toNat)) *
        ∑ z ∈ Z e.1, ∑ z' ∈ Z e.2, ∑ r : κ, ∑ Y : Region d L, f r Y x' z z') := by
    rw [hpush2 B]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hpush2 (Z e.1)]
    refine Finset.sum_congr rfl fun x' _ => ?_
    simp_rw [← Finset.mul_sum]
    congr 2
    rw [hpush2 (Z e.1)]
    refine Finset.sum_congr rfl fun z _ => hpush2 (Z e.2) _
  change (∑ r : κ, ∑ Y : Region d L, ∑ e ∈ B, ∑ x' ∈ Z e.1,
      K e.1 x' * ((16 * 32 ^ d.toNat / b e.1 ^ (2 + 2 * d.toNat)) *
        ∑ z ∈ Z e.1, ∑ z' ∈ Z e.2, f r Y x' z z')) ≤ _
  rw [hswap]
  have hW := whitney_texture_input hς₀ hς₂ hL hI
  refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun x' _ => ?_
  have hb_pos := whitneyScale_pos ς kc Eᶜ e.1
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (hW.nonneg e.1 x')
  exact Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun z' hz' =>
    sum_ensemble_anglePrice_le_cellPairPrice J hl hp
      (hEA z (Finset.mem_filter.mp hz).1) (hEA z' (Finset.mem_filter.mp hz').1) x' ψ

end CellPairPrice
end WeakExchange.AngleMean
