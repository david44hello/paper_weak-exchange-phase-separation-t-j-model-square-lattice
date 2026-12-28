-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Crude55HopTorus
public import SquareTJ.Crude55Sums
public import WeakExchange.WallCorrelation
import Mathlib

/-!
# Lemma 5.4 for one surface bond (`SquareTJ.Crude55HopFinal`)

`hopBound` proves `HopBound`, that is Lemma 5.4 (`h:lem:hop`) of the paper for the objects of
`crudeQ2D`, summed over the background holes.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Crude55

open MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.SurfaceTexture
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators ComplexConjugate

variable {L : ℕ} [NeZero L]

/-! ### Sums over the background holes -/

/-- A sum over the background holes of the weight of the hole sets with a property. -/
lemma sum_flip_sets (ψ : TJConf (Sites .d2 L) → ℂ) (x : Sites .d2 L)
    (C : Finset (Sites .d2 L) → Prop) [DecidablePred C] :
    ∑ Y : Finset (Sites .d2 L), (if x ∈ Y then 0 else
      if C (insert x Y) then sqn (holeVec ψ (insert x Y)) else 0) =
      ∑ η, if x ∈ holes η ∧ C (holes η) then ‖ψ η‖ ^ 2 else 0 := by
  rw [sum_insert_flip x (fun X => if C X then sqn (holeVec ψ X) else 0)]
  simp_rw [← ite_and]
  exact sum_sets ψ (fun X => x ∈ X ∧ C X)

lemma siteWt_real (f : Wave .d2 L) (x : Sites .d2 L) :
    Exclusion.siteWt (waveToComplex f) x = Exclusion.siteWt f x := by
  unfold Exclusion.siteWt waveToComplex
  simp only [Complex.norm_real]

lemma closeHoleWt_real (f : Wave .d2 L) (b : ℕ) (x : Sites .d2 L) :
    Crude.closeHoleWt .d2 b x (waveToComplex f) = Crude.closeHoleWt .d2 b x f := by
  unfold Crude.closeHoleWt waveToComplex
  simp only [Complex.norm_real]

lemma singletIn_real (f : Wave .d2 L) (x y z : Sites .d2 L) :
    singletIn y z (fun η => η x = none) (waveToComplex f) =
      singletIn y z (fun η => η x = none) f := by
  unfold singletIn waveToComplex
  simp only [← Complex.ofReal_sub, Complex.norm_real]

/-- The pairs of near holes. -/
lemma sum_closeSet_le (f : Wave .d2 L) (l ϱ : ℕ) (x : Sites .d2 L) :
    ∑ Y : Finset (Sites .d2 L), ((closeSet l ϱ x Y).card : ℝ) *
        sqn (amp (stdSign (Sites .d2 L)).sgn (holeVec (waveToComplex f)) Y x) ≤
      ∑ z ∈ thicken .d2 (4 * (ϱ : ℝ)) {x}, pairCloseWt (4 * l) x z f := by
  classical
  have h1 : ∀ Y : Finset (Sites .d2 L), ((closeSet l ϱ x Y).card : ℝ) *
      sqn (amp (stdSign (Sites .d2 L)).sgn (holeVec (waveToComplex f)) Y x) =
      ∑ z ∈ thicken .d2 (4 * (ϱ : ℝ)) {x},
        if z ∈ Y ∧ ∃ u ∈ Y, u ≠ z ∧ torusMaxDist z u ≤ 4 * l then
          sqn (amp (stdSign (Sites .d2 L)).sgn (holeVec (waveToComplex f)) Y x) else 0 := by
    intro Y
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_
  let C : Finset (Sites .d2 L) → Prop := fun X =>
    z ∈ X ∧ ∃ u ∈ X, u ≠ z ∧ torusMaxDist z u ≤ 4 * l
  calc _ ≤ ∑ Y : Finset (Sites .d2 L), (if x ∈ Y then 0 else
        if C (insert x Y) then sqn (holeVec (waveToComplex f) (insert x Y)) else 0) := by
        refine Finset.sum_le_sum fun Y _ => ?_
        rw [sqn_amp]
        by_cases hx : x ∈ Y
        · simp [hx]
        · simp only [ite_eq_right hx]
          split_ifs with h2 h3
          · exact le_rfl
          · obtain ⟨hz, u, hu, hne, hd⟩ := h2
            exact (h3 ⟨Finset.mem_insert_of_mem hz, u, Finset.mem_insert_of_mem hu, hne, hd⟩).elim
          · exact HubbardTexture.sqn_nn _
          · exact le_rfl
    _ = _ := by
        rw [sum_flip_sets]
        unfold pairCloseWt waveToComplex
        refine Finset.sum_congr rfl fun η _ => ?_
        simp only [C, Exclusion.mem_holes, Complex.norm_real]

/-- The blocked surface bonds. -/
lemma sum_blocked_le (f : Wave .d2 L) {l : ℕ} (hl : 1 ≤ l) {x y : Sites .d2 L} (hxy : x ≠ y)
    (hd : torusMaxDist x y ≤ 1) :
    ∑ Y : Finset (Sites .d2 L), (if y ∈ Y ∧ x ∉ Y then
        sqn (holeVec (waveToComplex f) (insert x Y)) else 0) ≤
      Crude.closeHoleWt .d2 (4 * l) x f ∧
    ∑ Y : Finset (Sites .d2 L), (if x ∈ Y ∧ y ∉ Y then
        sqn (holeVec (waveToComplex f) (insert y Y)) else 0) ≤
      Crude.closeHoleWt .d2 (4 * l) x f := by
  classical
  have hfin : ∀ u v : Sites .d2 L, u ≠ v → ({u, v} : Finset (Sites .d2 L)) = {x, y} →
      ∑ Y : Finset (Sites .d2 L), (if v ∈ Y ∧ u ∉ Y then
        sqn (holeVec (waveToComplex f) (insert u Y)) else 0) ≤
      ∑ η, if η x = none ∧ η y = none then ‖f η‖ ^ 2 else 0 := by
    intro u v huv hset
    have h1 : ∀ Y : Finset (Sites .d2 L), (if v ∈ Y ∧ u ∉ Y then
        sqn (holeVec (waveToComplex f) (insert u Y)) else 0) =
        (if u ∈ Y then 0 else if v ∈ insert u Y then
          sqn (holeVec (waveToComplex f) (insert u Y)) else 0) := by
      intro Y
      by_cases hu : u ∈ Y
      · simp [hu]
      · simp [hu, huv.symm]
    simp_rw [h1]
    rw [sum_flip_sets (waveToComplex f) u (fun X => v ∈ X)]
    refine le_of_eq (Finset.sum_congr rfl fun η _ => ?_)
    have h2 : (u ∈ holes η ∧ v ∈ holes η) ↔ (η x = none ∧ η y = none) := by
      have h3 : ∀ a b : Sites .d2 L, (a ∈ holes η ∧ b ∈ holes η) ↔
          ({a, b} : Finset (Sites .d2 L)) ⊆ holes η := by
        intro a b
        simp [Finset.insert_subset_iff]
      rw [h3, hset, ← h3, Exclusion.mem_holes, Exclusion.mem_holes]
    simp only [h2, waveToComplex, Complex.norm_real]
  have hle : ∑ η, (if η x = none ∧ η y = none then ‖f η‖ ^ 2 else 0) ≤
      Crude.closeHoleWt .d2 (4 * l) x f := by
    unfold Crude.closeHoleWt
    refine Finset.sum_le_sum fun η _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact (h2 ⟨h1.1, y, Exclusion.mem_holes.mpr h1.2, hxy.symm, by omega⟩).elim
    · positivity
    · exact le_rfl
  exact ⟨(hfin x y hxy rfl).trans hle, (hfin y x hxy.symm (Finset.pair_comm y x)).trans hle⟩

/-- The right side of Lemma 5.4, summed over the background holes. -/
lemma sum_hopRhs_le (f : Wave .d2 L) {l ϱ : ℕ} {x y : Sites .d2 L}
    (hadj : (torusGraph 2 L).Adj x y) :
    let g := fun Y => amp (stdSign (Sites .d2 L)).sgn (holeVec (waveToComplex f)) Y
    ∑ Y : Finset (Sites .d2 L), hopRhs l ϱ x y Y (g Y x) (g Y y) ≤ hopPrice l ϱ x y f := by
  intro g
  have hyx1 : torusMaxDist y x ≤ 1 := (Whitney.torusMaxDist_of_adj hadj.symm).le
  have h1 : ∑ Y : Finset (Sites .d2 L), sqn (Wall.hopFromTo (g Y x) (g Y y) x y) =
      ordCost (stdSign _) x y f + ordCost (stdSign _) y x f := by
    rw [Wall.sum_sqn_hopFromTo_eq_ordCost (stdSign (Sites .d2 L)) (waveToComplex f) hadj.1]
    exact congrArg₂ (· + ·) (ordCost_waveToComplex_eq x y f) (ordCost_waveToComplex_eq y x f)
  have h2 : ∑ Y : Finset (Sites .d2 L), sqn (g Y x) = Exclusion.siteWt f x :=
    (Wall.sum_sqn_site (d := .d2) (stdSign (Sites .d2 L)) (waveToComplex f) x).trans
      (siteWt_real f x)
  have h3 : ∑ Y : Finset (Sites .d2 L),
      (if ∃ z ∈ Y, torusMaxDist x z ≤ 4 * l then sqn (g Y x) else 0) =
      Crude.closeHoleWt .d2 (4 * l) x f :=
    (Wall.sum_close_site (d := .d2) (stdSign (Sites .d2 L)) (waveToComplex f) (4 * l) x).trans
      (closeHoleWt_real f (4 * l) x)
  have h4 : ∑ Y : Finset (Sites .d2 L), ((closeSet l ϱ x Y).card : ℝ) * sqn (g Y x) ≤
      ∑ z ∈ thicken .d2 (4 * (ϱ : ℝ)) {x}, pairCloseWt (4 * l) x z f :=
    sum_closeSet_le f l ϱ x
  have h5 : ∀ S : Region .d2 L, ∑ Y : Finset (Sites .d2 L), ∑ z ∈ S, pE x y Y (g Y x) z =
      ∑ z ∈ S, singletIn y z (fun η => η x = none) f := by
    intro S
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact (Wall.sum_pair_cost (d := .d2) (stdSign (Sites .d2 L)) (waveToComplex f) x y z).trans
      (singletIn_real f x y z)
  have hsig : 1 / (l : ℝ) ^ 2 * ∑ z ∈ thicken .d2 (4 * (l : ℝ)) {x},
        singletIn y z (fun η => η x = none) f + Crude.closeHoleWt .d2 (4 * l) x f ≤
      Crude.sigmaAt .d2 l x f := by
    unfold Crude.sigmaAt
    have hy : y ∈ thicken .d2 1 ({x} : Region .d2 L) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, x, Finset.mem_singleton_self x,
        by exact_mod_cast hyx1⟩
    have hs := Finset.single_le_sum (f := fun y' => ∑ p ∈ thicken .d2 (4 * (l : ℝ)) {x},
      singletIn y' p (fun η => η x = none) f)
      (fun y' _ => Finset.sum_nonneg fun p _ => Crude.singletIn_nonneg y' p _ f) hy
    have h6 := mul_le_mul_of_nonneg_left hs (show 0 ≤ 1 / (l : ℝ) ^ Dim.d2.toNat by positivity)
    have h7 : 0 ≤ (1 / (l : ℝ) ^ (2 * Dim.d2.toNat)) *
        (∑ p ∈ thicken .d2 (4 * (l : ℝ)) {x}, ∑ p' ∈ thicken .d2 (4 * (l : ℝ)) {x},
          singletIn p p' (fun η => η x = none) f) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Crude.singletIn_nonneg _ _ _ f)
    have h8 : 1 / (l : ℝ) ^ 2 * ∑ z ∈ thicken .d2 (4 * (l : ℝ)) {x},
        singletIn y z (fun η => η x = none) f ≤ (1 / (l : ℝ) ^ Dim.d2.toNat) *
          ∑ y' ∈ thicken .d2 1 {x}, ∑ p ∈ thicken .d2 (4 * (l : ℝ)) {x},
            singletIn y' p (fun η => η x = none) f := h6
    linarith
  unfold hopRhs
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1, h2, h3, h5, h5]
  have h9 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 / (ϱ : ℝ) ^ 2 by positivity)
  unfold hopPrice windowSinglet
  linarith

/-! ### The window next to the surface -/

lemma radius_at (ς ζ R : ℝ) {I : Region .d2 L} {x y : Sites .d2 L} (hς : 0 < ς) (hς4 : ς ≤ 1 / 4)
    (hx : x ∈ I) (hy : y ∉ I) (hadj : (torusGraph 2 L).Adj x y) (h1 : 1 ≤ windowSide ζ R) :
    Whitney.torusDist I y = 1 ∧ wideRadius2D ς ζ R I y = (windowSide ζ R : ℝ) := by
  have hI : I.Nonempty := ⟨x, hx⟩
  have hlo : 1 ≤ Whitney.torusDist I y := Crude.one_le_torusDist_iff.mpr
    ⟨hI, Finset.mem_compl.mpr hy⟩
  have hhi : Whitney.torusDist I y ≤ 1 :=
    (Whitney.torusDist_le_of_mem hx).trans (Whitney.torusMaxDist_of_adj hadj.symm).le
  have hd : Whitney.torusDist I y = 1 := le_antisymm hhi hlo
  refine ⟨hd, ?_⟩
  have h2 : (1 : ℝ) ≤ (windowSide ζ R : ℝ) := by exact_mod_cast h1
  unfold wideRadius2D
  rw [hd]
  change max (windowSide ζ R : ℝ) _ = _
  refine max_eq_left ((min_le_left _ _).trans ?_)
  push_cast
  linarith

lemma radius_bounds (ς ζ R : ℝ) (I : Region .d2 L) {B : ℝ} (hB1 : (windowSide ζ R : ℝ) ≤ B)
    (hB2 : ς * ζ * R ≤ B) (x : Sites .d2 L) :
    (windowSide ζ R : ℝ) ≤ wideRadius2D ς ζ R I x ∧ wideRadius2D ς ζ R I x ≤ B :=
  ⟨le_max_left _ _, max_le hB1 ((min_le_right _ _).trans hB2)⟩

lemma radius_lip (ς ζ R : ℝ) (hς : 0 < ς) (hς4 : ς ≤ 1 / 4) (I : Region .d2 L)
    (x y : Sites .d2 L) (hxy : torusMaxDist x y ≤ 1) :
    |wideRadius2D ς ζ R I x - wideRadius2D ς ζ R I y| ≤ 1 := by
  have h1 := Whitney.abs_torusDist_sub_le I x y
  have h2 : (torusMaxDist x y : ℝ) ≤ 1 := by exact_mod_cast hxy
  unfold wideRadius2D
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (by simp))
  rw [← mul_sub, abs_mul, abs_of_pos hς]
  calc ς * |(Whitney.torusDist I x : ℝ) - (Whitney.torusDist I y : ℝ)| ≤ 1 / 4 * 1 :=
        mul_le_mul hς4 (h1.trans h2) (abs_nonneg _) (by norm_num)
    _ ≤ 1 := by norm_num

lemma comp_eq_ip (χ v : Fin 2 → ℂ) : comp χ v = ip χ v := by
  simp [comp, ip, dotProduct, Fin.sum_univ_two]

section One
variable {p l : ℕ} [NeZero p]

lemma partExtHoleAmp_eq (P : PartDraw .d2 L p l) (I : Region .d2 L) (f : Wave .d2 L)
    (ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I)) (Y : Finset (Sites .d2 L))
    (z : Sites .d2 L) :
    partExtHoleAmp P I f ω Y z = Wall.partAmpl (partCellOf P) (partExtCells P I) (insert z Y) ω
      (amp (stdSign (Sites .d2 L)).sgn (holeVec (waveToComplex f)) Y z) := by
  rw [Wall.partAmpl_amp]
  rfl

/-- The integrand of term (ii) is the error vector of Lemma 5.4. -/
lemma integrand_eq (hp : CellParams L p l) (h2l : 2 * l ≤ L) {P : PartDraw .d2 L p l}
    {I : Region .d2 L} (hI : CellAdapted P I) {ς ζ R : ℝ} {kc : ℕ} {x y : Sites .d2 L}
    (hς : 0 < ς) (hς4 : ς ≤ 1 / 4) (hx : x ∈ I) (hy : y ∉ I)
    (hd : Whitney.torusDist I y = 1) (hyE : partCellOf P y ∈ partExtCells P I) (f : Wave .d2 L)
    (Y : Finset (Sites .d2 L)) (ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I)) :
    (let χ := extCellSpinor P I ω
     let N := wideBlochDir Iᶜ (wideRadius2D ς ζ R I) χ
     let ξ : Sites .d2 L → Spinor := fun z => canonicalDirSpinor (N z)
     ∑ τ : Cfg (Sites .d2 L),
       ‖wideTextureT textureCutoff Iᶜ ς kc (wideRadius2D ς ζ R I) χ ξ
           (fun z => partExtHoleAmp P I f ω Y z τ) y -
         Wall.tensorSpinAt x (ξ y) (partExtHoleAmp P I f ω Y x) τ‖ ^ 2) =
      sqn (hopErrVec (partCellOf P) (partExtCells P I) Y x y ⟨partCellOf P y, hyE⟩
        (cellWt P I (wideRadius2D ς ζ R I) y)
        (amp (stdSign (Sites .d2 L)).sgn (holeVec (waveToComplex f)) Y x)
        (amp (stdSign (Sites .d2 L)).sgn (holeVec (waveToComplex f)) Y y) ω) := by
  let χ := extCellSpinor P I ω
  let N := wideBlochDir Iᶜ (wideRadius2D ς ζ R I) χ
  let ξ : Sites .d2 L → Spinor := fun z => canonicalDirSpinor (N z)
  change ∑ τ : Cfg (Sites .d2 L),
       ‖wideTextureT textureCutoff Iᶜ ς kc (wideRadius2D ς ζ R I) χ ξ
           (fun z => partExtHoleAmp P I f ω Y z τ) y -
         Wall.tensorSpinAt x (ξ y) (partExtHoleAmp P I f ω Y x) τ‖ ^ 2 = _
  unfold sqn
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hyI : y ∈ Iᶜ := Finset.mem_compl.mpr hy
  have hid : IsIdentityAt Iᶜ (Whitney.whitneyKernel .d2 L ς kc Iᶜ) y := by
    refine whitney_identity_at hς ⟨x, by rwa [compl_compl]⟩ hyI ?_
    rw [compl_compl, hd, Nat.cast_one]
    have h4 : (4 : ℝ) ≤ ς⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hς]
      linarith
    linarith
  rw [wideTextureT_boundary textureCutoff Iᶜ ς kc _ χ ξ _ hid]
  have hN : N y = winN (cellWt P I (wideRadius2D ς ζ R I) y) (fun i => dirVec (ω i).1) :=
    winN_cellWt hp h2l hI _ y ω
  have hχ : χ y = dirVec (ω ⟨partCellOf P y, hyE⟩).1 := dite_eq_left hyE
  have hξ : ξ y = canonicalDirSpinor
      (winN (cellWt P I (wideRadius2D ς ζ R I) y) (fun i => dirVec (ω i).1)) := by
    change canonicalDirSpinor (N y) = _
    rw [hN]
  change ‖((textureCutoff ‖N y‖ : ℝ) : ℂ) • (ip (χ y) (ξ y) • partExtHoleAmp P I f ω Y y τ) -
    _‖ ^ 2 = _
  rw [hξ, hN, hχ, partExtHoleAmp_eq, partExtHoleAmp_eq, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  unfold hopErrVec
  rw [← comp_eq_ip]

/-- The summand of `hopBond` for the background holes `Y`. -/
def hopTerm (ς ζ R : ℝ) (kc : ℕ) (P : PartDraw .d2 L p l) (I : Region .d2 L) (f : Wave .d2 L)
    (x y : Sites .d2 L) (Y : Finset (Sites .d2 L)) : ℝ :=
  if x ∉ Y ∧ y ∉ Y then
    ∫ ω,
      (let χ := extCellSpinor P I ω
       let N := wideBlochDir Iᶜ (wideRadius2D ς ζ R I) χ
       let ξ : Sites .d2 L → Spinor := fun z => canonicalDirSpinor (N z)
       ∑ τ : Cfg (Sites .d2 L),
         ‖wideTextureT textureCutoff Iᶜ ς kc (wideRadius2D ς ζ R I) χ ξ
             (fun z => partExtHoleAmp P I f ω Y z τ) y -
           Wall.tensorSpinAt x (ξ y) (partExtHoleAmp P I f ω Y x) τ‖ ^ 2)
      ∂(Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I))
  else if y ∈ Y ∧ x ∉ Y then sqn (holeVec (waveToComplex f) (insert x Y))
  else if x ∈ Y ∧ y ∉ Y then sqn (holeVec (waveToComplex f) (insert y Y))
  else 0

lemma hopBond_eq (ς ζ R : ℝ) (kc : ℕ) (P : PartDraw .d2 L p l) (I : Region .d2 L)
    (f : Wave .d2 L) (x y : Sites .d2 L) :
    hopBond ς ζ R kc P I f x y = ∑ Y : Finset (Sites .d2 L), hopTerm ς ζ R kc P I f x y Y := rfl

end One

/-- **Lemma 5.4 (`h:lem:hop`)**: the hop through the surface for one surface bond of one draw,
summed over the background holes. -/
theorem hopBound : HopBound := by
  obtain ⟨Cw, hCw, hwide⟩ := wideWeight_properties
  refine ⟨10000000 * (Cw + 1) + 2, by positivity, 6, ?_⟩
  intro ς ζ R hς hς4 hζ hζ1 hR l kc p q L _ _ hl hlϱ hϱq hςq hqL hkc hp P I hI hthick f x y hx hy
    hadj
  set ϱ := windowSide ζ R with hϱdef
  have h2l : 2 * l ≤ L := by omega
  have hϱ1 : 1 ≤ ϱ := by omega
  have hϱ6 : (6 : ℝ) ≤ (ϱ : ℝ) := by exact_mod_cast hl.trans hlϱ
  have hϱ0 : (0 : ℝ) < (ϱ : ℝ) := by linarith
  have hϱq' : 100 * (ϱ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hϱq
  have hyI : y ∈ Iᶜ := Finset.mem_compl.mpr hy
  have hyE : partCellOf P y ∈ partExtCells P I := (CrudeGrad.mem_ext_iff hp h2l hI y).mp hyI
  obtain ⟨hd, hrad⟩ := radius_at ς ζ R hς hς4 hx hy hadj hϱ1
  set b' := wideRadius2D ς ζ R I
  have hbd := fun z => radius_bounds ς ζ R I (B := (q : ℝ) / 8) (by linarith) (by linarith) z
  obtain ⟨hw1, hw2, _, _⟩ := hwide hqL Iᶜ hthick b'
    (fun z _ => ⟨by linarith [(hbd z).1], (hbd z).2⟩)
    (fun u _ v _ huv => radius_lip ς ζ R hς hς4 I u v huv)
  have hsupp : ∀ z ∈ Iᶜ, wideWeight Iᶜ b' y z ≠ 0 → torusMaxDist z y ≤ ϱ := by
    intro z _ hne
    by_contra hcon
    refine hne ?_
    have h1 : (1 : ℝ) ≤ (torusMaxDist z y : ℝ) / b' y := by
      rw [hrad, le_div_iff₀ hϱ0, one_mul]
      exact_mod_cast (not_le.mp hcon).le
    unfold wideWeight
    dsimp only
    split_ifs
    · rw [radialProfile_eq_zero h1, zero_div]
    · rfl
  let g := fun Y => amp (stdSign (Sites .d2 L)).sgn (holeVec (waveToComplex f)) Y
  have hxy1 : torusMaxDist x y ≤ 1 := (Whitney.torusMaxDist_of_adj hadj).le
  have hrhs0 : ∀ Y, 0 ≤ hopRhs l ϱ x y Y (g Y x) (g Y y) := by
    intro Y
    unfold hopRhs
    have h1 := HubbardTexture.sqn_nn (Wall.hopFromTo (g Y x) (g Y y) x y)
    have h2 := HubbardTexture.sqn_nn (g Y x)
    have h3 : 0 ≤ if ∃ z ∈ Y, torusMaxDist x z ≤ 4 * l then sqn (g Y x) else 0 := by
      split_ifs <;> [exact h2; exact le_rfl]
    have h4 : ∀ S : Region .d2 L, 0 ≤ ∑ z ∈ S, pE x y Y (g Y x) z := fun S =>
      Finset.sum_nonneg fun z _ => pE_nonneg x y Y _ z
    have h5 := h4 (thicken .d2 (4 * (ϱ : ℝ)) {y})
    have h6 := h4 (thicken .d2 (4 * (l : ℝ)) {x})
    positivity
  have hone : ∀ Y : Finset (Sites .d2 L), hopTerm ς ζ R kc P I f x y Y ≤ 10000000 * (Cw + 1) *
      hopRhs l ϱ x y Y (g Y x) (g Y y) +
        (if y ∈ Y ∧ x ∉ Y then sqn (holeVec (waveToComplex f) (insert x Y)) else 0) +
        (if x ∈ Y ∧ y ∉ Y then sqn (holeVec (waveToComplex f) (insert y Y)) else 0) := by
    intro Y
    have hK : 0 ≤ 10000000 * (Cw + 1) * hopRhs l ϱ x y Y (g Y x) (g Y y) :=
      mul_nonneg (by positivity) (hrhs0 Y)
    have hs := fun X => HubbardTexture.sqn_nn (holeVec (waveToComplex f) X)
    unfold hopTerm
    by_cases h1 : x ∉ Y ∧ y ∉ Y
    · rw [ite_eq_left h1, ite_eq_right (fun h => h1.2 h.1), ite_eq_right (fun h => h1.1 h.1),
        add_zero, add_zero]
      have hfam := Wall.isHoleFamily_amp_holeVec (d := .d2) (stdSign (Sites .d2 L))
        (waveToComplex f) Y
      refine le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun ω =>
        integrand_eq hp h2l hI hς hς4 hx hy hd hyE f Y ω))) ?_
      exact hop_background hp h2l hI hl hlϱ hx hy hadj hyE hCw
        (fun z hz => (hw2 y hyI z hz).1)
        (fun z hz => by rw [← hrad]; exact (hw2 y hyI z hz).2)
        (hw1 y hyI) hsupp Y h1.2 (g Y x) (g Y y) (hfam.2 x)
    · rw [ite_eq_right h1]
      split_ifs with h2 h3 h3
      · exact absurd h3.1 h2.2
      · linarith
      · linarith [hs (insert y Y)]
      · linarith
  have hsum := Finset.sum_le_sum fun Y (_ : Y ∈ Finset.univ) => hone Y
  rw [hopBond_eq]
  refine hsum.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  obtain ⟨hb1, hb2⟩ := sum_blocked_le f (l := l) (by omega) hadj.1 hxy1
  have hmain := sum_hopRhs_le f (l := l) (ϱ := ϱ) hadj
  dsimp only at hmain
  have hclose : Crude.closeHoleWt .d2 (4 * l) x f ≤ hopPrice l ϱ x y f := by
    refine (closeHoleWt_le_sigmaAt l x f).trans ?_
    unfold hopPrice
    have h1 := Plaquette.ordCost_nonneg (stdSign (Sites .d2 L)) x y f
    have h2 := Plaquette.ordCost_nonneg (stdSign (Sites .d2 L)) y x f
    have h3 : 0 ≤ (1 / (l : ℝ) ^ 4 + 1 / (ϱ : ℝ) ^ 2) * Exclusion.siteWt f x :=
      mul_nonneg (by positivity) (Crude.siteWt_nonneg f x)
    have h5 := windowSinglet_nonneg ϱ x y f
    have h6 : 0 ≤ 1 / (ϱ : ℝ) ^ 2 *
        ∑ z ∈ thicken .d2 (4 * (ϱ : ℝ)) {x}, pairCloseWt (4 * l) x z f :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => pairCloseWt_nonneg _ x z f)
    linarith
  have h7 := mul_le_mul_of_nonneg_left hmain (show 0 ≤ 10000000 * (Cw + 1) by positivity)
  linarith

end SquareTJ.Crude55
