-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradDefs
public import SquareTJ.Large31NoiseMain
public import WeakExchange.FlexBonds
public import WeakExchange.NearSurface
public import WeakExchange.WallCorrelation
public import SquareTJ.Crude55HopFinal
import all HubbardDoping.Body.Bonds
import all HubbardDoping.Body.Reduce
import Mathlib

/-!
# The weak bonds of one draw (`SquareTJ.CrudeGradWeakBond`)

For one bond of one rectangular mesh, summed over the background holes and integrated over the
labels: the energy of the weak bond (the paper's `w`), and the changes of `N` on the weak bond (the
paper's `r`). Both are paid by the price `longWall` of the wall bond. No mean over the mesh is used.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open HubbardDoping.Spin WeakExchange.Flex SquareTJ.Large31
open HubbardPlane (T2 ee)
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
  card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open MeasureTheory
open WeakExchange (Region)
open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open SquareTJ.Statements2D (waveToComplex)
open scoped ComplexConjugate Matrix

variable {L : ℕ} [NeZero L]

/-- The amplitudes of a real wave for all background holes. -/
def fam (f : WeakExchange.Wave .d2 L) (Y : Finset (T2 L)) : T2 L → Cfg (T2 L) → ℂ :=
  WeakExchange.CrudeApply.sector (d := .d2) (waveToComplex f) Y

lemma fam_valid (f : WeakExchange.Wave .d2 L) (Y : Finset (T2 L)) : IsHoleFamily Y (fam f Y) :=
  WeakExchange.CrudeApply.sector_valid (d := .d2) (waveToComplex f) Y

/-- The price of one wall bond in terms of the amplitudes. -/
def bondCost (l : ℕ) (f : WeakExchange.Wave .d2 L) (a : Fin 2) (x : T2 L) (Y : Finset (T2 L)) : ℝ :=
  sqn (hopVec (fam f Y) a x) + (sitePairs l Y x (x + ee a) (fam f Y x) / (l : ℝ) ^ 2 +
    nearPairs l Y x (fam f Y x) / (l : ℝ) ^ 4) + sqn (fam f Y x) / (l : ℝ) ^ 4

lemma bondCost_nonneg (l : ℕ) (f : WeakExchange.Wave .d2 L) (a : Fin 2) (x : T2 L)
    (Y : Finset (T2 L)) : 0 ≤ bondCost l f a x Y := by
  have a1 := sitePairs_nonneg_aux l Y x (x + ee a) (fam f Y x)
  have a2 := nearPairs_nonneg_aux l Y x (fam f Y x)
  have a3 := HubbardDoping.Body.sqn_nonneg_aux (fam f Y x)
  have a4 := HubbardDoping.Body.sqn_nonneg_aux (hopVec (fam f Y) a x)
  unfold bondCost
  positivity

lemma step_dist (a : Fin 2) (x : T2 L) :
    torusMaxDist (d := 2) x (x + ee a) ≤ 1 := by
  have h := WeakExchange.NearSurface.torusMaxDist_single_le (d := .d2) (L := L) a 1
  have h2 : ∀ j : Fin 2, x j - (x + ee a : T2 L) j = (0 : T2 L) j - (Pi.single a ((1 : ℕ) : ZMod L) : T2 L) j :=
    fun j => by simp [ee]
  refine le_trans (le_of_eq ?_) h
  unfold torusMaxDist
  refine congrArg (Finset.sup Finset.univ) (funext fun j => ?_)
  rw [h2 j]
  rfl

lemma sigmaAt_real (l : ℕ) (x : WeakExchange.Sites .d2 L) (f : WeakExchange.Wave .d2 L) :
    WeakExchange.Crude.sigmaAt .d2 l x (waveToComplex f) = WeakExchange.Crude.sigmaAt .d2 l x f := by
  unfold WeakExchange.Crude.sigmaAt
  simp only [Crude55.singletIn_real, Crude55.closeHoleWt_real]

/-- The local correlation cost grows with the size of the cells. -/
lemma sigmaAt_double {l : ℕ} (hl : 1 ≤ l) (x : T2 L) (f : WeakExchange.Wave .d2 L) :
    WeakExchange.Crude.sigmaAt .d2 l x f ≤ 16 * WeakExchange.Crude.sigmaAt .d2 (2 * l) x f := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hT : WeakExchange.thicken .d2 (4 * (l : ℝ)) ({x} : Region .d2 L) ⊆
      WeakExchange.thicken .d2 (4 * ((2 * l : ℕ) : ℝ)) {x} :=
    WeakExchange.Crude.thicken_mono (by push_cast; linarith) (Finset.Subset.refl _)
  have hs : ∀ u v : T2 L, 0 ≤ singletIn u v (fun η : TJConf (WeakExchange.Sites .d2 L) => η x = none) f :=
    fun u v => WeakExchange.Crude.singletIn_nonneg u v _ f
  have h1 : ∑ y ∈ WeakExchange.thicken .d2 1 ({x} : Region .d2 L),
      ∑ q ∈ WeakExchange.thicken .d2 (4 * (l : ℝ)) ({x} : Region .d2 L),
        singletIn y q (fun η => η x = none) f ≤
      ∑ y ∈ WeakExchange.thicken .d2 1 ({x} : Region .d2 L),
        ∑ q ∈ WeakExchange.thicken .d2 (4 * ((2 * l : ℕ) : ℝ)) ({x} : Region .d2 L),
          singletIn y q (fun η => η x = none) f :=
    Finset.sum_le_sum fun y _ => Finset.sum_le_sum_of_subset_of_nonneg hT fun q _ _ => hs y q
  have h2 : ∑ y ∈ WeakExchange.thicken .d2 (4 * (l : ℝ)) ({x} : Region .d2 L),
      ∑ q ∈ WeakExchange.thicken .d2 (4 * (l : ℝ)) ({x} : Region .d2 L),
        singletIn y q (fun η => η x = none) f ≤
      ∑ y ∈ WeakExchange.thicken .d2 (4 * ((2 * l : ℕ) : ℝ)) ({x} : Region .d2 L),
        ∑ q ∈ WeakExchange.thicken .d2 (4 * ((2 * l : ℕ) : ℝ)) ({x} : Region .d2 L),
          singletIn y q (fun η => η x = none) f :=
    (Finset.sum_le_sum fun y _ => Finset.sum_le_sum_of_subset_of_nonneg hT fun q _ _ =>
      hs y q).trans (Finset.sum_le_sum_of_subset_of_nonneg hT fun y _ _ =>
        Finset.sum_nonneg fun q _ => hs y q)
  have h3 : WeakExchange.Crude.closeHoleWt .d2 (4 * l) x f ≤
      WeakExchange.Crude.closeHoleWt .d2 (4 * (2 * l)) x f := by
    unfold WeakExchange.Crude.closeHoleWt
    refine Finset.sum_le_sum fun η _ => ?_
    split_ifs with c1 c2
    · exact le_rfl
    · obtain ⟨d1, z, d2, d3, d4⟩ := c1
      exact (c2 ⟨d1, z, d2, d3, by omega⟩).elim
    · positivity
    · exact le_rfl
  have h4 := WeakExchange.Crude.closeHoleWt_nonneg (d := .d2) (4 * (2 * l)) x f
  have hdef : ∀ n : ℕ, 1 / (n : ℝ) ^ Dim.d2.toNat *
      (∑ y ∈ WeakExchange.thicken .d2 1 ({x} : Region .d2 L),
        ∑ q ∈ WeakExchange.thicken .d2 (4 * (n : ℝ)) ({x} : Region .d2 L),
          singletIn y q (fun η => η x = none) f) +
      1 / (n : ℝ) ^ (2 * Dim.d2.toNat) *
        (∑ y ∈ WeakExchange.thicken .d2 (4 * (n : ℝ)) ({x} : Region .d2 L),
          ∑ q ∈ WeakExchange.thicken .d2 (4 * (n : ℝ)) ({x} : Region .d2 L),
            singletIn y q (fun η => η x = none) f) +
      WeakExchange.Crude.closeHoleWt .d2 (4 * n) x f = WeakExchange.Crude.sigmaAt .d2 n x f :=
    fun _ => rfl
  rw [← hdef l, ← hdef (2 * l)]
  have e1 : 1 / (l : ℝ) ^ Dim.d2.toNat = 4 * (1 / ((2 * l : ℕ) : ℝ) ^ Dim.d2.toNat) := by
    change 1 / (l : ℝ) ^ 2 = 4 * (1 / ((2 * l : ℕ) : ℝ) ^ 2)
    push_cast
    field_simp
    norm_num
  have e2 : 1 / (l : ℝ) ^ (2 * Dim.d2.toNat) =
      16 * (1 / ((2 * l : ℕ) : ℝ) ^ (2 * Dim.d2.toNat)) := by
    change 1 / (l : ℝ) ^ 4 = 16 * (1 / ((2 * l : ℕ) : ℝ) ^ 4)
    push_cast
    field_simp
    norm_num
  rw [e1, e2]
  have p1 : 0 ≤ 1 / ((2 * l : ℕ) : ℝ) ^ Dim.d2.toNat := by positivity
  have p2 : 0 ≤ 1 / ((2 * l : ℕ) : ℝ) ^ (2 * Dim.d2.toNat) := by positivity
  have q1 := mul_le_mul_of_nonneg_left h1 p1
  have q2 := mul_le_mul_of_nonneg_left h2 p2
  have q0 : 0 ≤ 1 / ((2 * l : ℕ) : ℝ) ^ Dim.d2.toNat *
      ∑ y ∈ WeakExchange.thicken .d2 1 ({x} : Region .d2 L),
        ∑ q ∈ WeakExchange.thicken .d2 (4 * (l : ℝ)) ({x} : Region .d2 L),
          singletIn y q (fun η => η x = none) f :=
    mul_nonneg p1 (Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun q _ => hs y q)
  clear e1 e2 h1 h2
  generalize 1 / ((2 * l : ℕ) : ℝ) ^ Dim.d2.toNat = α at *
  generalize 1 / ((2 * l : ℕ) : ℝ) ^ (2 * Dim.d2.toNat) = β at *
  rw [mul_assoc, mul_assoc]
  linarith

/-- The price of a wall bond, summed over the background holes. -/
theorem sum_bondCost_le {l : ℕ} (hl : 1 ≤ l) (hL : 2 ≤ L) (f : WeakExchange.Wave .d2 L) (a : Fin 2)
    (x : T2 L) : ∑ Y, bondCost l f a x Y ≤ 16 * longWall l x (x + ee a) f := by
  have hne : x ≠ x + ee a := (neighbor_ne hL a x _ (Or.inl rfl)).symm
  have hd := step_dist a x
  set y : T2 L := x + ee a with hy
  have h1 : ∑ Y, sqn (hopVec (fam f Y) a x) = ordCost (stdSign (WeakExchange.Sites .d2 L)) x y f +
      ordCost (stdSign (WeakExchange.Sites .d2 L)) y x f := by
    refine Eq.trans (WeakExchange.Wall.sum_sqn_hopFromTo_eq_ordCost (stdSign (WeakExchange.Sites .d2 L))
      (waveToComplex f) hne) ?_
    exact congrArg₂ (· + ·) (Statements2D.ordCost_waveToComplex_eq x y f)
      (Statements2D.ordCost_waveToComplex_eq y x f)
  have h2 : ∑ Y, sqn (fam f Y x) = Exclusion.siteWt f x :=
    (WeakExchange.Wall.sum_sqn_site (d := .d2) (stdSign (WeakExchange.Sites .d2 L)) (waveToComplex f) x).trans
      (Crude55.siteWt_real f x)
  have h3 : ∑ Y, (sitePairs l Y x y (fam f Y x) / (l : ℝ) ^ 2 +
      nearPairs l Y x (fam f Y x) / (l : ℝ) ^ 4) ≤ WeakExchange.Crude.sigmaAt .d2 l x f := by
    have h4 : ∑ Y, WeakExchange.Wall.sigmaForm .d2 l Y x (fam f Y x) =
        WeakExchange.Crude.sigmaAt .d2 l x (waveToComplex f) :=
      WeakExchange.Wall.sum_sigmaForm (d := .d2) (stdSign (WeakExchange.Sites .d2 L)) (waveToComplex f) l x
    have h5 := sigmaAt_real l x f
    rw [← h5, ← h4]
    refine Finset.sum_le_sum fun Y _ => ?_
    unfold WeakExchange.Wall.sigmaForm
    have h6 : sitePairs l Y x y (fam f Y x) ≤ ∑ z : T2 L,
        if torusMaxDist (d := 2) x z ≤ 1 then sitePairs l Y x z (fam f Y x) else 0 := by
      refine le_trans (le_of_eq (ite_eq_left hd).symm) (Finset.single_le_sum
        (f := fun z : T2 L => if torusMaxDist (d := 2) x z ≤ 1 then
          sitePairs l Y x z (fam f Y x) else 0) (fun z _ => ?_) (Finset.mem_univ y))
      split_ifs
      · exact sitePairs_nonneg_aux l Y x z _
      · exact le_rfl
    have h7 : 0 ≤ if ∃ z ∈ Y, torusMaxDist (d := 2) x z ≤ 4 * l then sqn (fam f Y x) else 0 := by
      split_ifs
      · exact HubbardDoping.Body.sqn_nonneg_aux _
      · exact le_rfl
    have h8 := div_le_div_of_nonneg_right h6 (show (0 : ℝ) ≤ (l : ℝ) ^ 2 by positivity)
    exact (add_le_add h8 le_rfl).trans (le_add_of_nonneg_right h7)
  have h9 := sigmaAt_double hl x f
  have hx := WeakExchange.Crude.siteWt_nonneg f x
  have hy' := WeakExchange.Crude.siteWt_nonneg f y
  have o1 := Plaquette.ordCost_nonneg (stdSign (WeakExchange.Sites .d2 L)) x y f
  have o2 := Plaquette.ordCost_nonneg (stdSign (WeakExchange.Sites .d2 L)) y x f
  have s2 := WeakExchange.Crude.sigmaAt_nonneg (d := .d2) (2 * l) y f
  have hl4 : (0 : ℝ) ≤ (l : ℝ) ^ 4 := by positivity
  have e : ∑ Y, bondCost l f a x Y = ∑ Y, sqn (hopVec (fam f Y) a x) +
      ∑ Y, (sitePairs l Y x y (fam f Y x) / (l : ℝ) ^ 2 +
        nearPairs l Y x (fam f Y x) / (l : ℝ) ^ 4) + (∑ Y, sqn (fam f Y x)) / (l : ℝ) ^ 4 := by
    unfold bondCost
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_div]
  have key : ordCost (stdSign (WeakExchange.Sites .d2 L)) x y f +
      ordCost (stdSign (WeakExchange.Sites .d2 L)) y x f +
      (Exclusion.siteWt f x + Exclusion.siteWt f y) / (l : ℝ) ^ 4 +
      (WeakExchange.Crude.sigmaAt .d2 (2 * l) x f + WeakExchange.Crude.sigmaAt .d2 (2 * l) y f) =
      longWall l x y f := rfl
  rw [e, h1, h2]
  change _ ≤ 16 * longWall l x y f
  rw [← key]
  have t1 : 0 ≤ Exclusion.siteWt f x / (l : ℝ) ^ 4 := div_nonneg hx hl4
  have t2 : 0 ≤ Exclusion.siteWt f y / (l : ℝ) ^ 4 := div_nonneg hy' hl4
  rw [add_div]
  linarith

/-- **The weak energy of one bond of one mesh** (the paper's `w`), for one background. -/
theorem weakE_one : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (v : T2 L) (κ : ℝ)
    (f : WeakExchange.Wave .d2 L) (Y : Finset (T2 L)) (a : Fin 2) (x : T2 L), 8 ≤ l → 16 * l ≤ L →
    0 < κ → κ ≤ 1 →
    Integrable (fun ω => weakE κ l v Y (fam f Y) ω a x) (allMeasure _ _) ∧
    ∫ ω, weakE κ l v Y (fam f Y) ω a x ∂allMeasure _ _ ≤
      if cellIdx l v x = cellIdx l v (x + ee a) then 0 else C * bondCost l f a x Y := by
  obtain ⟨Cw, hCw, hweak⟩ := WeakExchange.Flex.weak_bond 2 (by norm_num)
  refine ⟨2 + 2 * Cw, by positivity, ?_⟩
  intro _ L _ l v κ f Y a x hl hL16 hκ hκ1
  have hlr : (8 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  obtain ⟨hi, hb⟩ := hweak L l v κ Y (fam f Y) a x (by omega) hL16 hκ hκ1 (fam_valid f Y)
  have himp : ∀ ω, WeakB κ l v Y ω a x → weakBond l v κ ω Y a x := by
    intro ω hw
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hw
    have hcard : ∀ z : T2 L, ((ω (cellIdx l v z)).2.card : ℝ) ≤ κ ^ 2 * (l : ℝ) →
        8 * (ω (cellIdx l v z)).2.card ≤ (fullCell l v (cellIdx l v z)).card := by
      intro z hz
      have d1 := (WeakExchange.Flex.card_fullCell l (by omega) (by omega) v z).1
      have d2 : ((ω (cellIdx l v z)).2.card : ℝ) ≤ l :=
        hz.trans (mul_le_of_le_one_left hl0.le (pow_le_one₀ hκ.le hκ1))
      have d3 : (ω (cellIdx l v z)).2.card ≤ l := by exact_mod_cast d2
      calc 8 * (ω (cellIdx l v z)).2.card ≤ l * l := Nat.mul_le_mul hl d3
        _ = l ^ 2 := by ring
        _ ≤ _ := d1
    exact ⟨c1, c2, c3, c4, hcard _ c5, hcard _ c6, c7⟩
  have hnn : ∀ ω, 0 ≤ weakE κ l v Y (fam f Y) ω a x := fun ω => by
    unfold weakE
    split_ifs
    · positivity
    · exact le_rfl
  have hint : Integrable (fun ω => weakE κ l v Y (fam f Y) ω a x) (allMeasure _ _) := by
    refine (hi.indicator (measurable_weakB κ l v Y a x)).congr
      (Filter.Eventually.of_forall fun ω => ?_)
    by_cases hw : WeakB κ l v Y ω a x
    · rw [Set.indicator_of_mem (show ω ∈ {ω | WeakB κ l v Y ω a x} from hw)]
      change _ = weakE κ l v Y (fam f Y) ω a x
      unfold weakE
      rw [ite_eq_left hw, ite_eq_left (himp ω hw)]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | WeakB κ l v Y ω a x} from hw)]
      change _ = weakE κ l v Y (fam f Y) ω a x
      unfold weakE
      rw [ite_eq_right hw]
  refine ⟨hint, ?_⟩
  have hle : ∫ ω, weakE κ l v Y (fam f Y) ω a x ∂allMeasure _ _ ≤ _ :=
    integral_mono hint hi fun ω => by
      dsimp only
      unfold weakE
      by_cases hw : WeakB κ l v Y ω a x
      · rw [ite_eq_left hw, ite_eq_left (himp ω hw)]
      · rw [ite_eq_right hw]
        split_ifs
        · positivity
        · exact le_rfl
  refine hle.trans (hb.trans ?_)
  change (if cellIdx l v x = cellIdx l v (x + ee a) then (0 : ℝ) else _) ≤ _
  split_ifs
  · exact le_rfl
  · have a1 := sitePairs_nonneg_aux l Y x (x + ee a) (fam f Y x)
    have a2 := nearPairs_nonneg_aux l Y x (fam f Y x)
    have a3 := HubbardDoping.Body.sqn_nonneg_aux (fam f Y x)
    have a4 := HubbardDoping.Body.sqn_nonneg_aux (hopVec (fam f Y) a x)
    have hc : κ ^ 2 + 1 / (l : ℝ) ^ 2 ≤ 2 := by
      have e1 : κ ^ 2 ≤ 1 := pow_le_one₀ hκ.le hκ1
      have e2 : 1 / (l : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      linarith
    have b0 : 0 ≤ sitePairs l Y x (x + ee a) (fam f Y x) / (l : ℝ) ^ 2 +
        nearPairs l Y x (fam f Y x) / (l : ℝ) ^ 4 := by positivity
    have b1 := mul_le_mul_of_nonneg_right hc b0
    have b2 : 0 ≤ sqn (fam f Y x) / (l : ℝ) ^ 4 := by positivity
    have b3 := mul_le_mul_of_nonneg_left (add_le_add b1 (le_refl (sqn (fam f Y x) / (l : ℝ) ^ 4)))
      hCw.le
    unfold bondCost
    refine (add_le_add le_rfl b3).trans ?_
    have c0 := mul_nonneg hCw.le a4
    have c1 := mul_nonneg hCw.le b2
    have c2 := mul_nonneg hCw.le b0
    linarith

/-- **The change of `N` on one weak bond of one mesh** (the paper's `r`), for one background. The
cell of `N` is one of the two cells at the bond. -/
theorem noiseE_one [Mesh] (l : ℕ) (hl : 5 ≤ l) (hL : 16 * l ≤ L) (v : T2 L) {κ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ ≤ 1 / 8) (f : WeakExchange.Wave .d2 L) (Y : Finset (T2 L)) (a : Fin 2) (x : T2 L)
    (e : Bool) :
    ∫ ω, (open Classical in if WeakB κ l v Y ω a x then
      ‖nAmp l v Y (fam f Y) ω (cellIdx l v (if e then x + ee a else x)) (x + ee a) -
        bondPhase l v ω a x * nAmp l v Y (fam f Y) ω (cellIdx l v (if e then x + ee a else x)) x‖ ^ 2
      else 0) ∂allMeasure _ _ ≤
      if cellIdx l v x = cellIdx l v (x + ee a) then 0 else
        80000 * bondCost l f a x Y := by
  refine (noise_bond l hl hL v κ hκ hκ1 Y (fam f Y) (fam_valid f Y) a x e).2.trans ?_
  split_ifs
  · exact le_rfl
  · have hl1 : (5 : ℝ) ≤ l := by exact_mod_cast hl
    have hl0 : (0 : ℝ) < l := by linarith
    have a1 := sitePairs_nonneg_aux l Y x (x + ee a) (fam f Y x)
    have a2 := nearPairs_nonneg_aux l Y x (fam f Y x)
    have a3 := HubbardDoping.Body.sqn_nonneg_aux (fam f Y x)
    have a4 := HubbardDoping.Body.sqn_nonneg_aux (hopVec (fam f Y) a x)
    have hl2 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
    have b1 : sqn (hopVec (fam f Y) a x) / (l : ℝ) ^ 2 ≤ sqn (hopVec (fam f Y) a x) :=
      div_le_self a4 hl2
    have b2 : sitePairs l Y x (x + ee a) (fam f Y x) / (l : ℝ) ^ 4 ≤
        sitePairs l Y x (x + ee a) (fam f Y x) / (l : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left a1 (by positivity)
        (pow_le_pow_right₀ (by linarith) (by norm_num))
    have b3 : nearPairs l Y x (fam f Y x) / (l : ℝ) ^ 6 ≤
        nearPairs l Y x (fam f Y x) / (l : ℝ) ^ 4 :=
      div_le_div_of_nonneg_left a2 (by positivity)
        (pow_le_pow_right₀ (by linarith) (by norm_num))
    unfold bondCost
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [add_div]
    linarith

end SquareTJ.CrudeGrad
