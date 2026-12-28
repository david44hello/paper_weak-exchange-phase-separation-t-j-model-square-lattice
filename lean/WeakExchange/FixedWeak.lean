-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FixedWeakLoops
import Mathlib

@[expose] public section
noncomputable section

namespace WeakExchange.FixedWeak

open Filter MeasureTheory
open HubbardCoexistence HubbardCoexistence.Phys HubbardCoexistence.Phys.Plaquette
open HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open HubbardTexture
open scoped BigOperators

/-! ### Constants and bridge to `HubbardTexture.Wall` and `HubbardDoping.Body.weak_bond` -/

/-- Constant from the local two-cell weak-bond estimate `HubbardDoping.Body.weak_bond 3`. -/
def rawWeakBondConst : ℝ :=
  (HubbardDoping.Body.weak_bond 3 (by decide)).choose

lemma rawWeakBondConst_pos : 0 < rawWeakBondConst :=
  (HubbardDoping.Body.weak_bond 3 (by decide)).choose_spec.1

/-- Quantitative constant governing the weak-bond remainder for every fixed cell shift `v`. -/
def weakConst : ℝ :=
  rawWeakBondConst * max (3 * (729 + 531441) * wallPairConst) 3

lemma weakConst_pos : 0 < weakConst := by
  unfold weakConst
  have h1 := rawWeakBondConst_pos
  have h2 : (0 : ℝ) < max (3 * (729 + 531441) * wallPairConst) 3 :=
    lt_max_of_lt_right (by norm_num)
  positivity

private lemma flip_card_bound (l m n : ℕ) (κ : ℝ)
    (hl : 1 ≤ l) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 4)
    (hn : l ^ 3 ≤ n) (hm : (m : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2) :
    8 * m ≤ n := by
  have hlR : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hκsq : 8 * κ ^ 2 ≤ 1 := by nlinarith
  have hp : 8 * κ ^ 2 ≤ (l : ℝ) := hκsq.trans hlR
  have hh : 8 * (m : ℝ) ≤ (l : ℝ) ^ 3 := by
    calc
      8 * (m : ℝ) ≤ 8 * (κ ^ 2 * (l : ℝ) ^ 2) := by linarith
      _ = (8 * κ ^ 2) * (l : ℝ) ^ 2 := by ring
      _ ≤ (l : ℝ) * (l : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hp (sq_nonneg _)
      _ = (l : ℝ) ^ 3 := by ring
  have hnR : (l : ℝ) ^ 3 ≤ (n : ℝ) := by exact_mod_cast hn
  exact_mod_cast (hh.trans hnR)

/-- Every `HubbardTexture.WeakB` bond with `κ ≤ 1 / 4` satisfies `HubbardDoping.Body.weakBond`. -/
lemma weakB_imp_weakBond {L : ℕ} [NeZero L] {κ : ℝ} {l : ℕ}
    (hl : 1 ≤ l) (hL : l ≤ L) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 4)
    {v : T3 L} {Y : Finset (T3 L)} {ω : T3 L → Label (T3 L)} {a : Fin 3} {x : T3 L}
    (hw : WeakB κ l v Y ω a x) :
    weakBond l v κ ω Y a x := by
  rcases hw with ⟨hc, hx, hy, hY, hBx, hBy, ha⟩
  refine ⟨hc, hx, hy, hY, ?_, ?_, ha⟩
  · exact flip_card_bound l _ _ κ hl hκ0 hκ (card_fullCell l hl hL v x).1 hBx
  · exact flip_card_bound l _ _ κ hl hκ0 hκ (card_fullCell l hl hL v (x + ee a)).1 hBy

private lemma integral_le_of_nonneg_dom {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F G : Ω → ℝ)
    (hF : ∀ ω, 0 ≤ F ω) (hG : Integrable G μ) (hFG : ∀ ω, F ω ≤ G ω) :
    (∫ ω, F ω ∂μ) ≤ ∫ ω, G ω ∂μ := by
  by_cases hi : Integrable F μ
  · exact integral_mono hi hG hFG
  · rw [integral_undef hi]
    exact integral_nonneg fun ω => (hF ω).trans (hFG ω)

open Classical in
/-- Fixed-shift bound on `FixedShift.sumW κ l v G` for any valid hole family `G`, without averaging
or existential choice over the cell translation `v`. -/
theorem sumW_le_of_holeFamily {L : ℕ} [NeZero L] {l : ℕ} {κ : ℝ}
    (hl : 5 ≤ l) (hL : 16 * l ≤ L) (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 4)
    (v : T3 L) (G : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ)
    (hG : ∀ Y, IsHoleFamily Y (G Y)) :
    FixedShift.sumW κ l v G ≤
      2 * (∑ Y : Finset (T3 L), ∑ a : Fin 3, ∑ x : T3 L,
        if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
        else sqn (hopVec (G Y) a x)) +
      weakConst * ((κ ^ 2 + 1 / (l : ℝ) ^ 3) * (l : ℝ) *
          (∑ Y : Finset (T3 L), ∑ a : Fin 3, ∑ x : T3 L, sqn (hopVec (G Y) a x)) +
        (1 / (l : ℝ) ^ 6) * (∑ Y : Finset (T3 L), ∑ x : T3 L, sqn (G Y x))) := by
  have hwb_spec := (HubbardDoping.Body.weak_bond 3 (by decide)).choose_spec.2
  have hwb_pos : 0 < rawWeakBondConst := rawWeakBondConst_pos
  have hl1 : 1 ≤ l := by omega
  have hlL : l ≤ L := by omega
  have hκ1 : κ ≤ 1 := by linarith
  have hsqn_nn : ∀ (Ψ : Cfg (T3 L) → ℂ), 0 ≤ sqn Ψ :=
    fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpt : ∀ (Y : Finset (T3 L)) (a : Fin 3) (x : T3 L),
      (∫ ω, (if WeakB κ l v Y ω a x then
        ‖amplAt l v Y (G Y) ω (x + ee a) -
          bondPhase l v ω a x * amplAt l v Y (G Y) ω x‖ ^ 2 else 0)
        ∂allMeasure (T3 L) (T3 L)) ≤
      2 * (if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
        else sqn (hopVec (G Y) a x)) +
      rawWeakBondConst *
        ((κ ^ 2 + 1 / (l : ℝ) ^ 3) *
          ((if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
              else sitePairs l Y x (x + ee a) (G Y x)) / (l : ℝ) ^ 3 +
            (if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
              else nearPairs l Y x (G Y x)) / (l : ℝ) ^ 6) +
          sqn (G Y x) / (l : ℝ) ^ 6) := by
    intro Y a x
    obtain ⟨hwi, hwb⟩ := hwb_spec L l v κ Y (G Y) a x hl hL hκ0 hκ1 (hG Y)
    have hdom :
        (∫ ω, (if WeakB κ l v Y ω a x then
          ‖amplAt l v Y (G Y) ω (x + ee a) -
            bondPhase l v ω a x * amplAt l v Y (G Y) ω x‖ ^ 2 else 0)
          ∂allMeasure (T3 L) (T3 L)) ≤
        ∫ ω, (if weakBond l v κ ω Y a x then
          ‖amplAt l v Y (G Y) ω (x + Pi.single a 1) -
            bondPhase l v ω a x * amplAt l v Y (G Y) ω x‖ ^ 2 else 0)
          ∂allMeasure (T3 L) (T3 L) := by
      refine integral_le_of_nonneg_dom _ _ _
        (fun ω => by split_ifs <;> positivity) hwi (fun ω => ?_)
      by_cases hw : WeakB κ l v Y ω a x
      · have ho := weakB_imp_weakBond hl1 hlL hκ0.le hκ hw
        rw [ite_eq_left hw, ite_eq_left ho]
      · rw [ite_eq_right hw]
        split_ifs <;> positivity
    refine hdom.trans (hwb.trans ?_)
    change (if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
      else 2 * sqn (hopVec (G Y) a x) + rawWeakBondConst *
        ((κ ^ 2 + 1 / (l : ℝ) ^ 3) *
          (sitePairs l Y x (x + ee a) (G Y x) / (l : ℝ) ^ 3 +
            nearPairs l Y x (G Y x) / (l : ℝ) ^ 6) +
          sqn (G Y x) / (l : ℝ) ^ 6)) ≤ _
    by_cases hc : Body.cellIdx l v x = Body.cellIdx l v (x + ee a)
    · simp only [ite_eq_left hc, mul_zero, zero_div, add_zero, zero_add]
      have := hsqn_nn (G Y x)
      positivity
    · simp only [ite_eq_right hc]
      exact le_rfl
  have hY_bound : ∀ (Y : Finset (T3 L)),
      (∑ a : Fin 3, ∑ x : T3 L,
        ∫ ω, (if WeakB κ l v Y ω a x then
          ‖amplAt l v Y (G Y) ω (x + ee a) -
            bondPhase l v ω a x * amplAt l v Y (G Y) ω x‖ ^ 2 else 0)
          ∂allMeasure (T3 L) (T3 L)) ≤
      2 * (∑ a : Fin 3, ∑ x : T3 L,
        if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
        else sqn (hopVec (G Y) a x)) +
      weakConst * ((κ ^ 2 + 1 / (l : ℝ) ^ 3) * (l : ℝ) *
          (∑ a : Fin 3, ∑ x : T3 L, sqn (hopVec (G Y) a x)) +
        (1 / (l : ℝ) ^ 6) * (∑ x : T3 L, sqn (G Y x))) := by
    intro Y
    let KY : ℝ := ∑ c : Fin 3, ∑ z : T3 L, sqn (hopVec (G Y) c z)
    let HY : ℝ := ∑ x : T3 L, sqn (G Y x)
    have hKY0 : 0 ≤ KY := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hsqn_nn _
    have hHY0 : 0 ≤ HY := Finset.sum_nonneg fun _ _ => hsqn_nn _
    have hκl0 : 0 ≤ κ ^ 2 + 1 / (l : ℝ) ^ 3 := by positivity
    have ha_rem : ∀ a : Fin 3,
        (∑ x : T3 L,
          ((κ ^ 2 + 1 / (l : ℝ) ^ 3) *
            ((if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
                else sitePairs l Y x (x + ee a) (G Y x)) / (l : ℝ) ^ 3 +
              (if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
                else nearPairs l Y x (G Y x)) / (l : ℝ) ^ 6) +
            sqn (G Y x) / (l : ℝ) ^ 6)) ≤
        ((729 + 531441) * wallPairConst) * ((κ ^ 2 + 1 / (l : ℝ) ^ 3) * (l : ℝ) * KY) +
          (1 / (l : ℝ) ^ 6) * HY := by
      intro a
      have hs := wall_sitePairs_le hl hL v Y a (G Y)
      have hn := wall_nearPairs_le hl hL v Y a (G Y)
      have hlin :
          (∑ x : T3 L,
            ((κ ^ 2 + 1 / (l : ℝ) ^ 3) *
              ((if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
                  else sitePairs l Y x (x + ee a) (G Y x)) / (l : ℝ) ^ 3 +
                (if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
                  else nearPairs l Y x (G Y x)) / (l : ℝ) ^ 6) +
              sqn (G Y x) / (l : ℝ) ^ 6)) =
          (κ ^ 2 + 1 / (l : ℝ) ^ 3) *
            (((∑ x : T3 L,
                if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
                else sitePairs l Y x (x + ee a) (G Y x)) / (l : ℝ) ^ 3) +
              ((∑ x : T3 L,
                if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
                else nearPairs l Y x (G Y x)) / (l : ℝ) ^ 6)) +
            (1 / (l : ℝ) ^ 6) * HY := by
        dsimp [HY]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
        ring
      rw [hlin]
      have hsn :
          ((∑ x : T3 L,
              if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
              else sitePairs l Y x (x + ee a) (G Y x)) / (l : ℝ) ^ 3) +
            ((∑ x : T3 L,
              if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
              else nearPairs l Y x (G Y x)) / (l : ℝ) ^ 6) ≤
          ((729 + 531441) * wallPairConst) * (l : ℝ) * KY := by
        dsimp [KY]
        linarith
      have hm := mul_le_mul_of_nonneg_left hsn hκl0
      linarith
    calc
      (∑ a : Fin 3, ∑ x : T3 L,
        ∫ ω, (if WeakB κ l v Y ω a x then
          ‖amplAt l v Y (G Y) ω (x + ee a) -
            bondPhase l v ω a x * amplAt l v Y (G Y) ω x‖ ^ 2 else 0)
          ∂allMeasure (T3 L) (T3 L))
        ≤ ∑ a : Fin 3,
            (2 * (∑ x : T3 L,
              if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
              else sqn (hopVec (G Y) a x)) +
            rawWeakBondConst *
              (∑ x : T3 L,
                ((κ ^ 2 + 1 / (l : ℝ) ^ 3) *
                  ((if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
                      else sitePairs l Y x (x + ee a) (G Y x)) / (l : ℝ) ^ 3 +
                    (if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
                      else nearPairs l Y x (G Y x)) / (l : ℝ) ^ 6) +
                  sqn (G Y x) / (l : ℝ) ^ 6))) := by
          refine Finset.sum_le_sum fun a _ => ?_
          refine (Finset.sum_le_sum fun x _ => hpt Y a x).trans (le_of_eq ?_)
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 2 * (∑ a : Fin 3, ∑ x : T3 L,
            if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
            else sqn (hopVec (G Y) a x)) +
          rawWeakBondConst *
            ∑ _a : Fin 3,
              (((729 + 531441) * wallPairConst) * ((κ ^ 2 + 1 / (l : ℝ) ^ 3) * (l : ℝ) * KY) +
                (1 / (l : ℝ) ^ 6) * HY) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          exact add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ha_rem a) hwb_pos.le)
      _ = 2 * (∑ a : Fin 3, ∑ x : T3 L,
            if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
            else sqn (hopVec (G Y) a x)) +
          (rawWeakBondConst * (3 * (729 + 531441) * wallPairConst)) *
            ((κ ^ 2 + 1 / (l : ℝ) ^ 3) * (l : ℝ) * KY) +
          (rawWeakBondConst * 3) * ((1 / (l : ℝ) ^ 6) * HY) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ 2 * (∑ a : Fin 3, ∑ x : T3 L,
            if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
            else sqn (hopVec (G Y) a x)) +
          weakConst * ((κ ^ 2 + 1 / (l : ℝ) ^ 3) * (l : ℝ) * KY + (1 / (l : ℝ) ^ 6) * HY) := by
          have hm1 : rawWeakBondConst * (3 * (729 + 531441) * wallPairConst) ≤ weakConst :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) hwb_pos.le
          have hm2 : rawWeakBondConst * 3 ≤ weakConst :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) hwb_pos.le
          have hp1 : 0 ≤ (κ ^ 2 + 1 / (l : ℝ) ^ 3) * (l : ℝ) * KY := by positivity
          have hp2 : 0 ≤ (1 / (l : ℝ) ^ 6) * HY := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hm1 hp1, mul_le_mul_of_nonneg_right hm2 hp2]
  unfold FixedShift.sumW
  refine (Finset.sum_le_sum fun Y _ => hY_bound Y).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-! ### Exact energy identities for the cutoff-weighted hole family `FixedShift.family` -/

open Classical in
/-- Exact wall-hopping identity connecting `Outside.weightedWallKinetic` to the wall-restricted
hopping sum of `FixedShift.family g ϕ`. -/
theorem wall_kinetic_sum {L : ℕ} [NeZero L] (hL : 3 ≤ L) (l : ℕ) (v : Sites .d3 L)
    (R : ℝ) (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ) :
    Outside.weightedWallKinetic .d3 l v R ϕ g =
      R ^ 2 * ∑ Y : Region .d3 L, ∑ a : Fin Dim.d3.toNat, ∑ x : Sites .d3 L,
        if Body.cellIdx l v x = Body.cellIdx l v (x + Pi.single a 1) then 0
        else sqn (hopVec (FixedShift.family g ϕ Y) a x) := by
  let F (x y : Sites .d3 L) : ℝ :=
    if Body.cellIdx l v x ≠ Body.cellIdx l v y then
      Outside.weightedOrdCost (stdSign _) ϕ x y g
    else 0
  have hF : ∀ x y, 0 ≤ F x y := fun x y => by
    dsimp [F]
    split_ifs
    · exact le_rfl
    · exact Outside.weightedOrdCost_nonneg _ _ _ _ _
  have hfilt :
      (∑ e ∈ (bonds .d3 L Finset.univ).filter
          (fun e => Body.cellIdx l v e.1 ≠ Body.cellIdx l v e.2),
        Outside.weightedOrdCost (stdSign _) ϕ e.1 e.2 g) =
      ∑ e ∈ bonds .d3 L Finset.univ, F e.1 e.2 := by
    rw [Finset.sum_filter]
  unfold Outside.weightedWallKinetic
  rw [hfilt, FixedShift.sum_steps hL F hF]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Region .d3 L)))]
  refine congrArg (R ^ 2 * ·) (Finset.sum_congr rfl fun a _ => ?_)
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Region .d3 L)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hc : Body.cellIdx l v x = Body.cellIdx l v (x + Pi.single a 1)
  · have hc' : ¬ Body.cellIdx l v x ≠ Body.cellIdx l v (x + Pi.single a 1) := not_not.mpr hc
    have hc'' : ¬ Body.cellIdx l v (x + Pi.single a 1) ≠ Body.cellIdx l v x :=
      not_not.mpr hc.symm
    dsimp only [F]
    rw [ite_eq_right hc', ite_eq_right hc'', add_zero]
    simp only [ite_eq_left hc, Finset.sum_const_zero]
  · have hc'' : Body.cellIdx l v (x + Pi.single a 1) ≠ Body.cellIdx l v x := Ne.symm hc
    simp only [F, ite_eq_left hc, ite_eq_left hc'', ite_eq_right hc]
    exact (FixedShift.hop_cost hL g ϕ a x).symm

/-- Exact hole-mass identity connecting `Outside.weightedOccupation` to `FixedShift.family g ϕ`. -/
theorem family_hole_sum {L : ℕ} [NeZero L]
    (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ) :
    (∑ Y : Region .d3 L, ∑ x : Sites .d3 L, sqn (FixedShift.family g ϕ Y x)) =
      Outside.weightedOccupation ϕ g := by
  have hsq : ∀ (Y : Region .d3 L) (x : Sites .d3 L),
      sqn (FixedShift.family g ϕ Y x) =
        ϕ x ^ 2 * sqn (amp (stdSign _).sgn (holeVec g) Y x) := by
    intro Y x
    unfold FixedShift.family sqn
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [mul_pow]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  unfold Outside.weightedOccupation
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [sqn_amp (stdSign _)]
  rw [sum_insert_flip x (fun X => sqn (holeVec g X)), sum_sets g (fun X => x ∈ X)]
  unfold Outside.siteOccupation
  simp [holes]

/-! ### Quantitative weak-bond bounds for every shift `v` and the weighted family -/

/-- Quantitative fixed-shift bound on `R^2 * w * FixedShift.sumW κ l v (FixedShift.family g ϕ)`
in terms of `weightedKinetic`, the `l`-weighted wall kinetic `l * weightedWallKinetic`, and
`weightedOccupation`, valid for every shift `v` without translation averaging. -/
theorem weak_quantitative {L l : ℕ} [NeZero L] {R κ w : ℝ}
    (hl : 5 ≤ l) (hL : 16 * l ≤ L) (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 4) (hw : 0 ≤ w)
    (v : Sites .d3 L) (ϕ : Sites .d3 L → ℝ) (g : TJConf (Sites .d3 L) → ℂ) :
    let G := FixedShift.family g ϕ
    R ^ 2 * w * FixedShift.sumW κ l v G ≤
      (weakConst * (w * (l : ℝ)) * (κ ^ 2 + 1 / (l : ℝ) ^ 3)) *
        Outside.weightedKinetic .d3 R ϕ g +
      (2 * w / (l : ℝ)) *
        ((l : ℝ) * Outside.weightedWallKinetic .d3 l v R ϕ g) +
      (weakConst * w * R ^ 2 / (l : ℝ) ^ 6) *
        Outside.weightedOccupation ϕ g := by
  intro G
  have hL3 : 3 ≤ L := by omega
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  let S_kw : ℝ := ∑ Y : Finset (T3 L), ∑ a : Fin 3, ∑ x : T3 L,
    if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
    else sqn (hopVec (G Y) a x)
  let S_k : ℝ := ∑ Y : Finset (T3 L), ∑ a : Fin 3, ∑ x : T3 L, sqn (hopVec (G Y) a x)
  let S_h : ℝ := ∑ Y : Finset (T3 L), ∑ x : T3 L, sqn (G Y x)
  have hsumW : FixedShift.sumW κ l v G ≤
      2 * S_kw + weakConst * ((κ ^ 2 + 1 / (l : ℝ) ^ 3) * (l : ℝ) * S_k +
        (1 / (l : ℝ) ^ 6) * S_h) :=
    sumW_le_of_holeFamily hl hL hκ0 hκ v G (FixedShift.family_valid g ϕ)
  have hmul := mul_le_mul_of_nonneg_left hsumW (mul_nonneg (sq_nonneg R) hw)
  have hK : Outside.weightedKinetic .d3 R ϕ g = R ^ 2 * S_k :=
    FixedShift.kinetic_sum hL3 R g ϕ
  have hKw : Outside.weightedWallKinetic .d3 l v R ϕ g = R ^ 2 * S_kw :=
    wall_kinetic_sum hL3 l v R g ϕ
  have hH : S_h = Outside.weightedOccupation ϕ g :=
    family_hole_sum g ϕ
  refine hmul.trans (le_of_eq ?_)
  have h1 : R ^ 2 * w * (2 * S_kw) =
      (2 * w / (l : ℝ)) * ((l : ℝ) * Outside.weightedWallKinetic .d3 l v R ϕ g) := by
    rw [hKw]
    field_simp [hl_pos.ne']
  have h2 : R ^ 2 * w * (weakConst * ((κ ^ 2 + 1 / (l : ℝ) ^ 3) * (l : ℝ) * S_k)) =
      (weakConst * (w * (l : ℝ)) * (κ ^ 2 + 1 / (l : ℝ) ^ 3)) *
        Outside.weightedKinetic .d3 R ϕ g := by
    rw [hK]
    ring
  have h3 : R ^ 2 * w * (weakConst * ((1 / (l : ℝ) ^ 6) * S_h)) =
      (weakConst * w * R ^ 2 / (l : ℝ) ^ 6) * Outside.weightedOccupation ϕ g := by
    rw [hH]
    ring
  linarith

/-- Quantitative fixed-shift bound specialized to `w ≤ Cw / l` (in particular `w = Cw / l`),
displaying the true dependence on `κ` and `Cw`:
`weakConst * Cw * (κ² + l⁻³)` on `weightedKinetic`, `2 * Cw / l²` on `l * weightedWallKinetic`,
and `weakConst * Cw * R² / l⁷` on `weightedOccupation`. -/
theorem weak_quantitative_cw {L l : ℕ} [NeZero L] {R κ w Cw : ℝ}
    (hl : 5 ≤ l) (hL : 16 * l ≤ L) (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 4)
    (hw : 0 ≤ w) (hCw : w * (l : ℝ) ≤ Cw)
    (v : Sites .d3 L) (ϕ : Sites .d3 L → ℝ) (g : TJConf (Sites .d3 L) → ℂ) :
    let G := FixedShift.family g ϕ
    R ^ 2 * w * FixedShift.sumW κ l v G ≤
      (weakConst * Cw * (κ ^ 2 + 1 / (l : ℝ) ^ 3)) *
        Outside.weightedKinetic .d3 R ϕ g +
      (2 * Cw / (l : ℝ) ^ 2) *
        ((l : ℝ) * Outside.weightedWallKinetic .d3 l v R ϕ g) +
      (weakConst * Cw * R ^ 2 / (l : ℝ) ^ 7) *
        Outside.weightedOccupation ϕ g := by
  intro G
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hwc := weakConst_pos
  have hw_le : w ≤ Cw / (l : ℝ) := (le_div_iff₀ hl_pos).mpr hCw
  have hK0 := Outside.weightedKinetic_nonneg (d := .d3) R ϕ g
  have hKw0 : 0 ≤ (l : ℝ) * Outside.weightedWallKinetic .d3 l v R ϕ g :=
    mul_nonneg hl_pos.le (Outside.weightedWallKinetic_nonneg (d := .d3) l v R ϕ g)
  have hO0 := Outside.weightedOccupation_nonneg ϕ g
  refine (weak_quantitative hl hL hκ0 hκ hw v ϕ g).trans ?_
  have c1 :
      weakConst * (w * (l : ℝ)) * (κ ^ 2 + 1 / (l : ℝ) ^ 3) ≤
        weakConst * Cw * (κ ^ 2 + 1 / (l : ℝ) ^ 3) := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCw hwc.le) (by positivity)
  have c2 : 2 * w / (l : ℝ) ≤ 2 * Cw / (l : ℝ) ^ 2 := by
    calc
      2 * w / (l : ℝ) ≤ 2 * (Cw / (l : ℝ)) / (l : ℝ) := by gcongr
      _ = 2 * Cw / (l : ℝ) ^ 2 := by ring
  have c3 : weakConst * w * R ^ 2 / (l : ℝ) ^ 6 ≤ weakConst * Cw * R ^ 2 / (l : ℝ) ^ 7 := by
    calc
      weakConst * w * R ^ 2 / (l : ℝ) ^ 6
        ≤ weakConst * (Cw / (l : ℝ)) * R ^ 2 / (l : ℝ) ^ 6 := by gcongr
      _ = weakConst * Cw * R ^ 2 / (l : ℝ) ^ 7 := by ring
  exact add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right c1 hK0) (mul_le_mul_of_nonneg_right c2 hKw0))
    (mul_le_mul_of_nonneg_right c3 hO0)

/-! ### The first test of `WeakExchange.FixedShift.tests` in `FixedTests.lean` -/

/-- The first conjunct (weak-bond test) of `WeakExchange.FixedShift.tests` in `FixedTests.lean`. -/
abbrev FirstTest (L l : ℕ) [NeZero L] (R κ δ w r lip : ℝ) : Prop :=
  ∀ (v : Sites .d3 L) (ϕ : Sites .d3 L → ℝ), (∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (A : Region .d3 L), (∀ x, ϕ x ≠ 0 → x ∈ A) →
      (∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ lip) →
    ∀ (g : TJConf (Sites .d3 L) → ℂ),
    let G := FixedShift.family g ϕ
    let B := Outside.weightedKinetic .d3 R ϕ g +
      (l : ℝ) * Outside.weightedWallKinetic .d3 l v R ϕ g +
      occupation .d3 (thicken .d3 r A) g
    R ^ 2 * w * FixedShift.sumW κ l v G ≤ δ * B

/-- `FirstTest` is literally the first test extracted from `FixedShift.tests`. -/
lemma firstTest_of_tests {L l b : ℕ} [NeZero L] {R κ δ w β₁ r lip : ℝ}
    (h : FixedShift.tests L l b R κ δ w β₁ r lip) :
    FirstTest L l R κ δ w r lip :=
  fun v ϕ hϕ A hs hlip g => (h v ϕ hϕ A hs hlip g).1

/-- Combining `FirstTest` with the second and third tests yields `FixedShift.tests`. -/
lemma tests_of_firstTest {L l b : ℕ} [NeZero L] {R κ δ w β₁ r lip : ℝ}
    (h1 : FirstTest L l R κ δ w r lip)
    (h23 : ∀ (v : Sites .d3 L) (ϕ : Sites .d3 L → ℝ), (∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1) →
      ∀ (A : Region .d3 L), (∀ x, ϕ x ≠ 0 → x ∈ A) →
        (∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ lip) →
      ∀ (g : TJConf (Sites .d3 L) → ℂ),
      let G := FixedShift.family g ϕ
      let B := Outside.weightedKinetic .d3 R ϕ g +
        (l : ℝ) * Outside.weightedWallKinetic .d3 l v R ϕ g +
        occupation .d3 (thicken .d3 r A) g
      R ^ 2 * β₁ * FixedShift.sumM b κ l v G ≤ δ * B ∧
      R ^ 2 * alpha3 * (FixedShift.sumV κ l v G - (1 + δ) * FixedShift.sumG b l v G) ≤ δ * B) :
    FixedShift.tests L l b R κ δ w β₁ r lip :=
  fun v ϕ hϕ A hs hlip g => ⟨h1 v ϕ hϕ A hs hlip g, (h23 v ϕ hϕ A hs hlip g).1,
    (h23 v ϕ hϕ A hs hlip g).2⟩

/-- Explicit quantitative scale criterion implying `FirstTest L l R κ δ w r lip`. -/
theorem first_test_of_quantitative {L l : ℕ} [NeZero L] {R κ δ w Cw r lip : ℝ}
    (hl : 5 ≤ l) (hL : 16 * l ≤ L) (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 4)
    (hr : 0 ≤ r) (hw : 0 ≤ w) (hCw : w * (l : ℝ) ≤ Cw)
    (h1 : weakConst * Cw * (κ ^ 2 + 1 / (l : ℝ) ^ 3) ≤ δ)
    (h2 : 2 * Cw / (l : ℝ) ^ 2 ≤ δ)
    (h3 : weakConst * Cw * R ^ 2 / (l : ℝ) ^ 7 ≤ δ) :
    FirstTest L l R κ δ w r lip := by
  intro v ϕ hϕ A hs _hlip g
  have hq := weak_quantitative_cw (R := R) hl hL hκ0 hκ hw hCw v ϕ g
  have hφ : ∀ x, |ϕ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (hϕ x).1]
    exact (hϕ x).2
  have ho_le : Outside.weightedOccupation ϕ g ≤ occupation .d3 (thicken .d3 r A) g :=
    Outside.weightedOccupation_le_occupation_of_supp ϕ hφ (thicken .d3 r A)
      (fun x hx => Crude.self_subset_thicken hr A (hs x hx)) g
  have hK0 := Outside.weightedKinetic_nonneg (d := .d3) R ϕ g
  have hKw0 : 0 ≤ (l : ℝ) * Outside.weightedWallKinetic .d3 l v R ϕ g :=
    mul_nonneg (Nat.cast_nonneg l) (Outside.weightedWallKinetic_nonneg (d := .d3) l v R ϕ g)
  have hO0 := Outside.weightedOccupation_nonneg ϕ g
  have hCw0 : 0 ≤ Cw := (mul_nonneg hw (Nat.cast_nonneg l)).trans hCw
  have hwc := weakConst_pos
  have hc3_nn : 0 ≤ weakConst * Cw * R ^ 2 / (l : ℝ) ^ 7 := by positivity
  calc
    R ^ 2 * w * FixedShift.sumW κ l v (FixedShift.family g ϕ)
      ≤ (weakConst * Cw * (κ ^ 2 + 1 / (l : ℝ) ^ 3)) *
          Outside.weightedKinetic .d3 R ϕ g +
        (2 * Cw / (l : ℝ) ^ 2) *
          ((l : ℝ) * Outside.weightedWallKinetic .d3 l v R ϕ g) +
        (weakConst * Cw * R ^ 2 / (l : ℝ) ^ 7) *
          occupation .d3 (thicken .d3 r A) g :=
        hq.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ho_le hc3_nn))
    _ ≤ δ * Outside.weightedKinetic .d3 R ϕ g +
        δ * ((l : ℝ) * Outside.weightedWallKinetic .d3 l v R ϕ g) +
        δ * occupation .d3 (thicken .d3 r A) g :=
        add_le_add
          (add_le_add (mul_le_mul_of_nonneg_right h1 hK0) (mul_le_mul_of_nonneg_right h2 hKw0))
          (mul_le_mul_of_nonneg_right h3 (hO0.trans ho_le))
    _ = δ * (Outside.weightedKinetic .d3 R ϕ g +
          (l : ℝ) * Outside.weightedWallKinetic .d3 l v R ϕ g +
          occupation .d3 (thicken .d3 r A) g) := by ring

/-! ### Target scale `l = ⌈R^(9/20)⌉₊ = Exterior.side R` and `w = Cw / l` -/

/-- For `0 ≤ R`, `Exterior.side R` (`⌈(R^(1/20))^9⌉₊`) equals `⌈R^(9/20)⌉₊`. -/
lemma side_eq_ceil_rpow {R : ℝ} (hR : 0 ≤ R) :
    Exterior.side R = ⌈R ^ ((9 : ℝ) / 20)⌉₊ := by
  unfold Exterior.side Exterior.root
  rw [← Real.rpow_mul_natCast hR]
  norm_num

/-- At `l = ⌈R^(9/20)⌉₊` and `w = Cw / l`, for any fixed `δ > 0`, fixed `Cw ≥ 0`, and any fixed
small `κ ∈ (0, 1/4]` satisfying the sharp quantitative condition `weakConst * Cw * κ^2 < δ`, the
first test of `FixedShift.tests` holds for all sufficiently large `R`, all `q ≥ R`, and all
sufficiently large `L` depending on `R`. -/
theorem first_test_ceil_eventually {δ Cw κ : ℝ}
    (hδ : 0 < δ) (hCw : 0 ≤ Cw)
    (hκ0 : 0 < κ) (hκ4 : κ ≤ 1 / 4) (hκ_small : weakConst * Cw * κ ^ 2 < δ) :
    ∀ᶠ R : ℝ in atTop,
      let l : ℕ := ⌈R ^ ((9 : ℝ) / 20)⌉₊
      let w : ℝ := Cw / (l : ℝ)
      ∀ (q : ℕ), R ≤ (q : ℝ) →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
        ∀ (r lip : ℝ), 0 ≤ r →
          FirstTest L l R κ δ w r lip := by
  let η : ℝ := δ - weakConst * Cw * κ ^ 2
  have hη : 0 < η := sub_pos.mpr hκ_small
  have hwc := weakConst_pos
  have ht_grow : Tendsto Exterior.root atTop atTop := Exterior.root_grows
  have ht_ge5 : ∀ᶠ R : ℝ in atTop, (5 : ℝ) ≤ Exterior.root R :=
    ht_grow.eventually (eventually_ge_atTop (5 : ℝ))
  have ht_c1 : ∀ᶠ R : ℝ in atTop, weakConst * Cw / η ≤ Exterior.root R :=
    ht_grow.eventually (eventually_ge_atTop (weakConst * Cw / η))
  have ht_c2 : ∀ᶠ R : ℝ in atTop, 2 * Cw / δ ≤ Exterior.root R :=
    ht_grow.eventually (eventually_ge_atTop (2 * Cw / δ))
  have ht_c3 : ∀ᶠ R : ℝ in atTop, weakConst * Cw / δ ≤ Exterior.root R :=
    ht_grow.eventually (eventually_ge_atTop (weakConst * Cw / δ))
  filter_upwards [eventually_ge_atTop (1 : ℝ), ht_ge5, ht_c1, ht_c2, ht_c3] with R hR1 ht5 hc1 hc2 hc3
  intro l w q _hq
  have hR0 : 0 ≤ R := by linarith
  have hl_eq : l = Exterior.side R := (side_eq_ceil_rpow hR0).symm
  let t : ℝ := Exterior.root R
  have ht1 : 1 ≤ t := by dsimp [t]; linarith
  have ht0 : 0 < t := by linarith
  have hR_pow : t ^ 20 = R := Exterior.root_pow hR0
  have hl_lo_t9 : t ^ 9 ≤ (l : ℝ) := by
    rw [hl_eq]
    exact (Exterior.ceil_bounds ht1 9).1
  have ht_le_t9 : t ≤ t ^ 9 := by
    simpa using Exterior.power_drop ht1 (by decide : 1 ≤ 9)
  have ht_le_l : t ≤ (l : ℝ) := ht_le_t9.trans hl_lo_t9
  have hl5_real : (5 : ℝ) ≤ (l : ℝ) := ht5.trans ht_le_l
  have hl5 : 5 ≤ l := by exact_mod_cast hl5_real
  have hl_pos : (0 : ℝ) < (l : ℝ) := by linarith
  have hw0 : 0 ≤ w := by dsimp [w]; positivity
  have hwl : w * (l : ℝ) ≤ Cw := by
    dsimp [w]
    exact le_of_eq (div_mul_cancel₀ Cw hl_pos.ne')
  -- Scale bound 1: `weakConst * Cw * (κ^2 + 1 / l^3) ≤ δ`
  have h_inv_l : 1 / (l : ℝ) ^ 3 ≤ 1 / t := by
    have ht_le_l3 : t ≤ (l : ℝ) ^ 3 := by
      have h1 : (l : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
      have h2 : (l : ℝ) ^ 2 ≤ (l : ℝ) ^ 3 := by nlinarith
      exact ht_le_l.trans (h1.trans h2)
    exact one_div_le_one_div_of_le ht0 ht_le_l3
  have h_eta : weakConst * Cw * (1 / (l : ℝ) ^ 3) ≤ η := by
    calc
      weakConst * Cw * (1 / (l : ℝ) ^ 3) ≤ weakConst * Cw * (1 / t) :=
        mul_le_mul_of_nonneg_left h_inv_l (by positivity)
      _ = (weakConst * Cw) / t := by ring
      _ ≤ η := (div_le_iff₀ ht0).mpr (by
        have := (div_le_iff₀ hη).mp hc1
        nlinarith)
  have h_cond1 : weakConst * Cw * (κ ^ 2 + 1 / (l : ℝ) ^ 3) ≤ δ := by
    dsimp [η] at h_eta
    linarith
  -- Scale bound 2: `2 * Cw / l^2 ≤ δ`
  have h_cond2 : 2 * Cw / (l : ℝ) ^ 2 ≤ δ := by
    have ht_le_l2 : t ≤ (l : ℝ) ^ 2 := by
      have h1 : (l : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
      exact ht_le_l.trans h1
    calc
      2 * Cw / (l : ℝ) ^ 2 ≤ 2 * Cw / t :=
        div_le_div_of_nonneg_left (by positivity) ht0 ht_le_l2
      _ ≤ δ := (div_le_iff₀ ht0).mpr (by
        have := (div_le_iff₀ hδ).mp hc2
        nlinarith)
  -- Scale bound 3: `weakConst * Cw * R^2 / l^7 ≤ δ` (since `R^2 / l^7 ≤ t^40 / t^63 = t^(-23) ≤ 1 / t`)
  have h_cond3 : weakConst * Cw * R ^ 2 / (l : ℝ) ^ 7 ≤ δ := by
    have hl7 : (t ^ 9) ^ 7 ≤ (l : ℝ) ^ 7 := pow_le_pow_left₀ (by positivity) hl_lo_t9 7
    have ht41_le : R ^ 2 * t ≤ (l : ℝ) ^ 7 := by
      calc
        R ^ 2 * t = t ^ 41 := by rw [← hR_pow]; ring
        _ ≤ t ^ 63 := Exterior.power_drop ht1 (by decide : 41 ≤ 63)
        _ = (t ^ 9) ^ 7 := by ring
        _ ≤ (l : ℝ) ^ 7 := hl7
    have hR2_l7 : R ^ 2 / (l : ℝ) ^ 7 ≤ 1 / t := by
      rw [div_le_div_iff₀ (by positivity) ht0, one_mul]
      exact ht41_le
    calc
      weakConst * Cw * R ^ 2 / (l : ℝ) ^ 7 = (weakConst * Cw) * (R ^ 2 / (l : ℝ) ^ 7) := by ring
      _ ≤ (weakConst * Cw) * (1 / t) := mul_le_mul_of_nonneg_left hR2_l7 (by positivity)
      _ = (weakConst * Cw) / t := by ring
      _ ≤ δ := (div_le_iff₀ ht0).mpr (by
        have := (div_le_iff₀ hδ).mp hc3
        nlinarith)
  filter_upwards [eventually_ge_atTop (16 * l)] with L hL
  intro _ r lip hr
  exact first_test_of_quantitative hl5 hL hκ0 hκ4 hr hw0 hwl h_cond1 h_cond2 h_cond3

/-- Threshold version matching `Exterior.FixedEstimate` (`l = Exterior.side R`,
`r = loopLen 3 (2 * l)`, `lip = (1800 + 4) / q`): for any `δ > 0` and `Cw > 0`, there is an
explicit `κ₀ = min (1/4) √(δ / (2 * weakConst * Cw)) > 0` such that every `κ ∈ (0, κ₀]` satisfies
the first test of `FixedShift.tests` for all large `R`, all `q ≥ R`, and all large `L`. -/
theorem first_test_side_eventually (δ Cw : ℝ) (hδ : 0 < δ) (hCw : 0 < Cw) :
    let κ₀ : ℝ := min (1 / 4) (Real.sqrt (δ / (2 * weakConst * Cw)))
    0 < κ₀ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ᶠ R : ℝ in atTop,
        let l : ℕ := Exterior.side R
        let w : ℝ := Cw / (l : ℝ)
        ∀ (q : ℕ), R ≤ (q : ℝ) →
        ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
          FirstTest L l R κ δ w (loopLen 3 (2 * l) : ℝ) ((1800 + 4) / (q : ℝ)) := by
  intro κ₀
  have hwc := weakConst_pos
  have hκ₀_pos : 0 < κ₀ := by
    dsimp [κ₀]
    refine lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  refine ⟨hκ₀_pos, fun κ hκ0 hκ_le => ?_⟩
  have hκ4 : κ ≤ 1 / 4 := hκ_le.trans (min_le_left _ _)
  have hκ_sq : κ ^ 2 ≤ δ / (2 * weakConst * Cw) := by
    have hle_sqrt : κ ≤ Real.sqrt (δ / (2 * weakConst * Cw)) := hκ_le.trans (min_le_right _ _)
    calc
      κ ^ 2 ≤ (Real.sqrt (δ / (2 * weakConst * Cw))) ^ 2 :=
        pow_le_pow_left₀ hκ0.le hle_sqrt 2
      _ = δ / (2 * weakConst * Cw) := Real.sq_sqrt (by positivity)
  have hκ_small : weakConst * Cw * κ ^ 2 < δ := by
    have h1 := mul_le_mul_of_nonneg_left hκ_sq (show 0 ≤ weakConst * Cw by positivity)
    have h2 : (weakConst * Cw) * (δ / (2 * weakConst * Cw)) = δ / 2 := by
      field_simp [hwc.ne', hCw.ne']
    linarith
  filter_upwards [eventually_ge_atTop (0 : ℝ),
      first_test_ceil_eventually hδ hCw.le hκ0 hκ4 hκ_small] with R hR0 hceil
  intro l w q hq
  have hl_eq : Exterior.side R = ⌈R ^ ((9 : ℝ) / 20)⌉₊ := side_eq_ceil_rpow hR0
  filter_upwards [hceil q hq] with L hL
  intro _
  dsimp only [l, w]
  rw [hl_eq]
  exact hL (loopLen 3 (2 * ⌈R ^ ((9 : ℝ) / 20)⌉₊) : ℝ) ((1800 + 4) / (q : ℝ)) (Nat.cast_nonneg _)

/-- Unfolded verbatim form of the first test of `WeakExchange.FixedShift.tests` in
`FixedTests.lean` at `l = ⌈R^(9/20)⌉₊` and `w = Cw / l`, for every shift `v`, cutoff `ϕ`, and wave
`g`, for all sufficiently large `R`, all `q ≥ R`, and all sufficiently large `L` depending on `R`. -/
theorem first_test_raw_eventually {δ Cw κ : ℝ}
    (hδ : 0 < δ) (hCw : 0 ≤ Cw)
    (hκ0 : 0 < κ) (hκ4 : κ ≤ 1 / 4) (hκ_small : weakConst * Cw * κ ^ 2 < δ) :
    ∀ᶠ R : ℝ in atTop,
      let l : ℕ := ⌈R ^ ((9 : ℝ) / 20)⌉₊
      let w : ℝ := Cw / (l : ℝ)
      ∀ (q : ℕ), R ≤ (q : ℝ) →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
        ∀ (r lip : ℝ), 0 ≤ r →
          ∀ (v : Sites .d3 L) (ϕ : Sites .d3 L → ℝ), (∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1) →
            ∀ (A : Region .d3 L), (∀ x, ϕ x ≠ 0 → x ∈ A) →
              (∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ lip) →
            ∀ (g : TJConf (Sites .d3 L) → ℂ),
            let G := FixedShift.family g ϕ
            let B := Outside.weightedKinetic .d3 R ϕ g +
              (l : ℝ) * Outside.weightedWallKinetic .d3 l v R ϕ g +
              occupation .d3 (thicken .d3 r A) g
            R ^ 2 * w * FixedShift.sumW κ l v G ≤ δ * B :=
  first_test_ceil_eventually hδ hCw hκ0 hκ4 hκ_small

end WeakExchange.FixedWeak
