-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from HubbardPlane to rectangular partitions with arbitrary interval lengths.
module

public import SquareTJ.Large31OneHole
public import SquareTJ.Large31NoiseDefs
public import HubbardDoping.Body.Reduce
public import SquareTJ.Large31NoiseBond
import all HubbardDoping.Body.Bonds
import all HubbardDoping.Body.Reduce


/-! # Lemma D.1: the size of the uncertainty and its change along bonds -/

@[expose] public section

noncomputable section

namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond

variable [Mesh]

open MeasureTheory

/-- The name `I` belongs to a cell. -/
def ValidIdx {L : ℕ} (l : ℕ) (I : T2 L) : Prop := ∀ j, (I j).val < num l L

/-- The cell `I` contains no hole of `Y`, and at most `l² / 8` of its sites are flipped. -/
def Calm {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (I : T2 L) : Prop :=
  (∀ z ∈ Y, cellIdx l v z ≠ I) ∧ 8 * (ω I).2.card ≤ l ^ 2

theorem measurable_calm {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (I : T2 L) :
    MeasurableSet {ω : T2 L → Label (T2 L) | Calm l v Y ω I} := by
  unfold Calm
  exact (measurable_const_condition _).inter (measurable_label_set I fun B => 8 * B.card ≤ l ^ 2)

omit [Mesh] in
open Classical in
/-- **Lemma D.1 (a).** The uncertainty has the weight `C l⁻²`. -/
theorem noise_size : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (I x : T2 L), 5 ≤ l → 4 * l ≤ L → ValidIdx l I → IsHoleFamily Y g →
    Integrable (fun ω => if Calm l v Y ω I then ‖nAmp l v Y g ω I x‖ ^ 2 else 0) (allMeasure _ _) ∧
    ∫ ω, (if Calm l v Y ω I then ‖nAmp l v Y g ω I x‖ ^ 2 else 0) ∂allMeasure _ _ ≤ C / (l : ℝ) ^ 2 * sqn (g x) := by
  refine ⟨4, by norm_num, ?_⟩
  intro _ L _ l v Y g I x hl hL hI hg
  exact noise_restricted l hl hL v Y x I hI (g x) (hg.2 x) (fun ω => Calm l v Y ω I) (measurable_calm l v Y I) fun ω h => h

omit [Mesh] in
open Classical in
/-- **Lemma D.1 (b)** for the free bonds: the change of `N_D` on a bond inside of a cell (`D` or another one). -/
theorem noise_free : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (I x : T2 L) (a : Fin 2), 5 ≤ l → 4 * l ≤ L → ValidIdx l I → IsHoleFamily Y g →
    Integrable (fun ω => if Calm l v Y ω I ∧ freeBond l v ω a x then
      ‖nAmp l v Y g ω I (x + ee a) - nAmp l v Y g ω I x‖ ^ 2 else 0) (allMeasure _ _) ∧
    ∫ ω, (if Calm l v Y ω I ∧ freeBond l v ω a x then ‖nAmp l v Y g ω I (x + ee a) - nAmp l v Y g ω I x‖ ^ 2 else 0)
      ∂allMeasure _ _ ≤ C / (l : ℝ) ^ 2 * sqn (hopVec g a x) := by
  refine ⟨4, by norm_num, ?_⟩
  intro _ L _ l v Y g I x a hl hL hI hg
  have hh := HubbardDoping.Body.sqn_nonneg_aux (hopVec g a x)
  by_cases hc : cellIdx l v x = cellIdx l v (x + ee a)
  · exact noise_long l hl hL v Y g hg I x (x + ee a) hI hc (fun ω => Calm l v Y ω I ∧ freeBond l v ω a x)
      ((measurable_calm l v Y I).inter (measurable_freeBond l v a x)) fun ω h => ⟨h.1, h.2.2⟩
  · have hnot : ∀ ω, ¬(Calm l v Y ω I ∧ freeBond l v ω a x) := fun ω h => hc h.2.1
    simp only [hnot, ite_false, integral_zero]
    exact ⟨integrable_zero _ _ _, by positivity⟩

omit [Mesh] in
open Classical in
/-- **Lemma D.1 (c)**, summed over all positions and over the translations `v` of the cells, equation (D.2). A bond is a wall bond for a
fraction of at most `C / l` of the translations. `I` is one of the two cells at the bond. -/
theorem noise_weak (hloop : LoopG) : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (κ : ℝ)
    (sg : T2 L → T2 L → ℝ) (f : Fam L), 5 ≤ l → C * l ≤ L → 0 < κ → κ ≤ 1 / 8 → (∀ Y, IsHoleFamily Y (f Y)) →
    (∀ v Y a x (e : Bool), Integrable (fun ω => if WeakB κ l v Y ω a x then
      ‖nAmp l v Y (f Y) ω (cellIdx l v (if e then x + ee a else x)) (x + ee a) -
        bondPhase l v ω a x * nAmp l v Y (f Y) ω (cellIdx l v (if e then x + ee a else x)) x‖ ^ 2 else 0) (allMeasure _ _)) ∧
    ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ a, ∑ x, ∑ e : Bool, ∫ ω, (if WeakB κ l v Y ω a x then
      ‖nAmp l v Y (f Y) ω (cellIdx l v (if e then x + ee a else x)) (x + ee a) -
        bondPhase l v ω a x * nAmp l v Y (f Y) ω (cellIdx l v (if e then x + ee a else x)) x‖ ^ 2 else 0) ∂allMeasure _ _ ≤
      (L : ℝ) ^ 2 * (C * (kinG f / l + holeG f / (l : ℝ) ^ 5)) := by
  obtain ⟨D, hD, hred⟩ := loop_pair_sumsG hloop
  refine ⟨160000 * (2 + 3 * D) + 16 + D, by positivity, ?_⟩
  intro _ L _ l κ sg f hl hL hκ hκ1 hf
  have hlr : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  have hL16 : 16 * l ≤ L := by
    have : (16 : ℝ) * l ≤ L := by nlinarith
    exact_mod_cast this
  have hLD : D * l ≤ L := by nlinarith
  have hg : ∀ Y, IsHoleFamily Y (f Y) := hf
  have hb := fun v Y a x e => noise_bond l hl hL16 v κ hκ hκ1 Y (f Y) (hg Y) a x e
  refine ⟨fun v Y a x e => (hb v Y a x e).1, ?_⟩
  obtain ⟨h1, -, h3⟩ := hred L l sg f hl hLD hf
  have hk := kinG_nonneg f
  have hh := holeG_nonneg f
  let T : Finset (T2 L) → Fin 2 → T2 L → ℝ := fun Y a x =>
    80000 * (sqn (hopVec (f Y) a x) / (l : ℝ) ^ 2 +
      (sitePairs l Y x (x + ee a) (f Y x) + sqn (f Y x)) / (l : ℝ) ^ 4 +
        nearPairs l Y x (f Y x) / (l : ℝ) ^ 6)
  have hT0 : ∀ Y a x, 0 ≤ T Y a x := fun Y a x => by
    have a1 := sitePairs_nonneg_aux l Y x (x + ee a) (f Y x)
    have a2 := nearPairs_nonneg_aux l Y x (f Y x)
    have a3 := HubbardDoping.Body.sqn_nonneg_aux (f Y x)
    have a4 := HubbardDoping.Body.sqn_nonneg_aux (hopVec (f Y) a x)
    positivity
  have hTs : ∑ Y : Finset (T2 L), ∑ a, ∑ x, T Y a x ≤ 80000 * ((1 + 3 * D) * kinG f + 2 * (holeG f / (l : ℝ) ^ 4)) := by
    have e : ∑ Y : Finset (T2 L), ∑ a, ∑ x, T Y a x = 80000 * (kinG f / (l : ℝ) ^ 2 +
        (∑ Y : Finset (T2 L), ∑ a, ∑ x, sitePairs l Y x (x + ee a) (f Y x) + 2 * holeG f) / (l : ℝ) ^ 4 +
          2 * (∑ Y : Finset (T2 L), ∑ x, nearPairs l Y x (f Y x)) / (l : ℝ) ^ 6) := by
      simp only [T, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, kinG, holeG]
      push_cast
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have b1 : kinG f / (l : ℝ) ^ 2 ≤ kinG f := div_le_self hk (by nlinarith)
    have b2 : (∑ Y : Finset (T2 L), ∑ a, ∑ x, sitePairs l Y x (x + ee a) (f Y x) + 2 * holeG f) / (l : ℝ) ^ 4 ≤
        D * kinG f + 2 * (holeG f / (l : ℝ) ^ 4) := by
      rw [div_le_iff₀ (by positivity)]
      refine (add_le_add h1 le_rfl).trans (le_of_eq ?_)
      field_simp
    have b3 : 2 * (∑ Y : Finset (T2 L), ∑ x, nearPairs l Y x (f Y x)) / (l : ℝ) ^ 6 ≤ 2 * D * kinG f := by
      rw [div_le_iff₀ (by positivity)]
      refine (mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 2)).trans (le_of_eq ?_)
      ring
    linarith
  -- a bond is a wall bond for a fraction `1 / l` of the translations
  have hv : ∀ Y a x, ∑ v : T2 L, (if cellIdx l v x = cellIdx l v (x + ee a) then 0 else T Y a x) ≤
      (L : ℝ) ^ 2 / l * T Y a x := by
    intro Y a x
    have e : ∑ v : T2 L, (if cellIdx l v x = cellIdx l v (x + ee a) then 0 else T Y a x) =
        ((Finset.univ.filter fun v : T2 L => cellIdx l v x ≠ cellIdx l v (x + Pi.single a 1)).card : ℝ) * T Y a x := by
      rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h : cellIdx l v x = cellIdx l v (x + ee a)
      · rw [ite_eq_left h, ite_eq_right (not_not.2 h)]
      · rw [ite_eq_right h, ite_eq_left h]
    rw [e]
    exact mul_le_mul_of_nonneg_right (wall_fraction l (by omega) (by omega) x a) (hT0 Y a x)
  calc _ ≤ ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ a, ∑ x, 2 * (if cellIdx l v x = cellIdx l v (x + ee a) then 0 else T Y a x) := by
        refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x _ => ?_
        refine (Finset.sum_le_sum fun e _ => (hb v Y a x e).2).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
        push_cast
        rfl
    _ = ∑ Y : Finset (T2 L), ∑ a, ∑ x, 2 * ∑ v : T2 L, (if cellIdx l v x = cellIdx l v (x + ee a) then 0 else T Y a x) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ Y : Finset (T2 L), ∑ a, ∑ x, 2 * ((L : ℝ) ^ 2 / l * T Y a x) :=
        Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hv Y a x) (by norm_num)
    _ = 2 * ((L : ℝ) ^ 2 / l) * ∑ Y : Finset (T2 L), ∑ a, ∑ x, T Y a x := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
        ring
    _ ≤ 2 * ((L : ℝ) ^ 2 / l) * (80000 * ((1 + 3 * D) * kinG f + 2 * (holeG f / (l : ℝ) ^ 4))) :=
        mul_le_mul_of_nonneg_left hTs (by positivity)
    _ = (L : ℝ) ^ 2 * (160000 * ((1 + 3 * D) * (kinG f / l) + 2 * (holeG f / (l : ℝ) ^ 5))) := by
        field_simp
        ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have c1 : 0 ≤ kinG f / l := by positivity
        have c2 : 0 ≤ holeG f / (l : ℝ) ^ 5 := by positivity
        have c3 := mul_nonneg hD.le c1
        have c4 := mul_nonneg hD.le c2
        nlinarith

end SquareTJ.Large31
