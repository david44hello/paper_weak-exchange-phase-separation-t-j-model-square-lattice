-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from HubbardPlane to rectangular partitions with arbitrary interval lengths.
module

public import SquareTJ.Large31OneHole
public import HubbardPlane.Jump.Transport
public import SquareTJ.Large31JumpLabelHop
public import SquareTJ.Large31JumpDefs


/-! # The integrals of the error terms -/

@[expose] public section

noncomputable section

namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex HubbardTexture
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond

variable [Mesh]

open MeasureTheory

section Aux

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
omit [NeZero L] in
lemma flipped_addFlip_of_ne (l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L)) {y z : T2 L} (h : z ≠ y) :
    Flipped l v (addFlip l v ω y) z ↔ Flipped l v ω z := by
  unfold Flipped addFlip
  by_cases hc : cellIdx l v z = cellIdx l v y
  · rw [hc, Function.update_self]
    simp [h]
  · rw [Function.update_of_ne hc]

open Classical in
/-- The sum over the labels without the flipped site `y`, for a function of the label with this site. -/
lemma shift_le (l : ℕ) (v y : T2 L) (φ : (T2 L → Label (T2 L)) → ℝ) (h0 : ∀ ω, 0 ≤ φ ω)
    (hφ : Integrable φ (allMeasure _ _)) :
    Integrable (fun ω => if ¬Flipped l v ω y then φ (addFlip l v ω y) else 0) (allMeasure _ _) ∧
    ∫ ω, (if ¬Flipped l v ω y then φ (addFlip l v ω y) else 0) ∂allMeasure _ _ ≤ ∫ ω, φ ω ∂allMeasure _ _ := by
  have hm : MeasurableSet {ω : T2 L → Label (T2 L) | Flipped l v ω y} :=
    measurable_flips fun B => y ∈ B (cellIdx l v y)
  have hi : Integrable (fun ω => if Flipped l v ω y then φ ω else 0) (allMeasure _ _) := hφ.indicator hm
  obtain ⟨h1, h2⟩ := label_shift l v y φ h0 hi
  refine ⟨h1, h2.le.trans (integral_mono hi hφ fun ω => ?_)⟩
  simp only
  split_ifs
  · exact le_rfl
  · exact h0 ω

/-- The integer vectors with entries of absolute value at most `ρ`. -/
def offBox (ρ : ℕ) : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(ρ : ℤ)) ρ

lemma mem_offBox {ρ : ℕ} {u : Fin 2 → ℤ} : u ∈ offBox ρ ↔ ∀ j, |u j| ≤ ρ := by
  simp [offBox, abs_le]

lemma card_offBox (ρ : ℕ) : (offBox ρ).card = (2 * ρ + 1) ^ 2 := by
  rw [offBox, Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

open Classical in
/-- A sum over all sites near `x` is at most the sum over all offsets. -/
lemma sum_near_le (ρ : ℕ) (x : T2 L) (F : T2 L → ℝ) (hF : ∀ y, 0 ≤ F y) :
    ∑ y, (if Near ρ x y then F y else 0) ≤ ∑ u ∈ offBox ρ, F (x + tor2 u) := by
  calc ∑ y, (if Near ρ x y then F y else 0) ≤ ∑ y, ∑ u ∈ offBox ρ, (if x + tor2 u = y then F y else 0) := by
        refine Finset.sum_le_sum fun y _ => ?_
        have h0 : ∀ u ∈ offBox ρ, 0 ≤ (if x + tor2 u = y then F y else 0) := by
          intro u _
          split_ifs
          · exact hF y
          · exact le_rfl
        split_ifs with h
        · obtain ⟨u, hu, rfl⟩ := h
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum h0 (mem_offBox.mpr hu))
          exact (ite_eq_left rfl).symm
        · exact Finset.sum_nonneg h0
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_ite_eq]
        simp

end Aux

open Classical in
/-- **Corollary E.3 (a)** for fixed positions of the other holes. -/
lemma integral_errPair_le {L : ℕ} [NeZero L] (ρ l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (hg : IsHoleFamily Y g) :
    Integrable (fun ω => errPair ρ l v Y g ω) (allMeasure _ _) ∧
    ∫ ω, errPair ρ l v Y g ω ∂allMeasure _ _ ≤ ∑ u ∈ offBox ρ, ∑ x, sqn (HubbardPlane.longHop g x (x + tor2 u)) := by
  have each : ∀ x x' : T2 L,
      Integrable (fun ω => if cellIdx l v x = cellIdx l v x' ∧ Near ρ x x' ∧ ¬Flipped l v ω x ∧ ¬Flipped l v ω x' then
        ‖amplAt l v Y g ω x' - amplAt l v Y g ω x‖ ^ 2 else 0) (allMeasure _ _) ∧
      ∫ ω, (if cellIdx l v x = cellIdx l v x' ∧ Near ρ x x' ∧ ¬Flipped l v ω x ∧ ¬Flipped l v ω x' then
        ‖amplAt l v Y g ω x' - amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _ ≤
        if Near ρ x x' then sqn (HubbardPlane.longHop g x x') else 0 := by
    intro x x'
    by_cases hc : cellIdx l v x = cellIdx l v x'
    · by_cases hn : Near ρ x x'
      · simp only [hc, hn, true_and, ite_true]
        exact label_long_hop l v Y g hg x x' hc
      · simp [hn]
    · simp only [hc, false_and, ite_false, integral_zero]
      refine ⟨integrable_zero _ _ _, ?_⟩
      split_ifs
      · exact walk_sqn_nonneg _
      · exact le_rfl
  have hi : ∀ x ∈ (Finset.univ : Finset (T2 L)), Integrable (fun ω => ∑ x', if cellIdx l v x = cellIdx l v x' ∧
      Near ρ x x' ∧ ¬Flipped l v ω x ∧ ¬Flipped l v ω x' then ‖amplAt l v Y g ω x' - amplAt l v Y g ω x‖ ^ 2 else 0)
      (allMeasure _ _) := fun x _ => integrable_finsetSum _ fun x' _ => (each x x').1
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  unfold errPair
  rw [integral_finsetSum _ hi, Finset.sum_comm (s := offBox ρ)]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [integral_finsetSum _ fun x' _ => (each x x').1]
  exact (Finset.sum_le_sum fun x' _ => (each x x').2).trans
    (sum_near_le ρ x (fun x' => sqn (HubbardPlane.longHop g x x')) fun _ => walk_sqn_nonneg _)

omit [Mesh] in
/-- **Corollary E.3 (a)**, for pairs of sites with distance at most `ρ`. -/
theorem pair_sum (hloop : LoopG) : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l ρ : ℕ) (v : T2 L)
    (sg : T2 L → T2 L → ℝ) (f : Fam L), 1 ≤ ρ → C * ρ ≤ L → (∀ Y, IsHoleFamily Y (f Y)) →
    (∀ Y, Integrable (fun ω => errPair ρ l v Y (f Y) ω) (allMeasure _ _)) ∧
    ∑ Y : Finset (T2 L), ∫ ω, errPair ρ l v Y (f Y) ω ∂allMeasure _ _ ≤ C * (ρ : ℝ) ^ 4 * kinG f := by
  obtain ⟨C, hC, H⟩ := long_hopG hloop
  refine ⟨9 * C, by positivity, ?_⟩
  intro _ L _ l ρ v sg f hρ hL hf
  have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hK := kinG_nonneg f
  have h := fun Y => integral_errPair_le ρ l v Y (f Y) (hf Y)
  refine ⟨fun Y => (h Y).1, ?_⟩
  calc _ ≤ ∑ Y : Finset (T2 L), ∑ u ∈ offBox ρ, ∑ x, sqn (HubbardPlane.longHop (f Y) x (x + tor2 u)) :=
        Finset.sum_le_sum fun Y _ => (h Y).2
    _ = ∑ u ∈ offBox ρ, ∑ Y : Finset (T2 L), ∑ x, sqn (HubbardPlane.longHop (f Y) x (x + tor2 u)) := Finset.sum_comm
    _ ≤ ∑ u ∈ offBox ρ, C * (ρ : ℝ) ^ 2 * kinG f :=
        Finset.sum_le_sum fun u hu => H L ρ sg f u hρ (by nlinarith) hf (mem_offBox.mp hu)
    _ = (2 * (ρ : ℝ) + 1) ^ 2 * (C * (ρ : ℝ) ^ 2 * kinG f) := by
        rw [Finset.sum_const, card_offBox, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ (3 * (ρ : ℝ)) ^ 2 * (C * (ρ : ℝ) ^ 2 * kinG f) := by
        gcongr
        linarith
    _ = _ := by ring

open Classical in
/-- The dipoles for fixed positions of the other holes. -/
lemma integral_errDip_le {L : ℕ} [NeZero L] (hL : 2 ≤ L) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (hg : IsHoleFamily Y g) :
    Integrable (fun ω => errDip l v Y g a ω) (allMeasure _ _) ∧
    ∫ ω, errDip l v Y g a ω ∂allMeasure _ _ ≤ ∑ x, sqn (HubbardPlane.longHop g x (x + tor2 (Pi.single a 2))) := by
  have : Fact (1 < L) := ⟨by omega⟩
  have hee : (HubbardPlane.ee a : T2 L) ≠ 0 := by
    intro h
    have := congrFun h a
    simp at this
  have each : ∀ s : T2 L,
      Integrable (fun ω => if ¬Flipped l v ω s ∧ cellIdx l v (s + HubbardPlane.ee a) = cellIdx l v s ∧
        cellIdx l v (s - HubbardPlane.ee a) = cellIdx l v s ∧ ¬Flipped l v ω (s + HubbardPlane.ee a) ∧ ¬Flipped l v ω (s - HubbardPlane.ee a) then
        ‖dipM l v Y g ω a s‖ ^ 2 else 0) (allMeasure _ _) ∧
      ∫ ω, (if ¬Flipped l v ω s ∧ cellIdx l v (s + HubbardPlane.ee a) = cellIdx l v s ∧
        cellIdx l v (s - HubbardPlane.ee a) = cellIdx l v s ∧ ¬Flipped l v ω (s + HubbardPlane.ee a) ∧ ¬Flipped l v ω (s - HubbardPlane.ee a) then
        ‖dipM l v Y g ω a s‖ ^ 2 else 0) ∂allMeasure _ _ ≤ sqn (HubbardPlane.longHop g (s - HubbardPlane.ee a) (s + HubbardPlane.ee a)) := by
    intro s
    by_cases hc : cellIdx l v (s + HubbardPlane.ee a) = cellIdx l v s ∧ cellIdx l v (s - HubbardPlane.ee a) = cellIdx l v s
    · obtain ⟨h1, h2⟩ := label_long_hop l v Y g hg (s - HubbardPlane.ee a) (s + HubbardPlane.ee a) (hc.2.trans hc.1.symm)
      obtain ⟨h3, h4⟩ := shift_le l v s (fun ω => if ¬Flipped l v ω (s - HubbardPlane.ee a) ∧ ¬Flipped l v ω (s + HubbardPlane.ee a) then
        ‖amplAt l v Y g ω (s + HubbardPlane.ee a) - amplAt l v Y g ω (s - HubbardPlane.ee a)‖ ^ 2 else 0)
        (fun ω => by split_ifs <;> positivity) h1
      have e1 : s - HubbardPlane.ee a ≠ s := by simp
      have e2 : s + HubbardPlane.ee a ≠ s := by simp
      have heq : (fun ω => if ¬Flipped l v ω s ∧ cellIdx l v (s + HubbardPlane.ee a) = cellIdx l v s ∧
          cellIdx l v (s - HubbardPlane.ee a) = cellIdx l v s ∧ ¬Flipped l v ω (s + HubbardPlane.ee a) ∧ ¬Flipped l v ω (s - HubbardPlane.ee a) then
          ‖dipM l v Y g ω a s‖ ^ 2 else 0) = fun ω => if ¬Flipped l v ω s then
            (if ¬Flipped l v (addFlip l v ω s) (s - HubbardPlane.ee a) ∧ ¬Flipped l v (addFlip l v ω s) (s + HubbardPlane.ee a) then
              ‖amplAt l v Y g (addFlip l v ω s) (s + HubbardPlane.ee a) - amplAt l v Y g (addFlip l v ω s) (s - HubbardPlane.ee a)‖ ^ 2 else 0)
            else 0 := by
        funext ω
        simp only [flipped_addFlip_of_ne l v ω e1, flipped_addFlip_of_ne l v ω e2, hc.1, hc.2, true_and, dipM]
        by_cases q1 : Flipped l v ω s <;> by_cases q2 : Flipped l v ω (s + HubbardPlane.ee a) <;>
          by_cases q3 : Flipped l v ω (s - HubbardPlane.ee a) <;> simp [q1, q2, q3]
      rw [heq]
      exact ⟨h3, h4.trans h2⟩
    · have heq : (fun ω => if ¬Flipped l v ω s ∧ cellIdx l v (s + HubbardPlane.ee a) = cellIdx l v s ∧
          cellIdx l v (s - HubbardPlane.ee a) = cellIdx l v s ∧ ¬Flipped l v ω (s + HubbardPlane.ee a) ∧ ¬Flipped l v ω (s - HubbardPlane.ee a) then
          ‖dipM l v Y g ω a s‖ ^ 2 else 0) = fun _ => 0 := by
        funext ω
        exact ite_eq_right fun h => hc ⟨h.2.1, h.2.2.1⟩
      rw [heq]
      exact ⟨integrable_zero _ _ _, by rw [integral_zero]; exact walk_sqn_nonneg _⟩
  refine ⟨integrable_finsetSum _ fun s _ => (each s).1, ?_⟩
  unfold errDip
  rw [integral_finsetSum _ fun s _ => (each s).1]
  refine (Finset.sum_le_sum fun s _ => (each s).2).trans (le_of_eq ?_)
  rw [← Equiv.sum_comp (Equiv.addRight (HubbardPlane.ee a : T2 L))]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : x + HubbardPlane.ee a + HubbardPlane.ee a = x + tor2 (Pi.single a 2) := by
    rw [tor2_single, add_assoc, ← Pi.single_add]
    norm_num
  simp only [Equiv.coe_addRight, add_sub_cancel_right, e]

omit [Mesh] in
/-- The dipoles. -/
theorem dip_sum (hloop : LoopG) : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (v : T2 L)
    (sg : T2 L → T2 L → ℝ) (f : Fam L) (a : Fin 2), C ≤ L → (∀ Y, IsHoleFamily Y (f Y)) →
    (∀ Y, Integrable (fun ω => errDip l v Y (f Y) a ω) (allMeasure _ _)) ∧
    ∑ Y : Finset (T2 L), ∫ ω, errDip l v Y (f Y) a ω ∂allMeasure _ _ ≤ C * kinG f := by
  obtain ⟨C, hC, H⟩ := long_hopG hloop
  refine ⟨4 * C + 4, by positivity, ?_⟩
  intro _ L _ l v sg f a hL hf
  have hK := kinG_nonneg f
  have hL4 : 4 ≤ L := by
    have : (4 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have h := fun Y => integral_errDip_le (by omega) l v Y (f Y) a (hf Y)
  refine ⟨fun Y => (h Y).1, (Finset.sum_le_sum fun Y _ => (h Y).2).trans ?_⟩
  have h2 := H L 2 sg f (Pi.single a 2) (by norm_num) (by push_cast; linarith) hf
    (fun j => by by_cases hj : j = a <;> simp [hj])
  refine h2.trans ?_
  push_cast
  nlinarith

/-- The flipped spin next to the hole. -/
theorem self_sum {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2)
    (hg : IsHoleFamily Y g) :
    Integrable (fun ω => errSelf l v Y g a ω) (allMeasure _ _) ∧
    ∫ ω, errSelf l v Y g a ω ∂allMeasure _ _ ≤ ∑ x, sqn (g x) := by
  classical
  have each := fun s : T2 L => shift_le l v s (fun ω => ‖amplAt l v Y g ω (s - HubbardPlane.ee a)‖ ^ 2) (fun ω => sq_nonneg _)
    (integrable_amplAt l v Y g hg (s - HubbardPlane.ee a)).1
  have hi := fun s (_ : s ∈ (Finset.univ : Finset (T2 L))) => (each s).1
  unfold errSelf
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  refine (Finset.sum_le_sum fun s _ => (each s).2).trans (le_of_eq ?_)
  refine (Finset.sum_congr rfl fun s _ => (integrable_amplAt l v Y g hg (s - HubbardPlane.ee a)).2.1).trans ?_
  exact Equiv.sum_comp (Equiv.subRight (HubbardPlane.ee a : T2 L)) fun x => sqn (g x)

end SquareTJ.Large31
