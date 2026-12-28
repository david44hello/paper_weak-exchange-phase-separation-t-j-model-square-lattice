-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31Cross
import Mathlib

/-!
# The jumps of the cross-section means, and the bound for the lines (`SquareTJ.Large31CrossJump`)

`cross_line_bound` is the replacement of Lemma 3.3: the form for the means over the good lines of the cells is at most the
energy of `β` on the bonds of `free*` plus `α` times the energy of its jumps, up to the errors at the walls. No site that lies near a
flipped spin is marked. This is what makes the bound usable for cells that are larger than `R^{1/2}`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open Finset
open scoped BigOperators ComplexConjugate

variable [Mesh] {L : ℕ} [NeZero L]
variable {b l : ℕ} {κ : ℝ} {v : T2 L} {Y : Finset (T2 L)} {ω : T2 L → Label (T2 L)} {a : Fin 2}

omit [NeZero L] in
lemma lev_wallL {x y : T2 L} (h : Lev l v a x y) : wallL l v a y = wallL l v a x := by
  have h1 : cellPos l v a y = cellPos l v a x := by unfold cellPos; rw [h.1, h.2]
  have h2 : Behind l v a y ↔ Behind l v a x := by unfold Behind; rw [h1, h.2]
  classical
  unfold wallL
  rw [h.2]
  by_cases hb : Behind l v a x
  · rw [ite_eq_left (h2.2 hb), ite_eq_left hb]
  · rw [ite_eq_right fun h' => hb (h2.1 h'), ite_eq_right hb]

omit [NeZero L] in
lemma lev_wallCell {x y : T2 L} (h : Lev l v a x y) (e : Bool) : wallCell l v a y e = wallCell l v a x e := by
  unfold wallCell; rw [lev_wallL h]

/-- A wall that is weak for the label without flipped sites joins two calm cells. -/
lemma calm_of_weak_wall (hl : 5 ≤ l) (hL : 2 * l ≤ L) {x : T2 L}
    (h : WeakWall κ l v (wild κ l v Y ω) (noFlip ω) (wallCell l v a x false) (wallCell l v a x true)) :
    Calm1 κ l v Y ω (wallCell l v a x false) ∧ Calm1 κ l v Y ω (wallCell l v a x true) := by
  classical
  obtain ⟨y, -, h1, h2, -⟩ := Ln.wall_near hl hL v a x
  constructor
  · by_contra hc
    have hy : y ∈ wild κ l v Y ω := by unfold wild; exact mem_filter.2 ⟨mem_univ _, by rwa [h1]⟩
    exact (h.1 y hy).1 h1
  · by_contra hc
    have hy : y + ee a ∈ wild κ l v Y ω := by unfold wild; exact mem_filter.2 ⟨mem_univ _, by rwa [h2]⟩
    exact (h.1 _ hy).2 h2

lemma weak_of_weak (hl : 5 ≤ l) (hL : 2 * l ≤ L) {x : T2 L}
    (h : WeakWall κ l v (wild κ l v Y ω) (noFlip ω) (wallCell l v a x false) (wallCell l v a x true)) :
    WeakWall κ l v Y ω (wallCell l v a x false) (wallCell l v a x true) := by
  obtain ⟨h1, h2⟩ := calm_of_weak_wall hl hL h
  exact ⟨fun z hz => ⟨h1.1 z hz, h2.1 z hz⟩, h1.2, h2.2, h.2.2.2⟩

lemma calm_own (hl : 5 ≤ l) (hL : 2 * l ≤ L) {x : T2 L}
    (h : WeakWall κ l v (wild κ l v Y ω) (noFlip ω) (wallCell l v a x false) (wallCell l v a x true)) :
    Calm1 κ l v Y ω (cellIdx l v x) := by
  obtain ⟨h1, h2⟩ := calm_of_weak_wall hl hL h
  obtain ⟨e, he, -⟩ := Ln.own_cell (by omega) hL v ω a x
  rw [← he]
  cases e
  · exact h1
  · exact h2

lemma cav_mul (c : ℂ) (F : T2 L → ℂ) (x : T2 L) :
    cav b l v Y ω a (fun y => c * F y) x = c * cav b l v Y ω a F x := by
  unfold cav; rw [← mul_sum]; ring

lemma cav_add (F G : T2 L → ℂ) (x : T2 L) :
    cav b l v Y ω a (fun y => F y + G y) x = cav b l v Y ω a F x + cav b l v Y ω a G x := by
  unfold cav; rw [sum_add_distrib, mul_add]

/-- The jump of the means is the mean of the jump. -/
lemma cav_jump (β : T2 L → ℂ) (N : T2 L → T2 L → ℂ) (I I' x : T2 L) (hx : Calm1 κ l v Y ω (cellIdx l v x)) :
    jumpOf (noFlip ω) (gbar b κ l v Y ω a β) (fun J => cav b l v Y ω a (N J)) I I' x =
      cav b l v Y ω a (jumpOf ω β N I I') x := by
  unfold jumpOf gbar
  rw [ite_eq_left hx]
  have e := cav_add (b := b) (l := l) (v := v) (Y := Y) (ω := ω) (a := a)
    (fun y => det2 (dirVec (ω I).1) (dirVec (ω I').1) * β y + det2 (perp (dirVec (ω I).1)) (dirVec (ω I').1) * N I y)
    (fun y => det2 (dirVec (ω I).1) (perp (dirVec (ω I').1)) * N I' y) x
  rw [e, cav_add, cav_mul, cav_mul, cav_mul]
  rfl

open Classical in
/-- **The energy of the jumps of the means** is at most the energy of the jumps, with the factor `Θ`. -/
theorem crossD_EjW {Θ : ℝ} (hΘ : 0 ≤ Θ) (hgood : ∀ y, GoodL b l v Y ω a y →
      ((univ.filter fun x => Lev l v a y x).card : ℝ) ≤ Θ * (crossS b l v Y ω a y).card) (hl : 5 ≤ l) (hL : 2 * l ≤ L)
    (β : T2 L → ℂ) (N : T2 L → T2 L → ℂ) :
    (crossD b κ l v Y ω a β N).EjW ≤
      Θ * ∑ x, if WeakWall κ l v Y ω (wallCell l v a x false) (wallCell l v a x true) then
        ‖jumpOf ω β N (wallCell l v a x false) (wallCell l v a x true) x‖ ^ 2 / (gapLen l (wallL l v a x) a : ℝ) ^ 2 else 0 := by
  set F : T2 L → ℂ := fun y => if WeakWall κ l v Y ω (wallCell l v a y false) (wallCell l v a y true) then
    ((gapLen l (wallL l v a y) a : ℝ) : ℂ)⁻¹ * jumpOf ω β N (wallCell l v a y false) (wallCell l v a y true) y else 0 with hF
  have hFs : ∑ y, ‖F y‖ ^ 2 = ∑ x, if WeakWall κ l v Y ω (wallCell l v a x false) (wallCell l v a x true) then
      ‖jumpOf ω β N (wallCell l v a x false) (wallCell l v a x true) x‖ ^ 2 / (gapLen l (wallL l v a x) a : ℝ) ^ 2 else 0 := by
    refine sum_congr rfl fun y _ => ?_
    simp only [hF]
    split_ifs
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      ring
    · simp
  rw [← hFs]
  refine le_trans (sum_le_sum fun x _ => ?_) (cav_sum_le hΘ hgood F)
  by_cases hw : (crossD b κ l v Y ω a β N).WW x
  · have hw' : WeakWall κ l v (wild κ l v Y ω) (noFlip ω) (wallCell l v a x false) (wallCell l v a x true) := hw
    have hx := calm_own hl hL hw'
    have hweak := weak_of_weak hl hL hw'
    unfold Ln.Dat.jW
    rw [ite_eq_left hw]
    have e1 : cav b l v Y ω a F x = ((gapLen l (wallL l v a x) a : ℝ) : ℂ)⁻¹ *
        cav b l v Y ω a (jumpOf ω β N (wallCell l v a x false) (wallCell l v a x true)) x := by
      rw [← cav_mul]
      refine cav_congr fun y hy => ?_
      have hy' := (mem_crossS.1 hy).1
      simp only [hF]
      rw [lev_wallCell hy', lev_wallCell hy', lev_wallL hy', ite_eq_left hweak]
    have e2 : (crossD b κ l v Y ω a β N).jn x =
        ‖cav b l v Y ω a (jumpOf ω β N (wallCell l v a x false) (wallCell l v a x true)) x‖ := by
      change ‖jumpOf (noFlip ω) (gbar b κ l v Y ω a β) (fun J => cav b l v Y ω a (N J)) (wallCell l v a x false)
        (wallCell l v a x true) x‖ = _
      rw [cav_jump β N _ _ x hx]
    have e3 : (crossD b κ l v Y ω a β N).el x = (gapLen l (wallL l v a x) a : ℝ) := rfl
    rw [e1, e2, e3, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    refine le_of_eq ?_
    ring
  · unfold Ln.Dat.jW
    rw [ite_eq_right hw]
    simp

/-- All ends of the dropped bonds are marked, because the label has no flipped sites. -/
lemma crossD_mark (β : T2 L → ℂ) (N : T2 L → T2 L → ℂ) (x : T2 L) (hx : (crossD b κ l v Y ω a β N).Dr x) :
    Marked b κ l v (wild κ l v Y ω) (noFlip ω) x ∧ Marked b κ l v (wild κ l v Y ω) (noFlip ω) (x + ee a) := by
  have hf : ∀ z : T2 L, ¬Flipped l v (noFlip ω) z := fun z h => Finset.notMem_empty z h
  have hd : DropB κ l v (wild κ l v Y ω) (noFlip ω) a x := hx.1
  refine ⟨⟨hf x, a, Or.inl ⟨hd, fun h => hf _ h.1⟩⟩, ⟨hf _, a, Or.inr ⟨?_, fun h => hf _ h.1⟩⟩⟩
  rwa [add_sub_cancel_right]

omit [Mesh] in
open Classical in
/-- **The bound for the lines, for the means over the good lines** (Lemma 3.3 for cells with sides up to `R^{2/3-c}`). On the
right side stand the sharp energies of `β` on the bonds of `free*` and of the jumps. The other terms belong to the walls. -/
theorem cross_line_bound : ∃ C : ℝ, 5 ≤ C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (b l : ℕ) (κ : ℝ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (a : Fin 2) (β : T2 L → ℂ) (N : T2 L → T2 L → ℂ) (δ Θ : ℝ) (n₀ s₀ : ℕ) (w β₁ : ℝ),
    0 < δ → δ < 1 / C → 1 / δ ^ 3 ≤ n₀ → 5 ≤ l → 1 ≤ b → 0 < κ → κ ≤ δ ^ 2 → (l : ℝ) / δ ^ 4 ≤ s₀ →
    2 ^ (n₀ + 3) * s₀ ≤ L → 2 * l ≤ L → 1 / δ ^ 3 ≤ w * l → 0 < w → 0 < β₁ → 1 ≤ δ * β₁ * s₀ → 0 ≤ Θ →
    (∀ y, GoodL b l v Y ω a y → ((univ.filter fun x => Lev l v a y x).card : ℝ) ≤ Θ * (crossS b l v Y ω a y).card) →
    scaleAvg n₀ s₀ (torQ δ (cbar l v ω) (fun x i => cbar l v ω x i * gbar b κ l v Y ω a β x) a) ≤
      (1 + C * δ) * Θ * ((∑ x, if StarB b l v Y ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0) +
        alpha0 * ∑ x, if WeakWall κ l v Y ω (wallCell l v a x false) (wallCell l v a x true) then
          ‖jumpOf ω β N (wallCell l v a x false) (wallCell l v a x true) x‖ ^ 2 / (gapLen l (wallL l v a x) a : ℝ) ^ 2 else 0) +
      C * δ * (w * (crossD b κ l v Y ω a β N).EgW + β₁ * (crossD b κ l v Y ω a β N).Emk) +
      C / δ ^ 2 * (1 / (s₀ * l) * (crossD b κ l v Y ω a β N).EnW + (crossD b κ l v Y ω a β N).EnS +
        1 / l * (crossD b κ l v Y ω a β N).EnK) := by
  obtain ⟨C, hC, H⟩ := Ln.line_dir
  refine ⟨C, hC, ?_⟩
  intro _ L _ b l κ v Y ω a β N δ Θ n₀ s₀ w β₁ hδ hδC hn hl hb hκ hκδ hls hLL hL hwl hw hβ hβs hΘ hgood
  have h := H L (crossD b κ l v Y ω a β N) δ n₀ s₀ w β₁ hδ hδC hn hl hb hκ hκδ hls hLL hwl hw hβ hβs
    fun x hx => ⟨Or.inr (crossD_mark β N x hx).1, Or.inr (crossD_mark β N x hx).2⟩
  have e1 := crossD_EgS (κ := κ) hΘ hgood hb β N
  have e2 := crossD_EjW (κ := κ) hΘ hgood hl hL β N
  have hα : (0 : ℝ) ≤ alpha0 := by unfold alpha0; norm_num
  refine h.trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by have : 0 < C := by linarith
                                          positivity)
  calc _ ≤ Θ * _ + alpha0 * (Θ * _) := add_le_add e1 (mul_le_mul_of_nonneg_left e2 hα)
    _ = _ := by ring

end SquareTJ.Large31
