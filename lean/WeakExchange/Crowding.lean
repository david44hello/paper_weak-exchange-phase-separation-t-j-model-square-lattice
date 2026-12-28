-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Neighbors
import Mathlib

/-! # Lemma 3.3(c). Counting rich cubes next to the other cubes -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardSurface HubbardFerro
variable {d : Dim} {L q r : ℕ} [NeZero L]

/-- Boundary cubes on the non-full side, including mixed cubes. -/
def front (d : Dim) (L q : ℕ) [NeZero L] (u : Sites d L → Kind) : Finset (Sites d L) :=
  (corners d L q).filter fun y => ¬ (u y).rich ∧
    ∃ x ∈ corners d L q, (u x).rich ∧ torusMaxDist x y ≤ q

/-- All cubes of F at distance at most r from N. -/
def collar (d : Dim) (L q r : ℕ) [NeZero L] (u : Sites d L → Kind) : Finset (Sites d L) :=
  (corners d L q).filter fun x => (u x).rich ∧
    ∃ y ∈ corners d L q, ¬ (u y).rich ∧ torusMaxDist x y ≤ r * q

private def clipStep (k : ℤ) := max (-1) (min 1 k)

private lemma find_front (u : Sites d L → Kind) (hL : q ∣ L)
    {x : Sites d L} (hfx : (u x).rich) {y : Sites d L} (hy : y ∈ corners d L q)
    (hny : ¬ (u y).rich) (k : Fin d.toNat → ℤ)
    (hk : ∀ i, -(r:ℤ) ≤ k i ∧ k i ≤ r) (he : x = stepBy q y k) :
    ∃ z ∈ front d L q u, x ∈ neighborhood d q r z := by
  induction r generalizing y k with
  | zero =>
    have hxy : x = y := by
      rw [he]
      funext i
      have hi : k i = 0 := by have := hk i; omega
      simp [stepBy, hi]
    exact (hny (hxy ▸ hfx)).elim
  | succ r ih =>
    let v := fun i => clipStep (k i)
    let z := stepBy q y v
    have hz : z ∈ corners d L q := step_corner hL hy v
    by_cases hf : (u z).rich
    · have hh : near (d := d) q 1 z y := step_distance y fun i => by
        dsimp [v, clipStep]; omega
      rw [near, one_mul] at hh
      refine ⟨y, Finset.mem_filter.mpr ⟨hy, hny, z, hz, hf, hh⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨k, Fintype.mem_piFinset.mpr fun i =>
        Finset.mem_Icc.mpr (hk i), he.symm⟩
    · let w := fun i => k i - v i
      have hw (i : Fin d.toNat) : -(r:ℤ) ≤ w i ∧ w i ≤ r := by
        have := hk i
        dsimp [w, v, clipStep]; omega
      have he' : x = stepBy q z w := by
        rw [he]; funext i
        simp only [stepBy, z, w, Int.cast_sub]
        ring
      obtain ⟨a, ha, hxa⟩ := ih hz hf w hw he'
      refine ⟨a, ha, ?_⟩
      obtain ⟨k', hk', he''⟩ := Finset.mem_image.mp hxa
      refine Finset.mem_image.mpr ⟨k', Fintype.mem_piFinset.mpr fun i => ?_, he''⟩
      have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk' i)
      exact Finset.mem_Icc.mpr (by omega)

lemma collar_count (u : Sites d L → Kind) (hq : 0 < q) (hL : q ∣ L) :
    (collar d L q r u).card ≤ (front d L q u).card * (2 * r + 1) ^ d.toNat := by
  have hsub : collar d L q r u ⊆
      (front d L q u).biUnion (neighborhood d q r) := by
    intro x hx
    obtain ⟨hx, hf, y, hy, hn, hdist⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, hk, he⟩ := near_offset (r := r) hq hL hx hy hdist
    exact Finset.mem_biUnion.mpr (find_front u hL hf hy hn k hk he)
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  simpa only [Finset.sum_const, smul_eq_mul] using
    (Finset.sum_le_sum (s := front d L q u) (fun z _ => neighborhood_card (q := q) (r := r) z))

namespace Grid
variable (D : Grid d L q)

/-- The front is paid for injectively. A mixed cube pays its own unit.
Every other non-full cube on the front supplies a distinct ordered pair. -/
lemma front_paid {J : ℝ} (hj : 0 < J) (u : Sites d L → Kind) (X : Finset (Sites d L)) :
    ((front d L q u).card : ℝ) ≤ D.pay J u X := by
  let Q := corners d L q
  let mix (z : Sites d L) := if (u z).mixed then 1 + D.occ J z X else 0
  let pair (x z : Sites d L) := if (u x).rich ∧ (u z).sparse ∧ torusMaxDist x z ≤ q then
      (1:ℝ) else 0
  have hρ := Sec1.rhoStarConst_pos d
  have hr := polaronR_pos d (show 0 < 4 / J by positivity)
  have hocc (z : Sites d L) : 0 ≤ D.occ J z X := by
    have hn : 0 ≤ blockCount (D.χ z) X := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold occ width
    positivity
  have hm (z : Sites d L) : 0 ≤ mix z := by
    unfold mix; split <;> [exact add_nonneg zero_le_one (hocc z); exact le_rfl]
  have hp (x z : Sites d L) : 0 ≤ pair x z := by unfold pair; split <;> norm_num
  let F := front d L q u
  have hF : F ⊆ Q := Finset.filter_subset _ _
  calc
    _ = ∑ _z ∈ F, (1:ℝ) := by simp [F]
    _ ≤ ∑ z ∈ F, (mix z + ∑ x ∈ Q, pair x z) := by
      refine Finset.sum_le_sum fun z hz => ?_
      obtain ⟨_, hn, x, hx, hf, he⟩ := Finset.mem_filter.mp hz
      by_cases hmix : (u z).mixed
      · have h1 : 1 ≤ mix z := by simp [mix, hmix, hocc]
        exact h1.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => hp a z))
      · have hsp : (u z).sparse := by
          cases h : u z <;> simp [Kind.rich, Kind.mixed, Kind.sparse, h] at hn hmix ⊢
        have h1 : pair x z = 1 := by simp [pair, hf, hsp, he]
        rw [← h1]
        exact (Finset.single_le_sum (f := fun a => pair a z) (fun a _ => hp a z) hx).trans
          (le_add_of_nonneg_left (hm z))
    _ ≤ ∑ z ∈ Q, (mix z + ∑ x ∈ Q, pair x z) :=
      Finset.sum_le_sum_of_subset_of_nonneg hF fun z _ _ =>
        add_nonneg (hm z) (Finset.sum_nonneg fun a _ => hp a z)
    _ ≤ D.pay J u X := by
      rw [Finset.sum_add_distrib, Finset.sum_comm (s := Q) (t := Q)]
      exact le_add_of_nonneg_right (by unfold width; positivity)

end Grid

/-- Lemma 3.3(c), simultaneously for all r. In particular r = M
counts all the full labels within M steps. The bound also applies
to unread cubes and to periodic grids of only a few cubes. -/
theorem lemma_3_3_c (D : Grid d L q) {J : ℝ} (hj : 0 < J)
    (u : Sites d L → Kind) (X : Finset (Sites d L)) (r : ℕ) :
    ((collar d L q r u).card : ℝ) ≤ ((2:ℝ) * r + 1) ^ d.toNat * D.pay J u X := by
  have hc := collar_count (r := r) u D.positive D.divides
  rw [mul_comm] at hc
  exact (show ((collar d L q r u).card : ℝ) ≤
    ((2:ℝ) * r + 1) ^ d.toNat * (front d L q u).card by exact_mod_cast hc).trans
      (mul_le_mul_of_nonneg_left (D.front_paid hj u X) (by positivity))

end WeakExchange
