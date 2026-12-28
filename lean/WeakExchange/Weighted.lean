-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Crowding
import Mathlib

/-! # Weighted collar count in Section 6 -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro

/-- The non-void cubes at distance at most M from the non-full set. -/
def active (d : Dim) (L q M : ℕ) [NeZero L] (u : Sites d L → Kind) : Finset (Sites d L) :=
  (corners d L q).filter fun x => u x ≠ .void ∧
    ∃ y ∈ corners d L q, ¬ (u y).rich ∧ torusMaxDist x y ≤ M * q

variable {d : Dim} {L q M : ℕ} [NeZero L] {b J : ℝ}

namespace Grid
variable (D : Grid d L q)

lemma occ_nonneg (hj : 0 < J) (a : Sites d L) (X : Finset (Sites d L)) :
    0 ≤ D.occ J a X := by
  have hρ := Sec1.rhoStarConst_pos d
  have hr := polaronR_pos d (show 0 < 4 / J by positivity)
  have hn : 0 ≤ blockCount (D.χ a) X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold occ width
  positivity

/-- Every non-void cube near the interface is either a paid mixed or occupied
cube, or a read full cube. Unread cubes cannot enter the sum. -/
theorem weighted_configuration (hj : 0 < J) (hb : b ≤ 1)
    {u : Sites d L → Kind} {f : Wave d L} (hf : D.allowed J b M u f)
    {ξ : TJConf (Sites d L)} (hξ : f ξ ≠ 0) :
    ∑ a ∈ active d L q M u, (1 + D.occ J a (holes ξ)) ≤
      (4 * ((2:ℝ) * M + 1) ^ d.toNat + 1 + 2 * width d J q ^ d.toNat) *
        D.pay J u (holes ξ) := by
  let X := holes ξ
  let Q := corners d L q
  let T := active d L q M u
  let P := D.pay J u X
  let F := collar d L q M u
  let O := Q.filter fun a => u a = .occupied
  let w := fun a => 1 + D.occ J a X
  let mix := fun a => if (u a).mixed then w a else 0
  let v := width d J q ^ d.toNat
  have hv : 0 < v := by
    have := D.positive
    have := polaronR_pos d (show 0 < 4 / J by positivity)
    unfold v width; positivity
  have hm (a : Sites d L) : 0 ≤ mix a := by
    unfold mix w; split <;> [exact add_nonneg zero_le_one (D.occ_nonneg hj _ _); exact le_rfl]
  have hsplit : ∑ a ∈ Q, mix a + (O.card : ℝ) / v ≤ P := by
    unfold P pay
    exact add_le_add_left (le_add_of_nonneg_right
      (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by split <;> norm_num)) _
  have hO : (O.card:ℝ) ≤ P * v := by
    apply (div_le_iff₀ hv).mp
    exact (le_add_of_nonneg_left (Finset.sum_nonneg fun a _ => hm a)).trans hsplit
  have hmix : ∑ a ∈ Q, mix a ≤ P :=
    (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg O.card) hv.le)).trans hsplit
  have hF : (F.card : ℝ) ≤ ((2:ℝ) * M + 1) ^ d.toNat * P := lemma_3_3_c D hj u X M
  have hp (a : Sites d L) (ha : a ∈ T) :
      w a ≤ (if a ∈ F then (4:ℝ) else 0) + mix a +
        (if a ∈ O then (2:ℝ) else 0) := by
    obtain ⟨haQ, hnv, y, hy, hn, hnear⟩ := Finset.mem_filter.mp ha
    have hread : u a ≠ .unread := hf.2 y hy hn a haQ (by
      obtain ⟨k, hk, he⟩ := near_offset (r := M) D.positive D.divides haQ hy hnear
      have hba : y = stepBy q a (fun i => - k i) := by
        rw [he]
        funext i; simp [stepBy]
      have hh := step_distance (d := d) (q := q) (r := M) a
        (k := fun i => - k i) (fun i => by have := hk i; omega)
      rw [← hba] at hh
      exact hh)
    have hfit := hf.1 ξ hξ a haQ
    change D.fits J b (u a) a X at hfit
    have hf0 : 0 ≤ if a ∈ F then (4:ℝ) else 0 := by split <;> norm_num
    have ho0 : 0 ≤ if a ∈ O then (2:ℝ) else 0 := by split <;> norm_num
    by_cases hmixed : (u a).mixed
    · have hmx : mix a = w a := ite_eq_left hmixed
      linarith
    by_cases hrich : (u a).rich
    · have haF : a ∈ F := Finset.mem_filter.mpr ⟨haQ, hrich, y, hy, hn, hnear⟩
      rw [ite_eq_left haF]
      have heq : u a = .full := hrich.resolve_right hread
      rw [heq] at hfit
      have hu : D.occ J a X ≤ 2 + b := hfit.2
      unfold w
      linarith [hm a]
    have ho : u a = .occupied := by
      cases h : u a <;> simp [h, Kind.mixed, Kind.rich] at hnv hrich hread hmixed ⊢
    have haO : a ∈ O := Finset.mem_filter.mpr ⟨haQ, ho⟩
    rw [ite_eq_left haO]
    rw [ho] at hfit
    have hu : D.occ J a X ≤ b / 4 := hfit.1
    unfold w
    linarith [hm a]
  have hcard (U : Finset (Sites d L)) (c : ℝ) (hc : 0 ≤ c) :
      (∑ a ∈ T, if a ∈ U then c else 0) ≤ U.card * c := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    gcongr
    exact fun _ h => (Finset.mem_filter.mp h).2
  have hs := Finset.sum_le_sum hp
  conv_rhs at hs => rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hm' : ∑ a ∈ T, mix a ≤ P :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun a _ _ => hm a)).trans hmix
  change ∑ a ∈ T, w a ≤ (4 * ((2:ℝ) * M + 1) ^ d.toNat + 1 + 2 * v) * P
  linarith only [hcard F 4 (by norm_num), hcard O 2 (by norm_num), hs, hm', hF, hO]

/-- The expected count used in the random collar estimate. The angle
restrictions need to hold only on the support of the given normalized state. -/
theorem weighted_collar (hj : 0 < J) (hb : b ≤ 1)
    {u : Sites d L → Kind} {f : Wave d L} (hf : D.allowed J b M u f) (h1 : nsq f = 1) :
    ∑ a ∈ active d L q M u, (1 + ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ)) ≤
      (4 * ((2:ℝ) * M + 1) ^ d.toNat + 1 + 2 * width d J q ^ d.toNat) *
        D.payment J u f := by
  let C := 4 * ((2:ℝ) * M + 1) ^ d.toNat + 1 + 2 * width d J q ^ d.toNat
  calc
    _ = ∑ a ∈ active d L q M u, ∑ ξ, ‖f ξ‖ ^ 2 * (1 + D.occ J a (holes ξ)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [mul_add, mul_one, Finset.sum_add_distrib]
      unfold nsq at h1
      rw [h1]
    _ ≤ _ := by
      rw [Finset.sum_comm, payment, Finset.mul_sum]
      refine Finset.sum_le_sum fun ξ _ => ?_
      rw [← Finset.mul_sum]
      by_cases he : f ξ = 0
      · simp [he]
      · rw [mul_left_comm C]
        exact mul_le_mul_of_nonneg_left (D.weighted_configuration hj hb hf he) (sq_nonneg _)

end Grid
end WeakExchange
