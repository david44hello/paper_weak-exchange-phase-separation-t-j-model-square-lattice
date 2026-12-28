-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SnappedBoxes
import Mathlib

/-! # Interior energy after removal near hot cubes -/

@[expose] public section
noncomputable section
namespace WeakExchange.TruncatedPair
open CellSurface Absorb HotCubes HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

variable {d : Dim} {L q l m : ℕ} [NeZero L] {R w A μ M ε : ℝ} {O I : Region d L}

/-- The boundary set is on the exterior side of I. The holes it removes
inside I are confined to the same four-unit neighborhood. -/
lemma removed_volume (hR : 1 ≤ R) (hq : 1 ≤ q) (h2q : 2*q < L) (h14 : 14*R ≤ q)
    (hplanes : ∀ z : Sites d L, ∀ j, ((planes d Iᶜ (cube q z) j).card:ℝ) ≤ A)
    (H : Region d L) :
    let S := hotBoundary d R q Iᶜ H
    vol d R (lostSites d R S I) ≤
      hotSlabVolConst d * A * ((q:ℝ)/R)^(d.toNat-1) * H.card := by
  intro S
  have hr := zero_lt_one.trans_le hR
  have hs : lostSites d R S I ⊆ thicken d (4*R) S := by
    intro x hx
    obtain ⟨_,hlt⟩ := Finset.mem_filter.mp hx
    have hne : S.Nonempty := by
      by_contra h
      simp [scaledDist,h] at hlt
    rw [scaledDist_eq_div hne,div_lt_iff₀ hr] at hlt
    obtain ⟨z,hz,he⟩ := exists_mem_siteDist hne x
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,z,hz,(he ▸ hlt).le⟩
  refine le_trans ?_ (vol_thicken_hotBoundary_le hq (by omega) h2q hR h14 hplanes H)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hs))
    (pow_nonneg hr.le _)

def interiorHotConst (d : Dim) (α M A : ℝ) :=
  Pair.oneBodyLostConst d α M * (hotSlabVolConst d * A) + hotUnitCubesConst d * A

lemma lost_nonneg (d : Dim) (α M : ℝ) : 0 ≤ Pair.oneBodyLostConst d α M := by
  unfold Pair.oneBodyLostConst
  have : 0 ≤ max 0 M := le_max_left _ _
  positivity

lemma interiorHotConst_nonneg (d : Dim) (α M : ℝ) (ha : 0 ≤ A) :
    0 ≤ interiorHotConst d α M A := by
  unfold interiorHotConst
  exact add_nonneg (mul_nonneg (lost_nonneg _ _ _) (mul_nonneg (hotSlabVolConst_pos d).le ha))
    (mul_nonneg (hotUnitCubesConst_pos d).le ha)

private lemma combine_hot {X Y Z c v b a t u P Q ε : ℝ}
    (h : X ≤ Y + c*v + b*(Z+u)) (hv : v ≤ a*t) (hc : 0 ≤ c)
    (hu : u ≤ P*t) (hz : 0 ≤ Z) (h₀ : 0 ≤ u) (he : b ≤ ε) (hb : b ≤ 1)
    (hQ : Q = c*a+P) : X ≤ Y + ε*Z + Q*t := by
  rw [hQ]
  linarith only [h,hu,mul_le_mul_of_nonneg_left hv hc,
    mul_le_mul_of_nonneg_right he hz,mul_le_mul_of_nonneg_right hb h₀]

/-- The interior part of the comparison for each positive draw and any
choice of hot cubes. Its area coefficient is independent of the window
lengths and of the accuracy. -/
theorem hot_interior (p : Pair d L) (W : Window) (hm : R^2*μ ≤ M)
    (hr : 64 * (2:ℝ)^(Pair.oneBodyWhitneyExp d W.α M) * (W.stop:ℝ) ≤ R)
    (he : Pair.oneBodyRemConst d W.α M * ((W.stop:ℝ)/R)^2 ≤ min ε 1)
    (hR : 1 ≤ R) (h14 : 14*R ≤ q) (h2q : 2*q < L)
    (hq : 2 ≤ q) (hp : CellParams L m l) (hl : 8*l ≤ q) (hd : q ∣ L)
    (hO : IsGridUnion (cornerTorusGrid d L q) O)
    (hπ : SurfaceLaw d R w A q O (Exterior.law hq m l O))
    (hi : 0 < (Exterior.law hq m l O).complRegion.weight I)
    (H : Region d L) :
    let S := hotBoundary d R q Iᶜ H
    (truncateKeep p (interiorCutoff R S) (interiorCutoff_mem_Icc R S)).excess W R μ I ≤
      p.excess W R μ I + ε * p.q W R (Pair.innerStrip d R I) +
        interiorHotConst d W.α M A * (((q:ℝ)/R)^(d.toNat-1) * H.card) := by
  intro S
  obtain ⟨D⟩ := complementary_boxes hq hp hl hd hO hi
  have hs : S ⊆ Iᶜ := hotBoundary_subset_I R q Iᶜ H
  have hf : (1/2:ℝ)^(Pair.oneBodyWhitneyExp d W.α M)*R ≤ ((q/4:ℕ):ℝ) :=
    (mul_le_of_le_one_left (by linarith : 0 ≤ R)
      (pow_le_one₀ (by norm_num) (by norm_num))).trans (floor_quarter_large hR (by linarith))
  have hpl := (hπ.1 Iᶜ hi).2.2.1
  have hv := removed_volume (I := I) hR (by omega) h2q h14 hpl H
  have hu := unitCubesMeeting_hotBoundary_card_le (by omega) (by omega) h2q hR h14 hpl H
  dsimp only at hv hu
  rw [mul_assoc (hotSlabVolConst d * A)] at hv
  rw [mul_assoc (hotUnitCubesConst d * A)] at hu
  exact combine_hot (interior_price p W hm hs D hr hf) hv (lost_nonneg _ _ _)
    hu (p.q_nonneg _ _ _) (Nat.cast_nonneg _) (le_min_iff.mp he).1 (le_min_iff.mp he).2 rfl

end WeakExchange.TruncatedPair
