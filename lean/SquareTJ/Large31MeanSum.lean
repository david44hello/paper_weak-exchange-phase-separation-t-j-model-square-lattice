-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31MeanSite
public import SquareTJ.ReductionStep1_2D
import all SquareTJ.ReductionStep1_2D
import Mathlib

/-!
# Bad walls: the sum over the holes (`SquareTJ.Large31MeanSum`)

`box_singlets` bounds the singlets in boxes around the hole by the kinetic energy of `χ f`, without an error from
the cut-off. `badWallCore` proves `BadWallCore`. For the differences to `(3.3)` see `Large31MeanDefs`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31.Mean

open MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (holeVec)
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators

variable {L : ℕ} [NeZero L]

lemma siteWt_real (f : Wave .d2 L) (x : Sites .d2 L) :
    Exclusion.siteWt (waveToComplex f) x = Exclusion.siteWt f x := by
  unfold Exclusion.siteWt waveToComplex
  simp only [Complex.norm_real]

lemma closeHoleWt_real (f : Wave .d2 L) (b : ℕ) (x : Sites .d2 L) :
    Crude.closeHoleWt .d2 b x (waveToComplex f) = Crude.closeHoleWt .d2 b x f := by
  unfold Crude.closeHoleWt waveToComplex
  simp only [Complex.norm_real]

lemma singletIn_real (f : Wave .d2 L) (x y z : Sites .d2 L) :
    singletIn y z (fun η => η x = none) (waveToComplex f) = singletIn y z (fun η => η x = none) f := by
  unfold singletIn waveToComplex
  simp only [← Complex.ofReal_sub, Complex.norm_real]

/-- Every site in the box around `0` has small integer coordinates. -/
lemma exists_coords {b : ℕ} {d : Sites .d2 L} (hd : torusMaxDist 0 d ≤ b) :
    ∃ u : Fin 2 → ℤ, (∀ j, |u j| ≤ b) ∧ (Plaquette.toTorus (L := L) u : Sites .d2 L) = d := by
  have hj : ∀ j : Fin 2, ∃ m : ℤ, |m| ≤ b ∧ (m : ZMod L) = d j := by
    intro j
    set a : ZMod L := (0 : Sites .d2 L) j - d j with ha
    have h1 : min a.val (L - a.val) ≤ b :=
      (Finset.le_sup (f := fun i : Fin Dim.d2.toNat => min ((0 : Sites .d2 L) i - d i).val
        (L - ((0 : Sites .d2 L) i - d i).val)) (Finset.mem_univ j)).trans hd
    have h2 : a.val < L := ZMod.val_lt a
    have h3 : ((a.val : ℤ) : ZMod L) = a := by simp
    have h4 : -a = d j := by
      rw [ha]; change -((0 : ZMod L) - d j) = d j; ring
    rcases min_le_iff.mp h1 with h | h
    · refine ⟨-(a.val : ℤ), by rw [abs_neg, abs_of_nonneg (by positivity)]; exact_mod_cast h, ?_⟩
      rw [Int.cast_neg, h3, h4]
    · refine ⟨(L : ℤ) - a.val, by rw [abs_of_nonneg (by omega)]; omega, ?_⟩
      rw [Int.cast_sub, h3]
      simp [h4]
  choose u hu hu' using hj
  exact ⟨u, hu, funext fun j => hu' j⟩

lemma boxAt_eq_image (b : ℕ) (x : Sites .d2 L) : boxAt b x = (boxAt b 0).image (x + ·) := by
  have h0 : ∀ d : Sites .d2 L, torusMaxDist x (x + d) = torusMaxDist 0 d := by
    intro d
    unfold torusMaxDist
    refine Finset.sup_congr rfl fun j _ => ?_
    have : x j - (x + d) j = (0 : Sites .d2 L) j - d j := by simp
    rw [this]
  ext z
  rw [mem_boxAt, Finset.mem_image]
  constructor
  · intro h
    refine ⟨z - x, mem_boxAt.mpr ?_, by abel⟩
    rw [← h0]; simpa using h
  · rintro ⟨d, hd, rfl⟩
    rw [h0]; exact mem_boxAt.mp hd

lemma kinWt_nonneg (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) : 0 ≤ kinWt χ f :=
  Finset.sum_nonneg fun _ _ => Absorb.weightedOrdCost_nonneg _ _ _ _ _

lemma loopConst_nonneg : 0 ≤ HubbardDoping.Loops.loopConst 2 := by
  unfold HubbardDoping.Loops.loopConst; positivity

/-- One pair of offsets. -/
lemma offset_singlets {b : ℕ} (hb : 1 ≤ b) (hL : 24 * (2 * b) + 2 * b + 6 < L) (χ : Sites .d2 L → ℝ)
    (f : Wave .d2 L) {d d' : Sites .d2 L} (hd : d ∈ boxAt b 0) (hd' : d' ∈ boxAt b 0) (hne : d ≠ d') :
    ∑ x : Sites .d2 L, χ x ^ 2 * singletIn (x + d) (x + d') (fun η => η x = none) f ≤
      HubbardDoping.Loops.loopConst 2 * (b : ℝ) ^ 2 * kinWt χ f := by
  have hr : 0 ≤ HubbardDoping.Loops.loopConst 2 * (b : ℝ) ^ 2 * kinWt χ f :=
    mul_nonneg (mul_nonneg loopConst_nonneg (sq_nonneg _)) (kinWt_nonneg χ f)
  by_cases h0 : d = 0
  · refine le_of_eq_of_le (Finset.sum_eq_zero fun x _ => ?_) hr
    rw [h0, add_zero, Droplet.singletIn_at_vacancy, mul_zero]
  by_cases h0' : d' = 0
  · refine le_of_eq_of_le (Finset.sum_eq_zero fun x _ => ?_) hr
    rw [h0', add_zero, Plaquette.singletIn_symm, Droplet.singletIn_at_vacancy, mul_zero]
  obtain ⟨u, hu, rfl⟩ := exists_coords (mem_boxAt.mp hd)
  obtain ⟨u', hu', rfl⟩ := exists_coords (mem_boxAt.mp hd')
  have hz : (Plaquette.toTorus (L := L) (0 : Fin 2 → ℤ) : Sites .d2 L) = 0 := by
    funext j; change (((0 : ℤ)) : ZMod L) = 0; exact Int.cast_zero
  have h := SquareTJ.ReductionStep1_2D.weighted_singletIn_offsets_le_2d hb hL one_pos χ f u u' hu hu'
    (fun h => h0 (by rw [h, hz])) (fun h => h0' (by rw [h, hz])) (fun h => hne (by rw [h]))
  refine h.trans (le_of_eq ?_)
  have hk : Absorb.weightedKinetic .d2 1 χ f = kinWt χ f := by
    unfold Absorb.weightedKinetic kinWt; simp
  rw [hk]; ring

/-- The singlets in the box of radius `b` around the hole. -/
theorem box_singlets {b : ℕ} (hb : 1 ≤ b) (hL : 24 * (2 * b) + 2 * b + 6 < L) (χ : Sites .d2 L → ℝ)
    (f : Wave .d2 L) :
    ∑ x : Sites .d2 L, χ x ^ 2 * ∑ p ∈ boxAt b x, ∑ q ∈ (boxAt b x).erase p,
        singletIn p q (fun η => η x = none) f ≤
      ((2 * b + 1 : ℕ) : ℝ) ^ 4 * (HubbardDoping.Loops.loopConst 2 * (b : ℝ) ^ 2 * kinWt χ f) := by
  classical
  set M := HubbardDoping.Loops.loopConst 2 * (b : ℝ) ^ 2 * kinWt χ f with hM
  have hM0 : 0 ≤ M := mul_nonneg (mul_nonneg loopConst_nonneg (sq_nonneg _)) (kinWt_nonneg χ f)
  set B := boxAt b (0 : Sites .d2 L) with hB
  have hx : ∀ x : Sites .d2 L, ∑ p ∈ boxAt b x, ∑ q ∈ (boxAt b x).erase p,
      singletIn p q (fun η => η x = none) f =
      ∑ d ∈ B, ∑ d' ∈ B.erase d, singletIn (x + d) (x + d') (fun η => η x = none) f := by
    intro x
    have hinj : Function.Injective (x + ·) := add_right_injective x
    rw [boxAt_eq_image, Finset.sum_image fun _ _ _ _ h => hinj h]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.image_erase hinj, Finset.sum_image fun _ _ _ _ h => hinj h]
  have hcard : (B.card : ℝ) ≤ ((2 * b + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast card_boxAt_le b (0 : Sites .d2 L)
  calc _ = ∑ d ∈ B, ∑ d' ∈ B.erase d, ∑ x : Sites .d2 L,
        χ x ^ 2 * singletIn (x + d) (x + d') (fun η => η x = none) f := by
        simp_rw [hx, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ ≤ ∑ d ∈ B, ∑ _d' ∈ B.erase d, M := Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun d' hd' =>
        offset_singlets hb hL χ f hd (Finset.mem_of_mem_erase hd') (Finset.ne_of_mem_erase hd').symm
    _ ≤ ∑ d ∈ B, ∑ _d' ∈ B, M := Finset.sum_le_sum fun d _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => hM0
    _ = (B.card : ℝ) * ((B.card : ℝ) * M) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * b + 1 : ℕ) : ℝ) ^ 2 * (((2 * b + 1 : ℕ) : ℝ) ^ 2 * M) :=
        mul_le_mul hcard (mul_le_mul_of_nonneg_right hcard hM0) (by positivity) (by positivity)
    _ = _ := by ring

/-- The singlets in the box, summed over the background holes. -/
lemma sum_pairSum_box (f : Wave .d2 L) (b : ℕ) (x : Sites .d2 L) :
    ∑ Y : Finset (Sites .d2 L), HubbardDoping.Spin.pairSum (boxAt b x \ insert x Y) (holeAmp f Y x) =
      ∑ p ∈ boxAt b x, ∑ q ∈ (boxAt b x).erase p, singletIn p q (fun η => η x = none) f := by
  classical
  have h1 : ∀ Y : Finset (Sites .d2 L),
      HubbardDoping.Spin.pairSum (boxAt b x \ insert x Y) (holeAmp f Y x) =
      ∑ p ∈ boxAt b x, ∑ q ∈ (boxAt b x).erase p,
        (if p ≠ q ∧ p ∉ insert x Y ∧ q ∉ insert x Y then pairE p q (holeAmp f Y x) else 0) := by
    intro Y
    unfold HubbardDoping.Spin.pairSum
    rw [← Finset.sum_filter_add_sum_filter_not (boxAt b x) (fun p => p ∉ insert x Y), ← add_zero (∑ p ∈ _ \ _, _)]
    congr 1
    · rw [← Finset.filter_notMem_eq_sdiff]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := (Finset.mem_filter.mp hp).2
      rw [← Finset.filter_erase, Finset.sum_filter]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hne := (Finset.ne_of_mem_erase hq).symm
      simp only [hne, hp', ne_eq, not_false_eq_true, true_and]
    · symm
      refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q _ => ite_eq_right fun h => ?_
      exact (Finset.mem_filter.mp hp).2 h.2.1
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  exact (Wall.sum_pair_cost (d := .d2) (stdSign (Sites .d2 L)) (waveToComplex f) x p q).trans
    (singletIn_real f x p q)

lemma sum_split {α : Type*} (s : Finset α) (w a b d : α → ℝ) (S c e : ℝ) :
    ∑ x ∈ s, w x * (a x + S * (c * b x + d x / e)) =
      ∑ x ∈ s, w x * a x + S * (c * ∑ x ∈ s, w x * b x + (∑ x ∈ s, w x * d x) / e) := by
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

set_option maxHeartbeats 400000 in
/-- The bad places up to the close holes. See `Large31MeanDefs` for the differences to `(3.3)`. -/
theorem badWallCore : BadWallCore := by
  classical
  have hlc := loopConst_nonneg
  obtain ⟨siteConst, hsc, hsite⟩ := bad_site
  refine ⟨siteConst * (366025 * HubbardDoping.Loops.loopConst 2 + 1), mul_pos hsc (by positivity), ?_⟩
  intro l L _ hl hL ι _ _ cell hc t κ ht hκ hκ1 χ hχ f
  have hl0 : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  set c := 1 / (t * (l : ℝ) ^ 2) + 1 / (κ ^ 4 * (l : ℝ) ^ 4) with hcdef
  have hc0 : 0 ≤ c := by positivity
  set P : Finset (Sites .d2 L) → Sites .d2 L → ℝ := fun Y x =>
    HubbardDoping.Spin.pairSum (boxAt (5 * l) x \ insert x Y) (holeAmp f Y x) with hP
  have hP0 : ∀ Y x, 0 ≤ P Y x := fun Y x => Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
    Finset.sum_nonneg fun _ _ => by positivity
  have hsq : ∀ Y x, 0 ≤ sqn (holeAmp f Y x) := fun Y x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hfam : ∀ Y x, Dummy (insert x Y) (holeAmp f Y x) := fun Y x =>
    (Wall.isHoleFamily_amp_holeVec (d := .d2) (stdSign (Sites .d2 L)) (waveToComplex f) Y).2 x
  have hone : ∀ Y x, (∫ ω, (if BadAt l t κ cell Y ω x then ‖ampl cell (insert x Y) ω (holeAmp f Y x)‖ ^ 2 else 0)
      ∂allMeasure (Sites .d2 L) ι) ≤
      (if ∃ z ∈ Y, torusMaxDist x z ≤ 5 * l then sqn (holeAmp f Y x) else 0) +
        siteConst * (c * P Y x + sqn (holeAmp f Y x) / (κ ^ 4 * (l : ℝ) ^ 4)) := by
    intro Y x
    have hr : 0 ≤ siteConst * (c * P Y x + sqn (holeAmp f Y x) / (κ ^ 4 * (l : ℝ) ^ 4)) := by
      have := hP0 Y x; have := hsq Y x; positivity
    by_cases hclose : ∃ z ∈ Y, torusMaxDist x z ≤ 5 * l
    · rw [ite_eq_left hclose]
      obtain ⟨h1, h2⟩ := integral_ampl cell (insert x Y) (holeAmp f Y x) (hfam Y x)
      have h3 := integral_mono_of_nonneg (μ := allMeasure (Sites .d2 L) ι)
        (f := fun ω => if BadAt l t κ cell Y ω x then ‖ampl cell (insert x Y) ω (holeAmp f Y x)‖ ^ 2 else 0)
        (Filter.Eventually.of_forall fun ω => by dsimp only; split_ifs <;> positivity) h1
        (Filter.Eventually.of_forall fun ω => by
          dsimp only; split_ifs <;> [exact le_rfl; positivity])
      rw [h2] at h3
      linarith
    · rw [ite_eq_right hclose, zero_add]
      push Not at hclose
      exact hsite L ι l hl t κ ht hκ hκ1 cell hc x Y (fun z hz => not_le.mpr (hclose z hz)) _ (hfam Y x)
  have hsum : badWt l t κ cell χ f ≤ closeWt (5 * l) χ f + siteConst *
      (c * ∑ x, χ x ^ 2 * ∑ p ∈ boxAt (5 * l) x, ∑ q ∈ (boxAt (5 * l) x).erase p,
        singletIn p q (fun η => η x = none) f + occWt χ f / (κ ^ 4 * (l : ℝ) ^ 4)) := by
    have hx : ∀ x : Sites .d2 L, ∑ Y : Finset (Sites .d2 L), χ x ^ 2 *
        ∫ ω, (if BadAt l t κ cell Y ω x then ‖ampl cell (insert x Y) ω (holeAmp f Y x)‖ ^ 2 else 0)
          ∂allMeasure (Sites .d2 L) ι ≤
        χ x ^ 2 * (Crude.closeHoleWt .d2 (5 * l) x f + siteConst *
          (c * ∑ p ∈ boxAt (5 * l) x, ∑ q ∈ (boxAt (5 * l) x).erase p, singletIn p q (fun η => η x = none) f +
            Exclusion.siteWt f x / (κ ^ 4 * (l : ℝ) ^ 4))) := by
      intro x
      have hs1 : ∑ Y : Finset (Sites .d2 L),
          (if ∃ z ∈ Y, torusMaxDist x z ≤ 5 * l then sqn (holeAmp f Y x) else 0) =
          Crude.closeHoleWt .d2 (5 * l) x f := by
        rw [← closeHoleWt_real, ← Wall.sum_close_site (d := .d2) (stdSign (Sites .d2 L))]
        exact Finset.sum_congr rfl fun Y _ => if_congr Iff.rfl rfl rfl
      have hs2 : ∑ Y : Finset (Sites .d2 L), sqn (holeAmp f Y x) = Exclusion.siteWt f x := by
        rw [← siteWt_real, ← Wall.sum_sqn_site (d := .d2) (stdSign (Sites .d2 L))]
        rfl
      have hs3 : ∑ Y : Finset (Sites .d2 L), P Y x = _ := sum_pairSum_box f (5 * l) x
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun Y _ => hone Y x).trans (le_of_eq ?_)) (sq_nonneg _)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
        hs1, hs2, hs3]
    have hcomm : badWt l t κ cell χ f = ∑ x : Sites .d2 L, ∑ Y : Finset (Sites .d2 L), χ x ^ 2 *
        ∫ ω, (if BadAt l t κ cell Y ω x then ‖ampl cell (insert x Y) ω (holeAmp f Y x)‖ ^ 2 else 0)
          ∂allMeasure (Sites .d2 L) ι := by
      unfold badWt; exact Finset.sum_comm
    have hall := Finset.sum_le_sum fun (x : Sites .d2 L) (_ : x ∈ Finset.univ) => hx x
    rw [hcomm]
    refine hall.trans (le_of_eq ?_)
    unfold closeWt occWt
    exact sum_split Finset.univ (fun x => χ x ^ 2) (fun x => Crude.closeHoleWt .d2 (5 * l) x f)
      (fun x => ∑ p ∈ boxAt (5 * l) x, ∑ q ∈ (boxAt (5 * l) x).erase p, singletIn p q (fun η => η x = none) f)
      (fun x => Exclusion.siteWt f x) siteConst c (κ ^ 4 * (l : ℝ) ^ 4)
  refine hsum.trans (add_le_add le_rfl ?_)
  have hbox := box_singlets (L := L) (b := 5 * l) (by omega) (by omega) χ f
  have hk := kinWt_nonneg χ f
  have hocc : 0 ≤ occWt χ f := Finset.sum_nonneg fun x _ =>
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  have hpow : ((2 * (5 * l) + 1 : ℕ) : ℝ) ^ 4 * (HubbardDoping.Loops.loopConst 2 * ((5 * l : ℕ) : ℝ) ^ 2 * kinWt χ f) ≤
      366025 * HubbardDoping.Loops.loopConst 2 * ((l : ℝ) ^ 6 * kinWt χ f) := by
    have h1 : ((2 * (5 * l) + 1 : ℕ) : ℝ) ≤ 11 * (l : ℝ) := by push_cast; linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 4
    have h3 : 0 ≤ HubbardDoping.Loops.loopConst 2 * ((5 * l : ℕ) : ℝ) ^ 2 * kinWt χ f := by positivity
    refine (mul_le_mul_of_nonneg_right h2 h3).trans (le_of_eq ?_)
    push_cast; ring
  have hcl : c * (l : ℝ) ^ 6 = (l : ℝ) ^ 4 / t + (l : ℝ) ^ 2 / κ ^ 4 := by
    rw [hcdef]; field_simp
  have h4 := mul_le_mul_of_nonneg_left (hbox.trans hpow) hc0
  set Z := HubbardDoping.Loops.loopConst 2 with hZ
  set T := ((l : ℝ) ^ 4 / t + (l : ℝ) ^ 2 / κ ^ 4) * kinWt χ f with hT
  have hT0 : 0 ≤ T := by positivity
  set U := occWt χ f / (κ ^ 4 * (l : ℝ) ^ 4) with hU
  have hU0 : 0 ≤ U := by positivity
  have h5 : c * (366025 * Z * ((l : ℝ) ^ 6 * kinWt χ f)) = 366025 * Z * T := by rw [hT, ← hcl]; ring
  rw [h5] at h4
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hsc.le
  have h6 : 0 ≤ 366025 * Z * U := by positivity
  nlinarith

end SquareTJ.Large31.Mean
