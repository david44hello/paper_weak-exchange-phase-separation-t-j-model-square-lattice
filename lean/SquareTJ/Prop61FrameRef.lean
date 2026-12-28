-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Prop61FrameDraws
public import WeakExchange.GlueAverageLocal
public import WeakExchange.GlueAverageReference
public import WeakExchange.AbsorbHot
public import WeakExchange.GridBuild
import Mathlib

/-!
# The reference state in the mean over its translations (`SquareTJ.Prop61FrameRef`)

Bad charge, empty volume, large-cell excess and local kinetic budget of the translated reference.
No assumption on the hole number of the reference is made.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Prop61Frame

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.CellSurface
open WeakExchange.GlueAverage WeakExchange.Absorb
open SquareTJ SquareTJ.Statements2D SquareTJ.GlueCov2D SquareTJ.GlueRef2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

local instance instDecidableEqSitesFrameRef {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L] {R w : ℝ} {p l q : ℕ} [NeZero p]

/-- A covariant observable has the same translation mean at every corner. -/
lemma mean_translate_corner (X : Sites .d2 L → Wave .d2 L → ℝ)
    (hsm : ∀ s : ℝ, s * s = 1 → ∀ g : Wave .d2 L, X 0 (fun η => s * g η) = X 0 g)
    (hcov : ∀ Q ∈ corners .d2 L q, ∀ g, X 0 (translateWave Q g) = X Q g) (Φ : Wave .d2 L)
    {Q : Sites .d2 L} (hQ : Q ∈ corners .d2 L q) :
    (Outside.unifSiteLaw .d2 L).mean (fun a => X Q (translateWave a Φ)) =
      (Outside.unifSiteLaw .d2 L).mean (fun a => X 0 (translateWave a Φ)) := by
  unfold Law.mean
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight Q) (fun a : Sites .d2 L =>
    (Outside.unifSiteLaw .d2 L).weight a * X 0 (translateWave a Φ)))
  refine Finset.sum_congr rfl fun a _ => ?_
  change _ = (Outside.unifSiteLaw .d2 L).weight (a + Q) * X 0 (translateWave (a + Q) Φ)
  obtain ⟨s, hs, htw⟩ := translateWave_add_eq_smul a Q Φ
  rw [htw, hsm s hs, hcov Q hQ]
  rfl

/-- Bad charge of all labels on one cube. -/
def cubeBad (p l q : ℕ) [NeZero p] (K : Cells .d2 L R w) (τ η : ℝ) (Q : Sites .d2 L)
    (g : Wave .d2 L) : ℝ :=
  partSingleMean2D p l g fun P ω => Outside.untruncBadCharge K (2 * η)
    (partNoReadRegion τ P Finset.univ ω) (partRawPair P (waveToComplex g) ω) (cube q Q)

/-- Empty volume of all labels on one cube. -/
def cubeEmpty (p l q : ℕ) [NeZero p] (K : Cells .d2 L R w) (τ η : ℝ) (Q : Sites .d2 L)
    (g : Wave .d2 L) : ℝ :=
  partSingleMean2D p l g fun P ω => Outside.untruncEmptyVolume K (2 * η)
    (partNoReadRegion τ P Finset.univ ω) (partRawPair P (waveToComplex g) ω) (cube q Q)

lemma cubeBad_eq (K : Cells .d2 L R w) (τ η : ℝ) (Q : Sites .d2 L) (g : Wave .d2 L) :
    cubeBad p l q K τ η Q g = (∑ P : PartDraw .d2 L p l, labelBad P K τ η g (cube q Q)) /
      (Fintype.card (PartDraw .d2 L p l) : ℝ) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [div_eq_inv_mul, ← one_div]; rfl

lemma cubeEmpty_eq (K : Cells .d2 L R w) (τ η : ℝ) (Q : Sites .d2 L) (g : Wave .d2 L) :
    cubeEmpty p l q K τ η Q g = (∑ P : PartDraw .d2 L p l, labelEmpty P K τ η g (cube q Q)) /
      (Fintype.card (PartDraw .d2 L p l) : ℝ) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [div_eq_inv_mul, ← one_div]; rfl

lemma cubeBad_nonneg (K : Cells .d2 L R w) (τ η : ℝ) (Q : Sites .d2 L) (g : Wave .d2 L) :
    0 ≤ cubeBad p l q K τ η Q g := by
  rw [cubeBad_eq]
  exact div_nonneg (Finset.sum_nonneg fun P _ => labelBad_nonneg P K τ η _ _) (Nat.cast_nonneg _)

lemma cubeEmpty_nonneg (K : Cells .d2 L R w) (τ η : ℝ) (Q : Sites .d2 L) (g : Wave .d2 L) :
    0 ≤ cubeEmpty p l q K τ η Q g := by
  rw [cubeEmpty_eq]
  exact div_nonneg (Finset.sum_nonneg fun P _ => labelEmpty_nonneg P K τ η _ _) (Nat.cast_nonneg _)

lemma mem_corners_of_origin (K : Cells .d2 L R w) (hk0 : K.offset = 0) {z : Sites .d2 L}
    (hzo : z ∈ K.origins) : z ∈ corners .d2 L K.k := by
  obtain ⟨y, hy, hyz⟩ := Finset.mem_image.mp hzo
  rw [hk0, add_zero] at hyz
  rwa [← hyz]

lemma inside_cube_of_mem (hd : q ∣ L) (K : Cells .d2 L R w) (hkq : K.k ∣ q) (hk0 : K.offset = 0)
    {Q' z : Sites .d2 L} (hQ' : Q' ∈ corners .d2 L q) (hzo : z ∈ K.origins)
    (hzQ : z ∈ cube q Q') : z ∈ K.inside (cube q Q') := by
  rw [Cells.inside, Finset.mem_filter]
  exact And.intro hzo ((cube_subset_cube_iff hkq hd hQ' (mem_corners_of_origin K hk0 hzo)).mpr hzQ)

lemma near_of_inside (hq : 0 < q) (hd : q ∣ L) (K : Cells .d2 L R w) {Q z : Sites .d2 L} {r : ℕ}
    (hr : r = 1) (hQ : Q ∈ corners .d2 L q) (hz : z ∈ K.inside (enlarged .d2 L q Q)) :
    z ∈ (neighborhood .d2 q r Q).biUnion (cube q) := by
  have hsub : K.box z ⊆ enlarged .d2 L q Q := (Finset.mem_filter.mp hz).2
  have h := hsub (mem_cube_self K.pos z)
  have he : enlarged .d2 L q Q = (neighborhood .d2 q r Q).biUnion (cube q) := by
    rw [hr, enlarged_eq_nearCube_one hq hd hQ, Absorb.nearCube]
  rwa [he] at h

/-- Abstract form of the covering bound for nonnegative sums. -/
lemma sum_cover {α β : Type} {inst : DecidableEq α} (A : Finset α) (N : Finset β)
    (C B : β → Finset α) (h : α → ℝ) (hh : ∀ z, 0 ≤ h z) (hA : ∀ z ∈ A, z ∈ N.biUnion C)
    (hB : ∀ b ∈ N, ∀ z ∈ A, z ∈ C b → z ∈ B b) :
    ∑ z ∈ A, h z ≤ ∑ b ∈ N, ∑ z ∈ B b, h z := by
  classical
  have hsub : A ⊆ N.biUnion B := fun z hz => by
    obtain ⟨b, hb, hzb⟩ := Finset.mem_biUnion.mp (hA z hz)
    exact Finset.mem_biUnion.mpr ⟨b, hb, hB b hb z hz hzb⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hh z).trans ?_
  clear hsub hA hB
  induction N using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := Finset.sum_union_inter (s₁ := B a) (s₂ := s.biUnion B) (f := h)
    have h2 : 0 ≤ ∑ z ∈ B a ∩ s.biUnion B, h z := Finset.sum_nonneg fun z _ => hh z
    linarith

lemma cells_sum_le (hq : 0 < q) (hd : q ∣ L) (K : Cells .d2 L R w) (hkq : K.k ∣ q)
    (hk0 : K.offset = 0) {r : ℕ} (hr : r = 1) {Q : Sites .d2 L} (hQ : Q ∈ corners .d2 L q)
    (h : Sites .d2 L → ℝ) (hh : ∀ z, 0 ≤ h z) :
    ∑ z ∈ K.inside (enlarged .d2 L q Q), h z ≤
      ∑ Q' ∈ neighborhood .d2 q r Q, ∑ z ∈ K.inside (cube q Q'), h z :=
  sum_cover _ (neighborhood .d2 q r Q) (cube q) (fun Q' => K.inside (cube q Q')) h hh
    (fun _ hz => near_of_inside hq hd K hr hQ hz)
    (fun _ hQ' _ hz hzQ => inside_cube_of_mem hd K hkq hk0
      (neighborhood_subset_corners hd hQ hQ') (Finset.mem_filter.mp hz).1 hzQ)

lemma beta_le_cubes (hq : 0 < q) (hd : q ∣ L) (K : Cells .d2 L R w) (hkq : K.k ∣ q)
    (hk0 : K.offset = 0) {r : ℕ} (hr : r = 1) (τ η : ℝ) (g : Wave .d2 L) {Q : Sites .d2 L}
    (hQ : Q ∈ corners .d2 L q) :
    betaNoRead2D p l q K τ η Finset.univ g Q ≤
      ∑ Q' ∈ neighborhood .d2 q r Q, cubeBad p l q K τ η Q' g := by
  have hcard : 0 ≤ (Fintype.card (PartDraw .d2 L p l) : ℝ) := Nat.cast_nonneg _
  rw [beta_eq_mean, Finset.sum_congr rfl fun Q' _ => cubeBad_eq K τ η Q' g, ← Finset.sum_div,
    Finset.sum_comm]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun P _ => ?_) hcard
  rw [labelBad_eq_sum, Finset.sum_congr rfl fun Q' _ => labelBad_eq_sum P K τ η g (cube q Q')]
  exact cells_sum_le hq hd K hkq hk0 hr hQ _ fun z => labelBad_nonneg P K τ η g _

lemma vEmpty_le_cubes (hq : 0 < q) (hd : q ∣ L) (K : Cells .d2 L R w) (hkq : K.k ∣ q)
    (hk0 : K.offset = 0) {r : ℕ} (hr : r = 1) (τ η : ℝ) (g : Wave .d2 L) {Q : Sites .d2 L}
    (hQ : Q ∈ corners .d2 L q) :
    vEmptyNoRead2D p l q K τ η Finset.univ g Q ≤
      ∑ Q' ∈ neighborhood .d2 q r Q, cubeEmpty p l q K τ η Q' g := by
  have hcard : 0 ≤ (Fintype.card (PartDraw .d2 L p l) : ℝ) := Nat.cast_nonneg _
  rw [vEmpty_eq_mean, Finset.sum_congr rfl fun Q' _ => cubeEmpty_eq K τ η Q' g, ← Finset.sum_div,
    Finset.sum_comm]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun P _ => ?_) hcard
  rw [labelEmpty_eq_sum, Finset.sum_congr rfl fun Q' _ => labelEmpty_eq_sum P K τ η g (cube q Q')]
  exact cells_sum_le hq hd K hkq hk0 hr hQ _ fun z => labelEmpty_nonneg P K τ η g _

lemma partSingleMean2D_smul_congr {s : ℝ} (hs : s * s = 1) (g : Wave .d2 L)
    (F : PartDraw .d2 L p l → Pair .d2 L → (CellIndex .d2 p → HubbardDoping.Spin.Label (Sites .d2 L)) → ℝ) :
    partSingleMean2D p l (fun η => s * g η)
        (fun P ω => F P (partRawPair P (waveToComplex fun η => s * g η) ω) ω) =
      partSingleMean2D p l g (fun P ω => F P (partRawPair P (waveToComplex g) ω) ω) := by
  unfold partSingleMean2D Law.mean
  refine Finset.sum_congr rfl fun P _ => congrArg _ (integral_congr_ae (ae_of_all _ fun ω => ?_))
  dsimp only
  rw [partSpinLabelWeight_smul P hs, partRawPair_smul P hs]

/-- Translation means of the bad charge and of the empty volume around one cube. -/
theorem mean_beta_translate (hR : 0 < R) (hq : 0 < q) (hp : CellParams L p l) (h2l : 2 * l ≤ L)
    (hd : q ∣ L) (K : Cells .d2 L R w) (hkq : K.k ∣ q) (hk0 : K.offset = 0) (τ η : ℝ)
    (Φ : Wave .d2 L) {Q : Sites .d2 L} (hQ : Q ∈ corners .d2 L q) :
    (Outside.unifSiteLaw .d2 L).mean (fun a =>
        betaNoRead2D p l q K τ η Finset.univ (translateWave a Φ) Q) ≤
      9 * ((q : ℝ) / R) ^ 2 * nuBad2D p l q K τ η Φ ∧
    (Outside.unifSiteLaw .d2 L).mean (fun a =>
        vEmptyNoRead2D p l q K τ η Finset.univ (translateWave a Φ) Q) ≤
      9 * ((q : ℝ) / R) ^ 2 * nuEmpty2D p l q K τ η Φ := by
  let ν := Outside.unifSiteLaw .d2 L
  have hs : (0 : ℝ) < ((q : ℝ) / R) ^ 2 := by positivity
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = 1 := ⟨1, rfl⟩
  have hcardN : ((neighborhood .d2 q r Q).card : ℝ) ≤ 9 := by
    have := neighborhood_card (d := .d2) (q := q) (r := r) Q
    have h9 : (neighborhood .d2 q r Q).card ≤ 9 := this.trans (by rw [hr]; decide)
    exact_mod_cast h9
  have hcor : ∀ Q' ∈ neighborhood .d2 q r Q, Q' ∈ corners .d2 L q := fun Q' h =>
    neighborhood_subset_corners hd hQ h
  have hbad : ∀ Q' ∈ corners .d2 L q, ν.mean (fun a => cubeBad p l q K τ η Q' (translateWave a Φ)) =
      ((q : ℝ) / R) ^ 2 * nuBad2D p l q K τ η Φ := by
    intro Q' hQ'
    rw [mean_translate_corner (cubeBad p l q K τ η)
      (fun s hs g => partSingleMean2D_smul_congr hs g fun P r ω =>
        Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω) r (cube q 0))
      (fun Q hQ g => (partSingleMean2D_untrunc_shift_corner hp h2l hd K hkq hk0 τ η g hQ).2) Φ hQ']
    unfold nuBad2D
    rw [← Law.mean_scale]
    exact congrArg ν.mean (funext fun a => (mul_div_cancel₀ _ hs.ne').symm)
  have hemp : ∀ Q' ∈ corners .d2 L q,
      ν.mean (fun a => cubeEmpty p l q K τ η Q' (translateWave a Φ)) =
      ((q : ℝ) / R) ^ 2 * nuEmpty2D p l q K τ η Φ := by
    intro Q' hQ'
    rw [mean_translate_corner (cubeEmpty p l q K τ η)
      (fun s hs g => partSingleMean2D_smul_congr hs g fun P r ω =>
        Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω) r (cube q 0))
      (fun Q hQ g => (partSingleMean2D_untrunc_shift_corner hp h2l hd K hkq hk0 τ η g hQ).1) Φ hQ']
    unfold nuEmpty2D
    rw [← Law.mean_scale]
    exact congrArg ν.mean (funext fun a => (mul_div_cancel₀ _ hs.ne').symm)
  have hnb : 0 ≤ nuBad2D p l q K τ η Φ := by
    have h0 := hbad Q hQ
    have h1 : 0 ≤ ν.mean (fun a => cubeBad p l q K τ η Q (translateWave a Φ)) :=
      Finset.sum_nonneg fun a _ => mul_nonneg (ν.nonnegative a) (cubeBad_nonneg K τ η Q _)
    rw [h0] at h1
    exact nonneg_of_mul_nonneg_right h1 hs
  have hne : 0 ≤ nuEmpty2D p l q K τ η Φ := by
    have h0 := hemp Q hQ
    have h1 : 0 ≤ ν.mean (fun a => cubeEmpty p l q K τ η Q (translateWave a Φ)) :=
      Finset.sum_nonneg fun a _ => mul_nonneg (ν.nonnegative a) (cubeEmpty_nonneg K τ η Q _)
    rw [h0] at h1
    exact nonneg_of_mul_nonneg_right h1 hs
  constructor
  · refine (ν.mean_le fun a _ => beta_le_cubes hq hd K hkq hk0 hr τ η (translateWave a Φ) hQ).trans ?_
    rw [Law.mean_sum, Finset.sum_congr rfl fun Q' h => hbad Q' (hcor Q' h), Finset.sum_const,
      nsmul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right hcardN (mul_nonneg hs.le hnb)
  · refine (ν.mean_le fun a _ => vEmpty_le_cubes hq hd K hkq hk0 hr τ η (translateWave a Φ) hQ).trans ?_
    rw [Law.mean_sum, Finset.sum_congr rfl fun Q' h => hemp Q' (hcor Q' h), Finset.sum_const,
      nsmul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right hcardN (mul_nonneg hs.le hne)

/-- Translation mean of the large-cell excess at one cube. -/
theorem mean_excess_translate {p₁ l₁ : ℕ} [NeZero p₁] (hR : 0 < R) (hq : 0 < q)
    (hp₁ : CellParams L p₁ l₁) (h2l₁ : 2 * l₁ ≤ L) (hd : q ∣ L) (W : Window) (Φ : Wave .d2 L)
    {Q : Sites .d2 L} (hQ : Q ∈ corners .d2 L q) :
    (Outside.unifSiteLaw .d2 L).mean (fun a => D_pos_phys p₁ l₁ q W R (translateWave a Φ) Q) =
      ((q : ℝ) / R) ^ 2 * nuD2D p₁ l₁ q W R Φ := by
  have hs : (0 : ℝ) < ((q : ℝ) / R) ^ 2 := by positivity
  rw [mean_translate_corner (fun Q g => D_pos_phys p₁ l₁ q W R g Q)
    (fun s hs g => D_pos_phys_smul W R hs g 0)
    (fun Q hQ g => D_pos_phys_translateWave hp₁ h2l₁ hd W R g hQ) Φ hQ]
  unfold nuD2D
  rw [← Law.mean_scale]
  exact congrArg (Outside.unifSiteLaw .d2 L).mean (funext fun a => (mul_div_cancel₀ _ hs.ne').symm)

end SquareTJ.Prop61Frame
