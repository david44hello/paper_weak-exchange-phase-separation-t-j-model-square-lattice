-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Prop61FrameRef
import Mathlib

/-!
# The kinetic budget of the reference state (`SquareTJ.Prop61FrameKin`)

A real wave with an energy close to the least one has a bounded kinetic energy and hole number per
volume. The hole number is not fixed.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Prop61Frame

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.CellSurface
open WeakExchange.GlueAverage WeakExchange.Absorb
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

local instance instDecidableEqSitesFrameKin {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L] {R : ℝ} {q : ℕ}

/-- The kinetic energy plus hole number does not change under translations. -/
lemma total_translate (R : ℝ) (g : Wave .d2 L) (t : Sites .d2 L) :
    R ^ 2 * kinetic .d2 Finset.univ (shift t g) + occupation .d2 Finset.univ (shift t g) =
      R ^ 2 * kinetic .d2 Finset.univ g + occupation .d2 Finset.univ g := by
  rw [← load_univ, ← load_univ]
  simp only [load_shift]
  exact Equiv.sum_comp (Equiv.addLeft t) (loadAt R g)

lemma kinetic_translate_eq_shift (Y : Region .d2 L) (a : Sites .d2 L) (g : Wave .d2 L) :
    kinetic .d2 Y (translateWave a g) = kinetic .d2 Y (shift a g) :=
  Finset.sum_congr rfl fun e _ => ordCost_translate_eq_shift a e.1 e.2 g

lemma occupation_translate_eq_shift (Y : Region .d2 L) (a : Sites .d2 L) (g : Wave .d2 L) :
    occupation .d2 Y (translateWave a g) = occupation .d2 Y (shift a g) := by
  rw [← sum_siteOccupation_eq, ← sum_siteOccupation_eq]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine (siteOccupation_translateWave a x g).trans ?_
  refine Eq.trans ?_ (pull_occ (Equiv.addLeft a) g x).symm
  rw [Equiv.coe_addLeft, add_comm]
  rfl

/-- Translation mean of the kinetic energy and of the hole number on `5Q`. -/
theorem mean_five_translate {B : ℝ} (hR : 0 < R) (hd : q ∣ L) (hB : 0 ≤ B) {g : Wave .d2 L}
    (h : R ^ 2 * kinetic .d2 Finset.univ g + occupation .d2 Finset.univ g ≤
      B * vol .d2 R (Finset.univ : Region .d2 L)) (Q : Sites .d2 L) :
    (Outside.unifSiteLaw .d2 L).mean (fun a => cubeKinetic .d2 R q (translateWave a g) Q +
      occupation .d2 (Absorb.fiveCube .d2 L q Q) (translateWave a g)) ≤ 25 * B * ((q : ℝ) / R) ^ 2 := by
  have h1 := fiveCube_budget (d := .d2) hR hd hB (fun t => (total_translate R g t).trans_le h) Q
  have h2 : (fun a => cubeKinetic .d2 R q (translateWave a g) Q +
      occupation .d2 (Absorb.fiveCube .d2 L q Q) (translateWave a g)) =
      fun a => cubeKinetic .d2 R q (shift a g) Q + occupation .d2 (Absorb.fiveCube .d2 L q Q) (shift a g) :=
    funext fun a => by
      unfold cubeKinetic
      rw [kinetic_translate_eq_shift, occupation_translate_eq_shift]
  rw [h2]
  refine h1.trans_eq ?_
  simp only [Dim.toNat]
  ring

omit [NeZero L] in
/-- The configuration without holes. -/
def fullConf (L : ℕ) : TJConf (Sites .d2 L) := fun _ => some 0

/-- The least energy per volume is at most the exchange density. -/
lemma least_le (hL : 4 ≤ L) (hR : 0 < R) {μ E₀ : ℝ}
    (h : IsLeast (Set.image (fun Ψ : Wave .d2 L => surfaceEnergy .d2 R μ Finset.univ Ψ)
      {Ψ : Wave .d2 L | nsq Ψ = 1}) E₀) :
    E₀ ≤ exchangeDensity Dim.d2.toNat * vol .d2 R (Finset.univ : Region .d2 L) := by
  classical
  let g : Wave .d2 L := fun η => if η = fullConf L then 1 else 0
  have hsq : ∀ η, ‖g η‖ ^ 2 = if η = fullConf L then 1 else 0 := fun η => by
    dsimp only [g]; split_ifs <;> simp
  have hn : nsq g = 1 := by
    unfold nsq
    rw [Finset.sum_congr rfl fun η _ => hsq η, Finset.sum_ite_eq' Finset.univ (fullConf L)]
    simp
  have hzero : ∀ (x : Sites .d2 L) (η : TJConf (Sites .d2 L)), η x = none → g η = 0 := by
    intro x η hx
    dsimp only [g]
    rw [ite_eq_right]
    rintro rfl
    simp [fullConf] at hx
  have hk : kinetic .d2 (Finset.univ : Region .d2 L) g = 0 := by
    refine Finset.sum_eq_zero fun e he => Finset.sum_eq_zero fun η _ => ?_
    split_ifs with h1 h2
    · rw [hzero e.1 η h1]; simp
    · have h3 : swapAt e.1 e.2 η e.2 = none := by rw [Crossover.swapAt_snd]; exact h1
      rw [hzero e.1 η h1, hzero e.2 _ h3]; simp
    · rfl
  have ho : 0 ≤ occupation .d2 (Finset.univ : Region .d2 L) g :=
    Finset.sum_nonneg fun η _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have ho' : occupation .d2 (Finset.univ : Region .d2 L) g = 0 := by
    rw [← sum_siteOccupation_eq]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun η _ => ?_
    split_ifs with h1
    · rw [hzero x η h1]; simp
    · rfl
  have hs : 0 ≤ singlets .d2 (Finset.univ : Region .d2 L) g := by
    unfold singlets
    refine div_nonneg (Finset.sum_nonneg fun e _ => ?_) (by norm_num)
    rw [Tensor.qf_singletMat]
    exact Finset.sum_nonneg fun η _ => by split_ifs <;> positivity
  have hle := h.2 ⟨g, hn, rfl⟩
  dsimp only at hle
  have hb : boundary .d2 L Finset.univ = ∅ := by simp [boundary]
  rw [surface_local_eq .d2 hL, hb, Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul, zero_div,
    sub_zero, localGrand, hn, mul_one, hk, ho', mul_zero, mul_zero, sub_zero, zero_add] at hle
  refine hle.trans ?_
  unfold vol
  rw [← mul_div_assoc]
  exact sub_le_self _ (div_nonneg hs (by positivity))

/-- **Kinetic budget** of a wave near the least energy. The number `B` depends only on the slope
bound. -/
theorem reference_budget : ∃ B R₀ : ℝ, 0 < B ∧ 1 ≤ R₀ ∧
    ∀ {L q : ℕ} [NeZero L] {R μ E₀ : ℝ}, R₀ ≤ R → 4 ≤ L → 0 < q → q ∣ L → 1 ≤ (q : ℝ) / R →
      0 ≤ μ → μ ≤ kappaConst .d2 + 1 →
      IsLeast (Set.image (fun Ψ : Wave .d2 L => surfaceEnergy .d2 R μ Finset.univ Ψ)
        {Ψ : Wave .d2 L | nsq Ψ = 1}) E₀ →
      ∀ g : Wave .d2 L, nsq g = 1 → surfaceEnergy .d2 R μ Finset.univ g ≤
        E₀ + vol .d2 R (Finset.univ : Region .d2 L) →
      R ^ 2 * kinetic .d2 Finset.univ g + occupation .d2 Finset.univ g ≤
        B * vol .d2 R (Finset.univ : Region .d2 L) := by
  have hκ := Sec1.kappaConst_pos .d2
  let e : ℝ := 1 / (2 * (kappaConst .d2 + 1))
  have he : 0 < e := by positivity
  obtain ⟨C, R₀, hC, hR₀, hocc⟩ := occupation_cube_eps .d2 he
  let M := kappaConst .d2 + 1
  refine ⟨2 * (3 + M * C) * (1 + e) + C, R₀, by positivity, hR₀, ?_⟩
  intro L q _ R μ E₀ hR hL hq hd hs hμ hμ' hE g hn hg
  have hr : 0 < R := by linarith
  let V := vol .d2 R (Finset.univ : Region .d2 L)
  have hV : 0 < V := volume_pos .d2 L hr
  have hE0 := least_le hL hr hE
  have hsin : singlets .d2 Finset.univ g / R ^ Dim.d2.toNat ≤ 2 * V := by
    have h1 := div_le_div_of_nonneg_right (singlets_bound (d := .d2) hL hn)
      (by simp only [Dim.toNat]; positivity : 0 ≤ R ^ Dim.d2.toNat)
    refine h1.trans_eq ?_
    rw [mul_div_assoc]; rfl
  have hb : boundary .d2 L Finset.univ = ∅ := by simp [boundary]
  have hen := hg
  rw [surface_local_eq .d2 hL, hb, Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul, zero_div,
    sub_zero, localGrand, hn, mul_one] at hen
  have hbg : exchangeDensity Dim.d2.toNat * ((Finset.univ : Region .d2 L).card : ℝ) /
      R ^ Dim.d2.toNat = exchangeDensity Dim.d2.toNat * V := mul_div_assoc _ _ _
  rw [hbg] at hen
  -- The hole number is small against the kinetic energy up to a multiple of the volume.
  have hnum : occupation .d2 Finset.univ g ≤ e * (R ^ 2 * kinetic .d2 Finset.univ g) + C * V := by
    have hqL : q ≤ L := Nat.le_of_dvd (NeZero.pos L) hd
    have hcov : (corners .d2 L q).biUnion (cube q) = Finset.univ := GluePrice.corners_biUnion_cube hq
    have hdis := GluePrice.corners_cube_pairwiseDisjoint (d := .d2) (L := L) hq hd
    have h1 : occupation .d2 Finset.univ g = ∑ Q ∈ corners .d2 L q, occupation .d2 (cube q Q) g := by
      rw [← sum_siteOccupation_eq, ← hcov, Finset.sum_biUnion hdis]
      exact Finset.sum_congr rfl fun Q _ => sum_siteOccupation_eq _ _
    have h2 : ∑ Q ∈ corners .d2 L q, kinetic .d2 (cube q Q) g ≤ kinetic .d2 Finset.univ g := by
      unfold kinetic
      rw [← Finset.sum_biUnion]
      · exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.biUnion_subset.mpr fun Q _ => Crude.bonds_mono (Finset.subset_univ _))
          fun e' _ _ => Finset.sum_nonneg fun _ _ => Exclusion.ordTerm_nonneg _ _ _ _ _
      · intro Q₁ h₁ Q₂ h₂ hne
        refine Finset.disjoint_left.mpr fun e' he₁ he₂ => ?_
        exact Finset.disjoint_left.mp (hdis h₁ h₂ hne)
          (Finset.mem_product.mp (Finset.mem_filter.mp he₁).1).1
          (Finset.mem_product.mp (Finset.mem_filter.mp he₂).1).1
    have h3 : ∑ _Q ∈ corners .d2 L q, C * ((q : ℝ) / R) ^ Dim.d2.toNat * nsq g = C * V := by
      rw [Finset.sum_const, nsmul_eq_mul, hn, mul_one]
      have := GlueCov2D.card_corners_mul_s1_sq (L := L) hr hq hd
      simp only [Dim.toNat]
      calc _ = C * (((corners .d2 L q).card : ℝ) * ((q : ℝ) / R) ^ 2) := by ring
        _ = _ := by rw [this]
    rw [h1, ← h3]
    refine (Finset.sum_le_sum fun Q _ => hocc (by omega) hqL hR hs Q g).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h2 (sq_nonneg R)) he.le) le_rfl
  let K := R ^ 2 * kinetic .d2 Finset.univ g
  let n := occupation .d2 Finset.univ g
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Exclusion.ordTerm_nonneg _ _ _ _ _)
  have hn0 : 0 ≤ n := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hMe : M * e = 1 / 2 := by dsimp only [M, e]; field_simp
  have hμn : μ * n ≤ 1 / 2 * K + M * C * V := by
    have h1 : μ * n ≤ M * n := mul_le_mul_of_nonneg_right hμ' hn0
    have h2 : M * n ≤ M * (e * K + C * V) := mul_le_mul_of_nonneg_left hnum (by positivity)
    have h3 : M * (e * K + C * V) = (M * e) * K + M * C * V := by ring
    rw [h3, hMe] at h2
    exact h1.trans h2
  have hK2 : K ≤ 2 * (3 + M * C) * V := by
    dsimp only [K, n, V] at *
    linarith only [hen, hsin, hE0, hμn]
  have hfin : K + n ≤ (1 + e) * K + C * V := by
    have : n ≤ e * K + C * V := hnum
    linarith
  calc K + n ≤ (1 + e) * K + C * V := hfin
    _ ≤ (1 + e) * (2 * (3 + M * C) * V) + C * V :=
      add_le_add (mul_le_mul_of_nonneg_left hK2 (by positivity)) le_rfl
    _ = _ := by ring

end SquareTJ.Prop61Frame
