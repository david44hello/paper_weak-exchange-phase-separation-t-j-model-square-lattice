-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.DyadicPaths
public import WeakExchange.Crude
public import WeakExchange.WhitneyTexture
import Mathlib

/-! # Lemma 9.2 for the very kernel used by the texture rows -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply

open HubbardCoexistence HubbardFerro HubbardSurface Whitney Crude

variable {d : Dim} {L kc l : ℕ} [NeZero L] {ς : ℝ} {I : Region d L}

/-- Use the integer-shift family directly. In particular no extra period
divisibility is needed to change the parameterization of the shifts. -/
theorem kernel_family (hL : 2^kc ∣ L) (hς : 0 < ς) (hs : ς ≤ 1/6) (hI : I.Nonempty) :
    Paths.WhitneyCubeFamily d L Iᶜ (whitneyScale ς kc I) ς 4 (dyadicShifts d kc)
      (whitneyCubes d L ς kc Iᶜ) := by
  have hs' : ς ≤ 1 := by linarith
  have hc : Iᶜᶜ.Nonempty := by rwa [compl_compl]
  refine ⟨dyadicShifts_nonempty _ _, hς.le, hs, by norm_num, fun _ _ _ hw =>
    whitneyCubes_subset hw, fun u _ => whitneyCubes_pairwiseDisjoint hL _ u,
    fun _ _ _ hx => exists_whitneyCube_of_mem hx, ?_, ?_, ?_⟩
  · intro u _ W hw
    obtain ⟨k,hk,hg,ha⟩ := whitneyCubes_mem_dyadicGrid hw
    obtain ⟨a,_,he⟩ := Finset.mem_image.mp hg
    refine ⟨2^k, a + shiftSite u, Nat.one_le_two_pow,
      Nat.le_of_dvd (NeZero.pos L) ((Nat.pow_dvd_pow 2 hk).trans hL), he.symm, ?_, ?_⟩
    · intro hq x hx p hp
      have hk0 : k ≠ 0 := by rintro rfl; simp at hq
      exact (ha.2.resolve_left hk0) x hx p (Finset.mem_compl.mpr hp)
    · intro x hx
      simpa only [compl_compl] using whitney_level_bounds hς hs' hL hc hw hk hg hx
  · intro x _ y _
    linarith [(abs_le.mp (abs_whitneyScale_sub_le hς.le kc I x y)).1]
  · intro e he
    obtain ⟨hxy,ha⟩ := Finset.mem_filter.mp he
    have hx := (Finset.mem_product.mp hxy).1
    have hp := lemma_9_1_c hς hs' hL hc hx ha
    simpa only [compl_compl, sepProb, sepShifts, whitneySeparated, not_exists,
      not_and] using hp

theorem kernel_average {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (hL : 2^kc ∣ L) (ς : ℝ) (E : Region d L) (F : Sites d L → H) (x : Sites d L) :
    Paths.whitneyAvg (dyadicShifts d kc) (whitneyCubes d L ς kc E) F x =
      avgOp E (whitneyKernel d L ς kc E) F x := by
  rw [whitney_application]
  unfold Paths.whitneyAvg whitneyS
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hx : x ∈ E
  · obtain ⟨W, hw, hxw⟩ := exists_whitneyCube_of_mem (ς := ς) (kc := kc) (u := u) hx
    rw [Paths.cubeProj_eq_cubeMean (whitneyCubes_pairwiseDisjoint hL E u) hw hxw,
      whitneyProj_of_mem hL hw F hxw]
    rfl
  · rw [Paths.cubeProj_eq_zero_of_notMem (fun _ hw => whitneyCubes_subset hw) hx,
      whitneyProj_eq_zero_of_notMem F hx]

/-- A single coefficient for all three terms and for the support radius. -/
def pathConst (d : Dim) : ℝ :=
  max 3 (max (Paths.dyadicPathFreeConst d 4)
    (max (Paths.dyadicPathMarkConst d 4) (Paths.dyadicPathWallConst d 4)))

lemma three_le_pathConst (d : Dim) : 3 ≤ pathConst d := le_max_left _ _

private lemma enlarge {α : Type*} {S T : Finset α} {f g : α → ℝ} {c k : ℝ}
    (hsub : S ⊆ T) (h : ∀ a ∈ S, f a ≤ g a) (hg : ∀ a, 0 ≤ g a)
    (hc : 0 ≤ c) (hck : c ≤ k) :
    c * ∑ a ∈ S, f a ≤ k * ∑ a ∈ T, g a := by
  have hs := (Finset.sum_le_sum h).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => hg a))
  exact (mul_le_mul_of_nonneg_left hs hc).trans
    (mul_le_mul_of_nonneg_right hck (Finset.sum_nonneg fun a _ => hg a))

/-- The deterministic stopped-path bound with the exact three supports
and the common coefficient required by the crude estimate. -/
theorem paths {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (hL : 2^kc ∣ L) (hL2 : 2 ≤ L) (hl : 1 ≤ l) (hς : 0 < ς) (hs : ς ≤ 1/6)
    (hI : I.Nonempty) {U : Region d L} (hu : U ⊆ Iᶜ)
    (stop : Sites d L → Prop) [DecidablePred stop]
    (wall : Sites d L → Sites d L → Prop) [DecidableRel wall]
    (hsp : Paths.HasWallSpacing l wall)
    (F : Sites d L → H) (hz : ∀ x ∈ Iᶜ, stop x → F x = 0)
    (f : Sites d L → Sites d L → ℝ) (m : Sites d L → ℝ) (w : Sites d L → Sites d L → ℝ)
    (hf : ∀ x y, 0 ≤ f x y) (hm : ∀ x, 0 ≤ m x) (hw : ∀ x y, 0 ≤ w x y)
    (hfree : ∀ e, Paths.IsFreeBond (torusGraph d.toNat L) Iᶜ stop wall e →
      ‖F e.1 - F e.2‖ ^ 2 ≤ f e.1 e.2)
    (hmark : ∀ x, Paths.IsMarkedSite (torusGraph d.toNat L) Iᶜ stop F x →
      ‖F x‖ ^ 2 ≤ m x)
    (hwall : ∀ e, Paths.IsWallBond (torusGraph d.toNat L) Iᶜ stop wall e →
      ‖F e.1 - F e.2‖ ^ 2 ≤ w e.1 e.2) :
    let near := withinWhitney d ς kc I (pathConst d) U
    let SF := avgOp Iᶜ (whitneyKernel d L ς kc Iᶜ) F
    ∑ e ∈ bonds d L U, ‖SF e.1 - SF e.2‖ ^ 2 ≤
      pathConst d * ((∑ e ∈ (bonds d L Iᶜ).filter (fun e => near e.1 ∧ near e.2), f e.1 e.2) +
        (∑ x ∈ Iᶜ.filter near, (1 / whitneyScale ς kc I x) * m x) +
        (∑ e ∈ (bonds d L Iᶜ).filter (fun e => wall e.1 e.2 ∧ near e.1),
          (1 / whitneyScale ς kc I e.1 + 1 / (l : ℝ)) * w e.1 e.2)) := by
  intro near SF
  let Y := Paths.pathNeighborhood d Iᶜ U (whitneyScale ς kc I)
  have hn (x) (hx : x ∈ Y) : near x := by
    obtain ⟨_,u,hu',he,_⟩ := Finset.mem_filter.mp hx
    exact ⟨u,hu',he.trans (mul_le_mul_of_nonneg_right (three_le_pathConst d)
      (whitneyScale_pos ς kc I u).le)⟩
  have hb (e) (he : e ∈ bonds d L Y) : near e.1 ∧ near e.2 := by
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    exact ⟨hn _ hx,hn _ hy⟩
  have hbe (e) (hp : Paths.IsAllowedBond (torusGraph d.toNat L) Iᶜ stop e) :
      e ∈ bonds d L Iᶜ :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1,hp.2.1⟩,hp.2.2.1⟩
  have hp := Paths.whitneyAvg_grad_sq_le hL2 hl hu (kernel_family hL hς hs hI)
    stop wall hsp F hz
  simp only [kernel_average hL] at hp
  refine hp.trans ?_
  rw [mul_add, mul_add]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine enlarge ?_ (fun e he => hfree e (Finset.mem_filter.mp he).2)
      (fun e => hf e.1 e.2) (by unfold Paths.dyadicPathFreeConst; positivity)
      ((le_max_left _ _).trans (le_max_right _ _))
    intro e he
    obtain ⟨he,hp⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hbe e hp.1,hb e he⟩
  · refine enlarge ?_ ?_ ?_ (by unfold Paths.dyadicPathMarkConst; positivity)
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · intro x hx
      obtain ⟨hy,hx⟩ := Paths.mem_markedSites.mp hx
      exact Finset.mem_filter.mpr ⟨hx.1,hn _ hy⟩
    · intro x hx
      exact mul_le_mul_of_nonneg_left (hmark x (Paths.mem_markedSites.mp hx).2)
        (one_div_nonneg.mpr (whitneyScale_pos ς kc I x).le)
    · exact fun x => mul_nonneg (one_div_nonneg.mpr (whitneyScale_pos ς kc I x).le) (hm x)
  · refine enlarge ?_ ?_ ?_ (by unfold Paths.dyadicPathWallConst; positivity)
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · intro e he
      obtain ⟨he,hp⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨hbe e hp.1,hp.2,(hb e he).1⟩
    · intro e he
      have := whitneyScale_pos ς kc I e.1
      exact mul_le_mul_of_nonneg_left (hwall e (Finset.mem_filter.mp he).2) (by positivity)
    · intro e
      have := whitneyScale_pos ς kc I e.1
      exact mul_nonneg (by positivity) (hw _ _)

end WeakExchange.CrudeApply
