-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointLeaf
public import WeakExchange.CellSurface
import Mathlib

/-! # A cofinal choice of aligned scales for the three main conclusions

A sufficiently large power of two accommodates both the Whitney period and a
cell side between wR/8 and wR/4. This uses a choice of the base width within a
factor of two. It does not assert divisibility on a prescribed arbitrary grid. -/

@[expose] public section
noncomputable section
namespace WeakExchange
open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface

def LeafFor (period : ℝ → ℝ → ℕ → Prop) (d : Dim) : Prop :=
  ∃ b₀ c : ℝ, 0 < b₀ ∧ b₀ < 1 / 8 ∧ 0 < c ∧
    ∀ b : ℝ, 0 < b → b ≤ b₀ →
    ∃ (M : ℕ) (s₀ δ : ℝ), 3 ≤ M ∧ 1 ≤ s₀ ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧
    ∀ S : ℝ, s₀ ≤ S → ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ J : ℝ, 0 < J →
      R₀ ≤ polaronR d (4 / J) →
      ∀ q : ℕ, 0 < q → period (polaronR d (4 / J)) δ q →
        width d J q ∈ Set.Icc s₀ S →
        ∀ m : ℝ, Supports (energy d J) (cutoff d J (8 * b)) m →
          LeafBound d J (8 * b) m (gain d J b c q) q M

def dyadicPeriod (R δ : ℝ) (q : ℕ) :=
  CorrectPeriod R δ q ∧ ∃ j : ℕ, q = 2^j

lemma choose_dyadic_period {R δ s : ℝ} (hR : 0 < R) (hδ : δ ≤ 1/2)
    (hbig : 1 ≤ δ * R) (hs : 1 ≤ s) :
    ∃ q : ℕ, 0 < q ∧ dyadicPeriod R δ q ∧ (q:ℝ) / R ∈ Set.Icc s (2*s) := by
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near hbig (by norm_num : (1:ℝ) < 2)
  have hδs : δ*R ≤ s*R := mul_le_mul_of_nonneg_right (by linarith) hR.le
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near (hbig.trans hδs) (by norm_num : (1:ℝ) < 2)
  have hkj : k ≤ j := by
    by_contra! h
    exact (hk.trans hδs).not_gt (hj'.trans_le (pow_le_pow_right₀ (by norm_num) h))
  refine ⟨2^(j+1),by positivity,⟨⟨k,hk,hk',pow_dvd_pow 2 (Nat.succ_le_succ hkj)⟩,
    ⟨j+1,rfl⟩⟩,?_⟩
  rw [Set.mem_Icc,le_div_iff₀ hR,div_le_iff₀ hR]
  push_cast
  exact ⟨hj'.le,by rw [pow_succ]; linarith⟩

theorem dyadic_cells (d : Dim) {L q : ℕ} [NeZero L] {R w ρ : ℝ}
    (hp : dyadicPeriod R ρ q) (hL : q ∣ L) (hwR : 8 ≤ w * R) (hq : w * R ≤ (q:ℝ)) :
    ∃ K : Cells d L R w, K.k ∣ q ∧ K.offset = 0 := by
  obtain ⟨j,_,hlo,hhi⟩ := CellSurface.exists_dyadic_cellSide hwR
  obtain ⟨a,rfl⟩ := hp.2
  have hle : 2^(j+1) ≤ 2^a := by
    have hnat : (2:ℕ)^(j+1) ≤ 2^a := by
      exact_mod_cast (hhi.trans (by linarith : w*R/4 ≤ ((2^a:ℕ):ℝ)))
    exact hnat
  have hja : j+1 ≤ a := by
    by_contra! h
    exact hle.not_gt (pow_lt_pow_right₀ (by norm_num) h)
  have hd := pow_dvd_pow (2:ℕ) hja
  exact ⟨⟨2^(j+1),by positivity,hd.trans hL,⟨hlo,hhi⟩,0⟩,hd,rfl⟩

theorem joint_of_dyadic (d : Dim) (hl : LeafFor dyadicPeriod d) : JointLaw d := by
  obtain ⟨b₀,c,hb₀,hmax,hc,hf⟩ := hl
  apply joint_of_small_deficits d (show 0 < 8*b₀ by positivity)
  intro ν hp hu hn
  let b := ν/8
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ b₀ := by unfold b; linarith
  have heq : ν = 8*b := by unfold b; ring
  have hsmall := hb'.trans_lt hmax
  obtain ⟨M,s₀,δ,hM,hs,hd,hd',hleaf⟩ := hf b hb hb'
  have hg : 0 < halfGain d b c := by unfold halfGain; positivity
  obtain ⟨s₁,_,hcost⟩ := smallCharges_threshold d b hb M hg
  let S := max s₀ s₁
  have hsl : s₀ ≤ S := le_max_left _ _
  have hsr : s₁ ≤ S := le_max_right _ _
  obtain ⟨R₀,hR₀,hfloor⟩ := hleaf (2*S) (by linarith)
  have he : ∀ᶠ J : ℝ in 𝓝[>] 0, max R₀ (1/δ) ≤ polaronR d (4/J) :=
    (large_length d).eventually_ge_atTop _
  obtain ⟨τ,hτ,ht⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  refine ⟨min τ 1,lt_min hτ zero_lt_one,?_⟩
  intro J hj hj'
  have hJ := hj'.trans (min_le_right _ _)
  have hR := ht (show J ∈ Set.Ioc 0 τ from ⟨hj,hj'.trans (min_le_left _ _)⟩)
  have hr := polaronR_pos d (show 0 < 4/J by positivity)
  have hbig : 1 ≤ δ * polaronR d (4/J) := by
    rw [mul_comm, ← div_le_iff₀ hd]
    exact (le_max_right _ _).trans hR
  obtain ⟨q,hq,hperiod,hqS⟩ := choose_dyadic_period hr hd' hbig (hs.trans hsl)
  have hx := cutoff_interior d hj hJ hp hu
  have hthermo := thermodynamic d hj
  obtain ⟨m,hm⟩ := support_exists hthermo.2.1 hx
  have hbound : R₀ ≤ polaronR d (4/J) := (le_max_left _ _).trans hR
  rw [heq] at hx hm ⊢
  have hfloor' := hfloor J hj hbound q hq hperiod ⟨hsl.trans hqS.1,hqS.2⟩ m hm
  have hpay := gain_pos d hj hb hc hq
  rw [← readPayment_halfGain] at hfloor' hpay
  exact ⟨hthermo.1,spatial_of_leaf_bound hj (hR₀.trans hbound) hb hsmall hq
    (by omega : 1 ≤ M) (hcost _ (hsr.trans hqS.1)) hpay hx hm hfloor'⟩

theorem three_dimensional_of_dyadic_leaf (hl : LeafFor dyadicPeriod .d3) :
    JointLaw .d3 ∧ AffineLaw .d3 ∧ LimitingLaw .d3 := by
  have h := joint_of_dyadic .d3 hl
  refine ⟨h,?_,limitingLaw_of_joint h⟩
  intro ν hp hu
  obtain ⟨Jν,hJ,hj⟩ := h ν hp hu
  exact ⟨Jν,hJ,fun J h₁ h₂ => (hj J h₁ h₂).2.1⟩

end WeakExchange
