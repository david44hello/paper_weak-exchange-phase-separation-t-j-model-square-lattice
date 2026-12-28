-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.HotRegular
import Mathlib

/-! # Uniform volume price on exceptional full cells -/

@[expose] public section
noncomputable section
namespace WeakExchange.FullCharge
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open HubbardTexture (sq2)
open scoped Classical

variable {d : Dim} {L q l kc : ℕ} [NeZero L] {R w A ς ζ η μ τ : ℝ}
  {K : Cells d L R w} {I : Region d L} {P : Finset (Region d L)}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {x z : Sites d L} {p : Pair d L} {u : Spinor}

open HubbardCoexistence.Phys

def gradientFactor (d : Dim) := rhoStarConst d * ((d.toNat:ℝ) * 2^2)

def spatialFactor (d : Dim) :=
  exchangeDensity d.toNat + 64 * d.toNat * edgeCap d + 4*d.toReal

def volumeFactor (d : Dim) := gradientFactor d + 1 + spatialFactor d

lemma volumeFactor_pos (d : Dim) : 0 < volumeFactor d := by
  have := Sec1.exchangeDensity_pos d
  have := Sec1.rhoStarConst_pos d
  have := edgeCap_pos d
  have hd : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  unfold volumeFactor gradientFactor spatialFactor
  positivity

lemma vol_part_le (K : Cells d L R w) (hr : 0 < R) (hw : 0 < w)
    {Y : Region d L} (hy : Y ⊆ K.box z) : vol d R Y ≤ w^d.toNat := by
  refine le_trans (b := vol d R (K.box z)) ?_ ((K.vol_box_le hr z).trans
    (pow_le_pow_left₀ (by positivity) (by linarith) _))
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hy)) (by positivity)

/-- Discard the favorable bulk term and retain the global Lipschitz bound
on the physical retention, including steps across box faces. -/
lemma bulk_le (K : Cells d L R w) (hr : 0 < R) (hw : 2 ≤ w)
    {Y : Region d L} (hy : Y ⊆ K.box z) (I N : Region d L) :
    targetBulkEnergy d R (keepWeight R w I N) Y ≤ gradientFactor d * w^d.toNat := by
  have hρ := Sec1.rhoStarConst_pos d
  have hg : 0 ≤ gradientFactor d := by unfold gradientFactor; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (vol_part_le K hr (by linarith) hy) hg)
  unfold targetBulkEnergy vol
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc
    _ ≤ ∑ _ ∈ Y, gradientFactor d := by
      refine Finset.sum_le_sum fun x _ => le_trans (add_le_of_nonpos_left
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Sec1.exchangeDensity_pos d).le)
          (sq_nonneg _))) (mul_le_mul_of_nonneg_left ?_ hρ.le)
      have h (a : Fin d.toNat) (_ : a ∈ Finset.univ) :
          (R * (keepWeight R w I N (x + Pi.single a 1) - keepWeight R w I N x))^2 ≤
            (2:ℝ)^2 := by
        rw [← sq_abs,abs_mul,abs_of_pos hr,abs_sub_comm]
        exact pow_le_pow_left₀ (by positivity) (keepWeight_lipschitz_global hr hw I N
          (torusMaxDist_add_single_le_one x a)) 2
      simpa only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
        using Finset.sum_le_sum h
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

/-- The free-band subtraction may have either sign at small side length.
Bound its loss by volume, uniformly in the exterior partition. -/
lemma free_loss_le (K : Cells d L R w) (hr : 0 < R) (hw : 0 < w)
    (l : ℕ) (D : Region d L) (z : Sites d L) :
    -freeRate d l * vol d R (K.box z ∩ D) ≤ 4*d.toReal * w^d.toNat := by
  have hd : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hl : 4*d.toReal / (l:ℝ) ≤ 4*d.toReal := by
    by_cases hz : l = 0
    · rw [hz,Nat.cast_zero,div_zero]
      positivity
    exact div_le_self (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz)
  have hf : -freeRate d l ≤ 4*d.toReal := by
    unfold freeRate
    linarith only [hl,Sec1.exchangeDensity_pos d]
  exact mul_le_mul hf (vol_part_le K hr hw Finset.inter_subset_left)
    (by unfold vol; positivity) (by positivity)

theorem spatial_le (s : Side I τ P ι κ) (H : SpinScales d L R w ς ζ η kc)
    (hζ : 3*ζ+1/R ≤ w) (hμ : |μ - kappaConst d| ≤ 1) (hu : sq2 u = 1)
    (K : Cells d L R w) (ω : ReadSpace I τ P ι) (l : ℕ) (z : Sites d L) :
    boxSpatial K μ (freeRate d l) u I (s.nonfull K η ω) P (s.dir ς kc ω) z ≤
      spatialFactor d * w^d.toNat := by
  have hr := zero_lt_one.trans_le H.hR
  have hw : 0 < w := by linarith only [H.hw]
  have hp : highPrice d μ ≤ exchangeDensity d.toNat + 64 * d.toNat * edgeCap d :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (HotRegular.seaCap_le_sixty_four d hμ) (Nat.cast_nonneg _))
      (edgeCap_pos d).le)
  have h0 := (s.box_cap H K ω hζ hu (le_refl 0) μ z).trans
    (mul_le_mul_of_nonneg_right hp (pow_nonneg hw.le _))
  have hf := free_loss_le K hr hw l (freeBand R w I (s.nonfull K η ω) P) z
  unfold spatialFactor
  rw [add_mul]
  refine le_trans (le_of_eq ?_) (add_le_add h0 hf)
  unfold boxSpatial vol
  ring

/-- Direction-uniform bound, also valid on touching cells. The only
smallness thresholds are obtained from the measured full-cell theorem. -/
theorem volume_thresholds (d : Dim) {c : ℝ} (hw : 24 ≤ w) (hς : 0 < ς)
    (hs : ς < 1) (hc : 0 < c) (hc' : c ≤ 1/100) :
    let ζ := c/w
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 1 ≤ R₀ ∧
      ∀ {L : ℕ} [NeZero L] {R η μ : ℝ},
        R₀ ≤ R → 80*w*R ≤ (L:ℝ) → η ≤ η₀ → |μ - kappaConst d| ≤ δ →
        ∀ {kc : ℕ}, SpinScales d L R w ς ζ η kc →
        ∀ {I : Region d L} {P : Finset (Region d L)} {τ : ℝ} {ι κ : Type}
          [Fintype ι] [DecidableEq ι] [Fintype κ] (s : Side I τ P ι κ)
          (K : Cells d L R w) {u : Spinor}, sq2 u = 1 →
          ∀ (ω : ReadSpace I τ P ι) (l : ℕ) (z : Sites d L),
            (s.pair ω).eFull R η Iᶜ (K.large z) →
            s.localCost ς ζ μ η (freeRate d l) kc u K ω z ≤
              s.mass ω * (volumeFactor d * w^d.toNat) := by
  intro ζ
  have hw2 : 2 ≤ w := by linarith
  obtain ⟨η₀,δ,R₀,he,hδ,hR₀,hfull⟩ := full_measured_price d hw2 hς hs.le hc hc'
  refine ⟨η₀,min 1 δ,R₀,he,lt_min zero_lt_one hδ,hR₀,?_⟩
  intro L _ R η μ hR hL hη hμ kc H I P τ ι κ _ _ _ s K u hu ω l z hf
  obtain ⟨hm,hm'⟩ := le_min_iff.mp hμ
  have hr := zero_lt_one.trans_le H.hR
  have hζ : 3*ζ+1/R ≤ w := by
    have hz : ζ ≤ 1/200 := by
      dsimp only [ζ]
      rw [div_le_iff₀ (by linarith : 0 < w)]
      linarith
    linarith only [hz,hw,(div_le_one hr).mpr H.hR]
  have hm0 : 0 ≤ s.mass ω := nsqSide_nonneg _
  let Y := K.box z ∩ deepSites R w ζ I
  have hy : Y ⊆ K.box z ∩ away d (4*ζ*R) (Iᶜ)ᶜ :=
    Finset.inter_subset_inter_left (deep_away s.nonempty hr)
  have hmpr := hfull hR hL hη hm' H.divides H.lower H.upper s K ω z hf Y hy
  have hb := bulk_le K hr hw2 (z := z) (Y := Y) Finset.inter_subset_left I
    (s.nonfull K η ω)
  have hw' : w^(d.toNat-2) ≤ w^d.toNat :=
    pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)
  have hkeep := hmpr.trans (mul_le_mul_of_nonneg_left (add_le_add hb hw') hm0)
  have hsea := mul_le_mul_of_nonneg_left (spatial_le s H hζ hm hu K ω l z) hm0
  unfold Side.localCost Side.retention volumeFactor
  exact (add_le_add hkeep hsea).trans_eq (by ring)

end WeakExchange.FullCharge
