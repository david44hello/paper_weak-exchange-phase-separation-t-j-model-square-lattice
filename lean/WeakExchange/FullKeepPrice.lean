-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullKeepRows
import Mathlib

/-! # The retained one-body price on full cells, including hot cells -/

@[expose] public section
noncomputable section
namespace WeakExchange.TruncatedPair.FullKeep
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice HotCubes

variable {d : Dim} {L : ℕ} [NeZero L] {R w ζ ς η μ : ℝ} {kc : ℕ}
  {I Y : Region d L} {x y : Sites d L}

lemma collarPhi_eq (hi : I.Nonempty) (hx : x ∈ Iᶜ) (R w : ℝ) (N : Region d L) :
    collarPhi R w I N x = keepWeight R w I N x := by
  simp only [collarPhi, ite_eq_left hx, intDist_eq hi, g_eq]
  rfl

lemma weight_eq (hi : I.Nonempty) (hx : x ∈ Iᶜ) (R w : ℝ) (N S₀ : Region d L) :
    weight R w I N S₀ x = keepWeight R w I N x * globalChiS R S₀ x := by
  rw [weight, collarPhi_eq hi hx, HotNearQ.interiorCutoff_eq_globalChiS, mul_comm]

lemma weight_mem_Icc (hi : I.Nonempty) (R w : ℝ) (N S₀ : Region d L) (x : Sites d L) :
    weight R w I N S₀ x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ Iᶜ
  · rw [weight_eq hi hx]
    have hk := keepWeight_mem_Icc R w I N x
    have hc := globalChiS_mem_Icc R S₀ x
    exact ⟨mul_nonneg hk.1 hc.1, (mul_le_of_le_one_right hk.1 hc.2).trans hk.2⟩
  · simp [weight, collarPhi, hx]

/-- Both endpoints are exterior. No restriction on the non-full set or the hot set
is needed for the uniform constant 2 + 3π/2. -/
theorem weight_step (hi : I.Nonempty) (hR : 0 < R) (hw : 2 ≤ w)
    (N S₀ : Region d L) (hx : x ∈ Iᶜ) (hy : y ∈ Iᶜ) (hadj : torusMaxDist x y ≤ 1) :
    |R * (weight R w I N S₀ y - weight R w I N S₀ x)| ≤ hotKeepLipConst := by
  rw [abs_mul, abs_of_pos hR, abs_sub_comm, weight_eq hi hx, weight_eq hi hy]
  have hp := abs_mul_sub_mul_le_of_Icc (keepWeight_mem_Icc R w I N x) (globalChiS_mem_Icc R S₀ y)
    (b₁ := globalChiS R S₀ x) (a₂ := keepWeight R w I N y)
  refine (mul_le_mul_of_nonneg_left hp hR.le).trans ?_
  rw [mul_add]
  exact add_le_add (keepWeight_lipschitz_global hR hw I N hadj)
    (globalChiS_lipschitz_step hR S₀ hadj)

theorem weight_lipschitz (hi : I.Nonempty) (hR : 0 < R) (hw : 2 ≤ w)
    (hζR : 1 ≤ ζ*R) (hY : Y ⊆ away d ((7/2)*ζ*R) I) (N S₀ : Region d L)
    (a : Fin d.toNat) (x : Sites d L) (hx : x ∈ Y) :
    |R * (weight R w I N S₀ (x + Pi.single a 1) - weight R w I N S₀ x)| ≤
      hotKeepLipConst := by
  obtain ⟨hx₀,hx₁⟩ := endpoints hζR (hY hx)
  exact weight_step hi hR hw N S₀ (exterior hζR hx₀) (exterior hζR (hx₁ a))
    (torusMaxDist_add_single_le_one x a)

/-- A single choice of thresholds works for all cells, all exterior subsets
at depth 3.5ζ and all choices of the two cutoff sets. -/
def Bound (d : Dim) (L : ℕ) [NeZero L] (R w ς ζ η μ : ℝ) (kc : ℕ) : Prop :=
  ∀ (K : Cells d L R w) (z : Sites d L) (p : Pair d L), p.full R η (K.large z) →
    ∀ (I N S₀ Y : Region d L), I.Nonempty → Y ⊆ K.box z ∩ away d ((7/2)*ζ*R) I →
      farPrice R μ (retained R w ς kc I N S₀ p) Y ≤
        targetBulkEnergy d R (weight R w I N S₀) Y + w^(d.toNat-2)

/-- Section 15 full cells. Apply Lemma 12.3 to the whole torus, where the
auxiliary depth condition is vacuous. The actual exterior factor is recovered
by row equality, with the original Whitney parameters throughout. -/
theorem thresholds (d : Dim) (hw : 2 ≤ w) (hς : 0 < ς) (hs : ς ≤ 1)
    (hζ : 0 < ζ) (hζw : ζ*w ≤ 1/100) :
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 1 ≤ R₀ ∧
      ∀ {L : ℕ} [NeZero L] {R η μ : ℝ}, R₀ ≤ R → 80*w*R ≤ (L:ℝ) →
        η ≤ η₀ → |R^2*μ - kappaConst d| ≤ δ → ∀ {kc : ℕ}, 2^kc ∣ L →
        ς*ζ*R/2 ≤ ((2^kc : ℕ) : ℝ) → ((2^kc : ℕ) : ℝ) ≤ ς*ζ*R →
        Bound d L R w ς ζ η μ kc := by
  have hw₀ : 0 < w := by linarith
  obtain ⟨η₀,δ,R₀,hη₀,hδ,hR₀,h⟩ := Pair.full_lemma_12_3 d hw hς hs (mul_pos hζ hw₀)
    hζw hotKeepLipConst_nonneg (ϑ := WeakExchange.textureCutoff) (fun _ h => textureCutoff_eq_one h)
  rw [mul_div_cancel_right₀ ζ hw₀.ne'] at h
  refine ⟨η₀,δ,R₀,hη₀,hδ,hR₀,?_⟩
  intro L _ R η μ hR hL hη hμ kc hd hl hu K z p hf I N S₀ Y hi hY
  have hr := zero_lt_one.trans_le (hR₀.trans hR)
  have hζR : 1 ≤ ζ*R := by
    have ha : (1:ℝ) ≤ ((2^kc : ℕ) : ℝ) := by
      exact_mod_cast (one_le_pow₀ (by decide : (1:ℕ) ≤ 2) (n := kc))
    exact (ha.trans hu).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hζ.le hs) hr.le)
  obtain ⟨_,_,_,he⟩ := h hR hL hη hμ hd hl hu p K z Finset.univ hf
  have hY' : Y ⊆ K.box z ∩ away d (4*ζ*R) (Finset.univ : Region d L)ᶜ :=
    fun x hx => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hY hx)).1, away_univ_compl _ x⟩
  have ha := hY.trans Finset.inter_subset_right
  rw [farPrice_eq hς hs hd hu hζR ha]
  exact he Y hY' (weight R w I N S₀) (weight_mem_Icc hi R w N S₀)
    (weight_lipschitz hi hr hw hζR ha N S₀)

/-- Version with the closed near layer removed, as in the far kinetic split. -/
theorem Bound.outside (hb : Bound d L R w ς ζ η μ kc) (K : Cells d L R w)
    (z : Sites d L) (p : Pair d L) (hf : p.full R η (K.large z))
    (hi : I.Nonempty) (N S₀ : Region d L)
    (hY : Y ⊆ K.box z ∩ (Iᶜ \ thicken d ((7/2)*ζ*R) I)) :
    farPrice R μ (retained R w ς kc I N S₀ p) Y ≤
      targetBulkEnergy d R (weight R w I N S₀) Y + w^(d.toNat-2) := by
  refine hb K z p hf I N S₀ Y hi ?_
  intro x hx
  obtain ⟨hk,he⟩ := Finset.mem_inter.mp (hY hx)
  refine Finset.mem_inter.mpr ⟨hk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy => ?_⟩⟩
  exact le_of_not_ge fun h => (Finset.mem_sdiff.mp he).2
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,h⟩)

end WeakExchange.TruncatedPair.FullKeep
