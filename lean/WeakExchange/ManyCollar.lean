-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueCost
public import WeakExchange.Cut
import Mathlib

/-! # From the many-body comparison to the physical collar -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

variable {d : Dim} {L q : ℕ} [NeZero L] {R w : ℝ}

/-- The comparison from Proposition 7.1 at a fixed volume.
The surface pressure pL uses the internal-bond convention. -/
def GlueComparison (q : ℕ) (R w m pL δ C₁ Cw νe νb : ℝ)
    (O : Region d L) (ρ : Law (Region d L)) (f : Wave d L)
    (E γ : Sites d L → ℝ) : Prop :=
  let s := (q:ℝ)/R
  (-pL) * ρ.mean (vol d R) - δ * vol d R (Finset.univ : Region d L) -
    (∑ z ∈ surfaceCubes d q O, glueCost d s w C₁ Cw νe νb E γ z) ≤
      ρ.mean (fun I => surfaceEnergy d R m I f)

lemma surface_le_local (d : Dim) (hL : 4 ≤ L) (hR : 0 < R) (m : ℝ)
    (f : Wave d L) (Y : Region d L) :
    surfaceEnergy d R m Y f ≤ localGrand d R m Y f := by
  rw [surface_local_eq d hL]
  apply sub_le_self
  have := Sec1.exchangeDensity_pos d
  have hd := Sec1.dim_toReal_pos d
  have hn := nsq_nonneg f
  positivity

/-- Proposition 5.1 at finite volume. The price per volume is the sum
of the trial-state tolerance and the pressure error. The expected
volume of the surface placement is assumed to equal that of O. -/
theorem many_collar (d : Dim) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
      ∀ {ι : Type} [Fintype ι] (π : Law ι) {L q : ℕ} [NeZero L] (D : Grid d L q)
      {R w : ℝ} (K : Cells d L R w) (labeled : ι → Pair d L) (Ω : ι → Region d L)
      (b η C₁ C₂ Cw νe νb : ℝ) (kin : Sites d L → ℝ)
      (O : Region d L) (ρ : Law (Region d L)) (f : Wave d L) (m pL p δ ξ : ℝ),
      4 ≤ L → (∀ i, 0 < π.weight i → Ω i ⊆ (labeled i).Ω) →
      0 < R → 1 ≤ w → w ≤ 3 * ((q:ℝ)/R) → 0 ≤ b → 0 ≤ η → η ≤ b →
      0 ≤ C₁ → 0 ≤ Cw → νe ≤ 16*b → Cw*νb ≤ 1/w →
      0 ≤ ξ → pL ≤ p + ξ → ρ.mean (vol d R) = vol d R O →
      let T := neighborCover d q (surfaceCubes d q O)
      let s := (q:ℝ)/R
      let γ := K.physicalCharge π labeled Ω η C₂ q kin
      let E := fun z => π.mean fun i =>
        K.rawEmptyVolume η (labeled i) (Ω i) (enlarged d L q z)
      (∀ i, 0 < π.weight i → ∀ x ∈ T, 1-b ≤ (labeled i).cubeOcc D R x) →
      GlueComparison (d := d) q R w m pL δ C₁ Cw νe νb O ρ f E γ →
      -p * vol d R O - (δ+ξ) * vol d R (Finset.univ : Region d L) -
        collarPayment d s w b ((C₁+1)*(1+(B+16))) ((C₁+1)*C*3^d.toNat + Cw)
          T (fun z => min (γ z) (s^d.toNat)) ≤
      ρ.mean (fun I => localGrand d R m I f) := by
  obtain ⟨B,C,hB,hC,hsum⟩ := glue_total d
  refine ⟨B,C,hB,hC,?_⟩
  intro ι _ π L q _ D R w K labeled Ω b η C₁ C₂ Cw νe νb kin O ρ f m pL p δ ξ
    hL hΩ hR hw hw' hb hη hη' h₁ hwc hoe hob hξ hp hv T s γ E hocc hj
  have ht := hsum π D K labeled Ω b η C₁ C₂ Cw νe νb kin O hΩ hR hw hw' hb hη hη'
    h₁ hwc hoe hob hocc
  have ho : 0 ≤ vol d R O := by unfold vol; positivity
  have hu : vol d R O ≤ vol d R (Finset.univ : Region d L) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_univ _)))
      (by positivity)
  unfold GlueComparison at hj
  dsimp only at hj ht
  rw [hv] at hj
  refine le_trans (sub_le_sub ?_ ht)
    (hj.trans (ρ.mean_le fun I _ => surface_le_local d hL hR m f I))
  linarith only [mul_le_mul_of_nonneg_right hp ho, mul_le_mul_of_nonneg_left hu hξ]

end WeakExchange
