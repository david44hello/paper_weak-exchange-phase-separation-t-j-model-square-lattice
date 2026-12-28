-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.OneCollar
import Mathlib

/-! # Surface term for the many-body comparison -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

variable {ι : Type} [Fintype ι] {d : Dim} {L q : ℕ} [NeZero L]
    {R w η μ C₁ C₂ Cw ξ ε b B C : ℝ}

/-- Price at one surface cube in Proposition 7.1, including the
translation-averaged empty and bad fractions of the reference state. -/
def glueCost (d : Dim) (s w C₁ Cw νe νb : ℝ) (E γ : Sites d L → ℝ) (z : Sites d L) :=
  (C₁/w + C₁*νe + Cw*νb) * s^(d.toNat-1) +
    C₁/s * E z + Cw/s * min (γ z) (s^d.toNat)

omit [NeZero L] in
lemma glueCost_le {s νe νb : ℝ} (hs : 0 < s) (hw : 0 < w)
    (h₁ : 0 ≤ C₁) (hoe : νe ≤ 16*b) (hob : Cw * νb ≤ 1/w)
    (hb : 0 ≤ b) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (E γ : Sites d L → ℝ) (z : Sites d L) (hγ : ∀ x, 0 ≤ γ x)
    (he : E z ≤ B*b*s^d.toNat +
      C * ∑ y ∈ neighborhood d q 1 z, min (γ y) (s^d.toNat)) :
    glueCost d s w C₁ Cw νe νb E γ z ≤
      (C₁+1)/w * s^(d.toNat-1) +
      (C₁+1)/s * ((B+16)*b*s^d.toNat +
        C * ∑ y ∈ neighborhood d q 1 z, min (γ y) (s^d.toNat)) +
      Cw/s * min (γ z) (s^d.toNat) := by
  let T := ∑ y ∈ neighborhood d q 1 z, min (γ y) (s^d.toNat)
  have hT : 0 ≤ T := Finset.sum_nonneg fun y _ => le_min (hγ y) (by positivity)
  have hp : C₁/w + C₁*νe + Cw*νb ≤ (C₁+1)/w + C₁*(16*b) := by
    rw [add_div]
    linarith only [hob,mul_le_mul_of_nonneg_left hoe h₁]
  have hadj : s^d.toNat = s^(d.toNat-1) * s := by
    rw [← pow_succ,Nat.sub_add_cancel (by cases d <;> decide)]
  unfold glueCost
  refine add_le_add_left ((add_le_add (mul_le_mul_of_nonneg_right hp (by positivity))
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ C₁/s))).trans ?_) _
  calc
    _ = (C₁+1)/w * s^(d.toNat-1) +
        C₁/s * ((B+16)*b*s^d.toNat + C*T) := by
      change _ + C₁/s * (B*b*s^d.toNat + C*T) = _
      rw [hadj]
      field_simp
      ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith : C₁ ≤ C₁+1) hs.le) (by positivity)) _

/-- The form of the cost in Proposition 5.1 follows from the two
smallness estimates on the comparison state and the occupations on
the full side. This includes the number of neighboring surface cubes. -/
theorem glue_total (d : Dim) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
      ∀ {ι : Type} [Fintype ι] (π : Law ι) {L q : ℕ} [NeZero L] (D : Grid d L q)
      {R w : ℝ} (K : Cells d L R w) (p : ι → Pair d L) (Ω : ι → Region d L)
      (b η C₁ C₂ Cw νe νb : ℝ) (kin : Sites d L → ℝ) (O : Region d L),
      (∀ i, 0 < π.weight i → Ω i ⊆ (p i).Ω) → 0 < R → 1 ≤ w → w ≤ 3 * ((q:ℝ)/R) →
      0 ≤ b → 0 ≤ η → η ≤ b → 0 ≤ C₁ → 0 ≤ Cw → νe ≤ 16*b → Cw*νb ≤ 1/w →
      let S := surfaceCubes d q O
      let T := neighborCover d q S
      let s := (q:ℝ)/R
      let γ := K.physicalCharge π p Ω η C₂ q kin
      let E := fun z => π.mean fun i => K.rawEmptyVolume η (p i) (Ω i) (enlarged d L q z)
      (∀ i, 0 < π.weight i → ∀ x ∈ T, 1-b ≤ (p i).cubeOcc D R x) →
      ∑ z ∈ S, glueCost d s w C₁ Cw νe νb E γ z ≤
        collarPayment d s w b ((C₁+1)*(1+(B+16))) ((C₁+1)*C*3^d.toNat + Cw)
          T (fun z => min (γ z) (s^d.toNat)) := by
  obtain ⟨B,C,hB,hC,hprice⟩ := empty_price_physical d
  refine ⟨B,C,hB,hC,?_⟩
  intro ι _ π L q _ D R w K p Ω b η C₁ C₂ Cw νe νb kin O hΩ hR hw hw' hb hη hη'
    h₁ hwc hoe hob S T s γ E hfull
  have hs : 0 < s := div_pos (Nat.cast_pos.mpr D.positive) hR
  have hγ (z) : 0 ≤ γ z := K.physical_nonneg _ _ _ _ _ _ _ _
  apply sum_surface_price S _ (fun z => le_min (hγ z) (by positivity)) hs
    (zero_lt_one.trans_le hw) (by positivity) hwc hb (by positivity) hC.le
  intro z hz
  refine glueCost_le hs (zero_lt_one.trans_le hw) h₁ hoe hob hb hB.le hC.le E γ z hγ ?_
  exact hprice π D K p Ω b η C₂ kin z hΩ hR hw hw' hb hη hη' (Finset.mem_filter.mp hz).1
    (fun i hi x hx => hfull i hi x (Finset.mem_biUnion.mpr ⟨z,hz,hx⟩))

end WeakExchange
