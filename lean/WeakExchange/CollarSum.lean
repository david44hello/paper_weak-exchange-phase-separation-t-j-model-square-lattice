-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.MeanPrice
public import WeakExchange.InsideEnergy
import Mathlib

/-! # Summing the surface charges of the one-body replacement -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardFerro HubbardSurface

variable {ι : Type} [Fintype ι] {d : Dim} {L q : ℕ} [NeZero L]
    {R w η μ C₁ C₂ Cw ξ ε b B C : ℝ}

lemma neighborCover_self (d : Dim) (q : ℕ) (S : Finset (Sites d L)) :
    S ⊆ neighborCover d q S := fun x hx =>
  Finset.mem_biUnion.mpr ⟨x,hx,mem_neighborhood_self q 1 x⟩

/-- Charges collected over a surface and its neighboring cubes.
The leading coefficient is independent of w and of the type tolerance. -/
def collarPayment (d : Dim) (s w b C₁ Cw : ℝ)
    (T : Finset (Sites d L)) (g : Sites d L → ℝ) :=
  C₁ * (1/w + b) * s^(d.toNat-1) * T.card + Cw/s * ∑ z ∈ T, g z

theorem sum_surface_price (S : Finset (Sites d L)) (g : Sites d L → ℝ)
    (hg : ∀ z, 0 ≤ g z) {s : ℝ} (hs : 0 < s) (hw : 0 < w)
    (h₁ : 0 ≤ C₁) (hw' : 0 ≤ Cw) (hb : 0 ≤ b) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (U : Sites d L → ℝ) (hu : ∀ z ∈ S,
      U z ≤ C₁ / w * s^(d.toNat-1) +
        C₁ / s * (B*b*s^d.toNat + C * ∑ y ∈ neighborhood d q 1 z, g y) + Cw/s * g z) :
    ∑ z ∈ S, U z ≤ collarPayment d s w b (C₁ * (1+B)) (C₁*C*3^d.toNat + Cw)
      (neighborCover d q S) g := by
  let T := neighborCover d q S
  let A := C₁ * (1+B) * (1/w + b) * s^(d.toNat-1)
  have hA : 0 ≤ A := by unfold A; positivity
  have hadj : s^d.toNat = s^(d.toNat-1) * s := by
    rw [← pow_succ,Nat.sub_add_cancel (by cases d <;> decide)]
  have hbase : C₁ / w * s^(d.toNat-1) + C₁ / s * (B*b*s^d.toNat) ≤ A := by
    rw [hadj]
    unfold A
    have ht : 1/w + B*b ≤ (1+B)*(1/w + b) := by
      linarith only [hb, mul_nonneg hB (show 0 ≤ 1 / w by positivity)]
    have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht h₁)
      (pow_pos hs (d.toNat-1)).le
    exact le_trans (le_of_eq (by field_simp)) (hp.trans (le_of_eq (by ring)))
  have hsub : S ⊆ T := neighborCover_self d q S
  have hu' (z) (hz : z ∈ S) :
      U z ≤ A + (C₁/s*C) * (∑ y ∈ neighborhood d q 1 z, g y) + Cw/s*g z := by
    refine (hu z hz).trans ?_
    rw [mul_add,← add_assoc,← mul_assoc (C₁/s) C]
    exact add_le_add_left (add_le_add_left hbase _) _
  refine (Finset.sum_le_sum hu').trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    ← Finset.mul_sum,← Finset.mul_sum]
  have hN : (S.card:ℝ)*A ≤ T.card*A :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hA
  have hG : ∑ z ∈ S, g z ≤ ∑ z ∈ T, g z :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hg z)
  refine (add_le_add (add_le_add hN (mul_le_mul_of_nonneg_left
    (sum_neighbors_le (q := q) S g hg) (by positivity : 0 ≤ C₁/s*C)))
    (mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ Cw/s))).trans ?_
  unfold collarPayment A T
  exact le_of_eq (by ring)

/-- The charge of a fixed one-body input averaged over its label law. -/
lemma Cells.mean_price (K : Cells d L R w) (W : Window) (π : Law ι) (p : ι → Pair d L)
    (q : ℕ) (a : Sites d L) (η C₁ C₂ Cw : ℝ) :
    let s := (q:ℝ) / R
    π.mean (fun i => K.price W η C₁ C₂ Cw q (p i) a) =
      C₁ / w * s^(d.toNat-1) +
        C₁ / s * π.mean (fun i => K.emptyVolume η (p i) (enlarged d L q a)) +
        Cw / s * π.mean (fun i => min (K.charge W η C₂ q (p i) a) (s^d.toNat)) := by
  intro s
  simp only [price,π.mean_add,π.mean_const,π.mean_scale,s]

/-- Apply the replacement separately to each label fixed before drawing I.
The signed expectation uses q over I since the inner strip is a subset. -/
theorem average_replacement (K : Cells d L R w) (W : Window)
    (π : Law ι) (p : ι → Pair d L) (ρ : Law (Region d L)) (O : Region d L) (he : 0 ≤ ε)
    (hr : ∀ i, Pair.Replacement W K μ η C₁ C₂ Cw ε ξ q O ρ (p i)) :
    ∃ r : ι → Region d L → Pair d L,
      (∀ i I, 0 < ρ.weight I → Pair.preserves R (p i) (r i I) I ∧
        Pair.joinsSea W R μ w (r i I) I) ∧
      π.mean (fun i => ρ.mean fun I => (r i I).excess W R μ Finset.univ) ≤
        π.mean (fun i => ρ.mean fun I => (p i).excess W R μ I + ε * (p i).q W R I) +
        ξ * vol d R (Finset.univ : Region d L) +
        ∑ z ∈ surfaceCubes d q O, π.mean (fun i => K.price W η C₁ C₂ Cw q (p i) z) := by
  unfold Pair.Replacement at hr
  choose r hpr hcost using hr
  refine ⟨r,hpr,?_⟩
  have hsum := π.mean_le fun i _ => hcost i
  rw [π.mean_add,π.mean_add,π.mean_const,π.mean_sum] at hsum
  exact hsum.trans (add_le_add_left (add_le_add_left
    (π.mean_le fun i _ => ρ.mean_le fun I _ =>
      add_le_add_right (mul_le_mul_of_nonneg_left
        ((p i).q_mono W R Finset.inter_subset_left) he) _) _) _)

end WeakExchange
