-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointEdgeCap
import Mathlib

/-! # The area and volume charges of one active box -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

open MeasureTheory Whitney Reading
local instance instDecidableEqSitesJBc {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

open GluePrice

lemma seaCap_nonneg (d : Dim) (μ : ℝ) : 0 ≤ seaCap d μ := by
  unfold seaCap
  positivity

omit [NeZero L] in
lemma sum_edges_cap (Y : Region d L) (f : Fin d.toNat → Sites d L → ℝ)
    {c : ℝ} (h : ∀ a, ∀ x ∈ Y, f a x ≤ c) :
    ∑ a, ∑ x ∈ Y, f a x ≤ (d.toNat:ℝ) * Y.card * c := by
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum (h a)).trans_eq ?_
  simp [mul_assoc]

omit [NeZero L] in
lemma sum_missing_le (Y : Region d L) (ψ : Sites d L → ℝ) :
    ∑ x ∈ Y, (1-(ψ x)^2) ≤ (Y.card:ℝ) := by
  refine (Finset.sum_le_sum (fun x (_ : x ∈ Y) => sub_le_self (1:ℝ) (sq_nonneg (ψ x)))).trans_eq ?_
  simp

def highPrice (d : Dim) (μ : ℝ) :=
  exchangeDensity d.toNat + seaCap d μ * d.toNat * edgeCap d

lemma highPrice_nonneg (d : Dim) (μ : ℝ) : 0 ≤ highPrice d μ :=
  add_nonneg (Sec1.exchangeDensity_pos d).le
    (mul_nonneg (mul_nonneg (seaCap_nonneg d μ) (Nat.cast_nonneg _)) (edgeCap_pos d).le)

namespace Side
variable (s : Side W τ P ι κ)

variable {ζ η μ b : ℝ} (H : SpinScales d L R w ς ζ η kc) (K : Cells d L R w)
  (ω : ReadSpace W τ P ι) {u : Spinor}

include H in
lemma box_cap (hζ : 3*ζ+1/R ≤ w) (hu : sq2 u = 1) (hb : 0 ≤ b) (μ : ℝ) (z : Sites d L) :
    boxSpatial K μ b u W (s.nonfull K η ω) P (s.dir ς kc ω) z ≤
      highPrice d μ * w^d.toNat := by
  let ψ := seaWeightOne R w (blochVec u) W (s.nonfull K η ω) (s.dir ς kc ω)
  let f (a : Fin d.toNat) (x : Sites d L) :=
    sideBond R w u W (s.nonfull K η ω) (s.dir ς kc ω) x (x + Pi.single a 1)
  let Y := slice W K z
  have hr : 0 < R := by linarith [H.hR]
  have hw : 0 < w := by linarith [H.hw]
  have hvol : vol d R Y ≤ w^d.toNat := by
    refine le_trans (b := vol d R (K.box z)) ?_ ((K.vol_box_le hr z).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) _))
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (Finset.card_le_card Finset.inter_subset_left)) (by positivity)
  have ha := mul_le_mul_of_nonneg_left (sum_missing_le Y ψ) (Sec1.exchangeDensity_pos d).le
  have he := mul_le_mul_of_nonneg_left
    (sum_edges_cap Y f (c := edgeCap d) (fun a x hx =>
      (s.bond_cap H K ω hζ hu (Finset.mem_inter.mp hx).2 a).1)) (seaCap_nonneg d μ)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hvol (highPrice_nonneg d μ))
  unfold boxSpatial highPrice vol
  rw [← add_div,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hj := sub_le_self (exchangeDensity d.toNat * ∑ x ∈ Y, (1-(ψ x)^2))
    (mul_nonneg hb (Nat.cast_nonneg (K.box z ∩ freeBand R w W (s.nonfull K η ω) P).card))
  exact (add_le_add (hj.trans ha) he).trans_eq (by ring)

end Side
end WeakExchange.JointState
