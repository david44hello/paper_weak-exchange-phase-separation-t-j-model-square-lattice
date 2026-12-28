-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointExteriorEnergy
public import WeakExchange.GluePriceExchange
public import WeakExchange.JointWhitneyData
import Mathlib

/-! # Separation of the retained weights and vanishing on omitted bonds -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

open Whitney
local instance instDecidableEqSitesCollar {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]

def depth (R : ℝ) (I : Region d L) (x : Sites d L) : ℝ := (torusDist I x:ℝ) / R

def retained (R w : ℝ) (I : Region d L) (g : Sites d L → ℝ) (x : Sites d L) : ℝ :=
  keepWeight w (depth R I x) (g x)

/-- Only the lower distance estimate is needed for the layer energy identity. -/
def Wide (R w : ℝ) (I J : Region d L) : Prop :=
  ∀ x, 4*w ≤ depth R I x + depth R J x

variable {I J : Region d L} {R w : ℝ}

omit [NeZero L] in
theorem Wide.symm (h : Wide R w I J) : Wide R w J I :=
  fun z => by rw [add_comm]; exact h z

omit [NeZero L] in
theorem Wide.disjoint (h : Wide R w I J) (hw : 0 < w) : Disjoint I J := by
  rw [Finset.disjoint_left]
  intro z hI hJ
  have hz := h z
  simp only [depth,torusDist_eq_zero_of_mem hI,torusDist_eq_zero_of_mem hJ,
    Nat.cast_zero,zero_div] at hz
  linarith

lemma depth_of_near (hR : 1 ≤ R) {x : Sites d L}
    (hx : x ∈ J ∨ ∃ y ∈ J, (torusGraph d.toNat L).Adj x y) :
    depth R J x ≤ 1 := by
  apply (div_le_one (by linarith : 0 < R)).mpr
  refine le_trans ?_ hR
  have hle : torusDist J x ≤ 1 := by
    rcases hx with hx|⟨y,hy,ha⟩
    · rw [torusDist_eq_zero_of_mem hx]; omega
    exact (torusDist_le_of_mem hy).trans (torusMaxDist_of_adj ha).le
  exact_mod_cast hle

theorem Wide.separated (h : Wide R w I J) (hw : 1 ≤ w) (hR : 1 ≤ R) :
    ∀ x ∈ I, ∀ y ∈ J, ¬(torusGraph d.toNat L).Adj x y := by
  intro x hx y hy ha
  have hd := depth_of_near hR (J := J) (x := x) (.inr ⟨y,hy,ha⟩)
  have he := depth_of_near hR (J := I) (x := x) (.inl hx)
  linarith [h x]

omit [NeZero L] in
lemma retained_zero {x : Sites d L} (hw : 0 < w) (g : Sites d L → ℝ)
    (h : 2*w ≤ depth R I x) : retained R w I g x = 0 :=
  keepWeight_eq_zero_of_two_mul_le hw h

omit [NeZero L] in
lemma Wide.zero_product (h : Wide R w I J) (hw : 0 < w) (g g' : Sites d L → ℝ)
    (x : Sites d L) : retained R w I g x * retained R w J g' x = 0 := by
  by_cases he : 2*w ≤ depth R I x
  · rw [retained_zero hw g he,zero_mul]
  rw [retained_zero (I := J) (x := x) (R := R) hw g' (by linarith [h x]),mul_zero]

lemma Wide.zero_near (h : Wide R w I J) (hw : 1 ≤ w) (hR : 1 ≤ R)
    (g : Sites d L → ℝ) {x : Sites d L}
    (hx : x ∈ J ∨ ∃ y ∈ J, (torusGraph d.toNat L).Adj x y) :
    retained R w I g x = 0 :=
  retained_zero (by linarith : 0 < w) g (by linarith [depth_of_near hR hx,h x])

theorem Wide.zero_bonds (h : Wide R w I J) (hw : 1 ≤ w) (hR : 1 ≤ R)
    (g : Sites d L → ℝ) :
    ∀ e ∈ bonds d L Iᶜ, e ∉ bonds d L (layer I J) →
      retained R w I g e.1 = 0 ∧ retained R w I g e.2 = 0 := by
  intro e he hn
  obtain ⟨hp,ha⟩ := Finset.mem_filter.mp he
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
  by_cases h₁ : e.1 ∈ J
  · exact ⟨h.zero_near hw hR g (.inl h₁),h.zero_near hw hR g (.inr ⟨_,h₁,ha.symm⟩)⟩
  have h₂ : e.2 ∈ J := by
    by_contra hc
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨mem_layer.mpr ⟨Finset.mem_compl.mp hx,h₁⟩,
       mem_layer.mpr ⟨Finset.mem_compl.mp hy,hc⟩⟩,ha⟩)
  exact ⟨h.zero_near hw hR g (.inr ⟨_,h₂,ha⟩),h.zero_near hw hR g (.inl h₂)⟩

theorem snapped_wide {m l T : ℕ} (hp : Geometry.ValidCellParams L m l)
    (O : Region d L) (v : Sites d L)
    (ω ω' : Geometry.PartSample d.toNat L m l)
    (hI : (Geometry.snappedSurface m l O v ω).Nonempty)
    (hJ : (Geometry.secondSurface m l T O v ω').Nonempty)
    (hR : 0 < R) (hg : 4*w*R + 4*l ≤ T + (3:ℝ)) :
    Wide R w (Geometry.snappedSurface m l O v ω) (Geometry.secondSurface m l T O v ω') := by
  intro x
  have he := GluePrice.snapped_second_distSet_sum_ge hp O v ω ω' hI hJ x
  unfold depth
  rw [← add_div,le_div_iff₀ hR]
  simp only [GluePrice.distSet,Whitney.torusDist,dite_eq_left hI,dite_eq_left hJ] at he ⊢
  have hcast := Nat.cast_le (α := ℝ) |>.mpr he
  push_cast at hcast ⊢
  linarith

end WeakExchange.JointState
