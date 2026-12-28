-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ExteriorLengths
import Mathlib

/-! # Uniform smallness tests at the chosen scales -/

@[expose] public section
noncomputable section
namespace WeakExchange.Exterior
open CellSurface Absorb HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open scoped BigOperators

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w A C₂ : ℝ}
  {u : Sites d L → Kind} {f : Wave d L}

open Filter Topology HubbardCoexistence.Phys.Plaquette
variable {C CII δ δ' τ μ S : ℝ}

def slack (C CII δ δ' τ : ℝ) :=
  (1-δ/2)*(1+C*(1+CII)*δ') < 1-δ' ∧ τ + (1+CII)*δ' < δ

lemma choose_slack (C : ℝ) (hII : 0 ≤ CII) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ δ' τ : ℝ, 0 < δ' → δ' ≤ ε → 0 < τ → τ ≤ ε →
      slack C CII δ δ' τ := by
  have h : ∀ᶠ e : ℝ in 𝓝[>] 0,
      (1-δ/2)*(1+C*(1+CII)*e) < 1-e ∧ e+(1+CII)*e < δ ∧ e ≤ 1 := by
    have h1 : Continuous (fun e : ℝ => (1-δ/2)*(1+C*(1+CII)*e) - (1-e)) := by fun_prop
    have h2 : Continuous (fun e : ℝ => e+(1+CII)*e) := by fun_prop
    have h3 : ∀ᶠ e : ℝ in 𝓝[>] 0, e < 1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [h1.continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.eventually
      (gt_mem_nhds (show (1-δ/2)*(1+C*(1+CII)*0)-(1-0) < 0 by linarith)),
      h2.continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.eventually
        (gt_mem_nhds (show 0+(1+CII)*0 < δ by linarith)),h3] with e he he' he1
    exact ⟨sub_neg.mp he,he',le_of_lt he1⟩
  obtain ⟨e,he,hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  refine ⟨e,he,(hsub ⟨he,le_rfl⟩).2.2,?_⟩
  intro δ' τ hd hde ht hte
  have h1 := hsub ⟨hd,hde⟩
  have h2 := hsub ⟨he,le_rfl⟩
  refine ⟨h1.1,?_⟩
  linarith [h2.2.1,mul_le_mul_of_nonneg_left hde (show 0 ≤ 1+CII by positivity)]

def testKin (C CII δ δ' τ y : ℝ) :=
  (1-δ/2)*(1+C*(1+CII)*δ' + C/(δ'*τ)*(4*y)) +
    (kappaConst .d3 + 1) * (C/τ) * (2*y)^2

def testCost (CII δ' τ y : ℝ) :=
  τ + y + y + 2*y + (1+CII)*δ' + ((1+CII)/δ')*(4*y) +
    (1+(kappaConst .d3+1))*(1/(δ'*τ))*y +
    (1+(kappaConst .d3+1))*(1/(δ'*τ))*(16*y)*(1+1800+4)^2

lemma eventual_tests (hs : slack C CII δ δ' τ) :
    ∀ᶠ R : ℝ in atTop, testKin C CII δ δ' τ (1/root R) ≤ 1-δ' ∧
      testCost CII δ' τ (1/root R) ≤ δ := by
  have hi : Tendsto (fun R => 1 / root R) atTop (𝓝 0) := by
    simp only [one_div]
    exact root_grows.inv_tendsto_atTop
  have hk : Continuous (testKin C CII δ δ' τ) := by
    unfold testKin
    simp only [div_eq_mul_inv]
    fun_prop
  have he : Continuous (testCost CII δ' τ) := by
    unfold testCost
    simp only [div_eq_mul_inv]
    fun_prop
  have h1 : testKin C CII δ δ' τ 0 < 1-δ' := by simpa [testKin] using hs.1
  have h2 : testCost CII δ' τ 0 < δ := by simpa [testCost] using hs.2
  filter_upwards [((hk.tendsto 0).comp hi).eventually (gt_mem_nhds h1),
    ((he.tendsto 0).comp hi).eventually (gt_mem_nhds h2)] with R hr hr'
  exact ⟨le_of_lt hr,le_of_lt hr'⟩

lemma tests {W : Window} {N : ℕ} (hR : 0 < R) (ht : 1 ≤ root R)
    (hC : 0 < C) (hII : 0 ≤ CII) (hd : 0 < δ') (hτ : 0 < τ) (hδ : δ ≤ 1)
    (hb : LengthBounds (root R) R W.s q l N) (hμ : |R^2*μ| ≤ kappaConst .d3+1)
    (h1 : testKin C CII δ δ' τ (1/root R) ≤ 1-δ')
    (h2 : testCost CII δ' τ (1/root R) ≤ δ) :
    smallKinetic C CII δ δ' τ R μ l W ∧ smallCosts CII δ δ' τ R μ q l N W := by
  have hk := Sec1.kappaConst_pos .d3
  have hpos : 0 < root R := by linarith
  have hhalf : 0 ≤ 1-δ/2 := by linarith
  have hl : (l:ℝ)/R ≤ 2*(1/root R) := by simpa only [div_eq_mul_inv, one_mul] using hb.side_ratio
  have hq : (l:ℝ)/q ≤ 2*(1/root R) := by simpa only [div_eq_mul_inv, one_mul] using hb.grid_ratio
  have hs : ((l:ℝ)/W.s)^2 ≤ 4*(1/root R) := by simpa only [div_eq_mul_inv, one_mul] using hb.spectral
  have hn : R^2*(N:ℝ)^2/(l:ℝ)^6 ≤ 4*(1/root R) := by simpa only [div_eq_mul_inv, one_mul] using hb.resolution
  have he : (R/W.s)^2*(l:ℝ)^4/(q:ℝ)^2 ≤ 16*(1/root R) := by
    simpa only [div_eq_mul_inv, one_mul] using hb.cut_error
  constructor
  · apply le_trans _ h1
    unfold testKin
    gcongr
  · apply le_trans _ h2
    unfold testCost
    rw [show (1+|R^2*μ|)*(1/(δ'*τ*N))*(R/W.s)^2 =
          (1+|R^2*μ|)*(1/(δ'*τ))*((R/W.s)^2/N) by ring,
        show (1+|R^2*μ|)*(1/(δ'*τ))*(R/W.s)^2*((l:ℝ)^4*(1+1800+4)^2/(q:ℝ)^2) =
          (1+|R^2*μ|)*(1/(δ'*τ))*((R/W.s)^2*(l:ℝ)^4/(q:ℝ)^2)*(1+1800+4)^2 by ring]
    have := hb.side_inv
    have := hb.read_inv
    have := hb.read_error
    gcongr

end WeakExchange.Exterior
