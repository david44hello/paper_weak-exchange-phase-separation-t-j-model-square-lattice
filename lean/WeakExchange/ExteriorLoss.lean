-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ExteriorSmall
import Mathlib

/-! # Measurement loss vanishes uniformly on bounded intervals of the width -/

@[expose] public section
noncomputable section
namespace WeakExchange.Exterior
open CellSurface Absorb HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open scoped BigOperators

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w A C₂ : ℝ}
  {u : Sites d L → Kind} {f : Wave d L}

open Filter Topology HubbardCoexistence.Phys.Plaquette
variable {τ η S C C₀ δ₁ δ₂ : ℝ}

def lossUpper (C C₀ C₂ τ x : ℝ) :=
  C / τ * (2*x)^2 * C₂ + (13 / τ) * x * 5^Dim.d3.toNat * (C₂+C₀)

def factor (w η : ℝ) := (360:ℝ)^Dim.d3.toNat * Outside.cellBadConst .d3 w (2*η)

lemma loss_eventual (C C₀ C₂ τ S w η : ℝ) (h₁ : 0 < δ₁) (h₂ : 0 < δ₂) :
    ∀ᶠ R : ℝ in atTop, lossUpper C C₀ C₂ τ (1 / root R) ≤ rhoStarConst .d3 * δ₁ ∧
      factor w η * (lossUpper C C₀ C₂ τ (1 / root R) * S ^ Dim.d3.toNat) ≤ δ₂ := by
  have hi : Tendsto (fun R => 1 / root R) atTop (𝓝 0) := by
    simp only [one_div]
    exact root_grows.inv_tendsto_atTop
  have hc : Continuous (lossUpper C C₀ C₂ τ) := by
    unfold lossUpper
    simp only [div_eq_mul_inv]
    fun_prop
  have he := (hc.tendsto 0).comp hi
  have he' := (he.mul_const (S ^ Dim.d3.toNat)).const_mul (factor w η)
  simp only [show lossUpper C C₀ C₂ τ 0 = 0 by simp [lossUpper],zero_mul,mul_zero] at he he'
  filter_upwards [he.eventually (gt_mem_nhds (mul_pos (Sec1.rhoStarConst_pos .d3) h₁)),
    he'.eventually (gt_mem_nhds h₂)] with R h h'
  exact ⟨le_of_lt h,le_of_lt h'⟩

lemma loss_small {N : ℕ} {s : ℝ} (hC : 0 < C) (hC₀ : 0 < C₀) (hc : 0 ≤ C₂)
    (ht : 0 < τ) (hη : 0 < η) (hw : 0 < w) (hR : 0 < R) (hr : 1 ≤ root R)
    (hS : (q:ℝ)/R ≤ S) (hb : LengthBounds (root R) R s q l N)
    (h : lossUpper C C₀ C₂ τ (1 / root R) ≤ rhoStarConst .d3 * δ₁ ∧
      factor w η * (lossUpper C C₀ C₂ τ (1 / root R) * S ^ Dim.d3.toNat) ≤ δ₂) :
    Outside.lossCoeff .d3 C C₀ C₂ R τ l N ≤ rhoStarConst .d3 * δ₁ ∧
      factor w η * (Outside.lossCoeff .d3 C C₀ C₂ R τ l N * ((q:ℝ)/R)^Dim.d3.toNat) ≤ δ₂ := by
  have hroot : 0 < root R := by linarith
  have hcf : Outside.lossCoeff .d3 C C₀ C₂ R τ l N ≤
      lossUpper C C₀ C₂ τ (1 / root R) := by
    unfold Outside.lossCoeff lossUpper
    rw [show 13 / (τ * (N:ℝ)) = (13 / τ) * (1 / (N:ℝ)) by ring]
    have hl : (l:ℝ)/R ≤ 2*(1/root R) := by simpa only [div_eq_mul_inv,one_mul] using hb.side_ratio
    have := hb.read_inv
    gcongr
  have hf : 0 ≤ factor w η :=
    mul_nonneg (by positivity) (zero_le_one.trans
      (Outside.one_le_cellBadConst .d3 hw.le (by positivity)))
  have hmax : 0 ≤ lossUpper C C₀ C₂ τ (1 / root R) := by unfold lossUpper; positivity
  refine ⟨hcf.trans h.1,le_trans ?_ h.2⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul hcf
    (pow_le_pow_left₀ (by positivity) hS _) (by positivity) hmax) hf

structure Geometry (R w : ℝ) (q l N : ℕ) : Prop where
  read : 2 ≤ N
  pos : 1 ≤ l
  fine : 8*l ≤ q
  loop : 21*w*R + (loopLen 3 (2*l):ℝ) ≤ q
  surface : 10*w*R + 6*(l:ℝ) ≤ q
  mesh : ((l:ℝ)/R)*((q:ℝ)/R) ≤ 1

lemma geometry {s : ℝ} (hR : 1 ≤ R) (hw : 1 ≤ w)
    (hr : 2 ≤ root R) (hrS : 2*S ≤ root R)
    (hq : 1000*w ≤ (q:ℝ)/R) (hS : (q:ℝ)/R ≤ S)
    (hb : LengthBounds (root R) R s q (side R) (readings R)) :
    Geometry R w q (side R) (readings R) := by
  have hp : 0 < R := by linarith
  have ht : 0 < root R := by linarith
  have h1 : 1 ≤ root R := by linarith
  have hn : 2 ≤ readings R := by
    have hh := hr.trans ((show root R ≤ root R ^ 4 by simpa using
      (power_drop h1 (by decide : 1 ≤ 4))).trans (ceil_bounds h1 4).1)
    unfold readings
    exact_mod_cast hh
  have hl : 1 ≤ side R := by
    unfold side
    exact_mod_cast (one_le_pow₀ h1).trans (ceil_bounds h1 9).1
  have hlo : (side R:ℝ) ≤ R := by
    have := hb.side_ratio.trans (div_le_one_of_le₀ hr ht.le)
    linarith [(div_le_iff₀ hp).mp this]
  have hhi : 1000*w*R ≤ (q:ℝ) := (le_div_iff₀ hp).mp hq
  have hR' : R ≤ w * R := le_mul_of_one_le_left hp.le hw
  refine ⟨hn,hl,?_,?_,?_,?_⟩
  · exact_mod_cast (by linarith : 8*(side R:ℝ) ≤ q)
  · unfold loopLen
    push_cast

    linarith
  · linarith
  · refine (mul_le_mul hb.side_ratio hS (by positivity) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ ht]
    linarith

end WeakExchange.Exterior
