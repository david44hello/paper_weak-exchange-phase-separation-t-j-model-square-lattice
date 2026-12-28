-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.PeriodCounts
public import WeakExchange.ConditionalCosts
import Mathlib

/-! # Local inequalities after conditioning the translation -/

@[expose] public section
noncomputable section
namespace WeakExchange.Period
open HubbardCoexistence HubbardFerro HubbardSurface

variable {d : Dim} {L q : ℕ} [NeZero L] {R w cp b μ η C₂ c₀ : ℝ}
  {u : Sites d L → ℝ} {W : Window}

def meanCost (p : Pair d L) (K : Cells d L R w) (W : Window) (μ η C₂ c₀ : ℝ)
    (q : ℕ) (u : Sites d L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1) (a : Sites d L) :=
  avgOn (goodShifts d R w q u a)
    (fun t => cutCost (p.translateCut u hu t) t K W μ η C₂ c₀ q a)

lemma gamma_le_mean (p : Pair d L) (K : Cells d L R w) (W : Window) (μ η C₂ c₀ : ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1) (hR : 0 < R) (hw : 1 ≤ w) (a : Sites d L)
    (ha : frequent (goodShifts d R w q u a)) :
    c₀ * p.gammaCube W R η C₂ q K.k K.large a ≤ meanCost p K W μ η C₂ c₀ q u hu a := by
  refine avgOn_lower ha (fun t ht => ?_)
  rw [← gamma_good p hu hR hw ht K W η C₂]
  exact gamma_le_cost _ _ _ _ _ _ _ _ _ _ hR

lemma mean_pays (p : Pair d L) (K : Cells d L R w) (D : Grid d L q)
    (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1) (hR : 0 < R) (hw : 1 ≤ w)
    (h₀ : 0 < c₀) (hcp : 0 < cp) (hb : 0 < b)
    (hfreq : ∀ a, frequent (goodShifts d R w q u a))
    (hpay : ∀ t, Pays (p.translateCut u hu t) D R cp b
      (cutCost (p.translateCut u hu t) t K W μ η C₂ c₀ q)) :
    Pays p D R (cp/2) b (meanCost p K W μ η C₂ c₀ q u hu) := by
  have hhalf : cp/2 ≤ cp := by linarith
  refine ⟨?_,?_,?_⟩
  · intro a ha hocc
    have hn := p.cubeOcc_nonneg D hR a
    refine avgOn_lower (hfreq a) (fun t ht => ?_)
    have he := occ_good p hu hR hw ht D ha
    have hi := (hpay t).1 a ha
    rw [he] at hi
    refine le_trans ?_ (hi hocc)
    gcongr
  · intro a ha a' ha' hfull hlow
    have ha'' := neighborhood_subset_corners 1 D.divides ha ha'
    rw [show cp/2 * ((q:ℝ)/R)^(d.toNat-1) =
        cp * ((q:ℝ)/R)^(d.toNat-1) / 2 by ring]
    refine avgOn_joint (hfreq a) (hfreq a')
      (fun t => cutCost_nonneg _ t K W μ η C₂ h₀.le q a hR)
      (fun t => cutCost_nonneg _ t K W μ η C₂ h₀.le q a' hR)
      (by positivity) ?_
    intro t ht
    obtain ⟨hta,htb⟩ := Finset.mem_inter.mp ht
    exact (hpay t).2.1 a ha a' ha'
      ((occ_good p hu hR hw hta D ha).symm ▸ hfull)
      ((occ_good p hu hR hw htb D ha'').symm ▸ hlow)
  · intro a ha hlo hmass
    refine avgOn_lower (hfreq a) (fun t ht => ?_)
    have hi := (hpay t).2.2 a ha
    rw [occ_good p hu hR hw ht D ha,trace_good p hu hR hw ht D ha] at hi
    exact le_trans (div_le_div_of_nonneg_right hhalf (by positivity)) (hi hlo hmass)

theorem mean_sum (p : Pair d L) (K : Cells d L R w) (W : Window) (μ η C₂ : ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1) (hR : 0 < R) (h₀ : 0 < c₀)
    (hfreq : ∀ a, frequent (goodShifts d R w q u a))
    {c Z : ℝ} (hc : 0 < c)
    (hb : ∀ t, c * (∑ a ∈ corners d L q, cutCost (p.translateCut u hu t) t K W μ η C₂ c₀ q a)
      ≤ Z) :
    c/2 * (∑ a ∈ corners d L q, meanCost p K W μ η C₂ c₀ q u hu a) ≤ Z :=
  sum_conditional (corners d L q) (goodShifts d R w q u)
    (fun t => cutCost (p.translateCut u hu t) t K W μ η C₂ c₀ q)
    (fun a _ => hfreq a) (fun t a _ => cutCost_nonneg _ t _ _ _ _ _ h₀.le _ a hR) hc hb

end WeakExchange.Period
