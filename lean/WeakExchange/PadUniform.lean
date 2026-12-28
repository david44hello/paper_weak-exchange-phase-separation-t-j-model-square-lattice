-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.PadLimit
import Mathlib

/-! # A uniform estimate below the endpoint on all sufficiently large tori -/

@[expose] public section
noncomputable section
namespace WeakExchange.Pad
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

variable {d : Dim} {J b ε m A a u : ℝ} {N : ℕ}

/-- Compactness gives uniformity over all possible particle counts.
In particular it also covers sequences tending to the undoped endpoint. -/
theorem transfer_uniform (hn : 0 < N) (hj : 0 < J)
    (hc : cutoff d J (8*b) ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ y ∈ Set.Icc (0:ℝ) (cutoff d J (8*b)), energy d J y = m*y)
    (hu : A*a < u) :
    ∀ᶠ L : ℕ in atTop, IsEvenTorusSize L → ∀ h ≤ torusSites d L,
      (h:ℝ) ≤ cutoff d J (8*b) * torusSites d L →
        transfer d J m A a N L (nextSide N L) h ≤ u := by
  by_contra hbad
  rw [Filter.not_eventually] at hbad
  have hseq (n : ℕ) : ∃ L h : ℕ, n ≤ L ∧ IsEvenTorusSize L ∧ h ≤ torusSites d L ∧
      (h:ℝ) ≤ cutoff d J (8*b) * torusSites d L ∧
      u < transfer d J m A a N L (nextSide N L) h := by
    obtain ⟨L,hf,hl⟩ := (hbad.and_eventually (eventually_ge_atTop n)).exists
    push Not at hf
    obtain ⟨he,h,hh,hcut,hu'⟩ := hf
    exact ⟨L,h,hl,he,hh,hcut,hu'⟩
  choose L h hbig he hh hcut hstrict using hseq
  have ht : Tendsto L atTop atTop := tendsto_atTop_mono hbig tendsto_id
  have hmem (i : ℕ) : holeDensity d (L i) (h i) ∈ Set.Icc (0:ℝ) (cutoff d J (8*b)) := by
    have hL : 0 < L i := by have := (he i).1; omega
    have hv : (0:ℝ) < torusSites d (L i) := by unfold torusSites; positivity
    exact ⟨div_nonneg (Nat.cast_nonneg _) hv.le,(div_le_iff₀ hv).mpr (hcut i)⟩
  obtain ⟨x,hx,φ,hφ,hd⟩ := isCompact_Icc.tendsto_subseq hmem
  have hv := transfer_limit (A := A) (a := a) (L := L ∘ φ) (h := h ∘ φ) hn hj
    ⟨hx.1,hx.2.trans hc.2⟩ (hs x hx) (fun i => he _) (fun i => hh _) (ht.comp hφ.tendsto_atTop) hd
  exact hu.not_ge (ge_of_tendsto hv (Eventually.of_forall fun i => (hstrict (φ i)).le))

/-- A wave inequality on a subsequence of divisible tori gives the
intermediate-volume bound for every mixed ground state below the cutoff. -/
theorem transport (hn : 0 < N) (hj : 0 < J)
    (hc : cutoff d J (8*b) ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ y ∈ Set.Icc (0:ℝ) (cutoff d J (8*b)), energy d J y = m*y)
    (hA : 0 ≤ A) (hu : A*a < u)
    (hcount : ∀ᶠ M : ℕ in atTop, ∀ [NeZero M], IsEvenTorusSize M → N ∣ M →
      ∀ h ≤ torusSites d M, ∀ f : Wave d M, sector d M h f → nsq f = 1 →
        waveCount d J b ε N f ≤ A * (torusGrand d M J m h f + a * torusSites d M)) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → ∀ h ≤ torusSites d L,
      (h:ℝ) ≤ cutoff d J (8*b) * torusSites d L →
      ∀ ρ : State d L, IsTJGround d L (4/J) h ρ →
        meanMiddle d ρ (8*b) ε (width d J N) N ≤ u := by
  filter_upwards [transfer_uniform hn hj hc hs hu, (next_top hn).eventually hcount]
    with L hU hC
  intro _ hL h hh hcut ρ hρ
  have hLM := side_lt hn L
  have he := even_next hn hL
  let _ : NeZero (nextSide N L) := ⟨even_size_ne_zero he⟩
  have hh' : h ≤ torusSites d (nextSide N L) := hh.trans (Nat.pow_le_pow_left hLM.le _)
  exact (mixed_transfer hLM hL hj hh hA a m N
    (hC he (side_dvd _ _) h hh') ρ hρ).trans (hU hL h hh hcut)

end WeakExchange.Pad
