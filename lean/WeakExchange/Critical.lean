-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Leaf
public import WeakExchange.Contour
import Mathlib

/-! # Theorem 1.1 from the chain, the leaf bound, and the canonical limit -/
@[expose] public section
noncomputable section
namespace WeakExchange

open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface HubbardCoexistence.Phys

lemma grand_minimizer (d : Dim) (J m : ℝ) (L h : ℕ) [NeZero L]
    (hL : IsEvenTorusSize L) (hh : h ≤ torusSites d L) :
    ∃ f : Wave d L, sector d L h f ∧ nsq f = 1 ∧
      torusGrand d L J m h f / torusSites d L =
        finiteEnergy d J L h - m * holeDensity d L h := by
  have hne : ∃ ξ : TJConf (Sites d L), (holes ξ).card = h := by
    obtain ⟨X, -, hX⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Sites d L))) (n := h)
      (by rw [Finset.card_univ, card_site]; exact hh)
    refine ⟨fun x => if x ∈ X then none else some 0, ?_⟩
    rw [← hX]; congr 1; ext x; simp [holes]
  obtain ⟨f, hf, hn, he⟩ :=
    exists_minimizer (tjMat (stdSign (Sites d L)) (torusGraph d.toNat L) J) hne
  have hval : torusF d L (4 / J) h = qf (tjMat (stdSign _) (torusGraph d.toNat L) J) f := by
    rw [torusF_eq d L hL _ h hh, he]
    change eTJ _ (exchangeJ (4 / J)) h = eTJ _ J h
    rw [exchange_of_inverse]
  refine ⟨f, hf, hn, ?_⟩
  rw [torusGrand, grand, hn, ← hval, finiteEnergy_eq, torusY, excessY, holeDensity]
  ring

/-- Any finite collection of eventual estimates can be used along the
canonical sequence while respecting an arbitrary fixed grid period. -/
lemma choose_multiple {B : ℕ} (hB : 0 < B) {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) :
    ∃ n, B ∣ side n ∧ P n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hge := Nat.le_mul_of_pos_right (N + 2) hB
  refine ⟨(N + 2) * B - 2, ?_, hN _ (by omega)⟩
  unfold side
  rw [show 2 * ((N + 2) * B - 2) + 4 = 2 * ((N + 2) * B) by omega]
  exact dvd_mul_of_dvd_right (dvd_mul_left B (N + 2)) 2

variable {d : Dim} {J ν m c : ℝ} {q M : ℕ} {a γ : ℕ → ℝ}

/-- The upper bound for the pressure at a fixed number k of scales.
The proof uses a real minimizer for the projected Hamiltonian, with
hole number rounded down, on sides divisible by the largest block. -/
theorem pressure_at_level (hj : 0 < J) (hc : 0 ≤ c) (hq : 0 < q)
    (hx : cutoff d J ν ∈ Set.Icc (0:ℝ) 1) (ht : HasEnergyLimit d J)
    (hs : Supports (energy d J) (cutoff d J ν) m)
    (hchain : CriticalChain d J ν m c q M a γ) (hleaf : LeafBound d J ν m c q M)
    (k : ℕ) (η : ℝ) (hη : 0 < η) :
    pressure (energy d J) (cutoff d J ν) m * (ν / 2 * γ k) ≤ a k + 2 * η := by
  let x := cutoff d J ν
  let p := pressure (energy d J) x m
  have hlim := (limit_rounded ht hx).sub ((density_rounded d hx.1).const_mul m)
  have hup := hlim.eventually (gt_mem_nhds
    (show energy d J x - m * x < -p + η by unfold p pressure; linarith))
  obtain ⟨n, hd, hu, hch, hlf⟩ := choose_multiple (show 0 < q * 4 ^ k by positivity)
    (hup.and ((side_top.eventually (hchain k)).and (side_top.eventually (hleaf η hη))))
  let L := side n
  let h := rounded d x n
  have hL := side_size n
  have hh := rounded_le d hx n
  have hN : 0 < (torusSites d L : ℝ) := by
    have hl : 0 < L := by have : 4 ≤ L := hL.1; omega
    unfold torusSites; positivity
  have hrho : holeDensity d L h ≤ x :=
    (div_le_iff₀ hN).mpr (Nat.floor_le (mul_nonneg hx.1 hN.le))
  obtain ⟨f, hf, h1, hmin⟩ := grand_minimizer d J m L h hL hh
  have hb := pressure_finite hj hc (pressure_nonneg hs) hf h1
    (hch hL hd h hh hrho f hf h1) (fun D => hlf hL D h hh)
  change finiteEnergy d J L h - m * holeDensity d L h < -p + η at hu
  rw [← hmin, div_lt_iff₀ hN] at hu
  apply le_of_mul_le_mul_right _ hN
  change -p * ((torusSites d L : ℝ) - ν / 2 * γ k * torusSites d L) - η * torusSites d L ≤
    torusGrand d L J m h f + a k * torusSites d L at hb
  change p * (ν / 2 * γ k) * torusSites d L ≤ _
  linarith only [hu, hb]

/-- The thermodynamic deduction for a fixed positive exchange. The geometric
chain and the leaf estimate must hold for the same grid side and payment. -/
theorem affine_of_chain_leaf (hj : 0 < J) (hν : 0 < ν) (hc : 0 ≤ c) (hq : 0 < q)
    (hx : cutoff d J ν ∈ Set.Ioo (0:ℝ) 1) (ht : HasEnergyLimit d J)
    (hconv : ConvexOn ℝ (Set.Icc 0 1) (energy d J))
    (hs : Supports (energy d J) (cutoff d J ν) m)
    (hg : ∀ k, 0 < γ k) (herr : Tendsto (fun k => a k / γ k) atTop (𝓝 0))
    (hchain : CriticalChain d J ν m c q M a γ) (hleaf : LeafBound d J ν m c q M) :
    AffineAt d J ν := by
  apply affine_of_pressure hconv hx hs
  apply pressure_zero hν (pressure_nonneg hs) hc a γ hg herr
  intro k η hη
  refine ⟨ν / 2 * γ k, 0, le_rfl, le_rfl, ?_⟩
  rw [mul_zero, add_zero]
  exact pressure_at_level hj hc hq ⟨hx.1.le, hx.2.le⟩ ht hs hchain hleaf k η hη

end WeakExchange
