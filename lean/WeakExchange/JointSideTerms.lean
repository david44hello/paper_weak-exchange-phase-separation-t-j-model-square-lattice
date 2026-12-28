-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointVolume
import Mathlib

/-! # Single-side prices and the finite-volume bulk error -/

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
local instance instDecidableEqSitesJTerms {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

open GluePrice

def seaCap (d : Dim) (μ : ℝ) := ((Real.sqrt μ + 2)/2)^d.toNat

def spatialTerm (R w μ b : ℝ) (u : Spinor) (W N : Region d L) (P : Finset (Region d L))
    (n : Sites d L → Fin 3 → ℝ) : ℝ :=
  (exchangeDensity d.toNat * missing W (seaWeightOne R w (blochVec u) W N n) -
      b * (freeBand R w W N P).card) / R^d.toNat +
    seaCap d μ * (∑ a : Fin d.toNat, ∑ x : Sites d L, sideBond R w u W N n x (x + Pi.single a 1)) / R^d.toNat

def Side.extra (s : Side W τ P ι κ) (R w ς μ b : ℝ) (kc : ℕ)
    (u : Spinor) (N : ReadSpace W τ P ι → Region d L) (ω : ReadSpace W τ P ι) : ℝ :=
  s.mass ω * spatialTerm R w μ b u W (N ω) P (s.dir ς kc ω)

def bulkError (R μ : ℝ) (I J : Region d L) : ℝ :=
  seaBulkDefect d L R μ * (layer I J).card / R^d.toNat

variable {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}
namespace CollarData
variable (C : CollarData R w ς kc s r)

omit [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

lemma mask_sum_le (ω : ReadPair I J τ P P' ι ι') :
    (∑ x, (C.profile.mask ω x)^2) ≤ (layer I J).card := by
  have he : ∑ x ∈ layer I J, (C.profile.mask ω x)^2 = ∑ x, (C.profile.mask ω x)^2 :=
    Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => by rw [C.profile.mask_off ω hx]; simp)
  rw [← he]
  refine le_trans (b := ∑ _ ∈ layer I J, (1:ℝ)) (Finset.sum_le_sum ?_) (by simp)
  intro x _
  rw [C.mask_eq]
  obtain ⟨hl,hu⟩ := seaWeightTwo_mem_Icc R w (blochVec C.u) I (C.N ω.1) (s.dir ς kc ω.1)
    J (C.N' ω.2) (r.dir ς kc ω.2) x
  exact pow_le_one₀ hl hu

lemma region_card (ω : ReadPair I J τ P P' ι ι') :
    ((C.region ω).card : ℝ) = (freeBand R w I (C.N ω.1) P).card +
      ((freeBand R w J (C.N' ω.2) P').card:ℝ) := by
  rw [region,Finset.card_union_of_disjoint
    (freeBand_disjoint s.nonempty r.nonempty C.gap),Nat.cast_add]

lemma price_eq (μ : ℝ) (ω : ReadPair I J τ P P' ι ι') :
    C.profile.price μ ω =
      ((-exchangeDensity d.toNat + seaBulkDefect d L R μ) *
        ∑ x, (C.profile.mask ω x)^2) / R^d.toNat +
      seaCap d μ * (∑ a : Fin d.toNat, ∑ x : Sites d L,
        jointBond R w I J (C.profile.mask ω) (C.profile.direction ω) x (x + Pi.single a 1)) /
        R^d.toNat := rfl

lemma spatial_le (h : Separated R w I J) (μ b : ℝ) (ω : ReadPair I J τ P P' ι ι') :
    C.profile.price μ ω + (exchangeDensity d.toNat * (layer I J).card -
        b*(C.region ω).card) / R^d.toNat ≤
      spatialTerm R w μ b C.u I (C.N ω.1) P (s.dir ς kc ω.1) +
      spatialTerm R w μ b C.u J (C.N' ω.2) P' (r.dir ς kc ω.2) + bulkError R μ I J := by
  have hh := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (C.mask_sum_le ω) (seaBulkDefect_nonneg d L R μ))
    (pow_nonneg (le_trans zero_le_one C.hR) d.toNat)
  rw [C.price_eq,C.price_gradient_split h,C.region_card]
  unfold spatialTerm bulkError
  rw [show (-exchangeDensity d.toNat + seaBulkDefect d L R μ) *
      (∑ x, (C.profile.mask ω x)^2) =
      -exchangeDensity d.toNat * ∑ x, (C.profile.mask ω x)^2 +
      seaBulkDefect d L R μ * ∑ x, (C.profile.mask ω x)^2 from add_mul _ _ _,
    add_div]
  linear_combination hh + (exchangeDensity d.toNat / R^d.toNat) * C.mask_split h ω

end CollarData
end WeakExchange.JointState
