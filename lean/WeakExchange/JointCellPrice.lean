-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointSimple
import Mathlib

/-! # The measured hole contribution on arbitrary and empty cells -/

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
local instance instDecidableEqSitesJCellP {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

namespace Side
variable (s : Side W τ P ι κ)


open GluePrice

variable {c₀ μ η : ℝ}
  (hw : 2 ≤ w) (hς : 0 < ς) (hs : ς ≤ 1)
  (hc : 0 < c₀) (hc' : c₀ ≤ 1/100)
  (hR : 2/(c₀/w) ≤ R) (hμ : |μ| ≤ 26) (hd : 2^kc ∣ L)
  (hl : ς*(c₀/w)*R/2 ≤ ((2^kc:ℕ):ℝ)) (hu : ((2^kc:ℕ):ℝ) ≤ ς*(c₀/w)*R)
  (K : Cells d L R w) (ω : ReadSpace W τ P ι)
  (z : Sites d L) {Y : Region d L}
  (hY : Y ⊆ K.box z ∩ away d (4*(c₀/w)*R) (Wᶜ)ᶜ)

def retention (K : Cells d L R w) (η : ℝ) (ω : ReadSpace W τ P ι) :=
  GluePrice.keepWeight R w W (s.nonfull K η ω)

include hw hς hs hc hc' hR hμ hd hl hu hY

theorem arbitrary_measured_price (η : ℝ) :
    s.measuredPrice ς kc ω Y (s.retention K η ω) R μ ≤
      s.mass ω * (smoothCellConst d w ς c₀ * (s.pair ω).localTrace (K.large z ∩ Wᶜ)) := by
  have hw' : 0 < w := by linarith
  have hr : 0 < R := lt_of_lt_of_le (by positivity) hR
  have he : Y ⊆ K.box z ∩ Wᶜ := by
    intro x hx
    obtain ⟨hb,ha⟩ := Finset.mem_inter.mp (hY hx)
    refine Finset.mem_inter.mpr ⟨hb,Finset.mem_compl.mpr fun h => ?_⟩
    have hh := (Finset.mem_filter.mp ha).2 x (by rwa [compl_compl])
    rw [torusMaxDist_self',Nat.cast_zero] at hh
    exact (not_lt.mpr hh) (by positivity)
  have hp : ∀ a : Fin d.toNat, ∀ x ∈ Y,
      R * |s.retention K η ω (x + Pi.single a 1) - s.retention K η ω x| ≤ 2 := by
    intro a x _
    rw [abs_sub_comm]
    exact keepWeight_lipschitz_global hr hw W _ (torusMaxDist_add_single_le_one x a)
  rw [measuredPrice,s.measuredGrad_eq ς kc ω Y _ hr.le,s.measuredMass_eq,
    mul_left_comm μ,← mul_sub]
  exact mul_le_mul_of_nonneg_left
    (arbitrary_texture_price hw hς hs hc hc' hR hμ hd hl hu K z W (s.pair ω) he hY
      (keepWeight_mem_Icc R w W _) hp) (nsqSide_nonneg _)

theorem empty_measured_price (hE : (s.pair ω).eEmpty η Wᶜ (K.large z))
    (hη : smoothCellConst d w ς c₀ * η ≤ 1) :
    s.measuredPrice ς kc ω Y (s.retention K η ω) R μ ≤ s.mass ω := by
  refine (s.arbitrary_measured_price hw hς hs hc hc' hR hμ hd hl hu K ω z hY η).trans ?_
  exact mul_le_of_le_one_right (nsqSide_nonneg _)
    ((mul_le_mul_of_nonneg_left hE (smoothCellConst_pos d (by linarith) hς hc).le).trans hη)

end Side
end WeakExchange.JointState
