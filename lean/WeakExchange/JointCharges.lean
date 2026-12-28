-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointLocalize
import Mathlib

/-! # Reducing each exterior charge to a strip and its active cells -/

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
local instance instDecidableEqSitesJCharges {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

namespace Side
variable (s : Side W τ P ι κ)


variable {η ζ μ : ℝ} {u : Spinor} (K : Cells d L R w)
  (ω : ReadSpace W τ P ι) (φ : Sites d L → ℝ)

lemma measured_active (ς ζ μ : ℝ) (kc : ℕ) :
    s.measuredPrice ς kc ω (deepSites R w ζ W) φ R μ =
      ∑ z ∈ activeBoxes K W,
        s.measuredPrice ς kc ω (K.box z ∩ deepSites R w ζ W) φ R μ := by
  have h := deep_subset s.nonempty R w ζ
  have ha (a : Fin d.toNat) :
      (∑ x ∈ deepSites R w ζ W, s.bond ς kc ω φ x (x + Pi.single a 1)) =
      ∑ z ∈ activeBoxes K W, ∑ x ∈ K.box z ∩ deepSites R w ζ W,
        s.bond ς kc ω φ x (x + Pi.single a 1) :=
    active_sum W K _ h _
  unfold measuredPrice measuredGrad measuredMass
  unfold bond at ha
  rw [active_sum W K _ h (fun x => ∑ ζ, ∑ i, ∑ T, sq2 (weightedG Wᶜ
    (whitneyKernel d L ς kc Wᶜ) (labelSpinor Wᶜ s.cell ω.2) φ (s.f ω i ζ) T x))]
  simp only [ha]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d.toNat)))]
  simp only [Finset.mul_sum,Finset.sum_sub_distrib]

def localCost (ς ζ μ η b : ℝ) (kc : ℕ) (u : Spinor) (K : Cells d L R w)
    (ω : ReadSpace W τ P ι) (z : Sites d L) : ℝ :=
  s.measuredPrice ς kc ω (K.box z ∩ deepSites R w ζ W) (s.retention K η ω) R μ +
  s.mass ω * boxSpatial K μ b u W (s.nonfull K η ω) P (s.dir ς kc ω) z

theorem cost_le (hμ : 0 ≤ μ) (hR : 1 ≤ R) (hw : 2 ≤ w)
    (hζ : 4*ζ+1/R ≤ 1) (hς : 0 < ς) (hu : sq2 u = 1) (kc : ℕ)
    (hD : deepSites R w ζ W ⊆ layer I J) (he : layer I J ⊆ Wᶜ) (η b : ℝ) :
    s.cost I J R w ς μ b kc u (s.nonfull K η) (s.mNonfull K η) ω ≤
      R^2 * s.strip R ζ ς kc ω +
        ∑ z ∈ activeBoxes K W, s.localCost ς ζ μ η b kc u K ω z := by
  let t := s.withCutoffs R w ς kc u (s.nonfull K η) (s.mNonfull K η)
  have hf : t.keep R w ω = s.retention K η ω :=
    funext fun x => retained_eq s.nonempty R w _ x
  have hp := t.price_le_strip_add_deep hμ hR (by linarith) hζ hς kc hD he ω
  rw [hf] at hp
  change Gluing.sidePrice t I J R w ς μ kc ω ≤ R^2 * s.strip R ζ ς kc ω +
    s.measuredPrice ς kc ω (deepSites R w ζ W) (s.retention K η ω) R μ at hp
  rw [s.measured_active K ω] at hp
  unfold cost extra localCost
  rw [spatial_active hR hw hu s.nonempty _ _ (s.dir_unit hς kc ω) K,
    Finset.mul_sum, Finset.sum_add_distrib,← add_assoc]
  exact add_le_add hp le_rfl

end Side
end WeakExchange.JointState
