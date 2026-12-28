-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointGram
public import WeakExchange.JointFullBands
import Mathlib

/-! # The full-cell energy bound on the actual measured amplitudes -/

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
local instance instDecidableEqSitesJFE {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

open GluePrice

def Side.measuredPrice (s : Side W τ P ι κ) (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι)
    (Y : Region d L) (φ : Sites d L → ℝ) (R μ : ℝ) :=
  s.measuredGrad ς kc ω Y φ R - μ * s.measuredMass ς kc ω Y φ

/-- Uniform estimate for the full cells of either exterior.
The retained weight is computed from the actual measured non-full
region. Both terms use the same measured amplitudes. -/
theorem full_measured_price (d : Dim) {w ς c₀ : ℝ}
    (hw : 2 ≤ w) (hς : 0 < ς) (hs : ς ≤ 1)
    (hc : 0 < c₀) (hc' : c₀ ≤ 1/100) :
    let ζ := c₀/w
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 1 ≤ R₀ ∧
      ∀ {L : ℕ} [NeZero L] {R η μ : ℝ},
      R₀ ≤ R → 80*w*R ≤ (L:ℝ) → η ≤ η₀ → |μ - kappaConst d| ≤ δ →
      ∀ {kc : ℕ}, 2^kc ∣ L →
      ς*ζ*R/2 ≤ ((2^kc:ℕ):ℝ) → ((2^kc:ℕ):ℝ) ≤ ς*ζ*R →
      ∀ {W : Region d L} {P : Finset (Region d L)} {τ : ℝ} {ι κ : Type}
        [Fintype ι] [DecidableEq ι] [Fintype κ] (s : Side W τ P ι κ)
        (K : Cells d L R w) (ω : ReadSpace W τ P ι) (z : Sites d L),
      (s.pair ω).eFull R η Wᶜ (K.large z) →
      ∀ Y : Region d L, Y ⊆ K.box z ∩ away d (4*ζ*R) (Wᶜ)ᶜ →
      let φ := GluePrice.keepWeight R w W (s.nonfull K η ω)
      s.measuredPrice ς kc ω Y φ R μ ≤
        s.mass ω * (targetBulkEnergy d R φ Y + w^(d.toNat-2)) := by
  intro ζ
  obtain ⟨η₀,δ,R₀,hη,hδ,hR₀,h⟩ := lemma_12_3 d hw hς hs hc hc' (by norm_num : (0:ℝ) ≤ 2)
  refine ⟨η₀,δ,R₀,hη,hδ,hR₀,?_⟩
  intro L _ R η μ hR hL he hm kc hd hl hu W P τ ι κ _ _ _ s K ω z hf Y hY φ
  have hr : 0 < R := by linarith
  obtain ⟨v,hv⟩ := hf
  have hb : IsEFull d R η (K.large z) Wᶜ (fun x => blochVec (s.χ ω x))
      ((s.pair ω).F * (s.pair ω).Fᴴ) v := hv
  have ha := h hR hL he hm hd hl hu K z Wᶜ hb (M := s.matrixField ς kc ω)
    (fun _ _ hx => textureMatrix_eq_blochProj_of_ge (fun _ h => textureCutoff_eq_one h) hx)
  have hp : ∀ a : Fin d.toNat, ∀ x ∈ Y, |R*(φ (x + Pi.single a 1) - φ x)| ≤ 2 := by
    intro a x _
    rw [abs_mul,abs_of_pos hr,abs_sub_comm]
    exact keepWeight_lipschitz_global hr hw W (s.nonfull K η ω) (torusMaxDist_add_single_le_one x a)
  rw [Side.measuredPrice,s.measuredGrad_eq ς kc ω Y φ hr.le,s.measuredMass_eq,
    mul_left_comm μ,← mul_sub]
  exact mul_le_mul_of_nonneg_left (ha.2 Y hY φ (keepWeight_mem_Icc R w W _) hp)
    (nsqSide_nonneg _)

end WeakExchange.JointState
