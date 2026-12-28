-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointHotCutSurface
public import WeakExchange.JointCharges
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.JointHotCut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open JointState HotCubes
open Crude Whitney CrudeApply.Strip
local instance instDecidableEqSitesDeep {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L] {I J : Region d L}
    {τ R : ℝ} {P : Finset (Region d L)} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ]

variable {w ζ ς μ : ℝ} (s : Side I τ P ι κ) (S : Region d L) (kc : ℕ)
    (ω : ReadSpace I τ P ι)

/-- On the omitted bonds both ends of the product cutoff vanish. -/
lemma deep_or_zero (hR : 1 ≤ R) (hw : 1 ≤ w) (e : Sites d L × Sites d L)
    (he : e ∈ bonds d L Iᶜ) (hx : e.1 ∉ crudeLayer d I Finset.univ (4*ζ*R))
    (hy : e.2 ∉ crudeLayer d I Finset.univ (4*ζ*R)) :
    (e.1 ∈ deepSites R w ζ I ∧ e.2 ∈ deepSites R w ζ I) ∨
      s.bond ς kc ω (keep s R w S ω) e.1 e.2 = 0 := by
  obtain ⟨hm,ha⟩ := Finset.mem_filter.mp he
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hm
  have hr := zero_lt_one.trans_le hR
  have hh (x) (he : x ∈ Iᶜ) (h : x ∉ crudeLayer d I Finset.univ (4*ζ*R)) :
      4*ζ ≤ depth R I x :=
    le_of_not_gt fun h₀ => h (mem_crudeLayer_iff.mpr ⟨Finset.mem_univ _,
      one_le_torusDist_iff.mpr ⟨s.nonempty,he⟩,((div_lt_iff₀ hr).mp h₀).le⟩)
  by_cases h : depth R I e.1 ≤ 5*w ∧ depth R I e.2 ≤ 5*w
  · exact .inl ⟨Finset.mem_filter.mpr ⟨hi,hh _ hi hx,h.1⟩,Finset.mem_filter.mpr ⟨hj,hh _ hj hy,h.2⟩⟩
  have ht : 1/R ≤ 1 := (div_le_one hr).mpr hR
  have h₁ := depth_step (W := I) hr ha
  have h₂ := depth_step (W := I) hr ha.symm
  have hz : 2*w ≤ depth R I e.1 ∧ 2*w ≤ depth R I e.2 := by
    rcases not_and_or.mp h with h|h <;> constructor <;> linarith
  have hx₀ : s.keep R w ω e.1 = 0 := retained_zero (by linarith) _ hz.1
  have hy₀ : s.keep R w ω e.2 = 0 := retained_zero (by linarith) _ hz.2
  right
  simp [Side.bond,exteriorPair,weightedG,keep,hx₀,hy₀,HubbardTexture.sq2]

/-- What remains of the first price after the near strip was charged
is bounded pointwise by the measured deep price with this very mask. -/
theorem leftPrice_le_deep (hμ : 0 ≤ μ) (hR : 1 ≤ R) (hw : 1 ≤ w)
    (hg : Wide R (2*w) I J) :
    leftPrice s J R w ς ζ μ kc S ω ≤
      s.measuredPrice ς kc ω (deepSites R w ζ I) (keep s R w S ω) R μ := by
  let φ := keep s R w S ω
  have ht := split_outer I (deepSites R w ζ I) (crudeLayer d I Finset.univ (4*ζ*R))
    (s.bond ς kc ω φ) (s.bond_nn ς kc ω _) (s.bond_symm ς kc ω _)
    (deep_or_zero s S kc ω hR hw)
  have hm : s.measuredMass ς kc ω (deepSites R w ζ I) φ ≤
      s.measuredMass ς kc ω (layer I J) φ :=
    Finset.sum_le_sum_of_subset_of_nonneg (deep_layer (zero_lt_one.trans_le hw) hg)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _)
  rw [leftPrice,Side.measuredPrice]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr ht) (sq_nonneg R))
    (mul_le_mul_of_nonneg_left hm hμ)

end WeakExchange.JointHotCut
