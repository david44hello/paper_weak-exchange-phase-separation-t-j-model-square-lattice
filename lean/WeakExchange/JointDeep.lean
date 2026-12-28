-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointPriceSplit
import Mathlib

/-! # The measured exterior energy away from the near strip -/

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
local instance instDecidableEqSitesJDeep {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

open Crude

def deepSites (R w ζ : ℝ) (W : Region d L) :=
  Wᶜ.filter fun x => 4*ζ ≤ depth R W x ∧ depth R W x ≤ 5*w

lemma depth_step (hR : 0 < R) {x y : Sites d L} (h : (torusGraph d.toNat L).Adj x y) :
    depth R W x ≤ depth R W y + 1/R := by
  rw [depth,depth,← add_div]
  apply div_le_div_of_nonneg_right _ hR.le
  have he := torusDist_le_add_torusMaxDist W x y
  rw [torusMaxDist_of_adj h] at he
  exact_mod_cast he

lemma deep_layer {ζ : ℝ} (hw : 0 < w) (h : Wide R (2*w) W J) :
    deepSites R w ζ W ⊆ layer W J := by
  intro x hx
  obtain ⟨he,_,hd⟩ := Finset.mem_filter.mp hx
  refine mem_layer.mpr ⟨Finset.mem_compl.mp he,fun hj => ?_⟩
  have h₀ : depth R J x = 0 := by simp [depth,torusDist_eq_zero_of_mem hj]
  linarith [h x]

namespace Side
variable (s : Side W τ P ι κ)

def bond (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) (φ : Sites d L → ℝ) :=
  exteriorPair W (whitneyKernel d L ς kc Wᶜ) (labelSpinor Wᶜ s.cell ω.2) φ (s.f ω)

lemma bond_nn (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) (φ : Sites d L → ℝ) (x y : Sites d L) :
    0 ≤ s.bond ς kc ω φ x y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _

lemma bond_symm (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) (φ : Sites d L → ℝ) (x y : Sites d L) :
    s.bond ς kc ω φ x y = s.bond ς kc ω φ y x := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.sub_apply,Pi.sub_apply,norm_sub_rev]

lemma deep_or_zero {ζ : ℝ} (hR : 1 ≤ R) (hw : 1 ≤ w) (ς : ℝ) (kc : ℕ)
    (ω : ReadSpace W τ P ι) (e : Sites d L × Sites d L) (he : e ∈ bonds d L Wᶜ)
    (hx : e.1 ∉ crudeLayer d W Finset.univ (4*ζ*R))
    (hy : e.2 ∉ crudeLayer d W Finset.univ (4*ζ*R)) :
    (e.1 ∈ deepSites R w ζ W ∧ e.2 ∈ deepSites R w ζ W) ∨
      s.bond ς kc ω (s.keep R w ω) e.1 e.2 = 0 := by
  obtain ⟨hm,ha⟩ := Finset.mem_filter.mp he
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hm
  have hr : 0 < R := by linarith
  have hh (x) (he : x ∈ Wᶜ) (h : x ∉ crudeLayer d W Finset.univ (4*ζ*R)) :
      4*ζ ≤ depth R W x :=
    le_of_not_gt fun h₀ => h (mem_crudeLayer_iff.mpr ⟨Finset.mem_univ _,
      one_le_torusDist_iff.mpr ⟨s.nonempty,he⟩,((div_lt_iff₀ hr).mp h₀).le⟩)
  by_cases h : depth R W e.1 ≤ 5*w ∧ depth R W e.2 ≤ 5*w
  · exact .inl ⟨Finset.mem_filter.mpr ⟨hi,hh _ hi hx,h.1⟩,Finset.mem_filter.mpr ⟨hj,hh _ hj hy,h.2⟩⟩
  have ht : 1/R ≤ 1 := (div_le_one hr).mpr hR
  have h₁ := depth_step (W := W) hr ha
  have h₂ := depth_step (W := W) hr ha.symm
  have hz : 2*w ≤ depth R W e.1 ∧ 2*w ≤ depth R W e.2 := by
    rcases not_and_or.mp h with h|h <;> constructor <;> linarith
  have hx₀ : s.keep R w ω e.1 = 0 := retained_zero (by linarith) _ hz.1
  have hy₀ : s.keep R w ω e.2 = 0 := retained_zero (by linarith) _ hz.2
  right
  simp [bond,exteriorPair,weightedG,hx₀,hy₀,sq2]


lemma mass_le_count {Y : Region d L} (hY : Y ⊆ layer I J) (he : layer I J ⊆ Wᶜ)
    (hς : 0 < ς) (kc : ℕ) (R w : ℝ) (ω : ReadSpace W τ P ι) :
    s.measuredMass ς kc ω Y (s.keep R w ω) ≤ Gluing.sideCount s I J R w ς kc ω := by
  refine le_trans (b := s.measuredMass ς kc ω (layer I J) (s.keep R w ω))
    (Finset.sum_le_sum_of_subset_of_nonneg hY (fun _ _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _)) ?_
  unfold measuredMass Gluing.sideCount Gluing.channelCount
  rw [← Finset.sum_coe_sort (layer I J)]
  refine le_of_eq (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ζ _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun Y _ => ?_)
  exact congrArg sq2 (modTexVec_eq_weightedG he (whitneySpin_spec s.nonempty hς kc s.cell ω.2)
    (s.keep R w ω) (fun _ _ _ => rfl) (s.f ω i ζ) Y x).symm

def strip (R ζ ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) :=
  (∑ e ∈ nearSurfaceBonds d L W Finset.univ (4*ζ*R), s.bond ς kc ω (fun _ => 1) e.1 e.2) +
    boundarySum (s.f ω) (s.spin ς kc ω)

lemma strip_eq (hR : 1 ≤ R) (hw : 1 ≤ w) {ζ : ℝ} (hζ : 4*ζ+1/R ≤ 1)
    (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) :
    (∑ e ∈ nearSurfaceBonds d L W Finset.univ (4*ζ*R),
      s.bond ς kc ω (s.keep R w ω) e.1 e.2) + boundarySum (s.f ω) (s.spin ς kc ω) =
        s.strip R ζ ς kc ω := by
  refine congrArg (· + _) (Finset.sum_congr rfl fun e he => ?_)
  obtain ⟨hm,ha⟩ := Finset.mem_filter.mp he
  have hr : 0 < R := by linarith
  have hx : depth R W e.1 ≤ 4*ζ := (div_le_iff₀ hr).mpr (mem_crudeLayer_iff.mp ha).2.2
  have hy := depth_step (W := W) hr (Finset.mem_filter.mp hm).2.symm
  have h₁ : s.keep R w ω e.1 = 1 := keepWeight_eq_one_of_le_one hw
    (s.bound ω e.1).1.2 (by linarith [show 0 < 1/R by positivity])
  have h₂ : s.keep R w ω e.2 = 1 := keepWeight_eq_one_of_le_one hw
    (s.bound ω e.2).1.2 (by linarith)
  simp only [bond,exteriorPair,weightedG,h₁,h₂]

theorem price_le_strip_add_deep {μ ζ : ℝ} (hμ : 0 ≤ μ) (hR : 1 ≤ R)
    (hw : 1 ≤ w) (hζ : 4*ζ+1/R ≤ 1) (hς : 0 < ς) (kc : ℕ)
    (hD : deepSites R w ζ W ⊆ layer I J) (he : layer I J ⊆ Wᶜ)
    (ω : ReadSpace W τ P ι) :
    Gluing.sidePrice s I J R w ς μ kc ω ≤
      R^2 * s.strip R ζ ς kc ω +
        s.measuredPrice ς kc ω (deepSites R w ζ W) (s.keep R w ω) R μ := by
  have ht := split_outer W (deepSites R w ζ W) (crudeLayer d W Finset.univ (4*ζ*R))
    (s.bond ς kc ω (s.keep R w ω)) (s.bond_nn ς kc ω _) (s.bond_symm ς kc ω _)
    (s.deep_or_zero hR hw ς kc ω)
  have hm := mul_le_mul_of_nonneg_left (s.mass_le_count hD he hς kc R w ω) hμ
  rw [← s.strip_eq hR hw hζ ς kc ω, Gluing.sidePrice, measuredPrice]
  refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_left
    (add_le_add ht (le_refl (boundarySum (s.f ω) (s.spin ς kc ω)))) (sq_nonneg R)) hm) ?_
  unfold measuredGrad nearSurfaceBonds bond
  exact le_of_eq (by ring)


end Side
end WeakExchange.JointState
