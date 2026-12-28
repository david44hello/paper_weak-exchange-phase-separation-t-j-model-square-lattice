-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointTextureMeas
import Mathlib

/-! # Measurable phase choices for patches of a label-dependent sea -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

variable {Ω V : Type} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]

/-- Align ξ to an anchor u and conjugate, as required for a vacancy.
At a zero overlap the fallback phase is one. -/
def align (u ξ : Spinor) : ℂ :=
  if ip ξ u = 0 then 1 else conj (((‖ip ξ u‖⁻¹:ℝ):ℂ) * ip ξ u)

lemma align_unit (u ξ : Spinor) : ‖align u ξ‖ = 1 := by
  unfold align
  split
  · exact norm_one
  · next h =>
      rw [Complex.norm_conj,norm_mul,Complex.norm_real,Real.norm_of_nonneg
        (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

lemma align_meas {u ξ : Ω → Spinor} (hu : Measurable u) (hξ : Measurable ξ) :
    Measurable (fun ω => align (u ω) (ξ ω)) := by
  have hm : Measurable fun ω => ip (ξ ω) (u ω) := by
    unfold ip dotProduct
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (Complex.continuous_conj.measurable.comp ((measurable_pi_apply i).comp hξ)).mul
      ((measurable_pi_apply i).comp hu)
  exact Measurable.ite (measurableSet_eq_fun hm measurable_const) measurable_const
    (Complex.continuous_conj.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp hm.norm.inv).mul hm))

lemma spin_dir_unit {u : Spinor} (h : sq2 u = 1) :
    ∑ a, (blochVec u a)^2 = 1 := by rw [blochVec_norm_sq,h,one_pow]

lemma align_proj {u ξ : Spinor} (hu : sq2 u = 1) (hξ : sq2 ξ = 1)
    (hd : ∑ a, (blochVec ξ a - blochVec u a)^2 ≤ 1) :
    align u ξ • star ξ = star (projLift u (blochVec ξ)) := by
  have hp := sq2_blochProj_ge_three_fourths hu (spin_dir_unit hξ) hd
  rw [← rankOneProj_eq_blochProj hξ,rankOneProj_mulVec,sq2_smul,hξ,mul_one] at hp
  have hn : ip ξ u ≠ 0 := by
    intro he
    rw [he,norm_zero] at hp
    norm_num at hp
  rw [align,ite_eq_right hn,projLift,normSpinor,← rankOneProj_eq_blochProj hξ,
    rankOneProj_mulVec,sq2_smul,hξ,mul_one,Real.sqrt_sq (norm_nonneg _),smul_smul]
  funext i
  simp [Pi.star_apply,Pi.smul_apply,mul_comm]

def anchor (S : Finset V) (ξ : V → Spinor) : Spinor :=
  if h : S.Nonempty then ξ h.choose else ![1,0]

lemma measurable_anchor {S : Ω → Finset V} {ξ : Ω → V → Spinor}
    (hS : ∀ x, MeasurableSet {ω | x ∈ S ω}) (hξ : ∀ x, Measurable fun ω => ξ ω x) :
    Measurable (fun ω => anchor (S ω) (ξ ω)) := by
  classical
  have hs (T : Finset V) : MeasurableSet {ω | S ω = T} := by
    have he : {ω | S ω = T} = ⋂ x, {ω | x ∈ S ω ↔ x ∈ T} := by
      ext ω
      simp [Finset.ext_iff]
    rw [he]
    refine MeasurableSet.iInter fun x => ?_
    by_cases hx : x ∈ T
    · simpa [hx] using hS x
    · simpa [hx,Set.compl_ofPred] using (hS x).compl
  have ha (T : Finset V) : Measurable (fun ω => anchor T (ξ ω)) := by
    unfold anchor
    by_cases ht : T.Nonempty
    · simp only [dite_eq_left ht]
      exact hξ _
    · simp only [dite_eq_right ht]
      exact measurable_const
  have hm : Measurable (fun ω => ∑ T : Finset V,
      if S ω = T then anchor T (ξ ω) else 0) :=
    Finset.measurable_sum _ fun T _ => Measurable.ite (hs T) (ha T) measurable_const
  simpa using hm

omit [Fintype V] [DecidableEq V] in
theorem aligned_patch {S : Finset V} {ξ : V → Spinor}
    (hξ : ∀ x ∈ S, sq2 (ξ x) = 1)
    (hv : ∀ x ∈ S, ∀ y ∈ S, ∑ a, (blochVec (ξ x) a - blochVec (ξ y) a)^2 ≤ 1)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    sq2 (align (anchor S ξ) (ξ x) • star (ξ x) - align (anchor S ξ) (ξ y) • star (ξ y)) ≤
      (1/3:ℝ) * ∑ a, (blochVec (ξ x) a - blochVec (ξ y) a)^2 := by
  have hn : S.Nonempty := ⟨x,hx⟩
  let u := ξ hn.choose
  have hu : sq2 u = 1 := hξ _ hn.choose_spec
  have dx := hv _ hx _ hn.choose_spec
  have dy := hv _ hy _ hn.choose_spec
  rw [anchor,dite_eq_left hn,align_proj hu (hξ _ hx) dx,align_proj hu (hξ _ hy) dy,sq2_star_sub]
  exact projLift_sq2_sub_le hu (spin_dir_unit (hξ _ hx)) (spin_dir_unit (hξ _ hy)) dx dy

end WeakExchange.JointState
