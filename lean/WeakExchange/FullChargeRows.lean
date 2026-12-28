-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullChargeReading
import Mathlib

/-! # Square integrability of the measured exterior rows -/

@[expose] public section
noncomputable section
namespace WeakExchange.FullCharge
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open HubbardTexture (sq2)
open scoped Classical

variable {d : Dim} {L q l kc : ℕ} [NeZero L] {R w A ς ζ η μ τ : ℝ}
  {K : Cells d L R w} {I : Region d L} {P : Finset (Region d L)}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {x z : Sites d L} {p : Pair d L} {u : Spinor}

open HubbardCoexistence.Phys MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

lemma mul_L2 {X : Type} [MeasurableSpace X] {ν : Measure X} {f g : X → ℂ}
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) (hg : MemLp g 2 ν) :
    MemLp (fun x => f x * g x) 2 ν := by
  refine hg.of_le (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb x)

lemma sq_integrable {X : Type} [MeasurableSpace X] {ν : Measure X} {f : X → ℂ}
    (h : MemLp f 2 ν) : Integrable (fun x => ‖f x‖^2) ν :=
  (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

lemma contraction_entry {X Y : Type} [Fintype Y] [DecidableEq X]
    {T : Matrix X Y ℂ} (ht : (1 - T*Tᴴ).PosSemidef) (x : X) (y : Y) :
    ‖T x y‖ ≤ 1 := by
  have h := (Complex.nonneg_iff.mp (ht.diag_nonneg (i := x))).1
  simp only [Matrix.sub_apply,Matrix.one_apply_eq,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.sub_re,Complex.one_re,Complex.re_sum,RCLike.star_def,
    Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re] at h
  have he : ‖T x y‖^2 ≤ ∑ z, ‖T x z‖^2 :=
    Finset.single_le_sum (f := fun z => ‖T x z‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
  nlinarith only [h,he]

variable (s : Side I τ P ι κ)

set_option maxHeartbeats 500000 in
lemma read_L2 (hτ : 0 < τ) (i : κ) (a : TJConf ↥I) (Y : Finset ↥Iᶜ) :
    MemLp (fun ω => s.f ω i a Y) 2 (readMeasure I τ P ι) := by
  have hm : Measurable (fun ω => s.f ω i a Y) := readFock_measurable I s.cell s.wave i a Y
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr ?_
  refine (s.normal hτ).1.mono' (hm.norm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ ‖s.f ω i a‖^2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.single_le_sum (f := fun Z => ‖s.f ω i a Z‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ Y)
    _ ≤ ∑ k, ‖s.f ω k a‖^2 :=
      Finset.single_le_sum (f := fun k => ‖s.f ω k a‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    _ ≤ s.mass ω := Finset.single_le_sum (f := fun b => ∑ k, ‖s.f ω k b‖^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)

lemma ann_L2 (hτ : 0 < τ) (i : κ) (a : TJConf ↥I) (y : ↥Iᶜ) (Y : Finset ↥Iᶜ) :
    MemLp (fun ω => annihilate y (s.f ω i a) Y) 2 (readMeasure I τ P ι) := by
  simp only [annihilate_apply]
  by_cases hy : y ∈ Y
  · simp only [ite_eq_left hy]
    exact MemLp.zero
  simp only [ite_eq_right hy]
  exact (read_L2 s hτ i a (insert y Y)).const_mul _

omit [Fintype ι] [DecidableEq ι] in
lemma spin_entry (hς : 0 < ς) (kc : ℕ) (ω : ReadSpace I τ P ι) (x : Sites d L)
    (j : Fin 2) : ‖s.spin ς kc ω x j‖ ≤ 1 := by
  have hh : ‖s.spin ς kc ω x j‖^2 ≤ 1 :=
    (Finset.single_le_sum (f := fun k => ‖s.spin ς kc ω x k‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq (s.spin_unit hς kc ω x)
  nlinarith only [hh]

/-- A bounded cutoff followed by a Whitney contraction preserves
square integrability of each annihilation amplitude. -/
lemma mod_L2 (hτ : 0 < τ) (hς : 0 < ς) (hd : 2^kc ∣ L) {J J' : Region d L}
    (he : layer J J' ⊆ Iᶜ) {φ : ReadSpace I τ P ι → Sites d L → ℝ}
    (hm : ∀ x, Measurable fun ω => φ ω x) (hb : ∀ ω x, φ ω x ∈ Set.Icc (0:ℝ) 1)
    (i : κ) (a : TJConf ↥I) (Y : Finset ↥Iᶜ) (x : ↥(layer J J')) (j : Fin 2) :
    MemLp (fun ω => modTexVec (φ ω) (s.T (layer J J') ς kc ω) (s.spin ς kc ω)
      (s.f ω i a) Y x j) 2 (readMeasure I τ P ι) := by
  have ht : MemLp (fun ω => ∑ y,
      s.T (layer J J') ς kc ω x y * annihilate y (s.f ω i a) Y) 2 (readMeasure I τ P ι) :=
    memLp_finsetSum _ fun y _ => mul_L2 (s.mT _ ς kc x y)
      (fun ω => contraction_entry (s.contraction he hς hd ω) x y) (ann_L2 s hτ i a y Y)
  have hφ (ω) : ‖(φ ω x.val : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (hb ω x.val).1]
    exact (hb ω x.val).2
  have hv := mul_L2 (Complex.continuous_ofReal.measurable.comp (hm x.val)) hφ ht
  simp only [modTexVec,Pi.smul_apply,smul_eq_mul,Pi.star_apply,Complex.star_def]
  simp_rw [mul_comm _ (conj (s.spin ς kc _ x.val j))]
  exact mul_L2 (Complex.continuous_conj.measurable.comp (s.mSpin ς kc _ j))
    (fun ω => by simpa using spin_entry s hς kc ω x.val j) hv

end WeakExchange.FullCharge
