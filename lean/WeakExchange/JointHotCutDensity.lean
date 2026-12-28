-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointHotCutExterior
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.JointHotCut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open JointState HotCubes
open MeasureTheory Reading
open HubbardDoping (holeVec mkConf)
open HubbardDoping.Body (ampl)

local instance instDecidableEqSitesDensity {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L] {I J : Region d L}
    {τ R : ℝ} {P : Finset (Region d L)} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Exterior hole weight of the original side at a single reading. -/
def density (s : Side I τ P ι κ) (ω : ReadSpace I τ P ι) (y : Sites d L) : ℝ :=
  if hy : y ∈ Iᶜ then ∑ i, outerWeight ⟨y,hy⟩ 1 (s.f ω i) else 0

lemma density_nonneg (s : Side I τ P ι κ) (ω : ReadSpace I τ P ι) (y : Sites d L) :
    0 ≤ density s ω y := by
  unfold density
  split
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact le_rfl

lemma mass_nonneg (s : Side I τ P ι κ) (ω : ReadSpace I τ P ι) : 0 ≤ s.mass ω :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _


def projectHole (y : Sites d L) (f : TJConf (Sites d L) → EuclideanSpace ℂ κ)
    (η : TJConf (Sites d L)) : EuclideanSpace ℂ κ := if η y = none then f η else 0

lemma read_projectHole (ω : ReadOutcome d L τ P) (y : Sites d L)
    (f : TJConf (Sites d L) → EuclideanSpace ℂ κ) :
    readWave d τ P ω (projectHole y f) = projectHole y (readWave d τ P ω f) := by
  funext a
  change (∑ b, readConfMat d L τ P ω a b • projectHole y f b) =
    if a y = none then ∑ b, readConfMat d L τ P ω a b • f b else 0
  by_cases ha : a y = none
  · rw [ite_eq_left ha]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : holes a = holes b
    · have hb : b y = none := Exclusion.mem_holes.mp (h ▸ Exclusion.mem_holes.mpr ha)
      rw [projectHole,ite_eq_left hb]
    · rw [readConfMat_eq_zero_of_holes_ne d L τ P ω h,zero_smul,zero_smul]
  · rw [ite_eq_right ha]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases h : holes a = holes b
    · have hb : b y ≠ none := fun hb => ha (Exclusion.mem_holes.mp (h.symm ▸ Exclusion.mem_holes.mpr hb))
      rw [projectHole,ite_eq_right hb,smul_zero]
    · rw [readConfMat_eq_zero_of_holes_ne d L τ P ω h,zero_smul]

lemma fock_projectHole (s : Side I τ P ι κ) (ω : ReadSpace I τ P ι) (y : ↥Iᶜ) (i : κ)
    (a : TJConf ↥I) (Y : Finset ↥Iᶜ) :
    readFock I s.cell (projectHole y.val s.wave) ω i a Y =
    if y ∈ Y then s.f ω i a Y else 0 := by
  have he (b : TJConf ↥Iᶜ) : Tensor.joinT (regionEquiv I) a b y.val = b y :=
    Tensor.joinT_inr _ a b y
  by_cases hy : y ∈ Y <;>
    simp [Side.f,readFock,read_projectHole,partialLabelFock,ampl,HubbardDoping.holeVec_eq,
      partialSliceWave,projectHole,he,HubbardDoping.mkConf_eq_none,hy]

lemma ann_sq {E : Type} [Fintype E] [DecidableEq E] (y : E) (u : Fock E) :
    ‖annihilate y u‖^2 = ∑ Y, ‖if y ∈ Y then u Y else 0‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have he (Y : Finset E) : ‖annihilate y u Y‖^2 =
      if y ∉ Y then ‖u (insert y Y)‖^2 else 0 := by
    by_cases h : y ∈ Y
    · simp [annihilate_apply,h]
    rw [annihilate_apply,ite_eq_right h,ite_eq_left h,norm_mul,mul_pow,
      Complex.norm_real,Real.norm_eq_abs,sq_abs,sq,jwSign_mul_self,one_mul]
  have hf (Y : Finset E) : ‖if y ∈ Y then u Y else 0‖^2 =
      if y ∈ Y then ‖u Y‖^2 else 0 := by split <;> simp
  simp_rw [he,hf]
  rw [← Finset.sum_filter,← Finset.sum_filter]
  refine Finset.sum_nbij' (insert y) (fun Y => Y.erase y) (by simp) (by simp)
    (fun Y h => Finset.erase_insert (Finset.mem_filter.mp h).2)
    (fun Y h => Finset.insert_erase (Finset.mem_filter.mp h).2) (fun _ _ => rfl)

/-- The exterior error integrates to exactly the original vacancy density. -/
theorem integral_density (s : Side I τ P ι κ) (hτ : 0 < τ) {y : Sites d L} (hy : y ∈ Iᶜ) :
    Integrable (fun ω => density s ω y) (readMeasure I τ P ι) ∧
    (∫ ω, density s ω y ∂readMeasure I τ P ι) = Exclusion.siteWt s.wave y := by
  have he : (fun ω => density s ω y) = fun ω : ReadSpace I τ P ι =>
      nsqSide (readFock I s.cell (projectHole y s.wave) ω) := by
    funext ω
    rw [density,dite_eq_left hy,nsqSide,Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    rw [one_smul,ann_sq,PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun Y _ => by rw [fock_projectHole s ω ⟨y,hy⟩ i a Y]
  rw [he]
  obtain ⟨hi,hn⟩ := readFock_norm I hτ s.disjoint s.cell (projectHole y s.wave)
  refine ⟨hi,hn.trans (Finset.sum_congr rfl fun a _ => ?_)⟩
  by_cases h : a y = none <;> simp [projectHole,h]

end WeakExchange.JointHotCut
