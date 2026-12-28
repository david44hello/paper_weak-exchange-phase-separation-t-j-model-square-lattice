-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointFreeMaximum
import Mathlib

/-! # Realizing the undoped exchange maximum on the free spins -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

open HubbardDoping.Spin (swapCfg)

section NoHoles
variable {V : Type} [Fintype V] [DecidableEq V]

lemma sum_undoped (f : TJConf V → ℝ) (h : SuppOn (fun η => (holes η).card = 0) f) :
    ∑ η, f η = ∑ σ : Cfg V, f (fun x => some (σ x)) := by
  rw [HubbardDoping.sum_conf, Finset.sum_eq_single (∅ : Finset V)]
  · have he (σ : Cfg V) : HubbardDoping.mkConf ∅ σ = (fun x => some (σ x)) := by
      funext x
      simp [HubbardDoping.mkConf]
    simp [he]
  · intro X _ hx
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hz := h (HubbardDoping.mkConf X σ) (by
      simp only [HubbardDoping.holes_mkConf,Finset.card_eq_zero]
      exact hx)
    simp [hz]
  · simp

def spinAmplitude (ψ : TJConf V → ℝ) (σ : Cfg V) : EuclideanSpace ℂ Unit :=
  WithLp.toLp 2 (fun _ => (ψ (fun x => some (σ x)) : ℂ))

lemma spinAmplitude_norm {ψ : TJConf V → ℝ} (h : SuppOn (fun η => (holes η).card = 0) ψ) :
    (∑ σ, ‖spinAmplitude ψ σ‖^2) = nsq ψ := by
  unfold nsq
  rw [sum_undoped (fun η => ‖ψ η‖^2) (fun η hη => by simp [h η hη])]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [PiLp.norm_sq_eq_of_L2]
  simp [spinAmplitude]

lemma spinAmplitude_singlet {ψ : TJConf V → ℝ} (h : SuppOn (fun η => (holes η).card = 0) ψ)
    (u v : V) : (∑ σ, ‖spinAmplitude ψ (swapCfg u v σ) - spinAmplitude ψ σ‖^2 / 4) =
      Crossover.sngl u v ψ := by
  unfold Crossover.sngl
  rw [sum_undoped _ (by
    intro η hη
    dsimp only at hη ⊢
    split
    · next he =>
        have hz := h (swapAt u v η) (by simpa only [Crossover.holes_swapAt he.1 he.2] using hη)
        simp [hz,h η hη]
    · rfl)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [PiLp.norm_sq_eq_of_L2]
  simp [spinAmplitude, ← Complex.ofReal_sub, swapCfg, swapAt, Function.comp_def]

end NoHoles
local instance instDecidableEqSitesJointFreeSpin {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]

lemma spinAmplitude_exchange (A : Region d L) {ψ : TJConf ↥A → ℝ}
    (h : SuppOn (fun η => (holes η).card = 0) ψ) :
    freeRegionSinglets A A (spinAmplitude ψ) =
      qf (exchangeMat (subGraph (torusGraph d.toNat L) (· ∈ A))) ψ := by
  rw [Crossover.qf_exchangeMat]
  unfold freeRegionSinglets bonds
  rw [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹, ← one_div]
  congr 1
  rw [Finset.sum_filter, Finset.sum_product, ← Finset.sum_coe_sort A]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_coe_sort A]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [dite_eq_left (And.intro u.property v.property)]
  exact if_congr Iff.rfl (spinAmplitude_singlet h u v) rfl

theorem exists_freeSpin (A : Region d L) :
    ∃ f : Cfg ↥A → EuclideanSpace ℂ Unit,
      (∑ σ, ‖f σ‖^2) = 1 ∧ freeRegionSinglets A A f = spinMax A := by
  obtain ⟨ψ,h,hn,he⟩ := ExDensity.exists_exMax (subGraph (torusGraph d.toNat L) (· ∈ A))
  exact ⟨spinAmplitude ψ, (spinAmplitude_norm h).trans hn, (spinAmplitude_exchange A h).trans he⟩

def freeSpin (A : Region d L) : Cfg ↥A → EuclideanSpace ℂ Unit :=
  (exists_freeSpin A).choose

lemma freeSpin_unit (A : Region d L) : (∑ σ, ‖freeSpin A σ‖^2) = 1 :=
  (exists_freeSpin A).choose_spec.1

lemma freeSpin_exchange (A : Region d L) : freeRegionSinglets A A (freeSpin A) = spinMax A :=
  (exists_freeSpin A).choose_spec.2

lemma measurable_region_eval {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    {N : Ω → Region d L} (hm : ∀ z, MeasurableSet {ω | z ∈ N ω}) (f : Region d L → H) :
    Measurable (fun ω => f (N ω)) := by
  classical
  intro B _
  have he : (fun ω => f (N ω)) ⁻¹' B =
      ⋃ T : {T : Region d L // f T ∈ B}, {ω | N ω = T.val} := by
    ext ω
    simp
  rw [he]
  refine MeasurableSet.iUnion fun T => ?_
  have he : {ω | N ω = T.val} = ⋂ x, {ω | x ∈ N ω ↔ x ∈ T.val} := by
    ext ω
    simp [Finset.ext_iff]
  rw [he]
  refine MeasurableSet.iInter fun x => ?_
  by_cases hx : x ∈ T.val
  · simpa [hx] using hm x
  · simpa [hx,Set.compl_ofPred] using (hm x).compl

lemma freeSpin_meas {Ω : Type} [MeasurableSpace Ω] {S : Ω → Region d L}
    (hS : ∀ x, MeasurableSet {ω | x ∈ S ω}) (σ : Cfg (Sites d L)) (k : Unit) :
    Measurable (fun ω => freeSpin (S ω) (fun z => σ z.val) k) := by
  exact measurable_region_eval hS (fun T => freeSpin T (fun z => σ z.val) k)

end WeakExchange.JointState
