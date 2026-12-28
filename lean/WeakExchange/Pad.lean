-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.OpenCube
public import HubbardCoexistence.Phys.Compare.Transfer
import Mathlib

/-! # Extending a wave by a fixed occupied configuration -/

@[expose] public section
noncomputable section
namespace WeakExchange.Pad
open HubbardCoexistence HubbardCoexistence.Phys
open scoped InnerProductSpace

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable (e : V ↪ W)

def put (η : TJConf V) : TJConf W := Function.extend e η (fun _ => some 0)

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
@[simp] lemma put_apply (η : TJConf V) (x : V) : put e η (e x) = η x :=
  e.injective.extend_apply _ _ _

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
lemma put_out (η : TJConf V) {x : W} (hx : x ∉ Set.range e) : put e η x = some 0 :=
  Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using hx)

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
lemma put_inj : Function.Injective (put e) := by
  intro η ξ he
  funext x
  simpa only [put_apply] using congrFun he (e x)

omit [DecidableEq V] in
lemma put_holes (η : TJConf V) : holes (put e η) = (holes η).map e := by
  ext x
  by_cases hx : x ∈ Set.range e
  · obtain ⟨y,rfl⟩ := hx
    simp
  · simp only [mem_holes,put_out e η hx, Finset.mem_map]
    exact iff_of_false (by simp) (fun ⟨y,_,he⟩ => hx ⟨y,he⟩)

omit [Fintype V] [Fintype W] in
lemma put_swap (η : TJConf V) (x y : V) :
    swapAt (e x) (e y) (put e η) = put e (swapAt x y η) := by
  funext z
  by_cases hx : z = e x
  · subst z; simp [swapAt]
  by_cases hy : z = e y
  · subst z; simp [swapAt]
  rw [Compare.swapAt_of_ne _ hx hy]
  by_cases hz : z ∈ Set.range e
  · obtain ⟨t,rfl⟩ := hz
    rw [put_apply,put_apply,Compare.swapAt_of_ne _ (by exact fun h => hx (congrArg e h))
      (by exact fun h => hy (congrArg e h))]
  · rw [put_out e _ hz,put_out e _ hz]

def liftWave (f : TJConf V → ℝ) : TJConf W → ℝ :=
  Function.extend (put e) f (fun _ => 0)

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
@[simp] lemma lift_apply (f : TJConf V → ℝ) (η : TJConf V) :
    liftWave e f (put e η) = f η := (put_inj e).extend_apply _ _ _

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
lemma lift_out (f : TJConf V → ℝ) {ξ : TJConf W} (h : ξ ∉ Set.range (put e)) :
    liftWave e f ξ = 0 :=
  Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using h)

lemma lift_sector {h : ℕ} {f : TJConf V → ℝ} (hf : SuppOn (fun ξ => (holes ξ).card = h) f) :
    SuppOn (fun ξ => (holes ξ).card = h) (liftWave e f) := by
  intro ξ hξ
  by_cases he : ξ ∈ Set.range (put e)
  · obtain ⟨η,rfl⟩ := he
    rw [lift_apply]
    exact hf η (by simpa [put_holes] using hξ)
  · exact lift_out e f he

lemma observable (f : TJConf V → ℝ) (w : Finset W → ℝ) :
    ∑ ξ, ‖liftWave e f ξ‖ ^ 2 * w (holes ξ) =
      ∑ η, ‖f η‖ ^ 2 * w ((holes η).map e) := by
  symm
  refine Fintype.sum_of_injective (put e) (put_inj e) _ _ (fun ξ h => ?_) fun η => ?_
  · simp [lift_out e f h]
  · rw [lift_apply,put_holes]

lemma lift_norm (f : TJConf V → ℝ) : nsq (liftWave e f) = nsq f := by
  simpa [nsq] using observable e f (fun _ => 1)

lemma lift_qf (A : TJConf W → TJConf W → ℝ) (f : TJConf V → ℝ) :
    qf A (liftWave e f) = qf (fun ξ η => A (put e ξ) (put e η)) f := by
  symm
  refine Fintype.sum_of_injective (put e) (put_inj e) _ _ (fun ξ h => ?_) fun η => ?_
  · simp [lift_out e f h]
  · refine Fintype.sum_of_injective (put e) (put_inj e) _ _ (fun ξ h => ?_) fun ν => ?_
    · simp [lift_out e f h]
    · rw [lift_apply,lift_apply]

def sign (s : SignRule W) : SignRule V where
  sgn x y := s.sgn (e x) (e y)
  sq_one _ _ := s.sq_one _ _
  anti _ _ h := s.anti _ _ (fun he => h (e.injective he))

lemma put_holeSign (s : SignRule W) (x y : V) (η : TJConf V) :
    holeSign s (e x) (e y) (put e η) = holeSign (sign e s) x y η := by
  unfold holeSign
  rw [put_holes, ← Finset.map_erase, Finset.prod_map]
  rfl

theorem lift_hopping (s : SignRule W) (G : SimpleGraph W) [DecidableRel G.Adj]
    (K : SimpleGraph V) [DecidableRel K.Adj] (hK : ∀ x y, K.Adj x y ↔ G.Adj (e x) (e y))
    (f : TJConf V → ℝ) :
    qf (tjHopMat s G) (liftWave e f) = qf (tjHopMat (sign e s) K) f := by
  rw [lift_qf]
  congr 1
  funext ξ η
  unfold tjHopMat
  congr 1
  symm
  refine Fintype.sum_of_injective e e.injective _ _ (fun x hx => ?_) fun x => ?_
  · simp [put_out e η hx]
  · refine Fintype.sum_of_injective e e.injective _ _ (fun y hy => ?_) fun y => ?_
    · split_ifs with h
      · have he := congrFun h.2.2.2 y
        simp [put_out e ξ hy, swapAt, h.2.1] at he
      · rfl
    · simp only [← hK, put_apply, put_swap, (put_inj e).eq_iff, put_holeSign]

end WeakExchange.Pad
