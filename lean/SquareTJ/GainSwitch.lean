-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainForm
public import SquareTJ.Large31Split
import all SquareTJ.Large31Hops
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbar T2 ee)
open scoped BigOperators ComplexConjugate Classical

variable [Mesh] {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (P : T2 L → ℕ → Prop)

local notation "Ω" => (T2 L → Label (T2 L))
local notation "μ" => allMeasure (T2 L) (T2 L)
local notation "A" => amplAt l v Y g
local notation "I" => cellIdx l v
local notation "fl" => Flipped l v

def freePair (x y : T2 L) (ω : Ω) : ℝ :=
  if ¬fl ω x ∧ ¬fl ω y then ‖A ω y - A ω x‖ ^ 2 else 0

def flipPair (x y : T2 L) (ω : Ω) : ℝ :=
  if ¬fl ω x ∧ ¬fl ω y then ‖A (addFlip l v ω y) x - A (addFlip l v ω x) y‖ ^ 2 else 0

def switchAt (ω : Ω) (x y : T2 L) : Ω :=
  changeB ω (I x) ((ω (I x)).2.map (Equiv.swap x y).toEmbedding)

/-- One directed hop, restricted to the selected cells. -/
def selected (x y : T2 L) (ω : Ω) : ℝ :=
  if Sec l v P ω x then 0 else ‖A (switchAt l v ω x y) y - A ω x‖ ^ 2

lemma switched_zero {x y : T2 L} (hc : I x = I y) (ω : Ω) (hx : fl ω x) :
    selected l v Y g P x y ω = 0 := by
  have hy : fl (switchAt l v ω x y) y := by
    unfold Flipped switchAt changeB
    erw [← hc, Function.update_self]
    exact Finset.mem_map.mpr ⟨x,hx,Equiv.swap_apply_left x y⟩
  unfold selected
  rw [hh_A_zero l v Y g _ y (Finset.mem_insert_self _ _) hy,
    hh_A_zero l v Y g _ x (Finset.mem_insert_self _ _) hx]
  simp

lemma switched_free {x y : T2 L} (hc : I x = I y) (ω : Ω) (hy : ¬fl ω y) :
    selected l v Y g P x y ω = if Sec l v P ω x then 0 else freePair l v Y g x y ω := by
  by_cases hx : fl ω x
  · rw [switched_zero l v Y g P hc ω hx]
    simp [freePair,hx]
  have hf : y ∉ (ω (I x)).2 := by rw [hc]; exact hy
  have he : switchAt l v ω x y = ω := by
    unfold switchAt
    erw [hh_map_fix (show x ∉ (ω (I x)).2 from hx) hf, changeB_self]
  unfold selected freePair
  rw [he, ite_eq_left (And.intro hx hy)]

lemma switched_flip {x y : T2 L} (hc : I x = I y) (hn : x ≠ y) (ω : Ω) (hy : ¬fl ω y) :
    selected l v Y g P x y (addFlip l v ω y) =
      if Sec1 l v P ω x then 0 else flipPair l v Y g x y ω := by
  by_cases hx : fl ω x
  · rw [switched_zero l v Y g P hc _ ((hh_fl_other l v ω hn).mpr hx)]
    simp [flipPair,hx]
  have hh : y ∉ (ω (I x)).2 := by rw [hc]; exact hy
  have he : switchAt l v (addFlip l v ω y) x y = addFlip l v ω x := by
    unfold switchAt changeB addFlip
    rw [← hc, Function.update_self]
    dsimp only
    erw [hh_map_insert' (show x ∉ (ω (I x)).2 from hx) hh, Function.update_idem]
    rfl
  have hsec : Sec l v P (addFlip l v ω y) x ↔ Sec1 l v P ω x := by
    have hh' := sec_add l v P ω y hy
    unfold Sec Sec1 at *
    rw [hc]
    exact hh'
  unfold selected flipPair
  rw [he, ite_eq_left (And.intro hx hy), norm_sub_rev]
  exact if_congr hsec rfl rfl

def payU (x y : T2 L) (ω : Ω) := if Sec l v P ω x then (0:ℝ) else freePair l v Y g x y ω
def payV (x y : T2 L) (ω : Ω) := if Sec1 l v P ω x then (0:ℝ) else flipPair l v Y g x y ω

private theorem selected_split {x y : T2 L} (hc : I x = I y) (hn : x ≠ y) (ω : Ω) :
    selected l v Y g P x y ω = payU l v Y g P x y ω +
      payV l v Y g P x y (hhF (I y) y ω) := by
  have hs (η : Ω) : fl (hhF (I y) y η) y ↔ ¬fl η y := by
    unfold Flipped
    rw [hhF_same]
    exact hhTog_mem y _
  by_cases hy : fl ω y
  · let η := hhF (I y) y ω
    have ht : ¬fl η y := fun h => (hs ω).mp h hy
    have he : addFlip l v η y = ω := by
      refine Eq.trans ?_ (hhF_inv (I y) y ω)
      funext J
      by_cases hj : J = I y
      · subst J
        change addFlip l v η y (I y) = hhF (I y) y η (I y)
        rw [hh_add_same,hhF_same]
        exact Prod.ext rfl (ite_eq_right ht).symm
      · rw [hh_add_other l v η y hj,hhF_other _ _ _ hj]
    have h0 : payU l v Y g P x y ω = 0 := by simp [payU,freePair,hy]
    rw [h0,zero_add]
    exact (congrArg (selected l v Y g P x y) he.symm).trans (switched_flip l v Y g P hc hn η ht)
  · have h := (hs ω).mpr hy
    have h0 : payV l v Y g P x y (hhF (I y) y ω) = 0 := by simp [payV,flipPair,h]
    rw [h0,add_zero]
    exact switched_free l v Y g P hc ω hy

private lemma off_int (p : (Ω) → Prop) (f : (Ω) → ℝ) (hp : MeasurableSet {ω | p ω})
    (hf : Integrable f μ) : Integrable (fun ω => if p ω then 0 else f ω) μ := by
  have h1 : Integrable (fun ω => if p ω then f ω else 0) μ := hh_ite hp hf
  refine (hf.sub h1).congr (Filter.Eventually.of_forall fun ω => ?_)
  by_cases h : p ω <;> simp [h]

def restLink (x y : T2 L) (ω : Ω) : ℝ :=
  payU l v Y g P x y ω + payV l v Y g P x y ω

/-- Integrating the oriented, transported hop gives exactly its free and
flipped parts. The flipped part has the shifted threshold. -/
theorem selected_integral (hg : IsHoleFamily Y g) {x y : T2 L}
    (hc : I x = I y) (hn : x ≠ y) :
    Integrable (selected l v Y g P x y) μ ∧
    Integrable (restLink l v Y g P x y) μ ∧
    (∫ ω, selected l v Y g P x y ω ∂μ) = ∫ ω, restLink l v Y g P x y ω ∂μ := by
  obtain ⟨hu,hv,-⟩ := hh_bond l v Y g hg x y hn hc
  have iu : Integrable (payU l v Y g P x y) μ :=
    off_int (Sec l v P · x) (freePair l v Y g x y) (hh_measB fun B => P (I x) (B (I x)).card) hu
  have iv : Integrable (payV l v Y g P x y) μ :=
    off_int (Sec1 l v P · x) (flipPair l v Y g x y) (hh_measB fun B => P (I x) ((B (I x)).card+1)) hv
  have hm := hhF_mp (I y) y
  have he := hhF_emb (I y) y
  have it := (hm.integrable_comp_emb he).2 iv
  have eq : selected l v Y g P x y =
      fun ω => payU l v Y g P x y ω + payV l v Y g P x y (hhF (I y) y ω) :=
    funext (selected_split l v Y g P hc hn)
  rw [eq]
  refine ⟨iu.add it,iu.add iv,?_⟩
  unfold restLink
  refine (integral_add iu it).trans (Eq.trans ?_ (integral_add iu iv).symm)
  exact congrArg (_ + ·) (hm.integral_comp he (payV l v Y g P x y))

theorem rest_symm {x y : T2 L} (hc : I x = I y) :
    restLink l v Y g P y x = restLink l v Y g P x y := by
  funext ω
  have es : Sec l v P ω y ↔ Sec l v P ω x := by unfold Sec; rw [hc]
  have et := (sec1_congr l v P (ω := ω) hc).symm
  unfold restLink payU payV
  refine congrArg₂ (· + ·) (if_congr es rfl ?_) (if_congr et rfl ?_)
  · unfold freePair
    exact if_congr and_comm (congrArg (· ^ 2) (norm_sub_rev ..)) rfl
  · unfold flipPair
    exact if_congr and_comm (congrArg (· ^ 2) (norm_sub_rev ..)) rfl

end SquareTJ.Large31
