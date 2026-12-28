-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointPhase
import Mathlib

/-! # Resolving a purification into total hole-number sectors -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

variable {V κ : Type} [Fintype V] [DecidableEq V] [Fintype κ]

def holeIndex (η : TJConf V) : Fin (Fintype.card V + 1) :=
  ⟨(holes η).card,Nat.lt_succ_of_le (Finset.card_le_univ _)⟩

/-- Keep a record of the total hole count in a separate factor. -/
def byNumber (f : TJConf V → EuclideanSpace ℂ κ) (η : TJConf V) :
    EuclideanSpace ℂ (Fin (Fintype.card V + 1) × κ) :=
  WithLp.toLp 2 fun p => if holeIndex η = p.1 then f η p.2 else 0

omit [DecidableEq V] [Fintype κ] in
lemma byNumber_mixture (f : TJConf V → EuclideanSpace ℂ κ) : SectorMixture (byNumber f) := by
  rintro ⟨n,i⟩
  refine ⟨n.val,fun η hn => ?_⟩
  exact ite_eq_right fun he => hn (congrArg Fin.val he)

omit [DecidableEq V] in
lemma byNumber_inner (f : TJConf V → EuclideanSpace ℂ κ) (η ζ : TJConf V) :
    ⟪byNumber f η,byNumber f ζ⟫_ℂ =
      if (holes η).card = (holes ζ).card then ⟪f η,f ζ⟫_ℂ else 0 := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type,Finset.sum_eq_single (holeIndex η)]
  · by_cases he : (holes η).card = (holes ζ).card
    · have h : holeIndex ζ = holeIndex η := Fin.ext he.symm
      simp [byNumber,he,h,PiLp.inner_apply]
    · have h : holeIndex ζ ≠ holeIndex η := fun e => he (congrArg Fin.val e.symm)
      simp [byNumber,he,h]
  · intro n _ hn
    simp [byNumber,Ne.symm hn]
  · simp

omit [DecidableEq V] in
lemma byNumber_norm (f : TJConf V → EuclideanSpace ℂ κ) (η : TJConf V) :
    ‖byNumber f η‖^2 = ‖f η‖^2 := by
  rw [← real_inner_self_eq_norm_sq,euclid_inner_real_eq_re,byNumber_inner,ite_eq_left rfl,
    ← euclid_inner_real_eq_re,real_inner_self_eq_norm_sq]

lemma byNumber_nsq (f : TJConf V → EuclideanSpace ℂ κ) :
    nsq (byNumber f) = nsq f :=
  Finset.sum_congr rfl fun η _ => byNumber_norm f η

lemma byNumber_reduced (Y : Finset V) (f : TJConf V → EuclideanSpace ℂ κ) (x y : TJConf ↥Y) :
    complexReduced Y (byNumber f) x y =
      if (holes x).card = (holes y).card then complexReduced Y f x y else 0 := by
  simp only [complexReduced,byNumber_inner,Tensor.holes_joinT,Tensor.card_joinS,
    Nat.add_right_cancel_iff]
  by_cases h : (holes x).card = (holes y).card
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h,mul_zero,Finset.sum_const_zero]

omit [DecidableEq V] in
lemma SectorMixture.inner {f : TJConf V → EuclideanSpace ℂ κ} (h : SectorMixture f)
    {η ζ : TJConf V} (hne : (holes η).card ≠ (holes ζ).card) : ⟪f η,f ζ⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨n,hi⟩ := h i
  by_cases hn : (holes η).card = n
  · rw [hi ζ (fun he => hne (hn.trans he.symm)),inner_zero_right]
  · rw [hi η hn,inner_zero_left]

lemma SectorMixture.reduced {f : TJConf V → EuclideanSpace ℂ κ} (h : SectorMixture f)
    (Y : Finset V) {x y : TJConf ↥Y} (hne : (holes x).card ≠ (holes y).card) :
    complexReduced Y f x y = 0 := by
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [h.inner (by
    rw [Tensor.holes_joinT,Tensor.holes_joinT,Tensor.card_joinS,Tensor.card_joinS]
    exact fun he => hne (Nat.add_right_cancel he)),mul_zero]

lemma byNumber_preserves {κ' : Type} [Fintype κ'] (Y : Finset V)
    {f : TJConf V → EuclideanSpace ℂ κ} {g : TJConf V → EuclideanSpace ℂ κ'}
    (hg : SectorMixture g) (h : complexReduced Y f = complexReduced Y g) :
    complexReduced Y (byNumber f) = complexReduced Y g := by
  funext x y
  rw [byNumber_reduced,h]
  split
  · rfl
  · next hne => exact (hg.reduced Y hne).symm

lemma byNumber_ordCost (f : TJConf V → EuclideanSpace ℂ κ) (s : SignRule V) (x y : V) :
    ordCost s x y (byNumber f) = ordCost s x y f := by
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases hx : η x = none
  · by_cases hy : η y = none
    · simp [hx,hy,byNumber_norm]
    have he : (holes (swapAt x y η)).card = (holes η).card := by
      rw [holes_swapAt_hop hx hy,hopTo,Finset.card_insert_of_notMem,
        Finset.card_erase_add_one (Exclusion.mem_holes.mpr hx)]
      exact fun h => hy (Exclusion.mem_holes.mp (Finset.mem_of_mem_erase h))
    simp only [ite_eq_left hx,ite_eq_right hy,norm_sub_sq_real,real_inner_smul_right,
      norm_smul,mul_pow,byNumber_norm,euclid_inner_real_eq_re,byNumber_inner,ite_eq_left he]
  · simp [hx]

end WeakExchange.JointState
