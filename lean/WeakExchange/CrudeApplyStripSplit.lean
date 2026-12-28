-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeApplyStripSpin
import Mathlib

/-! # Splitting other-hole sets and reindexing the dummy spins -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply.Strip

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney JointState Reading
open scoped ComplexConjugate Matrix

variable {V : Type} [Fintype V] [DecidableEq V] (W : Finset V)

def whole (S : Finset ↥W) (T : Finset ↥Wᶜ) : Finset V :=
  Tensor.joinS (regionEquiv W) S T

@[simp] lemma left_mem (S : Finset ↥W) (T : Finset ↥Wᶜ) (x : ↥W) :
    x.val ∈ whole W S T ↔ x ∈ S := Tensor.inl_mem_joinS (regionEquiv W) (a := x)

@[simp] lemma right_mem (S : Finset ↥W) (T : Finset ↥Wᶜ) (y : ↥Wᶜ) :
    y.val ∈ whole W S T ↔ y ∈ T := Tensor.inr_mem_joinS (regionEquiv W) (b := y)

lemma lr (x : ↥W) (y : ↥Wᶜ) : x.val ≠ y.val :=
  fun he => Finset.mem_compl.mp y.property (he ▸ x.property)

lemma whole_left (S : Finset ↥W) (T : Finset ↥Wᶜ) (x : ↥W) :
    insert x.val (whole W S T) = whole W (insert x S) T := by
  refine Tensor.ext_split (regionEquiv W) (fun z => ?_) (fun z => ?_)
  · simp only [regionEquiv_inl,Finset.mem_insert,left_mem,Subtype.val_inj]
  · simp only [regionEquiv_inr,Finset.mem_insert,right_mem,(lr W x z).symm,false_or]

lemma whole_right (S : Finset ↥W) (T : Finset ↥Wᶜ) (y : ↥Wᶜ) :
    insert y.val (whole W S T) = whole W S (insert y T) := by
  refine Tensor.ext_split (regionEquiv W) (fun z => ?_) (fun z => ?_)
  · simp only [regionEquiv_inl,Finset.mem_insert,left_mem,lr W z y,false_or]
  · simp only [regionEquiv_inr,Finset.mem_insert,right_mem,Subtype.val_inj]

lemma sum_whole {B : Type} [AddCommMonoid B] (F : Finset V → B) :
    ∑ X, F X = ∑ S : Finset ↥W, ∑ T : Finset ↥Wᶜ, F (whole W S T) := by
  symm
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_bijective (fun p => whole W p.1 p.2) ⟨?_,?_⟩ _ _ (fun _ => rfl)
  · intro p q hpq
    exact Prod.ext ((Tensor.joinS_inj (regionEquiv W)).mp hpq).1
      ((Tensor.joinS_inj (regionEquiv W)).mp hpq).2
  · intro X
    obtain ⟨S,T,he⟩ := Tensor.exists_joinS (regionEquiv W) X
    exact ⟨(S,T),he⟩

def stitch (σ : Cfg ↥W) (τ : Cfg ↥Wᶜ) : Cfg V :=
  fun x => if hx : x ∈ W then σ ⟨x,hx⟩ else τ ⟨x,Finset.mem_compl.mpr hx⟩

@[simp] lemma stitch_l (σ : Cfg ↥W) (τ : Cfg ↥Wᶜ) (x : ↥W) :
    stitch W σ τ x.val = σ x := by simp [stitch,x.property]

@[simp] lemma stitch_r (σ : Cfg ↥W) (τ : Cfg ↥Wᶜ) (y : ↥Wᶜ) :
    stitch W σ τ y.val = τ y := by simp [stitch,Finset.mem_compl.mp y.property]

lemma sum_stitch {B : Type} [AddCommMonoid B] (F : Cfg V → B) :
    ∑ ρ, F ρ = ∑ σ : Cfg ↥W, ∑ τ : Cfg ↥Wᶜ, F (stitch W σ τ) := by
  symm
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_bijective (fun p => stitch W p.1 p.2) ⟨?_,?_⟩ _ _ (fun _ => rfl)
  · intro p q hpq
    exact Prod.ext (funext fun x => by simpa only [stitch_l] using congrFun hpq x.val)
      (funext fun y => by simpa only [stitch_r] using congrFun hpq y.val)
  · intro ρ
    exact ⟨(fun x => ρ x.val,fun y => ρ y.val),by funext z; simp [stitch]⟩

lemma sum_pad {B : Type} [AddCommMonoid B] (F : Cfg V → B)
    (hz : ∀ ρ, (∃ y : ↥Wᶜ, ρ y.val ≠ 0) → F ρ = 0) :
    ∑ ρ, F ρ = ∑ σ, F (stitch W σ 0) := by
  rw [sum_stitch W]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_eq_single 0 ?_ (by simp)
  intro τ _ hn
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hn
  exact hz _ ⟨y,by rw [stitch_r]; exact hy⟩

lemma mk_stitch (S : Finset ↥W) (T : Finset ↥Wᶜ) (σ : Cfg ↥W) (τ : Cfg ↥Wᶜ) :
    mkConf (whole W S T) (stitch W σ τ) =
      Tensor.joinT (regionEquiv W) (mkConf S σ) (mkConf T τ) := by
  funext z
  obtain ⟨x,rfl⟩ := (regionEquiv W).surjective z
  rcases x with x | y
  · rw [Tensor.joinT_inl]
    simp only [mkConf,regionEquiv_inl,left_mem,stitch_l]
  · rw [Tensor.joinT_inr]
    simp only [mkConf,regionEquiv_inr,right_mem,stitch_r]

lemma dummy_iff (S : Finset ↥W) (T : Finset ↥Wᶜ) (σ : Cfg ↥W) (τ : Cfg ↥Wᶜ) :
    (∀ x ∈ whole W S T, stitch W σ τ x = 0) ↔
      (∀ x ∈ S, σ x = 0) ∧ (∀ y ∈ T, τ y = 0) := by
  constructor
  · intro h
    exact ⟨fun x hx => (stitch_l W σ τ x).symm.trans (h _ ((left_mem ..).mpr hx)),
      fun y hy => (stitch_r W σ τ y).symm.trans (h _ ((right_mem ..).mpr hy))⟩
  · rintro ⟨hs,ht⟩ z
    obtain ⟨x,rfl⟩ := (regionEquiv W).surjective z
    rcases x with x | y
    · simpa only [regionEquiv_inl,left_mem,stitch_l] using hs x
    · simpa only [regionEquiv_inr,right_mem,stitch_r] using ht y

lemma sign_left (S : Finset ↥W) (T : Finset ↥Wᶜ) (x : ↥W) :
    (∏ z ∈ whole W S T, (regionGlueSign W).sgn z x.val) = jwSign x S := by
  unfold whole regionGlueSign
  rw [Tensor.prod_joinS]
  change (∏ a ∈ S, (Tensor.glue (regionEquiv W) (stdSign _) (stdSign _)).sgn
    (regionEquiv W (.inl a)) (regionEquiv W (.inl x))) *
    (∏ b ∈ T, (Tensor.glue (regionEquiv W) (stdSign _) (stdSign _)).sgn
    (regionEquiv W (.inr b)) (regionEquiv W (.inl x))) = _
  simp only [Tensor.glue_ll, Tensor.glue_rl, Finset.prod_const_one, mul_one, jwSign_eq_prod_stdSign]

lemma sign_right (S : Finset ↥W) (T : Finset ↥Wᶜ) (y : ↥Wᶜ) :
    (∏ z ∈ whole W S T, (regionGlueSign W).sgn z y.val) = (-1:ℝ)^S.card * jwSign y T := by
  unfold whole regionGlueSign
  rw [Tensor.prod_joinS]
  change (∏ a ∈ S, (Tensor.glue (regionEquiv W) (stdSign _) (stdSign _)).sgn
    (regionEquiv W (.inl a)) (regionEquiv W (.inr y))) *
    (∏ b ∈ T, (Tensor.glue (regionEquiv W) (stdSign _) (stdSign _)).sgn
    (regionEquiv W (.inr b)) (regionEquiv W (.inr y))) = _
  simp only [Tensor.glue_lr, Tensor.glue_rr, Finset.prod_const, jwSign_eq_prod_stdSign]

end WeakExchange.CrudeApply.Strip
