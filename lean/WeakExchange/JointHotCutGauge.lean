-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointHotCutRead
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.JointHotCut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open JointState HotCubes

section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The constant sign of the auxiliary coordinate in a change of vacancy gauge. -/
def phase (s t : SignRule V) (A : Finset V) := pairGauge s t ∅ * pairGauge s t A

omit [Fintype V] in
lemma phase_sq (s t : SignRule V) (A : Finset V) : phase s t A * phase s t A = 1 := by
  unfold phase
  rw [mul_mul_mul_comm,pairGauge_sq,pairGauge_sq,one_mul]

omit [Fintype V] in
lemma gauge_union (s t : SignRule V) (X A : Finset V) (h : Disjoint X A) :
    pairGauge s t (X ∪ A) = pairGauge s t X * phase s t A *
      ∏ a ∈ A, ∏ x ∈ X, s.sgn a x * t.sgn a x := by
  induction A using Finset.induction_on with
  | empty => simp [phase,pairGauge_sq]
  | @insert a A ha ih =>
    have haX : a ∉ X := fun hx => Finset.disjoint_left.mp h hx (Finset.mem_insert_self a A)
    have hXA := h.mono_right (Finset.subset_insert a A)
    have he : ∏ x ∈ X, s.sgn x a * t.sgn x a = ∏ x ∈ X, s.sgn a x * t.sgn a x := by
      refine Finset.prod_congr rfl fun x hx => ?_
      have hn : x ≠ a := fun h => haX (h ▸ hx)
      rw [s.anti x a hn,t.anti x a hn,neg_mul_neg]
    rw [show X ∪ insert a A = insert a (X ∪ A) by ext; simp,
      pairGauge_insert s t (by simp [haX,ha]),ih hXA,Finset.prod_union hXA,he,
      Finset.prod_insert ha,phase,phase,pairGauge_insert s t ha]
    ring

lemma gauge_removal (s t : SignRule V) {σ : Fin 2} {A : Finset V} {η : TJConf V}
    (hv : ValidRemoval σ A η) :
    pairGauge s t (holes η) * remSign s A η =
      phase s t A * remSign t A η * pairGauge s t (holes (unfillHoles A η)) := by
  rw [holes_unfillHoles,gauge_union s t _ _ (disjoint_holes_of_validRemoval hv).symm]
  simp only [Finset.prod_mul_distrib]
  change _ = phase s t A * remSign t A η *
    (pairGauge s t (holes η) * phase s t A * (remSign s A η * remSign t A η))
  symm
  calc
    _ = (phase s t A * phase s t A) * (remSign t A η * remSign t A η) *
      (pairGauge s t (holes η) * remSign s A η) := by ring
    _ = _ := by rw [phase_sq,remSign_sq_eq_one,one_mul,one_mul]

def record (I : Finset V) (A : Finset ↥I) := Tensor.joinS (regionEquiv I) A ∅

lemma valid_join (I : Finset V) (A : Finset ↥I) (σ : Fin 2)
    (a : TJConf ↥I) (b : TJConf ↥Iᶜ) :
    ValidRemoval σ (record I A) (splice I a b) ↔ ValidRemoval σ A a := by
  constructor
  · intro h z hz
    exact (Tensor.joinT_inl (regionEquiv I) a b z).symm.trans
      (h _ ((Tensor.inl_mem_joinS (regionEquiv I)).mpr hz))
  · intro h z hz
    obtain ⟨u,rfl⟩ := (regionEquiv I).surjective z
    rcases u with x | y
    · exact (Tensor.joinT_inl _ a b x).trans (h x ((Tensor.inl_mem_joinS _).mp hz))
    · exact (Finset.notMem_empty y ((Tensor.inr_mem_joinS _).mp hz)).elim

lemma restore_join (I : Finset V) (A : Finset ↥I) (a : TJConf ↥I) (b : TJConf ↥Iᶜ) :
    unfillHoles (record I A) (splice I a b) = splice I (unfillHoles A a) b := by
  refine Tensor.funext_split (regionEquiv I) (fun z => ?_) (fun z => ?_) <;>
    simp only [unfillHoles,record,splice,Tensor.inl_mem_joinS,Tensor.inr_mem_joinS,
      Tensor.joinT_inl,Tensor.joinT_inr,Finset.notMem_empty,ite_false]

def parity (n : ℕ) (m : ℕ) : ℝ := ((-1 : ℝ)^m)^n

lemma sign_join (I : Finset V) (A : Finset ↥I) (a : TJConf ↥I) (b : TJConf ↥Iᶜ) :
    remSign (regionGlueSign I) (record I A) (splice I a b) =
      remSign (stdSign ↥I) A a * parity A.card (holes b).card := by
  simp only [remSign,regionGlueSign,record,splice,Tensor.holes_joinT,Tensor.prod_joinS,
    Tensor.glue_ll,Tensor.glue_lr,Finset.prod_empty,mul_one,Finset.prod_mul_distrib,
    Finset.prod_const,parity]

lemma weight_join (I : Finset V) (A : Finset ↥I) (a : TJConf ↥I) (b : TJConf ↥Iᶜ)
    {θ : V → ℝ} (hθ : ∀ z, z ∉ I → θ z = 0) :
    remWeight θ (record I A) (splice I a b) = remWeight (fun z : ↥I => θ z.val) A a := by
  have hh (z : ↥Iᶜ) : θ (regionEquiv I (Sum.inr z)) = 0 :=
    hθ _ (Finset.mem_compl.mp z.property)
  simp only [remWeight,record,splice,Tensor.holes_joinT,Tensor.prod_joinS,Finset.prod_empty,
    hh,Real.cos_zero,Finset.prod_const_one,mul_one]
  rfl

end

end WeakExchange.JointHotCut
