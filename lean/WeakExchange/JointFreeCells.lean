-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointFreeSpin
public import WeakExchange.JointMatching
import Mathlib

/-! # Spin energy on the actual two families of selected small boxes -/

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
local instance instDecidableEqSitesJFC {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

/-- The cells of Section 13.2. All sites two steps from a cell must also
belong to the non-full region and the narrower band. -/
def selectFree (R w : ℝ) (I N : Region d L) (P : Finset (Region d L)) :=
  P.filter fun D => ∀ y ∈ thicken d 2 D,
    y ∉ I ∧ y ∈ N ∧ 3 ≤ GluePrice.rescaledDist R I y ∧ GluePrice.rescaledDist R I y ≤ 4*w-1

def freeBand (R w : ℝ) (I N : Region d L) (P : Finset (Region d L)) : Region d L :=
  (selectFree R w I N P).biUnion id


lemma freeBand_meas {Ω : Type} [MeasurableSpace Ω] {N : Ω → Region d L}
    (hm : ∀ z, MeasurableSet {ω | z ∈ N ω}) (R w : ℝ) (I : Region d L)
    (P : Finset (Region d L)) (z : Sites d L) :
    MeasurableSet {ω | z ∈ freeBand R w I (N ω) P} := by
  classical
  have h := measurable_region_eval hm (fun T => if z ∈ freeBand R w I T P then (1:ℝ) else 0)
  simpa using measurableSet_eq_fun h (measurable_const (a := (1:ℝ)))

variable {N N' : Region d L} {l : ℕ}

lemma freeBand_mem (hi : I.Nonempty) {x : Sites d L} (hx : x ∈ freeBand R w I N P) :
    x ∉ I ∧ x ∈ N ∧ 3 ≤ depth R I x ∧ depth R I x ≤ 4*w-1 := by
  obtain ⟨D,hD,hx⟩ := Finset.mem_biUnion.mp hx
  rw [depth_eq hi]
  exact (Finset.mem_filter.mp hD).2 x (Finset.mem_filter.mpr
    ⟨Finset.mem_univ x,x,hx,by simp [GluePrice.torusMaxDist_self']⟩)

lemma freeBand_away (hi : I.Nonempty) (h : Wide R (2*w) I J) (hw : 1 ≤ w) (hR : 1 ≤ R)
    {x : Sites d L} (hx : x ∈ freeBand R w I N P) :
    x ∈ layer I J ∧ GluePrice.gWeight R N x = 0 ∧
      2 ≤ depth R I x ∧ depth R I x ≤ 4*w ∧ 2*w ≤ depth R J x := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := freeBand_mem hi hx
  have he : 2*w ≤ depth R J x := by linarith [h x]
  refine ⟨mem_layer.mpr ⟨h₀,fun hJ => ?_⟩,GluePrice.gWeight_eq_zero_of_mem (by linarith) h₁,
    by linarith,by linarith,he⟩
  linarith [depth_of_near hR (J := J) (x := x) (.inl hJ)]

lemma freeBand_disjoint (hi : I.Nonempty) (hj : J.Nonempty) (h : Wide R (2*w) I J) :
    Disjoint (freeBand R w I N P) (freeBand R w J N' P') := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  linarith [(freeBand_mem hi hx).2.2.2,(freeBand_mem hj hy).2.2.2,h x]

def Boxes (l : ℕ) (P : Finset (Region d L)) : Prop :=
  ∀ D ∈ P, ∃ B : Geometry.TorusBox d.toNat L,
    D = B.sites ∧ ∀ i, l ≤ B.side i ∧ B.side i ≤ 2*l

lemma boxes_of_partition {m : ℕ} (hp : Geometry.ValidCellParams L m l)
    (ω : Geometry.PartSample d.toNat L m l)
    (h : ∀ D ∈ P, ∃ j, D = Geometry.cell L m l ω j) : Boxes l P := by
  intro D hD
  obtain ⟨j,rfl⟩ := h D hD
  exact ⟨Geometry.cellBox L m l ω j,rfl,Geometry.cellSide_bounds hp ω j⟩

def freeRate (d : Dim) (l : ℕ) : ℝ := exchangeDensity d.toNat - 4*d.toReal / (l : ℝ)

lemma freeBand_lower (hl : 1 ≤ l) (hL : 2*l+2 ≤ L) (hb : Boxes l P)
    (hd : (P : Set (Region d L)).PairwiseDisjoint id) (R w : ℝ) (I N : Region d L) :
    freeRate d l * (freeBand R w I N P).card ≤ spinMax (freeBand R w I N P) := by
  apply spinMax_free_lower _ (hd.subset (Finset.filter_subset _ _))
  intro D hD
  obtain ⟨B,rfl,hs⟩ := hb D (Finset.mem_filter.mp hD).1
  obtain ⟨ψ,_,hn,he⟩ := GluePrice.exists_torusBox_antiferromagnet (d := d) hl hL B hs
  exact ⟨ψ,hn,he⟩

omit [NeZero L] in
lemma spinMax_union {A B : Region d L} (hd : Disjoint A B) :
    spinMax A + spinMax B ≤ spinMax (A ∪ B) := by
  have hs := spinMax_split (A ∪ B) (· ∈ A)
  have h₁ : (A ∪ B).filter (· ∈ A) = A := by ext; simp
  have h₂ : (A ∪ B).filter (fun x => x ∉ A) = B := by
    ext x
    rw [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun hp => hp.1.resolve_left hp.2,fun hx => ⟨.inr hx,fun ha => Finset.disjoint_left.mp hd ha hx⟩⟩
  rwa [h₁,h₂] at hs

theorem freeBands_lower (hl : 1 ≤ l) (hL : 2*l+2 ≤ L)
    (hi : I.Nonempty) (hj : J.Nonempty) (h : Wide R (2*w) I J)
    (hb : Boxes l P) (hb' : Boxes l P')
    (hd : (P : Set (Region d L)).PairwiseDisjoint id)
    (hd' : (P' : Set (Region d L)).PairwiseDisjoint id) (N N' : Region d L) :
    let A := freeBand R w I N P ∪ freeBand R w J N' P'
    freeRate d l * A.card ≤ freeRegionSinglets A A (freeSpin A) := by
  intro A
  have he : Disjoint (freeBand R w I N P) (freeBand R w J N' P') := freeBand_disjoint hi hj h
  rw [freeSpin_exchange,show A.card = _ from Finset.card_union_of_disjoint he,Nat.cast_add,mul_add]
  exact le_trans (add_le_add (freeBand_lower hl hL hb hd R w I N)
    (freeBand_lower hl hL hb' hd' R w J N')) (spinMax_union he)

end WeakExchange.JointState
