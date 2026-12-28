-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointHotCutWave
public import WeakExchange.JointHotCutDensity
public import WeakExchange.JointHotCutBond
public import WeakExchange.HotCubesPrice
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.JointHotCut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open JointState HotCubes
open HubbardTexture (sq2)
open MeasureTheory
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesEdge {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L] {I J : Region d L}
    {τ R : ℝ} {P : Finset (Region d L)} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {w ς : ℝ} {kc : ℕ} {P' : Finset (Region d L)} {ι' κ' : Type}
    [Fintype ι'] [DecidableEq ι'] [Fintype κ'] {K H : Type} [Fintype H]
    {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}
    (G : Gluing R w ς kc s r K H) (S : Region d L) (σ : Fin 2)

def edge {α : Type} [Fintype α] (f : TJConf (Sites d L) → EuclideanSpace ℂ α)
    (x y : Sites d L) : ℝ := ordCost (stdSign _) x y f + ordCost (stdSign _) y x f

lemma sum_bond (s : Side I τ P ι κ) (R : ℝ) (S : Region d L) (σ : Fin 2)
    (ω : ReadSpace I τ P ι) (v : Spinor) (x : ↥I) (y : ↥Iᶜ) (t : ℝ) :
    (∑ j, crossCost v (t:ℂ) x y ((removed s R S σ).f ω j)) =
      ∑ i, bond v x y (s.f ω i) (globalChiS R S x.val) t := by
  rw [sum_removed s R S σ ω (crossCost v (t:ℂ) x y)
    (by simp [crossCost,sideWeight,outerWeight,sideCross])]
  have he : Real.cos (insideAngle I R S x) = globalChiS R S x.val :=
    chiS_eq_globalChiS_of_mem_I R S I x.property
  simp_rw [bond_eq (auxSign_sq I),he]

variable (ω : ReadPair I J τ P P' ι ι') {e : Sites d L × Sites d L}

set_option maxHeartbeats 1200000 in
/-- Both orientations of a physical hop of the modified joint wave,
with both multipliers acting on the original amplitudes. -/
theorem trial_edge (he : e ∈ boundary d L I) :
    let hm := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    edge (trial G S σ ω) e.1 e.2 = r.mass ω.2 *
      ∑ i, bond (G.spin ω e.2) ⟨e.1,hm.1⟩ ⟨e.2,hm.2⟩ (s.f ω.1 i)
        (globalChiS R S e.1) (globalChiS R S e.2) := by
  intro hm
  have hL := boundary_snd_mem_layer_left G.separated he
  let y : ↥(layer I J) := ⟨e.2,hL⟩
  let z : ↥Iᶜ := ⟨e.2,hm.2⟩
  obtain ⟨hφ,hT⟩ := s.pin I J G.hς G.small G.hw G.hR kc ω.1 e he hL
  have hz : e.2 ∉ G.free ω := fun h => one_ne_zero (hφ.symm.trans (G.vanish ω _ h).1)
  have hφ' : r.keep R w ω.2 e.2 = 0 := by
    nlinarith [G.budget ω e.2,sq_nonneg (G.weight ω e.2)]
  have hψ : G.weight ω e.2 = 0 := by
    nlinarith [G.budget ω e.2,sq_nonneg (r.keep R w ω.2 e.2)]
  rw [← sum_bond s R S σ ω.1 (G.spin ω e.2) ⟨e.1,hm.1⟩ z]
  refine joint_boundary_first G.hd ((removed s R S σ).f ω.1) (r.f ω.2)
    (s.contraction (X := layer I J) Finset.inter_subset_left G.hς G.divides ω.1)
    (r.contraction (X := layer I J) Finset.inter_subset_right G.hς G.divides ω.2)
    (keep s R w S ω.1) (r.keep R w ω.2) (G.weight ω) (fun z _ => budget G S ω z)
    (G.positive ω) (G.bounded ω) (G.subset ω) (vanish G S ω) (G.unit ω)
    (fun x hx _ => G.norm ω x hx) ⟨e.1,hm.1⟩ y hz z (globalChiS R S e.2) ?_
  rintro ((a|a)|a)
  · rw [layerDefectIso_inl_inl_inl]
    simp [y,z,keep,hφ,hT,Subtype.ext_iff,mul_ite]
  · rw [layerDefectIso_inl_inl_inr]
    simp [y,hφ']
  · rw [layerDefectIso_inl_inr]
    simp [y,hψ]

set_option maxHeartbeats 1000000 in
theorem original_edge (he : e ∈ boundary d L I) :
    let hm := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    edge (G.wave ω) e.1 e.2 = r.mass ω.2 *
      ∑ i, crossCost (G.spin ω e.2) 1 ⟨e.1,hm.1⟩ ⟨e.2,hm.2⟩ (s.f ω.1 i) := by
  intro hm
  have hL := boundary_snd_mem_layer_left G.separated he
  let y : ↥(layer I J) := ⟨e.2,hL⟩
  let z : ↥Iᶜ := ⟨e.2,hm.2⟩
  obtain ⟨hφ,hT⟩ := s.pin I J G.hς G.small G.hw G.hR kc ω.1 e he hL
  have hz : e.2 ∉ G.free ω := fun h => one_ne_zero (hφ.symm.trans (G.vanish ω _ h).1)
  have hφ' : r.keep R w ω.2 e.2 = 0 := by
    nlinarith [G.budget ω e.2,sq_nonneg (G.weight ω e.2)]
  have hψ : G.weight ω e.2 = 0 := by
    nlinarith [G.budget ω e.2,sq_nonneg (r.keep R w ω.2 e.2)]
  refine joint_boundary_first G.hd (s.f ω.1) (r.f ω.2)
    (s.contraction (X := layer I J) Finset.inter_subset_left G.hς G.divides ω.1)
    (r.contraction (X := layer I J) Finset.inter_subset_right G.hς G.divides ω.2)
    (s.keep R w ω.1) (r.keep R w ω.2) (G.weight ω) (fun z _ => G.budget ω z)
    (G.positive ω) (G.bounded ω) (G.subset ω) (G.vanish ω) (G.unit ω)
    (fun x hx _ => G.norm ω x hx) ⟨e.1,hm.1⟩ y hz z 1 ?_
  rintro ((a|a)|a)
  · rw [layerDefectIso_inl_inl_inl]
    simp [y,z,hφ,hT,Subtype.ext_iff]
  · rw [layerDefectIso_inl_inl_inr]
    simp [y,hφ']
  · rw [layerDefectIso_inl_inr]
    simp [y,hψ]

theorem edge_le (he : e ∈ boundary d L I) :
    edge (trial G S σ ω) e.1 e.2 ≤ 2 * edge (G.wave ω) e.1 e.2 +
      2 * (globalChiS R S e.2 - globalChiS R S e.1)^2 * (r.mass ω.2 * density s ω.1 e.2) := by
  have hm := Finset.mem_product.mp (Finset.mem_filter.mp he).1
  have hv := G.norm ω _ (boundary_snd_mem_layer_left G.separated he)
  have hc := globalChiS_mem_Icc R S e.1
  rw [trial_edge G S σ ω he,original_edge G ω he,density,dite_eq_left hm.2]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    bond_le (s.f ω.1 i) _ hv _ _ (pow_le_one₀ hc.1 hc.2) _) (mass_nonneg r ω.2)) ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  exact le_of_eq (by ring)

theorem edge_zero (he : e ∈ boundary d L I)
    (hz : globalChiS R S e.1 = 0 ∧ globalChiS R S e.2 = 0) :
    edge (trial G S σ ω) e.1 e.2 = 0 := by
  rw [trial_edge G S σ ω he]
  simp [bond,hz.1,hz.2]

end WeakExchange.JointHotCut
