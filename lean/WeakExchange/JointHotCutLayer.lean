-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointHotCutComparison
public import WeakExchange.CrudeApplyStripNear
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.JointHotCut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open JointState HotCubes
open HubbardTexture (sq2)
open MeasureTheory
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesLayer {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L] {I J : Region d L}
    {τ R : ℝ} {P : Finset (Region d L)} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {w ς : ℝ} {kc : ℕ} {P' : Finset (Region d L)} {ι' κ' : Type}
    [Fintype ι'] [DecidableEq ι'] [Fintype κ'] {K H : Type} [Fintype H]
    {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}
    (G : Gluing R w ς kc s r K H) (S : Region d L) (σ : Fin 2)

open Crude Whitney CrudeApply.Strip

variable {ζ : ℝ} {e : Sites d L × Sites d L} {Y : Region d L}
    (ω : ReadPair I J τ P P' ι ι')

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
lemma low_site {x : Sites d L} (hx : x ∈ Iᶜ) (hd : depth R I x ≤ 1) :
    x ∈ layer I J ∧ s.keep R w ω.1 x = 1 ∧ r.keep R w ω.2 x = 0 ∧ G.weight ω x = 0 := by
  have hj : 2*w ≤ depth R J x := by linarith [G.wide x,G.hw]
  refine ⟨mem_layer.mpr ⟨Finset.mem_compl.mp hx,?_⟩,
    keepWeight_eq_one_of_le_one G.hw (s.bound ω.1 x).1.2 hd,
    retained_zero G.pos _ hj,?_⟩
  · intro h
    have he : depth R J x = 0 := by simp [depth,torusDist_eq_zero_of_mem h]
    linarith [G.hw]
  · rw [Gluing.weight,Side.sea,oneSideSeaWeight_eq_zero_of_le_w G.pos (hd.trans G.hw),zero_mul]

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
include G in
lemma low_bond (hz : 4*ζ+1/R ≤ 1) (he : e ∈ nearSurfaceBonds d L I Y (4*ζ*R)) :
    e.1 ∈ Iᶜ ∧ e.2 ∈ Iᶜ ∧ e.1 ≠ e.2 ∧ depth R I e.1 ≤ 1 ∧ depth R I e.2 ≤ 1 := by
  obtain ⟨hb,ha⟩ := Finset.mem_filter.mp he
  obtain ⟨hm,hadj⟩ := Finset.mem_filter.mp hb
  have hr : 0 < R := zero_lt_one.trans_le G.hR
  have h₁ : depth R I e.1 ≤ 4*ζ := (div_le_iff₀ hr).mpr (mem_crudeLayer_iff.mp ha).2.2
  obtain ⟨h₃,h₄⟩ := Finset.mem_product.mp hm
  exact ⟨h₃,h₄,hadj.ne,by linarith [show 0 < 1/R by positivity],
    by linarith [depth_step (W := I) hr hadj.symm]⟩

set_option maxHeartbeats 1000000 in
omit [Fintype ι] [DecidableEq ι] in
/-- A physical layer bond close to the first surface receives only the first channel. -/
theorem layer_edge (hs : SectorMixture r.wave)
    {α : Type} [Fintype α] (F : α → TJConf ↥I → Fock ↥Iᶜ)
    (φ : Sites d L → ℝ)
    (hφ : ∀ z, s.keep R w ω.1 z = 0 → φ z = 0)
    (hw : ∀ z ∈ layer I J, (φ z)^2 + (G.weight ω z)^2 + (r.keep R w ω.2 z)^2 ≤ 1)
    (hz : 4*ζ+1/R ≤ 1) (he : e ∈ nearSurfaceBonds d L I Y (4*ζ*R)) :
    let f := jointWaveFixed G.hd F (r.f ω.2)
      (s.contraction (X := layer I J) Finset.inter_subset_left G.hς G.divides ω.1)
      (r.contraction (X := layer I J) Finset.inter_subset_right G.hς G.divides ω.2)
      φ (r.keep R w ω.2) (G.weight ω) hw
      (G.positive ω) (G.bounded ω) (G.free ω) (G.state ω) (G.spin ω)
    edge f e.1 e.2 = r.mass ω.2 *
      exteriorPair I (whitneyKernel d L ς kc Iᶜ) (labelSpinor Iᶜ s.cell ω.1.2) φ F e.1 e.2 := by
  intro f
  obtain ⟨ha,hb,hn,hx,hy⟩ := low_bond G hz he
  obtain ⟨hxL,_,hx',hx''⟩ := low_site G ω ha hx
  obtain ⟨hyL,_,hy',hy''⟩ := low_site G ω hb hy
  let x : ↥(layer I J) := ⟨e.1,hxL⟩
  let y : ↥(layer I J) := ⟨e.2,hyL⟩
  have hzero (z) (h : z ∈ G.free ω) : φ z = 0 ∧ r.keep R w ω.2 z = 0 ∧ G.weight ω z = 0 :=
    ⟨hφ _ (G.vanish ω z h).1,(G.vanish ω z h).2⟩
  have hsame (z) (h : z ∈ layer I J) (hne : φ z ≠ 0) : G.spin ω z = s.spin ς kc ω.1 z :=
    G.first ω z h (lt_of_not_ge fun high => hne (hφ z (retained_zero G.pos _ high)))
  refine Eq.trans (jointWaveFixed_layer_bond G.hd F (readFock_mixture J r.cell r.wave hs ω.2)
    (s.contraction (X := layer I J) Finset.inter_subset_left G.hς G.divides ω.1)
    (r.contraction (X := layer I J) Finset.inter_subset_right G.hς G.divides ω.2)
    φ (r.keep R w ω.2) (G.weight ω) hw (G.positive ω) (G.bounded ω)
    (G.subset ω) hzero (G.unit ω) (G.norm ω)
    (show x ≠ y from fun h => hn (congrArg Subtype.val h))) ?_
  have h₁ : channelPair φ (s.T (layer I J) ς kc ω.1) (G.spin ω) F x y =
      exteriorPair I (whitneyKernel d L ς kc Iᶜ) (labelSpinor Iᶜ s.cell ω.1.2) φ F e.1 e.2 := by
    simp only [Side.T,whitneyRows,channelPair,exteriorPair,
      modTexVec_eq_weightedG (I := I) (J := J) Finset.inter_subset_left
        (whitneySpin_spec s.nonempty G.hς kc s.cell ω.1.2) φ hsame]
    rfl
  rw [h₁]
  simp [channelPair,modTexVec,seaPairForm,x,y,hx',hy',hx'',hy'',sq2,Side.mass]

lemma old_near (hs : SectorMixture r.wave)
    (hz : 4*ζ+1/R ≤ 1) (he : e ∈ nearSurfaceBonds d L I Y (4*ζ*R)) :
    edge (G.wave ω) e.1 e.2 = r.mass ω.2 * s.bond ς kc ω.1 (fun _ => 1) e.1 e.2 := by
  obtain ⟨ha,hb,_,hx,hy⟩ := low_bond G hz he
  have h₁ := (low_site G ω ha hx).2.1
  have h₂ := (low_site G ω hb hy).2.1
  refine Eq.trans (layer_edge G ω hs (s.f ω.1) (s.keep R w ω.1) (fun _ h => h)
    (fun z _ => G.budget ω z) hz he) ?_
  simp only [Side.bond,exteriorPair,weightedG,h₁,h₂]

lemma trial_near (hs : SectorMixture r.wave)
    (hz : 4*ζ+1/R ≤ 1) (he : e ∈ nearSurfaceBonds d L I Y (4*ζ*R)) :
    edge (trial G S σ ω) e.1 e.2 = r.mass ω.2 * s.bond ς kc ω.1 (keep s R w S ω.1) e.1 e.2 := by
  refine Eq.trans (layer_edge G ω hs ((removed s R S σ).f ω.1) (keep s R w S ω.1)
    (fun z h => by rw [keep,h,zero_mul]) (fun z _ => budget G S ω z) hz he) ?_
  exact congrArg (r.mass ω.2 * ·)
    (bond_of_pair s (removed s R S σ) ω.1 (mass_eq ..) (pair_eq ..) ς kc _ _ _)

lemma old_crossing (he : e ∈ boundary d L I) :
    edge (G.wave ω) e.1 e.2 = r.mass ω.2 * crossing s ς kc ω.1 e := by
  obtain ⟨hm,ha⟩ := Finset.mem_filter.mp he
  have ht := Finset.mem_product.mp hm
  have hd := depth_of_near G.hR (J := I) (x := e.2) (.inr ⟨e.1,ht.1,ha.symm⟩)
  have hl := boundary_snd_mem_layer_left G.separated he
  have hspin := G.first ω _ hl (by linarith [G.hw])
  rw [original_edge G ω he,crossing,dite_eq_left ht,boundaryEdgeCost_eq _ _ _ _
    (s.spin_unit G.hς kc ω.1 e.2),hspin]

lemma vacancy_eq (s : Side I τ P ι κ) (ω : ReadSpace I τ P ι) (x : Sites d L) :
    vacancy s ω x = density s ω x := by
  unfold vacancy density outerWeight
  split
  · simp only [one_smul]
    rw [Finset.sum_comm]
  · rfl

end WeakExchange.JointHotCut
