-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointHotCutComparison
public import WeakExchange.JointSnapped
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.JointHotCut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open JointState HotCubes
open WeakExchange.Geometry
open MeasureTheory

local instance instDecidableEqSitesSnapped {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L] {I J : Region d L}
    {τ R : ℝ} {P : Finset (Region d L)} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ]


theorem localization {q m l : ℕ} (hp : ValidCellParams L m l)
    (hq : 0 < q) (hL : 2*q < L) {w : ℝ} (hs : 10*w*R + 6*l ≤ (q:ℝ))
    (O : Region d L) (v : Sites d L) (hv : ∀ i, (v i).val < q)
    (ω : PartSample d.toNat L m l) :
    let I := snappedSurface m l O v ω
    ∀ z ∈ corners d L q, ((cube q z) ∩ thicken d (10*w*R) (rim d I ∪ rim d Iᶜ)).Nonempty →
      z ∈ surfaceCubes d q O := by
  have hl := hp.l_pos
  intro I z hz hne
  refine CellSurface.collar_localized_of_shift_approx (by omega : 2 ≤ L) hq (D := 2*l)
    (by omega) (by push_cast; linarith) hv ?_ ?_ hz hne
  · intro u hu
    obtain ⟨y, hy, hdist⟩ := exists_mem_shiftSet_lt_two_l_of_mem_snappedSurface hp hu
    exact ⟨y - v, mem_shiftSet.mp hy, by simpa [sub_add_cancel] using hdist⟩
  · intro u hu
    obtain ⟨y, hy, hdist⟩ := exists_not_mem_shiftSet_lt_two_l_of_not_mem_snappedSurface hp hu
    exact ⟨y - v, fun h => hy (mem_shiftSet.mpr h), by simpa [sub_add_cancel] using hdist⟩

/-- Surface cost on the actual snapped interior and hopping on its boundary.
The reference wave is fixed before either expected cube price is supplied. -/
theorem snapped_modification (d : Dim) (M : ℝ) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧
    ∀ {L : ℕ} [NeZero L] {R μ : ℝ}, R₀ ≤ R → μ ≤ M →
    ∀ {q m l : ℕ}, 14*R ≤ (q:ℝ) → 8*l ≤ q → q ∣ L → 2*q < L → ValidCellParams L m l →
    ∀ (D : Region d L), D ⊆ corners d L q →
    ∀ (v : Sites d L), (∀ i, (v i).val < q) →
    ∀ (a : PartSample d.toNat L m l),
    let O := D.biUnion (cube q)
    let I := snappedSurface m l O v a
    ∀ {J : Region d L} {τ w ς ζ : ℝ} {kc : ℕ} {P P' : Finset (Region d L)}
      {ι ι' κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
      [Fintype κ] [Fintype κ'] (s : Side I τ P ι κ) (r : Side J τ P' ι' κ')
      (C : CollarData R w ς kc s r) (K : Cells d L R w) (σ : Fin 2),
      0 < τ → SectorMixture s.wave → SectorMixture r.wave →
      10*w*R + 6*l ≤ (q:ℝ) → 1 ≤ 5*ζ*R →
      ∃ old : Output d L,
        SectorMixture old ∧ nsq old = 1 ∧
        Resolves (Gluing.productMeasure I J τ P P' ι ι') (C.glue μ).wave old ∧
        ∀ qCube BCube : Sites d L → ℝ,
        let H := hotCubes d q R O qCube BCube
        let S := hotBoundary d R q I H
        ∃ new : Output d L, Modification C K q H μ σ old new ∧
          SuppOn (fun η => Disjoint (holes η) (I.filter fun x => scaledDist R S x ≤ 3))
            (removed s R S σ).wave ∧
          surfaceEnergy d R μ I new ≤ surfaceEnergy d R μ I s.wave +
            areaCost d M * ((q:ℝ)/R)^(d.toNat-1) * H.card ∧
          surfaceEnergy d R μ J new = surfaceEnergy d R μ J r.wave ∧
          (∑ e ∈ boundary d L I, edge new e.1 e.2) ≤
            ∑ z ∈ coldCubes d q R O qCube BCube, boundaryPrice R ζ I (cube q z) s.wave old := by
  obtain ⟨R₀,h₀,hcut⟩ := hot_interior d M
  refine ⟨R₀,h₀,?_⟩
  intro L _ R μ hR hμ q m l hq hl hd hL hp D hD v hv a O I
    J τ w ς ζ kc P P' ι ι' κ κ' _ _ _ _ _ _ s r C K σ hτ h₁ h₂ hs hζ
  have hq' : 0 < q := by exact_mod_cast (show (0:ℝ) < q by linarith)
  obtain ⟨old,hsec,ho,hn,_⟩ := (C.glue μ).lemma_13_1_mixture hτ h₁ h₂
  refine ⟨old,hsec,hn,ho,?_⟩
  intro qCube BCube H S
  obtain ⟨new,hm⟩ := modify C K q H μ σ hτ h₁ h₂ ho
  obtain ⟨_,_,hsupp,he⟩ := hcut hR hμ hq hl hd hL hp D hD v a H σ s.wave s.unit h₁
  exact ⟨new,hm,hsupp,(hm.realFirst.surfaceEnergy_eq R μ (Finset.Subset.refl I)).trans_le he,
    hm.realSecond.surfaceEnergy_eq R μ (Finset.Subset.refl J),
    boundary_estimate C K q μ σ hq' hd hζ (localization hp hq' hL hs O v hv a) qCube BCube hm⟩

end WeakExchange.JointHotCut
