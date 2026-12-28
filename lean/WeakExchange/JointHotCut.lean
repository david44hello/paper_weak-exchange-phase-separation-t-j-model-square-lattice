-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointHotCutSnapped
public import WeakExchange.JointHotCutSecond
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.JointHotCut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open JointState HotCubes
open WeakExchange.Geometry CrudeApply.Strip
open HubbardTexture (sq2)

local instance instDecidableEqSitesFinal {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L] {I J : Region d L}
    {τ R : ℝ} {P : Finset (Region d L)} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The actual interior surface energy and the first-side hopping charge in the strip.
The near sum uses the Section 11 convention of starting at a strip site. -/
def interiorBoundary (R μ ζ : ℝ) (I : Region d L)
    (f : TJConf (Sites d L) → EuclideanSpace ℂ κ) : ℝ :=
  surfaceEnergy d R μ I f + R^2 * (nearHops R ζ I f + hops (boundary d L I) f)

set_option maxHeartbeats 1000000 in
/-- Interior and boundary part of Lemma 14.2. The hot family is selected using
the original exterior expectations. The trial forces the non-full region, removes
holes in the first interior, and multiplies the retained exterior amplitude by χ.
The second interior and its boundary hopping are unchanged. -/
theorem lemma_14_2_interior_boundary (d : Dim) (M : ℝ) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧
    ∀ {L : ℕ} [NeZero L] {R μ : ℝ}, R₀ ≤ R → μ ≤ M →
    ∀ {q m l : ℕ}, 14*R ≤ (q:ℝ) → 8*l ≤ q → q ∣ L → 2*q < L → ValidCellParams L m l →
    ∀ (D : Region d L), D ⊆ corners d L q →
    ∀ (v : Sites d L), (∀ i, (v i).val < q) →
    ∀ (a : PartSample d.toNat L m l),
    let O := D.biUnion (cube q)
    let I := snappedSurface m l O v a
    ∀ {J : Region d L} {τ w ς ζ η : ℝ} {kc : ℕ} {P P' : Finset (Region d L)}
      {ι ι' κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
      [Fintype κ] [Fintype κ'] (s : Side I τ P ι κ) (r : Side J τ P' ι' κ')
      (A : SpinScales d L R w ς ζ η kc) (K K' : Cells d L R w)
      {u : Spinor} (hu : sq2 u = 1) (gap : Wide R (2*w) I J) (σ : Fin 2),
      0 < τ → SectorMixture s.wave → SectorMixture r.wave →
      10*w*R + 6*l ≤ (q:ℝ) → ζ ≤ 1/100 →
      let C := A.collar K K' s r hu gap
      let Q := qCube s R ζ ς kc q
      let B := badCharge s K η q
      let H := hotCubes d q R O Q B
      let S := hotBoundary d R q I H
      let cold := coldCubes d q R O Q B
      ∃ old new : Output d L,
        SectorMixture old ∧ nsq old = 1 ∧
        Resolves (Gluing.productMeasure I J τ P P' ι ι') (C.glue μ).wave old ∧
        Modification C K q H μ σ old new ∧
        SuppOn (fun b => Disjoint (holes b) (I.filter fun x => scaledDist R S x ≤ 3))
          (removed s R S σ).wave ∧
        (∀ ω, (removed s R S σ).mass ω = s.mass ω ∧ (removed s R S σ).pair ω = s.pair ω) ∧
        surfaceEnergy d R μ J new = surfaceEnergy d R μ J r.wave ∧
        hops (boundary d L J) new = hops (boundary d L J) old ∧
        surfaceEnergy d R μ I new ≤ surfaceEnergy d R μ I s.wave +
          areaCost d M * ((q:ℝ)/R)^(d.toNat-1) * H.card ∧
        hops (boundary d L I) new ≤ ∑ z ∈ cold, boundaryPrice R ζ I (cube q z) s.wave old ∧
        nearHops R ζ I new + hops (boundary d L I) new ≤
          2 * nearConst d * ∑ z ∈ cold, Q z ∧
        interiorBoundary R μ ζ I new ≤ surfaceEnergy d R μ I s.wave +
          areaCost d M * ((q:ℝ)/R)^(d.toNat-1) * H.card +
          R^2 * (2 * nearConst d * ∑ z ∈ cold, Q z) := by
  obtain ⟨R₀,h₀,hcut⟩ := snapped_modification d M
  refine ⟨R₀,h₀,?_⟩
  intro L _ R μ hR hμ q m l hq hl hd hL hp D hD v hv a O I
    J τ w ς ζ η kc P P' ι ι' κ κ' _ _ _ _ _ _ s r A K K' u hu gap σ hτ h₁ h₂ hs hz
    C Q B H S cold
  have hq' : 0 < q := by exact_mod_cast (show (0:ℝ) < q by linarith)
  obtain ⟨old,hsec,hn,ho,hmod⟩ := hcut hR hμ hq hl hd hL hp D hD v hv a
    s r C K σ hτ h₁ h₂ hs (by linarith [A.thick] : 1 ≤ 5*ζ*R)
  obtain ⟨new,hm,hsp,hi,hj,hb⟩ := hmod Q B
  have hstrip := strip_bound C K q μ σ hq' hd A hz (localization hp hq' hL hs O v hv a)
    h₂ Q B hτ ho hm
  exact ⟨old,new,hsec,hn,ho,hm,hsp,fun ω => ⟨mass_eq ..,pair_eq ..⟩,hj,second_eq ho hm,hi,hb,
    hstrip,add_le_add hi (mul_le_mul_of_nonneg_left hstrip (sq_nonneg R))⟩

end WeakExchange.JointHotCut
