-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeApplyRows
import Mathlib

/-! # The first Side on every draw, and the angle inequality on its read space -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney JointState Reading WeakExchange.Geometry
open scoped ComplexConjugate

variable {d : Dim} {L kc l : ℕ} [NeZero L] {ς : ℝ} {I : Region d L}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]


variable {m h q : ℕ} {G : PlaneGrid d.toNat L} {O : Region d L}
    {ψ : State d L κ} {τ : ℝ} {P : Finset (Region d L)}

lemma inside_nonempty (hp : ValidCellParams L m l) (hgap : G.HasMinGap h)
    (hh : 2*l ≤ h) (hO : G.IsBoxUnion O) (hne : O.Nonempty) (a : Sample d L q m l) :
    (inside O a).Nonempty := by
  obtain ⟨S,hs,rfl⟩ := hO
  obtain ⟨x,hx⟩ := hne
  obtain ⟨b,hb,_⟩ := Finset.mem_biUnion.mp hx
  have hg : G.HasMinGap (2*l) := fun i p h => hh.trans (hgap i p h)
  rw [inside, snappedSurface_eq_biUnion_snapped_boxes hp _ hg hs]
  let v := shiftToSite (L := L) a.1
  let t := fun i => snapNext L m l (a.2 i) (b i + v i)
  refine ⟨t,Finset.mem_biUnion.mpr ⟨b,hb,?_⟩⟩
  exact (PlaneGrid.mem_box_sites_iff _ t t).mpr fun i =>
    self_mem_torusIco _ (planeGap_pos ..)

/-- The same first side as in the gluing construction before changing the masks. -/
def primary (hp : ValidCellParams L m l) (O : Region d L) (a : Sample d L q m l)
    (τ : ℝ) (hu : nsq ψ = 1) (hi : (inside O a).Nonempty) :
    Side (inside O a) τ (boxes O a) ↥(boxes O a) κ :=
  (ExteriorBoxes.snapped hp O (shiftToSite a.1) a.2 hi).side τ hu

theorem primary_cell (hp : ValidCellParams L m l) (a : Sample d L q m l)
    (τ : ℝ) (hu : nsq ψ = 1) (hi : (inside O a).Nonempty) (x : ↥(inside O a)ᶜ) :
    ((primary hp O a τ hu hi).cell x).val = boxAt hp a.2 x.val :=
  side_index hp O a hi x

/-- Integrate precisely the observable still needed in Lemma 10.2. -/
def readAngle (I : Region d L) (c : Sites d L → ι) (A : Finset ι)
    (Y : Region d L) (ς ζ R : ℝ) (kc : ℕ) (ψ : State d L κ) (ω : ReadSpace I τ P ↥A) :=
  ∑ e ∈ bonds d L (crudeLayer d I (thicken d 1 Y) (4 * ζ * R + 1)),
    obs I A (readWave d τ P ω.1 ψ) (fun X g p => angle c A I ς kc X g p e.1 e.2) ω.2

theorem readAngle_integral {c : Sites d L → ι} {A : Finset ι}
    (hE : ∀ x, x ∈ Iᶜ ↔ c x ∈ A) (hd : 2^kc ∣ L) (Y : Region d L)
    (ς ζ R τ : ℝ) (P : Finset (Region d L)) (ψ : State d L κ) :
    Integrable (readAngle I c A Y ς ζ R kc ψ) (readMeasure I τ P ↥A) ∧
    (∫ ω, readAngle I c A Y ς ζ R kc ψ ω ∂readMeasure I τ P ↥A) =
      ∑ t : ReadOutcome d L τ P, singleAngle I c A Y ς ζ R kc (readWave d τ P t ψ) := by
  have := partialLabelMeasure_sigma I ↥A
  have ha (t) (e : Sites d L × Sites d L) :=
    obs_total A I (readWave d τ P t ψ) (fun X g p => angle c A I ς kc X g p e.1 e.2)
      (fun X g _ => angle_lift c A hE hd ς X g e.1 e.2)
  have hi : Integrable (readAngle I c A Y ς ζ R kc ψ) (readMeasure I τ P ↥A) :=
    integrable_read_prod fun t => integrable_finsetSum _ fun e _ => (ha t e).1
  refine ⟨hi,?_⟩
  unfold readMeasure at hi ⊢
  rw [integral_prod _ hi,integral_count]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [readAngle]
  rw [integral_finsetSum _ (fun e _ => (ha t e).1)]
  exact Finset.sum_congr rfl fun e _ => (ha t e).2

/-- For the specified exterior boxes the angle premise can equivalently
be supplied as a read-measure integral in the first gluing channel. -/
theorem angleMean_iff (hp : ValidCellParams L m l) (hd : 2^kc ∣ L)
    (π : Law (Sample d L q m l)) (O Y : Region d L) (Cang ς ζ s R τ : ℝ)
    (ψ : State d L κ) :
    AngleMean π (inside O) (fun a => boxAt hp a.2) (boxes O) (boxes O)
      Y Cang ς ζ s R kc l τ ψ ↔
    let Ystar := thicken d (ζ * R) Y
    let k := kinetic d Ystar ψ +
      (1 + readBondConst d 1 τ) * (occupation d Ystar ψ / (l:ℝ) ^ (2*d.toNat))
    π.mean (fun a => ∫ ω, readAngle (inside O a) (boxAt hp a.2) (boxes O a) Y ς ζ R kc ψ ω
      ∂readMeasure (inside O a) τ (boxes O a) ↥(boxes O a)) ≤
      Cang / s * (ζ * k + Real.log R / (R * (l:ℝ)) *
        (occupation d Ystar ψ / (l:ℝ) ^ d.toNat + (l:ℝ)^2 * k)) := by
  have he (a : Sample d L q m l) :=
    (readAngle_integral (exterior hp O a) hd Y ς ζ R τ (boxes O a) ψ).2
  simp only [AngleMean,he]

end WeakExchange.CrudeApply
