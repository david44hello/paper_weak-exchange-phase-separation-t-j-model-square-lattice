-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ExteriorAll
public import WeakExchange.ExteriorOne
public import WeakExchange.ManyCollar
import Mathlib

/-! # From the measured surface comparison to the physical collar -/

@[expose] public section
noncomputable section
namespace WeakExchange.Exterior
open CellSurface Absorb HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open scoped BigOperators

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w A C₂ : ℝ}
  {u : Sites d L → Kind} {f : Wave d L}

variable {N : ℕ} [NeZero N] {η τ J b : ℝ}

def beta (q l N : ℕ) [NeZero N] (K : Cells d L R w) (τ η : ℝ)
    (u : Sites d L → Kind) (f : Wave d L) :=
  Outside.betaMean l N q (Outside.unifSiteLaw d L) K τ η u f

def empty (q l N : ℕ) [NeZero N] (K : Cells d L R w) (τ η : ℝ)
    (u : Sites d L → Kind) (f : Wave d L) (a : Sites d L) :=
  let Z := Outside.nonVoidZone d L q u
  Outside.labelMean d L l N (Outside.unifSiteLaw d L) Z f
    (Outside.vEmptyObs l N K τ η Z f (enlarged d L q a))

/-- The needed form of the many-body comparison, with finite-volume pressure
and trial-state errors both charged to ξ. Its observables refer to the same
phase and spin measurement as the reduction. Matching this experiment in the
gluing argument is part of the open comparison. -/
def Comparison (q l N : ℕ) [NeZero N] (K : Cells d L R w) (b η τ C₁ C₂ Cw m p ξ : ℝ)
    (u : Sites d L → Kind) (f : Wave d L) (r : ℕ) (π : Law (Region d L)) : Prop :=
  ∃ νe νb : ℝ, νe ≤ 16*b ∧ Cw*νb ≤ 1/w ∧
    GlueComparison q R w m p ξ C₁ Cw νe νb (outerRegion d L q u r) π f
      (empty q l N K τ η u f) (stateGamma d R C₂ q (beta q l N K τ η u f) f)

def regionAt {Z : Region d L} (X : Outside.Sample l N Z f) (τ : ℝ) (i : Fin X.n) :=
  Outside.lowExchangeRegion d L l N τ (X.v i) Z (X.s i)

lemma physical_eq (D : Grid d L q) (K : Cells d L R w) (hu : nsq f = 1)
    (X : Outside.Sample l N (Outside.nonVoidZone d L q u) f)
    (hx : X.Cubes (Outside.unifSiteLaw d L) D K τ η) :
    K.physicalCharge X.ν X.raw (regionAt X τ) (2*η) C₂ q (cubeKinetic d R q f) =
      stateGamma d R C₂ q (beta q l N K τ η u f) f := by
  funext a
  unfold Cells.physicalCharge stateGamma
  rw [hu,mul_one]
  exact congrArg₂ (· + ·) (show _ = _ from hx a 2) rfl

lemma empty_eq (D : Grid d L q) (K : Cells d L R w)
    (X : Outside.Sample l N (Outside.nonVoidZone d L q u) f)
    (hx : X.Cubes (Outside.unifSiteLaw d L) D K τ η) :
    (fun a => X.ν.mean fun i =>
      K.rawEmptyVolume (2*η) (X.raw i) (regionAt X τ i) (enlarged d L q a)) =
      empty q l N K τ η u f :=
  funext fun a => hx a 4

lemma cap_le (W : Window) (K : Cells d L R w) {ι : Type} [Fintype ι]
    (ν : Law ι) (t : ι → Pair d L) (β : Sites d L → ℝ) (hR : 0 < R)
    (hunit : nsq f = 1) (a : Sites d L) :
    min (stateGamma d R C₂ q β f a) (((q:ℝ)/R)^d.toNat) ≤
      pairedCharge d W (fun _ => K) η C₂ q ν t β f a := by
  simp only [pairedCharge,hunit,mul_one]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mul_nonneg (ν.nonnegative i) ?_)
  exact le_min (cells_charge_nonneg K W η C₂ q (t i) a) (by positivity)

omit [NeZero L] in
lemma fee_mono (S : Region d L) {g g' : Sites d L → ℝ} {s c c' a a' : ℝ}
    (hs : 0 < s) (hw : 0 < w) (hb : 0 ≤ b)
    (ha : a ≤ a') (hc : c ≤ c') (hc0 : 0 ≤ c') (hg : ∀ x, 0 ≤ g x) (hgg : ∀ x, g x ≤ g' x) :
    collarPayment d s w b a c S g ≤ collarPayment d s w b a' c' S g' := by
  unfold collarPayment
  exact add_le_add (by gcongr) (mul_le_mul (div_le_div_of_nonneg_right hc hs.le)
    (Finset.sum_le_sum fun i _ => hgg i) (Finset.sum_nonneg fun i _ => hg i) (by positivity))

set_option maxHeartbeats 550000 in
theorem price_from_comparison (d : Dim) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
    ∀ {L q M r l N : ℕ} [NeZero L] [NeZero N] (D : Grid d L q)
      {R w J b τ η C₁ C₂ Cw m p ξ : ℝ} {u : Sites d L → Kind} {f : Wave d L}
      (K : Cells d L R w) (π : Law (Region d L)),
      4 ≤ L → 0 < J → R = polaronR d (4/J) → 0 < R → 1 ≤ w → 42*w*R ≤ (q:ℝ) → 0 ≤ b → 0 ≤ η → 2*η ≤ b →
      0 ≤ C₁ → 0 ≤ Cw → 10 ≤ r → r+10 ≤ M → D.allowed J b M u f → nsq f = 1 →
      π.mean (vol d R) = vol d R (outerRegion d L q u r) →
      ∀ (X : Outside.Sample l N (Outside.nonVoidZone d L q u) f),
      X.Cubes (Outside.unifSiteLaw d L) D K τ η →
      Comparison q l N K b η τ C₁ C₂ Cw m p ξ u f r π →
      let O := outerRegion d L q u r
      let γ := stateGamma d R C₂ q (beta q l N K τ η u f) f
      let s := (q:ℝ)/R
      (-p) * vol d R O - ξ * vol d R (Finset.univ : Region d L) -
        collarPayment d s w b ((C₁+1)*(1+(B+16))) ((C₁+1)*C*3^d.toNat+Cw)
          (collarBoundary d q O) (fun z => min (γ z) (s^d.toNat)) ≤
        π.mean (fun I => localGrand d R m I f) := by
  obtain ⟨B,C,hB,hC,hmain⟩ := many_collar d
  refine ⟨B,C,hB,hC,?_⟩
  intro L q M r l N _ _ D R w J b τ η C₁ C₂ Cw m p ξ u f K π
    hL hJ hRJ hR hw h42 hb hη hηb h₁ hw' hr hrM hf hu hvol X hx hcomp O γ s
  obtain ⟨νe,νb,hνe,hνb,hglue⟩ := hcomp
  have hw3 : w ≤ 3*s := by
    have : 42*w ≤ s := (le_div_iff₀ hR).mpr h42
    linarith
  have hfills (i : Fin X.n) (_ : 0 < X.ν.weight i) (a) (ha : a ∈ collarBoundary d q O) :
      1-b ≤ (X.raw i).cubeOcc D R a := by
    have hn := full_near_collarBoundary D hr hrM hf ha (mem_neighborhood_self q 2 a)
    have h := Outside.rawPair_fits_kind D hJ hf (collarBoundary_subset_corners D.divides _ ha)
      (X.v i) _ (X.s i) (X.positive i)
    rw [hn] at h
    rw [hRJ]
    exact h.1
  have h := hmain X.ν D K X.raw (regionAt X τ) b (2*η) C₁ C₂ Cw νe νb (cubeKinetic d R q f)
    O π f m p p ξ 0 hL (fun i _ => Finset.subset_univ _) hR hw hw3 hb (by positivity) hηb h₁ hw'
    hνe hνb le_rfl (by simp) hvol hfills
  rw [physical_eq D K hu X hx,empty_eq D K X hx,add_zero] at h
  exact h hglue

end WeakExchange.Exterior
