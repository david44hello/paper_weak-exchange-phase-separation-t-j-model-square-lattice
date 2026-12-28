-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Prop61FrameFirst
public import SquareTJ.Prop61FrameKin
import Mathlib

/-!
# Summing the two surfaces in finite volume (`SquareTJ.Prop61FrameSum`)

`finite_sum` combines the averaged comparison with bounds for one cube on each surface.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Prop61Frame

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.CellSurface
open WeakExchange.GlueAverage
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

local instance instDecidableEqSitesFrameSum {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L] {R w : ℝ} {p l q kc T : ℕ} [NeZero p]

lemma mean_swap {A B : Type} [Fintype A] [Fintype B] (π : Law A) (ν : Law B) (g : A → B → ℝ) :
    π.mean (fun i => ν.mean (g i)) = ν.mean (fun a => π.mean fun i => g i a) := by
  simp only [Law.mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [NeZero p] in
lemma shift_pos_of_draw (hq : 2 ≤ q) (z : Draw .d2 L q p l) (hz : 0 < (draws .d2 L hq p l).weight z) :
    0 < (shifts hq).weight z.1.1 := by
  by_contra hn
  have h0 : (shifts hq).weight z.1.1 = 0 := le_antisymm (not_lt.mp hn) ((shifts hq).nonnegative _)
  have h1 : (draws .d2 L hq p l).weight z = (shifts hq).weight z.1.1 /
      (Fintype.card (PartDraw .d2 L p l) : ℝ) / (Fintype.card (PartDraw .d2 L p l) : ℝ) := rfl
  rw [h1, h0, zero_div, zero_div] at hz
  exact lt_irrefl _ hz

/-- Mean charge of one cube on the second surface. -/
theorem second_cube {O : Region .d2 L} (hq : 2 ≤ q) {ς ζ θ c b S2 Cb Ev Gv Eβ EV : ℝ}
    (K : Cells .d2 L R w) (hc : 0 ≤ c) (hb : 0 ≤ b) (hCb : 0 ≤ Cb) (hEv : 0 ≤ Ev) (hGv : 0 ≤ Gv)
    (Φ : Wave .d2 L) (Q : Sites .d2 L) (βa Va : Sites .d2 L → ℝ)
    (hstrip : (Outside.unifSiteLaw .d2 L).mean (fun a => (section8JointLaw2D hq p l).mean fun s =>
      R ^ 2 * crudeQ2D ς ζ R kc s.2 (snappedBoundary p l (Geometry.outerSet T O) (shiftSite s.1) s.2)
        (cube q Q) (translateWave a Φ)) ≤ S2)
    (hbad : ∀ a, (section8JointLaw2D hq p l).mean (fun s => drawBad p l q K θ s.2
      (snappedBoundary p l (Geometry.outerSet T O) (shiftSite s.1) s.2) (translateWave a Φ) Q) ≤
        Cb * βa a)
    (hemp : ∀ a, (section8JointLaw2D hq p l).mean (fun s => drawEmpty p l q K θ s.2
      (snappedBoundary p l (Geometry.outerSet T O) (shiftSite s.1) s.2) (translateWave a Φ) Q) ≤
        Ev * Va a + Gv * βa a)
    (hβ : (Outside.unifSiteLaw .d2 L).mean βa ≤ Eβ) (hV : (Outside.unifSiteLaw .d2 L).mean Va ≤ EV) :
    (Outside.unifSiteLaw .d2 L).mean (fun a => (section8JointLaw2D hq p l).mean fun s =>
      coldCharge ((q : ℝ) / R) w c b
        (R ^ 2 * crudeQ2D ς ζ R kc s.2
          (snappedBoundary p l (Geometry.outerSet T O) (shiftSite s.1) s.2) (cube q Q)
          (translateWave a Φ))
        (drawBad p l q K θ s.2 (snappedBoundary p l (Geometry.outerSet T O) (shiftSite s.1) s.2)
          (translateWave a Φ) Q)
        (drawEmpty p l q K θ s.2 (snappedBoundary p l (Geometry.outerSet T O) (shiftSite s.1) s.2)
          (translateWave a Φ) Q)) ≤
      c * S2 + b * (Cb * Eβ) + c * (Ev * EV + Gv * Eβ) + c / w * ((q : ℝ) / R) := by
  let ν := Outside.unifSiteLaw .d2 L
  refine (ν.mean_le fun a _ => mean_coldCharge (section8JointLaw2D hq p l) hc hb le_rfl
    (hbad a) (hemp a)).trans ?_
  simp only [Law.mean_scale] at hstrip
  simp only [Law.mean_add, Law.mean_scale, Law.mean_const]
  have h1 := mul_le_mul_of_nonneg_left hstrip hc
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hβ hCb) hb
  have h3 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hV hEv)
    (mul_le_mul_of_nonneg_left hβ hGv)) hc
  linarith

set_option maxHeartbeats 1000000 in
/-- **The finite-volume estimate** from the joined trials and the bounds for one cube. -/
theorem finite_sum {P ε μ ς ζ θ a c b A1 V1 X1 A2 : ℝ} (hq : 2 ≤ q) (hp : CellParams L p l)
    (hd : q ∣ L) (hL : 2 * q < L) (hR : 1 ≤ R) (hw : 4 ≤ w) (hl : (l : ℝ) ≤ R)
    (hs : 1100 * w ≤ (q : ℝ) / R) (hbig : 2 * bondBudget .d2 * w ≤ R)
    (hT : 10 * w * R ≤ (T : ℝ)) (hT' : (T : ℝ) ≤ 11 * w * R) (hTl : 2 * l ≤ T + 1)
    (hε : 0 ≤ ε) (hP : P ≤ 1 / w ^ 2) (hsea : GluePrice.seaBulkDefect .d2 L R μ ≤ 1 / w ^ 2)
    (hleast : IsLeast (Set.image (fun Ψ : Wave .d2 L => surfaceEnergy .d2 R μ Finset.univ Ψ)
      {Ψ : Wave .d2 L | nsq Ψ = 1}) ((-P) * vol .d2 R (Finset.univ : Region .d2 L)))
    {S : Region .d2 L} (hS : S ⊆ corners .d2 L q) {f g : Wave .d2 L} (hn : nsq g = 1)
    (hg : surfaceEnergy .d2 R μ Finset.univ g ≤ (-P + ε) * vol .d2 R (Finset.univ : Region .d2 L))
    (K : Cells .d2 L R w) (vE γ : Sites .d2 L → ℝ)
    (htrial : ∀ (t : ShiftDraw .d2 q) (P₁ P₂ : PartDraw .d2 L p l) (x : Sites .d2 L),
      0 < (shifts hq).weight t →
      ∃ (κ : Type) (_ : Fintype κ) (Ξ : TJConf (Sites .d2 L) → EuclideanSpace ℂ κ),
        nsq Ξ = 1 ∧ surfaceEnergy .d2 R μ Finset.univ Ξ ≤
          jointPrice R μ (snappedBoundary p l (S.biUnion (cube q)) (shiftSite t) P₁)
            (snappedBoundary p l (Geometry.outerSet T (S.biUnion (cube q))) (shiftSite t) P₂)
            f (translateWave x g)
            (firstCharge p l q kc K ς ζ θ a c b P₁ (S.biUnion (cube q))
              (snappedBoundary p l (S.biUnion (cube q)) (shiftSite t) P₁) f)
            (secondCharge p l q kc K ς ζ θ c b P₂ (S.biUnion (cube q))
              (snappedBoundary p l (Geometry.outerSet T (S.biUnion (cube q))) (shiftSite t) P₂)
              (translateWave x g)))
    (h1 : ∀ Q ∈ surfaceCubes .d2 q (S.biUnion (cube q)),
      (section8JointLaw2D hq p l).mean (fun s => hotCharge ((q : ℝ) / R) w a c b
        (R ^ 2 * crudeQ2D ς ζ R kc s.2
          (snappedBoundary p l (S.biUnion (cube q)) (shiftSite s.1) s.2) (cube q Q) f)
        (drawBad p l q K θ s.2 (snappedBoundary p l (S.biUnion (cube q)) (shiftSite s.1) s.2) f Q)
        (drawEmpty p l q K θ s.2 (snappedBoundary p l (S.biUnion (cube q)) (shiftSite s.1) s.2)
          f Q)) ≤
        A1 * ((q : ℝ) / R) + V1 / ((q : ℝ) / R) * vE Q +
          X1 / ((q : ℝ) / R) * min (γ Q) (((q : ℝ) / R) ^ 2))
    (h2 : ∀ Q ∈ surfaceCubes .d2 q (S.biUnion (cube q)),
      (Outside.unifSiteLaw .d2 L).mean (fun x => (section8JointLaw2D hq p l).mean fun s =>
        coldCharge ((q : ℝ) / R) w c b
          (R ^ 2 * crudeQ2D ς ζ R kc s.2 (snappedBoundary p l
            (Geometry.outerSet T (S.biUnion (cube q))) (shiftSite s.1) s.2) (cube q Q)
            (translateWave x g))
          (drawBad p l q K θ s.2 (snappedBoundary p l
            (Geometry.outerSet T (S.biUnion (cube q))) (shiftSite s.1) s.2) (translateWave x g) Q)
          (drawEmpty p l q K θ s.2 (snappedBoundary p l
            (Geometry.outerSet T (S.biUnion (cube q))) (shiftSite s.1) s.2) (translateWave x g) Q)) ≤
        A2 * ((q : ℝ) / R)) :
    let O := S.biUnion (cube q)
    (-P) * (Exterior.law hq p l O).mean (vol .d2 R) -
        ε * vol .d2 R (Finset.univ : Region .d2 L) -
        (A1 + A2 + errCoeff / w) * ((q : ℝ) / R) * ((surfaceCubes .d2 q O).card : ℝ) -
        V1 / ((q : ℝ) / R) * (∑ Q ∈ surfaceCubes .d2 q O, vE Q) -
        X1 / ((q : ℝ) / R) * (∑ Q ∈ surfaceCubes .d2 q O, min (γ Q) (((q : ℝ) / R) ^ 2)) ≤
      (Exterior.law hq p l O).mean (fun I => surfaceEnergy .d2 R μ I f) := by
  intro O
  let QO := surfaceCubes .d2 q O
  let F : Draw .d2 L q p l → ℝ := fun z => firstCharge p l q kc K ς ζ θ a c b z.1.2 O
    (snappedBoundary p l O (shiftSite z.1.1) z.1.2) f
  let G : Draw .d2 L q p l → Sites .d2 L → ℝ := fun z x => secondCharge p l q kc K ς ζ θ c b z.2 O
    (snappedBoundary p l (Geometry.outerSet T O) (shiftSite z.1.1) z.2) (translateWave x g)
  have hcore := finite_core (T := T) (F := F) (G := G) (f := f) hq hp hd hL hR hw hl hs hbig hT hT'
    hTl hε hP hsea hS hn hg (fun z hz x => by
      have ht : 0 < (shifts hq).weight z.1.1 := shift_pos_of_draw hq z hz
      obtain ⟨κ, _, Ξ, hΞ, hE⟩ := htrial z.1.1 z.1.2 z.2 x ht
      have hI : left O z = snappedBoundary p l O (shiftSite z.1.1) z.1.2 := snapped_eq O _ _
      have hJ : right T O z =
          snappedBoundary p l (Geometry.outerSet T O) (shiftSite z.1.1) z.2 := snapped_eq _ _ _
      rw [hI, hJ]
      exact (floor_vector hleast Ξ hΞ).trans hE)
  have hF : (draws .d2 L hq p l).mean F ≤ ∑ Q ∈ QO, (A1 * ((q : ℝ) / R) +
      V1 / ((q : ℝ) / R) * vE Q + X1 / ((q : ℝ) / R) * min (γ Q) (((q : ℝ) / R) ^ 2)) := by
    have he : (draws .d2 L hq p l).mean F = (section8JointLaw2D hq p l).mean fun s =>
        firstCharge p l q kc K ς ζ θ a c b s.2 O (snappedBoundary p l O (shiftSite s.1) s.2) f := by
      rw [mean_joint_eq]
      exact mean_draws_first hq fun t P₁ => firstCharge p l q kc K ς ζ θ a c b P₁ O
        (snappedBoundary p l O (shiftSite t) P₁) f
    rw [he]
    unfold firstCharge
    rw [Law.mean_sum]
    exact Finset.sum_le_sum h1
  have hG : (draws .d2 L hq p l).mean (fun z => (Outside.unifSiteLaw .d2 L).mean (G z)) ≤
      ∑ _Q ∈ QO, A2 * ((q : ℝ) / R) := by
    rw [mean_swap]
    have he : ∀ x, (draws .d2 L hq p l).mean (fun z => G z x) =
        ∑ Q ∈ QO, (section8JointLaw2D hq p l).mean fun s => coldCharge ((q : ℝ) / R) w c b
          (R ^ 2 * crudeQ2D ς ζ R kc s.2 (snappedBoundary p l
            (Geometry.outerSet T O) (shiftSite s.1) s.2) (cube q Q) (translateWave x g))
          (drawBad p l q K θ s.2 (snappedBoundary p l
            (Geometry.outerSet T O) (shiftSite s.1) s.2) (translateWave x g) Q)
          (drawEmpty p l q K θ s.2 (snappedBoundary p l
            (Geometry.outerSet T O) (shiftSite s.1) s.2) (translateWave x g) Q) := by
      intro x
      rw [← Law.mean_sum, mean_joint_eq]
      exact mean_draws_second hq fun t P₂ => secondCharge p l q kc K ς ζ θ c b P₂ O
        (snappedBoundary p l (Geometry.outerSet T O) (shiftSite t) P₂) (translateWave x g)
    simp only [he]
    rw [Law.mean_sum]
    exact Finset.sum_le_sum h2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
    ← Finset.mul_sum, nsmul_eq_mul] at hF
  rw [Finset.sum_const, nsmul_eq_mul] at hG
  have harea : area q R O = (QO.card : ℝ) * ((q : ℝ) / R) := by
    change (QO.card : ℝ) * ((q : ℝ) / R) ^ (2 - 1) = _
    rw [show 2 - 1 = 1 from rfl, pow_one]
  dsimp only at hcore
  rw [harea] at hcore
  linarith only [hcore, hF, hG]

end SquareTJ.Prop61Frame
