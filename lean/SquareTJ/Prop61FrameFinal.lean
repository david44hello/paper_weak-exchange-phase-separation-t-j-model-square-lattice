-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Prop61FrameHits
import Mathlib

/-!
# Bounds for one cube with the inputs of Sections 5 and 6 (`SquareTJ.Prop61FrameFinal`)

* `first_input`: one cube on the first surface, from Proposition 5.5 and `LabelTypes2D`.
* `second_input`: one cube on the second surface, from Proposition 5.5, `LabelTypes2D` and
  `SecondStrip2D`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Prop61Frame

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.CellSurface
open WeakExchange.GlueAverage
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

local instance instDecidableEqSitesFrameFinal {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L] {R w : ℝ} {p p₁ l l₁ q kc T : ℕ} [NeZero p] [NeZero p₁]

/-- The conclusion of Proposition 5.5 in fixed volume, for all unions of cubes and all waves. -/
def StripBound (p p₁ l l₁ q kc : ℕ) [NeZero p] [NeZero p₁] (L : ℕ) [NeZero L] (hq : 2 ≤ q)
    (W : Window) (ς ζ R C e : ℝ) : Prop :=
  ∀ S ⊆ corners .d2 L q, ∀ Q ∈ corners .d2 L q, ∀ f : Wave .d2 L,
    (section8JointLaw2D hq p l).mean (fun s => R ^ 2 * crudeQ2D ς ζ R kc s.2
      (snappedBoundary p l (S.biUnion (cube q)) (shiftSite s.1) s.2) (cube q Q) f) ≤
      (C / ((q : ℝ) / R)) * ((ζ + e) *
        (Absorb.cubeKinetic .d2 R q f Q + occupation .d2 (Absorb.fiveCube .d2 L q Q) f) +
        ζ⁻¹ * D_pos_phys p₁ l₁ q W R f Q)

/-- One cube on the first surface. -/
theorem first_input (hT : LabelTypes2D) (hq : 2 ≤ q) {W : Window}
    {ς ζ θ η τ a c b C e Cn C₂ c₀ A : ℝ} (K : Cells .d2 L R w) (hkq : K.k ≤ q) (D : Grid .d2 L q)
    (hp : CellParams L p l) (h2l : 2 * l ≤ L) (hR : 2 ≤ R) (hw : 1 ≤ w) (hl : (l : ℝ) ≤ R)
    (hL2 : 2 * q < L) (hL : 80 * w * R ≤ (L : ℝ)) (h40 : 40 * w * R ≤ (q : ℝ)) (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hC : 0 ≤ C) (hCn : 0 ≤ Cn) (h₂ : 0 ≤ C₂) (hA : 0 < A)
    (hc0 : 0 < c₀) (hc1 : c₀ ≤ 1) (hζ : ζ = c₀ / w) (he0 : 0 ≤ e) (he : e ≤ ζ)
    (hθ : 0 < θ) (hθ' : 2 * θ < rhoStarConst .d2) (hη : 0 < η)
    (hη' : 2 * η ≤ cellsEta0 .d2 w θ) (hτ : 0 < τ)
    (hstrip : StripBound p p₁ l l₁ q kc L hq W ς ζ R C e) {S : Region .d2 L}
    (hS : S ⊆ corners .d2 L q)
    (hsurf : SurfaceLaw .d2 R w A q (S.biUnion (cube q)) (Exterior.law hq p l (S.biUnion (cube q))))
    {Q : Sites .d2 L} (hQ : Q ∈ corners .d2 L q) {f : Wave .d2 L} (hf : nsq f = 1)
    (hocc : occupation .d2 (Absorb.fiveCube .d2 L q Q) f ≤
      Cn * (Absorb.cubeKinetic .d2 R q f Q + ((q : ℝ) / R) ^ 2)) :
    (section8JointLaw2D hq p l).mean (fun s => hotCharge ((q : ℝ) / R) w a c b
      (R ^ 2 * crudeQ2D ς ζ R kc s.2
        (snappedBoundary p l (S.biUnion (cube q)) (shiftSite s.1) s.2) (cube q Q) f)
      (drawBad p l q K θ s.2 (snappedBoundary p l (S.biUnion (cube q)) (shiftSite s.1) s.2) f Q)
      (drawEmpty p l q K θ s.2 (snappedBoundary p l (S.biUnion (cube q)) (shiftSite s.1) s.2)
        f Q)) ≤
      areaCoeff a c w (2 * C * (1 + Cn) * (C₂ + 1) / w) * ((q : ℝ) / R) +
        c * 20480 / ((q : ℝ) / R) * vEmptyNoRead2D p l q K τ η Finset.univ f Q +
        excessCoeff a c b (2 * C * (1 + Cn) + C * w / c₀)
          (160 * w * cellsTypesConst .d2 w (2 * η))
          (160 * w ^ 2 * cellsTypesConst .d2 w (2 * η)) (shellCap2D A) / ((q : ℝ) / R) *
          min (gamma2D_phys p p₁ l l₁ q W K τ η C₂ Finset.univ f Q) (((q : ℝ) / R) ^ 2) := by
  have hr : 0 < R := by linarith
  have hw0 : 0 < w := by linarith
  have hs : (0 : ℝ) < (q : ℝ) / R := div_pos (Nat.cast_pos.mpr (by omega)) hr
  have hCt : 0 ≤ cellsTypesConst .d2 w (2 * η) := (cellsTypesConst_pos .d2 hw0.le (by linarith)).le
  have hact := GluePrice.activeCellsConst_pos .d2
  let β := betaNoRead2D p l q K τ η Finset.univ f Q
  let v := vEmptyNoRead2D p l q K τ η Finset.univ f Q
  let X := max 0 (Absorb.cubeKinetic .d2 R q f Q - C₂ * ((q : ℝ) / R) ^ 2) +
    D_pos_phys p₁ l₁ q W R f Q
  have hX : 0 ≤ X := add_nonneg (le_max_left _ _) (D_pos_phys_nonneg ..)
  have hgam : gamma2D_phys p p₁ l l₁ q W K τ η C₂ Finset.univ f Q = β + X := by
    unfold gamma2D_phys; exact add_assoc _ _ _
  have hK5 : 0 ≤ Absorb.cubeKinetic .d2 R q f Q :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Exclusion.ordTerm_nonneg _ _ _ _ _)
  have hn5 : 0 ≤ occupation .d2 (Absorb.fiveCube .d2 L q Q) f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have h1 := Joining2D.crude2_absorb_into_gamma2D (DQ := D_Q_phys p₁ l₁ q W R f Q) hs hw hc0 hc1 hζ
    he0 he hC hCn h₂ hK5 hn5 hocc (hstrip S hS Q hQ f)
  have hlab := mean_draw_labels hT (Ph := 160 * w / ((q : ℝ) / R)) hw hθ hθ' hη hη' hτ hR hL h40 D hq
    hp h2l K hkq
    (J := fun t P => snappedBoundary p l (S.biUnion (cube q)) (shiftSite t) P)
    (fun t P j => WideStrip2D.snappedBoundary_cells hp h2l _ _ P j)
    (fun t P ht _ => (first_shape hq hsurf t P ht).1) hQ
    (fun P z => hit_first hq hp D hr hw hl K hS P Q z) hf
  rw [hgam]
  refine first_cube hq K hr ha hc hb (by positivity) (by norm_num) (by unfold shellCap2D; positivity)
    (vEmptyNoRead2D_nonneg hr ..) (betaNoRead2D_nonneg ..) hX
    (fun t P ht => drawEmpty_le hR hw (by omega) hL2 (by nlinarith) K θ P hA.le
      (first_shape hq hsurf t P ht).2 f Q) h1 ?_ ?_
  · refine hlab.1.trans_eq ?_
    ring
  · refine hlab.2.trans_eq ?_
    field_simp
    ring

/-- One cube on the second surface. -/
theorem second_input (hT : LabelTypes2D) {G : ℝ} (hq : 2 ≤ q) {W : Window}
    {ς ζ θ η τ c b C e B : ℝ} (K : Cells .d2 L R w) (hkq : K.k ∣ q) (hk0 : K.offset = 0)
    (D : Grid .d2 L q) (hp : CellParams L p l) (h2l : 2 * l ≤ L) (hp₁ : CellParams L p₁ l₁)
    (h2l₁ : 2 * l₁ ≤ L) (hR : 2 ≤ R) (hw : 1 ≤ w) (hl : (l : ℝ) ≤ R)
    (hL : 80 * w * R ≤ (L : ℝ)) (h40 : 40 * w * R ≤ (q : ℝ)) (hc : 0 ≤ c) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hζ : 0 < ζ) (he0 : 0 ≤ e) (he : e ≤ ζ) (hθ : 0 < θ)
    (hθ' : 2 * θ < rhoStarConst .d2) (hη : 0 < η) (hη' : 2 * η ≤ cellsEta0 .d2 w θ) (hτ : 0 < τ)
    (hlT : l ≤ T) (hTq : 16 * T ≤ q) (hT' : (T : ℝ) ≤ 11 * w * R)
    (hcol : 10 * w * R + 3 * ((T + 2 * l : ℕ) : ℝ) ≤ (q : ℝ))
    (hstrip : StripBound p p₁ l l₁ q kc L hq W ς ζ R C e) {S : Region .d2 L}
    (hS : S ⊆ corners .d2 L q) {Φ : Wave .d2 L} (hn : nsq Φ = 1)
    (hbud : R ^ 2 * kinetic .d2 Finset.univ Φ + occupation .d2 Finset.univ Φ ≤
      B * vol .d2 R (Finset.univ : Region .d2 L))
    (hsecond : ∀ M : ℝ, 0 ≤ M →
      (∀ S' ⊆ corners .d2 L q, ∀ Q' ∈ corners .d2 L q,
        (Outside.unifSiteLaw .d2 L).mean (fun x => (section8JointLaw2D hq p l).mean fun s =>
          R ^ 2 * crudeQ2D ς ζ R kc s.2 (snappedBoundary p l (S'.biUnion (cube q)) (shiftSite s.1) s.2)
            (cube q Q') (translateWave x Φ)) ≤ M) →
      ∀ Q ∈ corners .d2 L q,
        (Outside.unifSiteLaw .d2 L).mean (fun x => (section8JointLaw2D hq p l).mean fun s =>
          R ^ 2 * crudeQ2D ς ζ R kc s.2 (snappedBoundary p l
            (Geometry.outerSet T (S.biUnion (cube q))) (shiftSite s.1) s.2)
            (cube q Q) (translateWave x Φ)) ≤ G * M)
    {Q : Sites .d2 L} (hQ : Q ∈ corners .d2 L q) :
    (Outside.unifSiteLaw .d2 L).mean (fun x => (section8JointLaw2D hq p l).mean fun s =>
      coldCharge ((q : ℝ) / R) w c b
        (R ^ 2 * crudeQ2D ς ζ R kc s.2 (snappedBoundary p l
          (Geometry.outerSet T (S.biUnion (cube q))) (shiftSite s.1) s.2) (cube q Q)
          (translateWave x Φ))
        (drawBad p l q K θ s.2 (snappedBoundary p l
          (Geometry.outerSet T (S.biUnion (cube q))) (shiftSite s.1) s.2) (translateWave x Φ) Q)
        (drawEmpty p l q K θ s.2 (snappedBoundary p l
          (Geometry.outerSet T (S.biUnion (cube q))) (shiftSite s.1) s.2) (translateWave x Φ) Q)) ≤
      (c * G * C * (50 * ζ * B) + c / w + c * 184320 * nuEmpty2D p l q K τ η Φ +
        1440 * w * cellsTypesConst .d2 w (2 * η) * (b + c * w) * nuBad2D p l q K τ η Φ +
        c * G * C * ζ⁻¹ * nuD2D p₁ l₁ q W R Φ) * ((q : ℝ) / R) := by
  have hr : 0 < R := by linarith
  have hw0 : 0 < w := by linarith
  have hq0 : 0 < q := by omega
  have hs : (0 : ℝ) < (q : ℝ) / R := div_pos (Nat.cast_pos.mpr hq0) hr
  have hd := D.divides
  have hCt : 0 ≤ cellsTypesConst .d2 w (2 * η) := (cellsTypesConst_pos .d2 hw0.le (by linarith)).le
  let ν := Outside.unifSiteLaw .d2 L
  let s := (q : ℝ) / R
  let N := nuD2D p₁ l₁ q W R Φ
  have hN : 0 ≤ N := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg (ν.nonnegative i) ?_
    exact div_nonneg (D_pos_phys_nonneg ..) (sq_nonneg _)
  let M := C * (50 * ζ * B + ζ⁻¹ * N) * s
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hfirst : ∀ S' ⊆ corners .d2 L q, ∀ Q' ∈ corners .d2 L q,
      ν.mean (fun x => (section8JointLaw2D hq p l).mean fun s =>
        R ^ 2 * crudeQ2D ς ζ R kc s.2 (snappedBoundary p l (S'.biUnion (cube q)) (shiftSite s.1) s.2)
          (cube q Q') (translateWave x Φ)) ≤ M := by
    intro S' hS' Q' hQ'
    refine (ν.mean_le fun x _ => hstrip S' hS' Q' hQ' (translateWave x Φ)).trans ?_
    simp only [Law.mean_scale, Law.mean_add]
    have h5 := mean_five_translate (q := q) hr hd hB hbud Q'
    rw [Law.mean_add] at h5
    have hD := mean_excess_translate (R := R) hr hq0 hp₁ h2l₁ hd W Φ hQ'
    rw [hD]
    have h6 : (ζ + e) * (ν.mean (fun x => Absorb.cubeKinetic .d2 R q (translateWave x Φ) Q') +
        ν.mean fun x => occupation .d2 (Absorb.fiveCube .d2 L q Q') (translateWave x Φ)) ≤
        2 * ζ * (25 * B * s ^ 2) :=
      (mul_le_mul_of_nonneg_left h5 (by linarith)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    refine (mul_le_mul_of_nonneg_left (add_le_add h6 le_rfl) (by positivity)).trans_eq ?_
    dsimp only [M, s, N]
    field_simp
    ring
  have hlab := fun x => mean_draw_labels hT (Ph := 160 * w / ((q : ℝ) / R)) hw hθ hθ' hη hη' hτ hR hL
    h40 D hq hp h2l K (Nat.le_of_dvd hq0 hkq)
    (J := fun t P => snappedBoundary p l (Geometry.outerSet T (S.biUnion (cube q))) (shiftSite t) P)
    (fun t P j => WideStrip2D.snappedBoundary_cells hp h2l _ _ P j)
    (fun t P ht _ => second_shape hq hp hd hlT hTq hcol hS t P ht) hQ
    (fun P z => hit_second hq hp D hr hw hl hT' K hS P Q z)
    ((nsq_translateWave x Φ).trans hn)
  have hβV := mean_beta_translate (p := p) hr hq0 hp h2l hd K hkq hk0 τ η Φ hQ
  refine (second_cube hq (Cb := cellsTypesConst .d2 w (2 * η) * (160 * w / s))
    (Ev := 128 / w * (160 * w / s)) (Gv := w * cellsTypesConst .d2 w (2 * η) * (160 * w / s)) K hc hb
    (by positivity) (by positivity) (by positivity) Φ Q
    (fun x => betaNoRead2D p l q K τ η Finset.univ (translateWave x Φ) Q)
    (fun x => vEmptyNoRead2D p l q K τ η Finset.univ (translateWave x Φ) Q)
    (hsecond M hM hfirst Q hQ) (fun x => by rw [mean_joint_eq]; exact (hlab x).1)
    (fun x => by rw [mean_joint_eq]; exact (hlab x).2) hβV.1 hβV.2).trans_eq ?_
  dsimp only [M, s, N]
  field_simp
  ring

end SquareTJ.Prop61Frame
