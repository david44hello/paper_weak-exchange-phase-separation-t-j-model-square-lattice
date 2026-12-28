-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Prop61FrameFinal
public import SquareTJ.Prop55Bounded
import Mathlib

/-!
# Proposition 6.1 with a dyadic period from the local statements (`SquareTJ.Prop61FrameMain`)

`prop_6_1_dyadic_of_prop_5_5_bounded`: Proposition 5.5 with bounded `q / R`, the joined trials `LocalJoin2D`, the comparison of the
cell types `LabelTypes2D` and the strip statement `SecondStrip2D` give `Prop_6_1_Dyadic`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Prop61Frame

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.CellSurface
open WeakExchange.GlueAverage
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open Filter Topology
open scoped BigOperators

local instance instDecidableEqSitesFrameMain {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

section Nonneg

variable {L : ℕ} [NeZero L] {R w : ℝ} {p p₁ l l₁ q : ℕ} [NeZero p] [NeZero p₁]

lemma nuBad2D_nonneg (K : Cells .d2 L R w) (τ η : ℝ) (Φ : Wave .d2 L) :
    0 ≤ nuBad2D p l q K τ η Φ :=
  Finset.sum_nonneg fun x _ => mul_nonneg ((Outside.unifSiteLaw .d2 L).nonnegative x)
    (div_nonneg (cubeBad_nonneg (p := p) (l := l) (q := q) K τ η 0 (translateWave x Φ)) (sq_nonneg _))

lemma nuEmpty2D_nonneg (K : Cells .d2 L R w) (τ η : ℝ) (Φ : Wave .d2 L) :
    0 ≤ nuEmpty2D p l q K τ η Φ :=
  Finset.sum_nonneg fun x _ => mul_nonneg ((Outside.unifSiteLaw .d2 L).nonnegative x)
    (div_nonneg (cubeEmpty_nonneg (p := p) (l := l) (q := q) K τ η 0 (translateWave x Φ))
      (sq_nonneg _))

lemma nuD2D_nonneg (W : Window) (R : ℝ) (Φ : Wave .d2 L) : 0 ≤ nuD2D p₁ l₁ q W R Φ :=
  Finset.sum_nonneg fun x _ => mul_nonneg ((Outside.unifSiteLaw .d2 L).nonnegative x)
    (div_nonneg (D_pos_phys_nonneg ..) (sq_nonneg _))

omit [NeZero p] in
/-- The two constant regions. -/
lemma degenerate {P ε μ : ℝ} (hq : 2 ≤ q) (hp : CellParams L p l) (hR : 0 < R) (hε : 0 ≤ ε)
    (hleast : IsLeast (Set.image (fun Ψ : Wave .d2 L => surfaceEnergy .d2 R μ Finset.univ Ψ)
      {Ψ : Wave .d2 L | nsq Ψ = 1}) ((-P) * vol .d2 R (Finset.univ : Region .d2 L)))
    {f : Wave .d2 L} (hn : nsq f = 1) {O : Region .d2 L} (hO : O = ∅ ∨ O = Finset.univ) :
    (-P) * (Exterior.law hq p l O).mean (vol .d2 R) - ε * vol .d2 R (Finset.univ : Region .d2 L) ≤
      (Exterior.law hq p l O).mean (fun I => surfaceEnergy .d2 R μ I f) := by
  have hv := mul_nonneg hε (volume_pos .d2 L hR).le
  have he (z : Draw .d2 L q p l) : left O z = O := by
    rcases hO with rfl | rfl
    · exact snap_empty _ _ _ _
    · exact snap_univ hp _ _
  rw [← mean_left hq p l O (vol .d2 R), ← mean_left hq p l O (fun I => surfaceEnergy .d2 R μ I f)]
  simp only [he, Law.mean_const]
  refine le_trans (sub_le_self _ hv) ?_
  rcases hO with rfl | rfl
  · simp [surfaceEnergy, vol, occupation, kinetic, singlets, bonds]
  · exact hleast.2 ⟨f, hn, rfl⟩

end Nonneg

/-- The sea defect does not increase with the slope. -/
lemma seaBulkDefect_antitone {L : ℕ} [NeZero L] (R : ℝ) {μ μ' : ℝ} (h : μ ≤ μ') :
    GluePrice.seaBulkDefect .d2 L R μ' ≤ GluePrice.seaBulkDefect .d2 L R μ := by
  have hd : GluePrice.seaBulkDensity .d2 L R μ ≤ GluePrice.seaBulkDensity .d2 L R μ' := by
    unfold GluePrice.seaBulkDensity
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun k _ => max_le_max le_rfl (by linarith)) (Nat.cast_nonneg _)) ?_
    simp only [Dim.toNat]
    positivity
  exact max_le_max le_rfl (by linarith)

/-- Coefficient of `s₁ / w` on the first surface. -/
def coeffFirst (a c C Cn C₂ : ℝ) : ℝ := max c (2 * a) * (2 * C * (1 + Cn) * (C₂ + 1)) + c

/-- Coefficient of `s₁ / w` on the second surface. -/
def coeffSecond (c G C c₀ B : ℝ) : ℝ := c * G * C * (50 * c₀ * B) + c

set_option maxHeartbeats 1000000 in
/-- The estimate in one volume, with all constants as plain numbers. -/
theorem finite_volume {L : ℕ} [NeZero L] {R w : ℝ} {p p₁ l l₁ q kc T : ℕ} [NeZero p] [NeZero p₁]
    (hT : LabelTypes2D) {G : ℝ} (_hG : 0 < G) (hq : 2 ≤ q) {W : Window}
    {ς ζ θ η τ a c b C e Cn C₂ c₀ B P ε μ C₁ Cw : ℝ} (K : Cells .d2 L R w) (hkq : K.k ∣ q)
    (hk0 : K.offset = 0) (hp : CellParams L p l) (hp₁ : CellParams L p₁ l₁) (hd : q ∣ L)
    (h2q : 2 * q < L) (h2l : 2 * l ≤ L) (h2l₁ : 2 * l₁ ≤ L) (hR : 2 ≤ R) (hw : 24 ≤ w)
    (hl : (l : ℝ) ≤ R) (hL : 80 * w * R ≤ (L : ℝ)) (hs : 1100 * w ≤ (q : ℝ) / R)
    (hbond : 2 * bondBudget .d2 * w ≤ R) (hT1 : 10 * w * R ≤ (T : ℝ)) (hT2 : (T : ℝ) ≤ 11 * w * R)
    (hTl : 2 * l ≤ T) (hTq : 16 * T ≤ q)
    (hcol : 10 * w * R + 3 * ((T + 2 * l : ℕ) : ℝ) ≤ (q : ℝ))
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 ≤ b) (hC : 0 ≤ C) (hCn : 0 ≤ Cn) (h₂ : 0 ≤ C₂) (hB : 0 ≤ B)
    (hc0 : 0 < c₀) (hc1 : c₀ ≤ 1) (hζ : ζ = c₀ / w) (he0 : 0 ≤ e) (he : e ≤ ζ) (hθ : 0 < θ)
    (hθ' : 2 * θ < rhoStarConst .d2) (hη : 0 < η) (hη' : 2 * η ≤ cellsEta0 .d2 w θ) (hτ : 0 < τ)
    (hε : 0 ≤ ε) (hP : P ≤ 1 / w ^ 2) (hsea : GluePrice.seaBulkDefect .d2 L R μ ≤ 1 / w ^ 2)
    (hC₁0 : 0 ≤ C₁) (hCw0 : 0 ≤ Cw)
    (hC₁ : coeffFirst a c C Cn C₂ + coeffSecond c G C c₀ B + errCoeff ≤ C₁)
    (hC₁e : c * 184320 ≤ C₁) (hC₁v : c * 20480 ≤ C₁)
    (hX1 : excessCoeff a c b (2 * C * (1 + Cn) + C * w / c₀)
      (160 * w * cellsTypesConst .d2 w (2 * η)) (160 * w ^ 2 * cellsTypesConst .d2 w (2 * η))
      (shellCap2D 10) ≤ Cw)
    (hX2 : 1440 * w * cellsTypesConst .d2 w (2 * η) * (b + c * w) ≤ Cw)
    (hX3 : c * G * C * ζ⁻¹ ≤ Cw)
    (hstrip : StripBound p p₁ l l₁ q kc L hq W ς ζ R C e) {S : Region .d2 L}
    (hS : S ⊆ corners .d2 L q)
    (hsurf : SurfaceLaw .d2 R w 10 q (S.biUnion (cube q))
      (Exterior.law hq p l (S.biUnion (cube q))))
    (hleast : IsLeast (Set.image (fun Ψ : Wave .d2 L => surfaceEnergy .d2 R μ Finset.univ Ψ)
      {Ψ : Wave .d2 L | nsq Ψ = 1}) ((-P) * vol .d2 R (Finset.univ : Region .d2 L)))
    {Ψ Φ : Wave .d2 L} (hΨ : nsq Ψ = 1) (hΦ : nsq Φ = 1)
    (hΦE : surfaceEnergy .d2 R μ Finset.univ Φ ≤
      (-P + ε) * vol .d2 R (Finset.univ : Region .d2 L))
    (hocc : ∀ Q ∈ corners .d2 L q, occupation .d2 (Absorb.fiveCube .d2 L q Q) Ψ ≤
      Cn * (Absorb.cubeKinetic .d2 R q Ψ Q + ((q : ℝ) / R) ^ 2))
    (hbud : R ^ 2 * kinetic .d2 Finset.univ Φ + occupation .d2 Finset.univ Φ ≤
      B * vol .d2 R (Finset.univ : Region .d2 L))
    (htrial : ∀ (t : ShiftDraw .d2 q) (P₁ P₂ : PartDraw .d2 L p l) (x : Sites .d2 L),
      0 < (shifts hq).weight t →
      (snappedBoundary p l (S.biUnion (cube q)) (shiftSite t) P₁).Nonempty →
      (snappedBoundary p l (Geometry.outerSet T (S.biUnion (cube q))) (shiftSite t) P₂).Nonempty →
      ∃ (κ : Type) (_ : Fintype κ) (Ξ : TJConf (Sites .d2 L) → EuclideanSpace ℂ κ),
        nsq Ξ = 1 ∧ surfaceEnergy .d2 R μ Finset.univ Ξ ≤
          jointPrice R μ (snappedBoundary p l (S.biUnion (cube q)) (shiftSite t) P₁)
            (snappedBoundary p l (Geometry.outerSet T (S.biUnion (cube q))) (shiftSite t) P₂)
            Ψ (translateWave x Φ)
            (firstCharge p l q kc K ς ζ θ a c b P₁ (S.biUnion (cube q))
              (snappedBoundary p l (S.biUnion (cube q)) (shiftSite t) P₁) Ψ)
            (secondCharge p l q kc K ς ζ θ c b P₂ (S.biUnion (cube q))
              (snappedBoundary p l (Geometry.outerSet T (S.biUnion (cube q))) (shiftSite t) P₂)
              (translateWave x Φ)))
    (hsecond : ∀ M : ℝ, 0 ≤ M →
      (∀ S' ⊆ corners .d2 L q, ∀ Q' ∈ corners .d2 L q,
        (Outside.unifSiteLaw .d2 L).mean (fun x => (section8JointLaw2D hq p l).mean fun s =>
          R ^ 2 * crudeQ2D ς ζ R kc s.2 (snappedBoundary p l (S'.biUnion (cube q)) (shiftSite s.1) s.2)
            (cube q Q') (translateWave x Φ)) ≤ M) →
      ∀ Q ∈ corners .d2 L q,
        (Outside.unifSiteLaw .d2 L).mean (fun x => (section8JointLaw2D hq p l).mean fun s =>
          R ^ 2 * crudeQ2D ς ζ R kc s.2 (snappedBoundary p l
            (Geometry.outerSet T (S.biUnion (cube q))) (shiftSite s.1) s.2)
            (cube q Q) (translateWave x Φ)) ≤ G * M) :
    (-P) * (Exterior.law hq p l (S.biUnion (cube q))).mean (fun I => vol .d2 R I) -
        ε * vol .d2 R (Finset.univ : Region .d2 L) -
        (C₁ / w + C₁ * nuEmpty2D p l q K τ η Φ + Cw * nuBad2D p l q K τ η Φ +
          Cw * nuD2D p₁ l₁ q W R Φ) * ((q : ℝ) / R) *
          ((surfaceCubes .d2 q (S.biUnion (cube q))).card : ℝ) -
        (C₁ / ((q : ℝ) / R)) * (∑ Q ∈ surfaceCubes .d2 q (S.biUnion (cube q)),
          vEmptyNoRead2D p l q K τ η Finset.univ Ψ Q) -
        (Cw / ((q : ℝ) / R)) * (∑ Q ∈ surfaceCubes .d2 q (S.biUnion (cube q)),
          min (gamma2D_phys p p₁ l l₁ q W K τ η C₂ Finset.univ Ψ Q) (((q : ℝ) / R) ^ 2)) ≤
      (Exterior.law hq p l (S.biUnion (cube q))).mean (fun I => surfaceEnergy .d2 R μ I Ψ) := by
  have hr : 0 < R := by linarith
  have hw0 : 0 < w := by linarith
  have hq0 : 0 < q := by omega
  have hζ0 : 0 < ζ := by rw [hζ]; positivity
  have hs0 : (0 : ℝ) < (q : ℝ) / R := div_pos (Nat.cast_pos.mpr hq0) hr
  have hqR : 1100 * w * R ≤ (q : ℝ) := (le_div_iff₀ hr).mp hs
  have hwR : 0 < w * R := mul_pos hw0 hr
  have hνe : 0 ≤ nuEmpty2D p l q K τ η Φ := nuEmpty2D_nonneg K τ η Φ
  have hνb : 0 ≤ nuBad2D p l q K τ η Φ := nuBad2D_nonneg K τ η Φ
  have hνD : 0 ≤ nuD2D p₁ l₁ q W R Φ := nuD2D_nonneg W R Φ
  have hvE : 0 ≤ ∑ Q ∈ surfaceCubes .d2 q (S.biUnion (cube q)),
      vEmptyNoRead2D p l q K τ η Finset.univ Ψ Q :=
    Finset.sum_nonneg fun Q _ => vEmptyNoRead2D_nonneg hr ..
  have hmin : 0 ≤ ∑ Q ∈ surfaceCubes .d2 q (S.biUnion (cube q)),
      min (gamma2D_phys p p₁ l l₁ q W K τ η C₂ Finset.univ Ψ Q) (((q : ℝ) / R) ^ 2) :=
    Finset.sum_nonneg fun Q _ => le_min (add_nonneg (add_nonneg (betaNoRead2D_nonneg ..)
      (le_max_left _ _)) (D_pos_phys_nonneg ..)) (sq_nonneg _)
  have hcard : 0 ≤ ((surfaceCubes .d2 q (S.biUnion (cube q))).card : ℝ) := Nat.cast_nonneg _
  have hg1 : 0 ≤ C₁ / w + C₁ * nuEmpty2D p l q K τ η Φ + Cw * nuBad2D p l q K τ η Φ +
      Cw * nuD2D p₁ l₁ q W R Φ := by positivity
  have hT1' := mul_nonneg (mul_nonneg hg1 hs0.le) hcard
  have hT2' := mul_nonneg (div_nonneg hC₁0 hs0.le) hvE
  have hT3' := mul_nonneg (div_nonneg hCw0 hs0.le) hmin
  by_cases hdeg : S.biUnion (cube q) = ∅ ∨ S.biUnion (cube q) = Finset.univ
  · have h := degenerate (f := Ψ) hq hp hr hε hleast hΨ hdeg
    linarith only [h, hT1', hT2', hT3']
  rw [not_or] at hdeg
  have hO1 : (S.biUnion (cube q)).Nonempty := Finset.nonempty_iff_ne_empty.mpr hdeg.1
  have hO2 : ((S.biUnion (cube q))ᶜ).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h; exact hdeg.2 (by rwa [Finset.compl_eq_empty_iff] at h)
  let D : Grid .d2 L q := symGrid .d2 L q hd (by omega)
  have hone : ∀ Q ∈ surfaceCubes .d2 q (S.biUnion (cube q)), _ := fun Q hQ =>
    first_input (A := 10) (C₂ := C₂) (a := a) (c := c) (b := b) hT hq K (Nat.le_of_dvd hq0 hkq) D hp
      h2l hR (by linarith) hl h2q hL (by linarith) ha hc hb hC hCn h₂ (by norm_num) hc0 hc1 hζ he0 he
      hθ hθ' hη hη' hτ hstrip hS hsurf (Finset.mem_filter.mp hQ).1 hΨ
      (hocc Q (Finset.mem_filter.mp hQ).1)
  have htwo : ∀ Q ∈ surfaceCubes .d2 q (S.biUnion (cube q)), _ := fun Q hQ =>
    second_input (T := T) (c := c) (b := b) hT hq K hkq hk0 D hp h2l hp₁ h2l₁ hR (by linarith) hl
      hL (by linarith) hc hb hC hB hζ0 he0 he hθ hθ' hη hη' hτ (by omega) hTq hT2 hcol hstrip hS hΦ
      hbud hsecond (Finset.mem_filter.mp hQ).1
  have hmain := finite_sum (T := T) (kc := kc) (ς := ς) (ζ := ζ) (θ := θ) (a := a) (c := c) (b := b)
    hq hp hd h2q (by linarith) (by linarith) hl hs hbond hT1 hT2 (by omega) hε hP hsea hleast
    hS hΦ hΦE K (fun Q => vEmptyNoRead2D p l q K τ η Finset.univ Ψ Q)
    (fun Q => gamma2D_phys p p₁ l l₁ q W K τ η C₂ Finset.univ Ψ Q)
    (fun t P₁ P₂ x ht => by
      have hne := both_nonempty hp hd hTl hTq hS hO1 hO2 ((t, P₁), P₂)
      have hI : left (S.biUnion (cube q)) ((t, P₁), P₂) =
          snappedBoundary p l (S.biUnion (cube q)) (shiftSite t) P₁ := snapped_eq _ _ _
      have hJ : right T (S.biUnion (cube q)) ((t, P₁), P₂) =
          snappedBoundary p l (Geometry.outerSet T (S.biUnion (cube q))) (shiftSite t) P₂ :=
        snapped_eq _ _ _
      dsimp only at hne
      rw [hI, hJ] at hne
      exact htrial t P₁ P₂ x ht hne.1 hne.2) hone htwo
  dsimp only at hmain
  have hcoef : areaCoeff a c w (2 * C * (1 + Cn) * (C₂ + 1) / w) +
      (c * G * C * (50 * ζ * B) + c / w + c * 184320 * nuEmpty2D p l q K τ η Φ +
        1440 * w * cellsTypesConst .d2 w (2 * η) * (b + c * w) * nuBad2D p l q K τ η Φ +
        c * G * C * ζ⁻¹ * nuD2D p₁ l₁ q W R Φ) + errCoeff / w ≤
      C₁ / w + C₁ * nuEmpty2D p l q K τ η Φ + Cw * nuBad2D p l q K τ η Φ +
        Cw * nuD2D p₁ l₁ q W R Φ := by
    have h1 : areaCoeff a c w (2 * C * (1 + Cn) * (C₂ + 1) / w) = coeffFirst a c C Cn C₂ / w := by
      unfold areaCoeff coeffFirst; ring
    have h2 : c * G * C * (50 * ζ * B) + c / w = coeffSecond c G C c₀ B / w := by
      unfold coeffSecond; rw [hζ]; ring
    have h3 := div_le_div_of_nonneg_right hC₁ hw0.le
    rw [add_div, add_div] at h3
    have h4 := mul_le_mul_of_nonneg_right hC₁e hνe
    have h5 := mul_le_mul_of_nonneg_right hX2 hνb
    have h6 := mul_le_mul_of_nonneg_right hX3 hνD
    rw [h1]
    linarith only [h2, h3, h4, h5, h6]
  have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hs0.le) hcard
  have hB' := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC₁v hs0.le) hvE
  have hC' := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hX1 hs0.le) hmin
  linarith only [hmain, hA, hB', hC']

set_option maxHeartbeats 2000000 in
/-- **Proposition 6.1 with the dyadic period** from the four inputs. -/
theorem prop_6_1_dyadic_of_prop_5_5_bounded {α c₀ : ℝ} (hα : α < 1 / (Real.pi - 1))
    (hc₀ : 0 < c₀) (hc₀' : c₀ ≤ 1 / 100) (h55 : Prop_5_5_Bounded α c₀) (hjoin : LocalJoin2D c₀)
    (hT : LabelTypes2D) (hS : SecondStrip2D) : Prop_6_1_Dyadic α c₀ := by
  obtain ⟨ς, C, hς, hς', hC, h55⟩ := h55 hα hc₀ hc₀'
  obtain ⟨a, c, w₀, ha, hc, hw₀, hjoin⟩ := hjoin ς hς hς'
  obtain ⟨G, hG, hS⟩ := hS
  obtain ⟨C5, R5, hC5, hR5, hvol⟩ := Outside.five_volume .d2
  obtain ⟨B, R6, hB, hR6, hbudget⟩ := reference_budget
  have hc0 : 0 ≤ c := by linarith
  refine ⟨1, le_rfl, fun C₂ h₂ => ?_⟩
  let Cn : ℝ := 25 * (1 + C5)
  have hCn : 0 ≤ Cn := by positivity
  let C₁ : ℝ := max w₀ (coeffFirst a c C Cn C₂ + coeffSecond c G C c₀ B + errCoeff + c * 204800)
  have hK1 : 0 ≤ coeffFirst a c C Cn C₂ := by
    have : 0 ≤ max c (2 * a) := hc0.trans (le_max_left _ _)
    unfold coeffFirst; positivity
  have hK2 : 0 ≤ coeffSecond c G C c₀ B := by unfold coeffSecond; positivity
  have herr := errCoeff_pos
  have hC₁ : coeffFirst a c C Cn C₂ + coeffSecond c G C c₀ B + errCoeff + c * 204800 ≤ C₁ :=
    le_max_right _ _
  have hC₁w : w₀ ≤ C₁ := le_max_left _ _
  refine ⟨C₁, by linarith, fun w hw => ?_⟩
  have hw24 : 24 ≤ w := by linarith
  have hw0 : 0 < w := by linarith
  obtain ⟨θ, b, δ₁, hθ, hθ', hb, hδ₁, hjoin⟩ := hjoin w (hC₁w.trans hw)
  let ζ : ℝ := c₀ / w
  have hζ : 0 < ζ := div_pos hc₀ hw0
  have hζ1 : ζ ≤ 1 / 100 := (div_le_self hc₀.le (by linarith)).trans hc₀'
  refine ⟨ς * ζ / 2, cellsEta0 .d2 w θ / 2, by positivity, by nlinarith,
    half_pos (cellsEta0_pos .d2 hw0.le hθ), fun η hη hη' => ?_⟩
  have hη2 : 2 * η ≤ cellsEta0 .d2 w θ := by linarith
  let Ct := cellsTypesConst .d2 w (2 * η)
  have hCt : 0 ≤ Ct := (cellsTypesConst_pos .d2 hw0.le (by linarith)).le
  let X1 := excessCoeff a c b (2 * C * (1 + Cn) + C * w / c₀) (160 * w * Ct) (160 * w ^ 2 * Ct)
    (shellCap2D 10)
  let X2 := 1440 * w * Ct * (b + c * w)
  let X3 := c * G * C * ζ⁻¹
  obtain ⟨Rs, δ₂, hRs, hδ₂, hsea⟩ :=
    GluePrice.seaBulkDefect_eventually_le .d2 (by positivity : 0 < 1 / w ^ 2)
  let Cw : ℝ := max (1100 * w) (max (max (ζ ^ 6)⁻¹ ζ⁻¹) (max X1 (max X2 X3)))
  have hCw1 : 1100 * w ≤ Cw := le_max_left _ _
  have hCw2 : (ζ ^ 6)⁻¹ ≤ Cw := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hCw3 : ζ⁻¹ ≤ Cw := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hCwX : max X1 (max X2 X3) ≤ Cw := (le_max_right _ _).trans (le_max_right _ _)
  have hCwX1 : X1 ≤ Cw := (le_max_left _ _).trans hCwX
  have hCwX2 : X2 ≤ Cw := (le_max_left _ _).trans ((le_max_right _ _).trans hCwX)
  have hCwX3 : X3 ≤ Cw := (le_max_right _ _).trans ((le_max_right _ _).trans hCwX)
  have hκ := Sec1.kappaConst_pos .d2
  refine ⟨Cw, min (min δ₁ δ₂) (min 1 (kappaConst .d2)), by linarith,
    lt_min (lt_min hδ₁ hδ₂) (lt_min one_pos hκ), fun n₀ hn₀ τ hτ S hSw => ?_⟩
  have hn1 : 1 ≤ ζ ^ 6 * (n₀ : ℝ) := by
    have h := hCw2.trans hn₀
    rwa [inv_le_iff_one_le_mul₀' (by positivity)] at h
  have hn0 : 1 ≤ n₀ := by
    have h : (1 : ℝ) ≤ (n₀ : ℝ) := by linarith
    exact_mod_cast h
  obtain ⟨e, he0, helim, hev⟩ := h55 w (by linarith) n₀ hn0 hn1 S
  have hS0 : 0 < S := by linarith
  let Rbig : ℝ := max (max (max Rs R5) (max R6 (2 * bondBudget .d2 * w)))
    (max (max 2 (1 / ζ)) (max (2 / (ς * ζ)) (4 / (ς ^ 2 * ζ ^ 3))))
  filter_upwards [hev, helim.eventually (ge_mem_nhds hζ), hjoin S hS0, side_eventually,
    eventually_ge_atTop Rbig] with R hstrip he hjoin hl hRbig
  have hb1 := (le_max_left _ _).trans hRbig
  have hb2 := (le_max_right _ _).trans hRbig
  have hRs' : Rs ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hb1)
  have hR5' : R5 ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hb1)
  have hR6' : R6 ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hb1)
  have hbond : 2 * bondBudget .d2 * w ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hb1)
  have hR2 : 2 ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hb2)
  have hRζ : 1 / ζ ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hb2)
  have hRa : 2 / (ς * ζ) ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hb2)
  have hRb : 4 / (ς ^ 2 * ζ ^ 3) ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hb2)
  have hr : 0 < R := by linarith
  have hζR : 1 ≤ ζ * R := by have := (div_le_iff₀ hζ).mp hRζ; linarith
  have hroot : (Nat.ceil ((R / ζ) ^ ((1 : ℝ) / 2)) : ℝ) ≤ ς * ζ * R := by
    have h1 : 2 ≤ ς * ζ * R := by
      have := (div_le_iff₀ (mul_pos hς hζ)).mp hRa; linarith
    have hsq : R / ζ ≤ (ς * ζ * R / 2) ^ 2 := by
      have h2 : 4 ≤ (ς ^ 2 * ζ ^ 3) * R := by
        have := (div_le_iff₀ (show 0 < ς ^ 2 * ζ ^ 3 by positivity)).mp hRb; linarith
      rw [div_le_iff₀ hζ, show (ς * ζ * R / 2) ^ 2 * ζ = ((ς ^ 2 * ζ ^ 3) * R) * (R / 4) by ring]
      nlinarith
    have hrt : (R / ζ) ^ ((1 : ℝ) / 2) ≤ ς * ζ * R / 2 := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hcl := Nat.ceil_lt_add_one (show 0 ≤ (R / ζ) ^ ((1 : ℝ) / 2) by positivity)
    linarith
  intro l l₁ s₀ q hq hper hwid W hWn hWs hWα hWδ
  have hlR : (l : ℝ) ≤ R := hl
  obtain ⟨k, hk1, hk2, hkq⟩ := hper
  let kc := k + 1
  have hkc1 : ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ) := by push_cast; dsimp only [kc]; linarith
  have hkc2 : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R := by
    push_cast; dsimp only [kc]; rw [pow_succ]; linarith
  have hs1100 : 1100 * w ≤ (q : ℝ) / R := hCw1.trans hwid.1
  have hqR : 1100 * w * R ≤ (q : ℝ) := (le_div_iff₀ hr).mp hs1100
  have hwR : 24 * R ≤ w * R := mul_le_mul_of_nonneg_right hw24 hr.le
  have hjoinL := hjoin q kc hq (by linarith) hwid.2 hkc1 hkc2 hkq
  let T : ℕ := 2 ^ kc * ⌈10 * w * R / ((2 ^ kc : ℕ) : ℝ)⌉₊
  have h2k : (0 : ℝ) < ((2 ^ kc : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hT1 : 10 * w * R ≤ (T : ℝ) := by
    have h := Nat.le_ceil (10 * w * R / ((2 ^ kc : ℕ) : ℝ))
    rw [div_le_iff₀ h2k] at h
    have he : (T : ℝ) = (⌈10 * w * R / ((2 ^ kc : ℕ) : ℝ)⌉₊ : ℝ) * ((2 ^ kc : ℕ) : ℝ) := by
      dsimp only [T]; rw [Nat.cast_mul, mul_comm]
    rw [he]; exact h
  have hςζ : ς * ζ ≤ 1 := by nlinarith
  have hT2 : (T : ℝ) ≤ 11 * w * R := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 10 * w * R / ((2 ^ kc : ℕ) : ℝ) by positivity)
    have he : (T : ℝ) = (⌈10 * w * R / ((2 ^ kc : ℕ) : ℝ)⌉₊ : ℝ) * ((2 ^ kc : ℕ) : ℝ) := by
      dsimp only [T]; rw [Nat.cast_mul, mul_comm]
    have h2 := mul_le_mul_of_nonneg_right h.le h2k.le
    rw [add_mul, div_mul_cancel₀ _ h2k.ne', one_mul] at h2
    have h3 : ς * ζ * R ≤ R := mul_le_of_le_one_left hr.le hςζ
    rw [he]; linarith
  have hTq : 16 * T ≤ q := by exact_mod_cast (show (16 : ℝ) * T ≤ q by linarith)
  have hTl : 2 * l ≤ T := by exact_mod_cast (show (2 : ℝ) * l ≤ T by linarith)
  have hTR : 10 * R ≤ (T : ℝ) := by
    have h := mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ 10 * w by linarith) hr.le
    linarith
  have hcol : 10 * w * R + 3 * ((T + 2 * l : ℕ) : ℝ) ≤ (q : ℝ) := by push_cast; linarith
  obtain ⟨L₀, _, hseaL⟩ := hsea R (kappaConst .d2 - δ₂) hRs' (by
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ₂])
  filter_upwards [hjoinL, eventually_ge_atTop (4 * (q + l + l₁ + ⌈80 * w * R⌉₊ + 4)),
    eventually_ge_atTop L₀] with L hjoinL hLbig hLsea
  have hLcast : 80 * w * R ≤ (L : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  intro _ hEven hd h31 K hkK hk0 p p₁ _ _ hp hp₁ O hO π_I hsurf m p_L ε hm hpL hε hε1 hleast Ψ Φ hΨ hΦ hΦE
  obtain ⟨S_O, hSO, rfl⟩ := hO
  have hq0 : 0 < q := by omega
  have hs : (0 : ℝ) < (q : ℝ) / R := div_pos (Nat.cast_pos.mpr hq0) hr
  have hL4 : 4 ≤ L := hEven.1
  have h2q : 2 * q < L := by omega
  have h2l : 2 * l ≤ L := by omega
  have h2l₁ : 2 * l₁ ≤ L := by omega
  let μ := R ^ 2 * m
  have hμ1 : |μ - kappaConst .d2| ≤ δ₁ := hm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hμ2 : |μ - kappaConst .d2| ≤ δ₂ := hm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hμ3 : |μ - kappaConst .d2| ≤ 1 := hm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμ4 : |μ - kappaConst .d2| ≤ kappaConst .d2 :=
    hm.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hμ0 : 0 ≤ μ := by linarith [(abs_le.mp hμ4).1]
  have hμκ : μ ≤ kappaConst .d2 + 1 := by linarith [(abs_le.mp hμ3).2]
  have hdef : GluePrice.seaBulkDefect .d2 L R μ ≤ 1 / w ^ 2 :=
    (seaBulkDefect_antitone R (by linarith [(abs_le.mp hμ2).1])).trans (hseaL L hLsea)
  have hV : 0 ≤ vol .d2 R (Finset.univ : Region .d2 L) := (volume_pos .d2 L hr).le
  have hbud := hbudget hR6' hL4 hq0 hd (by linarith) hμ0 hμκ hleast Φ hΦ (by
    refine hΦE.trans ?_
    rw [add_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_left hV hε1))
  have hocc : ∀ Q ∈ corners .d2 L q, occupation .d2 (Absorb.fiveCube .d2 L q Q) Ψ ≤
      Cn * (Absorb.cubeKinetic .d2 R q Ψ Q + ((q : ℝ) / R) ^ 2) := by
    intro Q hQ
    refine (hvol (symGrid .d2 L q hd (by omega)) (by omega) hR5' (by linarith) hQ Ψ).trans ?_
    rw [hΨ, mul_one]
    have hK5 : 0 ≤ Absorb.cubeKinetic .d2 R q Ψ Q :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Exclusion.ordTerm_nonneg _ _ _ _ _)
    have hsq : 0 ≤ ((q : ℝ) / R) ^ 2 := sq_nonneg _
    have h1 : (5 : ℝ) ^ Dim.d2.toNat = 25 := by simp only [Dim.toNat]; norm_num
    have h2 : ((q : ℝ) / R) ^ Dim.d2.toNat = ((q : ℝ) / R) ^ 2 := rfl
    rw [h1, h2]
    have h3 := mul_nonneg hC5.le hK5
    dsimp only [Cn]
    linarith
  have h55L : StripBound p p₁ l l₁ q kc L hq W ς ζ R C (e R) := fun S' hS' Q hQ f =>
    hstrip s₀ q kc hq (hCw3.trans hwid.1) hwid.2 ⟨hkc1, hkc2⟩ W hWn hWs hWα hWδ L hEven hd
      (hkq.trans hd) h31 p p₁ hp hp₁ _ ⟨S', hS', rfl⟩ Q hQ f
  have hc184 : c * 184320 ≤ C₁ := by linarith
  have hc204 : c * 20480 ≤ C₁ := by linarith
  have hC₁s : coeffFirst a c C Cn C₂ + coeffSecond c G C c₀ B + errCoeff ≤ C₁ := by linarith
  exact finite_volume (T := T) (kc := kc) hT hG hq K hkK hk0 hp hp₁ hd h2q h2l h2l₁ hR2 hw24 hlR
    hLcast hs1100 hbond hT1 hT2 hTl hTq hcol ha hc0 hb hC.le hCn (by linarith) hB.le hc₀
    (by linarith) rfl (he0 R) he hθ hθ' hη hη2 hτ hε hpL hdef (by linarith) (by linarith) hC₁s hc184
    hc204 hCwX1 hCwX2 hCwX3 h55L hSO hsurf hleast hΨ hΦ hΦE hocc hbud
    (fun t P₁ P₂ x ht h1 h2 => hjoinL hEven hd K hkK hk0 p hp T hT1 hT2 S_O hSO μ hμ1 Ψ
      (translateWave x Φ) hΨ ((nsq_translateWave x Φ).trans hΦ) t P₁ P₂ ht h1 h2)
    (fun M hM h => hS ς ζ R L q p l kc T hq hς hς' hζ hζ1 hR2 hp hlR hd h2q (by linarith) hTR
      hTq (Dvd.intro _ rfl) hkq hkc1 hkc2 hζR hroot Φ hΦ M hM h S_O hSO)

/-- The same with the uniform form of Proposition 5.5. -/
theorem prop_6_1_dyadic_of_local {α c₀ : ℝ} (hα : α < 1 / (Real.pi - 1)) (hc₀ : 0 < c₀)
    (hc₀' : c₀ ≤ 1 / 100) (h55 : Prop_5_5_Physical α c₀) (hjoin : LocalJoin2D c₀)
    (hT : LabelTypes2D) (hS : SecondStrip2D) : Prop_6_1_Dyadic α c₀ :=
  prop_6_1_dyadic_of_prop_5_5_bounded hα hc₀ hc₀' (prop_5_5_bounded_of_physical h55) hjoin hT hS

end SquareTJ.Prop61Frame
