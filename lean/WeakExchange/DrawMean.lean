-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.DrawPrice
import Mathlib

/-! # Assembly of the one-body price from the exterior of each draw -/

@[expose] public section
noncomputable section
namespace WeakExchange.TruncatedPair
open HotCubes HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators Classical

variable {d : Dim} {L q : ℕ} [NeZero L] {R w ς ζ μ : ℝ} {O I : Region d L}

/-- Constant in front of both the area and the empty-volume terms. -/
def mainFee (d : Dim) (a c : ℝ) :=
  max (max c (2*(c+a)) * 1 + c * directionFactor d + c) (c * (stripFactor d * 8^d.toNat))

/-- Coefficient of the capped bad cells and kinetic excess. -/
def badFee (d : Dim) (a c b w ζ : ℝ) :=
  max c (2*(c+a)) * max (2 * NearSurface.areaFactor d * ζ * 36865) 1 +
  max b (2*(c+a)) * max (stripFactor d * w) 1 +
  c * max 0 (GluePrice.activeCellsConst d * 10)

def InsideBound (W : Window) (R μ ε a : ℝ) (q : ℕ) (I : Region d L) (p : Pair d L) :=
  ∀ H : Region d L,
    let S := hotBoundary d R q Iᶜ H
    (truncateKeep p (interiorCutoff R S) (interiorCutoff_mem_Icc R S)).excess W R μ I ≤
      p.excess W R μ I + ε * p.q W R (Pair.innerStrip d R I) +
        a * (((q:ℝ)/R)^(d.toNat-1) * H.card)

def NearMean (W : Window) (R C₂ ς ζ : ℝ) (kc q : ℕ)
    (O : Region d L) (π : Law (Region d L)) (p : Pair d L) (w : ℝ) :=
  ∀ z ∈ surfaceCubes d q O,
    let s := (q:ℝ)/R
    π.mean (fun I => NearSurface.cubeCost W ς kc ζ R q p I z) ≤
      1/w * s^(d.toNat-1) + (2 * NearSurface.areaFactor d * ζ * 36865)/s *
        max 0 (p.q W R (enlarged d L q z) - C₂ * s^d.toNat)

private lemma combine_terms {X T U V Y B F G : ℝ}
    (h₁ : X ≤ Y+B) (h₂ : T-U+V+G ≤ F) :
    X+T-U+V+G ≤ Y+(F+B) := by linarith only [h₁,h₂]

set_option maxHeartbeats 1200000 in
theorem replacement_of_draw (W : Window) (K : Cells d L R w)
    {π : Law (Region d L)} (hπ : SurfaceLaw d R w 10 q O π)
    (hR : 2 ≤ R) (hw : 1 ≤ w) (h28 : 28*w*R ≤ q)
    (hq : 0 < q) (hd : q ∣ L) (h2q : 2*q < L)
    {kc : ℕ} (hkc : 2^kc ∣ L)
    {a c b C₁ C₂ Cw ε ξ : ℝ} (η : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (h₁ : mainFee d a c ≤ C₁) (h₂ : badFee d a c b w ζ ≤ Cw)
    (hbulk : seaBulkDefect d L W R μ ≤ ξ) (p : Pair d L)
    (hin : ∀ I, 0 < π.weight I → InsideBound W R μ ε a q I p)
    (hnear : NearMean W R C₂ ς ζ kc q O π p w)
    (v : Region d L → Sites d L → Fin 3 → ℝ)
    (he : ∀ (i : SpinGrid.Index w) (I : Region d L), 0 < π.weight I →
      ExteriorDraw W K μ η ς ζ kc q O p c b v i I) :
    Pair.Replacement W K μ η C₁ C₂ Cw ε ξ q O π p := by
  have hr : 0 < R := by linarith
  have hw' := zero_lt_one.trans_le hw
  have h6 : 6*w*R ≤ q := by linarith [mul_pos hw' hr]
  choose C hχ hdraw using he
  refine replacement_of_section15_bounds (SpinGrid.law w) W hr hw' K μ η C₁ C₂ Cw ε ξ
    hq O π p isRadialCutoff_smooth (kernel ς kc)
    (fun I _ => whitneyKernel_isSubMarkovKernel hkc ς Iᶜ)
    (fun j _ I hI => C j I hI) hbulk (NearSurface.cubeCost W ς kc ζ R q p)
    (badCost K η q p) (emptyCost K η q p) (directionCost K q v)
    (c_hot := c+a) (c_q := c) (c_B := b) (c_V := c) (c_Z := c) (c_0 := c)
    (a_q := 1) (b_q := 2 * NearSurface.areaFactor d * ζ * 36865)
    (b_B := stripFactor d * w) (a_V := stripFactor d * 8^d.toNat) (b_V := 0)
    (a_Z := directionFactor d) (m_V := GluePrice.activeCellsConst d * 10)
    (add_nonneg hc ha) hc hb hc hc hc (mul_pos (GluePrice.activeCellsConst_pos _) (by norm_num))
    (fun I _ z _ => NearSurface.cubeCost_nonneg _ _ _ _ _ _ _ I z)
    (fun I _ z _ => badCost_nonneg _ _ _ _ I z)
    (fun I hi z _ => emptyCost_cap K hπ hq h2q hR hw h6 hi η p z)
    ?_ hnear ?_ ?_ (fun z _ => directionCost_mean K hπ hq h2q hR hw h6 v z)
    zero_le_one (mul_nonneg (stripFactor_pos d).le (by positivity))
    ((le_max_left _ _).trans h₁) ((le_max_right _ _).trans h₁) h₂
  · intro s H ρ j _ I hI
    let Q := NearSurface.cubeCost W ς kc ζ R q p I
    let B := badCost K η q p I
    let V := emptyCost K η q p I
    let Z := directionCost K q v j I
    let S := hotSet q R O Q B
    have hi := hin I hI S
    have hd' := hdraw j I hI
    dsimp only at hi hd'
    have hi' := interior_eq_of_cutoff (C j I hI) (hχ j I hI)
    rw [← hi'] at hi
    unfold exteriorPrice at hd'
    dsimp only at hd'
    refine (combine_terms hi hd').trans (le_of_eq ?_)
    exact congrArg (fun x => p.excess W R μ I + ε*p.q W R (Pair.innerStrip d R I) + x)
      (drawPrice_add q R w O Q B V Z c c b a).symm
  · intro s z hz
    exact badCost_mean K hπ hq hd (Finset.mem_filter.mp hz).1 (by linarith) hw h28 η p
  · intro s z hz
    rw [zero_div,zero_mul,add_zero]
    exact emptyCost_mean K hπ hq hd (Finset.mem_filter.mp hz).1 (by linarith) hw h28 η p

end WeakExchange.TruncatedPair
