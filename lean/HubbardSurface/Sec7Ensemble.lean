-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Sec7GoodWindows
public import HubbardSurface.Sec2Surface
import all HubbardFerro.Excess.LatticeJ
import all HubbardFerro.Excess.Lemma21Core

/-!
# The retained ensemble in Proposition 7.2

The arrays in the decomposition of Lemma 7.1 are indexed by a measurement
outcome, a coherent-state label and a localization box. The weights average
over the first two indices and sum over the third.
-/

@[expose] public section
noncomputable section

namespace HubbardSurface.Sec7

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface.Sec1
open HubbardTexture (TorMom)
open scoped BigOperators InnerProductSpace Matrix ComplexOrder ComplexConjugate ENNReal


/-- The two excess estimates at the chosen chemical potential. -/
def LocalExcessControl (d : Dim) (n₀ s₀ : ℕ) (μ c₁_D2 C_D2 C_D3 : ℝ) : Prop :=
  ∀ (Ω : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
    (∀ x ∈ Ω, ∑ a : Fin 2, ‖χ x a‖ ^ 2 = 1) →
    IsAdmissibleGamma Ω χ Γ →
    let X := excessX d n₀ s₀ μ Ω χ Γ
    let B := C_D2 * (μ ^ (d.toReal / 2) * (Ω.card : ℝ)) ^ (1 / 2 : ℝ) *
        (μ⁻¹ * X) ^ (1 / 2 : ℝ) + C_D2 * (μ⁻¹ * X)
    c₁_D2 * μ ^ (1 + d.toReal / 2) * boundaryB d μ Ω χ +
      c₁_D2 * turnW d n₀ s₀ Ω χ Γ ≤ X ∧
    hsDistSq d n₀ s₀ μ Ω χ Γ ≤ B ∧
    0 ≤ fermiRho d n₀ s₀ μ * (Ω.card : ℝ) - momTrace (fermiInd d n₀ s₀ μ) Ω Γ ∧
    fermiRho d n₀ s₀ μ * (Ω.card : ℝ) - momTrace (fermiInd d n₀ s₀ μ) Ω Γ ≤ 3 * B ∧
    momTrace (fun p => 1 - fermiInd d n₀ s₀ μ p) Ω Γ ≤ 3 * B ∧
    impurityTrace Γ ≤ 3 * B ∧
    (∀ y : Fin d.toNat → ℤ,
      ∑' x : Fin d.toNat → ℤ, ∑ a : Fin 3,
        (magField Ω χ (x + y) a - magField Ω χ x a) ^ 2 ≤
        4 * (1 + μ * ∑ j : Fin d.toNat, ((y j : ℤ) : ℝ) ^ 2) *
          boundaryB d μ Ω χ) ∧
    (∀ B_set : Finset (Fin d.toNat → ℤ), B_set ⊆ Ω → VanishesOn B_set Γ →
      fermiRho d n₀ s₀ μ * (B_set.card : ℝ) ≤
        hsDistSq d n₀ s₀ μ Ω χ Γ +
          C_D3 * fermiRho d n₀ s₀ μ *
            ((Ω.card : ℝ) * boundaryB d μ Ω χ) ^ (1 / 2 : ℝ))

/-- One finite-volume instance of the decomposition. The bounds on the discarded
mass and on the excess include the density and energy estimates from Step 1. -/
structure Retained (d : Dim) (L : ℕ) [NeZero L] (R : ℝ) (h : ℕ) where
  ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))
  ε : ℝ
  ξ : ℝ
  t : ℝ
  n₀ : ℕ
  s₀ : ℕ
  c₁ : ℝ
  C₂ : ℝ
  C₃ : ℝ
  M : ℕ
  w : Fin M → ℝ
  ρs : Fin M → Module.End ℂ (Fock (Site d.toNat L × Fin 2))
  Ωs : Fin M → Finset (Site d.toNat L)
  nW : Fin M → ℕ
  center : ∀ s, Fin (nW s) → Site d.toNat L
  side : ∀ s, Fin (nW s) → ℝ
  η : ∀ s, Fin (nW s) → Site d.toNat L → ℝ
  mL : Fin M → ℕ
  pw : ∀ s, Fin (mL s) → ℝ
  χ_tor : ∀ s, Fin (mL s) → Site d.toNat L → Fin 2 → ℂ
  Γ : ∀ s, Fin (mL s) → ∀ (i : Fin (nW s)),
    let Qi := windowBox d L R (side s i / R) (center s i)
    let Ωzi := liftTorusBox d L (center s i) (Ωs s ∩ Qi)
    Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ
  B_flip : ∀ s, Fin (mL s) → Finset (Site d.toNat L)
  ρ_hole : ∀ s, Fin (mL s) → Module.End ℂ (Fock (Site d.toNat L))
  nCell : Fin M → ℕ
  cellOf : ∀ s, Site d.toNat L → Fin (nCell s)
  cellDir : ∀ s, Fin (mL s) → Fin (nCell s) → Fin 3 → ℝ
  hR : 1 ≤ R
  hh : 1 ≤ h
  hε : 0 < ε
  hξ : 0 < ξ
  hξN : ξ * (torusSites d L : ℝ) ≤ ε * (h : ℝ) * R ^ d.toNat
  ht : 1 ≤ t
  hL : (2 * t + 4) * R < (L : ℝ) / 2
  hn : 1 ≤ n₀
  hs : 1 ≤ s₀
  hc₁ : 0 < c₁
  hC₂ : 0 < C₂
  hC₃ : 0 < C₃
  hμ : kappaConst d * R ^ (-2 : ℤ) ≤ Real.pi ^ 2 / 4
  control : LocalExcessControl d n₀ s₀ (kappaConst d * R ^ (-2 : ℤ)) c₁ C₂ C₃
  hw : ∀ s, 0 ≤ w s
  hw1 : ∑ s, w s = 1
  state :
    ∀ s, (ρs s).IsPositive ∧ LinearMap.trace ℂ _ (ρs s) = 1 ∧
      LinearMap.range (ρs s) ≤ projectedSpace (Site d.toNat L) ⊓
        electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)
  mixture :
    ∀ X : Finset (Site d.toNat L),
      holeSetProb ρ X = ∑ s, w s * holeSetProb (ρs s) X
  spin :
    ∀ (X : Finset (Site d.toNat L)) (x y : Site d.toNat L),
      |stateExpect (holeSetProj X * spinDotOp x y * holeSetProj X) ρ -
        ∑ s, w s * stateExpect (holeSetProj X * spinDotOp x y * holeSetProj X) (ρs s)| ≤
        ξ * holeSetProb ρ X
  outside : ∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) ≤ ε * (h : ℝ)
  excess :
    let Qi := fun s i => windowBox d L R (side s i / R) (center s i)
    let Ωzi := fun s i => liftTorusBox d L (center s i) (Ωs s ∩ Qi s i)
    let χ := fun s ω i (z : Fin d.toNat → ℤ) =>
      χ_tor s ω (fun j => center s i j + (z j : ZMod L))
    ∑ s, w s * ∑ ω, pw s ω * ∑ i,
      excessX d n₀ s₀ (kappaConst d * R ^ (-2 : ℤ)) (Ωzi s i) (χ s ω i) (Γ s ω i) ≤
        2 * ε * (h : ℝ) * R ^ (-2 : ℤ)
  cells :
    let Qi := fun s i => windowBox d L R (side s i / R) (center s i)
    let Ωzi := fun s i => liftTorusBox d L (center s i) (Ωs s ∩ Qi s i)
    let χ := fun s ω i (z : Fin d.toNat → ℤ) =>
      χ_tor s ω (fun j => center s i j + (z j : ZMod L))
    let ℓ'' := 2 * t + 4
    ∀ s,
      (∀ i, 0 < side s i ∧ side s i < (L : ℝ) / 2) ∧
      (∀ i x, 0 ≤ η s i x ∧ η s i x ≤ 1) ∧
      (∀ x, ∑ i, (η s i x) ^ 2 = 1) ∧
      (∀ i x, η s i x ≠ 0 → x ∈ Qi s i) ∧
      (∑ i, ((Qi s i).card : ℝ)) / (torusSites d L : ℝ) ≤ 1 + ξ ∧
      ((Finset.univ.filter fun x : Site d.toNat L =>
          ¬∃ i, ∀ y ∈ windowBox d L R ℓ'' x, η s i y = 1).card : ℝ) /
        (torusSites d L : ℝ) ≤ ξ ∧
      (∀ ω, 0 ≤ pw s ω) ∧ (∑ ω, pw s ω = 1) ∧
      (∀ ω x, ∑ a : Fin 2, ‖χ_tor s ω x a‖ ^ 2 = 1) ∧
      (∀ ω i, IsAdmissibleGamma (Ωzi s i) (χ s ω i) (Γ s ω i)) ∧
      (∀ ω i, VanishesOn (liftTorusBox d L (center s i) (B_flip s ω ∩ Ωs s ∩ Qi s i))
        (Γ s ω i)) ∧
      (∀ ω, (ρ_hole s ω).IsPositive ∧
        LinearMap.trace ℂ _ (ρ_hole s ω) = 1 ∧
        LinearMap.range (ρ_hole s ω) ≤ electronSector (Site d.toNat L) h) ∧
      (∀ X : Finset (Site d.toNat L),
        holeSetProb (ρs s) X = ∑ ω, pw s ω * basisProb (ρ_hole s ω) X) ∧
      (∀ ω (i : Fin (nW s)) (p q : ↥(Ωzi s i) × Fin 2),
        let xp : Site d.toNat L := fun j => center s i j + (p.1.1 j : ZMod L)
        let xq : Site d.toNat L := fun j => center s i j + (q.1.1 j : ZMod L)
        Γ s ω i p q =
          (η s i xp : ℂ) * χ_tor s ω xp p.2 *
            LinearMap.trace ℂ (Fock (Site d.toNat L))
              (create xq * annihilate xp * ρ_hole s ω) *
            (η s i xq : ℂ) * conj (χ_tor s ω xq q.2)) ∧
      (∀ ω c, ∑ a : Fin 3, (cellDir s ω c a) ^ 2 = 1) ∧
      (∀ ω x, cellDir s ω (cellOf s x) = HubbardFerro.blochVec (χ_tor s ω x)) ∧
      (∀ c (x y : Site d.toNat L), cellOf s x = c → cellOf s y = c →
        (torusMaxDist x y : ℝ) ≤ ξ * R) ∧
      (∀ ω (X : Finset (Site d.toNat L)), basisProb (ρ_hole s ω) X ≠ 0 →
        ∀ c : Fin (nCell s),
          2 * ((Finset.univ.filter fun x => cellOf s x = c ∧ x ∈ B_flip s ω).card) ≤
            (Finset.univ.filter fun x => cellOf s x = c ∧ x ∉ X).card) ∧
      (∀ (X : Finset (Site d.toNat L)) (I_W : Finset (Fin (nCell s))),
        let Dc := fun c => Finset.univ.filter fun x : Site d.toNat L => cellOf s x = c
        let W_inner := I_W.biUnion Dc
        (∑ ω, pw s ω * basisProb (ρ_hole s ω) X *
          (∑ a : Fin 3,
            (∑ c ∈ I_W,
              ((((Dc c \ X).card : ℝ) / 2 -
                ((Dc c ∩ B_flip s ω).card : ℝ) + 1) *
                cellDir s ω c a)) ^ 2)) -
          (∑ c ∈ I_W, (((Dc c \ X).card : ℝ) / 2 + 1) ^ 2) * holeSetProb (ρs s) X ≤
        stateExpect (holeSetProj X * boxSpinSq W_inner * holeSetProj X) (ρs s))

namespace Retained

variable {d : Dim} {L : ℕ} [NeZero L] {R : ℝ} {h : ℕ} (A : Retained d L R h)

abbrev Label := Σ s : Fin A.M, Fin (A.mL s)
abbrev BoxIndex := Σ a : A.Label, Fin (A.nW a.1)
def weight (a : A.Label) := A.w a.1 * A.pw a.1 a.2
def Q (s : Fin A.M) (i : Fin (A.nW s)) :=
  windowBox d L R (A.side s i / R) (A.center s i)
def Ω (s : Fin A.M) (i : Fin (A.nW s)) :=
  liftTorusBox d L (A.center s i) (A.Ωs s ∩ A.Q s i)
def χ (a : A.Label) (i : Fin (A.nW a.1)) (z : Fin d.toNat → ℤ) :=
  A.χ_tor a.1 a.2 (fun j => A.center a.1 i j + (z j : ZMod L))

def V (k : A.BoxIndex) : ℝ := (A.Ω k.1.1 k.2).card
def X (k : A.BoxIndex) := excessX d A.n₀ A.s₀ (kappaConst d * R ^ (-2 : ℤ))
  (A.Ω k.1.1 k.2) (A.χ k.1 k.2) (A.Γ k.1.1 k.1.2 k.2)
def tr (k : A.BoxIndex) := (A.Γ k.1.1 k.1.2 k.2).trace.re
def boundary (k : A.BoxIndex) := boundaryB d (kappaConst d * R ^ (-2 : ℤ))
  (A.Ω k.1.1 k.2) (A.χ k.1 k.2)
def error (k : A.BoxIndex) :=
  let μ := kappaConst d * R ^ (-2 : ℤ)
  A.C₂ * (μ ^ (d.toReal / 2) * A.V k) ^ (1 / 2 : ℝ) *
    (μ⁻¹ * A.X k) ^ (1 / 2 : ℝ) + A.C₂ * (μ⁻¹ * A.X k)
def wBox (k : A.BoxIndex) := A.weight k.1 / h
def avg (f : A.BoxIndex → ℝ) := ∑ k, A.wBox k * f k

include A in
lemma Rpos : 0 < R := lt_of_lt_of_le zero_lt_one A.hR
include A in
lemma hpos : (0 : ℝ) < h := Nat.cast_pos.mpr A.hh
include A in
lemma μpos : 0 < kappaConst d * R ^ (-2 : ℤ) := mul_pos (kappaConst_pos d) (zpow_pos A.Rpos _)

lemma weight_nonneg (a : A.Label) : 0 ≤ A.weight a := by
  obtain ⟨_, _, _, _, _, _, hp, _⟩ := A.cells a.1
  exact mul_nonneg (A.hw _) (hp _)

lemma wBox_nonneg (k : A.BoxIndex) : 0 ≤ A.wBox k :=
  div_nonneg (A.weight_nonneg _) (Nat.cast_nonneg _)

lemma sum_labels (f : A.Label → ℝ) :
    ∑ a, A.weight a * f a = ∑ s, A.w s * ∑ ω, A.pw s ω * f ⟨s, ω⟩ := by
  rw [Fintype.sum_sigma]
  simp only [weight, Finset.mul_sum, mul_assoc]

lemma sum_weight : ∑ a, A.weight a = 1 := by
  have hp (s : Fin A.M) : ∑ ω, A.pw s ω = 1 := by
    obtain ⟨_, _, _, _, _, _, _, h1, _⟩ := A.cells s
    exact h1
  simpa only [mul_one, hp, A.hw1] using A.sum_labels (fun _ => 1)

lemma avg_eq (f : A.BoxIndex → ℝ) :
    A.avg f = (∑ a, A.weight a * ∑ i, f ⟨a, i⟩) / h := by
  unfold avg wBox
  rw [Fintype.sum_sigma, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => div_mul_eq_mul_div _ _ _

lemma avg_X_le : A.avg A.X ≤ 2 * A.ε * R ^ (-2 : ℤ) := by
  rw [A.avg_eq, A.sum_labels, div_le_iff₀ A.hpos]
  exact A.excess.trans (by ring_nf; exact le_rfl)

def hole (a : A.Label) := A.ρ_hole a.1 a.2
def occ (a : A.Label) (x : Site d.toNat L) : ℝ :=
  (LinearMap.trace ℂ _ (create x * annihilate x * A.hole a)).re
def lost (a : A.Label) := ∑ x ∈ (A.Ωs a.1)ᶜ, A.occ a x

lemma hole_state (a : A.Label) :
    (A.hole a).IsPositive ∧ LinearMap.trace ℂ _ (A.hole a) = 1 ∧
      LinearMap.range (A.hole a) ≤ electronSector (Site d.toNat L) h := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hs, _⟩ := A.cells a.1
  exact hs a.2

lemma hole_mixture (X : Finset (Site d.toNat L)) :
    holeSetProb A.ρ X = ∑ a, A.weight a * basisProb (A.hole a) X := by
  rw [A.mixture, A.sum_labels]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hmix, _⟩ := A.cells s
  exact congrArg (A.w s * ·) (hmix X)

lemma occ_eq (a : A.Label) (x : Site d.toNat L) :
    A.occ a x = ∑ X, if x ∈ X then basisProb (A.hole a) X else 0 := by
  unfold occ
  rw [trace_create_mul_annihilate_eq_sum_basisProb (A.hole_state a).1, Complex.re_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  split_ifs <;> simp

lemma occ_nonneg (a : A.Label) (x : Site d.toNat L) : 0 ≤ A.occ a x := by
  rw [A.occ_eq]
  refine Finset.sum_nonneg fun X _ => ?_
  split_ifs
  · exact basisProb_nonneg (A.hole_state a).1 _
  · exact le_rfl

lemma lost_le : ∑ a, A.weight a * A.lost a ≤ A.ε * (h : ℝ) := by
  rw [A.sum_labels]
  refine le_trans (le_of_eq ?_) A.outside
  refine Finset.sum_congr rfl fun s _ => congrArg (A.w s * ·) ?_
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hmix, _⟩ := A.cells s
  unfold lost
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [stateExpect_emptyOp_eq_sum_holeSetProb (A.state s).1]
  simp_rw [A.occ_eq, Finset.mul_sum, hmix]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases hx : x ∈ X
  · simp only [hx, ↓reduceIte, hole]
  · simp [hx]

lemma tr_add_lost (a : A.Label) :
    (∑ i, A.tr ⟨a, i⟩) + A.lost a = (h : ℝ) := by
  obtain ⟨hside, _, hsum, hsupp, _, _, _, _, hχ, _, _, _, _, hΓ, _⟩ := A.cells a.1
  have ht := step1_trace_gamma_sum_eq d L R (A.center a.1) (A.side a.1) (A.η a.1)
    hside hsum hsupp A.Rpos (A.Ωs a.1) (A.χ_tor a.1 a.2) (hχ a.2)
    (A.hole a) (A.Γ a.1 a.2) (hΓ a.2)
  have he : ∑ i, A.tr ⟨a, i⟩ = ∑ x ∈ A.Ωs a.1, A.occ a x := ht
  rw [he, lost, Finset.sum_add_sum_compl]
  exact sum_trace_numOp_eq_sector (A.hole_state a).1 (A.hole_state a).2.1 (A.hole_state a).2.2

lemma avg_trace_bounds : 1 - A.ε ≤ A.avg A.tr ∧ A.avg A.tr ≤ 1 := by
  have he : (∑ a, A.weight a * ∑ i, A.tr ⟨a, i⟩) + ∑ a, A.weight a * A.lost a = (h : ℝ) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [← mul_add, A.tr_add_lost, ← Finset.sum_mul, A.sum_weight, one_mul]
  have hl : 0 ≤ ∑ a, A.weight a * A.lost a :=
    Finset.sum_nonneg fun a _ => mul_nonneg (A.weight_nonneg a)
      (Finset.sum_nonneg fun x _ => A.occ_nonneg a x)
  rw [A.avg_eq, le_div_iff₀ A.hpos, div_le_iff₀ A.hpos]
  constructor <;> linarith [A.lost_le]

lemma unit (a : A.Label) (i : Fin (A.nW a.1)) :
    ∀ z ∈ A.Ω a.1 i, ∑ j : Fin 2, ‖A.χ a i z j‖ ^ 2 = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, hχ, _⟩ := A.cells a.1
  exact fun z _ => hχ a.2 _

lemma admissible (a : A.Label) (i : Fin (A.nW a.1)) :
    IsAdmissibleGamma (A.Ω a.1 i) (A.χ a i) (A.Γ a.1 a.2 i) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, ha, _⟩ := A.cells a.1
  exact ha a.2 i

lemma V_nonneg (k : A.BoxIndex) : 0 ≤ A.V k := Nat.cast_nonneg _

lemma boundary_nonneg (k : A.BoxIndex) : 0 ≤ A.boundary k :=
  HubbardFerro.Excess.boundaryB_nonneg d A.μpos _ _

lemma boundary_le (k : A.BoxIndex) :
    A.c₁ * (kappaConst d * R ^ (-2 : ℤ)) ^ (1 + d.toReal / 2) * A.boundary k ≤ A.X k := by
  have h := A.control _ _ _ (A.unit k.1 k.2) (A.admissible k.1 k.2)
  exact (le_add_of_nonneg_right (mul_nonneg A.hc₁.le
    (Sec2.turnW_nonneg d A.n₀ A.s₀ _ _ _ (A.unit k.1 k.2) (A.admissible k.1 k.2)))).trans h.1

lemma X_nonneg (k : A.BoxIndex) : 0 ≤ A.X k :=
  (mul_nonneg (mul_nonneg A.hc₁.le (Real.rpow_nonneg A.μpos.le _))
    (A.boundary_nonneg k)).trans (A.boundary_le k)

lemma error_nonneg (k : A.BoxIndex) : 0 ≤ A.error k := by
  unfold error
  have hC := A.hC₂
  have hV := A.V_nonneg k
  have hX := A.X_nonneg k
  have hμ := A.μpos
  dsimp only
  positivity

lemma avg_nonneg {f : A.BoxIndex → ℝ} (hf : ∀ k, 0 ≤ f k) : 0 ≤ A.avg f :=
  Finset.sum_nonneg fun k _ => mul_nonneg (A.wBox_nonneg k) (hf k)

lemma trace_error (k : A.BoxIndex) :
    |A.tr k - fermiRho d A.n₀ A.s₀ (kappaConst d * R ^ (-2 : ℤ)) * A.V k| ≤
      3 * A.error k := by
  let μ := kappaConst d * R ^ (-2 : ℤ)
  let Ω := A.Ω k.1.1 k.2
  let Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ := A.Γ k.1.1 k.1.2 k.2
  obtain ⟨_, _, hlow, hhi, hout, _⟩ :=
    A.control _ _ _ (A.unit k.1 k.2) (A.admissible k.1 k.2)
  have hpos : 0 ≤ momTrace (fun p => 1 - fermiInd d A.n₀ A.s₀ μ p) Ω Γ :=
    HubbardFerro.Excess.momTrace_nonneg (fun _ => by unfold fermiInd; split <;> norm_num)
      (A.admissible k.1 k.2).1
  have he : A.tr k = momTrace (fermiInd d A.n₀ A.s₀ μ) Ω Γ +
      momTrace (fun p => 1 - fermiInd d A.n₀ A.s₀ μ p) Ω Γ := by
    rw [momTrace_fermiInd_eq_trace_fermiMat_mul d A.n₀ A.s₀ μ Ω Γ,
      momTrace_one_sub_fermiInd d A.n₀ A.s₀ μ Ω Γ]
    exact (add_sub_cancel _ _).symm
  change |A.tr k - fermiRho d A.n₀ A.s₀ μ * A.V k| ≤ 3 * A.error k
  rw [he, abs_le]
  change 0 ≤ fermiRho d A.n₀ A.s₀ μ * A.V k - momTrace (fermiInd d A.n₀ A.s₀ μ) Ω Γ at hlow
  change fermiRho d A.n₀ A.s₀ μ * A.V k - momTrace (fermiInd d A.n₀ A.s₀ μ) Ω Γ ≤ 3 * A.error k at hhi
  change momTrace (fun p => 1 - fermiInd d A.n₀ A.s₀ μ p) Ω Γ ≤ 3 * A.error k at hout
  constructor <;> linarith only [hlow, hhi, hpos, hout]

lemma avg_trace_error :
    |A.avg A.tr - fermiRho d A.n₀ A.s₀ (kappaConst d * R ^ (-2 : ℤ)) * A.avg A.V| ≤
      3 * A.avg A.error := by
  unfold avg
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [mul_left_comm _ (A.wBox k), ← mul_sub, abs_mul, abs_of_nonneg (A.wBox_nonneg k),
    mul_left_comm 3]
  exact mul_le_mul_of_nonneg_left (A.trace_error k) (A.wBox_nonneg k)

lemma avg_error_le :
    let μ := kappaConst d * R ^ (-2 : ℤ)
    A.avg A.error ≤ A.C₂ * Real.sqrt ((μ ^ (d.toReal / 2) * A.avg A.V) *
      (μ⁻¹ * A.avg A.X)) + A.C₂ * (μ⁻¹ * A.avg A.X) := by
  intro μ
  have he := step1_ensemble_d2_error_bound A.wBox A.V A.X A.error 1 A.C₂
    (μ ^ (d.toReal / 2)) μ⁻¹ A.wBox_nonneg A.V_nonneg A.X_nonneg zero_le_one A.hC₂.le
    (Real.rpow_nonneg A.μpos.le _) (inv_nonneg.mpr A.μpos.le)
    (fun k => by rw [one_mul]; exact le_rfl)
  rw [one_mul] at he
  exact he

lemma avg_boundary_le :
    A.c₁ * (kappaConst d * R ^ (-2 : ℤ)) ^ (1 + d.toReal / 2) * A.avg A.boundary ≤
      A.avg A.X := by
  unfold avg
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (A.boundary_le k) (A.wBox_nonneg k)

end Retained
end HubbardSurface.Sec7
