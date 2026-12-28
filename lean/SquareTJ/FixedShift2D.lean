-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Model
public import WeakExchange.Outside
public import WeakExchange.TruncatedPairMatrix
public import WeakExchange.FixedKinetic
public import HubbardPlane.Body.OneBody
import Mathlib

/-!
# Exact 2D identification with the signed planar one-hole form at `α = 0.466` (`SquareTJ.FixedShift2D`)

Planar (`d = .d2`) counterpart of `WeakExchange.FixedFactor`, `WeakExchange.FixedBound`, and
`WeakExchange.FixedKinetic`:
1. `qbar_eq_2D`: identifies `(scalePair (rawPair .d2 L l v g ω) ϕ hϕ).qbar W R Finset.univ`
   at `W.α = alphaMin2D = 0.466` (`HubbardPlane.alpha0`) with
   `R² ∑_Y HubbardPlane.torQbar W.δ W.n W.s (cbar l v ω) (fun x i => cbar l v ω x i * beta2D ... Y x)`.
2. `measured_one_body_2D`: applies `HubbardPlane.one_body` directly to the measured planar pair
   `scalePair (rawPair .d2 L l v g ω) ϕ hϕ` termwise in `(Y, ω)`.
3. `kinetic_sum_2D`: exact 2D weighted ordered-hopping kinetic identity
   `weightedKinetic .d2 R ϕ g = R² ∑_Y ∑_{a : Fin 2} ∑_x sqn (hopVec (family2D g ϕ Y) a x)`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.FixedShift2D

open WeakExchange WeakExchange.Outside WeakExchange.TruncatedPair WeakExchange.FixedShift
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open HubbardPlane (T2 sq2 chiP formXY torQ torQbar cbar Flipped freeE dipE jumpSum weakSum
  markSum rawSize rawFree rawWeak kap0)
open scoped Matrix ComplexOrder BigOperators ComplexConjugate

variable {L l : ℕ} [NeZero L]

lemma chiP_eq_rankOneProj (χ : Spinor) : chiP χ = rankOneProj χ := by
  ext i j
  simp [chiP, rankOneProj, Matrix.vecMulVec_apply]

lemma bondForm_eq_formXY_2D (W : Window) (hα : W.α = alphaMin2D)
    (p : Pair .d2 L) (hp : p.Ω = Finset.univ) (x y : Sites .d2 L) (v : Spinor) :
    p.bondForm W x y v = formXY W.δ (chiP (p.χ x)) (chiP (p.χ y)) v := by
  have hline : ∀ z, p.line z = chiP (p.χ z) := fun z => by
    simp only [Pair.line, hp, Finset.mem_univ, ite_true, chiP_eq_rankOneProj]
  have hα' : W.α = HubbardPlane.alpha0 := by
    rw [hα]; rfl
  have hθ' : 1 - HubbardPlane.alpha0 = HubbardPlane.theta0 := by
    norm_num [HubbardPlane.alpha0, HubbardPlane.theta0]
  have hsq : ∀ u : Spinor, HubbardTexture.sq2 u = sq2 u := fun _ => rfl
  unfold Pair.bondForm formXY
  simp only [true_and, hline, hα', hθ', hsq]
  split_ifs with h1 h2
  · exfalso; linarith
  · rfl
  · rfl
  · exfalso; linarith

variable {κ : Type} [Fintype κ]

/-- 2D spinor-amplitude tensor `χ(x, i) * β(k, x)` on `Orb .d2 L × κ`. -/
def tensor2D (χ : Sites .d2 L → Spinor) (β : κ → Sites .d2 L → ℂ) :
    Matrix (Orb .d2 L) κ ℂ := Matrix.of fun p k => χ p.1 p.2 * β k p.1

lemma factor_shift_2D (W : Window) (hα : W.α = alphaMin2D)
    (p : Pair .d2 L) (hp : p.Ω = Finset.univ) (R : ℝ)
    (β : κ → Sites .d2 L → ℂ) (a : Fin 2) (s : ℕ) :
    factorShifted (tensor2D p.χ β) Finset.univ R (p.bondForm W) a s =
      R ^ 2 * ∑ k, torQ W.δ p.χ (fun x i => p.χ x i * β k x) a s := by
  unfold factorShifted torQ
  simp only [Finset.mem_univ, ↓reduceIte, bondForm_eq_formXY_2D W hα p hp]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset κ))]
  unfold factorDelta tensor2D
  simp only [Matrix.of_apply]
  have hv : ∀ (u w : Spinor), u - w = (fun j => u j - w j) := fun _ _ => rfl
  simp only [hv]
  ring!

lemma factor_average_2D (W : Window) (hα : W.α = alphaMin2D)
    (p : Pair .d2 L) (hp : p.Ω = Finset.univ) (R : ℝ) (β : κ → Sites .d2 L → ℂ) :
    factorQbar W R p (tensor2D p.χ β) Finset.univ =
      R ^ 2 * ∑ k, torQbar W.δ W.n W.s p.χ (fun x i => p.χ x i * β k x) := by
  unfold torQbar factorQbar
  rw [Finset.sum_comm (s := (Finset.univ : Finset κ)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he := funext (factor_shift_2D W hα p hp R β a)
  rw [he, TruncatedPair.scaleAvg_const_mul]
  exact congrArg (R ^ 2 * ·) (HubbardPlane.scaleAvg_sum W.n W.s Finset.univ
    (fun k => torQ W.δ p.χ (fun x i => p.χ x i * β k x) a))

/-- Spatially weighted normalized one-hole amplitude `β_{l,v,g,ϕ,ω}(Y, x)` on `T2 L`. -/
def beta2D (l : ℕ) (v : Sites .d2 L) (g : TJConf (Sites .d2 L) → ℂ) (ϕ : Sites .d2 L → ℝ)
    (ω : Sites .d2 L → Label (Sites .d2 L)) (Y : Finset (Sites .d2 L)) (x : Sites .d2 L) : ℂ :=
  (ϕ x : ℂ) * normOneHoleAmp .d2 L l v g ω Y x

lemma measured_factor_2D (v : Sites .d2 L) (g : TJConf (Sites .d2 L) → ℂ) (ϕ : Sites .d2 L → ℝ)
    (hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1) (ω : Sites .d2 L → Label (Sites .d2 L)) :
    let p := scalePair (rawPair .d2 L l v g ω) ϕ hϕ
    let F := tensor2D p.χ (beta2D l v g ϕ ω)
    p.Γ = F * Fᴴ := by
  intro p F
  ext a b
  have he : p.χ = labelSpinor .d2 L l v ω := rfl
  unfold F
  rw [he]
  unfold p
  rw [scalePair_Γ_apply, rawPair_Γ]
  simp only [rawDensityMatrix, Matrix.of_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, tensor2D, beta2D,
    Finset.mul_sum, Finset.sum_mul, star_mul', RCLike.star_def, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Exact identification of the 2D measured pair's `qbar` with `HubbardPlane.torQbar` at
`α = 0.466` (`alphaMin2D`). -/
theorem qbar_eq_2D (W : Window) (hα : W.α = alphaMin2D)
    (R : ℝ) (v : Sites .d2 L) (g : TJConf (Sites .d2 L) → ℂ) (ϕ : Sites .d2 L → ℝ)
    (hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1) (ω : Sites .d2 L → Label (Sites .d2 L)) :
    (scalePair (rawPair .d2 L l v g ω) ϕ hϕ).qbar W R Finset.univ =
      R ^ 2 * ∑ Y : Region .d2 L, torQbar W.δ W.n W.s (cbar l v ω)
        (fun x i => cbar l v ω x i * beta2D l v g ϕ ω Y x) := by
  have h := measured_factor_2D (l := l) v g ϕ hϕ ω
  dsimp only at h
  rw [pair_qbar_eq_kernelQbar, h, ← factorQbar_eq_kernelQbar]
  exact factor_average_2D W hα _ rfl R _

lemma beta2D_flip (v : Sites .d2 L) (g : TJConf (Sites .d2 L) → ℂ) (ϕ : Sites .d2 L → ℝ)
    (ω : Sites .d2 L → Label (Sites .d2 L)) (Y : Region .d2 L) (x : Sites .d2 L)
    (hx : Flipped l v ω x) :
    beta2D l v g ϕ ω Y x = 0 := by
  classical
  let cell := cellIdx l v
  let X := insert x Y
  have hbad : ¬ (ω (cell x)).2 ⊆ cellSites cell X (cell x) := by
    intro hs
    have hm : x ∈ cellSites cell X (cell x) := hs hx
    exact (Finset.mem_filter.mp hm).2.2 (Finset.mem_insert_self x Y)
  have hzero : labelAmp .d2 L l v g ω (insert x Y) = 0 := by
    unfold labelAmp ampl
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hz : (∏ i, cellVec (cellSites cell X i) (ω i) σ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (cell x)) (by simp [cellVec, hbad])
    unfold X cell at hz
    simp [hz]
  simp [beta2D, normOneHoleAmp, amp, hzero]

lemma beta2D_mass (v : Sites .d2 L) (g : TJConf (Sites .d2 L) → ℂ) (ϕ : Sites .d2 L → ℝ)
    (hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1) (ω : Sites .d2 L → Label (Sites .d2 L)) :
    ∑ Y : Region .d2 L, ∑ x, ‖beta2D l v g ϕ ω Y x‖ ^ 2 =
      (scalePair (rawPair .d2 L l v g ω) ϕ hϕ).localTrace Finset.univ := by
  rw [Finset.sum_comm, scalePair_localTrace]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [rawPair_site_diag, Finset.mul_sum]
  exact Finset.sum_congr rfl fun Y _ => by simp [beta2D, mul_pow]

set_option maxHeartbeats 800000 in
/-- **2D measured one-body comparison at `α = 0.466` (`alphaMin2D`)**:
applies `HubbardPlane.one_body` directly to `scalePair (rawPair .d2 L l v g ω) ϕ hϕ` termwise
over all background hole sets `Y` for any noise field `N` vanishing on flipped sites. -/
theorem measured_one_body_2D :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / C →
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ A : ℝ, 1 ≤ A →
    ∃ (b : ℕ) (D : ℝ), 1 ≤ b ∧ 1 ≤ D ∧
    ∀ (R ε κ w β₁ : ℝ) (W : Window) (l L : ℕ) [NeZero L],
      W.α = alphaMin2D → W.δ = δ → W.n = n₀ →
      0 < ε → D * ε ^ 2 ≤ 1 → 1 / (W.s : ℝ) ^ 2 ≤ A * ε ^ 2 →
      2 ^ (n₀ + 3) * W.s ≤ L → 0 < κ → κ ≤ δ ^ 2 → D ≤ l → D * l ≤ L →
      (l : ℝ) / δ ^ 4 ≤ W.s → 1 / δ ^ 3 ≤ w * l → 0 < w → 0 < β₁ → 1 ≤ δ * β₁ * W.s →
      ∀ (v : Sites .d2 L) (g : TJConf (Sites .d2 L) → ℂ)
        (ϕ : Sites .d2 L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1)
        (ω : Sites .d2 L → Label (Sites .d2 L))
        (N : Region .d2 L → T2 L → T2 L → ℂ),
        (∀ Y I x, Flipped l v ω x → N Y I x = 0) →
      let P := scalePair (rawPair .d2 L l v g ω) ϕ hϕ
      P.qbar W R Finset.univ ≤
        (1 + C * δ) * (R ^ 2 * ∑ Y : Region .d2 L,
          (freeE l v ω (beta2D l v g ϕ ω Y) -
            (1 - δ) * kap0 * dipE b l v Y ω (beta2D l v g ϕ ω Y) +
            HubbardPlane.alpha0 * jumpSum κ l v Y ω (beta2D l v g ϕ ω Y) (N Y))) +
        C * δ * (R ^ 2 * ∑ Y : Region .d2 L,
          (w * weakSum κ l v Y ω (beta2D l v g ϕ ω Y) +
            β₁ * markSum b κ l v Y ω (beta2D l v g ϕ ω Y)) +
          (R * ε) ^ 2 * P.localTrace Finset.univ) +
        D * (R ^ 2 * ∑ Y : Region .d2 L,
          (rawSize l v Y ω (N Y) / ((W.s : ℝ) * l) +
            rawFree l v Y ω (N Y) +
            rawWeak κ l v Y ω (N Y) / l)) := by
  obtain ⟨C, hC, h1⟩ := HubbardPlane.one_body
  refine ⟨C, hC, fun δ hδ hδC => ?_⟩
  obtain ⟨n₀, hn₀, h2⟩ := h1 δ hδ hδC
  refine ⟨n₀, hn₀, fun A hA => ?_⟩
  obtain ⟨b, D, hb, hD, h3⟩ := h2 A hA
  refine ⟨b, D, hb, hD, ?_⟩
  intro R ε κ w β₁ W l L _ hα hδW hnW hε hDε hsA hL hκ hκδ hDl hDlL hls hwl hw hβ₁ hβs
    v g ϕ hϕ ω N hN P
  have hy : ∀ Y : Region .d2 L,
      torQbar δ n₀ W.s (cbar l v ω) (fun x i => cbar l v ω x i * beta2D l v g ϕ ω Y x) ≤
        (1 + C * δ) * (freeE l v ω (beta2D l v g ϕ ω Y) -
          (1 - δ) * kap0 * dipE b l v Y ω (beta2D l v g ϕ ω Y) +
          HubbardPlane.alpha0 * jumpSum κ l v Y ω (beta2D l v g ϕ ω Y) (N Y)) +
        C * δ * (w * weakSum κ l v Y ω (beta2D l v g ϕ ω Y) +
          β₁ * markSum b κ l v Y ω (beta2D l v g ϕ ω Y) +
          ε ^ 2 * ∑ x, ‖beta2D l v g ϕ ω Y x‖ ^ 2) +
        D * (rawSize l v Y ω (N Y) / ((W.s : ℝ) * l) +
          rawFree l v Y ω (N Y) +
          rawWeak κ l v Y ω (N Y) / l) := fun Y =>
    (h3 ε κ w β₁ W.s l L v Y ω (beta2D l v g ϕ ω Y) (N Y) hε hDε W.first hsA hL hκ hκδ hDl hDlL
      hls hwl hw hβ₁ hβs (beta2D_flip v g ϕ ω Y) (hN Y)).2
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Region .d2 L))) fun Y _ => hy Y
  have hrhs_eq :
      ∑ Y : Region .d2 L,
        ((1 + C * δ) * (freeE l v ω (beta2D l v g ϕ ω Y) -
          (1 - δ) * kap0 * dipE b l v Y ω (beta2D l v g ϕ ω Y) +
          HubbardPlane.alpha0 * jumpSum κ l v Y ω (beta2D l v g ϕ ω Y) (N Y)) +
        C * δ * (w * weakSum κ l v Y ω (beta2D l v g ϕ ω Y) +
          β₁ * markSum b κ l v Y ω (beta2D l v g ϕ ω Y) +
          ε ^ 2 * ∑ x, ‖beta2D l v g ϕ ω Y x‖ ^ 2) +
        D * (rawSize l v Y ω (N Y) / ((W.s : ℝ) * l) +
          rawFree l v Y ω (N Y) +
          rawWeak κ l v Y ω (N Y) / l)) =
      (1 + C * δ) * (∑ Y : Region .d2 L,
          (freeE l v ω (beta2D l v g ϕ ω Y) -
            (1 - δ) * kap0 * dipE b l v Y ω (beta2D l v g ϕ ω Y) +
            HubbardPlane.alpha0 * jumpSum κ l v Y ω (beta2D l v g ϕ ω Y) (N Y))) +
        C * δ * ((∑ Y : Region .d2 L,
          (w * weakSum κ l v Y ω (beta2D l v g ϕ ω Y) +
            β₁ * markSum b κ l v Y ω (beta2D l v g ϕ ω Y))) +
          ε ^ 2 * ∑ Y : Region .d2 L, ∑ x, ‖beta2D l v g ϕ ω Y x‖ ^ 2) +
        D * (∑ Y : Region .d2 L,
          (rawSize l v Y ω (N Y) / ((W.s : ℝ) * l) +
            rawFree l v Y ω (N Y) +
            rawWeak κ l v Y ω (N Y) / l)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    congr 2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hrhs_eq] at hsum
  unfold P
  rw [qbar_eq_2D W hα R v g ϕ hϕ ω, hδW, hnW, ← beta2D_mass (l := l) v g ϕ hϕ ω]
  have hmul := mul_le_mul_of_nonneg_left hsum (sq_nonneg R)
  refine hmul.trans (le_of_eq ?_)
  ring

/-- Spatially weighted one-hole amplitude family on `T2 L`. -/
def family2D (g : TJConf (Sites .d2 L) → ℂ) (ϕ : Sites .d2 L → ℝ)
    (Y : Region .d2 L) (x : Sites .d2 L) : Cfg (Sites .d2 L) → ℂ :=
  (ϕ x : ℂ) • amp (stdSign _).sgn (holeVec g) Y x

lemma sum_steps_2D (hL : 3 ≤ L) (F : Sites .d2 L → Sites .d2 L → ℝ)
    (hF : ∀ x y, 0 ≤ F x y) :
    (∑ e ∈ bonds .d2 L Finset.univ, F e.1 e.2) =
    ∑ a : Fin Dim.d2.toNat, ∑ x, (F x (x + Pi.single a 1) + F (x + Pi.single a 1) x) := by
  classical
  have he : (∑ e ∈ bonds .d2 L Finset.univ, F e.1 e.2) =
      ∑ x, ∑ p : Fin Dim.d2.toNat × Bool, F x (Crossover.stepBy p x) := by
    rw [bonds, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact le_antisymm (Crossover.sum_adj_le x (hF x)) (Crossover.sum_stepBy_le hL x (hF x))
  rw [he, Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool, Finset.sum_add_distrib]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight (Pi.single a 1 : Sites .d2 L))]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  funext k
  by_cases hk : k = a
  · subst hk; simp [Crossover.stepBy]
  · simp [Crossover.stepBy, hk]

lemma hop_cost_2D (hL : 3 ≤ L) (g : TJConf (Sites .d2 L) → ℂ)
    (ϕ : Sites .d2 L → ℝ) (a : Fin Dim.d2.toNat) (x : Sites .d2 L) :
    ∑ Y : Region .d2 L, sqn (hopVec (family2D g ϕ Y) a x) =
      weightedOrdCost (stdSign _) ϕ x (x + Pi.single a 1) g +
      weightedOrdCost (stdSign _) ϕ (x + Pi.single a 1) x g := by
  have hn : x ≠ x + Pi.single a 1 := by
    intro h
    have he := congrFun h a
    simp only [Pi.add_apply, Pi.single_eq_same, left_eq_add] at he
    exact Crossover.one_ne_zero_zmod (by omega) he
  exact bond_cost (stdSign _) ϕ g hn

/-- **Exact 2D ordered hopping identity for a spatial cutoff `ϕ`**:
`weightedKinetic .d2 R ϕ g = R² ∑_Y ∑_{a : Fin 2} ∑_x sqn (hopVec (family2D g ϕ Y) a x)`. -/
theorem kinetic_sum_2D (hL : 3 ≤ L) (R : ℝ) (g : TJConf (Sites .d2 L) → ℂ)
    (ϕ : Sites .d2 L → ℝ) :
    weightedKinetic .d2 R ϕ g =
      R ^ 2 * ∑ Y : Region .d2 L, ∑ a : Fin Dim.d2.toNat, ∑ x : Sites .d2 L,
        sqn (hopVec (family2D g ϕ Y) a x) := by
  rw [weightedKinetic, sum_steps_2D hL (fun x y => weightedOrdCost (stdSign _) ϕ x y g)
    (fun x y => weightedOrdCost_nonneg _ _ _ _ _)]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Region .d2 L)))]
  refine congrArg (R ^ 2 * ·) (Finset.sum_congr rfl fun a _ => ?_)
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Region .d2 L)))]
  exact Finset.sum_congr rfl fun x _ => (hop_cost_2D hL g ϕ a x).symm

end SquareTJ.FixedShift2D
