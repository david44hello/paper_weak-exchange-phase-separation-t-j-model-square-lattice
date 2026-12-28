-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Theorem31Coeff
public import SquareTJ.Crude55Sums
public import SquareTJ.Crude55TermI
public import SquareTJ.Crude55Cut
public import SquareTJ.Crude55Scales
public import SquareTJ.Crude55Arith
import Mathlib

/-!
# Proposition 5.5 from Lemmas 5.1, 5.3, 5.4, Proposition 4.1 and Theorem 3.1
(`SquareTJ.Crude55Reduce`)
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Crude55

open Filter Topology MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

section Fixed
variable {L : ℕ} [NeZero L]

lemma crudeQ2D_ii_eq {p l : ℕ} [NeZero p] (ς ζ R : ℝ) (kc : ℕ) (P : PartDraw .d2 L p l)
    (I Y : Region .d2 L) (f : Wave .d2 L) :
    crudeQ2D_ii ς ζ R kc P I Y f =
      ∑ e ∈ Crude.boundaryBondsIn .d2 L I Y, hopBond ς ζ R kc P I f e.1 e.2 := by
  unfold crudeQ2D_ii hopBond
  exact Finset.sum_comm

lemma window_sum_le_singletSum {q : ℕ} {Q : Sites .d2 L} (hq : 0 < q)
    (hqL : q ∣ L) (hQ : Q ∈ corners .d2 L q) (m : ℕ) (f : Wave .d2 L) :
    ∑ e ∈ (bonds .d2 L Finset.univ).filter (fun e => e.2 ∈ cube q Q),
      windowSinglet m e.1 e.2 f ≤ singletSum m (chiHatQ q Q) f := by
  unfold singletSum
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hone : ∀ e ∈ (bonds .d2 L Finset.univ).filter (fun e => e.2 ∈ cube q Q),
      chiHatQ q Q e.1 = 1 := by
    intro e he
    refine chiHatQ_eq_one_of_mem (Crude.thicken_cube_subset_enlarged hq hqL hQ hq1 ?_)
    exact (Finset.mem_product.mp (Finset.mem_filter.mp (bonds_into_subset _ he)).1).1
  calc _ = ∑ e ∈ (bonds .d2 L Finset.univ).filter (fun e => e.2 ∈ cube q Q),
        chiHatQ q Q e.1 ^ 2 * windowSinglet m e.1 e.2 f :=
        Finset.sum_congr rfl fun e he => by rw [hone e he, one_pow, one_mul]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ =>
        mul_nonneg (sq_nonneg _) (windowSinglet_nonneg m e.1 e.2 f)

/-- The mean of term (ii) for fixed parameters, from the bound for one bond. -/
theorem term_ii_mean_le {q p l kc : ℕ} [NeZero p] (hq : 2 ≤ q) (hp : CellParams L p l)
    (hqL : q ∣ L) (hlq : 8 * l ≤ q) {S_O : Finset (Sites .d2 L)} (hS : S_O ⊆ corners .d2 L q)
    {Q : Sites .d2 L} (hQ : Q ∈ corners .d2 L q) (f : Wave .d2 L) {ς ζ R C : ℝ} {ϱ : ℕ}
    (hC : 0 ≤ C) (hϱ : 1 ≤ ϱ) (hL : 96 * (2 * l) + 8 * l + 6 < L)
    (hr : Crude.sigmaRadius .d2 * (l : ℝ) + 4 * (ϱ : ℝ) + 1 ≤ (q : ℝ))
    (hhop : ∀ (P : PartDraw .d2 L p l) (I : Region .d2 L), CellAdapted P I →
      ThickBoxes .d2 q Iᶜ → ∀ (x y : Sites .d2 L), x ∈ I → y ∉ I → (torusGraph 2 L).Adj x y →
      hopBond ς ζ R kc P I f x y ≤ C * hopPrice l ϱ x y f) :
    (section8JointLaw2D hq p l).mean (fun s =>
      crudeQ2D_ii ς ζ R kc s.2 (surf p l (S_O.biUnion (cube q)) s) (cube q Q) f) ≤
      500 * C / (q : ℝ) *
        ((2 + 328 * Crude.sigmaConst .d2) * (l : ℝ) ^ 2 *
            kinetic .d2 (Absorb.fiveCube .d2 L q Q) f +
          4 * (1 / (l : ℝ) ^ 4 + 1 / (ϱ : ℝ) ^ 2) *
            occupation .d2 (Absorb.fiveCube .d2 L q Q) f +
          singletSum ϱ (chiHatQ q Q) f) := by
  have hq0 : 0 < q := by omega
  have hqq : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  have h2l : 2 * l ≤ L := by omega
  have hpt : ∀ s : Draw L q p l,
      crudeQ2D_ii ς ζ R kc s.2 (surf p l (S_O.biUnion (cube q)) s) (cube q Q) f ≤
        ∑ e ∈ Crude.boundaryBondsIn .d2 L (surf p l (S_O.biUnion (cube q)) s) (cube q Q),
          C * hopPrice l ϱ e.1 e.2 f := by
    intro s
    rw [crudeQ2D_ii_eq]
    refine Finset.sum_le_sum fun e he => ?_
    obtain ⟨hb, hadj⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp he).1
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hb
    exact hhop s.2 _ (surf_adapted hp h2l _ _ _) (surf_thick hp hqL hlq hS _ _) e.1 e.2 h1
      (Finset.mem_compl.mp h2) hadj
  refine ((section8JointLaw2D (L := L) hq p l).mean_le fun s _ => hpt s).trans ?_
  refine (boundary_mean_le hq hp hqL hlq hS (cube q Q)
    (fun x y => C * hopPrice l ϱ x y f)
    fun x y => mul_nonneg hC (hopPrice_nonneg l ϱ x y f)).trans ?_
  rw [← Finset.mul_sum]
  have hsum := sum_hopPrice_le hp.l_pos hϱ hL (cube q Q) f hr
  have hfive : thicken .d2 (q : ℝ) (cube q Q) ⊆ Absorb.fiveCube .d2 L q Q :=
    (Crude.thicken_cube_subset_enlarged hq0 hqL hQ le_rfl).trans
      (Absorb.enlarged_subset_fiveCube hq0 hqL hQ)
  have hk := Crude.kinetic_mono hfive f
  have hn := Crude.occupation_mono hfive f
  have hσ := Crude.sigmaConst_pos .d2
  have h1 := mul_le_mul_of_nonneg_left hk
    (show 0 ≤ (2 + 328 * Crude.sigmaConst .d2) * (l : ℝ) ^ 2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hn
    (show 0 ≤ 4 * (1 / (l : ℝ) ^ 4 + 1 / (ϱ : ℝ) ^ 2) by positivity)
  have h3 := window_sum_le_singletSum hq0 hqL hQ ϱ f
  have hall := hsum.trans (add_le_add (add_le_add h1 h2) h3)
  calc _ = 500 * C / (q : ℝ) *
        ∑ e ∈ (bonds .d2 L Finset.univ).filter (fun e => e.2 ∈ cube q Q),
          hopPrice l ϱ e.1 e.2 f := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hall (by positivity)

end Fixed

/-- The bound for term (ii) of Proposition 5.5 with all its quantifiers. -/
def TermIIBound (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (ς : ℝ), 0 < ς → ς ≤ 1 / 4 → ∀ (ζ : ℝ), 0 < ζ → ζ ≤ 1 / 100 →
    ∀ (n₀ : ℕ), 1 ≤ ζ ^ 6 * (n₀ : ℝ) → ∀ᶠ R : ℝ in atTop,
    ∀ (s₀ q kc : ℕ) (hq : 2 ≤ q), ζ⁻¹ ≤ (q : ℝ) / R →
    ∀ (W : Window), W.n = n₀ → W.s = s₀ → W.α = α → W.δ = 1 / 16 →
    ∀ (L : ℕ) [NeZero L], IsEvenTorusSize L → q ∣ L → 2 ^ kc ∣ L →
      Eq31Pointwise (1 / 10) R n₀ s₀ L →
    ∀ (p p₁ : ℕ) [NeZero p] [NeZero p₁], CellParams L p (smallCellSide2D R) →
      CellParams L p₁ (20 * windowSide ζ R) →
    ∀ (S_O : Finset (Sites .d2 L)), S_O ⊆ corners .d2 L q →
    ∀ (Q : Sites .d2 L), Q ∈ corners .d2 L q → ∀ (f : Wave .d2 L),
      R ^ 2 * (section8JointLaw2D hq p (smallCellSide2D R)).mean (fun s =>
        crudeQ2D_ii ς ζ R kc s.2 (surf p (smallCellSide2D R) (S_O.biUnion (cube q)) s)
          (cube q Q) f) ≤
        C / ((q : ℝ) / R) * ((ζ + hopErr R) *
          (R ^ 2 * kinetic .d2 (Absorb.fiveCube .d2 L q Q) f +
            occupation .d2 (Absorb.fiveCube .d2 L q Q) f) +
          ζ⁻¹ * D_pos_phys p₁ (20 * windowSide ζ R) q W R f Q)

/-- Term (ii) from Lemma 5.4, Proposition 4.1 and Theorem 3.1 with `δ = ζ²` and any
coefficient `a₃₁ > 0`. -/
theorem termIIBound_of_lemmas_and_theorem_3_1_coeff {α a₃₁ : ℝ}
    (hH : HopBound) (hS : SingletBound) (ha₃₁ : 0 < a₃₁) (h31 : Theorem_3_1_Coeff α a₃₁) : TermIIBound α := by
  obtain ⟨Ch, hCh, l₀, hhop⟩ := hH
  obtain ⟨Cs, hCs, hsing⟩ := hS
  obtain ⟨C₃, hC₃, hlarge⟩ := h31
  have hσ := Crude.sigmaConst_pos .d2
  have hσr := Crude.sigmaRadius_pos .d2
  refine ⟨hopConst (500 * Ch) (2 + 328 * Crude.sigmaConst .d2) Cs C₃ a₃₁,
    hopConst_pos (by positivity) (by positivity) hCs.le hC₃.le ha₃₁, ?_⟩
  intro ς hς hς4 ζ hζ hζ1 n₀ hn₀
  have hζ1' : ζ ≤ 1 := by linarith
  have hδ0 : 0 < ζ ^ 2 := by positivity
  have hδ4 : ζ ^ 2 ≤ 1 / 4 := by nlinarith
  obtain ⟨b₁, hb₁⟩ := hsing (ζ ^ 2) hδ0 hδ4
  obtain ⟨b₂, _, hb₂⟩ := hlarge (1 / 10) (by norm_num) 2 (by norm_num) (ζ ^ 2) hδ0 hδ4
  obtain ⟨m₀, hm₀⟩ := hb₁ (max b₁ b₂) (le_max_left _ _)
  have hlarge' := hb₂ (max b₁ b₂) (le_max_right _ _)
  filter_upwards [hlarge', eventually_ge_atTop (1 : ℝ),
    tendsto_smallCellSide.eventually_ge_atTop (l₀ : ℝ),
    (tendsto_windowSide hζ).eventually_ge_atTop (max (m₀ : ℝ) 1),
    small_le_window hζ hζ1', large_in_window hζ hζ1',
    windowSide_small hζ (2000 + 200 + Crude.sigmaRadius .d2)] with
    R h31R hR1 hl₀ hϱm hlϱ hwin hsmall
  intro s₀ q kc hq hqR W hWn hWs hWα hWδ L _ hLeven hqL hkcL h31p p p₁ _ _ hp hp₁ S_O hSO Q hQ f
  set l := smallCellSide2D R
  set ϱ := windowSide ζ R
  have hR0 : 0 < R := by linarith
  have hq0 : 0 < q := by omega
  have hqq : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  have hqL' : q ≤ L := Nat.le_of_dvd (NeZero.pos L) hqL
  have hinv : (100 : ℝ) ≤ ζ⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hζ]
    linarith
  have hqR100 : 100 * R ≤ (q : ℝ) := (le_div_iff₀ hR0).mp (hinv.trans hqR)
  have hϱ1 : 1 ≤ ϱ := by exact_mod_cast (le_max_right (m₀ : ℝ) 1).trans hϱm
  have hϱ1' : (1 : ℝ) ≤ (ϱ : ℝ) := by exact_mod_cast hϱ1
  have hϱm₀ : m₀ ≤ ϱ := by exact_mod_cast (le_max_left (m₀ : ℝ) 1).trans hϱm
  have hlϱ' : (l : ℝ) ≤ (ϱ : ℝ) := by exact_mod_cast hlϱ
  have hl₀' : l₀ ≤ l := by exact_mod_cast hl₀
  have hσϱ : 0 ≤ Crude.sigmaRadius .d2 * (ϱ : ℝ) := by positivity
  have hsplit : (2000 + 200 + Crude.sigmaRadius .d2) * (ϱ : ℝ) =
      2200 * (ϱ : ℝ) + Crude.sigmaRadius .d2 * (ϱ : ℝ) := by ring
  rw [hsplit] at hsmall
  have h2200 : 2200 * ϱ ≤ q := by
    have : ((2200 * ϱ : ℕ) : ℝ) ≤ (q : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hr : Crude.sigmaRadius .d2 * (l : ℝ) + 4 * (ϱ : ℝ) + 1 ≤ (q : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlϱ' hσr.le
    linarith
  have hςζ : 8 * (ς * ζ * R) ≤ (q : ℝ) := by
    have h1 : ς * ζ ≤ 1 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hR0.le
    linarith
  -- the mean over the surface bonds
  have hT := term_ii_mean_le (kc := kc) (ς := ς) (ζ := ζ) (R := R) (C := Ch) (ϱ := ϱ)
    hq hp hqL (by omega) hSO hQ f hCh.le hϱ1 (by omega) hr
    (fun P I hPI hI x y hx hy hxy => hhop ς ζ R hς hς4 hζ hζ1 hR1 l kc p q L hl₀' hlϱ (by omega)
      hςζ hqL' hkcL hp P I hPI hI f x y hx hy hxy)
  -- Proposition 4.1
  have hχL : ∀ x y, (torusGraph 2 L).Adj x y → |chiHatQ q Q x - chiHatQ q Q y| ≤ 2 / (q : ℝ) :=
    fun x y hxy => chiHatQ_lipschitz hq0 Q hxy
  have hW := hm₀ ϱ hϱm₀ p₁ L (by omega) hp₁ (chiHatQ q Q) (chiHatQ_mem_Icc q Q) (2 / (q : ℝ))
    (by positivity) hχL f
  have hsupp : occupation .d2 (thicken .d2 (100 * (ϱ : ℝ))
      (Finset.univ.filter fun x => chiHatQ q Q x ≠ 0)) f ≤
      occupation .d2 (Absorb.fiveCube .d2 L q Q) f :=
    Crude.occupation_mono (thicken_supp_subset hq0 hqL hQ (by linarith)) f
  have hsuppR : occupation .d2 (thicken .d2 R
      (Finset.univ.filter fun x => chiHatQ q Q x ≠ 0)) f ≤
      occupation .d2 (Absorb.fiveCube .d2 L q Q) f :=
    Crude.occupation_mono (thicken_supp_subset hq0 hqL hQ (by linarith)) f
  -- Theorem 3.1
  have hn₀' : 1 ≤ (ζ ^ 2) ^ 3 * (n₀ : ℝ) := by rw [← pow_mul]; exact hn₀
  have hX := h31R n₀ s₀ (20 * ϱ) q hn₀' (by omega) (by omega) hwin.1 hwin.2 (by linarith) W hWn
    hWs hWα hWδ L hLeven h31p p₁ hp₁ (chiHatQ q Q) (chiHatQ_mem_Icc q Q) hχL f
  dsimp only at hX
  have hkin := weighted_kinetic_le (L := L) (by omega : 4 ≤ q) hqL hQ f
  have hocc := weighted_occupation_le hq0 hqL hQ f
  have hk0 := Crude.kinetic_nonneg .d2 (Absorb.fiveCube .d2 L q Q) f
  have hn0 := Crude.occupation_nonneg .d2 (Absorb.fiveCube .d2 L q Q) f
  have hX0 := partRemainderXMean2D_nonneg p₁ (20 * ϱ) (max b₁ b₂) (chiHatQ q Q) f
  have hDpos := D_pos_phys_nonneg p₁ (20 * ϱ) q W R f Q
  have hDle : D_chi p₁ (20 * ϱ) W R (chiHatQ q Q) (chiHatQ_mem_Icc q Q) f ≤
      D_pos_phys p₁ (20 * ϱ) q W R f Q := le_max_right _ _
  have hkx0 : 0 ≤ ∑ e ∈ bonds .d2 L Finset.univ,
      Absorb.weightedOrdCost (stdSign _) (chiHatQ q Q) e.1 e.2 f :=
    Finset.sum_nonneg fun e _ => Absorb.weightedOrdCost_nonneg _ _ _ _ f
  have hge : 1 ≤ R / ζ := (one_le_div hζ).mpr (by linarith)
  refine term_ii_arith (l2 := (l : ℝ) ^ 2) (l4 := (l : ℝ) ^ 4) (r2 := (ϱ : ℝ) ^ 2)
    (X := partRemainderXMean2D p₁ (20 * ϱ) (max b₁ b₂) (chiHatQ q Q) f)
    (kx := ∑ e ∈ bonds .d2 L Finset.univ,
      Absorb.weightedOrdCost (stdSign _) (chiHatQ q Q) e.1 e.2 f)
    (W := singletSum ϱ (chiHatQ q Q) f)
    (by positivity) (by positivity) hCs.le hC₃.le ha₃₁ hζ hζ1' hR0 hqq hqR hk0 hn0 hDpos hX0 hkx0
    (by positivity) ?_ (windowSide_lower hζ hR0.le) (windowSide_upper hge) hT ?_ hkin ?_
  · have hl1 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hp.l_pos
    positivity
  · refine hW.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h := mul_le_mul_of_nonneg_left hsupp (sq_nonneg (2 / (q : ℝ)))
    linarith
  · have hWK : Absorb.weightedKinetic .d2 R (chiHatQ q Q) f =
        R ^ 2 * ∑ e ∈ bonds .d2 L Finset.univ,
          Absorb.weightedOrdCost (stdSign _) (chiHatQ q Q) e.1 e.2 f := rfl
    rw [hWK] at hX
    have h1 := mul_le_mul_of_nonneg_left hsuppR (sq_nonneg (((q : ℝ) / R)⁻¹))
    have h2 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (le_refl (R ^ 2 * ∑ e ∈ bonds .d2 L Finset.univ,
        Absorb.weightedOrdCost (stdSign _) (chiHatQ q Q) e.1 e.2 f)) hocc) h1)
      (show 0 ≤ C₃ * ζ ^ 2 by positivity)
    exact (sub_le_iff_le_add.mp (hX.trans hDle)).trans (add_le_add le_rfl h2)

/-- Term (ii) from `Theorem_3_1_Physical α`, the case `a₃₁ = 1 / (π - 1) - α`. -/
theorem termIIBound_of_lemmas_and_theorem_3_1 {α : ℝ} (hα : α < 1 / (Real.pi - 1))
    (hH : HopBound) (hS : SingletBound) (h31 : Theorem_3_1_Physical α) : TermIIBound α :=
  termIIBound_of_lemmas_and_theorem_3_1_coeff hH hS (sub_pos.mpr hα)
    (theorem_3_1_coeff_of_physical h31)

end SquareTJ.Crude55
