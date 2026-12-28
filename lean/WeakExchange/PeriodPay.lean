-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.PeriodTrace
public import WeakExchange.CellLink
import Mathlib

/-! # Cubes that pay for a cut pair -/

@[expose] public section
noncomputable section
namespace WeakExchange.Period
open HubbardCoexistence HubbardFerro HubbardSurface Tails
open scoped Matrix

variable {d : Dim} {L q : ℕ} [NeZero L] {R w : ℝ}

def cutCost (p : Pair d L) (t : Sites d L) (K : Cells d L R w) (W : Window)
    (μ η C₂ c₀ : ℝ) (q : ℕ) (a : Sites d L) : ℝ :=
  p.cubeT W R η C₂ c₀ q K.k K.large (localBudget p t R μ W q) a

lemma localBudget_nonneg (p : Pair d L) (t : Sites d L) (hR : 0 < R)
    (μ : ℝ) (W : Window) (q : ℕ) (a : Sites d L) :
    0 ≤ localBudget p t R μ W q a :=
  div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (torusWeight_nonneg hR _ x)
    (siteDefect_nonneg hR x)) (by positivity)

lemma gamma_le_cost (p : Pair d L) (t : Sites d L) (K : Cells d L R w) (W : Window)
    (μ η C₂ c₀ : ℝ) (q : ℕ) (a : Sites d L) (hR : 0 < R) :
    c₀ * p.gammaCube W R η C₂ q K.k K.large a ≤ cutCost p t K W μ η C₂ c₀ q a :=
  le_add_of_nonneg_left (localBudget_nonneg p t hR μ W q a)

lemma cutCost_nonneg (p : Pair d L) (t : Sites d L) (K : Cells d L R w) (W : Window)
    (μ η C₂ : ℝ) {c₀ : ℝ} (hc : 0 ≤ c₀) (q : ℕ) (a : Sites d L) (hR : 0 < R) :
    0 ≤ cutCost p t K W μ η C₂ c₀ q a :=
  (mul_nonneg hc (p.gammaCube_nonneg W R η C₂ q K.k K.large a)).trans
    (gamma_le_cost p t K W μ η C₂ c₀ q a hR)

/-- The three lower bounds in Lemma 4.4, with a common constant. -/
def Pays (p : Pair d L) (D : Grid d L q) (R c b : ℝ) (T : Sites d L → ℝ) : Prop :=
  let s₁ := (q:ℝ)/R
  (∀ a ∈ corners d L q,
    ((b/9 ≤ p.cubeOcc D R a ∧ p.cubeOcc D R a ≤ 1-b/2) ∨ 2 ≤ p.cubeOcc D R a) →
    c * b ^ ((d.toReal-1)/d.toReal) * (1+p.cubeOcc D R a) * s₁^(d.toNat-1) ≤ T a) ∧
  (∀ a ∈ corners d L q, ∀ a' ∈ neighborhood d q 1 a,
    1-2*b ≤ p.cubeOcc D R a → p.cubeOcc D R a' ≤ b/3 →
    c * s₁^(d.toNat-1) ≤ T a + T a') ∧
  (∀ a ∈ corners d L q, p.cubeOcc D R a ≤ b/3 →
    1/64 ≤ p.weightedTrace (fun x => D.χ a x ^ 2) → c/s₁ ≤ T a)

/-- All three prices and the total cost control, derived for the same
cut pair from the true site defect. The grid uses the unshifted
cell corners. No spectral or geometric inequalities are assumed. -/
theorem cut_prices (d : Dim) :
    ∃ C₂ c b₀ cp : ℝ, 0 < C₂ ∧ 0 < c ∧ 0 < b₀ ∧ b₀ ≤ 1/8 ∧ 0 < cp ∧
    ∀ b : ℝ, 0 < b → b ≤ b₀ → ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ η w : ℝ, 0 < η → η ≤ η₀ → 1 ≤ w →
    ∃ c₀ R₀ u S : ℝ, 0 < c₀ ∧ 4 ≤ R₀ ∧ 0 < u ∧ 1 ≤ S ∧
    ∀ (R μ : ℝ) (W : Window), R₀ ≤ R → (W.stop:ℝ)/R ≤ u → balanced d R μ W.n W.s →
    ∀ {L q : ℕ} [NeZero L] (p : Pair d L) (t : Sites d L) (K : Cells d L R w) (D : Grid d L q),
      3*q ≤ L → S ≤ (q:ℝ)/R → buffered p t (40*w*R) →
      Pays p D R cp b (cutCost p t K W μ η C₂ c₀ q) ∧
      c * (∑ a ∈ corners d L q, cutCost p t K W μ η C₂ c₀ q a) ≤
        integratedDefect d R μ W.n W.s (liftSet t p.Ω) (liftSpin p t) (liftGamma p t) := by
  obtain ⟨C₂,c,h₂,hc,hbudget⟩ := cube_budget d
  obtain ⟨C,R₁,u₁,hC,hr₁,hu₁,htr⟩ := cube_tail d
  obtain ⟨b₀,cp,hb₀,hb₀',hcp,hpay⟩ := lemma_4_4 d
  refine ⟨C₂,c,b₀,cp,h₂,hc,hb₀,hb₀',hcp,?_⟩
  intro b hb hb'
  obtain ⟨η₀,hη₀,hp⟩ := hpay b hb hb'
  refine ⟨η₀,hη₀,?_⟩
  intro η w hη hη' hw
  obtain ⟨c₀,R₂,u₂,h₀,hr₂,hu₂,hbud⟩ := hbudget w η hw hη
  obtain ⟨S,hS,hp'⟩ := hp η w c₀ C hη.le hη' hw h₀ hC
  refine ⟨c₀,max 4 (max R₁ R₂),min u₁ u₂,max S w,h₀,le_max_left _ _,by positivity,
    hS.trans (le_max_left _ _),?_⟩
  intro R μ W hR hu hbal L q _ p t K D hL hs hbuf
  have h₄ := (max_le_iff.mp hR).1
  have hr : 0 < R := by linarith
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (max_le_iff.mp hR).2
  obtain ⟨hs₁,hs₂⟩ := max_le_iff.mp hs
  have hk : K.k ≤ 3*q := by
    have he := (le_div_iff₀ hr).mp hs₂
    exact_mod_cast (show (K.k:ℝ) ≤ 3*q by linarith [K.size.2,Nat.cast_nonneg (α := ℝ) q])
  obtain ⟨hosc,htot⟩ := hbud R μ W h₂ (le_min_iff.mp hu).2 hbal p t K D.positive D.divides
    hL (hS.trans hs₁) hk hbuf
  have ht := htr R μ W h₁ (le_min_iff.mp hu).1 hbal p t D
  obtain ⟨ha,hb,hc⟩ := hp' hL D W R C₂ K.large p (localBudget p t R μ W q)
    h₄ hs₁ K.pos K.divides (by nlinarith [K.size.1]) (by nlinarith [K.size.2])
    (fun x _ => K.box_subset_large hr (by linarith) x) (fun x _ => hosc x)
  exact ⟨⟨ha,hb,fun a h => hc a h (ht a h)⟩,htot⟩

end WeakExchange.Period
