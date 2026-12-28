-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.PeriodCells
public import WeakExchange.CellBudgetCells
import Mathlib

/-! # Folding the complete lattice defect onto a period -/

@[expose] public section
noncomputable section
namespace WeakExchange.Period
open HubbardCoexistence HubbardFerro HubbardSurface Tails ShiftBounds

variable {d : Dim} {L : ℕ} [NeZero L] {R μ w η : ℝ} {n s : ℕ}
  {p : Pair d L} {t k : Sites d L} {A K : Finset (Sites d L)}

lemma dist_fold_le (t : Sites d L) (x y : Lattice d) :
    torusMaxDist (foldSite t x) (foldSite t y) ≤
      Finset.univ.sup (fun i => (x i-y i).natAbs) := by
  refine Finset.sup_le fun i hi => ?_
  simp only [foldSite,add_sub_add_right_eq_sub,← Int.cast_sub]
  exact (coordDist_intCast_le (L := L) (x i-y i)).trans (Finset.le_sup
    (f := fun j => (x j-y j).natAbs) hi)

lemma setDist_fold_le (t : Sites d L) (x : Lattice d) (K : Finset (Sites d L)) :
    torusSetDist (foldSite t x) K ≤ latSetDist x (liftSet t K) := by
  unfold torusSetDist latSetDist
  by_cases hk : K.Nonempty
  · have hl : (liftSet t K).Nonempty := hk.image _
    rw [dite_eq_left hk,dite_eq_left hl]
    refine Finset.le_inf' hl _ fun y hy => ?_
    exact (Finset.inf'_le _ (folded_mem hy)).trans (dist_fold_le t x y)
  · rw [dite_eq_right hk]
    exact Nat.zero_le _

lemma weight_fold_le (t : Sites d L) (hR : 0 < R) (K : Finset (Sites d L)) (x : Lattice d) :
    latWeight R (liftSet t K) x ≤ torusWeight R K (foldSite t x) := by
  unfold latWeight torusWeight
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (add_le_add_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (setDist_fold_le t x K)) hR.le) 1) (by simp)

def foldDensity (t : Sites d L) (D : Lattice d → ℝ) (x : Sites d L) : ℝ :=
  ∑' y : (foldSite t) ⁻¹' {x}, D y.val

lemma fold_sum (t : Sites d L) {D : Lattice d → ℝ} (hs : Summable D) :
    ∑ x, foldDensity t D x = ∑' y, D y := by
  have he := (hs.hasSum.tsum_fiberwise (foldSite t)).tsum_eq
  rw [tsum_fintype] at he
  exact he

lemma fold_weighted (t : Sites d L) (hR : 0 < R) (K : Finset (Sites d L))
    {D : Lattice d → ℝ} (hs : Summable D) (hd : ∀ y, 0 ≤ D y) :
    (∑' y, latWeight R (liftSet t K) y * D y) ≤
      ∑ x, torusWeight R K x * foldDensity t D x := by
  have hs' := summable_latWeight_mul hR (liftSet t K) hd hs
  rw [← fold_sum t hs']
  refine Finset.sum_le_sum fun x _ => ?_
  unfold foldDensity
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun y => ?_) (hs'.subtype _)
    ((hs.subtype _).mul_left _)
  have he : foldSite t y.val = x := y.property
  have h := weight_fold_le t hR K y.val
  rw [he] at h
  exact mul_le_mul_of_nonneg_right h (hd _)

def siteDefect (p : Pair d L) (t : Sites d L) (R μ : ℝ) (n s : ℕ) : Sites d L → ℝ :=
  foldDensity t (localDefect d R μ n s (liftSet t p.Ω) (liftSpin p t) (liftGamma p t))

lemma siteDefect_nonneg (hR : 0 < R) (x : Sites d L) : 0 ≤ siteDefect p t R μ n s x :=
  tsum_nonneg fun _ => localDefect_nonneg d hR.le μ n s _ _ (lift_admissible p t) _

theorem total_siteDefect (p : Pair d L) (t : Sites d L) (hR : 0 < R) (μ : ℝ) (n s : ℕ) :
    (∑ x, siteDefect p t R μ n s x) / R^d.toNat =
      integratedDefect d R μ n s (liftSet t p.Ω) (liftSpin p t) (liftGamma p t) := by
  obtain ⟨hs,he⟩ := tsum_localDefect_div_eq_integratedDefect d hR μ n s
    (liftSet t p.Ω) (liftSpin p t) (liftGamma p t)
  unfold siteDefect
  rwa [fold_sum t hs]

lemma weightedDefect_fold (p : Pair d L) (t : Sites d L) (hR : 0 < R) (μ : ℝ) (n s : ℕ)
    (K : Finset (Sites d L)) :
    weightedDefect R μ n s (liftSet t K) (liftSet t p.Ω) (liftSpin p t) (liftGamma p t) ≤
      (∑ x, torusWeight R K x * siteDefect p t R μ n s x) / R^d.toNat :=
  div_le_div_of_nonneg_right (fold_weighted t hR K
    (tsum_localDefect_div_eq_integratedDefect d hR μ n s _ _ (liftGamma p t)).1
    (localDefect_nonneg d hR.le μ n s _ _ (lift_admissible p t))) (by positivity)

/-- Lattice Lemma 4.3(a) in periodic variables on boxes away from the seam. -/
theorem periodic_bad (d : Dim) (hw : 0 ≤ w) (hη : 0 < η) :
    ∃ c R₀ u : ℝ, 0 < c ∧ 0 < R₀ ∧ 0 < u ∧
      ∀ (R μ : ℝ) (n s : ℕ), R₀ ≤ R → 1 ≤ n → 1 ≤ s →
        ((2^n*s : ℕ):ℝ) / R ≤ u → balanced d R μ n s →
      ∀ {L : ℕ} [NeZero L] (p : Pair d L) (t k : Sites d L) (A K : Finset (Sites d L)),
        k ∈ K → A.Nonempty → unwrapped t A →
        (∀ x ∈ A, closeTo (w*R) (liftSite t x) (liftSite t k)) → p.bad R η A →
        c * (1 + p.localTrace A) ≤
          (∑ x, torusWeight R K x * siteDefect p t R μ n s x) / R^d.toNat := by
  obtain ⟨c,R₀,u,hc,hr,hu,h⟩ := lemma_4_3_a d hw hη
  refine ⟨c,R₀,u,hc,hr,hu,?_⟩
  intro R μ n s hR hn hs hmesh hb L _ p t k A K hk hA ha hx hbad
  rw [← lift_trace p t A]
  refine le_trans ?_ (weightedDefect_fold p t (hr.trans_le hR) μ n s K)
  exact h R μ n s hR hn hs hmesh hb _ _ _ (liftSite t k) _ _ (mem_lift.mpr hk)
    (hA.image _) (by
      intro x hm
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hm
      exact hx y hy)
    (lift_admissible p t) (liftSpin_unit p t) (bad_lift ha hbad)

end WeakExchange.Period
