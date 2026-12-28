-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.PeriodKinetic
public import WeakExchange.CellBudget
import Mathlib

/-! # Aggregation of the folded local defect on a cut period -/

@[expose] public section
noncomputable section
namespace WeakExchange.Period
open HubbardCoexistence HubbardFerro HubbardSurface Tails
open scoped Matrix

theorem vector_tails (d : Dim) :
    ∃ C u : ℝ, 0 < C ∧ 0 < u ∧
      ∀ (R μ : ℝ) (n s : ℕ), 1 ≤ R → 1 ≤ n → 1 ≤ s →
        ((2^n*s : ℕ):ℝ) / R ≤ u → 0 ≤ R^2*μ → R^2*μ ≤ kappaConst d + 1/2 →
        TailBound R C ((multiscaleDiffOp d R n s).comp (paperThetaPosInvSqrtOp d R μ n s)) ∧
        KernelDecay R C ((multiscaleDiffOp d R n s).comp
          (ContinuousLinearMap.id ℂ (LatticeL2 d) - paperThetaOp d R n s)) := by
  let N := 2*d.toNat+2
  have hk := Sec1.kappaConst_pos d
  have hϑ := isHighEnergyCutoff_paperHighEnergyCutoff d
  obtain ⟨Ca,hCa,ha⟩ := lemma_4_2_part_a_general d hϑ (by norm_num : (0:ℝ)<1/2) N
  obtain ⟨Cb,hCb,hb⟩ := lemma_4_2_part_b_general d hϑ N
  have hp : 0 < 2*kappaConst d+2 := by positivity
  obtain ⟨u,hu,hsub⟩ := Balanced.multiW_sublevel_subset_ball d hp
  refine ⟨max Ca Cb,min 1 u,lt_max_of_lt_left hCa,lt_min one_pos hu,?_⟩
  intro R μ n s hr hn hs hmesh hμ hk'
  have hR : 0 < R := by linarith
  have hstep := (div_le_iff₀ hR).mp (le_min_iff.mp hmesh).1
  push_cast at hstep
  rw [one_mul] at hstep
  constructor
  · intro A B
    exact (ha n s R μ hn hs hR hstep hμ (by linarith) A B).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left Ca Cb)
        (Real.rpow_nonneg (by linarith [rescaledSetDist_nonneg hR A B]) _))
  · intro x y
    have h := hb n s R hn hs hR hstep (fun p ht => by
      have hq := hsub R n s hR hn hs (le_min_iff.mp hmesh).2 p ht
      rw [← Balanced.rescaledMom_norm_sq d hR]
      refine (pow_le_pow_left₀ (norm_nonneg _) hq.le 2).trans_eq ?_
      rw [mul_pow,Real.sq_sqrt hp.le]
      ring) x y
    exact h.2.trans (mul_le_mul_of_nonneg_right (le_max_right Ca Cb)
      (Real.rpow_nonneg (by linarith [rescaledDist_nonneg hR x y]) _))

/-- The internal kinetic inequality on arbitrary periodic subsets, on
the same mesh as the bad-cell inequality. -/
theorem periodic_kinetic (d : Dim) :
    ∃ C₂ c R₀ u : ℝ, 0 < C₂ ∧ 0 < c ∧ 0 < R₀ ∧ 0 < u ∧
      ∀ (R μ : ℝ) (W : Window), R₀ ≤ R → (W.stop:ℝ) / R ≤ u →
      balanced d R μ W.n W.s →
      ∀ {L : ℕ} [NeZero L] (p : Pair d L) (t : Sites d L) (A : Finset (Sites d L)),
        buffered p t W.stop →
        c * max 0 (p.q W R A - C₂ * ((A.card:ℝ)/R^d.toNat)) ≤
          (∑ y, torusWeight R A y * siteDefect p t R μ W.n W.s y) / R^d.toNat := by
  obtain ⟨C,u,hC,hu,hv⟩ := vector_tails d
  obtain ⟨R₀,z,hr,hz,hm⟩ := mesh_threshold d hu
  let G := 2 * (C * 2 ^ (2*d.toNat+1)) ^ 2
  have hG : 0 < G := by unfold G; positivity
  refine ⟨8 * 3 ^ d.toNat * C^2,G⁻¹,R₀,min u z,by positivity,by positivity,hr,
    lt_min hu hz,?_⟩
  intro R μ W hR hmesh hb L _ p t A hbuf
  obtain ⟨h₁₆,_,hμ,hκ,_⟩ := hm R μ W.n W.s hR W.blocks W.first (le_min_iff.mp hmesh).2 hb
  have hr' : 1 ≤ R := by linarith
  obtain ⟨hh,hl⟩ := hv R μ W.n W.s hr' W.blocks W.first (le_min_iff.mp hmesh).1 hμ hκ
  have hg : IsAdmissibleGamma (liftSet t p.Ω) (liftSpin p t)
      (liftFactor p t * (liftFactor p t)ᴴ) := by rw [liftFactor_gram]; exact lift_admissible p t
  have h := localQ_le hr' hC.le hκ hh hl (liftFactor p t) hg
    (fun x _ => liftSpin_unit p t x) (liftSet t A)
  rw [q_lift hbuf,card_lift,liftFactor_gram] at h
  refine le_trans ?_ (weightedDefect_fold p t (hr.trans_le hR) μ W.n W.s A)
  rw [inv_mul_le_iff₀ hG]
  exact max_le (mul_nonneg hG.le (weightedDefect_nonneg (hr.trans_le hR) (lift_admissible p t)))
    (sub_le_iff_le_add'.mpr h)

def localBudget {d : Dim} {L : ℕ} [NeZero L] (p : Pair d L) (t : Sites d L)
    (R μ : ℝ) (W : Window) (q : ℕ) (a : Sites d L) :=
  (∑ x, torusWeight R (threeCube d L q a) x * siteDefect p t R μ W.n W.s x) / R^d.toNat

/-- The sum estimate for cut pairs, with the actual folded defect, no
cell or kinetic input hypothesis. The overall constant and C₂ precede
both the cell size and tolerance. The budget is measured in the lift. -/
theorem cube_budget (d : Dim) :
    ∃ C₂ c : ℝ, 0 < C₂ ∧ 0 < c ∧ ∀ w η : ℝ, 1 ≤ w → 0 < η →
    ∃ b R₀ u : ℝ, 0 < b ∧ 0 < R₀ ∧ 0 < u ∧
    ∀ (R μ : ℝ) (W : Window), R₀ ≤ R → (W.stop:ℝ)/R ≤ u → balanced d R μ W.n W.s →
    ∀ {L q : ℕ} [NeZero L] (p : Pair d L) (t : Sites d L) (K : Cells d L R w),
      0 < q → q ∣ L → 3*q ≤ L → 1 ≤ (q:ℝ)/R → K.k ≤ 3*q →
      buffered p t (40*w*R) →
      (∀ a, p.torusBoxOsc R (threeCube d L q a) ≤ localBudget p t R μ W q a) ∧
        c * (∑ a ∈ corners d L q, p.cubeT W R η C₂ b q K.k K.large
          (localBudget p t R μ W q) a) ≤
          integratedDefect d R μ W.n W.s (liftSet t p.Ω) (liftSpin p t) (liftGamma p t) := by
  obtain ⟨C₂,ck,Rk,uk,hC,hk,hrk,huk,hkin⟩ := periodic_kinetic d
  obtain ⟨c,hc,hsum⟩ := sum_cubeT_le_siteDefect d
  refine ⟨C₂,c,hC,hc,?_⟩
  intro w η hw hη
  obtain ⟨cb,Rb,ub,hb,hrb,hub,hbad⟩ := bad_large d (by linarith : 0 ≤ w) hη
  refine ⟨min cb ck,max Rb Rk,min 1 (min ub uk),lt_min hb hk,by positivity,by positivity,?_⟩
  intro R μ W hR hu hbal L q _ p t K hq hqL h3q hs hsize hbuf
  obtain ⟨hbr,hkr⟩ := max_le_iff.mp hR
  have hr := hrb.trans_le hbr
  have hsmall := (div_le_iff₀ hr).mp (le_min_iff.mp hu).1
  rw [one_mul] at hsmall
  have hstep : buffered p t R := hbuf.mono (by nlinarith)
  obtain ⟨hbu,hku⟩ := le_min_iff.mp (le_min_iff.mp hu).2
  have ha := hbad R μ W.n W.s hbr W.blocks W.first hbu hbal p t K hbuf
  have ht (a : Sites d L) := hkin R μ W hkr hku hbal p t (threeCube d L q a) (hstep.mono hsmall)
  rw [← total_siteDefect p t hr μ W.n W.s]
  refine hsum hq hqL K.pos K.divides hsize W R η C₂ cb ck K.large p
    (siteDefect p t R μ W.n W.s) hr hs (by nlinarith [K.size.1]) hb hk
    (siteDefect_nonneg hr) (localOsc_le_siteDefect hstep hr μ W.n W.s)
    (fun z _ => ha z) ?_
  intro a _
  have he : C₂ * (((threeCube d L q a).card:ℝ)/R^d.toNat) =
      (3:ℝ)^d.toNat * C₂ * ((q:ℝ)/R)^d.toNat := by
    rw [threeCube_eq_cube hq h3q,cube_card _ h3q]
    push_cast
    rw [mul_pow,div_pow]
    ring
  have h := ht a
  rwa [he] at h

end WeakExchange.Period
