-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Sec7Turning
public import HubbardSurface.Sec7Selection

/-!
# The good-window volume bound

At a plateau center, the discarded trace, impurity, squared row error and
scaled spin-direction error have vanishing averages. The finite-volume
estimate therefore applies outside a set of negligible normalized volume.
-/

@[expose] public section
noncomputable section

namespace HubbardSurface.Sec7

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface.Sec1
open HubbardTexture (TorMom)
open scoped BigOperators InnerProductSpace Matrix ComplexOrder ComplexConjugate ENNReal


private def impurityBound (C u : ℝ) := u + u + 2 * u + 2 * C * u

private def rowBound (C u : ℝ) := 2 * u + 4 * (2 * u) + 8 * C * u

private def coreBound (C u : ℝ) :=
  u + (2 * Real.sqrt (C * 2) + Real.sqrt (rowBound C u)) * Real.sqrt (rowBound C u) +
    (2 * u + C * u) + (2 * Real.sqrt (C * 2) * Real.sqrt (2 * u) + 2 * u) + C * u

private def traceBound (C u : ℝ) :=
  coreBound C u + 2 * Real.sqrt (C + coreBound C u + u) * Real.sqrt u + u

private lemma choose_tolerance (C : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ u : ℝ, 0 < u ∧ impurityBound C u ≤ τ ∧ traceBound C u ≤ τ := by
  have hi : Continuous (impurityBound C) := by unfold impurityBound; fun_prop
  have he : Continuous (traceBound C) := by unfold traceBound coreBound rowBound; fun_prop
  have h0 : impurityBound C 0 < τ := by simpa [impurityBound] using hτ
  have h1 : traceBound C 0 < τ := by simpa [traceBound, coreBound, rowBound] using hτ
  have hp : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  have hi' : Tendsto (impurityBound C) (𝓝[>] 0) (𝓝 (impurityBound C 0)) :=
    hi.continuousAt.continuousWithinAt
  have he' : Tendsto (traceBound C) (𝓝[>] 0) (𝓝 (traceBound C 0)) :=
    he.continuousAt.continuousWithinAt
  obtain ⟨u, hu, hiu, heu⟩ := (hp.and ((hi'.eventually (gt_mem_nhds h0)).and
    (he'.eventually (gt_mem_nhds h1)))).exists
  exact ⟨u, hu, hiu.le, heu.le⟩

private lemma control_errors {C u N r F ρ tail out imp hs mag : ℝ}
    (hC : 0 ≤ C) (hu : 0 ≤ u) (hN : 0 ≤ N) (htail : 0 ≤ tail) (hmag : 0 ≤ mag)
    (hNr : N * r ≤ C) (hFr : F ≤ r * 2) (hρr : ρ ≤ r)
    (hdiff : |F - ρ| ≤ r * u) (ht : tail ≤ u)
    (ho : out ≤ u) (hi : imp ≤ u) (hh : hs ≤ u) (hm : r * mag ≤ u) :
    let Y := 2 * hs + 4 * F * mag + 8 * N * r * tail
    let B := imp + (2 * Real.sqrt (N * F) + Real.sqrt Y) * Real.sqrt Y +
      (F * mag + N * r * tail) +
      (2 * Real.sqrt (N * F) * Real.sqrt (F * mag) + F * mag) + N * |F - ρ|
    out + imp + 2 * hs + 2 * N * r * tail ≤ impurityBound C u ∧
      B + 2 * Real.sqrt (N * ρ + B + out) * Real.sqrt out + out ≤ traceBound C u := by
  intro Y B
  have hv := mul_le_mul hNr ht htail hC
  have hfm : F * mag ≤ 2 * u := by
    linarith only [mul_le_mul_of_nonneg_right hFr hmag, hm]
  have hnf : N * F ≤ C * 2 := by
    linarith only [mul_le_mul_of_nonneg_left hFr hN, hNr]
  have hnr := (mul_le_mul_of_nonneg_left hρr hN).trans hNr
  have hnd : N * |F - ρ| ≤ C * u := by
    linarith only [mul_le_mul_of_nonneg_left hdiff hN, mul_le_mul_of_nonneg_right hNr hu]
  have hY : Y ≤ rowBound C u := by
    unfold Y rowBound
    linarith only [hv, hfm, hh]
  have hB : B ≤ coreBound C u := by
    unfold B coreBound
    gcongr
  constructor
  · unfold impurityBound
    linarith only [ho, hi, hh, hv]
  · unfold traceBound
    gcongr

namespace Retained

variable {d : Dim} {L : ℕ} [NeZero L] {R : ℝ} {h : ℕ} (A : Retained d L R h)


def cost (ℓ : ℝ) (k : A.BoxIndex) (x : Site d.toNat L) :=
  A.localDefect (ℓ + 2) k x + A.magCost k x

lemma cost_nonneg (ℓ : ℝ) (k : A.BoxIndex) (x : Site d.toNat L) : 0 ≤ A.cost ℓ k x :=
  add_nonneg (A.defect_nonneg _ k x) (A.magCost_nonneg k x)

lemma window_size_bound {ℓ : ℝ} (hℓ : 0 < ℓ) (hw : 4 * (ℓ + 3) ≤ A.t)
    (x : Site d.toNat L) :
    ((typicalWindowBox d L R (ℓ + 2) x).card : ℝ) * (R ^ d.toNat)⁻¹ ≤ (ℓ + 3) ^ d.toNat := by
  have hR := A.Rpos
  have hL : (ℓ + 2) * R < (L : ℝ) / 2 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hR.le) A.hL
    linarith
  rw [typicalWindowBox_card_eq_zero, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hR _), ← mul_pow]
  refine (typicalWindowBox_card_bounds d L hR (by positivity) hL).2.trans ?_
  exact pow_le_pow_left₀ (by positivity) (by linarith [A.hR]) _

private lemma close_of_cost {ℓ u τ : ℝ} (hℓ : 0 < ℓ) (hw : 4 * (ℓ + 3) ≤ A.t)
    (hu : 0 < u) (hi : impurityBound ((ℓ + 3) ^ d.toNat) u ≤ τ)
    (he : traceBound ((ℓ + 3) ^ d.toNat) u ≤ τ)
    (hf : A.scaledDensity ≤ 2) (hfd : |A.scaledDensity - rhoStarConst d| ≤ u)
    (ht : A.tail ≤ u) (k : A.BoxIndex) (x : Site d.toNat L) (hx : x ∈ A.plateau k.1.1 k.2)
    (hc : A.cost ℓ k x ≤ u) : WindowClose d L R ℓ τ x (A.hole k.1) := by
  let μ := kappaConst d * R ^ (-2 : ℤ)
  let F := fermiRho d A.n₀ A.s₀ μ
  let r := (R ^ d.toNat)⁻¹
  have hr : 0 < r := inv_pos.mpr (pow_pos A.Rpos _)
  have hF : F = r * A.scaledDensity := by
    unfold scaledDensity r
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ A.Rpos.ne'), one_mul]
  have hFr : F ≤ r * 2 := hF.trans_le (mul_le_mul_of_nonneg_left hf hr.le)
  have hρ : fermiDensity d μ ≤ r := by
    rw [scaled_fermiDensity d A.Rpos]
    exact mul_le_of_le_one_left hr.le (rhoStar_lt_one d).le
  have hdiff : |F - fermiDensity d μ| ≤ r * u := by
    rw [hF, scaled_fermiDensity d A.Rpos, mul_comm (rhoStarConst d), ← mul_sub, abs_mul,
      abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left hfd hr.le
  have ho := A.outTrace_nonneg (ℓ + 2) k x
  have himp := A.localRows_nonneg (ℓ + 2) A.rowImp_nonneg k x
  have hhs := A.localRows_nonneg (ℓ + 2) A.rowHS_nonneg k x
  have hmag := A.magCost_nonneg k x
  unfold cost localDefect at hc
  have hb := control_errors (out := A.outTrace (ℓ + 2) k x)
    (imp := A.localRows (ℓ + 2) A.rowImp k x) (hs := A.localRows (ℓ + 2) A.rowHS k x)
    (by positivity : 0 ≤ (ℓ + 3) ^ d.toNat) hu.le (Nat.cast_nonneg _) A.tail_nonneg
    (A.localMag_nonneg k x) (A.window_size_bound hℓ hw x) hFr hρ hdiff ht
    (by linarith only [hc, himp, hhs, hmag]) (by linarith only [hc, ho, hhs, hmag])
    (by linarith only [hc, ho, himp, hmag])
    (show A.magCost k x ≤ u by linarith only [hc, ho, himp, hhs])
  obtain ⟨hside, hη, _, hsupp, _, _, _, _, hχ, hadm, _, hσ, _, hΓ, _⟩ := A.cells k.1.1
  obtain ⟨hs, v, hv, _, _, h1, h2⟩ :=
    step3_single_window_bounds d L A.hn A.hs A.hR hℓ hw A.hL A.hμ
      (A.center k.1.1 k.2) (A.side k.1.1 k.2) (hside k.2) (A.η k.1.1 k.2)
      (hη k.2) (hsupp k.2) (A.Ωs k.1.1) (A.χ_tor k.1.1 k.1.2) (hχ k.1.2)
      (A.Γ k.1.1 k.1.2 k.2) (hadm k.1.2 k.2) (A.hole k.1) (hσ k.1.2).1 (hσ k.1.2).2.1
      (hΓ k.1.2 k.2) x (A.plateau_mem hx).1 (A.plateau_mem hx).2.2
  exact ⟨_, hs, v, hv, h1.trans (hb.1.trans hi), h2.trans (hb.2.trans he)⟩

end Retained
namespace RegularSequence
variable {d : Dim} {L : ℕ → ℕ} [∀ n, NeZero (L n)] {R : ℕ → ℝ} {h : ℕ → ℕ}
  {A : ∀ n, Retained d (L n) (R n) (h n)}

variable {ℓ : ℝ} (H : RegularSequence d ℓ A)

include H

lemma cost_vanishes (hℓ : 0 < ℓ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n) atTop atTop) :
    Tendsto (fun n => (A n).centerAvg ((A n).cost ℓ)) atTop (𝓝 0) := by
  have he := (H.defect hℓ hR hLR).add H.turning
  rw [add_zero] at he
  exact he.congr fun n => ((A n).centerAvg_add _ _).symm

/-- Enough good centers remain after discarding the transition region and
all centers with large local errors. -/
theorem good_windows (hℓ : 0 < ℓ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n) atTop atTop)
    (τ η : ℝ) (hτ : 0 < τ) (hη : 0 < η) :
    ∀ᶠ n in atTop, GoodWindows d (L n) (R n) ℓ τ η (h n) (A n).ρ := by
  obtain ⟨u, hu, hi, he⟩ := choose_tolerance ((ℓ + 3) ^ d.toNat) hτ
  have hv := (H.plateau.sub ((H.cost_vanishes hℓ hR hLR).div_const u)).mul_const (rhoStarConst d)
  rw [zero_div, sub_zero, div_mul_cancel₀ _ (rhoStarConst_pos d).ne'] at hv
  filter_upwards [H.density.eventually (gt_mem_nhds (by linarith [rhoStar_lt_one d] :
    rhoStarConst d < 2)), Metric.tendsto_nhds.mp H.density u hu,
    H.tail.eventually (gt_mem_nhds hu),
    hv.eventually (lt_mem_nhds (by linarith : 1 - η < 1))] with n hf hfd ht hvol
  rw [Real.dist_eq] at hfd
  exact (A n).good_of_small_cost (f := (A n).cost ℓ) hu
    (fun k x _ => (A n).cost_nonneg ℓ k x)
    ((A n).close_of_cost hℓ (H.width n) hu hi he hf.le hfd.le ht.le) hvol.le

end RegularSequence

/-- Proposition 7.2(i), retaining the same measured ensembles for the spin estimate. -/
theorem proposition_7_2_holes (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (lem_7_1 : Lem71Inputs d) (palm_dpp : PalmInputs d ℓ) :
    ∃ R₀ : ℝ → ℝ → ℝ, (∀ ε c, 0 < R₀ ε c) ∧
      ∀ (L : ℕ → ℕ) [∀ n, NeZero (L n)]
        (_hL : ∀ n, IsEvenTorusSize (L n))
        (U : ℕ → ℝ) (hU : ∀ n, 0 < U n)
        (h : ℕ → ℕ) (hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n))
        (ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
        (hpos : ∀ n, (ρ n).IsPositive)
        (htr : ∀ n, LinearMap.trace ℂ _ (ρ n) = 1)
        (hsupp : ∀ n, LinearMap.range (ρ n) ≤ projectedSpace (Site d.toNat (L n)) ⊓
          electronSector (Site d.toNat (L n) × Fin 2) (torusSites d (L n) - h n))
        (ε c : ℕ → ℝ)
        (_hε_pos : ∀ n, 0 < ε n ∧ ε n < 1)
        (_hε_lim : Tendsto ε atTop (𝓝 0))
        (_hc : ∀ n, 0 < c n ∧ c n ≤ rhoStarConst d / 2)
        (_hR : ∀ n, R₀ (ε n) (c n) ≤ polaronR d (U n))
        (_hLR : ∀ n, R₀ (ε n) (c n) * polaronR d (U n) ≤ (L n : ℝ))
        (_hdens : ∀ n, |((h n : ℝ) * polaronR d (U n) ^ d.toReal) /
            (torusSites d (L n) : ℝ) - c n| ≤ ε n * c n)
        (_henergy : ∀ n, stateDopingY d (L n) (U n) (h n) (ρ n) ≤
            (kappaConst d + ε n) * (h n : ℝ) * polaronR d (U n) ^ (-2 : ℤ)),
        Tendsto (fun n =>
            typicalHoleProcessLaw d (L n) (polaronR d (U n)) ℓ (polaronR_pos d (hU n))
              (h n) (hh n).1 (hh n).2 (ρ n) (hpos n) (htr n) (hsupp n))
          atTop (𝓝 palm_dpp.μ_palm) ∧
        let R := fun n => polaronR d (U n)
        Tendsto R atTop atTop ∧ Tendsto (fun n => (L n : ℝ) / R n) atTop atTop ∧
          ∃ A : ∀ n, Retained d (L n) (R n) (h n),
            (∀ n, (A n).ρ = ρ n) ∧ (∀ n, (A n).ξ ≤ ε n) ∧ RegularSequence d ℓ A := by
  obtain ⟨R₀, hpos, hsel⟩ := select_retained d ℓ hℓ lem_7_1
  refine ⟨R₀, hpos, ?_⟩
  intro L inst hL U hU h hh ρ hp htr hs ε c hε he hc hR hLR hd hY
  obtain ⟨hr, hlr, A, hρ, hξ, ha⟩ :=
    hsel L hL U hU h hh ρ hp htr hs ε c hε he hc hR hLR hd hY
  refine ⟨?_, hr, hlr, A, hρ, hξ, ha⟩
  refine tendsto_typicalHole_of_good_windows d hℓ L (fun n => polaronR d (U n))
    (fun n => polaronR_pos d (hU n)) hr hlr h hh ρ hp htr hs
    palm_dpp.μ_palm palm_dpp.is_palm ?_
  intro τ η ht heta
  filter_upwards [ha.good_windows hℓ hr hlr τ η ht heta] with n hn
  rwa [hρ n] at hn

end HubbardSurface.Sec7
