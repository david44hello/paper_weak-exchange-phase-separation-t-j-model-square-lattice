-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SharpBall
public import WeakExchange.SeaBound
import Mathlib

/-! # Uniform smallness of the transition band -/

@[expose] public section
noncomputable section
namespace WeakExchange.Tails
open HubbardCoexistence HubbardFerro HubbardFerro.Holes HubbardSurface MeasureTheory Filter
open HubbardTexture (TorMom)
open scoped Matrix Topology

variable {d : Dim} {R κ δ : ℝ} {n s : ℕ} {ϑ : ℝ → ℝ}

def lowerProfile (d : Dim) (R : ℝ) (n s : ℕ) (ϑ : ℝ → ℝ) (κ : ℝ)
    (p : TorMom d.toNat) : ℝ := ϑ (2*κ - rescaledDispersion d R n s p)

lemma continuous_lower {b₀ b₁ : ℝ} (hϑ : IsHighEnergyCutoff ϑ b₀ b₁)
    (d : Dim) (R : ℝ) (n s : ℕ) (κ : ℝ) :
    Continuous (lowerProfile d R n s ϑ κ) :=
  hϑ.smooth.continuous.comp (continuous_const.sub (continuous_rescaledDispersion d R n s))

lemma band_domination (hδ : 0 < δ)
    (hϑ : IsHighEnergyCutoff ϑ (κ+2*δ) (κ+3*δ))
    (p : TorMom d.toNat)
    (hle : rescaledDispersion d R n s p ≤ ‖Balanced.rescaledMom d R p‖^2)
    (hge : rescaledDispersion d R n s p ≤ κ+3*δ →
      ‖Balanced.rescaledMom d R p‖^2 ≤ rescaledDispersion d R n s p + δ) :
    let shell := ballProfile d R (κ+4*δ) p - ballProfile d R (κ-4*δ) p
    stripProfile d R n s ϑ (2*κ) p ^ 2 ≤ shell ∧
      |lowerProfile d R n s ϑ κ p ^ 2 - ballProfile d R κ p| ≤ shell := by
  intro shell
  let u := rescaledDispersion d R n s p
  let t := ‖Balanced.rescaledMom d R p‖^2
  change u ≤ t at hle
  change u ≤ κ+3*δ → t ≤ u+δ at hge
  change (1 - ϑ (2*κ-u) - ϑ u)^2 ≤
      (if t < κ+4*δ then 1 else 0) - (if t < κ-4*δ then 1 else 0) ∧
    |ϑ (2*κ-u)^2 - (if t < κ then 1 else 0)| ≤
      (if t < κ+4*δ then 1 else 0) - (if t < κ-4*δ then 1 else 0)
  by_cases h : t < κ-4*δ
  · rw [hϑ.eq_one_of_ge (2*κ-u) (by linarith), hϑ.eq_zero_of_le u (by linarith),
      ite_eq_left h, ite_eq_left (by linarith : t < κ), ite_eq_left (by linarith : t < κ+4*δ)]
    norm_num
  rw [ite_eq_right h]
  by_cases h' : t < κ+4*δ
  · rw [ite_eq_left h']
    have h₁ := hϑ.nonneg (2*κ-u)
    have h₂ := hϑ.le_one (2*κ-u)
    have h₃ := hϑ.nonneg u
    have h₄ := hϑ.le_one u
    have hs : ϑ (2*κ-u) ^ 2 ≤ 1 := by nlinarith
    constructor
    · rw [sub_zero,← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
        ⟨by linarith,by linarith⟩ : |1 - ϑ (2*κ-u) - ϑ u| ≤ 1) 2).trans_eq (one_pow _)
    · split <;> rw [abs_le] <;> constructor <;> nlinarith
  · have hu : κ + 3*δ ≤ u := le_of_not_gt fun he => by linarith [hge he.le]
    rw [ite_eq_right h',ite_eq_right (by linarith : ¬t < κ),
      hϑ.eq_one_of_ge u hu, hϑ.eq_zero_of_le (2*κ-u) (by linarith)]
    norm_num

lemma thin_shell_choice (d : Dim) {κ ε : ℝ} (hk : 0 < κ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ 4*δ < κ ∧ fermiDensity d (κ + 4*δ) - fermiDensity d (κ - 4*δ) < ε := by
  have hd : ContinuousAt (fermiDensity d) κ := by
    unfold fermiDensity
    exact continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hk.ne'))
  obtain ⟨r,hr,hr'⟩ := Metric.continuousAt_iff.mp hd (ε/2) (by positivity)
  let δ := min κ r / 8
  have hp : 0 < δ := by unfold δ; positivity
  have h₁ : 4*δ < κ := by unfold δ; linarith [min_le_left κ r]
  have h₂ : 4*δ < r := by unfold δ; linarith [min_le_right κ r]
  have ha := hr' (x := κ + 4*δ) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  have hb := hr' (x := κ - 4*δ) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq,abs_lt] at ha hb
  exact ⟨δ,hp,h₁,by linarith⟩

lemma dispersion_shell (d : Dim) (hk : 0 < κ) (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (R : ℝ) (n s : ℕ), 0 < R → 1 ≤ n → 1 ≤ s →
      ((2 ^ n * s : ℕ) : ℝ) / R ≤ ε₀ →
      ∀ p : TorMom d.toNat, rescaledDispersion d R n s p ≤ κ+3*δ →
        ‖Balanced.rescaledMom d R p‖^2 ≤ rescaledDispersion d R n s p + δ := by
  have hp : 0 < κ+3*δ := by positivity
  obtain ⟨u,hu,hsub⟩ := Balanced.multiW_sublevel_subset_ball d hp
  obtain ⟨v,hv,happ⟩ := Balanced.rescaledDispersion_uniform_on_ball d
    (by positivity : 0 < 2 * Real.sqrt (κ+3*δ)) hδ
  refine ⟨min u v,lt_min hu hv,?_⟩
  intro R n s hR hn hs hε p h
  have hm := hsub R n s hR hn hs (le_min_iff.mp hε).1 p h
  have hi := (happ R n s hR hn hs (le_min_iff.mp hε).2).2 p hm.le
  unfold rescaledDispersion
  linarith [(abs_le.mp hi).1]

/-- The same annulus controls both the transition term and the final
trace-norm comparison with the sharp ball. -/
theorem thin_shell (d : Dim) (hk : 0 < κ) (hδ : 0 < δ) (hsmall : 4*δ < κ)
    (hϑ : IsHighEnergyCutoff ϑ (κ+2*δ) (κ+3*δ)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (R : ℝ) (n s : ℕ), 0 < R → 1 ≤ n → 1 ≤ s →
      ((2 ^ n * s : ℕ) : ℝ) / R ≤ ε₀ → κ+4*δ < (Real.pi*R)^2 →
      let ρ := fermiDensity d (κ+4*δ) - fermiDensity d (κ-4*δ)
      R ^ d.toNat * (∫ p, stripProfile d R n s ϑ (2*κ) p ^ 2) ≤ ρ ∧
      ∀ (A : Finset (Lattice d)) (ξ : Fin 2 → ℂ), (∑ i, ‖ξ i‖^2 = 1) →
        matTraceNorm (sea A (fun p => lowerProfile d R n s ϑ κ p ^ 2) ξ -
          latticeBall A R κ ξ) ≤ ((A.card:ℝ) / R^d.toNat) * ρ := by
  obtain ⟨ε,hε,h⟩ := dispersion_shell d hk hδ
  refine ⟨ε,hε,?_⟩
  intro R n s hR hn hs hε' hR' ρ
  let b := fun p => ballProfile d R (κ+4*δ) p - ballProfile d R (κ-4*δ) p
  have hi := ballProfile_integrable d hR (κ+4*δ)
  have hj := ballProfile_integrable d hR (κ-4*δ)
  have hb : Integrable b := hi.sub hj
  have he : R^d.toNat * (∫ p, b p) = ρ := by
    unfold b ρ
    rw [integral_sub hi hj,mul_sub,ballProfile_mass d hR (by linarith) hR',
      ballProfile_mass d hR (by linarith) (by linarith)]
  have hl (p : TorMom d.toNat) :
      rescaledDispersion d R n s p ≤ ‖Balanced.rescaledMom d R p‖^2 := by
    rw [Balanced.rescaledMom_norm_sq d hR]
    exact mul_le_mul_of_nonneg_left (Balanced.multiW_le_torMomNormSq d hn hs p) (sq_nonneg _)
  have hd := fun p => band_domination hδ hϑ p (hl p) (h R n s hR hn hs hε' p)
  have hc := continuous_lower hϑ d R n s κ
  have ha : Integrable (fun p => lowerProfile d R n s ϑ κ p ^ 2) :=
    (hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  constructor
  · have hs' : Continuous (stripProfile d R n s ϑ (2*κ)) :=
      (continuous_const.sub hc).sub (hϑ.smooth.continuous.comp (continuous_rescaledDispersion d R n s))
    refine le_trans ?_ he.le
    exact mul_le_mul_of_nonneg_left (integral_mono
      ((hs'.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      hb (fun p => (hd p).1)) (by positivity)
  · intro A ξ hξ
    have hk' := ballProfile_integrable d hR κ
    rw [← sea_ballProfile A ξ hR hk (by linarith)]
    refine (trace_sea_sub A hξ ha hk').trans ?_
    have hsub := integral_mono (ha.sub hk').abs hb (fun p => (hd p).2)
    refine (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg A.card)).trans_eq ?_
    rw [← he]
    field_simp

theorem lower_decay (d : Dim) (_hk : 0 < κ) (hδ : 0 < δ) (hsmall : 4*δ < κ)
    (hϑ : IsHighEnergyCutoff ϑ (κ+2*δ) (κ+3*δ)) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ (R : ℝ) (n s : ℕ), 0 < R → 1 ≤ n → 1 ≤ s →
      ((2 ^ n * s : ℕ) : ℝ) / R ≤ ε₀ →
      KernelDecay R C (realMultiplier d (lowerProfile d R n s ϑ κ)) := by
  have hcut := reflected_complement hϑ (by linarith : κ+3*δ < 2*κ)
  obtain ⟨C,hC,hc⟩ := lemma_4_2_part_b_general d hcut (2*d.toNat+2)
  have hp : 0 < 2*κ-(κ+2*δ) := by linarith
  obtain ⟨ε,hε,hsub⟩ := Balanced.multiW_sublevel_subset_ball d hp
  refine ⟨C,min 1 ε,hC,lt_min one_pos hε,?_⟩
  intro R n s hR hn hs hl
  have hr := (div_le_iff₀ hR).mp (le_min_iff.mp hl).1
  push_cast at hr
  rw [one_mul] at hr
  have h := hc n s R hn hs hR hr (fun p ht => by
    have hq := hsub R n s hR hn hs (le_min_iff.mp hl).2 p ht
    rw [← Balanced.rescaledMom_norm_sq d hR]
    refine (pow_le_pow_left₀ (norm_nonneg _) hq.le 2).trans_eq ?_
    rw [mul_pow,Real.sq_sqrt hp.le]
    ring)
  have he : realMultiplier d (lowerProfile d R n s ϑ κ) =
      ContinuousLinearMap.id ℂ (LatticeL2 d) -
        thetaOp d R n s (fun u => 1 - ϑ (2*κ-u)) := by
    rw [one_sub_thetaOp_eq_scalarFourierMultiplier d R n s hcut]
    simp only [sub_sub_cancel]
    rfl
  rw [he]
  exact fun x y => (h x y).1

end WeakExchange.Tails
