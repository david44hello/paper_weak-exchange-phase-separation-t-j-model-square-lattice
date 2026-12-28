-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ExpectedCount
public import HubbardCoexistence.Phys.LocalGauge
public import HubbardSurface.Sec5Localize
public import HubbardSurface.CellMeas
import Mathlib

/-! # Linear energy bounds on diagonal observables in mixed ground states -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped InnerProductSpace

section Forms
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def penalty (A : ι → ι → ℝ) (w : ι → ℝ) (c : ℝ) (i j : ι) :=
  c * A i j - if i = j then w i else 0

lemma penalty_qf (A : ι → ι → ℝ) (w : ι → ℝ) (c : ℝ) (f : ι → H) :
    qf (penalty A w c) f = c * qf A f - ∑ i, ‖f i‖ ^ 2 * w i := by
  simp only [qf, penalty, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, real_inner_self_eq_norm_sq,
    mul_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- A diagonal perturbation lets the scalar bottom principle transfer
both terms at once to a complex or vector-valued wave. -/
lemma lift_penalty (A : ι → ι → ℝ) (w : ι → ℝ) (c B : ℝ) {P : ι → Prop}
    (hne : ∃ i, P i)
    (hr : ∀ f : ι → ℝ, SuppOn P f → nsq f = 1 →
      ∑ i, ‖f i‖ ^ 2 * w i ≤ c * qf A f + B)
    (f : ι → H) (hf : SuppOn P f) (hn : nsq f = 1) :
    ∑ i, ‖f i‖ ^ 2 * w i ≤ c * qf A f + B := by
  have hlow : -B ≤ bot (penalty A w c) P := by
    refine le_bot hne fun g hg h1 => ?_
    rw [penalty_qf]
    linarith only [hr g hg h1]
  have h := bot_mul_nsq_le (penalty A w c) P hf
  rw [hn,mul_one,penalty_qf] at h
  linarith only [hlow,h]

end Forms

variable {V : Type} [Fintype V] [DecidableEq V]

lemma pure_observable {ψ : Fock (V × Fin 2)} (hp : ψ ∈ projectedSpace V)
    {g : TJConf V → ℝ} (hg : ∀ ξ, g ξ * g ξ = 1) (w : Finset V → ℝ) :
    ∑ X, holeSetProb (HubbardCoexistence.Phys.pureOp ψ) X * w X =
      ∑ ξ, ‖LocalGauge.gauged g ψ ξ‖ ^ 2 * w (holes ξ) := by
  let ρ := HubbardCoexistence.Phys.pureOp ψ
  have he (S : Conf V) : basisProb ρ S = ‖ψ S‖ ^ 2 := by
    change (⟪EuclideanSpace.single S (1 : ℂ),
      ⟪ψ, EuclideanSpace.single S (1 : ℂ)⟫_ℂ • ψ⟫_ℂ).re = _
    rw [inner_smul_right, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      map_one,one_mul,one_mul]
    change ((starRingEnd ℂ (ψ S)) * ψ S).re = _
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  calc
    _ = ∑ S : Conf V, basisProb ρ S * w (emptySites S) := by
      unfold holeSetProb
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      change (∑ X, (if emptySites S = X then basisProb ρ S else (0:ℝ)) * w X) = _
      simp
    _ = _ := by
      symm
      refine Fintype.sum_of_injective emb emb_injective _ _ (fun S hS => ?_) fun ξ => ?_
      · have hzero : ψ S = 0 := hp S fun hd => hS (exists_emb_of_noDouble hd)
        simp [he,hzero]
      · rw [Sec5.emb_emptySites,he]
        simp only [LocalGauge.gauged,norm_mul,Complex.norm_real,mul_pow,Real.norm_eq_abs,
          sq_abs,sq (g ξ),hg,one_mul]

variable {d : Dim} {L h : ℕ} [NeZero L] {J : ℝ}

/-- Transfer a bound on a real sector to arbitrary mixed ground states
with no loss in the additive constant. -/
theorem mixed_observable (hL : IsEvenTorusSize L) (hh : h ≤ torusSites d L)
    (w : Finset (Sites d L) → ℝ) (c B : ℝ)
    (hr : ∀ f : Wave d L, sector d L h f → nsq f = 1 →
      ∑ ξ, ‖f ξ‖ ^ 2 * w (holes ξ) ≤ c * qf (tjMat (stdSign _) (torusGraph d.toNat L) J) f + B)
    (ρ : State d L) (hρ : IsTJGround d L (4/J) h ρ) :
    ∑ X, holeSetProb ρ X * w X ≤ c * torusF d L (4/J) h + B := by
  let G := torusGraph d.toNat L
  have hcard : Fintype.card (Sites d L) = torusSites d L := card_site _ _
  obtain ⟨g,hg⟩ := exists_localGauge G (torus_bipartite d.toNat L hL.2)
  obtain ⟨hp,ht,hs,hground⟩ := hρ
  have he : stateExpect (tJOp G J) ρ = torusF d L (4/J) h := by
    conv_lhs => rw [← exchange_of_inverse J]
    exact hground
  obtain ⟨n,p,ψ,hp0,hp1,hψ,heq⟩ := CellMeas.density_spectral_decomp hp ht hs
  rw [← he,heq,CellMeas.stateExpect_sum_real_smul]
  simp_rw [CellMeas.holeSetProb_sum_real_smul,Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ i, p i * (c * stateExpect (tJOp G J) (HubbardCoexistence.Phys.pureOp (ψ i)) + B) := by
      refine Finset.sum_le_sum fun i _ => ?_
      obtain ⟨hn,hi⟩ := hψ i
      obtain ⟨hpi,hsi⟩ := Submodule.mem_inf.mp hi
      have hnorm : nsq (LocalGauge.gauged g (ψ i)) = 1 := by
        rw [LocalGauge.nsq_gauged hg.sq_one hpi,hn,one_pow]
      have hsec := LocalGauge.suppOn_gauged (g := g) (hcard ▸ hh) (hcard ▸ hsi)
      have hobs := lift_penalty (tjMat (stdSign _) G J) (fun ξ => w (holes ξ)) c B
        (Compare.exists_holes (hcard ▸ hh)) hr _ hsec hnorm
      simp only [mul_assoc, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hp0 i)
      rw [pure_observable hpi hg.sq_one,CellMeas.stateExpect_pureOp]
      exact hobs.trans (le_of_eq (by rw [← LocalGauge.expect_tJOp hg.toIsVacancyGauge J hpi]; rfl))
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hp1,one_mul]
      rw [Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end WeakExchange
