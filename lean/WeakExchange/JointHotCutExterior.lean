-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointHotCutTrace
public import WeakExchange.JointReadFactor
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.JointHotCut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open JointState HotCubes
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesExterior {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L] {I J : Region d L}
    {τ R : ℝ} {P : Finset (Region d L)} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ]

variable (s : Side I τ P ι κ) (R : ℝ) (S : Region d L) (σ : Fin 2) (ω : ReadSpace I τ P ι)

/-- Every exterior quadratic observable invariant under the parity sign has
the same value before and after interior removal, separately at each label. -/
lemma exterior_trace (F : Fock ↥Iᶜ → ℝ) (hz : F 0 = 0)
    (ht : ∀ (r : ℝ), r*r = 1 → ∀ (n : ℕ) (c : ℝ) (v : Fock ↥Iᶜ),
      F (c • twist r n v) = c^2 * F v) :
    (∑ a, ∑ i, F ((removed s R S σ).f ω i a)) = ∑ a, ∑ i, F (s.f ω i a) := by
  rw [Finset.sum_comm, sum_removed s R S σ ω (fun u => ∑ a, F (u a)) (by simp [hz]),
    Finset.sum_comm (s := (Finset.univ : Finset (TJConf ↥I))) (t := (Finset.univ : Finset κ))]
  exact Finset.sum_congr rfl fun i _ => trace_cut (auxSign_sq I) σ _ _ F hz ht

theorem mass_eq : (removed s R S σ).mass ω = s.mass ω := by
  refine exterior_trace s R S σ ω (fun u => ‖u‖^2) (by simp) fun r hr n c v => ?_
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,twist_norm hr]

theorem correlation_eq (y z : ↥Iᶜ) :
    (∑ a, ∑ i, ⟪annihilate y ((removed s R S σ).f ω i a),
      annihilate z ((removed s R S σ).f ω i a)⟫_ℂ) =
    ∑ a, ∑ i, ⟪annihilate y (s.f ω i a),annihilate z (s.f ω i a)⟫_ℂ := by
  apply Complex.ext
  · simp only [Complex.re_sum]
    refine exterior_trace s R S σ ω
      (fun v => (⟪annihilate y v,annihilate z v⟫_ℂ).re) (by simp) fun r hr n c v => ?_
    rw [exterior_inner hr,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
  · simp only [Complex.im_sum]
    refine exterior_trace s R S σ ω
      (fun v => (⟪annihilate y v,annihilate z v⟫_ℂ).im) (by simp) fun r hr n c v => ?_
    rw [exterior_inner hr,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero]

lemma gamma_eq : ((removed s R S σ).pair ω).Γ = (s.pair ω).Γ := by
  by_cases hm : s.mass ω = 0
  · simp only [Side.pair,pauliPair_Γ,normHoleGamma,Side.weight_embedded,mass_eq,hm,
      ite_true]
  ext ⟨x,a⟩ ⟨y,b⟩
  apply mul_left_cancel₀ (show (s.mass ω:ℂ) ≠ 0 by exact_mod_cast hm)
  conv_lhs => lhs; rw [← mass_eq s R S σ ω]
  by_cases h : x ∈ Iᶜ ∧ y ∈ Iᶜ
  · rw [(removed s R S σ).mass_pair ω ⟨x,h.1⟩ ⟨y,h.2⟩ a b,
        s.mass_pair ω ⟨x,h.1⟩ ⟨y,h.2⟩ a b,correlation_eq]
    rfl
  · rw [(removed s R S σ).mass_off ω _ _ h,s.mass_off ω _ _ h]

/-- The same normalized exterior pair, even on null outcomes. -/
theorem pair_eq : (removed s R S σ).pair ω = s.pair ω := by
  have h := gamma_eq s R S σ ω
  simp only [Side.pair,pauliPair_Γ] at h
  have hs (A B : Kernel d L) (ha : A.PosSemidef) (hb : B.PosSemidef) (e : A = B) :
      Classical.choose (posSemidef_exists_herm_sqrt' ha) =
        Classical.choose (posSemidef_exists_herm_sqrt' hb) := by subst B; rfl
  have hf : ((removed s R S σ).pair ω).F = (s.pair ω).F :=
    hs _ _ (normHoleGamma_posSemidef _ _ _ _) (normHoleGamma_posSemidef _ _ _ _) h
  generalize he : (removed s R S σ).pair ω = X
  generalize he' : s.pair ω = Y
  have ho : X.Ω = Y.Ω := by rw [← he,← he']; rfl
  have hc : X.χ = Y.χ := by rw [← he,← he']; rfl
  rw [he,he'] at hf
  cases X; cases Y
  exact Pair.mk.injEq .. |>.mpr ⟨ho,hc,hf⟩

end WeakExchange.JointHotCut
