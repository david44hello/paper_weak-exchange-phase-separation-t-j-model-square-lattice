-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointHotCutGauge
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.JointHotCut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open JointState HotCubes
open HubbardDoping (holeVec mkConf)
open HubbardDoping.Body (ampl)
open HubbardDoping.Spin (Label)

section
variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E]

/-- Moving the recorded vacancies past the exterior holes contributes a parity sign. -/
def twist (p : ℝ) (n : ℕ) (u : Fock E) : Fock E :=
  WithLp.toLp 2 fun Y => ((p * parity n Y.card : ℝ) : ℂ) * u Y

def cut (p : Finset B → ℝ) (σ : Fin 2) (θ : B → ℝ)
    (u : TJConf B → Fock E) (A : Finset B) (a : TJConf B) : Fock E :=
  if ValidRemoval σ A a then
    (remSign (stdSign B) A a * remWeight θ A a) •
      twist (p A) A.card (u (unfillHoles A a))
  else 0

end

local instance instDecidableEqSitesFock {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L] {I J : Region d L}
    {τ R : ℝ} {P : Finset (Region d L)} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ]

def auxSign (I : Region d L) (A : Finset ↥I) :=
  phase (stdSign _) (regionGlueSign I) (record I A)

lemma auxSign_sq (I : Region d L) (A : Finset ↥I) :
    auxSign I A * auxSign I A = 1 := phase_sq ..

lemma slice_remove (σ : Fin 2) {θ : Sites d L → ℝ} (hθ : ∀ z, z ∉ I → θ z = 0)
    (f : TJConf (Sites d L) → EuclideanSpace ℂ κ) (i : κ)
    (A : Finset ↥I) (a : TJConf ↥I) (b : TJConf ↥Iᶜ) :
    partialSliceWave I (removeHolesEuclidean (stdSign _) σ θ f) (record I A,i) a b =
    if ValidRemoval σ A a then
      ((remSign (stdSign ↥I) A a * remWeight (fun z : ↥I => θ z.val) A a *
        (auxSign I A * parity A.card (holes b).card) : ℝ) : ℂ) *
      partialSliceWave I f i (unfillHoles A a) b
    else 0 := by
  change (regionGauge I (splice I a b) : ℂ) *
    (removeHoles (stdSign _) σ θ f (splice I a b) (record I A) i) = _
  simp only [removeHoles,WithLp.ofLp_toLp,valid_join]
  split
  · next hv =>
      have hg := gauge_removal (stdSign _) (regionGlueSign I) ((valid_join I A σ a b).mpr hv)
      rw [sign_join,restore_join] at hg
      change regionGauge I (splice I a b) * _ = auxSign I A * _ *
        regionGauge I (splice I (unfillHoles A a) b) at hg
      rw [restore_join,weight_join I A a b hθ, PiLp.smul_apply,Complex.real_smul]
      change _ = _ * ((regionGauge I (splice I (unfillHoles A a) b) : ℂ) *
          f (splice I (unfillHoles A a) b) i)
      push_cast
      have hc := congrArg Complex.ofReal hg
      push_cast at hc
      linear_combination (remWeight (fun z : ↥I => θ z.val) A a : ℂ) *
        (f (splice I (unfillHoles A a) b) i) * hc
  · simp

theorem fock_remove (σ : Fin 2) {θ : Sites d L → ℝ} (hθ : ∀ z, z ∉ I → θ z = 0)
    (c : ↥Iᶜ → ι) (ω : ι → Label ↥Iᶜ) (f : TJConf (Sites d L) → EuclideanSpace ℂ κ)
    (i : κ) (A : Finset ↥I) :
    partialLabelFock I c ω (removeHolesEuclidean (stdSign _) σ θ f) (record I A,i) =
      cut (auxSign I) σ (fun z : ↥I => θ z.val) (partialLabelFock I c ω f i) A := by
  funext a
  ext Y
  by_cases h : ValidRemoval σ A a
  · simp only [partialLabelFock,cut,ite_eq_left h,twist,WithLp.ofLp_toLp,
      PiLp.smul_apply,Complex.real_smul,ampl,Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [HubbardDoping.holeVec_eq,slice_remove σ hθ,ite_eq_left h,HubbardDoping.holes_mkConf]
    split <;> push_cast <;> ring
  · simp only [partialLabelFock,cut,ite_eq_right h,WithLp.ofLp_toLp,ampl,PiLp.zero_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [HubbardDoping.holeVec_eq,slice_remove σ hθ,h]

lemma fock_zero (σ : Fin 2) {θ : Sites d L → ℝ} (hθ : ∀ z, z ∉ I → θ z = 0)
    (c : ↥Iᶜ → ι) (ω : ι → Label ↥Iᶜ) (f : TJConf (Sites d L) → EuclideanSpace ℂ κ)
    (i : κ) {U : Region d L} (hU : ¬ U ⊆ I) :
    partialLabelFock I c ω (removeHolesEuclidean (stdSign _) σ θ f) (U,i) = 0 := by
  have hz (a : TJConf ↥I) (b : TJConf ↥Iᶜ) :
      partialSliceWave I (removeHolesEuclidean (stdSign _) σ θ f) (U,i) a b = 0 := by
    change (regionGauge I (splice I a b) : ℂ) *
      (removeHoles (stdSign _) σ θ f (splice I a b) U i) = 0
    rw [removeHoles_apply_eq_zero_of_not_subset
      (fun z hz => by rw [hθ z hz,Real.sin_zero]) f _ hU]
    simp
  funext a
  ext Y
  simp [partialLabelFock,ampl,HubbardDoping.holeVec_eq,hz]

def insideAngle (I : Region d L) (R : ℝ) (S : Region d L) (z : ↥I) : ℝ :=
  thetaS d R S I z.val

/-- Sum over exactly the auxiliary coordinates of the modified Side at fixed readings. -/
theorem sum_removed (s : Side I τ P ι κ) (R : ℝ) (S : Region d L) (σ : Fin 2)
    (ω : ReadSpace I τ P ι) (F : (TJConf ↥I → Fock ↥Iᶜ) → ℝ) (hF : F 0 = 0) :
    ∑ j, F ((removed s R S σ).f ω j) =
    ∑ i, ∑ A, F (cut (auxSign I) σ (insideAngle I R S) (s.f ω i) A) := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hθ : ∀ z, z ∉ I → thetaS d R S I z = 0 := fun z hz => ite_eq_right hz
  have hinj : Function.Injective (record I) := fun A B h =>
    ((Tensor.joinS_inj (regionEquiv I)).mp h).1
  unfold Side.f readFock
  simp only [read_removed]
  symm
  refine Fintype.sum_of_injective (record I) hinj _ _ (fun U hU => ?_) (fun A => ?_)
  · have hsub : ¬ U ⊆ I := by
      intro hu
      obtain ⟨A,B,rfl⟩ := Tensor.exists_joinS (regionEquiv I) U
      have he : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun b hb =>
        Finset.mem_compl.mp b.property (hu ((Tensor.inr_mem_joinS _).mpr hb))
      subst B
      exact hU ⟨A,rfl⟩
    rw [fock_zero σ hθ _ _ _ _ hsub,hF]
  · rw [fock_remove σ hθ]
    rfl

end WeakExchange.JointHotCut
