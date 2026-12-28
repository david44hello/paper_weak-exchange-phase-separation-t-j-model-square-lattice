-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointBands
public import WeakExchange.CellDirections
import Mathlib

/-! # The normalized exterior density of each measured Fock vector -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

open MeasureTheory Whitney Reading
local instance instDecidableEqSitesJPair {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

/-- Inclusion of exterior orbitals into all sites. Its exterior power
takes care of the change of ordering of the fermion orbitals. -/
def embedSites (E : Region d L) : Matrix (Sites d L) ↥E ℂ :=
  Matrix.of fun x i => if i.val = x then 1 else 0

omit [NeZero L] in
lemma embedSites_row {E : Region d L} (x i : ↥E) :
    embedSites E x.val i = if i = x then 1 else 0 := by
  simp only [embedSites, Matrix.of_apply, Subtype.val_inj]

lemma embedSites_isometry (E : Region d L) : (embedSites E)ᴴ * embedSites E = 1 := by
  ext i j
  simp [Matrix.mul_apply,embedSites,Matrix.one_apply,eq_comm]

lemma exterior_correlation {E : Region d L} (f : Fock ↥E) (i j : ↥E) :
    (∑ Y, amp (stdSign (Sites d L)).sgn (fun X => secondQuant (embedSites E) f X) Y i.val *
      conj (amp (stdSign (Sites d L)).sgn (fun X => secondQuant (embedSites E) f X) Y j.val)) =
      ⟪annihilate j f,annihilate i f⟫_ℂ := by
  have he := embedSites_isometry E
  have h := secondQuant_inner he (annihilate j f) (annihilate i f)
  rw [← annihilate_secondQuant_of_row_delta he (embedSites_row j),
    ← annihilate_secondQuant_of_row_delta he (embedSites_row i)] at h
  rw [← h,PiLp.inner_apply]
  exact Finset.sum_congr rfl fun Y _ => by
    simp only [RCLike.inner_apply,annihilate_apply_eq_amp]

namespace Side
variable (s : Side W τ P ι κ)



def χ (ω : ReadSpace W τ P ι) (x : Sites d L) : Spinor :=
  star (labelSpinor Wᶜ s.cell ω.2 x)

omit [Fintype ι] [DecidableEq ι] in
lemma χ_unit (ω : ReadSpace W τ P ι) (x : Sites d L) : ∑ i, ‖s.χ ω x i‖^2 = 1 :=
  star_spinor_unit (labelSpinor_unit Wᶜ s.cell ω.2 x)

def embedded (ω : ReadSpace W τ P ι) (t : TJConf ↥W × κ) (X : Finset (Sites d L)) : ℂ :=
  secondQuant (embedSites Wᶜ) (s.f ω t.2 t.1) X

lemma weight_embedded (ω : ReadSpace W τ P ι) : holeWeight (s.embedded ω) = s.mass ω := by
  unfold mass nsqSide embedded holeWeight
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← secondQuant_norm (embedSites_isometry Wᶜ) (s.f ω i a),PiLp.norm_sq_eq_of_L2]

def pair (ω : ReadSpace W τ P ι) : Pair d L :=
  pauliPair (stdSign _) Wᶜ (s.χ ω) (s.χ_unit ω) (s.embedded ω)

omit [Fintype ι] [DecidableEq ι] in
lemma mχ (x : Sites d L) (i : Fin 2) : Measurable fun ω => s.χ ω x i :=
  Complex.continuous_conj.measurable.comp
    ((measurable_pi_apply i).comp ((measurable_labelSpinor Wᶜ s.cell x).comp measurable_snd))

lemma mEmbedded (t : TJConf ↥W × κ) (X : Finset (Sites d L)) :
    Measurable fun ω => s.embedded ω t X :=
  measurable_secondQuant (V := fun _ => embedSites Wᶜ) (fun _ _ => measurable_const)
    (readFock_measurable W s.cell s.wave t.2 t.1) X

lemma mPair : MeasurablePairFamily s.pair (fun _ => Wᶜ) where
  measurable_χ := s.mχ
  measurable_Γ := measurable_pauliPair_Γ (stdSign _) Wᶜ s.χ_unit s.mχ s.mEmbedded
  measurable_mem_Ω := by
    intro x
    by_cases h : x ∈ Wᶜ <;> simp [h]

theorem mass_pair (ω : ReadSpace W τ P ι) (i j : ↥Wᶜ) (a b : Fin 2) :
    (s.mass ω : ℂ) * (s.pair ω).Γ (i.val,a) (j.val,b) =
      (∑ ζ, ∑ k, ⟪annihilate j (s.f ω k ζ),annihilate i (s.f ω k ζ)⟫_ℂ) *
        (s.χ ω i.val a * conj (s.χ ω j.val b)) := by
  have he := congrArg (fun A : Kernel d L => A (i.val,a) (j.val,b))
    (holeWeight_smul_pauliPair_Γ (stdSign _) Wᶜ (s.χ ω) (s.χ_unit ω) (s.embedded ω))
  simp only [weight_embedded,Matrix.smul_apply, smul_eq_mul,unnormHoleGamma,Matrix.of_apply,
    ite_eq_left (And.intro i.property j.property),Fintype.sum_prod_type] at he
  refine he.trans (congrArg (· * _) ?_)
  exact Finset.sum_congr rfl fun ζ _ => Finset.sum_congr rfl fun k _ =>
    exterior_correlation (s.f ω k ζ) i j

end Side
end WeakExchange.JointState
