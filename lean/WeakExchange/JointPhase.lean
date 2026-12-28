-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointState
import Mathlib

/-! # Full complex fermionic reduced states by varying a local phase -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

open MeasureTheory

section LocalPhase
variable {V κ κ' : Type} [Fintype V] [DecidableEq V] [Fintype κ] [Fintype κ']

/-- The complex Gram matrix on the retained configurations after the
fermionic change of order, with the first entry conjugated. -/
def complexReduced (Y : Finset V) (f : TJConf V → EuclideanSpace ℂ κ)
    (x y : TJConf ↥Y) : ℂ :=
  ∑ z : TJConf ↥Yᶜ,
    ((regionGauge Y (Tensor.joinT (regionEquiv Y) x z) *
      regionGauge Y (Tensor.joinT (regionEquiv Y) y z) : ℝ) : ℂ) *
      ⟪f (Tensor.joinT (regionEquiv Y) x z), f (Tensor.joinT (regionEquiv Y) y z)⟫_ℂ

def turn (Y : Finset V) (t : TJConf ↥Y → ℂ)
    (f : TJConf V → EuclideanSpace ℂ κ) (η : TJConf V) : EuclideanSpace ℂ κ :=
  t (restrConf Y η) • f η

lemma restr_join (Y : Finset V) (x : TJConf ↥Y) (z : TJConf ↥Yᶜ) :
    restrConf Y (Tensor.joinT (regionEquiv Y) x z) = x :=
  funext fun a => Tensor.joinT_inl (regionEquiv Y) x z a

lemma turn_nsq (Y : Finset V) (t : TJConf ↥Y → ℂ) (ht : ∀ z, ‖t z‖ = 1)
    (f : TJConf V → EuclideanSpace ℂ κ) : nsq (turn Y t f) = nsq f := by
  simp only [nsq,turn,norm_smul,ht,one_mul]

lemma reducedDensity_turn (Y : Finset V) (t : TJConf ↥Y → ℂ)
    (f : TJConf V → EuclideanSpace ℂ κ) (x y : TJConf ↥Y) :
    reducedDensity Y (turn Y t f) x y =
      (conj (t x) * t y * complexReduced Y f x y).re := by
  simp only [reducedDensity,complexReduced,turn,restr_join,euclid_inner_real_eq_re,
    inner_smul_left,inner_smul_right,Finset.mul_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hmul (r : ℝ) (a : ℂ) : r * a.re = ((r:ℂ) * a).re := by simp
  rw [hmul]
  exact congrArg Complex.re (by ring)

lemma complexReduced_diag_im (Y : Finset V) (f : TJConf V → EuclideanSpace ℂ κ)
    (x : TJConf ↥Y) : (complexReduced Y f x x).im = 0 := by
  simp only [complexReduced,Complex.im_sum,inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_im, Finset.sum_const_zero]

/-- The imaginary part of a nondiagonal entry appears as the real part
after multiplying the first configuration by i. -/
theorem complexReduced_of_turn (Y : Finset V)
    {f : TJConf V → EuclideanSpace ℂ κ} {g : TJConf V → EuclideanSpace ℂ κ'}
    (he : ∀ t : TJConf ↥Y → ℂ, (∀ z, ‖t z‖ = 1) →
      SameReducedState Y (turn Y t f) (turn Y t g)) :
    complexReduced Y f = complexReduced Y g := by
  classical
  funext x y
  have h (t : TJConf ↥Y → ℂ) (ht : ∀ z, ‖t z‖ = 1) :
      (conj (t x) * t y * complexReduced Y f x y).re =
      (conj (t x) * t y * complexReduced Y g x y).re := by
    rw [← reducedDensity_turn,← reducedDensity_turn]
    exact congrFun (congrFun (he t ht) x) y
  apply Complex.ext
  · simpa using h (fun _ => 1) (by simp)
  by_cases hy : y = x
  · subst y
    rw [complexReduced_diag_im,complexReduced_diag_im]
  · have hi := h (fun z => if z = x then Complex.I else 1) (by
      intro z
      split <;> simp)
    simpa [hy] using hi

end LocalPhase

local instance instDecidableEqSitesPhase {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]

theorem Resolves.turn_reduced {Ω : Type*} [MeasurableSpace Ω] {κ κ' : Type}
    [Fintype κ] [Fintype κ'] {μ : Measure Ω}
    {F : Ω → TJConf (Sites d L) → EuclideanSpace ℂ κ}
    {Ξ : TJConf (Sites d L) → EuclideanSpace ℂ κ'}
    (h : Resolves μ F Ξ) (Y : Region d L) (t : TJConf ↥Y → ℂ) (x y : TJConf ↥Y) :
    reducedDensity Y (turn Y t Ξ) x y = ∫ ω, reducedDensity Y (turn Y t (F ω)) x y ∂μ := by
  have hi := h.2.2.2.2.1
  have hh := h.2.2.2.2.2
  let G := fun ω => turn Y t (F ω)
  have hi' (η η') : Integrable (fun ω => ⟪G ω η,G ω η'⟫_ℂ) μ := by
    simp only [G,turn,inner_smul_left,inner_smul_right]
    exact ((hi η η').const_mul _).const_mul _
  have hp (η η') : ⟪turn Y t Ξ η,turn Y t Ξ η'⟫_ℂ =
      ⟪purifyFamily μ G hi' η,purifyFamily μ G hi' η'⟫_ℂ := by
    rw [purifyFamily_inner_complex]
    simp only [G,turn,inner_smul_left,inner_smul_right,hh,integral_const_mul]
  refine Eq.trans ?_ (purifyFamily_reducedDensity μ Y G hi' x y)
  simp only [reducedDensity,euclid_inner_real_eq_re,hp]

end WeakExchange.JointState
