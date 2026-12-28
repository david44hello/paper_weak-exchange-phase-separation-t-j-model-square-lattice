-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointCovariance
public import WeakExchange.LocalReading
import Mathlib

/-! # Complex fermionic marginals under exterior exchange measurements -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

open HubbardCoexistence.Phys.Measurement
open Reading

section General
variable {V κ : Type} [Fintype V] [DecidableEq V] [Fintype κ]

def splice (Y : Finset V) (x : TJConf ↥Y) (z : TJConf ↥Yᶜ) : TJConf V :=
  Tensor.joinT (regionEquiv Y) x z

lemma sum_splice (Y : Finset V) {C : Type*} [AddCommMonoid C] (f : TJConf V → C) :
    ∑ η, f η = ∑ x, ∑ z, f (splice Y x z) := by
  have hb : Function.Bijective (fun p : TJConf ↥Y × TJConf ↥Yᶜ => splice Y p.1 p.2) := by
    constructor
    · intro p q h
      exact Prod.ext ((Tensor.joinT_inj _).mp h).1 ((Tensor.joinT_inj _).mp h).2
    · intro η
      obtain ⟨x,z,h⟩ := Tensor.exists_joinT (regionEquiv Y) η
      exact ⟨(x,z),h⟩
  rw [← (Equiv.ofBijective _ hb).sum_comp f,Fintype.sum_prod_type]
  rfl

/-- The matrix unit carrying one chosen interior configuration to another,
with exterior configuration unchanged and both fermionic signs included. -/
def insideUnit (Y : Finset V) (x y : TJConf ↥Y) : Amp V →L[ℂ] Amp V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun φ => WithLp.toLp 2 fun η =>
        if restrConf Y η = y then
          let ζ := splice Y x (restrConf Yᶜ η)
          ((regionGauge Y ζ * regionGauge Y η : ℝ):ℂ) * φ ζ
        else 0
      map_add' := fun φ ψ => by
        ext η
        by_cases h : restrConf Y η = y <;> simp [h,mul_add]
      map_smul' := fun c φ => by
        ext η
        by_cases h : restrConf Y η = y <;> simp [h,mul_left_comm] }

lemma insideUnit_apply (Y : Finset V) (x y a : TJConf ↥Y) (φ : Amp V) (z : TJConf ↥Yᶜ) :
    insideUnit Y x y φ (splice Y a z) =
      if a = y then
        ((regionGauge Y (splice Y x z) * regionGauge Y (splice Y a z) : ℝ):ℂ) *
          φ (splice Y x z) else 0 := by
  have he : restrConf Yᶜ (splice Y a z) = z :=
    funext fun i => Tensor.joinT_inr (regionEquiv Y) a z i
  change (if restrConf Y (splice Y a z) = y then _ else (0:ℂ)) = _
  rw [show restrConf Y (splice Y a z) = a from restr_join Y a z,he]

theorem insideUnit_comm (Y : Finset V) (x y : TJConf ↥Y)
    (u : V) (hu : u ∈ Yᶜ) (v : V) (hv : v ∈ Yᶜ) :
    Commute (insideUnit Y x y) (sing u v) := by
  let i : ↥Yᶜ := ⟨u,hu⟩
  let j : ↥Yᶜ := ⟨v,hv⟩
  rw [commute_iff_eq]
  ext φ η
  obtain ⟨a,z,rfl⟩ := Tensor.exists_joinT (regionEquiv Y) η
  change insideUnit Y x y (sing u v φ) (splice Y a z) =
    sing u v (insideUnit Y x y φ) (splice Y a z)
  have h₁ (a : TJConf ↥Y) : splice Y a z u = z i := Tensor.joinT_inr (regionEquiv Y) _ _ i
  have h₂ (a : TJConf ↥Y) : splice Y a z v = z j := Tensor.joinT_inr (regionEquiv Y) _ _ j
  have hs (a : TJConf ↥Y) : swapAt u v (splice Y a z) = splice Y a (swapAt i j z) :=
    Tensor.swapAt_right (regionEquiv Y) i j _ _
  simp only [insideUnit_apply,sing_apply,h₁,h₂,hs]
  by_cases ha : a = y
  · by_cases h : z i ≠ none ∧ z j ≠ none
    · have hg (b : TJConf ↥Y) :
          regionGauge Y (splice Y b (swapAt i j z)) = regionGauge Y (splice Y b z) := by
        apply regionGauge_holes
        rw [← hs]
        exact Crossover.holes_swapAt (by rw [h₁]; exact h.1) (by rw [h₂]; exact h.2)
      simp only [ite_eq_left ha,ite_eq_left h,hg]
      ring
    · simp [ha,h]
  · simp [ha]

def coordAmp (f : TJConf V → EuclideanSpace ℂ κ) (i : κ) : Amp V :=
  WithLp.toLp 2 fun η => f η i

lemma reduced_insideUnit (Y : Finset V) (x y : TJConf ↥Y)
    (f : TJConf V → EuclideanSpace ℂ κ) :
    complexReduced Y f x y = ∑ i, ⟪insideUnit Y x y (coordAmp f i),coordAmp f i⟫_ℂ := by
  have he (i : κ) : ⟪insideUnit Y x y (coordAmp f i),coordAmp f i⟫_ℂ =
      ∑ z, ((regionGauge Y (splice Y x z) * regionGauge Y (splice Y y z) : ℝ):ℂ) *
        ⟪f (splice Y x z) i, f (splice Y y z) i⟫_ℂ := by
    rw [PiLp.inner_apply,sum_splice Y,Finset.sum_eq_single y]
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [insideUnit_apply,ite_eq_left rfl]
      simp only [coordAmp, WithLp.ofLp_toLp, RCLike.inner_apply,map_mul,Complex.conj_ofReal]
      ring
    · intro a _ ha
      simp [insideUnit_apply,ha]
    · intro h
      exact (h (Finset.mem_univ y)).elim
  simp_rw [he]
  rw [Finset.sum_comm]
  unfold complexReduced
  simp only [PiLp.inner_apply,Finset.mul_sum,splice]

end General
local instance instDecidableEqSitesExterior {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {κ : Type} [Fintype κ] {τ : ℝ} {P : Finset (Region d L)}

lemma coordAmp_readWave (f : TJConf (Sites d L) → EuclideanSpace ℂ κ)
    (s : ReadOutcome d L τ P) (i : κ) :
    coordAmp (readWave d τ P s f) i = LocalReading.smoothOp τ P s (coordAmp f i) := by
  ext η
  rw [LocalReading.smoothOp_apply]
  simp only [coordAmp, readWave,realMatAct,WithLp.ofLp_toLp,WithLp.ofLp_sum,
    WithLp.ofLp_smul,Finset.sum_apply,Pi.smul_apply]

/-- Exterior spectral readings summed over all outcomes preserve the
entire interior marginal, including complex off-diagonal entries. -/
theorem sum_readWave_complexReduced (Y : Region d L) (hτ : 0 < τ)
    (hP : (P : Set (Region d L)).PairwiseDisjoint id) (hY : ∀ D ∈ P, D ⊆ Yᶜ)
    (f : TJConf (Sites d L) → EuclideanSpace ℂ κ) (x y : TJConf ↥Y) :
    (∑ s : ReadOutcome d L τ P, complexReduced Y (readWave d τ P s f) x y) =
      complexReduced Y f x y := by
  simp_rw [reduced_insideUnit,coordAmp_readWave]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    (LocalReading.smooth hτ hP hY).preserves (insideUnit Y x y) (insideUnit_comm Y x y)
      (coordAmp f i)

end WeakExchange.JointState
