-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.TruncatedPatch
public import WeakExchange.TruncatedPair
import Mathlib

/-! # Weighted differences of unit vectors in the sea energy -/

@[expose] public section
noncomputable section
namespace WeakExchange.TruncatedPair
open HubbardCoexistence HubbardFerro HubbardSurface
open scoped BigOperators

variable {ι : Type*} {d : Dim} {L : ℕ} [NeZero L]

/-- Moving the scalar weight inside the difference gives a scalar
Dirichlet form in every component. -/
lemma weighted_difference (K : Finset ι) (u v : ι → ℝ) (a b : ℝ)
    (hu : ∑ k ∈ K, (u k)^2 = 1) (hv : ∑ k ∈ K, (v k)^2 = 1) :
    let D := ∑ k ∈ K, (v k - u k)^2
    let E := ∑ k ∈ K, (b * v k - a * u k)^2
    (a^2+b^2)*D ≤ 2*E + 2*(b-a)^2 ∧
      2*E ≤ (a^2+b^2)*D + 2*(b-a)^2 := by
  intro D E
  have hd : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht : D ≤ 4 := by
    calc
      D ≤ ∑ k ∈ K, (2*(v k)^2 + 2*(u k)^2) :=
        Finset.sum_le_sum fun k _ => by linarith only [sq_nonneg (v k + u k)]
      _ = 4 := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hv,hu]; norm_num
  have he : E = (b-a)^2 + a*b*D := by
    calc
      E = ∑ k ∈ K, ((b^2-a*b)*(v k)^2 + (a^2-a*b)*(u k)^2 + a*b*(v k-u k)^2) :=
        Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        unfold D
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
          ← Finset.mul_sum,← Finset.mul_sum,hv,hu]
        ring
  constructor
  · linarith only [he,mul_le_mul_of_nonneg_left ht (sq_nonneg (b-a))]
  · linarith only [he,mul_nonneg (sq_nonneg (b-a)) hd]

def seaStep (K : Finset ι) (ψ : Sites d L → ℝ) (ξ : Sites d L → Spinor)
    (θ : ι → Sites d L → ℝ) (x y : Sites d L) :=
  (ψ y - ψ x)^2 +
    (1/6:ℝ)*(ψ x^2+ψ y^2)*(∑ b : Fin 3, (blochVec (ξ y) b - blochVec (ξ x) b)^2) +
    (1/2:ℝ)*(ψ x^2+ψ y^2)*(∑ k ∈ K, (θ k y - θ k x)^2)

def stepSquare (f : Sites d L → ℝ) (x y : Sites d L) := (f y - f x)^2

def seaComponents (K : Finset ι) (ψ : Sites d L → ℝ) (ξ : Sites d L → Spinor)
    (θ : ι → Sites d L → ℝ) (x y : Sites d L) :=
  stepSquare ψ x y +
    (∑ b : Fin 3, stepSquare (fun z => ψ z * blochVec (ξ z) b) x y) +
    ∑ k ∈ K, stepSquare (fun z => ψ z * θ k z) x y

omit [NeZero L] in
theorem compare_sea (K : Finset ι) (ψ : Sites d L → ℝ) (ξ : Sites d L → Spinor)
    (θ : ι → Sites d L → ℝ) (hξ : ∀ z, ∑ i, ‖ξ z i‖^2 = 1)
    (hθ : ∀ z, ∑ k ∈ K, (θ k z)^2 = 1) (x y : Sites d L) :
    seaStep K ψ ξ θ x y ≤ 3 * seaComponents K ψ ξ θ x y ∧
      seaComponents K ψ ξ θ x y ≤ 3 * seaStep K ψ ξ θ x y := by
  have hv (z) : ∑ b, (blochVec (ξ z) b)^2 = 1 :=
    sum_blochVec_sq_of_unit (hξ z)
  obtain ⟨hs,hs'⟩ := weighted_difference Finset.univ _ _ (ψ x) (ψ y) (hv x) (hv y)
  obtain ⟨hp,hp'⟩ := weighted_difference K (fun k => θ k x) (fun k => θ k y)
    (ψ x) (ψ y) (hθ x) (hθ y)
  have hn (x y : Sites d L) : 0 ≤ (ψ x^2+ψ y^2)*(∑ k ∈ K, (θ k y - θ k x)^2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have he := Finset.sum_nonneg (s := Finset.univ) (fun b _ =>
    sq_nonneg (ψ y * blochVec (ξ y) b - ψ x * blochVec (ξ x) b))
  have hf := Finset.sum_nonneg (s := K) (fun k _ =>
    sq_nonneg (ψ y * θ k y - ψ x * θ k x))
  unfold seaStep seaComponents stepSquare
  constructor
  · linarith only [hs,hp,he,hf,sq_nonneg (ψ y - ψ x)]
  · linarith only [hs',hp',hn x y]

end WeakExchange.TruncatedPair
