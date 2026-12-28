-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.BallComparison
import Mathlib

/-! # Enlarging an observation cell by a fixed number of rescaled layers -/

@[expose] public section
noncomputable section
namespace WeakExchange.Tails
open HubbardCoexistence HubbardFerro HubbardFerro.Holes HubbardSurface
open scoped Matrix ComplexOrder

variable {d : Dim} {R w : ℝ} {A B Ω : Finset (Lattice d)} {k : Lattice d}

def latBox (k : Lattice d) (t : ℝ) := (shifts d t).image (fun y => k+y)

lemma mem_latBox {x : Lattice d} {t : ℝ} (ht : 0 ≤ t) : x ∈ latBox k t ↔ closeTo t x k := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    intro i
    simpa using (mem_shifts_iff ht).mp hy i
  · intro h
    exact Finset.mem_image.mpr ⟨x-k,(mem_shifts_iff ht).mpr h,by abel⟩

def boxVolume (d : Dim) (w : ℝ) := (2*w+1)^d.toNat

lemma boxVolume_nonneg (d : Dim) (hw : 0 ≤ w) : 0 ≤ boxVolume d w := by
  unfold boxVolume
  positivity

lemma box_card (hR : 1 ≤ R) (hw : 0 ≤ w) (ha : ∀ x ∈ A, closeTo (w*R) x k) :
    (A.card:ℝ) / R^d.toNat ≤ boxVolume d w := by
  have hr : 0 < R := by linarith
  have hs : A ⊆ latBox k (w*R) := fun x hx => (mem_latBox (by positivity)).mpr (ha x hx)
  have hc : (A.card:ℝ) ≤ ((shifts d (w*R)).card:ℝ) :=
    Nat.cast_le.mpr ((Finset.card_le_card hs).trans Finset.card_image_le)
  rw [div_le_iff₀ (by positivity)]
  refine hc.trans ?_
  rw [shifts,Fintype.card_piFinset_const,Int.card_Icc]
  have he : ((⌊w*R⌋₊ : ℤ) + 1 - -(⌊w*R⌋₊ : ℤ)).toNat = 2 * ⌊w*R⌋₊ + 1 := by omega
  rw [he,boxVolume,← mul_pow]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le (by positivity : 0 ≤ w*R)]) _

lemma collar_box (hR : 0 < R) (hw : 0 ≤ w) (N : ℕ) (ha : ∀ x ∈ A, closeTo (w*R) x k) :
    let B := latBox k ((w+N)*R)
    A ⊆ B ∧ hasCollar R N A B ∧ ∀ x ∈ B, closeTo ((w+N)*R) x k := by
  intro B
  have hm (x : Lattice d) : x ∈ B ↔ closeTo ((w+N)*R) x k := mem_latBox (by positivity)
  refine ⟨fun x hx => (hm _).mpr ((ha x hx).mono (by gcongr; simp)),?_,
    fun x hx => (hm _).mp hx⟩
  intro x hx y hy
  by_contra hn
  apply hy
  have hd : (latSetDist y {x}:ℝ) / R < N :=
    lt_of_not_ge (fun he => hn (Nat.le_floor he))
  rw [div_lt_iff₀ hR] at hd
  simp only [latSetDist,Finset.singleton_nonempty,↓reduceDIte,Finset.inf'_singleton] at hd
  have hxy : closeTo (N*R) y x := fun i =>
    (Nat.cast_le.mpr (Finset.le_sup (f := fun j => (y j-x j).natAbs) (Finset.mem_univ i))).trans hd.le
  exact (hm _).mpr ((hxy.trans (ha x hx)).mono (by linarith))

lemma latTrace_mono (h : A ⊆ B) {Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ}
    (hg : Γ.PosSemidef) : latTrace A Γ ≤ latTrace B Γ := by
  let F := posSemidefFactor hg
  have he : F * Fᴴ = Γ := posSemidefFactor_mul_conjTranspose _
  rw [← he,latTrace_factor,latTrace_factor]
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg h
    (fun _ _ _ => sq_nonneg _)

/-- Lattice version of the paper's empty-cell test, for the enlarged box A. -/
def latticeEmpty (R ε : ℝ) (A : Finset (Lattice d))
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) : Prop :=
  ((A ∩ Ω).card:ℝ)/R^d.toNat ≤ ε ∧ latTrace A Γ ≤ ε

/-- Lattice version of the full-cell test, with the same reference spinor
in the Bloch estimate and in the trace-norm estimate. -/
def latticeFull (R ε : ℝ) (A : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ)
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) : Prop :=
  ((A \ Ω).card:ℝ)/R^d.toNat ≤ ε ∧
    ∃ ξ : Fin 2 → ℂ, (∑ i, ‖ξ i‖^2 = 1) ∧
      (∑ x ∈ A, ∑ a, (blochVec (χ x) a - blochVec ξ a)^2)/R^d.toNat ≤ ε ∧
      matTraceNorm (compress A (ContinuousLinearMap.id ℂ _) Γ -
        latticeBall A R (kappaConst d) ξ) ≤ ε

end WeakExchange.Tails
