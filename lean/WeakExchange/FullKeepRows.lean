-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FarStrip
import Mathlib

/-! # Exterior rows of the retained one-body factor

On both endpoints of the edges used in the far price the Whitney operator
is the same convolution as on the whole torus. This allows the one-body
full-cell lemma to be used with the whole torus as its auxiliary region.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.TruncatedPair.FullKeep
open HubbardCoexistence HubbardFerro HubbardSurface
open scoped Matrix

variable {d : Dim} {L : ℕ} [NeZero L] {R w ζ ς : ℝ} {kc : ℕ}
  {I Y : Region d L} {x : Sites d L}

/-- The product actually used on the exterior by the retained factor. -/
def weight (R w : ℝ) (I N S₀ : Region d L) (x : Sites d L) :=
  interiorCutoff R S₀ x * collarPhi R w I N x

/-- The one-body texture with its unmodulated Whitney factor. -/
def texture (ς : ℝ) (kc : ℕ) (E : Region d L) (p : Pair d L) : Kernel d L :=
  let n := Whitney.whitneyS d L ς kc E (fun y => blochVec (p.χ y))
  smoothedFactor d ς kc E (fun y => textureMatrix WeakExchange.textureCutoff (n y)) p.F

lemma away_univ_compl (r : ℝ) (x : Sites d L) :
    x ∈ away d r (Finset.univ : Region d L)ᶜ := by
  simp [away]

lemma endpoints (hζR : 1 ≤ ζ * R) (hx : x ∈ away d ((7/2)*ζ*R) I) :
    x ∈ away d (2*ζ*R) I ∧
      ∀ a : Fin d.toNat, x + Pi.single a 1 ∈ away d (2*ζ*R) I := by
  refine ⟨away_mono_dist (by linarith only [hζR]) I hx, fun a => ?_⟩
  exact away_mono_dist (by linarith only [hζR]) I (step_mem_away_of_away hx a)

lemma exterior (hζR : 1 ≤ ζ * R) (hx : x ∈ away d (2*ζ*R) I) : x ∈ Iᶜ :=
  mem_of_away_compl (r := 2*ζ*R) (by linarith only [hζR]) (by rwa [compl_compl])

/-- Use the same kernel on the spin field and on every spinor column. -/
theorem texture_row (hς : 0 < ς) (hs : ς ≤ 1) (hd : 2^kc ∣ L)
    (hu : ((2^kc : ℕ) : ℝ) ≤ ς * ζ * R) (hx : x ∈ away d (2*ζ*R) I)
    (p : Pair d L) (i : Fin 2) (k : Orb d L) :
    texture ς kc Iᶜ p (x,i) k = texture ς kc Finset.univ p (x,i) k := by
  have he : x ∈ away d (2*ζ*R) (Iᶜ)ᶜ := by rwa [compl_compl]
  have ht := away_univ_compl (2*ζ*R) x
  have same {V : Type} [AddCommMonoid V] [Module ℝ V] (f : Sites d L → V) :
      Whitney.whitneyS d L ς kc Iᶜ f x = Whitney.whitneyS d L ς kc Finset.univ f x :=
    (whitneyS_eq_conv_of_away hς hs hd hu he f).trans
      (whitneyS_eq_conv_of_away hς hs hd hu ht f).symm
  suffices (fun s => texture ς kc Iᶜ p (x,s) k) =
      (fun s => texture ς kc Finset.univ p (x,s) k) from congrFun this i
  unfold texture
  rw [smoothedFactor_spinor_eq, smoothedFactor_spinor_eq, same, same]

theorem retained_row (hς : 0 < ς) (hs : ς ≤ 1) (hd : 2^kc ∣ L)
    (hu : ((2^kc : ℕ) : ℝ) ≤ ς * ζ * R) (hζR : 1 ≤ ζ * R)
    (hx : x ∈ away d (2*ζ*R) I) (w : ℝ) (N S₀ : Region d L)
    (p : Pair d L) (i : Fin 2) (k : Orb d L) :
    retained R w ς kc I N S₀ p (x,i) k =
      (scalarSiteDiag d L (weight R w I N S₀) * texture ς kc Finset.univ p) (x,i) k := by
  refine (PatchSlow.retainedFactor_exterior_eq_smoothedFactor isRadialCutoff_smooth
    ς kc I (interiorCutoff R S₀) (collarPhi R w I N) p (exterior hζR hx) i k).trans ?_
  change (scalarSiteDiag d L (weight R w I N S₀) * texture ς kc Iᶜ p) (x,i) k = _
  rw [HotCubes.scalarSiteDiag_mul_apply, HotCubes.scalarSiteDiag_mul_apply,
    texture_row hς hs hd hu hx]

/-- The price sees exactly the base rows and their forward neighbors. -/
theorem farPrice_eq (hς : 0 < ς) (hs : ς ≤ 1) (hd : 2^kc ∣ L)
    (hu : ((2^kc : ℕ) : ℝ) ≤ ς * ζ * R) (hζR : 1 ≤ ζ * R)
    (hY : Y ⊆ away d ((7/2)*ζ*R) I) (w μ : ℝ) (N S₀ : Region d L) (p : Pair d L) :
    farPrice R μ (retained R w ς kc I N S₀ p) Y =
      farPrice R μ (scalarSiteDiag d L (weight R w I N S₀) * texture ς kc Finset.univ p) Y := by
  unfold farPrice smoothedGradEnergy smoothedMass
  refine congr_arg₂ (· - ·) (congrArg (R^2 * ·) ?_) (congrArg (R^2 * μ * ·) ?_)
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x hx =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    obtain ⟨hx₀,hx₁⟩ := endpoints hζR (hY hx)
    rw [retained_row hς hs hd hu hζR (hx₁ a), retained_row hς hs hd hu hζR hx₀]
  · refine Finset.sum_congr rfl fun x hx =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [retained_row hς hs hd hu hζR (endpoints hζR (hY hx)).1]

end WeakExchange.TruncatedPair.FullKeep
