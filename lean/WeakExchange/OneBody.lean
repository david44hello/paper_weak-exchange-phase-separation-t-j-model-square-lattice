-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Grid
public import WeakExchange.Balance
public import WeakExchange.Position
public import HubbardFerro.Holes.TraceNorm
public import HubbardTexture.Body.Vec
import Mathlib

/-!
# The one-body problem on a periodic grid

We store a square factor F of the density F F*. Its row spinor already
includes complex conjugation relative to the electron spinor convention.
The two-dimensional branch uses the pair threshold. The three-dimensional
branch uses the mean of the two projections, set to zero off the support.
-/
@[expose] public section
noncomputable section
namespace WeakExchange

open HubbardCoexistence HubbardFerro HubbardSurface
open scoped Matrix ComplexConjugate ComplexOrder

abbrev Spinor := Fin 2 → ℂ
abbrev Orb (d : Dim) (L : ℕ) := Sites d L × Fin 2
abbrev Kernel (d : Dim) (L : ℕ) := Matrix (Orb d L) (Orb d L) ℂ

/-- Parameters of a dyadic average. The dyadic blocks start at s, 2s, ... . -/
structure Window where
  n : ℕ
  s : ℕ
  blocks : 1 ≤ n
  first : 1 ≤ s
  α : ℝ
  elliptic : 0 < α
  upper : α ≤ 1
  δ : ℝ
  threshold : 0 < δ
  small : δ < 1/8

def Window.stop (W : Window) := 2 ^ W.n * W.s

def spinProjection {d : Dim} {L : ℕ} (Ω : Finset (Sites d L))
    (χ : Sites d L → Spinor) : Kernel d L :=
  Matrix.of fun i j => if i.1 = j.1 ∧ i.1 ∈ Ω then rankOneProj (χ i.1) i.2 j.2 else 0

/-- A square factor of a positive contraction supported by local spin lines.
The cap is the Loewner order Γ ≤ P. -/
structure Pair (d : Dim) (L : ℕ) [NeZero L] where
  Ω : Finset (Sites d L)
  χ : Sites d L → Spinor
  unit : ∀ x, ∑ i, ‖χ x i‖ ^ 2 = 1
  F : Kernel d L
  cap : (spinProjection (d := d) Ω χ - F * Fᴴ).PosSemidef

namespace Pair

variable {d : Dim} {L : ℕ} [NeZero L] (p : Pair d L)

def Γ : Kernel d L := p.F * p.Fᴴ

lemma positive : p.Γ.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose p.F

def siteP (x : Sites d L) : Matrix (Fin 2) (Fin 2) ℂ :=
  if x ∈ p.Ω then rankOneProj (p.χ x) else 0

def localTrace (Y : Finset (Sites d L)) : ℝ :=
  ∑ x ∈ Y, ∑ i, (p.Γ (x,i) (x,i)).re

def deltaColumn (x y : Sites d L) (k : Orb d L) : Spinor :=
  fun j => p.F (y,j) k - p.F (x,j) k

/-- The projection used on one side of a shifted difference. In the plane
the threshold tests the spin lines before spatial truncation. -/
def line (x : Sites d L) : Matrix (Fin 2) (Fin 2) ℂ :=
  if d = .d2 then rankOneProj (p.χ x) else p.siteP x

def bondForm (W : Window) (x y : Sites d L) (v : Spinor) : ℝ :=
  if d = .d2 ∧ W.δ ^ 2 < HubbardPlane.projDist (p.line x) (p.line y)
  then HubbardTexture.sq2 v
  else W.α * HubbardTexture.sq2 v + (1-W.α) / 2 *
    (HubbardTexture.sq2 (p.line x *ᵥ v) + HubbardTexture.sq2 (p.line y *ᵥ v))

def shifted (Y : Finset (Sites d L)) (R : ℝ)
    (B : Sites d L → Sites d L → Spinor → ℝ) (a : Fin d.toNat) (t : ℕ) : ℝ :=
  (R / (t:ℝ)) ^ 2 * ∑ x ∈ Y,
    let y := x + Pi.single a (t : ZMod L)
    if y ∈ Y then ∑ k, B x y (p.deltaColumn x y k) else 0

/-- q on Y, including the factor R² of rescaled units. -/
def q (W : Window) (R : ℝ) (Y : Finset (Sites d L)) : ℝ :=
  ∑ a, HubbardFerro.scaleAvg W.n W.s (p.shifted Y R (fun _ _ => HubbardTexture.sq2) a)

def qbar (W : Window) (R : ℝ) (Y : Finset (Sites d L)) : ℝ :=
  ∑ a, HubbardFerro.scaleAvg W.n W.s (p.shifted Y R (p.bondForm W) a)

/-- The energy in Y for threshold μ in lattice units. -/
def excess (W : Window) (R μ : ℝ) (Y : Finset (Sites d L)) : ℝ :=
  p.qbar W R Y - R ^ 2 * μ * p.localTrace Y +
    exchangeDensity d.toNat * (p.Ω ∩ Y).card / R ^ d.toNat

/-- Momentum of the torus character of index k, in turns per site. -/
def frequency (d : Dim) (L : ℕ) (k : Sites d L) : HubbardTexture.TorMom d.toNat :=
  fun j => (((k j).val : ℝ) / L : ℝ)

/-- Periodic sea for the replacement outside the collar in Section 15.
Its spectrum is determined by the discrete multiscale dispersion. -/
def periodicSea (d : Dim) (L : ℕ) [NeZero L] (W : Window) (μ : ℝ) (χ : Spinor) : Kernel d L :=
  Matrix.of fun i j =>
    rankOneProj χ i.2 j.2 * (∑ k : Sites d L,
      if multiW d W.n W.s (frequency d L k) < μ then
        (UnitAddTorus.mFourier (fun a => ((i.1 a).val : ℤ) - (j.1 a).val) (frequency d L k) : ℂ)
      else 0) / (torusSites d L : ℂ)

def block (Y : Finset (Sites d L)) (A : Kernel d L) : Kernel d L :=
  Matrix.of fun i j => if i.1 ∈ Y ∧ j.1 ∈ Y then A i j else 0

/-- The reference kernel for a full cell in Section 4.2. On a box of
diameter less than half the period the signed difference is the difference
in a common lift to the integer lattice. The momentum ball has radius
√κ in rescaled units. The factor R⁻ᵈ is the site volume in these units.
We use it at large R, where the ball lies inside the Brillouin zone. -/
def ballKernel (d : Dim) (L : ℕ) [NeZero L] (R : ℝ) (χ : Spinor) : Kernel d L :=
  Matrix.of fun i j => rankOneProj χ i.2 j.2 *
    fermiKernel d (kappaConst d)
      (fun a => (windowCoord (i.1 a - j.1 a) : ℝ) / R) / (R : ℂ) ^ d.toNat

/-- A full cell compares the compression to the infinite-lattice ball
kernel. B is its enlarged box in the selected period. -/
def full (R η : ℝ) (B : Finset (Sites d L)) : Prop :=
  ((B \ p.Ω).card : ℝ) / R ^ d.toNat ≤ η ∧
    ∃ χ : Spinor, (∑ i, ‖χ i‖ ^ 2) = 1 ∧
      (∑ x ∈ B, ∑ j : Fin 3, (blochVec (p.χ x) j - blochVec χ j) ^ 2) / R ^ d.toNat ≤ η ∧
      Holes.matTraceNorm (block (d := d) B (p.Γ - ballKernel d L R χ)) ≤ η

def empty (R η : ℝ) (B : Finset (Sites d L)) : Prop :=
  ((B ∩ p.Ω).card : ℝ) / R ^ d.toNat ≤ η ∧ p.localTrace B ≤ η

def bad (R η : ℝ) (B : Finset (Sites d L)) : Prop :=
  ¬p.full R η B ∧ ¬p.empty R η B

end Pair
end WeakExchange
