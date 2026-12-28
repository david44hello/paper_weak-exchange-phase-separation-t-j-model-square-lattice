-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31FluxWall
public import SquareTJ.GainFluxTerms
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
  card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open Finset
open scoped BigOperators Classical ComplexConjugate

section Helpers

variable [Mesh] {L : ℕ} [NeZero L]

/-- Standard position functions used across Step 4. -/
def posL : ℕ → ℕ := fun _ => 0
def posR (l : ℕ) (a : Fin 2) : ℕ → ℕ := fun n => lenCell l L a.val n - 1
def posInL (b : ℕ) : ℕ → ℕ := fun _ => 2 * b + 1
def posInR (b l : ℕ) (a : Fin 2) : ℕ → ℕ := fun n => lenCell l L a.val n - 2 * b - 2
def posPreR (b l : ℕ) (a : Fin 2) : ℕ → ℕ := fun n => lenCell l L a.val n - 2 * b - 3

/-- Cell-position function for step `i ∈ range (4*b + 3)` (`i ≠ 2*b + 2`) of `cross_path`. -/
def crossFreePos (b l : ℕ) (a : Fin 2) (i : ℕ) : ℕ → ℕ :=
  if i < 2 * b + 2 then fun n => lenCell l L a.val n - (2 * b + 3 - i)
  else fun _ => i - (2 * b + 3)

/-- Fixed-position `pairAt` sum over the torus. -/
def pairPos (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (a : Fin 2) (T : ℕ → ℕ) (ω : T2 L → Label (T2 L)) : ℝ :=
  ∑ x : T2 L, if cellPos l v a x = T (cellIdx l v x a).val then pairAt l v Y g ω x else 0

/-- Fixed-position `noiseAt` sum over the torus. -/
def noisePos (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (a : Fin 2) (T : ℕ → ℕ) (ω : T2 L → Label (T2 L)) : ℝ :=
  ∑ x : T2 L, if cellPos l v a x = T (cellIdx l v x a).val then noiseAt l v Y g a ω x else 0

/-- Fixed-position `meanMSqAt` sum over the torus. -/
def meanMSqPos (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (a : Fin 2) (T : ℕ → ℕ) (ω : T2 L → Label (T2 L)) : ℝ :=
  ∑ s : T2 L, if cellPos l v a s = T (cellIdx l v s a).val then meanMSqAt κ l v Y g a s ω else 0

/-- Shifted `broadE` sum over the torus with added flip at `sh a m x`. -/
def broadShift (κ : ℝ) (l m : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (a : Fin 2) (ω : T2 L → Label (T2 L)) : ℝ :=
  ∑ x : T2 L, if ¬Flipped l v ω (sh a m x) then broadE κ l v Y g (addFlip l v ω (sh a m x)) a x else 0

/-- Shifted free-bond energy at a fixed position `T`. -/
def freeShiftPos (l m : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (a : Fin 2) (T : ℕ → ℕ) (ω : T2 L → Label (T2 L)) : ℝ :=
  ∑ x : T2 L, if cellPos l v a x = T (cellIdx l v x a).val ∧ ¬Flipped l v ω (sh a m x) ∧
      freeBond l v (addFlip l v ω (sh a m x)) a x then
    ‖amplAt l v Y g (addFlip l v ω (sh a m x)) (x + ee a) -
      amplAt l v Y g (addFlip l v ω (sh a m x)) x‖ ^ 2 else 0

/-- Total `CalmBond` noise-bond error in direction `a`. -/
def calmNoiseBondSum (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (a : Fin 2) (ω : T2 L → Label (T2 L)) : ℝ :=
  ∑ x : T2 L, if CalmBond l v Y ω a x then
    ‖nAmp l v Y g ω (cellIdx l v (x + ee a)) (x + ee a) -
      bondPhase l v ω a x * nAmp l v Y g ω (cellIdx l v (x + ee a)) x‖ ^ 2 else 0

/-- Explicit pointwise error upper bound for one direction `a`, consisting entirely of
integrable observables whose `(v, Y)`-summed integrals are bounded in `Large31FluxArea`,
`Large31FluxWall`, `Large31FlipGap`, and `Large31JumpErrors`. -/
def fluxDirErr (b l K : ℕ) (κ ϑ₀ δ : ℝ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (ω : T2 L → Label (T2 L)) : ℝ :=
  let η : ℝ := δ / 32
  let θ : ℝ := cLine b * (κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ))
  let B_f : ℝ := ϑ₀ * (l : ℝ) + 72
  let ε : ℝ := θ + 4 * min ϑ₀ (1 / 32) + (4 * (b : ℝ) + 290) / (l : ℝ)
  -- Behind = false correction
  2 * (1 + δ⁻¹) * κ ^ 2 *
    (12 / (l : ℝ) * (endAmplMaj l K v Y g a (ϑ₀ * (l : ℝ)) posL ω +
        endAmplMaj l K v Y g a (ϑ₀ * (l : ℝ)) (posR (L := L) l a) ω) +
     60 / (l : ℝ) ^ 3 * (pairPos l v Y g a posL ω + pairPos l v Y g a (posR (L := L) l a) ω) +
     18 / (l : ℝ) * ∑ x : T2 L, broadE κ l v Y g ω a x) +
  -- (1 + 6 * δ) times (T2) + (T3) + (T4) + (T5)
  (1 + 6 * δ) * (
    -- (T2) Gap jumps
    16 * B_f / (η * (l : ℝ)) * jumpTotal l v a K (badFlip1 b l v Y a ω) (meanM l v Y g ω a) +
    -- (T3) Zero mean
    16 / η * (
      144 * (ϑ₀ + 72 / (l : ℝ)) * (K : ℝ) / (l : ℝ) ^ 2 * (∑ s : T2 L, meanMSqAt κ l v Y g a s ω) +
      64 / (l : ℝ) ^ 4 * errMeanArea κ l v Y g a ω +
      64 / (l : ℝ) ^ 6 * errSelf l v Y g a ω +
      64 * ε / (l : ℝ) ^ 4 * errWeightArea κ l v Y g ω +
      2 / (l : ℝ) ^ 2 * errDip l v Y g a ω) +
    -- (T4) Boundary values
    2 * θ / (η * (l : ℝ)) * (
      endFlipMaj l K v Y g a B_f (posInL b) ω +
      endFlipMaj l K v Y g a B_f (posInR (L := L) b l a) ω +
      meanMSqPos κ l v Y g a (posInL b) ω +
      meanMSqPos κ l v Y g a (posInR (L := L) b l a) ω) +
    -- (T5) Wall relation remainder
    1 / (η * (l : ℝ)) * (
      4 * (endFlipMaj l K v Y g a B_f (posInR (L := L) b l a) ω + endFlipMaj l K v Y g a B_f (posInL b) ω) +
      20 * (∑ s : T2 L, singWallAt b κ l v Y g a s ω + 2 * errDip l v Y g a ω +
        2 * broadShift κ l (2 * b + 2) v Y g a ω +
        2 * (4 * (b : ℝ) + 3) * ∑ i ∈ range (4 * b + 3),
          if i = 2 * b + 2 then 0 else freeShiftPos l (4 * b + 4 - i) v Y g a (crossFreePos (L := L) b l a i) ω) +
      24 * κ ^ 2 * (8 * endAmplMaj l K v Y g a (ϑ₀ * (l : ℝ)) (posR (L := L) l a) ω +
        16 / (l : ℝ) ^ 2 * pairPos l v Y g a (posR (L := L) l a) ω +
        2 / (l : ℝ) ^ 2 * pairPos l v Y g a (posPreR (L := L) b l a) ω) +
      24 / (l : ℝ) ^ 2 * noisePos l v Y g a (posPreR (L := L) b l a) ω +
      36 * (2 / (l : ℝ) ^ 2 * noisePos l v Y g a posL ω +
        calmNoiseBondSum l v Y g a ω +
        ∑ z : T2 L, noiseStepAt b l v Y g a ω z)))

open CrudeGrad (RowFn)

def fluxTermsAt (b l K : ℕ) (k t : ℝ) (F : Fam L) (a : Fin 2) : FluxTerms (RowFn L) where
  ampL := fun v Y ω => endAmplMaj l K v Y (F Y) a (t*l) posL ω
  ampR := fun v Y ω => endAmplMaj l K v Y (F Y) a (t*l) (posR (L := L) l a) ω
  pairL := fun v Y ω => pairPos l v Y (F Y) a posL ω
  pairR := fun v Y ω => pairPos l v Y (F Y) a (posR (L := L) l a) ω
  broad := fun v Y ω => ∑ x, broadE k l v Y (F Y) ω a x
  gaps := fun v Y ω => jumpTotal l v a K (badFlip1 b l v Y a ω) (meanM l v Y (F Y) ω a)
  full := fun v Y ω => ∑ x, meanMSqAt k l v Y (F Y) a x ω
  mean := fun v Y ω => errMeanArea k l v Y (F Y) a ω
  self := fun v Y ω => errSelf l v Y (F Y) a ω
  weight := fun v Y ω => errWeightArea k l v Y (F Y) ω
  dip := fun v Y ω => errDip l v Y (F Y) a ω
  flipL := fun v Y ω => endFlipMaj l K v Y (F Y) a (t*l+72) (posInL b) ω
  flipR := fun v Y ω => endFlipMaj l K v Y (F Y) a (t*l+72) (posInR (L := L) b l a) ω
  meanL := fun v Y ω => meanMSqPos k l v Y (F Y) a (posInL b) ω
  meanR := fun v Y ω => meanMSqPos k l v Y (F Y) a (posInR (L := L) b l a) ω
  sing := fun v Y ω => ∑ x, singWallAt b k l v Y (F Y) a x ω
  shift := fun v Y ω => broadShift k l (2*b+2) v Y (F Y) a ω
  free := fun v Y ω => ∑ i ∈ Finset.range (4*b+3), if i = 2*b+2 then 0 else freeShiftPos l (4*b+4-i) v Y (F Y) a (crossFreePos (L := L) b l a i) ω
  prev := fun v Y ω => pairPos l v Y (F Y) a (posPreR (L := L) b l a) ω
  noiseP := fun v Y ω => noisePos l v Y (F Y) a (posPreR (L := L) b l a) ω
  noiseL := fun v Y ω => noisePos l v Y (F Y) a posL ω
  bond := fun v Y ω => calmNoiseBondSum l v Y (F Y) a ω
  step := fun v Y ω => ∑ x, noiseStepAt b l v Y (F Y) a ω x

lemma flux_price (b l K : ℕ) (k t d : ℝ) (F : Fam L) (a : Fin 2) (v : T2 L)
    (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) :
    let θ := cLine b * (k^2/t + k + 1/l)
    let ε := θ + 4 * min t (1/32) + (4*(b:ℝ)+290)/l
    fluxDirErr b l K k t d v Y (F Y) a ω =
      ((fluxTermsAt b l K k t F a).atRow v Y ω).price
        (4*(b:ℝ)+3) l K d k t θ ε := by
  rfl

end Helpers
end SquareTJ.Large31
