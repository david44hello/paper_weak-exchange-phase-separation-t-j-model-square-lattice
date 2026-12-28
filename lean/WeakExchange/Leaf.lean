-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Grid
public import WeakExchange.Pressure
import Mathlib

/-!
# The two finite estimates used at the critical density

The common contour estimates use integer base side q and k subdivisions
of ratio four. The coefficient c below is half of the gain per unit
payment, in the original energy units. The undoped subtraction is exact
at finite L. Thus only the leaf bound needs a thermodynamic error η.
-/
@[expose] public section
noncomputable section
namespace WeakExchange

open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface HubbardCoexistence.Phys

def sector (d : Dim) (L h : ℕ) [NeZero L] (f : Wave d L) : Prop :=
  SuppOn (fun η => (holes η).card = h) f

/-- Statement of the energy required of an individual output state.
The state can have any norm, and the occupation restrictions are
checked at every configuration of its support. -/
def LeafFloor (d : Dim) (L h q : ℕ) [NeZero L] (J ν m c η : ℝ) (D : Grid d L q)
    (u : Sites d L → Kind) (f : Wave d L) : Prop :=
  let p := pressure (energy d J) (cutoff d J ν) m
  let N := (torusSites d L : ℝ)
  (-p * (N - Grid.nonfull d L q u) - η * N) * nsq f + 2 * c * D.payment J u f ≤
    torusGrand d L J m h f

/-- The leaf estimate used in Section 3.5. This version quantifies over
all labelings satisfying the local support conditions, and is uniform
in the state and labeling as the torus grows through multiples of q. -/
def LeafBound (d : Dim) (J ν m c : ℝ) (q M : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∀ D : Grid d L q, ∀ h ≤ torusSites d L, ∀ u : Sites d L → Kind, ∀ f : Wave d L,
      sector d L h f → D.allowed J (ν / 8) M u f → LeafFloor d L h q J ν m c η D u f

/-- At the critical density, the chain estimate and the low-block count.
The state has exactly h holes and norm one. Each component is the original
amplitude times a scalar function of the set of holes. -/
def CriticalRead (d : Dim) (L h q M : ℕ) [NeZero L] (J ν m c a γ : ℝ) (f : Wave d L) : Prop :=
  ∃ (D : Grid d L q) (r : ℕ) (θ : Fin r → Finset (Sites d L) → ℝ)
    (u : Fin r → Sites d L → Kind),
    (∀ X, ∑ i, θ i X ^ 2 = 1) ∧
    (∀ i, D.allowed J (ν / 8) M (u i) (labelState f (θ i))) ∧
    (∀ i, 0 < nsq (labelState f (θ i)) →
      ν / 2 * γ * torusSites d L ≤ Grid.nonfull d L q (u i)) ∧
    (∑ i, (torusGrand d L J m h (labelState f (θ i)) -
      c * D.payment J (u i) (labelState f (θ i)))) ≤
      torusGrand d L J m h f + a * torusSites d L

def CriticalChain (d : Dim) (J ν m c : ℝ) (q M : ℕ) (a γ : ℕ → ℝ) : Prop :=
  ∀ k, ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q * 4 ^ k ∣ L →
    ∀ h ≤ torusSites d L, holeDensity d L h ≤ cutoff d J ν →
    ∀ f : Wave d L, sector d L h f → nsq f = 1 →
      CriticalRead d L h q M J ν m c (a k) (γ k) f

variable {d : Dim} {L h q M : ℕ} [NeZero L] {J ν m c a γ η : ℝ}

lemma label_sector {f : Wave d L} (hf : sector d L h f)
    (w : Finset (Sites d L) → ℝ) : sector d L h (labelState f w) := by
  intro ξ hξ
  simp [labelState, weigh, hf ξ hξ]

lemma label_mass {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (θ : Fin r → Finset V → ℝ) (hθ : ∀ X, ∑ i, θ i X ^ 2 = 1)
    (f : TJConf V → ℝ) :
    ∑ i, nsq (labelState f (θ i)) = nsq f := by
  unfold nsq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  simp only [labelState, weigh, Function.comp_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_mul, hθ, one_mul]

/-- Combining the leaf and read inequalities keeps a positive charge for
every unit of non-full volume. No division by the mass of a leaf occurs. -/
theorem pressure_finite {f : Wave d L} (hj : 0 < J) (hc : 0 ≤ c)
    (hp : 0 ≤ pressure (energy d J) (cutoff d J ν) m)
    (hf : sector d L h f) (h1 : nsq f = 1)
    (hr : CriticalRead d L h q M J ν m c a γ f)
    (hl : ∀ D : Grid d L q, ∀ u : Sites d L → Kind, ∀ g : Wave d L,
      sector d L h g → D.allowed J (ν / 8) M u g → LeafFloor d L h q J ν m c η D u g) :
    let p := pressure (energy d J) (cutoff d J ν) m
    let N := (torusSites d L : ℝ)
    (-p * (N - ν / 2 * γ * N) - η * N) ≤ torusGrand d L J m h f + a * N := by
  obtain ⟨D, r, θ, u, hθ, hadm, hn, hchain⟩ := hr
  let p := pressure (energy d J) (cutoff d J ν) m
  let N := (torusSites d L : ℝ)
  let b := -p * (N - ν / 2 * γ * N) - η * N
  have hm := (label_mass θ hθ f).trans h1
  calc
    b = ∑ i, b * nsq (labelState f (θ i)) := by rw [← Finset.mul_sum, hm, mul_one]
    _ ≤ _ := by
      refine le_trans (Finset.sum_le_sum ?_) hchain
      intro i _
      let g := labelState f (θ i)
      have hleaf := hl D (u i) g (label_sector hf _) (hadm i)
      change (-p * (N - Grid.nonfull d L q (u i)) - η * N) * nsq g +
        2 * c * D.payment J (u i) g ≤ torusGrand d L J m h g at hleaf
      change b * nsq g ≤ torusGrand d L J m h g - c * D.payment J (u i) g
      have hw : b * nsq g ≤ (-p * (N - Grid.nonfull d L q (u i)) - η * N) * nsq g := by
        rcases (nsq_nonneg g).eq_or_lt with hz|hz
        · rw [← hz]; simp
        · refine mul_le_mul_of_nonneg_right ?_ hz.le
          unfold b
          have hcount : ν / 2 * γ * N ≤ Grid.nonfull d L q (u i) := hn i hz
          linarith only [mul_le_mul_of_nonneg_left hcount hp]
      linarith only [hw, hleaf, mul_nonneg hc (D.payment_nonneg hj (u i) g)]

end WeakExchange
