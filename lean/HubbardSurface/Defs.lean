-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Model
public import HubbardFerro.Defs

/-!
# Auxiliary definitions for the volume and surface energy bounds

Re-exports all compared definitions from `HubbardSurface.Model` and adds auxiliary definitions
for the proofs (`kinConstK`, `torusKOp`, `stateDopingY`, `surfacePhi`, `Box`, `boxHamiltonian`,
`boxEnergy`, `latUndopedMax`, `latBoundaryCard`, `weylEigSum`).
-/

@[expose] public section

noncomputable section

namespace HubbardSurface

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro
open HubbardTexture (TorMom Mom)
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder ENNReal

/-! ## Constants and energies (Section 1.1) -/

section ConstantsAndEnergies

/-- The kinetic constant `K_d = (d / (d + 2)) (2π)^2 |B_1|^{-2/d}` of equation (1.1). -/
def kinConstK (d : Dim) : ℝ :=
  (d.toReal / (d.toReal + 2)) * (2 * Real.pi) ^ 2 * (unitBallVol d) ^ (-(2 : ℝ) / d.toReal)

/-- The kinetic energy operator `K = Π V_hop Π + 2 d h` on `(ℤ / Lℤ)^d`. -/
def torusKOp (d : Dim) (L : ℕ) [NeZero L] (h : ℕ) :
    Module.End ℂ (Fock (Site d.toNat L × Fin 2)) :=
  projectionOp (Site d.toNat L) * hoppingOp (torusGraph d.toNat L) *
      projectionOp (Site d.toNat L) +
    ((2 * d.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)

/-- The doping energy `Y(ψ) = ⟨H_{tJ}⟩ + 2 d h - F_0` of a state `ρ` with `h` holes (Section 7.2). -/
def stateDopingY (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : ℝ :=
  stateExpect (tJOp (torusGraph d.toNat L) (exchangeJ U)) ρ +
    2 * d.toReal * (h : ℝ) - torusF d L U 0

/-- Surface function `φ_μ(m) = min(m, μ^{-1/2} m^{1 - 1/d})` of equation (2.1). -/
def surfacePhi (d : Dim) (μ m : ℝ) : ℝ :=
  min m (μ ^ (-(1 : ℝ) / 2) * m ^ (1 - 1 / d.toReal))

end ConstantsAndEnergies

/-! ## Empty-site cardinality and support lemmas -/

section EmptySitesLemmas

lemma card_emptySites_of_noDouble {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (V × Fin 2)} (hnd : NoDouble S) :
    (emptySites S).card + S.card = Fintype.card V := by
  classical
  have hdisj : Disjoint (emptySites S) (S.image Prod.fst) := by
    rw [Finset.disjoint_left]
    intro x hx himg
    rcases Finset.mem_image.mp himg with ⟨⟨y, σ⟩, hmem, rfl⟩
    have hxe := (Finset.mem_filter.mp hx).2
    fin_cases σ
    · exact hxe.1 hmem
    · exact hxe.2 hmem
  have hunion : emptySites S ∪ S.image Prod.fst = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, emptySites, Finset.mem_filter,
      Finset.mem_image, Prod.exists, true_and]
    by_cases h0 : (x, (0 : Fin 2)) ∈ S
    · exact Or.inr ⟨x, 0, h0, rfl⟩
    · by_cases h1 : (x, (1 : Fin 2)) ∈ S
      · exact Or.inr ⟨x, 1, h1, rfl⟩
      · exact Or.inl ⟨h0, h1⟩
  have hinj : Set.InjOn Prod.fst (S : Set (V × Fin 2)) := by
    rintro ⟨x₁, σ₁⟩ h₁ ⟨x₂, σ₂⟩ h₂ (hxeq : x₁ = x₂)
    subst hxeq
    fin_cases σ₁ <;> fin_cases σ₂
    · rfl
    · exact absurd ⟨h₁, h₂⟩ (hnd x₁)
    · exact absurd ⟨h₂, h₁⟩ (hnd x₁)
    · rfl
  have hcard_img : (S.image Prod.fst).card = S.card := Finset.card_image_of_injOn hinj
  rw [← hcard_img, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

lemma basisProb_eq_zero_of_not_mem_range {V : Type*} [Fintype V] [DecidableEq V]
    {h : ℕ} {ρ : Module.End ℂ (Fock (V × Fin 2))}
    (hsupp : LinearMap.range ρ ≤ projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V - h))
    {S : Finset (V × Fin 2)} (hbad : ¬NoDouble S ∨ S.card ≠ Fintype.card V - h) :
    basisProb ρ S = 0 := by
  unfold basisProb
  have hmem := hsupp ⟨EuclideanSpace.single S (1 : ℂ), rfl⟩
  have hval : (ρ (EuclideanSpace.single S (1 : ℂ))) S = 0 := by
    rcases hbad with hnd | hcard
    · exact hmem.1 S hnd
    · exact hmem.2 S hcard
  have hinner : ⟪EuclideanSpace.single S (1 : ℂ), ρ (EuclideanSpace.single S (1 : ℂ))⟫_ℂ = 0 := by
    rw [EuclideanSpace.inner_single_left, map_one, one_mul, hval]
  rw [hinner, Complex.zero_re]

end EmptySitesLemmas

/-! ## Open boxes and auxiliary definitions (Sections 4, 5, 6) -/

section OpenBoxes

/-- An open-boundary lattice box `Q = ∏_j [lo j, lo j + side j)` in `ℤ^d`. -/
structure Box (d : ℕ) where
  lo : Fin d → ℤ
  side : Fin d → ℕ
  side_pos : ∀ j : Fin d, 1 ≤ side j

/-- Finite set of lattice sites belonging to the box `Q`. -/
def Box.sites {d : ℕ} (Q : Box d) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun j => Finset.Ico (Q.lo j) (Q.lo j + (Q.side j : ℤ))

/-- Nearest-neighbour graph on a finite subset `V ⊆ ℤ^d`. -/
def latSubGraph {d : ℕ} (V : Finset (Fin d → ℤ)) : SimpleGraph ↥V where
  Adj x y := ∃ j : Fin d, y.1 = x.1 + Pi.single j 1 ∨ x.1 = y.1 + Pi.single j 1
  symm := ⟨fun _ _ ⟨j, hj⟩ => ⟨j, hj.symm⟩⟩
  loopless := ⟨fun x ⟨j, hj⟩ => by
    rcases hj with h | h
    · have := congrFun h j; simp at this
    · have := congrFun h j; simp at this⟩

instance {d : ℕ} (V : Finset (Fin d → ℤ)) : DecidableRel (latSubGraph V).Adj := fun x y => by
  unfold latSubGraph; infer_instance

/-- Open-boundary box Hamiltonian `H_Q = 2 d n + Π V_hop^Q Π - J ∑_{⟨x,y⟩ ⊂ Q} P_{xy}`
acting on Fock space over `Q.sites` (Section 4). -/
def boxHamiltonian {d : ℕ} (Q : Box d) (J : ℝ) (n : ℕ) :
    Module.End ℂ (Fock (↥Q.sites × Fin 2)) :=
  tJOp (latSubGraph Q.sites) J + ((2 * (d : ℝ) * (n : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)

/-- Lowest energy `E_Q(n)` of `H_Q` with `n` holes in `Q` and no doubly occupied site (Section 4). -/
def boxEnergy {d : ℕ} (Q : Box d) (J : ℝ) (n : ℕ) : ℝ :=
  groundEnergy (boxHamiltonian Q J n)
    (projectedSpace ↥Q.sites ⊓ electronSector (↥Q.sites × Fin 2) (Q.sites.card - n))

/-- Maximum undoped exchange sum `A(V)` on a finite subset `V ⊆ ℤ^d`. -/
def latUndopedMax {d : ℕ} (V : Finset (Fin d → ℤ)) : ℝ :=
  undopedMax (latSubGraph V)

/-- Boundary count `|∂V|` = number of nearest-neighbour pairs with one endpoint in `V` and one outside `V`. -/
def latBoundaryCard {d : ℕ} (V : Finset (Fin d → ℤ)) : ℕ :=
  ∑ x ∈ V, ∑ j : Fin d,
    ((if x + Pi.single j 1 ∉ V then 1 else 0) + (if x - Pi.single j 1 ∉ V then 1 else 0))

/-- Sum `σ_h` of the `h` smallest numbers `|k|^2` for `k ∈ {1, 2, ...}^d`, counted with multiplicity
(Lemma 6.1). Written as the infimum of `∑_{k ∈ S} |k|^2` over `h`-element subsets `S ⊂ ℕ_+^d`. -/
def weylEigSum (d h : ℕ) : ℝ :=
  sInf {s : ℝ | ∃ S : Finset (Fin d → ℕ),
    S.card = h ∧ (∀ k ∈ S, ∀ j : Fin d, 1 ≤ k j) ∧
    s = ∑ k ∈ S, ∑ j : Fin d, ((k j : ℕ) : ℝ) ^ 2}

end OpenBoxes

end HubbardSurface
