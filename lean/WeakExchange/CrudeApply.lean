-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeApplyInputs
import Mathlib

/-! # Proposition 11.1 with partial coherent labels and exchange readings -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney Reading Filter Topology
open scoped ComplexConjugate

variable {d : Dim} {L kc l : ℕ} [NeZero L] {ς : ℝ} {I : Region d L}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]


/-- Uniform large-scale application. The angle hypothesis refers only to the
specified enlarged-layer observable. All ket norms and bond energies on the
left are those of the coherent resolution, summed over the true readings. -/
theorem proposition_11_1 {Cgeo Cang τ lam ς : ℝ} (hg : 0 ≤ Cgeo) (ha : 0 ≤ Cang)
    (hτ : 0 < τ) (hlo : 2/5 < lam) (hhi : lam < 1/2)
    (hς : 0 < ς) (hpath : pathConst .d3 * ς ≤ 1/2) :
    let K := constants .d3 Cgeo Cang τ
    ∃ (C : ℝ) (ε : ℝ → ℝ), C = crudeConst .d3 K ς ∧ 0 < C ∧
      (∀ R, ε R = (1 + readBondConst .d3 1 τ) * crudeErr .d3 R ⌈R ^ lam⌉₊) ∧
      Tendsto ε atTop (𝓝 0) ∧
      ∀ {ζ : ℝ}, 0 < ζ → ζ ≤ 1 → ∃ R₀ : ℝ, 3 ≤ R₀ ∧
        ∀ {R s : ℝ}, R₀ ≤ R → 0 < s →
          1 ≤ ς * ζ * R ∧
          ∀ {L : ℕ} [NeZero L] {Ω ι κ : Type} [Fintype Ω] [DecidableEq Ω]
            [Fintype ι] [DecidableEq ι] [Fintype κ]
            (π : Law Ω) (I : Ω → Region .d3 L) (c : Ω → Sites .d3 L → ι)
            (A : Ω → Finset ι) (P : Ω → Finset (Region .d3 L))
            (Y : Region .d3 L) (ψ : State .d3 L κ),
            let l := ⌈R ^ lam⌉₊
            let kc := dyadicCutoff ς ζ R
            5 ≤ l → 96 * (3*l) + 8*l + 6 < L → 2^kc ∣ L →
            (∀ a, 0 < π.weight a → ∀ x, x ∈ (I a)ᶜ ↔ c a x ∈ A a) →
            (∀ a, 0 < π.weight a → IsCellPartition .d3 l (c a) (A a)) →
            (∀ a, 0 < π.weight a → Paths.HasWallSpacing l (cross (c a))) →
            (∀ a, 0 < π.weight a → (P a : Set (Region .d3 L)).PairwiseDisjoint id) →
            (∀ a, 0 < π.weight a → ∀ D ∈ P a, l ^ Dim.d3.toNat ≤ D.card) →
            SurfaceCellLaw .d3 π I (fun a => cross (c a)) Cgeo s R l →
            AngleMean π I c A P Y Cang ς ζ s R kc l τ ψ →
            π.mean (fun a => qOn (I a) (c a) (A a) Y ς ζ R kc τ (P a) ψ) ≤
              (C / s) * (ζ + ε R) * (kinetic .d3 (thicken .d3 (ζ * R) Y) ψ +
                occupation .d3 (thicken .d3 (ζ * R) Y) ψ / R ^ 2) := by
  intro K
  have hs : ς ≤ 1/6 := by
    linarith [mul_le_mul_of_nonneg_right (three_le_pathConst .d3) hς.le]
  obtain ⟨C,ε,hc,hc',he,ht,h⟩ := Crude.proposition_11_1 K
    (constants_valid .d3 hg ha τ) hlo hhi hς (by linarith) hpath
  refine ⟨C,ε,hc,hc',he,ht,?_⟩
  intro ζ hz hz'
  obtain ⟨R₀,hR₀,hb⟩ := h hz hz'
  refine ⟨R₀,hR₀,?_⟩
  intro R s hR hs'
  obtain ⟨hr,hb⟩ := hb hR hs'
  refine ⟨hr,?_⟩
  intro L _ Ω ι κ _ _ _ _ _ π I c A P Y ψ l kc hl hL hd hE hp hsp hP hcard hgeo hang
  have hi := section_inputs Cgeo hl hd (by omega) hς hs hE hp hsp hang
  have hread := readingDecomp_of_cells π ψ hτ (by omega : 1 ≤ l) P hP hcard
  have hh := hb π I (fun a => cross (c a)) Y _ ψ _ hL hgeo hread hi
  rw [← funext (crudeQ_eq I c A P Y ς ζ R kc τ ψ)]
  exact hh

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {π : Law Ω}
  {I₀ : Ω → Region .d3 L} {c : Ω → Sites .d3 L → ι} {A : Ω → Finset ι}
  {P : Ω → Finset (Region .d3 L)} {q : ℕ} {z : Sites .d3 L}
  {ζ R τ Cgeo Cang : ℝ} {ψ : State .d3 L κ}

/-- The rescaled cube inequality, with the concrete choice of the dyadic
cutoff. No unknown constant enters except the geometry and angle constants. -/
theorem gridCube (ha : 0 ≤ Cang) (hτ : 0 < τ)
    (hq : 0 < q) (hqL : q ∣ L) (hz : z ∈ corners .d3 L q)
    (hς : 0 < ς) (hpath : pathConst .d3 * ς ≤ 1/2)
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1) (hzq : ζ * R ≤ (q:ℝ))
    (hR : 3 ≤ R) (hl : 5 ≤ l) (hcut : 1 ≤ ς * ζ * R)
    (hd : 2 ^ dyadicCutoff ς ζ R ∣ L)
    (hlR : sigmaRadius .d3 * (l:ℝ) + 2 ≤ 1/2 * ζ * R)
    (hL : 96 * (3*l) + 8*l + 6 < L)
    (hE : ∀ a, 0 < π.weight a → ∀ x, x ∈ (I₀ a)ᶜ ↔ c a x ∈ A a)
    (hp : ∀ a, 0 < π.weight a → IsCellPartition .d3 l (c a) (A a))
    (hsp : ∀ a, 0 < π.weight a → Paths.HasWallSpacing l (cross (c a)))
    (hP : ∀ a, 0 < π.weight a → (P a : Set (Region .d3 L)).PairwiseDisjoint id)
    (hcard : ∀ a, 0 < π.weight a → ∀ D ∈ P a, l ^ Dim.d3.toNat ≤ D.card)
    (hgeo : SurfaceCellLaw .d3 π I₀ (fun a => cross (c a)) Cgeo ((q:ℝ)/R) R l)
    (hang : AngleMean π I₀ c A P (cube q z) Cang ς ζ ((q:ℝ)/R) R
      (dyadicCutoff ς ζ R) l τ ψ) :
    π.mean (fun a => R ^ 2 * qOn (I₀ a) (c a) (A a) (cube q z) ς ζ R
      (dyadicCutoff ς ζ R) τ (P a) ψ) ≤
      (crudeConst .d3 (constants .d3 Cgeo Cang τ) ς / ((q:ℝ)/R)) *
        (ζ + (1 + readBondConst .d3 1 τ) * crudeErr .d3 R l) *
        (R ^ 2 * kinetic .d3 (enlarged .d3 L q z) ψ +
          occupation .d3 (enlarged .d3 L q z) ψ) := by
  have hs : ς ≤ 1/6 := by
    linarith [mul_le_mul_of_nonneg_right (three_le_pathConst .d3) hς.le]
  have hi := section_inputs Cgeo hl hd (by omega) hς hs hE hp hsp hang
  have hread := readingDecomp_of_cells π ψ hτ (by omega : 1 ≤ l) P hP hcard
  obtain ⟨hlo,hhi⟩ := dyadicCutoff_spec hcut
  have h := Crude.proposition_11_1_gridCube hq hqL hz π I₀ (fun a => cross (c a))
    (constants .d3 Cgeo Cang τ) (constants_valid _ hgeo.C_geo_nonneg ha τ)
    hς (by linarith) hpath hζ hζ' hzq hR (by omega : 1 ≤ l) hlo hhi hlR hL
    _ _ _ hgeo hread hi
  simp only [crudeQ_eq] at h
  exact h

end WeakExchange.CrudeApply
