-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointHotCutEdge
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.JointHotCut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open JointState HotCubes
open HubbardTexture (sq2)
open MeasureTheory
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesIntegral {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L] {I J : Region d L}
    {τ R : ℝ} {P : Finset (Region d L)} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {w ς : ℝ} {kc : ℕ} {P' : Finset (Region d L)} {ι' κ' : Type}
    [Fintype ι'] [DecidableEq ι'] [Fintype κ'] {K H : Type} [Fintype H]
    {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}
    (G : Gluing R w ς kc s r K H) (S : Region d L) (σ : Fin 2)

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → TJConf (Sites d L) → EuclideanSpace ℂ κ}
    {Ξ : TJConf (Sites d L) → EuclideanSpace ℂ κ'}

lemma edge_integral (h : Resolves μ F Ξ) (x y : Sites d L) :
    Integrable (fun ω => edge (F ω) x y) μ ∧
      (∫ ω, edge (F ω) x y ∂μ) = edge Ξ x y := by
  have ha := h.integrable_ordered x y
  have hb := h.integrable_ordered y x
  refine ⟨ha.add hb,?_⟩
  unfold edge
  rw [integral_add ha hb,h.2.2.2.1,h.2.2.2.1]

lemma edge_nonneg (f : TJConf (Sites d L) → EuclideanSpace ℂ κ) (x y : Sites d L) :
    0 ≤ edge f x y := add_nonneg (Crossover.ordCost_nonneg ..) (Crossover.ordCost_nonneg ..)

end

variable {α β : Type} [Fintype α] [Fintype β]
    {old : TJConf (Sites d L) → EuclideanSpace ℂ α}
    {new : TJConf (Sites d L) → EuclideanSpace ℂ β}
    (h₀ : Resolves (Gluing.productMeasure I J τ P P' ι ι') G.wave old)
    (h₁ : Resolves (Gluing.productMeasure I J τ P P' ι ι') (trial G S σ) new)
    {e : Sites d L × Sites d L}

include h₁ in
theorem resolved_zero (he : e ∈ boundary d L I)
    (hz : globalChiS R S e.1 = 0 ∧ globalChiS R S e.2 = 0) :
    edge new e.1 e.2 = 0 := by
  rw [← (edge_integral h₁ e.1 e.2).2]
  simp_rw [fun ω => edge_zero G S σ ω he hz,integral_zero]

include h₀ h₁ in
theorem resolved_le (hτ : 0 < τ) (he : e ∈ boundary d L I) :
    edge new e.1 e.2 ≤ 2 * edge old e.1 e.2 +
      2 * (globalChiS R S e.2 - globalChiS R S e.1)^2 * Exclusion.siteWt s.wave e.2 := by
  have hm := Finset.mem_product.mp (Finset.mem_filter.mp he).1
  let ν := readMeasure I τ P ι
  let ρ := readMeasure J τ P' ι'
  have : SigmaFinite ν := readMeasure_sigma I τ P ι
  have : SigmaFinite ρ := readMeasure_sigma J τ P' ι'
  let wt (ω : ReadPair I J τ P P' ι ι') := density s ω.1 e.2 * r.mass ω.2
  obtain ⟨hi,hd⟩ := integral_density s hτ hm.2
  obtain ⟨hj,hn⟩ := r.normal hτ
  have hw : Integrable wt (ν.prod ρ) := hi.mul_prod hj
  have hw' : (∫ ω, wt ω ∂ν.prod ρ) = Exclusion.siteWt s.wave e.2 := by
    unfold wt
    rw [integral_prod_mul (fun ω => density s ω e.2) r.mass,hd,hn,mul_one]
  obtain ⟨ho,hO⟩ := edge_integral h₀ e.1 e.2
  obtain ⟨ht,hT⟩ := edge_integral h₁ e.1 e.2
  let C := 2 * (globalChiS R S e.2 - globalChiS R S e.1)^2
  have h := integral_mono ht ((ho.const_mul (2:ℝ)).add (hw.const_mul C))
    (fun ω => by
      change edge (trial G S σ ω) e.1 e.2 ≤ 2 * edge (G.wave ω) e.1 e.2 + C * wt ω
      unfold wt
      rw [mul_comm (density s ω.1 e.2)]
      exact edge_le G S σ ω he)
  simp only [Pi.add_apply] at h
  rw [integral_add (ho.const_mul _) (hw.const_mul _),integral_const_mul,integral_const_mul,
    hT,hO] at h
  exact h.trans_eq (congrArg (fun x => 2 * edge old e.1 e.2 + C*x) hw')

/-- The two terms of Section 11 used by an interface bond, after summing over
all readings. The density is that of the original unmeasured wave. -/
def boundaryPrice (R ζ : ℝ) (I Y : Region d L)
    (f : TJConf (Sites d L) → EuclideanSpace ℂ κ)
    (old : TJConf (Sites d L) → EuclideanSpace ℂ α) : ℝ :=
  2 * (∑ e ∈ Crude.boundaryBondsIn d L I Y, edge old e.1 e.2) +
    (2 * (d.toNat : ℝ) * ((9 * Real.pi ^ 2 / 2) / R ^ 2)) *
      (∑ y ∈ Crude.crudeLayer d I Y (5 * ζ * R), Exclusion.siteWt f y)

theorem cold_sum {q : ℕ} (hq : 0 < q) (hdvd : q ∣ L)
    {ζ : ℝ} (hζR : 1 ≤ 5 * ζ * R) (hτ : 0 < τ) {O : Region d L}
    (hloc : ∀ z ∈ corners d L q,
      ((cube q z) ∩ thicken d (10 * w * R) (rim d I ∪ rim d Iᶜ)).Nonempty →
      z ∈ surfaceCubes d q O)
    (qCube BCube : Sites d L → ℝ)
    (ho : Resolves (Gluing.productMeasure I J τ P P' ι ι') G.wave old)
    (hn : Resolves (Gluing.productMeasure I J τ P P' ι ι')
      (trial G (hotBoundary d R q I (hotCubes d q R O qCube BCube)) σ) new) :
    (∑ e ∈ boundary d L I, edge new e.1 e.2) ≤
      ∑ z ∈ coldCubes d q R O qCube BCube, boundaryPrice R ζ I (cube q z) s.wave old := by
  refine interface_attenuated_sum_le hq hdvd G.hR (by linarith [G.hw] : 1 ≤ 10*w)
    hζR hloc qCube BCube (edge_nonneg old)
    (wt_E := Exclusion.siteWt s.wave) (edge_S := edge new) ?_ ?_ ?_
  · exact fun _ => Finset.sum_nonneg fun _ _ => by split <;> positivity
  · exact fun _ he hz => resolved_zero G _ σ hn he hz
  · exact fun _ he => resolved_le G _ σ ho hn hτ he

end WeakExchange.JointHotCut
