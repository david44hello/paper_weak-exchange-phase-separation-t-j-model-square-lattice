-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointHotCutArea
public import WeakExchange.JointSideData
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.JointHotCut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open JointState HotCubes
open HubbardCoexistence.Phys.Measurement Reading

section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- One coordinate of the isometry, indexed by the recorded set of removed holes. -/
def branch (σ : Fin 2) (θ : V → ℝ) (A : Finset V) : Amp V →L[ℂ] Amp V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun φ => WithLp.toLp 2 fun η =>
        if ValidRemoval σ A η then
          ((remSign (stdSign V) A η * remWeight θ A η : ℝ) : ℂ) * φ (unfillHoles A η)
        else 0
      map_add' := fun φ ψ => by
        ext η
        by_cases h : ValidRemoval σ A η <;> simp [h,mul_add]
      map_smul' := fun c φ => by
        ext η
        by_cases h : ValidRemoval σ A η <;> simp [h,mul_left_comm] }

lemma branch_apply (σ : Fin 2) (θ : V → ℝ) (A : Finset V) (φ : Amp V) (η : TJConf V) :
    branch σ θ A φ η = if ValidRemoval σ A η then
      ((remSign (stdSign V) A η * remWeight θ A η : ℝ) : ℂ) * φ (unfillHoles A η)
    else 0 := rfl

lemma branch_coord (σ : Fin 2) (θ : V → ℝ) (A : Finset V) {κ : Type} [Fintype κ]
    (f : TJConf V → EuclideanSpace ℂ κ) (i : κ) :
    coordAmp (removeHolesEuclidean (stdSign V) σ θ f) (A,i) =
      branch σ θ A (coordAmp f i) := by
  ext η
  rw [branch_apply]
  change removeHoles (stdSign V) σ θ f η A i = _
  by_cases h : ValidRemoval σ A η <;>
    simp [removeHoles,h,coordAmp,Complex.real_smul]

lemma branch_comm (σ : Fin 2) (θ : V → ℝ) (A : Finset V)
    (i : V) (hi : i ∉ A) (j : V) (hj : j ∉ A) :
    Commute (branch σ θ A) (sing i j) := by
  rw [commute_iff_eq]
  ext φ η
  change branch σ θ A (sing i j φ) η = sing i j (branch σ θ A φ) η
  have hv : ValidRemoval σ A (swapAt i j η) ↔ ValidRemoval σ A η := by
    unfold ValidRemoval
    refine forall₂_congr fun z hz => ?_
    rw [Crossover.swapAt_of_ne (show z ≠ i from fun h => hi (h ▸ hz))
      (show z ≠ j from fun h => hj (h ▸ hz))]
  have hu : unfillHoles A (swapAt i j η) = swapAt i j (unfillHoles A η) := by
    funext z
    by_cases hzi : z = i
    · subst z; simp [unfillHoles,hi,hj,Exclusion.swapAt_left]
    by_cases hzj : z = j
    · subst z; simp [unfillHoles,hi,hj,Exclusion.swapAt_right]
    simp [unfillHoles,Crossover.swapAt_of_ne hzi hzj]
  have h₁ : unfillHoles A η i = η i := ite_eq_right hi
  have h₂ : unfillHoles A η j = η j := ite_eq_right hj
  simp only [sing_apply,branch_apply,hv,hu,h₁,h₂]
  by_cases h : η i ≠ none ∧ η j ≠ none
  · have hh := Crossover.holes_swapAt h.1 h.2
    by_cases ha : ValidRemoval σ A η <;> simp [h,ha,remSign,remWeight,hh]
    ring
  · simp [h]

end

local instance instDecidableEqSites {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L] {I J : Region d L}
    {τ R : ℝ} {P : Finset (Region d L)} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Change the interior wave, retaining the very same cells, measurements and masks. -/
def removed (s : Side I τ P ι κ) (R : ℝ) (S : Region d L) (σ : Fin 2) :
    Side I τ P ι (Finset (Sites d L) × κ) where
  nonempty := s.nonempty
  outside := s.outside
  disjoint := s.disjoint
  cell := s.cell
  wave := removeHolesEuclidean (stdSign _) σ (thetaS d R S I) s.wave
  unit := (removeHolesEuclidean_observables_eq d R 0 I σ (thetaS d R S I) s.wave).1.trans s.unit
  g := s.g
  gp := s.gp
  bound := s.bound
  meas := s.meas

omit [NeZero L] in
lemma zero_branch {V : Type} [Fintype V] [DecidableEq V] {U A : Finset V} (σ : Fin 2)
    {θ : V → ℝ} (hθ : ∀ z, z ∉ U → θ z = 0) (hA : ¬ A ⊆ U) (φ : Amp V) :
    branch σ θ A φ = 0 := by
  ext η
  obtain ⟨z,hz,hu⟩ := Finset.not_subset.mp hA
  have hp : ∏ x ∈ A, Real.sin (θ x) = 0 :=
    Finset.prod_eq_zero hz (by rw [hθ z hu,Real.sin_zero])
  simp [branch_apply,remWeight,hp]

omit [Fintype ι] [DecidableEq ι] in
theorem read_removed (s : Side I τ P ι κ) (R : ℝ) (S : Region d L) (σ : Fin 2)
    (ω : ReadOutcome d L τ P) :
    readWave d τ P ω (removed s R S σ).wave =
      removeHolesEuclidean (stdSign _) σ (thetaS d R S I) (readWave d τ P ω s.wave) := by
  funext η
  ext ⟨A,i⟩
  let θ := thetaS d R S I
  have he : Commute (branch σ θ A) (LocalReading.smoothOp τ P ω) := by
    by_cases hA : A ⊆ I
    · exact LocalReading.smoothOp_comm s.disjoint s.outside _
        (fun x hx y hy => branch_comm σ θ A x (fun h => Finset.mem_compl.mp hx (hA h))
          y (fun h => Finset.mem_compl.mp hy (hA h))) ω
    · have hz : branch σ θ A = 0 := by
        apply ContinuousLinearMap.ext
        intro φ
        exact zero_branch σ (θ := θ) (fun z hz => ite_eq_right hz) hA φ
      rw [hz]
      exact Commute.zero_left _
  change coordAmp (readWave d τ P ω (removeHolesEuclidean (stdSign _) σ θ s.wave)) (A,i) η =
    coordAmp (removeHolesEuclidean (stdSign _) σ θ (readWave d τ P ω s.wave)) (A,i) η
  rw [coordAmp_readWave,branch_coord,branch_coord,coordAmp_readWave]
  exact congrArg (fun F : Amp (Sites d L) →L[ℂ] Amp (Sites d L) => F (coordAmp s.wave i) η)
    he.eq.symm

end WeakExchange.JointHotCut
