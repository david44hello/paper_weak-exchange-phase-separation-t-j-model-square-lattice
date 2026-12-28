-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointHotCutPrice
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.JointHotCut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open JointState HotCubes
open HubbardTexture (sq2)
open MeasureTheory
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesNear {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L] {I J : Region d L}
    {τ R : ℝ} {P : Finset (Region d L)} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {w ς : ℝ} {kc : ℕ} {P' : Finset (Region d L)} {ι' κ' : Type}
    [Fintype ι'] [DecidableEq ι'] [Fintype κ']
    {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}
    (C : CollarData R w ς kc s r) (K : Cells d L R w) (q : ℕ) (H : Region d L)
    (μ : ℝ) (σ : Fin 2)

open Crude CrudeApply.Strip

variable {ζ η : ℝ} {O : Region d L}

def nearHops (R ζ : ℝ) (I : Region d L) {α : Type} [Fintype α]
    (f : TJConf (Sites d L) → EuclideanSpace ℂ α) :=
  hops (nearSurfaceBonds d L I Finset.univ (4*ζ*R)) f

omit [NeZero L] in
lemma scale_bounds (A : SpinScales d L R w ς ζ η kc) (hz : ζ ≤ 1/100) :
    2 ≤ R ∧ 4*ζ+1/R ≤ 1 := by
  have hk : (1:ℝ) ≤ ((2^kc:ℕ):ℝ) := by exact_mod_cast Nat.one_le_pow kc 2 (by decide)
  have hr : 2 ≤ R := by linarith [A.reach]
  have h : 1/R ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hr
  exact ⟨hr,by linarith⟩

variable (hq : 0 < q) (hd : q ∣ L) (A : SpinScales d L R w ς ζ η kc)
    (hz : ζ ≤ 1/100)
    (hloc : ∀ z ∈ corners d L q,
      ((cube q z) ∩ thicken d (10*w*R) (rim d I ∪ rim d Iᶜ)).Nonempty →
        z ∈ surfaceCubes d q O)
    (hs : SectorMixture r.wave)
    (Q B : Sites d L → ℝ)

include hq hd A hz hloc hs in
theorem near_at (ω : ReadPair I J τ P P' ι ι') :
    let H := hotCubes d q R O Q B
    nearHops R ζ I (hotTrial C K q H μ σ ω) ≤ nearConst d *
      ∑ z ∈ coldCubes d q R O Q B, priceAt s r R ζ ς kc (cube q z) ω := by
  intro H
  let D := forced C K q H
  let S := hotBoundary d R q I H
  obtain ⟨hr,hzR⟩ := scale_bounds A hz
  have he : nearHops R ζ I (hotTrial C K q H μ σ ω) =
      r.mass ω.2 * maskedNear D.left D.left R w ζ ς kc S ω.1 := by
    rw [maskedNear,Finset.mul_sum]
    exact Finset.sum_congr rfl fun e he => trial_near (D.glue μ) S σ ω hs hzR he
  rw [he]
  have h := modified_le_cold D.left hq hd hr C.hw A.hζ hz hzR A.hς A.small.le A.divides
    A.upper hloc K Q B ω.1
  refine le_trans (mul_le_mul_of_nonneg_left h (mass_nonneg r ω.2)) ?_
  rw [mul_left_comm,Finset.mul_sum]
  exact le_rfl

include hq hd A hz hloc hs in
theorem near_bound (hτ : 0 < τ) {old new : Output d L}
    (ho : Resolves (Gluing.productMeasure I J τ P P' ι ι') (C.glue μ).wave old)
    (hm : Modification C K q (hotCubes d q R O Q B) μ σ old new) :
    nearHops R ζ I new ≤ nearConst d *
      ∑ z ∈ coldCubes d q R O Q B, qCube s R ζ ς kc q z := by
  let U := coldCubes d q R O Q B
  let ν := Gluing.productMeasure I J τ P P' ι ι'
  have hi (z : Sites d L) (_ : z ∈ U) :
      Integrable (priceAt s r R ζ ς kc (cube q z)) ν :=
    (price_int (C.glue μ) hs (scale_bounds A hz).2 ho hτ _).1
  obtain ⟨ht,ht'⟩ := hops_int hm.resolves (nearSurfaceBonds d L I Finset.univ (4*ζ*R))
  have hv : Integrable (fun ω => ∑ z ∈ U, priceAt s r R ζ ς kc (cube q z) ω) ν :=
    integrable_finsetSum _ hi
  have hh := integral_mono ht (hv.const_mul (nearConst d))
    (near_at C K q μ σ hq hd A hz hloc hs Q B)
  rw [ht',integral_const_mul,integral_finsetSum U hi] at hh
  exact hh.trans_eq (congrArg (nearConst d * ·) (Finset.sum_congr rfl fun z _ =>
    price_cube s r hτ R ζ ς kc q z))

lemma price_bound (R ζ : ℝ) (I Y : Region d L) (f : TJConf (Sites d L) → EuclideanSpace ℂ κ)
    (old : Output d L) :
    boundaryPrice R ζ I Y f old ≤ nearConst d * physicalQ R ζ I Y f old := by
  rw [boundaryPrice,physicalQ,mul_add]
  refine add_le_add ?_ ?_
  · have hb : 0 ≤ hops (boundaryBondsIn d L I Y) old :=
      Finset.sum_nonneg fun _ _ => edge_nonneg ..
    exact (mul_le_mul_of_nonneg_right (show 2 ≤ nearConst d from le_max_left _ _) hb).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
        (Finset.sum_nonneg fun _ _ => edge_nonneg ..)) (nearConst_nn d))
  · rw [show 2 * (d.toNat:ℝ) * ((9 * Real.pi ^ 2 / 2) / R ^ 2) =
        (9 * (d.toNat:ℝ) * Real.pi ^ 2) / R^2 by ring,div_mul_eq_mul_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> positivity))
      (sq_nonneg R)

include hq hd A hz hloc hs in
/-- Both strip and interface of the actual modified wave are charged only to
the cold cubes of the original expected price. -/
theorem strip_bound (hτ : 0 < τ) {old new : Output d L}
    (ho : Resolves (Gluing.productMeasure I J τ P P' ι ι') (C.glue μ).wave old)
    (hm : Modification C K q (hotCubes d q R O Q B) μ σ old new) :
    nearHops R ζ I new + hops (boundary d L I) new ≤
      2 * nearConst d * ∑ z ∈ coldCubes d q R O Q B, qCube s R ζ ς kc q z := by
  have hn := near_bound C K q μ σ hq hd A hz hloc hs Q B hτ ho hm
  rw [mul_assoc,two_mul]
  refine add_le_add hn ((boundary_estimate C K q μ σ hq hd
    (by linarith [A.thick] : 1 ≤ 5*ζ*R) hloc Q B hm).trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have he := qCube_eq (C.glue μ) hs (scale_bounds A hz).2 ho hτ q z
  change qCube s R ζ ς kc q z = physicalQ R ζ I (cube q z) s.wave old at he
  rw [he]
  exact price_bound ..

end WeakExchange.JointHotCut
