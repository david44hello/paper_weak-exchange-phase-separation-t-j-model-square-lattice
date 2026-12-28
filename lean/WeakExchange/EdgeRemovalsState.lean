-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.EdgeRemovalsCutoff
public import WeakExchange.Cut
public import HubbardCoexistence.Phys.Crossover.Singlet
import Mathlib

/-!
# Vacancy-gauge hole removal state and explicit discrete cutoff cost

Constructs the hole-removal transformation `f ↦ f^S` of Section 14.1 directly on
real Hilbert-space valued amplitudes over vacancy-gauge configurations `TJConf V`,
by adjoining the finite-dimensional purifying factor indexed by the set of removed
hole positions and inserting a fixed electron spin at each removed vacancy.

Proves exact norm preservation, exact site-vacancy weight reduction, singlet
monotonicity, support bounds on removed sites, the exact `ordCost` identity,
and the explicit discrete kinetic and surface/grand energy cutoff inequalities.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open HubbardCoexistence HubbardCoexistence.Phys
open scoped BigOperators InnerProductSpace

/-! ### Filling and unfilling removed vacancies -/

section GeneralGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A configuration `η` can arise with removed-hole set `A` and inserted spin `σ₀`
precisely when every site of `A` carries `some σ₀`. -/
def ValidRemoval (σ₀ : Fin 2) (A : Finset V) (η : TJConf V) : Prop :=
  ∀ z ∈ A, η z = some σ₀

instance (σ₀ : Fin 2) (A : Finset V) (η : TJConf V) : Decidable (ValidRemoval σ₀ A η) := by
  unfold ValidRemoval; infer_instance

/-- Fill each site of `A` with an electron of spin `σ₀`. -/
def fillHoles (σ₀ : Fin 2) (A : Finset V) (ξ : TJConf V) : TJConf V :=
  fun v => if v ∈ A then some σ₀ else ξ v

/-- Restore vacancies at the sites of `A`. -/
def unfillHoles (A : Finset V) (η : TJConf V) : TJConf V :=
  fun v => if v ∈ A then none else η v

omit [Fintype V] in
lemma validRemoval_fillHoles (σ₀ : Fin 2) (A : Finset V) (ξ : TJConf V) :
    ValidRemoval σ₀ A (fillHoles σ₀ A ξ) := by
  intro z hz
  simp [fillHoles, hz]

lemma subset_holes_unfillHoles (A : Finset V) (η : TJConf V) :
    A ⊆ holes (unfillHoles A η) := by
  intro z hz
  simp [holes, unfillHoles, hz]

lemma unfillHoles_fillHoles (σ₀ : Fin 2) {A : Finset V} {ξ : TJConf V} (hA : A ⊆ holes ξ) :
    unfillHoles A (fillHoles σ₀ A ξ) = ξ := by
  funext v
  by_cases hv : v ∈ A
  · have hnone : ξ v = none := (Exclusion.mem_holes.mp (hA hv))
    simp [unfillHoles, hv, hnone]
  · simp [unfillHoles, fillHoles, hv]

omit [Fintype V] in
lemma fillHoles_unfillHoles {σ₀ : Fin 2} {A : Finset V} {η : TJConf V}
    (hη : ValidRemoval σ₀ A η) :
    fillHoles σ₀ A (unfillHoles A η) = η := by
  funext v
  by_cases hv : v ∈ A
  · simp [fillHoles, hv, hη v hv]
  · simp [fillHoles, unfillHoles, hv]

lemma holes_fillHoles (σ₀ : Fin 2) (A : Finset V) (ξ : TJConf V) :
    holes (fillHoles σ₀ A ξ) = holes ξ \ A := by
  ext v
  simp only [Finset.mem_sdiff, Exclusion.mem_holes, fillHoles]
  by_cases hv : v ∈ A <;> simp [hv]

lemma holes_unfillHoles (A : Finset V) (η : TJConf V) :
    holes (unfillHoles A η) = holes η ∪ A := by
  ext v
  simp only [Finset.mem_union, Exclusion.mem_holes, unfillHoles]
  by_cases hv : v ∈ A <;> simp [hv]

omit [DecidableEq V] in
lemma disjoint_holes_of_validRemoval {σ₀ : Fin 2} {A : Finset V} {η : TJConf V}
    (hη : ValidRemoval σ₀ A η) : Disjoint A (holes η) := by
  rw [Finset.disjoint_left]
  intro z hz hzh
  have h1 := hη z hz
  have h2 := Exclusion.mem_holes.mp hzh
  rw [h1] at h2
  exact Option.some_ne_none _ h2

/-- Reindexing sums over `ValidRemoval σ₀ A η` to sums over original configurations `ξ`
with `A ⊆ holes ξ`. -/
lemma sum_validRemoval_eq (σ₀ : Fin 2) (A : Finset V) (F : TJConf V → ℝ) :
    (∑ η : TJConf V, if ValidRemoval σ₀ A η then F η else 0) =
      ∑ ξ : TJConf V, if A ⊆ holes ξ then F (fillHoles σ₀ A ξ) else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun η _ => unfillHoles A η) (fun ξ _ => fillHoles σ₀ A ξ)
    ?_ ?_ ?_ ?_ ?_
  · intro η hη
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, subset_holes_unfillHoles A η⟩
  · intro ξ hξ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, validRemoval_fillHoles σ₀ A ξ⟩
  · intro η hη
    exact fillHoles_unfillHoles (Finset.mem_filter.mp hη).2
  · intro ξ hξ
    exact unfillHoles_fillHoles σ₀ (Finset.mem_filter.mp hξ).2
  · intro η hη
    rw [fillHoles_unfillHoles (Finset.mem_filter.mp hη).2]

/-! ### Powerset trigonometric partition of unity -/

omit [Fintype V] in
lemma sum_powerset_sin_cos_sq (ϑ : V → ℝ) (X : Finset V) :
    ∑ A ∈ X.powerset,
      ((∏ z ∈ A, Real.sin (ϑ z)) * (∏ w ∈ X \ A, Real.cos (ϑ w))) ^ 2 = 1 := by
  induction X using Finset.induction_on with
  | empty => simp
  | @insert a X ha ih =>
    rw [Finset.powerset_insert]
    have hdisj : Disjoint X.powerset (X.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro A hA himg
      rcases Finset.mem_image.mp himg with ⟨B, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hA (Finset.mem_insert_self a B))
    have hinj : Set.InjOn (insert a) (X.powerset : Set (Finset V)) := by
      intro B₁ hB₁ B₂ hB₂ heq
      have h1 : a ∉ B₁ := fun h => ha (Finset.mem_powerset.mp hB₁ h)
      have h2 : a ∉ B₂ := fun h => ha (Finset.mem_powerset.mp hB₂ h)
      have := congrArg (fun S : Finset V => S.erase a) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    rw [Finset.sum_union hdisj, Finset.sum_image hinj]
    have hleft :
        ∑ A ∈ X.powerset,
          ((∏ z ∈ A, Real.sin (ϑ z)) * (∏ w ∈ insert a X \ A, Real.cos (ϑ w))) ^ 2 =
        Real.cos (ϑ a) ^ 2 *
          ∑ A ∈ X.powerset,
            ((∏ z ∈ A, Real.sin (ϑ z)) * (∏ w ∈ X \ A, Real.cos (ϑ w))) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA => ?_
      have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
      have hsdiff : insert a X \ A = insert a (X \ A) := by
        ext v; by_cases hva : v = a <;> simp [hva, haA]
      have haXA : a ∉ X \ A := by simp [ha]
      rw [hsdiff, Finset.prod_insert haXA]
      ring
    have hright :
        ∑ A ∈ X.powerset,
          ((∏ z ∈ insert a A, Real.sin (ϑ z)) *
            (∏ w ∈ insert a X \ insert a A, Real.cos (ϑ w))) ^ 2 =
        Real.sin (ϑ a) ^ 2 *
          ∑ A ∈ X.powerset,
            ((∏ z ∈ A, Real.sin (ϑ z)) * (∏ w ∈ X \ A, Real.cos (ϑ w))) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA => ?_
      have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
      have hsdiff : insert a X \ insert a A = X \ A := by
        ext v; by_cases hva : v = a <;> simp [hva, ha]
      rw [Finset.prod_insert haA, hsdiff]
      ring
    rw [hleft, hright, ih, mul_one, mul_one, Real.cos_sq_add_sin_sq]

/-! ### Fermionic gauge sign and amplitude for hole removal -/

/-- Fermionic vacancy-gauge sign reconciling `holeSign` on `holes η ∪ A` with `holes η`. -/
def remSign (s : SignRule V) (A : Finset V) (η : TJConf V) : ℝ :=
  ∏ z ∈ A, ∏ w ∈ holes η, s.sgn z w

/-- Product of `sin ϑ` on removed vacancies `A` and `cos ϑ` on retained vacancies `holes η`. -/
def remWeight (ϑ : V → ℝ) (A : Finset V) (η : TJConf V) : ℝ :=
  (∏ z ∈ A, Real.sin (ϑ z)) * (∏ w ∈ holes η, Real.cos (ϑ w))

omit [DecidableEq V] in
lemma remSign_sq_eq_one (s : SignRule V) (A : Finset V) (η : TJConf V) :
    remSign s A η * remSign s A η = 1 := by
  unfold remSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun z _ => ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun w _ => s.sq_one z w

lemma holes_swapAt_of_hole_occ {x y : V} {η : TJConf V} (hx : η x = none) (hy : η y ≠ none) :
    holes (swapAt x y η) = insert y ((holes η).erase x) := by
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  ext v
  by_cases hvx : v = x
  · subst hvx
    simp [holes, Exclusion.swapAt_left, hy, hxy]
  by_cases hvy : v = y
  · subst hvy
    simp [holes, Exclusion.swapAt_right, hx]
  simp [holes, Crossover.swapAt_of_ne hvx hvy, hvx, hvy]

lemma remSign_swapAt_mul (s : SignRule V) {σ₀ : Fin 2} {A : Finset V} {x y : V} {η : TJConf V}
    (hη : ValidRemoval σ₀ A η) (hx : η x = none) (hy : η y ≠ none) :
    remSign s A (swapAt x y η) * remSign s A η * holeSign s x y η =
      holeSign s x y (unfillHoles A η) := by
  have hxH : x ∈ holes η := Exclusion.mem_holes.mpr hx
  have hyH : y ∉ holes η := fun h => hy (Exclusion.mem_holes.mp h)
  have hyE : y ∉ (holes η).erase x := fun h => hyH (Finset.mem_of_mem_erase h)
  have hdisj : Disjoint (holes η) A := (disjoint_holes_of_validRemoval hη).symm
  have hxA : x ∉ A := Finset.disjoint_left.mp hdisj hxH
  have hdisjE : Disjoint ((holes η).erase x) A :=
    hdisj.mono_left (Finset.erase_subset x (holes η))
  have herase : (holes (unfillHoles A η)).erase x = (holes η).erase x ∪ A := by
    rw [holes_unfillHoles]
    ext v
    by_cases hv : v = x <;> simp [hv, hxA]
  have hrem : remSign s A (swapAt x y η) * remSign s A η =
      ∏ z ∈ A, s.sgn z x * s.sgn z y := by
    unfold remSign
    rw [holes_swapAt_of_hole_occ hx hy, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun z _ => ?_
    rw [Finset.prod_insert hyE, ← Finset.mul_prod_erase (holes η) (fun w => s.sgn z w) hxH]
    have hP : (∏ w ∈ (holes η).erase x, s.sgn z w) *
        (∏ w ∈ (holes η).erase x, s.sgn z w) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun w _ => s.sq_one z w
    linear_combination (s.sgn z y * s.sgn z x) * hP
  rw [hrem, mul_comm _ (holeSign s x y η)]
  unfold holeSign
  rw [herase, Finset.prod_union hdisjE]

/-- Purifying target space recording the finite set of removed hole positions. -/
abbrev RemovedAmp (V H : Type*) [Fintype V] [DecidableEq V] [NormedAddCommGroup H] : Type _ :=
  PiLp 2 (fun _ : Finset V => H)

/-- The hole-removal state transformation `f ↦ f^S` of Section 14.1 on `TJConf V → H`. -/
def removeHoles (s : SignRule V) (σ₀ : Fin 2) (ϑ : V → ℝ)
    (f : TJConf V → H) (η : TJConf V) : RemovedAmp V H :=
  WithLp.toLp 2 fun A =>
    if ValidRemoval σ₀ A η then
      (remSign s A η * remWeight ϑ A η) • f (unfillHoles A η)
    else 0

/-! ### Support and bounded number of removed sites -/

lemma removeHoles_apply_eq_zero_of_not_subset {s : SignRule V} {σ₀ : Fin 2} {ϑ : V → ℝ}
    {U : Finset V} (hU : ∀ z, z ∉ U → Real.sin (ϑ z) = 0)
    (f : TJConf V → H) (η : TJConf V) {A : Finset V} (hA : ¬ A ⊆ U) :
    removeHoles s σ₀ ϑ f η A = 0 := by
  obtain ⟨z, hzA, hzU⟩ := Finset.not_subset.mp hA
  have hw : remWeight ϑ A η = 0 := by
    unfold remWeight
    rw [Finset.prod_eq_zero hzA (hU z hzU), zero_mul]
  simp [removeHoles, hw]

lemma card_removed_le_of_nonzero {s : SignRule V} {σ₀ : Fin 2} {ϑ : V → ℝ}
    {U : Finset V} (hU : ∀ z, z ∉ U → Real.sin (ϑ z) = 0)
    {f : TJConf V → H} {η : TJConf V} {A : Finset V}
    (h : removeHoles s σ₀ ϑ f η A ≠ 0) :
    A ⊆ U ∧ A.card ≤ U.card := by
  have hsub : A ⊆ U := by
    by_contra hns
    exact h (removeHoles_apply_eq_zero_of_not_subset hU f η hns)
  exact ⟨hsub, Finset.card_le_card hsub⟩

lemma removeHoles_eq_zero_of_cos_zero {s : SignRule V} {σ₀ : Fin 2} {ϑ : V → ℝ}
    (f : TJConf V → H) {η : TJConf V} {w : V} (hw : w ∈ holes η)
    (hcos : Real.cos (ϑ w) = 0) :
    removeHoles s σ₀ ϑ f η = 0 := by
  ext A
  have hrw : remWeight ϑ A η = 0 := by
    unfold remWeight
    rw [Finset.prod_eq_zero hw hcos, mul_zero]
  simp [removeHoles, hrw]

/-- All holes in `{w | cos (ϑ w) = 0}` (in particular `{x ∈ I : v(x) ≤ 3}`) are removed. -/
theorem suppOn_disjoint_of_removeHoles (s : SignRule V) (σ₀ : Fin 2) (ϑ : V → ℝ)
    {Z : Finset V} (hZ : ∀ w ∈ Z, Real.cos (ϑ w) = 0) (f : TJConf V → H) :
    SuppOn (fun η => Disjoint (holes η) Z) (removeHoles s σ₀ ϑ f) := by
  intro η hnd
  rw [Finset.not_disjoint_iff] at hnd
  obtain ⟨w, hw1, hw2⟩ := hnd
  exact removeHoles_eq_zero_of_cos_zero f hw1 (hZ w hw2)

/-! ### Norm, site vacancy weights, and singlet monotonicity -/

lemma norm_removeHoles_apply_sq (s : SignRule V) (σ₀ : Fin 2) (ϑ : V → ℝ)
    (f : TJConf V → H) (η : TJConf V) (A : Finset V) :
    ‖removeHoles s σ₀ ϑ f η A‖ ^ 2 =
      if ValidRemoval σ₀ A η then (remWeight ϑ A η) ^ 2 * ‖f (unfillHoles A η)‖ ^ 2 else 0 := by
  simp only [removeHoles]
  split_ifs with h
  · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow,
      sq (remSign s A η), remSign_sq_eq_one, one_mul]
  · simp

theorem nsq_removeHoles (s : SignRule V) (σ₀ : Fin 2) (ϑ : V → ℝ) (f : TJConf V → H) :
    nsq (removeHoles s σ₀ ϑ f) = nsq f := by
  unfold nsq
  simp_rw [PiLp.norm_sq_eq_of_L2, norm_removeHoles_apply_sq]
  rw [Finset.sum_comm]
  simp_rw [sum_validRemoval_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  have hsub : (∑ A : Finset V, if A ⊆ holes ξ then
      (remWeight ϑ A (fillHoles σ₀ A ξ)) ^ 2 * ‖f (unfillHoles A (fillHoles σ₀ A ξ))‖ ^ 2 else 0) =
      (∑ A ∈ (holes ξ).powerset,
        ((∏ z ∈ A, Real.sin (ϑ z)) * (∏ w ∈ holes ξ \ A, Real.cos (ϑ w))) ^ 2) * ‖f ξ‖ ^ 2 := by
    rw [Finset.sum_mul, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun A : Finset V => A ⊆ holes ξ) = (holes ξ).powerset := by
      ext A; simp [Finset.mem_powerset]
    rw [hfilt]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hA' : A ⊆ holes ξ := Finset.mem_powerset.mp hA
    rw [unfillHoles_fillHoles σ₀ hA']
    simp [remWeight, holes_fillHoles]
  rw [hsub, sum_powerset_sin_cos_sq, one_mul]

theorem siteWt_removeHoles (s : SignRule V) (σ₀ : Fin 2) (ϑ : V → ℝ)
    (f : TJConf V → H) (x : V) :
    Exclusion.siteWt (removeHoles s σ₀ ϑ f) x =
      Real.cos (ϑ x) ^ 2 * Exclusion.siteWt f x := by
  unfold Exclusion.siteWt
  simp_rw [PiLp.norm_sq_eq_of_L2, norm_removeHoles_apply_sq]
  have hite : ∀ η : TJConf V,
      (if η x = none then ∑ A : Finset V,
        (if ValidRemoval σ₀ A η then (remWeight ϑ A η) ^ 2 * ‖f (unfillHoles A η)‖ ^ 2 else 0)
       else 0) =
      ∑ A : Finset V, if ValidRemoval σ₀ A η then
        (if η x = none then (remWeight ϑ A η) ^ 2 * ‖f (unfillHoles A η)‖ ^ 2 else 0) else 0 := by
    intro η
    by_cases hx : η x = none <;> simp [hx]
  simp_rw [hite]
  rw [Finset.sum_comm]
  simp_rw [sum_validRemoval_eq]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  by_cases hx : ξ x = none
  · have hxH : x ∈ holes ξ := Exclusion.mem_holes.mpr hx
    simp only [hx, ite_true]
    have hsum :
        (∑ A : Finset V, if A ⊆ holes ξ then
          (if fillHoles σ₀ A ξ x = none then
            (remWeight ϑ A (fillHoles σ₀ A ξ)) ^ 2 *
              ‖f (unfillHoles A (fillHoles σ₀ A ξ))‖ ^ 2 else 0) else 0) =
        Real.cos (ϑ x) ^ 2 *
          (∑ A ∈ ((holes ξ).erase x).powerset,
            ((∏ z ∈ A, Real.sin (ϑ z)) *
              (∏ w ∈ ((holes ξ).erase x) \ A, Real.cos (ϑ w))) ^ 2) * ‖f ξ‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_filter]
      have hcond : ∀ A : Finset V,
          (A ⊆ holes ξ ∧ fillHoles σ₀ A ξ x = none) ↔ A ∈ ((holes ξ).erase x).powerset := by
        intro A
        rw [Finset.mem_powerset, Finset.subset_erase]
        by_cases hxA : x ∈ A <;> simp [fillHoles, hxA, hx]
      calc (∑ A ∈ Finset.univ.filter (fun A => A ⊆ holes ξ),
            if fillHoles σ₀ A ξ x = none then
              (remWeight ϑ A (fillHoles σ₀ A ξ)) ^ 2 *
                ‖f (unfillHoles A (fillHoles σ₀ A ξ))‖ ^ 2 else 0)
          = ∑ A ∈ Finset.univ.filter (fun A => A ⊆ holes ξ ∧ fillHoles σ₀ A ξ x = none),
              (remWeight ϑ A (fillHoles σ₀ A ξ)) ^ 2 *
                ‖f (unfillHoles A (fillHoles σ₀ A ξ))‖ ^ 2 := by
            rw [← Finset.sum_filter, Finset.filter_filter]
        _ = _ := by
            have hfilt : Finset.univ.filter (fun A => A ⊆ holes ξ ∧ fillHoles σ₀ A ξ x = none) =
                ((holes ξ).erase x).powerset := by
              ext A; simp [hcond]
            rw [hfilt]
            refine Finset.sum_congr rfl fun A hA => ?_
            obtain ⟨hAsub, hxA⟩ := Finset.subset_erase.mp (Finset.mem_powerset.mp hA)
            rw [unfillHoles_fillHoles σ₀ hAsub]
            have hsdiff : holes ξ \ A = insert x (((holes ξ).erase x) \ A) := by
              ext v
              by_cases hv : v = x <;> simp [hv, hxH, hxA]
            have hxnot : x ∉ ((holes ξ).erase x) \ A := by simp
            simp only [remWeight, holes_fillHoles, hsdiff, Finset.prod_insert hxnot]
            ring
    rw [hsum, sum_powerset_sin_cos_sq, mul_one]
  · simp only [hx, ite_false, mul_zero]
    refine Finset.sum_eq_zero fun A _ => ?_
    by_cases hA : A ⊆ holes ξ
    · have hxA : x ∉ A := fun h => hx (Exclusion.mem_holes.mp (hA h))
      simp [hA, fillHoles, hxA, hx]
    · simp [hA]

omit [Fintype V] in
private lemma validRemoval_swapAt_iff {σ₀ : Fin 2} {A : Finset V} {i j : V}
    (hi : i ∉ A) (hj : j ∉ A) (η : TJConf V) :
    ValidRemoval σ₀ A (swapAt i j η) ↔ ValidRemoval σ₀ A η := by
  unfold ValidRemoval
  refine forall₂_congr fun z hz => ?_
  have hzi : z ≠ i := fun h => hi (h ▸ hz)
  have hzj : z ≠ j := fun h => hj (h ▸ hz)
  rw [Crossover.swapAt_of_ne hzi hzj]

omit [Fintype V] in
private lemma unfillHoles_swapAt {A : Finset V} {i j : V}
    (hi : i ∉ A) (hj : j ∉ A) (η : TJConf V) :
    unfillHoles A (swapAt i j η) = swapAt i j (unfillHoles A η) := by
  funext v
  by_cases hvA : v ∈ A
  · have hvi : v ≠ i := fun h => hi (h ▸ hvA)
    have hvj : v ≠ j := fun h => hj (h ▸ hvA)
    simp [unfillHoles, hvA, Crossover.swapAt_of_ne hvi hvj]
  · by_cases hvi : v = i
    · subst hvi; simp [unfillHoles, hi, hj, Exclusion.swapAt_left]
    · by_cases hvj : v = j
      · subst hvj; simp [unfillHoles, hi, hj, Exclusion.swapAt_right]
      · simp [unfillHoles, hvA, Crossover.swapAt_of_ne hvi hvj]

/-- Singlet expectation on any pair of sites does not decrease under `removeHoles`. -/
theorem sngl_le_removeHoles (s : SignRule V) (σ₀ : Fin 2) (ϑ : V → ℝ)
    (f : TJConf V → H) (i j : V) :
    Crossover.sngl i j f ≤ Crossover.sngl i j (removeHoles s σ₀ ϑ f) := by
  unfold Crossover.sngl
  have hterm : ∀ (A : Finset V), i ∉ A → j ∉ A →
      (∑ η : TJConf V, if η i ≠ none ∧ η j ≠ none then
        ‖removeHoles s σ₀ ϑ f (swapAt i j η) A - removeHoles s σ₀ ϑ f η A‖ ^ 2 / 4 else 0) =
      ∑ ξ : TJConf V, if ξ i ≠ none ∧ ξ j ≠ none ∧ A ⊆ holes ξ then
        ((∏ z ∈ A, Real.sin (ϑ z)) * (∏ w ∈ holes ξ \ A, Real.cos (ϑ w))) ^ 2 *
          (‖f (swapAt i j ξ) - f ξ‖ ^ 2 / 4) else 0 := by
    intro A hiA hjA
    have hpt : ∀ η : TJConf V,
        (if η i ≠ none ∧ η j ≠ none then
          ‖removeHoles s σ₀ ϑ f (swapAt i j η) A - removeHoles s σ₀ ϑ f η A‖ ^ 2 / 4 else 0) =
        if ValidRemoval σ₀ A η then
          (if η i ≠ none ∧ η j ≠ none then
            (remWeight ϑ A η) ^ 2 * (‖f (swapAt i j (unfillHoles A η)) - f (unfillHoles A η)‖ ^ 2 / 4)
           else 0)
        else 0 := by
      intro η
      have hvr := validRemoval_swapAt_iff (σ₀ := σ₀) hiA hjA η
      by_cases h1 : ValidRemoval σ₀ A η
      · have h2 : ValidRemoval σ₀ A (swapAt i j η) := hvr.mpr h1
        by_cases hocc : η i ≠ none ∧ η j ≠ none
        · have hh := Crossover.holes_swapAt hocc.1 hocc.2
          have hrs : remSign s A (swapAt i j η) = remSign s A η := by simp [remSign, hh]
          have hrw : remWeight ϑ A (swapAt i j η) = remWeight ϑ A η := by simp [remWeight, hh]
          simp only [h1, ite_true, removeHoles, h2, hrs, hrw,
            unfillHoles_swapAt hiA hjA η, ← smul_sub, norm_smul, mul_pow,
            Real.norm_eq_abs, sq_abs, mul_pow, sq (remSign s A η), remSign_sq_eq_one, one_mul]
          ring
        · simp [h1, hocc]
      · have h2 : ¬ ValidRemoval σ₀ A (swapAt i j η) := fun h => h1 (hvr.mp h)
        simp [h1, h2, removeHoles]
    simp_rw [hpt]
    rw [sum_validRemoval_eq]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    by_cases hA : A ⊆ holes ξ
    · rw [ite_eq_left hA, unfillHoles_fillHoles σ₀ hA]
      have hfi : fillHoles σ₀ A ξ i = ξ i := by simp [fillHoles, hiA]
      have hfj : fillHoles σ₀ A ξ j = ξ j := by simp [fillHoles, hjA]
      simp only [hfi, hfj, hA, and_true, remWeight, holes_fillHoles]
    · simp [hA]
  calc
    _ = ∑ ξ : TJConf V, if ξ i ≠ none ∧ ξ j ≠ none then
          (∑ A ∈ (holes ξ).powerset,
            ((∏ z ∈ A, Real.sin (ϑ z)) * (∏ w ∈ holes ξ \ A, Real.cos (ϑ w))) ^ 2) *
          (‖f (swapAt i j ξ) - f ξ‖ ^ 2 / 4) else 0 := by
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [sum_powerset_sin_cos_sq, one_mul]
    _ = ∑ A ∈ Finset.univ.filter (fun A : Finset V => i ∉ A ∧ j ∉ A),
          ∑ η : TJConf V, if η i ≠ none ∧ η j ≠ none then
            ‖removeHoles s σ₀ ϑ f (swapAt i j η) A - removeHoles s σ₀ ϑ f η A‖ ^ 2 / 4 else 0 := by
      have hcongr :
          ∑ A ∈ Finset.univ.filter (fun A : Finset V => i ∉ A ∧ j ∉ A),
            (∑ η : TJConf V, if η i ≠ none ∧ η j ≠ none then
              ‖removeHoles s σ₀ ϑ f (swapAt i j η) A - removeHoles s σ₀ ϑ f η A‖ ^ 2 / 4 else 0) =
          ∑ A ∈ Finset.univ.filter (fun A : Finset V => i ∉ A ∧ j ∉ A),
            ∑ ξ : TJConf V, if ξ i ≠ none ∧ ξ j ≠ none ∧ A ⊆ holes ξ then
              ((∏ z ∈ A, Real.sin (ϑ z)) * (∏ w ∈ holes ξ \ A, Real.cos (ϑ w))) ^ 2 *
                (‖f (swapAt i j ξ) - f ξ‖ ^ 2 / 4) else 0 := by
        refine Finset.sum_congr rfl fun A hA => ?_
        obtain ⟨_, hiA, hjA⟩ := Finset.mem_filter.mp hA
        exact hterm A hiA hjA
      rw [hcongr, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      by_cases hocc : ξ i ≠ none ∧ ξ j ≠ none
      · rw [ite_eq_left hocc, Finset.sum_mul]
        have hiH : i ∉ holes ξ := fun h => hocc.1 (Exclusion.mem_holes.mp h)
        have hjH : j ∉ holes ξ := fun h => hocc.2 (Exclusion.mem_holes.mp h)
        have hfilt :
            ((Finset.univ.filter fun A : Finset V => i ∉ A ∧ j ∉ A).filter fun A => A ⊆ holes ξ) =
            (holes ξ).powerset := by
          ext A
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
          exact ⟨fun h => h.2, fun h => ⟨⟨fun hi => hiH (h hi), fun hj => hjH (h hj)⟩, h⟩⟩
        symm
        calc (∑ A ∈ Finset.univ.filter (fun A : Finset V => i ∉ A ∧ j ∉ A),
              if ξ i ≠ none ∧ ξ j ≠ none ∧ A ⊆ holes ξ then
                ((∏ z ∈ A, Real.sin (ϑ z)) * (∏ w ∈ holes ξ \ A, Real.cos (ϑ w))) ^ 2 *
                  (‖f (swapAt i j ξ) - f ξ‖ ^ 2 / 4) else 0)
            = ∑ A ∈ Finset.univ.filter (fun A : Finset V => i ∉ A ∧ j ∉ A),
                if A ⊆ holes ξ then
                  ((∏ z ∈ A, Real.sin (ϑ z)) * (∏ w ∈ holes ξ \ A, Real.cos (ϑ w))) ^ 2 *
                    (‖f (swapAt i j ξ) - f ξ‖ ^ 2 / 4) else 0 := by
              refine Finset.sum_congr rfl fun A _ => ?_
              by_cases hA : A ⊆ holes ξ
              · rw [ite_eq_left ⟨hocc.1, hocc.2, hA⟩, ite_eq_left hA]
              · rw [ite_eq_right (fun h => hA h.2.2), ite_eq_right hA]
          _ = ∑ A ∈ (Finset.univ.filter fun A : Finset V => i ∉ A ∧ j ∉ A).filter
                (fun A => A ⊆ holes ξ),
                ((∏ z ∈ A, Real.sin (ϑ z)) * (∏ w ∈ holes ξ \ A, Real.cos (ϑ w))) ^ 2 *
                  (‖f (swapAt i j ξ) - f ξ‖ ^ 2 / 4) := by
              rw [← Finset.sum_filter]
          _ = _ := by rw [hfilt]
      · rw [ite_eq_right hocc]
        symm
        exact Finset.sum_eq_zero fun A _ => ite_eq_right fun h => hocc ⟨h.1, h.2.1⟩
    _ ≤ ∑ A : Finset V, ∑ η : TJConf V, if η i ≠ none ∧ η j ≠ none then
          ‖removeHoles s σ₀ ϑ f (swapAt i j η) A - removeHoles s σ₀ ϑ f η A‖ ^ 2 / 4 else 0 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun A _ _ => ?_
      exact Finset.sum_nonneg fun η _ => by split_ifs <;> positivity
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun η _ => ?_
      split_ifs with hocc
      · rw [PiLp.norm_sq_eq_of_L2, Finset.sum_div]
        rfl
      · simp

/-! ### Exact `ordCost` identity and discrete bond kinetic inequality -/

/-- Exact `ordCost` of `removeHoles` on any distinct pair of sites `(x, y)`. -/
theorem ordCost_removeHoles (s : SignRule V) (σ₀ : Fin 2) (ϑ : V → ℝ)
    (f : TJConf V → H) {x y : V} (hne : x ≠ y) :
    ordCost s x y (removeHoles s σ₀ ϑ f) =
      ∑ ξ : TJConf V, if ξ x = none then
        (if ξ y = none then
          ((Real.cos (ϑ x) ^ 2 + Real.cos (ϑ y) ^ 2) / 2) * ‖f ξ‖ ^ 2
         else
          (1 / 2) * ‖Real.cos (ϑ y) • f (swapAt x y ξ) -
            (holeSign s x y ξ * Real.cos (ϑ x)) • f ξ‖ ^ 2)
      else 0 := by
  let term (A : Finset V) : ℝ :=
    ∑ η : TJConf V, if η x = none then
      (if η y = none then ‖removeHoles s σ₀ ϑ f η A‖ ^ 2
       else (1 / 2) * ‖removeHoles s σ₀ ϑ f (swapAt x y η) A -
         holeSign s x y η • removeHoles s σ₀ ϑ f η A‖ ^ 2)
    else 0
  have hdecomp : ordCost s x y (removeHoles s σ₀ ϑ f) = ∑ A : Finset V, term A := by
    unfold ordCost term
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ => ?_
    by_cases hx : η x = none
    · by_cases hy : η y = none
      · simp [hx, hy, PiLp.norm_sq_eq_of_L2]
      · simp only [hx, hy, ite_true, ite_false]
        rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        rfl
    · simp [hx]
  rw [hdecomp]
  -- Case (1,1): x ∈ A ∧ y ∈ A contributes 0
  have h11 : ∀ A : Finset V, x ∈ A → y ∈ A → term A = 0 := by
    intro A hxA hyA
    refine Finset.sum_eq_zero fun η _ => ?_
    by_cases hx : η x = none
    · have hnv1 : ¬ ValidRemoval σ₀ A η := fun h => by
        have := h x hxA; rw [hx] at this; exact Option.some_ne_none σ₀ this.symm
      have hnv2 : ¬ ValidRemoval σ₀ A (swapAt x y η) := fun h => by
        have := h y hyA; rw [Exclusion.swapAt_right, hx] at this; exact Option.some_ne_none σ₀ this.symm
      simp [hx, removeHoles, hnv1, hnv2]
    · simp [hx]
  -- Case (0,0): x ∉ A ∧ y ∉ A
  have h00 : ∀ A : Finset V, x ∉ A → y ∉ A →
      term A = ∑ ξ : TJConf V, if A ⊆ holes ξ ∧ ξ x = none then
        (if ξ y = none then
          Real.cos (ϑ x) ^ 2 * Real.cos (ϑ y) ^ 2 *
            ((∏ z ∈ A, Real.sin (ϑ z)) *
              (∏ w ∈ ((holes ξ \ {x, y}) \ A), Real.cos (ϑ w))) ^ 2 * ‖f ξ‖ ^ 2
         else
          ((∏ z ∈ A, Real.sin (ϑ z)) *
            (∏ w ∈ (((holes ξ).erase x) \ A), Real.cos (ϑ w))) ^ 2 *
          ((1 / 2) * ‖Real.cos (ϑ y) • f (swapAt x y ξ) -
            (holeSign s x y ξ * Real.cos (ϑ x)) • f ξ‖ ^ 2))
      else 0 := by
    intro A hxA hyA
    have hpt : ∀ η : TJConf V,
        (if η x = none then
          (if η y = none then ‖removeHoles s σ₀ ϑ f η A‖ ^ 2
           else (1 / 2) * ‖removeHoles s σ₀ ϑ f (swapAt x y η) A -
             holeSign s x y η • removeHoles s σ₀ ϑ f η A‖ ^ 2)
         else 0) =
        if ValidRemoval σ₀ A η then
          (if η x = none then
            (if η y = none then (remWeight ϑ A η) ^ 2 * ‖f (unfillHoles A η)‖ ^ 2
             else
              ((∏ z ∈ A, Real.sin (ϑ z)) *
                (∏ w ∈ (holes η).erase x, Real.cos (ϑ w))) ^ 2 *
              ((1 / 2) * ‖Real.cos (ϑ y) • f (swapAt x y (unfillHoles A η)) -
                (holeSign s x y (unfillHoles A η) * Real.cos (ϑ x)) •
                  f (unfillHoles A η)‖ ^ 2))
           else 0)
        else 0 := by
      intro η
      have hvr := validRemoval_swapAt_iff (σ₀ := σ₀) hxA hyA η
      by_cases h1 : ValidRemoval σ₀ A η
      · have h2 : ValidRemoval σ₀ A (swapAt x y η) := hvr.mpr h1
        rw [ite_eq_left h1]
        by_cases hx : η x = none
        · rw [ite_eq_left hx, ite_eq_left hx]
          by_cases hy : η y = none
          · rw [ite_eq_left hy, ite_eq_left hy, norm_removeHoles_apply_sq, ite_eq_left h1]
          · rw [ite_eq_right hy, ite_eq_right hy]
            have hxH : x ∈ holes η := Exclusion.mem_holes.mpr hx
            have hyH : y ∉ holes η := fun h => hy (Exclusion.mem_holes.mp h)
            have hyE : y ∉ (holes η).erase x := fun h => hyH (Finset.mem_of_mem_erase h)
            let R₀ := (∏ z ∈ A, Real.sin (ϑ z)) * (∏ w ∈ (holes η).erase x, Real.cos (ϑ w))
            have hrw1 : remWeight ϑ A η = R₀ * Real.cos (ϑ x) := by
              unfold remWeight R₀
              rw [← Finset.mul_prod_erase (holes η) (fun w => Real.cos (ϑ w)) hxH]
              ring
            have hrw2 : remWeight ϑ A (swapAt x y η) = R₀ * Real.cos (ϑ y) := by
              unfold remWeight R₀
              rw [holes_swapAt_of_hole_occ hx hy, Finset.prod_insert hyE]
              ring
            have hsgn := remSign_swapAt_mul s h1 hx hy
            have hsgn2 := remSign_sq_eq_one s A (swapAt x y η)
            let s₁ := remSign s A (swapAt x y η)
            let s₂ := remSign s A η
            have hvec :
                (s₁ * (R₀ * Real.cos (ϑ y))) • f (swapAt x y (unfillHoles A η)) -
                  holeSign s x y η • ((s₂ * (R₀ * Real.cos (ϑ x))) • f (unfillHoles A η)) =
                (s₁ * R₀) • (Real.cos (ϑ y) • f (swapAt x y (unfillHoles A η)) -
                  (holeSign s x y (unfillHoles A η) * Real.cos (ϑ x)) • f (unfillHoles A η)) := by
              rw [smul_sub, smul_smul, smul_smul, smul_smul]
              congr 1
              · congr 1; ring
              · congr 1
                dsimp only [s₁, s₂]
                rw [← hsgn]
                linear_combination (-R₀ * holeSign s x y η * remSign s A η * Real.cos (ϑ x)) * hsgn2
            simp only [removeHoles, h1, h2, ite_true, unfillHoles_swapAt hxA hyA η, hrw1, hrw2]
            change (1 / 2) * ‖(s₁ * (R₀ * Real.cos (ϑ y))) • f (swapAt x y (unfillHoles A η)) -
              holeSign s x y η • ((s₂ * (R₀ * Real.cos (ϑ x))) • f (unfillHoles A η))‖ ^ 2 = _
            rw [hvec, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow,
              sq s₁, hsgn2, one_mul]
            ring
        · simp [hx]
      · have h2 : ¬ ValidRemoval σ₀ A (swapAt x y η) := fun h => h1 (hvr.mp h)
        simp [h1, h2, removeHoles]
    unfold term
    simp_rw [hpt]
    rw [sum_validRemoval_eq]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    by_cases hA : A ⊆ holes ξ
    · rw [ite_eq_left hA, unfillHoles_fillHoles σ₀ hA]
      have hfx : fillHoles σ₀ A ξ x = ξ x := by simp [fillHoles, hxA]
      have hfy : fillHoles σ₀ A ξ y = ξ y := by simp [fillHoles, hyA]
      rw [hfx, hfy]
      by_cases hx : ξ x = none
      · simp only [hA, hx, and_self, ite_true]
        by_cases hy : ξ y = none
        · rw [ite_eq_left hy, ite_eq_left hy]
          have hxH : x ∈ holes ξ \ A := Finset.mem_sdiff.mpr ⟨Exclusion.mem_holes.mpr hx, hxA⟩
          have hyE : y ∈ (holes ξ \ A).erase x :=
            Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_sdiff.mpr ⟨Exclusion.mem_holes.mpr hy, hyA⟩⟩
          have hsdiff : ((holes ξ \ A).erase x).erase y = (holes ξ \ {x, y}) \ A := by
            ext v
            by_cases hvx : v = x <;> by_cases hvy : v = y <;> simp [hvx, hvy]
          unfold remWeight
          rw [holes_fillHoles,
            ← Finset.mul_prod_erase (holes ξ \ A) (fun w => Real.cos (ϑ w)) hxH,
            ← Finset.mul_prod_erase ((holes ξ \ A).erase x) (fun w => Real.cos (ϑ w)) hyE,
            hsdiff]
          ring
        · rw [ite_eq_right hy, ite_eq_right hy, holes_fillHoles]
          have herase : (holes ξ \ A).erase x = (holes ξ).erase x \ A := by
            ext v
            by_cases hvx : v = x <;> simp [hvx]
          rw [herase]
      · simp [hA, hx]
    · simp [hA]
  -- Case (0,1): x ∉ A ∧ y ∈ A
  have h01 : ∀ A : Finset V, x ∉ A → y ∈ A →
      term A = ∑ ξ : TJConf V, if A ⊆ holes ξ ∧ ξ x = none ∧ ξ y = none then
        (1 / 2) * Real.cos (ϑ x) ^ 2 * Real.sin (ϑ y) ^ 2 *
          ((∏ z ∈ A.erase y, Real.sin (ϑ z)) *
            (∏ w ∈ ((holes ξ \ {x, y}) \ A.erase y), Real.cos (ϑ w))) ^ 2 * ‖f ξ‖ ^ 2
      else 0 := by
    intro A hxA hyA
    have hpt : ∀ η : TJConf V,
        (if η x = none then
          (if η y = none then ‖removeHoles s σ₀ ϑ f η A‖ ^ 2
           else (1 / 2) * ‖removeHoles s σ₀ ϑ f (swapAt x y η) A -
             holeSign s x y η • removeHoles s σ₀ ϑ f η A‖ ^ 2)
         else 0) =
        if ValidRemoval σ₀ A η then
          (if η x = none then (1 / 2) * (remWeight ϑ A η) ^ 2 * ‖f (unfillHoles A η)‖ ^ 2 else 0)
        else 0 := by
      intro η
      by_cases hx : η x = none
      · have hnv2 : ¬ ValidRemoval σ₀ A (swapAt x y η) := fun h => by
          have := h y hyA; rw [Exclusion.swapAt_right, hx] at this; exact Option.some_ne_none σ₀ this.symm
        by_cases h1 : ValidRemoval σ₀ A η
        · have hy : η y ≠ none := by rw [h1 y hyA]; exact Option.some_ne_none _
          simp only [hx, hy, h1, ite_true, ite_false]
          have h0 : removeHoles s σ₀ ϑ f (swapAt x y η) A = 0 := by simp [removeHoles, hnv2]
          rw [h0, zero_sub, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
            sq (holeSign s x y η), Exclusion.holeSign_mul_self, one_mul,
            norm_removeHoles_apply_sq, ite_eq_left h1]
          ring
        · simp [hx, h1, hnv2, removeHoles]
      · simp [hx]
    unfold term
    simp_rw [hpt]
    rw [sum_validRemoval_eq]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    by_cases hA : A ⊆ holes ξ
    · rw [ite_eq_left hA, unfillHoles_fillHoles σ₀ hA]
      have hfx : fillHoles σ₀ A ξ x = ξ x := by simp [fillHoles, hxA]
      have hy : ξ y = none := Exclusion.mem_holes.mp (hA hyA)
      rw [hfx]
      by_cases hx : ξ x = none
      · simp only [hA, hx, hy, and_self, ite_true]
        have hxH : x ∈ holes ξ \ A := Finset.mem_sdiff.mpr ⟨Exclusion.mem_holes.mpr hx, hxA⟩
        have hsdiff : (holes ξ \ A).erase x = (holes ξ \ {x, y}) \ A.erase y := by
          ext v
          by_cases hvx : v = x <;> by_cases hvy : v = y <;> simp [hvx, hvy, hyA]
        unfold remWeight
        rw [holes_fillHoles,
          ← Finset.mul_prod_erase A (fun z => Real.sin (ϑ z)) hyA,
          ← Finset.mul_prod_erase (holes ξ \ A) (fun w => Real.cos (ϑ w)) hxH,
          hsdiff]
        ring
      · simp [hA, hx]
    · simp [hA]
  -- Case (1,0): x ∈ A ∧ y ∉ A
  have h10 : ∀ A : Finset V, x ∈ A → y ∉ A →
      term A = ∑ ξ : TJConf V, if A ⊆ holes ξ ∧ ξ x = none ∧ ξ y = none then
        (1 / 2) * Real.sin (ϑ x) ^ 2 * Real.cos (ϑ y) ^ 2 *
          ((∏ z ∈ A.erase x, Real.sin (ϑ z)) *
            (∏ w ∈ ((holes ξ \ {x, y}) \ A.erase x), Real.cos (ϑ w))) ^ 2 * ‖f ξ‖ ^ 2
      else 0 := by
    intro A hxA hyA
    have hswap : term A = ∑ η' : TJConf V, if ValidRemoval σ₀ A η' then
        (if η' y = none then (1 / 2) * (remWeight ϑ A η') ^ 2 * ‖f (unfillHoles A η')‖ ^ 2 else 0)
      else 0 := by
      unfold term
      rw [← (Exclusion.swapEquiv x y).sum_comp]
      refine Finset.sum_congr rfl fun η' _ => ?_
      simp only [Exclusion.swapEquiv, Equiv.coe_fn_mk, Exclusion.swapAt_left,
        Exclusion.swapAt_right, Exclusion.swapAt_swapAt]
      by_cases hy : η' y = none
      · have hnv : ¬ ValidRemoval σ₀ A (swapAt x y η') := fun h => by
          have := h x hxA; rw [Exclusion.swapAt_left, hy] at this; exact Option.some_ne_none σ₀ this.symm
        have h0 : removeHoles s σ₀ ϑ f (swapAt x y η') A = 0 := by simp [removeHoles, hnv]
        by_cases h1 : ValidRemoval σ₀ A η'
        · have hx : η' x ≠ none := by rw [h1 x hxA]; exact Option.some_ne_none _
          simp only [hy, hx, h1, ite_true, ite_false, h0, smul_zero, sub_zero]
          rw [norm_removeHoles_apply_sq, ite_eq_left h1]
          ring
        · have h0' : removeHoles s σ₀ ϑ f η' A = 0 := by simp [removeHoles, h1]
          simp [hy, h1, h0, h0']
      · simp [hy]
    rw [hswap, sum_validRemoval_eq]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    by_cases hA : A ⊆ holes ξ
    · rw [ite_eq_left hA, unfillHoles_fillHoles σ₀ hA]
      have hfy : fillHoles σ₀ A ξ y = ξ y := by simp [fillHoles, hyA]
      have hx : ξ x = none := Exclusion.mem_holes.mp (hA hxA)
      rw [hfy]
      by_cases hy : ξ y = none
      · simp only [hA, hx, hy, and_self, ite_true]
        have hyH : y ∈ holes ξ \ A := Finset.mem_sdiff.mpr ⟨Exclusion.mem_holes.mpr hy, hyA⟩
        have hsdiff : (holes ξ \ A).erase y = (holes ξ \ {x, y}) \ A.erase x := by
          ext v
          by_cases hvx : v = x <;> by_cases hvy : v = y <;> simp [hvx, hvy, hxA]
        unfold remWeight
        rw [holes_fillHoles,
          ← Finset.mul_prod_erase A (fun z => Real.sin (ϑ z)) hxA,
          ← Finset.mul_prod_erase (holes ξ \ A) (fun w => Real.cos (ϑ w)) hyH,
          hsdiff]
        ring
      · simp [hA, hy]
    · simp [hA]
  -- Partition Finset.univ into the four cases on (x ∈ A, y ∈ A)
  let F₀₀ := Finset.univ.filter fun A : Finset V => x ∉ A ∧ y ∉ A
  let F₀₁ := Finset.univ.filter fun A : Finset V => x ∉ A ∧ y ∈ A
  let F₁₀ := Finset.univ.filter fun A : Finset V => x ∈ A ∧ y ∉ A
  let F₁₁ := Finset.univ.filter fun A : Finset V => x ∈ A ∧ y ∈ A
  have hsplit4 : (∑ A : Finset V, term A) =
      (∑ A ∈ F₀₀, term A) + (∑ A ∈ F₀₁, term A) + (∑ A ∈ F₁₀, term A) + (∑ A ∈ F₁₁, term A) := by
    dsimp only [F₀₀, F₀₁, F₁₀, F₁₁]
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A <;> simp [hxA, hyA]
  rw [hsplit4]
  have hs11 : ∑ A ∈ F₁₁, term A = 0 :=
    Finset.sum_eq_zero fun A hA =>
      h11 A (Finset.mem_filter.mp hA).2.1 (Finset.mem_filter.mp hA).2.2
  have hs00 : ∑ A ∈ F₀₀, term A =
      ∑ A ∈ F₀₀, ∑ ξ : TJConf V, if A ⊆ holes ξ ∧ ξ x = none then
        (if ξ y = none then
          Real.cos (ϑ x) ^ 2 * Real.cos (ϑ y) ^ 2 *
            ((∏ z ∈ A, Real.sin (ϑ z)) *
              (∏ w ∈ ((holes ξ \ {x, y}) \ A), Real.cos (ϑ w))) ^ 2 * ‖f ξ‖ ^ 2
         else
          ((∏ z ∈ A, Real.sin (ϑ z)) *
            (∏ w ∈ (((holes ξ).erase x) \ A), Real.cos (ϑ w))) ^ 2 *
          ((1 / 2) * ‖Real.cos (ϑ y) • f (swapAt x y ξ) -
            (holeSign s x y ξ * Real.cos (ϑ x)) • f ξ‖ ^ 2))
      else 0 :=
    Finset.sum_congr rfl fun A hA =>
      h00 A (Finset.mem_filter.mp hA).2.1 (Finset.mem_filter.mp hA).2.2
  have hs01 : ∑ A ∈ F₀₁, term A =
      ∑ A ∈ F₀₁, ∑ ξ : TJConf V, if A ⊆ holes ξ ∧ ξ x = none ∧ ξ y = none then
        (1 / 2) * Real.cos (ϑ x) ^ 2 * Real.sin (ϑ y) ^ 2 *
          ((∏ z ∈ A.erase y, Real.sin (ϑ z)) *
            (∏ w ∈ ((holes ξ \ {x, y}) \ A.erase y), Real.cos (ϑ w))) ^ 2 * ‖f ξ‖ ^ 2
      else 0 :=
    Finset.sum_congr rfl fun A hA =>
      h01 A (Finset.mem_filter.mp hA).2.1 (Finset.mem_filter.mp hA).2.2
  have hs10 : ∑ A ∈ F₁₀, term A =
      ∑ A ∈ F₁₀, ∑ ξ : TJConf V, if A ⊆ holes ξ ∧ ξ x = none ∧ ξ y = none then
        (1 / 2) * Real.sin (ϑ x) ^ 2 * Real.cos (ϑ y) ^ 2 *
          ((∏ z ∈ A.erase x, Real.sin (ϑ z)) *
            (∏ w ∈ ((holes ξ \ {x, y}) \ A.erase x), Real.cos (ϑ w))) ^ 2 * ‖f ξ‖ ^ 2
      else 0 :=
    Finset.sum_congr rfl fun A hA =>
      h10 A (Finset.mem_filter.mp hA).2.1 (Finset.mem_filter.mp hA).2.2
  rw [hs11, add_zero, hs00, hs01, hs10, Finset.sum_comm (s := F₀₀),
    Finset.sum_comm (s := F₀₁), Finset.sum_comm (s := F₁₀),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  by_cases hx : ξ x = none
  · rw [ite_eq_left hx]
    by_cases hy : ξ y = none
    · rw [ite_eq_left hy]
      let B₀ := holes ξ \ {x, y}
      have hxB₀ : x ∉ B₀ := by simp [B₀]
      have hyB₀ : y ∉ B₀ := by simp [B₀]
      have hxH : x ∈ holes ξ := Exclusion.mem_holes.mpr hx
      have hyH : y ∈ holes ξ := Exclusion.mem_holes.mpr hy
      let wB (B : Finset V) : ℝ :=
        ((∏ z ∈ B, Real.sin (ϑ z)) * (∏ w ∈ B₀ \ B, Real.cos (ϑ w))) ^ 2
      have hwsum : ∑ B ∈ B₀.powerset, wB B = 1 := sum_powerset_sin_cos_sq ϑ B₀
      have p00 :
          (∑ A ∈ F₀₀, if A ⊆ holes ξ ∧ ξ x = none then
            (if ξ y = none then Real.cos (ϑ x) ^ 2 * Real.cos (ϑ y) ^ 2 * wB A * ‖f ξ‖ ^ 2
             else ((∏ z ∈ A, Real.sin (ϑ z)) *
               (∏ w ∈ (((holes ξ).erase x) \ A), Real.cos (ϑ w))) ^ 2 *
               ((1 / 2) * ‖Real.cos (ϑ y) • f (swapAt x y ξ) -
                 (holeSign s x y ξ * Real.cos (ϑ x)) • f ξ‖ ^ 2)) else 0) =
          Real.cos (ϑ x) ^ 2 * Real.cos (ϑ y) ^ 2 * (∑ B ∈ B₀.powerset, wB B) * ‖f ξ‖ ^ 2 := by
        have hf00 : (F₀₀.filter fun A => A ⊆ holes ξ) = B₀.powerset := by
          ext A
          simp only [F₀₀, B₀, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_powerset, Finset.subset_sdiff, Finset.disjoint_insert_right,
            Finset.disjoint_singleton_right]
          tauto
        have hcond00 : ∀ A ∈ F₀₀,
            (if A ⊆ holes ξ ∧ ξ x = none then
              (if ξ y = none then Real.cos (ϑ x) ^ 2 * Real.cos (ϑ y) ^ 2 * wB A * ‖f ξ‖ ^ 2
               else ((∏ z ∈ A, Real.sin (ϑ z)) *
                 (∏ w ∈ (((holes ξ).erase x) \ A), Real.cos (ϑ w))) ^ 2 *
                 ((1 / 2) * ‖Real.cos (ϑ y) • f (swapAt x y ξ) -
                   (holeSign s x y ξ * Real.cos (ϑ x)) • f ξ‖ ^ 2)) else 0) =
            if A ⊆ holes ξ then Real.cos (ϑ x) ^ 2 * Real.cos (ϑ y) ^ 2 * wB A * ‖f ξ‖ ^ 2 else 0 :=
          fun A _ => by simp [hx, hy]
        rw [Finset.sum_congr rfl hcond00, ← Finset.sum_filter, hf00, Finset.mul_sum, Finset.sum_mul]
      have p01 :
          (∑ A ∈ F₀₁, if A ⊆ holes ξ ∧ ξ x = none ∧ ξ y = none then
            (1 / 2) * Real.cos (ϑ x) ^ 2 * Real.sin (ϑ y) ^ 2 * wB (A.erase y) * ‖f ξ‖ ^ 2
           else 0) =
          (1 / 2) * Real.cos (ϑ x) ^ 2 * Real.sin (ϑ y) ^ 2 *
            (∑ B ∈ B₀.powerset, wB B) * ‖f ξ‖ ^ 2 := by
        have hcond01 : ∀ A ∈ F₀₁,
            (if A ⊆ holes ξ ∧ ξ x = none ∧ ξ y = none then
              (1 / 2) * Real.cos (ϑ x) ^ 2 * Real.sin (ϑ y) ^ 2 * wB (A.erase y) * ‖f ξ‖ ^ 2
             else 0) =
            if A ⊆ holes ξ then
              (1 / 2) * Real.cos (ϑ x) ^ 2 * Real.sin (ϑ y) ^ 2 * wB (A.erase y) * ‖f ξ‖ ^ 2
            else 0 := fun A _ => by simp [hx, hy]
        rw [Finset.sum_congr rfl hcond01, ← Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_bij' (fun A _ => A.erase y) (fun B _ => insert y B)
          ?_ ?_ ?_ ?_ ?_
        · intro A hA
          obtain ⟨hAF, hAsub⟩ := Finset.mem_filter.mp hA
          obtain ⟨_, hxA, _⟩ := Finset.mem_filter.mp hAF
          rw [Finset.mem_powerset]
          intro v hv
          obtain ⟨hvy, hvA⟩ := Finset.mem_erase.mp hv
          have hvx : v ≠ x := fun h => hxA (h ▸ hvA)
          simp [B₀, hAsub hvA, hvx, hvy]
        · intro B hB
          have hBsub := Finset.mem_powerset.mp hB
          have hxB : x ∉ B := fun h => hxB₀ (hBsub h)
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simp [hne, hxB], Finset.mem_insert_self y B⟩, ?_⟩
          exact Finset.insert_subset hyH (hBsub.trans Finset.sdiff_subset)
        · intro A hA
          exact Finset.insert_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2.2
        · intro B hB
          exact Finset.erase_insert (fun h => hyB₀ (Finset.mem_powerset.mp hB h))
        · intro A _; ring
      have p10 :
          (∑ A ∈ F₁₀, if A ⊆ holes ξ ∧ ξ x = none ∧ ξ y = none then
            (1 / 2) * Real.sin (ϑ x) ^ 2 * Real.cos (ϑ y) ^ 2 * wB (A.erase x) * ‖f ξ‖ ^ 2
           else 0) =
          (1 / 2) * Real.sin (ϑ x) ^ 2 * Real.cos (ϑ y) ^ 2 *
            (∑ B ∈ B₀.powerset, wB B) * ‖f ξ‖ ^ 2 := by
        have hcond10 : ∀ A ∈ F₁₀,
            (if A ⊆ holes ξ ∧ ξ x = none ∧ ξ y = none then
              (1 / 2) * Real.sin (ϑ x) ^ 2 * Real.cos (ϑ y) ^ 2 * wB (A.erase x) * ‖f ξ‖ ^ 2
             else 0) =
            if A ⊆ holes ξ then
              (1 / 2) * Real.sin (ϑ x) ^ 2 * Real.cos (ϑ y) ^ 2 * wB (A.erase x) * ‖f ξ‖ ^ 2
            else 0 := fun A _ => by simp [hx, hy]
        rw [Finset.sum_congr rfl hcond10, ← Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_bij' (fun A _ => A.erase x) (fun B _ => insert x B)
          ?_ ?_ ?_ ?_ ?_
        · intro A hA
          obtain ⟨hAF, hAsub⟩ := Finset.mem_filter.mp hA
          obtain ⟨_, _, hyA⟩ := Finset.mem_filter.mp hAF
          rw [Finset.mem_powerset]
          intro v hv
          obtain ⟨hvx, hvA⟩ := Finset.mem_erase.mp hv
          have hvy : v ≠ y := fun h => hyA (h ▸ hvA)
          simp [B₀, hAsub hvA, hvx, hvy]
        · intro B hB
          have hBsub := Finset.mem_powerset.mp hB
          have hyB : y ∉ B := fun h => hyB₀ (hBsub h)
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.mem_insert_self x B, by simp [hne.symm, hyB]⟩, ?_⟩
          exact Finset.insert_subset hxH (hBsub.trans Finset.sdiff_subset)
        · intro A hA
          exact Finset.insert_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2.1
        · intro B hB
          exact Finset.erase_insert (fun h => hxB₀ (Finset.mem_powerset.mp hB h))
        · intro A _; ring
      change (∑ A ∈ F₀₀, _) + (∑ A ∈ F₀₁, _) + (∑ A ∈ F₁₀, _) = _
      rw [p00, p01, p10, hwsum]
      have hcsx := Real.cos_sq_add_sin_sq (ϑ x)
      have hcsy := Real.cos_sq_add_sin_sq (ϑ y)
      linear_combination ((1 / 2) * Real.cos (ϑ x) ^ 2 * ‖f ξ‖ ^ 2) * hcsy +
        ((1 / 2) * Real.cos (ϑ y) ^ 2 * ‖f ξ‖ ^ 2) * hcsx
    · rw [ite_eq_right hy]
      have hyH : y ∉ holes ξ := fun h => hy (Exclusion.mem_holes.mp h)
      have hf01 : ∑ A ∈ F₀₁, (if A ⊆ holes ξ ∧ ξ x = none ∧ ξ y = none then
          (1 / 2) * Real.cos (ϑ x) ^ 2 * Real.sin (ϑ y) ^ 2 *
            ((∏ z ∈ A.erase y, Real.sin (ϑ z)) *
              (∏ w ∈ ((holes ξ \ {x, y}) \ A.erase y), Real.cos (ϑ w))) ^ 2 * ‖f ξ‖ ^ 2
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun A _ => by simp [hy]
      have hf10 : ∑ A ∈ F₁₀, (if A ⊆ holes ξ ∧ ξ x = none ∧ ξ y = none then
          (1 / 2) * Real.sin (ϑ x) ^ 2 * Real.cos (ϑ y) ^ 2 *
            ((∏ z ∈ A.erase x, Real.sin (ϑ z)) *
              (∏ w ∈ ((holes ξ \ {x, y}) \ A.erase x), Real.cos (ϑ w))) ^ 2 * ‖f ξ‖ ^ 2
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun A _ => by simp [hy]
      rw [hf01, hf10, add_zero, add_zero]
      have hcond_occ : ∀ A ∈ F₀₀,
          (if A ⊆ holes ξ ∧ ξ x = none then
            (if ξ y = none then
              Real.cos (ϑ x) ^ 2 * Real.cos (ϑ y) ^ 2 *
                ((∏ z ∈ A, Real.sin (ϑ z)) *
                  (∏ w ∈ ((holes ξ \ {x, y}) \ A), Real.cos (ϑ w))) ^ 2 * ‖f ξ‖ ^ 2
             else
              ((∏ z ∈ A, Real.sin (ϑ z)) *
                (∏ w ∈ (((holes ξ).erase x) \ A), Real.cos (ϑ w))) ^ 2 *
              ((1 / 2) * ‖Real.cos (ϑ y) • f (swapAt x y ξ) -
                (holeSign s x y ξ * Real.cos (ϑ x)) • f ξ‖ ^ 2))
           else 0) =
          if A ⊆ holes ξ then
            ((∏ z ∈ A, Real.sin (ϑ z)) *
              (∏ w ∈ (((holes ξ).erase x) \ A), Real.cos (ϑ w))) ^ 2 *
            ((1 / 2) * ‖Real.cos (ϑ y) • f (swapAt x y ξ) -
              (holeSign s x y ξ * Real.cos (ϑ x)) • f ξ‖ ^ 2)
          else 0 := fun A _ => by simp [hx, hy]
      rw [Finset.sum_congr rfl hcond_occ, ← Finset.sum_filter]
      have hf00 : (F₀₀.filter fun A => A ⊆ holes ξ) = ((holes ξ).erase x).powerset := by
        ext A
        simp only [F₀₀, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_powerset, Finset.subset_erase]
        exact ⟨fun ⟨⟨hxA, _⟩, hsub⟩ => ⟨hsub, hxA⟩,
          fun ⟨hsub, hxA⟩ => ⟨⟨hxA, fun h => hyH (hsub h)⟩, hsub⟩⟩
      rw [hf00, ← Finset.sum_mul, sum_powerset_sin_cos_sq, one_mul]
  · simp [hx]

/-- Edge-by-edge discrete kinetic inequality for `ordCost` of `removeHoles`. -/
theorem ordCost_removeHoles_le (s : SignRule V) (σ₀ : Fin 2) (ϑ : V → ℝ)
    (f : TJConf V → H) {x y : V} (hne : x ≠ y)
    (hx0 : 0 ≤ ϑ x) (hx1 : ϑ x ≤ Real.pi / 2)
    (hy0 : 0 ≤ ϑ y) (hy1 : ϑ y ≤ Real.pi / 2) :
    ordCost s x y (removeHoles s σ₀ ϑ f) ≤
      (1 - 1 / 2 * max (Real.sin (ϑ x) ^ 2) (Real.sin (ϑ y) ^ 2)) * ordCost s x y f +
        (ϑ x - ϑ y) ^ 2 *
          (if ϑ y ≤ ϑ x then Exclusion.siteWt f y else Exclusion.siteWt f x) := by
  rw [ordCost_removeHoles s σ₀ ϑ f hne]
  let sm := max (Real.sin (ϑ x) ^ 2) (Real.sin (ϑ y) ^ 2)
  let err (ξ : TJConf V) : ℝ :=
    if ξ x = none ∧ ξ y ≠ none then
      (ϑ x - ϑ y) ^ 2 * (if ϑ y ≤ ϑ x then ‖f (swapAt x y ξ)‖ ^ 2 else ‖f ξ‖ ^ 2)
    else 0
  have hpt : ∀ ξ : TJConf V,
      (if ξ x = none then
        (if ξ y = none then ((Real.cos (ϑ x) ^ 2 + Real.cos (ϑ y) ^ 2) / 2) * ‖f ξ‖ ^ 2
         else (1 / 2) * ‖Real.cos (ϑ y) • f (swapAt x y ξ) -
           (holeSign s x y ξ * Real.cos (ϑ x)) • f ξ‖ ^ 2)
       else 0) ≤
      (1 - 1 / 2 * sm) * Exclusion.ordTerm s x y f ξ + err ξ := by
    intro ξ
    by_cases hx : ξ x = none
    · rw [ite_eq_left hx]
      by_cases hy : ξ y = none
      · rw [ite_eq_left hy]
        have hot : Exclusion.ordTerm s x y f ξ = ‖f ξ‖ ^ 2 := by
          simp [Exclusion.ordTerm, hx, hy]
        have her : err ξ = 0 := by simp [err, hy]
        rw [hot, her, add_zero]
        have hcsx := Real.cos_sq_add_sin_sq (ϑ x)
        have hcsy := Real.cos_sq_add_sin_sq (ϑ y)
        have hsm : sm ≤ Real.sin (ϑ x) ^ 2 + Real.sin (ϑ y) ^ 2 := by
          dsimp only [sm]
          exact max_le (le_add_of_nonneg_right (sq_nonneg _))
            (le_add_of_nonneg_left (sq_nonneg _))
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        linarith
      · rw [ite_eq_right hy]
        have hot : Exclusion.ordTerm s x y f ξ =
            (1 / 2) * ‖f (swapAt x y ξ) - holeSign s x y ξ • f ξ‖ ^ 2 := by
          simp [Exclusion.ordTerm, hx, hy]
        have her : err ξ =
            (ϑ x - ϑ y) ^ 2 * (if ϑ y ≤ ϑ x then ‖f (swapAt x y ξ)‖ ^ 2 else ‖f ξ‖ ^ 2) := by
          simp [err, hx, hy]
        rw [hot, her]
        have hvec := cutoff_vec_sq_le_symm hy0 hy1 hx0 hx1
          (f (swapAt x y ξ)) (holeSign s x y ξ • f ξ)
        have hns : ‖holeSign s x y ξ • f ξ‖ ^ 2 = ‖f ξ‖ ^ 2 := by
          rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
            sq (holeSign s x y ξ), Exclusion.holeSign_mul_self, one_mul]
        have hsm_comm : max (Real.sin (ϑ y) ^ 2) (Real.sin (ϑ x) ^ 2) = sm := max_comm _ _
        rw [hns, hsm_comm] at hvec
        have hrew : (holeSign s x y ξ * Real.cos (ϑ x)) • f ξ =
            Real.cos (ϑ x) • (holeSign s x y ξ • f ξ) := by
          rw [smul_smul, mul_comm]
        rw [hrew]
        linarith
    · simp [hx, Exclusion.ordTerm, err]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun ξ _ => hpt ξ
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Exclusion.ordCost_eq] at hsum
  refine hsum.trans (add_le_add le_rfl ?_)
  have herr_le : (∑ ξ : TJConf V, err ξ) ≤
      (ϑ x - ϑ y) ^ 2 * (if ϑ y ≤ ϑ x then Exclusion.siteWt f y else Exclusion.siteWt f x) := by
    by_cases hle : ϑ y ≤ ϑ x
    · simp only [err, ite_eq_left hle]
      have h1 : (∑ ξ : TJConf V, if ξ x = none ∧ ξ y ≠ none then
          (ϑ x - ϑ y) ^ 2 * ‖f (swapAt x y ξ)‖ ^ 2 else 0) =
          (ϑ x - ϑ y) ^ 2 * Exclusion.edgeWt f y x := by
        rw [← Exclusion.edgeWt_swap, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ξ _ => by split_ifs <;> simp
      rw [h1]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      unfold Exclusion.edgeWt Exclusion.siteWt
      refine Finset.sum_le_sum fun ξ _ => ?_
      split_ifs with h1 h2 <;> first | exact le_rfl | exact absurd h1.1 h2 | positivity
    · simp only [err, ite_eq_right hle]
      have h1 : (∑ ξ : TJConf V, if ξ x = none ∧ ξ y ≠ none then
          (ϑ x - ϑ y) ^ 2 * ‖f ξ‖ ^ 2 else 0) =
          (ϑ x - ϑ y) ^ 2 * Exclusion.edgeWt f x y := by
        unfold Exclusion.edgeWt
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ξ _ => by split_ifs <;> simp
      rw [h1]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      unfold Exclusion.edgeWt Exclusion.siteWt
      refine Finset.sum_le_sum fun ξ _ => ?_
      split_ifs with h1 h2 <;> first | exact le_rfl | exact absurd h1.1 h2 | positivity
  exact herr_le

end GeneralGraph

/-! ### Torus energy inequalities for `removeHoles` inside `Y` -/

section Torus

variable {d : Dim} {L : ℕ} [NeZero L]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
lemma occupation_eq_sum_siteWt (d : Dim) (Y : Finset (Sites d L))
    (f : TJConf (Sites d L) → H) :
    occupation d Y f = ∑ x ∈ Y, Exclusion.siteWt f x := by
  unfold occupation Exclusion.siteWt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  have hfilt : holes ξ ∩ Y = Y.filter (fun x => ξ x = none) := by
    ext x; simp [holes, and_comm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfilt]

theorem occupation_removeHoles (d : Dim) (Y : Finset (Sites d L))
    (s : SignRule (Sites d L)) (σ₀ : Fin 2) (ϑ : Sites d L → ℝ)
    (f : TJConf (Sites d L) → H) :
    occupation d Y (removeHoles s σ₀ ϑ f) =
      ∑ x ∈ Y, Real.cos (ϑ x) ^ 2 * Exclusion.siteWt f x := by
  rw [occupation_eq_sum_siteWt]
  exact Finset.sum_congr rfl fun x _ => siteWt_removeHoles s σ₀ ϑ f x

theorem occupation_sub_removeHoles (d : Dim) (Y : Finset (Sites d L))
    (s : SignRule (Sites d L)) (σ₀ : Fin 2) (ϑ : Sites d L → ℝ)
    (f : TJConf (Sites d L) → H) :
    occupation d Y f - occupation d Y (removeHoles s σ₀ ϑ f) =
      ∑ x ∈ Y, Real.sin (ϑ x) ^ 2 * Exclusion.siteWt f x := by
  rw [occupation_eq_sum_siteWt d Y f, occupation_removeHoles, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hcs := Real.cos_sq_add_sin_sq (ϑ x)
  linear_combination -(Exclusion.siteWt f x) * hcs

theorem singlets_le_removeHoles (d : Dim) (Y : Finset (Sites d L))
    (s : SignRule (Sites d L)) (σ₀ : Fin 2) (ϑ : Sites d L → ℝ)
    (f : TJConf (Sites d L) → H) :
    singlets d Y f ≤ singlets d Y (removeHoles s σ₀ ϑ f) := by
  unfold singlets
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun e _ => ?_) (by norm_num)
  rw [Crossover.qf_singletMat, Crossover.qf_singletMat]
  exact sngl_le_removeHoles s σ₀ ϑ f e.1 e.2

/-- Local discrete gradient squared of `ϑ` inside `Y`, counting neighbors with larger `ϑ`. -/
def upGradSq (d : Dim) (L : ℕ) [NeZero L] (Y : Finset (Sites d L))
    (ϑ : Sites d L → ℝ) (x : Sites d L) : ℝ :=
  ∑ y ∈ Y, if (torusGraph d.toNat L).Adj x y ∧ ϑ x ≤ ϑ y then (ϑ y - ϑ x) ^ 2 else 0

/-- Explicit discrete kinetic cutoff inequality on any region `Y` of the torus. -/
theorem kinetic_removeHoles_le (d : Dim) (Y : Finset (Sites d L))
    (σ₀ : Fin 2) (ϑ : Sites d L → ℝ)
    (hϑ : ∀ x ∈ Y, 0 ≤ ϑ x ∧ ϑ x ≤ Real.pi / 2)
    (f : TJConf (Sites d L) → H) :
    kinetic d Y (removeHoles (stdSign (Sites d L)) σ₀ ϑ f) - kinetic d Y f ≤
      -(1 / 2) * (∑ e ∈ bonds d L Y,
          max (Real.sin (ϑ e.1) ^ 2) (Real.sin (ϑ e.2) ^ 2) *
            ordCost (stdSign (Sites d L)) e.1 e.2 f) +
        2 * ∑ x ∈ Y, upGradSq d L Y ϑ x * Exclusion.siteWt f x := by
  unfold kinetic
  have hbond : ∀ e ∈ bonds d L Y,
      ordCost (stdSign (Sites d L)) e.1 e.2 (removeHoles (stdSign (Sites d L)) σ₀ ϑ f) ≤
        ordCost (stdSign (Sites d L)) e.1 e.2 f -
          (1 / 2) * (max (Real.sin (ϑ e.1) ^ 2) (Real.sin (ϑ e.2) ^ 2) *
            ordCost (stdSign (Sites d L)) e.1 e.2 f) +
          (ϑ e.1 - ϑ e.2) ^ 2 *
            (if ϑ e.2 ≤ ϑ e.1 then Exclusion.siteWt f e.2 else Exclusion.siteWt f e.1) := by
    intro e he
    obtain ⟨heY, hadj⟩ := Finset.mem_filter.mp he
    obtain ⟨hxY, hyY⟩ := Finset.mem_product.mp heY
    have hne : e.1 ≠ e.2 := (torusGraph d.toNat L).ne_of_adj hadj
    have hle := ordCost_removeHoles_le (stdSign (Sites d L)) σ₀ ϑ f hne
      (hϑ e.1 hxY).1 (hϑ e.1 hxY).2 (hϑ e.2 hyY).1 (hϑ e.2 hyY).2
    linarith
  have hsum := Finset.sum_le_sum hbond
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have herr :
      (∑ e ∈ bonds d L Y, (ϑ e.1 - ϑ e.2) ^ 2 *
        (if ϑ e.2 ≤ ϑ e.1 then Exclusion.siteWt f e.2 else Exclusion.siteWt f e.1)) ≤
      2 * ∑ x ∈ Y, upGradSq d L Y ϑ x * Exclusion.siteWt f x := by
    have hsplit : ∀ e ∈ bonds d L Y,
        (ϑ e.1 - ϑ e.2) ^ 2 *
          (if ϑ e.2 ≤ ϑ e.1 then Exclusion.siteWt f e.2 else Exclusion.siteWt f e.1) ≤
        (if ϑ e.2 ≤ ϑ e.1 then (ϑ e.1 - ϑ e.2) ^ 2 * Exclusion.siteWt f e.2 else 0) +
        (if ϑ e.1 ≤ ϑ e.2 then (ϑ e.2 - ϑ e.1) ^ 2 * Exclusion.siteWt f e.1 else 0) := by
      intro e _
      by_cases hle : ϑ e.2 ≤ ϑ e.1
      · have h0 : 0 ≤ (if ϑ e.1 ≤ ϑ e.2 then (ϑ e.2 - ϑ e.1) ^ 2 * Exclusion.siteWt f e.1 else 0) := by
          split_ifs
          · refine mul_nonneg (sq_nonneg _) ?_
            unfold Exclusion.siteWt
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
          · exact le_rfl
        rw [ite_eq_left hle, ite_eq_left hle]
        exact le_add_of_nonneg_right h0
      · have hle' : ϑ e.1 ≤ ϑ e.2 := le_of_not_ge hle
        rw [ite_eq_right hle, ite_eq_right hle, ite_eq_left hle', zero_add]
        exact le_of_eq (by ring)
    refine (Finset.sum_le_sum hsplit).trans ?_
    rw [Finset.sum_add_distrib]
    have hright :
        (∑ e ∈ bonds d L Y,
          if ϑ e.1 ≤ ϑ e.2 then (ϑ e.2 - ϑ e.1) ^ 2 * Exclusion.siteWt f e.1 else 0) =
        ∑ x ∈ Y, upGradSq d L Y ϑ x * Exclusion.siteWt f x := by
      simp only [bonds, Finset.sum_filter, Finset.sum_product, upGradSq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hadj : (torusGraph d.toNat L).Adj x y <;> by_cases hle : ϑ x ≤ ϑ y <;>
        simp [hadj, hle]
    have hleft :
        (∑ e ∈ bonds d L Y,
          if ϑ e.2 ≤ ϑ e.1 then (ϑ e.1 - ϑ e.2) ^ 2 * Exclusion.siteWt f e.2 else 0) =
        ∑ x ∈ Y, upGradSq d L Y ϑ x * Exclusion.siteWt f x := by
      simp only [bonds, Finset.sum_filter, Finset.sum_product, upGradSq, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hs : (torusGraph d.toNat L).Adj y x ↔ (torusGraph d.toNat L).Adj x y :=
        (torusGraph d.toNat L).adj_comm y x
      by_cases hadj : (torusGraph d.toNat L).Adj x y <;> by_cases hle : ϑ x ≤ ϑ y <;>
        simp [hs, hadj, hle]
    rw [hleft, hright]
    linarith
  linarith

/-- Explicit discrete cutoff cost inequality for `surfaceEnergy` (`\mathcal{E}_Y`) of Section 14.1. -/
theorem surfaceEnergy_removeHoles_le (d : Dim) {R : ℝ} (hR : 0 ≤ R) (m : ℝ)
    (Y : Finset (Sites d L)) (σ₀ : Fin 2) (ϑ : Sites d L → ℝ)
    (hϑ : ∀ x ∈ Y, 0 ≤ ϑ x ∧ ϑ x ≤ Real.pi / 2)
    (f : TJConf (Sites d L) → H) :
    surfaceEnergy d R m Y (removeHoles (stdSign (Sites d L)) σ₀ ϑ f) -
      surfaceEnergy d R m Y f ≤
      -(R ^ 2 / 2) * (∑ e ∈ bonds d L Y,
          max (Real.sin (ϑ e.1) ^ 2) (Real.sin (ϑ e.2) ^ 2) *
            ordCost (stdSign (Sites d L)) e.1 e.2 f) +
        ∑ x ∈ Y, (2 * R ^ 2 * upGradSq d L Y ϑ x + m * Real.sin (ϑ x) ^ 2) *
          Exclusion.siteWt f x := by
  let fS := removeHoles (stdSign (Sites d L)) σ₀ ϑ f
  have hnsq : nsq fS = nsq f := nsq_removeHoles _ _ _ _
  have hsng : singlets d Y f ≤ singlets d Y fS := singlets_le_removeHoles d Y _ _ _ _
  have hocc := occupation_sub_removeHoles d Y (stdSign (Sites d L)) σ₀ ϑ f
  have hkin := mul_le_mul_of_nonneg_left
    (kinetic_removeHoles_le d Y σ₀ ϑ hϑ f) (sq_nonneg R)
  have hdiff : surfaceEnergy d R m Y fS - surfaceEnergy d R m Y f =
      R ^ 2 * (kinetic d Y fS - kinetic d Y f) +
        m * (occupation d Y f - occupation d Y fS) -
        (singlets d Y fS - singlets d Y f) / R ^ d.toNat := by
    unfold surfaceEnergy
    rw [hnsq]
    ring
  rw [hdiff, hocc]
  have hsum :
      R ^ 2 * (2 * ∑ x ∈ Y, upGradSq d L Y ϑ x * Exclusion.siteWt f x) +
        m * (∑ x ∈ Y, Real.sin (ϑ x) ^ 2 * Exclusion.siteWt f x) =
      ∑ x ∈ Y, (2 * R ^ 2 * upGradSq d L Y ϑ x + m * Real.sin (ϑ x) ^ 2) *
        Exclusion.siteWt f x := by
    rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hsng0 : 0 ≤ (singlets d Y fS - singlets d Y f) / R ^ d.toNat :=
    div_nonneg (sub_nonneg.mpr hsng) (pow_nonneg hR d.toNat)
  linarith

/-- Identical discrete cutoff cost inequality for `localGrand` (`\mathcal{G}_Y`) of Section 2. -/
theorem localGrand_removeHoles_le (d : Dim) {R : ℝ} (hR : 0 ≤ R) (m : ℝ)
    (Y : Finset (Sites d L)) (σ₀ : Fin 2) (ϑ : Sites d L → ℝ)
    (hϑ : ∀ x ∈ Y, 0 ≤ ϑ x ∧ ϑ x ≤ Real.pi / 2)
    (f : TJConf (Sites d L) → H) :
    localGrand d R m Y (removeHoles (stdSign (Sites d L)) σ₀ ϑ f) -
      localGrand d R m Y f ≤
      -(R ^ 2 / 2) * (∑ e ∈ bonds d L Y,
          max (Real.sin (ϑ e.1) ^ 2) (Real.sin (ϑ e.2) ^ 2) *
            ordCost (stdSign (Sites d L)) e.1 e.2 f) +
        ∑ x ∈ Y, (2 * R ^ 2 * upGradSq d L Y ϑ x + m * Real.sin (ϑ x) ^ 2) *
          Exclusion.siteWt f x := by
  let fS := removeHoles (stdSign (Sites d L)) σ₀ ϑ f
  have hnsq : nsq fS = nsq f := nsq_removeHoles _ _ _ _
  have heq : localGrand d R m Y fS - localGrand d R m Y f =
      surfaceEnergy d R m Y fS - surfaceEnergy d R m Y f := by
    unfold localGrand surfaceEnergy
    rw [hnsq]
    ring
  rw [heq]
  exact surfaceEnergy_removeHoles_le d hR m Y σ₀ ϑ hϑ f

/-! ### Exact invariance on regions untouched by the cutoff -/

theorem sngl_removeHoles_eq_of_sin_zero {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (σ₀ : Fin 2) (ϑ : V → ℝ) (f : TJConf V → H) {i j : V}
    (hi : Real.sin (ϑ i) = 0) (hj : Real.sin (ϑ j) = 0) :
    Crossover.sngl i j (removeHoles s σ₀ ϑ f) = Crossover.sngl i j f := by
  refine le_antisymm ?_ (sngl_le_removeHoles s σ₀ ϑ f i j)
  -- For any A with i ∈ A or j ∈ A, remWeight ϑ A = 0, so those components vanish.
  unfold Crossover.sngl
  have hkill : ∀ (η : TJConf V) (A : Finset V), (i ∈ A ∨ j ∈ A) →
      removeHoles s σ₀ ϑ f η A = 0 := by
    intro η A hij
    have hrw : remWeight ϑ A η = 0 := by
      unfold remWeight
      rcases hij with h | h
      · rw [Finset.prod_eq_zero h hi, zero_mul]
      · rw [Finset.prod_eq_zero h hj, zero_mul]
    simp [removeHoles, hrw]
  have hsumA : ∀ η : TJConf V,
      ‖removeHoles s σ₀ ϑ f (swapAt i j η) - removeHoles s σ₀ ϑ f η‖ ^ 2 =
      ∑ A ∈ Finset.univ.filter (fun A : Finset V => i ∉ A ∧ j ∉ A),
        ‖removeHoles s σ₀ ϑ f (swapAt i j η) A - removeHoles s σ₀ ϑ f η A‖ ^ 2 := by
    intro η
    rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_filter_add_sum_filter_not
      Finset.univ (fun A : Finset V => i ∉ A ∧ j ∉ A)]
    have hz : ∑ A ∈ Finset.univ.filter (fun A : Finset V => ¬(i ∉ A ∧ j ∉ A)),
        ‖(removeHoles s σ₀ ϑ f (swapAt i j η) - removeHoles s σ₀ ϑ f η) A‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun A hA => ?_
      have hor : i ∈ A ∨ j ∈ A := by
        have := (Finset.mem_filter.mp hA).2
        tauto
      simp [PiLp.sub_apply, hkill _ A hor]
    rw [hz, add_zero]
    simp only [PiLp.sub_apply]
  simp_rw [hsumA]
  -- Now the filtered sum over A with i ∉ A ∧ j ∉ A equals sngl i j f as in sngl_le_removeHoles
  have hite : ∀ η : TJConf V,
      (if η i ≠ none ∧ η j ≠ none then
        (∑ A ∈ Finset.univ.filter (fun A : Finset V => i ∉ A ∧ j ∉ A),
          ‖removeHoles s σ₀ ϑ f (swapAt i j η) A - removeHoles s σ₀ ϑ f η A‖ ^ 2) / 4
       else 0) =
      ∑ A ∈ Finset.univ.filter (fun A : Finset V => i ∉ A ∧ j ∉ A),
        if η i ≠ none ∧ η j ≠ none then
          ‖removeHoles s σ₀ ϑ f (swapAt i j η) A - removeHoles s σ₀ ϑ f η A‖ ^ 2 / 4
        else 0 := by
    intro η
    by_cases h : η i ≠ none ∧ η j ≠ none <;> simp [h, Finset.sum_div]
  simp_rw [hite]
  rw [Finset.sum_comm]
  have hterm : ∀ A ∈ Finset.univ.filter (fun A : Finset V => i ∉ A ∧ j ∉ A),
      (∑ η : TJConf V, if η i ≠ none ∧ η j ≠ none then
        ‖removeHoles s σ₀ ϑ f (swapAt i j η) A - removeHoles s σ₀ ϑ f η A‖ ^ 2 / 4 else 0) =
      ∑ ξ : TJConf V, if ξ i ≠ none ∧ ξ j ≠ none ∧ A ⊆ holes ξ then
        ((∏ z ∈ A, Real.sin (ϑ z)) * (∏ w ∈ holes ξ \ A, Real.cos (ϑ w))) ^ 2 *
          (‖f (swapAt i j ξ) - f ξ‖ ^ 2 / 4) else 0 := by
    intro A hA
    obtain ⟨_, hiA, hjA⟩ := Finset.mem_filter.mp hA
    have hpt : ∀ η : TJConf V,
        (if η i ≠ none ∧ η j ≠ none then
          ‖removeHoles s σ₀ ϑ f (swapAt i j η) A - removeHoles s σ₀ ϑ f η A‖ ^ 2 / 4 else 0) =
        if ValidRemoval σ₀ A η then
          (if η i ≠ none ∧ η j ≠ none then
            (remWeight ϑ A η) ^ 2 *
              (‖f (swapAt i j (unfillHoles A η)) - f (unfillHoles A η)‖ ^ 2 / 4)
           else 0)
        else 0 := by
      intro η
      have hvr := validRemoval_swapAt_iff (σ₀ := σ₀) hiA hjA η
      by_cases h1 : ValidRemoval σ₀ A η
      · have h2 : ValidRemoval σ₀ A (swapAt i j η) := hvr.mpr h1
        by_cases hocc : η i ≠ none ∧ η j ≠ none
        · have hh := Crossover.holes_swapAt hocc.1 hocc.2
          have hrs : remSign s A (swapAt i j η) = remSign s A η := by simp [remSign, hh]
          have hrw : remWeight ϑ A (swapAt i j η) = remWeight ϑ A η := by simp [remWeight, hh]
          simp only [h1, ite_true, removeHoles, h2, hrs, hrw,
            unfillHoles_swapAt hiA hjA η, ← smul_sub, norm_smul, mul_pow,
            Real.norm_eq_abs, sq_abs, mul_pow, sq (remSign s A η), remSign_sq_eq_one, one_mul]
          ring
        · simp [h1, hocc]
      · have h2 : ¬ ValidRemoval σ₀ A (swapAt i j η) := fun h => h1 (hvr.mp h)
        simp [h1, h2, removeHoles]
    simp_rw [hpt]
    rw [sum_validRemoval_eq]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    by_cases hAsub : A ⊆ holes ξ
    · rw [ite_eq_left hAsub, unfillHoles_fillHoles σ₀ hAsub]
      have hfi : fillHoles σ₀ A ξ i = ξ i := by simp [fillHoles, hiA]
      have hfj : fillHoles σ₀ A ξ j = ξ j := by simp [fillHoles, hjA]
      simp only [hfi, hfj, hAsub, and_true, remWeight, holes_fillHoles]
    · simp [hAsub]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine le_of_eq (Finset.sum_congr rfl fun ξ _ => ?_)
  by_cases hocc : ξ i ≠ none ∧ ξ j ≠ none
  · rw [ite_eq_left hocc]
    have hiH : i ∉ holes ξ := fun h => hocc.1 (Exclusion.mem_holes.mp h)
    have hjH : j ∉ holes ξ := fun h => hocc.2 (Exclusion.mem_holes.mp h)
    have hfilt :
        ((Finset.univ.filter fun A : Finset V => i ∉ A ∧ j ∉ A).filter fun A => A ⊆ holes ξ) =
        (holes ξ).powerset := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
      exact ⟨fun h => h.2, fun h => ⟨⟨fun hi' => hiH (h hi'), fun hj' => hjH (h hj')⟩, h⟩⟩
    calc (∑ A ∈ Finset.univ.filter (fun A : Finset V => i ∉ A ∧ j ∉ A),
          if ξ i ≠ none ∧ ξ j ≠ none ∧ A ⊆ holes ξ then
            ((∏ z ∈ A, Real.sin (ϑ z)) * (∏ w ∈ holes ξ \ A, Real.cos (ϑ w))) ^ 2 *
              (‖f (swapAt i j ξ) - f ξ‖ ^ 2 / 4) else 0)
        = ∑ A ∈ Finset.univ.filter (fun A : Finset V => i ∉ A ∧ j ∉ A),
            if A ⊆ holes ξ then
              ((∏ z ∈ A, Real.sin (ϑ z)) * (∏ w ∈ holes ξ \ A, Real.cos (ϑ w))) ^ 2 *
                (‖f (swapAt i j ξ) - f ξ‖ ^ 2 / 4) else 0 := by
          refine Finset.sum_congr rfl fun A _ => ?_
          by_cases hA : A ⊆ holes ξ
          · rw [ite_eq_left ⟨hocc.1, hocc.2, hA⟩, ite_eq_left hA]
          · rw [ite_eq_right (fun h => hA h.2.2), ite_eq_right hA]
      _ = ∑ A ∈ (Finset.univ.filter fun A : Finset V => i ∉ A ∧ j ∉ A).filter
            (fun A => A ⊆ holes ξ),
            ((∏ z ∈ A, Real.sin (ϑ z)) * (∏ w ∈ holes ξ \ A, Real.cos (ϑ w))) ^ 2 *
              (‖f (swapAt i j ξ) - f ξ‖ ^ 2 / 4) := by
          rw [← Finset.sum_filter]
      _ = _ := by rw [hfilt, ← Finset.sum_mul, sum_powerset_sin_cos_sq, one_mul]
  · rw [ite_eq_right hocc]
    exact Finset.sum_eq_zero fun A _ => ite_eq_right fun h => hocc ⟨h.1, h.2.1⟩

theorem invariance_outside_cutoff (d : Dim) (R m : ℝ) (Y : Finset (Sites d L))
    (σ₀ : Fin 2) (ϑ : Sites d L → ℝ) (hY : ∀ x ∈ Y, ϑ x = 0)
    (f : TJConf (Sites d L) → H) :
    let fS := removeHoles (stdSign (Sites d L)) σ₀ ϑ f
    occupation d Y fS = occupation d Y f ∧
    kinetic d Y fS = kinetic d Y f ∧
    singlets d Y fS = singlets d Y f ∧
    surfaceEnergy d R m Y fS = surfaceEnergy d R m Y f ∧
    localGrand d R m Y fS = localGrand d R m Y f := by
  intro fS
  have hocc : occupation d Y fS = occupation d Y f := by
    rw [occupation_removeHoles, occupation_eq_sum_siteWt]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hY x hx, Real.cos_zero, one_pow, one_mul]
  have hkin : kinetic d Y fS = kinetic d Y f := by
    unfold kinetic
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨heY, hadj⟩ := Finset.mem_filter.mp he
    obtain ⟨hxY, hyY⟩ := Finset.mem_product.mp heY
    have hne : e.1 ≠ e.2 := (torusGraph d.toNat L).ne_of_adj hadj
    rw [ordCost_removeHoles _ _ _ _ hne, hY e.1 hxY, hY e.2 hyY, Real.cos_zero]
    unfold ordCost
    refine Finset.sum_congr rfl fun ξ _ => ?_
    by_cases hx : ξ e.1 = none <;> by_cases hy : ξ e.2 = none <;>
      simp [hx, hy]
  have hsng : singlets d Y fS = singlets d Y f := by
    unfold singlets
    congr 1
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨heY, _⟩ := Finset.mem_filter.mp he
    obtain ⟨hxY, hyY⟩ := Finset.mem_product.mp heY
    rw [Crossover.qf_singletMat, Crossover.qf_singletMat]
    exact sngl_removeHoles_eq_of_sin_zero _ _ _ _
      (by rw [hY e.1 hxY, Real.sin_zero]) (by rw [hY e.2 hyY, Real.sin_zero])
  have hnsq : nsq fS = nsq f := nsq_removeHoles _ _ _ _
  refine ⟨hocc, hkin, hsng, ?_, ?_⟩
  · unfold surfaceEnergy; rw [hkin, hocc, hsng, hnsq]
  · unfold localGrand; rw [hkin, hocc, hsng, hnsq]

end Torus

end WeakExchange
