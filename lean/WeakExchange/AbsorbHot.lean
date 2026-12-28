-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.AbsorbDist
public import WeakExchange.Cut
public import WeakExchange.RegionExchange
import Mathlib

/-!
# Exterior energy cut, two-hole occupation bounds, and hot-cube kinetic excess (Section 6, Step 1)

Proves:
1. Equation (4.8) (`exterior_grand_cut`) and the expected boundary-bond cut bound under
   `SurfaceLaw` (`mean_boundary_cut_le`).
2. The rescaled two-hole local occupation inequality (`occupation_cube_eps`,
   `occupation_enlarged_eps`) at the start of Section 6 directly from
   `Exclusion.box_exclusion_const` via bounded-aspect subbox partitions of `cube q a`.
3. Explicit cosine-sine Lipschitz cutoffs `(psiHot, psiTildeHot)` isolating the hot cubes
   `𝒴_r`, Equation (6.2) (`hot_kinetic_excess`), and the hot-zone `cubeWeight` bound
   used in Step 2.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace Absorb

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators InnerProductSpace

/-! ### Part 1: Exterior grand energy, Equation (4.8), and expected boundary-bond cut -/

section ExteriorCut

variable {d : Dim} {L : ℕ} [NeZero L]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Oriented nearest-neighbor torus bonds with at least one endpoint in `E`. -/
def bondsTouching (d : Dim) (L : ℕ) [NeZero L] (E : Region d L) :
    Finset (Sites d L × Sites d L) :=
  (Finset.univ ×ˢ Finset.univ).filter fun e =>
    (torusGraph d.toNat L).Adj e.1 e.2 ∧ (e.1 ∈ E ∨ e.2 ∈ E)

lemma mem_bondsTouching {E : Region d L} {e : Sites d L × Sites d L} :
    e ∈ bondsTouching d L E ↔
      (torusGraph d.toNat L).Adj e.1 e.2 ∧ (e.1 ∈ E ∨ e.2 ∈ E) := by
  simp [bondsTouching]

lemma bonds_disjoint_bondsTouching_compl (I : Region d L) :
    Disjoint (bonds d L I) (bondsTouching d L Iᶜ) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  rw [bonds, Finset.mem_filter, Finset.mem_product] at he₁
  rw [mem_bondsTouching] at he₂
  rcases he₂.2 with h1 | h2
  · exact (Finset.mem_compl.mp h1) he₁.1.1
  · exact (Finset.mem_compl.mp h2) he₁.1.2

lemma bonds_union_bondsTouching_compl (I : Region d L) :
    bonds d L I ∪ bondsTouching d L Iᶜ = bonds d L Finset.univ := by
  ext e
  simp only [Finset.mem_union, bonds, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, and_self, true_and, mem_bondsTouching, Finset.mem_compl]
  tauto

/-- Kinetic energy `k'_E(f)` of all bonds meeting `E`. -/
def kineticTouching (d : Dim) {L : ℕ} [NeZero L] (E : Region d L)
    (f : TJConf (Sites d L) → H) : ℝ :=
  ∑ e ∈ bondsTouching d L E, ordCost (stdSign _) e.1 e.2 f

lemma kinetic_add_kineticTouching_compl (I : Region d L) (f : TJConf (Sites d L) → H) :
    kinetic d I f + kineticTouching d Iᶜ f = kinetic d Finset.univ f := by
  unfold kinetic kineticTouching
  rw [← Finset.sum_union (bonds_disjoint_bondsTouching_compl I),
    bonds_union_bondsTouching_compl I]

/-- Exterior grand energy `𝒢'_E(f)` of Section 4.4, retaining all hopping bonds meeting `E`. -/
def exteriorGrand (d : Dim) {L : ℕ} [NeZero L] (R m : ℝ) (E : Region d L)
    (f : TJConf (Sites d L) → H) : ℝ :=
  R ^ 2 * kineticTouching d E f + exchangeDensity d.toNat * E.card / R ^ d.toNat * nsq f -
    singlets d E f / R ^ d.toNat - m * occupation d E f

/-- **Equation (4.8):** Splitting `Λ = I ∪ E` (`E = Iᶜ`) retains all boundary hopping bonds
in `exteriorGrand`, losing at most the boundary singlet count. -/
theorem exterior_grand_cut (d : Dim) (R m : ℝ) (hR : 0 < R) (I : Region d L)
    (f : TJConf (Sites d L) → H) :
    localGrand d R m I f + exteriorGrand d R m Iᶜ f -
      (boundary d L I).card * nsq f / R ^ d.toNat ≤ localGrand d R m Finset.univ f := by
  have hvol : (I.card : ℝ) + Iᶜ.card = (Finset.univ : Finset (Sites d L)).card := by
    exact_mod_cast (by simp : I.card + Iᶜ.card = (Finset.univ : Finset (Sites d L)).card)
  have hs := div_le_div_of_nonneg_right (singlets_cut d I f) (pow_nonneg hR.le d.toNat)
  have hk := congrArg (R ^ 2 * ·) (kinetic_add_kineticTouching_compl I f)
  rw [mul_add] at hk
  unfold localGrand exteriorGrand
  rw [← occupation_cut d I, ← hvol]
  simp only [div_eq_mul_inv] at hs ⊢
  linarith only [hs, hk]

/-- Expected boundary-bond loss `𝔼_π[R⁻ᵈ |∂I| ‖f‖²]` under `SurfaceLaw d R w A q O π`. -/
theorem mean_boundary_cut_le {q : ℕ} (hq : 0 < q) (hL : q ∣ L)
    {R w A : ℝ} (hR : 0 < R) (hw : 0 ≤ w) (hA : 0 ≤ A)
    {O : Region d L} {π : Law (Region d L)} (hsurf : SurfaceLaw d R w A q O π)
    (f : Wave d L) :
    π.mean (fun I => (boundary d L I).card * nsq f / R ^ d.toNat) ≤
      (d.toReal * A / R) *
        (((q : ℝ) / R) ^ (d.toNat - 1) * ((surfaceCubes d q O).card : ℝ) * nsq f) := by
  have hqL : q ≤ L := Nat.le_of_dvd (NeZero.pos L) hL
  set SO : Region d L := (surfaceCubes d q O).biUnion (cube q)
  have hSO_card : (SO.card : ℝ) ≤ ((surfaceCubes d q O).card : ℝ) * (q : ℝ) ^ d.toNat := by
    have hnat : SO.card ≤ (surfaceCubes d q O).card * q ^ d.toNat := by
      refine Finset.card_biUnion_le.trans ?_
      simp [Whitney.cube_card hqL]
    exact_mod_cast hnat
  have hcard_I : ∀ I : Region d L, 0 < π.weight I →
      ((boundary d L I).card : ℝ) ≤
        ∑ u ∈ SO, ∑ j : Fin d.toNat,
          if u ∈ I ↔ u + Pi.single j 1 ∈ I then (0 : ℝ) else 1 := by
    intro I hI
    let T : Finset (Sites d L × Fin d.toNat) :=
      (SO ×ˢ Finset.univ).filter fun p => ¬ (p.1 ∈ I ↔ p.1 + Pi.single p.2 1 ∈ I)
    let F : Sites d L × Fin d.toNat → Sites d L × Sites d L := fun p =>
      if p.1 ∈ I then (p.1, p.1 + Pi.single p.2 1) else (p.1 + Pi.single p.2 1, p.1)
    have hsub : boundary d L I ⊆ T.image F := by
      intro e he
      obtain ⟨he_prod, hadj⟩ := Finset.mem_filter.mp he
      obtain ⟨hxI, hyIc⟩ := Finset.mem_product.mp he_prod
      have hyI : ¬ e.2 ∈ I := Finset.mem_compl.mp hyIc
      have hadj_symm : (torusGraph d.toNat L).Adj e.2 e.1 :=
        ((torusGraph d.toNat L).adj_comm e.1 e.2).mp hadj
      have hmem_SO : ∀ v : Sites d L, v ∈ rim d I ∪ rim d Iᶜ → v ∈ SO := by
        intro v hv
        let z := Whitney.cornerOf q v
        have hzc : z ∈ corners d L q := Whitney.cornerOf_mem_corners v
        have hv_cube : v ∈ cube q z := Whitney.mem_cube_cornerOf hq v
        have hv_th : v ∈ thicken d (10 * w * R) (rim d I ∪ rim d Iᶜ) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, v, hv, ?_⟩
          rw [Whitney.torusMaxDist_self, Nat.cast_zero]
          positivity
        have hz_surf : z ∈ surfaceCubes d q O :=
          (hsurf.1 I hI).2.2.2 z hzc ⟨v, Finset.mem_inter.mpr ⟨hv_cube, hv_th⟩⟩
        exact Finset.mem_biUnion.mpr ⟨z, hz_surf, hv_cube⟩
      obtain ⟨_, j, hstep | hstep⟩ := hadj
      · have hx_rim : e.1 ∈ rim d I := Finset.mem_image.mpr ⟨e, he, rfl⟩
        refine Finset.mem_image.mpr ⟨(e.1, j), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem_SO e.1
            (Finset.mem_union_left _ hx_rim), Finset.mem_univ j⟩, ?_⟩
          rw [← hstep]
          tauto
        · dsimp only [F]
          rw [ite_eq_left hxI, ← hstep]
      · have he_swap : (e.2, e.1) ∈ boundary d L Iᶜ :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hyIc, by simpa using hxI⟩, hadj_symm⟩
        have hy_rim : e.2 ∈ rim d Iᶜ := Finset.mem_image.mpr ⟨(e.2, e.1), he_swap, rfl⟩
        refine Finset.mem_image.mpr ⟨(e.2, j), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem_SO e.2
            (Finset.mem_union_right _ hy_rim), Finset.mem_univ j⟩, ?_⟩
          rw [← hstep]
          tauto
        · dsimp only [F]
          rw [ite_eq_right hyI, ← hstep]
    have hnat : (boundary d L I).card ≤ T.card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    have hT_eq : (T.card : ℝ) = ∑ u ∈ SO, ∑ j : Fin d.toNat,
        if u ∈ I ↔ u + Pi.single j 1 ∈ I then (0 : ℝ) else 1 := by
      dsimp only [T]
      rw [Finset.card_filter, Finset.sum_product]
      push_cast
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : (u ∈ I ↔ u + Pi.single j 1 ∈ I) <;> simp [h]
    rw [← hT_eq]
    exact_mod_cast hnat
  have hmean_card : π.mean (fun I => ((boundary d L I).card : ℝ)) ≤
      ((surfaceCubes d q O).card : ℝ) * (q : ℝ) ^ d.toNat * d.toReal * (A / (q : ℝ)) := by
    calc
      π.mean (fun I => ((boundary d L I).card : ℝ))
        ≤ π.mean (fun I => ∑ u ∈ SO, ∑ j : Fin d.toNat,
            if u ∈ I ↔ u + Pi.single j 1 ∈ I then (0 : ℝ) else 1) :=
          π.mean_le hcard_I
      _ = ∑ u ∈ SO, ∑ j : Fin d.toNat,
            π.mean (fun I => if u ∈ I ↔ u + Pi.single j 1 ∈ I then (0 : ℝ) else 1) := by
          rw [π.mean_sum]
          exact Finset.sum_congr rfl fun u _ => π.mean_sum _ _
      _ ≤ ∑ _u ∈ SO, ∑ _j : Fin d.toNat, (A / (q : ℝ)) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun j _ => hsurf.2 u j
      _ = (SO.card : ℝ) * (d.toNat : ℝ) * (A / (q : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ((surfaceCubes d q O).card : ℝ) * (q : ℝ) ^ d.toNat * d.toReal * (A / (q : ℝ)) := by
          have hd_eq : (d.toNat : ℝ) = d.toReal := by cases d <;> norm_num [Dim.toNat, Dim.toReal]
          rw [hd_eq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hSO_card (Sec1.dim_toReal_pos d).le)
            (by positivity)
  have hsc : π.mean (fun I => (boundary d L I).card * nsq f / R ^ d.toNat) =
      (nsq f / R ^ d.toNat) * π.mean (fun I => ((boundary d L I).card : ℝ)) := by
    have hrew : (fun I : Region d L => ((boundary d L I).card : ℝ) * nsq f / R ^ d.toNat) =
        fun I => (nsq f / R ^ d.toNat) * ((boundary d L I).card : ℝ) := by
      funext I; ring
    rw [hrew, π.mean_scale]
  rw [hsc]
  have hmul := mul_le_mul_of_nonneg_left hmean_card
    (div_nonneg (nsq_nonneg f) (pow_pos hR d.toNat).le)
  refine hmul.trans (le_of_eq ?_)
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hqpow : (q : ℝ) ^ d.toNat = (q : ℝ) * (q : ℝ) ^ (d.toNat - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by cases d <;> decide)]
  have hRpow : R ^ d.toNat = R * R ^ (d.toNat - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by cases d <;> decide)]
  rw [hqpow, hRpow, div_pow]
  field_simp [hq_ne, hR.ne']

end ExteriorCut

/-! ### Part 2: Two-hole local occupation estimate from `Exclusion.box_exclusion_const` -/

section TwoHoleOccupation

variable {d : Dim} {L : ℕ} [NeZero L]

private lemma ordCost_nn (x y : Sites d L) (f : Wave d L) :
    0 ≤ ordCost (stdSign _) x y f :=
  Finset.sum_nonneg fun _ _ => Exclusion.ordTerm_nonneg _ _ _ _ _

private def subLen1D (q k : ℕ) (i : Fin (q / k)) : ℕ :=
  if i.1 + 1 < q / k then k else q - i.1 * k

private lemma subLen1D_bounds {q k : ℕ} (hk : 1 ≤ k) (_hkq : k ≤ q) (i : Fin (q / k)) :
    k ≤ subLen1D q k i ∧ subLen1D q k i ≤ 2 * k ∧ i.1 * k + subLen1D q k i ≤ q := by
  unfold subLen1D
  have hlt := i.2
  have hdiv : (q / k) * k + q % k = q := by
    rw [mul_comm]; exact Nat.div_add_mod q k
  have hmod : q % k < k := Nat.mod_lt q (by omega)
  split_ifs with h
  · refine ⟨le_rfl, by omega, ?_⟩
    have h1 : (i.1 + 1) * k ≤ (q / k) * k := Nat.mul_le_mul_right k h.le
    rw [add_mul, one_mul] at h1
    omega
  · have hi : q / k = i.1 + 1 := by omega
    have hmul : (q / k) * k = i.1 * k + k := by
      calc (q / k) * k = (i.1 + 1) * k := congrArg (· * k) hi
        _ = i.1 * k + k := by rw [add_mul, one_mul]
    omega

private def subCorner (a : Sites d L) (q k : ℕ)
    (α : Fin d.toNat → Fin (q / k)) : Sites d L :=
  fun j => a j + (((α j).1 * k : ℕ) : ZMod L)

private def subLen (q k : ℕ) (α : Fin d.toNat → Fin (q / k)) : Fin d.toNat → ℕ :=
  fun j => subLen1D q k (α j)

private def subBox (a : Sites d L) (q k : ℕ)
    (α : Fin d.toNat → Fin (q / k)) : Region d L :=
  (boxIdx (subLen q k α)).image (boxPt (subCorner a q k α))

private lemma subBox_subset_cube {q k : ℕ} (hqL : q ≤ L) (hk : 1 ≤ k) (hkq : k ≤ q)
    (a : Sites d L) (α : Fin d.toNat → Fin (q / k)) :
    subBox a q k α ⊆ cube q a := by
  intro x hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
  rw [cube, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun j => ?_⟩
  have hvj : v j < subLen1D q k (α j) :=
    Finset.mem_range.mp (Fintype.mem_piFinset.mp hv j)
  have hb := (subLen1D_bounds hk hkq (α j)).2.2
  have hdiff : boxPt (subCorner a q k α) v j - a j =
      ((((α j).1 * k + v j : ℕ)) : ZMod L) := by
    simp only [boxPt, subCorner, Nat.cast_add]
    ring
  rw [hdiff, ZMod.val_natCast_of_lt (by omega)]
  omega

omit [NeZero L] in
private lemma subBox_pairwiseDisjoint {q k : ℕ} (hqL : q ≤ L) (hk : 1 ≤ k) (hkq : k ≤ q)
    (a : Sites d L) :
    (Set.univ : Set (Fin d.toNat → Fin (q / k))).PairwiseDisjoint (subBox a q k) := by
  intro α₁ _ α₂ _ hne
  change Disjoint (subBox a q k α₁) (subBox a q k α₂)
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  obtain ⟨v₁, hv₁, he₁⟩ := Finset.mem_image.mp hx₁
  obtain ⟨v₂, hv₂, he₂⟩ := Finset.mem_image.mp hx₂
  funext j
  apply Fin.ext
  have hv₁j : v₁ j < subLen1D q k (α₁ j) :=
    Finset.mem_range.mp (Fintype.mem_piFinset.mp hv₁ j)
  have hv₂j : v₂ j < subLen1D q k (α₂ j) :=
    Finset.mem_range.mp (Fintype.mem_piFinset.mp hv₂ j)
  have hb₁ := (subLen1D_bounds hk hkq (α₁ j)).2.2
  have hb₂ := (subLen1D_bounds hk hkq (α₂ j)).2.2
  have hval_eq : (α₁ j).1 * k + v₁ j = (α₂ j).1 * k + v₂ j := by
    have hz : ((((α₁ j).1 * k + v₁ j : ℕ)) : ZMod L) =
        ((((α₂ j).1 * k + v₂ j : ℕ)) : ZMod L) := by
      have hc := congrFun (he₁.trans he₂.symm) j
      simp only [boxPt, subCorner] at hc
      rw [add_assoc, add_assoc, ← Nat.cast_add, ← Nat.cast_add] at hc
      exact add_left_cancel hc
    have hv := congrArg ZMod.val hz
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  by_contra hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h1 : (α₁ j).1 + 1 < q / k := lt_of_le_of_lt hlt (α₂ j).2
    have hlen1 : subLen1D q k (α₁ j) = k := by simp [subLen1D, h1]
    have hle2 : ((α₁ j).1 + 1) * k ≤ (α₂ j).1 * k := Nat.mul_le_mul_right k hlt
    rw [add_mul, one_mul] at hle2
    omega
  · have h2 : (α₂ j).1 + 1 < q / k := lt_of_le_of_lt hgt (α₁ j).2
    have hlen2 : subLen1D q k (α₂ j) = k := by simp [subLen1D, h2]
    have hle1 : ((α₂ j).1 + 1) * k ≤ (α₁ j).1 * k := Nat.mul_le_mul_right k hgt
    rw [add_mul, one_mul] at hle1
    omega

private lemma biUnion_subBox_eq_cube {q k : ℕ} (hqL : q ≤ L) (hk : 1 ≤ k) (hkq : k ≤ q)
    (a : Sites d L) :
    Finset.univ.biUnion (subBox a q k) = cube q a := by
  have hm_pos : 0 < q / k := Nat.div_pos hkq (by omega)
  apply Finset.Subset.antisymm
  · exact Finset.biUnion_subset.mpr fun α _ => subBox_subset_cube hqL hk hkq a α
  · intro x hx
    have hu : ∀ j, (x j - a j).val < q := (Finset.mem_filter.mp hx).2
    let α : Fin d.toNat → Fin (q / k) := fun j =>
      ⟨min ((x j - a j).val / k) (q / k - 1), by omega⟩
    let v : Fin d.toNat → ℕ := fun j => (x j - a j).val - (α j).1 * k
    have hv_bounds : ∀ j, (α j).1 * k ≤ (x j - a j).val ∧ v j < subLen1D q k (α j) := by
      intro j
      have huq : (x j - a j).val < q := hu j
      have hdiv_le : ((x j - a j).val / k) * k ≤ (x j - a j).val :=
        Nat.div_mul_le_self (x j - a j).val k
      by_cases hlt : (x j - a j).val / k < q / k - 1
      · have hα : (α j).1 = (x j - a j).val / k := Nat.min_eq_left hlt.le
        have h1 : (α j).1 + 1 < q / k := by omega
        have hlen : subLen1D q k (α j) = k := by simp [subLen1D, h1]
        have hrem : (x j - a j).val - ((x j - a j).val / k) * k < k := by
          have hd := Nat.div_add_mod (x j - a j).val k
          have hm := Nat.mod_lt (x j - a j).val (by omega : 0 < k)
          rw [mul_comm] at hd
          omega
        refine ⟨by rw [hα]; exact hdiv_le, ?_⟩
        dsimp only [v]
        rw [hα, hlen]
        exact hrem
      · have hge : q / k - 1 ≤ (x j - a j).val / k := le_of_not_gt hlt
        have hα : (α j).1 = q / k - 1 := Nat.min_eq_right hge
        have hle1 : (α j).1 * k ≤ (x j - a j).val := by
          rw [hα]; exact (Nat.mul_le_mul_right k hge).trans hdiv_le
        have h1 : ¬ ((α j).1 + 1 < q / k) := by omega
        have hlen : subLen1D q k (α j) = q - (α j).1 * k := by simp [subLen1D, h1]
        refine ⟨hle1, ?_⟩
        dsimp only [v]
        rw [hlen]
        omega
    refine Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ α, Finset.mem_image.mpr ⟨v, ?_, ?_⟩⟩
    · exact Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr (hv_bounds j).2
    · funext j
      simp only [boxPt, subCorner]
      rw [add_assoc, ← Nat.cast_add,
        show (α j).1 * k + v j = (x j - a j).val from Nat.add_sub_of_le (hv_bounds j).1,
        ZMod.natCast_zmod_val, add_sub_cancel]

private lemma kinBox_le_kinetic_image (hL3 : 3 ≤ L) (c : Sites d L)
    (ℓ : Fin d.toNat → ℕ) (hℓ : ∀ j, ℓ j ≤ L) (f : Wave d L) :
    kinBox (stdSign _) c ℓ f ≤ kinetic d ((boxIdx ℓ).image (boxPt c)) f := by
  set B := (boxIdx ℓ).image (boxPt c)
  have hinj := Exclusion.boxPt_injOn c hℓ
  have h1_ne_neg1 : (1 : ZMod L) ≠ -1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod L) = 0 := by
      have : (1 : ZMod L) + 1 = 0 := eq_neg_iff_add_eq_zero.mp h
      exact_mod_cast this
    have hv := congrArg ZMod.val h2
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  let P : Finset ((Fin d.toNat → ℕ) × Fin d.toNat × Bool) :=
    (boxIdx ℓ ×ˢ (Finset.univ ×ˢ Finset.univ)).filter fun t => t.1 t.2.1 + 1 < ℓ t.2.1
  let E : ((Fin d.toNat → ℕ) × Fin d.toNat × Bool) → Sites d L × Sites d L := fun t =>
    if t.2.2 then (boxPt c t.1, boxPt c (t.1 + Pi.single t.2.1 1))
    else (boxPt c (t.1 + Pi.single t.2.1 1), boxPt c t.1)
  have hE_mem : ∀ t ∈ P, E t ∈ bonds d L B := by
    intro t ht
    obtain ⟨ht_prod, ht_lt⟩ := Finset.mem_filter.mp ht
    have hv : t.1 ∈ boxIdx ℓ := (Finset.mem_product.mp ht_prod).1
    have hv' : t.1 + Pi.single t.2.1 1 ∈ boxIdx ℓ := by
      rw [Exclusion.add_single_eq_update]
      exact Exclusion.update_mem_boxIdx hv ht_lt
    have hxB : boxPt c t.1 ∈ B := Finset.mem_image_of_mem _ hv
    have hyB : boxPt c (t.1 + Pi.single t.2.1 1) ∈ B := Finset.mem_image_of_mem _ hv'
    have hstep : boxPt c (t.1 + Pi.single t.2.1 1) =
        boxPt c t.1 + Pi.single t.2.1 1 := by
      funext i
      by_cases hi : i = t.2.1
      · subst hi; simp [boxPt, add_assoc]
      · simp [boxPt, hi]
    have hadj : (torusGraph d.toNat L).Adj (boxPt c t.1)
        (boxPt c (t.1 + Pi.single t.2.1 1)) := by
      refine ⟨fun he => ?_, t.2.1, Or.inl hstep⟩
      have hve := congrFun (hinj hv hv' he) t.2.1
      simp at hve
    have hadj' : (torusGraph d.toNat L).Adj (boxPt c (t.1 + Pi.single t.2.1 1))
        (boxPt c t.1) := ((torusGraph d.toNat L).adj_comm _ _).mp hadj
    rcases hb : t.2.2 with _ | _
    · dsimp only [E]; rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hyB, hxB⟩, hadj'⟩
    · dsimp only [E]; rw [hb]; simp only [↓reduceIte]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxB, hyB⟩, hadj⟩
  have hE_inj : Set.InjOn E (P : Set _) := by
    intro t₁ ht₁ t₂ ht₂ he
    rw [Finset.mem_coe] at ht₁ ht₂
    obtain ⟨hp₁, hlt₁⟩ := Finset.mem_filter.mp ht₁
    obtain ⟨hp₂, hlt₂⟩ := Finset.mem_filter.mp ht₂
    have hv₁ : t₁.1 ∈ boxIdx ℓ := (Finset.mem_product.mp hp₁).1
    have hv₂ : t₂.1 ∈ boxIdx ℓ := (Finset.mem_product.mp hp₂).1
    have hv₁' : t₁.1 + Pi.single t₁.2.1 1 ∈ boxIdx ℓ :=
      Exclusion.add_single_eq_update t₁.1 t₁.2.1 ▸ Exclusion.update_mem_boxIdx hv₁ hlt₁
    have hv₂' : t₂.1 + Pi.single t₂.2.1 1 ∈ boxIdx ℓ :=
      Exclusion.add_single_eq_update t₂.1 t₂.2.1 ▸ Exclusion.update_mem_boxIdx hv₂ hlt₂
    have hstep_diff : ∀ (v : Fin d.toNat → ℕ) (j : Fin d.toNat),
        boxPt c (v + Pi.single j 1) - boxPt c v = Pi.single j 1 := by
      intro v j; funext i
      by_cases hi : i = j
      · subst hi; simp [boxPt]
      · simp [boxPt, hi]
    have hb_eq : t₁.2.2 = t₂.2.2 := by
      rcases hb₁ : t₁.2.2 with _ | _ <;> rcases hb₂ : t₂.2.2 with _ | _
      · rfl
      · exfalso
        dsimp only [E] at he
        rw [hb₁, hb₂] at he
        simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at he
        have hd : boxPt c t₁.1 - boxPt c (t₁.1 + Pi.single t₁.2.1 1) =
            boxPt c (t₂.1 + Pi.single t₂.2.1 1) - boxPt c t₂.1 := by
          rw [he.1, he.2]
        rw [show boxPt c t₁.1 - boxPt c (t₁.1 + Pi.single t₁.2.1 1) =
            -(boxPt c (t₁.1 + Pi.single t₁.2.1 1) - boxPt c t₁.1) by abel,
          hstep_diff, hstep_diff] at hd
        have hcoord := congrFun hd t₂.2.1
        by_cases hj : t₂.2.1 = t₁.2.1
        · rw [hj] at hcoord; simp at hcoord; exact h1_ne_neg1 hcoord.symm
        · simp [hj] at hcoord
          have h10 : (1 : ZMod L) = 0 := hcoord.symm
          have hv := congrArg ZMod.val h10
          rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
          omega
      · exfalso
        dsimp only [E] at he
        rw [hb₁, hb₂] at he
        simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at he
        have hd : boxPt c (t₁.1 + Pi.single t₁.2.1 1) - boxPt c t₁.1 =
            boxPt c t₂.1 - boxPt c (t₂.1 + Pi.single t₂.2.1 1) := by
          rw [he.1, he.2]
        rw [show boxPt c t₂.1 - boxPt c (t₂.1 + Pi.single t₂.2.1 1) =
            -(boxPt c (t₂.1 + Pi.single t₂.2.1 1) - boxPt c t₂.1) by abel,
          hstep_diff, hstep_diff] at hd
        have hcoord := congrFun hd t₁.2.1
        by_cases hj : t₁.2.1 = t₂.2.1
        · rw [hj] at hcoord; simp at hcoord; exact h1_ne_neg1 hcoord
        · simp [hj] at hcoord
          have hv := congrArg ZMod.val hcoord
          rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
          omega
      · rfl
    rcases hb₂ : t₂.2.2 with _ | _
    · have hb₁ : t₁.2.2 = false := hb_eq.trans hb₂
      dsimp only [E] at he
      rw [hb₁, hb₂] at he
      simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at he
      have ht1_eq : t₁.1 = t₂.1 := hinj hv₁ hv₂ he.2
      have ht1'_eq : t₁.1 + Pi.single t₁.2.1 1 = t₂.1 + Pi.single t₂.2.1 1 :=
        hinj hv₁' hv₂' he.1
      rw [ht1_eq] at ht1'_eq
      have hsingle := add_left_cancel ht1'_eq
      have hj_eq : t₁.2.1 = t₂.2.1 := by
        by_contra hne
        have hc := congrFun hsingle t₁.2.1
        simp [hne] at hc
      exact Prod.ext ht1_eq (Prod.ext hj_eq (hb₁.trans hb₂.symm))
    · have hb₁ : t₁.2.2 = true := hb_eq.trans hb₂
      dsimp only [E] at he
      rw [hb₁, hb₂] at he
      simp only [↓reduceIte, Prod.mk.injEq] at he
      have ht1_eq : t₁.1 = t₂.1 := hinj hv₁ hv₂ he.1
      have ht1'_eq : t₁.1 + Pi.single t₁.2.1 1 = t₂.1 + Pi.single t₂.2.1 1 :=
        hinj hv₁' hv₂' he.2
      rw [ht1_eq] at ht1'_eq
      have hsingle := add_left_cancel ht1'_eq
      have hj_eq : t₁.2.1 = t₂.2.1 := by
        by_contra hne
        have hc := congrFun hsingle t₁.2.1
        simp [hne] at hc
      exact Prod.ext ht1_eq (Prod.ext hj_eq (hb₁.trans hb₂.symm))
  have hkinBox_eq : kinBox (stdSign _) c ℓ f =
      ∑ t ∈ P, (fun e : Sites d L × Sites d L => ordCost (stdSign _) e.1 e.2 f) (E t) := by
    unfold kinBox
    dsimp only [P]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool]
    split_ifs with h
    · dsimp only [E]; simp
    · simp
  rw [hkinBox_eq,
    ← Finset.sum_image (f := fun e : Sites d L × Sites d L => ordCost (stdSign _) e.1 e.2 f) hE_inj]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.image_subset_iff.mpr hE_mem)
    (fun e _ _ => ordCost_nn e.1 e.2 f)

/-- Master discrete subbox exclusion estimate on `cube q a` (`1 ≤ k ≤ q`, `3 ≤ L`). -/
theorem occupation_cube_le_of_step (hL3 : 3 ≤ L) {q k : ℕ} (hqL : q ≤ L)
    (hk : 1 ≤ k) (hkq : k ≤ q) (a : Sites d L) (f : Wave d L) :
    occupation d (cube q a) f ≤
      ((q / k : ℕ) : ℝ) ^ d.toNat * nsq f +
        8 * Exclusion.walkConst d.toNat 2 * (k : ℝ) ^ 2 * kinetic d (cube q a) f := by
  have hd2 : 2 ≤ d.toNat := by cases d <;> decide
  have hW := Exclusion.walkConst_pos d.toNat 2
  have hpdisj := subBox_pairwiseDisjoint (d := d) hqL hk hkq a
  have hbiU := biUnion_subBox_eq_cube (d := d) hqL hk hkq a
  have hocc_split : occupation d (cube q a) f =
      ∑ α : Fin d.toNat → Fin (q / k), occupation d (subBox a q k α) f := by
    rw [← hbiU]
    unfold occupation
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    have hset : holes η ∩ Finset.univ.biUnion (subBox a q k) =
        Finset.univ.biUnion (fun α => holes η ∩ subBox a q k α) := by
      ext x; simp [Finset.mem_biUnion]
    have hdisj_η : (Set.univ : Set (Fin d.toNat → Fin (q / k))).PairwiseDisjoint
        (fun α => holes η ∩ subBox a q k α) := by
      intro α₁ h₁ α₂ h₂ hne
      exact (hpdisj h₁ h₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
    rw [hset, Finset.card_biUnion (by simpa using hdisj_η), Nat.cast_sum]
  have hkin_split : ∑ α : Fin d.toNat → Fin (q / k),
      kinBox (stdSign _) (subCorner a q k α) (subLen q k α) f ≤ kinetic d (cube q a) f := by
    have heach : ∀ α : Fin d.toNat → Fin (q / k),
        kinBox (stdSign _) (subCorner a q k α) (subLen q k α) f ≤
          kinetic d (subBox a q k α) f := by
      intro α
      refine kinBox_le_kinetic_image hL3 _ _ (fun j => ?_) f
      dsimp only [subLen]
      have hb := subLen1D_bounds hk hkq (α j)
      omega
    refine (Finset.sum_le_sum fun α _ => heach α).trans ?_
    unfold kinetic
    have hbdisj : ((Finset.univ : Finset (Fin d.toNat → Fin (q / k))) : Set _).PairwiseDisjoint
        (fun α => bonds d L (subBox a q k α)) := by
      intro α₁ _ α₂ _ hne
      change Disjoint (bonds d L (subBox a q k α₁)) (bonds d L (subBox a q k α₂))
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      have hx₁ : e.1 ∈ subBox a q k α₁ := (Finset.mem_product.mp (Finset.mem_filter.mp he₁).1).1
      have hx₂ : e.1 ∈ subBox a q k α₂ := (Finset.mem_product.mp (Finset.mem_filter.mp he₂).1).1
      exact Finset.disjoint_left.mp (hpdisj trivial trivial hne) hx₁ hx₂
    rw [← Finset.sum_biUnion hbdisj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun e _ _ => ordCost_nn e.1 e.2 f)
    intro e he
    obtain ⟨α, _, heα⟩ := Finset.mem_biUnion.mp he
    obtain ⟨hp, hadj⟩ := Finset.mem_filter.mp heα
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    have hsub := subBox_subset_cube hqL hk hkq a α
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1, hsub h2⟩, hadj⟩
  have hbox_each : ∀ α : Fin d.toNat → Fin (q / k),
      occupation d (subBox a q k α) f ≤
        nsq f + 8 * Exclusion.walkConst d.toNat 2 * (k : ℝ) ^ 2 *
          kinBox (stdSign _) (subCorner a q k α) (subLen q k α) f := by
    intro α
    have hℓ_L : ∀ j, subLen q k α j ≤ L := fun j => by
      dsimp only [subLen]
      have hb := subLen1D_bounds hk hkq (α j); omega
    have hℓ_all : ∀ j, 1 ≤ subLen q k α j ∧ subLen q k α j ≤ L ∧ subLen q k α j ≤ 2 * k := by
      intro j
      dsimp only [subLen]
      have hb := subLen1D_bounds hk hkq (α j)
      exact ⟨by omega, by omega, hb.2.1⟩
    have hκ : ∀ i j, subLen q k α i ≤ 2 * subLen q k α j := by
      intro i j
      dsimp only [subLen]
      have hbi := subLen1D_bounds hk hkq (α i)
      have hbj := subLen1D_bounds hk hkq (α j)
      omega
    have hexcl := Exclusion.box_exclusion_const hd2 (stdSign _)
      (subCorner a q k α) (subLen q k α) (2 * k) f hℓ_all hκ
    have hmul := mul_le_mul_of_nonneg_left hexcl
      (show 0 ≤ 2 * Exclusion.walkConst d.toNat 2 * ((2 * k : ℕ) : ℝ) ^ 2 by positivity)
    set bh : TJConf (Sites d L) → ℕ := boxHoles (subCorner a q k α) (subLen q k α)
    have hcancel : (2 * Exclusion.walkConst d.toNat 2 * ((2 * k : ℕ) : ℝ) ^ 2) *
        ((2 * Exclusion.walkConst d.toNat 2)⁻¹ / ((2 * k : ℕ) : ℝ) ^ 2 *
          ∑ η, (if 2 ≤ bh η then ((bh η : ℕ) : ℝ) else 0) * ‖f η‖ ^ 2) =
        ∑ η, (if 2 ≤ bh η then ((bh η : ℕ) : ℝ) else 0) * ‖f η‖ ^ 2 := by
      have h2k_ne : ((2 * k : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hW.ne', h2k_ne]
    change (2 * Exclusion.walkConst d.toNat 2 * ((2 * k : ℕ) : ℝ) ^ 2) *
        ((2 * Exclusion.walkConst d.toNat 2)⁻¹ / ((2 * k : ℕ) : ℝ) ^ 2 *
          ∑ η, (if 2 ≤ bh η then ((bh η : ℕ) : ℝ) else 0) * ‖f η‖ ^ 2) ≤
      (2 * Exclusion.walkConst d.toNat 2 * ((2 * k : ℕ) : ℝ) ^ 2) *
        kinBox (stdSign _) (subCorner a q k α) (subLen q k α) f at hmul
    rw [hcancel] at hmul
    have hrhs_eq : (2 * Exclusion.walkConst d.toNat 2 * ((2 * k : ℕ) : ℝ) ^ 2) *
        kinBox (stdSign _) (subCorner a q k α) (subLen q k α) f =
        8 * Exclusion.walkConst d.toNat 2 * (k : ℝ) ^ 2 *
          kinBox (stdSign _) (subCorner a q k α) (subLen q k α) f := by
      push_cast; ring
    rw [hrhs_eq] at hmul
    have hocc_le : occupation d (subBox a q k α) f ≤
        nsq f + ∑ η, (if 2 ≤ bh η then ((bh η : ℕ) : ℝ) else 0) * ‖f η‖ ^ 2 := by
      unfold occupation nsq
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun η _ => ?_
      have hbh : bh η = (holes η ∩ subBox a q k α).card :=
        Exclusion.boxHoles_eq (subCorner a q k α) hℓ_L η
      change ((holes η ∩ subBox a q k α).card : ℝ) * ‖f η‖ ^ 2 ≤ _
      rw [← hbh]
      set n := bh η
      have hn : (n : ℝ) ≤ 1 + if 2 ≤ n then (n : ℝ) else 0 := by
        split_ifs with h2
        · linarith
        · have : n ≤ 1 := by omega
          have hcast : (n : ℝ) ≤ 1 := by exact_mod_cast this
          linarith
      linarith [mul_le_mul_of_nonneg_right hn (sq_nonneg ‖f η‖)]
    linarith
  rw [hocc_split]
  refine (Finset.sum_le_sum fun α _ => hbox_each α).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  push_cast
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hkin_split (by positivity))

/-- Rescaled single-cube two-hole bound: for every `ε' > 0`, there exist `C_eps, R_eps > 0`
(depending only on `d` and `ε'`) such that for `R ≥ R_eps` and `1 ≤ q / R`,
`occupation d (cube q a) f ≤ ε' * (R² * kinetic d (cube q a) f) + C_eps * (q / R)^d * nsq f`. -/
theorem occupation_cube_eps (d : Dim) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ C_eps R_eps : ℝ, 0 < C_eps ∧ 1 ≤ R_eps ∧
      ∀ {L q : ℕ} [NeZero L], 3 ≤ L → q ≤ L →
      ∀ {R : ℝ}, R_eps ≤ R → 1 ≤ (q : ℝ) / R →
      ∀ (a : Sites d L) (f : Wave d L),
        occupation d (cube q a) f ≤
          ε' * (R ^ 2 * kinetic d (cube q a) f) +
            C_eps * ((q : ℝ) / R) ^ d.toNat * nsq f := by
  let W : ℝ := 8 * Exclusion.walkConst d.toNat 2
  have hW : 0 < W := by have := Exclusion.walkConst_pos d.toNat 2; dsimp only [W]; positivity
  let t : ℝ := min (1 / 2) (Real.sqrt (ε' / W))
  have ht_pos : 0 < t := lt_min (by norm_num) (Real.sqrt_pos.mpr (div_pos hε' hW))
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_sq : W * t ^ 2 ≤ ε' := by
    have hle : t ≤ Real.sqrt (ε' / W) := min_le_right _ _
    have hsq : t ^ 2 ≤ ε' / W := by
      calc
        t ^ 2 ≤ Real.sqrt (ε' / W) ^ 2 := pow_le_pow_left₀ ht_pos.le hle 2
        _ = ε' / W := Real.sq_sqrt (div_pos hε' hW).le
    have hm := mul_le_mul_of_nonneg_left hsq hW.le
    rwa [mul_div_cancel₀ _ hW.ne'] at hm
  refine ⟨(2 / t) ^ d.toNat, max 1 (2 / t), by positivity, le_max_left _ _, ?_⟩
  intro L q _ hL3 hqL R hR hs₁ a f
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hR)
  have htR2 : 2 ≤ t * R := by
    have h1 : 2 / t ≤ R := (le_max_right _ _).trans hR
    have h2 := (div_le_iff₀ ht_pos).mp h1
    linarith
  have hRq : R ≤ (q : ℝ) := (one_le_div hR_pos).mp hs₁
  let k : ℕ := ⌊t * R⌋₊
  have hk2 : 2 ≤ k := Nat.le_floor htR2
  have hk1 : 1 ≤ k := by omega
  have hk_le_tR : (k : ℝ) ≤ t * R := Nat.floor_le (by positivity)
  have hkq : k ≤ q := by
    have htR_le_R : t * R ≤ (1 / 2 : ℝ) * R := mul_le_mul_of_nonneg_right ht_half hR_pos.le
    have hcast : (k : ℝ) ≤ (q : ℝ) := by linarith
    exact_mod_cast hcast
  have hk_gt : t * R / 2 ≤ (k : ℝ) := by
    have hlt : t * R - 1 < (k : ℝ) := sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one (t * R))
    linarith
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hdiv_le : ((q / k : ℕ) : ℝ) ≤ (2 / t) * ((q : ℝ) / R) := by
    have h1 : ((q / k : ℕ) : ℝ) * (k : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self q k
    have h2 : ((q / k : ℕ) : ℝ) ≤ (q : ℝ) / (k : ℝ) := (le_div_iff₀ hk_pos).mpr h1
    have h3 : (q : ℝ) / (k : ℝ) ≤ (q : ℝ) / (t * R / 2) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg q) (by positivity) hk_gt
    refine h2.trans (h3.trans_eq ?_)
    field_simp [ht_pos.ne', hR_pos.ne']
  have hpow_le : ((q / k : ℕ) : ℝ) ^ d.toNat ≤
      (2 / t) ^ d.toNat * ((q : ℝ) / R) ^ d.toNat := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv_le d.toNat
  have hW_le : W * (k : ℝ) ^ 2 ≤ ε' * R ^ 2 := by
    calc
      W * (k : ℝ) ^ 2 ≤ W * (t * R) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le_tR 2) hW.le
      _ = (W * t ^ 2) * R ^ 2 := by ring
      _ ≤ ε' * R ^ 2 := mul_le_mul_of_nonneg_right ht_sq (sq_nonneg R)
  have hbase := occupation_cube_le_of_step hL3 hqL hk1 hkq a f
  have hkin_nn : 0 ≤ kinetic d (cube q a) f :=
    Finset.sum_nonneg fun e _ => ordCost_nn e.1 e.2 f
  have hm1 := mul_le_mul_of_nonneg_right hpow_le (nsq_nonneg f)
  have hm2 := mul_le_mul_of_nonneg_right hW_le hkin_nn
  change occupation d (cube q a) f ≤
    ((q / k : ℕ) : ℝ) ^ d.toNat * nsq f + W * (k : ℝ) ^ 2 * kinetic d (cube q a) f at hbase
  linarith

/-- Rescaled local kinetic energy `𝒦_Q = R² k_{5Q}(f)` of Section 5 and Section 6. -/
def cubeKinetic (d : Dim) {L : ℕ} [NeZero L] (R : ℝ) (q : ℕ)
    (f : Wave d L) (a : Sites d L) : ℝ :=
  R ^ 2 * kinetic d (fiveCube d L q a) f

lemma cubeKinetic_nonneg (R : ℝ) (q : ℕ) (f : Wave d L) (a : Sites d L) :
    0 ≤ cubeKinetic d R q f a :=
  mul_nonneg (sq_nonneg R) (Finset.sum_nonneg fun e _ => ordCost_nn e.1 e.2 f)

/-- Rescaled `3Q` two-hole bound at the start of Section 6:
`⟨n_{3Q}⟩_f ≤ ε' * 𝒦_Q + C_{ε'} * s₁^d * ‖f‖²`. -/
theorem occupation_enlarged_eps (d : Dim) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ C_eps R_eps : ℝ, 0 < C_eps ∧ 1 ≤ R_eps ∧
      ∀ {L q : ℕ} [NeZero L], 3 ≤ L → ∀ (_ : Grid d L q),
      ∀ {R : ℝ}, R_eps ≤ R → 1 ≤ (q : ℝ) / R →
      ∀ {a : Sites d L}, a ∈ corners d L q → ∀ (f : Wave d L),
        occupation d (enlarged d L q a) f ≤
          ε' * cubeKinetic d R q f a +
            C_eps * ((q : ℝ) / R) ^ d.toNat * nsq f := by
  have hε_sub : 0 < ε' / (3 : ℝ) ^ d.toNat := div_pos hε' (by positivity)
  obtain ⟨C₀, R₀, hC₀, hR₀, hcube⟩ := occupation_cube_eps d hε_sub
  refine ⟨(3 : ℝ) ^ d.toNat * C₀, R₀, by positivity, hR₀, ?_⟩
  intro L q _ hL3 D R hR hs₁ a ha f
  have hqL : q ≤ L := Nat.le_of_dvd (NeZero.pos L) D.divides
  rw [enlarged_eq_nearCube_one D.positive D.divides ha]
  have hbiU_occ : occupation d (nearCube d L q 1 a) f ≤
      ∑ b ∈ neighborhood d q 1 a, occupation d (cube q b) f := by
    unfold occupation nearCube
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun η _ => ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hset : holes η ∩ (neighborhood d q 1 a).biUnion (cube q) =
        (neighborhood d q 1 a).biUnion (fun b => holes η ∩ cube q b) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_biUnion]
      exact ⟨fun ⟨h1, b, hb, h2⟩ => ⟨b, hb, h1, h2⟩,
        fun ⟨b, hb, h1, h2⟩ => ⟨h1, b, hb, h2⟩⟩
    rw [hset]
    exact_mod_cast Finset.card_biUnion_le
  have hsub_five : ∀ b ∈ neighborhood d q 1 a, cube q b ⊆ fiveCube d L q a := by
    intro b hb
    exact (Finset.subset_biUnion_of_mem (cube q) hb).trans (nearCube_mono (by decide : 1 ≤ 2) a)
  have hkin_mono : ∀ b ∈ neighborhood d q 1 a,
      R ^ 2 * kinetic d (cube q b) f ≤ cubeKinetic d R q f a := by
    intro b hb
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg R)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun e _ _ => ordCost_nn e.1 e.2 f)
    intro e he
    obtain ⟨hp, hadj⟩ := Finset.mem_filter.mp he
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    have hs := hsub_five b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs h1, hs h2⟩, hadj⟩
  have heach : ∀ b ∈ neighborhood d q 1 a,
      occupation d (cube q b) f ≤
        (ε' / (3 : ℝ) ^ d.toNat) * cubeKinetic d R q f a +
          C₀ * ((q : ℝ) / R) ^ d.toNat * nsq f := by
    intro b hb
    refine (hcube hL3 hqL hR hs₁ b f).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left (hkin_mono b hb) hε_sub.le) le_rfl
  have hcard : ((neighborhood d q 1 a).card : ℝ) ≤ (3 : ℝ) ^ d.toNat := by
    have hn := neighborhood_card (d := d) (L := L) (q := q) (r := 1) a
    exact_mod_cast hn
  calc
    occupation d (nearCube d L q 1 a) f
      ≤ ∑ b ∈ neighborhood d q 1 a, occupation d (cube q b) f := hbiU_occ
    _ ≤ ∑ _b ∈ neighborhood d q 1 a,
          ((ε' / (3 : ℝ) ^ d.toNat) * cubeKinetic d R q f a +
            C₀ * ((q : ℝ) / R) ^ d.toNat * nsq f) := Finset.sum_le_sum heach
    _ = ((neighborhood d q 1 a).card : ℝ) *
          ((ε' / (3 : ℝ) ^ d.toNat) * cubeKinetic d R q f a +
            C₀ * ((q : ℝ) / R) ^ d.toNat * nsq f) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 : ℝ) ^ d.toNat *
          ((ε' / (3 : ℝ) ^ d.toNat) * cubeKinetic d R q f a +
            C₀ * ((q : ℝ) / R) ^ d.toNat * nsq f) := by
        refine mul_le_mul_of_nonneg_right hcard ?_
        have := cubeKinetic_nonneg R q f a
        have := nsq_nonneg f
        positivity
    _ = ε' * cubeKinetic d R q f a +
          ((3 : ℝ) ^ d.toNat * C₀) * ((q : ℝ) / R) ^ d.toNat * nsq f := by
        field_simp

/-- Because `supp(D.χ a) ⊆ 3a = enlarged d L q a` and `|D.χ a| ≤ 1`, the expected smoothed
count is bounded by `occupation d (enlarged d L q a) f`. -/
lemma mean_blockCount_le_occupation_enlarged {q : ℕ} (D : Grid d L q)
    {a : Sites d L} (ha : a ∈ corners d L q) (f : Wave d L) :
    ∑ ξ, ‖f ξ‖ ^ 2 * blockCount (D.χ a) (holes ξ) ≤
      occupation d (enlarged d L q a) f := by
  unfold occupation
  refine Finset.sum_le_sum fun ξ _ => ?_
  rw [mul_comm (‖f ξ‖ ^ 2)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hsupp : ∀ x ∈ holes ξ, D.χ a x ≠ 0 → x ∈ enlarged d L q a := by
    intro x _ hne
    obtain ⟨y, hy, hdist⟩ := D.support a ha x hne
    let b := Whitney.cornerOf q x
    have hbc : b ∈ corners d L q := Whitney.cornerOf_mem_corners x
    have hxb : x ∈ cube q b := Whitney.mem_cube_cornerOf D.positive x
    have hba : torusMaxDist b a ≤ 1 * q :=
      torusMaxDist_corners_le_of_mem_cube D.positive D.divides hbc ha hxb hy (by omega)
    rw [enlarged_eq_nearCube_one D.positive D.divides ha]
    exact Finset.mem_biUnion.mpr ⟨b,
      (mem_neighborhood_iff D.positive D.divides ha hbc).mpr hba, hxb⟩
  calc
    blockCount (D.χ a) (holes ξ)
      = ∑ x ∈ holes ξ, D.χ a x ^ 2 := rfl
    _ = ∑ x ∈ holes ξ ∩ enlarged d L q a, D.χ a x ^ 2 := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun x hx hnot => ?_
        have h0 : D.χ a x = 0 := by_contra fun hne =>
          hnot (Finset.mem_inter.mpr ⟨hx, hsupp x hx hne⟩)
        simp [h0]
    _ ≤ ∑ _x ∈ holes ξ ∩ enlarged d L q a, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hr := D.range a ha x
        nlinarith [hr.1, hr.2]
    _ = ((holes ξ ∩ enlarged d L q a).card : ℝ) := by simp

end TwoHoleOccupation

/-! ### Part 3: Weighted kinetic/occupation functionals, hot-cube cutoffs, and Equation (6.2) -/

section HotCubes

private lemma abs_clip_sub_le (a b : ℝ) :
    |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
  have h1 := le_abs_self (a - b)
  have h2 := neg_le_abs (a - b)
  simp only [max_def, min_def]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

variable {d : Dim} {L q : ℕ} [NeZero L]

/-- Sitewise vacancy weight `⟨n_x⟩_f`. -/
def siteOccupation {V : Type*} [Fintype V] [DecidableEq V] (x : V)
    (f : TJConf V → ℝ) : ℝ :=
  ∑ η, if η x = none then ‖f η‖ ^ 2 else 0

lemma siteOccupation_nonneg {V : Type*} [Fintype V] [DecidableEq V] (x : V)
    (f : TJConf V → ℝ) : 0 ≤ siteOccupation x f :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

lemma sum_siteOccupation_eq (Y : Region d L) (f : Wave d L) :
    ∑ x ∈ Y, siteOccupation x f = occupation d Y f := by
  unfold siteOccupation occupation
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hset : Y.filter (fun x => η x = none) = holes η ∩ Y := by
    ext x; simp [Finset.mem_inter, and_comm]
  rw [hset]

/-- Weighted hole occupation `⟨φ f, φ f⟩ = ∑_x φ(x)² ⟨n_x⟩_f`. -/
def weightedOccupation {V : Type*} [Fintype V] [DecidableEq V] (φ : V → ℝ)
    (f : TJConf V → ℝ) : ℝ :=
  ∑ x, φ x ^ 2 * siteOccupation x f

lemma weightedOccupation_nonneg {V : Type*} [Fintype V] [DecidableEq V] (φ : V → ℝ)
    (f : TJConf V → ℝ) : 0 ≤ weightedOccupation φ f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (siteOccupation_nonneg x f)

/-- Ordered bond hopping cost for the one-hole amplitude multiplied by `φ`. -/
def weightedOrdCost {V : Type*} [Fintype V] [DecidableEq V] (s : SignRule V)
    (φ : V → ℝ) (x y : V) (f : TJConf V → ℝ) : ℝ :=
  ∑ η, if η x = none then
      (if η y = none then φ x ^ 2 * ‖f η‖ ^ 2
       else (1 / 2) * ‖φ y • f (swapAt x y η) - (φ x * holeSign s x y η) • f η‖ ^ 2)
    else 0

lemma weightedOrdCost_nonneg {V : Type*} [Fintype V] [DecidableEq V] (s : SignRule V)
    (φ : V → ℝ) (x y : V) (f : TJConf V → ℝ) :
    0 ≤ weightedOrdCost s φ x y f :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- Rescaled weighted kinetic energy `𝒦[φ f]` of Section 4.4 and Section 6. -/
def weightedKinetic (d : Dim) {L : ℕ} [NeZero L] (R : ℝ) (φ : Sites d L → ℝ)
    (f : Wave d L) : ℝ :=
  R ^ 2 * ∑ e ∈ bonds d L Finset.univ, weightedOrdCost (stdSign _) φ e.1 e.2 f

/-- Hot cubes `𝒴 = {Q ∈ corners : dist(Q) ≤ M ∧ 𝒦_Q ≥ C₂ s₁^d ‖f‖²}`. -/
def hotCubes (d : Dim) (L q M : ℕ) [NeZero L] (R C₂ : ℝ)
    (u : Sites d L → Kind) (f : Wave d L) : Finset (Sites d L) :=
  (corners d L q).filter fun a =>
    withinDist d L q u M a ∧ C₂ * ((q : ℝ) / R) ^ d.toNat * nsq f ≤ cubeKinetic d R q f a

/-- Radius-truncated hot cubes `𝒴_r = {Q ∈ 𝒴 : dist(Q) ≤ r - 8}`. -/
def hotCubesAt (d : Dim) (L q M : ℕ) [NeZero L] (R C₂ : ℝ)
    (u : Sites d L → Kind) (f : Wave d L) (r : ℕ) : Finset (Sites d L) :=
  (hotCubes d L q M R C₂ u f).filter fun a => withinDist d L q u (r - 8) a

/-- Enlarged hot zone `𝒴_r^+`, the `5`-step cube neighborhood of `𝒴_r` (so that every cube
outside `𝒴_r^+` has its entire `5Q` neighborhood disjoint from `supp(ψ̃_r)`). -/
def hotZone (d : Dim) (L q M : ℕ) [NeZero L] (R C₂ : ℝ)
    (u : Sites d L → Kind) (f : Wave d L) (r : ℕ) : Finset (Sites d L) :=
  (hotCubesAt d L q M R C₂ u f r).biUnion (neighborhood d q 5)

/-- Core site region `⋃_{Q ∈ 𝒴_r} 5Q` on which `ψ̃_r = 1`. -/
def hotCore (d : Dim) (L q M : ℕ) [NeZero L] (R C₂ : ℝ)
    (u : Sites d L → Kind) (f : Wave d L) (r : ℕ) : Region d L :=
  (hotCubesAt d L q M R C₂ u f r).biUnion (fiveCube d L q)

/-- Smooth ramp angle in `[0, π / 2]` interpolating over distance `q / 2` from `U`. -/
def hotAngle (q : ℕ) (U : Region d L) (x : Sites d L) : ℝ :=
  if U.Nonempty then
    (Real.pi / 2) * max 0 (min 1 (1 - 2 * (Whitney.torusDist U x : ℝ) / (q : ℝ)))
  else 0

/-- Retained cutoff `ψ_r = cos(hotAngle)`. -/
def psiHot (q : ℕ) (U : Region d L) (x : Sites d L) : ℝ :=
  Real.cos (hotAngle q U x)

/-- Hot-region cutoff `ψ̃_r = sin(hotAngle)`. -/
def psiTildeHot (q : ℕ) (U : Region d L) (x : Sites d L) : ℝ :=
  Real.sin (hotAngle q U x)

omit [NeZero L] in
lemma hotAngle_mem_Icc (q : ℕ) (U : Region d L) (x : Sites d L) :
    hotAngle q U x ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
  unfold hotAngle
  have hpi := Real.pi_pos
  split_ifs
  · refine ⟨by positivity, ?_⟩
    have hle : max (0 : ℝ) (min 1 (1 - 2 * (Whitney.torusDist U x : ℝ) / (q : ℝ))) ≤ 1 :=
      max_le zero_le_one (min_le_left _ _)
    nlinarith
  · exact ⟨le_rfl, by positivity⟩

omit [NeZero L] in
lemma psiHot_mem_Icc (q : ℕ) (U : Region d L) (x : Sites d L) :
    psiHot q U x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨_, h1⟩ := hotAngle_mem_Icc q U x
  exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩, Real.cos_le_one _⟩

omit [NeZero L] in
lemma psiTildeHot_mem_Icc (q : ℕ) (U : Region d L) (x : Sites d L) :
    psiTildeHot q U x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, _⟩ := hotAngle_mem_Icc q U x
  exact ⟨Real.sin_nonneg_of_mem_Icc ⟨h0, by linarith [Real.pi_pos]⟩, Real.sin_le_one _⟩

omit [NeZero L] in
lemma psiHot_sq_add_psiTildeHot_sq (q : ℕ) (U : Region d L) (x : Sites d L) :
    psiHot q U x ^ 2 + psiTildeHot q U x ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq _

omit [NeZero L] in
lemma psiTildeHot_eq_one_of_mem {q : ℕ} {U : Region d L} {x : Sites d L} (hx : x ∈ U) :
    psiTildeHot q U x = 1 := by
  have hne : U.Nonempty := ⟨x, hx⟩
  unfold psiTildeHot hotAngle
  rw [ite_eq_left hne, Whitney.torusDist_eq_zero_of_mem hx]
  simp [Real.sin_pi_div_two]

omit [NeZero L] in
lemma hotAngle_eq_zero_of_far {q : ℕ} (hq : 0 < q) {U : Region d L} {x : Sites d L}
    (hfar : U = ∅ ∨ q ≤ 2 * Whitney.torusDist U x) :
    hotAngle q U x = 0 := by
  unfold hotAngle
  rcases hfar with rfl | hge
  · simp
  · split_ifs with hne
    · have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
      have hcast : (q : ℝ) ≤ 2 * (Whitney.torusDist U x : ℝ) := by exact_mod_cast hge
      have hdiv : 1 ≤ 2 * (Whitney.torusDist U x : ℝ) / (q : ℝ) := (one_le_div hq0).mpr hcast
      have hmin : min (1 : ℝ) (1 - 2 * (Whitney.torusDist U x : ℝ) / (q : ℝ)) ≤ 0 :=
        (min_le_right _ _).trans (by linarith)
      rw [max_eq_left hmin, mul_zero]
    · rfl

lemma psiHot_lipschitz {q : ℕ} (hq : 0 < q) (U : Region d L) {x y : Sites d L}
    (hadj : (torusGraph d.toNat L).Adj x y) :
    |psiHot q U x - psiHot q U y| ≤ 4 / (q : ℝ) ∧
      |psiTildeHot q U x - psiTildeHot q U y| ≤ 4 / (q : ℝ) := by
  have hangle : |hotAngle q U x - hotAngle q U y| ≤ 4 / (q : ℝ) := by
    unfold hotAngle
    split_ifs with hne
    · have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
      have hd : |(Whitney.torusDist U x : ℝ) - (Whitney.torusDist U y : ℝ)| ≤ 1 := by
        have h1 := Whitney.abs_torusDist_sub_le U x y
        rw [Whitney.torusMaxDist_of_adj hadj, Nat.cast_one] at h1
        exact h1
      set ax := 1 - 2 * (Whitney.torusDist U x : ℝ) / (q : ℝ)
      set ay := 1 - 2 * (Whitney.torusDist U y : ℝ) / (q : ℝ)
      have haxy : |ax - ay| ≤ 2 / (q : ℝ) := by
        have heq : ax - ay = -2 * ((Whitney.torusDist U x : ℝ) -
            (Whitney.torusDist U y : ℝ)) / (q : ℝ) := by
          dsimp only [ax, ay]; ring
        rw [heq, abs_div, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_of_pos hq0]
        exact div_le_div_of_nonneg_right (by linarith) hq0.le
      have hclip : |max 0 (min 1 ax) - max 0 (min 1 ay)| ≤ |ax - ay| :=
        abs_clip_sub_le ax ay
      rw [← mul_sub, abs_mul, abs_of_pos (half_pos Real.pi_pos)]
      have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_le_four]
      calc
        (Real.pi / 2) * |max 0 (min 1 ax) - max 0 (min 1 ay)|
          ≤ 2 * (2 / (q : ℝ)) :=
            mul_le_mul hpi (hclip.trans haxy) (abs_nonneg _) (by norm_num)
        _ = 4 / (q : ℝ) := by ring
    · simp; positivity
  exact ⟨(Real.abs_cos_sub_cos_le _ _).trans hangle,
    (Real.abs_sin_sub_sin_le _ _).trans hangle⟩

/-- Any site where `psiTildeHot ≠ 0` (or `psiHot ≠ 1`) belongs to a cube within `3` steps
of `𝒴_r` (and hence in `hotZone`). -/
lemma cornerOf_mem_neighborhood_three_of_hotAngle_ne_zero (hq : 0 < q) (hL : q ∣ L)
    {M r : ℕ} {R C₂ : ℝ} {u : Sites d L → Kind} {f : Wave d L} {x : Sites d L}
    (hne : hotAngle q (hotCore d L q M R C₂ u f r) x ≠ 0) :
    ∃ Q ∈ hotCubesAt d L q M R C₂ u f r,
      Whitney.cornerOf q x ∈ neighborhood d q 3 Q := by
  set U := hotCore d L q M R C₂ u f r
  have hUne : U.Nonempty := by
    by_contra hempty
    exact hne (hotAngle_eq_zero_of_far hq (Or.inl (Finset.not_nonempty_iff_eq_empty.mp hempty)))
  have hdist_lt : 2 * Whitney.torusDist U x < q := by
    by_contra hge
    exact hne (hotAngle_eq_zero_of_far hq (Or.inr (le_of_not_gt hge)))
  obtain ⟨z, hzU, hdz⟩ := Whitney.exists_mem_torusDist hUne x
  obtain ⟨Q, hQ, hz5⟩ := Finset.mem_biUnion.mp hzU
  obtain ⟨b, hb2, hzb⟩ := Finset.mem_biUnion.mp hz5
  have hQc : Q ∈ corners d L q := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1
  have hbc : b ∈ corners d L q := neighborhood_subset_corners hL hQc hb2
  have hxc : Whitney.cornerOf q x ∈ corners d L q := Whitney.cornerOf_mem_corners x
  have hxb_dist : torusMaxDist (Whitney.cornerOf q x) b ≤ 1 * q :=
    torusMaxDist_corners_le_of_mem_cube hq hL hxc hbc
      (Whitney.mem_cube_cornerOf hq x) hzb (by omega)
  have hbQ_dist : torusMaxDist b Q ≤ 2 * q :=
    (mem_neighborhood_iff hq hL hQc hbc).mp hb2
  refine ⟨Q, hQ, (mem_neighborhood_iff hq hL hQc hxc).mpr ?_⟩
  calc
    torusMaxDist (Whitney.cornerOf q x) Q
      ≤ torusMaxDist (Whitney.cornerOf q x) b + torusMaxDist b Q :=
        Whitney.torusMaxDist_triangle _ b Q
    _ ≤ 1 * q + 2 * q := Nat.add_le_add hxb_dist hbQ_dist
    _ = 3 * q := by ring

lemma psiHot_eq_one_outside_three (hq : 0 < q) (hL : q ∣ L)
    {M r : ℕ} {R C₂ : ℝ} {u : Sites d L → Kind} {f : Wave d L} {x : Sites d L}
    (hout : ∀ Q ∈ hotCubesAt d L q M R C₂ u f r,
      Whitney.cornerOf q x ∉ neighborhood d q 3 Q) :
    psiHot q (hotCore d L q M R C₂ u f r) x = 1 ∧
      psiTildeHot q (hotCore d L q M R C₂ u f r) x = 0 := by
  have h0 : hotAngle q (hotCore d L q M R C₂ u f r) x = 0 := by
    by_contra hne
    obtain ⟨Q, hQ, hmem⟩ :=
      cornerOf_mem_neighborhood_three_of_hotAngle_ne_zero hq hL hne
    exact hout Q hQ hmem
  simp [psiHot, psiTildeHot, h0]

/-- On all cubes `a` with `¬ withinDist (r - 5) a` (in particular all cubes with `dist ≥ r - 4`,
including all cubes within `5` steps of `𝒪_r`), `psiHot = 1` and `psiTildeHot = 0`. -/
lemma psiHot_eq_one_of_not_withinDist (hq : 0 < q) (hL : q ∣ L)
    {M r : ℕ} (hr : 8 ≤ r) {R C₂ : ℝ} {u : Sites d L → Kind} {f : Wave d L}
    {a x : Sites d L} (ha : a ∈ corners d L q)
    (hnot : ¬ withinDist d L q u (r - 5) a) (hx : x ∈ cube q a) :
    psiHot q (hotCore d L q M R C₂ u f r) x = 1 ∧
      psiTildeHot q (hotCore d L q M R C₂ u f r) x = 0 := by
  apply psiHot_eq_one_outside_three hq hL
  intro Q hQ hmem
  have heq := Whitney.eq_cornerOf_of_mem_cube hL ha hx
  rw [← heq] at hmem
  have hQc : Q ∈ corners d L q := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1
  have hQ_dist : withinDist d L q u (r - 8) Q := (Finset.mem_filter.mp hQ).2
  have haQ : torusMaxDist Q a ≤ 3 * q := by
    rw [Whitney.torusMaxDist_comm]
    exact (mem_neighborhood_iff hq hL hQc ha).mp hmem
  have ha_in := withinDist_step haQ hQ_dist
  rw [show r - 8 + 3 = r - 5 by omega] at ha_in
  exact hnot ha_in

/-- For every cube `a ∉ hotZone` (`𝒴_r^+`), `psiHot = 1` and `psiTildeHot = 0` throughout
`fiveCube d L q a` (`5a`). -/
lemma psiHot_eq_one_on_fiveCube_of_not_mem_hotZone (hq : 0 < q) (hL : q ∣ L)
    {M r : ℕ} {R C₂ : ℝ} {u : Sites d L → Kind} {f : Wave d L}
    {a x : Sites d L} (ha : a ∈ corners d L q)
    (hnot : a ∉ hotZone d L q M R C₂ u f r) (hx : x ∈ fiveCube d L q a) :
    psiHot q (hotCore d L q M R C₂ u f r) x = 1 ∧
      psiTildeHot q (hotCore d L q M R C₂ u f r) x = 0 := by
  apply psiHot_eq_one_outside_three hq hL
  intro Q hQ hmem
  obtain ⟨b, hb2, hxb⟩ := Finset.mem_biUnion.mp hx
  have hbc : b ∈ corners d L q := neighborhood_subset_corners hL ha hb2
  have hbeq := Whitney.eq_cornerOf_of_mem_cube hL hbc hxb
  rw [← hbeq] at hmem
  have hQc : Q ∈ corners d L q := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1
  have hba : torusMaxDist a b ≤ 2 * q := by
    rw [Whitney.torusMaxDist_comm]
    exact (mem_neighborhood_iff hq hL ha hbc).mp hb2
  have hbQ : torusMaxDist b Q ≤ 3 * q :=
    (mem_neighborhood_iff hq hL hQc hbc).mp hmem
  have haQ : torusMaxDist a Q ≤ 5 * q := by
    calc torusMaxDist a Q ≤ torusMaxDist a b + torusMaxDist b Q :=
          Whitney.torusMaxDist_triangle a b Q
      _ ≤ 2 * q + 3 * q := Nat.add_le_add hba hbQ
      _ = 5 * q := by ring
  exact hnot (Finset.mem_biUnion.mpr ⟨Q, hQ, (mem_neighborhood_iff hq hL hQc ha).mpr haQ⟩)

/-- Lower bound `∑_{Q ∈ 𝒴_r} 𝒦_Q ≤ 5^d · 𝒦[ψ̃_r f]`. -/
lemma sum_hotCubesAt_le_weightedKinetic (hq : 0 < q) (hL : q ∣ L)
    {M r : ℕ} {R C₂ : ℝ} {u : Sites d L → Kind} {f : Wave d L} :
    ∑ Q ∈ hotCubesAt d L q M R C₂ u f r, cubeKinetic d R q f Q ≤
      (5 : ℝ) ^ d.toNat *
        weightedKinetic d R (psiTildeHot q (hotCore d L q M R C₂ u f r)) f := by
  set Yr := hotCubesAt d L q M R C₂ u f r
  set Ur := hotCore d L q M R C₂ u f r
  set ψt := psiTildeHot q Ur
  have hUr_le : R ^ 2 * kinetic d Ur f ≤ weightedKinetic d R ψt f := by
    unfold weightedKinetic kinetic
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg R)
    have hsub : bonds d L Ur ⊆ bonds d L Finset.univ := by
      intro e he
      obtain ⟨_, hadj⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hadj⟩
    have heq_on : ∀ e ∈ bonds d L Ur,
        ordCost (stdSign _) e.1 e.2 f = weightedOrdCost (stdSign _) ψt e.1 e.2 f := by
      intro e he
      obtain ⟨hp, _⟩ := Finset.mem_filter.mp he
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      have hψ1 : ψt e.1 = 1 := psiTildeHot_eq_one_of_mem h1
      have hψ2 : ψt e.2 = 1 := psiTildeHot_eq_one_of_mem h2
      unfold ordCost weightedOrdCost
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [hψ1, hψ2]
      split_ifs <;> simp
    calc
      ∑ e ∈ bonds d L Ur, ordCost (stdSign _) e.1 e.2 f
        = ∑ e ∈ bonds d L Ur, weightedOrdCost (stdSign _) ψt e.1 e.2 f :=
          Finset.sum_congr rfl heq_on
      _ ≤ ∑ e ∈ bonds d L Finset.univ, weightedOrdCost (stdSign _) ψt e.1 e.2 f :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun _ _ _ => weightedOrdCost_nonneg _ _ _ _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hUr_le (by positivity))
  unfold cubeKinetic kinetic
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((5 : ℝ) ^ d.toNat) (R ^ 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg R)
  have hQ_sub : ∀ Q ∈ Yr, bonds d L (fiveCube d L q Q) ⊆ bonds d L Ur := by
    intro Q hQ e he
    obtain ⟨hp, hadj⟩ := Finset.mem_filter.mp he
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    have hs : fiveCube d L q Q ⊆ Ur := Finset.subset_biUnion_of_mem (fiveCube d L q) hQ
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs h1, hs h2⟩, hadj⟩
  calc
    ∑ Q ∈ Yr, ∑ e ∈ bonds d L (fiveCube d L q Q), ordCost (stdSign _) e.1 e.2 f
      = ∑ Q ∈ Yr, ∑ e ∈ bonds d L Ur,
          if e ∈ bonds d L (fiveCube d L q Q) then ordCost (stdSign _) e.1 e.2 f else 0 := by
        refine Finset.sum_congr rfl fun Q hQ => ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (hQ_sub Q hQ)]
    _ = ∑ e ∈ bonds d L Ur,
          ((Yr.filter fun Q => e ∈ bonds d L (fiveCube d L q Q)).card : ℝ) *
            ordCost (stdSign _) e.1 e.2 f := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ bonds d L Ur, (5 : ℝ) ^ d.toNat * ordCost (stdSign _) e.1 e.2 f := by
        refine Finset.sum_le_sum fun e _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (ordCost_nn e.1 e.2 f)
        let c1 := Whitney.cornerOf q e.1
        have hc1 : c1 ∈ corners d L q := Whitney.cornerOf_mem_corners e.1
        have hsub_n : (Yr.filter fun Q => e ∈ bonds d L (fiveCube d L q Q)) ⊆
            neighborhood d q 2 c1 := by
          intro Q hQf
          obtain ⟨hQYr, he5⟩ := Finset.mem_filter.mp hQf
          have hQc : Q ∈ corners d L q := (Finset.mem_filter.mp (Finset.mem_filter.mp hQYr).1).1
          have he1_5 : e.1 ∈ fiveCube d L q Q := (Finset.mem_product.mp (Finset.mem_filter.mp he5).1).1
          obtain ⟨b, hb2, he1_b⟩ := Finset.mem_biUnion.mp he1_5
          have hbc : b ∈ corners d L q := neighborhood_subset_corners hL hQc hb2
          have hbc1 : b = c1 := Whitney.eq_cornerOf_of_mem_cube hL hbc he1_b
          rw [hbc1] at hb2
          exact (mem_neighborhood_comm hq hL hQc hc1).mp hb2
        have hcard : (Yr.filter fun Q => e ∈ bonds d L (fiveCube d L q Q)).card ≤ 5 ^ d.toNat :=
          (Finset.card_le_card hsub_n).trans
            (by simpa using neighborhood_card (d := d) (L := L) (q := q) (r := 2) c1)
        exact_mod_cast hcard
    _ = (5 : ℝ) ^ d.toNat * ∑ e ∈ bonds d L Ur, ordCost (stdSign _) e.1 e.2 f := by
        rw [← Finset.mul_sum]

/-- Three-case enlarged-occupation bound over all `a ∈ hotZone` (`𝒴_r^+`), the common engine
for Equation (6.2) and for Step 2's hot-zone payment bound. -/
lemma sum_hotZone_occupation_enlarged_le {ε' C_eps : ℝ} (hε' : 0 ≤ ε')
    (D : Grid d L q)
    {J b R C₂ : ℝ} (_hJ : 0 < J) (hb : b ≤ 1) (hC₂ : 0 < C₂)
    (hR_eq : R = polaronR d (4 / J)) (hR : 0 < R)
    {M r : ℕ} (hr : 10 ≤ r) (hrM : r + 10 ≤ M)
    {u : Sites d L → Kind} {f : Wave d L} (hf : D.allowed J b M u f)
    (htwo : ∀ a ∈ corners d L q,
      occupation d (enlarged d L q a) f ≤
        ε' * cubeKinetic d R q f a + C_eps * ((q : ℝ) / R) ^ d.toNat * nsq f) :
    let Yr := hotCubesAt d L q M R C₂ u f r
    let Yz := hotZone d L q M R C₂ u f r
    ∑ a ∈ Yz, occupation d (enlarged d L q a) f ≤
      (ε' + (11 : ℝ) ^ d.toNat *
        (ε' + (max C_eps (3 * (6 : ℝ) ^ d.toNat * rhoStarConst d)) / C₂)) *
        ∑ Q ∈ Yr, cubeKinetic d R q f Q := by
  intro Yr Yz
  set s₁ := (q : ℝ) / R
  have hs₁_pos : 0 < s₁ := by
    have := D.positive
    dsimp only [s₁]
    positivity
  set C_vol := max C_eps (3 * (6 : ℝ) ^ d.toNat * rhoStarConst d)
  have hρ_pos := Sec1.rhoStarConst_pos d
  have hC_vol_nn : 0 ≤ C_vol := le_trans (by positivity) (le_max_right _ _)
  have hwidth_eq : width d J q = s₁ := by unfold width; rw [← hR_eq]
  have hYz_corners : Yz ⊆ corners d L q := by
    intro a ha
    obtain ⟨Q, hQ, haQ⟩ := Finset.mem_biUnion.mp ha
    exact neighborhood_subset_corners D.divides
      (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1 haQ
  have hYz_dist : ∀ a ∈ Yz, withinDist d L q u (r - 3) a := by
    intro a ha
    obtain ⟨Q, hQ, haQ⟩ := Finset.mem_biUnion.mp ha
    have hQc : Q ∈ corners d L q := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1
    have hac : a ∈ corners d L q := hYz_corners ha
    have hQd : withinDist d L q u (r - 8) Q := (Finset.mem_filter.mp hQ).2
    have hdist : torusMaxDist Q a ≤ 5 * q := by
      rw [Whitney.torusMaxDist_comm]
      exact (mem_neighborhood_iff D.positive D.divides hQc hac).mp haQ
    have hstep := withinDist_step hdist hQd
    rwa [show r - 8 + 5 = r - 3 by omega] at hstep
  have hper_a : ∀ a ∈ Yz,
      occupation d (enlarged d L q a) f ≤
        (if a ∈ Yr then ε' * cubeKinetic d R q f a else 0) +
          (ε' * C₂ + C_vol) * s₁ ^ d.toNat * nsq f := by
    intro a haYz
    have hac : a ∈ corners d L q := hYz_corners haYz
    have haM : withinDist d L q u M a :=
      withinDist_mono (by omega : r - 3 ≤ M) (hYz_dist a haYz)
    by_cases haYr : a ∈ Yr
    · rw [ite_eq_left haYr]
      have ht := htwo a hac
      have h1 : C_eps ≤ C_vol := le_max_left _ _
      have h2 : 0 ≤ ε' * C₂ := mul_nonneg hε' hC₂.le
      have h3 : 0 ≤ s₁ ^ d.toNat * nsq f := mul_nonneg (by positivity) (nsq_nonneg f)
      nlinarith
    · rw [ite_eq_right haYr, zero_add]
      by_cases haY : a ∈ hotCubes d L q M R C₂ u f
      · have hnot8 : ¬ withinDist d L q u (r - 8) a :=
          fun h8 => haYr (Finset.mem_filter.mpr ⟨haY, h8⟩)
        have hfull_nb : ∀ b ∈ neighborhood d q 1 a, u b = .full := by
          intro b hb
          have hbc : b ∈ corners d L q := neighborhood_subset_corners D.divides hac hb
          have hba : torusMaxDist b a ≤ 1 * q :=
            (mem_neighborhood_iff D.positive D.divides hac hbc).mp hb
          have hb_in : withinDist d L q u ((r - 3) + 1) b :=
            withinDist_step (by rwa [Whitney.torusMaxDist_comm]) (hYz_dist a haYz)
          have hb_M : withinDist d L q u M b :=
            withinDist_mono (by omega : (r - 3) + 1 ≤ M) hb_in
          have hb_rich : (u b).rich := by
            by_contra hnr
            have h0 : withinDist d L q u 0 b := (withinDist_zero_iff hbc).mpr hnr
            have ha1 : withinDist d L q u 1 a := by simpa using withinDist_step hba h0
            exact hnot8 (withinDist_mono (by omega : 1 ≤ r - 8) ha1)
          exact full_of_withinDist D hf hbc hb_M hb_rich
        have hocc_full : ∀ b ∈ neighborhood d q 1 a,
            occupation d (cube q b) f ≤
              (3 * (2 : ℝ) ^ d.toNat * rhoStarConst d) * s₁ ^ d.toNat * nsq f := by
          intro b hb
          have hbc : b ∈ corners d L q := neighborhood_subset_corners D.divides hac hb
          have hub : u b = .full := hfull_nb b hb
          unfold occupation nsq
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun ξ _ => ?_
          by_cases h0 : f ξ = 0
          · simp [h0]
          · have hfit := hf.1 ξ h0 b hbc
            rw [hub] at hfit
            have hu_hi : D.occ J b (holes ξ) ≤ 3 := hfit.2.trans (by linarith)
            have hm₀ : 0 < rhoStarConst d * s₁ ^ d.toNat := by positivity
            have hbc_hi : blockCount (D.χ b) (holes ξ) ≤ 3 * (rhoStarConst d * s₁ ^ d.toNat) := by
              unfold Grid.occ at hu_hi
              rw [hwidth_eq] at hu_hi
              exact (div_le_iff₀ hm₀).mp hu_hi
            have hcard_le : ((holes ξ ∩ cube q b).card : ℝ) ≤
                (2 : ℝ) ^ d.toNat * blockCount (D.χ b) (holes ξ) := by
              have h1 : ((holes ξ ∩ cube q b).card : ℝ) * (1 / (2 : ℝ) ^ d.toNat) ≤
                  blockCount (D.χ b) (holes ξ) := by
                calc
                  ((holes ξ ∩ cube q b).card : ℝ) * (1 / (2 : ℝ) ^ d.toNat)
                    = ∑ _x ∈ holes ξ ∩ cube q b, (1 / (2 : ℝ) ^ d.toNat) := by
                        rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ ∑ x ∈ holes ξ ∩ cube q b, D.χ b x ^ 2 :=
                      Finset.sum_le_sum fun x hx => D.onCube b hbc x (Finset.mem_inter.mp hx).2
                  _ ≤ blockCount (D.χ b) (holes ξ) :=
                      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
                        fun _ _ _ => sq_nonneg _
              have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 : ℝ) ^ d.toNat)
              linarith [show (2 : ℝ) ^ d.toNat *
                (((holes ξ ∩ cube q b).card : ℝ) * (1 / (2 : ℝ) ^ d.toNat)) =
                ((holes ξ ∩ cube q b).card : ℝ) by field_simp]
            have hcomb : ((holes ξ ∩ cube q b).card : ℝ) ≤
                (3 * (2 : ℝ) ^ d.toNat * rhoStarConst d) * s₁ ^ d.toNat := by
              nlinarith [show (0 : ℝ) < (2 : ℝ) ^ d.toNat by positivity]
            exact mul_le_mul_of_nonneg_right hcomb (sq_nonneg _)
        rw [enlarged_eq_nearCube_one D.positive D.divides hac]
        have hbiU_occ : occupation d (nearCube d L q 1 a) f ≤
            ∑ b ∈ neighborhood d q 1 a, occupation d (cube q b) f := by
          unfold occupation nearCube
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun η _ => ?_
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hset : holes η ∩ (neighborhood d q 1 a).biUnion (cube q) =
              (neighborhood d q 1 a).biUnion (fun b => holes η ∩ cube q b) := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_biUnion]
            exact ⟨fun ⟨h1, b, hb, h2⟩ => ⟨b, hb, h1, h2⟩,
              fun ⟨b, hb, h1, h2⟩ => ⟨h1, b, hb, h2⟩⟩
          rw [hset]
          exact_mod_cast Finset.card_biUnion_le
        have hcard : ((neighborhood d q 1 a).card : ℝ) ≤ (3 : ℝ) ^ d.toNat := by
          have hn := neighborhood_card (d := d) (L := L) (q := q) (r := 1) a
          exact_mod_cast hn
        have hsum_nb : occupation d (nearCube d L q 1 a) f ≤
            (3 * (6 : ℝ) ^ d.toNat * rhoStarConst d) * s₁ ^ d.toNat * nsq f := by
          calc
            occupation d (nearCube d L q 1 a) f
              ≤ ∑ _b ∈ neighborhood d q 1 a,
                  ((3 * (2 : ℝ) ^ d.toNat * rhoStarConst d) * s₁ ^ d.toNat * nsq f) :=
                hbiU_occ.trans (Finset.sum_le_sum hocc_full)
            _ = ((neighborhood d q 1 a).card : ℝ) *
                  ((3 * (2 : ℝ) ^ d.toNat * rhoStarConst d) * s₁ ^ d.toNat * nsq f) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (3 : ℝ) ^ d.toNat *
                  ((3 * (2 : ℝ) ^ d.toNat * rhoStarConst d) * s₁ ^ d.toNat * nsq f) :=
                mul_le_mul_of_nonneg_right hcard (by have := nsq_nonneg f; positivity)
            _ = (3 * (6 : ℝ) ^ d.toNat * rhoStarConst d) * s₁ ^ d.toNat * nsq f := by
                rw [show (6 : ℝ) ^ d.toNat = (3 : ℝ) ^ d.toNat * (2 : ℝ) ^ d.toNat by
                  rw [← mul_pow]; norm_num]
                ring
        have hle_vol : 3 * (6 : ℝ) ^ d.toNat * rhoStarConst d ≤ ε' * C₂ + C_vol :=
          (le_max_right _ _).trans (le_add_of_nonneg_left (mul_nonneg hε' hC₂.le))
        exact hsum_nb.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle_vol (by positivity)) (nsq_nonneg f))
      · have hlt_K : cubeKinetic d R q f a < C₂ * s₁ ^ d.toNat * nsq f := by
          by_contra hge
          exact haY (Finset.mem_filter.mpr ⟨hac, haM, le_of_not_gt hge⟩)
        have ht := htwo a hac
        have h1 : C_eps ≤ C_vol := le_max_left _ _
        have h2 : ε' * cubeKinetic d R q f a ≤ ε' * (C₂ * s₁ ^ d.toNat * nsq f) :=
          mul_le_mul_of_nonneg_left hlt_K.le hε'
        have h3 : 0 ≤ s₁ ^ d.toNat * nsq f := mul_nonneg (by positivity) (nsq_nonneg f)
        nlinarith
  have hYr_sub : Yr ⊆ Yz := fun Q hQ =>
    Finset.mem_biUnion.mpr ⟨Q, hQ, mem_neighborhood_self q 5 Q⟩
  have hYz_card : (Yz.card : ℝ) ≤ (11 : ℝ) ^ d.toNat * (Yr.card : ℝ) := by
    have hnat : Yz.card ≤ Yr.card * 11 ^ d.toNat := by
      refine Finset.card_biUnion_le.trans ?_
      simpa using Finset.sum_le_sum (s := Yr) fun Q _ =>
        neighborhood_card (d := d) (L := L) (q := q) (r := 5) Q
    have hc : (Yz.card : ℝ) ≤ (Yr.card : ℝ) * (11 : ℝ) ^ d.toNat := by exact_mod_cast hnat
    linarith
  have hYr_sum : (Yr.card : ℝ) * (s₁ ^ d.toNat * nsq f) ≤
      (1 / C₂) * ∑ Q ∈ Yr, cubeKinetic d R q f Q := by
    have h1 : ∑ _Q ∈ Yr, (C₂ * s₁ ^ d.toNat * nsq f) ≤ ∑ Q ∈ Yr, cubeKinetic d R q f Q :=
      Finset.sum_le_sum fun Q hQ => (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).2.2
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / C₂ by positivity)
    linarith [show (1 / C₂) * ((Yr.card : ℝ) * (C₂ * s₁ ^ d.toNat * nsq f)) =
      (Yr.card : ℝ) * (s₁ ^ d.toNat * nsq f) by field_simp [hC₂.ne']]
  calc
    ∑ a ∈ Yz, occupation d (enlarged d L q a) f
      ≤ (∑ a ∈ Yz, if a ∈ Yr then ε' * cubeKinetic d R q f a else 0) +
          ∑ _a ∈ Yz, ((ε' * C₂ + C_vol) * s₁ ^ d.toNat * nsq f) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum hper_a
    _ = ε' * (∑ Q ∈ Yr, cubeKinetic d R q f Q) +
          (Yz.card : ℝ) * ((ε' * C₂ + C_vol) * s₁ ^ d.toNat * nsq f) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr hYr_sub, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ε' * (∑ Q ∈ Yr, cubeKinetic d R q f Q) +
          ((11 : ℝ) ^ d.toNat * (ε' * C₂ + C_vol)) *
            ((Yr.card : ℝ) * (s₁ ^ d.toNat * nsq f)) := by
        have hm := mul_le_mul_of_nonneg_right hYz_card
          (show 0 ≤ (ε' * C₂ + C_vol) * s₁ ^ d.toNat * nsq f by
            have := nsq_nonneg f; positivity)
        linarith
    _ ≤ ε' * (∑ Q ∈ Yr, cubeKinetic d R q f Q) +
          ((11 : ℝ) ^ d.toNat * (ε' * C₂ + C_vol)) *
            ((1 / C₂) * ∑ Q ∈ Yr, cubeKinetic d R q f Q) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hYr_sum (by positivity))
    _ = (ε' + (11 : ℝ) ^ d.toNat * (ε' + C_vol / C₂)) *
          ∑ Q ∈ Yr, cubeKinetic d R q f Q := by
        field_simp [hC₂.ne']

/-- **Equation (6.2) (`\eqref{eq:hot}`) and Step 2 hot-zone `cubeWeight` bound**:
for any slope bound `M_slope ≥ 0` and cutoff penalty `C_cut ≥ 0`, there exist `C₂ ≥ 1`,
`R_hot ≥ 1`, and `C_hz > 0` (depending only on `d, M_slope, C_cut`) such that Equation (6.2)
holds with gain coefficient `1 / (2 · 5^d)` and `cubeWeight` on `𝒴_r^+` is bounded by
`C_hz · s₁⁻ᵈ · ∑_{Q ∈ 𝒴_r} 𝒦_Q`. -/
theorem hot_kinetic_excess (d : Dim) {M_slope C_cut C₂_min : ℝ}
    (hMs : 0 ≤ M_slope) (hCc : 0 ≤ C_cut) (hCmin : 1 ≤ C₂_min) :
    ∃ C₂ R_hot C_hz : ℝ, C₂_min ≤ C₂ ∧ 1 ≤ R_hot ∧ 0 < C_hz ∧
      ∀ {L q M r : ℕ} [NeZero L], 3 ≤ L → 10 ≤ r → r + 10 ≤ M →
      ∀ (D : Grid d L q) {J b m_res : ℝ},
      0 < J → b ≤ 1 → m_res ≤ M_slope →
      R_hot ≤ polaronR d (4 / J) → 1 ≤ width d J q →
      ∀ {u : Sites d L → Kind} {f : Wave d L}, D.allowed J b M u f →
      ∀ {S_ψ : Finset (Sites d L)},
      S_ψ ⊆ hotZone d L q M (polaronR d (4 / J)) C₂ u f r →
        let R := polaronR d (4 / J)
        let Yr := hotCubesAt d L q M R C₂ u f r
        let Ur := hotCore d L q M R C₂ u f r
        ((1 / (2 * (5 : ℝ) ^ d.toNat)) * ∑ Q ∈ Yr, cubeKinetic d R q f Q ≤
          weightedKinetic d R (psiTildeHot q Ur) f -
            m_res * weightedOccupation (psiTildeHot q Ur) f -
            C_cut * width d J q ^ (d.toNat - 2) * cubeWeight D J f S_ψ) ∧
        (cubeWeight D J f (hotZone d L q M R C₂ u f r) ≤
          C_hz * (width d J q ^ d.toNat)⁻¹ * ∑ Q ∈ Yr, cubeKinetic d R q f Q) := by
  have hρ := Sec1.rhoStarConst_pos d
  let A_pen : ℝ := M_slope + C_cut / rhoStarConst d + 1
  have hA_pos : 0 < A_pen := by dsimp only [A_pen]; positivity
  let c5 : ℝ := 1 / (5 : ℝ) ^ d.toNat
  have hc5_pos : 0 < c5 := by dsimp only [c5]; positivity
  let ε' : ℝ := c5 / (4 * (1 + (11 : ℝ) ^ d.toNat) * A_pen)
  have hε'_pos : 0 < ε' := by dsimp only [ε']; positivity
  obtain ⟨C_eps, R_eps, hCeps, hReps, htwo_all⟩ := occupation_enlarged_eps d hε'_pos
  let C_vol : ℝ := max C_eps (3 * (6 : ℝ) ^ d.toNat * rhoStarConst d)
  have hCvol_pos : 0 < C_vol := lt_of_lt_of_le hCeps (le_max_left _ _)
  let C₂ : ℝ := max C₂_min (4 * (11 : ℝ) ^ d.toNat * (C_cut + A_pen * C_vol) / c5)
  have hC₂_ge_min : C₂_min ≤ C₂ := le_max_left _ _
  have hC₂_ge1 : 1 ≤ C₂ := hCmin.trans hC₂_ge_min
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one hC₂_ge1
  let K_occ : ℝ := ε' + (11 : ℝ) ^ d.toNat * (ε' + C_vol / C₂)
  let C_hz : ℝ := (11 : ℝ) ^ d.toNat / C₂ + K_occ / rhoStarConst d + 1
  refine ⟨C₂, R_eps, C_hz, hC₂_ge_min, hReps, by dsimp only [C_hz, K_occ]; positivity, ?_⟩
  intro L q M r _ hL3 hr hrM D J b m_res hJ hb hm_res hR_ge hs₁ u f hf S_ψ hS_sub
  set R := polaronR d (4 / J)
  have hR_pos : 0 < R := polaronR_pos d (by positivity)
  set s₁ := width d J q
  set Yr := hotCubesAt d L q M R C₂ u f r
  set Yz := hotZone d L q M R C₂ u f r
  set Ur := hotCore d L q M R C₂ u f r
  have hYz_corners : Yz ⊆ corners d L q := by
    intro a ha
    obtain ⟨Q, hQ, haQ⟩ := Finset.mem_biUnion.mp ha
    exact neighborhood_subset_corners D.divides
      (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1 haQ
  have hocc_sum : ∑ a ∈ Yz, occupation d (enlarged d L q a) f ≤
      K_occ * ∑ Q ∈ Yr, cubeKinetic d R q f Q :=
    sum_hotZone_occupation_enlarged_le hε'_pos.le D hJ hb hC₂_pos rfl hR_pos
      hr hrM hf (fun a ha => htwo_all hL3 D hR_ge hs₁ ha f)
  have hYz_card_sum : (Yz.card : ℝ) * (s₁ ^ d.toNat * nsq f) ≤
      ((11 : ℝ) ^ d.toNat / C₂) * ∑ Q ∈ Yr, cubeKinetic d R q f Q := by
    have hYz_card : (Yz.card : ℝ) ≤ (11 : ℝ) ^ d.toNat * (Yr.card : ℝ) := by
      have hnat : Yz.card ≤ Yr.card * 11 ^ d.toNat := by
        refine Finset.card_biUnion_le.trans ?_
        simpa using Finset.sum_le_sum (s := Yr) fun Q _ =>
          neighborhood_card (d := d) (L := L) (q := q) (r := 5) Q
      have hc : (Yz.card : ℝ) ≤ (Yr.card : ℝ) * (11 : ℝ) ^ d.toNat := by exact_mod_cast hnat
      linarith
    have hYr_sum : (Yr.card : ℝ) * (s₁ ^ d.toNat * nsq f) ≤
        (1 / C₂) * ∑ Q ∈ Yr, cubeKinetic d R q f Q := by
      have h1 : ∑ _Q ∈ Yr, (C₂ * s₁ ^ d.toNat * nsq f) ≤ ∑ Q ∈ Yr, cubeKinetic d R q f Q :=
        Finset.sum_le_sum fun Q hQ => (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).2.2
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / C₂ by positivity)
      linarith [show (1 / C₂) * ((Yr.card : ℝ) * (C₂ * s₁ ^ d.toNat * nsq f)) =
        (Yr.card : ℝ) * (s₁ ^ d.toNat * nsq f) by field_simp [hC₂_pos.ne']]
    calc
      (Yz.card : ℝ) * (s₁ ^ d.toNat * nsq f)
        ≤ ((11 : ℝ) ^ d.toNat * (Yr.card : ℝ)) * (s₁ ^ d.toNat * nsq f) :=
          mul_le_mul_of_nonneg_right hYz_card (mul_nonneg (by positivity) (nsq_nonneg f))
      _ = (11 : ℝ) ^ d.toNat * ((Yr.card : ℝ) * (s₁ ^ d.toNat * nsq f)) := by ring
      _ ≤ (11 : ℝ) ^ d.toNat * ((1 / C₂) * ∑ Q ∈ Yr, cubeKinetic d R q f Q) :=
          mul_le_mul_of_nonneg_left hYr_sum (by positivity)
      _ = ((11 : ℝ) ^ d.toNat / C₂) * ∑ Q ∈ Yr, cubeKinetic d R q f Q := by ring
  have hcw_Yz : cubeWeight D J f Yz ≤
      C_hz * (s₁ ^ d.toNat)⁻¹ * ∑ Q ∈ Yr, cubeKinetic d R q f Q := by
    have hs₁_pow_pos : 0 < s₁ ^ d.toNat := by positivity
    unfold cubeWeight
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hocc_part : ∑ a ∈ Yz, ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ) ≤
        (1 / (rhoStarConst d * s₁ ^ d.toNat)) * ∑ a ∈ Yz, occupation d (enlarged d L q a) f := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      have hac : a ∈ corners d L q := hYz_corners ha
      have hmb := mean_blockCount_le_occupation_enlarged D hac f
      have heq : ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ) =
          (1 / (rhoStarConst d * s₁ ^ d.toNat)) *
            ∑ ξ, ‖f ξ‖ ^ 2 * blockCount (D.χ a) (holes ξ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        unfold Grid.occ; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hmb (by positivity)
    have hcard_part : (Yz.card : ℝ) * nsq f ≤
        ((11 : ℝ) ^ d.toNat / C₂) * (s₁ ^ d.toNat)⁻¹ * ∑ Q ∈ Yr, cubeKinetic d R q f Q := by
      have hm := mul_le_mul_of_nonneg_left hYz_card_sum (inv_nonneg.mpr hs₁_pow_pos.le)
      linarith [show (s₁ ^ d.toNat)⁻¹ * ((Yz.card : ℝ) * (s₁ ^ d.toNat * nsq f)) =
        (Yz.card : ℝ) * nsq f by field_simp [hs₁_pow_pos.ne'],
        show (s₁ ^ d.toNat)⁻¹ * (((11 : ℝ) ^ d.toNat / C₂) * ∑ Q ∈ Yr, cubeKinetic d R q f Q) =
          ((11 : ℝ) ^ d.toNat / C₂) * (s₁ ^ d.toNat)⁻¹ * ∑ Q ∈ Yr, cubeKinetic d R q f Q by ring]
    have hocc_part' : (1 / (rhoStarConst d * s₁ ^ d.toNat)) *
        ∑ a ∈ Yz, occupation d (enlarged d L q a) f ≤
        (K_occ / rhoStarConst d) * (s₁ ^ d.toNat)⁻¹ * ∑ Q ∈ Yr, cubeKinetic d R q f Q := by
      have hm := mul_le_mul_of_nonneg_left hocc_sum
        (show 0 ≤ 1 / (rhoStarConst d * s₁ ^ d.toNat) by positivity)
      refine hm.trans (le_of_eq ?_)
      field_simp [hρ.ne', hs₁_pow_pos.ne']
    have hsumK_nn : 0 ≤ ∑ Q ∈ Yr, cubeKinetic d R q f Q :=
      Finset.sum_nonneg fun Q _ => cubeKinetic_nonneg R q f Q
    have h1_nn : 0 ≤ 1 * (s₁ ^ d.toNat)⁻¹ * ∑ Q ∈ Yr, cubeKinetic d R q f Q := by positivity
    dsimp only [C_hz]
    linarith [hocc_part.trans hocc_part']
  refine ⟨?_, hcw_Yz⟩
  have hwocc_le : weightedOccupation (psiTildeHot q Ur) f ≤
      ∑ a ∈ Yz, occupation d (enlarged d L q a) f := by
    have hsupp_Yz : weightedOccupation (psiTildeHot q Ur) f ≤
        occupation d (Yz.biUnion (cube q)) f := by
      rw [← sum_siteOccupation_eq]
      unfold weightedOccupation
      rw [← Finset.sum_subset (Finset.subset_univ (Yz.biUnion (cube q)))]
      · refine Finset.sum_le_sum fun x _ => ?_
        have hr_mem := psiTildeHot_mem_Icc q Ur x
        have hsq1 : psiTildeHot q Ur x ^ 2 ≤ 1 := by nlinarith [hr_mem.1, hr_mem.2]
        exact mul_le_of_le_one_left (siteOccupation_nonneg x f) hsq1
      · intro x _ hx_not
        have h0 : psiTildeHot q Ur x = 0 := by
          refine (psiHot_eq_one_outside_three D.positive D.divides fun Q hQ hmem => hx_not ?_).2
          have hQc : Q ∈ corners d L q := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1
          have hxc : Whitney.cornerOf q x ∈ corners d L q := Whitney.cornerOf_mem_corners x
          have hdist3 : torusMaxDist (Whitney.cornerOf q x) Q ≤ 3 * q :=
            (mem_neighborhood_iff D.positive D.divides hQc hxc).mp hmem
          have hmem5 : Whitney.cornerOf q x ∈ neighborhood d q 5 Q :=
            (mem_neighborhood_iff D.positive D.divides hQc hxc).mpr
              (hdist3.trans (Nat.mul_le_mul_right q (by decide : 3 ≤ 5)))
          exact Finset.mem_biUnion.mpr ⟨Whitney.cornerOf q x,
            Finset.mem_biUnion.mpr ⟨Q, hQ, hmem5⟩,
            Whitney.mem_cube_cornerOf D.positive x⟩
        simp [h0]
    refine hsupp_Yz.trans ?_
    have hbiU : occupation d (Yz.biUnion (cube q)) f ≤ ∑ a ∈ Yz, occupation d (cube q a) f := by
      simp_rw [← sum_siteOccupation_eq]
      have hgen : ∀ T : Finset (Sites d L),
          ∑ x ∈ T.biUnion (cube q), siteOccupation x f ≤
            ∑ a ∈ T, ∑ x ∈ cube q a, siteOccupation x f := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert a T ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have hu := Finset.sum_union_inter (s₁ := cube q a) (s₂ := T.biUnion (cube q))
            (f := fun x => siteOccupation x f)
          have hint : 0 ≤ ∑ x ∈ cube q a ∩ T.biUnion (cube q), siteOccupation x f :=
            Finset.sum_nonneg fun x _ => siteOccupation_nonneg x f
          linarith
      exact hgen Yz
    refine hbiU.trans (Finset.sum_le_sum fun a ha => ?_)
    have hac : a ∈ corners d L q := hYz_corners ha
    rw [enlarged_eq_nearCube_one D.positive D.divides hac]
    unfold occupation
    refine Finset.sum_le_sum fun η _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast Finset.card_le_card
      (Finset.inter_subset_inter_left (cube_subset_nearCube 1 a))
  have hm_pen : m_res * weightedOccupation (psiTildeHot q Ur) f ≤
      M_slope * ∑ a ∈ Yz, occupation d (enlarged d L q a) f := by
    calc
      m_res * weightedOccupation (psiTildeHot q Ur) f
        ≤ M_slope * weightedOccupation (psiTildeHot q Ur) f :=
          mul_le_mul_of_nonneg_right hm_res (weightedOccupation_nonneg _ _)
      _ ≤ M_slope * ∑ a ∈ Yz, occupation d (enlarged d L q a) f :=
          mul_le_mul_of_nonneg_left hwocc_le hMs
  have hcut_pen : C_cut * s₁ ^ (d.toNat - 2) * cubeWeight D J f S_ψ ≤
      C_cut * ((Yz.card : ℝ) * (s₁ ^ d.toNat * nsq f)) +
        (C_cut / rhoStarConst d) * ∑ a ∈ Yz, occupation d (enlarged d L q a) f := by
    have hcw_mono : cubeWeight D J f S_ψ ≤ cubeWeight D J f Yz :=
      cubeWeight_mono D hJ f hS_sub
    have hs_pow_le : s₁ ^ (d.toNat - 2) ≤ s₁ ^ d.toNat :=
      pow_le_pow_right₀ hs₁ (Nat.sub_le _ _)
    have h1 : C_cut * s₁ ^ (d.toNat - 2) * cubeWeight D J f S_ψ ≤
        C_cut * s₁ ^ d.toNat * cubeWeight D J f Yz := by
      have hcw_nn := cubeWeight_nonneg D hJ f Yz
      calc
        C_cut * s₁ ^ (d.toNat - 2) * cubeWeight D J f S_ψ
          ≤ C_cut * s₁ ^ (d.toNat - 2) * cubeWeight D J f Yz :=
            mul_le_mul_of_nonneg_left hcw_mono (by positivity)
        _ ≤ C_cut * s₁ ^ d.toNat * cubeWeight D J f Yz :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_pow_le hCc) hcw_nn
    refine h1.trans ?_
    unfold cubeWeight
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
    refine add_le_add (le_of_eq (by ring)) ?_
    have hs₁_pow_pos : 0 < s₁ ^ d.toNat := by positivity
    have hocc_part : ∑ a ∈ Yz, ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ) ≤
        (1 / (rhoStarConst d * s₁ ^ d.toNat)) * ∑ a ∈ Yz, occupation d (enlarged d L q a) f := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      have hac : a ∈ corners d L q := hYz_corners ha
      have hmb := mean_blockCount_le_occupation_enlarged D hac f
      have heq : ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ) =
          (1 / (rhoStarConst d * s₁ ^ d.toNat)) *
            ∑ ξ, ‖f ξ‖ ^ 2 * blockCount (D.χ a) (holes ξ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        unfold Grid.occ; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hmb (by positivity)
    have hm := mul_le_mul_of_nonneg_left hocc_part (show 0 ≤ C_cut * s₁ ^ d.toNat by positivity)
    refine hm.trans (le_of_eq ?_)
    field_simp [hρ.ne', hs₁_pow_pos.ne']
  have htot_pen : m_res * weightedOccupation (psiTildeHot q Ur) f +
      C_cut * s₁ ^ (d.toNat - 2) * cubeWeight D J f S_ψ ≤
      (c5 / 2) * ∑ Q ∈ Yr, cubeKinetic d R q f Q := by
    have hsumK_nn : 0 ≤ ∑ Q ∈ Yr, cubeKinetic d R q f Q :=
      Finset.sum_nonneg fun Q _ => cubeKinetic_nonneg R q f Q
    have hocc_nn : 0 ≤ ∑ a ∈ Yz, occupation d (enlarged d L q a) f :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun _ _ => by positivity
    have hA_le : (M_slope + C_cut / rhoStarConst d) *
        ∑ a ∈ Yz, occupation d (enlarged d L q a) f ≤
        A_pen * K_occ * ∑ Q ∈ Yr, cubeKinetic d R q f Q := by
      calc
        (M_slope + C_cut / rhoStarConst d) * ∑ a ∈ Yz, occupation d (enlarged d L q a) f
          ≤ A_pen * ∑ a ∈ Yz, occupation d (enlarged d L q a) f :=
            mul_le_mul_of_nonneg_right (by dsimp only [A_pen]; linarith) hocc_nn
        _ ≤ A_pen * (K_occ * ∑ Q ∈ Yr, cubeKinetic d R q f Q) :=
            mul_le_mul_of_nonneg_left hocc_sum hA_pos.le
        _ = A_pen * K_occ * ∑ Q ∈ Yr, cubeKinetic d R q f Q := by ring
    have hC_le : C_cut * ((Yz.card : ℝ) * (s₁ ^ d.toNat * nsq f)) ≤
        (C_cut * (11 : ℝ) ^ d.toNat / C₂) * ∑ Q ∈ Yr, cubeKinetic d R q f Q := by
      have hm := mul_le_mul_of_nonneg_left hYz_card_sum hCc
      linarith [show C_cut * (((11 : ℝ) ^ d.toNat / C₂) * ∑ Q ∈ Yr, cubeKinetic d R q f Q) =
        (C_cut * (11 : ℝ) ^ d.toNat / C₂) * ∑ Q ∈ Yr, cubeKinetic d R q f Q by ring]
    have hcoeff_le : A_pen * K_occ + C_cut * (11 : ℝ) ^ d.toNat / C₂ ≤ c5 / 2 := by
      have h1 : A_pen * ((1 + (11 : ℝ) ^ d.toNat) * ε') = c5 / 4 := by
        dsimp only [ε']
        have h11 : (0 : ℝ) < 1 + (11 : ℝ) ^ d.toNat := by positivity
        field_simp [hA_pos.ne', h11.ne']
      have h2 : ((11 : ℝ) ^ d.toNat * (C_cut + A_pen * C_vol)) / C₂ ≤ c5 / 4 := by
        have hge : 4 * (11 : ℝ) ^ d.toNat * (C_cut + A_pen * C_vol) / c5 ≤ C₂ :=
          le_max_right _ _
        rw [div_le_iff₀ hC₂_pos]
        have hm := mul_le_mul_of_nonneg_left hge (show 0 ≤ c5 / 4 by positivity)
        linarith [show (c5 / 4) * (4 * (11 : ℝ) ^ d.toNat * (C_cut + A_pen * C_vol) / c5) =
          (11 : ℝ) ^ d.toNat * (C_cut + A_pen * C_vol) by field_simp [hc5_pos.ne']]
      have hexp : A_pen * K_occ + C_cut * (11 : ℝ) ^ d.toNat / C₂ =
          A_pen * ((1 + (11 : ℝ) ^ d.toNat) * ε') +
            ((11 : ℝ) ^ d.toNat * (C_cut + A_pen * C_vol)) / C₂ := by
        dsimp only [K_occ]
        field_simp [hC₂_pos.ne']
        ring
      linarith
    calc
      m_res * weightedOccupation (psiTildeHot q Ur) f +
          C_cut * s₁ ^ (d.toNat - 2) * cubeWeight D J f S_ψ
        ≤ (A_pen * K_occ + C_cut * (11 : ℝ) ^ d.toNat / C₂) *
            ∑ Q ∈ Yr, cubeKinetic d R q f Q := by
          linarith
      _ ≤ (c5 / 2) * ∑ Q ∈ Yr, cubeKinetic d R q f Q :=
          mul_le_mul_of_nonneg_right hcoeff_le hsumK_nn
  have hwkin_ge : c5 * ∑ Q ∈ Yr, cubeKinetic d R q f Q ≤
      weightedKinetic d R (psiTildeHot q Ur) f := by
    have h := sum_hotCubesAt_le_weightedKinetic D.positive D.divides
      (M := M) (r := r) (R := R) (C₂ := C₂) (u := u) (f := f)
    have hm := mul_le_mul_of_nonneg_left h hc5_pos.le
    refine hm.trans (le_of_eq ?_)
    dsimp only [c5]
    field_simp
    rfl
  have hgoal_eq : (1 / (2 * (5 : ℝ) ^ d.toNat)) = c5 / 2 := by
    dsimp only [c5]; ring
  rw [hgoal_eq]
  linarith

end HotCubes

end Absorb
end WeakExchange
