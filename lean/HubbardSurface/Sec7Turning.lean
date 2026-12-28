-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Sec7LocalRows
import all HubbardFerro.Typical.Section41Front

/-!
# Variation of the spin direction around plateau centers

Sum the shift bound over the offsets of the larger window. One power of
the lattice volume counts centers and another counts offsets. The two
normalizations cancel these factors.
-/

@[expose] public section
noncomputable section

namespace HubbardSurface.Sec7

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface.Sec1
open HubbardTexture (TorMom)
open scoped BigOperators InnerProductSpace Matrix ComplexOrder ComplexConjugate ENNReal


def centered {d L : ℕ} [NeZero L] (c x : Site d L) : Fin d → ℤ :=
  fun j => torusCoord (x j - c j)

lemma centered_injective {d L : ℕ} [NeZero L] (c : Site d L) :
    Function.Injective (centered c) := by
  intro x y he
  funext j
  have h := congrArg (fun t : ℤ => (t : ZMod L)) (congrFun he j)
  simp only [centered, torusCoord_coe_zmod] at h
  exact sub_left_inj.mp h

private lemma centered_add (d : Dim) (L : ℕ) [NeZero L] {R s : ℝ} (hs : s * R < (L : ℝ) / 2)
    (c x u : Site d.toNat L) (hx : x ∈ windowBox d L R s c)
    (hy : x + u ∈ windowBox d L R s c) :
    centered c (x + u) = centered c x + centered 0 u := by
  funext j
  let v := torusCoord ((x + u) j - c j) - torusCoord (x j - c j)
  have hv : (v : ZMod L) = u j - (0 : Site d.toNat L) j := by
    unfold v
    rw [Int.cast_sub, torusCoord_coe_zmod, torusCoord_coe_zmod, Pi.add_apply, Pi.zero_apply]
    abel
  have hxj := abs_le.mp ((Finset.mem_filter.mp hx).2 j)
  have hyj := abs_le.mp ((Finset.mem_filter.mp hy).2 j)
  have h1 : -(L : ℤ) < 2 * v := by
    have h : -(L : ℝ) < 2 * (v : ℝ) := by unfold v; push_cast; linarith
    exact_mod_cast h
  have h2 : 2 * v ≤ (L : ℤ) := by
    have h : 2 * (v : ℝ) ≤ (L : ℝ) := by unfold v; push_cast; linarith
    exact_mod_cast h
  change torusCoord ((x + u) j - c j) =
    torusCoord (x j - c j) + torusCoord (u j - (0 : Site d.toNat L) j)
  rw [← hv, torusCoord_eq_of_bounds h1 h2]
  exact (add_sub_cancel _ _).symm

private lemma sum_window_offset (d : Dim) (L : ℕ) [NeZero L] (R t : ℝ)
    (x : Site d.toNat L) (g : Site d.toNat L → ℝ) :
    ∑ y ∈ windowBox d L R t x, g y = ∑ u ∈ windowBox d L R t 0, g (x + u) := by
  symm
  refine Finset.sum_bij (fun u _ => x + u) ?_
    (fun _ _ _ _ he => add_left_cancel he) ?_ (fun _ _ => rfl)
  · intro u hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
    simpa [Pi.add_apply] using (Finset.mem_filter.mp hu).2 j
  · intro y hy
    refine ⟨y - x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩, add_sub_cancel x y⟩
    simpa [Pi.sub_apply] using (Finset.mem_filter.mp hy).2 j

private lemma shifted_mag_sum {d : ℕ} (Ω : Finset (Fin d → ℤ))
    (χ : (Fin d → ℤ) → Fin 2 → ℂ) (v : Fin d → ℤ) (S : Finset (Fin d → ℤ)) :
    ∑ z ∈ S, ∑ a : Fin 3, (magField Ω χ (z + v) a - magField Ω χ z a) ^ 2 ≤
      ∑' z : Fin d → ℤ, ∑ a : Fin 3, (magField Ω χ (z + v) a - magField Ω χ z a) ^ 2 := by
  refine Summable.sum_le_tsum _ (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
  refine summable_of_ne_finset_zero (s := Ω ∪ Ω.image (fun z => z - v)) fun z hz => ?_
  have hz1 : z ∉ Ω := fun he => hz (Finset.mem_union_left _ he)
  have hz2 : z + v ∉ Ω := fun he => hz (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨z + v, he, add_sub_cancel_right z v⟩))
  simp [magField, hz1, hz2]

private lemma offset_norm (d : Dim) (L : ℕ) [NeZero L] {R t : ℝ} (hR : 0 < R) (ht : 1 ≤ t)
    {u : Site d.toNat L} (hu : u ∈ windowBox d L R t 0) :
    4 * (1 + kappaConst d * R ^ (-2 : ℤ) *
      ∑ j, ((centered 0 u j : ℤ) : ℝ) ^ 2) ≤
        (4 * (1 + kappaConst d * (d.toNat : ℝ))) * t ^ 2 := by
  have hκ := kappaConst_pos d
  have hsum : ∑ j, ((centered 0 u j : ℤ) : ℝ) ^ 2 ≤ (d.toNat : ℝ) * (t * R) ^ 2 := by
    have he : (d.toNat : ℝ) * (t * R) ^ 2 = ∑ _ : Fin d.toNat, (t * R) ^ 2 := by simp
    rw [he]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← sq_abs]
    have hj : |((centered 0 u j : ℤ) : ℝ)| ≤ t * R / 2 := (Finset.mem_filter.mp hu).2 j
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg ((centered 0 u j : ℤ) : ℝ)]) _
  have ha := mul_le_mul_of_nonneg_left hsum (mul_pos hκ (zpow_pos hR (-2 : ℤ))).le
  rw [show kappaConst d * R ^ (-2 : ℤ) * ((d.toNat : ℝ) * (t * R) ^ 2) =
    kappaConst d * (d.toNat : ℝ) * t ^ 2 by rw [zpow_neg, zpow_two]; field_simp] at ha
  linarith [show 1 ≤ t ^ 2 from one_le_pow₀ ht]

namespace Retained

variable {d : Dim} {L : ℕ} [NeZero L] {R : ℝ} {h : ℕ} (A : Retained d L R h)


def localMag (k : A.BoxIndex) (x : Site d.toNat L) :=
  let M := magField (A.Ω k.1.1 k.2) (A.χ k.1 k.2)
  let z := centered (A.center k.1.1 k.2)
  ∑ y ∈ windowBox d L R A.t x, ∑ a : Fin 3, (M (z y) a - M (z x) a) ^ 2

def magCost (k : A.BoxIndex) (x : Site d.toNat L) :=
  (R ^ d.toNat)⁻¹ * A.localMag k x

lemma localMag_nonneg (k : A.BoxIndex) (x : Site d.toNat L) : 0 ≤ A.localMag k x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma magCost_nonneg (k : A.BoxIndex) (x : Site d.toNat L) : 0 ≤ A.magCost k x :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg A.Rpos.le _)) (A.localMag_nonneg k x)

lemma window_in_Q (k : A.BoxIndex) {x : Site d.toNat L}
    (hx : x ∈ A.plateau k.1.1 k.2) : windowBox d L R A.t x ⊆ A.Q k.1.1 k.2 := by
  intro y hy
  have hsub : windowBox d L R A.t x ⊆ windowBox d L R (2 * A.t + 4) x :=
    HubbardFerro.Assembly.windowBox_mono
      (mul_le_mul_of_nonneg_right (by linarith [A.ht]) A.Rpos.le) x
  have hη := (A.plateau_mem hx).2.2 y (hsub hy)
  exact (A.cells k.1.1).2.2.2.1 k.2 y (by rw [hη]; exact one_ne_zero)

lemma localMag_sum (k : A.BoxIndex) :
    ∑ x ∈ A.plateau k.1.1 k.2, A.localMag k x ≤
      ((windowBox d L R A.t 0).card : ℝ) *
        (4 * (1 + kappaConst d * (d.toNat : ℝ)) * A.t ^ 2 * A.boundary k) := by
  let P := A.plateau k.1.1 k.2
  let c := A.center k.1.1 k.2
  let z := centered c
  let M := magField (A.Ω k.1.1 k.2) (A.χ k.1 k.2)
  let D := windowBox d L R A.t 0
  let F (u x : Site d.toNat L) := ∑ a : Fin 3, (M (z x + centered 0 u) a - M (z x) a) ^ 2
  have he (x : Site d.toNat L) (hx : x ∈ P) : A.localMag k x = ∑ u ∈ D, F u x := by
    unfold localMag
    dsimp only
    rw [sum_window_offset]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hy : x + u ∈ windowBox d L R A.t x := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
      simpa [Pi.add_apply] using (Finset.mem_filter.mp hu).2 j
    have hshift := centered_add d L (A.side_lt k.1.1 k.2) c x u (A.plateau_mem hx).2.1
      (A.window_in_Q k hx hy)
    rw [hshift]
  have hshift := (A.control _ _ _ (A.unit k.1 k.2) (A.admissible k.1 k.2)).2.2.2.2.2.2.1
  rw [Finset.sum_congr rfl he, Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun u hu => ?_
  have hsum := shifted_mag_sum (A.Ω k.1.1 k.2) (A.χ k.1 k.2) (centered 0 u) (P.image z)
  rw [Finset.sum_image (centered_injective c).injOn] at hsum
  exact (hsum.trans (hshift (centered 0 u))).trans
    (mul_le_mul_of_nonneg_right (offset_norm d L A.Rpos A.ht hu) (A.boundary_nonneg k))

lemma magCost_bound :
    A.centerAvg A.magCost ≤
      (2 ^ d.toNat * (4 * (1 + kappaConst d * (d.toNat : ℝ)))) *
        (A.t ^ (d.toNat + 2) * A.scaledBoundary) := by
  let K := 4 * (1 + kappaConst d * (d.toNat : ℝ))
  have hκ := kappaConst_pos d
  have hK : 0 ≤ K := by unfold K; positivity
  have hr := A.Rpos
  have ht := zero_le_one.trans A.ht
  have h1 := one_le_mul_of_one_le_of_one_le A.ht A.hR
  have hD : ((windowBox d L R A.t 0).card : ℝ) ≤ (2 * A.t * R) ^ d.toNat :=
    (HubbardFerro.Assembly.windowBox_card_bounds d L hr.le ht 0).1.trans
      (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hpt (k : A.BoxIndex) :
      ∑ x ∈ A.plateau k.1.1 k.2, A.magCost k x ≤
        (2 ^ d.toNat * K * A.t ^ (d.toNat + 2)) * A.boundary k := by
    unfold magCost
    rw [← Finset.mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left ((A.localMag_sum k).trans
      (mul_le_mul_of_nonneg_right hD (mul_nonneg (mul_nonneg hK (sq_nonneg _))
        (A.boundary_nonneg k)))) (inv_nonneg.mpr (pow_nonneg hr.le _))) ?_
    rw [mul_pow, mul_pow, pow_add]
    unfold K
    field_simp
    exact le_rfl
  unfold centerAvg scaledBoundary avg
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpt k)
    (A.wBox_nonneg k)) (inv_nonneg.mpr (pow_nonneg hr.le d.toNat))
  exact he.trans (le_of_eq (by unfold K; ring))

end Retained
namespace RegularSequence
variable {d : Dim} {L : ℕ → ℕ} [∀ n, NeZero (L n)] {R : ℕ → ℝ} {h : ℕ → ℕ}
  {A : ∀ n, Retained d (L n) (R n) (h n)}

variable {ℓ : ℝ} (H : RegularSequence d ℓ A)

include H in
lemma turning : Tendsto (fun n => (A n).centerAvg (A n).magCost) atTop (𝓝 0) := by
  have hu := H.wide_boundary.const_mul
    ((2 : ℝ) ^ d.toNat * (4 * (1 + kappaConst d * (d.toNat : ℝ))))
  rw [mul_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => (A n).centerAvg_nonneg fun k x _ => (A n).magCost_nonneg k x)
    fun n => (A n).magCost_bound

end RegularSequence

end HubbardSurface.Sec7
