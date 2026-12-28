-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ShellDistance
import Mathlib

/-! # From off-diagonal norm decay to weighted localization

Partition any finite truncation of the input by its distance to the entire target.
The summable majorant is independent of the shape and cardinality of the target. -/

@[expose] public section
noncomputable section
namespace WeakExchange.Tails
open HubbardCoexistence HubbardFerro
open scoped ENNReal

variable {d : Dim} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {R C : ℝ} {A S : Finset (Lattice d)}

omit [NormedSpace ℂ E] in
lemma hasSum_sq_lattice (F : VectorLatticeL2 d E) :
    HasSum (fun x => ‖F x‖ ^ 2) (‖F‖ ^ 2) := by
  have htwo : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by simp
  simpa [htwo] using lp.hasSum_norm (by simp : 0 < (2 : ℝ≥0∞).toReal) F

lemma norm_sq_indicatorOp (F : VectorLatticeL2 d E) (S : Finset (Lattice d)) :
    ‖indicatorOp E (S : Set (Lattice d)) F‖ ^ 2 = ∑ x ∈ S, ‖F x‖ ^ 2 := by
  classical
  rw [← (hasSum_sq_lattice (indicatorOp E (S : Set (Lattice d)) F)).tsum_eq,
    tsum_eq_sum (s := S) (fun x hx => by simp [indicatorOp_apply, hx])]
  exact Finset.sum_congr rfl fun x hx => by simp [indicatorOp_apply, hx]

lemma sum_single_eq_indicator (F : VectorLatticeL2 d E) (S : Finset (Lattice d)) :
    ∑ y ∈ S, lp.single 2 y (F y) = indicatorOp E (S : Set (Lattice d)) F := by
  classical
  ext z
  rw [lp_finset_sum_apply, indicatorOp_apply]
  by_cases hz : z ∈ S
  · rw [Finset.sum_eq_single z]
    · simp [hz]
    · intro y _ hy
      rw [lp.coeFn_single, Pi.single_eq_of_ne (Ne.symm hy)]
    · exact fun habs => (habs hz).elim
  · simp only [Finset.mem_coe, hz, ↓reduceIte]
    refine Finset.sum_eq_zero fun y hy => ?_
    have hzy : z ≠ y := fun h => hz (h ▸ hy)
    rw [lp.coeFn_single, Pi.single_eq_of_ne hzy]

lemma latWeight_le_one (hR : 0 < R) (A : Finset (Lattice d)) (x : Lattice d) :
    latWeight R A x ≤ 1 := by
  unfold latWeight
  exact Real.rpow_le_one_of_one_le_of_nonpos
    (le_add_of_nonneg_right (by positivity)) (neg_nonpos.mpr (by positivity))

lemma summable_latWeight_mul (hR : 0 < R) (A : Finset (Lattice d))
    {f : Lattice d → ℝ} (hf : ∀ x, 0 ≤ f x) (hs : Summable f) :
    Summable (fun x => latWeight R A x * f x) :=
  Summable.of_nonneg_of_le (fun x => mul_nonneg (latWeight_nonneg hR A x) (hf x))
    (fun x => mul_le_of_le_one_left (hf x) (latWeight_le_one hR A x)) hs

lemma layer_norm (hR : 0 < R) {j : ℕ} (hj : ∀ x ∈ S, layer R A x = j)
    (F : LatticeL2 d) :
    ‖indicatorOp ℂ (S : Set (Lattice d)) F‖ ≤
      (2 * (1 + (j:ℝ))) ^ (2*d.toNat) *
        Real.sqrt (∑' x, latWeight R A x * ‖F x‖ ^ 2) := by
  have hs := summable_latWeight_mul hR A (fun x => sq_nonneg ‖F x‖)
    (hasSum_sq_lattice F).summable
  have hnn (x : Lattice d) : 0 ≤ latWeight R A x * ‖F x‖ ^ 2 :=
    mul_nonneg (latWeight_nonneg hR _ _) (sq_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sq_indicatorOp, mul_pow, Real.sq_sqrt (tsum_nonneg hnn), ← pow_mul,
    show 2*d.toNat*2 = 4*d.toNat by omega]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum S (fun x _ => hnn x)) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) (layer_weight hR (hj x hx))

private lemma layer_cancel {j : ℕ} {z : ℝ} (hz : (j:ℝ) ≤ z) (m : ℕ) :
    (1 + z) ^ (-((m + 2 : ℕ) : ℝ)) * (2 * (1 + (j:ℝ))) ^ m ≤
      2 ^ m * (1 + (j:ℝ))⁻¹ ^ 2 := by
  have hpos : 0 < 1 + z := by linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [Real.rpow_neg hpos.le, Real.rpow_natCast, ← one_div]
  refine le_trans (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le
    (by positivity : 0 < (1+(j:ℝ))^(m+2))
    (pow_le_pow_left₀ (by positivity) (add_le_add_right hz 1) _)) (by positivity)) ?_
  rw [mul_pow, pow_add]
  field_simp
  exact le_rfl

def TailBound (R C : ℝ) (T : LatticeL2 d →L[ℂ] VectorLatticeL2 d E) : Prop :=
  ∀ A B : Set (Lattice d),
    ‖(indicatorOp E A).comp (T.comp (indicatorOp ℂ B))‖ ≤
      C * (1 + rescaledSetDist R A B) ^ (-((2*d.toNat+2 : ℕ) : ℝ))

variable {T : LatticeL2 d →L[ℂ] VectorLatticeL2 d E}

lemma TailBound.layer_estimate (ht : TailBound R C T) (hR : 0 < R) (hC : 0 ≤ C)
    (hA : A.Nonempty) {j : ℕ} (hj : ∀ x ∈ S, layer R A x = j) (F : LatticeL2 d) :
    ‖indicatorOp E (A : Set (Lattice d)) (T (indicatorOp ℂ (S : Set (Lattice d)) F))‖ ≤
      C * 2 ^ (2*d.toNat) * Real.sqrt (∑' x, latWeight R A x * ‖F x‖ ^ 2) *
        (1 + (j:ℝ))⁻¹ ^ 2 := by
  rcases S.eq_empty_or_nonempty with he|hs
  · rw [he, Finset.coe_empty, indicatorOp_empty]
    simp only [zero_apply, map_zero, norm_zero]
    positivity
  let B := (S : Set (Lattice d))
  let P := indicatorOp ℂ B
  let U := (indicatorOp E (A : Set (Lattice d))).comp (T.comp P)
  have hid : P (P F) = P F := by
    change (P.comp P) F = P F
    simp [P, indicatorOp_comp_indicatorOp]
  have heq : U (P F) = indicatorOp E (A : Set (Lattice d)) (T (P F)) := by
    simp only [U, ContinuousLinearMap.comp_apply, hid]
  rw [← heq]
  refine (U.le_opNorm (P F)).trans ?_
  refine (mul_le_mul (ht A B) (layer_norm hR hj F) (norm_nonneg _) ?_).trans ?_
  · have hz := layer_distance hR hA hs hj
    have hb : 0 ≤ rescaledSetDist R A B := (Nat.cast_nonneg _).trans hz
    positivity
  have hz := layer_distance hR hA hs hj
  have hc := mul_le_mul_of_nonneg_left (layer_cancel hz (2*d.toNat)) hC
  have h := mul_le_mul_of_nonneg_right hc
    (Real.sqrt_nonneg (∑' x, latWeight R A x * ‖F x‖ ^ 2))
  dsimp only [B]
  exact (le_of_eq (by ring)).trans (h.trans_eq (by ring))

/-- Uniform weighted bound for scalar and vector-valued operators, on any finite target. -/
theorem TailBound.weighted (ht : TailBound R C T) (hR : 0 < R) (hC : 0 ≤ C)
    (A : Finset (Lattice d)) (F : LatticeL2 d) :
    ‖indicatorOp E (A : Set (Lattice d)) (T F)‖ ≤
      C * 2 ^ (2*d.toNat+1) * Real.sqrt (∑' x, latWeight R A x * ‖F x‖ ^ 2) := by
  classical
  rcases A.eq_empty_or_nonempty with he|hA
  · rw [he, Finset.coe_empty, indicatorOp_empty, zero_apply, norm_zero]
    positivity
  let U := (indicatorOp E (A : Set (Lattice d))).comp T
  let V : Lattice d → LatticeL2 d := fun y => lp.single 2 y (F y)
  have hsum : HasSum V F := lp.hasSum_single (by simp) F
  have htend : Filter.Tendsto (fun S : Finset (Lattice d) => ‖U (∑ x ∈ S, V x)‖)
      Filter.atTop (nhds ‖U F‖) := ((U.continuous.tendsto _).comp hsum).norm
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun S => ?_)
  let J := S.image (layer R A)
  have hj : ∀ x ∈ S, layer R A x ∈ J := fun x hx => Finset.mem_image_of_mem _ hx
  rw [← Finset.sum_fiberwise_of_maps_to hj V, map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hbound := mul_le_mul_of_nonneg_left (layer_sum_le J)
    (show 0 ≤ C * 2^(2*d.toNat) * Real.sqrt (∑' x, latWeight R A x * ‖F x‖ ^ 2)
      by positivity)
  refine le_trans ?_ (hbound.trans_eq (by ring))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  dsimp only [V]
  rw [sum_single_eq_indicator]
  exact ht.layer_estimate hR hC hA (fun x hx => (Finset.mem_filter.mp hx).2) F

/-- The same bound for a finite collection of columns, with a single pointwise majorant. -/
theorem TailBound.columns (ht : TailBound R C T) (hR : 0 < R) (hC : 0 ≤ C)
    (A : Finset (Lattice d)) {ι : Type*} [Fintype ι] (F : ι → LatticeL2 d)
    {D : Lattice d → ℝ} (hs : Summable D) (hd : ∀ x, ∑ i, ‖F i x‖ ^ 2 ≤ D x) :
    ∑ i, ∑ x ∈ A, ‖T (F i) x‖ ^ 2 ≤
      (C * 2 ^ (2*d.toNat+1)) ^ 2 * ∑' x, latWeight R A x * D x := by
  have hn (x : Lattice d) : 0 ≤ D x :=
    (Finset.sum_nonneg (fun i _ => sq_nonneg ‖F i x‖)).trans (hd x)
  have hsum (i : ι) := summable_latWeight_mul hR A (fun x => sq_nonneg ‖F i x‖)
    (hasSum_sq_lattice (F i)).summable
  calc
    _ ≤ ∑ i, (C * 2 ^ (2*d.toNat+1)) ^ 2 *
        ∑' x, latWeight R A x * ‖F i x‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := pow_le_pow_left₀ (norm_nonneg _) (ht.weighted hR hC A (F i)) 2
      rwa [norm_sq_indicatorOp, mul_pow, Real.sq_sqrt
        (tsum_nonneg fun x => mul_nonneg (latWeight_nonneg hR _ _) (sq_nonneg _))] at h
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun i _ => hsum i)]
      refine mul_le_mul_of_nonneg_left
        (Summable.tsum_le_tsum (fun x => ?_)
          (summable_sum (fun i _ => hsum i)) (summable_latWeight_mul hR A hn hs)) (sq_nonneg _)
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hd x) (latWeight_nonneg hR A x)

end WeakExchange.Tails
