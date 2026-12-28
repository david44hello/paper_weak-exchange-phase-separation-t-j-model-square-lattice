-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeSingletSparseGap
public import SquareTJ.CrudeSingletSparsePath
import Mathlib

/-!
# The paths across the gaps of all lines (`SquareTJ.CrudeSinglet.ker_sum_le`)
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeSinglet

open SquareTJ.SingletsInside SquareTJ.SingletsMove SquareTJ.SingletsSmallSet
open scoped BigOperators Classical

/-! ### `kerSum` as a sum with fixed weights -/

lemma kerSum_congr {K : ℕ} {F G : ℕ → ℕ → ℝ}
    (h : ∀ v < 2 ^ K, ∀ v' < 2 ^ K, F v v' = G v v') : kerSum K F = kerSum K G := by
  unfold kerSum
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun k' _ => ?_
  split_ifs
  · congr 1
    refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun v' hv' => ?_
    exact h v (Finset.mem_range.mp (Finset.mem_filter.mp hv).1) v'
      (Finset.mem_range.mp (Finset.mem_filter.mp hv').1)
  · rfl

lemma kerSum_mono {K : ℕ} {F G : ℕ → ℕ → ℝ} (h : ∀ v v', F v v' ≤ G v v') :
    kerSum K F ≤ kerSum K G := by
  unfold kerSum
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun k _ =>
    Finset.sum_le_sum fun k' _ => ?_
  split_ifs
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun v' _ =>
      h v v') (by positivity)
  · exact le_rfl

lemma kerSum_zero (K : ℕ) : kerSum K (fun _ _ => 0) = 0 := by simp [kerSum]

lemma kerSum_add (K : ℕ) (F G : ℕ → ℕ → ℝ) :
    kerSum K (fun v v' => F v v' + G v v') = kerSum K F + kerSum K G := by
  unfold kerSum
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun k' _ => ?_
  split_ifs
  · simp only [Finset.sum_add_distrib, mul_add]
  · simp

lemma kerSum_smul (K : ℕ) (c : ℝ) (F : ℕ → ℕ → ℝ) :
    kerSum K (fun v v' => F v v' * c) = kerSum K F * c := by
  unfold kerSum
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun k' _ => ?_
  split_ifs
  · simp only [← Finset.sum_mul, mul_assoc]
  · simp

lemma kerSum_sum {ι : Type*} (K : ℕ) (I : Finset ι) (F : ι → ℕ → ℕ → ℝ) :
    kerSum K (fun v v' => ∑ i ∈ I, F i v v') = ∑ i ∈ I, kerSum K (F i) := by
  induction I using Finset.induction_on with
  | empty => simpa using kerSum_zero K
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    rw [kerSum_add, ih]

lemma kerSum_nonneg {K : ℕ} {F : ℕ → ℕ → ℝ} (h : ∀ v v', 0 ≤ F v v') : 0 ≤ kerSum K F := by
  rw [← kerSum_zero K]; exact kerSum_mono h

/-- The weight of a pair of places. -/
def kw (K v v' : ℕ) : ℝ := kerSum K fun a b => if a = v ∧ b = v' then 1 else 0

lemma kw_nonneg (K v v' : ℕ) : 0 ≤ kw K v v' :=
  kerSum_nonneg fun _ _ => by split_ifs <;> norm_num

lemma kerSum_eq (K : ℕ) (F : ℕ → ℕ → ℝ) :
    kerSum K F = ∑ q ∈ Finset.range (2 ^ K) ×ˢ Finset.range (2 ^ K), kw K q.1 q.2 * F q.1 q.2 := by
  have h1 : kerSum K F = kerSum K (fun v v' =>
      ∑ q ∈ Finset.range (2 ^ K) ×ˢ Finset.range (2 ^ K),
        (if v = q.1 ∧ v' = q.2 then (1 : ℝ) else 0) * F q.1 q.2) := by
    refine kerSum_congr fun v hv v' hv' => ?_
    rw [Finset.sum_eq_single (v, v')]
    · simp
    · rintro ⟨a, b⟩ _ hne
      rw [ite_eq_right, zero_mul]
      rintro ⟨rfl, rfl⟩; exact hne rfl
    · intro h; exact absurd (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hv,
        Finset.mem_range.mpr hv'⟩) h
  rw [h1, kerSum_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [kerSum_smul]; rfl

/-! ### Folding -/

/-- The reflection at the end of the line. -/
def foldN (S u : ℕ) : ℕ := if u < S then u else 2 * S - 1 - u

lemma foldN_lt {S u : ℕ} (hS : 0 < S) (hu : u < 2 * S) : foldN S u < S := by
  unfold foldN; split_ifs <;> omega

lemma foldN_dist {S u v : ℕ} (hu : u < 2 * S) (hv : v < 2 * S) :
    Int.natAbs ((foldN S u : ℤ) - foldN S v) ≤ Int.natAbs ((u : ℤ) - v) := by
  unfold foldN; split_ifs <;> omega

lemma foldN_near {S u v z C : ℕ} (hu : u < 2 * S) (hv : v < 2 * S) (hz : z < S)
    (h1 : z ≤ max (foldN S u) (foldN S v) + C) (h2 : min (foldN S u) (foldN S v) ≤ z + C) :
    (z ≤ max u v + C ∧ min u v ≤ z + C) ∨
      (2 * S - 1 - z ≤ max u v + C ∧ min u v ≤ 2 * S - 1 - z + C) := by
  unfold foldN at h1 h2; split_ifs at h1 h2 <;> omega

variable {L₁ L₂ : ℕ}

/-- One site for every line in the direction `a`. -/
def base (L₁ L₂ : ℕ) (a : Fin 2) : Finset (CellPt L₁ L₂) := Finset.univ.filter fun y => co a y = 0

/-- The index of a pair of places on a line. -/
abbrev LineIdx (L₁ L₂ : ℕ) : Type := CellPt L₁ L₂ × (ℕ × ℕ)

/-- All pairs of places on all lines in the direction `a`. -/
def idxs (L₁ L₂ K : ℕ) (a : Fin 2) : Finset (LineIdx L₁ L₂) :=
  base L₁ L₂ a ×ˢ (Finset.range (2 ^ K) ×ˢ Finset.range (2 ^ K))

/-- The site at the first place, and at the second place. -/
def sA (a : Fin 2) (i : LineIdx L₁ L₂) : CellPt L₁ L₂ := onL a i.1 (foldN (side L₁ L₂ a) i.2.1)

/-- The site at the second place. -/
def sB (a : Fin 2) (i : LineIdx L₁ L₂) : CellPt L₁ L₂ := onL a i.1 (foldN (side L₁ L₂ a) i.2.2)

/-- `z` lies within `C` of the part of the line between the two places. -/
def nearL (a : Fin 2) (C : ℕ) (i : LineIdx L₁ L₂) (z : CellPt L₁ L₂) : Prop :=
  (co (1 - a) z ≤ co (1 - a) i.1 + C ∧ co (1 - a) i.1 ≤ co (1 - a) z + C) ∧
    co a z ≤ max (co a (sA a i)) (co a (sB a i)) + C ∧
    min (co a (sA a i)) (co a (sB a i)) ≤ co a z + C

lemma card_base_near_le (a : Fin 2) (C : ℕ) (z : CellPt L₁ L₂) :
    ((base L₁ L₂ a).filter fun c =>
      co (1 - a) z ≤ co (1 - a) c + C ∧ co (1 - a) c ≤ co (1 - a) z + C).card ≤ 2 * C + 1 := by
  have hmap : ∀ c ∈ (base L₁ L₂ a).filter (fun c =>
      co (1 - a) z ≤ co (1 - a) c + C ∧ co (1 - a) c ≤ co (1 - a) z + C),
      co (1 - a) c ∈ Finset.Icc (co (1 - a) z - C) (co (1 - a) z - C + 2 * C) := by
    intro c hc
    have := (Finset.mem_filter.mp hc).2
    rw [Finset.mem_Icc]; omega
  refine (Finset.card_le_card_of_injOn _ hmap ?_).trans (by simp; omega)
  intro c hc c' hc' h
  refine pt_ext a ?_ h
  rw [(Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2,
    (Finset.mem_filter.mp (Finset.mem_filter.mp hc').1).2]

lemma sum_prod_split {α β : Type*} (I : Finset α) (J : Finset β) (f : α → ℝ) (D : ℝ) (X : β → ℝ) :
    ∑ i ∈ I ×ˢ J, f i.1 * (D * X i.2) = (∑ c ∈ I, f c) * (D * ∑ q ∈ J, X q) := by
  rw [Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]

/-- The weighted number of the pairs near one site. -/
lemma idx_near_le {K : ℕ} (a : Fin 2) (hK : 2 ^ K ≤ 2 * side L₁ L₂ a) (C : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (z : CellPt L₁ L₂) :
    ∑ i ∈ idxs L₁ L₂ K a, (if nearL a C i z then
      kw K i.2.1 i.2.2 * (D * (1 + |(i.2.1 : ℝ) - i.2.2|)) else 0) ≤
      (2 * C + 1) * (D * (2 * ((2 * C + 9) * ((K : ℝ) + 1) ^ 2))) := by
  let S := side L₁ L₂ a
  have hS : 0 < S := lt_of_le_of_lt (Nat.zero_le _) (co_lt a z)
  let ind : ℕ → ℕ → ℕ → ℝ := fun y v v' =>
    if y ≤ max v v' + C ∧ min v v' ≤ y + C then 1 + |(v : ℝ) - v'| else 0
  have hind : ∀ y v v', 0 ≤ ind y v v' := fun y v v' => by
    simp only [ind]; split_ifs <;> positivity
  let q : CellPt L₁ L₂ → Prop := fun c =>
    co (1 - a) z ≤ co (1 - a) c + C ∧ co (1 - a) c ≤ co (1 - a) z + C
  have hterm : ∀ i ∈ idxs L₁ L₂ K a, (if nearL a C i z then
      kw K i.2.1 i.2.2 * (D * (1 + |(i.2.1 : ℝ) - i.2.2|)) else 0) ≤
      (if q i.1 then (1 : ℝ) else 0) * (D * (kw K i.2.1 i.2.2 *
        (ind (co a z) i.2.1 i.2.2 + ind (2 * S - 1 - co a z) i.2.1 i.2.2))) := by
    rintro ⟨c, v, v'⟩ hi
    obtain ⟨_, hvv⟩ := Finset.mem_product.mp hi
    obtain ⟨hv, hv'⟩ := Finset.mem_product.mp hvv
    have hv1 : v < 2 * S := lt_of_lt_of_le (Finset.mem_range.mp hv) hK
    have hv2 : v' < 2 * S := lt_of_lt_of_le (Finset.mem_range.mp hv') hK
    have hk := kw_nonneg K v v'
    have h1 := hind (co a z) v v'
    have h2 := hind (2 * S - 1 - co a z) v v'
    by_cases hn : nearL a C (c, v, v') z
    · rw [ite_eq_left hn]
      obtain ⟨hq, h3, h4⟩ := hn
      have hqc : q c := hq
      simp only [sA, sB, co_onL a c (foldN_lt hS hv1), co_onL a c (foldN_lt hS hv2)] at h3 h4
      dsimp only
      rw [ite_eq_left hqc, one_mul]
      have hge : 1 + |(v : ℝ) - v'| ≤ ind (co a z) v v' + ind (2 * S - 1 - co a z) v v' := by
        rcases foldN_near hv1 hv2 (co_lt a z) h3 h4 with h | h
        · have : ind (co a z) v v' = 1 + |(v : ℝ) - v'| := ite_eq_left h
          linarith
        · have : ind (2 * S - 1 - co a z) v v' = 1 + |(v : ℝ) - v'| := ite_eq_left h
          linarith
      calc kw K v v' * (D * (1 + |(v : ℝ) - v'|)) = D * (kw K v v' * (1 + |(v : ℝ) - v'|)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hge hk) hD
    · rw [ite_eq_right hn]
      refine mul_nonneg (by split_ifs <;> norm_num) (mul_nonneg hD (mul_nonneg hk ?_))
      exact add_nonneg h1 h2
  refine (Finset.sum_le_sum hterm).trans ?_
  unfold idxs
  rw [sum_prod_split (base L₁ L₂ a) (Finset.range (2 ^ K) ×ˢ Finset.range (2 ^ K))
    (fun c => if q c then (1 : ℝ) else 0) D
    (fun r => kw K r.1 r.2 * (ind (co a z) r.1 r.2 + ind (2 * S - 1 - co a z) r.1 r.2))]
  have hker : ∑ q ∈ Finset.range (2 ^ K) ×ˢ Finset.range (2 ^ K), kw K q.1 q.2 *
      (ind (co a z) q.1 q.2 + ind (2 * S - 1 - co a z) q.1 q.2) ≤
      2 * ((2 * C + 9) * ((K : ℝ) + 1) ^ 2) := by
    rw [← kerSum_eq K (fun v v' => ind (co a z) v v' + ind (2 * S - 1 - co a z) v v'), kerSum_add]
    linarith [kerSum_near_le K C (co a z), kerSum_near_le K C (2 * S - 1 - co a z)]
  have hcard : ∑ c ∈ base L₁ L₂ a, (if q c then (1 : ℝ) else 0) ≤ 2 * C + 1 := by
    rw [Finset.sum_boole]
    exact_mod_cast card_base_near_le a C z
  have hker0 : 0 ≤ ∑ q ∈ Finset.range (2 ^ K) ×ˢ Finset.range (2 ^ K), kw K q.1 q.2 *
      (ind (co a z) q.1 q.2 + ind (2 * S - 1 - co a z) q.1 q.2) :=
    Finset.sum_nonneg fun q _ => mul_nonneg (kw_nonneg _ _ _) (add_nonneg (hind _ _ _) (hind _ _ _))
  exact mul_le_mul hcard (mul_le_mul_of_nonneg_left hker hD) (mul_nonneg hD hker0) (by positivity)

end SquareTJ.CrudeSinglet
