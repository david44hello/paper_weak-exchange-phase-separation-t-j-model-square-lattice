-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.EdgeRemovalsCutoff
public import WeakExchange.Neighbors
import Mathlib

/-!
# Torus maximum-norm shell bounds and bounded number of lost sites

Establishes the metric properties of `torusMaxDist` and the scaled distance `v(x)`
to a boundary subset `S`, the octant diagonal injection bound on level shells of
the maximum-norm distance near each unit cube meeting `S`, and the resulting bounds
on the set of lost/modified sites `{x ∈ I : v(x) < 4}` (both in terms of unit cubes
meeting `S` and in terms of hot cubes of side `s₁ R` as in Section 14.2).
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface

/-! ### Cyclic norm on `ZMod L` and triangle inequality for `torusMaxDist` -/

/-- Distance from `0` in the cyclic group `ZMod L`. -/
def zmodNorm {L : ℕ} (u : ZMod L) : ℕ :=
  min u.val (L - u.val)

section ZModNorm

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
lemma zmodNorm_zero : zmodNorm (0 : ZMod L) = 0 := by
  simp [zmodNorm]

lemma zmodNorm_neg (u : ZMod L) : zmodNorm (-u) = zmodNorm u := by
  by_cases hu : u = 0
  · subst hu; simp
  · let _ : NeZero u := ⟨hu⟩
    have hlt : u.val < L := ZMod.val_lt u
    unfold zmodNorm
    rw [ZMod.val_neg_of_ne_zero]
    have hsub : L - (L - u.val) = u.val := by omega
    rw [hsub, min_comm]

omit [NeZero L] in
lemma zmodNorm_natCast_le (n : ℕ) : zmodNorm (n : ZMod L) ≤ n := by
  unfold zmodNorm
  refine (min_le_left _ _).trans ?_
  rw [ZMod.val_natCast]
  exact Nat.mod_le n L

lemma zmodNorm_intCast_le (k : ℤ) : zmodNorm (k : ZMod L) ≤ k.natAbs := by
  rcases Int.natAbs_eq k with hk | hk
  · conv_lhs => rw [hk]
    rw [Int.cast_natCast]
    exact zmodNorm_natCast_le k.natAbs
  · conv_lhs => rw [hk]
    rw [Int.cast_neg, Int.cast_natCast, zmodNorm_neg]
    exact zmodNorm_natCast_le k.natAbs

lemma exists_int_eq_zmodNorm (u : ZMod L) :
    ∃ k : ℤ, (k : ZMod L) = u ∧ k.natAbs = zmodNorm u := by
  have hlt : u.val < L := ZMod.val_lt u
  by_cases hle : u.val ≤ L - u.val
  · refine ⟨(u.val : ℤ), ?_, ?_⟩
    · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    · rw [Int.natAbs_natCast, zmodNorm, min_eq_left hle]
  · refine ⟨-((L - u.val : ℕ) : ℤ), ?_, ?_⟩
    · rw [Int.cast_neg, Int.cast_natCast]
      have hsum : ((L - u.val : ℕ) : ZMod L) + (u.val : ZMod L) = 0 := by
        rw [← Nat.cast_add, show L - u.val + u.val = L by omega, ZMod.natCast_self]
      rw [ZMod.natCast_zmod_val] at hsum
      exact neg_eq_iff_add_eq_zero.mpr hsum
    · rw [Int.natAbs_neg, Int.natAbs_natCast, zmodNorm, min_eq_right (le_of_not_ge hle)]

lemma zmodNorm_add_le (u v : ZMod L) : zmodNorm (u + v) ≤ zmodNorm u + zmodNorm v := by
  obtain ⟨ku, rfl, hku⟩ := exists_int_eq_zmodNorm u
  obtain ⟨kv, rfl, hkv⟩ := exists_int_eq_zmodNorm v
  rw [← Int.cast_add, ← hku, ← hkv]
  exact (zmodNorm_intCast_le (ku + kv)).trans (Int.natAbs_add_le ku kv)

end ZModNorm

section TorusDist

variable {D L : ℕ} [NeZero L]

omit [NeZero L] in
lemma torusMaxDist_eq_sup_removal (x y : Site D L) :
    torusMaxDist x y = Finset.univ.sup fun j : Fin D => zmodNorm (x j - y j) := rfl

omit [NeZero L] in
lemma torusMaxDist_self_removal (x : Site D L) : torusMaxDist x x = 0 := by
  simp [torusMaxDist_eq_sup_removal, zmodNorm_zero]

lemma torusMaxDist_comm_removal (x y : Site D L) : torusMaxDist x y = torusMaxDist y x := by
  simp only [torusMaxDist_eq_sup_removal]
  refine Finset.sup_congr rfl fun j _ => ?_
  rw [← neg_sub (y j) (x j), zmodNorm_neg]

lemma torusMaxDist_triangle_removal (x y z : Site D L) :
    torusMaxDist x z ≤ torusMaxDist x y + torusMaxDist y z := by
  rw [torusMaxDist_eq_sup_removal]
  refine Finset.sup_le fun j _ => ?_
  have hsplit : x j - z j = (x j - y j) + (y j - z j) := by ring
  rw [hsplit]
  refine (zmodNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact Finset.le_sup (f := fun i : Fin D => zmodNorm (x i - y i)) (Finset.mem_univ j)
  · exact Finset.le_sup (f := fun i : Fin D => zmodNorm (y i - z i)) (Finset.mem_univ j)

lemma torusMaxDist_le_one_of_adj_removal {x y : Site D L} (hadj : (torusGraph D L).Adj x y) :
    torusMaxDist x y ≤ 1 := by
  obtain ⟨_, j, rfl | rfl⟩ := hadj
  · rw [torusMaxDist_eq_sup_removal]
    refine Finset.sup_le fun i _ => ?_
    simp only [Pi.add_apply]
    by_cases hi : i = j
    · subst hi
      have h : x i - (x i + (Pi.single i 1 : Site D L) i) = -(1 : ZMod L) := by simp
      rw [h, zmodNorm_neg]
      simpa using zmodNorm_natCast_le (L := L) 1
    · have h : x i - (x i + (Pi.single j 1 : Site D L) i) = 0 := by simp [hi]
      rw [h, zmodNorm_zero]
      omega
  · rw [torusMaxDist_eq_sup_removal]
    refine Finset.sup_le fun i _ => ?_
    simp only [Pi.add_apply]
    by_cases hi : i = j
    · subst hi
      have h : (y i + (Pi.single i 1 : Site D L) i) - y i = (1 : ZMod L) := by simp
      rw [h]
      simpa using zmodNorm_natCast_le (L := L) 1
    · have h : (y i + (Pi.single j 1 : Site D L) i) - y i = 0 := by simp [hi]
      rw [h, zmodNorm_zero]
      omega

end TorusDist

/-! ### Distance to a boundary subset `S`, cutoff `ϑ_S`, `χ_S`, and `lostSites` -/

/-- Lattice maximum-norm distance from `x` to a nonempty subset `S` (`0` if `S` is empty). -/
def siteDist {D L : ℕ} [NeZero L] (S : Finset (Site D L)) (x : Site D L) : ℕ :=
  if hS : S.Nonempty then S.inf' hS (torusMaxDist x) else 0

/-- Scaled distance `v(x) = dist(x, S)` in units of `R` (`4` when `S = ∅` so the cutoff is trivial). -/
def scaledDist {D L : ℕ} [NeZero L] (R : ℝ) (S : Finset (Site D L)) (x : Site D L) : ℝ :=
  if S.Nonempty then (siteDist S x : ℝ) / R else 4

lemma siteDist_eq_inf' {D L : ℕ} [NeZero L] {S : Finset (Site D L)} (hS : S.Nonempty)
    (x : Site D L) : siteDist S x = S.inf' hS (torusMaxDist x) :=
  dite_eq_left hS

lemma scaledDist_eq_div {D L : ℕ} [NeZero L] {R : ℝ} {S : Finset (Site D L)} (hS : S.Nonempty)
    (x : Site D L) : scaledDist R S x = (siteDist S x : ℝ) / R :=
  ite_eq_left hS

lemma exists_mem_siteDist {D L : ℕ} [NeZero L] {S : Finset (Site D L)} (hS : S.Nonempty)
    (x : Site D L) : ∃ z ∈ S, torusMaxDist x z = siteDist S x := by
  rw [siteDist_eq_inf' hS]
  obtain ⟨z, hz, heq⟩ := Finset.exists_mem_eq_inf' hS (torusMaxDist x)
  exact ⟨z, hz, heq.symm⟩

lemma siteDist_le_of_mem {D L : ℕ} [NeZero L] {S : Finset (Site D L)} {z : Site D L}
    (hz : z ∈ S) (x : Site D L) : siteDist S x ≤ torusMaxDist x z := by
  rw [siteDist_eq_inf' ⟨z, hz⟩]
  exact Finset.inf'_le _ hz

lemma siteDist_le_add {D L : ℕ} [NeZero L] {S : Finset (Site D L)} (hS : S.Nonempty)
    (x y : Site D L) : siteDist S x ≤ siteDist S y + torusMaxDist x y := by
  obtain ⟨z, hz, hzeq⟩ := exists_mem_siteDist hS y
  rw [← hzeq]
  refine (siteDist_le_of_mem hz x).trans ?_
  linarith [torusMaxDist_triangle_removal x y z]

lemma abs_scaledDist_sub_le {D L : ℕ} [NeZero L] {R : ℝ} (hR : 0 < R)
    (S : Finset (Site D L)) (x y : Site D L) :
    |scaledDist R S x - scaledDist R S y| ≤ (torusMaxDist x y : ℝ) / R := by
  by_cases hS : S.Nonempty
  · rw [scaledDist_eq_div hS, scaledDist_eq_div hS, ← sub_div, abs_div, abs_of_pos hR]
    refine div_le_div_of_nonneg_right ?_ hR.le
    have h1 : (siteDist S x : ℝ) ≤ (siteDist S y : ℝ) + (torusMaxDist x y : ℝ) := by
      exact_mod_cast siteDist_le_add hS x y
    have h2 : (siteDist S y : ℝ) ≤ (siteDist S x : ℝ) + (torusMaxDist x y : ℝ) := by
      rw [torusMaxDist_comm_removal x y]
      exact_mod_cast siteDist_le_add hS y x
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · simp [scaledDist, hS]
    positivity

/-- The Section 14.1 angle `ϑ_S` supported on `I` (`0` outside `I`). -/
def thetaS (d : Dim) {L : ℕ} [NeZero L] (R : ℝ)
    (S I : Finset (Sites d L)) (x : Sites d L) : ℝ :=
  if x ∈ I then cutoffProfile (scaledDist R S x) else 0

/-- The Section 14.1 retained amplitude `χ_S = cos ϑ_S` (`1` outside `I` and for `v ≥ 4`). -/
def chiS (d : Dim) {L : ℕ} [NeZero L] (R : ℝ)
    (S I : Finset (Sites d L)) (x : Sites d L) : ℝ :=
  Real.cos (thetaS d R S I x)

/-- The set `{x ∈ I : v(x) < 4}` of sites in `I` where holes may be modified/removed. -/
def lostSites (d : Dim) {L : ℕ} [NeZero L] (R : ℝ)
    (S I : Finset (Sites d L)) : Finset (Sites d L) :=
  I.filter fun x => scaledDist R S x < 4

lemma thetaS_mem_Icc (d : Dim) {L : ℕ} [NeZero L] (R : ℝ)
    (S I : Finset (Sites d L)) (x : Sites d L) :
    0 ≤ thetaS d R S I x ∧ thetaS d R S I x ≤ Real.pi / 2 := by
  unfold thetaS
  split_ifs
  · exact ⟨cutoffProfile_nonneg _, cutoffProfile_le_pi_div_two _⟩
  · exact ⟨le_rfl, by positivity⟩

lemma thetaS_eq_zero_of_notMem_lostSites (d : Dim) {L : ℕ} [NeZero L] (R : ℝ)
    (S I : Finset (Sites d L)) {x : Sites d L} (hx : x ∉ lostSites d R S I) :
    thetaS d R S I x = 0 := by
  unfold thetaS
  by_cases hxI : x ∈ I
  · rw [ite_eq_left hxI]
    have hv : 4 ≤ scaledDist R S x := by
      by_contra hlt
      exact hx (Finset.mem_filter.mpr ⟨hxI, lt_of_not_ge hlt⟩)
    exact cutoffProfile_of_four_le hv
  · exact ite_eq_right hxI

lemma chiS_eq_one_of_notMem_lostSites (d : Dim) {L : ℕ} [NeZero L] (R : ℝ)
    (S I : Finset (Sites d L)) {x : Sites d L} (hx : x ∉ lostSites d R S I) :
    chiS d R S I x = 1 := by
  rw [chiS, thetaS_eq_zero_of_notMem_lostSites d R S I hx, Real.cos_zero]

lemma chiS_eq_zero_of_le_three (d : Dim) {L : ℕ} [NeZero L] (R : ℝ)
    (S I : Finset (Sites d L)) {x : Sites d L} (hxI : x ∈ I)
    (hv : scaledDist R S x ≤ 3) :
    chiS d R S I x = 0 := by
  rw [chiS, thetaS, ite_eq_left hxI, cutoffProfile_of_le_three hv, Real.cos_pi_div_two]

/-! ### Integer lattice octant injection bound on distance shells -/

section IntShell

/-- Maximum-norm distance on `ℤ^D`. -/
def intMaxDist {D : ℕ} (y z : Fin D → ℤ) : ℕ :=
  Finset.univ.sup fun j : Fin D => (y j - z j).natAbs

/-- Distance to a nonempty finite set `S' ⊆ ℤ^D`. -/
def intSetDist {D : ℕ} (S' : Finset (Fin D → ℤ)) (hS' : S'.Nonempty) (y : Fin D → ℤ) : ℕ :=
  S'.inf' hS' (intMaxDist y)

/-- Octant sign vector `(±1, ..., ±1)` of `y ∈ ℤ^D`. -/
def octSign {D : ℕ} (y : Fin D → ℤ) : Fin D → ℤ :=
  fun j => if 0 ≤ y j then 1 else -1

lemma octSign_add {D : ℕ} (y : Fin D → ℤ) (t : ℕ) :
    octSign (fun j => y j + (t : ℤ) * octSign y j) = octSign y := by
  funext j
  change (if 0 ≤ y j + (t : ℤ) * octSign y j then 1 else -1) = octSign y j
  unfold octSign
  by_cases hy : 0 ≤ y j
  · simp only [ite_eq_left hy, mul_one, ite_eq_left (by omega : 0 ≤ y j + (t : ℤ))]
  · simp only [ite_eq_right hy, mul_neg_one, ite_eq_right (by omega : ¬ 0 ≤ y j + -(t : ℤ))]

/-- Exact linear growth of `intSetDist S'` along the outward octant diagonal when `S' ⊆ [0, q)^D`
and `q ≤ intSetDist S' hS' y`. -/
lemma intSetDist_add_octSign {D q : ℕ} (hD : 1 ≤ D)
    {S' : Finset (Fin D → ℤ)} (hS' : S'.Nonempty)
    (hS'_box : ∀ z ∈ S', ∀ j : Fin D, 0 ≤ z j ∧ z j < (q : ℤ))
    {y : Fin D → ℤ} (hyq : q ≤ intSetDist S' hS' y) (t : ℕ) :
    intSetDist S' hS' (fun j => y j + (t : ℤ) * octSign y j) = intSetDist S' hS' y + t := by
  let y' : Fin D → ℤ := fun j => y j + (t : ℤ) * octSign y j
  apply le_antisymm
  · obtain ⟨z, hz, heq⟩ := Finset.exists_mem_eq_inf' hS' (intMaxDist y)
    have hle : intSetDist S' hS' y' ≤ intMaxDist y' z := Finset.inf'_le _ hz
    refine hle.trans ?_
    rw [show intSetDist S' hS' y = intMaxDist y z from heq]
    unfold intMaxDist
    refine Finset.sup_le fun j _ => ?_
    have h1 : (y' j - z j).natAbs ≤ (y j - z j).natAbs + ((t : ℤ) * octSign y j).natAbs := by
      have hsplit : y' j - z j = (y j - z j) + (t : ℤ) * octSign y j := by dsimp [y']; ring
      rw [hsplit]
      exact Int.natAbs_add_le _ _
    have h2 : ((t : ℤ) * octSign y j).natAbs = t := by
      unfold octSign
      split_ifs <;> simp
    rw [h2] at h1
    exact h1.trans (Nat.add_le_add_right
      (Finset.le_sup (f := fun i : Fin D => (y i - z i).natAbs) (Finset.mem_univ j)) t)
  · unfold intSetDist
    refine Finset.le_inf' hS' _ fun z hz => ?_
    have hz_ge : intSetDist S' hS' y ≤ intMaxDist y z := Finset.inf'_le _ hz
    have huniv : (Finset.univ : Finset (Fin D)).Nonempty :=
      ⟨⟨0, hD⟩, Finset.mem_univ _⟩
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' huniv (fun j : Fin D => (y j - z j).natAbs)
    have hmax_eq : intMaxDist y z = (y j₀ - z j₀).natAbs := by
      apply le_antisymm
      · unfold intMaxDist
        refine Finset.sup_le fun j _ => ?_
        rw [← hj₀]
        exact Finset.le_sup' (fun i : Fin D => (y i - z i).natAbs) (Finset.mem_univ j)
      · exact Finset.le_sup (f := fun i : Fin D => (y i - z i).natAbs) (Finset.mem_univ j₀)
    have hq_le : q ≤ (y j₀ - z j₀).natAbs := hyq.trans (hz_ge.trans_eq hmax_eq)
    have hzb := hS'_box z hz j₀
    have hout : (q : ℤ) ≤ y j₀ ∨ y j₀ < 0 := by
      by_contra hmid
      push Not at hmid
      omega
    have hstep : (y j₀ - z j₀).natAbs + t = (y' j₀ - z j₀).natAbs := by
      dsimp only [y', octSign]
      rcases hout with hge | hlt
      · have h0 : 0 ≤ y j₀ := by omega
        rw [ite_eq_left h0]
        omega
      · have h0 : ¬ (0 ≤ y j₀) := by omega
        rw [ite_eq_right h0]
        omega
    calc intSetDist S' hS' y + t
        ≤ intMaxDist y z + t := Nat.add_le_add_right hz_ge t
      _ = (y j₀ - z j₀).natAbs + t := by rw [hmax_eq]
      _ = (y' j₀ - z j₀).natAbs := hstep
      _ ≤ intMaxDist y' z :=
          Finset.le_sup (f := fun i : Fin D => (y' i - z i).natAbs) (Finset.mem_univ j₀)

/-- Cardinality bound on `{y ∈ [-M, M]^D | K₁ ≤ intSetDist S' hS' y ≤ K₂}` when `S' ⊆ [0, q)^D`
and `q ≤ K₁ ≤ K₂`. -/
theorem card_intShell_le {D q M K₁ K₂ : ℕ} (hD : 1 ≤ D)
    {S' : Finset (Fin D → ℤ)} (hS' : S'.Nonempty)
    (hS'_box : ∀ z ∈ S', ∀ j : Fin D, 0 ≤ z j ∧ z j < (q : ℤ))
    (hqK : q ≤ K₁) (_hK : K₁ ≤ K₂) :
    let B := Fintype.piFinset fun _ : Fin D => Finset.Icc (-(M : ℤ)) (M : ℤ)
    (B.filter fun y => K₁ ≤ intSetDist S' hS' y ∧ intSetDist S' hS' y ≤ K₂).card ≤
      2 ^ D * (4 * M + 1) ^ (D - 1) * (K₂ + 1 - K₁) := by
  intro B
  let Shell := B.filter fun y => K₁ ≤ intSetDist S' hS' y ∧ intSetDist S' hS' y ≤ K₂
  let j₀ : Fin D := ⟨0, hD⟩
  let Rest := {j : Fin D // j ≠ j₀}
  let Target : Finset ((Fin D → Bool) × (Rest → ℤ) × ℕ) :=
    (Finset.univ : Finset (Fin D → Bool)) ×ˢ
      ((Fintype.piFinset fun _ : Rest => Finset.Icc (-(2 * (M : ℤ))) (2 * (M : ℤ))) ×ˢ
        Finset.Icc K₁ K₂)
  let φ (y : Fin D → ℤ) : (Fin D → Bool) × (Rest → ℤ) × ℕ :=
    (fun j => decide (0 ≤ y j),
     fun r => y r.1 - octSign y r.1 * octSign y j₀ * y j₀,
     intSetDist S' hS' y)
  have hmaps : Set.MapsTo φ (Shell : Set (Fin D → ℤ)) (Target : Set _) := by
    intro y hy
    obtain ⟨hyB, hK1, hK2⟩ := Finset.mem_filter.mp hy
    have hc : ∀ j : Fin D, -(M : ℤ) ≤ y j ∧ y j ≤ (M : ℤ) := fun j =>
      Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hyB j)
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · refine Fintype.mem_piFinset.mpr fun r => Finset.mem_Icc.mpr ?_
      have hr := hc r.1
      have h0 := hc j₀
      dsimp only [φ, octSign]
      by_cases h1 : 0 ≤ y r.1 <;> by_cases h2 : 0 ≤ y j₀ <;> simp [h1, h2] <;> omega
    · exact Finset.mem_Icc.mpr ⟨hK1, hK2⟩
  have hinj : Set.InjOn φ (Shell : Set (Fin D → ℤ)) := by
    intro y₁ hy₁ y₂ hy₂ hφ
    obtain ⟨_, hK1_1, _⟩ := Finset.mem_filter.mp hy₁
    obtain ⟨_, hK1_2, _⟩ := Finset.mem_filter.mp hy₂
    have hbool : (fun j => decide (0 ≤ y₁ j)) = (fun j => decide (0 ≤ y₂ j)) :=
      congrArg Prod.fst hφ
    have hw : (fun r : Rest => y₁ r.1 - octSign y₁ r.1 * octSign y₁ j₀ * y₁ j₀) =
        (fun r : Rest => y₂ r.1 - octSign y₂ r.1 * octSign y₂ j₀ * y₂ j₀) :=
      congrArg (fun p => p.2.1) hφ
    have hd : intSetDist S' hS' y₁ = intSetDist S' hS' y₂ :=
      congrArg (fun p => p.2.2) hφ
    have hoct : octSign y₁ = octSign y₂ := by
      funext j
      have hb := congrFun hbool j
      unfold octSign
      by_cases h1 : 0 ≤ y₁ j <;> by_cases h2 : 0 ≤ y₂ j <;> simp [h1, h2] at hb ⊢
    let t₁ : ℤ := octSign y₁ j₀ * y₁ j₀
    let t₂ : ℤ := octSign y₁ j₀ * y₂ j₀
    have hdiff : ∀ j : Fin D, y₂ j - y₁ j = (t₂ - t₁) * octSign y₁ j := by
      intro j
      by_cases hj : j = j₀
      · subst hj
        have hsq : octSign y₁ j₀ * octSign y₁ j₀ = 1 := by
          unfold octSign; split_ifs <;> norm_num
        dsimp only [t₁, t₂]
        linear_combination (y₂ j₀ - y₁ j₀) * (Eq.symm hsq)
      · have hwj := congrFun hw ⟨j, hj⟩
        dsimp only at hwj
        rw [← hoct] at hwj
        dsimp only [t₁, t₂]
        linarith
    rcases le_total t₁ t₂ with hle | hle
    · let t : ℕ := (t₂ - t₁).toNat
      have ht : (t : ℤ) = t₂ - t₁ := Int.toNat_of_nonneg (by omega)
      have hy₂_eq : y₂ = fun j => y₁ j + (t : ℤ) * octSign y₁ j := by
        funext j; rw [ht]; linarith [hdiff j]
      have hdist := intSetDist_add_octSign hD hS' hS'_box (hqK.trans hK1_1) t
      rw [← hy₂_eq, ← hd] at hdist
      have ht0 : t = 0 := by omega
      funext j
      have hzj := congrFun hy₂_eq j
      rw [ht0] at hzj
      simp at hzj
      exact hzj.symm
    · let t : ℕ := (t₁ - t₂).toNat
      have ht : (t : ℤ) = t₁ - t₂ := Int.toNat_of_nonneg (by omega)
      have hy₁_eq : y₁ = fun j => y₂ j + (t : ℤ) * octSign y₂ j := by
        funext j; rw [← hoct, ht]; linarith [hdiff j]
      have hdist := intSetDist_add_octSign hD hS' hS'_box (hqK.trans hK1_2) t
      rw [← hy₁_eq, hd] at hdist
      have ht0 : t = 0 := by omega
      funext j
      have hzj := congrFun hy₁_eq j
      rw [ht0] at hzj
      simp at hzj
      exact hzj
  refine (Finset.card_le_card_of_injOn φ hmaps hinj).trans ?_
  have hc1 : (Finset.univ : Finset (Fin D → Bool)).card = 2 ^ D := by simp
  have hc2 : (Fintype.piFinset fun _ : Rest =>
      Finset.Icc (-(2 * (M : ℤ))) (2 * (M : ℤ))).card = (4 * M + 1) ^ (D - 1) := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
    have hIcc : ((2 * (M : ℤ)) + 1 - -(2 * (M : ℤ))).toNat = 4 * M + 1 := by omega
    have hRest : Fintype.card Rest = D - 1 := by
      dsimp only [Rest]
      rw [Fintype.card_subtype]
      have hfeq : Finset.univ.filter (fun j : Fin D => j ≠ j₀) = Finset.univ.erase j₀ := by
        ext j; by_cases hj : j = j₀ <;> simp [hj]
      rw [hfeq, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
    rw [hIcc, hRest]
  have hc3 : (Finset.Icc K₁ K₂).card = K₂ + 1 - K₁ := Nat.card_Icc K₁ K₂
  dsimp only [Target]
  rw [Finset.card_product, Finset.card_product, hc1, hc2, hc3, ← Nat.mul_assoc]

end IntShell

/-! ### Unit cube grid and torus shell cardinality bound -/

/-- Lattice side `max 1 ⌈R⌉₊` of a unit cube in scaled coordinates. -/
def unitSide (R : ℝ) : ℕ := max 1 ⌈R⌉₊

lemma unitSide_pos (R : ℝ) : 0 < unitSide R := by unfold unitSide; omega

lemma le_unitSide (R : ℝ) : R ≤ (unitSide R : ℝ) := by
  have h : (⌈R⌉₊ : ℝ) ≤ (unitSide R : ℝ) := by
    unfold unitSide; exact_mod_cast le_max_right 1 ⌈R⌉₊
  exact (Nat.le_ceil R).trans h

lemma unitSide_le_two_mul {R : ℝ} (hR : 1 ≤ R) : (unitSide R : ℝ) ≤ 2 * R := by
  have h1 : 1 ≤ ⌈R⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have h2 : unitSide R = ⌈R⌉₊ := max_eq_right h1
  rw [h2]
  have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ R)
  linarith

/-- Origins of a canonical family of cubes of side `unitSide R` covering `Sites d L`. -/
def unitGridOrigins (d : Dim) (L : ℕ) [NeZero L] (R : ℝ) : Finset (Sites d L) :=
  let q := unitSide R
  Fintype.piFinset fun _ : Fin d.toNat =>
    (Finset.range ((L - 1) / q + 1)).image fun k => ((k * q : ℕ) : ZMod L)

/-- Unit-cube origins whose cube of side `unitSide R` meets `S` (`#S` in Sections 14.1 and 15.3). -/
def unitCubesMeeting (d : Dim) (L : ℕ) [NeZero L] (R : ℝ)
    (S : Finset (Sites d L)) : Finset (Sites d L) :=
  (unitGridOrigins d L R).filter fun a => (cube (unitSide R) a ∩ S).Nonempty

lemma mem_biUnion_unitGridOrigins (d : Dim) (L : ℕ) [NeZero L] (R : ℝ) (z : Sites d L) :
    z ∈ (unitGridOrigins d L R).biUnion (cube (unitSide R)) := by
  let q := unitSide R
  have hq : 0 < q := unitSide_pos R
  have hL : 0 < L := NeZero.pos L
  let a : Sites d L := fun j => ((((z j).val / q) * q : ℕ) : ZMod L)
  refine Finset.mem_biUnion.mpr ⟨a, ?_, ?_⟩
  · refine Fintype.mem_piFinset.mpr fun j => Finset.mem_image.mpr ⟨(z j).val / q, ?_, rfl⟩
    rw [Finset.mem_range]
    have hlt : (z j).val ≤ L - 1 := by have := ZMod.val_lt (z j); omega
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hlt)
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
    have hlt_z : (z j).val < L := ZMod.val_lt (z j)
    have hle_a : ((z j).val / q) * q ≤ (z j).val := Nat.div_mul_le_self _ _
    have hlt_a : ((z j).val / q) * q < L := hle_a.trans_lt hlt_z
    have hdiff : z j - a j = (((z j).val - ((z j).val / q) * q : ℕ) : ZMod L) := by
      dsimp only [a]
      rw [Nat.cast_sub hle_a, ZMod.natCast_zmod_val]
    have hrem : (z j).val - ((z j).val / q) * q < q := by
      have hmod := Nat.mod_lt (z j).val hq
      have hdiv := Nat.div_add_mod (z j).val q
      have hcomm : q * ((z j).val / q) = ((z j).val / q) * q := mul_comm _ _
      omega
    have hremL : (z j).val - ((z j).val / q) * q < L := by omega
    rw [hdiff, ZMod.val_natCast_of_lt hremL]
    exact hrem

lemma subset_biUnion_unitCubesMeeting (d : Dim) (L : ℕ) [NeZero L] (R : ℝ)
    (S : Finset (Sites d L)) :
    S ⊆ (unitCubesMeeting d L R S).biUnion (cube (unitSide R)) := by
  intro z hz
  obtain ⟨a, ha, hza⟩ := Finset.mem_biUnion.mp (mem_biUnion_unitGridOrigins d L R z)
  exact Finset.mem_biUnion.mpr
    ⟨a, Finset.mem_filter.mpr ⟨ha, ⟨z, Finset.mem_inter.mpr ⟨hza, hz⟩⟩⟩, hza⟩

/-- Transfer of the octant shell cardinality bound to the torus `Sites d L`, for any cover `U`
of `S` by cubes of side `q` (`1 ≤ q ≤ K₁ ≤ K₂ ≤ 5 * q`), with no lower-bound restriction on `L`. -/
theorem card_torusShell_le_of_cover (d : Dim) {L : ℕ} [NeZero L]
    {q K₁ K₂ : ℕ} (_hq : 1 ≤ q) (hqK : q ≤ K₁) (hK : K₁ ≤ K₂) (hK5 : K₂ ≤ 5 * q)
    {S U : Finset (Sites d L)} (hcover : S ⊆ U.biUnion (cube q)) :
    (Finset.univ.filter fun x : Sites d L =>
      S.Nonempty ∧ K₁ ≤ siteDist S x ∧ siteDist S x ≤ K₂).card ≤
      U.card * (2 ^ d.toNat * (24 * q + 1) ^ (d.toNat - 1) * (K₂ + 1 - K₁)) := by
  have hD : 1 ≤ d.toNat := by cases d <;> decide
  let M := 6 * q
  let B_int : Finset (Fin d.toNat → ℤ) :=
    Fintype.piFinset fun _ : Fin d.toNat => Finset.Icc (-(M : ℤ)) (M : ℤ)
  let π (a : Sites d L) (y : Fin d.toNat → ℤ) : Sites d L :=
    fun j => a j + (y j : ZMod L)
  have hπ_lip : ∀ (a : Sites d L) (u v : Fin d.toNat → ℤ),
      torusMaxDist (π a u) (π a v) ≤ intMaxDist u v := by
    intro a u v
    rw [torusMaxDist_eq_sup_removal]
    refine Finset.sup_le fun j _ => ?_
    have hsub : π a u j - π a v j = ((u j - v j : ℤ) : ZMod L) := by
      dsimp only [π]; push_cast; ring
    rw [hsub]
    exact (zmodNorm_intCast_le _).trans
      (Finset.le_sup (f := fun i : Fin d.toNat => (u i - v i).natAbs) (Finset.mem_univ j))
  let localShell (a : Sites d L) : Finset (Sites d L) :=
    if ha : (cube q a ∩ S).Nonempty then
      let lift (z : Sites d L) : Fin d.toNat → ℤ := fun j => ((z j - a j).val : ℤ)
      let S' := (cube q a ∩ S).image lift
      have hS' : S'.Nonempty := ha.image lift
      (B_int.filter fun y => K₁ ≤ intSetDist S' hS' y ∧ intSetDist S' hS' y ≤ K₂).image (π a)
    else ∅
  have hsub : (Finset.univ.filter fun x : Sites d L =>
      S.Nonempty ∧ K₁ ≤ siteDist S x ∧ siteDist S x ≤ K₂) ⊆ U.biUnion localShell := by
    intro x hx
    obtain ⟨_, hSne, hK1, hK2⟩ := Finset.mem_filter.mp hx
    obtain ⟨z₀, hz₀S, hz₀eq⟩ := exists_mem_siteDist hSne x
    obtain ⟨a, haU, hz₀a⟩ := Finset.mem_biUnion.mp (hcover hz₀S)
    have ha_ne : (cube q a ∩ S).Nonempty := ⟨z₀, Finset.mem_inter.mpr ⟨hz₀a, hz₀S⟩⟩
    refine Finset.mem_biUnion.mpr ⟨a, haU, ?_⟩
    dsimp only [localShell]
    rw [dite_eq_left ha_ne]
    let lift (z : Sites d L) : Fin d.toNat → ℤ := fun j => ((z j - a j).val : ℤ)
    let S' := (cube q a ∩ S).image lift
    have hS' : S'.Nonempty := ha_ne.image lift
    have hdelta : ∀ j : Fin d.toNat,
        ∃ Δ : ℤ, (Δ : ZMod L) = x j - z₀ j ∧ Δ.natAbs = zmodNorm (x j - z₀ j) :=
      fun j => exists_int_eq_zmodNorm (x j - z₀ j)
    choose Δ hΔ_cast hΔ_abs using hdelta
    let y : Fin d.toNat → ℤ := fun j => lift z₀ j + Δ j
    refine Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · refine Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_
      have h1 : 0 ≤ lift z₀ j ∧ lift z₀ j < (q : ℤ) := by
        dsimp only [lift]
        have hlt := (Finset.mem_filter.mp hz₀a).2 j
        exact ⟨by positivity, by exact_mod_cast hlt⟩
      have h2 : (Δ j).natAbs ≤ K₂ := by
        rw [hΔ_abs]
        exact (Finset.le_sup (f := fun i => zmodNorm (x i - z₀ i)) (Finset.mem_univ j)).trans
          (hz₀eq.le.trans hK2)
      dsimp only [y, M]
      omega
    · -- K₁ ≤ intSetDist S' hS' y
      have hπy : π a y = x := by
        funext j
        dsimp only [π, y, lift]
        rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, hΔ_cast]
        ring
      have hge : siteDist S x ≤ intSetDist S' hS' y := by
        unfold intSetDist
        refine Finset.le_inf' hS' _ fun w hw => ?_
        rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
        have hπz : π a (lift z) = z := by
          funext j
          dsimp only [π, lift]
          rw [Int.cast_natCast, ZMod.natCast_zmod_val]
          ring
        have hzS : z ∈ S := (Finset.mem_inter.mp hz).2
        calc siteDist S x ≤ torusMaxDist x z := siteDist_le_of_mem hzS x
          _ = torusMaxDist (π a y) (π a (lift z)) := by rw [hπy, hπz]
          _ ≤ intMaxDist y (lift z) := hπ_lip a y (lift z)
      exact hK1.trans hge
    · -- intSetDist S' hS' y ≤ K₂
      have hz₀_mem : lift z₀ ∈ S' :=
        Finset.mem_image.mpr ⟨z₀, Finset.mem_inter.mpr ⟨hz₀a, hz₀S⟩, rfl⟩
      have hle : intSetDist S' hS' y ≤ intMaxDist y (lift z₀) := Finset.inf'_le _ hz₀_mem
      have heq : intMaxDist y (lift z₀) = torusMaxDist x z₀ := by
        unfold intMaxDist
        rw [torusMaxDist_eq_sup_removal]
        refine Finset.sup_congr rfl fun j _ => ?_
        have hsub : y j - lift z₀ j = Δ j := by dsimp only [y]; ring
        rw [hsub, hΔ_abs]
      exact hle.trans (heq.le.trans (hz₀eq.le.trans hK2))
    · funext j
      dsimp only [π, y, lift]
      rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, hΔ_cast]
      ring
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have hlocal_le : ∀ a ∈ U, (localShell a).card ≤
      2 ^ d.toNat * (24 * q + 1) ^ (d.toNat - 1) * (K₂ + 1 - K₁) := by
    intro a _
    dsimp only [localShell]
    split_ifs with ha
    · refine Finset.card_image_le.trans ?_
      have hbox : ∀ w ∈ (cube q a ∩ S).image (fun z : Sites d L => fun j => ((z j - a j).val : ℤ)),
          ∀ j : Fin d.toNat, 0 ≤ w j ∧ w j < (q : ℤ) := by
        intro w hw j
        rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
        have hlt := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2 j
        dsimp only
        exact ⟨by positivity, by exact_mod_cast hlt⟩
      have hc := card_intShell_le (M := M) hD (ha.image _) hbox hqK hK
      have h4M : 4 * M + 1 = 24 * q + 1 := by dsimp only [M]; omega
      rwa [h4M] at hc
    · simp
  simpa only [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hlocal_le

/-- Canonical unit-cube instantiation of `card_torusShell_le_of_cover`. -/
theorem card_torusShell_le (d : Dim) {L : ℕ} [NeZero L] (R : ℝ)
    {K₁ K₂ : ℕ} (hqK : unitSide R ≤ K₁) (hK : K₁ ≤ K₂) (hK5 : K₂ ≤ 5 * unitSide R)
    (S : Finset (Sites d L)) :
    (Finset.univ.filter fun x : Sites d L =>
      S.Nonempty ∧ K₁ ≤ siteDist S x ∧ siteDist S x ≤ K₂).card ≤
      (unitCubesMeeting d L R S).card *
        (2 ^ d.toNat * (24 * unitSide R + 1) ^ (d.toNat - 1) * (K₂ + 1 - K₁)) :=
  card_torusShell_le_of_cover d (unitSide_pos R) hqK hK hK5
    (subset_biUnion_unitCubesMeeting d L R S)

/-! ### Bounded number of lost sites `{x ∈ I : v(x) < 4}` -/

/-- Upper bound on the number and scaled volume of lost sites `{x ∈ I : v(x) < 4}` in terms of
the number of unit cubes meeting `S`. -/
theorem lostSites_card_le_unitCubes (d : Dim) {L : ℕ} [NeZero L] {R : ℝ} (hR : 1 ≤ R)
    (S I : Finset (Sites d L)) :
    (lostSites d R S I).card ≤
      (unitCubesMeeting d L R S).card * (9 * unitSide R) ^ d.toNat ∧
    ((lostSites d R S I).card : ℝ) / R ^ d.toNat ≤
      (18 : ℝ) ^ d.toNat * ((unitCubesMeeting d L R S).card : ℝ) := by
  let q := unitSide R
  have hR0 : 0 < R := by linarith
  let N_box (a : Sites d L) : Finset (Sites d L) :=
    (Fintype.piFinset fun _ : Fin d.toNat =>
      Finset.Icc (-(4 * (q : ℤ))) (5 * (q : ℤ) - 1)).image fun y j => a j + (y j : ZMod L)
  have hsub : lostSites d R S I ⊆ (unitCubesMeeting d L R S).biUnion N_box := by
    intro x hx
    obtain ⟨_, hlt⟩ := Finset.mem_filter.mp hx
    have hSne : S.Nonempty := by
      by_contra hempty
      simp [scaledDist, hempty] at hlt
    rw [scaledDist_eq_div hSne, div_lt_iff₀ hR0] at hlt
    obtain ⟨z₀, hz₀S, hz₀eq⟩ := exists_mem_siteDist hSne x
    obtain ⟨a, haU, hz₀a⟩ := Finset.mem_biUnion.mp (subset_biUnion_unitCubesMeeting d L R S hz₀S)
    refine Finset.mem_biUnion.mpr ⟨a, haU, ?_⟩
    have hdist_le : torusMaxDist x z₀ ≤ 4 * q := by
      have h1 : (torusMaxDist x z₀ : ℝ) < 4 * (q : ℝ) := by
        rw [hz₀eq]; exact hlt.trans_le (mul_le_mul_of_nonneg_left (le_unitSide R) (by norm_num))
      exact le_of_lt (by exact_mod_cast h1)
    choose Δ hΔ_cast hΔ_abs using fun j => exists_int_eq_zmodNorm (x j - z₀ j)
    let y : Fin d.toNat → ℤ := fun j => ((z₀ j - a j).val : ℤ) + Δ j
    refine Finset.mem_image.mpr ⟨y, Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_, ?_⟩
    · have hz_lt : (z₀ j - a j).val < q := (Finset.mem_filter.mp hz₀a).2 j
      have hΔ_le : (Δ j).natAbs ≤ 4 * q := by
        rw [hΔ_abs]
        exact (Finset.le_sup (f := fun i => zmodNorm (x i - z₀ i)) (Finset.mem_univ j)).trans hdist_le
      dsimp only [y]
      omega
    · funext j
      dsimp only [y]
      rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, hΔ_cast]
      ring
  have hcard : (lostSites d R S I).card ≤ (unitCubesMeeting d L R S).card * (9 * q) ^ d.toNat := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    have hN : ∀ a ∈ unitCubesMeeting d L R S, (N_box a).card ≤ (9 * q) ^ d.toNat := by
      intro a _
      dsimp only [N_box]
      refine Finset.card_image_le.trans ?_
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
      have hq1 : 1 ≤ q := le_max_left 1 _
      have hlen : ((5 * (q : ℤ) - 1) + 1 - -(4 * (q : ℤ))).toNat = 9 * q := by omega
      rw [hlen]
    simpa only [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hN
  refine ⟨hcard, ?_⟩
  have hcardR : ((lostSites d R S I).card : ℝ) ≤
      ((unitCubesMeeting d L R S).card : ℝ) * (9 * (q : ℝ)) ^ d.toNat := by
    exact_mod_cast hcard
  have hq2R : 9 * (q : ℝ) ≤ 18 * R := by linarith [unitSide_le_two_mul hR]
  have hpow : (9 * (q : ℝ)) ^ d.toNat ≤ (18 * R) ^ d.toNat :=
    pow_le_pow_left₀ (by positivity) hq2R d.toNat
  rw [div_le_iff₀ (pow_pos hR0 d.toNat)]
  calc ((lostSites d R S I).card : ℝ)
      ≤ ((unitCubesMeeting d L R S).card : ℝ) * (9 * (q : ℝ)) ^ d.toNat := hcardR
    _ ≤ ((unitCubesMeeting d L R S).card : ℝ) * (18 * R) ^ d.toNat :=
        mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    _ = (18 : ℝ) ^ d.toNat * ((unitCubesMeeting d L R S).card : ℝ) * R ^ d.toNat := by
        rw [mul_pow]; ring

/-- Section 14.2 bound on lost sites `{x ∈ I : v(x) < 4}` near a collection `H_cubes` of hot cube
corners of lattice side `q₁ = s₁ R`: if every point of `S` lies within distance `10 R` of some
hot cube in `H_cubes` and on one of at most `M_p` axis-aligned planes meeting that cube's
neighborhood, the lost volume in `I` is at most `C * M_p * s₁^(d-1) * #H_cubes` (`C s₁² #H` in 3D). -/
theorem lostSites_near_hotCubes_le (d : Dim) {L : ℕ} [NeZero L]
    {R : ℝ} (hR : 1 ≤ R) {q₁ M_p : ℕ} (hq₁ : unitSide R ≤ q₁)
    (H_cubes S I : Finset (Sites d L))
    (dir : Sites d L → Fin M_p → Fin d.toNat)
    (pos : Sites d L → Fin M_p → ZMod L)
    (hS_planes : ∀ z ∈ S, ∃ a ∈ H_cubes, ∃ k : Fin M_p,
      z (dir a k) = pos a k ∧
      ∀ j : Fin d.toNat, zmodNorm (z j - a j) ≤ q₁ + 10 * unitSide R) :
    (lostSites d R S I).card ≤
      H_cubes.card * M_p * (9 * unitSide R) * (2 * q₁ + 29 * unitSide R) ^ (d.toNat - 1) ∧
    ((lostSites d R S I).card : ℝ) / R ^ d.toNat ≤
      18 * (62 : ℝ) ^ (d.toNat - 1) * (M_p : ℝ) *
        ((q₁ : ℝ) / R) ^ (d.toNat - 1) * (H_cubes.card : ℝ) := by
  let q := unitSide R
  have hR0 : 0 < R := by linarith
  have hq1_pos : 1 ≤ q := le_max_left 1 _
  let slab (a : Sites d L) (k : Fin M_p) : Finset (Sites d L) :=
    let j₀ := dir a k
    let Rest := {j : Fin d.toNat // j ≠ j₀}
    ((Finset.Icc (-(4 * (q : ℤ))) (4 * (q : ℤ))) ×ˢ
      (Fintype.piFinset fun _ : Rest =>
        Finset.Icc (-((q₁ + 14 * q : ℕ) : ℤ)) ((q₁ + 14 * q : ℕ) : ℤ))).image
      fun p j =>
        if h : j = j₀ then pos a k + (p.1 : ZMod L)
        else a j + (p.2 ⟨j, h⟩ : ZMod L)
  have hsub : lostSites d R S I ⊆
      H_cubes.biUnion fun a => (Finset.univ : Finset (Fin M_p)).biUnion (slab a) := by
    intro x hx
    obtain ⟨_, hlt⟩ := Finset.mem_filter.mp hx
    have hSne : S.Nonempty := by
      by_contra hempty
      simp [scaledDist, hempty] at hlt
    rw [scaledDist_eq_div hSne, div_lt_iff₀ hR0] at hlt
    obtain ⟨z, hzS, hzeq⟩ := exists_mem_siteDist hSne x
    obtain ⟨a, haH, k, hz_plane, hz_box⟩ := hS_planes z hzS
    have hxz : torusMaxDist x z ≤ 4 * q := by
      have h1 : (torusMaxDist x z : ℝ) < 4 * (q : ℝ) := by
        rw [hzeq]; exact hlt.trans_le (mul_le_mul_of_nonneg_left (le_unitSide R) (by norm_num))
      exact le_of_lt (by exact_mod_cast h1)
    obtain ⟨Δ₀, hΔ₀_cast, hΔ₀_abs⟩ := exists_int_eq_zmodNorm (x (dir a k) - z (dir a k))
    choose Δ hΔ_cast hΔ_abs using fun j => exists_int_eq_zmodNorm (x j - a j)
    refine Finset.mem_biUnion.mpr ⟨a, haH, Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, ?_⟩⟩
    refine Finset.mem_image.mpr ⟨(Δ₀, fun r => Δ r.1), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · refine Finset.mem_Icc.mpr ?_
      have hle : Δ₀.natAbs ≤ 4 * q := by
        rw [hΔ₀_abs]
        exact (Finset.le_sup (f := fun i => zmodNorm (x i - z i)) (Finset.mem_univ _)).trans hxz
      omega
    · refine Fintype.mem_piFinset.mpr fun r => Finset.mem_Icc.mpr ?_
      have hle : (Δ r.1).natAbs ≤ q₁ + 14 * q := by
        rw [hΔ_abs]
        have hsplit : x r.1 - a r.1 = (x r.1 - z r.1) + (z r.1 - a r.1) := by ring
        rw [hsplit]
        have h1 : zmodNorm (x r.1 - z r.1) ≤ 4 * q :=
          (Finset.le_sup (f := fun i => zmodNorm (x i - z i)) (Finset.mem_univ _)).trans hxz
        have h2 := hz_box r.1
        have h3 := zmodNorm_add_le (x r.1 - z r.1) (z r.1 - a r.1)
        omega
      dsimp only
      omega
    · funext j
      by_cases hj : j = dir a k
      · subst hj
        rw [dite_eq_left rfl, hΔ₀_cast, hz_plane]
        ring
      · rw [dite_eq_right hj, hΔ_cast]
        ring
  have hslab_card : ∀ (a : Sites d L) (k : Fin M_p),
      (slab a k).card ≤ (9 * q) * (2 * q₁ + 29 * q) ^ (d.toNat - 1) := by
    intro a k
    dsimp only [slab]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Int.card_Icc, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_univ, Int.card_Icc]
    have h1 : ((4 * (q : ℤ)) + 1 - -(4 * (q : ℤ))).toNat ≤ 9 * q := by omega
    have h2 : (((q₁ + 14 * q : ℕ) : ℤ) + 1 - -((q₁ + 14 * q : ℕ) : ℤ)).toNat =
        2 * q₁ + 28 * q + 1 := by omega
    have h3 : 2 * q₁ + 28 * q + 1 ≤ 2 * q₁ + 29 * q := by omega
    have hRest : Fintype.card {j : Fin d.toNat // j ≠ dir a k} = d.toNat - 1 := by
      rw [Fintype.card_subtype]
      have hfeq : Finset.univ.filter (fun j : Fin d.toNat => j ≠ dir a k) =
          Finset.univ.erase (dir a k) := by
        ext j; by_cases hj : j = dir a k <;> simp [hj]
      rw [hfeq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [h2, hRest]
    exact Nat.mul_le_mul h1 (Nat.pow_le_pow_left h3 _)
  have hcard : (lostSites d R S I).card ≤
      H_cubes.card * M_p * (9 * q) * (2 * q₁ + 29 * q) ^ (d.toNat - 1) := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    have hinner : ∀ a ∈ H_cubes,
        ((Finset.univ : Finset (Fin M_p)).biUnion (slab a)).card ≤
          M_p * ((9 * q) * (2 * q₁ + 29 * q) ^ (d.toNat - 1)) := by
      intro a _
      refine Finset.card_biUnion_le.trans ?_
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M_p))) (fun k _ => hslab_card a k)
    have hsum := Finset.sum_le_sum hinner
    simp only [Finset.sum_const, smul_eq_mul] at hsum
    refine hsum.trans (le_of_eq ?_)
    ring
  refine ⟨hcard, ?_⟩
  have hD : 1 ≤ d.toNat := by cases d <;> decide
  have hpowR : R ^ d.toNat = R * R ^ (d.toNat - 1) := by
    cases d <;> simp [Dim.toNat] <;> ring
  have hcardR : ((lostSites d R S I).card : ℝ) ≤
      (H_cubes.card : ℝ) * (M_p : ℝ) * (9 * (q : ℝ)) *
        (2 * (q₁ : ℝ) + 29 * (q : ℝ)) ^ (d.toNat - 1) := by
    exact_mod_cast hcard
  have h9q : 9 * (q : ℝ) ≤ 18 * R := by linarith [unitSide_le_two_mul hR]
  have h31q : 2 * (q₁ : ℝ) + 29 * (q : ℝ) ≤ 62 * (q₁ : ℝ) := by
    have hqq₁ : (q : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁
    linarith
  have hpow31 : (2 * (q₁ : ℝ) + 29 * (q : ℝ)) ^ (d.toNat - 1) ≤
      (62 : ℝ) ^ (d.toNat - 1) * ((q₁ : ℝ) / R) ^ (d.toNat - 1) * R ^ (d.toNat - 1) := by
    have h1 := pow_le_pow_left₀ (by positivity) h31q (d.toNat - 1)
    have h2 : (62 * (q₁ : ℝ)) ^ (d.toNat - 1) =
        (62 : ℝ) ^ (d.toNat - 1) * ((q₁ : ℝ) / R) ^ (d.toNat - 1) * R ^ (d.toNat - 1) := by
      rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ hR0.ne', ← mul_pow]
    exact h1.trans_eq h2
  rw [div_le_iff₀ (pow_pos hR0 d.toNat)]
  calc ((lostSites d R S I).card : ℝ)
      ≤ (H_cubes.card : ℝ) * (M_p : ℝ) * (9 * (q : ℝ)) *
          (2 * (q₁ : ℝ) + 29 * (q : ℝ)) ^ (d.toNat - 1) := hcardR
    _ ≤ (H_cubes.card : ℝ) * (M_p : ℝ) * (18 * R) *
          ((62 : ℝ) ^ (d.toNat - 1) * ((q₁ : ℝ) / R) ^ (d.toNat - 1) * R ^ (d.toNat - 1)) := by
        have hm1 : (H_cubes.card : ℝ) * (M_p : ℝ) * (9 * (q : ℝ)) ≤
            (H_cubes.card : ℝ) * (M_p : ℝ) * (18 * R) :=
          mul_le_mul_of_nonneg_left h9q (by positivity)
        exact mul_le_mul hm1 hpow31 (by positivity) (by positivity)
    _ = 18 * (62 : ℝ) ^ (d.toNat - 1) * (M_p : ℝ) *
          ((q₁ : ℝ) / R) ^ (d.toNat - 1) * (H_cubes.card : ℝ) * (R * R ^ (d.toNat - 1)) := by
        ring
    _ = 18 * (62 : ℝ) ^ (d.toNat - 1) * (M_p : ℝ) *
          ((q₁ : ℝ) / R) ^ (d.toNat - 1) * (H_cubes.card : ℝ) * R ^ d.toNat := by
        rw [← hpowR]

end WeakExchange
