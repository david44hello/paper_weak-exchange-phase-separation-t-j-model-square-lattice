-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Collar
public import WeakExchange.WhitneyGrid
public import WeakExchange.Whitney
import Mathlib

/-!
# Distance probability estimates and weighted sums under `SurfaceLaw`

From the thick-box and single-bond crossing hypotheses of `SurfaceLaw`, we prove
in both dimensions (`d = .d2` and `d = .d3`) and for arbitrary support of the
surface law `π`:
* the `O(A / q)` probability bound that a given site lies at a given integer
  periodic maximum-norm distance `r` (`1 ≤ r`, `4 * r ≤ q`) from `I` or `Iᶜ`,
* exact correspondences between `thicken`, `rim`, and `Whitney.torusDist`,
* weighted expectation bounds for arbitrary site and distance weight profiles,
  including outer strips, two-sided boundary strips, and inverse Whitney scales.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace NearSurface

open HubbardCoexistence HubbardFerro HubbardSurface

/-! ### Explicit dimensional constant for the thick-box witness-bond bound -/

/-- Number `d * 5^d` of candidate witness bonds for the distance-`r` event
(`50` in dimension two and `375` in dimension three). -/
def distProbConst (d : Dim) : ℝ :=
  (d.toNat * 5 ^ d.toNat : ℕ)

lemma distProbConst_pos (d : Dim) : 0 < distProbConst d := by
  unfold distProbConst
  have hd : 0 < d.toNat := Whitney.dim_toNat_pos d
  exact_mod_cast Nat.mul_pos hd (by positivity)

/-! ### One-dimensional periodic interval covering on `ZMod L` -/

section OneDim
variable {L : ℕ} [NeZero L]

lemma coordDist_add_nat_le (x₀ : ZMod L) (m : ℕ) :
    Whitney.coordDist x₀ (x₀ + (m : ZMod L)) ≤ m := by
  rw [Whitney.coordDist_comm]
  unfold Whitney.coordDist
  rw [add_sub_cancel_left]
  exact (min_le_left _ _).trans ((ZMod.val_natCast L m).le.trans (Nat.mod_le m L))

omit [NeZero L] in
lemma coordDist_sub_nat_le (x₀ : ZMod L) (m : ℕ) :
    Whitney.coordDist x₀ (x₀ - (m : ZMod L)) ≤ m := by
  unfold Whitney.coordDist
  rw [sub_sub_cancel]
  exact (min_le_left _ _).trans ((ZMod.val_natCast L m).le.trans (Nat.mod_le m L))

/-- If a half-open periodic interval `[a₀, a₀ + b)` on `ZMod L` contains a point `u₀`
within periodic distance `m < b` of `x₀`, then it contains at least one of the three
points `x₀`, `x₀ + m`, or `x₀ - m`. -/
lemma zmod_interval_hits_three {b m : ℕ} (hmb : m < b) (hbL : b ≤ L)
    (a₀ x₀ u₀ : ZMod L) (hu : (u₀ - a₀).val < b)
    (hdist : Whitney.coordDist x₀ u₀ ≤ m) :
    (x₀ - a₀).val < b ∨
      ((x₀ + (m : ZMod L)) - a₀).val < b ∨
      ((x₀ - (m : ZMod L)) - a₀).val < b := by
  set x : ZMod L := x₀ - a₀
  set u : ZMod L := u₀ - a₀
  have hxu_eq : x₀ - u₀ = x - u := by simp [x, u]
  have hcd : min (x - u).val (L - (x - u).val) ≤ m := by
    simpa only [Whitney.coordDist, hxu_eq] using hdist
  by_cases hxb : x.val < b
  · exact Or.inl hxb
  · have hbx : b ≤ x.val := Nat.le_of_not_lt hxb
    have hxL : x.val < L := ZMod.val_lt x
    have hux : u.val ≤ x.val := hu.le.trans hbx
    have hcast_xu : ((x.val - u.val : ℕ) : ZMod L) = x - u := by
      rw [Nat.cast_sub hux, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hval_xu : (x - u).val = x.val - u.val := by
      rw [← hcast_xu, ZMod.val_natCast_of_lt (by omega)]
    rw [hval_xu] at hcd
    have hcd_or : x.val - u.val ≤ m ∨ L - (x.val - u.val) ≤ m := by omega
    rcases hcd_or with hleft | hright
    · right; right
      have hmx : m ≤ x.val := by omega
      have hsub_eq : (x₀ - (m : ZMod L)) - a₀ = x - (m : ZMod L) := by
        dsimp [x]; ring
      rw [hsub_eq]
      have hcast : ((x.val - m : ℕ) : ZMod L) = x - (m : ZMod L) := by
        rw [Nat.cast_sub hmx, ZMod.natCast_zmod_val]
      rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
      omega
    · right; left
      have hadd_ge : L ≤ x.val + m := by omega
      have hadd_lt : x.val + m - L < b := by omega
      have hadd_eq : (x₀ + (m : ZMod L)) - a₀ = x + (m : ZMod L) := by
        dsimp [x]; ring
      rw [hadd_eq]
      have hcast : ((x.val + m - L : ℕ) : ZMod L) = x + (m : ZMod L) := by
        rw [Nat.cast_sub hadd_ge, Nat.cast_add, ZMod.natCast_zmod_val,
          ZMod.natCast_self, sub_zero]
      rw [← hcast, ZMod.val_natCast_of_lt (hadd_lt.trans_le hbL)]
      exact hadd_lt

/-- If `coordDist x₀ z₀ = r` with `1 ≤ r`, then `z₀ = x₀ + r` or `z₀ = x₀ - r`. -/
lemma eq_add_or_sub_of_coordDist_eq {r : ℕ} (hr : 1 ≤ r)
    {x₀ z₀ : ZMod L} (h : Whitney.coordDist x₀ z₀ = r) :
    z₀ = x₀ + (r : ZMod L) ∨ z₀ = x₀ - (r : ZMod L) := by
  unfold Whitney.coordDist at h
  set v : ZMod L := x₀ - z₀
  have hvL : v.val < L := ZMod.val_lt v
  by_cases hle : v.val ≤ L - v.val
  · rw [Nat.min_eq_left hle] at h
    right
    have hv : v = (r : ZMod L) := by
      rw [← h, ZMod.natCast_zmod_val]
    dsimp [v] at hv
    linear_combination -hv
  · rw [Nat.min_eq_right (Nat.le_of_not_le hle)] at h
    left
    have hv_val : v.val = L - r := by omega
    have hsum : v + (r : ZMod L) = 0 := by
      have h1 : v = ((L - r : ℕ) : ZMod L) := by
        rw [← hv_val, ZMod.natCast_zmod_val]
      rw [h1, ← Nat.cast_add, show L - r + r = L by omega, ZMod.natCast_self]
    dsimp [v] at hsum
    linear_combination -hsum

end OneDim

/-! ### Five-choice witness bonds for the distance-`r` event -/

section WitnessBonds
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Outer endpoint in coordinate `j` (lying inside the witnessing thick box of `I`). -/
def choiceOuter (x₀ : ZMod L) (r : ℕ) : Fin 5 → ZMod L
  | 0 => x₀
  | 1 => x₀ + ((r - 1 : ℕ) : ZMod L)
  | 2 => x₀ - ((r - 1 : ℕ) : ZMod L)
  | 3 => x₀ + (r : ZMod L)
  | 4 => x₀ - (r : ZMod L)

/-- Inner endpoint in coordinate `j` (lying within distance `r - 1` of `x₀`, hence outside `I`). -/
def choiceInner (x₀ : ZMod L) (r : ℕ) : Fin 5 → ZMod L
  | 0 => x₀
  | 1 => x₀ + ((r - 1 : ℕ) : ZMod L)
  | 2 => x₀ - ((r - 1 : ℕ) : ZMod L)
  | 3 => x₀ + ((r - 1 : ℕ) : ZMod L)
  | 4 => x₀ - ((r - 1 : ℕ) : ZMod L)

lemma coordDist_choiceInner_le (x₀ : ZMod L) (r : ℕ) (t : Fin 5) :
    Whitney.coordDist x₀ (choiceInner x₀ r t) ≤ r - 1 := by
  fin_cases t
  · simp [choiceInner, Whitney.coordDist_self]
  · exact coordDist_add_nat_le x₀ (r - 1)
  · exact coordDist_sub_nat_le x₀ (r - 1)
  · exact coordDist_add_nat_le x₀ (r - 1)
  · exact coordDist_sub_nat_le x₀ (r - 1)

/-- Coordinatewise interpolation from `choiceOuter` (`k = 0`) to `choiceInner` (`k = d.toNat`). -/
def interpPt (x : Sites d L) (r : ℕ) (c : Fin d.toNat → Fin 5) (k : ℕ) : Sites d L :=
  fun j => if j.val < k then choiceInner (x j) r (c j) else choiceOuter (x j) r (c j)

/-- Canonical base site of the unit bond `(y, y + e_j)` tested at `(c, j)`. -/
def witnessSite (x : Sites d L) (r : ℕ) (c : Fin d.toNat → Fin 5) (j : Fin d.toNat) :
    Sites d L :=
  if c j = 3 then interpPt x r c (j.val + 1) else interpPt x r c j.val

private lemma exists_flip_step {P : ℕ → Prop} :
    ∀ k : ℕ, P 0 → ¬ P k → ∃ m < k, ¬ (P m ↔ P (m + 1))
  | 0, h0, hk => (hk h0).elim
  | k + 1, h0, hk1 => by
      by_cases hk : P k
      · exact ⟨k, Nat.lt_succ_self k, fun hiff => hk1 (hiff.mp hk)⟩
      · obtain ⟨m, hm, hflip⟩ := exists_flip_step k h0 hk
        exact ⟨m, Nat.lt_succ_of_lt hm, hflip⟩

omit [NeZero L] in
private lemma witnessSite_crosses_of_interp_flip {I : Region d L}
    {x : Sites d L} {r : ℕ} (hr : 1 ≤ r) {c : Fin d.toNat → Fin 5} {j : Fin d.toNat}
    (hflip : ¬ (interpPt x r c j.val ∈ I ↔ interpPt x r c (j.val + 1) ∈ I)) :
    ¬ (witnessSite x r c j ∈ I ↔ witnessSite x r c j + Pi.single j 1 ∈ I) := by
  have hr_cast : ((r : ℕ) : ZMod L) = ((r - 1 : ℕ) : ZMod L) + 1 := by
    have hr1 : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hr1]
    push_cast
    rfl
  generalize hcj : c j = t
  fin_cases t
  · exfalso
    apply hflip
    have heq : interpPt x r c j.val = interpPt x r c (j.val + 1) := by
      funext i
      by_cases hij : i = j
      · subst hij; simp [interpPt, hcj, choiceOuter, choiceInner]
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have hiff_lt : (i.val < j.val) ↔ (i.val < j.val + 1) := by omega
        simp [interpPt, hiff_lt]
    rw [heq]
  · exfalso
    apply hflip
    have heq : interpPt x r c j.val = interpPt x r c (j.val + 1) := by
      funext i
      by_cases hij : i = j
      · subst hij; simp [interpPt, hcj, choiceOuter, choiceInner]
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have hiff_lt : (i.val < j.val) ↔ (i.val < j.val + 1) := by omega
        simp [interpPt, hiff_lt]
    rw [heq]
  · exfalso
    apply hflip
    have heq : interpPt x r c j.val = interpPt x r c (j.val + 1) := by
      funext i
      by_cases hij : i = j
      · subst hij; simp [interpPt, hcj, choiceOuter, choiceInner]
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have hiff_lt : (i.val < j.val) ↔ (i.val < j.val + 1) := by omega
        simp [interpPt, hiff_lt]
    rw [heq]
  · have hw : witnessSite x r c j = interpPt x r c (j.val + 1) := by
      simp [witnessSite, hcj]
    have hw1 : witnessSite x r c j + Pi.single j 1 = interpPt x r c j.val := by
      rw [hw]
      funext i
      by_cases hij : i = j
      · subst hij
        simp [interpPt, hcj, choiceOuter, choiceInner, hr_cast, add_assoc]
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have hiff_lt : (i.val < j.val + 1) ↔ (i.val < j.val) := by omega
        simp [interpPt, Pi.single_eq_of_ne hij, hiff_lt]
    rw [hw1, hw]
    exact fun h => hflip h.symm
  · have hw : witnessSite x r c j = interpPt x r c j.val := by
      simp [witnessSite, hcj]
    have hw1 : witnessSite x r c j + Pi.single j 1 = interpPt x r c (j.val + 1) := by
      rw [hw]
      funext i
      by_cases hij : i = j
      · subst hij
        simp only [interpPt, lt_self_iff_false, ↓reduceIte, lt_add_iff_pos_right, zero_lt_one,
          Pi.add_apply, Pi.single_eq_same, hcj, choiceOuter, choiceInner, hr_cast]
        ring
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have hiff_lt : (i.val < j.val) ↔ (i.val < j.val + 1) := by omega
        simp [interpPt, Pi.single_eq_of_ne hij, hiff_lt]
    rwa [hw1, hw]

/-- Deterministic thick-box witness lemma: if `ThickBoxes d q I` holds and
`torusDist I x = r` with `1 ≤ r` and `4 * r ≤ q`, then at least one of the
`d * 5^d` fixed bonds `(witnessSite x r c j, witnessSite x r c j + e_j)` crosses `∂I`. -/
theorem exists_witness_bond_of_torusDist_eq {q r : ℕ} {I : Region d L}
    (hthick : ThickBoxes d q I) (hr1 : 1 ≤ r) (hrq : 4 * r ≤ q)
    (x : Sites d L) (hdist : Whitney.torusDist I x = r) :
    ∃ (c : Fin d.toNat → Fin 5) (j : Fin d.toNat),
      ¬ (witnessSite x r c j ∈ I ↔ witnessSite x r c j + Pi.single j 1 ∈ I) := by
  have hI : I.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    subst hempty
    simp [Whitney.torusDist] at hdist
    omega
  obtain ⟨z, hzI, hxz⟩ := Whitney.exists_mem_torusDist hI x
  have hxz_eq : torusMaxDist x z = r := hxz.symm.trans hdist
  obtain ⟨a, b, hqb, hbL, hzcube, hcubeI⟩ := hthick z hzI
  have hrb : r ≤ b := by omega
  have hex_c : ∀ j : Fin d.toNat, ∃ t : Fin 5, (choiceOuter (x j) r t - a j).val < b := by
    intro j
    have hcj_le : Whitney.coordDist (x j) (z j) ≤ r :=
      hxz_eq ▸ Whitney.coordDist_le_torusMaxDist x z j
    have hzj : (z j - a j).val < b := (Finset.mem_filter.mp hzcube).2 j
    rcases Nat.eq_or_lt_of_le hcj_le with hcj_eq | hcj_lt
    · rcases eq_add_or_sub_of_coordDist_eq hr1 hcj_eq with hadd | hsub
      · exact ⟨3, by simpa [choiceOuter, ← hadd] using hzj⟩
      · exact ⟨4, by simpa [choiceOuter, ← hsub] using hzj⟩
    · have hcj_m : Whitney.coordDist (x j) (z j) ≤ r - 1 := by omega
      have hm_lt : r - 1 < b := by omega
      rcases zmod_interval_hits_three hm_lt hbL (a j) (x j) (z j) hzj hcj_m with
        h0 | h1 | h2
      · exact ⟨0, by simpa [choiceOuter] using h0⟩
      · exact ⟨1, by simpa [choiceOuter] using h1⟩
      · exact ⟨2, by simpa [choiceOuter] using h2⟩
  choose c hc using hex_c
  have h0_in : interpPt x r c 0 ∈ I := by
    apply hcubeI
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
    simpa [interpPt] using hc j
  have hd_notin : interpPt x r c d.toNat ∉ I := by
    intro hmem
    have hle : Whitney.torusDist I x ≤ torusMaxDist x (interpPt x r c d.toNat) :=
      Whitney.torusDist_le_of_mem hmem
    have hhi : torusMaxDist x (interpPt x r c d.toNat) ≤ r - 1 := by
      rw [Whitney.torusMaxDist_eq_sup_coordDist]
      refine Finset.sup_le fun j _ => ?_
      simpa [interpPt, j.isLt] using coordDist_choiceInner_le (x j) r (c j)
    omega
  obtain ⟨m, hm, hflip⟩ :=
    exists_flip_step (P := fun k => interpPt x r c k ∈ I) d.toNat h0_in hd_notin
  exact ⟨c, ⟨m, hm⟩, witnessSite_crosses_of_interp_flip hr1 hflip⟩

/-! ### Probability estimate for a given distance for arbitrary `SurfaceLaw` support -/

/-- Probability bound for a fixed site `x` to have periodic distance `r` (`1 ≤ r`, `4 * r ≤ q`)
from `I` under any law `π` whose support satisfies `ThickBoxes d q` and whose bond-crossing
probabilities are at most `A / q`. -/
theorem prob_torusDist_eq_le_of_thick {A : ℝ} {q r : ℕ} {π : Law (Region d L)}
    (hthick : ∀ I, 0 < π.weight I → ThickBoxes d q I)
    (hbond : ∀ y : Sites d L, ∀ j : Fin d.toNat,
      π.mean (fun I => if y ∈ I ↔ y + Pi.single j 1 ∈ I then (0 : ℝ) else 1) ≤ A / q)
    (hr1 : 1 ≤ r) (hrq : 4 * r ≤ q) (x : Sites d L) :
    π.mean (fun I => if Whitney.torusDist I x = r then (1 : ℝ) else 0) ≤
      distProbConst d * A / q := by
  have hpt : ∀ I, 0 < π.weight I →
      (if Whitney.torusDist I x = r then (1 : ℝ) else 0) ≤
        ∑ c : Fin d.toNat → Fin 5, ∑ j : Fin d.toNat,
          (if witnessSite x r c j ∈ I ↔ witnessSite x r c j + Pi.single j 1 ∈ I
            then (0 : ℝ) else 1) := by
    intro I hIpos
    let fBond (c : Fin d.toNat → Fin 5) (j : Fin d.toNat) : ℝ :=
      if witnessSite x r c j ∈ I ↔ witnessSite x r c j + Pi.single j 1 ∈ I then 0 else 1
    have hfBond_nn : ∀ c j, 0 ≤ fBond c j := fun c j => by
      dsimp only [fBond]; split_ifs <;> norm_num
    by_cases hdist : Whitney.torusDist I x = r
    · simp only [hdist, ↓reduceIte]
      obtain ⟨c₀, j₀, hcross⟩ :=
        exists_witness_bond_of_torusDist_eq (hthick I hIpos) hr1 hrq x hdist
      have hterm : (1 : ℝ) ≤ fBond c₀ j₀ := by
        dsimp only [fBond]; simp only [hcross, ↓reduceIte]; norm_num
      refine hterm.trans ?_
      have h1 : fBond c₀ j₀ ≤ ∑ j : Fin d.toNat, fBond c₀ j :=
        Finset.single_le_sum (f := fBond c₀) (fun j _ => hfBond_nn c₀ j) (Finset.mem_univ j₀)
      exact h1.trans (Finset.single_le_sum (f := fun c => ∑ j : Fin d.toNat, fBond c j)
        (fun c _ => Finset.sum_nonneg fun j _ => hfBond_nn c j)
        (Finset.mem_univ c₀))
    · simp only [hdist, ↓reduceIte]
      exact Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun j _ => hfBond_nn c j
  calc
    π.mean (fun I => if Whitney.torusDist I x = r then (1 : ℝ) else 0)
      ≤ π.mean (fun I => ∑ c : Fin d.toNat → Fin 5, ∑ j : Fin d.toNat,
          (if witnessSite x r c j ∈ I ↔ witnessSite x r c j + Pi.single j 1 ∈ I
            then (0 : ℝ) else 1)) :=
        π.mean_le hpt
    _ = ∑ c : Fin d.toNat → Fin 5, ∑ j : Fin d.toNat,
          π.mean (fun I => if witnessSite x r c j ∈ I ↔
            witnessSite x r c j + Pi.single j 1 ∈ I then (0 : ℝ) else 1) := by
        rw [π.mean_sum]
        exact Finset.sum_congr rfl fun c _ => π.mean_sum _ _
    _ ≤ ∑ _c : Fin d.toNat → Fin 5, ∑ _j : Fin d.toNat, (A / (q : ℝ)) :=
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun j _ => hbond _ j
    _ = distProbConst d * A / q := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, distProbConst]
        push_cast
        ring

/-- Under `SurfaceLaw d R w A q O π`, for every site `x` and integer distance `r`
with `1 ≤ r` and `4 * r ≤ q`, `ℙ(torusDist I x = r) ≤ distProbConst d * A / q`. -/
theorem prob_torusDist_eq_le {R w A : ℝ} {q r : ℕ} {O : Region d L}
    {π : Law (Region d L)} (hLaw : SurfaceLaw d R w A q O π)
    (hr1 : 1 ≤ r) (hrq : 4 * r ≤ q) (x : Sites d L) :
    π.mean (fun I => if Whitney.torusDist I x = r then (1 : ℝ) else 0) ≤
      distProbConst d * A / q :=
  prob_torusDist_eq_le_of_thick (fun I hI => (hLaw.1 I hI).1) hLaw.2 hr1 hrq x

/-- Symmetric interior distance estimate: under `SurfaceLaw d R w A q O π`, for `1 ≤ r`
and `4 * r ≤ q`, `ℙ(torusDist Iᶜ x = r) ≤ distProbConst d * A / q`. -/
theorem prob_torusDist_compl_eq_le {R w A : ℝ} {q r : ℕ} {O : Region d L}
    {π : Law (Region d L)} (hLaw : SurfaceLaw d R w A q O π)
    (hr1 : 1 ≤ r) (hrq : 4 * r ≤ q) (x : Sites d L) :
    π.mean (fun I => if Whitney.torusDist Iᶜ x = r then (1 : ℝ) else 0) ≤
      distProbConst d * A / q := by
  have hbond_compl : ∀ y : Sites d L, ∀ j : Fin d.toNat,
      π.mean (fun I => if y ∈ Iᶜ ↔ y + Pi.single j 1 ∈ Iᶜ then (0 : ℝ) else 1) ≤ A / q := by
    intro y j
    have hcongr : (fun I : Region d L =>
        if y ∈ Iᶜ ↔ y + Pi.single j 1 ∈ Iᶜ then (0 : ℝ) else 1) =
        (fun I : Region d L => if y ∈ I ↔ y + Pi.single j 1 ∈ I then (0 : ℝ) else 1) := by
      funext I
      have hiff : (y ∈ Iᶜ ↔ y + Pi.single j 1 ∈ Iᶜ) ↔ (y ∈ I ↔ y + Pi.single j 1 ∈ I) := by
        simp only [Finset.mem_compl]
        tauto
      simp only [hiff]
    rw [hcongr]
    exact hLaw.2 y j
  -- Apply the same pointwise witness-bond argument to `Iᶜ`
  have hpt : ∀ I, 0 < π.weight I →
      (if Whitney.torusDist Iᶜ x = r then (1 : ℝ) else 0) ≤
        ∑ c : Fin d.toNat → Fin 5, ∑ j : Fin d.toNat,
          (if witnessSite x r c j ∈ Iᶜ ↔ witnessSite x r c j + Pi.single j 1 ∈ Iᶜ
            then (0 : ℝ) else 1) := by
    intro I hIpos
    let fBond (c : Fin d.toNat → Fin 5) (j : Fin d.toNat) : ℝ :=
      if witnessSite x r c j ∈ Iᶜ ↔ witnessSite x r c j + Pi.single j 1 ∈ Iᶜ then 0 else 1
    have hfBond_nn : ∀ c j, 0 ≤ fBond c j := fun c j => by
      dsimp only [fBond]; split_ifs <;> norm_num
    by_cases hdist : Whitney.torusDist Iᶜ x = r
    · simp only [hdist, ↓reduceIte]
      obtain ⟨c₀, j₀, hcross⟩ :=
        exists_witness_bond_of_torusDist_eq (hLaw.1 I hIpos).2.1 hr1 hrq x hdist
      have hterm : (1 : ℝ) ≤ fBond c₀ j₀ := by
        dsimp only [fBond]; simp only [hcross, ↓reduceIte]; norm_num
      refine hterm.trans ?_
      have h1 : fBond c₀ j₀ ≤ ∑ j : Fin d.toNat, fBond c₀ j :=
        Finset.single_le_sum (f := fBond c₀) (fun j _ => hfBond_nn c₀ j) (Finset.mem_univ j₀)
      exact h1.trans (Finset.single_le_sum (f := fun c => ∑ j : Fin d.toNat, fBond c j)
        (fun c _ => Finset.sum_nonneg fun j _ => hfBond_nn c j)
        (Finset.mem_univ c₀))
    · simp only [hdist, ↓reduceIte]
      exact Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun j _ => hfBond_nn c j
  calc
    π.mean (fun I => if Whitney.torusDist Iᶜ x = r then (1 : ℝ) else 0)
      ≤ π.mean (fun I => ∑ c : Fin d.toNat → Fin 5, ∑ j : Fin d.toNat,
          (if witnessSite x r c j ∈ Iᶜ ↔ witnessSite x r c j + Pi.single j 1 ∈ Iᶜ
            then (0 : ℝ) else 1)) :=
        π.mean_le hpt
    _ = ∑ c : Fin d.toNat → Fin 5, ∑ j : Fin d.toNat,
          π.mean (fun I => if witnessSite x r c j ∈ Iᶜ ↔
            witnessSite x r c j + Pi.single j 1 ∈ Iᶜ then (0 : ℝ) else 1) := by
        rw [π.mean_sum]
        exact Finset.sum_congr rfl fun c _ => π.mean_sum _ _
    _ ≤ ∑ _c : Fin d.toNat → Fin 5, ∑ _j : Fin d.toNat, (A / (q : ℝ)) :=
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun j _ => hbond_compl _ j
    _ = distProbConst d * A / q := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, distProbConst]
        push_cast
        ring

end WitnessBonds

/-! ### Correspondences between `thicken`, `rim`, and `Whitney.torusDist` -/

section StripGeometry
variable {d : Dim} {L : ℕ} [NeZero L]

lemma surfaceLaw_A_nonneg {R w A : ℝ} {q : ℕ} {O : Region d L} {π : Law (Region d L)}
    (hLaw : SurfaceLaw d R w A q O π) : 0 ≤ A := by
  have hex : ∃ I : Region d L, 0 < π.weight I := by
    by_contra hall
    push Not at hall
    have h0 : ∑ I : Region d L, π.weight I = 0 :=
      Finset.sum_eq_zero fun I _ => le_antisymm (hall I) (π.nonnegative I)
    linarith [π.total]
  obtain ⟨I, hI⟩ := hex
  have hcard := (hLaw.1 I hI).2.2.1 0 ⟨0, Whitney.dim_toNat_pos d⟩
  exact (Nat.cast_nonneg _).trans hcard

lemma mem_thicken_self {r : ℝ} (hr : 0 ≤ r) {Y : Region d L} {x : Sites d L} (hx : x ∈ Y) :
    x ∈ thicken d r Y := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, x, hx, ?_⟩
  simpa [Whitney.torusMaxDist_self] using hr

lemma thicken_mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) (Y : Region d L) :
    thicken d r₁ Y ⊆ thicken d r₂ Y := by
  intro x hx
  rcases (Finset.mem_filter.mp hx).2 with ⟨y, hy, hxy⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, y, hy, hxy.trans h⟩

lemma thicken_thicken_subset (r₁ r₂ : ℝ) (Y : Region d L) :
    thicken d r₁ (thicken d r₂ Y) ⊆ thicken d (r₁ + r₂) Y := by
  intro x hx
  rcases (Finset.mem_filter.mp hx).2 with ⟨y, hy, hxy⟩
  rcases (Finset.mem_filter.mp hy).2 with ⟨z, hz, hyz⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, z, hz, ?_⟩
  have htri : (torusMaxDist x z : ℝ) ≤ (torusMaxDist x y : ℝ) + (torusMaxDist y z : ℝ) := by
    exact_mod_cast Whitney.torusMaxDist_triangle x y z
  linarith

/-- Unconditional equivalence (valid also when `I = ∅`) characterizing the exterior strip
`Iᶜ ∩ thicken d r I` in terms of `1 ≤ torusDist I x ≤ ⌊r⌋₊` for `0 ≤ r`. -/
lemma mem_compl_inter_thicken_iff {r : ℝ} (hr : 0 ≤ r) (I : Region d L) (x : Sites d L) :
    x ∈ Iᶜ ∩ thicken d r I ↔
      1 ≤ Whitney.torusDist I x ∧ Whitney.torusDist I x ≤ ⌊r⌋₊ := by
  constructor
  · intro hx
    rcases Finset.mem_inter.mp hx with ⟨hxE, hxT⟩
    rcases (Finset.mem_filter.mp hxT).2 with ⟨z, hzI, hxz⟩
    have hI : I.Nonempty := ⟨z, hzI⟩
    have hx_not : x ∉ I := Finset.mem_compl.mp hxE
    refine ⟨Whitney.torusDist_pos_of_notMem hI hx_not, ?_⟩
    rw [Nat.le_floor_iff hr]
    exact ((Nat.cast_le.mpr (Whitney.torusDist_le_of_mem hzI)).trans hxz)
  · rintro ⟨hlo, hhi⟩
    have hI : I.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      simp [Whitney.torusDist] at hlo
    have hx_not : x ∉ I := fun hxI => by
      have h0 := Whitney.torusDist_eq_zero_of_mem hxI
      omega
    obtain ⟨z, hzI, hdist⟩ := Whitney.exists_mem_torusDist hI x
    refine Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hx_not, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, z, hzI, ?_⟩
    rw [← hdist]
    exact (Nat.cast_le.mpr hhi).trans (Nat.floor_le hr)

/-- Any site in the two-sided `r`-neighborhood of `rim d I ∪ rim d Iᶜ` has positive
integer distance at most `⌊r⌋₊ + 1` either to `I` (when in `Iᶜ`) or to `Iᶜ` (when in `I`). -/
lemma mem_thicken_rim_imp_torusDist {r : ℝ} (hr : 0 ≤ r) (I : Region d L)
    {x : Sites d L} (hx : x ∈ thicken d r (rim d I ∪ rim d Iᶜ)) :
    (1 ≤ Whitney.torusDist I x ∧ Whitney.torusDist I x ≤ ⌊r⌋₊ + 1) ∨
      (1 ≤ Whitney.torusDist Iᶜ x ∧ Whitney.torusDist Iᶜ x ≤ ⌊r⌋₊ + 1) := by
  rcases (Finset.mem_filter.mp hx).2 with ⟨u, hu, hxu⟩
  have hxu_nat : torusMaxDist x u ≤ ⌊r⌋₊ := (Nat.le_floor_iff hr).mpr hxu
  rcases Finset.mem_union.mp hu with huI | huE
  · rcases Finset.mem_image.mp huI with ⟨⟨y₁, y₂⟩, hb, rfl⟩
    change torusMaxDist x y₁ ≤ ⌊r⌋₊ at hxu_nat
    rcases Finset.mem_filter.mp hb with ⟨hprod, hadj⟩
    rcases Finset.mem_product.mp hprod with ⟨hy₁I, hy₂E⟩
    change y₁ ∈ I at hy₁I
    change y₂ ∈ Iᶜ at hy₂E
    have hadj_dist : torusMaxDist y₁ y₂ = 1 := Whitney.torusMaxDist_of_adj hadj
    by_cases hxI : x ∈ I
    · right
      have hIc : Iᶜ.Nonempty := ⟨y₂, hy₂E⟩
      have hx_not_Ic : x ∉ Iᶜ := by simp [hxI]
      refine ⟨Whitney.torusDist_pos_of_notMem hIc hx_not_Ic, ?_⟩
      calc
        Whitney.torusDist Iᶜ x ≤ torusMaxDist x y₂ := Whitney.torusDist_le_of_mem hy₂E
        _ ≤ torusMaxDist x y₁ + torusMaxDist y₁ y₂ := Whitney.torusMaxDist_triangle x y₁ y₂
        _ ≤ ⌊r⌋₊ + 1 := by omega
    · left
      have hIn : I.Nonempty := ⟨y₁, hy₁I⟩
      refine ⟨Whitney.torusDist_pos_of_notMem hIn hxI, ?_⟩
      exact (Whitney.torusDist_le_of_mem hy₁I).trans (by omega)
  · rcases Finset.mem_image.mp huE with ⟨⟨y₁, y₂⟩, hb, rfl⟩
    change torusMaxDist x y₁ ≤ ⌊r⌋₊ at hxu_nat
    rcases Finset.mem_filter.mp hb with ⟨hprod, hadj⟩
    rcases Finset.mem_product.mp hprod with ⟨hy₁E, hy₂I⟩
    change y₁ ∈ Iᶜ at hy₁E
    have hy₂I' : y₂ ∈ I := by simpa using hy₂I
    have hadj_dist : torusMaxDist y₁ y₂ = 1 := Whitney.torusMaxDist_of_adj hadj
    by_cases hxI : x ∈ I
    · right
      have hIc : Iᶜ.Nonempty := ⟨y₁, hy₁E⟩
      have hx_not_Ic : x ∉ Iᶜ := by simp [hxI]
      refine ⟨Whitney.torusDist_pos_of_notMem hIc hx_not_Ic, ?_⟩
      exact (Whitney.torusDist_le_of_mem hy₁E).trans (by omega)
    · left
      have hIn : I.Nonempty := ⟨y₂, hy₂I'⟩
      refine ⟨Whitney.torusDist_pos_of_notMem hIn hxI, ?_⟩
      calc
        Whitney.torusDist I x ≤ torusMaxDist x y₂ := Whitney.torusDist_le_of_mem hy₂I'
        _ ≤ torusMaxDist x y₁ + torusMaxDist y₁ y₂ := Whitney.torusMaxDist_triangle x y₁ y₂
        _ ≤ ⌊r⌋₊ + 1 := by omega

/-- Geodesic path step on `ZMod L`: moving one step toward `b` strictly decreases `coordDist`. -/
private lemma exists_adj_step_toward {a b : ZMod L} (hne : a ≠ b) :
    ∃ a' : ZMod L, (a' = a + 1 ∨ a' = a - 1) ∧
      Whitney.coordDist a' b + 1 = Whitney.coordDist a b := by
  have hpos : 0 < Whitney.coordDist a b :=
    Nat.pos_of_ne_zero fun h0 => hne (Whitney.coordDist_eq_zero.mp h0)
  set r := Whitney.coordDist a b
  rcases eq_add_or_sub_of_coordDist_eq hpos (rfl : Whitney.coordDist a b = r) with hadd | hsub
  · refine ⟨a + 1, Or.inl rfl, ?_⟩
    have hL2 : 2 ≤ L := by
      by_contra hlt
      have h1 : L = 1 := by have := NeZero.pos L; omega
      subst h1
      exact hne (Subsingleton.elim a b)
    have hle : Whitney.coordDist (a + 1) b ≤ r - 1 := by
      have hb : b = (a + 1) + ((r - 1 : ℕ) : ZMod L) := by
        rw [hadd]
        have hr1 : ((r : ℕ) : ZMod L) = ((r - 1 : ℕ) : ZMod L) + 1 := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega]
          push_cast; rfl
        rw [hr1]; ring
      rw [hb]
      exact coordDist_add_nat_le (a + 1) (r - 1)
    have hge : r ≤ Whitney.coordDist (a + 1) b + 1 := by
      have htri := Whitney.coordDist_triangle a (a + 1) b
      have hstep : Whitney.coordDist a (a + 1) ≤ 1 := by
        simpa using coordDist_add_nat_le a 1
      omega
    omega
  · refine ⟨a - 1, Or.inr rfl, ?_⟩
    have hle : Whitney.coordDist (a - 1) b ≤ r - 1 := by
      have hb : b = (a - 1) - ((r - 1 : ℕ) : ZMod L) := by
        rw [hsub]
        have hr1 : ((r : ℕ) : ZMod L) = ((r - 1 : ℕ) : ZMod L) + 1 := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega]
          push_cast; rfl
        rw [hr1]; ring
      rw [hb]
      exact coordDist_sub_nat_le (a - 1) (r - 1)
    have hge : r ≤ Whitney.coordDist (a - 1) b + 1 := by
      have htri := Whitney.coordDist_triangle a (a - 1) b
      have hstep : Whitney.coordDist a (a - 1) ≤ 1 := by
        simpa using coordDist_sub_nat_le a 1
      omega
    omega

/-- Any site in `thicken d r I ∩ thicken d r Iᶜ` lies within `r` of `rim d I ∪ rim d Iᶜ`. -/
theorem thicken_inter_thicken_compl_subset_rim {r : ℝ} (I : Region d L) :
    thicken d r I ∩ thicken d r Iᶜ ⊆ thicken d r (rim d I ∪ rim d Iᶜ) := by
  -- Induction on total `ℓ¹` periodic distance `∑ j, coordDist (w j) (y j)` from `w` to `y`
  have hwalk : ∀ (n : ℕ) (x w y : Sites d L),
      (∑ j : Fin d.toNat, Whitney.coordDist (w j) (y j)) = n →
      (∀ j : Fin d.toNat,
        Whitney.coordDist (x j) (w j) + Whitney.coordDist (w j) (y j) =
          Whitney.coordDist (x j) (y j)) →
      ¬ (w ∈ I ↔ y ∈ I) →
      ∃ u ∈ rim d I ∪ rim d Iᶜ, torusMaxDist x u ≤ torusMaxDist x y := by
    intro n
    induction n with
    | zero =>
        intro x w y hsum _ hdiff
        have hwy : w = y := by
          funext j
          have hj0 : Whitney.coordDist (w j) (y j) = 0 :=
            Nat.eq_zero_of_le_zero
              ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hsum.le)
          exact Whitney.coordDist_eq_zero.mp hj0
        subst hwy
        exact (hdiff Iff.rfl).elim
    | succ n ih =>
        intro x w y hsum hgeod hdiff
        have hex_j : ∃ j : Fin d.toNat, w j ≠ y j := by
          by_contra hall
          push Not at hall
          have h0 : ∑ j : Fin d.toNat, Whitney.coordDist (w j) (y j) = 0 :=
            Finset.sum_eq_zero fun j _ => by rw [hall j, Whitney.coordDist_self]
          omega
        obtain ⟨j, hjne⟩ := hex_j
        obtain ⟨wj', hstep, hdec⟩ := exists_adj_step_toward hjne
        let w' : Sites d L := Function.update w j wj'
        have hadj : (torusGraph d.toNat L).Adj w w' := by
          have hwne : w ≠ w' := by
            intro heq
            have h1 : w j = w' j := congrFun heq j
            simp only [w', Function.update_self] at h1
            rw [← h1] at hdec
            omega
          refine ⟨hwne, j, ?_⟩
          rcases hstep with hplus | hminus
          · left
            funext i
            by_cases hij : i = j
            · subst hij; simp [w', hplus]
            · simp [w', Function.update_of_ne hij, Pi.single_eq_of_ne hij]
          · right
            funext i
            by_cases hij : i = j
            · subst hij; simp [w', hminus]
            · simp [w', Function.update_of_ne hij, Pi.single_eq_of_ne hij]
        have hxw_le : torusMaxDist x w ≤ torusMaxDist x y := by
          rw [Whitney.torusMaxDist_eq_sup_coordDist]
          refine Finset.sup_le fun i _ => ?_
          have hi := hgeod i
          exact ( by omega : Whitney.coordDist (x i) (w i) ≤ Whitney.coordDist (x i) (y i) ).trans
            (Whitney.coordDist_le_torusMaxDist x y i)
        by_cases hww' : ¬ (w ∈ I ↔ w' ∈ I)
        · refine ⟨w, ?_, hxw_le⟩
          by_cases hwI : w ∈ I
          · have hw'E : w' ∈ Iᶜ := Finset.mem_compl.mpr fun hw'I => hww' ⟨fun _ => hw'I, fun _ => hwI⟩
            apply Finset.mem_union_left
            exact Finset.mem_image.mpr ⟨(w, w'),
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hwI, hw'E⟩, hadj⟩, rfl⟩
          · have hwE : w ∈ Iᶜ := Finset.mem_compl.mpr hwI
            have hw'I : w' ∈ I := by
              by_contra hw'nI
              exact hww' ⟨fun h => (hwI h).elim, fun h => (hw'nI h).elim⟩
            have hw'nE : w' ∈ Iᶜᶜ := by simp [hw'I]
            apply Finset.mem_union_right
            exact Finset.mem_image.mpr ⟨(w, w'),
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hwE, hw'nE⟩, hadj⟩, rfl⟩
        · push Not at hww'
          have hsum' : (∑ i : Fin d.toNat, Whitney.coordDist (w' i) (y i)) = n := by
            have h1 := Finset.add_sum_erase Finset.univ
              (fun i => Whitney.coordDist (w' i) (y i)) (Finset.mem_univ j)
            have h2 := Finset.add_sum_erase Finset.univ
              (fun i => Whitney.coordDist (w i) (y i)) (Finset.mem_univ j)
            have herase : ∑ i ∈ Finset.univ.erase j, Whitney.coordDist (w' i) (y i) =
                ∑ i ∈ Finset.univ.erase j, Whitney.coordDist (w i) (y i) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              simp [w', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
            have hw'j : w' j = wj' := Function.update_self j wj' w
            rw [hw'j, herase] at h1
            omega
          have hgeod' : ∀ i : Fin d.toNat,
              Whitney.coordDist (x i) (w' i) + Whitney.coordDist (w' i) (y i) =
                Whitney.coordDist (x i) (y i) := by
            intro i
            by_cases hij : i = j
            · subst hij
              simp only [w', Function.update_self]
              have htri1 := Whitney.coordDist_triangle (x i) (w i) wj'
              have hstep1 : Whitney.coordDist (w i) wj' ≤ 1 := by
                rcases hstep with hplus | hminus
                · rw [hplus]; simpa using coordDist_add_nat_le (w i) 1
                · rw [hminus]; simpa using coordDist_sub_nat_le (w i) 1
              have htri2 := Whitney.coordDist_triangle (x i) wj' (y i)
              have hg := hgeod i
              omega
            · simp [w', Function.update_of_ne hij, hgeod i]
          exact ih x w' y hsum' hgeod' (fun h => hdiff (hww'.trans h))
  intro x hx
  rcases Finset.mem_inter.mp hx with ⟨hxI_th, hxE_th⟩
  by_cases hxI : x ∈ I
  · rcases (Finset.mem_filter.mp hxE_th).2 with ⟨y, hyE, hxy⟩
    have hdiff : ¬ (x ∈ I ↔ y ∈ I) := by
      have hy_not : y ∉ I := Finset.mem_compl.mp hyE
      exact fun h => hy_not (h.mp hxI)
    obtain ⟨u, hu, hxu⟩ := hwalk (∑ j, Whitney.coordDist (x j) (y j)) x x y rfl
      (fun j => by simp [Whitney.coordDist_self]) hdiff
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, u, hu,
      (Nat.cast_le.mpr hxu).trans hxy⟩
  · rcases (Finset.mem_filter.mp hxI_th).2 with ⟨y, hyI, hxy⟩
    have hdiff : ¬ (x ∈ I ↔ y ∈ I) := fun h => hxI (h.mpr hyI)
    obtain ⟨u, hu, hxu⟩ := hwalk (∑ j, Whitney.coordDist (x j) (y j)) x x y rfl
      (fun j => by simp [Whitney.coordDist_self]) hdiff
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, u, hu,
      (Nat.cast_le.mpr hxu).trans hxy⟩

end StripGeometry

/-! ### Weighted expectation bounds over distance shells and strips -/

section WeightedSums
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Weighted expectation bound at a single integer distance `r` (`1 ≤ r`, `4 * r ≤ q`)
from `I` for arbitrary nonnegative site weights `φ`. -/
theorem mean_sum_torusDist_eq_le {R w A : ℝ} {q r : ℕ} {O : Region d L}
    {π : Law (Region d L)} (hLaw : SurfaceLaw d R w A q O π)
    (hr1 : 1 ≤ r) (hrq : 4 * r ≤ q) (Z : Region d L)
    (φ : Sites d L → ℝ) (hφ : ∀ x ∈ Z, 0 ≤ φ x) :
    π.mean (fun I => ∑ x ∈ Z, if Whitney.torusDist I x = r then φ x else 0) ≤
      (distProbConst d * A / q) * ∑ x ∈ Z, φ x := by
  rw [π.mean_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  have hrew : (fun I : Region d L => if Whitney.torusDist I x = r then φ x else 0) =
      (fun I : Region d L => φ x * (if Whitney.torusDist I x = r then (1 : ℝ) else 0)) := by
    funext I
    split_ifs <;> ring
  rw [hrew, π.mean_scale, mul_comm (φ x)]
  exact mul_le_mul_of_nonneg_right (prob_torusDist_eq_le hLaw hr1 hrq x) (hφ x hx)

/-- Symmetric single-distance weighted expectation bound for `torusDist Iᶜ`. -/
theorem mean_sum_torusDist_compl_eq_le {R w A : ℝ} {q r : ℕ} {O : Region d L}
    {π : Law (Region d L)} (hLaw : SurfaceLaw d R w A q O π)
    (hr1 : 1 ≤ r) (hrq : 4 * r ≤ q) (Z : Region d L)
    (φ : Sites d L → ℝ) (hφ : ∀ x ∈ Z, 0 ≤ φ x) :
    π.mean (fun I => ∑ x ∈ Z, if Whitney.torusDist Iᶜ x = r then φ x else 0) ≤
      (distProbConst d * A / q) * ∑ x ∈ Z, φ x := by
  rw [π.mean_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  have hrew : (fun I : Region d L => if Whitney.torusDist Iᶜ x = r then φ x else 0) =
      (fun I : Region d L => φ x * (if Whitney.torusDist Iᶜ x = r then (1 : ℝ) else 0)) := by
    funext I
    split_ifs <;> ring
  rw [hrew, π.mean_scale, mul_comm (φ x)]
  exact mul_le_mul_of_nonneg_right (prob_torusDist_compl_eq_le hLaw hr1 hrq x) (hφ x hx)

/-- General distance-and-site weighted expectation bound over `1 ≤ torusDist I x ≤ M`
(`4 * M ≤ q`) for any nonnegative joint profile `Φ : ℕ → Sites d L → ℝ`. -/
theorem mean_weighted_torusDist_le {R w A : ℝ} {q M : ℕ} {O : Region d L}
    {π : Law (Region d L)} (hLaw : SurfaceLaw d R w A q O π)
    (hMq : 4 * M ≤ q) (Z : Region d L)
    (Φ : ℕ → Sites d L → ℝ) (hΦ : ∀ r ∈ Finset.Icc 1 M, ∀ x ∈ Z, 0 ≤ Φ r x) :
    π.mean (fun I => ∑ x ∈ Z,
      if 1 ≤ Whitney.torusDist I x ∧ Whitney.torusDist I x ≤ M then
        Φ (Whitney.torusDist I x) x
      else 0) ≤
      (distProbConst d * A / q) * ∑ r ∈ Finset.Icc 1 M, ∑ x ∈ Z, Φ r x := by
  have hdecomp : ∀ I : Region d L,
      (∑ x ∈ Z,
        if 1 ≤ Whitney.torusDist I x ∧ Whitney.torusDist I x ≤ M then
          Φ (Whitney.torusDist I x) x
        else 0) =
      ∑ r ∈ Finset.Icc 1 M, ∑ x ∈ Z,
        if Whitney.torusDist I x = r then Φ r x else 0 := by
    intro I
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hmem : 1 ≤ Whitney.torusDist I x ∧ Whitney.torusDist I x ≤ M
    · simp only [hmem, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single (Whitney.torusDist I x)]
      · simp
      · intro r _ hne; simp [hne.symm]
      · intro hnot; exact (hnot (Finset.mem_Icc.mpr hmem)).elim
    · simp only [hmem, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun r hr => ?_
      have hne : Whitney.torusDist I x ≠ r := fun heq => hmem (heq ▸ Finset.mem_Icc.mp hr)
      simp [hne]
  have hfun : (fun I : Region d L => ∑ x ∈ Z,
      if 1 ≤ Whitney.torusDist I x ∧ Whitney.torusDist I x ≤ M then
        Φ (Whitney.torusDist I x) x
      else 0) =
      (fun I : Region d L => ∑ r ∈ Finset.Icc 1 M, ∑ x ∈ Z,
        if Whitney.torusDist I x = r then Φ r x else 0) :=
    funext hdecomp
  rw [hfun, π.mean_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  rcases Finset.mem_Icc.mp hr with ⟨hr1, hrM⟩
  exact mean_sum_torusDist_eq_le hLaw hr1 (by omega) Z (Φ r) (hΦ r hr)

/-- Symmetric general distance-and-site weighted expectation bound over
`1 ≤ torusDist Iᶜ x ≤ M` (`4 * M ≤ q`). -/
theorem mean_weighted_torusDist_compl_le {R w A : ℝ} {q M : ℕ} {O : Region d L}
    {π : Law (Region d L)} (hLaw : SurfaceLaw d R w A q O π)
    (hMq : 4 * M ≤ q) (Z : Region d L)
    (Φ : ℕ → Sites d L → ℝ) (hΦ : ∀ r ∈ Finset.Icc 1 M, ∀ x ∈ Z, 0 ≤ Φ r x) :
    π.mean (fun I => ∑ x ∈ Z,
      if 1 ≤ Whitney.torusDist Iᶜ x ∧ Whitney.torusDist Iᶜ x ≤ M then
        Φ (Whitney.torusDist Iᶜ x) x
      else 0) ≤
      (distProbConst d * A / q) * ∑ r ∈ Finset.Icc 1 M, ∑ x ∈ Z, Φ r x := by
  have hdecomp : ∀ I : Region d L,
      (∑ x ∈ Z,
        if 1 ≤ Whitney.torusDist Iᶜ x ∧ Whitney.torusDist Iᶜ x ≤ M then
          Φ (Whitney.torusDist Iᶜ x) x
        else 0) =
      ∑ r ∈ Finset.Icc 1 M, ∑ x ∈ Z,
        if Whitney.torusDist Iᶜ x = r then Φ r x else 0 := by
    intro I
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hmem : 1 ≤ Whitney.torusDist Iᶜ x ∧ Whitney.torusDist Iᶜ x ≤ M
    · simp only [hmem, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single (Whitney.torusDist Iᶜ x)]
      · simp
      · intro r _ hne; simp [hne.symm]
      · intro hnot; exact (hnot (Finset.mem_Icc.mpr hmem)).elim
    · simp only [hmem, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun r hr => ?_
      have hne : Whitney.torusDist Iᶜ x ≠ r := fun heq => hmem (heq ▸ Finset.mem_Icc.mp hr)
      simp [hne]
  have hfun : (fun I : Region d L => ∑ x ∈ Z,
      if 1 ≤ Whitney.torusDist Iᶜ x ∧ Whitney.torusDist Iᶜ x ≤ M then
        Φ (Whitney.torusDist Iᶜ x) x
      else 0) =
      (fun I : Region d L => ∑ r ∈ Finset.Icc 1 M, ∑ x ∈ Z,
        if Whitney.torusDist Iᶜ x = r then Φ r x else 0) :=
    funext hdecomp
  rw [hfun, π.mean_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  rcases Finset.mem_Icc.mp hr with ⟨hr1, hrM⟩
  exact mean_sum_torusDist_compl_eq_le hLaw hr1 (by omega) Z (Φ r) (hΦ r hr)

/-- Weighted expectation bound over the exterior strip `Z ∩ Iᶜ ∩ thicken d r₀ I`
for `0 ≤ r₀` and `4 * ⌊r₀⌋₊ ≤ q`. -/
theorem mean_sum_exteriorStrip_le {R w A r₀ : ℝ} {q : ℕ} {O : Region d L}
    {π : Law (Region d L)} (hLaw : SurfaceLaw d R w A q O π)
    (hr₀ : 0 ≤ r₀) (hrq : 4 * ⌊r₀⌋₊ ≤ q) (Z : Region d L)
    (φ : Sites d L → ℝ) (hφ : ∀ x ∈ Z, 0 ≤ φ x) :
    π.mean (fun I => ∑ x ∈ Z ∩ (Iᶜ ∩ thicken d r₀ I), φ x) ≤
      (distProbConst d * A * r₀ / q) * ∑ x ∈ Z, φ x := by
  have hA : 0 ≤ A := surfaceLaw_A_nonneg hLaw
  have hrew : ∀ I : Region d L,
      ∑ x ∈ Z ∩ (Iᶜ ∩ thicken d r₀ I), φ x =
        ∑ x ∈ Z, if 1 ≤ Whitney.torusDist I x ∧ Whitney.torusDist I x ≤ ⌊r₀⌋₊
          then φ x else 0 := by
    intro I
    have hinter : Z ∩ (Iᶜ ∩ thicken d r₀ I) = Z.filter (· ∈ Iᶜ ∩ thicken d r₀ I) := by
      ext y; simp [Finset.mem_inter, Finset.mem_filter]
    rw [hinter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ => by
      simp only [mem_compl_inter_thicken_iff hr₀ I x]
  have hfun : (fun I => ∑ x ∈ Z ∩ (Iᶜ ∩ thicken d r₀ I), φ x) =
      (fun I => ∑ x ∈ Z, if 1 ≤ Whitney.torusDist I x ∧ Whitney.torusDist I x ≤ ⌊r₀⌋₊
        then φ x else 0) :=
    funext hrew
  rw [hfun]
  refine (mean_weighted_torusDist_le hLaw hrq Z (fun _ => φ) (fun _ _ => hφ)).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hfloor : (⌊r₀⌋₊ : ℝ) ≤ r₀ := Nat.floor_le hr₀
  have hsum_nonneg : 0 ≤ ∑ x ∈ Z, φ x := Finset.sum_nonneg hφ
  have hconst_nonneg : 0 ≤ distProbConst d * A / (q : ℝ) := by
    have := distProbConst_pos d
    positivity
  calc
    (distProbConst d * A / q) * ((⌊r₀⌋₊ : ℝ) * ∑ x ∈ Z, φ x)
      = ((distProbConst d * A / q) * (⌊r₀⌋₊ : ℝ)) * ∑ x ∈ Z, φ x := by ring
    _ ≤ ((distProbConst d * A / q) * r₀) * ∑ x ∈ Z, φ x :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfloor hconst_nonneg) hsum_nonneg
    _ = (distProbConst d * A * r₀ / q) * ∑ x ∈ Z, φ x := by ring

/-- Weighted expectation bound over the two-sided boundary strip
`Z ∩ thicken d r₀ (rim d I ∪ rim d Iᶜ)` for `0 ≤ r₀` and `4 * (⌊r₀⌋₊ + 1) ≤ q`. -/
theorem mean_sum_boundaryStrip_le {R w A r₀ : ℝ} {q : ℕ} {O : Region d L}
    {π : Law (Region d L)} (hLaw : SurfaceLaw d R w A q O π)
    (hr₀ : 0 ≤ r₀) (hrq : 4 * (⌊r₀⌋₊ + 1) ≤ q) (Z : Region d L)
    (φ : Sites d L → ℝ) (hφ : ∀ x ∈ Z, 0 ≤ φ x) :
    π.mean (fun I => ∑ x ∈ Z ∩ thicken d r₀ (rim d I ∪ rim d Iᶜ), φ x) ≤
      (2 * distProbConst d * A * (r₀ + 1) / q) * ∑ x ∈ Z, φ x := by
  have hA : 0 ≤ A := surfaceLaw_A_nonneg hLaw
  set M : ℕ := ⌊r₀⌋₊ + 1
  have hpt : ∀ I : Region d L, 0 < π.weight I →
      ∑ x ∈ Z ∩ thicken d r₀ (rim d I ∪ rim d Iᶜ), φ x ≤
        (∑ x ∈ Z, if 1 ≤ Whitney.torusDist I x ∧ Whitney.torusDist I x ≤ M
          then φ x else 0) +
        (∑ x ∈ Z, if 1 ≤ Whitney.torusDist Iᶜ x ∧ Whitney.torusDist Iᶜ x ≤ M
          then φ x else 0) := by
    intro I _
    have hinter : Z ∩ thicken d r₀ (rim d I ∪ rim d Iᶜ) =
        Z.filter (· ∈ thicken d r₀ (rim d I ∪ rim d Iᶜ)) := by
      ext y; simp [Finset.mem_inter, Finset.mem_filter]
    rw [hinter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hxZ => ?_
    have h0 := hφ x hxZ
    by_cases hxT : x ∈ thicken d r₀ (rim d I ∪ rim d Iᶜ)
    · simp only [hxT, ↓reduceIte]
      rcases mem_thicken_rim_imp_torusDist hr₀ I hxT with h1 | h2
      · have h1M : 1 ≤ Whitney.torusDist I x ∧ Whitney.torusDist I x ≤ M := h1
        simp only [h1M, and_self, ↓reduceIte]
        split_ifs <;> linarith
      · have h2M : 1 ≤ Whitney.torusDist Iᶜ x ∧ Whitney.torusDist Iᶜ x ≤ M := h2
        simp only [h2M, and_self, ↓reduceIte]
        split_ifs <;> linarith
    · simp only [hxT, ↓reduceIte]
      split_ifs <;> linarith
  calc
    π.mean (fun I => ∑ x ∈ Z ∩ thicken d r₀ (rim d I ∪ rim d Iᶜ), φ x)
      ≤ π.mean (fun I =>
          (∑ x ∈ Z, if 1 ≤ Whitney.torusDist I x ∧ Whitney.torusDist I x ≤ M
            then φ x else 0) +
          (∑ x ∈ Z, if 1 ≤ Whitney.torusDist Iᶜ x ∧ Whitney.torusDist Iᶜ x ≤ M
            then φ x else 0)) :=
        π.mean_le hpt
    _ = π.mean (fun I => ∑ x ∈ Z,
          if 1 ≤ Whitney.torusDist I x ∧ Whitney.torusDist I x ≤ M then φ x else 0) +
        π.mean (fun I => ∑ x ∈ Z,
          if 1 ≤ Whitney.torusDist Iᶜ x ∧ Whitney.torusDist Iᶜ x ≤ M then φ x else 0) :=
        π.mean_add _ _
    _ ≤ (distProbConst d * A / q) * (∑ _r ∈ Finset.Icc 1 M, ∑ x ∈ Z, φ x) +
        (distProbConst d * A / q) * (∑ _r ∈ Finset.Icc 1 M, ∑ x ∈ Z, φ x) :=
        add_le_add
          (mean_weighted_torusDist_le hLaw hrq Z (fun _ => φ) (fun _ _ => hφ))
          (mean_weighted_torusDist_compl_le hLaw hrq Z (fun _ => φ) (fun _ _ => hφ))
    _ ≤ (2 * distProbConst d * A * (r₀ + 1) / q) * ∑ x ∈ Z, φ x := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        have hM_le : (M : ℝ) ≤ r₀ + 1 := by
          dsimp [M]
          push_cast
          linarith [Nat.floor_le hr₀]
        have hsum_nonneg : 0 ≤ ∑ x ∈ Z, φ x := Finset.sum_nonneg hφ
        have hconst_nonneg : 0 ≤ 2 * (distProbConst d * A / (q : ℝ)) := by
          have := distProbConst_pos d
          positivity
        calc
          (distProbConst d * A / q) * ((M : ℝ) * ∑ x ∈ Z, φ x) +
              (distProbConst d * A / q) * ((M : ℝ) * ∑ x ∈ Z, φ x)
            = (2 * (distProbConst d * A / q) * (M : ℝ)) * ∑ x ∈ Z, φ x := by ring
          _ ≤ (2 * (distProbConst d * A / q) * (r₀ + 1)) * ∑ x ∈ Z, φ x :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hM_le hconst_nonneg) hsum_nonneg
          _ = (2 * distProbConst d * A * (r₀ + 1) / q) * ∑ x ∈ Z, φ x := by ring

end WeightedSums

end NearSurface
end WeakExchange
