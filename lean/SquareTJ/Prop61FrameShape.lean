-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SurfaceGeometryGrid
public import WeakExchange.WhitneyGrid
import Mathlib

/-!
# The local shape of the outer set (`SquareTJ.Prop61FrameShape`)

`O` is a union of `q`-cubes with index set `S`, and `4 T ≤ q`. Take a base point `z` and the vector
`v` with entries `± T`, sign by the half of its cube in which `z` lies. Then for all `y` within
`m < T` of `z`, `m + T ≤ q / 2`, the point `y` lies in the outer set of `O` if and only if the cube
of `y + v` is not in the index set `blocked S h`, where `h` is the cube of `z`. The set `blocked`
depends only on `S` and `h`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Prop61Frame

open WeakExchange WeakExchange.Geometry
open HubbardCoexistence HubbardFerro HubbardSurface
open scoped BigOperators

local instance instDecidableEqSitesFrameShape {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L] {q T m : ℕ}

/-- Corner of the `q`-interval of a point of the circle. -/
def cor (q : ℕ) (z : ZMod L) : ZMod L := (((z.val / q) * q : ℕ) : ZMod L)

lemma cor_int (hq : 0 < q) (hqL : q ∣ L) (n : ℤ) :
    cor q ((n : ℤ) : ZMod L) = ((n / (q : ℤ) * (q : ℤ) : ℤ) : ZMod L) := by
  obtain ⟨N, hN⟩ := hqL
  have hq' : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hv : ((((n : ℤ) : ZMod L).val : ℕ) : ℤ) = n % (L : ℤ) := ZMod.val_intCast n
  have h1 : (((((n : ℤ) : ZMod L).val / q) * q : ℕ) : ℤ) = (n % (L : ℤ)) / (q : ℤ) * (q : ℤ) := by
    push_cast; rw [hv]
  have hL : (L : ℤ) = (q : ℤ) * (N : ℤ) := by exact_mod_cast hN
  have h2 : n / (q : ℤ) = (n % (L : ℤ)) / (q : ℤ) + (N : ℤ) * (n / (L : ℤ)) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv n (L : ℤ)]
    rw [hL, mul_assoc, Int.add_mul_ediv_left _ _ hq'.ne']
  unfold cor
  rw [← Int.cast_natCast, h1, h2, add_mul, Int.cast_add]
  have h3 : (N : ℤ) * (n / (L : ℤ)) * (q : ℤ) = (L : ℤ) * (n / (L : ℤ)) := by rw [hL]; ring
  rw [h3, Int.cast_mul (L : ℤ), Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]

lemma exists_int_of_circleDist {a b : ZMod L} {r : ℕ} (h : circleDist a b ≤ r) :
    ∃ e : ℤ, |e| ≤ (r : ℤ) ∧ b = a + ((e : ℤ) : ZMod L) := by
  unfold circleDist at h
  have hval : (((a - b).val : ℕ) : ZMod L) = a - b := ZMod.natCast_zmod_val _
  have hlt := ZMod.val_lt (a - b)
  rcases min_le_iff.mp h with h | h
  · refine ⟨-((a - b).val : ℤ), ?_, ?_⟩
    · rw [abs_neg, Nat.abs_cast]; exact_mod_cast h
    · rw [Int.cast_neg, Int.cast_natCast, hval]; ring
  · refine ⟨((L - (a - b).val : ℕ) : ℤ), ?_, ?_⟩
    · rw [Nat.abs_cast]; exact_mod_cast h
    · rw [Int.cast_natCast, Nat.cast_sub hlt.le, hval, ZMod.natCast_self]; ring

lemma circleDist_sub_le (hT : T < L) (y : ZMod L) : circleDist y (y - (T : ZMod L)) ≤ T := by
  unfold circleDist
  rw [sub_sub_cancel, ZMod.val_natCast_of_lt hT]
  exact min_le_left _ _

lemma circleDist_add_le (hT : T < L) (y : ZMod L) : circleDist y (y + (T : ZMod L)) ≤ T := by
  rw [circleDist_comm]
  have h := circleDist_sub_le hT (y + (T : ZMod L))
  rwa [add_sub_cancel_right] at h

/-- `- T` in the left half of the `q`-interval and `+ T` in the right half. -/
def sg (q T : ℕ) (z : ZMod L) : ZMod L := if 2 * (z.val % q) < q then -(T : ZMod L) else (T : ZMod L)

lemma cor_near (hq : 0 < q) (hqL : q ∣ L) (hm : m < T) (hmT : 2 * (m + T) ≤ q) {z y : ZMod L}
    (hy : circleDist z y ≤ m) :
    cor q (y - sg q T z) = cor q z ∧
      ∀ t, circleDist y t ≤ T → cor q t = cor q z ∨ cor q t = cor q (y + sg q T z) := by
  have hq' : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  obtain ⟨e, he, rfl⟩ := exists_int_of_circleDist hy
  have he' := abs_le.mp he
  have hmTi : (m : ℤ) < (T : ℤ) := by exact_mod_cast hm
  have hmTq : 2 * ((m : ℤ) + (T : ℤ)) ≤ (q : ℤ) := by exact_mod_cast hmT
  set K : ℤ := (z.val : ℤ) / (q : ℤ)
  set r : ℤ := (z.val : ℤ) % (q : ℤ) with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hq'.ne'
  have hrq : r < (q : ℤ) := Int.emod_lt_of_pos _ hq'
  have hzi : z = ((r + (q : ℤ) * K : ℤ) : ZMod L) := by
    rw [hr, Int.emod_add_mul_ediv, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hdiv : ∀ n k : ℤ, 0 ≤ n - (q : ℤ) * k → n - (q : ℤ) * k < (q : ℤ) → n / (q : ℤ) = k :=
    fun n k h1 h2 => by
      rw [show n = (n - (q : ℤ) * k) + (q : ℤ) * k by ring, Int.add_mul_ediv_left _ _ hq'.ne',
        Int.ediv_eq_zero_of_lt h1 h2, zero_add]
  have hcor : ∀ n k : ℤ, 0 ≤ n - (q : ℤ) * k → n - (q : ℤ) * k < (q : ℤ) →
      cor q ((n : ℤ) : ZMod L) = ((k * (q : ℤ) : ℤ) : ZMod L) := fun n k h1 h2 => by
    rw [cor_int hq hqL, hdiv n k h1 h2]
  have hz : cor q z = ((K * (q : ℤ) : ℤ) : ZMod L) := by
    conv_lhs => rw [hzi]
    exact hcor _ _ (by linarith) (by linarith)
  have hcond : 2 * (z.val % q) < q ↔ 2 * r < (q : ℤ) := by
    rw [hr]; exact_mod_cast Iff.rfl
  rw [hz]
  by_cases hs : 2 * (z.val % q) < q
  · have hs' := hcond.mp hs
    have hsg : sg q T z = ((-(T : ℤ) : ℤ) : ZMod L) := by
      unfold sg; rw [ite_eq_left hs]; push_cast; rfl
    rw [hsg]
    refine ⟨?_, fun t ht => ?_⟩
    · have : z + ((e : ℤ) : ZMod L) - ((-(T : ℤ) : ℤ) : ZMod L) =
          ((r + (q : ℤ) * K + e + (T : ℤ) : ℤ) : ZMod L) := by
        conv_lhs => rw [hzi]
        push_cast; ring
      rw [this]
      exact hcor _ _ (by linarith) (by linarith)
    · obtain ⟨g, hg, rfl⟩ := exists_int_of_circleDist ht
      have hg' := abs_le.mp hg
      have h1 : z + ((e : ℤ) : ZMod L) + ((g : ℤ) : ZMod L) =
          ((r + (q : ℤ) * K + e + g : ℤ) : ZMod L) := by
        conv_lhs => rw [hzi]
        push_cast; ring
      have h2 : z + ((e : ℤ) : ZMod L) + ((-(T : ℤ) : ℤ) : ZMod L) =
          ((r + (q : ℤ) * K + e - (T : ℤ) : ℤ) : ZMod L) := by
        conv_lhs => rw [hzi]
        push_cast; ring
      rw [h1, h2]
      by_cases h0 : 0 ≤ r + e + g
      · exact Or.inl (hcor _ _ (by linarith) (by linarith))
      · right
        rw [hcor _ (K - 1) (by linarith) (by linarith), hcor _ (K - 1) (by linarith) (by linarith)]
  · have hs' : (q : ℤ) ≤ 2 * r := not_lt.mp (mt hcond.mpr hs)
    have hsg : sg q T z = (((T : ℤ) : ℤ) : ZMod L) := by
      unfold sg; rw [ite_eq_right hs]; push_cast; rfl
    rw [hsg]
    refine ⟨?_, fun t ht => ?_⟩
    · have : z + ((e : ℤ) : ZMod L) - (((T : ℤ) : ℤ) : ZMod L) =
          ((r + (q : ℤ) * K + e - (T : ℤ) : ℤ) : ZMod L) := by
        conv_lhs => rw [hzi]
        push_cast; ring
      rw [this]
      exact hcor _ _ (by linarith) (by linarith)
    · obtain ⟨g, hg, rfl⟩ := exists_int_of_circleDist ht
      have hg' := abs_le.mp hg
      have h1 : z + ((e : ℤ) : ZMod L) + ((g : ℤ) : ZMod L) =
          ((r + (q : ℤ) * K + e + g : ℤ) : ZMod L) := by
        conv_lhs => rw [hzi]
        push_cast; ring
      have h2 : z + ((e : ℤ) : ZMod L) + (((T : ℤ) : ℤ) : ZMod L) =
          ((r + (q : ℤ) * K + e + (T : ℤ) : ℤ) : ZMod L) := by
        conv_lhs => rw [hzi]
        push_cast; ring
      rw [h1, h2]
      by_cases h0 : r + e + g < (q : ℤ)
      · exact Or.inl (hcor _ _ (by linarith) (by linarith))
      · right
        rw [hcor _ (K + 1) (by linarith) (by linarith), hcor _ (K + 1) (by linarith) (by linarith)]

/-- The vector with entries `± T` of a base point. -/
def sgVec (q T : ℕ) (z : Sites .d2 L) : Sites .d2 L := fun j => sg q T (z j)

/-- Cubes which are blocked by `S` as seen from the cube `h`. -/
def blocked (S : Finset (Sites .d2 L)) (h c : Sites .d2 L) : Prop :=
  ∃ d ∈ S, ∀ j, d j = h j ∨ d j = c j

lemma mem_biUnion_cube (hq : 0 < q) (hqL : q ∣ L) {S : Finset (Sites .d2 L)}
    (hS : S ⊆ corners .d2 L q) (x : Sites .d2 L) :
    x ∈ S.biUnion (cube q) ↔ Whitney.cornerOf (d := .d2) q x ∈ S := by
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨a, ha, hx⟩
    rwa [← Whitney.eq_cornerOf_of_mem_cube (d := .d2) hqL (hS ha) hx]
  · exact fun h => ⟨_, h, Whitney.mem_cube_cornerOf (d := .d2) hq x⟩

/-- **Local shape of the outer set.** -/
theorem mem_outerSet_iff (hq : 0 < q) (hqL : q ∣ L) (hTL : T < L) (hm : m < T)
    (hmT : 2 * (m + T) ≤ q) {S : Finset (Sites .d2 L)} (hS : S ⊆ corners .d2 L q)
    {z y : Sites .d2 L} (hy : torusMaxDist z y ≤ m) :
    y ∈ outerSet T (S.biUnion (cube q)) ↔
      ¬ blocked S (Whitney.cornerOf (d := .d2) q z)
        (Whitney.cornerOf (d := .d2) q (y + sgVec q T z)) := by
  have hn : ∀ j, _ := fun j => cor_near hq hqL hm hmT ((torusMaxDist_le_iff z y m).mp hy j)
  rw [outerSet, Finset.mem_filter, ← not_iff_not, not_not]
  simp only [Finset.mem_univ, true_and, not_forall, not_lt, exists_prop]
  constructor
  · rintro ⟨t, htO, hd⟩
    refine ⟨_, (mem_biUnion_cube hq hqL hS t).mp htO, fun j => ?_⟩
    exact (hn j).2 (t j) ((torusMaxDist_le_iff y t T).mp hd j)
  · rintro ⟨d, hdS, hd⟩
    classical
    let t : Sites .d2 L := fun j => if d j = Whitney.cornerOf (d := .d2) q z j
      then y j - sg q T (z j) else y j + sg q T (z j)
    have ht : Whitney.cornerOf (d := .d2) q t = d := by
      funext j
      change cor q (t j) = d j
      by_cases hj : d j = Whitney.cornerOf (d := .d2) q z j
      · have : t j = y j - sg q T (z j) := ite_eq_left hj
        rw [this, (hn j).1, hj]; rfl
      · have : t j = y j + sg q T (z j) := ite_eq_right hj
        rw [this, (hd j).resolve_left hj]; rfl
    refine ⟨t, (mem_biUnion_cube hq hqL hS t).mpr (by rw [ht]; exact hdS),
      (torusMaxDist_le_iff y t T).mpr fun j => ?_⟩
    have hsg : ∀ w : ZMod L, circleDist (y j) (y j + sg q T w) ≤ T ∧
        circleDist (y j) (y j - sg q T w) ≤ T := fun w => by
      unfold sg
      split_ifs
      · rw [← sub_eq_add_neg, sub_neg_eq_add]
        exact ⟨circleDist_sub_le hTL _, circleDist_add_le hTL _⟩
      · exact ⟨circleDist_add_le hTL _, circleDist_sub_le hTL _⟩
    by_cases hj : d j = Whitney.cornerOf (d := .d2) q z j
    · have : t j = y j - sg q T (z j) := ite_eq_left hj
      rw [this]; exact (hsg _).2
    · have : t j = y j + sg q T (z j) := ite_eq_right hj
      rw [this]; exact (hsg _).1

/-- The nine offsets of neighbouring cubes. -/
def cubeOff (q : ℕ) (e : Fin 2 → Fin 3) : Sites .d2 L :=
  fun j => ((((e j : ℕ) : ℤ) - 1) * (q : ℤ) : ℤ)

/-- A point of a cube moved by at most `q` in each coordinate lies in a neighbouring cube. -/
lemma cornerOf_near (hq : 0 < q) (hqL : q ∣ L) {Q x v : Sites .d2 L} (hQ : Q ∈ corners .d2 L q)
    (hx : x ∈ cube q Q) (hv : ∀ j, ∃ n : ℤ, |n| ≤ (q : ℤ) ∧ v j = ((n : ℤ) : ZMod L)) :
    ∃ e : Fin 2 → Fin 3, Whitney.cornerOf (d := .d2) q (x + v) = Q + cubeOff q e := by
  have hq' : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have key : ∀ j : Fin 2, ∃ e : Fin 3,
      cor q (x j + v j) = Q j + ((((e : ℕ) : ℤ) - 1) * (q : ℤ) : ℤ) := fun j => by
    obtain ⟨n, hn, hvn⟩ := hv j
    have hn' := abs_le.mp hn
    obtain ⟨K, hK⟩ := (Finset.mem_filter.mp hQ).2 j
    have hr := (Finset.mem_filter.mp hx).2 j
    set r := (x j - Q j).val
    have hQj : Q j = (((q : ℤ) * (K : ℤ) : ℤ) : ZMod L) := by
      rw [← ZMod.natCast_zmod_val (Q j), hK]; push_cast; rfl
    have hxj : x j = Q j + ((r : ℤ) : ZMod L) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]; ring
    have hsum : x j + v j = (((r : ℤ) + n + (q : ℤ) * (K : ℤ) : ℤ) : ZMod L) := by
      rw [hxj, hvn, hQj]; push_cast; ring
    have hr' : (r : ℤ) < (q : ℤ) := by exact_mod_cast hr
    have hr0 : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
    have hb : ∀ k : ℤ, 0 ≤ (r : ℤ) + n - (q : ℤ) * k → (r : ℤ) + n - (q : ℤ) * k < (q : ℤ) →
        cor q (x j + v j) = Q j + ((k * (q : ℤ) : ℤ) : ZMod L) := fun k h1 h2 => by
      rw [hsum, cor_int hq hqL, Int.add_mul_ediv_left _ _ hq'.ne',
        show ((r : ℤ) + n) / (q : ℤ) = k by
          rw [show (r : ℤ) + n = ((r : ℤ) + n - (q : ℤ) * k) + (q : ℤ) * k by ring,
            Int.add_mul_ediv_left _ _ hq'.ne', Int.ediv_eq_zero_of_lt h1 h2, zero_add], hQj]
      push_cast; ring
    rcases lt_or_ge ((r : ℤ) + n) 0 with h0 | h0
    · exact ⟨0, by simpa using hb (-1) (by linarith) (by linarith)⟩
    · rcases lt_or_ge ((r : ℤ) + n) (q : ℤ) with h1 | h1
      · exact ⟨1, by simpa using hb 0 (by linarith) (by linarith)⟩
      · exact ⟨2, by simpa using hb 1 (by linarith) (by linarith)⟩
  choose e he using key
  exact ⟨e, funext he⟩

end SquareTJ.Prop61Frame
