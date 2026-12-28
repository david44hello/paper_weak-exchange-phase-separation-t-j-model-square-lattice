-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradSteps
public import SquareTJ.CrudeGradWhitney
import Mathlib

/-!
# One dyadic layer of Lemma 5.3 (`CrudeGradFar`)

For the bonds with `M ≤ r(x) ≤ 2M` the differences of `𝒮F` are bounded by the price of Lemma 5.2
at one distance `ρ` of the order `ς M`, for every draw. This is the first half of part (b) of the
proof of Lemma 5.3.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open Filter Topology MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

variable {L : ℕ} [NeZero L]

/-- The bonds outside of `I` that start in `Y` at a distance between `M` and `2M` from `I`. -/
def layerBonds (I Y : Region .d2 L) (M : ℝ) : Finset (Sites .d2 L × Sites .d2 L) :=
  (bonds .d2 L Iᶜ).filter fun e => e.1 ∈ Y ∧ M ≤ (Whitney.torusDist I e.1 : ℝ) ∧
    (Whitney.torusDist I e.1 : ℝ) ≤ 2 * M

/-- The sites next to these bonds. -/
def layerSites (I Y : Region .d2 L) (M : ℝ) : Region .d2 L :=
  Iᶜ.filter fun x => x ∈ thicken .d2 1 Y ∧ M / 2 ≤ (Whitney.torusDist I x : ℝ) ∧
    (Whitney.torusDist I x : ℝ) ≤ 3 * M

lemma torusDist_near (I : Region .d2 L) (x y : Sites .d2 L) :
    (Whitney.torusDist I x : ℝ) ≤ Whitney.torusDist I y + torusMaxDist x y := by
  exact_mod_cast Whitney.torusDist_le_add_torusMaxDist I x y

omit [NeZero L] in
lemma dist_shift (x v : Sites .d2 L) : torusMaxDist x (x + v) = torusMaxDist 0 v := by
  have h := CellSurface.torusMaxDist_add_right' (d := .d2) (0 : Sites .d2 L) v x
  rwa [zero_add, add_comm v x] at h

lemma sum_union_le {α β : Type*} [DecidableEq β] (A : Finset α) (S : α → Finset β) {g : β → ℝ}
    (hg : ∀ b, 0 ≤ g b) : ∑ b ∈ A.biUnion S, g b ≤ ∑ a ∈ A, ∑ b ∈ S a, g b := by
  have hnn (a : α) (b : β) : 0 ≤ if b ∈ S a then g b else 0 := by
    split_ifs
    · exact hg b
    · exact le_rfl
  calc _ ≤ ∑ b ∈ A.biUnion S, ∑ a ∈ A, if b ∈ S a then g b else 0 := by
        refine Finset.sum_le_sum fun b hb => ?_
        obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.mp hb
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun a _ => hnn a b) ha)
        exact (ite_eq_left hba).symm
    _ = ∑ a ∈ A, ∑ b ∈ A.biUnion S, if b ∈ S a then g b else 0 := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (Finset.ext fun b => ?_) fun _ _ => rfl
        simp only [Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨fun h => h.2, fun h => ⟨⟨a, ha, h⟩, h⟩⟩

/-- A sum over bonds is a sum over directions and sites. -/
lemma bond_sum_le {I Y : Region .d2 L} {M : ℝ} (hM : 2 ≤ M) {G : Sites .d2 L → Sites .d2 L → ℝ}
    (hG : ∀ x y, 0 ≤ G x y) (hsymm : ∀ x y, G x y = G y x) :
    ∑ e ∈ layerBonds I Y M, G e.1 e.2 ≤
      2 * ∑ a : Fin Dim.d2.toNat, ∑ x ∈ (layerSites I Y M).filter (fun x => x + axis a 1 ∈ Iᶜ),
        G x (x + axis a 1) := by
  let T (a : Fin Dim.d2.toNat) := (layerSites I Y M).filter (fun x => x + axis a 1 ∈ Iᶜ)
  let S₁ (a : Fin Dim.d2.toNat) : Finset (Sites .d2 L × Sites .d2 L) :=
    (T a).image fun x => (x, x + axis a 1)
  let S₂ (a : Fin Dim.d2.toNat) : Finset (Sites .d2 L × Sites .d2 L) :=
    (T a).image fun x => (x + axis a 1, x)
  have hax (j : Fin Dim.d2.toNat) : (axis j 1 : Sites .d2 L) = Pi.single j 1 := by
    simp [axis]
  have hcov : layerBonds I Y M ⊆ (Finset.univ.biUnion S₁) ∪ (Finset.univ.biUnion S₂) := by
    intro e he
    obtain ⟨hb, heY, h1, h2⟩ := Finset.mem_filter.mp he
    obtain ⟨hxy, hadj⟩ := Finset.mem_filter.mp hb
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    have hd : torusMaxDist e.1 e.2 ≤ 1 := torusMaxDist_le_one_of_adj hadj
    have hd' : torusMaxDist e.2 e.1 ≤ 1 := torusMaxDist_le_one_of_adj hadj.symm
    have hdr : (torusMaxDist e.1 e.2 : ℝ) ≤ 1 := by exact_mod_cast hd
    have hdr' : (torusMaxDist e.2 e.1 : ℝ) ≤ 1 := by exact_mod_cast hd'
    have hm1 : e.1 ∈ layerSites I Y M := Finset.mem_filter.mpr ⟨hx,
      Crude.self_subset_thicken zero_le_one Y heY, by linarith, by linarith⟩
    have hm2 : e.2 ∈ layerSites I Y M := by
      have k1 := torusDist_near I e.1 e.2
      have k2 := torusDist_near I e.2 e.1
      exact Finset.mem_filter.mpr ⟨hy, mem_thicken_iff.mpr ⟨e.1, heY, hdr'⟩, by linarith,
        by linarith⟩
    obtain ⟨-, j, hj | hj⟩ := hadj
    · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨e.1, Finset.mem_filter.mpr ⟨hm1, ?_⟩, ?_⟩⟩)
      · rw [hax j, ← hj]; exact hy
      · rw [hax j, ← hj]
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨e.2, Finset.mem_filter.mpr ⟨hm2, ?_⟩, ?_⟩⟩)
      · rw [hax j, ← hj]; exact hx
      · rw [hax j, ← hj]
  have hun (S : Fin Dim.d2.toNat → Finset (Sites .d2 L × Sites .d2 L)) :
      ∑ e ∈ Finset.univ.biUnion S, G e.1 e.2 ≤ ∑ a, ∑ e ∈ S a, G e.1 e.2 :=
    sum_union_le _ S fun e => hG _ _
  have h1 (a : Fin Dim.d2.toNat) : ∑ e ∈ S₁ a, G e.1 e.2 = ∑ x ∈ T a, G x (x + axis a 1) :=
    Finset.sum_image fun x _ y _ h => congrArg Prod.fst h
  have h2 (a : Fin Dim.d2.toNat) : ∑ e ∈ S₂ a, G e.1 e.2 = ∑ x ∈ T a, G x (x + axis a 1) := by
    have := Finset.sum_image (s := T a) (g := fun x : Sites .d2 L => (x + axis a 1, x))
      (f := fun e : Sites .d2 L × Sites .d2 L => G e.1 e.2)
      fun x _ y _ h => congrArg Prod.snd h
    rw [this]
    exact Finset.sum_congr rfl fun x _ => hsymm _ _
  calc _ ≤ ∑ e ∈ (Finset.univ.biUnion S₁) ∪ (Finset.univ.biUnion S₂), G e.1 e.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun e _ _ => hG _ _
    _ ≤ ∑ e ∈ Finset.univ.biUnion S₁, G e.1 e.2 + ∑ e ∈ Finset.univ.biUnion S₂, G e.1 e.2 := by
        rw [← Finset.sum_union_inter]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => hG _ _)
    _ ≤ ∑ a, ∑ x ∈ T a, G x (x + axis a 1) + ∑ a, ∑ x ∈ T a, G x (x + axis a 1) := by
        refine add_le_add ((hun S₁).trans (le_of_eq ?_)) ((hun S₂).trans (le_of_eq ?_))
        · exact Finset.sum_congr rfl fun a _ => h1 a
        · exact Finset.sum_congr rfl fun a _ => h2 a
    _ = _ := by ring

variable {p l : ℕ} [NeZero p]

lemma longPrice_nonneg (P : PartDraw .d2 L p l) (s : ℕ) (U : Region .d2 L) (f : Wave .d2 L) :
    0 ≤ longPrice P s U f := by
  have hσ (x : Sites .d2 L) : 0 ≤ Crude.sigmaAt .d2 (2 * l) x f := Crude.sigmaAt_nonneg ..
  have h1 := Crude.kinetic_nonneg .d2 U f
  have h2 := Crude.occupation_nonneg .d2 U f
  have h3 : 0 ≤ ∑ x ∈ U, Crude.sigmaAt .d2 (2 * l) x f := Finset.sum_nonneg fun x _ => hσ x
  have h4 : 0 ≤ ∑ e ∈ bonds .d2 L U,
      if CrudeApply.cross (partCellOf P) e.1 e.2 then longWall l e.1 e.2 f else 0 := by
    refine Finset.sum_nonneg fun e _ => ?_
    split_ifs
    · exact longWall_nonneg ..
    · exact le_rfl
  unfold longPrice
  positivity

/-- The distance `ρ` of one layer. -/
def layerStep (ς M : ℝ) : ℕ := ⌈16 * (ς * M)⌉₊

/-- **One dyadic layer**: the differences of `𝒮F` for `M ≤ r(x) ≤ 2M`, for one draw. -/
theorem layer_point (hlong : LongBound) : ∃ C₃ C : ℝ, 1 ≤ C₃ ∧ 0 < C ∧ ∃ l₀ : ℕ, 1 ≤ l₀ ∧
    ∀ (l p kc L : ℕ) [NeZero L] [NeZero p] (ς M : ℝ), l₀ ≤ l → 0 < ς → 1280 * C₃ * ς ≤ 1 →
      C₃ * l ≤ ς * M → ς * M ≤ 8 * ((2 ^ kc : ℕ) : ℝ) → M ≤ L → 2 ^ kc ∣ L → CellParams L p l →
      2 * l ≤ L → ∀ (P : PartDraw .d2 L p l) (I : Region .d2 L), CellAdapted P I →
      ∀ (Y : Region .d2 L) (f : Wave .d2 L),
        ∑ e ∈ layerBonds I Y M, gradAt P I ς kc f e.1 e.2 ≤
          C * longPrice P (layerStep ς M) (Crude.crudeLayer .d2 I (thicken .d2 M Y) (5 * M)) f := by
  obtain ⟨C₃, C, hC₃, hC, l₀, hlong⟩ := hlong
  refine ⟨C₃, 4 * 16384 * 1296 * 25 * 136 ^ 6 * C, hC₃, by positivity, max l₀ 1,
    le_max_right _ _, ?_⟩
  intro l p kc L _ _ ς M hl₀ hς hςC hlM hMkc hML hkc hp h2l P I hIa Y f
  have hl1 : 1 ≤ l := (le_max_right _ _).trans hl₀
  have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hE := mem_ext_iff hp h2l hIa
  have hC0 : 0 < C₃ := by linarith
  have hς1 : 1280 * ς ≤ 1 := by nlinarith
  have hςM : 1 ≤ ς * M := by nlinarith
  have hM0 : 0 < M := by
    by_contra h
    push Not at h
    nlinarith
  have hM : 1280 ≤ M := by nlinarith
  set u : ℝ := ς * M with hu
  -- the size of the steps
  set ρ : ℕ := layerStep ς M with hρ
  have hρ1 : 16 * u ≤ ρ := Nat.le_ceil _
  have hρ2 : (ρ : ℝ) ≤ 17 * u := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 16 * u)).le
    change ((⌈16 * u⌉₊ : ℕ) : ℝ) ≤ _
    linarith
  have hρ0 : 1 ≤ ρ := by
    have : (1 : ℝ) ≤ ρ := by linarith
    exact_mod_cast this
  have huM : 1280 * C₃ * u ≤ M := by
    calc 1280 * C₃ * u = 1280 * C₃ * ς * M := by rw [hu]; ring
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right hςC hM0.le
      _ = M := one_mul M
  have huM' : 1280 * u ≤ M := by nlinarith
  set X := layerSites I Y M with hX
  set U := Crude.crudeLayer .d2 I (thicken .d2 M Y) (5 * M) with hU
  have hπ := longPrice_nonneg P ρ U f
  set G : ℝ := C * (25 * (ρ : ℝ) ^ 2) * longPrice P ρ U f with hGdef
  have hG0 : 0 ≤ G := by positivity
  -- Lemma 5.2 for all steps of the sum
  have hsteps : ∀ n : ℕ, ρ ≤ n → n ≤ 5 * ρ → ∀ (a : Fin Dim.d2.toNat) (v : Sites .d2 L),
      torusMaxDist 0 v ≤ ρ → ∑ x ∈ X, diffAt P I f (x + v + axis a n) (x + v) ≤ G := by
    intro n hn1 hn2 a v hv
    have hn1' : (ρ : ℝ) ≤ n := by exact_mod_cast hn1
    have hn2' : (n : ℝ) ≤ 5 * ρ := by exact_mod_cast hn2
    have hv' : (torusMaxDist (0 : Sites .d2 L) v : ℝ) ≤ ρ := by exact_mod_cast hv
    have hCn : C₃ * n ≤ 85 * (C₃ * u) := by
      calc C₃ * n ≤ C₃ * (85 * u) := mul_le_mul_of_nonneg_left (by linarith) hC0.le
        _ = _ := by ring
    have hCu : 1280 * (C₃ * u) ≤ M := by linarith
    have himg : ∑ x ∈ X, diffAt P I f (x + v + axis a n) (x + v) =
        ∑ z ∈ X.image (· + v), diffAt P I f (z + axis a n) z :=
      (Finset.sum_image (s := X) (g := fun x => x + v)
        (f := fun z => diffAt P I f (z + axis a n) z) fun x _ y _ h => add_right_cancel h).symm
    have hZ (z : Sites .d2 L) (hz : z ∈ X.image (· + v)) :
        ∃ y ∈ Y, (torusMaxDist z y : ℝ) ≤ ρ + 1 ∧ M / 2 - ρ ≤ Whitney.torusDist I z ∧
          (Whitney.torusDist I z : ℝ) ≤ 3 * M + ρ := by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨-, hxY, h1, h2⟩ := Finset.mem_filter.mp hx
      obtain ⟨y, hy, hxy⟩ := mem_thicken_iff.mp hxY
      have d1 : (torusMaxDist x (x + v) : ℝ) ≤ ρ := by rw [dist_shift]; exact hv'
      have d2 : (torusMaxDist (x + v) x : ℝ) ≤ ρ := by
        rw [CellSurface.torusMaxDist_comm']; exact d1
      have t1 := torusDist_near I x (x + v)
      have t2 := torusDist_near I (x + v) x
      have t3 : (torusMaxDist (x + v) y : ℝ) ≤ torusMaxDist (x + v) x + torusMaxDist x y := by
        exact_mod_cast CellSurface.torusMaxDist_triangle' (x + v) x y
      exact ⟨y, hy, by linarith, by linarith, by linarith⟩
    have hlN : C₃ * l ≤ n := by linarith
    have h := hlong l n p L ((le_max_left _ _).trans hl₀) hlN (by linarith) hp P I hIa
      (X.image (· + v)) (fun z hz => by
        obtain ⟨y, -, -, h1, -⟩ := hZ z hz
        linarith) f a
    rw [himg]
    refine h.trans ?_
    have hsub : thicken .d2 (C₃ * n / 2) (X.image (· + v)) ⊆ U := by
      intro w hw
      obtain ⟨z, hz, hwz⟩ := mem_thicken_iff.mp hw
      obtain ⟨y, hy, h1, h2, h3⟩ := hZ z hz
      have t1 := torusDist_near I w z
      have t2 := torusDist_near I z w
      rw [CellSurface.torusMaxDist_comm' z w] at t2
      have t3 : (torusMaxDist w y : ℝ) ≤ torusMaxDist w z + torusMaxDist z y := by
        exact_mod_cast CellSurface.torusMaxDist_triangle' w z y
      have hpos : (0 : ℝ) < Whitney.torusDist I w := by linarith
      refine Crude.mem_crudeLayer_iff.mpr ⟨mem_thicken_iff.mpr ⟨y, hy, by linarith⟩, ?_,
        by linarith⟩
      exact_mod_cast hpos
    have hmono := longPrice_mono P (by omega : 0 < ρ) hn1 hsub f
    have hsq : (n : ℝ) ^ 2 ≤ 25 * (ρ : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg n) hn2' 2
      linarith [mul_pow 5 (ρ : ℝ) 2]
    refine mul_le_mul (mul_le_mul_of_nonneg_left hsq hC.le) hmono (longPrice_nonneg ..)
      (by positivity)
  have hbox := box_sum X hρ0 (diffAt_four P I f) (diffAt_symm P I f) hG0 hsteps
  -- the differences of one direction
  have hdir (a : Fin Dim.d2.toNat) :
      ∑ x ∈ X.filter (fun x => x + axis a 1 ∈ Iᶜ), gradAt P I ς kc f x (x + axis a 1) ≤
        16384 / (u / 8) ^ 6 * (1296 * (ρ : ℝ) ^ 4 * G) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hbox (by positivity))
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun x hx => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun x _ _ => mul_nonneg (by positivity)
        (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun z' _ => diffAt_nonneg P I f z z'))
    obtain ⟨hxX, hx'⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxI, -, h1, h2⟩ := Finset.mem_filter.mp hxX
    have hIne : I.Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      have : Whitney.torusDist I x = 0 := by simp [h0, Whitney.torusDist]
      rw [this] at h1
      norm_num at h1
      linarith
    have hmain := gradAt_le_box P I f hE hς (by linarith) hkc hIne hxI a hx'
    set b := Whitney.whitneyScale ς kc I x with hb
    have hb1 : u / 8 ≤ b := by
      refine le_trans (le_min ?_ ?_) (le_max_right _ _)
      · have := mul_le_mul_of_nonneg_left h1 hς.le
        have h' : ς * (M / 2) = u / 2 := by rw [hu]; ring
        linarith
      · linarith
    have hb2 : 4 * b ≤ ρ := by
      have h3 : b ≤ 3 * u := by
        refine max_le (by linarith) ((min_le_left _ _).trans ?_)
        have := mul_le_mul_of_nonneg_left h2 hς.le
        have h' : ς * (3 * M) = 3 * u := by rw [hu]; ring
        linarith
      linarith
    have hb0 : 0 < b := by linarith [Whitney.whitneyScale_pos ς kc I x]
    refine hmain.trans ?_
    refine mul_le_mul ?_ ?_ (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun z' _ =>
      diffAt_nonneg P I f z z') (by positivity)
    · exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by positivity) hb1 6)
    · have s1 : Finset.univ.filter (fun z : Sites .d2 L => (torusMaxDist x z : ℝ) < b) ⊆
          Finset.univ.filter (fun z : Sites .d2 L => (torusMaxDist x z : ℝ) < ρ) :=
        Finset.monotone_filter_right _ fun z _ hz => lt_of_lt_of_le hz (by linarith)
      have s2 : Finset.univ.filter (fun z : Sites .d2 L => (torusMaxDist x z : ℝ) < 4 * b) ⊆
          Finset.univ.filter (fun z : Sites .d2 L => (torusMaxDist x z : ℝ) < ρ) :=
        Finset.monotone_filter_right _ fun z _ hz => lt_of_lt_of_le hz hb2
      refine (Finset.sum_le_sum fun z _ => Finset.sum_le_sum_of_subset_of_nonneg s2
        fun z' _ _ => diffAt_nonneg P I f z z').trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg s1 fun z _ _ =>
        Finset.sum_nonneg fun z' _ => diffAt_nonneg P I f z z'
  have hgs (x y : Sites .d2 L) : gradAt P I ς kc f x y = gradAt P I ς kc f y x := by
    unfold gradAt CrudeApply.whit
    simp only [norm_sub_rev]
  refine (bond_sum_le (by linarith) (gradAt_nonneg P I ς kc f) hgs).trans ?_
  have hcard : ∑ _a : Fin Dim.d2.toNat, 16384 / (u / 8) ^ 6 * (1296 * (ρ : ℝ) ^ 4 * G) =
      2 * (16384 / (u / 8) ^ 6 * (1296 * (ρ : ℝ) ^ 4 * G)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [Dim.toNat]
  refine (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun a _ => hdir a).trans hcard.le)
    (by norm_num)).trans ?_
  have hratio : (ρ : ℝ) ^ 6 / (u / 8) ^ 6 ≤ 136 ^ 6 := by
    rw [← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 6
    rw [div_le_iff₀ (by positivity)]
    linarith
  calc _ = 4 * 16384 * 1296 * 25 * ((ρ : ℝ) ^ 6 / (u / 8) ^ 6) * C * longPrice P ρ U f := by
        rw [hGdef]; ring
    _ ≤ 4 * 16384 * 1296 * 25 * 136 ^ 6 * C * longPrice P ρ U f := by gcongr

end SquareTJ.CrudeGrad
