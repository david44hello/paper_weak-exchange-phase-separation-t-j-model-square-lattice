-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeExponents
public import WeakExchange.CrudeSigma
public import WeakExchange.Local
public import WeakExchange.Grid
public import WeakExchange.Neighbors
public import WeakExchange.Surface
public import WeakExchange.Whitney
import Mathlib

/-!
# Proposition 11.1: The crude energy near a random surface (`g:prop:crude`)

This module proves the conditional deduction of Proposition 11.1 (`g:prop:crude`) on the expectation of the near-surface
energy `q_Y` (`crudeQ`) summed over the exchange readings `s` and averaged over the random
surface/cell-partition law `π`:

* **Grid and Whitney support geometry** (`thicken_cube_subset_enlarged`, `dyadicCutoff_spec`,
  `edge_prob_of_layer_prob`, `nearSurfaceBonds_subset_bonds_crudeLayer`,
  `withinWhitney_subset_crudeLayer`, `crude_thicken_chain_subset`): connects `Y^* = Y^{(ζ R)}`
  to enlarged grid cubes `Q^+` (`enlarged d L q z`) when `Y = cube q z` and `ζ R ≤ q`, derives
  the boundary crossing probability from Lemma 8.1(c) at `r = 1`, and proves that all bonds and
  sites within distance `C_path b(x)` of `{x ∈ E ∩ Y : r(x) ≤ 4 ζ R}` lie inside
  `{x ∈ E : r(x) ≤ 5 ζ R}` with `(C_* l)`-thickening inside `Y^* = Y^{(ζ R)}`.
* **Concrete Lemma 10.1 (`g:eq:gradG`)** (`norm_texture_sub_sq_le`, `sum_texture_grad_sq_le`):
  proves the texture-gradient bound for `G_ω = M_ω (𝒮 F_ω)` from `Whitney.norm_whitneyS_sq_le`.
* **General-dimension crude surface estimate** (`crude_mean_le_general`): proves the full
  expectation bound for any `d : Dim` (`d ∈ {2, 3}`), explicitly tracking which exponent ratios
  are dimension-independent (`crudeKineticErr R l = l² log R / R`, requiring `λ < 1 / 2`) and
  which depend on `d.toNat` (`crudeOccSpinErr d R l` and `crudeOccReadErr d R l`, requiring
  `λ > 2 / (d + 2)`, `λ > 1 / d`, and `λ > 1 / (2 d - 2)`).
* **Three-dimensional Proposition 11.1 (`g:prop:crude`)** (`proposition_11_1` and
  `proposition_11_1_gridCube`): specializes to `d = .d3` with `2 / 5 < λ < 1 / 2` and cell scale
  `l(R) = ⌈R ^ λ⌉₊`, proving `ε_R = (1 + K.C_read) * crudeErr .d3 R ⌈R ^ λ⌉₊ → 0` and deriving the
  large-`R` geometric threshold `R₀` automatically from `⌈R ^ λ⌉₊ / R → 0`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Crude

open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators InnerProductSpace

/-! ### Grid-cube neighborhood inclusion `Y^{(ζ R)} ⊆ Q^+` -/

section GridEnlarged
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Any `r`-thickening of a `q`-grid cube `cube q z` at a grid corner `z ∈ corners d L q` with
`r ≤ q` is contained in the `3^d`-cube enlarged neighborhood `enlarged d L q z` (`Q^+`). -/
theorem thicken_cube_subset_enlarged {q : ℕ} (hq : 0 < q) (hL : q ∣ L)
    {z : Sites d L} (hz : z ∈ corners d L q) {r : ℝ} (hr : r ≤ (q : ℝ)) :
    thicken d r (cube q z) ⊆ enlarged d L q z := by
  have hqL : q ≤ L := Nat.le_of_dvd (NeZero.pos L) hL
  intro x hx
  rcases (Finset.mem_filter.mp hx).2 with ⟨y, hy_cube, hxy_real⟩
  have hy : ∀ i : Fin d.toNat, (y i - z i).val < q := (Finset.mem_filter.mp hy_cube).2
  have hxy : torusMaxDist x y ≤ q := by
    have : (torusMaxDist x y : ℝ) ≤ (q : ℝ) := hxy_real.trans hr
    exact_mod_cast this
  let k : Fin d.toNat → ℤ := fun i =>
    let m₁ := (y i - z i).val
    let d₁ := (x i - y i).val
    if d₁ ≤ q then
      if m₁ + d₁ < q then 0 else 1
    else
      if L - d₁ ≤ m₁ then 0 else -1
  have hk_range : ∀ i : Fin d.toNat, -((1 : ℕ) : ℤ) ≤ k i ∧ k i ≤ (1 : ℕ) := by
    intro i
    dsimp [k]
    split_ifs <;> omega
  let a : Sites d L := stepBy q z k
  have ha_corner : a ∈ corners d L q := step_corner hL hz k
  have ha_near : torusMaxDist a z ≤ q := by
    have hn := step_distance (d := d) (q := q) (r := 1) z hk_range
    simpa [near, one_mul] using hn
  have hx_cube : x ∈ cube q a := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun i => ?_⟩
    have hm₁_lt : (y i - z i).val < q := hy i
    have hci : Whitney.coordDist (x i) (y i) ≤ q :=
      (Whitney.coordDist_le_torusMaxDist x y i).trans hxy
    unfold Whitney.coordDist at hci
    set m₁ : ℕ := (y i - z i).val
    set d₁ : ℕ := (x i - y i).val
    have hyz : y i - z i = (m₁ : ZMod L) := (ZMod.natCast_zmod_val (y i - z i)).symm
    by_cases hd₁ : d₁ ≤ q
    · have hxy_eq : x i - y i = (d₁ : ZMod L) := (ZMod.natCast_zmod_val (x i - y i)).symm
      by_cases hsum : m₁ + d₁ < q
      · have hki : k i = 0 := by
          change (if d₁ ≤ q then if m₁ + d₁ < q then (0 : ℤ) else 1
            else if L - d₁ ≤ m₁ then 0 else -1) = 0
          rw [ite_eq_left hd₁, ite_eq_left hsum]
        have hdiff : x i - a i = ((m₁ + d₁ : ℕ) : ZMod L) := by
          dsimp [a, stepBy]
          rw [hki]
          push_cast
          calc
            x i - (z i + (q : ZMod L) * 0) = (y i - z i) + (x i - y i) := by ring
            _ = (m₁ : ZMod L) + (d₁ : ZMod L) := by rw [hyz, hxy_eq]
        rw [hdiff, ZMod.val_natCast_of_lt (hsum.trans_le hqL)]
        exact hsum
      · have hki : k i = 1 := by
          change (if d₁ ≤ q then if m₁ + d₁ < q then (0 : ℤ) else 1
            else if L - d₁ ≤ m₁ then 0 else -1) = 1
          rw [ite_eq_left hd₁, ite_eq_right hsum]
        set t : ℕ := m₁ + d₁ - q
        have ht_lt : t < q := by omega
        have ht_eq : m₁ + d₁ = q + t := by omega
        have hdiff : x i - a i = (t : ZMod L) := by
          dsimp [a, stepBy]
          rw [hki]
          calc
            x i - (z i + (q : ZMod L) * ((1 : ℤ) : ZMod L))
              = (y i - z i) + (x i - y i) - (q : ZMod L) := by push_cast; ring
            _ = ((m₁ + d₁ : ℕ) : ZMod L) - (q : ZMod L) := by rw [hyz, hxy_eq, Nat.cast_add]
            _ = (t : ZMod L) := by rw [ht_eq, Nat.cast_add]; ring
        rw [hdiff, ZMod.val_natCast_of_lt (ht_lt.trans_le hqL)]
        exact ht_lt
    · have hhi : L - d₁ ≤ q := by omega
      set m₂ : ℕ := L - d₁
      have hd₁_pos : d₁ ≠ 0 := by omega
      have hxy_ne : x i - y i ≠ 0 := fun h0 => hd₁_pos (by simp [d₁, h0])
      have hxy_eq : x i - y i = -(m₂ : ZMod L) := by
        have hsub : ((L - d₁ : ℕ) : ZMod L) = -(x i - y i) := by
          rw [Nat.cast_sub (ZMod.val_lt (x i - y i)).le, ZMod.natCast_self, zero_sub,
            ZMod.natCast_zmod_val]
        have hneg := congrArg Neg.neg hsub
        simpa [m₂] using hneg.symm
      by_cases hle : m₂ ≤ m₁
      · have hki : k i = 0 := by
          change (if d₁ ≤ q then if m₁ + d₁ < q then (0 : ℤ) else 1
            else if m₂ ≤ m₁ then 0 else -1) = 0
          rw [ite_eq_right hd₁, ite_eq_left hle]
        set t : ℕ := m₁ - m₂
        have ht_lt : t < q := by omega
        have ht_eq : m₁ = m₂ + t := by omega
        have hdiff : x i - a i = (t : ZMod L) := by
          dsimp [a, stepBy]
          rw [hki]
          calc
            x i - (z i + (q : ZMod L) * ((0 : ℤ) : ZMod L))
              = (y i - z i) + (x i - y i) := by push_cast; ring
            _ = (m₁ : ZMod L) - (m₂ : ZMod L) := by rw [hyz, hxy_eq]; ring
            _ = (t : ZMod L) := by rw [ht_eq, Nat.cast_add]; ring
        rw [hdiff, ZMod.val_natCast_of_lt (ht_lt.trans_le hqL)]
        exact ht_lt
      · have hki : k i = -1 := by
          change (if d₁ ≤ q then if m₁ + d₁ < q then (0 : ℤ) else 1
            else if m₂ ≤ m₁ then 0 else -1) = -1
          rw [ite_eq_right hd₁, ite_eq_right hle]
        set t : ℕ := q + m₁ - m₂
        have ht_lt : t < q := by omega
        have ht_eq : q + m₁ = m₂ + t := by omega
        have hdiff : x i - a i = (t : ZMod L) := by
          dsimp [a, stepBy]
          rw [hki]
          have hqt : (q : ZMod L) + (m₁ : ZMod L) = (m₂ : ZMod L) + (t : ZMod L) := by
            simpa only [Nat.cast_add] using congrArg (Nat.cast : ℕ → ZMod L) ht_eq
          calc
            x i - (z i + (q : ZMod L) * ((-1 : ℤ) : ZMod L))
              = (q : ZMod L) + (y i - z i) + (x i - y i) := by push_cast; ring
            _ = ((q : ZMod L) + (m₁ : ZMod L)) - (m₂ : ZMod L) := by rw [hyz, hxy_eq]; ring
            _ = (t : ZMod L) := by rw [hqt]; ring
        rw [hdiff, ZMod.val_natCast_of_lt (ht_lt.trans_le hqL)]
        exact ht_lt
  exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨ha_corner, ha_near⟩, hx_cube⟩

lemma kinetic_thicken_cube_le_enlarged {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {q : ℕ} (hq : 0 < q) (hL : q ∣ L) {z : Sites d L} (hz : z ∈ corners d L q)
    {r : ℝ} (hr : r ≤ (q : ℝ)) (f : TJConf (Sites d L) → H) :
    kinetic d (thicken d r (cube q z)) f ≤ kinetic d (enlarged d L q z) f :=
  kinetic_mono (thicken_cube_subset_enlarged hq hL hz hr) f

lemma occupation_thicken_cube_le_enlarged {H : Type} [NormedAddCommGroup H]
    {q : ℕ} (hq : 0 < q) (hL : q ∣ L) {z : Sites d L} (hz : z ∈ corners d L q)
    {r : ℝ} (hr : r ≤ (q : ℝ)) (f : TJConf (Sites d L) → H) :
    occupation d (thicken d r (cube q z)) f ≤ occupation d (enlarged d L q z) f :=
  occupation_mono (thicken_cube_subset_enlarged hq hL hz hr) f

end GridEnlarged

/-! ### Dyadic cutoff `kc` and near-surface Whitney path support geometry -/

section WhitneySupportGeometry

/-- The Section 9.1 maximal dyadic level `k_c = ⌊log₂ ⌊ς ζ R⌋₊⌋`, i.e., the largest integer
with `2 ^ kc ≤ ς ζ R` whenever `1 ≤ ς ζ R`. -/
def dyadicCutoff (ς ζ R : ℝ) : ℕ :=
  Nat.log 2 ⌊ς * ζ * R⌋₊

lemma dyadicCutoff_spec {ς ζ R : ℝ} (h : 1 ≤ ς * ζ * R) :
    let kc := dyadicCutoff ς ζ R
    ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R ∧ ς * ζ * R < ((2 ^ (kc + 1) : ℕ) : ℝ) := by
  intro kc
  set M : ℕ := ⌊ς * ζ * R⌋₊
  have h0 : 0 ≤ ς * ζ * R := by linarith
  have hM1 : 1 ≤ M := (Nat.one_le_floor_iff _).mpr h
  have hM_ne : M ≠ 0 := by omega
  have hlo_nat : 2 ^ kc ≤ M := Nat.pow_log_le_self 2 hM_ne
  have hhi_nat : M + 1 ≤ 2 ^ (kc + 1) :=
    Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) M)
  constructor
  · exact (Nat.cast_le.mpr hlo_nat).trans (Nat.floor_le h0)
  · calc
      ς * ζ * R < (M : ℝ) + 1 := Nat.lt_floor_add_one _
      _ = ((M + 1 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((2 ^ (kc + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hhi_nat

section Torus
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Oriented exterior bonds `(x, y) ∈ bonds d L Iᶜ` whose initial site `x` lies in
`crudeLayer d I Y m = {x ∈ Iᶜ ∩ Y : r(x) ≤ m}` (term `(i)` of Section 11 for `m = 4 ζ R`). -/
def nearSurfaceBonds (d : Dim) (L : ℕ) [NeZero L] (I Y : Region d L) (m : ℝ) :
    Finset (Sites d L × Sites d L) :=
  (bonds d L Iᶜ).filter fun e => e.1 ∈ crudeLayer d I Y m

/-- Oriented surface bonds `(x, y) ∈ boundary d L I` (`x ∈ I`, `y ∈ Iᶜ`, `Adj x y`) with exterior
endpoint `y ∈ Y` (term `(ii)` of Section 11). -/
def boundaryBondsIn (d : Dim) (L : ℕ) [NeZero L] (I Y : Region d L) :
    Finset (Sites d L × Sites d L) :=
  (boundary d L I).filter fun e => e.2 ∈ Y

/-- Predicate for sites within distance `C_path * b(u)` of a subset `E₁` (the support condition
on the right-hand side of Lemma 9.2, `g:lem:paths`). -/
def withinWhitney (d : Dim) {L : ℕ} (ς : ℝ) (kc : ℕ) (I : Region d L)
    (C_path : ℝ) (E₁ : Region d L) (x : Sites d L) : Prop :=
  ∃ u ∈ E₁, (torusMaxDist x u : ℝ) ≤ C_path * Whitney.whitneyScale ς kc I u

instance (ς : ℝ) (kc : ℕ) (I : Region d L) (C_path : ℝ) (E₁ : Region d L) :
    DecidablePred (withinWhitney d ς kc I C_path E₁) := by
  unfold withinWhitney; infer_instance

/-- If `x ∈ I`, `y ∈ Iᶜ`, and `x, y` are nearest neighbors, then `dist(y, I) = 1`; hence the
boundary-crossing probability `ℙ(x ∈ I, y ∈ E)` is bounded directly by the `r = 1` case of
Lemma 8.1(c) (`g:eq:rprob`). -/
lemma edge_prob_of_layer_prob {Ω : Type} [Fintype Ω] (π : Law Ω) (I : Ω → Region d L)
    {B : ℝ} {x y : Sites d L} (hadj : (torusGraph d.toNat L).Adj x y)
    (hr1 : π.mean (fun ω => if Whitney.torusDist (I ω) y = 1 then (1 : ℝ) else 0) ≤ B) :
    π.mean (fun ω => if x ∈ I ω ∧ y ∈ (I ω)ᶜ then (1 : ℝ) else 0) ≤ B := by
  refine (π.mean_le fun ω _ => ?_).trans hr1
  by_cases hxy : x ∈ I ω ∧ y ∈ (I ω)ᶜ
  · rw [ite_eq_left hxy]
    have hI : (I ω).Nonempty := ⟨x, hxy.1⟩
    have hlo : 1 ≤ Whitney.torusDist (I ω) y := (one_le_torusDist_iff.mpr ⟨hI, hxy.2⟩)
    have hhi : Whitney.torusDist (I ω) y ≤ 1 := by
      calc
        Whitney.torusDist (I ω) y ≤ torusMaxDist y x := Whitney.torusDist_le_of_mem hxy.1
        _ = 1 := Whitney.torusMaxDist_of_adj hadj.symm
    have heq : Whitney.torusDist (I ω) y = 1 := le_antisymm hhi hlo
    rw [ite_eq_left heq]
  · rw [ite_eq_right hxy]
    split <;> norm_num

/-- Any neighbor `y ∈ Iᶜ` of a site `x ∈ crudeLayer d I Z m` lies in
`crudeLayer d I (thicken d 1 Z) (m + 1)`. -/
lemma adj_mem_crudeLayer_succ {I Z : Region d L} {m : ℝ} {x y : Sites d L}
    (hx : x ∈ crudeLayer d I Z m) (hy : y ∈ Iᶜ) (hadj : (torusGraph d.toNat L).Adj x y) :
    y ∈ crudeLayer d I (thicken d 1 Z) (m + 1) := by
  rcases mem_crudeLayer_iff.mp hx with ⟨hxZ, hx1, hxm⟩
  have hI : I.Nonempty := (one_le_torusDist_iff.mp hx1).1
  have hy1 : 1 ≤ Whitney.torusDist I y := one_le_torusDist_iff.mpr ⟨hI, hy⟩
  have hyZ : y ∈ thicken d 1 Z :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ y, x, hxZ,
      by rw [Whitney.torusMaxDist_of_adj hadj.symm]; norm_num⟩
  have hlip := Whitney.abs_torusDist_sub_le I y x
  rw [Whitney.torusMaxDist_of_adj hadj.symm, Nat.cast_one] at hlip
  have hym : (Whitney.torusDist I y : ℝ) ≤ m + 1 := by linarith [(abs_le.mp hlip).2]
  exact mem_crudeLayer_iff.mpr ⟨hyZ, hy1, hym⟩

/-- Every bond in `nearSurfaceBonds d L I Y m` has both endpoints inside
`crudeLayer d I (thicken d 1 Y) (m + 1)`. -/
lemma nearSurfaceBonds_subset_bonds_crudeLayer (I Y : Region d L) (m : ℝ) :
    nearSurfaceBonds d L I Y m ⊆
      bonds d L (crudeLayer d I (thicken d 1 Y) (m + 1)) := by
  intro e he
  rcases Finset.mem_filter.mp he with ⟨hb, he1⟩
  rcases Finset.mem_filter.mp hb with ⟨hp, hadj⟩
  rcases Finset.mem_product.mp hp with ⟨_, he2E⟩
  have h1 : e.1 ∈ crudeLayer d I (thicken d 1 Y) (m + 1) :=
    crudeLayer_mono (self_subset_thicken zero_le_one Y) (by linarith) he1
  have h2 : e.2 ∈ crudeLayer d I (thicken d 1 Y) (m + 1) :=
    adj_mem_crudeLayer_succ he1 he2E hadj
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hadj⟩

/-- Unoriented/symmetric exterior bond sums where *at least one* endpoint lies in
`crudeLayer d I Y m` are bounded by twice the oriented `nearSurfaceBonds` sum. -/
lemma sum_symm_nearSurface_le (I Y : Region d L) (m : ℝ)
    {g : Sites d L → Sites d L → ℝ}
    (hnn : ∀ x y, 0 ≤ g x y) (hsym : ∀ x y, g x y = g y x) :
    ∑ e ∈ (bonds d L Iᶜ).filter
        (fun e => e.1 ∈ crudeLayer d I Y m ∨ e.2 ∈ crudeLayer d I Y m), g e.1 e.2 ≤
      2 * ∑ e ∈ nearSurfaceBonds d L I Y m, g e.1 e.2 := by
  let S := nearSurfaceBonds d L I Y m
  have hsub : (bonds d L Iᶜ).filter
      (fun e => e.1 ∈ crudeLayer d I Y m ∨ e.2 ∈ crudeLayer d I Y m) ⊆
      S ∪ S.image Prod.swap := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨hb, h1 | h2⟩
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hb, h1⟩))
    · refine Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨e.swap, ?_, Prod.swap_swap e⟩))
      rcases Finset.mem_filter.mp hb with ⟨hp, hadj⟩
      rcases Finset.mem_product.mp hp with ⟨he1, he2⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he2, he1⟩, hadj.symm⟩, h2⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hnn e.1 e.2).trans ?_
  have hunion : ∑ e ∈ S ∪ S.image Prod.swap, g e.1 e.2 ≤
      (∑ e ∈ S, g e.1 e.2) + ∑ e ∈ S.image Prod.swap, g e.1 e.2 := by
    have hid := Finset.sum_union_inter (s₁ := S) (s₂ := S.image Prod.swap)
      (f := fun e => g e.1 e.2)
    have hinter : 0 ≤ ∑ e ∈ S ∩ S.image Prod.swap, g e.1 e.2 :=
      Finset.sum_nonneg fun e _ => hnn e.1 e.2
    linarith
  refine hunion.trans (le_of_eq ?_)
  rw [Finset.sum_image (f := fun e : Sites d L × Sites d L => g e.1 e.2)
    (fun e₁ _ e₂ _ h => Prod.swap_injective h)]
  have hswap_eq : ∑ e ∈ S, g e.swap.1 e.swap.2 = ∑ e ∈ S, g e.1 e.2 :=
    Finset.sum_congr rfl fun e _ => hsym e.2 e.1
  rw [hswap_eq, two_mul]

/-- Any site `x ∈ Iᶜ` within `C_path * whitneyScale ς kc I u` of
`E₁ = crudeLayer d I (thicken d 1 Y) (4 * ζ * R + 1)` lies in
`crudeLayer d I (thicken d (C_path * ς * ζ * R + 1) Y) (5 * ζ * R)` whenever
`2^kc ≤ ς ζ R`, `C_path * ς ≤ 1 / 2`, and `2 ≤ ζ * R`. -/
lemma withinWhitney_subset_crudeLayer {ς ζ R C_path : ℝ} {kc : ℕ}
    (hC : 0 ≤ C_path) (hkc : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hς_path : C_path * ς ≤ 1 / 2) (hζR : 2 ≤ ζ * R)
    (I Y : Region d L) :
    let E₁ := crudeLayer d I (thicken d 1 Y) (4 * ζ * R + 1)
    Iᶜ.filter (withinWhitney d ς kc I C_path E₁) ⊆
      crudeLayer d I (thicken d (C_path * ς * ζ * R + 1) Y) (5 * ζ * R) := by
  intro E₁ x hx
  rcases Finset.mem_filter.mp hx with ⟨hxE, u, huE₁, hdist⟩
  rcases mem_crudeLayer_iff.mp huE₁ with ⟨huY1, hu1, hum⟩
  have hI : I.Nonempty := (one_le_torusDist_iff.mp hu1).1
  have hx1 : 1 ≤ Whitney.torusDist I x := one_le_torusDist_iff.mpr ⟨hI, hxE⟩
  have hb_le : Whitney.whitneyScale ς kc I u ≤ ς * ζ * R :=
    (Whitney.whitneyScale_le_maxScale ς kc I u).trans hkc
  have hxu : (torusMaxDist x u : ℝ) ≤ C_path * ς * ζ * R := by
    calc
      (torusMaxDist x u : ℝ) ≤ C_path * Whitney.whitneyScale ς kc I u := hdist
      _ ≤ C_path * (ς * ζ * R) := mul_le_mul_of_nonneg_left hb_le hC
      _ = C_path * ς * ζ * R := by ring
  have hxZ : x ∈ thicken d (C_path * ς * ζ * R + 1) Y :=
    thicken_thicken_subset Y (Finset.mem_filter.mpr ⟨Finset.mem_univ x, u, huY1, hxu⟩)
  have hlip := Whitney.abs_torusDist_sub_le I x u
  have hxm : (Whitney.torusDist I x : ℝ) ≤ 5 * ζ * R := by
    have hdiff : (Whitney.torusDist I x : ℝ) - (Whitney.torusDist I u : ℝ) ≤ C_path * ς * ζ * R :=
      ((abs_le.mp hlip).2).trans hxu
    have hhalf : C_path * ς * ζ * R ≤ (1 / 2) * (ζ * R) := by
      have hζR_nn : 0 ≤ ζ * R := by linarith
      calc
        C_path * ς * ζ * R = (C_path * ς) * (ζ * R) := by ring
        _ ≤ (1 / 2) * (ζ * R) := mul_le_mul_of_nonneg_right hς_path hζR_nn
    linarith
  exact mem_crudeLayer_iff.mpr ⟨hxZ, hx1, hxm⟩

/-- Adjacent sites `x, y` satisfy `1 / b(x) + 1 / l ≤ 2 * (1 / b(y) + 1 / l)` for `0 ≤ ς ≤ 1`. -/
lemma inv_whitneyScale_add_inv_le_two_mul_of_adj {ς : ℝ} (hς₀ : 0 ≤ ς) (hς₁ : ς ≤ 1)
    (kc : ℕ) {l : ℕ} (hl : 1 ≤ l) (I : Region d L) {x y : Sites d L}
    (hadj : (torusGraph d.toNat L).Adj x y) :
    1 / Whitney.whitneyScale ς kc I x + 1 / (l : ℝ) ≤
      2 * (1 / Whitney.whitneyScale ς kc I y + 1 / (l : ℝ)) := by
  have hby := Whitney.whitneyScale_pos ς kc I y
  have hbx := Whitney.whitneyScale_pos ς kc I x
  have h2 := Whitney.whitneyScale_le_two_mul_of_adj hς₀ hς₁ kc I hadj.symm
  have hinv : 1 / Whitney.whitneyScale ς kc I x ≤ 2 * (1 / Whitney.whitneyScale ς kc I y) := by
    rw [mul_one_div, div_le_div_iff₀ hbx hby]
    linarith
  have hl_nn : 0 ≤ 1 / (l : ℝ) := by
    have : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
    positivity
  linarith

/-- Master thickening inclusion chain placing all intermediate sets inside `Y^* = thicken d (ζ * R) Y`
as soon as `C_path * ς ≤ 1 / 2` and `sigmaRadius d * l + 2 ≤ (1 / 2) * ζ * R`. -/
lemma crude_thicken_chain_subset {ς ζ R C_path : ℝ} {l : ℕ}
    (_hς : 0 ≤ ς) (_hC : 0 ≤ C_path) (hς_path : C_path * ς ≤ 1 / 2)
    (hlR : sigmaRadius d * (l : ℝ) + 2 ≤ (1 / 2) * ζ * R)
    (Y : Region d L) :
    let Z₀ := thicken d (C_path * ς * ζ * R + 1) Y
    let Z₁ := thicken d 1 Z₀
    let Ystar := thicken d (ζ * R) Y
    Y ⊆ Ystar ∧
    thicken d 1 Y ⊆ Ystar ∧
    thicken d (sigmaRadius d * (l : ℝ)) (thicken d 1 Y) ⊆ Ystar ∧
    Z₀ ⊆ Z₁ ∧
    Z₁ ⊆ Ystar ∧
    thicken d (sigmaRadius d * (l : ℝ)) Z₀ ⊆ Ystar ∧
    thicken d (sigmaRadius d * (l : ℝ)) Z₁ ⊆ Ystar := by
  intro Z₀ Z₁ Ystar
  have hsig_nn : 0 ≤ sigmaRadius d * (l : ℝ) :=
    mul_nonneg (sigmaRadius_pos d).le (Nat.cast_nonneg l)
  have hζR4 : 4 ≤ ζ * R := by linarith
  have hhalf : C_path * ς * ζ * R ≤ (1 / 2) * (ζ * R) := by
    calc
      C_path * ς * ζ * R = (C_path * ς) * (ζ * R) := by ring
      _ ≤ (1 / 2) * (ζ * R) := mul_le_mul_of_nonneg_right hς_path (by linarith)
  have hZ₁_sub : Z₁ ⊆ thicken d (C_path * ς * ζ * R + 2) Y := by
    refine (thicken_thicken_subset Y).trans (thicken_mono ?_ (Finset.Subset.refl Y))
    linarith
  have hbig_Z₁ : thicken d (sigmaRadius d * (l : ℝ)) Z₁ ⊆ Ystar := by
    refine (thicken_mono le_rfl hZ₁_sub).trans ?_
    refine (thicken_thicken_subset Y).trans (thicken_mono ?_ (Finset.Subset.refl Y))
    linarith
  have hZ₀_Z₁ : Z₀ ⊆ Z₁ := self_subset_thicken zero_le_one Z₀
  have hZ₁_Ystar : Z₁ ⊆ Ystar :=
    (self_subset_thicken hsig_nn Z₁).trans hbig_Z₁
  have hbig_Z₀ : thicken d (sigmaRadius d * (l : ℝ)) Z₀ ⊆ Ystar :=
    (thicken_mono le_rfl hZ₀_Z₁).trans hbig_Z₁
  have h1_Ystar : thicken d 1 Y ⊆ Ystar :=
    thicken_mono (by linarith) (Finset.Subset.refl Y)
  have hbig_Y1 : thicken d (sigmaRadius d * (l : ℝ)) (thicken d 1 Y) ⊆ Ystar :=
    (thicken_thicken_subset Y).trans (thicken_mono (by linarith) (Finset.Subset.refl Y))
  exact ⟨self_subset_thicken (by linarith) Y, h1_Ystar, hbig_Y1, hZ₀_Z₁, hZ₁_Ystar,
    hbig_Z₀, hbig_Z₁⟩

end Torus
end WhitneySupportGeometry

/-! ### Concrete Proof of Lemma 10.1 (`g:eq:gradG`) -/

section TextureGrad
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Pointwise inequality of Lemma 10.1 (`g:lem:N`): for `G(x) = M(x) (𝒮 F)(x)` with
`‖M(y)‖ ≤ 1` and `‖M(x) - M(y)‖ ≤ C_M ‖N(x) - N(y)‖`,
`‖G(x) - G(y)‖² ≤ 2 ‖(𝒮 F)(x) - (𝒮 F)(y)‖² + 2 C_M² ‖N(x) - N(y)‖² (𝒮 ‖F‖²)(x)`. -/
theorem norm_texture_sub_sq_le
    {H₁ H₂ HN : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [SeminormedAddCommGroup HN]
    {ς C_M : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L) (_hCM : 0 ≤ C_M)
    (E : Region d L) (M : Sites d L → H₁ →L[ℝ] H₂) (N : Sites d L → HN)
    (F : Sites d L → H₁) {x y : Sites d L}
    (hMy : ‖M y‖ ≤ 1) (hM_lip : ‖M x - M y‖ ≤ C_M * ‖N x - N y‖) :
    let SF := Whitney.whitneyS d L ς kc E F
    ‖M x (SF x) - M y (SF y)‖ ^ 2 ≤
      2 * ‖SF x - SF y‖ ^ 2 +
        2 * C_M ^ 2 * ‖N x - N y‖ ^ 2 *
          Whitney.whitneyS d L ς kc E (fun z => ‖F z‖ ^ 2) x := by
  intro SF
  have hdecomp : M x (SF x) - M y (SF y) = M y (SF x - SF y) + (M x - M y) (SF x) := by
    rw [map_sub, sub_apply]
    abel
  have hnorm : ‖M x (SF x) - M y (SF y)‖ ≤ ‖M y (SF x - SF y)‖ + ‖(M x - M y) (SF x)‖ := by
    rw [hdecomp]
    exact norm_add_le _ _
  have hsq_sum : ‖M x (SF x) - M y (SF y)‖ ^ 2 ≤
      2 * ‖M y (SF x - SF y)‖ ^ 2 + 2 * ‖(M x - M y) (SF x)‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith [sq_nonneg (‖M y (SF x - SF y)‖ - ‖(M x - M y) (SF x)‖)]
  have ht1 : ‖M y (SF x - SF y)‖ ^ 2 ≤ ‖SF x - SF y‖ ^ 2 := by
    have hle : ‖M y (SF x - SF y)‖ ≤ ‖SF x - SF y‖ :=
      (M y).le_opNorm (SF x - SF y) |>.trans
        (mul_le_of_le_one_left (norm_nonneg _) hMy)
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have ht2 : ‖(M x - M y) (SF x)‖ ^ 2 ≤
      C_M ^ 2 * ‖N x - N y‖ ^ 2 * Whitney.whitneyS d L ς kc E (fun z => ‖F z‖ ^ 2) x := by
    have hle : ‖(M x - M y) (SF x)‖ ≤ C_M * ‖N x - N y‖ * ‖SF x‖ :=
      ((M x - M y).le_opNorm (SF x)).trans
        (mul_le_mul_of_nonneg_right hM_lip (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    calc
      ‖(M x - M y) (SF x)‖ ^ 2 ≤ (C_M * ‖N x - N y‖ * ‖SF x‖) ^ 2 := hsq
      _ = C_M ^ 2 * ‖N x - N y‖ ^ 2 * ‖SF x‖ ^ 2 := by ring
      _ ≤ C_M ^ 2 * ‖N x - N y‖ ^ 2 * Whitney.whitneyS d L ς kc E (fun z => ‖F z‖ ^ 2) x :=
          mul_le_mul_of_nonneg_left (Whitney.norm_whitneyS_sq_le hL E F x) (by positivity)
  linarith

/-- Equation `(10.2)` (`g:eq:gradG`): bond-summed texture gradient inequality on any bond subset `B`. -/
theorem sum_texture_grad_sq_le
    {H₁ H₂ HN : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [SeminormedAddCommGroup HN]
    {ς C_M : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L) (hCM : 0 ≤ C_M)
    (E : Region d L) (B : Finset (Sites d L × Sites d L))
    (M : Sites d L → H₁ →L[ℝ] H₂) (N : Sites d L → HN) (F : Sites d L → H₁)
    (hM_norm : ∀ e ∈ B, ‖M e.2‖ ≤ 1)
    (hM_lip : ∀ e ∈ B, ‖M e.1 - M e.2‖ ≤ C_M * ‖N e.1 - N e.2‖) :
    let SF := Whitney.whitneyS d L ς kc E F
    ∑ e ∈ B, ‖M e.1 (SF e.1) - M e.2 (SF e.2)‖ ^ 2 ≤
      2 * (∑ e ∈ B, ‖SF e.1 - SF e.2‖ ^ 2) +
        (2 * C_M ^ 2) * ∑ e ∈ B,
          ‖N e.1 - N e.2‖ ^ 2 * Whitney.whitneyS d L ς kc E (fun z => ‖F z‖ ^ 2) e.1 := by
  intro SF
  refine (Finset.sum_le_sum fun e he =>
    norm_texture_sub_sq_le hL hCM E M N F (hM_norm e he) (hM_lip e he)).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end TextureGrad

/-! ### Elementary exponent dominance helpers into `crudeErr d R l` -/

section ExponentDominance
variable {d : Dim} {R ζ : ℝ} {l : ℕ}

private lemma inv_R_le_crudeErr (hR : 3 ≤ R) (hl : 1 ≤ l) :
    1 / R ≤ crudeErr d R l := by
  have hR_pos : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hlog : 1 ≤ Real.log R := one_le_log_of_three_le hR
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hnum : 1 ≤ (l : ℝ) ^ 2 * Real.log R := by nlinarith
  have hk : 1 / R ≤ crudeKineticErr R l := by
    unfold crudeKineticErr
    exact div_le_div_of_nonneg_right hnum hR_pos.le
  have h1 := crudeOccSpinErr_nonneg d hR1 l
  have h2 := crudeOccReadErr_nonneg d hR1 l
  unfold crudeErr
  linarith

private lemma l_sq_div_R_le_crudeErr (hR : 3 ≤ R) :
    (l : ℝ) ^ 2 / R ≤ crudeErr d R l := by
  have hR_pos : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hlog : 1 ≤ Real.log R := one_le_log_of_three_le hR
  have hk : (l : ℝ) ^ 2 / R ≤ crudeKineticErr R l := by
    unfold crudeKineticErr
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) hlog) hR_pos.le
  have h1 := crudeOccSpinErr_nonneg d hR1 l
  have h2 := crudeOccReadErr_nonneg d hR1 l
  unfold crudeErr
  linarith

private lemma l_log_div_R_le_crudeErr (hR : 3 ≤ R) (hl : 1 ≤ l) :
    (l : ℝ) * Real.log R / R ≤ crudeErr d R l := by
  have hR_pos : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hlog : 0 ≤ Real.log R := Real.log_nonneg hR1
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hlsq : (l : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
  have hk : (l : ℝ) * Real.log R / R ≤ crudeKineticErr R l := by
    unfold crudeKineticErr
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlsq hlog) hR_pos.le
  have h1 := crudeOccSpinErr_nonneg d hR1 l
  have h2 := crudeOccReadErr_nonneg d hR1 l
  unfold crudeErr
  linarith

private lemma l_sq_log_div_R_le_crudeErr (hR : 3 ≤ R) :
    (l : ℝ) ^ 2 * Real.log R / R ≤ crudeErr d R l := by
  have hR1 : 1 ≤ R := by linarith
  have h1 := crudeOccSpinErr_nonneg d hR1 l
  have h2 := crudeOccReadErr_nonneg d hR1 l
  unfold crudeErr crudeKineticErr
  linarith

private lemma log_div_Rl_le_crudeErr (hR : 3 ≤ R) (hl : 1 ≤ l) :
    Real.log R / (R * (l : ℝ)) ≤ crudeErr d R l := by
  have hR_pos : 0 < R := by linarith
  have hlog : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hle : Real.log R / (R * (l : ℝ)) ≤ (l : ℝ) * Real.log R / R := by
    rw [div_le_div_iff₀ (by positivity) hR_pos]
    have hl2 : 1 ≤ (l : ℝ) ^ 2 := by nlinarith
    have hprod : 0 ≤ Real.log R * R := mul_nonneg hlog hR_pos.le
    nlinarith [mul_le_mul_of_nonneg_left hl2 hprod]
  exact hle.trans (l_log_div_R_le_crudeErr hR hl)

private lemma occ_inv_R_ld_le (hR : 3 ≤ R) {O : ℝ} (hO : 0 ≤ O) :
    (1 / (R * (l : ℝ) ^ d.toNat)) * O ≤ crudeErr d R l * (O / R ^ 2) := by
  have hR1 : 1 ≤ R := by linarith
  have hR_ne : R ≠ 0 := by linarith
  have heq : (1 / (R * (l : ℝ) ^ d.toNat)) * O = (R / (l : ℝ) ^ d.toNat) * (O / R ^ 2) := by
    field_simp
  rw [heq]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hk := crudeKineticErr_nonneg hR1 l
  have hr := crudeOccReadErr_nonneg d hR1 l
  have hlog : 0 ≤ Real.log R := Real.log_nonneg hR1
  have h2 : 0 ≤ R * Real.log R / (l : ℝ) ^ (d.toNat + 1) := by positivity
  have h3 : 0 ≤ R ^ 2 / (l : ℝ) ^ (d.toNat + 2) := by positivity
  unfold crudeErr crudeOccSpinErr
  linarith

private lemma occ_log_div_Rl_ld_le (hR : 3 ≤ R) {O : ℝ} (hO : 0 ≤ O) :
    (Real.log R / (R * (l : ℝ))) * (O / (l : ℝ) ^ d.toNat) ≤ crudeErr d R l * (O / R ^ 2) := by
  have hR1 : 1 ≤ R := by linarith
  have hR_ne : R ≠ 0 := by linarith
  have heq : (Real.log R / (R * (l : ℝ))) * (O / (l : ℝ) ^ d.toNat) =
      (R * Real.log R / (l : ℝ) ^ (d.toNat + 1)) * (O / R ^ 2) := by
    rw [pow_succ]
    field_simp
  rw [heq]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hk := crudeKineticErr_nonneg hR1 l
  have hr := crudeOccReadErr_nonneg d hR1 l
  have h1 : 0 ≤ R / (l : ℝ) ^ d.toNat := by positivity
  have h3 : 0 ≤ R ^ 2 / (l : ℝ) ^ (d.toNat + 2) := by positivity
  unfold crudeErr crudeOccSpinErr
  linarith

private lemma occ_zeta_div_l2_ld_le (hR : 3 ≤ R) (_hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1)
    {O : ℝ} (hO : 0 ≤ O) :
    (ζ / (l : ℝ) ^ 2) * (O / (l : ℝ) ^ d.toNat) ≤ crudeErr d R l * (O / R ^ 2) := by
  have hR1 : 1 ≤ R := by linarith
  have hR_ne : R ≠ 0 := by linarith
  have heq : (ζ / (l : ℝ) ^ 2) * (O / (l : ℝ) ^ d.toNat) =
      ζ * (R ^ 2 / (l : ℝ) ^ (d.toNat + 2)) * (O / R ^ 2) := by
    rw [pow_add]
    field_simp
  rw [heq]
  have h1 : ζ * (R ^ 2 / (l : ℝ) ^ (d.toNat + 2)) ≤ R ^ 2 / (l : ℝ) ^ (d.toNat + 2) :=
    mul_le_of_le_one_left (by positivity) hζ₁
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hk := crudeKineticErr_nonneg hR1 l
  have hr := crudeOccReadErr_nonneg d hR1 l
  have hlog : 0 ≤ Real.log R := Real.log_nonneg hR1
  have hs1 : 0 ≤ R / (l : ℝ) ^ d.toNat := by positivity
  have hs2 : 0 ≤ R * Real.log R / (l : ℝ) ^ (d.toNat + 1) := by positivity
  unfold crudeErr crudeOccSpinErr
  linarith

private lemma occ_zeta_div_l2d_le (hR : 3 ≤ R) (_hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1)
    {O : ℝ} (hO : 0 ≤ O) :
    (ζ / (l : ℝ) ^ (2 * d.toNat)) * O ≤ crudeErr d R l * (O / R ^ 2) := by
  have hR1 : 1 ≤ R := by linarith
  have hR_ne : R ≠ 0 := by linarith
  have heq : (ζ / (l : ℝ) ^ (2 * d.toNat)) * O =
      ζ * (R ^ 2 / (l : ℝ) ^ (2 * d.toNat)) * (O / R ^ 2) := by
    field_simp
  rw [heq]
  have h1 : ζ * (R ^ 2 / (l : ℝ) ^ (2 * d.toNat)) ≤ R ^ 2 / (l : ℝ) ^ (2 * d.toNat) :=
    mul_le_of_le_one_left (by positivity) hζ₁
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hk := crudeKineticErr_nonneg hR1 l
  have hs := crudeOccSpinErr_nonneg d hR1 l
  have hlog : 0 ≤ Real.log R := Real.log_nonneg hR1
  have hr2 : 0 ≤ R * Real.log R / (l : ℝ) ^ (2 * d.toNat - 2) := by positivity
  unfold crudeErr crudeOccReadErr
  linarith

private lemma occ_inv_R_l2d_le (hR : 3 ≤ R) {O : ℝ} (hO : 0 ≤ O) :
    (1 / (R * (l : ℝ) ^ (2 * d.toNat))) * O ≤ crudeErr d R l * (O / R ^ 2) := by
  have hR1 : 1 ≤ R := by linarith
  have hR_ne : R ≠ 0 := by linarith
  have heq : (1 / (R * (l : ℝ) ^ (2 * d.toNat))) * O =
      (R / (l : ℝ) ^ (2 * d.toNat)) * (O / R ^ 2) := by
    field_simp
  rw [heq]
  have hR_sq : R / (l : ℝ) ^ (2 * d.toNat) ≤ R ^ 2 / (l : ℝ) ^ (2 * d.toNat) :=
    div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  refine (mul_le_mul_of_nonneg_right hR_sq (by positivity)).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hk := crudeKineticErr_nonneg hR1 l
  have hs := crudeOccSpinErr_nonneg d hR1 l
  have hlog : 0 ≤ Real.log R := Real.log_nonneg hR1
  have hr2 : 0 ≤ R * Real.log R / (l : ℝ) ^ (2 * d.toNat - 2) := by positivity
  unfold crudeErr crudeOccReadErr
  linarith

private lemma occ_l2_log_div_R_l2d_le (hR : 3 ≤ R) (hl : 1 ≤ l) {O : ℝ} (hO : 0 ≤ O) :
    ((l : ℝ) ^ 2 * Real.log R / (R * (l : ℝ) ^ (2 * d.toNat))) * O ≤
      crudeErr d R l * (O / R ^ 2) := by
  have hR1 : 1 ≤ R := by linarith
  have hR_ne : R ≠ 0 := by linarith
  have hl_ne : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
  have hd2 : 2 ≤ d.toNat := dim_two_le_toNat d
  have hexp : (2 * d.toNat - 2) + 2 = 2 * d.toNat := by omega
  have hpow : (l : ℝ) ^ (2 * d.toNat) = (l : ℝ) ^ (2 * d.toNat - 2) * (l : ℝ) ^ 2 := by
    rw [← pow_add, hexp]
  have heq : ((l : ℝ) ^ 2 * Real.log R / (R * (l : ℝ) ^ (2 * d.toNat))) * O =
      (R * Real.log R / (l : ℝ) ^ (2 * d.toNat - 2)) * (O / R ^ 2) := by
    rw [hpow]
    field_simp
  rw [heq]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hk := crudeKineticErr_nonneg hR1 l
  have hs := crudeOccSpinErr_nonneg d hR1 l
  have hr1 : 0 ≤ R ^ 2 / (l : ℝ) ^ (2 * d.toNat) := by positivity
  unfold crudeErr crudeOccReadErr
  linarith

end ExponentDominance

/-! ### Bond-degree summation helpers on torus regions -/

section DegreeHelpers
variable {d : Dim} {L : ℕ} [NeZero L]

lemma bonds_swap_eq (Z : Region d L) :
    (bonds d L Z).image Prod.swap = bonds d L Z := by
  ext e
  simp only [Finset.mem_image, bonds, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨p, ⟨⟨hp1, hp2⟩, hadj⟩, rfl⟩
    exact ⟨⟨hp2, hp1⟩, hadj.symm⟩
  · rintro ⟨⟨he1, he2⟩, hadj⟩
    exact ⟨e.swap, ⟨⟨he2, he1⟩, hadj.symm⟩, Prod.swap_swap e⟩

lemma sum_bonds_swap (Z : Region d L) (g : Sites d L → Sites d L → ℝ) :
    ∑ e ∈ bonds d L Z, g e.2 e.1 = ∑ e ∈ bonds d L Z, g e.1 e.2 := by
  have h := Finset.sum_image (s := bonds d L Z)
    (f := fun e : Sites d L × Sites d L => g e.1 e.2)
    (g := Prod.swap) (fun e₁ _ e₂ _ heq => Prod.swap_injective heq)
  rw [bonds_swap_eq] at h
  exact h.symm

lemma sum_bonds_ordCost_symm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Z : Region d L) (f : TJConf (Sites d L) → H) :
    ∑ e ∈ bonds d L Z, (ordCost (stdSign _) e.1 e.2 f + ordCost (stdSign _) e.2 e.1 f) =
      2 * kinetic d Z f := by
  rw [Finset.sum_add_distrib, sum_bonds_swap Z (fun u v => ordCost (stdSign _) u v f),
    two_mul]
  rfl

lemma card_neighbors_in_le (Z : Region d L) (x : Sites d L) :
    (Z.filter fun y => (torusGraph d.toNat L).Adj x y).card ≤ 2 * d.toNat := by
  refine (Finset.card_le_card ?_).trans (torus_degLe d.toNat L x)
  intro y hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2⟩

lemma sum_bonds_fst_le (Z : Region d L) {g : Sites d L → ℝ} (hg : ∀ x ∈ Z, 0 ≤ g x) :
    ∑ e ∈ bonds d L Z, g e.1 ≤ (2 * (d.toNat : ℝ)) * ∑ x ∈ Z, g x := by
  unfold bonds
  rw [Finset.sum_filter, Finset.sum_product]
  have hrow : ∀ x ∈ Z,
      (∑ y ∈ Z, if (torusGraph d.toNat L).Adj x y then g x else 0) ≤
        (2 * (d.toNat : ℝ)) * g x := by
    intro x hx
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hdeg : (((Z.filter fun y => (torusGraph d.toNat L).Adj x y).card : ℕ) : ℝ) ≤
        2 * (d.toNat : ℝ) := by
      exact_mod_cast card_neighbors_in_le (d := d) Z x
    exact mul_le_mul_of_nonneg_right hdeg (hg x hx)
  refine (Finset.sum_le_sum hrow).trans (le_of_eq ?_)
  rw [Finset.mul_sum]

lemma sum_bonds_snd_le (Z : Region d L) {g : Sites d L → ℝ} (hg : ∀ x ∈ Z, 0 ≤ g x) :
    ∑ e ∈ bonds d L Z, g e.2 ≤ (2 * (d.toNat : ℝ)) * ∑ x ∈ Z, g x := by
  rw [show (∑ e ∈ bonds d L Z, g e.2) = ∑ e ∈ bonds d L Z, g e.1 from
    sum_bonds_swap Z (fun x _ => g x)]
  exact sum_bonds_fst_le Z hg

end DegreeHelpers

/-! ### Exact Section 8–10 Inputs and the Section 11 Crude Surface Energy `crudeQ` -/

section CrudeSetup
variable {d : Dim} {L : ℕ} [NeZero L]
variable {Ω Rd : Type} [Fintype Ω] [Fintype Rd]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Lemma 8.1(c) (`g:eq:rprob`)**: exact surface-distance and joint cell-wall probability bounds
under the random surface and cell-partition law `π : Law Ω`.
(The boundary crossing probability `ℙ(x ∈ I, y ∈ E) ≤ C_geo / (s₁ R)` for neighbors `x, y` is
derived automatically via `edge_prob_of_layer_prob`.) -/
structure SurfaceCellLaw (d : Dim) {L : ℕ} [NeZero L] {Ω : Type} [Fintype Ω]
    (π : Law Ω) (I : Ω → Region d L) (wall : Ω → Sites d L → Sites d L → Prop)
    [∀ ω, DecidableRel (wall ω)] (C_geo s₁ R : ℝ) (l : ℕ) : Prop where
  C_geo_nonneg : 0 ≤ C_geo
  wall_symm : ∀ ω, 0 < π.weight ω → ∀ x y, wall ω x y → wall ω y x
  layer_prob : ∀ x : Sites d L, ∀ r : ℕ, 1 ≤ r →
    π.mean (fun ω => if Whitney.torusDist (I ω) x = r then (1 : ℝ) else 0) ≤
      C_geo / (s₁ * R)
  wall_prob : ∀ x y : Sites d L, (torusGraph d.toNat L).Adj x y → ∀ r : ℕ, 1 ≤ r →
    π.mean (fun ω =>
      if x ∈ (I ω)ᶜ ∧ y ∈ (I ω)ᶜ ∧ Whitney.torusDist (I ω) x = r ∧ wall ω x y
      then (1 : ℝ) else 0) ≤ C_geo / (s₁ * R * (l : ℝ))

/-- **Lemma 8.2 (`g:lem:readings`)**: exact hole-distribution identity and bondwise hopping
bound for the exchange readings of `f₀` on each draw `ω`. -/
structure ReadingDecomp (d : Dim) {L : ℕ} [NeZero L] {Ω Rd : Type} [Fintype Ω] [Fintype Rd]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (π : Law Ω) (f₀ : TJConf (Sites d L) → H)
    (fRead : Ω → Rd → TJConf (Sites d L) → H) (C_read : ℝ) (l : ℕ) : Prop where
  C_read_nonneg : 0 ≤ C_read
  holes_sum : ∀ ω, 0 < π.weight ω → PreservesHoles (fRead ω) f₀
  ordCost_sum_le : ∀ ω, 0 < π.weight ω → ∀ u v : Sites d L,
    (torusGraph d.toNat L).Adj u v →
    ∑ s : Rd, ordCost (stdSign _) u v (fRead ω s) ≤
      2 * ordCost (stdSign _) u v f₀ +
        (C_read / (l : ℝ) ^ (2 * d.toNat)) * Exclusion.siteWt f₀ u

/-- Exact constants of Sections 8.4, 9.2, and 10 entering Proposition 11.1. -/
structure CrudeConsts where
  C_geo : ℝ
  C_read : ℝ
  C_free : ℝ
  C_mark : ℝ
  C_wall : ℝ
  C_edge : ℝ
  C_path : ℝ
  C_N : ℝ
  C_ang : ℝ

/-- Non-negativity of the Section 8–10 constants. -/
structure CrudeConsts.Valid (K : CrudeConsts) : Prop where
  C_geo_nn : 0 ≤ K.C_geo
  C_read_nn : 0 ≤ K.C_read
  C_free_nn : 0 ≤ K.C_free
  C_mark_nn : 0 ≤ K.C_mark
  C_wall_nn : 0 ≤ K.C_wall
  C_edge_nn : 0 ≤ K.C_edge
  C_path_nn : 0 ≤ K.C_path
  C_N_nn : 0 ≤ K.C_N
  C_ang_nn : 0 ≤ K.C_ang

/-- Local and bondwise quantities of Sections 8.4–10 for each draw `ω` and reading `s`:
* `texBond ω s x y`: `∑_{i, X̂} ∫ ‖G_ω(X̂; y) - G_ω(X̂; x)‖² dω` (term `(i)` of Section 11),
* `edgeBond ω s x y`: surface bond integral between `x ∈ I` and `y ∈ E ∩ Y` (term `(ii)`),
* `whitneyBond ω s x y`: `∑_{i, X̂} ∫ ‖(𝒮 F_ω)(X̂; y) - (𝒮 F_ω)(X̂; x)‖² dω` (Lemmas 9.2 & 10.1),
* `angleBond ω s x y`: `∑_{i, X̂} ∫ |N_ω(x) - N_ω(y)|² (𝒮 ‖F_ω(X̂; ·)‖²)(x) dω` (Lemmas 10.1 & 10.2),
* `freeCost`, `markCost`, `wallCost`: free-bond, marked-site, and wall-bond integrals (Section 8.4 & Lemma 9.2). -/
structure CrudeFields (d : Dim) (L : ℕ) (Ω Rd : Type) where
  texBond : Ω → Rd → Sites d L → Sites d L → ℝ
  edgeBond : Ω → Rd → Sites d L → Sites d L → ℝ
  whitneyBond : Ω → Rd → Sites d L → Sites d L → ℝ
  angleBond : Ω → Rd → Sites d L → Sites d L → ℝ
  freeCost : Ω → Rd → Sites d L → Sites d L → ℝ
  markCost : Ω → Rd → Sites d L → ℝ
  wallCost : Ω → Rd → Sites d L → Sites d L → ℝ

/-- **Section 11 near-surface energy `q_Y` (`crudeQ`)**, summed over the readings `s : Rd`:
`(i)` exterior texture-gradient bonds in `E = (I ω)ᶜ` starting in `{x ∈ E ∩ Y : r(x) ≤ 4 ζ R}`,
`(ii)` surface bonds between `x ∈ I ω` and `y ∈ (I ω)ᶜ ∩ Y`, and
`(iii)` `R⁻²` times the number of holes in `{x ∈ E ∩ Y : r(x) ≤ 5 ζ R}`. -/
def crudeQ (d : Dim) {L : ℕ} [NeZero L] {Ω Rd : Type} [Fintype Rd]
    {H : Type} [NormedAddCommGroup H]
    (I : Ω → Region d L) (Y : Region d L) (ζ R : ℝ)
    (F : CrudeFields d L Ω Rd)
    (fRead : Ω → Rd → TJConf (Sites d L) → H) (ω : Ω) : ℝ :=
  (∑ s : Rd, ∑ e ∈ nearSurfaceBonds d L (I ω) Y (4 * ζ * R), F.texBond ω s e.1 e.2) +
  (∑ s : Rd, ∑ e ∈ boundaryBondsIn d L (I ω) Y, F.edgeBond ω s e.1 e.2) +
  (∑ s : Rd, occupation d (crudeLayer d (I ω) Y (5 * ζ * R)) (fRead ω s) / R ^ 2)

/-- Exact statements of the Section 8.4, Section 9.2, and Section 10 estimates entering
Proposition 11.1 (`g:prop:crude`):
* `free_le`, `mark_le`, `wall_le`, `edge_le`: Section 8.4 spin-label inequalities (free bonds,
  Lemma 8.3 `g:lem:marks`, Lemma 8.4 `g:lem:walls`, and Lemma 8.5 `g:lem:edge` including the
  two-hole fallback of Section 11 `(ii)`).
* `paths_le`: Lemma 9.2 (`g:lem:paths`) for subsets `E₁ ⊆ (I ω)ᶜ`, summing over bonds and sites
  within distance `C_path * b` of `E₁` (`withinWhitney`).
* `gradG_le`: Lemma 10.1 (`g:eq:gradG`, proved concretely in `sum_texture_grad_sq_le`).
* `angles_mean_le`: the mean angle bound of Lemma 10.2 with both endpoints
  in a one-step enlargement. The enlargement accounts for bonds leaving the original layer. -/
structure CrudeSectionInputs (d : Dim) {L : ℕ} [NeZero L]
    {Ω Rd : Type} [Fintype Ω] [Fintype Rd]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (π : Law Ω) (I : Ω → Region d L) (wall : Ω → Sites d L → Sites d L → Prop)
    [∀ ω, DecidableRel (wall ω)]
    (Y : Region d L) (K : CrudeConsts) (ς ζ s₁ R : ℝ) (kc l : ℕ)
    (F : CrudeFields d L Ω Rd)
    (f₀ : TJConf (Sites d L) → H)
    (fRead : Ω → Rd → TJConf (Sites d L) → H) : Prop where
  whitneyBond_nonneg : ∀ ω, 0 < π.weight ω → ∀ s x y, 0 ≤ F.whitneyBond ω s x y
  free_le : ∀ ω, 0 < π.weight ω → ∀ s, ∀ e ∈ bonds d L (I ω)ᶜ,
    F.freeCost ω s e.1 e.2 ≤
      K.C_free * (ordCost (stdSign _) e.1 e.2 (fRead ω s) +
        ordCost (stdSign _) e.2 e.1 (fRead ω s))
  mark_le : ∀ ω, 0 < π.weight ω → ∀ s, ∀ x ∈ (I ω)ᶜ,
    F.markCost ω s x ≤ K.C_mark * sigmaAt d l x (fRead ω s)
  wall_le : ∀ ω, 0 < π.weight ω → ∀ s, ∀ e ∈ bonds d L (I ω)ᶜ, wall ω e.1 e.2 →
    F.wallCost ω s e.1 e.2 ≤
      K.C_wall * (ordCost (stdSign _) e.1 e.2 (fRead ω s) +
        ordCost (stdSign _) e.2 e.1 (fRead ω s) +
        Exclusion.siteWt (fRead ω s) e.1 / (l : ℝ) ^ d.toNat +
        sigmaAt d l e.1 (fRead ω s) + sigmaAt d l e.2 (fRead ω s))
  edge_le : ∀ ω, 0 < π.weight ω → ∀ s, ∀ e ∈ boundaryBondsIn d L (I ω) Y,
    F.edgeBond ω s e.1 e.2 ≤
      K.C_edge * (ordCost (stdSign _) e.1 e.2 (fRead ω s) +
        ordCost (stdSign _) e.2 e.1 (fRead ω s) +
        Exclusion.siteWt (fRead ω s) e.1 / (l : ℝ) ^ d.toNat +
        Exclusion.siteWt (fRead ω s) e.2 / (l : ℝ) ^ d.toNat +
        sigmaAt d l e.1 (fRead ω s) + sigmaAt d l e.2 (fRead ω s))
  paths_le : ∀ ω, 0 < π.weight ω → (I ω).Nonempty → ∀ s, ∀ E₁ : Region d L, E₁ ⊆ (I ω)ᶜ →
    let near := withinWhitney d ς kc (I ω) K.C_path E₁
    ∑ e ∈ bonds d L E₁, F.whitneyBond ω s e.1 e.2 ≤
      K.C_path *
        ((∑ e ∈ (bonds d L (I ω)ᶜ).filter (fun e => near e.1 ∧ near e.2),
            F.freeCost ω s e.1 e.2) +
          (∑ x ∈ (I ω)ᶜ.filter near,
            (1 / Whitney.whitneyScale ς kc (I ω) x) * F.markCost ω s x) +
          (∑ e ∈ (bonds d L (I ω)ᶜ).filter (fun e => wall ω e.1 e.2 ∧ near e.1),
            (1 / Whitney.whitneyScale ς kc (I ω) e.1 + 1 / (l : ℝ)) * F.wallCost ω s e.1 e.2))
  gradG_le : ∀ ω, 0 < π.weight ω → ∀ s,
    let B := nearSurfaceBonds d L (I ω) Y (4 * ζ * R)
    ∑ e ∈ B, F.texBond ω s e.1 e.2 ≤
      2 * (∑ e ∈ B, F.whitneyBond ω s e.1 e.2) +
        K.C_N * (∑ e ∈ B, F.angleBond ω s e.1 e.2)
  -- Both endpoints are taken in the layer enlarged by a single lattice step.
  -- This includes all oriented bonds counted in term (i).
  angle_nonneg : ∀ ω, 0 < π.weight ω → ∀ s x y, 0 ≤ F.angleBond ω s x y
  angles_mean_le :
    let Ystar := thicken d (ζ * R) Y
    π.mean (fun ω => ∑ s : Rd, ∑ e ∈ bonds d L (crudeLayer d (I ω) (thicken d 1 Y) (4 * ζ * R + 1)),
        F.angleBond ω s e.1 e.2) ≤
      (K.C_ang / s₁) *
        (ζ * (kinetic d Ystar f₀ +
          (1+K.C_read) * (occupation d Ystar f₀ / (l : ℝ) ^ (2 * d.toNat))) +
          (Real.log R / (R * (l : ℝ))) *
            (occupation d Ystar f₀ / (l : ℝ) ^ d.toNat +
              (l : ℝ) ^ 2 * (kinetic d Ystar f₀ +
                (1+K.C_read) * (occupation d Ystar f₀ / (l : ℝ) ^ (2 * d.toNat)))))

/-- Helper showing that the literal asymmetric Lemma 8.5 (`g:lem:edge`) bound on `x, y ∉ X̂`
plus the `x ∈ X̂` / `y ∈ X̂` two-hole weight (`≤ closeHoleWt d (4 * l) x`) satisfies `edge_le`
with constant `max 2 C + 1`. -/
lemma edge_bound_of_lemma_8_5 {C : ℝ} (_hC : 0 ≤ C) {l : ℕ} (hl : 1 ≤ l)
    {x y : Sites d L} (hadj : (torusGraph d.toNat L).Adj x y)
    (f : TJConf (Sites d L) → H) {val : ℝ}
    (h : val ≤ 2 * (ordCost (stdSign _) x y f + ordCost (stdSign _) y x f) +
      C * (Exclusion.siteWt f x / (l : ℝ) ^ d.toNat + sigmaAt d l x f) +
      ∑ η, if η x = none ∧ η y = none then ‖f η‖ ^ 2 else 0) :
    val ≤ (max 2 C + 1) * (ordCost (stdSign _) x y f + ordCost (stdSign _) y x f +
      Exclusion.siteWt f x / (l : ℝ) ^ d.toNat +
      Exclusion.siteWt f y / (l : ℝ) ^ d.toNat +
      sigmaAt d l x f + sigmaAt d l y f) := by
  have htwo : (∑ η, if η x = none ∧ η y = none then ‖f η‖ ^ 2 else 0) ≤ sigmaAt d l x f := by
    have hclose : (∑ η, if η x = none ∧ η y = none then ‖f η‖ ^ 2 else 0) ≤
        closeHoleWt d (4 * l) x f := by
      unfold closeHoleWt
      refine Finset.sum_le_sum fun η _ => ?_
      by_cases hxy : η x = none ∧ η y = none
      · rw [ite_eq_left hxy]
        have hcond : η x = none ∧ ∃ z ∈ holes η, z ≠ x ∧ torusMaxDist x z ≤ 4 * l :=
          ⟨hxy.1, y, Exclusion.mem_holes.mpr hxy.2, hadj.1.symm,
            by rw [Whitney.torusMaxDist_of_adj hadj]; omega⟩
        rw [ite_eq_left hcond]
      · rw [ite_eq_right hxy]
        split <;> positivity
    refine hclose.trans ?_
    unfold sigmaAt
    have hs1 : 0 ≤ (1 / (l : ℝ) ^ d.toNat) *
        (∑ y' ∈ thicken d 1 {x}, ∑ p ∈ thicken d (4 * (l : ℝ)) {x},
          singletIn y' p (fun η => η x = none) f) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => singletIn_nonneg _ _ _ f)
    have hs2 : 0 ≤ (1 / (l : ℝ) ^ (2 * d.toNat)) *
        (∑ p ∈ thicken d (4 * (l : ℝ)) {x}, ∑ p' ∈ thicken d (4 * (l : ℝ)) {x},
          singletIn p p' (fun η => η x = none) f) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => singletIn_nonneg _ _ _ f)
    linarith
  have hc2 : (2 : ℝ) ≤ max 2 C + 1 := by linarith [le_max_left (2 : ℝ) C]
  have hcC : C + 1 ≤ max 2 C + 1 := by linarith [le_max_right (2 : ℝ) C]
  have h1 := Plaquette.ordCost_nonneg (stdSign _) x y f
  have h2 := Plaquette.ordCost_nonneg (stdSign _) y x f
  have h3 : 0 ≤ Exclusion.siteWt f x / (l : ℝ) ^ d.toNat :=
    div_nonneg (siteWt_nonneg f x) (by positivity)
  have h4 : 0 ≤ Exclusion.siteWt f y / (l : ℝ) ^ d.toNat :=
    div_nonneg (siteWt_nonneg f y) (by positivity)
  have h5 := sigmaAt_nonneg (d := d) l x f
  have h6 := sigmaAt_nonneg (d := d) l y f
  nlinarith
/-- The cost of exchange readings multiplies only terms that vanish with the mesh. -/
private lemma crude_budget {ζ ε c k n : ℝ} (hz : 0 ≤ ζ) (he : 0 ≤ ε) (hc : 0 ≤ c)
    (hk : 0 ≤ k) (hn : 0 ≤ n) :
    let B := (ζ + (1 + c) * ε) * (k + n)
    (ζ + ε) * k ≤ B ∧ ε * n ≤ B ∧ c * (ε * n) ≤ B := by
  intro B
  have h₁ : ζ + ε ≤ ζ + (1 + c) * ε := by nlinarith
  have h₂ : ε ≤ ζ + (1 + c) * ε := by linarith
  have h₃ : c * ε ≤ ζ + (1 + c) * ε := by linarith
  refine ⟨mul_le_mul h₁ (le_add_of_nonneg_right hn) hk (by positivity),
    mul_le_mul h₂ (le_add_of_nonneg_left hk) hn (by positivity), ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul h₃ (le_add_of_nonneg_left hk) hn (by positivity)

end CrudeSetup

/-! ### Component-by-component probabilistic bounds in general dimension `d : Dim` -/

section ComponentBounds
variable {d : Dim} {L : ℕ} [NeZero L]
variable {Ω Rd : Type} [Fintype Ω] [Fintype Rd]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Term `(iii)` of Section 11** (near-surface holes in `{x ∈ E ∩ Y : r(x) ≤ 5 ζ R}`). -/
theorem crude_term_iii_mean_le
    (π : Law Ω) (I : Ω → Region d L) (wall : Ω → Sites d L → Sites d L → Prop)
    [∀ ω, DecidableRel (wall ω)]
    (Y : Region d L) {C_geo C_read s₁ ζ R : ℝ} {l : ℕ}
    (hs₁ : 0 < s₁) (hζ₀ : 0 < ζ) (hR : 3 ≤ R)
    {f₀ : TJConf (Sites d L) → H} {fRead : Ω → Rd → TJConf (Sites d L) → H}
    (hgeo : SurfaceCellLaw d π I wall C_geo s₁ R l)
    (hread : ReadingDecomp d π f₀ fRead C_read l) :
    let Ystar := thicken d (ζ * R) Y
    π.mean (fun ω => ∑ s : Rd,
        occupation d (crudeLayer d (I ω) Y (5 * ζ * R)) (fRead ω s) / R ^ 2) ≤
      (5 * C_geo / s₁) * (ζ + crudeErr d R l) *
        (kinetic d Ystar f₀ + occupation d Ystar f₀ / R ^ 2) := by
  intro Ystar
  have hR_pos : 0 < R := by linarith
  have hm_nn : 0 ≤ 5 * ζ * R := by positivity
  have hpt : ∀ ω, 0 < π.weight ω →
      (∑ s : Rd, occupation d (crudeLayer d (I ω) Y (5 * ζ * R)) (fRead ω s) / R ^ 2) =
        (1 / R ^ 2) * ∑ x ∈ Y,
          (if x ∈ crudeLayer d (I ω) Y (5 * ζ * R) then (1 : ℝ) else 0) *
            Exclusion.siteWt f₀ x := by
    intro ω hω
    simp_rw [div_eq_inv_mul]
    rw [← Finset.mul_sum, sum_readings_occupation (hread.holes_sum ω hω),
      occupation_eq_sum_siteWt, mul_one]
    congr 1
    rw [← Finset.sum_subset (crudeLayer_subset_right (I ω) Y (5 * ζ * R))]
    · refine Finset.sum_congr rfl fun x hx => by rw [ite_eq_left hx, one_mul]
    · intro x _ hnot; rw [ite_eq_right hnot, zero_mul]
  refine (π.mean_le fun ω hω => (hpt ω hω).le).trans ?_
  rw [π.mean_scale, π.mean_sum]
  have hx_le : ∀ x ∈ Y,
      π.mean (fun ω => (if x ∈ crudeLayer d (I ω) Y (5 * ζ * R) then (1 : ℝ) else 0) *
        Exclusion.siteWt f₀ x) ≤
      ((5 * C_geo / s₁) * ζ) * Exclusion.siteWt f₀ x := by
    intro x _
    have hcomm : (fun ω => (if x ∈ crudeLayer d (I ω) Y (5 * ζ * R) then (1 : ℝ) else 0) *
        Exclusion.siteWt f₀ x) =
      (fun ω => Exclusion.siteWt f₀ x *
        (if x ∈ crudeLayer d (I ω) Y (5 * ζ * R) then (1 : ℝ) else 0)) :=
      funext fun _ => mul_comm _ _
    rw [hcomm, π.mean_scale, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (siteWt_nonneg f₀ x)
    have hlayer := mean_mem_crudeLayer_le π I Y hgeo.C_geo_nonneg hs₁ hR_pos hm_nn
      (hgeo.layer_prob x)
    have hsimp : C_geo * (5 * ζ * R) / (s₁ * R) = (5 * C_geo / s₁) * ζ := by
      field_simp
    rwa [hsimp] at hlayer
  have hY_sub : Y ⊆ Ystar := self_subset_thicken (by positivity) Y
  have hO_le : occupation d Y f₀ ≤ occupation d Ystar f₀ := occupation_mono hY_sub f₀
  have hK_nn := kinetic_nonneg d Ystar f₀
  have hO_nn := occupation_nonneg d Ystar f₀
  have herr_nn := crudeErr_nonneg d (by linarith : (1 : ℝ) ≤ R) l
  calc
    (1 / R ^ 2) * ∑ x ∈ Y, π.mean (fun ω =>
        (if x ∈ crudeLayer d (I ω) Y (5 * ζ * R) then (1 : ℝ) else 0) * Exclusion.siteWt f₀ x)
      ≤ (1 / R ^ 2) * ∑ x ∈ Y, ((5 * C_geo / s₁) * ζ) * Exclusion.siteWt f₀ x :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hx_le) (by positivity)
    _ = (5 * C_geo / s₁) * ζ * (occupation d Y f₀ / R ^ 2) := by
        rw [← Finset.mul_sum, ← occupation_eq_sum_siteWt]
        ring
    _ ≤ (5 * C_geo / s₁) * ζ * (occupation d Ystar f₀ / R ^ 2) := by
        have := hgeo.C_geo_nonneg
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hO_le (by positivity)) (by positivity)
    _ ≤ (5 * C_geo / s₁) * (ζ + crudeErr d R l) *
          (kinetic d Ystar f₀ + occupation d Ystar f₀ / R ^ 2) := by
        have hC0 : 0 ≤ 5 * C_geo / s₁ := by have := hgeo.C_geo_nonneg; positivity
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)) hC0

/-- **Conversion of Lemma 10.2 (`g:lem:angles`)** into the uniform Proposition 11.1 majorant. -/
theorem crude_angle_rhs_le {C_read C_ang s₁ ζ R : ℝ} {l : ℕ}
    (hCr : 0 ≤ C_read) (hC_ang : 0 ≤ C_ang) (hs₁ : 0 < s₁) (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1)
    (hR : 3 ≤ R) (hl : 1 ≤ l) (Ystar : Region d L) (f₀ : TJConf (Sites d L) → H) :
    (C_ang / s₁) *
      (ζ * (kinetic d Ystar f₀ + (1+C_read) * (occupation d Ystar f₀ / (l : ℝ) ^ (2 * d.toNat))) +
        (Real.log R / (R * (l : ℝ))) *
          (occupation d Ystar f₀ / (l : ℝ) ^ d.toNat +
            (l : ℝ) ^ 2 * (kinetic d Ystar f₀ +
              (1+C_read) * (occupation d Ystar f₀ / (l : ℝ) ^ (2 * d.toNat))))) ≤
    (3 * C_ang / s₁) * (ζ + (1+C_read) * crudeErr d R l) *
      (kinetic d Ystar f₀ + occupation d Ystar f₀ / R ^ 2) := by
  set K₀ := kinetic d Ystar f₀
  set O₀ := occupation d Ystar f₀
  have hK_nn : 0 ≤ K₀ := kinetic_nonneg d Ystar f₀
  have hO_nn : 0 ≤ O₀ := occupation_nonneg d Ystar f₀
  have herr_nn : 0 ≤ crudeErr d R l := crudeErr_nonneg d (by linarith : (1 : ℝ) ≤ R) l
  have h1 : ζ * (O₀ / (l : ℝ) ^ (2 * d.toNat)) ≤ crudeErr d R l * (O₀ / R ^ 2) := by
    rw [show ζ * (O₀ / (l : ℝ) ^ (2 * d.toNat)) = (ζ / (l : ℝ) ^ (2 * d.toNat)) * O₀ by ring]
    exact occ_zeta_div_l2d_le (d := d) (l := l) hR hζ₀ hζ₁ hO_nn
  have h2 : (Real.log R / (R * (l : ℝ))) * (O₀ / (l : ℝ) ^ d.toNat) ≤
      crudeErr d R l * (O₀ / R ^ 2) :=
    occ_log_div_Rl_ld_le (d := d) hR hO_nn
  have h3 : (Real.log R / (R * (l : ℝ))) * ((l : ℝ) ^ 2 * K₀) ≤ crudeErr d R l * K₀ := by
    have hl_ne : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
    have heq : (Real.log R / (R * (l : ℝ))) * ((l : ℝ) ^ 2 * K₀) =
        ((l : ℝ) * Real.log R / R) * K₀ := by
      field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_right (l_log_div_R_le_crudeErr hR hl) hK_nn
  have h4 : (Real.log R / (R * (l:ℝ))) *
      ((l:ℝ)^2 * (O₀ / (l:ℝ)^(2*d.toNat))) ≤ crudeErr d R l * (O₀/R^2) := by
    have hl1 : (1:ℝ) ≤ (l:ℝ) := by exact_mod_cast hl
    have hp : 0 < (l:ℝ) := by linarith
    have hlog : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
    have hr : 0 < R := by linarith
    rw [show (Real.log R / (R * (l:ℝ))) * ((l:ℝ)^2 * (O₀ / (l:ℝ)^(2*d.toNat))) =
      ((l:ℝ) * Real.log R / (R * (l:ℝ)^(2*d.toNat))) * O₀ by field_simp]
    refine le_trans ?_ (occ_l2_log_div_R_l2d_le hR hl hO_nn)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by nlinarith) hlog) (by positivity)) hO_nn
  let e := (1+C_read) * crudeErr d R l
  have he : crudeErr d R l ≤ e := le_mul_of_one_le_left herr_nn (by linarith)
  have hn : 0 ≤ O₀/R^2 := by positivity
  have h1' := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1+C_read)
  have h4' := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 1+C_read)
  have h2' := h2.trans (mul_le_mul_of_nonneg_right he hn)
  have h3' := h3.trans (mul_le_mul_of_nonneg_right he hK_nn)
  have hinner : ζ * (K₀ + (1+C_read) * (O₀ / (l:ℝ)^(2*d.toNat))) +
      (Real.log R / (R * (l:ℝ))) * (O₀ / (l:ℝ)^d.toNat +
        (l:ℝ)^2 * (K₀ + (1+C_read) * (O₀ / (l:ℝ)^(2*d.toNat)))) ≤
      3 * (ζ + e) * (K₀ + O₀/R^2) := by
    have hsk := mul_nonneg hζ₀.le hK_nn
    have hso := mul_nonneg hζ₀.le hn
    have hek := mul_nonneg (herr_nn.trans he) hK_nn
    unfold e at h2' h3' hek ⊢
    linarith only [h1',h4',h2',h3',hsk,hso,hek]
  exact (mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ C_ang / s₁)).trans_eq
    (by unfold e; ring)

/-- **Term `(ii)` of Section 11** (surface/edge bonds between `I ω` and `(I ω)ᶜ ∩ Y`). -/
theorem crude_term_ii_mean_le
    (π : Law Ω) (I : Ω → Region d L) (wall : Ω → Sites d L → Sites d L → Prop)
    [∀ ω, DecidableRel (wall ω)]
    (Y : Region d L) {C_geo C_read C_edge s₁ ζ R : ℝ} {l : ℕ}
    (hC_edge : 0 ≤ C_edge) (hs₁ : 0 < s₁) (hζ₀ : 0 < ζ) (hR : 3 ≤ R) (hl : 1 ≤ l)
    (hL : 96 * (d.toNat * l) + 8 * l + 6 < L)
    (hY1_sub : thicken d 1 Y ⊆ thicken d (ζ * R) Y)
    (hbig_Y1 : thicken d (sigmaRadius d * (l : ℝ)) (thicken d 1 Y) ⊆ thicken d (ζ * R) Y)
    {edgeBond : Ω → Rd → Sites d L → Sites d L → ℝ}
    {f₀ : TJConf (Sites d L) → H} {fRead : Ω → Rd → TJConf (Sites d L) → H}
    (hgeo : SurfaceCellLaw d π I wall C_geo s₁ R l)
    (hread : ReadingDecomp d π f₀ fRead C_read l)
    (hedge : ∀ ω, 0 < π.weight ω → ∀ s, ∀ e ∈ boundaryBondsIn d L (I ω) Y,
      edgeBond ω s e.1 e.2 ≤
        C_edge * (ordCost (stdSign _) e.1 e.2 (fRead ω s) +
          ordCost (stdSign _) e.2 e.1 (fRead ω s) +
          Exclusion.siteWt (fRead ω s) e.1 / (l : ℝ) ^ d.toNat +
          Exclusion.siteWt (fRead ω s) e.2 / (l : ℝ) ^ d.toNat +
          sigmaAt d l e.1 (fRead ω s) + sigmaAt d l e.2 (fRead ω s))) :
    let Ystar := thicken d (ζ * R) Y
    let c_ii := C_edge * C_geo *
      (4 + 4 * (d.toNat : ℝ) * 2 +
        4 * (d.toNat : ℝ) * sigmaConst d * (3))
    π.mean (fun ω => ∑ s : Rd, ∑ e ∈ boundaryBondsIn d L (I ω) Y, edgeBond ω s e.1 e.2) ≤
      (c_ii / s₁) * (ζ + (1 + C_read) * crudeErr d R l) *
        (kinetic d Ystar f₀ + occupation d Ystar f₀ / R ^ 2) := by
  intro Ystar c_ii
  set Z := thicken d 1 Y
  set K₀ := kinetic d Ystar f₀
  set O₀ := occupation d Ystar f₀
  have hK_nn : 0 ≤ K₀ := kinetic_nonneg d Ystar f₀
  have hO_nn : 0 ≤ O₀ := occupation_nonneg d Ystar f₀
  have hKZ : kinetic d Z f₀ ≤ K₀ := kinetic_mono hY1_sub f₀
  have hOZ : occupation d Z f₀ ≤ O₀ := occupation_mono hY1_sub f₀
  have hK_big : kinetic d (thicken d (sigmaRadius d * (l : ℝ)) Z) f₀ ≤ K₀ :=
    kinetic_mono hbig_Y1 f₀
  have hO_big : occupation d (thicken d (sigmaRadius d * (l : ℝ)) Z) f₀ ≤ O₀ :=
    occupation_mono hbig_Y1 f₀
  let indE : Ω → Sites d L × Sites d L → ℝ := fun ω e =>
    if e.1 ∈ I ω ∧ e.2 ∈ (I ω)ᶜ then 1 else 0
  have hbnd_sub : ∀ ω, boundaryBondsIn d L (I ω) Y ⊆ bonds d L Z := by
    intro ω e he
    rcases Finset.mem_filter.mp he with ⟨hb, he2Y⟩
    rcases Finset.mem_filter.mp hb with ⟨_, hadj⟩
    have he2Z : e.2 ∈ Z := self_subset_thicken zero_le_one Y he2Y
    have he1Z : e.1 ∈ Z := Finset.mem_filter.mpr
      ⟨Finset.mem_univ e.1, e.2, he2Y, by rw [Whitney.torusMaxDist_of_adj hadj]; norm_num⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he1Z, he2Z⟩, hadj⟩
  have hind_mean : ∀ e ∈ bonds d L Z, π.mean (fun ω => indE ω e) ≤ C_geo / (s₁ * R) := by
    intro e he
    exact edge_prob_of_layer_prob π I (Finset.mem_filter.mp he).2 (hgeo.layer_prob e.2 1 le_rfl)
  let W_site : Ω → Sites d L → ℝ := fun ω x =>
    ∑ y ∈ Z.filter (fun y => (torusGraph d.toNat L).Adj x y),
      (indE ω (x, y) + indE ω (y, x))
  have hW_nn : ∀ ω, 0 < π.weight ω → ∀ x ∈ Z, 0 ≤ W_site ω x := fun ω _ x _ =>
    Finset.sum_nonneg fun _ _ => add_nonneg (by dsimp [indE]; split <;> positivity)
      (by dsimp [indE]; split <;> positivity)
  have hW_mean : ∀ x ∈ Z, π.mean (fun ω => W_site ω x) ≤
      4 * (d.toNat : ℝ) * (C_geo / (s₁ * R)) := by
    intro x hx
    rw [π.mean_sum]
    have hterm : ∀ y ∈ Z.filter (fun y => (torusGraph d.toNat L).Adj x y),
        π.mean (fun ω => indE ω (x, y) + indE ω (y, x)) ≤ 2 * (C_geo / (s₁ * R)) := by
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyZ, hadj⟩
      rw [π.mean_add]
      have h1 := edge_prob_of_layer_prob π I hadj (hgeo.layer_prob y 1 le_rfl)
      have h2 := edge_prob_of_layer_prob π I hadj.symm (hgeo.layer_prob x 1 le_rfl)
      linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hdeg : (((Z.filter fun y => (torusGraph d.toNat L).Adj x y).card : ℕ) : ℝ) ≤
        2 * (d.toNat : ℝ) := by
      exact_mod_cast card_neighbors_in_le (d := d) Z x
    have hC0 : 0 ≤ C_geo / (s₁ * R) := by
      have := hgeo.C_geo_nonneg; have : 0 < R := by linarith
      positivity
    nlinarith
  have hbond_to_site : ∀ (ω : Ω) (g : Sites d L → ℝ),
      ∑ e ∈ bonds d L Z, indE ω e * (g e.1 + g e.2) = ∑ x ∈ Z, W_site ω x * g x := by
    intro ω g
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib,
      show (∑ e ∈ bonds d L Z, indE ω e * g e.2) = ∑ e ∈ bonds d L Z, indE ω e.swap * g e.1 from
        sum_bonds_swap Z (fun x y => indE ω (y, x) * g x),
      ← Finset.sum_add_distrib]
    unfold bonds W_site
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with hadj
    · dsimp only [Prod.swap]; ring
    · simp
  have hpt_draw : ∀ ω, 0 < π.weight ω →
      ∑ s : Rd, ∑ e ∈ boundaryBondsIn d L (I ω) Y, edgeBond ω s e.1 e.2 ≤
        C_edge *
          ((∑ e ∈ bonds d L Z, indE ω e *
              (2 * (ordCost (stdSign _) e.1 e.2 f₀ + ordCost (stdSign _) e.2 e.1 f₀))) +
            (∑ x ∈ Z, W_site ω x *
              ((C_read / (l : ℝ) ^ (2 * d.toNat) + 1 / (l : ℝ) ^ d.toNat) *
                Exclusion.siteWt f₀ x)) +
            (∑ x ∈ Z, W_site ω x * ∑ s : Rd, sigmaAt d l x (fRead ω s))) := by
    intro ω hω
    rw [Finset.sum_comm]
    have heach_e : ∀ e ∈ boundaryBondsIn d L (I ω) Y,
        ∑ s : Rd, edgeBond ω s e.1 e.2 ≤
          C_edge *
            (2 * (ordCost (stdSign _) e.1 e.2 f₀ + ordCost (stdSign _) e.2 e.1 f₀) +
              ((C_read / (l : ℝ) ^ (2 * d.toNat) + 1 / (l : ℝ) ^ d.toNat) *
                (Exclusion.siteWt f₀ e.1 + Exclusion.siteWt f₀ e.2)) +
              ((∑ s : Rd, sigmaAt d l e.1 (fRead ω s)) +
                (∑ s : Rd, sigmaAt d l e.2 (fRead ω s)))) := by
      intro e he
      have hadj : (torusGraph d.toNat L).Adj e.1 e.2 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      refine (Finset.sum_le_sum fun s _ => hedge ω hω s e he).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hC_edge
      simp only [Finset.sum_add_distrib, ← Finset.sum_div,
        sum_readings_siteWt (hread.holes_sum ω hω)]
      have ho1 := hread.ordCost_sum_le ω hω e.1 e.2 hadj
      have ho2 := hread.ordCost_sum_le ω hω e.2 e.1 hadj.symm
      ring_nf at ho1 ho2 ⊢
      linarith
    refine (Finset.sum_le_sum heach_e).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hC_edge
    have hlift : ∑ e ∈ boundaryBondsIn d L (I ω) Y,
        (2 * (ordCost (stdSign _) e.1 e.2 f₀ + ordCost (stdSign _) e.2 e.1 f₀) +
          ((C_read / (l : ℝ) ^ (2 * d.toNat) + 1 / (l : ℝ) ^ d.toNat) *
            (Exclusion.siteWt f₀ e.1 + Exclusion.siteWt f₀ e.2)) +
          ((∑ s : Rd, sigmaAt d l e.1 (fRead ω s)) +
            (∑ s : Rd, sigmaAt d l e.2 (fRead ω s)))) ≤
        ∑ e ∈ bonds d L Z, indE ω e *
          (2 * (ordCost (stdSign _) e.1 e.2 f₀ + ordCost (stdSign _) e.2 e.1 f₀) +
            ((C_read / (l : ℝ) ^ (2 * d.toNat) + 1 / (l : ℝ) ^ d.toNat) *
              (Exclusion.siteWt f₀ e.1 + Exclusion.siteWt f₀ e.2)) +
            ((∑ s : Rd, sigmaAt d l e.1 (fRead ω s)) +
              (∑ s : Rd, sigmaAt d l e.2 (fRead ω s)))) := by
      have hcongr : ∀ e ∈ boundaryBondsIn d L (I ω) Y, indE ω e = 1 := by
        intro e he
        rcases Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1 with
          ⟨h1, h2⟩
        exact ite_eq_left ⟨h1, h2⟩
      rw [show (∑ e ∈ boundaryBondsIn d L (I ω) Y, _) =
          ∑ e ∈ boundaryBondsIn d L (I ω) Y, indE ω e * _ from
        Finset.sum_congr rfl fun e he => by rw [hcongr e he, one_mul]]
      refine Finset.sum_le_sum_of_subset_of_nonneg (hbnd_sub ω) fun e _ _ => ?_
      refine mul_nonneg (by dsimp [indE]; split <;> positivity) ?_
      have := hread.C_read_nonneg
      have := Plaquette.ordCost_nonneg (stdSign _) e.1 e.2 f₀
      have := Plaquette.ordCost_nonneg (stdSign _) e.2 e.1 f₀
      have := siteWt_nonneg f₀ e.1
      have := siteWt_nonneg f₀ e.2
      have : 0 ≤ ∑ s : Rd, sigmaAt d l e.1 (fRead ω s) :=
        Finset.sum_nonneg fun _ _ => sigmaAt_nonneg l e.1 _
      have : 0 ≤ ∑ s : Rd, sigmaAt d l e.2 (fRead ω s) :=
        Finset.sum_nonneg fun _ _ => sigmaAt_nonneg l e.2 _
      positivity
    refine hlift.trans (le_of_eq ?_)
    have hsplit3 : ∀ u a b c : ℝ, u * (a + b + c) = u * a + u * b + u * c :=
      fun _ _ _ _ => by ring
    simp_rw [hsplit3]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1
      have hrew : ∑ e ∈ bonds d L Z,
          indE ω e * ((C_read / (l : ℝ) ^ (2 * d.toNat) + 1 / (l : ℝ) ^ d.toNat) *
            (Exclusion.siteWt f₀ e.1 + Exclusion.siteWt f₀ e.2)) =
          ∑ e ∈ bonds d L Z, indE ω e *
            (((C_read / (l : ℝ) ^ (2 * d.toNat) + 1 / (l : ℝ) ^ d.toNat) *
                Exclusion.siteWt f₀ e.1) +
              ((C_read / (l : ℝ) ^ (2 * d.toNat) + 1 / (l : ℝ) ^ d.toNat) *
                Exclusion.siteWt f₀ e.2)) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew]
      exact hbond_to_site ω
        (fun x => (C_read / (l : ℝ) ^ (2 * d.toNat) + 1 / (l : ℝ) ^ d.toNat) *
          Exclusion.siteWt f₀ x)
    · exact hbond_to_site ω (fun x => ∑ s : Rd, sigmaAt d l x (fRead ω s))
  refine (π.mean_le hpt_draw).trans ?_
  rw [π.mean_scale, π.mean_add, π.mean_add]
  have hR_pos : 0 < R := by linarith
  have hM_site : 0 ≤ 4 * (d.toNat : ℝ) * (C_geo / (s₁ * R)) := by
    have := hgeo.C_geo_nonneg; positivity
  have hm1 : π.mean (fun ω => ∑ e ∈ bonds d L Z, indE ω e *
      (2 * (ordCost (stdSign _) e.1 e.2 f₀ + ordCost (stdSign _) e.2 e.1 f₀))) ≤
      4 * (C_geo / (s₁ * R)) * K₀ := by
    rw [π.mean_sum]
    have he : ∀ e ∈ bonds d L Z,
        π.mean (fun ω => indE ω e *
          (2 * (ordCost (stdSign _) e.1 e.2 f₀ + ordCost (stdSign _) e.2 e.1 f₀))) ≤
        (C_geo / (s₁ * R)) *
          (2 * (ordCost (stdSign _) e.1 e.2 f₀ + ordCost (stdSign _) e.2 e.1 f₀)) := by
      intro e he
      simp_rw [mul_comm (indE _ e)]
      rw [π.mean_scale, mul_comm]
      have h1 := Plaquette.ordCost_nonneg (stdSign _) e.1 e.2 f₀
      have h2 := Plaquette.ordCost_nonneg (stdSign _) e.2 e.1 f₀
      exact mul_le_mul_of_nonneg_right (hind_mean e he) (by positivity)
    refine (Finset.sum_le_sum he).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_bonds_ordCost_symm]
    have := hgeo.C_geo_nonneg
    calc
      (C_geo / (s₁ * R)) * (2 * (2 * kinetic d Z f₀))
        = 4 * (C_geo / (s₁ * R)) * kinetic d Z f₀ := by ring
      _ ≤ 4 * (C_geo / (s₁ * R)) * K₀ := mul_le_mul_of_nonneg_left hKZ (by positivity)
  have hm2 : π.mean (fun ω => ∑ x ∈ Z, W_site ω x *
      ((C_read / (l : ℝ) ^ (2 * d.toNat) + 1 / (l : ℝ) ^ d.toNat) *
        Exclusion.siteWt f₀ x)) ≤
      4 * (d.toNat : ℝ) * (C_geo / (s₁ * R)) *
        ((C_read / (l : ℝ) ^ (2 * d.toNat) + 1 / (l : ℝ) ^ d.toNat) * O₀) := by
    rw [π.mean_sum]
    have hx : ∀ x ∈ Z,
        π.mean (fun ω => W_site ω x *
          ((C_read / (l : ℝ) ^ (2 * d.toNat) + 1 / (l : ℝ) ^ d.toNat) *
            Exclusion.siteWt f₀ x)) ≤
        (4 * (d.toNat : ℝ) * (C_geo / (s₁ * R))) *
          ((C_read / (l : ℝ) ^ (2 * d.toNat) + 1 / (l : ℝ) ^ d.toNat) *
            Exclusion.siteWt f₀ x) := by
      intro x hx
      simp_rw [mul_comm (W_site _ x)]
      rw [π.mean_scale, mul_comm]
      have := hread.C_read_nonneg
      have := siteWt_nonneg f₀ x
      exact mul_le_mul_of_nonneg_right (hW_mean x hx) (by positivity)
    refine (Finset.sum_le_sum hx).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← occupation_eq_sum_siteWt]
    have := hread.C_read_nonneg
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hOZ (by positivity)) hM_site
  have hm3 : π.mean (fun ω => ∑ x ∈ Z, W_site ω x * ∑ s : Rd, sigmaAt d l x (fRead ω s)) ≤
      (4 * (d.toNat : ℝ) * (C_geo / (s₁ * R))) * (sigmaConst d * (l : ℝ) ^ 2) *
        (2 * K₀ + (C_read / (l : ℝ) ^ (2 * d.toNat)) * O₀) := by
    have hsig := mean_weighted_sum_readings_sigmaAt_le π hl hL hM_site
      (by norm_num : (1 : ℝ) ≤ 2)
      (by have := hread.C_read_nonneg; positivity : 0 ≤ C_read / (l : ℝ) ^ (2 * d.toNat))
      hW_nn hW_mean hread.holes_sum hread.ordCost_sum_le
    refine hsig.trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · have := hread.C_read_nonneg
      exact add_le_add (mul_le_mul_of_nonneg_left hK_big (by norm_num))
        (mul_le_mul_of_nonneg_left hO_big (by positivity))
    · have := sigmaConst_pos d
      positivity
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hm1 hm2) hm3) hC_edge).trans ?_
  -- Dominate every individual power of `R` and `l` by `crudeErr d R l`:
  have herr_nn := crudeErr_nonneg d (by linarith : (1 : ℝ) ≤ R) l
  have he1 : (1 / R) * K₀ ≤ crudeErr d R l * K₀ :=
    mul_le_mul_of_nonneg_right (inv_R_le_crudeErr hR hl) hK_nn
  have he2 : (1 / (R * (l : ℝ) ^ (2 * d.toNat))) * O₀ ≤ crudeErr d R l * (O₀ / R ^ 2) :=
    occ_inv_R_l2d_le hR hO_nn
  have he3 : (1 / (R * (l : ℝ) ^ d.toNat)) * O₀ ≤ crudeErr d R l * (O₀ / R ^ 2) :=
    occ_inv_R_ld_le hR hO_nn
  have he4 : ((l : ℝ) ^ 2 / R) * K₀ ≤ crudeErr d R l * K₀ :=
    mul_le_mul_of_nonneg_right (l_sq_div_R_le_crudeErr hR) hK_nn
  have he5 : ((l : ℝ) ^ 2 / (R * (l : ℝ) ^ (2 * d.toNat))) * O₀ ≤
      crudeErr d R l * (O₀ / R ^ 2) := by
    have hlog1 : 1 ≤ Real.log R := one_le_log_of_three_le hR
    have hle : ((l : ℝ) ^ 2 / (R * (l : ℝ) ^ (2 * d.toNat))) * O₀ ≤
        ((l : ℝ) ^ 2 * Real.log R / (R * (l : ℝ) ^ (2 * d.toNat))) * O₀ := by
      refine mul_le_mul_of_nonneg_right ?_ hO_nn
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) hlog1) (by positivity)
    exact hle.trans (occ_l2_log_div_R_l2d_le hR hl hO_nn)
  have hCg := hgeo.C_geo_nonneg
  have hCr := hread.C_read_nonneg
  have hCs := (sigmaConst_pos d).le
  have hd_nn : 0 ≤ (d.toNat : ℝ) := Nat.cast_nonneg _
  have hrew_lhs :
      C_edge * (4 * (C_geo / (s₁ * R)) * K₀ +
        4 * (d.toNat : ℝ) * (C_geo / (s₁ * R)) *
          ((C_read / (l : ℝ) ^ (2 * d.toNat) + 1 / (l : ℝ) ^ d.toNat) * O₀) +
        (4 * (d.toNat : ℝ) * (C_geo / (s₁ * R))) * (sigmaConst d * (l : ℝ) ^ 2) *
          (2 * K₀ + (C_read / (l : ℝ) ^ (2 * d.toNat)) * O₀)) =
      (C_edge * C_geo / s₁) *
        (4 * ((1 / R) * K₀) +
          4 * (d.toNat : ℝ) * C_read * ((1 / (R * (l : ℝ) ^ (2 * d.toNat))) * O₀) +
          4 * (d.toNat : ℝ) * ((1 / (R * (l : ℝ) ^ d.toNat)) * O₀) +
          8 * (d.toNat : ℝ) * sigmaConst d * (((l : ℝ) ^ 2 / R) * K₀) +
          4 * (d.toNat : ℝ) * sigmaConst d * C_read *
            (((l : ℝ) ^ 2 / (R * (l : ℝ) ^ (2 * d.toNat))) * O₀)) := by
    field_simp
    ring
  rw [hrew_lhs]
  have hsum_err :
      4 * ((1 / R) * K₀) +
        4 * (d.toNat : ℝ) * C_read * ((1 / (R * (l : ℝ) ^ (2 * d.toNat))) * O₀) +
        4 * (d.toNat : ℝ) * ((1 / (R * (l : ℝ) ^ d.toNat)) * O₀) +
        8 * (d.toNat : ℝ) * sigmaConst d * (((l : ℝ) ^ 2 / R) * K₀) +
        4 * (d.toNat : ℝ) * sigmaConst d * C_read *
          (((l : ℝ) ^ 2 / (R * (l : ℝ) ^ (2 * d.toNat))) * O₀) ≤
      (4 + 4 * (d.toNat : ℝ) * 2 +
        4 * (d.toNat : ℝ) * sigmaConst d * (3)) *
        (ζ + (1 + C_read) * crudeErr d R l) * (K₀ + O₀ / R ^ 2) := by
    obtain ⟨hk,ho,hr⟩ := crude_budget hζ₀.le herr_nn hCr hK_nn
      (show 0 ≤ O₀ / R ^ 2 by positivity)
    have hk' := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hζ₀.le) hK_nn).trans hk
    have b1 := mul_le_mul_of_nonneg_left (he1.trans hk') (by norm_num : (0 : ℝ) ≤ 4)
    have b2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left he2 hCr).trans hr)
      (by positivity : 0 ≤ 4 * (d.toNat : ℝ))
    have b3 := mul_le_mul_of_nonneg_left (he3.trans ho) (by positivity : 0 ≤ 4 * (d.toNat : ℝ))
    have b4 := mul_le_mul_of_nonneg_left (he4.trans hk')
      (by positivity : 0 ≤ 8 * (d.toNat : ℝ) * sigmaConst d)
    have b5 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left he5 hCr).trans hr)
      (by positivity : 0 ≤ 4 * (d.toNat : ℝ) * sigmaConst d)
    linarith only [b1,b2,b3,b4,b5]
  calc
    (C_edge * C_geo / s₁) * _
      ≤ (C_edge * C_geo / s₁) *
          ((4 + 4 * (d.toNat : ℝ) * 2 +
            4 * (d.toNat : ℝ) * sigmaConst d * (3)) *
            (ζ + (1 + C_read) * crudeErr d R l) * (K₀ + O₀ / R ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_err (by positivity)
    _ = (c_ii / s₁) * (ζ + (1 + C_read) * crudeErr d R l) * (K₀ + O₀ / R ^ 2) := by
        dsimp [c_ii]; ring

/-- **Free-bond part of Lemma 9.2**: free bonds in `crudeLayer d (I ω) Z₀ (5 * ζ * R)`. -/
theorem crude_free_mean_le
    (π : Law Ω) (I : Ω → Region d L) (wall : Ω → Sites d L → Sites d L → Prop)
    [∀ ω, DecidableRel (wall ω)]
    {Z₀ Ystar : Region d L} (hZ₀_sub : Z₀ ⊆ Ystar)
    {C_geo C_read C_free s₁ ζ R : ℝ} {l : ℕ}
    (hC_free : 0 ≤ C_free) (hs₁ : 0 < s₁) (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1) (hR : 3 ≤ R)
    {freeCost : Ω → Rd → Sites d L → Sites d L → ℝ}
    {f₀ : TJConf (Sites d L) → H} {fRead : Ω → Rd → TJConf (Sites d L) → H}
    (hgeo : SurfaceCellLaw d π I wall C_geo s₁ R l)
    (hread : ReadingDecomp d π f₀ fRead C_read l)
    (hfree : ∀ ω, 0 < π.weight ω → ∀ s, ∀ e ∈ bonds d L (I ω)ᶜ,
      freeCost ω s e.1 e.2 ≤
        C_free * (ordCost (stdSign _) e.1 e.2 (fRead ω s) +
          ordCost (stdSign _) e.2 e.1 (fRead ω s))) :
    let c_free := C_free * C_geo * (20 + 20 * (d.toNat : ℝ))
    π.mean (fun ω => ∑ s : Rd,
        ∑ e ∈ bonds d L (crudeLayer d (I ω) Z₀ (5 * ζ * R)), freeCost ω s e.1 e.2) ≤
      (c_free / s₁) * (ζ + (1 + C_read) * crudeErr d R l) *
        (kinetic d Ystar f₀ + occupation d Ystar f₀ / R ^ 2) := by
  intro c_free
  set K₀ := kinetic d Ystar f₀
  set O₀ := occupation d Ystar f₀
  have hK_nn : 0 ≤ K₀ := kinetic_nonneg d Ystar f₀
  have hO_nn : 0 ≤ O₀ := occupation_nonneg d Ystar f₀
  have hR_pos : 0 < R := by linarith
  have hm_nn : 0 ≤ 5 * ζ * R := by positivity
  let indL : Ω → Sites d L → ℝ := fun ω x =>
    if x ∈ crudeLayer d (I ω) Z₀ (5 * ζ * R) then 1 else 0
  have hindL_mean : ∀ x : Sites d L, π.mean (fun ω => indL ω x) ≤ (5 * C_geo / s₁) * ζ := by
    intro x
    have h1 := mean_mem_crudeLayer_le π I Z₀ hgeo.C_geo_nonneg hs₁ hR_pos hm_nn
      (hgeo.layer_prob x)
    have hsimp : C_geo * (5 * ζ * R) / (s₁ * R) = (5 * C_geo / s₁) * ζ := by
      field_simp
    rwa [hsimp] at h1
  have hpt : ∀ ω, 0 < π.weight ω →
      ∑ s : Rd, ∑ e ∈ bonds d L (crudeLayer d (I ω) Z₀ (5 * ζ * R)), freeCost ω s e.1 e.2 ≤
        C_free * ∑ e ∈ bonds d L Z₀, indL ω e.1 *
          (2 * (ordCost (stdSign _) e.1 e.2 f₀ + ordCost (stdSign _) e.2 e.1 f₀) +
            (C_read / (l : ℝ) ^ (2 * d.toNat)) *
              (Exclusion.siteWt f₀ e.1 + Exclusion.siteWt f₀ e.2)) := by
    intro ω hω
    rw [Finset.sum_comm]
    have hsub_E : bonds d L (crudeLayer d (I ω) Z₀ (5 * ζ * R)) ⊆ bonds d L (I ω)ᶜ :=
      bonds_mono (crudeLayer_subset_compl (I ω) Z₀ (5 * ζ * R))
    have hsub_Z : bonds d L (crudeLayer d (I ω) Z₀ (5 * ζ * R)) ⊆ bonds d L Z₀ :=
      bonds_mono (crudeLayer_subset_right (I ω) Z₀ (5 * ζ * R))
    have heach : ∀ e ∈ bonds d L (crudeLayer d (I ω) Z₀ (5 * ζ * R)),
        ∑ s : Rd, freeCost ω s e.1 e.2 ≤
          C_free *
            (2 * (ordCost (stdSign _) e.1 e.2 f₀ + ordCost (stdSign _) e.2 e.1 f₀) +
              (C_read / (l : ℝ) ^ (2 * d.toNat)) *
                (Exclusion.siteWt f₀ e.1 + Exclusion.siteWt f₀ e.2)) := by
      intro e he
      have hadj : (torusGraph d.toNat L).Adj e.1 e.2 := (Finset.mem_filter.mp he).2
      refine (Finset.sum_le_sum fun s _ => hfree ω hω s e (hsub_E he)).trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left ?_ hC_free
      have ho1 := hread.ordCost_sum_le ω hω e.1 e.2 hadj
      have ho2 := hread.ordCost_sum_le ω hω e.2 e.1 hadj.symm
      linarith
    refine (Finset.sum_le_sum heach).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hC_free
    have hcongr : ∀ e ∈ bonds d L (crudeLayer d (I ω) Z₀ (5 * ζ * R)), indL ω e.1 = 1 := by
      intro e he
      exact ite_eq_left (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
    rw [show (∑ e ∈ bonds d L (crudeLayer d (I ω) Z₀ (5 * ζ * R)), _) =
        ∑ e ∈ bonds d L (crudeLayer d (I ω) Z₀ (5 * ζ * R)), indL ω e.1 * _ from
      Finset.sum_congr rfl fun e he => by rw [hcongr e he, one_mul]]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub_Z fun e _ _ => ?_
    refine mul_nonneg (by dsimp [indL]; split <;> positivity) ?_
    have := hread.C_read_nonneg
    have := Plaquette.ordCost_nonneg (stdSign _) e.1 e.2 f₀
    have := Plaquette.ordCost_nonneg (stdSign _) e.2 e.1 f₀
    have := siteWt_nonneg f₀ e.1
    have := siteWt_nonneg f₀ e.2
    positivity
  refine (π.mean_le hpt).trans ?_
  rw [π.mean_scale, π.mean_sum]
  have he_mean : ∀ e ∈ bonds d L Z₀,
      π.mean (fun ω => indL ω e.1 *
        (2 * (ordCost (stdSign _) e.1 e.2 f₀ + ordCost (stdSign _) e.2 e.1 f₀) +
          (C_read / (l : ℝ) ^ (2 * d.toNat)) *
            (Exclusion.siteWt f₀ e.1 + Exclusion.siteWt f₀ e.2))) ≤
      ((5 * C_geo / s₁) * ζ) *
        (2 * (ordCost (stdSign _) e.1 e.2 f₀ + ordCost (stdSign _) e.2 e.1 f₀) +
          (C_read / (l : ℝ) ^ (2 * d.toNat)) *
            (Exclusion.siteWt f₀ e.1 + Exclusion.siteWt f₀ e.2)) := by
    intro e _
    simp_rw [mul_comm (indL _ e.1)]
    rw [π.mean_scale, mul_comm]
    have := hread.C_read_nonneg
    have := Plaquette.ordCost_nonneg (stdSign _) e.1 e.2 f₀
    have := Plaquette.ordCost_nonneg (stdSign _) e.2 e.1 f₀
    have := siteWt_nonneg f₀ e.1
    have := siteWt_nonneg f₀ e.2
    exact mul_le_mul_of_nonneg_right (hindL_mean e.1) (by positivity)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum he_mean) hC_free).trans ?_
  rw [← Finset.mul_sum]
  have hsum_Z₀ : ∑ e ∈ bonds d L Z₀,
      (2 * (ordCost (stdSign _) e.1 e.2 f₀ + ordCost (stdSign _) e.2 e.1 f₀) +
        (C_read / (l : ℝ) ^ (2 * d.toNat)) *
          (Exclusion.siteWt f₀ e.1 + Exclusion.siteWt f₀ e.2)) ≤
      4 * K₀ + 4 * (d.toNat : ℝ) * (C_read / (l : ℝ) ^ (2 * d.toNat)) * O₀ := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_bonds_ordCost_symm, Finset.sum_add_distrib]
    have h1 := sum_bonds_fst_le Z₀ (fun x _ => siteWt_nonneg f₀ x)
    have h2 := sum_bonds_snd_le Z₀ (fun x _ => siteWt_nonneg f₀ x)
    rw [← occupation_eq_sum_siteWt] at h1 h2
    have hKZ := kinetic_mono hZ₀_sub f₀
    have hOZ := occupation_mono hZ₀_sub f₀
    have hCr_nn : 0 ≤ C_read / (l : ℝ) ^ (2 * d.toNat) := by
      have := hread.C_read_nonneg; positivity
    have hd_nn : 0 ≤ (d.toNat : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hCr_nn,
      mul_le_mul_of_nonneg_left hOZ (mul_nonneg (by positivity : 0 ≤ 4 * (d.toNat : ℝ)) hCr_nn)]
  have hCg := hgeo.C_geo_nonneg
  have hCr := hread.C_read_nonneg
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsum_Z₀ (by positivity)) hC_free).trans ?_
  have hocc_dom := occ_zeta_div_l2d_le (d := d) (l := l) hR hζ₀ hζ₁ hO_nn
  have herr_nn := crudeErr_nonneg d (by linarith : (1 : ℝ) ≤ R) l
  have hO_div_nn : 0 ≤ O₀ / R ^ 2 := by positivity
  have hd_nn : 0 ≤ (d.toNat : ℝ) := Nat.cast_nonneg _
  have hrew : C_free * (((5 * C_geo / s₁) * ζ) *
      (4 * K₀ + 4 * (d.toNat : ℝ) * (C_read / (l : ℝ) ^ (2 * d.toNat)) * O₀)) =
      (C_free * C_geo / s₁) *
        (20 * (ζ * K₀) + 20 * (d.toNat : ℝ) * C_read *
          ((ζ / (l : ℝ) ^ (2 * d.toNat)) * O₀)) := by
    field_simp
    ring
  rw [hrew]
  have hinner : 20 * (ζ * K₀) + 20 * (d.toNat : ℝ) * C_read *
      ((ζ / (l : ℝ) ^ (2 * d.toNat)) * O₀) ≤
      (20 + 20 * (d.toNat : ℝ)) * (ζ + (1 + C_read) * crudeErr d R l) * (K₀ + O₀ / R ^ 2) := by
    obtain ⟨hk,_,hr⟩ := crude_budget hζ₀.le herr_nn hCr hK_nn hO_div_nn
    have b1 := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right herr_nn) hK_nn).trans hk
    have b2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hocc_dom hCr).trans hr)
      (by positivity : 0 ≤ 20 * (d.toNat : ℝ))
    linarith only [b1,b2]
  calc
    (C_free * C_geo / s₁) * _
      ≤ (C_free * C_geo / s₁) *
          ((20 + 20 * (d.toNat : ℝ)) * (ζ + (1 + C_read) * crudeErr d R l) * (K₀ + O₀ / R ^ 2)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = (c_free / s₁) * (ζ + (1 + C_read) * crudeErr d R l) * (K₀ + O₀ / R ^ 2) := by
        dsimp [c_free]; ring

/-- **Marked-site part of Lemma 9.2 + Lemma 8.3 (`g:lem:marks`) + Equation `(8.4)`**. -/
theorem crude_mark_mean_le
    (π : Law Ω) (I : Ω → Region d L) (wall : Ω → Sites d L → Sites d L → Prop)
    [∀ ω, DecidableRel (wall ω)]
    {Z₀ Ystar : Region d L} {C_geo C_read C_mark ς s₁ ζ R : ℝ} {kc l : ℕ}
    (hbig_Z₀ : thicken d (sigmaRadius d * (l : ℝ)) Z₀ ⊆ Ystar)
    (hC_mark : 0 ≤ C_mark) (hς : 0 < ς) (hs₁ : 0 < s₁)
    (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1) (hR : 3 ≤ R) (hl : 1 ≤ l)
    (hkc_hi : ς * ζ * R < ((2 ^ (kc + 1) : ℕ) : ℝ))
    (hL : 96 * (d.toNat * l) + 8 * l + 6 < L)
    {markCost : Ω → Rd → Sites d L → ℝ}
    {f₀ : TJConf (Sites d L) → H} {fRead : Ω → Rd → TJConf (Sites d L) → H}
    (hgeo : SurfaceCellLaw d π I wall C_geo s₁ R l)
    (hread : ReadingDecomp d π f₀ fRead C_read l)
    (hmark : ∀ ω, 0 < π.weight ω → ∀ s, ∀ x ∈ (I ω)ᶜ,
      markCost ω s x ≤ C_mark * sigmaAt d l x (fRead ω s)) :
    let c_mark := C_mark * (20 * C_geo / ς) * sigmaConst d * (3)
    π.mean (fun ω => ∑ s : Rd,
        ∑ x ∈ crudeLayer d (I ω) Z₀ (5 * ζ * R),
          (1 / Whitney.whitneyScale ς kc (I ω) x) * markCost ω s x) ≤
      (c_mark / s₁) * (ζ + (1 + C_read) * crudeErr d R l) *
        (kinetic d Ystar f₀ + occupation d Ystar f₀ / R ^ 2) := by
  intro c_mark
  set K₀ := kinetic d Ystar f₀
  set O₀ := occupation d Ystar f₀
  have hK_nn : 0 ≤ K₀ := kinetic_nonneg d Ystar f₀
  have hO_nn : 0 ≤ O₀ := occupation_nonneg d Ystar f₀
  let W_m : Ω → Sites d L → ℝ := fun ω x =>
    if x ∈ crudeLayer d (I ω) Z₀ (5 * ζ * R) then
      1 / Whitney.whitneyScale ς kc (I ω) x
    else 0
  have hWm_nn : ∀ ω, 0 < π.weight ω → ∀ x ∈ Z₀, 0 ≤ W_m ω x := fun ω _ x _ => by
    dsimp [W_m]
    split
    · have := Whitney.whitneyScale_pos ς kc (I ω) x; positivity
    · exact le_rfl
  have hWm_mean : ∀ x ∈ Z₀,
      π.mean (fun ω => W_m ω x) ≤ (20 * C_geo / ς) * Real.log R / (s₁ * R) := fun x _ =>
    mean_inv_whitneyScale_le π I Z₀ hgeo.C_geo_nonneg hs₁ hς hζ₀ hζ₁ hR hkc_hi
      (by positivity) (by have := mul_nonneg hζ₀.le (by linarith : (0 : ℝ) ≤ R); linarith)
      (hgeo.layer_prob x)
  have hpt : ∀ ω, 0 < π.weight ω →
      ∑ s : Rd, ∑ x ∈ crudeLayer d (I ω) Z₀ (5 * ζ * R),
          (1 / Whitney.whitneyScale ς kc (I ω) x) * markCost ω s x ≤
        C_mark * ∑ x ∈ Z₀, W_m ω x * ∑ s : Rd, sigmaAt d l x (fRead ω s) := by
    intro ω hω
    rw [Finset.sum_comm]
    have hx_le : ∀ x ∈ crudeLayer d (I ω) Z₀ (5 * ζ * R),
        ∑ s : Rd, (1 / Whitney.whitneyScale ς kc (I ω) x) * markCost ω s x ≤
          C_mark * (W_m ω x * ∑ s : Rd, sigmaAt d l x (fRead ω s)) := by
      intro x hx
      have hxE : x ∈ (I ω)ᶜ := crudeLayer_subset_compl (I ω) Z₀ (5 * ζ * R) hx
      have hb_pos := Whitney.whitneyScale_pos ς kc (I ω) x
      refine (Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (hmark ω hω s x hxE) (by positivity)).trans (le_of_eq ?_)
      dsimp [W_m]
      rw [ite_eq_left hx, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    refine (Finset.sum_le_sum hx_le).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hC_mark
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (crudeLayer_subset_right (I ω) Z₀ (5 * ζ * R)) fun x hx _ =>
        mul_nonneg (hWm_nn ω hω x hx) (Finset.sum_nonneg fun _ _ => sigmaAt_nonneg l x _)
  refine (π.mean_le hpt).trans ?_
  rw [π.mean_scale]
  have hM_pos : 0 ≤ (20 * C_geo / ς) * Real.log R / (s₁ * R) := by
    have := hgeo.C_geo_nonneg
    have := Real.log_nonneg (show (1 : ℝ) ≤ R by linarith)
    positivity
  have hsig := mean_weighted_sum_readings_sigmaAt_le π hl hL hM_pos
    (by norm_num : (1 : ℝ) ≤ 2)
    (by have := hread.C_read_nonneg; positivity : 0 ≤ C_read / (l : ℝ) ^ (2 * d.toNat))
    hWm_nn hWm_mean hread.holes_sum hread.ordCost_sum_le
  have hK_big := kinetic_mono hbig_Z₀ f₀
  have hO_big := occupation_mono hbig_Z₀ f₀
  have hsig' : π.mean (fun ω => ∑ x ∈ Z₀, W_m ω x * ∑ s : Rd, sigmaAt d l x (fRead ω s)) ≤
      ((20 * C_geo / ς) * Real.log R / (s₁ * R)) * (sigmaConst d * (l : ℝ) ^ 2) *
        (2 * K₀ + (C_read / (l : ℝ) ^ (2 * d.toNat)) * O₀) := by
    refine hsig.trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · have := hread.C_read_nonneg
      exact add_le_add (mul_le_mul_of_nonneg_left hK_big (by norm_num))
        (mul_le_mul_of_nonneg_left hO_big (by positivity))
    · have := sigmaConst_pos d; positivity
  refine (mul_le_mul_of_nonneg_left hsig' hC_mark).trans ?_
  have he1 : ((l : ℝ) ^ 2 * Real.log R / R) * K₀ ≤ crudeErr d R l * K₀ :=
    mul_le_mul_of_nonneg_right (l_sq_log_div_R_le_crudeErr hR) hK_nn
  have he2 : ((l : ℝ) ^ 2 * Real.log R / (R * (l : ℝ) ^ (2 * d.toNat))) * O₀ ≤
      crudeErr d R l * (O₀ / R ^ 2) :=
    occ_l2_log_div_R_l2d_le hR hl hO_nn
  have hrew : C_mark * (((20 * C_geo / ς) * Real.log R / (s₁ * R)) *
      (sigmaConst d * (l : ℝ) ^ 2) * (2 * K₀ + (C_read / (l : ℝ) ^ (2 * d.toNat)) * O₀)) =
      (C_mark * (20 * C_geo / ς) * sigmaConst d / s₁) *
        (2 * (((l : ℝ) ^ 2 * Real.log R / R) * K₀) +
          C_read * (((l : ℝ) ^ 2 * Real.log R / (R * (l : ℝ) ^ (2 * d.toNat))) * O₀)) := by
    field_simp
  rw [hrew]
  have hCg := hgeo.C_geo_nonneg
  have hCr := hread.C_read_nonneg
  have hCs := (sigmaConst_pos d).le
  have herr_nn := crudeErr_nonneg d (by linarith : (1 : ℝ) ≤ R) l
  have hO_div_nn : 0 ≤ O₀ / R ^ 2 := by positivity
  have hinner : 2 * (((l : ℝ) ^ 2 * Real.log R / R) * K₀) +
      C_read * (((l : ℝ) ^ 2 * Real.log R / (R * (l : ℝ) ^ (2 * d.toNat))) * O₀) ≤
      (3) * (ζ + (1 + C_read) * crudeErr d R l) * (K₀ + O₀ / R ^ 2) := by
    obtain ⟨hk,_,hr⟩ := crude_budget hζ₀.le herr_nn hCr hK_nn hO_div_nn
    have b1 := he1.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hζ₀.le) hK_nn).trans hk)
    have b2 := (mul_le_mul_of_nonneg_left he2 hCr).trans hr
    linarith only [b1,b2]
  calc
    (C_mark * (20 * C_geo / ς) * sigmaConst d / s₁) * _
      ≤ (C_mark * (20 * C_geo / ς) * sigmaConst d / s₁) *
          ((3) * (ζ + (1 + C_read) * crudeErr d R l) * (K₀ + O₀ / R ^ 2)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = (c_mark / s₁) * (ζ + (1 + C_read) * crudeErr d R l) * (K₀ + O₀ / R ^ 2) := by
        dsimp [c_mark]; ring

/-- Oriented wall-bond weight on `bonds d L Z₁` at distance level `5 ζ R + 1`. -/
private def wallBondWt (I : Ω → Region d L) (wall : Ω → Sites d L → Sites d L → Prop)
    [∀ ω, DecidableRel (wall ω)] (Z₁ : Region d L) (ς ζ R : ℝ) (kc l : ℕ)
    (ω : Ω) (e : Sites d L × Sites d L) : ℝ :=
  if e.1 ∈ crudeLayer d (I ω) Z₁ (5 * ζ * R + 1) ∧ e.2 ∈ (I ω)ᶜ ∧ wall ω e.1 e.2 then
    1 / Whitney.whitneyScale ς kc (I ω) e.1 + 1 / (l : ℝ)
  else 0

/-- Site-aggregated wall weight `∑_{y ∈ Z₁ : x ~ y} wallBondWt ω (x, y)`. -/
private def wallSiteWt (I : Ω → Region d L) (wall : Ω → Sites d L → Sites d L → Prop)
    [∀ ω, DecidableRel (wall ω)] (Z₁ : Region d L) (ς ζ R : ℝ) (kc l : ℕ)
    (ω : Ω) (x : Sites d L) : ℝ :=
  ∑ y ∈ Z₁.filter (fun y => (torusGraph d.toNat L).Adj x y),
    wallBondWt I wall Z₁ ς ζ R kc l ω (x, y)

omit [Fintype Ω] in
private lemma wallBondWt_nonneg (I : Ω → Region d L) (wall : Ω → Sites d L → Sites d L → Prop)
    [∀ ω, DecidableRel (wall ω)] (Z₁ : Region d L) (ς ζ R : ℝ) (kc l : ℕ)
    (ω : Ω) (e : Sites d L × Sites d L) :
    0 ≤ wallBondWt I wall Z₁ ς ζ R kc l ω e := by
  dsimp [wallBondWt]
  split
  · have := Whitney.whitneyScale_pos ς kc (I ω) e.1; positivity
  · exact le_rfl

omit [Fintype Ω] in
private lemma wall_fst_sum (I : Ω → Region d L) (wall : Ω → Sites d L → Sites d L → Prop)
    [∀ ω, DecidableRel (wall ω)] (Z₁ : Region d L) (ς ζ R : ℝ) (kc l : ℕ)
    (ω : Ω) (g : Sites d L → ℝ) :
    ∑ e ∈ bonds d L Z₁, wallBondWt I wall Z₁ ς ζ R kc l ω e * g e.1 =
      ∑ x ∈ Z₁, wallSiteWt I wall Z₁ ς ζ R kc l ω x * g x := by
  unfold bonds wallSiteWt
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul, Finset.sum_filter]

/-- Pointwise reading-summed wall-bond bound for a fixed draw `ω` with `0 < π.weight ω`. -/
private lemma wall_pointwise_le
    (π : Law Ω) (I : Ω → Region d L) (wall : Ω → Sites d L → Sites d L → Prop)
    [∀ ω, DecidableRel (wall ω)]
    {Z₀ : Region d L} {C_geo C_read C_wall ς s₁ ζ R : ℝ} {kc l : ℕ}
    (hC_wall : 0 ≤ C_wall) (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) (hl : 1 ≤ l)
    {wallCost : Ω → Rd → Sites d L → Sites d L → ℝ}
    {f₀ : TJConf (Sites d L) → H} {fRead : Ω → Rd → TJConf (Sites d L) → H}
    (hgeo : SurfaceCellLaw d π I wall C_geo s₁ R l)
    (hread : ReadingDecomp d π f₀ fRead C_read l)
    (hwall : ∀ ω, 0 < π.weight ω → ∀ s, ∀ e ∈ bonds d L (I ω)ᶜ, wall ω e.1 e.2 →
      wallCost ω s e.1 e.2 ≤
        C_wall * (ordCost (stdSign _) e.1 e.2 (fRead ω s) +
          ordCost (stdSign _) e.2 e.1 (fRead ω s) +
          Exclusion.siteWt (fRead ω s) e.1 / (l : ℝ) ^ d.toNat +
          sigmaAt d l e.1 (fRead ω s) + sigmaAt d l e.2 (fRead ω s)))
    (ω : Ω) (hω : 0 < π.weight ω) :
    let Z₁ := thicken d 1 Z₀
    ∑ s : Rd,
      ∑ e ∈ (bonds d L (I ω)ᶜ).filter
        (fun e => wall ω e.1 e.2 ∧ e.1 ∈ crudeLayer d (I ω) Z₀ (5 * ζ * R)),
        (1 / Whitney.whitneyScale ς kc (I ω) e.1 + 1 / (l : ℝ)) * wallCost ω s e.1 e.2 ≤
      C_wall *
        ((∑ e ∈ bonds d L Z₁, wallBondWt I wall Z₁ ς ζ R kc l ω e *
            (2 * (ordCost (stdSign _) e.1 e.2 f₀ + ordCost (stdSign _) e.2 e.1 f₀))) +
          (∑ x ∈ Z₁, wallSiteWt I wall Z₁ ς ζ R kc l ω x *
            ((3 * C_read / (l : ℝ) ^ (2 * d.toNat) + 1 / (l : ℝ) ^ d.toNat) *
              Exclusion.siteWt f₀ x)) +
          (3 * ∑ x ∈ Z₁, wallSiteWt I wall Z₁ ς ζ R kc l ω x *
            ∑ s : Rd, sigmaAt d l x (fRead ω s))) := by
  intro Z₁
  have hZ₀_Z₁ : Z₀ ⊆ Z₁ := self_subset_thicken zero_le_one Z₀
  let Sω := (bonds d L (I ω)ᶜ).filter
    (fun e => wall ω e.1 e.2 ∧ e.1 ∈ crudeLayer d (I ω) Z₀ (5 * ζ * R))
  have hsub_Z₁ : Sω ⊆ bonds d L Z₁ := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨hb, _, he1⟩
    rcases Finset.mem_filter.mp hb with ⟨_, hadj⟩
    have hxZ₀ : e.1 ∈ Z₀ := crudeLayer_subset_right _ _ _ he1
    have hyZ₁ : e.2 ∈ Z₁ := Finset.mem_filter.mpr
      ⟨Finset.mem_univ e.2, e.1, hxZ₀,
        by rw [Whitney.torusMaxDist_of_adj hadj.symm]; norm_num⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hZ₀_Z₁ hxZ₀, hyZ₁⟩, hadj⟩
  have hsnd_sum_le : ∀ (g : Sites d L → ℝ), (∀ x ∈ Z₁, 0 ≤ g x) →
      ∑ e ∈ Sω, (1 / Whitney.whitneyScale ς kc (I ω) e.1 + 1 / (l : ℝ)) * g e.2 ≤
        2 * ∑ x ∈ Z₁, wallSiteWt I wall Z₁ ς ζ R kc l ω x * g x := by
    intro g hg
    have hpt_e : ∀ e ∈ Sω,
        (1 / Whitney.whitneyScale ς kc (I ω) e.1 + 1 / (l : ℝ)) * g e.2 ≤
          2 * (wallBondWt I wall Z₁ ς ζ R kc l ω e.swap * g e.2) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨hb, hwall_e, he1⟩
      rcases Finset.mem_filter.mp hb with ⟨hp, hadj⟩
      rcases Finset.mem_product.mp hp with ⟨he1E, he2E⟩
      have he2_layer : e.2 ∈ crudeLayer d (I ω) Z₁ (5 * ζ * R + 1) :=
        adj_mem_crudeLayer_succ he1 he2E hadj
      have hwall_sym : wall ω e.2 e.1 := hgeo.wall_symm ω hω e.1 e.2 hwall_e
      have hwt_swap : wallBondWt I wall Z₁ ς ζ R kc l ω e.swap =
          1 / Whitney.whitneyScale ς kc (I ω) e.2 + 1 / (l : ℝ) :=
        ite_eq_left ⟨he2_layer, he1E, hwall_sym⟩
      rw [hwt_swap, ← mul_assoc]
      have hyZ₁ : e.2 ∈ Z₁ := (Finset.mem_product.mp (Finset.mem_filter.mp (hsub_Z₁ he)).1).2
      exact mul_le_mul_of_nonneg_right
        (inv_whitneyScale_add_inv_le_two_mul_of_adj hς₀.le hς₁ kc hl (I ω) hadj) (hg e.2 hyZ₁)
    refine (Finset.sum_le_sum hpt_e).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_Z₁ fun e he _ =>
      mul_nonneg (wallBondWt_nonneg I wall Z₁ ς ζ R kc l ω e.swap)
        (hg e.2 (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2)).trans (le_of_eq ?_)
    rw [show (∑ e ∈ bonds d L Z₁, wallBondWt I wall Z₁ ς ζ R kc l ω e.swap * g e.2) =
        ∑ e ∈ bonds d L Z₁, wallBondWt I wall Z₁ ς ζ R kc l ω e * g e.1 from
      sum_bonds_swap Z₁ (fun x y => wallBondWt I wall Z₁ ς ζ R kc l ω (x, y) * g x)]
    exact wall_fst_sum I wall Z₁ ς ζ R kc l ω g
  have hwt_eq : ∀ e ∈ Sω,
      1 / Whitney.whitneyScale ς kc (I ω) e.1 + 1 / (l : ℝ) =
        wallBondWt I wall Z₁ ς ζ R kc l ω e := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨hb, hw_e, he1⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hb).1 with ⟨_, he2E⟩
    have he1_Z₁ : e.1 ∈ crudeLayer d (I ω) Z₁ (5 * ζ * R + 1) :=
      crudeLayer_mono hZ₀_Z₁ (by linarith) he1
    exact (ite_eq_left ⟨he1_Z₁, he2E, hw_e⟩).symm
  rw [Finset.sum_comm]
  have heach : ∀ e ∈ Sω,
      ∑ s : Rd, (1 / Whitney.whitneyScale ς kc (I ω) e.1 + 1 / (l : ℝ)) * wallCost ω s e.1 e.2 ≤
        C_wall *
          (wallBondWt I wall Z₁ ς ζ R kc l ω e *
              (2 * (ordCost (stdSign _) e.1 e.2 f₀ + ordCost (stdSign _) e.2 e.1 f₀)) +
            wallBondWt I wall Z₁ ς ζ R kc l ω e *
              ((C_read / (l : ℝ) ^ (2 * d.toNat) + 1 / (l : ℝ) ^ d.toNat) *
                Exclusion.siteWt f₀ e.1) +
            (1 / Whitney.whitneyScale ς kc (I ω) e.1 + 1 / (l : ℝ)) *
              ((C_read / (l : ℝ) ^ (2 * d.toNat)) * Exclusion.siteWt f₀ e.2) +
            wallBondWt I wall Z₁ ς ζ R kc l ω e * (∑ s : Rd, sigmaAt d l e.1 (fRead ω s)) +
            (1 / Whitney.whitneyScale ς kc (I ω) e.1 + 1 / (l : ℝ)) *
              (∑ s : Rd, sigmaAt d l e.2 (fRead ω s))) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨hb, hw_e, _⟩
    have hadj : (torusGraph d.toNat L).Adj e.1 e.2 := (Finset.mem_filter.mp hb).2
    have hpos : 0 ≤ 1 / Whitney.whitneyScale ς kc (I ω) e.1 + 1 / (l : ℝ) := by
      have := Whitney.whitneyScale_pos ς kc (I ω) e.1; positivity
    refine (Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (hwall ω hω s e hb hw_e) hpos).trans ?_
    rw [← Finset.mul_sum]
    have hfactor : (1 / Whitney.whitneyScale ς kc (I ω) e.1 + 1 / (l : ℝ)) *
        ∑ s : Rd, (C_wall * (ordCost (stdSign _) e.1 e.2 (fRead ω s) +
          ordCost (stdSign _) e.2 e.1 (fRead ω s) +
          Exclusion.siteWt (fRead ω s) e.1 / (l : ℝ) ^ d.toNat +
          sigmaAt d l e.1 (fRead ω s) + sigmaAt d l e.2 (fRead ω s))) =
        C_wall * ((1 / Whitney.whitneyScale ς kc (I ω) e.1 + 1 / (l : ℝ)) *
          ∑ s : Rd, (ordCost (stdSign _) e.1 e.2 (fRead ω s) +
            ordCost (stdSign _) e.2 e.1 (fRead ω s) +
            Exclusion.siteWt (fRead ω s) e.1 / (l : ℝ) ^ d.toNat +
            sigmaAt d l e.1 (fRead ω s) + sigmaAt d l e.2 (fRead ω s))) := by
      rw [← Finset.mul_sum]; ring
    rw [hfactor]
    refine mul_le_mul_of_nonneg_left ?_ hC_wall
    simp only [Finset.sum_add_distrib, ← Finset.sum_div,
      sum_readings_siteWt (hread.holes_sum ω hω)]
    have ho1 := hread.ordCost_sum_le ω hω e.1 e.2 hadj
    have ho2 := hread.ordCost_sum_le ω hω e.2 e.1 hadj.symm
    have hmul_sum := mul_le_mul_of_nonneg_left (add_le_add ho1 ho2) hpos
    have hwe := hwt_eq e he
    linarith [show (1 / Whitney.whitneyScale ς kc (I ω) e.1 + 1 / (l : ℝ)) *
        (2 * ordCost (stdSign _) e.1 e.2 f₀ +
          C_read / (l : ℝ) ^ (2 * d.toNat) * Exclusion.siteWt f₀ e.1 +
          (2 * ordCost (stdSign _) e.2 e.1 f₀ +
            C_read / (l : ℝ) ^ (2 * d.toNat) * Exclusion.siteWt f₀ e.2) +
          Exclusion.siteWt f₀ e.1 / (l : ℝ) ^ d.toNat +
          (∑ s : Rd, sigmaAt d l e.1 (fRead ω s)) +
          (∑ s : Rd, sigmaAt d l e.2 (fRead ω s))) =
        wallBondWt I wall Z₁ ς ζ R kc l ω e *
          (2 * (ordCost (stdSign _) e.1 e.2 f₀ + ordCost (stdSign _) e.2 e.1 f₀)) +
        wallBondWt I wall Z₁ ς ζ R kc l ω e *
          ((C_read / (l : ℝ) ^ (2 * d.toNat) + 1 / (l : ℝ) ^ d.toNat) *
            Exclusion.siteWt f₀ e.1) +
        (1 / Whitney.whitneyScale ς kc (I ω) e.1 + 1 / (l : ℝ)) *
          ((C_read / (l : ℝ) ^ (2 * d.toNat)) * Exclusion.siteWt f₀ e.2) +
        wallBondWt I wall Z₁ ς ζ R kc l ω e * (∑ s : Rd, sigmaAt d l e.1 (fRead ω s)) +
        (1 / Whitney.whitneyScale ς kc (I ω) e.1 + 1 / (l : ℝ)) *
          (∑ s : Rd, sigmaAt d l e.2 (fRead ω s)) by
      rw [← hwe]; ring]
  refine (Finset.sum_le_sum heach).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hC_wall
  simp only [Finset.sum_add_distrib]
  have hs1 : ∑ e ∈ Sω, wallBondWt I wall Z₁ ς ζ R kc l ω e *
      (2 * (ordCost (stdSign _) e.1 e.2 f₀ + ordCost (stdSign _) e.2 e.1 f₀)) ≤
      ∑ e ∈ bonds d L Z₁, wallBondWt I wall Z₁ ς ζ R kc l ω e *
        (2 * (ordCost (stdSign _) e.1 e.2 f₀ + ordCost (stdSign _) e.2 e.1 f₀)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_Z₁ fun e _ _ =>
      mul_nonneg (wallBondWt_nonneg I wall Z₁ ς ζ R kc l ω e) (by
        have := Plaquette.ordCost_nonneg (stdSign _) e.1 e.2 f₀
        have := Plaquette.ordCost_nonneg (stdSign _) e.2 e.1 f₀
        positivity)
  have hs2 : ∑ e ∈ Sω, wallBondWt I wall Z₁ ς ζ R kc l ω e *
      ((C_read / (l : ℝ) ^ (2 * d.toNat) + 1 / (l : ℝ) ^ d.toNat) *
        Exclusion.siteWt f₀ e.1) ≤
      ∑ x ∈ Z₁, wallSiteWt I wall Z₁ ς ζ R kc l ω x *
        ((C_read / (l : ℝ) ^ (2 * d.toNat) + 1 / (l : ℝ) ^ d.toNat) *
          Exclusion.siteWt f₀ x) := by
    rw [← wall_fst_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_Z₁ fun e _ _ =>
      mul_nonneg (wallBondWt_nonneg I wall Z₁ ς ζ R kc l ω e) (by
        have := hread.C_read_nonneg; have := siteWt_nonneg f₀ e.1; positivity)
  have hs3 : ∑ e ∈ Sω,
      (1 / Whitney.whitneyScale ς kc (I ω) e.1 + 1 / (l : ℝ)) *
        ((C_read / (l : ℝ) ^ (2 * d.toNat)) * Exclusion.siteWt f₀ e.2) ≤
      2 * ∑ x ∈ Z₁, wallSiteWt I wall Z₁ ς ζ R kc l ω x *
        ((C_read / (l : ℝ) ^ (2 * d.toNat)) * Exclusion.siteWt f₀ x) :=
    hsnd_sum_le (fun x => (C_read / (l : ℝ) ^ (2 * d.toNat)) * Exclusion.siteWt f₀ x)
      fun x _ => by have := hread.C_read_nonneg; have := siteWt_nonneg f₀ x; positivity
  have hs4 : ∑ e ∈ Sω, wallBondWt I wall Z₁ ς ζ R kc l ω e *
      (∑ s : Rd, sigmaAt d l e.1 (fRead ω s)) ≤
      ∑ x ∈ Z₁, wallSiteWt I wall Z₁ ς ζ R kc l ω x *
        (∑ s : Rd, sigmaAt d l x (fRead ω s)) := by
    rw [← wall_fst_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_Z₁ fun e _ _ =>
      mul_nonneg (wallBondWt_nonneg I wall Z₁ ς ζ R kc l ω e)
        (Finset.sum_nonneg fun _ _ => sigmaAt_nonneg l e.1 _)
  have hs5 : ∑ e ∈ Sω,
      (1 / Whitney.whitneyScale ς kc (I ω) e.1 + 1 / (l : ℝ)) *
        (∑ s : Rd, sigmaAt d l e.2 (fRead ω s)) ≤
      2 * ∑ x ∈ Z₁, wallSiteWt I wall Z₁ ς ζ R kc l ω x *
        (∑ s : Rd, sigmaAt d l x (fRead ω s)) :=
    hsnd_sum_le (fun x => ∑ s : Rd, sigmaAt d l x (fRead ω s))
      fun x _ => Finset.sum_nonneg fun _ _ => sigmaAt_nonneg l x _
  have hmerge_site :
      (∑ x ∈ Z₁, wallSiteWt I wall Z₁ ς ζ R kc l ω x *
          ((C_read / (l : ℝ) ^ (2 * d.toNat) + 1 / (l : ℝ) ^ d.toNat) *
            Exclusion.siteWt f₀ x)) +
        2 * (∑ x ∈ Z₁, wallSiteWt I wall Z₁ ς ζ R kc l ω x *
          ((C_read / (l : ℝ) ^ (2 * d.toNat)) * Exclusion.siteWt f₀ x)) =
      ∑ x ∈ Z₁, wallSiteWt I wall Z₁ ς ζ R kc l ω x *
        ((3 * C_read / (l : ℝ) ^ (2 * d.toNat) + 1 / (l : ℝ) ^ d.toNat) *
          Exclusion.siteWt f₀ x) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  linarith

/-- Pure real-algebraic conversion of the wall-bond expectation bound into `(ζ + crudeErr)`. -/
private lemma wall_algebra_le (d : Dim)
    {C_geo C_read C_wall ς s₁ ζ R K₀ O₀ : ℝ} {l : ℕ}
    (hCg : 0 ≤ C_geo) (hCr : 0 ≤ C_read) (hC_wall : 0 ≤ C_wall)
    (hς₀ : 0 < ς) (hs₁ : 0 < s₁) (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1)
    (hR : 3 ≤ R) (hl : 1 ≤ l) (hK_nn : 0 ≤ K₀) (hO_nn : 0 ≤ O₀) :
    let Mw := (C_geo / (l : ℝ)) *
      (((20 / ς) * Real.log R) / (s₁ * R) + (6 * ζ) / (s₁ * (l : ℝ)))
    let c_wall := C_wall * (20 * C_geo / ς + 6 * C_geo) *
      (4 + 2 * (d.toNat : ℝ) * (8) +
        6 * (d.toNat : ℝ) * sigmaConst d * (4))
    C_wall *
      (4 * Mw * K₀ +
        2 * (d.toNat : ℝ) * Mw *
          ((3 * C_read / (l : ℝ) ^ (2 * d.toNat) + 1 / (l : ℝ) ^ d.toNat) * O₀) +
        3 * ((2 * (d.toNat : ℝ) * Mw) * (sigmaConst d * (l : ℝ) ^ 2) *
          (2 * K₀ + (C_read / (l : ℝ) ^ (2 * d.toNat)) * O₀))) ≤
      (c_wall / s₁) * (ζ + (1 + C_read) * crudeErr d R l) * (K₀ + O₀ / R ^ 2) := by
  intro Mw c_wall
  let C_mw : ℝ := 20 * C_geo / ς + 6 * C_geo
  let A_w : ℝ := Real.log R / (R * (l : ℝ)) + ζ / (l : ℝ) ^ 2
  have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hAw_nn : 0 ≤ A_w := by dsimp [A_w]; positivity
  have hMw_le : Mw ≤ (C_mw / s₁) * A_w := by
    have hrew : Mw = (1 / s₁) *
        ((20 * C_geo / ς) * (Real.log R / (R * (l : ℝ))) + 6 * C_geo * (ζ / (l : ℝ) ^ 2)) := by
      dsimp [Mw]
      have hs₁_ne : s₁ ≠ 0 := hs₁.ne'
      have hR_ne : R ≠ 0 := by linarith
      have hl_ne : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
      have hς_ne : ς ≠ 0 := hς₀.ne'
      field_simp
    rw [hrew]
    have h1 : (20 * C_geo / ς) * (Real.log R / (R * (l : ℝ))) ≤
        C_mw * (Real.log R / (R * (l : ℝ))) :=
      mul_le_mul_of_nonneg_right (by dsimp [C_mw]; linarith) (by positivity)
    have h2 : 6 * C_geo * (ζ / (l : ℝ) ^ 2) ≤ C_mw * (ζ / (l : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right
        (by dsimp [C_mw]; linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20) hCg) hς₀.le])
        (by positivity)
    calc
      (1 / s₁) * ((20 * C_geo / ς) * (Real.log R / (R * (l : ℝ))) + 6 * C_geo * (ζ / (l : ℝ) ^ 2))
        ≤ (1 / s₁) * (C_mw * (Real.log R / (R * (l : ℝ))) + C_mw * (ζ / (l : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = (C_mw / s₁) * A_w := by dsimp [A_w]; ring
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hl2_1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
  have herr_nn := crudeErr_nonneg d (by linarith : (1 : ℝ) ≤ R) l
  have hO_div_nn : 0 ≤ O₀ / R ^ 2 := by positivity
  let B : ℝ := (ζ + (1 + C_read) * crudeErr d R l) * (K₀ + O₀ / R ^ 2)
  obtain ⟨hZK_le_B, hZO_le_B, hCO_le_B⟩ := crude_budget hζ₀.le herr_nn hCr hK_nn hO_div_nn
  have hAw_K : A_w * K₀ ≤ B := by
    refine (?_ : A_w * K₀ ≤ (ζ + crudeErr d R l) * K₀).trans hZK_le_B
    dsimp [A_w]; rw [add_mul]
    have p1 : (Real.log R / (R * (l : ℝ))) * K₀ ≤ crudeErr d R l * K₀ :=
      mul_le_mul_of_nonneg_right (log_div_Rl_le_crudeErr hR hl) hK_nn
    have p2 : (ζ / (l : ℝ) ^ 2) * K₀ ≤ ζ * K₀ :=
      mul_le_mul_of_nonneg_right (div_le_self hζ₀.le hl2_1) hK_nn
    linarith
  have hAw_l2K : A_w * ((l : ℝ) ^ 2 * K₀) ≤ B := by
    refine (?_ : A_w * ((l : ℝ) ^ 2 * K₀) ≤ (ζ + crudeErr d R l) * K₀).trans hZK_le_B
    dsimp [A_w]; rw [add_mul]
    have hl_ne : (l : ℝ) ≠ 0 := by positivity
    have p1 : (Real.log R / (R * (l : ℝ))) * ((l : ℝ) ^ 2 * K₀) ≤ crudeErr d R l * K₀ := by
      rw [show (Real.log R / (R * (l : ℝ))) * ((l : ℝ) ^ 2 * K₀) =
          ((l : ℝ) * Real.log R / R) * K₀ by field_simp]
      exact mul_le_mul_of_nonneg_right (l_log_div_R_le_crudeErr hR hl) hK_nn
    have p2 : (ζ / (l : ℝ) ^ 2) * ((l : ℝ) ^ 2 * K₀) = ζ * K₀ := by field_simp
    linarith
  have h2err_le : 2 * (crudeErr d R l * (O₀ / R ^ 2)) ≤ 2 * B := by
    exact mul_le_mul_of_nonneg_left hZO_le_B (by norm_num)
  have hAw_Od : A_w * (O₀ / (l : ℝ) ^ d.toNat) ≤ 2 * B := by
    dsimp [A_w]; rw [add_mul]
    have p1 := occ_log_div_Rl_ld_le (d := d) (l := l) hR hO_nn
    have p2 := occ_zeta_div_l2_ld_le (d := d) (l := l) hR hζ₀ hζ₁ hO_nn
    linarith
  have hAw_l2O2d : A_w * ((l : ℝ) ^ 2 * (O₀ / (l : ℝ) ^ (2 * d.toNat))) ≤ 2 * (crudeErr d R l * (O₀ / R ^ 2)) := by
    dsimp [A_w]; rw [add_mul]
    have hl_ne : (l : ℝ) ≠ 0 := by positivity
    have p1 : (Real.log R / (R * (l : ℝ))) * ((l : ℝ) ^ 2 * (O₀ / (l : ℝ) ^ (2 * d.toNat))) ≤
        crudeErr d R l * (O₀ / R ^ 2) := by
      have hle : (Real.log R / (R * (l : ℝ))) * ((l : ℝ) ^ 2 * (O₀ / (l : ℝ) ^ (2 * d.toNat))) ≤
          ((l : ℝ) ^ 2 * Real.log R / (R * (l : ℝ) ^ (2 * d.toNat))) * O₀ := by
        have hrew : (Real.log R / (R * (l : ℝ))) * ((l : ℝ) ^ 2 * (O₀ / (l : ℝ) ^ (2 * d.toNat))) =
            ((l : ℝ) * Real.log R / (R * (l : ℝ) ^ (2 * d.toNat))) * O₀ := by
          field_simp
        rw [hrew]
        refine mul_le_mul_of_nonneg_right ?_ hO_nn
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by nlinarith) hlog_nn) (by positivity)
      exact hle.trans (occ_l2_log_div_R_l2d_le hR hl hO_nn)
    have p2 : (ζ / (l : ℝ) ^ 2) * ((l : ℝ) ^ 2 * (O₀ / (l : ℝ) ^ (2 * d.toNat))) ≤
        crudeErr d R l * (O₀ / R ^ 2) := by
      rw [show (ζ / (l : ℝ) ^ 2) * ((l : ℝ) ^ 2 * (O₀ / (l : ℝ) ^ (2 * d.toNat))) =
          (ζ / (l : ℝ) ^ (2 * d.toNat)) * O₀ by field_simp]
      exact occ_zeta_div_l2d_le hR hζ₀ hζ₁ hO_nn
    linarith
  have hAw_O2d : A_w * (O₀ / (l : ℝ) ^ (2 * d.toNat)) ≤ 2 * (crudeErr d R l * (O₀ / R ^ 2)) :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hl2_1) hAw_nn).trans
      hAw_l2O2d
  have hCs : 0 ≤ sigmaConst d := (sigmaConst_pos d).le
  have hpull_Mw :
      4 * Mw * K₀ +
        2 * (d.toNat : ℝ) * Mw *
          ((3 * C_read / (l : ℝ) ^ (2 * d.toNat) + 1 / (l : ℝ) ^ d.toNat) * O₀) +
        3 * ((2 * (d.toNat : ℝ) * Mw) * (sigmaConst d * (l : ℝ) ^ 2) *
          (2 * K₀ + (C_read / (l : ℝ) ^ (2 * d.toNat)) * O₀)) ≤
      (C_mw / s₁) *
        (4 * (A_w * K₀) +
          6 * (d.toNat : ℝ) * C_read * (A_w * (O₀ / (l : ℝ) ^ (2 * d.toNat))) +
          2 * (d.toNat : ℝ) * (A_w * (O₀ / (l : ℝ) ^ d.toNat)) +
          12 * (d.toNat : ℝ) * sigmaConst d * (A_w * ((l : ℝ) ^ 2 * K₀)) +
          6 * (d.toNat : ℝ) * sigmaConst d * C_read *
            (A_w * ((l : ℝ) ^ 2 * (O₀ / (l : ℝ) ^ (2 * d.toNat))))) := by
    have hrest_nn : 0 ≤ 4 * K₀ +
        2 * (d.toNat : ℝ) * ((3 * C_read / (l : ℝ) ^ (2 * d.toNat) + 1 / (l : ℝ) ^ d.toNat) * O₀) +
        6 * (d.toNat : ℝ) * (sigmaConst d * (l : ℝ) ^ 2) *
          (2 * K₀ + (C_read / (l : ℝ) ^ (2 * d.toNat)) * O₀) := by
      positivity
    calc
      4 * Mw * K₀ +
          2 * (d.toNat : ℝ) * Mw *
            ((3 * C_read / (l : ℝ) ^ (2 * d.toNat) + 1 / (l : ℝ) ^ d.toNat) * O₀) +
          3 * ((2 * (d.toNat : ℝ) * Mw) * (sigmaConst d * (l : ℝ) ^ 2) *
            (2 * K₀ + (C_read / (l : ℝ) ^ (2 * d.toNat)) * O₀))
        = Mw * (4 * K₀ +
            2 * (d.toNat : ℝ) * ((3 * C_read / (l : ℝ) ^ (2 * d.toNat) + 1 / (l : ℝ) ^ d.toNat) * O₀) +
            6 * (d.toNat : ℝ) * (sigmaConst d * (l : ℝ) ^ 2) *
              (2 * K₀ + (C_read / (l : ℝ) ^ (2 * d.toNat)) * O₀)) := by ring
      _ ≤ ((C_mw / s₁) * A_w) * (4 * K₀ +
            2 * (d.toNat : ℝ) * ((3 * C_read / (l : ℝ) ^ (2 * d.toNat) + 1 / (l : ℝ) ^ d.toNat) * O₀) +
            6 * (d.toNat : ℝ) * (sigmaConst d * (l : ℝ) ^ 2) *
              (2 * K₀ + (C_read / (l : ℝ) ^ (2 * d.toNat)) * O₀)) :=
          mul_le_mul_of_nonneg_right hMw_le hrest_nn
      _ = (C_mw / s₁) *
            (4 * (A_w * K₀) +
              6 * (d.toNat : ℝ) * C_read * (A_w * (O₀ / (l : ℝ) ^ (2 * d.toNat))) +
              2 * (d.toNat : ℝ) * (A_w * (O₀ / (l : ℝ) ^ d.toNat)) +
              12 * (d.toNat : ℝ) * sigmaConst d * (A_w * ((l : ℝ) ^ 2 * K₀)) +
              6 * (d.toNat : ℝ) * sigmaConst d * C_read *
                (A_w * ((l : ℝ) ^ 2 * (O₀ / (l : ℝ) ^ (2 * d.toNat))))) := by ring
  refine (mul_le_mul_of_nonneg_left hpull_Mw hC_wall).trans ?_
  have hinner :
      4 * (A_w * K₀) +
        6 * (d.toNat : ℝ) * C_read * (A_w * (O₀ / (l : ℝ) ^ (2 * d.toNat))) +
        2 * (d.toNat : ℝ) * (A_w * (O₀ / (l : ℝ) ^ d.toNat)) +
        12 * (d.toNat : ℝ) * sigmaConst d * (A_w * ((l : ℝ) ^ 2 * K₀)) +
        6 * (d.toNat : ℝ) * sigmaConst d * C_read *
          (A_w * ((l : ℝ) ^ 2 * (O₀ / (l : ℝ) ^ (2 * d.toNat)))) ≤
      (4 + 2 * (d.toNat : ℝ) * (8) +
        6 * (d.toNat : ℝ) * sigmaConst d * (4)) * B := by
    have b1 := mul_le_mul_of_nonneg_left hAw_K (by norm_num : (0 : ℝ) ≤ 4)
    have b2 := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hAw_O2d hCr).trans
        (show C_read * (2 * (crudeErr d R l * (O₀ / R ^ 2))) ≤ 2 * B by
          rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hCO_le_B (by norm_num)))
      (by positivity : 0 ≤ 6 * (d.toNat : ℝ))
    have b3 := mul_le_mul_of_nonneg_left hAw_Od (by positivity : 0 ≤ 2 * (d.toNat : ℝ))
    have b4 := mul_le_mul_of_nonneg_left hAw_l2K
      (by positivity : 0 ≤ 12 * (d.toNat : ℝ) * sigmaConst d)
    have b5 := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hAw_l2O2d hCr).trans
        (show C_read * (2 * (crudeErr d R l * (O₀ / R ^ 2))) ≤ 2 * B by
          rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hCO_le_B (by norm_num)))
      (by positivity : 0 ≤ 6 * (d.toNat : ℝ) * sigmaConst d)
    linarith only [b1,b2,b3,b4,b5]
  have hCmw_nn : 0 ≤ C_mw := by dsimp [C_mw]; positivity
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hinner (by positivity)) hC_wall).trans (le_of_eq ?_)
  dsimp [c_wall, C_mw, B]
  ring

/-- **Wall-bond part of Lemma 9.2 + Lemma 8.4 (`g:lem:walls`) + Equation `(8.4)`**. -/
theorem crude_wall_mean_le
    (π : Law Ω) (I : Ω → Region d L) (wall : Ω → Sites d L → Sites d L → Prop)
    [∀ ω, DecidableRel (wall ω)]
    {Z₀ Ystar : Region d L} {C_geo C_read C_wall ς s₁ ζ R : ℝ} {kc l : ℕ}
    (hZ₁_sub : thicken d 1 Z₀ ⊆ Ystar)
    (hbig_Z₁ : thicken d (sigmaRadius d * (l : ℝ)) (thicken d 1 Z₀) ⊆ Ystar)
    (hC_wall : 0 ≤ C_wall) (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) (hs₁ : 0 < s₁)
    (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1) (hR : 3 ≤ R) (hl : 1 ≤ l)
    (hkc_hi : ς * ζ * R < ((2 ^ (kc + 1) : ℕ) : ℝ))
    (hζR1 : 1 ≤ ζ * R)
    (hL : 96 * (d.toNat * l) + 8 * l + 6 < L)
    {wallCost : Ω → Rd → Sites d L → Sites d L → ℝ}
    {f₀ : TJConf (Sites d L) → H} {fRead : Ω → Rd → TJConf (Sites d L) → H}
    (hgeo : SurfaceCellLaw d π I wall C_geo s₁ R l)
    (hread : ReadingDecomp d π f₀ fRead C_read l)
    (hwall : ∀ ω, 0 < π.weight ω → ∀ s, ∀ e ∈ bonds d L (I ω)ᶜ, wall ω e.1 e.2 →
      wallCost ω s e.1 e.2 ≤
        C_wall * (ordCost (stdSign _) e.1 e.2 (fRead ω s) +
          ordCost (stdSign _) e.2 e.1 (fRead ω s) +
          Exclusion.siteWt (fRead ω s) e.1 / (l : ℝ) ^ d.toNat +
          sigmaAt d l e.1 (fRead ω s) + sigmaAt d l e.2 (fRead ω s))) :
    let c_wall := C_wall * (20 * C_geo / ς + 6 * C_geo) *
      (4 + 2 * (d.toNat : ℝ) * (8) +
        6 * (d.toNat : ℝ) * sigmaConst d * (4))
    π.mean (fun ω => ∑ s : Rd,
        ∑ e ∈ (bonds d L (I ω)ᶜ).filter
          (fun e => wall ω e.1 e.2 ∧ e.1 ∈ crudeLayer d (I ω) Z₀ (5 * ζ * R)),
          (1 / Whitney.whitneyScale ς kc (I ω) e.1 + 1 / (l : ℝ)) * wallCost ω s e.1 e.2) ≤
      (c_wall / s₁) * (ζ + (1 + C_read) * crudeErr d R l) *
        (kinetic d Ystar f₀ + occupation d Ystar f₀ / R ^ 2) := by
  intro c_wall
  let Z₁ := thicken d 1 Z₀
  let K₀ := kinetic d Ystar f₀
  let O₀ := occupation d Ystar f₀
  let Mw : ℝ := (C_geo / (l : ℝ)) *
    (((20 / ς) * Real.log R) / (s₁ * R) + (6 * ζ) / (s₁ * (l : ℝ)))
  have hMw_nn : 0 ≤ Mw := by
    dsimp [Mw]
    have := hgeo.C_geo_nonneg
    have := Real.log_nonneg (show (1 : ℝ) ≤ R by linarith)
    positivity
  have hwtE_mean : ∀ e ∈ bonds d L Z₁,
      π.mean (fun ω => wallBondWt I wall Z₁ ς ζ R kc l ω e) ≤ Mw := by
    intro e he
    have hadj : (torusGraph d.toNat L).Adj e.1 e.2 := (Finset.mem_filter.mp he).2
    exact mean_wall_weight_le π I wall Z₁ hgeo.C_geo_nonneg hs₁ hl hς₀ hζ₀ hζ₁ hR hkc_hi
      (by positivity) (by linarith) (hgeo.wall_prob e.1 e.2 hadj)
  have hWw_nn : ∀ ω, 0 < π.weight ω → ∀ x ∈ Z₁,
      0 ≤ wallSiteWt I wall Z₁ ς ζ R kc l ω x := fun ω _ x _ =>
    Finset.sum_nonneg fun y _ => wallBondWt_nonneg I wall Z₁ ς ζ R kc l ω (x, y)
  have hWw_mean : ∀ x ∈ Z₁,
      π.mean (fun ω => wallSiteWt I wall Z₁ ς ζ R kc l ω x) ≤ 2 * (d.toNat : ℝ) * Mw := by
    intro x hx
    unfold wallSiteWt
    rw [π.mean_sum]
    have hy_le : ∀ y ∈ Z₁.filter (fun y => (torusGraph d.toNat L).Adj x y),
        π.mean (fun ω => wallBondWt I wall Z₁ ς ζ R kc l ω (x, y)) ≤ Mw := by
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyZ₁, hadj⟩
      exact hwtE_mean (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hyZ₁⟩, hadj⟩)
    refine (Finset.sum_le_sum hy_le).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hdeg : (((Z₁.filter fun y => (torusGraph d.toNat L).Adj x y).card : ℕ) : ℝ) ≤
        2 * (d.toNat : ℝ) := by
      exact_mod_cast card_neighbors_in_le (d := d) Z₁ x
    exact mul_le_mul_of_nonneg_right hdeg hMw_nn
  refine (π.mean_le (wall_pointwise_le π I wall hC_wall hς₀ hς₁ hl hgeo hread hwall)).trans ?_
  rw [π.mean_scale, π.mean_add, π.mean_add]
  have hKZ₁ : kinetic d Z₁ f₀ ≤ K₀ := kinetic_mono hZ₁_sub f₀
  have hOZ₁ : occupation d Z₁ f₀ ≤ O₀ := occupation_mono hZ₁_sub f₀
  have hK_big : kinetic d (thicken d (sigmaRadius d * (l : ℝ)) Z₁) f₀ ≤ K₀ :=
    kinetic_mono hbig_Z₁ f₀
  have hO_big : occupation d (thicken d (sigmaRadius d * (l : ℝ)) Z₁) f₀ ≤ O₀ :=
    occupation_mono hbig_Z₁ f₀
  have hm1 : π.mean (fun ω => ∑ e ∈ bonds d L Z₁, wallBondWt I wall Z₁ ς ζ R kc l ω e *
      (2 * (ordCost (stdSign _) e.1 e.2 f₀ + ordCost (stdSign _) e.2 e.1 f₀))) ≤
      4 * Mw * K₀ := by
    rw [π.mean_sum]
    have he : ∀ e ∈ bonds d L Z₁,
        π.mean (fun ω => wallBondWt I wall Z₁ ς ζ R kc l ω e *
          (2 * (ordCost (stdSign _) e.1 e.2 f₀ + ordCost (stdSign _) e.2 e.1 f₀))) ≤
        Mw * (2 * (ordCost (stdSign _) e.1 e.2 f₀ + ordCost (stdSign _) e.2 e.1 f₀)) := by
      intro e he
      simp_rw [mul_comm (wallBondWt I wall Z₁ ς ζ R kc l _ e)]
      rw [π.mean_scale, mul_comm]
      have := Plaquette.ordCost_nonneg (stdSign _) e.1 e.2 f₀
      have := Plaquette.ordCost_nonneg (stdSign _) e.2 e.1 f₀
      exact mul_le_mul_of_nonneg_right (hwtE_mean e he) (by positivity)
    refine (Finset.sum_le_sum he).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_bonds_ordCost_symm]
    calc
      Mw * (2 * (2 * kinetic d Z₁ f₀)) = 4 * Mw * kinetic d Z₁ f₀ := by ring
      _ ≤ 4 * Mw * K₀ := mul_le_mul_of_nonneg_left hKZ₁ (by positivity)
  have hm2 : π.mean (fun ω => ∑ x ∈ Z₁, wallSiteWt I wall Z₁ ς ζ R kc l ω x *
      ((3 * C_read / (l : ℝ) ^ (2 * d.toNat) + 1 / (l : ℝ) ^ d.toNat) *
        Exclusion.siteWt f₀ x)) ≤
      2 * (d.toNat : ℝ) * Mw *
        ((3 * C_read / (l : ℝ) ^ (2 * d.toNat) + 1 / (l : ℝ) ^ d.toNat) * O₀) := by
    rw [π.mean_sum]
    have hx : ∀ x ∈ Z₁,
        π.mean (fun ω => wallSiteWt I wall Z₁ ς ζ R kc l ω x *
          ((3 * C_read / (l : ℝ) ^ (2 * d.toNat) + 1 / (l : ℝ) ^ d.toNat) *
            Exclusion.siteWt f₀ x)) ≤
        (2 * (d.toNat : ℝ) * Mw) *
          ((3 * C_read / (l : ℝ) ^ (2 * d.toNat) + 1 / (l : ℝ) ^ d.toNat) *
            Exclusion.siteWt f₀ x) := by
      intro x hx
      simp_rw [mul_comm (wallSiteWt I wall Z₁ ς ζ R kc l _ x)]
      rw [π.mean_scale, mul_comm]
      have := hread.C_read_nonneg; have := siteWt_nonneg f₀ x
      exact mul_le_mul_of_nonneg_right (hWw_mean x hx) (by positivity)
    refine (Finset.sum_le_sum hx).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← occupation_eq_sum_siteWt]
    have := hread.C_read_nonneg
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hOZ₁ (by positivity)) (by positivity)
  have hm3 : π.mean (fun ω => 3 * ∑ x ∈ Z₁, wallSiteWt I wall Z₁ ς ζ R kc l ω x *
      ∑ s : Rd, sigmaAt d l x (fRead ω s)) ≤
      3 * ((2 * (d.toNat : ℝ) * Mw) * (sigmaConst d * (l : ℝ) ^ 2) *
        (2 * K₀ + (C_read / (l : ℝ) ^ (2 * d.toNat)) * O₀)) := by
    rw [π.mean_scale]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hM2_nn : 0 ≤ 2 * (d.toNat : ℝ) * Mw := by positivity
    have hsig := mean_weighted_sum_readings_sigmaAt_le π hl hL hM2_nn
      (by norm_num : (1 : ℝ) ≤ 2)
      (by have := hread.C_read_nonneg; positivity : 0 ≤ C_read / (l : ℝ) ^ (2 * d.toNat))
      hWw_nn hWw_mean hread.holes_sum hread.ordCost_sum_le
    refine hsig.trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · have := hread.C_read_nonneg
      exact add_le_add (mul_le_mul_of_nonneg_left hK_big (by norm_num))
        (mul_le_mul_of_nonneg_left hO_big (by positivity))
    · have := sigmaConst_pos d; positivity
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hm1 hm2) hm3) hC_wall).trans ?_
  exact wall_algebra_le d hgeo.C_geo_nonneg hread.C_read_nonneg hC_wall hς₀ hs₁ hζ₀ hζ₁ hR hl
    (kinetic_nonneg d Ystar f₀) (occupation_nonneg d Ystar f₀)

end ComponentBounds

/-! ### Main Theorems: General-Dimension Estimate and 3D Proposition 11.1 (`g:prop:crude`) -/

section MainTheorems

/-- Explicit universal prefactor `C > 0` in Proposition 11.1, depending only on the dimension `d`,
the fixed Whitney aperture `ς`, and the uniform Section 8–10 constants (independent of
`K.C_read`, `ζ`, `s₁`, `R`, `l`, `L`, `Y`, `f₀`, and `π`). -/
def crudeConst (d : Dim) (K : CrudeConsts) (ς : ℝ) : ℝ :=
  let c_free := K.C_free * K.C_geo * (20 + 20 * (d.toNat : ℝ))
  let c_mark := K.C_mark * (20 * K.C_geo / ς) * sigmaConst d * (3)
  let c_wall := K.C_wall * (20 * K.C_geo / ς + 6 * K.C_geo) *
    (4 + 2 * (d.toNat : ℝ) * (8) +
      6 * (d.toNat : ℝ) * sigmaConst d * (4))
  let c_ii := K.C_edge * K.C_geo *
    (4 + 4 * (d.toNat : ℝ) * 2 +
      4 * (d.toNat : ℝ) * sigmaConst d * (3))
  2 * K.C_path * (c_free + c_mark + c_wall) + K.C_N * (3 * K.C_ang) + c_ii + 5 * K.C_geo + 1

lemma crudeConst_read_independent (d : Dim) (K : CrudeConsts) (ς c : ℝ) :
    crudeConst d { K with C_read := c } ς = crudeConst d K ς := rfl

lemma crudeConst_pos (d : Dim) {K : CrudeConsts} (hK : K.Valid) {ς : ℝ} (hς : 0 < ς) :
    0 < crudeConst d K ς := by
  unfold crudeConst
  rcases hK with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have := sigmaConst_pos d
  positivity

/-- **General-dimension Proposition 11.1 (`d : Dim`, finite `R, l, kc`)**:
Under the exact estimates of Sections 8–10, for any dimension `d ∈ {2, 3}`, any `3 ≤ R`, `1 ≤ l`,
`2^kc ≤ ς ζ R < 2^(kc + 1)`, `C_path * ς ≤ 1 / 2`, `sigmaRadius d * l + 2 ≤ (1 / 2) * ζ * R`, and
`96 * d * l + 8 * l + 6 < L`, the mean of `crudeQ` over `π` is bounded by
`(C / s₁) * (ζ + (1 + K.C_read) * crudeErr d R l) * (k_{Y^*}(f₀) + R⁻² n_{Y^*}(f₀))`. -/
theorem crude_mean_le_general (d : Dim) {L : ℕ} [NeZero L]
    {Ω Rd : Type} [Fintype Ω] [Fintype Rd]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (π : Law Ω) (I : Ω → Region d L) (wall : Ω → Sites d L → Sites d L → Prop)
    [∀ ω, DecidableRel (wall ω)]
    (Y : Region d L) (K : CrudeConsts) (hK : K.Valid)
    {ς ζ s₁ R : ℝ} {kc l : ℕ}
    (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) (hς_path : K.C_path * ς ≤ 1 / 2)
    (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1) (hs₁ : 0 < s₁)
    (hR : 3 ≤ R) (hl : 1 ≤ l)
    (hkc_lo : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hkc_hi : ς * ζ * R < ((2 ^ (kc + 1) : ℕ) : ℝ))
    (hlR : sigmaRadius d * (l : ℝ) + 2 ≤ (1 / 2) * ζ * R)
    (hL : 96 * (d.toNat * l) + 8 * l + 6 < L)
    (F : CrudeFields d L Ω Rd)
    (f₀ : TJConf (Sites d L) → H)
    (fRead : Ω → Rd → TJConf (Sites d L) → H)
    (hgeo : SurfaceCellLaw d π I wall K.C_geo s₁ R l)
    (hread : ReadingDecomp d π f₀ fRead K.C_read l)
    (hinp : CrudeSectionInputs d π I wall Y K ς ζ s₁ R kc l F f₀ fRead) :
    let Ystar := thicken d (ζ * R) Y
    π.mean (crudeQ d I Y ζ R F fRead) ≤
      (crudeConst d K ς / s₁) * (ζ + (1 + K.C_read) * crudeErr d R l) *
        (kinetic d Ystar f₀ + occupation d Ystar f₀ / R ^ 2) := by
  intro Ystar
  have hsig_nn : 0 ≤ sigmaRadius d * (l : ℝ) :=
    mul_nonneg (sigmaRadius_pos d).le (Nat.cast_nonneg l)
  have hζR4 : 4 ≤ ζ * R := by linarith
  obtain ⟨_, hY1_sub, hbig_Y1, _, hZ₁_sub, hbig_Z₀, hbig_Z₁⟩ :=
    crude_thicken_chain_subset (d := d) hς₀.le hK.C_path_nn hς_path hlR Y
  set Z₀ := thicken d (K.C_path * ς * ζ * R + 1) Y
  have hZ₀_sub : Z₀ ⊆ Ystar := (self_subset_thicken zero_le_one Z₀).trans hZ₁_sub
  -- Non-negative Section 8.4 majorants on `(I ω)ᶜ` so support enlargement requires no sign premise on `F`:
  let freeMaj : Ω → Rd → Sites d L → Sites d L → ℝ := fun ω s x y =>
    K.C_free * (ordCost (stdSign _) x y (fRead ω s) + ordCost (stdSign _) y x (fRead ω s))
  let markMaj : Ω → Rd → Sites d L → ℝ := fun ω s x =>
    K.C_mark * sigmaAt d l x (fRead ω s)
  let wallMaj : Ω → Rd → Sites d L → Sites d L → ℝ := fun ω s x y =>
    K.C_wall * (ordCost (stdSign _) x y (fRead ω s) + ordCost (stdSign _) y x (fRead ω s) +
      Exclusion.siteWt (fRead ω s) x / (l : ℝ) ^ d.toNat +
      sigmaAt d l x (fRead ω s) + sigmaAt d l y (fRead ω s))
  have hfreeMaj_nn : ∀ ω s x y, 0 ≤ freeMaj ω s x y := fun ω s x y => by
    dsimp [freeMaj]
    have := hK.C_free_nn
    have := Plaquette.ordCost_nonneg (stdSign _) x y (fRead ω s)
    have := Plaquette.ordCost_nonneg (stdSign _) y x (fRead ω s)
    positivity
  have hmarkMaj_nn : ∀ ω s x, 0 ≤ markMaj ω s x := fun ω s x =>
    mul_nonneg hK.C_mark_nn (sigmaAt_nonneg l x (fRead ω s))
  have hwallMaj_nn : ∀ ω s x y, 0 ≤ wallMaj ω s x y := fun ω s x y => by
    dsimp [wallMaj]
    have := hK.C_wall_nn
    have := Plaquette.ordCost_nonneg (stdSign _) x y (fRead ω s)
    have := Plaquette.ordCost_nonneg (stdSign _) y x (fRead ω s)
    have := siteWt_nonneg (fRead ω s) x
    have := sigmaAt_nonneg (d := d) l x (fRead ω s)
    have := sigmaAt_nonneg (d := d) l y (fRead ω s)
    positivity
  -- Pointwise draw inequality reducing term `(i)` via Lemma 10.1 + Lemma 9.2 + support inclusion:
  have hterm_i_pt : ∀ ω, 0 < π.weight ω →
      (∑ s : Rd, ∑ e ∈ nearSurfaceBonds d L (I ω) Y (4 * ζ * R), F.texBond ω s e.1 e.2) ≤
        2 * K.C_path *
          ((∑ s : Rd, ∑ e ∈ bonds d L (crudeLayer d (I ω) Z₀ (5 * ζ * R)),
              freeMaj ω s e.1 e.2) +
            (∑ s : Rd, ∑ x ∈ crudeLayer d (I ω) Z₀ (5 * ζ * R),
              (1 / Whitney.whitneyScale ς kc (I ω) x) * markMaj ω s x) +
            (∑ s : Rd, ∑ e ∈ (bonds d L (I ω)ᶜ).filter
                (fun e => wall ω e.1 e.2 ∧ e.1 ∈ crudeLayer d (I ω) Z₀ (5 * ζ * R)),
              (1 / Whitney.whitneyScale ς kc (I ω) e.1 + 1 / (l : ℝ)) * wallMaj ω s e.1 e.2)) +
        K.C_N * (∑ s : Rd, ∑ e ∈ nearSurfaceBonds d L (I ω) Y (4 * ζ * R),
          F.angleBond ω s e.1 e.2) := by
    intro ω hω
    rcases (I ω).eq_empty_or_nonempty with he | hI
    · simp [he, nearSurfaceBonds, crudeLayer, Whitney.torusDist, bonds]
    let B := nearSurfaceBonds d L (I ω) Y (4 * ζ * R)
    let E₁ := crudeLayer d (I ω) (thicken d 1 Y) (4 * ζ * R + 1)
    let near := withinWhitney d ς kc (I ω) K.C_path E₁
    let L₀ := crudeLayer d (I ω) Z₀ (5 * ζ * R)
    have hE₁_sub : E₁ ⊆ (I ω)ᶜ := crudeLayer_subset_compl (I ω) (thicken d 1 Y) (4 * ζ * R + 1)
    have hB_sub : B ⊆ bonds d L E₁ :=
      nearSurfaceBonds_subset_bonds_crudeLayer (I ω) Y (4 * ζ * R)
    have hnear_sub : (I ω)ᶜ.filter near ⊆ L₀ :=
      withinWhitney_subset_crudeLayer hK.C_path_nn hkc_lo hς_path (by linarith) (I ω) Y
    have hs_each : ∀ s : Rd,
        ∑ e ∈ B, F.texBond ω s e.1 e.2 ≤
          2 * K.C_path *
            ((∑ e ∈ bonds d L L₀, freeMaj ω s e.1 e.2) +
              (∑ x ∈ L₀, (1 / Whitney.whitneyScale ς kc (I ω) x) * markMaj ω s x) +
              (∑ e ∈ (bonds d L (I ω)ᶜ).filter (fun e => wall ω e.1 e.2 ∧ e.1 ∈ L₀),
                (1 / Whitney.whitneyScale ς kc (I ω) e.1 + 1 / (l : ℝ)) * wallMaj ω s e.1 e.2)) +
          K.C_N * (∑ e ∈ B, F.angleBond ω s e.1 e.2) := by
      intro s
      have hg := hinp.gradG_le ω hω s
      have hwb : ∑ e ∈ B, F.whitneyBond ω s e.1 e.2 ≤ ∑ e ∈ bonds d L E₁, F.whitneyBond ω s e.1 e.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun e _ _ =>
          hinp.whitneyBond_nonneg ω hω s e.1 e.2
      have hp := hinp.paths_le ω hω hI s E₁ hE₁_sub
      have hf_sub : (bonds d L (I ω)ᶜ).filter (fun e => near e.1 ∧ near e.2) ⊆ bonds d L L₀ := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨hb, hn1, hn2⟩
        rcases Finset.mem_filter.mp hb with ⟨hp_prod, hadj⟩
        rcases Finset.mem_product.mp hp_prod with ⟨he1, he2⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr
            ⟨hnear_sub (Finset.mem_filter.mpr ⟨he1, hn1⟩),
             hnear_sub (Finset.mem_filter.mpr ⟨he2, hn2⟩)⟩, hadj⟩
      have hwall_sub : (bonds d L (I ω)ᶜ).filter (fun e => wall ω e.1 e.2 ∧ near e.1) ⊆
          (bonds d L (I ω)ᶜ).filter (fun e => wall ω e.1 e.2 ∧ e.1 ∈ L₀) := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨hb, hw_e, hn1⟩
        have he1E : e.1 ∈ (I ω)ᶜ := (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).1
        exact Finset.mem_filter.mpr ⟨hb, hw_e, hnear_sub (Finset.mem_filter.mpr ⟨he1E, hn1⟩)⟩
      have hf1 : ∑ e ∈ (bonds d L (I ω)ᶜ).filter (fun e => near e.1 ∧ near e.2),
          F.freeCost ω s e.1 e.2 ≤ ∑ e ∈ bonds d L L₀, freeMaj ω s e.1 e.2 :=
        (Finset.sum_le_sum fun e he => hinp.free_le ω hω s e (Finset.mem_filter.mp he).1).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hf_sub fun e _ _ => hfreeMaj_nn ω s e.1 e.2)
      have hm1 : ∑ x ∈ (I ω)ᶜ.filter near,
          (1 / Whitney.whitneyScale ς kc (I ω) x) * F.markCost ω s x ≤
          ∑ x ∈ L₀, (1 / Whitney.whitneyScale ς kc (I ω) x) * markMaj ω s x := by
        refine (Finset.sum_le_sum fun x hx => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hnear_sub fun x _ _ =>
            mul_nonneg (by have := Whitney.whitneyScale_pos ς kc (I ω) x; positivity)
              (hmarkMaj_nn ω s x))
        have := Whitney.whitneyScale_pos ς kc (I ω) x
        exact mul_le_mul_of_nonneg_left
          (hinp.mark_le ω hω s x (Finset.mem_filter.mp hx).1) (by positivity)
      have hw1 : ∑ e ∈ (bonds d L (I ω)ᶜ).filter (fun e => wall ω e.1 e.2 ∧ near e.1),
          (1 / Whitney.whitneyScale ς kc (I ω) e.1 + 1 / (l : ℝ)) * F.wallCost ω s e.1 e.2 ≤
          ∑ e ∈ (bonds d L (I ω)ᶜ).filter (fun e => wall ω e.1 e.2 ∧ e.1 ∈ L₀),
            (1 / Whitney.whitneyScale ς kc (I ω) e.1 + 1 / (l : ℝ)) * wallMaj ω s e.1 e.2 := by
        refine (Finset.sum_le_sum fun e he => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hwall_sub fun e _ _ =>
            mul_nonneg (by have := Whitney.whitneyScale_pos ς kc (I ω) e.1; positivity)
              (hwallMaj_nn ω s e.1 e.2))
        rcases Finset.mem_filter.mp he with ⟨hb, hw_e, _⟩
        have := Whitney.whitneyScale_pos ς kc (I ω) e.1
        exact mul_le_mul_of_nonneg_left (hinp.wall_le ω hω s e hb hw_e) (by positivity)
      have hpath_maj := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hf1 hm1) hw1) hK.C_path_nn
      linarith
    refine (Finset.sum_le_sum fun s _ => hs_each s).trans (le_of_eq ?_)
    dsimp only [L₀, B]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Apply `π.mean` to `crudeQ = (i) + (ii) + (iii)` and insert the 6 component theorems:
  unfold crudeQ
  rw [π.mean_add, π.mean_add]
  have hb_iii := crude_term_iii_mean_le π I wall Y hs₁ hζ₀ hR hgeo hread
  have hb_ii := crude_term_ii_mean_le π I wall Y hK.C_edge_nn hs₁ hζ₀ hR hl hL hY1_sub hbig_Y1
    hgeo hread hinp.edge_le
  have hb_free := crude_free_mean_le π I wall (Ystar := Ystar) hZ₀_sub hK.C_free_nn hs₁ hζ₀ hζ₁ hR
    hgeo hread (freeCost := freeMaj) (fun _ _ _ _ _ => le_rfl)
  have hb_mark := crude_mark_mean_le π I wall (Ystar := Ystar) hbig_Z₀ hK.C_mark_nn hς₀ hs₁ hζ₀ hζ₁
    hR hl hkc_hi hL hgeo hread (markCost := markMaj) (fun _ _ _ _ _ => le_rfl)
  have hb_wall := crude_wall_mean_le π I wall (Ystar := Ystar) hZ₁_sub hbig_Z₁ hK.C_wall_nn hς₀ hς₁
    hs₁ hζ₀ hζ₁ hR hl hkc_hi (by linarith) hL hgeo hread (wallCost := wallMaj)
    (fun _ _ _ _ _ _ => le_rfl)
  have hangle : π.mean (fun ω => ∑ s : Rd,
        ∑ e ∈ nearSurfaceBonds d L (I ω) Y (4 * ζ * R), F.angleBond ω s e.1 e.2) ≤
      π.mean (fun ω => ∑ s : Rd,
        ∑ e ∈ bonds d L (crudeLayer d (I ω) (thicken d 1 Y) (4 * ζ * R + 1)), F.angleBond ω s e.1 e.2) := by
    exact π.mean_le fun ω hω => Finset.sum_le_sum fun s _ =>
      Finset.sum_le_sum_of_subset_of_nonneg
        (nearSurfaceBonds_subset_bonds_crudeLayer (I ω) Y (4 * ζ * R))
        (fun e _ _ => hinp.angle_nonneg ω hω s e.1 e.2)
  have hb_ang := hangle.trans (hinp.angles_mean_le.trans
    (crude_angle_rhs_le hK.C_read_nn hK.C_ang_nn hs₁ hζ₀ hζ₁ hR hl Ystar f₀))
  have hread_nn := hK.C_read_nn
  have hwide (c : ℝ) (hc : 0 ≤ c) :
      (c / s₁) * (ζ + crudeErr d R l) * (kinetic d Ystar f₀ + occupation d Ystar f₀ / R ^ 2) ≤
      (c / s₁) * (ζ + (1 + K.C_read) * crudeErr d R l) *
        (kinetic d Ystar f₀ + occupation d Ystar f₀ / R ^ 2) := by
    have he := crudeErr_nonneg d (by linarith : (1:ℝ) ≤ R) l
    have hk := kinetic_nonneg d Ystar f₀
    have ho := occupation_nonneg d Ystar f₀
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_right (le_mul_of_one_le_left he (by linarith)) ζ) (by positivity)) (by positivity)
  have hb_iii := hb_iii.trans (hwide _ (mul_nonneg (by norm_num) hK.C_geo_nn))

  dsimp only [Ystar] at hb_iii hb_ii hb_free hb_mark hb_wall hb_ang ⊢
  have hb_i : π.mean (fun ω =>
      ∑ s : Rd, ∑ e ∈ nearSurfaceBonds d L (I ω) Y (4 * ζ * R), F.texBond ω s e.1 e.2) ≤
      ((2 * K.C_path *
          ((K.C_free * K.C_geo * (20 + 20 * (d.toNat : ℝ))) +
            (K.C_mark * (20 * K.C_geo / ς) * sigmaConst d * (3)) +
            (K.C_wall * (20 * K.C_geo / ς + 6 * K.C_geo) *
              (4 + 2 * (d.toNat : ℝ) * (8) +
                6 * (d.toNat : ℝ) * sigmaConst d * (4)))) +
        K.C_N * (3 * K.C_ang)) / s₁) *
      (ζ + (1 + K.C_read) * crudeErr d R l) *
        (kinetic d (thicken d (ζ * R) Y) f₀ + occupation d (thicken d (ζ * R) Y) f₀ / R ^ 2) := by
    refine (π.mean_le hterm_i_pt).trans ?_
    rw [π.mean_add, π.mean_scale, π.mean_add, π.mean_add, π.mean_scale]
    have h1 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hb_free hb_mark) hb_wall)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hK.C_path_nn)
    have h2 := mul_le_mul_of_nonneg_left hb_ang hK.C_N_nn
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    ring
  have hE_nn : 0 ≤ (1 / s₁) * (ζ + (1 + K.C_read) * crudeErr d R l) *
      (kinetic d (thicken d (ζ * R) Y) f₀ + occupation d (thicken d (ζ * R) Y) f₀ / R ^ 2) := by
    have := crudeErr_nonneg d (by linarith : (1 : ℝ) ≤ R) l
    have := kinetic_nonneg d (thicken d (ζ * R) Y) f₀
    have := occupation_nonneg d (thicken d (ζ * R) Y) f₀
    positivity
  refine (add_le_add (add_le_add hb_i hb_ii) hb_iii).trans ?_
  refine (le_add_of_nonneg_right hE_nn).trans (le_of_eq ?_)
  unfold crudeConst
  ring

/-- **Proposition 11.1 (`g:prop:crude`) in dimension three (`d = .d3`)**:
For any exponent `2 / 5 < lam < 1 / 2`, cell-scale law `l(R) = ⌈R ^ lam⌉₊`, and fixed small
Whitney parameter `0 < ς ≤ 1` with `K.C_path * ς ≤ 1 / 2`, there exist a universal constant
`C > 0` (`crudeConst .d3 K ς`) and a dimensionless error function `ε : ℝ → ℝ`
(`ε R = (1 + K.C_read) * crudeErr .d3 R ⌈R ^ lam⌉₊`, independent of `ζ, s₁, L, Y, f₀, π`) such that:
1. `ε R → 0` as `R → ∞` (`Tendsto ε atTop (𝓝 0)`), and
2. for every collar parameter `0 < ζ ≤ 1`, there exists `R₀ ≥ 3` such that for all `R ≥ R₀`
   (where `1 ≤ ς ζ R` so `kc = dyadicCutoff ς ζ R` satisfies `2^kc ≤ ς ζ R < 2^(kc + 1)`),
   all `s₁ > 0`, all `L > 96 * (3 * ⌈R ^ lam⌉₊) + 8 * ⌈R ^ lam⌉₊ + 6`, and all inputs from
   Sections 8–10,
   `π.mean (crudeQ .d3 I Y ζ R F fRead) ≤ (C / s₁) * (ζ + ε R) * (k_{Y^*}(f₀) + R⁻² n_{Y^*}(f₀))`. -/
theorem proposition_11_1
    (K : CrudeConsts) (hK : K.Valid)
    {lam ς : ℝ} (hlo : 2 / 5 < lam) (hhi : lam < 1 / 2)
    (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) (hς_path : K.C_path * ς ≤ 1 / 2) :
    ∃ (C : ℝ) (ε : ℝ → ℝ),
      C = crudeConst .d3 K ς ∧ 0 < C ∧
      (∀ R, ε R = (1 + K.C_read) * crudeErr .d3 R ⌈R ^ lam⌉₊) ∧
      Tendsto ε atTop (𝓝 0) ∧
      ∀ {ζ : ℝ}, 0 < ζ → ζ ≤ 1 →
        ∃ R₀ : ℝ, 3 ≤ R₀ ∧
          ∀ {R s₁ : ℝ}, R₀ ≤ R → 0 < s₁ →
            1 ≤ ς * ζ * R ∧
            (∀ {L : ℕ} [NeZero L] {Ω Rd : Type} [Fintype Ω] [Fintype Rd]
              {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
              (π : Law Ω) (I : Ω → Region .d3 L)
              (wall : Ω → Sites .d3 L → Sites .d3 L → Prop) [∀ ω, DecidableRel (wall ω)]
              (Y : Region .d3 L) (F : CrudeFields .d3 L Ω Rd)
              (f₀ : TJConf (Sites .d3 L) → H)
              (fRead : Ω → Rd → TJConf (Sites .d3 L) → H),
              let l := ⌈R ^ lam⌉₊
              let kc := dyadicCutoff ς ζ R
              96 * (3 * l) + 8 * l + 6 < L →
              SurfaceCellLaw .d3 π I wall K.C_geo s₁ R l →
              ReadingDecomp .d3 π f₀ fRead K.C_read l →
              CrudeSectionInputs .d3 π I wall Y K ς ζ s₁ R kc l F f₀ fRead →
              π.mean (crudeQ .d3 I Y ζ R F fRead) ≤
                (C / s₁) * (ζ + ε R) *
                  (kinetic .d3 (thicken .d3 (ζ * R) Y) f₀ +
                    occupation .d3 (thicken .d3 (ζ * R) Y) f₀ / R ^ 2)) := by
  refine ⟨crudeConst .d3 K ς, fun R => (1 + K.C_read) * crudeErr .d3 R ⌈R ^ lam⌉₊, rfl,
    crudeConst_pos .d3 hK hς₀, fun _ => rfl, by simpa using (tendsto_crudeErr_d3_zero hlo hhi).const_mul (1 + K.C_read), ?_⟩
  intro ζ hζ₀ hζ₁
  have hlam_pos : 0 < lam := by linarith
  have hlam_lt1 : lam < 1 := by linarith
  have hsig_pos : 0 < sigmaRadius .d3 := sigmaRadius_pos .d3
  have htarget_pos : 0 < (1 / 4) * ζ / sigmaRadius .d3 := by positivity
  have hev := (tendsto_ceil_rpow_div_R_zero hlam_pos hlam_lt1).eventually
    (gt_mem_nhds htarget_pos)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hev
  let R₀ : ℝ := max 3 (max R₁ (max (1 / (ς * ζ)) (8 / ζ)))
  have hR₀3 : 3 ≤ R₀ := le_max_left _ _
  refine ⟨R₀, hR₀3, ?_⟩
  intro R s₁ hRR₀ hs₁
  have hR3 : 3 ≤ R := hR₀3.trans hRR₀
  have hR_pos : 0 < R := by linarith
  have hRR₁ : R₁ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hRR₀
  have hR_ςζ : 1 / (ς * ζ) ≤ R :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hRR₀
  have hR_8ζ : 8 / ζ ≤ R :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hRR₀
  have h1_ςζR : 1 ≤ ς * ζ * R := by
    have hmul := mul_le_mul_of_nonneg_left hR_ςζ (show 0 ≤ ς * ζ by positivity)
    have hne : ς * ζ ≠ 0 := by positivity
    have hcancel : (ς * ζ) * (1 / (ς * ζ)) = 1 := by field_simp
    linarith
  have h2_quarter : 2 ≤ (1 / 4) * ζ * R := by
    have hmul := mul_le_mul_of_nonneg_left hR_8ζ (show 0 ≤ (1 / 4) * ζ by positivity)
    have hne : ζ ≠ 0 := hζ₀.ne'
    have hcancel : ((1 / 4) * ζ) * (8 / ζ) = 2 := by field_simp; ring
    linarith
  have hl_ratio : (⌈R ^ lam⌉₊ : ℝ) / R < (1 / 4) * ζ / sigmaRadius .d3 := hR₁ R hRR₁
  have hl_sig : sigmaRadius .d3 * (⌈R ^ lam⌉₊ : ℝ) ≤ (1 / 4) * ζ * R := by
    have h1 := (div_lt_div_iff₀ hR_pos hsig_pos).mp hl_ratio
    linarith
  have hlR : sigmaRadius .d3 * (⌈R ^ lam⌉₊ : ℝ) + 2 ≤ (1 / 2) * ζ * R := by linarith
  have hl1 : 1 ≤ ⌈R ^ lam⌉₊ :=
    (Nat.one_le_ceil_iff).mpr (lt_of_lt_of_le zero_lt_one (Real.one_le_rpow (by linarith) hlam_pos.le))
  obtain ⟨hkc_lo, hkc_hi⟩ := dyadicCutoff_spec h1_ςζR
  refine ⟨h1_ςζR, ?_⟩
  intro L _ Ω Rd _ _ H _ _ π I wall _ Y F f₀ fRead l kc hL hgeo hread hinp
  exact crude_mean_le_general .d3 π I wall Y K hK hς₀ hς₁ hς_path hζ₀ hζ₁ hs₁ hR3 hl1
    hkc_lo hkc_hi hlR hL F f₀ fRead hgeo hread hinp

/-- **Rescaled grid-cube corollary (`R² q_Q` bounded on `Q^+ = enlarged .d3 L q z`)** as applied in
Sections 13.3 and 14.3 when `Q = cube q z` (`z ∈ corners .d3 L q`), `s₁ = q / R`, and `ζ * R ≤ q`. -/
theorem proposition_11_1_gridCube {L q : ℕ} [NeZero L]
    {Ω Rd : Type} [Fintype Ω] [Fintype Rd]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hq : 0 < q) (hqL : q ∣ L) {z : Sites .d3 L} (hz : z ∈ corners .d3 L q)
    (π : Law Ω) (I : Ω → Region .d3 L) (wall : Ω → Sites .d3 L → Sites .d3 L → Prop)
    [∀ ω, DecidableRel (wall ω)]
    (K : CrudeConsts) (hK : K.Valid)
    {ς ζ R : ℝ} {kc l : ℕ}
    (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) (hς_path : K.C_path * ς ≤ 1 / 2)
    (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1) (hζq : ζ * R ≤ (q : ℝ))
    (hR : 3 ≤ R) (hl : 1 ≤ l)
    (hkc_lo : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hkc_hi : ς * ζ * R < ((2 ^ (kc + 1) : ℕ) : ℝ))
    (hlR : sigmaRadius .d3 * (l : ℝ) + 2 ≤ (1 / 2) * ζ * R)
    (hL : 96 * (3 * l) + 8 * l + 6 < L)
    (F : CrudeFields .d3 L Ω Rd)
    (f₀ : TJConf (Sites .d3 L) → H)
    (fRead : Ω → Rd → TJConf (Sites .d3 L) → H)
    (hgeo : SurfaceCellLaw .d3 π I wall K.C_geo ((q : ℝ) / R) R l)
    (hread : ReadingDecomp .d3 π f₀ fRead K.C_read l)
    (hinp : CrudeSectionInputs .d3 π I wall (cube q z) K ς ζ ((q : ℝ) / R) R kc l F f₀ fRead) :
    π.mean (fun ω => R ^ 2 * crudeQ .d3 I (cube q z) ζ R F fRead ω) ≤
      (crudeConst .d3 K ς / ((q : ℝ) / R)) * (ζ + (1 + K.C_read) * crudeErr .d3 R l) *
        (R ^ 2 * kinetic .d3 (enlarged .d3 L q z) f₀ +
          occupation .d3 (enlarged .d3 L q z) f₀) := by
  have hR_pos : 0 < R := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hs₁ : 0 < (q : ℝ) / R := div_pos hq_pos hR_pos
  have hmain := crude_mean_le_general .d3 π I wall (cube q z) K hK hς₀ hς₁ hς_path hζ₀ hζ₁
    hs₁ hR hl hkc_lo hkc_hi hlR hL F f₀ fRead hgeo hread hinp
  rw [π.mean_scale]
  have hmul := mul_le_mul_of_nonneg_left hmain (sq_nonneg R)
  have hK_mono := kinetic_thicken_cube_le_enlarged hq hqL hz hζq f₀
  have hO_mono := occupation_thicken_cube_le_enlarged hq hqL hz hζq f₀
  have hR_ne : R ≠ 0 := hR_pos.ne'
  have hrew : R ^ 2 * ((crudeConst .d3 K ς / ((q : ℝ) / R)) * (ζ + (1 + K.C_read) * crudeErr .d3 R l) *
      (kinetic .d3 (thicken .d3 (ζ * R) (cube q z)) f₀ +
        occupation .d3 (thicken .d3 (ζ * R) (cube q z)) f₀ / R ^ 2)) =
      (crudeConst .d3 K ς / ((q : ℝ) / R)) * (ζ + (1 + K.C_read) * crudeErr .d3 R l) *
        (R ^ 2 * kinetic .d3 (thicken .d3 (ζ * R) (cube q z)) f₀ +
          occupation .d3 (thicken .d3 (ζ * R) (cube q z)) f₀) := by
    field_simp
  rw [hrew] at hmul
  refine hmul.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · exact add_le_add (mul_le_mul_of_nonneg_left hK_mono (sq_nonneg R)) hO_mono
  · have := hK.C_read_nn
    have := crudeConst_pos .d3 hK hς₀
    have := crudeErr_nonneg .d3 (by linarith : (1 : ℝ) ≤ R) l
    positivity

end MainTheorems
end WeakExchange.Crude
