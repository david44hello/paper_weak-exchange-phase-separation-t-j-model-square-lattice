-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Local
public import WeakExchange.Surface
public import WeakExchange.WhitneyGrid
public import HubbardDoping.Main.Loops
import Mathlib

/-!
# Local singlet-loop, two-hole, and reading-summed `Σ(x)` bounds (Section 8.4)

This module proves the local lattice estimates of Section 8.4 on arbitrary torus subsets
`Z₀ : Region d L` in any dimension `d : Dim` (`d ∈ {2, 3}`), together with their interaction
with exchange-reading decompositions `f_s` (Lemma 8.2):

* `occupation_eq_sum_siteWt`, `kinetic_mono`, `occupation_mono`, `thicken_thicken_subset`:
  monotonicity and additivity helpers for `WeakExchange.Local` and `WeakExchange.Surface.thicken`.
* `closeHoleWt` and `sigmaAt`: the local two-hole indicator weight `h_{4l}(x)` and the operator
  expectation `⟨f(X̂; x), Σ(x) f(X̂; x)⟩` at site `x`.
* `weighted_sum_readings_singletIn_le`: local version of equation (8.3) (`g:eq:loops`) for
  pairs of spins within distance `b` of a hole, summed over readings `s` via Lemma 8.2 along the
  closed loop walks of `HubbardDoping.Loops` before multiplying by site weights.
* `weighted_sum_readings_closeHoleWt_le`: local sliding-box exclusion proof of the two-hole part
  of equation (8.3) from `HubbardCoexistence.Phys.Exclusion.box_exclusion_const`.
* `sum_sigmaAt_le` and `mean_weighted_sum_readings_sigmaAt_le`: equation (8.4) (`g:eq:Sigma`)
  and its surface-averaged reading-summed counterpart used in Proposition 11.1 (`g:prop:crude`).
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Crude

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface HubbardDoping
open scoped BigOperators InnerProductSpace

/-! ### Monotonicity and site-decomposition helpers for `Local` and `thicken` -/

section LocalHelpers
variable {d : Dim} {L : ℕ} [NeZero L]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma dim_two_le_toNat (d : Dim) : 2 ≤ d.toNat := by
  cases d <;> decide

omit [InnerProductSpace ℝ H] in
lemma siteWt_nonneg (f : TJConf (Sites d L) → H) (x : Sites d L) :
    0 ≤ Exclusion.siteWt f x := by
  unfold Exclusion.siteWt
  exact Finset.sum_nonneg fun _ _ => by split <;> positivity

omit [InnerProductSpace ℝ H] in
lemma occupation_eq_sum_siteWt (d : Dim) {L : ℕ} [NeZero L]
    (Y : Region d L) (f : TJConf (Sites d L) → H) :
    occupation d Y f = ∑ x ∈ Y, Exclusion.siteWt f x := by
  unfold occupation Exclusion.siteWt
  have hcard : ∀ ξ : TJConf (Sites d L),
      ((holes ξ ∩ Y).card : ℝ) * ‖f ξ‖ ^ 2 =
        ∑ x ∈ Y, if ξ x = none then ‖f ξ‖ ^ 2 else 0 := by
    intro ξ
    have hfilt : holes ξ ∩ Y = Y.filter (fun x => ξ x = none) := by
      ext x
      simp [and_comm]
    rw [hfilt, ← Finset.sum_boole, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    split <;> simp
  simp_rw [hcard]
  exact Finset.sum_comm

omit [InnerProductSpace ℝ H] in
lemma occupation_nonneg (d : Dim) {L : ℕ} [NeZero L]
    (Y : Region d L) (f : TJConf (Sites d L) → H) :
    0 ≤ occupation d Y f := by
  rw [occupation_eq_sum_siteWt]
  exact Finset.sum_nonneg fun x _ => siteWt_nonneg f x

omit [InnerProductSpace ℝ H] in
lemma occupation_mono {Y₁ Y₂ : Region d L} (h : Y₁ ⊆ Y₂)
    (f : TJConf (Sites d L) → H) :
    occupation d Y₁ f ≤ occupation d Y₂ f := by
  rw [occupation_eq_sum_siteWt, occupation_eq_sum_siteWt]
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ => siteWt_nonneg f x

lemma bonds_mono {Y₁ Y₂ : Region d L} (h : Y₁ ⊆ Y₂) :
    bonds d L Y₁ ⊆ bonds d L Y₂ := by
  intro e he
  rcases Finset.mem_filter.mp he with ⟨hp, hadj⟩
  rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h h1, h h2⟩, hadj⟩

lemma kinetic_nonneg (d : Dim) {L : ℕ} [NeZero L]
    (Y : Region d L) (f : TJConf (Sites d L) → H) :
    0 ≤ kinetic d Y f := by
  unfold kinetic
  exact Finset.sum_nonneg fun e _ => Plaquette.ordCost_nonneg _ e.1 e.2 f

lemma kinetic_mono {Y₁ Y₂ : Region d L} (h : Y₁ ⊆ Y₂)
    (f : TJConf (Sites d L) → H) :
    kinetic d Y₁ f ≤ kinetic d Y₂ f := by
  unfold kinetic
  exact Finset.sum_le_sum_of_subset_of_nonneg (bonds_mono h)
    fun e _ _ => Plaquette.ordCost_nonneg _ e.1 e.2 f

lemma self_subset_thicken {r : ℝ} (hr : 0 ≤ r) (Y : Region d L) :
    Y ⊆ thicken d r Y := by
  intro x hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, x, hx, ?_⟩
  rw [Whitney.torusMaxDist_self, Nat.cast_zero]
  exact hr

lemma thicken_mono {r₁ r₂ : ℝ} {Y₁ Y₂ : Region d L} (hr : r₁ ≤ r₂) (hY : Y₁ ⊆ Y₂) :
    thicken d r₁ Y₁ ⊆ thicken d r₂ Y₂ := by
  intro x hx
  rcases (Finset.mem_filter.mp hx).2 with ⟨y, hy, hdist⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, y, hY hy, hdist.trans hr⟩

lemma thicken_thicken_subset {r₁ r₂ : ℝ} (Y : Region d L) :
    thicken d r₁ (thicken d r₂ Y) ⊆ thicken d (r₁ + r₂) Y := by
  intro x hx
  rcases (Finset.mem_filter.mp hx).2 with ⟨y, hy, hxy⟩
  rcases (Finset.mem_filter.mp hy).2 with ⟨z, hz, hyz⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, z, hz, ?_⟩
  have htri : (torusMaxDist x z : ℝ) ≤ (torusMaxDist x y : ℝ) + (torusMaxDist y z : ℝ) := by
    exact_mod_cast Whitney.torusMaxDist_triangle x y z
  linarith

end LocalHelpers

/-! ### Concrete Section 8.4 quantities `closeHoleWt` and `sigmaAt` -/

section Defs
variable {d : Dim} {L : ℕ} [NeZero L]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Weight of a hole at `x` having another hole within periodic maximum-norm distance `b`
(for `b = 4 l`, this is the expectation of `h_{4l}(x)` in Section 8.4). -/
def closeHoleWt (d : Dim) {L : ℕ} [NeZero L] (b : ℕ) (x : Sites d L)
    (f : TJConf (Sites d L) → H) : ℝ :=
  ∑ η, if η x = none ∧ ∃ z ∈ holes η, z ≠ x ∧ torusMaxDist x z ≤ b then ‖f η‖ ^ 2 else 0

/-- The Section 8.4 local correlation and two-hole operator expectation
`∑_{i, X̂} ⟨f(X̂; x), Σ(x) f(X̂; x)⟩` at site `x`, with cell scale `l` and dimension `d`:
`l^(-d) ∑_{|y-x| ≤ 1} ∑_{|p-x| ≤ 4l} P_{yp} + l^(-2d) ∑_{|p-x|, |p'-x| ≤ 4l} P_{pp'} + h_{4l}(x)`. -/
def sigmaAt (d : Dim) {L : ℕ} [NeZero L] (l : ℕ) (x : Sites d L)
    (f : TJConf (Sites d L) → H) : ℝ :=
  (1 / (l : ℝ) ^ d.toNat) *
      (∑ y ∈ thicken d 1 {x}, ∑ p ∈ thicken d (4 * (l : ℝ)) {x},
        singletIn y p (fun η => η x = none) f) +
    (1 / (l : ℝ) ^ (2 * d.toNat)) *
      (∑ p ∈ thicken d (4 * (l : ℝ)) {x}, ∑ p' ∈ thicken d (4 * (l : ℝ)) {x},
        singletIn p p' (fun η => η x = none) f) +
    closeHoleWt d (4 * l) x f

omit [InnerProductSpace ℝ H] in
lemma closeHoleWt_nonneg (b : ℕ) (x : Sites d L) (f : TJConf (Sites d L) → H) :
    0 ≤ closeHoleWt d b x f := by
  unfold closeHoleWt
  exact Finset.sum_nonneg fun _ _ => by split <;> positivity

omit [InnerProductSpace ℝ H] in
lemma singletIn_nonneg (y p : Sites d L) (Q : TJConf (Sites d L) → Prop) [DecidablePred Q]
    (f : TJConf (Sites d L) → H) :
    0 ≤ singletIn y p Q f := by
  unfold singletIn
  exact Finset.sum_nonneg fun _ _ => by split <;> positivity

omit [InnerProductSpace ℝ H] in
lemma sigmaAt_nonneg (l : ℕ) (x : Sites d L) (f : TJConf (Sites d L) → H) :
    0 ≤ sigmaAt d l x f := by
  unfold sigmaAt
  refine add_nonneg (add_nonneg ?_ ?_) (closeHoleWt_nonneg _ x f)
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => singletIn_nonneg _ _ _ f)
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => singletIn_nonneg _ _ _ f)

/-! #### Reading conservation identities (Lemma 8.2, first claim) -/

section Readings
variable {Rd : Type} [Fintype Rd]

/-- Readings preserve the distribution of the hole set. The spins may mix. -/
def PreservesHoles (fS : Rd → TJConf (Sites d L) → H) (f₀ : TJConf (Sites d L) → H) : Prop :=
  ∀ φ : Finset (Sites d L) → ℝ, ∑ s, (∑ η, φ (holes η) * ‖fS s η‖ ^ 2) =
    ∑ η, φ (holes η) * ‖f₀ η‖ ^ 2

omit [InnerProductSpace ℝ H] in
lemma sum_readings_siteWt {fS : Rd → TJConf (Sites d L) → H} {f₀ : TJConf (Sites d L) → H}
    (hnorm : PreservesHoles fS f₀) (x : Sites d L) :
    ∑ s : Rd, Exclusion.siteWt (fS s) x = Exclusion.siteWt f₀ x := by
  simpa only [Exclusion.siteWt, Exclusion.mem_holes, ite_mul, one_mul, zero_mul] using
    hnorm (fun X => if x ∈ X then 1 else 0)

omit [InnerProductSpace ℝ H] in
lemma sum_readings_occupation {fS : Rd → TJConf (Sites d L) → H} {f₀ : TJConf (Sites d L) → H}
    (hnorm : PreservesHoles fS f₀) (Y : Region d L) :
    ∑ s : Rd, occupation d Y (fS s) = occupation d Y f₀ := by
  simp_rw [occupation_eq_sum_siteWt]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => sum_readings_siteWt hnorm x

omit [InnerProductSpace ℝ H] in
lemma sum_readings_closeHoleWt {fS : Rd → TJConf (Sites d L) → H} {f₀ : TJConf (Sites d L) → H}
    (hnorm : PreservesHoles fS f₀) (b : ℕ) (x : Sites d L) :
    ∑ s : Rd, closeHoleWt d b x (fS s) = closeHoleWt d b x f₀ := by
  simpa only [closeHoleWt, Exclusion.mem_holes, ite_mul, one_mul, zero_mul] using
    hnorm (fun X => if x ∈ X ∧ ∃ z ∈ X, z ≠ x ∧ torusMaxDist x z ≤ b then 1 else 0)

end Readings
end Defs

/-! ### Part 1 of Equation (8.3): Local loop walks and reading-summed `singletIn` -/

section LocalLoops
variable {d : Dim} {L : ℕ} [NeZero L]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Sum of `siteWt` along the initial endpoints of a walk. -/
def walkSiteWt (f : TJConf (Sites d L) → H) : Sites d L → List (Sites d L) → ℝ
  | _, [] => 0
  | x, y :: l => Exclusion.siteWt f x + walkSiteWt f y l

lemma sum_readings_pathCost_le {Rd : Type} [Fintype Rd]
    {fS : Rd → TJConf (Sites d L) → H} {f₀ : TJConf (Sites d L) → H}
    {A_kin B_occ : ℝ}
    (hbond : ∀ u v : Sites d L, (torusGraph d.toNat L).Adj u v →
      ∑ s : Rd, ordCost (stdSign _) u v (fS s) ≤
        A_kin * ordCost (stdSign _) u v f₀ + B_occ * Exclusion.siteWt f₀ u)
    (x : Sites d L) :
    ∀ {z : Sites d L} {w : List (Sites d L)},
      Plaquette.IsWalk (torusGraph d.toNat L).Adj z w →
      ∑ s : Rd, Plaquette.pathCost (stdSign _) (fS s) (x + z) (w.map (x + ·)) ≤
        A_kin * Plaquette.pathCost (stdSign _) f₀ (x + z) (w.map (x + ·)) +
          B_occ * walkSiteWt f₀ (x + z) (w.map (x + ·))
  | _, [], _ => by simp [Plaquette.pathCost, walkSiteWt]
  | z, y :: w, hw => by
      simp only [List.map_cons, Plaquette.pathCost, walkSiteWt, Finset.sum_add_distrib]
      have h1 := hbond (x + z) (x + y) (Plaquette.adj_add_left hw.1)
      have h2 := sum_readings_pathCost_le hbond x hw.2
      linarith

private lemma mem_thicken_add_of_dist {Rw : ℝ} {Z₀ : Region d L} {x z : Sites d L}
    (hx : x ∈ Z₀) (hz : (torusMaxDist 0 z : ℝ) ≤ Rw) :
    x + z ∈ thicken d Rw Z₀ := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, ?_⟩
  have heq : torusMaxDist (x + z) x = torusMaxDist 0 z := by
    calc
      torusMaxDist (x + z) x = torusMaxDist (z + x) (0 + x) := by rw [add_comm, zero_add]
      _ = torusMaxDist z 0 := Whitney.torusMaxDist_add_right z 0 x
      _ = torusMaxDist 0 z := Whitney.torusMaxDist_comm z 0
  rwa [heq]

private lemma weighted_sum_ordCost_translate_le {Z₀ : Region d L} {wt : Sites d L → ℝ}
    {M Rw : ℝ} (hM : 0 ≤ M) (hwt : ∀ x ∈ Z₀, 0 ≤ wt x ∧ wt x ≤ M)
    {z y : Sites d L} (hadj : (torusGraph d.toNat L).Adj z y)
    (hz : (torusMaxDist 0 z : ℝ) ≤ Rw) (hy : (torusMaxDist 0 y : ℝ) ≤ Rw)
    (f₀ : TJConf (Sites d L) → H) :
    ∑ x ∈ Z₀, wt x * ordCost (stdSign _) (x + z) (x + y) f₀ ≤
      M * kinetic d (thicken d Rw Z₀) f₀ := by
  have h1 : ∑ x ∈ Z₀, wt x * ordCost (stdSign _) (x + z) (x + y) f₀ ≤
      M * ∑ x ∈ Z₀, ordCost (stdSign _) (x + z) (x + y) f₀ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_right (hwt x hx).2 (Plaquette.ordCost_nonneg _ _ _ f₀)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hM)
  let g : Sites d L → Sites d L × Sites d L := fun x => (x + z, x + y)
  have hg_inj : Set.InjOn g (Z₀ : Set (Sites d L)) := by
    intro x₁ _ x₂ _ heq
    exact add_right_cancel (congrArg Prod.fst heq)
  have hg_sub : Z₀.image g ⊆ bonds d L (thicken d Rw Z₀) := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨mem_thicken_add_of_dist hx hz, mem_thicken_add_of_dist hx hy⟩,
        Plaquette.adj_add_left hadj⟩
  have himg : ∑ x ∈ Z₀, ordCost (stdSign _) (x + z) (x + y) f₀ =
      ∑ e ∈ Z₀.image g, ordCost (stdSign _) e.1 e.2 f₀ :=
    (Finset.sum_image (f := fun e : Sites d L × Sites d L =>
      ordCost (stdSign _) e.1 e.2 f₀) fun x₁ hx₁ x₂ hx₂ h => hg_inj hx₁ hx₂ h).symm
  rw [himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg hg_sub fun e _ _ =>
    Plaquette.ordCost_nonneg _ e.1 e.2 f₀

omit [InnerProductSpace ℝ H] in
private lemma weighted_sum_siteWt_translate_le {Z₀ : Region d L} {wt : Sites d L → ℝ}
    {M Rw : ℝ} (hM : 0 ≤ M) (hwt : ∀ x ∈ Z₀, 0 ≤ wt x ∧ wt x ≤ M)
    {z : Sites d L} (hz : (torusMaxDist 0 z : ℝ) ≤ Rw)
    (f₀ : TJConf (Sites d L) → H) :
    ∑ x ∈ Z₀, wt x * Exclusion.siteWt f₀ (x + z) ≤
      M * occupation d (thicken d Rw Z₀) f₀ := by
  have h1 : ∑ x ∈ Z₀, wt x * Exclusion.siteWt f₀ (x + z) ≤
      M * ∑ x ∈ Z₀, Exclusion.siteWt f₀ (x + z) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_right (hwt x hx).2 (siteWt_nonneg f₀ _)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hM)
  rw [occupation_eq_sum_siteWt]
  have hsub : Z₀.image (· + z) ⊆ thicken d Rw Z₀ := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    exact mem_thicken_add_of_dist hx hz
  rw [← Finset.sum_image (f := Exclusion.siteWt f₀)
    (fun x₁ _ x₂ _ h => add_right_cancel h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => siteWt_nonneg f₀ u

private lemma weighted_sum_pathCost_le {Z₀ : Region d L} {wt : Sites d L → ℝ}
    {M Rw : ℝ} (hM : 0 ≤ M) (hwt : ∀ x ∈ Z₀, 0 ≤ wt x ∧ wt x ≤ M)
    (f₀ : TJConf (Sites d L) → H) :
    ∀ {z : Sites d L} {w : List (Sites d L)},
      Plaquette.IsWalk (torusGraph d.toNat L).Adj z w →
      (∀ p ∈ z :: w, (torusMaxDist 0 p : ℝ) ≤ Rw) →
      ∑ x ∈ Z₀, wt x * Plaquette.pathCost (stdSign _) f₀ (x + z) (w.map (x + ·)) ≤
        M * (w.length : ℝ) * kinetic d (thicken d Rw Z₀) f₀
  | _, [], _, _ => by simp [Plaquette.pathCost]
  | z, y :: w, hw, hdist => by
      simp only [List.map_cons, Plaquette.pathCost, mul_add, Finset.sum_add_distrib,
        List.length_cons]
      have hz := hdist z List.mem_cons_self
      have hy := hdist y (List.mem_cons_of_mem z List.mem_cons_self)
      have h1 := weighted_sum_ordCost_translate_le hM hwt hw.1 hz hy f₀
      have h2 := weighted_sum_pathCost_le hM hwt f₀ hw.2
        (fun p hp => hdist p (List.mem_cons_of_mem z hp))
      push_cast
      linarith

omit [InnerProductSpace ℝ H] in
private lemma weighted_sum_walkSiteWt_le {Z₀ : Region d L} {wt : Sites d L → ℝ}
    {M Rw : ℝ} (hM : 0 ≤ M) (hwt : ∀ x ∈ Z₀, 0 ≤ wt x ∧ wt x ≤ M)
    (f₀ : TJConf (Sites d L) → H) :
    ∀ {z : Sites d L} {w : List (Sites d L)},
      (∀ p ∈ z :: w, (torusMaxDist 0 p : ℝ) ≤ Rw) →
      ∑ x ∈ Z₀, wt x * walkSiteWt f₀ (x + z) (w.map (x + ·)) ≤
        M * (w.length : ℝ) * occupation d (thicken d Rw Z₀) f₀
  | _, [], _ => by simp [walkSiteWt]
  | z, y :: w, hdist => by
      simp only [List.map_cons, walkSiteWt, mul_add, Finset.sum_add_distrib, List.length_cons]
      have hz := hdist z List.mem_cons_self
      have h1 := weighted_sum_siteWt_translate_le hM hwt hz f₀
      have h2 := weighted_sum_walkSiteWt_le hM hwt f₀
        (fun p hp => hdist p (List.mem_cons_of_mem z hp))
      push_cast
      linarith

private lemma torusMaxDist_le_length_of_isWalk :
    ∀ {z : Sites d L} {w : List (Sites d L)},
      Plaquette.IsWalk (torusGraph d.toNat L).Adj z w →
      ∀ p ∈ z :: w, torusMaxDist z p ≤ w.length
  | _, [], _, p, hp => by
      rcases List.mem_singleton.mp hp with rfl
      simp [Whitney.torusMaxDist_self]
  | z, y :: w, hw, p, hp => by
      rcases List.mem_cons.mp hp with rfl | hp'
      · simp [Whitney.torusMaxDist_self]
      · have h1 := Whitney.torusMaxDist_triangle z y p
        have h2 : torusMaxDist z y = 1 := Whitney.torusMaxDist_of_adj hw.1
        have h3 := torusMaxDist_le_length_of_isWalk hw.2 p hp'
        simp only [List.length_cons]
        omega

private lemma singletIn_route_pointwise_le
    {l : List (Sites d L)} {p q r v w : Sites d L} {n : ℕ}
    (a1 : (torusGraph d.toNat L).Adj (Plaquette.walkLast 0 l) p)
    (a2 : (torusGraph d.toNat L).Adj p q)
    (a3 : (torusGraph d.toNat L).Adj q r)
    (a4 : (torusGraph d.toNat L).Adj r (Plaquette.walkLast 0 l))
    (hq : Plaquette.walkLast 0 l ≠ q) (hpr : p ≠ r)
    (hv : Plaquette.walkPerm 0 l p = v) (hw : Plaquette.walkPerm 0 l q = w)
    (hN1 : (Plaquette.loop 0 l p q r).length ≤ n)
    (hN2 : (Plaquette.loop 0 l r q p).length ≤ n)
    (ψ : TJConf (Sites d L) → H) (x : Sites d L) :
    singletIn (x + v) (x + w) (fun η => η x = none) ψ ≤
      (n : ℝ) * (2 * Plaquette.pathCost (stdSign _) ψ (x + 0) ((Plaquette.loop 0 l p q r).map (x + ·)) +
        Plaquette.pathCost (stdSign _) ψ (x + 0) ((Plaquette.loop 0 l r q p).map (x + ·))) := by
  have inj : Function.Injective (x + · : Sites d L → Sites d L) := add_right_injective x
  have e1 := Plaquette.loop_map (x + ·) 0 l p q r
  have e2 := Plaquette.loop_map (x + ·) 0 l r q p
  have el : Plaquette.walkLast (x + 0) (l.map (x + ·)) = x + Plaquette.walkLast 0 l :=
    Plaquette.walkLast_map (x + ·) 0 l
  have eg : ∀ z, Plaquette.walkPerm (x + 0) (l.map (x + ·)) (x + z) =
      x + Plaquette.walkPerm 0 l z :=
    fun z => Loops.walkPerm_map_inj inj 0 z l
  have h1 : Plaquette.walkLast (x + 0) (l.map (x + ·)) ≠ x + p := by rw [el]; exact inj.ne a1.1
  have h2 : Plaquette.walkLast (x + 0) (l.map (x + ·)) ≠ x + q := by rw [el]; exact inj.ne hq
  have h3 : Plaquette.walkLast (x + 0) (l.map (x + ·)) ≠ x + r := by rw [el]; exact inj.ne a4.1.symm
  have c1 := Loops.walkPerm_loop_conj h1 h2 h3 (inj.ne a2.1) (inj.ne hpr) (inj.ne a3.1)
  have c2 := Loops.walkPerm_loop_conj h3 h2 h1 (inj.ne a3.1.symm)
    (inj.ne hpr.symm) (inj.ne a2.1.symm)
  obtain ⟨k0, k1⟩ := Loops.walkPerm_mem_loop (p := x + p) (q := x + q) h3
  have ginj := (Plaquette.walkPerm (0 : Sites d L) l).injective
  rw [eg, eg, eg] at c1 c2
  rw [eg] at k0 k1
  rw [← hv, ← hw]
  have main := Plaquette.singletIn_le_of_loops (stdSign _) ψ (x := x + 0)
    (i := x + Plaquette.walkPerm 0 l p)
    (j := x + Plaquette.walkPerm 0 l q)
    (k := x + Plaquette.walkPerm 0 l r)
    (l₁ := Plaquette.loop (x + 0) (l.map (x + ·)) (x + p) (x + q) (x + r))
    (l₂ := Plaquette.loop (x + 0) (l.map (x + ·)) (x + r) (x + q) (x + p))
    (n := n)
    (by rw [e1, List.length_map]; exact hN1)
    (by rw [e2, List.length_map]; exact hN2)
    (Plaquette.walkLast_loop ..) (Plaquette.walkLast_loop ..) c1 c2
    (inj.ne (ginj.ne a2.1)) (inj.ne (ginj.ne hpr)) (inj.ne (ginj.ne a3.1)) k0 k1
    (fun y hy => Plaquette.mem_loop_symm hy)
  rw [e1, e2] at main
  have hmain : singletIn (x + Plaquette.walkPerm 0 l p) (x + Plaquette.walkPerm 0 l q)
      (fun η => η x = none) ψ ≤
      (n : ℝ) * (2 * Plaquette.pathCost (stdSign _) ψ x ((Plaquette.loop 0 l p q r).map (x + ·)) +
        Plaquette.pathCost (stdSign _) ψ x ((Plaquette.loop 0 l r q p).map (x + ·))) := by
    simpa only [add_zero] using main
  simpa only [hv, hw, add_zero] using hmain

private lemma exists_nat_corner_bounded {n b : ℕ} (hn : 2 ≤ n)
    {u u' : Fin n → ℤ} (hu : ∀ j, |u j| ≤ b) (hu' : ∀ j, |u' j| ≤ b)
    (h0 : u ≠ 0) (h0' : u' ≠ 0) (hne : u ≠ u') :
    let K : ℕ := 12 * (n * b) + b + 3
    ∃ (p : Fin n → ℤ) (j k : Fin n) (a c : ℤ) (l : List (Fin n → ℤ)),
      j ≠ k ∧ (a = 1 ∨ a = -1) ∧ (c = 1 ∨ c = -1) ∧
      Plaquette.IsWalk Plaquette.IntStep 0 l ∧
      l.length ≤ 12 * (n * b) ∧
      Plaquette.walkLast 0 l = p + Pi.single k c ∧
      (Plaquette.walkPerm 0 l)⁻¹ u = p ∧
      (Plaquette.walkPerm 0 l)⁻¹ u' = p + Pi.single j a ∧
      (∀ q ∈ (0 : Fin n → ℤ) :: l, ∀ i, |q i| ≤ (K : ℤ)) ∧
      (∀ i, |(p + Pi.single k c : Fin n → ℤ) i| ≤ (K : ℤ)) ∧
      (∀ i, |p i| ≤ (K : ℤ)) ∧
      (∀ i, |(p + Pi.single j a : Fin n → ℤ) i| ≤ (K : ℤ)) ∧
      (∀ i, |(p + Pi.single j a + Pi.single k c : Fin n → ℤ) i| ≤ (K : ℤ)) := by
  intro K
  obtain ⟨p, j, k, a, c, hjk, ha, hc, l, hw, hl, hlast, hp, hq⟩ :=
    Loops.exists_toCorner hn h0 h0' hne hu hu'
  have hK_ge : ((12 * (n * b) : ℕ) : ℤ) + 3 ≤ (K : ℤ) := by
    have : 12 * (n * b) + 3 ≤ K := by dsimp [K]; omega
    exact_mod_cast this
  have hwalk : ∀ q ∈ (0 : Fin n → ℤ) :: l, ∀ i, |q i| ≤ ((12 * (n * b) : ℕ) : ℤ) := by
    intro q hq i
    have h1 := Loops.abs_le_of_isWalk (m := 0) hw (by simp) q hq i
    have h2 : ((0 + l.length : ℕ) : ℤ) ≤ ((12 * (n * b) : ℕ) : ℤ) :=
      Int.ofNat_le.mpr (by simpa using hl)
    exact h1.trans h2
  have hwK : ∀ q ∈ (0 : Fin n → ℤ) :: l, ∀ i, |q i| ≤ (K : ℤ) := fun q hq i => by
    have := hwalk q hq i; linarith
  have hz := hwalk _ (hlast ▸ Plaquette.walkLast_mem 0 l)
  have hsing : ∀ (i i' : Fin n) (e : ℤ), (e = 1 ∨ e = -1) →
      |(Pi.single i e : Fin n → ℤ) i'| ≤ 1 := by
    intro i i' e he
    by_cases h : i' = i
    · subst h; rw [Pi.single_eq_same]; rcases he with rfl | rfl <;> norm_num
    · rw [Pi.single_eq_of_ne h]; norm_num
  have hzK : ∀ i, |(p + Pi.single k c : Fin n → ℤ) i| ≤ (K : ℤ) := fun i => by
    have := hz i; linarith
  have hpK : ∀ i, |p i| ≤ (K : ℤ) := fun i => by
    have e1 := abs_le.mp (hz i)
    have e2 := abs_le.mp (hsing k i c hc)
    rw [Pi.add_apply] at e1
    rw [abs_le]; constructor <;> linarith
  have hqK : ∀ i, |(p + Pi.single j a : Fin n → ℤ) i| ≤ (K : ℤ) := fun i => by
    have e1 := abs_le.mp (hz i)
    have e2 := abs_le.mp (hsing k i c hc)
    have e3 := abs_le.mp (hsing j i a ha)
    rw [Pi.add_apply] at e1
    rw [abs_le, Pi.add_apply]; constructor <;> linarith
  have hrK : ∀ i, |(p + Pi.single j a + Pi.single k c : Fin n → ℤ) i| ≤ (K : ℤ) := fun i => by
    have e1 := abs_le.mp (hz i)
    have e3 := abs_le.mp (hsing j i a ha)
    rw [Pi.add_apply] at e1
    rw [abs_le, Pi.add_apply, Pi.add_apply]; constructor <;> linarith
  exact ⟨p, j, k, a, c, l, hjk, ha, hc, hw, hl, hlast, hp, hq, hwK, hzK, hpK, hqK, hrK⟩

private lemma toTorus_ne_of_ne_at {n L' K : ℕ} (h2KL : 2 * K < L')
    {q1 q2 : Fin n → ℤ} (h1 : ∀ i, |q1 i| ≤ (K : ℤ)) (h2 : ∀ i, |q2 i| ≤ (K : ℤ))
    {j : Fin n} (hne : q1 j ≠ q2 j) :
    (Plaquette.toTorus q1 : Site n L') ≠ Plaquette.toTorus q2 := by
  intro heq
  refine hne (Plaquette.coord_eq_of_toTorus_eq heq ?_)
  have e1 := abs_le.mp (h1 j)
  have e2 := abs_le.mp (h2 j)
  have hKL_int : 2 * (K : ℤ) < (L' : ℤ) := by exact_mod_cast h2KL
  rw [abs_lt]; constructor <;> linarith

private lemma walkPerm_toTorus_eq {n L' K : ℕ} (h2KL : 2 * K < L')
    {l : List (Fin n → ℤ)} (hwK : ∀ q ∈ (0 : Fin n → ℤ) :: l, ∀ i, |q i| ≤ (K : ℤ))
    {v v' : Fin n → ℤ} (hvK : ∀ i, |v i| ≤ (K : ℤ))
    (h : (Plaquette.walkPerm 0 l)⁻¹ v = v') :
    Plaquette.walkPerm (0 : Site n L') (l.map Plaquette.toTorus) (Plaquette.toTorus v') =
      Plaquette.toTorus v := by
  have hinj : Set.InjOn (Plaquette.toTorus : (Fin n → ℤ) → Site n L')
      {q | ∀ i, |q i| ≤ (K : ℤ)} :=
    fun q1 h1 q2 h2 heq => funext fun j =>
      by_contra fun hne => toTorus_ne_of_ne_at h2KL h1 h2 hne heq
  have hF0 : (Plaquette.toTorus (0 : Fin n → ℤ) : Site n L') = 0 := by
    funext t; simp [Plaquette.toTorus]
  have hmap := Loops.walkPerm_inv_map_injOn hinj hwK hvK
  rw [h, hF0] at hmap
  exact (Equiv.Perm.inv_eq_iff_eq.mp hmap).symm

private lemma exists_nat_torus_route {n L' b : ℕ} (hn : 2 ≤ n)
    (hL : 24 * (n * b) + 2 * b + 6 < L')
    {u u' : Fin n → ℤ} (hu : ∀ j, |u j| ≤ b) (hu' : ∀ j, |u' j| ≤ b)
    (h0 : u ≠ 0) (h0' : u' ≠ 0) (hne : u ≠ u') :
    ∃ (l_tor : List (Site n L')) (P Q R' : Site n L'),
      Plaquette.IsWalk (torusGraph n L').Adj 0 l_tor ∧
      l_tor.length ≤ 12 * (n * b) ∧
      (torusGraph n L').Adj (Plaquette.walkLast 0 l_tor) P ∧
      (torusGraph n L').Adj P Q ∧
      (torusGraph n L').Adj Q R' ∧
      (torusGraph n L').Adj R' (Plaquette.walkLast 0 l_tor) ∧
      Plaquette.walkLast 0 l_tor ≠ Q ∧
      P ≠ R' ∧
      Plaquette.walkPerm 0 l_tor P = Plaquette.toTorus u ∧
      Plaquette.walkPerm 0 l_tor Q = Plaquette.toTorus u' := by
  obtain ⟨p, j, k, a, c, l, hjk, ha, hc, hw, hl, hlast, hp, hq, hwK, hzK, hpK, hqK, hrK⟩ :=
    exists_nat_corner_bounded hn hu hu' h0 h0' hne
  have h2KL : 2 * (12 * (n * b) + b + 3) < L' := by omega
  have hL2 : 2 ≤ L' := by omega
  have huK : ∀ i, |u i| ≤ ((12 * (n * b) + b + 3 : ℕ) : ℤ) := fun i =>
    (hu i).trans (Nat.cast_le.mpr (by omega))
  have hu'K : ∀ i, |u' i| ≤ ((12 * (n * b) + b + 3 : ℕ) : ℤ) := fun i =>
    (hu' i).trans (Nat.cast_le.mpr (by omega))
  have hF0 : (Plaquette.toTorus (0 : Fin n → ℤ) : Site n L') = 0 := by
    funext t; simp [Plaquette.toTorus]
  have hlast' : Plaquette.walkLast (0 : Site n L') (l.map Plaquette.toTorus) =
      Plaquette.toTorus (p + Pi.single k c) := by
    rw [← hF0, Plaquette.walkLast_map, hlast]
  have g1 : Plaquette.IsWalk (torusGraph n L').Adj 0 (l.map Plaquette.toTorus) := by
    rw [← hF0]
    exact Plaquette.isWalk_map Plaquette.toTorus (fun _ _ h => Plaquette.adj_of_intStep hL2 h) hw
  have g2 : (l.map (Plaquette.toTorus : _ → Site n L')).length ≤ 12 * (n * b) := by
    rw [List.length_map]; exact hl
  have g3 : (torusGraph n L').Adj (Plaquette.walkLast 0 (l.map Plaquette.toTorus))
      (Plaquette.toTorus p) := by
    rw [hlast']; exact Plaquette.adj_of_intStep hL2 (Loops.intStep_symm (Loops.intStep_add p k hc))
  have g4 : (torusGraph n L').Adj (Plaquette.toTorus p) (Plaquette.toTorus (p + Pi.single j a)) :=
    Plaquette.adj_of_intStep hL2 (Loops.intStep_add p j ha)
  have g5 : (torusGraph n L').Adj (Plaquette.toTorus (p + Pi.single j a))
      (Plaquette.toTorus (p + Pi.single j a + Pi.single k c)) :=
    Plaquette.adj_of_intStep hL2 (Loops.intStep_add _ k hc)
  have g6 : (torusGraph n L').Adj (Plaquette.toTorus (p + Pi.single j a + Pi.single k c))
      (Plaquette.walkLast 0 (l.map Plaquette.toTorus)) := by
    rw [hlast']
    refine Plaquette.adj_of_intStep hL2 (Loops.intStep_symm ?_)
    rw [add_right_comm]; exact Loops.intStep_add _ j ha
  have g7 : Plaquette.walkLast (0 : Site n L') (l.map Plaquette.toTorus) ≠
      Plaquette.toTorus (p + Pi.single j a) := by
    rw [hlast']
    refine toTorus_ne_of_ne_at h2KL hzK hqK (j := j) ?_
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjk]
    rcases ha with rfl | rfl <;> omega
  have g8 : (Plaquette.toTorus p : Site n L') ≠
      Plaquette.toTorus (p + Pi.single j a + Pi.single k c) := by
    refine toTorus_ne_of_ne_at h2KL hpK hrK (j := j) ?_
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjk]
    rcases ha with rfl | rfl <;> omega
  exact ⟨l.map Plaquette.toTorus, Plaquette.toTorus p,
    Plaquette.toTorus (p + Pi.single j a),
    Plaquette.toTorus (p + Pi.single j a + Pi.single k c),
    g1, g2, g3, g4, g5, g6, g7, g8,
    walkPerm_toTorus_eq h2KL hwK huK hp,
    walkPerm_toTorus_eq h2KL hwK hu'K hq⟩

/-- Pointwise closed-walk bound for a single offset pair `(u, u')`, keeping the two loop lists
explicit so readings can be summed before site weights. -/
private lemma exists_offset_loops {b : ℕ} (hb : 1 ≤ b)
    (hL : 24 * (d.toNat * b) + 2 * b + 6 < L)
    {u u' : Fin d.toNat → ℤ} (hu : ∀ j, |u j| ≤ b) (hu' : ∀ j, |u' j| ≤ b)
    (h0 : u ≠ 0) (h0' : u' ≠ 0) (hne : u ≠ u') :
    ∃ l₁ l₂ : List (Sites d L),
      Plaquette.IsWalk (torusGraph d.toNat L).Adj 0 l₁ ∧
      Plaquette.IsWalk (torusGraph d.toNat L).Adj 0 l₂ ∧
      l₁.length ≤ 24 * (d.toNat * b) + 4 ∧
      l₂.length ≤ 24 * (d.toNat * b) + 4 ∧
      (∀ w ∈ (0 : Sites d L) :: l₁,
        (torusMaxDist 0 w : ℝ) ≤ ((24 * d.toNat + 4) * b : ℕ)) ∧
      (∀ w ∈ (0 : Sites d L) :: l₂,
        (torusMaxDist 0 w : ℝ) ≤ ((24 * d.toNat + 4) * b : ℕ)) ∧
      ∀ (ψ : TJConf (Sites d L) → H) (x : Sites d L),
        singletIn (x + Plaquette.toTorus u) (x + Plaquette.toTorus u')
          (fun η => η x = none) ψ ≤
          ((24 * (d.toNat * b) + 4 : ℕ) : ℝ) *
            (2 * Plaquette.pathCost (stdSign _) ψ (x + 0) (l₁.map (x + ·)) +
              Plaquette.pathCost (stdSign _) ψ (x + 0) (l₂.map (x + ·))) := by
  obtain ⟨l_tor, P, Q, R', hw1, hlen, ha1, ha2, ha3, ha4, hneq, hpr, hpu, hqu'⟩ :=
    exists_nat_torus_route (dim_two_le_toNat d) hL hu hu' h0 h0' hne
  let l₁ : List (Sites d L) := Plaquette.loop 0 l_tor P Q R'
  let l₂ : List (Sites d L) := Plaquette.loop 0 l_tor R' Q P
  have hsym : ∀ u₁ u₂, (torusGraph d.toNat L).Adj u₁ u₂ → (torusGraph d.toNat L).Adj u₂ u₁ :=
    fun _ _ h => h.symm
  have hW1 : Plaquette.IsWalk (torusGraph d.toNat L).Adj 0 l₁ :=
    Plaquette.isWalk_loop hsym hw1 ha1 ha2 ha3 ha4
  have hW2 : Plaquette.IsWalk (torusGraph d.toNat L).Adj 0 l₂ :=
    Plaquette.isWalk_loop hsym hw1 ha4.symm ha3.symm ha2.symm ha1.symm
  have hN1 : l₁.length ≤ 24 * (d.toNat * b) + 4 := by
    dsimp [l₁]; rw [Plaquette.length_loop]; omega
  have hN2 : l₂.length ≤ 24 * (d.toNat * b) + 4 := by
    dsimp [l₂]; rw [Plaquette.length_loop]; omega
  have hn_le_Rw : 24 * (d.toNat * b) + 4 ≤ (24 * d.toNat + 4) * b := by
    have : 4 ≤ 4 * b := by omega
    have : 24 * (d.toNat * b) = (24 * d.toNat) * b := by ring
    have : (24 * d.toNat + 4) * b = (24 * d.toNat) * b + 4 * b := by ring
    omega
  have hmem_dist : ∀ w ∈ (0 : Sites d L) :: l₁,
      (torusMaxDist 0 w : ℝ) ≤ ((24 * d.toNat + 4) * b : ℕ) := fun w hw_mem =>
    Nat.cast_le.mpr ((torusMaxDist_le_length_of_isWalk hW1 w hw_mem).trans (hN1.trans hn_le_Rw))
  have hmem_dist2 : ∀ w ∈ (0 : Sites d L) :: l₂,
      (torusMaxDist 0 w : ℝ) ≤ ((24 * d.toNat + 4) * b : ℕ) := fun w hw_mem =>
    Nat.cast_le.mpr ((torusMaxDist_le_length_of_isWalk hW2 w hw_mem).trans (hN2.trans hn_le_Rw))
  exact ⟨l₁, l₂, hW1, hW2, hN1, hN2, hmem_dist, hmem_dist2, fun ψ x =>
    singletIn_route_pointwise_le (d := d) ha1 ha2 ha3 ha4 hneq hpr hpu hqu' hN1 hN2 ψ x⟩

/-- Deterministic (`ω`-independent) per-site majorant for `∑_s singletIn (x + u) (x + u')`
constructed from the canonical loop walks of `exists_offset_loops`. -/
private def offsetMajorant {b : ℕ} (hb : 1 ≤ b) (hL : 24 * (d.toNat * b) + 2 * b + 6 < L)
    (A_kin B_occ : ℝ) (f₀ : TJConf (Sites d L) → H)
    (u u' : Fin d.toNat → ℤ) (x : Sites d L) : ℝ :=
  open Classical in
  if h : (∀ j, |u j| ≤ (b : ℤ)) ∧ (∀ j, |u' j| ≤ (b : ℤ)) ∧ u ≠ 0 ∧ u' ≠ 0 ∧ u ≠ u' then
    let ex := exists_offset_loops (d := d) (H := H) hb hL h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    let l₁ := ex.choose
    let l₂ := ex.choose_spec.choose
    let n := 24 * (d.toNat * b) + 4
    (n : ℝ) * (2 * (A_kin * Plaquette.pathCost (stdSign _) f₀ (x + 0) (l₁.map (x + ·)) +
        B_occ * walkSiteWt f₀ (x + 0) (l₁.map (x + ·))) +
      (A_kin * Plaquette.pathCost (stdSign _) f₀ (x + 0) (l₂.map (x + ·)) +
        B_occ * walkSiteWt f₀ (x + 0) (l₂.map (x + ·))))
  else 0

private lemma sum_readings_singletIn_le_offsetMajorant {Rd : Type} [Fintype Rd]
    {b : ℕ} (hb : 1 ≤ b) (hL : 24 * (d.toNat * b) + 2 * b + 6 < L)
    {A_kin B_occ : ℝ}
    {fS : Rd → TJConf (Sites d L) → H} {f₀ : TJConf (Sites d L) → H}
    (hbond : ∀ u v : Sites d L, (torusGraph d.toNat L).Adj u v →
      ∑ s : Rd, ordCost (stdSign _) u v (fS s) ≤
        A_kin * ordCost (stdSign _) u v f₀ + B_occ * Exclusion.siteWt f₀ u)
    {u u' : Fin d.toNat → ℤ} (hu : ∀ j, |u j| ≤ (b : ℤ)) (hu' : ∀ j, |u' j| ≤ (b : ℤ))
    (x : Sites d L) :
    ∑ s : Rd, singletIn (x + Plaquette.toTorus u) (x + Plaquette.toTorus u')
        (fun η => η x = none) (fS s) ≤
      offsetMajorant hb hL A_kin B_occ f₀ u u' x := by
  classical
  have hF0 : (Plaquette.toTorus (0 : Fin d.toNat → ℤ) : Sites d L) = 0 := by
    funext t; simp [Plaquette.toTorus]
  by_cases hcond : u ≠ 0 ∧ u' ≠ 0 ∧ u ≠ u'
  · have hall : (∀ j, |u j| ≤ (b : ℤ)) ∧ (∀ j, |u' j| ≤ (b : ℤ)) ∧ u ≠ 0 ∧ u' ≠ 0 ∧ u ≠ u' :=
      ⟨hu, hu', hcond.1, hcond.2.1, hcond.2.2⟩
    unfold offsetMajorant
    rw [dite_eq_left hall]
    set ex := exists_offset_loops (d := d) (H := H) hb hL hall.1 hall.2.1
      hall.2.2.1 hall.2.2.2.1 hall.2.2.2.2
    set l₁ := ex.choose
    set l₂ := ex.choose_spec.choose
    obtain ⟨hW1, hW2, _, _, _, _, hpt⟩ := ex.choose_spec.choose_spec
    set n := 24 * (d.toNat * b) + 4
    have hs1 : ∑ s : Rd, singletIn (x + Plaquette.toTorus u) (x + Plaquette.toTorus u')
        (fun η => η x = none) (fS s) ≤
        (n : ℝ) * (2 * ∑ s : Rd, Plaquette.pathCost (stdSign _) (fS s) (x + 0) (l₁.map (x + ·)) +
          ∑ s : Rd, Plaquette.pathCost (stdSign _) (fS s) (x + 0) (l₂.map (x + ·))) := by
      refine (Finset.sum_le_sum fun s _ => hpt (fS s) x).trans (le_of_eq ?_)
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    refine hs1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hr1 := sum_readings_pathCost_le hbond x hW1
    have hr2 := sum_readings_pathCost_le hbond x hW2
    linarith
  · have hnot : ¬ ((∀ j, |u j| ≤ (b : ℤ)) ∧ (∀ j, |u' j| ≤ (b : ℤ)) ∧ u ≠ 0 ∧ u' ≠ 0 ∧ u ≠ u') :=
      fun h => hcond ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    unfold offsetMajorant
    rw [dite_eq_right hnot]
    suffices hz : ∀ s : Rd, singletIn (x + Plaquette.toTorus u) (x + Plaquette.toTorus u')
        (fun η => η x = none) (fS s) = 0 by
      simp [hz]
    intro s
    by_cases h0 : u = 0
    · subst h0; rw [hF0, add_zero]; unfold singletIn
      exact Finset.sum_eq_zero fun η _ => ite_eq_right fun h => h.2.1 h.1
    by_cases h0' : u' = 0
    · subst h0'; rw [hF0, add_zero]; unfold singletIn
      exact Finset.sum_eq_zero fun η _ => ite_eq_right fun h => h.2.2 h.1
    have hne : u = u' := by tauto
    subst hne; unfold singletIn
    refine Finset.sum_eq_zero fun η _ => ?_
    rw [Plaquette.swapAt_self, sub_self, norm_zero]
    split <;> norm_num

private lemma weighted_sum_offsetMajorant_le
    {b : ℕ} (hb : 1 ≤ b) (hL : 24 * (d.toNat * b) + 2 * b + 6 < L)
    {Z₀ : Region d L} {wt : Sites d L → ℝ} {M A_kin B_occ : ℝ}
    (hM : 0 ≤ M) (hA : 0 ≤ A_kin) (hB : 0 ≤ B_occ)
    (hwt : ∀ x ∈ Z₀, 0 ≤ wt x ∧ wt x ≤ M)
    (f₀ : TJConf (Sites d L) → H) (u u' : Fin d.toNat → ℤ) :
    let Rw : ℝ := ((24 * d.toNat + 4) * b : ℕ)
    ∑ x ∈ Z₀, wt x * offsetMajorant hb hL A_kin B_occ f₀ u u' x ≤
      M * (Loops.loopConst d.toNat * (b : ℝ) ^ 2) *
        (A_kin * kinetic d (thicken d Rw Z₀) f₀ +
          B_occ * occupation d (thicken d Rw Z₀) f₀) := by
  classical
  intro Rw
  unfold offsetMajorant
  by_cases hall : (∀ j, |u j| ≤ (b : ℤ)) ∧ (∀ j, |u' j| ≤ (b : ℤ)) ∧ u ≠ 0 ∧ u' ≠ 0 ∧ u ≠ u'
  · simp only [dite_eq_left hall]
    set ex := exists_offset_loops (d := d) (H := H) hb hL hall.1 hall.2.1
      hall.2.2.1 hall.2.2.2.1 hall.2.2.2.2
    set l₁ := ex.choose
    set l₂ := ex.choose_spec.choose
    obtain ⟨hW1, hW2, hN1, hN2, hd1, hd2, _⟩ := ex.choose_spec.choose_spec
    set n := 24 * (d.toNat * b) + 4
    have hn_le : (n : ℝ) ≤ (24 * (d.toNat : ℝ) + 4) * (b : ℝ) := by
      have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      dsimp [n]; push_cast; nlinarith
    have hN1' : (l₁.length : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hN1
    have hN2' : (l₂.length : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hN2
    have hpk1 := weighted_sum_pathCost_le hM hwt f₀ hW1 hd1
    have hpk2 := weighted_sum_pathCost_le hM hwt f₀ hW2 hd2
    have hpo1 := weighted_sum_walkSiteWt_le hM hwt f₀ hd1
    have hpo2 := weighted_sum_walkSiteWt_le hM hwt f₀ hd2
    set K := kinetic d (thicken d Rw Z₀) f₀
    set O := occupation d (thicken d Rw Z₀) f₀
    have hK0 : 0 ≤ K := kinetic_nonneg d _ f₀
    have hO0 : 0 ≤ O := occupation_nonneg d _ f₀
    have hlin : ∑ x ∈ Z₀,
        wt x * ((n : ℝ) * (2 * (A_kin * Plaquette.pathCost (stdSign _) f₀ (x + 0) (l₁.map (x + ·)) +
            B_occ * walkSiteWt f₀ (x + 0) (l₁.map (x + ·))) +
          (A_kin * Plaquette.pathCost (stdSign _) f₀ (x + 0) (l₂.map (x + ·)) +
            B_occ * walkSiteWt f₀ (x + 0) (l₂.map (x + ·))))) =
        (n : ℝ) * (2 * A_kin * (∑ x ∈ Z₀, wt x * Plaquette.pathCost (stdSign _) f₀ (x + 0) (l₁.map (x + ·))) +
          2 * B_occ * (∑ x ∈ Z₀, wt x * walkSiteWt f₀ (x + 0) (l₁.map (x + ·))) +
          A_kin * (∑ x ∈ Z₀, wt x * Plaquette.pathCost (stdSign _) f₀ (x + 0) (l₂.map (x + ·))) +
          B_occ * (∑ x ∈ Z₀, wt x * walkSiteWt f₀ (x + 0) (l₂.map (x + ·)))) := by
      rw [mul_add, mul_add, mul_add]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hlin]
    have hsum_bound :
        2 * A_kin * (∑ x ∈ Z₀, wt x * Plaquette.pathCost (stdSign _) f₀ (x + 0) (l₁.map (x + ·))) +
          2 * B_occ * (∑ x ∈ Z₀, wt x * walkSiteWt f₀ (x + 0) (l₁.map (x + ·))) +
          A_kin * (∑ x ∈ Z₀, wt x * Plaquette.pathCost (stdSign _) f₀ (x + 0) (l₂.map (x + ·))) +
          B_occ * (∑ x ∈ Z₀, wt x * walkSiteWt f₀ (x + 0) (l₂.map (x + ·))) ≤
        3 * M * (n : ℝ) * (A_kin * K + B_occ * O) := by
      have b1 : M * (l₁.length : ℝ) * K ≤ M * (n : ℝ) * K :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN1' hM) hK0
      have b2 : M * (l₂.length : ℝ) * K ≤ M * (n : ℝ) * K :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN2' hM) hK0
      have b3 : M * (l₁.length : ℝ) * O ≤ M * (n : ℝ) * O :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN1' hM) hO0
      have b4 : M * (l₂.length : ℝ) * O ≤ M * (n : ℝ) * O :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN2' hM) hO0
      nlinarith [mul_le_mul_of_nonneg_left (hpk1.trans b1) hA,
        mul_le_mul_of_nonneg_left (hpk2.trans b2) hA,
        mul_le_mul_of_nonneg_left (hpo1.trans b3) hB,
        mul_le_mul_of_nonneg_left (hpo2.trans b4) hB]
    calc
      (n : ℝ) * _ ≤ (n : ℝ) * (3 * M * (n : ℝ) * (A_kin * K + B_occ * O)) :=
        mul_le_mul_of_nonneg_left hsum_bound (by positivity)
      _ = M * (3 * (n : ℝ) ^ 2) * (A_kin * K + B_occ * O) := by ring
      _ ≤ M * (3 * ((24 * (d.toNat : ℝ) + 4) * (b : ℝ)) ^ 2) * (A_kin * K + B_occ * O) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hM) (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn_le 2) (by norm_num)
      _ = M * (Loops.loopConst d.toNat * (b : ℝ) ^ 2) * (A_kin * K + B_occ * O) := by
        unfold Loops.loopConst; ring
  · simp only [dite_eq_right hall, mul_zero, Finset.sum_const_zero]
    have := Loops.loopConst_pos d.toNat
    have := kinetic_nonneg d (thicken d Rw Z₀) f₀
    have := occupation_nonneg d (thicken d Rw Z₀) f₀
    positivity

/-- **Local reading-summed & site-weighted Equation (8.3) (part 1)**:
for any pair of offsets `|u_j|, |u'_j| ≤ b`, summing over readings `s` via Lemma 8.2 and
weighting by `0 ≤ wt(x) ≤ M` on `Z₀` bounds the singlet expectation by `kinetic` and `occupation`
of `f₀` on `thicken d ((24 * d + 4) * b) Z₀`. -/
theorem weighted_sum_readings_singletIn_offsets_le {Rd : Type} [Fintype Rd]
    {b : ℕ} (hb : 1 ≤ b) (hL : 24 * (d.toNat * b) + 2 * b + 6 < L)
    {Z₀ : Region d L} {wt : Sites d L → ℝ} {M A_kin B_occ : ℝ}
    (hM : 0 ≤ M) (hA : 0 ≤ A_kin) (hB : 0 ≤ B_occ)
    (hwt : ∀ x ∈ Z₀, 0 ≤ wt x ∧ wt x ≤ M)
    {fS : Rd → TJConf (Sites d L) → H} {f₀ : TJConf (Sites d L) → H}
    (hbond : ∀ u v : Sites d L, (torusGraph d.toNat L).Adj u v →
      ∑ s : Rd, ordCost (stdSign _) u v (fS s) ≤
        A_kin * ordCost (stdSign _) u v f₀ + B_occ * Exclusion.siteWt f₀ u)
    (u u' : Fin d.toNat → ℤ) (hu : ∀ j, |u j| ≤ b) (hu' : ∀ j, |u' j| ≤ b) :
    let Rw : ℝ := ((24 * d.toNat + 4) * b : ℕ)
    ∑ x ∈ Z₀, wt x * (∑ s : Rd,
      singletIn (x + Plaquette.toTorus u) (x + Plaquette.toTorus u')
        (fun η => η x = none) (fS s)) ≤
      M * (Loops.loopConst d.toNat * (b : ℝ) ^ 2) *
        (A_kin * kinetic d (thicken d Rw Z₀) f₀ +
          B_occ * occupation d (thicken d Rw Z₀) f₀) := by
  refine (Finset.sum_le_sum fun x hx =>
    mul_le_mul_of_nonneg_left
      (sum_readings_singletIn_le_offsetMajorant hb hL hbond hu hu' x) (hwt x hx).1).trans ?_
  exact weighted_sum_offsetMajorant_le hb hL hM hA hB hwt f₀ u u'

end LocalLoops

/-! ### Part 2 of Equation (8.3): Local sliding-box two-hole exclusion bound -/

section LocalTwoHoles
variable {d : Dim} {L : ℕ} [NeZero L]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma image_boxPt_eq_cube {m : ℕ} (hmL : m ≤ L) (c : Sites d L) :
    (boxIdx (fun _ : Fin d.toNat => m)).image (boxPt c) = cube m c := by
  ext y
  simp only [Finset.mem_image, Exclusion.mem_boxIdx, cube, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨v, hv, rfl⟩ j
    simp only [boxPt, add_sub_cancel_left]
    rw [ZMod.val_natCast_of_lt ((hv j).trans_le hmL)]
    exact hv j
  · intro hy
    refine ⟨fun j => (y j - c j).val, hy, ?_⟩
    funext j
    simp only [boxPt, ZMod.natCast_zmod_val, add_sub_cancel]

/-- Explicit constant in the local two-hole exclusion inequality. -/
def twoHoleLocalConst (d : Dim) : ℝ :=
  36 * (d.toNat : ℝ) * (2 : ℝ) ^ d.toNat * Exclusion.walkConst d.toNat 1

lemma twoHoleLocalConst_pos (d : Dim) : 0 < twoHoleLocalConst d := by
  unfold twoHoleLocalConst
  have := Exclusion.walkConst_pos d.toNat 1
  have := Whitney.dim_toNat_pos d
  positivity

/-- **Local Equation (8.3) (part 2)**: two holes within distance `b` on `Z₀` cost kinetic energy
on `thicken d (2 * b + 1) Z₀`. -/
theorem sum_closeHoleWt_le {b : ℕ} (hb : 1 ≤ b) (hL : 2 * b + 1 ≤ L)
    (Z₀ : Region d L) (f₀ : TJConf (Sites d L) → H) :
    ∑ x ∈ Z₀, closeHoleWt d b x f₀ ≤
      twoHoleLocalConst d * (b : ℝ) ^ 2 *
        kinetic d (thicken d ((2 * b + 1 : ℕ) : ℝ) Z₀) f₀ := by
  set m : ℕ := 2 * b + 1
  let ℓ : Fin d.toNat → ℕ := fun _ => m
  have hm_pos : 0 < m := by unfold m; omega
  have hm3 : 3 ≤ m := by unfold m; omega
  have hL2 : 2 ≤ L := by omega
  let U : Region d L := Finset.univ.filter fun c => (cube m c ∩ Z₀).Nonempty
  have hcount : ∀ (η : TJConf (Sites d L)) (x : Sites d L),
      x ∈ Z₀ → η x = none →
      (∃ z ∈ holes η, z ≠ x ∧ torusMaxDist x z ≤ b) →
      (b + 1) ^ d.toNat ≤
        (U.filter fun c => 2 ≤ boxHoles c ℓ η ∧ x ∈ cube m c).card := by
    intro η x hxZ hx_none ⟨z, hz_hole, hzx, hdist⟩
    let base : Sites d L := fun j => if (z j - x j).val ≤ b then x j else z j
    have hbase : ∀ j : Fin d.toNat,
        (x j - base j).val ≤ b ∧ (z j - base j).val ≤ b := by
      intro j
      have hcj : Whitney.coordDist (z j) (x j) ≤ b := by
        rw [Whitney.torusMaxDist_comm] at hdist
        exact (Whitney.coordDist_le_torusMaxDist z x j).trans hdist
      dsimp [base]
      by_cases hle : (z j - x j).val ≤ b
      · simp [hle]
      · simp only [hle, ↓reduceIte, sub_self, ZMod.val_zero, Nat.zero_le, and_true]
        unfold Whitney.coordDist at hcj
        have hhi : L - (z j - x j).val ≤ b := by omega
        have hne : z j - x j ≠ 0 := fun h0 => by simp [h0] at hle
        let _ : NeZero (z j - x j) := ⟨hne⟩
        rw [show x j - z j = -(z j - x j) by ring, ZMod.val_neg_of_ne_zero]
        exact hhi
    let T : Finset (Fin d.toNat → ℕ) :=
      Fintype.piFinset fun _ : Fin d.toNat => Finset.range (b + 1)
    have hT_card : T.card = (b + 1) ^ d.toNat := by
      unfold T
      rw [Fintype.card_piFinset_const, Finset.card_range]
    rw [← hT_card]
    refine Finset.card_le_card_of_injOn (fun t : Fin d.toNat → ℕ => fun j => base j - (t j : ZMod L))
      (fun t ht => ?_) (fun t₁ ht₁ t₂ ht₂ heq => ?_)
    · have ht_lt : ∀ j, t j ≤ b := fun j =>
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp ht j))
      set c : Sites d L := fun j => base j - (t j : ZMod L)
      have hx_cube : x ∈ cube m c := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
        have hsum : (x j - base j).val + t j < m := by
          have := (hbase j).1; have := ht_lt j; unfold m; omega
        have hcast : x j - c j = (((x j - base j).val + t j : ℕ) : ZMod L) := by
          dsimp [c]
          rw [Nat.cast_add, ZMod.natCast_zmod_val]
          ring
        rw [hcast, ZMod.val_natCast_of_lt (hsum.trans_le hL)]
        exact hsum
      have hz_cube : z ∈ cube m c := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
        have hsum : (z j - base j).val + t j < m := by
          have := (hbase j).2; have := ht_lt j; unfold m; omega
        have hcast : z j - c j = (((z j - base j).val + t j : ℕ) : ZMod L) := by
          dsimp [c]
          rw [Nat.cast_add, ZMod.natCast_zmod_val]
          ring
        rw [hcast, ZMod.val_natCast_of_lt (hsum.trans_le hL)]
        exact hsum
      have hcU : c ∈ U :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, Finset.mem_inter.mpr ⟨hx_cube, hxZ⟩⟩⟩
      have hbh : 2 ≤ boxHoles c ℓ η := by
        rw [Exclusion.boxHoles_eq c (fun _ => hL) η, image_boxPt_eq_cube hL c]
        have hpair : ({x, z} : Finset (Sites d L)) ⊆ holes η ∩ cube m c := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact Finset.mem_inter.mpr ⟨Exclusion.mem_holes.mpr hx_none, hx_cube⟩
          · rw [Finset.mem_singleton.mp hw']
            exact Finset.mem_inter.mpr ⟨hz_hole, hz_cube⟩
        have hcard2 : ({x, z} : Finset (Sites d L)).card = 2 :=
          Finset.card_pair hzx.symm
        rw [← hcard2]
        exact Finset.card_le_card hpair
      exact Finset.mem_filter.mpr ⟨hcU, hbh, hx_cube⟩
    · funext j
      have hj := congrFun heq j
      have hcast : (t₁ j : ZMod L) = (t₂ j : ZMod L) := by linear_combination -hj
      have h1 : t₁ j < L :=
        (Finset.mem_range.mp (Fintype.mem_piFinset.mp ht₁ j)).trans_le (by unfold m at hL; omega)
      have h2 : t₂ j < L :=
        (Finset.mem_range.mp (Fintype.mem_piFinset.mp ht₂ j)).trans_le (by unfold m at hL; omega)
      have hv := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
  have hpoint_η : ∀ η : TJConf (Sites d L),
      ((b + 1 : ℝ) ^ d.toNat) *
        (∑ x ∈ Z₀, if η x = none ∧ ∃ z ∈ holes η, z ≠ x ∧ torusMaxDist x z ≤ b
          then (1 : ℝ) else 0) ≤
        ∑ c ∈ U, if 2 ≤ boxHoles c ℓ η then (boxHoles c ℓ η : ℝ) else 0 := by
    intro η
    have hrhs_eq : ∑ c ∈ U, (if 2 ≤ boxHoles c ℓ η then (boxHoles c ℓ η : ℝ) else 0) =
        ∑ x ∈ holes η, ∑ c ∈ U,
          if 2 ≤ boxHoles c ℓ η ∧ x ∈ cube m c then (1 : ℝ) else 0 := by
      have hbh_expand : ∀ c ∈ U,
          (if 2 ≤ boxHoles c ℓ η then (boxHoles c ℓ η : ℝ) else 0) =
            ∑ x ∈ holes η, if 2 ≤ boxHoles c ℓ η ∧ x ∈ cube m c then (1 : ℝ) else 0 := by
        intro c _
        rw [Exclusion.boxHoles_eq c (fun _ => hL) η, image_boxPt_eq_cube hL c]
        by_cases h2 : 2 ≤ (holes η ∩ cube m c).card
        · rw [ite_eq_left h2]
          have hcard : ((holes η ∩ cube m c).card : ℝ) =
              ∑ x ∈ holes η, if x ∈ cube m c then (1 : ℝ) else 0 := by
            rw [← Finset.filter_mem_eq_inter, ← Finset.sum_boole]
          rw [hcard]
          exact Finset.sum_congr rfl fun x _ => by simp [h2]
        · rw [ite_eq_right h2]
          symm
          exact Finset.sum_eq_zero fun x _ => ite_eq_right fun h => h2 h.1
      rw [Finset.sum_congr rfl hbh_expand, Finset.sum_comm]
    rw [hrhs_eq, Finset.mul_sum]
    have hsub_sum : ∑ x ∈ Z₀,
        ((b + 1 : ℝ) ^ d.toNat) *
          (if η x = none ∧ ∃ z ∈ holes η, z ≠ x ∧ torusMaxDist x z ≤ b then (1 : ℝ) else 0) =
        ∑ x ∈ Z₀ ∩ holes η,
          ((b + 1 : ℝ) ^ d.toNat) *
            (if η x = none ∧ ∃ z ∈ holes η, z ≠ x ∧ torusMaxDist x z ≤ b then (1 : ℝ) else 0) := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun x hxZ hnot => ?_
      have hne : η x ≠ none := fun hn =>
        hnot (Finset.mem_inter.mpr ⟨hxZ, Exclusion.mem_holes.mpr hn⟩)
      simp [hne]
    rw [hsub_sum]
    refine (Finset.sum_le_sum fun x hx => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun x _ _ => Finset.sum_nonneg fun _ _ => by split <;> positivity)
    rcases Finset.mem_inter.mp hx with ⟨hxZ, _⟩
    by_cases hcond : η x = none ∧ ∃ z ∈ holes η, z ≠ x ∧ torusMaxDist x z ≤ b
    · rw [ite_eq_left hcond, mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hcount η x hxZ hcond.1 hcond.2
    · rw [ite_eq_right hcond, mul_zero]
      exact Finset.sum_nonneg fun _ _ => by split <;> positivity
  have hlhs_le : ((b + 1 : ℝ) ^ d.toNat) * (∑ x ∈ Z₀, closeHoleWt d b x f₀) ≤
      ∑ c ∈ U, ∑ η, (if 2 ≤ boxHoles c ℓ η then (boxHoles c ℓ η : ℝ) else 0) * ‖f₀ η‖ ^ 2 := by
    have hswap : ((b + 1 : ℝ) ^ d.toNat) * (∑ x ∈ Z₀, closeHoleWt d b x f₀) =
        ∑ η, (((b + 1 : ℝ) ^ d.toNat) *
          (∑ x ∈ Z₀, if η x = none ∧ ∃ z ∈ holes η, z ≠ x ∧ torusMaxDist x z ≤ b
            then (1 : ℝ) else 0)) * ‖f₀ η‖ ^ 2 := by
      unfold closeHoleWt
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun η _ => ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      split <;> ring
    rw [hswap, Finset.sum_comm]
    refine Finset.sum_le_sum fun η _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hpoint_η η) (sq_nonneg _)
  have hexcl : ∀ c ∈ U,
      ∑ η, (if 2 ≤ boxHoles c ℓ η then (boxHoles c ℓ η : ℝ) else 0) * ‖f₀ η‖ ^ 2 ≤
        2 * Exclusion.walkConst d.toNat 1 * (m : ℝ) ^ 2 * kinBox (stdSign _) c ℓ f₀ := by
    intro c _
    have hbox := Exclusion.box_exclusion_const (κ := 1) (dim_two_le_toNat d)
      (stdSign _) c ℓ m f₀
      (fun _ => ⟨by dsimp [ℓ]; omega, hL, le_rfl⟩)
      (fun _ _ => by dsimp [ℓ]; omega)
    have hpos : 0 < 2 * Exclusion.walkConst d.toNat 1 * (m : ℝ) ^ 2 := by
      have := Exclusion.walkConst_pos d.toNat 1
      positivity
    have hmul := mul_le_mul_of_nonneg_left hbox hpos.le
    have hcancel : (2 * Exclusion.walkConst d.toNat 1 * (m : ℝ) ^ 2) *
        ((2 * Exclusion.walkConst d.toNat 1)⁻¹ / (m : ℝ) ^ 2) = 1 := by
      have hw : Exclusion.walkConst d.toNat 1 ≠ 0 := (Exclusion.walkConst_pos d.toNat 1).ne'
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
      field_simp
    calc
      ∑ η, (if 2 ≤ boxHoles c ℓ η then (boxHoles c ℓ η : ℝ) else 0) * ‖f₀ η‖ ^ 2
        = ((2 * Exclusion.walkConst d.toNat 1 * (m : ℝ) ^ 2) *
            ((2 * Exclusion.walkConst d.toNat 1)⁻¹ / (m : ℝ) ^ 2)) *
            ∑ η, (if 2 ≤ boxHoles c ℓ η then (boxHoles c ℓ η : ℝ) else 0) * ‖f₀ η‖ ^ 2 := by
          rw [hcancel, one_mul]
      _ = (2 * Exclusion.walkConst d.toNat 1 * (m : ℝ) ^ 2) *
            ((2 * Exclusion.walkConst d.toNat 1)⁻¹ / (m : ℝ) ^ 2 *
              ∑ η, (if 2 ≤ boxHoles c ℓ η then (boxHoles c ℓ η : ℝ) else 0) * ‖f₀ η‖ ^ 2) := by
          ring
      _ ≤ 2 * Exclusion.walkConst d.toNat 1 * (m : ℝ) ^ 2 * kinBox (stdSign _) c ℓ f₀ := hmul
  have hkin_sum : ∑ c ∈ U, kinBox (stdSign _) c ℓ f₀ ≤
      2 * (d.toNat : ℝ) * ((m : ℝ) ^ d.toNat) *
        kinetic d (thicken d (m : ℝ) Z₀) f₀ := by
    unfold kinBox
    rw [Finset.sum_comm]
    have hstep_v : ∀ v ∈ boxIdx ℓ,
        ∑ c ∈ U, ∑ j : Fin d.toNat,
          (if v j + 1 < ℓ j then
            ordCost (stdSign _) (boxPt c v) (boxPt c (v + Pi.single j 1)) f₀ +
              ordCost (stdSign _) (boxPt c (v + Pi.single j 1)) (boxPt c v) f₀
           else 0) ≤
          (d.toNat : ℝ) * (2 * kinetic d (thicken d (m : ℝ) Z₀) f₀) := by
      intro v hv
      rw [Finset.sum_comm]
      have hstep_j : ∀ j : Fin d.toNat,
          ∑ c ∈ U, (if v j + 1 < ℓ j then
            ordCost (stdSign _) (boxPt c v) (boxPt c (v + Pi.single j 1)) f₀ +
              ordCost (stdSign _) (boxPt c (v + Pi.single j 1)) (boxPt c v) f₀
           else 0) ≤ 2 * kinetic d (thicken d (m : ℝ) Z₀) f₀ := by
        intro j
        by_cases hj : v j + 1 < ℓ j
        · simp only [hj, ↓reduceIte, Finset.sum_add_distrib]
          have hv' : v + Pi.single j 1 ∈ boxIdx ℓ :=
            Exclusion.add_single_eq_update v j ▸ Exclusion.update_mem_boxIdx hv hj
          have hadj_c : ∀ c : Sites d L,
              (torusGraph d.toNat L).Adj (boxPt c v) (boxPt c (v + Pi.single j 1)) := by
            intro c
            have heq : boxPt c (v + Pi.single j 1) = boxPt c v + Pi.single j 1 := by
              funext i
              by_cases hij : i = j
              · subst hij; simp [boxPt]; ring
              · simp [boxPt, Pi.single_eq_of_ne hij]
            refine ⟨fun h => ?_, j, Or.inl heq⟩
            rw [heq] at h
            have h1 : (1 : ZMod L) = 0 := add_left_cancel (a := (boxPt c v) j)
              (by simpa [add_zero] using (congrFun h j).symm)
            have h1_nat : ((1 : ℕ) : ZMod L) = 0 := by simpa using h1
            have hdvd : L ∣ 1 := (ZMod.natCast_eq_zero_iff 1 L).mp h1_nat
            have := Nat.le_of_dvd zero_lt_one hdvd
            omega
          have hmem_thicken : ∀ c ∈ U, ∀ w ∈ boxIdx ℓ,
              boxPt c w ∈ thicken d (m : ℝ) Z₀ := by
            intro c hcU w hw
            rcases (Finset.mem_filter.mp hcU).2 with ⟨x₀, hx₀⟩
            rcases Finset.mem_inter.mp hx₀ with ⟨hx₀c, hx₀Z⟩
            have hwc : boxPt c w ∈ cube m c := by
              rw [← image_boxPt_eq_cube hL c]
              exact Finset.mem_image_of_mem _ hw
            have hlt := Whitney.torusMaxDist_lt_of_mem_cube hm_pos hL hwc hx₀c
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, x₀, hx₀Z, by exact_mod_cast hlt.le⟩
          have hdir1 : ∑ c ∈ U, ordCost (stdSign _) (boxPt c v) (boxPt c (v + Pi.single j 1)) f₀ ≤
              kinetic d (thicken d (m : ℝ) Z₀) f₀ := by
            let g₁ : Sites d L → Sites d L × Sites d L :=
              fun c => (boxPt c v, boxPt c (v + Pi.single j 1))
            have hinj₁ : Set.InjOn g₁ (U : Set (Sites d L)) := by
              intro c₁ _ c₂ _ heq
              funext i
              exact add_right_cancel (congrFun (congrArg Prod.fst heq) i)
            have hsub₁ : U.image g₁ ⊆ bonds d L (thicken d (m : ℝ) Z₀) := by
              intro e he
              rcases Finset.mem_image.mp he with ⟨c, hcU, rfl⟩
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨hmem_thicken c hcU v hv, hmem_thicken c hcU _ hv'⟩,
                  hadj_c c⟩
            rw [← Finset.sum_image (f := fun e : Sites d L × Sites d L =>
                ordCost (stdSign _) e.1 e.2 f₀) (fun c₁ h₁ c₂ h₂ h => hinj₁ h₁ h₂ h)]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub₁
              fun e _ _ => Plaquette.ordCost_nonneg _ e.1 e.2 f₀
          have hdir2 : ∑ c ∈ U, ordCost (stdSign _) (boxPt c (v + Pi.single j 1)) (boxPt c v) f₀ ≤
              kinetic d (thicken d (m : ℝ) Z₀) f₀ := by
            let g₂ : Sites d L → Sites d L × Sites d L :=
              fun c => (boxPt c (v + Pi.single j 1), boxPt c v)
            have hinj₂ : Set.InjOn g₂ (U : Set (Sites d L)) := by
              intro c₁ _ c₂ _ heq
              funext i
              exact add_right_cancel (congrFun (congrArg Prod.snd heq) i)
            have hsub₂ : U.image g₂ ⊆ bonds d L (thicken d (m : ℝ) Z₀) := by
              intro e he
              rcases Finset.mem_image.mp he with ⟨c, hcU, rfl⟩
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨hmem_thicken c hcU _ hv', hmem_thicken c hcU v hv⟩,
                  (hadj_c c).symm⟩
            rw [← Finset.sum_image (f := fun e : Sites d L × Sites d L =>
                ordCost (stdSign _) e.1 e.2 f₀) (fun c₁ h₁ c₂ h₂ h => hinj₂ h₁ h₂ h)]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub₂
              fun e _ _ => Plaquette.ordCost_nonneg _ e.1 e.2 f₀
          linarith
        · simp only [hj, ↓reduceIte, Finset.sum_const_zero]
          have := kinetic_nonneg d (thicken d (m : ℝ) Z₀) f₀
          linarith
      refine (Finset.sum_le_sum fun j _ => hstep_j j).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hbox_card : (boxIdx ℓ).card = m ^ d.toNat := by
      unfold boxIdx ℓ
      rw [Fintype.card_piFinset_const, Finset.card_range]
    refine (Finset.sum_le_sum hstep_v).trans (le_of_eq ?_)
    rw [Finset.sum_const, hbox_card, nsmul_eq_mul, Nat.cast_pow]
    ring
  have hcomb : ((b + 1 : ℝ) ^ d.toNat) * (∑ x ∈ Z₀, closeHoleWt d b x f₀) ≤
      (2 * Exclusion.walkConst d.toNat 1 * (m : ℝ) ^ 2) *
        (2 * (d.toNat : ℝ) * ((m : ℝ) ^ d.toNat) *
          kinetic d (thicken d (m : ℝ) Z₀) f₀) := by
    refine hlhs_le.trans ((Finset.sum_le_sum hexcl).trans ?_)
    rw [← Finset.mul_sum]
    have := Exclusion.walkConst_pos d.toNat 1
    exact mul_le_mul_of_nonneg_left hkin_sum (by positivity)
  have hb1_pos : (0 : ℝ) < (b + 1 : ℝ) ^ d.toNat := by positivity
  rw [← le_div_iff₀' hb1_pos] at hcomb
  refine hcomb.trans ?_
  have hm_le_2b1 : (m : ℝ) ≤ 2 * ((b : ℝ) + 1) := by
    have : m ≤ 2 * (b + 1) := by unfold m; omega
    exact_mod_cast this
  have hpow_ratio : ((m : ℝ) ^ d.toNat) / ((b + 1 : ℝ) ^ d.toNat) ≤ (2 : ℝ) ^ d.toNat := by
    rw [div_le_iff₀ hb1_pos, ← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le_2b1 _
  have hm_sq : (m : ℝ) ^ 2 ≤ 9 * (b : ℝ) ^ 2 := by
    have hm3b : (m : ℝ) ≤ 3 * (b : ℝ) := by
      have : m ≤ 3 * b := by unfold m; omega
      exact_mod_cast this
    calc
      (m : ℝ) ^ 2 ≤ (3 * (b : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm3b 2
      _ = 9 * (b : ℝ) ^ 2 := by ring
  have hW_pos := Exclusion.walkConst_pos d.toNat 1
  have hK_nn := kinetic_nonneg d (thicken d (m : ℝ) Z₀) f₀
  have hrew : ((2 * Exclusion.walkConst d.toNat 1 * (m : ℝ) ^ 2) *
      (2 * (d.toNat : ℝ) * ((m : ℝ) ^ d.toNat) *
        kinetic d (thicken d (m : ℝ) Z₀) f₀)) / ((b + 1 : ℝ) ^ d.toNat) =
      4 * (d.toNat : ℝ) * Exclusion.walkConst d.toNat 1 *
        (m : ℝ) ^ 2 * (((m : ℝ) ^ d.toNat) / ((b + 1 : ℝ) ^ d.toNat)) *
        kinetic d (thicken d (m : ℝ) Z₀) f₀ := by
    ring
  rw [hrew]
  refine mul_le_mul_of_nonneg_right ?_ hK_nn
  unfold twoHoleLocalConst
  have hprod : (m : ℝ) ^ 2 * (((m : ℝ) ^ d.toNat) / ((b + 1 : ℝ) ^ d.toNat)) ≤
      (9 * (b : ℝ) ^ 2) * ((2 : ℝ) ^ d.toNat) :=
    mul_le_mul hm_sq hpow_ratio (by positivity) (by positivity)
  calc
    4 * (d.toNat : ℝ) * Exclusion.walkConst d.toNat 1 *
        (m : ℝ) ^ 2 * (((m : ℝ) ^ d.toNat) / ((b + 1 : ℝ) ^ d.toNat))
      = (4 * (d.toNat : ℝ) * Exclusion.walkConst d.toNat 1) *
          ((m : ℝ) ^ 2 * (((m : ℝ) ^ d.toNat) / ((b + 1 : ℝ) ^ d.toNat))) := by ring
    _ ≤ (4 * (d.toNat : ℝ) * Exclusion.walkConst d.toNat 1) *
          ((9 * (b : ℝ) ^ 2) * ((2 : ℝ) ^ d.toNat)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 36 * (d.toNat : ℝ) * (2 : ℝ) ^ d.toNat * Exclusion.walkConst d.toNat 1 *
          (b : ℝ) ^ 2 := by ring

end LocalTwoHoles

/-! ### Equation (8.4) (`g:eq:Sigma`) and its surface-averaged reading-summed form -/

section SigmaBound
variable {d : Dim} {L : ℕ} [NeZero L]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Integer cube `[-r, r]^d ∩ ℤ^d` parameterizing offsets within sup-norm `r`. -/
def intCube (d : Dim) (r : ℕ) : Finset (Fin d.toNat → ℤ) :=
  Fintype.piFinset fun _ : Fin d.toNat => Finset.Icc (-(r : ℤ)) (r : ℤ)

lemma intCube_card (d : Dim) (r : ℕ) :
    (intCube d r).card = (2 * r + 1) ^ d.toNat := by
  unfold intCube
  rw [Fintype.card_piFinset_const, Int.card_Icc]
  have : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 := by omega
  rw [this]

private lemma sum_image_le_of_nonneg {α β : Type*} [DecidableEq β]
    (S : Finset α) (h : α → β) {g : β → ℝ} (hg : ∀ a ∈ S, 0 ≤ g (h a)) :
    ∑ b ∈ S.image h, g b ≤ ∑ a ∈ S, g (h a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      rw [Finset.image_insert, Finset.sum_insert ha]
      have ih' := ih (fun x hx => hg x (Finset.mem_insert_of_mem hx))
      have ha0 := hg a (Finset.mem_insert_self a S)
      by_cases hmem : h a ∈ S.image h
      · have hins : insert (h a) (S.image h) = S.image h := Finset.insert_eq_of_mem hmem
        rw [hins]
        linarith
      · rw [Finset.sum_insert hmem]
        linarith

private lemma thicken_singleton_subset_image_intCube {r : ℕ} (_hrL : r < L) (x : Sites d L) :
    thicken d (r : ℝ) {x} ⊆
      (intCube d r).image (fun u => x + Plaquette.toTorus u) := by
  intro y hy
  rcases (Finset.mem_filter.mp hy).2 with ⟨x', hx', hdist_real⟩
  rw [Finset.mem_singleton.mp hx'] at hdist_real
  have hdist : torusMaxDist y x ≤ r := by exact_mod_cast hdist_real
  let u : Fin d.toNat → ℤ := fun j =>
    if (y j - x j).val ≤ r then ((y j - x j).val : ℤ)
    else -(((L - (y j - x j).val : ℕ) : ℤ))
  refine Finset.mem_image.mpr ⟨u, Fintype.mem_piFinset.mpr fun j => ?_, ?_⟩
  · have hcj : Whitney.coordDist (y j) (x j) ≤ r :=
      (Whitney.coordDist_le_torusMaxDist y x j).trans hdist
    unfold Whitney.coordDist at hcj
    dsimp [u]
    by_cases hle : (y j - x j).val ≤ r
    · simp only [hle, ↓reduceIte, Finset.mem_Icc]
      omega
    · simp only [hle, ↓reduceIte, Finset.mem_Icc]
      have hhi : L - (y j - x j).val ≤ r := by omega
      omega
  · funext j
    dsimp [u, Plaquette.toTorus]
    by_cases hle : (y j - x j).val ≤ r
    · simp only [hle, ↓reduceIte, Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel]
    · simp only [hle, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
      rw [Nat.cast_sub (ZMod.val_lt (y j - x j)).le, ZMod.natCast_self, zero_sub, neg_neg,
        ZMod.natCast_zmod_val, add_sub_cancel]

/-- Explicit thickening factor `C_*` in `(8.4)`: `sigmaRadius d = 96 d + 16`. -/
def sigmaRadius (d : Dim) : ℝ :=
  96 * (d.toNat : ℝ) + 16

/-- Explicit prefactor `C_Σ` in `(8.4)`. -/
def sigmaConst (d : Dim) : ℝ :=
  16 * ((27 : ℝ) ^ d.toNat + (81 : ℝ) ^ d.toNat) * Loops.loopConst d.toNat +
    16 * twoHoleLocalConst d

lemma sigmaRadius_pos (d : Dim) : 0 < sigmaRadius d := by
  unfold sigmaRadius
  have := Whitney.dim_toNat_pos d
  positivity

lemma sigmaConst_pos (d : Dim) : 0 < sigmaConst d := by
  unfold sigmaConst
  have := Loops.loopConst_pos d.toNat
  have := twoHoleLocalConst_pos d
  positivity

/-- Deterministic (`ω`-independent) per-site majorant for `∑_s sigmaAt d l x (fRead ω s)`. -/
private def sigmaMajorant {l : ℕ} (hl : 1 ≤ l) (hL : 96 * (d.toNat * l) + 8 * l + 6 < L)
    (A_kin B_occ : ℝ) (f₀ : TJConf (Sites d L) → H) (x : Sites d L) : ℝ :=
  let hb1 : 1 ≤ 4 * l := by omega
  let hL_loop : 24 * (d.toNat * (4 * l)) + 2 * (4 * l) + 6 < L := by
    have : d.toNat * (4 * l) = 4 * (d.toNat * l) := by ring
    omega
  (1 / (l : ℝ) ^ d.toNat) *
      (∑ u ∈ intCube d 1, ∑ u' ∈ intCube d (4 * l),
        offsetMajorant hb1 hL_loop A_kin B_occ f₀ u u' x) +
    (1 / (l : ℝ) ^ (2 * d.toNat)) *
      (∑ u ∈ intCube d (4 * l), ∑ u' ∈ intCube d (4 * l),
        offsetMajorant hb1 hL_loop A_kin B_occ f₀ u u' x) +
    closeHoleWt d (4 * l) x f₀

private lemma sum_readings_sigmaAt_le_majorant {Rd : Type} [Fintype Rd]
    {l : ℕ} (hl : 1 ≤ l) (hL : 96 * (d.toNat * l) + 8 * l + 6 < L)
    {A_kin B_occ : ℝ}
    {fS : Rd → TJConf (Sites d L) → H} {f₀ : TJConf (Sites d L) → H}
    (hnorm : PreservesHoles fS f₀)
    (hbond : ∀ u v : Sites d L, (torusGraph d.toNat L).Adj u v →
      ∑ s : Rd, ordCost (stdSign _) u v (fS s) ≤
        A_kin * ordCost (stdSign _) u v f₀ + B_occ * Exclusion.siteWt f₀ u)
    (x : Sites d L) :
    ∑ s : Rd, sigmaAt d l x (fS s) ≤ sigmaMajorant hl hL A_kin B_occ f₀ x := by
  set b : ℕ := 4 * l
  have hb1 : 1 ≤ b := by unfold b; omega
  have hL_loop : 24 * (d.toNat * b) + 2 * b + 6 < L := by
    unfold b
    have : d.toNat * (4 * l) = 4 * (d.toNat * l) := by ring
    omega
  have hL_4l : b < L := by
    unfold b
    have : 0 ≤ d.toNat * l := Nat.zero_le _
    omega
  have hL_1 : 1 < L := by
    have : 0 ≤ d.toNat * l := Nat.zero_le _
    omega
  have hpt_img : ∀ (r₁ r₂ : ℕ) (hr₁ : r₁ < L) (hr₂ : r₂ < L) (s : Rd),
      (∑ y ∈ thicken d (r₁ : ℝ) {x}, ∑ p ∈ thicken d (r₂ : ℝ) {x},
        singletIn y p (fun η => η x = none) (fS s)) ≤
      ∑ u ∈ intCube d r₁, ∑ u' ∈ intCube d r₂,
        singletIn (x + Plaquette.toTorus u) (x + Plaquette.toTorus u')
          (fun η => η x = none) (fS s) := by
    intro r₁ r₂ hr₁ hr₂ s
    have hs₁ := thicken_singleton_subset_image_intCube (d := d) hr₁ x
    have hs₂ := thicken_singleton_subset_image_intCube (d := d) hr₂ x
    have hinner : ∀ y : Sites d L,
        ∑ p ∈ thicken d (r₂ : ℝ) {x}, singletIn y p (fun η => η x = none) (fS s) ≤
        ∑ u' ∈ intCube d r₂,
          singletIn y (x + Plaquette.toTorus u') (fun η => η x = none) (fS s) := by
      intro y
      refine (Finset.sum_le_sum_of_subset_of_nonneg hs₂
        fun p _ _ => singletIn_nonneg y p _ (fS s)).trans ?_
      exact sum_image_le_of_nonneg (intCube d r₂) (fun u' => x + Plaquette.toTorus u')
        fun _ _ => singletIn_nonneg y _ _ (fS s)
    calc
      ∑ y ∈ thicken d (r₁ : ℝ) {x}, ∑ p ∈ thicken d (r₂ : ℝ) {x},
          singletIn y p (fun η => η x = none) (fS s)
        ≤ ∑ y ∈ thicken d (r₁ : ℝ) {x}, ∑ u' ∈ intCube d r₂,
            singletIn y (x + Plaquette.toTorus u') (fun η => η x = none) (fS s) :=
          Finset.sum_le_sum fun y _ => hinner y
      _ ≤ ∑ y ∈ (intCube d r₁).image (fun u => x + Plaquette.toTorus u),
            ∑ u' ∈ intCube d r₂,
              singletIn y (x + Plaquette.toTorus u') (fun η => η x = none) (fS s) :=
          Finset.sum_le_sum_of_subset_of_nonneg hs₁
            fun y _ _ => Finset.sum_nonneg fun _ _ => singletIn_nonneg y _ _ (fS s)
      _ ≤ ∑ u ∈ intCube d r₁, ∑ u' ∈ intCube d r₂,
            singletIn (x + Plaquette.toTorus u) (x + Plaquette.toTorus u')
              (fun η => η x = none) (fS s) :=
          sum_image_le_of_nonneg (intCube d r₁) (fun u => x + Plaquette.toTorus u)
            fun _ _ => Finset.sum_nonneg fun _ _ => singletIn_nonneg _ _ _ (fS s)
  have hmem_intCube : ∀ {r : ℕ} {u : Fin d.toNat → ℤ},
      u ∈ intCube d r → (r ≤ b) → ∀ j, |u j| ≤ (b : ℤ) := by
    intro r u hu hrb j
    rcases Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu j) with ⟨hlo, hhi⟩
    rw [abs_le]
    have hrb_int : (r : ℤ) ≤ (b : ℤ) := by exact_mod_cast hrb
    exact ⟨by linarith, by linarith⟩
  have hcast_4l : (4 * (l : ℝ)) = ((b : ℕ) : ℝ) := by unfold b; push_cast; ring
  have hcast_1 : (1 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
  unfold sigmaAt sigmaMajorant
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_readings_closeHoleWt hnorm]
  refine add_le_add ?_ le_rfl
  refine add_le_add ?_ ?_
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hcast_4l, hcast_1]
    refine (Finset.sum_le_sum fun s _ => hpt_img 1 b hL_1 hL_4l s).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun u' hu' =>
      sum_readings_singletIn_le_offsetMajorant hb1 hL_loop hbond
        (hmem_intCube hu hb1) (hmem_intCube hu' le_rfl) x
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hcast_4l]
    refine (Finset.sum_le_sum fun s _ => hpt_img b b hL_4l hL_4l s).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun u' hu' =>
      sum_readings_singletIn_le_offsetMajorant hb1 hL_loop hbond
        (hmem_intCube hu le_rfl) (hmem_intCube hu' le_rfl) x

private lemma weighted_sum_sigmaMajorant_le
    {l : ℕ} (hl : 1 ≤ l) (hL : 96 * (d.toNat * l) + 8 * l + 6 < L)
    {Z₀ : Region d L} {wt : Sites d L → ℝ} {M A_kin B_occ : ℝ}
    (hM : 0 ≤ M) (hA : 1 ≤ A_kin) (hB : 0 ≤ B_occ)
    (hwt : ∀ x ∈ Z₀, 0 ≤ wt x ∧ wt x ≤ M)
    (f₀ : TJConf (Sites d L) → H) :
    ∑ x ∈ Z₀, wt x * sigmaMajorant hl hL A_kin B_occ f₀ x ≤
      M * (sigmaConst d * (l : ℝ) ^ 2) *
        (A_kin * kinetic d (thicken d (sigmaRadius d * (l : ℝ)) Z₀) f₀ +
          B_occ * occupation d (thicken d (sigmaRadius d * (l : ℝ)) Z₀) f₀) := by
  set b : ℕ := 4 * l
  have hb1 : 1 ≤ b := by unfold b; omega
  have hL_loop : 24 * (d.toNat * b) + 2 * b + 6 < L := by
    unfold b
    have : d.toNat * (4 * l) = 4 * (d.toNat * l) := by ring
    omega
  set Z_big : Region d L := thicken d (sigmaRadius d * (l : ℝ)) Z₀
  have hRw_sub : thicken d (((24 * d.toNat + 4) * b : ℕ) : ℝ) Z₀ ⊆ Z_big := by
    refine thicken_mono ?_ (Finset.Subset.refl Z₀)
    unfold sigmaRadius b; push_cast; linarith
  have h2b_sub : thicken d ((2 * b + 1 : ℕ) : ℝ) Z₀ ⊆ Z_big := by
    refine thicken_mono ?_ (Finset.Subset.refl Z₀)
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have hd2 : (2 : ℝ) ≤ (d.toNat : ℝ) := by exact_mod_cast dim_two_le_toNat d
    unfold sigmaRadius b; push_cast; nlinarith
  set K := kinetic d Z_big f₀
  set O := occupation d Z_big f₀
  have hK_nn : 0 ≤ K := kinetic_nonneg d Z_big f₀
  have hO_nn : 0 ≤ O := occupation_nonneg d Z_big f₀
  have hA0 : 0 ≤ A_kin := by linarith
  have hpair_maj : ∀ u u' : Fin d.toNat → ℤ,
      ∑ x ∈ Z₀, wt x * offsetMajorant hb1 hL_loop A_kin B_occ f₀ u u' x ≤
        M * (Loops.loopConst d.toNat * (b : ℝ) ^ 2) * (A_kin * K + B_occ * O) := by
    intro u u'
    refine (weighted_sum_offsetMajorant_le hb1 hL_loop hM hA0 hB hwt f₀ u u').trans ?_
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg hM (mul_nonneg (Loops.loopConst_pos d.toNat).le (sq_nonneg _)))
    exact add_le_add
      (mul_le_mul_of_nonneg_left (kinetic_mono hRw_sub f₀) hA0)
      (mul_le_mul_of_nonneg_left (occupation_mono hRw_sub f₀) hB)
  have hb2 : (b : ℝ) ^ 2 = 16 * (l : ℝ) ^ 2 := by unfold b; push_cast; ring
  have hterm1 : (1 / (l : ℝ) ^ d.toNat) *
      (∑ u ∈ intCube d 1, ∑ u' ∈ intCube d b,
        ∑ x ∈ Z₀, wt x * offsetMajorant hb1 hL_loop A_kin B_occ f₀ u u' x) ≤
      (27 : ℝ) ^ d.toNat * (16 * Loops.loopConst d.toNat * (l : ℝ) ^ 2) *
        M * (A_kin * K + B_occ * O) := by
    have hsum_u : ∑ u ∈ intCube d 1, ∑ u' ∈ intCube d b,
        ∑ x ∈ Z₀, wt x * offsetMajorant hb1 hL_loop A_kin B_occ f₀ u u' x ≤
        ((intCube d 1).card : ℝ) * ((intCube d b).card : ℝ) *
          (M * (Loops.loopConst d.toNat * (b : ℝ) ^ 2) * (A_kin * K + B_occ * O)) := by
      refine (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun u' _ =>
        hpair_maj u u').trans (le_of_eq ?_)
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hcard_prod : (1 / (l : ℝ) ^ d.toNat) *
        (((intCube d 1).card : ℝ) * ((intCube d b).card : ℝ)) ≤ (27 : ℝ) ^ d.toNat := by
      rw [intCube_card, intCube_card]
      have h9 : ((2 * b + 1 : ℕ) : ℝ) ≤ 9 * (l : ℝ) := by
        have : 2 * b + 1 ≤ 9 * l := by unfold b; omega
        exact_mod_cast this
      have hpow9 : (((2 * b + 1) ^ d.toNat : ℕ) : ℝ) ≤ (9 * (l : ℝ)) ^ d.toNat := by
        rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) h9 _
      have h3 : (((2 * 1 + 1) ^ d.toNat : ℕ) : ℝ) = (3 : ℝ) ^ d.toNat := by
        rw [Nat.cast_pow]; norm_num
      rw [h3]
      calc
        (1 / (l : ℝ) ^ d.toNat) * ((3 : ℝ) ^ d.toNat * (((2 * b + 1) ^ d.toNat : ℕ) : ℝ))
          ≤ (1 / (l : ℝ) ^ d.toNat) * ((3 : ℝ) ^ d.toNat * (9 * (l : ℝ)) ^ d.toNat) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow9 (by positivity))
              (by positivity)
        _ = (27 : ℝ) ^ d.toNat := by
            have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
            rw [mul_pow, ← mul_assoc ((3 : ℝ) ^ d.toNat), ← mul_pow]
            norm_num
            field_simp
    calc
      (1 / (l : ℝ) ^ d.toNat) * _
        ≤ (1 / (l : ℝ) ^ d.toNat) *
            (((intCube d 1).card : ℝ) * ((intCube d b).card : ℝ) *
              (M * (Loops.loopConst d.toNat * (b : ℝ) ^ 2) * (A_kin * K + B_occ * O))) :=
          mul_le_mul_of_nonneg_left hsum_u (by positivity)
      _ = ((1 / (l : ℝ) ^ d.toNat) * (((intCube d 1).card : ℝ) * ((intCube d b).card : ℝ))) *
            ((16 * Loops.loopConst d.toNat * (l : ℝ) ^ 2) * M * (A_kin * K + B_occ * O)) := by
          rw [hb2]; ring
      _ ≤ (27 : ℝ) ^ d.toNat * (16 * Loops.loopConst d.toNat * (l : ℝ) ^ 2) *
            M * (A_kin * K + B_occ * O) := by
          have := Loops.loopConst_pos d.toNat
          have hright : 0 ≤ (16 * Loops.loopConst d.toNat * (l : ℝ) ^ 2) * M * (A_kin * K + B_occ * O) := by
            positivity
          linarith [mul_le_mul_of_nonneg_right hcard_prod hright]
  have hterm2 : (1 / (l : ℝ) ^ (2 * d.toNat)) *
      (∑ u ∈ intCube d b, ∑ u' ∈ intCube d b,
        ∑ x ∈ Z₀, wt x * offsetMajorant hb1 hL_loop A_kin B_occ f₀ u u' x) ≤
      (81 : ℝ) ^ d.toNat * (16 * Loops.loopConst d.toNat * (l : ℝ) ^ 2) *
        M * (A_kin * K + B_occ * O) := by
    have hsum_u : ∑ u ∈ intCube d b, ∑ u' ∈ intCube d b,
        ∑ x ∈ Z₀, wt x * offsetMajorant hb1 hL_loop A_kin B_occ f₀ u u' x ≤
        ((intCube d b).card : ℝ) * ((intCube d b).card : ℝ) *
          (M * (Loops.loopConst d.toNat * (b : ℝ) ^ 2) * (A_kin * K + B_occ * O)) := by
      refine (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun u' _ =>
        hpair_maj u u').trans (le_of_eq ?_)
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hcard_prod : (1 / (l : ℝ) ^ (2 * d.toNat)) *
        (((intCube d b).card : ℝ) * ((intCube d b).card : ℝ)) ≤ (81 : ℝ) ^ d.toNat := by
      rw [intCube_card]
      have h9 : ((2 * b + 1 : ℕ) : ℝ) ≤ 9 * (l : ℝ) := by
        have : 2 * b + 1 ≤ 9 * l := by unfold b; omega
        exact_mod_cast this
      have hpow9 : (((2 * b + 1) ^ d.toNat : ℕ) : ℝ) ≤ (9 * (l : ℝ)) ^ d.toNat := by
        rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) h9 _
      calc
        (1 / (l : ℝ) ^ (2 * d.toNat)) *
            ((((2 * b + 1) ^ d.toNat : ℕ) : ℝ) * (((2 * b + 1) ^ d.toNat : ℕ) : ℝ))
          ≤ (1 / (l : ℝ) ^ (2 * d.toNat)) *
              ((9 * (l : ℝ)) ^ d.toNat * (9 * (l : ℝ)) ^ d.toNat) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hpow9 hpow9 (by positivity) (by positivity))
              (by positivity)
        _ = (81 : ℝ) ^ d.toNat := by
            have hl0 : (l : ℝ) ^ d.toNat ≠ 0 :=
              pow_ne_zero _ (by exact_mod_cast (show l ≠ 0 by omega))
            have h81 : (9 * (l : ℝ)) ^ d.toNat * (9 * (l : ℝ)) ^ d.toNat =
                (81 : ℝ) ^ d.toNat * ((l : ℝ) ^ d.toNat * (l : ℝ) ^ d.toNat) := by
              rw [← mul_pow, show 9 * (l : ℝ) * (9 * (l : ℝ)) = 81 * ((l : ℝ) * (l : ℝ)) by ring,
                mul_pow, mul_pow]
            rw [h81, two_mul, pow_add]
            field_simp
    calc
      (1 / (l : ℝ) ^ (2 * d.toNat)) * _
        ≤ (1 / (l : ℝ) ^ (2 * d.toNat)) *
            (((intCube d b).card : ℝ) * ((intCube d b).card : ℝ) *
              (M * (Loops.loopConst d.toNat * (b : ℝ) ^ 2) * (A_kin * K + B_occ * O))) :=
          mul_le_mul_of_nonneg_left hsum_u (by positivity)
      _ = ((1 / (l : ℝ) ^ (2 * d.toNat)) * (((intCube d b).card : ℝ) * ((intCube d b).card : ℝ))) *
            ((16 * Loops.loopConst d.toNat * (l : ℝ) ^ 2) * M * (A_kin * K + B_occ * O)) := by
          rw [hb2]; ring
      _ ≤ (81 : ℝ) ^ d.toNat * (16 * Loops.loopConst d.toNat * (l : ℝ) ^ 2) *
            M * (A_kin * K + B_occ * O) := by
          have := Loops.loopConst_pos d.toNat
          have hright : 0 ≤ (16 * Loops.loopConst d.toNat * (l : ℝ) ^ 2) * M * (A_kin * K + B_occ * O) := by
            positivity
          linarith [mul_le_mul_of_nonneg_right hcard_prod hright]
  have hterm3 : ∑ x ∈ Z₀, wt x * closeHoleWt d b x f₀ ≤
      (16 * twoHoleLocalConst d * (l : ℝ) ^ 2) * M * (A_kin * K + B_occ * O) := by
    have h1 : ∑ x ∈ Z₀, wt x * closeHoleWt d b x f₀ ≤
        M * ∑ x ∈ Z₀, closeHoleWt d b x f₀ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_right (hwt x hx).2 (closeHoleWt_nonneg b x f₀)
    have hL_2b1 : 2 * b + 1 ≤ L := by omega
    have h2 := (sum_closeHoleWt_le hb1 hL_2b1 Z₀ f₀).trans
      (mul_le_mul_of_nonneg_left (kinetic_mono h2b_sub f₀)
        (mul_nonneg (twoHoleLocalConst_pos d).le (sq_nonneg _)))
    have hK_le : K ≤ A_kin * K + B_occ * O := by nlinarith [mul_nonneg hB hO_nn]
    calc
      ∑ x ∈ Z₀, wt x * closeHoleWt d b x f₀
        ≤ M * (twoHoleLocalConst d * (b : ℝ) ^ 2 * K) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hM)
      _ = (16 * twoHoleLocalConst d * (l : ℝ) ^ 2) * M * K := by rw [hb2]; ring
      _ ≤ (16 * twoHoleLocalConst d * (l : ℝ) ^ 2) * M * (A_kin * K + B_occ * O) := by
          have := twoHoleLocalConst_pos d
          exact mul_le_mul_of_nonneg_left hK_le (by positivity)
  have hexpand : ∑ x ∈ Z₀, wt x * sigmaMajorant hl hL A_kin B_occ f₀ x =
      (1 / (l : ℝ) ^ d.toNat) *
        (∑ u ∈ intCube d 1, ∑ u' ∈ intCube d b,
          ∑ x ∈ Z₀, wt x * offsetMajorant hb1 hL_loop A_kin B_occ f₀ u u' x) +
      (1 / (l : ℝ) ^ (2 * d.toNat)) *
        (∑ u ∈ intCube d b, ∑ u' ∈ intCube d b,
          ∑ x ∈ Z₀, wt x * offsetMajorant hb1 hL_loop A_kin B_occ f₀ u u' x) +
      (∑ x ∈ Z₀, wt x * closeHoleWt d b x f₀) := by
    unfold sigmaMajorant
    simp only [mul_add, Finset.sum_add_distrib]
    congr 2
    · simp_rw [← mul_assoc, mul_comm (wt _) (1 / (l : ℝ) ^ d.toNat), mul_assoc]
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
    · simp_rw [← mul_assoc, mul_comm (wt _) (1 / (l : ℝ) ^ (2 * d.toNat)), mul_assoc]
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
  rw [hexpand]
  calc
    _ ≤ (27 : ℝ) ^ d.toNat * (16 * Loops.loopConst d.toNat * (l : ℝ) ^ 2) *
          M * (A_kin * K + B_occ * O) +
        (81 : ℝ) ^ d.toNat * (16 * Loops.loopConst d.toNat * (l : ℝ) ^ 2) *
          M * (A_kin * K + B_occ * O) +
        (16 * twoHoleLocalConst d * (l : ℝ) ^ 2) * M * (A_kin * K + B_occ * O) :=
      add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = M * (sigmaConst d * (l : ℝ) ^ 2) * (A_kin * K + B_occ * O) := by
      unfold sigmaConst
      ring

/-- **Reading-summed & site-weighted Equation (8.4)**:
for `1 ≤ l` and `96 * d * l + 8 * l + 6 < L`, if `fS : Rd → ...` is a reading decomposition of
`f₀` satisfying Lemma 8.2, then for any non-negative site weights `0 ≤ wt(x) ≤ M` on `Z₀`:
`∑_{x ∈ Z₀} wt(x) ∑_s ⟨f_s(X̂; x), Σ(x) f_s(X̂; x)⟩ ≤ M * C_Σ * l² * (A_kin * k_{Z₀^{(C_* l)}} + B_occ * n_{Z₀^{(C_* l)}})`. -/
theorem weighted_sum_readings_sigmaAt_le {Rd : Type} [Fintype Rd]
    {l : ℕ} (hl : 1 ≤ l) (hL : 96 * (d.toNat * l) + 8 * l + 6 < L)
    {Z₀ : Region d L} {wt : Sites d L → ℝ} {M A_kin B_occ : ℝ}
    (hM : 0 ≤ M) (hA : 1 ≤ A_kin) (hB : 0 ≤ B_occ)
    (hwt : ∀ x ∈ Z₀, 0 ≤ wt x ∧ wt x ≤ M)
    {fS : Rd → TJConf (Sites d L) → H} {f₀ : TJConf (Sites d L) → H}
    (hnorm : PreservesHoles fS f₀)
    (hbond : ∀ u v : Sites d L, (torusGraph d.toNat L).Adj u v →
      ∑ s : Rd, ordCost (stdSign _) u v (fS s) ≤
        A_kin * ordCost (stdSign _) u v f₀ + B_occ * Exclusion.siteWt f₀ u) :
    ∑ x ∈ Z₀, wt x * (∑ s : Rd, sigmaAt d l x (fS s)) ≤
      M * (sigmaConst d * (l : ℝ) ^ 2) *
        (A_kin * kinetic d (thicken d (sigmaRadius d * (l : ℝ)) Z₀) f₀ +
          B_occ * occupation d (thicken d (sigmaRadius d * (l : ℝ)) Z₀) f₀) := by
  refine (Finset.sum_le_sum fun x hx =>
    mul_le_mul_of_nonneg_left
      (sum_readings_sigmaAt_le_majorant hl hL hnorm hbond x) (hwt x hx).1).trans ?_
  exact weighted_sum_sigmaMajorant_le hl hL hM hA hB hwt f₀

/-- **Equation (8.4) (`g:eq:Sigma`), single-state form**:
`∑_{x ∈ Z₀} ⟨f(X̂; x), Σ(x) f(X̂; x)⟩ ≤ C_Σ l² k_{Z₀^{(C_* l)}}(f)`. -/
theorem sum_sigmaAt_le {l : ℕ} (hl : 1 ≤ l) (hL : 96 * (d.toNat * l) + 8 * l + 6 < L)
    (Z₀ : Region d L) (f : TJConf (Sites d L) → H) :
    ∑ x ∈ Z₀, sigmaAt d l x f ≤
      sigmaConst d * (l : ℝ) ^ 2 *
        kinetic d (thicken d (sigmaRadius d * (l : ℝ)) Z₀) f := by
  have h := weighted_sum_readings_sigmaAt_le (Rd := Unit) hl hL
    (Z₀ := Z₀) (wt := fun _ => (1 : ℝ)) (M := 1) (A_kin := 1) (B_occ := 0)
    zero_le_one le_rfl le_rfl (fun _ _ => ⟨zero_le_one, le_rfl⟩)
    (fS := fun _ => f) (f₀ := f) (fun _ => by simp) (fun _ _ _ => by simp)
  simpa using h

/-- **Section 8.4 surface-averaged reading-summed `Σ(x)` bound**:
for a surface/partition law `π : Law Ω`, draw-dependent reading decompositions `fRead ω s` of a
fixed state `f₀` satisfying Lemma 8.2 on every positive-weight draw, and non-negative random site
weights `W ω x ≥ 0` on `Z₀` with `π.mean (W · x) ≤ M`, the expectation of
`∑_{x ∈ Z₀} W(ω, x) ∑_s ⟨f_s(X̂; x), Σ(x) f_s(X̂; x)⟩` is at most
`M * C_Σ l² * (A_kin * k_{Z₀^{(C_* l)}}(f₀) + B_occ * n_{Z₀^{(C_* l)}}(f₀))`. -/
theorem mean_weighted_sum_readings_sigmaAt_le {Ω Rd : Type} [Fintype Ω] [Fintype Rd]
    (π : Law Ω) {l : ℕ} (hl : 1 ≤ l) (hL : 96 * (d.toNat * l) + 8 * l + 6 < L)
    {Z₀ : Region d L} {W : Ω → Sites d L → ℝ} {M A_kin B_occ : ℝ}
    (hM : 0 ≤ M) (hA : 1 ≤ A_kin) (hB : 0 ≤ B_occ)
    (hW_nn : ∀ ω, 0 < π.weight ω → ∀ x ∈ Z₀, 0 ≤ W ω x)
    (hW_mean : ∀ x ∈ Z₀, π.mean (fun ω => W ω x) ≤ M)
    {fRead : Ω → Rd → TJConf (Sites d L) → H} {f₀ : TJConf (Sites d L) → H}
    (hnorm : ∀ ω, 0 < π.weight ω → PreservesHoles (fRead ω) f₀)
    (hbond : ∀ ω, 0 < π.weight ω → ∀ u v : Sites d L, (torusGraph d.toNat L).Adj u v →
      ∑ s : Rd, ordCost (stdSign _) u v (fRead ω s) ≤
        A_kin * ordCost (stdSign _) u v f₀ + B_occ * Exclusion.siteWt f₀ u) :
    π.mean (fun ω => ∑ x ∈ Z₀, W ω x * ∑ s : Rd, sigmaAt d l x (fRead ω s)) ≤
      M * (sigmaConst d * (l : ℝ) ^ 2) *
        (A_kin * kinetic d (thicken d (sigmaRadius d * (l : ℝ)) Z₀) f₀ +
          B_occ * occupation d (thicken d (sigmaRadius d * (l : ℝ)) Z₀) f₀) := by
  refine (π.mean_le fun ω hω => Finset.sum_le_sum fun x hx =>
    mul_le_mul_of_nonneg_left
      (sum_readings_sigmaAt_le_majorant hl hL (hnorm ω hω) (hbond ω hω) x)
      (hW_nn ω hω x hx)).trans ?_
  rw [π.mean_sum]
  have hpull : ∑ x ∈ Z₀, π.mean (fun ω => W ω x * sigmaMajorant hl hL A_kin B_occ f₀ x) =
      ∑ x ∈ Z₀, π.mean (fun ω => W ω x) * sigmaMajorant hl hL A_kin B_occ f₀ x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp_rw [mul_comm (W _ x)]
    rw [π.mean_scale, mul_comm]
  rw [hpull]
  refine weighted_sum_sigmaMajorant_le hl hL hM hA hB (fun x hx => ⟨?_, hW_mean x hx⟩) f₀
  have h0 : π.mean (fun _ => (0 : ℝ)) ≤ π.mean (fun ω => W ω x) :=
    π.mean_le fun ω hω => hW_nn ω hω x hx
  simpa using h0

end SigmaBound
end WeakExchange.Crude
