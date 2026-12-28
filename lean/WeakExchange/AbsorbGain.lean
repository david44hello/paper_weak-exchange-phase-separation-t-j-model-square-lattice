-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.AbsorbHot
public import WeakExchange.Interior
import Mathlib

/-!
# One-body interior preservation and Step 2 cube-budget gain (Section 6, Step 2)

Proves:
1. Cutoff scaling `scalePair` (`(ψ Γ ψ, P)`) and exact interior agreement of the one-body
   collar replacement `(Γ_r, P_r)` with `(Γ, P)` on `fiveCube d L q a` (`5a`) for every
   cube `a ∉ hotZone` with `withinDist (r - 9) a`, including invariance of `weightedTrace`,
   `cubeOcc`, and `Cells.charge`.
2. Conversion of the Lemma 4.4 cube budget inequalities (`CubeBudget`) and the Section 4.3
   raw/truncated spin-label expectations (`SpinLabelLaw`) into the Step 2 lower bound
   (Equation (6.4), `step2_gain`):
   `4 c_* b^((d - 1)/d) s₁^(d - 1) Pay + c_w ∑_{Q ∈ collar(M), dist(Q) ≤ r - 9} g(Q) - δ C Pay - ξ V`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace Absorb

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators Matrix ComplexConjugate ComplexOrder

/-! ### Part 1: One-body weighted trace, cube occupation, cutoff scaling, and `5Q` invariance -/

section InteriorInvariance

variable {d : Dim} {L q : ℕ} [NeZero L]

/-- Site-weighted one-body trace `∑_x w(x) Tr_{ℂ²}(Γ(x, x))`. -/
def weightedTrace (p : Pair d L) (w : Sites d L → ℝ) : ℝ :=
  ∑ x : Sites d L, w x * ∑ i : Fin 2, (p.Γ (x, i) (x, i)).re

lemma site_diag_nonneg (p : Pair d L) (x : Sites d L) :
    0 ≤ ∑ i : Fin 2, (p.Γ (x, i) (x, i)).re :=
  Finset.sum_nonneg fun i _ =>
    (Complex.nonneg_iff.mp (p.positive.diag_nonneg (i := (x, i)))).1

lemma weightedTrace_nonneg (p : Pair d L) {w : Sites d L → ℝ} (hw : ∀ x, 0 ≤ w x) :
    0 ≤ weightedTrace p w :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (site_diag_nonneg p x)

/-- Relative smoothed one-body occupancy `Tr(χ_a Γ χ_a) / (ρ_* (q / R)^d)`. -/
def cubeOcc (p : Pair d L) (D : Grid d L q) (R : ℝ) (a : Sites d L) : ℝ :=
  weightedTrace p (fun x => D.χ a x ^ 2) / (rhoStarConst d * ((q : ℝ) / R) ^ d.toNat)

lemma cubeOcc_nonneg (p : Pair d L) (D : Grid d L q) {R : ℝ} (hR : 0 < R)
    (a : Sites d L) : 0 ≤ cubeOcc p D R a := by
  have hρ := Sec1.rhoStarConst_pos d
  have hq : (0 : ℝ) < q := by exact_mod_cast D.positive
  unfold cubeOcc
  exact div_nonneg (weightedTrace_nonneg p fun _ => sq_nonneg _) (by positivity)

/-- Scalar cutoff scaling `(ψ Γ ψ, P)` keeping the support projection `(p.Ω, p.χ)` fixed,
as used in Propositions 4.6 and 5.2. -/
def scalePair (p : Pair d L) (ψ : Sites d L → ℝ)
    (hψ : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) : Pair d L where
  Ω := p.Ω
  χ := p.χ
  unit := p.unit
  F := Pair.multiplier d L ψ * p.F
  cap := by
    let D_ψ := Pair.multiplier d L ψ
    let E_ψ := Pair.multiplier d L (fun x => Real.sqrt (1 - ψ x ^ 2))
    let P := spinProjection (d := d) p.Ω p.χ
    have hident : P = D_ψ * P * D_ψᴴ + E_ψ * P * E_ψᴴ := by
      ext i j
      rw [Matrix.add_apply, Pair.multiplier_entry, Pair.multiplier_entry]
      rcases i with ⟨x, i⟩
      rcases j with ⟨y, j⟩
      by_cases hxy : x = y
      · subst hxy
        have hnn : 0 ≤ 1 - ψ x ^ 2 := by nlinarith [(hψ x).1, (hψ x).2]
        have hsq : (ψ x : ℂ) ^ 2 + (Real.sqrt (1 - ψ x ^ 2) : ℂ) ^ 2 = 1 := by
          norm_cast
          rw [Real.sq_sqrt hnn]
          ring
        by_cases hx : x ∈ p.Ω
        · simp only [P, spinProjection, hx, and_self, Matrix.of_apply, ↓reduceIte]
          linear_combination -(rankOneProj (p.χ x) i j) * hsq
        · simp [P, spinProjection, hx]
      · simp [P, spinProjection, hxy]
    have h := (p.cap.mul_mul_conjTranspose_same D_ψ).add
      (p.proj_positive.mul_mul_conjTranspose_same E_ψ)
    rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_eq_add_sub] at h
    change (P - (D_ψ * p.F) * (D_ψ * p.F)ᴴ).PosSemidef
    rw [hident, Matrix.conjTranspose_mul]
    simpa only [Pair.Γ, Matrix.mul_assoc] using h

lemma scalePair_Γ (p : Pair d L) (ψ : Sites d L → ℝ)
    (hψ : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) (i j : Orb d L) :
    (scalePair p ψ hψ).Γ i j = (ψ i.1 : ℂ) * p.Γ i j * (ψ j.1 : ℂ) := by
  rw [← Pair.multiplier_entry (d := d) ψ p.Γ i j]
  simp only [Pair.Γ, scalePair, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Every cube corner `a` with `withinDist (r - 9) a` (`10 ≤ r`) has its entire `fiveCube` (`5a`)
at distance strictly greater than `3q ≥ 4R` from any surface realization
`I ⊆ thicken d (2 * q) (outerRegion d L q u r)`. -/
lemma fiveCube_subset_exterior_interior (hq : 0 < q) (hL : q ∣ L)
    {r : ℕ} (hr : 10 ≤ r) {R : ℝ} (hRq : 4 * R ≤ (q : ℝ))
    {u : Sites d L → Kind} {a : Sites d L}
    (ha : a ∈ corners d L q) (hwd : withinDist d L q u (r - 9) a)
    {I : Region d L} (hI : I ⊆ thicken d (2 * (q : ℝ)) (outerRegion d L q u r)) :
    fiveCube d L q a ⊆ Iᶜ ∩ away d (4 * R) (Iᶜ)ᶜ := by
  intro x hx
  obtain ⟨b, hb2, hxb⟩ := Finset.mem_biUnion.mp hx
  have hbc : b ∈ corners d L q := neighborhood_subset_corners hL ha hb2
  have hba : torusMaxDist b a ≤ 2 * q := (mem_neighborhood_iff hq hL ha hbc).mp hb2
  have hab : torusMaxDist a b ≤ 2 * q := by rwa [Whitney.torusMaxDist_comm]
  have hwd_b : withinDist d L q u ((r - 9) + 2) b := withinDist_step hab hwd
  have hfar : ∀ y ∈ I, 3 * q < torusMaxDist x y := by
    intro y hy
    by_contra hnot
    have hxy : torusMaxDist x y ≤ 3 * q := Nat.le_of_not_lt hnot
    obtain ⟨_, z, hz, hyz_r⟩ := Finset.mem_filter.mp (hI hy)
    have hyz : torusMaxDist y z ≤ 2 * q := by exact_mod_cast hyz_r
    obtain ⟨c, hc, hzc⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hcc, hnot_c⟩ := Finset.mem_filter.mp hc
    have hxz : torusMaxDist x z ≤ 5 * q :=
      (Whitney.torusMaxDist_triangle x y z).trans (by omega)
    have hbc_dist : torusMaxDist b c ≤ 5 * q :=
      torusMaxDist_corners_le_of_mem_cube hq hL hbc hcc hxb hzc hxz
    have hwd_c := withinDist_step hbc_dist hwd_b
    exact hnot_c (withinDist_mono (by omega : (r - 9) + 2 + 5 ≤ r) hwd_c)
  refine Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr fun hxI => ?_,
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun y hy => ?_⟩⟩
  · have hlt := hfar x hxI
    rw [Whitney.torusMaxDist_self] at hlt
    omega
  · rw [compl_compl] at hy
    have hlt := hfar y hy
    have hq_le : (q : ℝ) ≤ (torusMaxDist x y : ℝ) := by
      exact_mod_cast (by omega : q ≤ torusMaxDist x y)
    linarith

/-- Every cell `z ∈ K.inside (enlarged d L q a)` has its enlarged cell `K.large z`
(of half-side `20 w R`) contained in `fiveCube d L q a` whenever `21 * w * R ≤ q`. -/
lemma cells_large_subset_fiveCube (hq : 0 < q) (hL : q ∣ L)
    {R w : ℝ} (_hwR : 0 < w * R) (h21 : 21 * w * R ≤ (q : ℝ))
    (K : Cells d L R w) {a z : Sites d L}
    (ha : a ∈ corners d L q) (hz : z ∈ K.inside (enlarged d L q a)) :
    K.large z ⊆ fiveCube d L q a := by
  classical
  have hz_box : z ∈ K.box z := by
    rw [Cells.box, cube, Finset.mem_filter]
    exact ⟨Finset.mem_univ z, fun _ => by simp [K.pos]⟩
  have hz_enl : z ∈ enlarged d L q a := (Finset.mem_filter.mp hz).2 hz_box
  rw [enlarged_eq_nearCube_one hq hL ha] at hz_enl
  obtain ⟨b, hb1, hzb⟩ := Finset.mem_biUnion.mp hz_enl
  have hbc : b ∈ corners d L q := neighborhood_subset_corners hL ha hb1
  have hba : torusMaxDist b a ≤ 1 * q := (mem_neighborhood_iff hq hL ha hbc).mp hb1
  intro x hx
  have hxz : torusMaxDist x z ≤ 1 * q := by
    rw [Whitney.torusMaxDist_eq_sup_coordDist]
    refine Finset.sup_le fun j _ => ?_
    obtain ⟨m, hm_eq, hm_lo, hm_hi⟩ := (Finset.mem_filter.mp hx).2 j
    have hk1 : (1 : ℝ) ≤ (K.k : ℝ) := by exact_mod_cast K.pos
    have hk_hi : (K.k : ℝ) ≤ w * R / 4 := K.size.2
    let n : ℕ := m.natAbs
    have hval_le : ((n : ZMod L)).val ≤ n := by
      rw [ZMod.val_natCast]
      exact Nat.mod_le n L
    rcases le_or_gt 0 m with hm0 | hm_neg
    · have hmn : (n : ℤ) = m := Int.natAbs_of_nonneg hm0
      have hmn_r : (n : ℝ) = (m : ℝ) := by exact_mod_cast hmn
      have hnq : n ≤ q := by
        have : (n : ℝ) ≤ (q : ℝ) := by linarith
        exact_mod_cast this
      have hdiff : x j - z j = (n : ZMod L) := by
        rw [← hm_eq, ← hmn]; simp
      unfold Whitney.coordDist
      rw [hdiff]
      exact (min_le_left _ _).trans (hval_le.trans (by omega))
    · have hmn : (n : ℤ) = -m := Int.ofNat_natAbs_of_nonpos hm_neg.le
      have hmn_r : (n : ℝ) = -(m : ℝ) := by exact_mod_cast hmn
      have hnq : n ≤ q := by
        have : (n : ℝ) ≤ (q : ℝ) := by linarith
        exact_mod_cast this
      have hdiff : z j - x j = (n : ZMod L) := by
        have hcast : (n : ZMod L) = -((m : ZMod L)) := by
          rw [← Int.cast_natCast, hmn, Int.cast_neg]
        rw [hcast, hm_eq]; ring
      rw [Whitney.coordDist_comm]
      unfold Whitney.coordDist
      rw [hdiff]
      exact (min_le_left _ _).trans (hval_le.trans (by omega))
  let c := Whitney.cornerOf q x
  have hcc : c ∈ corners d L q := Whitney.cornerOf_mem_corners x
  have hxc : x ∈ cube q c := Whitney.mem_cube_cornerOf hq x
  have hcb : torusMaxDist c b ≤ 1 * q :=
    torusMaxDist_corners_le_of_mem_cube hq hL hcc hbc hxc hzb hxz
  have hca : torusMaxDist c a ≤ 2 * q :=
    (Whitney.torusMaxDist_triangle c b a).trans (by omega)
  exact Finset.mem_biUnion.mpr ⟨c, (mem_neighborhood_iff hq hL ha hcc).mpr hca, hxc⟩

/-- For every neighbor `b ∈ neighborhood d q 1 a` of `a ∈ corners d L q`, the support of `D.χ b`
lies inside `fiveCube d L q a`. -/
lemma supp_chi_neighbor_subset_fiveCube (D : Grid d L q)
    {a b : Sites d L} (ha : a ∈ corners d L q) (hb : b ∈ neighborhood d q 1 a)
    {x : Sites d L} (hne : D.χ b x ≠ 0) :
    x ∈ fiveCube d L q a := by
  have hbc : b ∈ corners d L q := neighborhood_subset_corners D.divides ha hb
  obtain ⟨y, hy, hdist⟩ := D.support b hbc x hne
  let c := Whitney.cornerOf q x
  have hcc : c ∈ corners d L q := Whitney.cornerOf_mem_corners x
  have hxc : x ∈ cube q c := Whitney.mem_cube_cornerOf D.positive x
  have hcb : torusMaxDist c b ≤ 1 * q :=
    torusMaxDist_corners_le_of_mem_cube D.positive D.divides hcc hbc hxc hy (by omega)
  have hba : torusMaxDist b a ≤ 1 * q :=
    (mem_neighborhood_iff D.positive D.divides ha hbc).mp hb
  have hca : torusMaxDist c a ≤ 2 * q :=
    (Whitney.torusMaxDist_triangle c b a).trans (by omega)
  exact Finset.mem_biUnion.mpr ⟨c,
    (mem_neighborhood_iff D.positive D.divides ha hcc).mpr hca, hxc⟩

omit q in
private lemma sum_sq2_deltaColumn (p : Pair d L) (x y : Sites d L) :
    (∑ k : Orb d L, HubbardTexture.sq2 (p.deltaColumn x y k)) =
      ∑ j : Fin 2, (p.Γ (y, j) (y, j) + p.Γ (x, j) (x, j) -
        p.Γ (y, j) (x, j) - p.Γ (x, j) (y, j)).re := by
  unfold HubbardTexture.sq2 Pair.deltaColumn Pair.Γ
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.sub_re, Complex.add_re,
    Complex.re_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Complex.sq_norm, Complex.normSq_apply, RCLike.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_im]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Exact local agreement on any subset `B`: if two `Pair`s agree in `Ω`, `χ`, and all matrix
elements of `Γ` on `B`, they have identical `localTrace`, `bad`, and `q` on every `S ⊆ B`,
and identical `weightedTrace` for any weight supported in `B`. -/
lemma pair_eq_on_region_invariants {p₁ p₂ : Pair d L} {B : Region d L}
    (hΩχ : ∀ x ∈ B, (x ∈ p₁.Ω ↔ x ∈ p₂.Ω) ∧ p₁.χ x = p₂.χ x)
    (hΓ : ∀ x ∈ B, ∀ y ∈ B, ∀ i j : Fin 2, p₁.Γ (x, i) (y, j) = p₂.Γ (x, i) (y, j)) :
    (∀ {w : Sites d L → ℝ}, (∀ x, w x ≠ 0 → x ∈ B) →
      weightedTrace p₁ w = weightedTrace p₂ w) ∧
    (∀ {S : Region d L}, S ⊆ B → ∀ (R η : ℝ),
      p₁.localTrace S = p₂.localTrace S ∧ (p₁.bad R η S ↔ p₂.bad R η S)) ∧
    (∀ {S : Region d L}, S ⊆ B → ∀ (W : Window) (R : ℝ),
      p₁.q W R S = p₂.q W R S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    unfold weightedTrace
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h0 : w x = 0
    · simp [h0]
    · have hxB := hw x h0
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [hΓ x hxB x hxB i i]
  · intro S hSB R η
    have htr : p₁.localTrace S = p₂.localTrace S := by
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun i _ => ?_
      rw [hΓ x (hSB hx) x (hSB hx) i i]
    refine ⟨htr, ?_⟩
    have hempty : p₁.empty R η S ↔ p₂.empty R η S := by
      have he : S ∩ p₁.Ω = S ∩ p₂.Ω := by
        ext x
        simp only [Finset.mem_inter]
        exact and_congr_right fun hx => (hΩχ x (hSB hx)).1
      rw [Pair.empty, Pair.empty, he, htr]
    have hfull : p₁.full R η S ↔ p₂.full R η S := by
      have he : S \ p₁.Ω = S \ p₂.Ω := by
        ext x
        simp only [Finset.mem_sdiff]
        exact and_congr_right fun hx => not_congr (hΩχ x (hSB hx)).1
      have hblk : ∀ χ : Spinor,
          Pair.block (d := d) S (p₁.Γ - Pair.ballKernel d L R χ) =
            Pair.block (d := d) S (p₂.Γ - Pair.ballKernel d L R χ) := by
        intro χ
        ext ⟨x, i⟩ ⟨y, j⟩
        simp only [Pair.block, Matrix.of_apply, Matrix.sub_apply]
        split_ifs with h
        · rw [hΓ x (hSB h.1) y (hSB h.2) i j]
        · rfl
      rw [Pair.full, Pair.full, he]
      refine and_congr_right fun _ => exists_congr fun χ => and_congr_right fun _ => ?_
      have hn : (∑ x ∈ S, ∑ j : Fin 3, (blochVec (p₁.χ x) j - blochVec χ j) ^ 2) =
          ∑ x ∈ S, ∑ j : Fin 3, (blochVec (p₂.χ x) j - blochVec χ j) ^ 2 :=
        Finset.sum_congr rfl fun x hx => by rw [(hΩχ x (hSB hx)).2]
      rw [hn, hblk χ]
    rw [Pair.bad, Pair.bad, hfull, hempty]
  · intro S hSB W R
    unfold Pair.q
    refine Finset.sum_congr rfl fun dir _ => ?_
    congr 1
    funext t
    unfold Pair.shifted
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    dsimp only
    split_ifs with hy
    · have hxB := hSB hx
      have hyB := hSB hy
      rw [sum_sq2_deltaColumn p₁, sum_sq2_deltaColumn p₂]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hΓ _ hyB _ hyB j j, hΓ x hxB x hxB j j, hΓ _ hyB x hxB j j, hΓ x hxB _ hyB j j]
    · rfl

/-- Master `5Q` replacement invariance lemma for Step 2: when `withinDist (r - 9) a` and
`a ∉ hotZone`, the replacement pair `p_rep` preserving `scalePair p ψ_r` on `Iᶜ` has the same
`weightedTrace` and `cubeOcc` on `a` and all its neighbors `b ∈ neighborhood d q 1 a`, and
the same `K.charge` at `a`, as the original pair `p`. -/
theorem replacement_fiveCube_invariance (D : Grid d L q)
    {M r : ℕ} (hr10 : 10 ≤ r)
    {R w C₂ : ℝ} (hRq : 4 * R ≤ (q : ℝ)) (hwR : 0 < w * R) (h21 : 21 * w * R ≤ (q : ℝ))
    {u : Sites d L → Kind} {f : Wave d L} {a : Sites d L}
    (ha : a ∈ corners d L q)
    (hwd : withinDist d L q u (r - 9) a)
    (hnot_hz : a ∉ hotZone d L q M R C₂ u f r)
    {I : Region d L} (hI : I ⊆ thicken d (2 * (q : ℝ)) (outerRegion d L q u r))
    {p p_rep : Pair d L}
    (hpres : Pair.preserves R
      (scalePair p (psiHot q (hotCore d L q M R C₂ u f r))
        (fun x => psiHot_mem_Icc q _ x)) p_rep Iᶜ) :
    (∀ b ∈ neighborhood d q 1 a,
      weightedTrace p_rep (fun x => D.χ b x ^ 2) = weightedTrace p (fun x => D.χ b x ^ 2) ∧
      cubeOcc p_rep D R b = cubeOcc p D R b) ∧
    (∀ (K : Cells d L R w) (W : Window) (η : ℝ),
      K.charge W η C₂ q p_rep a = K.charge W η C₂ q p a) := by
  set B := fiveCube d L q a
  have hB_int : B ⊆ Iᶜ ∩ away d (4 * R) (Iᶜ)ᶜ :=
    fiveCube_subset_exterior_interior D.positive D.divides hr10 hRq ha hwd hI
  have hψ1 : ∀ x ∈ B, psiHot q (hotCore d L q M R C₂ u f r) x = 1 := fun x hx =>
    (psiHot_eq_one_on_fiveCube_of_not_mem_hotZone D.positive D.divides ha hnot_hz hx).1
  have hΩχ : ∀ x ∈ B, (x ∈ p_rep.Ω ↔ x ∈ p.Ω) ∧ p_rep.χ x = p.χ x := by
    intro x hx
    exact hpres.1 x (Finset.mem_inter.mp (hB_int hx)).1
  have hΓ : ∀ x ∈ B, ∀ y ∈ B, ∀ i j : Fin 2,
      p_rep.Γ (x, i) (y, j) = p.Γ (x, i) (y, j) := by
    intro x hx y hy i j
    rw [Pair.interior_eq hpres (hB_int hx) (hB_int hy), scalePair_Γ]
    dsimp only
    rw [hψ1 x hx, hψ1 y hy]
    simp
  obtain ⟨hwtr, hbad, hq_eq⟩ := pair_eq_on_region_invariants hΩχ hΓ
  refine ⟨?_, ?_⟩
  · intro b hb
    have hwt : weightedTrace p_rep (fun x => D.χ b x ^ 2) =
        weightedTrace p (fun x => D.χ b x ^ 2) := by
      refine hwtr fun x hne => ?_
      have hne' : D.χ b x ≠ 0 := fun h0 => hne (by rw [h0]; ring)
      exact supp_chi_neighbor_subset_fiveCube D ha hb hne'
    exact ⟨hwt, by unfold cubeOcc; rw [hwt]⟩
  · intro K W η
    unfold Cells.charge Cells.badCharge
    dsimp only
    have henl_sub : enlarged d L q a ⊆ B := enlarged_subset_fiveCube D.positive D.divides ha
    rw [hq_eq henl_sub W R]
    congr 1
    refine Finset.sum_congr rfl fun z hz => ?_
    have hlarge_sub : K.large z ⊆ B :=
      cells_large_subset_fiveCube D.positive D.divides hwR h21 K ha hz
    obtain ⟨htr_z, hbad_z⟩ := hbad hlarge_sub R η
    by_cases hb_z : p.bad R η (K.large z)
    · have hb_rep : p_rep.bad R η (K.large z) := hbad_z.mpr hb_z
      rw [ite_eq_left hb_rep, ite_eq_left hb_z, htr_z]
    · have hb_rep : ¬ p_rep.bad R η (K.large z) := fun h => hb_z (hbad_z.mp h)
      rw [ite_eq_right hb_rep, ite_eq_right hb_z]

end InteriorInvariance

/-! ### Part 2: Pure scalar arithmetic helpers for Lemma 4.4 truncation loss -/

section ScalarPaymentArithmetic

private lemma pay_arith_low {b t_thresh A_coeff α_mult c_pay s_pow u_r u_t T_a : ℝ}
    (hα : 0 ≤ α_mult) (hA : 0 ≤ A_coeff) (ht_pos : 0 < t_thresh)
    (ht_b : t_thresh ≤ b / 72) (hT_nn : 0 ≤ T_a)
    (hA_eq : A_coeff = α_mult * (c_pay * s_pow))
    (hur_lo : b / 8 ≤ u_r) (hur_hi : u_r ≤ 1 - 3 * b / 4) (hut_le : u_t ≤ u_r)
    (hpay : (b / 9 ≤ u_t ∧ u_t ≤ 1 - b / 2) → c_pay * s_pow * (1 + u_t) ≤ T_a) :
    A_coeff * (1 + u_r) ≤
      α_mult * T_a + A_coeff * (1 + 3 / t_thresh) * (u_r - u_t) := by
  set t := u_r - u_t
  have ht0 : 0 ≤ t := sub_nonneg.mpr hut_le
  by_cases htt : t ≤ t_thresh
  · have hlo : b / 9 ≤ u_t := by dsimp only [t] at htt; linarith
    have hhi : u_t ≤ 1 - b / 2 := by dsimp only [t] at ht0; linarith
    have hm := mul_le_mul_of_nonneg_left (hpay ⟨hlo, hhi⟩) hα
    have hid : α_mult * (c_pay * s_pow * (1 + u_t)) = A_coeff * (1 + u_r) - A_coeff * t := by
      rw [hA_eq]; dsimp only [t]; ring
    rw [hid] at hm
    have h3 : 0 ≤ A_coeff * (3 / t_thresh) * t := by positivity
    linarith
  · have htt' : t_thresh < t := lt_of_not_ge htt
    have hur2 : 1 + u_r ≤ 2 := by linarith
    have h3t : (3 : ℝ) ≤ (3 / t_thresh) * t := by
      have hm := mul_le_mul_of_nonneg_left htt'.le (show 0 ≤ 3 / t_thresh by positivity)
      linarith [show (3 / t_thresh) * t_thresh = 3 by field_simp [ht_pos.ne']]
    have hrat : 1 + u_r ≤ (1 + 3 / t_thresh) * t := by linarith
    have hle := mul_le_mul_of_nonneg_left hrat hA
    have hαT : 0 ≤ α_mult * T_a := mul_nonneg hα hT_nn
    linarith

private lemma pay_arith_high {b t_thresh A_coeff α_mult c_pay s_pow u_r u_t T_a : ℝ}
    (hα : 0 ≤ α_mult) (hA : 0 ≤ A_coeff) (ht_pos : 0 < t_thresh)
    (ht_b : t_thresh ≤ b / 72) (hT_nn : 0 ≤ T_a)
    (hA_eq : A_coeff = α_mult * (c_pay * s_pow))
    (hur_lo : 2 + 3 * b / 4 ≤ u_r) (hut_le : u_t ≤ u_r)
    (hpay : 2 ≤ u_t → c_pay * s_pow * (1 + u_t) ≤ T_a) :
    A_coeff * (1 + u_r) ≤
      α_mult * T_a + A_coeff * (1 + 3 / t_thresh) * (u_r - u_t) := by
  set t := u_r - u_t
  have ht0 : 0 ≤ t := sub_nonneg.mpr hut_le
  by_cases hut2 : 2 ≤ u_t
  · have hm := mul_le_mul_of_nonneg_left (hpay hut2) hα
    have hid : α_mult * (c_pay * s_pow * (1 + u_t)) = A_coeff * (1 + u_r) - A_coeff * t := by
      rw [hA_eq]; dsimp only [t]; ring
    rw [hid] at hm
    have h3 : 0 ≤ A_coeff * (3 / t_thresh) * t := by positivity
    linarith
  · have hut_lt : u_t < 2 := lt_of_not_ge hut2
    have htb : 0 ≤ b := by linarith
    have ht_ge : t_thresh ≤ t := by dsimp only [t]; linarith
    have h3t : (3 : ℝ) ≤ (3 / t_thresh) * t := by
      have hm := mul_le_mul_of_nonneg_left ht_ge (show 0 ≤ 3 / t_thresh by positivity)
      linarith [show (3 / t_thresh) * t_thresh = 3 by field_simp [ht_pos.ne']]
    have hrat : 1 + u_r ≤ (1 + 3 / t_thresh) * t := by
      have : 1 + u_r ≤ 3 + t := by dsimp only [t]; linarith
      linarith
    have hle := mul_le_mul_of_nonneg_left hrat hA
    have hαT : 0 ≤ α_mult * T_a := mul_nonneg hα hT_nn
    linarith

private lemma pay_arith_neighbor {b t_thresh A_coeff α_mult c_pay s_pow u_ra u_ta T_sum : ℝ}
    (hα : 0 ≤ α_mult) (hA : 0 ≤ A_coeff) (ht_pos : 0 < t_thresh)
    (ht_b : t_thresh ≤ b) (hT_nn : 0 ≤ T_sum)
    (hA_le : A_coeff ≤ α_mult * (c_pay * s_pow))
    (hura_lo : 1 - b ≤ u_ra) (huta_le : u_ta ≤ u_ra)
    (hpay : 1 - 2 * b ≤ u_ta → c_pay * s_pow ≤ T_sum) :
    A_coeff ≤ α_mult * T_sum + A_coeff * (1 + 3 / t_thresh) * (u_ra - u_ta) := by
  set t := u_ra - u_ta
  have ht0 : 0 ≤ t := sub_nonneg.mpr huta_le
  by_cases htt : t ≤ t_thresh
  · have hlo : 1 - 2 * b ≤ u_ta := by dsimp only [t] at htt; linarith
    have hm := hA_le.trans (mul_le_mul_of_nonneg_left (hpay hlo) hα)
    have hloss_nn : 0 ≤ A_coeff * (1 + 3 / t_thresh) * t := by positivity
    linarith
  · have htt' : t_thresh < t := lt_of_not_ge htt
    have h3t : (3 : ℝ) ≤ (3 / t_thresh) * t := by
      have hm := mul_le_mul_of_nonneg_left htt'.le (show 0 ≤ 3 / t_thresh by positivity)
      linarith [show (3 / t_thresh) * t_thresh = 3 by field_simp [ht_pos.ne']]
    have hrat : (1 : ℝ) ≤ (1 + 3 / t_thresh) * t := by linarith
    have hle : A_coeff * 1 ≤ A_coeff * ((1 + 3 / t_thresh) * t) :=
      mul_le_mul_of_nonneg_left hrat hA
    have hαT : 0 ≤ α_mult * T_sum := mul_nonneg hα hT_nn
    linarith

private lemma pay_arith_occupied {b ρ_vol t_thresh A_coeff α_mult c_pay s₁ s_vol
    u_r u_t w_r w_t T_a : ℝ}
    (hα : 0 ≤ α_mult) (hA : 0 ≤ A_coeff) (ht_pos : 0 < t_thresh)
    (hρ_pos : 0 < ρ_vol) (hs_vol1 : 1 ≤ s_vol)
    (ht_64 : t_thresh ≤ 1 / (64 * ρ_vol)) (hT_nn : 0 ≤ T_a)
    (hA_div : A_coeff * (1 / s_vol) ≤ α_mult * (c_pay / s₁))
    (hur_hi : u_r ≤ b / 4) (hb_pos : 0 < b) (hut_le : u_t ≤ u_r)
    (hw_lo : 1 / 32 ≤ w_r) (hw_diff : w_r - w_t = ρ_vol * (u_r - u_t))
    (hpay : u_t ≤ b / 3 → 1 / 64 ≤ w_t → c_pay / s₁ ≤ T_a) :
    A_coeff * (1 / s_vol) ≤
      α_mult * T_a + A_coeff * (1 + 3 / t_thresh) * (u_r - u_t) := by
  set t := u_r - u_t
  have ht0 : 0 ≤ t := sub_nonneg.mpr hut_le
  by_cases htt : t ≤ t_thresh
  · have hloss_w : ρ_vol * t ≤ 1 / 64 := by
      have hm := mul_le_mul_of_nonneg_left (htt.trans ht_64) hρ_pos.le
      linarith [show ρ_vol * (1 / (64 * ρ_vol)) = 1 / 64 by field_simp [hρ_pos.ne']]
    have hwt_lo : 1 / 64 ≤ w_t := by dsimp only [t] at hloss_w; linarith
    have hut_hi : u_t ≤ b / 3 := by linarith
    have hm := hA_div.trans (mul_le_mul_of_nonneg_left (hpay hut_hi hwt_lo) hα)
    have hloss_nn : 0 ≤ A_coeff * (1 + 3 / t_thresh) * t := by positivity
    linarith
  · have htt' : t_thresh < t := lt_of_not_ge htt
    have h1_div : 1 / s_vol ≤ 1 := div_le_one_of_le₀ hs_vol1 (by linarith)
    have h3t : (3 : ℝ) ≤ (3 / t_thresh) * t := by
      have hm := mul_le_mul_of_nonneg_left htt'.le (show 0 ≤ 3 / t_thresh by positivity)
      linarith [show (3 / t_thresh) * t_thresh = 3 by field_simp [ht_pos.ne']]
    have hrat : 1 / s_vol ≤ (1 + 3 / t_thresh) * t := by linarith
    have hle := mul_le_mul_of_nonneg_left hrat hA
    have hαT : 0 ≤ α_mult * T_a := mul_nonneg hα hT_nn
    linarith

end ScalarPaymentArithmetic

/-! ### Part 3: Cube budgets (Lemma 4.4), spin-label pairs (Section 4.3), and Step 2 (Eq. 6.4) -/

section Step2Gain

variable {d : Dim} {L q : ℕ} [NeZero L]

private lemma payment_eq_of_nsq_one (D : Grid d L q) (J : ℝ)
    (u : Sites d L → Kind) {f : Wave d L} (hnsq : nsq f = 1) :
    D.payment J u f =
      (∑ a ∈ corners d L q, if (u a).mixed then 1 + ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ) else 0) +
      (∑ a ∈ corners d L q, ∑ z ∈ corners d L q,
        if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q then (1 : ℝ) else 0) +
      (((corners d L q).filter fun a => u a = .occupied).card : ℝ) / width d J q ^ d.toNat := by
  have h1 : (∑ ξ, ‖f ξ‖ ^ 2) = 1 := hnsq
  unfold Grid.payment Grid.pay
  dsimp only
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hm : (u a).mixed
      · simp only [hm, ↓reduceIte, mul_add, mul_one, Finset.sum_add_distrib, h1]
      · simp [hm]
    · rw [← Finset.sum_mul, h1, one_mul]
  · rw [← Finset.sum_mul, h1, one_mul]

/-- State bad-cell + kinetic charge `γ(Q) = β(Q) + (𝒦_Q - C₂ s₁^d ‖f‖²)_+` of Section 5. -/
def stateGamma (d : Dim) {L : ℕ} [NeZero L] (R C₂ : ℝ) (q : ℕ)
    (β : Sites d L → ℝ) (f : Wave d L) (a : Sites d L) : ℝ :=
  β a + max 0 (cubeKinetic d R q f a - C₂ * ((q : ℝ) / R) ^ d.toNat * nsq f)

/-- Paired collar charge `g(Q) = min(γ(Q), s₁^d ‖f‖²) + 𝔼_*[min(γ_Q(Γ, P), s₁^d)] ‖f‖²`
of Proposition 5.2 and Section 6. -/
def pairedCharge (d : Dim) {L : ℕ} [NeZero L] {ι_σ : Type} [Fintype ι_σ]
    (W : Window) {R w : ℝ} (K : ι_σ → Cells d L R w) (η C₂ : ℝ) (q : ℕ)
    (π_σ : Law ι_σ) (p_trunc : ι_σ → Pair d L)
    (β : Sites d L → ℝ) (f : Wave d L) (a : Sites d L) : ℝ :=
  let s₁ := (q : ℝ) / R
  min (stateGamma d R C₂ q β f a) (s₁ ^ d.toNat * nsq f) +
    (π_σ.mean fun σ => min ((K σ).charge W η C₂ q (p_trunc σ) a) (s₁ ^ d.toNat)) * nsq f

lemma cells_charge_nonneg {R w : ℝ} (K : Cells d L R w) (W : Window) (η C₂ : ℝ)
    (q : ℕ) (p : Pair d L) (a : Sites d L) :
    0 ≤ K.charge W η C₂ q p a := by
  unfold Cells.charge Cells.badCharge
  refine add_nonneg (Finset.sum_nonneg fun z _ => ?_) (le_max_left 0 _)
  split_ifs
  · have htr : 0 ≤ p.localTrace (K.large z) :=
      Finset.sum_nonneg fun x _ => site_diag_nonneg p x
    linarith
  · exact le_rfl

lemma pairedCharge_nonneg {ι_σ : Type} [Fintype ι_σ]
    (W : Window) {R w : ℝ} (hR : 0 < R) (hq : 0 < q)
    (K : ι_σ → Cells d L R w) (η C₂ : ℝ)
    (π_σ : Law ι_σ) (p_trunc : ι_σ → Pair d L)
    {β : Sites d L → ℝ} (hβ : ∀ a, 0 ≤ β a) (f : Wave d L) (a : Sites d L) :
    0 ≤ pairedCharge d W K η C₂ q π_σ p_trunc β f a := by
  have hs₁ : 0 ≤ ((q : ℝ) / R) ^ d.toNat := by positivity
  have hnsq := nsq_nonneg f
  unfold pairedCharge stateGamma
  refine add_nonneg (le_min (add_nonneg (hβ a) (le_max_left 0 _)) (mul_nonneg hs₁ hnsq)) ?_
  refine mul_nonneg (Finset.sum_nonneg fun σ _ => mul_nonneg (π_σ.nonnegative σ) ?_) hnsq
  exact le_min (cells_charge_nonneg (K σ) W η C₂ q (p_trunc σ) a) hs₁

lemma pairedCharge_le_two_vol {ι_σ : Type} [Fintype ι_σ]
    (W : Window) {R w : ℝ} (K : ι_σ → Cells d L R w) (η C₂ : ℝ)
    (π_σ : Law ι_σ) (p_trunc : ι_σ → Pair d L)
    (β : Sites d L → ℝ) (f : Wave d L) (a : Sites d L) :
    pairedCharge d W K η C₂ q π_σ p_trunc β f a ≤
      2 * ((q : ℝ) / R) ^ d.toNat * nsq f := by
  set s₁ := (q : ℝ) / R
  have hnsq := nsq_nonneg f
  have h1 : min (stateGamma d R C₂ q β f a) (s₁ ^ d.toNat * nsq f) ≤ s₁ ^ d.toNat * nsq f :=
    min_le_right _ _
  have h2 : π_σ.mean (fun σ => min ((K σ).charge W η C₂ q (p_trunc σ) a) (s₁ ^ d.toNat)) ≤
      s₁ ^ d.toNat := by
    calc
      π_σ.mean (fun σ => min ((K σ).charge W η C₂ q (p_trunc σ) a) (s₁ ^ d.toNat))
        ≤ π_σ.mean (fun _ => s₁ ^ d.toNat) :=
          π_σ.mean_le fun _ _ => min_le_right _ _
      _ = s₁ ^ d.toNat := π_σ.mean_const _
  unfold pairedCharge
  nlinarith [mul_le_mul_of_nonneg_right h2 hnsq]

/-- **Torus cube budget (`\eqref{eq:TQ}` and Lemma 4.4)** on `(D, W, R, μ, η, C₂, b)`:
assigns to each one-body `Pair d L` and corner `a ∈ corners d L q` a nonnegative local budget
`T p a` summing to `p.excess W R μ Finset.univ` (up to `ξ_T * V`), controlling `(K σ).charge`,
and satisfying parts (a), (b), (c) of Lemma 4.4. -/
structure CubeBudget {ι_σ : Type} (D : Grid d L q) (W : Window)
    {R w : ℝ} (K : ι_σ → Cells d L R w)
    (μ η C₂ b c_T c_pay c_cell ξ_T : ℝ)
    (T : Pair d L → Sites d L → ℝ) : Prop where
  nonneg : ∀ (p : Pair d L), ∀ a ∈ corners d L q, 0 ≤ T p a
  sum_le_excess : ∀ (p : Pair d L),
    c_T * (∑ a ∈ corners d L q, T p a) -
      ξ_T * vol d R (Finset.univ : Region d L) ≤ p.excess W R μ Finset.univ
  charge_le : ∀ (σ : ι_σ) (p : Pair d L), ∀ a ∈ corners d L q,
    c_cell * (K σ).charge W η C₂ q p a ≤ T p a
  pay_mixed_high : ∀ (p : Pair d L), ∀ a ∈ corners d L q,
    ((b / 9 ≤ cubeOcc p D R a ∧ cubeOcc p D R a ≤ 1 - b / 2) ∨ 2 ≤ cubeOcc p D R a) →
    c_pay * b ^ ((d.toReal - 1) / d.toReal) * (1 + cubeOcc p D R a) *
      ((q : ℝ) / R) ^ (d.toNat - 1) ≤ T p a
  pay_neighbor : ∀ (p : Pair d L), ∀ a ∈ corners d L q, ∀ z ∈ corners d L q,
    torusMaxDist a z ≤ q →
    1 - 2 * b ≤ cubeOcc p D R a → cubeOcc p D R z ≤ b / 3 →
    c_pay * ((q : ℝ) / R) ^ (d.toNat - 1) ≤ T p a + T p z
  pay_occupied : ∀ (p : Pair d L), ∀ a ∈ corners d L q,
    cubeOcc p D R a ≤ b / 3 →
    1 / 64 ≤ weightedTrace p (fun x => D.χ a x ^ 2) →
    c_pay / ((q : ℝ) / R) ≤ T p a

/-- Leaf occupation intervals for a raw spin-label pair `(Γ_σ, P_σ)` commuting with hole
positions on a leaf state (`u_σ = Tr(χ_Q Γ_σ χ_Q) / (ρ_* s₁^d)` lies in the leaf interval
of `u a` in `Grid.fits`). -/
def RawFitsKind (D : Grid d L q) (R b : ℝ) (k : Kind)
    (p_raw : Pair d L) (a : Sites d L) : Prop :=
  let n := weightedTrace p_raw (fun x => D.χ a x ^ 2)
  let r := cubeOcc p_raw D R a
  match k with
  | .unread => True
  | .full => 1 - b ≤ r ∧ r ≤ 2 + b
  | .low => b / 8 ≤ r ∧ r ≤ 1 - 3 * b / 4
  | .high => 2 + 3 * b / 4 ≤ r
  | .occupied => r ≤ b / 4 ∧ 1 / 32 ≤ n
  | .void => r ≤ b / 4 ∧ n ≤ 1 / 16

/-- **Section 4.3 spin-label package** for a normalized leaf state `f`. -/
structure SpinLabelLaw {ι_σ : Type} [Fintype ι_σ]
    (D : Grid d L q) {R w : ℝ} (K : ι_σ → Cells d L R w)
    (J b η C₂ C_β δ_out δ_β : ℝ) (M : ℕ)
    (u : Sites d L → Kind) (f : Wave d L) (β : Sites d L → ℝ)
    (π_σ : Law ι_σ) (p_raw p_trunc : ι_σ → Pair d L) : Prop where
  beta_nonneg : ∀ a, 0 ≤ β a
  raw_fits : ∀ σ, 0 < π_σ.weight σ → ∀ a ∈ corners d L q,
    RawFitsKind D R b (u a) (p_raw σ) a
  mean_occ_le : ∀ a ∈ corners d L q,
    ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ) ≤ π_σ.mean (fun σ => cubeOcc (p_raw σ) D R a)
  trunc_le_raw : ∀ σ, 0 < π_σ.weight σ → ∀ a ∈ corners d L q,
    cubeOcc (p_trunc σ) D R a ≤ cubeOcc (p_raw σ) D R a ∧
    weightedTrace (p_raw σ) (fun x => D.χ a x ^ 2) -
      weightedTrace (p_trunc σ) (fun x => D.χ a x ^ 2) =
      rhoStarConst d * ((q : ℝ) / R) ^ d.toNat *
        (cubeOcc (p_raw σ) D R a - cubeOcc (p_trunc σ) D R a)
  outside_le : ∀ a ∈ active d L q M u,
    cubeKinetic d R q f a ≤ C₂ * ((q : ℝ) / R) ^ d.toNat * nsq f →
    π_σ.mean (fun σ => cubeOcc (p_raw σ) D R a - cubeOcc (p_trunc σ) D R a) ≤ δ_out
  beta_le : ∀ a ∈ collar d L q M u,
    cubeKinetic d R q f a ≤ C₂ * ((q : ℝ) / R) ^ d.toNat * nsq f →
    β a ≤ C_β * π_σ.mean (fun σ => (K σ).badCharge η (p_trunc σ) (enlarged d L q a)) + δ_β

/-- **Step 2 of Section 6 (Equation (6.4), `step2_gain`)**:
For every radius `r` with `10 ≤ r` and `r + 10 ≤ M`, and every normalized leaf state `f`
(`nsq f = 1`, `D.allowed J b M u f`), the bracket
`(1 - δ) 𝔼_I 𝔼_*[excess(Γ_r, P_r)] + c_hot ∑_{Q ∈ 𝒴_r} 𝒦_Q`
dominates
`4 c_* b^((d - 1)/d) s₁^(d - 1) Pay + c_w ∑_{Q ∈ collar(M), dist(Q) ≤ r - 9} g(Q)`
minus an explicit `δ`-multiple of `Pay` and the `o(1) V` torus seam error `ξ_T * V`,
provided `s₁` exceeds the explicit hot-zone threshold. -/
theorem step2_gain {ι_σ : Type} [Fintype ι_σ]
    (D : Grid d L q) (W : Window)
    {R w : ℝ} (K : ι_σ → Cells d L R w)
    {J b μ η C₂ C_β C_hz c_T c_pay c_cell c_hot δ δ_out δ_β ξ_T : ℝ}
    {M r : ℕ}
    (hJ : 0 < J) (hR_eq : R = polaronR d (4 / J))
    (hR1 : 1 ≤ R) (hw1 : 1 ≤ w)
    (hRq : 4 * R ≤ (q : ℝ)) (h21 : 21 * w * R ≤ (q : ℝ))
    (hb_pos : 0 < b) (hb_le1 : b ≤ 1)
    (hC₂ : 1 ≤ C₂) (hC_β : 0 ≤ C_β) (hC_hz : 0 < C_hz)
    (hc_T : 0 < c_T) (hc_pay : 0 < c_pay) (hc_cell : 0 < c_cell) (hc_hot : 0 < c_hot)
    (hδ_nn : 0 ≤ δ) (hδ_half : δ ≤ 1 / 2)
    (hδ_out_nn : 0 ≤ δ_out) (hδ_β_nn : 0 ≤ δ_β) (hξ_nn : 0 ≤ ξ_T)
    (hr10 : 10 ≤ r) (hrM : r + 10 ≤ M)
    {u : Sites d L → Kind} {f : Wave d L}
    (hf : D.allowed J b M u f) (hnsq : nsq f = 1)
    (hcw_hz : cubeWeight D J f (hotZone d L q M R C₂ u f r) ≤
      C_hz * (width d J q ^ d.toNat)⁻¹ *
        ∑ Q ∈ hotCubesAt d L q M R C₂ u f r, cubeKinetic d R q f Q)
    {T : Pair d L → Sites d L → ℝ}
    (hT : CubeBudget D W K μ η C₂ b c_T c_pay c_cell ξ_T T)
    {β : Sites d L → ℝ} {π_σ : Law ι_σ} {p_raw p_trunc : ι_σ → Pair d L}
    (hσ : SpinLabelLaw D K J b η C₂ C_β δ_out δ_β M u f β π_σ p_raw p_trunc)
    {π_I : Law (Region d L)}
    (hI_loc : ∀ I, 0 < π_I.weight I →
      I ⊆ thicken d (2 * (q : ℝ)) (outerRegion d L q u r))
    {p_rep : ι_σ → Region d L → Pair d L}
    (hpres : ∀ σ, 0 < π_σ.weight σ → ∀ I, 0 < π_I.weight I →
      Pair.preserves R
        (scalePair (p_trunc σ) (psiHot q (hotCore d L q M R C₂ u f r))
          (fun x => psiHot_mem_Icc q _ x))
        (p_rep σ I) Iᶜ)
    (hs₁_hot : 16 * ((c_T * c_pay) / (16 * ((3 : ℝ) ^ d.toNat + 1))) *
      ((3 : ℝ) ^ d.toNat + 2) * C_hz ≤ c_hot * width d J q) :
    let s₁ := width d J q
    let c_star := (c_T * c_pay) / (16 * ((3 : ℝ) ^ d.toNat + 1))
    let cw_eff := min ((c_T * c_cell) / (4 * (C_β + 1)))
      ((c_hot * C₂) / (8 * (11 : ℝ) ^ d.toNat))
    let t_thresh := min (b / 72) (1 / (64 * rhoStarConst d * s₁ ^ d.toNat))
    let C_t := 4 * c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) *
      (1 + 3 / t_thresh) * ((3 : ℝ) ^ d.toNat + 2)
    let C_err := C_t * (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) * δ_out +
      cw_eff * ((2 : ℝ) * M + 1) ^ d.toNat * δ_β
    4 * c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) * D.payment J u f +
      cw_eff * ∑ Q ∈ (collar d L q M u).filter (withinDist d L q u (r - 9)),
        pairedCharge d W K η C₂ q π_σ p_trunc β f Q -
      C_err * D.payment J u f -
      ξ_T * vol d R (Finset.univ : Region d L) ≤
    (1 - δ) * π_I.mean (fun I => π_σ.mean (fun σ => (p_rep σ I).excess W R μ Finset.univ)) +
      c_hot * ∑ Q ∈ hotCubesAt d L q M R C₂ u f r, cubeKinetic d R q f Q := by
  intro s₁ c_star cw_eff t_thresh C_t C_err
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hw_pos : 0 < w := lt_of_lt_of_le zero_lt_one hw1
  have hwR_pos : 0 < w * R := mul_pos hw_pos hR_pos
  have hρ := Sec1.rhoStarConst_pos d
  have hs₁_eq : s₁ = (q : ℝ) / R := by dsimp only [s₁, width]; rw [← hR_eq]
  have hs₁_ge4 : 4 ≤ s₁ := by rw [hs₁_eq, le_div_iff₀ hR_pos]; exact hRq
  have hs₁_ge1 : 1 ≤ s₁ := by linarith
  have hs₁_pos : 0 < s₁ := by linarith
  have hc_star_pos : 0 < c_star := by dsimp only [c_star]; positivity
  have hcw_pos : 0 < cw_eff := by
    dsimp only [cw_eff]; exact lt_min (by positivity) (by positivity)
  have ht_pos : 0 < t_thresh := by
    dsimp only [t_thresh]; exact lt_min (by positivity) (by positivity)
  have hb_rpow_pos : 0 < b ^ ((d.toReal - 1) / d.toReal) := Real.rpow_pos_of_pos hb_pos _
  have hb_rpow_le1 : b ^ ((d.toReal - 1) / d.toReal) ≤ 1 := by
    have hexp_nn : 0 ≤ (d.toReal - 1) / d.toReal := by cases d <;> norm_num [Dim.toReal]
    exact Real.rpow_le_one hb_pos.le hb_le1 hexp_nn
  let Q_all := corners d L q
  let Yr := hotCubesAt d L q M R C₂ u f r
  let Yz := hotZone d L q M R C₂ u f r
  -- Single call point for `replacement_fiveCube_invariance`:
  have hinv_all : ∀ {a : Sites d L}, a ∈ Q_all → withinDist d L q u (r - 9) a → a ∉ Yz →
      ∀ {σ : ι_σ}, 0 < π_σ.weight σ → ∀ {I : Region d L}, 0 < π_I.weight I →
      (∀ b ∈ neighborhood d q 1 a,
        weightedTrace (p_rep σ I) (fun x => D.χ b x ^ 2) =
          weightedTrace (p_trunc σ) (fun x => D.χ b x ^ 2) ∧
        cubeOcc (p_rep σ I) D R b = cubeOcc (p_trunc σ) D R b) ∧
      (K σ).charge W η C₂ q (p_rep σ I) a = (K σ).charge W η C₂ q (p_trunc σ) a := by
    intro a ha hwd9 hnot σ hσw I hIw
    have hboth := replacement_fiveCube_invariance D hr10 hRq hwR_pos h21 ha hwd9 hnot
      (hI_loc I hIw) (hpres σ hσw I hIw)
    exact ⟨hboth.1, hboth.2 (K σ) W η⟩
  let E_T : Sites d L → ℝ := fun a =>
    π_I.mean (fun I => π_σ.mean (fun σ => T (p_rep σ I) a))
  have hE_T_nn : ∀ a ∈ Q_all, 0 ≤ E_T a := fun a ha =>
    Finset.sum_nonneg fun I _ => mul_nonneg (π_I.nonnegative I)
      (Finset.sum_nonneg fun σ _ => mul_nonneg (π_σ.nonnegative σ) (hT.nonneg _ a ha))
  -- Step 2.0: Lower-bound `(1 - δ) 𝔼_I 𝔼_*[excess]` by `(c_T / 2) ∑_{a ∈ Q_all} E_T a - ξ_T V`.
  have hexcess_lower :
      (c_T / 2) * (∑ a ∈ Q_all, E_T a) - ξ_T * vol d R (Finset.univ : Region d L) ≤
        (1 - δ) * π_I.mean (fun I => π_σ.mean (fun σ =>
          (p_rep σ I).excess W R μ Finset.univ)) := by
    have hsum_E : π_I.mean (fun I => π_σ.mean (fun σ => ∑ a ∈ Q_all, T (p_rep σ I) a)) =
        ∑ a ∈ Q_all, E_T a := by
      dsimp only [E_T]; simp_rw [Law.mean_sum]
    have hmean_ex : c_T * (∑ a ∈ Q_all, E_T a) -
        ξ_T * vol d R (Finset.univ : Region d L) ≤
        π_I.mean (fun I => π_σ.mean (fun σ => (p_rep σ I).excess W R μ Finset.univ)) := by
      have h1 : ∀ I, 0 < π_I.weight I →
          c_T * π_σ.mean (fun σ => ∑ a ∈ Q_all, T (p_rep σ I) a) -
            ξ_T * vol d R (Finset.univ : Region d L) ≤
          π_σ.mean (fun σ => (p_rep σ I).excess W R μ Finset.univ) := by
        intro I _
        have h2 := π_σ.mean_le (g := fun σ => (p_rep σ I).excess W R μ Finset.univ)
          fun σ _ => hT.sum_le_excess (p_rep σ I)
        have hrew : π_σ.mean (fun σ => c_T * (∑ a ∈ Q_all, T (p_rep σ I) a) -
            ξ_T * vol d R (Finset.univ : Region d L)) =
            c_T * π_σ.mean (fun σ => ∑ a ∈ Q_all, T (p_rep σ I) a) -
              ξ_T * vol d R (Finset.univ : Region d L) := by
          simp only [sub_eq_add_neg, Law.mean_add, Law.mean_scale, Law.mean_const]
        rwa [hrew] at h2
      have h3 := π_I.mean_le h1
      have hrew2 : π_I.mean (fun I => c_T * π_σ.mean (fun σ => ∑ a ∈ Q_all, T (p_rep σ I) a) -
          ξ_T * vol d R (Finset.univ : Region d L)) =
          c_T * (∑ a ∈ Q_all, E_T a) - ξ_T * vol d R (Finset.univ : Region d L) := by
        simp only [sub_eq_add_neg, Law.mean_add, Law.mean_scale, Law.mean_const, hsum_E]
      rwa [hrew2] at h3
    have hsum_nn : 0 ≤ ∑ a ∈ Q_all, E_T a := Finset.sum_nonneg hE_T_nn
    have hvol_nn : 0 ≤ ξ_T * vol d R (Finset.univ : Region d L) := by unfold vol; positivity
    have h1d : 1 / 2 ≤ 1 - δ := by linarith only [hδ_half]
    have h1d_le1 : 1 - δ ≤ 1 := by linarith only [hδ_nn]
    have h1 : (c_T / 2) * (∑ a ∈ Q_all, E_T a) ≤ (1 - δ) * (c_T * ∑ a ∈ Q_all, E_T a) := by
      have hc2 : c_T / 2 ≤ (1 - δ) * c_T := by nlinarith only [hc_T, h1d]
      calc (c_T / 2) * (∑ a ∈ Q_all, E_T a) ≤ ((1 - δ) * c_T) * (∑ a ∈ Q_all, E_T a) :=
            mul_le_mul_of_nonneg_right hc2 hsum_nn
        _ = (1 - δ) * (c_T * ∑ a ∈ Q_all, E_T a) := by ring
    have h2 : (1 - δ) * (ξ_T * vol d R (Finset.univ : Region d L)) ≤
        ξ_T * vol d R (Finset.univ : Region d L) :=
      mul_le_of_le_one_left hvol_nn h1d_le1
    have hm := mul_le_mul_of_nonneg_left hmean_ex (by linarith only [h1d] : 0 ≤ 1 - δ)
    linarith only [h1, h2, hm]
  have hkin_of_not_hz : ∀ {a : Sites d L}, a ∈ Q_all →
      withinDist d L q u (r - 8) a → a ∉ Yz →
      cubeKinetic d R q f a ≤ C₂ * ((q : ℝ) / R) ^ d.toNat * nsq f := by
    intro a hac hwd8 hnot
    by_contra hgt
    have hge : C₂ * ((q : ℝ) / R) ^ d.toNat * nsq f ≤ cubeKinetic d R q f a :=
      le_of_lt (lt_of_not_ge hgt)
    have haM : withinDist d L q u M a := withinDist_mono (by omega : r - 8 ≤ M) hwd8
    have haY : a ∈ hotCubes d L q M R C₂ u f := Finset.mem_filter.mpr ⟨hac, haM, hge⟩
    have haYr : a ∈ Yr := Finset.mem_filter.mpr ⟨haY, hwd8⟩
    exact hnot (Finset.mem_biUnion.mpr ⟨a, haYr, mem_neighborhood_self q 5 a⟩)
  let t_mean : Sites d L → ℝ := fun a =>
    π_σ.mean (fun σ => cubeOcc (p_raw σ) D R a - cubeOcc (p_trunc σ) D R a)
  have ht_mean_nn : ∀ a ∈ Q_all, 0 ≤ t_mean a := fun a ha =>
    Finset.sum_nonneg fun σ _ => by
      rcases (π_σ.nonnegative σ).eq_or_lt with h0 | hp
      · rw [← h0, zero_mul]
      · exact mul_nonneg hp.le (sub_nonneg.mpr (hσ.trunc_le_raw σ hp a ha).1)
  let A_coeff : ℝ := 4 * c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1)
  have hA_nn : 0 ≤ A_coeff := by dsimp only [A_coeff]; positivity
  let α_mult : ℝ := c_T / (4 * ((3 : ℝ) ^ d.toNat + 1))
  have hα_pos : 0 < α_mult := by dsimp only [α_mult]; positivity
  have hA_eq : A_coeff =
      α_mult * (c_pay * (b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1))) := by
    have h3ne : ((3 : ℝ) ^ d.toNat + 1) ≠ 0 := by positivity
    dsimp only [A_coeff, α_mult, c_star]
    field_simp [h3ne]
    ring
  let K_loss : ℝ := A_coeff * (1 + 3 / t_thresh)
  have hK_loss_nn : 0 ≤ K_loss := by dsimp only [K_loss]; positivity
  -- Pointwise bounds outside `Yz` using the scalar arithmetic helpers:
  have hmixed_out : ∀ a ∈ Q_all, (u a).mixed → a ∉ Yz →
      A_coeff * (1 + ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ)) ≤
        α_mult * E_T a + K_loss * t_mean a ∧ a ∈ active d L q M u := by
    intro a ha hmix hnot
    have hnot_rich : ¬ (u a).rich := by rcases hmix with h | h <;> simp [h, Kind.rich]
    have hnv : u a ≠ .void := by rcases hmix with h | h <;> simp [h]
    have hwd0 : withinDist d L q u 0 a := (withinDist_zero_iff ha).mpr hnot_rich
    have ha_act : a ∈ active d L q M u :=
      (mem_active_iff (M := M)).mpr ⟨ha, hnv, withinDist_mono (Nat.zero_le M) hwd0⟩
    refine ⟨?_, ha_act⟩
    have hwd9 : withinDist d L q u (r - 9) a := withinDist_mono (Nat.zero_le _) hwd0
    have hocc_le := hσ.mean_occ_le a ha
    have h1 : A_coeff * (1 + ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ)) ≤
        π_σ.mean (fun σ => A_coeff * (1 + cubeOcc (p_raw σ) D R a)) := by
      have hrw : π_σ.mean (fun σ => A_coeff * (1 + cubeOcc (p_raw σ) D R a)) =
          A_coeff * (1 + π_σ.mean (fun σ => cubeOcc (p_raw σ) D R a)) := by
        simp only [Law.mean_scale, Law.mean_add, Law.mean_const]
      rw [hrw]
      exact mul_le_mul_of_nonneg_left (by linarith only [hocc_le]) hA_nn
    refine h1.trans ?_
    have hper_I : ∀ I, 0 < π_I.weight I →
        π_σ.mean (fun σ => A_coeff * (1 + cubeOcc (p_raw σ) D R a)) ≤
          π_σ.mean (fun σ => α_mult * T (p_rep σ I) a +
            K_loss * (cubeOcc (p_raw σ) D R a - cubeOcc (p_trunc σ) D R a)) := by
      intro I hI
      refine π_σ.mean_le fun σ hσw => ?_
      have hu_eq : cubeOcc (p_rep σ I) D R a = cubeOcc (p_trunc σ) D R a :=
        ((hinv_all ha hwd9 hnot hσw hI).1 a (mem_neighborhood_self q 1 a)).2
      have hfits := hσ.raw_fits σ hσw a ha
      have htr_le := (hσ.trunc_le_raw σ hσw a ha).1
      have hT_nn := hT.nonneg (p_rep σ I) a ha
      have ht_b72 : t_thresh ≤ b / 72 := min_le_left _ _
      rcases hmix with hlow | hhigh
      · rw [hlow] at hfits
        exact pay_arith_low hα_pos.le hA_nn ht_pos ht_b72 hT_nn hA_eq
          hfits.1 hfits.2 htr_le fun hcond => by
            have hp := hT.pay_mixed_high (p_rep σ I) a ha (Or.inl (by rwa [hu_eq]))
            rw [hu_eq, ← hs₁_eq] at hp
            linarith [show c_pay * b ^ ((d.toReal - 1) / d.toReal) *
                (1 + cubeOcc (p_trunc σ) D R a) * s₁ ^ (d.toNat - 1) =
              c_pay * (b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1)) *
                (1 + cubeOcc (p_trunc σ) D R a) by ring]
      · rw [hhigh] at hfits
        exact pay_arith_high hα_pos.le hA_nn ht_pos ht_b72 hT_nn hA_eq
          hfits htr_le fun hcond => by
            have hp := hT.pay_mixed_high (p_rep σ I) a ha (Or.inr (by rwa [hu_eq]))
            rw [hu_eq, ← hs₁_eq] at hp
            linarith [show c_pay * b ^ ((d.toReal - 1) / d.toReal) *
                (1 + cubeOcc (p_trunc σ) D R a) * s₁ ^ (d.toNat - 1) =
              c_pay * (b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1)) *
                (1 + cubeOcc (p_trunc σ) D R a) by ring]
    have hmean_I := π_I.mean_le hper_I
    rw [π_I.mean_const] at hmean_I
    refine hmean_I.trans (le_of_eq ?_)
    simp only [Law.mean_add, Law.mean_scale, Law.mean_const, E_T, t_mean]
  have hpair_out : ∀ a ∈ Q_all, ∀ z ∈ Q_all,
      (u a).rich → (u z).sparse → torusMaxDist a z ≤ q → a ∉ Yz →
      A_coeff ≤ α_mult * (E_T a + E_T z) + K_loss * t_mean a ∧
      a ∈ active d L q M u := by
    intro a ha z hz harich hzsp hdist hnot
    have hnot_z_rich : ¬ (u z).rich := by rcases hzsp with h | h <;> simp [h, Kind.rich]
    have hwd1 : withinDist d L q u 1 a := ⟨z, hz, hnot_z_rich, by simpa using hdist⟩
    have haM : withinDist d L q u M a := withinDist_mono (by omega : 1 ≤ M) hwd1
    have hua_full : u a = .full := full_of_withinDist D hf ha haM harich
    have ha_act : a ∈ active d L q M u :=
      (mem_active_iff (M := M)).mpr ⟨ha, by simp [hua_full], haM⟩
    refine ⟨?_, ha_act⟩
    have hwd9 : withinDist d L q u (r - 9) a := withinDist_mono (by omega : 1 ≤ r - 9) hwd1
    have hz_nb : z ∈ neighborhood d q 1 a :=
      (mem_neighborhood_iff D.positive D.divides ha hz).mpr
        (by rwa [Whitney.torusMaxDist_comm, one_mul])
    have hA_le_s : A_coeff ≤ α_mult * (c_pay * s₁ ^ (d.toNat - 1)) := by
      rw [hA_eq]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc_pay.le) hα_pos.le
      exact mul_le_of_le_one_left (by positivity) hb_rpow_le1
    have hper_I : ∀ I, 0 < π_I.weight I →
        A_coeff ≤ π_σ.mean (fun σ => α_mult * (T (p_rep σ I) a + T (p_rep σ I) z) +
          K_loss * (cubeOcc (p_raw σ) D R a - cubeOcc (p_trunc σ) D R a)) := by
      intro I hI
      rw [← π_σ.mean_const A_coeff]
      refine π_σ.mean_le fun σ hσw => ?_
      have hinv := (hinv_all ha hwd9 hnot hσw hI).1
      have hua_eq : cubeOcc (p_rep σ I) D R a = cubeOcc (p_trunc σ) D R a :=
        (hinv a (mem_neighborhood_self q 1 a)).2
      have huz_eq : cubeOcc (p_rep σ I) D R z = cubeOcc (p_trunc σ) D R z :=
        (hinv z hz_nb).2
      have hfits_a := hσ.raw_fits σ hσw a ha
      rw [hua_full] at hfits_a
      have hfits_z := hσ.raw_fits σ hσw z hz
      have huz_raw : cubeOcc (p_raw σ) D R z ≤ b / 4 := by
        rcases hzsp with h | h <;> (rw [h] at hfits_z; exact hfits_z.1)
      have huz_trunc : cubeOcc (p_rep σ I) D R z ≤ b / 3 := by
        rw [huz_eq]
        exact (hσ.trunc_le_raw σ hσw z hz).1.trans (huz_raw.trans (by linarith only [hb_pos]))
      have ht_b : t_thresh ≤ b := (min_le_left _ _).trans (by linarith only [hb_pos])
      exact pay_arith_neighbor hα_pos.le hA_nn ht_pos ht_b
        (add_nonneg (hT.nonneg (p_rep σ I) a ha) (hT.nonneg (p_rep σ I) z hz))
        hA_le_s hfits_a.1 (hσ.trunc_le_raw σ hσw a ha).1 fun hlo => by
          have hp := hT.pay_neighbor (p_rep σ I) a ha z hz hdist (by rwa [hua_eq]) huz_trunc
          rwa [← hs₁_eq] at hp
    have hmean_I := π_I.mean_le hper_I
    rw [π_I.mean_const] at hmean_I
    refine hmean_I.trans (le_of_eq ?_)
    simp only [Law.mean_add, Law.mean_scale, Law.mean_const, E_T, t_mean, mul_add]
  have hocc_out : ∀ a ∈ Q_all, u a = .occupied → a ∉ Yz →
      A_coeff * (1 / s₁ ^ d.toNat) ≤ α_mult * E_T a + K_loss * t_mean a ∧
      a ∈ active d L q M u := by
    intro a ha hocc hnot
    have hnot_rich : ¬ (u a).rich := by simp [hocc, Kind.rich]
    have hwd0 : withinDist d L q u 0 a := (withinDist_zero_iff ha).mpr hnot_rich
    have ha_act : a ∈ active d L q M u :=
      (mem_active_iff (M := M)).mpr ⟨ha, by simp [hocc], withinDist_mono (Nat.zero_le M) hwd0⟩
    refine ⟨?_, ha_act⟩
    have hwd9 : withinDist d L q u (r - 9) a := withinDist_mono (Nat.zero_le _) hwd0
    have hs_pow : s₁ ^ d.toNat = s₁ * s₁ ^ (d.toNat - 1) := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by cases d <;> decide)]
    have hA_div : A_coeff * (1 / s₁ ^ d.toNat) ≤ α_mult * (c_pay / s₁) := by
      rw [hA_eq, hs_pow]
      have hs₁_p_ne : s₁ ^ (d.toNat - 1) ≠ 0 := by positivity
      have heq : α_mult * (c_pay * (b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1))) *
          (1 / (s₁ * s₁ ^ (d.toNat - 1))) =
          b ^ ((d.toReal - 1) / d.toReal) * (α_mult * (c_pay / s₁)) := by
        field_simp [hs₁_pos.ne', hs₁_p_ne]
      rw [heq]
      exact mul_le_of_le_one_left (by positivity) hb_rpow_le1
    have hper_I : ∀ I, 0 < π_I.weight I →
        A_coeff * (1 / s₁ ^ d.toNat) ≤ π_σ.mean (fun σ => α_mult * T (p_rep σ I) a +
          K_loss * (cubeOcc (p_raw σ) D R a - cubeOcc (p_trunc σ) D R a)) := by
      intro I hI
      rw [← π_σ.mean_const (A_coeff * (1 / s₁ ^ d.toNat))]
      refine π_σ.mean_le fun σ hσw => ?_
      have hinv := (hinv_all ha hwd9 hnot hσw hI).1 a (mem_neighborhood_self q 1 a)
      have hfits := hσ.raw_fits σ hσw a ha
      rw [hocc] at hfits
      obtain ⟨htr_le, hwtr_diff⟩ := hσ.trunc_le_raw σ hσw a ha
      rw [← hs₁_eq] at hwtr_diff
      have ht_64 : t_thresh ≤ 1 / (64 * (rhoStarConst d * s₁ ^ d.toNat)) := by
        dsimp only [t_thresh]
        rw [← mul_assoc]
        exact min_le_right _ _
      exact pay_arith_occupied hα_pos.le hA_nn ht_pos (by positivity) (one_le_pow₀ hs₁_ge1)
        ht_64 (hT.nonneg (p_rep σ I) a ha) hA_div hfits.1 hb_pos htr_le hfits.2 hwtr_diff
        fun hut_hi hwt_lo => by
          have hp := hT.pay_occupied (p_rep σ I) a ha (by rwa [hinv.2]) (by rwa [hinv.1])
          rwa [← hs₁_eq] at hp
    have hmean_I := π_I.mean_le hper_I
    rw [π_I.mean_const] at hmean_I
    refine hmean_I.trans (le_of_eq ?_)
    simp only [Law.mean_add, Law.mean_scale, Law.mean_const, E_T, t_mean]
  -- Step 2.2: Assemble the three parts of `A_coeff * D.payment J u f`.
  let T_near := (active d L q M u).filter fun a => withinDist d L q u 1 a ∧ a ∉ Yz
  have hTn_sub_Q : T_near ⊆ Q_all :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have ht_on_Tnear : ∀ a ∈ T_near, t_mean a ≤ δ_out := by
    intro a haT
    obtain ⟨ha_act, hwd1, hnot_hz⟩ := Finset.mem_filter.mp haT
    have hac : a ∈ Q_all := (Finset.mem_filter.mp ha_act).1
    have hwd8 : withinDist d L q u (r - 8) a := withinDist_mono (by omega : 1 ≤ r - 8) hwd1
    exact hσ.outside_le a ha_act (hkin_of_not_hz hac hwd8 hnot_hz)
  have hsum_Tnear : ∑ a ∈ T_near, t_mean a ≤
      δ_out * (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) * D.payment J u f := by
    have hcard_le : (T_near.card : ℝ) ≤ cubeWeight D J f (active d L q M u) := by
      have hsub : T_near ⊆ active d L q M u := Finset.filter_subset _ _
      calc
        (T_near.card : ℝ) ≤ ((active d L q M u).card : ℝ) * 1 := by
          rw [mul_one]; exact_mod_cast Finset.card_le_card hsub
        _ = ∑ _a ∈ active d L q M u, nsq f := by
          rw [hnsq, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ cubeWeight D J f (active d L q M u) := by
          unfold cubeWeight
          refine Finset.sum_le_sum fun a _ => le_add_of_nonneg_right ?_
          exact Finset.sum_nonneg fun ξ _ => mul_nonneg (sq_nonneg _) (D.occ_nonneg hJ a _)
    calc
      ∑ a ∈ T_near, t_mean a
        ≤ ∑ _a ∈ T_near, δ_out := Finset.sum_le_sum ht_on_Tnear
      _ = (T_near.card : ℝ) * δ_out := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ cubeWeight D J f (active d L q M u) * δ_out :=
          mul_le_mul_of_nonneg_right hcard_le hδ_out_nn
      _ ≤ ((4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) * D.payment J u f) * δ_out :=
          mul_le_mul_of_nonneg_right (active_cubeWeight_le D hJ hb_le1 hf) hδ_out_nn
      _ = δ_out * (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) * D.payment J u f := by
          ring
  have hYz_sub_Q : Yz ⊆ Q_all := by
    intro a ha
    obtain ⟨Q, hQ, haQ⟩ := Finset.mem_biUnion.mp ha
    exact neighborhood_subset_corners D.divides
      (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1 haQ
  have hpart1 :
      A_coeff * (∑ a ∈ Q_all, if (u a).mixed then
          1 + ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ) else 0) ≤
        α_mult * (∑ a ∈ Q_all, if (u a).mixed then E_T a else 0) +
        K_loss * (∑ a ∈ T_near, t_mean a) +
        A_coeff * cubeWeight D J f Yz := by
    rw [Finset.mul_sum, Finset.mul_sum]
    have hsplit_a : ∀ a ∈ Q_all,
        A_coeff * (if (u a).mixed then 1 + ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ) else 0) ≤
          (if (u a).mixed then α_mult * E_T a else 0) +
          (if a ∈ T_near then K_loss * t_mean a else 0) +
          (if a ∈ Yz then A_coeff * (nsq f + ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ)) else 0) := by
      intro a ha
      have hcw_term_nn : 0 ≤ if a ∈ Yz then
          A_coeff * (nsq f + ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ)) else 0 := by
        split_ifs
        · refine mul_nonneg hA_nn (add_nonneg (nsq_nonneg f) ?_)
          exact Finset.sum_nonneg fun ξ _ => mul_nonneg (sq_nonneg _) (D.occ_nonneg hJ a _)
        · exact le_rfl
      have ht_term_nn : 0 ≤ if a ∈ T_near then K_loss * t_mean a else 0 := by
        split_ifs
        · exact mul_nonneg hK_loss_nn (ht_mean_nn a ha)
        · exact le_rfl
      by_cases hmix : (u a).mixed
      · rw [ite_eq_left hmix, ite_eq_left hmix]
        by_cases haYz : a ∈ Yz
        · rw [ite_eq_left haYz, hnsq]
          have hE_nn := mul_nonneg hα_pos.le (hE_T_nn a ha)
          linarith only [hE_nn, ht_term_nn]
        · obtain ⟨hbnd, ha_act⟩ := hmixed_out a ha hmix haYz
          have hnot_rich : ¬ (u a).rich := by rcases hmix with h | h <;> simp [h, Kind.rich]
          have haTn : a ∈ T_near := Finset.mem_filter.mpr
            ⟨ha_act, withinDist_mono (Nat.zero_le 1) ((withinDist_zero_iff ha).mpr hnot_rich), haYz⟩
          rw [ite_eq_left haTn]
          linarith only [hbnd, hcw_term_nn]
      · rw [ite_eq_right hmix, ite_eq_right hmix, mul_zero]
        linarith only [ht_term_nn, hcw_term_nn]
    refine (Finset.sum_le_sum hsplit_a).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine add_le_add (add_le_add (le_of_eq ?_) (le_of_eq ?_)) (le_of_eq ?_)
    · refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hTn_sub_Q, ← Finset.mul_sum]
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hYz_sub_Q, ← Finset.mul_sum]
      rfl
  have hpart2 :
      A_coeff * (∑ a ∈ Q_all, ∑ z ∈ Q_all,
        if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q then (1 : ℝ) else 0) ≤
        (3 : ℝ) ^ d.toNat * α_mult *
          (∑ a ∈ Q_all, if (u a).rich ∨ (u a).sparse then E_T a else 0) +
        (3 : ℝ) ^ d.toNat * K_loss * (∑ a ∈ T_near, t_mean a) +
        (3 : ℝ) ^ d.toNat * A_coeff * cubeWeight D J f Yz := by
    have hnb_card : ∀ a ∈ Q_all,
        ((Q_all.filter fun z => torusMaxDist a z ≤ q).card : ℝ) ≤ (3 : ℝ) ^ d.toNat := by
      intro a ha
      have hsub : (Q_all.filter fun z => torusMaxDist a z ≤ q) ⊆ neighborhood d q 1 a := by
        intro z hz
        obtain ⟨hzc, hdist⟩ := Finset.mem_filter.mp hz
        exact (mem_neighborhood_iff D.positive D.divides ha hzc).mpr
          (by rwa [Whitney.torusMaxDist_comm, one_mul])
      have hnat := (Finset.card_le_card hsub).trans
        (neighborhood_card (d := d) (L := L) (q := q) (r := 1) a)
      exact_mod_cast hnat
    rw [Finset.mul_sum]
    have hper_pair : ∀ a ∈ Q_all,
        A_coeff * (∑ z ∈ Q_all,
          if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q then (1 : ℝ) else 0) ≤
        (∑ z ∈ Q_all, if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q then
          α_mult * (E_T a + E_T z) else 0) +
        (if a ∈ T_near then (3 : ℝ) ^ d.toNat * K_loss * t_mean a else 0) +
        (if a ∈ Yz then (3 : ℝ) ^ d.toNat * A_coeff *
          (nsq f + ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ)) else 0) := by
      intro a ha
      rw [Finset.mul_sum]
      let Z_a := Q_all.filter fun z => (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q
      have hZa_card : (Z_a.card : ℝ) ≤ (3 : ℝ) ^ d.toNat := by
        refine le_trans ?_ (hnb_card a ha)
        exact_mod_cast Finset.card_le_card fun z hz => by
          obtain ⟨hzc, _, _, hd⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hzc, hd⟩
      have hcw_nn : 0 ≤ if a ∈ Yz then (3 : ℝ) ^ d.toNat * A_coeff *
          (nsq f + ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ)) else 0 := by
        split_ifs
        · refine mul_nonneg (by positivity) (add_nonneg (nsq_nonneg f) ?_)
          exact Finset.sum_nonneg fun ξ _ => mul_nonneg (sq_nonneg _) (D.occ_nonneg hJ a _)
        · exact le_rfl
      have ht_nn : 0 ≤ if a ∈ T_near then (3 : ℝ) ^ d.toNat * K_loss * t_mean a else 0 := by
        split_ifs
        · exact mul_nonneg (by positivity) (ht_mean_nn a ha)
        · exact le_rfl
      have hsum_T_nn : 0 ≤ ∑ z ∈ Q_all,
          if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q then
            α_mult * (E_T a + E_T z) else 0 := by
        refine Finset.sum_nonneg fun z hz => ?_
        split_ifs
        · exact mul_nonneg hα_pos.le (add_nonneg (hE_T_nn a ha) (hE_T_nn z hz))
        · exact le_rfl
      by_cases haYz : a ∈ Yz
      · rw [ite_eq_left haYz, hnsq]
        have hlhs : (∑ z ∈ Q_all, A_coeff *
            if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q then (1 : ℝ) else 0) =
            (Z_a.card : ℝ) * A_coeff := by
          simp only [Z_a, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
            Finset.sum_const, nsmul_eq_mul]
        rw [hlhs]
        have h1 : (Z_a.card : ℝ) * A_coeff ≤ (3 : ℝ) ^ d.toNat * A_coeff :=
          mul_le_mul_of_nonneg_right hZa_card hA_nn
        have hocc_nn : 0 ≤ ((3 : ℝ) ^ d.toNat * A_coeff) * ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ) :=
          mul_nonneg (by positivity)
            (Finset.sum_nonneg fun ξ _ => mul_nonneg (sq_nonneg _) (D.occ_nonneg hJ a _))
        have hid : (3 : ℝ) ^ d.toNat * A_coeff * (1 + ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ)) =
            (3 : ℝ) ^ d.toNat * A_coeff +
              ((3 : ℝ) ^ d.toNat * A_coeff) * ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ) := by ring
        rw [hid]
        linarith only [h1, hocc_nn, hsum_T_nn, ht_nn]
      · by_cases hZa_ne : Z_a.Nonempty
        · obtain ⟨z₀, hz₀⟩ := hZa_ne
          obtain ⟨hz₀c, harich, hz₀sp, hd₀⟩ := Finset.mem_filter.mp hz₀
          obtain ⟨_, ha_act⟩ := hpair_out a ha z₀ hz₀c harich hz₀sp hd₀ haYz
          have hnot_z_rich : ¬ (u z₀).rich := by rcases hz₀sp with h | h <;> simp [h, Kind.rich]
          have haTn : a ∈ T_near := Finset.mem_filter.mpr
            ⟨ha_act, ⟨z₀, hz₀c, hnot_z_rich, by simpa using hd₀⟩, haYz⟩
          rw [ite_eq_left haTn]
          have heach_z : ∀ z ∈ Q_all,
              A_coeff * (if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q then (1 : ℝ) else 0) ≤
              (if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q then
                α_mult * (E_T a + E_T z) else 0) +
              (if z ∈ Z_a then K_loss * t_mean a else 0) := by
            intro z hz
            by_cases hcond : (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q
            · have hzZa : z ∈ Z_a := Finset.mem_filter.mpr ⟨hz, hcond⟩
              rw [ite_eq_left hcond, ite_eq_left hcond, ite_eq_left hzZa, mul_one]
              exact (hpair_out a ha z hz hcond.1 hcond.2.1 hcond.2.2 haYz).1
            · have hzZa : z ∉ Z_a := fun h => hcond (Finset.mem_filter.mp h).2
              rw [ite_eq_right hcond, ite_eq_right hcond, ite_eq_right hzZa, mul_zero, add_zero]
          have hZa_sub_Q : Z_a ⊆ Q_all := Finset.filter_subset _ _
          have hZ_sum : (∑ z ∈ Q_all, if z ∈ Z_a then K_loss * t_mean a else 0) =
              (Z_a.card : ℝ) * (K_loss * t_mean a) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr hZa_sub_Q, Finset.sum_const, nsmul_eq_mul]
          have hsum_z := Finset.sum_le_sum heach_z
          rw [Finset.sum_add_distrib, hZ_sum] at hsum_z
          have hKt : (Z_a.card : ℝ) * (K_loss * t_mean a) ≤
              (3 : ℝ) ^ d.toNat * K_loss * t_mean a := by
            have hm := mul_le_mul_of_nonneg_right hZa_card
              (mul_nonneg hK_loss_nn (ht_mean_nn a ha))
            linarith only [hm]
          linarith only [hsum_z, hKt, hcw_nn]
        · have hZa_empty : Z_a = ∅ := Finset.not_nonempty_iff_eq_empty.mp hZa_ne
          have hlhs0 : (∑ z ∈ Q_all, A_coeff *
              if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q then (1 : ℝ) else 0) = 0 := by
            simp only [Z_a, mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at hZa_empty ⊢
            rw [hZa_empty, Finset.sum_empty]
          rw [hlhs0]
          linarith only [hsum_T_nn, ht_nn, hcw_nn]
    refine (Finset.sum_le_sum hper_pair).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine add_le_add (add_le_add ?_ (le_of_eq ?_)) (le_of_eq ?_)
    · have hsplit2 : (∑ a ∈ Q_all, ∑ z ∈ Q_all,
          if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q then
            α_mult * (E_T a + E_T z) else 0) =
          (∑ a ∈ Q_all, ∑ z ∈ Q_all,
            if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q then α_mult * E_T a else 0) +
          (∑ z ∈ Q_all, ∑ a ∈ Q_all,
            if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q then α_mult * E_T z else 0) := by
        have hinner : (∑ a ∈ Q_all, ∑ z ∈ Q_all,
            if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q then
              α_mult * (E_T a + E_T z) else 0) =
            (∑ a ∈ Q_all, ∑ z ∈ Q_all,
              if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q then α_mult * E_T a else 0) +
            (∑ a ∈ Q_all, ∑ z ∈ Q_all,
              if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q then α_mult * E_T z else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases h : (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q
          · simp only [h, and_self, ↓reduceIte]; ring
          · simp [h]
        rw [hinner, Finset.sum_comm (s := Q_all) (t := Q_all)
          (f := fun a z => if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q then
            α_mult * E_T z else 0)]
      rw [hsplit2]
      have hleft : (∑ a ∈ Q_all, ∑ z ∈ Q_all,
          if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q then α_mult * E_T a else 0) ≤
          (3 : ℝ) ^ d.toNat * α_mult * ∑ a ∈ Q_all, if (u a).rich then E_T a else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a ha => ?_
        by_cases har : (u a).rich
        · rw [ite_eq_left har]
          have h1 : (∑ z ∈ Q_all, if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q then
              α_mult * E_T a else 0) ≤
              ∑ z ∈ Q_all.filter (fun z => torusMaxDist a z ≤ q), α_mult * E_T a := by
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
                (Finset.mem_filter.mp hz).2.2.2⟩)
              (fun _ _ _ => mul_nonneg hα_pos.le (hE_T_nn a ha))
          rw [Finset.sum_const, nsmul_eq_mul] at h1
          have hm := mul_le_mul_of_nonneg_right (hnb_card a ha)
            (mul_nonneg hα_pos.le (hE_T_nn a ha))
          linarith only [h1, hm]
        · simp [har]
      have hright : (∑ z ∈ Q_all, ∑ a ∈ Q_all,
          if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q then α_mult * E_T z else 0) ≤
          (3 : ℝ) ^ d.toNat * α_mult * ∑ z ∈ Q_all, if (u z).sparse then E_T z else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun z hz => ?_
        by_cases hzs : (u z).sparse
        · rw [ite_eq_left hzs]
          have h1 : (∑ a ∈ Q_all, if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q then
              α_mult * E_T z else 0) ≤
              ∑ a ∈ Q_all.filter (fun a => torusMaxDist z a ≤ q), α_mult * E_T z := by
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,
                by rw [Whitney.torusMaxDist_comm]; exact (Finset.mem_filter.mp ha).2.2.2⟩)
              (fun _ _ _ => mul_nonneg hα_pos.le (hE_T_nn z hz))
          rw [Finset.sum_const, nsmul_eq_mul] at h1
          have hm := mul_le_mul_of_nonneg_right (hnb_card z hz)
            (mul_nonneg hα_pos.le (hE_T_nn z hz))
          linarith only [h1, hm]
        · simp [hzs]
      have hdisj_rs : (∑ a ∈ Q_all, if (u a).rich then E_T a else 0) +
          (∑ a ∈ Q_all, if (u a).sparse then E_T a else 0) =
          ∑ a ∈ Q_all, if (u a).rich ∨ (u a).sparse then E_T a else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hnot_both : ¬ ((u a).rich ∧ (u a).sparse) := by
          rintro ⟨h1 | h1, h2 | h2⟩ <;> simp [h1] at h2
        by_cases hr : (u a).rich <;> by_cases hs : (u a).sparse
        · exact (hnot_both ⟨hr, hs⟩).elim
        · simp [hr, hs]
        · simp [hr, hs]
        · simp [hr, hs]
      have hcomb : (3 : ℝ) ^ d.toNat * α_mult *
          (∑ a ∈ Q_all, if (u a).rich then E_T a else 0) +
          (3 : ℝ) ^ d.toNat * α_mult *
          (∑ a ∈ Q_all, if (u a).sparse then E_T a else 0) =
          (3 : ℝ) ^ d.toNat * α_mult *
          ∑ a ∈ Q_all, if (u a).rich ∨ (u a).sparse then E_T a else 0 := by
        rw [← hdisj_rs]; ring
      linarith only [hleft, hright, hcomb]
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hTn_sub_Q, ← Finset.mul_sum]
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hYz_sub_Q, ← Finset.mul_sum]
      rfl
  have hpart3 :
      A_coeff * (((Q_all.filter fun a => u a = .occupied).card : ℝ) / s₁ ^ d.toNat) ≤
        α_mult * (∑ a ∈ Q_all, if u a = .occupied then E_T a else 0) +
        K_loss * (∑ a ∈ T_near, t_mean a) +
        A_coeff * cubeWeight D J f Yz := by
    have hlhs : A_coeff * (((Q_all.filter fun a => u a = .occupied).card : ℝ) / s₁ ^ d.toNat) =
        ∑ a ∈ Q_all, if u a = .occupied then A_coeff * (1 / s₁ ^ d.toNat) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hlhs]
    have hper_occ : ∀ a ∈ Q_all,
        (if u a = .occupied then A_coeff * (1 / s₁ ^ d.toNat) else 0) ≤
          (if u a = .occupied then α_mult * E_T a else 0) +
          (if a ∈ T_near then K_loss * t_mean a else 0) +
          (if a ∈ Yz then A_coeff * (nsq f + ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ)) else 0) := by
      intro a ha
      have hcw_nn : 0 ≤ if a ∈ Yz then
          A_coeff * (nsq f + ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ)) else 0 := by
        split_ifs
        · refine mul_nonneg hA_nn (add_nonneg (nsq_nonneg f) ?_)
          exact Finset.sum_nonneg fun ξ _ => mul_nonneg (sq_nonneg _) (D.occ_nonneg hJ a _)
        · exact le_rfl
      have ht_nn : 0 ≤ if a ∈ T_near then K_loss * t_mean a else 0 := by
        split_ifs
        · exact mul_nonneg hK_loss_nn (ht_mean_nn a ha)
        · exact le_rfl
      by_cases hocc : u a = .occupied
      · rw [ite_eq_left hocc, ite_eq_left hocc]
        by_cases haYz : a ∈ Yz
        · rw [ite_eq_left haYz, hnsq]
          have h1_div : 1 / s₁ ^ d.toNat ≤ 1 :=
            div_le_one_of_le₀ (one_le_pow₀ hs₁_ge1) (by positivity)
          have hle1 : A_coeff * (1 / s₁ ^ d.toNat) ≤ A_coeff * 1 :=
            mul_le_mul_of_nonneg_left h1_div hA_nn
          have hocc_nn : 0 ≤ A_coeff * ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ) :=
            mul_nonneg hA_nn
              (Finset.sum_nonneg fun ξ _ => mul_nonneg (sq_nonneg _) (D.occ_nonneg hJ a _))
          have hE_nn := mul_nonneg hα_pos.le (hE_T_nn a ha)
          have hid : A_coeff * (1 + ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ)) =
              A_coeff * 1 + A_coeff * ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ) := by ring
          rw [hid]
          linarith only [hle1, hocc_nn, hE_nn, ht_nn]
        · obtain ⟨hbnd, ha_act⟩ := hocc_out a ha hocc haYz
          have hnot_rich : ¬ (u a).rich := by simp [hocc, Kind.rich]
          have haTn : a ∈ T_near := Finset.mem_filter.mpr
            ⟨ha_act, withinDist_mono (Nat.zero_le 1) ((withinDist_zero_iff ha).mpr hnot_rich), haYz⟩
          rw [ite_eq_left haTn]
          linarith only [hbnd, hcw_nn]
      · rw [ite_eq_right hocc, ite_eq_right hocc]
        linarith only [ht_nn, hcw_nn]
    refine (Finset.sum_le_sum hper_occ).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine add_le_add (add_le_add (le_of_eq ?_) (le_of_eq ?_)) (le_of_eq ?_)
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : u a = .occupied <;> simp [h]
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hTn_sub_Q, ← Finset.mul_sum]
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hYz_sub_Q, ← Finset.mul_sum]
      rfl
  have hE_T_mult :
      α_mult * (∑ a ∈ Q_all, if (u a).mixed then E_T a else 0) +
      (3 : ℝ) ^ d.toNat * α_mult *
        (∑ a ∈ Q_all, if (u a).rich ∨ (u a).sparse then E_T a else 0) +
      α_mult * (∑ a ∈ Q_all, if u a = .occupied then E_T a else 0) ≤
      (c_T / 4) * ∑ a ∈ Q_all, E_T a := by
    have hcoeff : ((3 : ℝ) ^ d.toNat + 1) * α_mult = c_T / 4 := by
      dsimp only [α_mult]
      have hne : ((3 : ℝ) ^ d.toNat + 1) ≠ 0 := by positivity
      field_simp [hne]
    rw [← hcoeff, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a ha => ?_
    have hαE : 0 ≤ α_mult * E_T a := mul_nonneg hα_pos.le (hE_T_nn a ha)
    have h3αE : 0 ≤ (3 : ℝ) ^ d.toNat * (α_mult * E_T a) := mul_nonneg (by positivity) hαE
    cases u a <;>
      simp [Kind.mixed, Kind.rich, Kind.sparse] <;>
      linarith only [hαE, h3αE]
  have hhot_pay_quarter :
      ((3 : ℝ) ^ d.toNat + 2) * A_coeff * cubeWeight D J f Yz ≤
        (c_hot / 4) * ∑ Q ∈ Yr, cubeKinetic d R q f Q := by
    have hs_pow : s₁ ^ d.toNat = s₁ * s₁ ^ (d.toNat - 1) := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by cases d <;> decide)]
    have h1 := mul_le_mul_of_nonneg_left hcw_hz
      (show 0 ≤ ((3 : ℝ) ^ d.toNat + 2) * A_coeff by positivity)
    refine h1.trans ?_
    have hsumK_nn : 0 ≤ ∑ Q ∈ Yr, cubeKinetic d R q f Q :=
      Finset.sum_nonneg fun Q _ => cubeKinetic_nonneg R q f Q
    have hcoeff_le : ((3 : ℝ) ^ d.toNat + 2) * A_coeff * (C_hz * (s₁ ^ d.toNat)⁻¹) ≤
        c_hot / 4 := by
      dsimp only [A_coeff, s₁] at *
      rw [hs_pow]
      have hs₁_p_ne : width d J q ^ (d.toNat - 1) ≠ 0 := by positivity
      have heq : ((3 : ℝ) ^ d.toNat + 2) *
          (4 * c_star * b ^ ((d.toReal - 1) / d.toReal) * width d J q ^ (d.toNat - 1)) *
          (C_hz * (width d J q * width d J q ^ (d.toNat - 1))⁻¹) =
          b ^ ((d.toReal - 1) / d.toReal) *
            ((4 * c_star * ((3 : ℝ) ^ d.toNat + 2) * C_hz) / width d J q) := by
        field_simp [hs₁_pos.ne', hs₁_p_ne]
      rw [heq]
      have hdiv_le : (4 * c_star * ((3 : ℝ) ^ d.toNat + 2) * C_hz) / width d J q ≤ c_hot / 4 := by
        rw [div_le_iff₀ hs₁_pos]
        dsimp only [c_star] at hs₁_hot ⊢
        linarith only [hs₁_hot]
      calc
        b ^ ((d.toReal - 1) / d.toReal) *
            ((4 * c_star * ((3 : ℝ) ^ d.toNat + 2) * C_hz) / width d J q)
          ≤ 1 * (c_hot / 4) :=
            mul_le_mul hb_rpow_le1 hdiv_le (by positivity) zero_le_one
        _ = c_hot / 4 := one_mul _
    calc
      ((3 : ℝ) ^ d.toNat + 2) * A_coeff *
          (C_hz * (width d J q ^ d.toNat)⁻¹ * ∑ Q ∈ Yr, cubeKinetic d R q f Q)
        = (((3 : ℝ) ^ d.toNat + 2) * A_coeff * (C_hz * (s₁ ^ d.toNat)⁻¹)) *
            ∑ Q ∈ Yr, cubeKinetic d R q f Q := by dsimp only [s₁]; ring
      _ ≤ (c_hot / 4) * ∑ Q ∈ Yr, cubeKinetic d R q f Q :=
          mul_le_mul_of_nonneg_right hcoeff_le hsumK_nn
  have hpayment_total :
      A_coeff * D.payment J u f ≤
        (c_T / 4) * (∑ a ∈ Q_all, E_T a) +
        (c_hot / 4) * (∑ Q ∈ Yr, cubeKinetic d R q f Q) +
        (C_t * (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) * δ_out) *
          D.payment J u f := by
    have hpay_split : A_coeff * D.payment J u f =
        A_coeff * (∑ a ∈ Q_all, if (u a).mixed then
            1 + ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ) else 0) +
        A_coeff * (∑ a ∈ Q_all, ∑ z ∈ Q_all,
          if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q then (1 : ℝ) else 0) +
        A_coeff * (((Q_all.filter fun a => u a = .occupied).card : ℝ) / s₁ ^ d.toNat) := by
      rw [payment_eq_of_nsq_one D J u hnsq]
      dsimp only [Q_all, s₁]
      ring
    have hCt_eq : ((3 : ℝ) ^ d.toNat + 2) * K_loss = C_t := by
      dsimp only [C_t, K_loss, A_coeff]; ring
    have hKt_le : ((3 : ℝ) ^ d.toNat + 2) * K_loss * (∑ a ∈ T_near, t_mean a) ≤
        (C_t * (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) * δ_out) *
          D.payment J u f := by
      have hCt_nn : 0 ≤ C_t := by rw [← hCt_eq]; positivity
      rw [hCt_eq]
      exact (mul_le_mul_of_nonneg_left hsum_Tnear hCt_nn).trans (le_of_eq (by ring))
    have hsum3 :
        A_coeff * D.payment J u f ≤
          (α_mult * (∑ a ∈ Q_all, if (u a).mixed then E_T a else 0) +
            (3 : ℝ) ^ d.toNat * α_mult *
              (∑ a ∈ Q_all, if (u a).rich ∨ (u a).sparse then E_T a else 0) +
            α_mult * (∑ a ∈ Q_all, if u a = .occupied then E_T a else 0)) +
          (((3 : ℝ) ^ d.toNat + 2) * K_loss * (∑ a ∈ T_near, t_mean a)) +
          (((3 : ℝ) ^ d.toNat + 2) * A_coeff * cubeWeight D J f Yz) := by
      rw [hpay_split]
      have hlin :
          (α_mult * (∑ a ∈ Q_all, if (u a).mixed then E_T a else 0) +
            K_loss * (∑ a ∈ T_near, t_mean a) + A_coeff * cubeWeight D J f Yz) +
          ((3 : ℝ) ^ d.toNat * α_mult *
              (∑ a ∈ Q_all, if (u a).rich ∨ (u a).sparse then E_T a else 0) +
            (3 : ℝ) ^ d.toNat * K_loss * (∑ a ∈ T_near, t_mean a) +
            (3 : ℝ) ^ d.toNat * A_coeff * cubeWeight D J f Yz) +
          (α_mult * (∑ a ∈ Q_all, if u a = .occupied then E_T a else 0) +
            K_loss * (∑ a ∈ T_near, t_mean a) + A_coeff * cubeWeight D J f Yz) =
          (α_mult * (∑ a ∈ Q_all, if (u a).mixed then E_T a else 0) +
            (3 : ℝ) ^ d.toNat * α_mult *
              (∑ a ∈ Q_all, if (u a).rich ∨ (u a).sparse then E_T a else 0) +
            α_mult * (∑ a ∈ Q_all, if u a = .occupied then E_T a else 0)) +
          (((3 : ℝ) ^ d.toNat + 2) * K_loss * (∑ a ∈ T_near, t_mean a)) +
          (((3 : ℝ) ^ d.toNat + 2) * A_coeff * cubeWeight D J f Yz) := by ring
      linarith only [hpart1, hpart2, hpart3, hlin]
    linarith only [hsum3, hE_T_mult, hKt_le, hhot_pay_quarter]
  -- Step 2.3: Bound `cw_eff * ∑_{Q ∈ collar(M), dist ≤ r - 9} g(Q)`.
  let F_r := (collar d L q M u).filter (withinDist d L q u (r - 9))
  have hFr_sub_Q : F_r ⊆ Q_all :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hcharge_per_Q : ∀ Q ∈ F_r,
      cw_eff * pairedCharge d W K η C₂ q π_σ p_trunc β f Q ≤
        (if Q ∉ Yz then (c_T / 4) * E_T Q + cw_eff * δ_β else 0) +
        (if Q ∈ Yz then cw_eff * (2 * s₁ ^ d.toNat) else 0) := by
    intro Q hQFr
    obtain ⟨hQF, hwd9⟩ := Finset.mem_filter.mp hQFr
    have hQc : Q ∈ Q_all := hFr_sub_Q hQFr
    by_cases hQYz : Q ∈ Yz
    · simp only [hQYz, not_true_eq_false, ↓reduceIte, zero_add]
      have hcap := pairedCharge_le_two_vol (q := q) W K η C₂ π_σ p_trunc β f Q
      rw [← hs₁_eq, hnsq, mul_one] at hcap
      exact mul_le_mul_of_nonneg_left hcap hcw_pos.le
    · simp only [hQYz, not_false_eq_true, ↓reduceIte, add_zero]
      have hwd8 : withinDist d L q u (r - 8) Q := withinDist_mono (by omega : r - 9 ≤ r - 8) hwd9
      have hkin_Q := hkin_of_not_hz hQc hwd8 hQYz
      have hmax0 : max 0 (cubeKinetic d R q f Q - C₂ * ((q : ℝ) / R) ^ d.toNat * nsq f) = 0 :=
        max_eq_left (by linarith only [hkin_Q])
      have hβ_Q := hσ.beta_le Q hQF hkin_Q
      have hbad_le_ch : π_σ.mean (fun σ => (K σ).badCharge η (p_trunc σ) (enlarged d L q Q)) ≤
          π_σ.mean (fun σ => (K σ).charge W η C₂ q (p_trunc σ) Q) :=
        π_σ.mean_le fun σ _ => by
          unfold Cells.charge
          exact le_add_of_nonneg_right (le_max_left 0 _)
      have hg_le : pairedCharge d W K η C₂ q π_σ p_trunc β f Q ≤
          (C_β + 1) * π_σ.mean (fun σ => (K σ).charge W η C₂ q (p_trunc σ) Q) + δ_β := by
        unfold pairedCharge stateGamma
        dsimp only
        rw [hmax0, add_zero, hnsq, mul_one, mul_one]
        have h1 : min (β Q) (((q : ℝ) / R) ^ d.toNat) ≤ β Q := min_le_left _ _
        have h2 : π_σ.mean (fun σ => min ((K σ).charge W η C₂ q (p_trunc σ) Q)
            (((q : ℝ) / R) ^ d.toNat)) ≤
            π_σ.mean (fun σ => (K σ).charge W η C₂ q (p_trunc σ) Q) :=
          π_σ.mean_le fun _ _ => min_le_left _ _
        have h3 := mul_le_mul_of_nonneg_left hbad_le_ch hC_β
        linarith only [h1, h2, h3, hβ_Q]
      have hch_le_ET : π_σ.mean (fun σ => (K σ).charge W η C₂ q (p_trunc σ) Q) ≤
          (1 / c_cell) * E_T Q := by
        have hper_I : ∀ I, 0 < π_I.weight I →
            π_σ.mean (fun σ => (K σ).charge W η C₂ q (p_trunc σ) Q) ≤
              π_σ.mean (fun σ => (1 / c_cell) * T (p_rep σ I) Q) := by
          intro I hI
          refine π_σ.mean_le fun σ hσw => ?_
          have hch_eq := (hinv_all hQc hwd9 hQYz hσw hI).2
          rw [← hch_eq]
          have hhle := hT.charge_le σ (p_rep σ I) Q hQc
          have hm := mul_le_mul_of_nonneg_left hhle (show 0 ≤ 1 / c_cell by positivity)
          have hid : (1 / c_cell) * (c_cell * (K σ).charge W η C₂ q (p_rep σ I) Q) =
              (K σ).charge W η C₂ q (p_rep σ I) Q := by field_simp [hc_cell.ne']
          linarith only [hm, hid]
        have hmean_I := π_I.mean_le hper_I
        rw [π_I.mean_const] at hmean_I
        refine hmean_I.trans (le_of_eq ?_)
        simp only [Law.mean_scale, E_T]
      have hcw_le1 : cw_eff ≤ (c_T * c_cell) / (4 * (C_β + 1)) := min_le_left _ _
      have hm1 := mul_le_mul_of_nonneg_left hg_le hcw_pos.le
      have hm2 : cw_eff * (C_β + 1) *
          π_σ.mean (fun σ => (K σ).charge W η C₂ q (p_trunc σ) Q) ≤
          (c_T / 4) * E_T Q := by
        have hch_nn : 0 ≤ π_σ.mean (fun σ => (K σ).charge W η C₂ q (p_trunc σ) Q) :=
          Finset.sum_nonneg fun σ _ => mul_nonneg (π_σ.nonnegative σ)
            (cells_charge_nonneg (K σ) W η C₂ q (p_trunc σ) Q)
        calc
          cw_eff * (C_β + 1) * π_σ.mean (fun σ => (K σ).charge W η C₂ q (p_trunc σ) Q)
            ≤ ((c_T * c_cell) / (4 * (C_β + 1))) * (C_β + 1) *
                ((1 / c_cell) * E_T Q) := by
              have ha1 := mul_le_mul_of_nonneg_right hcw_le1 (by positivity : 0 ≤ C_β + 1)
              exact mul_le_mul ha1 hch_le_ET hch_nn (by positivity)
          _ = (c_T / 4) * E_T Q := by
              have hCβ1 : C_β + 1 ≠ 0 := by positivity
              field_simp [hc_cell.ne', hCβ1]
      have hexp : cw_eff *
          ((C_β + 1) * π_σ.mean (fun σ => (K σ).charge W η C₂ q (p_trunc σ) Q) + δ_β) =
          cw_eff * (C_β + 1) * π_σ.mean (fun σ => (K σ).charge W η C₂ q (p_trunc σ) Q) +
            cw_eff * δ_β := by ring
      linarith only [hm1, hm2, hexp]
  have hhot_charge_quarter :
      ∑ Q ∈ F_r, (if Q ∈ Yz then cw_eff * (2 * s₁ ^ d.toNat) else 0) ≤
        (c_hot / 4) * ∑ Q ∈ Yr, cubeKinetic d R q f Q := by
    have hsub_Yz : (F_r.filter fun Q => Q ∈ Yz) ⊆ Yz := fun _ h => (Finset.mem_filter.mp h).2
    have hYz_card : (Yz.card : ℝ) ≤ (11 : ℝ) ^ d.toNat * (Yr.card : ℝ) := by
      have hnat : Yz.card ≤ Yr.card * 11 ^ d.toNat := by
        refine Finset.card_biUnion_le.trans ?_
        simpa using Finset.sum_le_sum (s := Yr) fun Q _ =>
          neighborhood_card (d := d) (L := L) (q := q) (r := 5) Q
      have hc : (Yz.card : ℝ) ≤ (Yr.card : ℝ) * (11 : ℝ) ^ d.toNat := by exact_mod_cast hnat
      linarith only [hc]
    have hYr_sum : (Yr.card : ℝ) * (C₂ * s₁ ^ d.toNat) ≤ ∑ Q ∈ Yr, cubeKinetic d R q f Q := by
      have h1 : ∑ _Q ∈ Yr, (C₂ * ((q : ℝ) / R) ^ d.toNat * nsq f) ≤
          ∑ Q ∈ Yr, cubeKinetic d R q f Q :=
        Finset.sum_le_sum fun Q hQ => (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).2.2
      rw [← hs₁_eq, hnsq, mul_one, Finset.sum_const, nsmul_eq_mul] at h1
      exact h1
    have hcw_le2 : cw_eff ≤ (c_hot * C₂) / (8 * (11 : ℝ) ^ d.toNat) := min_le_right _ _
    calc
      ∑ Q ∈ F_r, (if Q ∈ Yz then cw_eff * (2 * s₁ ^ d.toNat) else 0)
        = ((F_r.filter fun Q => Q ∈ Yz).card : ℝ) * (cw_eff * (2 * s₁ ^ d.toNat)) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Yz.card : ℝ) * (((c_hot * C₂) / (8 * (11 : ℝ) ^ d.toNat)) * (2 * s₁ ^ d.toNat)) :=
          mul_le_mul (by exact_mod_cast Finset.card_le_card hsub_Yz)
            (mul_le_mul_of_nonneg_right hcw_le2 (by positivity))
            (by positivity) (by positivity)
      _ ≤ ((11 : ℝ) ^ d.toNat * (Yr.card : ℝ)) *
            (((c_hot * C₂) / (8 * (11 : ℝ) ^ d.toNat)) * (2 * s₁ ^ d.toNat)) :=
          mul_le_mul_of_nonneg_right hYz_card (by positivity)
      _ = (c_hot / 4) * ((Yr.card : ℝ) * (C₂ * s₁ ^ d.toNat)) := by
          have h11 : (11 : ℝ) ^ d.toNat ≠ 0 := by positivity
          field_simp [h11]; ring
      _ ≤ (c_hot / 4) * ∑ Q ∈ Yr, cubeKinetic d R q f Q :=
          mul_le_mul_of_nonneg_left hYr_sum (by positivity)
  have hcharge_total :
      cw_eff * ∑ Q ∈ F_r, pairedCharge d W K η C₂ q π_σ p_trunc β f Q ≤
        (c_T / 4) * (∑ a ∈ Q_all, E_T a) +
        (c_hot / 4) * (∑ Q ∈ Yr, cubeKinetic d R q f Q) +
        (cw_eff * ((2 : ℝ) * M + 1) ^ d.toNat * δ_β) * D.payment J u f := by
    rw [Finset.mul_sum]
    have hsum_Q := Finset.sum_le_sum hcharge_per_Q
    rw [Finset.sum_add_distrib] at hsum_Q
    have hfirst_le :
        ∑ Q ∈ F_r, (if Q ∉ Yz then (c_T / 4) * E_T Q + cw_eff * δ_β else 0) ≤
          (c_T / 4) * (∑ a ∈ Q_all, E_T a) +
          (cw_eff * ((2 : ℝ) * M + 1) ^ d.toNat * δ_β) * D.payment J u f := by
      have h1 : ∀ Q ∈ F_r,
          (if Q ∉ Yz then (c_T / 4) * E_T Q + cw_eff * δ_β else 0) ≤
            (c_T / 4) * E_T Q + cw_eff * δ_β := by
        intro Q hQ
        by_cases hnot : Q ∉ Yz
        · rw [ite_eq_left hnot]
        · rw [ite_eq_right hnot]
          exact add_nonneg (mul_nonneg (by positivity) (hE_T_nn Q (hFr_sub_Q hQ)))
            (mul_nonneg hcw_pos.le hδ_β_nn)
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      refine add_le_add ?_ ?_
      · exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hFr_sub_Q fun a ha _ => hE_T_nn a ha)
          (by positivity)
      · have hFr_card : (F_r.card : ℝ) ≤ ((2 : ℝ) * M + 1) ^ d.toNat * D.payment J u f := by
          have hsub_F : F_r ⊆ collar d L q M u := Finset.filter_subset _ _
          have hcol := collar_card_mul_nsq_le D hJ u f M
          rw [hnsq, mul_one] at hcol
          exact (by exact_mod_cast Finset.card_le_card hsub_F :
            (F_r.card : ℝ) ≤ ((collar d L q M u).card : ℝ)).trans hcol
        have hm := mul_le_mul_of_nonneg_right hFr_card (mul_nonneg hcw_pos.le hδ_β_nn)
        linarith only [hm]
    linarith only [hsum_Q, hfirst_le, hhot_charge_quarter]
  have hrem_hot_nn : 0 ≤ (c_hot / 2) * ∑ Q ∈ Yr, cubeKinetic d R q f Q :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun Q _ => cubeKinetic_nonneg R q f Q)
  dsimp only [A_coeff, C_err, F_r, Yr, Q_all] at hpayment_total hcharge_total hexcess_lower hrem_hot_nn ⊢
  linarith only [hexcess_lower, hpayment_total, hcharge_total, hrem_hot_nn]

end Step2Gain

end Absorb
end WeakExchange
