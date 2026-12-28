-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.EdgeRemovalsCutoff
public import WeakExchange.EdgeRemovalsBoxes
public import WeakExchange.EdgeRemovalsState
public import WeakExchange.EdgeRemovalsWhitney
public import WeakExchange.EdgeRemovalsOneBody
import Mathlib

/-!
# Section 14 hole removal at high-energy boundary regions and Section 15 bridge

Top-level entry module for edge hole removals in the fixed-exchange `t-J` model,
re-exporting the cutoff, distance-shell, state-purification, Whitney-octree, and
one-body modules and proving the full many-body **Lemma 14.1** (`\label{g:lem:remove}`)
and Section 14.2 corollaries:

* `kinBox_le_two_dim_mul_kinetic` and `occupation_torBox_le`: rectangular-box hole
  occupation bound `occupation ≤ nsq + C b² kinetic` from `Exclusion.box_exclusion_const`
  (`[G, Lemma 2.1]`), valid for all `[NeZero L]`,
* `sum_weighted_kinetic_le_of_pairwiseDisjoint` and `upGradSq_thetaS_le`: disjoint-box
  weighted kinetic superadditivity and discrete cutoff gradient bound on `I`,
* `surfaceEnergy_removeHoles_chiS_le`, `localGrand_removeHoles_chiS_le`, and
  `removeHoles_chiS_spec`: **Lemma 14.1** inside `I` for vacancy-gauge wavefunctions
  `TJConf (Sites d L) → H` with real Hilbert-space amplitudes, including exact norm
  preservation, hole-free inner collar `{x ∈ I : v(x) ≤ 3}`, localization of removed
  hole positions to `lostSites d R S I`, bounded lost volume, and `(C' / R²) * #S`
  remainder tending to `0` as `R → ∞`,
* `surfaceEnergy_removeHoles_boundary_le`, `surfaceEnergy_removeHoles_hotCubes_le`,
  `localGrand_removeHoles_hotCubes_le`, `invariance_outside_I_removeHoles_chiS`, and
  `ordCost_boundary_removeHoles_chiS_le`: Section 14.2 boundary absorption, hot-cubes
  `C s₁^(d-1) #H` energy estimate inside `I`, exact exterior invariance on `Y ⊆ Iᶜ`,
  and `I`-to-`Iᶜ` boundary-bond `ordCost` estimate involving only exterior vacancies,
* `flattenRemovedEuclidean` and `removeHolesEuclidean`: isometric flattening into
  `TJConf (Sites d L) → EuclideanSpace ℂ (Finset (Sites d L) × κ)` matching
  `WeakExchange.JointState`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators InnerProductSpace

/-! ### Elementary positivity and rectangular-box exclusion bound -/

section BoxExclusion

/-- Characterization of `TorBox.sites` by coordinate value bounds `(y j - B.corner j).val < B.side j`
whenever `∀ j, B.side j ≤ L`, bridging directly to periodic coordinate-interval boxes. -/
lemma TorBox.sites_eq_filter_val_lt {D L : ℕ} [NeZero L] (B : TorBox D L)
    (hL : ∀ j : Fin D, B.side j ≤ L) :
    B.sites = Finset.univ.filter fun y : Site D L =>
      ∀ j : Fin D, (y j - B.corner j).val < B.side j := by
  ext y
  simp only [TorBox.sites, Finset.mem_image, Exclusion.mem_boxIdx, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hv, rfl⟩ j
    have hsub : boxPt B.corner v j - B.corner j = (v j : ZMod L) := by simp [boxPt]
    rw [hsub, ZMod.val_natCast_of_lt ((hv j).trans_le (hL j))]
    exact hv j
  · intro hy
    refine ⟨fun j => (y j - B.corner j).val, hy, ?_⟩
    funext j
    simp [boxPt]

/-- Build a `BoxDecomposition` directly from any indexed pairwise-disjoint family of periodic
rectangular boxes (such as the random partition cells of Section 8). -/
def BoxDecomposition.ofIndexedBoxes {ι : Type*} (d : Dim) {L q₀ : ℕ} [NeZero L]
    (J_set : Finset ι) (corner : ι → Sites d L) (side : ι → Fin d.toNat → ℕ)
    (hge : ∀ i ∈ J_set, ∀ j, q₀ ≤ side i j)
    (hle : ∀ i ∈ J_set, ∀ j, side i j ≤ L)
    (hdisj : (J_set : Set ι).PairwiseDisjoint fun i => (TorBox.mk (corner i) (side i)).sites) :
    BoxDecomposition d L q₀
      (J_set.biUnion fun i => (TorBox.mk (corner i) (side i)).sites) where
  boxes := J_set.image fun i => TorBox.mk (corner i) (side i)
  side_ge := by
    intro B hB j
    rcases Finset.mem_image.mp hB with ⟨i, hi, rfl⟩
    exact hge i hi j
  side_le := by
    intro B hB j
    rcases Finset.mem_image.mp hB with ⟨i, hi, rfl⟩
    exact hle i hi j
  pairwiseDisjoint := by
    intro B₁ hB₁ B₂ hB₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hB₁) with ⟨i₁, hi₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hB₂) with ⟨i₂, hi₂, rfl⟩
    exact hdisj hi₁ hi₂ (fun h => hne (by subst h; rfl))
  union_eq := Finset.image_biUnion

lemma nsq_nonneg_of_normed {κ : Type*} [Fintype κ]
    {H : Type*} [NormedAddCommGroup H] (f : κ → H) :
    0 ≤ nsq f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma siteWt_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {H : Type*} [NormedAddCommGroup H] (f : TJConf V → H) (x : V) :
    0 ≤ Exclusion.siteWt f x := by
  unfold Exclusion.siteWt
  refine Finset.sum_nonneg fun _ _ => ?_
  split_ifs <;> positivity

lemma siteWt_le_nsq {V : Type*} [Fintype V] [DecidableEq V]
    {H : Type*} [NormedAddCommGroup H] (f : TJConf V → H) (x : V) :
    Exclusion.siteWt f x ≤ nsq f := by
  unfold Exclusion.siteWt nsq
  refine Finset.sum_le_sum fun _ _ => ?_
  split_ifs <;> [exact le_rfl; exact sq_nonneg _]

lemma ordCost_nonneg_of_signRule {V : Type*} [Fintype V] [DecidableEq V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (s : SignRule V) (x y : V) (f : TJConf V → H) :
    0 ≤ ordCost s x y f := by
  unfold ordCost
  refine Finset.sum_nonneg fun _ _ => ?_
  split_ifs <;> positivity

variable {d : Dim} {L : ℕ} [NeZero L]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma kinetic_nonneg (d : Dim) (Y : Finset (Sites d L)) (f : TJConf (Sites d L) → H) :
    0 ≤ kinetic d Y f :=
  Finset.sum_nonneg fun e _ => ordCost_nonneg_of_signRule _ e.1 e.2 f

/-- Degree bound `≤ 2 D` on `torusGraph D L` for all `[NeZero L]`. -/
private lemma card_adj_torusGraph_le (D L : ℕ) [NeZero L] (z : Site D L) :
    (Finset.univ.filter fun y : Site D L => (torusGraph D L).Adj z y).card ≤ 2 * D := by
  let nbr (p : Fin D × Bool) : Site D L :=
    if p.2 then z + Pi.single p.1 1 else z - Pi.single p.1 1
  have hsub : (Finset.univ.filter fun y : Site D L => (torusGraph D L).Adj z y) ⊆
      (Finset.univ : Finset (Fin D × Bool)).image nbr := by
    intro y hy
    obtain ⟨_, _, j, hdir⟩ := Finset.mem_filter.mp hy
    rcases hdir with rfl | hrev
    · exact Finset.mem_image.mpr ⟨(j, true), Finset.mem_univ _, rfl⟩
    · refine Finset.mem_image.mpr ⟨(j, false), Finset.mem_univ _, ?_⟩
      dsimp only [nbr]
      rw [ite_eq_right Bool.false_ne_true, hrev, add_sub_cancel_right]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp [mul_comm]

/-- Comparing the free-boundary box kinetic form `kinBox` with `kinetic d B.sites` on the torus:
every coordinate direction contributes an injective family of forward and backward oriented bonds
inside `bonds d L B.sites` whenever `∀ j, B.side j ≤ L`. -/
theorem kinBox_le_two_dim_mul_kinetic (d : Dim) (B : TorBox d.toNat L)
    (hBL : ∀ j : Fin d.toNat, B.side j ≤ L) (f : TJConf (Sites d L) → H) :
    kinBox (stdSign (Sites d L)) B.corner B.side f ≤
      2 * (d.toNat : ℝ) * kinetic d B.sites f := by
  have hinj := Exclusion.boxPt_injOn B.corner hBL
  unfold kinBox
  rw [Finset.sum_comm]
  have hcoord : ∀ j : Fin d.toNat,
      (∑ v ∈ boxIdx B.side, if v j + 1 < B.side j then
        ordCost (stdSign (Sites d L)) (boxPt B.corner v) (boxPt B.corner (v + Pi.single j 1)) f +
          ordCost (stdSign (Sites d L)) (boxPt B.corner (v + Pi.single j 1)) (boxPt B.corner v) f
       else 0) ≤ 2 * kinetic d B.sites f := by
    intro j
    let validV := (boxIdx B.side).filter fun v => v j + 1 < B.side j
    rw [← Finset.sum_filter, Finset.sum_add_distrib]
    have hv_step : ∀ v ∈ validV,
        v + Pi.single j 1 ∈ boxIdx B.side ∧
        (torusGraph d.toNat L).Adj (boxPt B.corner v) (boxPt B.corner (v + Pi.single j 1)) := by
      intro v hv
      obtain ⟨hvB, hvj⟩ := Finset.mem_filter.mp hv
      have hv' : v + Pi.single j 1 ∈ boxIdx B.side := by
        rw [Exclusion.mem_boxIdx] at hvB ⊢
        intro i
        by_cases hij : i = j
        · subst hij; simpa using hvj
        · simpa [hij] using hvB i
      have hne : boxPt B.corner v ≠ boxPt B.corner (v + Pi.single j 1) := by
        intro heq
        have hveq := hinj hvB hv' heq
        have := congrFun hveq j
        simp at this
      have hadd : boxPt B.corner (v + Pi.single j 1) = boxPt B.corner v + Pi.single j 1 := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [boxPt, add_assoc]
        · simp [boxPt, hij]
      exact ⟨hv', hne, j, Or.inl hadd⟩
    let φ₁ (v : Fin d.toNat → ℕ) : Sites d L × Sites d L :=
      (boxPt B.corner v, boxPt B.corner (v + Pi.single j 1))
    let φ₂ (v : Fin d.toNat → ℕ) : Sites d L × Sites d L :=
      (boxPt B.corner (v + Pi.single j 1), boxPt B.corner v)
    have hinj₁ : Set.InjOn φ₁ (validV : Set (Fin d.toNat → ℕ)) := fun v₁ hv₁ v₂ hv₂ heq =>
      hinj (Finset.mem_filter.mp hv₁).1 (Finset.mem_filter.mp hv₂).1 (congrArg Prod.fst heq)
    have hinj₂ : Set.InjOn φ₂ (validV : Set (Fin d.toNat → ℕ)) := fun v₁ hv₁ v₂ hv₂ heq =>
      hinj (Finset.mem_filter.mp hv₁).1 (Finset.mem_filter.mp hv₂).1 (congrArg Prod.snd heq)
    have hsub₁ : validV.image φ₁ ⊆ bonds d L B.sites := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨v, hv, rfl⟩
      obtain ⟨hv', hadj⟩ := hv_step v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hv).1,
         Finset.mem_image_of_mem _ hv'⟩, hadj⟩
    have hsub₂ : validV.image φ₂ ⊆ bonds d L B.sites := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨v, hv, rfl⟩
      obtain ⟨hv', hadj⟩ := hv_step v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ hv',
         Finset.mem_image_of_mem _ (Finset.mem_filter.mp hv).1⟩, hadj.symm⟩
    have hle₁ : (∑ v ∈ validV,
        ordCost (stdSign (Sites d L)) (boxPt B.corner v) (boxPt B.corner (v + Pi.single j 1)) f) ≤
        kinetic d B.sites f := by
      rw [← Finset.sum_image
        (f := fun e : Sites d L × Sites d L => ordCost (stdSign (Sites d L)) e.1 e.2 f) hinj₁]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub₁
        fun e _ _ => ordCost_nonneg_of_signRule _ e.1 e.2 f
    have hle₂ : (∑ v ∈ validV,
        ordCost (stdSign (Sites d L)) (boxPt B.corner (v + Pi.single j 1)) (boxPt B.corner v) f) ≤
        kinetic d B.sites f := by
      rw [← Finset.sum_image
        (f := fun e : Sites d L × Sites d L => ordCost (stdSign (Sites d L)) e.1 e.2 f) hinj₂]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub₂
        fun e _ _ => ordCost_nonneg_of_signRule _ e.1 e.2 f
    linarith
  calc (∑ j : Fin d.toNat, _)
      ≤ ∑ _j : Fin d.toNat, 2 * kinetic d B.sites f := Finset.sum_le_sum fun j _ => hcoord j
    _ = 2 * (d.toNat : ℝ) * kinetic d B.sites f := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Rectangular-box hole expectation bound from `Exclusion.box_exclusion_const` (`[G, Lemma 2.1]`):
on any torus box `B` with sides in `[b, 2 b]` (`1 ≤ b`, `B.side j ≤ L`),
the expected number of holes in `B` is at most `nsq f + 16 * d * walkConst d 2 * b² * kinetic`. -/
theorem occupation_torBox_le (d : Dim) {b : ℕ} (hb : 1 ≤ b)
    (B : TorBox d.toNat L)
    (hB : ∀ j : Fin d.toNat, b ≤ B.side j ∧ B.side j ≤ 2 * b ∧ B.side j ≤ L)
    (f : TJConf (Sites d L) → H) :
    occupation d B.sites f ≤
      nsq f +
        16 * (d.toNat : ℝ) * Exclusion.walkConst d.toNat 2 * (b : ℝ) ^ 2 *
          kinetic d B.sites f := by
  have hd : 2 ≤ d.toNat := by cases d <;> decide
  have hBL : ∀ j, B.side j ≤ L := fun j => (hB j).2.2
  have hℓ : ∀ j : Fin d.toNat, 1 ≤ B.side j ∧ B.side j ≤ L ∧ B.side j ≤ 2 * b :=
    fun j => ⟨hb.trans (hB j).1, (hB j).2.2, (hB j).2.1⟩
  have hκ : ∀ i j : Fin d.toNat, B.side i ≤ 2 * B.side j :=
    fun i j => (hB i).2.1.trans (Nat.mul_le_mul_left 2 (hB j).1)
  have hexcl := Exclusion.box_exclusion_const hd (stdSign (Sites d L))
    B.corner B.side (2 * b) f hℓ hκ
  have hK_pos : 0 < Exclusion.walkConst d.toNat 2 := Exclusion.walkConst_pos d.toNat 2
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have h2b_ne : ((2 * b : ℕ) : ℝ) ^ 2 ≠ 0 := by
    have : ((2 * b : ℕ) : ℝ) = 2 * (b : ℝ) := by push_cast; rfl
    rw [this]; positivity
  have hW_ne : 2 * Exclusion.walkConst d.toNat 2 ≠ 0 := by positivity
  have hpair_le :
      (∑ η : TJConf (Sites d L),
        (if 2 ≤ boxHoles B.corner B.side η then (boxHoles B.corner B.side η : ℝ) else 0) *
          ‖f η‖ ^ 2) ≤
      16 * (d.toNat : ℝ) * Exclusion.walkConst d.toNat 2 * (b : ℝ) ^ 2 *
        kinetic d B.sites f := by
    have hmul := mul_le_mul_of_nonneg_left hexcl
      (by positivity : (0 : ℝ) ≤ (2 * Exclusion.walkConst d.toNat 2) * ((2 * b : ℕ) : ℝ) ^ 2)
    have hcancel :
        (2 * Exclusion.walkConst d.toNat 2) * ((2 * b : ℕ) : ℝ) ^ 2 *
          ((2 * Exclusion.walkConst d.toNat 2)⁻¹ / ((2 * b : ℕ) : ℝ) ^ 2) = 1 := by
      field_simp [hW_ne, h2b_ne]
    rw [← mul_assoc, hcancel, one_mul] at hmul
    have h2b_sq : (2 * Exclusion.walkConst d.toNat 2) * ((2 * b : ℕ) : ℝ) ^ 2 =
        8 * Exclusion.walkConst d.toNat 2 * (b : ℝ) ^ 2 := by
      push_cast; ring
    rw [h2b_sq] at hmul
    have hkin := kinBox_le_two_dim_mul_kinetic d B hBL f
    calc _ ≤ 8 * Exclusion.walkConst d.toNat 2 * (b : ℝ) ^ 2 *
              kinBox (stdSign (Sites d L)) B.corner B.side f := hmul
      _ ≤ 8 * Exclusion.walkConst d.toNat 2 * (b : ℝ) ^ 2 *
            (2 * (d.toNat : ℝ) * kinetic d B.sites f) :=
          mul_le_mul_of_nonneg_left hkin (by positivity)
      _ = 16 * (d.toNat : ℝ) * Exclusion.walkConst d.toNat 2 * (b : ℝ) ^ 2 *
            kinetic d B.sites f := by ring
  have hocc_le :
      occupation d B.sites f ≤
        nsq f + ∑ η : TJConf (Sites d L),
          (if 2 ≤ boxHoles B.corner B.side η then (boxHoles B.corner B.side η : ℝ) else 0) *
            ‖f η‖ ^ 2 := by
    unfold occupation nsq
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun η _ => ?_
    have hbh : boxHoles B.corner B.side η = (holes η ∩ B.sites).card :=
      Exclusion.boxHoles_eq B.corner hBL η
    rw [← hbh]
    let n := boxHoles B.corner B.side η
    have hn : (n : ℝ) ≤ 1 + (if 2 ≤ n then (n : ℝ) else 0) := by
      by_cases h2 : 2 ≤ n
      · rw [ite_eq_left h2]; linarith
      · rw [ite_eq_right h2]
        have : n ≤ 1 := by omega
        have h1 : (n : ℝ) ≤ 1 := by exact_mod_cast this
        linarith
    calc (n : ℝ) * ‖f η‖ ^ 2
        ≤ (1 + (if 2 ≤ n then (n : ℝ) else 0)) * ‖f η‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hn (sq_nonneg _)
      _ = ‖f η‖ ^ 2 + (if 2 ≤ n then (n : ℝ) else 0) * ‖f η‖ ^ 2 := by ring
  linarith

/-- Weighted bond kinetic superadditivity over pairwise disjoint subregions `g b ⊆ Y`. -/
lemma sum_weighted_kinetic_le_of_pairwiseDisjoint {ι : Type*} (d : Dim)
    (s : Finset ι) (g : ι → Finset (Sites d L)) (Y : Finset (Sites d L))
    (hdisj : (s : Set ι).PairwiseDisjoint g) (hsub : ∀ b ∈ s, g b ⊆ Y)
    {w : Sites d L → Sites d L → ℝ} (hw : ∀ x y, 0 ≤ w x y)
    (c : ι → ℝ) (hlo : ∀ b ∈ s, ∀ x ∈ g b, ∀ y ∈ g b, c b ≤ w x y)
    (f : TJConf (Sites d L) → H) :
    (∑ b ∈ s, c b * kinetic d (g b) f) ≤
      ∑ e ∈ bonds d L Y, w e.1 e.2 * ordCost (stdSign (Sites d L)) e.1 e.2 f := by
  have hdisj_bonds : (s : Set ι).PairwiseDisjoint (fun b => bonds d L (g b)) := by
    intro b₁ hb₁ b₂ hb₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    have hx₁ : e.1 ∈ g b₁ := (Finset.mem_product.mp (Finset.mem_filter.mp he₁).1).1
    have hx₂ : e.1 ∈ g b₂ := (Finset.mem_product.mp (Finset.mem_filter.mp he₂).1).1
    exact Finset.disjoint_left.mp (hdisj hb₁ hb₂ hne) hx₁ hx₂
  have hsub_bonds : s.biUnion (fun b => bonds d L (g b)) ⊆ bonds d L Y := by
    refine Finset.biUnion_subset.mpr fun b hb e he => ?_
    obtain ⟨he_prod, hadj⟩ := Finset.mem_filter.mp he
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp he_prod
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub b hb hx, hsub b hb hy⟩, hadj⟩
  calc (∑ b ∈ s, c b * kinetic d (g b) f)
      = ∑ b ∈ s, ∑ e ∈ bonds d L (g b), c b * ordCost (stdSign (Sites d L)) e.1 e.2 f := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [kinetic, Finset.mul_sum]
    _ ≤ ∑ b ∈ s, ∑ e ∈ bonds d L (g b),
          w e.1 e.2 * ordCost (stdSign (Sites d L)) e.1 e.2 f := by
        refine Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun e he => ?_
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp (Finset.mem_filter.mp he).1
        exact mul_le_mul_of_nonneg_right (hlo b hb e.1 hx e.2 hy)
          (ordCost_nonneg_of_signRule _ e.1 e.2 f)
    _ = ∑ e ∈ s.biUnion (fun b => bonds d L (g b)),
          w e.1 e.2 * ordCost (stdSign (Sites d L)) e.1 e.2 f :=
        (Finset.sum_biUnion hdisj_bonds).symm
    _ ≤ ∑ e ∈ bonds d L Y, w e.1 e.2 * ordCost (stdSign (Sites d L)) e.1 e.2 f :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_bonds
          fun e _ _ => mul_nonneg (hw e.1 e.2) (ordCost_nonneg_of_signRule _ e.1 e.2 f)

/-! ### Discrete cutoff gradient bound on `thetaS` -/

lemma upGradSq_thetaS_le (d : Dim) {L : ℕ} [NeZero L]
    {R : ℝ} (hR : 0 < R) (S I : Finset (Sites d L))
    {z : Sites d L} (hzI : z ∈ I) {B_max : ℝ}
    (hB_max : clamp01 (4 - scaledDist R S z) + 1 / R ≤ B_max) :
    2 * R ^ 2 * upGradSq d L I (thetaS d R S I) z ≤
      144 * (d.toNat : ℝ) * B_max ^ 4 := by
  have hB0 : 0 ≤ B_max := by
    have h1 := clamp01_nonneg (4 - scaledDist R S z)
    have h2 : (0 : ℝ) ≤ 1 / R := by positivity
    linarith
  let N_z := Finset.univ.filter fun y : Sites d L => (torusGraph d.toNat L).Adj z y
  have hpt : ∀ y ∈ I,
      (if (torusGraph d.toNat L).Adj z y ∧ thetaS d R S I z ≤ thetaS d R S I y then
        (thetaS d R S I y - thetaS d R S I z) ^ 2 else 0) ≤
      if y ∈ N_z then 36 * B_max ^ 4 / R ^ 2 else 0 := by
    intro y hyI
    by_cases hcond : (torusGraph d.toNat L).Adj z y ∧ thetaS d R S I z ≤ thetaS d R S I y
    · have hyN : y ∈ N_z := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hcond.1⟩
      rw [ite_eq_left hcond, ite_eq_left hyN]
      have hth_z : thetaS d R S I z = cutoffProfile (scaledDist R S z) := ite_eq_left hzI
      have hth_y : thetaS d R S I y = cutoffProfile (scaledDist R S y) := ite_eq_left hyI
      rw [hth_z, hth_y]
      have hd1 : (torusMaxDist z y : ℝ) ≤ 1 := by
        exact_mod_cast torusMaxDist_le_one_of_adj_removal hcond.1
      have hv_diff : |scaledDist R S z - scaledDist R S y| ≤ 1 / R :=
        (abs_scaledDist_sub_le hR S z y).trans (div_le_div_of_nonneg_right hd1 hR.le)
      have hprof := abs_cutoffProfile_sub_le_of_dist hv_diff
      have hmin_le : min 1 (clamp01 (4 - scaledDist R S z) + 1 / R) ≤ B_max :=
        (min_le_right _ _).trans hB_max
      have hmin_nn : 0 ≤ min 1 (clamp01 (4 - scaledDist R S z) + 1 / R) :=
        le_min zero_le_one (add_nonneg (clamp01_nonneg _) (by positivity))
      have h3pi : 3 * Real.pi / 2 ≤ 6 := by linarith [Real.pi_lt_four]
      have habs_le : |cutoffProfile (scaledDist R S y) - cutoffProfile (scaledDist R S z)| ≤
          6 * B_max ^ 2 * (1 / R) := by
        rw [abs_sub_comm]
        refine hprof.trans ?_
        have hsq := pow_le_pow_left₀ hmin_nn hmin_le 2
        calc (3 * Real.pi / 2) *
              (min 1 (clamp01 (4 - scaledDist R S z) + 1 / R)) ^ 2 *
              |scaledDist R S z - scaledDist R S y|
            ≤ (6 * B_max ^ 2) * (1 / R) := by
              refine mul_le_mul ?_ hv_diff (abs_nonneg _) (by positivity)
              exact mul_le_mul h3pi hsq (sq_nonneg _) (by positivity)
          _ = 6 * B_max ^ 2 * (1 / R) := by ring
      have hsq_le := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      rw [sq_abs] at hsq_le
      calc (cutoffProfile (scaledDist R S y) - cutoffProfile (scaledDist R S z)) ^ 2
          ≤ (6 * B_max ^ 2 * (1 / R)) ^ 2 := hsq_le
        _ = 36 * B_max ^ 4 / R ^ 2 := by ring
    · rw [ite_eq_right hcond]
      split_ifs <;> positivity
  have hgrad_le : upGradSq d L I (thetaS d R S I) z ≤
      72 * (d.toNat : ℝ) * B_max ^ 4 / R ^ 2 := by
    unfold upGradSq
    have h1 := (Finset.sum_le_sum hpt).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
        fun y _ _ => by split_ifs <;> positivity)
    have hN_sum : (∑ y : Sites d L, if y ∈ N_z then 36 * B_max ^ 4 / R ^ 2 else 0) =
        (N_z.card : ℝ) * (36 * B_max ^ 4 / R ^ 2) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]
    rw [hN_sum] at h1
    have hdeg : (N_z.card : ℝ) ≤ 2 * (d.toNat : ℝ) := by
      exact_mod_cast card_adj_torusGraph_le d.toNat L z
    calc _ ≤ (N_z.card : ℝ) * (36 * B_max ^ 4 / R ^ 2) := h1
      _ ≤ (2 * (d.toNat : ℝ)) * (36 * B_max ^ 4 / R ^ 2) :=
          mul_le_mul_of_nonneg_right hdeg (by positivity)
      _ = 72 * (d.toNat : ℝ) * B_max ^ 4 / R ^ 2 := by ring
  have hmul := mul_le_mul_of_nonneg_left hgrad_le (by positivity : (0 : ℝ) ≤ 2 * R ^ 2)
  have hcancel : 2 * R ^ 2 * (72 * (d.toNat : ℝ) * B_max ^ 4 / R ^ 2) =
      144 * (d.toNat : ℝ) * B_max ^ 4 := by
    field_simp [hR.ne']; ring
  linarith

end BoxExclusion

/-! ### Lemma 14.1: vacancy-gauge hole removal energy bound inside `I` -/

section Lemma14_1

variable {d : Dim} {L : ℕ} [NeZero L]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Explicit Whitney exponent `p_exp(d, m_max)` depending only on `(d, m_max)` for Lemma 14.1. -/
def manyBodyWhitneyExp (d : Dim) (m_max : ℝ) : ℕ :=
  4 + ⌈(12000 * (d.toNat : ℝ) + 64 * max 0 m_max) *
    (16 * (d.toNat : ℝ) * Exclusion.walkConst d.toNat 2) * 128⌉₊

/-- Explicit constant `C(d, m_max)` multiplying `vol d R (lostSites d R S I)` in Lemma 14.1. -/
def manyBodyLostConst (d : Dim) (m_max : ℝ) : ℝ :=
  (12000 * (d.toNat : ℝ) + 64 * max 0 m_max) *
    (2 : ℝ) ^ ((manyBodyWhitneyExp d m_max + 1) * d.toNat)

/-- Explicit prefactor `C'(d, m_max)` in `ε_R = C'(d, m_max) / R ^ 2` for Lemma 14.1. -/
def manyBodyRemConst (d : Dim) (m_max : ℝ) : ℝ :=
  let p_exp := manyBodyWhitneyExp d m_max
  let A_p : ℝ := 16 * (2 : ℝ) ^ p_exp
  let C_br : ℝ := 12000 * (d.toNat : ℝ) + 64 * max 0 m_max
  C_br * (2 * A_p) ^ 4 *
    ((2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) * (5 * A_p))

lemma thetaS_empty_eq_zero (d : Dim) (R : ℝ) (I : Finset (Sites d L)) (x : Sites d L) :
    thetaS d R ∅ I x = 0 := by
  unfold thetaS
  split_ifs
  · simp [scaledDist, cutoffProfile_of_four_le]
  · rfl

/-- Exact invariance of all local observables when `S = ∅`. -/
lemma removeHoles_chiS_empty (d : Dim) (R m : ℝ) (I Y : Finset (Sites d L))
    (σ₀ : Fin 2) (f : TJConf (Sites d L) → H) :
    let fS := removeHoles (stdSign (Sites d L)) σ₀ (thetaS d R ∅ I) f
    occupation d Y fS = occupation d Y f ∧
    kinetic d Y fS = kinetic d Y f ∧
    singlets d Y fS = singlets d Y f ∧
    surfaceEnergy d R m Y fS = surfaceEnergy d R m Y f ∧
    localGrand d R m Y fS = localGrand d R m Y f :=
  invariance_outside_cutoff d R m Y σ₀ (thetaS d R ∅ I)
    (fun x _ => thetaS_empty_eq_zero d R I x) f

private lemma removeHoles_stopped_cost_le
    {R m m_max : ℝ} (hR0 : 0 < R) (hm : m ≤ m_max)
    {p_exp k₀ : ℕ} (hp4 : 4 ≤ p_exp)
    (hk₀_lo : ((2 ^ k₀ : ℕ) : ℝ) ≤ (1 / 2 : ℝ) ^ p_exp * R)
    (hk₀_hi : (1 / 2 : ℝ) ^ p_exp * R < (2 ^ (k₀ + 1) : ℝ))
    (hp_small : (12000 * (d.toNat : ℝ) + 64 * max 0 m_max) *
      (16 * (d.toNat : ℝ) * Exclusion.walkConst d.toNat 2) * ((1 / 2 : ℝ) ^ p_exp) ^ 2 ≤
        (1 / 2 : ℝ) * (1 / 64 : ℝ))
    {S I : Finset (Sites d L)}
    {stopped : Finset (ℕ × TorBox d.toNat L)}
    (hst_disj : (stopped : Set (ℕ × TorBox d.toNat L)).PairwiseDisjoint fun q => q.2.sites)
    (hstopped : ∀ q ∈ stopped,
      q.1 ≤ k₀ ∧
      q.2.sites ⊆ lostSites d R S I ∧
      (∀ j, 2 ^ (k₀ - q.1) ≤ q.2.side j ∧ q.2.side j ≤ 2 ^ (k₀ - q.1 + 1) ∧ q.2.side j ≤ L) ∧
      ∀ x ∈ q.2.sites,
        (1 / 2 : ℝ) ^ (q.1 + 1) ≤ clamp01 (4 - scaledDist R S x) ∧
        clamp01 (4 - scaledDist R S x) ≤ 2 * (1 / 2 : ℝ) ^ q.1)
    (f : TJConf (Sites d L) → H) :
    let ϑ := thetaS d R S I
    let C_br : ℝ := 12000 * (d.toNat : ℝ) + 64 * max 0 m_max
    (∑ q ∈ stopped, ∑ z ∈ q.2.sites,
        (2 * R ^ 2 * upGradSq d L I ϑ z + m * Real.sin (ϑ z) ^ 2) * Exclusion.siteWt f z) ≤
      C_br * (2 : ℝ) ^ ((p_exp + 1) * d.toNat) * vol d R (lostSites d R S I) * nsq f +
        (R ^ 2 / 2) * (∑ e ∈ bonds d L I,
          max (Real.sin (ϑ e.1) ^ 2) (Real.sin (ϑ e.2) ^ 2) *
            ordCost (stdSign (Sites d L)) e.1 e.2 f) := by
  intro ϑ C_br
  let m' := max 0 m_max
  have hm'0 : 0 ≤ m' := le_max_left 0 m_max
  have hm' : m ≤ m' := hm.trans (le_max_right 0 m_max)
  have hC_br_pos : 0 < C_br := by
    have : 1 ≤ d.toNat := by cases d <;> decide
    dsimp [C_br]; positivity
  let br (z : Sites d L) : ℝ := 2 * R ^ 2 * upGradSq d L I ϑ z + m * Real.sin (ϑ z) ^ 2
  let K_box : ℝ := 16 * (d.toNat : ℝ) * Exclusion.walkConst d.toNat 2
  have hK_box_nn : 0 ≤ K_box := by
    have := Exclusion.walkConst_pos d.toNat 2
    dsimp [K_box]; positivity
  have hstopped_each : ∀ q ∈ stopped,
      (∑ z ∈ q.2.sites, br z * Exclusion.siteWt f z) ≤
        C_br * ((1 / 2 : ℝ) ^ q.1) ^ 4 * nsq f +
          (R ^ 2 / 2) * (((1 / 64 : ℝ) * ((1 / 2 : ℝ) ^ q.1) ^ 6) * kinetic d q.2.sites f) := by
    intro q hq
    obtain ⟨hq_le, hq_lost, hq_side, hq_clamp⟩ := hstopped q hq
    have hbr_le : ∀ z ∈ q.2.sites, br z ≤ C_br * ((1 / 2 : ℝ) ^ q.1) ^ 4 := by
      intro z hz
      have hzI : z ∈ I := (Finset.mem_filter.mp (hq_lost hz)).1
      have hc_hi : clamp01 (4 - scaledDist R S z) ≤ 2 * (1 / 2 : ℝ) ^ q.1 := (hq_clamp z hz).2
      have h1R_le : 1 / R ≤ (1 / 2 : ℝ) ^ q.1 := by
        have h1_ge : 1 ≤ 2 ^ (k₀ - q.1) := Nat.one_le_pow _ 2 (by norm_num)
        have h2km : (1 : ℝ) ≤ ((2 ^ k₀ : ℕ) : ℝ) * (1 / 2 : ℝ) ^ q.1 := by
          have hexp : (2 : ℝ) ^ k₀ = (2 : ℝ) ^ (k₀ - q.1) * (2 : ℝ) ^ q.1 := by
            rw [← pow_add, Nat.sub_add_cancel hq_le]
          have hinv : (2 : ℝ) ^ q.1 * (1 / 2 : ℝ) ^ q.1 = 1 := by rw [← mul_pow]; norm_num
          have h1R : (1 : ℝ) ≤ (2 : ℝ) ^ (k₀ - q.1) := by exact_mod_cast h1_ge
          push_cast
          calc (1 : ℝ) ≤ (2 : ℝ) ^ (k₀ - q.1) := h1R
            _ = (2 : ℝ) ^ (k₀ - q.1) * ((2 : ℝ) ^ q.1 * (1 / 2 : ℝ) ^ q.1) := by
                  rw [hinv, mul_one]
            _ = ((2 : ℝ) ^ (k₀ - q.1) * (2 : ℝ) ^ q.1) * (1 / 2 : ℝ) ^ q.1 := by ring
            _ = (2 : ℝ) ^ k₀ * (1 / 2 : ℝ) ^ q.1 := by rw [← hexp]
        have hp16 : (1 / 2 : ℝ) ^ p_exp ≤ 1 / 16 :=
          (pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hp4).trans
            (by norm_num)
        rw [div_le_iff₀ hR0]
        have h1 : (1 : ℝ) ≤ (1 / 2 : ℝ) ^ p_exp * R * (1 / 2 : ℝ) ^ q.1 :=
          h2km.trans (mul_le_mul_of_nonneg_right hk₀_lo (by positivity))
        have h2 : (1 / 2 : ℝ) ^ p_exp * R * (1 / 2 : ℝ) ^ q.1 ≤
            (1 / 16 : ℝ) * R * (1 / 2 : ℝ) ^ q.1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp16 hR0.le) (by positivity)
        nlinarith [show (0 : ℝ) ≤ R * (1 / 2 : ℝ) ^ q.1 by positivity]
      have hgrad := upGradSq_thetaS_le d hR0 S I hzI
        (B_max := 3 * (1 / 2 : ℝ) ^ q.1) (by linarith)
      have hgrad2 : 2 * R ^ 2 * upGradSq d L I ϑ z ≤
          12000 * (d.toNat : ℝ) * ((1 / 2 : ℝ) ^ q.1) ^ 4 := by
        have hd_nn : (0 : ℝ) ≤ (d.toNat : ℝ) := Nat.cast_nonneg _
        have h81 : 144 * (d.toNat : ℝ) * (3 * (1 / 2 : ℝ) ^ q.1) ^ 4 =
            11664 * (d.toNat : ℝ) * ((1 / 2 : ℝ) ^ q.1) ^ 4 := by ring
        nlinarith [hgrad, h81, hd_nn, show (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ q.1) ^ 4 by positivity]
      have hsin_le : m * Real.sin (ϑ z) ^ 2 ≤ 64 * m' * ((1 / 2 : ℝ) ^ q.1) ^ 4 := by
        have hth_eq : ϑ z = cutoffProfile (scaledDist R S z) := ite_eq_left hzI
        have h1 : m * Real.sin (ϑ z) ^ 2 ≤ m' * Real.sin (ϑ z) ^ 2 :=
          mul_le_mul_of_nonneg_right hm' (sq_nonneg _)
        have h2 : Real.sin (ϑ z) ^ 2 ≤ 64 * ((1 / 2 : ℝ) ^ q.1) ^ 4 := by
          rw [hth_eq]
          have hs4 := sin_sq_cutoffProfile_le_pow_four (scaledDist R S z)
          have hpi4 : (Real.pi / 2) ^ 2 ≤ 4 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
          have hpow4 := pow_le_pow_left₀ (clamp01_nonneg _) hc_hi 4
          calc Real.sin (cutoffProfile (scaledDist R S z)) ^ 2
              ≤ 4 * (2 * (1 / 2 : ℝ) ^ q.1) ^ 4 :=
                hs4.trans (mul_le_mul hpi4 hpow4 (pow_nonneg (clamp01_nonneg _) 4) (by norm_num))
            _ = 64 * ((1 / 2 : ℝ) ^ q.1) ^ 4 := by ring
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 hm'0).trans_eq (by ring))
      dsimp only [br, C_br, m']
      linarith
    let b_q := 2 ^ (k₀ - q.1)
    have hb_q_pos : 1 ≤ b_q := Nat.one_le_pow _ 2 (by norm_num)
    have hb_q_sides : ∀ j, b_q ≤ q.2.side j ∧ q.2.side j ≤ 2 * b_q ∧ q.2.side j ≤ L := by
      intro j
      obtain ⟨h1, h2, h3⟩ := hq_side j
      have h2b : 2 ^ (k₀ - q.1 + 1) = 2 * b_q := by dsimp [b_q]; ring
      exact ⟨h1, h2b ▸ h2, h3⟩
    have hocc_box := occupation_torBox_le d hb_q_pos q.2 hb_q_sides f
    have hb_q_sq : (b_q : ℝ) ^ 2 ≤
        ((1 / 2 : ℝ) ^ p_exp) ^ 2 * ((1 / 2 : ℝ) ^ q.1) ^ 2 * R ^ 2 := by
      have hbR : (b_q : ℝ) ≤ (1 / 2 : ℝ) ^ p_exp * (1 / 2 : ℝ) ^ q.1 * R := by
        have hexp : ((2 ^ k₀ : ℕ) : ℝ) = (b_q : ℝ) * (2 : ℝ) ^ q.1 := by
          dsimp [b_q]; push_cast; rw [← pow_add, Nat.sub_add_cancel hq_le]
        have hinv : (2 : ℝ) ^ q.1 * (1 / 2 : ℝ) ^ q.1 = 1 := by rw [← mul_pow]; norm_num
        calc (b_q : ℝ) = ((b_q : ℝ) * (2 : ℝ) ^ q.1) * (1 / 2 : ℝ) ^ q.1 := by
              rw [mul_assoc, hinv, mul_one]
          _ = ((2 ^ k₀ : ℕ) : ℝ) * (1 / 2 : ℝ) ^ q.1 := by rw [← hexp]
          _ ≤ ((1 / 2 : ℝ) ^ p_exp * R) * (1 / 2 : ℝ) ^ q.1 :=
              mul_le_mul_of_nonneg_right hk₀_lo (by positivity)
          _ = (1 / 2 : ℝ) ^ p_exp * (1 / 2 : ℝ) ^ q.1 * R := by ring
      exact (pow_le_pow_left₀ (Nat.cast_nonneg b_q) hbR 2).trans_eq (by ring)
    have hsum_z : (∑ z ∈ q.2.sites, br z * Exclusion.siteWt f z) ≤
        C_br * ((1 / 2 : ℝ) ^ q.1) ^ 4 * occupation d q.2.sites f := by
      rw [occupation_eq_sum_siteWt, Finset.mul_sum]
      exact Finset.sum_le_sum fun z hz =>
        mul_le_mul_of_nonneg_right (hbr_le z hz) (siteWt_nonneg f z)
    refine hsum_z.trans ?_
    have hkin_nn := kinetic_nonneg d q.2.sites f
    have hocc_le2 : occupation d q.2.sites f ≤
        nsq f + K_box * (((1 / 2 : ℝ) ^ p_exp) ^ 2 * ((1 / 2 : ℝ) ^ q.1) ^ 2 * R ^ 2) *
          kinetic d q.2.sites f := by
      refine hocc_box.trans (add_le_add le_rfl ?_)
      have hm1 := mul_le_mul_of_nonneg_left hb_q_sq hK_box_nn
      exact mul_le_mul_of_nonneg_right hm1 hkin_nn
    calc C_br * ((1 / 2 : ℝ) ^ q.1) ^ 4 * occupation d q.2.sites f
        ≤ C_br * ((1 / 2 : ℝ) ^ q.1) ^ 4 *
            (nsq f + K_box * (((1 / 2 : ℝ) ^ p_exp) ^ 2 * ((1 / 2 : ℝ) ^ q.1) ^ 2 * R ^ 2) *
              kinetic d q.2.sites f) :=
          mul_le_mul_of_nonneg_left hocc_le2 (by positivity)
      _ = C_br * ((1 / 2 : ℝ) ^ q.1) ^ 4 * nsq f +
            (C_br * K_box * ((1 / 2 : ℝ) ^ p_exp) ^ 2) *
              (R ^ 2 * ((1 / 2 : ℝ) ^ q.1) ^ 6 * kinetic d q.2.sites f) := by ring
      _ ≤ C_br * ((1 / 2 : ℝ) ^ q.1) ^ 4 * nsq f +
            ((1 / 2 : ℝ) * (1 / 64 : ℝ)) *
              (R ^ 2 * ((1 / 2 : ℝ) ^ q.1) ^ 6 * kinetic d q.2.sites f) := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_right hp_small ?_)
          exact mul_nonneg (by positivity) hkin_nn
      _ = C_br * ((1 / 2 : ℝ) ^ q.1) ^ 4 * nsq f +
            (R ^ 2 / 2) * (((1 / 64 : ℝ) * ((1 / 2 : ℝ) ^ q.1) ^ 6) *
              kinetic d q.2.sites f) := by ring
  have hst_gain :
      (∑ q ∈ stopped, ((1 / 64 : ℝ) * ((1 / 2 : ℝ) ^ q.1) ^ 6) * kinetic d q.2.sites f) ≤
        ∑ e ∈ bonds d L I,
          max (Real.sin (ϑ e.1) ^ 2) (Real.sin (ϑ e.2) ^ 2) *
            ordCost (stdSign (Sites d L)) e.1 e.2 f := by
    refine sum_weighted_kinetic_le_of_pairwiseDisjoint d stopped (fun q => q.2.sites) I
      hst_disj (fun q hq => (hstopped q hq).2.1.trans (Finset.filter_subset _ _))
      (w := fun x y => max (Real.sin (ϑ x) ^ 2) (Real.sin (ϑ y) ^ 2))
      (fun _ _ => le_max_of_le_left (sq_nonneg _))
      (fun q => (1 / 64 : ℝ) * ((1 / 2 : ℝ) ^ q.1) ^ 6) ?_ f
    intro q hq x hx _ _
    have hxI : x ∈ I := (Finset.mem_filter.mp ((hstopped q hq).2.1 hx)).1
    have hc_lo := ((hstopped q hq).2.2.2 x hx).1
    have hsin_lo : (1 / 64 : ℝ) * ((1 / 2 : ℝ) ^ q.1) ^ 6 ≤ Real.sin (ϑ x) ^ 2 := by
      have hth_eq : ϑ x = cutoffProfile (scaledDist R S x) := ite_eq_left hxI
      rw [hth_eq]
      have h1 := pow_le_pow_left₀ (by positivity) hc_lo 6
      have h2 := clamp01_pow_six_le_sin_sq (scaledDist R S x)
      have h64 : ((1 / 2 : ℝ) ^ (q.1 + 1)) ^ 6 = (1 / 64 : ℝ) * ((1 / 2 : ℝ) ^ q.1) ^ 6 := by
        rw [pow_succ]; ring
      linarith
    exact hsin_lo.trans (le_max_left _ _)
  have hst_pow4 := stopped_pow_four_sum_le_lostSites d (p := p_exp) hR0 hk₀_hi hst_disj
    (fun q hq => (hstopped q hq).2.1)
    (fun q hq j => ⟨((hstopped q hq).2.2.1 j).1, ((hstopped q hq).2.2.1 j).2.2⟩)
    (fun q hq => (hstopped q hq).1)
  have hs := Finset.sum_le_sum hstopped_each
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  have hm1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hst_pow4 hC_br_pos.le) (nsq_nonneg_of_normed f)
  have hm2 := mul_le_mul_of_nonneg_left hst_gain (by positivity : (0 : ℝ) ≤ R ^ 2 / 2)
  unfold vol
  linarith

omit [InnerProductSpace ℝ H] in
private lemma removeHoles_rem_cost_le
    {R m m_max : ℝ} (hR_ge : 1024 ≤ R) (hm : m ≤ m_max)
    {p_exp k₀ : ℕ} (hp4 : 4 ≤ p_exp)
    (hp_R : 64 * (2 : ℝ) ^ p_exp ≤ R)
    (hk₀_hi : (1 / 2 : ℝ) ^ p_exp * R < (2 ^ (k₀ + 1) : ℝ))
    {S I : Finset (Sites d L)} (hSne : S.Nonempty)
    {remBoxes : Finset (TorBox d.toNat L)}
    (hrm_disj : (remBoxes : Set (TorBox d.toNat L)).PairwiseDisjoint TorBox.sites)
    (hrm_sub : ∀ B ∈ remBoxes, B.sites ⊆ I)
    (hrem : ∀ B ∈ remBoxes,
      (∀ j, 1 ≤ B.side j ∧ B.side j ≤ 2 ∧ B.side j ≤ L) ∧
      ∃ x₀ ∈ B.sites, clamp01 (4 - scaledDist R S x₀) < (1 / 2 : ℝ) ^ (k₀ + 1))
    (f : TJConf (Sites d L) → H) :
    let ϑ := thetaS d R S I
    let A_p : ℝ := 16 * (2 : ℝ) ^ p_exp
    let C_br : ℝ := 12000 * (d.toNat : ℝ) + 64 * max 0 m_max
    let C_rem : ℝ := C_br * (2 * A_p) ^ 4 *
      ((2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) * (5 * A_p))
    (∑ B ∈ remBoxes, ∑ z ∈ B.sites,
        (2 * R ^ 2 * upGradSq d L I ϑ z + m * Real.sin (ϑ z) ^ 2) * Exclusion.siteWt f z) ≤
      (C_rem / R ^ 2) * ((unitCubesMeeting d L R S).card : ℝ) * nsq f := by
  intro ϑ A_p C_br C_rem
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have h2p_ge : (16 : ℝ) ≤ (2 : ℝ) ^ p_exp :=
    (show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) hp4
  let m' := max 0 m_max
  have hm'0 : 0 ≤ m' := le_max_left 0 m_max
  have hm' : m ≤ m' := hm.trans (le_max_right 0 m_max)
  have hC_br_pos : 0 < C_br := by
    have : 1 ≤ d.toNat := by cases d <;> decide
    dsimp [C_br]; positivity
  let br (z : Sites d L) : ℝ := 2 * R ^ 2 * upGradSq d L I ϑ z + m * Real.sin (ϑ z) ^ 2
  let ε : ℝ := 1 / R
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hAp_ε : A_p * ε ≤ 1 / 4 := by
    dsimp only [A_p, ε]
    rw [mul_one_div, div_le_iff₀ hR0]
    linarith
  let remActive := remBoxes.filter fun B => ∃ x₁ ∈ B.sites, scaledDist R S x₁ < 4 + ε
  have hrem_inactive : ∀ B ∈ remBoxes, B ∉ remActive →
      (∑ z ∈ B.sites, br z * Exclusion.siteWt f z) = 0 := by
    intro B hB hnot
    refine Finset.sum_eq_zero fun z hz => ?_
    have hvz : 4 + ε ≤ scaledDist R S z := by
      by_contra hlt
      exact hnot (Finset.mem_filter.mpr ⟨hB, z, hz, lt_of_not_ge hlt⟩)
    have hθz : ϑ z = 0 := by
      dsimp only [ϑ]; unfold thetaS
      split_ifs
      · exact cutoffProfile_of_four_le (by linarith)
      · rfl
    have hg0 : upGradSq d L I ϑ z = 0 := by
      unfold upGradSq
      refine Finset.sum_eq_zero fun y hyI => ?_
      by_cases hcond : (torusGraph d.toNat L).Adj z y ∧ ϑ z ≤ ϑ y
      · have hd1 : (torusMaxDist z y : ℝ) ≤ 1 := by
          exact_mod_cast torusMaxDist_le_one_of_adj_removal hcond.1
        have hdiff := (abs_scaledDist_sub_le hR0 S z y).trans
          (div_le_div_of_nonneg_right hd1 hR0.le)
        have hvy : 4 ≤ scaledDist R S y := by
          dsimp [ε] at hvz
          linarith [(abs_le.mp hdiff).2]
        have hθy : ϑ y = 0 := (ite_eq_left hyI).trans (cutoffProfile_of_four_le hvy)
        simp [hcond, hθz, hθy]
      · exact ite_eq_right hcond
    dsimp only [br]
    rw [hg0, hθz, Real.sin_zero]
    ring
  have hrem_split :
      (∑ B ∈ remBoxes, ∑ z ∈ B.sites, br z * Exclusion.siteWt f z) =
        ∑ B ∈ remActive, ∑ z ∈ B.sites, br z * Exclusion.siteWt f z := by
    rw [← Finset.sum_filter_add_sum_filter_not remBoxes
      (fun B => ∃ x₁ ∈ B.sites, scaledDist R S x₁ < 4 + ε)]
    have h0 : (∑ B ∈ remBoxes.filter (fun B => ¬ ∃ x₁ ∈ B.sites, scaledDist R S x₁ < 4 + ε),
        ∑ z ∈ B.sites, br z * Exclusion.siteWt f z) = 0 :=
      Finset.sum_eq_zero fun B hB => hrem_inactive B (Finset.mem_filter.mp hB).1
        (fun h => (Finset.mem_filter.mp hB).2 (Finset.mem_filter.mp h).2)
    rw [h0, add_zero]
  have hactive_site : ∀ B ∈ remActive, ∀ z ∈ B.sites,
      ((4 - A_p * ε) * R ≤ (siteDist S z : ℝ) ∧ (siteDist S z : ℝ) ≤ (4 + A_p * ε) * R) ∧
      br z ≤ C_br * (2 * A_p) ^ 4 * ε ^ 4 := by
    intro B hBa z hz
    obtain ⟨hB, x₁, hx₁, hv₁_lt⟩ := Finset.mem_filter.mp hBa
    obtain ⟨hB_side, x₀, hx₀, hx₀_clamp⟩ := hrem B hB
    have hdiam_B : ∀ u ∈ B.sites, ∀ w ∈ B.sites,
        |scaledDist R S u - scaledDist R S w| ≤ 16 * ε := by
      intro u hu w hw
      have hd := B.torusMaxDist_le (fun j => (hB_side j).2.1) hu hw
      refine (abs_scaledDist_sub_le hR0 S u w).trans ?_
      have hdR : (torusMaxDist u w : ℝ) ≤ 16 := by
        have : torusMaxDist u w ≤ 16 := hd.trans (by norm_num)
        exact_mod_cast this
      simpa only [ε, mul_one_div] using div_le_div_of_nonneg_right hdR hR0.le
    have hstep_bound : (1 / 2 : ℝ) ^ (k₀ + 1) ≤ (1 / 2 : ℝ) * A_p * ε := by
      have hinv1 : (2 : ℝ) ^ (k₀ + 1) * (1 / 2 : ℝ) ^ (k₀ + 1) = 1 := by
        rw [← mul_pow]; norm_num
      have h1 : (1 / 2 : ℝ) ^ p_exp * (R * (1 / 2 : ℝ) ^ (k₀ + 1)) ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_right hk₀_hi.le
          (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k₀ + 1))
        rwa [hinv1, mul_assoc] at hm
      have hinv2 : (2 : ℝ) ^ p_exp * (1 / 2 : ℝ) ^ p_exp = 1 := by rw [← mul_pow]; norm_num
      have h2 : R * (1 / 2 : ℝ) ^ (k₀ + 1) ≤ (2 : ℝ) ^ p_exp := by
        have hm := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ p_exp)
        rwa [← mul_assoc, hinv2, one_mul, mul_one] at hm
      rw [show (1 / 2 : ℝ) * A_p * ε = 8 * (2 : ℝ) ^ p_exp / R by
        dsimp only [A_p, ε]; ring]
      exact (le_div_iff₀ hR0).mpr (by linarith)
    have hAp_pos : 0 < A_p := by dsimp [A_p]; positivity
    have hx₀_lt : 4 - scaledDist R S x₀ < (1 / 2 : ℝ) * A_p * ε := by
      have hc_lt := hx₀_clamp.trans_le hstep_bound
      have hpos_rhs : 0 < (1 / 2 : ℝ) * A_p * ε := by positivity
      have hlt1 : (1 / 2 : ℝ) * A_p * ε < 1 := by linarith
      by_contra hge
      have hnn : 0 ≤ 4 - scaledDist R S x₀ := by linarith
      have hc_ge : (1 / 2 : ℝ) * A_p * ε ≤ clamp01 (4 - scaledDist R S x₀) := by
        rcases le_total (4 - scaledDist R S x₀) 1 with h1 | h1
        · rw [clamp01_of_mem_Icc hnn h1]; linarith
        · rw [clamp01_of_one_le h1]; linarith
      linarith
    have h16_halfAp : (16 : ℝ) ≤ (1 / 2 : ℝ) * A_p := by dsimp [A_p]; linarith
    have hd0 := hdiam_B z hz x₀ hx₀
    have hd1 := hdiam_B z hz x₁ hx₁
    have hv_lo : 4 - A_p * ε ≤ scaledDist R S z := by
      nlinarith [(abs_le.mp hd0).1, hx₀_lt, h16_halfAp, hε_pos]
    have hv_hi : scaledDist R S z < 4 + 17 * ε := by
      linarith [(abs_le.mp hd1).2, hv₁_lt]
    have hc_hi : clamp01 (4 - scaledDist R S z) ≤ A_p * ε := by
      rcases le_total (4 - scaledDist R S z) 0 with hnp | hnn
      · rw [clamp01_of_nonpos hnp]; positivity
      · rw [clamp01_of_mem_Icc hnn (by linarith)]; linarith
    have h17 : 17 * ε ≤ A_p * ε :=
      mul_le_mul_of_nonneg_right (by dsimp [A_p]; linarith) hε_pos.le
    have hshell : (4 - A_p * ε) * R ≤ (siteDist S z : ℝ) ∧
        (siteDist S z : ℝ) ≤ (4 + A_p * ε) * R := by
      have hv_lo' := hv_lo
      have hv_hi' := hv_hi
      rw [scaledDist_eq_div hSne] at hv_lo' hv_hi'
      exact ⟨(le_div_iff₀ hR0).mp hv_lo',
        ((div_lt_iff₀ hR0).mp (hv_hi'.trans_le (by linarith))).le⟩
    have hzI : z ∈ I := hrm_sub B hB hz
    have h1_Ap : 1 ≤ A_p := by dsimp [A_p]; linarith
    have hBmax : clamp01 (4 - scaledDist R S z) + 1 / R ≤ 2 * A_p * ε := by
      change clamp01 (4 - scaledDist R S z) + ε ≤ 2 * A_p * ε
      nlinarith
    have hgrad := upGradSq_thetaS_le d hR0 S I hzI hBmax
    have hgrad2 : 2 * R ^ 2 * upGradSq d L I ϑ z ≤
        12000 * (d.toNat : ℝ) * (2 * A_p) ^ 4 * ε ^ 4 := by
      have h144 : 144 * (d.toNat : ℝ) * (2 * A_p * ε) ^ 4 =
          144 * (d.toNat : ℝ) * (2 * A_p) ^ 4 * ε ^ 4 := by ring
      have hfac_nn : 0 ≤ (d.toNat : ℝ) * (2 * A_p) ^ 4 * ε ^ 4 := by positivity
      linarith [hgrad, h144, hfac_nn]
    have hsin_le : m * Real.sin (ϑ z) ^ 2 ≤ 64 * m' * (2 * A_p) ^ 4 * ε ^ 4 := by
      have hth_eq : ϑ z = cutoffProfile (scaledDist R S z) := ite_eq_left hzI
      have h1 : m * Real.sin (ϑ z) ^ 2 ≤ m' * Real.sin (ϑ z) ^ 2 :=
        mul_le_mul_of_nonneg_right hm' (sq_nonneg _)
      have h2 : Real.sin (ϑ z) ^ 2 ≤ 64 * (2 * A_p) ^ 4 * ε ^ 4 := by
        rw [hth_eq]
        have hs4 := sin_sq_cutoffProfile_le_pow_four (scaledDist R S z)
        have hpi4 : (Real.pi / 2) ^ 2 ≤ 4 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
        have hpow4 : (clamp01 (4 - scaledDist R S z)) ^ 4 ≤ (2 * A_p * ε) ^ 4 :=
          pow_le_pow_left₀ (clamp01_nonneg _) (by nlinarith) 4
        calc Real.sin (cutoffProfile (scaledDist R S z)) ^ 2
            ≤ 4 * (2 * A_p * ε) ^ 4 :=
              hs4.trans (mul_le_mul hpi4 hpow4 (pow_nonneg (clamp01_nonneg _) 4) (by norm_num))
          _ ≤ 64 * (2 * A_p) ^ 4 * ε ^ 4 := by
              have : 0 ≤ (2 * A_p) ^ 4 * ε ^ 4 := by positivity
              linarith [show 4 * (2 * A_p * ε) ^ 4 = 4 * ((2 * A_p) ^ 4 * ε ^ 4) by ring]
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 hm'0).trans_eq (by ring))
    exact ⟨hshell, by dsimp only [br, C_br, m']; linarith⟩
  let K₁ : ℕ := ⌊(4 - A_p * ε) * R⌋₊
  let K₂ : ℕ := ⌈(4 + A_p * ε) * R⌉₊
  have hK1_ge : unitSide R ≤ K₁ := by
    have h1 : 1 ≤ ⌈R⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hR0).ne'
    rw [show unitSide R = ⌈R⌉₊ from max_eq_right h1]
    have hceil_lt : (⌈R⌉₊ : ℝ) < R + 1 := Nat.ceil_lt_add_one hR0.le
    have h3R : 3 * R ≤ (4 - A_p * ε) * R :=
      mul_le_mul_of_nonneg_right (by linarith) hR0.le
    have hfloor_gt : (4 - A_p * ε) * R - 1 < (K₁ : ℝ) := Nat.sub_one_lt_floor _
    have hlt_nat : ⌈R⌉₊ < K₁ + 1 := by exact_mod_cast (by linarith : (⌈R⌉₊ : ℝ) < (K₁ : ℝ) + 1)
    omega
  have hAp_ε_nn : 0 ≤ A_p * ε := mul_nonneg (by dsimp [A_p]; positivity) hε_pos.le
  have hK12 : K₁ ≤ K₂ :=
    (Nat.floor_le_of_le (Nat.le_ceil _)).trans
      (Nat.ceil_mono (mul_le_mul_of_nonneg_right (by linarith) hR0.le))
  have hK2_5 : K₂ ≤ 5 * unitSide R := by
    refine Nat.ceil_le.mpr ?_
    push_cast
    calc (4 + A_p * ε) * R ≤ 5 * R := mul_le_mul_of_nonneg_right (by linarith) hR0.le
      _ ≤ 5 * (unitSide R : ℝ) := mul_le_mul_of_nonneg_left (le_unitSide R) (by norm_num)
  have hwidth : ((K₂ + 1 - K₁ : ℕ) : ℝ) ≤ 5 * A_p := by
    have hK2_lt : (K₂ : ℝ) < (4 + A_p * ε) * R + 1 :=
      Nat.ceil_lt_add_one (by dsimp [A_p]; positivity)
    have hK1_gt : (4 - A_p * ε) * R - 1 < (K₁ : ℝ) := Nat.sub_one_lt_floor _
    have heq : A_p * ε * R = A_p := by dsimp [ε]; field_simp [hR0.ne']
    have hAp_ge1 : (1 : ℝ) ≤ A_p := by dsimp [A_p]; linarith
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    linarith
  let Z_act := remActive.biUnion TorBox.sites
  let Shell_rem := Finset.univ.filter fun z : Sites d L =>
    S.Nonempty ∧ K₁ ≤ siteDist S z ∧ siteDist S z ≤ K₂
  have hZ_sub : Z_act ⊆ Shell_rem := by
    refine Finset.biUnion_subset.mpr fun B hBa z hz => ?_
    obtain ⟨hsd_lo, hsd_hi⟩ := (hactive_site B hBa z hz).1
    have hsd_K2 : siteDist S z ≤ K₂ := by
      have h := Nat.ceil_mono hsd_hi
      rwa [Nat.ceil_natCast] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSne,
      Nat.floor_le_of_le hsd_lo, hsd_K2⟩
  have hZ_card : (Z_act.card : ℝ) ≤
      ((unitCubesMeeting d L R S).card : ℝ) *
        ((2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) * (5 * A_p)) * R ^ (d.toNat - 1) := by
    have h1 : (Z_act.card : ℝ) ≤ (Shell_rem.card : ℝ) :=
      by exact_mod_cast Finset.card_le_card hZ_sub
    have h2 : (Shell_rem.card : ℝ) ≤
        ((unitCubesMeeting d L R S).card : ℝ) *
          ((2 : ℝ) ^ d.toNat * (24 * (unitSide R : ℝ) + 1) ^ (d.toNat - 1) *
            ((K₂ + 1 - K₁ : ℕ) : ℝ)) :=
      by exact_mod_cast card_torusShell_le d R hK1_ge hK12 hK2_5 S
    have h24q : 24 * (unitSide R : ℝ) + 1 ≤ 50 * R := by
      linarith [unitSide_le_two_mul hR1]
    have hpow50 : (24 * (unitSide R : ℝ) + 1) ^ (d.toNat - 1) ≤
        (50 : ℝ) ^ (d.toNat - 1) * R ^ (d.toNat - 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h24q _
    refine (h1.trans h2).trans ?_
    calc ((unitCubesMeeting d L R S).card : ℝ) *
          ((2 : ℝ) ^ d.toNat * (24 * (unitSide R : ℝ) + 1) ^ (d.toNat - 1) *
            ((K₂ + 1 - K₁ : ℕ) : ℝ))
        ≤ ((unitCubesMeeting d L R S).card : ℝ) *
            ((2 : ℝ) ^ d.toNat * ((50 : ℝ) ^ (d.toNat - 1) * R ^ (d.toNat - 1)) * (5 * A_p)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpow50 (by positivity))
            hwidth (Nat.cast_nonneg _) (by positivity)
      _ = ((unitCubesMeeting d L R S).card : ℝ) *
            ((2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) * (5 * A_p)) * R ^ (d.toNat - 1) := by
          ring
  have hdisj_act : (remActive : Set (TorBox d.toNat L)).PairwiseDisjoint TorBox.sites :=
    hrm_disj.subset (Finset.filter_subset _ _)
  rw [hrem_split, ← Finset.sum_biUnion hdisj_act]
  have hsite_le : ∀ z ∈ Z_act,
      br z * Exclusion.siteWt f z ≤ (C_br * (2 * A_p) ^ 4 * ε ^ 4) * nsq f := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨B, hBa, hzB⟩
    have hbr_z := (hactive_site B hBa z hzB).2
    calc br z * Exclusion.siteWt f z
        ≤ (C_br * (2 * A_p) ^ 4 * ε ^ 4) * Exclusion.siteWt f z :=
          mul_le_mul_of_nonneg_right hbr_z (siteWt_nonneg f z)
      _ ≤ (C_br * (2 * A_p) ^ 4 * ε ^ 4) * nsq f :=
          mul_le_mul_of_nonneg_left (siteWt_le_nsq f z) (by dsimp [A_p]; positivity)
  have hR_exp : R ^ (d.toNat - 1) * ε ^ 4 ≤ 1 / R ^ 2 := by
    dsimp only [ε]
    cases d with
    | d2 =>
      simp only [Dim.toNat]
      rw [show (2 - 1 : ℕ) = 1 by rfl, pow_one, one_div, inv_pow,
        show R * (R ^ 4)⁻¹ = (R ^ 3)⁻¹ by field_simp [hR0.ne'], one_div]
      exact inv_anti₀ (pow_pos hR0 2) (pow_le_pow_right₀ hR1 (by norm_num : 2 ≤ 3))
    | d3 =>
      simp only [Dim.toNat]
      rw [show (3 - 1 : ℕ) = 2 by rfl]
      exact le_of_eq (by field_simp [hR0.ne'])
  calc (∑ z ∈ Z_act, br z * Exclusion.siteWt f z)
      ≤ ∑ _z ∈ Z_act, (C_br * (2 * A_p) ^ 4 * ε ^ 4) * nsq f := Finset.sum_le_sum hsite_le
    _ = (Z_act.card : ℝ) * ((C_br * (2 * A_p) ^ 4 * ε ^ 4) * nsq f) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((unitCubesMeeting d L R S).card : ℝ) *
          ((2 : ℝ) ^ d.toNat * (50 : ℝ) ^ (d.toNat - 1) * (5 * A_p)) * R ^ (d.toNat - 1)) *
          ((C_br * (2 * A_p) ^ 4 * ε ^ 4) * nsq f) :=
        mul_le_mul_of_nonneg_right hZ_card
          (mul_nonneg (by dsimp [A_p]; positivity) (nsq_nonneg_of_normed f))
    _ = (C_rem * ((unitCubesMeeting d L R S).card : ℝ) * nsq f) *
          (R ^ (d.toNat - 1) * ε ^ 4) := by
        dsimp only [C_rem]; ring
    _ ≤ (C_rem * ((unitCubesMeeting d L R S).card : ℝ) * nsq f) * (1 / R ^ 2) :=
        mul_le_mul_of_nonneg_left hR_exp
          (mul_nonneg (mul_nonneg (by dsimp [C_rem, A_p]; positivity) (Nat.cast_nonneg _))
            (nsq_nonneg_of_normed f))
    _ = (C_rem / R ^ 2) * ((unitCubesMeeting d L R S).card : ℝ) * nsq f := by ring

/-- **Lemma 14.1** (`\label{g:lem:remove}`) for `surfaceEnergy`:
with constants `C = manyBodyLostConst d m_max` and `C' = manyBodyRemConst d m_max`
depending only on `(d, m_max)` (uniform in `L`, `R`, `S`, `I`, `σ₀`, `H`, and `f`),
whenever `m ≤ m_max`, `64 * 2 ^ p_exp ≤ R`, and `I` has a rectangular box decomposition
with sides at least `2 ^ (-p_exp) * R`, removing the holes near `S` inside `I` via
`fS = removeHoles (stdSign (Sites d L)) σ₀ (thetaS d R S I) f` satisfies
`surfaceEnergy d R m I fS ≤ surfaceEnergy d R m I f +`
`(C * vol d R (lostSites d R S I) + (C' / R ^ 2) * #S) * nsq f`. -/
theorem surfaceEnergy_removeHoles_chiS_le (d : Dim)
    {R m m_max : ℝ} (hm : m ≤ m_max)
    {q₀ : ℕ} {S I : Finset (Sites d L)}
    (decomp : BoxDecomposition d L q₀ I)
    (hR_large : 64 * (2 : ℝ) ^ (manyBodyWhitneyExp d m_max) ≤ R)
    (hq₀_R : (1 / 2 : ℝ) ^ (manyBodyWhitneyExp d m_max) * R ≤ (q₀ : ℝ))
    (σ₀ : Fin 2) (f : TJConf (Sites d L) → H) :
    surfaceEnergy d R m I (removeHoles (stdSign (Sites d L)) σ₀ (thetaS d R S I) f) ≤
      surfaceEnergy d R m I f +
        (manyBodyLostConst d m_max * vol d R (lostSites d R S I) +
          (manyBodyRemConst d m_max / R ^ 2) *
            ((unitCubesMeeting d L R S).card : ℝ)) * nsq f := by
  let p_exp := manyBodyWhitneyExp d m_max
  have hp4 : 4 ≤ p_exp := Nat.le_add_right 4 _
  have h2p_ge : (16 : ℝ) ≤ (2 : ℝ) ^ p_exp :=
    (show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) hp4
  have hR_large' : 64 * (2 : ℝ) ^ p_exp ≤ R := hR_large
  have hR_ge : 1024 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hR2 : 2 ≤ R := by linarith
  by_cases hSne : S.Nonempty
  · let m_top : ℕ := ⌊(1 / 2 : ℝ) ^ p_exp * R⌋₊
    have hm_top_pos : 1 ≤ m_top := by
      refine (Nat.one_le_floor_iff _).mpr ?_
      have hinv : (1 / 2 : ℝ) ^ p_exp * (2 : ℝ) ^ p_exp = 1 := by rw [← mul_pow]; norm_num
      nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p_exp by positivity]
    let k₀ : ℕ := Nat.log 2 m_top
    have hk₀_nat_lo : 2 ^ k₀ ≤ m_top := Nat.pow_log_le_self 2 (by omega)
    have hk₀_nat_hi : m_top < 2 ^ (k₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) m_top
    have hk₀_lo : (2 ^ k₀ : ℝ) ≤ (1 / 2 : ℝ) ^ p_exp * R := by
      calc (2 ^ k₀ : ℝ) ≤ (m_top : ℝ) := by exact_mod_cast hk₀_nat_lo
        _ ≤ (1 / 2 : ℝ) ^ p_exp * R := Nat.floor_le (by positivity)
    have hk₀_hi : (1 / 2 : ℝ) ^ p_exp * R < (2 ^ (k₀ + 1) : ℝ) := by
      have h1 : (1 / 2 : ℝ) ^ p_exp * R < (m_top : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2R : (m_top : ℝ) + 1 ≤ (2 ^ (k₀ + 1) : ℝ) := by exact_mod_cast hk₀_nat_hi
      linarith
    have h2k₀_q₀ : 2 ^ k₀ ≤ q₀ := hk₀_nat_lo.trans (Nat.floor_le_of_le hq₀_R)
    obtain ⟨stopped, remBoxes, hst_disj, hrm_disj, hst_rm_disj, hunion_all,
      hstopped, _, hrem⟩ := whitney_decomposition_exists d (k_min := 0) hp4 (Nat.zero_le k₀)
        hR2 hk₀_lo hk₀_hi S I (decomp.mono h2k₀_q₀)
    let ϑ := thetaS d R S I
    have hϑ : ∀ x ∈ I, 0 ≤ ϑ x ∧ ϑ x ≤ Real.pi / 2 := fun x _ => thetaS_mem_Icc d R S I x
    have hdisc := surfaceEnergy_removeHoles_le d hR0.le m I σ₀ ϑ hϑ f
    let br (z : Sites d L) : ℝ := 2 * R ^ 2 * upGradSq d L I ϑ z + m * Real.sin (ϑ z) ^ 2
    let C_br : ℝ := 12000 * (d.toNat : ℝ) + 64 * max 0 m_max
    let K_box : ℝ := 16 * (d.toNat : ℝ) * Exclusion.walkConst d.toNat 2
    have hsplit_I :
        (∑ z ∈ I, br z * Exclusion.siteWt f z) =
          (∑ q ∈ stopped, ∑ z ∈ q.2.sites, br z * Exclusion.siteWt f z) +
          (∑ B ∈ remBoxes, ∑ z ∈ B.sites, br z * Exclusion.siteWt f z) := by
      rw [← hunion_all, Finset.sum_union hst_rm_disj,
        Finset.sum_biUnion hst_disj, Finset.sum_biUnion hrm_disj]
    have hp_small : C_br * K_box * ((1 / 2 : ℝ) ^ p_exp) ^ 2 ≤ (1 / 2 : ℝ) * (1 / 64 : ℝ) := by
      have hp_ge : C_br * K_box * 128 ≤ (p_exp : ℝ) := by
        dsimp only [p_exp, manyBodyWhitneyExp, C_br, K_box]
        have h1 := Nat.le_ceil
          ((12000 * (d.toNat : ℝ) + 64 * max 0 m_max) *
            (16 * (d.toNat : ℝ) * Exclusion.walkConst d.toNat 2) * 128)
        push_cast
        linarith
      have hpow_ge : (p_exp : ℝ) ≤ (2 : ℝ) ^ p_exp := nat_cast_le_two_pow p_exp
      have hsq_le : ((1 / 2 : ℝ) ^ p_exp) ^ 2 ≤ ((2 : ℝ) ^ p_exp)⁻¹ := by
        have h0 : 0 ≤ (1 / 2 : ℝ) ^ p_exp := by positivity
        have h1 : (1 / 2 : ℝ) ^ p_exp ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        simpa [one_div, inv_pow] using (by nlinarith : ((1 / 2 : ℝ) ^ p_exp) ^ 2 ≤ (1 / 2 : ℝ) ^ p_exp)
      have hprod_le : C_br * K_box ≤ (2 : ℝ) ^ p_exp * (1 / 128 : ℝ) := by
        linarith [hp_ge.trans hpow_ge]
      calc C_br * K_box * ((1 / 2 : ℝ) ^ p_exp) ^ 2
          ≤ ((2 : ℝ) ^ p_exp * (1 / 128 : ℝ)) * ((2 : ℝ) ^ p_exp)⁻¹ :=
            mul_le_mul hprod_le hsq_le (sq_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) * (1 / 64 : ℝ) := by
            have hne : (2 : ℝ) ^ p_exp ≠ 0 := by positivity
            field_simp [hne]; ring
    have hstopped' : ∀ q ∈ stopped,
        q.1 ≤ k₀ ∧
        q.2.sites ⊆ lostSites d R S I ∧
        (∀ j, 2 ^ (k₀ - q.1) ≤ q.2.side j ∧ q.2.side j ≤ 2 ^ (k₀ - q.1 + 1) ∧ q.2.side j ≤ L) ∧
        ∀ x ∈ q.2.sites,
          (1 / 2 : ℝ) ^ (q.1 + 1) ≤ clamp01 (4 - scaledDist R S x) ∧
          clamp01 (4 - scaledDist R S x) ≤ 2 * (1 / 2 : ℝ) ^ q.1 := by
      intro q hq
      have h := hstopped q hq
      simpa only [Nat.sub_zero] using h
    have hrem' : ∀ B ∈ remBoxes,
        (∀ j, 1 ≤ B.side j ∧ B.side j ≤ 2 ∧ B.side j ≤ L) ∧
        ∃ x₀ ∈ B.sites, clamp01 (4 - scaledDist R S x₀) < (1 / 2 : ℝ) ^ (k₀ + 1) := by
      intro B hB
      have h := hrem B hB
      simpa only [pow_zero, Nat.zero_add, pow_one, Nat.sub_zero] using h
    have hstopped_total := removeHoles_stopped_cost_le hR0 hm hp4
      (by simpa using hk₀_lo) hk₀_hi hp_small hst_disj hstopped' f
    have hrm_sub : ∀ B ∈ remBoxes, B.sites ⊆ I := fun B hB => by
      rw [← hunion_all]
      exact (Finset.subset_biUnion_of_mem TorBox.sites hB).trans Finset.subset_union_right
    have hrem_total := removeHoles_rem_cost_le hR_ge hm hp4 hR_large' hk₀_hi
      hSne hrm_disj hrm_sub hrem' f
    change (∑ z ∈ I, br z * Exclusion.siteWt f z) = _ at hsplit_I
    rw [hsplit_I] at hdisc
    change (∑ q ∈ stopped, ∑ z ∈ q.2.sites, br z * Exclusion.siteWt f z) ≤
      manyBodyLostConst d m_max * vol d R (lostSites d R S I) * nsq f +
        (R ^ 2 / 2) * (∑ e ∈ bonds d L I,
          max (Real.sin (ϑ e.1) ^ 2) (Real.sin (ϑ e.2) ^ 2) *
            ordCost (stdSign (Sites d L)) e.1 e.2 f) at hstopped_total
    change (∑ B ∈ remBoxes, ∑ z ∈ B.sites, br z * Exclusion.siteWt f z) ≤
      (manyBodyRemConst d m_max / R ^ 2) *
        ((unitCubesMeeting d L R S).card : ℝ) * nsq f at hrem_total
    linarith [hdisc, hstopped_total, hrem_total]
  · have hemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    subst hemp
    rw [(removeHoles_chiS_empty d R m I I σ₀ f).2.2.2.1]
    have h1 : 0 ≤ manyBodyLostConst d m_max * vol d R (lostSites d R ∅ I) := by
      unfold manyBodyLostConst vol; positivity
    have h2 : 0 ≤ (manyBodyRemConst d m_max / R ^ 2) *
        ((unitCubesMeeting d L R ∅).card : ℝ) := by
      unfold manyBodyRemConst; positivity
    have hprod : 0 ≤ (manyBodyLostConst d m_max * vol d R (lostSites d R ∅ I) +
        (manyBodyRemConst d m_max / R ^ 2) * ((unitCubesMeeting d L R ∅).card : ℝ)) * nsq f :=
      mul_nonneg (add_nonneg h1 h2) (nsq_nonneg_of_normed f)
    linarith

/-- **Lemma 14.1** (`\label{g:lem:remove}`) for `localGrand`: identical estimate inside `I`. -/
theorem localGrand_removeHoles_chiS_le (d : Dim)
    {R m m_max : ℝ} (hm : m ≤ m_max)
    {q₀ : ℕ} {S I : Finset (Sites d L)}
    (decomp : BoxDecomposition d L q₀ I)
    (hR_large : 64 * (2 : ℝ) ^ (manyBodyWhitneyExp d m_max) ≤ R)
    (hq₀_R : (1 / 2 : ℝ) ^ (manyBodyWhitneyExp d m_max) * R ≤ (q₀ : ℝ))
    (σ₀ : Fin 2) (f : TJConf (Sites d L) → H) :
    localGrand d R m I (removeHoles (stdSign (Sites d L)) σ₀ (thetaS d R S I) f) ≤
      localGrand d R m I f +
        (manyBodyLostConst d m_max * vol d R (lostSites d R S I) +
          (manyBodyRemConst d m_max / R ^ 2) *
            ((unitCubesMeeting d L R S).card : ℝ)) * nsq f := by
  let fS := removeHoles (stdSign (Sites d L)) σ₀ (thetaS d R S I) f
  have hnsq : nsq fS = nsq f := nsq_removeHoles _ _ _ _
  have hdiff : localGrand d R m I fS - localGrand d R m I f =
      surfaceEnergy d R m I fS - surfaceEnergy d R m I f := by
    unfold localGrand surfaceEnergy
    rw [hnsq]
    ring
  have hsurf := surfaceEnergy_removeHoles_chiS_le d hm decomp hR_large hq₀_R σ₀ f (S := S)
  linarith

/-- **Full Lemma 14.1 specification** (`\label{g:lem:remove}`): for any `ε > 0`, there is a scale
threshold `R₀ ≥ 1` (depending only on `d`, `m_max`, `ε`) such that for all `R ≥ R₀`, every
torus size `L`, every region `I` decomposed into boxes of side at least `2 ^ (-p_exp) * R`,
every set `S`, and every state `f : TJConf (Sites d L) → H`, the hole-removed state
`fS = removeHoles (stdSign (Sites d L)) σ₀ (thetaS d R S I) f` satisfies:
1. exact norm preservation `nsq fS = nsq f`,
2. all holes in `{x ∈ I : scaledDist R S x ≤ 3}` are removed,
3. every nonzero purifying index `A` satisfies `A ⊆ lostSites d R S I`
   (with `A.card ≤ (lostSites d R S I).card`),
4. bounded lost volume `vol d R (lostSites d R S I) ≤ 18^d * #S`,
5. `surfaceEnergy d R m I fS ≤ surfaceEnergy d R m I f + (C * vol(lostSites) + ε * #S) * nsq f`,
6. `localGrand d R m I fS ≤ localGrand d R m I f + (C * vol(lostSites) + ε * #S) * nsq f`. -/
theorem removeHoles_chiS_spec (d : Dim) (m_max : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧
      ∀ {L : ℕ} [NeZero L] {H₀ : Type} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
        {R m : ℝ}, R₀ ≤ R → m ≤ m_max →
      ∀ {q₀ : ℕ} (S I : Finset (Sites d L)), BoxDecomposition d L q₀ I →
        (1 / 2 : ℝ) ^ (manyBodyWhitneyExp d m_max) * R ≤ (q₀ : ℝ) →
      ∀ (σ₀ : Fin 2) (f : TJConf (Sites d L) → H₀),
        let fS := removeHoles (stdSign (Sites d L)) σ₀ (thetaS d R S I) f
        nsq fS = nsq f ∧
        SuppOn (fun η => Disjoint (holes η) (I.filter fun x => scaledDist R S x ≤ 3)) fS ∧
        (∀ η A, fS η A ≠ 0 → A ⊆ lostSites d R S I ∧ A.card ≤ (lostSites d R S I).card) ∧
        vol d R (lostSites d R S I) ≤
          (18 : ℝ) ^ d.toNat * ((unitCubesMeeting d L R S).card : ℝ) ∧
        surfaceEnergy d R m I fS ≤
          surfaceEnergy d R m I f +
            (manyBodyLostConst d m_max * vol d R (lostSites d R S I) +
              ε * ((unitCubesMeeting d L R S).card : ℝ)) * nsq f ∧
        localGrand d R m I fS ≤
          localGrand d R m I f +
            (manyBodyLostConst d m_max * vol d R (lostSites d R S I) +
              ε * ((unitCubesMeeting d L R S).card : ℝ)) * nsq f := by
  let R₀ : ℝ := max (64 * (2 : ℝ) ^ (manyBodyWhitneyExp d m_max))
    (Real.sqrt (manyBodyRemConst d m_max / ε) + 1)
  have hR₀_ge1 : 1 ≤ R₀ := by
    have : (0 : ℝ) ≤ Real.sqrt (manyBodyRemConst d m_max / ε) := Real.sqrt_nonneg _
    exact (by linarith : (1 : ℝ) ≤ Real.sqrt (manyBodyRemConst d m_max / ε) + 1).trans
      (le_max_right _ _)
  refine ⟨R₀, hR₀_ge1, ?_⟩
  intro L _ H₀ _ _ R m hR hm q₀ S I decomp hq₀ σ₀ f
  have hR_large : 64 * (2 : ℝ) ^ (manyBodyWhitneyExp d m_max) ≤ R :=
    (le_max_left _ _).trans hR
  have hR1 : 1 ≤ R := hR₀_ge1.trans hR
  have hR0 : 0 < R := by linarith
  have hrem_eps : manyBodyRemConst d m_max / R ^ 2 ≤ ε := by
    have hC_nn : 0 ≤ manyBodyRemConst d m_max := by unfold manyBodyRemConst; positivity
    have hsqrt_le : Real.sqrt (manyBodyRemConst d m_max / ε) ≤ R := by
      have := (le_max_right _ _).trans hR
      linarith
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rw [Real.sq_sqrt (div_nonneg hC_nn hε.le), div_le_iff₀ hε] at hsq
    rw [div_le_iff₀ (sq_pos_of_pos hR0)]
    linarith
  have hsupp : SuppOn (fun η => Disjoint (holes η) (I.filter fun x => scaledDist R S x ≤ 3))
      (removeHoles (stdSign (Sites d L)) σ₀ (thetaS d R S I) f) := by
    refine suppOn_disjoint_of_removeHoles _ _ _ (fun w hw => ?_) f
    obtain ⟨hwI, hw3⟩ := Finset.mem_filter.mp hw
    exact chiS_eq_zero_of_le_three d R S I hwI hw3
  have hcardA : ∀ (η : TJConf (Sites d L)) (A : Finset (Sites d L)),
      removeHoles (stdSign (Sites d L)) σ₀ (thetaS d R S I) f η A ≠ 0 →
      A ⊆ lostSites d R S I ∧ A.card ≤ (lostSites d R S I).card := by
    intro η A hne
    refine card_removed_le_of_nonzero (U := lostSites d R S I) (fun z hz => ?_) hne
    rw [thetaS_eq_zero_of_notMem_lostSites d R S I hz, Real.sin_zero]
  have hvol : vol d R (lostSites d R S I) ≤
      (18 : ℝ) ^ d.toNat * ((unitCubesMeeting d L R S).card : ℝ) :=
    (lostSites_card_le_unitCubes d hR1 S I).2
  have hsurf := surfaceEnergy_removeHoles_chiS_le d hm decomp hR_large hq₀ σ₀ f (S := S)
  have hgrand := localGrand_removeHoles_chiS_le d hm decomp hR_large hq₀ σ₀ f (S := S)
  have hrem_mul : ((manyBodyRemConst d m_max / R ^ 2) *
        ((unitCubesMeeting d L R S).card : ℝ)) * nsq f ≤
      (ε * ((unitCubesMeeting d L R S).card : ℝ)) * nsq f :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hrem_eps (Nat.cast_nonneg _))
      (nsq_nonneg_of_normed f)
  exact ⟨nsq_removeHoles _ _ _ _, hsupp, hcardA, hvol,
    by linarith [hsurf, hrem_mul], by linarith [hgrand, hrem_mul]⟩

/-! ### Section 14.2 corollaries: boundary absorption, hot cubes, exterior & boundary bonds -/

/-- When every point of `S` lies within distance `unitSide R` of `I` (in particular when `S` lies
on `rim d I ∪ rim d Iᶜ`) and `3 * unitSide R ≤ q₀`, `#S` is controlled by `vol d R (lostSites)`
via `unitCubes_card_le_lostSites`, absorbing the `#S` remainder into `vol d R (lostSites)`. -/
theorem surfaceEnergy_removeHoles_boundary_le (d : Dim)
    {R m m_max : ℝ} (hm : m ≤ m_max)
    {q₀ : ℕ} {S I : Finset (Sites d L)}
    (decomp : BoxDecomposition d L q₀ I)
    (hR_large : 64 * (2 : ℝ) ^ (manyBodyWhitneyExp d m_max) ≤ R)
    (hq₀_R : (1 / 2 : ℝ) ^ (manyBodyWhitneyExp d m_max) * R ≤ (q₀ : ℝ))
    (hq₀_3 : 3 * unitSide R ≤ q₀)
    (hS_near : ∀ z ∈ S, ∃ w ∈ I, torusMaxDist z w ≤ unitSide R)
    (σ₀ : Fin 2) (f : TJConf (Sites d L) → H) :
    surfaceEnergy d R m I (removeHoles (stdSign (Sites d L)) σ₀ (thetaS d R S I) f) ≤
      surfaceEnergy d R m I f +
        (manyBodyLostConst d m_max + manyBodyRemConst d m_max * (16 : ℝ) ^ d.toNat) *
          vol d R (lostSites d R S I) * nsq f := by
  have hp4 : 4 ≤ manyBodyWhitneyExp d m_max := Nat.le_add_right 4 _
  have h2p_ge : (16 : ℝ) ≤ (2 : ℝ) ^ (manyBodyWhitneyExp d m_max) :=
    (show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) hp4
  have hR1 : 1 ≤ R := by linarith
  have h1 := surfaceEnergy_removeHoles_chiS_le d hm decomp hR_large hq₀_R σ₀ f (S := S)
  have huc : ((unitCubesMeeting d L R S).card : ℝ) ≤
      (16 : ℝ) ^ d.toNat * vol d R (lostSites d R S I) :=
    decomp.unitCubes_card_le_lostSites hR1 hq₀_3 hS_near
  have hR2_ge1 : (1 : ℝ) ≤ R ^ 2 := one_le_pow₀ hR1
  have hrem_le : manyBodyRemConst d m_max / R ^ 2 ≤ manyBodyRemConst d m_max :=
    div_le_self (by unfold manyBodyRemConst; positivity) hR2_ge1
  have hcomb : (manyBodyRemConst d m_max / R ^ 2) * ((unitCubesMeeting d L R S).card : ℝ) ≤
      (manyBodyRemConst d m_max * (16 : ℝ) ^ d.toNat) * vol d R (lostSites d R S I) := by
    calc (manyBodyRemConst d m_max / R ^ 2) * ((unitCubesMeeting d L R S).card : ℝ)
        ≤ manyBodyRemConst d m_max * ((16 : ℝ) ^ d.toNat * vol d R (lostSites d R S I)) :=
          mul_le_mul hrem_le huc (Nat.cast_nonneg _) (by unfold manyBodyRemConst; positivity)
      _ = (manyBodyRemConst d m_max * (16 : ℝ) ^ d.toNat) * vol d R (lostSites d R S I) := by ring
  have hmul := mul_le_mul_of_nonneg_right hcomb (nsq_nonneg_of_normed f)
  linarith

/-- Explicit constant `C_hot(d, m_max)` for the Section 14.2 hot-cubes hole-removal cost in `I`. -/
def hotCubesEnergyConst (d : Dim) (m_max : ℝ) : ℝ :=
  (manyBodyLostConst d m_max + manyBodyRemConst d m_max * (16 : ℝ) ^ d.toNat) *
    (18 * (62 : ℝ) ^ (d.toNat - 1))

/-- **Section 14.2 hot-cubes bound inside `I`** (`\label{g:lem:hot}`): when `S` consists of
boundary sites near `H_cubes` lying on at most `M_p` axis-aligned planes per hot cube of side
`q₁ = s₁ R` (`unitSide R ≤ q₁`), the energy change in `I` costs at most
`hotCubesEnergyConst d m_max * M_p * (q₁ / R)^(d - 1) * H_cubes.card * nsq f` (`C s₁² #H` in 3D). -/
theorem surfaceEnergy_removeHoles_hotCubes_le (d : Dim)
    {R m m_max : ℝ} (hm : m ≤ m_max)
    {q₀ q₁ M_p : ℕ} (hq₁ : unitSide R ≤ q₁)
    {H_cubes S I : Finset (Sites d L)}
    (decomp : BoxDecomposition d L q₀ I)
    (hR_large : 64 * (2 : ℝ) ^ (manyBodyWhitneyExp d m_max) ≤ R)
    (hq₀_R : (1 / 2 : ℝ) ^ (manyBodyWhitneyExp d m_max) * R ≤ (q₀ : ℝ))
    (hq₀_3 : 3 * unitSide R ≤ q₀)
    (hS_near : ∀ z ∈ S, ∃ w ∈ I, torusMaxDist z w ≤ unitSide R)
    (dir : Sites d L → Fin M_p → Fin d.toNat)
    (pos : Sites d L → Fin M_p → ZMod L)
    (hS_planes : ∀ z ∈ S, ∃ a ∈ H_cubes, ∃ k : Fin M_p,
      z (dir a k) = pos a k ∧
      ∀ j : Fin d.toNat, zmodNorm (z j - a j) ≤ q₁ + 10 * unitSide R)
    (σ₀ : Fin 2) (f : TJConf (Sites d L) → H) :
    surfaceEnergy d R m I (removeHoles (stdSign (Sites d L)) σ₀ (thetaS d R S I) f) ≤
      surfaceEnergy d R m I f +
        hotCubesEnergyConst d m_max * (M_p : ℝ) *
          ((q₁ : ℝ) / R) ^ (d.toNat - 1) * (H_cubes.card : ℝ) * nsq f := by
  have hp4 : 4 ≤ manyBodyWhitneyExp d m_max := Nat.le_add_right 4 _
  have h2p_ge : (16 : ℝ) ≤ (2 : ℝ) ^ (manyBodyWhitneyExp d m_max) :=
    (show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) hp4
  have hR1 : 1 ≤ R := by linarith
  have hbnd := surfaceEnergy_removeHoles_boundary_le d hm decomp hR_large hq₀_R hq₀_3 hS_near σ₀ f
  have hhot : vol d R (lostSites d R S I) ≤
      18 * (62 : ℝ) ^ (d.toNat - 1) * (M_p : ℝ) *
        ((q₁ : ℝ) / R) ^ (d.toNat - 1) * (H_cubes.card : ℝ) :=
    (lostSites_near_hotCubes_le d hR1 hq₁ H_cubes S I dir pos hS_planes).2
  have hC_nn : 0 ≤ manyBodyLostConst d m_max + manyBodyRemConst d m_max * (16 : ℝ) ^ d.toNat := by
    unfold manyBodyLostConst manyBodyRemConst; positivity
  have hm1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhot hC_nn)
    (nsq_nonneg_of_normed f)
  unfold hotCubesEnergyConst
  linarith

/-- Identical Section 14.2 hot-cubes bound for `localGrand` inside `I`. -/
theorem localGrand_removeHoles_hotCubes_le (d : Dim)
    {R m m_max : ℝ} (hm : m ≤ m_max)
    {q₀ q₁ M_p : ℕ} (hq₁ : unitSide R ≤ q₁)
    {H_cubes S I : Finset (Sites d L)}
    (decomp : BoxDecomposition d L q₀ I)
    (hR_large : 64 * (2 : ℝ) ^ (manyBodyWhitneyExp d m_max) ≤ R)
    (hq₀_R : (1 / 2 : ℝ) ^ (manyBodyWhitneyExp d m_max) * R ≤ (q₀ : ℝ))
    (hq₀_3 : 3 * unitSide R ≤ q₀)
    (hS_near : ∀ z ∈ S, ∃ w ∈ I, torusMaxDist z w ≤ unitSide R)
    (dir : Sites d L → Fin M_p → Fin d.toNat)
    (pos : Sites d L → Fin M_p → ZMod L)
    (hS_planes : ∀ z ∈ S, ∃ a ∈ H_cubes, ∃ k : Fin M_p,
      z (dir a k) = pos a k ∧
      ∀ j : Fin d.toNat, zmodNorm (z j - a j) ≤ q₁ + 10 * unitSide R)
    (σ₀ : Fin 2) (f : TJConf (Sites d L) → H) :
    localGrand d R m I (removeHoles (stdSign (Sites d L)) σ₀ (thetaS d R S I) f) ≤
      localGrand d R m I f +
        hotCubesEnergyConst d m_max * (M_p : ℝ) *
          ((q₁ : ℝ) / R) ^ (d.toNat - 1) * (H_cubes.card : ℝ) * nsq f := by
  let fS := removeHoles (stdSign (Sites d L)) σ₀ (thetaS d R S I) f
  have hnsq : nsq fS = nsq f := nsq_removeHoles _ _ _ _
  have hdiff : localGrand d R m I fS - localGrand d R m I f =
      surfaceEnergy d R m I fS - surfaceEnergy d R m I f := by
    unfold localGrand surfaceEnergy; rw [hnsq]; ring
  have hsurf := surfaceEnergy_removeHoles_hotCubes_le d hm hq₁ decomp hR_large hq₀_R hq₀_3
    hS_near dir pos hS_planes σ₀ f
  linarith

/-- Every point of `rim d I ∪ rim d Iᶜ` lies within torus distance `1 ≤ unitSide R` of `I`. -/
lemma near_I_of_subset_rim (d : Dim) (R : ℝ) {S I : Finset (Sites d L)}
    (hS : S ⊆ rim d I ∪ rim d Iᶜ) :
    ∀ z ∈ S, ∃ w ∈ I, torusMaxDist z w ≤ unitSide R := by
  intro z hz
  have hq1 : 1 ≤ unitSide R := le_max_left 1 _
  rcases Finset.mem_union.mp (hS hz) with h1 | h2
  · rcases Finset.mem_image.mp h1 with ⟨e, he, rfl⟩
    obtain ⟨hxI, _⟩ := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    exact ⟨e.1, hxI, by rw [torusMaxDist_self_removal]; omega⟩
  · rcases Finset.mem_image.mp h2 with ⟨e, he, rfl⟩
    obtain ⟨he_prod, hadj⟩ := Finset.mem_filter.mp he
    obtain ⟨_, hyI⟩ := Finset.mem_product.mp he_prod
    rw [compl_compl] at hyI
    exact ⟨e.2, hyI, (torusMaxDist_le_one_of_adj_removal hadj).trans hq1⟩

/-- Exact exterior invariance on any region `Y` disjoint from `I`: `thetaS d R S I` vanishes on `Y`,
so `removeHoles` leaves `occupation`, `kinetic`, `singlets`, `surfaceEnergy`, and `localGrand`
on `Y` unchanged. -/
theorem invariance_outside_I_removeHoles_chiS (d : Dim) (R m : ℝ)
    (S I Y : Finset (Sites d L)) (hdisj : Disjoint Y I)
    (σ₀ : Fin 2) (f : TJConf (Sites d L) → H) :
    let fS := removeHoles (stdSign (Sites d L)) σ₀ (thetaS d R S I) f
    occupation d Y fS = occupation d Y f ∧
    kinetic d Y fS = kinetic d Y f ∧
    singlets d Y fS = singlets d Y f ∧
    surfaceEnergy d R m Y fS = surfaceEnergy d R m Y f ∧
    localGrand d R m Y fS = localGrand d R m Y f :=
  invariance_outside_cutoff d R m Y σ₀ (thetaS d R S I)
    (fun _ hx => ite_eq_right (Finset.disjoint_left.mp hdisj hx)) f

/-- **Section 14.2 boundary-bond `ordCost` estimate** across `I` and `Iᶜ`:
for any `x ∈ I` and `y ∉ I`, because `thetaS d R S I y = 0 ≤ thetaS d R S I x`, both oriented
directions `(x, y)` and `(y, x)` incur cutoff error proportional solely to `Exclusion.siteWt f y`
(holes at the exterior site `y ∈ Iᶜ`, with zero interior-hole dependence). -/
theorem ordCost_boundary_removeHoles_chiS_le (d : Dim) (R : ℝ)
    (S I : Finset (Sites d L)) {x y : Sites d L} (hx : x ∈ I) (hy : y ∉ I)
    (σ₀ : Fin 2) (f : TJConf (Sites d L) → H) :
    let ϑ := thetaS d R S I
    let fS := removeHoles (stdSign (Sites d L)) σ₀ ϑ f
    ordCost (stdSign (Sites d L)) x y fS ≤
      (1 - 1 / 2 * Real.sin (ϑ x) ^ 2) * ordCost (stdSign (Sites d L)) x y f +
        (ϑ x) ^ 2 * Exclusion.siteWt f y ∧
    ordCost (stdSign (Sites d L)) y x fS ≤
      (1 - 1 / 2 * Real.sin (ϑ x) ^ 2) * ordCost (stdSign (Sites d L)) y x f +
        (ϑ x) ^ 2 * Exclusion.siteWt f y := by
  intro ϑ fS
  have hne : x ≠ y := fun h => hy (h ▸ hx)
  have hθy : ϑ y = 0 := ite_eq_right hy
  obtain ⟨hx0, hx1⟩ := thetaS_mem_Icc d R S I x
  obtain ⟨hy0, hy1⟩ := thetaS_mem_Icc d R S I y
  have hmax_xy : max (Real.sin (ϑ x) ^ 2) (Real.sin (ϑ y) ^ 2) = Real.sin (ϑ x) ^ 2 := by
    rw [hθy, Real.sin_zero, zero_pow (by norm_num)]
    exact max_eq_left (sq_nonneg _)
  have hmax_yx : max (Real.sin (ϑ y) ^ 2) (Real.sin (ϑ x) ^ 2) = Real.sin (ϑ x) ^ 2 := by
    rw [max_comm, hmax_xy]
  constructor
  · have h1 := ordCost_removeHoles_le (stdSign (Sites d L)) σ₀ ϑ f hne hx0 hx1 hy0 hy1
    have hylex : ϑ y ≤ ϑ x := hθy ▸ hx0
    rw [hmax_xy, ite_eq_left hylex, hθy, sub_zero] at h1
    exact h1
  · have h2 := ordCost_removeHoles_le (stdSign (Sites d L)) σ₀ ϑ f hne.symm hy0 hy1 hx0 hx1
    rw [hmax_yx] at h2
    by_cases hx_zero : ϑ x = 0
    · rw [hθy, hx_zero, sub_self, zero_pow (by norm_num), zero_mul, add_zero] at h2
      rw [hx_zero, zero_pow (by norm_num), zero_mul, add_zero]
      exact h2
    · have hnot : ¬ (ϑ x ≤ ϑ y) := by rw [hθy]; exact not_le.mpr (lt_of_le_of_ne hx0 (Ne.symm hx_zero))
      rw [ite_eq_right hnot, hθy, zero_sub, neg_sq] at h2
      exact h2

end Lemma14_1

/-! ### Isometric flattening to `EuclideanSpace ℂ (Finset V × κ)` for `WeakExchange.JointState` -/

section EuclideanPurification

/-- Real linear isometry flattening `RemovedAmp V (EuclideanSpace ℂ κ)` into
`EuclideanSpace ℂ (Finset V × κ)`. -/
def flattenRemovedEuclidean (V : Type*) [Fintype V] [DecidableEq V]
    (κ : Type*) [Fintype κ] :
    RemovedAmp V (EuclideanSpace ℂ κ) →ₗᵢ[ℝ] EuclideanSpace ℂ (Finset V × κ) where
  toFun v := WithLp.toLp 2 fun p : Finset V × κ => v p.1 p.2
  map_add' _ _ := by ext p; rfl
  map_smul' _ _ := by ext p; rfl
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp_rw [PiLp.norm_sq_eq_of_L2]
    exact Fintype.sum_prod_type fun p : Finset V × κ => ‖v p.1 p.2‖ ^ 2

/-- Hole removal on `WeakExchange.JointState` wavefunctions `TJConf V → EuclideanSpace ℂ κ`,
taking values in `EuclideanSpace ℂ (Finset V × κ)`. -/
def removeHolesEuclidean {V : Type*} [Fintype V] [DecidableEq V]
    {κ : Type*} [Fintype κ]
    (s : SignRule V) (σ₀ : Fin 2) (ϑ : V → ℝ)
    (Ψ : TJConf V → EuclideanSpace ℂ κ) (η : TJConf V) :
    EuclideanSpace ℂ (Finset V × κ) :=
  flattenRemovedEuclidean V κ (removeHoles s σ₀ ϑ Ψ η)

section LinearIsometryObservables

variable {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

lemma nsq_comp_linearIsometry {α : Type*} [Fintype α]
    (L_iso : H₁ →ₗᵢ[ℝ] H₂) (g : α → H₁) :
    nsq (fun x => L_iso (g x)) = nsq g := by
  unfold nsq
  exact Finset.sum_congr rfl fun x _ => by rw [L_iso.norm_map]

lemma suppOn_comp_linearIsometry {α : Type*}
    (L_iso : H₁ →ₗᵢ[ℝ] H₂) (P : α → Prop) (g : α → H₁) :
    SuppOn P (fun x => L_iso (g x)) ↔ SuppOn P g := by
  unfold SuppOn
  exact forall₂_congr fun x _ => map_eq_zero_iff L_iso L_iso.injective

lemma ordCost_comp_linearIsometry {V : Type*} [Fintype V] [DecidableEq V]
    (L_iso : H₁ →ₗᵢ[ℝ] H₂) (s : SignRule V) (x y : V) (g : TJConf V → H₁) :
    ordCost s x y (fun η => L_iso (g η)) = ordCost s x y g := by
  unfold ordCost
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases hx : η x = none
  · by_cases hy : η y = none
    · simp [hx, hy, L_iso.norm_map]
    · simp only [hx, hy, ite_true, ite_false]
      rw [← map_smul, ← map_sub, L_iso.norm_map]
  · simp [hx]

lemma qf_comp_linearIsometry {α : Type*} [Fintype α]
    (L_iso : H₁ →ₗᵢ[ℝ] H₂) (M : α → α → ℝ) (g : α → H₁) :
    qf M (fun x => L_iso (g x)) = qf M g := by
  unfold qf
  exact Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => by rw [L_iso.inner_map_map]

variable {d : Dim} {L : ℕ} [NeZero L]

lemma observables_comp_linearIsometry (L_iso : H₁ →ₗᵢ[ℝ] H₂)
    (R m : ℝ) (Y : Finset (Sites d L)) (g : TJConf (Sites d L) → H₁) :
    occupation d Y (fun η => L_iso (g η)) = occupation d Y g ∧
    kinetic d Y (fun η => L_iso (g η)) = kinetic d Y g ∧
    singlets d Y (fun η => L_iso (g η)) = singlets d Y g ∧
    surfaceEnergy d R m Y (fun η => L_iso (g η)) = surfaceEnergy d R m Y g ∧
    localGrand d R m Y (fun η => L_iso (g η)) = localGrand d R m Y g := by
  have hocc : occupation d Y (fun η => L_iso (g η)) = occupation d Y g := by
    unfold occupation
    exact Finset.sum_congr rfl fun η _ => by rw [L_iso.norm_map]
  have hkin : kinetic d Y (fun η => L_iso (g η)) = kinetic d Y g := by
    unfold kinetic
    exact Finset.sum_congr rfl fun e _ => ordCost_comp_linearIsometry L_iso _ e.1 e.2 g
  have hsng : singlets d Y (fun η => L_iso (g η)) = singlets d Y g := by
    unfold singlets
    congr 1
    exact Finset.sum_congr rfl fun e _ => qf_comp_linearIsometry L_iso _ g
  have hnsq := nsq_comp_linearIsometry L_iso g
  refine ⟨hocc, hkin, hsng, ?_, ?_⟩
  · unfold surfaceEnergy; rw [hkin, hocc, hsng, hnsq]
  · unfold localGrand; rw [hkin, hocc, hsng, hnsq]

end LinearIsometryObservables

/-- Exact equality of all local observables between `removeHolesEuclidean` and `removeHoles`. -/
theorem removeHolesEuclidean_observables_eq (d : Dim) {L : ℕ} [NeZero L]
    {κ : Type} [Fintype κ]
    (R m : ℝ) (Y : Finset (Sites d L))
    (σ₀ : Fin 2) (ϑ : Sites d L → ℝ)
    (Ψ : TJConf (Sites d L) → EuclideanSpace ℂ κ) :
    let Ψ_E := removeHolesEuclidean (stdSign (Sites d L)) σ₀ ϑ Ψ
    let Ψ_R := removeHoles (stdSign (Sites d L)) σ₀ ϑ Ψ
    nsq Ψ_E = nsq Ψ ∧
    occupation d Y Ψ_E = occupation d Y Ψ_R ∧
    kinetic d Y Ψ_E = kinetic d Y Ψ_R ∧
    singlets d Y Ψ_E = singlets d Y Ψ_R ∧
    surfaceEnergy d R m Y Ψ_E = surfaceEnergy d R m Y Ψ_R ∧
    localGrand d R m Y Ψ_E = localGrand d R m Y Ψ_R := by
  intro Ψ_E Ψ_R
  have hnsq : nsq Ψ_E = nsq Ψ :=
    (nsq_comp_linearIsometry (flattenRemovedEuclidean (Sites d L) κ) Ψ_R).trans
      (nsq_removeHoles _ _ _ _)
  exact ⟨hnsq, observables_comp_linearIsometry
    (flattenRemovedEuclidean (Sites d L) κ) R m Y Ψ_R⟩

/-- **Lemma 14.1** directly on `TJConf (Sites d L) → EuclideanSpace ℂ κ` wavefunctions. -/
theorem surfaceEnergy_removeHolesEuclidean_chiS_le (d : Dim) {L : ℕ} [NeZero L]
    {κ : Type} [Fintype κ]
    {R m m_max : ℝ} (hm : m ≤ m_max)
    {q₀ : ℕ} {S I : Finset (Sites d L)}
    (decomp : BoxDecomposition d L q₀ I)
    (hR_large : 64 * (2 : ℝ) ^ (manyBodyWhitneyExp d m_max) ≤ R)
    (hq₀_R : (1 / 2 : ℝ) ^ (manyBodyWhitneyExp d m_max) * R ≤ (q₀ : ℝ))
    (σ₀ : Fin 2) (Ψ : TJConf (Sites d L) → EuclideanSpace ℂ κ) :
    surfaceEnergy d R m I
        (removeHolesEuclidean (stdSign (Sites d L)) σ₀ (thetaS d R S I) Ψ) ≤
      surfaceEnergy d R m I Ψ +
        (manyBodyLostConst d m_max * vol d R (lostSites d R S I) +
          (manyBodyRemConst d m_max / R ^ 2) *
            ((unitCubesMeeting d L R S).card : ℝ)) * nsq Ψ := by
  rw [(removeHolesEuclidean_observables_eq d R m I σ₀ (thetaS d R S I) Ψ).2.2.2.2.1]
  exact surfaceEnergy_removeHoles_chiS_le d hm decomp hR_large hq₀_R σ₀ Ψ

/-- **Lemma 14.1** (`localGrand`) directly on `TJConf (Sites d L) → EuclideanSpace ℂ κ`. -/
theorem localGrand_removeHolesEuclidean_chiS_le (d : Dim) {L : ℕ} [NeZero L]
    {κ : Type} [Fintype κ]
    {R m m_max : ℝ} (hm : m ≤ m_max)
    {q₀ : ℕ} {S I : Finset (Sites d L)}
    (decomp : BoxDecomposition d L q₀ I)
    (hR_large : 64 * (2 : ℝ) ^ (manyBodyWhitneyExp d m_max) ≤ R)
    (hq₀_R : (1 / 2 : ℝ) ^ (manyBodyWhitneyExp d m_max) * R ≤ (q₀ : ℝ))
    (σ₀ : Fin 2) (Ψ : TJConf (Sites d L) → EuclideanSpace ℂ κ) :
    localGrand d R m I
        (removeHolesEuclidean (stdSign (Sites d L)) σ₀ (thetaS d R S I) Ψ) ≤
      localGrand d R m I Ψ +
        (manyBodyLostConst d m_max * vol d R (lostSites d R S I) +
          (manyBodyRemConst d m_max / R ^ 2) *
            ((unitCubesMeeting d L R S).card : ℝ)) * nsq Ψ := by
  rw [(removeHolesEuclidean_observables_eq d R m I σ₀ (thetaS d R S I) Ψ).2.2.2.2.2]
  exact localGrand_removeHoles_chiS_le d hm decomp hR_large hq₀_R σ₀ Ψ

end EuclideanPurification

end WeakExchange
