-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideHotWave2D
public import SquareTJ.WideFull2D
import Mathlib

/-!
# Single bonds of the hot trial state (`SquareTJ.WideHotEdge2D`)

Exact cost of the bonds through both surfaces and of the bonds close to the first surface.
At the surface the transfer is multiplication by the attenuated weight of equation (5.3).
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Wide.Hot

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.HotCubes WeakExchange.Crude
open WeakExchange.Whitney
open WeakExchange.JointHotCut (removed keep Output edge hops nearHops mass_eq pair_eq sum_removed
  cut inside_cut outer_cut cross_cut auxSign auxSign_sq insideAngle)
open SquareTJ SquareTJ.Statements2D SquareTJ.WideJoin2D SquareTJ.WideCells2D SquareTJ.WideFull2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesWideHotEdge2D {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

section ScaledBond

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

/-- Cost of one hop with the multiplier `c` inside, and `a` times the weight `t` outside. -/
def scaledBond (v : Spinor) (x : B) (y : E) (u : TJConf B → Fock E) (c a : ℝ) (t : ℂ) : ℝ :=
  c ^ 2 * sideWeight x u + a ^ 2 * outerWeight y t u - 2 * c * a * sideCross v t x y u

lemma outerWeight_scale (y : E) (a : ℝ) (t : ℂ) (u : TJConf B → Fock E) :
    outerWeight y ((a : ℂ) * t) u = a ^ 2 * outerWeight y t u := by
  simp only [outerWeight, Finset.mul_sum, mul_smul, norm_smul ((a : ℂ)), Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]

lemma sideCross_scale (v : Spinor) (x : B) (y : E) (a : ℝ) (t : ℂ) (u : TJConf B → Fock E) :
    sideCross v ((a : ℂ) * t) x y u = a * sideCross v t x y u := by
  unfold sideCross
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_smul, inner_smul_left, Complex.conj_ofReal, mul_left_comm, Complex.re_ofReal_mul]
  · rw [mul_zero]

lemma outerWeight_nonneg (y : E) (t : ℂ) (u : TJConf B → Fock E) : 0 ≤ outerWeight y t u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma outerWeight_le_one (y : E) {t : ℂ} (ht : ‖t‖ ≤ 1) (u : TJConf B → Fock E) :
    outerWeight y t u ≤ outerWeight y 1 u := by
  refine Finset.sum_le_sum fun b _ => ?_
  rw [norm_smul, norm_smul, norm_one, one_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) ht) 2

lemma crossCost_nonneg (v : Spinor) (hv : sq2 v = 1) (t : ℂ) (x : B) (y : E)
    (u : TJConf B → Fock E) : 0 ≤ crossCost v t x y u :=
  WeakExchange.JointHotCut.cross_nonneg u v hv x y t

lemma scaledBond_nonneg (v : Spinor) (hv : sq2 v = 1) (x : B) (y : E) (u : TJConf B → Fock E)
    (c a : ℝ) (t : ℂ) : 0 ≤ scaledBond v x y u c a t := by
  by_cases h : c = 0
  · simp only [scaledBond, h, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add, mul_zero, sub_zero]
    exact mul_nonneg (sq_nonneg _) (outerWeight_nonneg y t u)
  have he : scaledBond v x y u c a t = c ^ 2 * crossCost v (((a / c : ℝ) : ℂ) * t) x y u := by
    rw [scaledBond, crossCost, outerWeight_scale, sideCross_scale]
    field_simp
  rw [he]
  exact mul_nonneg (sq_nonneg _) (crossCost_nonneg v hv _ x y u)

/-- Comparison with the unmodified hop. The error contains only the exterior amplitude. -/
lemma scaledBond_le (v : Spinor) (hv : sq2 v = 1) (x : B) (y : E) (u : TJConf B → Fock E)
    {c : ℝ} (hc : c ^ 2 ≤ 1) (a : ℝ) (t : ℂ) :
    scaledBond v x y u c a t ≤
      2 * crossCost v t x y u + 2 * (a - c) ^ 2 * outerWeight y t u := by
  have h := scaledBond_nonneg v hv x y u c (2 * c - a) t
  have hk := mul_le_mul_of_nonneg_right hc (crossCost_nonneg v hv t x y u)
  unfold scaledBond at h ⊢
  unfold crossCost at hk ⊢
  linarith only [h, hk]

/-- Sum over the recorded removed holes. -/
theorem sum_cut_crossCost {p : Finset B → ℝ} (hp : ∀ A, p A * p A = 1) (σ : Fin 2) (θ : B → ℝ)
    (u : TJConf B → Fock E) (v : Spinor) (x : B) (y : E) (a : ℝ) (t : ℂ) :
    ∑ A, crossCost v ((a : ℂ) * t) x y (cut p σ θ u A) =
      scaledBond v x y u (Real.cos (θ x)) a t := by
  simp only [crossCost, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [inside_cut hp, outer_cut hp, cross_cut hp, outerWeight_scale, sideCross_scale, scaledBond]
  ring

end ScaledBond

variable {L : ℕ} [NeZero L] {R w ς ζ τ : ℝ} {kc : ℕ} {I J : Region .d2 L}
    {P P' : Finset (Region .d2 L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']
    {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}

lemma sum_removed_crossCost (s : Side I τ P ι κ) (R : ℝ) (S : Region .d2 L) (σ : Fin 2)
    (ω : ReadSpace I τ P ι) (v : Spinor) (x : ↥I) (y : ↥Iᶜ) (a : ℝ) (t : ℂ) :
    (∑ j, crossCost v ((a : ℂ) * t) x y ((removed s R S σ).f ω j)) =
      ∑ i, scaledBond v x y (s.f ω i) (globalChiS R S x.val) a t := by
  rw [sum_removed s R S σ ω (crossCost v ((a : ℂ) * t) x y)
    (by simp [crossCost, sideWeight, outerWeight, sideCross])]
  have he : Real.cos (insideAngle I R S x) = globalChiS R S x.val :=
    chiS_eq_globalChiS_of_mem_I R S I x.property
  simp_rw [sum_cut_crossCost (auxSign_sq I), he]

section Bonds

variable {K H : Type} [Fintype H] (G : WideGluing R w ς ζ kc s r K H) (S : Region .d2 L) (σ : Fin 2)
  (ω : ReadPair I J τ P P' ι ι') {e : Sites .d2 L × Sites .d2 L}

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
lemma spin_boundary (he : e ∈ boundary .d2 L I) :
    G.spin ω e.2 = sideWideSpin s ς ζ R ω.1 e.2 := by
  obtain ⟨hm, ha⟩ := Finset.mem_filter.mp he
  have ht := Finset.mem_product.mp hm
  have hd := depth_of_near G.hR (J := I) (x := e.2) (.inr ⟨e.1, ht.1, ha.symm⟩)
  exact G.first ω _ (boundary_snd_mem_layer_left G.separated he) (by linarith [G.hw])

set_option maxHeartbeats 1200000 in
/-- Both orientations of the hop through one bond of the first surface. -/
theorem trial_edge (he : e ∈ boundary .d2 L I) :
    let hm := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    edge (trial G S σ ω) e.1 e.2 = r.mass ω.2 *
      ∑ i, scaledBond (sideWideSpin s ς ζ R ω.1 e.2) ⟨e.1, hm.1⟩ ⟨e.2, hm.2⟩ (s.f ω.1 i)
        (globalChiS R S e.1) (globalChiS R S e.2) (sideWideMult s ς ζ R ω.1 e.2) := by
  intro hm
  have hL := boundary_snd_mem_layer_left G.separated he
  let y : ↥(layer I J) := ⟨e.2, hL⟩
  let z : ↥Iᶜ := ⟨e.2, hm.2⟩
  obtain ⟨hφ, hT⟩ := sideWide_pin s I J G.hς G.small G.hw G.hR ζ kc ω.1 e he hL
  have hz : e.2 ∉ G.free ω := fun h => one_ne_zero (hφ.symm.trans (G.vanish ω _ h).1)
  have hφ' : r.keep R w ω.2 e.2 = 0 := by
    nlinarith [G.budget ω e.2, sq_nonneg (G.weight ω e.2)]
  have hψ : G.weight ω e.2 = 0 := by
    nlinarith [G.budget ω e.2, sq_nonneg (r.keep R w ω.2 e.2)]
  rw [← sum_removed_crossCost s R S σ ω.1 (sideWideSpin s ς ζ R ω.1 e.2) ⟨e.1, hm.1⟩ z,
    ← spin_boundary G ω he]
  refine joint_boundary_first G.hd ((removed s R S σ).f ω.1) (r.f ω.2)
    (sideWideT_contraction s (X := layer I J) Finset.inter_subset_left ς ζ R G.divides ω.1)
    (sideWideT_contraction r (X := layer I J) Finset.inter_subset_right ς ζ R G.divides ω.2)
    (keep s R w S ω.1) (r.keep R w ω.2) (G.weight ω) (fun z _ => budget G S ω z)
    (G.positive ω) (G.bounded ω) (G.subset ω) (vanish G S ω) (G.unit ω)
    (fun x hx _ => G.norm ω x hx) ⟨e.1, hm.1⟩ y hz z
    ((globalChiS R S e.2 : ℂ) * sideWideMult s ς ζ R ω.1 e.2) ?_
  rintro ((a | a) | a)
  · rw [layerDefectIso_inl_inl_inl]
    simp [y, z, keep, hφ, hT, Subtype.ext_iff, mul_ite]
  · rw [layerDefectIso_inl_inl_inr]
    simp [y, hφ']
  · rw [layerDefectIso_inl_inr]
    simp [y, hψ]

set_option maxHeartbeats 800000 in
/-- The hopping through the second surface is not changed. -/
theorem second_trial :
    hops (boundary .d2 L J) (trial G S σ ω) =
      s.mass ω.1 * scaledBoundarySum (r.f ω.2) (G.spin ω) (sideWideMult r ς ζ R ω.2) := by
  rw [← mass_eq s R S σ ω.1]
  exact boundary_sum_second_scaled G.hd ((removed s R S σ).f ω.1) (r.f ω.2)
    (sideWideT_contraction s (X := layer I J) Finset.inter_subset_left ς ζ R G.divides ω.1)
    (sideWideT_contraction r (X := layer I J) Finset.inter_subset_right ς ζ R G.divides ω.2)
    (keep s R w S ω.1) (r.keep R w ω.2) (G.weight ω) (fun z _ => budget G S ω z)
    (G.positive ω) (G.bounded ω) (G.subset ω) (vanish G S ω) (G.unit ω)
    (fun x hx _ => G.norm ω x hx) G.separated
    (sideWide_pin r I J G.hς G.small G.hw G.hR ζ kc ω.2)

private lemma row_dist {α β : Type} [Fintype β] (A : Matrix α β ℂ) (u v : α) :
    ∑ t, ‖A u t - A v t‖ ^ 2 =
      ((A * Aᴴ) u u - (A * Aᴴ) u v - (A * Aᴴ) v u + (A * Aᴴ) v v).re := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [show A u t * star (A u t) - A u t * star (A v t) - A v t * star (A u t) +
      A v t * star (A v t) = (A u t - A v t) * star (A u t - A v t) by rw [star_sub]; ring]
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma pair_columns (s : Side I τ P ι κ) (ω : ReadSpace I τ P ι) (ς ζ R : ℝ) (kc : ℕ)
    (φ : Sites .d2 L → ℝ) (x y : Sites .d2 L) :
    (∑ j, ∑ t, ‖(scalarSiteDiag .d2 L φ * sideWideFiltered s ς ζ R kc ω) (y, j) t -
      (scalarSiteDiag .d2 L φ * sideWideFiltered s ς ζ R kc ω) (x, j) t‖ ^ 2) =
      wideExteriorPair I ς kc (wideRadius2D ς ζ R I) (labelSpinor Iᶜ s.cell ω.2) φ (s.f ω) x y := by
  simp only [sideWideFiltered_column]
  rw [Finset.sum_comm]
  simp only [Side.Column, Fintype.sum_prod_type, wideExteriorPair, sq2, Pi.sub_apply]

/-- An exterior bond depends on the state only through its mass and its measured pair. -/
theorem exteriorPair_removed (s : Side I τ P ι κ) (R' : ℝ) (S : Region .d2 L) (σ : Fin 2)
    (ω : ReadSpace I τ P ι) (ς ζ R : ℝ) (kc : ℕ) (φ : Sites .d2 L → ℝ) (x y : Sites .d2 L) :
    wideExteriorPair I ς kc (wideRadius2D ς ζ R I) (labelSpinor Iᶜ s.cell ω.2) φ
        ((removed s R' S σ).f ω) x y =
      wideExteriorPair I ς kc (wideRadius2D ς ζ R I) (labelSpinor Iᶜ s.cell ω.2) φ (s.f ω) x y := by
  let t := removed s R' S σ
  have he : sideWideNormalized t ς ζ R kc ω = sideWideNormalized s ς ζ R kc ω := by
    unfold sideWideNormalized
    rw [show t.pair ω = s.pair ω from pair_eq s R' S σ ω]
    rfl
  have hm : t.mass ω = s.mass ω := mass_eq s R' S σ ω
  let D := scalarSiteDiag .d2 L φ
  have hg : (D * sideWideFiltered t ς ζ R kc ω) * (D * sideWideFiltered t ς ζ R kc ω)ᴴ =
      (D * sideWideFiltered s ς ζ R kc ω) * (D * sideWideFiltered s ς ζ R kc ω)ᴴ := by
    rw [weighted_gram_left (sideWideFiltered_gram t ς ζ R kc ω) D,
      weighted_gram_left (sideWideFiltered_gram s ς ζ R kc ω) D, he, hm]
  refine (pair_columns t ω ς ζ R kc φ x y).symm.trans
    (Eq.trans ?_ (pair_columns s ω ς ζ R kc φ x y))
  refine Finset.sum_congr rfl fun j _ => ?_
  have hy := row_dist (D * sideWideFiltered t ς ζ R kc ω) (y, j) (x, j)
  rw [hg, ← row_dist] at hy
  exact hy

variable {Y : Region .d2 L}

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
lemma low_site {x : Sites .d2 L} (hx : x ∈ Iᶜ) (hd : depth R I x ≤ 1) :
    x ∈ layer I J ∧ s.keep R w ω.1 x = 1 ∧ r.keep R w ω.2 x = 0 ∧ G.weight ω x = 0 := by
  have hj : 2 * w ≤ depth R J x := by linarith [G.wide x, G.hw]
  refine ⟨mem_layer.mpr ⟨Finset.mem_compl.mp hx, ?_⟩,
    keepWeight_eq_one_of_le_one G.hw (s.bound ω.1 x).1.2 hd,
    retained_zero G.pos _ hj, ?_⟩
  · intro h
    have he : depth R J x = 0 := by simp [depth, torusDist_eq_zero_of_mem h]
    linarith [G.hw]
  · rw [WideGluing.weight, Side.sea, oneSideSeaWeight_eq_zero_of_le_w G.pos (hd.trans G.hw), zero_mul]

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
include G in
lemma low_bond (hz : 4 * ζ + 1 / R ≤ 1) (he : e ∈ nearSurfaceBonds .d2 L I Y (4 * ζ * R)) :
    e.1 ∈ Iᶜ ∧ e.2 ∈ Iᶜ ∧ e.1 ≠ e.2 ∧ depth R I e.1 ≤ 1 ∧ depth R I e.2 ≤ 1 := by
  obtain ⟨hb, ha⟩ := Finset.mem_filter.mp he
  obtain ⟨hm, hadj⟩ := Finset.mem_filter.mp hb
  have hr : 0 < R := zero_lt_one.trans_le G.hR
  have h₁ : depth R I e.1 ≤ 4 * ζ := (div_le_iff₀ hr).mpr (mem_crudeLayer_iff.mp ha).2.2
  obtain ⟨h₃, h₄⟩ := Finset.mem_product.mp hm
  exact ⟨h₃, h₄, hadj.ne, by linarith [show 0 < 1 / R by positivity],
    by linarith [depth_step (W := I) hr hadj.symm]⟩

set_option maxHeartbeats 1200000 in
/-- A bond close to the first surface receives only the amplitude of the first side. -/
theorem trial_near (hs : SectorMixture r.wave) (hz : 4 * ζ + 1 / R ≤ 1)
    (he : e ∈ nearSurfaceBonds .d2 L I Y (4 * ζ * R)) :
    edge (trial G S σ ω) e.1 e.2 = r.mass ω.2 *
      wideExteriorPair I ς kc (wideRadius2D ς ζ R I) (labelSpinor Iᶜ s.cell ω.1.2)
        (keep s R w S ω.1) (s.f ω.1) e.1 e.2 := by
  obtain ⟨ha, hb, hn, hx, hy⟩ := low_bond G hz he
  obtain ⟨hxL, _, hx', hx''⟩ := low_site G ω ha hx
  obtain ⟨hyL, _, hy', hy''⟩ := low_site G ω hb hy
  let x : ↥(layer I J) := ⟨e.1, hxL⟩
  let y : ↥(layer I J) := ⟨e.2, hyL⟩
  let F := (removed s R S σ).f ω.1
  have hsame (z) (h : z ∈ layer I J) (hne : keep s R w S ω.1 z ≠ 0) :
      G.spin ω z = wideSpin Iᶜ (wideRadius2D ς ζ R I) (labelSpinor Iᶜ s.cell ω.1.2) z :=
    G.first ω z h (lt_of_not_ge fun high => hne (by
      rw [keep, show s.keep R w ω.1 z = 0 from retained_zero G.pos _ high, zero_mul]))
  refine Eq.trans (jointWaveFixed_layer_bond G.hd F (readFock_mixture J r.cell r.wave hs ω.2)
    (sideWideT_contraction s (X := layer I J) Finset.inter_subset_left ς ζ R G.divides ω.1)
    (sideWideT_contraction r (X := layer I J) Finset.inter_subset_right ς ζ R G.divides ω.2)
    (keep s R w S ω.1) (r.keep R w ω.2) (G.weight ω) (fun z _ => budget G S ω z)
    (G.positive ω) (G.bounded ω) (G.subset ω) (vanish G S ω) (G.unit ω) (G.norm ω)
    (show x ≠ y from fun h => hn (congrArg Subtype.val h))) ?_
  have h₁ : channelPair (keep s R w S ω.1) (sideWideT s (layer I J) ς ζ R kc ω.1) (G.spin ω) F x y =
      wideExteriorPair I ς kc (wideRadius2D ς ζ R I) (labelSpinor Iᶜ s.cell ω.1.2)
        (keep s R w S ω.1) F e.1 e.2 := by
    simp only [sideWideT, channelPair, wideExteriorPair,
      modTexVec_wide_eq_wideWeightedG (I := I) (J := J) Finset.inter_subset_left ς kc
        (wideRadius2D ς ζ R I) (labelSpinor Iᶜ s.cell ω.1.2) (keep s R w S ω.1) hsame]
    rfl
  rw [h₁, exteriorPair_removed]
  simp [channelPair, modTexVec, seaPairForm, x, y, hx', hy', hx'', hy'', sq2, Side.mass]

end Bonds

end SquareTJ.Wide.Hot
