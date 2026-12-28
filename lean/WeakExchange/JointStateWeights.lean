-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Local
public import WeakExchange.OneBody
public import WeakExchange.Surface
public import WeakExchange.SingleSpin
public import WeakExchange.Cut
import Mathlib

/-!
# Layer geometry, cutoff weights, geodesic directions, and patched sea (Sections 13.1–13.2)

This module formalizes the geometric and one-body ingredients of Sections 13.1–13.2:

1. The layer `layer I I' = Iᶜ ∩ I'ᶜ` between two disjoint regions `I` and `I'` with no
   adjacent sites between `I` and `I'`, together with the exact decomposition of torus
   bond sums, `kinetic`, and `occupation` into `I`, `I'`, `layer I I'`, `boundary d L I`,
   and `boundary d L I'`.
2. The Section 13.2 cutoff profiles `phi1`, `nearCut`, `theta1`, `keepWeight` (`φ`),
   and `oneSideSeaWeight` (`ψ`), their support and boundary-value properties, the
   hole-free region vanishing `φ = ψ = 0`, and the exact quadratic budgets
   `φ² + ψ₁² ≤ 1` and `φ² + (ψ₁ ψ₂)² + φ'² ≤ 1` when `φ φ' = 0`.
3. Spherical geodesic interpolation `slerp` on `S²` and the Section 13.2 spin direction
   field `tildeNOneSide`, preserving unit Euclidean norm.
4. The scalar patched Fermi-sea operator `seaGamma0` on `↥ℒ` built from a real
   projection kernel `Γ_R`, proving `0 ≤ seaGamma0 ≤ 1` and the exact two-site kinetic
   energy and site-occupation identities matching `WeakExchange.SingleSpin.patchedSeaKernel`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace JointState

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Spin (ip)
open HubbardTexture (sq2)
open scoped BigOperators Matrix ComplexConjugate ComplexOrder

/-! ## Section 1: Layer geometry and exact torus bond/kinetic/occupation splits -/

section LayerGeometry

variable {d : Dim} {L : ℕ} [NeZero L]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The layer `ℒ = E ∩ E' = Λ \ (I ∪ I')` between two retained regions `I` and `I'`. -/
def layer (I I' : Region d L) : Region d L :=
  Iᶜ ∩ I'ᶜ

@[simp] lemma mem_layer {I I' : Region d L} {x : Sites d L} :
    x ∈ layer I I' ↔ x ∉ I ∧ x ∉ I' := by
  simp [layer]

lemma layer_comm (I I' : Region d L) : layer I I' = layer I' I :=
  Finset.inter_comm _ _

lemma disjoint_left_layer (I I' : Region d L) : Disjoint I (layer I I') := by
  rw [Finset.disjoint_left]
  intro x hxI hxl
  exact (mem_layer.mp hxl).1 hxI

lemma disjoint_right_layer (I I' : Region d L) : Disjoint I' (layer I I') := by
  rw [Finset.disjoint_left]
  intro x hxI' hxl
  exact (mem_layer.mp hxl).2 hxI'

lemma compl_left_eq_layer_union {I I' : Region d L} (hdisj : Disjoint I I') :
    Iᶜ = layer I I' ∪ I' := by
  ext x
  simp only [Finset.mem_compl, Finset.mem_union, mem_layer]
  constructor
  · intro hxI
    by_cases hxI' : x ∈ I'
    · exact Or.inr hxI'
    · exact Or.inl ⟨hxI, hxI'⟩
  · rintro (⟨hxI, _⟩ | hxI')
    · exact hxI
    · exact Finset.disjoint_right.mp hdisj hxI'

lemma compl_right_eq_layer_union {I I' : Region d L} (hdisj : Disjoint I I') :
    I'ᶜ = layer I I' ∪ I := by
  rw [layer_comm]
  exact compl_left_eq_layer_union hdisj.symm

lemma boundary_snd_mem_layer_left {I I' : Region d L}
    (hsep : ∀ x ∈ I, ∀ y ∈ I', ¬(torusGraph d.toNat L).Adj x y)
    {e : Sites d L × Sites d L} (he : e ∈ boundary d L I) :
    e.2 ∈ layer I I' := by
  rcases Finset.mem_filter.mp he with ⟨hprod, hadj⟩
  rcases Finset.mem_product.mp hprod with ⟨he1, he2⟩
  rw [Finset.mem_compl] at he2
  exact mem_layer.mpr ⟨he2, fun he2' => hsep e.1 he1 e.2 he2' hadj⟩

lemma boundary_snd_mem_layer_right {I I' : Region d L}
    (hsep : ∀ x ∈ I, ∀ y ∈ I', ¬(torusGraph d.toNat L).Adj x y)
    {e : Sites d L × Sites d L} (he : e ∈ boundary d L I') :
    e.2 ∈ layer I I' := by
  have hsep' : ∀ x ∈ I', ∀ y ∈ I, ¬(torusGraph d.toNat L).Adj x y :=
    fun x hx y hy hadj => hsep y hy x hx ((torusGraph d.toNat L).adj_comm x y |>.mp hadj)
  rw [layer_comm]
  exact boundary_snd_mem_layer_left hsep' he

/-- Exact decomposition of any sum over all oriented torus bonds into internal bonds of
`I`, `I'`, `layer I I'`, and the two oriented boundaries `boundary d L I` and `boundary d L I'`. -/
theorem bonds_univ_split_layer {I I' : Region d L}
    (hdisj : Disjoint I I')
    (hsep : ∀ x ∈ I, ∀ y ∈ I', ¬(torusGraph d.toNat L).Adj x y)
    (g : Sites d L × Sites d L → ℝ) :
    (∑ e ∈ bonds d L Finset.univ, g e) =
      (∑ e ∈ bonds d L I, g e) +
      (∑ e ∈ bonds d L I', g e) +
      (∑ e ∈ bonds d L (layer I I'), g e) +
      (∑ e ∈ boundary d L I, (g e + g e.swap)) +
      (∑ e ∈ boundary d L I', (g e + g e.swap)) := by
  let ℒ := layer I I'
  have hswap_bd : ∀ (Y : Region d L),
      (∑ e ∈ (Yᶜ ×ˢ Y).filter (fun e => (torusGraph d.toNat L).Adj e.1 e.2), g e) =
        ∑ e ∈ boundary d L Y, g e.swap := by
    intro Y
    have himg : (boundary d L Y).image Prod.swap =
        (Yᶜ ×ˢ Y).filter (fun e => (torusGraph d.toNat L).Adj e.1 e.2) := by
      ext ⟨x, y⟩
      have hs : (torusGraph d.toNat L).Adj y x ↔ (torusGraph d.toNat L).Adj x y :=
        (torusGraph d.toNat L).adj_comm y x
      simp [boundary, hs, and_comm]
    rw [← himg, Finset.sum_image]
    intro a _ b _ hab
    exact (Equiv.prodComm _ _).injective hab
  have hpart1 := (partition_bonds d I g).symm
  have hbd_compl_I : (∑ e ∈ boundary d L Iᶜ, g e) = ∑ e ∈ boundary d L I, g e.swap := by
    simpa [boundary] using hswap_bd I
  rw [hpart1, hbd_compl_I]
  have hIc_split : (∑ e ∈ bonds d L Iᶜ, g e) =
      (∑ e ∈ bonds d L I', g e) +
      (∑ e ∈ bonds d L ℒ, g e) +
      (∑ e ∈ boundary d L I', (g e + g e.swap)) := by
    have hIc : Iᶜ = I' ∪ ℒ := by
      rw [compl_left_eq_layer_union hdisj, Finset.union_comm]
    have hdI'ℒ : Disjoint I' ℒ := disjoint_right_layer I I'
    have hbdI' : boundary d L I' =
        (I' ×ˢ ℒ).filter (fun e => (torusGraph d.toNat L).Adj e.1 e.2) := by
      ext ⟨x, y⟩
      simp only [boundary, Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
      constructor
      · rintro ⟨⟨hxI', hyI'⟩, hadj⟩
        exact ⟨⟨hxI', mem_layer.mpr ⟨fun hxI => hsep y hxI x hxI'
          ((torusGraph d.toNat L).adj_comm x y |>.mp hadj), hyI'⟩⟩, hadj⟩
      · rintro ⟨⟨hxI', hyℒ⟩, hadj⟩
        exact ⟨⟨hxI', (mem_layer.mp hyℒ).2⟩, hadj⟩
    have hbdI'_rev : (∑ e ∈ (ℒ ×ˢ I').filter (fun e => (torusGraph d.toNat L).Adj e.1 e.2), g e) =
        ∑ e ∈ boundary d L I', g e.swap := by
      have heq : (ℒ ×ˢ I').filter (fun e => (torusGraph d.toNat L).Adj e.1 e.2) =
          (I'ᶜ ×ˢ I').filter (fun e => (torusGraph d.toNat L).Adj e.1 e.2) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
        constructor
        · rintro ⟨⟨hxℒ, hyI'⟩, hadj⟩
          exact ⟨⟨(mem_layer.mp hxℒ).2, hyI'⟩, hadj⟩
        · rintro ⟨⟨hxI', hyI'⟩, hadj⟩
          exact ⟨⟨mem_layer.mpr ⟨fun hxI => hsep x hxI y hyI' hadj, hxI'⟩, hyI'⟩, hadj⟩
      rw [heq, hswap_bd I']
    have hprod_union : Iᶜ ×ˢ Iᶜ = (I' ×ˢ I') ∪ ((ℒ ×ˢ ℒ) ∪ ((I' ×ˢ ℒ) ∪ (ℒ ×ˢ I'))) := by
      ext ⟨x, y⟩
      rw [hIc]
      simp only [Finset.mem_product, Finset.mem_union]
      tauto
    have hd1 : Disjoint (I' ×ˢ I') ((ℒ ×ˢ ℒ) ∪ ((I' ×ˢ ℒ) ∪ (ℒ ×ˢ I'))) := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_union] at h1 h2
      rcases h2 with h2 | h2 | h2
      · exact Finset.disjoint_left.mp hdI'ℒ h1.1 h2.1
      · exact Finset.disjoint_left.mp hdI'ℒ h1.2 h2.2
      · exact Finset.disjoint_left.mp hdI'ℒ h1.1 h2.1
    have hd2 : Disjoint (ℒ ×ˢ ℒ) ((I' ×ˢ ℒ) ∪ (ℒ ×ˢ I')) := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_union] at h1 h2
      rcases h2 with h2 | h2
      · exact Finset.disjoint_left.mp hdI'ℒ h2.1 h1.1
      · exact Finset.disjoint_left.mp hdI'ℒ h2.2 h1.2
    have hd3 : Disjoint (I' ×ˢ ℒ) (ℒ ×ˢ I') := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_product] at h1 h2
      exact Finset.disjoint_left.mp hdI'ℒ h1.1 h2.1
    have hd1_f : Disjoint ((I' ×ˢ I').filter fun e => (torusGraph d.toNat L).Adj e.1 e.2)
        (((ℒ ×ˢ ℒ) ∪ ((I' ×ˢ ℒ) ∪ (ℒ ×ˢ I'))).filter
          fun e => (torusGraph d.toNat L).Adj e.1 e.2) :=
      hd1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hd2_f : Disjoint ((ℒ ×ˢ ℒ).filter fun e => (torusGraph d.toNat L).Adj e.1 e.2)
        (((I' ×ˢ ℒ) ∪ (ℒ ×ˢ I')).filter fun e => (torusGraph d.toNat L).Adj e.1 e.2) :=
      hd2.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hd3_f : Disjoint ((I' ×ˢ ℒ).filter fun e => (torusGraph d.toNat L).Adj e.1 e.2)
        ((ℒ ×ˢ I').filter fun e => (torusGraph d.toNat L).Adj e.1 e.2) :=
      hd3.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    unfold bonds
    rw [hprod_union,
      Finset.filter_union, Finset.sum_union hd1_f,
      Finset.filter_union, Finset.sum_union hd2_f,
      Finset.filter_union, Finset.sum_union hd3_f,
      ← hbdI', hbdI'_rev, Finset.sum_add_distrib]
    ring
  rw [hIc_split]
  dsimp only [ℒ]
  simp only [Finset.sum_add_distrib]
  ring

/-- **Complement kinetic energy decomposition**:
the kinetic energy of all bonds not in `I` or `I'` equals `kinetic d (layer I I') f` plus the
oriented pair costs across `boundary d L I` and `boundary d L I'`. -/
theorem kinetic_compl_eq_layer_add_boundaries {I I' : Region d L}
    (hdisj : Disjoint I I')
    (hsep : ∀ x ∈ I, ∀ y ∈ I', ¬(torusGraph d.toNat L).Adj x y)
    (f : TJConf (Sites d L) → H) :
    kinetic d Finset.univ f - kinetic d I f - kinetic d I' f =
      kinetic d (layer I I') f +
      (∑ e ∈ boundary d L I, (ordCost (stdSign _) e.1 e.2 f + ordCost (stdSign _) e.2 e.1 f)) +
      (∑ e ∈ boundary d L I', (ordCost (stdSign _) e.1 e.2 f + ordCost (stdSign _) e.2 e.1 f)) := by
  unfold kinetic
  rw [bonds_univ_split_layer hdisj hsep (fun e => ordCost (stdSign _) e.1 e.2 f)]
  simp only [Prod.fst_swap, Prod.snd_swap]
  ring

omit [InnerProductSpace ℝ H] in
/-- **Three-region occupation decomposition**:
`occupation d Finset.univ f = occupation d I f + occupation d I' f + occupation d (layer I I') f`. -/
theorem occupation_univ_eq_add_layer {I I' : Region d L} (hdisj : Disjoint I I')
    (f : TJConf (Sites d L) → H) :
    occupation d Finset.univ f =
      occupation d I f + occupation d I' f + occupation d (layer I I') f := by
  rw [← occupation_cut d I f]
  have hIc : Iᶜ = I' ∪ layer I I' := by
    rw [compl_left_eq_layer_union hdisj, Finset.union_comm]
  have hd : Disjoint I' (layer I I') := disjoint_right_layer I I'
  have hocc_Ic : occupation d Iᶜ f = occupation d I' f + occupation d (layer I I') f := by
    unfold occupation
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [← add_mul, ← Nat.cast_add, hIc, Finset.inter_union_distrib_left,
      Finset.card_union_of_disjoint
        (hd.mono Finset.inter_subset_right Finset.inter_subset_right)]
  rw [hocc_Ic]
  ring

end LayerGeometry

/-! ## Section 2: Section 13.2 cutoff profiles and contraction inequalities -/

section Cutoffs

/-- Positive part `t_+ = max(0, t)`. -/
def posPart (t : ℝ) : ℝ := max 0 t

lemma posPart_nonneg (t : ℝ) : 0 ≤ posPart t := le_max_left 0 t

lemma posPart_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : posPart t = 0 :=
  max_eq_left ht

lemma posPart_eq_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) : posPart t = t :=
  max_eq_right ht

/-- Cosine profile `ϕ₁(u) = cos((π/2) min(1, (u/w - 1)_+))` of Section 13.2. -/
def phi1 (w u : ℝ) : ℝ :=
  Real.cos ((Real.pi / 2) * min 1 (posPart (u / w - 1)))

lemma phi1_nonneg (w u : ℝ) : 0 ≤ phi1 w u := by
  unfold phi1
  apply Real.cos_nonneg_of_mem_Icc
  have h0 : 0 ≤ min 1 (posPart (u / w - 1)) := le_min zero_le_one (posPart_nonneg _)
  have h1 : min 1 (posPart (u / w - 1)) ≤ 1 := min_le_left _ _
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  constructor <;> nlinarith

lemma phi1_le_one (w u : ℝ) : phi1 w u ≤ 1 :=
  Real.cos_le_one _

lemma phi1_sq_le_one (w u : ℝ) : (phi1 w u) ^ 2 ≤ 1 := by
  have h0 := phi1_nonneg w u
  have h1 := phi1_le_one w u
  nlinarith

lemma phi1_eq_one_of_le {w u : ℝ} (hw : 0 < w) (hu : u ≤ w) : phi1 w u = 1 := by
  unfold phi1
  have hdiv : u / w ≤ 1 := (div_le_one hw).mpr hu
  rw [posPart_eq_zero_of_nonpos (by linarith), min_eq_right zero_le_one, mul_zero, Real.cos_zero]

lemma phi1_eq_zero_of_ge {w u : ℝ} (hw : 0 < w) (hu : 2 * w ≤ u) : phi1 w u = 0 := by
  unfold phi1
  have hdiv : 2 ≤ u / w := (le_div_iff₀ hw).mpr hu
  have hpos : 1 ≤ posPart (u / w - 1) := by
    rw [posPart_eq_self_of_nonneg (by linarith)]
    linarith
  rw [min_eq_left hpos, mul_one, Real.cos_pi_div_two]

/-- Near-surface cutoff `j(u) = min(1, (2 - u)_+)` of Section 13.2. -/
def nearCut (u : ℝ) : ℝ :=
  min 1 (posPart (2 - u))

lemma nearCut_nonneg (u : ℝ) : 0 ≤ nearCut u :=
  le_min zero_le_one (posPart_nonneg _)

lemma nearCut_le_one (u : ℝ) : nearCut u ≤ 1 :=
  min_le_left _ _

lemma nearCut_eq_one_of_le {u : ℝ} (hu : u ≤ 1) : nearCut u = 1 := by
  unfold nearCut
  rw [posPart_eq_self_of_nonneg (by linarith)]
  exact min_eq_left (by linarith)

lemma nearCut_eq_zero_of_ge {u : ℝ} (hu : 2 ≤ u) : nearCut u = 0 := by
  unfold nearCut
  rw [posPart_eq_zero_of_nonpos (by linarith), min_eq_right zero_le_one]

/-- Unit-ramp cutoff `ϑ₁(t) = min(1, (t - 1)_+)` of Section 13.2 (`g(x) = ϑ₁(dist(x, 𝒩))`,
`g_p(x) = ϑ₁(w |n'(x) + p|)`). -/
def theta1 (t : ℝ) : ℝ :=
  min 1 (posPart (t - 1))

lemma theta1_nonneg (t : ℝ) : 0 ≤ theta1 t :=
  le_min zero_le_one (posPart_nonneg _)

lemma theta1_le_one (t : ℝ) : theta1 t ≤ 1 :=
  min_le_left _ _

lemma theta1_eq_zero_of_le {t : ℝ} (ht : t ≤ 1) : theta1 t = 0 := by
  unfold theta1
  rw [posPart_eq_zero_of_nonpos (by linarith), min_eq_right zero_le_one]

lemma theta1_eq_one_of_ge {t : ℝ} (ht : 2 ≤ t) : theta1 t = 1 := by
  unfold theta1
  rw [posPart_eq_self_of_nonneg (by linarith)]
  exact min_eq_left (by linarith)

/-- Kept-hole weight `φ = ϕ₁(u) max(g, j(u))` of Section 13.2. -/
def keepWeight (w u g : ℝ) : ℝ :=
  phi1 w u * max g (nearCut u)

/-- One-side Fermi-sea weight `ψ` of Section 13.2:
`(1 - ϕ₁(u)²)^{1/2} g g_p` for `u ≤ 4w` and `max(g g_p, min(1, u - 4w))` for `u > 4w`. -/
def oneSideSeaWeight (w u g gp : ℝ) : ℝ :=
  if u ≤ 4 * w then
    Real.sqrt (1 - (phi1 w u) ^ 2) * g * gp
  else
    max (g * gp) (min 1 (u - 4 * w))

lemma keepWeight_nonneg {w u g : ℝ} (hg : 0 ≤ g) : 0 ≤ keepWeight w u g :=
  mul_nonneg (phi1_nonneg w u) (le_max_of_le_left hg)

lemma keepWeight_le_one {w u g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) : keepWeight w u g ≤ 1 := by
  unfold keepWeight
  have hm : max g (nearCut u) ≤ 1 := max_le hg1 (nearCut_le_one u)
  have hm0 : 0 ≤ max g (nearCut u) := le_max_of_le_left hg0
  nlinarith [phi1_nonneg w u, phi1_le_one w u]

lemma keepWeight_eq_one_of_le_one {w u g : ℝ} (hw : 1 ≤ w) (hg1 : g ≤ 1) (hu : u ≤ 1) :
    keepWeight w u g = 1 := by
  unfold keepWeight
  rw [phi1_eq_one_of_le (by linarith) (hu.trans hw), nearCut_eq_one_of_le hu,
    max_eq_right hg1, mul_one]

lemma keepWeight_eq_zero_of_two_mul_le {w u g : ℝ} (hw : 0 < w) (hu : 2 * w ≤ u) :
    keepWeight w u g = 0 := by
  unfold keepWeight
  rw [phi1_eq_zero_of_ge hw hu, zero_mul]

lemma keepWeight_eq_zero_of_bad_ge_two {w u g : ℝ} (hg : g = 0) (hu : 2 ≤ u) :
    keepWeight w u g = 0 := by
  unfold keepWeight
  rw [hg, nearCut_eq_zero_of_ge hu, max_self, mul_zero]

lemma oneSideSeaWeight_nonneg {w u g gp : ℝ} (hg : 0 ≤ g) (hgp : 0 ≤ gp) :
    0 ≤ oneSideSeaWeight w u g gp := by
  unfold oneSideSeaWeight
  split_ifs
  · positivity
  · exact le_max_of_le_left (mul_nonneg hg hgp)

lemma oneSideSeaWeight_le_one {w u g gp : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hgp0 : 0 ≤ gp) (hgp1 : gp ≤ 1) :
    oneSideSeaWeight w u g gp ≤ 1 := by
  have hprod : g * gp ≤ 1 := by nlinarith
  unfold oneSideSeaWeight
  split_ifs
  · have hrt : Real.sqrt (1 - (phi1 w u) ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]
      linarith [sq_nonneg (phi1 w u)]
    have hrt0 : 0 ≤ Real.sqrt (1 - (phi1 w u) ^ 2) := Real.sqrt_nonneg _
    have hprod0 : 0 ≤ g * gp := mul_nonneg hg0 hgp0
    calc Real.sqrt (1 - (phi1 w u) ^ 2) * g * gp
        = Real.sqrt (1 - (phi1 w u) ^ 2) * (g * gp) := by ring
      _ ≤ 1 * 1 := mul_le_mul hrt hprod hprod0 zero_le_one
      _ = 1 := one_mul 1
  · exact max_le hprod (min_le_left 1 _)

lemma oneSideSeaWeight_eq_zero_of_le_w {w u g gp : ℝ} (hw : 0 < w) (hu : u ≤ w) :
    oneSideSeaWeight w u g gp = 0 := by
  unfold oneSideSeaWeight
  rw [ite_eq_left (by linarith : u ≤ 4 * w), phi1_eq_one_of_le hw hu]
  simp

lemma oneSideSeaWeight_eq_zero_of_bad_le_four_w {w u g gp : ℝ} (hg : g = 0) (hu : u ≤ 4 * w) :
    oneSideSeaWeight w u g gp = 0 := by
  unfold oneSideSeaWeight
  rw [ite_eq_left hu, hg, mul_zero, zero_mul]

lemma oneSideSeaWeight_eq_one_of_ge {w u g gp : ℝ}
    (hg1 : g ≤ 1) (hgp0 : 0 ≤ gp) (hgp1 : gp ≤ 1) (hu : 4 * w + 1 ≤ u) :
    oneSideSeaWeight w u g gp = 1 := by
  unfold oneSideSeaWeight
  rw [ite_eq_right (by linarith : ¬u ≤ 4 * w), min_eq_left (by linarith)]
  have hprod : g * gp ≤ 1 := by
    rcases le_or_gt 0 g with hg0 | hg_neg
    · nlinarith
    · nlinarith
  exact max_eq_right hprod

/-- **One-side quadratic budget of Section 13.2**: `φ² + ψ₁² ≤ 1`. -/
theorem keepWeight_sq_add_oneSideSeaWeight_sq_le_one
    {w u g gp : ℝ} (hw : 0 < w)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hgp0 : 0 ≤ gp) (hgp1 : gp ≤ 1) :
    (keepWeight w u g) ^ 2 + (oneSideSeaWeight w u g gp) ^ 2 ≤ 1 := by
  by_cases hu : u ≤ 4 * w
  · have hm0 : 0 ≤ max g (nearCut u) := le_max_of_le_left hg0
    have hm1 : max g (nearCut u) ≤ 1 := max_le hg1 (nearCut_le_one u)
    have hφ_le : keepWeight w u g ≤ phi1 w u := by
      unfold keepWeight
      nlinarith [phi1_nonneg w u]
    have hφ0 : 0 ≤ keepWeight w u g := keepWeight_nonneg hg0
    have hφ_sq : (keepWeight w u g) ^ 2 ≤ (phi1 w u) ^ 2 :=
      pow_le_pow_left₀ hφ0 hφ_le 2
    have hprod0 : 0 ≤ g * gp := mul_nonneg hg0 hgp0
    have hprod1 : g * gp ≤ 1 := by nlinarith
    have hψ_le : oneSideSeaWeight w u g gp ≤ Real.sqrt (1 - (phi1 w u) ^ 2) := by
      unfold oneSideSeaWeight
      rw [ite_eq_left hu, mul_assoc]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hprod1
    have hψ0 : 0 ≤ oneSideSeaWeight w u g gp := oneSideSeaWeight_nonneg hg0 hgp0
    have hψ_sq : (oneSideSeaWeight w u g gp) ^ 2 ≤ 1 - (phi1 w u) ^ 2 := by
      calc (oneSideSeaWeight w u g gp) ^ 2
          ≤ (Real.sqrt (1 - (phi1 w u) ^ 2)) ^ 2 := pow_le_pow_left₀ hψ0 hψ_le 2
        _ = 1 - (phi1 w u) ^ 2 := Real.sq_sqrt (sub_nonneg.mpr (phi1_sq_le_one w u))
    linarith
  · push Not at hu
    rw [keepWeight_eq_zero_of_two_mul_le hw (by linarith)]
    have hψ0 := oneSideSeaWeight_nonneg (w := w) (u := u) hg0 hgp0
    have hψ1 := oneSideSeaWeight_le_one (w := w) (u := u) hg0 hg1 hgp0 hgp1
    nlinarith

/-- **Two-side quadratic budget of Section 13.3**:
when `φ * φ' = 0` and `ψ = ψ₁ * ψ₂`, `φ² + ψ² + φ'² ≤ 1`. -/
theorem joint_weights_sq_sum_le_one
    {w u g gp u' g' gp' : ℝ} (hw : 0 < w)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hgp0 : 0 ≤ gp) (hgp1 : gp ≤ 1)
    (hg'0 : 0 ≤ g') (hg'1 : g' ≤ 1) (hgp'0 : 0 ≤ gp') (hgp'1 : gp' ≤ 1)
    (hdisj : keepWeight w u g * keepWeight w u' g' = 0) :
    (keepWeight w u g) ^ 2 +
      (oneSideSeaWeight w u g gp * oneSideSeaWeight w u' g' gp') ^ 2 +
      (keepWeight w u' g') ^ 2 ≤ 1 := by
  rcases mul_eq_zero.mp hdisj with h0 | h0'
  · rw [h0]
    have hψ1_0 := oneSideSeaWeight_nonneg (w := w) (u := u) hg0 hgp0
    have hψ1_1 := oneSideSeaWeight_le_one (w := w) (u := u) hg0 hg1 hgp0 hgp1
    have hψ1_sq : (oneSideSeaWeight w u g gp) ^ 2 ≤ 1 := by nlinarith
    have h2 := keepWeight_sq_add_oneSideSeaWeight_sq_le_one (w := w) (u := u')
      hw hg'0 hg'1 hgp'0 hgp'1
    rw [mul_pow]
    nlinarith [sq_nonneg (oneSideSeaWeight w u' g' gp')]
  · rw [h0']
    have hψ2_0 := oneSideSeaWeight_nonneg (w := w) (u := u') hg'0 hgp'0
    have hψ2_1 := oneSideSeaWeight_le_one (w := w) (u := u') hg'0 hg'1 hgp'0 hgp'1
    have hψ2_sq : (oneSideSeaWeight w u' g' gp') ^ 2 ≤ 1 := by nlinarith
    have h1 := keepWeight_sq_add_oneSideSeaWeight_sq_le_one (w := w) (u := u)
      hw hg0 hg1 hgp0 hgp1
    rw [mul_pow]
    nlinarith [sq_nonneg (oneSideSeaWeight w u g gp)]

end Cutoffs

/-! ## Section 3: Spherical geodesic interpolation `slerp` and `tildeNOneSide` -/

section GeodesicDirections

/-- Shortest-arc spherical interpolation `y_θ` on `S²` from `p` (`θ = 0`) to `y` (`θ = 1`). -/
def slerp (p y : Fin 3 → ℝ) (θ : ℝ) : Fin 3 → ℝ :=
  let c := ∑ a : Fin 3, p a * y a
  if 1 ≤ c then p
  else
    let α := Real.arccos c
    fun a =>
      (Real.sin ((1 - θ) * α) / Real.sin α) * p a +
        (Real.sin (θ * α) / Real.sin α) * y a

lemma slerp_zero {p y : Fin 3 → ℝ}
    (hp : ∑ a : Fin 3, p a ^ 2 = 1) (hy : ∑ a : Fin 3, y a ^ 2 = 1)
    (hnot_anti : 0 < ∑ a : Fin 3, (y a + p a) ^ 2) :
    slerp p y 0 = p := by
  unfold slerp
  dsimp only
  split_ifs with hc
  · rfl
  · push Not at hc
    have hgt : -1 < ∑ a : Fin 3, p a * y a := by
      have hexp : ∑ a : Fin 3, (y a + p a) ^ 2 =
          (∑ a : Fin 3, p a ^ 2) + (∑ a : Fin 3, y a ^ 2) +
            2 * ∑ a : Fin 3, p a * y a := by
        simp only [Fin.sum_univ_three]
        ring
      linarith
    have hsin_ne : Real.sin (Real.arccos (∑ a : Fin 3, p a * y a)) ≠ 0 := by
      rw [Real.sin_arccos]
      have : 0 < 1 - (∑ a : Fin 3, p a * y a) ^ 2 := by nlinarith
      exact (Real.sqrt_pos.mpr this).ne'
    funext a
    simp [div_self hsin_ne]

lemma slerp_one {p y : Fin 3 → ℝ}
    (hp : ∑ a : Fin 3, p a ^ 2 = 1) (hy : ∑ a : Fin 3, y a ^ 2 = 1)
    (hnot_anti : 0 < ∑ a : Fin 3, (y a + p a) ^ 2) :
    slerp p y 1 = y := by
  unfold slerp
  dsimp only
  split_ifs with hc
  · have hdiff : ∑ a : Fin 3, (p a - y a) ^ 2 = 0 := by
      have hexp : ∑ a : Fin 3, (p a - y a) ^ 2 =
          (∑ a : Fin 3, p a ^ 2) + (∑ a : Fin 3, y a ^ 2) -
            2 * ∑ a : Fin 3, p a * y a := by
        simp only [Fin.sum_univ_three]
        ring
      have hnn : 0 ≤ ∑ a : Fin 3, (p a - y a) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    funext a
    have ha : (p a - y a) ^ 2 ≤ ∑ b : Fin 3, (p b - y b) ^ 2 :=
      Finset.single_le_sum (f := fun b : Fin 3 => (p b - y b) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    rw [hdiff] at ha
    nlinarith [sq_nonneg (p a - y a)]
  · push Not at hc
    have hgt : -1 < ∑ a : Fin 3, p a * y a := by
      have hexp : ∑ a : Fin 3, (y a + p a) ^ 2 =
          (∑ a : Fin 3, p a ^ 2) + (∑ a : Fin 3, y a ^ 2) +
            2 * ∑ a : Fin 3, p a * y a := by
        simp only [Fin.sum_univ_three]
        ring
      linarith
    have hsin_ne : Real.sin (Real.arccos (∑ a : Fin 3, p a * y a)) ≠ 0 := by
      rw [Real.sin_arccos]
      have : 0 < 1 - (∑ a : Fin 3, p a * y a) ^ 2 := by nlinarith
      exact (Real.sqrt_pos.mpr this).ne'
    funext a
    simp [div_self hsin_ne]

/-- Every point `slerp p y θ` along the geodesic arc on `S²` has unit Euclidean norm. -/
theorem slerp_unit {p y : Fin 3 → ℝ}
    (hp : ∑ a : Fin 3, p a ^ 2 = 1) (hy : ∑ a : Fin 3, y a ^ 2 = 1)
    (hnot_anti : 0 < ∑ a : Fin 3, (y a + p a) ^ 2) (θ : ℝ) :
    ∑ a : Fin 3, (slerp p y θ a) ^ 2 = 1 := by
  let c := ∑ a : Fin 3, p a * y a
  unfold slerp
  change (∑ a : Fin 3, (if 1 ≤ c then p else _) a ^ 2) = 1
  split_ifs with hc
  · exact hp
  · push Not at hc
    have hgt : -1 < c := by
      have hexp : ∑ a : Fin 3, (y a + p a) ^ 2 =
          (∑ a : Fin 3, p a ^ 2) + (∑ a : Fin 3, y a ^ 2) + 2 * c := by
        dsimp only [c]
        simp only [Fin.sum_univ_three]
        ring
      linarith
    let α := Real.arccos c
    let S := Real.sin α
    let C := Real.cos α
    let s := Real.sin (θ * α)
    let k := Real.cos (θ * α)
    have hC : C = c := Real.cos_arccos hgt.le hc.le
    have hS_pos : 0 < S := by
      dsimp only [S, α]
      rw [Real.sin_arccos]
      exact Real.sqrt_pos.mpr (by nlinarith)
    have hS_ne : S ≠ 0 := hS_pos.ne'
    have hSC : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq α
    have hsk : s ^ 2 + k ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ * α)
    have hsin_sub : Real.sin ((1 - θ) * α) = S * k - C * s := by
      rw [sub_mul, one_mul, Real.sin_sub]
    let A := Real.sin ((1 - θ) * α) / S
    let B := s / S
    have hquad : ∑ a : Fin 3, (A * p a + B * y a) ^ 2 = A ^ 2 + B ^ 2 + 2 * A * B * c := by
      calc ∑ a : Fin 3, (A * p a + B * y a) ^ 2
          = A ^ 2 * (∑ a : Fin 3, p a ^ 2) + B ^ 2 * (∑ a : Fin 3, y a ^ 2) +
              2 * A * B * (∑ a : Fin 3, p a * y a) := by
            simp only [Fin.sum_univ_three]
            ring
        _ = A ^ 2 + B ^ 2 + 2 * A * B * c := by rw [hp, hy]; ring
    change ∑ a : Fin 3, (A * p a + B * y a) ^ 2 = 1
    rw [hquad, ← hC]
    dsimp only [A, B]
    rw [hsin_sub]
    field_simp [hS_ne]
    linear_combination -s ^ 2 * hSC + S ^ 2 * hsk

/-- Section 13.2 one-side spin direction `ñ`:
`n'` for `u ≤ 2w`, `(n')_{3 - u/w}` for `2w < u ≤ 3w`, and `p` for `u > 3w`. -/
def tildeNOneSide (w u : ℝ) (p n' : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if u ≤ 2 * w then n'
  else if u ≤ 3 * w then slerp p n' (3 - u / w)
  else p

lemma tildeNOneSide_eq_n_of_le {w u : ℝ} (hu : u ≤ 2 * w) (p n' : Fin 3 → ℝ) :
    tildeNOneSide w u p n' = n' := by
  unfold tildeNOneSide
  rw [ite_eq_left hu]

lemma tildeNOneSide_eq_p_of_ge {w u : ℝ} (hw : 0 < w) (hu : 3 * w ≤ u)
    (p n' : Fin 3 → ℝ)
    (hp : ∑ a : Fin 3, p a ^ 2 = 1) (hn' : ∑ a : Fin 3, n' a ^ 2 = 1)
    (hnot_anti : u ≤ 3 * w → 0 < ∑ a : Fin 3, (n' a + p a) ^ 2) :
    tildeNOneSide w u p n' = p := by
  unfold tildeNOneSide
  rw [ite_eq_right (by linarith : ¬u ≤ 2 * w)]
  by_cases hu3 : u ≤ 3 * w
  · have heq : u = 3 * w := le_antisymm hu3 hu
    rw [ite_eq_left hu3, heq, mul_div_cancel_right₀ 3 hw.ne', sub_self]
    exact slerp_zero hp hn' (hnot_anti hu3)
  · rw [ite_eq_right hu3]

theorem tildeNOneSide_unit {w u : ℝ} (hw : 0 < w) (p n' : Fin 3 → ℝ)
    (hp : ∑ a : Fin 3, p a ^ 2 = 1)
    (hn' : u ≤ 3 * w → ∑ a : Fin 3, n' a ^ 2 = 1)
    (hnot_anti : 2 * w < u → u ≤ 3 * w → 0 < ∑ a : Fin 3, (n' a + p a) ^ 2) :
    ∑ a : Fin 3, (tildeNOneSide w u p n' a) ^ 2 = 1 := by
  unfold tildeNOneSide
  split_ifs with h2 h3
  · exact hn' (by linarith)
  · push Not at h2
    exact slerp_unit hp (hn' h3) (hnot_anti h2 h3) (3 - u / w)
  · exact hp

end GeodesicDirections

/-! ## Section 4: Scalar patched Fermi sea `seaGamma0` on `↥ℒ` and matrix identities -/

section PatchedSea

variable {V ι : Type*} [Fintype V]

/-- Scalar Section 13.2 patched Fermi-sea operator `γ₀ = ∑_{k ∈ K} θ_k c_k Γ_R c̄_k θ_k`
restricted to a region `ℒ : Finset V`. -/
def seaGamma0 (K : Finset ι) (Γ_R : Matrix V V ℝ)
    (θ : ι → V → ℝ) (c : ι → V → ℂ) (ℒ : Finset V) :
    Matrix ↥ℒ ↥ℒ ℂ :=
  Matrix.of fun x y =>
    ∑ k ∈ K, ((θ k x.1 : ℂ) * c k x.1) * (Γ_R x.1 y.1 : ℂ) *
      (conj (c k y.1) * (θ k y.1 : ℂ))

private def seaScalarPatchFactor (Γ_R : Matrix V V ℝ)
    (θk : V → ℝ) (ck : V → ℂ) (ℒ : Finset V) :
    Matrix ↥ℒ V ℂ :=
  Matrix.of fun x z => (θk x.1 : ℂ) * ck x.1 * (Γ_R x.1 z : ℂ)

private lemma seaGamma0_eq_sum_factor (K : Finset ι) {Γ_R : Matrix V V ℝ}
    (hΓ : IsRealProjKernel Γ_R) (θ : ι → V → ℝ) (c : ι → V → ℂ) (ℒ : Finset V) :
    seaGamma0 K Γ_R θ c ℒ =
      ∑ k ∈ K, seaScalarPatchFactor Γ_R (θ k) (c k) ℒ *
        (seaScalarPatchFactor Γ_R (θ k) (c k) ℒ)ᴴ := by
  ext x y
  simp only [seaGamma0, seaScalarPatchFactor, Matrix.of_apply, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, star_mul, RCLike.star_def,
    Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc ((θ k x.1 : ℂ) * c k x.1) * (Γ_R x.1 y.1 : ℂ) * (conj (c k y.1) * (θ k y.1 : ℂ))
      = ((θ k x.1 : ℂ) * c k x.1) * ((∑ z : V, Γ_R x.1 z * Γ_R y.1 z : ℝ) : ℂ) *
          (conj (c k y.1) * (θ k y.1 : ℂ)) := by
        rw [hΓ.sum_mul x.1 y.1]
    _ = ∑ z : V, (θ k x.1 : ℂ) * c k x.1 * (Γ_R x.1 z : ℂ) *
          ((Γ_R y.1 z : ℂ) * (conj (c k y.1) * (θ k y.1 : ℂ))) := by
        push_cast
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring

/-- `seaGamma0` is positive semidefinite (`0 ≤ γ₀`). -/
theorem seaGamma0_posSemidef (K : Finset ι) {Γ_R : Matrix V V ℝ}
    (hΓ : IsRealProjKernel Γ_R) (θ : ι → V → ℝ) (c : ι → V → ℂ) (ℒ : Finset V) :
    (seaGamma0 K Γ_R θ c ℒ).PosSemidef := by
  rw [seaGamma0_eq_sum_factor K hΓ θ c ℒ]
  exact Matrix.posSemidef_sum K fun k _ => Matrix.posSemidef_self_mul_conjTranspose _

/-- `1 - seaGamma0` is positive semidefinite (`γ₀ ≤ 1`) whenever `∑_{k ∈ K} θ_k(x)² ≤ 1`
and `‖c_k(x)‖ ≤ 1` on `ℒ`. -/
theorem one_sub_seaGamma0_posSemidef [DecidableEq V] (K : Finset ι) {Γ_R : Matrix V V ℝ}
    (hΓ : IsRealProjKernel Γ_R) (θ : ι → V → ℝ) (c : ι → V → ℂ) (ℒ : Finset V)
    (hθc : ∀ x : ↥ℒ, ∑ k ∈ K, (θ k x.1) ^ 2 * ‖c k x.1‖ ^ 2 ≤ 1) :
    (1 - seaGamma0 K Γ_R θ c ℒ).PosSemidef := by
  let d : ↥ℒ → ℂ := fun x =>
    ((1 - ∑ k ∈ K, (θ k x.1) ^ 2 * ‖c k x.1‖ ^ 2 : ℝ) : ℂ)
  have hd_psd : (Matrix.diagonal d).PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun x => ?_
    change (0 : ℂ) ≤ ((1 - ∑ k ∈ K, (θ k x.1) ^ 2 * ‖c k x.1‖ ^ 2 : ℝ) : ℂ)
    rw [Complex.nonneg_iff]
    exact ⟨by rw [Complex.ofReal_re]; exact sub_nonneg.mpr (hθc x), (Complex.ofReal_im _).symm⟩
  have hdecomp : 1 - seaGamma0 K Γ_R θ c ℒ =
      Matrix.diagonal d + seaGamma0 K (1 - Γ_R) θ c ℒ := by
    ext x y
    have hsplit : seaGamma0 K Γ_R θ c ℒ x y + seaGamma0 K (1 - Γ_R) θ c ℒ x y =
        seaGamma0 K (1 : Matrix V V ℝ) θ c ℒ x y := by
      simp only [seaGamma0, Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply,
        Complex.ofReal_sub, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hone : seaGamma0 K (1 : Matrix V V ℝ) θ c ℒ x y =
        if x = y then ((∑ k ∈ K, (θ k x.1) ^ 2 * ‖c k x.1‖ ^ 2 : ℝ) : ℂ) else 0 := by
      by_cases hxy : x = y
      · subst hxy
        rw [ite_eq_left rfl]
        simp only [seaGamma0, Matrix.of_apply, Matrix.one_apply_eq, Complex.ofReal_one]
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        have hcc : c k x.1 * conj (c k x.1) = (‖c k x.1‖ : ℂ) ^ 2 :=
          Complex.mul_conj' (c k x.1)
        linear_combination ((θ k x.1 : ℂ) ^ 2) * hcc
      · rw [ite_eq_right hxy]
        simp only [seaGamma0, Matrix.of_apply, Matrix.one_apply, Subtype.val_inj]
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [hxy]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply]
    rw [eq_sub_of_add_eq' hsplit, hone]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, d]
      push_cast
      ring
    · simp [hxy]
  rw [hdecomp]
  exact hd_psd.add (seaGamma0_posSemidef K hΓ.one_sub θ c ℒ)

omit [Fintype V] in
/-- **Exact spinor-kernel equivalence**:
with `χ_k(z) = c_k(z) • ξ̄(z)` and `v_k(z) = (ψ(z) θ_k(z)) • χ_k(z) = seaModVec ψ θ χ k z`,
`ξ̄(x, i) * (ψ(x) * γ₀(x, y) * ψ(y)) * ξ(y, j) = patchedSeaKernel K Γ_R v (x, i) (y, j)`. -/
theorem conj_xi_psi_seaGamma0_eq_patchedSeaKernel
    (K : Finset ι) (Γ_R : Matrix V V ℝ)
    (ψ : V → ℝ) (θ : ι → V → ℝ) (c : ι → V → ℂ) (ξ : V → Spinor)
    (ℒ : Finset V) (x y : ↥ℒ) (i j : Fin 2) :
    conj (ξ x.1 i) * ((ψ x.1 : ℂ) * seaGamma0 K Γ_R θ c ℒ x y * (ψ y.1 : ℂ)) * ξ y.1 j =
      patchedSeaKernel K Γ_R (seaModVec ψ θ (fun k z => c k z • star (ξ z))) (x.1, i) (y.1, j) := by
  simp only [seaGamma0, patchedSeaKernel, seaModVec, Matrix.of_apply, Pi.smul_apply,
    Pi.star_apply, smul_eq_mul, star_mul, RCLike.star_def, Complex.conj_conj,
    Complex.conj_ofReal, Complex.ofReal_mul]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **Exact two-site sea kinetic energy identity**:
the spinor-weighted one-body bond difference of `ψ γ₀ ψ` between `x, y ∈ ℒ` equals
`∑_{k ∈ K} ∑_{z : V} ‖Γ_R(y, z) v_k(y) - Γ_R(x, z) v_k(x)‖²`. -/
theorem sea_twoSite_energy_eq (K : Finset ι) {Γ_R : Matrix V V ℝ}
    (hΓ : IsRealProjKernel Γ_R)
    (ψ : V → ℝ) (θ : ι → V → ℝ) (c : ι → V → ℂ) (ξ : V → Spinor)
    (ℒ : Finset V) {x y : ↥ℒ}
    (hξx : sq2 (ξ x.1) = 1) (hξy : sq2 (ξ y.1) = 1) :
    let χ : ι → V → Spinor := fun k z => c k z • star (ξ z)
    let γs : ↥ℒ → ↥ℒ → ℂ := fun u w => (ψ u.1 : ℂ) * seaGamma0 K Γ_R θ c ℒ u w * (ψ w.1 : ℂ)
    (γs y y + γs x x - ip (ξ y.1) (ξ x.1) * γs y x - ip (ξ x.1) (ξ y.1) * γs x y).re =
      ∑ k ∈ K, ∑ z : V,
        sq2 ((Γ_R y.1 z : ℂ) • seaModVec ψ θ χ k y.1 -
          (Γ_R x.1 z : ℂ) • seaModVec ψ θ χ k x.1) := by
  intro χ γs
  rw [← patchedSeaKernel_diff_trace K hΓ (seaModVec ψ θ χ) x.1 y.1]
  have hterm : ∀ (u w : ↥ℒ) (i j : Fin 2),
      patchedSeaKernel K Γ_R (seaModVec ψ θ χ) (u.1, i) (w.1, j) =
        conj (ξ u.1 i) * γs u w * ξ w.1 j :=
    fun u w i j => (conj_xi_psi_seaGamma0_eq_patchedSeaKernel K Γ_R ψ θ c ξ ℒ u w i j).symm
  simp_rw [hterm]
  have hip_xx : ∑ j : Fin 2, conj (ξ x.1 j) * ξ x.1 j = 1 :=
    (sq2_eq_one_iff_ip (ξ x.1)).mp hξx
  have hip_yy : ∑ j : Fin 2, conj (ξ y.1 j) * ξ y.1 j = 1 :=
    (sq2_eq_one_iff_ip (ξ y.1)).mp hξy
  have hip_yx : ∑ j : Fin 2, conj (ξ y.1 j) * ξ x.1 j = ip (ξ y.1) (ξ x.1) := rfl
  have hip_xy : ∑ j : Fin 2, conj (ξ x.1 j) * ξ y.1 j = ip (ξ x.1) (ξ y.1) := rfl
  have hsum :
      (∑ j : Fin 2,
        (conj (ξ y.1 j) * γs y y * ξ y.1 j +
          conj (ξ x.1 j) * γs x x * ξ x.1 j -
          conj (ξ y.1 j) * γs y x * ξ x.1 j -
          conj (ξ x.1 j) * γs x y * ξ y.1 j)) =
      γs y y + γs x x - ip (ξ y.1) (ξ x.1) * γs y x - ip (ξ x.1) (ξ y.1) * γs x y := by
    have hrew : ∀ j : Fin 2,
        conj (ξ y.1 j) * γs y y * ξ y.1 j +
          conj (ξ x.1 j) * γs x x * ξ x.1 j -
          conj (ξ y.1 j) * γs y x * ξ x.1 j -
          conj (ξ x.1 j) * γs x y * ξ y.1 j =
        (conj (ξ y.1 j) * ξ y.1 j) * γs y y +
          (conj (ξ x.1 j) * ξ x.1 j) * γs x x -
          (conj (ξ y.1 j) * ξ x.1 j) * γs y x -
          (conj (ξ x.1 j) * ξ y.1 j) * γs x y := fun _ => by ring
    simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      hip_yy, hip_xx, hip_yx, hip_xy, one_mul]
  rw [← Complex.re_sum, hsum]

omit [Fintype V] in
/-- **Exact sea site occupation identity**:
`ψ(x) * γ₀(x, x) * ψ(x) = ψ(x)² * Γ_R(x, x)` whenever `∑_{k ∈ K} θ_k(x)² = 1` on `{ψ ≠ 0}`
and `‖c_k(x)‖ = 1` on `{ψ θ_k ≠ 0}`. -/
theorem sea_site_diag_eq (K : Finset ι) (Γ_R : Matrix V V ℝ)
    (ψ : V → ℝ) (θ : ι → V → ℝ) (c : ι → V → ℂ) (ℒ : Finset V) (x : ↥ℒ)
    (hθ : ψ x.1 ≠ 0 → ∑ k ∈ K, (θ k x.1) ^ 2 = 1)
    (hc : ∀ k ∈ K, ψ x.1 * θ k x.1 ≠ 0 → ‖c k x.1‖ = 1) :
    (ψ x.1 : ℂ) * seaGamma0 K Γ_R θ c ℒ x x * (ψ x.1 : ℂ) =
      (((ψ x.1) ^ 2 * Γ_R x.1 x.1 : ℝ) : ℂ) := by
  by_cases hψ : ψ x.1 = 0
  · simp [hψ]
  · simp only [seaGamma0, Matrix.of_apply]
    have hsum : (∑ k ∈ K,
          ((θ k x.1 : ℂ) * c k x.1) * (Γ_R x.1 x.1 : ℂ) *
            (conj (c k x.1) * (θ k x.1 : ℂ))) =
        (Γ_R x.1 x.1 : ℂ) := by
      calc (∑ k ∈ K,
            ((θ k x.1 : ℂ) * c k x.1) * (Γ_R x.1 x.1 : ℂ) *
              (conj (c k x.1) * (θ k x.1 : ℂ)))
          = (∑ k ∈ K, (((θ k x.1) ^ 2 : ℝ) : ℂ)) * (Γ_R x.1 x.1 : ℂ) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k hk => ?_
            by_cases hkt : θ k x.1 = 0
            · simp [hkt]
            · have hcc : c k x.1 * conj (c k x.1) = 1 := by
                rw [Complex.mul_conj', hc k hk (mul_ne_zero hψ hkt), Complex.ofReal_one, one_pow]
              push_cast
              linear_combination ((θ k x.1 : ℂ) ^ 2 * (Γ_R x.1 x.1 : ℂ)) * hcc
        _ = (Γ_R x.1 x.1 : ℂ) := by
            have hθC : (∑ k ∈ K, (((θ k x.1) ^ 2 : ℝ) : ℂ)) = 1 := by
              rw [← Complex.ofReal_sum, hθ hψ, Complex.ofReal_one]
            rw [hθC, one_mul]
    rw [hsum]
    push_cast
    ring

end PatchedSea

end JointState
end WeakExchange
