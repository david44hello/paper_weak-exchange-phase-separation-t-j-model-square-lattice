-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointKinetic
public import WeakExchange.WhitneyTexture
import Mathlib

/-! # Transfer matrix for the actual texture operator restricted to the layer -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

open Whitney

lemma adjoint_bound {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (T : Matrix X Y ℂ) (h : ∀ v : Y → ℂ, ∑ i, ‖(T *ᵥ v) i‖^2 ≤ ∑ i, ‖v i‖^2) :
    (1 - T * Tᴴ).PosSemidef := by
  have hT : (1 - Tᴴ * T).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_one.sub (Matrix.isHermitian_conjTranspose_mul_self T)) fun v => ?_
    have he (w : Y → ℂ) : star w ⬝ᵥ w = ((∑ i, ‖w i‖^2 : ℝ) : ℂ) := by
      simp only [dotProduct,Pi.star_apply,Complex.star_def,Complex.conj_mul',
        ← Complex.ofReal_pow,Complex.ofReal_sum]
    have hf (w : X → ℂ) : star w ⬝ᵥ w = ((∑ i, ‖w i‖^2 : ℝ) : ℂ) := by
      simp only [dotProduct,Pi.star_apply,Complex.star_def,Complex.conj_mul',
        ← Complex.ofReal_pow,Complex.ofReal_sum]
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec,Matrix.vecMul_conjTranspose,star_star,he,hf,
      ← Complex.ofReal_sub]
    exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (h v),rfl⟩
  have h' := posSemidef_one_sub_conjTranspose_mul_of_mul_conjTranspose (A := Tᴴ)
    (by rwa [Matrix.conjTranspose_conjTranspose])
  rwa [Matrix.conjTranspose_conjTranspose] at h'

local instance instDecidableEqSitesTextureRows {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {E X : Region d L} {S : Sites d L → Sites d L → ℝ}
    {χ ξ : Sites d L → Spinor} {B : Region d L}

/-- Rows of the contraction in (10.1) with annihilation amplitude as input. -/
def textureRows (X E : Region d L) (S : Sites d L → Sites d L → ℝ)
    (χ ξ : Sites d L → Spinor) : Matrix ↥X ↥E ℂ :=
  Matrix.of fun x y => (textureCutoff ‖textureN E S χ x.val‖ : ℂ) *
    (S x.val y.val : ℂ) * ip (χ y.val) (ξ x.val)

omit [NeZero L] in
lemma textureRows_apply (g : Sites d L → ℂ) (x : ↥X) :
    (textureRows X E S χ ξ *ᵥ (fun y => g y.val)) x =
      textureTM E S χ ξ g x.val := by
  simp only [Matrix.mulVec,dotProduct,textureRows,Matrix.of_apply,textureTM,textureT,
    spinorInner,avgOp,embedConjSpinor,embedSpinor,WithLp.ofLp_sum,WithLp.ofLp_smul,
    Pi.smul_apply,Finset.sum_apply,Pi.star_apply,star_star,
    Complex.real_smul,smul_eq_mul,ip, Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 2))),← Finset.sum_coe_sort E]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => ?_
  ring

def extendAmp (E : Region d L) (v : ↥E → ℂ) (z : Sites d L) : ℂ :=
  if h : z ∈ E then v ⟨z,h⟩ else 0

omit [NeZero L] in
lemma textureRows_contraction (hX : X ⊆ E) (hS : IsAveragingKernel E S)
    (hχ : ∀ x ∈ E, sq2 (χ x) = 1) (hξ : IsTextureSpinorField E S χ B ξ) :
    let T := textureRows X E S χ ξ
    (1 - T * Tᴴ).PosSemidef := by
  intro T
  refine adjoint_bound T fun v => ?_
  let g := extendAmp E v
  have hv : v = fun y : ↥E => g y.val := by
    funext y
    simp [g,extendAmp,y.property]
  rw [hv]
  unfold T
  simp_rw [textureRows_apply]
  rw [Finset.sum_coe_sort X (fun z => ‖textureTM E S χ ξ g z‖^2),
    Finset.sum_coe_sort E (fun z => ‖g z‖^2)]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hX (fun _ _ _ => sq_nonneg _)).trans
    (textureT_l2_le isTextureCutoff_textureCutoff hS hχ hξ g)

omit [NeZero L] in
lemma textureRows_delta (hχ : ∀ x ∈ E, sq2 (χ x) = 1)
    (hξ : IsTextureSpinorField E S χ B ξ)
    {x : ↥X} (hx : x.val ∈ B) (hid : IsIdentityAt E S x.val) (z : ↥E) :
    textureRows X E S χ ξ x z = if z.val = x.val then 1 else 0 := by
  rw [textureRows,Matrix.of_apply,hid.2 _ z.property,textureN_eq_siteBloch_of_isIdentityAt χ hid,
    siteBloch, norm_blochDir_of_unit (hχ _ hid.1),isTextureCutoff_textureCutoff.at_one,
    hξ.boundary _ hx]
  by_cases he : z.val = x.val
  · simp [he,spin_ip_eq_one_of_unit (hχ _ hid.1)]
  · simp [he]

lemma whitney_identity_at {ς : ℝ} {kc : ℕ} (hς : 0 < ς)
    (hne : Eᶜ.Nonempty) {x : Sites d L} (hx : x ∈ E)
    (hr : (torusDist Eᶜ x : ℝ) < ς⁻¹) :
    IsIdentityAt E (whitneyKernel d L ς kc E) x := by
  refine ⟨hx,fun y hy => ?_⟩
  have he := whitneyS_eq_self_of_dist_lt_inv (kc := kc) hς hne hx hr
    (fun z => if z = y then (1:ℝ) else 0)
  rw [whitneyS_eq_sum_kernel] at he
  simpa [smul_eq_mul, mul_ite,hy,eq_comm] using he

def innerStrip (ς : ℝ) (W : Region d L) : Region d L :=
  Wᶜ.filter fun x => (torusDist W x:ℝ) < ς⁻¹

lemma boundary_strip {W : Region d L} {ς : ℝ} (hς : 0 < ς) (hsmall : ς < 1)
    {e : Sites d L × Sites d L} (he : e ∈ boundary d L W) :
    e.2 ∈ innerStrip ς W := by
  obtain ⟨hm,ha⟩ := Finset.mem_filter.mp he
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hm
  have hd : torusDist W e.2 ≤ 1 := (torusDist_le_of_mem hx).trans (torusMaxDist_of_adj ha.symm).le
  refine Finset.mem_filter.mpr ⟨hy,lt_of_le_of_lt (show (torusDist W e.2:ℝ) ≤ 1 by
    exact_mod_cast hd) ?_⟩
  exact (one_lt_inv₀ hς).mpr hsmall

theorem pinned_whitney {W I J : Region d L} {ς w R : ℝ} {kc : ℕ}
    (hς : 0 < ς) (hsmall : ς < 1) (hw : 1 ≤ w) (hR : 1 ≤ R)
    (g : Sites d L → ℝ) (hg : ∀ z, g z ≤ 1) (hχ : ∀ x ∈ Wᶜ, sq2 (χ x) = 1)
    (hξ : IsTextureSpinorField Wᶜ (whitneyKernel d L ς kc Wᶜ) χ (innerStrip ς W) ξ) :
    Pinned (fun z => keepWeight w ((torusDist W z:ℝ) / R) (g z))
      (textureRows (layer I J) Wᶜ (whitneyKernel d L ς kc Wᶜ) χ ξ) := by
  intro e he hL
  obtain ⟨hm,ha⟩ := Finset.mem_filter.mp he
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hm
  have hb := boundary_strip hς hsmall he
  have hd : torusDist W e.2 ≤ 1 := (torusDist_le_of_mem hx).trans (torusMaxDist_of_adj ha.symm).le
  have hid : IsIdentityAt Wᶜ (whitneyKernel d L ς kc Wᶜ) e.2 :=
    whitney_identity_at hς (by rw [compl_compl]; exact ⟨e.1,hx⟩) hy
      (by rw [compl_compl]; exact (Finset.mem_filter.mp hb).2)
  refine ⟨keepWeight_eq_one_of_le_one hw (hg _) ?_, textureRows_delta hχ hξ (x := ⟨e.2,hL⟩) hb hid⟩
  exact (div_le_one (by linarith : 0 < R)).mpr
    ((show (torusDist W e.2:ℝ) ≤ 1 by exact_mod_cast hd).trans hR)

end WeakExchange.JointState
