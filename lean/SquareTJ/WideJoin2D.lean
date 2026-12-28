-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Statements2D
public import SquareTJ.SurfaceTexture
public import WeakExchange.JointIndependent
public import WeakExchange.JointMarginalCost
public import WeakExchange.JointCharges
public import WeakExchange.JointBoxCost
import Mathlib

/-!
# 2D Wide-Window Two-State Joining Comparison (`SquareTJ.WideJoin2D`)

The joined state for the wide window, and an upper bound for its energy (the paper, Section 6,
items (1) and (3)). Proved here:
1. `wideTextureRows`, `wideSpin`, `wideBoundaryMult`: transfer matrix and canonical spinor field
   driven by the 2D wide-window Bloch direction `SurfaceTexture.wideBlochDir E b' χ` while keeping
   the periodic Whitney averaging kernel `whitneyKernel .d2 L ς kc E` on amplitudes.
2. `wideTextureRows_contraction` and `wideTextureRows_delta`: proves `(1 - T Tᴴ) ≥ 0` and the
   exact attenuated boundary law `(5.1)` (`T_ω g(y) = t_ω(y) g(y)` with `‖t_ω(y)‖ ≤ 1`).
3. `ScaledPinned`, `scaledBoundarySum`, and `jointWaveFixed_kinetic_scaled`: generalizes
   `WeakExchange.JointState.jointWaveFixed_kinetic` to arbitrary attenuated boundary multipliers
   via `JointPhysical.joint_boundary_first` and `joint_boundary_second`.
4. `WideGluing` and `WideGluing.surface_comparison`: a normalized, sector-mixed trial state
   `Ξ` that joins two states (on `I` and on `J`), with the operators `T_ω` of the wide window, a
   patched Fermi sea and the singlets of the free cells. The case without readings is `P = P' = ∅`.

Hypotheses of 4: the data in the structure `WideGluing` (regions, patches of the sea, measurable
choices), and a lower bound `b` for the singlets per site in the free region.

Missing from Proposition 6.1: the prices `sideWidePrice` and `seaPrice` are kept as integrals and
are not estimated here, and there is no mean over surfaces and partitions.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.WideJoin2D

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.Whitney WeakExchange.Reading
open SquareTJ SquareTJ.Statements2D SquareTJ.SurfaceTexture
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Spin (Label ip Cfg dirVec dirVec_unit measurable_dirVec)
open HubbardTexture (sq2)
open scoped BigOperators Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesWide2D {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L]

/-! ### Part 1: Wide-window transfer rows, contraction, and attenuated boundary kinetic identity -/

section WideTransferRows

/-- Canonical unit spinor field `ξ_ω(x) = canonicalDirSpinor (wideBlochDir E b' χ x)`
from the 2D wide-window Bloch direction `N_ω = wideBlochDir E b' χ`. -/
def wideSpin (E : Region .d2 L) (b' : Sites .d2 L → ℝ)
    (χ : Sites .d2 L → Spinor) (x : Sites .d2 L) : Spinor :=
  canonicalDirSpinor (wideBlochDir E b' χ x)

lemma wideSpin_unit (E : Region .d2 L) (b' : Sites .d2 L → ℝ)
    (χ : Sites .d2 L → Spinor) (x : Sites .d2 L) :
    sq2 (wideSpin E b' χ x) = 1 :=
  canonicalDirSpinor_unit (wideBlochDir E b' χ x)

lemma wideSpin_dir_aligned (E : Region .d2 L) (b' : Sites .d2 L → ℝ)
    (χ : Sites .d2 L → Spinor) (x : Sites .d2 L)
    (hN : 1 / 2 < ‖wideBlochDir E b' χ x‖) :
    blochDir (wideSpin E b' χ x) = ‖wideBlochDir E b' χ x‖⁻¹ • wideBlochDir E b' χ x :=
  blochDir_canonicalDirSpinor (norm_pos_iff.mp (by linarith))

/-- Boundary attenuation multiplier `t_ω(y) = ϑ(‖N_ω(y)‖) ⟨χ_ω(y), ξ_ω(y)⟩` of the paper
eq. `(5.1)` and §6 item (3). -/
def wideBoundaryMult (E : Region .d2 L) (b' : Sites .d2 L → ℝ)
    (χ : Sites .d2 L → Spinor) (y : Sites .d2 L) : ℂ :=
  (textureCutoff ‖wideBlochDir E b' χ y‖ : ℂ) * ip (χ y) (wideSpin E b' χ y)

lemma ip_norm_le_one_of_sq2 {u v : Spinor} (hu : sq2 u = 1) (hv : sq2 v = 1) :
    ‖ip u v‖ ≤ 1 := by
  have h1 : ‖ip u v‖ ≤ ∑ i : Fin 2, ‖u i‖ * ‖v i‖ := by
    unfold ip dotProduct
    calc ‖∑ i : Fin 2, star (u i) * v i‖
        ≤ ∑ i : Fin 2, ‖star (u i) * v i‖ := norm_sum_le _ _
      _ = ∑ i : Fin 2, ‖u i‖ * ‖v i‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, norm_star]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 2))
    (fun i => ‖u i‖) (fun i => ‖v i‖)
  have hu' : ∑ i : Fin 2, ‖u i‖ ^ 2 = 1 := hu
  have hv' : ∑ i : Fin 2, ‖v i‖ ^ 2 = 1 := hv
  rw [hu', hv', mul_one] at hcs
  have hsq : ‖ip u v‖ ^ 2 ≤ 1 :=
    (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs
  nlinarith [norm_nonneg (ip u v)]

lemma wideBoundaryMult_norm_le_one (E : Region .d2 L) (b' : Sites .d2 L → ℝ)
    {χ : Sites .d2 L → Spinor} (hχ : ∀ x, sq2 (χ x) = 1) (y : Sites .d2 L) :
    ‖wideBoundaryMult E b' χ y‖ ≤ 1 := by
  unfold wideBoundaryMult
  rw [norm_mul, Complex.norm_real]
  have hϑ := isTextureCutoff_textureCutoff
  have hϑ0 : 0 ≤ textureCutoff ‖wideBlochDir E b' χ y‖ := hϑ.nonneg _
  have hϑ1 : textureCutoff ‖wideBlochDir E b' χ y‖ ≤ 1 := hϑ.le_one _
  rw [Real.norm_of_nonneg hϑ0]
  have hip : ‖ip (χ y) (wideSpin E b' χ y)‖ ≤ 1 :=
    ip_norm_le_one_of_sq2 (hχ y) (wideSpin_unit E b' χ y)
  exact (mul_le_mul hϑ1 hip (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Matrix of rows of the 2D wide-window texture contraction `T_ω` restricted to `X ⊆ E`. -/
def wideTextureRows (X E : Region .d2 L) (ς : ℝ) (kc : ℕ)
    (b' : Sites .d2 L → ℝ) (χ : Sites .d2 L → Spinor) : Matrix ↥X ↥E ℂ :=
  Matrix.of fun x y =>
    (textureCutoff ‖wideBlochDir E b' χ x.val‖ : ℂ) *
      (whitneyKernel .d2 L ς kc E x.val y.val : ℂ) *
      ip (χ y.val) (wideSpin E b' χ x.val)

lemma wideTextureRows_apply (X E : Region .d2 L) (ς : ℝ) (kc : ℕ)
    (b' : Sites .d2 L → ℝ) (χ : Sites .d2 L → Spinor) (g : Sites .d2 L → ℂ) (x : ↥X) :
    (wideTextureRows X E ς kc b' χ *ᵥ (fun y => g y.val)) x =
      wideTextureT textureCutoff E ς kc b' χ (wideSpin E b' χ) g x.val := by
  simp only [Matrix.mulVec, dotProduct, wideTextureRows, Matrix.of_apply, wideTextureT,
    directionT, spinorInner, avgOp, embedConjSpinor, embedSpinor, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Pi.smul_apply, Finset.sum_apply, Pi.star_apply, star_star,
    Complex.real_smul, smul_eq_mul, ip, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 2))), ← Finset.sum_coe_sort E]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => ?_
  ring

lemma wideTextureRows_contraction {X E : Region .d2 L} (hX : X ⊆ E) {ς : ℝ} {kc : ℕ}
    (hL : 2 ^ kc ∣ L) (b' : Sites .d2 L → ℝ) {χ : Sites .d2 L → Spinor}
    (hχ : ∀ x ∈ E, sq2 (χ x) = 1) :
    let T := wideTextureRows X E ς kc b' χ
    (1 - T * Tᴴ).PosSemidef := by
  intro T
  refine adjoint_bound T fun v => ?_
  let g := extendAmp E v
  have hv : v = fun y : ↥E => g y.val := by
    funext y; simp [g, extendAmp, y.property]
  rw [hv]
  dsimp only [T]
  simp_rw [wideTextureRows_apply]
  rw [Finset.sum_coe_sort X (fun z => ‖wideTextureT textureCutoff E ς kc b' χ (wideSpin E b' χ) g z‖ ^ 2),
    Finset.sum_coe_sort E (fun z => ‖g z‖ ^ 2)]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hX fun _ _ _ => sq_nonneg _).trans
    (wideTextureT_contraction isTextureCutoff_textureCutoff hL E b' χ (wideSpin E b' χ)
      hχ (fun x _ => wideSpin_unit E b' χ x) (fun x _ => wideSpin_dir_aligned E b' χ x) g)

lemma wideTextureRows_delta {X E : Region .d2 L} {ς : ℝ} {kc : ℕ}
    (b' : Sites .d2 L → ℝ) (χ : Sites .d2 L → Spinor)
    {x : ↥X} (hid : IsIdentityAt E (whitneyKernel .d2 L ς kc E) x.val) (z : ↥E) :
    wideTextureRows X E ς kc b' χ x z =
      if z.val = x.val then wideBoundaryMult E b' χ x.val else 0 := by
  rw [wideTextureRows, Matrix.of_apply, hid.2 _ z.property]
  by_cases hzx : z.val = x.val
  · simp [hzx, wideBoundaryMult]
  · simp [hzx]

/-- Generalized boundary pinning allowing an arbitrary complex attenuation multiplier `mult e.2`
at boundary sites `e ∈ boundary .d2 L W` (the paper, §6 item (3)). -/
def ScaledPinned {I J W : Region .d2 L} (φ : Sites .d2 L → ℝ)
    (T : Matrix ↥(layer I J) ↥Wᶜ ℂ) (mult : Sites .d2 L → ℂ) : Prop :=
  ∀ e ∈ boundary .d2 L W, ∀ h : e.2 ∈ layer I J, φ e.2 = 1 ∧
    ∀ z : ↥Wᶜ, T ⟨e.2, h⟩ z = if z.val = e.2 then mult e.2 else 0

theorem scaledPinned_wide_retained {W I J : Region .d2 L} {ς w R : ℝ} {kc : ℕ}
    (hς : 0 < ς) (hsmall : ς < 1) (hw : 1 ≤ w) (hR : 1 ≤ R)
    (b' : Sites .d2 L → ℝ) (g : Sites .d2 L → ℝ) (hg : ∀ z, g z ≤ 1)
    (χ : Sites .d2 L → Spinor) :
    ScaledPinned (retained R w W g)
      (wideTextureRows (layer I J) Wᶜ ς kc b' χ) (wideBoundaryMult Wᶜ b' χ) := by
  intro e he hL
  obtain ⟨hm, ha⟩ := Finset.mem_filter.mp he
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hm
  have hb := boundary_strip hς hsmall he
  have hd : torusDist W e.2 ≤ 1 := (torusDist_le_of_mem hx).trans (torusMaxDist_of_adj ha.symm).le
  have hid : IsIdentityAt Wᶜ (whitneyKernel .d2 L ς kc Wᶜ) e.2 :=
    JointState.whitney_identity_at hς
      (by rw [compl_compl]; exact ⟨e.1, hx⟩)
      hy
      (by rw [compl_compl]; exact (Finset.mem_filter.mp hb).2)
  refine ⟨keepWeight_eq_one_of_le_one hw (hg _) ?_, wideTextureRows_delta b' χ (x := ⟨e.2, hL⟩) hid⟩
  exact (div_le_one (by linarith : 0 < R)).mpr
    ((show (torusDist W e.2 : ℝ) ≤ 1 by exact_mod_cast hd).trans hR)

/-- Attenuated boundary hopping sum for a side `W` with boundary multiplier `mult : Sites .d2 L → ℂ`. -/
def scaledBoundarySum {W : Region .d2 L} {κ : Type} [Fintype κ]
    (u : κ → TJConf ↥W → Fock ↥Wᶜ) (ξ : Sites .d2 L → Spinor)
    (mult : Sites .d2 L → ℂ) : ℝ :=
  ∑ e ∈ boundary .d2 L W, if he : e.1 ∈ W ∧ e.2 ∈ Wᶜ then
    ∑ i, crossCost (ξ e.2) (mult e.2) ⟨e.1, he.1⟩ ⟨e.2, he.2⟩ (u i) else 0

lemma scaledBoundarySum_nonneg {W : Region .d2 L} {κ : Type} [Fintype κ]
    (u : κ → TJConf ↥W → Fock ↥Wᶜ) {ξ : Sites .d2 L → Spinor}
    (hξ : ∀ x, sq2 (ξ x) = 1) (mult : Sites .d2 L → ℂ) :
    0 ≤ scaledBoundarySum u ξ mult := by
  unfold scaledBoundarySum
  refine Finset.sum_nonneg fun e _ => ?_
  split_ifs with he
  · refine Finset.sum_nonneg fun i _ => ?_
    rw [crossCost_eq _ (hξ e.2)]
    refine Finset.sum_nonneg fun a _ => ?_
    split_ifs
    · refine add_nonneg ?_ (sq_nonneg _)
      unfold crossSquares
      refine Finset.sum_nonneg fun Y _ => ?_
      split_ifs
      · exact sq_nonneg _
      · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · exact le_rfl
  · exact le_rfl

set_option maxHeartbeats 800000 in
theorem boundary_sum_first_scaled {I I' : Region .d2 L} (hdisj : Disjoint I I')
    {κ₁ κ₂ κ_A : Type} [Fintype κ₁] [Fintype κ₂] [Fintype κ_A]
    (ψ₁ : κ₁ → TJConf ↥I → Fock ↥Iᶜ)
    (ψ₂ : κ₂ → TJConf ↥I' → Fock ↥I'ᶜ)
    {T₁ : Matrix ↥(layer I I') ↥Iᶜ ℂ} (hT₁ : (1 - T₁ * T₁ᴴ).PosSemidef)
    {T₂ : Matrix ↥(layer I I') ↥I'ᶜ ℂ} (hT₂ : (1 - T₂ * T₂ᴴ).PosSemidef)
    (φ φ' ψ : Sites .d2 L → ℝ)
    (hw : ∀ z ∈ layer I I', (φ z) ^ 2 + (ψ z) ^ 2 + (φ' z) ^ 2 ≤ 1)
    {γ₀ : Matrix ↥(layer I I') ↥(layer I I') ℂ}
    (hγ₀ : γ₀.PosSemidef) (h1γ₀ : (1 - γ₀).PosSemidef)
    {A : Region .d2 L} (hA : A ⊆ layer I I')
    (hz : ∀ z ∈ A, φ z = 0 ∧ φ' z = 0 ∧ ψ z = 0)
    {g : Cfg ↥A → EuclideanSpace ℂ κ_A} (hg : (∑ τ, ‖g τ‖ ^ 2) = 1)
    {ξ : Sites .d2 L → Spinor} (hξ : ∀ z ∈ layer I I', z ∉ A → sq2 (ξ z) = 1)
    (hsep : ∀ x ∈ I, ∀ y ∈ I', ¬(torusGraph 2 L).Adj x y)
    {mult₁ : Sites .d2 L → ℂ} (hp : ScaledPinned φ T₁ mult₁) :
    let F := jointWaveFixed hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ A g ξ
    (∑ e ∈ boundary .d2 L I, (ordCost (stdSign _) e.1 e.2 F + ordCost (stdSign _) e.2 e.1 F)) =
      nsqSide ψ₂ * scaledBoundarySum ψ₁ ξ mult₁ := by
  intro F
  rw [scaledBoundarySum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hm := Finset.mem_product.mp (Finset.mem_filter.mp he).1
  have hL := boundary_snd_mem_layer_left hsep he
  let y : ↥(layer I I') := ⟨e.2, hL⟩
  let z : ↥Iᶜ := ⟨e.2, hm.2⟩
  obtain ⟨hφ, hT⟩ := hp e he hL
  have hy : e.2 ∉ A := by
    intro h
    obtain ⟨h₁, _, _⟩ := hz _ h
    linarith
  have hp' : φ' e.2 = 0 := by nlinarith [hw _ hL, sq_nonneg (ψ e.2)]
  have hψ : ψ e.2 = 0 := by nlinarith [hw _ hL, sq_nonneg (φ' e.2)]
  split_ifs with h_if
  · refine joint_boundary_first hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ hA hz hg hξ
      ⟨e.1, hm.1⟩ y hy z (mult₁ e.2) ?_
    rintro ((a | a) | a) <;> simp [y, z, hφ, hp', hψ, hT, Subtype.ext_iff]
  · exact (h_if hm).elim

set_option maxHeartbeats 800000 in
theorem boundary_sum_second_scaled {I I' : Region .d2 L} (hdisj : Disjoint I I')
    {κ₁ κ₂ κ_A : Type} [Fintype κ₁] [Fintype κ₂] [Fintype κ_A]
    (ψ₁ : κ₁ → TJConf ↥I → Fock ↥Iᶜ)
    (ψ₂ : κ₂ → TJConf ↥I' → Fock ↥I'ᶜ)
    {T₁ : Matrix ↥(layer I I') ↥Iᶜ ℂ} (hT₁ : (1 - T₁ * T₁ᴴ).PosSemidef)
    {T₂ : Matrix ↥(layer I I') ↥I'ᶜ ℂ} (hT₂ : (1 - T₂ * T₂ᴴ).PosSemidef)
    (φ φ' ψ : Sites .d2 L → ℝ)
    (hw : ∀ z ∈ layer I I', (φ z) ^ 2 + (ψ z) ^ 2 + (φ' z) ^ 2 ≤ 1)
    {γ₀ : Matrix ↥(layer I I') ↥(layer I I') ℂ}
    (hγ₀ : γ₀.PosSemidef) (h1γ₀ : (1 - γ₀).PosSemidef)
    {A : Region .d2 L} (hA : A ⊆ layer I I')
    (hz : ∀ z ∈ A, φ z = 0 ∧ φ' z = 0 ∧ ψ z = 0)
    {g : Cfg ↥A → EuclideanSpace ℂ κ_A} (hg : (∑ τ, ‖g τ‖ ^ 2) = 1)
    {ξ : Sites .d2 L → Spinor} (hξ : ∀ z ∈ layer I I', z ∉ A → sq2 (ξ z) = 1)
    (hsep : ∀ x ∈ I, ∀ y ∈ I', ¬(torusGraph 2 L).Adj x y)
    {mult₂ : Sites .d2 L → ℂ} (hp : ScaledPinned φ' T₂ mult₂) :
    let F := jointWaveFixed hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ A g ξ
    (∑ e ∈ boundary .d2 L I', (ordCost (stdSign _) e.1 e.2 F + ordCost (stdSign _) e.2 e.1 F)) =
      nsqSide ψ₁ * scaledBoundarySum ψ₂ ξ mult₂ := by
  intro F
  rw [scaledBoundarySum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hm := Finset.mem_product.mp (Finset.mem_filter.mp he).1
  have hL := boundary_snd_mem_layer_right hsep he
  let y : ↥(layer I I') := ⟨e.2, hL⟩
  let z : ↥I'ᶜ := ⟨e.2, hm.2⟩
  obtain ⟨hφ, hT⟩ := hp e he hL
  have hy : e.2 ∉ A := by
    intro h
    obtain ⟨_, h₂, _⟩ := hz _ h
    linarith
  have hp1 : φ e.2 = 0 := by nlinarith [hw _ hL, sq_nonneg (ψ e.2)]
  have hψ : ψ e.2 = 0 := by nlinarith [hw _ hL, sq_nonneg (φ e.2)]
  split_ifs with h_if
  · refine joint_boundary_second hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ hA hz hg hξ
      ⟨e.1, hm.1⟩ y hy z (mult₂ e.2) ?_
    rintro ((a | a) | a) <;> simp [y, z, hφ, hp1, hψ, hT, Subtype.ext_iff]
  · exact (h_if hm).elim

/-- **Attenuated-boundary kinetic identity** for `jointWaveFixed` (the paper, §6 item (3)):
exact generalization of `JointState.jointWaveFixed_kinetic` to wide-window transfer operators
whose boundary rows satisfy `T_ω δ_y = mult(y) δ_y` with `‖mult(y)‖ ≤ 1`. -/
theorem jointWaveFixed_kinetic_scaled {I I' : Region .d2 L} (hdisj : Disjoint I I')
    {κ₁ κ₂ κ_A : Type} [Fintype κ₁] [Fintype κ₂] [Fintype κ_A]
    (ψ₁ : κ₁ → TJConf ↥I → Fock ↥Iᶜ)
    {ψ₂ : κ₂ → TJConf ↥I' → Fock ↥I'ᶜ} (hs : HasFixedHoleSector ψ₂)
    {T₁ : Matrix ↥(layer I I') ↥Iᶜ ℂ} (hT₁ : (1 - T₁ * T₁ᴴ).PosSemidef)
    {T₂ : Matrix ↥(layer I I') ↥I'ᶜ ℂ} (hT₂ : (1 - T₂ * T₂ᴴ).PosSemidef)
    (φ φ' ψ : Sites .d2 L → ℝ)
    (hw : ∀ z ∈ layer I I', (φ z) ^ 2 + (ψ z) ^ 2 + (φ' z) ^ 2 ≤ 1)
    {γ₀ : Matrix ↥(layer I I') ↥(layer I I') ℂ}
    (hγ₀ : γ₀.PosSemidef) (h1γ₀ : (1 - γ₀).PosSemidef)
    {A : Region .d2 L} (hA : A ⊆ layer I I')
    (hz : ∀ z ∈ A, φ z = 0 ∧ φ' z = 0 ∧ ψ z = 0)
    {g : Cfg ↥A → EuclideanSpace ℂ κ_A} (hg : (∑ τ, ‖g τ‖ ^ 2) = 1)
    {ξ : Sites .d2 L → Spinor} (hξ : ∀ z ∈ layer I I', sq2 (ξ z) = 1)
    (hsep : ∀ x ∈ I, ∀ y ∈ I', ¬(torusGraph 2 L).Adj x y)
    {mult₁ mult₂ : Sites .d2 L → ℂ}
    (hp : ScaledPinned φ T₁ mult₁) (hp' : ScaledPinned φ' T₂ mult₂) :
    let F := jointWaveFixed hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ A g ξ
    kinetic .d2 Finset.univ F - kinetic .d2 I F - kinetic .d2 I' F =
      nsqSide ψ₂ * (layerPairs (channelPair φ T₁ ξ ψ₁) + scaledBoundarySum ψ₁ ξ mult₁) +
      nsqSide ψ₁ * (layerPairs (channelPair φ' T₂ ξ ψ₂) + scaledBoundarySum ψ₂ ξ mult₂) +
      nsqSide ψ₁ * nsqSide ψ₂ * layerPairs (seaPairForm ψ γ₀ ξ) := by
  intro F
  have hξ' := fun z (h : z ∈ layer I I') (_ : z ∉ A) => hξ z h
  rw [kinetic_compl_eq_layer_add_boundaries hdisj hsep]
  have he := jointWaveFixed_layer_energy hdisj ψ₁ hs hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ hA hz hg hξ
  have h₁ := boundary_sum_first_scaled hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ hA hz hg hξ' hsep hp
  have h₂ := boundary_sum_second_scaled hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ hA hz hg hξ' hsep hp'
  dsimp only [F]
  rw [he, h₁, h₂]
  ring

/-- Weighted wide-window texture field `φ(x) G_ω(x) = φ(x) directionG ϑ E S (wideBlochDir E b' χ) F(x)`. -/
def wideWeightedG (E : Region .d2 L) (ς : ℝ) (kc : ℕ) (b' : Sites .d2 L → ℝ)
    (χ : Sites .d2 L → Spinor) (φ : Sites .d2 L → ℝ) (u : Fock ↥E)
    (Y : Finset ↥E) (x : Sites .d2 L) : Spinor :=
  let v := extendAmp E (fun z => annihilate z u Y)
  (φ x : ℂ) • (directionG textureCutoff E (whitneyKernel .d2 L ς kc E)
    (wideBlochDir E b' χ) (embedConjSpinor χ v) x).ofLp

lemma modTexVec_wide_eq_wideWeightedG {I J E : Region .d2 L} (_hX : layer I J ⊆ E)
    (ς : ℝ) (kc : ℕ) (b' : Sites .d2 L → ℝ) (χ : Sites .d2 L → Spinor)
    (φ : Sites .d2 L → ℝ) {ξ : Sites .d2 L → Spinor}
    (hsame : ∀ z ∈ layer I J, φ z ≠ 0 → ξ z = wideSpin E b' χ z)
    (u : Fock ↥E) (Y : Finset ↥E) (x : ↥(layer I J)) :
    modTexVec φ (wideTextureRows (layer I J) E ς kc b' χ) ξ u Y x =
      wideWeightedG E ς kc b' χ φ u Y x.val := by
  let v := extendAmp E (fun z => annihilate z u Y)
  have he : (∑ z, wideTextureRows (layer I J) E ς kc b' χ x z * annihilate z u Y) =
      wideTextureT textureCutoff E ς kc b' χ (wideSpin E b' χ) v x.val := by
    rw [← wideTextureRows_apply (layer I J) E ς kc b' χ v x]
    exact Finset.sum_congr rfl fun z _ => by simp [v, extendAmp, z.property]
  by_cases hx : φ x.val = 0
  · simp [modTexVec, wideWeightedG, hx]
  have hmod : modTexVec φ (wideTextureRows (layer I J) E ς kc b' χ) ξ u Y x =
      ((φ x.val : ℂ) * wideTextureT textureCutoff E ς kc b' χ (wideSpin E b' χ) v x.val) •
        star (wideSpin E b' χ x.val) := by
    unfold modTexVec
    rw [hsame _ x.property hx]
    exact congrArg (fun c : ℂ => ((φ x.val : ℂ) * c) • star (wideSpin E b' χ x.val)) he
  rw [hmod]
  dsimp only [wideWeightedG]
  have hfac := direction_factor (E := E) (S := whitneyKernel .d2 L ς kc E)
    isTextureCutoff_textureCutoff (wideBlochDir E b' χ) χ (wideSpin E b' χ) v x.val
    (wideSpin_unit E b' χ x.val) (wideSpin_dir_aligned E b' χ x.val)
  rw [hfac]
  funext i
  simp [embedSpinor, wideTextureT]
  ring

/-- Wide-window exterior bond energy `∑_{a,i,Y} ‖φ G_ω(y) - φ G_ω(x)‖²`. -/
def wideExteriorPair (W : Region .d2 L) (ς : ℝ) (kc : ℕ) (b' : Sites .d2 L → ℝ)
    (χ : Sites .d2 L → Spinor) (φ : Sites .d2 L → ℝ) {κ : Type} [Fintype κ]
    (F : κ → TJConf ↥W → Fock ↥Wᶜ) (x y : Sites .d2 L) : ℝ :=
  ∑ a, ∑ i, ∑ Y,
    sq2 (wideWeightedG Wᶜ ς kc b' χ φ (F i a) Y y - wideWeightedG Wᶜ ς kc b' χ φ (F i a) Y x)

def wideExteriorEnergy (W : Region .d2 L) (ς : ℝ) (kc : ℕ) (b' : Sites .d2 L → ℝ)
    (χ : Sites .d2 L → Spinor) (φ : Sites .d2 L → ℝ) {κ : Type} [Fintype κ]
    (F : κ → TJConf ↥W → Fock ↥Wᶜ) : ℝ :=
  (∑ e ∈ bonds .d2 L Wᶜ, wideExteriorPair W ς kc b' χ φ F e.1 e.2) / 2

theorem wideChannel_energy_eq_exterior {I J W : Region .d2 L} (hX : layer I J ⊆ Wᶜ)
    (ς : ℝ) (kc : ℕ) (b' : Sites .d2 L → ℝ) (χ : Sites .d2 L → Spinor)
    (φ : Sites .d2 L → ℝ) {ξ : Sites .d2 L → Spinor}
    (hsame : ∀ z ∈ layer I J, φ z ≠ 0 → ξ z = wideSpin Wᶜ b' χ z)
    (hz : ∀ e ∈ bonds .d2 L Wᶜ, e ∉ bonds .d2 L (layer I J) → φ e.1 = 0 ∧ φ e.2 = 0)
    {κ : Type} [Fintype κ] (F : κ → TJConf ↥W → Fock ↥Wᶜ) :
    layerPairs (channelPair φ (wideTextureRows (layer I J) Wᶜ ς kc b' χ) ξ F) =
      wideExteriorEnergy W ς kc b' χ φ F := by
  unfold layerPairs wideExteriorEnergy
  refine congrArg (· / 2) (Eq.trans ?_ (Finset.sum_subset (Crude.bonds_mono hX) ?_))
  · refine Finset.sum_congr rfl fun e he => ?_
    have hm := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    simp only [hm, and_self, ↓reduceDIte]
    unfold channelPair wideExteriorPair
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun Y _ => ?_
    congr 1
    exact congrArg₂ (· - ·)
      (modTexVec_wide_eq_wideWeightedG hX ς kc b' χ φ hsame (F i a) Y ⟨e.2, hm.2⟩)
      (modTexVec_wide_eq_wideWeightedG hX ς kc b' χ φ hsame (F i a) Y ⟨e.1, hm.1⟩)
  · intro e he hn
    obtain ⟨h₁, h₂⟩ := hz _ he hn
    simp [wideExteriorPair, wideWeightedG, h₁, h₂, sq2]

lemma wideChannelEnergy_congr {I J W : Region .d2 L} {κ : Type} [Fintype κ]
    {φ : Sites .d2 L → ℝ} {T : Matrix ↥(layer I J) ↥Wᶜ ℂ} {mult : Sites .d2 L → ℂ}
    {ξ ξ₀ : Sites .d2 L → Spinor}
    (hp : ScaledPinned φ T mult)
    (hb : ∀ e ∈ boundary .d2 L W, e.2 ∈ layer I J)
    (hξ : ∀ z ∈ layer I J, φ z ≠ 0 → ξ z = ξ₀ z)
    (F : κ → TJConf ↥W → Fock ↥Wᶜ) :
    layerPairs (channelPair φ T ξ F) + scaledBoundarySum F ξ mult =
      layerPairs (channelPair φ T ξ₀ F) + scaledBoundarySum F ξ₀ mult := by
  have hm (u : Fock ↥Wᶜ) (X : Finset ↥Wᶜ) (z : ↥(layer I J)) :
      modTexVec φ T ξ u X z = modTexVec φ T ξ₀ u X z := by
    by_cases hz : φ z.val = 0
    · simp [modTexVec, hz]
    · rw [modTexVec, modTexVec, hξ _ z.property hz]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg layerPairs (funext fun x => funext fun y => ?_)
    unfold channelPair
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun Y _ => ?_
    congr 1
    exact congrArg₂ (· - ·) (hm (F i a) Y y) (hm (F i a) Y x)
  · unfold scaledBoundarySum
    refine Finset.sum_congr rfl fun e he => ?_
    have heq := hξ _ (hb e he) (by rw [(hp e he (hb e he)).1]; norm_num)
    simp only [heq]

end WideTransferRows

/-! ### Part 2: Measurability of wide-window spinors, transfer rows, and boundary costs -/

section WideMeasurability

variable {Ω : Type} [MeasurableSpace Ω]

lemma measurable_wideBlochDir (E : Region .d2 L) (b' : Sites .d2 L → ℝ)
    {χ : Ω → Sites .d2 L → Spinor} (hχ : ∀ x, Measurable (fun ω => χ ω x)) (x : Sites .d2 L) :
    Measurable fun ω => wideBlochDir E b' (χ ω) x := by
  have hb : Continuous (fun u : Spinor => blochDir u) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_pi fun i => continuous_blochVec_apply i)
  unfold wideBlochDir wideBloch
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp (measurable_pi_iff.mpr fun a => ?_)
  refine Finset.measurable_sum E fun z _ => ?_
  exact measurable_const.mul ((PiLp.continuous_apply 2 _ a).measurable.comp (hb.measurable.comp (hχ z)))

lemma measurable_wideSpin (E : Region .d2 L) (b' : Sites .d2 L → ℝ)
    {χ : Ω → Sites .d2 L → Spinor} (hχ : ∀ x, Measurable (fun ω => χ ω x)) (x : Sites .d2 L) :
    Measurable fun ω => wideSpin E b' (χ ω) x :=
  measurable_pi_iff.mpr fun j =>
    (measurable_canonicalDirSpinor j).comp (measurable_wideBlochDir E b' hχ x)

lemma measurable_wideBoundaryMult (E : Region .d2 L) (b' : Sites .d2 L → ℝ)
    {χ : Ω → Sites .d2 L → Spinor} (hχ : ∀ x, Measurable (fun ω => χ ω x)) (y : Sites .d2 L) :
    Measurable fun ω => wideBoundaryMult E b' (χ ω) y := by
  have hc : Continuous textureCutoff := (textureCutoff_contDiff (n := 1)).continuous
  have ht := hc.measurable.comp (measurable_wideBlochDir E b' hχ y).norm
  refine (Complex.continuous_ofReal.measurable.comp ht).mul ?_
  unfold ip dotProduct
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (Complex.continuous_conj.measurable.comp ((measurable_pi_apply i).comp (hχ y))).mul
    ((measurable_pi_apply i).comp (measurable_wideSpin E b' hχ y))

lemma measurable_wideTextureRows {X E : Region .d2 L} (ς : ℝ) (kc : ℕ) (b' : Sites .d2 L → ℝ)
    {χ : Ω → Sites .d2 L → Spinor} (hχ : ∀ x, Measurable (fun ω => χ ω x))
    (x : ↥X) (y : ↥E) :
    Measurable fun ω => wideTextureRows X E ς kc b' (χ ω) x y := by
  have hc : Continuous textureCutoff := (textureCutoff_contDiff (n := 1)).continuous
  have ht := hc.measurable.comp (measurable_wideBlochDir E b' hχ x.val).norm
  refine ((Complex.continuous_ofReal.measurable.comp ht).mul measurable_const).mul ?_
  unfold ip dotProduct
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (Complex.continuous_conj.measurable.comp ((measurable_pi_apply i).comp (hχ y.val))).mul
    ((measurable_pi_apply i).comp (measurable_wideSpin E b' hχ x.val))

lemma measurable_scaledBoundarySum {W : Region .d2 L} {κ : Type} [Fintype κ]
    {F : Ω → κ → TJConf ↥W → Fock ↥Wᶜ}
    {ξ : Ω → Sites .d2 L → Spinor}
    {mult : Ω → Sites .d2 L → ℂ}
    (mF : ∀ i a Y, Measurable (fun ω => F ω i a Y))
    (mξ : ∀ x s, Measurable (fun ω => ξ ω x s))
    (mMult : ∀ x, Measurable (fun ω => mult ω x)) :
    Measurable fun ω => scaledBoundarySum (F ω) (ξ ω) (mult ω) := by
  unfold scaledBoundarySum
  refine Finset.measurable_sum _ fun e _ => ?_
  split_ifs with he
  · refine Finset.measurable_sum _ fun i _ => ?_
    unfold crossCost sideWeight outerWeight sideCross
    refine (Measurable.add ?_ ?_).sub (measurable_const.mul ?_)
    · refine Finset.measurable_sum _ fun a _ => ?_
      by_cases ha : a ⟨e.1, he.1⟩ = none
      · simp only [ite_eq_left ha, PiLp.norm_sq_eq_of_L2]
        exact Finset.measurable_sum _ fun Y _ => (mF i a Y).norm.pow_const _
      · simp only [ite_eq_right ha]; exact measurable_const
    · refine Finset.measurable_sum _ fun a _ => ?_
      simp only [PiLp.norm_sq_eq_of_L2, PiLp.smul_apply, smul_eq_mul]
      exact Finset.measurable_sum _ fun Y _ =>
        ((mMult e.2).mul (measurable_ann (mF i a) ⟨e.2, he.2⟩ Y)).norm.pow_const _
    · refine Finset.measurable_sum _ fun a _ => ?_
      by_cases ha : a ⟨e.1, he.1⟩ = none
      · simp only [ite_eq_left ha]
        refine Finset.measurable_sum _ fun s _ => ?_
        refine Complex.continuous_re.measurable.comp (((measurable_const.mul (mξ e.2 s)).mul ?_))
        simp only [PiLp.inner_apply, RCLike.inner_apply, PiLp.smul_apply, smul_eq_mul]
        refine Finset.measurable_sum _ fun Y _ => ?_
        exact (mF i a Y).mul (Complex.continuous_conj.measurable.comp
          ((mMult e.2).mul (measurable_ann (mF i (Function.update a ⟨e.1, he.1⟩ (some s))) ⟨e.2, he.2⟩ Y)))
      · simp only [ite_eq_right ha]; exact measurable_const
  · exact measurable_const

end WideMeasurability

/-! ### Part 3: Wide-window `WideGluing` and `WideGluing.surface_comparison` -/

section WideGluing2D

variable {R w ς ζ τ : ℝ} {kc : ℕ} {I J W : Region .d2 L}
    {P P' : Finset (Region .d2 L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

/-- Wide-window spinor field `ξ_ω` on one side `s : Side W τ P ι κ`. -/
def sideWideSpin (s : Side W τ P ι κ) (ς ζ R : ℝ) (ω : ReadSpace W τ P ι) : Sites .d2 L → Spinor :=
  wideSpin Wᶜ (wideRadius2D ς ζ R W) (labelSpinor Wᶜ s.cell ω.2)

/-- Wide-window Bloch unit vector `n_ω = blochVec (sideWideSpin ...)`. -/
def sideWideDir (s : Side W τ P ι κ) (ς ζ R : ℝ) (ω : ReadSpace W τ P ι) (x : Sites .d2 L) :
    Fin 3 → ℝ :=
  blochVec (sideWideSpin s ς ζ R ω x)

/-- Wide-window transfer matrix `T_ω` on `X ⊆ Wᶜ`. -/
def sideWideT (s : Side W τ P ι κ) (X : Region .d2 L) (ς ζ R : ℝ) (kc : ℕ)
    (ω : ReadSpace W τ P ι) : Matrix ↥X ↥Wᶜ ℂ :=
  wideTextureRows X Wᶜ ς kc (wideRadius2D ς ζ R W) (labelSpinor Wᶜ s.cell ω.2)

/-- Wide-window boundary multiplier `t_ω(y)` on side `s`. -/
def sideWideMult (s : Side W τ P ι κ) (ς ζ R : ℝ) (ω : ReadSpace W τ P ι) : Sites .d2 L → ℂ :=
  wideBoundaryMult Wᶜ (wideRadius2D ς ζ R W) (labelSpinor Wᶜ s.cell ω.2)

/-- Wide-window one-side channel kinetic charge (exterior bonds + attenuated boundary sum). -/
def sideWideCharge (s : Side W τ P ι κ) (R w ς ζ : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) : ℝ :=
  wideExteriorEnergy W ς kc (wideRadius2D ς ζ R W) (labelSpinor Wᶜ s.cell ω.2)
    (s.keep R w ω) (s.f ω) +
    scaledBoundarySum (s.f ω) (sideWideSpin s ς ζ R ω) (sideWideMult s ς ζ R ω)

/-- Wide-window one-side channel occupation count on `layer I J`. -/
def sideWideChannelCount (u : Side W τ P ι κ) (ω : ReadSpace W τ P ι)
    (v : Sites .d2 L → Spinor) (I J : Region .d2 L) (R w ς ζ : ℝ) (kc : ℕ) : ℝ :=
  ∑ z : ↥(layer I J), ∑ a, ∑ i, ∑ Y,
    sq2 (modTexVec (u.keep R w ω) (sideWideT u (layer I J) ς ζ R kc ω) v (u.f ω i a) Y z)

def sideWideCount (u : Side W τ P ι κ) (I J : Region .d2 L) (R w ς ζ : ℝ) (kc : ℕ)
    (ω : ReadSpace W τ P ι) : ℝ :=
  sideWideChannelCount u ω (sideWideSpin u ς ζ R ω) I J R w ς ζ kc

def sideWidePrice (u : Side W τ P ι κ) (I J : Region .d2 L) (R w ς ζ μ : ℝ) (kc : ℕ)
    (ω : ReadSpace W τ P ι) : ℝ :=
  R ^ 2 * sideWideCharge u R w ς ζ kc ω - μ * sideWideCount u I J R w ς ζ kc ω

section SideWideBasic
omit [Fintype ι] [DecidableEq ι]

lemma sideWideSpin_unit (s : Side W τ P ι κ) (ς ζ R : ℝ) (ω : ReadSpace W τ P ι)
    (x : Sites .d2 L) : sq2 (sideWideSpin s ς ζ R ω x) = 1 :=
  wideSpin_unit Wᶜ (wideRadius2D ς ζ R W) (labelSpinor Wᶜ s.cell ω.2) x

lemma sideWideDir_unit (s : Side W τ P ι κ) (ς ζ R : ℝ) (ω : ReadSpace W τ P ι)
    (x : Sites .d2 L) : GluePrice.vecNormSq (sideWideDir s ς ζ R ω x) = 1 :=
  spin_dir_unit (sideWideSpin_unit s ς ζ R ω x)

lemma measurable_sideWideSpin (s : Side W τ P ι κ) (ς ζ R : ℝ) (x : Sites .d2 L) (j : Fin 2) :
    Measurable fun ω : ReadSpace W τ P ι => sideWideSpin s ς ζ R ω x j :=
  (measurable_pi_apply j).comp
    ((measurable_wideSpin Wᶜ (wideRadius2D ς ζ R W) (measurable_labelSpinor Wᶜ s.cell) x).comp
      measurable_snd)

lemma measurable_sideWideT (s : Side W τ P ι κ) (X : Region .d2 L) (ς ζ R : ℝ) (kc : ℕ)
    (x : ↥X) (y : ↥Wᶜ) :
    Measurable fun ω : ReadSpace W τ P ι => sideWideT s X ς ζ R kc ω x y :=
  (measurable_wideTextureRows ς kc (wideRadius2D ς ζ R W) (measurable_labelSpinor Wᶜ s.cell) x y).comp
    measurable_snd

lemma measurable_sideWideMult (s : Side W τ P ι κ) (ς ζ R : ℝ) (x : Sites .d2 L) :
    Measurable fun ω : ReadSpace W τ P ι => sideWideMult s ς ζ R ω x :=
  (measurable_wideBoundaryMult Wᶜ (wideRadius2D ς ζ R W) (measurable_labelSpinor Wᶜ s.cell) x).comp
    measurable_snd

lemma sideWideT_contraction (s : Side W τ P ι κ) {X : Region .d2 L} (hX : X ⊆ Wᶜ)
    (ς ζ R : ℝ) {kc : ℕ} (hL : 2 ^ kc ∣ L) (ω : ReadSpace W τ P ι) :
    (1 - sideWideT s X ς ζ R kc ω * (sideWideT s X ς ζ R kc ω)ᴴ).PosSemidef :=
  wideTextureRows_contraction hX hL (wideRadius2D ς ζ R W)
    (fun x _ => labelSpinor_unit Wᶜ s.cell ω.2 x)

lemma sideWide_pin (s : Side W τ P ι κ) (I J : Region .d2 L) {ς : ℝ}
    (hς : 0 < ς) (hsmall : ς < 1) (hw : 1 ≤ w) (hR : 1 ≤ R) (ζ : ℝ) (kc : ℕ)
    (ω : ReadSpace W τ P ι) :
    ScaledPinned (s.keep R w ω) (sideWideT s (layer I J) ς ζ R kc ω) (sideWideMult s ς ζ R ω) :=
  scaledPinned_wide_retained hς hsmall hw hR (wideRadius2D ς ζ R W)
    (s.g ω) (fun z => (s.bound ω z).1.2) (labelSpinor Wᶜ s.cell ω.2)

end SideWideBasic

/-- Wide-window gluing data for two sides `s` (on `I`) and `r` (on `J`), matching `JointState.Gluing`
with wide-window spinors `sideWideSpin` and transfer matrices `sideWideT`. -/
structure WideGluing (R w ς ζ : ℝ) (kc : ℕ) (s : Side I τ P ι κ) (r : Side J τ P' ι' κ')
    (K H : Type) [Fintype H] where
  hR : 1 ≤ R
  hw : 1 ≤ w
  hς : 0 < ς
  small : ς < 1
  divides : 2 ^ kc ∣ L
  wide : Wide R w I J
  spin : ReadPair I J τ P P' ι ι' → Sites .d2 L → Spinor
  norm : ∀ ω, ∀ x ∈ layer I J, sq2 (spin ω x) = 1
  first : ∀ ω, ∀ x ∈ layer I J, depth R I x < 2 * w → spin ω x = sideWideSpin s ς ζ R ω.1 x
  second : ∀ ω, ∀ x ∈ layer I J, depth R J x < 2 * w → spin ω x = sideWideSpin r ς ζ R ω.2 x
  mSpin : ∀ x t, Measurable (fun ω => spin ω x t)
  patches : Finset K
  Γ : Matrix (Sites .d2 L) (Sites .d2 L) ℝ
  proj : IsRealProjKernel Γ
  θ : ReadPair I J τ P P' ι ι' → K → Sites .d2 L → ℝ
  c : ReadPair I J τ P P' ι ι' → K → Sites .d2 L → ℂ
  cover : ∀ ω, ∀ x ∈ layer I J, ∑ k ∈ patches, (θ ω k x) ^ 2 * ‖c ω k x‖ ^ 2 ≤ 1
  mθ : ∀ k z, Measurable (fun ω => θ ω k z)
  mc : ∀ k z, Measurable (fun ω => c ω k z)
  free : ReadPair I J τ P P' ι ι' → Region .d2 L
  subset : ∀ ω, free ω ⊆ layer I J
  away : ∀ ω, ∀ z ∈ free ω,
    (s.g ω.1 z = 0 ∧ 2 ≤ depth R I z ∧ depth R I z ≤ 4 * w ∧ 2 * w ≤ depth R J z) ∨
    (r.g ω.2 z = 0 ∧ 2 ≤ depth R J z ∧ depth R J z ≤ 4 * w ∧ 2 * w ≤ depth R I z)
  mFree : ∀ z, MeasurableSet {ω | z ∈ free ω}
  state : ∀ ω, Cfg ↥(free ω) → EuclideanSpace ℂ H
  unit : ∀ ω, (∑ σ, ‖state ω σ‖ ^ 2) = 1
  mState : ∀ (σ : Cfg (Sites .d2 L)) k, Measurable (fun ω => state ω (fun z => σ z.val) k)

namespace WideGluing

variable {K H : Type} [Fintype H] {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}
  (G : WideGluing R w ς ζ kc s r K H)

section BasicProps
omit [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

include G in lemma pos : 0 < w := lt_of_lt_of_le zero_lt_one G.hw
include G in lemma hd : Disjoint I J := G.wide.disjoint G.pos
include G in lemma separated : ∀ x ∈ I, ∀ y ∈ J, ¬(torusGraph 2 L).Adj x y :=
  G.wide.separated G.hw G.hR

def weight (_G : WideGluing R w ς ζ kc s r K H) (ω : ReadPair I J τ P P' ι ι') (z : Sites .d2 L) : ℝ :=
  s.sea R w ω.1 z * r.sea R w ω.2 z

lemma mWeight (z : Sites .d2 L) : Measurable (fun ω => G.weight ω z) :=
  ((s.mSea R w z).comp measurable_fst).mul ((r.mSea R w z).comp measurable_snd)

lemma budget (ω : ReadPair I J τ P P' ι ι') (z : Sites .d2 L) :
    (s.keep R w ω.1 z) ^ 2 + (G.weight ω z) ^ 2 + (r.keep R w ω.2 z) ^ 2 ≤ 1 := by
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ := s.bound ω.1 z
  obtain ⟨⟨h₅, h₆⟩, ⟨h₇, h₈⟩⟩ := r.bound ω.2 z
  exact joint_weights_sq_sum_le_one G.pos h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    (G.wide.zero_product G.pos (s.g ω.1) (r.g ω.2) z)

lemma vanish (ω : ReadPair I J τ P P' ι ι') (z : Sites .d2 L) (hz : z ∈ G.free ω) :
    s.keep R w ω.1 z = 0 ∧ r.keep R w ω.2 z = 0 ∧ G.weight ω z = 0 := by
  rcases G.away ω z hz with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
  · refine ⟨keepWeight_eq_zero_of_bad_ge_two h₁ h₂, retained_zero G.pos _ h₄, ?_⟩
    unfold weight Side.sea
    rw [oneSideSeaWeight_eq_zero_of_bad_le_four_w h₁ h₃, zero_mul]
  · refine ⟨retained_zero G.pos _ h₄, keepWeight_eq_zero_of_bad_ge_two h₁ h₂, ?_⟩
    unfold weight Side.sea
    rw [oneSideSeaWeight_eq_zero_of_bad_le_four_w h₁ h₃, mul_zero]

def gamma (ω : ReadPair I J τ P P' ι ι') := seaGamma0 G.patches G.Γ (G.θ ω) (G.c ω) (layer I J)

lemma positive (ω : ReadPair I J τ P P' ι ι') : (G.gamma ω).PosSemidef :=
  seaGamma0_posSemidef _ G.proj _ _ _

lemma bounded (ω : ReadPair I J τ P P' ι ι') : (1 - G.gamma ω).PosSemidef :=
  one_sub_seaGamma0_posSemidef _ G.proj _ _ _ (fun x => G.cover ω _ x.property)

lemma mGamma (x y : ↥(layer I J)) : Measurable (fun ω => G.gamma ω x y) := by
  simp only [gamma, seaGamma0, Matrix.of_apply]
  refine Finset.measurable_sum _ fun k _ => ?_
  exact (((Complex.continuous_ofReal.measurable.comp (G.mθ k x.val)).mul
    (G.mc k x.val)).mul measurable_const).mul
      ((Complex.continuous_conj.measurable.comp (G.mc k y.val)).mul
        (Complex.continuous_ofReal.measurable.comp (G.mθ k y.val)))

end BasicProps

def wave (ω : ReadPair I J τ P P' ι ι') :=
  jointWaveFixed G.hd (s.f ω.1) (r.f ω.2)
    (sideWideT_contraction s (X := layer I J) Finset.inter_subset_left ς ζ R G.divides ω.1)
    (sideWideT_contraction r (X := layer I J) Finset.inter_subset_right ς ζ R G.divides ω.2)
    (s.keep R w ω.1) (r.keep R w ω.2) (G.weight ω) (fun z _ => G.budget ω z)
    (G.positive ω) (G.bounded ω) (G.free ω) (G.state ω) (G.spin ω)

def seaCount (ω : ReadPair I J τ P P' ι ι') : ℝ :=
  (s.mass ω.1 * r.mass ω.2) * ∑ z : ↥(layer I J), (G.weight ω z.val) ^ 2 * (G.gamma ω z z).re

def seaEnergy (ω : ReadPair I J τ P P' ι ι') : ℝ :=
  s.mass ω.1 * r.mass ω.2 * layerPairs (seaPairForm (G.weight ω) (G.gamma ω) (G.spin ω))

def seaPrice (μ : ℝ) (ω : ReadPair I J τ P P' ι ι') : ℝ :=
  R ^ 2 * G.seaEnergy ω - μ * G.seaCount ω

def freeCount (ω : ReadPair I J τ P P' ι ι') : ℝ :=
  s.mass ω.1 * r.mass ω.2 * ((G.free ω).card : ℝ)

omit [Fintype ι'] [DecidableEq ι'] in
lemma charge_first (ω : ReadPair I J τ P P' ι ι') :
    layerPairs (channelPair (s.keep R w ω.1) (sideWideT s (layer I J) ς ζ R kc ω.1)
        (G.spin ω) (s.f ω.1)) +
      scaledBoundarySum (s.f ω.1) (G.spin ω) (sideWideMult s ς ζ R ω.1) =
    sideWideCharge s R w ς ζ kc ω.1 := by
  have hp := sideWide_pin s I J G.hς G.small G.hw G.hR ζ kc ω.1
  have hc (z : Sites .d2 L) (hz : z ∈ layer I J) (hne : s.keep R w ω.1 z ≠ 0) :
      G.spin ω z = sideWideSpin s ς ζ R ω.1 z :=
    G.first ω z hz (lt_of_not_ge fun h => hne (retained_zero G.pos _ h))
  refine (wideChannelEnergy_congr hp (fun _ he => boundary_snd_mem_layer_left G.separated he)
    hc (s.f ω.1)).trans ?_
  unfold sideWideCharge
  congr 1
  exact wideChannel_energy_eq_exterior Finset.inter_subset_left ς kc (wideRadius2D ς ζ R I)
    (labelSpinor Iᶜ s.cell ω.1.2) (s.keep R w ω.1) (fun _ _ _ => rfl)
    (G.wide.zero_bonds G.hw G.hR _) (s.f ω.1)

omit [Fintype ι] [DecidableEq ι] in
lemma charge_second (ω : ReadPair I J τ P P' ι ι') :
    layerPairs (channelPair (r.keep R w ω.2) (sideWideT r (layer I J) ς ζ R kc ω.2)
        (G.spin ω) (r.f ω.2)) +
      scaledBoundarySum (r.f ω.2) (G.spin ω) (sideWideMult r ς ζ R ω.2) =
    sideWideCharge r R w ς ζ kc ω.2 := by
  have hp := sideWide_pin r I J G.hς G.small G.hw G.hR ζ kc ω.2
  have hc (z : Sites .d2 L) (hz : z ∈ layer I J) (hne : r.keep R w ω.2 z ≠ 0) :
      G.spin ω z = sideWideSpin r ς ζ R ω.2 z :=
    G.second ω z hz (lt_of_not_ge fun h => hne (retained_zero G.pos _ h))
  refine (wideChannelEnergy_congr hp (fun _ he => boundary_snd_mem_layer_right G.separated he)
    hc (r.f ω.2)).trans ?_
  unfold sideWideCharge
  congr 1
  exact wideChannel_energy_eq_exterior Finset.inter_subset_right ς kc (wideRadius2D ς ζ R J)
    (labelSpinor Jᶜ r.cell ω.2.2) (r.keep R w ω.2) (fun _ _ _ => rfl)
    (by rw [layer_comm I J]; exact G.wide.symm.zero_bonds G.hw G.hR _) (r.f ω.2)

lemma kinetic_at (hs : SectorMixture r.wave) (ω : ReadPair I J τ P P' ι ι') :
    kinetic .d2 Finset.univ (G.wave ω) - kinetic .d2 I (G.wave ω) - kinetic .d2 J (G.wave ω) =
      r.mass ω.2 * sideWideCharge s R w ς ζ kc ω.1 +
      s.mass ω.1 * sideWideCharge r R w ς ζ kc ω.2 + G.seaEnergy ω := by
  rw [← G.charge_first ω, ← G.charge_second ω]
  exact jointWaveFixed_kinetic_scaled G.hd (s.f ω.1) (readFock_mixture J r.cell r.wave hs ω.2)
    (sideWideT_contraction s Finset.inter_subset_left ς ζ R G.divides ω.1)
    (sideWideT_contraction r Finset.inter_subset_right ς ζ R G.divides ω.2)
    (s.keep R w ω.1) (r.keep R w ω.2) (G.weight ω) (fun z _ => G.budget ω z)
    (G.positive ω) (G.bounded ω) (G.subset ω) (G.vanish ω) (G.unit ω) (G.norm ω)
    G.separated (sideWide_pin s I J G.hς G.small G.hw G.hR ζ kc ω.1)
      (sideWide_pin r I J G.hς G.small G.hw G.hR ζ kc ω.2)

lemma count_at (hs : SectorMixture r.wave) (ω : ReadPair I J τ P P' ι ι') :
    occupation .d2 (layer I J) (G.wave ω) =
      r.mass ω.2 * sideWideCount s I J R w ς ζ kc ω.1 +
      s.mass ω.1 * sideWideCount r I J R w ς ζ kc ω.2 + G.seaCount ω := by
  have h1 := jointWaveFixed_occupation_layer G.hd (s.f ω.1)
    (readFock_mixture J r.cell r.wave hs ω.2)
    (sideWideT_contraction s Finset.inter_subset_left ς ζ R G.divides ω.1)
    (sideWideT_contraction r Finset.inter_subset_right ς ζ R G.divides ω.2)
    (s.keep R w ω.1) (r.keep R w ω.2) (G.weight ω) (fun z _ => G.budget ω z)
    (G.positive ω) (G.bounded ω) (G.subset ω) (G.vanish ω) (G.unit ω)
    (fun z hz _ => G.norm ω z hz)
  have hc1 : sideWideChannelCount s ω.1 (G.spin ω) I J R w ς ζ kc =
      sideWideCount s I J R w ς ζ kc ω.1 := by
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun Y _ => ?_
    by_cases hz : depth R I z.val < 2 * w
    · simp only [modTexVec, G.first ω z.val z.property hz]
    · have he : s.keep R w ω.1 z.val = 0 := retained_zero G.pos _ (le_of_not_gt hz)
      simp [modTexVec, he]
  have hc2 : sideWideChannelCount r ω.2 (G.spin ω) I J R w ς ζ kc =
      sideWideCount r I J R w ς ζ kc ω.2 := by
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun Y _ => ?_
    by_cases hz : depth R J z.val < 2 * w
    · simp only [modTexVec, G.second ω z.val z.property hz]
    · have he : r.keep R w ω.2 z.val = 0 := retained_zero G.pos _ (le_of_not_gt hz)
      simp [modTexVec, he]
  rw [← hc1, ← hc2]
  exact h1

lemma wave_mixture (h₁ : SectorMixture s.wave) (h₂ : SectorMixture r.wave)
    (ω : ReadPair I J τ P P' ι ι') : SectorMixture (G.wave ω) :=
  jointWaveFixed_sectors G.hd (s.f ω.1) (r.f ω.2)
    (sideWideT_contraction s Finset.inter_subset_left ς ζ R G.divides ω.1)
    (sideWideT_contraction r Finset.inter_subset_right ς ζ R G.divides ω.2)
    (s.keep R w ω.1) (r.keep R w ω.2) (G.weight ω) (fun z _ => G.budget ω z)
    (G.positive ω) (G.bounded ω) (G.free ω) (G.state ω) (G.spin ω)
    (readFock_mixture I s.cell s.wave h₁ ω.1)
    (readFock_mixture J r.cell r.wave h₂ ω.2)

lemma seaEnergy_nonneg (ω : ReadPair I J τ P P' ι ι') : 0 ≤ G.seaEnergy ω :=
  mul_nonneg (mul_nonneg (nsqSide_nonneg _) (nsqSide_nonneg _))
    (sea_nonneg G.patches G.proj (G.weight ω) (G.θ ω) (G.c ω) (G.spin ω) (G.norm ω))

lemma seaCount_nonneg (ω : ReadPair I J τ P P' ι ι') : 0 ≤ G.seaCount ω :=
  mul_nonneg (mul_nonneg (nsqSide_nonneg _) (nsqSide_nonneg _))
    (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (sq_nonneg _) (Complex.nonneg_iff.mp (G.positive ω).diag_nonneg).1)

lemma sideWideCount_nonneg (u : Side W τ P ι κ) (I J : Region .d2 L) (R w ς ζ : ℝ) (kc : ℕ)
    (ω : ReadSpace W τ P ι) : 0 ≤ sideWideCount u I J R w ς ζ kc ω :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sideWideCount_measurable (u : Side W τ P ι κ) (I J : Region .d2 L) (R w ς ζ : ℝ) (kc : ℕ) :
    Measurable (sideWideCount u I J R w ς ζ kc) := by
  unfold sideWideCount sideWideChannelCount sq2
  refine Finset.measurable_sum _ fun z _ => Finset.measurable_sum _ fun a _ =>
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun Y _ =>
    Finset.measurable_sum _ fun j _ => ?_
  exact (measurable_modTexVec (F := u.f) (readFock_measurable W u.cell u.wave)
    (measurable_sideWideSpin u ς ζ R) (u.mKeep R w) (measurable_sideWideT u (layer I J) ς ζ R kc)
    i a Y z j).norm.pow_const _

lemma sideWideCharge_meas_nonneg (u : Side W τ P ι κ) (_hς : 0 < ς) (hw : 1 ≤ w) (hR : 1 ≤ R)
    (h : Wide R w W J) :
    Measurable (sideWideCharge u R w ς ζ kc) ∧ ∀ ω, 0 ≤ sideWideCharge u R w ς ζ kc ω := by
  have he : sideWideCharge u R w ς ζ kc = fun ω =>
      layerPairs (channelPair (u.keep R w ω) (sideWideT u (layer W J) ς ζ R kc ω)
        (sideWideSpin u ς ζ R ω) (u.f ω)) +
      scaledBoundarySum (u.f ω) (sideWideSpin u ς ζ R ω) (sideWideMult u ς ζ R ω) := by
    funext ω
    unfold sideWideCharge
    congr 1
    exact (wideChannel_energy_eq_exterior Finset.inter_subset_left ς kc (wideRadius2D ς ζ R W)
      (labelSpinor Wᶜ u.cell ω.2) (u.keep R w ω) (fun _ _ _ => rfl)
      (h.zero_bonds hw hR _) (u.f ω)).symm
  rw [he]
  refine ⟨(measurable_layer_channel (readFock_measurable W u.cell u.wave)
    (measurable_sideWideSpin u ς ζ R) (u.mKeep R w)
    (measurable_sideWideT u (layer W J) ς ζ R kc)).add
    (measurable_scaledBoundarySum (readFock_measurable W u.cell u.wave)
      (measurable_sideWideSpin u ς ζ R) (measurable_sideWideMult u ς ζ R)), fun ω => ?_⟩
  refine add_nonneg (layerPairs_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _)
    (scaledBoundarySum_nonneg _ (sideWideSpin_unit u ς ζ R ω) _)

set_option maxHeartbeats 1600000 in
theorem exists_wave (hτ : 0 < τ) (hs : SectorMixture r.wave) :
    ∃ Ξ : TJConf (Sites .d2 L) → EuclideanSpace ℂ (TJConf (Sites .d2 L)),
      Resolves (Gluing.productMeasure I J τ P P' ι ι') G.wave Ξ ∧
      complexReduced I Ξ = complexReduced I s.wave ∧
      complexReduced J Ξ = complexReduced J r.wave ∧ nsq Ξ = 1 ∧
      SameReducedState I Ξ s.wave ∧ SameReducedState J Ξ r.wave ∧
      (occupation .d2 (layer I J) Ξ =
        ∫ ω, (r.mass ω.2 * sideWideCount s I J R w ς ζ kc ω.1 +
          s.mass ω.1 * sideWideCount r I J R w ς ζ kc ω.2 + G.seaCount ω)
          ∂Gluing.productMeasure I J τ P P' ι ι') ∧
      occupation .d2 Finset.univ Ξ = occupation .d2 I s.wave + occupation .d2 J r.wave +
        occupation .d2 (layer I J) Ξ := by
  obtain ⟨Ξ, hres, hi, hj, hn, hi', hj', _, _, _, _, hocc, hall⟩ :=
    joint_read_product G.hd hτ s.disjoint r.disjoint s.outside r.outside
      s.wave s.unit r.wave r.unit hs s.cell r.cell
      (fun ω => sideWideT s (layer I J) ς ζ R kc ω.1)
      (fun ω => sideWideT_contraction s Finset.inter_subset_left ς ζ R G.divides ω.1)
      (fun ω => sideWideT r (layer I J) ς ζ R kc ω.2)
      (fun ω => sideWideT_contraction r Finset.inter_subset_right ς ζ R G.divides ω.2)
      (fun ω => s.keep R w ω.1) (fun ω => r.keep R w ω.2)
      G.weight (fun ω z _ => G.budget ω z) G.gamma G.positive G.bounded
      G.free G.subset G.vanish G.state G.unit G.spin (fun ω z hz _ => G.norm ω z hz)
      (fun x y => (measurable_sideWideT s _ ς ζ R kc x y).comp measurable_fst)
      (fun x y => (measurable_sideWideT r _ ς ζ R kc x y).comp measurable_snd)
      (fun x => (s.mKeep R w x).comp measurable_fst)
      (fun x => (r.mKeep R w x).comp measurable_snd)
      G.mWeight G.mGamma G.mFree G.mState G.mSpin
  refine ⟨Ξ, hres, hi, hj, hn, hi', hj', ?_, hall⟩
  refine (hres.2.1 (layer I J)).trans ?_
  exact integral_congr_ae (ae_of_all _ fun ω => G.count_at hs ω)

lemma integrable_freeCount (hτ : 0 < τ) :
    Integrable G.freeCount (Gluing.productMeasure I J τ P P' ι ι') := by
  have hm := (s.normal hτ).1.mul_prod (r.normal hτ).1
  have hi : Integrable (fun ω : ReadPair I J τ P P' ι ι' =>
      ∑ z : Sites .d2 L, if z ∈ G.free ω then s.mass ω.1 * r.mass ω.2 else 0)
      (Gluing.productMeasure I J τ P P' ι ι') := by
    refine integrable_finsetSum _ fun z _ => ?_
    refine (hm.indicator (G.mFree z)).congr (ae_of_all _ fun ω => ?_)
    by_cases hx : z ∈ G.free ω <;> simp [Set.indicator, hx]
  refine hi.congr (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
    Finset.univ_inter, mul_comm]
  rfl

set_option maxHeartbeats 1600000 in
/-- **2D Wide-Window Two-State Surface Energy Comparison (`WideGluing.surface_comparison`)**:
exact planar wide-window analogue of `JointState.Gluing.surface_comparison`, using
`wideTextureRows` (`wideTextureT`) and attenuated boundary hopping `scaledBoundarySum`. -/
theorem surface_comparison (hτ : 0 < τ) (hL : 4 ≤ L)
    (h₁ : SectorMixture s.wave) (h₂ : SectorMixture r.wave)
    (μ b : ℝ) (hfree : ∀ ω, b * (G.free ω).card ≤
      freeRegionSinglets (G.free ω) (G.free ω) (G.state ω)) :
    let ν := readMeasure I τ P ι
    let ρ := readMeasure J τ P' ι'
    Integrable (sideWidePrice s I J R w ς ζ μ kc) ν ∧
    Integrable (sideWidePrice r I J R w ς ζ μ kc) ρ ∧
    Integrable (G.seaPrice μ) (ν.prod ρ) ∧
    ∃ Ξ : TJConf (Sites .d2 L) →
        EuclideanSpace ℂ (Fin (Fintype.card (Sites .d2 L) + 1) × TJConf (Sites .d2 L)),
      SectorMixture Ξ ∧ nsq Ξ = 1 ∧ Resolves (ν.prod ρ) G.wave Ξ ∧
      complexReduced I Ξ = complexReduced I s.wave ∧ complexReduced J Ξ = complexReduced J r.wave ∧
      surfaceEnergy .d2 R μ Finset.univ Ξ ≤
        surfaceEnergy .d2 R μ I s.wave + surfaceEnergy .d2 R μ J r.wave +
        (∫ ω, sideWidePrice s I J R w ς ζ μ kc ω ∂ν) +
        (∫ ω, sideWidePrice r I J R w ς ζ μ kc ω ∂ρ) +
        (∫ ω, G.seaPrice μ ω ∂ν.prod ρ) +
        (exchangeDensity 2 * (layer I J).card - b * (∫ ω, G.freeCount ω ∂ν.prod ρ) +
          exchangeDensity 2 / (2 * Dim.d2.toReal) *
            ((boundary .d2 L I).card + ((boundary .d2 L J).card : ℝ))) / R ^ 2 := by
  intro ν ρ
  have := readMeasure_sigma I τ P ι
  have := readMeasure_sigma J τ P' ι'
  obtain ⟨Ξ₀, hΞ₀, hi₀, hj₀, hn₀, hri₀, hrj₀, hocc₀, _⟩ := G.exists_wave hτ h₂
  -- Separate occupation integrals:
  have hi_occ_layer : Integrable (fun ω => occupation .d2 (layer I J) (G.wave ω)) (ν.prod ρ) := by
    unfold occupation
    refine integrable_finsetSum _ fun η _ => ?_
    have hi_norm : Integrable (fun ω => ‖G.wave ω η‖ ^ 2) (ν.prod ρ) :=
      (integrable_inner_real_of_complex hΞ₀.2.2.2.2.1 η η).congr
        (ae_of_all _ fun ω => real_inner_self_eq_norm_sq (G.wave ω η))
    exact hi_norm.const_mul _
  have hi_occ : Integrable (fun ω => r.mass ω.2 * sideWideCount s I J R w ς ζ kc ω.1 +
      s.mass ω.1 * sideWideCount r I J R w ς ζ kc ω.2 + G.seaCount ω) (ν.prod ρ) :=
    hi_occ_layer.congr (ae_of_all _ fun ω => G.count_at h₂ ω)
  have hmc_s := sideWideCount_measurable s I J R w ς ζ kc
  have hmc_r := sideWideCount_measurable r I J R w ς ζ kc
  have hms_meas : Measurable s.mass := by
    unfold Side.mass nsqSide
    refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun i _ => ?_
    simp only [PiLp.norm_sq_eq_of_L2]
    exact Finset.measurable_sum _ fun Y _ =>
      (readFock_measurable I s.cell s.wave i a Y).norm.pow_const _
  have hmr_meas : Measurable r.mass := by
    unfold Side.mass nsqSide
    refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun i _ => ?_
    simp only [PiLp.norm_sq_eq_of_L2]
    exact Finset.measurable_sum _ fun Y _ =>
      (readFock_measurable J r.cell r.wave i a Y).norm.pow_const _
  have hmc_sea : Measurable G.seaCount := by
    unfold seaCount
    refine ((hms_meas.comp measurable_fst).mul (hmr_meas.comp measurable_snd)).mul ?_
    refine Finset.measurable_sum _ fun z _ => ?_
    exact ((G.mWeight z.val).pow_const 2).mul (Complex.continuous_re.measurable.comp (G.mGamma z z))
  obtain ⟨hca, hcb, hcc, hceq⟩ := three_integrals (s.normal hτ).1 (r.normal hτ).1
    (s.normal hτ).2 (r.normal hτ).2 (fun _ => nsqSide_nonneg _) (fun _ => nsqSide_nonneg _)
    hmc_s hmc_r (sideWideCount_nonneg s I J R w ς ζ kc) (sideWideCount_nonneg r I J R w ς ζ kc)
    G.seaCount_nonneg hi_occ
  -- Separate kinetic integrals:
  have hi_kin : Integrable (fun ω => r.mass ω.2 * sideWideCharge s R w ς ζ kc ω.1 +
      s.mass ω.1 * sideWideCharge r R w ς ζ kc ω.2 + G.seaEnergy ω) (ν.prod ρ) :=
    (((Resolves.integrable_kinetic hΞ₀ Finset.univ).sub (Resolves.integrable_kinetic hΞ₀ I)).sub
      (Resolves.integrable_kinetic hΞ₀ J)).congr (ae_of_all _ fun ω => G.kinetic_at h₂ ω)
  obtain ⟨hma, hna⟩ := sideWideCharge_meas_nonneg s G.hς G.hw G.hR G.wide
  obtain ⟨hmb, hnb⟩ := sideWideCharge_meas_nonneg r G.hς G.hw G.hR G.wide.symm
  obtain ⟨hka, hkb, hkc, hkeq⟩ := three_integrals (s.normal hτ).1 (r.normal hτ).1
    (s.normal hτ).2 (r.normal hτ).2 (fun _ => nsqSide_nonneg _) (fun _ => nsqSide_nonneg _)
    hma hmb hna hnb G.seaEnergy_nonneg hi_kin
  have hkin_tot : kinetic .d2 Finset.univ Ξ₀ - kinetic .d2 I Ξ₀ - kinetic .d2 J Ξ₀ =
      (∫ ω, sideWideCharge s R w ς ζ kc ω ∂ν) + (∫ ω, sideWideCharge r R w ς ζ kc ω ∂ρ) +
      (∫ ω, G.seaEnergy ω ∂ν.prod ρ) := by
    rw [Resolves.kinetic_excess hΞ₀]
    exact (integral_congr_ae (ae_of_all _ fun ω => G.kinetic_at h₂ ω)).trans hkeq
  have hocc_tot : occupation .d2 (layer I J) Ξ₀ =
      (∫ ω, sideWideCount s I J R w ς ζ kc ω ∂ν) +
      (∫ ω, sideWideCount r I J R w ς ζ kc ω ∂ρ) +
      (∫ ω, G.seaCount ω ∂ν.prod ρ) := hocc₀.trans hceq
  -- Purify by total hole count for `SectorMixture`:
  have hF := G.wave_mixture h₁ h₂
  have hreal := Resolves.number_real hΞ₀ hF
  let Ξ := byNumber Ξ₀
  have hΞ : Resolves (ν.prod ρ) G.wave Ξ := Resolves.number hΞ₀ hF
  have hn : nsq Ξ = 1 := (byNumber_nsq Ξ₀).trans hn₀
  have hri : SameReducedState I Ξ s.wave := Eq.trans (hreal I) hri₀
  have hrj : SameReducedState J Ξ r.wave := Eq.trans (hreal J) hrj₀
  -- Exchange lower bound on `G.free`:
  have hsing_free : ∀ ω, singlets .d2 (G.free ω) (G.wave ω) =
      s.mass ω.1 * r.mass ω.2 * freeRegionSinglets (G.free ω) (G.free ω) (G.state ω) := fun ω =>
    jointWaveFixed_singlets_free G.hd (s.f ω.1) (r.f ω.2)
      (sideWideT_contraction s Finset.inter_subset_left ς ζ R G.divides ω.1)
      (sideWideT_contraction r Finset.inter_subset_right ς ζ R G.divides ω.2)
      (s.keep R w ω.1) (r.keep R w ω.2) (G.weight ω) (fun z _ => G.budget ω z)
      (G.positive ω) (G.bounded ω) (G.subset ω) (G.vanish ω) (G.unit ω)
      (fun z hz _ => G.norm ω z hz) (Finset.Subset.refl _)
  have hsing_super : ∀ ω, singlets .d2 I (G.wave ω) + singlets .d2 J (G.wave ω) +
      singlets .d2 (G.free ω) (G.wave ω) ≤ singlets .d2 Finset.univ (G.wave ω) := fun ω => by
    let U : Fin 3 → Region .d2 L := ![I, J, G.free ω]
    have hdis : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) U := by
      have hI : Disjoint I (G.free ω) := (disjoint_left_layer I J).mono_right (G.subset ω)
      have hJ : Disjoint J (G.free ω) := (disjoint_right_layer I J).mono_right (G.subset ω)
      intro i _ j _ hne
      fin_cases i <;> fin_cases j
      all_goals first | exact (hne rfl).elim | exact G.hd | exact G.hd.symm | exact hI | exact hJ | exact hI.symm | exact hJ.symm
    have h := GluePrice.singlets_superadd_disjoint .d2 _ U hdis
      (fun _ _ => Finset.subset_univ _) (G.wave ω)
    rwa [Fin.sum_univ_three] at h
  have hsing_int : ∀ Y : Region .d2 L, Integrable (fun ω => singlets .d2 Y (G.wave ω)) (ν.prod ρ) := fun Y => by
    unfold singlets
    apply Integrable.div_const
    refine integrable_finsetSum _ fun e _ => ?_
    unfold qf
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b_ _ =>
      (integrable_inner_real_of_complex hΞ.2.2.2.2.1 a b_).const_mul _
  have hsing_gain : singlets .d2 I Ξ + singlets .d2 J Ξ +
      b * (∫ ω, G.freeCount ω ∂ν.prod ρ) ≤ singlets .d2 Finset.univ Ξ := by
    have h1 := hsing_int I
    have h2 := hsing_int J
    have h3 := (G.integrable_freeCount hτ).const_mul b
    have h12 : Integrable (fun ω => singlets .d2 I (G.wave ω) + singlets .d2 J (G.wave ω)) (ν.prod ρ) :=
      h1.add h2
    simp_rw [hΞ.2.2.1]
    rw [← integral_const_mul, ← integral_add h1 h2, ← integral_add h12 h3]
    refine integral_mono (h12.add h3) (hsing_int Finset.univ) fun ω => ?_
    refine le_trans (add_le_add le_rfl ?_) (hsing_super ω)
    rw [hsing_free ω]
    change b * G.freeCount ω ≤ _
    rw [freeCount, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hfree ω) (mul_nonneg (nsqSide_nonneg _) (nsqSide_nonneg _))
  have hex : GluePrice.exchangeExcess .d2 R Finset.univ Ξ -
      GluePrice.exchangeExcess .d2 R I Ξ - GluePrice.exchangeExcess .d2 R J Ξ ≤
      (exchangeDensity 2 * (layer I J).card - b * (∫ ω, G.freeCount ω ∂ν.prod ρ) +
        exchangeDensity 2 / (2 * Dim.d2.toReal) *
          ((boundary .d2 L I).card + ((boundary .d2 L J).card : ℝ))) / R ^ 2 := by
    have hd := Sec1.dim_toReal_pos .d2
    have hc (Y : Region .d2 L) :
        exchangeDensity 2 / Dim.d2.toReal * ((bonds .d2 L Y).card / (2 : ℝ)) =
          exchangeDensity 2 * (Y.card : ℝ) -
            exchangeDensity 2 / (2 * Dim.d2.toReal) * (boundary .d2 L Y).card := by
      field_simp [hd.ne']
      linarith only [congrArg (exchangeDensity 2 * ·) (internal_count .d2 hL Y)]
    have hu : boundary .d2 L (Finset.univ : Region .d2 L) = ∅ := by ext e; simp [boundary]
    have hn' : ((Finset.univ : Region .d2 L).card : ℝ) =
        (I.card : ℝ) + J.card + (layer I J).card := by
      have hh : (I ∪ J).card + ((I ∪ J)ᶜ).card = (Finset.univ : Region .d2 L).card :=
        Finset.card_add_card_compl _
      rw [Finset.card_union_of_disjoint G.hd,
        show (I ∪ J)ᶜ = layer I J from by ext x; simp [layer]] at hh
      exact_mod_cast hh.symm
    unfold GluePrice.exchangeExcess
    simp only [Dim.toNat, hn, mul_one, hc, hu, Finset.card_empty, Nat.cast_zero, mul_zero,
      sub_zero, hn']
    rw [← sub_div, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg R)
    linarith only [hsing_gain]
  refine ⟨(hka.const_mul _).sub (hca.const_mul _),
    (hkb.const_mul _).sub (hcb.const_mul _),
    (hkc.const_mul _).sub (hcc.const_mul _),
    Ξ, byNumber_mixture Ξ₀, hn, hΞ, byNumber_preserves I h₁ hi₀, byNumber_preserves J h₂ hj₀, ?_⟩
  rw [← hri.surfaceEnergy_eq R μ (Finset.Subset.refl I),
    ← hrj.surfaceEnergy_eq R μ (Finset.Subset.refl J)]
  simp only [GluePrice.surfaceEnergy_eq_kin_occ_add_exchangeExcess, sideWidePrice, seaPrice]
  rw [integral_sub (hka.const_mul _) (hca.const_mul _),
    integral_sub (hkb.const_mul _) (hcb.const_mul _),
    integral_sub (hkc.const_mul _) (hcc.const_mul _)]
  simp only [integral_const_mul]
  have hkin_Ξ : kinetic .d2 Finset.univ Ξ - kinetic .d2 I Ξ - kinetic .d2 J Ξ =
      (∫ ω, sideWideCharge s R w ς ζ kc ω ∂ν) + (∫ ω, sideWideCharge r R w ς ζ kc ω ∂ρ) +
      (∫ ω, G.seaEnergy ω ∂ν.prod ρ) := by
    rw [(hreal Finset.univ).kinetic_eq (Finset.Subset.refl _),
      (hreal I).kinetic_eq (Finset.Subset.refl _),
      (hreal J).kinetic_eq (Finset.Subset.refl _), hkin_tot]
  have hocc_Ξ : occupation .d2 Finset.univ Ξ =
      occupation .d2 I Ξ + occupation .d2 J Ξ +
      ((∫ ω, sideWideCount s I J R w ς ζ kc ω ∂ν) +
       (∫ ω, sideWideCount r I J R w ς ζ kc ω ∂ρ) +
       (∫ ω, G.seaCount ω ∂ν.prod ρ)) := by
    rw [occupation_univ_eq_add_layer G.hd Ξ, (hreal (layer I J)).occupation_eq (Finset.Subset.refl _),
      hocc_tot]
  linear_combination hex + R ^ 2 * hkin_Ξ - μ * hocc_Ξ

end WideGluing

end WideGluing2D

end SquareTJ.WideJoin2D
