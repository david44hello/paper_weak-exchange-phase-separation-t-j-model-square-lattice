-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideCellBase2D
import Mathlib

/-!
# Holes of one cell with a general cutoff, wide window (`SquareTJ.WideCellHole2D`)

The simple estimate on an arbitrary cell and the estimate on a full cell (`WideFull2D`) are stated for
the one-body factor `factor ς ζ R kc W p` of a normalized pair `p` and for every cutoff that is at most
`keepWeight` and has the Lipschitz constant `hotKeepLipConst`. Both the ordinary retention and the
retention near hot cubes are such cutoffs.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Wide.Cell

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.Whitney WeakExchange.Reading
open WeakExchange.GluePrice WeakExchange.HotCubes
open SquareTJ SquareTJ.Statements2D SquareTJ.SurfaceTexture SquareTJ.WideJoin2D SquareTJ.WideCells2D
open SquareTJ.WideFull2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardTexture (sq2)
open scoped BigOperators Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesWideCellHole2D {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L]

private lemma localize_mul_three {n α : Type*} [Fintype n] [Fintype α]
    (PY PBE M S K : Matrix n n ℂ) (F : Matrix n α ℂ)
    (hcomm : PY * M = M * PY) (hloc : PY * S = PY * K * PBE) :
    PY * (M * (S * F)) = ((PY * M) * K) * (PBE * F) := by
  calc PY * (M * (S * F))
      = (PY * M) * S * F := by simp only [Matrix.mul_assoc]
    _ = M * (PY * S) * F := by rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = (M * PY) * K * (PBE * F) := by rw [hloc]; simp only [Matrix.mul_assoc]
    _ = ((PY * M) * K) * (PBE * F) := by rw [← hcomm]

private lemma localize_mul_four {n α : Type*} [Fintype n] [Fintype α]
    (PY PY1 PBE D M S K : Matrix n n ℂ) (F : Matrix n α ℂ)
    (hD : PY * D = PY * D * PY1) (hcomm1 : PY1 * M = M * PY1)
    (hloc1 : PY1 * S = PY1 * K * PBE) :
    PY * (D * (M * (S * F))) = (PY * D * M * K) * (PBE * F) := by
  calc PY * (D * (M * (S * F)))
      = (PY * D) * (M * (S * F)) := (Matrix.mul_assoc _ _ _).symm
    _ = ((PY * D) * PY1) * (M * (S * F)) := by congr 1
    _ = (PY * D) * (PY1 * (M * (S * F))) := Matrix.mul_assoc _ _ _
    _ = (PY * D) * ((PY1 * M) * K * (PBE * F)) := by
        rw [localize_mul_three PY1 PBE M S K F hcomm1 hloc1]
    _ = ((PY * D * PY1) * M * K) * (PBE * F) := by simp only [Matrix.mul_assoc]
    _ = (PY * D * M * K) * (PBE * F) := by rw [← hD]

private lemma block_mixed_eq {n α : Type*} [Fintype n] [Fintype α]
    (PY PBE A B : Matrix n n ℂ) (F G₁ G₂ : Matrix n α ℂ)
    (hPY : PYᴴ = PY) (hPBE : PBEᴴ = PBE)
    (h1 : PY * G₁ = A * (PBE * F)) (h2 : PY * G₂ = B * (PBE * F)) :
    PY * (G₁ * G₂ᴴ) * PY = A * (PBE * (F * Fᴴ) * PBE) * Bᴴ := by
  have lhs_eq : PY * (G₁ * G₂ᴴ) * PY = (PY * G₁) * (PY * G₂)ᴴ := by
    rw [Matrix.conjTranspose_mul, hPY]; simp only [Matrix.mul_assoc]
  rw [lhs_eq, h1, h2, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPBE]
  simp only [Matrix.mul_assoc]

private lemma block_ref_eq {n : Type*} [Fintype n]
    (PY C₁ C₂ K Γ₀ : Matrix n n ℂ) (hPY : PYᴴ = PY) :
    PY * ((C₁ * K) * Γ₀ * (C₂ * K)ᴴ) * PY =
      (PY * C₁ * K) * Γ₀ * (PY * C₂ * K)ᴴ := by
  simp only [Matrix.conjTranspose_mul, hPY, Matrix.mul_assoc]

private lemma block_ref_mul_eq {n : Type*} [Fintype n]
    (PY P K D Γ₀ : Matrix n n ℂ) (hPY : PYᴴ = PY) :
    PY * (D * ((P * K) * Γ₀ * (P * K)ᴴ) * Dᴴ) * PY =
      (PY * D * P * K) * Γ₀ * (PY * D * P * K)ᴴ := by
  simp only [Matrix.conjTranspose_mul, hPY, Matrix.mul_assoc]


theorem hole_simple_le {ς ζ R w μ : ℝ} {kc : ℕ} {W N₀ : Region .d2 L} (hI : W.Nonempty)
    (hw : 2 ≤ w) (hς : 0 < ς) (hς1 : ς ≤ 1) (hζ0 : 0 < ζ) (hζ_le : ζ ≤ 1 / 200)
    (hR : 2 / ζ ≤ R) (hr4 : 4 ≤ ς * ζ * R) (hL_r : ς * ζ * R ≤ (L : ℝ))
    (hϱ : (Nat.ceil ((R / ζ) ^ ((1 : ℝ) / 2)) : ℝ) ≤ ς * ζ * R)
    (hμ : |μ| ≤ 26) (hd : 2 ^ kc ∣ L)
    (hl : ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ)) (hu : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (K : Cells .d2 L R w) (z : Sites .d2 L) (p : Pair .d2 L) {φ : Sites .d2 L → ℝ}
    (hcut : Cutoff R w W N₀ φ) :
    cellHoleExcess K ζ μ W (factor ς ζ R kc W p) φ z ≤
      simpleConst ς ζ * p.localTrace (K.large z ∩ Wᶜ) := by
  have hw0 : 0 < w := by linarith
  let Y : Region .d2 L := K.box z ∩ away .d2 (4 * ζ * R) W
  have hY : Y ⊆ K.box z ∩ away .d2 (4 * ζ * R) (Wᶜ)ᶜ := by rw [compl_compl]
  have hR0 : 0 < R := lt_of_lt_of_le (div_pos two_pos hζ0) hR
  have hζR2 : 2 ≤ ζ * R := by
    have := (div_le_iff₀ hζ0).mp hR; linarith
  have hac_R : ((2 ^ kc : ℕ) : ℝ) + 1 ≤ R := by
    have h1 : ς * ζ ≤ 1 / 200 := by nlinarith only [hς, hς1, hζ0, hζ_le]
    nlinarith only [hu, h1, hR0, hζR2, hζ_le]
  have hY_B : Y ⊆ away .d2 (R + 1) (K.large z)ᶜ := by
    refine (hY.trans Finset.inter_subset_left).trans ((K.box_subset_away_large_compl z).trans ?_)
    exact away_mono_dist (by nlinarith only [hw, hR0, hζR2, hζ_le]) _
  have hY_E : Y ⊆ away .d2 (3 * ζ * R + 1) W := by
    have h1 := (hY.trans Finset.inter_subset_right)
    rw [compl_compl] at h1
    exact h1.trans (away_mono_dist (by linarith) W)
  let Ppair := p
  let n := fun y => blochVec (Ppair.χ y)
  let M := fun t => textureMatrix textureCutoff (wideBloch Wᶜ (wideRadius2D ς ζ R W) n t)
  let G := factor ς ζ R kc W p
  let cK : ℝ := 128 / (ς * ζ)
  have hcK_nn : 0 ≤ cK := by dsimp [cK]; positivity
  -- Mass bound via `arbitrary_cell_mass_le`:
  have hmass : smoothedMass .d2 Y G ≤ Ppair.localTrace (K.large z ∩ Wᶜ) := by
    rw [← trace_re_pair_block Ppair (K.large z ∩ Wᶜ)]
    exact arbitrary_cell_mass_le hd (hY_B.trans (away_mono_dist (by linarith) _))
      (fun x _ ψ => textureMatrix_contracts textureCutoff_mem_Icc
        (fun _ h0 => textureCutoff_eq_zero h0) _ ψ) Ppair.F
  -- Gradient bound via `wideConvKernel_grad_l1_le`:
  have hgrad : smoothedGradEnergy .d2 R Y G ≤
      2 * (21 * cK) ^ 2 * Ppair.localTrace (K.large z ∩ Wᶜ) := by
    rw [← trace_re_pair_block Ppair (K.large z ∩ Wᶜ)]
    have hn_unit : ∀ y : Sites .d2 L, euclidNorm3 (n y) ≤ 1 := fun y => by
      change vecNorm (blochVec (Ppair.χ y)) ≤ 1
      rw [← Real.sqrt_one]; apply Real.sqrt_le_sqrt
      unfold vecNormSq
      have hu : sq2 (Ppair.χ y) = 1 := Ppair.unit y
      rw [blochVec_norm_sq, hu, one_pow]
    have hgradN_le : ∀ a : Fin Dim.d2.toNat, ∀ x ∈ Y,
        euclidNorm3 (scaledGrad a R (wideBloch Wᶜ (wideRadius2D ς ζ R W) n) x) ≤ cK := by
      intro a x hx
      let x' := x + Pi.single a 1
      have hxW2 : x ∈ away .d2 (2 * ζ * R) W := away_mono_dist (by linarith) W (hY_E hx)
      have hx'W2 : x' ∈ away .d2 (2 * ζ * R) W :=
        away_mono_dist (by linarith) W (step_mem_away_of_away (hY_E hx) a)
      let Kw := wideConvKernel (L := L) (ς * ζ * R)
      let ΔK (y : Sites .d2 L) : ℝ := R * (Kw (x' - y) - Kw (x - y))
      have hvec : scaledGrad a R (wideBloch Wᶜ (wideRadius2D ς ζ R W) n) x =
          ∑ y : Sites .d2 L, fun j => ΔK y * n y j := by
        funext j
        unfold scaledGrad
        change R * (wideBloch Wᶜ (wideRadius2D ς ζ R W) n x' j -
          wideBloch Wᶜ (wideRadius2D ς ζ R W) n x j) = _
        rw [wideBloch_eq_conv_of_away hς hς1 hζ0 hR0 hr4 hL_r hϱ hI hx'W2 n j,
          wideBloch_eq_conv_of_away hς hς1 hζ0 hR0 hr4 hL_r hϱ hI hxW2 n j,
          ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun y _ => by dsimp only [ΔK]; ring
      have hnorm_sum : ∀ S : Finset (Sites .d2 L),
          euclidNorm3 (∑ y ∈ S, fun j => ΔK y * n y j) ≤
            ∑ y ∈ S, |ΔK y| * euclidNorm3 (n y) := fun S => by
        classical
        refine Finset.induction_on S (by simp [euclidNorm3_zero]) fun y S hyS ih => ?_
        rw [Finset.sum_insert hyS, Finset.sum_insert hyS, ← euclidNorm3_smul]
        exact (euclidNorm3_add_le _ _).trans (add_le_add le_rfl ih)
      rw [hvec]
      calc euclidNorm3 (∑ y : Sites .d2 L, fun j => ΔK y * n y j)
          ≤ ∑ y : Sites .d2 L, |ΔK y| * euclidNorm3 (n y) := hnorm_sum Finset.univ
        _ ≤ ∑ y : Sites .d2 L, |ΔK y| * 1 :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hn_unit y) (abs_nonneg _)
        _ = R * ∑ u : Sites .d2 L, |Kw (u + Pi.single a 1) - Kw u| := by
            simp only [mul_one, ΔK, abs_mul, abs_of_pos hR0, ← Finset.mul_sum]
            congr 1
            refine Finset.sum_bij (fun (y : Sites .d2 L) _ => x - y)
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => sub_right_injective h)
              (fun u _ => ⟨x - u, Finset.mem_univ _, sub_sub_self x u⟩) fun y _ => ?_
            have hsh : x' - y = x - y + Pi.single a 1 := by dsimp only [x']; abel
            rw [hsh]
        _ ≤ R * (128 / (ς * ζ * R)) :=
            mul_le_mul_of_nonneg_left (wideConvKernel_grad_l1_le hr4 hL_r a) hR0.le
        _ = cK := by dsimp only [cK]; field_simp [hR0.ne', hς.ne', hζ0.ne']
    -- Per-axis `OpBound` identical to `arbitrary_cell_grad_le`:
    have hratio_cK : (2 : ℝ) ^ Dim.d2.toNat * R / ((2 ^ kc : ℕ) : ℝ) ≤ cK := by
      dsimp only [cK, Dim.toNat]
      have hac_pos : (0 : ℝ) < ((2 ^ kc : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ hac_pos (mul_pos hς hζ0)]
      nlinarith only [hl, hR0, hς, hζ0]
    let Y₁ : Region .d2 L := away .d2 R (K.large z)ᶜ ∩ away .d2 (3 * ζ * R) W
    have hYY₁ : ∀ a : Fin Dim.d2.toNat, ∀ x ∈ Y, x ∈ Y₁ ∧ x + Pi.single a 1 ∈ Y₁ := by
      intro a x hx
      refine ⟨Finset.mem_inter.mpr ⟨away_mono_dist (by linarith) _ (hY_B hx),
          away_mono_dist (by linarith) W (hY_E hx)⟩,
        Finset.mem_inter.mpr ⟨by simpa using step_mem_away_of_away (hY_B hx) a,
          by simpa using step_mem_away_of_away (hY_E hx) a⟩⟩
    have haxis : ∀ a : Fin Dim.d2.toNat,
        R ^ 2 * ∑ x ∈ Y, ∑ s_i : Fin 2, ∑ k : Orb .d2 L,
            ‖G (x + Pi.single a 1, s_i) k - G (x, s_i) k‖ ^ 2 ≤
          (21 * cK) ^ 2 * (Pair.block (d := .d2) (K.large z ∩ Wᶜ) (Ppair.F * Ppair.Fᴴ)).trace.re := by
      intro a
      let PY := regionProj .d2 L Y
      let PY₁ := regionProj .d2 L Y₁
      let PBE := regionProj .d2 L (K.large z ∩ Wᶜ)
      let Da := scaledDiffMat .d2 L a R
      let M_op := spinBlockDiag .d2 L M
      let M1_op := spinBlockDiag .d2 L (fun x => M (x + Pi.single a 1))
      let ΔM_op := spinBlockDiag .d2 L (fun x => (R : ℂ) • (M (x + Pi.single a 1) - M x))
      let S_op := whitneyMatrix .d2 L ς kc Wᶜ
      let K_op := torusConvMatrix .d2 L (whitneyConvKernel .d2 L kc)
      let ΔK_op := torusConvMatrix .d2 L (fun u =>
        R * (whitneyConvKernel .d2 L kc (u + Pi.single a 1) - whitneyConvKernel .d2 L kc u))
      have hY₁E2 : Y₁ ⊆ away .d2 (2 * ζ * R) (Wᶜ)ᶜ := by
        rw [compl_compl]; exact Finset.inter_subset_right.trans (away_mono_dist (by linarith) W)
      have hPY_DaG : PY * (Da * G) = (PY * Da * M_op * K_op) * (PBE * Ppair.F) :=
        localize_mul_four PY PY₁ PBE Da M_op S_op K_op Ppair.F
          (regionProj_mul_scaledDiffMat_loc a R (hYY₁ a))
          (regionProj_comm_spinBlockDiag Y₁ M)
          (regionProj_mul_whitneyMatrix_eq_conv_loc hς hς1 hd hu (by linarith)
            Finset.inter_subset_left hY₁E2)
      have hA_exp : PY * Da * M_op * K_op =
          (PY * ΔM_op) * K_op + (PY * M1_op) * ΔK_op := by
        calc PY * Da * M_op * K_op = PY * (Da * M_op) * K_op := by simp only [Matrix.mul_assoc]
          _ = PY * (ΔM_op + M1_op * Da) * K_op := by rw [scaledDiffMat_mul_spinBlockDiag a R M]
          _ = (PY * ΔM_op) * K_op + (PY * M1_op) * (Da * K_op) := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          _ = (PY * ΔM_op) * K_op + (PY * M1_op) * ΔK_op := by
              rw [scaledDiffMat_mul_torusConvMatrix a R _]
      have hOp_ΔM : OpBound (PY * ΔM_op) (20 * cK) := by
        refine opBound_regionProj_mul_spinBlockDiag Y _ (by positivity) fun x hx ψ => ?_
        rw [Matrix.smul_mulVec, sq2_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hlip := sq2_textureMatrix_sub_mulVec_le (Lϑ := 16) (by norm_num)
          textureCutoff_mem_Icc (fun _ h0 => textureCutoff_eq_zero h0) abs_textureCutoff_sub_le
          (wideBloch Wᶜ (wideRadius2D ς ζ R W) n (x + Pi.single a 1))
          (wideBloch Wᶜ (wideRadius2D ς ζ R W) n x) ψ
        have hR_eq : R ^ 2 * (((16 + 4) * euclidNorm3
            (wideBloch Wᶜ (wideRadius2D ς ζ R W) n (x + Pi.single a 1) -
              wideBloch Wᶜ (wideRadius2D ς ζ R W) n x)) ^ 2 * sq2 ψ) =
            (20 * euclidNorm3 (scaledGrad a R (wideBloch Wᶜ (wideRadius2D ς ζ R W) n) x)) ^ 2 * sq2 ψ := by
          have hsm := euclidNorm3_smul R
            (wideBloch Wᶜ (wideRadius2D ς ζ R W) n (x + Pi.single a 1) -
              wideBloch Wᶜ (wideRadius2D ς ζ R W) n x)
          change _ = (20 * euclidNorm3 (fun j => R * (wideBloch Wᶜ (wideRadius2D ς ζ R W) n
            (x + Pi.single a 1) - wideBloch Wᶜ (wideRadius2D ς ζ R W) n x) j)) ^ 2 * sq2 ψ
          rw [hsm, mul_pow, mul_pow, mul_pow, sq_abs]; ring
        calc R ^ 2 * sq2 ((M (x + Pi.single a 1) - M x) *ᵥ ψ)
            ≤ (20 * euclidNorm3 (scaledGrad a R (wideBloch Wᶜ (wideRadius2D ς ζ R W) n) x)) ^ 2 * sq2 ψ := by
              rw [← hR_eq]; exact mul_le_mul_of_nonneg_left hlip (sq_nonneg R)
          _ ≤ (20 * cK) ^ 2 * sq2 ψ := mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (mul_nonneg (by norm_num) (euclidNorm3_nonneg _))
                (mul_le_mul_of_nonneg_left (hgradN_le a x hx) (by norm_num)) 2)
              (HubbardTexture.sq2_nonneg ψ)
      have hOp_M1 : OpBound (PY * M1_op) 1 :=
        opBound_regionProj_mul_spinBlockDiag Y _ zero_le_one fun x _ ψ => by
          rw [one_pow, one_mul]
          exact textureMatrix_contracts textureCutoff_mem_Icc
            (fun _ h0 => textureCutoff_eq_zero h0) _ ψ
      have hOp_A : OpBound (PY * Da * M_op * K_op) (21 * cK) := by
        rw [hA_exp]
        have h1 : OpBound ((PY * ΔM_op) * K_op) (20 * cK) := by
          simpa using hOp_ΔM.mul (opBound_whitneyConvMatrix kc)
        have h2 : OpBound ((PY * M1_op) * ΔK_op) cK := by
          simpa using hOp_M1.mul ((opBound_whitneyConvGradMatrix hd hR0.le a).mono hratio_cK)
        exact (h1.add h2).mono (by linarith)
      have hbd : ∑ x ∈ Y, ∑ s_i : Fin 2, ∑ k : Orb .d2 L, ‖(Da * G) (x, s_i) k‖ ^ 2 ≤
          (21 * cK) ^ 2 * (Pair.block (d := .d2) (K.large z ∩ Wᶜ) (Ppair.F * Ppair.Fᴴ)).trace.re := by
        have hcol : ∀ k : Orb .d2 L,
            ∑ i : Orb .d2 L, ‖(PY * (Da * G)) i k‖ ^ 2 ≤
              (21 * cK) ^ 2 * ∑ i : Orb .d2 L, ‖(PBE * Ppair.F) i k‖ ^ 2 := fun k => by
          have hlhs : ∀ i : Orb .d2 L, (PY * (Da * G)) i k =
              ((PY * Da * M_op * K_op) *ᵥ (fun j => (PBE * Ppair.F) j k)) i := fun i => by
            rw [hPY_DaG]; rfl
          simp_rw [hlhs]; exact hOp_A.2 _
        have hlhs_eq : (∑ k : Orb .d2 L, ∑ i : Orb .d2 L, ‖(PY * (Da * G)) i k‖ ^ 2) =
            ∑ x ∈ Y, ∑ s_i : Fin 2, ∑ k : Orb .d2 L, ‖(Da * G) (x, s_i) k‖ ^ 2 := by
          rw [Finset.sum_comm, Fintype.sum_prod_type]
          have h1 : ∀ x : Sites .d2 L,
              (∑ s_i : Fin 2, ∑ k : Orb .d2 L, ‖(PY * (Da * G)) (x, s_i) k‖ ^ 2) =
                if x ∈ Y then ∑ s_i : Fin 2, ∑ k : Orb .d2 L, ‖(Da * G) (x, s_i) k‖ ^ 2 else 0 := fun x => by
            by_cases hx : x ∈ Y <;> simp [PY, regionProj, Matrix.diagonal_mul, hx]
          simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
        have hrhs_eq : (∑ k : Orb .d2 L, ∑ i : Orb .d2 L, ‖(PBE * Ppair.F) i k‖ ^ 2) =
            (Pair.block (d := .d2) (K.large z ∩ Wᶜ) (Ppair.F * Ppair.Fᴴ)).trace.re := by
          rw [Finset.sum_comm, Matrix.trace, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [PBE, regionProj, Matrix.diagonal_mul]
          by_cases hi : i.1 ∈ K.large z ∩ Wᶜ
          · simp only [Pair.block, Matrix.of_apply, hi, and_self, ↓reduceIte, one_mul,
              Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_comm (Ppair.F i k), RCLike.star_def, Complex.conj_mul',
              ← Complex.ofReal_pow, Complex.ofReal_re]
          · simp only [Pair.block, Matrix.of_apply, hi, and_self, ↓reduceIte, zero_mul, norm_zero,
              ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
              Matrix.diag_apply, Complex.zero_re]
        rw [← hlhs_eq, ← hrhs_eq, Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ => hcol k
      have hlhs : R ^ 2 * (∑ x ∈ Y, ∑ s_i : Fin 2, ∑ k : Orb .d2 L,
            ‖G (x + Pi.single a 1, s_i) k - G (x, s_i) k‖ ^ 2) =
          ∑ x ∈ Y, ∑ s_i : Fin 2, ∑ k : Orb .d2 L, ‖(Da * G) (x, s_i) k‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s_i _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            rw [scaledDiffMat_mul_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le, mul_pow]
      rwa [← hlhs] at hbd
    unfold smoothedGradEnergy
    rw [Finset.mul_sum]
    calc ∑ a : Fin Dim.d2.toNat, R ^ 2 * ∑ x ∈ Y, ∑ s_i : Fin 2, ∑ k : Orb .d2 L,
            ‖G (x + Pi.single a 1, s_i) k - G (x, s_i) k‖ ^ 2
        ≤ ∑ _a : Fin Dim.d2.toNat,
            (21 * cK) ^ 2 * (Pair.block (d := .d2) (K.large z ∩ Wᶜ) (Ppair.F * Ppair.Fᴴ)).trace.re :=
          Finset.sum_le_sum fun a _ => haxis a
      _ = 2 * (21 * cK) ^ 2 *
            (Pair.block (d := .d2) (K.large z ∩ Wᶜ) (Ppair.F * Ppair.Fᴴ)).trace.re := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; simp [Dim.toNat]; ring
  have hmod := cellHoleExcess_le_simple hR0 hotKeepLipConst_nonneg K W G hcut.range
    (fun a x _ => hcut.step a x) (z_K := z) (ζ := ζ) (μ := μ)
  dsimp only at hmod
  have hmass_nn : 0 ≤ smoothedMass .d2 Y G :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcoef : (2 * (Dim.d2.toNat : ℝ) * hotKeepLipConst ^ 2 + |μ|) * smoothedMass .d2 Y G ≤
      (4 * hotKeepLipConst ^ 2 + 26) * Ppair.localTrace (K.large z ∩ Wᶜ) := by
    refine (mul_le_mul_of_nonneg_right (?_ : _ ≤ 4 * hotKeepLipConst ^ 2 + 26) hmass_nn).trans
      (mul_le_mul_of_nonneg_left hmass (by positivity))
    norm_num [Dim.toNat]
    linarith only [hμ]
  rw [simpleConst_eq]
  change cellHoleExcess K ζ μ W G φ z ≤ _
  dsimp only [cK] at hgrad
  linarith only [hmod, hcoef, hgrad]

set_option maxHeartbeats 1200000 in
theorem hole_full_thresholds {w ς c₀ : ℝ}
    (hw : 2 ≤ w) (hς : 0 < ς) (hs : ς ≤ 1) (hc : 0 < c₀) (hc' : c₀ ≤ 1 / 100) :
    let ζ := c₀ / w
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 1 ≤ R₀ ∧
      ∀ {L : ℕ} [NeZero L] {R η μ : ℝ},
      R₀ ≤ R → 80 * w * R ≤ (L : ℝ) → η ≤ η₀ → |μ - kappaConst .d2| ≤ δ →
      ∀ {kc : ℕ}, 2 ^ kc ∣ L →
      ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ) → ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R →
      ∀ {W N₀ : Region .d2 L} (_ : W.Nonempty) (p : Pair .d2 L)
        (K : Cells .d2 L R w) (z : Sites .d2 L),
      p.eFull R η Wᶜ (K.large z) →
      ∀ φ : Sites .d2 L → ℝ, Cutoff R w W N₀ φ →
      ∀ Y : Region .d2 L, Y ⊆ K.box z ∩ away .d2 (4 * ζ * R) (Wᶜ)ᶜ →
      smoothedGradEnergy .d2 R Y (scalarSiteDiag .d2 L φ * factor ς ζ R kc W p) -
        μ * smoothedMass .d2 Y (scalarSiteDiag .d2 L φ * factor ς ζ R kc W p) ≤
        targetBulkEnergy .d2 R φ Y + 1 := by
  intro ζ
  have hw0 : 0 < w := by linarith
  have hζ0 : 0 < ζ := div_pos hc hw0
  have hζ_le : ζ ≤ 1 / 200 := by dsimp [ζ]; rw [div_le_iff₀ hw0]; linarith
  let cK : ℝ := 8 / (ς * ζ)
  let S : ℝ := wideSpinOscFactor ς ζ + 1
  have hS0 : 0 < S := add_pos_of_nonneg_of_pos (wideSpinOscFactor_nonneg hς.le hζ0.le) zero_lt_one
  let M₁ : ℝ := 2 * (hotKeepLipConst + 1 + cK) ^ 2 + 27
  have hM₁0 : 0 < M₁ := by dsimp [M₁]; positivity
  let M₂ : ℝ := (8 / 3 : ℝ) * (40 * w + 3) ^ 2 + 1
  have hM₂0 : 0 < M₂ := by dsimp [M₂]; positivity
  let η₀ : ℝ :=
    min (((1 / 4 : ℝ) / S) ^ 2)
      (min ((1 / 8 : ℝ) / M₁) (((1 / 8 : ℝ) / (M₁ * M₂ * S)) ^ 2))
  let δ : ℝ := min 1 ((1 / 4 : ℝ) / ((w / 4) ^ 2 + 1))
  let R₀ : ℝ := max (max (4 / (ς * ζ)) (2 / ζ))
    (max (4 / (ς ^ 2 * ζ ^ 3) + 2) (800 * (w / 4) ^ 2 + 2))
  have hη₀ : 0 < η₀ := by dsimp [η₀]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hR₀2 : (2 : ℝ) ≤ R₀ :=
    (le_add_of_nonneg_left (by positivity)).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨η₀, δ, R₀, hη₀, hδ, by linarith, ?_⟩
  intro L _ R η μ hR hL_large hη hμ kc hL_dvd hac_lo hac_hi W N₀ hI p K z hf φ hcut Y hY
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hR2 : 2 ≤ R := hR₀2.trans hR
  have hr4 : 4 ≤ ς * ζ * R := by
    have h1 : 4 / (ς * ζ) ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
    have h2 := (div_le_iff₀ (mul_pos hς hζ0)).mp h1
    linarith
  have hζR : 2 ≤ ζ * R := by
    have h1 : 2 / ζ ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
    have h2 := (div_le_iff₀ hζ0).mp h1
    linarith
  have hςζ_le : ς * ζ ≤ 1 / 200 := by nlinarith only [hς, hs, hζ0, hζ_le]
  have hrR : ς * ζ * R + 1 ≤ R := by nlinarith only [hςζ_le, hR2]
  have hac_R : ((2 ^ kc : ℕ) : ℝ) + 1 ≤ R := by nlinarith only [hac_hi, hrR]
  have hL_r : ς * ζ * R ≤ (L : ℝ) := by nlinarith only [hL_large, hw, hR0, hςζ_le]
  have hϱ : (Nat.ceil ((R / ζ) ^ ((1 : ℝ) / 2)) : ℝ) ≤ ς * ζ * R := by
    have hR_big : 4 / (ς ^ 2 * ζ ^ 3) ≤ R :=
      ((le_add_of_nonneg_right (by norm_num)).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hR
    have hsq_ge : R / ζ ≤ (ς * ζ * R / 2) ^ 2 := by
      have h1 : 4 ≤ (ς ^ 2 * ζ ^ 3) * R := by
        have := (div_le_iff₀ (show 0 < ς ^ 2 * ζ ^ 3 by positivity)).mp hR_big
        linarith only [this]
      rw [div_le_iff₀ hζ0]
      have : (ς * ζ * R / 2) ^ 2 * ζ = ((ς ^ 2 * ζ ^ 3) * R) * (R / 4) := by ring
      rw [this]
      nlinarith only [h1, hR0]
    have hrt : (R / ζ) ^ ((1 : ℝ) / 2) ≤ ς * ζ * R / 2 := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_sqrt hsq_ge).trans_eq (Real.sqrt_sq (by positivity))
    have hcl : (Nat.ceil ((R / ζ) ^ ((1 : ℝ) / 2)) : ℝ) < (R / ζ) ^ ((1 : ℝ) / 2) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith only [hrt, hcl, hr4]
  have hL4 : 4 * (2 ^ kc) ≤ L := by
    have hreal : ((4 * (2 ^ kc) : ℕ) : ℝ) ≤ (L : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      nlinarith only [hac_hi, hςζ_le, hw, hR0, hL_large]
    exact_mod_cast hreal
  have hlift : CommonLift (K.large z ∩ Wᶜ) :=
    (K.large_commonLift hL_large z).mono Finset.inter_subset_left
  obtain ⟨χ₀, hefull⟩ := hf
  have hsqrt_le : Real.sqrt (max 0 η) ≤ Real.sqrt η₀ :=
    Real.sqrt_le_sqrt (max_le hη₀.le hη)
  let δN : ℝ := wideSpinOscFactor ς ζ * Real.sqrt (max 0 η)
  have hδN_nn : 0 ≤ δN := mul_nonneg (wideSpinOscFactor_nonneg hς.le hζ0.le) (Real.sqrt_nonneg _)
  have hδN_le : δN ≤ 1 / 4 := by
    have h1 : Real.sqrt η₀ ≤ (1 / 4 : ℝ) / S :=
      (Real.sqrt_le_sqrt (min_le_left _ _)).trans_eq (Real.sqrt_sq (by positivity))
    calc δN ≤ S * ((1 / 4 : ℝ) / S) :=
          mul_le_mul (by dsimp [S]; linarith) (hsqrt_le.trans h1) (Real.sqrt_nonneg _) hS0.le
      _ = 1 / 4 := mul_div_cancel₀ _ hS0.ne'
  have hYB : Y ⊆ away .d2 (R + 1) (K.large z)ᶜ :=
    (hY.trans Finset.inter_subset_left).trans
      ((K.box_subset_away_large_compl z).trans (away_mono_dist (by nlinarith only [hw, hR2]) _))
  have hYE : Y ⊆ away .d2 (3 * ζ * R + 1) (Wᶜ)ᶜ :=
    (hY.trans Finset.inter_subset_right).trans (away_mono_dist (by linarith) _)
  have hYB0 : Y ⊆ away .d2 R (K.large z)ᶜ := hYB.trans (away_mono_dist (by linarith) _)
  have hYE0 : Y ⊆ away .d2 (3 * ζ * R) (Wᶜ)ᶜ := hYE.trans (away_mono_dist (by linarith) _)
  let Ppair := p
  let n := fun y => blochVec (Ppair.χ y)
  let N := wideBloch Wᶜ (wideRadius2D ς ζ R W) n
  let M := fun t => textureMatrix textureCutoff (N t)
  let G := factor ς ζ R kc W p
  let Γref := refSmoothedMatrix .d2 L R kc (K.large z) Wᶜ χ₀
  let trErr : ℝ := η + ((8 / 3 : ℝ) * δN) * (rhoStarConst .d2 * vol .d2 R (K.large z ∩ Wᶜ))
  let Y₁ : Region .d2 L := away .d2 R (K.large z)ᶜ ∩ away .d2 (3 * ζ * R) (Wᶜ)ᶜ
  have hN_on_Y₁ : ∀ x ∈ Y₁,
      euclidNorm3 (N x - blochVec χ₀) ≤ δN ∧
        (∀ a : Fin Dim.d2.toNat, euclidNorm3 (scaledGrad a R N x) ≤ δN) ∧
        (3 / 4 : ℝ) ≤ euclidNorm3 (N x) ∧
        M x = blochProj (unitVec3 (N x)) := by
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxB, hxE⟩
    have hxW : x ∈ away .d2 (3 * ζ * R) W := by rwa [compl_compl] at hxE
    have hbd := wideBloch_mean_and_grad_le_uniform hς hs hζ0 hR0 hr4 hrR (by linarith)
      hL_r hϱ hI hefull.2.1 hxB hxW
    have hsum_nn : 0 ≤ ∑ a : Fin Dim.d2.toNat, euclidNorm3 (scaledGrad a R N x) :=
      Finset.sum_nonneg fun _ _ => euclidNorm3_nonneg _
    have hdiff : euclidNorm3 (N x - blochVec χ₀) ≤ δN := by linarith
    have hge : 3 / 4 ≤ euclidNorm3 (N x) :=
      euclidNorm3_ge_three_quarters_of_sub_le (euclidNorm3_blochVec_unit hefull.1) (hdiff.trans hδN_le)
    refine ⟨hdiff, fun a => ?_, hge, textureMatrix_eq_blochProj_of_ge (fun _ h => textureCutoff_eq_one h) hge⟩
    exact (Finset.single_le_sum (f := fun i => euclidNorm3 (scaledGrad i R N x))
      (fun _ _ => euclidNorm3_nonneg _) (Finset.mem_univ a)).trans
      ((le_add_of_nonneg_left (euclidNorm3_nonneg _)).trans hbd)
  -- Trace-norm density comparison on `Y`:
  have htr_dens : Holes.matTraceNorm (Pair.block (d := .d2) Y (G * Gᴴ - Γref)) ≤ trErr := by
    let PY := regionProj .d2 L Y
    let PBE := regionProj .d2 L (K.large z ∩ Wᶜ)
    let M_op := spinBlockDiag .d2 L M
    let P_op := spinBlockDiag .d2 L (fun _ => rankOneProj χ₀)
    let S_op := whitneyMatrix .d2 L ς kc Wᶜ
    let K_op := torusConvMatrix .d2 L (whitneyConvKernel .d2 L kc)
    let Γ' := Pair.block (d := .d2) (K.large z ∩ Wᶜ) (Ppair.F * Ppair.Fᴴ)
    let Γ₀ := Pair.block (d := .d2) (K.large z ∩ Wᶜ) (Pair.ballKernel .d2 L R χ₀)
    have hlocS : PY * S_op = PY * K_op * PBE :=
      regionProj_mul_whitneyMatrix_eq_conv_loc hς hs hL_dvd hac_hi (by linarith) hYB0
        (hYE0.trans (away_mono_dist (by linarith) _))
    have hPYG : PY * G = ((PY * M_op) * K_op) * (PBE * Ppair.F) :=
      localize_mul_three PY PBE M_op S_op K_op Ppair.F (regionProj_comm_spinBlockDiag Y M) hlocS
    have hGG : Pair.block (d := .d2) Y (G * Gᴴ) = ((PY * M_op) * K_op) * Γ' * ((PY * M_op) * K_op)ᴴ := by
      dsimp only [Γ']
      rw [← regionProj_mul_mul_eq_block, ← regionProj_mul_mul_eq_block (K.large z ∩ Wᶜ)]
      exact block_mixed_eq PY PBE _ _ Ppair.F G G (regionProj_conjTranspose Y)
        (regionProj_conjTranspose _) hPYG hPYG
    have href : Pair.block (d := .d2) Y Γref = ((PY * P_op) * K_op) * Γ₀ * ((PY * P_op) * K_op)ᴴ := by
      rw [← regionProj_mul_mul_eq_block]
      exact block_ref_eq PY P_op P_op K_op Γ₀ (regionProj_conjTranspose Y)
    have hOpK : OpBound K_op 1 := opBound_whitneyConvMatrix kc
    have hOpM : OpBound (PY * M_op) 1 :=
      opBound_regionProj_mul_spinBlockDiag Y M zero_le_one fun x hx ψ => by
        obtain ⟨_, _, hge, hMx⟩ := hN_on_Y₁ x (Finset.mem_inter.mpr ⟨hYB0 hx, hYE0 hx⟩)
        rw [one_pow, one_mul, hMx]; exact blochProj_contracts_unit (unitVec3_norm_sq (by linarith)) ψ
    have hOpP : OpBound (PY * P_op) 1 :=
      opBound_regionProj_mul_spinBlockDiag Y _ zero_le_one fun _ _ ψ => by
        rw [one_pow, one_mul, rankOneProj_eq_blochProj hefull.1]
        exact blochProj_contracts_unit (by rw [← euclidNorm3_sq, euclidNorm3_blochVec_unit hefull.1, one_pow]) ψ
    have hOpΔM : OpBound (PY * M_op - PY * P_op) ((4 / 3 : ℝ) * δN) := by
      rw [← Matrix.mul_sub, spinBlockDiag_sub]
      refine opBound_regionProj_mul_spinBlockDiag Y _ (by positivity) fun x hx ψ => ?_
      obtain ⟨hd_le, _, hge, hMx⟩ := hN_on_Y₁ x (Finset.mem_inter.mpr ⟨hYB0 hx, hYE0 hx⟩)
      rw [hMx]
      refine (sq2_blochProj_unitVec3_sub_rankOneProj_le hefull.1 hge ψ).trans ?_
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg (by norm_num) (euclidNorm3_nonneg _))
          (mul_le_mul_of_nonneg_left hd_le (by norm_num)) 2)
        (HubbardTexture.sq2_nonneg ψ)
    rw [block_sub Y, hGG, href]
    have hmaster := matTraceNorm_sandwich_sub_le (by simpa using hOpM.mul hOpK)
      (by simpa using hOpM.mul hOpK) (by simpa using hOpP.mul hOpK)
      (by rw [← Matrix.sub_mul]; simpa using hOpΔM.mul hOpK)
      (by rw [← Matrix.sub_mul]; simpa using hOpΔM.mul hOpK) Γ' Γ₀
    rw [← block_sub (K.large z ∩ Wᶜ), ballKernel_block_matTraceNorm hR0 hefull.1 hlift] at hmaster
    have hρ_nn : 0 ≤ rhoStarConst .d2 * vol .d2 R (K.large z ∩ Wᶜ) :=
      mul_nonneg (Sec1.rhoStarConst_pos .d2).le (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hR0.le _))
    have htr_le : Holes.matTraceNorm (Pair.block (d := .d2) (K.large z ∩ Wᶜ)
        (Ppair.F * Ppair.Fᴴ - Pair.ballKernel .d2 L R χ₀)) ≤ η := hefull.2.2
    dsimp only [trErr]
    nlinarith only [hmaster, htr_le, hρ_nn, hδN_nn]
  -- Modulated gradient trace-norm comparison per axis:
  have hφ_mem : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1 := fun x => hcut.range x
  have hφ_abs : ∀ x, |φ x| ≤ 1 := fun x => abs_le.mpr ⟨by linarith [(hφ_mem x).1], (hφ_mem x).2⟩
  have hφ_lip : ∀ a : Fin Dim.d2.toNat, ∀ x ∈ Y, |R * (φ (x + Pi.single a 1) - φ x)| ≤ hotKeepLipConst :=
    fun a x _ => hcut.step a x
  have hratio_cK : (2 : ℝ) ^ Dim.d2.toNat * R / ((2 ^ kc : ℕ) : ℝ) ≤ cK := by
    dsimp only [cK, Dim.toNat]
    have hac_pos : (0 : ℝ) < ((2 ^ kc : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ hac_pos (mul_pos hς hζ0)]
    nlinarith only [hac_lo, hR0, hς, hζ0]
  have htr_grad : ∀ a : Fin Dim.d2.toNat,
      let Dφ := scaledDiffMat .d2 L a R * scalarSiteDiag .d2 L φ
      Holes.matTraceNorm (Pair.block (d := .d2) Y ((Dφ * G) * (Dφ * G)ᴴ - Dφ * Γref * Dφᴴ)) ≤
        (hotKeepLipConst + 1 + cK) ^ 2 * trErr := by
    intro a Dφ
    let PY := regionProj .d2 L Y
    let PY₁ := regionProj .d2 L Y₁
    let PBE := regionProj .d2 L (K.large z ∩ Wᶜ)
    let Da := scaledDiffMat .d2 L a R
    let Φ_op := scalarSiteDiag .d2 L φ
    let Φ1_op := scalarSiteDiag .d2 L (fun x => φ (x + Pi.single a 1))
    let ΔΦ_op := scalarSiteDiag .d2 L (fun x => R * (φ (x + Pi.single a 1) - φ x))
    let M_op := spinBlockDiag .d2 L M
    let M1_op := spinBlockDiag .d2 L (fun x => M (x + Pi.single a 1))
    let ΔM_op := spinBlockDiag .d2 L (fun x => (R : ℂ) • (M (x + Pi.single a 1) - M x))
    let P_op := spinBlockDiag .d2 L (fun _ => rankOneProj χ₀)
    let S_op := whitneyMatrix .d2 L ς kc Wᶜ
    let K_op := torusConvMatrix .d2 L (whitneyConvKernel .d2 L kc)
    let ΔK_op := torusConvMatrix .d2 L (fun u =>
      R * (whitneyConvKernel .d2 L kc (u + Pi.single a 1) - whitneyConvKernel .d2 L kc u))
    let Γ' := Pair.block (d := .d2) (K.large z ∩ Wᶜ) (Ppair.F * Ppair.Fᴴ)
    let Γ₀ := Pair.block (d := .d2) (K.large z ∩ Wᶜ) (Pair.ballKernel .d2 L R χ₀)
    have hYY₁ : ∀ x ∈ Y, x ∈ Y₁ ∧ x + Pi.single a 1 ∈ Y₁ := fun x hx =>
      ⟨Finset.mem_inter.mpr ⟨hYB0 hx, hYE0 hx⟩,
       Finset.mem_inter.mpr ⟨by simpa using step_mem_away_of_away (hYB hx) a,
         by simpa using step_mem_away_of_away (hYE hx) a⟩⟩
    have hlocDφ : PY * Dφ = PY * Dφ * PY₁ := by
      have hcomm : PY₁ * Φ_op = Φ_op * PY₁ := regionProj_comm_scalarSiteDiag Y₁ φ
      have hDloc : PY * Da = PY * Da * PY₁ := regionProj_mul_scaledDiffMat_loc a R hYY₁
      calc PY * (Da * Φ_op) = (PY * Da) * Φ_op := by simp only [Matrix.mul_assoc]
        _ = (PY * Da * PY₁) * Φ_op := by rw [← hDloc]
        _ = PY * Da * (PY₁ * Φ_op) := by simp only [Matrix.mul_assoc]
        _ = PY * Da * (Φ_op * PY₁) := by rw [hcomm]
        _ = PY * (Da * Φ_op) * PY₁ := by simp only [Matrix.mul_assoc]
    have hlocS : PY₁ * S_op = PY₁ * K_op * PBE :=
      regionProj_mul_whitneyMatrix_eq_conv_loc hς hs hL_dvd hac_hi (by linarith)
        Finset.inter_subset_left (Finset.inter_subset_right.trans (away_mono_dist (by linarith) _))
    have hPY_DφG : PY * (Dφ * G) = (PY * Dφ * M_op * K_op) * (PBE * Ppair.F) :=
      localize_mul_four PY PY₁ PBE Dφ M_op S_op K_op Ppair.F hlocDφ
        (regionProj_comm_spinBlockDiag Y₁ M) hlocS
    have hGG : Pair.block (d := .d2) Y ((Dφ * G) * (Dφ * G)ᴴ) =
        (PY * Dφ * M_op * K_op) * Γ' * (PY * Dφ * M_op * K_op)ᴴ := by
      dsimp only [Γ']
      rw [← regionProj_mul_mul_eq_block, ← regionProj_mul_mul_eq_block (K.large z ∩ Wᶜ)]
      exact block_mixed_eq PY PBE _ _ Ppair.F (Dφ * G) (Dφ * G) (regionProj_conjTranspose Y)
        (regionProj_conjTranspose _) hPY_DφG hPY_DφG
    have href : Pair.block (d := .d2) Y (Dφ * Γref * Dφᴴ) =
        (PY * Dφ * P_op * K_op) * Γ₀ * (PY * Dφ * P_op * K_op)ᴴ := by
      rw [← regionProj_mul_mul_eq_block]
      exact block_ref_mul_eq PY P_op K_op Dφ Γ₀ (regionProj_conjTranspose Y)
    have hA₁_exp : PY * Dφ * M_op * K_op =
        (PY * ΔΦ_op) * M_op * K_op + (PY * Φ1_op) * (ΔM_op * K_op) +
          (PY * Φ1_op) * (M1_op * ΔK_op) := by
      have h1 : Da * Φ_op = ΔΦ_op + Φ1_op * Da := scaledDiffMat_mul_scalarSiteDiag a R φ
      have h2 : Da * M_op = ΔM_op + M1_op * Da := scaledDiffMat_mul_spinBlockDiag a R M
      have h3 : Da * K_op = ΔK_op := scaledDiffMat_mul_torusConvMatrix a R _
      calc PY * (Da * Φ_op) * M_op * K_op
          = PY * ((ΔΦ_op + Φ1_op * Da) * M_op) * K_op := by rw [h1]; simp only [Matrix.mul_assoc]
        _ = (PY * ΔΦ_op) * M_op * K_op + (PY * Φ1_op) * (Da * M_op) * K_op := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
        _ = (PY * ΔΦ_op) * M_op * K_op + (PY * Φ1_op) * (ΔM_op + M1_op * Da) * K_op := by rw [h2]
        _ = (PY * ΔΦ_op) * M_op * K_op + (PY * Φ1_op) * (ΔM_op * K_op) +
              (PY * Φ1_op) * (M1_op * (Da * K_op)) := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, add_assoc]
        _ = _ := by rw [h3]
    have hA₀_exp : PY * Dφ * P_op * K_op =
        (PY * ΔΦ_op) * P_op * K_op + (PY * Φ1_op) * (P_op * ΔK_op) := by
      have h1 : Da * Φ_op = ΔΦ_op + Φ1_op * Da := scaledDiffMat_mul_scalarSiteDiag a R φ
      have h3 : Da * K_op = ΔK_op := scaledDiffMat_mul_torusConvMatrix a R _
      have hDaP : Da * P_op = P_op * Da := by
        have h : Da * P_op = spinBlockDiag .d2 L (fun _ : Sites .d2 L =>
            (R : ℂ) • (rankOneProj χ₀ - rankOneProj χ₀)) + P_op * Da :=
          scaledDiffMat_mul_spinBlockDiag a R (fun _ : Sites .d2 L => rankOneProj χ₀)
        have h0 : spinBlockDiag .d2 L (fun _ : Sites .d2 L =>
            (R : ℂ) • (rankOneProj χ₀ - rankOneProj χ₀)) = 0 := by
          ext i j; simp [spinBlockDiag]
        rw [h0, zero_add] at h; exact h
      calc PY * (Da * Φ_op) * P_op * K_op
          = PY * ((ΔΦ_op + Φ1_op * Da) * P_op) * K_op := by rw [h1]; simp only [Matrix.mul_assoc]
        _ = (PY * ΔΦ_op) * P_op * K_op + (PY * Φ1_op) * (Da * P_op) * K_op := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
        _ = (PY * ΔΦ_op) * P_op * K_op + (PY * Φ1_op) * (P_op * (Da * K_op)) := by
            rw [hDaP]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [h3]
    have hOpK : OpBound K_op 1 := opBound_whitneyConvMatrix kc
    have hOpΔK : OpBound ΔK_op cK := (opBound_whitneyConvGradMatrix hL_dvd hR0.le a).mono hratio_cK
    have hOpΔΦ : OpBound (PY * ΔΦ_op) hotKeepLipConst :=
      opBound_regionProj_mul_scalarSiteDiag Y _ hotKeepLipConst_nonneg (hφ_lip a)
    have hOpΦ1 : OpBound (PY * Φ1_op) 1 :=
      opBound_regionProj_mul_scalarSiteDiag Y _ zero_le_one fun x _ => hφ_abs _
    have hOpM : OpBound (PY * M_op) 1 :=
      opBound_regionProj_mul_spinBlockDiag Y M zero_le_one fun x hx ψ => by
        obtain ⟨_, _, hge, hMx⟩ := hN_on_Y₁ x (hYY₁ x hx).1
        rw [one_pow, one_mul, hMx]; exact blochProj_contracts_unit (unitVec3_norm_sq (by linarith)) ψ
    have hOpM1 : OpBound (PY * M1_op) 1 :=
      opBound_regionProj_mul_spinBlockDiag Y _ zero_le_one fun x hx ψ => by
        obtain ⟨_, _, hge, hMx⟩ := hN_on_Y₁ (x + Pi.single a 1) (hYY₁ x hx).2
        rw [one_pow, one_mul, hMx]; exact blochProj_contracts_unit (unitVec3_norm_sq (by linarith)) ψ
    have hOpP : OpBound (PY * P_op) 1 :=
      opBound_regionProj_mul_spinBlockDiag Y _ zero_le_one fun _ _ ψ => by
        rw [one_pow, one_mul, rankOneProj_eq_blochProj hefull.1]
        exact blochProj_contracts_unit (by rw [← euclidNorm3_sq, euclidNorm3_blochVec_unit hefull.1, one_pow]) ψ
    have hOpΔM : OpBound (PY * ΔM_op) ((4 / 3 : ℝ) * δN) :=
      opBound_regionProj_mul_spinBlockDiag Y _ (by positivity) fun x hx ψ => by
        obtain ⟨_, hgr, hge0, hMx0⟩ := hN_on_Y₁ x (hYY₁ x hx).1
        obtain ⟨_, _, hge1, hMx1⟩ := hN_on_Y₁ (x + Pi.single a 1) (hYY₁ x hx).2
        rw [hMx0, hMx1]
        refine (sq2_blochProj_unitVec3_grad_le R hge0 hge1 ψ).trans ?_
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg (by norm_num) (euclidNorm3_nonneg _))
            (mul_le_mul_of_nonneg_left (hgr a) (by norm_num)) 2)
          (HubbardTexture.sq2_nonneg ψ)
    have hOpMP : OpBound (PY * M_op - PY * P_op) ((4 / 3 : ℝ) * δN) := by
      rw [← Matrix.mul_sub, spinBlockDiag_sub]
      refine opBound_regionProj_mul_spinBlockDiag Y _ (by positivity) fun x hx ψ => ?_
      obtain ⟨hd_le, _, hge, hMx⟩ := hN_on_Y₁ x (hYY₁ x hx).1
      rw [hMx]
      refine (sq2_blochProj_unitVec3_sub_rankOneProj_le hefull.1 hge ψ).trans ?_
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg (by norm_num) (euclidNorm3_nonneg _))
          (mul_le_mul_of_nonneg_left hd_le (by norm_num)) 2)
        (HubbardTexture.sq2_nonneg ψ)
    have hOpM1P : OpBound (PY * M1_op - PY * P_op) ((4 / 3 : ℝ) * δN) := by
      rw [← Matrix.mul_sub, spinBlockDiag_sub]
      refine opBound_regionProj_mul_spinBlockDiag Y _ (by positivity) fun x hx ψ => ?_
      obtain ⟨hd_le, _, hge, hMx⟩ := hN_on_Y₁ (x + Pi.single a 1) (hYY₁ x hx).2
      rw [hMx]
      refine (sq2_blochProj_unitVec3_sub_rankOneProj_le hefull.1 hge ψ).trans ?_
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg (by norm_num) (euclidNorm3_nonneg _))
          (mul_le_mul_of_nonneg_left hd_le (by norm_num)) 2)
        (HubbardTexture.sq2_nonneg ψ)
    have hPY_idem : PY * PY = PY := by
      ext i j
      by_cases h : i = j
      · subst h; simp [PY, regionProj]
      · simp [PY, regionProj, h]
    have hcomm_ΔΦ : PY * ΔΦ_op = ΔΦ_op * PY := regionProj_comm_scalarSiteDiag Y _
    have hcomm_Φ1 : PY * Φ1_op = Φ1_op * PY := regionProj_comm_scalarSiteDiag Y _
    have hdup_ΔΦ : ∀ X : Kernel .d2 L, (PY * ΔΦ_op) * X = (PY * ΔΦ_op) * (PY * X) := fun X => by
      calc (PY * ΔΦ_op) * X = ((PY * PY) * ΔΦ_op) * X := by rw [hPY_idem]
        _ = (PY * (PY * ΔΦ_op)) * X := by simp only [Matrix.mul_assoc]
        _ = (PY * (ΔΦ_op * PY)) * X := by rw [hcomm_ΔΦ]
        _ = (PY * ΔΦ_op) * (PY * X) := by simp only [Matrix.mul_assoc]
    have hdup_Φ1 : ∀ X : Kernel .d2 L, (PY * Φ1_op) * X = (PY * Φ1_op) * (PY * X) := fun X => by
      calc (PY * Φ1_op) * X = ((PY * PY) * Φ1_op) * X := by rw [hPY_idem]
        _ = (PY * (PY * Φ1_op)) * X := by simp only [Matrix.mul_assoc]
        _ = (PY * (Φ1_op * PY)) * X := by rw [hcomm_Φ1]
        _ = (PY * Φ1_op) * (PY * X) := by simp only [Matrix.mul_assoc]
    have hA₁_op : OpBound (PY * Dφ * M_op * K_op) (hotKeepLipConst + 1 + cK) := by
      rw [hA₁_exp]
      have ht1 : (PY * ΔΦ_op) * M_op * K_op = (PY * ΔΦ_op) * ((PY * M_op) * K_op) := by
        rw [hdup_ΔΦ M_op]; simp only [Matrix.mul_assoc]
      have ht2 : (PY * Φ1_op) * (ΔM_op * K_op) = (PY * Φ1_op) * ((PY * ΔM_op) * K_op) := by
        rw [hdup_Φ1 (ΔM_op * K_op)]; simp only [Matrix.mul_assoc]
      have ht3 : (PY * Φ1_op) * (M1_op * ΔK_op) = (PY * Φ1_op) * ((PY * M1_op) * ΔK_op) := by
        rw [hdup_Φ1 (M1_op * ΔK_op)]; simp only [Matrix.mul_assoc]
      rw [ht1, ht2, ht3]
      have h1 : OpBound ((PY * ΔΦ_op) * ((PY * M_op) * K_op)) hotKeepLipConst := by
        simpa using hOpΔΦ.mul (hOpM.mul hOpK)
      have h2 : OpBound ((PY * Φ1_op) * ((PY * ΔM_op) * K_op)) 1 :=
        (hOpΦ1.mul (hOpΔM.mul hOpK)).mono (by nlinarith only [hδN_le])
      have h3 : OpBound ((PY * Φ1_op) * ((PY * M1_op) * ΔK_op)) cK := by
        simpa using hOpΦ1.mul (hOpM1.mul hOpΔK)
      exact ((h1.add h2).add h3).mono (by linarith)
    have hA₀_op : OpBound (PY * Dφ * P_op * K_op) (hotKeepLipConst + 1 + cK) := by
      rw [hA₀_exp]
      have ht1 : (PY * ΔΦ_op) * P_op * K_op = (PY * ΔΦ_op) * ((PY * P_op) * K_op) := by
        rw [hdup_ΔΦ P_op]; simp only [Matrix.mul_assoc]
      have ht2 : (PY * Φ1_op) * (P_op * ΔK_op) = (PY * Φ1_op) * ((PY * P_op) * ΔK_op) := by
        rw [hdup_Φ1 (P_op * ΔK_op)]; simp only [Matrix.mul_assoc]
      rw [ht1, ht2]
      exact ((by simpa using hOpΔΦ.mul (hOpP.mul hOpK) : OpBound _ hotKeepLipConst).add
        (by simpa using hOpΦ1.mul (hOpP.mul hOpΔK) : OpBound _ cK)).mono (by linarith)
    have hΔA_op : OpBound (PY * Dφ * M_op * K_op - PY * Dφ * P_op * K_op)
        ((4 / 3 : ℝ) * (hotKeepLipConst + 1 + cK) * δN) := by
      have hsub : PY * Dφ * M_op * K_op - PY * Dφ * P_op * K_op =
          (PY * ΔΦ_op) * ((PY * M_op - PY * P_op) * K_op) +
          (PY * Φ1_op) * ((PY * ΔM_op) * K_op) +
          (PY * Φ1_op) * ((PY * M1_op - PY * P_op) * ΔK_op) := by
        rw [hA₁_exp, hA₀_exp]
        have ht1 : (PY * ΔΦ_op) * M_op * K_op - (PY * ΔΦ_op) * P_op * K_op =
            (PY * ΔΦ_op) * ((PY * M_op - PY * P_op) * K_op) := by
          rw [hdup_ΔΦ M_op, hdup_ΔΦ P_op]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
        have ht2 : (PY * Φ1_op) * (ΔM_op * K_op) = (PY * Φ1_op) * ((PY * ΔM_op) * K_op) := by
          rw [hdup_Φ1 (ΔM_op * K_op)]; simp only [Matrix.mul_assoc]
        have ht3 : (PY * Φ1_op) * (M1_op * ΔK_op) - (PY * Φ1_op) * (P_op * ΔK_op) =
            (PY * Φ1_op) * ((PY * M1_op - PY * P_op) * ΔK_op) := by
          rw [hdup_Φ1 (M1_op * ΔK_op), hdup_Φ1 (P_op * ΔK_op)]
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
        rw [← ht1, ← ht2, ← ht3]; abel
      rw [hsub]
      have h1 := hOpΔΦ.mul (hOpMP.mul hOpK)
      have h2 := hOpΦ1.mul (hOpΔM.mul hOpK)
      have h3 := hOpΦ1.mul (hOpM1P.mul hOpΔK)
      exact ((h1.add h2).add h3).mono (by linarith)
    rw [block_sub Y, hGG, href]
    have hmaster := matTraceNorm_sandwich_sub_le hA₁_op hA₁_op hA₀_op hΔA_op hΔA_op Γ' Γ₀
    rw [← block_sub (K.large z ∩ Wᶜ), ballKernel_block_matTraceNorm hR0 hefull.1 hlift] at hmaster
    have hρ_nn : 0 ≤ rhoStarConst .d2 * vol .d2 R (K.large z ∩ Wᶜ) :=
      mul_nonneg (Sec1.rhoStarConst_pos .d2).le (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hR0.le _))
    have htr_le : Holes.matTraceNorm (Pair.block (d := .d2) (K.large z ∩ Wᶜ)
        (Ppair.F * Ppair.Fᴴ - Pair.ballKernel .d2 L R χ₀)) ≤ η := hefull.2.2
    have hcK_nn : 0 ≤ cK := by dsimp [cK]; positivity
    dsimp only [trErr]
    nlinarith only [hmaster, htr_le, hρ_nn, hδN_nn, hcK_nn]
  -- Combine reference bulk energy + trace-norm error terms (identical to `lemma_12_3`):
  have href_en := refSmoothedMatrix_modulated_energy_le (d := .d2) (μ := μ) (Cφ := hotKeepLipConst)
    hR0 hotKeepLipConst_nonneg hL4 hlift
    (hYB.trans (away_mono_dist (by linarith only [hac_R]) _))
    (hYE.trans (away_mono_dist (by nlinarith only [hac_hi, hς, hs, hζ0, hR0]) _))
    hefull.1 (fun x _ => hφ_abs x) hφ_lip
  have hgrad_diff :
      smoothedGradEnergy .d2 R Y (scalarSiteDiag .d2 L φ * G) -
        (∑ a : Fin Dim.d2.toNat, ∑ x ∈ Y, ∑ s_i : Fin 2,
          let Dφ := scaledDiffMat .d2 L a R * scalarSiteDiag .d2 L φ
          ((Dφ * Γref * Dφᴴ) (x, s_i) (x, s_i)).re) ≤
      2 * (hotKeepLipConst + 1 + cK) ^ 2 * trErr := by
    rw [smoothedGradEnergy_modulated_eq hR0.le Y φ G, ← Finset.sum_sub_distrib]
    have hax : ∀ a : Fin Dim.d2.toNat,
        (∑ x ∈ Y, ∑ s_i : Fin 2, let Dφ := scaledDiffMat .d2 L a R * scalarSiteDiag .d2 L φ
          (((Dφ * G) * (Dφ * G)ᴴ) (x, s_i) (x, s_i)).re) -
        (∑ x ∈ Y, ∑ s_i : Fin 2, let Dφ := scaledDiffMat .d2 L a R * scalarSiteDiag .d2 L φ
          ((Dφ * Γref * Dφᴴ) (x, s_i) (x, s_i)).re) ≤ (hotKeepLipConst + 1 + cK) ^ 2 * trErr := fun a => by
      let Dφ := scaledDiffMat .d2 L a R * scalarSiteDiag .d2 L φ
      have h1 : (∑ x ∈ Y, ∑ s_i : Fin 2, (((Dφ * G) * (Dφ * G)ᴴ) (x, s_i) (x, s_i)).re) -
          (∑ x ∈ Y, ∑ s_i : Fin 2, ((Dφ * Γref * Dφᴴ) (x, s_i) (x, s_i)).re) =
          ∑ x ∈ Y, (1 : ℝ) * ∑ s_i : Fin 2,
            ((((Dφ * G) * (Dφ * G)ᴴ - Dφ * Γref * Dφᴴ) (x, s_i) (x, s_i))).re := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by rw [one_mul, ← Finset.sum_sub_distrib]; rfl
      rw [h1]
      exact (le_abs_self _).trans
        ((abs_weighted_re_diag_sum_le_matTraceNorm Y _ (fun _ => 1) (fun _ _ => by simp)).trans
          (htr_grad a))
    calc ∑ a : Fin Dim.d2.toNat, _
        ≤ ∑ _a : Fin Dim.d2.toNat, (hotKeepLipConst + 1 + cK) ^ 2 * trErr := Finset.sum_le_sum fun a _ => hax a
      _ = 2 * (hotKeepLipConst + 1 + cK) ^ 2 * trErr := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; simp [Dim.toNat]; ring
  have hmass_diff :
      |(∑ x ∈ Y, (φ x) ^ 2 * ∑ s_i : Fin 2, (Γref (x, s_i) (x, s_i)).re) -
        smoothedMass .d2 Y (scalarSiteDiag .d2 L φ * G)| ≤ trErr := by
    rw [smoothedMass_modulated_eq, abs_sub_comm]
    have h1 : (∑ x ∈ Y, (φ x) ^ 2 * ∑ s_i : Fin 2, ((G * Gᴴ) (x, s_i) (x, s_i)).re) -
        (∑ x ∈ Y, (φ x) ^ 2 * ∑ s_i : Fin 2, (Γref (x, s_i) (x, s_i)).re) =
        ∑ x ∈ Y, (φ x) ^ 2 * ∑ s_i : Fin 2, ((G * Gᴴ - Γref) (x, s_i) (x, s_i)).re := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [← mul_sub, ← Finset.sum_sub_distrib]; rfl
    rw [h1]
    exact (abs_weighted_re_diag_sum_le_matTraceNorm Y _ (fun x => (φ x) ^ 2) fun x _ => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; nlinarith only [abs_nonneg (φ x), hφ_abs x]).trans htr_dens
  have hμ_diff : μ * ((∑ x ∈ Y, (φ x) ^ 2 * ∑ s_i : Fin 2, (Γref (x, s_i) (x, s_i)).re) -
      smoothedMass .d2 Y (scalarSiteDiag .d2 L φ * G)) ≤ |μ| * trErr := by
    calc μ * ((∑ x ∈ Y, (φ x) ^ 2 * ∑ s_i : Fin 2, (Γref (x, s_i) (x, s_i)).re) -
          smoothedMass .d2 Y (scalarSiteDiag .d2 L φ * G))
        ≤ |μ * ((∑ x ∈ Y, (φ x) ^ 2 * ∑ s_i : Fin 2, (Γref (x, s_i) (x, s_i)).re) -
          smoothedMass .d2 Y (scalarSiteDiag .d2 L φ * G))| := le_abs_self _
      _ = |μ| * |(∑ x ∈ Y, (φ x) ^ 2 * ∑ s_i : Fin 2, (Γref (x, s_i) (x, s_i)).re) -
          smoothedMass .d2 Y (scalarSiteDiag .d2 L φ * G)| := abs_mul _ _
      _ ≤ |μ| * trErr := mul_le_mul_of_nonneg_left hmass_diff (abs_nonneg μ)
  have hvolY : vol .d2 R Y ≤ (w / 4) ^ 2 :=
    (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card (hY.trans Finset.inter_subset_left))
      (pow_nonneg hR0.le _)).trans (K.vol_box_le hR0 z)
  have hvolBE : vol .d2 R (K.large z ∩ Wᶜ) ≤ (40 * w + 3) ^ 2 :=
    (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left)
      (pow_nonneg hR0.le _)).trans (K.vol_large_le_full hR1 hw0.le z)
  have hvolY_nn : 0 ≤ vol .d2 R Y := div_nonneg (Nat.cast_nonneg _) (pow_nonneg hR0.le _)
  have hκ25 : kappaConst .d2 ≤ 25 := kappaConst_le_twenty_five .d2
  have hκ0 : 0 < kappaConst .d2 := Sec1.kappaConst_pos .d2
  have hρ1 : rhoStarConst .d2 ≤ 1 := (Sec1.rhoStar_lt_one .d2).le
  have hρ0 : 0 < rhoStarConst .d2 := Sec1.rhoStarConst_pos .d2
  have hQ1 : kappaConst .d2 ^ 2 * rhoStarConst .d2 * (((2 ^ kc : ℕ) : ℝ) / R) ^ 2 * vol .d2 R Y ≤
      1 / 4 := by
    have hrat : ((2 ^ kc : ℕ) : ℝ) / R ≤ c₀ / w := by
      rw [div_le_iff₀ hR0]
      exact hac_hi.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hς, hs, hζ0]) hR0.le)
    have hκρ : kappaConst .d2 ^ 2 * rhoStarConst .d2 ≤ 625 := by nlinarith only [hκ0, hκ25, hρ0, hρ1]
    have hc0_2 : c₀ ^ 2 ≤ 1 / 10000 := (pow_le_pow_left₀ hc.le hc' 2).trans (by norm_num)
    have hprod : kappaConst .d2 ^ 2 * rhoStarConst .d2 * (((2 ^ kc : ℕ) : ℝ) / R) ^ 2 * vol .d2 R Y ≤
        625 * (c₀ / w) ^ 2 * (w / 4) ^ 2 :=
      mul_le_mul (mul_le_mul hκρ (pow_le_pow_left₀ (by positivity) hrat 2) (sq_nonneg _) (by norm_num))
        hvolY hvolY_nn (by positivity)
    have heq : 625 * (c₀ / w) ^ 2 * (w / 4) ^ 2 = (625 / 16 : ℝ) * c₀ ^ 2 := by
      field_simp [hw0.ne']; ring
    linarith only [hprod, heq, hc0_2]
  have hQ2 : |μ - kappaConst .d2| * rhoStarConst .d2 * vol .d2 R Y ≤ 1 / 4 := by
    have hμ_le : |μ - kappaConst .d2| ≤ (1 / 4 : ℝ) / ((w / 4) ^ 2 + 1) :=
      hμ.trans (min_le_right _ _)
    have h1 : |μ - kappaConst .d2| * rhoStarConst .d2 ≤ |μ - kappaConst .d2| :=
      mul_le_of_le_one_right (abs_nonneg _) hρ1
    calc |μ - kappaConst .d2| * rhoStarConst .d2 * vol .d2 R Y
        ≤ ((1 / 4 : ℝ) / ((w / 4) ^ 2 + 1)) * ((w / 4) ^ 2 + 1) :=
          mul_le_mul (h1.trans hμ_le) (by linarith only [hvolY]) hvolY_nn (by positivity)
      _ = 1 / 4 := div_mul_cancel₀ _ (by positivity)
  have hQ3 : hotKeepLipConst * kappaConst .d2 * rhoStarConst .d2 / R * vol .d2 R Y ≤ 1 / 4 := by
    have hR_big : 800 * (w / 4) ^ 2 ≤ R :=
      ((le_add_of_nonneg_right (by norm_num)).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hR
    have hΛ : hotKeepLipConst ≤ 8 := by
      unfold hotKeepLipConst; linarith only [Real.pi_lt_four]
    have h1 : hotKeepLipConst * kappaConst .d2 * rhoStarConst .d2 ≤ 200 := by
      have ha : hotKeepLipConst * kappaConst .d2 ≤ 8 * 25 :=
        mul_le_mul hΛ hκ25 hκ0.le (by norm_num)
      exact (mul_le_of_le_one_right (mul_nonneg hotKeepLipConst_nonneg hκ0.le) hρ1).trans
        (ha.trans_eq (by norm_num))
    have h2 : hotKeepLipConst * kappaConst .d2 * rhoStarConst .d2 / R * vol .d2 R Y ≤
        (200 / R) * (w / 4) ^ 2 :=
      mul_le_mul (div_le_div_of_nonneg_right h1 hR0.le) hvolY hvolY_nn (by positivity)
    have h3 : (200 / R) * (w / 4) ^ 2 ≤ 1 / 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hR0]; linarith
    exact h2.trans h3
  have hQ4 : (2 * (hotKeepLipConst + 1 + cK) ^ 2 + |μ|) * trErr ≤ 1 / 4 := by
    have hμ_le27 : |μ| ≤ 27 := by
      have h1 : |μ - kappaConst .d2| ≤ 1 := hμ.trans (min_le_left _ _)
      have h2 := abs_sub_abs_le_abs_sub μ (kappaConst .d2)
      rw [abs_of_pos hκ0] at h2; linarith
    have hcoef_le : 2 * (hotKeepLipConst + 1 + cK) ^ 2 + |μ| ≤ M₁ := by dsimp [M₁]; linarith
    have htr_nn : 0 ≤ trErr := by
      have htr0 : 0 ≤ Holes.matTraceNorm (Pair.block (d := .d2) (K.large z ∩ Wᶜ)
          (Ppair.F * Ppair.Fᴴ - Pair.ballKernel .d2 L R χ₀)) := by
        unfold Holes.matTraceNorm; exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
      have hη_nn : 0 ≤ η := htr0.trans hefull.2.2
      dsimp only [trErr]
      exact add_nonneg hη_nn (mul_nonneg (by positivity)
        (mul_nonneg hρ0.le (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hR0.le _))))
    have hM1_η : M₁ * η ≤ 1 / 8 := by
      have h1 : η ≤ (1 / 8 : ℝ) / M₁ := hη.trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 := (le_div_iff₀ hM₁0).mp h1; linarith
    have hM1_δ : M₁ * (((8 / 3 : ℝ) * δN) * (rhoStarConst .d2 * vol .d2 R (K.large z ∩ Wᶜ))) ≤ 1 / 8 := by
      have h1 : Real.sqrt η₀ ≤ (1 / 8 : ℝ) / (M₁ * M₂ * S) :=
        (Real.sqrt_le_sqrt ((min_le_right _ _).trans (min_le_right _ _))).trans_eq
          (Real.sqrt_sq (by positivity))
      have h2 : δN ≤ (1 / 8 : ℝ) / (M₁ * M₂) := by
        calc δN ≤ S * ((1 / 8 : ℝ) / (M₁ * M₂ * S)) :=
              mul_le_mul (by dsimp [S]; linarith) (hsqrt_le.trans h1) (Real.sqrt_nonneg _) hS0.le
          _ = (1 / 8 : ℝ) / (M₁ * M₂) := by field_simp [hS0.ne', hM₁0.ne', hM₂0.ne']
      have h3 : (8 / 3 : ℝ) * (rhoStarConst .d2 * vol .d2 R (K.large z ∩ Wᶜ)) ≤ M₂ := by
        dsimp [M₂]
        have hvol_nn : 0 ≤ vol .d2 R (K.large z ∩ Wᶜ) :=
          div_nonneg (Nat.cast_nonneg _) (pow_nonneg hR0.le _)
        have : rhoStarConst .d2 * vol .d2 R (K.large z ∩ Wᶜ) ≤ (40 * w + 3) ^ 2 :=
          (mul_le_of_le_one_left hvol_nn hρ1).trans hvolBE
        linarith
      calc M₁ * (((8 / 3 : ℝ) * δN) * (rhoStarConst .d2 * vol .d2 R (K.large z ∩ Wᶜ)))
          = M₁ * (((8 / 3 : ℝ) * (rhoStarConst .d2 * vol .d2 R (K.large z ∩ Wᶜ))) * δN) := by ring
        _ ≤ M₁ * (M₂ * ((1 / 8 : ℝ) / (M₁ * M₂))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h3 h2 hδN_nn hM₂0.le) hM₁0.le
        _ = 1 / 8 := by field_simp [hM₁0.ne', hM₂0.ne']
    have hsplit : M₁ * trErr =
        M₁ * η + M₁ * (((8 / 3 : ℝ) * δN) * (rhoStarConst .d2 * vol .d2 R (K.large z ∩ Wᶜ))) := by
      dsimp only [trErr]; ring
    exact (mul_le_mul_of_nonneg_right hcoef_le htr_nn).trans (by linarith only [hsplit, hM1_η, hM1_δ])
  dsimp only at href_en
  linarith only [href_en, hgrad_diff, hμ_diff, hQ1, hQ2, hQ3, hQ4]

variable {R w ς ζ η μ : ℝ} {kc : ℕ} {I N₀ : Region .d2 L}

/-- The scalar estimate on every cell, with the constant of the general library at `ς / 16`. -/
theorem hole_le {φ : Sites .d2 L → ℝ} (s : Scales I R ς ζ μ kc) (hw : 2 ≤ w)
    (c : Cutoff R w I N₀ φ) (K : Cells .d2 L R w) (z : Sites .d2 L) (p : Pair .d2 L) :
    cellHoleExcess K ζ μ I (factor ς ζ R kc I p) φ z ≤
      hotSimpleConst .d2 (ς/16) ζ 16 * p.localTrace (K.large z ∩ Iᶜ) :=
  hole_simple_le s.nonempty hw s.hς s.small s.hζ s.narrow s.large s.hr4 s.hL_r s.hϱ s.mu_le
    s.divides s.lower s.upper K z p c

end SquareTJ.Wide.Cell
