-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.NearSurface
public import WeakExchange.ShiftBounds
public import WeakExchange.CellDirections
import Mathlib

/-! # Near-surface estimate for the smooth Whitney kernel with the shift bound discharged -/

@[expose] public section
noncomputable section
namespace WeakExchange.NearSurface
open HubbardCoexistence HubbardFerro HubbardSurface

variable {d : Dim} {L : ℕ} [NeZero L]

theorem qBlock_eq (p : Pair d L) (W : Window) (R : ℝ) (i : ℕ) (Y : Region d L) :
    qBlock p W R i Y = ShiftBounds.qBlock p W i R Y := by
  unfold qBlock ShiftBounds.qBlock ShiftBounds.qStart ShiftBounds.dyadicBlockAvg
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ',mul_assoc]

theorem shift_bound (p : Pair d L) (W : Window) {R : ℝ} (hR : 0 < R) :
    ShiftBound p W R 2304 5 := by
  refine shiftBound_of_inv_sq hR.ne' ?_
  intro i _ Z b _ v hv
  rw [ShiftBounds.torusMaxDist_comm_eq] at hv
  dsimp only
  rw [qBlock_eq]
  exact ShiftBounds.lemma_15_2_a_explicit p W i v hv hR.ne' Z

lemma smooth_cutoff : IsTextureCutoff WeakExchange.textureCutoff 16 :=
  ⟨by norm_num,textureCutoff_nonneg,textureCutoff_le_one,
    fun _ => textureCutoff_eq_zero, fun _ => textureCutoff_eq_one,abs_textureCutoff_sub_le⟩

lemma same_texture (ϑ : ℝ → ℝ) (v : Fin 3 → ℝ) :
    textureMatrix ϑ v = WeakExchange.textureMatrix ϑ v := by
  have he : dirOf v = unitVec3 v := by
    funext i
    rw [dirOf,unitVec3,div_eq_inv_mul]
    rfl
  rw [textureMatrix,he]
  rfl

theorem same_field (ς : ℝ) (kc : ℕ) (I : Region d L) (p : Pair d L) :
    textureField WeakExchange.textureCutoff ς kc I p =
      p.textureFactor WeakExchange.textureCutoff Iᶜ (Whitney.whitneyKernel d L ς kc Iᶜ) := by
  rw [p.whitney_textureFactor (textureCutoff_eq_zero (by norm_num))]
  ext ⟨x,i⟩ k
  rw [textureField,Matrix.of_apply,same_texture]
  have he := congrFun (smoothedFactor_spinor_eq ς kc Iᶜ
    (fun z => WeakExchange.textureMatrix WeakExchange.textureCutoff (whitneyDir ς kc I p z))
    p.F x k) i
  refine Eq.trans ?_ he.symm
  have hv : col (whitneyField ς kc I p) x k =
      Whitney.whitneyS d L ς kc Iᶜ (fun y s => p.F (y,s) k) x := by
    funext t
    simp [col,whitneyField,Whitney.whitneyS_eq_sum_kernel,Finset.sum_apply]
  rw [hv]

theorem lemma_15_3_smooth {R w A ς ζ : ℝ} {q kc : ℕ} {O : Region d L}
    {π : Law (Region d L)} (hLaw : SurfaceLaw d R w A q O π)
    (W : Window) (p : Pair d L)
    (hR : 0 < R) (hς₀ : 0 < ς) (hς₄ : ς ≤ 1/4) (hζ : 0 < ζ)
    (hq : 20*ζ*R+4 ≤ (q:ℝ)) (hL : 2^kc ∣ L)
    (hl : (W.stop:ℝ)/2 ≤ ((2^kc:ℕ):ℝ)) (hu : ((2^kc:ℕ):ℝ) ≤ ς*ζ*R)
    (hsub : 6*(W.stop:ℝ) + 26*ς*ζ*R ≤ ζ*R) (Y : Region d L) :
    π.mean (fun I => tildeQGen WeakExchange.textureCutoff W ς kc ζ R p I Y) ≤
      (nearSurfaceConst d 16 2304 * A / ((q:ℝ)/R)) *
        (ζ + ς⁻¹ * ((W.stop:ℝ)/R)) *
        (p.q W R (thicken d (ζ*R) Y) + p.localTrace (thicken d (ζ*R) Y)) :=
  lemma_15_3_gen smooth_cutoff hLaw (shift_bound p W hR) (by norm_num) (by norm_num)
    hR hς₀ hς₄ hζ hq hL hl hu (by linarith) Y

end WeakExchange.NearSurface
