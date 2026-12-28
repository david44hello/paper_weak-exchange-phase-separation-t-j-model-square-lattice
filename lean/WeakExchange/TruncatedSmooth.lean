-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.TruncatedPair
public import WeakExchange.TruncatedPatch
public import WeakExchange.NearSurfacePeriod
import Mathlib

/-! # The one-body pair using the smooth cutoff of the near-surface theorem -/

@[expose] public section
noncomputable section
namespace WeakExchange.TruncatedPair
open HubbardCoexistence HubbardFerro HubbardSurface
open HubbardTexture (sq2)

variable {d : Dim} {L : ℕ} [NeZero L]

lemma isRadialCutoff_smooth : IsRadialCutoff WeakExchange.textureCutoff 16 :=
  ⟨textureCutoff_nonneg,textureCutoff_le_one,fun _ => textureCutoff_eq_zero,
    fun _ => textureCutoff_eq_one,abs_textureCutoff_sub_le⟩

theorem nearPairQ_eq (F : Kernel d L) (W : Window) (ζ R : ℝ) (I Y : Region d L) :
    NearSurface.nearPairQ F W ζ R I Y =
      exteriorTouchQ W R F (NearSurface.nearExt d ζ R I Y) := rfl

theorem smooth_pair_spec
    {R w : ℝ} (hR : 0 < R) (hw : 24 ≤ w) (hwR : 64 ≤ w*R)
    {kc : ℕ} (hL : 2 ^ kc ∣ L) (ς : ℝ)
    (I N : Region d L)
    {S_hot : Finset (Sites d L)} (hot : S_hot ⊆ Iᶜ)
    (p : Pair d L) {u : Spinor} (hu : sq2 u = 1)
    (W : Window) (μ : ℝ)
    (hs : JointState.SlowOn R w I N (collarTexDir I (Whitney.whitneyKernel d L ς kc Iᶜ) p u)) :
    let S := Whitney.whitneyKernel d L ς kc Iᶜ
    let C := patchCollar hR hw hwR I N hot WeakExchange.textureCutoff S p hu hs
    let r := C.toPair isRadialCutoff_smooth (whitneyKernel_isSubMarkovKernel hL ς Iᶜ) W μ
    let ρ_sea := ((fermiModes d L W μ).card : ℝ) / (torusSites d L : ℝ)
    Pair.preserves R p r I ∧
    Pair.joinsSea W R μ w r I ∧
    r.excess W R μ Finset.univ ≤
      (truncateKeep p C.χ_S C.hχ_S).excess W R μ I +
      exteriorTouchQ W R C.factorTilde Iᶜ -
      R ^ 2 * μ * factorTrace C.factorTilde Iᶜ +
      exchangeDensity d.toNat * (∑ x ∈ C.Ω_E, (1 - (C.ψ x) ^ 2)) / R ^ d.toNat +
      ρ_sea * seaMultiscaleGrad W R C.K_patch C.ψ C.ξ_E C.θ +
      seaBulkDefect d L W R μ * vol d R (Finset.univ : Region d L) := by
  intro S C r ρ_sea
  have hS : IsSubMarkovKernel Iᶜ S := whitneyKernel_isSubMarkovKernel hL ς Iᶜ
  have hpos : 0 < 5 * w * R := by nlinarith
  exact ⟨C.toPair_preserves isRadialCutoff_smooth hS W μ,
    C.toPair_joinsSea isRadialCutoff_smooth hS W μ hpos,
    toPair_excess_le C isRadialCutoff_smooth hS W μ hR⟩

end WeakExchange.TruncatedPair
