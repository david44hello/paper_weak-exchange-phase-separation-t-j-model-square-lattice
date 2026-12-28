-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SeaPatch
public import WeakExchange.SeaDensity
public import WeakExchange.JointLocalize
import Mathlib

/-! # The sea and volume price on active boxes of the exterior -/

@[expose] public section
noncomputable section
namespace WeakExchange.TruncatedPair
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState
open HubbardTexture (sq2)
open scoped BigOperators

variable {d : Dim} {L : ℕ} [NeZero L] {R w : ℝ} {I N : Region d L}
  {S : Sites d L → Sites d L → ℝ} {p : Pair d L} {u : Spinor}

def edgeSum (R w : ℝ) (I N : Region d L) (u : Spinor) (n : Sites d L → Fin 3 → ℝ)
    (Y : Region d L) :=
  ∑ a : Fin d.toNat, ∑ x ∈ Y, sideBond R w u I N n x (x + Pi.single a 1)

def localSea (K : Cells d L R w) (I N : Region d L) (u : Spinor)
    (n : Sites d L → Fin 3 → ℝ) (z : Sites d L) :=
  let ψ := seaWeightOne R w (blochVec u) I N n
  let Y := slice I K z
  exchangeDensity d.toNat *
    (∑ x ∈ Y ∩ collarOmegaE R w I N, (1 - (ψ x)^2)) / R^d.toNat +
    densityCap d / R^d.toNat * (9 * edgeSum R w I N u n Y)

omit [NeZero L] in
lemma edges_nonneg (R w : ℝ) (I N : Region d L) (u : Spinor)
    (n : Sites d L → Fin 3 → ℝ) (Y : Region d L) :
    0 ≤ edgeSum R w I N u n Y := by
  have h := seaPartGradConst_pos d
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => ?_
  simp only [sideBond,seaBondTerm]
  have hv := vecNormSq_nonneg (turnedDirOne R w u I n (x + Pi.single a 1) - turnedDirOne R w u I n x)
  split <;> positivity

lemma edges_local (hR : 1 ≤ R) (hw : 2 ≤ w) (hu : sq2 u = 1) (K : Cells d L R w)
    (I N : Region d L) {n : Sites d L → Fin 3 → ℝ} (hn : ∀ z, vecNormSq (n z) = 1) :
    edgeSum R w I N u n Finset.univ =
      ∑ z ∈ activeBoxes K I, edgeSum R w I N u n (slice I K z) := by
  unfold edgeSum slice
  rw [Finset.sum_comm (s := activeBoxes K I)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← active_sum I K _ (Finset.Subset.refl _)]
  exact (Finset.sum_subset (Finset.subset_univ _)
    fun x _ hx => sideBond_support hR hw hu N hn a x hx).symm

lemma volume_local (hw : 2 ≤ w) (K : Cells d L R w) (I N : Region d L)
    (u : Spinor) (n : Sites d L → Fin 3 → ℝ) :
    let ψ := seaWeightOne R w (blochVec u) I N n
    (∑ x ∈ collarOmegaE R w I N, (1-(ψ x)^2)) =
      ∑ z ∈ activeBoxes K I, ∑ x ∈ slice I K z ∩ collarOmegaE R w I N, (1-(ψ x)^2) := by
  intro ψ
  let U := collarOmegaE R w I N
  have h : (∑ x ∈ U, (1-(ψ x)^2)) = ∑ x ∈ outerBand R w I ∩ U, (1-(ψ x)^2) := by
    refine (Finset.sum_subset Finset.inter_subset_right ?_).symm
    intro x hx hnot
    have hd : ¬ rescaledDist R I x ≤ 5*w := fun h =>
      hnot (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨(collarOmegaE_subset_compl R w I N) hx,h⟩,hx⟩)
    unfold ψ
    rw [seaWeightOne_of_four_w_add_one_le _ _ _ (by linarith),one_pow,sub_self]
  refine h.trans ?_
  rw [active_sum I K _ Finset.inter_subset_left]
  simp only [slice,Finset.inter_assoc,U]

variable (hR : 0 < R) (hw : 24 ≤ w) (hwR : 64 ≤ w*R)
  {S_hot : Region d L} (hot : S_hot ⊆ Iᶜ) (ϑ : ℝ → ℝ)
  (hu : sq2 u = 1) (hs : SlowOn R w I N (collarTexDir I S p u))

theorem patch_local (hi : I.Nonempty) (hR1 : 1 ≤ R) (hwL : w*R ≤ 32*L)
    (K : Cells d L R w) (W : Window) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ densityCap d / R^d.toNat) :
    let C := patchCollar hR hw hwR I N hot ϑ S p hu hs
    exchangeDensity d.toNat * (∑ x ∈ C.Ω_E, (1-(C.ψ x)^2)) / R^d.toNat +
      ρ * seaMultiscaleGrad W R C.K_patch C.ψ C.ξ_E C.θ ≤
        ∑ z ∈ activeBoxes K I, localSea K I N u (collarTexDir I S p u) z := by
  intro C
  let n := collarTexDir I S p u
  have hw2 : 2 ≤ w := by linarith
  have hn := collarTexDir_norm_sq I S p hu
  have he : ρ * seaMultiscaleGrad W R C.K_patch C.ψ C.ξ_E C.θ ≤
      densityCap d / R^d.toNat * (9 * edgeSum R w I N u n Finset.univ) :=
    (mul_le_mul_of_nonneg_left (patch_unit_sum hR hw hwR hot ϑ hu hs hi hwL W) hρ).trans
      (mul_le_mul_of_nonneg_right hρ' (mul_nonneg (by norm_num) (edges_nonneg ..)))
  have eψ : C.ψ = seaWeightOne R w (blochVec u) I N n :=
    funext (psi_eq hi (by linarith) p S u N R)
  have eΩ : C.Ω_E = collarOmegaE R w I N := rfl
  refine (add_le_add le_rfl he).trans (le_of_eq ?_)
  rw [eψ,eΩ,volume_local hw2 K I N u n,edges_local hR1 hw2 hu K I N hn]
  simp only [localSea,Finset.mul_sum,Finset.sum_div,Finset.sum_add_distrib,n]

end WeakExchange.TruncatedPair
