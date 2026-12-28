-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.NearSurfaceProb
public import WeakExchange.NearSurfaceFields
public import WeakExchange.Interior
import Mathlib

/-!
# Near-surface one-body energy estimate (Section 15.2, Lemma 15.3)

In both dimensions (`d = .d2` and `d = .d3`), using the actual multiscale form
`Pair.q`, the Whitney averaging operator `Whitney.whitneyS`, and the surface
geometry of `SurfaceLaw`, we define the near-surface quantity `\tilde q_Y`
(`tildeQGen` and canonical `tildeQ`) for the combined field `F¹` (`p.F` on `I`
and `G = M 𝒮 F` on `Iᶜ`) and prove Lemma 15.3 (`lemma_15_3_gen`, `lemma_15_3`,
and `lemma_15_3_of_correctPeriod`), taking Lemma 15.2(a) as the explicit premise
`ShiftBound` while discharging Lemma 15.2(c) unconditionally via
`spinDir_sub_sq_mul_siteNormSq_le`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace NearSurface

open HubbardCoexistence HubbardFerro HubbardSurface
open HubbardTexture (sq2)
open scoped BigOperators

/-! ### Periodic balls and translation bounds on `Sites d L` -/

section TorusBalls
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Periodic maximum-norm open ball `{v : Sites d L | torusMaxDist 0 v < B}` around `0`. -/
def torusBall (d : Dim) (L : ℕ) [NeZero L] (B : ℝ) : Region d L :=
  Finset.univ.filter fun v : Sites d L => (torusMaxDist 0 v : ℝ) < B

lemma sum_filter_torusMaxDist_lt_eq (x : Sites d L) (B : ℝ) (φ : Sites d L → ℝ) :
    (∑ z ∈ Finset.univ.filter (fun z : Sites d L => (torusMaxDist x z : ℝ) < B), φ z) =
      ∑ v ∈ torusBall d L B, φ (x + v) := by
  unfold torusBall
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun z => ?_
  have hdist : torusMaxDist 0 (z - x) = torusMaxDist x z := by
    have h := Whitney.torusMaxDist_sub_right x z x
    simpa only [sub_self] using h
  have hadd : x + (z - x) = z := by abel
  simp only [Equiv.subRight_apply, hdist, hadd]

/-- For every `B ≥ 1`, `|(torusBall d L B)| ≤ (3 B)^d` without any size restriction on `L`. -/
lemma torusBall_card_le {B : ℝ} (hB : 1 ≤ B) :
    ((torusBall d L B).card : ℝ) ≤ (3 : ℝ) ^ d.toNat * B ^ d.toNat := by
  have hB0 : 0 ≤ B := by linarith
  set m : ℕ := ⌊B⌋₊
  let ψ : Fin (2 * m + 1) → ZMod L := fun k => ((k.val : ℕ) : ZMod L) - (m : ZMod L)
  let I1 : Finset (ZMod L) := Finset.univ.image ψ
  have hsub : torusBall d L B ⊆ Fintype.piFinset (fun _ : Fin d.toNat => I1) := by
    intro v hv
    have hv_lt : (torusMaxDist 0 v : ℝ) < B := (Finset.mem_filter.mp hv).2
    have hv_nat : torusMaxDist 0 v ≤ m := (Nat.le_floor_iff hB0).mpr hv_lt.le
    refine Fintype.mem_piFinset.mpr fun j => ?_
    have hcj : Whitney.coordDist 0 (v j) ≤ m :=
      (Whitney.coordDist_le_torusMaxDist 0 v j).trans hv_nat
    rw [Whitney.coordDist_comm] at hcj
    unfold Whitney.coordDist at hcj
    rw [sub_zero] at hcj
    have hltL : (v j).val < L := ZMod.val_lt (v j)
    have hor : (v j).val ≤ m ∨ L - (v j).val ≤ m := by omega
    rcases hor with hle | hge
    · refine Finset.mem_image.mpr ⟨⟨m + (v j).val, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp [ψ]
      rw [Nat.cast_add, add_sub_cancel_left, ZMod.natCast_zmod_val]
    · set r : ℕ := L - (v j).val
      have hr_le : r ≤ m := hge
      have hrv : (v j).val + r = L := by omega
      refine Finset.mem_image.mpr ⟨⟨m - r, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp [ψ]
      rw [Nat.cast_sub hr_le, sub_sub_cancel_left]
      have hsum0 : v j + (r : ZMod L) = 0 := by
        rw [← ZMod.natCast_zmod_val (v j), ← Nat.cast_add, hrv, ZMod.natCast_self]
      linear_combination -hsum0
  have hI1_card : I1.card ≤ 2 * m + 1 :=
    Finset.card_image_le.trans (by simp)
  have hcard_nat : (torusBall d L B).card ≤ (2 * m + 1) ^ d.toNat := by
    refine (Finset.card_le_card hsub).trans ?_
    rw [Fintype.card_piFinset_const]
    exact Nat.pow_le_pow_left hI1_card d.toNat
  have hm_le : (m : ℝ) ≤ B := Nat.floor_le hB0
  have h2m1 : ((2 * m + 1 : ℕ) : ℝ) ≤ 3 * B := by
    push_cast
    linarith
  calc
    ((torusBall d L B).card : ℝ)
      ≤ (((2 * m + 1) ^ d.toNat : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    _ = ((2 * m + 1 : ℕ) : ℝ) ^ d.toNat := by push_cast; rfl
    _ ≤ (3 * B) ^ d.toNat := pow_le_pow_left₀ (Nat.cast_nonneg _) h2m1 d.toNat
    _ = (3 : ℝ) ^ d.toNat * B ^ d.toNat := mul_pow 3 B d.toNat

/-- Shifting the summation variable by `v` with `torusMaxDist 0 v ≤ r` maps a nonnegative
sum over `Z` into a sum over `thicken d r Z`. -/
lemma sum_shift_le_thicken {r : ℝ} (Z : Region d L) {v : Sites d L}
    (hv : (torusMaxDist 0 v : ℝ) ≤ r) (g : Sites d L → ℝ) (hg : ∀ u, 0 ≤ g u) :
    (∑ x ∈ Z, g (x + v)) ≤ ∑ u ∈ thicken d r Z, g u := by
  have h1 : (∑ x ∈ Z, g (x + v)) = ∑ x : Sites d L, if x ∈ Z then g (x + v) else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h2 : (∑ u ∈ thicken d r Z, g u) =
      ∑ u : Sites d L, if u ∈ thicken d r Z then g u else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [h1, h2]
  have hreindex : (∑ x : Sites d L, if x ∈ Z then g (x + v) else 0) =
      ∑ u : Sites d L, if u - v ∈ Z then g u else 0 := by
    refine Fintype.sum_equiv (Equiv.addRight v) _ _ fun x => ?_
    change (if x ∈ Z then g (x + v) else 0) = if (x + v) - v ∈ Z then g (x + v) else 0
    rw [add_sub_cancel_right]
  rw [hreindex]
  refine Finset.sum_le_sum fun u _ => ?_
  by_cases huv : u - v ∈ Z
  · have hu_th : u ∈ thicken d r Z := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, u - v, huv, ?_⟩
      have hd : torusMaxDist u (u - v) = torusMaxDist 0 v := by
        have h := Whitney.torusMaxDist_sub_right u (u - v) (u - v)
        rw [sub_sub_cancel, sub_self, Whitney.torusMaxDist_comm] at h
        exact h.symm
      rwa [hd]
    simp [huv, hu_th]
  · simp [huv]
    split_ifs
    · exact hg u
    · exact le_rfl

lemma torusMaxDist_single_le (a : Fin d.toNat) (s : ℕ) :
    torusMaxDist (0 : Sites d L) (Pi.single a (s : ZMod L)) ≤ s := by
  rw [Whitney.torusMaxDist_eq_sup_coordDist]
  refine Finset.sup_le fun j _ => ?_
  by_cases hja : j = a
  · subst hja
    simpa [Pi.single_eq_same] using coordDist_add_nat_le (0 : ZMod L) s
  · simp [Pi.single_eq_of_ne hja, Whitney.coordDist_self]

end TorusBalls

/-! ### Block energy `qBlock` and the explicit Lemma 15.2(a) premise `ShiftBound` -/

section ShiftPremise
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Single-block shifted difference energy `q^{(i)}_Y` on dyadic scale block
`[2^i * W.s, 2^(i+1) * W.s)`, in rescaled units (including `R²`). -/
def qBlock (p : Pair d L) (W : Window) (R : ℝ) (i : ℕ) (Y : Region d L) : ℝ :=
  ∑ a : Fin d.toNat,
    1 / ((2 : ℝ) ^ i * (W.s : ℝ)) *
      ∑ s ∈ Finset.Ico (2 ^ i * W.s) (2 ^ (i + 1) * W.s),
        p.shifted Y R (fun _ _ => sq2) a s

lemma shifted_sq2_nonneg (p : Pair d L) (Y : Region d L) (R : ℝ)
    (a : Fin d.toNat) (s : ℕ) :
    0 ≤ p.shifted Y R (fun _ _ => sq2) a s := by
  unfold Pair.shifted
  refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => ?_)
  dsimp only
  split_ifs
  · exact Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _
  · exact le_rfl

lemma shifted_sq2_mono (p : Pair d L) {Y₁ Y₂ : Region d L} (h : Y₁ ⊆ Y₂)
    (R : ℝ) (a : Fin d.toNat) (s : ℕ) :
    p.shifted Y₁ R (fun _ _ => sq2) a s ≤ p.shifted Y₂ R (fun _ _ => sq2) a s := by
  unfold Pair.shifted
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hterm : ∀ x ∈ Y₁,
      (if x + Pi.single a (s : ZMod L) ∈ Y₁ then
        ∑ k : Orb d L, sq2 (p.deltaColumn x (x + Pi.single a (s : ZMod L)) k) else 0) ≤
      (if x + Pi.single a (s : ZMod L) ∈ Y₂ then
        ∑ k : Orb d L, sq2 (p.deltaColumn x (x + Pi.single a (s : ZMod L)) k) else 0) := by
    intro x _
    by_cases hy₁ : x + Pi.single a (s : ZMod L) ∈ Y₁
    · have hy₂ : x + Pi.single a (s : ZMod L) ∈ Y₂ := h hy₁
      simp [hy₁, hy₂]
    · simp only [hy₁, ↓reduceIte]
      split_ifs
      · exact Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _
      · exact le_rfl
  refine (Finset.sum_le_sum hterm).trans ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ => ?_
  split_ifs
  · exact Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _
  · exact le_rfl

lemma qBlock_nonneg (p : Pair d L) (W : Window) (R : ℝ) (i : ℕ) (Y : Region d L) :
    0 ≤ qBlock p W R i Y := by
  unfold qBlock
  refine Finset.sum_nonneg fun a _ => mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun s _ => shifted_sq2_nonneg p Y R a s

lemma qBlock_mono (p : Pair d L) (W : Window) (R : ℝ) (i : ℕ)
    {Y₁ Y₂ : Region d L} (h : Y₁ ⊆ Y₂) :
    qBlock p W R i Y₁ ≤ qBlock p W R i Y₂ := by
  unfold qBlock
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum fun s _ => shifted_sq2_mono p h R a s

/-- Averaging `qBlock p W R i Y` over `i ∈ [0, W.n)` recovers `p.q W R Y` exactly. -/
theorem mean_qBlock_eq_q (p : Pair d L) (W : Window) (R : ℝ) (Y : Region d L) :
    1 / (W.n : ℝ) * ∑ i ∈ Finset.range W.n, qBlock p W R i Y = p.q W R Y := by
  unfold Pair.q HubbardFerro.scaleAvg qBlock
  rw [Finset.sum_comm, Finset.mul_sum]

/-- Explicit premise encoding **Lemma 15.2(a)** for `(p, W, R)` with amplitude constant
`C_amp` and neighborhood-enlargement constant `C_rad`:
for every block index `i ∈ [0, W.n)`, region `Z`, scale `b ≥ 0`, and displacement `v`
with `torusMaxDist 0 v ≤ b`, setting `b' = max b (2^i * W.s)`,
`R² ∑_{x ∈ Z} ∑_k ‖F_k(x + v) - F_k(x)‖² ≤ C_amp b'² q^{(i)}_{Z^{(C_rad b')}}`. -/
def ShiftBound (p : Pair d L) (W : Window) (R C_amp C_rad : ℝ) : Prop :=
  ∀ i ∈ Finset.range W.n, ∀ (Z : Region d L) {b : ℝ}, 0 ≤ b →
    ∀ v : Sites d L, (torusMaxDist 0 v : ℝ) ≤ b →
      let b' := max b ((2 ^ i * W.s : ℕ) : ℝ)
      R ^ 2 * (∑ x ∈ Z, ∑ k : Orb d L, sq2 (p.deltaColumn x (x + v) k)) ≤
        C_amp * b' ^ 2 * qBlock p W R i (thicken d (C_rad * b') Z)

/-- Equivalent `R⁻²`-divided formulation of Lemma 15.2(a) implies `ShiftBound`. -/
lemma shiftBound_of_inv_sq {p : Pair d L} {W : Window} {R C_amp C_rad : ℝ}
    (hR : R ≠ 0)
    (h : ∀ i ∈ Finset.range W.n, ∀ (Z : Region d L) {b : ℝ}, 0 ≤ b →
      ∀ v : Sites d L, (torusMaxDist 0 v : ℝ) ≤ b →
        let b' := max b ((2 ^ i * W.s : ℕ) : ℝ)
        (∑ x ∈ Z, ∑ k : Orb d L, sq2 (p.deltaColumn x (x + v) k)) ≤
          C_amp * b' ^ 2 * R⁻¹ ^ 2 * qBlock p W R i (thicken d (C_rad * b') Z)) :
    ShiftBound p W R C_amp C_rad := by
  intro i hi Z b hb v hv
  dsimp only
  have h1 := mul_le_mul_of_nonneg_left (h i hi Z hb v hv) (sq_nonneg R)
  refine h1.trans (le_of_eq ?_)
  field_simp

end ShiftPremise

/-! ### Finite definitions of `nearExt`, `nearPairQ`, and `\tilde q_Y` (`tildeQGen`, `tildeQ`) -/

section TildeQDefs
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Exterior near-surface sites `{x ∈ Iᶜ ∩ Y : dist(x, I) ≤ 4 ζ R}` (`∅` when `I = ∅`). -/
def nearExt (d : Dim) {L : ℕ} [NeZero L] (ζ R : ℝ) (I Y : Region d L) : Region d L :=
  (Iᶜ ∩ Y) ∩ thicken d (4 * ζ * R) I

/-- Shifted-difference spinor `j ↦ F1 (y, j) k - F1 (x, j) k` for an arbitrary kernel `F1`. -/
def kernelDelta (F1 : Kernel d L) (x y : Sites d L) (k : Orb d L) : Spinor :=
  fun j => F1 (y, j) k - F1 (x, j) k

/-- Single-axis, single-step near-surface shifted-difference sum for `F1`, over all
pairs `(x, x + s e_a)` where at least one endpoint lies in `nearExt d ζ R I Y`. -/
def nearShifted (F1 : Kernel d L) (ζ R : ℝ) (I Y : Region d L)
    (a : Fin d.toNat) (s : ℕ) : ℝ :=
  let Z := nearExt d ζ R I Y
  (R / (s : ℝ)) ^ 2 * ∑ x : Sites d L,
    let y := x + Pi.single a (s : ZMod L)
    if x ∈ Z ∨ y ∈ Z then
      ∑ k : Orb d L, sq2 (kernelDelta F1 x y k)
    else 0

/-- Single-block near-surface shifted-difference average of `F1` on block `i`. -/
def nearBlockQ (F1 : Kernel d L) (W : Window) (ζ R : ℝ) (i : ℕ)
    (I Y : Region d L) : ℝ :=
  ∑ a : Fin d.toNat,
    1 / ((2 : ℝ) ^ i * (W.s : ℝ)) *
      ∑ s ∈ Finset.Ico (2 ^ i * W.s) (2 ^ (i + 1) * W.s),
        nearShifted F1 ζ R I Y a s

/-- Multiscale near-surface shifted-difference energy of `F1` (first part of `\tilde q_Y`). -/
def nearPairQ (F1 : Kernel d L) (W : Window) (ζ R : ℝ) (I Y : Region d L) : ℝ :=
  ∑ a : Fin d.toNat, HubbardFerro.scaleAvg W.n W.s (nearShifted F1 ζ R I Y a)

lemma mean_nearBlockQ_eq_nearPairQ (F1 : Kernel d L) (W : Window) (ζ R : ℝ)
    (I Y : Region d L) :
    1 / (W.n : ℝ) * ∑ i ∈ Finset.range W.n, nearBlockQ F1 W ζ R i I Y =
      nearPairQ F1 W ζ R I Y := by
  unfold nearPairQ HubbardFerro.scaleAvg nearBlockQ
  rw [Finset.sum_comm, Finset.mul_sum]

/-- Full near-surface quantity `\tilde q_Y` of Lemma 15.3 for radial cutoff `ϑ`,
window `W`, Whitney parameters `(ς, kc)`, width `ζ`, scale `R`, pair `p`, surface `I`,
and region `Y`, with `Y^* = thicken d (ζ * R) Y`. -/
def tildeQGen (ϑ : ℝ → ℝ) (W : Window) (ς : ℝ) (kc : ℕ) (ζ R : ℝ)
    (p : Pair d L) (I Y : Region d L) : ℝ :=
  let F1 := nearSurfaceField ϑ ς kc I p
  let Ystar := thicken d (ζ * R) Y
  nearPairQ F1 W ζ R I Y +
    p.localTrace (Ystar ∩ thicken d (5 * ζ * R) (rim d I ∪ rim d Iᶜ))

/-- Canonical `\tilde q_Y` specialized to `textureCutoff`. -/
def tildeQ (W : Window) (ς : ℝ) (kc : ℕ) (ζ R : ℝ)
    (p : Pair d L) (I Y : Region d L) : ℝ :=
  tildeQGen textureCutoff W ς kc ζ R p I Y

/-- `tildeQGen` dominates the variant whose trace term is taken over
`Y^* ∩ thicken d (5 * ζ * R) I ∩ thicken d (5 * ζ * R) Iᶜ`. -/
lemma tildeQGen_ge_inter_strips (ϑ : ℝ → ℝ) (W : Window) (ς : ℝ) (kc : ℕ)
    (ζ R : ℝ) (p : Pair d L) (I Y : Region d L) :
    let F1 := nearSurfaceField ϑ ς kc I p
    let Ystar := thicken d (ζ * R) Y
    nearPairQ F1 W ζ R I Y +
      p.localTrace (Ystar ∩ (thicken d (5 * ζ * R) I ∩ thicken d (5 * ζ * R) Iᶜ)) ≤
      tildeQGen ϑ W ς kc ζ R p I Y := by
  dsimp only [tildeQGen]
  refine add_le_add le_rfl (localTrace_mono p ?_)
  intro x hx
  rcases Finset.mem_inter.mp hx with ⟨hxY, hxS⟩
  exact Finset.mem_inter.mpr ⟨hxY, thicken_inter_thicken_compl_subset_rim I hxS⟩

end TildeQDefs

/-! ### Proof of Lemma 15.3 (Case 1, Case 2, Trace term, and Assembly) -/

section Proof15_3
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Deterministic Whitney scale `b₀(r) = max(1, min(ς r, 2^kc))` as a function of `r : ℕ`. -/
def scaleAt (ς : ℝ) (kc r : ℕ) : ℝ :=
  max 1 (min (ς * (r : ℝ)) ((2 ^ kc : ℕ) : ℝ))

omit [NeZero L] in
lemma one_le_scaleAt (ς : ℝ) (kc r : ℕ) : (1 : ℝ) ≤ scaleAt ς kc r :=
  le_max_left _ _

omit [NeZero L] in
lemma scaleAt_pos (ς : ℝ) (kc r : ℕ) : (0 : ℝ) < scaleAt ς kc r :=
  zero_lt_one.trans_le (one_le_scaleAt ς kc r)

omit [NeZero L] in
lemma scaleAt_le_max (ς : ℝ) (kc r : ℕ) : scaleAt ς kc r ≤ ((2 ^ kc : ℕ) : ℝ) := by
  unfold scaleAt
  have h1 : (1 : ℝ) ≤ ((2 ^ kc : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  exact max_le h1 (min_le_right _ _)

omit [NeZero L] in
lemma whitneyScale_eq_scaleAt {ς : ℝ} {kc r : ℕ} {I : Region d L} {x : Sites d L}
    (h : Whitney.torusDist I x = r) :
    Whitney.whitneyScale ς kc I x = scaleAt ς kc r := by
  simp [Whitney.whitneyScale, scaleAt, h]

/-- Case-2 predicate on an oriented pair `(x, x')`: both endpoints lie in `Iᶜ` and both
have Whitney scale at least the block start `S`. -/
def isCase2 (ς : ℝ) (kc S : ℕ) (I : Region d L) (x x' : Sites d L) : Prop :=
  x ∈ Iᶜ ∧ x' ∈ Iᶜ ∧
    (S : ℝ) ≤ Whitney.whitneyScale ς kc I x ∧
    (S : ℝ) ≤ Whitney.whitneyScale ς kc I x'

instance (ς : ℝ) (kc S : ℕ) (I : Region d L) (x x' : Sites d L) :
    Decidable (isCase2 ς kc S I x x') := by
  unfold isCase2; infer_instance

/-- Explicit dimensional and Lipschitz constant for Case 1 at a single `(a, s)`. -/
def case1StepConst (d : Dim) (L_ϑ C_amp : ℝ) : ℝ :=
  72 * (1 + (2 + 8 * (2 * L_ϑ ^ 2 + 8)) * (12 : ℝ) ^ d.toNat) * C_amp * distProbConst d

/-- Explicit dimensional and Lipschitz constant for Case 2 at a single `(a, s)`. -/
def case2StepConst (d : Dim) (L_ϑ C_amp : ℝ) : ℝ :=
  5 * (800 * (1152 : ℝ) ^ d.toNat +
      12800 * (2 * L_ϑ ^ 2 + 8) * (13824 : ℝ) ^ d.toNat) * C_amp * distProbConst d

/-- Combined constant `C(d, L_ϑ, C_amp)` for Lemma 15.3. -/
def nearSurfaceConst (d : Dim) (L_ϑ C_amp : ℝ) : ℝ :=
  (d.toNat : ℝ) * (case1StepConst d L_ϑ C_amp + case2StepConst d L_ϑ C_amp) +
    10 * distProbConst d

/-- Geometric localization of any active pair `(x, x + s e_a)` with
`x ∈ nearExt d ζ R I Y ∨ x + s e_a ∈ nearExt d ζ R I Y`. -/
private lemma active_pair_geom {ζ R : ℝ} (hζ : 0 < ζ) (hR : 0 < R)
    {I Y : Region d L} {a : Fin d.toNat} {s : ℕ} (hs_stop : (s : ℝ) ≤ ζ * R)
    {x : Sites d L}
    (hact : x ∈ nearExt d ζ R I Y ∨ x + Pi.single a (s : ZMod L) ∈ nearExt d ζ R I Y) :
    let x' := x + Pi.single a (s : ZMod L)
    I.Nonempty ∧
      x ∈ thicken d (s : ℝ) Y ∧
      x' ∈ thicken d (s : ℝ) Y ∧
      (x ∈ Iᶜ → 1 ≤ Whitney.torusDist I x ∧ Whitney.torusDist I x ≤ ⌊5 * ζ * R⌋₊) ∧
      (x' ∈ Iᶜ → 1 ≤ Whitney.torusDist I x' ∧ Whitney.torusDist I x' ≤ ⌊5 * ζ * R⌋₊) := by
  set x' : Sites d L := x + Pi.single a (s : ZMod L)
  have hdist_xx' : torusMaxDist x x' ≤ s := by
    have h := Whitney.torusMaxDist_add_right (0 : Sites d L) (Pi.single a (s : ZMod L)) x
    simp only [zero_add] at h
    dsimp only [x']
    rw [show x + Pi.single a (s : ZMod L) = Pi.single a (s : ZMod L) + x by abel, h]
    exact torusMaxDist_single_le a s
  have h4ζR_nn : 0 ≤ 4 * ζ * R := by positivity
  have h5ζR_nn : 0 ≤ 5 * ζ * R := by positivity
  rcases hact with hxZ | hx'Z
  · rcases Finset.mem_inter.mp hxZ with ⟨hxEY, hxTh⟩
    rcases Finset.mem_inter.mp hxEY with ⟨hxE, hxY⟩
    have hx_strip : x ∈ Iᶜ ∩ thicken d (4 * ζ * R) I := Finset.mem_inter.mpr ⟨hxE, hxTh⟩
    obtain ⟨h1x, h4x⟩ := (mem_compl_inter_thicken_iff h4ζR_nn I x).mp hx_strip
    have hI : I.Nonempty := by
      rcases (Finset.mem_filter.mp hxTh).2 with ⟨z, hz, _⟩
      exact ⟨z, hz⟩
    have hx_Ys : x ∈ thicken d (s : ℝ) Y := mem_thicken_self (Nat.cast_nonneg s) hxY
    have hx'_Ys : x' ∈ thicken d (s : ℝ) Y := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x', x, hxY, ?_⟩
      rw [Whitney.torusMaxDist_comm]
      exact_mod_cast hdist_xx'
    have hx_r : (Whitney.torusDist I x : ℝ) ≤ 4 * ζ * R :=
      (Nat.cast_le.mpr h4x).trans (Nat.floor_le h4ζR_nn)
    have hx_5 : Whitney.torusDist I x ≤ ⌊5 * ζ * R⌋₊ :=
      (Nat.le_floor_iff h5ζR_nn).mpr (by linarith)
    have hx'_5 : x' ∈ Iᶜ → 1 ≤ Whitney.torusDist I x' ∧ Whitney.torusDist I x' ≤ ⌊5 * ζ * R⌋₊ := by
      intro hx'E
      refine ⟨Whitney.torusDist_pos_of_notMem hI (Finset.mem_compl.mp hx'E), ?_⟩
      rw [Nat.le_floor_iff h5ζR_nn]
      have htri : (Whitney.torusDist I x' : ℝ) ≤
          (Whitney.torusDist I x : ℝ) + (torusMaxDist x' x : ℝ) := by
        exact_mod_cast Whitney.torusDist_le_add_torusMaxDist I x' x
      rw [Whitney.torusMaxDist_comm] at htri
      have hxx'_r : (torusMaxDist x x' : ℝ) ≤ (s : ℝ) := by exact_mod_cast hdist_xx'
      linarith
    exact ⟨hI, hx_Ys, hx'_Ys, fun _ => ⟨h1x, hx_5⟩, hx'_5⟩
  · rcases Finset.mem_inter.mp hx'Z with ⟨hx'EY, hx'Th⟩
    rcases Finset.mem_inter.mp hx'EY with ⟨hx'E, hx'Y⟩
    have hx'_strip : x' ∈ Iᶜ ∩ thicken d (4 * ζ * R) I := Finset.mem_inter.mpr ⟨hx'E, hx'Th⟩
    obtain ⟨h1x', h4x'⟩ := (mem_compl_inter_thicken_iff h4ζR_nn I x').mp hx'_strip
    have hI : I.Nonempty := by
      rcases (Finset.mem_filter.mp hx'Th).2 with ⟨z, hz, _⟩
      exact ⟨z, hz⟩
    have hx'_Ys : x' ∈ thicken d (s : ℝ) Y := mem_thicken_self (Nat.cast_nonneg s) hx'Y
    have hx_Ys : x ∈ thicken d (s : ℝ) Y := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, x', hx'Y, ?_⟩
      exact_mod_cast hdist_xx'
    have hx'_r : (Whitney.torusDist I x' : ℝ) ≤ 4 * ζ * R :=
      (Nat.cast_le.mpr h4x').trans (Nat.floor_le h4ζR_nn)
    have hx'_5 : Whitney.torusDist I x' ≤ ⌊5 * ζ * R⌋₊ :=
      (Nat.le_floor_iff h5ζR_nn).mpr (by linarith)
    have hx_5 : x ∈ Iᶜ → 1 ≤ Whitney.torusDist I x ∧ Whitney.torusDist I x ≤ ⌊5 * ζ * R⌋₊ := by
      intro hxE
      refine ⟨Whitney.torusDist_pos_of_notMem hI (Finset.mem_compl.mp hxE), ?_⟩
      rw [Nat.le_floor_iff h5ζR_nn]
      have htri : (Whitney.torusDist I x : ℝ) ≤
          (Whitney.torusDist I x' : ℝ) + (torusMaxDist x x' : ℝ) := by
        exact_mod_cast Whitney.torusDist_le_add_torusMaxDist I x x'
      have hxx'_r : (torusMaxDist x x' : ℝ) ≤ (s : ℝ) := by exact_mod_cast hdist_xx'
      linarith
    exact ⟨hI, hx_Ys, hx'_Ys, hx_5, fun _ => ⟨h1x', hx'_5⟩⟩

/-- In Case 1 (`¬ isCase2 ς kc S I x x'`), when `1 ≤ S ≤ s < 2 S ≤ 2 * 2^kc` (`S ≤ 2^kc`)
and `0 < ς ≤ 1/4`, every exterior endpoint `y ∈ {x, x'} ∩ Iᶜ` satisfies
`torusDist I y ≤ ⌊(ς⁻¹ + 2) * S⌋₊` and `whitneyScale ς kc I y ≤ 2 * S`. -/
private lemma case1_endpoint_bounds {ς : ℝ} (hς₀ : 0 < ς) (hς₄ : ς ≤ 1 / 4)
    {kc S s : ℕ} (hS1 : 1 ≤ S) (hs2S : s < 2 * S)
    (hSkc : (S : ℝ) ≤ ((2 ^ kc : ℕ) : ℝ))
    {I : Region d L} {a : Fin d.toNat} {x : Sites d L}
    (hnot2 : ¬ isCase2 ς kc S I x (x + Pi.single a (s : ZMod L))) :
    let x' := x + Pi.single a (s : ZMod L)
    (x ∈ Iᶜ → Whitney.torusDist I x ≤ ⌊(ς⁻¹ + 2) * (S : ℝ)⌋₊ ∧
        Whitney.whitneyScale ς kc I x ≤ 2 * (S : ℝ)) ∧
      (x' ∈ Iᶜ → Whitney.torusDist I x' ≤ ⌊(ς⁻¹ + 2) * (S : ℝ)⌋₊ ∧
        Whitney.whitneyScale ς kc I x' ≤ 2 * (S : ℝ)) := by
  set x' : Sites d L := x + Pi.single a (s : ZMod L)
  have hdist_xx' : (torusMaxDist x x' : ℝ) ≤ (s : ℝ) := by
    have hnat : torusMaxDist x x' ≤ s := by
      have h := Whitney.torusMaxDist_add_right (0 : Sites d L) (Pi.single a (s : ZMod L)) x
      simp only [zero_add] at h
      dsimp only [x']
      rw [show x + Pi.single a (s : ZMod L) = Pi.single a (s : ZMod L) + x by abel, h]
      exact torusMaxDist_single_le a s
    exact_mod_cast hnat
  have hs_le : (s : ℝ) ≤ 2 * (S : ℝ) := by
    have : s ≤ 2 * S := hs2S.le
    exact_mod_cast this
  have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS1
  have hς_inv_pos : 0 < ς⁻¹ := inv_pos.mpr hς₀
  have hM_nn : 0 ≤ (ς⁻¹ + 2) * (S : ℝ) := by positivity
  -- Helper: if `whitneyScale ς kc I u < S`, then `torusDist I u < ς⁻¹ * S`
  have hdist_of_scale_lt : ∀ u : Sites d L,
      Whitney.whitneyScale ς kc I u < (S : ℝ) →
        (Whitney.torusDist I u : ℝ) < ς⁻¹ * (S : ℝ) := by
    intro u hlt
    have hmin_lt : min (ς * (Whitney.torusDist I u : ℝ)) ((2 ^ kc : ℕ) : ℝ) < (S : ℝ) :=
      (le_max_right _ _).trans_lt hlt
    have hςr_lt : ς * (Whitney.torusDist I u : ℝ) < (S : ℝ) := by
      rcases min_cases (ς * (Whitney.torusDist I u : ℝ)) ((2 ^ kc : ℕ) : ℝ) with ⟨h, _⟩ | ⟨h, _⟩
      · rwa [h] at hmin_lt
      · exfalso; rw [h] at hmin_lt; linarith
    have hmul := mul_lt_mul_of_pos_left hςr_lt hς_inv_pos
    rwa [inv_mul_cancel_left₀ hς₀.ne'] at hmul
  -- Helper: if `(torusDist I u : ℝ) ≤ ς⁻¹ * S` and `torusMaxDist y u ≤ s`, bound `y`
  have hpropag : ∀ y u : Sites d L,
      (Whitney.torusDist I u : ℝ) ≤ ς⁻¹ * (S : ℝ) →
      (torusMaxDist y u : ℝ) ≤ (s : ℝ) →
      Whitney.whitneyScale ς kc I u ≤ (S : ℝ) →
      Whitney.torusDist I y ≤ ⌊(ς⁻¹ + 2) * (S : ℝ)⌋₊ ∧
        Whitney.whitneyScale ς kc I y ≤ 2 * (S : ℝ) := by
    intro y u hu_r hyu hu_b
    have hy_r : (Whitney.torusDist I y : ℝ) ≤ (ς⁻¹ + 2) * (S : ℝ) := by
      have htri : (Whitney.torusDist I y : ℝ) ≤
          (Whitney.torusDist I u : ℝ) + (torusMaxDist y u : ℝ) := by
        exact_mod_cast Whitney.torusDist_le_add_torusMaxDist I y u
      linarith
    have hy_b : Whitney.whitneyScale ς kc I y ≤ 2 * (S : ℝ) := by
      have hlip := Whitney.abs_whitneyScale_sub_le hς₀.le kc I y u
      have h1 : Whitney.whitneyScale ς kc I y ≤
          Whitney.whitneyScale ς kc I u + ς * (torusMaxDist y u : ℝ) := by
        linarith [(abs_le.mp hlip).2]
      have h2 : ς * (torusMaxDist y u : ℝ) ≤ (S : ℝ) := by nlinarith
      linarith
    exact ⟨(Nat.le_floor_iff hM_nn).mpr hy_r, hy_b⟩
  -- Unpack `¬ isCase2`
  by_cases hxE : x ∈ Iᶜ
  · by_cases hx'E : x' ∈ Iᶜ
    · by_cases hbx : (S : ℝ) ≤ Whitney.whitneyScale ς kc I x
      · have hbx' : Whitney.whitneyScale ς kc I x' < (S : ℝ) := by
          by_contra hge
          exact hnot2 ⟨hxE, hx'E, hbx, le_of_not_gt hge⟩
        have hr' := (hdist_of_scale_lt x' hbx').le
        exact ⟨fun _ => hpropag x x' hr' hdist_xx' hbx'.le,
          fun _ => hpropag x' x' hr' (by simp [Whitney.torusMaxDist_self]) hbx'.le⟩
      · have hbx_lt : Whitney.whitneyScale ς kc I x < (S : ℝ) := lt_of_not_ge hbx
        have hr := (hdist_of_scale_lt x hbx_lt).le
        exact ⟨fun _ => hpropag x x hr (by simp [Whitney.torusMaxDist_self]) hbx_lt.le,
          fun _ => hpropag x' x hr (by rwa [Whitney.torusMaxDist_comm]) hbx_lt.le⟩
    · have hx'I : x' ∈ I := by simpa using hx'E
      have hr'0 : Whitney.torusDist I x' = 0 := Whitney.torusDist_eq_zero_of_mem hx'I
      have hbx'1 : Whitney.whitneyScale ς kc I x' = 1 :=
        Whitney.whitneyScale_eq_one_of_le (by simp [hr'0])
      exact ⟨fun _ => hpropag x x' (by rw [hr'0]; simp only [Nat.cast_zero]; positivity)
        hdist_xx' (by linarith), fun h => (hx'E h).elim⟩
  · have hxI : x ∈ I := by simpa using hxE
    have hr0 : Whitney.torusDist I x = 0 := Whitney.torusDist_eq_zero_of_mem hxI
    have hbx1 : Whitney.whitneyScale ς kc I x = 1 :=
      Whitney.whitneyScale_eq_one_of_le (by simp [hr0])
    exact ⟨fun h => (hxE h).elim,
      fun _ => hpropag x' x (by rw [hr0]; simp only [Nat.cast_zero]; positivity)
        (by rwa [Whitney.torusMaxDist_comm]) (by linarith)⟩

/-- Case-1 part of `nearShifted` on block start `S`. -/
def nearShiftedCase1 (ϑ : ℝ → ℝ) (ς : ℝ) (kc : ℕ) (ζ R : ℝ)
    (p : Pair d L) (Y : Region d L) (S : ℕ) (a : Fin d.toNat) (s : ℕ)
    (I : Region d L) : ℝ :=
  let F1 := nearSurfaceField ϑ ς kc I p
  let Z := nearExt d ζ R I Y
  (R / (s : ℝ)) ^ 2 * ∑ x : Sites d L,
    let x' := x + Pi.single a (s : ZMod L)
    if (x ∈ Z ∨ x' ∈ Z) ∧ ¬ isCase2 ς kc S I x x' then
      ∑ k : Orb d L, sq2 (kernelDelta F1 x x' k)
    else 0

/-- Case-2 part of `nearShifted` on block start `S`. -/
def nearShiftedCase2 (ϑ : ℝ → ℝ) (ς : ℝ) (kc : ℕ) (ζ R : ℝ)
    (p : Pair d L) (Y : Region d L) (S : ℕ) (a : Fin d.toNat) (s : ℕ)
    (I : Region d L) : ℝ :=
  let F1 := nearSurfaceField ϑ ς kc I p
  let Z := nearExt d ζ R I Y
  (R / (s : ℝ)) ^ 2 * ∑ x : Sites d L,
    let x' := x + Pi.single a (s : ZMod L)
    if (x ∈ Z ∨ x' ∈ Z) ∧ isCase2 ς kc S I x x' then
      ∑ k : Orb d L, sq2 (kernelDelta F1 x x' k)
    else 0

/-- Prefactor `(2 + 8 * (2 * L_ϑ^2 + 8)) * 4^d` in the Case-1 `G(y) - F(y)` bound. -/
def case1CG (d : Dim) (L_ϑ : ℝ) : ℝ :=
  (2 + 8 * (2 * L_ϑ ^ 2 + 8)) * (4 : ℝ) ^ d.toNat

/-- First prefactor `32 * 32^d` in the Case-2 `G(x + s e_a) - G(x)` bound. -/
def case2K1 (d : Dim) : ℝ :=
  32 * (32 : ℝ) ^ d.toNat

/-- Second prefactor `256 * (2 * L_ϑ^2 + 8) * 128^d` in the Case-2 `G(x + s e_a) - G(x)` bound. -/
def case2K2 (d : Dim) (L_ϑ : ℝ) : ℝ :=
  256 * (2 * L_ϑ ^ 2 + 8) * (128 : ℝ) ^ d.toNat

/-- Distance cap `min ⌊(ς⁻¹ + 2) * S⌋₊ ⌊5 * ζ * R⌋₊` for exterior endpoints in Case 1. -/
def case1DistCap (ς ζ R : ℝ) (S : ℕ) : ℕ :=
  min ⌊(ς⁻¹ + 2) * (S : ℝ)⌋₊ ⌊5 * ζ * R⌋₊

/-- `I`-free Case-1 local-ball profile bounding `∑_k ‖G_k(y) - F_k(y)‖²` when `dist(y, I) = r`. -/
def case1Profile (L_ϑ ς : ℝ) (kc S : ℕ) (p : Pair d L) (r : ℕ) (y : Sites d L) : ℝ :=
  if scaleAt ς kc r ≤ 2 * (S : ℝ) then
    (case1CG d L_ϑ / (scaleAt ς kc r) ^ d.toNat) *
      ∑ v ∈ torusBall d L (scaleAt ς kc r), ∑ k : Orb d L, sq2 (p.deltaColumn y (y + v) k)
  else 0

/-- Single-step shifted column difference `∑_k ‖F_k(x + s e_a) - F_k(x)‖²`. -/
def axisDeltaSq (p : Pair d L) (a : Fin d.toNat) (s : ℕ) (x : Sites d L) : ℝ :=
  ∑ k : Orb d L, sq2 (p.deltaColumn x (x + Pi.single a (s : ZMod L)) k)

lemma case1Profile_nonneg {L_ϑ ς : ℝ} {kc S : ℕ} (p : Pair d L) (r : ℕ) (y : Sites d L) :
    0 ≤ case1Profile L_ϑ ς kc S p r y := by
  unfold case1Profile
  split_ifs
  · have hb := scaleAt_pos ς kc r
    have hCG : 0 ≤ case1CG d L_ϑ := by unfold case1CG; positivity
    refine mul_nonneg (div_nonneg hCG (by positivity)) ?_
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _
  · exact le_rfl

lemma axisDeltaSq_nonneg (p : Pair d L) (a : Fin d.toNat) (s : ℕ) (x : Sites d L) :
    0 ≤ axisDeltaSq p a s x :=
  Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _

/-! #### Pure real-number scalar algebra helpers (keeping `AtomM` away from `Finset.sum`) -/

omit [NeZero L] in
private lemma alg_cancel_ball (CG B T C_amp Q : ℝ) (hB : B ≠ 0) :
    (CG / B) * (T * B) * (4 * C_amp * Q) = 4 * CG * T * C_amp * Q := by
  field_simp

omit [NeZero L] in
private lemma alg_case1_combine
    {RS P M C_amp Q E1 E2 E3 M_hi L_ϑ : ℝ}
    (hP : 0 ≤ P) (hCamp : 0 ≤ C_amp) (hQ : 0 ≤ Q) (hM : M ≤ M_hi)
    (h1 : RS * E1 ≤ P * (M * (4 * case1CG d L_ϑ * (3 : ℝ) ^ d.toNat * C_amp * Q)))
    (h2 : RS * E2 ≤ P * (M * (4 * C_amp * Q)))
    (h3 : RS * E3 ≤ P * (M * (4 * C_amp * Q))) :
    RS * (6 * E1 + 3 * E2 + 3 * E3) ≤
      P * (M_hi * (24 * (1 + (2 + 8 * (2 * L_ϑ ^ 2 + 8)) * (12 : ℝ) ^ d.toNat) *
        C_amp * Q)) := by
  have hCG : case1CG d L_ϑ * (3 : ℝ) ^ d.toNat =
      (2 + 8 * (2 * L_ϑ ^ 2 + 8)) * (12 : ℝ) ^ d.toNat := by
    unfold case1CG; rw [mul_assoc, ← mul_pow]; norm_num
  have hsum : RS * (6 * E1 + 3 * E2 + 3 * E3) ≤
      P * (M * (24 * (1 + case1CG d L_ϑ * (3 : ℝ) ^ d.toNat) * C_amp * Q)) := by
    linarith
  rw [hCG] at hsum
  have hK_nn : 0 ≤ 24 * (1 + (2 + 8 * (2 * L_ϑ ^ 2 + 8)) * (12 : ℝ) ^ d.toNat) * C_amp * Q := by
    positivity
  exact hsum.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM hK_nn) hP)

omit [NeZero L] in
private lemma alg_case1_const (d : Dim) (L_ϑ C_amp A q_r R ς stop_r Q : ℝ)
    (hR : R ≠ 0) (hq : q_r ≠ 0) :
    (distProbConst d * A / q_r) * ((3 * ς⁻¹ * stop_r) *
        (24 * (1 + (2 + 8 * (2 * L_ϑ ^ 2 + 8)) * (12 : ℝ) ^ d.toNat) * C_amp * Q)) =
      (case1StepConst d L_ϑ C_amp * A / (q_r / R)) * (ς⁻¹ * (stop_r / R)) * Q := by
  unfold case1StepConst
  field_simp
  ring

omit [NeZero L] in
private lemma alg_case2_pre (R s_r K B : ℝ) (hs : s_r ≠ 0) :
    (R / s_r) ^ 2 * (K * s_r ^ 2 / B) = (K / B) * R ^ 2 := by
  field_simp

omit [NeZero L] in
private lemma alg_case2_end (c K B1 B2 T C_amp Q : ℝ) (hB1 : B1 ≠ 0) (hB2 : B2 ≠ 0) :
    (K / (B1 * B2)) * ((T * B1) * (c * C_amp * B2 * Q)) = c * K * T * C_amp * Q := by
  field_simp

omit [NeZero L] in
private lemma alg_case2_const (L_ϑ C_amp A q_r R ζ M_r Q : ℝ)
    (hA : 0 ≤ A) (hCamp : 0 ≤ C_amp) (hQ : 0 ≤ Q)
    (hR : 0 < R) (hq : 0 < q_r) (hM : M_r ≤ 5 * ζ * R) :
    (distProbConst d * A / q_r) * (M_r *
      ((25 * case2K1 d * (36 : ℝ) ^ d.toNat + 50 * case2K2 d L_ϑ * (108 : ℝ) ^ d.toNat) *
        C_amp * Q)) ≤
    (case2StepConst d L_ϑ C_amp * A / (q_r / R)) * ζ * Q := by
  have h1152 : (32 : ℝ) ^ d.toNat * (36 : ℝ) ^ d.toNat = (1152 : ℝ) ^ d.toNat := by
    rw [← mul_pow]; norm_num
  have h13824 : (128 : ℝ) ^ d.toNat * (108 : ℝ) ^ d.toNat = (13824 : ℝ) ^ d.toNat := by
    rw [← mul_pow]; norm_num
  have hK_eq :
      25 * case2K1 d * (36 : ℝ) ^ d.toNat + 50 * case2K2 d L_ϑ * (108 : ℝ) ^ d.toNat =
        800 * (1152 : ℝ) ^ d.toNat + 12800 * (2 * L_ϑ ^ 2 + 8) * (13824 : ℝ) ^ d.toNat := by
    unfold case2K1 case2K2
    calc
      25 * (32 * (32 : ℝ) ^ d.toNat) * (36 : ℝ) ^ d.toNat +
          50 * (256 * (2 * L_ϑ ^ 2 + 8) * (128 : ℝ) ^ d.toNat) * (108 : ℝ) ^ d.toNat
        = 800 * ((32 : ℝ) ^ d.toNat * (36 : ℝ) ^ d.toNat) +
            12800 * (2 * L_ϑ ^ 2 + 8) * ((128 : ℝ) ^ d.toNat * (108 : ℝ) ^ d.toNat) := by ring
      _ = 800 * (1152 : ℝ) ^ d.toNat +
            12800 * (2 * L_ϑ ^ 2 + 8) * (13824 : ℝ) ^ d.toNat := by rw [h1152, h13824]
  rw [hK_eq]
  have hP_nn : 0 ≤ distProbConst d * A / q_r := by
    have := distProbConst_pos d; positivity
  have hK_nn : 0 ≤ (800 * (1152 : ℝ) ^ d.toNat +
      12800 * (2 * L_ϑ ^ 2 + 8) * (13824 : ℝ) ^ d.toNat) * C_amp * Q := by
    positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM hK_nn) hP_nn).trans (le_of_eq ?_)
  unfold case2StepConst
  have hR_ne : R ≠ 0 := hR.ne'
  have hq_ne : q_r ≠ 0 := hq.ne'
  field_simp

/-! #### Case 1: Pointwise bound, deterministic shift bounds, and expectation bound -/

/-- First Case-1 distance-filtered sum (`case1Profile`). -/
def case1Sum1 (L_ϑ ς : ℝ) (kc S : ℕ) (p : Pair d L) (Z : Region d L) (M : ℕ)
    (I : Region d L) : ℝ :=
  ∑ y ∈ Z, if 1 ≤ Whitney.torusDist I y ∧ Whitney.torusDist I y ≤ M
    then case1Profile L_ϑ ς kc S p (Whitney.torusDist I y) y else 0

/-- Second Case-1 distance-filtered sum (`axisDeltaSq`). -/
def case1Sum2 (p : Pair d L) (a : Fin d.toNat) (s : ℕ) (Z : Region d L) (M : ℕ)
    (I : Region d L) : ℝ :=
  ∑ x ∈ Z, if 1 ≤ Whitney.torusDist I x ∧ Whitney.torusDist I x ≤ M
    then axisDeltaSq p a s x else 0

/-- Reverse-shifted single-step column difference `axisDeltaSq p a s (y - s e_a)`. -/
def revAxisDeltaSq (p : Pair d L) (a : Fin d.toNat) (s : ℕ) (y : Sites d L) : ℝ :=
  axisDeltaSq p a s (y - Pi.single a (s : ZMod L))

lemma revAxisDeltaSq_nonneg (p : Pair d L) (a : Fin d.toNat) (s : ℕ) (y : Sites d L) :
    0 ≤ revAxisDeltaSq p a s y :=
  axisDeltaSq_nonneg p a s _

/-- Third Case-1 distance-filtered sum (reverse-shifted `axisDeltaSq`). -/
def case1Sum3 (p : Pair d L) (a : Fin d.toNat) (s : ℕ) (Z : Region d L) (M : ℕ)
    (I : Region d L) : ℝ :=
  ∑ x ∈ Z, if 1 ≤ Whitney.torusDist I x ∧ Whitney.torusDist I x ≤ M
    then revAxisDeltaSq p a s x else 0

/-- Pointwise decomposition of `nearShiftedCase1` for fixed `I` into three `I`-free
distance-filtered profile sums on `thicken d s Y`. -/
private lemma case1_pointwise_le {ϑ : ℝ → ℝ} {L_ϑ : ℝ} (hϑ : IsTextureCutoff ϑ L_ϑ)
    {R ς ζ : ℝ} {kc S s : ℕ} (Y : Region d L) (p : Pair d L)
    (hR : 0 < R) (hς₀ : 0 < ς) (hς₄ : ς ≤ 1 / 4) (hζ : 0 < ζ)
    (hL : 2 ^ kc ∣ L) (hS1 : 1 ≤ S) (hs2S : s < 2 * S)
    (hS_kc : (S : ℝ) ≤ ((2 ^ kc : ℕ) : ℝ)) (hs_ζR : (s : ℝ) ≤ ζ * R)
    (a : Fin d.toNat) (I : Region d L) :
    nearShiftedCase1 ϑ ς kc ζ R p Y S a s I ≤
    (R / (s : ℝ)) ^ 2 * (
      6 * case1Sum1 L_ϑ ς kc S p (thicken d (s : ℝ) Y) (case1DistCap ς ζ R S) I +
      3 * case1Sum2 p a s (thicken d (s : ℝ) Y) (case1DistCap ς ζ R S) I +
      3 * case1Sum3 p a s (thicken d (s : ℝ) Y) (case1DistCap ς ζ R S) I) := by
  have hς₁ : ς ≤ 1 := by linarith
  unfold nearShiftedCase1 case1Sum1 case1Sum2 case1Sum3 revAxisDeltaSq
  dsimp only
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  let step : Sites d L := Pi.single a (s : ZMod L)
  let gF1 (y : Sites d L) : ℝ :=
    if y ∈ thicken d (s : ℝ) Y ∧ 1 ≤ Whitney.torusDist I y ∧
        Whitney.torusDist I y ≤ case1DistCap ς ζ R S then
      case1Profile L_ϑ ς kc S p (Whitney.torusDist I y) y
    else 0
  let gD1 (x : Sites d L) : ℝ :=
    if x ∈ thicken d (s : ℝ) Y ∧ 1 ≤ Whitney.torusDist I x ∧
        Whitney.torusDist I x ≤ case1DistCap ς ζ R S then
      axisDeltaSq p a s x
    else 0
  let gD2 (x : Sites d L) : ℝ :=
    if (x + step) ∈ thicken d (s : ℝ) Y ∧ 1 ≤ Whitney.torusDist I (x + step) ∧
        Whitney.torusDist I (x + step) ≤ case1DistCap ς ζ R S then
      axisDeltaSq p a s x
    else 0
  have hterm_x : ∀ x : Sites d L,
      (if (x ∈ nearExt d ζ R I Y ∨ x + step ∈ nearExt d ζ R I Y) ∧
          ¬ isCase2 ς kc S I x (x + step) then
        ∑ k : Orb d L, sq2 (kernelDelta (nearSurfaceField ϑ ς kc I p) x (x + step) k)
      else 0) ≤
      3 * gF1 x + 3 * gF1 (x + step) + 3 * gD1 x + 3 * gD2 x := by
    intro x
    have hg1 : 0 ≤ gF1 x := by
      dsimp [gF1]; split_ifs <;> [exact case1Profile_nonneg p _ _; exact le_rfl]
    have hg2 : 0 ≤ gF1 (x + step) := by
      dsimp [gF1]; split_ifs <;> [exact case1Profile_nonneg p _ _; exact le_rfl]
    have hg3 : 0 ≤ gD1 x := by
      dsimp [gD1]; split_ifs <;> [exact axisDeltaSq_nonneg p a s _; exact le_rfl]
    have hg4 : 0 ≤ gD2 x := by
      dsimp [gD2]; split_ifs <;> [exact axisDeltaSq_nonneg p a s _; exact le_rfl]
    by_cases hcond : (x ∈ nearExt d ζ R I Y ∨ x + step ∈ nearExt d ζ R I Y) ∧
        ¬ isCase2 ς kc S I x (x + step)
    · rw [ite_eq_left_iff.mpr fun h => (h hcond).elim]
      obtain ⟨hI_ne, hxYs, hx'Ys, hx5, hx'5⟩ := active_pair_geom hζ hR hs_ζR hcond.1
      obtain ⟨hx_c1, hx'_c1⟩ := case1_endpoint_bounds hς₀ hς₄ hS1 hs2S hS_kc hcond.2
      have h3split :
          (∑ k : Orb d L, sq2 (kernelDelta (nearSurfaceField ϑ ς kc I p) x (x + step) k)) ≤
          3 * (∑ k : Orb d L,
            sq2 (col (nearSurfaceField ϑ ς kc I p) (x + step) k - col p.F (x + step) k)) +
          3 * axisDeltaSq p a s x +
          3 * (∑ k : Orb d L,
            sq2 (col p.F x k - col (nearSurfaceField ϑ ς kc I p) x k)) := by
        have hcol3 : ∀ k : Orb d L,
            sq2 (kernelDelta (nearSurfaceField ϑ ς kc I p) x (x + step) k) ≤
              3 * sq2 (col (nearSurfaceField ϑ ς kc I p) (x + step) k - col p.F (x + step) k) +
              3 * sq2 (p.deltaColumn x (x + step) k) +
              3 * sq2 (col p.F x k - col (nearSurfaceField ϑ ς kc I p) x k) := by
          intro k
          have hid : kernelDelta (nearSurfaceField ϑ ς kc I p) x (x + step) k =
              (col (nearSurfaceField ϑ ς kc I p) (x + step) k - col p.F (x + step) k) +
              p.deltaColumn x (x + step) k +
              (col p.F x k - col (nearSurfaceField ϑ ς kc I p) x k) := by
            funext j
            simp only [kernelDelta, col, Pair.deltaColumn, Pi.add_apply, Pi.sub_apply]
            ring
          rw [hid]
          exact sq2_three_sum_le _ _ _
        refine (Finset.sum_le_sum fun k _ => hcol3 k).trans (le_of_eq ?_)
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, axisDeltaSq, step]
      have hend : ∀ y : Sites d L, y ∈ thicken d (s : ℝ) Y →
          (y ∈ Iᶜ → 1 ≤ Whitney.torusDist I y ∧ Whitney.torusDist I y ≤ ⌊5 * ζ * R⌋₊) →
          (y ∈ Iᶜ → Whitney.torusDist I y ≤ ⌊(ς⁻¹ + 2) * (S : ℝ)⌋₊ ∧
            Whitney.whitneyScale ς kc I y ≤ 2 * (S : ℝ)) →
          (∑ k : Orb d L, sq2 (col (nearSurfaceField ϑ ς kc I p) y k - col p.F y k)) ≤ gF1 y := by
        intro y hyYs hy5 hyc1
        by_cases hyI : y ∈ I
        · have h0 : (∑ k : Orb d L,
              sq2 (col (nearSurfaceField ϑ ς kc I p) y k - col p.F y k)) = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [col_nearSurfaceField_of_mem hyI k, sub_self, (sq2_eq_zero_iff 0).mpr rfl]
          rw [h0]
          dsimp [gF1]; split_ifs <;> [exact case1Profile_nonneg p _ _; exact le_rfl]
        · have hyE : y ∈ Iᶜ := Finset.mem_compl.mpr hyI
          obtain ⟨hy1, hy_5⟩ := hy5 hyE
          obtain ⟨hy_S, hy_b⟩ := hyc1 hyE
          have hy_M : Whitney.torusDist I y ≤ case1DistCap ς ζ R S := le_min hy_S hy_5
          have hF1_G : ∀ k : Orb d L,
              col (nearSurfaceField ϑ ς kc I p) y k = col (textureField ϑ ς kc I p) y k :=
            col_nearSurfaceField_of_notMem hyI
          simp_rw [hF1_G]
          have htex := textureField_sub_self_le hϑ hς₀ hς₁ hL hI_ne hyE p
          rw [sum_filter_torusMaxDist_lt_eq] at htex
          have hb_eq : Whitney.whitneyScale ς kc I y = scaleAt ς kc (Whitney.torusDist I y) :=
            whitneyScale_eq_scaleAt rfl
          rw [hb_eq] at htex hy_b
          have hg_eq : gF1 y = case1Profile L_ϑ ς kc S p (Whitney.torusDist I y) y :=
            ite_eq_left_iff.mpr fun h => (h ⟨hyYs, hy1, hy_M⟩).elim
          rw [hg_eq]
          unfold case1Profile case1CG
          rw [ite_eq_left_iff.mpr fun hnot => (hnot hy_b).elim]
          exact htex
      have hx_end :
          (∑ k : Orb d L, sq2 (col p.F x k - col (nearSurfaceField ϑ ς kc I p) x k)) ≤ gF1 x := by
        have hsym : (∑ k : Orb d L, sq2 (col p.F x k - col (nearSurfaceField ϑ ς kc I p) x k)) =
            ∑ k : Orb d L, sq2 (col (nearSurfaceField ϑ ς kc I p) x k - col p.F x k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hneg : col p.F x k - col (nearSurfaceField ϑ ς kc I p) x k =
              (-1 : ℂ) • (col (nearSurfaceField ϑ ς kc I p) x k - col p.F x k) := by
            funext j; simp
          rw [hneg, sq2_smul]; simp
        rw [hsym]
        exact hend x hxYs hx5 hx_c1
      have hx'_end :
          (∑ k : Orb d L,
            sq2 (col (nearSurfaceField ϑ ς kc I p) (x + step) k - col p.F (x + step) k)) ≤
            gF1 (x + step) :=
        hend (x + step) hx'Ys hx'5 hx'_c1
      have hΨ_le : axisDeltaSq p a s x ≤ gD1 x + gD2 x := by
        rcases hcond.1 with hxZ | hx'Z
        · have hxE : x ∈ Iᶜ := (Finset.mem_inter.mp (Finset.mem_inter.mp hxZ).1).1
          have hxM : 1 ≤ Whitney.torusDist I x ∧ Whitney.torusDist I x ≤ case1DistCap ς ζ R S :=
            ⟨(hx5 hxE).1, le_min (hx_c1 hxE).1 (hx5 hxE).2⟩
          have hd1 : gD1 x = axisDeltaSq p a s x :=
            ite_eq_left_iff.mpr fun h => (h ⟨hxYs, hxM.1, hxM.2⟩).elim
          linarith
        · have hx'E : x + step ∈ Iᶜ := (Finset.mem_inter.mp (Finset.mem_inter.mp hx'Z).1).1
          have hx'M : 1 ≤ Whitney.torusDist I (x + step) ∧
              Whitney.torusDist I (x + step) ≤ case1DistCap ς ζ R S :=
            ⟨(hx'5 hx'E).1, le_min (hx'_c1 hx'E).1 (hx'5 hx'E).2⟩
          have hd2 : gD2 x = axisDeltaSq p a s x :=
            ite_eq_left_iff.mpr fun h => (h ⟨hx'Ys, hx'M.1, hx'M.2⟩).elim
          linarith
      linarith
    · simp only [hcond, ↓reduceIte]
      linarith
  have hsum_univ : (∑ x : Sites d L,
      if (x ∈ nearExt d ζ R I Y ∨ x + step ∈ nearExt d ζ R I Y) ∧
          ¬ isCase2 ς kc S I x (x + step) then
        ∑ k : Orb d L, sq2 (kernelDelta (nearSurfaceField ϑ ς kc I p) x (x + step) k)
      else 0) ≤
      3 * (∑ x : Sites d L, gF1 x) + 3 * (∑ x : Sites d L, gF1 (x + step)) +
        3 * (∑ x : Sites d L, gD1 x) + 3 * (∑ x : Sites d L, gD2 x) := by
    refine (Finset.sum_le_sum fun x _ => hterm_x x).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hre1 : (∑ x : Sites d L, gF1 (x + step)) = ∑ y : Sites d L, gF1 y :=
    Fintype.sum_equiv (Equiv.addRight step) _ _ fun _ => rfl
  have hre2 : (∑ x : Sites d L, gD2 x) =
      ∑ y : Sites d L,
        if y ∈ thicken d (s : ℝ) Y ∧ 1 ≤ Whitney.torusDist I y ∧
            Whitney.torusDist I y ≤ case1DistCap ς ζ R S then
          axisDeltaSq p a s (y - step)
        else 0 := by
    refine Fintype.sum_equiv (Equiv.addRight step) _ _ fun x => ?_
    change gD2 x =
      if x + step ∈ thicken d (s : ℝ) Y ∧ 1 ≤ Whitney.torusDist I (x + step) ∧
          Whitney.torusDist I (x + step) ≤ case1DistCap ς ζ R S then
        axisDeltaSq p a s ((x + step) - step)
      else 0
    dsimp only [gD2]
    rw [add_sub_cancel_right]
  have hrestrict : ∀ (h : Sites d L → ℝ),
      (∑ y : Sites d L,
        if y ∈ thicken d (s : ℝ) Y ∧ 1 ≤ Whitney.torusDist I y ∧
            Whitney.torusDist I y ≤ case1DistCap ς ζ R S then h y else 0) =
      ∑ y ∈ thicken d (s : ℝ) Y,
        if 1 ≤ Whitney.torusDist I y ∧
            Whitney.torusDist I y ≤ case1DistCap ς ζ R S then h y else 0 := by
    intro h
    rw [← Finset.sum_subset (Finset.subset_univ (thicken d (s : ℝ) Y))]
    · refine Finset.sum_congr rfl fun y hy => ?_
      by_cases hc : 1 ≤ Whitney.torusDist I y ∧ Whitney.torusDist I y ≤ case1DistCap ς ζ R S
      · rw [ite_eq_left_iff.mpr fun h' => (h' ⟨hy, hc.1, hc.2⟩).elim,
          ite_eq_left_iff.mpr fun h' => (h' hc).elim]
      · rw [ite_eq_right_iff.mpr fun h' => (hc ⟨h'.2.1, h'.2.2⟩).elim,
          ite_eq_right_iff.mpr fun h' => (hc h').elim]
    · intro y _ hy
      exact ite_eq_right_iff.mpr fun h' => (hy h'.1).elim
  rw [hre1, hre2] at hsum_univ
  dsimp only [gF1, gD1] at hsum_univ
  rw [hrestrict (fun y => case1Profile L_ϑ ς kc S p (Whitney.torusDist I y) y),
    hrestrict (axisDeltaSq p a s),
    hrestrict (fun y => axisDeltaSq p a s (y - step))] at hsum_univ
  linarith

/-- Single-displacement `ShiftBound` on `thicken d s Y` for `torusMaxDist 0 v ≤ 2 * (2^i * W.s)`. -/
private lemma shift_bound_two_S_le {R C_amp C_rad ς ζ : ℝ}
    {Y : Region d L} {W : Window} {p : Pair d L}
    (hShift : ShiftBound p W R C_amp C_rad)
    (hCamp : 0 ≤ C_amp) (hCrad : 0 ≤ C_rad)
    (hR : 0 < R) (hς₀ : 0 < ς) (hζ : 0 < ζ)
    (hsub : (1 + C_rad) * (W.stop : ℝ) + (1 + 5 * C_rad) * ς * ζ * R ≤ ζ * R)
    {i : ℕ} (hi : i ∈ Finset.range W.n)
    {s : ℕ} (hs : s ∈ Finset.Ico (2 ^ i * W.s) (2 ^ (i + 1) * W.s))
    {v : Sites d L} (hv : (torusMaxDist 0 v : ℝ) ≤ 2 * ((2 ^ i * W.s : ℕ) : ℝ)) :
    (R / (s : ℝ)) ^ 2 *
      (∑ y ∈ thicken d (s : ℝ) Y, ∑ k : Orb d L, sq2 (p.deltaColumn y (y + v) k)) ≤
      4 * C_amp * qBlock p W R i (thicken d (ζ * R) Y) := by
  rcases Finset.mem_Ico.mp hs with ⟨hSs, hs2S'⟩
  have hi_lt : i < W.n := Finset.mem_range.mp hi
  have hs1 : 1 ≤ s := (Nat.mul_pos (Nat.two_pow_pos i) W.first).trans_le hSs
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  have h2S_stop : 2 * (2 ^ i * W.s) ≤ W.stop := by
    unfold Window.stop
    have hpow : 2 ^ (i + 1) ≤ 2 ^ W.n := Nat.pow_le_pow_right (by norm_num) hi_lt
    calc
      2 * (2 ^ i * W.s) = 2 ^ (i + 1) * W.s := by rw [pow_succ']; ring
      _ ≤ 2 ^ W.n * W.s := Nat.mul_le_mul_right W.s hpow
  have hs_stop : (s : ℝ) ≤ (W.stop : ℝ) := by
    have h2 : 2 ^ (i + 1) * W.s = 2 * (2 ^ i * W.s) := by rw [pow_succ']; ring
    have : s ≤ W.stop := (by omega : s ≤ 2 * (2 ^ i * W.s)).trans h2S_stop
    exact_mod_cast this
  have hYstar_sub : thicken d (C_rad * (2 * ((2 ^ i * W.s : ℕ) : ℝ))) (thicken d (s : ℝ) Y) ⊆
      thicken d (ζ * R) Y := by
    refine (thicken_thicken_subset (C_rad * (2 * ((2 ^ i * W.s : ℕ) : ℝ))) (s : ℝ) Y).trans ?_
    apply thicken_mono
    have h2S_r : 2 * ((2 ^ i * W.s : ℕ) : ℝ) ≤ (W.stop : ℝ) := by exact_mod_cast h2S_stop
    have h2 : 0 ≤ (1 + 5 * C_rad) * ς * ζ * R := by positivity
    nlinarith
  have hb0 : 0 ≤ 2 * ((2 ^ i * W.s : ℕ) : ℝ) := by positivity
  have hmax_eq : max (2 * ((2 ^ i * W.s : ℕ) : ℝ)) ((2 ^ i * W.s : ℕ) : ℝ) =
      2 * ((2 ^ i * W.s : ℕ) : ℝ) :=
    max_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) (2 ^ i * W.s)])
  have hsh := hShift i hi (thicken d (s : ℝ) Y) hb0 v hv
  dsimp only at hsh
  rw [hmax_eq] at hsh
  have hmono := qBlock_mono p W R i hYstar_sub
  have hqB_nn := qBlock_nonneg p W R i (thicken d (ζ * R) Y)
  have hsh' : R ^ 2 *
      (∑ y ∈ thicken d (s : ℝ) Y, ∑ k : Orb d L, sq2 (p.deltaColumn y (y + v) k)) ≤
      C_amp * (2 * ((2 ^ i * W.s : ℕ) : ℝ)) ^ 2 * qBlock p W R i (thicken d (ζ * R) Y) :=
    hsh.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
  have hSs_real : ((2 ^ i * W.s : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hSs
  generalize (∑ y ∈ thicken d (s : ℝ) Y, ∑ k : Orb d L, sq2 (p.deltaColumn y (y + v) k)) = D at hsh' ⊢
  generalize qBlock p W R i (thicken d (ζ * R) Y) = Q at hsh' hqB_nn ⊢
  have hratio : (((2 ^ i * W.s : ℕ) : ℝ) / (s : ℝ)) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff₀ (by positivity)]
    exact (div_le_one hs_pos).mpr hSs_real
  have hdiv : (R ^ 2 * D) / (s : ℝ) ^ 2 ≤
      (4 * C_amp * ((2 ^ i * W.s : ℕ) : ℝ) ^ 2 * Q) / (s : ℝ) ^ 2 := by
    have heq : C_amp * (2 * ((2 ^ i * W.s : ℕ) : ℝ)) ^ 2 * Q =
        4 * C_amp * ((2 ^ i * W.s : ℕ) : ℝ) ^ 2 * Q := by ring
    rw [heq] at hsh'
    exact div_le_div_of_nonneg_right hsh' (sq_nonneg (s : ℝ))
  calc
    (R / (s : ℝ)) ^ 2 * D = (R ^ 2 * D) / (s : ℝ) ^ 2 := by rw [div_pow]; ring
    _ ≤ (4 * C_amp * ((2 ^ i * W.s : ℕ) : ℝ) ^ 2 * Q) / (s : ℝ) ^ 2 := hdiv
    _ = 4 * C_amp * (((2 ^ i * W.s : ℕ) : ℝ) / (s : ℝ)) ^ 2 * Q := by rw [div_pow]; ring
    _ ≤ 4 * C_amp * 1 * Q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by positivity)) hqB_nn
    _ = 4 * C_amp * Q := by ring

/-- Deterministic `ShiftBound` inequality for `case1Profile` on `thicken d s Y`. -/
private lemma case1Profile_shift_le {L_ϑ R C_amp C_rad ς ζ : ℝ} {kc : ℕ}
    {Y : Region d L} {W : Window} {p : Pair d L}
    (hShift : ShiftBound p W R C_amp C_rad)
    (hCamp : 0 ≤ C_amp) (hCrad : 0 ≤ C_rad)
    (hR : 0 < R) (hς₀ : 0 < ς) (hζ : 0 < ζ)
    (hsub : (1 + C_rad) * (W.stop : ℝ) + (1 + 5 * C_rad) * ς * ζ * R ≤ ζ * R)
    {i : ℕ} (hi : i ∈ Finset.range W.n)
    {s : ℕ} (hs : s ∈ Finset.Ico (2 ^ i * W.s) (2 ^ (i + 1) * W.s)) (r : ℕ) :
    (R / (s : ℝ)) ^ 2 *
      (∑ y ∈ thicken d (s : ℝ) Y, case1Profile L_ϑ ς kc (2 ^ i * W.s) p r y) ≤
    4 * case1CG d L_ϑ * (3 : ℝ) ^ d.toNat * C_amp * qBlock p W R i (thicken d (ζ * R) Y) := by
  have hCG : 0 ≤ case1CG d L_ϑ := by unfold case1CG; positivity
  have hqB_nn := qBlock_nonneg p W R i (thicken d (ζ * R) Y)
  by_cases hbr : scaleAt ς kc r ≤ 2 * ((2 ^ i * W.s : ℕ) : ℝ)
  · have hrew : (∑ y ∈ thicken d (s : ℝ) Y, case1Profile L_ϑ ς kc (2 ^ i * W.s) p r y) =
        (case1CG d L_ϑ / (scaleAt ς kc r) ^ d.toNat) *
          ∑ v ∈ torusBall d L (scaleAt ς kc r),
            ∑ y ∈ thicken d (s : ℝ) Y, ∑ k : Orb d L, sq2 (p.deltaColumn y (y + v) k) := by
      have hc : ∀ y ∈ thicken d (s : ℝ) Y, case1Profile L_ϑ ς kc (2 ^ i * W.s) p r y =
          (case1CG d L_ϑ / (scaleAt ς kc r) ^ d.toNat) *
            ∑ v ∈ torusBall d L (scaleAt ς kc r),
              ∑ k : Orb d L, sq2 (p.deltaColumn y (y + v) k) := by
        intro y _
        unfold case1Profile
        exact ite_eq_left_iff.mpr fun hnot => (hnot hbr).elim
      rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, Finset.sum_comm]
    rw [hrew, ← mul_assoc, mul_comm ((R / (s : ℝ)) ^ 2), mul_assoc, Finset.mul_sum]
    have hv_bound : ∀ v ∈ torusBall d L (scaleAt ς kc r),
        (R / (s : ℝ)) ^ 2 *
          (∑ y ∈ thicken d (s : ℝ) Y, ∑ k : Orb d L, sq2 (p.deltaColumn y (y + v) k)) ≤
          4 * C_amp * qBlock p W R i (thicken d (ζ * R) Y) := by
      intro v hv
      have hv_lt : (torusMaxDist 0 v : ℝ) < scaleAt ς kc r := (Finset.mem_filter.mp hv).2
      exact shift_bound_two_S_le hShift hCamp hCrad hR hς₀ hζ hsub hi hs (hv_lt.le.trans hbr)
    have hb_pos := scaleAt_pos ς kc r
    have hcard := torusBall_card_le (d := d) (L := L) (one_le_scaleAt ς kc r)
    calc
      (case1CG d L_ϑ / (scaleAt ς kc r) ^ d.toNat) *
          ∑ v ∈ torusBall d L (scaleAt ς kc r),
            (R / (s : ℝ)) ^ 2 *
              (∑ y ∈ thicken d (s : ℝ) Y, ∑ k : Orb d L, sq2 (p.deltaColumn y (y + v) k))
        ≤ (case1CG d L_ϑ / (scaleAt ς kc r) ^ d.toNat) *
            ∑ _v ∈ torusBall d L (scaleAt ς kc r),
              (4 * C_amp * qBlock p W R i (thicken d (ζ * R) Y)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hv_bound) (by positivity)
      _ = (case1CG d L_ϑ / (scaleAt ς kc r) ^ d.toNat) *
            ((torusBall d L (scaleAt ς kc r)).card : ℝ) *
            (4 * C_amp * qBlock p W R i (thicken d (ζ * R) Y)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      _ ≤ (case1CG d L_ϑ / (scaleAt ς kc r) ^ d.toNat) *
            ((3 : ℝ) ^ d.toNat * (scaleAt ς kc r) ^ d.toNat) *
            (4 * C_amp * qBlock p W R i (thicken d (ζ * R) Y)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcard (by positivity))
            (mul_nonneg (mul_nonneg (by norm_num) hCamp) hqB_nn)
      _ = 4 * case1CG d L_ϑ * (3 : ℝ) ^ d.toNat * C_amp *
            qBlock p W R i (thicken d (ζ * R) Y) :=
          alg_cancel_ball _ _ _ _ _ (pow_ne_zero _ hb_pos.ne')
  · have h0 : (∑ y ∈ thicken d (s : ℝ) Y, case1Profile L_ϑ ς kc (2 ^ i * W.s) p r y) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      unfold case1Profile
      exact ite_eq_right_iff.mpr fun h => (hbr h).elim
    rw [h0, mul_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCG) (by positivity)) hCamp)
      hqB_nn

/-- Deterministic `ShiftBound` inequality for `axisDeltaSq` and its reverse shift on `thicken d s Y`. -/
private lemma axisDeltaSq_shift_pair_le {R C_amp C_rad ς ζ : ℝ}
    {Y : Region d L} {W : Window} {p : Pair d L}
    (hShift : ShiftBound p W R C_amp C_rad)
    (hCamp : 0 ≤ C_amp) (hCrad : 0 ≤ C_rad)
    (hR : 0 < R) (hς₀ : 0 < ς) (hζ : 0 < ζ)
    (hsub : (1 + C_rad) * (W.stop : ℝ) + (1 + 5 * C_rad) * ς * ζ * R ≤ ζ * R)
    {i : ℕ} (hi : i ∈ Finset.range W.n) (a : Fin d.toNat)
    {s : ℕ} (hs : s ∈ Finset.Ico (2 ^ i * W.s) (2 ^ (i + 1) * W.s)) :
    ((R / (s : ℝ)) ^ 2 * (∑ x ∈ thicken d (s : ℝ) Y, axisDeltaSq p a s x) ≤
      4 * C_amp * qBlock p W R i (thicken d (ζ * R) Y)) ∧
    ((R / (s : ℝ)) ^ 2 * (∑ x ∈ thicken d (s : ℝ) Y, revAxisDeltaSq p a s x) ≤
      4 * C_amp * qBlock p W R i (thicken d (ζ * R) Y)) := by
  have hs2S : s ≤ 2 * (2 ^ i * W.s) := by
    have hs_hi := (Finset.mem_Ico.mp hs).2
    have h2 : 2 ^ (i + 1) * W.s = 2 * (2 ^ i * W.s) := by rw [pow_succ']; ring
    omega
  have hstep_dist : (torusMaxDist (0 : Sites d L) (Pi.single a (s : ZMod L)) : ℝ) ≤
      2 * ((2 ^ i * W.s : ℕ) : ℝ) := by
    have h1 : (torusMaxDist (0 : Sites d L) (Pi.single a (s : ZMod L)) : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast torusMaxDist_single_le (d := d) (L := L) a s
    exact h1.trans (by exact_mod_cast hs2S)
  refine ⟨shift_bound_two_S_le hShift hCamp hCrad hR hς₀ hζ hsub hi hs hstep_dist, ?_⟩
  have hsym_col : ∀ y : Sites d L,
      revAxisDeltaSq p a s y =
        ∑ k : Orb d L, sq2 (p.deltaColumn y (y + (-Pi.single a (s : ZMod L))) k) := by
    intro y
    unfold revAxisDeltaSq axisDeltaSq
    refine Finset.sum_congr rfl fun k _ => ?_
    have hneg : p.deltaColumn (y - Pi.single a (s : ZMod L))
        (y - Pi.single a (s : ZMod L) + Pi.single a (s : ZMod L)) k =
        (-1 : ℂ) • p.deltaColumn y (y + (-Pi.single a (s : ZMod L))) k := by
      funext j
      simp only [Pair.deltaColumn, sub_add_cancel, ← sub_eq_add_neg, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hneg, sq2_smul]; simp
  rw [Finset.sum_congr rfl fun y _ => hsym_col y]
  have hneg_dist : (torusMaxDist (0 : Sites d L) (-Pi.single a (s : ZMod L)) : ℝ) ≤
      2 * ((2 ^ i * W.s : ℕ) : ℝ) := by
    have hd : torusMaxDist (0 : Sites d L) (-Pi.single a (s : ZMod L)) =
        torusMaxDist (0 : Sites d L) (Pi.single a (s : ZMod L)) := by
      have h := Whitney.torusMaxDist_add_right (0 : Sites d L)
        (-Pi.single a (s : ZMod L)) (Pi.single a (s : ZMod L))
      rw [zero_add, neg_add_cancel, Whitney.torusMaxDist_comm] at h
      exact h.symm
    rwa [hd]
  exact shift_bound_two_S_le hShift hCamp hCrad hR hς₀ hζ hsub hi hs hneg_dist

-- Distance-cap bounds `4 * M₁ ≤ q` and `(M₁ : ℝ) ≤ 3 * ς⁻¹ * W.stop` for Case 1.
omit [NeZero L] in
private lemma case1DistCap_bounds {R ς ζ : ℝ} {q : ℕ} {W : Window}
    (hR : 0 < R) (hς₀ : 0 < ς) (hς₄ : ς ≤ 1 / 4) (hζ : 0 < ζ)
    (hq : 20 * ζ * R + 4 ≤ (q : ℝ))
    {i : ℕ} (hi : i ∈ Finset.range W.n) :
    4 * case1DistCap ς ζ R (2 ^ i * W.s) ≤ q ∧
      (case1DistCap ς ζ R (2 ^ i * W.s) : ℝ) ≤ 3 * ς⁻¹ * (W.stop : ℝ) := by
  have hi_lt : i < W.n := Finset.mem_range.mp hi
  have h2S_stop : 2 * (2 ^ i * W.s) ≤ W.stop := by
    unfold Window.stop
    have hpow : 2 ^ (i + 1) ≤ 2 ^ W.n := Nat.pow_le_pow_right (by norm_num) hi_lt
    calc
      2 * (2 ^ i * W.s) = 2 ^ (i + 1) * W.s := by rw [pow_succ']; ring
      _ ≤ 2 ^ W.n * W.s := Nat.mul_le_mul_right W.s hpow
  have h4M₁_q : 4 * case1DistCap ς ζ R (2 ^ i * W.s) ≤ q := by
    have h1 : case1DistCap ς ζ R (2 ^ i * W.s) ≤ ⌊5 * ζ * R⌋₊ := min_le_right _ _
    have h2 : ((4 * ⌊5 * ζ * R⌋₊ : ℕ) : ℝ) ≤ (q : ℝ) := by
      push_cast
      have hf : (⌊5 * ζ * R⌋₊ : ℝ) ≤ 5 * ζ * R := Nat.floor_le (by positivity)
      linarith
    have h2_nat : 4 * ⌊5 * ζ * R⌋₊ ≤ q := by exact_mod_cast h2
    omega
  refine ⟨h4M₁_q, ?_⟩
  have h1 : (case1DistCap ς ζ R (2 ^ i * W.s) : ℝ) ≤
      (⌊(ς⁻¹ + 2) * ((2 ^ i * W.s : ℕ) : ℝ)⌋₊ : ℝ) := by
    exact_mod_cast (min_le_left _ _ : case1DistCap ς ζ R (2 ^ i * W.s) ≤ _)
  have h2 : (⌊(ς⁻¹ + 2) * ((2 ^ i * W.s : ℕ) : ℝ)⌋₊ : ℝ) ≤
      (ς⁻¹ + 2) * ((2 ^ i * W.s : ℕ) : ℝ) :=
    Nat.floor_le (by positivity)
  have hς_ge4 : (4 : ℝ) ≤ ς⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hς₀]; linarith
  have h3 : ς⁻¹ + 2 ≤ 3 * ς⁻¹ := by linarith
  have hS_stop : ((2 ^ i * W.s : ℕ) : ℝ) ≤ (W.stop : ℝ) := by
    have : 2 ^ i * W.s ≤ W.stop := (by omega : 2 ^ i * W.s ≤ 2 * (2 ^ i * W.s)).trans h2S_stop
    exact_mod_cast this
  calc
    (case1DistCap ς ζ R (2 ^ i * W.s) : ℝ)
      ≤ (ς⁻¹ + 2) * ((2 ^ i * W.s : ℕ) : ℝ) := h1.trans h2
    _ ≤ (3 * ς⁻¹) * (W.stop : ℝ) :=
      mul_le_mul h3 hS_stop (Nat.cast_nonneg _) (by positivity)
    _ = 3 * ς⁻¹ * (W.stop : ℝ) := by ring

/-- Expectation bound for a `r`-independent nonnegative profile `ψ` over `1 ≤ torusDist I x ≤ M`. -/
private lemma mean_constProfile_le {R w A : ℝ} {q M : ℕ} {O : Region d L}
    (Z : Region d L) {π : Law (Region d L)} (hLaw : SurfaceLaw d R w A q O π)
    (h4M : 4 * M ≤ q) {RS B : ℝ} (hRS : 0 ≤ RS)
    (ψ : Sites d L → ℝ) (hψ_nn : ∀ x, 0 ≤ ψ x)
    (hψ_sum : RS * (∑ x ∈ Z, ψ x) ≤ B) :
    RS * π.mean (fun I => ∑ x ∈ Z,
      if 1 ≤ Whitney.torusDist I x ∧ Whitney.torusDist I x ≤ M then ψ x else 0) ≤
      (distProbConst d * A / q) * ((M : ℝ) * B) := by
  have hA : 0 ≤ A := surfaceLaw_A_nonneg hLaw
  have hP_nn : 0 ≤ distProbConst d * A / (q : ℝ) := by
    have := distProbConst_pos d; positivity
  have hmean := mean_weighted_torusDist_le hLaw h4M Z (fun _ => ψ) (fun _ _ x _ => hψ_nn x)
  refine (mul_le_mul_of_nonneg_left hmean hRS).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  generalize (∑ x ∈ Z, ψ x) = S at hψ_sum ⊢
  have heq : RS * ((distProbConst d * A / q) * ((M : ℝ) * S)) =
      (distProbConst d * A / q) * ((M : ℝ) * (RS * S)) := by ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hψ_sum (Nat.cast_nonneg M)) hP_nn

/-- Expectation bound for `case1Sum2` (`axisDeltaSq`). -/
private lemma mean_case1Sum2_le {R w A : ℝ} {q M : ℕ} {O : Region d L}
    (Z : Region d L) {π : Law (Region d L)} (hLaw : SurfaceLaw d R w A q O π)
    (h4M : 4 * M ≤ q) (p : Pair d L) (a : Fin d.toNat) (s : ℕ)
    {RS B : ℝ} (hRS : 0 ≤ RS)
    (hψ_sum : RS * (∑ x ∈ Z, axisDeltaSq p a s x) ≤ B) :
    RS * π.mean (case1Sum2 p a s Z M) ≤
      (distProbConst d * A / q) * ((M : ℝ) * B) :=
  mean_constProfile_le Z hLaw h4M hRS (axisDeltaSq p a s) (axisDeltaSq_nonneg p a s) hψ_sum

/-- Expectation bound for `case1Sum3` (reverse-shifted `axisDeltaSq`). -/
private lemma mean_case1Sum3_le {R w A : ℝ} {q M : ℕ} {O : Region d L}
    (Z : Region d L) {π : Law (Region d L)} (hLaw : SurfaceLaw d R w A q O π)
    (h4M : 4 * M ≤ q) (p : Pair d L) (a : Fin d.toNat) (s : ℕ)
    {RS B : ℝ} (hRS : 0 ≤ RS)
    (hψ_sum : RS * (∑ x ∈ Z, revAxisDeltaSq p a s x) ≤ B) :
    RS * π.mean (case1Sum3 p a s Z M) ≤
      (distProbConst d * A / q) * ((M : ℝ) * B) :=
  mean_constProfile_le Z hLaw h4M hRS (revAxisDeltaSq p a s) (revAxisDeltaSq_nonneg p a s) hψ_sum

/-- Expectation bound for `case1Sum1` (`case1Profile`) over `1 ≤ torusDist I y ≤ M`. -/
private lemma mean_case1Profile_le {L_ϑ R w A C_amp C_rad ς ζ : ℝ} {q kc : ℕ}
    {O : Region d L} (Y : Region d L)
    {π : Law (Region d L)} (hLaw : SurfaceLaw d R w A q O π)
    {W : Window} (p : Pair d L) (hShift : ShiftBound p W R C_amp C_rad)
    (hCamp : 0 ≤ C_amp) (hCrad : 0 ≤ C_rad)
    (hR : 0 < R) (hς₀ : 0 < ς) (hζ : 0 < ζ)
    (hsub : (1 + C_rad) * (W.stop : ℝ) + (1 + 5 * C_rad) * ς * ζ * R ≤ ζ * R)
    {i : ℕ} (hi : i ∈ Finset.range W.n)
    {s : ℕ} (hs : s ∈ Finset.Ico (2 ^ i * W.s) (2 ^ (i + 1) * W.s))
    {M : ℕ} (h4M : 4 * M ≤ q) :
    (R / (s : ℝ)) ^ 2 * π.mean (case1Sum1 L_ϑ ς kc (2 ^ i * W.s) p (thicken d (s : ℝ) Y) M) ≤
    (distProbConst d * A / q) * ((M : ℝ) *
      (4 * case1CG d L_ϑ * (3 : ℝ) ^ d.toNat * C_amp *
        qBlock p W R i (thicken d (ζ * R) Y))) := by
  unfold case1Sum1
  have hA : 0 ≤ A := surfaceLaw_A_nonneg hLaw
  have hP_nn : 0 ≤ distProbConst d * A / (q : ℝ) := by
    have := distProbConst_pos d; positivity
  have hmean := mean_weighted_torusDist_le hLaw h4M (thicken d (s : ℝ) Y)
    (case1Profile L_ϑ ς kc (2 ^ i * W.s) p) (fun r _ y _ => case1Profile_nonneg p r y)
  refine (mul_le_mul_of_nonneg_left hmean (sq_nonneg _)).trans ?_
  rw [← mul_assoc, mul_comm ((R / (s : ℝ)) ^ 2), mul_assoc, Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun r _ =>
      case1Profile_shift_le hShift hCamp hCrad hR hς₀ hζ hsub hi hs r) hP_nn).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

-- Three-term linearity of `Law.mean` without repeated subterm search over `Region d L`.
omit [NeZero L] in
private lemma mean_linear_three {ι : Type} [Fintype ι] (π : Law ι)
    (c a₁ a₂ a₃ : ℝ) (f₁ f₂ f₃ : ι → ℝ) :
    π.mean (fun i => c * (a₁ * f₁ i + a₂ * f₂ i + a₃ * f₃ i)) =
      c * (a₁ * π.mean f₁ + a₂ * π.mean f₂ + a₃ * π.mean f₃) := by
  rw [π.mean_scale, π.mean_add, π.mean_add,
    π.mean_scale a₁ f₁, π.mean_scale a₂ f₂, π.mean_scale a₃ f₃]

/-- Expectation bound for `nearShiftedCase1` at fixed `(i, a, s)`. -/
theorem mean_case1_step_le {ϑ : ℝ → ℝ} {L_ϑ : ℝ} (hϑ : IsTextureCutoff ϑ L_ϑ)
    {R w A C_amp C_rad ς ζ : ℝ} {q kc : ℕ} {O Y : Region d L}
    {π : Law (Region d L)} (hLaw : SurfaceLaw d R w A q O π)
    {W : Window} {p : Pair d L} (hShift : ShiftBound p W R C_amp C_rad)
    (hCamp : 0 ≤ C_amp) (hCrad : 0 ≤ C_rad)
    (hR : 0 < R) (hς₀ : 0 < ς) (hς₄ : ς ≤ 1 / 4) (hζ : 0 < ζ)
    (hq : 20 * ζ * R + 4 ≤ (q : ℝ)) (hL : 2 ^ kc ∣ L)
    (hac_lo : (W.stop : ℝ) / 2 ≤ ((2 ^ kc : ℕ) : ℝ))
    (hsub : (1 + C_rad) * (W.stop : ℝ) + (1 + 5 * C_rad) * ς * ζ * R ≤ ζ * R)
    {i : ℕ} (hi : i ∈ Finset.range W.n) (a : Fin d.toNat)
    {s : ℕ} (hs : s ∈ Finset.Ico (2 ^ i * W.s) (2 ^ (i + 1) * W.s)) :
    π.mean (nearShiftedCase1 ϑ ς kc ζ R p Y (2 ^ i * W.s) a s) ≤
      (case1StepConst d L_ϑ C_amp * A / ((q : ℝ) / R)) *
        (ς⁻¹ * ((W.stop : ℝ) / R)) *
        qBlock p W R i (thicken d (ζ * R) Y) := by
  have hA : 0 ≤ A := surfaceLaw_A_nonneg hLaw
  have hq_pos_real : (0 : ℝ) < (q : ℝ) := by nlinarith
  rcases Finset.mem_Ico.mp hs with ⟨_, hs2S'⟩
  have hs2S : s < 2 * (2 ^ i * W.s) := by
    have h2 : 2 ^ (i + 1) * W.s = 2 * (2 ^ i * W.s) := by rw [pow_succ']; ring
    omega
  have hi_lt : i < W.n := Finset.mem_range.mp hi
  have hS1 : 1 ≤ 2 ^ i * W.s := Nat.mul_pos (Nat.two_pow_pos i) W.first
  have h2S_stop : 2 * (2 ^ i * W.s) ≤ W.stop := by
    unfold Window.stop
    have hpow : 2 ^ (i + 1) ≤ 2 ^ W.n := Nat.pow_le_pow_right (by norm_num) hi_lt
    calc
      2 * (2 ^ i * W.s) = 2 ^ (i + 1) * W.s := by rw [pow_succ']; ring
      _ ≤ 2 ^ W.n * W.s := Nat.mul_le_mul_right W.s hpow
  have hS_kc : ((2 ^ i * W.s : ℕ) : ℝ) ≤ ((2 ^ kc : ℕ) : ℝ) := by
    have h1 : 2 * ((2 ^ i * W.s : ℕ) : ℝ) ≤ (W.stop : ℝ) := by exact_mod_cast h2S_stop
    linarith
  have hs_ζR : (s : ℝ) ≤ ζ * R := by
    have hs_stop : (s : ℝ) ≤ (W.stop : ℝ) := by
      have : s ≤ W.stop := hs2S.le.trans h2S_stop
      exact_mod_cast this
    have h1 : 0 ≤ C_rad * (W.stop : ℝ) := mul_nonneg hCrad (Nat.cast_nonneg _)
    have h2 : 0 ≤ (1 + 5 * C_rad) * ς * ζ * R := by positivity
    linarith
  obtain ⟨h4M₁_q, hM₁_real⟩ := case1DistCap_bounds hR hς₀ hς₄ hζ hq hi
  obtain ⟨hΨ₁_sum_le, hΨ₁_neg_sum_le⟩ :=
    axisDeltaSq_shift_pair_le (Y := Y) hShift hCamp hCrad hR hς₀ hζ hsub hi a hs
  have hP_nn : 0 ≤ distProbConst d * A / (q : ℝ) := by
    have := distProbConst_pos d; positivity
  have hE1 := mean_case1Profile_le (L_ϑ := L_ϑ) (kc := kc) Y
    hLaw p hShift hCamp hCrad hR hς₀ hζ hsub hi hs h4M₁_q
  have hE2 := mean_case1Sum2_le (thicken d (s : ℝ) Y) hLaw h4M₁_q p a s
    (sq_nonneg (R / (s : ℝ))) hΨ₁_sum_le
  have hE3 := mean_case1Sum3_le (thicken d (s : ℝ) Y) hLaw h4M₁_q p a s
    (sq_nonneg (R / (s : ℝ))) hΨ₁_neg_sum_le
  have hstep1 := π.mean_le fun I _ =>
    case1_pointwise_le hϑ Y p hR hς₀ hς₄ hζ hL hS1 hs2S hS_kc hs_ζR a I
  have hstep2 := mean_linear_three π ((R / (s : ℝ)) ^ 2) 6 3 3
    (case1Sum1 L_ϑ ς kc (2 ^ i * W.s) p (thicken d (s : ℝ) Y) (case1DistCap ς ζ R (2 ^ i * W.s)))
    (case1Sum2 p a s (thicken d (s : ℝ) Y) (case1DistCap ς ζ R (2 ^ i * W.s)))
    (case1Sum3 p a s (thicken d (s : ℝ) Y) (case1DistCap ς ζ R (2 ^ i * W.s)))
  have hstep3 := alg_case1_combine hP_nn hCamp (qBlock_nonneg p W R i (thicken d (ζ * R) Y))
    hM₁_real hE1 hE2 hE3
  have hstep4 := alg_case1_const d L_ϑ C_amp A (q : ℝ) R ς (W.stop : ℝ)
    (qBlock p W R i (thicken d (ζ * R) Y)) hR.ne' hq_pos_real.ne'
  exact ((hstep1.trans (le_of_eq hstep2)).trans hstep3).trans (le_of_eq hstep4)

/-! #### Case 2: Pointwise bound, deterministic shift bounds, and expectation bound -/

/-- `I`-free Case-2 local-ball profile bounding `∑_k ‖G_k(x + s e_a) - G_k(x)‖²`
when `dist(x, I) = r` and both endpoints have Whitney scale at least `S`. -/
def case2Profile (L_ϑ ς : ℝ) (kc S s : ℕ) (p : Pair d L) (r : ℕ) (x : Sites d L) : ℝ :=
  let b := scaleAt ς kc r
  if (S : ℝ) ≤ b then
    (case2K1 d * (s : ℝ) ^ 2 / b ^ (2 * d.toNat + 2)) *
      (∑ v₁ ∈ torusBall d L b, ∑ v₂ ∈ torusBall d L (4 * b),
        ∑ k : Orb d L, sq2 (p.deltaColumn (x + v₁) (x + v₂) k)) +
    (case2K2 d L_ϑ * (s : ℝ) ^ 2 / b ^ (3 * d.toNat + 2)) *
      (∑ v₀ ∈ torusBall d L b, ∑ v₁ ∈ torusBall d L b, ∑ v₂ ∈ torusBall d L (4 * b),
        ((∑ k : Orb d L, sq2 (p.deltaColumn (x + v₀) (x + v₁) k)) +
          (∑ k : Orb d L, sq2 (p.deltaColumn (x + v₀) (x + v₂) k))))
  else 0

lemma case2Profile_nonneg {L_ϑ ς : ℝ} {kc S s : ℕ} (p : Pair d L) (r : ℕ) (x : Sites d L) :
    0 ≤ case2Profile L_ϑ ς kc S s p r x := by
  unfold case2Profile
  dsimp only
  split_ifs
  · have hb := scaleAt_pos ς kc r
    have hK₁ : 0 ≤ case2K1 d := by unfold case2K1; positivity
    have hK₂ : 0 ≤ case2K2 d L_ϑ := by unfold case2K2; positivity
    refine add_nonneg
      (mul_nonneg (div_nonneg (mul_nonneg hK₁ (sq_nonneg _)) (by positivity))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _))
      (mul_nonneg (div_nonneg (mul_nonneg hK₂ (sq_nonneg _)) (by positivity))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => add_nonneg
            (Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _)
            (Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _)))
  · exact le_rfl

/-- Pointwise bound for `nearShiftedCase2` for fixed `I` in terms of `case2Profile`
on `thicken d s Y`. -/
private lemma case2_pointwise_le {ϑ : ℝ → ℝ} {L_ϑ : ℝ} (hϑ : IsTextureCutoff ϑ L_ϑ)
    {R ς ζ : ℝ} {kc S s : ℕ} {Y : Region d L} {p : Pair d L}
    (hR : 0 < R) (hς₀ : 0 < ς) (hς₄ : ς ≤ 1 / 4) (hζ : 0 < ζ)
    (hL : 2 ^ kc ∣ L) (hs2S : s < 2 * S) (hs_ζR : (s : ℝ) ≤ ζ * R)
    (a : Fin d.toNat) (I : Region d L) :
    nearShiftedCase2 ϑ ς kc ζ R p Y S a s I ≤
    (R / (s : ℝ)) ^ 2 * ∑ x ∈ thicken d (s : ℝ) Y,
      if 1 ≤ Whitney.torusDist I x ∧ Whitney.torusDist I x ≤ ⌊5 * ζ * R⌋₊ then
        case2Profile L_ϑ ς kc S s p (Whitney.torusDist I x) x
      else 0 := by
  unfold nearShiftedCase2
  dsimp only
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hrestrict :
      (∑ x : Sites d L,
        if x ∈ thicken d (s : ℝ) Y ∧ 1 ≤ Whitney.torusDist I x ∧
            Whitney.torusDist I x ≤ ⌊5 * ζ * R⌋₊ then
          case2Profile L_ϑ ς kc S s p (Whitney.torusDist I x) x else 0) =
      ∑ x ∈ thicken d (s : ℝ) Y,
        if 1 ≤ Whitney.torusDist I x ∧ Whitney.torusDist I x ≤ ⌊5 * ζ * R⌋₊ then
          case2Profile L_ϑ ς kc S s p (Whitney.torusDist I x) x else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ (thicken d (s : ℝ) Y))]
    · refine Finset.sum_congr rfl fun x hx => ?_
      by_cases hc : 1 ≤ Whitney.torusDist I x ∧ Whitney.torusDist I x ≤ ⌊5 * ζ * R⌋₊
      · rw [ite_eq_left_iff.mpr fun h' => (h' ⟨hx, hc.1, hc.2⟩).elim,
          ite_eq_left_iff.mpr fun h' => (h' hc).elim]
      · rw [ite_eq_right_iff.mpr fun h' => (hc ⟨h'.2.1, h'.2.2⟩).elim,
          ite_eq_right_iff.mpr fun h' => (hc h').elim]
    · intro x _ hx
      exact ite_eq_right_iff.mpr fun h' => (hx h'.1).elim
  rw [← hrestrict]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hcond : (x ∈ nearExt d ζ R I Y ∨
        x + Pi.single a (s : ZMod L) ∈ nearExt d ζ R I Y) ∧
      isCase2 ς kc S I x (x + Pi.single a (s : ZMod L))
  · rw [ite_eq_left_iff.mpr fun h => (h hcond).elim]
    obtain ⟨hI_ne, hxYs, _, hx5, _⟩ := active_pair_geom hζ hR hs_ζR hcond.1
    rcases hcond.2 with ⟨hxE, hx'E, hbxS, _⟩
    obtain ⟨hx1, hxM₂⟩ := hx5 hxE
    have hs_lt_2bx : (s : ℝ) < 2 * Whitney.whitneyScale ς kc I x := by
      have hs_lt : (s : ℝ) < 2 * (S : ℝ) := by exact_mod_cast hs2S
      linarith
    have hF1_eq :
        (∑ k : Orb d L,
          sq2 (kernelDelta (nearSurfaceField ϑ ς kc I p) x (x + Pi.single a (s : ZMod L)) k)) =
        ∑ k : Orb d L,
          sq2 (col (textureField ϑ ς kc I p) (x + Pi.single a (s : ZMod L)) k -
            col (textureField ϑ ς kc I p) x k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      have hx_not : x ∉ I := Finset.mem_compl.mp hxE
      have hx'_not : x + Pi.single a (s : ZMod L) ∉ I := Finset.mem_compl.mp hx'E
      have h1 := col_nearSurfaceField_of_notMem (ϑ := ϑ) (ς := ς) (kc := kc) (p := p) hx_not k
      have h2 := col_nearSurfaceField_of_notMem (ϑ := ϑ) (ς := ς) (kc := kc) (p := p) hx'_not k
      funext j
      change nearSurfaceField ϑ ς kc I p (x + Pi.single a (s : ZMod L), j) k -
          nearSurfaceField ϑ ς kc I p (x, j) k = _
      have h1j := congrFun h1 j
      have h2j := congrFun h2 j
      dsimp [col] at h1j h2j ⊢
      rw [h1j, h2j]
    rw [hF1_eq]
    have htex := textureField_axis_sub_le hϑ hς₀ hς₄ hL hI_ne hxE a hx'E hs_lt_2bx p
    have hb_eq : Whitney.whitneyScale ς kc I x = scaleAt ς kc (Whitney.torusDist I x) :=
      whitneyScale_eq_scaleAt rfl
    have hSb : (S : ℝ) ≤ scaleAt ς kc (Whitney.torusDist I x) := hb_eq ▸ hbxS
    have hrhs_eq :
        (if x ∈ thicken d (s : ℝ) Y ∧ 1 ≤ Whitney.torusDist I x ∧
            Whitney.torusDist I x ≤ ⌊5 * ζ * R⌋₊ then
          case2Profile L_ϑ ς kc S s p (Whitney.torusDist I x) x else 0) =
        case2Profile L_ϑ ς kc S s p (Whitney.torusDist I x) x :=
      ite_eq_left_iff.mpr fun h => (h ⟨hxYs, hx1, hxM₂⟩).elim
    rw [hrhs_eq]
    unfold case2Profile case2K1 case2K2
    dsimp only
    rw [ite_eq_left_iff.mpr fun hnot => (hnot hSb).elim]
    dsimp only at htex
    rw [hb_eq] at htex
    have hre_A : (∑ z ∈ Finset.univ.filter
          (fun z : Sites d L => (torusMaxDist x z : ℝ) < scaleAt ς kc (Whitney.torusDist I x)),
        ∑ z' ∈ Finset.univ.filter
          (fun z' : Sites d L =>
            (torusMaxDist x z' : ℝ) < 4 * scaleAt ς kc (Whitney.torusDist I x)),
        ∑ k : Orb d L, sq2 (p.deltaColumn z z' k)) =
        ∑ v₁ ∈ torusBall d L (scaleAt ς kc (Whitney.torusDist I x)),
          ∑ v₂ ∈ torusBall d L (4 * scaleAt ς kc (Whitney.torusDist I x)),
            ∑ k : Orb d L, sq2 (p.deltaColumn (x + v₁) (x + v₂) k) := by
      rw [sum_filter_torusMaxDist_lt_eq]
      refine Finset.sum_congr rfl fun v₁ _ => ?_
      rw [sum_filter_torusMaxDist_lt_eq]
    have hre_B : (∑ y ∈ Finset.univ.filter
          (fun z : Sites d L => (torusMaxDist x z : ℝ) < scaleAt ς kc (Whitney.torusDist I x)),
        ∑ z ∈ Finset.univ.filter
          (fun z : Sites d L => (torusMaxDist x z : ℝ) < scaleAt ς kc (Whitney.torusDist I x)),
        ∑ z' ∈ Finset.univ.filter
          (fun z' : Sites d L =>
            (torusMaxDist x z' : ℝ) < 4 * scaleAt ς kc (Whitney.torusDist I x)),
        ((∑ k : Orb d L, sq2 (p.deltaColumn y z k)) +
          (∑ k : Orb d L, sq2 (p.deltaColumn y z' k)))) =
        ∑ v₀ ∈ torusBall d L (scaleAt ς kc (Whitney.torusDist I x)),
          ∑ v₁ ∈ torusBall d L (scaleAt ς kc (Whitney.torusDist I x)),
            ∑ v₂ ∈ torusBall d L (4 * scaleAt ς kc (Whitney.torusDist I x)),
              ((∑ k : Orb d L, sq2 (p.deltaColumn (x + v₀) (x + v₁) k)) +
                (∑ k : Orb d L, sq2 (p.deltaColumn (x + v₀) (x + v₂) k))) := by
      rw [sum_filter_torusMaxDist_lt_eq]
      refine Finset.sum_congr rfl fun v₀ _ => ?_
      rw [sum_filter_torusMaxDist_lt_eq]
      refine Finset.sum_congr rfl fun v₁ _ => ?_
      rw [sum_filter_torusMaxDist_lt_eq]
    rw [hre_A, hre_B] at htex
    exact htex
  · rw [ite_eq_right_iff.mpr fun h => (hcond h).elim]
    split_ifs
    · exact case2Profile_nonneg p _ _
    · exact le_rfl

/-- Two-displacement shift bound on `thicken d s Y` for `v_a ∈ torusBall d L b` and
`torusMaxDist 0 v_b ≤ 4 b` when `2^i * W.s ≤ b ≤ ς * ζ * R` and `s ≤ W.stop`. -/
private lemma case2_pair_shift_le {R C_amp C_rad ς ζ b : ℝ}
    {i s : ℕ} {Y : Region d L} {W : Window} {p : Pair d L}
    (hShift : ShiftBound p W R C_amp C_rad)
    (hCamp : 0 ≤ C_amp) (hCrad : 0 ≤ C_rad)
    (hb_pos : 0 < b) (hSb : ((2 ^ i * W.s : ℕ) : ℝ) ≤ b) (hb_hi : b ≤ ς * ζ * R)
    (hs_stop : (s : ℝ) ≤ (W.stop : ℝ))
    (hsub : (1 + C_rad) * (W.stop : ℝ) + (1 + 5 * C_rad) * ς * ζ * R ≤ ζ * R)
    (hi : i ∈ Finset.range W.n)
    {v_a : Sites d L} (hv_a : v_a ∈ torusBall d L b)
    {v_b : Sites d L} (hv_b : (torusMaxDist 0 v_b : ℝ) ≤ 4 * b) :
    R ^ 2 * (∑ x ∈ thicken d (s : ℝ) Y, ∑ k : Orb d L, sq2 (p.deltaColumn (x + v_a) (x + v_b) k)) ≤
      25 * C_amp * b ^ 2 * qBlock p W R i (thicken d (ζ * R) Y) := by
  have hrw : ∀ x : Sites d L,
      p.deltaColumn (x + v_a) (x + v_b) =
        p.deltaColumn (x + v_a) ((x + v_a) + (v_b - v_a)) := by
    intro x; congr 1; abel
  simp_rw [hrw]
  have hv_a_le : (torusMaxDist 0 v_a : ℝ) ≤ b := ((Finset.mem_filter.mp hv_a).2).le
  have hstep1 :
      (∑ x ∈ thicken d (s : ℝ) Y,
        ∑ k : Orb d L, sq2 (p.deltaColumn (x + v_a) ((x + v_a) + (v_b - v_a)) k)) ≤
      ∑ u ∈ thicken d ((s : ℝ) + b) Y,
        ∑ k : Orb d L, sq2 (p.deltaColumn u (u + (v_b - v_a)) k) := by
    refine (sum_shift_le_thicken (thicken d (s : ℝ) Y) hv_a_le
      (fun u => ∑ k : Orb d L, sq2 (p.deltaColumn u (u + (v_b - v_a)) k))
      (fun _ => Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _)).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _)
    refine (thicken_thicken_subset b (s : ℝ) Y).trans ?_
    rw [add_comm b (s : ℝ)]
  have hw_dist : (torusMaxDist 0 (v_b - v_a) : ℝ) ≤ 5 * b := by
    have hd_eq : torusMaxDist 0 (v_b - v_a) = torusMaxDist v_a v_b := by
      have h := Whitney.torusMaxDist_sub_right v_a v_b v_a
      simpa only [sub_self] using h
    have htri : (torusMaxDist v_a v_b : ℝ) ≤
        (torusMaxDist v_a 0 : ℝ) + (torusMaxDist 0 v_b : ℝ) := by
      exact_mod_cast Whitney.torusMaxDist_triangle v_a 0 v_b
    rw [Whitney.torusMaxDist_comm v_a 0] at htri
    rw [hd_eq]
    linarith
  have hmax_5b : max (5 * b) ((2 ^ i * W.s : ℕ) : ℝ) = 5 * b :=
    max_eq_left (by linarith)
  have hsh := hShift i hi (thicken d ((s : ℝ) + b) Y) (by positivity : 0 ≤ 5 * b)
    (v_b - v_a) hw_dist
  dsimp only at hsh
  rw [hmax_5b] at hsh
  have hZb_Ystar : thicken d (C_rad * (5 * b)) (thicken d ((s : ℝ) + b) Y) ⊆
      thicken d (ζ * R) Y := by
    refine (thicken_thicken_subset (C_rad * (5 * b)) ((s : ℝ) + b) Y).trans ?_
    apply thicken_mono
    have hc0 : 0 ≤ C_rad * (W.stop : ℝ) := mul_nonneg hCrad (Nat.cast_nonneg _)
    nlinarith
  have hmono := qBlock_mono p W R i hZb_Ystar
  calc
    R ^ 2 * (∑ x ∈ thicken d (s : ℝ) Y, ∑ k : Orb d L,
        sq2 (p.deltaColumn (x + v_a) ((x + v_a) + (v_b - v_a)) k))
      ≤ R ^ 2 * (∑ u ∈ thicken d ((s : ℝ) + b) Y,
          ∑ k : Orb d L, sq2 (p.deltaColumn u (u + (v_b - v_a)) k)) :=
        mul_le_mul_of_nonneg_left hstep1 (sq_nonneg R)
    _ ≤ C_amp * (5 * b) ^ 2 *
          qBlock p W R i (thicken d (C_rad * (5 * b)) (thicken d ((s : ℝ) + b) Y)) := hsh
    _ ≤ C_amp * (5 * b) ^ 2 * qBlock p W R i (thicken d (ζ * R) Y) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = 25 * C_amp * b ^ 2 * qBlock p W R i (thicken d (ζ * R) Y) := by
        generalize qBlock p W R i (thicken d (ζ * R) Y) = Q; ring

/-- First (`case2K1`) double-ball `ShiftBound` inequality at arbitrary scale `b ≥ 1`. -/
private lemma case2_partA_shift_le {R C_amp C_rad ς ζ b : ℝ}
    {i s : ℕ} {Y : Region d L} {W : Window} {p : Pair d L}
    (hShift : ShiftBound p W R C_amp C_rad)
    (hCamp : 0 ≤ C_amp) (hCrad : 0 ≤ C_rad)
    (hb1 : 1 ≤ b) (hSb : ((2 ^ i * W.s : ℕ) : ℝ) ≤ b) (hb_hi : b ≤ ς * ζ * R)
    (hs_pos : (0 : ℝ) < (s : ℝ)) (hs_stop : (s : ℝ) ≤ (W.stop : ℝ))
    (hsub : (1 + C_rad) * (W.stop : ℝ) + (1 + 5 * C_rad) * ς * ζ * R ≤ ζ * R)
    (hi : i ∈ Finset.range W.n) :
    (R / (s : ℝ)) ^ 2 * ((case2K1 d * (s : ℝ) ^ 2 / b ^ (2 * d.toNat + 2)) *
      ∑ x ∈ thicken d (s : ℝ) Y, ∑ v₁ ∈ torusBall d L b, ∑ v₂ ∈ torusBall d L (4 * b),
        ∑ k : Orb d L, sq2 (p.deltaColumn (x + v₁) (x + v₂) k)) ≤
    25 * case2K1 d * (36 : ℝ) ^ d.toNat * C_amp * qBlock p W R i (thicken d (ζ * R) Y) := by
  have hb_pos : 0 < b := zero_lt_one.trans_le hb1
  have hK₁ : 0 ≤ case2K1 d := by unfold case2K1; positivity
  have hqB_nn := qBlock_nonneg p W R i (thicken d (ζ * R) Y)
  have hcard_b : ((torusBall d L b).card : ℝ) ≤ (3 : ℝ) ^ d.toNat * b ^ d.toNat :=
    torusBall_card_le hb1
  have hcard_4b : ((torusBall d L (4 * b)).card : ℝ) ≤ (12 : ℝ) ^ d.toNat * b ^ d.toNat := by
    refine (torusBall_card_le (by linarith : 1 ≤ 4 * b)).trans (le_of_eq ?_)
    rw [mul_pow, ← mul_assoc, ← mul_pow]; norm_num
  have hswapA :
      (∑ x ∈ thicken d (s : ℝ) Y, ∑ v₁ ∈ torusBall d L b, ∑ v₂ ∈ torusBall d L (4 * b),
        ∑ k : Orb d L, sq2 (p.deltaColumn (x + v₁) (x + v₂) k)) =
      ∑ v₁ ∈ torusBall d L b, ∑ v₂ ∈ torusBall d L (4 * b),
        ∑ x ∈ thicken d (s : ℝ) Y, ∑ k : Orb d L, sq2 (p.deltaColumn (x + v₁) (x + v₂) k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_comm
  have hpushA : R ^ 2 *
      (∑ v₁ ∈ torusBall d L b, ∑ v₂ ∈ torusBall d L (4 * b),
        ∑ x ∈ thicken d (s : ℝ) Y, ∑ k : Orb d L, sq2 (p.deltaColumn (x + v₁) (x + v₂) k)) =
      ∑ v₁ ∈ torusBall d L b, ∑ v₂ ∈ torusBall d L (4 * b),
        R ^ 2 * ∑ x ∈ thicken d (s : ℝ) Y,
          ∑ k : Orb d L, sq2 (p.deltaColumn (x + v₁) (x + v₂) k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  rw [hswapA, ← mul_assoc, alg_case2_pre R (s : ℝ) (case2K1 d) (b ^ (2 * d.toNat + 2)) hs_pos.ne',
    mul_assoc, hpushA]
  have hsumA :
      (∑ v₁ ∈ torusBall d L b, ∑ v₂ ∈ torusBall d L (4 * b),
        R ^ 2 * ∑ x ∈ thicken d (s : ℝ) Y,
          ∑ k : Orb d L, sq2 (p.deltaColumn (x + v₁) (x + v₂) k)) ≤
      (((torusBall d L b).card : ℝ) * ((torusBall d L (4 * b)).card : ℝ)) *
        (25 * C_amp * b ^ 2 * qBlock p W R i (thicken d (ζ * R) Y)) := by
    calc
      (∑ v₁ ∈ torusBall d L b, ∑ v₂ ∈ torusBall d L (4 * b),
          R ^ 2 * ∑ x ∈ thicken d (s : ℝ) Y,
            ∑ k : Orb d L, sq2 (p.deltaColumn (x + v₁) (x + v₂) k))
        ≤ ∑ _v₁ ∈ torusBall d L b, ∑ _v₂ ∈ torusBall d L (4 * b),
            (25 * C_amp * b ^ 2 * qBlock p W R i (thicken d (ζ * R) Y)) :=
          Finset.sum_le_sum fun v₁ hv₁ => Finset.sum_le_sum fun v₂ hv₂ =>
            case2_pair_shift_le hShift hCamp hCrad hb_pos hSb hb_hi hs_stop hsub hi
              hv₁ ((Finset.mem_filter.mp hv₂).2).le
      _ = (((torusBall d L b).card : ℝ) * ((torusBall d L (4 * b)).card : ℝ)) *
            (25 * C_amp * b ^ 2 * qBlock p W R i (thicken d (ζ * R) Y)) := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hcardsA :
      ((torusBall d L b).card : ℝ) * ((torusBall d L (4 * b)).card : ℝ) ≤
        (36 : ℝ) ^ d.toNat * b ^ (2 * d.toNat) := by
    calc
      ((torusBall d L b).card : ℝ) * ((torusBall d L (4 * b)).card : ℝ)
        ≤ ((3 : ℝ) ^ d.toNat * b ^ d.toNat) * ((12 : ℝ) ^ d.toNat * b ^ d.toNat) :=
          mul_le_mul hcard_b hcard_4b (Nat.cast_nonneg _) (by positivity)
      _ = ((3 : ℝ) ^ d.toNat * (12 : ℝ) ^ d.toNat) * (b ^ d.toNat * b ^ d.toNat) := by ring
      _ = (36 : ℝ) ^ d.toNat * b ^ (2 * d.toNat) := by
          rw [← mul_pow, ← pow_add, two_mul]; norm_num
  calc
    (case2K1 d / b ^ (2 * d.toNat + 2)) *
        (∑ v₁ ∈ torusBall d L b, ∑ v₂ ∈ torusBall d L (4 * b),
          R ^ 2 * ∑ x ∈ thicken d (s : ℝ) Y,
            ∑ k : Orb d L, sq2 (p.deltaColumn (x + v₁) (x + v₂) k))
      ≤ (case2K1 d / b ^ (2 * d.toNat + 2)) *
          ((((torusBall d L b).card : ℝ) * ((torusBall d L (4 * b)).card : ℝ)) *
            (25 * C_amp * b ^ 2 * qBlock p W R i (thicken d (ζ * R) Y))) :=
        mul_le_mul_of_nonneg_left hsumA (by positivity)
    _ ≤ (case2K1 d / b ^ (2 * d.toNat + 2)) *
          (((36 : ℝ) ^ d.toNat * b ^ (2 * d.toNat)) *
            (25 * C_amp * b ^ 2 * qBlock p W R i (thicken d (ζ * R) Y))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcardsA
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCamp) (sq_nonneg b)) hqB_nn))
          (by positivity)
    _ = 25 * case2K1 d * (36 : ℝ) ^ d.toNat * C_amp *
          qBlock p W R i (thicken d (ζ * R) Y) := by
        rw [pow_add b (2 * d.toNat) 2]
        exact alg_case2_end 25 (case2K1 d) (b ^ (2 * d.toNat)) (b ^ 2) ((36 : ℝ) ^ d.toNat)
          C_amp (qBlock p W R i (thicken d (ζ * R) Y))
          (pow_ne_zero _ hb_pos.ne') (pow_ne_zero _ hb_pos.ne')

/-- Second (`case2K2`) triple-ball `ShiftBound` inequality at arbitrary scale `b ≥ 1`. -/
private lemma case2_partB_shift_le {L_ϑ R C_amp C_rad ς ζ b : ℝ}
    {i s : ℕ} {Y : Region d L} {W : Window} {p : Pair d L}
    (hShift : ShiftBound p W R C_amp C_rad)
    (hCamp : 0 ≤ C_amp) (hCrad : 0 ≤ C_rad)
    (hb1 : 1 ≤ b) (hSb : ((2 ^ i * W.s : ℕ) : ℝ) ≤ b) (hb_hi : b ≤ ς * ζ * R)
    (hs_pos : (0 : ℝ) < (s : ℝ)) (hs_stop : (s : ℝ) ≤ (W.stop : ℝ))
    (hsub : (1 + C_rad) * (W.stop : ℝ) + (1 + 5 * C_rad) * ς * ζ * R ≤ ζ * R)
    (hi : i ∈ Finset.range W.n) :
    (R / (s : ℝ)) ^ 2 * ((case2K2 d L_ϑ * (s : ℝ) ^ 2 / b ^ (3 * d.toNat + 2)) *
      ∑ x ∈ thicken d (s : ℝ) Y, ∑ v₀ ∈ torusBall d L b, ∑ v₁ ∈ torusBall d L b,
        ∑ v₂ ∈ torusBall d L (4 * b),
          ((∑ k : Orb d L, sq2 (p.deltaColumn (x + v₀) (x + v₁) k)) +
            (∑ k : Orb d L, sq2 (p.deltaColumn (x + v₀) (x + v₂) k)))) ≤
    50 * case2K2 d L_ϑ * (108 : ℝ) ^ d.toNat * C_amp *
      qBlock p W R i (thicken d (ζ * R) Y) := by
  have hb_pos : 0 < b := zero_lt_one.trans_le hb1
  have hK₂ : 0 ≤ case2K2 d L_ϑ := by unfold case2K2; positivity
  have hqB_nn := qBlock_nonneg p W R i (thicken d (ζ * R) Y)
  have hcard_b : ((torusBall d L b).card : ℝ) ≤ (3 : ℝ) ^ d.toNat * b ^ d.toNat :=
    torusBall_card_le hb1
  have hcard_4b : ((torusBall d L (4 * b)).card : ℝ) ≤ (12 : ℝ) ^ d.toNat * b ^ d.toNat := by
    refine (torusBall_card_le (by linarith : 1 ≤ 4 * b)).trans (le_of_eq ?_)
    rw [mul_pow, ← mul_assoc, ← mul_pow]; norm_num
  have hswapB :
      (∑ x ∈ thicken d (s : ℝ) Y, ∑ v₀ ∈ torusBall d L b, ∑ v₁ ∈ torusBall d L b,
        ∑ v₂ ∈ torusBall d L (4 * b),
          ((∑ k : Orb d L, sq2 (p.deltaColumn (x + v₀) (x + v₁) k)) +
            (∑ k : Orb d L, sq2 (p.deltaColumn (x + v₀) (x + v₂) k)))) =
      ∑ v₀ ∈ torusBall d L b, ∑ v₁ ∈ torusBall d L b, ∑ v₂ ∈ torusBall d L (4 * b),
        ∑ x ∈ thicken d (s : ℝ) Y,
          ((∑ k : Orb d L, sq2 (p.deltaColumn (x + v₀) (x + v₁) k)) +
            (∑ k : Orb d L, sq2 (p.deltaColumn (x + v₀) (x + v₂) k))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₀ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_comm
  have hpushB : R ^ 2 *
      (∑ v₀ ∈ torusBall d L b, ∑ v₁ ∈ torusBall d L b, ∑ v₂ ∈ torusBall d L (4 * b),
        ∑ x ∈ thicken d (s : ℝ) Y,
          ((∑ k : Orb d L, sq2 (p.deltaColumn (x + v₀) (x + v₁) k)) +
            (∑ k : Orb d L, sq2 (p.deltaColumn (x + v₀) (x + v₂) k)))) =
      ∑ v₀ ∈ torusBall d L b, ∑ v₁ ∈ torusBall d L b, ∑ v₂ ∈ torusBall d L (4 * b),
        R ^ 2 * ∑ x ∈ thicken d (s : ℝ) Y,
          ((∑ k : Orb d L, sq2 (p.deltaColumn (x + v₀) (x + v₁) k)) +
            (∑ k : Orb d L, sq2 (p.deltaColumn (x + v₀) (x + v₂) k))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  rw [hswapB, ← mul_assoc,
    alg_case2_pre R (s : ℝ) (case2K2 d L_ϑ) (b ^ (3 * d.toNat + 2)) hs_pos.ne',
    mul_assoc, hpushB]
  have hsumB :
      (∑ v₀ ∈ torusBall d L b, ∑ v₁ ∈ torusBall d L b, ∑ v₂ ∈ torusBall d L (4 * b),
        R ^ 2 * ∑ x ∈ thicken d (s : ℝ) Y,
          ((∑ k : Orb d L, sq2 (p.deltaColumn (x + v₀) (x + v₁) k)) +
            (∑ k : Orb d L, sq2 (p.deltaColumn (x + v₀) (x + v₂) k)))) ≤
      (((torusBall d L b).card : ℝ) * ((torusBall d L b).card : ℝ) *
        ((torusBall d L (4 * b)).card : ℝ)) *
        (50 * C_amp * b ^ 2 * qBlock p W R i (thicken d (ζ * R) Y)) := by
    calc
      (∑ v₀ ∈ torusBall d L b, ∑ v₁ ∈ torusBall d L b, ∑ v₂ ∈ torusBall d L (4 * b),
          R ^ 2 * ∑ x ∈ thicken d (s : ℝ) Y,
            ((∑ k : Orb d L, sq2 (p.deltaColumn (x + v₀) (x + v₁) k)) +
              (∑ k : Orb d L, sq2 (p.deltaColumn (x + v₀) (x + v₂) k))))
        ≤ ∑ _v₀ ∈ torusBall d L b, ∑ _v₁ ∈ torusBall d L b, ∑ _v₂ ∈ torusBall d L (4 * b),
            (50 * C_amp * b ^ 2 * qBlock p W R i (thicken d (ζ * R) Y)) := by
          refine Finset.sum_le_sum fun v₀ hv₀ => Finset.sum_le_sum fun v₁ hv₁ =>
            Finset.sum_le_sum fun v₂ hv₂ => ?_
          rw [Finset.sum_add_distrib, mul_add]
          have hv₁_4b : (torusMaxDist 0 v₁ : ℝ) ≤ 4 * b := by
            have h1 := ((Finset.mem_filter.mp hv₁).2).le
            linarith
          have h1 := case2_pair_shift_le (Y := Y) hShift hCamp hCrad hb_pos hSb hb_hi hs_stop hsub hi
            hv₀ hv₁_4b
          have h2 := case2_pair_shift_le (Y := Y) hShift hCamp hCrad hb_pos hSb hb_hi hs_stop hsub hi
            hv₀ ((Finset.mem_filter.mp hv₂).2).le
          exact (add_le_add h1 h2).trans (le_of_eq (by
            generalize qBlock p W R i (thicken d (ζ * R) Y) = Q; ring))
      _ = (((torusBall d L b).card : ℝ) * ((torusBall d L b).card : ℝ) *
            ((torusBall d L (4 * b)).card : ℝ)) *
            (50 * C_amp * b ^ 2 * qBlock p W R i (thicken d (ζ * R) Y)) := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hcardsB :
      ((torusBall d L b).card : ℝ) * ((torusBall d L b).card : ℝ) *
        ((torusBall d L (4 * b)).card : ℝ) ≤
      (108 : ℝ) ^ d.toNat * b ^ (3 * d.toNat) := by
    have hbb : ((torusBall d L b).card : ℝ) * ((torusBall d L b).card : ℝ) ≤
        ((3 : ℝ) ^ d.toNat * b ^ d.toNat) * ((3 : ℝ) ^ d.toNat * b ^ d.toNat) :=
      mul_le_mul hcard_b hcard_b (Nat.cast_nonneg _) (by positivity)
    calc
      ((torusBall d L b).card : ℝ) * ((torusBall d L b).card : ℝ) *
          ((torusBall d L (4 * b)).card : ℝ)
        ≤ (((3 : ℝ) ^ d.toNat * b ^ d.toNat) * ((3 : ℝ) ^ d.toNat * b ^ d.toNat)) *
            ((12 : ℝ) ^ d.toNat * b ^ d.toNat) :=
          mul_le_mul hbb hcard_4b (Nat.cast_nonneg _) (by positivity)
      _ = ((3 : ℝ) ^ d.toNat * (3 : ℝ) ^ d.toNat * (12 : ℝ) ^ d.toNat) *
            (b ^ d.toNat * b ^ d.toNat * b ^ d.toNat) := by ring
      _ = (108 : ℝ) ^ d.toNat * b ^ (3 * d.toNat) := by
          rw [← mul_pow, ← mul_pow, ← pow_add, ← pow_add]
          congr 2
          · norm_num
          · omega
  calc
    (case2K2 d L_ϑ / b ^ (3 * d.toNat + 2)) *
        (∑ v₀ ∈ torusBall d L b, ∑ v₁ ∈ torusBall d L b, ∑ v₂ ∈ torusBall d L (4 * b),
          R ^ 2 * ∑ x ∈ thicken d (s : ℝ) Y,
            ((∑ k : Orb d L, sq2 (p.deltaColumn (x + v₀) (x + v₁) k)) +
              (∑ k : Orb d L, sq2 (p.deltaColumn (x + v₀) (x + v₂) k))))
      ≤ (case2K2 d L_ϑ / b ^ (3 * d.toNat + 2)) *
          ((((torusBall d L b).card : ℝ) * ((torusBall d L b).card : ℝ) *
            ((torusBall d L (4 * b)).card : ℝ)) *
            (50 * C_amp * b ^ 2 * qBlock p W R i (thicken d (ζ * R) Y))) :=
        mul_le_mul_of_nonneg_left hsumB (by positivity)
    _ ≤ (case2K2 d L_ϑ / b ^ (3 * d.toNat + 2)) *
          (((108 : ℝ) ^ d.toNat * b ^ (3 * d.toNat)) *
            (50 * C_amp * b ^ 2 * qBlock p W R i (thicken d (ζ * R) Y))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcardsB
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCamp) (sq_nonneg b)) hqB_nn))
          (by positivity)
    _ = 50 * case2K2 d L_ϑ * (108 : ℝ) ^ d.toNat * C_amp *
          qBlock p W R i (thicken d (ζ * R) Y) := by
        rw [pow_add b (3 * d.toNat) 2]
        exact alg_case2_end 50 (case2K2 d L_ϑ) (b ^ (3 * d.toNat)) (b ^ 2) ((108 : ℝ) ^ d.toNat)
          C_amp (qBlock p W R i (thicken d (ζ * R) Y))
          (pow_ne_zero _ hb_pos.ne') (pow_ne_zero _ hb_pos.ne')

/-- Deterministic `ShiftBound` inequality for `case2Profile` summed over `thicken d s Y`. -/
private lemma case2_profile_shift_le {L_ϑ R C_amp C_rad ς ζ : ℝ} {kc : ℕ}
    {Y : Region d L} {W : Window} {p : Pair d L}
    (hShift : ShiftBound p W R C_amp C_rad)
    (hCamp : 0 ≤ C_amp) (hCrad : 0 ≤ C_rad)
    (hac_hi : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hsub : (1 + C_rad) * (W.stop : ℝ) + (1 + 5 * C_rad) * ς * ζ * R ≤ ζ * R)
    {i : ℕ} (hi : i ∈ Finset.range W.n)
    {s : ℕ} (hs : s ∈ Finset.Ico (2 ^ i * W.s) (2 ^ (i + 1) * W.s)) (r : ℕ) :
    (R / (s : ℝ)) ^ 2 *
      (∑ x ∈ thicken d (s : ℝ) Y, case2Profile L_ϑ ς kc (2 ^ i * W.s) s p r x) ≤
    (25 * case2K1 d * (36 : ℝ) ^ d.toNat + 50 * case2K2 d L_ϑ * (108 : ℝ) ^ d.toNat) *
      C_amp * qBlock p W R i (thicken d (ζ * R) Y) := by
  rcases Finset.mem_Ico.mp hs with ⟨hSs, hs2S'⟩
  have hi_lt : i < W.n := Finset.mem_range.mp hi
  have hs1 : 1 ≤ s := (Nat.mul_pos (Nat.two_pow_pos i) W.first).trans_le hSs
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  have hs_stop : (s : ℝ) ≤ (W.stop : ℝ) := by
    have hpow : 2 ^ (i + 1) ≤ 2 ^ W.n := Nat.pow_le_pow_right (by norm_num) hi_lt
    have : s ≤ W.stop := hs2S'.le.trans (Nat.mul_le_mul_right W.s hpow)
    exact_mod_cast this
  by_cases hSb : ((2 ^ i * W.s : ℕ) : ℝ) ≤ scaleAt ς kc r
  · have hΦ₂_eq : ∀ x ∈ thicken d (s : ℝ) Y,
        case2Profile L_ϑ ς kc (2 ^ i * W.s) s p r x =
        (case2K1 d * (s : ℝ) ^ 2 / (scaleAt ς kc r) ^ (2 * d.toNat + 2)) *
          (∑ v₁ ∈ torusBall d L (scaleAt ς kc r), ∑ v₂ ∈ torusBall d L (4 * scaleAt ς kc r),
            ∑ k : Orb d L, sq2 (p.deltaColumn (x + v₁) (x + v₂) k)) +
        (case2K2 d L_ϑ * (s : ℝ) ^ 2 / (scaleAt ς kc r) ^ (3 * d.toNat + 2)) *
          (∑ v₀ ∈ torusBall d L (scaleAt ς kc r), ∑ v₁ ∈ torusBall d L (scaleAt ς kc r),
            ∑ v₂ ∈ torusBall d L (4 * scaleAt ς kc r),
              ((∑ k : Orb d L, sq2 (p.deltaColumn (x + v₀) (x + v₁) k)) +
                (∑ k : Orb d L, sq2 (p.deltaColumn (x + v₀) (x + v₂) k)))) := by
      intro x _
      unfold case2Profile
      dsimp only
      exact ite_eq_left_iff.mpr fun hnot => (hnot hSb).elim
    rw [Finset.sum_congr rfl hΦ₂_eq, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
    have hA := case2_partA_shift_le (Y := Y) hShift hCamp hCrad
      (one_le_scaleAt ς kc r) hSb ((scaleAt_le_max ς kc r).trans hac_hi)
      hs_pos hs_stop hsub hi
    have hB := case2_partB_shift_le (L_ϑ := L_ϑ) (Y := Y) hShift hCamp hCrad
      (one_le_scaleAt ς kc r) hSb ((scaleAt_le_max ς kc r).trans hac_hi)
      hs_pos hs_stop hsub hi
    exact (add_le_add hA hB).trans (le_of_eq (by
      generalize qBlock p W R i (thicken d (ζ * R) Y) = Q; ring))
  · have h0 : (∑ x ∈ thicken d (s : ℝ) Y, case2Profile L_ϑ ς kc (2 ^ i * W.s) s p r x) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      unfold case2Profile
      dsimp only
      exact ite_eq_right_iff.mpr fun h => (hSb h).elim
    rw [h0, mul_zero]
    have hK₁ : 0 ≤ case2K1 d := by unfold case2K1; positivity
    have hK₂ : 0 ≤ case2K2 d L_ϑ := by unfold case2K2; positivity
    have hqB_nn := qBlock_nonneg p W R i (thicken d (ζ * R) Y)
    exact mul_nonneg (mul_nonneg (by positivity) hCamp) hqB_nn

/-- Expectation bound for `nearShiftedCase2` at fixed `(i, a, s)`. -/
theorem mean_case2_step_le {ϑ : ℝ → ℝ} {L_ϑ : ℝ} (hϑ : IsTextureCutoff ϑ L_ϑ)
    {R w A C_amp C_rad ς ζ : ℝ} {q kc : ℕ} {O Y : Region d L}
    {π : Law (Region d L)} (hLaw : SurfaceLaw d R w A q O π)
    {W : Window} {p : Pair d L} (hShift : ShiftBound p W R C_amp C_rad)
    (hCamp : 0 ≤ C_amp) (hCrad : 0 ≤ C_rad)
    (hR : 0 < R) (hς₀ : 0 < ς) (hς₄ : ς ≤ 1 / 4) (hζ : 0 < ζ)
    (hq : 20 * ζ * R + 4 ≤ (q : ℝ)) (hL : 2 ^ kc ∣ L)
    (hac_hi : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hsub : (1 + C_rad) * (W.stop : ℝ) + (1 + 5 * C_rad) * ς * ζ * R ≤ ζ * R)
    {i : ℕ} (hi : i ∈ Finset.range W.n) (a : Fin d.toNat)
    {s : ℕ} (hs : s ∈ Finset.Ico (2 ^ i * W.s) (2 ^ (i + 1) * W.s)) :
    π.mean (nearShiftedCase2 ϑ ς kc ζ R p Y (2 ^ i * W.s) a s) ≤
      (case2StepConst d L_ϑ C_amp * A / ((q : ℝ) / R)) * ζ *
        qBlock p W R i (thicken d (ζ * R) Y) := by
  have hA : 0 ≤ A := surfaceLaw_A_nonneg hLaw
  have hq_pos_real : (0 : ℝ) < (q : ℝ) := by nlinarith
  rcases Finset.mem_Ico.mp hs with ⟨_, hs2S'⟩
  have hs2S : s < 2 * (2 ^ i * W.s) := by
    have h2 : 2 ^ (i + 1) * W.s = 2 * (2 ^ i * W.s) := by rw [pow_succ']; ring
    omega
  have hi_lt : i < W.n := Finset.mem_range.mp hi
  have hs_ζR : (s : ℝ) ≤ ζ * R := by
    have hpow : 2 ^ (i + 1) ≤ 2 ^ W.n := Nat.pow_le_pow_right (by norm_num) hi_lt
    have hs_stop : (s : ℝ) ≤ (W.stop : ℝ) := by
      have : s ≤ W.stop := hs2S'.le.trans (Nat.mul_le_mul_right W.s hpow)
      exact_mod_cast this
    have h1 : 0 ≤ C_rad * (W.stop : ℝ) := mul_nonneg hCrad (Nat.cast_nonneg _)
    have h2 : 0 ≤ (1 + 5 * C_rad) * ς * ζ * R := by positivity
    linarith
  have h4M₂_q : 4 * ⌊5 * ζ * R⌋₊ ≤ q := by
    have h2 : ((4 * ⌊5 * ζ * R⌋₊ : ℕ) : ℝ) ≤ (q : ℝ) := by
      push_cast
      have hf : (⌊5 * ζ * R⌋₊ : ℝ) ≤ 5 * ζ * R := Nat.floor_le (by positivity)
      linarith
    exact_mod_cast h2
  have hmean := mean_weighted_torusDist_le hLaw h4M₂_q (thicken d (s : ℝ) Y)
    (case2Profile L_ϑ ς kc (2 ^ i * W.s) s p) (fun r _ x _ => case2Profile_nonneg p r x)
  have hP_nn : 0 ≤ distProbConst d * A / (q : ℝ) := by
    have := distProbConst_pos d; positivity
  calc
    π.mean (nearShiftedCase2 ϑ ς kc ζ R p Y (2 ^ i * W.s) a s)
      ≤ π.mean (fun I => (R / (s : ℝ)) ^ 2 * ∑ x ∈ thicken d (s : ℝ) Y,
          if 1 ≤ Whitney.torusDist I x ∧ Whitney.torusDist I x ≤ ⌊5 * ζ * R⌋₊ then
            case2Profile L_ϑ ς kc (2 ^ i * W.s) s p (Whitney.torusDist I x) x else 0) :=
        π.mean_le fun I _ => case2_pointwise_le hϑ hR hς₀ hς₄ hζ hL hs2S hs_ζR a I
    _ = (R / (s : ℝ)) ^ 2 * π.mean (fun I => ∑ x ∈ thicken d (s : ℝ) Y,
          if 1 ≤ Whitney.torusDist I x ∧ Whitney.torusDist I x ≤ ⌊5 * ζ * R⌋₊ then
            case2Profile L_ϑ ς kc (2 ^ i * W.s) s p (Whitney.torusDist I x) x else 0) :=
        π.mean_scale _ _
    _ ≤ (R / (s : ℝ)) ^ 2 * ((distProbConst d * A / q) *
          ∑ r ∈ Finset.Icc 1 ⌊5 * ζ * R⌋₊, ∑ x ∈ thicken d (s : ℝ) Y,
            case2Profile L_ϑ ς kc (2 ^ i * W.s) s p r x) :=
        mul_le_mul_of_nonneg_left hmean (sq_nonneg _)
    _ = (distProbConst d * A / q) *
          ∑ r ∈ Finset.Icc 1 ⌊5 * ζ * R⌋₊,
            (R / (s : ℝ)) ^ 2 *
              (∑ x ∈ thicken d (s : ℝ) Y, case2Profile L_ϑ ς kc (2 ^ i * W.s) s p r x) := by
        rw [← mul_assoc, mul_comm ((R / (s : ℝ)) ^ 2), mul_assoc, Finset.mul_sum]
    _ ≤ (distProbConst d * A / q) *
          ∑ _r ∈ Finset.Icc 1 ⌊5 * ζ * R⌋₊,
            ((25 * case2K1 d * (36 : ℝ) ^ d.toNat + 50 * case2K2 d L_ϑ * (108 : ℝ) ^ d.toNat) *
              C_amp * qBlock p W R i (thicken d (ζ * R) Y)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun r _ =>
            case2_profile_shift_le hShift hCamp hCrad hac_hi hsub hi hs r) hP_nn
    _ ≤ (case2StepConst d L_ϑ C_amp * A / ((q : ℝ) / R)) * ζ *
          qBlock p W R i (thicken d (ζ * R) Y) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        exact alg_case2_const L_ϑ C_amp A (q : ℝ) R ζ (⌊5 * ζ * R⌋₊ : ℝ)
          (qBlock p W R i (thicken d (ζ * R) Y)) hA hCamp
          (qBlock_nonneg p W R i (thicken d (ζ * R) Y)) hR hq_pos_real
          (Nat.floor_le (by positivity))

/-! #### Boundary-strip `localTrace` expectation bound and Assembly of Lemma 15.3 -/

/-- Expectation bound for the boundary-strip `localTrace` term of `\tilde q_Y`. -/
theorem mean_boundaryTrace_le
    {R w A ς ζ : ℝ} {q : ℕ} {O : Region d L}
    {π : Law (Region d L)} (hLaw : SurfaceLaw d R w A q O π)
    (W : Window) (p : Pair d L)
    (hR : 0 < R) (hς₀ : 0 < ς) (hς₄ : ς ≤ 1 / 4) (hζ : 0 < ζ)
    (hq : 20 * ζ * R + 4 ≤ (q : ℝ)) (Z : Region d L) :
    π.mean (fun I => p.localTrace (Z ∩ thicken d (5 * ζ * R) (rim d I ∪ rim d Iᶜ))) ≤
      (10 * distProbConst d * A / ((q : ℝ) / R)) *
        (ζ + ς⁻¹ * ((W.stop : ℝ) / R)) * p.localTrace Z := by
  have hA : 0 ≤ A := surfaceLaw_A_nonneg hLaw
  have hq_pos_real : (0 : ℝ) < (q : ℝ) := by nlinarith
  have hr₀ : 0 ≤ 5 * ζ * R := by positivity
  have hrq : 4 * (⌊5 * ζ * R⌋₊ + 1) ≤ q := by
    have hreal : ((4 * (⌊5 * ζ * R⌋₊ + 1) : ℕ) : ℝ) ≤ (q : ℝ) := by
      push_cast
      have hf : (⌊5 * ζ * R⌋₊ : ℝ) ≤ 5 * ζ * R := Nat.floor_le hr₀
      linarith
    exact_mod_cast hreal
  have hfun : (fun I => p.localTrace (Z ∩ thicken d (5 * ζ * R) (rim d I ∪ rim d Iᶜ))) =
      (fun I => ∑ x ∈ Z ∩ thicken d (5 * ζ * R) (rim d I ∪ rim d Iᶜ), siteNormSq p.F x) := by
    funext I
    exact (sum_siteNormSq_eq_localTrace p _).symm
  rw [hfun]
  have hm := mean_sum_boundaryStrip_le hLaw hr₀ hrq Z (siteNormSq p.F)
    (fun x _ => siteNormSq_nonneg p.F x)
  rw [sum_siteNormSq_eq_localTrace] at hm
  refine hm.trans ?_
  have h1_le_stop : (1 : ℝ) ≤ ς⁻¹ * (W.stop : ℝ) := by
    have hς1 : (1 : ℝ) ≤ ς⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hς₀]; linarith
    have hstop1 : (1 : ℝ) ≤ (W.stop : ℝ) := by
      have : 1 ≤ W.stop := Nat.mul_pos (Nat.two_pow_pos W.n) W.first
      exact_mod_cast this
    nlinarith
  have h5 : 5 * ζ * R + 1 ≤ 5 * (ζ + ς⁻¹ * ((W.stop : ℝ) / R)) * R := by
    have hR_ne : R ≠ 0 := hR.ne'
    have heq : 5 * (ζ + ς⁻¹ * ((W.stop : ℝ) / R)) * R =
        5 * ζ * R + 5 * (ς⁻¹ * (W.stop : ℝ)) := by
      field_simp
    rw [heq]
    linarith
  have hcoeff : 2 * distProbConst d * A * (5 * ζ * R + 1) / (q : ℝ) ≤
      (10 * distProbConst d * A / ((q : ℝ) / R)) * (ζ + ς⁻¹ * ((W.stop : ℝ) / R)) := by
    have hP_nn : 0 ≤ 2 * distProbConst d * A := by
      have := distProbConst_pos d; positivity
    calc
      2 * distProbConst d * A * (5 * ζ * R + 1) / (q : ℝ)
        ≤ 2 * distProbConst d * A * (5 * (ζ + ς⁻¹ * ((W.stop : ℝ) / R)) * R) / (q : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hP_nn) (Nat.cast_nonneg q)
      _ = (10 * distProbConst d * A / ((q : ℝ) / R)) * (ζ + ς⁻¹ * ((W.stop : ℝ) / R)) := by
          have hR_ne : R ≠ 0 := hR.ne'
          have hq_ne : (q : ℝ) ≠ 0 := hq_pos_real.ne'
          field_simp
          ring
  exact mul_le_mul_of_nonneg_right hcoeff (localTrace_nonneg p Z)

/-- **Lemma 15.3 (general cutoff `ϑ`)**: in both dimensions (`d = .d2` and `d = .d3`),
for any `π` satisfying `SurfaceLaw d R w A q O π` and `p : Pair d L` satisfying the
explicit Lemma 15.2(a) premise `ShiftBound p W R C_amp C_rad`,
`𝔼_π [\tilde q_Y] ≤ (C * A / (q / R)) * (ζ + ς⁻¹ * (W.stop / R)) * (p.q W R Y^* + p.localTrace Y^*)`
with `Y^* = thicken d (ζ * R) Y`. -/
theorem lemma_15_3_gen {ϑ : ℝ → ℝ} {L_ϑ : ℝ} (hϑ : IsTextureCutoff ϑ L_ϑ)
    {R w A C_amp C_rad ς ζ : ℝ} {q kc : ℕ} {O : Region d L}
    {π : Law (Region d L)} (hLaw : SurfaceLaw d R w A q O π)
    {W : Window} {p : Pair d L} (hShift : ShiftBound p W R C_amp C_rad)
    (hCamp : 0 ≤ C_amp) (hCrad : 0 ≤ C_rad)
    (hR : 0 < R) (hς₀ : 0 < ς) (hς₄ : ς ≤ 1 / 4) (hζ : 0 < ζ)
    (hq : 20 * ζ * R + 4 ≤ (q : ℝ)) (hL : 2 ^ kc ∣ L)
    (hac_lo : (W.stop : ℝ) / 2 ≤ ((2 ^ kc : ℕ) : ℝ))
    (hac_hi : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hsub : (1 + C_rad) * (W.stop : ℝ) + (1 + 5 * C_rad) * ς * ζ * R ≤ ζ * R)
    (Y : Region d L) :
    π.mean (fun I => tildeQGen ϑ W ς kc ζ R p I Y) ≤
      (nearSurfaceConst d L_ϑ C_amp * A / ((q : ℝ) / R)) *
        (ζ + ς⁻¹ * ((W.stop : ℝ) / R)) *
        (p.q W R (thicken d (ζ * R) Y) + p.localTrace (thicken d (ζ * R) Y)) := by
  have hA : 0 ≤ A := surfaceLaw_A_nonneg hLaw
  have hq_pos_real : (0 : ℝ) < (q : ℝ) := by nlinarith
  have hs₁_pos : 0 < (q : ℝ) / R := div_pos hq_pos_real hR
  have hεR_pos : 0 < ς⁻¹ * ((W.stop : ℝ) / R) := by
    have hstop_pos : 0 < W.stop := Nat.mul_pos (Nat.two_pow_pos W.n) W.first
    have : (0 : ℝ) < (W.stop : ℝ) := by exact_mod_cast hstop_pos
    positivity
  -- Part 1: Bound `π.mean (nearPairQ ...)` by averaging `nearBlockQ` over blocks `i < W.n`
  have hnearPair_le :
      π.mean (fun I => nearPairQ (nearSurfaceField ϑ ς kc I p) W ζ R I Y) ≤
        ((d.toNat : ℝ) * (case1StepConst d L_ϑ C_amp + case2StepConst d L_ϑ C_amp) * A /
            ((q : ℝ) / R)) *
          (ζ + ς⁻¹ * ((W.stop : ℝ) / R)) * p.q W R (thicken d (ζ * R) Y) := by
    have hstep_le : ∀ i ∈ Finset.range W.n, ∀ a : Fin d.toNat,
        ∀ s ∈ Finset.Ico (2 ^ i * W.s) (2 ^ (i + 1) * W.s),
          π.mean (fun I => nearShifted (nearSurfaceField ϑ ς kc I p) ζ R I Y a s) ≤
            ((case1StepConst d L_ϑ C_amp + case2StepConst d L_ϑ C_amp) * A / ((q : ℝ) / R)) *
              (ζ + ς⁻¹ * ((W.stop : ℝ) / R)) * qBlock p W R i (thicken d (ζ * R) Y) := by
      intro i hi a s hs
      have hsplit_I : ∀ I : Region d L,
          nearShifted (nearSurfaceField ϑ ς kc I p) ζ R I Y a s =
            nearShiftedCase1 ϑ ς kc ζ R p Y (2 ^ i * W.s) a s I +
            nearShiftedCase2 ϑ ς kc ζ R p Y (2 ^ i * W.s) a s I := by
        intro I
        unfold nearShifted nearShiftedCase1 nearShiftedCase2
        dsimp only
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hact : x ∈ nearExt d ζ R I Y ∨
            x + Pi.single a (s : ZMod L) ∈ nearExt d ζ R I Y
        · by_cases hc2 : isCase2 ς kc (2 ^ i * W.s) I x (x + Pi.single a (s : ZMod L))
          · simp [hact, hc2]
          · simp [hact, hc2]
        · simp [hact]
      have hfun : (fun I => nearShifted (nearSurfaceField ϑ ς kc I p) ζ R I Y a s) =
          (fun I => nearShiftedCase1 ϑ ς kc ζ R p Y (2 ^ i * W.s) a s I +
            nearShiftedCase2 ϑ ς kc ζ R p Y (2 ^ i * W.s) a s I) :=
        funext hsplit_I
      rw [hfun, π.mean_add]
      have hc1 := mean_case1_step_le (Y := Y) hϑ hLaw hShift hCamp hCrad hR hς₀ hς₄ hζ hq hL
        hac_lo hsub hi a hs
      have hc2 := mean_case2_step_le (Y := Y) hϑ hLaw hShift hCamp hCrad hR hς₀ hς₄ hζ hq hL
        hac_hi hsub hi a hs
      have hqB_nn := qBlock_nonneg p W R i (thicken d (ζ * R) Y)
      have hC1_nn : 0 ≤ case1StepConst d L_ϑ C_amp := by
        unfold case1StepConst; have := distProbConst_pos d; positivity
      have hC2_nn : 0 ≤ case2StepConst d L_ϑ C_amp := by
        unfold case2StepConst; have := distProbConst_pos d; positivity
      have hc1' : (case1StepConst d L_ϑ C_amp * A / ((q : ℝ) / R)) *
            (ς⁻¹ * ((W.stop : ℝ) / R)) * qBlock p W R i (thicken d (ζ * R) Y) ≤
          (case1StepConst d L_ϑ C_amp * A / ((q : ℝ) / R)) *
            (ζ + ς⁻¹ * ((W.stop : ℝ) / R)) * qBlock p W R i (thicken d (ζ * R) Y) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hqB_nn
      have hc2' : (case2StepConst d L_ϑ C_amp * A / ((q : ℝ) / R)) * ζ *
            qBlock p W R i (thicken d (ζ * R) Y) ≤
          (case2StepConst d L_ϑ C_amp * A / ((q : ℝ) / R)) *
            (ζ + ς⁻¹ * ((W.stop : ℝ) / R)) * qBlock p W R i (thicken d (ζ * R) Y) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hqB_nn
      refine (add_le_add (hc1.trans hc1') (hc2.trans hc2')).trans (le_of_eq ?_)
      generalize qBlock p W R i (thicken d (ζ * R) Y) = Q
      ring
    have hblock_le : ∀ i ∈ Finset.range W.n,
        π.mean (fun I => nearBlockQ (nearSurfaceField ϑ ς kc I p) W ζ R i I Y) ≤
          ((d.toNat : ℝ) * (case1StepConst d L_ϑ C_amp + case2StepConst d L_ϑ C_amp) * A /
              ((q : ℝ) / R)) *
            (ζ + ς⁻¹ * ((W.stop : ℝ) / R)) * qBlock p W R i (thicken d (ζ * R) Y) := by
      intro i hi
      unfold nearBlockQ
      rw [π.mean_sum]
      have ha_le : ∀ a : Fin d.toNat,
          π.mean (fun I => 1 / ((2 : ℝ) ^ i * (W.s : ℝ)) *
            ∑ s ∈ Finset.Ico (2 ^ i * W.s) (2 ^ (i + 1) * W.s),
              nearShifted (nearSurfaceField ϑ ς kc I p) ζ R I Y a s) ≤
          ((case1StepConst d L_ϑ C_amp + case2StepConst d L_ϑ C_amp) * A / ((q : ℝ) / R)) *
            (ζ + ς⁻¹ * ((W.stop : ℝ) / R)) * qBlock p W R i (thicken d (ζ * R) Y) := by
        intro a
        rw [π.mean_scale, π.mean_sum]
        have hIco_card : (Finset.Ico (2 ^ i * W.s) (2 ^ (i + 1) * W.s)).card = 2 ^ i * W.s := by
          rw [Nat.card_Ico]
          have : 2 ^ (i + 1) * W.s = 2 ^ i * W.s + 2 ^ i * W.s := by rw [pow_succ']; ring
          omega
        calc
          1 / ((2 : ℝ) ^ i * (W.s : ℝ)) *
              ∑ s ∈ Finset.Ico (2 ^ i * W.s) (2 ^ (i + 1) * W.s),
                π.mean (fun I => nearShifted (nearSurfaceField ϑ ς kc I p) ζ R I Y a s)
            ≤ 1 / ((2 : ℝ) ^ i * (W.s : ℝ)) *
                ∑ _s ∈ Finset.Ico (2 ^ i * W.s) (2 ^ (i + 1) * W.s),
                  (((case1StepConst d L_ϑ C_amp + case2StepConst d L_ϑ C_amp) * A /
                      ((q : ℝ) / R)) *
                    (ζ + ς⁻¹ * ((W.stop : ℝ) / R)) * qBlock p W R i (thicken d (ζ * R) Y)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs => hstep_le i hi a s hs)
                (by positivity)
          _ = ((case1StepConst d L_ϑ C_amp + case2StepConst d L_ϑ C_amp) * A / ((q : ℝ) / R)) *
                (ζ + ς⁻¹ * ((W.stop : ℝ) / R)) * qBlock p W R i (thicken d (ζ * R) Y) := by
              rw [Finset.sum_const, hIco_card, nsmul_eq_mul]
              generalize ((case1StepConst d L_ϑ C_amp + case2StepConst d L_ϑ C_amp) * A /
                  ((q : ℝ) / R)) *
                (ζ + ς⁻¹ * ((W.stop : ℝ) / R)) * qBlock p W R i (thicken d (ζ * R) Y) = K
              have hWs_pos : (0 : ℝ) < (W.s : ℝ) := by exact_mod_cast W.first
              have hWs_ne : (W.s : ℝ) ≠ 0 := hWs_pos.ne'
              push_cast
              field_simp
      calc
        ∑ a : Fin d.toNat,
            π.mean (fun I => 1 / ((2 : ℝ) ^ i * (W.s : ℝ)) *
              ∑ s ∈ Finset.Ico (2 ^ i * W.s) (2 ^ (i + 1) * W.s),
                nearShifted (nearSurfaceField ϑ ς kc I p) ζ R I Y a s)
          ≤ ∑ _a : Fin d.toNat,
              (((case1StepConst d L_ϑ C_amp + case2StepConst d L_ϑ C_amp) * A / ((q : ℝ) / R)) *
                (ζ + ς⁻¹ * ((W.stop : ℝ) / R)) * qBlock p W R i (thicken d (ζ * R) Y)) :=
            Finset.sum_le_sum fun a _ => ha_le a
        _ = ((d.toNat : ℝ) * (case1StepConst d L_ϑ C_amp + case2StepConst d L_ϑ C_amp) * A /
                ((q : ℝ) / R)) *
              (ζ + ς⁻¹ * ((W.stop : ℝ) / R)) * qBlock p W R i (thicken d (ζ * R) Y) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            generalize qBlock p W R i (thicken d (ζ * R) Y) = Q
            ring
    have hrew_pair : (fun I => nearPairQ (nearSurfaceField ϑ ς kc I p) W ζ R I Y) =
        (fun I => 1 / (W.n : ℝ) *
          ∑ i ∈ Finset.range W.n, nearBlockQ (nearSurfaceField ϑ ς kc I p) W ζ R i I Y) := by
      funext I
      exact (mean_nearBlockQ_eq_nearPairQ _ W ζ R I Y).symm
    rw [hrew_pair, π.mean_scale, π.mean_sum]
    calc
      1 / (W.n : ℝ) * ∑ i ∈ Finset.range W.n,
          π.mean (fun I => nearBlockQ (nearSurfaceField ϑ ς kc I p) W ζ R i I Y)
        ≤ 1 / (W.n : ℝ) * ∑ i ∈ Finset.range W.n,
            (((d.toNat : ℝ) * (case1StepConst d L_ϑ C_amp + case2StepConst d L_ϑ C_amp) * A /
                ((q : ℝ) / R)) *
              (ζ + ς⁻¹ * ((W.stop : ℝ) / R)) * qBlock p W R i (thicken d (ζ * R) Y)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hblock_le) (by positivity)
      _ = ((d.toNat : ℝ) * (case1StepConst d L_ϑ C_amp + case2StepConst d L_ϑ C_amp) * A /
              ((q : ℝ) / R)) *
            (ζ + ς⁻¹ * ((W.stop : ℝ) / R)) *
            (1 / (W.n : ℝ) * ∑ i ∈ Finset.range W.n, qBlock p W R i (thicken d (ζ * R) Y)) := by
          rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (W.n : ℝ)), mul_assoc]
      _ = ((d.toNat : ℝ) * (case1StepConst d L_ϑ C_amp + case2StepConst d L_ϑ C_amp) * A /
              ((q : ℝ) / R)) *
            (ζ + ς⁻¹ * ((W.stop : ℝ) / R)) * p.q W R (thicken d (ζ * R) Y) := by
          rw [mean_qBlock_eq_q]
  -- Part 2: Boundary-strip `localTrace` expectation bound
  have htrace_le := mean_boundaryTrace_le hLaw W p hR hς₀ hς₄ hζ hq (thicken d (ζ * R) Y)
  -- Part 3: Combine `nearPairQ` and `localTrace`
  unfold tildeQGen
  dsimp only
  rw [π.mean_add]
  have hq_nn : 0 ≤ p.q W R (thicken d (ζ * R) Y) := by
    rw [← mean_qBlock_eq_q]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => qBlock_nonneg p W R i (thicken d (ζ * R) Y))
  have htr_nn : 0 ≤ p.localTrace (thicken d (ζ * R) Y) := localTrace_nonneg p (thicken d (ζ * R) Y)
  have hC1_nn : 0 ≤ case1StepConst d L_ϑ C_amp := by
    unfold case1StepConst; have := distProbConst_pos d; positivity
  have hC2_nn : 0 ≤ case2StepConst d L_ϑ C_amp := by
    unfold case2StepConst; have := distProbConst_pos d; positivity
  have hP_nn : 0 ≤ distProbConst d := (distProbConst_pos d).le
  refine (add_le_add hnearPair_le htrace_le).trans ?_
  generalize p.q W R (thicken d (ζ * R) Y) = Q at hq_nn ⊢
  generalize p.localTrace (thicken d (ζ * R) Y) = T at htr_nn ⊢
  calc
    ((d.toNat : ℝ) * (case1StepConst d L_ϑ C_amp + case2StepConst d L_ϑ C_amp) * A /
          ((q : ℝ) / R)) * (ζ + ς⁻¹ * ((W.stop : ℝ) / R)) * Q +
        (10 * distProbConst d * A / ((q : ℝ) / R)) * (ζ + ς⁻¹ * ((W.stop : ℝ) / R)) * T
      ≤ (nearSurfaceConst d L_ϑ C_amp * A / ((q : ℝ) / R)) *
          (ζ + ς⁻¹ * ((W.stop : ℝ) / R)) * Q +
        (nearSurfaceConst d L_ϑ C_amp * A / ((q : ℝ) / R)) *
          (ζ + ς⁻¹ * ((W.stop : ℝ) / R)) * T := by
        unfold nearSurfaceConst
        have hle1 : (d.toNat : ℝ) * (case1StepConst d L_ϑ C_amp + case2StepConst d L_ϑ C_amp) ≤
            (d.toNat : ℝ) * (case1StepConst d L_ϑ C_amp + case2StepConst d L_ϑ C_amp) +
              10 * distProbConst d := by linarith
        have hle2 : 10 * distProbConst d ≤
            (d.toNat : ℝ) * (case1StepConst d L_ϑ C_amp + case2StepConst d L_ϑ C_amp) +
              10 * distProbConst d := by
          have : 0 ≤ (d.toNat : ℝ) * (case1StepConst d L_ϑ C_amp + case2StepConst d L_ϑ C_amp) :=
            by positivity
          linarith
        refine add_le_add ?_ ?_
        · refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle1 hA) hs₁_pos.le)
              (by positivity)) hq_nn
        · refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle2 hA) hs₁_pos.le)
              (by positivity)) htr_nn
    _ = (nearSurfaceConst d L_ϑ C_amp * A / ((q : ℝ) / R)) *
          (ζ + ς⁻¹ * ((W.stop : ℝ) / R)) * (Q + T) := by ring

/-- **Lemma 15.3 (canonical `textureCutoff`)**: in both dimensions (`d = .d2` and `d = .d3`),
expectation bound for `\tilde q_Y` (`tildeQ`) under `SurfaceLaw` and the explicit
Lemma 15.2(a) premise `ShiftBound`. -/
theorem lemma_15_3
    {R w A C_amp C_rad ς ζ : ℝ} {q kc : ℕ} {O : Region d L}
    {π : Law (Region d L)} (hLaw : SurfaceLaw d R w A q O π)
    {W : Window} {p : Pair d L} (hShift : ShiftBound p W R C_amp C_rad)
    (hCamp : 0 ≤ C_amp) (hCrad : 0 ≤ C_rad)
    (hR : 0 < R) (hς₀ : 0 < ς) (hς₄ : ς ≤ 1 / 4) (hζ : 0 < ζ)
    (hq : 20 * ζ * R + 4 ≤ (q : ℝ)) (hL : 2 ^ kc ∣ L)
    (hac_lo : (W.stop : ℝ) / 2 ≤ ((2 ^ kc : ℕ) : ℝ))
    (hac_hi : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hsub : (1 + C_rad) * (W.stop : ℝ) + (1 + 5 * C_rad) * ς * ζ * R ≤ ζ * R)
    (Y : Region d L) :
    π.mean (fun I => tildeQ W ς kc ζ R p I Y) ≤
      (nearSurfaceConst d 4 C_amp * A / ((q : ℝ) / R)) *
        (ζ + ς⁻¹ * ((W.stop : ℝ) / R)) *
        (p.q W R (thicken d (ζ * R) Y) + p.localTrace (thicken d (ζ * R) Y)) :=
  lemma_15_3_gen isTextureCutoff_textureCutoff hLaw hShift hCamp hCrad hR hς₀ hς₄ hζ
    hq hL hac_lo hac_hi hsub Y

/-- Corollary of **Lemma 15.3** unpacking `kc` directly from `CorrectPeriod R (ς * ζ) q`
and `q ∣ L` (matching the quantifier signature of `OneBodyLaw` in `WeakExchange.Collar`). -/
theorem lemma_15_3_of_correctPeriod
    {R w A C_amp C_rad ς ζ : ℝ} {q : ℕ} {O : Region d L}
    {π : Law (Region d L)} (hLaw : SurfaceLaw d R w A q O π)
    {W : Window} {p : Pair d L} (hShift : ShiftBound p W R C_amp C_rad)
    (hCamp : 0 ≤ C_amp) (hCrad : 0 ≤ C_rad)
    (hR : 0 < R) (hς₀ : 0 < ς) (hς₄ : ς ≤ 1 / 4) (hζ : 0 < ζ)
    (hq : 20 * ζ * R + 4 ≤ (q : ℝ))
    (hper : CorrectPeriod R (ς * ζ) q) (hqL : q ∣ L)
    (hstop : (W.stop : ℝ) ≤ ς * ζ * R)
    (hsub : (1 + C_rad) * (W.stop : ℝ) + (1 + 5 * C_rad) * ς * ζ * R ≤ ζ * R)
    (Y : Region d L) :
    ∃ kc : ℕ, 2 ^ (kc + 1) ∣ L ∧
      ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R ∧
      ς * ζ * R < ((2 ^ (kc + 1) : ℕ) : ℝ) ∧
      π.mean (fun I => tildeQ W ς kc ζ R p I Y) ≤
        (nearSurfaceConst d 4 C_amp * A / ((q : ℝ) / R)) *
          (ζ + ς⁻¹ * ((W.stop : ℝ) / R)) *
          (p.q W R (thicken d (ζ * R) Y) + p.localTrace (thicken d (ζ * R) Y)) := by
  obtain ⟨kc, hlo, hhi, hdvd⟩ := hper.torus hqL
  have hL : 2 ^ kc ∣ L := (Nat.pow_dvd_pow 2 (Nat.le_succ kc)).trans hdvd
  have hac_hi : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R := by
    simpa [mul_assoc] using hlo
  have hhi' : ς * ζ * R < 2 * ((2 ^ kc : ℕ) : ℝ) := by
    have : (2 : ℝ) ^ (kc + 1) = 2 * ((2 ^ kc : ℕ) : ℝ) := by rw [pow_succ']; push_cast; ring
    linarith
  have hac_lo : (W.stop : ℝ) / 2 ≤ ((2 ^ kc : ℕ) : ℝ) := by linarith
  refine ⟨kc, hdvd, hac_hi, ?_,
    lemma_15_3 hLaw hShift hCamp hCrad hR hς₀ hς₄ hζ hq hL hac_lo hac_hi hsub Y⟩
  push_cast
  simpa [mul_assoc] using hhi

end Proof15_3

end NearSurface
end WeakExchange
