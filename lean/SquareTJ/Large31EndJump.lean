-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31EndLines
public import SquareTJ.Large31FillInt
public import SquareTJ.GainStripCost
public import SquareTJ.GainCharge
import Mathlib

/-!
# Shared endpoint-jump, cell-variance, and integrability lemmas (`SquareTJ.Large31EndJump`)

Provides the shared estimates used in `Large31EndGrad`, `Large31EndWeak`, and Step 8:
1. `endpoint_jump_le` & `endpoint_jump_mean`: `‖uFill31(p₀) - amplAt(p₀)‖²` at `p₀ ∈ {0, d - 1}`.
2. `amplAt_sub_cellAvg_le` & `boundary_var_mean`: `‖amplAt(p₀) - cellAvg31‖²` at `p₀ ∈ {0, d - 1}`.
3. `memLp_gl31`, `memLp_gr31`, `integrable_endpointCost_end`: `L²` / integrability of `gl31`, `gr31`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open MeasureTheory WeakExchange WeakExchange.Flex
open HubbardDoping.Spin HubbardPlane
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
  card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open scoped BigOperators Classical

section EndpointPos

variable [Mesh] {L : ℕ} [NeZero L]

/-- Endpoint index along a line: `0` for left (`false`), `lenS - 1` for right (`true`). -/
def endPos (l : ℕ) (v : T2 L) (a : Fin 2) (isRight : Bool) (s : T2 L) : ℕ :=
  if isRight then lenS l v a s - 1 else 0

/-- Predicate that site `z` sits at the left (`false`) or right (`true`) end of its cell along `a`. -/
def isEndSite (l : ℕ) (v : T2 L) (a : Fin 2) (isRight : Bool) (z : T2 L) : Prop :=
  cellPos l v a z = endPos l v a isRight z

/-- At most `L² / l` translations place a given site `z` at the left or right end of its cell. -/
lemma isEndSite_count {l : ℕ} (hl : 1 ≤ l) (hL : l ≤ L) (a : Fin 2) (isRight : Bool) (z : T2 L) :
    ((Finset.univ.filter fun v : T2 L => isEndSite l v a isRight z).card : ℝ) ≤
      (1 / (l : ℝ)) * (L : ℝ) ^ 2 := by
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have h := count_pos hl hL a z (fun n => if isRight then lenCell l L a.val n - 1 else 0)
  have he : (Finset.univ.filter fun v : T2 L => isEndSite l v a isRight z) =
      Finset.univ.filter fun v : T2 L =>
        cellPos l v a z = if isRight then lenCell l L a.val (cellIdx l v z a).val - 1 else 0 :=
    Finset.filter_congr fun _ _ => Iff.rfl
  have hR : (l : ℝ) * ((Finset.univ.filter fun v : T2 L => isEndSite l v a isRight z).card : ℝ) ≤
      (L : ℝ) ^ 2 := by
    rw [he]; exact_mod_cast h
  rw [one_div_mul_eq_div, le_div_iff₀ hlpos]
  linarith

/-- On a line start `s`, stepping by `endPos` stays in the cell, has `cellPos = endPos`, and agrees
with `onLine`. -/
lemma endSite_props {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v : T2 L) (a : Fin 2)
    (isRight : Bool) {s : T2 L} (hs : cellPos l v a s = 0) :
    let p₀ := endPos l v a isRight s
    p₀ < lenS l v a s ∧
    onLine l v a s p₀ = Ln.stp a s p₀ ∧
    cellIdx l v (Ln.stp a s p₀) = cellIdx l v s ∧
    cellPos l v a (Ln.stp a s p₀) = p₀ ∧
    isEndSite l v a isRight (Ln.stp a s p₀) := by
  have hdl : 1 ≤ lenS l v a s := hl.trans (lenCell_bounds l L a.val _ hl (by omega)).1
  have hp : endPos l v a isRight s < lenS l v a s := by
    unfold endPos; cases isRight <;> simp <;> omega
  have hrun := cell_run hl hL v a s hs _ hp
  refine ⟨hp, ?_, hrun.1, hrun.2, ?_⟩
  · unfold onLine; rw [fold_of_lt hp]
  · change cellPos l v a (Ln.stp a s (endPos l v a isRight s)) =
      if isRight then lenS l v a (Ln.stp a s (endPos l v a isRight s)) - 1 else 0
    rw [hrun.2]
    unfold lenS
    rw [hrun.1]
    rfl

/-- The map `s ↦ Ln.stp a s (endPos l v a isRight s)` is injective on line starts (`cellPos = 0`). -/
lemma endSite_injOn {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v : T2 L) (a : Fin 2)
    (isRight : Bool) :
    Set.InjOn (fun s => Ln.stp a s (endPos l v a isRight s))
      (Finset.univ.filter fun s : T2 L => cellPos l v a s = 0 : Set (T2 L)) := by
  intro s hs t ht hEq
  have hs0 : cellPos l v a s = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2
  have ht0 : cellPos l v a t = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
  have hcs := (endSite_props hl hL v a isRight hs0).2.2.1
  have hct := (endSite_props hl hL v a isRight ht0).2.2.1
  dsimp only at hEq
  have hcell : cellIdx l v s = cellIdx l v t := hcs.symm.trans ((congrArg (cellIdx l v) hEq).trans hct)
  have hpos : endPos l v a isRight s = endPos l v a isRight t := by
    unfold endPos lenS; rw [hcell]
  unfold Ln.stp at hEq
  rw [hpos] at hEq
  exact add_right_cancel hEq

/-- Summing a nonnegative function over all good lines at their left or right endpoints is bounded
by summing over all `isEndSite` sites. -/
lemma sum_goodLines_endSite_le {b l K : ℕ} {ϑ₀ : ℝ} {v : T2 L} {ω : T2 L → Label (T2 L)}
    {a : Fin 2} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (isRight : Bool)
    (H : T2 L → ℝ) (hH : ∀ z, 0 ≤ H z) :
    ∑ I : T2 L, ∑ s ∈ goodLines b l K ϑ₀ v ω a I, H (Ln.stp a s (endPos l v a isRight s)) ≤
      ∑ z : T2 L, if isEndSite l v a isRight z then H z else 0 := by
  set S₀ := Finset.univ.filter fun s : T2 L => cellPos l v a s = 0
  have h1 : ∑ I : T2 L, ∑ s ∈ goodLines b l K ϑ₀ v ω a I, H (Ln.stp a s (endPos l v a isRight s)) ≤
      ∑ s ∈ S₀, H (Ln.stp a s (endPos l v a isRight s)) := by
    have hfiber : ∑ I : T2 L, ∑ s ∈ cross l v I a, H (Ln.stp a s (endPos l v a isRight s)) =
        ∑ s ∈ S₀, H (Ln.stp a s (endPos l v a isRight s)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := S₀) (t := Finset.univ) (g := cellIdx l v)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext s
      simp only [cross, S₀, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
    rw [← hfiber]
    refine Finset.sum_le_sum fun I _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hH _
  refine h1.trans ?_
  rw [← Finset.sum_filter, ← Finset.sum_image (g := fun s => Ln.stp a s (endPos l v a isRight s))
    (endSite_injOn hl hL v a isRight)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => hH z
  intro z hz
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (endSite_props hl hL v a isRight (Finset.mem_filter.mp hs).2).2.2.2.2⟩

/-- An amplitude vanishes on any flipped site. -/
lemma amplAt_eq_zero_of_flipped {l : ℕ} {v : T2 L} {Y : Finset (T2 L)}
    {g : T2 L → Cfg (T2 L) → ℂ} {ω : T2 L → Label (T2 L)} {x : T2 L}
    (hf : Flipped l v ω x) : amplAt l v Y g ω x = 0 := by
  by_contra hne
  have hsub := flips_valid l v Y ω x g hne (cellIdx l v x)
  have hmem := hsub hf
  exact (Finset.mem_filter.mp hmem).2.2 (Finset.mem_insert_self x Y)

end EndpointPos

section EndpointJump

variable [Mesh] {L : ℕ} [NeZero L]

/-- Dyadic levels `k ≥ 1` compatible with `2 ^ k ≤ 8 * ϑ₀ * l`. -/
def endJumpFilt (K l : ℕ) (ϑ₀ : ℝ) : Finset ℕ :=
  (Finset.range (K + 1)).filter fun k => 1 ≤ k ∧ (2 : ℝ) ^ k ≤ 8 * ϑ₀ * (l : ℝ)

/-- Pointwise bound on `‖uFill31(p₀) - amplAt(p₀)‖²` at a left or right endpoint `p₀` of a good line. -/
lemma endpoint_jump_le {b l K : ℕ} {ϑ₀ : ℝ} {v : T2 L} {Y : Finset (T2 L)}
    {g : T2 L → Cfg (T2 L) → ℂ} {ω : T2 L → Label (T2 L)} {a : Fin 2}
    (hl : 5 ≤ l) (hL : 2 * l ≤ L) (hK1 : 4 * l ≤ 2 ^ K) (hK2 : 2 ^ K ≤ 16 * l)
    (isRight : Bool) {s : T2 L} (hs : cellPos l v a s = 0)
    (hgood : GoodLine31 b l K ϑ₀ v ω a s) :
    let p₀ := endPos l v a isRight s
    let z := Ln.stp a s p₀
    ‖uFill31 b l K v Y g ω a s p₀ - amplAt l v Y g ω z‖ ^ 2 ≤
      ∑ k ∈ endJumpFilt K l ϑ₀, (24 / (2 : ℝ) ^ k) *
        ∑ r ∈ Finset.Icc (-((2 ^ k : ℕ) : ℤ)) ((2 ^ k : ℕ) : ℤ), lineT l v Y g a r z ω := by
  intro p₀ z
  have hl1 : 1 ≤ l := by omega
  have hKpos : 1 ≤ K := by
    by_contra h; have : K = 0 := by omega
    rw [this] at hK1; omega
  obtain ⟨hp_lt, honline, -, -, -⟩ := endSite_props hl1 hL v a isRight hs
  have hdl : lenS l v a s ≤ 2 * l := (lenCell_bounds l L a.val _ hl1 (by omega)).2
  have hp_K : p₀ < 2 ^ K := by omega
  have hnotbad : ¬badSite b l v ω z := by
    apply hgood.2.1 p₀ hp_lt
    cases isRight
    · left; unfold p₀ endPos; simp
    · right; unfold p₀ endPos; simp; omega
  set N := lineBad l v a K (badSite b l v ω) s with hN
  set u : ℕ → ℂ := fun q => amplAt l v Y g ω (onLine l v a s q) with hu
  set k := Fill.hv N K p₀ with hk
  have hnn : ∀ k' ∈ endJumpFilt K l ϑ₀,
      0 ≤ (24 / (2 : ℝ) ^ k') * ∑ r ∈ Finset.Icc (-((2 ^ k' : ℕ) : ℤ)) ((2 ^ k' : ℕ) : ℤ),
        lineT l v Y g a r z ω := by
    intro k' _
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => ?_)
    unfold lineT; split_ifs <;> positivity
  by_cases hk0 : k = 0
  · have hreg := Fill.fill_regular hKpos hgood.2.2.2 u hk0
    have heq : uFill31 b l K v Y g ω a s p₀ = amplAt l v Y g ω z := by
      unfold uFill31
      rw [← hN, hreg.2]
      dsimp only [u]
      exact congrArg (amplAt l v Y g ω) honline
    rw [heq, sub_self, norm_zero, zero_pow two_ne_zero]
    exact Finset.sum_nonneg hnn
  have hk1 : 1 ≤ k := by omega
  have hkK : k ≤ K := Fill.hv_le p₀
  have hk_mem : k ∈ endJumpFilt K l ϑ₀ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkK), hk1, ?_⟩
    have hhv := Fill.hv_heavy (N := N) (K := K) (i := p₀) hk1
    rw [← hk] at hhv
    unfold Fill.Heavy at hhv
    have hcard : (Fill.badIn N (k - 1) p₀).card ≤ N.card := Finset.card_filter_le _ _
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk1]
    have hnat : 2 ^ k ≤ 8 * N.card := by omega
    have hR : (2 : ℝ) ^ k ≤ 8 * (N.card : ℝ) := by exact_mod_cast hnat
    have hNle : (N.card : ℝ) ≤ ϑ₀ * (l : ℝ) := hgood.2.2.1
    linarith
  refine le_trans ?_ (Finset.single_le_sum hnn hk_mem)
  set G := Fill.goodIn N k p₀ with hG
  have hGcard : 3 * 2 ^ k ≤ 4 * G.card := Fill.goodIn_card (Fill.not_heavy hKpos hgood.2.2.2 p₀)
  have hGpos : 0 < G.card := by
    have : 0 < 2 ^ k := by positivity
    omega
  have hGposR : (0 : ℝ) < (G.card : ℝ) := by exact_mod_cast hGpos
  have hGne : (G.card : ℂ) ≠ 0 := by exact_mod_cast hGposR.ne'
  have hup0 : u p₀ = amplAt l v Y g ω z := congrArg (amplAt l v Y g ω) honline
  have hsub_eq : uFill31 b l K v Y g ω a s p₀ - amplAt l v Y g ω z =
      ((G.card : ℂ)⁻¹) * ∑ q ∈ G, (u q - u p₀) := by
    unfold uFill31 Fill.fill
    rw [← hN, ← hk, ← hG, ← hup0]
    change ((G.card : ℂ)⁻¹) * ∑ q ∈ G, u q - u p₀ = _
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hcs : ‖uFill31 b l K v Y g ω a s p₀ - amplAt l v Y g ω z‖ ^ 2 ≤
      ((G.card : ℝ)⁻¹) * ∑ q ∈ G, ‖u q - u p₀‖ ^ 2 := by
    rw [hsub_eq, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
    have h1 : ‖∑ q ∈ G, (u q - u p₀)‖ ^ 2 ≤ (G.card : ℝ) * ∑ q ∈ G, ‖u q - u p₀‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
    calc ((G.card : ℝ)⁻¹) ^ 2 * ‖∑ q ∈ G, (u q - u p₀)‖ ^ 2
        ≤ ((G.card : ℝ)⁻¹) ^ 2 * ((G.card : ℝ) * ∑ q ∈ G, ‖u q - u p₀‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((G.card : ℝ)⁻¹) * ∑ q ∈ G, ‖u q - u p₀‖ ^ 2 := by field_simp
  have hinv : ((G.card : ℝ)⁻¹) ≤ 4 / (3 * (2 : ℝ) ^ k) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hGposR (by positivity)]
    have hGcardR : 3 * (2 : ℝ) ^ k ≤ 4 * (G.card : ℝ) := by exact_mod_cast hGcard
    linarith
  have hanc : ∑ q ∈ G, ‖u q - u p₀‖ ^ 2 ≤
      18 * ∑ r ∈ Finset.Icc (-((2 ^ k : ℕ) : ℤ)) ((2 ^ k : ℕ) : ℤ),
        diffT l v a (badSite b l v ω) (amplAt l v Y g ω) z r := by
    have h1 := anchor_sum hl1 hL hK2 (ρ := 2 ^ k) v a (badSite b l v ω) (amplAt l v Y g ω) s hs p₀
      (by rwa [honline]) G fun q hq => by
        obtain ⟨hdiv, hqN⟩ := Fill.mem_goodIn.mp hq
        have hqK : q < 2 ^ K := by
          have h1 := Fill.block_mono hdiv hkK
          rw [Nat.div_eq_of_lt hp_K] at h1
          exact (Nat.div_eq_zero_iff.mp h1).resolve_left (by positivity)
        have hqnb : ¬badSite b l v ω (onLine l v a s q) := fun hb =>
          hqN (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqK, hb⟩)
        have hdist : |(q : ℤ) - (p₀ : ℤ)| ≤ ((2 ^ k : ℕ) : ℤ) := by
          have h1 := Finset.mem_Ico.mp (Fill.mem_block.mpr hdiv)
          have h2 := Finset.mem_Ico.mp (Fill.mem_block.mpr (rfl : p₀ / 2 ^ k = p₀ / 2 ^ k))
          rw [abs_le]; omega
        exact ⟨hqK, hqnb, hdist⟩
    have hz_eq : z = onLine l v a s p₀ := honline.symm
    rw [hz_eq]
    exact h1
  have hdiff : ∀ r : ℤ, diffT l v a (badSite b l v ω) (amplAt l v Y g ω) z r ≤
      lineT l v Y g a r z ω := by
    intro r
    unfold diffT lineT
    by_cases hc : cellIdx l v z = cellIdx l v (z + Pi.single a (r : ZMod L)) ∧
        ¬badSite b l v ω z ∧ ¬badSite b l v ω (z + Pi.single a (r : ZMod L))
    · rw [ite_eq_left hc, ite_eq_left hc.1,
        ite_eq_left ⟨fun hf => hc.2.1 (flipped_imp_badSite b l v ω _ hf),
          fun hf => hc.2.2 (flipped_imp_badSite b l v ω _ hf)⟩]
    · rw [ite_eq_right hc]; split_ifs <;> positivity
  have hsum_diff : ∑ r ∈ Finset.Icc (-((2 ^ k : ℕ) : ℤ)) ((2 ^ k : ℕ) : ℤ),
      diffT l v a (badSite b l v ω) (amplAt l v Y g ω) z r ≤
      ∑ r ∈ Finset.Icc (-((2 ^ k : ℕ) : ℤ)) ((2 ^ k : ℕ) : ℤ), lineT l v Y g a r z ω :=
    Finset.sum_le_sum fun r _ => hdiff r
  have h1 := hcs.trans (mul_le_mul_of_nonneg_right hinv (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (hanc.trans (mul_le_mul_of_nonneg_left hsum_diff (by norm_num)))
    (by positivity))
  exact h2.trans_eq (by ring)

omit [Mesh] in
private lemma geom_sum_sq_pow2_le {K l : ℕ} {ϑ₀ : ℝ} (hϑ : 0 < ϑ₀) :
    ∑ k ∈ endJumpFilt K l ϑ₀, ((2 : ℝ) ^ k) ^ 2 ≤ 128 * ϑ₀ ^ 2 * (l : ℝ) ^ 2 := by
  by_cases hne : (endJumpFilt K l ϑ₀).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    positivity
  set M := (endJumpFilt K l ϑ₀).max' hne with hM
  have hMmem : M ∈ endJumpFilt K l ϑ₀ := Finset.max'_mem _ hne
  have hMle : (2 : ℝ) ^ M ≤ 8 * ϑ₀ * (l : ℝ) := (Finset.mem_filter.mp hMmem).2.2
  have hsub : endJumpFilt K l ϑ₀ ⊆ Finset.range (M + 1) := fun k hk =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' _ k hk))
  have h1 : ∑ k ∈ endJumpFilt K l ϑ₀, ((2 : ℝ) ^ k) ^ 2 ≤
      ∑ k ∈ Finset.range (M + 1), (4 : ℝ) ^ k := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hgeom : ∑ k ∈ Finset.range (M + 1), (4 : ℝ) ^ k ≤ 2 * (4 : ℝ) ^ M := by
    have hs : 3 * ∑ k ∈ Finset.range (M + 1), (4 : ℝ) ^ k = (4 : ℝ) ^ (M + 1) - 1 := by
      have := geom_sum_mul (4 : ℝ) (M + 1)
      linarith
    have hp : (4 : ℝ) ^ (M + 1) = 4 * (4 : ℝ) ^ M := by rw [pow_succ']
    have hpos : (0 : ℝ) < (4 : ℝ) ^ M := by positivity
    linarith
  have h4M : (4 : ℝ) ^ M = ((2 : ℝ) ^ M) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hsq : ((2 : ℝ) ^ M) ^ 2 ≤ (8 * ϑ₀ * (l : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hMle 2
  calc ∑ k ∈ endJumpFilt K l ϑ₀, ((2 : ℝ) ^ k) ^ 2
      ≤ 2 * ((2 : ℝ) ^ M) ^ 2 := h1.trans (hgeom.trans_eq (by rw [h4M]))
    _ ≤ 2 * (8 * ϑ₀ * (l : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = 128 * ϑ₀ ^ 2 * (l : ℝ) ^ 2 := by ring

omit [Mesh] in
/-- **Ingredient A**: Mean bound on endpoint jump errors `‖uFill31(p₀) - amplAt(p₀)‖²`
over all cells, translations, and hole configurations. -/
theorem endpoint_jump_mean : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (b l K : ℕ)
    (ϑ₀ : ℝ) (a : Fin 2) (isRight : Bool) (F : Fam L),
    5 ≤ l → C * l ≤ L → 4 * l ≤ 2 ^ K → 2 ^ K ≤ 16 * l → 0 < ϑ₀ →
    (∀ Y, IsHoleFamily Y (F Y)) →
    ∑ v : T2 L, ∑ Y : Finset (T2 L), ∫ ω,
      (∑ I : T2 L, ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
        ‖uFill31 b l K v Y (F Y) ω a s (endPos l v a isRight s) -
          amplAt l v Y (F Y) ω (Ln.stp a s (endPos l v a isRight s))‖ ^ 2)
      ∂allMeasure (T2 L) (T2 L) ≤
      (L : ℝ) ^ 2 * (C * ϑ₀ ^ 2 * (l : ℝ) * kinG F) := by
  obtain ⟨Cg, hCg, Hgap⟩ := gap_mean
  refine ⟨3072 * Cg + 16 * Cg + 2, by positivity, ?_⟩
  intro _ L _ b l K ϑ₀ a isRight F hl hCL hK1 hK2 hϑ hf
  have hl1 : 1 ≤ l := by omega
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hL2 : 2 * l ≤ L := by
    have : (2 : ℝ) * l ≤ L := by nlinarith
    exact_mod_cast this
  have hkin := kinG_nonneg F
  have hone : ∀ v Y,
      ∫ ω, (∑ I : T2 L, ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
        ‖uFill31 b l K v Y (F Y) ω a s (endPos l v a isRight s) -
          amplAt l v Y (F Y) ω (Ln.stp a s (endPos l v a isRight s))‖ ^ 2)
        ∂allMeasure (T2 L) (T2 L) ≤
      ∑ k ∈ endJumpFilt K l ϑ₀, (24 / (2 : ℝ) ^ k) *
        ∑ z : T2 L, if isEndSite l v a isRight z then
          ∑ r ∈ Finset.Icc (-((2 ^ k : ℕ) : ℤ)) ((2 ^ k : ℕ) : ℤ),
            ∫ ω, lineT l v Y (F Y) a r z ω ∂allMeasure (T2 L) (T2 L) else 0 := by
    intro v Y
    have hi := fun r z => (integral_lineT l v Y (F Y) (hf Y) a r z).1
    have i1 : ∀ k, Integrable (fun ω => (24 / (2 : ℝ) ^ k) *
        ∑ z : T2 L, if isEndSite l v a isRight z then
          ∑ r ∈ Finset.Icc (-((2 ^ k : ℕ) : ℤ)) ((2 ^ k : ℕ) : ℤ),
            lineT l v Y (F Y) a r z ω else 0) (allMeasure (T2 L) (T2 L)) := fun k =>
      (integrable_finsetSum _ fun z _ => by
        by_cases hz : isEndSite l v a isRight z
        · simp only [ite_eq_left hz]
          exact integrable_finsetSum _ fun r _ => hi r z
        · simp only [ite_eq_right hz]; exact integrable_zero _ _ _).const_mul _
    have itot := integrable_finsetSum (endJumpFilt K l ϑ₀) fun k _ => i1 k
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      itot (Filter.Eventually.of_forall fun ω => ?_)).trans (le_of_eq ?_)
    · have hpt : ∑ I : T2 L, ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
          ‖uFill31 b l K v Y (F Y) ω a s (endPos l v a isRight s) -
            amplAt l v Y (F Y) ω (Ln.stp a s (endPos l v a isRight s))‖ ^ 2 ≤
          ∑ I : T2 L, ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
            ∑ k ∈ endJumpFilt K l ϑ₀, (24 / (2 : ℝ) ^ k) *
              ∑ r ∈ Finset.Icc (-((2 ^ k : ℕ) : ℤ)) ((2 ^ k : ℕ) : ℤ),
                lineT l v Y (F Y) a r (Ln.stp a s (endPos l v a isRight s)) ω := by
        refine Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun s hs => ?_
        obtain ⟨hscross, hgood⟩ := Finset.mem_filter.mp hs
        exact endpoint_jump_le hl hL2 hK1 hK2 isRight (Finset.mem_filter.mp hscross).2.2 hgood
      refine hpt.trans ?_
      have hre := sum_goodLines_endSite_le (b := b) (K := K) (ϑ₀ := ϑ₀) (v := v) (ω := ω) (a := a)
        hl1 hL2 isRight
        (fun z => ∑ k ∈ endJumpFilt K l ϑ₀, (24 / (2 : ℝ) ^ k) *
          ∑ r ∈ Finset.Icc (-((2 ^ k : ℕ) : ℤ)) ((2 ^ k : ℕ) : ℤ), lineT l v Y (F Y) a r z ω)
        (fun z => Finset.sum_nonneg fun k _ => mul_nonneg (by positivity)
          (Finset.sum_nonneg fun r _ => by unfold lineT; split_ifs <;> positivity))
      refine hre.trans (le_of_eq ?_)
      have hite : ∀ z : T2 L, (if isEndSite l v a isRight z then
            ∑ k ∈ endJumpFilt K l ϑ₀, (24 / (2 : ℝ) ^ k) *
              ∑ r ∈ Finset.Icc (-((2 ^ k : ℕ) : ℤ)) ((2 ^ k : ℕ) : ℤ), lineT l v Y (F Y) a r z ω else 0) =
          ∑ k ∈ endJumpFilt K l ϑ₀, (24 / (2 : ℝ) ^ k) *
            (if isEndSite l v a isRight z then
              ∑ r ∈ Finset.Icc (-((2 ^ k : ℕ) : ℤ)) ((2 ^ k : ℕ) : ℤ), lineT l v Y (F Y) a r z ω else 0) := by
        intro z
        by_cases hz : isEndSite l v a isRight z
        · simp [hz]
        · simp [hz]
      rw [Finset.sum_congr rfl fun z _ => hite z, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
    · rw [integral_finsetSum _ fun k _ => i1 k]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul, integral_finsetSum _ fun z _ => by
        by_cases hz : isEndSite l v a isRight z
        · simp only [ite_eq_left hz]
          exact integrable_finsetSum _ fun r _ => hi r z
        · simp only [ite_eq_right hz]; exact integrable_zero _ _ _]
      refine congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
      by_cases hz : isEndSite l v a isRight z
      · simp only [ite_eq_left hz]
        exact integral_finsetSum _ fun r _ => hi r z
      · simp only [ite_eq_right hz, integral_zero]
  refine (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun Y _ => hone v Y).trans ?_
  have hswap : ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ k ∈ endJumpFilt K l ϑ₀, (24 / (2 : ℝ) ^ k) *
      ∑ z : T2 L, (if isEndSite l v a isRight z then
        ∑ r ∈ Finset.Icc (-((2 ^ k : ℕ) : ℤ)) ((2 ^ k : ℕ) : ℤ),
          ∫ ω, lineT l v Y (F Y) a r z ω ∂allMeasure (T2 L) (T2 L) else 0) =
      ∑ k ∈ endJumpFilt K l ϑ₀, (24 / (2 : ℝ) ^ k) *
        ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ z : T2 L, (if isEndSite l v a isRight z then
          ∑ r ∈ Finset.Icc (-((2 ^ k : ℕ) : ℤ)) ((2 ^ k : ℕ) : ℤ),
            ∫ ω, lineT l v Y (F Y) a r z ω ∂allMeasure (T2 L) (T2 L) else 0) := by
    rw [← Finset.sum_product', Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, Finset.sum_product]
  rw [hswap]
  have hterm : ∀ k ∈ endJumpFilt K l ϑ₀,
      (24 / (2 : ℝ) ^ k) * ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ z : T2 L,
        (if isEndSite l v a isRight z then
          ∑ r ∈ Finset.Icc (-((2 ^ k : ℕ) : ℤ)) ((2 ^ k : ℕ) : ℤ),
            ∫ ω, lineT l v Y (F Y) a r z ω ∂allMeasure (T2 L) (T2 L) else 0) ≤
      (L : ℝ) ^ 2 * (24 * Cg / (l : ℝ) * ((2 : ℝ) ^ k) ^ 2 * kinG F) := by
    intro k hk
    have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
    have h2k : 2 ^ k ≤ 16 * l := (Nat.pow_le_pow_right (by norm_num) hkK).trans hK2
    have h2kR : ((2 ^ k : ℕ) : ℝ) ≤ 16 * (l : ℝ) := by exact_mod_cast h2k
    have hgm := Hgap L l (2 ^ k) a F (fun v z => isEndSite l v a isRight z) (1 / (l : ℝ))
      Nat.one_le_two_pow (by nlinarith) hf (by positivity)
      (fun z => isEndSite_count hl1 (by omega) a isRight z)
    refine (mul_le_mul_of_nonneg_left hgm (by positivity)).trans (le_of_eq ?_)
    push_cast
    have hp : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
  refine (Finset.sum_le_sum hterm).trans ?_
  have hfac : ∑ k ∈ endJumpFilt K l ϑ₀, (L : ℝ) ^ 2 * (24 * Cg / (l : ℝ) * ((2 : ℝ) ^ k) ^ 2 * kinG F) =
      (L : ℝ) ^ 2 * (24 * Cg / (l : ℝ) * kinG F) * ∑ k ∈ endJumpFilt K l ϑ₀, ((2 : ℝ) ^ k) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hfac]
  refine (mul_le_mul_of_nonneg_left (geom_sum_sq_pow2_le hϑ) (by positivity)).trans ?_
  have heq : (L : ℝ) ^ 2 * (24 * Cg / (l : ℝ) * kinG F) * (128 * ϑ₀ ^ 2 * (l : ℝ) ^ 2) =
      (L : ℝ) ^ 2 * (3072 * Cg * ϑ₀ ^ 2 * (l : ℝ) * kinG F) := by
    field_simp; ring
  rw [heq]
  have : 0 ≤ (L : ℝ) ^ 2 * ((16 * Cg + 2) * ϑ₀ ^ 2 * (l : ℝ) * kinG F) := by positivity
  nlinarith

end EndpointJump

section CellVariance

variable [Mesh] {L : ℕ} [NeZero L]

/-- Pair differences anchored at a single site `z`. -/
def pairAtEnd (ρ l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (ω : T2 L → Label (T2 L)) (z : T2 L) : ℝ :=
  ∑ y : T2 L, if cellIdx l v z = cellIdx l v y ∧ Near ρ z y ∧ ¬Flipped l v ω z ∧ ¬Flipped l v ω y then
    ‖amplAt l v Y g ω y - amplAt l v Y g ω z‖ ^ 2 else 0

lemma pairAtEnd_nonneg (ρ l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (ω : T2 L → Label (T2 L)) (z : T2 L) : 0 ≤ pairAtEnd ρ l v Y g ω z :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

lemma integral_pairAtEnd_le (ρ l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (hg : IsHoleFamily Y g) (z : T2 L) :
    Integrable (fun ω => pairAtEnd ρ l v Y g ω z) (allMeasure _ _) ∧
    ∫ ω, pairAtEnd ρ l v Y g ω z ∂allMeasure _ _ ≤
      ∑ u ∈ offBox ρ, sqn (HubbardPlane.longHop g z (z + tor2 u)) := by
  have each : ∀ y : T2 L,
      Integrable (fun ω => if cellIdx l v z = cellIdx l v y ∧ Near ρ z y ∧ ¬Flipped l v ω z ∧ ¬Flipped l v ω y then
        ‖amplAt l v Y g ω y - amplAt l v Y g ω z‖ ^ 2 else 0) (allMeasure _ _) ∧
      ∫ ω, (if cellIdx l v z = cellIdx l v y ∧ Near ρ z y ∧ ¬Flipped l v ω z ∧ ¬Flipped l v ω y then
        ‖amplAt l v Y g ω y - amplAt l v Y g ω z‖ ^ 2 else 0) ∂allMeasure _ _ ≤
        if Near ρ z y then sqn (HubbardPlane.longHop g z y) else 0 := by
    intro y
    by_cases hc : cellIdx l v z = cellIdx l v y
    · by_cases hn : Near ρ z y
      · simp only [hc, hn, true_and, ite_true]
        exact label_long_hop l v Y g hg z y hc
      · simp [hn]
    · simp only [hc, false_and, ite_false, integral_zero]
      refine ⟨integrable_zero _ _ _, ?_⟩
      split_ifs
      · exact sqnG_nonneg _
      · exact le_rfl
  refine ⟨integrable_finsetSum _ fun y _ => (each y).1, ?_⟩
  unfold pairAtEnd
  rw [integral_finsetSum _ fun y _ => (each y).1]
  exact (Finset.sum_le_sum fun y _ => (each y).2).trans
    (sum_near_le ρ z (fun y => sqn (HubbardPlane.longHop g z y)) fun _ => sqnG_nonneg _)

/-- In a `RegCell` cell with `κ ≤ 1 / 4`, at least `l² / 2` sites are unflipped. -/
lemma unflipped_card_ge {r l : ℕ} {v : T2 L} {Y : Finset (T2 L)} {ω : T2 L → Label (T2 L)}
    {κ : ℝ} {I : T2 L} (hl : 5 ≤ l) (hL : l ≤ L) (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 4)
    (hne : (fullCell l v I).Nonempty) (hreg : RegCell r l v Y ω κ I) :
    (l : ℝ) ^ 2 / 2 ≤ ((fullCell l v I \ (ω I).2).card : ℝ) := by
  obtain ⟨x, hx⟩ := hne
  have hcx : cellIdx l v x = I := (Finset.mem_filter.mp hx).2
  have hfc : l ^ 2 ≤ (fullCell l v I).card := by
    rw [← hcx]; exact (Flex.card_fullCell l (by omega) hL v x).1
  have hfcR : (l : ℝ) ^ 2 ≤ ((fullCell l v I).card : ℝ) := by exact_mod_cast hfc
  have hsdiff : (fullCell l v I).card ≤ (fullCell l v I \ (ω I).2).card + (ω I).2.card := by
    have := Finset.card_le_card_sdiff_add_card (s := fullCell l v I) (t := (ω I).2)
    omega
  have hsdiffR : ((fullCell l v I).card : ℝ) ≤ ((fullCell l v I \ (ω I).2).card : ℝ) + ((ω I).2.card : ℝ) := by
    exact_mod_cast hsdiff
  have hκ2 : κ ^ 2 ≤ 1 / 16 := by nlinarith
  have hfl : ((ω I).2.card : ℝ) ≤ (l : ℝ) ^ 2 / 16 := by
    calc ((ω I).2.card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2 := hreg.2.1
      _ ≤ (1 / 16) * (l : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hκ2 (sq_nonneg _)
      _ = (l : ℝ) ^ 2 / 16 := by ring
  linarith

/-- Pointwise bound on `‖amplAt z - cellAvg31 (CI z)‖²` for an unflipped site `z` in a `RegCell`. -/
lemma amplAt_sub_cellAvg_le {r l : ℕ} {v : T2 L} {Y : Finset (T2 L)}
    {g : T2 L → Cfg (T2 L) → ℂ} {ω : T2 L → Label (T2 L)} {κ : ℝ} {z : T2 L}
    (hl : 5 ≤ l) (hL : l ≤ L) (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 4)
    (hreg : RegCell r l v Y ω κ (cellIdx l v z)) (hnf : ¬Flipped l v ω z) :
    ‖amplAt l v Y g ω z - cellAvg31 l v Y g ω (cellIdx l v z)‖ ^ 2 ≤
      (2 / (l : ℝ) ^ 2) * pairAtEnd (2 * l) l v Y g ω z := by
  set I := cellIdx l v z with hI
  set U := fullCell l v I \ (ω I).2 with hU
  have hne : (fullCell l v I).Nonempty := ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hUcard : (l : ℝ) ^ 2 / 2 ≤ (U.card : ℝ) := unflipped_card_ge hl hL hκ hκ1 hne hreg
  have hlpos : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
  have hUpos : (0 : ℝ) < (U.card : ℝ) := by linarith
  have hUne : (U.card : ℂ) ≠ 0 := by exact_mod_cast hUpos.ne'
  have hsub : amplAt l v Y g ω z - cellAvg31 l v Y g ω I =
      ((U.card : ℂ)⁻¹) * ∑ y ∈ U, (amplAt l v Y g ω z - amplAt l v Y g ω y) := by
    unfold cellAvg31
    rw [← hU, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hcs : ‖amplAt l v Y g ω z - cellAvg31 l v Y g ω I‖ ^ 2 ≤
      ((U.card : ℝ)⁻¹) * ∑ y ∈ U, ‖amplAt l v Y g ω y - amplAt l v Y g ω z‖ ^ 2 := by
    rw [hsub, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
    have h1 : ‖∑ y ∈ U, (amplAt l v Y g ω z - amplAt l v Y g ω y)‖ ^ 2 ≤
        (U.card : ℝ) * ∑ y ∈ U, ‖amplAt l v Y g ω z - amplAt l v Y g ω y‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
    calc ((U.card : ℝ)⁻¹) ^ 2 * ‖∑ y ∈ U, (amplAt l v Y g ω z - amplAt l v Y g ω y)‖ ^ 2
        ≤ ((U.card : ℝ)⁻¹) ^ 2 * ((U.card : ℝ) * ∑ y ∈ U, ‖amplAt l v Y g ω z - amplAt l v Y g ω y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((U.card : ℝ)⁻¹) * ∑ y ∈ U, ‖amplAt l v Y g ω y - amplAt l v Y g ω z‖ ^ 2 := by
          have : ∑ y ∈ U, ‖amplAt l v Y g ω z - amplAt l v Y g ω y‖ ^ 2 =
              ∑ y ∈ U, ‖amplAt l v Y g ω y - amplAt l v Y g ω z‖ ^ 2 :=
            Finset.sum_congr rfl fun y _ => by rw [norm_sub_rev]
          rw [this]; field_simp
  have hinv : ((U.card : ℝ)⁻¹) ≤ 2 / (l : ℝ) ^ 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hUpos hlpos]; linarith
  have hsum : ∑ y ∈ U, ‖amplAt l v Y g ω y - amplAt l v Y g ω z‖ ^ 2 ≤ pairAtEnd (2 * l) l v Y g ω z := by
    unfold pairAtEnd
    refine (Finset.sum_le_sum fun y hy => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun _ _ _ => by split_ifs <;> positivity)
    obtain ⟨hyfc, hynf⟩ := Finset.mem_sdiff.mp hy
    have hyI : cellIdx l v y = I := (Finset.mem_filter.mp hyfc).2
    have hnear : Near (2 * l) z y := Flex.near_of_same_cell l (by omega) hL v z y hyI.symm
    have hnf' : ¬Flipped l v ω y := by unfold Flipped; rwa [hyI]
    rw [ite_eq_left ⟨hyI.symm, hnear, hnf, hnf'⟩]
  exact (hcs.trans (mul_le_mul_of_nonneg_right hinv (Finset.sum_nonneg fun _ _ => sq_nonneg _))).trans
    (mul_le_mul_of_nonneg_left hsum (by positivity))

omit [Mesh] in
/-- **Ingredient B**: Mean bound on boundary variance `‖amplAt(p₀) - cellAvg31 I‖²` summed over
good lines, cells, translations, and hole configurations. -/
theorem boundary_var_mean : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (b l K : ℕ)
    (ϑ₀ κ : ℝ) (a : Fin 2) (isRight : Bool) (F : Fam L),
    5 ≤ l → C * l ≤ L → 0 < κ → κ ≤ 1 / 4 → (∀ Y, IsHoleFamily Y (F Y)) →
    ∑ v : T2 L, ∑ Y : Finset (T2 L), ∫ ω,
      (∑ I : T2 L, if RegCell (8 * b + 4) l v Y ω κ I then
        ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
          ‖amplAt l v Y (F Y) ω (Ln.stp a s (endPos l v a isRight s)) -
            cellAvg31 l v Y (F Y) ω I‖ ^ 2 else 0)
      ∂allMeasure (T2 L) (T2 L) ≤
      (L : ℝ) ^ 2 * (C * (l : ℝ) * kinG F) := by
  obtain ⟨Ch, hCh, Hhop⟩ := long_hopG loopG
  refine ⟨200 * Ch + 2 * Ch + 2, by positivity, ?_⟩
  intro _ L _ b l K ϑ₀ κ a isRight F hl hCL hκ hκ1 hf
  have hl1 : 1 ≤ l := by omega
  have hlR : (5 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hL2 : 2 * l ≤ L := by
    have : (2 : ℝ) * l ≤ L := by nlinarith
    exact_mod_cast this
  have hkin := kinG_nonneg F
  have hone : ∀ v Y,
      ∫ ω, (∑ I : T2 L, if RegCell (8 * b + 4) l v Y ω κ I then
        ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
          ‖amplAt l v Y (F Y) ω (Ln.stp a s (endPos l v a isRight s)) -
            cellAvg31 l v Y (F Y) ω I‖ ^ 2 else 0) ∂allMeasure (T2 L) (T2 L) ≤
      (2 / (l : ℝ) ^ 2) * ∑ z : T2 L, if isEndSite l v a isRight z then
        ∑ u ∈ offBox (2 * l), sqn (HubbardPlane.longHop (F Y) z (z + tor2 u)) else 0 := by
    intro v Y
    have hip := fun z => integral_pairAtEnd_le (2 * l) l v Y (F Y) (hf Y) z
    have i1 : Integrable (fun ω => (2 / (l : ℝ) ^ 2) * ∑ z : T2 L,
        if isEndSite l v a isRight z then pairAtEnd (2 * l) l v Y (F Y) ω z else 0)
        (allMeasure (T2 L) (T2 L)) :=
      (integrable_finsetSum _ fun z _ => by
        by_cases hz : isEndSite l v a isRight z
        · simp only [ite_eq_left hz]; exact (hip z).1
        · simp only [ite_eq_right hz]; exact integrable_zero _ _ _).const_mul _
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω =>
      Finset.sum_nonneg fun _ _ => by split_ifs; exact Finset.sum_nonneg fun _ _ => sq_nonneg _; exact le_rfl)
      i1 (Filter.Eventually.of_forall fun ω => ?_)).trans ?_
    · have hpt : ∑ I : T2 L, (if RegCell (8 * b + 4) l v Y ω κ I then
          ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
            ‖amplAt l v Y (F Y) ω (Ln.stp a s (endPos l v a isRight s)) -
              cellAvg31 l v Y (F Y) ω I‖ ^ 2 else 0) ≤
          ∑ I : T2 L, ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
            (2 / (l : ℝ) ^ 2) * pairAtEnd (2 * l) l v Y (F Y) ω (Ln.stp a s (endPos l v a isRight s)) := by
        refine Finset.sum_le_sum fun I _ => ?_
        by_cases hreg : RegCell (8 * b + 4) l v Y ω κ I
        · rw [ite_eq_left hreg]
          refine Finset.sum_le_sum fun s hs => ?_
          obtain ⟨hscross, hgood⟩ := Finset.mem_filter.mp hs
          obtain ⟨hsI, hs0⟩ := (Finset.mem_filter.mp hscross).2
          obtain ⟨hp_lt, -, hidx, -, -⟩ := endSite_props hl1 hL2 v a isRight hs0
          have hIeq : cellIdx l v (Ln.stp a s (endPos l v a isRight s)) = I := hidx.trans hsI
          have hnf : ¬Flipped l v ω (Ln.stp a s (endPos l v a isRight s)) := by
            intro hfl
            apply hgood.2.1 (endPos l v a isRight s) hp_lt _ (flipped_imp_badSite b l v ω _ hfl)
            cases isRight
            · left; unfold endPos; simp
            · right; unfold endPos; simp; omega
          rw [← hIeq] at hreg ⊢
          exact amplAt_sub_cellAvg_le hl (by omega) hκ hκ1 hreg hnf
        · rw [ite_eq_right hreg]
          exact Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (pairAtEnd_nonneg ..)
      refine hpt.trans ?_
      have hre := sum_goodLines_endSite_le (b := b) (K := K) (ϑ₀ := ϑ₀) (v := v) (ω := ω) (a := a)
        hl1 hL2 isRight
        (fun z => (2 / (l : ℝ) ^ 2) * pairAtEnd (2 * l) l v Y (F Y) ω z)
        (fun z => mul_nonneg (by positivity) (pairAtEnd_nonneg ..))
      refine hre.trans (le_of_eq ?_)
      dsimp only
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
    · rw [integral_const_mul, integral_finsetSum _ fun z _ => by
        by_cases hz : isEndSite l v a isRight z
        · simp only [ite_eq_left hz]; exact (hip z).1
        · simp only [ite_eq_right hz]; exact integrable_zero _ _ _]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by positivity)
      by_cases hz : isEndSite l v a isRight z
      · simp only [ite_eq_left hz]; exact (hip z).2
      · simp only [ite_eq_right hz, integral_zero]; exact le_rfl
  refine (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun Y _ => hone v Y).trans ?_
  have hre : ∑ v : T2 L, ∑ Y : Finset (T2 L), (2 / (l : ℝ) ^ 2) * ∑ z : T2 L,
        (if isEndSite l v a isRight z then
          ∑ u ∈ offBox (2 * l), sqn (HubbardPlane.longHop (F Y) z (z + tor2 u)) else 0) =
      (2 / (l : ℝ) ^ 2) * ∑ Y : Finset (T2 L), ∑ z : T2 L,
        ((Finset.univ.filter fun v : T2 L => isEndSite l v a isRight z).card : ℝ) *
          ∑ u ∈ offBox (2 * l), sqn (HubbardPlane.longHop (F Y) z (z + tor2 u)) := by
    simp only [← Finset.mul_sum]
    refine congrArg _ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hre]
  have hstep1 : ∑ Y : Finset (T2 L), ∑ z : T2 L,
      ((Finset.univ.filter fun v : T2 L => isEndSite l v a isRight z).card : ℝ) *
        ∑ u ∈ offBox (2 * l), sqn (HubbardPlane.longHop (F Y) z (z + tor2 u)) ≤
      ((1 / (l : ℝ)) * (L : ℝ) ^ 2) * ∑ u ∈ offBox (2 * l),
        ∑ Y : Finset (T2 L), ∑ z : T2 L, sqn (HubbardPlane.longHop (F Y) z (z + tor2 u)) := by
    have hL1 : l ≤ L := by omega
    have h1 := Finset.sum_le_sum fun (Y : Finset (T2 L)) (_ : Y ∈ Finset.univ) =>
      Finset.sum_le_sum fun (z : T2 L) (_ : z ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_right (isEndSite_count (l := l) hl1 hL1 a isRight z)
          (Finset.sum_nonneg fun (u : Fin 2 → ℤ) (_ : u ∈ offBox (2 * l)) =>
            sqnG_nonneg (HubbardPlane.longHop (F Y) z (z + tor2 u)))
    refine h1.trans (le_of_eq ?_)
    simp only [← Finset.mul_sum]
    refine congrArg _ ?_
    rw [Finset.sum_comm (s := offBox (2 * l))]
    refine Finset.sum_congr rfl fun Y _ => Finset.sum_comm
  have hstep2 : ∑ u ∈ offBox (2 * l),
      ∑ Y : Finset (T2 L), ∑ z : T2 L, sqn (HubbardPlane.longHop (F Y) z (z + tor2 u)) ≤
      (25 * (l : ℝ) ^ 2) * (Ch * (2 * (l : ℝ)) ^ 2 * kinG F) := by
    have h2 : ∑ u ∈ offBox (2 * l),
        ∑ Y : Finset (T2 L), ∑ z : T2 L, sqn (HubbardPlane.longHop (F Y) z (z + tor2 u)) ≤
        ∑ _u ∈ offBox (2 * l), Ch * ((2 * l : ℕ) : ℝ) ^ 2 * kinG F :=
      Finset.sum_le_sum fun u hu => Hhop L (2 * l) (sg0 L) F u (by omega) (by push_cast; nlinarith)
        hf (mem_offBox.mp hu)
    refine h2.trans ?_
    rw [Finset.sum_const, card_offBox, nsmul_eq_mul]
    push_cast
    have hbox : ((2 * (2 * (l : ℝ)) + 1) ^ 2) ≤ 25 * (l : ℝ) ^ 2 := by nlinarith
    have hrhs : 0 ≤ Ch * (2 * (l : ℝ)) ^ 2 * kinG F := by positivity
    exact mul_le_mul_of_nonneg_right hbox hrhs
  refine (mul_le_mul_of_nonneg_left (hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity)))
    (by positivity)).trans ?_
  have heq : 2 / (l : ℝ) ^ 2 * (1 / (l : ℝ) * (L : ℝ) ^ 2 * (25 * (l : ℝ) ^ 2 * (Ch * (2 * (l : ℝ)) ^ 2 * kinG F))) =
      (L : ℝ) ^ 2 * (200 * Ch * (l : ℝ) * kinG F) := by
    have hlpos : (0 : ℝ) < (l : ℝ) := by linarith
    field_simp; ring
  rw [heq]
  have : 0 ≤ (L : ℝ) ^ 2 * ((2 * Ch + 2) * (l : ℝ) * kinG F) := by positivity
  nlinarith

end CellVariance

section Integrability

variable [Mesh] {L : ℕ} [NeZero L]

private lemma memLp_endAvg (b l K : ℕ) (ϑ₀ κ : ℝ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (hg : IsHoleFamily Y g) (a : Fin 2) (isRight : Bool) (I : T2 L) :
    MemLp (fun ω =>
      if RegCell (8 * b + 4) l v Y ω κ I ∧ (goodLines b l K ϑ₀ v ω a I).Nonempty then
        (∑ s ∈ goodLines b l K ϑ₀ v ω a I,
          uFill31 b l K v Y g ω a s (endPos l v a isRight s)) /
          ((goodLines b l K ϑ₀ v ω a I).card : ℂ)
      else 0) 2 (allMeasure (T2 L) (T2 L)) := by
  let regB (B : T2 L → Finset (T2 L)) : Prop :=
    (∀ z ∈ Y, cellIdx l v z ≠ I) ∧ ((B I).card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2 ∧
      ∀ a' : Fin 2, (((B I).filter fun x => nearWallSite (8 * b + 4) l v a' x).card : ℝ) ≤ κ * (l : ℝ)
  let goodB (B : T2 L → Finset (T2 L)) : Finset (T2 L) :=
    (cross l v I a).filter fun s =>
      transGood b l v a s ∧
      (∀ p < lenS l v a s, (p < 6 * b + 4 ∨ lenS l v a s ≤ p + (6 * b + 4)) →
        ¬badSiteB b l v B (Ln.stp a s p)) ∧
      ((lineBad l v a K (badSiteB b l v B) s).card : ℝ) ≤ ϑ₀ * (l : ℝ) ∧
      4 * (lineBad l v a K (badSiteB b l v B) s).card ≤ 2 ^ (K - 1)
  let fB (B : T2 L → Finset (T2 L)) (ω : T2 L → Label (T2 L)) : ℂ :=
    if regB B ∧ (goodB B).Nonempty then
      (∑ s ∈ goodB B, Fill.fill (lineBad l v a K (badSiteB b l v B) s) K
        (fun q => amplAt l v Y g ω (onLine l v a s q)) (endPos l v a isRight s)) /
        ((goodB B).card : ℂ)
    else 0
  have hB : ∀ B : T2 L → Finset (T2 L), MemLp (fB B) 2 (allMeasure (T2 L) (T2 L)) := by
    intro B
    dsimp only [fB]
    by_cases h : regB B ∧ (goodB B).Nonempty
    · simp only [ite_eq_left h, div_eq_mul_inv, mul_comm _ (((goodB B).card : ℂ)⁻¹)]
      exact (memLp_finsetSum (goodB B) fun s _ =>
        memLp_fill _ K (fun q ω => amplAt l v Y g ω (onLine l v a s q))
          (fun q => memLp_amplAt l v Y g hg _) _).const_mul _
    · simp only [ite_eq_right h]; exact MemLp.zero
  have heq : (fun ω =>
      if RegCell (8 * b + 4) l v Y ω κ I ∧ (goodLines b l K ϑ₀ v ω a I).Nonempty then
        (∑ s ∈ goodLines b l K ϑ₀ v ω a I,
          uFill31 b l K v Y g ω a s (endPos l v a isRight s)) /
          ((goodLines b l K ϑ₀ v ω a I).card : ℂ)
      else 0) = fun ω => ∑ B : T2 L → Finset (T2 L),
        Set.indicator {ω' : T2 L → Label (T2 L) | (fun J => (ω' J).2) = B} (fB B) ω := by
    funext ω
    rw [Finset.sum_eq_single (fun J => (ω J).2)]
    · rw [Set.indicator_of_mem
        (show ω ∈ {ω' : T2 L → Label (T2 L) | (fun J => (ω' J).2) = fun J => (ω J).2} from rfl)]
      have hgood_eq : goodB (fun J => (ω J).2) = goodLines b l K ϑ₀ v ω a I :=
        Finset.filter_congr fun _ _ => Iff.rfl
      dsimp only [fB]
      rw [hgood_eq]
      exact if_congr Iff.rfl rfl rfl
    · intro B _ hne
      have hn : ω ∉ {ω' : T2 L → Label (T2 L) | (fun J => (ω' J).2) = B} := fun h => hne h.symm
      exact Set.indicator_of_notMem hn (fB B)
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heq]
  exact memLp_finsetSum _ fun B _ => (hB B).indicator (measurable_flips fun B' => B' = B).nullMeasurableSet

lemma memLp_gl31 (b l K : ℕ) (ϑ₀ κ : ℝ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (hg : IsHoleFamily Y g) (a : Fin 2) (I : T2 L) :
    MemLp (fun ω => gl31 b l K ϑ₀ κ v Y g ω a I) 2 (allMeasure (T2 L) (T2 L)) :=
  memLp_endAvg b l K ϑ₀ κ v Y g hg a false I

lemma memLp_gr31 (b l K : ℕ) (ϑ₀ κ : ℝ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (hg : IsHoleFamily Y g) (a : Fin 2) (I : T2 L) :
    MemLp (fun ω => gr31 b l K ϑ₀ κ v Y g ω a I) 2 (allMeasure (T2 L) (T2 L)) :=
  memLp_endAvg b l K ϑ₀ κ v Y g hg a true I

/-- `endpointCost` for `(gl31, gr31)` is integrable for every `v, Y, a`. -/
theorem integrable_endpointCost_end (b l K : ℕ) (ϑ₀ κ : ℝ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (hg : IsHoleFamily Y g) (a : Fin 2) :
    Integrable (fun ω => endpointCost l v a
      (gl31 b l K ϑ₀ κ v Y g ω a) (gr31 b l K ϑ₀ κ v Y g ω a) (amplAt l v Y g ω))
      (allMeasure (T2 L) (T2 L)) := by
  unfold endpointCost
  refine integrable_finsetSum _ fun z _ => ?_
  have hgl := memLp_gl31 b l K ϑ₀ κ v Y g hg a (cellIdx l v z)
  have hgr := memLp_gr31 b l K ϑ₀ κ v Y g hg a (cellIdx l v z)
  have ha := memLp_amplAt l v Y g hg z
  have hdiff := hgr.sub hgl
  have hline : MemLp (fun ω => lineG l v a (gl31 b l K ϑ₀ κ v Y g ω a)
      (gr31 b l K ϑ₀ κ v Y g ω a) z) 2 (allMeasure (T2 L) (T2 L)) := by
    unfold lineG
    exact hgl.add (hdiff.const_mul _)
  have hlinSub := hline.sub ha
  exact ((memLp_two_iff_integrable_sq_norm hdiff.aestronglyMeasurable).mp hdiff).add
    ((memLp_two_iff_integrable_sq_norm hlinSub.aestronglyMeasurable).mp hlinSub)

end Integrability

end SquareTJ.Large31
