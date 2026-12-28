-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31JumpMain
public import SquareTJ.Large31Isolate
import all SquareTJ.Large31JumpAssemble
import all SquareTJ.Large31JumpMain
import Mathlib

/-!
# Proposition 8.5 of [III] with the energy on the weak bonds as an error (`CrudeGradLongCellJump`)

`prop_A_2` of `Large31JumpMain` has a bound for the energy on the weak bonds as a hypothesis. Here
this energy is an additional term on the right side, so the estimate holds for every partition.
The proof is that of `Large31JumpAssemble` with `k + W / (κ l)` in place of `k`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex HubbardTexture
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond

variable [Mesh]

open MeasureTheory

omit [Mesh] in
set_option maxHeartbeats 3200000 in
/-- **The errors.** For the sum over the positions of the other holes, all errors together are small. -/
theorem errAll_sum_weak (hloop : LoopG) : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (δ κ : ℝ) (L : ℕ) [NeZero L] (l M : ℕ)
    (v : T2 L) (sg : T2 L → T2 L → ℝ) (f : Fam L), 0 < δ → δ ≤ 1 / 2 → 0 < κ → κ ≤ δ ^ 3 →
    5 ≤ l → C * l ≤ L → 1 ≤ δ ^ 3 * l → 1 ≤ κ ^ 2 * l → δ ^ 3 * l ≤ M → (M : ℝ) ≤ 2 * δ ^ 3 * l → (∀ Y, IsHoleFamily Y (f Y)) →
    (∀ Y, Integrable (fun ω => errAll δ κ l M v Y (f Y) ω) (allMeasure _ _)) ∧
    ∑ Y : Finset (T2 L), ∫ ω, errAll δ κ l M v Y (f Y) ω ∂allMeasure _ _ ≤
      C * δ ^ 2 * (kinG f + (∑ Y : Finset (T2 L), ∑ a, ∑ x,
        (∫ ω, errWeak (2 * κ) l v Y (f Y) a x ω ∂allMeasure _ _)) / (κ * l)) +
        C / δ ^ 3 * (holeG f / (l : ℝ) ^ 5) := by
  obtain ⟨C1, hC1, k1⟩ := pair_sum hloop
  obtain ⟨C2, hC2, k2⟩ := singlet_sum hloop
  obtain ⟨C3, hC3, k3⟩ := dip_sum hloop
  obtain ⟨C4, hC4, k4⟩ := cross_sum
  obtain ⟨C5, hC5, k5⟩ := mean_sum hloop
  obtain ⟨C7, hC7, k7⟩ := weight_sum hloop
  obtain ⟨C8, hC8, k8⟩ := noise_sum hloop
  set K : ℝ := 16 + 2 * C1 + C2 + C3 + C4 + C5 + C7 + C8 with hKdef
  have hK : 0 < K := by positivity
  refine ⟨60 * K + 3, by positivity, ?_⟩
  intro _ δ κ L _ l M v sg f hδ hδ1 hκ hκδ hl hL hl1 hκl hM hM' hf
  set wk : ℝ := ∑ Y : Finset (T2 L), ∑ a, ∑ x,
    (∫ ω, errWeak (2 * κ) l v Y (f Y) a x ω ∂allMeasure _ _) with hwk
  have hwk0 : 0 ≤ wk := Finset.sum_nonneg fun Y _ => Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun x _ => integral_nonneg fun ω => errWeak_nonneg _ _ _ _ _ _ _ _
  have hk0 := kinG_nonneg f
  have hk : 0 ≤ kinG f + wk / (κ * l) := by positivity
  have hh := holeG_nonneg f
  have hlr : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hKL : K * l ≤ L := by nlinarith
  have hle : ∀ c : ℝ, c ≤ K → c * l ≤ L := fun c hc => (mul_le_mul_of_nonneg_right hc (by linarith)).trans hKL
  have hδ3 : δ ^ 3 ≤ 1 / 8 := by
    calc δ ^ 3 ≤ (1 / 2) ^ 3 := by gcongr
      _ = 1 / 8 := by norm_num
  have hκ4 : κ ≤ 1 / 4 := by linarith
  have hMl : M ≤ l := by
    have : (M : ℝ) ≤ l := by nlinarith
    exact_mod_cast this
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hL16 : 16 * l ≤ L := by
    have := hle 16 (by linarith)
    exact_mod_cast this
  -- the radius of the boxes
  set ρ : ℕ := ⌈δ * l⌉₊ with hρdef
  have hδl : 1 ≤ δ * l := by
    have h0 : δ ^ 3 ≤ δ := by nlinarith [sq_nonneg δ, mul_pos hδ hδ]
    nlinarith
  have hρ : δ * l ≤ ρ := Nat.le_ceil _
  have hρ' : (ρ : ℝ) ≤ 2 * δ * l := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ δ * (l : ℝ) by positivity)).le
    linarith
  have hρl : ρ ≤ l := by
    have : (ρ : ℝ) ≤ l := by nlinarith
    exact_mod_cast this
  have hρ1 : 1 ≤ ρ := by
    have : (1 : ℝ) ≤ ρ := by linarith
    exact_mod_cast this
  have hbox : 8 * κ ^ 2 * (l : ℝ) ≤ (ρ : ℝ) ^ 2 := by
    have h1 : κ ^ 2 ≤ (δ ^ 3) ^ 2 := by gcongr
    have h2 : (δ * l) ^ 2 ≤ (ρ : ℝ) ^ 2 := by gcongr
    have h3 : 8 * (δ ^ 3) ^ 2 * (l : ℝ) ≤ (δ * l) ^ 2 := by
      have h4 : 8 * δ ^ 4 ≤ l := by
        have : δ ^ 4 ≤ 1 := pow_le_one₀ hδ.le (by linarith)
        have : δ ^ 4 = δ * δ ^ 3 := by ring
        nlinarith
      calc 8 * (δ ^ 3) ^ 2 * (l : ℝ) = (8 * δ ^ 4) * (δ ^ 2 * (l : ℝ)) := by ring
        _ ≤ l * (δ ^ 2 * (l : ℝ)) := by gcongr
        _ = (δ * l) ^ 2 := by ring
    calc 8 * κ ^ 2 * (l : ℝ) ≤ 8 * (δ ^ 3) ^ 2 * (l : ℝ) := by gcongr
      _ ≤ _ := h3.trans h2
  have hg := hf
  -- the single errors
  obtain ⟨i1, b1⟩ := k1 L l (2 * l) v sg f (by omega) (by push_cast; have := hle (2 * C1) (by linarith); linarith) hf
  have s2 := fun a => k2 L l M v κ sg f a hl (hle C2 (by linarith)) hκ hκ4 hM1 hMl hf
  have s3 := fun a => k3 L l v sg f a (by have := hle C3 (by linarith); nlinarith) hf
  have s4 := fun Y a => k4 L l M v κ Y (f Y) a hl hL16 hκ hκ4 hκl hM1 hMl (hg Y)
  have s5 := fun a => k5 L l ρ v κ sg f a hl (hle C5 (by linarith)) hκ hκ4 hκl hρ1 hρl hbox hf
  have s6 := fun Y a => self_sum l v Y (f Y) a (hg Y)
  obtain ⟨i7, b7⟩ := k7 L l v κ sg f hl (hle C7 (by linarith)) hκ hκ4 hf
  have s8 := fun a => k8 L l v sg f a hl (hle C8 (by linarith)) hf
  have hI := fun Y => integral_errAll (δ := δ) (κ := κ) (l := l) (M := M) (v := v) (Y := Y) (g := f Y) (i1 Y)
    (fun a => (s8 a).1 Y) (fun a => (s2 a).1 Y) (fun a => (s3 a).1 Y) (fun a => (s4 Y a).1) (fun a => (s5 a).1 Y) (fun a => (s6 Y a).1) (i7 Y)
  refine ⟨fun Y => (hI Y).1, ?_⟩
  -- the bounds with the common constant
  have hMr : (0 : ℝ) < M := by positivity
  have hρr : (0 : ℝ) < ρ := by positivity
  have hl0 : (0 : ℝ) < l := by linarith
  set k := kinG f + wk / (κ * l) with hkdef
  have hkk : kinG f ≤ k := by
    have : 0 ≤ wk / (κ * l) := by positivity
    linarith
  set h := holeG f with hhdef
  set W : Fin 2 → ℝ := fun a => ∑ Y : Finset (T2 L), ∑ x, (∫ ω, errWeak (2 * κ) l v Y (f Y) a x ω ∂allMeasure _ _)
    with hWdef
  have hWsum : ∑ a, W a ≤ κ * l * k + h / (l : ℝ) ^ 4 := by
    have h1 : ∑ a, W a = wk := by
      rw [hWdef, hwk]
      exact Finset.sum_comm
    have h2 : κ * l * k = κ * l * kinG f + wk := by
      rw [hkdef]
      field_simp
    have h3 : 0 ≤ κ * l * kinG f := by positivity
    have h4 : 0 ≤ h / (l : ℝ) ^ 4 := by positivity
    linarith
  have c1 : ∑ Y : Finset (T2 L), ∫ ω, errPair (2 * l) l v Y (f Y) ω ∂allMeasure _ _ ≤ K * (2 * (l : ℝ)) ^ 4 * k := by
    refine b1.trans ?_
    push_cast
    gcongr
    linarith
  have c2 : ∀ a, ∑ Y : Finset (T2 L), ∫ ω, errSing κ l v Y (f Y) a M ω ∂allMeasure _ _ ≤
      K * ((M : ℝ) ^ 2 * k + (κ ^ 2 + 1 / (l : ℝ) ^ 2) * (l : ℝ) ^ 2 * k + h / (l : ℝ) ^ 4) := fun a =>
    (s2 a).2.trans (by gcongr; linarith)
  have c3 : ∀ a, ∑ Y : Finset (T2 L), ∫ ω, errDip l v Y (f Y) a ω ∂allMeasure _ _ ≤ K * k := fun a =>
    (s3 a).2.trans (by gcongr; linarith)
  have hWn : ∀ a, 0 ≤ W a := fun a => Finset.sum_nonneg fun Y _ => Finset.sum_nonneg fun x _ =>
    integral_nonneg fun ω => errWeak_nonneg _ _ _ _ _ _ _ _
  have c4 : ∀ a, ∑ Y : Finset (T2 L), ∫ ω, errCross κ l v Y (f Y) a M ω ∂allMeasure _ _ ≤
      K * (M : ℝ) ^ 2 * k + K * M * W a := by
    intro a
    refine (Finset.sum_le_sum fun Y _ => (s4 Y a).2).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : C4 * (M : ℝ) ^ 2 * kinG f ≤ K * (M : ℝ) ^ 2 * k := by gcongr; linarith
    have h2 : C4 * M * W a ≤ K * M * W a := by
      have := hWn a
      gcongr; linarith
    exact add_le_add h1 h2
  have c5 : ∀ a, ∑ Y : Finset (T2 L), ∫ ω, errMean κ l v Y (f Y) a ω ∂allMeasure _ _ ≤
      K * ((ρ : ℝ) ^ 2 * (l : ℝ) ^ 2 + κ ^ 2 * (l : ℝ) ^ 5 / (ρ : ℝ) ^ 2) * k := fun a =>
    (s5 a).2.trans (by gcongr; linarith)
  have c6 : ∀ a, ∑ Y : Finset (T2 L), ∫ ω, errSelf l v Y (f Y) a ω ∂allMeasure _ _ ≤ h := fun a =>
    Finset.sum_le_sum fun Y _ => (s6 Y a).2
  have c7 : ∑ Y : Finset (T2 L), ∫ ω, errWeight κ l v Y (f Y) ω ∂allMeasure _ _ ≤ K * (l : ℝ) ^ 4 * k :=
    b7.trans (by gcongr; linarith)
  have c8 : ∀ a, ∑ Y : Finset (T2 L), ∫ ω, errNoise (2 * l) l v Y (f Y) a ω ∂allMeasure _ _ ≤ K * (l : ℝ) ^ 2 * k := fun a =>
    (s8 a).2.trans (by gcongr; linarith)
  have hsum : ∑ Y : Finset (T2 L), ∫ ω, errAll δ κ l M v Y (f Y) ω ∂allMeasure _ _ =
      κ ^ 2 / ((l : ℝ) ^ 3 * M) * ∑ Y : Finset (T2 L), ∫ ω, errPair (2 * l) l v Y (f Y) ω ∂allMeasure _ _ +
      ∑ a, (1 / ((l : ℝ) ^ 3 * M) * ∑ Y : Finset (T2 L), ∫ ω, errNoise (2 * l) l v Y (f Y) a ω ∂allMeasure _ _ +
        1 / ((l : ℝ) * M) * (∑ Y : Finset (T2 L), ∫ ω, errSing κ l v Y (f Y) a M ω ∂allMeasure _ _ +
          ∑ Y : Finset (T2 L), ∫ ω, errDip l v Y (f Y) a ω ∂allMeasure _ _ +
          ∑ Y : Finset (T2 L), ∫ ω, errCross κ l v Y (f Y) a M ω ∂allMeasure _ _) +
        1 / (l : ℝ) ^ 4 * ∑ Y : Finset (T2 L), ∫ ω, errMean κ l v Y (f Y) a ω ∂allMeasure _ _ +
        1 / (l : ℝ) ^ 6 * ∑ Y : Finset (T2 L), ∫ ω, errSelf l v Y (f Y) a ω ∂allMeasure _ _) +
      δ ^ 2 / (l : ℝ) ^ 4 * ∑ Y : Finset (T2 L), ∫ ω, errWeight κ l v Y (f Y) ω ∂allMeasure _ _ := by
    rw [Finset.sum_congr rfl fun Y _ => (hI Y).2]
    simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_add]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (Finset (T2 L)))) (t := (Finset.univ : Finset (Fin 2)))]
  rw [hsum]
  have hstep : ∀ a, (1 / ((l : ℝ) ^ 3 * M) * ∑ Y : Finset (T2 L), ∫ ω, errNoise (2 * l) l v Y (f Y) a ω ∂allMeasure _ _ +
        1 / ((l : ℝ) * M) * (∑ Y : Finset (T2 L), ∫ ω, errSing κ l v Y (f Y) a M ω ∂allMeasure _ _ +
          ∑ Y : Finset (T2 L), ∫ ω, errDip l v Y (f Y) a ω ∂allMeasure _ _ +
          ∑ Y : Finset (T2 L), ∫ ω, errCross κ l v Y (f Y) a M ω ∂allMeasure _ _) +
        1 / (l : ℝ) ^ 4 * ∑ Y : Finset (T2 L), ∫ ω, errMean κ l v Y (f Y) a ω ∂allMeasure _ _ +
        1 / (l : ℝ) ^ 6 * ∑ Y : Finset (T2 L), ∫ ω, errSelf l v Y (f Y) a ω ∂allMeasure _ _) ≤
      (1 / ((l : ℝ) ^ 3 * M) * (K * (l : ℝ) ^ 2 * k) + 1 / ((l : ℝ) * M) * (K * ((M : ℝ) ^ 2 * k + (κ ^ 2 + 1 / (l : ℝ) ^ 2) * (l : ℝ) ^ 2 * k + h / (l : ℝ) ^ 4) + K * k +
          K * (M : ℝ) ^ 2 * k) +
        1 / (l : ℝ) ^ 4 * (K * ((ρ : ℝ) ^ 2 * (l : ℝ) ^ 2 + κ ^ 2 * (l : ℝ) ^ 5 / (ρ : ℝ) ^ 2) * k) + 1 / (l : ℝ) ^ 6 * h) +
        1 / ((l : ℝ) * M) * (K * M * W a) := by
    intro a
    have d1 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (c2 a) (c3 a)) (c4 a))
      (show (0 : ℝ) ≤ 1 / ((l : ℝ) * M) by positivity)
    have d2 := mul_le_mul_of_nonneg_left (c5 a) (show (0 : ℝ) ≤ 1 / (l : ℝ) ^ 4 by positivity)
    have d3 := mul_le_mul_of_nonneg_left (c6 a) (show (0 : ℝ) ≤ 1 / (l : ℝ) ^ 6 by positivity)
    have d0 := mul_le_mul_of_nonneg_left (c8 a) (show (0 : ℝ) ≤ 1 / ((l : ℝ) ^ 3 * M) by positivity)
    refine (add_le_add (add_le_add (add_le_add d0 d1) d2) d3).trans (le_of_eq ?_)
    ring
  have hsumW : ∑ a : Fin 2, 1 / ((l : ℝ) * M) * (K * M * W a) = 1 / ((l : ℝ) * M) * (K * M * ∑ a, W a) := by
    rw [Finset.mul_sum, Finset.mul_sum]
  have hA := err_arith hK hδ hδ1 hκ hκδ hl1 hM hM' hρ hρ' hk hh hWsum
  refine le_trans ?_ (hA.trans ?_)
  · refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left c1 (by positivity)) ?_) (mul_le_mul_of_nonneg_left c7 (by positivity))
    refine (Finset.sum_le_sum fun a _ => hstep a).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, hsumW, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · have hd : 0 < δ ^ 3 := by positivity
    have : (4 * K + 3) / δ ^ 3 ≤ (60 * K + 3) / δ ^ 3 := by gcongr; linarith
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ h / (l : ℝ) ^ 5 by positivity)
    linarith

omit [Mesh] in
/-- Proposition 5.3 of [III] with a rough constant: the energy `G` of the flipped spins. -/
theorem grad_le : ∃ b : ℕ, 1 ≤ b ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ), 1 ≤ l → 8 * b + 4 ≤ L → IsHoleFamily Y g →
    ∫ ω, gradM b l v Y g ω ∂allMeasure _ _ ≤ 4 * ∑ a, ∑ x, sqn (hopVec g a x) := by
  obtain ⟨b₀, hb₀⟩ := Large31.lemma_4_2 (1 / 16) (by norm_num) (by norm_num)
  refine ⟨max b₀ 1, le_max_right _ _, ?_⟩
  obtain ⟨Cb, -, h42⟩ := hb₀ (max b₀ 1) (le_max_left _ _)
  intro _ L _ l v Y g hl hL hg
  obtain ⟨-, -, -, h43⟩ := Large31.prop_4_3 (max b₀ 1) l (le_max_right _ _) hl hL v Y g hg (1 / 16)
    (by norm_num) (by norm_num)
  have h1 : 0 ≤ ∫ ω, (freeE l v ω (amplAt l v Y g ω) -
      (1 - 1 / 16) * HubbardPlane.kap0 * dipE (max b₀ 1) l v Y ω (amplAt l v Y g ω)) ∂allMeasure _ _ := by
    refine integral_nonneg fun ω => ?_
    obtain ⟨M, -, hM⟩ := h42 L l v Y ω hL
    have h2 := (hM (amplAt l v Y g ω) fun y hy => amplAt_flipped l v Y g ω y hy).1
    have h3 : 0 ≤ freeStarE (max b₀ 1) l v Y ω (M (amplAt l v Y g ω)) := by
      unfold freeStarE
      refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => ?_
      split_ifs
      · positivity
      · exact le_rfl
    simp only [Pi.zero_apply]
    linarith
  have h4 : ∑ a, ∑ x, (if cellIdx l v x = cellIdx l v (x + HubbardPlane.ee a) then sqn (hopVec g a x) else 0) ≤
      ∑ a, ∑ x, sqn (hopVec g a x) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x _ => ?_
    split_ifs
    · exact le_rfl
    · exact sqnG_nonneg _
  have h5 : 0 ≤ ∑ a, ∑ x, sqn (hopVec g a x) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => sqnG_nonneg _
  have h6 : (1 - 1 / 16) * HubbardPlane.alpha2 = 0.4375 := by unfold HubbardPlane.alpha2; norm_num
  rw [h6] at h43
  linarith

omit [Mesh] in
/-- **Proposition 8.5 of [III] for every partition**, with a rough constant and with the energy on
the weak bonds on the right side. -/
theorem jump_le : ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ (l₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (v : T2 L) (f : Fam L),
      l₀ ≤ l → C * l ≤ L → (∀ Y, IsHoleFamily Y (f Y)) →
      (∀ Y a x, Integrable (fun ω => jumpE κ l v Y (f Y) ω a x) (allMeasure _ _)) ∧
      ∑ Y : Finset (T2 L), ∑ a, ∑ x, ∫ ω, jumpE κ l v Y (f Y) ω a x ∂allMeasure _ _ ≤
        C * (kinG f + (∑ Y : Finset (T2 L), ∑ a, ∑ x,
          ∫ ω, weakE (2 * κ) l v Y (f Y) ω a x ∂allMeasure _ _) / l + holeG f / (l : ℝ) ^ 5) := by
  obtain ⟨Cp, hCp, hpoint⟩ := jumps_pointwise
  obtain ⟨Ce, hCe, herr⟩ := errAll_sum_weak loopG
  obtain ⟨b, hb, hgrad⟩ := grad_le
  set K : ℝ := 2 + Cp + Ce + Cp * Ce with hK
  have hKpos : 0 < K := by positivity
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / K := exists_between (by positivity)
  have hδ2 : δ ≤ 1 / 2 := by
    refine hδK.le.trans (one_div_le_one_div_of_le (by norm_num) ?_)
    have : 0 < Cp * Ce := by positivity
    linarith
  have hδp : δ < 1 / Cp := by
    refine hδK.trans_le (one_div_le_one_div_of_le hCp ?_)
    have : 0 < Cp * Ce := by positivity
    linarith
  obtain ⟨κ₁, hκ₁, hpt⟩ := hpoint δ hδ hδp b hb
  have hd3 : 0 < δ ^ 3 := by positivity
  refine ⟨min κ₁ (δ ^ 3), lt_min hκ₁ hd3, ?_⟩
  intro κ hκ hκ0
  obtain ⟨l₁, hl₁⟩ := hpt κ hκ (hκ0.trans (min_le_left _ _))
  refine ⟨l₁ + 5 + ⌈1 / δ ^ 3⌉₊ + ⌈1 / κ ^ 2⌉₊ + 8 * b,
    max K ((1 + Cp * δ) * 4 + Cp / δ * (Ce * δ ^ 2 * (1 + 1 / κ) + Ce / δ ^ 3)), lt_max_of_lt_left hKpos, ?_⟩
  intro _ L _ l v f hl hLK hf
  have hL : K * l ≤ L := (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg l)).trans hLK
  have hk := kinG_nonneg f
  have hh := holeG_nonneg f
  have hl5 : 5 ≤ l := by omega
  have hlr : (5 : ℝ) ≤ l := by exact_mod_cast hl5
  have hKC : Cp * l ≤ L ∧ Ce * l ≤ L ∧ (2 : ℝ) * l ≤ L := by
    have h0 : 0 < Cp * Ce := by positivity
    refine ⟨?_, ?_, ?_⟩ <;> refine (mul_le_mul_of_nonneg_right ?_ (by linarith)).trans hL <;> linarith
  have hl1 : 1 ≤ δ ^ 3 * l := by
    have h1 : 1 / δ ^ 3 ≤ (l : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈1 / δ ^ 3⌉₊ ≤ l))
    rw [div_le_iff₀ hd3] at h1
    linarith
  have hκl : 1 ≤ κ ^ 2 * l := by
    have h1 : 1 / κ ^ 2 ≤ (l : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈1 / κ ^ 2⌉₊ ≤ l))
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  set M : ℕ := ⌈δ ^ 3 * l⌉₊ with hMdef
  have hM : δ ^ 3 * l ≤ M := Nat.le_ceil _
  have hM' : (M : ℝ) ≤ 2 * δ ^ 3 * l := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ δ ^ 3 * (l : ℝ) by positivity)).le
    linarith
  have hg := hf
  have hLb : 8 * b + 4 ≤ L := by
    have h1 : 2 * l ≤ L := by exact_mod_cast hKC.2.2
    omega
  have hG : ∀ Y, Integrable (fun ω => gradM b l v Y (f Y) ω) (allMeasure _ _) := fun Y =>
    (prop_4_3 b l hb (by omega) hLb v Y (f Y) (hg Y) 0 le_rfl zero_le_one).2.2.1
  obtain ⟨hE, hEs⟩ := herr δ κ L l M v (fun _ _ => 1) f hδ hδ2 hκ (hκ0.trans (min_le_right _ _)) hl5 hKC.2.1 hl1 hκl hM hM' hf
  refine ⟨fun Y a x => integrable_jumpE κ l v Y (f Y) a x, ?_⟩
  have hone : ∀ Y : Finset (T2 L), ∑ a, ∑ x, ∫ ω, jumpE κ l v Y (f Y) ω a x ∂allMeasure _ _ ≤
      (1 + Cp * δ) * ∫ ω, gradM b l v Y (f Y) ω ∂allMeasure _ _ +
        Cp / δ * ∫ ω, errAll δ κ l M v Y (f Y) ω ∂allMeasure _ _ := by
    intro Y
    have hi := fun a x => integrable_jumpE κ l v Y (f Y) a x
    have e1 : ∑ a, ∑ x, ∫ ω, jumpE κ l v Y (f Y) ω a x ∂allMeasure _ _ =
        ∫ ω, ∑ a, ∑ x, jumpE κ l v Y (f Y) ω a x ∂allMeasure _ _ := by
      rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun x _ => hi a x]
      exact Finset.sum_congr rfl fun a _ => (integral_finsetSum _ fun x _ => hi a x).symm
    rw [e1, ← integral_const_mul, ← integral_const_mul, ← integral_add ((hG Y).const_mul _) ((hE Y).const_mul _)]
    refine integral_mono (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun x _ => hi a x)
      (((hG Y).const_mul _).add ((hE Y).const_mul _)) fun ω => ?_
    exact hl₁ L l M v Y (f Y) ω (by omega) hKC.1 (hg Y) hM hM'
  refine (Finset.sum_le_sum fun Y _ => hone Y).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hG4 : ∑ Y : Finset (T2 L), ∫ ω, gradM b l v Y (f Y) ω ∂allMeasure _ _ ≤ 4 * kinG f := by
    unfold kinG
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun Y _ => hgrad L l v Y (f Y) (by omega) hLb (hf Y)
  have hwk : ∑ Y : Finset (T2 L), ∑ a, ∑ x, (∫ ω, errWeak (2 * κ) l v Y (f Y) a x ω ∂allMeasure _ _) =
      ∑ Y : Finset (T2 L), ∑ a, ∑ x, ∫ ω, weakE (2 * κ) l v Y (f Y) ω a x ∂allMeasure _ _ := rfl
  rw [hwk] at hEs
  set wk := ∑ Y : Finset (T2 L), ∑ a, ∑ x, ∫ ω, weakE (2 * κ) l v Y (f Y) ω a x ∂allMeasure _ _
  have hwk0 : 0 ≤ wk := Finset.sum_nonneg fun Y _ => Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun x _ => integral_nonneg fun ω => errWeak_nonneg _ _ _ _ _ _ _ _
  have hl0 : (0 : ℝ) < l := by linarith
  have h1 := mul_le_mul_of_nonneg_left hG4 (show 0 ≤ 1 + Cp * δ by positivity)
  have h2 := mul_le_mul_of_nonneg_left hEs (show 0 ≤ Cp / δ by positivity)
  refine (add_le_add h1 h2).trans ?_
  have hS : 0 ≤ kinG f + wk / l + holeG f / (l : ℝ) ^ 5 := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hS)
  have h3 : wk / (κ * l) = 1 / κ * (wk / l) := by field_simp
  rw [h3]
  have a1 : 0 ≤ wk / l := by positivity
  have a2 : 0 ≤ holeG f / (l : ℝ) ^ 5 := by positivity
  have b1 : 0 ≤ (1 + Cp * δ) * 4 := by positivity
  have b2 : 0 ≤ Cp / δ * (Ce * δ ^ 2) := by positivity
  have b3 : 0 ≤ Cp / δ * (Ce / δ ^ 3) := by positivity
  have b4 : 0 ≤ 1 / κ := by positivity
  have e1 : (1 + Cp * δ) * (4 * kinG f) + Cp / δ * (Ce * δ ^ 2 * (kinG f + 1 / κ * (wk / l)) +
      Ce / δ ^ 3 * (holeG f / (l : ℝ) ^ 5)) =
      (1 + Cp * δ) * 4 * kinG f + Cp / δ * (Ce * δ ^ 2) * kinG f +
        Cp / δ * (Ce * δ ^ 2) * (1 / κ) * (wk / l) + Cp / δ * (Ce / δ ^ 3) * (holeG f / (l : ℝ) ^ 5) := by ring
  have e2 : ((1 + Cp * δ) * 4 + Cp / δ * (Ce * δ ^ 2 * (1 + 1 / κ) + Ce / δ ^ 3)) *
      (kinG f + wk / l + holeG f / (l : ℝ) ^ 5) =
      ((1 + Cp * δ) * 4 + Cp / δ * (Ce * δ ^ 2) + Cp / δ * (Ce * δ ^ 2) * (1 / κ) + Cp / δ * (Ce / δ ^ 3)) *
      (kinG f + wk / l + holeG f / (l : ℝ) ^ 5) := by ring
  rw [e1, e2]
  have b5 : 0 ≤ Cp / δ * (Ce * δ ^ 2) * (1 / κ) := mul_nonneg b2 b4
  generalize (1 + Cp * δ) * 4 = A1 at *
  generalize Cp / δ * (Ce * δ ^ 2) * (1 / κ) = A5 at *
  generalize Cp / δ * (Ce * δ ^ 2) = A2 at *
  generalize Cp / δ * (Ce / δ ^ 3) = A3 at *
  generalize wk / (l : ℝ) = w1 at *
  generalize holeG f / (l : ℝ) ^ 5 = n1 at *
  nlinarith [mul_nonneg b1 a1, mul_nonneg b1 a2, mul_nonneg b2 a1, mul_nonneg b2 a2,
    mul_nonneg b3 hk, mul_nonneg b3 a1, mul_nonneg b5 hk, mul_nonneg b5 a2]

end SquareTJ.Large31
