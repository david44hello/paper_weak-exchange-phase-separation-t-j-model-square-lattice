-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeApplyIntegral
import Mathlib

/-! # Integrate Lemmas 9.2 and 10.1, then sum over the finite purification -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney
open scoped ComplexConjugate

variable {d : Dim} {L kc l : ℕ} [NeZero L] {ς : ℝ} {I : Region d L}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]


/-- Counting the other holes and purification coordinates, with coherent
labels on the exterior cells only. -/
def total (A : Finset ι) (ψ : TJConf (Sites d L) → EuclideanSpace ℂ κ)
    (T : Region d L → Sector d L → Labels d L A → ℝ) : ℝ :=
  ∑ r : κ, ∑ Y : Region d L, ∫ ω, T Y (sector (fun η => ψ η r) Y) ω ∂μ d L A

variable (c : Sites d L → ι) (A : Finset ι)
  (ψ : TJConf (Sites d L) → EuclideanSpace ℂ κ)

omit [Fintype ι] [DecidableEq ι] in
lemma total_nn (T : Region d L → Sector d L → Labels d L A → ℝ)
    (h : ∀ Y g ω, 0 ≤ T Y g ω) : 0 ≤ total A ψ T :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => h _ _ _

def edge (x y : Sites d L) : ℝ :=
  if hy : c y ∈ A then ∑ r, surfacePrice c A (fun η => ψ η r) x y hy else 0

omit [Fintype ι] in
lemma edge_nn (x y : Sites d L) : 0 ≤ edge c A ψ x y := by
  have hs (v : Cfg (Sites d L) → ℂ) : 0 ≤ sqn v :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold edge
  split
  · refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
    dsimp only
    split_ifs
    · exact hs _
    · exact hs _
    · exact integral_nonneg fun _ => hs _
  · exact le_rfl

omit [Fintype ι] in
lemma total_allowed (x y : Sites d L) (hx : c x ∈ A) (hy : c y ∈ A) :
    total A ψ (fun Y g ω => allowed c A Y g ω x y) =
      ∑ r, exteriorPrice c A (fun η => ψ η r) x y hx hy := by
  simp only [total, allowed, dite_eq_left hx, dite_eq_left hy, exteriorPrice, sector]

omit [Fintype ι] in
lemma total_free (x y : Sites d L) (hx : c x ∈ A) (hy : c y ∈ A) :
    total A ψ (fun Y g ω => free c A Y g ω x y) =
      if c x = c y then ∑ r, exteriorPrice c A (fun η => ψ η r) x y hx hy else 0 := by
  rw [← total_allowed c A ψ x y hx hy]
  by_cases hc : c x = c y
  · simp only [free,hc,ite_true]
  · simp [total,free,hc]

lemma total_marked (x : Sites d L) :
    total A ψ (fun Y g ω => marked c A Y g ω x) =
      ∑ r, markPrice c A (fun η => ψ η r) x := rfl

lemma total_grad (hE : ∀ x, x ∈ Iᶜ ↔ c x ∈ A) (hL : 2^kc ∣ L) (ς : ℝ)
    (x y : Sites d L) :
    total A ψ (fun Y g ω => tex c A I ς kc Y g ω x y) ≤
      2 * total A ψ (fun Y g ω => whit c A I ς kc Y g ω x y) +
      648 * total A ψ (fun Y g ω => angle c A I ς kc Y g ω x y) := by
  unfold total
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun Y _ => ?_
  let g := sector (fun η => ψ η r) Y
  have h₁ := (int_whit c A Y g hE hL ς x y).const_mul (2:ℝ)
  have h₂ := (int_angle c A Y g hE hL ς x y).const_mul (648:ℝ)
  have h := integral_mono (int_tex c A Y g hE hL ς x y) (h₁.add h₂)
    (fun ω => tex_point c A Y g hL I ς ω x y)
  rw [integral_add' h₁ h₂, integral_const_mul, integral_const_mul] at h
  exact h

section Paths
omit [Fintype ι] [DecidableEq ι]

/-- Change the order of summation once per cost, without including
any zero-weight draw in the integrability hypotheses. -/
private lemma sum_total {α : Type} (U : Finset α) (a : α → ℝ)
    (T : Region d L → Sector d L → Labels d L A → α → ℝ)
    (h : ∀ Y g, IsHoleFamily Y g → ∀ z ∈ U, Integrable (fun ω => T Y g ω z) (μ d L A)) :
    (∑ z ∈ U, a z * total A ψ (fun Y g ω => T Y g ω z)) =
      total A ψ (fun Y g ω => ∑ z ∈ U, a z * T Y g ω z) := by
  unfold total
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Y _ => ?_
  have hi := h Y _ (sector_valid (fun η => ψ η r) Y)
  rw [integral_finsetSum _ (fun z hz => (hi z hz).const_mul (a z))]
  simp only [integral_const_mul]

private lemma total_three (k : ℝ)
    (B F M W : Region d L → Sector d L → Labels d L A → ℝ)
    (hi : ∀ Y g, IsHoleFamily Y g → Integrable (B Y g) (μ d L A) ∧
      Integrable (F Y g) (μ d L A) ∧ Integrable (M Y g) (μ d L A) ∧
      Integrable (W Y g) (μ d L A))
    (h : ∀ Y g, IsHoleFamily Y g → ∀ ω, B Y g ω ≤ k * (F Y g ω + M Y g ω + W Y g ω)) :
    total A ψ B ≤ k * (total A ψ F + total A ψ M + total A ψ W) := by
  unfold total
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun Y _ => ?_
  have hg := sector_valid (fun η => ψ η r) Y
  obtain ⟨hb,hf,hm,hw⟩ := hi Y _ hg
  have hh := integral_mono hb (((hf.add hm).add hw).const_mul k) (h Y _ hg)
  rw [integral_const_mul, integral_add' (hf.add hm) hw, integral_add' hf hm] at hh
  exact hh

end Paths

theorem integrated_paths (hE : ∀ x, x ∈ Iᶜ ↔ c x ∈ A)
    (hl : 5 ≤ l) (hp : IsCellPartition d l c A) (hsp : Paths.HasWallSpacing l (cross c))
    (hL : 2^kc ∣ L) (hL2 : 2 ≤ L) (hς : 0 < ς) (hs : ς ≤ 1/6)
    (hI : I.Nonempty) {U : Region d L} (hu : U ⊆ Iᶜ) :
    let near := withinWhitney d ς kc I (pathConst d) U
    ∑ e ∈ bonds d L U, total A ψ (fun Y g ω => whit c A I ς kc Y g ω e.1 e.2) ≤
      pathConst d *
        ((∑ e ∈ (bonds d L Iᶜ).filter (fun e => near e.1 ∧ near e.2),
            total A ψ (fun Y g ω => free c A Y g ω e.1 e.2)) +
          (∑ x ∈ Iᶜ.filter near, (1 / whitneyScale ς kc I x) *
            total A ψ (fun Y g ω => marked c A Y g ω x)) +
          (∑ e ∈ (bonds d L Iᶜ).filter (fun e => cross c e.1 e.2 ∧ near e.1),
            (1 / whitneyScale ς kc I e.1 + 1 / (l : ℝ)) *
              total A ψ (fun Y g ω => allowed c A Y g ω e.1 e.2))) := by
  classical
  intro near
  let B := bonds d L U
  let F := (bonds d L Iᶜ).filter (fun e => near e.1 ∧ near e.2)
  let M := Iᶜ.filter near
  let W := (bonds d L Iᶜ).filter (fun e => cross c e.1 e.2 ∧ near e.1)
  let a (x) := 1 / whitneyScale ς kc I x
  let b (e : Sites d L × Sites d L) := a e.1 + 1 / (l : ℝ)
  have hb := sum_total A ψ B (fun _ => 1) (fun Y g ω e => whit c A I ς kc Y g ω e.1 e.2)
    (fun Y g _ e _ => int_whit c A Y g hE hL ς e.1 e.2)
  have hf := sum_total A ψ F (fun _ => 1) (fun Y g ω e => free c A Y g ω e.1 e.2)
    (fun Y g hg e he => int_free c A Y g hg hl hp e.1 e.2
      (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2)
  have hm := sum_total A ψ M a (fun Y g ω x => marked c A Y g ω x)
    (fun Y g _ x _ => int_marked c A Y g hl hp x)
  have hw := sum_total A ψ W b (fun Y g ω e => allowed c A Y g ω e.1 e.2)
    (fun Y g hg e he => int_allowed c A Y g hg hl hp e.1 e.2
      (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2)
  simp only [one_mul] at hb hf
  rw [hb,hf,hm,hw]
  refine total_three A ψ _ _ _ _ _ ?_ ?_
  · intro Y g hg
    refine ⟨integrable_finsetSum _ fun e _ => int_whit c A Y g hE hL ς e.1 e.2,
      integrable_finsetSum _ fun e he => int_free c A Y g hg hl hp e.1 e.2
        (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2,
      integrable_finsetSum _ fun x _ => (int_marked c A Y g hl hp x).const_mul (a x),
      integrable_finsetSum _ fun e he => (int_allowed c A Y g hg hl hp e.1 e.2
        (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2).const_mul (b e)⟩
  · intro Y g hg ω
    refine paths hL hL2 (by omega : 1 ≤ l) hς hs hI hu (stopped c A Y ω) (cross c)
      hsp (field c A Y g ω) (fun x _ => field_stopped c A Y g hg ω x)
      (free c A Y g ω) (marked c A Y g ω) (allowed c A Y g ω)
      (free_nn c A Y g ω) (marked_nn c A Y g ω) (allowed_nn c A Y g ω) ?_ ?_ ?_
    · rintro e ⟨⟨hx,hy,_,hsx,hsy⟩,he⟩
      rw [free, ite_eq_left (show c e.1 = c e.2 from not_not.mp he)]
      exact (field_allowed c A Y g ω ((hE _).mp hx) ((hE _).mp hy) hsx hsy).le
    · exact fun x hx => (field_marked c A Y g ω hE x hx).le
    · rintro e ⟨⟨hx,hy,_,hsx,hsy⟩,_⟩
      exact (field_allowed c A Y g ω ((hE _).mp hx) ((hE _).mp hy) hsx hsy).le

end WeakExchange.CrudeApply
