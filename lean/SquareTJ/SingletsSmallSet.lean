-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.SingletsMove
import Mathlib

/-!
# Lemma 4.4 (`h:lem:smallset`): small sets, with an extra term

Given a cell `D = [0, L₁) × [0, L₂)` (`3 ≤ l ≤ L₁, L₂ ≤ 2 l`), an arbitrary function
`g : LabelVertex L₁ L₂ → ℂ` with the edge energy `labelEdgeKin g = ∑_{(v,w) edge} ‖g w - g v‖²`,
the means `a_{B'}(s) = |D \ (B' ∪ {s})|⁻¹ ∑_{x ∉ B' ∪ {s}} g (x, insert s B')`, and small sets
`N(B') ⊆ D \ B'`, `N*(z, B̃) ⊆ D` with `|N*(z, B̃)| ≤ ϑ₁ |D|` (`l⁻² ≤ ϑ₁ ≤ 1`).

Proved here (`lemma_4_4_smallset`):
`∑_{B'} (1 / |D|) ∑_{s ∈ N(B')} ∑_{s' ∈ D \ B'} ‖a_{B'}(s) - a_{B'}(s')‖²`
`≤ C ϑ₁^{1/2} l² labelEdgeKin g + C l⁻⁶ ∑_B |B| ∑_{x ∉ B} ‖g (x, B)‖²`.

Hypotheses: `4 (|B'| + 1) ≤ |D|` for the sets `B'` in the sum, and a family of paths as in
Lemma 4.3 with `N(B') ⊆ N*(v)` at every vertex `v` of the paths for `B'`.

Missing from the printed lemma: the second term on the right side does not occur there. The paper
bounds it by the kinetic energy with `[I]`, Lem. 3.4, and Lemma 4.2, and this step is not proved
here. Also `labelEdgeKin g` is not compared with the kinetic energy `k_D` of a state.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.SingletsSmallSet

open SquareTJ.SingletsInside SquareTJ.SingletsMove Classical
open scoped BigOperators

/-- Directed label-graph edge energy `k_graph(g)` (sum over all adjacent label-graph edges
`(v, w)` of `‖g w - g v‖²`, counting each directed edge). -/
def labelEdgeKin {L₁ L₂ : ℕ} (g : LabelVertex L₁ L₂ → ℂ) : ℝ :=
  ∑ v : LabelVertex L₁ L₂, ∑ w : LabelVertex L₁ L₂,
    if LabelEdge v w then ‖g w - g v‖ ^ 2 else 0

/-- Cell mean `a_{B'}(s)` of `g(x, B' ∪ {s})` over `x ∈ D \ (B' ∪ {s})`. -/
def cellMean {L₁ L₂ : ℕ} (g : LabelVertex L₁ L₂ → ℂ)
    (B' : Finset (CellPt L₁ L₂)) (s : CellPt L₁ L₂) : ℂ :=
  let S := Finset.univ \ insert s B'
  (1 / (S.card : ℂ)) * ∑ x ∈ S, g (x, insert s B')

/-- 2D lattice inverse-distance sum bound over a subset `S ⊆ D`:
`∑_{s ∈ S} 1 / (1 + cellDist z s) ≤ C * √|S|`. -/
theorem sum_inv_cellDist_le_sqrt_card {L₁ L₂ : ℕ} (z : CellPt L₁ L₂)
    (S : Finset (CellPt L₁ L₂)) :
    ∑ s ∈ S, (1 : ℝ) / (1 + (cellDist z s : ℝ)) ≤ 16 * Real.sqrt (S.card : ℝ) := by
  by_cases hS : S.card = 0
  · rw [Finset.card_eq_zero.mp hS]; simp
  have hSpos : 1 ≤ S.card := Nat.pos_of_ne_zero hS
  let r : ℕ := Nat.sqrt S.card
  have hr_ge : Real.sqrt (S.card : ℝ) ≤ (r : ℝ) + 1 := by
    have h1 : S.card < (r + 1) * (r + 1) := Nat.lt_succ_sqrt S.card
    have h2 : (S.card : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := by
      have : (S.card : ℝ) < (((r + 1) * (r + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr h1
      push_cast at this; nlinarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, h2⟩
  have hr_le : (r : ℝ) ≤ Real.sqrt (S.card : ℝ) := by
    have h1 : r * r ≤ S.card := Nat.sqrt_le S.card
    have h2 : (r : ℝ) ^ 2 ≤ (S.card : ℝ) := by
      have : ((r * r : ℕ) : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr h1
      push_cast at this; nlinarith
    exact Real.le_sqrt_of_sq_le h2
  -- Bound shell cardinality: `|{s ∈ S | cellDist z s = k}| ≤ 8 * k + 4`
  have hshell_card : ∀ k : ℕ, ((S.filter fun s => cellDist z s = k).card : ℝ) ≤ 8 * (k : ℝ) + 4 := by
    intro k
    by_cases hk : k = 0
    · subst hk
      have hsub : (S.filter fun s => cellDist z s = 0) ⊆ {z} := by
        intro s hs
        have h0 : cellDist z s = 0 := (Finset.mem_filter.mp hs).2
        unfold cellDist at h0
        have h1 : Int.natAbs ((z.1.val : ℤ) - (s.1.val : ℤ)) = 0 := by omega
        have h2 : Int.natAbs ((z.2.val : ℤ) - (s.2.val : ℤ)) = 0 := by omega
        simp only [Finset.mem_singleton]
        ext <;> omega
      have hle := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at hle
      have : ((S.filter fun s => cellDist z s = 0).card : ℝ) ≤ 1 := by exact_mod_cast hle
      linarith
    · let f : CellPt L₁ L₂ → ℤ × ℤ := fun s =>
        ((s.1.val : ℤ) - (z.1.val : ℤ), (s.2.val : ℤ) - (z.2.val : ℤ))
      have hinj : Function.Injective f := by
        intro a b hab
        simp only [f, Prod.mk.injEq, sub_left_inj] at hab
        ext
        · exact Int.ofNat.inj hab.1
        · exact Int.ofNat.inj hab.2
      let B : Finset ℤ := Finset.Icc (-(k : ℤ)) (k : ℤ)
      let rim : Finset (ℤ × ℤ) :=
        ({(k : ℤ), -(k : ℤ)} ×ˢ B) ∪ (B ×ˢ {(k : ℤ), -(k : ℤ)})
      have himg : (S.filter fun s => cellDist z s = k).image f ⊆ rim := by
        intro p hp
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
        have hd := (Finset.mem_filter.mp hs).2
        simp only [cellDist] at hd
        set dx : ℤ := (s.1.val : ℤ) - (z.1.val : ℤ)
        set dy : ℤ := (s.2.val : ℤ) - (z.2.val : ℤ)
        have hdx_abs : dx.natAbs = Int.natAbs ((z.1.val : ℤ) - (s.1.val : ℤ)) := by
          have : (z.1.val : ℤ) - (s.1.val : ℤ) = -dx := by dsimp only [dx]; ring
          rw [this, Int.natAbs_neg]
        have hdy_abs : dy.natAbs = Int.natAbs ((z.2.val : ℤ) - (s.2.val : ℤ)) := by
          have : (z.2.val : ℤ) - (s.2.val : ℤ) = -dy := by dsimp only [dy]; ring
          rw [this, Int.natAbs_neg]
        have hdx_le : dx.natAbs ≤ k := by omega
        have hdy_le : dy.natAbs ≤ k := by omega
        have hdx_mem : dx ∈ B := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hdy_mem : dy ∈ B := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rcases max_choice dx.natAbs dy.natAbs with hmax | hmax
        · have hkx : dx.natAbs = k := by omega
          have hdx_eq : dx = (k : ℤ) ∨ dx = -(k : ℤ) := by omega
          refine Finset.mem_union_left _ (Finset.mem_product.mpr ⟨?_, hdy_mem⟩)
          change dx ∈ ({(k : ℤ), -(k : ℤ)} : Finset ℤ)
          rcases hdx_eq with h | h <;> simp [h]
        · have hky : dy.natAbs = k := by omega
          have hdy_eq : dy = (k : ℤ) ∨ dy = -(k : ℤ) := by omega
          refine Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hdx_mem, ?_⟩)
          change dy ∈ ({(k : ℤ), -(k : ℤ)} : Finset ℤ)
          rcases hdy_eq with h | h <;> simp [h]
      have hBcard : B.card = 2 * k + 1 := by
        dsimp only [B]; rw [Int.card_Icc]; omega
      have hrim_card : rim.card ≤ 4 * (2 * k + 1) := by
        calc rim.card
            ≤ ({(k : ℤ), -(k : ℤ)} ×ˢ B).card + (B ×ˢ {(k : ℤ), -(k : ℤ)}).card :=
              Finset.card_union_le _ _
          _ ≤ 2 * B.card + B.card * 2 := by
              rw [Finset.card_product, Finset.card_product]
              have h2 : ({(k : ℤ), -(k : ℤ)} : Finset ℤ).card ≤ 2 := Finset.card_le_two
              nlinarith
          _ = 4 * (2 * k + 1) := by rw [hBcard]; ring
      have hcard_le : (S.filter fun s => cellDist z s = k).card ≤ 4 * (2 * k + 1) := by
        rw [← Finset.card_image_of_injective _ hinj]
        exact (Finset.card_le_card himg).trans hrim_card
      have hcast : ((S.filter fun s => cellDist z s = k).card : ℝ) ≤ ((4 * (2 * k + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hcard_le
      push_cast at hcast; linarith
  -- Split `S` into `cellDist z s < r` and `r ≤ cellDist z s`
  rw [← Finset.sum_filter_add_sum_filter_not S (fun s => cellDist z s < r)]
  have hin : ∑ s ∈ S.filter (fun s => cellDist z s < r), (1 : ℝ) / (1 + (cellDist z s : ℝ)) ≤
      8 * (r : ℝ) := by
    have hpart : S.filter (fun s => cellDist z s < r) =
        (Finset.range r).biUnion (fun k => S.filter fun s => cellDist z s = k) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      exact ⟨fun h => ⟨cellDist z s, h.2, h.1, rfl⟩, fun ⟨k, hk, hs, heq⟩ => ⟨hs, heq ▸ hk⟩⟩
    rw [hpart, Finset.sum_biUnion]
    · calc ∑ k ∈ Finset.range r, ∑ s ∈ S.filter (fun s => cellDist z s = k),
              (1 : ℝ) / (1 + (cellDist z s : ℝ))
          = ∑ k ∈ Finset.range r, ((S.filter fun s => cellDist z s = k).card : ℝ) *
              ((1 : ℝ) / (1 + (k : ℝ))) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            calc ∑ s ∈ S.filter (fun s => cellDist z s = k), (1 : ℝ) / (1 + (cellDist z s : ℝ))
                = ∑ _s ∈ S.filter (fun s => cellDist z s = k), (1 : ℝ) / (1 + (k : ℝ)) :=
                  Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2]
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range r, (8 : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have h1k : (0 : ℝ) < 1 + (k : ℝ) := by positivity
            rw [mul_one_div, div_le_iff₀ h1k]
            linarith [hshell_card k]
        _ = 8 * (r : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      exact hne ((Finset.mem_filter.mp hs₁).2.symm.trans (Finset.mem_filter.mp hs₂).2)
  have hout : ∑ s ∈ S.filter (fun s => ¬cellDist z s < r), (1 : ℝ) / (1 + (cellDist z s : ℝ)) ≤
      Real.sqrt (S.card : ℝ) := by
    have hsqrt_pos : 0 < Real.sqrt (S.card : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hSpos)
    calc ∑ s ∈ S.filter (fun s => ¬cellDist z s < r), (1 : ℝ) / (1 + (cellDist z s : ℝ))
        ≤ ∑ _s ∈ S.filter (fun s => ¬cellDist z s < r), (1 : ℝ) / Real.sqrt (S.card : ℝ) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hge : r ≤ cellDist z s := Nat.le_of_not_lt (Finset.mem_filter.mp hs).2
          have hgeR : Real.sqrt (S.card : ℝ) ≤ 1 + (cellDist z s : ℝ) := by
            have : (r : ℝ) ≤ (cellDist z s : ℝ) := Nat.cast_le.mpr hge
            linarith [hr_ge]
          exact one_div_le_one_div_of_le hsqrt_pos hgeR
      _ = ((S.filter fun s => ¬cellDist z s < r).card : ℝ) / Real.sqrt (S.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (S.card : ℝ) / Real.sqrt (S.card : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) hsqrt_pos.le
      _ = Real.sqrt (S.card : ℝ) := by
          rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt (Nat.cast_nonneg _)]
  linarith [hin, hout, hr_le, Real.sqrt_nonneg (S.card : ℝ)]

private lemma norm_add_sq_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  nlinarith [norm_add_le a b, norm_nonneg (a + b), norm_nonneg a, norm_nonneg b,
    sq_nonneg (‖a‖ - ‖b‖)]

private lemma norm_sub_sq_le (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_sq_le a (-b)

private lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2 := by
  have h : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2) - 2 * (∑ i ∈ s, a i) ^ 2 := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 =
        (s.card : ℝ) * (a i) ^ 2 - 2 * a i * (∑ j ∈ s, a j) + ∑ j ∈ s, (a j) ^ 2 := by
      intro i _
      have hterm : ∀ j ∈ s, (a i - a j) ^ 2 = (a i) ^ 2 - 2 * a i * a j + (a j) ^ 2 :=
        fun j _ => by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ s, 2 * a i * (∑ j ∈ s, a j) = 2 * (∑ i ∈ s, a i) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [h2]; ring
  linarith

private lemma norm_sum_sq_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖ := norm_sum_le s f
  have h2 : ‖∑ i ∈ s, f i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖) ^ 2 := by
    nlinarith [norm_nonneg (∑ i ∈ s, f i)]
  exact h2.trans (sq_sum_le_card_mul_sum_sq' s (fun i => ‖f i‖))

private lemma card_univ_sdiff {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α) :
    (Finset.univ \ A).card + A.card = Fintype.card α := by
  have hdisj : Disjoint (Finset.univ \ A) A :=
    Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : (Finset.univ \ A) ∪ A = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  rw [hunion, Finset.card_univ]

private lemma card_insert_eq {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (ha : a ∉ s) :
    (insert a s).card = s.card + 1 := by
  rw [Finset.card_eq_sum_ones, Finset.sum_insert ha, ← Finset.card_eq_sum_ones, add_comm]

private lemma list_split_of_mem {α : Type*} {x : α} :
    ∀ {l : List α}, x ∈ l → ∃ l₁ l₂ : List α, l = l₁ ++ x :: l₂
  | [], h => by simp at h
  | a :: t, h => by
    rcases List.mem_cons.mp h with rfl | ht
    · exact ⟨[], t, rfl⟩
    · obtain ⟨l₁, l₂, rfl⟩ := list_split_of_mem ht
      exact ⟨a :: l₁, l₂, rfl⟩

private lemma list_nodup_of_append_right {α : Type*} :
    ∀ {l₁ l₂ : List α}, (l₁ ++ l₂).Nodup → l₂.Nodup
  | [], _, h => h
  | _ :: _, _, h => list_nodup_of_append_right (List.nodup_cons.mp h).2

private lemma list_map_sum_eq_toFinset_sum {α : Type*} [DecidableEq α] (f : α → ℝ) :
    ∀ {l : List α}, l.Nodup → (l.map f).sum = ∑ a ∈ l.toFinset, f a
  | [], _ => by simp
  | a :: t, h => by
    rw [List.nodup_cons] at h
    have ha : a ∉ t.toFinset := by simpa using h.1
    rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert ha,
      list_map_sum_eq_toFinset_sum f h.2]

private lemma list_toFinset_card_eq_length {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l.Nodup → l.toFinset.card = l.length
  | [], _ => by simp
  | a :: t, h => by
    rw [List.nodup_cons] at h
    have ha : a ∉ t.toFinset := by simpa using h.1
    rw [List.toFinset_cons, card_insert_eq ha, List.length_cons,
      list_toFinset_card_eq_length h.2]

private lemma mem_left_of_mem_pathEdges {α : Type*} :
    ∀ {l : List α} {e : α × α}, e ∈ pathEdges l → e.1 ∈ l
  | [], _, h => by simp [pathEdges] at h
  | [_], _, h => by simp [pathEdges] at h
  | a :: b :: rest, e, h => by
    simp only [pathEdges, List.mem_cons] at h
    rcases h with rfl | h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (mem_left_of_mem_pathEdges h')

private lemma pathEdges_nodup {α : Type*} :
    ∀ {l : List α}, l.Nodup → (pathEdges l).Nodup
  | [], _ => by simp [pathEdges]
  | [_], _ => by simp [pathEdges]
  | a :: b :: rest, h => by
    rw [List.nodup_cons] at h
    simp only [pathEdges]
    exact List.nodup_cons.mpr ⟨fun hmem => h.1 (mem_left_of_mem_pathEdges hmem),
      pathEdges_nodup h.2⟩

private lemma path_edges_props {L₁ L₂ : ℕ} :
    ∀ (p : List (LabelVertex L₁ L₂)) (v w : LabelVertex L₁ L₂),
      IsLabelPath v w p →
      ∀ e ∈ pathEdges p, LabelEdge e.1 e.2 ∧ e.1 ∈ p ∧ e.2 ∈ p
  | [], _, _, _, _, he => by simp [pathEdges] at he
  | [_], _, _, _, _, he => by simp [pathEdges] at he
  | u₁ :: u₂ :: rest, v, w, h, e, he => by
    rcases h with ⟨_, hedge, hrest⟩
    simp only [pathEdges, List.mem_cons] at he
    rcases he with rfl | he'
    · exact ⟨hedge, by simp, by simp⟩
    · obtain ⟨hl, hm1, hm2⟩ := path_edges_props (u₂ :: rest) u₂ w hrest e he'
      exact ⟨hl, List.mem_cons_of_mem _ hm1, List.mem_cons_of_mem _ hm2⟩

private lemma isLabelPath_head_eq {L₁ L₂ : ℕ} :
    ∀ (u : LabelVertex L₁ L₂) (rest : List (LabelVertex L₁ L₂)) (v w : LabelVertex L₁ L₂),
      IsLabelPath v w (u :: rest) → v = u
  | _, [], _, _, h => h.1
  | _, _ :: _, _, _, h => h.1

private lemma isLabelPath_suffix {L₁ L₂ : ℕ} :
    ∀ (l₁ : List (LabelVertex L₁ L₂)) (x w : LabelVertex L₁ L₂)
      (l₂ : List (LabelVertex L₁ L₂)) (v : LabelVertex L₁ L₂),
      IsLabelPath v w (l₁ ++ x :: l₂) →
      IsLabelPath x w (x :: l₂) ∧
      (pathEdges (x :: l₂)).length ≤ (pathEdges (l₁ ++ x :: l₂)).length ∧
      ∀ e ∈ pathEdges (x :: l₂), e ∈ pathEdges (l₁ ++ x :: l₂)
  | [], x, w, l₂, v, h => by
    have hvx : v = x := isLabelPath_head_eq x l₂ v w h
    subst hvx
    exact ⟨h, le_rfl, fun _ he => he⟩
  | y :: l₁', x, w, l₂, v, h => by
    change IsLabelPath v w (y :: (l₁' ++ x :: l₂)) at h
    cases h' : l₁' ++ x :: l₂ with
    | nil => simp at h'
    | cons z zs =>
      rw [h'] at h
      rcases h with ⟨_, _, hrest⟩
      rw [← h'] at hrest
      obtain ⟨hp, hlen, hsub⟩ := isLabelPath_suffix l₁' x w l₂ z hrest
      refine ⟨hp, ?_, ?_⟩
      · change (pathEdges (x :: l₂)).length ≤ (pathEdges (y :: (l₁' ++ x :: l₂))).length
        rw [h']
        simp only [pathEdges, List.length_cons]
        rw [← h']
        omega
      · intro e he
        change e ∈ pathEdges (y :: (l₁' ++ x :: l₂))
        rw [h']
        simp only [pathEdges, List.mem_cons]
        right
        rw [← h']
        exact hsub e he

private lemma exists_nodup_labelPath {L₁ L₂ : ℕ} :
    ∀ (p : List (LabelVertex L₁ L₂)) (v w : LabelVertex L₁ L₂),
      IsLabelPath v w p →
      ∃ p' : List (LabelVertex L₁ L₂),
        p' ≠ [] ∧ IsLabelPath v w p' ∧ p'.Nodup ∧
        (pathEdges p').length ≤ (pathEdges p).length ∧
        ∀ e ∈ pathEdges p', e ∈ pathEdges p
  | [], v, w, h => by
    refine ⟨[v], by simp, ⟨rfl, h⟩, by simp, by simp [pathEdges],
      fun _ he => by simp [pathEdges] at he⟩
  | [u], _, _, h => by
    refine ⟨[u], by simp, h, by simp, le_rfl, fun _ he => he⟩
  | u₁ :: u₂ :: rest, v, w, h => by
    rcases h with ⟨rfl, hedge, hrest⟩
    obtain ⟨q, hq_ne, hq_path, hq_nodup, hq_len, hq_sub⟩ :=
      exists_nodup_labelPath (u₂ :: rest) u₂ w hrest
    cases q with
    | nil => exact absurd rfl hq_ne
    | cons q₀ qrest =>
      have hq0 : u₂ = q₀ := isLabelPath_head_eq q₀ qrest u₂ w hq_path
      subst hq0
      by_cases hu : v ∈ u₂ :: qrest
      · obtain ⟨l₁, l₂, heq⟩ := list_split_of_mem hu
        rw [heq] at hq_path hq_nodup hq_len hq_sub
        obtain ⟨hsuf_path, hsuf_len, hsuf_sub⟩ := isLabelPath_suffix l₁ v w l₂ u₂ hq_path
        refine ⟨v :: l₂, by simp, hsuf_path, list_nodup_of_append_right hq_nodup, ?_, ?_⟩
        · simp only [pathEdges, List.length_cons]
          omega
        · intro e he
          simp only [pathEdges, List.mem_cons]
          right
          exact hq_sub e (hsuf_sub e he)
      · refine ⟨v :: u₂ :: qrest, by simp, ⟨rfl, hedge, hq_path⟩,
          List.nodup_cons.mpr ⟨hu, hq_nodup⟩, ?_, ?_⟩
        · simp only [pathEdges, List.length_cons]
          omega
        · intro e he
          simp only [pathEdges, List.mem_cons] at he ⊢
          rcases he with rfl | he'
          · left; rfl
          · right; exact hq_sub e he'

private lemma norm_sub_le_pathEdges_sum {L₁ L₂ : ℕ} (g : LabelVertex L₁ L₂ → ℂ) :
    ∀ (p : List (LabelVertex L₁ L₂)) (v w : LabelVertex L₁ L₂),
      IsLabelPath v w p →
      ‖g w - g v‖ ≤ ((pathEdges p).map fun e => ‖g e.2 - g e.1‖).sum
  | [], v, w, h => by subst h; simp [pathEdges]
  | [u], v, w, h => by rcases h with ⟨rfl, rfl⟩; simp [pathEdges]
  | u₁ :: u₂ :: rest, v, w, h => by
    rcases h with ⟨rfl, _, hrest⟩
    have ih := norm_sub_le_pathEdges_sum g (u₂ :: rest) u₂ w hrest
    have htri : ‖g w - g v‖ ≤ ‖g u₂ - g v‖ + ‖g w - g u₂‖ := by
      calc ‖g w - g v‖ = ‖(g u₂ - g v) + (g w - g u₂)‖ := by congr 1; ring
        _ ≤ ‖g u₂ - g v‖ + ‖g w - g u₂‖ := norm_add_le _ _
    simp only [pathEdges, List.map_cons, List.sum_cons]
    linarith

private lemma norm_sub_sq_le_pathEdges_finset {L₁ L₂ : ℕ} (g : LabelVertex L₁ L₂ → ℂ)
    {v w : LabelVertex L₁ L₂} {p : List (LabelVertex L₁ L₂)} (hp : IsLabelPath v w p) :
    ‖g w - g v‖ ^ 2 ≤ ((pathEdges p).length : ℝ) *
      ∑ e ∈ (pathEdges p).toFinset, ‖g e.2 - g e.1‖ ^ 2 := by
  obtain ⟨p', _, hp'_path, hp'_nodup, hp'_len, hp'_sub⟩ := exists_nodup_labelPath p v w hp
  have hedge_nodup : (pathEdges p').Nodup := pathEdges_nodup hp'_nodup
  have h1 : ‖g w - g v‖ ≤ ∑ e ∈ (pathEdges p').toFinset, ‖g e.2 - g e.1‖ := by
    rw [← list_map_sum_eq_toFinset_sum _ hedge_nodup]
    exact norm_sub_le_pathEdges_sum g p' v w hp'_path
  have h2 : ‖g w - g v‖ ^ 2 ≤ ((pathEdges p').toFinset.card : ℝ) *
      ∑ e ∈ (pathEdges p').toFinset, ‖g e.2 - g e.1‖ ^ 2 := by
    have hsq : ‖g w - g v‖ ^ 2 ≤ (∑ e ∈ (pathEdges p').toFinset, ‖g e.2 - g e.1‖) ^ 2 := by
      nlinarith [norm_nonneg (g w - g v)]
    exact hsq.trans (sq_sum_le_card_mul_sum_sq' _ _)
  rw [list_toFinset_card_eq_length hedge_nodup] at h2
  have hsub : (pathEdges p').toFinset ⊆ (pathEdges p).toFinset := by
    intro e he
    exact List.mem_toFinset.mpr (hp'_sub e (List.mem_toFinset.mp he))
  have hsum_le : ∑ e ∈ (pathEdges p').toFinset, ‖g e.2 - g e.1‖ ^ 2 ≤
      ∑ e ∈ (pathEdges p).toFinset, ‖g e.2 - g e.1‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  have hlen_le : ((pathEdges p').length : ℝ) ≤ ((pathEdges p).length : ℝ) :=
    Nat.cast_le.mpr hp'_len
  have hnonneg : 0 ≤ ∑ e ∈ (pathEdges p').toFinset, ‖g e.2 - g e.1‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact h2.trans (mul_le_mul hlen_le hsum_le hnonneg (Nat.cast_nonneg _))

private lemma nearSeg_symm {L₁ L₂ : ℕ} {r : ℝ} {a b z : CellPt L₁ L₂}
    (h : NearSeg r a b z) : NearSeg r b a z := by
  rcases h with ⟨t, ht0, ht1, h1, h2⟩
  refine ⟨1 - t, by linarith, by linarith, ?_, ?_⟩
  · have e1 : (z.1.val : ℝ) - ((1 - (1 - t)) * (b.1.val : ℝ) + (1 - t) * (a.1.val : ℝ)) =
        (z.1.val : ℝ) - ((1 - t) * (a.1.val : ℝ) + t * (b.1.val : ℝ)) := by ring
    rw [e1]; exact h1
  · have e2 : (z.2.val : ℝ) - ((1 - (1 - t)) * (b.2.val : ℝ) + (1 - t) * (a.2.val : ℝ)) =
        (z.2.val : ℝ) - ((1 - t) * (a.2.val : ℝ) + t * (b.2.val : ℝ)) := by ring
    rw [e2]; exact h2

private lemma natAbs_sub_cast_eq_abs (m n : ℕ) :
    ((Int.natAbs ((m : ℤ) - (n : ℤ)) : ℕ) : ℝ) = |(m : ℝ) - (n : ℝ)| := by
  rcases le_total m n with h | h
  · have hmn : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h
    have h2 : Int.natAbs ((m : ℤ) - (n : ℤ)) = n - m := by omega
    rw [h2, abs_of_nonpos (by linarith), Nat.cast_sub h]; ring
  · have hnm : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr h
    have h2 : Int.natAbs ((m : ℤ) - (n : ℤ)) = m - n := by omega
    rw [h2, abs_of_nonneg (by linarith), Nat.cast_sub h]

private lemma card_fin_abs_sub_le {n : ℕ} (c W : ℝ) (hW : 0 ≤ W) (S : Finset (Fin n))
    (hS : ∀ y ∈ S, |(y.val : ℝ) - c| ≤ W) :
    (S.card : ℝ) ≤ 2 * W + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp; linarith
  · let ymin := S.min' hne
    let ymax := S.max' hne
    have hmin_mem : ymin ∈ S := Finset.min'_mem S hne
    have hmax_mem : ymax ∈ S := Finset.max'_mem S hne
    let f : Fin n → ℤ := fun y => (y.val : ℤ)
    have hinj : Function.Injective f := fun a b hab => Fin.ext (Int.ofNat.inj hab)
    have hsub : S.image f ⊆ Finset.Icc (ymin.val : ℤ) (ymax.val : ℤ) := by
      intro k hk
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
      have h1 : ymin.val ≤ y.val := Finset.min'_le S y hy
      have h2 : y.val ≤ ymax.val := Finset.le_max' S y hy
      dsimp only [f]
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hle_val : ymin.val ≤ ymax.val := Finset.min'_le S ymax hmax_mem
    have hIcc : (Finset.Icc (ymin.val : ℤ) (ymax.val : ℤ)).card = ymax.val + 1 - ymin.val := by
      rw [Int.card_Icc]; omega
    have hcard_le : S.card ≤ ymax.val + 1 - ymin.val := by
      rw [← Finset.card_image_of_injective S hinj]
      exact (Finset.card_le_card hsub).trans (le_of_eq hIcc)
    have hcard_real : (S.card : ℝ) ≤ (ymax.val : ℝ) - (ymin.val : ℝ) + 1 := by
      have h1 : (S.card : ℝ) ≤ ((ymax.val + 1 - ymin.val : ℕ) : ℝ) := Nat.cast_le.mpr hcard_le
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h1
      linarith
    have hmin_b : |(ymin.val : ℝ) - c| ≤ W := hS ymin hmin_mem
    have hmax_b : |(ymax.val : ℝ) - c| ≤ W := hS ymax hmax_mem
    rw [abs_le] at hmin_b hmax_b
    linarith

private lemma card_nearSeg_le_of_fst {L₁ L₂ : ℕ} {r : ℝ} (hr : 1 ≤ r)
    (a z : CellPt L₁ L₂) {d : ℕ}
    (hd_gt : 2 * r < (d : ℝ))
    (hd1 : |(z.1.val : ℝ) - (a.1.val : ℝ)| = (d : ℝ))
    (hd2 : |(z.2.val : ℝ) - (a.2.val : ℝ)| ≤ (d : ℝ)) :
    ((Finset.univ.filter fun b : CellPt L₁ L₂ => NearSeg r a b z).card : ℝ) ≤
      18 * r * ((max L₁ L₂ : ℕ) : ℝ) ^ 2 / (1 + (d : ℝ)) := by
  let M : ℕ := max L₁ L₂
  have hr0 : 0 ≤ r := by linarith
  have hL1M : (L₁ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_left L₁ L₂)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have h1d_pos : (0 : ℝ) < 1 + (d : ℝ) := by linarith
  let Δx : ℝ := (z.1.val : ℝ) - (a.1.val : ℝ)
  let Δy : ℝ := (z.2.val : ℝ) - (a.2.val : ℝ)
  have hΔx_abs : |Δx| = (d : ℝ) := hd1
  have hΔx_ne : Δx ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hΔx_abs
    linarith
  have hd_le_L1 : (d : ℝ) ≤ (L₁ : ℝ) := by
    rw [← hΔx_abs]
    have hz1 : (z.1.val : ℝ) ≤ (L₁ : ℝ) := Nat.cast_le.mpr z.1.isLt.le
    have ha1 : (a.1.val : ℝ) ≤ (L₁ : ℝ) := Nat.cast_le.mpr a.1.isLt.le
    exact abs_le.mpr ⟨by dsimp only [Δx]; linarith [Nat.cast_nonneg (α := ℝ) z.1.val],
      by dsimp only [Δx]; linarith [Nat.cast_nonneg (α := ℝ) a.1.val]⟩
  have hd_le_M : (d : ℝ) ≤ (M : ℝ) := hd_le_L1.trans hL1M
  have hcard_sum : ((Finset.univ.filter fun b : CellPt L₁ L₂ => NearSeg r a b z).card : ℝ) =
      ∑ b₁ : Fin L₁, ((Finset.univ.filter fun b₂ : Fin L₂ => NearSeg r a (b₁, b₂) z).card : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  rw [hcard_sum]
  have hslice : ∀ b₁ : Fin L₁,
      ((Finset.univ.filter fun b₂ : Fin L₂ => NearSeg r a (b₁, b₂) z).card : ℝ) ≤
        2 * (4 * r * (M : ℝ) / (d : ℝ)) + 1 := by
    intro b₁
    let ux : ℝ := (b₁.val : ℝ) - (a.1.val : ℝ)
    let c : ℝ := (a.2.val : ℝ) + (Δy / Δx) * ux
    have hW_nonneg : 0 ≤ 4 * r * (M : ℝ) / (d : ℝ) := by positivity
    refine card_fin_abs_sub_le c (4 * r * (M : ℝ) / (d : ℝ)) hW_nonneg _ ?_
    intro b₂ hb₂
    have hns : NearSeg r a (b₁, b₂) z := (Finset.mem_filter.mp hb₂).2
    rcases hns with ⟨t, ht0, _, h1, h2⟩
    let uy : ℝ := (b₂.val : ℝ) - (a.2.val : ℝ)
    have h1' : |Δx - t * ux| ≤ r := by
      have : Δx - t * ux = (z.1.val : ℝ) - ((1 - t) * (a.1.val : ℝ) + t * (b₁.val : ℝ)) := by
        dsimp only [Δx, ux]; ring
      rw [this]; exact h1
    have h2' : |Δy - t * uy| ≤ r := by
      have : Δy - t * uy = (z.2.val : ℝ) - ((1 - t) * (a.2.val : ℝ) + t * (b₂.val : ℝ)) := by
        dsimp only [Δy, uy]; ring
      rw [this]; exact h2
    have htx : (d : ℝ) / 2 ≤ t * |ux| := by
      have h1'' := abs_le.mp h1'
      have hux_abs : -|ux| ≤ ux ∧ ux ≤ |ux| := abs_le.mp le_rfl
      rcases le_or_gt 0 Δx with h | h
      · rw [abs_of_nonneg h] at hΔx_abs
        nlinarith
      · rw [abs_of_neg h] at hΔx_abs
        nlinarith
    have hcross_eq : t * (Δx * uy - Δy * ux) = Δy * (Δx - t * ux) - Δx * (Δy - t * uy) := by ring
    have hcross_le : t * |Δx * uy - Δy * ux| ≤ 2 * (d : ℝ) * r := by
      have ha : |Δy * (Δx - t * ux)| ≤ (d : ℝ) * r := by
        rw [abs_mul]
        exact mul_le_mul hd2 h1' (abs_nonneg _) (Nat.cast_nonneg _)
      have hb : |Δx * (Δy - t * uy)| ≤ (d : ℝ) * r := by
        rw [abs_mul, hΔx_abs]
        exact mul_le_mul_of_nonneg_left h2' (Nat.cast_nonneg _)
      rw [abs_le] at ha hb
      have habs : |t * (Δx * uy - Δy * ux)| ≤ 2 * (d : ℝ) * r := by
        rw [hcross_eq]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rwa [abs_mul, abs_of_nonneg ht0] at habs
    have hdet : |Δx * uy - Δy * ux| ≤ 4 * r * |ux| := by
      have hmul1 : (d : ℝ) / 2 * |Δx * uy - Δy * ux| ≤ (t * |ux|) * |Δx * uy - Δy * ux| :=
        mul_le_mul_of_nonneg_right htx (abs_nonneg _)
      have hmul2 : |ux| * (t * |Δx * uy - Δy * ux|) ≤ |ux| * (2 * (d : ℝ) * r) :=
        mul_le_mul_of_nonneg_left hcross_le (abs_nonneg _)
      have hassoc : (t * |ux|) * |Δx * uy - Δy * ux| = |ux| * (t * |Δx * uy - Δy * ux|) := by ring
      have hcomb : (d : ℝ) / 2 * |Δx * uy - Δy * ux| ≤ (d : ℝ) * (2 * r * |ux|) := by
        linarith [hmul1, hmul2, hassoc,
          show |ux| * (2 * (d : ℝ) * r) = (d : ℝ) * (2 * r * |ux|) by ring]
      nlinarith
    have hux_le : |ux| ≤ (M : ℝ) := by
      have hb1 : (b₁.val : ℝ) ≤ (L₁ : ℝ) := Nat.cast_le.mpr b₁.isLt.le
      have ha1 : (a.1.val : ℝ) ≤ (L₁ : ℝ) := Nat.cast_le.mpr a.1.isLt.le
      exact (abs_le.mpr ⟨by dsimp only [ux]; linarith [Nat.cast_nonneg (α := ℝ) b₁.val],
        by dsimp only [ux]; linarith [Nat.cast_nonneg (α := ℝ) a.1.val]⟩).trans hL1M
    have hdet_M : |Δx * uy - Δy * ux| ≤ 4 * r * (M : ℝ) :=
      hdet.trans (mul_le_mul_of_nonneg_left hux_le (by linarith))
    have hfactor : Δx * uy - Δy * ux = Δx * ((b₂.val : ℝ) - c) := by
      dsimp only [c, uy]
      field_simp [hΔx_ne]
      ring
    rw [hfactor, abs_mul, hΔx_abs] at hdet_M
    exact (le_div_iff₀ hd_pos).mpr (by rw [mul_comm]; exact hdet_M)
  calc ∑ b₁ : Fin L₁, ((Finset.univ.filter fun b₂ : Fin L₂ => NearSeg r a (b₁, b₂) z).card : ℝ)
      ≤ ∑ _b₁ : Fin L₁, (2 * (4 * r * (M : ℝ) / (d : ℝ)) + 1) :=
        Finset.sum_le_sum fun b₁ _ => hslice b₁
    _ = (L₁ : ℝ) * (8 * r * (M : ℝ) / (d : ℝ) + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ (M : ℝ) * (9 * r * (M : ℝ) / (d : ℝ)) := by
        have h1_le : (1 : ℝ) ≤ r * (M : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ hd_pos]
          nlinarith
        have hpos : 0 ≤ 8 * r * (M : ℝ) / (d : ℝ) + 1 := by positivity
        have hstep : 8 * r * (M : ℝ) / (d : ℝ) + 1 ≤ 9 * r * (M : ℝ) / (d : ℝ) := by
          have h8 : 8 * r * (M : ℝ) / (d : ℝ) = 8 * (r * (M : ℝ) / (d : ℝ)) := by ring
          have h9 : 9 * r * (M : ℝ) / (d : ℝ) = 9 * (r * (M : ℝ) / (d : ℝ)) := by ring
          linarith
        exact mul_le_mul hL1M hstep hpos (Nat.cast_nonneg _)
    _ = 9 * r * (M : ℝ) ^ 2 / (d : ℝ) := by ring
    _ ≤ 18 * r * (M : ℝ) ^ 2 / (1 + (d : ℝ)) := by
        rw [div_le_div_iff₀ hd_pos h1d_pos]
        have hrm : 0 ≤ 9 * r * (M : ℝ) ^ 2 := by positivity
        nlinarith

private lemma card_nearSeg_le {L₁ L₂ : ℕ} {r : ℝ} (hr : 1 ≤ r) (a z : CellPt L₁ L₂) :
    ((Finset.univ.filter fun b : CellPt L₁ L₂ => NearSeg r a b z).card : ℝ) ≤
      18 * r * ((max L₁ L₂ : ℕ) : ℝ) ^ 2 / (1 + (cellDist z a : ℝ)) := by
  let d : ℕ := cellDist z a
  let M : ℕ := max L₁ L₂
  have h1d_pos : (0 : ℝ) < 1 + (d : ℝ) := by positivity
  by_cases hsmall : (d : ℝ) ≤ 2 * r
  · have hcard : ((Finset.univ.filter fun b : CellPt L₁ L₂ => NearSeg r a b z).card : ℝ) ≤
        ((M : ℝ) ^ 2) := by
      have h1 : (Finset.univ.filter fun b : CellPt L₁ L₂ => NearSeg r a b z).card ≤ L₁ * L₂ := by
        calc (Finset.univ.filter fun b : CellPt L₁ L₂ => NearSeg r a b z).card
            ≤ (Finset.univ : Finset (CellPt L₁ L₂)).card := Finset.card_filter_le _ _
          _ = L₁ * L₂ := by simp only [CellPt, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      have h2 : L₁ * L₂ ≤ M * M := Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
      have h3 : ((L₁ * L₂ : ℕ) : ℝ) ≤ ((M * M : ℕ) : ℝ) := Nat.cast_le.mpr h2
      have h4 : ((Finset.univ.filter fun b : CellPt L₁ L₂ => NearSeg r a b z).card : ℝ) ≤
          ((L₁ * L₂ : ℕ) : ℝ) := Nat.cast_le.mpr h1
      push_cast at h3 h4
      linarith [show (M : ℝ) ^ 2 = (M : ℝ) * (M : ℝ) by ring]
    rw [le_div_iff₀ h1d_pos]
    have hMsq : 0 ≤ (M : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  · push_neg at hsmall
    have hdx_eq : ((Int.natAbs ((z.1.val : ℤ) - (a.1.val : ℤ)) : ℕ) : ℝ) =
        |(z.1.val : ℝ) - (a.1.val : ℝ)| := natAbs_sub_cast_eq_abs z.1.val a.1.val
    have hdy_eq : ((Int.natAbs ((z.2.val : ℤ) - (a.2.val : ℤ)) : ℕ) : ℝ) =
        |(z.2.val : ℝ) - (a.2.val : ℝ)| := natAbs_sub_cast_eq_abs z.2.val a.2.val
    rcases max_choice (Int.natAbs ((z.1.val : ℤ) - (a.1.val : ℤ)))
        (Int.natAbs ((z.2.val : ℤ) - (a.2.val : ℤ))) with hmax | hmax
    · have hd1 : |(z.1.val : ℝ) - (a.1.val : ℝ)| = (d : ℝ) := by
        rw [← hdx_eq]; dsimp only [d, cellDist]; rw [hmax]
      have hd2 : |(z.2.val : ℝ) - (a.2.val : ℝ)| ≤ (d : ℝ) := by
        rw [← hdy_eq]; exact Nat.cast_le.mpr (le_max_right _ _)
      exact card_nearSeg_le_of_fst hr a z hsmall hd1 hd2
    · have hd1 : |(z.2.val : ℝ) - (a.2.val : ℝ)| = (d : ℝ) := by
        rw [← hdy_eq]; dsimp only [d, cellDist]; rw [hmax]
      have hd2 : |(z.1.val : ℝ) - (a.1.val : ℝ)| ≤ (d : ℝ) := by
        rw [← hdx_eq]; exact Nat.cast_le.mpr (le_max_left _ _)
      have hswap_card :
          (Finset.univ.filter fun b : CellPt L₁ L₂ => NearSeg r a b z).card =
          (Finset.univ.filter fun b : CellPt L₂ L₁ => NearSeg r a.swap b z.swap).card := by
        refine Finset.card_bij (fun b _ => b.swap) ?_ ?_ ?_
        · intro b hb
          rcases (Finset.mem_filter.mp hb).2 with ⟨t, ht0, ht1, h1, h2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, ht0, ht1, h2, h1⟩⟩
        · intro b₁ _ b₂ _ heq
          have := congrArg Prod.swap heq
          simpa using this
        · intro b hb
          rcases (Finset.mem_filter.mp hb).2 with ⟨t, ht0, ht1, h1, h2⟩
          exact ⟨b.swap, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, ht0, ht1, h2, h1⟩⟩,
            by simp⟩
      rw [hswap_card]
      have hbound := card_nearSeg_le_of_fst hr a.swap z.swap hsmall hd1 hd2
      rwa [max_comm L₂ L₁] at hbound

private lemma sum_insert_eq_sum_mem {α : Type*} [Fintype α] [DecidableEq α]
    (s : α) (F : Finset α → ℝ) :
    ∑ B' : Finset α, (if s ∉ B' then F (insert s B') else 0) =
      ∑ B : Finset α, (if s ∈ B then F B else 0) := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun B' _ => insert s B') ?_ ?_ ?_ ?_
  · intro B' _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self s B'⟩
  · intro B₁ hB₁ B₂ hB₂ heq
    have h1 : s ∉ B₁ := (Finset.mem_filter.mp hB₁).2
    have h2 : s ∉ B₂ := (Finset.mem_filter.mp hB₂).2
    have := congrArg (fun S => S.erase s) heq
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  · intro B hB
    have hs : s ∈ B := (Finset.mem_filter.mp hB).2
    exact ⟨B.erase s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
      Finset.insert_erase hs⟩
  · intro _ _
    rfl

private lemma boundary_sum_eq {L₁ L₂ : ℕ} (g : LabelVertex L₁ L₂ → ℂ) :
    ∑ B' : Finset (CellPt L₁ L₂), ∑ s ∈ Finset.univ \ B', ∑ s' ∈ Finset.univ \ B',
        (if s = s' then (0 : ℝ) else ‖g (s', insert s B')‖ ^ 2 + ‖g (s, insert s' B')‖ ^ 2) =
      2 * ∑ B : Finset (CellPt L₁ L₂), (B.card : ℝ) *
        ∑ x ∈ Finset.univ \ B, ‖g (x, B)‖ ^ 2 := by
  have hsplit : ∀ B' : Finset (CellPt L₁ L₂),
      ∑ s ∈ Finset.univ \ B', ∑ s' ∈ Finset.univ \ B',
        (if s = s' then (0 : ℝ) else ‖g (s', insert s B')‖ ^ 2 + ‖g (s, insert s' B')‖ ^ 2) =
      (∑ s ∈ Finset.univ \ B', ∑ s' ∈ Finset.univ \ B',
        if s = s' then (0 : ℝ) else ‖g (s', insert s B')‖ ^ 2) +
      (∑ s ∈ Finset.univ \ B', ∑ s' ∈ Finset.univ \ B',
        if s = s' then (0 : ℝ) else ‖g (s, insert s' B')‖ ^ 2) := by
    intro B'
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s' _ => ?_
    split_ifs <;> ring
  have hsymm : ∀ B' : Finset (CellPt L₁ L₂),
      (∑ s ∈ Finset.univ \ B', ∑ s' ∈ Finset.univ \ B',
        if s = s' then (0 : ℝ) else ‖g (s, insert s' B')‖ ^ 2) =
      ∑ s ∈ Finset.univ \ B', ∑ s' ∈ Finset.univ \ B',
        if s = s' then (0 : ℝ) else ‖g (s', insert s B')‖ ^ 2 := by
    intro B'
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    by_cases h : s = s'
    · subst h; simp
    · simp [h, Ne.symm h]
  have hinner : ∀ (B' : Finset (CellPt L₁ L₂)) (s : CellPt L₁ L₂), s ∉ B' →
      (∑ s' ∈ Finset.univ \ B', if s = s' then (0 : ℝ) else ‖g (s', insert s B')‖ ^ 2) =
      ∑ x ∈ Finset.univ \ insert s B', ‖g (x, insert s B')‖ ^ 2 := by
    intro B' s hs
    have hun : Finset.univ \ B' = insert s (Finset.univ \ insert s B') := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hxs : x = s
      · subst hxs; simp [hs]
      · simp [hxs]
    have hns : s ∉ Finset.univ \ insert s B' := by simp
    rw [hun, Finset.sum_insert hns]
    simp only [ite_true, zero_add]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxs : s ≠ x := by
      intro h; subst h; exact hns hx
    simp [hxs]
  let F : Finset (CellPt L₁ L₂) → ℝ := fun B => ∑ x ∈ Finset.univ \ B, ‖g (x, B)‖ ^ 2
  calc ∑ B' : Finset (CellPt L₁ L₂), ∑ s ∈ Finset.univ \ B', ∑ s' ∈ Finset.univ \ B',
          (if s = s' then (0 : ℝ) else ‖g (s', insert s B')‖ ^ 2 + ‖g (s, insert s' B')‖ ^ 2)
      = 2 * ∑ B' : Finset (CellPt L₁ L₂), ∑ s ∈ Finset.univ \ B', F (insert s B') := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B' _ => ?_
        rw [hsplit B', hsymm B', ← two_mul]
        congr 1
        refine Finset.sum_congr rfl fun s hs => ?_
        exact hinner B' s (Finset.mem_sdiff.mp hs).2
    _ = 2 * ∑ B' : Finset (CellPt L₁ L₂), ∑ s : CellPt L₁ L₂,
          if s ∉ B' then F (insert s B') else 0 := by
        congr 1
        refine Finset.sum_congr rfl fun B' _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext s; simp
    _ = 2 * ∑ s : CellPt L₁ L₂, ∑ B' : Finset (CellPt L₁ L₂),
          if s ∉ B' then F (insert s B') else 0 := by
        rw [Finset.sum_comm]
    _ = 2 * ∑ s : CellPt L₁ L₂, ∑ B : Finset (CellPt L₁ L₂),
          if s ∈ B then F B else 0 := by
        congr 1
        exact Finset.sum_congr rfl fun s _ => sum_insert_eq_sum_mem s F
    _ = 2 * ∑ B : Finset (CellPt L₁ L₂), ∑ s : CellPt L₁ L₂,
          if s ∈ B then F B else 0 := by
        rw [Finset.sum_comm]
    _ = 2 * ∑ B : Finset (CellPt L₁ L₂), (B.card : ℝ) * F B := by
        congr 1
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun s : CellPt L₁ L₂ => s ∈ B) = B := by
          ext s; simp
        rw [hfilt, Finset.sum_const, nsmul_eq_mul]

private lemma cellMean_sub_sq_le {L₁ L₂ : ℕ} (g : LabelVertex L₁ L₂ → ℂ)
    (B' : Finset (CellPt L₁ L₂)) (s s' : CellPt L₁ L₂)
    (hB' : 4 * (B'.card + 1) ≤ L₁ * L₂) (hD_pos : 1 ≤ L₁ * L₂)
    (hs : s ∉ B') (hs' : s' ∉ B') (hne : s ≠ s') :
    let D : ℝ := ((L₁ * L₂ : ℕ) : ℝ)
    ‖cellMean g B' s - cellMean g B' s'‖ ^ 2 ≤
      (3 / D) * ∑ x ∈ Finset.univ \ insert s (insert s' B'),
        ‖g (x, insert s' B') - g (x, insert s B')‖ ^ 2 +
      (8 / D ^ 2) * (‖g (s', insert s B')‖ ^ 2 + ‖g (s, insert s' B')‖ ^ 2) := by
  intro D
  let S₁ : Finset (CellPt L₁ L₂) := Finset.univ \ insert s B'
  let S₂ : Finset (CellPt L₁ L₂) := Finset.univ \ insert s' B'
  let U : Finset (CellPt L₁ L₂) := Finset.univ \ insert s (insert s' B')
  let m : ℕ := L₁ * L₂ - (B'.card + 1)
  have hcard_univ : Fintype.card (CellPt L₁ L₂) = L₁ * L₂ := by
    simp only [CellPt, Fintype.card_prod, Fintype.card_fin]
  have hS1_card : S₁.card = m := by
    have hc := card_univ_sdiff (insert s B')
    rw [card_insert_eq hs, hcard_univ] at hc
    dsimp only [S₁, m]
    omega
  have hS2_card : S₂.card = m := by
    have hc := card_univ_sdiff (insert s' B')
    rw [card_insert_eq hs', hcard_univ] at hc
    dsimp only [S₂, m]
    omega
  have hm_nat : 3 * (L₁ * L₂) ≤ 4 * m := by omega
  have hm_pos_nat : 1 ≤ m := by omega
  have hm_bound : 3 * D ≤ 4 * (m : ℝ) := by
    have hcast : ((3 * (L₁ * L₂) : ℕ) : ℝ) ≤ ((4 * m : ℕ) : ℝ) := Nat.cast_le.mpr hm_nat
    push_cast at hcast
    dsimp only [D]
    push_cast
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_posR : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hS1_eq : S₁ = insert s' U := by
    ext x
    simp only [S₁, U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hx : x = s'
    · subst hx; simp [Ne.symm hne, hs']
    · simp [hx]
  have hS2_eq : S₂ = insert s U := by
    ext x
    simp only [S₂, U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hx : x = s
    · subst hx; simp [hne, hs]
    · simp [hx]
  have hs'_notU : s' ∉ U := by simp [U]
  have hs_notU : s ∉ U := by simp [U]
  have hU_le : U.card ≤ m := by
    have hU_sub : U ⊆ S₁ := by rw [hS1_eq]; exact Finset.subset_insert _ _
    exact (Finset.card_le_card hU_sub).trans (le_of_eq hS1_card)
  unfold cellMean
  dsimp only
  change ‖(1 / (S₁.card : ℂ)) * ∑ x ∈ S₁, g (x, insert s B') -
      (1 / (S₂.card : ℂ)) * ∑ x ∈ S₂, g (x, insert s' B')‖ ^ 2 ≤ _
  rw [hS1_card, hS2_card, hS1_eq, hS2_eq, Finset.sum_insert hs'_notU, Finset.sum_insert hs_notU]
  have hdiff :
      (1 / (m : ℂ)) * (g (s', insert s B') + ∑ x ∈ U, g (x, insert s B')) -
      (1 / (m : ℂ)) * (g (s, insert s' B') + ∑ x ∈ U, g (x, insert s' B')) =
      (1 / (m : ℂ)) * (∑ x ∈ U, (g (x, insert s B') - g (x, insert s' B'))) +
      (1 / (m : ℂ)) * (g (s', insert s B') - g (s, insert s' B')) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hdiff]
  have hnorm_m : ‖(m : ℂ)‖ = (m : ℝ) := by
    have hcast : (m : ℂ) = ((m : ℝ) : ℂ) := by norm_cast
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg m)]
  have hsmul : ∀ z : ℂ, ‖(1 / (m : ℂ)) * z‖ ^ 2 = (1 / (m : ℝ) ^ 2) * ‖z‖ ^ 2 := fun z => by
    rw [norm_mul, norm_div, norm_one, hnorm_m]; ring
  have h1 := norm_add_sq_le
    ((1 / (m : ℂ)) * ∑ x ∈ U, (g (x, insert s B') - g (x, insert s' B')))
    ((1 / (m : ℂ)) * (g (s', insert s B') - g (s, insert s' B')))
  rw [hsmul, hsmul] at h1
  have hcs := norm_sum_sq_le U (fun x => g (x, insert s B') - g (x, insert s' B'))
  have hrev : ∑ x ∈ U, ‖g (x, insert s B') - g (x, insert s' B')‖ ^ 2 =
      ∑ x ∈ U, ‖g (x, insert s' B') - g (x, insert s B')‖ ^ 2 :=
    Finset.sum_congr rfl fun x _ => by rw [norm_sub_rev]
  rw [hrev] at hcs
  have hSsum_nonneg : 0 ≤ ∑ x ∈ U, ‖g (x, insert s' B') - g (x, insert s B')‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hU_leR : (U.card : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hU_le
  have hcoef1 : 2 * (1 / (m : ℝ) ^ 2) * (U.card : ℝ) ≤ 3 / D := by
    have hstep1 : 2 * (1 / (m : ℝ) ^ 2) * (U.card : ℝ) ≤ 2 / (m : ℝ) := by
      have : 2 * (1 / (m : ℝ) ^ 2) * (U.card : ℝ) = (2 * (U.card : ℝ)) / (m : ℝ) ^ 2 := by ring
      rw [this, div_le_div_iff₀ (by positivity) hm_pos]
      nlinarith
    have hstep2 : 2 / (m : ℝ) ≤ 3 / D := by
      rw [div_le_div_iff₀ hm_pos hD_posR]
      linarith
    exact hstep1.trans hstep2
  have hpart1 : 2 * ((1 / (m : ℝ) ^ 2) * ‖∑ x ∈ U, (g (x, insert s B') - g (x, insert s' B'))‖ ^ 2) ≤
      (3 / D) * ∑ x ∈ U, ‖g (x, insert s' B') - g (x, insert s B')‖ ^ 2 := by
    calc 2 * ((1 / (m : ℝ) ^ 2) * ‖∑ x ∈ U, (g (x, insert s B') - g (x, insert s' B'))‖ ^ 2)
        ≤ 2 * ((1 / (m : ℝ) ^ 2) *
            ((U.card : ℝ) * ∑ x ∈ U, ‖g (x, insert s' B') - g (x, insert s B')‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (by positivity)) (by norm_num)
      _ = (2 * (1 / (m : ℝ) ^ 2) * (U.card : ℝ)) *
            ∑ x ∈ U, ‖g (x, insert s' B') - g (x, insert s B')‖ ^ 2 := by ring
      _ ≤ (3 / D) * ∑ x ∈ U, ‖g (x, insert s' B') - g (x, insert s B')‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef1 hSsum_nonneg
  have hcoef2 : 4 * (1 / (m : ℝ) ^ 2) ≤ 8 / D ^ 2 := by
    have : 4 * (1 / (m : ℝ) ^ 2) = 4 / (m : ℝ) ^ 2 := by ring
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hpart2 : 2 * ((1 / (m : ℝ) ^ 2) * ‖g (s', insert s B') - g (s, insert s' B')‖ ^ 2) ≤
      (8 / D ^ 2) * (‖g (s', insert s B')‖ ^ 2 + ‖g (s, insert s' B')‖ ^ 2) := by
    have hns := norm_sub_sq_le (g (s', insert s B')) (g (s, insert s' B'))
    have hnn : 0 ≤ ‖g (s', insert s B')‖ ^ 2 + ‖g (s, insert s' B')‖ ^ 2 := by positivity
    calc 2 * ((1 / (m : ℝ) ^ 2) * ‖g (s', insert s B') - g (s, insert s' B')‖ ^ 2)
        ≤ 2 * ((1 / (m : ℝ) ^ 2) *
            (2 * ‖g (s', insert s B')‖ ^ 2 + 2 * ‖g (s, insert s' B')‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hns (by positivity)) (by norm_num)
      _ = (4 * (1 / (m : ℝ) ^ 2)) * (‖g (s', insert s B')‖ ^ 2 + ‖g (s, insert s' B')‖ ^ 2) := by ring
      _ ≤ (8 / D ^ 2) * (‖g (s', insert s B')‖ ^ 2 + ‖g (s, insert s' B')‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hcoef2 hnn
  linarith [h1, hpart1, hpart2]

/-- **Lemma 4.4 (`h:lem:smallset`), with an extra term**:
For every universal constant `C_move ≥ 1` (from Lemma 4.3), there exists `C > 0` such that
for every cell `D = [0, L₁) × [0, L₂)` (`3 ≤ l ≤ L₁, L₂ ≤ 2 l`), every `ϑ₁ ∈ [l⁻², 1]`,
every collection of `B'` with `|B'| + 1 ≤ |D| / 4`, every amplitude `g : LabelVertex L₁ L₂ → ℂ`,
every family of Lemma 4.3 paths `P(x, s, s', B')` with constant `C_move`, and sets `N(B') ⊆ D \ B'`
and `N*(v) ⊆ D` with `|N*(v)| ≤ ϑ₁ |D|` and `N(B') ⊆ N*(v)` along every path of `B'`,
we have the bound of Lemma 4.4 with the extra term `C l⁻⁶ ∑ |B| ∑ |g_B(x)|²`. The paper removes
this term with `[I]`, Lem. 3.4, and Lemma 4.2. That step is not proved here:
`∑_{B' ∈ ℬ} (1 / |D|) ∑_{s ∈ N(B')} ∑_{s' ∈ D \ B'} ‖cellMean g B' s - cellMean g B' s'‖² ≤ C * √ϑ₁ * l² * labelEdgeKin g + C * l⁻⁶ * ∑_{B} |B| * ∑_{x ∉ B} ‖g (x, B)‖²`. -/
theorem lemma_4_4_smallset (C_move : ℕ) (hCm : 1 ≤ C_move) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (l L₁ L₂ : ℕ), 3 ≤ l → l ≤ L₁ → L₁ ≤ 2 * l → l ≤ L₂ → L₂ ≤ 2 * l →
      ∀ (ϑ₁ : ℝ), (1 : ℝ) / (l : ℝ) ^ 2 ≤ ϑ₁ → ϑ₁ ≤ 1 →
      ∀ (ℬ : Finset (Finset (CellPt L₁ L₂))),
        (∀ B' ∈ ℬ, 4 * (B'.card + 1) ≤ L₁ * L₂) →
      ∀ (g : LabelVertex L₁ L₂ → ℂ)
        (P : CellPt L₁ L₂ → CellPt L₁ L₂ → CellPt L₁ L₂ → Finset (CellPt L₁ L₂) →
          List (LabelVertex L₁ L₂))
        (N : Finset (CellPt L₁ L₂) → Finset (CellPt L₁ L₂))
        (Nstar : LabelVertex L₁ L₂ → Finset (CellPt L₁ L₂)),
        (∀ B' ∈ ℬ, N B' ⊆ Finset.univ \ B') →
        (∀ v : LabelVertex L₁ L₂, ((Nstar v).card : ℝ) ≤ ϑ₁ * ((L₁ * L₂ : ℕ) : ℝ)) →
        (∀ x s s' : CellPt L₁ L₂, x ≠ s → x ≠ s' → s ≠ s' →
          (∀ B' ∈ ℬ, x ∉ B' → s ∉ B' → s' ∉ B' →
            IsLabelPath (x, insert s B') (x, insert s' B') (P x s s' B') ∧
            (pathEdges (P x s s' B')).length ≤ C_move * l ∧
            (∀ v ∈ P x s s' B', NearSeg (C_move : ℝ) x s' v.1 ∨ NearSeg (C_move : ℝ) s' s v.1) ∧
            (∀ v ∈ P x s s' B', N B' ⊆ Nstar v)) ∧
          (∀ e : LabelVertex L₁ L₂ × LabelVertex L₁ L₂,
            ((ℬ.filter fun B' =>
              x ∉ B' ∧ s ∉ B' ∧ s' ∉ B' ∧ e ∈ pathEdges (P x s s' B')).card) ≤ C_move)) →
        ∑ B' ∈ ℬ, (1 / ((L₁ * L₂ : ℕ) : ℝ)) *
          ∑ s ∈ N B', ∑ s' ∈ Finset.univ \ B',
            ‖cellMean g B' s - cellMean g B' s'‖ ^ 2 ≤
          C * Real.sqrt ϑ₁ * (l : ℝ) ^ 2 * labelEdgeKin g +
          C / (l : ℝ) ^ 6 *
            ∑ B : Finset (CellPt L₁ L₂), (B.card : ℝ) *
              ∑ x ∈ Finset.univ \ B, ‖g (x, B)‖ ^ 2 := by
  have hCm_pos : (0 : ℝ) < (C_move : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCmR : (1 : ℝ) ≤ (C_move : ℝ) := by exact_mod_cast hCm
  refine ⟨13824 * (C_move : ℝ) ^ 3, by positivity, ?_⟩
  intro l L₁ L₂ hl hL1l hL1u hL2l hL2u ϑ₁ hϑ1_lo hϑ1_hi ℬ hℬ g P N Nstar hN hNstar hP
  let D : ℝ := ((L₁ * L₂ : ℕ) : ℝ)
  have hD_nat : 1 ≤ L₁ * L₂ := by nlinarith
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_lo : (l : ℝ) ^ 2 ≤ D := by
    have : l * l ≤ L₁ * L₂ := Nat.mul_le_mul hL1l hL2l
    have hcast : ((l * l : ℕ) : ℝ) ≤ D := Nat.cast_le.mpr this
    push_cast at hcast; linarith
  have hD_hi : D ≤ 4 * (l : ℝ) ^ 2 := by
    have : L₁ * L₂ ≤ (2 * l) * (2 * l) := Nat.mul_le_mul hL1u hL2u
    have hcast : D ≤ (((2 * l) * (2 * l) : ℕ) : ℝ) := Nat.cast_le.mpr this
    push_cast at hcast; linarith
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_lo
  have hMsq_le : ((max L₁ L₂ : ℕ) : ℝ) ^ 2 ≤ 4 * D := by
    have hM_le : max L₁ L₂ ≤ 2 * l := max_le hL1u hL2u
    have hM_leR : ((max L₁ L₂ : ℕ) : ℝ) ≤ 2 * (l : ℝ) := by
      have h1 : ((max L₁ L₂ : ℕ) : ℝ) ≤ ((2 * l : ℕ) : ℝ) := Nat.cast_le.mpr hM_le
      have h2 : ((2 * l : ℕ) : ℝ) = 2 * (l : ℝ) := by push_cast; ring
      linarith
    have hM_nonneg : (0 : ℝ) ≤ ((max L₁ L₂ : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hϑ0 : 0 ≤ ϑ₁ := le_trans (by positivity) hϑ1_lo
  have hϑ_le_sqrt : ϑ₁ ≤ Real.sqrt ϑ₁ := Real.le_sqrt_of_sq_le (by nlinarith)
  -- Pointwise split into main term and boundary term
  let MainSum : ℝ :=
    ∑ B' ∈ ℬ, (1 / D) * ∑ s ∈ N B', ∑ s' ∈ Finset.univ \ B',
      if s = s' then (0 : ℝ) else
        (3 / D) * ∑ x ∈ Finset.univ \ insert s (insert s' B'),
          ‖g (x, insert s' B') - g (x, insert s B')‖ ^ 2
  let BdySum : ℝ :=
    ∑ B' ∈ ℬ, (1 / D) * ∑ s ∈ N B', ∑ s' ∈ Finset.univ \ B',
      if s = s' then (0 : ℝ) else
        (8 / D ^ 2) * (‖g (s', insert s B')‖ ^ 2 + ‖g (s, insert s' B')‖ ^ 2)
  have hterm : ∀ B' ∈ ℬ, ∀ s ∈ N B', ∀ s' ∈ Finset.univ \ B',
      ‖cellMean g B' s - cellMean g B' s'‖ ^ 2 ≤
        (if s = s' then (0 : ℝ) else
          (3 / D) * ∑ x ∈ Finset.univ \ insert s (insert s' B'),
            ‖g (x, insert s' B') - g (x, insert s B')‖ ^ 2) +
        (if s = s' then (0 : ℝ) else
          (8 / D ^ 2) * (‖g (s', insert s B')‖ ^ 2 + ‖g (s, insert s' B')‖ ^ 2)) := by
    intro B' hB' s hs s' hs'
    by_cases hss : s = s'
    · subst hss; simp
    · simp only [hss, ite_false]
      have hs_not : s ∉ B' := (Finset.mem_sdiff.mp (hN B' hB' hs)).2
      have hs'_not : s' ∉ B' := (Finset.mem_sdiff.mp hs').2
      exact cellMean_sub_sq_le g B' s s' (hℬ B' hB') hD_nat hs_not hs'_not hss
  have hsplit_main_bdy :
      (∑ B' ∈ ℬ, (1 / D) * ∑ s ∈ N B', ∑ s' ∈ Finset.univ \ B',
        ‖cellMean g B' s - cellMean g B' s'‖ ^ 2) ≤ MainSum + BdySum := by
    dsimp only [MainSum, BdySum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun B' hB' => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s hs => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s' hs' => ?_
    exact hterm B' hB' s hs s' hs'
  -- Bound the boundary term
  have hBdy : BdySum ≤
      (13824 * (C_move : ℝ) ^ 3) / (l : ℝ) ^ 6 *
        ∑ B : Finset (CellPt L₁ L₂), (B.card : ℝ) *
          ∑ x ∈ Finset.univ \ B, ‖g (x, B)‖ ^ 2 := by
    have hBdy_eq : BdySum =
        (8 / D ^ 3) * ∑ B' ∈ ℬ, ∑ s ∈ N B', ∑ s' ∈ Finset.univ \ B',
          if s = s' then (0 : ℝ) else ‖g (s', insert s B')‖ ^ 2 + ‖g (s, insert s' B')‖ ^ 2 := by
      dsimp only [BdySum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B' _ => ?_
      calc (1 / D) * ∑ s ∈ N B', ∑ s' ∈ Finset.univ \ B',
              (if s = s' then (0 : ℝ) else
                (8 / D ^ 2) * (‖g (s', insert s B')‖ ^ 2 + ‖g (s, insert s' B')‖ ^ 2))
          = ∑ s ∈ N B', ∑ s' ∈ Finset.univ \ B',
              (1 / D) * (if s = s' then (0 : ℝ) else
                (8 / D ^ 2) * (‖g (s', insert s B')‖ ^ 2 + ‖g (s, insert s' B')‖ ^ 2)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
        _ = ∑ s ∈ N B', ∑ s' ∈ Finset.univ \ B',
              (8 / D ^ 3) * (if s = s' then (0 : ℝ) else
                ‖g (s', insert s B')‖ ^ 2 + ‖g (s, insert s' B')‖ ^ 2) := by
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
            split_ifs <;> ring
        _ = (8 / D ^ 3) * ∑ s ∈ N B', ∑ s' ∈ Finset.univ \ B',
              if s = s' then (0 : ℝ) else ‖g (s', insert s B')‖ ^ 2 + ‖g (s, insert s' B')‖ ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
    have hBdy_enlarge :
        (∑ B' ∈ ℬ, ∑ s ∈ N B', ∑ s' ∈ Finset.univ \ B',
          if s = s' then (0 : ℝ) else ‖g (s', insert s B')‖ ^ 2 + ‖g (s, insert s' B')‖ ^ 2) ≤
        ∑ B' : Finset (CellPt L₁ L₂), ∑ s ∈ Finset.univ \ B', ∑ s' ∈ Finset.univ \ B',
          if s = s' then (0 : ℝ) else ‖g (s', insert s B')‖ ^ 2 + ‖g (s, insert s' B')‖ ^ 2 := by
      calc _
          ≤ ∑ B' ∈ ℬ, ∑ s ∈ Finset.univ \ B', ∑ s' ∈ Finset.univ \ B',
              if s = s' then (0 : ℝ) else ‖g (s', insert s B')‖ ^ 2 + ‖g (s, insert s' B')‖ ^ 2 := by
            refine Finset.sum_le_sum fun B' hB' => ?_
            refine Finset.sum_le_sum_of_subset_of_nonneg (hN B' hB') fun _ _ _ => ?_
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        _ ≤ ∑ B' : Finset (CellPt L₁ L₂), ∑ s ∈ Finset.univ \ B', ∑ s' ∈ Finset.univ \ B',
              if s = s' then (0 : ℝ) else ‖g (s', insert s B')‖ ^ 2 + ‖g (s, insert s' B')‖ ^ 2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ℬ) fun _ _ _ => ?_
            exact Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    rw [hBdy_eq]
    have h16_le : 16 / D ^ 3 ≤ (13824 * (C_move : ℝ) ^ 3) / (l : ℝ) ^ 6 := by
      have hl4 : (l : ℝ) ^ 4 ≤ D ^ 2 := by nlinarith
      have hl6_le : (l : ℝ) ^ 6 ≤ D ^ 3 := by
        have hm := mul_le_mul hl4 hD_lo (by positivity) (by positivity)
        linarith [show (l : ℝ) ^ 4 * (l : ℝ) ^ 2 = (l : ℝ) ^ 6 by ring,
          show D ^ 2 * D = D ^ 3 by ring]
      have hCm2 : (1 : ℝ) ≤ (C_move : ℝ) ^ 2 := by nlinarith
      have hCm3 : (1 : ℝ) ≤ (C_move : ℝ) ^ 3 := by nlinarith
      have hnum : (16 : ℝ) ≤ 13824 * (C_move : ℝ) ^ 3 := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul hnum hl6_le (by positivity) (by positivity)
    have hsum_nn : 0 ≤ ∑ B : Finset (CellPt L₁ L₂), (B.card : ℝ) *
        ∑ x ∈ Finset.univ \ B, ‖g (x, B)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc (8 / D ^ 3) * ∑ B' ∈ ℬ, _
        ≤ (8 / D ^ 3) * ∑ B' : Finset (CellPt L₁ L₂), _ :=
          mul_le_mul_of_nonneg_left hBdy_enlarge (by positivity)
      _ = (8 / D ^ 3) * (2 * ∑ B : Finset (CellPt L₁ L₂), (B.card : ℝ) *
            ∑ x ∈ Finset.univ \ B, ‖g (x, B)‖ ^ 2) := by
          rw [boundary_sum_eq g]
      _ = (16 / D ^ 3) * ∑ B : Finset (CellPt L₁ L₂), (B.card : ℝ) *
            ∑ x ∈ Finset.univ \ B, ‖g (x, B)‖ ^ 2 := by ring
      _ ≤ (13824 * (C_move : ℝ) ^ 3) / (l : ℝ) ^ 6 *
            ∑ B : Finset (CellPt L₁ L₂), (B.card : ℝ) *
              ∑ x ∈ Finset.univ \ B, ‖g (x, B)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h16_le hsum_nn
  -- Bound the main term via path telescoping and 2D corridor counting
  let Eval : LabelVertex L₁ L₂ × LabelVertex L₁ L₂ → ℝ :=
    fun e => if LabelEdge e.1 e.2 then ‖g e.2 - g e.1‖ ^ 2 else 0
  have hEval_nonneg : ∀ e, 0 ≤ Eval e := fun e => by
    dsimp only [Eval]; split_ifs <;> positivity
  have hEval_sum : ∑ e : LabelVertex L₁ L₂ × LabelVertex L₁ L₂, Eval e = labelEdgeKin g := by
    simp only [labelEdgeKin, Eval, Fintype.sum_prod_type]
  let Good : Finset (CellPt L₁ L₂) → CellPt L₁ L₂ → CellPt L₁ L₂ → CellPt L₁ L₂ →
      LabelVertex L₁ L₂ × LabelVertex L₁ L₂ → Prop :=
    fun B' s s' x e =>
      s ∈ N B' ∧ s' ∉ B' ∧ s ≠ s' ∧ x ≠ s ∧ x ≠ s' ∧ x ∉ B' ∧ e ∈ pathEdges (P x s s' B')
  have hMain_step1 : MainSum ≤
      (3 / D ^ 2) * ((C_move : ℝ) * (l : ℝ)) *
        ∑ B' ∈ ℬ, ∑ s ∈ N B', ∑ s' ∈ Finset.univ \ B',
          if s = s' then (0 : ℝ) else
            ∑ x ∈ Finset.univ \ insert s (insert s' B'),
              ∑ e : LabelVertex L₁ L₂ × LabelVertex L₁ L₂,
                if e ∈ pathEdges (P x s s' B') then Eval e else 0 := by
    dsimp only [MainSum]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun B' hB' => ?_
    have hfactor : (3 / D ^ 2) * ((C_move : ℝ) * (l : ℝ)) *
        (∑ s ∈ N B', ∑ s' ∈ Finset.univ \ B',
          if s = s' then (0 : ℝ) else
            ∑ x ∈ Finset.univ \ insert s (insert s' B'),
              ∑ e : LabelVertex L₁ L₂ × LabelVertex L₁ L₂,
                if e ∈ pathEdges (P x s s' B') then Eval e else 0) =
        (1 / D) * ∑ s ∈ N B', ∑ s' ∈ Finset.univ \ B',
          if s = s' then (0 : ℝ) else
            (3 / D) * (((C_move : ℝ) * (l : ℝ)) *
              ∑ x ∈ Finset.univ \ insert s (insert s' B'),
                ∑ e : LabelVertex L₁ L₂ × LabelVertex L₁ L₂,
                  if e ∈ pathEdges (P x s s' B') then Eval e else 0) := by
      calc _
          = ∑ s ∈ N B', ∑ s' ∈ Finset.univ \ B',
              ((3 / D ^ 2) * ((C_move : ℝ) * (l : ℝ))) *
                (if s = s' then (0 : ℝ) else
                  ∑ x ∈ Finset.univ \ insert s (insert s' B'),
                    ∑ e : LabelVertex L₁ L₂ × LabelVertex L₁ L₂,
                      if e ∈ pathEdges (P x s s' B') then Eval e else 0) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
        _ = ∑ s ∈ N B', ∑ s' ∈ Finset.univ \ B',
              (1 / D) * (if s = s' then (0 : ℝ) else
                (3 / D) * (((C_move : ℝ) * (l : ℝ)) *
                  ∑ x ∈ Finset.univ \ insert s (insert s' B'),
                    ∑ e : LabelVertex L₁ L₂ × LabelVertex L₁ L₂,
                      if e ∈ pathEdges (P x s s' B') then Eval e else 0)) := by
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
            split_ifs <;> ring
        _ = _ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
    rw [hfactor]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun s' hs' => ?_
    by_cases hss : s = s'
    · simp [hss]
    · simp only [hss, ite_false]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      have hs_not : s ∉ B' := (Finset.mem_sdiff.mp (hN B' hB' hs)).2
      have hs'_not : s' ∉ B' := (Finset.mem_sdiff.mp hs').2
      have hx_not_ins : x ∉ insert s (insert s' B') := (Finset.mem_sdiff.mp hx).2
      have hxs : x ≠ s := fun h => hx_not_ins (by rw [h]; exact Finset.mem_insert_self s _)
      have hxs' : x ≠ s' := fun h =>
        hx_not_ins (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self s' _))
      have hx_not : x ∉ B' := fun h => hx_not_ins (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      obtain ⟨hpath, hlen, _, _⟩ := (hP x s s' hxs hxs' hss).1 B' hB' hx_not hs_not hs'_not
      have hcs_path := norm_sub_sq_le_pathEdges_finset g hpath
      have hedge_sum : ∑ e ∈ (pathEdges (P x s s' B')).toFinset, ‖g e.2 - g e.1‖ ^ 2 =
          ∑ e : LabelVertex L₁ L₂ × LabelVertex L₁ L₂,
            if e ∈ pathEdges (P x s s' B') then Eval e else 0 := by
        refine Eq.trans ?_
          (Finset.sum_subset (Finset.subset_univ (pathEdges (P x s s' B')).toFinset)
            fun e _ he => if_neg fun h => he (List.mem_toFinset.mpr h))
        refine Finset.sum_congr rfl fun e he => ?_
        have hmem : e ∈ pathEdges (P x s s' B') := List.mem_toFinset.mp he
        have hl_edge := (path_edges_props _ _ _ hpath e hmem).1
        rw [if_pos hmem]
        dsimp only [Eval]
        rw [if_pos hl_edge]
      rw [hedge_sum] at hcs_path
      have hlenR : ((pathEdges (P x s s' B')).length : ℝ) ≤ (C_move : ℝ) * (l : ℝ) := by
        have hcast : ((pathEdges (P x s s' B')).length : ℝ) ≤ ((C_move * l : ℕ) : ℝ) :=
          Nat.cast_le.mpr hlen
        push_cast at hcast
        exact hcast
      have hsum_nn : 0 ≤ ∑ e : LabelVertex L₁ L₂ × LabelVertex L₁ L₂,
          if e ∈ pathEdges (P x s s' B') then Eval e else 0 := by
        refine Finset.sum_nonneg fun e _ => ?_
        split_ifs
        · exact hEval_nonneg e
        · exact le_rfl
      exact hcs_path.trans (mul_le_mul_of_nonneg_right hlenR hsum_nn)
  have hMain_good : ∀ B' ∈ ℬ,
      (∑ s ∈ N B', ∑ s' ∈ Finset.univ \ B',
        if s = s' then (0 : ℝ) else
          ∑ x ∈ Finset.univ \ insert s (insert s' B'),
            ∑ e : LabelVertex L₁ L₂ × LabelVertex L₁ L₂,
              if e ∈ pathEdges (P x s s' B') then Eval e else 0) =
      ∑ s : CellPt L₁ L₂, ∑ s' : CellPt L₁ L₂, ∑ x : CellPt L₁ L₂,
        ∑ e : LabelVertex L₁ L₂ × LabelVertex L₁ L₂,
          if Good B' s s' x e then Eval e else 0 := by
    intro B' _
    have h1 : N B' = Finset.univ.filter (fun s => s ∈ N B') := by ext s; simp
    have h2 : Finset.univ \ B' = Finset.univ.filter (fun s' => s' ∉ B') := by ext s'; simp
    conv_lhs => rw [h1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hsN : s ∈ N B'
    · rw [if_pos hsN]
      conv_lhs => rw [h2, Finset.sum_filter]
      refine Finset.sum_congr rfl fun s' _ => ?_
      by_cases hs' : s' ∉ B'
      · rw [if_pos hs']
        by_cases hss : s = s'
        · subst hss
          rw [if_pos rfl]
          symm
          refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun e _ => ?_
          exact if_neg fun hG => hG.2.2.1 rfl
        · rw [if_neg hss]
          have h3 : Finset.univ \ insert s (insert s' B') =
              Finset.univ.filter (fun x => x ≠ s ∧ x ≠ s' ∧ x ∉ B') := by
            ext x; simp [not_or]
          conv_lhs => rw [h3, Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ≠ s ∧ x ≠ s' ∧ x ∉ B'
          · rw [if_pos hx]
            refine Finset.sum_congr rfl fun e _ => ?_
            by_cases he : e ∈ pathEdges (P x s s' B')
            · rw [if_pos he, if_pos ⟨hsN, hs', hss, hx.1, hx.2.1, hx.2.2, he⟩]
            · rw [if_neg he, if_neg (fun hG => he hG.2.2.2.2.2.2)]
          · rw [if_neg hx]
            symm
            refine Finset.sum_eq_zero fun e _ => ?_
            exact if_neg fun hG => hx ⟨hG.2.2.2.1, hG.2.2.2.2.1, hG.2.2.2.2.2.1⟩
      · rw [if_neg hs']
        symm
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun e _ => ?_
        exact if_neg fun hG => hs' hG.2.1
    · rw [if_neg hsN]
      symm
      refine Finset.sum_eq_zero fun s' _ => Finset.sum_eq_zero fun x _ =>
        Finset.sum_eq_zero fun e _ => ?_
      exact if_neg fun hG => hsN hG.1
  have hswap_e :
      (∑ B' ∈ ℬ, ∑ s : CellPt L₁ L₂, ∑ s' : CellPt L₁ L₂, ∑ x : CellPt L₁ L₂,
        ∑ e : LabelVertex L₁ L₂ × LabelVertex L₁ L₂,
          if Good B' s s' x e then Eval e else 0) =
      ∑ e : LabelVertex L₁ L₂ × LabelVertex L₁ L₂,
        (∑ s : CellPt L₁ L₂, ∑ s' : CellPt L₁ L₂, ∑ x : CellPt L₁ L₂,
          ∑ B' ∈ ℬ, if Good B' s s' x e then (1 : ℝ) else 0) * Eval e := by
    calc _
        = ∑ B' ∈ ℬ, ∑ s, ∑ s', ∑ e, ∑ x, if Good B' s s' x e then Eval e else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ B' ∈ ℬ, ∑ s, ∑ e, ∑ s', ∑ x, if Good B' s s' x e then Eval e else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ B' ∈ ℬ, ∑ e, ∑ s, ∑ s', ∑ x, if Good B' s s' x e then Eval e else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ e, ∑ B' ∈ ℬ, ∑ s, ∑ s', ∑ x, if Good B' s s' x e then Eval e else 0 :=
          Finset.sum_comm
      _ = ∑ e, ∑ s, ∑ s', ∑ x, ∑ B' ∈ ℬ, if Good B' s s' x e then Eval e else 0 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          calc ∑ B' ∈ ℬ, ∑ s, ∑ s', ∑ x, (if Good B' s s' x e then Eval e else 0)
              = ∑ s, ∑ B' ∈ ℬ, ∑ s', ∑ x, (if Good B' s s' x e then Eval e else 0) :=
                Finset.sum_comm
            _ = ∑ s, ∑ s', ∑ B' ∈ ℬ, ∑ x, (if Good B' s s' x e then Eval e else 0) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ s, ∑ s', ∑ x, ∑ B' ∈ ℬ, (if Good B' s s' x e then Eval e else 0) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun e _ => ?_
          simp only [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ =>
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun B' _ => ?_
          split_ifs <;> ring
  have hKe : ∀ e : LabelVertex L₁ L₂ × LabelVertex L₁ L₂,
      (∑ s : CellPt L₁ L₂, ∑ s' : CellPt L₁ L₂, ∑ x : CellPt L₁ L₂,
        ∑ B' ∈ ℬ, if Good B' s s' x e then (1 : ℝ) else 0) ≤
      4608 * (C_move : ℝ) ^ 2 * D ^ 2 * Real.sqrt ϑ₁ * (l : ℝ) := by
    intro e
    let v : LabelVertex L₁ L₂ := e.1
    let z : CellPt L₁ L₂ := v.1
    have hinner_B' : ∀ s s' x : CellPt L₁ L₂,
        (∑ B' ∈ ℬ, if Good B' s s' x e then (1 : ℝ) else 0) ≤
          (C_move : ℝ) * (if s ∈ Nstar v ∧ NearSeg (C_move : ℝ) s' s z then (1 : ℝ) else 0) +
          (C_move : ℝ) * (if s ∈ Nstar v ∧ NearSeg (C_move : ℝ) x s' z then (1 : ℝ) else 0) := by
      intro s s' x
      by_cases hex : ∃ B' ∈ ℬ, Good B' s s' x e
      · obtain ⟨B₀, hB₀, hG₀⟩ := hex
        rcases hG₀ with ⟨hsN, hs'_not, hss, hxs, hxs', hx_not, he_mem⟩
        have hs_not : s ∉ B₀ := (Finset.mem_sdiff.mp (hN B₀ hB₀ hsN)).2
        have hP0 := (hP x s s' hxs hxs' hss).1 B₀ hB₀ hx_not hs_not hs'_not
        have hv_mem : v ∈ P x s s' B₀ := (path_edges_props _ _ _ hP0.1 e he_mem).2.1
        have hs_star : s ∈ Nstar v := hP0.2.2.2 v hv_mem hsN
        have hcor : NearSeg (C_move : ℝ) x s' z ∨ NearSeg (C_move : ℝ) s' s z :=
          hP0.2.2.1 v hv_mem
        have hcard_le : (∑ B' ∈ ℬ, if Good B' s s' x e then (1 : ℝ) else 0) ≤ (C_move : ℝ) := by
          have hsum_card : (∑ B' ∈ ℬ, if Good B' s s' x e then (1 : ℝ) else 0) =
              ((ℬ.filter (fun B' => Good B' s s' x e)).card : ℝ) := by
            rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun B' _ => ?_
            by_cases h : Good B' s s' x e <;> simp [h]
          rw [hsum_card]
          have hP_le := (hP x s s' hxs hxs' hss).2 e
          refine Nat.cast_le.mpr (le_trans ?_ hP_le)
          refine Finset.card_le_card ?_
          intro B' hB'
          obtain ⟨hmem, hG⟩ := Finset.mem_filter.mp hB'
          rcases hG with ⟨hsN', hs'n', _, _, _, hxn', hem'⟩
          simp only [Finset.mem_filter]
          exact ⟨hmem, hxn', (Finset.mem_sdiff.mp (hN B' hmem hsN')).2, hs'n', hem'⟩
        rcases hcor with hcor1 | hcor2
        · have h1 : (if s ∈ Nstar v ∧ NearSeg (C_move : ℝ) x s' z then (1 : ℝ) else 0) = 1 :=
            if_pos ⟨hs_star, hcor1⟩
          have h0 : 0 ≤ (if s ∈ Nstar v ∧ NearSeg (C_move : ℝ) s' s z then (1 : ℝ) else 0) := by
            split_ifs <;> norm_num
          nlinarith
        · have h2 : (if s ∈ Nstar v ∧ NearSeg (C_move : ℝ) s' s z then (1 : ℝ) else 0) = 1 :=
            if_pos ⟨hs_star, hcor2⟩
          have h0 : 0 ≤ (if s ∈ Nstar v ∧ NearSeg (C_move : ℝ) x s' z then (1 : ℝ) else 0) := by
            split_ifs <;> norm_num
          nlinarith
      · have hzero : ∑ B' ∈ ℬ, (if Good B' s s' x e then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun B' hB' => if_neg (fun hG => hex ⟨B', hB', hG⟩)
        rw [hzero]
        have hnn1 : 0 ≤ (if s ∈ Nstar v ∧ NearSeg (C_move : ℝ) s' s z then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        have hnn2 : 0 ≤ (if s ∈ Nstar v ∧ NearSeg (C_move : ℝ) x s' z then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        nlinarith
    have hK1 : (∑ s : CellPt L₁ L₂, ∑ s' : CellPt L₁ L₂, ∑ x : CellPt L₁ L₂,
        if s ∈ Nstar v ∧ NearSeg (C_move : ℝ) s' s z then (1 : ℝ) else 0) ≤
        2304 * (C_move : ℝ) * D ^ 2 * Real.sqrt ϑ₁ * (l : ℝ) := by
      have heq1 : (∑ s : CellPt L₁ L₂, ∑ s' : CellPt L₁ L₂, ∑ x : CellPt L₁ L₂,
          if s ∈ Nstar v ∧ NearSeg (C_move : ℝ) s' s z then (1 : ℝ) else 0) =
          D * ∑ s ∈ Nstar v,
            ((Finset.univ.filter fun s' : CellPt L₁ L₂ => NearSeg (C_move : ℝ) s s' z).card : ℝ) := by
        calc _
            = ∑ s : CellPt L₁ L₂, ∑ s' : CellPt L₁ L₂,
                D * (if s ∈ Nstar v ∧ NearSeg (C_move : ℝ) s' s z then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              have hc : ((Fintype.card (CellPt L₁ L₂) : ℕ) : ℝ) = D := by
                simp only [D, CellPt, Fintype.card_prod, Fintype.card_fin]
              rw [hc]
          _ = D * ∑ s : CellPt L₁ L₂, ∑ s' : CellPt L₁ L₂,
                if s ∈ Nstar v ∧ NearSeg (C_move : ℝ) s' s z then (1 : ℝ) else 0 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
          _ = D * ∑ s ∈ Nstar v, ∑ s' : CellPt L₁ L₂,
                if NearSeg (C_move : ℝ) s s' z then (1 : ℝ) else 0 := by
              congr 1
              have hrhs : (∑ s ∈ Nstar v, ∑ s' : CellPt L₁ L₂,
                    if NearSeg (C_move : ℝ) s s' z then (1 : ℝ) else 0) =
                  ∑ s : CellPt L₁ L₂, if s ∈ Nstar v then
                    ∑ s' : CellPt L₁ L₂, if NearSeg (C_move : ℝ) s s' z then (1 : ℝ) else 0 else 0 := by
                calc (∑ s ∈ Nstar v, ∑ s' : CellPt L₁ L₂,
                        if NearSeg (C_move : ℝ) s s' z then (1 : ℝ) else 0)
                    = ∑ s ∈ Finset.univ.filter (fun s => s ∈ Nstar v), ∑ s' : CellPt L₁ L₂,
                        if NearSeg (C_move : ℝ) s s' z then (1 : ℝ) else 0 :=
                      Finset.sum_congr (by ext s; simp) fun _ _ => rfl
                  _ = _ := by rw [Finset.sum_filter]
              rw [hrhs]
              refine Finset.sum_congr rfl fun s _ => ?_
              by_cases hs : s ∈ Nstar v
              · rw [if_pos hs]
                refine Finset.sum_congr rfl fun s' _ => ?_
                by_cases hns : NearSeg (C_move : ℝ) s' s z
                · rw [if_pos ⟨hs, hns⟩, if_pos (nearSeg_symm hns)]
                · rw [if_neg (fun h => hns h.2), if_neg (fun h => hns (nearSeg_symm h))]
              · rw [if_neg hs]
                exact Finset.sum_eq_zero fun s' _ => if_neg (fun h => hs h.1)
          _ = _ := by
              congr 1
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun s' _ => ?_
              by_cases hns : NearSeg (C_move : ℝ) s s' z <;> simp [hns]
      rw [heq1]
      have hsqrt_Nstar : Real.sqrt ((Nstar v).card : ℝ) ≤ 2 * Real.sqrt ϑ₁ * (l : ℝ) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have h1 : ((Nstar v).card : ℝ) ≤ ϑ₁ * D := hNstar v
        have h2 : ϑ₁ * D ≤ ϑ₁ * (4 * (l : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hD_hi hϑ0
        have h2' : ϑ₁ * (4 * (l : ℝ) ^ 2) = 4 * ϑ₁ * (l : ℝ) ^ 2 := by ring
        have hsq : (2 * Real.sqrt ϑ₁ * (l : ℝ)) ^ 2 = 4 * ϑ₁ * (l : ℝ) ^ 2 := by
          calc (2 * Real.sqrt ϑ₁ * (l : ℝ)) ^ 2
              = 4 * (Real.sqrt ϑ₁ * Real.sqrt ϑ₁) * (l : ℝ) ^ 2 := by ring
            _ = 4 * ϑ₁ * (l : ℝ) ^ 2 := by rw [Real.mul_self_sqrt hϑ0]
        linarith
      have hsum_s : ∑ s ∈ Nstar v,
          ((Finset.univ.filter fun s' : CellPt L₁ L₂ => NearSeg (C_move : ℝ) s s' z).card : ℝ) ≤
          72 * (C_move : ℝ) * D * (16 * Real.sqrt ((Nstar v).card : ℝ)) := by
        calc _
            ≤ ∑ s ∈ Nstar v,
                72 * (C_move : ℝ) * D * ((1 : ℝ) / (1 + (cellDist z s : ℝ))) := by
              refine Finset.sum_le_sum fun s _ => ?_
              have hc := card_nearSeg_le hCmR s z
              have h1d : (0 : ℝ) < 1 + (cellDist z s : ℝ) := by positivity
              have hstep : 18 * (C_move : ℝ) * ((max L₁ L₂ : ℕ) : ℝ) ^ 2 / (1 + (cellDist z s : ℝ)) ≤
                  72 * (C_move : ℝ) * D * ((1 : ℝ) / (1 + (cellDist z s : ℝ))) := by
                rw [mul_one_div, div_le_div_iff₀ h1d h1d]
                have hmul : 18 * (C_move : ℝ) * ((max L₁ L₂ : ℕ) : ℝ) ^ 2 ≤ 72 * (C_move : ℝ) * D := by
                  calc 18 * (C_move : ℝ) * ((max L₁ L₂ : ℕ) : ℝ) ^ 2
                      ≤ 18 * (C_move : ℝ) * (4 * D) :=
                        mul_le_mul_of_nonneg_left hMsq_le (by positivity)
                    _ = 72 * (C_move : ℝ) * D := by ring
                exact mul_le_mul_of_nonneg_right hmul h1d.le
              exact hc.trans hstep
          _ = 72 * (C_move : ℝ) * D * ∑ s ∈ Nstar v, (1 : ℝ) / (1 + (cellDist z s : ℝ)) := by
              rw [← Finset.mul_sum]
          _ ≤ 72 * (C_move : ℝ) * D * (16 * Real.sqrt ((Nstar v).card : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_inv_cellDist_le_sqrt_card z (Nstar v)) (by positivity)
      have hcoeff_nn : 0 ≤ D * (72 * (C_move : ℝ) * D * 16) := by positivity
      calc _
          ≤ D * (72 * (C_move : ℝ) * D * (16 * Real.sqrt ((Nstar v).card : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_s hD_pos.le
        _ = D * (72 * (C_move : ℝ) * D * 16) * Real.sqrt ((Nstar v).card : ℝ) := by ring
        _ ≤ D * (72 * (C_move : ℝ) * D * 16) * (2 * Real.sqrt ϑ₁ * (l : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt_Nstar hcoeff_nn
        _ = 2304 * (C_move : ℝ) * D ^ 2 * Real.sqrt ϑ₁ * (l : ℝ) := by ring
    have hK2 : (∑ s : CellPt L₁ L₂, ∑ s' : CellPt L₁ L₂, ∑ x : CellPt L₁ L₂,
        if s ∈ Nstar v ∧ NearSeg (C_move : ℝ) x s' z then (1 : ℝ) else 0) ≤
        2304 * (C_move : ℝ) * D ^ 2 * Real.sqrt ϑ₁ * (l : ℝ) := by
      have heq2 : (∑ s : CellPt L₁ L₂, ∑ s' : CellPt L₁ L₂, ∑ x : CellPt L₁ L₂,
          if s ∈ Nstar v ∧ NearSeg (C_move : ℝ) x s' z then (1 : ℝ) else 0) =
          ((Nstar v).card : ℝ) * ∑ x : CellPt L₁ L₂,
            ((Finset.univ.filter fun s' : CellPt L₁ L₂ => NearSeg (C_move : ℝ) x s' z).card : ℝ) := by
        calc _
            = ∑ s : CellPt L₁ L₂,
                (if s ∈ Nstar v then (1 : ℝ) else 0) *
                (∑ s' : CellPt L₁ L₂, ∑ x : CellPt L₁ L₂,
                  if NearSeg (C_move : ℝ) x s' z then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s' _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases hs : s ∈ Nstar v <;> by_cases hns : NearSeg (C_move : ℝ) x s' z <;> simp [hs, hns]
          _ = (∑ s : CellPt L₁ L₂, if s ∈ Nstar v then (1 : ℝ) else 0) *
                (∑ s' : CellPt L₁ L₂, ∑ x : CellPt L₁ L₂,
                  if NearSeg (C_move : ℝ) x s' z then (1 : ℝ) else 0) := by
              rw [← Finset.sum_mul]
          _ = ((Nstar v).card : ℝ) * ∑ x : CellPt L₁ L₂, ∑ s' : CellPt L₁ L₂,
                if NearSeg (C_move : ℝ) x s' z then (1 : ℝ) else 0 := by
              have hcard_Ns : (∑ s : CellPt L₁ L₂, if s ∈ Nstar v then (1 : ℝ) else 0) =
                  ((Nstar v).card : ℝ) := by
                have hfilt : Nstar v = Finset.univ.filter (fun s : CellPt L₁ L₂ => s ∈ Nstar v) := by
                  ext s; simp
                rw [show ((Nstar v).card : ℝ) =
                    ((Finset.univ.filter (fun s : CellPt L₁ L₂ => s ∈ Nstar v)).card : ℝ) by
                  rw [← hfilt]]
                rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
                refine Finset.sum_congr rfl fun s _ => ?_
                by_cases hs : s ∈ Nstar v <;> simp [hs]
              rw [hcard_Ns, Finset.sum_comm]
          _ = _ := by
              congr 1
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun s' _ => ?_
              by_cases hns : NearSeg (C_move : ℝ) x s' z <;> simp [hns]
      rw [heq2]
      have hsqrt_D : Real.sqrt ((Finset.univ : Finset (CellPt L₁ L₂)).card : ℝ) ≤ 2 * (l : ℝ) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have hc : ((Finset.univ : Finset (CellPt L₁ L₂)).card : ℝ) = D := by
          simp only [D, CellPt, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        rw [hc]
        linarith [show (2 * (l : ℝ)) ^ 2 = 4 * (l : ℝ) ^ 2 by ring]
      have hsum_x : ∑ x : CellPt L₁ L₂,
          ((Finset.univ.filter fun s' : CellPt L₁ L₂ => NearSeg (C_move : ℝ) x s' z).card : ℝ) ≤
          72 * (C_move : ℝ) * D *
            (16 * Real.sqrt ((Finset.univ : Finset (CellPt L₁ L₂)).card : ℝ)) := by
        calc _
            ≤ ∑ x : CellPt L₁ L₂,
                72 * (C_move : ℝ) * D * ((1 : ℝ) / (1 + (cellDist z x : ℝ))) := by
              refine Finset.sum_le_sum fun x _ => ?_
              have hc := card_nearSeg_le hCmR x z
              have h1d : (0 : ℝ) < 1 + (cellDist z x : ℝ) := by positivity
              have hstep : 18 * (C_move : ℝ) * ((max L₁ L₂ : ℕ) : ℝ) ^ 2 / (1 + (cellDist z x : ℝ)) ≤
                  72 * (C_move : ℝ) * D * ((1 : ℝ) / (1 + (cellDist z x : ℝ))) := by
                rw [mul_one_div, div_le_div_iff₀ h1d h1d]
                have hmul : 18 * (C_move : ℝ) * ((max L₁ L₂ : ℕ) : ℝ) ^ 2 ≤ 72 * (C_move : ℝ) * D := by
                  calc 18 * (C_move : ℝ) * ((max L₁ L₂ : ℕ) : ℝ) ^ 2
                      ≤ 18 * (C_move : ℝ) * (4 * D) :=
                        mul_le_mul_of_nonneg_left hMsq_le (by positivity)
                    _ = 72 * (C_move : ℝ) * D := by ring
                exact mul_le_mul_of_nonneg_right hmul h1d.le
              exact hc.trans hstep
          _ = 72 * (C_move : ℝ) * D * ∑ x ∈ (Finset.univ : Finset (CellPt L₁ L₂)),
                (1 : ℝ) / (1 + (cellDist z x : ℝ)) := by
              rw [← Finset.mul_sum]
          _ ≤ 72 * (C_move : ℝ) * D *
                (16 * Real.sqrt ((Finset.univ : Finset (CellPt L₁ L₂)).card : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_inv_cellDist_le_sqrt_card z Finset.univ) (by positivity)
      have hNstar_le : ((Nstar v).card : ℝ) ≤ Real.sqrt ϑ₁ * D :=
        (hNstar v).trans (mul_le_mul_of_nonneg_right hϑ_le_sqrt hD_pos.le)
      have hsum_x_le : ∑ x : CellPt L₁ L₂,
          ((Finset.univ.filter fun s' : CellPt L₁ L₂ => NearSeg (C_move : ℝ) x s' z).card : ℝ) ≤
          2304 * (C_move : ℝ) * D * (l : ℝ) := by
        have hcoeff_nn : 0 ≤ 72 * (C_move : ℝ) * D * 16 := by positivity
        calc _ ≤ 72 * (C_move : ℝ) * D *
              (16 * Real.sqrt ((Finset.univ : Finset (CellPt L₁ L₂)).card : ℝ)) := hsum_x
          _ = 72 * (C_move : ℝ) * D * 16 *
              Real.sqrt ((Finset.univ : Finset (CellPt L₁ L₂)).card : ℝ) := by ring
          _ ≤ 72 * (C_move : ℝ) * D * 16 * (2 * (l : ℝ)) :=
              mul_le_mul_of_nonneg_left hsqrt_D hcoeff_nn
          _ = 2304 * (C_move : ℝ) * D * (l : ℝ) := by ring
      calc _
          ≤ (Real.sqrt ϑ₁ * D) * (2304 * (C_move : ℝ) * D * (l : ℝ)) :=
            mul_le_mul hNstar_le hsum_x_le
              (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
        _ = 2304 * (C_move : ℝ) * D ^ 2 * Real.sqrt ϑ₁ * (l : ℝ) := by ring
    calc ∑ s, ∑ s', ∑ x, ∑ B' ∈ ℬ, (if Good B' s s' x e then (1 : ℝ) else 0)
        ≤ ∑ s, ∑ s', ∑ x,
            ((C_move : ℝ) * (if s ∈ Nstar v ∧ NearSeg (C_move : ℝ) s' s z then (1 : ℝ) else 0) +
             (C_move : ℝ) * (if s ∈ Nstar v ∧ NearSeg (C_move : ℝ) x s' z then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun s' _ =>
            Finset.sum_le_sum fun x _ => hinner_B' s s' x
      _ = (C_move : ℝ) * (∑ s, ∑ s', ∑ x,
            if s ∈ Nstar v ∧ NearSeg (C_move : ℝ) s' s z then (1 : ℝ) else 0) +
          (C_move : ℝ) * (∑ s, ∑ s', ∑ x,
            if s ∈ Nstar v ∧ NearSeg (C_move : ℝ) x s' z then (1 : ℝ) else 0) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (C_move : ℝ) * (2304 * (C_move : ℝ) * D ^ 2 * Real.sqrt ϑ₁ * (l : ℝ)) +
          (C_move : ℝ) * (2304 * (C_move : ℝ) * D ^ 2 * Real.sqrt ϑ₁ * (l : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hK1 (by positivity))
            (mul_le_mul_of_nonneg_left hK2 (by positivity))
      _ = 4608 * (C_move : ℝ) ^ 2 * D ^ 2 * Real.sqrt ϑ₁ * (l : ℝ) := by ring
  have hsum_e_le :
      (∑ e : LabelVertex L₁ L₂ × LabelVertex L₁ L₂,
        (∑ s : CellPt L₁ L₂, ∑ s' : CellPt L₁ L₂, ∑ x : CellPt L₁ L₂,
          ∑ B' ∈ ℬ, if Good B' s s' x e then (1 : ℝ) else 0) * Eval e) ≤
      4608 * (C_move : ℝ) ^ 2 * D ^ 2 * Real.sqrt ϑ₁ * (l : ℝ) * labelEdgeKin g := by
    calc _
        ≤ ∑ e : LabelVertex L₁ L₂ × LabelVertex L₁ L₂,
            (4608 * (C_move : ℝ) ^ 2 * D ^ 2 * Real.sqrt ϑ₁ * (l : ℝ)) * Eval e :=
          Finset.sum_le_sum fun e _ =>
            mul_le_mul_of_nonneg_right (hKe e) (hEval_nonneg e)
      _ = (4608 * (C_move : ℝ) ^ 2 * D ^ 2 * Real.sqrt ϑ₁ * (l : ℝ)) *
            ∑ e : LabelVertex L₁ L₂ × LabelVertex L₁ L₂, Eval e := by
          rw [← Finset.mul_sum]
      _ = 4608 * (C_move : ℝ) ^ 2 * D ^ 2 * Real.sqrt ϑ₁ * (l : ℝ) * labelEdgeKin g := by
          rw [hEval_sum]
  have hcancel : (3 / D ^ 2) * ((C_move : ℝ) * (l : ℝ)) *
      (4608 * (C_move : ℝ) ^ 2 * D ^ 2 * Real.sqrt ϑ₁ * (l : ℝ) * labelEdgeKin g) =
      13824 * (C_move : ℝ) ^ 3 * Real.sqrt ϑ₁ * (l : ℝ) ^ 2 * labelEdgeKin g := by
    have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD_pos.ne'
    calc (3 / D ^ 2) * ((C_move : ℝ) * (l : ℝ)) *
          (4608 * (C_move : ℝ) ^ 2 * D ^ 2 * Real.sqrt ϑ₁ * (l : ℝ) * labelEdgeKin g)
        = (D ^ 2 / D ^ 2) *
            (13824 * (C_move : ℝ) ^ 3 * Real.sqrt ϑ₁ * (l : ℝ) ^ 2 * labelEdgeKin g) := by ring
      _ = 13824 * (C_move : ℝ) ^ 3 * Real.sqrt ϑ₁ * (l : ℝ) ^ 2 * labelEdgeKin g := by
          rw [div_self hD2, one_mul]
  have hMain : MainSum ≤
      13824 * (C_move : ℝ) ^ 3 * Real.sqrt ϑ₁ * (l : ℝ) ^ 2 * labelEdgeKin g := by
    calc MainSum
        ≤ (3 / D ^ 2) * ((C_move : ℝ) * (l : ℝ)) *
            ∑ B' ∈ ℬ, ∑ s ∈ N B', ∑ s' ∈ Finset.univ \ B',
              if s = s' then (0 : ℝ) else
                ∑ x ∈ Finset.univ \ insert s (insert s' B'),
                  ∑ e : LabelVertex L₁ L₂ × LabelVertex L₁ L₂,
                    if e ∈ pathEdges (P x s s' B') then Eval e else 0 := hMain_step1
      _ = (3 / D ^ 2) * ((C_move : ℝ) * (l : ℝ)) *
            ∑ B' ∈ ℬ, ∑ s : CellPt L₁ L₂, ∑ s' : CellPt L₁ L₂, ∑ x : CellPt L₁ L₂,
              ∑ e : LabelVertex L₁ L₂ × LabelVertex L₁ L₂,
                if Good B' s s' x e then Eval e else 0 := by
            congr 1
            exact Finset.sum_congr rfl fun B' hB' => hMain_good B' hB'
      _ = (3 / D ^ 2) * ((C_move : ℝ) * (l : ℝ)) *
            ∑ e : LabelVertex L₁ L₂ × LabelVertex L₁ L₂,
              (∑ s : CellPt L₁ L₂, ∑ s' : CellPt L₁ L₂, ∑ x : CellPt L₁ L₂,
                ∑ B' ∈ ℬ, if Good B' s s' x e then (1 : ℝ) else 0) * Eval e := by
            rw [hswap_e]
      _ ≤ (3 / D ^ 2) * ((C_move : ℝ) * (l : ℝ)) *
            (4608 * (C_move : ℝ) ^ 2 * D ^ 2 * Real.sqrt ϑ₁ * (l : ℝ) * labelEdgeKin g) :=
            mul_le_mul_of_nonneg_left hsum_e_le (by positivity)
      _ = 13824 * (C_move : ℝ) ^ 3 * Real.sqrt ϑ₁ * (l : ℝ) ^ 2 * labelEdgeKin g := hcancel
  exact hsplit_main_bdy.trans (add_le_add hMain hBdy)

end SquareTJ.SingletsSmallSet
