-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Local
public import WeakExchange.Neighbors
import Mathlib

/-!
# Stopped graph walks and coordinate geodesics on the periodic torus

This module develops two foundational layers for Lemma 9.2:
1. A general stopped-walk estimate on any finite simple graph `G` with values in a normed
   abelian group `H`: along any duplicate-free walk in `E`, `‖F z - F z'‖²` is bounded
   by the squared differences along allowed free bonds and wall bonds together with at most
   the first and last stops' adjacent marked sites.
2. Canonical coordinate-by-coordinate shortest paths `torusPath z z'` on `Site D L`,
   establishing duplicate-freeness, graph adjacency, step count, and `torusMaxDist` bounds.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Paths

open HubbardCoexistence HubbardFerro HubbardSurface

/-! ## General stopped walks on a simple graph -/

section StoppedWalk

/-- Consecutive directed bonds along a vertex list. -/
def walkBonds {V : Type*} : List V → List (V × V)
  | [] => []
  | [_] => []
  | x :: y :: rest => (x, y) :: walkBonds (y :: rest)

@[simp] lemma walkBonds_nil {V : Type*} : walkBonds ([] : List V) = [] := rfl
@[simp] lemma walkBonds_singleton {V : Type*} (x : V) : walkBonds [x] = [] := rfl
@[simp] lemma walkBonds_cons_cons {V : Type*} (x y : V) (rest : List V) :
    walkBonds (x :: y :: rest) = (x, y) :: walkBonds (y :: rest) := rfl

lemma walkBonds_mem_endpoints {V : Type*} {γ : List V} {e : V × V} (he : e ∈ walkBonds γ) :
    e.1 ∈ γ ∧ e.2 ∈ γ := by
  induction γ with
  | nil => simp at he
  | cons x rest ih =>
    cases rest with
    | nil => simp at he
    | cons y tail =>
      simp only [walkBonds_cons_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
      · obtain ⟨h1, h2⟩ := ih he'
        exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

lemma walkBonds_nodup {V : Type*} {γ : List V} (hnd : γ.Nodup) : (walkBonds γ).Nodup := by
  induction γ with
  | nil => simp
  | cons x rest ih =>
    cases rest with
    | nil => simp
    | cons y tail =>
      rw [List.nodup_cons] at hnd
      rw [walkBonds_cons_cons, List.nodup_cons]
      refine ⟨fun hmem => hnd.1 (walkBonds_mem_endpoints hmem).1, ih hnd.2⟩

lemma walkBonds_append_cons {V : Type*} (l : List V) (w : V) (r : List V) :
    walkBonds (l ++ w :: r) = walkBonds (l ++ [w]) ++ walkBonds (w :: r) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      simp only [List.cons_append, walkBonds_cons_cons]
      rw [← List.cons_append, ih, List.cons_append]

lemma walkBonds_reverse {V : Type*} (γ : List V) :
    walkBonds γ.reverse = (walkBonds γ).reverse.map Prod.swap := by
  induction γ with
  | nil => simp
  | cons x rest ih =>
    cases rest with
    | nil => simp
    | cons y tail =>
      have hrev : (x :: y :: tail).reverse = tail.reverse ++ y :: [x] := by
        simp [List.reverse_cons, List.append_assoc]
      have hrev' : (y :: tail).reverse = tail.reverse ++ [y] := by
        simp [List.reverse_cons]
      rw [hrev, walkBonds_append_cons, ← hrev', ih]
      simp [Prod.swap]

variable {V : Type*} [DecidableEq V]
variable {H : Type*} [NormedAddCommGroup H]

/-- A site `x ∈ E` is marked if it is not a stop, `F x ≠ 0`, and it has a neighbor in `E`
that is a stop. -/
def IsMarkedSite (G : SimpleGraph V) (E : Finset V) (stop : V → Prop) (F : V → H) (x : V) : Prop :=
  x ∈ E ∧ ¬ stop x ∧ F x ≠ 0 ∧ ∃ y ∈ E, G.Adj x y ∧ stop y

/-- Oriented nearest-neighbor bond in `E` with neither endpoint a stop. -/
def IsAllowedBond (G : SimpleGraph V) (E : Finset V) (stop : V → Prop) (e : V × V) : Prop :=
  e.1 ∈ E ∧ e.2 ∈ E ∧ G.Adj e.1 e.2 ∧ ¬ stop e.1 ∧ ¬ stop e.2

/-- Allowed bond inside a single cell (not crossing a wall). -/
def IsFreeBond (G : SimpleGraph V) (E : Finset V) (stop : V → Prop)
    (wall : V → V → Prop) (e : V × V) : Prop :=
  IsAllowedBond G E stop e ∧ ¬ wall e.1 e.2

/-- Allowed bond crossing between distinct cells (a wall bond). -/
def IsWallBond (G : SimpleGraph V) (E : Finset V) (stop : V → Prop)
    (wall : V → V → Prop) (e : V × V) : Prop :=
  IsAllowedBond G E stop e ∧ wall e.1 e.2

instance (G : SimpleGraph V) [DecidableRel G.Adj] (E : Finset V)
    (stop : V → Prop) [DecidablePred stop] :
    DecidablePred (IsAllowedBond G E stop) := fun e => by
  unfold IsAllowedBond; infer_instance

instance (G : SimpleGraph V) [DecidableRel G.Adj] (E : Finset V)
    (stop : V → Prop) [DecidablePred stop] (wall : V → V → Prop) [DecidableRel wall] :
    DecidablePred (IsFreeBond G E stop wall) := fun e => by
  unfold IsFreeBond; infer_instance

instance (G : SimpleGraph V) [DecidableRel G.Adj] (E : Finset V)
    (stop : V → Prop) [DecidablePred stop] (wall : V → V → Prop) [DecidableRel wall] :
    DecidablePred (IsWallBond G E stop wall) := fun e => by
  unfold IsWallBond; infer_instance

/-- Filtered finset of marked sites in `Y`. -/
def markedSites (G : SimpleGraph V) (E Y : Finset V) (stop : V → Prop) (F : V → H) : Finset V :=
  @Finset.filter V (IsMarkedSite G E stop F) (Classical.decPred _) Y

omit [DecidableEq V] in
lemma mem_markedSites {G : SimpleGraph V} {E Y : Finset V} {stop : V → Prop} {F : V → H} {x : V} :
    x ∈ markedSites G E Y stop F ↔ x ∈ Y ∧ IsMarkedSite G E stop F x := by
  unfold markedSites; exact @Finset.mem_filter V _ (Classical.decPred _) Y x

/-- Sum of `‖F e.1 - F e.2‖` along the non-stopped steps of a walk `γ`. -/
def activeBondSum (stop : V → Prop) [DecidablePred stop] (F : V → H) (γ : List V) : ℝ :=
  (((walkBonds γ).filter fun e => ¬ stop e.1 ∧ ¬ stop e.2).map fun e => ‖F e.1 - F e.2‖).sum

omit [DecidableEq V] in
lemma activeBondSum_nonneg (stop : V → Prop) [DecidablePred stop] (F : V → H) (γ : List V) :
    0 ≤ activeBondSum stop F γ := by
  unfold activeBondSum
  refine List.sum_nonneg ?_
  intro r hr
  rcases List.mem_map.mp hr with ⟨e, _, rfl⟩
  exact norm_nonneg _

omit [DecidableEq V] in
lemma activeBondSum_reverse (stop : V → Prop) [DecidablePred stop] (F : V → H) (γ : List V) :
    activeBondSum stop F γ.reverse = activeBondSum stop F γ := by
  unfold activeBondSum
  rw [walkBonds_reverse, List.filter_map, List.map_map]
  have hflt : (fun e : V × V => decide (¬ stop e.1 ∧ ¬ stop e.2)) ∘ Prod.swap =
      (fun e : V × V => decide (¬ stop e.1 ∧ ¬ stop e.2)) := by
    funext ⟨x, y⟩
    simp only [Function.comp_apply, Prod.swap]
    by_cases hx : stop x <;> by_cases hy : stop y <;> simp [hx, hy]
  have hfn : ((fun e : V × V => ‖F e.1 - F e.2‖) ∘ Prod.swap) =
      (fun e : V × V => ‖F e.1 - F e.2‖) := by
    funext ⟨x, y⟩; simp [Prod.swap, norm_sub_rev]
  rw [hflt, hfn, List.filter_reverse, List.map_reverse, List.sum_reverse]

omit [DecidableEq V] in
/-- Walking from the start of `γ` up to the first stop bounds `‖F (head γ)‖` by the active
steps together with at most one marked site right before the first stop. -/
lemma norm_head_le_of_has_stop (G : SimpleGraph V) (E : Finset V)
    (stop : V → Prop) [DecidablePred stop] (F : V → H)
    (hzero : ∀ x ∈ E, stop x → F x = 0)
    {γ : List V} (hγ : γ ≠ []) (hE : ∀ x ∈ γ, x ∈ E)
    (hadj : ∀ e ∈ walkBonds γ, G.Adj e.1 e.2) (hhas : ∃ s ∈ γ, stop s) :
    ∃ m : Option V,
      (∀ x ∈ m, x ∈ γ ∧ IsMarkedSite G E stop F x) ∧
      ‖F (γ.head hγ)‖ ≤ activeBondSum stop F γ + m.elim 0 (fun x => ‖F x‖) := by
  induction γ with
  | nil => exact absurd rfl hγ
  | cons z rest ih =>
    by_cases hsz : stop z
    · refine ⟨none, by simp, ?_⟩
      have hz0 : F z = 0 := hzero z (hE z List.mem_cons_self) hsz
      simp [hz0, activeBondSum_nonneg]
    · cases rest with
      | nil =>
        rcases hhas with ⟨s, hs, hss⟩
        simp only [List.mem_singleton] at hs
        exact absurd (hs ▸ hss) hsz
      | cons w tail =>
        by_cases hsw : stop w
        · by_cases hFz : F z = 0
          · refine ⟨none, by simp, ?_⟩
            simp [hFz, activeBondSum_nonneg]
          · refine ⟨some z, ?_, ?_⟩
            · intro x hx
              simp only [Option.mem_def, Option.some.injEq] at hx
              subst hx
              refine ⟨List.mem_cons_self, hE z List.mem_cons_self, hsz, hFz, w,
                hE w (List.mem_cons_of_mem _ List.mem_cons_self),
                hadj (z, w) List.mem_cons_self, hsw⟩
            · simp only [List.head_cons, Option.elim_some]
              linarith [activeBondSum_nonneg stop F (z :: w :: tail)]
        · have hhas' : ∃ s ∈ w :: tail, stop s := by
            rcases hhas with ⟨s, hs, hss⟩
            rcases List.mem_cons.mp hs with rfl | hs'
            · exact absurd hss hsz
            · exact ⟨s, hs', hss⟩
          obtain ⟨m, hm, hbound⟩ := ih (List.cons_ne_nil w tail)
            (fun x hx => hE x (List.mem_cons_of_mem _ hx))
            (fun e he => hadj e (List.mem_cons_of_mem _ he)) hhas'
          refine ⟨m, fun x hx => ⟨List.mem_cons_of_mem _ (hm x hx).1, (hm x hx).2⟩, ?_⟩
          have hact : activeBondSum stop F (z :: w :: tail) =
              ‖F z - F w‖ + activeBondSum stop F (w :: tail) := by
            simp [activeBondSum, hsz, hsw]
          have htri : ‖F z‖ ≤ ‖F z - F w‖ + ‖F w‖ := norm_le_norm_sub_add (F z) (F w)
          simp only [List.head_cons] at hbound ⊢
          linarith

omit [DecidableEq V] in
/-- Along any walk `γ` in `E`, `‖F (head γ) - F (last γ)‖` is bounded by the active bond sum
plus at most two marked site norms (from the first and last stops, if any stop occurs). -/
lemma norm_sub_le_stopped_walk (G : SimpleGraph V) (E : Finset V)
    (stop : V → Prop) [DecidablePred stop] (F : V → H)
    (hzero : ∀ x ∈ E, stop x → F x = 0)
    {γ : List V} (hγ : γ ≠ []) (hE : ∀ x ∈ γ, x ∈ E)
    (hadj : ∀ e ∈ walkBonds γ, G.Adj e.1 e.2) :
    ∃ m₁ m₂ : Option V,
      (∀ x ∈ m₁, x ∈ γ ∧ IsMarkedSite G E stop F x) ∧
      (∀ x ∈ m₂, x ∈ γ ∧ IsMarkedSite G E stop F x) ∧
      ‖F (γ.head hγ) - F (γ.getLast hγ)‖ ≤
        activeBondSum stop F γ + m₁.elim 0 (fun x => ‖F x‖) + m₂.elim 0 (fun x => ‖F x‖) := by
  induction γ with
  | nil => exact absurd rfl hγ
  | cons z rest ih =>
    cases rest with
    | nil =>
      refine ⟨none, none, by simp, by simp, ?_⟩
      simp [activeBondSum_nonneg]
    | cons w tail =>
      by_cases hsz : stop z
      · have hz0 : F z = 0 := hzero z (hE z List.mem_cons_self) hsz
        have hrev_ne : (z :: w :: tail).reverse ≠ [] :=
          List.reverse_ne_nil_iff.mpr (List.cons_ne_nil _ _)
        have hadj_rev : ∀ e ∈ walkBonds (z :: w :: tail).reverse, G.Adj e.1 e.2 := by
          intro e he
          rw [walkBonds_reverse, List.mem_map] at he
          rcases he with ⟨e', he', rfl⟩
          exact (G.adj_comm _ _).mp (hadj e' (List.mem_reverse.mp he'))
        obtain ⟨m₂, hm₂, hb₂⟩ := norm_head_le_of_has_stop G E stop F hzero hrev_ne
          (fun x hx => hE x (List.mem_reverse.mp hx)) hadj_rev
          ⟨z, List.mem_reverse.mpr List.mem_cons_self, hsz⟩
        refine ⟨none, m₂, by simp,
          fun x hx => ⟨List.mem_reverse.mp (hm₂ x hx).1, (hm₂ x hx).2⟩, ?_⟩
        have hhead_rev : (z :: w :: tail).reverse.head hrev_ne = (z :: w :: tail).getLast hγ :=
          List.head_reverse _
        rw [hhead_rev, activeBondSum_reverse] at hb₂
        simp only [List.head_cons, hz0, zero_sub, norm_neg, Option.elim_none, add_zero]
        exact hb₂
      · by_cases hsw : stop w
        · have hrev_ne : (w :: tail).reverse ≠ [] :=
            List.reverse_ne_nil_iff.mpr (List.cons_ne_nil _ _)
          have hadj_rev : ∀ e ∈ walkBonds (w :: tail).reverse, G.Adj e.1 e.2 := by
            intro e he
            rw [walkBonds_reverse, List.mem_map] at he
            rcases he with ⟨e', he', rfl⟩
            exact (G.adj_comm _ _).mp (hadj e' (List.mem_cons_of_mem _ (List.mem_reverse.mp he')))
          obtain ⟨m₂, hm₂, hb₂⟩ := norm_head_le_of_has_stop G E stop F hzero hrev_ne
            (fun x hx => hE x (List.mem_cons_of_mem _ (List.mem_reverse.mp hx))) hadj_rev
            ⟨w, List.mem_reverse.mpr List.mem_cons_self, hsw⟩
          have hhead_rev : (w :: tail).reverse.head hrev_ne =
              (w :: tail).getLast (List.cons_ne_nil w tail) := List.head_reverse _
          rw [hhead_rev, activeBondSum_reverse] at hb₂
          have hact : activeBondSum stop F (z :: w :: tail) = activeBondSum stop F (w :: tail) := by
            simp [activeBondSum, hsw]
          have hlast : (z :: w :: tail).getLast hγ =
              (w :: tail).getLast (List.cons_ne_nil w tail) := List.getLast_cons_cons
          have htri : ‖F z - F ((z :: w :: tail).getLast hγ)‖ ≤
              ‖F z‖ + ‖F ((w :: tail).getLast (List.cons_ne_nil w tail))‖ := by
            rw [hlast]; exact norm_sub_le _ _
          by_cases hFz : F z = 0
          · refine ⟨none, m₂, by simp, fun x hx =>
              ⟨List.mem_cons_of_mem _ (List.mem_reverse.mp (hm₂ x hx).1), (hm₂ x hx).2⟩, ?_⟩
            simp only [List.head_cons, hFz, norm_zero, Option.elim_none] at htri ⊢
            linarith
          · refine ⟨some z, m₂, ?_, fun x hx =>
              ⟨List.mem_cons_of_mem _ (List.mem_reverse.mp (hm₂ x hx).1), (hm₂ x hx).2⟩, ?_⟩
            · intro x hx
              simp only [Option.mem_def, Option.some.injEq] at hx
              subst hx
              exact ⟨List.mem_cons_self, hE z List.mem_cons_self, hsz, hFz, w,
                hE w (List.mem_cons_of_mem _ List.mem_cons_self),
                hadj (z, w) List.mem_cons_self, hsw⟩
            · simp only [List.head_cons, Option.elim_some]
              linarith
        · obtain ⟨m₁, m₂, hm₁, hm₂, hb⟩ := ih (List.cons_ne_nil w tail)
            (fun x hx => hE x (List.mem_cons_of_mem _ hx))
            (fun e he => hadj e (List.mem_cons_of_mem _ he))
          refine ⟨m₁, m₂,
            fun x hx => ⟨List.mem_cons_of_mem _ (hm₁ x hx).1, (hm₁ x hx).2⟩,
            fun x hx => ⟨List.mem_cons_of_mem _ (hm₂ x hx).1, (hm₂ x hx).2⟩, ?_⟩
          have hact : activeBondSum stop F (z :: w :: tail) =
              ‖F z - F w‖ + activeBondSum stop F (w :: tail) := by
            simp [activeBondSum, hsz, hsw]
          have hlast : (z :: w :: tail).getLast hγ =
              (w :: tail).getLast (List.cons_ne_nil w tail) := List.getLast_cons_cons
          simp only [List.head_cons] at hb ⊢
          rw [hlast]
          have htri : ‖F z - F ((w :: tail).getLast (List.cons_ne_nil w tail))‖ ≤
              ‖F z - F w‖ + ‖F w - F ((w :: tail).getLast (List.cons_ne_nil w tail))‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
          linarith

private lemma list_sum_map_eq_finset_sum {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) (f : α → ℝ) : (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∉ rest.toFinset := by simpa using hnd.1
    rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert ha, ih hnd.2]

/-- Squared stopped-walk inequality on any duplicate-free walk `γ` in `E`, decomposed into
free bonds, wall bonds, and marked sites along `γ` with explicit constants `3, 3, 12`. -/
theorem norm_sub_sq_le_stopped_walk (G : SimpleGraph V) [DecidableRel G.Adj]
    (E : Finset V) (stop : V → Prop) [DecidablePred stop]
    (wall : V → V → Prop) [DecidableRel wall] (F : V → H)
    (hzero : ∀ x ∈ E, stop x → F x = 0)
    {γ : List V} (hγ : γ ≠ []) (hnd : γ.Nodup) (hE : ∀ x ∈ γ, x ∈ E)
    (hadj : ∀ e ∈ walkBonds γ, G.Adj e.1 e.2) :
    let B := (walkBonds γ).toFinset
    let B_free := B.filter (IsFreeBond G E stop wall)
    let B_wall := B.filter (IsWallBond G E stop wall)
    let M_sites := markedSites G E γ.toFinset stop F
    ‖F (γ.head hγ) - F (γ.getLast hγ)‖ ^ 2 ≤
      3 * (B_free.card : ℝ) * (∑ e ∈ B_free, ‖F e.1 - F e.2‖ ^ 2) +
      3 * (B_wall.card : ℝ) * (∑ e ∈ B_wall, ‖F e.1 - F e.2‖ ^ 2) +
      12 * (∑ x ∈ M_sites, ‖F x‖ ^ 2) := by
  intro B B_free B_wall M_sites
  obtain ⟨m₁, m₂, hm₁, hm₂, hlin⟩ := norm_sub_le_stopped_walk G E stop F hzero hγ hE hadj
  have hnd_flt : ((walkBonds γ).filter fun e => ¬ stop e.1 ∧ ¬ stop e.2).Nodup :=
    (walkBonds_nodup hnd).filter _
  have hact_eq : activeBondSum stop F γ =
      (∑ e ∈ B_free, ‖F e.1 - F e.2‖) + (∑ e ∈ B_wall, ‖F e.1 - F e.2‖) := by
    unfold activeBondSum
    rw [list_sum_map_eq_finset_sum hnd_flt, List.toFinset_filter]
    simp only [decide_eq_true_eq]
    have hunion : B.filter (fun e => ¬ stop e.1 ∧ ¬ stop e.2) = B_free ∪ B_wall := by
      ext e
      simp only [B, B_free, B_wall, Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
      unfold IsFreeBond IsWallBond IsAllowedBond
      constructor
      · rintro ⟨he, hns1, hns2⟩
        have heE := walkBonds_mem_endpoints he
        have hall : e.1 ∈ E ∧ e.2 ∈ E ∧ G.Adj e.1 e.2 ∧ ¬ stop e.1 ∧ ¬ stop e.2 :=
          ⟨hE _ heE.1, hE _ heE.2, hadj e he, hns1, hns2⟩
        by_cases hw : wall e.1 e.2
        · exact Or.inr ⟨he, hall, hw⟩
        · exact Or.inl ⟨he, hall, hw⟩
      · rintro (⟨he, hall, _⟩ | ⟨he, hall, _⟩) <;> exact ⟨he, hall.2.2.2.1, hall.2.2.2.2⟩
    have hdisj : Disjoint B_free B_wall := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have hf1 : IsFreeBond G E stop wall e := (Finset.mem_filter.mp h1).2
      have hf2 : IsWallBond G E stop wall e := (Finset.mem_filter.mp h2).2
      exact hf1.2 hf2.2
    change ∑ e ∈ B.filter (fun e => ¬ stop e.1 ∧ ¬ stop e.2), ‖F e.1 - F e.2‖ = _
    rw [hunion, Finset.sum_union hdisj]
  have hm_sq : ∀ m : Option V, (∀ x ∈ m, x ∈ γ ∧ IsMarkedSite G E stop F x) →
      (m.elim 0 (fun x => ‖F x‖)) ^ 2 ≤ ∑ x ∈ M_sites, ‖F x‖ ^ 2 := by
    intro m hm
    cases m with
    | none =>
      simp only [Option.elim_none, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    | some x =>
      simp only [Option.elim_some]
      obtain ⟨hxγ, hxm⟩ := hm x rfl
      have hxM : x ∈ M_sites := mem_markedSites.mpr ⟨List.mem_toFinset.mpr hxγ, hxm⟩
      exact Finset.single_le_sum (f := fun y => ‖F y‖ ^ 2) (fun _ _ => sq_nonneg _) hxM
  let S_f := ∑ e ∈ B_free, ‖F e.1 - F e.2‖
  let S_w := ∑ e ∈ B_wall, ‖F e.1 - F e.2‖
  let S_m := m₁.elim 0 (fun x => ‖F x‖) + m₂.elim 0 (fun x => ‖F x‖)
  have h1 : ‖F (γ.head hγ) - F (γ.getLast hγ)‖ ≤ S_f + S_w + S_m := by
    rw [hact_eq] at hlin; unfold S_f S_w S_m; linarith
  have hsq : ‖F (γ.head hγ) - F (γ.getLast hγ)‖ ^ 2 ≤ 3 * S_f ^ 2 + 3 * S_w ^ 2 + 3 * S_m ^ 2 := by
    have hnn := norm_nonneg (F (γ.head hγ) - F (γ.getLast hγ))
    have hpow : ‖F (γ.head hγ) - F (γ.getLast hγ)‖ ^ 2 ≤ (S_f + S_w + S_m) ^ 2 :=
      pow_le_pow_left₀ hnn h1 2
    nlinarith [sq_nonneg (S_f - S_w), sq_nonneg (S_f - S_m), sq_nonneg (S_w - S_m)]
  have hcs_f : S_f ^ 2 ≤ (B_free.card : ℝ) * ∑ e ∈ B_free, ‖F e.1 - F e.2‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcs_w : S_w ^ 2 ≤ (B_wall.card : ℝ) * ∑ e ∈ B_wall, ‖F e.1 - F e.2‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcs_m : S_m ^ 2 ≤ 4 * ∑ x ∈ M_sites, ‖F x‖ ^ 2 := by
    have h1' := hm_sq m₁ hm₁
    have h2' := hm_sq m₂ hm₂
    unfold S_m
    nlinarith [sq_nonneg (m₁.elim 0 (fun x => ‖F x‖) - m₂.elim 0 (fun x => ‖F x‖))]
  linarith

end StoppedWalk

/-! ## Periodic 1D and maximum-norm distances and coordinate geodesics -/

section TorusGeodesic

/-- Shortest 1D cyclic distance between `a` and `b` in `ZMod L`. -/
def torusDist1D {L : ℕ} (a b : ZMod L) : ℕ :=
  min (b - a).val (L - (b - a).val)

@[simp] lemma torusDist1D_self {L : ℕ} [NeZero L] (a : ZMod L) : torusDist1D a a = 0 := by
  simp [torusDist1D]

lemma torusDist1D_comm {L : ℕ} [NeZero L] (a b : ZMod L) :
    torusDist1D a b = torusDist1D b a := by
  unfold torusDist1D
  by_cases h : b - a = 0
  · have h' : a - b = 0 := by linear_combination -h
    simp [h, h']
  · let _ : NeZero (b - a) := ⟨h⟩
    have hneg : a - b = -(b - a) := by ring
    rw [hneg, ZMod.val_neg_of_ne_zero]
    have hlt : (b - a).val < L := ZMod.val_lt _
    have hsub : L - (L - (b - a).val) = (b - a).val := by omega
    rw [hsub, min_comm]

lemma torusDist1D_triangle {L : ℕ} [NeZero L] (a b c : ZMod L) :
    torusDist1D a c ≤ torusDist1D a b + torusDist1D b c := by
  unfold torusDist1D
  have hsum : c - a = (b - a) + (c - b) := by ring
  rw [hsum, ZMod.val_add]
  set u := (b - a).val
  set v := (c - b).val
  have hu : u < L := ZMod.val_lt _
  have hv : v < L := ZMod.val_lt _
  by_cases hlt : u + v < L
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have hdecomp : u + v = (u + v - L) + L := by omega
    have hmod : (u + v) % L = u + v - L := by
      conv_lhs => rw [hdecomp]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; omega

lemma torusDist1D_lt {L : ℕ} [NeZero L] (_hL : 2 ≤ L) (a b : ZMod L) :
    torusDist1D a b < L := by
  unfold torusDist1D
  have := ZMod.val_lt (b - a)
  omega

lemma torusMaxDist_eq_sup {D L : ℕ} [NeZero L] (x y : Site D L) :
    torusMaxDist x y = Finset.univ.sup fun j : Fin D => torusDist1D (x j) (y j) := by
  unfold torusMaxDist
  refine Finset.sup_congr rfl fun j _ => ?_
  rw [torusDist1D_comm]
  rfl

@[simp] lemma torusMaxDist_self {D L : ℕ} [NeZero L] (x : Site D L) :
    torusMaxDist x x = 0 := by
  rw [torusMaxDist_eq_sup]
  simp

lemma torusMaxDist_comm {D L : ℕ} [NeZero L] (x y : Site D L) :
    torusMaxDist x y = torusMaxDist y x := by
  rw [torusMaxDist_eq_sup, torusMaxDist_eq_sup]
  refine Finset.sup_congr rfl fun j _ => torusDist1D_comm _ _

lemma torusMaxDist_triangle {D L : ℕ} [NeZero L] (x y z : Site D L) :
    torusMaxDist x z ≤ torusMaxDist x y + torusMaxDist y z := by
  rw [torusMaxDist_eq_sup]
  refine Finset.sup_le fun j _ => (torusDist1D_triangle (x j) (y j) (z j)).trans ?_
  rw [torusMaxDist_eq_sup x y, torusMaxDist_eq_sup y z]
  exact add_le_add
    (Finset.le_sup (f := fun i => torusDist1D (x i) (y i)) (Finset.mem_univ j))
    (Finset.le_sup (f := fun i => torusDist1D (y i) (z i)) (Finset.mem_univ j))

lemma torusDist1D_le_torusMaxDist {D L : ℕ} [NeZero L] (x y : Site D L) (j : Fin D) :
    torusDist1D (x j) (y j) ≤ torusMaxDist x y := by
  rw [torusMaxDist_eq_sup]
  exact Finset.le_sup (f := fun i => torusDist1D (x i) (y i)) (Finset.mem_univ j)

lemma torusMaxDist_le_one_of_adj {D L : ℕ} [NeZero L] {x y : Site D L}
    (hadj : (torusGraph D L).Adj x y) : torusMaxDist x y ≤ 1 := by
  rw [torusMaxDist_eq_sup]
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨_, j, hstep | hstep⟩ := hadj
  · by_cases hij : i = j
    · subst hij
      have hdiff : y i - x i = 1 := by rw [hstep]; simp
      unfold torusDist1D
      rw [hdiff]
      exact (min_le_left _ _).trans (by
        rw [ZMod.val_one_eq_one_mod]; exact (Nat.mod_le 1 L))
    · have hdiff : y i = x i := by rw [hstep]; simp [Pi.single_eq_of_ne hij]
      rw [hdiff, torusDist1D_self]; exact Nat.zero_le 1
  · by_cases hij : i = j
    · subst hij
      rw [torusDist1D_comm]
      have hdiff : x i - y i = 1 := by rw [hstep]; simp
      unfold torusDist1D
      rw [hdiff]
      exact (min_le_left _ _).trans (by
        rw [ZMod.val_one_eq_one_mod]; exact (Nat.mod_le 1 L))
    · have hdiff : x i = y i := by rw [hstep]; simp [Pi.single_eq_of_ne hij]
      rw [hdiff, torusDist1D_self]; exact Nat.zero_le 1

/-- Direction choice (`+1` when true, `-1` when false) for the shortest 1D geodesic. -/
def goPlus1D {L : ℕ} (a b : ZMod L) : Bool :=
  decide ((b - a).val ≤ L - (b - a).val)

/-- Position after `t` unit steps from `a` toward `b` along the shortest arc of `ZMod L`. -/
def step1D {L : ℕ} (a b : ZMod L) (t : ℕ) : ZMod L :=
  if goPlus1D a b then a + (t : ZMod L) else a - (t : ZMod L)

@[simp] lemma step1D_zero {L : ℕ} (a b : ZMod L) : step1D a b 0 = a := by
  simp [step1D]

lemma step1D_dist {L : ℕ} [NeZero L] (a b : ZMod L) :
    step1D a b (torusDist1D a b) = b := by
  unfold step1D goPlus1D torusDist1D
  by_cases h : (b - a).val ≤ L - (b - a).val
  · simp only [decide_eq_true h, ↓reduceIte, min_eq_left h, ZMod.natCast_zmod_val, add_sub_cancel]
  · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, min_eq_right (le_of_not_ge h)]
    have hlt : (b - a).val < L := ZMod.val_lt _
    rw [Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
    ring

lemma step1D_succ {L : ℕ} (a b : ZMod L) (t : ℕ) :
    step1D a b (t + 1) = step1D a b t + 1 ∨ step1D a b (t + 1) = step1D a b t - 1 := by
  unfold step1D
  split
  · left; push_cast; ring
  · right; push_cast; ring

lemma step1D_inj {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a b : ZMod L} {t₁ t₂ : ℕ}
    (ht₁ : t₁ ≤ torusDist1D a b) (ht₂ : t₂ ≤ torusDist1D a b)
    (heq : step1D a b t₁ = step1D a b t₂) : t₁ = t₂ := by
  have hlt := torusDist1D_lt hL a b
  have hcast : (t₁ : ZMod L) = (t₂ : ZMod L) := by
    unfold step1D at heq
    split at heq
    · linear_combination heq
    · linear_combination -heq
  have hval := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (ht₁.trans_lt hlt), Nat.mod_eq_of_lt (ht₂.trans_lt hlt)] at hval

lemma torusDist1D_step1D_left {L : ℕ} [NeZero L] (a b : ZMod L) (t : ℕ) :
    torusDist1D a (step1D a b t) ≤ t := by
  unfold step1D
  split
  · unfold torusDist1D
    rw [add_sub_cancel_left, ZMod.val_natCast]
    exact (min_le_left _ _).trans (Nat.mod_le t L)
  · rw [torusDist1D_comm]
    unfold torusDist1D
    rw [show a - (a - (t : ZMod L)) = (t : ZMod L) by ring, ZMod.val_natCast]
    exact (min_le_left _ _).trans (Nat.mod_le t L)

lemma torusDist1D_step1D_right {L : ℕ} [NeZero L] (a b : ZMod L) {t : ℕ}
    (ht : t ≤ torusDist1D a b) :
    torusDist1D (step1D a b t) b ≤ torusDist1D a b - t := by
  have hb := (step1D_dist a b).symm
  set δ := torusDist1D a b
  have hsub : ((δ : ZMod L) - (t : ZMod L)) = ((δ - t : ℕ) : ZMod L) := (Nat.cast_sub ht).symm
  by_cases hg : goPlus1D a b = true
  · have h1 : step1D a b t = a + (t : ZMod L) := by simp [step1D, hg]
    have h2 : b = a + (δ : ZMod L) := by rw [hb]; simp [step1D, hg]
    unfold torusDist1D
    rw [h1, h2, show a + (δ : ZMod L) - (a + (t : ZMod L)) = (δ : ZMod L) - (t : ZMod L) by ring,
      hsub, ZMod.val_natCast]
    exact (min_le_left _ _).trans (Nat.mod_le _ L)
  · have h1 : step1D a b t = a - (t : ZMod L) := by simp [step1D, hg]
    have h2 : b = a - (δ : ZMod L) := by rw [hb]; simp [step1D, hg]
    rw [torusDist1D_comm]
    unfold torusDist1D
    rw [h1, h2, show a - (t : ZMod L) - (a - (δ : ZMod L)) = (δ : ZMod L) - (t : ZMod L) by ring,
      hsub, ZMod.val_natCast]
    exact (min_le_left _ _).trans (Nat.mod_le _ L)

/-- Corner waypoint between `z` and `z'` after updating the first `k` coordinates to `z'`. -/
def torusWaypoint {D L : ℕ} (z z' : Site D L) (k : ℕ) : Site D L :=
  fun i => if i.val < k then z' i else z i

@[simp] lemma torusWaypoint_zero {D L : ℕ} (z z' : Site D L) :
    torusWaypoint z z' 0 = z := by
  funext i; simp [torusWaypoint]

@[simp] lemma torusWaypoint_full {D L : ℕ} (z z' : Site D L) :
    torusWaypoint z z' D = z' := by
  funext i; simp [torusWaypoint, i.isLt]

/-- Site along coordinate segment `j` at step `t`. -/
def torusSegPt {D L : ℕ} (z z' : Site D L) (j : Fin D) (t : ℕ) : Site D L :=
  fun i => if i.val < j.val then z' i else if i = j then step1D (z j) (z' j) t else z i

lemma torusSegPt_zero {D L : ℕ} (z z' : Site D L) (j : Fin D) :
    torusSegPt z z' j 0 = torusWaypoint z z' j.val := by
  funext i
  unfold torusSegPt torusWaypoint
  by_cases hlt : i.val < j.val
  · simp [hlt]
  · by_cases heq : i = j
    · subst heq; simp
    · simp [hlt, heq]

lemma torusSegPt_dist {D L : ℕ} [NeZero L] (z z' : Site D L) (j : Fin D) :
    torusSegPt z z' j (torusDist1D (z j) (z' j)) = torusWaypoint z z' (j.val + 1) := by
  funext i
  unfold torusSegPt torusWaypoint
  by_cases hlt : i.val < j.val
  · have hlt' : i.val < j.val + 1 := Nat.lt_succ_of_lt hlt
    simp [hlt, hlt']
  · by_cases heq : i = j
    · subst heq
      simp [step1D_dist]
    · have hlt' : ¬ i.val < j.val + 1 := by
        have hne : i.val ≠ j.val := fun h => heq (Fin.ext h)
        omega
      simp [hlt, heq, hlt']

lemma torusSegPt_adj {D L : ℕ} [NeZero L] (hL : 2 ≤ L) (z z' : Site D L)
    (j : Fin D) (t : ℕ) :
    (torusGraph D L).Adj (torusSegPt z z' j t) (torusSegPt z z' j (t + 1)) := by
  have hone : (1 : ZMod L) ≠ 0 := by
    intro h0
    have := congrArg ZMod.val h0
    rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at this
    omega
  rcases step1D_succ (z j) (z' j) t with hplus | hminus
  · have hstep : torusSegPt z z' j (t + 1) = torusSegPt z z' j t + Pi.single j 1 := by
      funext i
      unfold torusSegPt
      by_cases hij : i = j
      · subst hij; simp [hplus]
      · simp [hij]
    refine ⟨fun heq => ?_, j, Or.inl hstep⟩
    have := congrFun (heq.trans hstep) j
    simp only [Pi.add_apply, Pi.single_eq_same, left_eq_add] at this
    exact hone this
  · have hstep : torusSegPt z z' j t = torusSegPt z z' j (t + 1) + Pi.single j 1 := by
      funext i
      unfold torusSegPt
      by_cases hij : i = j
      · subst hij; simp [hminus]
      · simp [hij]
    refine ⟨fun heq => ?_, j, Or.inr hstep⟩
    have := congrFun (heq.symm.trans hstep) j
    simp only [Pi.add_apply, Pi.single_eq_same, left_eq_add] at this
    exact hone this

/-- Concatenation of the half-open coordinate segments `0, ..., k - 1` (excluding the final
waypoint `torusWaypoint z z' k`). -/
def torusPathInit {D L : ℕ} (z z' : Site D L) : ℕ → List (Site D L)
  | 0 => []
  | k + 1 =>
    torusPathInit z z' k ++
      if h : k < D then
        (List.range (torusDist1D (z ⟨k, h⟩) (z' ⟨k, h⟩))).map (torusSegPt z z' ⟨k, h⟩)
      else []

/-- Coordinate geodesic prefix ending at `torusWaypoint z z' k`. -/
def torusPathPrefix {D L : ℕ} (z z' : Site D L) (k : ℕ) : List (Site D L) :=
  torusPathInit z z' k ++ [torusWaypoint z z' k]

/-- Canonical coordinate-by-coordinate shortest path from `z` to `z'` on `Site D L`. -/
def torusPath {D L : ℕ} (z z' : Site D L) : List (Site D L) :=
  torusPathPrefix z z' D

lemma torusPathPrefix_ne_nil {D L : ℕ} (z z' : Site D L) (k : ℕ) :
    torusPathPrefix z z' k ≠ [] := by
  simp [torusPathPrefix]

lemma torusPath_ne_nil {D L : ℕ} (z z' : Site D L) : torusPath z z' ≠ [] :=
  torusPathPrefix_ne_nil z z' D

private lemma range_succ_map_cons {α : Type*} (n : ℕ) (f : ℕ → α) :
    (List.range (n + 1)).map f = f 0 :: (List.range n).map (fun t => f (t + 1)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

private lemma walkBonds_range_succ_map {D L n : ℕ} (f : ℕ → Site D L) :
    walkBonds ((List.range (n + 1)).map f) =
      (List.range n).map (fun t => (f t, f (t + 1))) := by
  induction n generalizing f with
  | zero => simp
  | succ m ih =>
    rw [range_succ_map_cons (m + 1) f, range_succ_map_cons m (fun t => f (t + 1)),
      walkBonds_cons_cons, ← range_succ_map_cons m (fun t => f (t + 1)),
      ih (fun t => f (t + 1)), range_succ_map_cons m (fun t => (f t, f (t + 1)))]

lemma torusPathPrefix_succ {D L : ℕ} [NeZero L] (z z' : Site D L) {k : ℕ} (hk : k < D) :
    let j : Fin D := ⟨k, hk⟩
    torusPathPrefix z z' (k + 1) =
      torusPathInit z z' k ++
        (List.range (torusDist1D (z j) (z' j) + 1)).map (torusSegPt z z' j) := by
  intro j
  simp only [torusPathPrefix, torusPathInit, hk, ↓reduceDIte, List.append_assoc]
  congr 1
  rw [List.range_succ, List.map_append, List.map_singleton, torusSegPt_dist]

lemma walkBonds_torusPathPrefix_succ {D L : ℕ} [NeZero L] (z z' : Site D L) {k : ℕ} (hk : k < D) :
    let j : Fin D := ⟨k, hk⟩
    walkBonds (torusPathPrefix z z' (k + 1)) =
      walkBonds (torusPathPrefix z z' k) ++
        (List.range (torusDist1D (z j) (z' j))).map
          (fun t => (torusSegPt z z' j t, torusSegPt z z' j (t + 1))) := by
  intro j
  have h1 := torusPathPrefix_succ z z' hk
  have h0 : torusSegPt z z' j 0 = torusWaypoint z z' k := torusSegPt_zero z z' j
  rw [h1, range_succ_map_cons, h0, walkBonds_append_cons, ← torusPathPrefix,
    ← h0, ← range_succ_map_cons, walkBonds_range_succ_map]

@[simp] lemma torusPath_head {D L : ℕ} [NeZero L] (z z' : Site D L) :
    (torusPath z z').head (torusPath_ne_nil z z') = z := by
  suffices ∀ k ≤ D, (torusPathPrefix z z' k).head (torusPathPrefix_ne_nil z z' k) = z from
    this D le_rfl
  intro k hk
  induction k with
  | zero => simp [torusPathPrefix, torusPathInit]
  | succ m ih =>
    have hm : m < D := Nat.lt_of_succ_le hk
    let j : Fin D := ⟨m, hm⟩
    have hstep : torusPathPrefix z z' (m + 1) =
        torusPathInit z z' m ++
          torusWaypoint z z' m ::
            (List.range (torusDist1D (z j) (z' j))).map (fun t => torusSegPt z z' j (t + 1)) := by
      rw [torusPathPrefix_succ z z' hm, range_succ_map_cons, torusSegPt_zero]
    have hhead : ∀ (l : List (Site D L)) (w : Site D L) (r : List (Site D L))
        (h1 : l ++ w :: r ≠ []) (h2 : l ++ [w] ≠ []),
        (l ++ w :: r).head h1 = (l ++ [w]).head h2 := by
      intro l w r _ _
      cases l <;> rfl
    have heq : (torusPathPrefix z z' (m + 1)).head (torusPathPrefix_ne_nil z z' (m + 1)) =
        (torusPathPrefix z z' m).head (torusPathPrefix_ne_nil z z' m) := by
      have h1 : torusPathInit z z' m ++
          torusWaypoint z z' m ::
            (List.range (torusDist1D (z j) (z' j))).map
              (fun t => torusSegPt z z' j (t + 1)) ≠ [] := by
        rw [← hstep]; exact torusPathPrefix_ne_nil z z' (m + 1)
      trans (torusPathInit z z' m ++
        torusWaypoint z z' m ::
          (List.range (torusDist1D (z j) (z' j))).map
            (fun t => torusSegPt z z' j (t + 1))).head h1
      · congr 1
      · exact hhead _ _ _ h1 (torusPathPrefix_ne_nil z z' m)
    rw [heq, ih hm.le]

@[simp] lemma torusPath_getLast {D L : ℕ} (z z' : Site D L) :
    (torusPath z z').getLast (torusPath_ne_nil z z') = z' := by
  simp [torusPath, torusPathPrefix]

/-- Characterization of every directed bond on `torusPath z z'`. -/
lemma mem_walkBonds_torusPath {D L : ℕ} [NeZero L] (z z' : Site D L) {e : Site D L × Site D L} :
    e ∈ walkBonds (torusPath z z') ↔
      ∃ j : Fin D, ∃ t < torusDist1D (z j) (z' j),
        e = (torusSegPt z z' j t, torusSegPt z z' j (t + 1)) := by
  suffices ∀ k (_hk : k ≤ D), e ∈ walkBonds (torusPathPrefix z z' k) ↔
      ∃ (j : Fin D), j.val < k ∧ ∃ t < torusDist1D (z j) (z' j),
        e = (torusSegPt z z' j t, torusSegPt z z' j (t + 1)) by
    simpa [torusPath, Fin.isLt] using this D le_rfl
  intro k hk
  induction k with
  | zero => simp [torusPathPrefix, torusPathInit]
  | succ m ih =>
    have hm : m < D := Nat.lt_of_succ_le hk
    rw [walkBonds_torusPathPrefix_succ z z' hm, List.mem_append, ih hm.le, List.mem_map]
    constructor
    · rintro (⟨j, hj, t, ht, rfl⟩ | ⟨t, ht, heq⟩)
      · exact ⟨j, Nat.lt_succ_of_lt hj, t, ht, rfl⟩
      · exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, t, List.mem_range.mp ht, heq.symm⟩
    · rintro ⟨j, hj, t, ht, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact Or.inl ⟨j, hlt, t, ht, rfl⟩
      · have hjeq : j = ⟨m, hm⟩ := Fin.ext heq
        subst hjeq
        exact Or.inr ⟨t, List.mem_range.mpr ht, rfl⟩

lemma torusPath_adj {D L : ℕ} [NeZero L] (hL : 2 ≤ L) (z z' : Site D L) :
    ∀ e ∈ walkBonds (torusPath z z'), (torusGraph D L).Adj e.1 e.2 := by
  intro e he
  rcases (mem_walkBonds_torusPath z z').mp he with ⟨j, t, _, rfl⟩
  exact torusSegPt_adj hL z z' j t

lemma walkBonds_torusPath_length {D L : ℕ} [NeZero L] (z z' : Site D L) :
    (walkBonds (torusPath z z')).length ≤ D * torusMaxDist z z' := by
  suffices ∀ k ≤ D, (walkBonds (torusPathPrefix z z' k)).length ≤ k * torusMaxDist z z' from
    this D le_rfl
  intro k hk
  induction k with
  | zero => simp [torusPathPrefix, torusPathInit]
  | succ m ih =>
    have hm : m < D := Nat.lt_of_succ_le hk
    rw [walkBonds_torusPathPrefix_succ z z' hm, List.length_append, List.length_map,
      List.length_range, Nat.succ_mul]
    exact add_le_add (ih hm.le) (torusDist1D_le_torusMaxDist z z' ⟨m, hm⟩)

/-- Characterization of sites in `torusPathInit z z' k`. -/
lemma mem_torusPathInit {D L : ℕ} (z z' : Site D L) {k : ℕ} (hk : k ≤ D) {v : Site D L} :
    v ∈ torusPathInit z z' k ↔
      ∃ j : Fin D, j.val < k ∧ ∃ t < torusDist1D (z j) (z' j), v = torusSegPt z z' j t := by
  induction k with
  | zero => simp [torusPathInit]
  | succ m ih =>
    have hm : m < D := Nat.lt_of_succ_le hk
    simp only [torusPathInit, hm, ↓reduceDIte, List.mem_append, ih hm.le,
      List.mem_map, List.mem_range]
    constructor
    · rintro (⟨j, hj, t, ht, rfl⟩ | ⟨t, ht, heq⟩)
      · exact ⟨j, Nat.lt_succ_of_lt hj, t, ht, rfl⟩
      · exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, t, ht, heq.symm⟩
    · rintro ⟨j, hj, t, ht, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact Or.inl ⟨j, hlt, t, ht, rfl⟩
      · have hjeq : j = ⟨m, hm⟩ := Fin.ext heq
        subst hjeq
        exact Or.inr ⟨t, ht, rfl⟩

/-- Every site on `torusPath z z'` is either `z'` or an interior segment point `torusSegPt z z' j t`. -/
lemma mem_torusPath {D L : ℕ} (z z' : Site D L) {v : Site D L} :
    v ∈ torusPath z z' ↔
      v = z' ∨ ∃ j : Fin D, ∃ t < torusDist1D (z j) (z' j), v = torusSegPt z z' j t := by
  simp only [torusPath, torusPathPrefix, torusWaypoint_full, List.mem_append,
    List.mem_singleton, mem_torusPathInit z z' le_rfl, Fin.isLt, true_and, or_comm]

lemma torusPath_nodup {D L : ℕ} [NeZero L] (hL : 2 ≤ L) (z z' : Site D L) :
    (torusPath z z').Nodup := by
  have hinit : ∀ k (_hk : k ≤ D),
      (torusPathInit z z' k).Nodup ∧
      ∀ v ∈ torusPathInit z z' k, ∃ i : Fin D, i.val < k ∧ v i ≠ z' i := by
    intro k hk
    induction k with
    | zero => simp [torusPathInit]
    | succ m ih =>
      have hm : m < D := Nat.lt_of_succ_le hk
      let j : Fin D := ⟨m, hm⟩
      obtain ⟨hnd_m, hdiff_m⟩ := ih hm.le
      let seg := (List.range (torusDist1D (z j) (z' j))).map (torusSegPt z z' j)
      have hseg_diff : ∀ v ∈ seg, v j ≠ z' j := by
        intro v hv
        rcases List.mem_map.mp hv with ⟨t, ht, rfl⟩
        have ht' : t < torusDist1D (z j) (z' j) := List.mem_range.mp ht
        have hval : torusSegPt z z' j t j = step1D (z j) (z' j) t := by simp [torusSegPt]
        have hdist : step1D (z j) (z' j) (torusDist1D (z j) (z' j)) = z' j :=
          step1D_dist (z j) (z' j)
        intro heq
        exact ht'.ne (step1D_inj hL ht'.le le_rfl (hval.symm.trans (heq.trans hdist.symm)))
      have hseg_nd : seg.Nodup := by
        rw [List.nodup_map_iff_inj_on List.nodup_range]
        intro t₁ ht₁ t₂ ht₂ heq
        have h1 : t₁ < torusDist1D (z j) (z' j) := List.mem_range.mp ht₁
        have h2 : t₂ < torusDist1D (z j) (z' j) := List.mem_range.mp ht₂
        have hj := congrFun heq j
        simp only [torusSegPt, lt_self_iff_false, ↓reduceIte] at hj
        exact step1D_inj hL h1.le h2.le hj
      have hdisj : ∀ a ∈ torusPathInit z z' m, ∀ b ∈ seg, a ≠ b := by
        intro v hv1 w hv2 heq
        subst heq
        obtain ⟨i, hi, hvi⟩ := hdiff_m v hv1
        rcases List.mem_map.mp hv2 with ⟨t, _, heq⟩
        have hwi : v i = z' i := by
          rw [← heq]; simp [torusSegPt, show i.val < j.val from hi]
        exact hvi hwi
      simp only [torusPathInit, hm, ↓reduceDIte]
      refine ⟨List.nodup_append.mpr ⟨hnd_m, hseg_nd, hdisj⟩, ?_⟩
      intro v hv
      rcases List.mem_append.mp hv with hv1 | hv2
      · obtain ⟨i, hi, hvi⟩ := hdiff_m v hv1
        exact ⟨i, Nat.lt_succ_of_lt hi, hvi⟩
      · exact ⟨j, Nat.lt_succ_self m, hseg_diff v hv2⟩
  obtain ⟨hnd_D, hdiff_D⟩ := hinit D le_rfl
  simp only [torusPath, torusPathPrefix, torusWaypoint_full]
  refine List.nodup_append.mpr ⟨hnd_D, List.nodup_singleton _, ?_⟩
  intro v hv1 w hv2 heq
  subst heq
  simp only [List.mem_singleton] at hv2
  obtain ⟨i, _, hvi⟩ := hdiff_D v hv1
  exact hvi (congrFun hv2 i)

lemma torusPath_dist_left {D L : ℕ} [NeZero L] (z z' : Site D L) {v : Site D L}
    (hv : v ∈ torusPath z z') : torusMaxDist z v ≤ torusMaxDist z z' := by
  rcases (mem_torusPath z z').mp hv with rfl | ⟨j, t, ht, rfl⟩
  · exact le_rfl
  · rw [torusMaxDist_eq_sup]
    refine Finset.sup_le fun i _ => ?_
    unfold torusSegPt
    by_cases hlt : i.val < j.val
    · simp only [hlt, ↓reduceIte]
      exact torusDist1D_le_torusMaxDist z z' i
    · by_cases heq : i = j
      · subst heq
        simp only [hlt, ↓reduceIte]
        exact (torusDist1D_step1D_left _ _ t).trans
          (ht.le.trans (torusDist1D_le_torusMaxDist z z' i))
      · simp [hlt, heq]

lemma torusPath_dist_right {D L : ℕ} [NeZero L] (z z' : Site D L) {v : Site D L}
    (hv : v ∈ torusPath z z') : torusMaxDist v z' ≤ torusMaxDist z z' := by
  rcases (mem_torusPath z z').mp hv with rfl | ⟨j, t, ht, rfl⟩
  · rw [torusMaxDist_self]; exact Nat.zero_le _
  · rw [torusMaxDist_eq_sup]
    refine Finset.sup_le fun i _ => ?_
    unfold torusSegPt
    by_cases hlt : i.val < j.val
    · simp [hlt]
    · by_cases heq : i = j
      · subst heq
        simp only [hlt, ↓reduceIte]
        exact (torusDist1D_step1D_right _ _ ht.le).trans
          ((Nat.sub_le _ _).trans (torusDist1D_le_torusMaxDist z z' i))
      · simp only [hlt, heq, ↓reduceIte]
        exact torusDist1D_le_torusMaxDist z z' i

end TorusGeodesic

end WeakExchange.Paths
