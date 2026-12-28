-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.PlanBlocks
public import WeakExchange.PlanWindows
public import WeakExchange.Leaf
import Mathlib

/-!
# Section 3.3. Adaptive reading procedure (R1)–(R4) as a finite labeled tree

We represent the adaptive multi-scale read by a finite binary tree carrying
both the leaf state and the internal read tags. Every step reads one previously
unread block or base cube that is triggered by (R1), (R2), (R3), or (R4),
strictly decreasing the number of unread blocks across levels `0 ≤ j ≤ k`.
At termination all four rules are closed, every leaf state satisfies `Grid.allowed`
on the support of its root-to-leaf weight, and the internal reading costs
decompose exactly along the root-to-leaf paths.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open HubbardCoexistence HubbardFerro HubbardSurface HubbardCoexistence.Phys

/-- A finite binary measurement tree carrying leaf payloads and internal step tags. -/
inductive PlanTree (X α τ : Type*) where
  | leaf (val : α)
  | fork (tag : τ) (β : X → ℝ) (left right : PlanTree X α τ)

namespace PlanTree

variable {X α τ : Type*}

/-- Erase payloads and step tags to obtain the underlying `LabelTree`. -/
def toLabelTree : PlanTree X α τ → LabelTree X
  | .leaf _ => .leaf
  | .fork _ β l r => .fork β l.toLabelTree r.toLabelTree

/-- Enumerate leaves together with their root-to-leaf amplitude and path of steps. -/
def leavesOf : PlanTree X α τ → (X → ℝ) → List ((X → ℝ) × α × List (τ × (X → ℝ)))
  | .leaf v, θ => [(θ, v, [])]
  | .fork tag β l r, θ =>
    (l.leavesOf (fun x => Real.cos (β x) * θ x)).map
      (fun e => (e.1, e.2.1, (tag, β) :: e.2.2)) ++
    (r.leavesOf (fun x => Real.sin (β x) * θ x)).map
      (fun e => (e.1, e.2.1, (tag, β) :: e.2.2))

lemma leavesOf_length_pos (T : PlanTree X α τ) (θ : X → ℝ) :
    0 < (T.leavesOf θ).length := by
  induction T generalizing θ with
  | leaf _ => simp [leavesOf]
  | fork _ β l _ ihl _ =>
    simp only [leavesOf, List.length_append, List.length_map]
    have := ihl (fun x => Real.cos (β x) * θ x)
    omega

lemma sum_leavesOf (T : PlanTree X α τ) (F : (X → ℝ) → ℝ) (θ : X → ℝ) :
    ((T.leavesOf θ).map (fun e => F e.1)).sum =
      LabelTree.leaves F T.toLabelTree θ := by
  induction T generalizing θ with
  | leaf _ => simp [leavesOf, toLabelTree, LabelTree.leaves]
  | fork _ _ _ _ ihl ihr =>
    simp only [leavesOf, toLabelTree, LabelTree.leaves, List.map_append,
      List.sum_append, List.map_map, Function.comp_def, ihl, ihr]

lemma partition_leavesOf (T : PlanTree X α τ) (x : X) (θ : X → ℝ) :
    ((T.leavesOf θ).map (fun e => e.1 x ^ 2)).sum = θ x ^ 2 := by
  rw [sum_leavesOf (F := fun w => w x ^ 2), LabelTree.partition]

private lemma list_add_step {C : Type*} [Fintype C] (g : C → X) (K : (X → ℝ) → C → ℝ)
    (tag : τ) (β : X → ℝ) (L : List ((X → ℝ) × α × List (τ × (X → ℝ)))) :
    (∑ η : C, (L.map (fun e => e.1 (g η) ^ 2)).sum * K β η) +
      (L.map (fun e => ∑ η : C, e.1 (g η) ^ 2 *
        (e.2.2.map (fun p => K p.2 η)).sum)).sum =
    (L.map (fun e => ∑ η : C, e.1 (g η) ^ 2 *
      (((tag, β) :: e.2.2).map (fun p => K p.2 η)).sum)).sum := by
  induction L with
  | nil => simp
  | cons e tl ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [← ih]
    have h1 : (∑ η : C, (e.1 (g η) ^ 2 + (tl.map (fun e => e.1 (g η) ^ 2)).sum) * K β η) =
        (∑ η : C, e.1 (g η) ^ 2 * K β η) +
          (∑ η : C, (tl.map (fun e => e.1 (g η) ^ 2)).sum * K β η) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    have h2 : (∑ η : C, e.1 (g η) ^ 2 * K β η) +
        (∑ η : C, e.1 (g η) ^ 2 * (e.2.2.map (fun p => K p.2 η)).sum) =
        ∑ η : C, e.1 (g η) ^ 2 * (K β η + (e.2.2.map (fun p => K p.2 η)).sum) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    linarith

/-- Sum of node costs equals the sum over leaves of path-accumulated step costs. -/
theorem nodes_eq_sum_leavesOf {C : Type*} [Fintype C] (T : PlanTree X α τ)
    (g : C → X) (K : (X → ℝ) → C → ℝ) (θ : X → ℝ) :
    LabelTree.nodes (fun β w => ∑ η : C, w (g η) ^ 2 * K β η) T.toLabelTree θ =
      ((T.leavesOf θ).map (fun e =>
        ∑ η : C, e.1 (g η) ^ 2 * (e.2.2.map (fun p => K p.2 η)).sum)).sum := by
  induction T generalizing θ with
  | leaf _ => simp [leavesOf, toLabelTree, LabelTree.nodes]
  | fork tag β l r ihl ihr =>
    simp only [toLabelTree, LabelTree.nodes, leavesOf, List.map_append,
      List.sum_append, List.map_map, Function.comp_def]
    rw [ihl, ihr]
    let Ll := l.leavesOf (fun x => Real.cos (β x) * θ x)
    let Lr := r.leavesOf (fun x => Real.sin (β x) * θ x)
    have hpart (η : C) : θ (g η) ^ 2 =
        (Ll.map (fun e => e.1 (g η) ^ 2)).sum +
          (Lr.map (fun e => e.1 (g η) ^ 2)).sum := by
      change θ (g η) ^ 2 =
        ((l.leavesOf (fun x => Real.cos (β x) * θ x)).map (fun e => e.1 (g η) ^ 2)).sum +
          ((r.leavesOf (fun x => Real.sin (β x) * θ x)).map (fun e => e.1 (g η) ^ 2)).sum
      rw [partition_leavesOf, partition_leavesOf, mul_pow, mul_pow,
        ← add_mul, Real.cos_sq_add_sin_sq, one_mul]
    have hhead : (∑ η : C, θ (g η) ^ 2 * K β η) =
        (∑ η : C, (Ll.map (fun e => e.1 (g η) ^ 2)).sum * K β η) +
          (∑ η : C, (Lr.map (fun e => e.1 (g η) ^ 2)).sum * K β η) := by
      simp_rw [hpart, add_mul, Finset.sum_add_distrib]
    rw [hhead, ← list_add_step g K tag β Ll, ← list_add_step g K tag β Lr]
    ring

end PlanTree

/-! ### Block labels, read tags, and adaptive state -/

/-- Coarse outcome of reading a block at level `j ≥ 1`. -/
inductive BlockLabel where
  | unread | full | nonfull
  deriving DecidableEq, Repr

/-- Identifier of an individual binary angle measurement in the adaptive tree. -/
inductive ReadStep (d : Dim) (L : ℕ) where
  | block (j : ℕ) (c : Sites d L)
  | mix (a : Sites d L)
  | occ (a : Sites d L)
  | high (a : Sites d L)
  deriving DecidableEq

/-- Partial labeling of higher-level blocks (`j ≥ 1`) and base cubes (`j = 0`). -/
structure PlanState (d : Dim) (L : ℕ) where
  bState : ℕ → Sites d L → BlockLabel
  u : Sites d L → Kind

namespace PlanState

variable {d : Dim} {L : ℕ}

/-- Initial state before any block or cube has been read. -/
def init (d : Dim) (L : ℕ) : PlanState d L where
  bState _ _ := .unread
  u _ := .unread

/-- Whether block `c` at level `j` has been read. -/
def isRead (st : PlanState d L) (j : ℕ) (c : Sites d L) : Prop :=
  match j with
  | 0 => st.u c ≠ .unread
  | m + 1 => st.bState (m + 1) c ≠ .unread

instance (st : PlanState d L) (j : ℕ) (c : Sites d L) : Decidable (st.isRead j c) := by
  cases j <;> { unfold isRead; infer_instance }

/-- Record the `Kind` of a base cube `a`. -/
def setCube (st : PlanState d L) (a : Sites d L) (knd : Kind) : PlanState d L where
  bState := st.bState
  u z := if z = a then knd else st.u z

/-- Record the `BlockLabel` of a higher-level block `(j, c)`. -/
def setBlock (st : PlanState d L) (j : ℕ) (c : Sites d L) (lbl : BlockLabel) :
    PlanState d L where
  bState i z := if i = j ∧ z = c then lbl else st.bState i z
  u := st.u

/-- Monotone partial-order relation: `st₂` preserves all already-read labels of `st₁`. -/
def Extends (st₁ st₂ : PlanState d L) : Prop :=
  (∀ j c, st₁.bState j c ≠ .unread → st₂.bState j c = st₁.bState j c) ∧
  (∀ a, st₁.u a ≠ .unread → st₂.u a = st₁.u a)

lemma extends_refl (st : PlanState d L) : st.Extends st :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩

lemma extends_trans {s₁ s₂ s₃ : PlanState d L}
    (h12 : s₁.Extends s₂) (h23 : s₂.Extends s₃) : s₁.Extends s₃ := by
  refine ⟨fun j c h => ?_, fun a h => ?_⟩
  · have h2 : s₂.bState j c = s₁.bState j c := h12.1 j c h
    exact (h23.1 j c (h2.symm ▸ h)).trans h2
  · have h2 : s₂.u a = s₁.u a := h12.2 a h
    exact (h23.2 a (h2.symm ▸ h)).trans h2

lemma extends_setCube (st : PlanState d L) {a : Sites d L}
    (hu : st.u a = .unread) (knd : Kind) :
    st.Extends (st.setCube a knd) := by
  refine ⟨fun _ _ _ => rfl, fun z hz => ?_⟩
  unfold setCube
  have hne : z ≠ a := fun h => hz (h ▸ hu)
  simp [hne]

lemma extends_setBlock (st : PlanState d L) {j : ℕ} {c : Sites d L}
    (hu : st.bState j c = .unread) (lbl : BlockLabel) :
    st.Extends (st.setBlock j c lbl) := by
  refine ⟨fun i z hz => ?_, fun _ _ => rfl⟩
  unfold setBlock
  have hne : ¬ (i = j ∧ z = c) := by
    rintro ⟨rfl, rfl⟩; exact hz hu
  simp [hne]

lemma isRead_of_extends {s₁ s₂ : PlanState d L} (he : s₁.Extends s₂)
    {j : ℕ} {c : Sites d L} (hr : s₁.isRead j c) : s₂.isRead j c := by
  cases j with
  | zero =>
    simp only [isRead] at hr ⊢
    rwa [he.2 c hr]
  | succ m =>
    simp only [isRead] at hr ⊢
    rwa [he.1 (m + 1) c hr]

lemma not_rich_ne_unread {knd : Kind} (hn : ¬ knd.rich) : knd ≠ .unread :=
  fun h => hn (Or.inr h)

lemma not_rich_of_extends {s₁ s₂ : PlanState d L} (he : s₁.Extends s₂)
    {a : Sites d L} (hn : ¬ (s₁.u a).rich) : ¬ (s₂.u a).rich := by
  rwa [he.2 a (not_rich_ne_unread hn)]

section Geometry

variable [NeZero L]

/-- Count of read non-rich base cubes inside block `(j, c)`. -/
def nonfullIn (st : PlanState d L) (q j : ℕ) (c : Sites d L) : ℕ :=
  ((baseCubes d L q j c).filter fun a => ¬ (st.u a).rich).card

lemma nonfullIn_mono {s₁ s₂ : PlanState d L} (he : s₁.Extends s₂)
    (q j : ℕ) (c : Sites d L) :
    s₁.nonfullIn q j c ≤ s₂.nonfullIn q j c := by
  unfold nonfullIn
  refine Finset.card_le_card fun a ha => ?_
  rw [Finset.mem_filter] at ha ⊢
  exact ⟨ha.1, not_rich_of_extends he ha.2⟩

/-- A block `(j, c)` at level `j ≥ 1` is deep if it and all its read level-`j`
neighbors have label `full`, and non-full base cubes occupy strictly less than
the fraction `levelGap b j` of `c` (so (R4) has not demoted it). -/
def isDeep (st : PlanState d L) (q : ℕ) (b : ℝ) (j : ℕ) (c : Sites d L) : Prop :=
  1 ≤ j ∧
  st.bState j c = .full ∧
  (∀ c' ∈ neighborBlocks d L q j c,
    st.bState j c' ≠ .unread → st.bState j c' = .full) ∧
  (st.nonfullIn q j c : ℝ) < levelGap b j * ((4 ^ j) ^ d.toNat : ℝ)

lemma not_isDeep_of_extends {s₁ s₂ : PlanState d L} (he : s₁.Extends s₂)
    {q j : ℕ} {b : ℝ} {c : Sites d L}
    (hr : s₁.bState j c ≠ .unread) (hnd : ¬ s₁.isDeep q b j c) :
    ¬ s₂.isDeep q b j c := by
  rintro ⟨hj, hfull, hnbr, hvol⟩
  apply hnd
  refine ⟨hj, ?_, ?_, ?_⟩
  · rw [← he.1 j c hr]; exact hfull
  · intro c' hc' hrc'
    rw [← he.1 j c' hrc']
    exact hnbr c' hc' (by rwa [he.1 j c' hrc'])
  · exact lt_of_le_of_lt (Nat.cast_le.mpr (nonfullIn_mono he q j c)) hvol

/-- Whether an unread block `(j, c)` (`0 ≤ j ≤ k`) is triggered by (R1), (R2), (R3), or (R4). -/
def needsRead (st : PlanState d L) (q M k : ℕ) (b : ℝ) (j : ℕ) (c : Sites d L) : Prop :=
  j ≤ k ∧ c ∈ corners d L (blockSide q j) ∧ ¬ st.isRead j c ∧
  (j = k ∨
   (j < k ∧ ∃ p ∈ corners d L (blockSide q (j + 1)),
      c ∈ childBlocks d L q j p ∧
      st.bState (j + 1) p ≠ .unread ∧ ¬ st.isDeep q b (j + 1) p) ∨
   (j = 0 ∧ ∃ a ∈ corners d L q, ¬ (st.u a).rich ∧ near (d := d) q M a c))

/-- All valid `(level, corner)` pairs across levels `0 ≤ j ≤ k`. -/
def allBlocks (d : Dim) (L q k : ℕ) [NeZero L] : Finset (ℕ × Sites d L) :=
  (Finset.range (k + 1) ×ˢ (Finset.univ : Finset (Sites d L))).filter
    fun p => p.2 ∈ corners d L (blockSide q p.1)

lemma mem_allBlocks {q k j : ℕ} {c : Sites d L} :
    (j, c) ∈ allBlocks d L q k ↔ j ≤ k ∧ c ∈ corners d L (blockSide q j) := by
  simp [allBlocks]

/-- Currently unread `(level, corner)` pairs across levels `0 ≤ j ≤ k`. -/
def unreadBlocks (st : PlanState d L) (q k : ℕ) : Finset (ℕ × Sites d L) :=
  (allBlocks d L q k).filter fun p => ¬ st.isRead p.1 p.2

/-- Currently eligible unread `(level, corner)` pairs under (R1)–(R4). -/
def eligibleBlocks (st : PlanState d L) (q M k : ℕ) (b : ℝ) :
    Finset (ℕ × Sites d L) :=
  letI := Classical.propDecidable
  (allBlocks d L q k).filter fun p => st.needsRead q M k b p.1 p.2

lemma eligibleBlocks_subset_unread (st : PlanState d L) (q M k : ℕ) (b : ℝ) :
    st.eligibleBlocks q M k b ⊆ st.unreadBlocks q k := by
  intro p hp
  simp only [eligibleBlocks, Finset.mem_filter] at hp
  exact Finset.mem_filter.mpr ⟨hp.1, hp.2.2.2.1⟩

lemma unreadBlocks_setCube {st : PlanState d L} {q k : ℕ} {a : Sites d L}
    {knd : Kind} (hknd : knd ≠ .unread) :
    (st.setCube a knd).unreadBlocks q k = (st.unreadBlocks q k).erase (0, a) := by
  ext ⟨j, c⟩
  simp only [unreadBlocks, Finset.mem_filter, Finset.mem_erase]
  cases j with
  | zero =>
    simp only [isRead, setCube]
    by_cases hca : c = a
    · subst hca; simp [hknd]
    · simp [hca]
  | succ m =>
    simp [isRead, setCube]

lemma unreadBlocks_setBlock {st : PlanState d L} {q k m : ℕ} {c : Sites d L}
    {lbl : BlockLabel} (hlbl : lbl ≠ .unread) :
    (st.setBlock (m + 1) c lbl).unreadBlocks q k =
      (st.unreadBlocks q k).erase (m + 1, c) := by
  ext ⟨j, z⟩
  simp only [unreadBlocks, Finset.mem_filter, Finset.mem_erase]
  cases j with
  | zero =>
    simp [isRead, setBlock]
  | succ n =>
    simp only [isRead, setBlock, Nat.succ.injEq]
    by_cases h : n = m ∧ z = c
    · rcases h with ⟨rfl, rfl⟩; simp [hlbl]
    · simp [h]

/-- Provenance of a step: why each read in `st` was triggered. -/
def ValidStep (st : PlanState d L) (q M k : ℕ) (b : ℝ) : ReadStep d L → Prop
  | .block 0 a =>
    a ∈ corners d L q ∧ st.u a ≠ .unread ∧
    (k = 0 ∨
     (∃ p ∈ corners d L (blockSide q 1), a ∈ childBlocks d L q 0 p ∧
        st.bState 1 p ≠ .unread ∧ ¬ st.isDeep q b 1 p) ∨
     (∃ z ∈ corners d L q, ¬ (st.u z).rich ∧ near (d := d) q M z a))
  | .block (m + 1) c =>
    m + 1 ≤ k ∧ c ∈ corners d L (blockSide q (m + 1)) ∧
    st.bState (m + 1) c ≠ .unread ∧
    (m + 1 = k ∨
     ∃ p ∈ corners d L (blockSide q (m + 2)), c ∈ childBlocks d L q (m + 1) p ∧
        st.bState (m + 2) p ≠ .unread ∧ ¬ st.isDeep q b (m + 2) p)
  | .mix a => a ∈ corners d L q ∧ ¬ (st.u a).rich
  | .occ a => a ∈ corners d L q ∧ (st.u a).sparse
  | .high a => a ∈ corners d L q ∧ (st.u a).mixed

lemma validStep_of_extends {s₁ s₂ : PlanState d L} (he : s₁.Extends s₂)
    {q M k : ℕ} {b : ℝ} {step : ReadStep d L}
    (hv : s₁.ValidStep q M k b step) : s₂.ValidStep q M k b step := by
  cases step with
  | block j c =>
    cases j with
    | zero =>
      obtain ⟨hc, hr, hor⟩ := hv
      refine ⟨hc, by rwa [he.2 c hr], ?_⟩
      rcases hor with hk0 | ⟨p, hp, hch, hrp, hnd⟩ | ⟨z, hz, hnz, hnear⟩
      · exact Or.inl hk0
      · exact Or.inr (Or.inl ⟨p, hp, hch, by rwa [he.1 1 p hrp],
          not_isDeep_of_extends he hrp hnd⟩)
      · exact Or.inr (Or.inr ⟨z, hz, not_rich_of_extends he hnz, hnear⟩)
    | succ m =>
      obtain ⟨hjk, hc, hr, hor⟩ := hv
      refine ⟨hjk, hc, by rwa [he.1 (m + 1) c hr], ?_⟩
      rcases hor with htop | ⟨p, hp, hch, hrp, hnd⟩
      · exact Or.inl htop
      · exact Or.inr ⟨p, hp, hch, by rwa [he.1 (m + 2) p hrp],
          not_isDeep_of_extends he hrp hnd⟩
  | mix a =>
    exact ⟨hv.1, not_rich_of_extends he hv.2⟩
  | occ a =>
    have hna : s₁.u a ≠ .unread := by
      rcases hv.2 with h | h <;> simp [h]
    exact ⟨hv.1, by rw [he.2 a hna]; exact hv.2⟩
  | high a =>
    have hna : s₁.u a ≠ .unread := by
      rcases hv.2 with h | h <;> simp [h]
    exact ⟨hv.1, by rw [he.2 a hna]; exact hv.2⟩

/-- Target block/cube index of a `ReadStep`, already read whenever `ValidStep` holds. -/
def stepTarget : ReadStep d L → ℕ × Sites d L
  | .block j c => (j, c)
  | .mix a => (0, a)
  | .occ a => (0, a)
  | .high a => (0, a)

lemma isRead_stepTarget_of_valid {st : PlanState d L} {q M k : ℕ} {b : ℝ}
    {step : ReadStep d L} (hv : st.ValidStep q M k b step) :
    st.isRead (stepTarget step).1 (stepTarget step).2 := by
  cases step with
  | block j c =>
    cases j with
    | zero => exact hv.2.1
    | succ m => exact hv.2.2.1
  | mix a => exact not_rich_ne_unread hv.2
  | occ a => rcases hv.2 with h | h <;> simp [isRead, stepTarget, h]
  | high a => rcases hv.2 with h | h <;> simp [isRead, stepTarget, h]

/-- Rule closure of (R1)–(R4) at a terminal state. -/
def IsClosed (st : PlanState d L) (q M k : ℕ) (b : ℝ) : Prop :=
  (∀ c ∈ corners d L (blockSide q k), st.isRead k c) ∧
  (∀ j < k, ∀ p ∈ corners d L (blockSide q (j + 1)),
    st.bState (j + 1) p ≠ .unread → ¬ st.isDeep q b (j + 1) p →
    ∀ c ∈ childBlocks d L q j p, st.isRead j c) ∧
  (∀ a ∈ corners d L q, ¬ (st.u a).rich →
    ∀ z ∈ corners d L q, near (d := d) q M a z → st.u z ≠ .unread)

lemma isClosed_of_no_eligible {st : PlanState d L} {q M k : ℕ} {b : ℝ}
    (he : ¬ (st.eligibleBlocks q M k b).Nonempty) :
    st.IsClosed q M k b := by
  have hnone : ∀ j c, ¬ st.needsRead q M k b j c := by
    intro j c hnr
    apply he
    refine ⟨(j, c), ?_⟩
    simp only [eligibleBlocks, Finset.mem_filter, mem_allBlocks]
    exact ⟨⟨hnr.1, hnr.2.1⟩, hnr⟩
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    by_contra hnr
    exact hnone k c ⟨le_rfl, hc, hnr, Or.inl rfl⟩
  · intro j hjk p hp hrp hnd c hc
    by_contra hnr
    exact hnone j c ⟨hjk.le, childBlocks_subset p hc, hnr,
      Or.inr (Or.inl ⟨hjk, p, hp, hc, hrp, hnd⟩)⟩
  · intro a ha hna z hz hnear
    by_contra hnr
    have hnr' : ¬ st.isRead 0 z := by simpa [isRead] using hnr
    exact hnone 0 z ⟨Nat.zero_le k, by simpa using hz, hnr',
      Or.inr (Or.inr ⟨rfl, a, ha, hna, hnear⟩)⟩

end Geometry

end PlanState

/-! ### Adaptive tree construction on `Grid` -/

namespace Grid

variable {d : Dim} {L q : ℕ} [NeZero L] (D : Grid d L q)

/-- Angle function executed by an internal step tag. -/
def stepAngle (J b : ℝ) : ReadStep d L → Finset (Sites d L) → ℝ
  | .block j c, X => blockAngle b j (D.blockOcc J j c X)
  | .mix a, X => mixAngle b (D.occ J a X)
  | .occ a, X => occAngle (blockCount (D.χ a) X)
  | .high a, X => highAngle (D.occ J a X)

/-- Occupation compatibility of all read blocks and base cubes in `st` at configuration `X`. -/
def stateFits (J b : ℝ) (k : ℕ) (st : PlanState d L) (X : Finset (Sites d L)) : Prop :=
  (∀ a ∈ corners d L q, D.fits J b (st.u a) a X) ∧
  (∀ j, 1 ≤ j → j ≤ k → ∀ c ∈ corners d L (blockSide q j),
    (st.bState j c = .full →
      1 - outerMargin b j ≤ D.blockOcc J j c X ∧
      D.blockOcc J j c X ≤ 2 + outerMargin b j) ∧
    (st.bState j c = .nonfull →
      D.blockOcc J j c X ≤ 1 - innerMargin b j ∨
      2 + innerMargin b j ≤ D.blockOcc J j c X))

lemma stateFits_init (J b : ℝ) (k : ℕ) (X : Finset (Sites d L)) :
    D.stateFits J b k (PlanState.init d L) X := by
  refine ⟨fun _ _ => trivial, fun _ _ _ _ _ => ⟨?_, ?_⟩⟩ <;>
    (intro h; simp [PlanState.init] at h)

/-- Recursive construction of the adaptive (R1)–(R4) reading tree. -/
def buildPlanTree (J b : ℝ) (M k : ℕ) :
    ℕ → PlanState d L → PlanTree (Finset (Sites d L)) (PlanState d L) (ReadStep d L)
  | 0, st => .leaf st
  | fuel + 1, st =>
    letI := Classical.propDecidable
    if h : (st.eligibleBlocks q M k b).Nonempty then
      let p := h.choose
      match p.1 with
      | 0 =>
        let a := p.2
        .fork (.block 0 a) (D.stepAngle J b (.block 0 a))
          (buildPlanTree J b M k fuel (st.setCube a .full))
          (.fork (.mix a) (D.stepAngle J b (.mix a))
            (.fork (.occ a) (D.stepAngle J b (.occ a))
              (buildPlanTree J b M k fuel (st.setCube a .void))
              (buildPlanTree J b M k fuel (st.setCube a .occupied)))
            (.fork (.high a) (D.stepAngle J b (.high a))
              (buildPlanTree J b M k fuel (st.setCube a .low))
              (buildPlanTree J b M k fuel (st.setCube a .high))))
      | m + 1 =>
        let c := p.2
        .fork (.block (m + 1) c) (D.stepAngle J b (.block (m + 1) c))
          (buildPlanTree J b M k fuel (st.setBlock (m + 1) c .full))
          (buildPlanTree J b M k fuel (st.setBlock (m + 1) c .nonfull))
    else
      .leaf st

/-- Complete (R1)–(R4) adaptive reading tree starting from the all-unread state. -/
def planTree (J b : ℝ) (M k : ℕ) :
    PlanTree (Finset (Sites d L)) (PlanState d L) (ReadStep d L) :=
  D.buildPlanTree J b M k ((PlanState.init d L).unreadBlocks q k).card
    (PlanState.init d L)

/-- Full invariant bundle satisfied by every leaf entry `(θ, st, path)` of `buildPlanTree`. -/
def LeafInvariant (J b : ℝ) (M k : ℕ) (st₀ : PlanState d L)
    (e : (Finset (Sites d L) → ℝ) × PlanState d L ×
      List (ReadStep d L × (Finset (Sites d L) → ℝ))) : Prop :=
  let θ := e.1
  let st := e.2.1
  let path := e.2.2
  st₀.Extends st ∧
  st.IsClosed q M k b ∧
  (path.map Prod.fst).Nodup ∧
  (∀ p ∈ path, p.2 = D.stepAngle J b p.1 ∧
    ¬ st₀.isRead (PlanState.stepTarget p.1).1 (PlanState.stepTarget p.1).2 ∧
    st.ValidStep q M k b p.1) ∧
  (∀ X, θ X ≠ 0 → D.stateFits J b k st X)

private lemma stateFits_setCube {J b : ℝ} {k : ℕ} {st : PlanState d L}
    {a : Sites d L} {knd : Kind} {X : Finset (Sites d L)}
    (hst : D.stateFits J b k st X) (hfit : D.fits J b knd a X) :
    D.stateFits J b k (st.setCube a knd) X := by
  refine ⟨fun z hz => ?_, hst.2⟩
  by_cases hza : z = a
  · subst hza; simpa [PlanState.setCube] using hfit
  · simpa [PlanState.setCube, hza] using hst.1 z hz

private lemma stateFits_setBlock_full {J b : ℝ} {k m : ℕ} {st : PlanState d L}
    {c : Sites d L} {X : Finset (Sites d L)}
    (hst : D.stateFits J b k st X)
    (hfit : 1 - outerMargin b (m + 1) ≤ D.blockOcc J (m + 1) c X ∧
      D.blockOcc J (m + 1) c X ≤ 2 + outerMargin b (m + 1)) :
    D.stateFits J b k (st.setBlock (m + 1) c .full) X := by
  refine ⟨hst.1, fun j hj1 hjk z hz => ?_⟩
  unfold PlanState.setBlock
  by_cases h : j = m + 1 ∧ z = c
  · rcases h with ⟨rfl, rfl⟩
    simp [hfit]
  · simp only [h, ↓reduceIte]
    exact hst.2 j hj1 hjk z hz

private lemma stateFits_setBlock_nonfull {J b : ℝ} {k m : ℕ} {st : PlanState d L}
    {c : Sites d L} {X : Finset (Sites d L)}
    (hst : D.stateFits J b k st X)
    (hfit : D.blockOcc J (m + 1) c X ≤ 1 - innerMargin b (m + 1) ∨
      2 + innerMargin b (m + 1) ≤ D.blockOcc J (m + 1) c X) :
    D.stateFits J b k (st.setBlock (m + 1) c .nonfull) X := by
  refine ⟨hst.1, fun j hj1 hjk z hz => ?_⟩
  unfold PlanState.setBlock
  by_cases h : j = m + 1 ∧ z = c
  · rcases h with ⟨rfl, rfl⟩
    simp [hfit]
  · simp only [h, ↓reduceIte]
    exact hst.2 j hj1 hjk z hz

theorem buildPlanTree_invariant {J b : ℝ} (hb : 0 < b) (M k : ℕ) :
    ∀ (fuel : ℕ) (st : PlanState d L) (θ : Finset (Sites d L) → ℝ),
      (st.unreadBlocks q k).card ≤ fuel →
      (∀ X, θ X ≠ 0 → D.stateFits J b k st X) →
      ∀ e ∈ (D.buildPlanTree J b M k fuel st).leavesOf θ,
        D.LeafInvariant J b M k st e := by
  intro fuel
  induction fuel with
  | zero =>
    intro st θ hfuel hθ e he
    have hempty : st.unreadBlocks q k = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hfuel)
    have hno : ¬ (st.eligibleBlocks q M k b).Nonempty := by
      intro hne
      obtain ⟨p, hp⟩ := hne
      have := st.eligibleBlocks_subset_unread q M k b hp
      simp [hempty] at this
    simp only [buildPlanTree, PlanTree.leavesOf, List.mem_singleton] at he
    subst he
    exact ⟨PlanState.extends_refl st, PlanState.isClosed_of_no_eligible hno,
      List.nodup_nil, by simp, hθ⟩
  | succ fuel ih =>
    intro st θ hfuel hθ e he
    rw [buildPlanTree] at he
    split_ifs at he with hne
    · set p := hne.choose
      have hp : p ∈ st.eligibleBlocks q M k b := hne.choose_spec
      have hp_un : p ∈ st.unreadBlocks q k :=
        st.eligibleBlocks_subset_unread q M k b hp
      have hpnr : st.needsRead q M k b p.1 p.2 := by
        simp only [PlanState.eligibleBlocks, Finset.mem_filter] at hp
        exact hp.2
      rcases eq_p : p with ⟨j, c⟩
      rw [eq_p] at hp_un hpnr he
      dsimp only at hp_un hpnr
      cases j with
      | zero =>
        dsimp only at he
        have ha : c ∈ corners d L q := by simpa using hpnr.2.1
        have hua : st.u c = .unread := by
          have := hpnr.2.2.1; unfold PlanState.isRead at this; tauto
        have hnot_read_a : ¬ st.isRead 0 c := hpnr.2.2.1
        have hprov (knd : Kind) : k = 0 ∨
            (∃ p' ∈ corners d L (blockSide q 1), c ∈ childBlocks d L q 0 p' ∧
              (st.setCube c knd).bState 1 p' ≠ .unread ∧
              ¬ (st.setCube c knd).isDeep q b 1 p') ∨
            (∃ z ∈ corners d L q, ¬ ((st.setCube c knd).u z).rich ∧ near (d := d) q M z c) := by
          have hext0 := st.extends_setCube hua knd
          rcases hpnr.2.2.2 with hk0 | ⟨_, p', hp', hch, hrp', hnd'⟩ | ⟨_, z, hz, hnz, hnear⟩
          · exact Or.inl hk0.symm
          · exact Or.inr (Or.inl ⟨p', hp', hch, by rwa [hext0.1 1 p' hrp'],
              PlanState.not_isDeep_of_extends hext0 hrp' hnd'⟩)
          · exact Or.inr (Or.inr ⟨z, hz, PlanState.not_rich_of_extends hext0 hnz, hnear⟩)
        -- Helper to lift an induction hypothesis across prepended steps at cube `c`
        have liftCube (knd : Kind) (hknd : knd ≠ .unread)
            (θ' : Finset (Sites d L) → ℝ)
            (hfit' : ∀ X, θ' X ≠ 0 → D.stateFits J b k st X ∧ D.fits J b knd c X)
            (pre : List (ReadStep d L × (Finset (Sites d L) → ℝ)))
            (hpre_nodup : (pre.map Prod.fst).Nodup)
            (hpre_info : ∀ q' ∈ pre, q'.2 = D.stepAngle J b q'.1 ∧
              PlanState.stepTarget q'.1 = (0, c) ∧
              (st.setCube c knd).ValidStep q M k b q'.1)
            (e₀ : (Finset (Sites d L) → ℝ) × PlanState d L ×
              List (ReadStep d L × (Finset (Sites d L) → ℝ)))
            (he₀ : e₀ ∈ (D.buildPlanTree J b M k fuel (st.setCube c knd)).leavesOf θ') :
            D.LeafInvariant J b M k st (e₀.1, e₀.2.1, pre ++ e₀.2.2) := by
          have hcard' : ((st.setCube c knd).unreadBlocks q k).card ≤ fuel := by
            rw [PlanState.unreadBlocks_setCube hknd, Finset.card_erase_of_mem hp_un]
            omega
          have hθ'_st : ∀ X, θ' X ≠ 0 → D.stateFits J b k (st.setCube c knd) X :=
            fun X hX => D.stateFits_setCube (hfit' X hX).1 (hfit' X hX).2
          obtain ⟨hext', hcl', hnd', hpath', hfits'⟩ :=
            ih (st.setCube c knd) θ' hcard' hθ'_st e₀ he₀
          have hext : st.Extends e₀.2.1 :=
            PlanState.extends_trans (st.extends_setCube hua knd) hext'
          have hread_c : (st.setCube c knd).isRead 0 c := by
            simp [PlanState.isRead, PlanState.setCube, hknd]
          have hdisj : List.Disjoint (pre.map Prod.fst) (e₀.2.2.map Prod.fst) := by
            intro x hx hmem
            rcases List.mem_map.mp hx with ⟨q₁, hq₁, rfl⟩
            rcases List.mem_map.mp hmem with ⟨q₂, hq₂, heq⟩
            have h1 := (hpre_info q₁ hq₁).2.1
            have h2 := (hpath' q₂ hq₂).2.1
            rw [heq, h1] at h2
            exact h2 hread_c
          refine ⟨hext, hcl', ?_, ?_, hfits'⟩
          · rw [List.map_append, List.nodup_append]
            exact ⟨hpre_nodup, hnd', fun a ha b hb h => hdisj ha (h ▸ hb)⟩
          · intro q' hq'
            rcases List.mem_append.mp hq' with hq₁ | hq₂
            · obtain ⟨hang, htarg, hv⟩ := hpre_info q' hq₁
              exact ⟨hang, by rw [htarg]; exact hnot_read_a,
                PlanState.validStep_of_extends hext' hv⟩
            · obtain ⟨hang, hnr', hv⟩ := hpath' q' hq₂
              refine ⟨hang, fun hr => hnr' (PlanState.isRead_of_extends
                (st.extends_setCube hua knd) hr), hv⟩
        -- Unpack the 5 branches of the base-cube gadget in `he`
        simp only [PlanTree.leavesOf, List.mem_append, List.mem_map] at he
        rcases he with ⟨e₀, he₀, rfl⟩ | he_right
        · -- Branch 1: `.full`
          simpa using liftCube .full (by decide)
            (fun X => Real.cos (D.stepAngle J b (.block 0 c) X) * θ X)
            (fun X hX => by
              have hθX : θ X ≠ 0 := right_ne_zero_of_mul hX
              have hcos : Real.cos (blockAngle b 0 (D.occ J c X)) ≠ 0 := by
                have := left_ne_zero_of_mul hX
                simpa [stepAngle, D.blockOcc_zero J ha X] using this
              have hbds := blockAngle_cos_support hb 0 hcos
              rw [outerMargin_zero] at hbds
              exact ⟨hθ X hθX, hbds⟩)
            [(.block 0 c, D.stepAngle J b (.block 0 c))]
            (by simp [List.nodup_cons])
            (by
              intro q' hq'; simp only [List.mem_singleton] at hq'; subst hq'
              exact ⟨rfl, rfl, ha, by simp [PlanState.setCube], hprov .full⟩)
            e₀ he₀
        · rcases he_right with ⟨e₁, he₁, rfl⟩
          rcases he₁ with ⟨e₂, he₂, rfl⟩ | ⟨e₂, he₂, rfl⟩
          · -- `few` subtree: `.void` or `.occupied`
            rcases he₂ with ⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩
            · -- Branch 2: `.void`
              simpa using liftCube .void (by decide)
                (fun X => Real.cos (D.stepAngle J b (.occ c) X) *
                  (Real.cos (D.stepAngle J b (.mix c) X) *
                    (Real.sin (D.stepAngle J b (.block 0 c) X) * θ X)))
                (fun X hX => by
                  have hcos_occ := left_ne_zero_of_mul hX
                  have h1 := right_ne_zero_of_mul hX
                  have hcos_mix := left_ne_zero_of_mul h1
                  have h2 := right_ne_zero_of_mul h1
                  have hθX := right_ne_zero_of_mul h2
                  exact ⟨hθ X hθX, mixAngle_cos_support hb hcos_mix,
                    occAngle_cos_support hcos_occ⟩)
                [(.block 0 c, D.stepAngle J b (.block 0 c)),
                 (.mix c, D.stepAngle J b (.mix c)),
                 (.occ c, D.stepAngle J b (.occ c))]
                (by simp [List.nodup_cons])
                (by
                  intro q' hq'
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
                  rcases hq' with rfl | rfl | rfl
                  · exact ⟨rfl, rfl, ha, by simp [PlanState.setCube], hprov .void⟩
                  · exact ⟨rfl, rfl, ha, by simp [PlanState.setCube, Kind.rich]⟩
                  · exact ⟨rfl, rfl, ha, by simp [PlanState.setCube, Kind.sparse]⟩)
                e₀ he₀
            · -- Branch 3: `.occupied`
              simpa using liftCube .occupied (by decide)
                (fun X => Real.sin (D.stepAngle J b (.occ c) X) *
                  (Real.cos (D.stepAngle J b (.mix c) X) *
                    (Real.sin (D.stepAngle J b (.block 0 c) X) * θ X)))
                (fun X hX => by
                  have hsin_occ := left_ne_zero_of_mul hX
                  have h1 := right_ne_zero_of_mul hX
                  have hcos_mix := left_ne_zero_of_mul h1
                  have h2 := right_ne_zero_of_mul h1
                  have hθX := right_ne_zero_of_mul h2
                  exact ⟨hθ X hθX, mixAngle_cos_support hb hcos_mix,
                    occAngle_sin_support hsin_occ⟩)
                [(.block 0 c, D.stepAngle J b (.block 0 c)),
                 (.mix c, D.stepAngle J b (.mix c)),
                 (.occ c, D.stepAngle J b (.occ c))]
                (by simp [List.nodup_cons])
                (by
                  intro q' hq'
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
                  rcases hq' with rfl | rfl | rfl
                  · exact ⟨rfl, rfl, ha, by simp [PlanState.setCube], hprov .occupied⟩
                  · exact ⟨rfl, rfl, ha, by simp [PlanState.setCube, Kind.rich]⟩
                  · exact ⟨rfl, rfl, ha, by simp [PlanState.setCube, Kind.sparse]⟩)
                e₀ he₀
          · -- `mixed` subtree: `.low` or `.high`
            rcases he₂ with ⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩
            · -- Branch 4: `.low`
              simpa using liftCube .low (by decide)
                (fun X => Real.cos (D.stepAngle J b (.high c) X) *
                  (Real.sin (D.stepAngle J b (.mix c) X) *
                    (Real.sin (D.stepAngle J b (.block 0 c) X) * θ X)))
                (fun X hX => by
                  have hcos_hi := left_ne_zero_of_mul hX
                  have h1 := right_ne_zero_of_mul hX
                  have hsin_mix := left_ne_zero_of_mul h1
                  have h2 := right_ne_zero_of_mul h1
                  have hsin_blk : Real.sin (blockAngle b 0 (D.occ J c X)) ≠ 0 := by
                    have := left_ne_zero_of_mul h2
                    simpa [stepAngle, D.blockOcc_zero J ha X] using this
                  have hθX := right_ne_zero_of_mul h2
                  have hn := blockAngle_sin_support hb 0 hsin_blk
                  rw [innerMargin_zero] at hn
                  have hhi := highAngle_cos_support hcos_hi
                  have hlo : D.occ J c X ≤ 1 - 3 * b / 4 := by
                    rcases hn with hle | hge
                    · exact hle
                    · linarith
                  exact ⟨hθ X hθX, mixAngle_sin_support hb hsin_mix, hlo⟩)
                [(.block 0 c, D.stepAngle J b (.block 0 c)),
                 (.mix c, D.stepAngle J b (.mix c)),
                 (.high c, D.stepAngle J b (.high c))]
                (by simp [List.nodup_cons])
                (by
                  intro q' hq'
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
                  rcases hq' with rfl | rfl | rfl
                  · exact ⟨rfl, rfl, ha, by simp [PlanState.setCube], hprov .low⟩
                  · exact ⟨rfl, rfl, ha, by simp [PlanState.setCube, Kind.rich]⟩
                  · exact ⟨rfl, rfl, ha, by simp [PlanState.setCube, Kind.mixed]⟩)
                e₀ he₀
            · -- Branch 5: `.high`
              simpa using liftCube .high (by decide)
                (fun X => Real.sin (D.stepAngle J b (.high c) X) *
                  (Real.sin (D.stepAngle J b (.mix c) X) *
                    (Real.sin (D.stepAngle J b (.block 0 c) X) * θ X)))
                (fun X hX => by
                  have hsin_hi := left_ne_zero_of_mul hX
                  have h1 := right_ne_zero_of_mul hX
                  have h2 := right_ne_zero_of_mul h1
                  have hsin_blk : Real.sin (blockAngle b 0 (D.occ J c X)) ≠ 0 := by
                    have := left_ne_zero_of_mul h2
                    simpa [stepAngle, D.blockOcc_zero J ha X] using this
                  have hθX := right_ne_zero_of_mul h2
                  have hn := blockAngle_sin_support hb 0 hsin_blk
                  rw [innerMargin_zero] at hn
                  have hlo_hi := highAngle_sin_support hsin_hi
                  have hge : 2 + 3 * b / 4 ≤ D.occ J c X := by
                    rcases hn with hle | hge
                    · linarith
                    · exact hge
                  exact ⟨hθ X hθX, hge⟩)
                [(.block 0 c, D.stepAngle J b (.block 0 c)),
                 (.mix c, D.stepAngle J b (.mix c)),
                 (.high c, D.stepAngle J b (.high c))]
                (by simp [List.nodup_cons])
                (by
                  intro q' hq'
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
                  rcases hq' with rfl | rfl | rfl
                  · exact ⟨rfl, rfl, ha, by simp [PlanState.setCube], hprov .high⟩
                  · exact ⟨rfl, rfl, ha, by simp [PlanState.setCube, Kind.rich]⟩
                  · exact ⟨rfl, rfl, ha, by simp [PlanState.setCube, Kind.mixed]⟩)
                e₀ he₀
      | succ m =>
        dsimp only at he
        have hmk : m + 1 ≤ k := hpnr.1
        have hc : c ∈ corners d L (blockSide q (m + 1)) := hpnr.2.1
        have hnot_read_c : ¬ st.isRead (m + 1) c := hpnr.2.2.1
        have hub : st.bState (m + 1) c = .unread := by
          unfold PlanState.isRead at hnot_read_c; tauto
        have hprov (lbl : BlockLabel) : m + 1 = k ∨
            ∃ p' ∈ corners d L (blockSide q (m + 2)), c ∈ childBlocks d L q (m + 1) p' ∧
              (st.setBlock (m + 1) c lbl).bState (m + 2) p' ≠ .unread ∧
              ¬ (st.setBlock (m + 1) c lbl).isDeep q b (m + 2) p' := by
          have hext0 := st.extends_setBlock hub lbl
          rcases hpnr.2.2.2 with htop | ⟨_, p', hp', hch, hrp', hnd'⟩ | ⟨h0, _⟩
          · exact Or.inl htop
          · exact Or.inr ⟨p', hp', hch, by rwa [hext0.1 (m + 2) p' hrp'],
              PlanState.not_isDeep_of_extends hext0 hrp' hnd'⟩
          · omega
        have liftBlock (lbl : BlockLabel) (hlbl : lbl ≠ .unread)
            (θ' : Finset (Sites d L) → ℝ)
            (hθ'_st : ∀ X, θ' X ≠ 0 → D.stateFits J b k (st.setBlock (m + 1) c lbl) X)
            (e₀ : (Finset (Sites d L) → ℝ) × PlanState d L ×
              List (ReadStep d L × (Finset (Sites d L) → ℝ)))
            (he₀ : e₀ ∈ (D.buildPlanTree J b M k fuel (st.setBlock (m + 1) c lbl)).leavesOf θ') :
            D.LeafInvariant J b M k st
              (e₀.1, e₀.2.1, (.block (m + 1) c, D.stepAngle J b (.block (m + 1) c)) :: e₀.2.2) := by
          have hcard' : ((st.setBlock (m + 1) c lbl).unreadBlocks q k).card ≤ fuel := by
            rw [PlanState.unreadBlocks_setBlock hlbl, Finset.card_erase_of_mem hp_un]
            omega
          obtain ⟨hext', hcl', hnd', hpath', hfits'⟩ :=
            ih (st.setBlock (m + 1) c lbl) θ' hcard' hθ'_st e₀ he₀
          have hext : st.Extends e₀.2.1 :=
            PlanState.extends_trans (st.extends_setBlock hub lbl) hext'
          have hread_c : (st.setBlock (m + 1) c lbl).isRead (m + 1) c := by
            simp [PlanState.isRead, PlanState.setBlock, hlbl]
          have hnot_in : ReadStep.block (m + 1) c ∉ e₀.2.2.map Prod.fst := by
            intro hmem
            rcases List.mem_map.mp hmem with ⟨q₂, hq₂, heq⟩
            have h2 := (hpath' q₂ hq₂).2.1
            rw [heq] at h2
            exact h2 hread_c
          refine ⟨hext, hcl', List.nodup_cons.mpr ⟨hnot_in, hnd'⟩, ?_, hfits'⟩
          intro q' hq'
          rcases List.mem_cons.mp hq' with rfl | hq₂
          · refine ⟨rfl, hnot_read_c, ?_⟩
            apply PlanState.validStep_of_extends hext'
            exact ⟨hmk, hc, by simp [PlanState.setBlock, hlbl], hprov lbl⟩
          · obtain ⟨hang, hnr', hv⟩ := hpath' q' hq₂
            refine ⟨hang, fun hr => hnr' (PlanState.isRead_of_extends
              (st.extends_setBlock hub lbl) hr), hv⟩
        simp only [PlanTree.leavesOf, List.mem_append, List.mem_map] at he
        rcases he with ⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩
        · -- Left branch: `.full`
          exact liftBlock .full (by decide)
            (fun X => Real.cos (D.stepAngle J b (.block (m + 1) c) X) * θ X)
            (fun X hX => D.stateFits_setBlock_full (hθ X (right_ne_zero_of_mul hX))
              (blockAngle_cos_support hb (m + 1) (left_ne_zero_of_mul hX)))
            e₀ he₀
        · -- Right branch: `.nonfull`
          exact liftBlock .nonfull (by decide)
            (fun X => Real.sin (D.stepAngle J b (.block (m + 1) c) X) * θ X)
            (fun X hX => D.stateFits_setBlock_nonfull (hθ X (right_ne_zero_of_mul hX))
              (blockAngle_sin_support hb (m + 1) (left_ne_zero_of_mul hX)))
            e₀ he₀
    · simp only [PlanTree.leavesOf, List.mem_singleton] at he
      subst he
      exact ⟨PlanState.extends_refl st, PlanState.isClosed_of_no_eligible hne,
        List.nodup_nil, by simp, hθ⟩

theorem planTree_invariant {J b : ℝ} (hb : 0 < b) (M k : ℕ) :
    ∀ e ∈ (D.planTree J b M k).leavesOf (fun _ => 1),
      D.LeafInvariant J b M k (PlanState.init d L) e :=
  D.buildPlanTree_invariant hb M k _ _ _ le_rfl (fun X _ => D.stateFits_init J b k X)

/-- Every leaf entry of `planTree` produces an `allowed` labeling on `labelState f θ`. -/
theorem planTree_allowed {J b : ℝ} (hb : 0 < b) (M k : ℕ) (f : Wave d L)
    {e : (Finset (Sites d L) → ℝ) × PlanState d L ×
      List (ReadStep d L × (Finset (Sites d L) → ℝ))}
    (he : e ∈ (D.planTree J b M k).leavesOf (fun _ => 1)) :
    D.allowed J b M e.2.1.u (labelState f e.1) := by
  obtain ⟨_, hcl, _, _, hfits⟩ := D.planTree_invariant hb M k e he
  refine ⟨fun η hη a ha => ?_, hcl.2.2⟩
  have hθ : e.1 (holes η) ≠ 0 := by
    intro hz
    apply hη
    simp [labelState, weigh, hz]
  exact (hfits (holes η) hθ).1 a ha

end Grid

end WeakExchange
