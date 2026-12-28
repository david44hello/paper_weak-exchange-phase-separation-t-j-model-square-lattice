-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexMesh
public import WeakExchange.SurfaceGeometryGrid
import Mathlib

/-! # The mesh of a jittered partition draw

For `hp : ValidCellParams L m l` and `ω : PartSample d L m l`, install
`let _ : Mesh := jitterMesh hp ω` and use translation `jitterV hp ω`.
Theorems `jitter_cellIdx_eq_iff`, `jitter_fullCell`, and `jitter_cells` identify
the labels, their fibers, and the entire partition. If a geometric cell map
is already available, use `jitter_cellIdx_eq_comp` with its membership lemma.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex

open WeakExchange.Geometry
open HubbardDoping.Body (Tor)

variable {d L m l : ℕ}

lemma jitter_size (hp : ValidCellParams L m l) : m * l ≤ L := by
  have h := hp.lower
  rw [Nat.mul_assoc] at h
  omega

lemma jitter_l_le (hp : ValidCellParams L m l) : l ≤ L :=
  (Nat.le_mul_of_pos_left _ hp.m_pos).trans (jitter_size hp)

lemma jitter_m_le (hp : ValidCellParams L m l) : m ≤ L :=
  (Nat.le_mul_of_pos_right _ hp.l_pos).trans (jitter_size hp)

/-! ## From successive endpoints to lookup on one scale -/

/-- Include the terminal endpoint so that lookup treats the last interval uniformly. -/
structure JitterLayout (l L : ℕ) where
  count : ℕ
  start : ℕ → ℕ → ℕ
  width : ℕ → ℕ → ℕ
  pos : 1 ≤ l → l ≤ L → 1 ≤ count
  two : 1 ≤ l → 2 * l ≤ L → 2 ≤ count
  size : count * l ≤ L
  bound : ∀ a i, 1 ≤ l → l ≤ L → l ≤ width a i ∧ width a i ≤ 2 * l
  zero : ∀ a, start a 0 = 0
  step : ∀ a i, i < count → start a i + width a i = start a (i + 1)
  terminal : ∀ a, 1 ≤ count → start a count = L

namespace JitterLayout

variable (p : JitterLayout l L)

private lemma start_mono (a : ℕ) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ p.count) :
    p.start a i ≤ p.start a k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [← p.step a k hk]
    exact (ih (by omega)).trans (Nat.le_add_right _ _)

def lookup (a x : ℕ) : ℕ :=
  Nat.findGreatest (fun i => p.start a i ≤ x) p.count

private lemma lookup_start (a x : ℕ) : p.start a (p.lookup a x) ≤ x :=
  Nat.findGreatest_spec (P := fun i => p.start a i ≤ x) (Nat.zero_le p.count)
    (by rw [p.zero]; exact Nat.zero_le x)

lemma lookup_lt (a x : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (hx : x < L) :
    p.lookup a x < p.count := by
  have hle : p.lookup a x ≤ p.count := Nat.findGreatest_le _
  apply lt_of_le_of_ne hle
  intro he
  have h := p.lookup_start a x
  rw [he, p.terminal a (p.pos hl hL)] at h
  exact hx.not_ge h

lemma lookup_iff (a i x : ℕ) (hi : i < p.count) :
    p.lookup a x = i ↔ p.start a i ≤ x ∧ x < p.start a i + p.width a i := by
  rw [p.step a i hi]
  constructor
  · intro h
    refine ⟨h ▸ p.lookup_start a x, ?_⟩
    by_contra! hle
    have : i + 1 ≤ p.lookup a x := Nat.le_findGreatest hi hle
    omega
  · rintro ⟨hlo, hhi⟩
    refine le_antisymm ?_ (Nat.le_findGreatest hi.le hlo)
    by_contra! hlt
    have hle : p.lookup a x ≤ p.count := Nat.findGreatest_le _
    exact hhi.not_ge ((p.start_mono a hlt hle).trans (p.lookup_start a x))

@[instance_reducible] def toMesh (q : ∀ l L, JitterLayout l L) : Mesh where
  num l L := (q l L).count
  leftEnd l L := (q l L).start
  lenCell l L := (q l L).width
  locate l L := (q l L).lookup
  pos l L := (q l L).pos
  two l L := (q l L).two
  size l L := (q l L).size
  bound l L := (q l L).bound
  zero l L := (q l L).zero
  step l L a i h := (q l L).step a i (by omega)
  last l L a i h := by
    rw [(q l L).step a i (by omega), h, (q l L).terminal a (by omega)]
  end_le l L a i h := by
    rw [(q l L).step a i h]
    exact ((q l L).start_mono a h le_rfl).trans_eq ((q l L).terminal a (by omega))
  idx_lt l L := (q l L).lookup_lt
  idx_iff l L a i x _ _ hi _ := (q l L).lookup_iff a i x hi

/-! ## The regular fallback and the reanchored draw -/

/-- On all other scales the last regular interval absorbs the remainder of `L / l`. -/
def regular (l L : ℕ) : JitterLayout l L where
  count := L / l
  start _ i := if 0 < i ∧ i = L / l then L else i * l
  width _ i := if i + 1 = L / l then l + L % l else l
  pos hl hL := (Nat.le_div_iff_mul_le hl).2 (by simpa using hL)
  two hl hL := (Nat.le_div_iff_mul_le hl).2 hL
  size := Nat.div_mul_le_self L l
  bound _ i hl _ := by
    have := Nat.mod_lt L hl
    split <;> omega
  zero _ := by simp
  step _ i hi := by
    rw [ite_eq_right (by omega : ¬ (0 < i ∧ i = L / l))]
    by_cases h : i + 1 = L / l
    · rw [ite_eq_left h, ite_eq_left ⟨by omega, h⟩, ← Nat.add_assoc, ← Nat.succ_mul,
        Nat.succ_eq_add_one, h]
      exact Nat.div_add_mod' L l
    · rw [ite_eq_right h, ite_eq_right (by omega : ¬ (0 < i + 1 ∧ i + 1 = L / l)), Nat.succ_mul]
  terminal _ h := ite_eq_left ⟨h, rfl⟩

private lemma raw_zero_le (hp : ValidCellParams L m l)
    (u : Fin m → Fin (l / 4 + 1)) (i : Fin m) :
    rawEnd L m l u ⟨0, hp.m_pos⟩ ≤ rawEnd L m l u i := by
  rcases i with ⟨_ | i, hi⟩
  · exact le_rfl
  · exact (Nat.le_add_right _ l).trans
      (rawEnd_step_bounds hp u (j₁ := ⟨0, hp.m_pos⟩) (j₂ := ⟨i + 1, hi⟩) (Nat.succ_pos i)).1

/-- On unused axes take zero jitter. -/
def axis (u : Fin d → Fin m → Fin (l / 4 + 1)) (a : ℕ) : Fin m → Fin (l / 4 + 1) :=
  if h : a < d then u ⟨a, h⟩ else fun _ => 0

private lemma offset_step {a b c : ℕ} (hab : a ≤ b) (hbc : b < c) :
    b - a + (c - b) = c - a := by omega

/-- Subtract the first raw endpoint. The terminal endpoint is now exactly `L`. -/
def draw (hp : ValidCellParams L m l) (u : Fin d → Fin m → Fin (l / 4 + 1)) :
    JitterLayout l L where
  count := m
  start a i := if h : i < m then
      rawEnd L m l (axis u a) ⟨i, h⟩ - rawEnd L m l (axis u a) ⟨0, hp.m_pos⟩
    else L
  width a i := if h : i < m then coordLen L m l (axis u a) ⟨i, h⟩ else l
  pos _ _ := hp.m_pos
  two _ := hp.two_le_m
  size := jitter_size hp
  bound a i _ _ := by
    split
    · exact coordLen_bounds hp _ _
    · omega
  zero a := by rw [dite_eq_left (show 0 < m from hp.m_pos), Nat.sub_self]
  step a i hi := by
    rw [dite_eq_left hi, dite_eq_left hi, coordLen]
    have h0 := raw_zero_le hp (axis u a) ⟨i, hi⟩
    have h1 := rawEnd_lt_nextRawEnd hp (axis u a) ⟨i, hi⟩
    rw [offset_step h0 h1]
    by_cases h : i + 1 < m <;> simp [nextRawEnd, rawEnd, h]
  terminal a _ := dite_eq_right (Nat.lt_irrefl _)

/-- Extend a single layout to all pairs of scales. -/
def atScale (s : JitterLayout l L) (b N : ℕ) : JitterLayout b N :=
  if h : b = l ∧ N = L then h.1 ▸ h.2 ▸ s else regular b N

lemma atScale_self (s : JitterLayout l L) : s.atScale l L = s := by
  simp [atScale]

end JitterLayout

/-- The mesh of a sample uses only the first component (the jitters) on each axis. -/
@[instance_reducible] def jitterMesh (hp : ValidCellParams L m l) (ω : PartSample d L m l) :
    Mesh :=
  JitterLayout.toMesh (JitterLayout.draw hp (fun j => (ω j).1)).atScale

/-- Translation of the reanchored mesh, including the raw offset of the first endpoint. -/
def jitterV (hp : ValidCellParams L m l) (ω : PartSample d L m l) : Tor d L :=
  fun j => (ω j).2 + (rawEnd L m l (ω j).1 ⟨0, hp.m_pos⟩ : ZMod L)

/-- Padded cell label in the site type. -/
def padCellIdx (L : ℕ) (J : CellIdx d m) : Tor d L :=
  fun j => ((J j).val : ZMod L)

lemma jitterMesh_congr (hp : ValidCellParams L m l) {ω ω' : PartSample d L m l}
    (h : ∀ j, (ω j).1 = (ω' j).1) : jitterMesh hp ω = jitterMesh hp ω' := by
  unfold jitterMesh
  rw [funext h]

@[simp] lemma jitterMesh_shift (hp : ValidCellParams L m l) (ω : PartSample d L m l)
    (v : Tor d L) : jitterMesh hp (shiftPartSample v ω) = jitterMesh hp ω := rfl

@[simp] lemma jitterV_shift (hp : ValidCellParams L m l) (ω : PartSample d L m l)
    (v : Tor d L) : jitterV hp (shiftPartSample v ω) = jitterV hp ω + v := by
  funext j
  exact add_right_comm (ω j).2 (v j) _

/-! ## Evaluation at the scale of the draw -/

@[simp] lemma jitterMesh_num (hp : ValidCellParams L m l) (ω : PartSample d L m l) :
    @num (jitterMesh hp ω) l L = m := by
  change ((JitterLayout.draw hp (fun a => (ω a).1)).atScale l L).count = _
  rw [JitterLayout.atScale_self]
  rfl

lemma jitterMesh_leftEnd (hp : ValidCellParams L m l) (ω : PartSample d L m l)
    (j : Fin d) (i : Fin m) :
    @leftEnd (jitterMesh hp ω) l L j.val i.val =
      rawEnd L m l (ω j).1 i - rawEnd L m l (ω j).1 ⟨0, hp.m_pos⟩ := by
  change ((JitterLayout.draw hp (fun a => (ω a).1)).atScale l L).start j.val i.val = _
  rw [JitterLayout.atScale_self]
  simp [JitterLayout.draw, JitterLayout.axis, j.isLt, i.isLt]

lemma jitterMesh_lenCell (hp : ValidCellParams L m l) (ω : PartSample d L m l)
    (j : Fin d) (i : Fin m) :
    @lenCell (jitterMesh hp ω) l L j.val i.val = coordLen L m l (ω j).1 i := by
  change ((JitterLayout.draw hp (fun a => (ω a).1)).atScale l L).width j.val i.val = _
  rw [JitterLayout.atScale_self]
  simp [JitterLayout.draw, JitterLayout.axis, j.isLt, i.isLt]

lemma jitterV_add_leftEnd (hp : ValidCellParams L m l) (ω : PartSample d L m l)
    (j : Fin d) (i : Fin m) :
    jitterV hp ω j + (@leftEnd (jitterMesh hp ω) l L j.val i.val : ZMod L) =
      coordEnd L m l (ω j) i := by
  rw [jitterMesh_leftEnd, Nat.cast_sub (JitterLayout.raw_zero_le hp (ω j).1 i)]
  unfold jitterV coordEnd
  abel

section
variable [Mesh] [NeZero L]

/-- Inside a mesh interval the displacement from the translated left endpoint
cannot wrap past the cut at the translated origin. -/
private lemma axis_idx_iff (hl : 1 ≤ l) (hL : l ≤ L) (v x : Tor d L) (j : Fin d)
    {i : ℕ} (hi : i < num l L) :
    cellIdx l v x j = (i : ZMod L) ↔
      x j ∈ torusIco (v j + (leftEnd l L j.val i : ZMod L)) (lenCell l L j.val i) := by
  rw [← (ZMod.val_injective L).eq_iff, idx_val l hl hL,
    ZMod.val_natCast_of_lt (hi.trans_le (num_le l L hl)),
    Mesh.idx_iff l L j.val i _ hl hL hi (ZMod.val_lt _), mem_torusIco]
  have hend := Mesh.end_le l L j.val i hi
  have hlo := (Mesh.bound l L j.val i hl hL).1
  let e := v j + (leftEnd l L j.val i : ZMod L)
  have he : (e - v j).val = leftEnd l L j.val i := by
    rw [show e - v j = (leftEnd l L j.val i : ZMod L) from add_sub_cancel_left _ _,
      ZMod.val_natCast_of_lt (by omega)]
  change _ ↔ (x j - e).val < _
  rcases le_or_gt (e - v j).val (x j - v j).val with h | h
  · rw [zmod_val_sub_rel h]
    omega
  · rw [zmod_val_sub_rel_gt h]
    omega

end

lemma padCellIdx_val (hp : ValidCellParams L m l) (J : CellIdx d m) (j : Fin d) :
    (padCellIdx L J j).val = (J j).val :=
  ZMod.val_natCast_of_lt ((J j).isLt.trans_le (jitter_m_le hp))

lemma padCellIdx_injective (hp : ValidCellParams L m l) :
    Function.Injective (padCellIdx (d := d) (m := m) L) := by
  intro J K h
  funext j
  apply Fin.ext
  rw [← padCellIdx_val hp J j, ← padCellIdx_val hp K j, h]

section
variable [NeZero L]

/-- Exact identification of the mesh label, using the draw's full translation. -/
theorem jitter_cellIdx_eq_iff (hp : ValidCellParams L m l) (ω : PartSample d L m l)
    (J : CellIdx d m) (x : Tor d L) :
    @cellIdx (jitterMesh hp ω) d L l (jitterV hp ω) x = padCellIdx L J ↔
      x ∈ cell L m l ω J := by
  let _ : Mesh := jitterMesh hp ω
  rw [funext_iff, mem_cell_iff]
  refine forall_congr' fun j => ?_
  have hi : (J j).val < num l L := by rw [jitterMesh_num]; exact (J j).isLt
  rw [padCellIdx, axis_idx_iff hp.l_pos (jitter_l_le hp) _ _ j hi,
    jitterV_add_leftEnd, jitterMesh_lenCell]
  rfl

/-- The entire fiber over a padded index is the corresponding geometric cell. -/
theorem jitter_fullCell (hp : ValidCellParams L m l) (ω : PartSample d L m l)
    (J : CellIdx d m) :
    @fullCell (jitterMesh hp ω) d L _ l (jitterV hp ω) (padCellIdx L J) =
      cell L m l ω J := by
  ext x
  simp only [fullCell, Finset.mem_filter, Finset.mem_univ, true_and, jitter_cellIdx_eq_iff]

/-- Use any existing assignment of geometric labels by supplying its membership proof. -/
theorem jitter_cellIdx_eq_comp (hp : ValidCellParams L m l) (ω : PartSample d L m l)
    (C : Tor d L → CellIdx d m) (hC : ∀ x, x ∈ cell L m l ω (C x)) :
    @cellIdx (jitterMesh hp ω) d L l (jitterV hp ω) = padCellIdx L ∘ C :=
  funext fun x => (jitter_cellIdx_eq_iff hp ω (C x) x).mpr (hC x)

/-- The same mesh works for every translation of the fixed jitters. -/
theorem jitter_cellIdx_shift_iff (hp : ValidCellParams L m l) (ω : PartSample d L m l)
    (v : Tor d L) (J : CellIdx d m) (x : Tor d L) :
    @cellIdx (jitterMesh hp ω) d L l (jitterV hp ω + v) x = padCellIdx L J ↔
      x ∈ cell L m l (shiftPartSample v ω) J := by
  rw [← jitterV_shift]
  exact jitter_cellIdx_eq_iff hp (shiftPartSample v ω) J x

/-- The realized labels are exactly the padded geometric indices. -/
theorem jitter_cellIdx_image (hp : ValidCellParams L m l) (ω : PartSample d L m l) :
    Finset.univ.image (@cellIdx (jitterMesh hp ω) d L l (jitterV hp ω)) =
      (Finset.univ : Finset (CellIdx d m)).image (padCellIdx L) := by
  ext i
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    have hx : x ∈ Finset.univ.biUnion (cell L m l ω) := by
      rw [biUnion_cell hp ω]
      exact Finset.mem_univ x
    obtain ⟨J, _, hxJ⟩ := Finset.mem_biUnion.mp hx
    exact ⟨J, ((jitter_cellIdx_eq_iff hp ω J x).mpr hxJ).symm⟩
  · rintro ⟨J, rfl⟩
    exact ⟨cellCorner L m l ω J, (jitter_cellIdx_eq_iff hp ω J _).mpr
      (cellCorner_mem_cell hp ω J)⟩

/-- Equality of the two finite families of nonempty cells. -/
theorem jitter_cells (hp : ValidCellParams L m l) (ω : PartSample d L m l) :
    (Finset.univ.image (@cellIdx (jitterMesh hp ω) d L l (jitterV hp ω))).image
        (@fullCell (jitterMesh hp ω) d L _ l (jitterV hp ω)) =
      Finset.univ.image (cell L m l ω) := by
  rw [jitter_cellIdx_image, Finset.image_image]
  exact Finset.image_congr fun J _ => jitter_fullCell hp ω J

end
end WeakExchange.Flex
