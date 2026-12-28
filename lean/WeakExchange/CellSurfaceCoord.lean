-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Surface
public import WeakExchange.Interior
public import WeakExchange.LeafLaw
public import WeakExchange.PlanBlocks
public import WeakExchange.GridBuild
import Mathlib

/-!
# Coordinate plane snapping, shift distributions, and cell grids on the torus

One-dimensional periodic interval geometry on `ZMod L`, random jittered cell ends
`⌊j L / m⌋ + u_j + t` of Section 8.1, plane snapping in positive direction,
bounded-density independent shift laws (including the uniform law and the
quartic `t^2 (1 - t)^2` law of Section 4.4), and construction of the small
`Cells` partition of Section 7.3 for large `R`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace CellSurface

open HubbardCoexistence HubbardFerro HubbardSurface

/-! ## Section 1: Small cells `Cells d L R w` for large `R` -/

/-- Closed-form integer cell side `⌈w * R / 8⌉₊` in `[w * R / 8, w * R / 4]`. -/
def ceilCellSide (R w : ℝ) : ℕ := ⌈w * R / 8⌉₊

lemma ceilCellSide_bounds {R w : ℝ} (hwR : 8 ≤ w * R) :
    0 < ceilCellSide R w ∧
      w * R / 8 ≤ (ceilCellSide R w : ℝ) ∧ (ceilCellSide R w : ℝ) ≤ w * R / 4 := by
  unfold ceilCellSide
  have h1 : (1 : ℝ) ≤ w * R / 8 := by linarith
  have hlo : w * R / 8 ≤ (⌈w * R / 8⌉₊ : ℝ) := Nat.le_ceil _
  have hlt : (⌈w * R / 8⌉₊ : ℝ) < w * R / 8 + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have hpos : (1 : ℕ) ≤ ⌈w * R / 8⌉₊ := by exact_mod_cast h1.trans hlo
  exact ⟨by omega, hlo, by linarith⟩

/-- For `8 ≤ w * R`, a dyadic power `2 ^ (j + 1)` lies in `[w * R / 8, w * R / 4]`. -/
lemma exists_dyadic_cellSide {R w : ℝ} (hwR : 8 ≤ w * R) :
    ∃ j : ℕ, (2 : ℝ) ^ j ≤ w * R / 8 ∧
      w * R / 8 ≤ ((2 ^ (j + 1) : ℕ) : ℝ) ∧ ((2 ^ (j + 1) : ℕ) : ℝ) ≤ w * R / 4 := by
  have h1 : (1 : ℝ) ≤ w * R / 8 := by linarith
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near h1 (by norm_num : (1 : ℝ) < 2)
  refine ⟨j, hj, ?_, ?_⟩
  · push_cast; exact hj'.le
  · push_cast; rw [pow_succ]; linarith

/-- Explicit `Cells d L R w` from `ceilCellSide R w` whenever it divides `L`. -/
def ceilCells (d : Dim) {L : ℕ} {R w : ℝ} (hwR : 8 ≤ w * R)
    (hdvd : ceilCellSide R w ∣ L) (offset : Sites d L := 0) : Cells d L R w where
  k := ceilCellSide R w
  pos := (ceilCellSide_bounds hwR).1
  divides := hdvd
  size := (ceilCellSide_bounds hwR).2
  offset := offset

/-- Large-`R` existence of an even dyadic cell side `k = 2 ^ (j + 1)` and the resulting
`Cells d L R w` structure on every torus whose side `L` is a multiple of `k`. -/
theorem exists_cells_large_R (d : Dim) {w : ℝ} (hw : 0 < w) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∃ k : ℕ, 0 < k ∧ Even k ∧ w * R / 8 ≤ (k : ℝ) ∧ (k : ℝ) ≤ w * R / 4 ∧
        ∀ (L : ℕ), k ∣ L → ∀ offset : Sites d L,
          ∃ K : Cells d L R w, K.k = k ∧ K.offset = offset := by
  refine ⟨max 1 (8 / w), le_max_left _ _, fun R hR => ?_⟩
  have h8w : 8 / w ≤ R := (le_max_right _ _).trans hR
  have hwR : 8 ≤ w * R := by
    have := (div_le_iff₀ hw).mp h8w
    linarith
  obtain ⟨j, _, hlo, hhi⟩ := exists_dyadic_cellSide hwR
  let k := 2 ^ (j + 1)
  have hk_pos : 0 < k := by positivity
  have hk_even : Even k := ⟨2 ^ j, by dsimp [k]; rw [pow_succ]; ring⟩
  refine ⟨k, hk_pos, hk_even, hlo, hhi, fun L hdvd offset => ?_⟩
  exact ⟨⟨k, hk_pos, hdvd, ⟨hlo, hhi⟩, offset⟩, rfl, rfl⟩

/-- When `CorrectPeriod R ρ q` holds with `q ∣ L` and `w ≤ 8 * ρ`, the dyadic cell side
`k = 2 ^ (j + 1)` automatically divides `q` and `L`, exhibiting `Cells d L R w`. -/
theorem exists_cells_of_correctPeriod (d : Dim) {L q : ℕ} {R w ρ : ℝ}
    (hR : 0 < R) (hwR : 8 ≤ w * R) (hwρ : w ≤ 8 * ρ) (hp : CorrectPeriod R ρ q) (hqL : q ∣ L)
    (offset : Sites d L := 0) :
    ∃ K : Cells d L R w, K.k ∣ q ∧ K.offset = offset := by
  have _ := hp.torus hqL
  obtain ⟨m₀, _, hmu₀, hmdvd₀⟩ := hp
  obtain ⟨j, hj, hlo, hhi⟩ := exists_dyadic_cellSide hwR
  have hlt_pow : (2 : ℝ) ^ j < (2 : ℝ) ^ (m₀ + 1) := by
    calc (2 : ℝ) ^ j ≤ w * R / 8 := hj
      _ ≤ (8 * ρ) * R / 8 := by gcongr
      _ = ρ * R := by ring
      _ < (2 : ℝ) ^ (m₀ + 1) := hmu₀
  have hjm : j < m₀ + 1 := by
    by_contra! hge
    have : (2 : ℝ) ^ (m₀ + 1) ≤ (2 : ℝ) ^ j :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge
    linarith
  have hdvd_q : 2 ^ (j + 1) ∣ q := (pow_dvd_pow 2 (Nat.succ_le_of_lt hjm)).trans hmdvd₀
  exact ⟨⟨2 ^ (j + 1), by positivity, hdvd_q.trans hqL, ⟨hlo, hhi⟩, offset⟩, hdvd_q, rfl⟩

section CellsGeometry
variable {d : Dim} {L : ℕ} [NeZero L] {R w : ℝ}

lemma card_cells_origins (K : Cells d L R w) :
    K.origins.card = (L / K.k) ^ d.toNat := by
  unfold Cells.origins
  rw [Finset.card_image_of_injective _ (add_left_injective K.offset), card_corners d K.divides]

lemma cells_box_pairwiseDisjoint (K : Cells d L R w) :
    (K.origins : Set (Sites d L)).PairwiseDisjoint K.box := by
  intro z₁ hz₁ z₂ hz₂ hne
  obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hz₁
  obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hz₂
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
  have hsub (c : Sites d L) (hx : x ∈ K.box (c + K.offset)) :
      x - K.offset ∈ cube K.k c := by
    rw [Cells.box, cube, Finset.mem_filter] at hx
    rw [cube, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i => ?_⟩
    have hdiff : (x - K.offset) i - c i = x i - (c + K.offset) i := by
      simp only [Pi.sub_apply, Pi.add_apply]; abel
    rw [hdiff]
    exact hx.2 i
  have he₁ := (cornerOf_eq_iff K.divides (x - K.offset) hc₁).mpr (hsub c₁ hx₁)
  have he₂ := (cornerOf_eq_iff K.divides (x - K.offset) hc₂).mpr (hsub c₂ hx₂)
  rw [← he₁, he₂]

lemma cells_biUnion_box (K : Cells d L R w) :
    K.origins.biUnion K.box = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
  let c := cornerOf d L K.k (x - K.offset)
  refine ⟨c + K.offset, Finset.mem_image_of_mem _ (cornerOf_mem_corners K.k (x - K.offset)), ?_⟩
  have hmem := mem_cube_cornerOf K.divides (x - K.offset)
  rw [cube, Finset.mem_filter] at hmem
  rw [Cells.box, cube, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun i => ?_⟩
  have hdiff : x i - (c + K.offset) i = (x - K.offset) i - c i := by
    simp only [Pi.sub_apply, Pi.add_apply]; abel
  rw [hdiff]
  exact hmem.2 i

open Classical in
/-- Every small cell `K.box z` is contained in its enlarged `40 w` box `K.large z`
whenever `0 < w` and `0 < R`. -/
lemma cells_box_subset_large (K : Cells d L R w) (hw : 0 < w) (hR : 0 < R) (z : Sites d L) :
    K.box z ⊆ K.large z := by
  intro x hx
  rw [Cells.box, cube, Finset.mem_filter] at hx
  rw [Cells.large, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun j => ?_⟩
  let r := (x j - z j).val
  have hr_lt : r < K.k := hx.2 j
  refine ⟨(r : ℤ), ?_, ?_, ?_⟩
  · simp [r]
  · have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hk_hi : (K.k : ℝ) ≤ w * R / 4 := K.size.2
    have hwR : 0 < w * R := mul_pos hw hR
    push_cast
    linarith
  · have hr_le : (r : ℝ) + 1 ≤ (K.k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hr_lt
    have hk_hi : (K.k : ℝ) ≤ w * R / 4 := K.size.2
    have hwR : 0 < w * R := mul_pos hw hR
    push_cast
    linarith

end CellsGeometry

/-! ## Section 2: One-dimensional cyclic intervals and plane grids on `ZMod L` -/

/-- Half-open cyclic interval `[a, a + s)` on `ZMod L`. -/
def torIco {L : ℕ} [NeZero L] (a : ZMod L) (s : ℕ) : Finset (ZMod L) :=
  Finset.univ.filter fun x => (x - a).val < s

@[simp]
lemma mem_torIco {L : ℕ} [NeZero L] {a x : ZMod L} {s : ℕ} :
    x ∈ torIco a s ↔ (x - a).val < s := by
  simp [torIco]

lemma self_mem_torIco {L : ℕ} [NeZero L] (a : ZMod L) {s : ℕ} (hs : 0 < s) :
    a ∈ torIco a s := by
  rw [mem_torIco, sub_self, ZMod.val_zero]
  exact hs

lemma torIco_univ {L : ℕ} [NeZero L] (a : ZMod L) {s : ℕ} (hs : L ≤ s) :
    torIco a s = Finset.univ := by
  ext x
  simp [(ZMod.val_lt (x - a)).trans_le hs]

lemma card_torIco {L : ℕ} [NeZero L] (a : ZMod L) {s : ℕ} (hs : s ≤ L) :
    (torIco a s).card = s := by
  have heq : torIco a s = (Finset.range s).image (fun k : ℕ => a + (k : ZMod L)) := by
    ext x
    simp only [mem_torIco, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hx
      exact ⟨(x - a).val, hx, by rw [ZMod.natCast_zmod_val]; abel⟩
    · rintro ⟨k, hk, rfl⟩
      rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (hk.trans_le hs)]
      exact hk
  rw [heq, Finset.card_image_of_injOn]
  · exact Finset.card_range s
  · intro k₁ hk₁ k₂ hk₂ he
    have h1 : k₁ < L := (Finset.mem_range.mp hk₁).trans_le hs
    have h2 : k₂ < L := (Finset.mem_range.mp hk₂).trans_le hs
    have hc : (k₁ : ZMod L) = (k₂ : ZMod L) := add_left_cancel he
    have hv := congrArg ZMod.val hc
    rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv

/-- Every site in a cyclic interval `torIco c s` (`1 ≤ b ≤ s ≤ L`) is covered by a
sub-interval `torIco a b ⊆ torIco c s`. -/
lemma exists_sub_torIco {L : ℕ} [NeZero L] {c x : ZMod L} {b s : ℕ}
    (hb : 1 ≤ b) (hbs : b ≤ s) (hsL : s ≤ L) (hx : x ∈ torIco c s) :
    ∃ a : ZMod L, x ∈ torIco a b ∧ torIco a b ⊆ torIco c s := by
  rw [mem_torIco] at hx
  let r := (x - c).val
  have hr_lt : r < s := hx
  let k := min r (s - b)
  refine ⟨c + (k : ZMod L), ?_, ?_⟩
  · rw [mem_torIco]
    have hkr : k ≤ r := min_le_left _ _
    have hrk_lt : r - k < b := by dsimp [k]; omega
    have heq : x - (c + (k : ZMod L)) = (((r - k : ℕ) : ZMod L)) := by
      dsimp [r]
      rw [Nat.cast_sub hkr, ZMod.natCast_zmod_val]
      abel
    rw [heq, ZMod.val_natCast_of_lt (by omega)]
    exact hrk_lt
  · intro y hy
    rw [mem_torIco] at hy ⊢
    let t := (y - (c + (k : ZMod L))).val
    have ht_lt : t < b := hy
    have hkt_lt : k + t < s := by dsimp [k]; omega
    have heq : y - c = (((k + t : ℕ) : ZMod L)) := by
      dsimp [t]
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
      abel
    rw [heq, ZMod.val_natCast_of_lt (hkt_lt.trans_le hsL)]
    exact hkt_lt

/-- A nonempty finite set of points on `ZMod L` whose distinct elements have cyclic
gaps at least `h` (with `h ≤ L`). -/
structure IsPlaneSet {L : ℕ} (h : ℕ) (P : Finset (ZMod L)) : Prop where
  nonempty : P.Nonempty
  le_L : h ≤ L
  min_gap : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → h ≤ (p₂ - p₁).val

lemma IsPlaneSet.mono {L h₁ h₂ : ℕ} {P : Finset (ZMod L)}
    (hle : h₁ ≤ h₂) (hP : IsPlaneSet h₂ P) : IsPlaneSet h₁ P where
  nonempty := hP.nonempty
  le_L := hle.trans hP.le_L
  min_gap p₁ hp₁ p₂ hp₂ hne := hle.trans (hP.min_gap p₁ hp₁ p₂ hp₂ hne)

lemma IsPlaneSet.shift {L h : ℕ} {P : Finset (ZMod L)}
    (hP : IsPlaneSet h P) (v : ZMod L) : IsPlaneSet h (P.image (· + v)) where
  nonempty := hP.nonempty.image _
  le_L := hP.le_L
  min_gap p₁' hp₁' p₂' hp₂' hne' := by
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hp₁'
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hp₂'
    have hne : p₁ ≠ p₂ := fun he => hne' (by rw [he])
    have hsub : (p₂ + v) - (p₁ + v) = p₂ - p₁ := by abel
    rw [hsub]
    exact hP.min_gap p₁ hp₁ p₂ hp₂ hne

/-- Any cyclic window `torIco c W` of length `W ≤ k * h` (`0 < h`) contains at most `k`
points of `P`. -/
lemma IsPlaneSet.card_inter_torIco_le {L h : ℕ} [NeZero L] {P : Finset (ZMod L)}
    (hP : IsPlaneSet h P) (hh : 0 < h) (c : ZMod L) {W k : ℕ} (hW : W ≤ k * h) :
    (P ∩ torIco c W).card ≤ k := by
  let f : ZMod L → ℕ := fun p => (p - c).val / h
  have hmaps : ∀ p ∈ P ∩ torIco c W, f p ∈ Finset.range k := by
    intro p hp
    have hlt : (p - c).val < k * h := (mem_torIco.mp (Finset.mem_inter.mp hp).2).trans_le hW
    rw [Finset.mem_range, mul_comm k h] at *
    exact Nat.div_lt_of_lt_mul hlt
  have hinj : Set.InjOn f ↑(P ∩ torIco c W) := by
    intro p₁ hp₁ p₂ hp₂ hfeq
    have hp₁P := (Finset.mem_inter.mp (Finset.mem_coe.mp hp₁)).1
    have hp₂P := (Finset.mem_inter.mp (Finset.mem_coe.mp hp₂)).1
    let v₁ := (p₁ - c).val
    let v₂ := (p₂ - c).val
    have hv₁L : v₁ < L := ZMod.val_lt _
    have hv₂L : v₂ < L := ZMod.val_lt _
    have hdiv : v₁ / h = v₂ / h := hfeq
    have hmod₁ := Nat.div_add_mod v₁ h
    rw [hdiv] at hmod₁
    have hmod₂ := Nat.div_add_mod v₂ h
    have hrem₁ := Nat.mod_lt v₁ hh
    have hrem₂ := Nat.mod_lt v₂ hh
    rcases lt_trichotomy v₁ v₂ with hlt | heq | hgt
    · exfalso
      have hne : p₁ ≠ p₂ := fun he => by subst he; exact hlt.false
      have hsub : p₂ - p₁ = (((v₂ - v₁ : ℕ) : ZMod L)) := by
        dsimp [v₁, v₂]
        rw [Nat.cast_sub hlt.le, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        abel
      have hval : (p₂ - p₁).val = v₂ - v₁ := by
        rw [hsub, ZMod.val_natCast_of_lt (by omega)]
      have hgap := hP.min_gap p₁ hp₁P p₂ hp₂P hne
      omega
    · have hsub_eq : p₁ - c = p₂ - c := ZMod.val_injective L heq
      exact sub_left_injective hsub_eq
    · exfalso
      have hne : p₂ ≠ p₁ := fun he => by subst he; exact hgt.false
      have hsub : p₁ - p₂ = (((v₁ - v₂ : ℕ) : ZMod L)) := by
        dsimp [v₁, v₂]
        rw [Nat.cast_sub hgt.le, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        abel
      have hval : (p₁ - p₂).val = v₁ - v₂ := by
        rw [hsub, ZMod.val_natCast_of_lt (by omega)]
      have hgap := hP.min_gap p₂ hp₂P p₁ hp₁P hne
      omega
  calc (P ∩ torIco c W).card ≤ (Finset.range k).card :=
        Finset.card_le_card_of_injOn f hmaps hinj
    _ = k := Finset.card_range k

/-- Cyclic step length from `p` to the next distinct element of `P` (`L` if `P ⊆ {p}`). -/
def planeStep {L : ℕ} (P : Finset (ZMod L)) (p : ZMod L) : ℕ :=
  if h : (P.erase p).Nonempty then (P.erase p).inf' h (fun q => (q - p).val) else L

/-- Half-open segment `[p, p + planeStep P p)` determined by `p ∈ P`. -/
def planeSeg {L : ℕ} [NeZero L] (P : Finset (ZMod L)) (p : ZMod L) : Finset (ZMod L) :=
  torIco p (planeStep P p)

lemma planeStep_le_L {L : ℕ} [NeZero L] (P : Finset (ZMod L)) (p : ZMod L) :
    planeStep P p ≤ L := by
  unfold planeStep
  split_ifs with h
  · obtain ⟨q, hq⟩ := h
    exact (Finset.inf'_le _ hq).trans (ZMod.val_lt _).le
  · exact le_rfl

lemma planeStep_le_sub {L : ℕ} {P : Finset (ZMod L)} {p q : ZMod L}
    (hq : q ∈ P) (hne : q ≠ p) :
    planeStep P p ≤ (q - p).val := by
  have hmem : q ∈ P.erase p := Finset.mem_erase.mpr ⟨hne, hq⟩
  have hne' : (P.erase p).Nonempty := ⟨q, hmem⟩
  unfold planeStep
  simp only [hne', ↓reduceDIte]
  exact Finset.inf'_le _ hmem

lemma IsPlaneSet.le_planeStep {L h : ℕ} {P : Finset (ZMod L)}
    (hP : IsPlaneSet h P) {p : ZMod L} (hp : p ∈ P) :
    h ≤ planeStep P p := by
  unfold planeStep
  split_ifs with hne
  · rw [Finset.le_inf'_iff]
    intro q hq
    exact hP.min_gap p hp q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq).symm
  · exact hP.le_L

lemma add_planeStep_mem {L : ℕ} [NeZero L] {P : Finset (ZMod L)} {p : ZMod L}
    (hlt : planeStep P p < L) :
    p + (planeStep P p : ZMod L) ∈ P := by
  unfold planeStep at hlt ⊢
  split_ifs at hlt ⊢ with hne
  · obtain ⟨q, hq_mem, hq_eq⟩ := Finset.exists_mem_eq_inf' hne (fun q => (q - p).val)
    rw [hq_eq, ZMod.natCast_zmod_val, add_sub_cancel]
    exact Finset.mem_of_mem_erase hq_mem
  · omega

lemma planeStep_shift {L : ℕ} (P : Finset (ZMod L)) (v p : ZMod L) :
    planeStep (P.image (· + v)) (p + v) = planeStep P p := by
  have her : (P.image (· + v)).erase (p + v) = (P.erase p).image (· + v) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hne, q, hq, rfl⟩
      exact ⟨q, ⟨fun he => hne (by rw [he]), hq⟩, rfl⟩
    · rintro ⟨q, ⟨hne, hq⟩, rfl⟩
      exact ⟨fun he => hne (add_right_cancel he), q, hq, rfl⟩
  unfold planeStep
  by_cases h : (P.erase p).Nonempty
  · have h' : ((P.image (· + v)).erase (p + v)).Nonempty := by
      rw [her]; exact h.image _
    simp only [h, h', ↓reduceDIte]
    apply le_antisymm
    · rw [Finset.le_inf'_iff]
      intro q hq
      have hqv : q + v ∈ (P.image (· + v)).erase (p + v) := by
        rw [her]; exact Finset.mem_image_of_mem _ hq
      refine (Finset.inf'_le _ hqv).trans ?_
      have : (q + v) - (p + v) = q - p := by abel
      rw [this]
    · rw [Finset.le_inf'_iff]
      intro q' hq'
      rw [her] at hq'
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hq'
      have : (q + v) - (p + v) = q - p := by abel
      rw [this]
      exact Finset.inf'_le _ hq
  · have h' : ¬((P.image (· + v)).erase (p + v)).Nonempty := by
      rw [her]
      rintro ⟨x, hx⟩
      obtain ⟨y, hy, _⟩ := Finset.mem_image.mp hx
      exact h ⟨y, hy⟩
    simp only [h, h', ↓reduceDIte]

lemma planeSeg_pairwiseDisjoint {L : ℕ} [NeZero L] (P : Finset (ZMod L)) :
    (P : Set (ZMod L)).PairwiseDisjoint (planeSeg P) := by
  intro p₁ hp₁ p₂ hp₂ hne
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
  rw [planeSeg, mem_torIco] at hx₁ hx₂
  have h12 : (x - p₁).val < (p₂ - p₁).val := hx₁.trans_le (planeStep_le_sub hp₂ hne.symm)
  have h21 : (x - p₂).val < (p₁ - p₂).val := hx₂.trans_le (planeStep_le_sub hp₁ hne)
  let _ : NeZero (p₂ - p₁) := ⟨sub_ne_zero.mpr hne.symm⟩
  have hneg : (p₁ - p₂).val = L - (p₂ - p₁).val := by
    have : p₁ - p₂ = -(p₂ - p₁) := by abel
    rw [this, ZMod.val_neg_of_ne_zero]
  have hltL : (p₁ - p₂).val + (x - p₁).val < L := by
    have := ZMod.val_lt (p₂ - p₁)
    omega
  have hx2_eq : x - p₂ = ((((p₁ - p₂).val + (x - p₁).val : ℕ) : ZMod L)) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    abel
  rw [hx2_eq, ZMod.val_natCast_of_lt hltL] at h21
  omega

lemma biUnion_planeSeg {L : ℕ} [NeZero L] {P : Finset (ZMod L)} (hP : P.Nonempty) :
    P.biUnion (planeSeg P) = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
  obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_mem_eq_inf' hP (fun p => (x - p).val)
  refine ⟨p₀, hp₀, ?_⟩
  rw [planeSeg, mem_torIco]
  by_cases hlt : planeStep P p₀ < L
  · let q := p₀ + (planeStep P p₀ : ZMod L)
    have hqP : q ∈ P := add_planeStep_mem hlt
    by_contra! hge
    have hsub_lt : (x - p₀).val - planeStep P p₀ < L := by
      have := ZMod.val_lt (x - p₀); omega
    have hxq_eq : x - q = ((((x - p₀).val - planeStep P p₀ : ℕ) : ZMod L)) := by
      dsimp [q]
      rw [Nat.cast_sub hge, ZMod.natCast_zmod_val]
      abel
    have hxq_val : (x - q).val = (x - p₀).val - planeStep P p₀ := by
      rw [hxq_eq, ZMod.val_natCast_of_lt hsub_lt]
    have hle_min : (x - p₀).val ≤ (x - q).val := by
      rw [← hmin]; exact Finset.inf'_le _ hqP
    have hstep_pos : 0 < planeStep P p₀ := by
      by_contra! h0
      have hqp₀ : q = p₀ := by dsimp [q]; rw [Nat.le_zero.mp h0]; simp
      unfold planeStep at h0
      split_ifs at h0 with hne
      · obtain ⟨r, hr_mem, hr_eq⟩ := Finset.exists_mem_eq_inf' hne (fun r => (r - p₀).val)
        have hr0 : (r - p₀).val = 0 := by omega
        have : r = p₀ := sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hr0)
        exact (Finset.ne_of_mem_erase hr_mem) this
      · exact (NeZero.ne L) (Nat.le_zero.mp h0)
    omega
  · have heqL : planeStep P p₀ = L := le_antisymm (planeStep_le_L P p₀) (Nat.le_of_not_lt hlt)
    rw [heqL]
    exact ZMod.val_lt _

/-- Stepping by `+1` exits `planeSeg P p` only by landing directly on a point of `P`. -/
lemma add_one_mem_of_not_mem_planeSeg {L : ℕ} [NeZero L] {P : Finset (ZMod L)}
    {p x : ZMod L} (hx : x ∈ planeSeg P p) (hx1 : x + 1 ∉ planeSeg P p) :
    x + 1 ∈ P := by
  rw [planeSeg, mem_torIco] at hx hx1
  have hltL : planeStep P p < L := by
    by_contra! hge
    exact hx1 ((ZMod.val_lt _).trans_le hge)
  by_cases hstep : (x - p).val + 1 < planeStep P p
  · exfalso
    have heq : (x + 1) - p = ((((x - p).val + 1 : ℕ) : ZMod L)) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      abel
    rw [heq, ZMod.val_natCast_of_lt (hstep.trans hltL)] at hx1
    exact hx1 hstep
  · have heq_step : (x - p).val + 1 = planeStep P p := by omega
    have hxp1 : x + 1 = p + (planeStep P p : ZMod L) := by
      rw [← heq_step, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      abel
    rw [hxp1]
    exact add_planeStep_mem hltL

/-! ## Section 3: Random 1D cell partition `⌊j L / m⌋ + u_j + t` and plane snapping -/

/-- Section 8.1 scale condition `L / m ∈ [(11/8) l, (3/2) l]`. -/
structure CellParams (L m l : ℕ) : Prop where
  l_pos : 1 ≤ l
  m_pos : 1 ≤ m
  lower : 11 * m * l ≤ 8 * L
  upper : 2 * L ≤ 3 * m * l

lemma exists_cellParams {L l : ℕ} (hl : 1 ≤ l) (hL : 17 * l ≤ L) :
    ∃ m : ℕ, CellParams L m l := by
  let m := (8 * L) / (11 * l)
  have h11 : 0 < 11 * l := by omega
  have hdiv : (11 * l) * m + (8 * L) % (11 * l) = 8 * L := Nat.div_add_mod (8 * L) (11 * l)
  have hmod : (8 * L) % (11 * l) < 11 * l := Nat.mod_lt (8 * L) h11
  have hcomm : 11 * m * l = (11 * l) * m := by ring
  have hcomm2 : 3 * m * l = 3 * (l * m) := by ring
  refine ⟨m, hl, (Nat.le_div_iff_mul_le h11).mpr (by omega), by omega, ?_⟩
  nlinarith

lemma CellParams.two_le_m {L m l : ℕ} (hp : CellParams L m l) (h2l : 2 * l ≤ L) :
    2 ≤ m := by
  have := hp.l_pos; have := hp.m_pos; have := hp.upper
  nlinarith

lemma CellParams.three_le_L {L m l : ℕ} (hp : CellParams L m l) (h2l : 2 * l ≤ L) :
    3 ≤ L := by
  have := hp.two_le_m h2l; have := hp.l_pos; have := hp.lower
  nlinarith

/-- Finite uniform sample space for one coordinate of the cell partition `𝒫`. -/
abbrev CoordDraw (L m l : ℕ) : Type :=
  (Fin m → Fin (l / 4 + 1)) × ZMod L

instance instNonemptyCoordDraw (L m l : ℕ) [NeZero L] : Nonempty (CoordDraw L m l) :=
  ⟨(fun _ => ⟨0, Nat.succ_pos _⟩, 0)⟩

def rawEnd (L m l : ℕ) (u : Fin m → Fin (l / 4 + 1)) (j : Fin m) : ℕ :=
  (j.val * L) / m + (u j).val

def nextRawEnd (L m l : ℕ) (u : Fin m → Fin (l / 4 + 1)) (j : Fin m) : ℕ :=
  if h : j.val + 1 < m then
    ((j.val + 1) * L) / m + (u ⟨j.val + 1, h⟩).val
  else
    L + (u ⟨0, j.pos⟩).val

def cellLen (L m l : ℕ) (u : Fin m → Fin (l / 4 + 1)) (j : Fin m) : ℕ :=
  nextRawEnd L m l u j - rawEnd L m l u j

def endPt (L m l : ℕ) (ω : CoordDraw L m l) (j : Fin m) : ZMod L :=
  (rawEnd L m l ω.1 j : ZMod L) + ω.2

def endSet (L m l : ℕ) [NeZero L] (ω : CoordDraw L m l) : Finset (ZMod L) :=
  Finset.univ.image (endPt L m l ω)

def coordCell (L m l : ℕ) [NeZero L] (ω : CoordDraw L m l) (j : Fin m) : Finset (ZMod L) :=
  torIco (endPt L m l ω j) (cellLen L m l ω.1 j)

private lemma base_diff_ge {L m l : ℕ} (hp : CellParams L m l) (a : ℕ) :
    (a * L) / m + (l + l / 4) ≤ ((a + 1) * L) / m := by
  have h4 : 4 * (l / 4) ≤ l := Nat.mul_div_le l 4
  have hmL : m * (l + l / 4) ≤ L := by nlinarith [hp.lower, h4]
  have hq : m * ((a * L) / m) ≤ a * L := Nat.mul_div_le (a * L) m
  refine (Nat.le_div_iff_mul_le hp.m_pos).mpr ?_
  have : ((a * L) / m + (l + l / 4)) * m = m * ((a * L) / m) + m * (l + l / 4) := by ring
  rw [this]
  nlinarith

private lemma base_diff_le {L m l : ℕ} (hp : CellParams L m l) (a : ℕ) :
    ((a + 1) * L) / m ≤ (a * L) / m + (2 * l - l / 4) := by
  have h4 : 4 * (l / 4) ≤ l := Nat.mul_div_le l 4
  have h2 : l / 4 ≤ 2 * l := by omega
  have hLm : L ≤ m * (2 * l - l / 4) := by nlinarith [hp.upper, h4, Nat.sub_add_cancel h2]
  have hdiv : m * ((a * L) / m) + (a * L) % m = a * L := Nat.div_add_mod (a * L) m
  have hmod : (a * L) % m < m := Nat.mod_lt (a * L) hp.m_pos
  have hlt : (a + 1) * L < m * ((a * L) / m + (2 * l - l / 4) + 1) := by
    have : m * ((a * L) / m + (2 * l - l / 4) + 1) =
        m * ((a * L) / m) + m + m * (2 * l - l / 4) := by ring
    rw [this]; nlinarith
  have := Nat.div_lt_of_lt_mul hlt
  omega

private lemma base_step_mul {L m l : ℕ} (hp : CellParams L m l) (a k : ℕ) :
    (a * L) / m + k * (l + l / 4) ≤ ((a + k) * L) / m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := base_diff_ge hp (a + k)
    have heq : a + (k + 1) = a + k + 1 := by omega
    rw [heq]
    have : (k + 1) * (l + l / 4) = k * (l + l / 4) + (l + l / 4) := by ring
    rw [this]; omega

lemma cellLen_bounds {L m l : ℕ} (hp : CellParams L m l)
    (u : Fin m → Fin (l / 4 + 1)) (j : Fin m) :
    l ≤ cellLen L m l u j ∧ cellLen L m l u j ≤ 2 * l := by
  have hge := base_diff_ge hp j.val
  have hle := base_diff_le hp j.val
  have huj : (u j).val ≤ l / 4 := Nat.lt_succ_iff.mp (u j).isLt
  have h4 : 4 * (l / 4) ≤ l := Nat.mul_div_le l 4
  unfold cellLen nextRawEnd rawEnd
  split_ifs with h
  · have hun : (u ⟨j.val + 1, h⟩).val ≤ l / 4 := Nat.lt_succ_iff.mp (u ⟨j.val + 1, h⟩).isLt
    omega
  · have hjm : j.val + 1 = m := by omega
    have hmL : ((j.val + 1) * L) / m = L := by rw [hjm]; exact Nat.mul_div_right L hp.m_pos
    have hun : (u ⟨0, j.pos⟩).val ≤ l / 4 := Nat.lt_succ_iff.mp (u ⟨0, j.pos⟩).isLt
    omega

lemma rawEnd_step_bounds {L m l : ℕ} (hp : CellParams L m l)
    (u : Fin m → Fin (l / 4 + 1)) {j₁ j₂ : Fin m} (hlt : j₁.val < j₂.val) :
    rawEnd L m l u j₁ + l ≤ rawEnd L m l u j₂ ∧
      rawEnd L m l u j₂ + l ≤ rawEnd L m l u j₁ + L := by
  have hu₁ : (u j₁).val ≤ l / 4 := Nat.lt_succ_iff.mp (u j₁).isLt
  have hu₂ : (u j₂).val ≤ l / 4 := Nat.lt_succ_iff.mp (u j₂).isLt
  have hk₁ : 1 ≤ j₂.val - j₁.val := by omega
  have hs₁ := base_step_mul hp j₁.val (j₂.val - j₁.val)
  have he₁ : j₁.val + (j₂.val - j₁.val) = j₂.val := by omega
  rw [he₁] at hs₁
  have hl1 : 1 * (l + l / 4) ≤ (j₂.val - j₁.val) * (l + l / 4) := Nat.mul_le_mul_right _ hk₁
  have hk₂ : 1 ≤ j₁.val + m - j₂.val := by omega
  have hs₂ := base_step_mul hp j₂.val (j₁.val + m - j₂.val)
  have he₂ : j₂.val + (j₁.val + m - j₂.val) = j₁.val + m := by omega
  rw [he₂] at hs₂
  have hdiv_add : ((j₁.val + m) * L) / m = (j₁.val * L) / m + L := by
    have : (j₁.val + m) * L = j₁.val * L + L * m := by ring
    rw [this, Nat.add_mul_div_right _ _ hp.m_pos]
  rw [hdiv_add] at hs₂
  have hl2 : 1 * (l + l / 4) ≤ (j₁.val + m - j₂.val) * (l + l / 4) := Nat.mul_le_mul_right _ hk₂
  unfold rawEnd
  omega

lemma endPt_diff_val {L m l : ℕ} [NeZero L] (hp : CellParams L m l)
    (ω : CoordDraw L m l) {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂) :
    (endPt L m l ω j₂ - endPt L m l ω j₁).val =
      if j₁.val < j₂.val then rawEnd L m l ω.1 j₂ - rawEnd L m l ω.1 j₁
      else L + rawEnd L m l ω.1 j₂ - rawEnd L m l ω.1 j₁ := by
  have hl := hp.l_pos
  rcases lt_trichotomy j₁.val j₂.val with hlt | hval | hgt
  · simp only [hlt, ↓reduceIte]
    have hb := rawEnd_step_bounds hp ω.1 hlt
    have heq : endPt L m l ω j₂ - endPt L m l ω j₁ =
        (((rawEnd L m l ω.1 j₂ - rawEnd L m l ω.1 j₁ : ℕ) : ZMod L)) := by
      unfold endPt
      rw [Nat.cast_sub (by omega)]
      abel
    rw [heq, ZMod.val_natCast_of_lt (by omega)]
  · exact (hne (Fin.ext hval)).elim
  · have hnot : ¬j₁.val < j₂.val := by omega
    simp only [hnot, ↓reduceIte]
    have hb := rawEnd_step_bounds hp ω.1 hgt
    have heq : endPt L m l ω j₂ - endPt L m l ω j₁ =
        (((L + rawEnd L m l ω.1 j₂ - rawEnd L m l ω.1 j₁ : ℕ) : ZMod L)) := by
      unfold endPt
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add]
      abel
    rw [heq, ZMod.val_natCast_of_lt (by omega)]

lemma endPt_injective {L m l : ℕ} [NeZero L] (hp : CellParams L m l)
    (ω : CoordDraw L m l) : Function.Injective (endPt L m l ω) := by
  intro j₁ j₂ heq
  by_contra hne
  have hd := endPt_diff_val hp ω hne
  rw [heq, sub_self, ZMod.val_zero] at hd
  have hl := hp.l_pos
  split_ifs at hd with hlt
  · have := rawEnd_step_bounds hp ω.1 hlt; omega
  · have hgt : j₂.val < j₁.val := by
      rcases lt_trichotomy j₁.val j₂.val with h1 | h2 | h3
      · exact (hlt h1).elim
      · exact (hne (Fin.ext h2)).elim
      · exact h3
    have := rawEnd_step_bounds hp ω.1 hgt; omega

lemma endSet_isPlaneSet {L m l : ℕ} [NeZero L] (hp : CellParams L m l)
    (ω : CoordDraw L m l) : IsPlaneSet l (endSet L m l ω) where
  nonempty := ⟨endPt L m l ω ⟨0, hp.m_pos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  le_L := by have := hp.m_pos; have := hp.lower; nlinarith
  min_gap p₁ hp₁ p₂ hp₂ hne := by
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hp₂
    have hjne : j₁ ≠ j₂ := fun he => hne (by rw [he])
    rw [endPt_diff_val hp ω hjne]
    split_ifs with hlt
    · have := rawEnd_step_bounds hp ω.1 hlt; omega
    · have hgt : j₂.val < j₁.val := by
        rcases lt_trichotomy j₁.val j₂.val with h1 | h2 | h3
        · exact (hlt h1).elim
        · exact (hjne (Fin.ext h2)).elim
        · exact h3
      have := rawEnd_step_bounds hp ω.1 hgt; omega

lemma planeStep_endSet {L m l : ℕ} [NeZero L] (hp : CellParams L m l) (h2l : 2 * l ≤ L)
    (ω : CoordDraw L m l) (j : Fin m) :
    planeStep (endSet L m l ω) (endPt L m l ω j) = cellLen L m l ω.1 j := by
  have hm2 : 2 ≤ m := hp.two_le_m h2l
  have hl1 := hp.l_pos
  let jnext : Fin m := if h : j.val + 1 < m then ⟨j.val + 1, h⟩ else ⟨0, j.pos⟩
  have hjne : jnext ≠ j := by
    intro he
    have hv := congrArg Fin.val he
    dsimp [jnext] at hv
    split_ifs at hv with h
    · dsimp at hv; omega
    · dsimp at hv; omega
  have hnext_mem : endPt L m l ω jnext ∈ (endSet L m l ω).erase (endPt L m l ω j) :=
    Finset.mem_erase.mpr ⟨fun he => hjne (endPt_injective hp ω he),
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hne_er : ((endSet L m l ω).erase (endPt L m l ω j)).Nonempty := ⟨_, hnext_mem⟩
  unfold planeStep
  simp only [hne_er, ↓reduceDIte]
  have hr0 : rawEnd L m l ω.1 ⟨0, j.pos⟩ = (ω.1 ⟨0, j.pos⟩).val := by simp [rawEnd]
  have hnext_val : (endPt L m l ω jnext - endPt L m l ω j).val = cellLen L m l ω.1 j := by
    rw [endPt_diff_val hp ω hjne.symm]
    unfold cellLen nextRawEnd
    by_cases hjm : j.val + 1 < m
    · have hjnext_eq : jnext = ⟨j.val + 1, hjm⟩ := by dsimp [jnext]; split_ifs; rfl
      rw [hjnext_eq]
      have hjlt : j.val < (⟨j.val + 1, hjm⟩ : Fin m).val := by dsimp; omega
      simp only [hjlt, hjm, ↓reduceIte, ↓reduceDIte]
      rfl
    · have hjnext_eq : jnext = ⟨0, j.pos⟩ := by dsimp [jnext]; split_ifs; rfl
      rw [hjnext_eq]
      have hjnot : ¬j.val < (⟨0, j.pos⟩ : Fin m).val := by dsimp; omega
      simp only [hjnot, hjm, ↓reduceIte, ↓reduceDIte, hr0]
  apply le_antisymm
  · rw [← hnext_val]
    exact Finset.inf'_le _ hnext_mem
  · rw [Finset.le_inf'_iff]
    intro q hq
    obtain ⟨hne_q, hq_in⟩ := Finset.mem_erase.mp hq
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hq_in
    have hkj : j ≠ k := fun he => hne_q (by rw [he])
    rw [endPt_diff_val hp ω hkj]
    unfold cellLen nextRawEnd
    by_cases hjm : j.val + 1 < m
    · simp only [hjm, ↓reduceDIte]
      by_cases hjlt : j.val < k.val
      · simp only [hjlt, ↓reduceIte]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjlt) with heq_k | hlt_k
        · have hk_eq : k = ⟨j.val + 1, hjm⟩ := Fin.ext heq_k.symm
          rw [hk_eq]; rfl
        · have hb := rawEnd_step_bounds hp ω.1 (j₁ := ⟨j.val + 1, hjm⟩) (j₂ := k)
            (by dsimp; exact hlt_k)
          change rawEnd L m l ω.1 ⟨j.val + 1, hjm⟩ - rawEnd L m l ω.1 j ≤ _
          omega
      · simp only [hjlt, ↓reduceIte]
        have hlt_k : k.val < j.val := by
          rcases lt_trichotomy j.val k.val with h1 | h2 | h3
          · exact (hjlt h1).elim
          · exact (hkj (Fin.ext h2)).elim
          · exact h3
        have hb := rawEnd_step_bounds hp ω.1 (j₁ := k) (j₂ := ⟨j.val + 1, hjm⟩)
          (by dsimp; omega)
        change rawEnd L m l ω.1 ⟨j.val + 1, hjm⟩ - rawEnd L m l ω.1 j ≤ _
        omega
    · simp only [hjm, ↓reduceDIte]
      have hjnot : ¬j.val < k.val := by have := k.isLt; omega
      simp only [hjnot, ↓reduceIte]
      by_cases hk0 : k.val = 0
      · have hk_eq : k = ⟨0, j.pos⟩ := Fin.ext hk0
        rw [hk_eq, hr0]
      · have hb := rawEnd_step_bounds hp ω.1 (j₁ := ⟨0, j.pos⟩) (j₂ := k)
          (by dsimp; omega)
        rw [hr0] at hb
        omega

lemma planeSeg_endSet_eq_coordCell {L m l : ℕ} [NeZero L] (hp : CellParams L m l)
    (h2l : 2 * l ≤ L) (ω : CoordDraw L m l) (j : Fin m) :
    planeSeg (endSet L m l ω) (endPt L m l ω j) = coordCell L m l ω j := by
  rw [planeSeg, coordCell, planeStep_endSet hp h2l]

lemma coordCell_pairwiseDisjoint {L m l : ℕ} [NeZero L] (hp : CellParams L m l)
    (h2l : 2 * l ≤ L) (ω : CoordDraw L m l) :
    (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (coordCell L m l ω) := by
  intro j₁ _ j₂ _ hne
  change Disjoint (coordCell L m l ω j₁) (coordCell L m l ω j₂)
  rw [← planeSeg_endSet_eq_coordCell hp h2l, ← planeSeg_endSet_eq_coordCell hp h2l]
  exact planeSeg_pairwiseDisjoint (endSet L m l ω)
    (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (fun he => hne (endPt_injective hp ω he))

lemma biUnion_coordCell {L m l : ℕ} [NeZero L] (hp : CellParams L m l)
    (h2l : 2 * l ≤ L) (ω : CoordDraw L m l) :
    Finset.univ.biUnion (coordCell L m l ω) = Finset.univ := by
  calc Finset.univ.biUnion (coordCell L m l ω)
      = Finset.univ.biUnion (fun j => planeSeg (endSet L m l ω) (endPt L m l ω j)) := by
        refine Finset.biUnion_congr rfl fun j _ => ?_
        exact (planeSeg_endSet_eq_coordCell hp h2l ω j).symm
    _ = (endSet L m l ω).biUnion (planeSeg (endSet L m l ω)) := by
        unfold endSet; ext x; simp
    _ = Finset.univ := biUnion_planeSeg (endSet_isPlaneSet hp ω).nonempty

/-- Translation of `CoordDraw` by `v : ZMod L`. -/
def shiftCoordDraw {L m l : ℕ} (v : ZMod L) : CoordDraw L m l ≃ CoordDraw L m l where
  toFun ω := (ω.1, ω.2 + v)
  invFun ω := (ω.1, ω.2 - v)
  left_inv ω := by ext <;> simp
  right_inv ω := by ext <;> simp

lemma endPt_shiftCoordDraw {L m l : ℕ} (v : ZMod L) (ω : CoordDraw L m l) (j : Fin m) :
    endPt L m l (shiftCoordDraw v ω) j = endPt L m l ω j + v := by
  simp [endPt, shiftCoordDraw, add_assoc]

lemma coordCell_shiftCoordDraw {L m l : ℕ} [NeZero L] (v : ZMod L) (ω : CoordDraw L m l)
    (j : Fin m) :
    coordCell L m l (shiftCoordDraw v ω) j = (coordCell L m l ω j).image (· + v) := by
  ext x
  simp only [coordCell, endPt, mem_torIco, Finset.mem_image]
  change (x - ((rawEnd L m l ω.1 j : ZMod L) + (ω.2 + v))).val < cellLen L m l ω.1 j ↔
    ∃ y, (y - ((rawEnd L m l ω.1 j : ZMod L) + ω.2)).val < cellLen L m l ω.1 j ∧ y + v = x
  constructor
  · intro hx
    refine ⟨x - v, ?_, by abel⟩
    have : x - v - ((rawEnd L m l ω.1 j : ZMod L) + ω.2) =
        x - ((rawEnd L m l ω.1 j : ZMod L) + (ω.2 + v)) := by abel
    rwa [this]
  · rintro ⟨y, hy, rfl⟩
    have : y + v - ((rawEnd L m l ω.1 j : ZMod L) + (ω.2 + v)) =
        y - ((rawEnd L m l ω.1 j : ZMod L) + ω.2) := by abel
    rwa [← this] at hy

/-- Snap `p : ZMod L` in positive direction to the nearest cell end of `ω`
(minimizing `(e - p).val`). -/
def snapNext (L m l : ℕ) [NeZero L] (hp : CellParams L m l) (ω : CoordDraw L m l)
    (p : ZMod L) : ZMod L :=
  p + (((endSet L m l ω).inf' (endSet_isPlaneSet hp ω).nonempty (fun e => (e - p).val) : ℕ) : ZMod L)

/-- Forward lattice displacement `(snapNext p - p).val ∈ [0, 2 l)`. -/
def snapOffset (L m l : ℕ) [NeZero L] (hp : CellParams L m l) (ω : CoordDraw L m l)
    (p : ZMod L) : ℕ :=
  (endSet L m l ω).inf' (endSet_isPlaneSet hp ω).nonempty (fun e => (e - p).val)

lemma snapNext_eq_add_offset {L m l : ℕ} [NeZero L] (hp : CellParams L m l)
    (ω : CoordDraw L m l) (p : ZMod L) :
    snapNext L m l hp ω p = p + (snapOffset L m l hp ω p : ZMod L) := rfl

lemma snapNext_mem_endSet {L m l : ℕ} [NeZero L] (hp : CellParams L m l)
    (ω : CoordDraw L m l) (p : ZMod L) :
    snapNext L m l hp ω p ∈ endSet L m l ω := by
  obtain ⟨e, he_mem, he_eq⟩ :=
    Finset.exists_mem_eq_inf' (endSet_isPlaneSet hp ω).nonempty (fun e => (e - p).val)
  rw [snapNext_eq_add_offset, snapOffset, he_eq, ZMod.natCast_zmod_val, add_sub_cancel]
  exact he_mem

lemma snapOffset_le_sub {L m l : ℕ} [NeZero L] (hp : CellParams L m l)
    (ω : CoordDraw L m l) (p : ZMod L) {e : ZMod L} (he : e ∈ endSet L m l ω) :
    snapOffset L m l hp ω p ≤ (e - p).val :=
  Finset.inf'_le _ he

lemma snapOffset_lt_two_l {L m l : ℕ} [NeZero L] (hp : CellParams L m l)
    (h2l : 2 * l ≤ L) (ω : CoordDraw L m l) (p : ZMod L) :
    snapOffset L m l hp ω p < 2 * l := by
  have hp_mem : p ∈ Finset.univ.biUnion (coordCell L m l ω) := by
    rw [biUnion_coordCell hp h2l]; exact Finset.mem_univ p
  obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp_mem
  rw [coordCell, mem_torIco] at hpj
  have hlen_le : cellLen L m l ω.1 j ≤ 2 * l := (cellLen_bounds hp ω.1 j).2
  by_cases hpe : p = endPt L m l ω j
  · subst hpe
    have h0 : snapOffset L m l hp ω (endPt L m l ω j) ≤ 0 := by
      simpa using snapOffset_le_sub hp ω (endPt L m l ω j)
        (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have := hp.l_pos
    omega
  · have hstep_lt : cellLen L m l ω.1 j < L := by
      have hm2 := hp.two_le_m h2l
      have hl1 := hp.l_pos
      by_cases h1 : j.val + 1 < m
      · have hb := rawEnd_step_bounds hp ω.1 (j₁ := j) (j₂ := ⟨j.val + 1, h1⟩) (by dsimp; omega)
        unfold cellLen nextRawEnd; simp only [h1, ↓reduceDIte]
        unfold rawEnd at hb ⊢; dsimp at hb; omega
      · have hb := rawEnd_step_bounds hp ω.1 (j₁ := ⟨0, j.pos⟩) (j₂ := j) (by dsimp; omega)
        have hr0 : rawEnd L m l ω.1 ⟨0, j.pos⟩ = (ω.1 ⟨0, j.pos⟩).val := by simp [rawEnd]
        rw [hr0] at hb
        unfold cellLen nextRawEnd; simp only [h1, ↓reduceDIte]
        omega
    have he_next : endPt L m l ω j + (cellLen L m l ω.1 j : ZMod L) ∈ endSet L m l ω := by
      rw [← planeStep_endSet hp h2l ω j]
      exact add_planeStep_mem (by rwa [planeStep_endSet hp h2l ω j])
    have hpos : 0 < (p - endPt L m l ω j).val := ZMod.val_pos.mpr (sub_ne_zero.mpr hpe)
    have hdiff_eq : (endPt L m l ω j + (cellLen L m l ω.1 j : ZMod L)) - p =
        (((cellLen L m l ω.1 j - (p - endPt L m l ω j).val : ℕ) : ZMod L)) := by
      rw [Nat.cast_sub hpj.le, ZMod.natCast_zmod_val]
      abel
    have hdiff_val : ((endPt L m l ω j + (cellLen L m l ω.1 j : ZMod L)) - p).val =
        cellLen L m l ω.1 j - (p - endPt L m l ω j).val := by
      rw [hdiff_eq, ZMod.val_natCast_of_lt (by omega)]
    have hle := snapOffset_le_sub hp ω p he_next
    omega

lemma snapNext_sub_val {L m l : ℕ} [NeZero L] (hp : CellParams L m l)
    (h2l : 2 * l ≤ L) (ω : CoordDraw L m l) (p : ZMod L) :
    (snapNext L m l hp ω p - p).val = snapOffset L m l hp ω p := by
  rw [snapNext_eq_add_offset, add_sub_cancel_left,
    ZMod.val_natCast_of_lt ((snapOffset_lt_two_l hp h2l ω p).trans_le h2l)]

/-- Snapping preserves `IsPlaneSet`, reducing the minimum gap by at most `2 * l - 1`. -/
lemma IsPlaneSet.snap {L m l h : ℕ} [NeZero L] (hp : CellParams L m l)
    (h2l_h : 2 * l ≤ h) (ω : CoordDraw L m l) {P : Finset (ZMod L)}
    (hP : IsPlaneSet h P) :
    IsPlaneSet (h - (2 * l - 1)) (P.image (snapNext L m l hp ω)) where
  nonempty := hP.nonempty.image _
  le_L := (Nat.sub_le _ _).trans hP.le_L
  min_gap q₁ hq₁ q₂ hq₂ hne' := by
    have h2l : 2 * l ≤ L := h2l_h.trans hP.le_L
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hq₁
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hq₂
    have hne : p₁ ≠ p₂ := fun he => hne' (by rw [he])
    have hg₁₂ : h ≤ (p₂ - p₁).val := hP.min_gap p₁ hp₁ p₂ hp₂ hne
    have hg₂₁ : h ≤ (p₁ - p₂).val := hP.min_gap p₂ hp₂ p₁ hp₁ hne.symm
    let _ : NeZero (p₂ - p₁) := ⟨sub_ne_zero.mpr hne.symm⟩
    have hneg : (p₁ - p₂).val = L - (p₂ - p₁).val := by
      have : p₁ - p₂ = -(p₂ - p₁) := by abel
      rw [this, ZMod.val_neg_of_ne_zero]
    have hδ₁ : snapOffset L m l hp ω p₁ < 2 * l := snapOffset_lt_two_l hp h2l ω p₁
    have hδ₂ : snapOffset L m l hp ω p₂ < 2 * l := snapOffset_lt_two_l hp h2l ω p₂
    have hl1 := hp.l_pos
    have hval_lt : (p₂ - p₁).val + snapOffset L m l hp ω p₂ - snapOffset L m l hp ω p₁ < L := by
      omega
    have heq : snapNext L m l hp ω p₂ - snapNext L m l hp ω p₁ =
        ((((p₂ - p₁).val + snapOffset L m l hp ω p₂ - snapOffset L m l hp ω p₁ : ℕ) : ZMod L)) := by
      rw [snapNext_eq_add_offset, snapNext_eq_add_offset,
        Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val]
      abel
    rw [heq, ZMod.val_natCast_of_lt hval_lt]
    omega

/-- Snapping a segment `planeSeg P p` (`2 * l ≤ h`) yields the exact union of
`coordCell L m l ω j` over cell ends `endPt L m l ω j ∈ planeSeg P p`. -/
lemma planeSeg_snap_eq_biUnion_coordCell {L m l h : ℕ} [NeZero L]
    (hp : CellParams L m l) (h2l_h : 2 * l ≤ h) (ω : CoordDraw L m l)
    {P : Finset (ZMod L)} (hP : IsPlaneSet h P) {p : ZMod L} (hpP : p ∈ P) :
    planeSeg (P.image (snapNext L m l hp ω)) (snapNext L m l hp ω p) =
      (Finset.univ.filter fun j : Fin m => endPt L m l ω j ∈ planeSeg P p).biUnion
        (coordCell L m l ω) := by
  have h2l : 2 * l ≤ L := h2l_h.trans hP.le_L
  have hl1 := hp.l_pos
  let p' := snapNext L m l hp ω p
  let P' := P.image (snapNext L m l hp ω)
  by_cases hgL : planeStep P p = L
  · have hseg_univ : planeSeg P p = Finset.univ := by
      rw [planeSeg, hgL, torIco_univ p le_rfl]
    have hP_single : P = {p} := by
      ext r
      simp only [Finset.mem_singleton]
      constructor
      · intro hr
        by_contra hne
        have := (planeStep_le_sub hr hne).trans_lt (ZMod.val_lt _)
        omega
      · rintro rfl; exact hpP
    have hP'_single : P' = {p'} := by dsimp [P', p']; rw [hP_single]; simp
    have hstep'_L : planeStep P' p' = L := by
      unfold planeStep; rw [hP'_single]; simp
    rw [hseg_univ, planeSeg, hstep'_L, torIco_univ p' le_rfl]
    have hfilt : (Finset.univ.filter fun j : Fin m =>
        endPt L m l ω j ∈ (Finset.univ : Finset (ZMod L))) = Finset.univ :=
      Finset.filter_true_of_mem fun _ _ => Finset.mem_univ _
    rw [hfilt, biUnion_coordCell hp h2l]
  · have hg_lt : planeStep P p < L :=
      lt_of_le_of_ne (planeStep_le_L P p) hgL
    let g := planeStep P p
    have hg_ge : h ≤ g := hP.le_planeStep hpP
    let q := p + (g : ZMod L)
    have hqP : q ∈ P := add_planeStep_mem hg_lt
    have hqp_val : (q - p).val = g := by
      dsimp [q]; rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hg_lt]
    have hqp_ne : q ≠ p := fun he => by
      rw [he, sub_self, ZMod.val_zero] at hqp_val; omega
    have hrem : h ≤ L - g := by
      have h1 : h ≤ (p - q).val := hP.min_gap q hqP p hpP hqp_ne
      let _ : NeZero (q - p) := ⟨sub_ne_zero.mpr hqp_ne⟩
      have h2 : (p - q).val = L - (q - p).val := by
        have : p - q = -(q - p) := by abel
        rw [this, ZMod.val_neg_of_ne_zero]
      omega
    let q' := snapNext L m l hp ω q
    let δp := snapOffset L m l hp ω p
    let δq := snapOffset L m l hp ω q
    have hδp : δp < 2 * l := snapOffset_lt_two_l hp h2l ω p
    have hδq : δq < 2 * l := snapOffset_lt_two_l hp h2l ω q
    -- Exact step length of `P'` at `p'` is `g + δq - δp`.
    have hstep' : planeStep P' p' = g + δq - δp := by
      have hq'p'_val : (q' - p').val = g + δq - δp := by
        have heq : q' - p' = ((((g + δq - δp : ℕ) : ZMod L))) := by
          dsimp [q', p', q]
          rw [snapNext_eq_add_offset, snapNext_eq_add_offset,
            Nat.cast_sub (by omega), Nat.cast_add]
          abel
        rw [heq, ZMod.val_natCast_of_lt (by omega)]
      have hq'p'_ne : q' ≠ p' := fun he => by
        rw [he, sub_self, ZMod.val_zero] at hq'p'_val; omega
      have hq'_er : q' ∈ P'.erase p' :=
        Finset.mem_erase.mpr ⟨hq'p'_ne, Finset.mem_image_of_mem _ hqP⟩
      have hne_er : (P'.erase p').Nonempty := ⟨q', hq'_er⟩
      unfold planeStep
      simp only [hne_er, ↓reduceDIte]
      apply le_antisymm
      · rw [← hq'p'_val]; exact Finset.inf'_le _ hq'_er
      · rw [Finset.le_inf'_iff]
        intro r' hr'
        obtain ⟨hr'_ne, hr'_in⟩ := Finset.mem_erase.mp hr'
        obtain ⟨r, hrP, rfl⟩ := Finset.mem_image.mp hr'_in
        have hrp_ne : r ≠ p := fun he => hr'_ne (by subst he; rfl)
        by_cases hrq : r = q
        · subst hrq; exact hq'p'_val.ge
        · have hrp_ge : g ≤ (r - p).val := planeStep_le_sub hrP hrp_ne
          have hrq_ge : h ≤ (r - q).val := hP.min_gap q hqP r hrP (Ne.symm hrq)
          have hpr_ge : h ≤ (p - r).val := hP.min_gap r hrP p hpP hrp_ne
          let _ : NeZero (r - p) := ⟨sub_ne_zero.mpr hrp_ne⟩
          have hneg_rp : (p - r).val = L - (r - p).val := by
            have : p - r = -(r - p) := by abel
            rw [this, ZMod.val_neg_of_ne_zero]
          have hrp_hi : (r - p).val ≤ L - h := by omega
          have hrq_eq : r - q = ((((r - p).val - g : ℕ) : ZMod L)) := by
            dsimp [q]; rw [Nat.cast_sub hrp_ge, ZMod.natCast_zmod_val]; abel
          have hrq_val : (r - q).val = (r - p).val - g := by
            rw [hrq_eq, ZMod.val_natCast_of_lt (by omega)]
          let δr := snapOffset L m l hp ω r
          have hδr : δr < 2 * l := snapOffset_lt_two_l hp h2l ω r
          have hr'p'_eq : snapNext L m l hp ω r - p' =
              (((((r - p).val + δr - δp : ℕ) : ZMod L))) := by
            dsimp [p', δr, δp]
            rw [snapNext_eq_add_offset, snapNext_eq_add_offset,
              Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val]
            abel
          rw [hr'p'_eq, ZMod.val_natCast_of_lt (by omega)]
          omega
    -- Check cell-by-cell inclusion against the partition `coordCell L m l ω`.
    ext x
    have hx_cov : x ∈ Finset.univ.biUnion (coordCell L m l ω) := by
      rw [biUnion_coordCell hp h2l]; exact Finset.mem_univ x
    obtain ⟨j₀, _, hxj₀⟩ := Finset.mem_biUnion.mp hx_cov
    have huniq : ∀ j : Fin m, x ∈ coordCell L m l ω j → j = j₀ := by
      intro j hxj
      by_contra hne
      exact Finset.disjoint_left.mp
        (coordCell_pairwiseDisjoint hp h2l ω (Finset.mem_univ j) (Finset.mem_univ j₀) hne)
        hxj hxj₀
    rw [planeSeg, hstep', mem_torIco]
    let e₀ := endPt L m l ω j₀
    let len₀ := cellLen L m l ω.1 j₀
    have hlen₀ : len₀ ≤ 2 * l := (cellLen_bounds hp ω.1 j₀).2
    have hxe₀ : (x - e₀).val < len₀ := by rwa [coordCell, mem_torIco] at hxj₀
    have he₀_mem : e₀ ∈ endSet L m l ω := Finset.mem_image_of_mem _ (Finset.mem_univ j₀)
    have hδp_le : δp ≤ (e₀ - p).val := snapOffset_le_sub hp ω p he₀_mem
    have hδq_le : δq ≤ (e₀ - q).val := snapOffset_le_sub hp ω q he₀_mem
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx_in
      refine ⟨j₀, ?_, hxj₀⟩
      rw [planeSeg, mem_torIco]
      change (e₀ - p).val < g
      by_contra! hge_g
      -- If `(e₀ - p).val ≥ g`, then `(e₀ - p).val ≥ g + δq` (since `(e₀ - q).val ≥ δq`).
      have he₀_ge_gdq : g + δq ≤ (e₀ - p).val := by
        have hltL' : (e₀ - p).val - g < L := by have := ZMod.val_lt (e₀ - p); omega
        have heq_eq : e₀ - q = ((((e₀ - p).val - g : ℕ) : ZMod L)) := by
          dsimp [q]; rw [Nat.cast_sub hge_g, ZMod.natCast_zmod_val]; abel
        have hval_eq : (e₀ - q).val = (e₀ - p).val - g := by
          rw [heq_eq, ZMod.val_natCast_of_lt hltL']
        omega
      by_cases hwrap : (e₀ - p).val + (x - e₀).val < L
      · have hxp_eq : x - p = ((((e₀ - p).val + (x - e₀).val : ℕ) : ZMod L)) := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; abel
        have hxp_val : (x - p).val = (e₀ - p).val + (x - e₀).val := by
          rw [hxp_eq, ZMod.val_natCast_of_lt hwrap]
        have hxp'_eq : x - p' = ((((x - p).val - δp : ℕ) : ZMod L)) := by
          dsimp [p']; rw [snapNext_eq_add_offset, Nat.cast_sub (by omega), ZMod.natCast_zmod_val]
          abel
        rw [hxp'_eq, ZMod.val_natCast_of_lt (by omega)] at hx_in
        omega
      · -- `p` lies inside `(e₀, e₀ + len₀)`: since `p' ∈ endSet L m l ω` and `p' ≠ e₀`,
        -- `len₀ ≤ (p' - e₀).val = L - (e₀ - p).val + δp`.
        have he₀p_lt : (e₀ - p).val < L := ZMod.val_lt _
        have hg_lt' : g < L := hg_lt
        have hgdq_lt : g + δq < L := by omega
        have hp'_mem : p' ∈ endSet L m l ω := snapNext_mem_endSet hp ω p
        have hp'e₀_ne : p' ≠ e₀ := by
          intro he
          have hv : (p' - p).val = δp := snapNext_sub_val hp h2l ω p
          rw [he] at hv
          omega
        have hstep_p' : len₀ ≤ (p' - e₀).val := by
          dsimp [len₀, e₀]
          rw [← planeStep_endSet hp h2l ω j₀]
          exact planeStep_le_sub hp'_mem hp'e₀_ne
        have hp'e₀_ltL : L - (e₀ - p).val + δp < L := by omega
        have hp'e₀_eq : p' - e₀ = ((((L - (e₀ - p).val + δp : ℕ) : ZMod L))) := by
          dsimp [p']
          rw [snapNext_eq_add_offset]
          have hnat : L - (e₀ - p).val + δp + (e₀ - p).val = L + δp := by omega
          apply add_right_cancel (b := ((e₀ - p).val : ZMod L))
          rw [← Nat.cast_add, hnat, Nat.cast_add, ZMod.natCast_self, ZMod.natCast_zmod_val]
          abel
        rw [hp'e₀_eq, ZMod.val_natCast_of_lt hp'e₀_ltL] at hstep_p'
        have hxp_lt : (e₀ - p).val + (x - e₀).val - L < δp := by omega
        have hxp'_ltL : L + ((e₀ - p).val + (x - e₀).val - L) - δp < L := by omega
        have hxp'_not : ¬(L + ((e₀ - p).val + (x - e₀).val - L) - δp < g + δq - δp) := by
          have : g + δq ≤ L := hgdq_lt.le
          omega
        have hxp'_eq : x - p' =
            ((((L + ((e₀ - p).val + (x - e₀).val - L) - δp : ℕ) : ZMod L))) := by
          dsimp [p']
          rw [snapNext_eq_add_offset]
          have hnat : L + ((e₀ - p).val + (x - e₀).val - L) - δp + δp =
              (e₀ - p).val + (x - e₀).val := by omega
          apply add_right_cancel (b := (δp : ZMod L))
          rw [← Nat.cast_add, hnat, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          abel
        rw [hxp'_eq, ZMod.val_natCast_of_lt hxp'_ltL] at hx_in
        exact hxp'_not hx_in
    · rintro ⟨j, hj_seg, hxj⟩
      have hjj₀ : j = j₀ := huniq j hxj
      subst j
      rw [planeSeg, mem_torIco] at hj_seg
      change (e₀ - p).val < g at hj_seg
      have hg_lt' : g < L := hg_lt
      have hgdq_lt : g + δq < L := by omega
      -- Since `q' ∈ endSet L m l ω`, either `q' = e₀` or `len₀ ≤ (q' - e₀).val`.
      have hhi_bound : (e₀ - p).val + len₀ ≤ g + δq := by
        by_cases hle_g : (e₀ - p).val + len₀ ≤ g
        · omega
        · have hqe₀_eq : q - e₀ = ((((g - (e₀ - p).val : ℕ) : ZMod L))) := by
            dsimp [q]
            rw [Nat.cast_sub hj_seg.le, ZMod.natCast_zmod_val]
            abel
          have hqe₀_val : (q - e₀).val = g - (e₀ - p).val := by
            rw [hqe₀_eq, ZMod.val_natCast_of_lt (by omega)]
          have hq'_mem : q' ∈ endSet L m l ω := snapNext_mem_endSet hp ω q
          by_cases hq'e₀ : q' = e₀
          · have hzero : (q' - e₀).val = 0 := by rw [hq'e₀, sub_self, ZMod.val_zero]
            by_cases hsumL : (q - e₀).val + δq < L
            · have hq'e₀_eq : q' - e₀ = (((((q - e₀).val + δq : ℕ) : ZMod L))) := by
                dsimp [q']; rw [snapNext_eq_add_offset, Nat.cast_add, ZMod.natCast_zmod_val]; abel
              rw [hq'e₀_eq, ZMod.val_natCast_of_lt hsumL] at hzero
              omega
            · have hlen₀_le : len₀ ≤ L := hlen₀.trans h2l
              omega
          · have hstep_le : len₀ ≤ (q' - e₀).val := by
              dsimp [len₀, e₀]
              rw [← planeStep_endSet hp h2l ω j₀]
              exact planeStep_le_sub hq'_mem hq'e₀
            by_cases hsumL : (q - e₀).val + δq < L
            · have hq'e₀_eq : q' - e₀ = (((((q - e₀).val + δq : ℕ) : ZMod L))) := by
                dsimp [q']; rw [snapNext_eq_add_offset, Nat.cast_add, ZMod.natCast_zmod_val]; abel
              rw [hq'e₀_eq, ZMod.val_natCast_of_lt hsumL] at hstep_le
              omega
            · have hlen₀_le : len₀ ≤ L := hlen₀.trans h2l
              omega
      have hxp'_lt_bound : (e₀ - p).val + (x - e₀).val - δp < g + δq - δp := by omega
      have hxp'_ltL : (e₀ - p).val + (x - e₀).val - δp < L := by omega
      have hxp'_eq : x - p' = (((((e₀ - p).val + (x - e₀).val - δp : ℕ) : ZMod L))) := by
        dsimp [p']
        rw [snapNext_eq_add_offset, Nat.cast_sub (by omega), Nat.cast_add,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        abel
      rw [hxp'_eq, ZMod.val_natCast_of_lt hxp'_ltL]
      exact hxp'_lt_bound

/-- Probability bound for hitting a given point `y : ZMod L` with `endSet L m l ω`:
at most `m * (l / 4 + 1)` out of `Fintype.card (CoordDraw L m l)` samples hit `y`,
hence probability `≤ m / L ≤ 8 / (11 * l)`. -/
lemma card_filter_mem_endSet_le {L m l : ℕ} [NeZero L] (y : ZMod L) :
    ((Finset.univ : Finset (CoordDraw L m l)).filter
      (fun ω => y ∈ endSet L m l ω)).card * L ≤
      m * Fintype.card (CoordDraw L m l) := by
  let U := Fin m → Fin (l / 4 + 1)
  have hcard : Fintype.card (CoordDraw L m l) = Fintype.card U * L := by
    rw [Fintype.card_prod, ZMod.card]
  have hfib : ((Finset.univ : Finset (CoordDraw L m l)).filter
      (fun ω => y ∈ endSet L m l ω)).card =
      ∑ u : U, ((Finset.univ : Finset (ZMod L)).filter
        (fun t => y ∈ endSet L m l (u, t))).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun ω _ => ⟨ω.1, ω.2⟩)
      (fun ω hω => ?_) (fun a _ b _ h => Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.mk.inj h).2))
      (fun z hz => ⟨(z.1, z.2), ?_, rfl⟩)
    · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hω ⊢
      exact hω
    · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hz ⊢
      exact hz
  have hper_u (u : U) :
      ((Finset.univ : Finset (ZMod L)).filter (fun t => y ∈ endSet L m l (u, t))).card ≤ m := by
    have hsub : (Finset.univ : Finset (ZMod L)).filter (fun t => y ∈ endSet L m l (u, t)) ⊆
        (Finset.univ : Finset (Fin m)).image (fun j => y - (rawEnd L m l u j : ZMod L)) := by
      intro t ht
      have hy := (Finset.mem_filter.mp ht).2
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by simp [endPt] at hj; rw [← hj]; abel⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  rw [hfib, hcard]
  calc (∑ u : U, ((Finset.univ : Finset (ZMod L)).filter
          (fun t => y ∈ endSet L m l (u, t))).card) * L
      ≤ (∑ _u : U, m) * L := Nat.mul_le_mul_right L (Finset.sum_le_sum fun u _ => hper_u u)
    _ = (Fintype.card U * m) * L := by simp
    _ = m * (Fintype.card U * L) := by ring

lemma prob_mem_endSet_le {L m l : ℕ} [NeZero L] (hp : CellParams L m l) (y : ZMod L) :
    (((Finset.univ : Finset (CoordDraw L m l)).filter
      (fun ω => y ∈ endSet L m l ω)).card : ℝ) /
        (Fintype.card (CoordDraw L m l) : ℝ) ≤ 8 / (11 * (l : ℝ)) := by
  have hC : (0 : ℝ) < (Fintype.card (CoordDraw L m l) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hl : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hp.l_pos
  have hcnt : (((Finset.univ : Finset (CoordDraw L m l)).filter
      (fun ω => y ∈ endSet L m l ω)).card : ℝ) * L ≤
      (m : ℝ) * (Fintype.card (CoordDraw L m l) : ℝ) := by
    exact_mod_cast card_filter_mem_endSet_le (L := L) (m := m) (l := l) y
  have hmL : 11 * (m : ℝ) * (l : ℝ) ≤ 8 * (L : ℝ) := by exact_mod_cast hp.lower
  rw [div_le_div_iff₀ hC (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left hcnt (by positivity : (0 : ℝ) ≤ 11 * (l : ℝ))
  have h2 := mul_le_mul_of_nonneg_right hmL hC.le
  nlinarith

/-! ## Section 4: Independent bounded-density shift laws and Section 4.4 quartic shift law -/

/-- Independent coordinate shift weights on `Fin D → Fin q` bounded by `M / q`. -/
structure ShiftWeights (D q : ℕ) (M : ℝ) (w : Fin D → Fin q → ℝ) : Prop where
  nonneg : ∀ i k, 0 ≤ w i k
  sum_one : ∀ i, ∑ k : Fin q, w i k = 1
  le_bound : ∀ i k, w i k ≤ M / (q : ℝ)

/-- Product shift law on `Fin D → Fin q` from independent coordinate weights. -/
def shiftProdLaw {D q : ℕ} {M : ℝ} {w : Fin D → Fin q → ℝ}
    (hw : ShiftWeights D q M w) : Law (Fin D → Fin q) where
  weight τ := ∏ i : Fin D, w i (τ i)
  nonnegative τ := Finset.prod_nonneg fun i _ => hw.nonneg i (τ i)
  total := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => hw.sum_one i

/-- Marginal expectation of a function depending only on coordinate `i₀` under `shiftProdLaw`. -/
lemma shiftProdLaw_mean_coord {D q : ℕ} {M : ℝ} {w : Fin D → Fin q → ℝ}
    (hw : ShiftWeights D q M w) (i₀ : Fin D) (f : Fin q → ℝ) :
    (shiftProdLaw hw).mean (fun τ => f (τ i₀)) = ∑ k : Fin q, w i₀ k * f k := by
  unfold Law.mean shiftProdLaw
  dsimp only
  let g : Fin D → Fin q → ℝ := fun i k => if i = i₀ then w i k * f k else w i k
  have hterm : ∀ τ : Fin D → Fin q,
      (∏ i : Fin D, w i (τ i)) * f (τ i₀) = ∏ i : Fin D, g i (τ i) := by
    intro τ
    rw [← Finset.mul_prod_erase Finset.univ (fun i => w i (τ i)) (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ (fun i => g i (τ i)) (Finset.mem_univ i₀)]
    have her : ∏ i ∈ Finset.univ.erase i₀, g i (τ i) =
        ∏ i ∈ Finset.univ.erase i₀, w i (τ i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [g, (Finset.mem_erase.mp hi).1]
    simp only [g, ↓reduceIte, her]
    ring
  simp_rw [hterm, ← Fintype.prod_sum]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => ∑ k : Fin q, g i k) (Finset.mem_univ i₀)]
  have her : ∏ i ∈ Finset.univ.erase i₀, (∑ k : Fin q, g i k) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    simpa [g, (Finset.mem_erase.mp hi).1] using hw.sum_one i
  rw [her, mul_one]
  simp [g]

/-- 1D shift hitting bound: for any `IsPlaneSet h P` with `q ≤ 2 * h` and `8 * l ≤ q`
(`q ≤ L`), at most `6 * l` shifts `k : Fin q` bring a point of `P` within `< 2 * l` of `y`,
so the `w i₀`-probability is at most `6 * M * l / q`. -/
lemma shift_near_plane_prob_le {L q l h : ℕ} [NeZero L]
    (hq : 0 < q) (hqL : q ≤ L) (hl : 1 ≤ l) (hqh : q ≤ 2 * h) (hlq : 8 * l ≤ q)
    {P : Finset (ZMod L)} (hP : IsPlaneSet h P)
    {M : ℝ} {w₀ : Fin q → ℝ} (hnn : ∀ k, 0 ≤ w₀ k) (hbd : ∀ k, w₀ k ≤ M / (q : ℝ))
    (y : ZMod L) :
    (∑ k : Fin q, w₀ k *
      (if ∃ p ∈ P, (y - (p + (k.val : ZMod L))).val < 2 * l then (1 : ℝ) else 0)) ≤
      6 * M * (l : ℝ) / (q : ℝ) := by
  let W := q + 2 * l
  have hW_pos : 1 ≤ W := by dsimp [W]; omega
  let c : ZMod L := y - (((W - 1 : ℕ) : ZMod L))
  let S : Finset (ZMod L) := P ∩ torIco c W
  have hh_pos : 0 < h := by omega
  have hS_card : S.card ≤ 3 := hP.card_inter_torIco_le hh_pos c (by dsimp [W]; omega)
  let Bad : Finset (Fin q) := Finset.univ.filter fun k : Fin q =>
    ∃ p ∈ P, (y - (p + (k.val : ZMod L))).val < 2 * l
  -- Every `k ∈ Bad` corresponds to some `(p, r) ∈ S ×ˢ Finset.range (2 * l)` via `(k.val : ZMod L) = y - p - r`.
  have hBad_card : Bad.card ≤ 6 * l := by
    let pairs := S ×ˢ Finset.range (2 * l)
    have hpairs_card : pairs.card ≤ 6 * l := by
      rw [Finset.card_product, Finset.card_range]
      calc S.card * (2 * l) ≤ 3 * (2 * l) := Nat.mul_le_mul_right _ hS_card
        _ = 6 * l := by ring
    -- Map `(p, r) ∈ pairs` to `Fin q` if `(y - p - r).val < q`, or inject `Bad` into `pairs`!
    have hex : ∀ k : ↥Bad, ∃ pr ∈ pairs, (k.1.val : ZMod L) = y - pr.1 - (pr.2 : ZMod L) := by
      intro k
      obtain ⟨_, p, hpP, hlt⟩ := Finset.mem_filter.mp k.2
      let r := (y - (p + (k.1.val : ZMod L))).val
      have hr_lt : r < 2 * l := hlt
      have hkr_lt : k.1.val + r < W := by dsimp [W]; omega
      have hr_cast : (r : ZMod L) = y - (p + (k.1.val : ZMod L)) := by
        dsimp [r]; exact ZMod.natCast_zmod_val _
      have hpc_eq : p - c = ((((W - 1 - (k.1.val + r) : ℕ) : ZMod L))) := by
        have hc_def : c = y - (((W - 1 : ℕ) : ZMod L)) := rfl
        have hnat : W - 1 - (k.1.val + r) + (k.1.val + r) = W - 1 := by omega
        apply add_right_cancel (b := (((k.1.val + r : ℕ) : ZMod L)))
        rw [← Nat.cast_add, hnat, Nat.cast_add, hr_cast, hc_def]
        abel
      have hpc_val : (p - c).val < W := by
        rw [hpc_eq, ZMod.val_natCast]
        exact (Nat.mod_le _ _).trans_lt (by omega)
      have hpS : p ∈ S := Finset.mem_inter.mpr ⟨hpP, mem_torIco.mpr hpc_val⟩
      refine ⟨(p, r), Finset.mem_product.mpr ⟨hpS, Finset.mem_range.mpr hr_lt⟩, ?_⟩
      dsimp only
      rw [hr_cast]
      abel
    choose f hf_mem hf_eq using hex
    have hmaps : ∀ k ∈ Bad.attach, f k ∈ pairs := fun k _ => hf_mem k
    have hinj : Set.InjOn f ↑Bad.attach := by
      intro k₁ _ k₂ _ hfeq
      have hc_eq : (k₁.1.val : ZMod L) = (k₂.1.val : ZMod L) := by
        rw [hf_eq k₁, hfeq, ← hf_eq k₂]
      have hv_eq := congrArg ZMod.val hc_eq
      rw [ZMod.val_natCast_of_lt (k₁.1.isLt.trans_le hqL),
        ZMod.val_natCast_of_lt (k₂.1.isLt.trans_le hqL)] at hv_eq
      exact Subtype.ext (Fin.ext hv_eq)
    calc Bad.card = Bad.attach.card := Finset.card_attach.symm
      _ ≤ pairs.card := Finset.card_le_card_of_injOn f hmaps hinj
      _ ≤ 6 * l := hpairs_card
  have hM_nn : 0 ≤ M / (q : ℝ) := (hnn ⟨0, hq⟩).trans (hbd ⟨0, hq⟩)
  calc ∑ k : Fin q, w₀ k *
        (if ∃ p ∈ P, (y - (p + (k.val : ZMod L))).val < 2 * l then (1 : ℝ) else 0)
      = ∑ k ∈ Bad, w₀ k := by
        simp_rw [mul_boole]
        rw [← Finset.sum_filter]
    _ ≤ ∑ _k ∈ Bad, (M / (q : ℝ)) := Finset.sum_le_sum fun k _ => hbd k
    _ = (Bad.card : ℝ) * (M / (q : ℝ)) := by simp
    _ ≤ ((6 * l : ℕ) : ℝ) * (M / (q : ℝ)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hBad_card) hM_nn
    _ = 6 * M * (l : ℝ) / (q : ℝ) := by push_cast; ring

/-- Uniform shift weights `w i k = 1 / q` (`M = 1`). -/
def uniformShiftWeights (D q : ℕ) : Fin D → Fin q → ℝ :=
  fun _ _ => 1 / (q : ℝ)

lemma uniformShiftWeights_valid (D : ℕ) {q : ℕ} (hq : 0 < q) :
    ShiftWeights D q 1 (uniformShiftWeights D q) where
  nonneg _ _ := by unfold uniformShiftWeights; positivity
  sum_one _ := by
    unfold uniformShiftWeights
    have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hq']
  le_bound _ _ := le_rfl

/-! ### Exact Section 4.4 quartic shift weights proportional to `t^2 (1 - t)^2` -/

/-- Unnormalized quartic weight `k^2 (q - k)^2` for `k ∈ Fin q` (`= q^4 t^2 (1 - t)^2` at `t = k / q`). -/
def quarticTerm (q : ℕ) (k : ℕ) : ℝ :=
  (k : ℝ) ^ 2 * ((q : ℝ) - (k : ℝ)) ^ 2

private lemma sum_range_sq (n : ℕ) :
    6 * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast; ring

private lemma sum_range_cube (n : ℕ) :
    4 * ∑ k ∈ Finset.range n, (k : ℝ) ^ 3 = (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast; ring

private lemma sum_range_fourth (n : ℕ) :
    30 * ∑ k ∈ Finset.range n, (k : ℝ) ^ 4 =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) * (3 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast; ring

/-- Exact closed form `30 * ∑_{k=0}^{q-1} k^2 (q - k)^2 = q (q^4 - 1)`. -/
lemma thirty_mul_sum_quarticTerm (q : ℕ) :
    30 * ∑ k : Fin q, quarticTerm q k.val = (q : ℝ) * ((q : ℝ) ^ 4 - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => quarticTerm q k)]
  have hexp : ∀ k : ℕ, quarticTerm q k =
      (q : ℝ) ^ 2 * (k : ℝ) ^ 2 - 2 * (q : ℝ) * (k : ℝ) ^ 3 + (k : ℝ) ^ 4 := by
    intro k; unfold quarticTerm; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h2 := sum_range_sq q
  have h3 := sum_range_cube q
  have h4 := sum_range_fourth q
  linear_combination 5 * (q : ℝ) ^ 2 * h2 - 15 * (q : ℝ) * h3 + h4

/-- Normalized Section 4.4 quartic shift weights `τ_i ~ t^2 (1 - t)^2` on `Fin D → Fin q`. -/
def quarticShiftWeights (D q : ℕ) : Fin D → Fin q → ℝ :=
  fun _ k => quarticTerm q k.val / (∑ m : Fin q, quarticTerm q m.val)

/-- For every `q ≥ 2`, the Section 4.4 quartic shift law `τ_i ~ t^2 (1 - t)^2` satisfies
`ShiftWeights D q 2 (quarticShiftWeights D q)` (sharp density bound `≤ 2 / q`). -/
theorem quarticShiftWeights_valid (D : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    ShiftWeights D q 2 (quarticShiftWeights D q) := by
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq4 : (16 : ℝ) ≤ (q : ℝ) ^ 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ (q : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hq_real 4
  have hsum_eq := thirty_mul_sum_quarticTerm q
  have hsum_pos : 0 < ∑ m : Fin q, quarticTerm q m.val := by
    nlinarith
  refine ⟨fun _ k => ?_, fun _ => ?_, fun _ k => ?_⟩
  · unfold quarticShiftWeights quarticTerm
    exact div_nonneg (by positivity) hsum_pos.le
  · unfold quarticShiftWeights
    rw [← Finset.sum_div, div_self hsum_pos.ne']
  · unfold quarticShiftWeights
    have hnum : quarticTerm q k.val ≤ (q : ℝ) ^ 4 / 16 := by
      unfold quarticTerm
      have prod_le : (k.val : ℝ) * ((q : ℝ) - (k.val : ℝ)) ≤ (q : ℝ) ^ 2 / 4 := by
        nlinarith [sq_nonneg (2 * (k.val : ℝ) - (q : ℝ))]
      have prod_nn : 0 ≤ (k.val : ℝ) * ((q : ℝ) - (k.val : ℝ)) := by
        have hk_le : (k.val : ℝ) ≤ (q : ℝ) := by exact_mod_cast k.isLt.le
        exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
      calc (k.val : ℝ) ^ 2 * ((q : ℝ) - (k.val : ℝ)) ^ 2
          = ((k.val : ℝ) * ((q : ℝ) - (k.val : ℝ))) ^ 2 := by ring
        _ ≤ ((q : ℝ) ^ 2 / 4) ^ 2 := pow_le_pow_left₀ prod_nn prod_le 2
        _ = (q : ℝ) ^ 4 / 16 := by ring
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    rw [div_le_div_iff₀ hsum_pos hq_pos]
    have h1 : quarticTerm q k.val * (q : ℝ) ≤ (q : ℝ) ^ 5 / 16 := by
      have := mul_le_mul_of_nonneg_right hnum hq_pos.le
      linarith [show ((q : ℝ) ^ 4 / 16) * (q : ℝ) = (q : ℝ) ^ 5 / 16 by ring]
    have h2 : (q : ℝ) ^ 5 / 16 ≤ 2 * ∑ m : Fin q, quarticTerm q m.val := by
      have hq5 : 16 * (q : ℝ) ≤ (q : ℝ) ^ 5 := by
        calc 16 * (q : ℝ) ≤ (q : ℝ) ^ 4 * (q : ℝ) := mul_le_mul_of_nonneg_right hq4 hq_pos.le
          _ = (q : ℝ) ^ 5 := by ring
      nlinarith
    exact h1.trans h2

end CellSurface
end WeakExchange
