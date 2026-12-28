-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Defs
public import HubbardSurface.Sec1Constants
public import HubbardSurface.CellMeas
public import HubbardSurface.Sec4Boxes
public import HubbardSurface.Sec6Upper
public import HubbardCoexistence.Phys.Exclusion
public import HubbardCoexistence.Phys.Bridge.Projected
public import HubbardCoexistence.Phys.Bridge.Torus
public import HubbardCoexistence.Phys.Crossover.Singlet
public import HubbardCoexistence.Paper.Statements
import HubbardFerro.Spins.Section43

/-!
# Section 5: Hole Localization (`proposition_5_1_pure`)

Proves the pure-state IMS hole localization (`proposition_5_1_pure`): partition of `(ℤ / Lℤ)^d`
into boxes with sides in `[q, 2q]`, random removal of boundary holes, and independent-box reduction
preserving both the `t-J` energy lower bound and the interior typical-hole and spin observables.
-/

@[expose] public section

noncomputable section

namespace HubbardSurface.Sec5

open Filter Topology MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
open HubbardCoexistence.Phys.Exclusion (ordTerm ordTerm_nonneg ordCost_eq ordCost_expand edgeWt edgeHop siteWt edgeWt_swap)
open HubbardCoexistence.Phys.Crossover (sngl sngl_nonneg sngl_le_nsq holes_swapAt)
open HubbardFerro HubbardSurface HubbardSurface.Sec1 HubbardSurface.Sec4
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder ENNReal

/-! ## Open-box interior observables (definitionally matching `Sec7Typical`) -/

/-- A site `z ∈ Q.sites` lies at distance at least `r` from both ends of every coordinate
interval of `Q` (`D_Q(z) ≥ r`). -/
def boxIsInteriorSite {d : ℕ} (Q : Box d) (r : ℕ) (z : ↥Q.sites) : Prop :=
  ∀ j : Fin d, Q.lo j + (r : ℤ) ≤ z.1 j ∧ z.1 j + (r : ℤ) < Q.lo j + (Q.side j : ℤ)

instance {d : ℕ} (Q : Box d) (r : ℕ) (z : ↥Q.sites) : Decidable (boxIsInteriorSite Q r z) := by
  unfold boxIsInteriorSite; infer_instance

/-- Half-open window `x₀ + (R [-ℓ/2, ℓ/2)^d ∩ ℤ^d)` restricted to `Q.sites`. -/
def boxWindowBox {d : ℕ} (Q : Box d) (R ℓ : ℝ) (x₀ : ↥Q.sites) : Finset ↥Q.sites :=
  Finset.univ.filter fun y : ↥Q.sites =>
    ∀ j : Fin d,
      -(ℓ * R / 2) ≤ ((y.1 j - x₀.1 j : ℤ) : ℝ) ∧
        ((y.1 j - x₀.1 j : ℤ) : ℝ) < ℓ * R / 2

/-- Rescaled point configuration of the other holes in `boxWindowBox Q R ℓ x₀`,
relative to `x₀` and divided by `R`. -/
def boxOtherWindowHoleConfig {d : ℕ} (Q : Box d) (R ℓ : ℝ) (hR : 0 < R)
    (x₀ : ↥Q.sites) (S : Finset (↥Q.sites × Fin 2)) : PointConfig d ℓ :=
  let H := (boxWindowBox Q R ℓ x₀).filter fun y =>
    y ≠ x₀ ∧ (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S
  let e := H.equivFin.symm
  ⟨H.card, Quotient.mk (symSetoid (Cube d ℓ) H.card) fun i =>
    ⟨fun j => (((e i).1.1 j - x₀.1 j : ℤ) : ℝ) / R, fun j => by
      have hy : (e i).1 ∈ boxWindowBox Q R ℓ x₀ := (Finset.mem_filter.mp (e i).2).1
      have hbd := (Finset.mem_filter.mp hy).2 j
      rw [abs_div, abs_of_pos hR, div_le_iff₀ hR, abs_le]
      exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩⟩⟩

/-- Fraction `ν_Q` of holes in an `n`-hole box state `σ` whose distance `D_Q` to `∂Q` is `< ⌈ℓ R⌉₊`. -/
def boxBoundaryHoleFrac {d : ℕ} (Q : Box d) (R ℓ : ℝ) (n : ℕ)
    (σ : Module.End ℂ (Fock (↥Q.sites × Fin 2))) : ℝ :=
  (n : ℝ)⁻¹ * ∑ S : Finset (↥Q.sites × Fin 2),
    basisProb σ S *
      (((emptySites S).filter fun z => ¬boxIsInteriorSite Q ⌈ℓ * R⌉₊ z).card : ℝ)

/-- Interior typical-hole expectation `T_Q(Φ)` of `n⁻¹ ∑_{D(x_i) ≥ ⌈ℓ R⌉₊} Φ_i` in box state `σ`. -/
def boxTypicalHoleAvg {d : ℕ} (Q : Box d) (R ℓ : ℝ) (hR : 0 < R) (n : ℕ)
    (Φ : PointConfig d ℓ → ℝ) (σ : Module.End ℂ (Fock (↥Q.sites × Fin 2))) : ℝ :=
  (n : ℝ)⁻¹ * ∑ S : Finset (↥Q.sites × Fin 2),
    basisProb σ S *
      ∑ x₀ ∈ (emptySites S).filter (fun z => boxIsInteriorSite Q ⌈ℓ * R⌉₊ z),
        Φ (boxOtherWindowHoleConfig Q R ℓ hR x₀ S)

/-- Interior typical-hole normalized squared spin `T_Q` in box state `σ`. -/
def boxTypicalSpinAvg {d : ℕ} (Q : Box d) (R ℓ : ℝ) (n : ℕ)
    (σ : Module.End ℂ (Fock (↥Q.sites × Fin 2))) : ℝ :=
  ∑ X : Finset ↥Q.sites,
    holeSetProb σ X *
      ((n : ℝ)⁻¹ * ∑ x₀ ∈ X.filter (fun z => boxIsInteriorSite Q ⌈ℓ * R⌉₊ z),
        condBoxSpinSq σ X (boxWindowBox Q R ℓ x₀) /
          ((1 / 2 : ℝ) * ((boxWindowBox Q R ℓ x₀).card : ℝ)) ^ 2)

/-! ## Step 1: Torus box partition, wall distance, cutoff, and translation averaging -/

section Partition

/-- Start coordinate of the `a`-th interval in `[0, L)` when partitioning into `L / q` intervals
of lengths in `[q, 2q]`. -/
def intervalLo (q : ℕ) (a : ℕ) : ℕ := a * q

/-- Length of the `a`-th interval in `[0, L)` for `a < L / q`. -/
def intervalSide (L q : ℕ) (a : ℕ) : ℕ :=
  if a + 1 < L / q then q else L - a * q

lemma intervalSide_bounds {L q a : ℕ} (hq : 1 ≤ q) (h2q : 2 * q < L) (ha : a < L / q) :
    q ≤ intervalSide L q a ∧ intervalSide L q a ≤ 2 * q := by
  unfold intervalSide
  split_ifs with hlt
  · exact ⟨le_rfl, by omega⟩
  · have hk : a + 1 = L / q := by omega
    have hmul : (L / q) * q ≤ L := Nat.div_mul_le_self L q
    have hltL : L < (L / q + 1) * q := by
      have hmod := Nat.div_add_mod L q
      have hrem : L % q < q := Nat.mod_lt L (by omega)
      nlinarith
    rw [← hk] at hmul hltL
    have h1 : a * q + q ≤ L := by nlinarith
    have h2 : L < a * q + 2 * q := by nlinarith
    omega

lemma intervalSide_lt_L {L q a : ℕ} (hq : 1 ≤ q) (h2q : 2 * q < L) (ha : a < L / q) :
    intervalSide L q a < L :=
  lt_of_le_of_lt (intervalSide_bounds hq h2q ha).2 h2q

/-- Index of the interval in `Fin (L / q)` containing `u < L`. -/
def intervalOf (L q u : ℕ) : ℕ := min (u / q) (L / q - 1)

lemma intervalOf_lt {L q u : ℕ} (hq : 1 ≤ q) (h2q : 2 * q < L) :
    intervalOf L q u < L / q := by
  have hk : 1 ≤ L / q := Nat.div_pos (by omega) (by omega)
  unfold intervalOf
  omega

lemma mem_intervalOf {L q u : ℕ} (hq : 1 ≤ q) (h2q : 2 * q < L) (hu : u < L) :
    intervalLo q (intervalOf L q u) ≤ u ∧
      u < intervalLo q (intervalOf L q u) + intervalSide L q (intervalOf L q u) := by
  have hk : 2 ≤ L / q := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  unfold intervalOf intervalLo intervalSide
  by_cases h : u / q < L / q - 1
  · have hmin : min (u / q) (L / q - 1) = u / q := min_eq_left (by omega)
    rw [hmin, ite_eq_left (by omega)]
    have h1 := Nat.div_mul_le_self u q
    have h2 : u < (u / q + 1) * q := by
      have := Nat.div_add_mod u q
      have := Nat.mod_lt u (by omega : 0 < q)
      nlinarith
    exact ⟨h1, by nlinarith⟩
  · have hmin : min (u / q) (L / q - 1) = L / q - 1 := min_eq_right (by omega)
    rw [hmin, ite_eq_right (by omega)]
    have hge : L / q - 1 ≤ u / q := by omega
    have hlo : (L / q - 1) * q ≤ u :=
      (Nat.mul_le_mul_right q hge).trans (Nat.div_mul_le_self u q)
    exact ⟨hlo, by omega⟩

lemma intervalOf_unique {L q a u : ℕ} (hq : 1 ≤ q) (h2q : 2 * q < L) (ha : a < L / q)
    (hlo : intervalLo q a ≤ u) (hhi : u < intervalLo q a + intervalSide L q a) :
    intervalOf L q u = a := by
  unfold intervalOf intervalLo intervalSide at *
  by_cases hlt : a + 1 < L / q
  · rw [ite_eq_left hlt] at hhi
    have hdiv : u / q = a := by
      apply Nat.div_eq_of_lt_le
      · exact hlo
      · nlinarith
    rw [hdiv]
    exact min_eq_left (by omega)
  · rw [ite_eq_right hlt] at hhi
    have haeq : a = L / q - 1 := by omega
    have hge : a ≤ u / q := (Nat.le_div_iff_mul_le (by omega)).mpr hlo
    rw [haeq] at hge ⊢
    exact min_eq_right hge

/-- 1D distance of `u < L` to the boundary of its interval in `[0, L)`. -/
def intervalWallDist (L q u : ℕ) : ℕ :=
  let a := intervalOf L q u
  min (u - intervalLo q a) (intervalLo q a + intervalSide L q a - 1 - u)

/-- Shifted box in `ℤ^d` indexed by `b : Fin d → Fin (L / q)`. -/
def shiftedBox {d : ℕ} (L q : ℕ) (hq : 1 ≤ q) (h2q : 2 * q < L)
    (s : Site d L) (b : Fin d → Fin (L / q)) : Box d where
  lo j := ((s j).val : ℤ) + (intervalLo q (b j).1 : ℤ)
  side j := intervalSide L q (b j).1
  side_pos j := le_trans hq (intervalSide_bounds hq h2q (b j).2).1

/-- Box index of a torus site `x` under shift `s`. -/
def siteBox {d L q : ℕ} (hq : 1 ≤ q) (h2q : 2 * q < L)
    (s x : Site d L) : Fin d → Fin (L / q) :=
  fun j => ⟨intervalOf L q (x j - s j).val, intervalOf_lt hq h2q⟩

/-- Canonical lift of `x : Site d L` into `(shiftedBox L q hq h2q s (siteBox hq h2q s x)).sites`. -/
def liftSite {d L q : ℕ} [NeZero L] (hq : 1 ≤ q) (h2q : 2 * q < L)
    (s x : Site d L) : ↥(shiftedBox L q hq h2q s (siteBox hq h2q s x)).sites :=
  ⟨fun j => ((s j).val : ℤ) + ((x j - s j).val : ℤ), by
    rw [mem_box_sites_iff]
    intro j
    have hu : (x j - s j).val < L := ZMod.val_lt _
    have hm := mem_intervalOf hq h2q hu
    dsimp [shiftedBox, siteBox]
    omega⟩

lemma toTorus_liftSite {d L q : ℕ} [NeZero L] (hq : 1 ≤ q) (h2q : 2 * q < L)
    (s x : Site d L) :
    toTorus L (liftSite hq h2q s x).1 = x := by
  funext j
  simp [toTorus, liftSite, ZMod.natCast_zmod_val]

lemma mem_boxImg_iff {d L q : ℕ} [NeZero L] (hq : 1 ≤ q) (h2q : 2 * q < L)
    (s x : Site d L) (b : Fin d → Fin (L / q)) :
    x ∈ (shiftedBox L q hq h2q s b).sites.image (toTorus L) ↔ siteBox hq h2q s x = b := by
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    rw [mem_box_sites_iff] at hy
    funext j
    apply Fin.ext
    have hj := hy j
    dsimp [shiftedBox] at hj
    have hside : intervalSide L q (b j).1 < L := intervalSide_lt_L hq h2q (b j).2
    have hsub : (toTorus L y j - s j : ZMod L) = ((y j - (s j).val : ℤ) : ZMod L) := by
      simp [toTorus, ZMod.natCast_zmod_val]
    set u : ℕ := (y j - (s j).val).toNat
    have hu_int : (u : ℤ) = y j - (s j).val := Int.toNat_of_nonneg (by omega)
    have hu_lo : intervalLo q (b j).1 ≤ u := by omega
    have hu_hi : u < intervalLo q (b j).1 + intervalSide L q (b j).1 := by omega
    have hu_ltL : u < L := by
      unfold intervalLo intervalSide at hu_hi
      have hmul : (L / q) * q ≤ L := Nat.div_mul_le_self L q
      have hbq : (b j).1 * q ≤ L :=
        (Nat.mul_le_mul_right q (Nat.le_of_lt (b j).2)).trans hmul
      split_ifs at hu_hi with hlt
      · have hle : ((b j).1 + 1) * q ≤ (L / q) * q := Nat.mul_le_mul_right q (by omega)
        nlinarith
      · omega
    have hval : (toTorus L y j - s j).val = u := by
      rw [hsub, ← hu_int, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hu_ltL]
    dsimp [siteBox]
    rw [hval]
    exact intervalOf_unique hq h2q (b j).2 hu_lo hu_hi
  · rintro rfl
    exact Finset.mem_image.mpr ⟨(liftSite hq h2q s x).1, (liftSite hq h2q s x).2,
      toTorus_liftSite hq h2q s x⟩

lemma shiftedBox_pairwise_disjoint {d L q : ℕ} [NeZero L] (hq : 1 ≤ q) (h2q : 2 * q < L)
    (s : Site d L) :
    Pairwise fun b₁ b₂ : Fin d → Fin (L / q) =>
      Disjoint ((shiftedBox L q hq h2q s b₁).sites.image (toTorus L))
        ((shiftedBox L q hq h2q s b₂).sites.image (toTorus L)) := by
  intro b₁ b₂ hne
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_boxImg_iff] at hx₁ hx₂
  exact hne (hx₁.symm.trans hx₂)

/-- Distance `D_s(x)` of site `x` to the walls of its box in the `s`-shifted partition. -/
def wallDist {d L q : ℕ} (s : Site d L) (x : Site d L) : ℕ :=
  if h : 0 < d then
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h))
      fun j : Fin d => intervalWallDist L q (x j - s j).val
  else 0

lemma wallDist_ge_iff {d L q : ℕ} [NeZero L] (hd : 0 < d) (hq : 1 ≤ q) (h2q : 2 * q < L)
    (s x : Site d L) (r : ℕ) :
    r ≤ wallDist (q := q) s x ↔
      boxIsInteriorSite (shiftedBox L q hq h2q s (siteBox hq h2q s x)) r (liftSite hq h2q s x) := by
  unfold wallDist boxIsInteriorSite
  rw [dite_eq_left hd, Finset.le_inf'_iff]
  simp only [Finset.mem_univ, true_implies]
  refine forall_congr' fun j => ?_
  have hu : (x j - s j).val < L := ZMod.val_lt _
  have hm := mem_intervalOf hq h2q hu
  dsimp only [intervalWallDist, shiftedBox, siteBox, liftSite]
  set lo := intervalLo q (intervalOf L q (x j - s j).val)
  set sd := intervalSide L q (intervalOf L q (x j - s j).val)
  set u := (x j - s j).val
  have hm1 : lo ≤ u := hm.1
  have hm2 : u < lo + sd := hm.2
  rw [le_min_iff]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    constructor <;> omega

lemma wallDist_lt_iff {d L q : ℕ} (hd : 0 < d) (s x : Site d L) (r : ℕ) :
    wallDist (q := q) s x < r ↔ ∃ j : Fin d, intervalWallDist L q (x j - s j).val < r := by
  unfold wallDist
  rw [dite_eq_left hd, Finset.inf'_lt_iff]
  simp

lemma wallDist_adj_cases {d L q : ℕ} [NeZero L] (hd : 0 < d) (hq : 1 ≤ q) (h2q : 2 * q < L)
    (s x y : Site d L) (hadj : (torusGraph d L).Adj x y) :
    (siteBox hq h2q s x ≠ siteBox hq h2q s y →
      wallDist (q := q) s x = 0 ∧ wallDist (q := q) s y = 0) ∧
    |(wallDist (q := q) s x : ℤ) - (wallDist (q := q) s y : ℤ)| ≤ 1 := by
  have hL : 3 ≤ L := by omega
  haveI : Fact (1 < L) := ⟨by omega⟩
  -- Helper: adjacent 1D values in `ZMod L` differ by 1 mod L
  have hstep1 : ∀ a b : ZMod L, b = a + 1 →
      (intervalOf L q a.val ≠ intervalOf L q b.val →
        intervalWallDist L q a.val = 0 ∧ intervalWallDist L q b.val = 0) ∧
      |(intervalWallDist L q a.val : ℤ) - (intervalWallDist L q b.val : ℤ)| ≤ 1 := by
    intro a b hb
    have haL : a.val < L := ZMod.val_lt a
    have hbL : b.val < L := ZMod.val_lt b
    have hma := mem_intervalOf hq h2q haL
    have hmb := mem_intervalOf hq h2q hbL
    by_cases hwrap : a.val + 1 < L
    · have hbval : b.val = a.val + 1 := by
        rw [hb, ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt hwrap]
      by_cases hsame : intervalOf L q a.val = intervalOf L q b.val
      · constructor
        · intro hne; exact absurd hsame hne
        · dsimp only [intervalWallDist]
          rw [hsame, hbval]
          have hma' : intervalLo q (intervalOf L q b.val) ≤ a.val ∧
              a.val < intervalLo q (intervalOf L q b.val) +
                intervalSide L q (intervalOf L q b.val) := by
            simpa [hsame] using hma
          rw [hbval] at hmb
          set lo := intervalLo q (intervalOf L q b.val)
          set hi := lo + intervalSide L q (intervalOf L q b.val)
          rw [abs_le]
          constructor <;> omega
      · have hhi : a.val + 1 = intervalLo q (intervalOf L q a.val) +
            intervalSide L q (intervalOf L q a.val) := by
          by_contra hne
          have hlt : a.val + 1 < intervalLo q (intervalOf L q a.val) +
              intervalSide L q (intervalOf L q a.val) := by omega
          have heq := intervalOf_unique hq h2q (intervalOf_lt hq h2q (u := a.val))
            (by omega : intervalLo q (intervalOf L q a.val) ≤ b.val) (by omega)
          exact hsame heq.symm
        have hlo : b.val = intervalLo q (intervalOf L q b.val) := by
          by_contra hne
          have hgt : intervalLo q (intervalOf L q b.val) ≤ a.val := by omega
          have heq := intervalOf_unique hq h2q (intervalOf_lt hq h2q (u := b.val))
            hgt (by omega : a.val < intervalLo q (intervalOf L q b.val) +
              intervalSide L q (intervalOf L q b.val))
          exact hsame heq
        have hwa : intervalWallDist L q a.val = 0 := by
          dsimp only [intervalWallDist]; omega
        have hwb : intervalWallDist L q b.val = 0 := by
          dsimp only [intervalWallDist]; omega
        exact ⟨fun _ => ⟨hwa, hwb⟩, by simp [hwa, hwb]⟩
    · have haval : a.val = L - 1 := by omega
      have hbval : b.val = 0 := by
        rw [hb, ZMod.val_add, ZMod.val_one, haval,
          show L - 1 + 1 = L by omega, Nat.mod_self]
      have hwa : intervalWallDist L q a.val = 0 := by
        dsimp only [intervalWallDist, intervalOf, intervalLo, intervalSide]
        have hk : 2 ≤ L / q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have hmul : (L / q) * q ≤ L := Nat.div_mul_le_self L q
        have hmul_sub : (L / q - 1) * q + q = (L / q) * q := by
          have : (L / q - 1 + 1) * q = (L / q) * q := by rw [Nat.sub_add_cancel (by omega)]
          nlinarith
        have hdiv : L / q - 1 ≤ a.val / q := by
          rw [Nat.le_div_iff_mul_le (by omega)]
          omega
        rw [min_eq_right hdiv]
        have hnot : ¬(L / q - 1 + 1 < L / q) := by omega
        rw [ite_eq_right hnot, haval]
        omega
      have hwb : intervalWallDist L q b.val = 0 := by
        dsimp only [intervalWallDist, intervalOf, intervalLo]
        simp [hbval]
      exact ⟨fun _ => ⟨hwa, hwb⟩, by simp [hwa, hwb]⟩
  -- Unpack torusGraph adjacency along a single coordinate `j₀`
  rcases hadj with ⟨_, j₀, hdir | hdir⟩
  · have hcoord_eq : ∀ j ≠ j₀, y j - s j = x j - s j := fun j hj => by
      rw [hdir]; simp [Pi.single_eq_of_ne hj]
    have hcoord_step : y j₀ - s j₀ = (x j₀ - s j₀) + 1 := by
      rw [hdir]; simp [Pi.single_eq_same]; ring
    obtain ⟨h0, h1⟩ := hstep1 (x j₀ - s j₀) (y j₀ - s j₀) hcoord_step
    constructor
    · intro hne
      have hjne : intervalOf L q (x j₀ - s j₀).val ≠ intervalOf L q (y j₀ - s j₀).val := by
        intro heq
        apply hne
        funext j
        apply Fin.ext
        by_cases hj : j = j₀
        · subst hj; exact heq
        · simp [siteBox, hcoord_eq j hj]
      obtain ⟨hx0, hy0⟩ := h0 hjne
      have hle_x : wallDist (q := q) s x ≤ intervalWallDist L q (x j₀ - s j₀).val := by
        unfold wallDist; rw [dite_eq_left hd]; exact Finset.inf'_le _ (Finset.mem_univ j₀)
      have hle_y : wallDist (q := q) s y ≤ intervalWallDist L q (y j₀ - s j₀).val := by
        unfold wallDist; rw [dite_eq_left hd]; exact Finset.inf'_le _ (Finset.mem_univ j₀)
      omega
    · have hle_xy : ∀ j, (wallDist (q := q) s x : ℤ) - 1 ≤ (intervalWallDist L q (y j - s j).val : ℤ) := by
        intro j
        have hxle : wallDist (q := q) s x ≤ intervalWallDist L q (x j - s j).val := by
          unfold wallDist; rw [dite_eq_left hd]; exact Finset.inf'_le _ (Finset.mem_univ j)
        by_cases hj : j = j₀
        · subst hj; rw [abs_le] at h1; omega
        · rw [hcoord_eq j hj]; omega
      have hle_yx : ∀ j, (wallDist (q := q) s y : ℤ) - 1 ≤ (intervalWallDist L q (x j - s j).val : ℤ) := by
        intro j
        have hyle : wallDist (q := q) s y ≤ intervalWallDist L q (y j - s j).val := by
          unfold wallDist; rw [dite_eq_left hd]; exact Finset.inf'_le _ (Finset.mem_univ j)
        by_cases hj : j = j₀
        · subst hj; rw [abs_le] at h1; omega
        · rw [hcoord_eq j hj] at hyle; omega
      have hmemx : ∃ j : Fin d, wallDist (q := q) s x = intervalWallDist L q (x j - s j).val := by
        unfold wallDist; rw [dite_eq_left hd]
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd))
          (fun j : Fin d => intervalWallDist L q (x j - s j).val)
        exact ⟨j, hj⟩
      have hmemy : ∃ j : Fin d, wallDist (q := q) s y = intervalWallDist L q (y j - s j).val := by
        unfold wallDist; rw [dite_eq_left hd]
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd))
          (fun j : Fin d => intervalWallDist L q (y j - s j).val)
        exact ⟨j, hj⟩
      rcases hmemx with ⟨jx, hjx⟩
      rcases hmemy with ⟨jy, hjy⟩
      rw [abs_le]
      have h1' := hle_xy jy
      have h2' := hle_yx jx
      omega
  · have hcoord_eq : ∀ j ≠ j₀, x j - s j = y j - s j := fun j hj => by
      rw [hdir]; simp [Pi.single_eq_of_ne hj]
    have hcoord_step : x j₀ - s j₀ = (y j₀ - s j₀) + 1 := by
      rw [hdir]; simp [Pi.single_eq_same]; ring
    obtain ⟨h0, h1⟩ := hstep1 (y j₀ - s j₀) (x j₀ - s j₀) hcoord_step
    constructor
    · intro hne
      have hjne : intervalOf L q (y j₀ - s j₀).val ≠ intervalOf L q (x j₀ - s j₀).val := by
        intro heq
        apply hne
        funext j
        apply Fin.ext
        by_cases hj : j = j₀
        · subst hj; exact heq.symm
        · simp [siteBox, hcoord_eq j hj]
      obtain ⟨hy0, hx0⟩ := h0 hjne
      have hle_x : wallDist (q := q) s x ≤ intervalWallDist L q (x j₀ - s j₀).val := by
        unfold wallDist; rw [dite_eq_left hd]; exact Finset.inf'_le _ (Finset.mem_univ j₀)
      have hle_y : wallDist (q := q) s y ≤ intervalWallDist L q (y j₀ - s j₀).val := by
        unfold wallDist; rw [dite_eq_left hd]; exact Finset.inf'_le _ (Finset.mem_univ j₀)
      omega
    · have hle_xy : ∀ j, (wallDist (q := q) s x : ℤ) - 1 ≤ (intervalWallDist L q (y j - s j).val : ℤ) := by
        intro j
        have hxle : wallDist (q := q) s x ≤ intervalWallDist L q (x j - s j).val := by
          unfold wallDist; rw [dite_eq_left hd]; exact Finset.inf'_le _ (Finset.mem_univ j)
        by_cases hj : j = j₀
        · subst hj; rw [abs_le] at h1; omega
        · rw [hcoord_eq j hj] at hxle; omega
      have hle_yx : ∀ j, (wallDist (q := q) s y : ℤ) - 1 ≤ (intervalWallDist L q (x j - s j).val : ℤ) := by
        intro j
        have hyle : wallDist (q := q) s y ≤ intervalWallDist L q (y j - s j).val := by
          unfold wallDist; rw [dite_eq_left hd]; exact Finset.inf'_le _ (Finset.mem_univ j)
        by_cases hj : j = j₀
        · subst hj; rw [abs_le] at h1; omega
        · rw [hcoord_eq j hj]; omega
      have hmemx : ∃ j : Fin d, wallDist (q := q) s x = intervalWallDist L q (x j - s j).val := by
        unfold wallDist; rw [dite_eq_left hd]
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd))
          (fun j : Fin d => intervalWallDist L q (x j - s j).val)
        exact ⟨j, hj⟩
      have hmemy : ∃ j : Fin d, wallDist (q := q) s y = intervalWallDist L q (y j - s j).val := by
        unfold wallDist; rw [dite_eq_left hd]
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd))
          (fun j : Fin d => intervalWallDist L q (y j - s j).val)
        exact ⟨j, hj⟩
      rcases hmemx with ⟨jx, hjx⟩
      rcases hmemy with ⟨jy, hjy⟩
      rw [abs_le]
      have h1' := hle_xy jy
      have h2' := hle_yx jx
      omega

/-- Cutoff angle `α(x) = (π / 2) min(1, D_s(x) / w)`. -/
def cutAlpha {d L : ℕ} (q w : ℕ) (s x : Site d L) : ℝ :=
  (Real.pi / 2) * min 1 ((wallDist (q := q) s x : ℝ) / (w : ℝ))

/-- Smooth cutoff `η(x) = sin α(x)`. -/
def cutEta {d L : ℕ} (q w : ℕ) (s x : Site d L) : ℝ :=
  Real.sin (cutAlpha q w s x)

/-- Complementary cutoff `η'(x) = cos α(x)`. -/
def cutEta' {d L : ℕ} (q w : ℕ) (s x : Site d L) : ℝ :=
  Real.cos (cutAlpha q w s x)

lemma cutEta_sq_add_sq {d L : ℕ} (q w : ℕ) (s x : Site d L) :
    cutEta q w s x ^ 2 + cutEta' q w s x ^ 2 = 1 :=
  Real.sin_sq_add_cos_sq _

lemma cutEta_eq_zero_of_wallDist_zero {d L : ℕ} (q w : ℕ) {s x : Site d L}
    (h0 : wallDist (q := q) s x = 0) : cutEta q w s x = 0 := by
  unfold cutEta cutAlpha
  rw [h0, Nat.cast_zero, zero_div, min_eq_right zero_le_one, mul_zero, Real.sin_zero]

lemma cutEta_eq_one_of_wallDist_ge {d L : ℕ} {q w : ℕ} (hw : 1 ≤ w) {s x : Site d L}
    (hge : w ≤ wallDist (q := q) s x) :
    cutEta q w s x = 1 ∧ cutEta' q w s x = 0 := by
  have hwpos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (1 : ℝ) ≤ (wallDist (q := q) s x : ℝ) / (w : ℝ) :=
    (one_le_div hwpos).mpr (Nat.cast_le.mpr hge)
  unfold cutEta cutEta' cutAlpha
  rw [min_eq_left h1, mul_one, Real.sin_pi_div_two, Real.cos_pi_div_two]
  exact ⟨rfl, rfl⟩

lemma cutEta_grad_bound {d L q w : ℕ} [NeZero L] (hd : 0 < d) (hw : 1 ≤ w)
    (hq : 1 ≤ q) (h2q : 2 * q < L) (s x y : Site d L)
    (hadj : (torusGraph d L).Adj x y) :
    (cutEta q w s x - cutEta q w s y) ^ 2 + (cutEta' q w s x - cutEta' q w s y) ^ 2 ≤
      if wallDist (q := q) s x < w ∨ wallDist (q := q) s y < w then
        (Real.pi / 2) ^ 2 / (w : ℝ) ^ 2
      else 0 := by
  split_ifs with hlt
  · have hwpos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiff_D : |(wallDist (q := q) s x : ℝ) - (wallDist (q := q) s y : ℝ)| ≤ 1 := by
      have := (wallDist_adj_cases hd hq h2q s x y hadj).2
      exact_mod_cast this
    have hmin_lip : ∀ a b : ℝ, |min (1 : ℝ) a - min 1 b| ≤ |a - b| := by
      intro a b
      have hab := abs_le.mp (le_refl |a - b|)
      rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
      · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_left ha, min_eq_right hb, abs_le]; constructor <;> linarith
      · rw [min_eq_right ha, min_eq_left hb, abs_le]; constructor <;> linarith
      · rw [min_eq_right ha, min_eq_right hb]
    have hα : |cutAlpha q w s x - cutAlpha q w s y| ≤ Real.pi / 2 / (w : ℝ) := by
      unfold cutAlpha
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
      calc Real.pi / 2 * |min 1 ((wallDist (q := q) s x : ℝ) / w) -
              min 1 ((wallDist (q := q) s y : ℝ) / w)|
          ≤ Real.pi / 2 * |(wallDist (q := q) s x : ℝ) / w - (wallDist (q := q) s y : ℝ) / w| :=
            mul_le_mul_of_nonneg_left (hmin_lip _ _) (by positivity)
        _ = Real.pi / 2 * (|(wallDist (q := q) s x : ℝ) - (wallDist (q := q) s y : ℝ)| / w) := by
            rw [← sub_div, abs_div, abs_of_pos hwpos]
        _ ≤ Real.pi / 2 * (1 / w) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdiff_D hwpos.le) (by positivity)
        _ = Real.pi / 2 / w := by ring
    set θ : ℝ := cutAlpha q w s x - cutAlpha q w s y
    have htrig : (cutEta q w s x - cutEta q w s y) ^ 2 +
        (cutEta' q w s x - cutEta' q w s y) ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
      unfold cutEta cutEta'
      have h1 := Real.sin_sq_add_cos_sq (cutAlpha q w s x)
      have h2 := Real.sin_sq_add_cos_sq (cutAlpha q w s y)
      have hcos : Real.cos θ = Real.cos (cutAlpha q w s x) * Real.cos (cutAlpha q w s y) +
          Real.sin (cutAlpha q w s x) * Real.sin (cutAlpha q w s y) := Real.cos_sub _ _
      have hhalf : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have := Real.cos_two_mul' (θ / 2)
        have hsq := Real.sin_sq_add_cos_sq (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at this
        linarith
      nlinarith
    rw [htrig]
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsin2 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    have hθ2 : θ ^ 2 ≤ (Real.pi / 2 / (w : ℝ)) ^ 2 := by
      rw [← sq_abs θ]
      exact pow_le_pow_left₀ (abs_nonneg _) hα 2
    calc 4 * Real.sin (θ / 2) ^ 2 ≤ 4 * (θ / 2) ^ 2 := by linarith
      _ = θ ^ 2 := by ring
      _ ≤ (Real.pi / 2 / (w : ℝ)) ^ 2 := hθ2
      _ = (Real.pi / 2) ^ 2 / (w : ℝ) ^ 2 := by ring
  · push Not at hlt
    obtain ⟨hx1, hx0⟩ := cutEta_eq_one_of_wallDist_ge hw hlt.1
    obtain ⟨hy1, hy0⟩ := cutEta_eq_one_of_wallDist_ge hw hlt.2
    simp [hx1, hx0, hy1, hy0]

/-- 1D count of residues `u ∈ [0, L)` with `intervalWallDist L q u < r`: at most `(L / q) * (2 * r)`. -/
lemma card_intervalWallDist_lt {L q r : ℕ} (hq : 1 ≤ q) (h2q : 2 * q < L) :
    ((Finset.range L).filter fun u => intervalWallDist L q u < r).card ≤ (L / q) * (2 * r) := by
  have hsub : (Finset.range L).filter (fun u => intervalWallDist L q u < r) ⊆
      (Finset.range (L / q)).biUnion fun a =>
        Finset.Ico (intervalLo q a) (intervalLo q a + r) ∪
          Finset.Ico (intervalLo q a + intervalSide L q a - r) (intervalLo q a + intervalSide L q a) := by
    intro u hu
    rw [Finset.mem_filter, Finset.mem_range] at hu
    rw [Finset.mem_biUnion]
    refine ⟨intervalOf L q u, Finset.mem_range.mpr (intervalOf_lt hq h2q), ?_⟩
    have hm := mem_intervalOf hq h2q hu.1
    unfold intervalWallDist at hu
    rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico]
    have hmin := hu.2
    rw [min_lt_iff] at hmin
    rcases hmin with h1 | h2
    · exact Or.inl ⟨hm.1, by omega⟩
    · exact Or.inr ⟨by omega, hm.2⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ a ∈ Finset.range (L / q),
        (Finset.Ico (intervalLo q a) (intervalLo q a + r) ∪
          Finset.Ico (intervalLo q a + intervalSide L q a - r) (intervalLo q a + intervalSide L q a)).card
      ≤ ∑ _a ∈ Finset.range (L / q), (2 * r) := by
        refine Finset.sum_le_sum fun a _ => (Finset.card_union_le _ _).trans ?_
        simp only [Nat.card_Ico]
        omega
    _ = (L / q) * (2 * r) := by simp

/-- Average over all shifts `s : Site d L` of the indicator `wallDist s x < r` is at most `2 d r / q`. -/
lemma sum_wallDist_lt_over_shifts {d L q r : ℕ} [NeZero L] (hd : 0 < d) (hq : 1 ≤ q)
    (h2q : 2 * q < L) (x : Site d L) :
    ((Finset.univ.filter fun s : Site d L => wallDist (q := q) s x < r).card : ℝ) ≤
      (2 * (d : ℝ) * (r : ℝ) / (q : ℝ)) * ((L : ℝ) ^ d) := by
  have hsub : (Finset.univ.filter fun s : Site d L => wallDist (q := q) s x < r) ⊆
      Finset.univ.biUnion fun j : Fin d =>
        Finset.univ.filter fun s : Site d L => intervalWallDist L q (x j - s j).val < r := by
    intro s hs
    rw [Finset.mem_filter] at hs
    rw [wallDist_lt_iff hd] at hs
    rcases hs.2 with ⟨j, hj⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hj⟩⟩
  have hcoord_card : ∀ j : Fin d,
      (Finset.univ.filter fun s : Site d L => intervalWallDist L q (x j - s j).val < r).card ≤
        (L / q) * (2 * r) * L ^ (d - 1) := by
    intro j
    -- Bijection `s ↦ (x j - s j, fun k : {k // k ≠ j} => s k)`
    let e : Site d L ≃ ZMod L × ({k : Fin d // k ≠ j} → ZMod L) :=
      { toFun := fun s => (x j - s j, fun k => s k.1)
        invFun := fun p k => if h : k = j then x j - p.1 else p.2 ⟨k, h⟩
        left_inv := fun s => by funext k; by_cases h : k = j <;> simp [h]
        right_inv := fun p => by
          ext
          · simp
          · rename_i k; simp [k.2] }
    have hcard_eq :
        (Finset.univ.filter fun s : Site d L => intervalWallDist L q (x j - s j).val < r).card =
        ((Finset.univ.filter fun u : ZMod L => intervalWallDist L q u.val < r) ×ˢ
          (Finset.univ : Finset ({k : Fin d // k ≠ j} → ZMod L))).card := by
      refine Finset.card_bij (fun s _ => e s) ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_filter] at hs
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2⟩, Finset.mem_univ _⟩
      · intro s₁ _ s₂ _ h; exact e.injective h
      · intro p hp
        rw [Finset.mem_product, Finset.mem_filter] at hp
        refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
        simpa [e] using hp.1.2
    have hcard_ne : Fintype.card {k : Fin d // k ≠ j} = d - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    rw [hcard_eq, Finset.card_product, Finset.card_univ, Fintype.card_fun, ZMod.card, hcard_ne]
    refine Nat.mul_le_mul_right _ ?_
    have hval_card : (Finset.univ.filter fun u : ZMod L => intervalWallDist L q u.val < r).card =
        ((Finset.range L).filter fun u => intervalWallDist L q u < r).card := by
      refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_filter] at hu ⊢
        exact ⟨Finset.mem_range.mpr (ZMod.val_lt u), hu.2⟩
      · intro u₁ _ u₂ _ h; exact ZMod.val_injective L h
      · intro n hn
        rw [Finset.mem_filter, Finset.mem_range] at hn
        refine ⟨(n : ZMod L), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn.1]; exact hn.2
        · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn.1]
    rw [hval_card]
    exact card_intervalWallDist_lt hq h2q
  have hnat_le :
      (Finset.univ.filter fun s : Site d L => wallDist (q := q) s x < r).card ≤
        d * ((L / q) * (2 * r) * L ^ (d - 1)) := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ j : Fin d, (Finset.univ.filter fun s : Site d L => intervalWallDist L q (x j - s j).val < r).card
        ≤ ∑ _j : Fin d, (L / q) * (2 * r) * L ^ (d - 1) := Finset.sum_le_sum fun j _ => hcoord_card j
      _ = d * ((L / q) * (2 * r) * L ^ (d - 1)) := by simp
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv_le : ((L / q : ℕ) : ℝ) ≤ (L : ℝ) / (q : ℝ) := by
    rw [le_div_iff₀ hqpos]
    exact_mod_cast Nat.div_mul_le_self L q
  have hLpow : (L : ℝ) * (L : ℝ) ^ (d - 1) = (L : ℝ) ^ d := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  calc ((Finset.univ.filter fun s : Site d L => wallDist (q := q) s x < r).card : ℝ)
      ≤ (d : ℝ) * (((L / q : ℕ) : ℝ) * (2 * (r : ℝ)) * (L : ℝ) ^ (d - 1)) := by
        exact_mod_cast hnat_le
    _ ≤ (d : ℝ) * (((L : ℝ) / (q : ℝ)) * (2 * (r : ℝ)) * (L : ℝ) ^ (d - 1)) := by
        gcongr
    _ = (2 * (d : ℝ) * (r : ℝ) / (q : ℝ)) * ((L : ℝ) * (L : ℝ) ^ (d - 1)) := by ring
    _ = (2 * (d : ℝ) * (r : ℝ) / (q : ℝ)) * ((L : ℝ) ^ d) := by rw [hLpow]

/-- **Step 1 (Translation averaging):** Given nonnegative weights `p : Finset (Site d L) → ℝ` with
`∑ X, p X = 1` supported on `h`-element sets, there exists a shift `s : Site d L` simultaneously
bounding the boundary-cutoff weight, the cutoff-gradient weight, and the `wallDist < t` hole count
by universal multiples of `(w/q) h`, `h / (w q)`, and `(t/q) h`. -/
lemma exists_good_shift {d L q w t h : ℕ} [NeZero L] (hd : 0 < d) (hw : 1 ≤ w) (hwt : w ≤ t)
    (htq : t ≤ q) (h2q : 2 * q < L) (hh : 1 ≤ h)
    (p : Finset (Site d L) → ℝ) (hp : ∀ X, 0 ≤ p X) (hpsum : ∑ X, p X = 1)
    (hpsupp : ∀ X, p X ≠ 0 → X.card = h) :
    ∃ s : Site d L,
      (∑ X, p X * ∑ x ∈ X, cutEta' q w s x ^ 2) ≤
        6 * (d : ℝ) * ((w : ℝ) / (q : ℝ)) * (h : ℝ) ∧
      (∑ X, p X * ∑ x ∈ X, ∑ y, if (torusGraph d L).Adj x y then
          ((cutEta q w s x - cutEta q w s y) ^ 2 + (cutEta' q w s x - cutEta' q w s y) ^ 2)
        else 0) ≤
        24 * (Real.pi / 2) ^ 2 * (d : ℝ) ^ 2 * ((h : ℝ) / ((w : ℝ) * (q : ℝ))) ∧
      (∑ X, p X * ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ)) ≤
        6 * (d : ℝ) * ((t : ℝ) / (q : ℝ)) * (h : ℝ) := by
  have hq : 1 ≤ q := le_trans hw (le_trans hwt htq)
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hwpos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcardS : (Fintype.card (Site d L) : ℝ) = (L : ℝ) ^ d := by
    unfold Site; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; rfl
  let B₁ : ℝ := 2 * (d : ℝ) * ((w : ℝ) / (q : ℝ)) * (h : ℝ)
  let B₂ : ℝ := 8 * (Real.pi / 2) ^ 2 * (d : ℝ) ^ 2 * ((h : ℝ) / ((w : ℝ) * (q : ℝ)))
  let B₃ : ℝ := 2 * (d : ℝ) * ((t : ℝ) / (q : ℝ)) * (h : ℝ)
  have hB₁ : 0 < B₁ := by positivity
  have hB₂ : 0 < B₂ := by positivity
  have hB₃ : 0 < B₃ := by positivity
  let f₁ : Site d L → ℝ := fun s => ∑ X, p X * ∑ x ∈ X, cutEta' q w s x ^ 2
  let f₂ : Site d L → ℝ := fun s => ∑ X, p X * ∑ x ∈ X, ∑ y,
    if (torusGraph d L).Adj x y then
      ((cutEta q w s x - cutEta q w s y) ^ 2 + (cutEta' q w s x - cutEta' q w s y) ^ 2)
    else 0
  let f₃ : Site d L → ℝ := fun s =>
    ∑ X, p X * ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ)
  have hf₁_nn : ∀ s, 0 ≤ f₁ s := fun s =>
    Finset.sum_nonneg fun X _ => mul_nonneg (hp X) (Finset.sum_nonneg fun x _ => sq_nonneg _)
  have hf₂_nn : ∀ s, 0 ≤ f₂ s := fun s =>
    Finset.sum_nonneg fun X _ => mul_nonneg (hp X) (Finset.sum_nonneg fun x _ =>
      Finset.sum_nonneg fun y _ => by split_ifs <;> positivity)
  have hf₃_nn : ∀ s, 0 ≤ f₃ s := fun s =>
    Finset.sum_nonneg fun X _ => mul_nonneg (hp X) (Nat.cast_nonneg _)
  -- Helper: sum of `1_{wallDist s x < r}` over `s`
  have hsum_ind : ∀ (r : ℕ) (x : Site d L),
      (∑ s : Site d L, if wallDist (q := q) s x < r then (1 : ℝ) else 0) ≤
        (2 * (d : ℝ) * (r : ℝ) / (q : ℝ)) * (L : ℝ) ^ d := by
    intro r x
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact sum_wallDist_lt_over_shifts hd hq h2q x
  -- Bound `∑ s, f₁ s ≤ B₁ * L^d`
  have hsum₁ : ∑ s : Site d L, f₁ s ≤ B₁ * (L : ℝ) ^ d := by
    dsimp only [f₁]
    rw [Finset.sum_comm]
    have hX : ∀ X : Finset (Site d L),
        (∑ s : Site d L, p X * ∑ x ∈ X, cutEta' q w s x ^ 2) ≤
          p X * ((X.card : ℝ) * ((2 * (d : ℝ) * (w : ℝ) / (q : ℝ)) * (L : ℝ) ^ d)) := by
      intro X
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hp X)
      rw [Finset.sum_comm]
      calc ∑ x ∈ X, ∑ s : Site d L, cutEta' q w s x ^ 2
          ≤ ∑ x ∈ X, ∑ s : Site d L, (if wallDist (q := q) s x < w then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun s _ => ?_
            split_ifs with hlt
            · exact (Real.cos_sq_le_one _)
            · push Not at hlt
              rw [(cutEta_eq_one_of_wallDist_ge hw hlt).2]; norm_num
        _ ≤ ∑ _x ∈ X, ((2 * (d : ℝ) * (w : ℝ) / (q : ℝ)) * (L : ℝ) ^ d) :=
            Finset.sum_le_sum fun x _ => hsum_ind w x
        _ = (X.card : ℝ) * ((2 * (d : ℝ) * (w : ℝ) / (q : ℝ)) * (L : ℝ) ^ d) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    refine (Finset.sum_le_sum fun X _ => hX X).trans ?_
    have hcard_h : ∑ X : Finset (Site d L),
        p X * ((X.card : ℝ) * ((2 * (d : ℝ) * (w : ℝ) / (q : ℝ)) * (L : ℝ) ^ d)) =
        (∑ X, p X) * ((h : ℝ) * ((2 * (d : ℝ) * (w : ℝ) / (q : ℝ)) * (L : ℝ) ^ d)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun X _ => ?_
      by_cases hpX : p X = 0
      · simp [hpX]
      · rw [hpsupp X hpX]
    rw [hcard_h, hpsum, one_mul]
    dsimp only [B₁]; ring_nf; exact le_rfl
  -- Bound `∑ s, f₃ s ≤ B₃ * L^d`
  have hsum₃ : ∑ s : Site d L, f₃ s ≤ B₃ * (L : ℝ) ^ d := by
    dsimp only [f₃]
    rw [Finset.sum_comm]
    have hX : ∀ X : Finset (Site d L),
        (∑ s : Site d L, p X * ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ)) ≤
          p X * ((X.card : ℝ) * ((2 * (d : ℝ) * (t : ℝ) / (q : ℝ)) * (L : ℝ) ^ d)) := by
      intro X
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hp X)
      have hcard_sum : ∀ s : Site d L,
          ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ) =
            ∑ x ∈ X, if wallDist (q := q) s x < t then (1 : ℝ) else 0 := by
        intro s
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      simp_rw [hcard_sum]
      rw [Finset.sum_comm]
      calc ∑ x ∈ X, ∑ s : Site d L, (if wallDist (q := q) s x < t then (1 : ℝ) else 0)
          ≤ ∑ _x ∈ X, ((2 * (d : ℝ) * (t : ℝ) / (q : ℝ)) * (L : ℝ) ^ d) :=
            Finset.sum_le_sum fun x _ => hsum_ind t x
        _ = (X.card : ℝ) * ((2 * (d : ℝ) * (t : ℝ) / (q : ℝ)) * (L : ℝ) ^ d) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    refine (Finset.sum_le_sum fun X _ => hX X).trans ?_
    have hcard_h : ∑ X : Finset (Site d L),
        p X * ((X.card : ℝ) * ((2 * (d : ℝ) * (t : ℝ) / (q : ℝ)) * (L : ℝ) ^ d)) =
        (∑ X, p X) * ((h : ℝ) * ((2 * (d : ℝ) * (t : ℝ) / (q : ℝ)) * (L : ℝ) ^ d)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun X _ => ?_
      by_cases hpX : p X = 0
      · simp [hpX]
      · rw [hpsupp X hpX]
    rw [hcard_h, hpsum, one_mul]
    dsimp only [B₃]; ring_nf; exact le_rfl
  -- Bound `∑ s, f₂ s ≤ B₂ * L^d`
  have hsum₂ : ∑ s : Site d L, f₂ s ≤ B₂ * (L : ℝ) ^ d := by
    dsimp only [f₂]
    rw [Finset.sum_comm]
    have hdeg : ∀ x : Site d L,
        ((Finset.univ.filter fun y => (torusGraph d L).Adj x y).card : ℝ) ≤ 2 * (d : ℝ) := by
      intro x
      exact_mod_cast torus_degLe_aux d L x
    have hX : ∀ X : Finset (Site d L),
        (∑ s : Site d L, p X * ∑ x ∈ X, ∑ y,
          if (torusGraph d L).Adj x y then
            ((cutEta q w s x - cutEta q w s y) ^ 2 + (cutEta' q w s x - cutEta' q w s y) ^ 2)
          else 0) ≤
          p X * ((X.card : ℝ) *
            ((2 * (d : ℝ)) * ((Real.pi / 2) ^ 2 / (w : ℝ) ^ 2 *
              (2 * ((2 * (d : ℝ) * (w : ℝ) / (q : ℝ)) * (L : ℝ) ^ d))))) := by
      intro X
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hp X)
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum fun x _ => ?_).trans (by rw [Finset.sum_const, nsmul_eq_mul])
      rw [Finset.sum_comm]
      have hbond : ∀ y : Site d L,
          (∑ s : Site d L, if (torusGraph d L).Adj x y then
            ((cutEta q w s x - cutEta q w s y) ^ 2 + (cutEta' q w s x - cutEta' q w s y) ^ 2)
          else 0) ≤
          if (torusGraph d L).Adj x y then
            (Real.pi / 2) ^ 2 / (w : ℝ) ^ 2 *
              (2 * ((2 * (d : ℝ) * (w : ℝ) / (q : ℝ)) * (L : ℝ) ^ d))
          else 0 := by
        intro y
        by_cases hadj : (torusGraph d L).Adj x y
        · rw [ite_eq_left hadj]
          simp_rw [ite_eq_left hadj]
          calc ∑ s : Site d L, ((cutEta q w s x - cutEta q w s y) ^ 2 +
                  (cutEta' q w s x - cutEta' q w s y) ^ 2)
              ≤ ∑ s : Site d L, (if wallDist (q := q) s x < w ∨ wallDist (q := q) s y < w then
                  (Real.pi / 2) ^ 2 / (w : ℝ) ^ 2 else 0) :=
                Finset.sum_le_sum fun s _ => cutEta_grad_bound hd hw hq h2q s x y hadj
            _ ≤ ∑ s : Site d L, ((Real.pi / 2) ^ 2 / (w : ℝ) ^ 2 *
                  ((if wallDist (q := q) s x < w then (1 : ℝ) else 0) +
                    (if wallDist (q := q) s y < w then (1 : ℝ) else 0))) := by
                refine Finset.sum_le_sum fun s _ => ?_
                have hc : 0 ≤ (Real.pi / 2) ^ 2 / (w : ℝ) ^ 2 := by positivity
                by_cases hx : wallDist (q := q) s x < w <;>
                  by_cases hy : wallDist (q := q) s y < w <;>
                  simp [hx, hy] <;> linarith
            _ = (Real.pi / 2) ^ 2 / (w : ℝ) ^ 2 *
                  ((∑ s : Site d L, if wallDist (q := q) s x < w then (1 : ℝ) else 0) +
                    (∑ s : Site d L, if wallDist (q := q) s y < w then (1 : ℝ) else 0)) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib]
            _ ≤ (Real.pi / 2) ^ 2 / (w : ℝ) ^ 2 *
                  (2 * ((2 * (d : ℝ) * (w : ℝ) / (q : ℝ)) * (L : ℝ) ^ d)) := by
                gcongr
                linarith [hsum_ind w x, hsum_ind w y]
        · rw [ite_eq_right hadj]; simp [hadj]
      refine (Finset.sum_le_sum fun y _ => hbond y).trans ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hdeg x) (by positivity)
    refine (Finset.sum_le_sum fun X _ => hX X).trans ?_
    have hcard_h : ∑ X : Finset (Site d L),
        p X * ((X.card : ℝ) *
          ((2 * (d : ℝ)) * ((Real.pi / 2) ^ 2 / (w : ℝ) ^ 2 *
            (2 * ((2 * (d : ℝ) * (w : ℝ) / (q : ℝ)) * (L : ℝ) ^ d))))) =
        (∑ X, p X) * ((h : ℝ) *
          ((2 * (d : ℝ)) * ((Real.pi / 2) ^ 2 / (w : ℝ) ^ 2 *
            (2 * ((2 * (d : ℝ) * (w : ℝ) / (q : ℝ)) * (L : ℝ) ^ d))))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun X _ => ?_
      by_cases hpX : p X = 0
      · simp [hpX]
      · rw [hpsupp X hpX]
    rw [hcard_h, hpsum, one_mul]
    dsimp only [B₂]
    field_simp [hwpos.ne', hqpos.ne']
    ring_nf; exact le_rfl
  -- Average `f₁/B₁ + f₂/B₂ + f₃/B₃` over `s : Site d L` is `≤ 3`
  have htot : ∑ s : Site d L, (f₁ s / B₁ + f₂ s / B₂ + f₃ s / B₃) ≤
      ∑ _s : Site d L, (3 : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
      ← Finset.sum_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardS]
    have h1 : (∑ s, f₁ s) / B₁ ≤ (L : ℝ) ^ d := (div_le_iff₀ hB₁).mpr (by linarith)
    have h2 : (∑ s, f₂ s) / B₂ ≤ (L : ℝ) ^ d := (div_le_iff₀ hB₂).mpr (by linarith)
    have h3 : (∑ s, f₃ s) / B₃ ≤ (L : ℝ) ^ d := (div_le_iff₀ hB₃).mpr (by linarith)
    linarith
  have hne : (Finset.univ : Finset (Site d L)).Nonempty := Finset.univ_nonempty
  obtain ⟨s, _, hs⟩ := Finset.exists_le_of_sum_le hne htot
  have h1s : f₁ s / B₁ ≤ 3 := by
    have := div_nonneg (hf₂_nn s) hB₂.le
    have := div_nonneg (hf₃_nn s) hB₃.le
    linarith
  have h2s : f₂ s / B₂ ≤ 3 := by
    have := div_nonneg (hf₁_nn s) hB₁.le
    have := div_nonneg (hf₃_nn s) hB₃.le
    linarith
  have h3s : f₃ s / B₃ ≤ 3 := by
    have := div_nonneg (hf₁_nn s) hB₁.le
    have := div_nonneg (hf₂_nn s) hB₂.le
    linarith
  refine ⟨s, ?_, ?_, ?_⟩
  · have := (div_le_iff₀ hB₁).mp h1s; dsimp only [f₁, B₁] at this; linarith
  · have := (div_le_iff₀ hB₂).mp h2s; dsimp only [f₂, B₂] at this; linarith
  · have := (div_le_iff₀ hB₃).mp h3s; dsimp only [f₃, B₃] at this; linarith

end Partition

/-! ## Steps 2–4: Hole removal in `TJConf`, IMS kinetic bound, and exchange bound -/

section HoleRemoval

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Unfill sites `Z` back to holes (`none`). -/
def unfill (Z : Finset V) (ζ : TJConf V) : TJConf V :=
  fun x => if x ∈ Z then none else ζ x

/-- Fill sites `Z` with spin-up (`some 0`). -/
def fillUp (Z : Finset V) (η : TJConf V) : TJConf V :=
  fun x => if x ∈ Z then some 0 else η x

lemma unfill_fillUp {Z : Finset V} {η : TJConf V} (hZ : Z ⊆ holes η) :
    unfill Z (fillUp Z η) = η := by
  funext x
  unfold unfill fillUp
  by_cases hx : x ∈ Z
  · rw [ite_eq_left hx]
    exact (Exclusion.mem_holes.mp (hZ hx)).symm
  · simp [hx]

lemma fillUp_unfill {Z : Finset V} {ζ : TJConf V} (hZ : ∀ z ∈ Z, ζ z = some 0) :
    fillUp Z (unfill Z ζ) = ζ := by
  funext x
  unfold fillUp unfill
  by_cases hx : x ∈ Z
  · rw [ite_eq_left hx, hZ x hx]
  · simp [hx]

lemma holes_fillUp (Z : Finset V) (η : TJConf V) :
    holes (fillUp Z η) = holes η \ Z := by
  ext x
  simp only [Exclusion.mem_holes, Finset.mem_sdiff, fillUp]
  by_cases hx : x ∈ Z <;> simp [hx]

lemma holes_unfill {Z : Finset V} {ζ : TJConf V} (hZ : ∀ z ∈ Z, ζ z = some 0) :
    holes (unfill Z ζ) = holes ζ ∪ Z := by
  ext x
  simp only [Exclusion.mem_holes, Finset.mem_union, unfill]
  by_cases hx : x ∈ Z
  · simp [hx]
  · simp [hx]

lemma disjoint_holes_of_valid {Z : Finset V} {ζ : TJConf V} (hZ : ∀ z ∈ Z, ζ z = some 0) :
    Disjoint (holes ζ) Z := by
  rw [Finset.disjoint_left]
  intro x hx hxZ
  have h1 := Exclusion.mem_holes.mp hx
  have h2 := hZ x hxZ
  simp [h1] at h2

lemma unfill_swapAt {Z : Finset V} {x y : V} (hx : x ∉ Z) (hy : y ∉ Z) (ζ : TJConf V) :
    unfill Z (swapAt x y ζ) = swapAt x y (unfill Z ζ) := by
  funext v
  unfold unfill
  by_cases hv : v ∈ Z
  · have hvx : v ≠ x := fun h => hx (h ▸ hv)
    have hvy : v ≠ y := fun h => hy (h ▸ hv)
    rw [ite_eq_left hv, swapAt_of_ne hvx hvy, ite_eq_left hv]
  · rw [ite_eq_right hv]
    by_cases hvx : v = x
    · subst hvx; simp [swapAt, hx, hy]
    · by_cases hvy : v = y
      · subst hvy; simp [swapAt, hx, hy]
      · simp [swapAt_of_ne hvx hvy, hv]

/-- Sign factor absorbing the removed holes `Z` from `holeSign`. -/
def cutSign (s : SignRule V) (Z : Finset V) (ζ : TJConf V) : ℝ :=
  ∏ u ∈ holes ζ, ∏ z ∈ Z, s.sgn z u

lemma cutSign_mul_self (s : SignRule V) (Z : Finset V) (ζ : TJConf V) :
    cutSign s Z ζ * cutSign s Z ζ = 1 := by
  unfold cutSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun u _ => ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun z _ => s.sq_one z u

lemma cutSign_abs (s : SignRule V) (Z : Finset V) (ζ : TJConf V) :
    |cutSign s Z ζ| = 1 := by
  have h := cutSign_mul_self s Z ζ
  have hsq : |cutSign s Z ζ| ^ 2 = 1 := by rw [sq_abs, sq]; exact h
  nlinarith [abs_nonneg (cutSign s Z ζ)]

lemma cutSign_swapAt_hop (s : SignRule V) {Z : Finset V} {x y : V} {ζ : TJConf V}
    (hZ : ∀ z ∈ Z, ζ z = some 0) (hx : ζ x = none) (hy : ζ y ≠ none) (hyZ : y ∉ Z) :
    cutSign s Z (swapAt x y ζ) * holeSign s x y ζ =
      cutSign s Z ζ * holeSign s x y (unfill Z ζ) := by
  have hdisj : Disjoint (holes ζ) Z := disjoint_holes_of_valid hZ
  have hxh : x ∈ holes ζ := Exclusion.mem_holes.mpr hx
  have hyh : y ∉ holes ζ := fun h => hy (Exclusion.mem_holes.mp h)
  have hswap_holes : holes (swapAt x y ζ) = insert y ((holes ζ).erase x) := by
    ext v
    simp only [Exclusion.mem_holes, Finset.mem_insert, Finset.mem_erase]
    by_cases hvx : v = x
    · rw [hvx]
      have hxy : x ≠ y := fun h => hy (h ▸ hx)
      simp [swapAt_left, hy, hxy]
    · by_cases hvy : v = y
      · rw [hvy]; simp [swapAt_right, hx]
      · simp [swapAt_of_ne hvx hvy, hvx, hvy]
  have h1 : cutSign s Z (swapAt x y ζ) =
      (∏ z ∈ Z, s.sgn z y) * ∏ u ∈ (holes ζ).erase x, ∏ z ∈ Z, s.sgn z u := by
    unfold cutSign
    rw [hswap_holes, Finset.prod_insert (by simp [hyh])]
  have h2 : cutSign s Z ζ =
      (∏ z ∈ Z, s.sgn z x) * ∏ u ∈ (holes ζ).erase x, ∏ z ∈ Z, s.sgn z u := by
    unfold cutSign
    rw [← Finset.mul_prod_erase _ _ hxh]
  have h3 : holeSign s x y (unfill Z ζ) =
      holeSign s x y ζ * ∏ z ∈ Z, s.sgn z x * s.sgn z y := by
    unfold holeSign
    have hxZ : x ∉ Z := Finset.disjoint_left.mp hdisj hxh
    have herase_union : (holes ζ ∪ Z).erase x = (holes ζ).erase x ∪ Z := by
      ext u; simp only [Finset.mem_erase, Finset.mem_union]
      constructor
      · rintro ⟨hux, hu | hu⟩
        · exact Or.inl ⟨hux, hu⟩
        · exact Or.inr hu
      · rintro (⟨hux, hu⟩ | hu)
        · exact ⟨hux, Or.inl hu⟩
        · exact ⟨fun h => hxZ (h ▸ hu), Or.inr hu⟩
    rw [holes_unfill hZ, herase_union,
      Finset.prod_union (Finset.disjoint_of_subset_left (Finset.erase_subset x _) hdisj)]
  have hsqx : (∏ z ∈ Z, s.sgn z x) * (∏ z ∈ Z, s.sgn z x) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun z _ => s.sq_one z x
  have hprod : (∏ z ∈ Z, s.sgn z x) * (∏ z ∈ Z, s.sgn z y) =
      ∏ z ∈ Z, s.sgn z x * s.sgn z y := by
    rw [← Finset.prod_mul_distrib]
  rw [h1, h2, h3, ← hprod]
  linear_combination ((∏ z ∈ Z, s.sgn z y) * (∏ u ∈ (holes ζ).erase x, ∏ z ∈ Z, s.sgn z u) *
      holeSign s x y ζ) * hsqx.symm

/-- Cutoff-weighted hole-removal vector `g_Z` in `TJConf V → ℂ`. -/
def cutVec (s : SignRule V) (η_c η'_c : V → ℝ) (φ : TJConf V → ℂ)
    (Z : Finset V) (ζ : TJConf V) : ℂ :=
  if ∀ z ∈ Z, ζ z = some 0 then
    ((cutSign s Z ζ * (∏ u ∈ holes ζ, η_c u) * (∏ z ∈ Z, η'_c z) : ℝ) : ℂ) * φ (unfill Z ζ)
  else 0

lemma norm_sq_cutVec (s : SignRule V) (η_c η'_c : V → ℝ) (φ : TJConf V → ℂ)
    (Z : Finset V) (ζ : TJConf V) :
    ‖cutVec s η_c η'_c φ Z ζ‖ ^ 2 =
      if ∀ z ∈ Z, ζ z = some 0 then
        (∏ u ∈ holes ζ, η_c u ^ 2) * (∏ z ∈ Z, η'_c z ^ 2) * ‖φ (unfill Z ζ)‖ ^ 2
      else 0 := by
  unfold cutVec
  split_ifs with hZ
  · rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
      mul_pow, mul_pow, ← sq_abs (cutSign s Z ζ), cutSign_abs, one_pow, one_mul,
      Finset.prod_pow, Finset.prod_pow]
  · simp

/-- Master powerset identity: `∑_{Z ⊆ X} (∏_{u ∈ X \ Z} a u) (∏_{z ∈ Z} b z) = ∏_{u ∈ X} (a u + b u)`. -/
lemma sum_powerset_prod_sdiff_mul_prod {α : Type*} [DecidableEq α]
    (X : Finset α) (a b : α → ℝ) :
    ∑ Z ∈ X.powerset, (∏ u ∈ X \ Z, a u) * (∏ z ∈ Z, b z) = ∏ u ∈ X, (a u + b u) := by
  have hcomm : ∏ u ∈ X, (a u + b u) = ∏ u ∈ X, (b u + a u) :=
    Finset.prod_congr rfl fun u _ => add_comm _ _
  rw [hcomm, Finset.prod_add]
  refine Finset.sum_congr rfl fun Z _ => mul_comm _ _

/-- Master identity pushing a sum over `(Z, ζ)` back to `(η, Z ⊆ holes η)`. -/
lemma sum_cutVec_norm_sq_mul (s : SignRule V) (η_c η'_c : V → ℝ) (φ : TJConf V → ℂ)
    (G : Finset V → TJConf V → ℝ) :
    ∑ Z : Finset V, ∑ ζ : TJConf V, ‖cutVec s η_c η'_c φ Z ζ‖ ^ 2 * G Z ζ =
      ∑ η : TJConf V, ‖φ η‖ ^ 2 *
        ∑ Z ∈ (holes η).powerset,
          (∏ u ∈ holes η \ Z, η_c u ^ 2) * (∏ z ∈ Z, η'_c z ^ 2) * G Z (fillUp Z η) := by
  simp_rw [norm_sq_cutVec]
  -- Swap `∑ Z, ∑ ζ` and restrict `ζ` to `∀ z ∈ Z, ζ z = some 0`, then reindex by `η = unfill Z ζ`
  have hinner : ∀ Z : Finset V,
      (∑ ζ : TJConf V, (if ∀ z ∈ Z, ζ z = some 0 then
          (∏ u ∈ holes ζ, η_c u ^ 2) * (∏ z ∈ Z, η'_c z ^ 2) * ‖φ (unfill Z ζ)‖ ^ 2 else 0) *
          G Z ζ) =
      ∑ η : TJConf V, if Z ⊆ holes η then
        ‖φ η‖ ^ 2 * ((∏ u ∈ holes η \ Z, η_c u ^ 2) * (∏ z ∈ Z, η'_c z ^ 2) * G Z (fillUp Z η))
      else 0 := by
    intro Z
    have hpull : (∑ ζ : TJConf V, (if ∀ z ∈ Z, ζ z = some 0 then
          (∏ u ∈ holes ζ, η_c u ^ 2) * (∏ z ∈ Z, η'_c z ^ 2) * ‖φ (unfill Z ζ)‖ ^ 2 else 0) *
          G Z ζ) =
        ∑ ζ ∈ Finset.univ.filter (fun ζ => ∀ z ∈ Z, ζ z = some 0),
          ((∏ u ∈ holes ζ, η_c u ^ 2) * (∏ z ∈ Z, η'_c z ^ 2) * ‖φ (unfill Z ζ)‖ ^ 2) * G Z ζ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ζ _ => by split_ifs <;> ring
    rw [hpull, ← Finset.sum_filter (p := fun η => Z ⊆ holes η)]
    refine Finset.sum_bij (fun ζ _ => unfill Z ζ) ?_ ?_ ?_ ?_
    · intro ζ hζ
      rw [Finset.mem_filter] at hζ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [holes_unfill hζ.2]
      exact Finset.subset_union_right
    · intro ζ₁ hζ₁ ζ₂ hζ₂ heq
      rw [Finset.mem_filter] at hζ₁ hζ₂
      rw [← fillUp_unfill hζ₁.2, ← fillUp_unfill hζ₂.2, heq]
    · intro η hη
      rw [Finset.mem_filter] at hη
      refine ⟨fillUp Z η, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz => by simp [fillUp, hz]⟩,
        unfill_fillUp hη.2⟩
    · intro ζ hζ
      rw [Finset.mem_filter] at hζ
      have hsub : holes (unfill Z ζ) \ Z = holes ζ := by
        rw [holes_unfill hζ.2, Finset.union_sdiff_cancel_right (disjoint_holes_of_valid hζ.2)]
      rw [hsub, fillUp_unfill hζ.2]
      ring
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun Z _ => rfl
  ext Z; simp [Finset.mem_powerset]

lemma sum_nsq_cutVec (s : SignRule V) (η_c η'_c : V → ℝ)
    (hη : ∀ x, η_c x ^ 2 + η'_c x ^ 2 = 1) (φ : TJConf V → ℂ) :
    ∑ Z : Finset V, nsq (cutVec s η_c η'_c φ Z) = nsq φ := by
  have h := sum_cutVec_norm_sq_mul s η_c η'_c φ (fun _ _ => 1)
  simp only [mul_one] at h
  unfold nsq
  rw [h]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [sum_powerset_prod_sdiff_mul_prod, Finset.prod_eq_one (fun x _ => hη x), mul_one]

lemma sum_dropped_holes_cutVec (s : SignRule V) (η_c η'_c : V → ℝ)
    (hη : ∀ x, η_c x ^ 2 + η'_c x ^ 2 = 1) (φ : TJConf V → ℂ) :
    ∑ Z : Finset V, ∑ ζ : TJConf V, ‖cutVec s η_c η'_c φ Z ζ‖ ^ 2 * (Z.card : ℝ) =
      ∑ η : TJConf V, ‖φ η‖ ^ 2 * ∑ x ∈ holes η, η'_c x ^ 2 := by
  rw [sum_cutVec_norm_sq_mul s η_c η'_c φ (fun Z _ => (Z.card : ℝ))]
  refine Finset.sum_congr rfl fun η _ => ?_
  congr 1
  have hcard : ∀ Z ∈ (holes η).powerset,
      (Z.card : ℝ) = ∑ x ∈ holes η, if x ∈ Z then (1 : ℝ) else 0 := by
    intro Z hZ
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hZ)]
  have hrewrite' :
      ∑ Z ∈ (holes η).powerset, (∏ u ∈ holes η \ Z, η_c u ^ 2) * (∏ z ∈ Z, η'_c z ^ 2) * (Z.card : ℝ) =
      ∑ x ∈ holes η, η'_c x ^ 2 := by
    calc ∑ Z ∈ (holes η).powerset, (∏ u ∈ holes η \ Z, η_c u ^ 2) * (∏ z ∈ Z, η'_c z ^ 2) * (Z.card : ℝ)
        = ∑ Z ∈ (holes η).powerset, ∑ x ∈ holes η,
            if x ∈ Z then (∏ u ∈ holes η \ Z, η_c u ^ 2) * (∏ z ∈ Z, η'_c z ^ 2) else 0 := by
          refine Finset.sum_congr rfl fun Z hZ => ?_
          rw [hcard Z hZ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      _ = ∑ x ∈ holes η, ∑ Z ∈ (holes η).powerset,
            if x ∈ Z then (∏ u ∈ holes η \ Z, η_c u ^ 2) * (∏ z ∈ Z, η'_c z ^ 2) else 0 :=
          Finset.sum_comm
      _ = ∑ x ∈ holes η, η'_c x ^ 2 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [← Finset.sum_filter]
          have hbij :
              (∑ Z ∈ (holes η).powerset.filter (fun Z => x ∈ Z),
                (∏ u ∈ holes η \ Z, η_c u ^ 2) * (∏ z ∈ Z, η'_c z ^ 2)) =
              ∑ Z' ∈ ((holes η).erase x).powerset,
                η'_c x ^ 2 * ((∏ u ∈ (holes η).erase x \ Z', η_c u ^ 2) * (∏ z ∈ Z', η'_c z ^ 2)) := by
            refine Finset.sum_bij (fun Z _ => Z.erase x) ?_ ?_ ?_ ?_
            · intro Z hZ
              rw [Finset.mem_filter, Finset.mem_powerset] at hZ
              rw [Finset.mem_powerset]
              exact Finset.erase_subset_erase x hZ.1
            · intro Z₁ hZ₁ Z₂ hZ₂ heq
              rw [Finset.mem_filter] at hZ₁ hZ₂
              rw [← Finset.insert_erase hZ₁.2, ← Finset.insert_erase hZ₂.2, heq]
            · intro Z' hZ'
              rw [Finset.mem_powerset] at hZ'
              have hxZ' : x ∉ Z' := fun h => (Finset.notMem_erase x (holes η)) (hZ' h)
              refine ⟨insert x Z', Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
                (Finset.insert_subset hx (hZ'.trans (Finset.erase_subset x _))),
                Finset.mem_insert_self x Z'⟩, Finset.erase_insert hxZ'⟩
            · intro Z hZ
              rw [Finset.mem_filter] at hZ
              have hsdiff : (holes η).erase x \ Z.erase x = holes η \ Z := by
                ext u; simp only [Finset.mem_sdiff, Finset.mem_erase]
                by_cases hux : u = x
                · subst hux; simp [hZ.2]
                · simp [hux]
              rw [hsdiff, ← Finset.mul_prod_erase Z (fun z => η'_c z ^ 2) hZ.2]
              ring
          rw [hbij, ← Finset.mul_sum, sum_powerset_prod_sdiff_mul_prod,
            Finset.prod_eq_one (fun u _ => hη u), mul_one]
  exact hrewrite'

lemma sum_siteWt_cutVec (s : SignRule V) (η_c η'_c : V → ℝ)
    (hη : ∀ x, η_c x ^ 2 + η'_c x ^ 2 = 1) (φ : TJConf V → ℂ) (x : V) :
    ∑ Z : Finset V, siteWt (cutVec s η_c η'_c φ Z) x = η_c x ^ 2 * siteWt φ x := by
  have h := sum_cutVec_norm_sq_mul s η_c η'_c φ (fun _ ζ => if ζ x = none then (1 : ℝ) else 0)
  have hlhs : ∑ Z : Finset V, siteWt (cutVec s η_c η'_c φ Z) x =
      ∑ Z : Finset V, ∑ ζ : TJConf V, ‖cutVec s η_c η'_c φ Z ζ‖ ^ 2 *
        (if ζ x = none then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun Z _ => Finset.sum_congr rfl fun ζ _ => ?_
    split_ifs <;> ring
  rw [hlhs, h]
  unfold siteWt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases hx : η x = none
  · rw [ite_eq_left hx]
    have hxh : x ∈ holes η := Exclusion.mem_holes.mpr hx
    have hinner :
        (∑ Z ∈ (holes η).powerset, (∏ u ∈ holes η \ Z, η_c u ^ 2) * (∏ z ∈ Z, η'_c z ^ 2) *
          if fillUp Z η x = none then (1 : ℝ) else 0) = η_c x ^ 2 := by
      have hite : ∀ Z ∈ (holes η).powerset,
          (if fillUp Z η x = none then (1 : ℝ) else 0) = if x ∉ Z then (1 : ℝ) else 0 := by
        intro Z _
        unfold fillUp
        by_cases hxZ : x ∈ Z <;> simp [hxZ, hx]
      calc ∑ Z ∈ (holes η).powerset, (∏ u ∈ holes η \ Z, η_c u ^ 2) * (∏ z ∈ Z, η'_c z ^ 2) *
            (if fillUp Z η x = none then (1 : ℝ) else 0)
          = ∑ Z ∈ (holes η).powerset.filter (fun Z => x ∉ Z),
              (∏ u ∈ holes η \ Z, η_c u ^ 2) * (∏ z ∈ Z, η'_c z ^ 2) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun Z hZ => ?_
            rw [hite Z hZ]; split_ifs <;> ring
        _ = ∑ Z ∈ ((holes η).erase x).powerset,
              η_c x ^ 2 * ((∏ u ∈ (holes η).erase x \ Z, η_c u ^ 2) * (∏ z ∈ Z, η'_c z ^ 2)) := by
            refine Finset.sum_congr ?_ fun Z hZ => ?_
            · ext Z; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
            · rw [Finset.mem_powerset] at hZ
              have hxZ : x ∉ Z := fun h => (Finset.notMem_erase x _) (hZ h)
              have hxmem : x ∈ holes η \ Z := Finset.mem_sdiff.mpr ⟨hxh, hxZ⟩
              have hsdiff : (holes η \ Z).erase x = (holes η).erase x \ Z := by
                ext u; simp only [Finset.mem_erase, Finset.mem_sdiff]; tauto
              rw [← Finset.mul_prod_erase (holes η \ Z) (fun u => η_c u ^ 2) hxmem, hsdiff]
              ring
        _ = η_c x ^ 2 * ∏ u ∈ (holes η).erase x, (η_c u ^ 2 + η'_c u ^ 2) := by
            rw [← Finset.mul_sum, sum_powerset_prod_sdiff_mul_prod]
        _ = η_c x ^ 2 := by rw [Finset.prod_eq_one (fun u _ => hη u), mul_one]
    rw [hinner]; ring
  · rw [ite_eq_right hx, mul_zero]
    have h0 : ∀ Z ∈ (holes η).powerset, fillUp Z η x ≠ none := by
      intro Z _
      unfold fillUp
      by_cases hxZ : x ∈ Z <;> simp [hxZ, hx]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun Z hZ => ?_)
    rw [ite_eq_right (h0 Z hZ), mul_zero]

lemma edgeHop_symm (s : SignRule V) (φ : TJConf V → ℂ) (x y : V) :
    edgeHop s φ y x = edgeHop s φ x y := by
  unfold edgeHop
  rw [← (Exclusion.swapEquiv x y).sum_comp]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp only [Exclusion.swapEquiv, Equiv.coe_fn_mk, swapAt_left, swapAt_right, swapAt_swapAt]
  by_cases h : η x = none ∧ η y ≠ none
  · rw [ite_eq_left h, ite_eq_left h, swapAt_comm y x, swapAt_swapAt, holeSign_swapAt s h.1 h.2,
      real_inner_comm]
  · rw [ite_eq_right h, ite_eq_right h]

lemma sum_edgeHop_cutVec (s : SignRule V) (η_c η'_c : V → ℝ)
    (hη : ∀ x, η_c x ^ 2 + η'_c x ^ 2 = 1) (φ : TJConf V → ℂ) {x y : V} (hxy : x ≠ y) :
    ∑ Z : Finset V, edgeHop s (cutVec s η_c η'_c φ Z) x y =
      η_c x * η_c y * edgeHop s φ x y := by
  -- For fixed `Z`, reindex `ζ` to `η = unfill Z ζ`
  have hZ_eq : ∀ Z : Finset V,
      edgeHop s (cutVec s η_c η'_c φ Z) x y =
        ∑ η : TJConf V,
          if Z ⊆ (holes η).erase x ∧ η x = none ∧ η y ≠ none then
            η_c x * η_c y *
              ((∏ u ∈ (holes η).erase x \ Z, η_c u ^ 2) * (∏ z ∈ Z, η'_c z ^ 2)) *
              (holeSign s x y η * ⟪φ (swapAt x y η), φ η⟫_ℝ)
          else 0 := by
    intro Z
    unfold edgeHop
    have hfilt : (∑ ζ : TJConf V, if ζ x = none ∧ ζ y ≠ none then
          holeSign s x y ζ * ⟪cutVec s η_c η'_c φ Z (swapAt x y ζ), cutVec s η_c η'_c φ Z ζ⟫_ℝ
        else 0) =
        ∑ ζ ∈ Finset.univ.filter (fun ζ =>
            (∀ z ∈ Z, ζ z = some 0) ∧ x ∉ Z ∧ y ∉ Z ∧ ζ x = none ∧ ζ y ≠ none),
          holeSign s x y ζ * ⟪cutVec s η_c η'_c φ Z (swapAt x y ζ), cutVec s η_c η'_c φ Z ζ⟫_ℝ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ζ _ => ?_
      by_cases hcond : (∀ z ∈ Z, ζ z = some 0) ∧ x ∉ Z ∧ y ∉ Z ∧ ζ x = none ∧ ζ y ≠ none
      · rw [ite_eq_left hcond, ite_eq_left ⟨hcond.2.2.2.1, hcond.2.2.2.2⟩]
      · rw [ite_eq_right hcond]
        by_cases hxyζ : ζ x = none ∧ ζ y ≠ none
        · rw [ite_eq_left hxyζ]
          by_cases hZ : ∀ z ∈ Z, ζ z = some 0
          · have hxZ : x ∉ Z := fun hx => by
              have := hZ x hx; rw [hxyζ.1] at this; simp at this
            have hyZ : y ∈ Z := by tauto
            have hsw0 : cutVec s η_c η'_c φ Z (swapAt x y ζ) = 0 := by
              unfold cutVec
              refine ite_eq_right fun hZsw => ?_
              have := hZsw y hyZ
              rw [swapAt_right, hxyζ.1] at this; simp at this
            simp [hsw0]
          · have hcur0 : cutVec s η_c η'_c φ Z ζ = 0 := by unfold cutVec; exact ite_eq_right hZ
            simp [hcur0]
        · rw [ite_eq_right hxyζ]
    rw [hfilt, ← Finset.sum_filter]
    refine Finset.sum_bij (fun ζ _ => unfill Z ζ) ?_ ?_ ?_ ?_
    · intro ζ hζ
      rw [Finset.mem_filter] at hζ ⊢
      rcases hζ.2 with ⟨hZ, hxZ, hyZ, hx0, hy0⟩
      refine ⟨Finset.mem_univ _, ?_, by simp [unfill, hxZ, hx0], by simp [unfill, hyZ, hy0]⟩
      intro z hz
      rw [Finset.mem_erase, Exclusion.mem_holes]
      exact ⟨fun hzx => hxZ (hzx ▸ hz), by simp [unfill, hz]⟩
    · intro ζ₁ hζ₁ ζ₂ hζ₂ heq
      rw [Finset.mem_filter] at hζ₁ hζ₂
      rw [← fillUp_unfill hζ₁.2.1, ← fillUp_unfill hζ₂.2.1, heq]
    · intro η hη
      rw [Finset.mem_filter] at hη
      rcases hη.2 with ⟨hZsub, hx0, hy0⟩
      have hxZ : x ∉ Z := fun h => (Finset.notMem_erase x _) (hZsub h)
      have hyZ : y ∉ Z := fun h => hy0 (Exclusion.mem_holes.mp (Finset.mem_of_mem_erase (hZsub h)))
      have hZholes : Z ⊆ holes η := hZsub.trans (Finset.erase_subset x _)
      refine ⟨fillUp Z η, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun z hz => by simp [fillUp, hz], hxZ, hyZ,
        by simp [fillUp, hxZ, hx0], by simp [fillUp, hyZ, hy0]⟩, unfill_fillUp hZholes⟩
    · intro ζ hζ
      rw [Finset.mem_filter] at hζ
      rcases hζ.2 with ⟨hZ, hxZ, hyZ, hx0, hy0⟩
      have hZsw : ∀ z ∈ Z, swapAt x y ζ z = some 0 := fun z hz => by
        rw [swapAt_of_ne (fun (h : z = x) => hxZ (h ▸ hz)) (fun (h : z = y) => hyZ (h ▸ hz))]
        exact hZ z hz
      have hsw_holes : holes (swapAt x y ζ) = insert y ((holes ζ).erase x) := by
        ext v
        simp only [Exclusion.mem_holes, Finset.mem_insert, Finset.mem_erase]
        by_cases hvx : v = x
        · subst hvx; simp [swapAt_left, hy0, hxy]
        · by_cases hvy : v = y
          · subst hvy; simp [swapAt_right, hx0]
          · simp [swapAt_of_ne hvx hvy, hvx, hvy]
      have hxh : x ∈ holes ζ := Exclusion.mem_holes.mpr hx0
      have hyh : y ∉ holes ζ := fun h => hy0 (Exclusion.mem_holes.mp h)
      have hprod_cur : (∏ u ∈ holes ζ, η_c u) = η_c x * ∏ u ∈ (holes ζ).erase x, η_c u :=
        (Finset.mul_prod_erase (holes ζ) η_c hxh).symm
      have hprod_sw : (∏ u ∈ holes (swapAt x y ζ), η_c u) =
          η_c y * ∏ u ∈ (holes ζ).erase x, η_c u := by
        rw [hsw_holes, Finset.prod_insert (by simp [hyh])]
      have herase_eq : (holes (unfill Z ζ)).erase x \ Z = (holes ζ).erase x := by
        rw [holes_unfill hZ]
        ext u
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_union]
        have hdisj := disjoint_holes_of_valid hZ
        constructor
        · rintro ⟨⟨hux, hu | hu⟩, huZ⟩
          · exact ⟨hux, hu⟩
          · exact absurd hu huZ
        · rintro ⟨hux, hu⟩
          exact ⟨⟨hux, Or.inl hu⟩, Finset.disjoint_left.mp hdisj hu⟩
      unfold cutVec
      rw [ite_eq_left hZsw, ite_eq_left hZ, unfill_swapAt hxZ hyZ ζ]
      simp only [← Complex.real_smul]
      rw [real_inner_smul_left, real_inner_smul_right, hprod_sw, hprod_cur, herase_eq]
      have hcsign := cutSign_swapAt_hop s hZ hx0 hy0 hyZ
      have hcsq := cutSign_mul_self s Z ζ
      have hpsq : (∏ u ∈ (holes ζ).erase x, η_c u) * (∏ u ∈ (holes ζ).erase x, η_c u) =
          ∏ u ∈ (holes ζ).erase x, η_c u ^ 2 := by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun u _ => by ring
      have hzsq : (∏ z ∈ Z, η'_c z) * (∏ z ∈ Z, η'_c z) = ∏ z ∈ Z, η'_c z ^ 2 := by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun z _ => by ring
      have hsign_prod : holeSign s x y ζ * (cutSign s Z (swapAt x y ζ) * cutSign s Z ζ) =
          holeSign s x y (unfill Z ζ) := by
        calc holeSign s x y ζ * (cutSign s Z (swapAt x y ζ) * cutSign s Z ζ)
            = (cutSign s Z (swapAt x y ζ) * holeSign s x y ζ) * cutSign s Z ζ := by ring
          _ = (cutSign s Z ζ * holeSign s x y (unfill Z ζ)) * cutSign s Z ζ := by rw [hcsign]
          _ = (cutSign s Z ζ * cutSign s Z ζ) * holeSign s x y (unfill Z ζ) := by ring
          _ = holeSign s x y (unfill Z ζ) := by rw [hcsq, one_mul]
      calc holeSign s x y ζ *
            (cutSign s Z (swapAt x y ζ) * (η_c y * ∏ u ∈ (holes ζ).erase x, η_c u) *
                (∏ z ∈ Z, η'_c z) *
              (cutSign s Z ζ * (η_c x * ∏ u ∈ (holes ζ).erase x, η_c u) * (∏ z ∈ Z, η'_c z) *
                ⟪φ (swapAt x y (unfill Z ζ)), φ (unfill Z ζ)⟫_ℝ))
          = (holeSign s x y ζ * (cutSign s Z (swapAt x y ζ) * cutSign s Z ζ)) *
              (η_c x * η_c y) *
              (((∏ u ∈ (holes ζ).erase x, η_c u) * (∏ u ∈ (holes ζ).erase x, η_c u)) *
                ((∏ z ∈ Z, η'_c z) * (∏ z ∈ Z, η'_c z))) *
              ⟪φ (swapAt x y (unfill Z ζ)), φ (unfill Z ζ)⟫_ℝ := by ring
        _ = η_c x * η_c y *
              ((∏ u ∈ (holes ζ).erase x, η_c u ^ 2) * (∏ z ∈ Z, η'_c z ^ 2)) *
              (holeSign s x y (unfill Z ζ) * ⟪φ (swapAt x y (unfill Z ζ)), φ (unfill Z ζ)⟫_ℝ) := by
            rw [hsign_prod, hpsq, hzsq]; ring
  simp_rw [hZ_eq]
  rw [Finset.sum_comm]
  unfold edgeHop
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases hxyη : η x = none ∧ η y ≠ none
  · rw [ite_eq_left hxyη]
    have hfilt : (∑ Z : Finset V,
        if Z ⊆ (holes η).erase x ∧ η x = none ∧ η y ≠ none then
          η_c x * η_c y *
            ((∏ u ∈ (holes η).erase x \ Z, η_c u ^ 2) * (∏ z ∈ Z, η'_c z ^ 2)) *
            (holeSign s x y η * ⟪φ (swapAt x y η), φ η⟫_ℝ)
        else 0) =
        ∑ Z ∈ ((holes η).erase x).powerset,
          (η_c x * η_c y * (holeSign s x y η * ⟪φ (swapAt x y η), φ η⟫_ℝ)) *
            ((∏ u ∈ (holes η).erase x \ Z, η_c u ^ 2) * (∏ z ∈ Z, η'_c z ^ 2)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun Z _ => by ring
      ext Z; simp [Finset.mem_powerset, hxyη]
    rw [hfilt, ← Finset.mul_sum, sum_powerset_prod_sdiff_mul_prod,
      Finset.prod_eq_one (fun u _ => hη u), mul_one]
  · rw [ite_eq_right hxyη, mul_zero]
    exact Finset.sum_eq_zero fun Z _ => ite_eq_right fun h => hxyη ⟨h.2.1, h.2.2⟩

lemma edgeHop_le_half_edgeWt (s : SignRule V) (φ : TJConf V → ℂ) (x y : V) :
    edgeHop s φ x y ≤ (1 / 2) * (edgeWt φ x y + edgeWt φ y x) := by
  rw [← edgeWt_swap φ x y]
  unfold edgeHop edgeWt
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun η _ => ?_
  by_cases h : η x = none ∧ η y ≠ none
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
    have habs : |holeSign s x y η| = 1 := by
      have hsq : |holeSign s x y η| ^ 2 = 1 := by rw [sq_abs, sq]; exact Exclusion.holeSign_mul_self s x y η
      nlinarith [abs_nonneg (holeSign s x y η)]
    have hcs := abs_real_inner_le_norm (φ (swapAt x y η)) (φ η)
    have h1 : holeSign s x y η * ⟪φ (swapAt x y η), φ η⟫_ℝ ≤
        ‖φ (swapAt x y η)‖ * ‖φ η‖ := by
      calc holeSign s x y η * ⟪φ (swapAt x y η), φ η⟫_ℝ
          ≤ |holeSign s x y η * ⟪φ (swapAt x y η), φ η⟫_ℝ| := le_abs_self _
        _ = |holeSign s x y η| * |⟪φ (swapAt x y η), φ η⟫_ℝ| := abs_mul _ _
        _ ≤ 1 * (‖φ (swapAt x y η)‖ * ‖φ η‖) := by rw [habs]; exact mul_le_mul_of_nonneg_left hcs zero_le_one
        _ = ‖φ (swapAt x y η)‖ * ‖φ η‖ := one_mul _
    nlinarith [sq_nonneg (‖φ (swapAt x y η)‖ - ‖φ η‖)]
  · simp [h]

lemma two_mul_eta'_edgeHop_le (s : SignRule V) (φ : TJConf V → ℂ) (a b : ℝ) (x y : V) :
    2 * a * b * edgeHop s φ x y ≤ a ^ 2 * edgeWt φ x y + b ^ 2 * edgeWt φ y x := by
  rw [← edgeWt_swap φ x y]
  unfold edgeHop edgeWt
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun η _ => ?_
  by_cases h : η x = none ∧ η y ≠ none
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
    have habs : |holeSign s x y η| = 1 := by
      have hsq : |holeSign s x y η| ^ 2 = 1 := by rw [sq_abs, sq]; exact Exclusion.holeSign_mul_self s x y η
      nlinarith [abs_nonneg (holeSign s x y η)]
    have hcs := abs_real_inner_le_norm (φ (swapAt x y η)) (φ η)
    have h1 : |a * b * (holeSign s x y η * ⟪φ (swapAt x y η), φ η⟫_ℝ)| ≤
        (|a| * ‖φ η‖) * (|b| * ‖φ (swapAt x y η)‖) := by
      rw [abs_mul, abs_mul, abs_mul, habs, one_mul]
      calc |a| * |b| * |⟪φ (swapAt x y η), φ η⟫_ℝ|
          ≤ |a| * |b| * (‖φ (swapAt x y η)‖ * ‖φ η‖) := by gcongr
        _ = (|a| * ‖φ η‖) * (|b| * ‖φ (swapAt x y η)‖) := by ring
    have h2 : 2 * a * b * (holeSign s x y η * ⟪φ (swapAt x y η), φ η⟫_ℝ) ≤
        2 * ((|a| * ‖φ η‖) * (|b| * ‖φ (swapAt x y η)‖)) := by
      have := le_abs_self (a * b * (holeSign s x y η * ⟪φ (swapAt x y η), φ η⟫_ℝ))
      linarith
    have hsq : (|a| * ‖φ η‖) ^ 2 + (|b| * ‖φ (swapAt x y η)‖) ^ 2 =
        a ^ 2 * ‖φ η‖ ^ 2 + b ^ 2 * ‖φ (swapAt x y η)‖ ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, sq_abs]
    nlinarith [sq_nonneg (|a| * ‖φ η‖ - |b| * ‖φ (swapAt x y η)‖)]
  · simp [h]

lemma edgeWt_le_siteWt (φ : TJConf V → ℂ) (x y : V) : edgeWt φ x y ≤ siteWt φ x := by
  unfold edgeWt siteWt
  refine Finset.sum_le_sum fun η _ => ?_
  by_cases hx : η x = none
  · by_cases hy : η y = none <;> simp [hx, hy]
  · simp [hx]

/-- **Step 3 (IMS kinetic bound on any graph `G`):** -/
theorem sum_kin_cutVec_le (s : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (η_c η'_c : V → ℝ) (hη : ∀ x, η_c x ^ 2 + η'_c x ^ 2 = 1) (φ : TJConf V → ℂ) :
    ∑ Z : Finset V, kin s G (cutVec s η_c η'_c φ Z) ≤
      kin s G φ +
        (1 / 2) * ∑ x : V, siteWt φ x *
          ∑ y : V, if G.Adj x y then ((η_c x - η_c y) ^ 2 + (η'_c x - η'_c y) ^ 2) else 0 := by
  -- Symmetrize `kin s G ψ = (1/2) ∑ x, ∑ y, if G.Adj x y then (ordCost x y + ordCost y x) else 0`
  have hkin_symm : ∀ ψ : TJConf V → ℂ,
      2 * kin s G ψ =
        ∑ x : V, ∑ y : V, if G.Adj x y then (ordCost s x y ψ + ordCost s y x ψ) else 0 := by
    intro ψ
    unfold kin
    have hswap : (∑ x : V, ∑ y : V, if G.Adj x y then ordCost s y x ψ else 0) =
        ∑ x : V, ∑ y : V, if G.Adj x y then ordCost s x y ψ else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases h : G.Adj y x
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]
    have hadd : (∑ x : V, ∑ y : V, if G.Adj x y then (ordCost s x y ψ + ordCost s y x ψ) else 0) =
        (∑ x : V, ∑ y : V, if G.Adj x y then ordCost s x y ψ else 0) +
        (∑ x : V, ∑ y : V, if G.Adj x y then ordCost s y x ψ else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    rw [hadd, hswap]; ring
  -- Bond-wise inequality for any `x ≠ y`
  have hbond : ∀ x y : V, x ≠ y →
      ∑ Z : Finset V, (ordCost s x y (cutVec s η_c η'_c φ Z) + ordCost s y x (cutVec s η_c η'_c φ Z)) ≤
        (ordCost s x y φ + ordCost s y x φ) +
          (1 / 2) * ((η_c x - η_c y) ^ 2 + (η'_c x - η'_c y) ^ 2) * (siteWt φ x + siteWt φ y) := by
    intro x y hxy
    have hexp : ∀ ψ : TJConf V → ℂ,
        ordCost s x y ψ + ordCost s y x ψ = siteWt ψ x + siteWt ψ y - 2 * edgeHop s ψ x y := by
      intro ψ
      rw [ordCost_expand s x y ψ, ordCost_expand s y x ψ, edgeHop_symm s ψ x y]
      ring
    simp_rw [hexp]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_siteWt_cutVec s η_c η'_c hη φ x, sum_siteWt_cutVec s η_c η'_c hη φ y,
      sum_edgeHop_cutVec s η_c η'_c hη φ hxy]
    have hηx := hη x
    have hηy := hη y
    have hηx1 : η_c x ^ 2 ≤ 1 := by nlinarith [sq_nonneg (η'_c x)]
    have hηy1 : η_c y ^ 2 ≤ 1 := by nlinarith [sq_nonneg (η'_c y)]
    have hswx : edgeWt φ x y ≤ siteWt φ x := edgeWt_le_siteWt φ x y
    have hswy : edgeWt φ y x ≤ siteWt φ y := edgeWt_le_siteWt φ y x
    have hgap : 0 ≤ η'_c x ^ 2 * (siteWt φ x - edgeWt φ x y) +
        η'_c y ^ 2 * (siteWt φ y - edgeWt φ y x) := by
      have h1 : 0 ≤ siteWt φ x - edgeWt φ x y := sub_nonneg.mpr hswx
      have h2 : 0 ≤ siteWt φ y - edgeWt φ y x := sub_nonneg.mpr hswy
      nlinarith [sq_nonneg (η'_c x), sq_nonneg (η'_c y)]
    have hη'hop := two_mul_eta'_edgeHop_le s φ (η'_c x) (η'_c y) x y
    have hhop_le := edgeHop_le_half_edgeWt s φ x y
    have hgrad_nn : 0 ≤ (η_c x - η_c y) ^ 2 + (η'_c x - η'_c y) ^ 2 := by positivity
    have hgrad_eq : 2 * (1 - η_c x * η_c y - η'_c x * η'_c y) =
        (η_c x - η_c y) ^ 2 + (η'_c x - η'_c y) ^ 2 := by nlinarith
    have hgrad_mul : ((η_c x - η_c y) ^ 2 + (η'_c x - η'_c y) ^ 2) * edgeHop s φ x y =
        2 * (1 - η_c x * η_c y - η'_c x * η'_c y) * edgeHop s φ x y := by rw [hgrad_eq]
    have h1 : η_c x ^ 2 * siteWt φ x + η_c y ^ 2 * siteWt φ y - 2 * (η_c x * η_c y * edgeHop s φ x y) ≤
        siteWt φ x + siteWt φ y - 2 * edgeHop s φ x y +
          ((η_c x - η_c y) ^ 2 + (η'_c x - η'_c y) ^ 2) * edgeHop s φ x y := by
      rw [hgrad_mul]
      have hx_sub : (1 - η_c x ^ 2) * siteWt φ x = η'_c x ^ 2 * siteWt φ x := by
        linear_combination -siteWt φ x * hηx
      have hy_sub : (1 - η_c y ^ 2) * siteWt φ y = η'_c y ^ 2 * siteWt φ y := by
        linear_combination -siteWt φ y * hηy
      linarith
    have h2 : ((η_c x - η_c y) ^ 2 + (η'_c x - η'_c y) ^ 2) * edgeHop s φ x y ≤
        (1 / 2) * ((η_c x - η_c y) ^ 2 + (η'_c x - η'_c y) ^ 2) * (siteWt φ x + siteWt φ y) := by
      have h3 : edgeHop s φ x y ≤ (1 / 2) * (siteWt φ x + siteWt φ y) := by linarith
      nlinarith
    linarith
  have h2lhs : 2 * ∑ Z : Finset V, kin s G (cutVec s η_c η'_c φ Z) =
      ∑ x : V, ∑ y : V, if G.Adj x y then
        ∑ Z : Finset V, (ordCost s x y (cutVec s η_c η'_c φ Z) +
          ordCost s y x (cutVec s η_c η'_c φ Z))
      else 0 := by
    rw [Finset.mul_sum]
    simp_rw [hkin_symm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hadj : G.Adj x y
    · simp [hadj]
    · simp [hadj]
  have h2le : 2 * ∑ Z : Finset V, kin s G (cutVec s η_c η'_c φ Z) ≤
      2 * kin s G φ +
        (1 / 2) * ∑ x : V, ∑ y : V, if G.Adj x y then
          ((η_c x - η_c y) ^ 2 + (η'_c x - η'_c y) ^ 2) * (siteWt φ x + siteWt φ y)
        else 0 := by
    rw [h2lhs, hkin_symm, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hadj : G.Adj x y
    · rw [ite_eq_left hadj, ite_eq_left hadj, ite_eq_left hadj]
      have := hbond x y (G.ne_of_adj hadj)
      linarith
    · simp [hadj]
  have hsymm_err :
      (∑ x : V, ∑ y : V, if G.Adj x y then
        ((η_c x - η_c y) ^ 2 + (η'_c x - η'_c y) ^ 2) * (siteWt φ x + siteWt φ y) else 0) =
      2 * ∑ x : V, siteWt φ x *
        ∑ y : V, if G.Adj x y then ((η_c x - η_c y) ^ 2 + (η'_c x - η'_c y) ^ 2) else 0 := by
    have hsplit : ∀ x y : V,
        (if G.Adj x y then ((η_c x - η_c y) ^ 2 + (η'_c x - η'_c y) ^ 2) * (siteWt φ x + siteWt φ y)
          else 0) =
        (if G.Adj x y then ((η_c x - η_c y) ^ 2 + (η'_c x - η'_c y) ^ 2) * siteWt φ x else 0) +
        (if G.Adj x y then ((η_c x - η_c y) ^ 2 + (η'_c x - η'_c y) ^ 2) * siteWt φ y else 0) := by
      intro x y; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hsecond :
        (∑ x : V, ∑ y : V, if G.Adj x y then
            ((η_c x - η_c y) ^ 2 + (η'_c x - η'_c y) ^ 2) * siteWt φ y else 0) =
        ∑ x : V, ∑ y : V, if G.Adj x y then
            ((η_c x - η_c y) ^ 2 + (η'_c x - η'_c y) ^ 2) * siteWt φ x else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hadj : G.Adj y x
      · rw [ite_eq_left hadj, ite_eq_left hadj.symm]; ring
      · rw [ite_eq_right hadj, ite_eq_right fun h => hadj h.symm]
    rw [hsecond, ← two_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  rw [hsymm_err] at h2le
  linarith

/-- **Step 4 (Exchange monotonicity):** Replacing holes by fixed spins only increases `sngl x y`. -/
lemma sum_sngl_cutVec_ge (s : SignRule V) (η_c η'_c : V → ℝ)
    (hη : ∀ x, η_c x ^ 2 + η'_c x ^ 2 = 1) (φ : TJConf V → ℂ) (x y : V) :
    sngl x y φ ≤ ∑ Z : Finset V, sngl x y (cutVec s η_c η'_c φ Z) := by
  -- Drop `Z` containing `x` or `y` (nonnegative summands), then reindex `ζ ↦ unfill Z ζ`
  have hZ_ge : ∀ Z : Finset V,
      (∑ η : TJConf V,
        if Z ⊆ holes η ∧ η x ≠ none ∧ η y ≠ none then
          ((∏ u ∈ holes η \ Z, η_c u ^ 2) * (∏ z ∈ Z, η'_c z ^ 2)) *
            (‖φ (swapAt x y η) - φ η‖ ^ 2 / 4)
        else 0) ≤ sngl x y (cutVec s η_c η'_c φ Z) := by
    intro Z
    unfold sngl
    have hsub : (∑ ζ ∈ Finset.univ.filter (fun ζ =>
        (∀ z ∈ Z, ζ z = some 0) ∧ x ∉ Z ∧ y ∉ Z ∧ ζ x ≠ none ∧ ζ y ≠ none),
        ‖cutVec s η_c η'_c φ Z (swapAt x y ζ) - cutVec s η_c η'_c φ Z ζ‖ ^ 2 / 4) ≤
      ∑ ζ : TJConf V, if ζ x ≠ none ∧ ζ y ≠ none then
        ‖cutVec s η_c η'_c φ Z (swapAt x y ζ) - cutVec s η_c η'_c φ Z ζ‖ ^ 2 / 4 else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun ζ _ => ?_
      by_cases hcond : (∀ z ∈ Z, ζ z = some 0) ∧ x ∉ Z ∧ y ∉ Z ∧ ζ x ≠ none ∧ ζ y ≠ none
      · rw [ite_eq_left hcond, ite_eq_left ⟨hcond.2.2.2.1, hcond.2.2.2.2⟩]
      · rw [ite_eq_right hcond]; split_ifs <;> positivity
    refine le_trans (le_of_eq ?_) hsub
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun η _ => fillUp Z η) ?_ ?_ ?_ ?_
    · intro η hη
      rw [Finset.mem_filter] at hη ⊢
      rcases hη.2 with ⟨hZsub, hx0, hy0⟩
      have hxZ : x ∉ Z := fun h => hx0 (Exclusion.mem_holes.mp (hZsub h))
      have hyZ : y ∉ Z := fun h => hy0 (Exclusion.mem_holes.mp (hZsub h))
      exact ⟨Finset.mem_univ _, fun z hz => by simp [fillUp, hz], hxZ, hyZ,
        by simp [fillUp, hxZ, hx0], by simp [fillUp, hyZ, hy0]⟩
    · intro η₁ hη₁ η₂ hη₂ heq
      rw [Finset.mem_filter] at hη₁ hη₂
      rw [← unfill_fillUp hη₁.2.1, ← unfill_fillUp hη₂.2.1, heq]
    · intro ζ hζ
      rw [Finset.mem_filter] at hζ
      rcases hζ.2 with ⟨hZ, hxZ, hyZ, hx0, hy0⟩
      refine ⟨unfill Z ζ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [holes_unfill hZ]; exact Finset.subset_union_right,
        by simp [unfill, hxZ, hx0], by simp [unfill, hyZ, hy0]⟩, fillUp_unfill hZ⟩
    · intro η hη
      rw [Finset.mem_filter] at hη
      rcases hη.2 with ⟨hZsub, hx0, hy0⟩
      have hxZ : x ∉ Z := fun h => hx0 (Exclusion.mem_holes.mp (hZsub h))
      have hyZ : y ∉ Z := fun h => hy0 (Exclusion.mem_holes.mp (hZsub h))
      set ζ := fillUp Z η
      have hZζ : ∀ z ∈ Z, ζ z = some 0 := fun z hz => by simp [ζ, fillUp, hz]
      have hZsw : ∀ z ∈ Z, swapAt x y ζ z = some 0 := fun z hz => by
        rw [swapAt_of_ne (fun (h : z = x) => hxZ (h ▸ hz)) (fun (h : z = y) => hyZ (h ▸ hz))]
        exact hZζ z hz
      have hxζ : ζ x ≠ none := by simp [ζ, fillUp, hxZ, hx0]
      have hyζ : ζ y ≠ none := by simp [ζ, fillUp, hyZ, hy0]
      have hholes_sw : holes (swapAt x y ζ) = holes ζ := holes_swapAt hxζ hyζ
      have hcsign_sw : cutSign s Z (swapAt x y ζ) = cutSign s Z ζ := by
        unfold cutSign; rw [hholes_sw]
      have hunfill_sw : unfill Z (swapAt x y ζ) = swapAt x y η := by
        rw [unfill_swapAt hxZ hyZ ζ, unfill_fillUp hZsub]
      unfold cutVec
      rw [ite_eq_left hZsw, ite_eq_left hZζ, hholes_sw, hcsign_sw, hunfill_sw,
        unfill_fillUp hZsub, ← mul_sub, norm_mul, Complex.norm_real, mul_pow,
        Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, ← sq_abs (cutSign s Z ζ),
        cutSign_abs, one_pow, one_mul, Finset.prod_pow, Finset.prod_pow, holes_fillUp]
      ring
  refine le_trans ?_ (Finset.sum_le_sum fun Z _ => hZ_ge Z)
  rw [Finset.sum_comm]
  unfold sngl
  refine le_of_eq (Finset.sum_congr rfl fun η _ => ?_)
  by_cases hxyη : η x ≠ none ∧ η y ≠ none
  · rw [ite_eq_left hxyη]
    have hfilt : (∑ Z : Finset V,
        if Z ⊆ holes η ∧ η x ≠ none ∧ η y ≠ none then
          ((∏ u ∈ holes η \ Z, η_c u ^ 2) * (∏ z ∈ Z, η'_c z ^ 2)) *
            (‖φ (swapAt x y η) - φ η‖ ^ 2 / 4)
        else 0) =
        (∑ Z ∈ (holes η).powerset,
          (∏ u ∈ holes η \ Z, η_c u ^ 2) * (∏ z ∈ Z, η'_c z ^ 2)) *
          (‖φ (swapAt x y η) - φ η‖ ^ 2 / 4) := by
      rw [← Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr ?_ fun Z _ => rfl
      ext Z; simp [Finset.mem_powerset, hxyη]
    rw [hfilt, sum_powerset_prod_sdiff_mul_prod, Finset.prod_eq_one (fun u _ => hη u), one_mul]
  · rw [ite_eq_right hxyη]
    symm
    exact Finset.sum_eq_zero fun Z _ => ite_eq_right fun h => hxyη ⟨h.2.1, h.2.2⟩

theorem sum_exchange_cutVec_ge (s : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (η_c η'_c : V → ℝ) (hη : ∀ x, η_c x ^ 2 + η'_c x ^ 2 = 1) (φ : TJConf V → ℂ) :
    qf (exchangeMat G) φ ≤ ∑ Z : Finset V, qf (exchangeMat G) (cutVec s η_c η'_c φ Z) := by
  simp_rw [Crossover.qf_exchangeMat]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcomm : (∑ Z : Finset V, ∑ x : V, ∑ y : V, if G.Adj x y then sngl x y (cutVec s η_c η'_c φ Z) else 0) =
      ∑ x : V, ∑ y : V, ∑ Z : Finset V, if G.Adj x y then sngl x y (cutVec s η_c η'_c φ Z) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [hcomm]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  by_cases hadj : G.Adj x y
  · simp only [ite_eq_left hadj]
    exact sum_sngl_cutVec_ge s η_c η'_c hη φ x y
  · simp only [ite_eq_right hadj, Finset.sum_const_zero, le_rfl]

end HoleRemoval

/-! ## Factored vacancy gauge, spin preservation, and open-box partial trace (Step 5) -/

section GaugeAndPartialTrace

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Factored vacancy gauge `g η = gF (emb η) * gV (holes η)` on any bipartite graph `G`, where `gF`
conjugates `stdSign (V × Fin 2)` to `liftSign (stdSign V)` and `gV` depends only on `holes η`. -/
lemma exists_factored_vacancy_gauge (G : SimpleGraph V) [DecidableRel G.Adj] (hb : Bipartite G) :
    ∃ (gF : Conf V → ℝ) (gV : Finset V → ℝ),
      (∀ S, gF S * gF S = 1) ∧
      (∀ T, gV T * gV T = 1) ∧
      (∀ a b S, b ∈ S → a ∉ S →
        hopAmp (stdSign (V × Fin 2)) a b S =
          gF (hopTo a b S) * gF S * hopAmp (liftSign (stdSign V)) a b S) ∧
      IsVacancyGauge G (fun η => gF (emb η) * gV (holes η)) := by
  obtain ⟨ε, hε⟩ := hb
  obtain ⟨gF, hgF, hhop⟩ := exists_hopGauge (liftSign (stdSign V)) (stdSign (V × Fin 2))
  let w : V → ℝ := fun z => colSign (stdSign V) z * colourSign ε z
  have hw : ∀ z, w z * w z = 1 := fun z => by
    linear_combination (colourSign ε z * colourSign ε z) * colSign_mul_self (stdSign V) z +
      colourSign_mul_self ε z
  let gV : Finset V → ℝ := fun T => ∏ z ∈ T, w z
  have hgV : ∀ T, gV T * gV T = 1 := fun T => prod_mul_self_eq_one T w hw
  refine ⟨gF, gV, hgF, hgV, hhop, ⟨?_, ?_, ?_⟩⟩
  · intro η
    linear_combination (gV (holes η) * gV (holes η)) * hgF (emb η) + hgV (holes η)
  · intro x y η σ hadj hx hy
    have hxS : (x, σ) ∉ emb η := by simp [mem_emb, hx]
    have hyS : (y, σ) ∈ emb η := by simp [mem_emb, hy]
    have hxh : x ∈ holes η := by simp [Exclusion.mem_holes, hx]
    have hyh : y ∉ holes η := by simp [Exclusion.mem_holes, hy]
    have h1 : gV (holes (swapAt x y η)) * gV (holes η) = w y * w x := by
      rw [holes_swapAt_hop hx (by simp [hy])]
      exact prod_hopTo_mul w hw hxh hyh
    have h2 : hopAmp (stdSign V) x y (holes η)ᶜ * holeSign (stdSign V) x y η =
        -(colSign (stdSign V) y * colSign (stdSign V) x) := by
      rw [holeSign_eq_hopAmp]
      exact hopAmp_compl (stdSign V) hxh hyh
    have h3 : holeSign (stdSign V) x y η * holeSign (stdSign V) x y η = 1 := by
      rw [holeSign_eq_hopAmp]; exact hopAmp_mul_self _ _ _ _
    have h4 : hopAmp (stdSign V) x y (holes η)ᶜ =
        gV (holes (swapAt x y η)) * gV (holes η) * holeSign (stdSign V) x y η := by
      have h5 := colourSign_mul_of_ne (hε x y hadj)
      rw [h1]
      change _ = colSign (stdSign V) y * colourSign ε y *
        (colSign (stdSign V) x * colourSign ε x) * _
      linear_combination (-hopAmp (stdSign V) x y (holes η)ᶜ) * h3 +
        holeSign (stdSign V) x y η * h2 -
        (holeSign (stdSign V) x y η * colSign (stdSign V) y * colSign (stdSign V) x) * h5
    change _ = gF (emb (swapAt x y η)) * gV (holes (swapAt x y η)) *
      (gF (emb η) * gV (holes η)) * _
    rw [hhop _ _ _ hyS hxS, hopAmp_liftSign (stdSign V) hx hy, emb_swapAt_hop hx hy, h4]
    ring
  · intro x y η σ τ hadj hx hy hτσ
    have hxy : x ≠ y := G.ne_of_adj hadj
    have hxS : (x, σ) ∉ emb η := by simpa [mem_emb, hx] using hτσ
    have hyS : (y, σ) ∈ emb η := by simp [mem_emb, hy]
    have hxS' : (x, τ) ∈ hopTo (x, σ) (y, σ) (emb η) := by
      simp [hopTo, mem_emb, hx, hxy]
    have hyS' : (y, τ) ∉ hopTo (x, σ) (y, σ) (emb η) := by
      simp [hopTo, mem_emb, hy, hxy.symm, hτσ, hτσ.symm]
    have h1 := hopAmp_liftSign_exchange (stdSign V) hxy hx hy hτσ
    change _ = -(gF (emb (swapAt x y η)) * gV (holes (swapAt x y η)) *
      (gF (emb η) * gV (holes η)))
    rw [hhop _ _ _ hyS hxS, hhop _ _ _ hxS' hyS', emb_swapAt_exchange hxy hx hy hτσ,
      holes_swapAt_exchange (by simp [hx]) (by simp [hy])]
    have h2 := hgF (hopTo (x, σ) (y, σ) (emb η))
    have h3 := hgV (holes η)
    set A := gF (hopTo (y, τ) (x, τ) (hopTo (x, σ) (y, σ) (emb η)))
    set B := gF (hopTo (x, σ) (y, σ) (emb η))
    set C := gF (emb η)
    linear_combination (A * C * (B * B)) * h1 - (A * C) * h2 + (A * C) * h3

/-- Under `liftSign t`, flipping spin at a single site `x` on any `NoDouble` configuration has
hopping amplitude `+1` (no orbital of any other site lies between `(x, 0)` and `(x, 1)`). -/
lemma hopAmp_liftSign_same_site (t : SignRule V) {S : Conf V} (hnd : NoDouble S)
    {x : V} {σ τ : Fin 2} (hmem : (x, σ) ∈ S) :
    hopAmp (liftSign t) (x, τ) (x, σ) S = 1 := by
  unfold hopAmp
  refine Finset.prod_eq_one fun k hk => ?_
  rcases k with ⟨z, ρ⟩
  have hmemS : (z, ρ) ∈ S := Finset.mem_of_mem_erase hk
  have hne_pair : (z, ρ) ≠ (x, σ) := Finset.ne_of_mem_erase hk
  have hzx : z ≠ x := by
    intro h
    subst h
    have hρσ : ρ ≠ σ := fun h' => hne_pair (by rw [h'])
    exact not_noDouble_of_mem hρσ hmemS hmem hnd
  simp only [liftSign, hzx, ite_false]
  exact t.sq_one z x

/-- Convert a gauged `TJConf V → ℂ` vector back into `projectedSpace V ⊆ Fock (V × Fin 2)`. -/
def tjToFock (g : TJConf V → ℝ) (φ : TJConf V → ℂ) : Fock (V × Fin 2) :=
  WithLp.toLp 2 fun S =>
    if h : NoDouble S then
      (g (Classical.choose (exists_emb_of_noDouble h)) : ℂ) *
        φ (Classical.choose (exists_emb_of_noDouble h))
    else 0

lemma tjToFock_mem_projected (g : TJConf V → ℝ) (φ : TJConf V → ℂ) :
    tjToFock g φ ∈ projectedSpace V := by
  intro S hnd
  change (if h : NoDouble S then _ else 0) = 0
  rw [dite_eq_right hnd]

lemma tjToFock_apply_emb (g : TJConf V → ℝ) (φ : TJConf V → ℂ) (η : TJConf V) :
    tjToFock g φ (emb η) = (g η : ℂ) * φ η := by
  have hnd : NoDouble (emb η) := noDouble_emb η
  change (if h : NoDouble (emb η) then _ else 0) = _
  rw [dite_eq_left hnd]
  have heq : Classical.choose (exists_emb_of_noDouble hnd) = η :=
    emb_injective (Classical.choose_spec (exists_emb_of_noDouble hnd))
  rw [heq]

lemma emb_emptySites (η : TJConf V) : emptySites (emb η) = holes η := by
  ext x
  simp [emptySites, Exclusion.mem_holes, mem_emb]
  cases h : η x with
  | none => simp
  | some σ => fin_cases σ <;> simp

lemma tjToFock_norm_sq {g : TJConf V → ℝ} (hg : ∀ η, g η * g η = 1) (φ : TJConf V → ℂ) :
    ‖tjToFock g φ‖ ^ 2 = nsq φ := by
  rw [PiLp.norm_sq_eq_of_L2]
  unfold nsq
  have hsupp : (∑ S : Conf V, ‖tjToFock g φ S‖ ^ 2) =
      ∑ S ∈ Finset.univ.filter (fun S : Conf V => NoDouble S), ‖tjToFock g φ S‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hnd : NoDouble S
    · rw [ite_eq_left hnd]
    · rw [ite_eq_right hnd, tjToFock_mem_projected g φ S hnd, norm_zero, zero_pow two_ne_zero]
  rw [hsupp]
  symm
  refine Finset.sum_bij (fun η _ => emb η) ?_ ?_ ?_ ?_
  · intro η _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, noDouble_emb η⟩
  · intro η₁ _ η₂ _ h; exact emb_injective h
  · intro S hS
    rw [Finset.mem_filter] at hS
    obtain ⟨η, rfl⟩ := exists_emb_of_noDouble hS.2
    exact ⟨η, Finset.mem_univ _, rfl⟩
  · intro η _
    rw [tjToFock_apply_emb, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
      sq (g η), hg η, one_mul]

lemma inner_tjToFock_tJOp {G : SimpleGraph V} [DecidableRel G.Adj]
    {g : TJConf V → ℝ} (hg : IsVacancyGauge G g) (J : ℝ) (φ : TJConf V → ℂ) :
    (⟪tjToFock g φ, tJOp G J (tjToFock g φ)⟫_ℂ).re = qf (tjMat (stdSign V) G J) φ := by
  have hproj : tjToFock g φ ∈ projectedSpace V := tjToFock_mem_projected g φ
  rw [PiLp.inner_apply, Complex.re_sum]
  have hsupp : (∑ S : Conf V, (⟪tjToFock g φ S, tJOp G J (tjToFock g φ) S⟫_ℂ).re) =
      ∑ η : TJConf V, (⟪tjToFock g φ (emb η), tJOp G J (tjToFock g φ) (emb η)⟫_ℂ).re := by
    have hfilt : (∑ S : Conf V, (⟪tjToFock g φ S, tJOp G J (tjToFock g φ) S⟫_ℂ).re) =
        ∑ S ∈ Finset.univ.filter (fun S : Conf V => NoDouble S),
          (⟪tjToFock g φ S, tJOp G J (tjToFock g φ) S⟫_ℂ).re := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hnd : NoDouble S
      · rw [ite_eq_left hnd]
      · rw [ite_eq_right hnd, tjToFock_mem_projected g φ S hnd, inner_zero_left, Complex.zero_re]
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun η _ => emb η) ?_ ?_ ?_ ?_
    · intro η _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, noDouble_emb η⟩
    · intro η₁ _ η₂ _ h; exact emb_injective h
    · intro S hS
      rw [Finset.mem_filter] at hS
      obtain ⟨η, rfl⟩ := exists_emb_of_noDouble hS.2
      exact ⟨η, Finset.mem_univ _, rfl⟩
    · intro η _; rfl
  rw [hsupp]
  unfold qf
  refine Finset.sum_congr rfl fun η' _ => ?_
  rw [tJOp_apply hg J hproj η', tjToFock_apply_emb, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [tjToFock_apply_emb]
  have hsq' := hg.sq_one η'
  have hsq := hg.sq_one η
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have hre : (((g η' * g η * tjMat (stdSign V) G J η' η : ℝ) : ℂ) * ((g η : ℂ) * φ η)) *
      ((g η' : ℂ) * starRingEnd ℂ (φ η')) =
      ((g η' * g η' * (g η * g η) * tjMat (stdSign V) G J η' η : ℝ) : ℂ) *
        (φ η * starRingEnd ℂ (φ η')) := by
    push_cast; ring
  rw [hre, hsq', hsq, one_mul, one_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  rfl

/-- Helper: action of `spinOp a x` on `tjToFock (gF ∘ emb * gV ∘ holes) φ` commutes with any
hole-only scalar multiplier `m : Finset V → ℝ` and with `fillUp Z` whenever `x ∉ Z`. -/
lemma create_annihilate_same_site_tjToFock
    {gF : Conf V → ℝ} {gV : Finset V → ℝ}
    (hgF : ∀ S, gF S * gF S = 1)
    (hhop : ∀ a b S, b ∈ S → a ∉ S →
      hopAmp (stdSign (V × Fin 2)) a b S =
        gF (hopTo a b S) * gF S * hopAmp (liftSign (stdSign V)) a b S)
    (φ : TJConf V → ℂ) (x : V) (σ τ : Fin 2) (η : TJConf V) :
    ((create (x, σ) * annihilate (x, τ)) (tjToFock (fun η => gF (emb η) * gV (holes η)) φ)) (emb η) =
      if η x = some σ then
        ((gF (emb η) * gV (holes η) : ℝ) : ℂ) * φ (Function.update η x (some τ))
      else 0 := by
  by_cases hστ : σ = τ
  · subst hστ
    rw [create_annihilate_self_apply]
    by_cases hx : η x = some σ
    · have hmem : (x, σ) ∈ emb η := by simp [mem_emb, hx]
      have hupd : Function.update η x (some σ) = η := by
        funext v; by_cases hv : v = x
        · rw [hv, Function.update_self, hx]
        · exact Function.update_of_ne hv _ _
      rw [ite_eq_left hmem, ite_eq_left hx, hupd, tjToFock_apply_emb]
    · have hmem : (x, σ) ∉ emb η := by simp [mem_emb, hx]
      rw [ite_eq_right hmem, ite_eq_right hx]
  · have hne : ((x, σ) : V × Fin 2) ≠ (x, τ) := fun h => hστ (Prod.mk.inj h).2
    rw [create_annihilate_apply hne]
    by_cases hx : η x = some σ
    · have hmem_σ : (x, σ) ∈ emb η := by simp [mem_emb, hx]
      have hmem_τ : (x, τ) ∉ emb η := by simp [mem_emb, hx, hστ]
      rw [ite_eq_left ⟨hmem_σ, hmem_τ⟩, ite_eq_left hx]
      have hemb_upd : hopTo (x, τ) (x, σ) (emb η) = emb (Function.update η x (some τ)) := by
        ext ⟨v, ρ⟩
        simp only [hopTo, Finset.mem_insert, Finset.mem_erase, mem_emb]
        by_cases hv : v = x
        · subst hv
          simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq, true_and, hx]
          fin_cases σ <;> fin_cases τ <;> fin_cases ρ <;> simp_all
        · simp [hv, Function.update_of_ne hv]
      have hholes_upd : holes (Function.update η x (some τ)) = holes η := by
        ext v
        simp only [Exclusion.mem_holes]
        by_cases hv : v = x
        · subst hv; simp [hx]
        · simp [Function.update_of_ne hv]
      rw [hemb_upd, tjToFock_apply_emb, hholes_upd]
      have hamp := hhop (x, τ) (x, σ) (emb η) hmem_σ hmem_τ
      rw [hopAmp_liftSign_same_site (stdSign V) (noDouble_emb η) hmem_σ, mul_one, hemb_upd] at hamp
      have hgf_sq := hgF (emb (Function.update η x (some τ)))
      have hcoef : (hopAmp (stdSign (V × Fin 2)) (x, τ) (x, σ) (emb η) : ℝ) *
          (gF (emb (Function.update η x (some τ))) * gV (holes η)) =
          gF (emb η) * gV (holes η) := by
        rw [hamp]
        linear_combination (gF (emb η) * gV (holes η)) * hgf_sq
      have hcoefC := congrArg (fun r : ℝ => (r : ℂ)) hcoef
      push_cast at hcoefC ⊢
      linear_combination φ (Function.update η x (some τ)) * hcoefC
    · have hnot : ¬((x, σ) ∈ emb η ∧ (x, τ) ∉ emb η) := fun h => hx (by simpa [mem_emb] using h.1)
      rw [ite_eq_right hnot, ite_eq_right hx]

lemma spinOp_tjToFock_apply_emb
    {gF : Conf V → ℝ} {gV : Finset V → ℝ}
    (hgF : ∀ S, gF S * gF S = 1)
    (hhop : ∀ a b S, b ∈ S → a ∉ S →
      hopAmp (stdSign (V × Fin 2)) a b S =
        gF (hopTo a b S) * gF S * hopAmp (liftSign (stdSign V)) a b S)
    (φ : TJConf V → ℂ) (a : Fin 3) (x : V) (η : TJConf V) :
    (spinOp a x (tjToFock (fun η => gF (emb η) * gV (holes η)) φ)) (emb η) =
      ((gF (emb η) * gV (holes η) : ℝ) : ℂ) *
        ∑ σ : Fin 2, ∑ τ : Fin 2,
          if η x = some σ then (pauli a σ τ / 2) * φ (Function.update η x (some τ)) else 0 := by
  unfold spinOp
  rw [end_sum_apply]
  simp_rw [end_sum_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    create_annihilate_same_site_tjToFock hgF hhop φ x]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split_ifs <;> ring

lemma spinOp_mem_projected (a : Fin 3) (x : V) {ψ : Fock (V × Fin 2)}
    (hψ : ψ ∈ projectedSpace V) : spinOp a x ψ ∈ projectedSpace V := by
  intro S hnd
  unfold spinOp
  rw [end_sum_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [end_sum_apply]
  refine Finset.sum_eq_zero fun τ _ => ?_
  rw [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul]
  refine mul_eq_zero_of_right _ ?_
  by_cases hστ : σ = τ
  · subst hστ
    rw [create_annihilate_self_apply, hψ S hnd, ite_self]
  · have hne : ((x, σ) : V × Fin 2) ≠ (x, τ) := fun h => hστ (Prod.mk.inj h).2
    rw [create_annihilate_apply hne]
    split_ifs with hcond
    · refine mul_eq_zero_of_right _ (hψ _ ?_)
      intro hnd'
      apply hnd
      intro y ⟨hy0, hy1⟩
      by_cases hyx : y = x
      · subst hyx
        fin_cases σ <;> fin_cases τ <;> simp_all
      · refine hnd' y ⟨?_, ?_⟩
        · simp [hopTo, hyx, hy0]
        · simp [hopTo, hyx, hy1]
    · rfl

lemma boxSpinComp_tjToFock_apply_emb
    {gF : Conf V → ℝ} {gV : Finset V → ℝ}
    (hgF : ∀ S, gF S * gF S = 1)
    (hhop : ∀ a b S, b ∈ S → a ∉ S →
      hopAmp (stdSign (V × Fin 2)) a b S =
        gF (hopTo a b S) * gF S * hopAmp (liftSign (stdSign V)) a b S)
    (φ : TJConf V → ℂ) (W : Finset V) (a : Fin 3) (η : TJConf V) :
    (boxSpinComp W a (tjToFock (fun η => gF (emb η) * gV (holes η)) φ)) (emb η) =
      ((gF (emb η) * gV (holes η) : ℝ) : ℂ) *
        ∑ x ∈ W, ∑ σ : Fin 2, ∑ τ : Fin 2,
          if η x = some σ then (pauli a σ τ / 2) * φ (Function.update η x (some τ)) else 0 := by
  unfold boxSpinComp
  rw [end_sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => spinOp_tjToFock_apply_emb hgF hhop φ a x η

lemma boxSpinComp_mem_projected (W : Finset V) (a : Fin 3) {ψ : Fock (V × Fin 2)}
    (hψ : ψ ∈ projectedSpace V) : boxSpinComp W a ψ ∈ projectedSpace V := by
  unfold boxSpinComp
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun x _ => spinOp_mem_projected a x hψ

/-- **Spin preservation under `cutVec`:** For any `W` disjoint from `Z` and any `ζ` with
`∀ z ∈ Z, ζ z = some 0`, `boxSpinComp W a` commutes with the `cutVec` weight factor. -/
lemma boxSpinComp_cutVec_apply_emb
    {gF : Conf V → ℝ} {gV : Finset V → ℝ}
    (hgF : ∀ S, gF S * gF S = 1) (hgV : ∀ T, gV T * gV T = 1)
    (hhop : ∀ a b S, b ∈ S → a ∉ S →
      hopAmp (stdSign (V × Fin 2)) a b S =
        gF (hopTo a b S) * gF S * hopAmp (liftSign (stdSign V)) a b S)
    (η_c η'_c : V → ℝ) (φ : TJConf V → ℂ)
    {W Z : Finset V} (hWZ : Disjoint W Z) (a : Fin 3)
    {ζ : TJConf V} (hZ : ∀ z ∈ Z, ζ z = some 0) :
    let g := fun η => gF (emb η) * gV (holes η)
    (boxSpinComp W a (tjToFock g (cutVec (stdSign V) η_c η'_c φ Z))) (emb ζ) =
      ((g ζ * g (unfill Z ζ) * cutSign (stdSign V) Z ζ *
        (∏ u ∈ holes ζ, η_c u) * (∏ z ∈ Z, η'_c z) : ℝ) : ℂ) *
      (boxSpinComp W a (tjToFock g φ)) (emb (unfill Z ζ)) := by
  intro g
  have hg_sq : ∀ η, g η * g η = 1 := fun η => by
    dsimp only [g]
    linear_combination (gV (holes η) * gV (holes η)) * hgF (emb η) + hgV (holes η)
  rw [boxSpinComp_tjToFock_apply_emb hgF hhop (cutVec (stdSign V) η_c η'_c φ Z) W a ζ,
    boxSpinComp_tjToFock_apply_emb hgF hhop φ W a (unfill Z ζ)]
  have hsum : (∑ x ∈ W, ∑ σ : Fin 2, ∑ τ : Fin 2,
      if ζ x = some σ then (pauli a σ τ / 2) * cutVec (stdSign V) η_c η'_c φ Z
        (Function.update ζ x (some τ)) else 0) =
      ((cutSign (stdSign V) Z ζ * (∏ u ∈ holes ζ, η_c u) * (∏ z ∈ Z, η'_c z) : ℝ) : ℂ) *
      ∑ x ∈ W, ∑ σ : Fin 2, ∑ τ : Fin 2,
        if unfill Z ζ x = some σ then
          (pauli a σ τ / 2) * φ (Function.update (unfill Z ζ) x (some τ))
        else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hxW => ?_
    have hxZ : x ∉ Z := Finset.disjoint_left.mp hWZ hxW
    have hunf_x : unfill Z ζ x = ζ x := by simp [unfill, hxZ]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hunf_x]
    by_cases hx : ζ x = some σ
    · rw [ite_eq_left hx, ite_eq_left hx]
      have hZ_upd : ∀ z ∈ Z, Function.update ζ x (some τ) z = some 0 := fun z hz => by
        rw [Function.update_of_ne (fun (h : z = x) => hxZ (h ▸ hz))]; exact hZ z hz
      have hholes_upd : holes (Function.update ζ x (some τ)) = holes ζ := by
        ext v
        simp only [Exclusion.mem_holes]
        by_cases hv : v = x
        · subst hv; simp [hx]
        · simp [Function.update_of_ne hv]
      have hcsign_upd : cutSign (stdSign V) Z (Function.update ζ x (some τ)) =
          cutSign (stdSign V) Z ζ := by unfold cutSign; rw [hholes_upd]
      have hunf_upd : unfill Z (Function.update ζ x (some τ)) =
          Function.update (unfill Z ζ) x (some τ) := by
        funext v
        unfold unfill
        by_cases hv : v = x
        · subst hv; simp [hxZ]
        · by_cases hvZ : v ∈ Z <;> simp [hv, hvZ]
      unfold cutVec
      rw [ite_eq_left hZ_upd, hholes_upd, hcsign_upd, hunf_upd]
      ring
    · rw [ite_eq_right hx, ite_eq_right hx, mul_zero]
  rw [hsum]
  have hreal : g ζ * (cutSign (stdSign V) Z ζ * (∏ u ∈ holes ζ, η_c u) * (∏ z ∈ Z, η'_c z)) =
      (g ζ * g (unfill Z ζ) * cutSign (stdSign V) Z ζ * (∏ u ∈ holes ζ, η_c u) * (∏ z ∈ Z, η'_c z)) *
        g (unfill Z ζ) := by
    have hsq := hg_sq (unfill Z ζ)
    linear_combination (g ζ * cutSign (stdSign V) Z ζ * (∏ u ∈ holes ζ, η_c u) * (∏ z ∈ Z, η'_c z)) * hsq.symm
  dsimp only [g] at hreal ⊢
  have hC : ((gF (emb ζ) * gV (holes ζ) : ℝ) : ℂ) *
      ((cutSign (stdSign V) Z ζ * (∏ u ∈ holes ζ, η_c u) * (∏ z ∈ Z, η'_c z) : ℝ) : ℂ) =
      ((gF (emb ζ) * gV (holes ζ) * (gF (emb (unfill Z ζ)) * gV (holes (unfill Z ζ))) *
          cutSign (stdSign V) Z ζ * (∏ u ∈ holes ζ, η_c u) * (∏ z ∈ Z, η'_c z) : ℝ) : ℂ) *
        ((gF (emb (unfill Z ζ)) * gV (holes (unfill Z ζ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal hreal
  rw [← mul_assoc, ← mul_assoc]
  exact congrArg (· * _) hC

/-! ### Open-box partial trace via `boxSignRule` -/

/-- Sign rule on `V × Fin 2` placing all orbitals of `e '' Q` first (in the exact order of
`stdSign (Q × Fin 2)`) and all remaining orbitals after. -/
def boxSignRule {Q : Type*} [Fintype Q] [DecidableEq Q]
    (e : Q ↪ V) : SignRule (V × Fin 2) :=
  let idx : V × Fin 2 → ℕ := fun p =>
    if h : ∃ u : Q, e u = p.1 then
      (Fintype.equivFin (Q × Fin 2) (Classical.choose h, p.2)).1
    else
      Fintype.card (Q × Fin 2) + (Fintype.equivFin (V × Fin 2) p).1
  have hinj : Function.Injective idx := by
    intro p₁ p₂ h
    dsimp only [idx] at h
    split_ifs at h with h₁ h₂ h₂
    · have heq := Fin.ext h
      have hpair := (Fintype.equivFin (Q × Fin 2)).injective heq
      rcases Prod.mk.inj hpair with ⟨hu, hσ⟩
      have hp1 : p₁.1 = p₂.1 := by
        rw [← Classical.choose_spec h₁, ← Classical.choose_spec h₂, hu]
      exact Prod.ext hp1 hσ
    · have hlt := (Fintype.equivFin (Q × Fin 2) (Classical.choose h₁, p₁.2)).2
      omega
    · have hlt := (Fintype.equivFin (Q × Fin 2) (Classical.choose h₂, p₂.2)).2
      omega
    · have hsub : (Fintype.equivFin (V × Fin 2) p₁).1 = (Fintype.equivFin (V × Fin 2) p₂).1 := by omega
      exact (Fintype.equivFin (V × Fin 2)).injective (Fin.ext hsub)
  { sgn := fun k i => if idx k < idx i then -1 else 1
    sq_one := fun k i => by split_ifs <;> norm_num
    anti := fun k i hki => by
      have hne : idx k ≠ idx i := fun h => hki (hinj h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hlt, not_lt_of_gt hlt]
      · simp [hgt, not_lt_of_gt hgt] }

lemma boxSignRule_in_in {Q : Type*} [Fintype Q] [DecidableEq Q] (e : Q ↪ V)
    (u v : Q) (σ τ : Fin 2) :
    (boxSignRule e).sgn (e u, σ) (e v, τ) = (stdSign (Q × Fin 2)).sgn (u, σ) (v, τ) := by
  unfold boxSignRule stdSign
  dsimp only
  have hu : ∃ w : Q, e w = e u := ⟨u, rfl⟩
  have hv : ∃ w : Q, e w = e v := ⟨v, rfl⟩
  have hcu : Classical.choose hu = u := e.injective (Classical.choose_spec hu)
  have hcv : Classical.choose hv = v := e.injective (Classical.choose_spec hv)
  simp only [hu, hv, dite_true, hcu, hcv]
  rfl

lemma boxSignRule_out_in {Q : Type*} [Fintype Q] [DecidableEq Q] (e : Q ↪ V)
    {w : V} (hw : ∀ u : Q, e u ≠ w) (ρ : Fin 2) (v : Q) (τ : Fin 2) :
    (boxSignRule e).sgn (w, ρ) (e v, τ) = 1 := by
  unfold boxSignRule
  dsimp only
  have hnw : ¬∃ u : Q, e u = w := fun ⟨u, hu⟩ => hw u hu
  have hv : ∃ u : Q, e u = e v := ⟨v, rfl⟩
  simp only [hnw, hv, dite_false, dite_true]
  have hlt := (Fintype.equivFin (Q × Fin 2) (Classical.choose hv, τ)).2
  rw [ite_eq_right (by omega)]

/-- Join a configuration on `Q` and a configuration on `{w : V // ∀ u : Q, e u ≠ w}`. -/
def joinCfg {Q : Type*} [Fintype Q] [DecidableEq Q] (e : Q ↪ V)
    (S_in : Conf Q) (S_out : Finset ({w : V // ∀ u : Q, e u ≠ w} × Fin 2)) : Conf V :=
  S_in.image (fun p => (e p.1, p.2)) ∪ S_out.image (fun p => (p.1.1, p.2))

lemma mem_joinCfg_in {Q : Type*} [Fintype Q] [DecidableEq Q] (e : Q ↪ V)
    (S_in : Conf Q) (S_out : Finset ({w : V // ∀ u : Q, e u ≠ w} × Fin 2))
    (u : Q) (σ : Fin 2) :
    (e u, σ) ∈ joinCfg e S_in S_out ↔ (u, σ) ∈ S_in := by
  unfold joinCfg
  simp only [Finset.mem_union, Finset.mem_image, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro (⟨v, τ, hmem, heq, rfl⟩ | ⟨w, τ, _, heq, _⟩)
    · rw [e.injective heq] at hmem; exact hmem
    · exact absurd heq.symm (w.2 u)
  · intro hmem
    exact Or.inl ⟨u, σ, hmem, rfl, rfl⟩

lemma hopTo_joinCfg_in {Q : Type*} [Fintype Q] [DecidableEq Q] (e : Q ↪ V)
    (S_in : Conf Q) (S_out : Finset ({w : V // ∀ u : Q, e u ≠ w} × Fin 2))
    (u v : Q) (σ τ : Fin 2) :
    hopTo (e u, σ) (e v, τ) (joinCfg e S_in S_out) =
      joinCfg e (hopTo (u, σ) (v, τ) S_in) S_out := by
  ext ⟨w, ρ⟩
  unfold hopTo joinCfg
  simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union, Finset.mem_image,
    Prod.mk.injEq, Prod.exists]
  constructor
  · rintro (⟨hw, hρ⟩ | ⟨hne, ⟨u', ρ', hmem, hw, hρ⟩ | ⟨w', ρ', hmem, hw, hρ⟩⟩)
    · exact Or.inl ⟨u, σ, Or.inl ⟨rfl, rfl⟩, hw.symm, hρ.symm⟩
    · refine Or.inl ⟨u', ρ', Or.inr ⟨?_, hmem⟩, hw, hρ⟩
      intro h; rcases Prod.mk.inj h with ⟨hu', hρ'⟩
      exact hne (Prod.ext (by rw [← hw, hu']) (by rw [← hρ, hρ']))
    · exact Or.inr ⟨w', ρ', hmem, hw, hρ⟩
  · rintro (⟨u', ρ', h1 | ⟨hne, hmem⟩, hw, hρ⟩ | ⟨w', ρ', hmem, hw, hρ⟩)
    · rcases h1 with ⟨hu', hρ'⟩
      exact Or.inl ⟨by rw [← hw, hu'], by rw [← hρ, hρ']⟩
    · refine Or.inr ⟨?_, Or.inl ⟨u', ρ', hmem, hw, hρ⟩⟩
      intro h; rcases Prod.mk.inj h with ⟨hw', hρ'⟩
      exact hne (Prod.ext (e.injective (hw.trans hw')) (hρ.trans hρ'))
    · refine Or.inr ⟨?_, Or.inr ⟨w', ρ', hmem, hw, hρ⟩⟩
      intro h; rcases Prod.mk.inj h with ⟨hw', _⟩
      exact w'.2 v (hw.trans hw').symm

lemma hopAmp_boxSignRule_joinCfg {Q : Type*} [Fintype Q] [DecidableEq Q] (e : Q ↪ V)
    (S_in : Conf Q) (S_out : Finset ({w : V // ∀ u : Q, e u ≠ w} × Fin 2))
    (u v : Q) (σ τ : Fin 2) :
    hopAmp (boxSignRule e) (e u, σ) (e v, τ) (joinCfg e S_in S_out) =
      hopAmp (stdSign (Q × Fin 2)) (u, σ) (v, τ) S_in := by
  unfold hopAmp
  have hdisj : Disjoint ((S_in.erase (v, τ)).image (fun p => (e p.1, p.2)))
      (S_out.image (fun p => (p.1.1, p.2))) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨⟨u', _⟩, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨⟨w', _⟩, _, h⟩
    exact w'.2 u' (Prod.mk.inj h).1.symm
  have herase : (joinCfg e S_in S_out).erase (e v, τ) =
      (S_in.erase (v, τ)).image (fun p => (e p.1, p.2)) ∪
        S_out.image (fun p => (p.1.1, p.2)) := by
    ext ⟨w, ρ⟩
    unfold joinCfg
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_image, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨hne, ⟨u', ρ', hmem, hw, hρ⟩ | ⟨w', ρ', hmem, hw, hρ⟩⟩
      · refine Or.inl ⟨u', ρ', ⟨?_, hmem⟩, hw, hρ⟩
        intro h; rcases Prod.mk.inj h with ⟨hu', hρ'⟩
        exact hne (Prod.ext (by rw [← hw, hu']) (by rw [← hρ, hρ']))
      · exact Or.inr ⟨w', ρ', hmem, hw, hρ⟩
    · rintro (⟨u', ρ', ⟨hne, hmem⟩, hw, hρ⟩ | ⟨w', ρ', hmem, hw, hρ⟩)
      · refine ⟨?_, Or.inl ⟨u', ρ', hmem, hw, hρ⟩⟩
        intro h; rcases Prod.mk.inj h with ⟨hw', hρ'⟩
        exact hne (Prod.ext (e.injective (hw.trans hw')) (hρ.trans hρ'))
      · refine ⟨?_, Or.inr ⟨w', ρ', hmem, hw, hρ⟩⟩
        intro h; rcases Prod.mk.inj h with ⟨hw', _⟩
        exact w'.2 v (hw.trans hw').symm
  rw [herase, Finset.prod_union hdisj]
  have hout : (∏ k ∈ S_out.image (fun p => (p.1.1, p.2)),
      (boxSignRule e).sgn k (e u, σ) * (boxSignRule e).sgn k (e v, τ)) = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    rcases Finset.mem_image.mp hk with ⟨⟨w, ρ⟩, _, rfl⟩
    rw [boxSignRule_out_in e w.2 ρ u σ, boxSignRule_out_in e w.2 ρ v τ, mul_one]
  rw [hout, mul_one, Finset.prod_image]
  · refine Finset.prod_congr rfl fun ⟨u', ρ'⟩ _ => ?_
    rw [boxSignRule_in_in, boxSignRule_in_in]
  · rintro ⟨u₁, ρ₁⟩ _ ⟨u₂, ρ₂⟩ _ h
    rcases Prod.mk.inj h with ⟨he, rfl⟩
    exact Prod.ext (e.injective he) rfl

/-- Gauge-adjusted box slice of a Fock vector `χ` at fixed outer configuration `S_out`. -/
def sliceVec {Q : Type*} [Fintype Q] [DecidableEq Q] (e : Q ↪ V)
    (g_ord : Conf V → ℝ) (χ : Fock (V × Fin 2))
    (S_out : Finset ({w : V // ∀ u : Q, e u ≠ w} × Fin 2)) : Fock (Q × Fin 2) :=
  WithLp.toLp 2 fun S_in => (g_ord (joinCfg e S_in S_out) : ℂ) * χ (joinCfg e S_in S_out)

/-- Unnormalized partial trace `∑_{S_out} |slice S_out⟩⟨slice S_out|` on `Fock (Q × Fin 2)`. -/
def ptBoxOp {Q : Type*} [Fintype Q] [DecidableEq Q] (e : Q ↪ V)
    (g_ord : Conf V → ℝ) (χ : Fock (V × Fin 2)) : Module.End ℂ (Fock (Q × Fin 2)) :=
  ∑ S_out : Finset ({w : V // ∀ u : Q, e u ≠ w} × Fin 2),
    HubbardCoexistence.Phys.pureOp (sliceVec e g_ord χ S_out)

lemma sliceVec_create_annihilate {Q : Type*} [Fintype Q] [DecidableEq Q] (e : Q ↪ V)
    {g_ord : Conf V → ℝ} (hg_sq : ∀ S, g_ord S * g_ord S = 1)
    (hg_hop : ∀ a b S, b ∈ S → a ∉ S →
      hopAmp (boxSignRule e) a b S =
        g_ord (hopTo a b S) * g_ord S * hopAmp (stdSign (V × Fin 2)) a b S)
    (χ : Fock (V × Fin 2)) (S_out : Finset ({w : V // ∀ u : Q, e u ≠ w} × Fin 2))
    (u v : Q) (σ τ : Fin 2) :
    sliceVec e g_ord ((create (e u, σ) * annihilate (e v, τ)) χ) S_out =
      (create (u, σ) * annihilate (v, τ)) (sliceVec e g_ord χ S_out) := by
  ext S_in
  change (g_ord (joinCfg e S_in S_out) : ℂ) *
      ((create (e u, σ) * annihilate (e v, τ)) χ) (joinCfg e S_in S_out) =
    ((create (u, σ) * annihilate (v, τ)) (sliceVec e g_ord χ S_out)) S_in
  by_cases huv : ((u, σ) : Q × Fin 2) = (v, τ)
  · rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
    rw [create_annihilate_self_apply, create_annihilate_self_apply]
    by_cases hm : (u, σ) ∈ S_in
    · rw [ite_eq_left ((mem_joinCfg_in e S_in S_out u σ).mpr hm), ite_eq_left hm]; rfl
    · rw [ite_eq_right (mt (mem_joinCfg_in e S_in S_out u σ).mp hm), ite_eq_right hm, mul_zero]
  · have huv' : ((e u, σ) : V × Fin 2) ≠ (e v, τ) := fun h => by
      rcases Prod.mk.inj h with ⟨he, rfl⟩
      exact huv (Prod.ext (e.injective he) rfl)
    rw [create_annihilate_apply huv', create_annihilate_apply huv]
    by_cases hc : (u, σ) ∈ S_in ∧ (v, τ) ∉ S_in
    · have hc' : (e u, σ) ∈ joinCfg e S_in S_out ∧ (e v, τ) ∉ joinCfg e S_in S_out :=
        ⟨(mem_joinCfg_in e S_in S_out u σ).mpr hc.1, mt (mem_joinCfg_in e S_in S_out v τ).mp hc.2⟩
      rw [ite_eq_left hc', ite_eq_left hc, hopTo_joinCfg_in]
      change (g_ord (joinCfg e S_in S_out) : ℂ) *
          (((hopAmp (stdSign (V × Fin 2)) (e v, τ) (e u, σ) (joinCfg e S_in S_out) : ℝ) : ℂ) *
            χ (joinCfg e (hopTo (v, τ) (u, σ) S_in) S_out)) =
        ((hopAmp (stdSign (Q × Fin 2)) (v, τ) (u, σ) S_in : ℝ) : ℂ) *
          ((g_ord (joinCfg e (hopTo (v, τ) (u, σ) S_in) S_out) : ℂ) *
            χ (joinCfg e (hopTo (v, τ) (u, σ) S_in) S_out))
      have hmem1 : (e u, σ) ∈ joinCfg e S_in S_out := (mem_joinCfg_in e S_in S_out u σ).mpr hc.1
      have hmem2 : (e v, τ) ∉ joinCfg e S_in S_out :=
        mt (mem_joinCfg_in e S_in S_out v τ).mp hc.2
      have hamp := hg_hop (e v, τ) (e u, σ) (joinCfg e S_in S_out) hmem1 hmem2
      rw [hopAmp_boxSignRule_joinCfg, hopTo_joinCfg_in] at hamp
      have hsq := hg_sq (joinCfg e S_in S_out)
      have hreal : g_ord (joinCfg e S_in S_out) *
          hopAmp (stdSign (V × Fin 2)) (e v, τ) (e u, σ) (joinCfg e S_in S_out) =
          hopAmp (stdSign (Q × Fin 2)) (v, τ) (u, σ) S_in *
          g_ord (joinCfg e (hopTo (v, τ) (u, σ) S_in) S_out) := by
        have hsq2 := hg_sq (joinCfg e (hopTo (v, τ) (u, σ) S_in) S_out)
        linear_combination
          g_ord (joinCfg e (hopTo (v, τ) (u, σ) S_in) S_out) * hamp.symm +
          (g_ord (joinCfg e S_in S_out) *
            hopAmp (stdSign (V × Fin 2)) (e v, τ) (e u, σ) (joinCfg e S_in S_out)) * hsq2.symm
      have hC := congrArg (fun r : ℝ => (r : ℂ)) hreal
      push_cast at hC
      linear_combination χ (joinCfg e (hopTo (v, τ) (u, σ) S_in) S_out) * hC
    · have hc' : ¬((e u, σ) ∈ joinCfg e S_in S_out ∧ (e v, τ) ∉ joinCfg e S_in S_out) :=
        fun h => hc ⟨(mem_joinCfg_in e S_in S_out u σ).mp h.1,
          fun hv => h.2 ((mem_joinCfg_in e S_in S_out v τ).mpr hv)⟩
      rw [ite_eq_right hc', ite_eq_right hc, mul_zero]

lemma sliceVec_add {Q : Type*} [Fintype Q] [DecidableEq Q] (e : Q ↪ V)
    (g_ord : Conf V → ℝ) (χ₁ χ₂ : Fock (V × Fin 2))
    (S_out : Finset ({w : V // ∀ u : Q, e u ≠ w} × Fin 2)) :
    sliceVec e g_ord (χ₁ + χ₂) S_out = sliceVec e g_ord χ₁ S_out + sliceVec e g_ord χ₂ S_out := by
  ext S_in; simp [sliceVec, mul_add]

lemma sliceVec_sub {Q : Type*} [Fintype Q] [DecidableEq Q] (e : Q ↪ V)
    (g_ord : Conf V → ℝ) (χ₁ χ₂ : Fock (V × Fin 2))
    (S_out : Finset ({w : V // ∀ u : Q, e u ≠ w} × Fin 2)) :
    sliceVec e g_ord (χ₁ - χ₂) S_out = sliceVec e g_ord χ₁ S_out - sliceVec e g_ord χ₂ S_out := by
  ext S_in; simp [sliceVec, mul_sub]

lemma sliceVec_smul {Q : Type*} [Fintype Q] [DecidableEq Q] (e : Q ↪ V)
    (g_ord : Conf V → ℝ) (c : ℂ) (χ : Fock (V × Fin 2))
    (S_out : Finset ({w : V // ∀ u : Q, e u ≠ w} × Fin 2)) :
    sliceVec e g_ord (c • χ) S_out = c • sliceVec e g_ord χ S_out := by
  ext S_in; simp [sliceVec]; ring

lemma sliceVec_sum {Q α : Type*} [Fintype Q] [DecidableEq Q] (e : Q ↪ V)
    (g_ord : Conf V → ℝ) (s : Finset α) (f : α → Fock (V × Fin 2))
    (S_out : Finset ({w : V // ∀ u : Q, e u ≠ w} × Fin 2)) :
    sliceVec e g_ord (∑ a ∈ s, f a) S_out = ∑ a ∈ s, sliceVec e g_ord (f a) S_out := by
  classical
  induction s using Finset.induction_on with
  | empty => ext S_in; simp [sliceVec]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, sliceVec_add, ih]

lemma sliceVec_boxSpinSq {Q : Type*} [Fintype Q] [DecidableEq Q] (e : Q ↪ V)
    {g_ord : Conf V → ℝ} (hg_sq : ∀ S, g_ord S * g_ord S = 1)
    (hg_hop : ∀ a b S, b ∈ S → a ∉ S →
      hopAmp (boxSignRule e) a b S =
        g_ord (hopTo a b S) * g_ord S * hopAmp (stdSign (V × Fin 2)) a b S)
    (W_Q : Finset Q) (χ : Fock (V × Fin 2))
    (S_out : Finset ({w : V // ∀ u : Q, e u ≠ w} × Fin 2)) :
    sliceVec e g_ord (boxSpinSq (W_Q.image e) χ) S_out =
      boxSpinSq W_Q (sliceVec e g_ord χ S_out) := by
  have hspin : ∀ (a : Fin 3) (u : Q) (ψ : Fock (V × Fin 2)),
      sliceVec e g_ord (spinOp a (e u) ψ) S_out = spinOp a u (sliceVec e g_ord ψ S_out) := by
    intro a u ψ
    unfold spinOp
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    rw [sliceVec_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [sliceVec_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [sliceVec_smul, sliceVec_create_annihilate e hg_sq hg_hop]
  have hcomp : ∀ (a : Fin 3) (ψ : Fock (V × Fin 2)),
      sliceVec e g_ord (boxSpinComp (W_Q.image e) a ψ) S_out =
        boxSpinComp W_Q a (sliceVec e g_ord ψ S_out) := by
    intro a ψ
    unfold boxSpinComp
    rw [Finset.sum_image (fun u₁ _ u₂ _ h => e.injective h)]
    simp only [LinearMap.sum_apply]
    rw [sliceVec_sum]
    refine Finset.sum_congr rfl fun u _ => hspin a u ψ
  unfold boxSpinSq
  simp only [LinearMap.sum_apply, Module.End.mul_apply]
  rw [sliceVec_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hcomp a, hcomp a]

lemma sliceVec_inner_sum {Q : Type*} [Fintype Q] [DecidableEq Q] (e : Q ↪ V)
    {g_ord : Conf V → ℝ} (hg_sq : ∀ S, g_ord S * g_ord S = 1)
    (χ₁ χ₂ : Fock (V × Fin 2)) :
    ∑ S_out : Finset ({w : V // ∀ u : Q, e u ≠ w} × Fin 2),
      ⟪sliceVec e g_ord χ₁ S_out, sliceVec e g_ord χ₂ S_out⟫_ℂ = ⟪χ₁, χ₂⟫_ℂ := by
  -- Bijection `(S_in, S_out) ≃ Conf V` via `joinCfg e`
  let pullIn : Conf V → Conf Q := fun S => Finset.univ.filter fun p : Q × Fin 2 => (e p.1, p.2) ∈ S
  let pullOut : Conf V → Finset ({w : V // ∀ u : Q, e u ≠ w} × Fin 2) :=
    fun S => Finset.univ.filter fun p => (p.1.1, p.2) ∈ S
  have hleft : ∀ S_in S_out, pullIn (joinCfg e S_in S_out) = S_in := by
    intro S_in S_out; ext ⟨u, σ⟩; simp [pullIn, mem_joinCfg_in]
  have hright : ∀ S_in S_out, pullOut (joinCfg e S_in S_out) = S_out := by
    intro S_in S_out
    ext ⟨w, ρ⟩
    simp only [pullOut, Finset.mem_filter, Finset.mem_univ, true_and, joinCfg, Finset.mem_union,
      Finset.mem_image, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro (⟨u, τ, _, heq, _⟩ | ⟨w', τ, hmem, heq, rfl⟩)
      · exact absurd heq (w.2 u)
      · have hw' : w' = w := Subtype.ext heq; subst hw'; exact hmem
    · intro hmem; exact Or.inr ⟨w, ρ, hmem, rfl, rfl⟩
  have hjoin : ∀ S, joinCfg e (pullIn S) (pullOut S) = S := by
    intro S
    ext ⟨w, ρ⟩
    simp only [joinCfg, pullIn, pullOut, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Prod.mk.injEq, Prod.exists]
    by_cases h : ∃ u : Q, e u = w
    · rcases h with ⟨u, rfl⟩
      constructor
      · rintro (⟨u', ρ', hmem, heq, rfl⟩ | ⟨w', ρ', _, heq, _⟩)
        · rw [e.injective heq] at hmem; exact hmem
        · exact absurd heq.symm (w'.2 u)
      · intro hmem; exact Or.inl ⟨u, ρ, hmem, rfl, rfl⟩
    · have hw : ∀ u : Q, e u ≠ w := fun u hu => h ⟨u, hu⟩
      constructor
      · rintro (⟨u', _, _, heq, _⟩ | ⟨w', ρ', hmem, rfl, rfl⟩)
        · exact absurd heq (hw u')
        · exact hmem
      · intro hmem; exact Or.inr ⟨⟨w, hw⟩, ρ, hmem, rfl, rfl⟩
  simp_rw [PiLp.inner_apply]
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun p _ => joinCfg e p.2 p.1) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro p₁ _ p₂ _ heq
    have h1 := congrArg pullOut heq
    have h2 := congrArg pullIn heq
    rw [hright, hright] at h1
    rw [hleft, hleft] at h2
    exact Prod.ext h1 h2
  · intro S _
    exact ⟨(pullOut S, pullIn S), Finset.mem_univ _, hjoin S⟩
  · intro p _
    dsimp only [sliceVec]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    have hsq := hg_sq (joinCfg e p.2 p.1)
    have hsqC : ((g_ord (joinCfg e p.2 p.1) : ℂ) * (g_ord (joinCfg e p.2 p.1) : ℂ)) = 1 := by
      exact_mod_cast hsq
    linear_combination (χ₂ (joinCfg e p.2 p.1) * (starRingEnd ℂ (χ₁ (joinCfg e p.2 p.1)))) * hsqC

lemma ptBoxOp_isPositive {Q : Type*} [Fintype Q] [DecidableEq Q] (e : Q ↪ V)
    (g_ord : Conf V → ℝ) (χ : Fock (V × Fin 2)) : (ptBoxOp e g_ord χ).IsPositive := by
  unfold ptBoxOp
  have hsum : ∀ s : Finset (Finset ({w : V // ∀ u : Q, e u ≠ w} × Fin 2)),
      (∑ S_out ∈ s, HubbardCoexistence.Phys.pureOp (sliceVec e g_ord χ S_out)).IsPositive := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact ⟨fun _ _ => by simp, fun _ => by simp⟩
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (CellMeas.pureOp_isPositive _).add ih
  exact hsum Finset.univ

lemma ptBoxOp_trace {Q : Type*} [Fintype Q] [DecidableEq Q] (e : Q ↪ V)
    {g_ord : Conf V → ℝ} (hg_sq : ∀ S, g_ord S * g_ord S = 1) (χ : Fock (V × Fin 2)) :
    LinearMap.trace ℂ (Fock (Q × Fin 2)) (ptBoxOp e g_ord χ) = ((‖χ‖ ^ 2 : ℝ) : ℂ) := by
  unfold ptBoxOp
  rw [map_sum]
  have htr : ∀ S_out, LinearMap.trace ℂ (Fock (Q × Fin 2))
      (HubbardCoexistence.Phys.pureOp (sliceVec e g_ord χ S_out)) =
      ⟪sliceVec e g_ord χ S_out, sliceVec e g_ord χ S_out⟫_ℂ := by
    intro S_out
    have h : HubbardCoexistence.Phys.pureOp (sliceVec e g_ord χ S_out) =
        (innerₛₗ ℂ (sliceVec e g_ord χ S_out)).smulRight (sliceVec e g_ord χ S_out) := by
      ext1 v; rfl
    rw [h, LinearMap.trace_smulRight]; simp
  simp_rw [htr]
  rw [sliceVec_inner_sum e hg_sq χ χ, inner_self_eq_norm_sq_to_K]
  simp

lemma stateExpect_ptBoxOp {Q : Type*} [Fintype Q] [DecidableEq Q] (e : Q ↪ V)
    {g_ord : Conf V → ℝ} (hg_sq : ∀ S, g_ord S * g_ord S = 1)
    (A_Q : Module.End ℂ (Fock (Q × Fin 2))) (A_V : Module.End ℂ (Fock (V × Fin 2)))
    (χ : Fock (V × Fin 2))
    (hslice : ∀ S_out, sliceVec e g_ord (A_V χ) S_out = A_Q (sliceVec e g_ord χ S_out)) :
    stateExpect A_Q (ptBoxOp e g_ord χ) = (⟪χ, A_V χ⟫_ℂ).re := by
  unfold ptBoxOp
  have hsum : stateExpect A_Q
      (∑ S_out, HubbardCoexistence.Phys.pureOp (sliceVec e g_ord χ S_out)) =
      ∑ S_out, stateExpect A_Q (HubbardCoexistence.Phys.pureOp (sliceVec e g_ord χ S_out)) := by
    have h := CellMeas.stateExpect_sum_real_smul A_Q Finset.univ
      (fun _ : Finset ({w : V // ∀ u : Q, e u ≠ w} × Fin 2) => (1 : ℝ))
      (fun S_out => HubbardCoexistence.Phys.pureOp (sliceVec e g_ord χ S_out))
    simpa using h
  rw [hsum]
  simp_rw [CellMeas.stateExpect_pureOp, ← hslice]
  rw [← Complex.re_sum, sliceVec_inner_sum e hg_sq χ (A_V χ)]

lemma ptBoxOp_range_le {Q : Type*} [Fintype Q] [DecidableEq Q] (e : Q ↪ V)
    (g_ord : Conf V → ℝ) (χ : Fock (V × Fin 2)) (n_Q : ℕ)
    (hproj : χ ∈ projectedSpace V)
    (hcount : ∀ S : Conf V, χ S ≠ 0 →
      ((Finset.univ.filter fun u : Q => (e u, (0 : Fin 2)) ∉ S ∧ (e u, (1 : Fin 2)) ∉ S).card) = n_Q) :
    LinearMap.range (ptBoxOp e g_ord χ) ≤
      projectedSpace Q ⊓ electronSector (Q × Fin 2) (Fintype.card Q - n_Q) := by
  have hmem_slice : ∀ S_out, sliceVec e g_ord χ S_out ∈
      projectedSpace Q ⊓ electronSector (Q × Fin 2) (Fintype.card Q - n_Q) := by
    intro S_out
    refine ⟨?_, ?_⟩
    · intro S_in hnd
      change (g_ord (joinCfg e S_in S_out) : ℂ) * χ (joinCfg e S_in S_out) = 0
      refine mul_eq_zero_of_right _ (hproj _ fun hndV => hnd fun u ⟨h0, h1⟩ => hndV (e u)
        ⟨(mem_joinCfg_in e S_in S_out u 0).mpr h0, (mem_joinCfg_in e S_in S_out u 1).mpr h1⟩)
    · intro S_in hcard
      change (g_ord (joinCfg e S_in S_out) : ℂ) * χ (joinCfg e S_in S_out) = 0
      by_cases hχ0 : χ (joinCfg e S_in S_out) = 0
      · rw [hχ0, mul_zero]
      · exfalso
        have hndV : NoDouble (joinCfg e S_in S_out) := by
          by_contra hbad; exact hχ0 (hproj _ hbad)
        have hndQ : NoDouble S_in := fun u ⟨h0, h1⟩ =>
          hndV (e u) ⟨(mem_joinCfg_in e S_in S_out u 0).mpr h0,
            (mem_joinCfg_in e S_in S_out u 1).mpr h1⟩
        have hempty_eq : emptySites S_in =
            Finset.univ.filter fun u : Q =>
              (e u, (0 : Fin 2)) ∉ joinCfg e S_in S_out ∧
              (e u, (1 : Fin 2)) ∉ joinCfg e S_in S_out := by
          ext u; simp [emptySites, mem_joinCfg_in]
        have hcnt := hcount (joinCfg e S_in S_out) hχ0
        rw [← hempty_eq] at hcnt
        have hsum := card_emptySites_of_noDouble hndQ
        omega
  rintro _ ⟨v, rfl⟩
  unfold ptBoxOp
  rw [LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun S_out _ => ?_
  exact CellMeas.pureOp_range_le (hmem_slice S_out) ⟨v, rfl⟩

lemma basisProb_ptBoxOp {Q : Type*} [Fintype Q] [DecidableEq Q] (e : Q ↪ V)
    {g_ord : Conf V → ℝ} (hg_sq : ∀ S, g_ord S * g_ord S = 1)
    (χ : Fock (V × Fin 2)) (S_in : Conf Q) :
    basisProb (ptBoxOp e g_ord χ) S_in =
      ∑ S_out : Finset ({w : V // ∀ u : Q, e u ≠ w} × Fin 2),
        ‖χ (joinCfg e S_in S_out)‖ ^ 2 := by
  unfold basisProb ptBoxOp
  rw [LinearMap.sum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun S_out _ => ?_
  change (⟪EuclideanSpace.single S_in (1 : ℂ),
      ⟪sliceVec e g_ord χ S_out, EuclideanSpace.single S_in (1 : ℂ)⟫_ℂ •
        sliceVec e g_ord χ S_out⟫_ℂ).re = _
  rw [inner_smul_right, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    map_one, one_mul, one_mul]
  change ((starRingEnd ℂ (sliceVec e g_ord χ S_out S_in)) * sliceVec e g_ord χ S_out S_in).re = _
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  dsimp only [sliceVec]
  rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, sq (g_ord _),
    hg_sq _, one_mul]

/-- Embedded graph of `G_Q` on `V` via `e : Q ↪ V`. -/
def embedGraph {Q : Type*} [DecidableEq Q] (e : Q ↪ V) (G_Q : SimpleGraph Q)
    [DecidableRel G_Q.Adj] : SimpleGraph V where
  Adj x y := ∃ u v : Q, e u = x ∧ e v = y ∧ G_Q.Adj u v
  symm := ⟨fun _ _ ⟨u, v, hu, hv, hadj⟩ => ⟨v, u, hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨u, v, hu, hv, hadj⟩ => hadj.ne (e.injective (hu.trans hv.symm))⟩

instance {Q : Type*} [Fintype Q] [DecidableEq Q] (e : Q ↪ V) (G_Q : SimpleGraph Q)
    [DecidableRel G_Q.Adj] : DecidableRel (embedGraph e G_Q).Adj := fun x y => by
  unfold embedGraph; infer_instance

lemma sliceVec_hoppingOp_embed {Q : Type*} [Fintype Q] [DecidableEq Q] (e : Q ↪ V)
    {g_ord : Conf V → ℝ} (hg_sq : ∀ S, g_ord S * g_ord S = 1)
    (hg_hop : ∀ a b S, b ∈ S → a ∉ S →
      hopAmp (boxSignRule e) a b S =
        g_ord (hopTo a b S) * g_ord S * hopAmp (stdSign (V × Fin 2)) a b S)
    (G_Q : SimpleGraph Q) [DecidableRel G_Q.Adj]
    (χ : Fock (V × Fin 2)) (S_out : Finset ({w : V // ∀ u : Q, e u ≠ w} × Fin 2)) :
    sliceVec e g_ord (hoppingOp (embedGraph e G_Q) χ) S_out =
      hoppingOp G_Q (sliceVec e g_ord χ S_out) := by
  have hneg : ∀ ψ : Fock (V × Fin 2), sliceVec e g_ord (-ψ) S_out = -sliceVec e g_ord ψ S_out := by
    intro ψ; ext S_in; simp [sliceVec]
  unfold hoppingOp
  rw [LinearMap.neg_apply, LinearMap.neg_apply, hneg]
  congr 1
  simp only [LinearMap.sum_apply]
  rw [sliceVec_sum]
  have hsum_V :
      (∑ x : V, sliceVec e g_ord
        (∑ y : V, (if (embedGraph e G_Q).Adj x y then
          ∑ σ : Fin 2, create (x, σ) * annihilate (y, σ) else 0) χ) S_out) =
      ∑ u : Q, ∑ v : Q,
        if G_Q.Adj u v then
          ∑ σ : Fin 2, (create (u, σ) * annihilate (v, σ)) (sliceVec e g_ord χ S_out)
        else 0 := by
    have hfilt_x : (∑ x : V, sliceVec e g_ord
        (∑ y : V, (if (embedGraph e G_Q).Adj x y then
          ∑ σ : Fin 2, create (x, σ) * annihilate (y, σ) else 0) χ) S_out) =
        ∑ x ∈ Finset.univ.image e, sliceVec e g_ord
        (∑ y : V, (if (embedGraph e G_Q).Adj x y then
          ∑ σ : Fin 2, create (x, σ) * annihilate (y, σ) else 0) χ) S_out := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hnx => ?_
      have h0 : ∀ y : V, ¬(embedGraph e G_Q).Adj x y := fun y ⟨u, _, hu, _, _⟩ =>
        hnx (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩)
      have hsum0 : (∑ y : V, (if (embedGraph e G_Q).Adj x y then
          ∑ σ : Fin 2, create (x, σ) * annihilate (y, σ) else 0) χ) = 0 :=
        Finset.sum_eq_zero fun y _ => by rw [ite_eq_right (h0 y)]; rfl
      rw [hsum0]; ext S_in; simp [sliceVec]
    rw [hfilt_x, Finset.sum_image (fun u₁ _ u₂ _ h => e.injective h)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [sliceVec_sum]
    have hfilt_y : (∑ y : V, sliceVec e g_ord
        ((if (embedGraph e G_Q).Adj (e u) y then
          ∑ σ : Fin 2, create (e u, σ) * annihilate (y, σ) else 0) χ) S_out) =
        ∑ y ∈ Finset.univ.image e, sliceVec e g_ord
        ((if (embedGraph e G_Q).Adj (e u) y then
          ∑ σ : Fin 2, create (e u, σ) * annihilate (y, σ) else 0) χ) S_out := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hny => ?_
      have h0 : ¬(embedGraph e G_Q).Adj (e u) y := fun ⟨_, v, _, hv, _⟩ =>
        hny (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, hv⟩)
      rw [ite_eq_right h0]; ext S_in; simp [sliceVec]
    rw [hfilt_y, Finset.sum_image (fun v₁ _ v₂ _ h => e.injective h)]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hadj_iff : (embedGraph e G_Q).Adj (e u) (e v) ↔ G_Q.Adj u v := by
      constructor
      · rintro ⟨u', v', hu', hv', h⟩
        rw [← e.injective hu', ← e.injective hv']; exact h
      · intro h; exact ⟨u, v, rfl, rfl, h⟩
    by_cases h : G_Q.Adj u v
    · rw [ite_eq_left (hadj_iff.mpr h), ite_eq_left h]
      simp only [LinearMap.sum_apply]
      rw [sliceVec_sum]
      exact Finset.sum_congr rfl fun σ _ => sliceVec_create_annihilate e hg_sq hg_hop χ S_out u v σ σ
    · rw [ite_eq_right (mt hadj_iff.mp h), ite_eq_right h]
      ext S_in; simp [sliceVec]
  rw [hsum_V]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h : G_Q.Adj u v
  · rw [ite_eq_left h, ite_eq_left h]; simp [LinearMap.sum_apply]
  · rw [ite_eq_right h, ite_eq_right h]; rfl

lemma sliceVec_singletOp {Q : Type*} [Fintype Q] [DecidableEq Q] (e : Q ↪ V)
    {g_ord : Conf V → ℝ} (hg_sq : ∀ S, g_ord S * g_ord S = 1)
    (hg_hop : ∀ a b S, b ∈ S → a ∉ S →
      hopAmp (boxSignRule e) a b S =
        g_ord (hopTo a b S) * g_ord S * hopAmp (stdSign (V × Fin 2)) a b S)
    (u v : Q) (χ : Fock (V × Fin 2))
    (S_out : Finset ({w : V // ∀ u : Q, e u ≠ w} × Fin 2)) :
    sliceVec e g_ord (singletOp (e u) (e v) χ) S_out =
      singletOp u v (sliceVec e g_ord χ S_out) := by
  have hsite : ∀ (w : Q) (ψ : Fock (V × Fin 2)),
      sliceVec e g_ord (siteNumber (e w) ψ) S_out = siteNumber w (sliceVec e g_ord ψ S_out) := by
    intro w ψ
    unfold siteNumber
    simp only [LinearMap.sum_apply]
    rw [sliceVec_sum]
    exact Finset.sum_congr rfl fun σ _ => sliceVec_create_annihilate e hg_sq hg_hop ψ S_out w w σ σ
  have hsingle : ∀ (w : Q) (ψ : Fock (V × Fin 2)),
      sliceVec e g_ord (singleOp (e w) ψ) S_out = singleOp w (sliceVec e g_ord ψ S_out) := by
    intro w ψ
    unfold singleOp
    rw [Module.End.mul_apply, Module.End.mul_apply, hsite w,
      LinearMap.sub_apply, LinearMap.sub_apply, sliceVec_sub, hsite w]
    have h2 : sliceVec e g_ord ((2 : Module.End ℂ (Fock (V × Fin 2))) ψ) S_out =
        (2 : Module.End ℂ (Fock (Q × Fin 2))) (sliceVec e g_ord ψ S_out) := by
      rw [show (2 : Module.End ℂ (Fock (V × Fin 2))) = 1 + 1 from one_add_one_eq_two.symm,
        show (2 : Module.End ℂ (Fock (Q × Fin 2))) = 1 + 1 from one_add_one_eq_two.symm,
        LinearMap.add_apply, LinearMap.add_apply, sliceVec_add]
      rfl
    rw [h2]
  have hspin : ∀ (a : Fin 3) (w : Q) (ψ : Fock (V × Fin 2)),
      sliceVec e g_ord (spinOp a (e w) ψ) S_out = spinOp a w (sliceVec e g_ord ψ S_out) := by
    intro a w ψ
    unfold spinOp
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    rw [sliceVec_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [sliceVec_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [sliceVec_smul, sliceVec_create_annihilate e hg_sq hg_hop]
  unfold singletOp
  rw [LinearMap.sub_apply, LinearMap.sub_apply, sliceVec_sub,
    LinearMap.smul_apply, LinearMap.smul_apply, sliceVec_smul,
    Module.End.mul_apply, Module.End.mul_apply, hsingle u, hsingle v]
  congr 1
  simp only [LinearMap.sum_apply, Module.End.mul_apply]
  rw [sliceVec_sum]
  refine Finset.sum_congr rfl fun a _ => by rw [hspin a u, hspin a v]

private lemma inner_projectionOp_of_mem {W : Type*} [Fintype W] [DecidableEq W]
    (ψ₁ ψ₂ : Fock (W × Fin 2)) (h₁ : ψ₁ ∈ projectedSpace W) :
    ⟪ψ₁, projectionOp W ψ₂⟫_ℂ = ⟪ψ₁, ψ₂⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [RCLike.inner_apply]
  change (if NoDouble S then ψ₂ S else 0) * starRingEnd ℂ (ψ₁ S) = ψ₂ S * starRingEnd ℂ (ψ₁ S)
  by_cases hnd : NoDouble S
  · rw [ite_eq_left hnd]
  · rw [ite_eq_right hnd, h₁ S hnd, map_zero, mul_zero, mul_zero]

lemma stateExpect_ptBoxOp_tJOp {Q : Type*} [Fintype Q] [DecidableEq Q] (e : Q ↪ V)
    {g_ord : Conf V → ℝ} (hg_sq : ∀ S, g_ord S * g_ord S = 1)
    (hg_hop : ∀ a b S, b ∈ S → a ∉ S →
      hopAmp (boxSignRule e) a b S =
        g_ord (hopTo a b S) * g_ord S * hopAmp (stdSign (V × Fin 2)) a b S)
    (G_Q : SimpleGraph Q) [DecidableRel G_Q.Adj] (J : ℝ)
    (χ : Fock (V × Fin 2)) (hproj : χ ∈ projectedSpace V) :
    stateExpect (tJOp G_Q J) (ptBoxOp e g_ord χ) =
      (⟪χ, tJOp (embedGraph e G_Q) J χ⟫_ℂ).re := by
  have hproj_slice : ∀ S_out, sliceVec e g_ord χ S_out ∈ projectedSpace Q := by
    intro S_out S_in hnd
    change (g_ord (joinCfg e S_in S_out) : ℂ) * χ (joinCfg e S_in S_out) = 0
    exact mul_eq_zero_of_right _ (hproj _ fun hndV => hnd fun u ⟨h0, h1⟩ =>
      hndV (e u) ⟨(mem_joinCfg_in e S_in S_out u 0).mpr h0,
        (mem_joinCfg_in e S_in S_out u 1).mpr h1⟩)
  unfold ptBoxOp
  have hsum : stateExpect (tJOp G_Q J)
      (∑ S_out, HubbardCoexistence.Phys.pureOp (sliceVec e g_ord χ S_out)) =
      ∑ S_out, stateExpect (tJOp G_Q J)
        (HubbardCoexistence.Phys.pureOp (sliceVec e g_ord χ S_out)) := by
    have h := CellMeas.stateExpect_sum_real_smul (tJOp G_Q J) Finset.univ
      (fun _ : Finset ({w : V // ∀ u : Q, e u ≠ w} × Fin 2) => (1 : ℝ))
      (fun S_out => HubbardCoexistence.Phys.pureOp (sliceVec e g_ord χ S_out))
    simpa using h
  rw [hsum]
  simp_rw [CellMeas.stateExpect_pureOp]
  rw [← Complex.re_sum]
  congr 1
  have hinner_eq : ∀ S_out,
      ⟪sliceVec e g_ord χ S_out, tJOp G_Q J (sliceVec e g_ord χ S_out)⟫_ℂ =
      ⟪sliceVec e g_ord χ S_out, sliceVec e g_ord (hoppingOp (embedGraph e G_Q) χ -
        ((J / 2 : ℝ) : ℂ) • ∑ x : V, ∑ y : V,
          if (embedGraph e G_Q).Adj x y then singletOp x y χ else 0) S_out⟫_ℂ := by
    intro S_out
    unfold tJOp
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      projectionOp_eq_self (hproj_slice S_out), inner_sub_right,
      inner_projectionOp_of_mem _ _ (hproj_slice S_out), sliceVec_sub, sliceVec_smul,
      inner_sub_right, sliceVec_hoppingOp_embed e hg_sq hg_hop G_Q χ S_out]
    congr 1
    rw [LinearMap.smul_apply, inner_smul_right, inner_smul_right]
    congr 1
    simp only [LinearMap.sum_apply]
    rw [sliceVec_sum]
    have hfilt_x : (∑ x : V, sliceVec e g_ord
        (∑ y : V, if (embedGraph e G_Q).Adj x y then singletOp x y χ else 0) S_out) =
        ∑ u : Q, ∑ v : Q, if G_Q.Adj u v then singletOp u v (sliceVec e g_ord χ S_out) else 0 := by
      have hx : (∑ x : V, sliceVec e g_ord
          (∑ y : V, if (embedGraph e G_Q).Adj x y then singletOp x y χ else 0) S_out) =
          ∑ x ∈ Finset.univ.image e, sliceVec e g_ord
          (∑ y : V, if (embedGraph e G_Q).Adj x y then singletOp x y χ else 0) S_out := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hnx => ?_
        have h0 : ∀ y, ¬(embedGraph e G_Q).Adj x y := fun y ⟨u, _, hu, _, _⟩ =>
          hnx (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩)
        have hs0 : (∑ y : V, if (embedGraph e G_Q).Adj x y then singletOp x y χ else 0) = 0 :=
          Finset.sum_eq_zero fun y _ => ite_eq_right (h0 y)
        rw [hs0]; ext S_in; simp [sliceVec]
      rw [hx, Finset.sum_image (fun u₁ _ u₂ _ h => e.injective h)]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [sliceVec_sum]
      have hy : (∑ y : V, sliceVec e g_ord
          (if (embedGraph e G_Q).Adj (e u) y then singletOp (e u) y χ else 0) S_out) =
          ∑ y ∈ Finset.univ.image e, sliceVec e g_ord
          (if (embedGraph e G_Q).Adj (e u) y then singletOp (e u) y χ else 0) S_out := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hny => ?_
        have h0 : ¬(embedGraph e G_Q).Adj (e u) y := fun ⟨_, v, _, hv, _⟩ =>
          hny (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, hv⟩)
        rw [ite_eq_right h0]; ext S_in; simp [sliceVec]
      rw [hy, Finset.sum_image (fun v₁ _ v₂ _ h => e.injective h)]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hadj_iff : (embedGraph e G_Q).Adj (e u) (e v) ↔ G_Q.Adj u v :=
        ⟨fun ⟨u', v', hu', hv', h⟩ => by rw [← e.injective hu', ← e.injective hv']; exact h,
         fun h => ⟨u, v, rfl, rfl, h⟩⟩
      by_cases h : G_Q.Adj u v
      · rw [ite_eq_left (hadj_iff.mpr h), ite_eq_left h,
          sliceVec_singletOp e hg_sq hg_hop u v χ S_out]
      · rw [ite_eq_right (mt hadj_iff.mp h), ite_eq_right h]; ext S_in; simp [sliceVec]
    rw [hfilt_x]
    congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases h : G_Q.Adj u v <;> simp [h]
  simp_rw [hinner_eq]
  rw [sliceVec_inner_sum e hg_sq]
  unfold tJOp
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    projectionOp_eq_self hproj, inner_sub_right, inner_sub_right, inner_projectionOp_of_mem _ _ hproj]
  congr 2
  rw [LinearMap.smul_apply]
  congr 1
  simp only [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : (embedGraph e G_Q).Adj x y <;> simp [h]

/-- Undoped exchange bound on an induced subgraph `V_sub ⊆ V` for a vector with zero holes in `V_sub`. -/
lemma exchange_on_undoped_subset_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hb : Bipartite G) (V_sub : Finset V) (φ : TJConf V → ℂ)
    (hnohole : ∀ η : TJConf V, φ η ≠ 0 → ∀ x ∈ V_sub, η x ≠ none) :
    (1 / 2 : ℝ) * ∑ x : V, ∑ y : V,
        (if G.Adj x y ∧ x ∈ V_sub ∧ y ∈ V_sub then sngl x y φ else 0) ≤
      undopedMax (G.induce {x : V | x ∈ V_sub}) * nsq φ := by
  have hbip_ind : Bipartite (G.induce {x : V | x ∈ V_sub}) := by
    rcases hb with ⟨ε, hε⟩
    exact ⟨fun x => ε x.1, fun x y hxy => hε x.1 y.1 hxy⟩
  rw [HubbardCoexistence.Phys.undopedMax_eq _ hbip_ind]
  -- Split `TJConf V ≃ TJConf {x : V // x ∈ V_sub} × TJConf {x : V // x ∉ V_sub}`
  let combine : TJConf {x : V // x ∈ V_sub} → TJConf {x : V // x ∉ V_sub} → TJConf V :=
    fun η₁ η₂ x => if hx : x ∈ V_sub then η₁ ⟨x, hx⟩ else η₂ ⟨x, hx⟩
  let Φ : TJConf {x : V // x ∈ V_sub} → PiLp 2 (fun _ : TJConf {x : V // x ∉ V_sub} => ℂ) :=
    fun η₁ => WithLp.toLp 2 fun η₂ => φ (combine η₁ η₂)
  have hsupp : SuppOn (fun η₁ => (holes η₁).card = 0) Φ := by
    intro η₁ hne
    ext η₂
    change φ (combine η₁ η₂) = 0
    by_contra h0
    have hnonempty : (holes η₁).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    rcases hnonempty with ⟨x, hx⟩
    have hxnone : η₁ x = none := Exclusion.mem_holes.mp hx
    have hcomb : combine η₁ η₂ x.1 = none := by simp [combine, x.2, hxnone]
    exact hnohole (combine η₁ η₂) h0 x.1 x.2 hcomb
  have hle := Crossover.qf_exchange_le (G.induce {x : V | x ∈ V_sub}) hsupp
  have hnsq : nsq Φ = nsq φ := by
    unfold nsq
    simp_rw [PiLp.norm_sq_eq_of_L2]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => combine p.1 p.2) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ _ p₂ _ heq
      refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
      · have := congrFun heq x.1; simpa [combine, x.2] using this
      · have := congrFun heq x.1; simpa [combine, x.2] using this
    · intro η _
      refine ⟨(fun x => η x.1, fun x => η x.1), Finset.mem_univ _, ?_⟩
      funext x; by_cases hx : x ∈ V_sub <;> simp [combine, hx]
    · intro _ _; rfl
  have hqf : qf (exchangeMat (G.induce {x : V | x ∈ V_sub})) Φ =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V,
        if G.Adj x y ∧ x ∈ V_sub ∧ y ∈ V_sub then sngl x y φ else 0 := by
    rw [Crossover.qf_exchangeMat]
    congr 1
    have hsngl_eq : ∀ u v : {x : V // x ∈ V_sub}, sngl u v Φ = sngl u.1 v.1 φ := by
      intro u v
      unfold sngl
      have hswap : ∀ η₁ η₂, combine (swapAt u v η₁) η₂ = swapAt u.1 v.1 (combine η₁ η₂) := by
        intro η₁ η₂
        funext x
        by_cases hx : x ∈ V_sub
        · by_cases hxu : x = u.1
          · subst hxu
            simp only [combine, hx, dite_true, swapAt_left, show (⟨u.1, hx⟩ : {x // x ∈ V_sub}) = u from rfl,
              u.2, v.2]
          · by_cases hxv : x = v.1
            · subst hxv
              simp only [combine, hx, dite_true, swapAt_right, show (⟨v.1, hx⟩ : {x // x ∈ V_sub}) = v from rfl,
                u.2, v.2]
            · have h1 : (⟨x, hx⟩ : {x // x ∈ V_sub}) ≠ u := fun h => hxu (congrArg Subtype.val h)
              have h2 : (⟨x, hx⟩ : {x // x ∈ V_sub}) ≠ v := fun h => hxv (congrArg Subtype.val h)
              simp [combine, hx, swapAt_of_ne h1 h2, swapAt_of_ne hxu hxv]
        · have hxu : x ≠ u.1 := fun h => hx (h ▸ u.2)
          have hxv : x ≠ v.1 := fun h => hx (h ▸ v.2)
          simp [combine, hx, swapAt_of_ne hxu hxv]
      have hterm : ∀ η₁,
          (if η₁ u ≠ none ∧ η₁ v ≠ none then ‖Φ (swapAt u v η₁) - Φ η₁‖ ^ 2 / 4 else 0) =
          ∑ η₂, if combine η₁ η₂ u.1 ≠ none ∧ combine η₁ η₂ v.1 ≠ none then
            ‖φ (swapAt u.1 v.1 (combine η₁ η₂)) - φ (combine η₁ η₂)‖ ^ 2 / 4 else 0 := by
        intro η₁
        have hu : combine η₁ = fun η₂ x => if hx : x ∈ V_sub then η₁ ⟨x, hx⟩ else η₂ ⟨x, hx⟩ := rfl
        by_cases hc : η₁ u ≠ none ∧ η₁ v ≠ none
        · rw [ite_eq_left hc, PiLp.norm_sq_eq_of_L2, Finset.sum_div]
          refine Finset.sum_congr rfl fun η₂ _ => ?_
          have hc' : combine η₁ η₂ u.1 ≠ none ∧ combine η₁ η₂ v.1 ≠ none := by
            simpa [combine, u.2, v.2] using hc
          rw [ite_eq_left hc', PiLp.sub_apply]
          simp only [Φ, hswap]
        · rw [ite_eq_right hc]
          symm
          refine Finset.sum_eq_zero fun η₂ _ => ?_
          have hc' : ¬(combine η₁ η₂ u.1 ≠ none ∧ combine η₁ η₂ v.1 ≠ none) := by
            simpa [combine, u.2, v.2] using hc
          rw [ite_eq_right hc']
      simp_rw [hterm]
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun p _ => combine p.1 p.2) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ _ p₂ _ heq
        refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
        · have := congrFun heq x.1; simpa [combine, x.2] using this
        · have := congrFun heq x.1; simpa [combine, x.2] using this
      · intro η _
        refine ⟨(fun x => η x.1, fun x => η x.1), Finset.mem_univ _, ?_⟩
        funext x; by_cases hx : x ∈ V_sub <;> simp [combine, hx]
      · intro _ _; rfl
    simp_rw [hsngl_eq]
    -- Reindex subtype sums to `V`
    have hsum_sub : ∀ f : V → ℝ,
        (∑ u : {x : V // x ∈ V_sub}, f u.1) = ∑ x : V, if x ∈ V_sub then f x else 0 := by
      intro f
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
      · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩
      · intro u₁ _ u₂ _ h; exact Subtype.ext h
      · intro x hx; exact ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    change ∑ u : {x : V // x ∈ V_sub}, ∑ v : {y : V // y ∈ V_sub},
        (if G.Adj u.1 v.1 then sngl u.1 v.1 φ else 0) = _
    rw [hsum_sub (fun x => ∑ v : {y : V // y ∈ V_sub}, if G.Adj x v.1 then sngl x v.1 φ else 0)]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ V_sub
    · rw [ite_eq_left hx, hsum_sub (fun y => if G.Adj x y then sngl x y φ else 0)]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ V_sub <;> by_cases hadj : G.Adj x y <;> simp [hx, hy, hadj]
    · rw [ite_eq_right hx]
      symm
      exact Finset.sum_eq_zero fun y _ => by simp [hx]
  rw [← hqf, ← hnsq]
  exact hle

/-- Conditional spin bound `0 ≤ condBoxSpinSq ρ X W / ((1/2)|W|)^2 ≤ 3` whenever `1 ≤ |W|`. -/
lemma condBoxSpinSq_div_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (ρ : Module.End ℂ (Fock (V × Fin 2))) (hpos : ρ.IsPositive)
    (X W : Finset V) (hW : 1 ≤ W.card) :
    0 ≤ condBoxSpinSq ρ X W / ((1 / 2 : ℝ) * (W.card : ℝ)) ^ 2 ∧
    condBoxSpinSq ρ X W / ((1 / 2 : ℝ) * (W.card : ℝ)) ^ 2 ≤ 3 := by
  have hWpos : (0 : ℝ) < (1 / 2 : ℝ) * (W.card : ℝ) := by
    have : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  unfold condBoxSpinSq
  split_ifs with h0
  · simp
  · have hpX_nn : 0 ≤ holeSetProb ρ X :=
      Finset.sum_nonneg fun S _ => by split_ifs; exacts [basisProb_nonneg hpos S, le_rfl]
    have hpX_pos : 0 < holeSetProb ρ X := lt_of_le_of_ne hpX_nn (Ne.symm h0)
    -- Construct normalized conditioned state `ρ_X = P(X)^{-1} P_X ρ P_X`
    have hP_sym : (holeSetProj X).IsSymmetric := by
      intro ψ χ
      rw [PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [RCLike.inner_apply]
      change χ S * starRingEnd ℂ (if emptySites S = X then ψ S else 0) =
        (if emptySites S = X then χ S else 0) * starRingEnd ℂ (ψ S)
      split_ifs <;> simp
    have hP_idem : holeSetProj X * holeSetProj X = holeSetProj X := by
      ext ψ S
      change (if emptySites S = X then (if emptySites S = X then ψ S else 0) else 0) =
        if emptySites S = X then ψ S else 0
      split_ifs <;> rfl
    let ρX : Module.End ℂ (Fock (V × Fin 2)) :=
      ((holeSetProb ρ X)⁻¹ : ℂ) • (holeSetProj X * ρ * holeSetProj X)
    have hρX_pos : ρX.IsPositive := by
      constructor
      · intro ψ χ
        dsimp only [ρX]
        rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
          ← Complex.ofReal_inv, Complex.conj_ofReal]
        congr 1
        simp only [Module.End.mul_apply]
        rw [hP_sym, hpos.isSymmetric, ← hP_sym]
      · intro ψ
        dsimp only [ρX]
        rw [LinearMap.smul_apply, inner_smul_left, ← Complex.ofReal_inv, Complex.conj_ofReal]
        have h1 : ⟪(holeSetProj X * ρ * holeSetProj X) ψ, ψ⟫_ℂ =
            ⟪ρ (holeSetProj X ψ), holeSetProj X ψ⟫_ℂ := by
          simp only [Module.End.mul_apply]; exact hP_sym _ _
        rw [h1]
        have h2 := hpos.2 (holeSetProj X ψ)
        change 0 ≤ (((holeSetProb ρ X)⁻¹ : ℝ) * ⟪ρ (holeSetProj X ψ), holeSetProj X ψ⟫_ℂ).re
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_nonneg (inv_nonneg.mpr hpX_pos.le) h2
    have hρX_tr : LinearMap.trace ℂ _ ρX = 1 := by
      dsimp only [ρX]
      rw [map_smul, smul_eq_mul, LinearMap.trace_mul_cycle, hP_idem]
      have htr_P : LinearMap.trace ℂ (Fock (V × Fin 2)) (holeSetProj X * ρ) =
          (holeSetProb ρ X : ℂ) := by
        let b : OrthonormalBasis (Conf V) ℂ (Fock (V × Fin 2)) :=
          EuclideanSpace.basisFun (Conf V) ℂ
        rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
        unfold holeSetProb basisProb
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        have hbS : b S = EuclideanSpace.single S (1 : ℂ) := by
          ext T
          simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
        have hdiag : (LinearMap.toMatrix b.toBasis b.toBasis (holeSetProj X * ρ)).diag S =
            ⟪EuclideanSpace.single S (1 : ℂ), (holeSetProj X * ρ) (EuclideanSpace.single S (1 : ℂ))⟫_ℂ := by
          rw [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.coe_toBasis,
            b.repr_apply_apply, hbS]
        rw [hdiag, Module.End.mul_apply, ← hP_sym]
        have hPS : holeSetProj X (EuclideanSpace.single S (1 : ℂ)) =
            if emptySites S = X then EuclideanSpace.single S (1 : ℂ) else 0 := by
          ext T
          change (if emptySites T = X then (EuclideanSpace.single S (1 : ℂ)) T else 0) = _
          by_cases hTS : T = S
          · subst hTS; split_ifs <;> simp
          · split_ifs <;> simp [EuclideanSpace.single, hTS]
        rw [hPS]
        have hdef_empty : (Finset.univ.filter fun y : V => (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S) =
            emptySites S := rfl
        rw [hdef_empty]
        by_cases hSX : emptySites S = X
        · rw [ite_eq_left hSX, ite_eq_left hSX]
          have hreal : (⟪EuclideanSpace.single S (1 : ℂ), ρ (EuclideanSpace.single S (1 : ℂ))⟫_ℂ).im = 0 := by
            have hsym := hpos.isSymmetric (EuclideanSpace.single S (1 : ℂ)) (EuclideanSpace.single S (1 : ℂ))
            have hconj := inner_conj_symm (𝕜 := ℂ)
              (EuclideanSpace.single S (1 : ℂ)) (ρ (EuclideanSpace.single S (1 : ℂ)))
            have hEq : starRingEnd ℂ ⟪EuclideanSpace.single S (1 : ℂ), ρ (EuclideanSpace.single S (1 : ℂ))⟫_ℂ =
                ⟪EuclideanSpace.single S (1 : ℂ), ρ (EuclideanSpace.single S (1 : ℂ))⟫_ℂ :=
              (congrArg (starRingEnd ℂ) hsym.symm).trans hconj
            exact Complex.conj_eq_iff_im.mp hEq
          exact Complex.ext rfl (by simp [hreal])
        · rw [ite_eq_right hSX, ite_eq_right hSX, inner_zero_left, Complex.ofReal_zero]
      rw [htr_P]
      exact_mod_cast inv_mul_cancel₀ hpX_pos.ne'
    have hexp_eq : stateExpect (holeSetProj X * boxSpinSq W * holeSetProj X) ρ / holeSetProb ρ X =
        stateExpect (boxSpinSq W) ρX := by
      unfold stateExpect ρX
      rw [mul_smul_comm, map_smul, smul_eq_mul, ← Complex.ofReal_inv, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, div_eq_inv_mul]
      congr 2
      have htr_cyc : LinearMap.trace ℂ (Fock (V × Fin 2)) (holeSetProj X * boxSpinSq W * holeSetProj X * ρ) =
          LinearMap.trace ℂ (Fock (V × Fin 2)) (boxSpinSq W * (holeSetProj X * ρ * holeSetProj X)) := by
        calc LinearMap.trace ℂ (Fock (V × Fin 2)) (holeSetProj X * boxSpinSq W * holeSetProj X * ρ)
            = LinearMap.trace ℂ (Fock (V × Fin 2)) (holeSetProj X * (boxSpinSq W * (holeSetProj X * ρ))) := by
              simp only [mul_assoc]
          _ = LinearMap.trace ℂ (Fock (V × Fin 2)) ((boxSpinSq W * (holeSetProj X * ρ)) * holeSetProj X) :=
              LinearMap.trace_mul_comm (R := ℂ) _ _
          _ = LinearMap.trace ℂ (Fock (V × Fin 2)) (boxSpinSq W * (holeSetProj X * ρ * holeSetProj X)) := by
              simp only [mul_assoc]
      exact htr_cyc
    rw [hexp_eq]
    have hnn_S : 0 ≤ stateExpect (boxSpinSq W) ρX := by
      -- `boxSpinSq W = ∑ a, (boxSpinComp W a)^2`, positive!
      have hcsym : ∀ a : Fin 3, (boxSpinComp W a).IsSymmetric := by
        intro a
        have hspin_sym : ∀ x : V, (spinOp a x).IsSymmetric := by
          intro x
          -- `spinOp` is symmetric
          intro ψ χ
          unfold spinOp
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, sum_inner,
            inner_smul_left, inner_smul_right]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
          have hpauli : starRingEnd ℂ (pauli a τ σ / 2) = pauli a σ τ / 2 := by
            fin_cases a <;> fin_cases σ <;> fin_cases τ <;> simp [pauli, map_div₀, map_ofNat]
          rw [hpauli]
          congr 1
          rw [Module.End.mul_apply, Module.End.mul_apply]
          change ⟪create (x, τ) (annihilate (x, σ) ψ), χ⟫_ℂ =
            ⟪ψ, create (x, σ) (annihilate (x, τ) χ)⟫_ℂ
          unfold create
          rw [LinearMap.adjoint_inner_left, ← LinearMap.adjoint_inner_right]
        intro ψ χ
        unfold boxSpinComp
        simp only [LinearMap.sum_apply, inner_sum, sum_inner]
        exact Finset.sum_congr rfl fun x _ => hspin_sym x ψ χ
      obtain ⟨k, w, ψ, hw, _, hdec⟩ := CellMeas.density_spectral_decomp hρX_pos hρX_tr
        (K := ⊤) (fun _ _ => trivial)
      rw [hdec.2, CellMeas.stateExpect_sum_real_smul]
      refine Finset.sum_nonneg fun i _ => mul_nonneg (hw i) ?_
      rw [CellMeas.stateExpect_pureOp]
      unfold boxSpinSq
      simp only [LinearMap.sum_apply, inner_sum, Complex.re_sum]
      refine Finset.sum_nonneg fun a _ => ?_
      rw [Module.End.mul_apply, ← hcsym a]
      exact inner_self_nonneg (𝕜 := ℂ) (x := boxSpinComp W a (ψ i))
    have hub := (HubbardFerro.Spins.boxSpinSq_le_upper W ρX hρX_pos hρX_tr).1
    constructor
    · exact div_nonneg hnn_S (sq_nonneg _)
    · rw [div_le_iff₀ (sq_pos_of_pos hWpos)]
      have hW1 : (1 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW
      nlinarith

end GaugeAndPartialTrace

/-! ## Window geometry, box diameter, and Proposition 5.1 (`prop:localize`) -/

section Proposition51

/-- Two sites in the same shifted box of sides `≤ 2q` have `torusMaxDist ≤ 2q`. -/
lemma torusMaxDist_le_of_same_box {d L q : ℕ} [NeZero L] (hq : 1 ≤ q) (h2q : 2 * q < L)
    (s x y : Site d L) (hsame : siteBox hq h2q s x = siteBox hq h2q s y) :
    torusMaxDist x y ≤ 2 * q := by
  unfold torusMaxDist
  refine Finset.sup_le fun j _ => ?_
  have h1 := mem_intervalOf hq h2q (ZMod.val_lt (x j - s j))
  have h2 := mem_intervalOf hq h2q (ZMod.val_lt (y j - s j))
  have hsb : intervalOf L q (x j - s j).val = intervalOf L q (y j - s j).val := by
    have := congrFun hsame j
    simpa [siteBox, Fin.ext_iff] using this
  rw [← hsb] at h2
  have hside := (intervalSide_bounds hq h2q (intervalOf_lt hq h2q (u := (x j - s j).val))).2
  set a := (x j - s j).val
  set b := (y j - s j).val
  have hsub : x j - y j = (x j - s j) - (y j - s j) := by ring
  rw [hsub]
  rcases le_total b a with hba | hab
  · have hdiff : (a - b : ℕ) < L := by
      have := ZMod.val_lt (x j - s j); omega
    have hval : ((x j - s j) - (y j - s j)).val = a - b := by
      have hcast : ((x j - s j) - (y j - s j) : ZMod L) = ((a - b : ℕ) : ZMod L) := by
        rw [Nat.cast_sub hba, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hdiff]
    rw [hval]
    exact le_trans (min_le_left _ _) (by omega)
  · have hdiff : (b - a : ℕ) < L := by
      have := ZMod.val_lt (y j - s j); omega
    by_cases heq : a = b
    · have h0 : (x j - s j) - (y j - s j) = 0 := by
        have : x j - s j = y j - s j := ZMod.val_injective L heq
        rw [this, sub_self]
      rw [h0, ZMod.val_zero]; exact le_trans (min_le_left _ _) (by omega)
    · have hval : ((x j - s j) - (y j - s j)).val = L - (b - a) := by
        have hcast : ((x j - s j) - (y j - s j) : ZMod L) = ((L - (b - a) : ℕ) : ZMod L) := by
          rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_sub hab,
            ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          ring
        rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [hval]
      exact le_trans (min_le_right _ _) (by omega)

/-- `windowCoord` recovers an integer `k ∈ [-L/2, L/2)` from `(k : ZMod L)`. -/
lemma windowCoord_intCast {L : ℕ} [NeZero L] {k : ℤ}
    (hlo : -(L : ℤ) ≤ 2 * k) (hhi : 2 * k < (L : ℤ)) :
    windowCoord (L := L) (k : ZMod L) = k := by
  have hLpos : 0 < L := NeZero.pos L
  unfold windowCoord
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    have hkL : k < L := by omega
    rw [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hkL, ite_eq_left (by omega)]
  · push Not at hk
    set m : ℕ := (k + (L : ℤ)).toNat
    have hm_int : (m : ℤ) = k + (L : ℤ) := Int.toNat_of_nonneg (by omega)
    have hmL : m < L := by omega
    have hcast : (k : ZMod L) = (m : ZMod L) := by
      have : (m : ZMod L) = ((k + (L : ℤ) : ℤ) : ZMod L) := by
        rw [← hm_int, Int.cast_natCast]
      rw [this, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hmL, ite_eq_right (by omega)]
    omega

/-- Integer `windowCoord` maps back to the original residue in `ZMod L`. -/
lemma intCast_windowCoord {L : ℕ} [NeZero L] (a : ZMod L) :
    ((windowCoord a : ℤ) : ZMod L) = a := by
  unfold windowCoord
  split_ifs <;> simp [ZMod.natCast_zmod_val]

/-- When `wallDist s x₀ ≥ w + ⌈ℓ R⌉₊` (`w + ⌈ℓ R⌉₊ ≤ q`, `2q < L`), the torus window
`typicalWindowBox d L R ℓ x₀` equals the image of `boxWindowBox (Q b) R ℓ (liftSite s x₀)`
under `toTorus L`, every site in it has `wallDist ≥ w`, and `windowCoord` agrees with the
integer box difference. -/
lemma window_bijection_of_wallDist {d : Dim} {L q w : ℕ} [NeZero L] {R ℓ : ℝ}
    (hR : 0 < R) (hℓ : 0 < ℓ) (hw : 1 ≤ w) (htq : w + ⌈ℓ * R⌉₊ ≤ q) (h2q : 2 * q < L)
    (s x₀ : Site d.toNat L) (hD : w + ⌈ℓ * R⌉₊ ≤ wallDist (q := q) s x₀) :
    have hq : 1 ≤ q := by omega
    let b := siteBox hq h2q s x₀
    let Q := shiftedBox L q hq h2q s b
    let u₀ := liftSite hq h2q s x₀
    (typicalWindowBox d L R ℓ x₀ =
      (boxWindowBox Q R ℓ u₀).image (fun u : ↥Q.sites => toTorus L u.1)) ∧
    (∀ y ∈ typicalWindowBox d L R ℓ x₀, w ≤ wallDist (q := q) s y) ∧
    (∀ u ∈ boxWindowBox Q R ℓ u₀, ∀ j : Fin d.toNat,
      windowCoord (toTorus L u.1 j - x₀ j) = u.1 j - u₀.1 j) ∧
    (1 ≤ (typicalWindowBox d L R ℓ x₀).card) ∧
    (1 ≤ (boxWindowBox Q R ℓ u₀).card) := by
  have hq : 1 ≤ q := by omega
  have hd : 0 < d.toNat := by cases d <;> decide
  set b := siteBox hq h2q s x₀
  set Q := shiftedBox L q hq h2q s b
  set u₀ := liftSite hq h2q s x₀
  have hint : boxIsInteriorSite Q (w + ⌈ℓ * R⌉₊) u₀ :=
    (wallDist_ge_iff hd hq h2q s x₀ (w + ⌈ℓ * R⌉₊)).mp hD
  have hℓR_le : ℓ * R ≤ (⌈ℓ * R⌉₊ : ℝ) := Nat.le_ceil (ℓ * R)
  have hℓR_ltL : ℓ * R < (L : ℝ) := by
    have h1 : (⌈ℓ * R⌉₊ : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : ⌈ℓ * R⌉₊ ≤ q)
    have h2 : (2 * q : ℝ) < (L : ℝ) := by exact_mod_cast h2q
    linarith
  have hwc_eq : ∀ u ∈ boxWindowBox Q R ℓ u₀, ∀ j : Fin d.toNat,
      windowCoord (toTorus L u.1 j - x₀ j) = u.1 j - u₀.1 j := by
    intro u hu j
    have hbd := (Finset.mem_filter.mp hu).2 j
    have hsub : toTorus L u.1 j - x₀ j = ((u.1 j - u₀.1 j : ℤ) : ZMod L) := by
      have hx0 : x₀ j = toTorus L u₀.1 j := (congrFun (toTorus_liftSite hq h2q s x₀) j).symm
      rw [hx0]; simp [toTorus]
    rw [hsub]
    apply windowCoord_intCast
    · have : -((L : ℤ) : ℝ) ≤ ((2 * (u.1 j - u₀.1 j) : ℤ) : ℝ) := by
        rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]; linarith [hbd.1, hℓR_ltL]
      exact_mod_cast this
    · have : ((2 * (u.1 j - u₀.1 j) : ℤ) : ℝ) < ((L : ℤ) : ℝ) := by
        rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]; linarith [hbd.2, hℓR_ltL]
      exact_mod_cast this
  have hset_eq : typicalWindowBox d L R ℓ x₀ =
      (boxWindowBox Q R ℓ u₀).image (fun u : ↥Q.sites => toTorus L u.1) := by
    ext y
    simp only [Finset.mem_image]
    constructor
    · intro hy
      have hbd := (Finset.mem_filter.mp hy).2
      let z : Fin d.toNat → ℤ := fun j => u₀.1 j + windowCoord (y j - x₀ j)
      have hz_mem : z ∈ Q.sites := by
        rw [mem_box_sites_iff]
        intro j
        have hj := hbd j
        have hj_int := hint j
        have hceil : (ℓ * R / 2 : ℝ) ≤ (⌈ℓ * R⌉₊ : ℝ) := by
          have : 0 < ℓ * R := mul_pos hℓ hR
          linarith
        have hwc_lo : -((⌈ℓ * R⌉₊ : ℕ) : ℤ) ≤ windowCoord (y j - x₀ j) := by
          have : -((⌈ℓ * R⌉₊ : ℕ) : ℝ) ≤ (windowCoord (y j - x₀ j) : ℝ) := by linarith [hj.1]
          exact_mod_cast this
        have hwc_hi : windowCoord (y j - x₀ j) ≤ ((⌈ℓ * R⌉₊ : ℕ) : ℤ) := by
          have : (windowCoord (y j - x₀ j) : ℝ) ≤ ((⌈ℓ * R⌉₊ : ℕ) : ℝ) := by linarith [hj.2]
          exact_mod_cast this
        dsimp only [z]
        omega
      have hz_tor : toTorus L z = y := by
        funext j
        have hx0 : toTorus L u₀.1 j = x₀ j := congrFun (toTorus_liftSite hq h2q s x₀) j
        simp only [z, toTorus, Int.cast_add, intCast_windowCoord]
        change toTorus L u₀.1 j + (y j - x₀ j) = y j
        rw [hx0]; ring
      refine ⟨⟨z, hz_mem⟩, ?_, hz_tor⟩
      rw [boxWindowBox, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun j => ?_⟩
      have hdiff : z j - u₀.1 j = windowCoord (y j - x₀ j) := by dsimp [z]; ring
      rw [hdiff]
      exact hbd j
    · rintro ⟨u, hu, rfl⟩
      rw [typicalWindowBox, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun j => ?_⟩
      rw [hwc_eq u hu j]
      exact (Finset.mem_filter.mp hu).2 j
  have hD_w : ∀ y ∈ typicalWindowBox d L R ℓ x₀, w ≤ wallDist (q := q) s y := by
    intro y hy
    rw [hset_eq, Finset.mem_image] at hy
    rcases hy with ⟨u, hu, rfl⟩
    have hsb : siteBox hq h2q s (toTorus L u.1) = b :=
      (mem_boxImg_iff hq h2q s (toTorus L u.1) b).mp
        (Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩)
    have hside : ∀ j, Q.side j < L := fun j => intervalSide_lt_L hq h2q (b j).2
    have hlift_eq : (liftSite hq h2q s (toTorus L u.1)).1 = u.1 := by
      have hmem1 : (liftSite hq h2q s (toTorus L u.1)).1 ∈ Q.sites := by
        have h := (liftSite hq h2q s (toTorus L u.1)).2
        dsimp only [Q]
        convert h using 2
        exact congrArg (shiftedBox L q hq h2q s) hsb.symm
      exact box_toTorus_injOn Q hside hmem1 u.2 (toTorus_liftSite hq h2q s (toTorus L u.1))
    rw [wallDist_ge_iff hd hq h2q s (toTorus L u.1) w]
    unfold boxIsInteriorSite
    intro j
    have hbd := (Finset.mem_filter.mp hu).2 j
    have hj_int := hint j
    have hceil : (ℓ * R / 2 : ℝ) ≤ (⌈ℓ * R⌉₊ : ℝ) := by
      have : 0 < ℓ * R := mul_pos hℓ hR
      linarith
    have hlo : -((⌈ℓ * R⌉₊ : ℕ) : ℤ) ≤ u.1 j - u₀.1 j := by
      have : -((⌈ℓ * R⌉₊ : ℕ) : ℝ) ≤ ((u.1 j - u₀.1 j : ℤ) : ℝ) := by linarith [hbd.1]
      exact_mod_cast this
    have hhi : u.1 j - u₀.1 j ≤ ((⌈ℓ * R⌉₊ : ℕ) : ℤ) := by
      have : ((u.1 j - u₀.1 j : ℤ) : ℝ) ≤ ((⌈ℓ * R⌉₊ : ℕ) : ℝ) := by linarith [hbd.2]
      exact_mod_cast this
    have hlo_eq : (shiftedBox L q hq h2q s (siteBox hq h2q s (toTorus L u.1))).lo j = Q.lo j := by
      rw [hsb]
    have hsd_eq : (shiftedBox L q hq h2q s (siteBox hq h2q s (toTorus L u.1))).side j = Q.side j := by
      rw [hsb]
    rw [hlo_eq, hsd_eq, hlift_eq]
    omega
  have hu0_mem : u₀ ∈ boxWindowBox Q R ℓ u₀ := by
    rw [boxWindowBox, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun j => ?_⟩
    simp only [sub_self, Int.cast_zero]
    have hpos : 0 < ℓ * R / 2 := by positivity
    exact ⟨by linarith, hpos⟩
  have hcard_box : 1 ≤ (boxWindowBox Q R ℓ u₀).card := Finset.card_pos.mpr ⟨u₀, hu0_mem⟩
  have hcard_tor : 1 ≤ (typicalWindowBox d L R ℓ x₀).card := by
    rw [hset_eq]
    exact Finset.card_pos.mpr ⟨toTorus L u₀.1, Finset.mem_image.mpr ⟨u₀, hu0_mem, rfl⟩⟩
  exact ⟨hset_eq, hD_w, hwc_eq, hcard_tor, hcard_box⟩

private lemma pointConfig_eq_of_bij {d : ℕ} {ℓ : ℝ} {n m : ℕ} (hnm : n = m)
    (f : Fin n → Cube d ℓ) (g : Fin m → Cube d ℓ)
    (σ : Fin n ≃ Fin m) (hfg : ∀ i : Fin n, f i = g (σ i)) :
    (⟨n, Quotient.mk (symSetoid (Cube d ℓ) n) f⟩ : PointConfig d ℓ) =
      ⟨m, Quotient.mk (symSetoid (Cube d ℓ) m) g⟩ := by
  subst hnm
  congr 1
  exact Quotient.sound ⟨σ.symm, funext fun i => by simp [hfg]⟩

/-- Agreement of `boxOtherWindowHoleConfig` and `otherWindowHoleConfig` on an interior hole. -/
lemma boxOtherWindowHoleConfig_eq_other {d : Dim} {L q w : ℕ} [NeZero L] {R ℓ : ℝ}
    (hR : 0 < R) (hℓ : 0 < ℓ) (hw : 1 ≤ w) (hq : 1 ≤ q) (htq : w + ⌈ℓ * R⌉₊ ≤ q) (h2q : 2 * q < L)
    (s x₀ : Site d.toNat L) (hD : w + ⌈ℓ * R⌉₊ ≤ wallDist (q := q) s x₀)
    (S_in : Conf ↥(shiftedBox L q hq h2q s (siteBox hq h2q s x₀)).sites)
    (S_out : Finset ({v : Site d.toNat L // ∀ u : ↥(shiftedBox L q hq h2q s (siteBox hq h2q s x₀)).sites,
      toTorus L u.1 ≠ v} × Fin 2)) :
    let b := siteBox hq h2q s x₀
    let Q := shiftedBox L q hq h2q s b
    let u₀ := liftSite hq h2q s x₀
    let e : ↥Q.sites ↪ Site d.toNat L :=
      ⟨fun u => toTorus L u.1, fun u₁ u₂ h =>
        Subtype.ext (box_toTorus_injOn Q (fun j => intervalSide_lt_L hq h2q (b j).2) u₁.2 u₂.2 h)⟩
    boxOtherWindowHoleConfig Q R ℓ hR u₀ S_in =
      otherWindowHoleConfig d L R ℓ hR x₀ (joinCfg e S_in S_out) := by
  intro b Q u₀ e
  obtain ⟨hset_eq, _, hwc_eq, _, _⟩ :=
    window_bijection_of_wallDist hR hℓ hw htq h2q s x₀ hD
  let H_box := (boxWindowBox Q R ℓ u₀).filter fun u =>
    u ≠ u₀ ∧ (u, (0 : Fin 2)) ∉ S_in ∧ (u, (1 : Fin 2)) ∉ S_in
  let H_tor := (typicalWindowBox d L R ℓ x₀).filter fun y =>
    y ≠ x₀ ∧ (y, (0 : Fin 2)) ∉ joinCfg e S_in S_out ∧ (y, (1 : Fin 2)) ∉ joinCfg e S_in S_out
  have hH_eq : H_tor = H_box.image e := by
    ext y
    simp only [H_tor, H_box, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hy, hne, h0, h1⟩
      rw [hset_eq, Finset.mem_image] at hy
      rcases hy with ⟨u, hu, rfl⟩
      refine ⟨u, ⟨hu, fun hu0 => hne (by rw [hu0]; exact toTorus_liftSite hq h2q s x₀),
        mt (mem_joinCfg_in e S_in S_out u 0).mpr h0,
        mt (mem_joinCfg_in e S_in S_out u 1).mpr h1⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hne, h0, h1⟩, rfl⟩
      refine ⟨by rw [hset_eq]; exact Finset.mem_image.mpr ⟨u, hu, rfl⟩,
        fun heq => hne (e.injective (heq.trans (toTorus_liftSite hq h2q s x₀).symm)),
        mt (mem_joinCfg_in e S_in S_out u 0).mp h0,
        mt (mem_joinCfg_in e S_in S_out u 1).mp h1⟩
  have hmem_inv : ∀ y : ↥H_tor, ∃ u ∈ H_box, e u = y.1 := fun y =>
    Finset.mem_image.mp (by rw [← hH_eq]; exact y.2)
  let eH : ↥H_box ≃ ↥H_tor :=
    { toFun := fun u => ⟨e u.1, by rw [hH_eq]; exact Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩⟩
      invFun := fun y => ⟨Classical.choose (hmem_inv y), (Classical.choose_spec (hmem_inv y)).1⟩
      left_inv := fun u => by
        apply Subtype.ext
        exact e.injective (Classical.choose_spec (hmem_inv ⟨e u.1, by
          rw [hH_eq]; exact Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩⟩)).2
      right_inv := fun y => by
        apply Subtype.ext
        exact (Classical.choose_spec (hmem_inv y)).2 }
  have hcard : H_box.card = H_tor.card := by
    rw [hH_eq, Finset.card_image_of_injective _ e.injective]
  let σ : Fin H_box.card ≃ Fin H_tor.card := H_box.equivFin.symm.trans (eH.trans H_tor.equivFin)
  unfold boxOtherWindowHoleConfig otherWindowHoleConfig
  dsimp only
  refine pointConfig_eq_of_bij hcard _ _ σ fun i => ?_
  apply Subtype.ext
  funext j
  have hmem_box : (H_box.equivFin.symm i).1 ∈ boxWindowBox Q R ℓ u₀ :=
    (Finset.mem_filter.mp (H_box.equivFin.symm i).2).1
  have hpt : (H_tor.equivFin.symm (σ i)).1 = e (H_box.equivFin.symm i).1 := by
    dsimp only [σ, Equiv.trans_apply]
    rw [Equiv.symm_apply_apply]
    rfl
  change (((H_box.equivFin.symm i).1.1 j - u₀.1 j : ℤ) : ℝ) / R =
    (windowCoord ((H_tor.equivFin.symm (σ i)).1 j - x₀ j) : ℝ) / R
  rw [hpt]
  change (((H_box.equivFin.symm i).1.1 j - u₀.1 j : ℤ) : ℝ) / R =
    (windowCoord (toTorus L (H_box.equivFin.symm i).1.1 j - x₀ j) : ℝ) / R
  rw [hwc_eq _ hmem_box j]

/-- Exact integral of a continuous bounded function against `typicalHoleProcessLaw`. -/
lemma integral_typicalHoleProcessLaw {d : Dim} {L : ℕ} [NeZero L] {R ℓ : ℝ} (hR : 0 < R)
    {h : ℕ} (hh1 : 1 ≤ h) (hhN : h ≤ torusSites d L)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
    (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1)
    (hsupp : LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
      electronSector (Site d.toNat L × Fin 2) (torusSites d L - h))
    (Φ : PointConfig d.toNat ℓ → ℝ) (hΦc : Continuous Φ) (hΦ1 : ∀ ζ, |Φ ζ| ≤ 1) :
    (∫ ζ, Φ ζ ∂(typicalHoleProcessLaw d L R ℓ hR h hh1 hhN ρ hpos htr hsupp :
      Measure (PointConfig d.toNat ℓ))) =
      (h : ℝ)⁻¹ * ∑ S : Conf (Site d.toNat L), basisProb ρ S *
        ∑ x₀ ∈ emptySites S, Φ (otherWindowHoleConfig d L R ℓ hR x₀ S) := by
  have hint_dirac : ∀ ζ, Integrable Φ (Measure.dirac ζ) := fun ζ =>
    (integrable_const (1 : ℝ)).mono' hΦc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hΦ1 x)
  have hint_smul : ∀ (S : Conf (Site d.toNat L)) (x₀ : Site d.toNat L),
      Integrable Φ (ENNReal.ofReal (basisProb ρ S / (h : ℝ)) •
        Measure.dirac (otherWindowHoleConfig d L R ℓ hR x₀ S)) := fun S x₀ =>
    (hint_dirac _).smul_measure ENNReal.ofReal_ne_top
  change ∫ ζ, Φ ζ ∂(∑ S : Conf (Site d.toNat L), ∑ x₀ ∈ emptySites S,
      ENNReal.ofReal (basisProb ρ S / (h : ℝ)) •
        Measure.dirac (otherWindowHoleConfig d L R ℓ hR x₀ S)) = _
  rw [MeasureTheory.integral_finsetSum_measure (fun S _ =>
    MeasureTheory.integrable_finsetSum_measure.mpr fun x₀ _ => hint_smul S x₀)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [MeasureTheory.integral_finsetSum_measure (fun x₀ _ => hint_smul S x₀),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal
    (div_nonneg (basisProb_nonneg hpos S) (Nat.cast_nonneg h)),
    MeasureTheory.integral_dirac' _ _ hΦc.stronglyMeasurable, smul_eq_mul]
  ring

/-- `holeSetProb ρ X * condBoxSpinSq ρ X W = stateExpect (holeSetProj X * boxSpinSq W * holeSetProj X) ρ`. -/
lemma holeSetProb_mul_condBoxSpinSq_eq {V : Type*} [Fintype V] [DecidableEq V]
    (ρ : Module.End ℂ (Fock (V × Fin 2))) (hpos : ρ.IsPositive) (X W : Finset V) :
    holeSetProb ρ X * condBoxSpinSq ρ X W =
      stateExpect (holeSetProj X * boxSpinSq W * holeSetProj X) ρ := by
  unfold condBoxSpinSq
  split_ifs with h0
  · rw [h0, zero_mul]
    symm
    have hsym := hpos.isSymmetric
    have hn : Module.finrank ℂ (Fock (V × Fin 2)) = Fintype.card (Conf V) := by
      simp [Fock]
    let b := hsym.eigenvectorBasis hn
    let lam := hsym.eigenvalues hn
    have hlam : ∀ i, 0 ≤ lam i := hpos.nonneg_eigenvalues hn
    have hP_sym : (holeSetProj X).IsSymmetric := by
      intro ψ χ
      rw [PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [RCLike.inner_apply]
      change χ S * starRingEnd ℂ (if emptySites S = X then ψ S else 0) =
        (if emptySites S = X then χ S else 0) * starRingEnd ℂ (ψ S)
      split_ifs <;> simp
    have hdec : ρ = ∑ i, (lam i : ℂ) • HubbardCoexistence.Phys.pureOp (b i) := by
      refine b.toBasis.ext fun j => ?_
      rw [OrthonormalBasis.coe_toBasis, hsym.apply_eigenvectorBasis hn j,
        LinearMap.sum_apply, Finset.sum_eq_single j]
      · rw [LinearMap.smul_apply]
        change (lam j : ℂ) • b j = (lam j : ℂ) • (⟪b j, b j⟫_ℂ • b j)
        have h1 : ‖b j‖ = 1 := b.orthonormal.1 j
        rw [inner_self_eq_norm_sq_to_K, h1]; simp
      · intro i _ hij
        rw [LinearMap.smul_apply]
        change (lam i : ℂ) • (⟪b i, b j⟫_ℂ • b i) = 0
        rw [b.orthonormal.2 hij, zero_smul, smul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hhp : holeSetProb ρ X = ∑ i, lam i * holeSetProb (HubbardCoexistence.Phys.pureOp (b i)) X := by
      conv_lhs => rw [hdec]
      exact CellMeas.holeSetProb_sum_real_smul Finset.univ lam
        (fun i => HubbardCoexistence.Phys.pureOp (b i)) X
    have hterm_nn : ∀ i, 0 ≤ lam i * holeSetProb (HubbardCoexistence.Phys.pureOp (b i)) X := fun i =>
      mul_nonneg (hlam i) (Finset.sum_nonneg fun S _ => by
        split_ifs; exacts [basisProb_nonneg (CellMeas.pureOp_isPositive _) S, le_rfl])
    have hterm_zero : ∀ i, lam i * holeSetProb (HubbardCoexistence.Phys.pureOp (b i)) X = 0 := by
      rw [hhp] at h0
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm_nn j)).mp h0 i (Finset.mem_univ i)
    rw [hdec, CellMeas.stateExpect_sum_real_smul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases mul_eq_zero.mp (hterm_zero i) with hli | hpi
    · rw [hli, zero_mul]
    · rw [CellMeas.stateExpect_pureOp]
      have hPi0 : holeSetProj X (b i) = 0 := by
        ext S
        change (if emptySites S = X then (b i) S else 0) = 0
        split_ifs with hSX
        · have hbp_nn : ∀ T : Conf V,
              0 ≤ (if emptySites T = X then basisProb (HubbardCoexistence.Phys.pureOp (b i)) T else 0) :=
            fun T => by split_ifs; exacts [basisProb_nonneg (CellMeas.pureOp_isPositive _) T, le_rfl]
          have hS0 := (Finset.sum_eq_zero_iff_of_nonneg (fun T _ => hbp_nn T)).mp hpi S (Finset.mem_univ S)
          rw [ite_eq_left hSX] at hS0
          have hnorm : basisProb (HubbardCoexistence.Phys.pureOp (b i)) S = ‖(b i) S‖ ^ 2 := by
            unfold basisProb
            change (⟪EuclideanSpace.single S (1 : ℂ),
              ⟪b i, EuclideanSpace.single S (1 : ℂ)⟫_ℂ • b i⟫_ℂ).re = _
            rw [inner_smul_right, EuclideanSpace.inner_single_left,
              EuclideanSpace.inner_single_right, map_one, one_mul, one_mul]
            change ((starRingEnd ℂ ((b i) S)) * (b i) S).re = _
            rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
          rw [hnorm] at hS0
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hS0)
        · rfl
      simp only [Module.End.mul_apply, hPi0, map_zero, inner_zero_right, Complex.zero_re, mul_zero]
  · exact mul_div_cancel₀ _ h0

/-- Pure-state expansion of `⟨P_X S_W^2 P_X⟩` as `∑ a, ∑_{emptySites S = X} ‖(S_W^a ψ) S‖^2`. -/
private lemma stateExpect_holeSetProj_boxSpinSq_pure {V : Type*} [Fintype V] [DecidableEq V]
    (X W : Finset V) (ψ : Fock (V × Fin 2)) :
    stateExpect (holeSetProj X * boxSpinSq W * holeSetProj X) (HubbardCoexistence.Phys.pureOp ψ) =
      ∑ a : Fin 3, ∑ S : Conf V, if emptySites S = X then ‖(boxSpinComp W a ψ) S‖ ^ 2 else 0 := by
  rw [CellMeas.stateExpect_pureOp]
  have hP_sym : (holeSetProj X).IsSymmetric := by
    intro v₁ v₂; rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun S _ => by
      simp only [RCLike.inner_apply]
      change v₂ S * starRingEnd ℂ (if emptySites S = X then v₁ S else 0) =
        (if emptySites S = X then v₂ S else 0) * starRingEnd ℂ (v₁ S)
      split_ifs <;> simp
  have hP_comm : ∀ a : Fin 3, boxSpinComp W a * holeSetProj X = holeSetProj X * boxSpinComp W a := by
    intro a; ext v S
    have hspin_comm : ∀ x : V, spinOp a x (holeSetProj X v) S =
        if emptySites S = X then spinOp a x v S else 0 := by
      intro x; unfold spinOp
      simp only [end_sum_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul]
      change (∑ σ : Fin 2, ∑ τ : Fin 2, (pauli a σ τ / 2) *
        ((create (x, σ) * annihilate (x, τ)) (holeSetProj X v)) S) =
        if emptySites S = X then ∑ σ : Fin 2, ∑ τ : Fin 2, (pauli a σ τ / 2) *
          ((create (x, σ) * annihilate (x, τ)) v) S else 0
      have hterm_στ : ∀ σ τ : Fin 2,
          (pauli a σ τ / 2) * ((create (x, σ) * annihilate (x, τ)) (holeSetProj X v)) S =
          if emptySites S = X then (pauli a σ τ / 2) * ((create (x, σ) * annihilate (x, τ)) v) S else 0 := by
        intro σ τ
        by_cases hστ : σ = τ
        · subst hστ
          rw [create_annihilate_self_apply, create_annihilate_self_apply]
          change (pauli a σ σ / 2) * (if (x, σ) ∈ S then if emptySites S = X then v S else 0 else 0) =
            if emptySites S = X then (pauli a σ σ / 2) * (if (x, σ) ∈ S then v S else 0) else 0
          split_ifs <;> simp
        · have hne : ((x, σ) : V × Fin 2) ≠ (x, τ) := fun h => hστ (Prod.mk.inj h).2
          rw [create_annihilate_apply hne, create_annihilate_apply hne]
          by_cases hc : (x, σ) ∈ S ∧ (x, τ) ∉ S
          · rw [ite_eq_left hc, ite_eq_left hc]
            have hemp_hop : emptySites (hopTo (x, τ) (x, σ) S) = emptySites S := by
              ext y
              simp only [emptySites, Finset.mem_filter, Finset.mem_univ, true_and, hopTo,
                Finset.mem_insert, Finset.mem_erase]
              by_cases hyx : y = x
              · subst hyx; fin_cases σ <;> fin_cases τ <;> simp_all
              · simp [hyx]
            change (pauli a σ τ / 2) * (_ * (if emptySites (hopTo (x, τ) (x, σ) S) = X then v _ else 0)) =
              if emptySites S = X then (pauli a σ τ / 2) * (_ * v _) else 0
            rw [hemp_hop]; split_ifs <;> simp
          · rw [ite_eq_right hc, ite_eq_right hc]; split_ifs <;> simp
      simp_rw [hterm_στ]
      by_cases hSX : emptySites S = X <;> simp [hSX]
    unfold boxSpinComp; simp only [Module.End.mul_apply, end_sum_apply]
    change (∑ x ∈ W, spinOp a x (holeSetProj X v) S) =
      if emptySites S = X then ((∑ x ∈ W, spinOp a x) v) S else 0
    rw [end_sum_apply]
    simp_rw [hspin_comm]
    by_cases hSX : emptySites S = X <;> simp [hSX]
  have hcsym : ∀ a : Fin 3, (boxSpinComp W a).IsSymmetric := by
    intro a v₁ v₂; unfold boxSpinComp
    simp only [LinearMap.sum_apply, inner_sum, sum_inner]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold spinOp
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, sum_inner,
      inner_smul_left, inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    have hpauli : starRingEnd ℂ (pauli a τ σ / 2) = pauli a σ τ / 2 := by
      fin_cases a <;> fin_cases σ <;> fin_cases τ <;> simp [pauli, map_div₀, map_ofNat]
    rw [hpauli]; congr 1
    rw [Module.End.mul_apply, Module.End.mul_apply]
    change ⟪create (x, τ) (annihilate (x, σ) v₁), v₂⟫_ℂ =
      ⟪v₁, create (x, σ) (annihilate (x, τ) v₂)⟫_ℂ
    unfold create
    rw [LinearMap.adjoint_inner_left, ← LinearMap.adjoint_inner_right]
  unfold boxSpinSq
  simp only [Finset.mul_sum, Finset.sum_mul, LinearMap.sum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hsq_eq : (⟪ψ, (holeSetProj X * (boxSpinComp W a * boxSpinComp W a) * holeSetProj X) ψ⟫_ℂ).re =
      ‖holeSetProj X (boxSpinComp W a ψ)‖ ^ 2 := by
    have hstep : (holeSetProj X * (boxSpinComp W a * boxSpinComp W a) * holeSetProj X) ψ =
        (holeSetProj X * boxSpinComp W a) ((holeSetProj X * boxSpinComp W a) ψ) := by
      rw [← mul_assoc (holeSetProj X), mul_assoc (holeSetProj X * boxSpinComp W a),
        hP_comm a, ← mul_assoc]; rfl
    rw [hstep, Module.End.mul_apply, ← hP_sym, ← hcsym a]
    have h2 : boxSpinComp W a (holeSetProj X ψ) = holeSetProj X (boxSpinComp W a ψ) := by
      change (boxSpinComp W a * holeSetProj X) ψ = (holeSetProj X * boxSpinComp W a) ψ
      rw [hP_comm a]
    rw [h2, Module.End.mul_apply, inner_self_eq_norm_sq_to_K]
    have hre : (((‖holeSetProj X (boxSpinComp W a ψ)‖ : ℂ) ^ 2)).re =
        ‖holeSetProj X (boxSpinComp W a ψ)‖ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    exact hre
  rw [hsq_eq, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun S _ => ?_
  change ‖if emptySites S = X then (boxSpinComp W a ψ) S else 0‖ ^ 2 = _
  split_ifs <;> simp

/-- Number of ordered torus edges leaving `Q.sites.image (toTorus L)` is at most `latBoundaryCard Q.sites`. -/
lemma card_torus_boundary_edges_le {d L : ℕ} [NeZero L]
    (Q : Box d) :
    ((Finset.univ.filter fun p : Site d L × Site d L =>
      (torusGraph d L).Adj p.1 p.2 ∧
      p.1 ∈ Q.sites.image (toTorus L) ∧ p.2 ∉ Q.sites.image (toTorus L)).card : ℝ) ≤
      (latBoundaryCard Q.sites : ℝ) := by
  let S_out := Finset.univ.filter fun p : Site d L × Site d L =>
    (torusGraph d L).Adj p.1 p.2 ∧
    p.1 ∈ Q.sites.image (toTorus L) ∧ p.2 ∉ Q.sites.image (toTorus L)
  let S_bdry := (Q.sites ×ˢ (Finset.univ : Finset (Fin d × Bool))).filter fun q =>
    (if q.2.2 then q.1 + Pi.single q.2.1 1 else q.1 - Pi.single q.2.1 1) ∉ Q.sites
  have hcard_bdry : S_bdry.card = latBoundaryCard Q.sites := by
    unfold latBoundaryCard S_bdry
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool]
    simp only [ite_true]
    by_cases h1 : x + Pi.single j 1 ∉ Q.sites <;>
      by_cases h2 : x - Pi.single j 1 ∉ Q.sites <;> simp [h1, h2]
  have hsub : S_out ⊆ S_bdry.image (fun q =>
      (toTorus L q.1, toTorus L (if q.2.2 then q.1 + Pi.single q.2.1 1 else q.1 - Pi.single q.2.1 1))) := by
    intro ⟨x, y⟩ hp
    rw [Finset.mem_filter] at hp
    rcases hp.2 with ⟨⟨_, j, hdir | hdir⟩, hx, hy⟩
    · rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      have hnot : u + Pi.single j 1 ∉ Q.sites := fun hmem => by
        apply hy
        refine Finset.mem_image.mpr ⟨u + Pi.single j 1, hmem, ?_⟩
        rw [toTorus_add, toTorus_single_one]
        exact hdir.symm
      refine Finset.mem_image.mpr ⟨(u, (j, true)),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_univ _⟩, hnot⟩, ?_⟩
      simp only [ite_true, toTorus_add, toTorus_single_one]
      exact Prod.ext rfl hdir.symm
    · rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      have hy_eq : y = toTorus L u - Pi.single j 1 := by
        funext k; have := congrFun hdir k; simp at this ⊢; linear_combination -this
      have hnot : u - Pi.single j 1 ∉ Q.sites := fun hmem => by
        apply hy
        refine Finset.mem_image.mpr ⟨u - Pi.single j 1, hmem, ?_⟩
        rw [toTorus_sub, toTorus_single_one, hy_eq]
      refine Finset.mem_image.mpr ⟨(u, (j, false)),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_univ _⟩, hnot⟩, ?_⟩
      simp [toTorus_sub, toTorus_single_one, hy_eq]
  have hnat : S_out.card ≤ latBoundaryCard Q.sites :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq hcard_bdry))
  exact_mod_cast hnat

set_option maxHeartbeats 1600000 in
/-- Pure-state Step 5 localization at a fixed shift `s`: packages the finite outcome space
`Fin M_pure` and proves all energy, hole-count, cluster, and window-observable bounds linearly
in the pure state `pureOp ψ`. -/
lemma proposition_5_1_pure (d : Dim) :
    ∃ C_ex : ℝ, 0 < C_ex ∧
      ∀ (L q w t h : ℕ) [NeZero L] (U : ℝ),
        IsEvenTorusSize L → (hU : 0 < U) →
        (hw : 1 ≤ w) → (hwt : w ≤ t) → (htq : t ≤ q) → (h2q : 2 * q < L) →
        1 ≤ h → h ≤ torusSites d L →
        ∀ (s : Site d.toNat L),
        let hq : 1 ≤ q := le_trans hw (le_trans hwt htq)
        let B := Fin d.toNat → Fin (L / q)
        let K_box := Fintype.card B
        let eB : B ≃ Fin K_box := Fintype.equivFin B
        let Q : Fin K_box → Box d.toNat := fun b => shiftedBox L q hq h2q s (eB.symm b)
        ∀ (ψ : Fock (Site d.toNat L × Fin 2)),
          ψ ∈ projectedSpace (Site d.toNat L) →
          ψ ∈ electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) →
          ‖ψ‖ = 1 →
          let ρ := HubbardCoexistence.Phys.pureOp ψ
          ∃ (M_pure : ℕ)
            (p_loc : Fin M_pure → ℝ)
            (n_box : Fin M_pure → Fin K_box → ℕ)
            (σ_box : Fin M_pure → ∀ b, Module.End ℂ (Fock (↥(Q b).sites × Fin 2))),
            (∀ α, 0 ≤ p_loc α) ∧ (∑ α, p_loc α = 1) ∧
            (∀ α, ∑ b, n_box α b ≤ h) ∧
            (∀ α b, n_box α b ≤ (Q b).sites.card) ∧
            (∀ α b, 1 ≤ n_box α b →
              (σ_box α b).IsPositive ∧ LinearMap.trace ℂ _ (σ_box α b) = 1 ∧
                LinearMap.range (σ_box α b) ≤ projectedSpace ↥(Q b).sites ⊓
                  electronSector (↥(Q b).sites × Fin 2) ((Q b).sites.card - n_box α b)) ∧
            (∑ α, p_loc α * ((h : ℝ) - ∑ b, (n_box α b : ℝ)) =
              ∑ X : Finset (Site d.toNat L), holeSetProb ρ X * ∑ x ∈ X, cutEta' q w s x ^ 2) ∧
            (∀ H : ℝ,
              expectedIsolatedHoles ((2 * q : ℕ) : ℝ) H ρ ≤
                ∑ α, p_loc α * (((h : ℝ) - ∑ b, (n_box α b : ℝ)) +
                  ∑ b with (n_box α b : ℝ) < H, (n_box α b : ℝ))) ∧
            (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
                (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box α b)) (σ_box α b) +
                  exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ) -
                  C_ex * exchangeJ U * (q : ℝ) ^ (d.toNat - 1)) ≤
              stateDopingY d L U h ρ +
                (1 / 2 : ℝ) * ∑ X : Finset (Site d.toNat L), holeSetProb ρ X *
                  ∑ x ∈ X, ∑ y : Site d.toNat L,
                    if (torusGraph d.toNat L).Adj x y then
                      ((cutEta q w s x - cutEta q w s y) ^ 2 +
                        (cutEta' q w s x - cutEta' q w s y) ^ 2)
                    else 0) ∧
            (∀ (ℓ : ℝ), 0 < ℓ → w + ⌈ℓ * polaronR d U⌉₊ ≤ t →
              let R := polaronR d U
              let hR := polaronR_pos d hU
              (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
                  (n_box α b : ℝ) * boxBoundaryHoleFrac (Q b) R ℓ (n_box α b) (σ_box α b) ≤
                ∑ X : Finset (Site d.toNat L), holeSetProb ρ X *
                  ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ)) ∧
              (∀ (Φ : PointConfig d.toNat ℓ → ℝ), (∀ ζ, |Φ ζ| ≤ 1) →
                |(h : ℝ)⁻¹ * (∑ S : Conf (Site d.toNat L), basisProb ρ S *
                    ∑ x₀ ∈ emptySites S, Φ (otherWindowHoleConfig d L R ℓ hR x₀ S)) -
                  (h : ℝ)⁻¹ * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
                    (n_box α b : ℝ) * boxTypicalHoleAvg (Q b) R ℓ hR (n_box α b) Φ (σ_box α b)| ≤
                  2 * (h : ℝ)⁻¹ * ∑ X : Finset (Site d.toNat L), holeSetProb ρ X *
                    ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ)) ∧
              (|typicalHoleSpinNorm d L R ℓ h ρ -
                  (h : ℝ)⁻¹ * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
                    (n_box α b : ℝ) * boxTypicalSpinAvg (Q b) R ℓ (n_box α b) (σ_box α b)| ≤
                6 * (h : ℝ)⁻¹ * ∑ X : Finset (Site d.toNat L), holeSetProb ρ X *
                  ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ))) := by
  obtain ⟨C_exc, hCexc_pos, hexc⟩ := exchange_excision_two_sided d
  let C_bdry : ℝ := 2 * (d.toNat : ℝ) * (2 : ℝ) ^ d.toNat
  have hCbdry_pos : 0 < C_bdry := by dsimp [C_bdry]; cases d <;> norm_num [Dim.toNat]
  refine ⟨(1 + C_exc) * C_bdry, by positivity, ?_⟩
  intro L q w t h _ U hL hU hw hwt htq h2q hh1 hhN s
  have hq : 1 ≤ q := le_trans hw (le_trans hwt htq)
  have hd : 0 < d.toNat := by cases d <;> decide
  have hL3 : 3 ≤ L := by have := hL.1; omega
  have hJ_pos : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have hcard_Site : Fintype.card (Site d.toNat L) = torusSites d L := by
    unfold Site torusSites; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hd_real : d.toReal = (d.toNat : ℝ) := by cases d <;> rfl
  set B := Fin d.toNat → Fin (L / q)
  set K_box := Fintype.card B
  set eB : B ≃ Fin K_box := Fintype.equivFin B
  let Q : Fin K_box → Box d.toNat := fun b => shiftedBox L q hq h2q s (eB.symm b)
  have hQ_bounds : ∀ b j, q ≤ (Q b).side j ∧ (Q b).side j ≤ 2 * q := fun b j =>
    intervalSide_bounds hq h2q (eB.symm b j).2
  have hQ_side_lt : ∀ b j, (Q b).side j < L := fun b j =>
    lt_of_le_of_lt (hQ_bounds b j).2 h2q
  -- Box embeddings `eQ b : ↥(Q b).sites ↪ Site d.toNat L` and sign-rule gauges `gOrd b`
  let eQ : ∀ b : Fin K_box, ↥(Q b).sites ↪ Site d.toNat L := fun b =>
    ⟨fun u => toTorus L u.1, fun u₁ u₂ heq =>
      Subtype.ext (box_toTorus_injOn (Q b) (hQ_side_lt b) u₁.2 u₂.2 heq)⟩
  have hOrd_ex : ∀ b : Fin K_box, ∃ g_ord : Conf (Site d.toNat L) → ℝ,
      (∀ S, g_ord S * g_ord S = 1) ∧
      (∀ a c S, c ∈ S → a ∉ S →
        hopAmp (boxSignRule (eQ b)) a c S =
          g_ord (hopTo a c S) * g_ord S * hopAmp (stdSign (Site d.toNat L × Fin 2)) a c S) :=
    fun b => exists_hopGauge (stdSign (Site d.toNat L × Fin 2)) (boxSignRule (eQ b))
  let gOrd : Fin K_box → Conf (Site d.toNat L) → ℝ := fun b => Classical.choose (hOrd_ex b)
  have hgOrd_sq : ∀ b S, gOrd b S * gOrd b S = 1 := fun b => (Classical.choose_spec (hOrd_ex b)).1
  have hgOrd_hop : ∀ b a c S, c ∈ S → a ∉ S →
      hopAmp (boxSignRule (eQ b)) a c S =
        gOrd b (hopTo a c S) * gOrd b S * hopAmp (stdSign (Site d.toNat L × Fin 2)) a c S :=
    fun b => (Classical.choose_spec (hOrd_ex b)).2
  -- Factored bipartite vacancy gauge on `torusGraph d.toNat L`
  have hbip : Bipartite (torusGraph d.toNat L) := torus_bipartite d.toNat L hL.2
  obtain ⟨gF, gV, hgF_sq, hgV_sq, hgF_hop, hg_vac⟩ :=
    exists_factored_vacancy_gauge (torusGraph d.toNat L) hbip
  let g : TJConf (Site d.toNat L) → ℝ := fun η => gF (emb η) * gV (holes η)
  dsimp only
  intro ψ hψ_proj hψ_sec hψ_norm
  set ρ := HubbardCoexistence.Phys.pureOp ψ
  -- Gauged `TJConf` vector `φ η = g η * ψ (emb η)`
  let φ : TJConf (Site d.toNat L) → ℂ := fun η => (g η : ℂ) * ψ (emb η)
  have hψ_eq_tj : tjToFock g φ = ψ := by
    ext S
    by_cases hnd : NoDouble S
    · obtain ⟨η, rfl⟩ := exists_emb_of_noDouble hnd
      rw [tjToFock_apply_emb]
      dsimp only [φ]
      have hsq : ((g η : ℂ) * (g η : ℂ)) = 1 := by exact_mod_cast hg_vac.sq_one η
      linear_combination ψ (emb η) * hsq
    · rw [tjToFock_mem_projected g φ S hnd, hψ_proj S hnd]
  have hφ_nsq : nsq φ = 1 := by
    have := tjToFock_norm_sq hg_vac.sq_one φ
    rw [hψ_eq_tj, hψ_norm, one_pow] at this
    exact this.symm
  have hφ_holes_card : ∀ η : TJConf (Site d.toNat L), φ η ≠ 0 → (holes η).card = h := by
    intro η hne
    have hψne : ψ (emb η) ≠ 0 := fun h0 => hne (by simp [φ, h0])
    have hcard : (emb η).card = torusSites d L - h := by
      by_contra hbad; exact hψne (hψ_sec (emb η) hbad)
    have hsum := card_emptySites_of_noDouble (noDouble_emb η)
    rw [emb_emptySites, hcard_Site, hcard] at hsum
    omega
  have hbasis_pure : ∀ S : Conf (Site d.toNat L), basisProb ρ S = ‖ψ S‖ ^ 2 := by
    intro S
    unfold ρ basisProb
    change (⟪EuclideanSpace.single S (1 : ℂ),
      ⟪ψ, EuclideanSpace.single S (1 : ℂ)⟫_ℂ • ψ⟫_ℂ).re = _
    rw [inner_smul_right, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      map_one, one_mul, one_mul]
    change ((starRingEnd ℂ (ψ S)) * ψ S).re = _
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hφ_norm_eq : ∀ η : TJConf (Site d.toNat L), ‖φ η‖ ^ 2 = basisProb ρ (emb η) := by
    intro η
    rw [hbasis_pure]
    dsimp only [φ]
    rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, sq (g η),
      hg_vac.sq_one η, one_mul]
  have hholeProb_eq : ∀ X : Finset (Site d.toNat L),
      holeSetProb ρ X = ∑ η : TJConf (Site d.toNat L), if holes η = X then ‖φ η‖ ^ 2 else 0 := by
    intro X
    unfold holeSetProb
    have hfilt : (∑ S : Conf (Site d.toNat L),
        if (Finset.univ.filter fun y => (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S) = X then
          basisProb ρ S else 0) =
      ∑ S ∈ Finset.univ.filter (fun S : Conf (Site d.toNat L) => NoDouble S),
        if emptySites S = X then basisProb ρ S else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hnd : NoDouble S
      · rw [ite_eq_left hnd]; rfl
      · rw [ite_eq_right hnd, hbasis_pure, hψ_proj S hnd, norm_zero, zero_pow two_ne_zero, ite_self]
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun η _ => emb η) ?_ ?_ ?_ ?_
    · intro η _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, noDouble_emb η⟩
    · intro η₁ _ η₂ _ heq; exact emb_injective heq
    · intro S hS
      rw [Finset.mem_filter] at hS
      obtain ⟨η, rfl⟩ := exists_emb_of_noDouble hS.2
      exact ⟨η, Finset.mem_univ _, rfl⟩
    · intro η _; rw [emb_emptySites, hφ_norm_eq]
  have hsum_holeProb : ∀ F : Finset (Site d.toNat L) → ℝ,
      ∑ X : Finset (Site d.toNat L), holeSetProb ρ X * F X =
        ∑ η : TJConf (Site d.toNat L), ‖φ η‖ ^ 2 * F (holes η) := by
    intro F
    simp_rw [hholeProb_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [Finset.sum_eq_single (holes η)]
    · simp
    · intro X _ hX; simp [Ne.symm hX]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Cutoff functions for shift `s`
  let ηc : Site d.toNat L → ℝ := cutEta q w s
  let η'c : Site d.toNat L → ℝ := cutEta' q w s
  have hηsq : ∀ x, ηc x ^ 2 + η'c x ^ 2 = 1 := cutEta_sq_add_sq q w s
  -- Box hole-count vector `boxCnt ζ : Fin K_box → Fin (h + 1)` (clamped if `> h`, exact on support!)
  let rawCnt : TJConf (Site d.toNat L) → Fin K_box → ℕ :=
    fun ζ b => ((holes ζ).filter fun x => eB (siteBox hq h2q s x) = b).card
  let boxCnt : TJConf (Site d.toNat L) → Fin K_box → Fin (h + 1) :=
    fun ζ b => ⟨min (rawCnt ζ b) h, Nat.lt_succ_of_le (min_le_right _ _)⟩
  -- Outcome space `Ω := Finset (Site d.toNat L) × (Fin K_box → Fin (h + 1))`
  let Ω := Finset (Site d.toNat L) × (Fin K_box → Fin (h + 1))
  let M_pure := Fintype.card Ω
  let eM : Ω ≃ Fin M_pure := Fintype.equivFin Ω
  let gCut : Fin M_pure → TJConf (Site d.toNat L) → ℂ := fun α ζ =>
    let Z := (eM.symm α).1
    let nv := (eM.symm α).2
    if boxCnt ζ = nv then cutVec (stdSign (Site d.toNat L)) ηc η'c φ Z ζ else 0
  let p_loc : Fin M_pure → ℝ := fun α => nsq (gCut α)
  let n_box : Fin M_pure → Fin K_box → ℕ := fun α b =>
    if p_loc α = 0 then 0 else ((eM.symm α).2 b).1
  let σ_box : Fin M_pure → ∀ b, Module.End ℂ (Fock (↥(Q b).sites × Fin 2)) := fun α b =>
    if p_loc α = 0 then 0
    else ((p_loc α : ℂ)⁻¹) • ptBoxOp (eQ b) (gOrd b) (tjToFock g (gCut α))
  -- Basic support facts for `gCut α ζ ≠ 0`
  have hgCut_supp : ∀ α ζ, gCut α ζ ≠ 0 →
      let Z := (eM.symm α).1
      let nv := (eM.symm α).2
      (∀ z ∈ Z, ζ z = some 0) ∧
      (∀ x ∈ holes ζ, wallDist (q := q) s x ≠ 0) ∧
      (holes ζ).card + Z.card = h ∧
      (∀ b, rawCnt ζ b = (nv b).1) ∧
      (∑ b, (nv b).1 = (holes ζ).card) ∧
      (∀ b, (nv b).1 ≤ (Q b).sites.card) := by
    intro α ζ hne
    dsimp only [gCut] at hne
    split_ifs at hne with hcnt
    · unfold cutVec at hne
      split_ifs at hne with hZ
      · have hφne : φ (unfill (eM.symm α).1 ζ) ≠ 0 := fun h0 => hne (by simp [h0])
        have hηh : (holes (unfill (eM.symm α).1 ζ)).card = h := hφ_holes_card _ hφne
        have hcard_sum : (holes ζ).card + (eM.symm α).1.card = h := by
          rw [holes_unfill hZ, Finset.card_union_of_disjoint (disjoint_holes_of_valid hZ)] at hηh
          exact hηh
        have hwall : ∀ x ∈ holes ζ, wallDist (q := q) s x ≠ 0 := by
          intro x hx hD0
          apply hne
          have hη0 : ηc x = 0 := cutEta_eq_zero_of_wallDist_zero q w hD0
          have hprod0 : ∏ u ∈ holes ζ, ηc u = 0 := Finset.prod_eq_zero hx hη0
          simp [hprod0]
        have hraw_le : ∀ b, rawCnt ζ b ≤ h := fun b =>
          (Finset.card_filter_le _ _).trans (by omega)
        have hraw_eq : ∀ b, rawCnt ζ b = ((eM.symm α).2 b).1 := by
          intro b
          have hb := congrFun hcnt b
          have hb1 := congrArg Fin.val hb
          dsimp only [boxCnt] at hb1
          rw [min_eq_left (hraw_le b)] at hb1
          exact hb1
        have hsum_raw : ∑ b : Fin K_box, rawCnt ζ b = (holes ζ).card := by
          unfold rawCnt
          rw [← Finset.card_biUnion]
          · congr 1; ext x; simp
          · intro b₁ _ b₂ _ hne_b
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro x hx₁ hx₂
            rw [Finset.mem_filter] at hx₁ hx₂
            exact hne_b (hx₁.2.symm.trans hx₂.2)
        have hbox_le : ∀ b, rawCnt ζ b ≤ (Q b).sites.card := by
          intro b
          have hsub : (holes ζ).filter (fun x => eB (siteBox hq h2q s x) = b) ⊆
              (Q b).sites.image (toTorus L) := by
            intro x hx
            rw [Finset.mem_filter] at hx
            rw [mem_boxImg_iff hq h2q s x (eB.symm b)]
            exact eB.injective (by simpa using hx.2)
          refine (Finset.card_le_card hsub).trans ?_
          rw [Finset.card_image_of_injOn (box_toTorus_injOn (Q b) (hQ_side_lt b))]
        refine ⟨hZ, hwall, hcard_sum, hraw_eq, ?_, fun b => by rw [← hraw_eq b]; exact hbox_le b⟩
        simp_rw [← hraw_eq]; exact hsum_raw
      · exact absurd rfl hne
    · exact absurd rfl hne
  -- Sum over `α : Fin M_pure` equals double sum over `(Z, nv)`
  have hsum_M : ∀ F : Fin M_pure → ℝ,
      ∑ α : Fin M_pure, F α = ∑ Z : Finset (Site d.toNat L),
        ∑ nv : Fin K_box → Fin (h + 1), F (eM (Z, nv)) := by
    intro F
    rw [← eM.sum_comp, Fintype.sum_prod_type]
  -- Partition `cutVec Z` into `gCut (eM (Z, nv))`
  have hsum_nv_norm : ∀ Z ζ,
      ∑ nv : Fin K_box → Fin (h + 1), ‖gCut (eM (Z, nv)) ζ‖ ^ 2 =
        ‖cutVec (stdSign (Site d.toNat L)) ηc η'c φ Z ζ‖ ^ 2 := by
    intro Z ζ
    rw [Finset.sum_eq_single (boxCnt ζ)]
    · simp [gCut]
    · intro nv _ hne; simp [gCut, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hp_nn : ∀ α, 0 ≤ p_loc α := fun α => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp_sum : ∑ α, p_loc α = 1 := by
    rw [hsum_M]
    have hZ : ∀ Z, ∑ nv : Fin K_box → Fin (h + 1), p_loc (eM (Z, nv)) =
        nsq (cutVec (stdSign (Site d.toNat L)) ηc η'c φ Z) := by
      intro Z
      dsimp only [p_loc, nsq]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ζ _ => hsum_nv_norm Z ζ
    simp_rw [hZ]
    rw [sum_nsq_cutVec _ ηc η'c hηsq φ, hφ_nsq]
  -- Existence of a witness `ζ₀` whenever `p_loc α ≠ 0`
  have hex_of_p_ne : ∀ α, p_loc α ≠ 0 → ∃ ζ, gCut α ζ ≠ 0 := by
    intro α hp0
    by_contra h
    push Not at h
    apply hp0
    exact Finset.sum_eq_zero fun ζ _ => by simp [h ζ]
  have hn_sum_le : ∀ α, ∑ b, n_box α b ≤ h := by
    intro α
    dsimp only [n_box]
    split_ifs with hp0
    · simp
    · obtain ⟨ζ, hζ⟩ := hex_of_p_ne α hp0
      have hs := hgCut_supp α ζ hζ
      omega
  have hn_box_le : ∀ α b, n_box α b ≤ (Q b).sites.card := by
    intro α b
    dsimp only [n_box]
    split_ifs with hp0
    · exact Nat.zero_le _
    · obtain ⟨ζ, hζ⟩ := hex_of_p_ne α hp0
      exact (hgCut_supp α ζ hζ).2.2.2.2.2 b
  have hσ_valid : ∀ α b, 1 ≤ n_box α b →
      (σ_box α b).IsPositive ∧ LinearMap.trace ℂ _ (σ_box α b) = 1 ∧
        LinearMap.range (σ_box α b) ≤ projectedSpace ↥(Q b).sites ⊓
          electronSector (↥(Q b).sites × Fin 2) ((Q b).sites.card - n_box α b) := by
    intro α b hnb1
    have hp0 : p_loc α ≠ 0 := by
      intro h0; simp [n_box, h0] at hnb1
    have hp_pos : 0 < p_loc α := lt_of_le_of_ne (hp_nn α) (Ne.symm hp0)
    have hnb_eq : n_box α b = ((eM.symm α).2 b).1 := by simp [n_box, hp0]
    dsimp only [σ_box]
    rw [ite_eq_right hp0]
    refine ⟨?_, ?_, ?_⟩
    · -- IsPositive of positive real scalar multiple of `ptBoxOp`
      have hpos := ptBoxOp_isPositive (eQ b) (gOrd b) (tjToFock g (gCut α))
      constructor
      · intro v₁ v₂
        rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
          map_inv₀, Complex.conj_ofReal, hpos.isSymmetric]
      · intro v
        rw [LinearMap.smul_apply, inner_smul_left, ← Complex.ofReal_inv, Complex.conj_ofReal]
        have h2 := hpos.2 v
        change 0 ≤ (((p_loc α)⁻¹ : ℝ) * ⟪ptBoxOp (eQ b) (gOrd b) (tjToFock g (gCut α)) v, v⟫_ℂ).re
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_nonneg (inv_nonneg.mpr hp_pos.le) h2
    · rw [map_smul, smul_eq_mul, ptBoxOp_trace (eQ b) (hgOrd_sq b),
        tjToFock_norm_sq hg_vac.sq_one]
      change (p_loc α : ℂ)⁻¹ * (p_loc α : ℂ) = 1
      exact inv_mul_cancel₀ (by exact_mod_cast hp0)
    · have hcardQ : Fintype.card ↥(Q b).sites = (Q b).sites.card := Fintype.card_coe _
      have hcnt : ∀ S : Conf (Site d.toNat L), tjToFock g (gCut α) S ≠ 0 →
          (Finset.univ.filter fun u : ↥(Q b).sites =>
            (eQ b u, (0 : Fin 2)) ∉ S ∧ (eQ b u, (1 : Fin 2)) ∉ S).card = n_box α b := by
        intro S hSne
        have hnd : NoDouble S := by
          by_contra hbad; exact hSne (tjToFock_mem_projected g (gCut α) S hbad)
        obtain ⟨ζ, rfl⟩ := exists_emb_of_noDouble hnd
        rw [tjToFock_apply_emb] at hSne
        have hζne : gCut α ζ ≠ 0 := fun h0 => hSne (by simp [h0])
        rw [hnb_eq, ← (hgCut_supp α ζ hζne).2.2.2.1 b]
        unfold rawCnt
        refine Finset.card_bij (fun u _ => eQ b u) ?_ ?_ ?_
        · intro u hu
          rw [Finset.mem_filter] at hu ⊢
          have hmem_img : eQ b u ∈ (Q b).sites.image (toTorus L) :=
            Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩
          have hsb := (mem_boxImg_iff hq h2q s (eQ b u) (eB.symm b)).mp hmem_img
          refine ⟨?_, by rw [hsb, eB.apply_symm_apply]⟩
          rw [← emb_emptySites]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2⟩
        · intro u₁ _ u₂ _ h; exact (eQ b).injective h
        · intro x hx
          rw [Finset.mem_filter] at hx
          have hsb : siteBox hq h2q s x = eB.symm b := eB.injective (by simpa using hx.2)
          have hmem_img : x ∈ (Q b).sites.image (toTorus L) :=
            (mem_boxImg_iff hq h2q s x (eB.symm b)).mpr hsb
          rcases Finset.mem_image.mp hmem_img with ⟨u, hu, rfl⟩
          refine ⟨⟨u, hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          have hem := (emb_emptySites ζ ▸ hx.1 : toTorus L u ∈ emptySites (emb ζ))
          exact (Finset.mem_filter.mp hem).2
      have hrg := ptBoxOp_range_le (eQ b) (gOrd b) (tjToFock g (gCut α)) (n_box α b)
        (tjToFock_mem_projected g (gCut α)) hcnt
      rw [hcardQ] at hrg
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.smul_apply]
      exact Submodule.smul_mem _ _ (hrg ⟨v, rfl⟩)
  -- Conjunct 6: exact expected dropped holes
  have hdrop : ∑ α, p_loc α * ((h : ℝ) - ∑ b, (n_box α b : ℝ)) =
      ∑ X : Finset (Site d.toNat L), holeSetProb ρ X * ∑ x ∈ X, η'c x ^ 2 := by
    have hterm : ∀ α, p_loc α * ((h : ℝ) - ∑ b, (n_box α b : ℝ)) =
        ∑ ζ : TJConf (Site d.toNat L), ‖gCut α ζ‖ ^ 2 * ((eM.symm α).1.card : ℝ) := by
      intro α
      by_cases hp0 : p_loc α = 0
      · rw [hp0, zero_mul]
        symm
        refine Finset.sum_eq_zero fun ζ _ => ?_
        have h0 : ‖gCut α ζ‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hp0 ζ (Finset.mem_univ _)
        rw [h0, zero_mul]
      · dsimp only [p_loc, nsq]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ζ _ => ?_
        by_cases hζ0 : gCut α ζ = 0
        · simp [hζ0]
        · have hs := hgCut_supp α ζ hζ0
          have hsum_n : ∑ b, (n_box α b : ℝ) = ((holes ζ).card : ℝ) := by
            simp only [n_box, ite_eq_right hp0]
            exact_mod_cast hs.2.2.2.2.1
          rw [hsum_n]
          congr 1
          have : (h : ℝ) = ((holes ζ).card : ℝ) + ((eM.symm α).1.card : ℝ) := by
            exact_mod_cast hs.2.2.1.symm
          linarith
    simp_rw [hterm]
    rw [hsum_M]
    simp only [Equiv.symm_apply_apply]
    have hZ : ∀ Z, ∑ nv : Fin K_box → Fin (h + 1),
        ∑ ζ : TJConf (Site d.toNat L), ‖gCut (eM (Z, nv)) ζ‖ ^ 2 * (Z.card : ℝ) =
        ∑ ζ : TJConf (Site d.toNat L),
          ‖cutVec (stdSign (Site d.toNat L)) ηc η'c φ Z ζ‖ ^ 2 * (Z.card : ℝ) := by
      intro Z
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ζ _ => ?_
      rw [← Finset.sum_mul, hsum_nv_norm Z ζ]
    simp_rw [hZ]
    rw [sum_dropped_holes_cutVec _ ηc η'c hηsq φ, hsum_holeProb]
  -- Conjunct 7: isolated holes bound (for Corollary 1.4)
  have hiso : ∀ H : ℝ,
      expectedIsolatedHoles ((2 * q : ℕ) : ℝ) H ρ ≤
        ∑ α, p_loc α * (((h : ℝ) - ∑ b, (n_box α b : ℝ)) +
          ∑ b with (n_box α b : ℝ) < H, (n_box α b : ℝ)) := by
    intro H
    -- Rewrite `expectedIsolatedHoles` as `∑ η, ‖φ η‖^2 * isolatedHoleCount (2q) H (emb η)`
    have hlhs : expectedIsolatedHoles ((2 * q : ℕ) : ℝ) H ρ =
        ∑ η : TJConf (Site d.toNat L), ‖φ η‖ ^ 2 * (isolatedHoleCount ((2 * q : ℕ) : ℝ) H (emb η) : ℝ) := by
      unfold expectedIsolatedHoles
      have hfilt : (∑ S : Conf (Site d.toNat L), basisProb ρ S *
          (isolatedHoleCount ((2 * q : ℕ) : ℝ) H S : ℝ)) =
        ∑ S ∈ Finset.univ.filter (fun S : Conf (Site d.toNat L) => NoDouble S),
          basisProb ρ S * (isolatedHoleCount ((2 * q : ℕ) : ℝ) H S : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hnd : NoDouble S
        · rw [ite_eq_left hnd]
        · rw [ite_eq_right hnd, hbasis_pure, hψ_proj S hnd, norm_zero, zero_pow two_ne_zero, zero_mul]
      rw [hfilt]
      symm
      refine Finset.sum_bij (fun η _ => emb η) ?_ ?_ ?_ ?_
      · intro η _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, noDouble_emb η⟩
      · intro η₁ _ η₂ _ heq; exact emb_injective heq
      · intro S hS
        rw [Finset.mem_filter] at hS
        obtain ⟨η, rfl⟩ := exists_emb_of_noDouble hS.2
        exact ⟨η, Finset.mem_univ _, rfl⟩
      · intro η _; rw [hφ_norm_eq]
    rw [hlhs]
    -- Expand `∑ η, ‖φ η‖^2 * iso(η)` over `(Z, ζ)` via `sum_cutVec_norm_sq_mul`
    have hsplit : ∑ η : TJConf (Site d.toNat L),
        ‖φ η‖ ^ 2 * (isolatedHoleCount ((2 * q : ℕ) : ℝ) H (emb η) : ℝ) =
        ∑ α, ∑ ζ : TJConf (Site d.toNat L),
          ‖gCut α ζ‖ ^ 2 * (isolatedHoleCount ((2 * q : ℕ) : ℝ) H (emb (unfill (eM.symm α).1 ζ)) : ℝ) := by
      rw [hsum_M]
      simp only [Equiv.symm_apply_apply]
      have hZ : ∀ Z, ∑ nv : Fin K_box → Fin (h + 1),
          ∑ ζ : TJConf (Site d.toNat L),
            ‖gCut (eM (Z, nv)) ζ‖ ^ 2 * (isolatedHoleCount ((2 * q : ℕ) : ℝ) H (emb (unfill Z ζ)) : ℝ) =
          ∑ ζ : TJConf (Site d.toNat L),
            ‖cutVec (stdSign (Site d.toNat L)) ηc η'c φ Z ζ‖ ^ 2 *
              (isolatedHoleCount ((2 * q : ℕ) : ℝ) H (emb (unfill Z ζ)) : ℝ) := by
        intro Z
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ζ _ => ?_
        rw [← Finset.sum_mul, hsum_nv_norm Z ζ]
      simp_rw [hZ]
      rw [sum_cutVec_norm_sq_mul _ ηc η'c φ (fun Z ζ =>
        (isolatedHoleCount ((2 * q : ℕ) : ℝ) H (emb (unfill Z ζ)) : ℝ))]
      refine Finset.sum_congr rfl fun η _ => ?_
      have hsub : ∀ Z ∈ (holes η).powerset,
          unfill Z (fillUp Z η) = η := fun Z hZ => unfill_fillUp (Finset.mem_powerset.mp hZ)
      have hsum1 : (∑ Z ∈ (holes η).powerset,
          (∏ u ∈ holes η \ Z, ηc u ^ 2) * (∏ z ∈ Z, η'c z ^ 2) *
            (isolatedHoleCount ((2 * q : ℕ) : ℝ) H (emb (unfill Z (fillUp Z η))) : ℝ)) =
          (isolatedHoleCount ((2 * q : ℕ) : ℝ) H (emb η) : ℝ) := by
        calc ∑ Z ∈ (holes η).powerset,
              (∏ u ∈ holes η \ Z, ηc u ^ 2) * (∏ z ∈ Z, η'c z ^ 2) *
                (isolatedHoleCount ((2 * q : ℕ) : ℝ) H (emb (unfill Z (fillUp Z η))) : ℝ)
            = (∑ Z ∈ (holes η).powerset,
                (∏ u ∈ holes η \ Z, ηc u ^ 2) * (∏ z ∈ Z, η'c z ^ 2)) *
                (isolatedHoleCount ((2 * q : ℕ) : ℝ) H (emb η) : ℝ) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun Z hZ => by rw [hsub Z hZ]
          _ = (isolatedHoleCount ((2 * q : ℕ) : ℝ) H (emb η) : ℝ) := by
              rw [sum_powerset_prod_sdiff_mul_prod, Finset.prod_eq_one (fun u _ => hηsq u), one_mul]
      rw [hsum1]
    rw [hsplit]
    refine Finset.sum_le_sum fun α _ => ?_
    by_cases hp0 : p_loc α = 0
    · rw [hp0, zero_mul]
      refine le_of_eq (Finset.sum_eq_zero fun ζ _ => ?_)
      have h0 : ‖gCut α ζ‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hp0 ζ (Finset.mem_univ _)
      rw [h0, zero_mul]
    · dsimp only [p_loc, nsq]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun ζ _ => ?_
      by_cases hζ0 : gCut α ζ = 0
      · simp [hζ0]
      · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hs := hgCut_supp α ζ hζ0
        set Z := (eM.symm α).1
        set η := unfill Z ζ
        have hnb_eq : ∀ b, n_box α b = rawCnt ζ b := fun b => by
          simp only [n_box, ite_eq_right hp0]; exact (hs.2.2.2.1 b).symm
        have hcard_iso : isolatedHoleCount ((2 * q : ℕ) : ℝ) H (emb η) ≤
            Z.card + ∑ b with (n_box α b : ℝ) < H, n_box α b := by
          unfold isolatedHoleCount
          rw [emb_emptySites, holes_unfill hs.1]
          have hsub : ((holes ζ ∪ Z).filter fun x =>
              (nearbyHoleCount ((2 * q : ℕ) : ℝ) (emb η) x : ℝ) < H) ⊆
              Z ∪ (Finset.univ.filter fun b : Fin K_box => (n_box α b : ℝ) < H).biUnion
                (fun b => (holes ζ).filter fun x => eB (siteBox hq h2q s x) = b) := by
            intro x hx
            rw [Finset.mem_filter, Finset.mem_union] at hx
            rw [Finset.mem_union]
            rcases hx.1 with hxζ | hxZ
            · right
              rw [Finset.mem_biUnion]
              let b := eB (siteBox hq h2q s x)
              refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩,
                Finset.mem_filter.mpr ⟨hxζ, rfl⟩⟩
              -- Every hole in `(holes ζ).filter (box = b)` is in `emptySites (emb η)` within `2q` of `x`!
              have hnear_ge : rawCnt ζ b ≤ nearbyHoleCount ((2 * q : ℕ) : ℝ) (emb η) x := by
                unfold rawCnt nearbyHoleCount
                rw [emb_emptySites, holes_unfill hs.1]
                refine Finset.card_le_card fun y hy => ?_
                rw [Finset.mem_filter] at hy ⊢
                refine ⟨Finset.mem_union_left _ hy.1, ?_⟩
                have hsame : siteBox hq h2q s x = siteBox hq h2q s y :=
                  eB.injective hy.2.symm
                exact_mod_cast torusMaxDist_le_of_same_box hq h2q s x y hsame
              have hnear_real : (n_box α b : ℝ) ≤
                  (nearbyHoleCount ((2 * q : ℕ) : ℝ) (emb η) x : ℝ) := by
                rw [hnb_eq b]; exact_mod_cast hnear_ge
              linarith [hx.2]
            · exact Or.inl hxZ
          refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
          refine Nat.add_le_add_left (Finset.card_biUnion_le.trans (le_of_eq ?_)) _
          refine Finset.sum_congr rfl fun b _ => (hnb_eq b).symm
        have hZ_eq : (Z.card : ℝ) = (h : ℝ) - ∑ b, (n_box α b : ℝ) := by
          have hsum_n : ∑ b, n_box α b = (holes ζ).card := by
            simp only [n_box, ite_eq_right hp0]; exact hs.2.2.2.2.1
          have h1 : (holes ζ).card + Z.card = h := hs.2.2.1
          have h2 : (∑ b, (n_box α b : ℝ)) + (Z.card : ℝ) = (h : ℝ) := by
            exact_mod_cast (by omega : ∑ b, n_box α b + Z.card = h)
          linarith
        have hcast : (isolatedHoleCount ((2 * q : ℕ) : ℝ) H (emb η) : ℝ) ≤
            (Z.card : ℝ) + ∑ b with (n_box α b : ℝ) < H, (n_box α b : ℝ) := by
          exact_mod_cast hcard_iso
        linarith
  -- Conjunct 8: energy lower bound (`eq:localized` before translation averaging)
  have henergy :
      ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
          (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box α b)) (σ_box α b) +
            exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ) -
            ((1 + C_exc) * C_bdry) * exchangeJ U * (q : ℝ) ^ (d.toNat - 1)) ≤
        stateDopingY d L U h ρ +
          (1 / 2 : ℝ) * ∑ X : Finset (Site d.toNat L), holeSetProb ρ X *
            ∑ x ∈ X, ∑ y : Site d.toNat L,
              if (torusGraph d.toNat L).Adj x y then
                ((ηc x - ηc y) ^ 2 + (η'c x - η'c y) ^ 2)
              else 0 := by
    -- Step 8a: Per-`α` energy bound
    have hα_bound : ∀ α : Fin M_pure,
        p_loc α * ∑ b with 1 ≤ n_box α b,
          (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box α b)) (σ_box α b) +
            exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ) -
            ((1 + C_exc) * C_bdry) * exchangeJ U * (q : ℝ) ^ (d.toNat - 1)) ≤
        kin (stdSign (Site d.toNat L)) (torusGraph d.toNat L) (gCut α) -
          exchangeJ U * qf (exchangeMat (torusGraph d.toNat L)) (gCut α) +
          exchangeJ U * undopedMax (torusGraph d.toNat L) * p_loc α := by
      intro α
      by_cases hp0 : p_loc α = 0
      · rw [hp0, zero_mul, mul_zero, add_zero]
        have hg0 : gCut α = 0 := by
          funext ζ
          have h0 : ‖gCut α ζ‖ ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hp0 ζ (Finset.mem_univ _)
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
        rw [hg0]
        have hkin0 : kin (stdSign (Site d.toNat L)) (torusGraph d.toNat L) (0 : TJConf _ → ℂ) = 0 := by
          unfold kin ordCost; simp
        have hqf0 : qf (exchangeMat (torusGraph d.toNat L)) (0 : TJConf _ → ℂ) = 0 := by
          unfold qf; simp
        rw [hkin0, hqf0, mul_zero, sub_zero]
      · have hp_pos : 0 < p_loc α := lt_of_le_of_ne (hp_nn α) (Ne.symm hp0)
        set O : Finset (Fin K_box) := Finset.univ.filter fun b => 1 ≤ n_box α b
        let img : Fin K_box → Finset (Site d.toNat L) := fun b => (Q b).sites.image (toTorus L)
        let G_box : Fin K_box → SimpleGraph (Site d.toNat L) :=
          fun b => embedGraph (eQ b) (latSubGraph (Q b).sites)
        -- `G_box b` adjacency ↔ torusGraph adjacency with both endpoints in `img b`
        have hGb_adj : ∀ b (x y : Site d.toNat L),
            (G_box b).Adj x y ↔ (torusGraph d.toNat L).Adj x y ∧ x ∈ img b ∧ y ∈ img b := by
          intro b x y
          constructor
          · rintro ⟨u, v, rfl, rfl, hadj⟩
            refine ⟨(box_toTorus_adj_iff (Q b) hL3 (hQ_side_lt b) u v).mp hadj,
              Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩, Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩⟩
          · rintro ⟨hadj, hx, hy⟩
            rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
            rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
            exact ⟨⟨u, hu⟩, ⟨v, hv⟩, rfl, rfl,
              (box_toTorus_adj_iff (Q b) hL3 (hQ_side_lt b) ⟨u, hu⟩ ⟨v, hv⟩).mpr hadj⟩
        -- For each `b ∈ O`, `p_loc α * stateExpect (boxHamiltonian ...) (σ_box α b) = kin G_b - J * ex G_b`
        have hbox_ham : ∀ b ∈ O,
            p_loc α * stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box α b)) (σ_box α b) =
              kin (stdSign (Site d.toNat L)) (G_box b) (gCut α) -
                exchangeJ U * qf (exchangeMat (G_box b)) (gCut α) := by
          intro b hbO
          have hnb1 : 1 ≤ n_box α b := (Finset.mem_filter.mp hbO).2
          have hσ_eq : σ_box α b =
              ((p_loc α : ℂ)⁻¹) • ptBoxOp (eQ b) (gOrd b) (tjToFock g (gCut α)) := by
            dsimp only [σ_box]; rw [ite_eq_right hp0]
          have hscale : p_loc α * stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box α b))
              (σ_box α b) =
              stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box α b))
                (ptBoxOp (eQ b) (gOrd b) (tjToFock g (gCut α))) := by
            rw [hσ_eq]
            unfold stateExpect
            rw [mul_smul_comm, map_smul, smul_eq_mul, ← Complex.ofReal_inv, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
              ← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
          rw [hscale]
          unfold boxHamiltonian stateExpect
          rw [add_mul, map_add, Complex.add_re, smul_mul_assoc, one_mul, map_smul, smul_eq_mul,
            ptBoxOp_trace (eQ b) (hgOrd_sq b), tjToFock_norm_sq hg_vac.sq_one]
          change stateExpect (tJOp (latSubGraph (Q b).sites) (exchangeJ U))
              (ptBoxOp (eQ b) (gOrd b) (tjToFock g (gCut α))) +
            (((2 * (d.toNat : ℝ) * (n_box α b : ℝ) : ℝ) : ℂ) * ((p_loc α : ℝ) : ℂ)).re = _
          rw [stateExpect_ptBoxOp_tJOp (eQ b) (hgOrd_sq b) (hgOrd_hop b) (latSubGraph (Q b).sites)
            (exchangeJ U) (tjToFock g (gCut α)) (tjToFock_mem_projected g (gCut α))]
          have hre_const : (((2 * (d.toNat : ℝ) * (n_box α b : ℝ) : ℝ) : ℂ) *
              ((p_loc α : ℝ) : ℂ)).re = 2 * (d.toNat : ℝ) * (n_box α b : ℝ) * p_loc α := by
            rw [← Complex.ofReal_mul, Complex.ofReal_re]
          rw [hre_const]
          have hg_sub : IsVacancyGauge (G_box b) g :=
            ⟨hg_vac.sq_one,
             fun x y η σ hadj => hg_vac.hop x y η σ ((hGb_adj b x y).mp hadj).1,
             fun x y η σ τ hadj => hg_vac.exchange x y η σ τ ((hGb_adj b x y).mp hadj).1⟩
          rw [inner_tjToFock_tJOp hg_sub (exchangeJ U) (gCut α)]
          have hqf_split : qf (tjMat (stdSign (Site d.toNat L)) (G_box b) (exchangeJ U)) (gCut α) =
              qf (tjHopMat (stdSign (Site d.toNat L)) (G_box b)) (gCut α) -
                exchangeJ U * qf (exchangeMat (G_box b)) (gCut α) := by
            unfold qf tjMat
            simp_rw [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [hqf_split]
          have hksos := kinetic_sos (stdSign (Site d.toNat L)) (G_box b) (gCut α)
          have hdeg_sum : (∑ ζ : TJConf (Site d.toNat L),
              (∑ x ∈ holes ζ, ((Finset.univ.filter fun y => (G_box b).Adj x y).card : ℝ)) *
                ‖gCut α ζ‖ ^ 2) = 2 * (d.toNat : ℝ) * (n_box α b : ℝ) * p_loc α := by
            dsimp only [p_loc, nsq]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ζ _ => ?_
            by_cases hζ0 : gCut α ζ = 0
            · simp only [hζ0, norm_zero, zero_pow two_ne_zero, mul_zero]
            · congr 1
              have hs := hgCut_supp α ζ hζ0
              have hdeg_x : ∀ x ∈ holes ζ,
                  ((Finset.univ.filter fun y => (G_box b).Adj x y).card : ℝ) =
                    if eB (siteBox hq h2q s x) = b then 2 * (d.toNat : ℝ) else 0 := by
                intro x hx
                by_cases hxb : eB (siteBox hq h2q s x) = b
                · rw [ite_eq_left hxb]
                  have hximg : x ∈ img b :=
                    (mem_boxImg_iff hq h2q s x (eB.symm b)).mpr (eB.injective (by simpa using hxb))
                  have hfilt_eq : (Finset.univ.filter fun y => (G_box b).Adj x y) =
                      Finset.univ.filter fun y => (torusGraph d.toNat L).Adj x y := by
                    ext y
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hGb_adj]
                    constructor
                    · exact fun h => h.1
                    · intro hadj
                      refine ⟨hadj, hximg, ?_⟩
                      rw [mem_boxImg_iff hq h2q s y (eB.symm b)]
                      have hsame : siteBox hq h2q s x = siteBox hq h2q s y := by
                        by_contra hne
                        have h0 := (wallDist_adj_cases hd hq h2q s x y hadj).1 hne
                        exact hs.2.1 x hx h0.1
                      rw [← hsame]
                      exact eB.injective (by simpa using hxb)
                  rw [hfilt_eq, torus_degree_aux d.toNat L hL3 x]
                  push_cast; rfl
                · rw [ite_eq_right hxb]
                  have hxnot : x ∉ img b := fun hm =>
                    hxb (by rw [(mem_boxImg_iff hq h2q s x (eB.symm b)).mp hm, eB.apply_symm_apply])
                  have hemp : (Finset.univ.filter fun y => (G_box b).Adj x y) = ∅ := by
                    ext y; simp [hGb_adj, hxnot]
                  rw [hemp, Finset.card_empty, Nat.cast_zero]
              calc ∑ x ∈ holes ζ, ((Finset.univ.filter fun y => (G_box b).Adj x y).card : ℝ)
                  = ∑ x ∈ holes ζ, (if eB (siteBox hq h2q s x) = b then 2 * (d.toNat : ℝ) else 0) :=
                    Finset.sum_congr rfl hdeg_x
                _ = (rawCnt ζ b : ℝ) * (2 * (d.toNat : ℝ)) := by
                    unfold rawCnt; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                _ = 2 * (d.toNat : ℝ) * (n_box α b : ℝ) := by
                    simp only [n_box, ite_eq_right hp0, ← hs.2.2.2.1 b]; ring
          linarith
        -- Kinetic sum over `b ∈ O` ≤ full torus kinetic energy
        have hkin_le : ∑ b ∈ O, kin (stdSign (Site d.toNat L)) (G_box b) (gCut α) ≤
            kin (stdSign (Site d.toNat L)) (torusGraph d.toNat L) (gCut α) := by
          unfold kin
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun y _ => ?_
          by_cases hxy : (torusGraph d.toNat L).Adj x y ∧
              eB (siteBox hq h2q s x) = eB (siteBox hq h2q s y) ∧
              eB (siteBox hq h2q s x) ∈ O
          · set b₀ := eB (siteBox hq h2q s x)
            rw [Finset.sum_eq_single b₀]
            · rw [ite_eq_left hxy.1]
              have hgb : (G_box b₀).Adj x y := by
                rw [hGb_adj]
                exact ⟨hxy.1,
                  (mem_boxImg_iff hq h2q s x (eB.symm b₀)).mpr (by simp [b₀]),
                  (mem_boxImg_iff hq h2q s y (eB.symm b₀)).mpr (by rw [← eB.injective hxy.2.1]; simp [b₀])⟩
              rw [ite_eq_left hgb]
            · intro b _ hbb₀
              have hngb : ¬(G_box b).Adj x y := fun h => by
                have hx := (mem_boxImg_iff hq h2q s x (eB.symm b)).mp ((hGb_adj b x y).mp h).2.1
                exact hbb₀ (by rw [← eB.apply_symm_apply b, ← hx])
              rw [ite_eq_right hngb]
            · intro hnot; exact absurd hxy.2.2 hnot
          · have hzero : (∑ b ∈ O, if (G_box b).Adj x y then
                ordCost (stdSign (Site d.toNat L)) x y (gCut α) else 0) = 0 := by
              refine Finset.sum_eq_zero fun b hbO => ?_
              have hngb : ¬(G_box b).Adj x y := fun h => by
                rcases (hGb_adj b x y).mp h with ⟨hadj, hx, hy⟩
                have hbx := (mem_boxImg_iff hq h2q s x (eB.symm b)).mp hx
                have hby := (mem_boxImg_iff hq h2q s y (eB.symm b)).mp hy
                apply hxy
                exact ⟨hadj, by rw [hbx, hby], by rwa [hbx, eB.apply_symm_apply]⟩
              rw [ite_eq_right hngb]
            rw [hzero]
            split_ifs
            · exact Finset.sum_nonneg fun ζ _ => ordTerm_nonneg _ _ _ _ _
            · exact le_rfl
        -- Exchange splitting: `exchange_torus ≤ ∑ b ∈ O, ex G_b + ex V_empty + ∑ b ∈ O, |∂Q_b| * p_loc α`
        set V_occ : Finset (Site d.toNat L) := O.biUnion img
        set V_empty : Finset (Site d.toNat L) := V_occᶜ
        have hVempty_nohole : ∀ ζ : TJConf (Site d.toNat L), gCut α ζ ≠ 0 →
            ∀ x ∈ V_empty, ζ x ≠ none := by
          intro ζ hζne x hxV hxnone
          have hxnot : x ∉ V_occ := Finset.mem_compl.mp hxV
          set b := eB (siteBox hq h2q s x)
          have hb_notO : b ∉ O := fun hbO => hxnot (Finset.mem_biUnion.mpr ⟨b, hbO,
            (mem_boxImg_iff hq h2q s x (eB.symm b)).mpr (by simp [b])⟩)
          have hnb0 : n_box α b = 0 := by
            have : ¬(1 ≤ n_box α b) := fun h => hb_notO (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            omega
          have hs := hgCut_supp α ζ hζne
          have hraw0 : rawCnt ζ b = 0 := by
            have : n_box α b = rawCnt ζ b := by simp [n_box, hp0, hs.2.2.2.1 b]
            omega
          have hxmem : x ∈ (holes ζ).filter (fun y => eB (siteBox hq h2q s y) = b) :=
            Finset.mem_filter.mpr ⟨Exclusion.mem_holes.mpr hxnone, rfl⟩
          have hpos : 0 < rawCnt ζ b := Finset.card_pos.mpr ⟨x, hxmem⟩
          omega
        have hex_Vempty := exchange_on_undoped_subset_le (torusGraph d.toNat L) hbip
          V_empty (gCut α) hVempty_nohole
        have hex_split : qf (exchangeMat (torusGraph d.toNat L)) (gCut α) ≤
            (∑ b ∈ O, qf (exchangeMat (G_box b)) (gCut α)) +
              undopedMax ((torusGraph d.toNat L).induce {x : Site d.toNat L | x ∈ V_empty}) * p_loc α +
              (∑ b ∈ O, (latBoundaryCard (Q b).sites : ℝ)) * p_loc α := by
          -- Bound each ordered edge `(x, y)` of `torusGraph`
          have hbdry_sum :
              (1 / 2 : ℝ) * ∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
                (if (torusGraph d.toNat L).Adj x y ∧
                    (∃ b ∈ O, (x ∈ img b ∧ y ∉ img b) ∨ (y ∈ img b ∧ x ∉ img b))
                  then sngl x y (gCut α) else 0) ≤
              (∑ b ∈ O, (latBoundaryCard (Q b).sites : ℝ)) * p_loc α := by
            have hpt : ∀ x y : Site d.toNat L,
                (if (torusGraph d.toNat L).Adj x y ∧
                    (∃ b ∈ O, (x ∈ img b ∧ y ∉ img b) ∨ (y ∈ img b ∧ x ∉ img b))
                  then sngl x y (gCut α) else 0) ≤
                ∑ b ∈ O,
                  ((if (torusGraph d.toNat L).Adj x y ∧ x ∈ img b ∧ y ∉ img b then p_loc α else 0) +
                   (if (torusGraph d.toNat L).Adj x y ∧ y ∈ img b ∧ x ∉ img b then p_loc α else 0)) := by
              intro x y
              split_ifs with hcond
              · rcases hcond with ⟨hadj, b₀, hb₀, hdir⟩
                have hle : sngl x y (gCut α) ≤ p_loc α := sngl_le_nsq x y (gCut α)
                refine le_trans hle ?_
                have hsingle : p_loc α ≤
                    (if (torusGraph d.toNat L).Adj x y ∧ x ∈ img b₀ ∧ y ∉ img b₀ then p_loc α else 0) +
                    (if (torusGraph d.toNat L).Adj x y ∧ y ∈ img b₀ ∧ x ∉ img b₀ then p_loc α else 0) := by
                  have hnn1 : 0 ≤ (if (torusGraph d.toNat L).Adj x y ∧ x ∈ img b₀ ∧ y ∉ img b₀ then p_loc α else 0) := by
                    split_ifs <;> linarith
                  have hnn2 : 0 ≤ (if (torusGraph d.toNat L).Adj x y ∧ y ∈ img b₀ ∧ x ∉ img b₀ then p_loc α else 0) := by
                    split_ifs <;> linarith
                  rcases hdir with ⟨hx, hy⟩ | ⟨hy, hx⟩
                  · rw [ite_eq_left (c := (torusGraph d.toNat L).Adj x y ∧ x ∈ img b₀ ∧ y ∉ img b₀) ⟨hadj, hx, hy⟩]
                    linarith
                  · rw [ite_eq_left (c := (torusGraph d.toNat L).Adj x y ∧ y ∈ img b₀ ∧ x ∉ img b₀) ⟨hadj, hy, hx⟩]
                    linarith
                exact hsingle.trans (Finset.single_le_sum
                  (f := fun b =>
                    (if (torusGraph d.toNat L).Adj x y ∧ x ∈ img b ∧ y ∉ img b then p_loc α else 0) +
                    (if (torusGraph d.toNat L).Adj x y ∧ y ∈ img b ∧ x ∉ img b then p_loc α else 0))
                  (fun b _ => by split_ifs <;> linarith) hb₀)
              · exact Finset.sum_nonneg fun b _ => by split_ifs <;> linarith
            calc (1 / 2 : ℝ) * ∑ x, ∑ y,
                    (if (torusGraph d.toNat L).Adj x y ∧
                        (∃ b ∈ O, (x ∈ img b ∧ y ∉ img b) ∨ (y ∈ img b ∧ x ∉ img b))
                      then sngl x y (gCut α) else 0)
                ≤ (1 / 2 : ℝ) * ∑ x, ∑ y, ∑ b ∈ O,
                    ((if (torusGraph d.toNat L).Adj x y ∧ x ∈ img b ∧ y ∉ img b then p_loc α else 0) +
                     (if (torusGraph d.toNat L).Adj x y ∧ y ∈ img b ∧ x ∉ img b then p_loc α else 0)) :=
                  mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y) (by positivity)
              _ = (1 / 2 : ℝ) * ∑ b ∈ O,
                    ((∑ x, ∑ y, if (torusGraph d.toNat L).Adj x y ∧ x ∈ img b ∧ y ∉ img b then p_loc α else 0) +
                     (∑ x, ∑ y, if (torusGraph d.toNat L).Adj x y ∧ y ∈ img b ∧ x ∉ img b then p_loc α else 0)) := by
                  congr 1
                  have h1 : ∀ x, ∑ y, ∑ b ∈ O,
                      ((if (torusGraph d.toNat L).Adj x y ∧ x ∈ img b ∧ y ∉ img b then p_loc α else 0) +
                       (if (torusGraph d.toNat L).Adj x y ∧ y ∈ img b ∧ x ∉ img b then p_loc α else 0)) =
                      ∑ b ∈ O, ∑ y,
                      ((if (torusGraph d.toNat L).Adj x y ∧ x ∈ img b ∧ y ∉ img b then p_loc α else 0) +
                       (if (torusGraph d.toNat L).Adj x y ∧ y ∈ img b ∧ x ∉ img b then p_loc α else 0)) :=
                    fun _ => Finset.sum_comm
                  simp_rw [h1]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun b _ => ?_
                  simp_rw [Finset.sum_add_distrib]
              _ ≤ (1 / 2 : ℝ) * ∑ b ∈ O, (2 * (latBoundaryCard (Q b).sites : ℝ) * p_loc α) := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) (by positivity)
                  have h1 : (∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
                      if (torusGraph d.toNat L).Adj x y ∧ x ∈ img b ∧ y ∉ img b then p_loc α else 0) =
                      ((Finset.univ.filter fun p : Site d.toNat L × Site d.toNat L =>
                        (torusGraph d.toNat L).Adj p.1 p.2 ∧ p.1 ∈ img b ∧ p.2 ∉ img b).card : ℝ) * p_loc α := by
                    rw [← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_filter,
                      Finset.sum_const, nsmul_eq_mul]
                  have h2 : (∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
                      if (torusGraph d.toNat L).Adj x y ∧ y ∈ img b ∧ x ∉ img b then p_loc α else 0) =
                      (∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
                        if (torusGraph d.toNat L).Adj x y ∧ x ∈ img b ∧ y ∉ img b then p_loc α else 0) := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
                    by_cases hc : (torusGraph d.toNat L).Adj x y ∧ x ∈ img b ∧ y ∉ img b
                    · rw [ite_eq_left ⟨hc.1.symm, hc.2.1, hc.2.2⟩, ite_eq_left hc]
                    · rw [ite_eq_right (fun h => hc ⟨h.1.symm, h.2.1, h.2.2⟩), ite_eq_right hc]
                  rw [h2, h1]
                  have hcb := card_torus_boundary_edges_le (L := L) (Q b)
                  dsimp only [img]
                  nlinarith [hcb, hp_pos]
              _ = (∑ b ∈ O, (latBoundaryCard (Q b).sites : ℝ)) * p_loc α := by
                  rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
          -- Combine all three edge classes
          have hpoint : ∀ x y : Site d.toNat L,
              (if (torusGraph d.toNat L).Adj x y then sngl x y (gCut α) else 0) ≤
                (∑ b ∈ O, if (G_box b).Adj x y then sngl x y (gCut α) else 0) +
                (if (torusGraph d.toNat L).Adj x y ∧ x ∈ V_empty ∧ y ∈ V_empty then sngl x y (gCut α) else 0) +
                (if (torusGraph d.toNat L).Adj x y ∧
                    (∃ b ∈ O, (x ∈ img b ∧ y ∉ img b) ∨ (y ∈ img b ∧ x ∉ img b))
                  then sngl x y (gCut α) else 0) := by
            intro x y
            have hs_nn : 0 ≤ sngl x y (gCut α) := sngl_nonneg _ _ _
            have hsum_nn : 0 ≤ ∑ b ∈ O, if (G_box b).Adj x y then sngl x y (gCut α) else 0 :=
              Finset.sum_nonneg fun b _ => by split_ifs <;> linarith
            by_cases hadj : (torusGraph d.toNat L).Adj x y
            · rw [ite_eq_left hadj]
              by_cases hxV : x ∈ V_occ
              · rcases Finset.mem_biUnion.mp hxV with ⟨b, hbO, hxb⟩
                by_cases hyb : y ∈ img b
                · have hgb : (G_box b).Adj x y := (hGb_adj b x y).mpr ⟨hadj, hxb, hyb⟩
                  have h1 : sngl x y (gCut α) ≤
                      ∑ b' ∈ O, if (G_box b').Adj x y then sngl x y (gCut α) else 0 := by
                    have := Finset.single_le_sum (f := fun b' => if (G_box b').Adj x y then sngl x y (gCut α) else 0)
                      (fun b' _ => by split_ifs <;> linarith) hbO
                    rwa [ite_eq_left hgb] at this
                  linarith [show 0 ≤ (if (torusGraph d.toNat L).Adj x y ∧ x ∈ V_empty ∧ y ∈ V_empty then sngl x y (gCut α) else 0) by split_ifs <;> linarith,
                    show 0 ≤ (if (torusGraph d.toNat L).Adj x y ∧ (∃ b ∈ O, (x ∈ img b ∧ y ∉ img b) ∨ (y ∈ img b ∧ x ∉ img b)) then sngl x y (gCut α) else 0) by split_ifs <;> linarith]
                · rw [ite_eq_left (c := (torusGraph d.toNat L).Adj x y ∧
                      ∃ b ∈ O, (x ∈ img b ∧ y ∉ img b) ∨ (y ∈ img b ∧ x ∉ img b))
                      ⟨hadj, ⟨b, hbO, Or.inl ⟨hxb, hyb⟩⟩⟩]
                  linarith [show 0 ≤ (if (torusGraph d.toNat L).Adj x y ∧ x ∈ V_empty ∧ y ∈ V_empty then sngl x y (gCut α) else 0) by split_ifs <;> linarith]
              · by_cases hyV : y ∈ V_occ
                · rcases Finset.mem_biUnion.mp hyV with ⟨b, hbO, hyb⟩
                  have hxb : x ∉ img b := fun hm => hxV (Finset.mem_biUnion.mpr ⟨b, hbO, hm⟩)
                  rw [ite_eq_left (c := (torusGraph d.toNat L).Adj x y ∧
                      ∃ b ∈ O, (x ∈ img b ∧ y ∉ img b) ∨ (y ∈ img b ∧ x ∉ img b))
                      ⟨hadj, ⟨b, hbO, Or.inr ⟨hyb, hxb⟩⟩⟩]
                  linarith [show 0 ≤ (if (torusGraph d.toNat L).Adj x y ∧ x ∈ V_empty ∧ y ∈ V_empty then sngl x y (gCut α) else 0) by split_ifs <;> linarith]
                · rw [ite_eq_left (c := (torusGraph d.toNat L).Adj x y ∧ x ∈ V_empty ∧ y ∈ V_empty)
                      ⟨hadj, Finset.mem_compl.mpr hxV, Finset.mem_compl.mpr hyV⟩]
                  linarith [show 0 ≤ (if (torusGraph d.toNat L).Adj x y ∧ (∃ b ∈ O, (x ∈ img b ∧ y ∉ img b) ∨ (y ∈ img b ∧ x ∉ img b)) then sngl x y (gCut α) else 0) by split_ifs <;> linarith]
            · rw [ite_eq_right hadj]
              linarith [show 0 ≤ (if (torusGraph d.toNat L).Adj x y ∧ x ∈ V_empty ∧ y ∈ V_empty then sngl x y (gCut α) else 0) by split_ifs <;> linarith,
                show 0 ≤ (if (torusGraph d.toNat L).Adj x y ∧ (∃ b ∈ O, (x ∈ img b ∧ y ∉ img b) ∨ (y ∈ img b ∧ x ∉ img b)) then sngl x y (gCut α) else 0) by split_ifs <;> linarith]
          rw [Crossover.qf_exchangeMat]
          have hsum_le : (1 / 2 : ℝ) * ∑ x, ∑ y, (if (torusGraph d.toNat L).Adj x y then sngl x y (gCut α) else 0) ≤
              (∑ b ∈ O, qf (exchangeMat (G_box b)) (gCut α)) +
              (1 / 2 : ℝ) * (∑ x, ∑ y, if (torusGraph d.toNat L).Adj x y ∧ x ∈ V_empty ∧ y ∈ V_empty then sngl x y (gCut α) else 0) +
              (1 / 2 : ℝ) * (∑ x, ∑ y, if (torusGraph d.toNat L).Adj x y ∧
                (∃ b ∈ O, (x ∈ img b ∧ y ∉ img b) ∨ (y ∈ img b ∧ x ∉ img b)) then sngl x y (gCut α) else 0) := by
            have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Site d.toNat L))) fun x _ =>
              Finset.sum_le_sum (s := (Finset.univ : Finset (Site d.toNat L))) fun y _ => hpoint x y
            simp_rw [Finset.sum_add_distrib] at h1
            have hGb_sum : (1 / 2 : ℝ) * ∑ x, ∑ y, ∑ b ∈ O,
                (if (G_box b).Adj x y then sngl x y (gCut α) else 0) =
                ∑ b ∈ O, qf (exchangeMat (G_box b)) (gCut α) := by
              simp_rw [Crossover.qf_exchangeMat, ← Finset.mul_sum]
              congr 1
              have hswap : ∀ x, ∑ y, ∑ b ∈ O, (if (G_box b).Adj x y then sngl x y (gCut α) else 0) =
                  ∑ b ∈ O, ∑ y, (if (G_box b).Adj x y then sngl x y (gCut α) else 0) :=
                fun _ => Finset.sum_comm
              simp_rw [hswap]
              exact Finset.sum_comm
            linarith
          linarith [hex_Vempty, hbdry_sum]
        -- Undoped excision on `O` via `exchange_excision_two_sided d`
        let eO : Fin O.card ≃ ↥O := O.equivFin.symm
        let Qs : Fin O.card → Box d.toNat := fun i => Q (eO i).1
        have hQs_disj : Pairwise fun i₁ i₂ : Fin O.card =>
            Disjoint ((Qs i₁).sites.image (toTorus L)) ((Qs i₂).sites.image (toTorus L)) := by
          intro i₁ i₂ hne
          have hne_b : eB.symm (eO i₁).1 ≠ eB.symm (eO i₂).1 := fun h =>
            hne (eO.injective (Subtype.ext (eB.symm.injective h)))
          exact shiftedBox_pairwise_disjoint hq h2q s hne_b
        have hexc_O := hexc L O.card Qs hL (fun i j => hQ_side_lt (eO i).1 j) hQs_disj
        have hV_eq : (Finset.univ.biUnion fun i : Fin O.card => (Qs i).sites.image (toTorus L)) = V_occ := by
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, V_occ, img, Qs]
          constructor
          · rintro ⟨i, hi⟩; exact ⟨(eO i).1, (eO i).2, hi⟩
          · rintro ⟨b, hb, hx⟩; exact ⟨eO.symm ⟨b, hb⟩, by simpa using hx⟩
        have hV_card : (V_occ.card : ℝ) = ∑ b ∈ O, ((Q b).sites.card : ℝ) := by
          have hdisjO : (O : Set (Fin K_box)).PairwiseDisjoint img := by
            intro b₁ _ b₂ _ hne
            exact shiftedBox_pairwise_disjoint hq h2q s (fun h => hne (eB.symm.injective h))
          rw [Finset.card_biUnion hdisjO, Nat.cast_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          dsimp only [img]
          rw [Finset.card_image_of_injOn (box_toTorus_injOn (Q b) (hQ_side_lt b))]
        have hbdry_eq : (∑ i : Fin O.card, (latBoundaryCard (Qs i).sites : ℝ)) =
            ∑ b ∈ O, (latBoundaryCard (Q b).sites : ℝ) := by
          dsimp only [Qs]
          rw [eO.sum_comp (fun x : ↥O => (latBoundaryCard (Q x.1).sites : ℝ))]
          exact Finset.sum_coe_sort O fun b => (latBoundaryCard (Q b).sites : ℝ)
        have hind_eq : undopedMax ((torusGraph d.toNat L).induce {x : Site d.toNat L | x ∈ V_empty}) =
            undopedMax ((torusGraph d.toNat L).induce {x : Site d.toNat L | x ∉ V_occ}) := by
          have hbip1 : Bipartite ((torusGraph d.toNat L).induce {x : Site d.toNat L | x ∈ V_empty}) := by
            rcases hbip with ⟨ε, hε⟩; exact ⟨fun x => ε x.1, fun x y hxy => hε x.1 y.1 hxy⟩
          have hbip2 : Bipartite ((torusGraph d.toNat L).induce {x : Site d.toNat L | x ∉ V_occ}) := by
            rcases hbip with ⟨ε, hε⟩; exact ⟨fun x => ε x.1, fun x y hxy => hε x.1 y.1 hxy⟩
          rw [HubbardCoexistence.Phys.undopedMax_eq _ hbip1,
            HubbardCoexistence.Phys.undopedMax_eq _ hbip2]
          exact HubbardCoexistence.Phys.ExDensity.exMax_congr
            (Equiv.subtypeEquivRight fun x => by simp [V_empty])
            fun _ _ => Iff.rfl
        rw [hV_eq, hV_card, hbdry_eq] at hexc_O
        have hexc_lo : exchangeDensity d.toNat * (∑ b ∈ O, ((Q b).sites.card : ℝ)) -
            C_exc * (∑ b ∈ O, (latBoundaryCard (Q b).sites : ℝ)) ≤
            undopedMax (torusGraph d.toNat L) -
              undopedMax ((torusGraph d.toNat L).induce {x : Site d.toNat L | x ∈ V_empty}) := by
          rw [hind_eq]
          have := (abs_le.mp hexc_O).1
          linarith
        have hbdry_pow : ∑ b ∈ O, (latBoundaryCard (Q b).sites : ℝ) ≤
            ∑ _b ∈ O, C_bdry * (q : ℝ) ^ (d.toNat - 1) :=
          Finset.sum_le_sum fun b _ => box_boundary_le_pow d hq (Q b) (hQ_bounds b)
        -- Assemble per-`α` inequality
        rw [Finset.mul_sum]
        calc ∑ b ∈ O, p_loc α *
                (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box α b)) (σ_box α b) +
                  exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ) -
                  ((1 + C_exc) * C_bdry) * exchangeJ U * (q : ℝ) ^ (d.toNat - 1))
            = (∑ b ∈ O, p_loc α * stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box α b)) (σ_box α b)) +
                p_loc α * exchangeJ U * (exchangeDensity d.toNat * ∑ b ∈ O, ((Q b).sites.card : ℝ)) -
                p_loc α * exchangeJ U * ((1 + C_exc) * ∑ _b ∈ O, C_bdry * (q : ℝ) ^ (d.toNat - 1)) := by
              simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
                ← Finset.mul_sum]
              ring
          _ ≤ (∑ b ∈ O, (kin (stdSign (Site d.toNat L)) (G_box b) (gCut α) -
                  exchangeJ U * qf (exchangeMat (G_box b)) (gCut α))) +
                p_loc α * exchangeJ U * (exchangeDensity d.toNat * ∑ b ∈ O, ((Q b).sites.card : ℝ)) -
                p_loc α * exchangeJ U * ((1 + C_exc) * ∑ b ∈ O, (latBoundaryCard (Q b).sites : ℝ)) := by
              have h1 : (∑ b ∈ O, p_loc α * stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box α b)) (σ_box α b)) =
                  ∑ b ∈ O, (kin (stdSign (Site d.toNat L)) (G_box b) (gCut α) -
                    exchangeJ U * qf (exchangeMat (G_box b)) (gCut α)) :=
                Finset.sum_congr rfl hbox_ham
              rw [h1]
              have h2 : p_loc α * exchangeJ U * ((1 + C_exc) * ∑ b ∈ O, (latBoundaryCard (Q b).sites : ℝ)) ≤
                  p_loc α * exchangeJ U * ((1 + C_exc) * ∑ _b ∈ O, C_bdry * (q : ℝ) ^ (d.toNat - 1)) := by
                gcongr
              linarith
          _ ≤ kin (stdSign (Site d.toNat L)) (torusGraph d.toNat L) (gCut α) -
                exchangeJ U * qf (exchangeMat (torusGraph d.toNat L)) (gCut α) +
                exchangeJ U * undopedMax (torusGraph d.toNat L) * p_loc α := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
              have hmul_ex : exchangeJ U * qf (exchangeMat (torusGraph d.toNat L)) (gCut α) ≤
                  exchangeJ U * (∑ b ∈ O, qf (exchangeMat (G_box b)) (gCut α)) +
                  exchangeJ U * (undopedMax ((torusGraph d.toNat L).induce {x | x ∈ V_empty}) * p_loc α) +
                  exchangeJ U * ((∑ b ∈ O, (latBoundaryCard (Q b).sites : ℝ)) * p_loc α) := by
                nlinarith
              have hmul_exc : p_loc α * exchangeJ U *
                  (exchangeDensity d.toNat * ∑ b ∈ O, ((Q b).sites.card : ℝ) -
                    C_exc * ∑ b ∈ O, (latBoundaryCard (Q b).sites : ℝ)) ≤
                  p_loc α * exchangeJ U * (undopedMax (torusGraph d.toNat L) -
                    undopedMax ((torusGraph d.toNat L).induce {x | x ∈ V_empty})) :=
                mul_le_mul_of_nonneg_left hexc_lo (mul_nonneg hp_pos.le hJ_pos.le)
              linarith
    -- Step 8b: Sum `kin` and `exchangeMat` of `gCut α` over `α` = sum over `Z` of `cutVec Z`
    have hsum_kin_gCut : ∑ α : Fin M_pure, kin (stdSign (Site d.toNat L)) (torusGraph d.toNat L) (gCut α) =
        ∑ Z : Finset (Site d.toNat L), kin (stdSign (Site d.toNat L)) (torusGraph d.toNat L)
          (cutVec (stdSign (Site d.toNat L)) ηc η'c φ Z) := by
      rw [hsum_M]
      refine Finset.sum_congr rfl fun Z _ => ?_
      unfold kin
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hadj : (torusGraph d.toNat L).Adj x y
      · simp only [ite_eq_left hadj]
        simp_rw [ordCost_eq]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ζ _ => ?_
        unfold ordTerm
        by_cases hx : ζ x = none
        · rw [ite_eq_left hx]
          simp only [ite_eq_left hx]
          by_cases hy : ζ y = none
          · simp only [ite_eq_left hy, hsum_nv_norm Z ζ]
          · simp only [ite_eq_right hy]
            by_cases hsame : siteBox hq h2q s x = siteBox hq h2q s y
            · -- `swapAt x y ζ` has the SAME `boxCnt` as `ζ`!
              have hcnt_sw : boxCnt (swapAt x y ζ) = boxCnt ζ := by
                funext b; apply Fin.ext; dsimp only [boxCnt]
                congr 1; unfold rawCnt
                have hsw_holes : holes (swapAt x y ζ) = insert y ((holes ζ).erase x) := by
                  ext v
                  simp only [Exclusion.mem_holes, Finset.mem_insert, Finset.mem_erase]
                  by_cases hvx : v = x
                  · subst hvx; simp [swapAt_left, hy, (torusGraph d.toNat L).ne_of_adj hadj]
                  · by_cases hvy : v = y
                    · subst hvy; simp [swapAt_right, hx]
                    · simp [swapAt_of_ne hvx hvy, hvx, hvy]
                rw [hsw_holes]
                by_cases hbx : eB (siteBox hq h2q s x) = b
                · have hby : eB (siteBox hq h2q s y) = b := by rw [← hsame, hbx]
                  rw [Finset.filter_insert, ite_eq_left hby, Finset.card_insert_of_notMem]
                  · rw [Finset.filter_erase, Finset.card_erase_of_mem]
                    · have hpos : 1 ≤ ((holes ζ).filter (fun u => eB (siteBox hq h2q s u) = b)).card :=
                        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Exclusion.mem_holes.mpr hx, hbx⟩⟩
                      omega
                    · exact Finset.mem_filter.mpr ⟨Exclusion.mem_holes.mpr hx, hbx⟩
                  · intro hm
                    rw [Finset.mem_filter] at hm
                    exact hy (Exclusion.mem_holes.mp (Finset.mem_of_mem_erase hm.1))
                · have hby : eB (siteBox hq h2q s y) ≠ b := by rwa [← hsame]
                  rw [Finset.filter_insert, ite_eq_right hby, Finset.filter_erase,
                    Finset.erase_eq_of_notMem (by simp [hbx])]
              rw [Finset.sum_eq_single (boxCnt ζ)]
              · simp [gCut, hcnt_sw]
              · intro nv _ hne; simp [gCut, hcnt_sw, Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · -- Different boxes: `wallDist s x = 0` and `wallDist s y = 0`, so BOTH sides are `0`!
              have hD0 := (wallDist_adj_cases hd hq h2q s x y hadj).1 hsame
              have hηx0 : ηc x = 0 := cutEta_eq_zero_of_wallDist_zero q w hD0.1
              have hηy0 : ηc y = 0 := cutEta_eq_zero_of_wallDist_zero q w hD0.2
              have hc1 : cutVec (stdSign (Site d.toNat L)) ηc η'c φ Z ζ = 0 := by
                unfold cutVec
                split_ifs with hZ
                · have : ∏ u ∈ holes ζ, ηc u = 0 :=
                    Finset.prod_eq_zero (Exclusion.mem_holes.mpr hx) hηx0
                  simp [this]
                · rfl
              have hc2 : cutVec (stdSign (Site d.toNat L)) ηc η'c φ Z (swapAt x y ζ) = 0 := by
                unfold cutVec
                split_ifs with hZ
                · have hyh : y ∈ holes (swapAt x y ζ) := by
                    rw [Exclusion.mem_holes, swapAt_right]; exact hx
                  have : ∏ u ∈ holes (swapAt x y ζ), ηc u = 0 := Finset.prod_eq_zero hyh hηy0
                  simp [this]
                · rfl
              have hg1 : ∀ nv, gCut (eM (Z, nv)) ζ = 0 := fun nv => by simp [gCut, hc1]
              have hg2 : ∀ nv, gCut (eM (Z, nv)) (swapAt x y ζ) = 0 := fun nv => by simp [gCut, hc2]
              simp [hc1, hc2, hg1, hg2]
        · simp [hx]
      · simp [hadj]
    have hsum_ex_gCut : ∑ α : Fin M_pure, qf (exchangeMat (torusGraph d.toNat L)) (gCut α) =
        ∑ Z : Finset (Site d.toNat L), qf (exchangeMat (torusGraph d.toNat L))
          (cutVec (stdSign (Site d.toNat L)) ηc η'c φ Z) := by
      rw [hsum_M]
      refine Finset.sum_congr rfl fun Z _ => ?_
      simp_rw [Crossover.qf_exchangeMat, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hadj : (torusGraph d.toNat L).Adj x y
      · simp only [ite_eq_left hadj]
        unfold sngl
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ζ _ => ?_
        by_cases hxy : ζ x ≠ none ∧ ζ y ≠ none
        · simp only [ite_eq_left hxy]
          have hsw_holes : holes (swapAt x y ζ) = holes ζ := holes_swapAt hxy.1 hxy.2
          have hcnt_sw : boxCnt (swapAt x y ζ) = boxCnt ζ := by
            funext b; apply Fin.ext; simp [boxCnt, rawCnt, hsw_holes]
          rw [Finset.sum_eq_single (boxCnt ζ)]
          · simp [gCut, hcnt_sw]
          · intro nv _ hne; simp [gCut, hcnt_sw, Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp [hxy]
      · simp [hadj]
    -- Step 8c: Express `stateDopingY d L U h ρ` via `kin φ`, `exchange φ`, `undopedMax`
    have hY_eq : stateDopingY d L U h ρ =
        kin (stdSign (Site d.toNat L)) (torusGraph d.toNat L) φ -
          exchangeJ U * qf (exchangeMat (torusGraph d.toNat L)) φ +
          exchangeJ U * undopedMax (torusGraph d.toNat L) := by
      unfold stateDopingY
      rw [CellMeas.stateExpect_pureOp, ← hψ_eq_tj,
        inner_tjToFock_tJOp hg_vac (exchangeJ U) φ,
        CellMeas.torusF_zero_eq_neg_mul_undopedMax d L U hU]
      have hqf_split : qf (tjMat (stdSign (Site d.toNat L)) (torusGraph d.toNat L) (exchangeJ U)) φ =
          qf (tjHopMat (stdSign (Site d.toNat L)) (torusGraph d.toNat L)) φ -
            exchangeJ U * qf (exchangeMat (torusGraph d.toNat L)) φ := by
        unfold qf tjMat
        simp_rw [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hqf_split]
      have hksos := kinetic_sos (stdSign (Site d.toNat L)) (torusGraph d.toNat L) φ
      have hdeg_sum : (∑ η : TJConf (Site d.toNat L),
          (∑ x ∈ holes η, ((Finset.univ.filter fun y => (torusGraph d.toNat L).Adj x y).card : ℝ)) *
            ‖φ η‖ ^ 2) = 2 * d.toReal * (h : ℝ) := by
        have h1 : ∀ η, (∑ x ∈ holes η,
            ((Finset.univ.filter fun y => (torusGraph d.toNat L).Adj x y).card : ℝ)) * ‖φ η‖ ^ 2 =
            2 * d.toReal * (h : ℝ) * ‖φ η‖ ^ 2 := by
          intro η
          by_cases hφ0 : φ η = 0
          · simp [hφ0]
          · simp_rw [torus_degree_aux d.toNat L hL3]
            rw [Finset.sum_const, nsmul_eq_mul, hφ_holes_card η hφ0, hd_real]
            push_cast; ring
        simp_rw [h1, ← Finset.mul_sum]
        change 2 * d.toReal * (h : ℝ) * nsq φ = _
        rw [hφ_nsq, mul_one]
      linarith
    -- Step 8d: Sum `hα_bound` over `α`, apply Steps 3 and 4
    have hgrad_rewrite : (∑ x : Site d.toNat L, siteWt φ x *
        ∑ y : Site d.toNat L, if (torusGraph d.toNat L).Adj x y then
          ((ηc x - ηc y) ^ 2 + (η'c x - η'c y) ^ 2) else 0) =
        ∑ X : Finset (Site d.toNat L), holeSetProb ρ X *
          ∑ x ∈ X, ∑ y : Site d.toNat L, if (torusGraph d.toNat L).Adj x y then
            ((ηc x - ηc y) ^ 2 + (η'c x - η'c y) ^ 2) else 0 := by
      rw [hsum_holeProb]
      unfold siteWt
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [Finset.mul_sum]
      have hterm_x : ∀ x : Site d.toNat L,
          (if η x = none then ‖φ η‖ ^ 2 else 0) *
            (∑ y : Site d.toNat L, if (torusGraph d.toNat L).Adj x y then
              ((ηc x - ηc y) ^ 2 + (η'c x - η'c y) ^ 2) else 0) =
          if x ∈ holes η then ‖φ η‖ ^ 2 *
            (∑ y : Site d.toNat L, if (torusGraph d.toNat L).Adj x y then
              ((ηc x - ηc y) ^ 2 + (η'c x - η'c y) ^ 2) else 0) else 0 := by
        intro x
        by_cases hx : η x = none
        · rw [ite_eq_left hx, ite_eq_left (Exclusion.mem_holes.mpr hx)]
        · rw [ite_eq_right hx, ite_eq_right (fun h => hx (Exclusion.mem_holes.mp h)), zero_mul]
      simp_rw [hterm_x, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x; simp
    have hsum_α := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hα_bound α
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hp_sum, mul_one, hsum_kin_gCut, hsum_ex_gCut] at hsum_α
    have hstep3 := sum_kin_cutVec_le (stdSign (Site d.toNat L)) (torusGraph d.toNat L) ηc η'c hηsq φ
    have hstep4 := sum_exchange_cutVec_ge (stdSign (Site d.toNat L)) (torusGraph d.toNat L) ηc η'c hηsq φ
    rw [hY_eq, ← hgrad_rewrite]
    nlinarith
  -- Conjunct 9: Window observables when `w + ⌈ℓ R⌉₊ ≤ t`
  have hwin : ∀ (ℓ : ℝ), 0 < ℓ → w + ⌈ℓ * polaronR d U⌉₊ ≤ t →
      let R := polaronR d U
      let hR := polaronR_pos d hU
      (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
          (n_box α b : ℝ) * boxBoundaryHoleFrac (Q b) R ℓ (n_box α b) (σ_box α b) ≤
        ∑ X : Finset (Site d.toNat L), holeSetProb ρ X *
          ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ)) ∧
      (∀ (Φ : PointConfig d.toNat ℓ → ℝ), (∀ ζ, |Φ ζ| ≤ 1) →
        |(h : ℝ)⁻¹ * (∑ S : Conf (Site d.toNat L), basisProb ρ S *
            ∑ x₀ ∈ emptySites S, Φ (otherWindowHoleConfig d L R ℓ hR x₀ S)) -
          (h : ℝ)⁻¹ * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
            (n_box α b : ℝ) * boxTypicalHoleAvg (Q b) R ℓ hR (n_box α b) Φ (σ_box α b)| ≤
          2 * (h : ℝ)⁻¹ * ∑ X : Finset (Site d.toNat L), holeSetProb ρ X *
            ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ)) ∧
      (|typicalHoleSpinNorm d L R ℓ h ρ -
          (h : ℝ)⁻¹ * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
            (n_box α b : ℝ) * boxTypicalSpinAvg (Q b) R ℓ (n_box α b) (σ_box α b)| ≤
        6 * (h : ℝ)⁻¹ * ∑ X : Finset (Site d.toNat L), holeSetProb ρ X *
          ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ)) := by
    intro ℓ hℓ hwtℓ
    set R := polaronR d U
    have hR : 0 < R := polaronR_pos d hU
    have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbase_pt : ∀ (α : Fin M_pure) (b : Fin K_box) (f : Conf ↥(Q b).sites → ℝ),
        1 ≤ n_box α b →
        p_loc α * (∑ S_in : Conf ↥(Q b).sites, basisProb (σ_box α b) S_in * f S_in) =
          ∑ ζ : TJConf (Site d.toNat L), ‖gCut α ζ‖ ^ 2 *
            f (Finset.univ.filter fun p : ↥(Q b).sites × Fin 2 => (eQ b p.1, p.2) ∈ emb ζ) := by
      intro α b f hnb1
      have hp0 : p_loc α ≠ 0 := by intro h0; simp [n_box, h0] at hnb1
      have hbp_scale : ∀ S_in, p_loc α * basisProb (σ_box α b) S_in =
          basisProb (ptBoxOp (eQ b) (gOrd b) (tjToFock g (gCut α))) S_in := by
        intro S_in
        dsimp only [σ_box]
        rw [ite_eq_right hp0]
        unfold basisProb
        rw [LinearMap.smul_apply, inner_smul_right, ← Complex.ofReal_inv, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          ← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
      rw [Finset.mul_sum]
      have h1 : (∑ S_in : Conf ↥(Q b).sites, p_loc α * (basisProb (σ_box α b) S_in * f S_in)) =
          ∑ S_in : Conf ↥(Q b).sites, ∑ S_out,
            ‖tjToFock g (gCut α) (joinCfg (eQ b) S_in S_out)‖ ^ 2 * f S_in := by
        refine Finset.sum_congr rfl fun S_in _ => ?_
        rw [← mul_assoc, hbp_scale S_in, basisProb_ptBoxOp (eQ b) (hgOrd_sq b), Finset.sum_mul]
      rw [h1, ← Finset.sum_product']
      -- Reindex `(S_in, S_out) ↦ joinCfg (eQ b) S_in S_out` → `Conf (Site d.toNat L)` → `TJConf`
      let pullIn : Conf (Site d.toNat L) → Conf ↥(Q b).sites :=
        fun S => Finset.univ.filter fun p => (eQ b p.1, p.2) ∈ S
      let pullOut : Conf (Site d.toNat L) → Finset ({w : Site d.toNat L // ∀ u : ↥(Q b).sites, eQ b u ≠ w} × Fin 2) :=
        fun S => Finset.univ.filter fun p => (p.1.1, p.2) ∈ S
      have hleft : ∀ S_in S_out, pullIn (joinCfg (eQ b) S_in S_out) = S_in := fun S_in S_out => by
        ext ⟨u, σ⟩; simp [pullIn, mem_joinCfg_in]
      have hright : ∀ S_in S_out, pullOut (joinCfg (eQ b) S_in S_out) = S_out := fun S_in S_out => by
        ext ⟨w, ρ⟩
        simp only [pullOut, Finset.mem_filter, Finset.mem_univ, true_and, joinCfg, Finset.mem_union,
          Finset.mem_image, Prod.mk.injEq, Prod.exists]
        constructor
        · rintro (⟨u, _, _, heq, _⟩ | ⟨w', _, hmem, heq, rfl⟩)
          · exact absurd heq (w.2 u)
          · have : w' = w := Subtype.ext heq; subst this; exact hmem
        · intro hmem; exact Or.inr ⟨w, ρ, hmem, rfl, rfl⟩
      have hjoin : ∀ S, joinCfg (eQ b) (pullIn S) (pullOut S) = S := fun S => by
        ext ⟨w, ρ⟩
        simp only [joinCfg, pullIn, pullOut, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, Prod.mk.injEq, Prod.exists]
        by_cases h : ∃ u : ↥(Q b).sites, eQ b u = w
        · rcases h with ⟨u, rfl⟩
          constructor
          · rintro (⟨u', ρ', hmem, heq, rfl⟩ | ⟨w', _, _, heq, _⟩)
            · rw [(eQ b).injective heq] at hmem; exact hmem
            · exact absurd heq.symm (w'.2 u)
          · intro hmem; exact Or.inl ⟨u, ρ, hmem, rfl, rfl⟩
        · have hw : ∀ u : ↥(Q b).sites, eQ b u ≠ w := fun u hu => h ⟨u, hu⟩
          constructor
          · rintro (⟨u', _, _, heq, _⟩ | ⟨w', ρ', hmem, rfl, rfl⟩)
            · exact absurd heq (hw u')
            · exact hmem
          · intro hmem; exact Or.inr ⟨⟨w, hw⟩, ρ, hmem, rfl, rfl⟩
      have hS_sum : (∑ p ∈ (Finset.univ : Finset (Conf ↥(Q b).sites)) ×ˢ Finset.univ,
          ‖tjToFock g (gCut α) (joinCfg (eQ b) p.1 p.2)‖ ^ 2 * f p.1) =
          ∑ S : Conf (Site d.toNat L), ‖tjToFock g (gCut α) S‖ ^ 2 * f (pullIn S) := by
        refine Finset.sum_bij (fun p _ => joinCfg (eQ b) p.1 p.2) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ _ p₂ _ heq
          have h1 := congrArg pullIn heq; have h2 := congrArg pullOut heq
          rw [hleft, hleft] at h1; rw [hright, hright] at h2
          exact Prod.ext h1 h2
        · intro S _; exact ⟨(pullIn S, pullOut S), Finset.mem_univ _, hjoin S⟩
        · intro p _; rw [hleft]
      rw [hS_sum]
      have hfilt : (∑ S : Conf (Site d.toNat L), ‖tjToFock g (gCut α) S‖ ^ 2 * f (pullIn S)) =
          ∑ S ∈ Finset.univ.filter (fun S : Conf (Site d.toNat L) => NoDouble S),
            ‖tjToFock g (gCut α) S‖ ^ 2 * f (pullIn S) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hnd : NoDouble S
        · rw [ite_eq_left hnd]
        · rw [ite_eq_right hnd, tjToFock_mem_projected g (gCut α) S hnd, norm_zero,
            zero_pow two_ne_zero, zero_mul]
      rw [hfilt]
      symm
      refine Finset.sum_bij (fun ζ _ => emb ζ) ?_ ?_ ?_ ?_
      · intro ζ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, noDouble_emb ζ⟩
      · intro ζ₁ _ ζ₂ _ heq; exact emb_injective heq
      · intro S hS
        rw [Finset.mem_filter] at hS
        obtain ⟨ζ, rfl⟩ := exists_emb_of_noDouble hS.2
        exact ⟨ζ, Finset.mem_univ _, rfl⟩
      · intro ζ _
        rw [tjToFock_apply_emb, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
          sq (g ζ), hg_vac.sq_one ζ, one_mul]
    -- Helper: lift correspondence between `emptySites (pullIn b (emb ζ))` and `(holes ζ).filter (box = b)`
    have hpull_empty : ∀ (b : Fin K_box) (ζ : TJConf (Site d.toNat L)) (u : ↥(Q b).sites),
        u ∈ emptySites (Finset.univ.filter fun p : ↥(Q b).sites × Fin 2 =>
          (eQ b p.1, p.2) ∈ emb ζ) ↔ eQ b u ∈ holes ζ := by
      intro b ζ u
      simp [emptySites, mem_emb]
      cases h : ζ (eQ b u) with
      | none => simp
      | some σ => fin_cases σ <;> simp
    have hbox_int_iff : ∀ (b : Fin K_box) (r : ℕ) (u : ↥(Q b).sites),
        boxIsInteriorSite (Q b) r u ↔ r ≤ wallDist (q := q) s (eQ b u) := by
      intro b r u
      have hsb : siteBox hq h2q s (eQ b u) = eB.symm b :=
        (mem_boxImg_iff hq h2q s (eQ b u) (eB.symm b)).mp (Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩)
      have hlift : (liftSite hq h2q s (eQ b u)).1 = u.1 := by
        have hmem1 : (liftSite hq h2q s (eQ b u)).1 ∈ (Q b).sites := by
          have h := (liftSite hq h2q s (eQ b u)).2
          dsimp only [Q]
          convert h using 2
          exact congrArg (shiftedBox L q hq h2q s) hsb.symm
        exact box_toTorus_injOn (Q b) (hQ_side_lt b) hmem1 u.2 (toTorus_liftSite hq h2q s (eQ b u))
      rw [wallDist_ge_iff hd hq h2q s (eQ b u) r]
      unfold boxIsInteriorSite
      refine forall_congr' fun j => ?_
      have hlo : (shiftedBox L q hq h2q s (siteBox hq h2q s (eQ b u))).lo j = (Q b).lo j := by
        dsimp only [Q]; rw [hsb]
      have hsd : (shiftedBox L q hq h2q s (siteBox hq h2q s (eQ b u))).side j = (Q b).side j := by
        dsimp only [Q]; rw [hsb]
      rw [hlo, hsd, hlift]
    -- Sub-conjunct 9a: `boxBoundaryHoleFrac` bound
    have h9a : ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
        (n_box α b : ℝ) * boxBoundaryHoleFrac (Q b) R ℓ (n_box α b) (σ_box α b) ≤
        ∑ X : Finset (Site d.toNat L), holeSetProb ρ X *
          ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ) := by
      have hα_eq : ∀ α : Fin M_pure,
          p_loc α * ∑ b with 1 ≤ n_box α b,
            (n_box α b : ℝ) * boxBoundaryHoleFrac (Q b) R ℓ (n_box α b) (σ_box α b) =
          ∑ ζ : TJConf (Site d.toNat L), ‖gCut α ζ‖ ^ 2 *
            (((holes ζ).filter fun x => wallDist (q := q) s x < ⌈ℓ * R⌉₊).card : ℝ) := by
        intro α
        rw [Finset.mul_sum]
        have hb_eq : ∀ b ∈ Finset.univ.filter (fun b => 1 ≤ n_box α b),
            p_loc α * ((n_box α b : ℝ) * boxBoundaryHoleFrac (Q b) R ℓ (n_box α b) (σ_box α b)) =
            ∑ ζ : TJConf (Site d.toNat L), ‖gCut α ζ‖ ^ 2 *
              (((holes ζ).filter fun x => eB (siteBox hq h2q s x) = b ∧
                wallDist (q := q) s x < ⌈ℓ * R⌉₊).card : ℝ) := by
          intro b hb
          have hnb1 : 1 ≤ n_box α b := (Finset.mem_filter.mp hb).2
          have hnbpos : (0 : ℝ) < (n_box α b : ℝ) := Nat.cast_pos.mpr (by omega)
          unfold boxBoundaryHoleFrac
          rw [← mul_assoc (n_box α b : ℝ), mul_inv_cancel₀ hnbpos.ne', one_mul]
          rw [hbase_pt α b _ hnb1]
          refine Finset.sum_congr rfl fun ζ _ => ?_
          congr 1
          exact_mod_cast (Finset.card_bij (fun u _ => eQ b u)
            (fun u hu => by
              rw [Finset.mem_filter] at hu ⊢
              have hsb : siteBox hq h2q s (eQ b u) = eB.symm b :=
                (mem_boxImg_iff hq h2q s (eQ b u) (eB.symm b)).mp
                  (Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩)
              refine ⟨(hpull_empty b ζ u).mp hu.1, by rw [hsb, eB.apply_symm_apply], ?_⟩
              have hnot := hu.2
              rw [hbox_int_iff] at hnot
              omega)
            (fun u₁ _ u₂ _ h => (eQ b).injective h)
            (fun x hx => by
              rw [Finset.mem_filter] at hx
              have hsb : siteBox hq h2q s x = eB.symm b := eB.injective (by simpa using hx.2.1)
              rcases Finset.mem_image.mp ((mem_boxImg_iff hq h2q s x (eB.symm b)).mpr hsb) with ⟨u, hu, rfl⟩
              refine ⟨⟨u, hu⟩, Finset.mem_filter.mpr ⟨(hpull_empty b ζ ⟨u, hu⟩).mpr hx.1, ?_⟩, rfl⟩
              rw [hbox_int_iff]
              change ¬(⌈ℓ * R⌉₊ ≤ wallDist (q := q) s (toTorus L u))
              omega))
        rw [Finset.sum_congr rfl hb_eq, Finset.sum_comm]
        refine Finset.sum_congr rfl fun ζ _ => ?_
        rw [← Finset.mul_sum]
        by_cases hζ0 : gCut α ζ = 0
        · simp [hζ0]
        · congr 1
          have hp0 : p_loc α ≠ 0 := by
            intro h0
            have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0 ζ (Finset.mem_univ _)
            exact hζ0 (norm_eq_zero.mp (sq_eq_zero_iff.mp this))
          have hs := hgCut_supp α ζ hζ0
          have hsum_all : (∑ b ∈ Finset.univ.filter (fun b => 1 ≤ n_box α b),
              ((holes ζ).filter fun x => eB (siteBox hq h2q s x) = b ∧
                wallDist (q := q) s x < ⌈ℓ * R⌉₊).card) =
              ((holes ζ).filter fun x => wallDist (q := q) s x < ⌈ℓ * R⌉₊).card := by
            rw [← Finset.card_biUnion]
            · congr 1
              ext x
              simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨_, _, hx, _, hlt⟩; exact ⟨hx, hlt⟩
              · rintro ⟨hx, hlt⟩
                refine ⟨eB (siteBox hq h2q s x), ?_, hx, rfl, hlt⟩
                have hraw1 : 1 ≤ rawCnt ζ (eB (siteBox hq h2q s x)) :=
                  Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
                simp only [n_box, ite_eq_right hp0, ← hs.2.2.2.1 _]; exact hraw1
            · intro b₁ _ b₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro x hx₁ hx₂
              rw [Finset.mem_filter] at hx₁ hx₂
              exact hne (hx₁.2.1.symm.trans hx₂.2.1)
          exact_mod_cast hsum_all
      simp_rw [hα_eq]
      rw [hsum_M]
      have hZ_sum : ∀ Z, ∑ nv : Fin K_box → Fin (h + 1),
          ∑ ζ : TJConf (Site d.toNat L), ‖gCut (eM (Z, nv)) ζ‖ ^ 2 *
            (((holes ζ).filter fun x => wallDist (q := q) s x < ⌈ℓ * R⌉₊).card : ℝ) =
          ∑ ζ : TJConf (Site d.toNat L),
            ‖cutVec (stdSign (Site d.toNat L)) ηc η'c φ Z ζ‖ ^ 2 *
              (((holes ζ).filter fun x => wallDist (q := q) s x < ⌈ℓ * R⌉₊).card : ℝ) := by
        intro Z; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ζ _ => by rw [← Finset.sum_mul, hsum_nv_norm Z ζ]
      simp_rw [hZ_sum]
      rw [sum_cutVec_norm_sq_mul _ ηc η'c φ (fun _ ζ =>
        (((holes ζ).filter fun x => wallDist (q := q) s x < ⌈ℓ * R⌉₊).card : ℝ)), hsum_holeProb]
      refine Finset.sum_le_sum fun η _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      calc ∑ Z ∈ (holes η).powerset,
              (∏ u ∈ holes η \ Z, ηc u ^ 2) * (∏ z ∈ Z, η'c z ^ 2) *
                (((holes (fillUp Z η)).filter fun x => wallDist (q := q) s x < ⌈ℓ * R⌉₊).card : ℝ)
          ≤ ∑ Z ∈ (holes η).powerset,
              (∏ u ∈ holes η \ Z, ηc u ^ 2) * (∏ z ∈ Z, η'c z ^ 2) *
                (((holes η).filter fun x => wallDist (q := q) s x < t).card : ℝ) := by
            refine Finset.sum_le_sum fun Z _ => mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _) (Finset.prod_nonneg fun _ _ => sq_nonneg _))
            rw [holes_fillUp]
            exact_mod_cast Finset.card_le_card fun x hx => by
              rw [Finset.mem_filter, Finset.mem_sdiff] at hx
              exact Finset.mem_filter.mpr ⟨hx.1.1, by omega⟩
        _ = ((holes η).filter fun x => wallDist (q := q) s x < t).card := by
            rw [← Finset.sum_mul, sum_powerset_prod_sdiff_mul_prod,
              Finset.prod_eq_one (fun u _ => hηsq u), one_mul]
    -- Sub-conjunct 9b: `boxTypicalHoleAvg` bound
    have h9b : ∀ (Φ : PointConfig d.toNat ℓ → ℝ), (∀ ζ, |Φ ζ| ≤ 1) →
        |(h : ℝ)⁻¹ * (∑ S : Conf (Site d.toNat L), basisProb ρ S *
            ∑ x₀ ∈ emptySites S, Φ (otherWindowHoleConfig d L R ℓ hR x₀ S)) -
          (h : ℝ)⁻¹ * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
            (n_box α b : ℝ) * boxTypicalHoleAvg (Q b) R ℓ hR (n_box α b) Φ (σ_box α b)| ≤
          2 * (h : ℝ)⁻¹ * ∑ X : Finset (Site d.toNat L), holeSetProb ρ X *
            ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ) := by
      intro Φ hΦ1
      -- Rewrite the torus sum over `η : TJConf`
      have htor_eq : (∑ S : Conf (Site d.toNat L), basisProb ρ S *
            ∑ x₀ ∈ emptySites S, Φ (otherWindowHoleConfig d L R ℓ hR x₀ S)) =
          ∑ η : TJConf (Site d.toNat L), ‖φ η‖ ^ 2 *
            ∑ x₀ ∈ holes η, Φ (otherWindowHoleConfig d L R ℓ hR x₀ (emb η)) := by
        have hfilt : (∑ S : Conf (Site d.toNat L), basisProb ρ S *
              ∑ x₀ ∈ emptySites S, Φ (otherWindowHoleConfig d L R ℓ hR x₀ S)) =
            ∑ S ∈ Finset.univ.filter (fun S : Conf (Site d.toNat L) => NoDouble S), basisProb ρ S *
              ∑ x₀ ∈ emptySites S, Φ (otherWindowHoleConfig d L R ℓ hR x₀ S) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun S _ => ?_
          by_cases hnd : NoDouble S
          · rw [ite_eq_left hnd]
          · rw [ite_eq_right hnd, hbasis_pure, hψ_proj S hnd, norm_zero, zero_pow two_ne_zero, zero_mul]
        rw [hfilt]; symm
        refine Finset.sum_bij (fun η _ => emb η) ?_ ?_ ?_ ?_
        · intro η _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, noDouble_emb η⟩
        · intro η₁ _ η₂ _ heq; exact emb_injective heq
        · intro S hS
          rw [Finset.mem_filter] at hS; obtain ⟨η, rfl⟩ := exists_emb_of_noDouble hS.2
          exact ⟨η, Finset.mem_univ _, rfl⟩
        · intro η _; rw [hφ_norm_eq, emb_emptySites]
      -- Rewrite the box sum over `(Z, ζ)` → `(η, Z ⊆ holes η)`
      have hbox_α : ∀ α : Fin M_pure,
          p_loc α * ∑ b with 1 ≤ n_box α b,
            (n_box α b : ℝ) * boxTypicalHoleAvg (Q b) R ℓ hR (n_box α b) Φ (σ_box α b) =
          ∑ ζ : TJConf (Site d.toNat L), ‖gCut α ζ‖ ^ 2 *
            ∑ x₀ ∈ (holes ζ).filter (fun x => ⌈ℓ * R⌉₊ ≤ wallDist (q := q) s x),
              Φ (boxOtherWindowHoleConfig (shiftedBox L q hq h2q s (siteBox hq h2q s x₀)) R ℓ hR
                (liftSite hq h2q s x₀)
                (Finset.univ.filter fun p => (toTorus L p.1.1, p.2) ∈ emb ζ)) := by
        intro α
        rw [Finset.mul_sum]
        have hb_eq : ∀ b ∈ Finset.univ.filter (fun b => 1 ≤ n_box α b),
            p_loc α * ((n_box α b : ℝ) * boxTypicalHoleAvg (Q b) R ℓ hR (n_box α b) Φ (σ_box α b)) =
            ∑ ζ : TJConf (Site d.toNat L), ‖gCut α ζ‖ ^ 2 *
              ∑ x₀ ∈ (holes ζ).filter (fun x => eB (siteBox hq h2q s x) = b ∧
                  ⌈ℓ * R⌉₊ ≤ wallDist (q := q) s x),
                Φ (boxOtherWindowHoleConfig (shiftedBox L q hq h2q s (siteBox hq h2q s x₀)) R ℓ hR
                  (liftSite hq h2q s x₀)
                  (Finset.univ.filter fun p => (toTorus L p.1.1, p.2) ∈ emb ζ)) := by
          intro b hb
          have hnb1 : 1 ≤ n_box α b := (Finset.mem_filter.mp hb).2
          have hnbpos : (0 : ℝ) < (n_box α b : ℝ) := Nat.cast_pos.mpr (by omega)
          unfold boxTypicalHoleAvg
          rw [← mul_assoc (n_box α b : ℝ), mul_inv_cancel₀ hnbpos.ne', one_mul]
          rw [hbase_pt α b _ hnb1]
          refine Finset.sum_congr rfl fun ζ _ => ?_
          congr 1
          refine Finset.sum_bij (fun u _ => eQ b u) ?_ ?_ ?_ ?_
          · intro u hu
            rw [Finset.mem_filter] at hu ⊢
            have hsb : siteBox hq h2q s (eQ b u) = eB.symm b :=
              (mem_boxImg_iff hq h2q s (eQ b u) (eB.symm b)).mp (Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩)
            exact ⟨(hpull_empty b ζ u).mp hu.1, by rw [hsb, eB.apply_symm_apply], (hbox_int_iff b _ u).mp hu.2⟩
          · intro u₁ _ u₂ _ h; exact (eQ b).injective h
          · intro x hx
            rw [Finset.mem_filter] at hx
            have hsb : siteBox hq h2q s x = eB.symm b := eB.injective (by simpa using hx.2.1)
            rcases Finset.mem_image.mp ((mem_boxImg_iff hq h2q s x (eB.symm b)).mpr hsb) with ⟨u, hu, rfl⟩
            exact ⟨⟨u, hu⟩, Finset.mem_filter.mpr ⟨(hpull_empty b ζ ⟨u, hu⟩).mpr hx.1,
              (hbox_int_iff b _ ⟨u, hu⟩).mpr hx.2.2⟩, rfl⟩
          · intro u _
            have hsb : siteBox hq h2q s (eQ b u) = eB.symm b :=
              (mem_boxImg_iff hq h2q s (eQ b u) (eB.symm b)).mp (Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩)
            have hlift : (liftSite hq h2q s (eQ b u)).1 = u.1 := by
              have hmem1 : (liftSite hq h2q s (eQ b u)).1 ∈ (Q b).sites := by
                have h := (liftSite hq h2q s (eQ b u)).2
                dsimp only [Q]; convert h using 2; exact congrArg (shiftedBox L q hq h2q s) hsb.symm
              exact box_toTorus_injOn (Q b) (hQ_side_lt b) hmem1 u.2 (toTorus_liftSite hq h2q s (eQ b u))
            -- Equal `PointConfig` via `pointConfig_eq_of_bij` since both sets have identical integer sites!
            congr 1
            have htrans : ∀ (b₁ b₂ : B) (hb : b₁ = b₂)
                (u₁ : ↥(shiftedBox L q hq h2q s b₁).sites) (u₂ : ↥(shiftedBox L q hq h2q s b₂).sites),
                u₁.1 = u₂.1 →
                boxOtherWindowHoleConfig (shiftedBox L q hq h2q s b₁) R ℓ hR u₁
                  (Finset.univ.filter fun p => (toTorus L p.1.1, p.2) ∈ emb ζ) =
                boxOtherWindowHoleConfig (shiftedBox L q hq h2q s b₂) R ℓ hR u₂
                  (Finset.univ.filter fun p => (toTorus L p.1.1, p.2) ∈ emb ζ) := by
              rintro b₁ _ rfl u₁ u₂ hu12
              have : u₁ = u₂ := Subtype.ext hu12
              rw [this]
            exact htrans (eB.symm b) (siteBox hq h2q s (eQ b u)) hsb.symm u
              (liftSite hq h2q s (eQ b u)) hlift.symm
        rw [Finset.sum_congr rfl hb_eq, Finset.sum_comm]
        refine Finset.sum_congr rfl fun ζ _ => ?_
        rw [← Finset.mul_sum]
        by_cases hζ0 : gCut α ζ = 0
        · simp [hζ0]
        · congr 1
          have hp0 : p_loc α ≠ 0 := by
            intro h0
            have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0 ζ (Finset.mem_univ _)
            exact hζ0 (norm_eq_zero.mp (sq_eq_zero_iff.mp this))
          have hs := hgCut_supp α ζ hζ0
          rw [← Finset.sum_biUnion]
          · congr 1; ext x
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨_, _, hx, _, hge⟩; exact ⟨hx, hge⟩
            · rintro ⟨hx, hge⟩
              refine ⟨eB (siteBox hq h2q s x), ?_, hx, rfl, hge⟩
              have hraw1 : 1 ≤ rawCnt ζ (eB (siteBox hq h2q s x)) :=
                Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
              simp only [n_box, ite_eq_right hp0, ← hs.2.2.2.1 _]; exact hraw1
          · intro b₁ _ b₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro x hx₁ hx₂
            rw [Finset.mem_filter] at hx₁ hx₂
            exact hne (hx₁.2.1.symm.trans hx₂.2.1)
      have hbox_tot : (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
            (n_box α b : ℝ) * boxTypicalHoleAvg (Q b) R ℓ hR (n_box α b) Φ (σ_box α b)) =
          ∑ η : TJConf (Site d.toNat L), ‖φ η‖ ^ 2 *
            ∑ Z ∈ (holes η).powerset,
              (∏ u ∈ holes η \ Z, ηc u ^ 2) * (∏ z ∈ Z, η'c z ^ 2) *
                ∑ x₀ ∈ (holes (fillUp Z η)).filter (fun x => ⌈ℓ * R⌉₊ ≤ wallDist (q := q) s x),
                  Φ (boxOtherWindowHoleConfig (shiftedBox L q hq h2q s (siteBox hq h2q s x₀)) R ℓ hR
                    (liftSite hq h2q s x₀)
                    (Finset.univ.filter fun p => (toTorus L p.1.1, p.2) ∈ emb (fillUp Z η))) := by
        simp_rw [hbox_α]
        rw [hsum_M]
        have hZ : ∀ Z, ∑ nv : Fin K_box → Fin (h + 1),
            ∑ ζ : TJConf (Site d.toNat L), ‖gCut (eM (Z, nv)) ζ‖ ^ 2 *
              ∑ x₀ ∈ (holes ζ).filter (fun x => ⌈ℓ * R⌉₊ ≤ wallDist (q := q) s x),
                Φ (boxOtherWindowHoleConfig (shiftedBox L q hq h2q s (siteBox hq h2q s x₀)) R ℓ hR
                  (liftSite hq h2q s x₀)
                  (Finset.univ.filter fun p => (toTorus L p.1.1, p.2) ∈ emb ζ)) =
            ∑ ζ : TJConf (Site d.toNat L),
              ‖cutVec (stdSign (Site d.toNat L)) ηc η'c φ Z ζ‖ ^ 2 *
                ∑ x₀ ∈ (holes ζ).filter (fun x => ⌈ℓ * R⌉₊ ≤ wallDist (q := q) s x),
                  Φ (boxOtherWindowHoleConfig (shiftedBox L q hq h2q s (siteBox hq h2q s x₀)) R ℓ hR
                    (liftSite hq h2q s x₀)
                    (Finset.univ.filter fun p => (toTorus L p.1.1, p.2) ∈ emb ζ)) := by
          intro Z; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ζ _ => by rw [← Finset.sum_mul, hsum_nv_norm Z ζ]
        simp_rw [hZ]
        exact sum_cutVec_norm_sq_mul _ ηc η'c φ _
      rw [htor_eq, hbox_tot, hsum_holeProb, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr hhpos)]
      rw [show 2 * (h : ℝ)⁻¹ * ∑ η : TJConf (Site d.toNat L), ‖φ η‖ ^ 2 *
          (((holes η).filter fun x => wallDist (q := q) s x < t).card : ℝ) =
        (h : ℝ)⁻¹ * (2 * ∑ η : TJConf (Site d.toNat L), ‖φ η‖ ^ 2 *
          (((holes η).filter fun x => wallDist (q := q) s x < t).card : ℝ)) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hhpos.le)
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun η _ => ?_
        -- Insert `∑_{Z ⊆ holes η} W_Z^2 = 1` on the torus term
        have h1W : ∑ Z ∈ (holes η).powerset,
            (∏ u ∈ holes η \ Z, ηc u ^ 2) * (∏ z ∈ Z, η'c z ^ 2) = 1 := by
          rw [sum_powerset_prod_sdiff_mul_prod, Finset.prod_eq_one (fun u _ => hηsq u)]
        have hdiff_eq : ‖φ η‖ ^ 2 * (∑ x₀ ∈ holes η, Φ (otherWindowHoleConfig d L R ℓ hR x₀ (emb η))) -
            ‖φ η‖ ^ 2 * (∑ Z ∈ (holes η).powerset, (∏ u ∈ holes η \ Z, ηc u ^ 2) * (∏ z ∈ Z, η'c z ^ 2) *
              ∑ x₀ ∈ (holes (fillUp Z η)).filter (fun x => ⌈ℓ * R⌉₊ ≤ wallDist (q := q) s x),
                Φ (boxOtherWindowHoleConfig (shiftedBox L q hq h2q s (siteBox hq h2q s x₀)) R ℓ hR
                  (liftSite hq h2q s x₀)
                  (Finset.univ.filter fun p => (toTorus L p.1.1, p.2) ∈ emb (fillUp Z η)))) =
            ‖φ η‖ ^ 2 * ∑ Z ∈ (holes η).powerset,
              (∏ u ∈ holes η \ Z, ηc u ^ 2) * (∏ z ∈ Z, η'c z ^ 2) *
                ((∑ x₀ ∈ holes η, Φ (otherWindowHoleConfig d L R ℓ hR x₀ (emb η))) -
                 (∑ x₀ ∈ (holes (fillUp Z η)).filter (fun x => ⌈ℓ * R⌉₊ ≤ wallDist (q := q) s x),
                  Φ (boxOtherWindowHoleConfig (shiftedBox L q hq h2q s (siteBox hq h2q s x₀)) R ℓ hR
                    (liftSite hq h2q s x₀)
                    (Finset.univ.filter fun p => (toTorus L p.1.1, p.2) ∈ emb (fillUp Z η))))) := by
          rw [← mul_sub]
          congr 1
          conv_lhs => rw [← one_mul (∑ x₀ ∈ holes η, _), ← h1W, Finset.sum_mul]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun Z _ => by ring
        rw [hdiff_eq, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm (2 : ℝ), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hZ_bound : ∀ Z ∈ (holes η).powerset,
            |(∏ u ∈ holes η \ Z, ηc u ^ 2) * (∏ z ∈ Z, η'c z ^ 2) *
              ((∑ x₀ ∈ holes η, Φ (otherWindowHoleConfig d L R ℓ hR x₀ (emb η))) -
               (∑ x₀ ∈ (holes (fillUp Z η)).filter (fun x => ⌈ℓ * R⌉₊ ≤ wallDist (q := q) s x),
                Φ (boxOtherWindowHoleConfig (shiftedBox L q hq h2q s (siteBox hq h2q s x₀)) R ℓ hR
                  (liftSite hq h2q s x₀)
                  (Finset.univ.filter fun p => (toTorus L p.1.1, p.2) ∈ emb (fillUp Z η)))))| ≤
            (∏ u ∈ holes η \ Z, ηc u ^ 2) * (∏ z ∈ Z, η'c z ^ 2) *
              (2 * (((holes η).filter fun x => wallDist (q := q) s x < t).card : ℝ)) := by
          intro Z hZpow
          have hWnn : 0 ≤ (∏ u ∈ holes η \ Z, ηc u ^ 2) * (∏ z ∈ Z, η'c z ^ 2) :=
            mul_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _)
              (Finset.prod_nonneg fun _ _ => sq_nonneg _)
          rw [abs_mul, abs_of_nonneg hWnn]
          by_cases hW0 : (∏ u ∈ holes η \ Z, ηc u ^ 2) * (∏ z ∈ Z, η'c z ^ 2) = 0
          · rw [hW0, zero_mul, zero_mul]
          · refine mul_le_mul_of_nonneg_left ?_ hWnn
            -- Since `∏_{z ∈ Z} η'c z ^ 2 ≠ 0`, every `z ∈ Z` has `wallDist s z < w`!
            have hZ_lt_w : ∀ z ∈ Z, wallDist (q := q) s z < w := by
              intro z hz
              by_contra hge; push Not at hge
              have h0 := (cutEta_eq_one_of_wallDist_ge hw hge).2
              have hp0 : ∏ z' ∈ Z, η'c z' ^ 2 = 0 :=
                Finset.prod_eq_zero hz (by dsimp [η'c]; rw [h0, zero_pow two_ne_zero])
              exact hW0 (by rw [hp0, mul_zero])
            -- Split both sums at `wallDist s x₀ ≥ t` vs `< t`: the `≥ t` parts CANCEL IDENTICALLY!
            have hmatch : ∀ x₀ ∈ (holes η).filter (fun x => t ≤ wallDist (q := q) s x),
                x₀ ∈ (holes (fillUp Z η)).filter (fun x => ⌈ℓ * R⌉₊ ≤ wallDist (q := q) s x) ∧
                boxOtherWindowHoleConfig (shiftedBox L q hq h2q s (siteBox hq h2q s x₀)) R ℓ hR
                  (liftSite hq h2q s x₀)
                  (Finset.univ.filter fun p => (toTorus L p.1.1, p.2) ∈ emb (fillUp Z η)) =
                otherWindowHoleConfig d L R ℓ hR x₀ (emb η) := by
              intro x₀ hx₀
              rw [Finset.mem_filter] at hx₀
              have hx₀_notZ : x₀ ∉ Z := fun h => by have := hZ_lt_w x₀ h; omega
              have hmem_fill : x₀ ∈ (holes (fillUp Z η)).filter (fun x => ⌈ℓ * R⌉₊ ≤ wallDist (q := q) s x) := by
                rw [Finset.mem_filter, holes_fillUp, Finset.mem_sdiff]
                exact ⟨⟨hx₀.1, hx₀_notZ⟩, by omega⟩
              refine ⟨hmem_fill, ?_⟩
              have hD_wt : w + ⌈ℓ * R⌉₊ ≤ wallDist (q := q) s x₀ := le_trans hwtℓ hx₀.2
              have hhtq : w + ⌈ℓ * R⌉₊ ≤ q := le_trans hwtℓ htq
              let b₀ := siteBox hq h2q s x₀
              let Q₀ := shiftedBox L q hq h2q s b₀
              let e₀ : ↥Q₀.sites ↪ Site d.toNat L :=
                ⟨fun u => toTorus L u.1, fun u₁ u₂ h =>
                  Subtype.ext (box_toTorus_injOn Q₀ (fun j => intervalSide_lt_L hq h2q (b₀ j).2) u₁.2 u₂.2 h)⟩
              let S_in : Conf ↥Q₀.sites := Finset.univ.filter fun p => (e₀ p.1, p.2) ∈ emb (fillUp Z η)
              let S_out : Finset ({v : Site d.toNat L // ∀ u : ↥Q₀.sites, toTorus L u.1 ≠ v} × Fin 2) :=
                Finset.univ.filter fun p => (p.1.1, p.2) ∈ emb (fillUp Z η)
              have hjoin_fill : joinCfg e₀ S_in S_out = emb (fillUp Z η) := by
                ext ⟨v, ρ⟩
                simp only [joinCfg, S_in, S_out, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
                  Finset.mem_univ, true_and, Prod.mk.injEq, Prod.exists]
                by_cases h : ∃ u : ↥Q₀.sites, e₀ u = v
                · rcases h with ⟨u, rfl⟩
                  constructor
                  · rintro (⟨u', ρ', hm, heq, rfl⟩ | ⟨w', _, _, heq, _⟩)
                    · rw [e₀.injective heq] at hm; exact hm
                    · exact absurd heq.symm (w'.2 u)
                  · intro hm; exact Or.inl ⟨u, ρ, hm, rfl, rfl⟩
                · have hv : ∀ u : ↥Q₀.sites, toTorus L u.1 ≠ v := fun u hu => h ⟨u, hu⟩
                  constructor
                  · rintro (⟨u', _, _, heq, _⟩ | ⟨w', ρ', hm, rfl, rfl⟩)
                    · exact absurd heq (hv u')
                    · exact hm
                  · intro hm; exact Or.inr ⟨⟨v, hv⟩, ρ, hm, rfl, rfl⟩
              have heq1 := boxOtherWindowHoleConfig_eq_other hR hℓ hw hq hhtq h2q s x₀ hD_wt S_in S_out
              dsimp only at heq1
              rw [hjoin_fill] at heq1
              -- Now show `otherWindowHoleConfig ... (emb (fillUp Z η)) = otherWindowHoleConfig ... (emb η)`
              -- because every `y ∈ typicalWindowBox d L R ℓ x₀` has `wallDist s y ≥ w`, so `y ∉ Z`!
              have hwin_w := (window_bijection_of_wallDist hR hℓ hw hhtq h2q s x₀ hD_wt).2.1
              have hH_same : ((typicalWindowBox d L R ℓ x₀).filter fun y =>
                  y ≠ x₀ ∧ (y, (0 : Fin 2)) ∉ emb (fillUp Z η) ∧ (y, (1 : Fin 2)) ∉ emb (fillUp Z η)) =
                ((typicalWindowBox d L R ℓ x₀).filter fun y =>
                  y ≠ x₀ ∧ (y, (0 : Fin 2)) ∉ emb η ∧ (y, (1 : Fin 2)) ∉ emb η) := by
                ext y
                simp only [Finset.mem_filter]
                refine and_congr_right fun hy => and_congr_right fun _ => ?_
                have hy_notZ : y ∉ Z := fun h => by have := hZ_lt_w y h; have := hwin_w y hy; omega
                simp [mem_emb, fillUp, hy_notZ]
              have heq1' : boxOtherWindowHoleConfig (shiftedBox L q hq h2q s (siteBox hq h2q s x₀)) R ℓ hR
                  (liftSite hq h2q s x₀)
                  (Finset.univ.filter fun p => (toTorus L p.1.1, p.2) ∈ emb (fillUp Z η)) =
                otherWindowHoleConfig d L R ℓ hR x₀ (emb (fillUp Z η)) := heq1
              have hother_eq : otherWindowHoleConfig d L R ℓ hR x₀ (emb (fillUp Z η)) =
                  otherWindowHoleConfig d L R ℓ hR x₀ (emb η) := by
                unfold otherWindowHoleConfig
                refine pointConfig_eq_of_bij (congrArg Finset.card hH_same) _ _
                  (Equiv.cast (congrArg (fun S : Finset (Site d.toNat L) => Fin S.card) hH_same)) fun i => ?_
                apply Subtype.ext; funext j
                have hval : ∀ (A B : Finset (Site d.toNat L)) (hAB : A = B) (idx : Fin A.card),
                    (B.equivFin.symm (Equiv.cast (congrArg (fun S : Finset (Site d.toNat L) => Fin S.card) hAB) idx)).1 =
                      (A.equivFin.symm idx).1 := by
                  rintro A _ rfl idx; rfl
                dsimp only
                rw [hval _ _ hH_same i]
              exact heq1'.trans hother_eq
            -- Split torus sum and box sum into `wallDist ≥ t` and `wallDist < t`
            have htor_split : (∑ x₀ ∈ holes η, Φ (otherWindowHoleConfig d L R ℓ hR x₀ (emb η))) =
                (∑ x₀ ∈ (holes η).filter (fun x => t ≤ wallDist (q := q) s x),
                  Φ (otherWindowHoleConfig d L R ℓ hR x₀ (emb η))) +
                (∑ x₀ ∈ (holes η).filter (fun x => wallDist (q := q) s x < t),
                  Φ (otherWindowHoleConfig d L R ℓ hR x₀ (emb η))) := by
              rw [← Finset.sum_filter_add_sum_filter_not (holes η) (fun x => t ≤ wallDist (q := q) s x)]
              congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl
              ext x; simp only [Finset.mem_filter, not_le]
            set S_box := (holes (fillUp Z η)).filter (fun x => ⌈ℓ * R⌉₊ ≤ wallDist (q := q) s x)
            have hbox_split : (∑ x₀ ∈ S_box,
                Φ (boxOtherWindowHoleConfig (shiftedBox L q hq h2q s (siteBox hq h2q s x₀)) R ℓ hR
                  (liftSite hq h2q s x₀)
                  (Finset.univ.filter fun p => (toTorus L p.1.1, p.2) ∈ emb (fillUp Z η)))) =
                (∑ x₀ ∈ S_box.filter (fun x => t ≤ wallDist (q := q) s x),
                  Φ (boxOtherWindowHoleConfig (shiftedBox L q hq h2q s (siteBox hq h2q s x₀)) R ℓ hR
                    (liftSite hq h2q s x₀)
                    (Finset.univ.filter fun p => (toTorus L p.1.1, p.2) ∈ emb (fillUp Z η)))) +
                (∑ x₀ ∈ S_box.filter (fun x => wallDist (q := q) s x < t),
                  Φ (boxOtherWindowHoleConfig (shiftedBox L q hq h2q s (siteBox hq h2q s x₀)) R ℓ hR
                    (liftSite hq h2q s x₀)
                    (Finset.univ.filter fun p => (toTorus L p.1.1, p.2) ∈ emb (fillUp Z η)))) := by
              rw [← Finset.sum_filter_add_sum_filter_not S_box (fun x => t ≤ wallDist (q := q) s x)]
              congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl
              ext x; simp only [Finset.mem_filter, not_le]
            have hge_set : S_box.filter (fun x => t ≤ wallDist (q := q) s x) =
                (holes η).filter (fun x => t ≤ wallDist (q := q) s x) := by
              ext x
              simp only [S_box, Finset.mem_filter, holes_fillUp, Finset.mem_sdiff]
              constructor
              · rintro ⟨⟨⟨hx, _⟩, _⟩, ht⟩; exact ⟨hx, ht⟩
              · rintro ⟨hx, ht⟩
                exact ⟨⟨⟨hx, fun h => by have := hZ_lt_w x h; omega⟩, by omega⟩, ht⟩
            have hge_cancel :
                (∑ x₀ ∈ S_box.filter (fun x => t ≤ wallDist (q := q) s x),
                  Φ (boxOtherWindowHoleConfig (shiftedBox L q hq h2q s (siteBox hq h2q s x₀)) R ℓ hR
                    (liftSite hq h2q s x₀)
                    (Finset.univ.filter fun p => (toTorus L p.1.1, p.2) ∈ emb (fillUp Z η)))) =
                ∑ x₀ ∈ (holes η).filter (fun x => t ≤ wallDist (q := q) s x),
                  Φ (otherWindowHoleConfig d L R ℓ hR x₀ (emb η)) := by
              rw [hge_set]
              exact Finset.sum_congr rfl fun x₀ hx₀ => congrArg Φ (hmatch x₀ hx₀).2
            rw [htor_split, hbox_split, hge_cancel]
            have hsub_eq : (∑ x₀ ∈ (holes η).filter (fun x => t ≤ wallDist (q := q) s x),
                Φ (otherWindowHoleConfig d L R ℓ hR x₀ (emb η))) +
              (∑ x₀ ∈ (holes η).filter (fun x => wallDist (q := q) s x < t),
                Φ (otherWindowHoleConfig d L R ℓ hR x₀ (emb η))) -
              ((∑ x₀ ∈ (holes η).filter (fun x => t ≤ wallDist (q := q) s x),
                Φ (otherWindowHoleConfig d L R ℓ hR x₀ (emb η))) +
              (∑ x₀ ∈ S_box.filter (fun x => wallDist (q := q) s x < t),
                Φ (boxOtherWindowHoleConfig (shiftedBox L q hq h2q s (siteBox hq h2q s x₀)) R ℓ hR
                  (liftSite hq h2q s x₀)
                  (Finset.univ.filter fun p => (toTorus L p.1.1, p.2) ∈ emb (fillUp Z η))))) =
              (∑ x₀ ∈ (holes η).filter (fun x => wallDist (q := q) s x < t),
                Φ (otherWindowHoleConfig d L R ℓ hR x₀ (emb η))) -
              (∑ x₀ ∈ S_box.filter (fun x => wallDist (q := q) s x < t),
                Φ (boxOtherWindowHoleConfig (shiftedBox L q hq h2q s (siteBox hq h2q s x₀)) R ℓ hR
                  (liftSite hq h2q s x₀)
                  (Finset.univ.filter fun p => (toTorus L p.1.1, p.2) ∈ emb (fillUp Z η)))) := by ring
            rw [hsub_eq]
            have hb1 : |∑ x₀ ∈ (holes η).filter (fun x => wallDist (q := q) s x < t),
                Φ (otherWindowHoleConfig d L R ℓ hR x₀ (emb η))| ≤
                ((holes η).filter (fun x => wallDist (q := q) s x < t)).card := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              calc ∑ x₀ ∈ (holes η).filter (fun x => wallDist (q := q) s x < t),
                    |Φ (otherWindowHoleConfig d L R ℓ hR x₀ (emb η))|
                  ≤ ∑ _x₀ ∈ (holes η).filter (fun x => wallDist (q := q) s x < t), (1 : ℝ) :=
                    Finset.sum_le_sum fun _ _ => hΦ1 _
                _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            have hSbox_sub : S_box.filter (fun x => wallDist (q := q) s x < t) ⊆
                (holes η).filter (fun x => wallDist (q := q) s x < t) := by
              intro x hx
              simp only [S_box, Finset.mem_filter, holes_fillUp, Finset.mem_sdiff] at hx ⊢
              exact ⟨hx.1.1.1, hx.2⟩
            have hb2 : |∑ x₀ ∈ S_box.filter (fun x => wallDist (q := q) s x < t),
                Φ (boxOtherWindowHoleConfig (shiftedBox L q hq h2q s (siteBox hq h2q s x₀)) R ℓ hR
                  (liftSite hq h2q s x₀)
                  (Finset.univ.filter fun p => (toTorus L p.1.1, p.2) ∈ emb (fillUp Z η)))| ≤
                ((holes η).filter (fun x => wallDist (q := q) s x < t)).card := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              calc ∑ x₀ ∈ S_box.filter (fun x => wallDist (q := q) s x < t),
                    |Φ _|
                  ≤ ∑ _x₀ ∈ S_box.filter (fun x => wallDist (q := q) s x < t), (1 : ℝ) :=
                    Finset.sum_le_sum fun _ _ => hΦ1 _
                _ = ((S_box.filter (fun x => wallDist (q := q) s x < t)).card : ℝ) := by
                    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                _ ≤ ((holes η).filter (fun x => wallDist (q := q) s x < t)).card :=
                    Nat.cast_le.mpr (Finset.card_le_card hSbox_sub)
            have htri := abs_sub
              (∑ x₀ ∈ (holes η).filter (fun x => wallDist (q := q) s x < t),
                Φ (otherWindowHoleConfig d L R ℓ hR x₀ (emb η)))
              (∑ x₀ ∈ S_box.filter (fun x => wallDist (q := q) s x < t),
                Φ (boxOtherWindowHoleConfig (shiftedBox L q hq h2q s (siteBox hq h2q s x₀)) R ℓ hR
                  (liftSite hq h2q s x₀)
                  (Finset.univ.filter fun p => (toTorus L p.1.1, p.2) ∈ emb (fillUp Z η))))
            linarith
        refine (Finset.sum_le_sum hZ_bound).trans ?_
        rw [← Finset.sum_mul, h1W, one_mul]; ring_nf; exact le_rfl)
    -- Sub-conjunct 9c: `boxTypicalSpinAvg` bound (via `boxSpinComp_cutVec_apply_emb` + `sliceVec_boxSpinSq`)
    have h9c : |typicalHoleSpinNorm d L R ℓ h ρ -
          (h : ℝ)⁻¹ * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
            (n_box α b : ℝ) * boxTypicalSpinAvg (Q b) R ℓ (n_box α b) (σ_box α b)| ≤
        6 * (h : ℝ)⁻¹ * ∑ X : Finset (Site d.toNat L), holeSetProb ρ X *
          ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ) := by
      -- Pull `h⁻¹` out and decompose both sides into `wallDist s x₀ ≥ t` and `wallDist s x₀ < t`
      have htor_spin : typicalHoleSpinNorm d L R ℓ h ρ =
          (h : ℝ)⁻¹ * (∑ x₀ : Site d.toNat L,
            ∑ X : Finset (Site d.toNat L),
              if x₀ ∈ X then
                holeSetProb ρ X * condBoxSpinSq ρ X (typicalWindowBox d L R ℓ x₀) /
                  ((1 / 2 : ℝ) * ((typicalWindowBox d L R ℓ x₀).card : ℝ)) ^ 2
              else 0) := by
        unfold typicalHoleSpinNorm
        conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun X _ => ?_
        rw [← mul_assoc, mul_comm (holeSetProb ρ X), mul_assoc, Finset.mul_sum]
        congr 1
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext x; simp) fun x₀ _ => by ring
      have hbox_spin : (h : ℝ)⁻¹ * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
            (n_box α b : ℝ) * boxTypicalSpinAvg (Q b) R ℓ (n_box α b) (σ_box α b) =
          (h : ℝ)⁻¹ * (∑ x₀ : Site d.toNat L,
            if ⌈ℓ * R⌉₊ ≤ wallDist (q := q) s x₀ then
              let b := eB (siteBox hq h2q s x₀)
              let u₀ := liftSite hq h2q s x₀
              ∑ α : Fin M_pure, if 1 ≤ n_box α b then
                p_loc α * ∑ X_Q : Finset ↥(Q b).sites,
                  if u₀.1 ∈ (Q b).sites ∧ (⟨u₀.1, by
                    have h := u₀.2; dsimp only [Q, b]; rwa [eB.symm_apply_apply]⟩ : ↥(Q b).sites) ∈ X_Q then
                    holeSetProb (σ_box α b) X_Q *
                      condBoxSpinSq (σ_box α b) X_Q (boxWindowBox (Q b) R ℓ ⟨u₀.1, by
                        have h := u₀.2; dsimp only [Q, b]; rwa [eB.symm_apply_apply]⟩) /
                      ((1 / 2 : ℝ) * ((boxWindowBox (Q b) R ℓ ⟨u₀.1, by
                        have h := u₀.2; dsimp only [Q, b]; rwa [eB.symm_apply_apply]⟩).card : ℝ)) ^ 2
                  else 0
              else 0
            else 0) := by
        congr 1
        -- Rearrange `∑ α, p_loc α * ∑ b, n_box α b * boxTypicalSpinAvg` into `∑ x₀`
        have hstep1 : ∀ α : Fin M_pure,
            p_loc α * ∑ b with 1 ≤ n_box α b,
              (n_box α b : ℝ) * boxTypicalSpinAvg (Q b) R ℓ (n_box α b) (σ_box α b) =
            ∑ b : Fin K_box, if 1 ≤ n_box α b then
              p_loc α * ∑ u₀ : ↥(Q b).sites,
                if boxIsInteriorSite (Q b) ⌈ℓ * R⌉₊ u₀ then
                  ∑ X_Q : Finset ↥(Q b).sites, if u₀ ∈ X_Q then
                    holeSetProb (σ_box α b) X_Q *
                      condBoxSpinSq (σ_box α b) X_Q (boxWindowBox (Q b) R ℓ u₀) /
                      ((1 / 2 : ℝ) * ((boxWindowBox (Q b) R ℓ u₀).card : ℝ)) ^ 2
                  else 0
                else 0
            else 0 := by
          intro α
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hnb1 : 1 ≤ n_box α b
          · rw [ite_eq_left hnb1, ite_eq_left hnb1]
            have hnbpos : (0 : ℝ) < (n_box α b : ℝ) := Nat.cast_pos.mpr (by omega)
            congr 1
            unfold boxTypicalSpinAvg
            rw [Finset.mul_sum]
            have hX : ∀ X_Q : Finset ↥(Q b).sites,
                (n_box α b : ℝ) * (holeSetProb (σ_box α b) X_Q *
                  ((n_box α b : ℝ)⁻¹ * ∑ u₀ ∈ X_Q.filter (fun z => boxIsInteriorSite (Q b) ⌈ℓ * R⌉₊ z),
                    condBoxSpinSq (σ_box α b) X_Q (boxWindowBox (Q b) R ℓ u₀) /
                      ((1 / 2 : ℝ) * ((boxWindowBox (Q b) R ℓ u₀).card : ℝ)) ^ 2)) =
                ∑ u₀ : ↥(Q b).sites,
                  if boxIsInteriorSite (Q b) ⌈ℓ * R⌉₊ u₀ then
                    if u₀ ∈ X_Q then
                      holeSetProb (σ_box α b) X_Q *
                        condBoxSpinSq (σ_box α b) X_Q (boxWindowBox (Q b) R ℓ u₀) /
                        ((1 / 2 : ℝ) * ((boxWindowBox (Q b) R ℓ u₀).card : ℝ)) ^ 2
                    else 0
                  else 0 := by
              intro X_Q
              rw [mul_left_comm (n_box α b : ℝ), ← mul_assoc (n_box α b : ℝ),
                mul_inv_cancel₀ hnbpos.ne', one_mul, Finset.mul_sum]
              rw [← Finset.sum_filter]
              have hfilt : (Finset.univ.filter fun u₀ : ↥(Q b).sites => boxIsInteriorSite (Q b) ⌈ℓ * R⌉₊ u₀) =
                  Finset.univ.filter fun u₀ : ↥(Q b).sites => boxIsInteriorSite (Q b) ⌈ℓ * R⌉₊ u₀ := rfl
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun u₀ _ => by ring
              ext u₀; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
            simp_rw [hX]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u₀ _ => ?_
            by_cases hint : boxIsInteriorSite (Q b) ⌈ℓ * R⌉₊ u₀
            · simp [hint]
            · simp [hint]
          · rw [ite_eq_right hnb1, ite_eq_right hnb1]
        simp_rw [hstep1]
        rw [Finset.sum_comm]
        -- Partition `Site d.toNat L` by boxes `b : Fin K_box` via `eQ b`
        have hpart : ∀ F : Site d.toNat L → ℝ,
            ∑ x₀ : Site d.toNat L, F x₀ = ∑ b : Fin K_box, ∑ u₀ : ↥(Q b).sites, F (eQ b u₀) := by
          intro F
          have hunion : (Finset.univ : Finset (Site d.toNat L)) =
              Finset.univ.biUnion fun b : Fin K_box => (Q b).sites.image (toTorus L) := by
            ext x; simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]
            exact ⟨eB (siteBox hq h2q s x), (mem_boxImg_iff hq h2q s x _).mpr (by simp)⟩
          conv_lhs => rw [hunion]
          rw [Finset.sum_biUnion (fun b₁ _ b₂ _ hne =>
            shiftedBox_pairwise_disjoint hq h2q s (fun h => hne (eB.symm.injective h)))]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_image (box_toTorus_injOn (Q b) (hQ_side_lt b))]
          exact (Finset.sum_coe_sort (Q b).sites fun u => F (toTorus L u)).symm
        rw [hpart]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hswap_α : (∑ α : Fin M_pure, if 1 ≤ n_box α b then
            p_loc α * ∑ u₀ : ↥(Q b).sites,
              if boxIsInteriorSite (Q b) ⌈ℓ * R⌉₊ u₀ then
                ∑ X_Q : Finset ↥(Q b).sites, if u₀ ∈ X_Q then
                  holeSetProb (σ_box α b) X_Q *
                    condBoxSpinSq (σ_box α b) X_Q (boxWindowBox (Q b) R ℓ u₀) /
                    ((1 / 2 : ℝ) * ((boxWindowBox (Q b) R ℓ u₀).card : ℝ)) ^ 2
                else 0
              else 0
            else 0) =
            ∑ u₀ : ↥(Q b).sites,
              if boxIsInteriorSite (Q b) ⌈ℓ * R⌉₊ u₀ then
                ∑ α : Fin M_pure, if 1 ≤ n_box α b then
                  p_loc α * ∑ X_Q : Finset ↥(Q b).sites, if u₀ ∈ X_Q then
                    holeSetProb (σ_box α b) X_Q *
                      condBoxSpinSq (σ_box α b) X_Q (boxWindowBox (Q b) R ℓ u₀) /
                      ((1 / 2 : ℝ) * ((boxWindowBox (Q b) R ℓ u₀).card : ℝ)) ^ 2
                  else 0
                else 0
              else 0 := by
          have h1 : ∀ α : Fin M_pure,
              (if 1 ≤ n_box α b then
                p_loc α * ∑ u₀ : ↥(Q b).sites,
                  if boxIsInteriorSite (Q b) ⌈ℓ * R⌉₊ u₀ then
                    ∑ X_Q : Finset ↥(Q b).sites, if u₀ ∈ X_Q then
                      holeSetProb (σ_box α b) X_Q *
                        condBoxSpinSq (σ_box α b) X_Q (boxWindowBox (Q b) R ℓ u₀) /
                        ((1 / 2 : ℝ) * ((boxWindowBox (Q b) R ℓ u₀).card : ℝ)) ^ 2
                    else 0
                  else 0
              else 0) =
              ∑ u₀ : ↥(Q b).sites,
                if boxIsInteriorSite (Q b) ⌈ℓ * R⌉₊ u₀ then
                  if 1 ≤ n_box α b then
                    p_loc α * ∑ X_Q : Finset ↥(Q b).sites, if u₀ ∈ X_Q then
                      holeSetProb (σ_box α b) X_Q *
                        condBoxSpinSq (σ_box α b) X_Q (boxWindowBox (Q b) R ℓ u₀) /
                        ((1 / 2 : ℝ) * ((boxWindowBox (Q b) R ℓ u₀).card : ℝ)) ^ 2
                    else 0
                  else 0
                else 0 := by
            intro α
            by_cases hnb1 : 1 ≤ n_box α b
            · rw [ite_eq_left hnb1, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u₀ _ => by split_ifs <;> simp
            · rw [ite_eq_right hnb1]; symm; exact Finset.sum_eq_zero fun _ _ => by simp [hnb1]
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u₀ _ => by split_ifs <;> simp
        rw [hswap_α]
        refine Finset.sum_congr rfl fun u₀ _ => ?_
        have hsb : siteBox hq h2q s (eQ b u₀) = eB.symm b :=
          (mem_boxImg_iff hq h2q s (eQ b u₀) (eB.symm b)).mp (Finset.mem_image.mpr ⟨u₀.1, u₀.2, rfl⟩)
        have hbe : eB (siteBox hq h2q s (eQ b u₀)) = b := by rw [hsb, eB.apply_symm_apply]
        have hlift : (liftSite hq h2q s (eQ b u₀)).1 = u₀.1 := by
          have hmem1 : (liftSite hq h2q s (eQ b u₀)).1 ∈ (Q b).sites := by
            have h := (liftSite hq h2q s (eQ b u₀)).2
            dsimp only [Q]; convert h using 2; exact congrArg (shiftedBox L q hq h2q s) hsb.symm
          exact box_toTorus_injOn (Q b) (hQ_side_lt b) hmem1 u₀.2 (toTorus_liftSite hq h2q s (eQ b u₀))
        have hint_iff := hbox_int_iff b ⌈ℓ * R⌉₊ u₀
        by_cases hint : boxIsInteriorSite (Q b) ⌈ℓ * R⌉₊ u₀
        · rw [ite_eq_left hint, ite_eq_left (hint_iff.mp hint)]
          have htrans : ∀ (b₁ b₂ : Fin K_box) (hb : b₁ = b₂)
              (u₁ : ↥(Q b₁).sites) (u₂ : ↥(Q b₂).sites), u₁.1 = u₂.1 →
              (∑ α : Fin M_pure, if 1 ≤ n_box α b₁ then
                p_loc α * ∑ X_Q : Finset ↥(Q b₁).sites, if u₁ ∈ X_Q then
                  holeSetProb (σ_box α b₁) X_Q *
                    condBoxSpinSq (σ_box α b₁) X_Q (boxWindowBox (Q b₁) R ℓ u₁) /
                    ((1 / 2 : ℝ) * ((boxWindowBox (Q b₁) R ℓ u₁).card : ℝ)) ^ 2
                else 0 else 0) =
              (∑ α : Fin M_pure, if 1 ≤ n_box α b₂ then
                p_loc α * ∑ X_Q : Finset ↥(Q b₂).sites, if u₂.1 ∈ (Q b₂).sites ∧ u₂ ∈ X_Q then
                  holeSetProb (σ_box α b₂) X_Q *
                    condBoxSpinSq (σ_box α b₂) X_Q (boxWindowBox (Q b₂) R ℓ u₂) /
                    ((1 / 2 : ℝ) * ((boxWindowBox (Q b₂) R ℓ u₂).card : ℝ)) ^ 2
                else 0 else 0) := by
            rintro b₁ _ rfl u₁ u₂ hu12
            have : u₁ = u₂ := Subtype.ext hu12
            subst this
            simp only [u₁.2, true_and]
          exact htrans b (eB (siteBox hq h2q s (eQ b u₀))) hbe.symm u₀
            ⟨(liftSite hq h2q s (eQ b u₀)).1, by
              have h := (liftSite hq h2q s (eQ b u₀)).2; dsimp only [Q]; rwa [eB.symm_apply_apply]⟩
            hlift.symm
        · rw [ite_eq_right hint, ite_eq_right (mt hint_iff.mpr hint)]
      -- Key exact cancellation for any `x₀` with `t ≤ wallDist s x₀`!
      have hspin_match : ∀ x₀ : Site d.toNat L, t ≤ wallDist (q := q) s x₀ →
          let b := eB (siteBox hq h2q s x₀)
          let u₀ : ↥(Q b).sites := ⟨(liftSite hq h2q s x₀).1, by
            have h := (liftSite hq h2q s x₀).2; dsimp only [Q, b]; rwa [eB.symm_apply_apply]⟩
          (∑ X : Finset (Site d.toNat L), if x₀ ∈ X then
              holeSetProb ρ X * condBoxSpinSq ρ X (typicalWindowBox d L R ℓ x₀) /
                ((1 / 2 : ℝ) * ((typicalWindowBox d L R ℓ x₀).card : ℝ)) ^ 2 else 0) =
          (∑ α : Fin M_pure, if 1 ≤ n_box α b then
              p_loc α * ∑ X_Q : Finset ↥(Q b).sites, if u₀ ∈ X_Q then
                holeSetProb (σ_box α b) X_Q * condBoxSpinSq (σ_box α b) X_Q (boxWindowBox (Q b) R ℓ u₀) /
                  ((1 / 2 : ℝ) * ((boxWindowBox (Q b) R ℓ u₀).card : ℝ)) ^ 2 else 0
            else 0) := by
        intro x₀ hDt
        set b := eB (siteBox hq h2q s x₀)
        have hQ_eq : Q b = shiftedBox L q hq h2q s (siteBox hq h2q s x₀) := by
          dsimp only [Q, b]; rw [eB.symm_apply_apply]
        let u₀ : ↥(Q b).sites := ⟨(liftSite hq h2q s x₀).1, by
          have h := (liftSite hq h2q s x₀).2; rw [hQ_eq]; exact h⟩
        have hD_wt : w + ⌈ℓ * R⌉₊ ≤ wallDist (q := q) s x₀ := le_trans hwtℓ hDt
        have hhtq : w + ⌈ℓ * R⌉₊ ≤ q := le_trans hwtℓ htq
        obtain ⟨hW_eq, hW_w, _, _, _⟩ := window_bijection_of_wallDist hR hℓ hw hhtq h2q s x₀ hD_wt
        -- `W_Q := boxWindowBox (Q b) R ℓ u₀` satisfies `W_Q.image (eQ b) = typicalWindowBox d L R ℓ x₀`
        have hWQ_img : (boxWindowBox (Q b) R ℓ u₀).image (eQ b) = typicalWindowBox d L R ℓ x₀ := by
          rw [hW_eq]
          ext y
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨u, hu, rfl⟩
            refine ⟨⟨u.1, by rw [← hQ_eq]; exact u.2⟩, ?_, rfl⟩
            rw [boxWindowBox, Finset.mem_filter] at hu ⊢
            exact ⟨Finset.mem_univ _, hu.2⟩
          · rintro ⟨u, hu, rfl⟩
            refine ⟨⟨u.1, by rw [hQ_eq]; exact u.2⟩, ?_, rfl⟩
            rw [boxWindowBox, Finset.mem_filter] at hu ⊢
            exact ⟨Finset.mem_univ _, hu.2⟩
        have hW_card : (boxWindowBox (Q b) R ℓ u₀).card = (typicalWindowBox d L R ℓ x₀).card := by
          rw [← hWQ_img, Finset.card_image_of_injective _ (eQ b).injective]
        set W := typicalWindowBox d L R ℓ x₀
        set W_Q := boxWindowBox (Q b) R ℓ u₀
        set denom : ℝ := ((1 / 2 : ℝ) * (W.card : ℝ)) ^ 2
        dsimp only
        rw [hW_card]
        -- Pull `denom⁻¹` out of both sides; prove equality of numerators `∑_{x₀ ∈ X} ⟨P_X S_W^2 P_X⟩`!
        have hnum_eq :
            (∑ X : Finset (Site d.toNat L), if x₀ ∈ X then
              holeSetProb ρ X * condBoxSpinSq ρ X W else 0) =
            ∑ α : Fin M_pure, if 1 ≤ n_box α b then
              p_loc α * ∑ X_Q : Finset ↥(Q b).sites, if u₀ ∈ X_Q then
                holeSetProb (σ_box α b) X_Q * condBoxSpinSq (σ_box α b) X_Q W_Q else 0
            else 0 := by
          -- Rewrite LHS as `∑ a : Fin 3, ∑_{η : x₀ ∈ holes η} ‖(boxSpinComp W a ψ) (emb η)‖^2`
          have hlhs_comp :
              (∑ X : Finset (Site d.toNat L), if x₀ ∈ X then
                holeSetProb ρ X * condBoxSpinSq ρ X W else 0) =
              ∑ a : Fin 3, ∑ η : TJConf (Site d.toNat L),
                if x₀ ∈ holes η then ‖(boxSpinComp W a ψ) (emb η)‖ ^ 2 else 0 := by
            have h1 : ∀ X : Finset (Site d.toNat L),
                holeSetProb ρ X * condBoxSpinSq ρ X W =
                  ∑ a : Fin 3, ∑ S : Conf (Site d.toNat L),
                    if emptySites S = X then ‖(boxSpinComp W a ψ) S‖ ^ 2 else 0 := fun X => by
              rw [holeSetProb_mul_condBoxSpinSq_eq ρ (CellMeas.pureOp_isPositive ψ) X W]
              exact stateExpect_holeSetProj_boxSpinSq_pure X W ψ
            simp_rw [h1]
            have hswap : (∑ X : Finset (Site d.toNat L), if x₀ ∈ X then
                ∑ a : Fin 3, ∑ S : Conf (Site d.toNat L),
                  if emptySites S = X then ‖(boxSpinComp W a ψ) S‖ ^ 2 else 0 else 0) =
                ∑ a : Fin 3, ∑ S : Conf (Site d.toNat L),
                  if x₀ ∈ emptySites S then ‖(boxSpinComp W a ψ) S‖ ^ 2 else 0 := by
              have hpull : ∀ X : Finset (Site d.toNat L),
                  (if x₀ ∈ X then ∑ a : Fin 3, ∑ S : Conf (Site d.toNat L),
                    if emptySites S = X then ‖(boxSpinComp W a ψ) S‖ ^ 2 else 0 else 0) =
                  ∑ a : Fin 3, ∑ S : Conf (Site d.toNat L),
                    if emptySites S = X ∧ x₀ ∈ X then ‖(boxSpinComp W a ψ) S‖ ^ 2 else 0 := by
                intro X
                by_cases hx : x₀ ∈ X <;> simp [hx]
              simp_rw [hpull]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [Finset.sum_eq_single (emptySites S)]
              · simp
              · intro X _ hX; simp [Ne.symm hX]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hswap]
            refine Finset.sum_congr rfl fun a _ => ?_
            have hproj_a : boxSpinComp W a ψ ∈ projectedSpace (Site d.toNat L) :=
              boxSpinComp_mem_projected W a hψ_proj
            have hfilt : (∑ S : Conf (Site d.toNat L),
                if x₀ ∈ emptySites S then ‖(boxSpinComp W a ψ) S‖ ^ 2 else 0) =
                ∑ S ∈ Finset.univ.filter (fun S : Conf (Site d.toNat L) => NoDouble S),
                  if x₀ ∈ emptySites S then ‖(boxSpinComp W a ψ) S‖ ^ 2 else 0 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun S _ => ?_
              by_cases hnd : NoDouble S
              · rw [ite_eq_left hnd]
              · rw [ite_eq_right hnd, hproj_a S hnd, norm_zero, zero_pow two_ne_zero, ite_self]
            rw [hfilt]; symm
            refine Finset.sum_bij (fun η _ => emb η) ?_ ?_ ?_ ?_
            · intro η _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, noDouble_emb η⟩
            · intro η₁ _ η₂ _ heq; exact emb_injective heq
            · intro S hS
              rw [Finset.mem_filter] at hS; obtain ⟨η, rfl⟩ := exists_emb_of_noDouble hS.2
              exact ⟨η, Finset.mem_univ _, rfl⟩
            · intro η _; rw [emb_emptySites]
          -- Rewrite RHS similarly via `sliceVec_boxSpinSq` + `boxSpinComp_cutVec_apply_emb`!
          have hrhs_comp :
              (∑ α : Fin M_pure, if 1 ≤ n_box α b then
                p_loc α * ∑ X_Q : Finset ↥(Q b).sites, if u₀ ∈ X_Q then
                  holeSetProb (σ_box α b) X_Q * condBoxSpinSq (σ_box α b) X_Q W_Q else 0
              else 0) =
              ∑ a : Fin 3, ∑ α : Fin M_pure, ∑ ζ : TJConf (Site d.toNat L),
                if x₀ ∈ holes ζ then ‖(boxSpinComp W a (tjToFock g (gCut α))) (emb ζ)‖ ^ 2 else 0 := by
            -- For each `α`, `1 ≤ n_box α b`: `p_loc α * ∑_{u₀ ∈ X_Q} ⟨P_{X_Q} S_{W_Q}^2 P_{X_Q}⟩_{σ_α}`
            -- equals `∑ a, ∑_{ζ : x₀ ∈ holes ζ} ‖(boxSpinComp W a (tjToFock g (gCut α))) (emb ζ)‖^2`!
            have hα_spin : ∀ α : Fin M_pure,
                (if 1 ≤ n_box α b then
                  p_loc α * ∑ X_Q : Finset ↥(Q b).sites, if u₀ ∈ X_Q then
                    holeSetProb (σ_box α b) X_Q * condBoxSpinSq (σ_box α b) X_Q W_Q else 0
                else 0) =
                ∑ a : Fin 3, ∑ ζ : TJConf (Site d.toNat L),
                  if x₀ ∈ holes ζ then ‖(boxSpinComp W a (tjToFock g (gCut α))) (emb ζ)‖ ^ 2 else 0 := by
              intro α
              by_cases hnb1 : 1 ≤ n_box α b
              · rw [ite_eq_left hnb1]
                have hp0 : p_loc α ≠ 0 := by intro h0; simp [n_box, h0] at hnb1
                have hσ_pos := (hσ_valid α b hnb1).1
                have hσ_eq : σ_box α b =
                    ((p_loc α : ℂ)⁻¹) • ptBoxOp (eQ b) (gOrd b) (tjToFock g (gCut α)) := by
                  dsimp only [σ_box]; rw [ite_eq_right hp0]
                have hXQ : ∀ X_Q : Finset ↥(Q b).sites,
                    p_loc α * (holeSetProb (σ_box α b) X_Q * condBoxSpinSq (σ_box α b) X_Q W_Q) =
                      stateExpect (holeSetProj X_Q * boxSpinSq W_Q * holeSetProj X_Q)
                        (ptBoxOp (eQ b) (gOrd b) (tjToFock g (gCut α))) := by
                  intro X_Q
                  rw [holeSetProb_mul_condBoxSpinSq_eq _ hσ_pos X_Q W_Q, hσ_eq]
                  unfold stateExpect
                  rw [mul_smul_comm, map_smul, smul_eq_mul, ← Complex.ofReal_inv, Complex.mul_re,
                    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
                    ← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
                rw [Finset.mul_sum]
                have hsum_Q :
                    (∑ X_Q : Finset ↥(Q b).sites, p_loc α * if u₀ ∈ X_Q then
                      holeSetProb (σ_box α b) X_Q * condBoxSpinSq (σ_box α b) X_Q W_Q else 0) =
                    ∑ S_out, ∑ X_Q : Finset ↥(Q b).sites, if u₀ ∈ X_Q then
                      stateExpect (holeSetProj X_Q * boxSpinSq W_Q * holeSetProj X_Q)
                        (HubbardCoexistence.Phys.pureOp (sliceVec (eQ b) (gOrd b) (tjToFock g (gCut α)) S_out))
                    else 0 := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun X_Q _ => ?_
                  by_cases hu : u₀ ∈ X_Q
                  · rw [ite_eq_left hu, hXQ X_Q]
                    simp only [ite_eq_left hu]
                    unfold ptBoxOp
                    have h := CellMeas.stateExpect_sum_real_smul
                      (holeSetProj X_Q * boxSpinSq W_Q * holeSetProj X_Q) Finset.univ
                      (fun _ => (1 : ℝ))
                      (fun S_out => HubbardCoexistence.Phys.pureOp (sliceVec (eQ b) (gOrd b) (tjToFock g (gCut α)) S_out))
                    simpa using h
                  · simp [hu]
                rw [hsum_Q]
                -- Expand each pure slice into `∑ a, ∑_{u₀ ∈ emptySites S_in} ‖(boxSpinComp W_Q a slice) S_in‖^2`
                have hslice_exp : ∀ S_out,
                    (∑ X_Q : Finset ↥(Q b).sites, if u₀ ∈ X_Q then
                      stateExpect (holeSetProj X_Q * boxSpinSq W_Q * holeSetProj X_Q)
                        (HubbardCoexistence.Phys.pureOp (sliceVec (eQ b) (gOrd b) (tjToFock g (gCut α)) S_out))
                    else 0) =
                    ∑ a : Fin 3, ∑ S_in : Conf ↥(Q b).sites,
                      if u₀ ∈ emptySites S_in then
                        ‖(boxSpinComp W_Q a (sliceVec (eQ b) (gOrd b) (tjToFock g (gCut α)) S_out)) S_in‖ ^ 2
                      else 0 := by
                  intro S_out
                  set v := sliceVec (eQ b) (gOrd b) (tjToFock g (gCut α)) S_out
                  have hv_XQ : ∀ X_Q : Finset ↥(Q b).sites,
                      stateExpect (holeSetProj X_Q * boxSpinSq W_Q * holeSetProj X_Q)
                        (HubbardCoexistence.Phys.pureOp v) =
                      ∑ a : Fin 3, ∑ S_in : Conf ↥(Q b).sites,
                        if emptySites S_in = X_Q then ‖(boxSpinComp W_Q a v) S_in‖ ^ 2 else 0 :=
                    fun X_Q => stateExpect_holeSetProj_boxSpinSq_pure X_Q W_Q v
                  simp_rw [hv_XQ]
                  have hpull : ∀ X_Q : Finset ↥(Q b).sites,
                      (if u₀ ∈ X_Q then ∑ a : Fin 3, ∑ S_in : Conf ↥(Q b).sites,
                        if emptySites S_in = X_Q then ‖(boxSpinComp W_Q a v) S_in‖ ^ 2 else 0 else 0) =
                      ∑ a : Fin 3, ∑ S_in : Conf ↥(Q b).sites,
                        if emptySites S_in = X_Q ∧ u₀ ∈ X_Q then ‖(boxSpinComp W_Q a v) S_in‖ ^ 2 else 0 := by
                    intro X_Q; by_cases hu : u₀ ∈ X_Q <;> simp [hu]
                  simp_rw [hpull]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun S_in _ => ?_
                  rw [Finset.sum_eq_single (emptySites S_in)]
                  · simp
                  · intro X_Q _ hX; simp [Ne.symm hX]
                  · intro h; exact absurd (Finset.mem_univ _) h
                simp_rw [hslice_exp]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => ?_
                -- Pull `boxSpinComp W_Q a (sliceVec ...)` back to `sliceVec (boxSpinComp W a ...)`!
                have hcomp_slice : ∀ S_out,
                    boxSpinComp W_Q a (sliceVec (eQ b) (gOrd b) (tjToFock g (gCut α)) S_out) =
                    sliceVec (eQ b) (gOrd b) (boxSpinComp W a (tjToFock g (gCut α))) S_out := by
                  intro S_out
                  rw [← hWQ_img]
                  unfold boxSpinComp
                  rw [Finset.sum_image (fun u₁ _ u₂ _ h => (eQ b).injective h)]
                  simp only [LinearMap.sum_apply]
                  rw [sliceVec_sum]
                  refine Finset.sum_congr rfl fun u _ => ?_
                  unfold spinOp
                  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
                  rw [sliceVec_sum]
                  refine Finset.sum_congr rfl fun σ _ => ?_
                  rw [sliceVec_sum]
                  refine Finset.sum_congr rfl fun τ _ => ?_
                  rw [sliceVec_smul, sliceVec_create_annihilate (eQ b) (hgOrd_sq b) (hgOrd_hop b)]
                simp_rw [hcomp_slice]
                have heu0 : eQ b u₀ = x₀ := toTorus_liftSite hq h2q s x₀
                -- Reindex `(S_out, S_in)` → `S : Conf (Site d.toNat L)` → `ζ : TJConf`
                rw [← Finset.sum_product']
                let pullIn : Conf (Site d.toNat L) → Conf ↥(Q b).sites :=
                  fun S => Finset.univ.filter fun p => (eQ b p.1, p.2) ∈ S
                let pullOut : Conf (Site d.toNat L) → Finset ({w : Site d.toNat L // ∀ u : ↥(Q b).sites, eQ b u ≠ w} × Fin 2) :=
                  fun S => Finset.univ.filter fun p => (p.1.1, p.2) ∈ S
                have hleft : ∀ S_in S_out, pullIn (joinCfg (eQ b) S_in S_out) = S_in := fun S_in S_out => by
                  ext ⟨u, σ⟩; simp [pullIn, mem_joinCfg_in]
                have hright : ∀ S_in S_out, pullOut (joinCfg (eQ b) S_in S_out) = S_out := fun S_in S_out => by
                  ext ⟨w, ρ⟩
                  simp only [pullOut, Finset.mem_filter, Finset.mem_univ, true_and, joinCfg, Finset.mem_union,
                    Finset.mem_image, Prod.mk.injEq, Prod.exists]
                  constructor
                  · rintro (⟨u, _, _, heq, _⟩ | ⟨w', _, hmem, heq, rfl⟩)
                    · exact absurd heq (w.2 u)
                    · have : w' = w := Subtype.ext heq; subst this; exact hmem
                  · intro hmem; exact Or.inr ⟨w, ρ, hmem, rfl, rfl⟩
                have hjoin : ∀ S, joinCfg (eQ b) (pullIn S) (pullOut S) = S := fun S => by
                  ext ⟨w, ρ⟩
                  simp only [joinCfg, pullIn, pullOut, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
                    Finset.mem_univ, true_and, Prod.mk.injEq, Prod.exists]
                  by_cases h : ∃ u : ↥(Q b).sites, eQ b u = w
                  · rcases h with ⟨u, rfl⟩
                    constructor
                    · rintro (⟨u', ρ', hm, heq, rfl⟩ | ⟨w', _, _, heq, _⟩)
                      · rw [(eQ b).injective heq] at hm; exact hm
                      · exact absurd heq.symm (w'.2 u)
                    · intro hm; exact Or.inl ⟨u, ρ, hm, rfl, rfl⟩
                  · have hw : ∀ u : ↥(Q b).sites, eQ b u ≠ w := fun u hu => h ⟨u, hu⟩
                    constructor
                    · rintro (⟨u', _, _, heq, _⟩ | ⟨w', ρ', hm, rfl, rfl⟩)
                      · exact absurd heq (hw u')
                      · exact hm
                    · intro hm; exact Or.inr ⟨⟨w, hw⟩, ρ, hm, rfl, rfl⟩
                have hS_sum :
                    (∑ p ∈ (Finset.univ : Finset _) ×ˢ (Finset.univ : Finset (Conf ↥(Q b).sites)),
                      if u₀ ∈ emptySites p.2 then
                        ‖(sliceVec (eQ b) (gOrd b) (boxSpinComp W a (tjToFock g (gCut α))) p.1) p.2‖ ^ 2
                      else 0) =
                    ∑ S : Conf (Site d.toNat L),
                      if x₀ ∈ emptySites S then
                        ‖(boxSpinComp W a (tjToFock g (gCut α))) S‖ ^ 2
                      else 0 := by
                  refine Finset.sum_bij (fun p _ => joinCfg (eQ b) p.2 p.1) ?_ ?_ ?_ ?_
                  · intro _ _; exact Finset.mem_univ _
                  · intro p₁ _ p₂ _ heq
                    have h1 := congrArg pullOut heq; have h2 := congrArg pullIn heq
                    rw [hright, hright] at h1; rw [hleft, hleft] at h2
                    exact Prod.ext h1 h2
                  · intro S _; exact ⟨(pullOut S, pullIn S), Finset.mem_univ _, hjoin S⟩
                  · intro p _
                    have hu_iff : u₀ ∈ emptySites p.2 ↔ x₀ ∈ emptySites (joinCfg (eQ b) p.2 p.1) := by
                      rw [← heu0]; simp [emptySites, mem_joinCfg_in]
                    by_cases hu : u₀ ∈ emptySites p.2
                    · rw [ite_eq_left hu, ite_eq_left (hu_iff.mp hu)]
                      dsimp only [sliceVec]
                      rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
                        sq (gOrd b _), hgOrd_sq b _, one_mul]
                    · rw [ite_eq_right hu, ite_eq_right (mt hu_iff.mpr hu)]
                rw [hS_sum]
                have hproj_a : boxSpinComp W a (tjToFock g (gCut α)) ∈ projectedSpace (Site d.toNat L) :=
                  boxSpinComp_mem_projected W a (tjToFock_mem_projected g (gCut α))
                have hfilt : (∑ S : Conf (Site d.toNat L),
                    if x₀ ∈ emptySites S then ‖(boxSpinComp W a (tjToFock g (gCut α))) S‖ ^ 2 else 0) =
                    ∑ S ∈ Finset.univ.filter (fun S : Conf (Site d.toNat L) => NoDouble S),
                      if x₀ ∈ emptySites S then ‖(boxSpinComp W a (tjToFock g (gCut α))) S‖ ^ 2 else 0 := by
                  rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl fun S _ => ?_
                  by_cases hnd : NoDouble S
                  · rw [ite_eq_left hnd]
                  · rw [ite_eq_right hnd, hproj_a S hnd, norm_zero, zero_pow two_ne_zero, ite_self]
                rw [hfilt]; symm
                refine Finset.sum_bij (fun ζ _ => emb ζ) ?_ ?_ ?_ ?_
                · intro ζ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, noDouble_emb ζ⟩
                · intro ζ₁ _ ζ₂ _ heq; exact emb_injective heq
                · intro S hS
                  rw [Finset.mem_filter] at hS; obtain ⟨ζ, rfl⟩ := exists_emb_of_noDouble hS.2
                  exact ⟨ζ, Finset.mem_univ _, rfl⟩
                · intro ζ _; rw [emb_emptySites]
              · -- `n_box α b = 0`: no `ζ` in support of `gCut α` has `x₀ ∈ holes ζ`!
                rw [ite_eq_right hnb1]
                symm
                refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun ζ _ => ?_
                by_cases hx0 : x₀ ∈ holes ζ
                · rw [ite_eq_left hx0]
                  have hval0 : (boxSpinComp W a (tjToFock g (gCut α))) (emb ζ) = 0 := by
                    rw [boxSpinComp_tjToFock_apply_emb hgF_sq hgF_hop (gCut α) W a ζ]
                    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ =>
                      Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun τ _ => ?_)
                    split_ifs with hy
                    · refine mul_eq_zero_of_right _ ?_
                      by_contra hne
                      have hs := hgCut_supp α (Function.update ζ y (some τ)) hne
                      have hp0 : p_loc α ≠ 0 := by
                        intro h0
                        have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0
                          (Function.update ζ y (some τ)) (Finset.mem_univ _)
                        exact hne (norm_eq_zero.mp (sq_eq_zero_iff.mp this))
                      have hx0_upd : x₀ ∈ holes (Function.update ζ y (some τ)) := by
                        rw [Exclusion.mem_holes]
                        have hxy : x₀ ≠ y := fun h => by
                          subst h; have := Exclusion.mem_holes.mp hx0; rw [this] at hy; simp at hy
                        rw [Function.update_of_ne hxy]
                        exact Exclusion.mem_holes.mp hx0
                      have hraw1 : 1 ≤ rawCnt (Function.update ζ y (some τ)) b :=
                        Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨hx0_upd, rfl⟩⟩
                      have hnb_ge : 1 ≤ n_box α b := by
                        simp only [n_box, ite_eq_right hp0, ← hs.2.2.2.1 b]; exact hraw1
                      exact hnb1 hnb_ge
                    · rfl
                  rw [hval0, norm_zero, zero_pow two_ne_zero]
                · rw [ite_eq_right hx0]
            simp_rw [hα_spin]
            exact Finset.sum_comm
          rw [hlhs_comp, hrhs_comp]
          refine Finset.sum_congr rfl fun a _ => ?_
          -- Sum over `α` collapses `gCut α` to `cutVec Z` (since `boxSpinComp W a` preserves `boxCnt`!)
          rw [hsum_M]
          have hZ_spin : ∀ Z : Finset (Site d.toNat L),
              (∑ nv : Fin K_box → Fin (h + 1), ∑ ζ : TJConf (Site d.toNat L),
                if x₀ ∈ holes ζ then ‖(boxSpinComp W a (tjToFock g (gCut (eM (Z, nv))))) (emb ζ)‖ ^ 2 else 0) =
              ∑ ζ : TJConf (Site d.toNat L),
                if x₀ ∈ holes ζ then
                  ‖(boxSpinComp W a (tjToFock g (cutVec (stdSign (Site d.toNat L)) ηc η'c φ Z))) (emb ζ)‖ ^ 2
                else 0 := by
            intro Z
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ζ _ => ?_
            by_cases hx0 : x₀ ∈ holes ζ
            · simp only [ite_eq_left hx0]
              have hnv_eq : ∀ nv,
                  (boxSpinComp W a (tjToFock g (gCut (eM (Z, nv))))) (emb ζ) =
                  if boxCnt ζ = nv then
                    (boxSpinComp W a (tjToFock g (cutVec (stdSign (Site d.toNat L)) ηc η'c φ Z))) (emb ζ)
                  else 0 := by
                intro nv
                rw [boxSpinComp_tjToFock_apply_emb hgF_sq hgF_hop _ W a ζ,
                  boxSpinComp_tjToFock_apply_emb hgF_sq hgF_hop _ W a ζ]
                by_cases hcn : boxCnt ζ = nv
                · rw [ite_eq_left hcn]
                  congr 1; refine Finset.sum_congr rfl fun y _ =>
                    Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
                  by_cases hy : ζ y = some σ
                  · rw [ite_eq_left hy, ite_eq_left hy]
                    have hholes_upd : holes (Function.update ζ y (some τ)) = holes ζ := by
                      ext v; simp only [Exclusion.mem_holes]
                      by_cases hv : v = y
                      · subst hv; simp [hy]
                      · simp [Function.update_of_ne hv]
                    have hcnt_upd : boxCnt (Function.update ζ y (some τ)) = nv := by
                      rw [← hcn]; funext b'; apply Fin.ext; simp [boxCnt, rawCnt, hholes_upd]
                    simp [gCut, hcnt_upd]
                  · rw [ite_eq_right hy, ite_eq_right hy]
                · rw [ite_eq_right hcn]
                  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ =>
                    Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun τ _ => ?_)
                  by_cases hy : ζ y = some σ
                  · rw [ite_eq_left hy]
                    have hholes_upd : holes (Function.update ζ y (some τ)) = holes ζ := by
                      ext v; simp only [Exclusion.mem_holes]
                      by_cases hv : v = y
                      · subst hv; simp [hy]
                      · simp [Function.update_of_ne hv]
                    have hcnt_upd : boxCnt (Function.update ζ y (some τ)) ≠ nv := by
                      intro heq; apply hcn; rw [← heq]; funext b'; apply Fin.ext
                      simp [boxCnt, rawCnt, hholes_upd]
                    simp [gCut, hcnt_upd]
                  · rw [ite_eq_right hy]
              simp_rw [hnv_eq]
              rw [Finset.sum_eq_single (boxCnt ζ)]
              · simp
              · intro nv _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp [hx0]
          simp_rw [hZ_spin]
          -- Now evaluate `∑ Z, ∑_{x₀ ∈ holes ζ} ‖(boxSpinComp W a (cutVec Z)) (emb ζ)‖^2` using `boxSpinComp_cutVec_apply_emb`!
          have hZ_eval : ∀ Z : Finset (Site d.toNat L),
              (∑ ζ : TJConf (Site d.toNat L),
                if x₀ ∈ holes ζ then
                  ‖(boxSpinComp W a (tjToFock g (cutVec (stdSign (Site d.toNat L)) ηc η'c φ Z))) (emb ζ)‖ ^ 2
                else 0) =
              ∑ η : TJConf (Site d.toNat L),
                if Z ⊆ holes η ∧ x₀ ∈ holes η ∧ Disjoint W Z then
                  ((∏ u ∈ holes η \ Z, ηc u ^ 2) * (∏ z ∈ Z, η'c z ^ 2)) *
                    ‖(boxSpinComp W a ψ) (emb η)‖ ^ 2
                else 0 := by
            intro Z
            by_cases hWZ : Disjoint W Z
            · have hfilt : (∑ ζ : TJConf (Site d.toNat L),
                  if x₀ ∈ holes ζ then
                    ‖(boxSpinComp W a (tjToFock g (cutVec (stdSign (Site d.toNat L)) ηc η'c φ Z))) (emb ζ)‖ ^ 2
                  else 0) =
                  ∑ ζ ∈ Finset.univ.filter (fun ζ => (∀ z ∈ Z, ζ z = some 0) ∧ x₀ ∈ holes ζ),
                    ‖(boxSpinComp W a (tjToFock g (cutVec (stdSign (Site d.toNat L)) ηc η'c φ Z))) (emb ζ)‖ ^ 2 := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun ζ _ => ?_
                by_cases hZζ : ∀ z ∈ Z, ζ z = some 0
                · by_cases hx0 : x₀ ∈ holes ζ
                  · rw [ite_eq_left hx0, ite_eq_left ⟨hZζ, hx0⟩]
                  · rw [ite_eq_right hx0, ite_eq_right (fun h => hx0 h.2)]
                · by_cases hx0 : x₀ ∈ holes ζ
                  · rw [ite_eq_left hx0, ite_eq_right (by simp [hZζ])]
                    have hval0 : (boxSpinComp W a (tjToFock g (cutVec (stdSign (Site d.toNat L)) ηc η'c φ Z))) (emb ζ) = 0 := by
                      rw [boxSpinComp_tjToFock_apply_emb hgF_sq hgF_hop _ W a ζ]
                      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y hyW =>
                        Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun τ _ => ?_)
                      split_ifs with hy
                      · have hyZ : y ∉ Z := Finset.disjoint_left.mp hWZ hyW
                        have hnot : ¬∀ z ∈ Z, Function.update ζ y (some τ) z = some 0 := by
                          intro h; apply hZζ; intro z hz
                          have := h z hz; rwa [Function.update_of_ne (fun (heq : z = y) => hyZ (heq ▸ hz))] at this
                        simp [cutVec, hnot]
                      · rfl
                    rw [hval0, norm_zero, zero_pow two_ne_zero]
                  · rw [ite_eq_right hx0, ite_eq_right (fun h => hx0 h.2)]
              rw [hfilt, ← Finset.sum_filter]
              refine Finset.sum_bij (fun ζ _ => unfill Z ζ) ?_ ?_ ?_ ?_
              · intro ζ hζ
                rw [Finset.mem_filter] at hζ ⊢
                refine ⟨Finset.mem_univ _, ?_, ?_, hWZ⟩
                · rw [holes_unfill hζ.2.1]; exact Finset.subset_union_right
                · rw [holes_unfill hζ.2.1]; exact Finset.mem_union_left _ hζ.2.2
              · intro ζ₁ hζ₁ ζ₂ hζ₂ heq
                rw [Finset.mem_filter] at hζ₁ hζ₂
                rw [← fillUp_unfill hζ₁.2.1, ← fillUp_unfill hζ₂.2.1, heq]
              · intro η hη
                rw [Finset.mem_filter] at hη
                have hx0_W : x₀ ∈ W := by
                  dsimp only [W]
                  rw [typicalWindowBox, Finset.mem_filter]
                  refine ⟨Finset.mem_univ _, fun j => ?_⟩
                  have hpos : 0 < ℓ * R / 2 := by positivity
                  have h0 : (windowCoord (x₀ j - x₀ j) : ℝ) = 0 := by
                    rw [sub_self]; unfold windowCoord
                    have hL0 : 0 < L := NeZero.pos L
                    rw [ZMod.val_zero, mul_zero, ite_eq_left hL0]; simp
                  rw [h0]; exact ⟨by linarith, hpos⟩
                have hx0_notZ : x₀ ∉ Z := Finset.disjoint_left.mp hWZ hx0_W
                refine ⟨fillUp Z η, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  fun z hz => by simp [fillUp, hz],
                  by rw [holes_fillUp]; exact Finset.mem_sdiff.mpr ⟨hη.2.2.1, hx0_notZ⟩⟩,
                  unfill_fillUp hη.2.1⟩
              · intro ζ hζ
                rw [Finset.mem_filter] at hζ
                rw [boxSpinComp_cutVec_apply_emb hgF_sq hgV_sq hgF_hop ηc η'c φ hWZ a hζ.2.1,
                  hψ_eq_tj]
                have hsub : holes (unfill Z ζ) \ Z = holes ζ := by
                  rw [holes_unfill hζ.2.1, Finset.union_sdiff_cancel_right (disjoint_holes_of_valid hζ.2.1)]
                rw [hsub, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
                have h1 : (g ζ * g (unfill Z ζ) * cutSign (stdSign (Site d.toNat L)) Z ζ *
                    (∏ u ∈ holes ζ, ηc u) * (∏ z ∈ Z, η'c z)) ^ 2 =
                    (∏ u ∈ holes ζ, ηc u ^ 2) * (∏ z ∈ Z, η'c z ^ 2) := by
                  have hsq1 := hg_vac.sq_one ζ
                  have hsq2 := hg_vac.sq_one (unfill Z ζ)
                  have hsq3 := cutSign_mul_self (stdSign (Site d.toNat L)) Z ζ
                  rw [mul_pow, mul_pow, mul_pow, mul_pow, Finset.prod_pow, Finset.prod_pow,
                    sq (g ζ), hsq1, sq (g (unfill Z ζ)), hsq2, sq (cutSign _ _ _), hsq3]
                  ring
                rw [h1]
            · -- Not disjoint: `∃ z ∈ Z ∩ W`, so `η'c z = 0`, hence `cutVec Z = 0`!
              have hcut0 : cutVec (stdSign (Site d.toNat L)) ηc η'c φ Z = 0 := by
                rw [Finset.not_disjoint_iff] at hWZ
                rcases hWZ with ⟨z, hzW, hzZ⟩
                have hzw : w ≤ wallDist (q := q) s z := hW_w z hzW
                have h0 : η'c z = 0 := (cutEta_eq_one_of_wallDist_ge hw hzw).2
                funext ζ
                unfold cutVec
                split_ifs
                · have hp0 : ∏ z' ∈ Z, η'c z' = 0 := Finset.prod_eq_zero hzZ h0
                  simp [hp0]
                · rfl
              have htf0 : tjToFock g (cutVec (stdSign (Site d.toNat L)) ηc η'c φ Z) = 0 := by
                rw [hcut0]; ext S; change (if h : NoDouble S then _ else 0) = 0; split_ifs <;> simp
              simp [htf0, hWZ]
          simp_rw [hZ_eval]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun η _ => ?_
          by_cases hx0 : x₀ ∈ holes η
          · rw [ite_eq_left hx0]
            -- Sum over `Z ⊆ holes η` with `Disjoint W Z` equals `1` (since `η'c = 0` on `W`!)
            have hsum_Z : (∑ Z : Finset (Site d.toNat L),
                if Z ⊆ holes η ∧ x₀ ∈ holes η ∧ Disjoint W Z then
                  ((∏ u ∈ holes η \ Z, ηc u ^ 2) * (∏ z ∈ Z, η'c z ^ 2)) *
                    ‖(boxSpinComp W a ψ) (emb η)‖ ^ 2
                else 0) =
                (∑ Z ∈ (holes η).powerset,
                  (∏ u ∈ holes η \ Z, ηc u ^ 2) * (∏ z ∈ Z, η'c z ^ 2)) *
                  ‖(boxSpinComp W a ψ) (emb η)‖ ^ 2 := by
              rw [Finset.sum_mul, ← Finset.sum_filter]
              have hsub_eq : (Finset.univ.filter fun Z : Finset (Site d.toNat L) =>
                  Z ⊆ holes η ∧ x₀ ∈ holes η ∧ Disjoint W Z) ⊆ (holes η).powerset := by
                intro Z hZ; exact Finset.mem_powerset.mpr (Finset.mem_filter.mp hZ).2.1
              refine Finset.sum_subset hsub_eq fun Z hZpow hnot => ?_
              have hndisj : ¬Disjoint W Z := fun hd =>
                hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mp hZpow, hx0, hd⟩)
              rw [Finset.not_disjoint_iff] at hndisj
              rcases hndisj with ⟨z, hzW, hzZ⟩
              have h0 : η'c z = 0 := (cutEta_eq_one_of_wallDist_ge hw (hW_w z hzW)).2
              have hp0 : ∏ z' ∈ Z, η'c z' ^ 2 = 0 :=
                Finset.prod_eq_zero hzZ (by rw [h0, zero_pow two_ne_zero])
              rw [hp0, mul_zero, zero_mul]
            rw [hsum_Z, sum_powerset_prod_sdiff_mul_prod,
              Finset.prod_eq_one (fun u _ => hηsq u), one_mul]
          · rw [ite_eq_right hx0]
            symm
            exact Finset.sum_eq_zero fun Z _ => ite_eq_right fun h => hx0 h.2.1
        -- Divide both sides of `hnum_eq` by `denom`!
        have hlhs_div : (∑ X : Finset (Site d.toNat L), if x₀ ∈ X then
            holeSetProb ρ X * condBoxSpinSq ρ X W / denom else 0) =
            (∑ X : Finset (Site d.toNat L), if x₀ ∈ X then
              holeSetProb ρ X * condBoxSpinSq ρ X W else 0) / denom := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun X _ => by split_ifs <;> simp
        have hrhs_div : (∑ α : Fin M_pure, if 1 ≤ n_box α b then
            p_loc α * ∑ X_Q : Finset ↥(Q b).sites, if u₀ ∈ X_Q then
              holeSetProb (σ_box α b) X_Q * condBoxSpinSq (σ_box α b) X_Q W_Q / denom else 0
            else 0) =
            (∑ α : Fin M_pure, if 1 ≤ n_box α b then
              p_loc α * ∑ X_Q : Finset ↥(Q b).sites, if u₀ ∈ X_Q then
                holeSetProb (σ_box α b) X_Q * condBoxSpinSq (σ_box α b) X_Q W_Q else 0
              else 0) / denom := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun α _ => ?_
          by_cases hnb1 : 1 ≤ n_box α b
          · rw [ite_eq_left hnb1, ite_eq_left hnb1, mul_div_assoc, Finset.sum_div]
            congr 1; exact Finset.sum_congr rfl fun X_Q _ => by split_ifs <;> simp
          · simp [hnb1]
        rw [hlhs_div, hrhs_div, hnum_eq]
      -- Now bound the difference by summing only over `wallDist s x₀ < t` (each term in `[0, 3 * prob]`)!
      rw [htor_spin, hbox_spin, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hhpos),
        mul_assoc (6 : ℝ), mul_comm (6 : ℝ), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hhpos.le)
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_le : ∀ x₀ : Site d.toNat L,
          |(∑ X : Finset (Site d.toNat L), if x₀ ∈ X then
              holeSetProb ρ X * condBoxSpinSq ρ X (typicalWindowBox d L R ℓ x₀) /
                ((1 / 2 : ℝ) * ((typicalWindowBox d L R ℓ x₀).card : ℝ)) ^ 2 else 0) -
            (if ⌈ℓ * R⌉₊ ≤ wallDist (q := q) s x₀ then
              let b := eB (siteBox hq h2q s x₀)
              let u₀ := liftSite hq h2q s x₀
              ∑ α : Fin M_pure, if 1 ≤ n_box α b then
                p_loc α * ∑ X_Q : Finset ↥(Q b).sites,
                  if u₀.1 ∈ (Q b).sites ∧ (⟨u₀.1, by
                    have h := u₀.2; dsimp only [Q, b]; rwa [eB.symm_apply_apply]⟩ : ↥(Q b).sites) ∈ X_Q then
                    holeSetProb (σ_box α b) X_Q *
                      condBoxSpinSq (σ_box α b) X_Q (boxWindowBox (Q b) R ℓ ⟨u₀.1, by
                        have h := u₀.2; dsimp only [Q, b]; rwa [eB.symm_apply_apply]⟩) /
                      ((1 / 2 : ℝ) * ((boxWindowBox (Q b) R ℓ ⟨u₀.1, by
                        have h := u₀.2; dsimp only [Q, b]; rwa [eB.symm_apply_apply]⟩).card : ℝ)) ^ 2
                  else 0
              else 0
            else 0)| ≤
          if wallDist (q := q) s x₀ < t then
            6 * ∑ X : Finset (Site d.toNat L), if x₀ ∈ X then holeSetProb ρ X else 0
          else 0 := by
        intro x₀
        by_cases hDt : t ≤ wallDist (q := q) s x₀
        · rw [ite_eq_right (not_lt.mpr hDt), ite_eq_left (le_trans (by omega : ⌈ℓ * R⌉₊ ≤ t) hDt)]
          dsimp only
          have hm := hspin_match x₀ hDt
          have hu0_mem : (liftSite hq h2q s x₀).1 ∈ (Q (eB (siteBox hq h2q s x₀))).sites := by
            have h := (liftSite hq h2q s x₀).2; dsimp only [Q]; rwa [eB.symm_apply_apply]
          simp only [hu0_mem, true_and]
          rw [hm, sub_self, abs_zero]
        · push Not at hDt
          rw [ite_eq_left hDt]
          -- Bound torus term in `[0, 3 * ∑_{x₀ ∈ X} P(X)]` and box term in `[0, 3 * ∑_{x₀ ∈ X} P(X)]`
          have hW_card1 : 1 ≤ (typicalWindowBox d L R ℓ x₀).card := by
            refine Finset.card_pos.mpr ⟨x₀, ?_⟩
            rw [typicalWindowBox, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun j => ?_⟩
            have hpos : 0 < ℓ * R / 2 := by positivity
            have h0 : (windowCoord (x₀ j - x₀ j) : ℝ) = 0 := by
              rw [sub_self]; unfold windowCoord
              have hL0 : 0 < L := NeZero.pos L
              rw [ZMod.val_zero, mul_zero, ite_eq_left hL0]; simp
            rw [h0]; exact ⟨by linarith, hpos⟩
          have htor_bd : 0 ≤ (∑ X : Finset (Site d.toNat L), if x₀ ∈ X then
                holeSetProb ρ X * condBoxSpinSq ρ X (typicalWindowBox d L R ℓ x₀) /
                  ((1 / 2 : ℝ) * ((typicalWindowBox d L R ℓ x₀).card : ℝ)) ^ 2 else 0) ∧
              (∑ X : Finset (Site d.toNat L), if x₀ ∈ X then
                holeSetProb ρ X * condBoxSpinSq ρ X (typicalWindowBox d L R ℓ x₀) /
                  ((1 / 2 : ℝ) * ((typicalWindowBox d L R ℓ x₀).card : ℝ)) ^ 2 else 0) ≤
              3 * ∑ X : Finset (Site d.toNat L), if x₀ ∈ X then holeSetProb ρ X else 0 := by
            constructor
            · refine Finset.sum_nonneg fun X _ => ?_
              split_ifs
              · have hpnn : 0 ≤ holeSetProb ρ X := Finset.sum_nonneg fun S _ => by
                  split_ifs; exacts [basisProb_nonneg (CellMeas.pureOp_isPositive ψ) S, le_rfl]
                rw [mul_div_assoc]
                exact mul_nonneg hpnn (condBoxSpinSq_div_bounds ρ (CellMeas.pureOp_isPositive ψ) X _ hW_card1).1
              · exact le_rfl
            · rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun X _ => ?_
              split_ifs
              · have hpnn : 0 ≤ holeSetProb ρ X := Finset.sum_nonneg fun S _ => by
                  split_ifs; exacts [basisProb_nonneg (CellMeas.pureOp_isPositive ψ) S, le_rfl]
                have h3 := (condBoxSpinSq_div_bounds ρ (CellMeas.pureOp_isPositive ψ) X _ hW_card1).2
                rw [mul_div_assoc]; nlinarith
              · simp
          have hbox_bd : 0 ≤ (if ⌈ℓ * R⌉₊ ≤ wallDist (q := q) s x₀ then
              let b := eB (siteBox hq h2q s x₀)
              let u₀ := liftSite hq h2q s x₀
              ∑ α : Fin M_pure, if 1 ≤ n_box α b then
                p_loc α * ∑ X_Q : Finset ↥(Q b).sites,
                  if u₀.1 ∈ (Q b).sites ∧ (⟨u₀.1, by
                    have h := u₀.2; dsimp only [Q, b]; rwa [eB.symm_apply_apply]⟩ : ↥(Q b).sites) ∈ X_Q then
                    holeSetProb (σ_box α b) X_Q *
                      condBoxSpinSq (σ_box α b) X_Q (boxWindowBox (Q b) R ℓ ⟨u₀.1, by
                        have h := u₀.2; dsimp only [Q, b]; rwa [eB.symm_apply_apply]⟩) /
                      ((1 / 2 : ℝ) * ((boxWindowBox (Q b) R ℓ ⟨u₀.1, by
                        have h := u₀.2; dsimp only [Q, b]; rwa [eB.symm_apply_apply]⟩).card : ℝ)) ^ 2
                  else 0
              else 0
            else 0) ∧
            (if ⌈ℓ * R⌉₊ ≤ wallDist (q := q) s x₀ then
              let b := eB (siteBox hq h2q s x₀)
              let u₀ := liftSite hq h2q s x₀
              ∑ α : Fin M_pure, if 1 ≤ n_box α b then
                p_loc α * ∑ X_Q : Finset ↥(Q b).sites,
                  if u₀.1 ∈ (Q b).sites ∧ (⟨u₀.1, by
                    have h := u₀.2; dsimp only [Q, b]; rwa [eB.symm_apply_apply]⟩ : ↥(Q b).sites) ∈ X_Q then
                    holeSetProb (σ_box α b) X_Q *
                      condBoxSpinSq (σ_box α b) X_Q (boxWindowBox (Q b) R ℓ ⟨u₀.1, by
                        have h := u₀.2; dsimp only [Q, b]; rwa [eB.symm_apply_apply]⟩) /
                      ((1 / 2 : ℝ) * ((boxWindowBox (Q b) R ℓ ⟨u₀.1, by
                        have h := u₀.2; dsimp only [Q, b]; rwa [eB.symm_apply_apply]⟩).card : ℝ)) ^ 2
                  else 0
              else 0
            else 0) ≤
              3 * ∑ X : Finset (Site d.toNat L), if x₀ ∈ X then holeSetProb ρ X else 0 := by
            by_cases hDℓ : ⌈ℓ * R⌉₊ ≤ wallDist (q := q) s x₀
            · rw [ite_eq_left hDℓ]
              set b := eB (siteBox hq h2q s x₀)
              let u₀ : ↥(Q b).sites := ⟨(liftSite hq h2q s x₀).1, by
                have h := (liftSite hq h2q s x₀).2; dsimp only [Q, b]; rwa [eB.symm_apply_apply]⟩
              have hWQ_card1 : 1 ≤ (boxWindowBox (Q b) R ℓ u₀).card := by
                refine Finset.card_pos.mpr ⟨u₀, ?_⟩
                rw [boxWindowBox, Finset.mem_filter]
                refine ⟨Finset.mem_univ _, fun j => ?_⟩
                have hpos : 0 < ℓ * R / 2 := by positivity
                simp only [sub_self, Int.cast_zero]; exact ⟨by linarith, hpos⟩
              have hprob_box_le :
                  (∑ α : Fin M_pure, if 1 ≤ n_box α b then
                    p_loc α * ∑ X_Q : Finset ↥(Q b).sites, if u₀ ∈ X_Q then holeSetProb (σ_box α b) X_Q else 0
                  else 0) ≤
                  ∑ X : Finset (Site d.toNat L), if x₀ ∈ X then holeSetProb ρ X else 0 := by
                have hα_p : ∀ α : Fin M_pure,
                    (if 1 ≤ n_box α b then
                      p_loc α * ∑ X_Q : Finset ↥(Q b).sites, if u₀ ∈ X_Q then holeSetProb (σ_box α b) X_Q else 0
                    else 0) =
                    ∑ ζ : TJConf (Site d.toNat L), if x₀ ∈ holes ζ then ‖gCut α ζ‖ ^ 2 else 0 := by
                  intro α
                  by_cases hnb1 : 1 ≤ n_box α b
                  · rw [ite_eq_left hnb1]
                    have h1 : (∑ X_Q : Finset ↥(Q b).sites, if u₀ ∈ X_Q then holeSetProb (σ_box α b) X_Q else 0) =
                        ∑ S_in : Conf ↥(Q b).sites, basisProb (σ_box α b) S_in *
                          (if u₀ ∈ emptySites S_in then (1 : ℝ) else 0) := by
                      have hp : ∀ X_Q : Finset ↥(Q b).sites,
                          (if u₀ ∈ X_Q then holeSetProb (σ_box α b) X_Q else 0) =
                          ∑ S_in : Conf ↥(Q b).sites,
                            if emptySites S_in = X_Q ∧ u₀ ∈ X_Q then basisProb (σ_box α b) S_in else 0 := by
                        intro X_Q
                        unfold holeSetProb
                        change (if u₀ ∈ X_Q then ∑ S_in : Conf ↥(Q b).sites,
                          if emptySites S_in = X_Q then basisProb (σ_box α b) S_in else 0 else 0) = _
                        by_cases hu : u₀ ∈ X_Q <;> simp [hu]
                      simp_rw [hp]
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun S_in _ => ?_
                      rw [Finset.sum_eq_single (emptySites S_in)]
                      · by_cases hu' : u₀ ∈ emptySites S_in
                        · simp only [hu', and_self, ite_true, mul_one]
                        · simp only [hu', and_false, ite_false, mul_zero]
                      · intro X_Q _ hX; simp [Ne.symm hX]
                      · intro h; exact absurd (Finset.mem_univ _) h
                    rw [h1, hbase_pt α b _ hnb1]
                    refine Finset.sum_congr rfl fun ζ _ => ?_
                    have hu_iff : u₀ ∈ emptySites (Finset.univ.filter fun p : ↥(Q b).sites × Fin 2 =>
                        (eQ b p.1, p.2) ∈ emb ζ) ↔ x₀ ∈ holes ζ := by
                      rw [hpull_empty b ζ u₀]
                      have : eQ b u₀ = x₀ := toTorus_liftSite hq h2q s x₀
                      rw [this]
                    by_cases hx : x₀ ∈ holes ζ
                    · rw [ite_eq_left hx, ite_eq_left (hu_iff.mpr hx), mul_one]
                    · rw [ite_eq_right hx, ite_eq_right (mt hu_iff.mp hx), mul_zero]
                  · rw [ite_eq_right hnb1]; symm
                    refine Finset.sum_eq_zero fun ζ _ => ?_
                    by_cases hx : x₀ ∈ holes ζ
                    · rw [ite_eq_left hx]
                      by_contra hne
                      have hζne : gCut α ζ ≠ 0 := fun h0 => hne (by simp [h0])
                      have hs := hgCut_supp α ζ hζne
                      have hp0 : p_loc α ≠ 0 := by
                        intro h0
                        have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0 ζ (Finset.mem_univ _)
                        exact hne this
                      have hraw1 : 1 ≤ rawCnt ζ b :=
                        Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
                      have hnb_ge : 1 ≤ n_box α b := by
                        simp only [n_box, ite_eq_right hp0, ← hs.2.2.2.1 b]; exact hraw1
                      exact hnb1 hnb_ge
                    · rw [ite_eq_right hx]
                simp_rw [hα_p]
                rw [hsum_M]
                have hZ : ∀ Z, ∑ nv : Fin K_box → Fin (h + 1),
                    ∑ ζ : TJConf (Site d.toNat L), (if x₀ ∈ holes ζ then ‖gCut (eM (Z, nv)) ζ‖ ^ 2 else 0) =
                    ∑ ζ : TJConf (Site d.toNat L),
                      ‖cutVec (stdSign (Site d.toNat L)) ηc η'c φ Z ζ‖ ^ 2 *
                        (if x₀ ∈ holes ζ then (1 : ℝ) else 0) := by
                  intro Z; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun ζ _ => ?_
                  by_cases hx : x₀ ∈ holes ζ
                  · simp only [ite_eq_left hx, mul_one, hsum_nv_norm Z ζ]
                  · simp only [ite_eq_right hx, Finset.sum_const_zero, mul_zero]
                simp_rw [hZ]
                rw [sum_cutVec_norm_sq_mul _ ηc η'c φ (fun _ ζ => if x₀ ∈ holes ζ then (1 : ℝ) else 0)]
                have htor_p : (∑ X : Finset (Site d.toNat L), if x₀ ∈ X then holeSetProb ρ X else 0) =
                    ∑ η : TJConf (Site d.toNat L), ‖φ η‖ ^ 2 * (if x₀ ∈ holes η then (1 : ℝ) else 0) := by
                  have h := hsum_holeProb (fun X => if x₀ ∈ X then (1 : ℝ) else 0)
                  rw [← h]
                  exact Finset.sum_congr rfl fun X _ => by split_ifs <;> simp
                rw [htor_p]
                refine Finset.sum_le_sum fun η _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
                calc ∑ Z ∈ (holes η).powerset,
                        (∏ u ∈ holes η \ Z, ηc u ^ 2) * (∏ z ∈ Z, η'c z ^ 2) *
                          (if x₀ ∈ holes (fillUp Z η) then (1 : ℝ) else 0)
                    ≤ ∑ Z ∈ (holes η).powerset,
                        (∏ u ∈ holes η \ Z, ηc u ^ 2) * (∏ z ∈ Z, η'c z ^ 2) *
                          (if x₀ ∈ holes η then (1 : ℝ) else 0) := by
                      refine Finset.sum_le_sum fun Z _ => mul_le_mul_of_nonneg_left ?_
                        (mul_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _) (Finset.prod_nonneg fun _ _ => sq_nonneg _))
                      rw [holes_fillUp]
                      by_cases hx : x₀ ∈ holes η \ Z
                      · rw [ite_eq_left hx, ite_eq_left (Finset.mem_sdiff.mp hx).1]
                      · rw [ite_eq_right hx]; split_ifs <;> norm_num
                  _ = if x₀ ∈ holes η then (1 : ℝ) else 0 := by
                      rw [← Finset.sum_mul, sum_powerset_prod_sdiff_mul_prod,
                        Finset.prod_eq_one (fun u _ => hηsq u), one_mul]
              constructor
              · refine Finset.sum_nonneg fun α _ => ?_
                by_cases hnb1 : 1 ≤ n_box α b
                · rw [ite_eq_left hnb1]
                  refine mul_nonneg (hp_nn α) (Finset.sum_nonneg fun X_Q _ => ?_)
                  split_ifs
                  · have hσp := (hσ_valid α b hnb1).1
                    have hpnn : 0 ≤ holeSetProb (σ_box α b) X_Q := Finset.sum_nonneg fun S _ => by
                      split_ifs; exacts [basisProb_nonneg hσp S, le_rfl]
                    rw [mul_div_assoc]
                    exact mul_nonneg hpnn (condBoxSpinSq_div_bounds (σ_box α b) hσp X_Q _ hWQ_card1).1
                  · exact le_rfl
                · rw [ite_eq_right hnb1]
              · refine le_trans ?_ (mul_le_mul_of_nonneg_left hprob_box_le (by norm_num : (0 : ℝ) ≤ 3))
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun α _ => ?_
                by_cases hnb1 : 1 ≤ n_box α b
                · rw [ite_eq_left hnb1, ite_eq_left hnb1]
                  have hσp := (hσ_valid α b hnb1).1
                  rw [mul_left_comm (3 : ℝ)]
                  refine mul_le_mul_of_nonneg_left ?_ (hp_nn α)
                  rw [Finset.mul_sum]
                  refine Finset.sum_le_sum fun X_Q _ => ?_
                  split_ifs with h1 h2 h3
                  · have hpnn : 0 ≤ holeSetProb (σ_box α b) X_Q := Finset.sum_nonneg fun S _ => by
                      split_ifs; exacts [basisProb_nonneg hσp S, le_rfl]
                    have h3' := (condBoxSpinSq_div_bounds (σ_box α b) hσp X_Q _ hWQ_card1).2
                    rw [mul_div_assoc]; nlinarith
                  · exact absurd h1.2 h2
                  · exact absurd ⟨u₀.2, h3⟩ h1
                  · rw [mul_zero]
                · rw [ite_eq_right hnb1, ite_eq_right hnb1, mul_zero]
            · rw [ite_eq_right hDℓ]
              refine ⟨le_rfl, mul_nonneg (by norm_num) (Finset.sum_nonneg fun X _ => by
                split_ifs
                · exact Finset.sum_nonneg fun S _ => by
                    split_ifs; exacts [basisProb_nonneg (CellMeas.pureOp_isPositive ψ) S, le_rfl]
                · exact le_rfl)⟩
          rw [abs_le]
          constructor <;> linarith [htor_bd.1, htor_bd.2, hbox_bd.1, hbox_bd.2]
      refine (Finset.sum_le_sum fun x₀ _ => hterm_le x₀).trans (le_of_eq ?_)
      have hpull : (∑ x₀ : Site d.toNat L,
          if wallDist (q := q) s x₀ < t then
            6 * ∑ X : Finset (Site d.toNat L), if x₀ ∈ X then holeSetProb ρ X else 0
          else 0) =
          6 * ∑ X : Finset (Site d.toNat L), holeSetProb ρ X *
            ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ) := by
        have h1 : ∀ x₀ : Site d.toNat L,
            (if wallDist (q := q) s x₀ < t then
              6 * ∑ X : Finset (Site d.toNat L), if x₀ ∈ X then holeSetProb ρ X else 0
            else 0) =
            6 * ∑ X : Finset (Site d.toNat L),
              if x₀ ∈ X ∧ wallDist (q := q) s x₀ < t then holeSetProb ρ X else 0 := by
          intro x₀; by_cases h : wallDist (q := q) s x₀ < t <;> simp [h]
        simp_rw [h1, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun X _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        congr 1; congr 1; congr 1; ext x; simp [Finset.mem_filter]
      rw [hpull]; ring
    exact ⟨h9a, h9b, h9c⟩
  exact ⟨M_pure, p_loc, n_box, σ_box, hp_nn, hp_sum, hn_sum_le, hn_box_le, hσ_valid,
    hdrop, hiso, henergy, hwin⟩

end Proposition51

end HubbardSurface.Sec5

