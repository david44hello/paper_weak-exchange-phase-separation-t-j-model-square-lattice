-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Local
public import WeakExchange.Surface
public import WeakExchange.OneBody
public import WeakExchange.RegionExchange
public import WeakExchange.SingleSpin
public import WeakExchange.LabelTrace
import Mathlib

/-!
# Section 13.2 weight profiles and geodesic spin turning

Constructs the scalar collar weights `φ₁`, `(1 - φ₁²)^{1/2}`, `g`, `j`, `g_p`, `φ`, `ψ` and the
shortest-arc spin turning field `ñ` of Section 13.2 on `(ℤ / Lℤ)^d` (`d ∈ {2, 3}`), proving all
algebraic partition bounds, support properties, patch variation estimates, and discrete gradient
bounds needed for the sea and full-cell energy estimates in Lemma 13.2.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace GluePrice

open HubbardCoexistence HubbardFerro HubbardSurface
open HubbardDoping.Spin (ip)
open HubbardTexture (sq2)
open scoped BigOperators Matrix ComplexConjugate

/-! ## Section 1: Torus maximum-norm triangle inequality and rescaled set distances -/

/-- One-dimensional periodic distance `min (x - y).val (L - (x - y).val)` on `ZMod L`. -/
def zmodDist {L : ℕ} (x y : ZMod L) : ℕ :=
  min (x - y).val (L - (x - y).val)

lemma zmodDist_self {L : ℕ} (x : ZMod L) : zmodDist x x = 0 := by
  simp [zmodDist]

lemma zmodDist_comm {L : ℕ} [NeZero L] (x y : ZMod L) :
    zmodDist x y = zmodDist y x := by
  unfold zmodDist
  by_cases h : x = y
  · subst h; simp
  · have hne : x - y ≠ 0 := sub_ne_zero.mpr h
    have hpos : 0 < (x - y).val :=
      Nat.pos_of_ne_zero fun hv => hne ((ZMod.val_eq_zero (x - y)).mp hv)
    have hlt : (x - y).val < L := ZMod.val_lt _
    have hneg : (y - x).val = L - (x - y).val := by
      have : y - x = -(x - y) := by abel
      rw [this, ZMod.neg_val]
      simp [hne]
    rw [hneg]
    have : L - (L - (x - y).val) = (x - y).val := by omega
    rw [this, min_comm]

lemma zmodDist_triangle {L : ℕ} [NeZero L] (x y z : ZMod L) :
    zmodDist x z ≤ zmodDist x y + zmodDist y z := by
  unfold zmodDist
  have ha_lt : (x - y).val < L := ZMod.val_lt _
  have hb_lt : (y - z).val < L := ZMod.val_lt _
  have hc_lt : (x - z).val < L := ZMod.val_lt _
  have hsum : x - z = (x - y) + (y - z) := by abel
  have hval : (x - z).val = ((x - y).val + (y - z).val) % L := by
    rw [hsum, ZMod.val_add]
  by_cases hlt : (x - y).val + (y - z).val < L
  · rw [Nat.mod_eq_of_lt hlt] at hval
    omega
  · have hge : L ≤ (x - y).val + (y - z).val := Nat.le_of_not_lt hlt
    have hlt2 : (x - y).val + (y - z).val - L < L := by omega
    have hmod : ((x - y).val + (y - z).val) % L = (x - y).val + (y - z).val - L := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
    rw [hmod] at hval
    omega

lemma torusMaxDist_self' {D L : ℕ} (x : Site D L) : torusMaxDist x x = 0 := by
  unfold torusMaxDist
  simp

lemma torusMaxDist_comm' {D L : ℕ} [NeZero L] (x y : Site D L) :
    torusMaxDist x y = torusMaxDist y x := by
  unfold torusMaxDist
  refine Finset.sup_congr rfl fun j _ => zmodDist_comm (x j) (y j)

lemma torusMaxDist_triangle {D L : ℕ} [NeZero L] (x y z : Site D L) :
    torusMaxDist x z ≤ torusMaxDist x y + torusMaxDist y z := by
  unfold torusMaxDist
  refine Finset.sup_le fun j hj => ?_
  have h1 : zmodDist (x j) (y j) ≤
      Finset.univ.sup fun i : Fin D => min (x i - y i).val (L - (x i - y i).val) :=
    Finset.le_sup (f := fun i : Fin D => min (x i - y i).val (L - (x i - y i).val)) hj
  have h2 : zmodDist (y j) (z j) ≤
      Finset.univ.sup fun i : Fin D => min (y i - z i).val (L - (y i - z i).val) :=
    Finset.le_sup (f := fun i : Fin D => min (y i - z i).val (L - (y i - z i).val)) hj
  exact (zmodDist_triangle (x j) (y j) (z j)).trans (Nat.add_le_add h1 h2)

lemma torusMaxDist_eq_zero_iff' {D L : ℕ} [NeZero L] (x y : Site D L) :
    torusMaxDist x y = 0 ↔ x = y := by
  constructor
  · intro h
    funext j
    have hj : min (x j - y j).val (L - (x j - y j).val) ≤ 0 := by
      rw [← h]
      exact Finset.le_sup (f := fun i : Fin D => min (x i - y i).val (L - (x i - y i).val))
        (Finset.mem_univ j)
    have hlt : (x j - y j).val < L := ZMod.val_lt _
    have hv : (x j - y j).val = 0 := by omega
    exact sub_eq_zero.mp ((ZMod.val_eq_zero (x j - y j)).mp hv)
  · rintro rfl
    exact torusMaxDist_self' x

lemma torusMaxDist_add_single_le_one {D L : ℕ} [NeZero L] (x : Site D L) (a : Fin D) :
    torusMaxDist x (x + Pi.single a 1) ≤ 1 := by
  rw [torusMaxDist_comm']
  unfold torusMaxDist
  refine Finset.sup_le fun j _ => ?_
  by_cases hja : j = a
  · subst hja
    simp only [Pi.add_apply, Pi.single_eq_same, add_sub_cancel_left]
    by_cases hL1 : L = 1
    · subst hL1; simp
    · have h1 : (1 : ZMod L).val = 1 := ZMod.val_one'' hL1
      omega
  · simp [Pi.single_eq_of_ne hja]

lemma torusMaxDist_le_one_of_adj {D L : ℕ} [NeZero L] {x y : Site D L}
    (h : (torusGraph D L).Adj x y) : torusMaxDist x y ≤ 1 := by
  rcases h with ⟨_, k, rfl | rfl⟩
  · exact torusMaxDist_add_single_le_one x k
  · rw [torusMaxDist_comm']
    exact torusMaxDist_add_single_le_one y k

/-- Lattice maximum-norm distance `dist(x, Y)` on `Sites d L` (defaulting to `L` when `Y = ∅`). -/
def distSet {d : Dim} {L : ℕ} (x : Sites d L) (Y : Region d L) : ℕ :=
  if h : Y.Nonempty then Y.inf' h (fun y => torusMaxDist x y) else L

lemma distSet_le_of_mem {d : Dim} {L : ℕ} (x : Sites d L) {Y : Region d L}
    {y : Sites d L} (hy : y ∈ Y) : distSet x Y ≤ torusMaxDist x y := by
  have hY : Y.Nonempty := ⟨y, hy⟩
  simp only [distSet, hY, ↓reduceDIte]
  exact Finset.inf'_le (f := fun z => torusMaxDist x z) hy

lemma distSet_eq_zero_of_mem {d : Dim} {L : ℕ} {x : Sites d L} {Y : Region d L}
    (hx : x ∈ Y) : distSet x Y = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact (distSet_le_of_mem x hx).trans (by simp [torusMaxDist_self'])

lemma exists_mem_distSet_eq {d : Dim} {L : ℕ} (x : Sites d L) {Y : Region d L}
    (hY : Y.Nonempty) : ∃ y ∈ Y, torusMaxDist x y = distSet x Y := by
  simp only [distSet, hY, ↓reduceDIte]
  obtain ⟨y, hy, heq⟩ := Finset.exists_mem_eq_inf' hY (fun y => torusMaxDist x y)
  exact ⟨y, hy, heq.symm⟩

lemma distSet_pos_of_notMem {d : Dim} {L : ℕ} [NeZero L] {x : Sites d L} {Y : Region d L}
    (hx : x ∉ Y) : 1 ≤ distSet x Y := by
  by_cases hY : Y.Nonempty
  · obtain ⟨y, hy, heq⟩ := exists_mem_distSet_eq x hY
    rw [← heq]
    have hne : x ≠ y := fun h => hx (h ▸ hy)
    have h0 : torusMaxDist x y ≠ 0 := fun h => hne ((torusMaxDist_eq_zero_iff' x y).mp h)
    omega
  · simp only [distSet, hY, ↓reduceDIte]
    exact Nat.pos_of_ne_zero (NeZero.ne L)

lemma abs_distSet_sub_le {d : Dim} {L : ℕ} [NeZero L] (x y : Sites d L) (Y : Region d L) :
    |((distSet x Y : ℕ) : ℝ) - (distSet y Y : ℕ)| ≤ (torusMaxDist x y : ℝ) := by
  by_cases hY : Y.Nonempty
  · obtain ⟨z₁, hz₁, he₁⟩ := exists_mem_distSet_eq x hY
    obtain ⟨z₂, hz₂, he₂⟩ := exists_mem_distSet_eq y hY
    have hxy : distSet x Y ≤ torusMaxDist x y + distSet y Y := by
      rw [← he₂]
      exact (distSet_le_of_mem x hz₂).trans (torusMaxDist_triangle x y z₂)
    have hyx : distSet y Y ≤ torusMaxDist x y + distSet x Y := by
      rw [← he₁, torusMaxDist_comm' x y]
      exact (distSet_le_of_mem y hz₁).trans (torusMaxDist_triangle y x z₁)
    have hxyR : (distSet x Y : ℝ) ≤ (torusMaxDist x y : ℝ) + (distSet y Y : ℝ) := by
      exact_mod_cast hxy
    have hyxR : (distSet y Y : ℝ) ≤ (torusMaxDist x y : ℝ) + (distSet x Y : ℝ) := by
      exact_mod_cast hyx
    rw [abs_le]
    constructor <;> linarith
  · simp [distSet, hY]

/-- Rescaled distance `u(x) = dist(x, Y) / R` of Section 12--13. -/
def rescaledDist {d : Dim} {L : ℕ} (R : ℝ) (Y : Region d L) (x : Sites d L) : ℝ :=
  (distSet x Y : ℝ) / R

lemma rescaledDist_nonneg {d : Dim} {L : ℕ} {R : ℝ} (hR : 0 < R)
    (Y : Region d L) (x : Sites d L) : 0 ≤ rescaledDist R Y x :=
  div_nonneg (Nat.cast_nonneg _) hR.le

lemma rescaledDist_eq_zero_of_mem {d : Dim} {L : ℕ} (R : ℝ) {Y : Region d L}
    {x : Sites d L} (hx : x ∈ Y) : rescaledDist R Y x = 0 := by
  simp [rescaledDist, distSet_eq_zero_of_mem hx]

lemma inv_R_le_rescaledDist_of_notMem {d : Dim} {L : ℕ} [NeZero L] {R : ℝ} (hR : 0 < R)
    {Y : Region d L} {x : Sites d L} (hx : x ∉ Y) :
    1 / R ≤ rescaledDist R Y x := by
  unfold rescaledDist
  refine div_le_div_of_nonneg_right ?_ hR.le
  exact_mod_cast distSet_pos_of_notMem hx

lemma abs_rescaledDist_sub_le {d : Dim} {L : ℕ} [NeZero L] {R : ℝ} (hR : 0 < R)
    (Y : Region d L) (x y : Sites d L) :
    |rescaledDist R Y x - rescaledDist R Y y| ≤ (torusMaxDist x y : ℝ) / R := by
  unfold rescaledDist
  rw [← sub_div, abs_div, abs_of_pos hR]
  exact div_le_div_of_nonneg_right (abs_distSet_sub_le x y Y) hR.le

/-! ## Section 2: Scalar profile functions `φ₁`, `(1 - φ₁²)^{1/2}`, `g`, `j`, `g_p`, `φ`, `ψ` -/

/-- Clamping ramp `min(1, max(0, t))` onto `[0, 1]`. -/
def ramp01 (t : ℝ) : ℝ := min 1 (max 0 t)

lemma ramp01_mem_Icc (t : ℝ) : ramp01 t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left 0 t), min_le_left 1 _⟩

lemma ramp01_of_nonpos {t : ℝ} (ht : t ≤ 0) : ramp01 t = 0 := by
  simp [ramp01, max_eq_left ht]

lemma ramp01_of_one_le {t : ℝ} (ht : 1 ≤ t) : ramp01 t = 1 := by
  unfold ramp01
  rw [max_eq_right (zero_le_one.trans ht), min_eq_left ht]

lemma abs_ramp01_sub_le (a b : ℝ) : |ramp01 a - ramp01 b| ≤ |a - b| := by
  unfold ramp01
  rw [abs_le]
  have hab := le_abs_self (a - b)
  have hba := neg_le_abs (a - b)
  cases le_total 0 a <;> cases le_total 0 b <;>
    simp only [max_eq_left, max_eq_right, *] <;>
    cases le_total 1 a <;> cases le_total 1 b <;>
    try { simp only [min_eq_left, min_eq_right, *]; constructor <;> linarith } <;>
    (repeat' (first | rw [min_eq_left (by linarith)] | rw [min_eq_right (by linarith)])) <;>
    (constructor <;> linarith)

/-- Profile `φ₁(u) = cos((π / 2) min(1, (u / w - 1)_+))` of Section 13.2. -/
def phi1 (w u : ℝ) : ℝ :=
  Real.cos ((Real.pi / 2) * ramp01 (u / w - 1))

/-- Complementary profile `(1 - φ₁(u)²)^{1/2} = sin((π / 2) min(1, (u / w - 1)_+))`. -/
def phi1Comp (w u : ℝ) : ℝ :=
  Real.sin ((Real.pi / 2) * ramp01 (u / w - 1))

lemma phi1_angle_mem_Icc (w u : ℝ) :
    (Real.pi / 2) * ramp01 (u / w - 1) ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
  have hr := ramp01_mem_Icc (u / w - 1)
  have hpi : 0 ≤ Real.pi / 2 := by positivity
  exact ⟨mul_nonneg hpi hr.1, by nlinarith [hr.2]⟩

lemma phi1_mem_Icc (w u : ℝ) : phi1 w u ∈ Set.Icc (0 : ℝ) 1 := by
  have ha := phi1_angle_mem_Icc w u
  exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, ha.1], ha.2⟩,
    Real.cos_le_one _⟩

lemma phi1Comp_mem_Icc (w u : ℝ) : phi1Comp w u ∈ Set.Icc (0 : ℝ) 1 := by
  have ha := phi1_angle_mem_Icc w u
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi ha.1 (by linarith [Real.pi_pos, ha.2]),
    Real.sin_le_one _⟩

lemma phi1_sq_add_phi1Comp_sq (w u : ℝ) :
    (phi1 w u) ^ 2 + (phi1Comp w u) ^ 2 = 1 := by
  unfold phi1 phi1Comp
  rw [add_comm]
  exact Real.sin_sq_add_cos_sq _

lemma phi1Comp_eq_sqrt (w u : ℝ) :
    phi1Comp w u = Real.sqrt (1 - (phi1 w u) ^ 2) := by
  have hsq : 1 - (phi1 w u) ^ 2 = (phi1Comp w u) ^ 2 := by
    linarith [phi1_sq_add_phi1Comp_sq w u]
  rw [hsq, Real.sqrt_sq (phi1Comp_mem_Icc w u).1]

lemma phi1_of_le {w u : ℝ} (hw : 0 < w) (hu : u ≤ w) : phi1 w u = 1 := by
  unfold phi1
  have hle : u / w - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hw]; exact hu
  rw [ramp01_of_nonpos hle, mul_zero, Real.cos_zero]

lemma phi1Comp_of_le {w u : ℝ} (hw : 0 < w) (hu : u ≤ w) : phi1Comp w u = 0 := by
  unfold phi1Comp
  have hle : u / w - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hw]; exact hu
  rw [ramp01_of_nonpos hle, mul_zero, Real.sin_zero]

lemma phi1_of_two_mul_le {w u : ℝ} (hw : 0 < w) (hu : 2 * w ≤ u) : phi1 w u = 0 := by
  unfold phi1
  have hge : 1 ≤ u / w - 1 := by
    rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hw]
    exact hu
  rw [ramp01_of_one_le hge, mul_one, Real.cos_pi_div_two]

lemma phi1Comp_of_two_mul_le {w u : ℝ} (hw : 0 < w) (hu : 2 * w ≤ u) : phi1Comp w u = 1 := by
  unfold phi1Comp
  have hge : 1 ≤ u / w - 1 := by
    rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hw]
    exact hu
  rw [ramp01_of_one_le hge, mul_one, Real.sin_pi_div_two]

lemma abs_phi1_sub_le {w : ℝ} (hw : 0 < w) (u₁ u₂ : ℝ) :
    |phi1 w u₁ - phi1 w u₂| ≤ (Real.pi / (2 * w)) * |u₁ - u₂| := by
  unfold phi1
  refine (Real.abs_cos_sub_cos_le _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]
  have hr := abs_ramp01_sub_le (u₁ / w - 1) (u₂ / w - 1)
  have hsub : (u₁ / w - 1) - (u₂ / w - 1) = (u₁ - u₂) / w := by ring
  rw [hsub, abs_div, abs_of_pos hw] at hr
  calc (Real.pi / 2) * |ramp01 (u₁ / w - 1) - ramp01 (u₂ / w - 1)|
      ≤ (Real.pi / 2) * (|u₁ - u₂| / w) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
    _ = (Real.pi / (2 * w)) * |u₁ - u₂| := by ring

lemma abs_phi1Comp_sub_le {w : ℝ} (hw : 0 < w) (u₁ u₂ : ℝ) :
    |phi1Comp w u₁ - phi1Comp w u₂| ≤ (Real.pi / (2 * w)) * |u₁ - u₂| := by
  unfold phi1Comp
  refine (Real.abs_sin_sub_sin_le _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]
  have hr := abs_ramp01_sub_le (u₁ / w - 1) (u₂ / w - 1)
  have hsub : (u₁ / w - 1) - (u₂ / w - 1) = (u₁ - u₂) / w := by ring
  rw [hsub, abs_div, abs_of_pos hw] at hr
  calc (Real.pi / 2) * |ramp01 (u₁ / w - 1) - ramp01 (u₂ / w - 1)|
      ≤ (Real.pi / 2) * (|u₁ - u₂| / w) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
    _ = (Real.pi / (2 * w)) * |u₁ - u₂| := by ring

/-- Boundary cutoff `j(u) = min(1, (2 - u)_+)` of Section 13.2. -/
def jWeight (u : ℝ) : ℝ := ramp01 (2 - u)

lemma jWeight_mem_Icc (u : ℝ) : jWeight u ∈ Set.Icc (0 : ℝ) 1 := ramp01_mem_Icc _

lemma jWeight_of_le_one {u : ℝ} (hu : u ≤ 1) : jWeight u = 1 :=
  ramp01_of_one_le (by linarith)

lemma jWeight_of_two_le {u : ℝ} (hu : 2 ≤ u) : jWeight u = 0 :=
  ramp01_of_nonpos (by linarith)

lemma abs_jWeight_sub_le (u₁ u₂ : ℝ) : |jWeight u₁ - jWeight u₂| ≤ |u₁ - u₂| := by
  unfold jWeight
  refine (abs_ramp01_sub_le (2 - u₁) (2 - u₂)).trans ?_
  have : (2 - u₁) - (2 - u₂) = -(u₁ - u₂) := by ring
  rw [this, abs_neg]

/-- Non-full cell cutoff `g(x) = min(1, (dist(x, 𝔑) - 1)_+)` in rescaled units (`1` if `𝔑 = ∅`). -/
def gWeight {d : Dim} {L : ℕ} (R : ℝ) (𝔑 : Region d L) (x : Sites d L) : ℝ :=
  if h : 𝔑.Nonempty then
    ramp01 (((𝔑.inf' h (fun y => torusMaxDist x y) : ℕ) : ℝ) / R - 1)
  else 1

lemma gWeight_mem_Icc {d : Dim} {L : ℕ} (R : ℝ) (𝔑 : Region d L) (x : Sites d L) :
    gWeight R 𝔑 x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold gWeight
  split_ifs
  · exact ramp01_mem_Icc _
  · exact ⟨zero_le_one, le_rfl⟩

lemma gWeight_eq_zero_of_near {d : Dim} {L : ℕ} {R : ℝ} (hR : 0 < R)
    {𝔑 : Region d L} {x y : Sites d L} (hy : y ∈ 𝔑)
    (hd : (torusMaxDist x y : ℝ) ≤ R) : gWeight R 𝔑 x = 0 := by
  have hne : 𝔑.Nonempty := ⟨y, hy⟩
  simp only [gWeight, hne, ↓reduceDIte]
  apply ramp01_of_nonpos
  have hinf : ((𝔑.inf' hne (fun z => torusMaxDist x z) : ℕ) : ℝ) ≤ (torusMaxDist x y : ℝ) := by
    exact_mod_cast Finset.inf'_le (f := fun z => torusMaxDist x z) hy
  rw [sub_nonpos, div_le_one hR]
  exact hinf.trans hd

lemma gWeight_eq_zero_of_mem {d : Dim} {L : ℕ} {R : ℝ} (hR : 0 < R)
    {𝔑 : Region d L} {x : Sites d L} (hx : x ∈ 𝔑) : gWeight R 𝔑 x = 0 :=
  gWeight_eq_zero_of_near hR hx (by simp [torusMaxDist_self', hR.le])

lemma gWeight_eq_one_of_far {d : Dim} {L : ℕ} {R : ℝ} (hR : 0 < R)
    {𝔑 : Region d L} {x : Sites d L}
    (hfar : ∀ y ∈ 𝔑, 2 * R ≤ (torusMaxDist x y : ℝ)) : gWeight R 𝔑 x = 1 := by
  unfold gWeight
  split_ifs with hne
  · apply ramp01_of_one_le
    obtain ⟨y, hy, heq⟩ := Finset.exists_mem_eq_inf' hne (fun z => torusMaxDist x z)
    rw [heq, le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hR]
    exact hfar y hy
  · rfl

lemma abs_gWeight_sub_le {d : Dim} {L : ℕ} [NeZero L] {R : ℝ} (hR : 0 < R)
    (𝔑 : Region d L) (x y : Sites d L) :
    |gWeight R 𝔑 x - gWeight R 𝔑 y| ≤ (torusMaxDist x y : ℝ) / R := by
  by_cases hne : 𝔑.Nonempty
  · have hx : gWeight R 𝔑 x = ramp01 (rescaledDist R 𝔑 x - 1) := by
      simp [gWeight, rescaledDist, distSet, hne]
    have hy : gWeight R 𝔑 y = ramp01 (rescaledDist R 𝔑 y - 1) := by
      simp [gWeight, rescaledDist, distSet, hne]
    rw [hx, hy]
    refine (abs_ramp01_sub_le _ _).trans ?_
    have : (rescaledDist R 𝔑 x - 1) - (rescaledDist R 𝔑 y - 1) =
        rescaledDist R 𝔑 x - rescaledDist R 𝔑 y := by ring
    rw [this]
    exact abs_rescaledDist_sub_le hR 𝔑 x y
  · simp [gWeight, hne]
    exact div_nonneg (Nat.cast_nonneg _) hR.le

/-! ## Section 3: Euclidean norm on `ℝ³` and antipodal cutoff `g_p` -/

/-- Squared Euclidean norm on `ℝ³`. -/
def vecNormSq (v : Fin 3 → ℝ) : ℝ := ∑ a : Fin 3, (v a) ^ 2

/-- Euclidean norm on `ℝ³`. -/
def vecNorm (v : Fin 3 → ℝ) : ℝ := Real.sqrt (vecNormSq v)

lemma vecNormSq_nonneg (v : Fin 3 → ℝ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma vecNorm_nonneg (v : Fin 3 → ℝ) : 0 ≤ vecNorm v := Real.sqrt_nonneg _

lemma sq_vecNorm (v : Fin 3 → ℝ) : (vecNorm v) ^ 2 = vecNormSq v :=
  Real.sq_sqrt (vecNormSq_nonneg v)

lemma vecNorm_neg (v : Fin 3 → ℝ) : vecNorm (-v) = vecNorm v := by
  simp [vecNorm, vecNormSq]

lemma vecNorm_sub_comm (u v : Fin 3 → ℝ) : vecNorm (u - v) = vecNorm (v - u) := by
  have : u - v = -(v - u) := by abel
  rw [this, vecNorm_neg]

lemma vecNorm_triangle (u v : Fin 3 → ℝ) :
    vecNorm (u + v) ≤ vecNorm u + vecNorm v := by
  have hnn : 0 ≤ vecNorm u + vecNorm v := add_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v)
  rw [← Real.sqrt_sq hnn]
  apply Real.sqrt_le_sqrt
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3)) u v
  have hdot : ∑ a : Fin 3, u a * v a ≤ vecNorm u * vecNorm v := by
    have h1 : |∑ a : Fin 3, u a * v a| ≤ vecNorm u * vecNorm v := by
      have hprod_nn : 0 ≤ vecNorm u * vecNorm v :=
        mul_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v)
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hprod_nn]
      apply Real.sqrt_le_sqrt
      rw [mul_pow, sq_vecNorm, sq_vecNorm]
      exact hcs
    exact (le_abs_self _).trans h1
  calc vecNormSq (u + v)
      = vecNormSq u + vecNormSq v + 2 * ∑ a : Fin 3, u a * v a := by
        simp only [vecNormSq, Pi.add_apply, Fin.sum_univ_three]; ring
    _ ≤ (vecNorm u) ^ 2 + (vecNorm v) ^ 2 + 2 * (vecNorm u * vecNorm v) := by
        rw [sq_vecNorm, sq_vecNorm]; linarith
    _ = (vecNorm u + vecNorm v) ^ 2 := by ring

lemma abs_vecNorm_sub_le (u v : Fin 3 → ℝ) :
    |vecNorm u - vecNorm v| ≤ vecNorm (u - v) := by
  have h1 : vecNorm u ≤ vecNorm (u - v) + vecNorm v := by
    simpa only [sub_add_cancel] using vecNorm_triangle (u - v) v
  have h2 : vecNorm v ≤ vecNorm (u - v) + vecNorm u := by
    rw [vecNorm_sub_comm]
    simpa only [sub_add_cancel] using vecNorm_triangle (v - u) u
  rw [abs_le]
  constructor <;> linarith

/-- Normalization `N / |N|` of a vector in `ℝ³`, with fallback `p` if `|N| = 0`. -/
def unitDir (p N : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if vecNorm N = 0 then p else fun a => N a / vecNorm N

lemma unitDir_normSq {p N : Fin 3 → ℝ} (hN : 0 < vecNorm N) :
    vecNormSq (unitDir p N) = 1 := by
  have hne : vecNorm N ≠ 0 := hN.ne'
  simp only [unitDir, hne, ↓reduceIte, vecNormSq, div_pow, ← Finset.sum_div]
  change vecNormSq N / (vecNorm N) ^ 2 = 1
  rw [sq_vecNorm, div_self (pow_pos hN 2 |>.trans_eq (sq_vecNorm N)).ne']

lemma vecNorm_smul (c : ℝ) (v : Fin 3 → ℝ) :
    vecNorm (fun a => c * v a) = |c| * vecNorm v := by
  unfold vecNorm vecNormSq
  simp only [mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma vecNorm_unitDir_sub_le {p N₁ N₂ : Fin 3 → ℝ} {r : ℝ} (hr : 0 < r)
    (h₁ : r ≤ vecNorm N₁) (h₂ : r ≤ vecNorm N₂) :
    vecNorm (unitDir p N₁ - unitDir p N₂) ≤ (2 / r) * vecNorm (N₁ - N₂) := by
  have hn₁ : 0 < vecNorm N₁ := hr.trans_le h₁
  have hn₂ : 0 < vecNorm N₂ := hr.trans_le h₂
  have heq : unitDir p N₁ - unitDir p N₂ =
      (fun a => (vecNorm N₁)⁻¹ * (N₁ - N₂) a) +
      (fun a => ((vecNorm N₂ - vecNorm N₁) / (vecNorm N₁ * vecNorm N₂)) * N₂ a) := by
    funext a
    simp only [unitDir, hn₁.ne', hn₂.ne', ↓reduceIte, Pi.sub_apply, Pi.add_apply]
    field_simp [hn₁.ne', hn₂.ne']
    ring
  rw [heq]
  refine (vecNorm_triangle _ _).trans ?_
  rw [vecNorm_smul, vecNorm_smul, abs_of_pos (inv_pos.mpr hn₁), abs_div,
    abs_of_pos (mul_pos hn₁ hn₂), abs_sub_comm (vecNorm N₂) (vecNorm N₁)]
  have ht2 : |vecNorm N₁ - vecNorm N₂| / (vecNorm N₁ * vecNorm N₂) * vecNorm N₂ =
      |vecNorm N₁ - vecNorm N₂| / vecNorm N₁ := by
    field_simp [hn₁.ne', hn₂.ne']
  rw [ht2, inv_mul_eq_div]
  have hd1 : vecNorm (N₁ - N₂) / vecNorm N₁ ≤ vecNorm (N₁ - N₂) / r :=
    div_le_div_of_nonneg_left (vecNorm_nonneg _) hr h₁
  have hd2 : |vecNorm N₁ - vecNorm N₂| / vecNorm N₁ ≤ vecNorm (N₁ - N₂) / r :=
    (div_le_div_of_nonneg_right (abs_vecNorm_sub_le N₁ N₂) hn₁.le).trans
      (div_le_div_of_nonneg_left (vecNorm_nonneg _) hr h₁)
  linarith [show vecNorm (N₁ - N₂) / r + vecNorm (N₁ - N₂) / r = (2 / r) * vecNorm (N₁ - N₂) by ring]

/-- Antipodal cutoff `g_p(x) = ϑ₁(w |n'(x) + p|)` with `ϑ₁(t) = min(1, (t - 1)_+)`. -/
def gpWeight {d : Dim} {L : ℕ} (w : ℝ) (p : Fin 3 → ℝ)
    (n' : Sites d L → Fin 3 → ℝ) (x : Sites d L) : ℝ :=
  ramp01 (w * vecNorm (n' x + p) - 1)

lemma gpWeight_mem_Icc {d : Dim} {L : ℕ} (w : ℝ) (p : Fin 3 → ℝ)
    (n' : Sites d L → Fin 3 → ℝ) (x : Sites d L) :
    gpWeight w p n' x ∈ Set.Icc (0 : ℝ) 1 := ramp01_mem_Icc _

lemma gpWeight_eq_zero_of_le {d : Dim} {L : ℕ} {w : ℝ} {p : Fin 3 → ℝ}
    {n' : Sites d L → Fin 3 → ℝ} {x : Sites d L}
    (h : w * vecNorm (n' x + p) ≤ 1) : gpWeight w p n' x = 0 :=
  ramp01_of_nonpos (by linarith)

lemma one_lt_mul_vecNorm_of_gpWeight_pos {d : Dim} {L : ℕ} {w : ℝ} {p : Fin 3 → ℝ}
    {n' : Sites d L → Fin 3 → ℝ} {x : Sites d L}
    (h : gpWeight w p n' x ≠ 0) : 1 < w * vecNorm (n' x + p) := by
  by_contra hle
  push Not at hle
  exact h (gpWeight_eq_zero_of_le hle)

lemma gpWeight_eq_one_of_ge {d : Dim} {L : ℕ} {w : ℝ} {p : Fin 3 → ℝ}
    {n' : Sites d L → Fin 3 → ℝ} {x : Sites d L}
    (h : 2 ≤ w * vecNorm (n' x + p)) : gpWeight w p n' x = 1 :=
  ramp01_of_one_le (by linarith)

lemma abs_gpWeight_sub_le {d : Dim} {L : ℕ} {w : ℝ} (hw : 0 ≤ w) (p : Fin 3 → ℝ)
    (n' : Sites d L → Fin 3 → ℝ) (x y : Sites d L) :
    |gpWeight w p n' x - gpWeight w p n' y| ≤ w * vecNorm (n' x - n' y) := by
  unfold gpWeight
  refine (abs_ramp01_sub_le _ _).trans ?_
  have hsub : (w * vecNorm (n' x + p) - 1) - (w * vecNorm (n' y + p) - 1) =
      w * (vecNorm (n' x + p) - vecNorm (n' y + p)) := by ring
  rw [hsub, abs_mul, abs_of_nonneg hw]
  refine mul_le_mul_of_nonneg_left ?_ hw
  have hdiff : (n' x + p) - (n' y + p) = n' x - n' y := by abel
  simpa only [hdiff] using abs_vecNorm_sub_le (n' x + p) (n' y + p)

/-! ## Section 4: Full Section 13.2 hole-retention weight `φ` and sea weight `ψ` -/

/-- Kept-hole weight `φ(x) = φ₁(u(x)) max(g(x), j(u(x)))` of Section 13.2. -/
def keepWeight {d : Dim} {L : ℕ} (R w : ℝ) (I 𝔑 : Region d L) (x : Sites d L) : ℝ :=
  phi1 w (rescaledDist R I x) * max (gWeight R 𝔑 x) (jWeight (rescaledDist R I x))

/-- One-side sea weight `ψ(x)` of Section 13.2. -/
def seaWeightOne {d : Dim} {L : ℕ} (R w : ℝ) (p : Fin 3 → ℝ) (I 𝔑 : Region d L)
    (n' : Sites d L → Fin 3 → ℝ) (x : Sites d L) : ℝ :=
  if rescaledDist R I x ≤ 4 * w then
    phi1Comp w (rescaledDist R I x) * gWeight R 𝔑 x * gpWeight w p n' x
  else
    max (gWeight R 𝔑 x * gpWeight w p n' x) (ramp01 (rescaledDist R I x - 4 * w))

/-- Two-side sea weight `ψ = ψ_Ψ · ψ_Φ` on the layer `ℒ = (I ∪ I')ᶜ`. -/
def seaWeightTwo {d : Dim} {L : ℕ} (R w : ℝ) (p : Fin 3 → ℝ)
    (I 𝔑₁ : Region d L) (n₁ : Sites d L → Fin 3 → ℝ)
    (I' 𝔑₂ : Region d L) (n₂ : Sites d L → Fin 3 → ℝ) (x : Sites d L) : ℝ :=
  seaWeightOne R w p I 𝔑₁ n₁ x * seaWeightOne R w p I' 𝔑₂ n₂ x

private lemma mul_mem_Icc_zero_one {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    a * b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩

lemma keepWeight_mem_Icc {d : Dim} {L : ℕ} (R w : ℝ) (I 𝔑 : Region d L) (x : Sites d L) :
    keepWeight R w I 𝔑 x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold keepWeight
  have hp := phi1_mem_Icc w (rescaledDist R I x)
  have hg := gWeight_mem_Icc R 𝔑 x
  have hj := jWeight_mem_Icc (rescaledDist R I x)
  exact mul_mem_Icc_zero_one hp ⟨hg.1.trans (le_max_left _ _), max_le hg.2 hj.2⟩

lemma seaWeightOne_mem_Icc {d : Dim} {L : ℕ} (R w : ℝ) (p : Fin 3 → ℝ) (I 𝔑 : Region d L)
    (n' : Sites d L → Fin 3 → ℝ) (x : Sites d L) :
    seaWeightOne R w p I 𝔑 n' x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold seaWeightOne
  have hc := phi1Comp_mem_Icc w (rescaledDist R I x)
  have hggp := mul_mem_Icc_zero_one (gWeight_mem_Icc R 𝔑 x) (gpWeight_mem_Icc w p n' x)
  have hr := ramp01_mem_Icc (rescaledDist R I x - 4 * w)
  split_ifs
  · rw [mul_assoc]
    exact mul_mem_Icc_zero_one hc hggp
  · exact ⟨hggp.1.trans (le_max_left _ _), max_le hggp.2 hr.2⟩

lemma seaWeightTwo_mem_Icc {d : Dim} {L : ℕ} (R w : ℝ) (p : Fin 3 → ℝ)
    (I 𝔑₁ : Region d L) (n₁ : Sites d L → Fin 3 → ℝ)
    (I' 𝔑₂ : Region d L) (n₂ : Sites d L → Fin 3 → ℝ) (x : Sites d L) :
    seaWeightTwo R w p I 𝔑₁ n₁ I' 𝔑₂ n₂ x ∈ Set.Icc (0 : ℝ) 1 :=
  mul_mem_Icc_zero_one (seaWeightOne_mem_Icc R w p I 𝔑₁ n₁ x)
    (seaWeightOne_mem_Icc R w p I' 𝔑₂ n₂ x)

lemma keepWeight_of_le_one {d : Dim} {L : ℕ} {R w : ℝ} (hw : 1 ≤ w)
    {I : Region d L} (𝔑 : Region d L) {x : Sites d L}
    (hu : rescaledDist R I x ≤ 1) : keepWeight R w I 𝔑 x = 1 := by
  unfold keepWeight
  rw [phi1_of_le (by linarith) (hu.trans hw), jWeight_of_le_one hu,
    max_eq_right (gWeight_mem_Icc R 𝔑 x).2, mul_one]

lemma keepWeight_of_two_w_le {d : Dim} {L : ℕ} {R w : ℝ} (hw : 0 < w)
    {I : Region d L} (𝔑 : Region d L) {x : Sites d L}
    (hu : 2 * w ≤ rescaledDist R I x) : keepWeight R w I 𝔑 x = 0 := by
  unfold keepWeight
  rw [phi1_of_two_mul_le hw hu, zero_mul]

lemma keepWeight_eq_zero_of_near_𝔑 {d : Dim} {L : ℕ} {R w : ℝ} (hR : 0 < R)
    {I 𝔑 : Region d L} {x y : Sites d L} (hy : y ∈ 𝔑)
    (hd : (torusMaxDist x y : ℝ) ≤ R) (hu : 2 ≤ rescaledDist R I x) :
    keepWeight R w I 𝔑 x = 0 := by
  unfold keepWeight
  rw [gWeight_eq_zero_of_near hR hy hd, jWeight_of_two_le hu, max_self, mul_zero]

lemma seaWeightOne_of_le_w {d : Dim} {L : ℕ} {R w : ℝ} (hw : 0 < w) (p : Fin 3 → ℝ)
    {I : Region d L} (𝔑 : Region d L) (n' : Sites d L → Fin 3 → ℝ) {x : Sites d L}
    (hu : rescaledDist R I x ≤ w) : seaWeightOne R w p I 𝔑 n' x = 0 := by
  unfold seaWeightOne
  rw [ite_eq_left (hu.trans (by linarith)), phi1Comp_of_le hw hu, zero_mul, zero_mul]

lemma seaWeightOne_eq_zero_of_near_𝔑 {d : Dim} {L : ℕ} {R w : ℝ} (hR : 0 < R)
    (p : Fin 3 → ℝ) {I 𝔑 : Region d L} (n' : Sites d L → Fin 3 → ℝ)
    {x y : Sites d L} (hy : y ∈ 𝔑) (hd : (torusMaxDist x y : ℝ) ≤ R)
    (hu : rescaledDist R I x ≤ 4 * w) :
    seaWeightOne R w p I 𝔑 n' x = 0 := by
  unfold seaWeightOne
  rw [ite_eq_left hu, gWeight_eq_zero_of_near hR hy hd, mul_zero, zero_mul]

lemma seaWeightOne_of_four_w_add_one_le {d : Dim} {L : ℕ} {R w : ℝ} (p : Fin 3 → ℝ)
    {I : Region d L} (𝔑 : Region d L) (n' : Sites d L → Fin 3 → ℝ) {x : Sites d L}
    (hu : 4 * w + 1 ≤ rescaledDist R I x) : seaWeightOne R w p I 𝔑 n' x = 1 := by
  unfold seaWeightOne
  rw [ite_eq_right (by linarith), ramp01_of_one_le (by linarith)]
  have hggp := mul_mem_Icc_zero_one (gWeight_mem_Icc R 𝔑 x) (gpWeight_mem_Icc w p n' x)
  exact max_eq_right hggp.2

theorem keepWeight_sq_add_seaWeightOne_sq_le_one {d : Dim} {L : ℕ} (R : ℝ) {w : ℝ} (hw : 0 < w)
    (p : Fin 3 → ℝ) (I 𝔑 : Region d L) (n' : Sites d L → Fin 3 → ℝ) (x : Sites d L) :
    (keepWeight R w I 𝔑 x) ^ 2 + (seaWeightOne R w p I 𝔑 n' x) ^ 2 ≤ 1 := by
  by_cases hu : rescaledDist R I x ≤ 4 * w
  · unfold keepWeight seaWeightOne
    rw [ite_eq_left hu]
    have hg := gWeight_mem_Icc R 𝔑 x
    have hj := jWeight_mem_Icc (rescaledDist R I x)
    have hmax1 : max (gWeight R 𝔑 x) (jWeight (rescaledDist R I x)) ≤ 1 := max_le hg.2 hj.2
    have hmax0 : 0 ≤ max (gWeight R 𝔑 x) (jWeight (rescaledDist R I x)) :=
      hg.1.trans (le_max_left _ _)
    have hggp := mul_mem_Icc_zero_one hg (gpWeight_mem_Icc w p n' x)
    have h1 : (max (gWeight R 𝔑 x) (jWeight (rescaledDist R I x))) ^ 2 ≤ 1 := by nlinarith
    have h2 : (gWeight R 𝔑 x * gpWeight w p n' x) ^ 2 ≤ 1 := by nlinarith [hggp.1, hggp.2]
    calc (phi1 w (rescaledDist R I x) *
            max (gWeight R 𝔑 x) (jWeight (rescaledDist R I x))) ^ 2 +
          (phi1Comp w (rescaledDist R I x) * gWeight R 𝔑 x * gpWeight w p n' x) ^ 2
        = (phi1 w (rescaledDist R I x)) ^ 2 *
            (max (gWeight R 𝔑 x) (jWeight (rescaledDist R I x))) ^ 2 +
          (phi1Comp w (rescaledDist R I x)) ^ 2 *
            (gWeight R 𝔑 x * gpWeight w p n' x) ^ 2 := by ring
      _ ≤ (phi1 w (rescaledDist R I x)) ^ 2 * 1 +
          (phi1Comp w (rescaledDist R I x)) ^ 2 * 1 := by gcongr
      _ = 1 := by simp [phi1_sq_add_phi1Comp_sq]
  · have hu2 : 2 * w ≤ rescaledDist R I x := by linarith
    rw [keepWeight_of_two_w_le hw 𝔑 hu2]
    have hs := seaWeightOne_mem_Icc R w p I 𝔑 n' x
    nlinarith [hs.1, hs.2]

/-- Exact partition identity `φ² + ψ² = 1` on good cells (`g(x) = 1` and `g_p(x) = 1`). -/
theorem keepWeight_sq_add_seaWeightOne_sq_eq_one {d : Dim} {L : ℕ} {R w : ℝ} (hw : 0 < w)
    {p : Fin 3 → ℝ} {I 𝔑 : Region d L} {n' : Sites d L → Fin 3 → ℝ} {x : Sites d L}
    (hg : gWeight R 𝔑 x = 1) (hgp : gpWeight w p n' x = 1) :
    (keepWeight R w I 𝔑 x) ^ 2 + (seaWeightOne R w p I 𝔑 n' x) ^ 2 = 1 := by
  unfold keepWeight seaWeightOne
  have hj := (jWeight_mem_Icc (rescaledDist R I x)).2
  rw [hg, hgp, max_eq_left hj, mul_one, mul_one]
  split_ifs with hu
  · rw [mul_one, phi1_sq_add_phi1Comp_sq]
  · have hr := (ramp01_mem_Icc (rescaledDist R I x - 4 * w)).2
    have h2w : 2 * w ≤ rescaledDist R I x := by linarith
    rw [phi1_of_two_mul_le hw h2w, one_mul, max_eq_left hr]
    norm_num

/-- Two-side contraction inequality `φ² + ψ² + φ'² ≤ 1` when `u(x) + u'(x) > 4 w`. -/
theorem two_side_weights_sq_sum_le_one {d : Dim} {L : ℕ} {R w : ℝ} (hw : 0 < w)
    (p : Fin 3 → ℝ)
    (I 𝔑₁ : Region d L) (n₁ : Sites d L → Fin 3 → ℝ)
    (I' 𝔑₂ : Region d L) (n₂ : Sites d L → Fin 3 → ℝ) {x : Sites d L}
    (hsep : 4 * w < rescaledDist R I x + rescaledDist R I' x) :
    (keepWeight R w I 𝔑₁ x) ^ 2 +
      (seaWeightTwo R w p I 𝔑₁ n₁ I' 𝔑₂ n₂ x) ^ 2 +
      (keepWeight R w I' 𝔑₂ x) ^ 2 ≤ 1 ∧
      keepWeight R w I 𝔑₁ x * keepWeight R w I' 𝔑₂ x = 0 := by
  have hs1 := seaWeightOne_mem_Icc R w p I 𝔑₁ n₁ x
  have hs2 := seaWeightOne_mem_Icc R w p I' 𝔑₂ n₂ x
  by_cases hu : 2 * w ≤ rescaledDist R I x
  · rw [keepWeight_of_two_w_le hw 𝔑₁ hu, zero_mul, zero_pow two_ne_zero, zero_add]
    refine ⟨?_, rfl⟩
    unfold seaWeightTwo
    have hmul : (seaWeightOne R w p I 𝔑₁ n₁ x * seaWeightOne R w p I' 𝔑₂ n₂ x) ^ 2 ≤
        (seaWeightOne R w p I' 𝔑₂ n₂ x) ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hs1.1, hs1.2])
    linarith [hmul, keepWeight_sq_add_seaWeightOne_sq_le_one R hw p I' 𝔑₂ n₂ x]
  · have hu' : 2 * w ≤ rescaledDist R I' x := by linarith
    rw [keepWeight_of_two_w_le hw 𝔑₂ hu', mul_zero, zero_pow two_ne_zero, add_zero]
    refine ⟨?_, rfl⟩
    unfold seaWeightTwo
    have hmul : (seaWeightOne R w p I 𝔑₁ n₁ x * seaWeightOne R w p I' 𝔑₂ n₂ x) ^ 2 ≤
        (seaWeightOne R w p I 𝔑₁ n₁ x) ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [hs2.1, hs2.2])
    linarith [hmul, keepWeight_sq_add_seaWeightOne_sq_le_one R hw p I 𝔑₁ n₁ x]

/-- Product-of-unit-bounded difference helper `|a₁ b₁ - a₂ b₂| ≤ |a₁ - a₂| + |b₁ - b₂|`. -/
lemma abs_mul_sub_mul_le_of_Icc {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : a₁ ∈ Set.Icc (0 : ℝ) 1) (hb₂ : b₂ ∈ Set.Icc (0 : ℝ) 1) :
    |a₁ * b₁ - a₂ * b₂| ≤ |a₁ - a₂| + |b₁ - b₂| := by
  calc |a₁ * b₁ - a₂ * b₂|
      = |a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂| := by ring_nf
    _ ≤ |a₁ * (b₁ - b₂)| + |(a₁ - a₂) * b₂| := abs_add_le _ _
    _ = |a₁| * |b₁ - b₂| + |a₁ - a₂| * |b₂| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * |b₁ - b₂| + |a₁ - a₂| * 1 := by
        rw [abs_of_nonneg ha₁.1, abs_of_nonneg hb₂.1]
        gcongr
        · exact ha₁.2
        · exact hb₂.2
    _ = |a₁ - a₂| + |b₁ - b₂| := by ring

lemma abs_max_sub_max_le (a₁ a₂ b₁ b₂ : ℝ) :
    |max a₁ b₁ - max a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  rw [abs_le]
  have ha := abs_le.mp (le_max_left |a₁ - a₂| |b₁ - b₂|)
  have hb := abs_le.mp (le_max_right |a₁ - a₂| |b₁ - b₂|)
  constructor
  · cases le_total a₂ b₂ with
    | inl h =>
      rw [max_eq_right h]
      linarith [le_max_right a₁ b₁, hb.1]
    | inr h =>
      rw [max_eq_left h]
      linarith [le_max_left a₁ b₁, ha.1]
  · cases le_total a₁ b₁ with
    | inl h =>
      rw [max_eq_right h]
      linarith [le_max_right a₂ b₂, hb.2]
    | inr h =>
      rw [max_eq_left h]
      linarith [le_max_left a₂ b₂, ha.2]

/-- Global rescaled Lipschitz bound `R |φ(y) - φ(x)| ≤ 2` for `w ≥ 2` and nearest neighbors. -/
theorem keepWeight_lipschitz_global {d : Dim} {L : ℕ} [NeZero L] {R w : ℝ}
    (hR : 0 < R) (hw : 2 ≤ w) (I 𝔑 : Region d L) {x y : Sites d L}
    (hadj : torusMaxDist x y ≤ 1) :
    R * |keepWeight R w I 𝔑 x - keepWeight R w I 𝔑 y| ≤ 2 := by
  unfold keepWeight
  have hw0 : 0 < w := by linarith
  have hp1 := phi1_mem_Icc w (rescaledDist R I x)
  have hg2 := gWeight_mem_Icc R 𝔑 y
  have hj2 := jWeight_mem_Icc (rescaledDist R I y)
  have hm2 : max (gWeight R 𝔑 y) (jWeight (rescaledDist R I y)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hg2.1.trans (le_max_left _ _), max_le hg2.2 hj2.2⟩
  have hprod := abs_mul_sub_mul_le_of_Icc hp1 hm2
    (b₁ := max (gWeight R 𝔑 x) (jWeight (rescaledDist R I x)))
    (a₂ := phi1 w (rescaledDist R I y))
  have hdu : |rescaledDist R I x - rescaledDist R I y| ≤ 1 / R :=
    (abs_rescaledDist_sub_le hR I x y).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hadj) hR.le)
  have hphi : |phi1 w (rescaledDist R I x) - phi1 w (rescaledDist R I y)| ≤
      (Real.pi / (2 * w)) * (1 / R) :=
    (abs_phi1_sub_le hw0 _ _).trans (mul_le_mul_of_nonneg_left hdu (by positivity))
  have hg : |gWeight R 𝔑 x - gWeight R 𝔑 y| ≤ 1 / R :=
    (abs_gWeight_sub_le hR 𝔑 x y).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hadj) hR.le)
  have hj : |jWeight (rescaledDist R I x) - jWeight (rescaledDist R I y)| ≤ 1 / R :=
    (abs_jWeight_sub_le _ _).trans hdu
  have hmax : |max (gWeight R 𝔑 x) (jWeight (rescaledDist R I x)) -
      max (gWeight R 𝔑 y) (jWeight (rescaledDist R I y))| ≤ 1 / R :=
    (abs_max_sub_max_le _ _ _ _).trans (max_le hg hj)
  have hpi4 : Real.pi / (2 * w) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Real.pi_lt_four]
  have htot : |phi1 w (rescaledDist R I x) *
        max (gWeight R 𝔑 x) (jWeight (rescaledDist R I x)) -
      phi1 w (rescaledDist R I y) *
        max (gWeight R 𝔑 y) (jWeight (rescaledDist R I y))| ≤ 2 / R := by
    have hphi1 : |phi1 w (rescaledDist R I x) - phi1 w (rescaledDist R I y)| ≤ 1 / R :=
      hphi.trans (by nlinarith [show 0 < 1 / R by positivity])
    linarith [hprod, hphi1, hmax, show 1 / R + 1 / R = 2 / R by ring]
  calc R * |phi1 w (rescaledDist R I x) *
          max (gWeight R 𝔑 x) (jWeight (rescaledDist R I x)) -
        phi1 w (rescaledDist R I y) *
          max (gWeight R 𝔑 y) (jWeight (rescaledDist R I y))|
      ≤ R * (2 / R) := mul_le_mul_of_nonneg_left htot hR.le
    _ = 2 := mul_div_cancel₀ 2 hR.ne'

/-- Slow-gradient bound `R |φ(y) - φ(x)| ≤ π / (2 w)` where `g(x) = g(y) = 1`. -/
theorem keepWeight_lipschitz_good {d : Dim} {L : ℕ} [NeZero L] {R w : ℝ}
    (hR : 0 < R) (hw : 0 < w) (I 𝔑 : Region d L) {x y : Sites d L}
    (hadj : torusMaxDist x y ≤ 1)
    (hgx : gWeight R 𝔑 x = 1) (hgy : gWeight R 𝔑 y = 1) :
    R * |keepWeight R w I 𝔑 x - keepWeight R w I 𝔑 y| ≤ Real.pi / (2 * w) := by
  unfold keepWeight
  rw [hgx, hgy, max_eq_left (jWeight_mem_Icc (rescaledDist R I x)).2,
    max_eq_left (jWeight_mem_Icc (rescaledDist R I y)).2, mul_one, mul_one]
  have hdu : |rescaledDist R I x - rescaledDist R I y| ≤ 1 / R :=
    (abs_rescaledDist_sub_le hR I x y).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hadj) hR.le)
  have hphi := (abs_phi1_sub_le hw (rescaledDist R I x) (rescaledDist R I y)).trans
    (mul_le_mul_of_nonneg_left hdu (by positivity))
  calc R * |phi1 w (rescaledDist R I x) - phi1 w (rescaledDist R I y)|
      ≤ R * ((Real.pi / (2 * w)) * (1 / R)) := mul_le_mul_of_nonneg_left hphi hR.le
    _ = Real.pi / (2 * w) := by field_simp [hR.ne']

/-- Rewriting `seaWeightOne` uniformly so `u ≤ 4w` and `u > 4w` join without case splits. -/
lemma seaWeightOne_eq_max {d : Dim} {L : ℕ} {R w : ℝ} (hw : 0 < w)
    (p : Fin 3 → ℝ) (I 𝔑 : Region d L) (n' : Sites d L → Fin 3 → ℝ) (x : Sites d L) :
    seaWeightOne R w p I 𝔑 n' x =
      max (phi1Comp w (rescaledDist R I x) * gWeight R 𝔑 x * gpWeight w p n' x)
        (ramp01 (rescaledDist R I x - 4 * w)) := by
  unfold seaWeightOne
  split_ifs with hu
  · rw [ramp01_of_nonpos (by linarith)]
    have hc := (phi1Comp_mem_Icc w (rescaledDist R I x)).1
    have hg := (gWeight_mem_Icc R 𝔑 x).1
    have hgp := (gpWeight_mem_Icc w p n' x).1
    exact (max_eq_left (mul_nonneg (mul_nonneg hc hg) hgp)).symm
  · have h2w : 2 * w ≤ rescaledDist R I x := by linarith
    rw [phi1Comp_of_two_mul_le hw h2w, one_mul]

/-- Slow-gradient bound `R |ψ(y) - ψ(x)| ≤ π / (2 w) + R w |n'(y) - n'(x)|` when `g(x) = g(y) = 1`
and `g_p(x) = 1`. -/
theorem seaWeightOne_lipschitz_good {d : Dim} {L : ℕ} [NeZero L] {R w : ℝ}
    (hR : 0 < R) (hw : 0 < w) (p : Fin 3 → ℝ) (I 𝔑 : Region d L)
    (n' : Sites d L → Fin 3 → ℝ) {x y : Sites d L}
    (hadj : torusMaxDist x y ≤ 1)
    (hgx : gWeight R 𝔑 x = 1) (hgy : gWeight R 𝔑 y = 1)
    (hgpx : gpWeight w p n' x = 1) :
    R * |seaWeightOne R w p I 𝔑 n' x - seaWeightOne R w p I 𝔑 n' y| ≤
      Real.pi / (2 * w) + R * w * vecNorm (n' x - n' y) := by
  rw [seaWeightOne_eq_max hw, seaWeightOne_eq_max hw, hgx, hgy, hgpx, mul_one, mul_one, mul_one]
  have hdu : |rescaledDist R I x - rescaledDist R I y| ≤ 1 / R :=
    (abs_rescaledDist_sub_le hR I x y).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hadj) hR.le)
  by_cases huy : rescaledDist R I y ≤ 4 * w
  · have hry : ramp01 (rescaledDist R I y - 4 * w) = 0 := ramp01_of_nonpos (by linarith)
    have hc_y := phi1Comp_mem_Icc w (rescaledDist R I y)
    have hgp_y := gpWeight_mem_Icc w p n' y
    have hmy : max (phi1Comp w (rescaledDist R I y) * gpWeight w p n' y)
        (ramp01 (rescaledDist R I y - 4 * w)) =
        phi1Comp w (rescaledDist R I y) * gpWeight w p n' y := by
      rw [hry]
      exact max_eq_left (mul_nonneg hc_y.1 hgp_y.1)
    have hxc : max (phi1Comp w (rescaledDist R I x)) (ramp01 (rescaledDist R I x - 4 * w)) =
        phi1Comp w (rescaledDist R I x) := by
      by_cases hux : rescaledDist R I x ≤ 4 * w
      · rw [ramp01_of_nonpos (by linarith), max_eq_left (phi1Comp_mem_Icc _ _).1]
      · have h2w : 2 * w ≤ rescaledDist R I x := by linarith
        rw [phi1Comp_of_two_mul_le hw h2w, max_eq_left (ramp01_mem_Icc _).2]
    rw [hxc, hmy]
    have hprod : |phi1Comp w (rescaledDist R I x) * 1 -
        phi1Comp w (rescaledDist R I y) * gpWeight w p n' y| ≤
        |phi1Comp w (rescaledDist R I x) - phi1Comp w (rescaledDist R I y)| +
          |1 - gpWeight w p n' y| :=
      abs_mul_sub_mul_le_of_Icc (phi1Comp_mem_Icc _ _) hgp_y
    rw [mul_one] at hprod
    have h1 : |1 - gpWeight w p n' y| ≤ w * vecNorm (n' x - n' y) := by
      rw [← hgpx]
      exact abs_gpWeight_sub_le hw.le p n' x y
    have h2 : |phi1Comp w (rescaledDist R I x) - phi1Comp w (rescaledDist R I y)| ≤
        (Real.pi / (2 * w)) * (1 / R) :=
      (abs_phi1Comp_sub_le hw _ _).trans (mul_le_mul_of_nonneg_left hdu (by positivity))
    calc R * |phi1Comp w (rescaledDist R I x) -
            phi1Comp w (rescaledDist R I y) * gpWeight w p n' y|
        ≤ R * ((Real.pi / (2 * w)) * (1 / R) + w * vecNorm (n' x - n' y)) :=
          mul_le_mul_of_nonneg_left (hprod.trans (add_le_add h2 h1)) hR.le
      _ = Real.pi / (2 * w) + R * w * vecNorm (n' x - n' y) := by
          rw [mul_add]; congr 1
          · field_simp [hR.ne']
          · ring
  · have huy2 : 2 * w ≤ rescaledDist R I y := by linarith
    rw [phi1Comp_of_two_mul_le hw huy2, one_mul]
    by_cases hux : rescaledDist R I x ≤ 4 * w
    · have hrx : ramp01 (rescaledDist R I x - 4 * w) = 0 := ramp01_of_nonpos (by linarith)
      rw [hrx, max_eq_left (phi1Comp_mem_Icc _ _).1]
      have hgp_y := gpWeight_mem_Icc w p n' y
      have hgp_lo : 1 - w * vecNorm (n' x - n' y) ≤ gpWeight w p n' y := by
        have h := abs_gpWeight_sub_le hw.le p n' x y
        rw [hgpx] at h
        linarith [(abs_le.mp h).2]
      have hmy_lo : 1 - w * vecNorm (n' x - n' y) ≤
          max (gpWeight w p n' y) (ramp01 (rescaledDist R I y - 4 * w)) :=
        hgp_lo.trans (le_max_left _ _)
      have hmy_hi : max (gpWeight w p n' y) (ramp01 (rescaledDist R I y - 4 * w)) ≤ 1 :=
        max_le hgp_y.2 (ramp01_mem_Icc _).2
      have hcx := phi1Comp_mem_Icc w (rescaledDist R I x)
      have hcx_lo : 1 - (Real.pi / (2 * w)) * (1 / R) ≤ phi1Comp w (rescaledDist R I x) := by
        have hcy : phi1Comp w (rescaledDist R I y) = 1 := phi1Comp_of_two_mul_le hw huy2
        have h := (abs_phi1Comp_sub_le hw (rescaledDist R I x) (rescaledDist R I y)).trans
          (mul_le_mul_of_nonneg_left hdu (by positivity))
        rw [hcy] at h
        linarith [(abs_le.mp h).1]
      have habs : |phi1Comp w (rescaledDist R I x) -
          max (gpWeight w p n' y) (ramp01 (rescaledDist R I y - 4 * w))| ≤
          (Real.pi / (2 * w)) * (1 / R) + w * vecNorm (n' x - n' y) := by
        rw [abs_le]
        have h1 : 0 ≤ (Real.pi / (2 * w)) * (1 / R) := by positivity
        have h2 : 0 ≤ w * vecNorm (n' x - n' y) := mul_nonneg hw.le (vecNorm_nonneg _)
        constructor <;> linarith [hcx.2, hmy_hi, hcx_lo, hmy_lo]
      calc R * |phi1Comp w (rescaledDist R I x) -
              max (gpWeight w p n' y) (ramp01 (rescaledDist R I y - 4 * w))|
          ≤ R * ((Real.pi / (2 * w)) * (1 / R) + w * vecNorm (n' x - n' y)) :=
            mul_le_mul_of_nonneg_left habs hR.le
        _ = Real.pi / (2 * w) + R * w * vecNorm (n' x - n' y) := by
            rw [mul_add]; congr 1
            · field_simp [hR.ne']
            · ring
    · have hux2 : 2 * w ≤ rescaledDist R I x := by linarith
      rw [phi1Comp_of_two_mul_le hw hux2, max_eq_left (ramp01_mem_Icc _).2]
      have hmy_hi : max (gpWeight w p n' y) (ramp01 (rescaledDist R I y - 4 * w)) ≤ 1 :=
        max_le (gpWeight_mem_Icc _ _ _ _).2 (ramp01_mem_Icc _).2
      have hgp_lo : 1 - w * vecNorm (n' x - n' y) ≤
          max (gpWeight w p n' y) (ramp01 (rescaledDist R I y - 4 * w)) := by
        have h := abs_gpWeight_sub_le hw.le p n' x y
        rw [hgpx] at h
        exact (show 1 - w * vecNorm (n' x - n' y) ≤ gpWeight w p n' y by
          linarith [(abs_le.mp h).2]).trans (le_max_left _ _)
      have habs : |1 - max (gpWeight w p n' y) (ramp01 (rescaledDist R I y - 4 * w))| ≤
          w * vecNorm (n' x - n' y) := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      have hnn : 0 ≤ Real.pi / (2 * w) := by positivity
      calc R * |1 - max (gpWeight w p n' y) (ramp01 (rescaledDist R I y - 4 * w))|
          ≤ R * (w * vecNorm (n' x - n' y)) := mul_le_mul_of_nonneg_left habs hR.le
        _ ≤ Real.pi / (2 * w) + R * w * vecNorm (n' x - n' y) := by linarith

/-- General Lipschitz bound `R |ψ(y) - ψ(x)| ≤ 3 + R w |n'(y) - n'(x)|` for all neighbors. -/
theorem seaWeightOne_lipschitz_global {d : Dim} {L : ℕ} [NeZero L] {R w : ℝ}
    (hR : 0 < R) (hw : 2 ≤ w) (p : Fin 3 → ℝ) (I 𝔑 : Region d L)
    (n' : Sites d L → Fin 3 → ℝ) {x y : Sites d L}
    (hadj : torusMaxDist x y ≤ 1) :
    R * |seaWeightOne R w p I 𝔑 n' x - seaWeightOne R w p I 𝔑 n' y| ≤
      3 + R * w * vecNorm (n' x - n' y) := by
  have hw0 : 0 < w := by linarith
  rw [seaWeightOne_eq_max hw0, seaWeightOne_eq_max hw0]
  have hdu : |rescaledDist R I x - rescaledDist R I y| ≤ 1 / R :=
    (abs_rescaledDist_sub_le hR I x y).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hadj) hR.le)
  have h1 := abs_max_sub_max_le
    (phi1Comp w (rescaledDist R I x) * gWeight R 𝔑 x * gpWeight w p n' x)
    (phi1Comp w (rescaledDist R I y) * gWeight R 𝔑 y * gpWeight w p n' y)
    (ramp01 (rescaledDist R I x - 4 * w))
    (ramp01 (rescaledDist R I y - 4 * w))
  have hr : |ramp01 (rescaledDist R I x - 4 * w) - ramp01 (rescaledDist R I y - 4 * w)| ≤ 1 / R := by
    refine (abs_ramp01_sub_le _ _).trans ?_
    have : (rescaledDist R I x - 4 * w) - (rescaledDist R I y - 4 * w) =
        rescaledDist R I x - rescaledDist R I y := by ring
    rw [this]; exact hdu
  have hc_x := phi1Comp_mem_Icc w (rescaledDist R I x)
  have hg_x := gWeight_mem_Icc R 𝔑 x
  have hg_y := gWeight_mem_Icc R 𝔑 y
  have hgp_y := gpWeight_mem_Icc w p n' y
  have hcg_x := mul_mem_Icc_zero_one hc_x hg_x
  have hpA := abs_mul_sub_mul_le_of_Icc hcg_x hgp_y
    (b₁ := gpWeight w p n' x)
    (a₂ := phi1Comp w (rescaledDist R I y) * gWeight R 𝔑 y)
  have hpB := abs_mul_sub_mul_le_of_Icc hc_x hg_y
    (b₁ := gWeight R 𝔑 x) (a₂ := phi1Comp w (rescaledDist R I y))
  have hpi4 : Real.pi / (2 * w) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Real.pi_lt_four]
  have hc_diff : |phi1Comp w (rescaledDist R I x) - phi1Comp w (rescaledDist R I y)| ≤ 1 / R :=
    ((abs_phi1Comp_sub_le hw0 _ _).trans (mul_le_mul_of_nonneg_left hdu (by positivity))).trans
      (by nlinarith [show 0 < 1 / R by positivity])
  have hg_diff : |gWeight R 𝔑 x - gWeight R 𝔑 y| ≤ 1 / R :=
    (abs_gWeight_sub_le hR 𝔑 x y).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hadj) hR.le)
  have hgp_diff := abs_gpWeight_sub_le hw0.le p n' x y
  have hA : |phi1Comp w (rescaledDist R I x) * gWeight R 𝔑 x * gpWeight w p n' x -
      phi1Comp w (rescaledDist R I y) * gWeight R 𝔑 y * gpWeight w p n' y| ≤
      2 / R + w * vecNorm (n' x - n' y) := by
    linarith [hpA, hpB, hc_diff, hg_diff, hgp_diff, show 1 / R + 1 / R = 2 / R by ring]
  have hmax : max |phi1Comp w (rescaledDist R I x) * gWeight R 𝔑 x * gpWeight w p n' x -
        phi1Comp w (rescaledDist R I y) * gWeight R 𝔑 y * gpWeight w p n' y|
      |ramp01 (rescaledDist R I x - 4 * w) - ramp01 (rescaledDist R I y - 4 * w)| ≤
      3 / R + w * vecNorm (n' x - n' y) := by
    have hnn : 0 ≤ w * vecNorm (n' x - n' y) := mul_nonneg hw0.le (vecNorm_nonneg _)
    have h23 : 2 / R ≤ 3 / R := div_le_div_of_nonneg_right (by norm_num) hR.le
    have h13 : 1 / R ≤ 3 / R := div_le_div_of_nonneg_right (by norm_num) hR.le
    exact max_le (by linarith) (by linarith)
  calc R * |max (phi1Comp w (rescaledDist R I x) * gWeight R 𝔑 x * gpWeight w p n' x)
            (ramp01 (rescaledDist R I x - 4 * w)) -
          max (phi1Comp w (rescaledDist R I y) * gWeight R 𝔑 y * gpWeight w p n' y)
            (ramp01 (rescaledDist R I y - 4 * w))|
      ≤ R * (3 / R + w * vecNorm (n' x - n' y)) :=
        mul_le_mul_of_nonneg_left (h1.trans hmax) hR.le
    _ = 3 + R * w * vecNorm (n' x - n' y) := by
        rw [mul_add, mul_div_cancel₀ 3 hR.ne']; ring

/-! ## Section 5: Shortest-arc geodesic turning `y_θ` on `S²` via positive-hemisphere spinors -/

/-- For unit spinors `u, v`, `|blochVec u - blochVec v|² ≤ 4 ‖u - v‖²`. -/
lemma vecNormSq_blochVec_sub_le {u v : Spinor} (hu : sq2 u = 1) (hv : sq2 v = 1) :
    vecNormSq (blochVec u - blochVec v) ≤ 4 * sq2 (u - v) := by
  have hexp : ∀ w : Spinor,
      blochVec w 0 = 2 * ((w 0).re * (w 1).re + (w 0).im * (w 1).im) ∧
      blochVec w 1 = 2 * ((w 0).re * (w 1).im - (w 0).im * (w 1).re) ∧
      blochVec w 2 = ((w 0).re ^ 2 + (w 0).im ^ 2) - ((w 1).re ^ 2 + (w 1).im ^ 2) := fun w => by
    refine ⟨?_, ?_, ?_⟩ <;>
      (simp [blochVec, pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring)
  have hsq : ∀ w : Spinor, sq2 w =
      ((w 0).re ^ 2 + (w 0).im ^ 2) + ((w 1).re ^ 2 + (w 1).im ^ 2) := fun w => by
    simp only [sq2, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]; ring
  obtain ⟨hu0, hu1, hu2⟩ := hexp u
  obtain ⟨hv0, hv1, hv2⟩ := hexp v
  have hsu := (hsq u).symm.trans hu
  have hsv := (hsq v).symm.trans hv
  have hsub : sq2 (u - v) =
      (((u 0).re - (v 0).re) ^ 2 + ((u 0).im - (v 0).im) ^ 2) +
      (((u 1).re - (v 1).re) ^ 2 + ((u 1).im - (v 1).im) ^ 2) := by
    rw [hsq (u - v)]
    simp only [Pi.sub_apply, Complex.sub_re, Complex.sub_im]
  let r : ℝ := (u 0).re * (v 0).re + (u 0).im * (v 0).im +
      (u 1).re * (v 1).re + (u 1).im * (v 1).im
  let m : ℝ := (u 0).re * (v 0).im - (u 0).im * (v 0).re +
      (u 1).re * (v 1).im - (u 1).im * (v 1).re
  have hdiff : 4 * sq2 (u - v) - vecNormSq (blochVec u - blochVec v) =
      4 * ((1 - r) ^ 2 + m ^ 2) := by
    unfold vecNormSq
    rw [Fin.sum_univ_three]
    simp only [Pi.sub_apply, hu0, hu1, hu2, hv0, hv1, hv2, hsub]
    calc 4 * ((((u 0).re - (v 0).re) ^ 2 + ((u 0).im - (v 0).im) ^ 2) +
            (((u 1).re - (v 1).re) ^ 2 + ((u 1).im - (v 1).im) ^ 2)) -
          ((2 * ((u 0).re * (u 1).re + (u 0).im * (u 1).im) -
              2 * ((v 0).re * (v 1).re + (v 0).im * (v 1).im)) ^ 2 +
            (2 * ((u 0).re * (u 1).im - (u 0).im * (u 1).re) -
              2 * ((v 0).re * (v 1).im - (v 0).im * (v 1).re)) ^ 2 +
            (((u 0).re ^ 2 + (u 0).im ^ 2 - ((u 1).re ^ 2 + (u 1).im ^ 2)) -
              ((v 0).re ^ 2 + (v 0).im ^ 2 - ((v 1).re ^ 2 + (v 1).im ^ 2))) ^ 2)
        = 4 * ((((u 0).re ^ 2 + (u 0).im ^ 2) + ((u 1).re ^ 2 + (u 1).im ^ 2)) +
              (((v 0).re ^ 2 + (v 0).im ^ 2) + ((v 1).re ^ 2 + (v 1).im ^ 2)) - 2 * r) -
            (((((u 0).re ^ 2 + (u 0).im ^ 2) + ((u 1).re ^ 2 + (u 1).im ^ 2)) ^ 2 +
              (((v 0).re ^ 2 + (v 0).im ^ 2) + ((v 1).re ^ 2 + (v 1).im ^ 2)) ^ 2 +
              2 * ((((u 0).re ^ 2 + (u 0).im ^ 2) + ((u 1).re ^ 2 + (u 1).im ^ 2)) *
                (((v 0).re ^ 2 + (v 0).im ^ 2) + ((v 1).re ^ 2 + (v 1).im ^ 2))) -
              4 * (r ^ 2 + m ^ 2))) := by
          dsimp only [r, m]; ring
      _ = 4 * ((1 - r) ^ 2 + m ^ 2) := by
          rw [hsu, hsv]; ring
  have hnn : 0 ≤ 4 * ((1 - r) ^ 2 + m ^ 2) := by positivity
  linarith

lemma vecNorm_blochVec_sub_le {u v : Spinor} (hu : sq2 u = 1) (hv : sq2 v = 1) :
    vecNorm (blochVec u - blochVec v) ≤ 2 * Real.sqrt (sq2 (u - v)) := by
  have hnn : 0 ≤ 2 * Real.sqrt (sq2 (u - v)) := by positivity
  rw [← Real.sqrt_sq hnn]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, Real.sq_sqrt (by unfold sq2; positivity)]
  simpa [(by norm_num : (2 : ℝ) ^ 2 = 4)] using vecNormSq_blochVec_sub_le hu hv

/-- Integral representation `sinc x = ∫ t in 0..1, cos (t * x)` giving `1`-Lipschitz continuity. -/
lemma sinc_eq_intervalIntegral (x : ℝ) :
    Real.sinc x = ∫ t in (0 : ℝ)..1, Real.cos (t * x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [Real.sinc_of_ne_zero hx]
    have hmul : (∫ t in (0 : ℝ)..1, Real.cos (x * t)) =
        Real.sin (x * 1) / x - Real.sin (x * 0) / x := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s => Real.sin (x * s) / x) (Real.cos (x * t)) t := by
        intro t _
        have h1 : HasDerivAt (fun s => x * s) x t := by
          simpa using (hasDerivAt_id t).const_mul x
        have h2 : HasDerivAt (fun s => Real.sin (x * s)) (Real.cos (x * t) * x) t :=
          (Real.hasDerivAt_sin (x * t)).comp t h1
        have h3 := h2.div_const x
        rwa [mul_div_cancel_right₀ _ hx] at h3
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
    have hcomm : (∫ t in (0 : ℝ)..1, Real.cos (t * x)) = ∫ t in (0 : ℝ)..1, Real.cos (x * t) := by
      congr 1; funext t; rw [mul_comm]
    rw [hcomm, hmul, mul_one, mul_zero, Real.sin_zero, zero_div, sub_zero]

lemma abs_sinc_sub_sinc_le (x y : ℝ) : |Real.sinc x - Real.sinc y| ≤ |x - y| := by
  rw [sinc_eq_intervalIntegral x, sinc_eq_intervalIntegral y]
  have hi₁ : IntervalIntegrable (fun t => Real.cos (t * x)) MeasureTheory.volume 0 1 :=
    (Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1
  have hi₂ : IntervalIntegrable (fun t => Real.cos (t * y)) MeasureTheory.volume 0 1 :=
    (Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub hi₁ hi₂]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  have hle : (∫ t in (0 : ℝ)..1, |Real.cos (t * x) - Real.cos (t * y)|) ≤
      ∫ _t in (0 : ℝ)..1, |x - y| := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (((Real.continuous_cos.comp (continuous_id.mul continuous_const)).sub
        (Real.continuous_cos.comp (continuous_id.mul continuous_const))).abs.intervalIntegrable 0 1)
      intervalIntegrable_const fun t ht => ?_
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  simpa using hle

lemma two_div_pi_le_sinc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    2 / Real.pi ≤ Real.sinc x := by
  rcases hx0.eq_or_lt with rfl | hpos
  · rw [Real.sinc_zero, div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  · rw [Real.sinc_of_ne_zero hpos.ne', le_div_iff₀ hpos]
    exact Real.mul_le_sin hx0 hx1

/-- Unbranched geodesic interpolation coefficient `θ sinc(θ β) / sinc β = sin(θ β) / sin β`. -/
def arcCoeff (θ β : ℝ) : ℝ := θ * Real.sinc (θ * β) / Real.sinc β

lemma arcCoeff_zero_left (β : ℝ) : arcCoeff 0 β = 0 := by
  simp [arcCoeff]

lemma arcCoeff_one_left (β : ℝ) (hβ : |β| < Real.pi) : arcCoeff 1 β = 1 := by
  unfold arcCoeff
  rw [one_mul, one_mul, div_self (Real.sinc_pos hβ).ne']

lemma arcCoeff_zero_right (θ : ℝ) : arcCoeff θ 0 = θ := by
  simp [arcCoeff]

lemma arcCoeff_mul_sin (θ : ℝ) {β : ℝ} (hβ : β ≠ 0) (hsin : Real.sin β ≠ 0) :
    arcCoeff θ β * Real.sin β = Real.sin (θ * β) := by
  unfold arcCoeff
  by_cases hθ : θ = 0
  · subst hθ; simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hθ hβ), Real.sinc_of_ne_zero hβ]
    field_simp [hθ, hβ, hsin]

lemma arcCoeff_mem_Icc {θ β : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ Real.pi / 2) :
    arcCoeff θ β ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hβ0.eq_or_lt with rfl | hβpos
  · simpa [arcCoeff_zero_right] using hθ
  · have hsin_pos : 0 < Real.sin β :=
      Real.sin_pos_of_pos_of_lt_pi hβpos (by linarith [Real.pi_pos])
    have hmul := arcCoeff_mul_sin θ hβpos.ne' hsin_pos.ne'
    have hθβ0 : 0 ≤ θ * β := mul_nonneg hθ.1 hβ0
    have hθβ1 : θ * β ≤ β := mul_le_of_le_one_left hβ0 hθ.2
    have hsin0 : 0 ≤ Real.sin (θ * β) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθβ0 (by linarith [Real.pi_pos])
    have hsin_le : Real.sin (θ * β) ≤ Real.sin β :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hβ1 hθβ1
    constructor
    · exact nonneg_of_mul_nonneg_left (by linarith) hsin_pos
    · exact le_of_mul_le_mul_right (by linarith) hsin_pos

lemma abs_arcCoeff_sub_le {θ β₁ β₂ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (h₁0 : 0 ≤ β₁) (h₁1 : β₁ ≤ Real.pi / 2)
    (h₂0 : 0 ≤ β₂) (h₂1 : β₂ ≤ Real.pi / 2) :
    |arcCoeff θ β₁ - arcCoeff θ β₂| ≤ 8 * |β₁ - β₂| := by
  let f₁ := θ * Real.sinc (θ * β₁)
  let f₂ := θ * Real.sinc (θ * β₂)
  let g₁ := Real.sinc β₁
  let g₂ := Real.sinc β₂
  have hhalf_le : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
    linarith [Real.pi_lt_four]
  have hg₁ : 1 / 2 ≤ g₁ := hhalf_le.trans (two_div_pi_le_sinc h₁0 h₁1)
  have hg₂ : 1 / 2 ≤ g₂ := hhalf_le.trans (two_div_pi_le_sinc h₂0 h₂1)
  have hg₁_pos : 0 < g₁ := by linarith
  have hg₂_pos : 0 < g₂ := by linarith
  have hg₂_le1 : g₂ ≤ 1 := Real.sinc_le_one β₂
  have hf_diff : |f₁ - f₂| ≤ |β₁ - β₂| := by
    dsimp [f₁, f₂]
    rw [← mul_sub, abs_mul, abs_of_nonneg hθ.1]
    refine (mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans ?_
    refine (abs_sinc_sub_sinc_le _ _).trans ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg hθ.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hθ.2
  have hg_diff : |g₁ - g₂| ≤ |β₁ - β₂| := abs_sinc_sub_sinc_le β₁ β₂
  have hprod : (1 / 4 : ℝ) ≤ g₁ * g₂ := by nlinarith
  change |f₁ / g₁ - f₂ / g₂| ≤ _
  rw [div_sub_div _ _ hg₁_pos.ne' hg₂_pos.ne', abs_div, abs_of_pos (mul_pos hg₁_pos hg₂_pos)]
  refine (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num : (0 : ℝ) < 1 / 4) hprod).trans ?_
  have hf₂_abs : |f₂| ≤ 1 := by
    dsimp [f₂]; rw [abs_mul, abs_of_nonneg hθ.1]
    exact (mul_le_of_le_one_right hθ.1 (Real.abs_sinc_le_one _)).trans hθ.2
  have hnum : |f₁ * g₂ - g₁ * f₂| ≤ 2 * |β₁ - β₂| := by
    calc |f₁ * g₂ - g₁ * f₂|
        = |(f₁ - f₂) * g₂ + f₂ * (g₂ - g₁)| := by ring_nf
      _ ≤ |(f₁ - f₂) * g₂| + |f₂ * (g₂ - g₁)| := abs_add_le _ _
      _ = |f₁ - f₂| * g₂ + |f₂| * |g₁ - g₂| := by
          rw [abs_mul, abs_mul, abs_of_pos hg₂_pos, abs_sub_comm g₂ g₁]
      _ ≤ |β₁ - β₂| * 1 + 1 * |β₁ - β₂| := by gcongr
      _ = 2 * |β₁ - β₂| := by ring
  linarith

/-- Squared norm of `blochProj y *ᵥ χ₀` in terms of `|y + blochVec χ₀|²`. -/
lemma sq2_blochProj_eq_quarter_add {χ₀ : Spinor} {y : Fin 3 → ℝ}
    (hχ₀ : sq2 χ₀ = 1) (hy : vecNormSq y = 1) :
    sq2 (blochProj y *ᵥ χ₀) = (1 / 4 : ℝ) * vecNormSq (y + blochVec χ₀) := by
  have hp : vecNormSq (blochVec χ₀) = 1 := by
    unfold vecNormSq; rw [blochVec_norm_sq, hχ₀, one_pow]
  rw [sq2_blochProj_mulVec hy χ₀, hχ₀]
  unfold vecNormSq at hy hp ⊢
  simp only [Pi.add_apply, Fin.sum_univ_three] at hy hp ⊢
  linarith

/-- Generalized normalization and Bloch-vector properties of `projLift χ₀ y` whenever `y ≠ -p`. -/
lemma projLift_sq2_of_add_pos {χ₀ : Spinor} {y : Fin 3 → ℝ}
    (hχ₀ : sq2 χ₀ = 1) (hy : vecNormSq y = 1) (hadd : 0 < vecNorm (y + blochVec χ₀)) :
    sq2 (projLift χ₀ y) = 1 := by
  have hpos : 0 < sq2 (blochProj y *ᵥ χ₀) := by
    rw [sq2_blochProj_eq_quarter_add hχ₀ hy, ← sq_vecNorm]
    positivity
  exact normSpinor_sq2 hpos

lemma projLift_blochVec_of_add_pos {χ₀ : Spinor} {y : Fin 3 → ℝ}
    (hχ₀ : sq2 χ₀ = 1) (hy : vecNormSq y = 1) (hadd : 0 < vecNorm (y + blochVec χ₀)) :
    blochVec (projLift χ₀ y) = y := by
  have hpos : 0 < sq2 (blochProj y *ᵥ χ₀) := by
    rw [sq2_blochProj_eq_quarter_add hχ₀ hy, ← sq_vecNorm]
    positivity
  funext a
  unfold projLift normSpinor
  rw [blochVec_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt hpos.le, blochVec_blochProj_mulVec hy χ₀ a,
    inv_mul_cancel_left₀ hpos.ne']

lemma ip_base_projLift {χ₀ : Spinor} {y : Fin 3 → ℝ}
    (hχ₀ : sq2 χ₀ = 1) (hy : vecNormSq y = 1) (hadd : 0 < vecNorm (y + blochVec χ₀)) :
    ip χ₀ (projLift χ₀ y) = ((vecNorm (y + blochVec χ₀) / 2 : ℝ) : ℂ) := by
  let u : Spinor := blochProj y *ᵥ χ₀
  have hu : sq2 u = (vecNorm (y + blochVec χ₀) / 2) ^ 2 := by
    dsimp [u]
    rw [sq2_blochProj_eq_quarter_add hχ₀ hy, ← sq_vecNorm]
    ring
  have hs_pos : 0 < vecNorm (y + blochVec χ₀) / 2 := by positivity
  have hsqrt : Real.sqrt (sq2 u) = vecNorm (y + blochVec χ₀) / 2 := by
    rw [hu, Real.sqrt_sq hs_pos.le]
  have hip_u : ip χ₀ u = (sq2 u : ℂ) := by
    rw [← ip_self_eq_sq2 u]
    symm
    change star (blochProj y *ᵥ χ₀) ⬝ᵥ (blochProj y *ᵥ χ₀) = star χ₀ ⬝ᵥ (blochProj y *ᵥ χ₀)
    rw [Matrix.star_mulVec,
      ← Matrix.dotProduct_mulVec (star χ₀) (blochProj y)ᴴ (blochProj y *ᵥ χ₀),
      Matrix.mulVec_mulVec, blochProj_conjTranspose, blochProj_mul_self hy]
  unfold projLift normSpinor
  change ip χ₀ ((((Real.sqrt (sq2 u))⁻¹ : ℝ) : ℂ) • u) = _
  have hlin : ip χ₀ ((((Real.sqrt (sq2 u))⁻¹ : ℝ) : ℂ) • u) =
      (((Real.sqrt (sq2 u))⁻¹ : ℝ) : ℂ) * ip χ₀ u := by
    simp [ip, dotProduct, Fin.sum_univ_two]
    ring
  rw [hlin, hip_u, hsqrt, hu]
  push_cast
  field_simp [hs_pos.ne']

lemma sq2_projLift_sub_le_of_add_pos {χ₀ : Spinor} {y₁ y₂ : Fin 3 → ℝ}
    (hχ₀ : sq2 χ₀ = 1) (hy₁ : vecNormSq y₁ = 1) (hy₂ : vecNormSq y₂ = 1)
    (ha₁ : 0 < vecNorm (y₁ + blochVec χ₀)) (ha₂ : 0 < vecNorm (y₂ + blochVec χ₀)) :
    sq2 (projLift χ₀ y₁ - projLift χ₀ y₂) ≤
      vecNormSq (y₁ - y₂) / (vecNorm (y₁ + blochVec χ₀) * vecNorm (y₂ + blochVec χ₀)) := by
  let u₁ : Spinor := blochProj y₁ *ᵥ χ₀
  let u₂ : Spinor := blochProj y₂ *ᵥ χ₀
  have hu₁ : sq2 u₁ = (vecNorm (y₁ + blochVec χ₀) / 2) ^ 2 := by
    dsimp [u₁]; rw [sq2_blochProj_eq_quarter_add hχ₀ hy₁, ← sq_vecNorm]; ring
  have hu₂ : sq2 u₂ = (vecNorm (y₂ + blochVec χ₀) / 2) ^ 2 := by
    dsimp [u₂]; rw [sq2_blochProj_eq_quarter_add hχ₀ hy₂, ← sq_vecNorm]; ring
  have hu₁_pos : 0 < sq2 u₁ := by rw [hu₁]; positivity
  have hu₂_pos : 0 < sq2 u₂ := by rw [hu₂]; positivity
  have hnorm := sq2_normSpinor_sub_le hu₁_pos hu₂_pos
  have hdiff : sq2 (u₁ - u₂) = (1 / 4 : ℝ) * vecNormSq (y₁ - y₂) := by
    dsimp [u₁, u₂, vecNormSq]
    rw [sq2_blochProj_sub_mulVec, hχ₀, mul_one]
  have hs₁ : Real.sqrt (sq2 u₁) = vecNorm (y₁ + blochVec χ₀) / 2 := by
    rw [hu₁, Real.sqrt_sq (by positivity)]
  have hs₂ : Real.sqrt (sq2 u₂) = vecNorm (y₂ + blochVec χ₀) / 2 := by
    rw [hu₂, Real.sqrt_sq (by positivity)]
  calc sq2 (projLift χ₀ y₁ - projLift χ₀ y₂)
      ≤ sq2 (u₁ - u₂) / (Real.sqrt (sq2 u₁) * Real.sqrt (sq2 u₂)) := hnorm
    _ = vecNormSq (y₁ - y₂) / (vecNorm (y₁ + blochVec χ₀) * vecNorm (y₂ + blochVec χ₀)) := by
        rw [hdiff, hs₁, hs₂]
        field_simp [ha₁.ne', ha₂.ne']
        ring

/-- Positive-hemisphere spinor geodesic from `χ₀` (`blochVec χ₀ = p`) to `projLift χ₀ y` at
fraction `θ ∈ [0, 1]`. -/
def turnSpinor (χ₀ : Spinor) (y : Fin 3 → ℝ) (θ : ℝ) : Spinor :=
  if vecNorm (y + blochVec χ₀) ≤ 0 then χ₀
  else
    ((arcCoeff (1 - θ) (Real.arccos (vecNorm (y + blochVec χ₀) / 2)) : ℝ) : ℂ) • χ₀ +
      ((arcCoeff θ (Real.arccos (vecNorm (y + blochVec χ₀) / 2)) : ℝ) : ℂ) • projLift χ₀ y

/-- Shortest-arc direction `y_θ ∈ S²` from `p = blochVec χ₀` to `y` at fraction `θ ∈ [0, 1]`. -/
def turnArc (χ₀ : Spinor) (y : Fin 3 → ℝ) (θ : ℝ) : Fin 3 → ℝ :=
  blochVec (turnSpinor χ₀ y θ)

lemma ip_re_comm (u v : Spinor) : (ip u v).re = (ip v u).re := by
  simp [ip, dotProduct, Fin.sum_univ_two, mul_comm]

lemma sq2_real_add (a b : ℝ) (u v : Spinor) :
    sq2 ((a : ℂ) • u + (b : ℂ) • v) =
      a ^ 2 * sq2 u + b ^ 2 * sq2 v + 2 * a * b * (ip u v).re := by
  have h := sq2_real_sub a (-b) u v
  have heq : (a : ℂ) • u + (b : ℂ) • v = (a : ℂ) • u - ((-b : ℝ) : ℂ) • v := by
    funext i; simp
  rw [heq, h, ip_re_comm v u]
  ring

lemma vecNorm_add_le_two {χ₀ : Spinor} {y : Fin 3 → ℝ}
    (hχ₀ : sq2 χ₀ = 1) (hy : vecNormSq y = 1) :
    vecNorm (y + blochVec χ₀) ≤ 2 := by
  have hp : vecNorm (blochVec χ₀) = 1 := by
    unfold vecNorm vecNormSq; rw [blochVec_norm_sq, hχ₀, one_pow, Real.sqrt_one]
  have hy' : vecNorm y = 1 := by
    unfold vecNorm; rw [hy, Real.sqrt_one]
  calc vecNorm (y + blochVec χ₀)
      ≤ vecNorm y + vecNorm (blochVec χ₀) := vecNorm_triangle _ _
    _ = 2 := by rw [hy', hp]; norm_num

lemma arccos_half_add_mem (χ₀ : Spinor) (y : Fin 3 → ℝ) :
    Real.arccos (vecNorm (y + blochVec χ₀) / 2) ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
  have hnn := vecNorm_nonneg (y + blochVec χ₀)
  exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (by linarith)⟩

lemma cos_arccos_half_add {χ₀ : Spinor} {y : Fin 3 → ℝ}
    (hχ₀ : sq2 χ₀ = 1) (hy : vecNormSq y = 1) :
    Real.cos (Real.arccos (vecNorm (y + blochVec χ₀) / 2)) =
      vecNorm (y + blochVec χ₀) / 2 := by
  have h2 := vecNorm_add_le_two hχ₀ hy
  exact Real.cos_arccos (by linarith [vecNorm_nonneg (y + blochVec χ₀)]) (by linarith)

theorem turnSpinor_sq2 {χ₀ : Spinor} {y : Fin 3 → ℝ}
    (hχ₀ : sq2 χ₀ = 1) (hy : vecNormSq y = 1) (θ : ℝ) :
    sq2 (turnSpinor χ₀ y θ) = 1 := by
  unfold turnSpinor
  split_ifs with hle
  · exact hχ₀
  · have hpos : 0 < vecNorm (y + blochVec χ₀) := not_le.mp hle
    have hβ := arccos_half_add_mem χ₀ y
    have hcos_eq := cos_arccos_half_add hχ₀ hy
    set χ₁ := projLift χ₀ y
    set β := Real.arccos (vecNorm (y + blochVec χ₀) / 2)
    have hχ₁ : sq2 χ₁ = 1 := projLift_sq2_of_add_pos hχ₀ hy hpos
    have hip : (ip χ₀ χ₁).re = Real.cos β := by
      rw [show χ₁ = projLift χ₀ y from rfl, ip_base_projLift hχ₀ hy hpos,
        Complex.ofReal_re, hcos_eq]
    rw [sq2_real_add, hχ₀, hχ₁, hip, mul_one, mul_one]
    rcases hβ.1.eq_or_lt with hβ0 | hβpos
    · rw [← hβ0, arcCoeff_zero_right, arcCoeff_zero_right, Real.cos_zero]
      ring
    · have hsin_pos : 0 < Real.sin β :=
        Real.sin_pos_of_pos_of_lt_pi hβpos (by linarith [Real.pi_pos, hβ.2])
      have hsin_ne : Real.sin β ≠ 0 := hsin_pos.ne'
      have h1 := arcCoeff_mul_sin (1 - θ) hβpos.ne' hsin_ne
      have h2 := arcCoeff_mul_sin θ hβpos.ne' hsin_ne
      have htrig : Real.sin ((1 - θ) * β) =
          Real.sin β * Real.cos (θ * β) - Real.cos β * Real.sin (θ * β) := by
        have : (1 - θ) * β = β - θ * β := by ring
        rw [this, Real.sin_sub]
      apply mul_right_cancel₀ (pow_ne_zero 2 hsin_ne)
      calc ((arcCoeff (1 - θ) β) ^ 2 + (arcCoeff θ β) ^ 2 +
            2 * arcCoeff (1 - θ) β * arcCoeff θ β * Real.cos β) * (Real.sin β) ^ 2
          = (arcCoeff (1 - θ) β * Real.sin β) ^ 2 +
              (arcCoeff θ β * Real.sin β) ^ 2 +
              2 * (arcCoeff (1 - θ) β * Real.sin β) *
                (arcCoeff θ β * Real.sin β) * Real.cos β := by ring
        _ = (Real.sin β) ^ 2 * ((Real.sin (θ * β)) ^ 2 + (Real.cos (θ * β)) ^ 2) := by
            rw [h1, h2, htrig]
            linear_combination (Real.sin (θ * β)) ^ 2 * (Real.sin_sq_add_cos_sq β).symm
        _ = 1 * (Real.sin β) ^ 2 := by rw [Real.sin_sq_add_cos_sq]; ring

theorem turnArc_normSq {χ₀ : Spinor} {y : Fin 3 → ℝ}
    (hχ₀ : sq2 χ₀ = 1) (hy : vecNormSq y = 1) (θ : ℝ) :
    vecNormSq (turnArc χ₀ y θ) = 1 := by
  unfold turnArc vecNormSq
  rw [blochVec_norm_sq, turnSpinor_sq2 hχ₀ hy θ, one_pow]

theorem turnArc_zero {χ₀ : Spinor} {y : Fin 3 → ℝ}
    (_hχ₀ : sq2 χ₀ = 1) (_hy : vecNormSq y = 1) :
    turnArc χ₀ y 0 = blochVec χ₀ := by
  unfold turnArc turnSpinor
  split_ifs with hle
  · rfl
  · have hβ := arccos_half_add_mem χ₀ y
    have hlt : |Real.arccos (vecNorm (y + blochVec χ₀) / 2)| < Real.pi := by
      rw [abs_of_nonneg hβ.1]; linarith [Real.pi_pos, hβ.2]
    rw [sub_zero, arcCoeff_one_left _ hlt, arcCoeff_zero_left]
    simp

theorem turnArc_one {χ₀ : Spinor} {y : Fin 3 → ℝ}
    (hχ₀ : sq2 χ₀ = 1) (hy : vecNormSq y = 1)
    (hadd : 0 < vecNorm (y + blochVec χ₀)) :
    turnArc χ₀ y 1 = y := by
  unfold turnArc turnSpinor
  rw [ite_eq_right (not_le.mpr hadd)]
  have hβ := arccos_half_add_mem χ₀ y
  have hlt : |Real.arccos (vecNorm (y + blochVec χ₀) / 2)| < Real.pi := by
    rw [abs_of_nonneg hβ.1]; linarith [Real.pi_pos, hβ.2]
  rw [sub_self, arcCoeff_zero_left, arcCoeff_one_left _ hlt]
  simpa using projLift_blochVec_of_add_pos hχ₀ hy hadd

/-- Exact great-circle speed bound: varying `θ₁, θ₂` at fixed `y` moves `turnArc` by at most
`π |θ₁ - θ₂|`. -/
theorem turnArc_lipschitz_theta {χ₀ : Spinor} {y : Fin 3 → ℝ}
    (hχ₀ : sq2 χ₀ = 1) (hy : vecNormSq y = 1) (θ₁ θ₂ : ℝ) :
    vecNorm (turnArc χ₀ y θ₁ - turnArc χ₀ y θ₂) ≤ Real.pi * |θ₁ - θ₂| := by
  have hu₁ := turnSpinor_sq2 hχ₀ hy θ₁
  have hu₂ := turnSpinor_sq2 hχ₀ hy θ₂
  refine (vecNorm_blochVec_sub_le hu₁ hu₂).trans ?_
  have hsq : sq2 (turnSpinor χ₀ y θ₁ - turnSpinor χ₀ y θ₂) ≤
      (Real.pi / 2) ^ 2 * (θ₁ - θ₂) ^ 2 := by
    rw [sq2_sub_eq, hu₁, hu₂]
    unfold turnSpinor
    split_ifs with hle
    · rw [(sq2_eq_one_iff_ip χ₀).mp hχ₀, Complex.one_re]
      have : (1 : ℝ) + 1 - 2 * 1 = 0 := by norm_num
      rw [this]; positivity
    · have hpos : 0 < vecNorm (y + blochVec χ₀) := not_le.mp hle
      have hβ := arccos_half_add_mem χ₀ y
      have hcos_eq0 := cos_arccos_half_add hχ₀ hy
      set χ₁ := projLift χ₀ y
      set β := Real.arccos (vecNorm (y + blochVec χ₀) / 2)
      have hχ₁ : sq2 χ₁ = 1 := projLift_sq2_of_add_pos hχ₀ hy hpos
      have hip0 : ip χ₀ χ₀ = 1 := (sq2_eq_one_iff_ip χ₀).mp hχ₀
      have hip1 : ip χ₁ χ₁ = 1 := (sq2_eq_one_iff_ip χ₁).mp hχ₁
      have hip01 : ip χ₀ χ₁ = ((Real.cos β : ℝ) : ℂ) := by
        rw [show χ₁ = projLift χ₀ y from rfl, ip_base_projLift hχ₀ hy hpos, hcos_eq0]
      have hip10 : ip χ₁ χ₀ = ((Real.cos β : ℝ) : ℂ) := by
        have h : ip χ₁ χ₀ = star (ip χ₀ χ₁) := by
          simp [ip, dotProduct, Fin.sum_univ_two, mul_comm]
        rw [h, hip01, RCLike.star_def, Complex.conj_ofReal]
      set a₁ := arcCoeff (1 - θ₁) β
      set b₁ := arcCoeff θ₁ β
      set a₂ := arcCoeff (1 - θ₂) β
      set b₂ := arcCoeff θ₂ β
      have hexp : (ip (((a₂ : ℂ) • χ₀ + (b₂ : ℂ) • χ₁))
          (((a₁ : ℂ) • χ₀ + (b₁ : ℂ) • χ₁))).re =
          a₂ * a₁ + b₂ * b₁ + (a₂ * b₁ + b₂ * a₁) * Real.cos β := by
        have hc : ip (((a₂ : ℂ) • χ₀ + (b₂ : ℂ) • χ₁))
            (((a₁ : ℂ) • χ₀ + (b₁ : ℂ) • χ₁)) =
            (((a₂ * a₁ + b₂ * b₁ + (a₂ * b₁ + b₂ * a₁) * Real.cos β : ℝ)) : ℂ) := by
          calc ip (((a₂ : ℂ) • χ₀ + (b₂ : ℂ) • χ₁))
                (((a₁ : ℂ) • χ₀ + (b₁ : ℂ) • χ₁))
              = (a₂ : ℂ) * (a₁ : ℂ) * ip χ₀ χ₀ + (b₂ : ℂ) * (b₁ : ℂ) * ip χ₁ χ₁ +
                  ((a₂ : ℂ) * (b₁ : ℂ) * ip χ₀ χ₁ + (b₂ : ℂ) * (a₁ : ℂ) * ip χ₁ χ₀) := by
                simp [ip, dotProduct, Fin.sum_univ_two, Complex.conj_ofReal]; ring
            _ = (((a₂ * a₁ + b₂ * b₁ + (a₂ * b₁ + b₂ * a₁) * Real.cos β : ℝ)) : ℂ) := by
                rw [hip0, hip1, hip01, hip10]; push_cast; ring
        rw [hc, Complex.ofReal_re]
      rw [hexp]
      have hcos_eq : a₂ * a₁ + b₂ * b₁ + (a₂ * b₁ + b₂ * a₁) * Real.cos β =
          Real.cos ((θ₁ - θ₂) * β) := by
        rcases hβ.1.eq_or_lt with hβ0 | hβpos
        · have hb0 : β = 0 := hβ0.symm
          have ha₁0 : a₁ = 1 - θ₁ := by dsimp [a₁]; rw [hb0, arcCoeff_zero_right]
          have hb₁0 : b₁ = θ₁ := by dsimp [b₁]; rw [hb0, arcCoeff_zero_right]
          have ha₂0 : a₂ = 1 - θ₂ := by dsimp [a₂]; rw [hb0, arcCoeff_zero_right]
          have hb₂0 : b₂ = θ₂ := by dsimp [b₂]; rw [hb0, arcCoeff_zero_right]
          rw [ha₁0, hb₁0, ha₂0, hb₂0, hb0, mul_zero, Real.cos_zero]
          ring
        · have hsin_pos : 0 < Real.sin β :=
            Real.sin_pos_of_pos_of_lt_pi hβpos (by linarith [Real.pi_pos, hβ.2])
          have hsin_ne : Real.sin β ≠ 0 := hsin_pos.ne'
          have ha₁s : a₁ * Real.sin β = Real.sin ((1 - θ₁) * β) :=
            arcCoeff_mul_sin (1 - θ₁) hβpos.ne' hsin_ne
          have hb₁s : b₁ * Real.sin β = Real.sin (θ₁ * β) :=
            arcCoeff_mul_sin θ₁ hβpos.ne' hsin_ne
          have ha₂s : a₂ * Real.sin β = Real.sin ((1 - θ₂) * β) :=
            arcCoeff_mul_sin (1 - θ₂) hβpos.ne' hsin_ne
          have hb₂s : b₂ * Real.sin β = Real.sin (θ₂ * β) :=
            arcCoeff_mul_sin θ₂ hβpos.ne' hsin_ne
          have ht₁ : Real.sin ((1 - θ₁) * β) =
              Real.sin β * Real.cos (θ₁ * β) - Real.cos β * Real.sin (θ₁ * β) := by
            have : (1 - θ₁) * β = β - θ₁ * β := by ring
            rw [this, Real.sin_sub]
          have ht₂ : Real.sin ((1 - θ₂) * β) =
              Real.sin β * Real.cos (θ₂ * β) - Real.cos β * Real.sin (θ₂ * β) := by
            have : (1 - θ₂) * β = β - θ₂ * β := by ring
            rw [this, Real.sin_sub]
          apply mul_right_cancel₀ (pow_ne_zero 2 hsin_ne)
          calc (a₂ * a₁ + b₂ * b₁ + (a₂ * b₁ + b₂ * a₁) * Real.cos β) * (Real.sin β) ^ 2
              = (a₂ * Real.sin β) * (a₁ * Real.sin β) +
                  (b₂ * Real.sin β) * (b₁ * Real.sin β) +
                  ((a₂ * Real.sin β) * (b₁ * Real.sin β) +
                    (b₂ * Real.sin β) * (a₁ * Real.sin β)) * Real.cos β := by ring
            _ = (Real.cos (θ₁ * β) * Real.cos (θ₂ * β) +
                  Real.sin (θ₁ * β) * Real.sin (θ₂ * β)) * (Real.sin β) ^ 2 := by
                rw [ha₁s, hb₁s, ha₂s, hb₂s, ht₁, ht₂]
                linear_combination
                  Real.sin (θ₁ * β) * Real.sin (θ₂ * β) * (Real.sin_sq_add_cos_sq β).symm
            _ = Real.cos ((θ₁ - θ₂) * β) * (Real.sin β) ^ 2 := by
                rw [← Real.cos_sub]
                congr 2; ring
      rw [hcos_eq]
      have h1 := Real.one_sub_sq_div_two_le_cos (x := (θ₁ - θ₂) * β)
      have h2 : ((θ₁ - θ₂) * β) ^ 2 ≤ (Real.pi / 2) ^ 2 * (θ₁ - θ₂) ^ 2 := by
        rw [mul_pow, mul_comm ((θ₁ - θ₂) ^ 2)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hβ.1 hβ.2 2) (sq_nonneg _)
      linarith
  calc 2 * Real.sqrt (sq2 (turnSpinor χ₀ y θ₁ - turnSpinor χ₀ y θ₂))
      ≤ 2 * Real.sqrt ((Real.pi / 2) ^ 2 * (θ₁ - θ₂) ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) zero_le_two
    _ = Real.pi * |θ₁ - θ₂| := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_sq_eq_abs]
        ring

/-- Cauchy-Schwarz inequality `|(ip u v).re| ≤ √(sq2 u) √(sq2 v)` on `ℂ²`. -/
lemma abs_ip_re_le_sqrt_sq2 (u v : Spinor) :
    |(ip u v).re| ≤ Real.sqrt (sq2 u) * Real.sqrt (sq2 v) := by
  have hsq : ∀ w : Spinor, sq2 w =
      ((w 0).re ^ 2 + (w 0).im ^ 2) + ((w 1).re ^ 2 + (w 1).im ^ 2) := fun w => by
    simp only [sq2, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]; ring
  have hre : (ip u v).re =
      (u 0).re * (v 0).re + (u 0).im * (v 0).im +
        (u 1).re * (v 1).re + (u 1).im * (v 1).im := by
    simp [ip, dotProduct, Fin.sum_univ_two]
    ring
  have hlag : sq2 u * sq2 v - ((ip u v).re) ^ 2 =
      ((u 0).re * (v 0).im - (u 0).im * (v 0).re) ^ 2 +
      ((u 0).re * (v 1).re - (u 1).re * (v 0).re) ^ 2 +
      ((u 0).re * (v 1).im - (u 1).im * (v 0).re) ^ 2 +
      ((u 0).im * (v 1).re - (u 1).re * (v 0).im) ^ 2 +
      ((u 0).im * (v 1).im - (u 1).im * (v 0).im) ^ 2 +
      ((u 1).re * (v 1).im - (u 1).im * (v 1).re) ^ 2 := by
    rw [hsq u, hsq v, hre]
    ring
  have hle : ((ip u v).re) ^ 2 ≤ sq2 u * sq2 v := by
    have : 0 ≤ sq2 u * sq2 v - ((ip u v).re) ^ 2 := by rw [hlag]; positivity
    linarith
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by unfold sq2; positivity)]
  exact Real.sqrt_le_sqrt hle

lemma sqrt_sq2_add_le (u v : Spinor) :
    Real.sqrt (sq2 (u + v)) ≤ Real.sqrt (sq2 u) + Real.sqrt (sq2 v) := by
  have hnn : 0 ≤ Real.sqrt (sq2 u) + Real.sqrt (sq2 v) := by positivity
  rw [← Real.sqrt_sq hnn]
  apply Real.sqrt_le_sqrt
  have h1 := sq2_real_add 1 1 u v
  simp only [Complex.ofReal_one, one_smul, one_pow, one_mul] at h1
  have hcs := (le_abs_self _).trans (abs_ip_re_le_sqrt_sq2 u v)
  have hsu : (Real.sqrt (sq2 u)) ^ 2 = sq2 u := Real.sq_sqrt (by unfold sq2; positivity)
  have hsv : (Real.sqrt (sq2 v)) ^ 2 = sq2 v := Real.sq_sqrt (by unfold sq2; positivity)
  linarith

/-- Angular difference bound `|arccos c₁ - arccos c₂| ≤ (π / 2) ‖χ₁ - χ₂‖` for spinors on the
real positive hemisphere around `χ₀`. -/
lemma abs_arccos_sub_le_spinor {χ₀ χ₁ χ₂ : Spinor}
    (h₀ : sq2 χ₀ = 1) (h₁ : sq2 χ₁ = 1) (h₂ : sq2 χ₂ = 1)
    {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Set.Icc (0 : ℝ) 1) (hc₂ : c₂ ∈ Set.Icc (0 : ℝ) 1)
    (hip₁ : ip χ₀ χ₁ = (c₁ : ℂ)) (hip₂ : ip χ₀ χ₂ = (c₂ : ℂ)) :
    |Real.arccos c₁ - Real.arccos c₂| ≤
      (Real.pi / 2) * Real.sqrt (sq2 (χ₁ - χ₂)) := by
  set β₁ := Real.arccos c₁
  set β₂ := Real.arccos c₂
  have hβ₁ : β₁ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr hc₁.1⟩
  have hβ₂ : β₂ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr hc₂.1⟩
  have hcos₁ : Real.cos β₁ = c₁ := Real.cos_arccos (by linarith [hc₁.1]) hc₁.2
  have hcos₂ : Real.cos β₂ = c₂ := Real.cos_arccos (by linarith [hc₂.1]) hc₂.2
  let u₁ : Spinor := χ₁ - (c₁ : ℂ) • χ₀
  let u₂ : Spinor := χ₂ - (c₂ : ℂ) • χ₀
  have hu₁ : sq2 u₁ = (Real.sin β₁) ^ 2 := by
    have heq : u₁ = ((1 : ℝ) : ℂ) • χ₁ - (c₁ : ℂ) • χ₀ := by dsimp [u₁]; simp
    rw [heq, sq2_real_sub 1 c₁ χ₁ χ₀]
    have hre : (ip χ₀ χ₁).re = c₁ := by rw [hip₁, Complex.ofReal_re]
    rw [h₁, h₀, hre, ← hcos₁]
    linarith [Real.sin_sq_add_cos_sq β₁]
  have hu₂ : sq2 u₂ = (Real.sin β₂) ^ 2 := by
    have heq : u₂ = ((1 : ℝ) : ℂ) • χ₂ - (c₂ : ℂ) • χ₀ := by dsimp [u₂]; simp
    rw [heq, sq2_real_sub 1 c₂ χ₂ χ₀]
    have hre : (ip χ₀ χ₂).re = c₂ := by rw [hip₂, Complex.ofReal_re]
    rw [h₂, h₀, hre, ← hcos₂]
    linarith [Real.sin_sq_add_cos_sq β₂]
  have horth : (ip χ₀ (u₁ - u₂)).re = 0 := by
    have hc : ip χ₀ (u₁ - u₂) = ip χ₀ χ₁ - ip χ₀ χ₂ - ((c₁ - c₂ : ℝ) : ℂ) * ip χ₀ χ₀ := by
      dsimp [u₁, u₂]
      simp [ip, dotProduct, Fin.sum_univ_two]
      ring
    rw [hc, hip₁, hip₂, (sq2_eq_one_iff_ip χ₀).mp h₀]
    push_cast; ring_nf; simp
  have hdecomp : sq2 (χ₁ - χ₂) = (c₁ - c₂) ^ 2 + sq2 (u₁ - u₂) := by
    have heq : χ₁ - χ₂ = ((1 : ℝ) : ℂ) • (u₁ - u₂) - ((-(c₁ - c₂) : ℝ) : ℂ) • χ₀ := by
      dsimp [u₁, u₂]; funext i; simp; ring
    rw [heq, sq2_real_sub 1 (-(c₁ - c₂)) (u₁ - u₂) χ₀, h₀, horth]
    ring
  have hsin₁ : 0 ≤ Real.sin β₁ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hβ₁.1 (by linarith [Real.pi_pos, hβ₁.2])
  have hsin₂ : 0 ≤ Real.sin β₂ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hβ₂.1 (by linarith [Real.pi_pos, hβ₂.2])
  have hcs_u : (ip u₂ u₁).re ≤ Real.sin β₁ * Real.sin β₂ := by
    have h := (le_abs_self _).trans (abs_ip_re_le_sqrt_sq2 u₂ u₁)
    rwa [hu₁, hu₂, Real.sqrt_sq hsin₁, Real.sqrt_sq hsin₂, mul_comm (Real.sin β₂)] at h
  have hu_diff : (Real.sin β₁ - Real.sin β₂) ^ 2 ≤ sq2 (u₁ - u₂) := by
    rw [sq2_sub_eq, hu₁, hu₂]
    linarith
  have hchord : 4 * (Real.sin ((β₁ - β₂) / 2)) ^ 2 ≤ sq2 (χ₁ - χ₂) := by
    set γ := (β₁ - β₂) / 2
    have htrig : (Real.cos β₁ - Real.cos β₂) ^ 2 + (Real.sin β₁ - Real.sin β₂) ^ 2 =
        4 * (Real.sin γ) ^ 2 := by
      have h1 : (Real.cos β₁ - Real.cos β₂) ^ 2 + (Real.sin β₁ - Real.sin β₂) ^ 2 =
          ((Real.sin β₁) ^ 2 + (Real.cos β₁) ^ 2) +
            ((Real.sin β₂) ^ 2 + (Real.cos β₂) ^ 2) -
            2 * (Real.cos β₁ * Real.cos β₂ + Real.sin β₁ * Real.sin β₂) := by ring
      have h2 : β₁ - β₂ = 2 * γ := by dsimp [γ]; ring
      rw [h1, Real.sin_sq_add_cos_sq, Real.sin_sq_add_cos_sq, ← Real.cos_sub, h2,
        Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq γ]
    rw [hdecomp, ← hcos₁, ← hcos₂]
    linarith [hu_diff, htrig]
  have half_le : |(β₁ - β₂) / 2| ≤ Real.pi / 2 := by
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    have hpi := Real.pi_pos
    have hab : |β₁ - β₂| ≤ Real.pi :=
      abs_le.mpr ⟨by linarith [hβ₁.1, hβ₂.2], by linarith [hβ₁.2, hβ₂.1]⟩
    linarith
  have hsin_lo := Real.mul_abs_le_abs_sin half_le
  have hsq_lo : ((2 / Real.pi) * |(β₁ - β₂) / 2|) ^ 2 ≤ (Real.sin ((β₁ - β₂) / 2)) ^ 2 := by
    rw [← sq_abs (Real.sin _)]
    exact pow_le_pow_left₀ (by positivity) hsin_lo 2
  have hβ_sq : (β₁ - β₂) ^ 2 ≤ (Real.pi / 2) ^ 2 * sq2 (χ₁ - χ₂) := by
    have h4 := mul_le_mul_of_nonneg_left hsq_lo (by norm_num : (0 : ℝ) ≤ 4)
    have hsimp : 4 * ((2 / Real.pi) * |(β₁ - β₂) / 2|) ^ 2 =
        (2 / Real.pi) ^ 2 * (β₁ - β₂) ^ 2 := by
      rw [abs_div, show |(2 : ℝ)| = 2 by norm_num, mul_pow, div_pow, div_pow, sq_abs]
      ring
    rw [hsimp] at h4
    have hle := h4.trans hchord
    have hpi_pos := Real.pi_pos
    calc (β₁ - β₂) ^ 2
        = (Real.pi / 2) ^ 2 * ((2 / Real.pi) ^ 2 * (β₁ - β₂) ^ 2) := by
          field_simp [hpi_pos.ne']
      _ ≤ (Real.pi / 2) ^ 2 * sq2 (χ₁ - χ₂) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
  rw [← Real.sqrt_sq_eq_abs]
  calc Real.sqrt ((β₁ - β₂) ^ 2)
      ≤ Real.sqrt ((Real.pi / 2) ^ 2 * sq2 (χ₁ - χ₂)) := Real.sqrt_le_sqrt hβ_sq
    _ = (Real.pi / 2) * Real.sqrt (sq2 (χ₁ - χ₂)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- Lipschitz bound of `turnArc χ₀ y θ` in `y ∈ S² \ {-p}`:
`|y₁_θ - y₂_θ| ≤ 68 |y₁ - y₂| / √(|y₁ + p| |y₂ + p|)`. -/
theorem turnArc_lipschitz_dir {χ₀ : Spinor} {y₁ y₂ : Fin 3 → ℝ} {θ : ℝ}
    (hχ₀ : sq2 χ₀ = 1) (hy₁ : vecNormSq y₁ = 1) (hy₂ : vecNormSq y₂ = 1)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (ha₁ : 0 < vecNorm (y₁ + blochVec χ₀)) (ha₂ : 0 < vecNorm (y₂ + blochVec χ₀)) :
    vecNorm (turnArc χ₀ y₁ θ - turnArc χ₀ y₂ θ) ≤
      68 * vecNorm (y₁ - y₂) /
        Real.sqrt (vecNorm (y₁ + blochVec χ₀) * vecNorm (y₂ + blochVec χ₀)) := by
  have hu₁ := turnSpinor_sq2 hχ₀ hy₁ θ
  have hu₂ := turnSpinor_sq2 hχ₀ hy₂ θ
  refine (vecNorm_blochVec_sub_le hu₁ hu₂).trans ?_
  let χ₁ := projLift χ₀ y₁
  let χ₂ := projLift χ₀ y₂
  let c₁ := vecNorm (y₁ + blochVec χ₀) / 2
  let c₂ := vecNorm (y₂ + blochVec χ₀) / 2
  let β₁ := Real.arccos c₁
  let β₂ := Real.arccos c₂
  have hχ₁ : sq2 χ₁ = 1 := projLift_sq2_of_add_pos hχ₀ hy₁ ha₁
  have hχ₂ : sq2 χ₂ = 1 := projLift_sq2_of_add_pos hχ₀ hy₂ ha₂
  have hc₁ : c₁ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, by have := vecNorm_add_le_two hχ₀ hy₁; dsimp [c₁]; linarith⟩
  have hc₂ : c₂ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, by have := vecNorm_add_le_two hχ₀ hy₂; dsimp [c₂]; linarith⟩
  have hβ₁ : β₁ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := arccos_half_add_mem χ₀ y₁
  have hβ₂ : β₂ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := arccos_half_add_mem χ₀ y₂
  have hβ_diff : |β₁ - β₂| ≤ (Real.pi / 2) * Real.sqrt (sq2 (χ₁ - χ₂)) :=
    abs_arccos_sub_le_spinor hχ₀ hχ₁ hχ₂ hc₁ hc₂
      (ip_base_projLift hχ₀ hy₁ ha₁) (ip_base_projLift hχ₀ hy₂ ha₂)
  have h1θ : 1 - θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have ha_lip := abs_arcCoeff_sub_le hθ hβ₁.1 hβ₁.2 hβ₂.1 hβ₂.2
  have hb_lip := abs_arcCoeff_sub_le h1θ hβ₁.1 hβ₁.2 hβ₂.1 hβ₂.2
  have ha_bd := arcCoeff_mem_Icc hθ hβ₁.1 hβ₁.2
  have hts₁ : turnSpinor χ₀ y₁ θ =
      ((arcCoeff (1 - θ) β₁ : ℝ) : ℂ) • χ₀ + ((arcCoeff θ β₁ : ℝ) : ℂ) • χ₁ := by
    unfold turnSpinor; rw [ite_eq_right (not_le.mpr ha₁)]
  have hts₂ : turnSpinor χ₀ y₂ θ =
      ((arcCoeff (1 - θ) β₂ : ℝ) : ℂ) • χ₀ + ((arcCoeff θ β₂ : ℝ) : ℂ) • χ₂ := by
    unfold turnSpinor; rw [ite_eq_right (not_le.mpr ha₂)]
  have hsplit : turnSpinor χ₀ y₁ θ - turnSpinor χ₀ y₂ θ =
      (((arcCoeff (1 - θ) β₁ - arcCoeff (1 - θ) β₂ : ℝ) : ℂ) • χ₀ +
        ((arcCoeff θ β₁ - arcCoeff θ β₂ : ℝ) : ℂ) • χ₂) +
      ((arcCoeff θ β₁ : ℝ) : ℂ) • (χ₁ - χ₂) := by
    rw [hts₁, hts₂]; funext i; simp; ring
  have hnorm_smul : ∀ (r : ℝ) (w : Spinor),
      Real.sqrt (sq2 ((r : ℂ) • w)) = |r| * Real.sqrt (sq2 w) := fun r w => by
    rw [sq2_smul, Complex.norm_real, Real.norm_eq_abs, Real.sqrt_mul (sq_nonneg |r|),
      Real.sqrt_sq (abs_nonneg r)]
  have hstep1 : Real.sqrt (sq2 (turnSpinor χ₀ y₁ θ - turnSpinor χ₀ y₂ θ)) ≤
      (|arcCoeff (1 - θ) β₁ - arcCoeff (1 - θ) β₂| +
        |arcCoeff θ β₁ - arcCoeff θ β₂|) +
      Real.sqrt (sq2 (χ₁ - χ₂)) := by
    rw [hsplit]
    refine (sqrt_sq2_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (sqrt_sq2_add_le _ _).trans ?_
      rw [hnorm_smul, hnorm_smul, hχ₀, hχ₂, Real.sqrt_one, mul_one, mul_one]
    · rw [hnorm_smul, abs_of_nonneg ha_bd.1]
      exact mul_le_of_le_one_left (Real.sqrt_nonneg _) ha_bd.2
  have hstep2 : Real.sqrt (sq2 (turnSpinor χ₀ y₁ θ - turnSpinor χ₀ y₂ θ)) ≤
      34 * Real.sqrt (sq2 (χ₁ - χ₂)) := by
    have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
    have hnn_s : 0 ≤ Real.sqrt (sq2 (χ₁ - χ₂)) := Real.sqrt_nonneg _
    have hβ2 : |β₁ - β₂| ≤ 2 * Real.sqrt (sq2 (χ₁ - χ₂)) :=
      hβ_diff.trans (mul_le_mul_of_nonneg_right hpi hnn_s)
    linarith [hstep1, ha_lip, hb_lip, hβ2, hnn_s]
  have hproj := sq2_projLift_sub_le_of_add_pos hχ₀ hy₁ hy₂ ha₁ ha₂
  have hsqrt_proj : Real.sqrt (sq2 (χ₁ - χ₂)) ≤
      vecNorm (y₁ - y₂) /
        Real.sqrt (vecNorm (y₁ + blochVec χ₀) * vecNorm (y₂ + blochVec χ₀)) := by
    calc Real.sqrt (sq2 (χ₁ - χ₂))
        ≤ Real.sqrt (vecNormSq (y₁ - y₂) /
            (vecNorm (y₁ + blochVec χ₀) * vecNorm (y₂ + blochVec χ₀))) :=
          Real.sqrt_le_sqrt hproj
      _ = vecNorm (y₁ - y₂) /
            Real.sqrt (vecNorm (y₁ + blochVec χ₀) * vecNorm (y₂ + blochVec χ₀)) := by
          rw [Real.sqrt_div (vecNormSq_nonneg _)]; rfl
  calc 2 * Real.sqrt (sq2 (turnSpinor χ₀ y₁ θ - turnSpinor χ₀ y₂ θ))
      ≤ 2 * (34 * Real.sqrt (sq2 (χ₁ - χ₂))) :=
        mul_le_mul_of_nonneg_left hstep2 zero_le_two
    _ ≤ 68 * (vecNorm (y₁ - y₂) /
          Real.sqrt (vecNorm (y₁ + blochVec χ₀) * vecNorm (y₂ + blochVec χ₀))) := by
        linarith [hsqrt_proj]
    _ = 68 * vecNorm (y₁ - y₂) /
          Real.sqrt (vecNorm (y₁ + blochVec χ₀) * vecNorm (y₂ + blochVec χ₀)) :=
        (mul_div_assoc _ _ _).symm

/-! ## Section 6: Section 13.2 turned spin field `ñ` on the torus -/

/-- One-side turned spin field `ñ` of Section 13.2:
`n'` for `u ≤ 2w`, `(n')_{3 - u/w}` for `2w ≤ u ≤ 3w`, and `p = blochVec χ₀` for `u ≥ 3w`. -/
def turnedDirOne {d : Dim} {L : ℕ} (R w : ℝ) (χ₀ : Spinor) (I : Region d L)
    (n' : Sites d L → Fin 3 → ℝ) (x : Sites d L) : Fin 3 → ℝ :=
  if rescaledDist R I x ≤ 2 * w ∧ vecNorm (n' x + blochVec χ₀) = 0 then n' x
  else turnArc χ₀ (n' x) (ramp01 (3 - rescaledDist R I x / w))

/-- Two-side turned spin field `ñ` on the layer, using `Ψ`'s turning for `u ≤ 3w`, `Φ`'s turning
for `u > 3w` and `u' ≤ 3w`, and `p = blochVec χ₀` where `u > 3w` and `u' > 3w`. -/
def turnedDirTwo {d : Dim} {L : ℕ} (R w : ℝ) (χ₀ : Spinor)
    (I : Region d L) (n₁ : Sites d L → Fin 3 → ℝ)
    (I' : Region d L) (n₂ : Sites d L → Fin 3 → ℝ) (x : Sites d L) : Fin 3 → ℝ :=
  if rescaledDist R I x ≤ 4 * w + 2 then
    turnedDirOne R w χ₀ I n₁ x
  else
    turnedDirOne R w χ₀ I' n₂ x

lemma turnedDirOne_normSq {d : Dim} {L : ℕ} (R w : ℝ) {χ₀ : Spinor} (hχ₀ : sq2 χ₀ = 1)
    (I : Region d L) {n' : Sites d L → Fin 3 → ℝ}
    (hn' : ∀ x, vecNormSq (n' x) = 1) (x : Sites d L) :
    vecNormSq (turnedDirOne R w χ₀ I n' x) = 1 := by
  unfold turnedDirOne
  split_ifs
  · exact hn' x
  · exact turnArc_normSq hχ₀ (hn' x) _

lemma turnedDirTwo_normSq {d : Dim} {L : ℕ} (R w : ℝ) {χ₀ : Spinor} (hχ₀ : sq2 χ₀ = 1)
    (I : Region d L) {n₁ : Sites d L → Fin 3 → ℝ} (hn₁ : ∀ x, vecNormSq (n₁ x) = 1)
    (I' : Region d L) {n₂ : Sites d L → Fin 3 → ℝ} (hn₂ : ∀ x, vecNormSq (n₂ x) = 1)
    (x : Sites d L) :
    vecNormSq (turnedDirTwo R w χ₀ I n₁ I' n₂ x) = 1 := by
  unfold turnedDirTwo
  split_ifs
  · exact turnedDirOne_normSq R w hχ₀ I hn₁ x
  · exact turnedDirOne_normSq R w hχ₀ I' hn₂ x

lemma turnedDirOne_of_le_two_w {d : Dim} {L : ℕ} {R w : ℝ} (hw : 0 < w)
    {χ₀ : Spinor} (hχ₀ : sq2 χ₀ = 1) {I : Region d L}
    {n' : Sites d L → Fin 3 → ℝ} (hn' : ∀ x, vecNormSq (n' x) = 1)
    {x : Sites d L} (hu : rescaledDist R I x ≤ 2 * w) :
    turnedDirOne R w χ₀ I n' x = n' x := by
  unfold turnedDirOne
  split_ifs with h
  · rfl
  · push Not at h
    have hne : vecNorm (n' x + blochVec χ₀) ≠ 0 := h hu
    have hpos : 0 < vecNorm (n' x + blochVec χ₀) :=
      lt_of_le_of_ne (vecNorm_nonneg _) (Ne.symm hne)
    have hge1 : 1 ≤ 3 - rescaledDist R I x / w := by
      have : rescaledDist R I x / w ≤ 2 := (div_le_iff₀ hw).mpr hu
      linarith
    rw [ramp01_of_one_le hge1]
    exact turnArc_one hχ₀ (hn' x) hpos

lemma turnedDirOne_of_three_w_le {d : Dim} {L : ℕ} {R w : ℝ} (hw : 0 < w)
    {χ₀ : Spinor} (hχ₀ : sq2 χ₀ = 1) {I : Region d L}
    {n' : Sites d L → Fin 3 → ℝ} (hn' : ∀ x, vecNormSq (n' x) = 1)
    {x : Sites d L} (hu : 3 * w ≤ rescaledDist R I x) :
    turnedDirOne R w χ₀ I n' x = blochVec χ₀ := by
  unfold turnedDirOne
  rw [ite_eq_right (by intro h; linarith [h.1])]
  have hle0 : 3 - rescaledDist R I x / w ≤ 0 := by
    have : 3 ≤ rescaledDist R I x / w := (le_div_iff₀ hw).mpr hu
    linarith
  rw [ramp01_of_nonpos hle0]
  exact turnArc_zero hχ₀ (hn' x)

/-- Two-point difference bound on `turnedDirOne` when both points have `|n' + p| ≥ δ > 0`. -/
theorem turnedDirOne_diff_le_of_antipodal_gap {d : Dim} {L : ℕ} [NeZero L]
    {R w : ℝ} (hR : 0 < R) (hw : 0 < w)
    {χ₀ : Spinor} (hχ₀ : sq2 χ₀ = 1) (I : Region d L)
    {n' : Sites d L → Fin 3 → ℝ} (hn' : ∀ z, vecNormSq (n' z) = 1)
    {x y : Sites d L} {δ : ℝ} (hδ : 0 < δ)
    (hx : δ ≤ vecNorm (n' x + blochVec χ₀))
    (hy : δ ≤ vecNorm (n' y + blochVec χ₀)) :
    vecNorm (turnedDirOne R w χ₀ I n' x - turnedDirOne R w χ₀ I n' y) ≤
      (Real.pi / w) * ((torusMaxDist x y : ℝ) / R) + (68 / δ) * vecNorm (n' x - n' y) := by
  have hx_pos : 0 < vecNorm (n' x + blochVec χ₀) := hδ.trans_le hx
  have hy_pos : 0 < vecNorm (n' y + blochVec χ₀) := hδ.trans_le hy
  have htx : turnedDirOne R w χ₀ I n' x =
      turnArc χ₀ (n' x) (ramp01 (3 - rescaledDist R I x / w)) := by
    unfold turnedDirOne; rw [ite_eq_right (by intro h; linarith [h.2])]
  have hty : turnedDirOne R w χ₀ I n' y =
      turnArc χ₀ (n' y) (ramp01 (3 - rescaledDist R I y / w)) := by
    unfold turnedDirOne; rw [ite_eq_right (by intro h; linarith [h.2])]
  rw [htx, hty]
  let θx := ramp01 (3 - rescaledDist R I x / w)
  let θy := ramp01 (3 - rescaledDist R I y / w)
  have hsplit : turnArc χ₀ (n' x) θx - turnArc χ₀ (n' y) θy =
      (turnArc χ₀ (n' x) θx - turnArc χ₀ (n' x) θy) +
      (turnArc χ₀ (n' x) θy - turnArc χ₀ (n' y) θy) := by abel
  rw [hsplit]
  refine (vecNorm_triangle _ _).trans (add_le_add ?_ ?_)
  · refine (turnArc_lipschitz_theta hχ₀ (hn' x) θx θy).trans ?_
    have hθ_diff : |θx - θy| ≤ ((torusMaxDist x y : ℝ) / R) / w := by
      dsimp [θx, θy]
      refine (abs_ramp01_sub_le _ _).trans ?_
      have : (3 - rescaledDist R I x / w) - (3 - rescaledDist R I y / w) =
          -(rescaledDist R I x - rescaledDist R I y) / w := by ring
      rw [this, abs_div, abs_neg, abs_of_pos hw]
      exact div_le_div_of_nonneg_right (abs_rescaledDist_sub_le hR I x y) hw.le
    calc Real.pi * |θx - θy|
        ≤ Real.pi * (((torusMaxDist x y : ℝ) / R) / w) :=
          mul_le_mul_of_nonneg_left hθ_diff Real.pi_pos.le
      _ = (Real.pi / w) * ((torusMaxDist x y : ℝ) / R) := by ring
  · refine (turnArc_lipschitz_dir hχ₀ (hn' x) (hn' y) (ramp01_mem_Icc _) hx_pos hy_pos).trans ?_
    have hprod : δ ≤ Real.sqrt (vecNorm (n' x + blochVec χ₀) * vecNorm (n' y + blochVec χ₀)) := by
      rw [← Real.sqrt_sq hδ.le]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hnum_nn : 0 ≤ 68 * vecNorm (n' x - n' y) :=
      mul_nonneg (by norm_num) (vecNorm_nonneg _)
    calc 68 * vecNorm (n' x - n' y) /
          Real.sqrt (vecNorm (n' x + blochVec χ₀) * vecNorm (n' y + blochVec χ₀))
        ≤ 68 * vecNorm (n' x - n' y) / δ :=
          div_le_div_of_nonneg_left hnum_nn hδ hprod
      _ = (68 / δ) * vecNorm (n' x - n' y) := by ring

/-- When one point has `u(y) ≥ 3w` and `|x - y| / R < w`, `turnedDirOne x` is within
`π |x - y| / (w R)` of `p = blochVec χ₀` regardless of `|n'(x) + p|`. -/
theorem turnedDirOne_diff_le_of_three_w {d : Dim} {L : ℕ} [NeZero L]
    {R w : ℝ} (hR : 0 < R) (hw : 0 < w)
    {χ₀ : Spinor} (hχ₀ : sq2 χ₀ = 1) (I : Region d L)
    {n' : Sites d L → Fin 3 → ℝ} (hn' : ∀ z, vecNormSq (n' z) = 1)
    {x y : Sites d L} (huy : 3 * w ≤ rescaledDist R I y)
    (hdist : ((torusMaxDist x y : ℝ) / R) < w) :
    vecNorm (turnedDirOne R w χ₀ I n' x - turnedDirOne R w χ₀ I n' y) ≤
      (Real.pi / w) * ((torusMaxDist x y : ℝ) / R) := by
  rw [turnedDirOne_of_three_w_le hw hχ₀ hn' huy]
  have hdu := abs_rescaledDist_sub_le hR I x y
  have hux_gt : 2 * w < rescaledDist R I x := by linarith [(abs_le.mp hdu).1]
  have htx : turnedDirOne R w χ₀ I n' x =
      turnArc χ₀ (n' x) (ramp01 (3 - rescaledDist R I x / w)) := by
    unfold turnedDirOne; rw [ite_eq_right (by intro h; linarith [h.1])]
  rw [htx, ← turnArc_zero hχ₀ (hn' x)]
  refine (turnArc_lipschitz_theta hχ₀ (hn' x) _ 0).trans ?_
  rw [sub_zero, abs_of_nonneg (ramp01_mem_Icc _).1]
  have hr_le : ramp01 (3 - rescaledDist R I x / w) ≤ ((torusMaxDist x y : ℝ) / R) / w := by
    unfold ramp01
    refine (min_le_right _ _).trans (max_le (by positivity) ?_)
    have hdiff : rescaledDist R I y - rescaledDist R I x ≤ (torusMaxDist x y : ℝ) / R := by
      linarith [(abs_le.mp hdu).1]
    have h1 : 3 ≤ rescaledDist R I y / w := (le_div_iff₀ hw).mpr huy
    calc 3 - rescaledDist R I x / w
        ≤ rescaledDist R I y / w - rescaledDist R I x / w := by linarith
      _ = (rescaledDist R I y - rescaledDist R I x) / w := by ring
      _ ≤ ((torusMaxDist x y : ℝ) / R) / w := div_le_div_of_nonneg_right hdiff hw.le
  calc Real.pi * ramp01 (3 - rescaledDist R I x / w)
      ≤ Real.pi * (((torusMaxDist x y : ℝ) / R) / w) :=
        mul_le_mul_of_nonneg_left hr_le Real.pi_pos.le
    _ = (Real.pi / w) * ((torusMaxDist x y : ℝ) / R) := by ring

end GluePrice
end WeakExchange
