-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeApplyRowPrice
import Mathlib

/-! # Uniform hot-cube estimate on the primary read space -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney JointState Reading WeakExchange.Geometry Filter Topology
open scoped ComplexConjugate

variable {d : Dim} {L kc l : ℕ} [NeZero L] {ς : ℝ} {I : Region d L}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]


variable {m q h : ℕ} {R ζ τ w C₂ M Cang lam : ℝ}
    {O : Region .d3 L} {z : Sites .d3 L} {ψ : State .d3 L κ}

/-- Price used for flagging this cube after averaging the exchange and
coherent readings. The exterior and the exchange cells are from one draw. -/
def sidePrice (hp : ValidCellParams L m l) (O : Region .d3 L) (z : Sites .d3 L)
    (ς ζ R τ : ℝ) (hu : nsq ψ = 1) (hi : ∀ a : Sample .d3 L q m l, (inside O a).Nonempty)
    (a : Sample .d3 L q m l) : ℝ :=
  let s := primary hp O a τ hu (hi a)
  R^2 * ∫ ω, rowQ s (boxAt hp a.2) (cube q z) ς ζ R (dyadicCutoff ς ζ R) ω
    ∂readMeasure (inside O a) τ (boxes O a) ↥(boxes O a)

theorem sidePrice_eq (hp : ValidCellParams L m l) (hu : nsq ψ = 1)
    (hi : ∀ a : Sample .d3 L q m l, (inside O a).Nonempty) (hl : 5 ≤ l) (hL : 2*l ≤ L)
    (hd : 2^dyadicCutoff ς ζ R ∣ L) (hς : 0 < ς) (hs : ς < 1) (z : Sites .d3 L) (τ : ℝ) :
    sidePrice hp O z ς ζ R τ hu hi = price (q := q) hp O z ς ζ R τ ψ := by
  funext a
  exact congrArg (R^2 * ·) (rowQ_integral (primary hp O a τ hu (hi a)) (boxAt hp a.2)
    (primary_cell hp a τ hu (hi a)) (exterior hp O a) hl (partition hp _ hL _)
    hd hς hs (cube q z) ζ R).2

theorem large_scales (τ : ℝ) (hlo : 2/5 < lam) (hhi : lam < 1/2)
    (hς : 0 < ς) (hz : 0 < ζ) (hzw : ζ < 1 / w) :
    ∀ᶠ R : ℝ in atTop,
      let l := ⌈R ^ lam⌉₊
      3 ≤ R ∧ occR .d3 ≤ R ∧ 5 ≤ l ∧ 320*(l:ℝ) ≤ R ∧ 1 ≤ ς * ζ * R ∧
        sigmaRadius .d3 * (l:ℝ) + 2 ≤ 1/2 * ζ * R ∧
        ζ + (1 + readBondConst .d3 1 τ) * crudeErr .d3 R l ≤ 1/w := by
  have hlam : 0 < lam := by linarith
  have hpow := tendsto_rpow_atTop hlam
  have herr := (tendsto_crudeErr_d3_zero hlo hhi).const_mul (1 + readBondConst .d3 1 τ)
  have hr := tendsto_ceil_rpow_div_R_zero hlam (by linarith)
  have hσ := sigmaRadius_pos .d3
  have hd : (0:ℝ) < min (1/320) (ζ/4 / sigmaRadius .d3) :=
    lt_min (by norm_num) (by positivity)
  filter_upwards [eventually_ge_atTop (3:ℝ), eventually_ge_atTop (occR .d3),
    eventually_ge_atTop (1/(ς*ζ)), eventually_ge_atTop (8/ζ),
    hpow.eventually (eventually_ge_atTop (5:ℝ)), hr.eventually (gt_mem_nhds hd),
    herr.eventually (gt_mem_nhds (show (1 + readBondConst .d3 1 τ) * 0 < 1/w - ζ
      by linarith))] with R hR ho hc h8 hp hsmall he
  let l := ⌈R ^ lam⌉₊
  have hr' : 0 < R := by linarith
  have h5 : (5:ℝ) ≤ (l:ℝ) := hp.trans (Nat.le_ceil _)
  obtain ⟨hs,hd'⟩ := lt_min_iff.mp hsmall
  have h320 := (div_lt_iff₀ hr').mp hs
  have hσl := (div_lt_div_iff₀ hr' hσ).mp hd'
  have hcut := (div_le_iff₀ (mul_pos hς hz)).mp hc
  have h8' := (div_le_iff₀ hz).mp h8
  refine ⟨hR,ho,by exact_mod_cast h5,?_,?_,?_,?_⟩
  all_goals dsimp only [l] at *; linarith

lemma capped {Ω : Type} [Fintype Ω] {π : Law Ω} {Q : Ω → ℝ} {D : ℝ}
    (h : π.mean Q ≤ D) (t : ℝ) :
    π.mean (fun a => min (Q a) t) ≤ min D t := by
  refine le_min ((π.mean_le (fun _ _ => min_le_left _ _)).trans h) ?_
  exact (π.mean_le (g := fun _ => t) (fun _ _ => min_le_right _ _)).trans_eq (π.mean_const t)

lemma hot_capped {Ω : Type} [Fintype Ω] {π : Law Ω} {Q B : Ω → ℝ} {t D : ℝ} (ht : 0 ≤ t)
    (hq : ∀ a, 0 ≤ Q a) (hb : ∀ a, 0 ≤ B a) (h : π.mean Q ≤ D) :
    π.mean (fun a => if t < Q a + B a then t else 0) ≤
      min D t + π.mean (fun a => min (B a) t) := by
  refine le_trans ?_ (add_le_add (capped h t) le_rfl)
  rw [← π.mean_add]
  refine π.mean_le fun a _ => ?_
  split
  · rename_i he
    by_cases htq : t ≤ Q a
    · rw [min_eq_right htq]
      exact le_add_of_nonneg_right (le_min (hb a) ht)
    · rw [min_eq_left (le_of_not_ge htq),← min_add_add_left]
      exact le_min he.le (le_add_of_nonneg_left (hq a))
  · exact add_nonneg (le_min (hq a) ht) (le_min (hb a) ht)

/-- Proposition 11.1 in the form used for the first hot decision. The
large-R threshold is independent of grid, state, placement density and
cube. The cost B may depend on the same draw as Q. -/
theorem primary_hot (hlo : 2/5 < lam) (hhi : lam < 1/2) (hτ : 0 < τ)
    (hς : 0 < ς) (hpath : pathConst .d3 * ς ≤ 1/2) (hz : 0 < ζ)
    (hw : 1 ≤ w) (hzw : ζ < 1/w) (h₂ : 0 ≤ C₂) (ha : 0 ≤ Cang) :
    ∀ᶠ R : ℝ in atTop,
      let l := ⌈R ^ lam⌉₊
      let kc := dyadicCutoff ς ζ R
      ∀ {L q m h : ℕ} [NeZero L] {κ : Type} [Fintype κ]
        {O : Region .d3 L} {z : Sites .d3 L} {ψ : State .d3 L κ}
        {G : PlaneGrid Dim.d3.toNat L} {M : ℝ} {p : Fin Dim.d3.toNat → Fin q → ℝ}
        (hp : ValidCellParams L m l) (_hgap : G.HasMinGap h) (_hqh : q ≤ 2*h)
        (_hO : G.IsBoxUnion O) (_hne : O.Nonempty)
        (hw₀ : IsBoundedShiftLaw Dim.d3.toNat q M p)
        (_hq : 0 < q) (_hqL : q ∣ L) (_hc : z ∈ corners .d3 L q)
        (_hs : 1 ≤ (q:ℝ)/R) (_hd : 2^kc ∣ L) (hu : nsq ψ = 1),
        let π := draw L m l hw₀
        let s := (q:ℝ)/R
        AngleMean π (inside O) (fun a => boxAt hp a.2) (boxes O) (boxes O)
          (cube q z) Cang ς ζ s R kc l τ ψ →
        ∃ hi : ∀ a : Sample .d3 L q m l, (inside O a).Nonempty,
          let Q := sidePrice hp O z ς ζ R τ hu hi
          let D := budget M Cang ς R τ C₂ w q z ψ
          π.mean Q ≤ D ∧ π.mean (fun a => min (Q a) (s^2)) ≤ min D (s^2) ∧
          ∀ B : Sample .d3 L q m l → ℝ, (∀ a, 0 ≤ B a) →
            π.mean (fun a => if s^2 < Q a + B a then s^2 else 0) ≤
              min D (s^2) + π.mean (fun a => min (B a) (s^2)) := by
  filter_upwards [large_scales τ hlo hhi hς hz hzw] with R hr
  intro l kc L q m h _ κ _ O z ψ G M p hp hgap hqh hO hne hw₀ hq hqL hc hs hd hu π s hang
  obtain ⟨hR,ho,hl,h320,hcut,hlR,he⟩ := hr
  have hR' : 0 < R := by linarith
  have hRq : R ≤ (q:ℝ) := by simpa using (le_div_iff₀ hR').mp hs
  have hq' : 320*l ≤ q := by exact_mod_cast h320.trans hRq
  have hζ : ζ ≤ 1 := hzw.le.trans ((one_div_le_one_div_of_le zero_lt_one hw).trans
    (by norm_num))
  have hzq : ζ*R ≤ (q:ℝ) := (mul_le_of_le_one_left hR'.le hζ).trans hRq
  have hqL' := Nat.le_of_dvd (NeZero.pos L) hqL
  have hL : 96 * (3*l) + 8*l + 6 < L := by have := hp.l_pos; omega
  have hi : ∀ a : Sample .d3 L q m l, (inside O a).Nonempty :=
    inside_nonempty hp hgap (by omega) hO hne
  refine ⟨hi,?_⟩
  dsimp only
  have hs' : ς < 1 := by
    linarith [mul_le_mul_of_nonneg_right (three_le_pathConst .d3) hς.le]
  simp only [sidePrice_eq hp hu hi hl (by omega) hd hς hs' z τ]
  have hb := snapped_cap hp hgap hqh (by omega) hO hw₀ ha hτ hq hqL hc hς hpath
    hz hζ hzq hR hl hcut hd hlR hL ho hs hu h₂ hw he hang
  exact ⟨hb, capped hb _, fun _ hB => hot_capped (sq_nonneg _) (price_nn hp) hB hb⟩

end WeakExchange.CrudeApply
