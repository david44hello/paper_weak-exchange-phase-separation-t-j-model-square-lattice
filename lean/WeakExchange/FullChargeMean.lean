-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullChargeGeometry
public import WeakExchange.FullChargeCap
import Mathlib

/-! # Direction average of the measured full-cell price -/

@[expose] public section
noncomputable section
namespace WeakExchange.FullCharge
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open HubbardTexture (sq2)
open scoped Classical

variable {d : Dim} {L q l kc : ℕ} [NeZero L] {R w A ς ζ η μ τ : ℝ}
  {K : Cells d L R w} {I : Region d L} {P : Finset (Region d L)}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {x z : Sites d L} {p : Pair d L} {u : Spinor}

/-- The first term pays for regular directions. The second comes from the
probability of the cap times the uniform volume estimate. -/
def priceFactor (d : Dim) (A : ℝ) :=
  HotRegular.regularFullCellConst d * (1+A) + 256 * volumeFactor d

lemma priceFactor_pos (d : Dim) (ha : 0 ≤ A) : 0 < priceFactor d A := by
  have := HotRegular.regularFullCellConst_pos d
  have := volumeFactor_pos d
  unfold priceFactor
  positivity

lemma planes_nonneg (hp : ∀ t : Sites d L, ∀ j : Fin d.toNat,
    ((planes d I (cube q t) j).card : ℝ) ≤ A) : 0 ≤ A :=
  (Nat.cast_nonneg _).trans (hp 0 ⟨0,by cases d <;> decide⟩)

/-- Average a signed cost. No lower bound on the cost, and no division by
the mass of a reading, is needed. -/
lemma mean_cap_le (d : Dim) (hw : 0 < w) {m G B : ℝ} (hm : 0 ≤ m)
    (hg : 0 ≤ G) (hb : 0 ≤ B) (f : SpinGrid.Index w → ℝ) (v : Fin 3 → ℝ)
    (hvol : ∀ i, f i ≤ m * (B * w^d.toNat))
    (hreg : ∀ i, 3/w < vecNorm (v + SpinGrid.dir w i) →
      f i ≤ m * (G * w^(d.toNat-2))) :
    (SpinGrid.law w).mean f ≤ m * ((G + 256*B) * w^(d.toNat-2)) := by
  let e (i : SpinGrid.Index w) := if vecNorm (v + SpinGrid.dir w i) ≤ 3/w then (1:ℝ) else 0
  let c := m * (G * w^(d.toNat-2))
  let b := m * (B * w^d.toNat)
  have hc : 0 ≤ c := by unfold c; positivity
  have hbn : 0 ≤ b := by unfold b; positivity
  have h : (SpinGrid.law w).mean f ≤ (SpinGrid.law w).mean (fun i => c + b * e i) := by
    refine Law.mean_le _ fun i _ => ?_
    by_cases he : vecNorm (v + SpinGrid.dir w i) ≤ 3/w
    · rw [show e i = 1 from ite_eq_left he,mul_one]
      exact (hvol i).trans (le_add_of_nonneg_left hc)
    rw [show e i = 0 from ite_eq_right he,mul_zero,add_zero]
    exact hreg i (lt_of_not_ge he)
  rw [Law.mean_add,Law.mean_const,Law.mean_scale] at h
  refine (h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (SpinGrid.cap_mean hw v) hbn))).trans_eq ?_
  have he : w^d.toNat = w^(d.toNat-2) * w^2 := by
    rw [← pow_add,Nat.sub_add_cancel (by cases d <;> decide : 2 ≤ d.toNat)]
  unfold b c
  rw [he]
  field_simp

/-- One threshold choice works simultaneously for every exterior, reading,
partition and active full cell. The second conclusion is needed only away
from the original nonfull region. -/
def CellBounds (d : Dim) (L : ℕ) [NeZero L] (R w ς ζ η μ : ℝ) (q kc : ℕ) : Prop :=
  ∀ {I : Region d L} {P : Finset (Region d L)} {τ A : ℝ} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] (s : Side I τ P ι κ)
    (K : Cells d L R w) (l : ℕ),
    (∀ t : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q t) j).card:ℝ) ≤ A) →
    ∀ (ω : ReadSpace I τ P ι) (z : Sites d L),
      (s.pair ω).eFull R η Iᶜ (K.large z) →
      let f := fun i => s.localCost ς ζ μ η (freeRate d l) kc (SpinGrid.spin w i) K ω z
      (∀ i, f i ≤ s.mass ω * (volumeFactor d * w^d.toNat)) ∧
      (K.box z ⊆ away d (2*R) (origNonFullRegion K η I (s.pair ω)) →
        (SpinGrid.law w).mean f ≤ s.mass ω * (priceFactor d A * w^(d.toNat-2)))

theorem cell_thresholds (d : Dim) (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1)
    (hζ : 0 < ζ) (hζw : ζ*w ≤ 1/100) :
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 2 ≤ R₀ ∧ 2*η₀ < rhoStarConst d ∧ δ ≤ 1 ∧
      2/ζ ≤ R₀ ∧
      ∀ {L q kc : ℕ} [NeZero L] {R η μ : ℝ},
        R₀ ≤ R → 40*w*R ≤ (q:ℝ) → 2*q < L → η ≤ η₀ → |μ - kappaConst d| ≤ δ →
        SpinScales d L R w ς ζ η kc → CellBounds d L R w ς ζ η μ q kc := by
  have hw0 : 0 < w := by linarith
  obtain ⟨e₁,δ₁,r₁,he₁,hδ₁,_,hvol⟩ :=
    volume_thresholds d hw hς hs (mul_pos hζ hw0) hζw
  obtain ⟨e₂,δ₂,r₂,he₂,hδ₂,_,hreg⟩ :=
    HotRegular.exists_thresholds_regularFullCell_localCost_le d hw hς hs (mul_pos hζ hw0) hζw
  rw [mul_div_cancel_right₀ ζ hw0.ne'] at hvol hreg
  have hρ := Sec1.rhoStarConst_pos d
  refine ⟨min (rhoStarConst d / 4) (min e₁ e₂),min 1 (min δ₁ δ₂),
    max 2 (max (2/ζ) (max r₁ r₂)),by positivity,by positivity,le_max_left _ _,
    ?_,min_le_left _ _,(le_max_left _ _).trans (le_max_right _ _),?_⟩
  · linarith only [hρ,min_le_left (rhoStarConst d / 4) (min e₁ e₂)]
  intro L q kc _ R η μ hR hq h2q hη hμ H
  obtain ⟨hr,_,hr₁,hr₂⟩ := (show 2 ≤ R ∧ 2/ζ ≤ R ∧ r₁ ≤ R ∧ r₂ ≤ R by
    simpa only [max_le_iff] using hR)
  obtain ⟨_,hη₁,hη₂⟩ := (show η ≤ rhoStarConst d / 4 ∧ η ≤ e₁ ∧ η ≤ e₂ by
    simpa only [le_min_iff] using hη)
  obtain ⟨_,hm₁,hm₂⟩ := (show |μ-kappaConst d| ≤ 1 ∧ |μ-kappaConst d| ≤ δ₁ ∧
    |μ-kappaConst d| ≤ δ₂ by simpa only [le_min_iff] using hμ)
  have hL : 80*w*R ≤ (L:ℝ) := by
    have ht : 2*(q:ℝ) < L := by exact_mod_cast h2q
    linarith only [ht,hq]
  have hwq : w*R ≤ (q:ℝ) := by linarith only [hq,Nat.cast_nonneg (α := ℝ) q]
  intro I P τ A ι κ _ _ _ s K l hp ω z hf f
  have hv (i : SpinGrid.Index w) : f i ≤ s.mass ω * (volumeFactor d * w^d.toNat) :=
    hvol hr₁ hL hη₁ hm₁ H s K (SpinGrid.spin_unit w i) ω l z hf
  refine ⟨hv,fun hfar => ?_⟩
  rw [← HotRegular.nonfull_eq_origNonFullRegion] at hfar
  obtain ⟨v,hv'⟩ := regular_off_cap s H K ω hf hfar
  have ha := planes_nonneg hp
  have hg := HotRegular.regularFullCellConst_pos d
  unfold priceFactor
  refine mean_cap_le d hw0 (nsqSide_nonneg _) (by positivity)
    (volumeFactor_pos d).le f v hv fun i hi => ?_
  exact hreg hr₂ hL hη₂ hm₂ (l := l) (by omega) h2q hwq H s K (SpinGrid.spin_unit w i)
    hp ω z hf (hv' i hi)

end WeakExchange.FullCharge
