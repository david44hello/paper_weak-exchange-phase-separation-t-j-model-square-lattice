-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullKeepMany
public import WeakExchange.FullChargeMean
import Mathlib

/-! # Far cells and the full-cell estimate for the attenuated retention -/

@[expose] public section
noncomputable section
namespace WeakExchange.ForcedFull
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes FullKeepMany
open HubbardTexture (sq2)
open scoped Classical

variable {d : Dim} {L q l kc : ℕ} [NeZero L] {R w A ρ ζ ς η μ τ : ℝ}
  {K : Cells d L R w} {I N H : Region d L} {P : Finset (Region d L)}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {n : Sites d L → Fin 3 → ℝ} {u : Spinor} {x y z : Sites d L} {p : Pair d L}

/-- The diameter needed to compare both antiferromagnetic selections. -/
lemma diam_le (g : FullKeepMany.Geometry K I P q l A) :
    ∀ D ∈ P, ∀ a ∈ D, ∀ b ∈ D, (torusMaxDist a b : ℝ) ≤ 2*w*R := by
  intro D hD a ha b hb
  have hr : 0 < R := by linarith only [g.hR]
  have ht : (torusMaxDist a b : ℝ) ≤ 2*(l:ℝ)+2 := by
    exact_mod_cast g.diam D hD a ha b hb
  nlinarith only [ht,(div_le_one hr).mp g.hlR,mul_le_mul_of_nonneg_right g.hw hr.le,hr]

theorem far_eq (g : FullKeepMany.Geometry K I P q l A)
    (hz : z ∈ farHotCells K q I H) (kc : ℕ) (ς ζ η μ ρ : ℝ) (u : Spinor)
    (p : Pair d L) (n : Sites d L → Fin 3 → ℝ) :
    hotPrice K l q kc ς ζ η μ ρ u I H p n P z =
      hotPrice K l q kc ς ζ η μ ρ u I ∅ p n P z := by
  have hr : 1 ≤ R := by linarith only [g.hR]
  have hw : 1 ≤ w := by linarith only [g.hw]
  rw [hotPrice_empty hr hw]
  exact farHotCell_collarExcess_eq hr hw K l q ζ μ 0 ρ (blochVec u) I
    (origNonFullRegion K η I p) n (turnedDirOne R w u I n) (factor ς kc I p)
    H P (diam_le g) hz

/-- The signed measured price, with the mass of the reading included exactly once. -/
def cost (s : Side I τ P ι κ) (K : Cells d L R w) (l q kc : ℕ)
    (ς ζ η μ : ℝ) (H : Region d L) (ω : ReadSpace I τ P ι) (z : Sites d L)
    (i : SpinGrid.Index w) :=
  s.mass ω * hotPrice K l q kc ς ζ η μ (seaCap d μ) (SpinGrid.spin w i) I H
    (s.pair ω) (s.dir ς kc ω) P z

theorem far_cost_eq (s : Side I τ P ι κ) (g : FullKeepMany.Geometry K I P q l A)
    (sc : Scales d L R ς ζ μ kc) (ω : ReadSpace I τ P ι) (η : ℝ)
    (hz : z ∈ farHotCells K q I H) (i : SpinGrid.Index w) :
    cost s K l q kc ς ζ η μ H ω z i =
      s.localCost ς ζ μ η (freeRate d l) kc (SpinGrid.spin w i) K ω z := by
  rw [cost,far_eq g hz,localCost_eq_empty_hot s g sc (SpinGrid.spin_unit w i)]

/-- Uniform Lemma 12.3 estimate for the hot Lipschitz constant. -/
def HoleBound (d : Dim) (L : ℕ) [NeZero L] (R w ς ζ η μ : ℝ) (kc : ℕ) : Prop :=
  ∀ (K : Cells d L R w) (I N : Region d L) (p : Pair d L) (z : Sites d L),
    p.eFull R η Iᶜ (K.large z) → ∀ φ : Sites d L → ℝ, Cutoff R w I N φ →
      cellHoleExcess K ζ μ I (factor ς kc I p) φ z ≤
        targetBulkEnergy d R φ (K.box z ∩ away d (4*ζ*R) I) + w^(d.toNat-2)

theorem hole_thresholds (d : Dim) (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1)
    (hζ : 0 < ζ) (hz : ζ*w ≤ 1/100) :
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 1 ≤ R₀ ∧
      ∀ {L kc : ℕ} [NeZero L] {R η μ : ℝ},
        R₀ ≤ R → 80*w*R ≤ (L:ℝ) → η ≤ η₀ → |μ - kappaConst d| ≤ δ →
        SpinScales d L R w ς ζ η kc → HoleBound d L R w ς ζ η μ kc := by
  have hw0 : 0 < w := by linarith
  obtain ⟨e,b,r,he,hb,hr,h⟩ := lemma_12_3 d (by linarith : 2 ≤ w) hς hs.le
    (mul_pos hζ hw0) hz hotKeepLipConst_nonneg
  rw [mul_div_cancel_right₀ ζ hw0.ne'] at h
  refine ⟨e,b,r,he,hb,hr,?_⟩
  intro L kc _ R η μ hR hL hη hμ S K I N p z hf φ c
  obtain ⟨v,hv⟩ := isEFull_of_pair_eFull hf
  let m := Whitney.whitneyS d L ς kc Iᶜ (fun t => blochVec (p.χ t))
  have ha := h hR hL hη hμ S.divides S.lower S.upper K z Iᶜ hv
    (M := fun t => textureMatrix textureCutoff (m t))
    (fun _ _ hx => textureMatrix_eq_blochProj_of_ge (fun _ h' => textureCutoff_eq_one h') hx)
  exact ha.2 (K.box z ∩ away d (4*ζ*R) I) (by rw [compl_compl]) φ c.range
    (fun a t _ => c.step a t)

end WeakExchange.ForcedFull
