-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullKeepManyPrice
import Mathlib

/-! # Direct estimates for the measured many-body box charge -/

@[expose] public section
noncomputable section
namespace WeakExchange.FullKeepMany
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open HubbardTexture (sq2)
open scoped Classical

variable {d : Dim} {L q l kc : ℕ} [NeZero L] {R w A ρ ζ ς η μ : ℝ}
  {K : Cells d L R w} {I N : Region d L} {P : Finset (Region d L)}
  {n : Sites d L → Fin 3 → ℝ} {u : Spinor} {x y z : Sites d L} {p : Pair d L}

variable {τ : ℝ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  (s : Side I τ P ι κ)

local instance instDecidableEqSitesMany {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

lemma normalized_eq (ς : ℝ) (kc : ℕ) (ω : ReadSpace I τ P ι) :
    s.normalized ς kc ω = factor ς kc I (s.pair ω) := rfl

set_option maxHeartbeats 650000 in
theorem bad_localCost_le (g : Geometry K I P q l A) (sc : Scales d L R ς ζ μ kc)
    (hu : sq2 u = 1) (ω : ReadSpace I τ P ι) (hz : z ∈ activeBoxes K I)
    (hb : (s.pair ω).eBad R η Iᶜ (K.large z)) :
    s.localCost ς ζ μ η (freeRate d l) kc u K ω z ≤
      s.mass ω * (badFactor d w ς ζ A * (1 + (s.pair ω).localTrace (K.large z ∩ Iᶜ))) := by
  have hr : 1 ≤ R := by linarith only [g.hR]
  have hw : 2 ≤ w := by linarith only [g.hw]
  have hm : 0 ≤ s.mass ω := nsqSide_nonneg _
  rw [HotRegular.localCost_eq_mass_mul_cellCollarExcess s l kc hr hw sc.hζ sc.hς hu K ω z,
    normalized_eq,Side.retention,HotRegular.nonfull_eq_origNonFullRegion]
  refine mul_le_mul_of_nonneg_left ?_ hm
  exact bad_collar_le g sc hu (s.dir_unit sc.hς kc ω) (seaCap_nonneg d μ)
    (HotRegular.seaCap_le_sixty_four d sc.close)
    (ordinary_cutoff (zero_lt_one.trans_le hr) hw I (origNonFullRegion K η I (s.pair ω)))
    (Finset.Subset.refl _) hz hb

set_option maxHeartbeats 650000 in
theorem empty_localCost_le (g : Geometry K I P q l A) (sc : Scales d L R ς ζ μ kc)
    (hu : sq2 u = 1) (ω : ReadSpace I τ P ι) (hz : z ∈ activeBoxes K I)
    (he : (s.pair ω).eEmpty η Iᶜ (K.large z))
    (hvol : 1 ≤ vol d R (K.large z ∩ Iᶜ)) (hη : η ≤ tolerance d ς ζ) :
    s.localCost ς ζ μ η (freeRate d l) kc u K ω z ≤
      s.mass ω * emptyPrice K I A l z := by
  have hr : 1 ≤ R := by linarith only [g.hR]
  have hw : 2 ≤ w := by linarith only [g.hw]
  have hm : 0 ≤ s.mass ω := nsqSide_nonneg _
  rw [HotRegular.localCost_eq_mass_mul_cellCollarExcess s l kc hr hw sc.hζ sc.hς hu K ω z,
    normalized_eq,Side.retention,HotRegular.nonfull_eq_origNonFullRegion]
  refine mul_le_mul_of_nonneg_left ?_ hm
  exact empty_collar_le g sc hu (s.dir_unit sc.hς kc ω) (seaCap_nonneg d μ)
    (HotRegular.seaCap_le_sixty_four d sc.close)
    (ordinary_cutoff (zero_lt_one.trans_le hr) hw I (origNonFullRegion K η I (s.pair ω)))
    (Finset.Subset.refl _) hz he hvol hη

theorem empty_localCost_le_of_thick (g : Geometry K I P q l A)
    (sc : Scales d L R ς ζ μ kc) (hu : sq2 u = 1)
    {r : ℕ} (hr : 40*w*R ≤ r) (hE : ThickBoxes d r Iᶜ)
    (ω : ReadSpace I τ P ι) (hz : z ∈ activeBoxes K I)
    (he : (s.pair ω).eEmpty η Iᶜ (K.large z)) (hη : η ≤ tolerance d ς ζ) :
    s.localCost ς ζ μ η (freeRate d l) kc u K ω z ≤
      s.mass ω * emptyPrice K I A l z :=
  empty_localCost_le s g sc hu ω hz he
    (vol_of_active (by linarith only [g.hR]) (by linarith only [g.hw]) hr hE hz) hη

end WeakExchange.FullKeepMany
