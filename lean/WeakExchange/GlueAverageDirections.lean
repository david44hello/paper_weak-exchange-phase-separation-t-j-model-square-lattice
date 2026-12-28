-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAverageMarginal
public import WeakExchange.GlueAverageExterior
public import WeakExchange.SpinGrid
public import WeakExchange.JointSpinScale
import Mathlib

/-! # Actual costs of the snapped construction averaged on the spin grid -/

@[expose] public section
noncomputable section
namespace WeakExchange.GlueAverage
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

open JointState CellSurface GluePrice Absorb

variable {d : Dim} {L q p l N kc h k : ℕ} [NeZero L] [NeZero N]
    {R w J m ε P ξ b η τ C₁ C₂ Cw ς ζ θ : ℝ} {f g : Wave d L}

/-- Products of the two separate read integrals are unnecessary. Average
both charges over the same finite law of spin directions. -/
def directionCosts (H : SpinScales d L R w ς ζ θ kc) (K K' : Cells d L R w)
    (hp : CellParams L p l) (O : Region d L)
    (hi : ∀ z : Draw d L q p l, (left O z).Nonempty ∧ (right (gap R w) O z).Nonempty)
    (hgap : 8*w*R + 4*R + 4*l ≤ (gap R w:ℝ) + 3)
    (τ μ : ℝ) (hf : nsq f = 1) (hg : nsq g = 1) (z : Draw d L q p l)
    (t : Sites d L) : ℝ × ℝ :=
  let c := fun i : SpinGrid.Index w =>
    snappedCosts H K K' hp O z (hi z).1 (hi z).2 hgap τ μ hf
      ((shift_nsq t g).trans hg) (SpinGrid.spin_unit w i)
  ((SpinGrid.law w).mean (fun i => (c i).1), (SpinGrid.law w).mean (fun i => (c i).2))

lemma choose_spin (w : ℝ) (c : SpinGrid.Index w → ℝ × ℝ) :
    ∃ i, (c i).1 + (c i).2 ≤
      (SpinGrid.law w).mean (fun j => (c j).1) + (SpinGrid.law w).mean (fun j => (c j).2) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ
    (fun i => (c i).1 + (c i).2) Finset.univ_nonempty
  have h := (SpinGrid.law w).mean_le fun j _ => hi j (Finset.mem_univ j)
  rw [Law.mean_const, Law.mean_add] at h
  exact ⟨i,h⟩

/-- One actual normalized trial attains the upper bound with the two
direction means. Both retained marginals are preserved. -/
theorem direction_trial (H : SpinScales d L R w ς ζ θ kc) (K K' : Cells d L R w)
    (hp : CellParams L p l) (O : Region d L)
    (hi : ∀ z : Draw d L q p l, (left O z).Nonempty ∧ (right (gap R w) O z).Nonempty)
    (hgap : 8*w*R + 4*R + 4*l ≤ (gap R w:ℝ) + 3)
    (hf : nsq f = 1) (hg : nsq g = 1)
    (hsize : 2*l+2 ≤ L) (hτ : 0 < τ)
    (h₁ : sector d L h f) (h₂ : sector d L k g) {μ : ℝ} (hμ : 0 ≤ μ)
    (hRL : R ≤ L) (hwR : 64 ≤ w*R) (hwL : w*R ≤ 32*L)
    (z : Draw d L q p l) (t : Sites d L) :
    let c := directionCosts H K K' hp O hi hgap τ μ hf hg z t
    let I := left O z
    let Y := right (gap R w) O z
    ∃ Ξ : Trial d L, SectorMixture Ξ ∧ nsq Ξ = 1 ∧
      complexReduced I Ξ = complexReduced I (embed f) ∧
      complexReduced Y Ξ = complexReduced Y (embed (shift t g)) ∧
      surfaceEnergy d R μ Finset.univ Ξ ≤ jointPrice R μ I Y f (shift t g) c.1 c.2 := by
  intro c I Y
  let C := fun i : SpinGrid.Index w =>
    snappedCosts H K K' hp O z (hi z).1 (hi z).2 hgap τ μ hf
      ((shift_nsq t g).trans hg) (SpinGrid.spin_unit w i)
  obtain ⟨i,hle⟩ := choose_spin w C
  have hv := validCellParams_iff_cellParams.mpr hp
  let v : Sites d L := Geometry.shiftToSite z.1.1
  obtain ⟨Ξ,hsec,hn,hr,hr',he⟩ := marginal_trial H K K'
    (ExteriorBoxes.snapped hv O v z.1.2 (hi z).1)
    (ExteriorBoxes.snapped hv (Geometry.outerSet (gap R w) O) v z.2 (hi z).2)
    hf ((shift_nsq t g).trans hg) (SpinGrid.spin_unit w i)
    (separated hp (zero_lt_one.trans_le H.hR) hgap (hi z).1 (hi z).2)
    hp.l_pos hsize hτ h₁ (shift_sector h₂ t) hμ hRL hwR hwL
  refine ⟨Ξ,hsec,hn,hr,hr',he.trans ?_⟩
  change jointPrice R μ I Y f (shift t g) (C i).1 (C i).2 ≤ _
  change (C i).1 + (C i).2 ≤ c.1 + c.2 at hle
  unfold jointPrice
  linarith only [hle]

theorem direction_bound (H : SpinScales d L R w ς ζ θ kc) (K K' : Cells d L R w)
    (hp : CellParams L p l) (O : Region d L)
    (hi : ∀ z : Draw d L q p l, (left O z).Nonempty ∧ (right (gap R w) O z).Nonempty)
    (hgap : 8*w*R + 4*R + 4*l ≤ (gap R w:ℝ) + 3)
    (hf : nsq f = 1) (hg : nsq g = 1)
    (hL : IsEvenTorusSize L) (hJ : 0 < J) (hr : R = polaronR d (4/J))
    (hsize : 2*l+2 ≤ L) (hτ : 0 < τ)
    (h₁ : sector d L h f) (h₂ : sector d L k g) (hμ : 0 ≤ R^2*m)
    (hRL : R ≤ L) (hwR : 64 ≤ w*R) (hwL : w*R ≤ 32*L)
    (z : Draw d L q p l) (t : Sites d L) :
    let c := directionCosts H K K' hp O hi hgap τ (R^2*m) hf hg z t
    (-pL d J m L) * vol d R (Finset.univ : Region d L) ≤
      jointPrice R (R^2*m) (left O z) (right (gap R w) O z) f (shift t g) c.1 c.2 := by
  have he := (SpinGrid.law w).mean_le fun i _ =>
    snapped_marginal H K K' hp O z (hi z).1 (hi z).2 hgap hf
      ((shift_nsq t g).trans hg) (SpinGrid.spin_unit w i) hL hJ hr hsize hτ h₁
      (shift_sector h₂ t) hμ hRL hwR hwL
  simp only [jointPrice,Law.mean_add,Law.mean_const] at he
  exact he

omit [NeZero L] in
/-- The dyadic cutoff is fixed by the period already required of the grid. -/
lemma cutoff_dvd (hper : CorrectPeriod R (ς*ζ) q) (hd : q ∣ L) :
    2 ^ Crude.dyadicCutoff ς ζ R ∣ L := by
  obtain ⟨k,hlo,hhi,hk⟩ := hper
  have hlo' : ((2^k:ℕ):ℝ) ≤ ς*ζ*R := by exact_mod_cast hlo
  have hhi' : ς*ζ*R < ((2^(k+1):ℕ):ℝ) := by exact_mod_cast hhi
  have hone : (1:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast one_le_pow₀ (by decide : 1 ≤ (2:ℕ))
  obtain ⟨hkc,_⟩ := Crude.dyadicCutoff_spec (hone.trans hlo')
  have he : Crude.dyadicCutoff ς ζ R ≤ k+1 := by
    by_contra! h
    exact (hkc.trans_lt hhi').not_ge (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) h.le))
  exact (pow_dvd_pow 2 he).trans (hk.trans hd)

theorem spin_scales (d : Dim) (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1)
    (hζ : 0 < ζ) (hz : ζ ≤ 1/2) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ᶠ R : ℝ in atTop,
      64 ≤ w*R ∧ ∀ {q L : ℕ}, CorrectPeriod R (ς*ζ) q → q ∣ L →
      ∀ θ ≤ θ₀, SpinScales d L R w ς ζ θ (Crude.dyadicCutoff ς ζ R) := by
  obtain ⟨θ₀,R₀,ha,_,h⟩ := spinScales_large d hw hς hs hζ hz
  refine ⟨θ₀,ha,?_⟩
  filter_upwards [eventually_ge_atTop R₀] with R hR
  refine ⟨(h hR le_rfl).1,?_⟩
  intro q L hper hd θ hθ
  exact (h hR hθ).2 (cutoff_dvd hper hd)

/-- Direct use of the two integrals in the integrated construction. Here
the only local assumptions are estimates for their means and the two
fractions of the translated reference. -/
theorem marginal_exterior (H : SpinScales d L R w ς ζ θ kc)
    (hq : 2 ≤ q) (hp : CellParams L p l) (hd : q ∣ L) (hL : 2*q < L)
    (he : IsEvenTorusSize L) (hJ : 0 < J) (hr : R = polaronR d (4/J))
    (hl : (l:ℝ) ≤ R) (hs : 1000*w ≤ (q:ℝ)/R) (hwR : 64 ≤ w*R)
    (hbig : 2*bondBudget d*w ≤ R) (hε : 0 ≤ ε) (hξ : 0 < ξ) (hε' : ε ≤ ξ/2)
    (hP : pL d J m L ≤ tolerance d w) (hlimit : pL d J m L ≤ P + ξ/2)
    (hsea : seaBulkDefect d L R (R^2*m) ≤ tolerance d w)
    (hb : 0 < b) (K K' : Cells d L R w) (u : Sites d L → Kind) (r : ℕ)
    (hτ : 0 < τ) (hμ : 0 ≤ R^2*m) (h₁ : sector d L h f) (h₂ : sector d L k g)
    (hf : nsq f = 1) (hn : nsq g = 1)
    (hg : surfaceEnergy d R (R^2*m) Finset.univ g ≤
      (-pL d J m L + ε) * vol d R (Finset.univ : Region d L))
    (hpay :
      let O := outerRegion d L q u r
      let E := Exterior.empty q l N K τ η u f
      let γ := stateGamma d R C₂ q (Exterior.beta q l N K τ η u f) f
      ∀ (hi : ∀ z : Draw d L q p l, (left O z).Nonempty ∧ (right (gap R w) O z).Nonempty)
        (ha : 8*w*R + 4*R + 4*l ≤ (gap R w:ℝ) + 3),
      let c := directionCosts H K K' hp O hi ha τ (R^2*m) hf hn
      ∃ νe νb a a' : ℝ, νe ≤ 16*b ∧ Cw*νb ≤ 1/w ∧ a+a'+1 ≤ C₁ ∧
        avg hq (fun z t => (c z t).1) ≤ firstPrice q R w a C₁ Cw O E γ ∧
        avg hq (fun z t => (c z t).2) ≤ secondPrice q R w a' C₁ Cw νe νb O) :
    Exterior.Comparison q l N K b η τ C₁ C₂ Cw (R^2*m) P ξ u f r
      (Exterior.law hq p l (outerRegion d L q u r)) := by
  have hw : 4 ≤ w := by linarith [H.hw]
  refine exterior hq hp hd hL he hJ hr H.hR hw hl hs hbig hε hξ hε'
    hP hlimit hsea hb K u r hf hn hg ?_
  intro O E γ ho ho'
  obtain ⟨ht,ht',_,ha,_⟩ := gap_bounds H.hR hw hl hs
  have hS : outerCorners d L q u r ⊆ corners d L q := Finset.filter_subset _ _
  have hi := both_nonempty hp hd ht ht' hS ho ho'
  let c := directionCosts H K K' hp O hi ha τ (R^2*m) hf hn
  obtain ⟨νe,νb,a,a',hνe,hνb,hc,hF,hG⟩ := hpay hi ha
  refine ⟨νe,νb,a,a',fun z t => (c z t).1,fun z t => (c z t).2,hνe,hνb,hc,hF,hG,?_⟩
  have hR : 0 < R := zero_lt_one.trans_le H.hR
  have hqL : (q:ℝ) ≤ L := by exact_mod_cast (show q ≤ L by omega)
  have hwL := ((le_div_iff₀ hR).mp hs).trans hqL
  have hRL : R ≤ L := by nlinarith
  intro z _ t
  exact direction_bound H K K' hp O hi ha hf hn he hJ hr (by omega) hτ h₁ h₂ hμ hRL hwR
    (by linarith) z t

end WeakExchange.GlueAverage
