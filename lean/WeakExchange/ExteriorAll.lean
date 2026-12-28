-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ExteriorLoss
public import WeakExchange.ExteriorSlope
import Mathlib

/-! # The exterior reduction and measured leaf law on one family of scales -/

@[expose] public section
noncomputable section
namespace WeakExchange.Exterior
open CellSurface Absorb HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open scoped BigOperators

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w A C₂ : ℝ}
  {u : Sites d L → Kind} {f : Wave d L}

open Filter Topology HubbardCoexistence.Phys.Plaquette

/-- Every radius uses the same measured phases, spin outcomes and finite weights.
β is the original continuous mean with untruncated charge at threshold 2η. -/
def Supply (L l N q M : ℕ) [NeZero L] [NeZero N] (hq : 2 ≤ q)
    (D : Grid .d3 L q) (W : Window) (R J b w C₂ m μ δ η τ ξ δ₁ δ₂ C : ℝ) :=
  ∃ p : ℕ, CellParams L p l ∧
    ∀ (K : Cells .d3 L R w) (u : Sites .d3 L → Kind) (g : Wave .d3 L),
      D.allowed J b M u g → nsq g = 1 →
      ∃ X : Outside.Sample l N (Outside.nonVoidZone .d3 L q u) g,
        let ν := Outside.unifSiteLaw .d3 L
        let β := Outside.betaMean l N q ν K τ η u g
        X.Cubes ν D K τ η ∧ ExactCosts X W q R μ δ τ ∧
        SpinLabelLaw D (fun _ => K) J b η (C₂+1) 1 δ₁ δ₂ M u g β X.ν X.raw (X.cut τ) ∧
        ∀ r : ℕ, 10 ≤ r → r+10 ≤ M →
          let O := outerRegion .d3 L q u r
          let π := law hq p l O
          SurfaceLaw .d3 R w 10 q O π ∧
          (∀ I, 0 < π.weight I → I ⊆ thicken .d3 (2*(q:ℝ)) O) ∧
          Reduction D W J R m μ C₂ (redVolume C) (redBoundary C) δ ξ τ M r u g π X

set_option maxHeartbeats 900000 in
theorem supply_eventually :
    ∃ C : ℝ, 0 < C ∧
    ∀ {b w C₂ CII η δ δ' τ δ₁ δ₂ S : ℝ},
    0 < b → b < 1/8 → 1 ≤ w → 0 ≤ C₂ → 0 ≤ CII → 0 < η → 0 < δ → δ ≤ 1 →
    0 < δ' → δ' ≤ 1 → 0 < τ → slack C CII δ δ' τ → 0 < δ₁ → 0 < δ₂ →
    ∀ {n : ℕ} {s : ℝ → ℕ} {μ : ℝ → ℝ}, Balanced.SlowScale n s →
      Tendsto (fun R : ℝ => ((2^n*s R:ℕ):ℝ)/R) atTop (𝓝 0) →
      Tendsto (fun R => R^2*μ R) atTop (𝓝 (kappaConst .d3)) →
    ∀ᶠ R : ℝ in atTop, ∀ {J m : ℝ}, 0 < J → R = polaronR .d3 (4/J) →
      Supports (energy .d3 J) (cutoff .d3 J (8*b)) m →
    ∀ (W : Window), W.n = n → W.s = s R → 1/2 ≤ W.α →
    ∀ {q : ℕ}, 1000*w ≤ (q:ℝ)/R → (q:ℝ)/R ≤ S →
      ∃ (hq : 2 ≤ q) (hN : NeZero (readings R)),
        letI : NeZero (readings R) := hN;
        Geometry R w q (side R) (readings R) ∧
        ∀ ξ : ℝ, 0 < ξ →
        ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (D : Grid .d3 L q),
          fixed L q (side R) W R δ' CII → ∀ M : ℕ,
          Supply L (side R) (readings R) q M hq D W R J b w C₂ m (μ R) δ η τ ξ δ₁ δ₂ C := by
  obtain ⟨C,hC,hred⟩ := radius_reduction
  obtain ⟨C₃,C₀,R₀,hC₃,hC₀,hR₀,hlaw⟩ := Outside.measured_spin_law .d3
  refine ⟨C,hC,?_⟩
  intro b w C₂ CII η δ δ' τ δ₁ δ₂ S hb hb8 hw hc hII hη hδ hδ1 hd hd1 hτ hsl h₁ h₂
    n s μ hslow hstop hμ
  filter_upwards [eventually_ge_atTop R₀,root_grows.eventually_ge_atTop 2,
    root_grows.eventually_ge_atTop (2*S), slow_window hslow,
    hstop.eventually (gt_mem_nhds zero_lt_one),matching_slope .d3 hb hb8 hd hd1 hμ,
    eventual_tests hsl, loss_eventual C₃ C₀ (C₂+1) τ S w η h₁ h₂]
    with R hbig ht hts hs hst hslope htest hloss
  intro J m hJ hRJ hm W hwn hws hα q hlow hhigh
  have hR1 := hR₀.trans hbig
  have hR := zero_lt_one.trans_le hR1
  have hw0 := zero_lt_one.trans_le hw
  have hr1 : 1 ≤ root R := by linarith
  have hrq : R ≤ (q:ℝ) := by
    have := (le_div_iff₀ hR).mp hlow
    nlinarith
  have hbds := length_bounds hR hr1 (hws.symm ▸ hs.1 : root R ^ 19 ≤ (W.s:ℝ)) hrq
  have hgeo := geometry hR1 hw ht hts hlow hhigh hbds
  have hq : 2 ≤ q := by have := hgeo.fine; have := hgeo.pos; omega
  let hn : NeZero (readings R) := ⟨by have := hgeo.read; omega⟩
  refine ⟨hq,hn,hgeo,?_⟩
  intro ξ hξ
  have hwR : 1 ≤ w * R := one_le_mul_of_one_le_of_one_le hw hR1
  have hwin : W.stop ≤ q := by
    unfold Window.stop
    rw [hwn,hws]
    exact_mod_cast (show ((2^n*s R:ℕ):ℝ) ≤ q from
      (by have := (div_lt_iff₀ hR).mp hst; linarith))
  obtain ⟨hk,he⟩ := tests hR hr1 hC hII hd hτ hδ1 hbds hslope.1 htest.1 htest.2
  have hfine := hgeo.fine
  have hout := hred W (b := b) hα hgeo.read hgeo.pos hfine
    (by simpa [Dim.toNat] using
      (show (loopLen 3 (2 * side R) : ℝ) ≤ q from by linarith [hgeo.loop]))
    hwin hJ hRJ (by rw [hws]; exact hs.2) hδ hδ1 hd hd1 hτ hξ hII
    (hslope.2 hJ hRJ hm) hslope.1 hgeo.mesh hk he
  obtain ⟨hl₁,hl₂⟩ := loss_small hC₃ hC₀ (show 0 ≤ C₂+1 by positivity) hτ hη hw0 hR hr1
    hhigh hbds hloss
  filter_upwards [hout,eventually_ge_atTop (20*(2*side R+2))] with L hr hL
  intro _ D hfix M
  obtain ⟨p,hp⟩ := exists_cellParams hgeo.pos (by omega : 17 * side R ≤ L)
  refine ⟨p,hp,?_⟩
  intro K u g hg hunit
  let π := Outside.unifSiteLaw .d3 L
  let Z := Outside.nonVoidZone .d3 L q u
  obtain ⟨X,hcubes,hX,hσ⟩ := hlaw D hg hunit hgeo.read hgeo.pos (by omega) hL hJ hRJ hw0 hwR
    hη hτ hbig (by linarith) hgeo.loop hl₁ hl₂ K π
    (costObs W q (side R) (readings R) R (μ R) δ τ Z g)
    (costObs_integrable W q (side R) (readings R) R (μ R) δ τ Z g)
  refine ⟨X,hcubes,hX,hσ,?_⟩
  intro r h10 hrM O ρ
  refine ⟨shape D hp hfine hgeo.surface u r,fun I hi =>
    (snapped_loc hp hfine (Nat.le_of_dvd (NeZero.pos L) D.divides) hi).1,?_⟩
  exact hr D hfix hp hw0 hgeo.surface hg hunit X hX r h10 hrM

end WeakExchange.Exterior
