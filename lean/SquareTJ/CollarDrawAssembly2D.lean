-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CollarDrawInput2D
import Mathlib

/-! # From the individual exterior draws to the one-body replacement -/

@[expose] public section
noncomputable section
namespace SquareTJ.Collar2D.TruncatedPair
open WeakExchange WeakExchange.TruncatedPair
open CellSurface HotCubes HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open Filter Topology

set_option maxHeartbeats 1200000 in
/-- The draw uses the actual hot-boundary set. Both the interior loss
and all four means are discharged at their required scales. -/
theorem grid_of_draw {α : ℝ} (h : DrawEstimate α) :
    Exterior.GridReplacement α := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨a,ha,hin⟩ := hot_interior_uniform .d2 α (A := 10) (by norm_num)
  refine ⟨1,le_rfl,?_⟩
  intro C₂ hC
  let C₁ := max c (mainFee .d2 a c)
  have hc' : c ≤ C₁ := le_max_left _ _
  have hm : mainFee .d2 a c ≤ C₁ := le_max_right _ _
  refine ⟨C₁,hc.trans hc',?_⟩
  intro w hw
  have hw1 := hc.trans (hc'.trans hw)
  have hw0 := zero_lt_one.trans_le hw1
  obtain ⟨ς,u,hς,hs,hu,h⟩ := h w (hc'.trans hw)
  obtain ⟨ζ,hζ,hζu,hz,hz'⟩ := thin_layer hw0 (zero_le_one.trans hC) hu
  obtain ⟨η₀,hη,h⟩ := h ζ hζ hζu hz
  have hρ := mul_pos hς hζ
  have hρ' : ς*ζ ≤ 1/2 := (mul_le_mul hs hz hζ.le (by norm_num)).trans (by norm_num)
  refine ⟨ς*ζ,η₀,hρ,hρ',hη,?_⟩
  intro η hη' he
  obtain ⟨b,s₀,hb,h₀,h⟩ := h η hη' he
  let Cw := max s₀ (badFee .d2 a c b w ζ)
  have hsw : s₀ ≤ Cw := le_max_left _ _
  have hb' : badFee .d2 a c b w ζ ≤ Cw := le_max_right _ _
  refine ⟨Cw,h₀.trans hsw,?_⟩
  intro S hS ε hε
  obtain ⟨r,hr,hd⟩ := h S (hsw.trans hS)
  obtain ⟨r',hr',hint⟩ := hin ε hε
  let T := max (max r r') (max 2 (1/(ς*ζ)))
  have hrt : r ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hrt' : r' ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have ht2 : 2 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have htρ : 1/(ς*ζ) ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨T,hr.trans hrt,?_⟩
  intro R hR q hq hper hsize W hα hδ hwid hstop μ hμ hbal ξ hξ
  have hr2 := ht2.trans hR
  have hrp : 0 < R := by linarith only [hr2]
  have hstop' := hstop.trans (one_div_le_one_div_of_le (zero_lt_one.trans_le hr) hrt)
  have hstop'' := hstop.trans (one_div_le_one_div_of_le (zero_lt_one.trans_le hr') hrt')
  have ht : (W.stop:ℝ)/R ≤ ς*ζ :=
    hstop.trans ((one_div_le_one_div_of_le (one_div_pos.mpr hρ) htρ).trans (by rw [one_div_one_div]))
  have hwide := h₀.trans (hsw.trans hsize.1)
  have h28 : 28*w*R ≤ q := (le_div_iff₀ hrp).mp (by linarith only [hwide,hw1])
  have h14 : 14*R ≤ q := (le_div_iff₀ hrp).mp (by linarith only [hwide,hw1])
  have hq5 : 5 ≤ (q:ℝ)/R := by linarith only [hwide,hw1]
  have houter := hd R (hrt.trans hR) q hq hper ⟨hsw.trans hsize.1,hsize.2⟩ W hα hδ
    (hrt.trans hwid) hstop' μ hμ hbal
  filter_upwards [houter,eventually_seaBulkDefect_le .d2 W hrp hbal hξ,
    eventually_gt_atTop (2*q)] with L hL hbulk h2q
  intro _ hE hdvd K hk hk0 m hp hl O hO π hπ p
  have hcomp : SurfaceLaw .d2 R w 10 q O π.complRegion := surfaceLaw_complRegion hπ
  obtain ⟨kc,hkc,hlo,hhi,hmn⟩ := NearSurface.cube_mean hcomp W hr2 hς hs hζ hz hq5 hper hdvd ht hz'
  obtain ⟨v,hv⟩ := hL hE hdvd h2q K hk hk0 m hp hl O hO hπ kc hkc hlo hhi p
  exact replacement_of_draw W K hcomp hr2 hw1 h28 (by omega) hdvd h2q
    ((Nat.pow_dvd_pow 2 (Nat.le_succ kc)).trans hkc) η ha (zero_le_one.trans hc) hb hm hb'
    hbulk p (fun I hi => hint (hrt'.trans hR) h14 h2q W hα hstop'' hbal hq hp hl hdvd O hO
      hπ I hi p) (hmn p) v hv

end SquareTJ.Collar2D.TruncatedPair
