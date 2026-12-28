-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CollarCellSum2D
public import SquareTJ.CollarDrawAssembly2D
import Mathlib

/-! # The finite active-cell inequality suffices for all snapped replacements -/

@[expose] public section
noncomputable section
namespace SquareTJ.Collar2D
open WeakExchange WeakExchange.TruncatedPair
open TruncatedPair CellSurface HubbardCoexistence HubbardFerro HubbardSurface
open Filter Topology

set_option maxHeartbeats 1200000 in
theorem draw_of_cell_estimate (h : CellEstimate) (α : ℝ) : DrawEstimate α := by
  obtain ⟨c,hc,hc',hcells⟩ := h
  obtain ⟨rD,hrD,hdens⟩ := density_uniform .d2
  refine ⟨c,by linarith,?_⟩
  intro w hw
  have hw' := hc.trans hw
  have hw0 : 0 < w := by linarith only [hw']
  refine ⟨1/32,(1/100)/w,by norm_num,le_rfl,by positivity,?_⟩
  intro ζ hζ hζw hz
  obtain ⟨η₁,δ,he,hδ,hh⟩ := hcells w hw ζ hζ ((le_div_iff₀ hw0).mp hζw) hz
  obtain ⟨η₂,rA,ha,hrA,hsc⟩ := JointState.spinScales_large .d2 hw'
    (by norm_num : (0:ℝ) < 1/32) (by norm_num) hζ (by linarith)
  obtain ⟨rB,u,hrB,hu,hbal⟩ := Balanced.balanced_rescaled_approx .d2 hδ
  refine ⟨min η₁ η₂,lt_min he ha,?_⟩
  intro η hη he'
  obtain ⟨b,rC,hb,hrC,h⟩ := hh η hη (le_min_iff.mp he').1
  refine ⟨b,1000*w,hb,le_rfl,?_⟩
  intro S _
  let T := max (max (max rA rB) (max rC rD)) (max (1/u) (2/ζ))
  have hT : max (max (max rA rB) (max rC rD)) (max (1/u) (2/ζ)) ≤ T := le_rfl
  simp only [max_le_iff] at hT
  obtain ⟨⟨⟨hA,hB⟩,⟨hC,hD⟩⟩,⟨hu',ht⟩⟩ := hT
  refine ⟨T,hrA.trans hA,?_⟩
  intro R hR q hq _ hwid W _ _ _ hstop μ hμ hbal'
  have hr := zero_lt_one.trans_le (hrA.trans (hA.trans hR))
  have hlow : (W.stop:ℝ)/R ≤ u :=
    hstop.trans ((one_div_le_one_div_of_le (one_div_pos.mpr hu) hu').trans
      (by rw [one_div_one_div]))
  have hlow' : (W.stop:ℝ)/R ≤ ζ/2 := by
    have hlt := hstop.trans (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2/ζ) ht)
    simpa only [one_div_div] using hlt
  have hstop' : (W.stop:ℝ) ≤ ζ*R/2 := by linarith only [(div_le_iff₀ hr).mp hlow']
  have hζW : 4*ζ*R+(W.stop:ℝ) ≤ R := by
    linarith only [hstop',mul_le_mul_of_nonneg_right hz hr.le,hr]
  have hm := (hbal R μ W.n W.s (hB.trans hR) W.blocks W.first hlow hbal').le
  have h1000 := (le_div_iff₀ hr).mp hwid.1
  obtain ⟨hwR,hscale⟩ := hsc (hA.trans hR) (le_min_iff.mp he').2
  have hd' := hdens W (hD.trans hR)
    (hstop.trans (one_div_le_one_div_of_le (zero_lt_one.trans_le hrD) hD)) hbal'
  filter_upwards [hd'] with L hρ
  intro _ _ hd h2q K hk hk₀ m _ _ O _ π hπ kc hkc hlo hhi p
  have hwL : w*R ≤ 32*L := by
    have hqL : (q:ℝ) ≤ L := by exact_mod_cast (show q ≤ L by omega)
    linarith only [hqL,h1000,Nat.cast_nonneg (α := ℝ) L]
  have hsc' : JointState.SpinScales .d2 L R w (1/32) ζ η kc := by
    have hdv := (Nat.pow_dvd_pow 2 (Nat.le_succ kc)).trans hkc
    rw [unique_cutoff hlo hhi] at hdv ⊢
    exact hscale hdv
  have hcomp : SurfaceLaw .d2 R w 10 q O π.complRegion := surfaceLaw_complRegion hπ
  have hdraw (I : Region .d2 L) (hi : 0 < π.complRegion.weight I) :
      ∃ v : Sites .d2 L → Fin 3 → ℝ, ∀ i, ExteriorDraw W K μ η (1/32) ζ kc q O p c b
        (fun _ => v) i I := by
    obtain ⟨_,_,hplanes,hloc⟩ := hcomp.1 I hi
    exact draw_at_surface W K p hsc' hwR hwL hμ hstop' hζW (by omega : 0 < q) hloc
      hρ hc' hb (fun hI H hH => h (hC.trans hR) (ht.trans hR) hwR h1000 hd h2q hμ hm hsc'
        K hk hk₀ O I H hI hH hplanes hloc p)
  choose! v hv using hdraw
  exact ⟨v,fun i I hi => hv I hi i⟩

end SquareTJ.Collar2D
