-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ScaleSelection
public import WeakExchange.GridReplacement
public import WeakExchange.JointAbsorption
public import WeakExchange.InsideEnergy
import Mathlib

/-! # Three comparison estimates suffice at every correct period -/

@[expose] public section
noncomputable section
namespace WeakExchange.Exterior
open CellSurface Absorb HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open scoped BigOperators

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w A C₂ : ℝ}
  {u : Sites d L → Kind} {f : Wave d L}

open Filter Topology

lemma relax_loss (D : Grid d L q) (K : Cells d L R w) (hR : 0 < R)
    {J b η δ₁ δ₂ : ℝ} {β : Sites d L → ℝ} {ι : Type} [Fintype ι]
    {ν : Law ι} {p t : ι → Pair d L}
    (h : SpinLabelLaw D (fun _ => K) J b η (C₂+1) 1 (min δ₁ b) δ₂ M u f β ν p t) :
    SpinLabelLaw D (fun _ => K) J b η C₂ 1 δ₁ δ₂ M u f β ν p t := by
  have h' := lower_threshold D K hR h
  exact ⟨h'.beta_nonneg,h'.raw_fits,h'.mean_occ_le,h'.trunc_le_raw,
    fun a ha hk => (h'.outside_le a ha hk).trans (min_le_left _ _),h'.beta_le⟩

set_option maxHeartbeats 1600000 in
/-- Simultaneous construction of the Section 4–5 witnesses, conditional only
on the pre-reading estimate, the measured comparison and the individual
replacements. No uniformity in the threshold C₂ is imposed on either price. -/
theorem package_of_grid {α : ℝ} {T : Balanced.ScaleTest} (hα : 1 - thetaVal .d3 ≤ α) (hα1 : α ≤ 1)
    (hfixed : ScheduledEstimate α T) (hglue : GluingEstimate) (hone : GridReplacement α) :
    Nonempty Section45Package := by
  have ha2 : 1/2 ≤ α := by norm_num [thetaVal] at hα; linarith
  obtain ⟨H,cT,b₀,cp,_,hcT,hb₀,hb₈,hcp,s,hs,hbud⟩ := torus_cube_budgets_with .d3 T
  obtain ⟨Cred,hCred,hsupply⟩ := supply_eventually
  obtain ⟨B,C,B',C',_,_,_,_,hjoin⟩ := join_radius
  obtain ⟨CII,hII,hshift⟩ := hfixed
  obtain ⟨Hm,hHm,hmany⟩ := hglue
  obtain ⟨Ho,_,hind⟩ := hone
  let H₀ := max (max Hm Ho) ((3:ℝ)^Dim.d3.toNat * H)
  have hH₀ : 1 ≤ H₀ := hHm.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨⟨b₀/2,cT,cp,10,H₀,1,redVolume Cred,redBoundary Cred,
    by positivity,by linarith,hcT,hcp,by norm_num,hH₀,zero_le_one,?_,?_,?_⟩⟩
  · have := Sec1.kappaConst_pos .d3
    unfold redVolume
    positivity
  · unfold redBoundary
    positivity
  intro C₂ hC₂
  have hC₂p : 0 < C₂ := zero_lt_one.trans_le (hH₀.trans hC₂)
  have hthr : (3:ℝ)^Dim.d3.toNat*H ≤ C₂ := (le_max_right _ _).trans hC₂
  obtain ⟨a,ha,hga⟩ := hmany C₂
    ((le_max_left Hm Ho).trans ((le_max_left _ _).trans hC₂))
  obtain ⟨a',ha',hoa⟩ := hind C₂ ((le_max_right Hm Ho).trans ((le_max_left _ _).trans hC₂))
  let C₁ := max (max a a') (max ((a+1)*(1+(B+16))) (a'*(1+B')))
  have h₁ : a ≤ C₁ := (le_max_left _ _).trans (le_max_left _ _)
  have h₁' : a' ≤ C₁ := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨C₁,ha.trans h₁,?_⟩
  intro b hb hb' w hw
  have hb8 : b < 1/8 := by linarith
  have hw1 := (ha.trans h₁).trans hw
  have hw0 := zero_lt_one.trans_le hw1
  obtain ⟨ηT,hηT,hbt⟩ := hbud b hb (by linarith)
  obtain ⟨ρg,ηg,hρg,hρg',hηg,hgt⟩ := hga b hb hb8 w (h₁.trans hw)
  obtain ⟨ρ,ηo,hρ,hρ',hηo,hot⟩ := hoa w (h₁'.trans hw)
  refine ⟨max ρ ρg,min (min ηT ηg) (min ηo (b/2)),lt_max_of_lt_left hρ,
    max_le hρ' hρg',by positivity,?_⟩
  intro η hη he
  obtain ⟨h₀,h₀'⟩ := le_min_iff.mp he
  obtain ⟨cc,S₀,hcc,hS₀,hbt'⟩ := hbt η w hη (le_min_iff.mp h₀).1 hw1
  obtain ⟨c,hc,hgc⟩ := hgt η hη (le_min_iff.mp h₀).2
  obtain ⟨c',hc',hoc⟩ := hot η hη (le_min_iff.mp h₀').1
  have hηb : 2*η ≤ b := by linarith [(le_min_iff.mp h₀').2]
  let Cw := max (max c c') (2 * max ((a+1)*C*3^Dim.d3.toNat+c) (a'*C'*3^Dim.d3.toNat+c'))
  have hcw : c ≤ Cw := (le_max_left _ _).trans (le_max_left _ _)
  have hcw' : c' ≤ Cw := (le_max_right _ _).trans (le_max_left _ _)
  have hfees : Fees B C B' C' a c a' c' C₁ Cw := by
    have hd : max ((a+1)*C*3^Dim.d3.toNat+c) (a'*C'*3^Dim.d3.toNat+c') ≤ Cw/2 :=
      (le_div_iff₀' (by norm_num : (0:ℝ)<2)).mpr (le_max_right _ _)
    exact ⟨(le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _),(le_max_left _ _).trans hd,
      (le_max_right _ _).trans hd⟩
  refine ⟨Cw,cc,S₀,hc.trans hcw,hcc,hS₀,?_⟩
  intro M hM S hS δ δ₁ δ₂ hδ hd1 hδ₁ hδ₂
  have hcS := hcw.trans ((le_max_right _ _).trans hS)
  have hcS' := hcw'.trans ((le_max_right _ _).trans hS)
  obtain ⟨ε,hε,hε1,hsl⟩ := choose_slack Cred hII hδ
  obtain ⟨δ',hd,hde,n,hn,hfixN⟩ := hshift ε hε
  obtain ⟨τ,hτ,hte,hcmp⟩ := hgc M hM S hcS ε hε
  obtain ⟨Ro,hRo,hrep⟩ := hoc S hcS' (δ/4) (by positivity)
  obtain ⟨hpass,hslow,hs_top,hstop,hpow,hμ,_⟩ := hs n hn
  let μ := fun R => Balanced.balancedMu .d3 R n (s n R)
  have hsupp := hsupply (S := S) hb hb8 hw1 hC₂p.le hII hη hδ (by linarith) hd
    (hde.trans hε1) hτ (hsl δ' τ hd hde hτ hte) (lt_min hδ₁ hb) hδ₂ hslow hstop hμ
  have hRo0 := zero_lt_one.trans_le hRo
  have hsen : ∀ᶠ R : ℝ in atTop, Ro ≤ (s n R:ℝ) := by
    obtain ⟨j,hj⟩ := exists_nat_gt Ro
    filter_upwards [hs_top.eventually_ge_atTop j] with R h
    exact hj.le.trans (Nat.cast_le.mpr h)
  obtain ⟨R₀,h₀R⟩ := eventually_atTop.1
    (((((((hsupp.and (hbt' n hn)).and hcmp).and (hfixN _ hpass hslow hs_top hstop hpow)).and
      (aligned_eventually hw0 hρ S)).and hsen).and
        (hstop.eventually (gt_mem_nhds (one_div_pos.mpr hRo0)))).and (eventually_ge_atTop Ro))
  refine ⟨max (max 1 (max (1/ρ) (1/ρg))) R₀,(le_max_left _ _).trans (le_max_left _ _),?_⟩
  intro J hJ hlarge q hq hp hwid m hm ξ hξ
  let R := polaronR .d3 (4/J)
  obtain ⟨⟨⟨⟨⟨⟨⟨hE,hT⟩,hG⟩,hF⟩,hK⟩,hsR⟩,hWend⟩,hR⟩ := h₀R R ((le_max_right _ _).trans hlarge)
  have hR0 := hRo0.trans_le hR
  have hmin : max (1/ρ) (1/ρg) ≤ R :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hlarge)
  have hpo := hp.mono hR0.le (le_max_left _ _)
    ((div_le_iff₀' hρ).mp ((le_max_left _ _).trans hmin))
  have hpg := hp.mono hR0.le (le_max_right _ _)
    ((div_le_iff₀' hρg).mp ((le_max_right _ _).trans hmin))
  have hs1 : 1 ≤ s n R := by exact_mod_cast hRo.trans hsR
  let W : Window := ⟨n,s n R,hn,hs1,α,by linarith,hα1,1/16,by norm_num,by norm_num⟩
  have hbal : balanced .d3 R (μ R) W.n W.s := Balanced.balanced_balancedMu .d3 hR0 n _
  have hsmall : S₀ ≤ (q:ℝ)/R := (le_max_left _ _).trans hwid.1
  have hwide : Cw ≤ (q:ℝ)/R := (le_max_right _ _).trans hwid.1
  have h1000 := (hc.trans hcw).trans hwide
  have hsmax : (q:ℝ)/R ≤ S := hwid.2
  have hRq : R ≤ (q:ℝ) := by have := (le_div_iff₀ hR0).mp h1000; nlinarith
  have h42 : 42*w*R ≤ (q:ℝ) := (le_div_iff₀ hR0).mp (by linarith)
  obtain ⟨hq2,hN,hdata⟩ := hE hJ rfl hm W rfl rfl ha2 h1000 hsmax
  obtain ⟨hgeo,hsup⟩ := hdata
  let x := ξ/4
  have hx : 0 < x := by unfold x; positivity
  have hcut := hrep R hR q hq2 hpo ⟨hcw'.trans hwide,hsmax⟩ W rfl rfl hsR
    (le_of_lt hWend) (μ R) (Balanced.balancedMu_pos .d3 hR0 _ _) hbal x hx
  filter_upwards [hT (μ R) W rfl rfl hα hbal q hq hsmall x hx, hsup x hx,
    hF W rfl rfl rfl rfl q hRq, hG hJ rfl hm q hq2 hpg ⟨hcw.trans hwide,hsmax⟩ hgeo x hx,
    hcut,eventually_ge_atTop 4] with L hbudget hsample hfx hcompare hreplace hL
  intro _ hEven D h hh u g hg hf hu
  obtain ⟨K,hk,hk0⟩ := hK (by linarith) hsmax hpo D.divides
  obtain ⟨p,hp',hall⟩ := hsample D (hfx hEven D.divides) M
  obtain ⟨X,hcubes,_,hσ,hradius⟩ := hall K u g hf hu
  let π := fun r : Radii M => law hq2 p (side R) (outerRegion .d3 L q u r.1)
  let β := beta q (side R) (readings R) K τ η u g
  let psite := pressure (energy .d3 J) (cutoff .d3 J (8*b)) m
  have hrg (r : Radii M) :
      ∃ z, RadiusCollarInput D W (fun _ => K) J b m psite (μ R) η 10 C₁ C₂ Cw
        (redVolume Cred) (redBoundary Cred) δ (δ/4) x x x M r.1 u g β X.ν (X.cut τ) (π r) z := by
    obtain ⟨hr,hr'⟩ := Finset.mem_Icc.mp r.2
    have hrM : r.1+10 ≤ M := by omega
    obtain ⟨hsurf,hlocal,hred⟩ := hradius r.1 hr hrM
    have hgl := hcompare hEven D K hk hk0 p hp' h hh u g hg hf hu r.1 hr hrM
    have hg : IsGridUnion (cornerTorusGrid .d3 L q) (outerRegion .d3 L q u r.1) :=
      cornerTorusGrid_isGridUnion .d3 D.divides (show outerCorners .d3 L q u r.1 ⊆
        corners .d3 L q from Finset.filter_subset _ _)
    have hrep' := hreplace hEven D.divides K hk hk0 p hp' hgeo.fine _ hg hsurf
    have hvol : (π r).mean (vol .d3 R) = vol .d3 R (outerRegion .d3 L q u r.1) :=
      section8Law_mean_vol hp' (by have := hgeo.fine; have := Nat.le_of_dvd (NeZero.pos L) D.divides; omega)
        R (quarticShiftWeights_valid Dim.d3.toNat hq2) _
    exact hjoin D K W (π r) X hL hJ rfl hR0 hw1 h42 hb.le hη.le hηb (min_le_right _ _)
      (by linarith : 0 ≤ a) (by linarith : 0 ≤ c) (by linarith : 0 ≤ a') (by linarith : 0 ≤ c')
      (by linarith : 0 ≤ Cw) (by positivity) hfees hr hrM hf hu hcubes hσ hsurf hlocal hvol hred hgl
      (fun i => hrep' _)
  choose z hz using hrg
  refine ⟨X.n,W,μ R,fun _ => K,(fun y => Period.budget y K W (μ R) η H cc q),β,X.ν,X.raw,X.cut τ,π,z,δ/4,x,x,x,x,
    by nlinarith [sq_nonneg δ],hx.le,hx.le,by unfold x; linarith,?_,relax_loss D K hR0 hσ,hz⟩
  exact hbudget K D hk0 C₂ hthr (Fin X.n)

theorem package_of_scheduled {α : ℝ} {T : Balanced.ScaleTest} (hα : 1 - thetaVal .d3 ≤ α) (hα1 : α ≤ 1)
    (hfixed : ScheduledEstimate α T) (hglue : GluingEstimate) (hone : ReplacementEstimate α) :
    Nonempty Section45Package :=
  package_of_grid hα hα1 hfixed hglue (grid_of_replacement hone)

theorem package_of_comparisons {α : ℝ} (hα : 1 - thetaVal .d3 ≤ α) (hα1 : α ≤ 1)
    (hfixed : FixedEstimate α) (hglue : GluingEstimate) (hone : ReplacementEstimate α) :
    Nonempty Section45Package :=
  package_of_scheduled hα hα1 (schedule_of_fixed hfixed) hglue hone

/-- Only the finite comparison at bounded R/s is needed. Its thresholds
are imposed at the same time as those for the torus cube budget. -/
theorem three_dimensional_of_ratio {α : ℝ} (hα : 1 - thetaVal .d3 ≤ α) (hα1 : α ≤ 1)
    (hfixed : FixedAtRatio α) (hglue : GluingEstimate) (hone : ReplacementEstimate α) :
    JointLaw .d3 ∧ AffineLaw .d3 ∧ LimitingLaw .d3 := by
  obtain ⟨T,hT⟩ := schedule_of_ratio hfixed
  obtain ⟨P⟩ := package_of_scheduled hα hα1 hT hglue hone
  exact three_dimensional_of_sections P

theorem three_dimensional_of_comparisons {α : ℝ} (hα : 1 - thetaVal .d3 ≤ α) (hα1 : α ≤ 1)
    (hfixed : FixedEstimate α) (hglue : GluingEstimate) (hone : ReplacementEstimate α) :
    JointLaw .d3 ∧ AffineLaw .d3 ∧ LimitingLaw .d3 := by
  obtain ⟨P⟩ := package_of_comparisons hα hα1 hfixed hglue hone
  exact three_dimensional_of_sections P

end WeakExchange.Exterior
