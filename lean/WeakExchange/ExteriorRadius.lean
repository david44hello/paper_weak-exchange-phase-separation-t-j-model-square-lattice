-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ExteriorCost
import Mathlib

/-! # The reduction on every radius of the actual random collar -/

@[expose] public section
noncomputable section
namespace WeakExchange.Exterior
open CellSurface Absorb HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open scoped BigOperators

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w A C₂ : ℝ}
  {u : Sites d L → Kind} {f : Wave d L}

open Filter HubbardCoexistence.Phys.Plaquette

def redVolume (C : ℝ) := C * (1 + (kappaConst .d3 + 1))
def redBoundary (C : ℝ) := C * (1 + 1800 + 1800^2 + 4^2 + 10)

def smallKinetic (C CII δ δ' τ R μ : ℝ) (l : ℕ) (W : Window) :=
  (1 - δ / 2) * (1 + C * (1 + CII) * δ' +
    C / (δ' * τ) * ((l:ℝ) / W.s)^2) + |R^2 * μ| * (C / τ) * ((l:ℝ) / R)^2 ≤ 1 - δ'

def smallCosts (CII δ δ' τ R μ : ℝ) (q l N : ℕ) (W : Window) :=
  τ + 1 / (N:ℝ) + 1 / (l:ℝ) + (l:ℝ) / q + (1 + CII) * δ' +
    ((1+CII) / δ') * (R^2 * (N:ℝ)^2 / (l:ℝ)^6) +
    (1+|R^2*μ|) * (1/(δ'*τ*N)) * (R / W.s)^2 +
    (1+|R^2*μ|) * (1/(δ'*τ)) * (R / W.s)^2 *
      ((l:ℝ)^4 * (1 + 1800 + 4)^2 / (q:ℝ)^2) ≤ δ

def fixed (L q l : ℕ) [NeZero L] (W : Window) (R δ' CII : ℝ) :=
  Outside.SpinLabelOneBodyFixedShift L l W R δ' CII
    (loopLen 3 (2*l) : ℝ) ((1800+4)/(q:ℝ))

set_option maxHeartbeats 800000 in
/-- The fixed-shift one-body comparison is the only wave estimate still
required here. All surface and cutoff hypotheses use the same realized law. -/
theorem radius_reduction :
    ∃ C : ℝ, 0 < C ∧ ∀ {q l N : ℕ} [NeZero N] (W : Window)
      {J b R m μ δ δ' τ CII ξ : ℝ},
      1/2 ≤ W.α → 2 ≤ N → ∀ (_hl : 1 ≤ l) (_hlq : 8*l ≤ q),
      (loopLen 3 (2*l) : ℝ) ≤ q → W.stop ≤ q →
      0 < J → R = polaronR .d3 (4/J) → (W.s : ℝ) ≤ R →
      0 < δ → δ ≤ 1 → 0 < δ' → δ' ≤ 1 → 0 < τ → 0 < ξ →
      0 ≤ CII → |R^2*m - R^2*μ| ≤ δ' → |R^2*μ| ≤ kappaConst .d3 + 1 →
      ((l:ℝ)/R)*((q:ℝ)/R) ≤ 1 →
      smallKinetic C CII δ δ' τ R μ l W → smallCosts CII δ δ' τ R μ q l N W →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (D : Grid .d3 L q),
        fixed L q l W R δ' CII →
        ∀ {p M : ℕ} {w C₂ : ℝ} {u : Sites .d3 L → Kind} {g : Wave .d3 L},
        CellParams L p l → 0 < w → 10*w*R + 6*(l:ℝ) ≤ q →
        D.allowed J b M u g → nsq g = 1 →
        ∀ (X : Outside.Sample l N (Outside.nonVoidZone .d3 L q u) g),
          ExactCosts X W q R μ δ τ → ∀ r : ℕ, 10 ≤ r → r+10 ≤ M →
          Reduction D W J R m μ C₂ (redVolume C) (redBoundary C) δ ξ τ M r u g
            (law (by omega : 2 ≤ q) p l (outerRegion .d3 L q u r)) X := by
  obtain ⟨C,hC,hred⟩ := Outside.proposition_4_6
  refine ⟨C,hC,?_⟩
  intro q l N _ W J b R m μ δ δ' τ CII ξ hα hN hl hlq hloop hst hJ hRJ hsR hδ hδ1
    hd hd1 ht hξ hII hsl hμ hsmall hkin hcost
  have hR : 0 < R := by rw [hRJ]; exact polaronR_pos .d3 (by positivity)
  have hq : 2 ≤ q := by omega
  have ha := hred q l N W (b := b) (A := 10) (C_φ := 1800) (C_ψ := 4)
    hα hN hl (by omega) hloop hJ hRJ hsR hδ hδ1 hd hd1 ht hξ (by norm_num) hII
    (by norm_num) (by norm_num) hsl hkin hcost
  filter_upwards [ha,eventually_ge_atTop 3] with L hL h3
  intro _ D hfix p M w C₂ u g hp hw hcoll hg hunit X hX r hr hrM
  let O := outerRegion .d3 L q u r
  let π := law hq p l O
  let U := hotCore .d3 L q M R C₂ u g r
  let S := collarBoundary .d3 q O
  let T := hotZone .d3 L q M R C₂ u g r
  let ψ := psiHot q U
  let ψt := psiTildeHot q U
  have hshape : SurfaceLaw .d3 R w 10 q O π := shape D hp hlq hcoll u r
  have hqL := Nat.le_of_dvd (NeZero.pos L) D.divides
  have hloc := fun I (hi : 0 < π.weight I) => snapped_loc hp hlq hqL hi
  have hsup := profile_hot (R := R) (M := M) (C₂ := C₂) (f := g) (r := r) D (by omega)
    (fun I hi => (hloc I hi).1)
  have hcorner : S ∪ T ⊆ corners .d3 L q :=
    Finset.union_subset (collarBoundary_subset_corners D.divides _) (hotZone_subset D)
  obtain ⟨_,hlip,haxis,hlap⟩ := Quartic.section8_profile h3 hq p l O
  have hprofile := support_split D (by omega) hw hR hshape hst M r C₂ u g
  have hx := hL D (u := u) hfix π ψ ψt (psiHot_mem_Icc q U) (psiHot_sq_add_psiTildeHot_sq q U)
    hsup (S ∪ T) hcorner
    (fun I hi => ⟨fun x hx => by
       have hz := rim_corner D hw hR hshape hi hx
       have he := Whitney.eq_cornerOf_of_mem_cube D.divides
         (Outside.siteCorner_mem_corners D.positive x) (Outside.mem_cube_siteCorner D.positive x)
       rw [he]
       exact Finset.mem_union_left _ (surfaceCubes_subset_collarBoundary O hz),
      fun z _ => (hshape.1 I hi).2.2.1 z⟩)
    hprofile
    (fun x _ y h => (hlip x y h).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
    (fun x _ => (hlap x).trans (div_le_div_of_nonneg_right
      (by norm_num [Dim.toNat]) (by positivity)))
    (fun z a => (haxis z a).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
    (fun _ _ _ h => psiHot_lipschitz D.positive U h.symm) hg.1
  have hactive := ext_nonvoid D (r := r) (u := u) (fun I hi => (hloc I hi).2)
    (by omega : r + 3 ≤ M)
  have hvol : C * (1 + |R^2 * μ|) * δ * ((q:ℝ)/R)^3 *
        cubeWeight D J g (Outside.extNonVoidCubes .d3 L q π u) ≤
      redVolume C * δ * ((q:ℝ)/R)^3 * cubeWeight D J g (active .d3 L q M u) := by
    refine mul_le_mul ?_ (cubeWeight_mono D hJ g hactive)
      (cubeWeight_nonneg D hJ g _) ?_
    · unfold redVolume
      gcongr
    · have := Sec1.kappaConst_pos .d3
      unfold redVolume
      positivity
  have hboundary : C * (1 + 1800 + 1800^2 + 4^2 + 10 * ((l:ℝ)/R)*((q:ℝ)/R)) *
      ((q:ℝ)/R) * cubeWeight D J g (S ∪ T) ≤
      redBoundary C * ((q:ℝ)/R) * cubeWeight D J g S +
      redBoundary C * ((q:ℝ)/R) * cubeWeight D J g T := by
    rw [← mul_add]
    unfold redBoundary
    refine mul_le_mul ?_ (weight_union D hJ g S T) (cubeWeight_nonneg D hJ g _) (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hC.le
    linarith
  have he (I) : X.ν.mean (fun i => cost W q R μ δ (X.cut τ i) U I) =
      Outside.labelMean .d3 L l N (Outside.unifSiteLaw .d3 L) (Outside.nonVoidZone .d3 L q u)
        g (costObs W q l N R μ δ τ (Outside.nonVoidZone .d3 L q u) g (U,I)) := hX (U,I)
  rw [hunit,mul_one] at hx
  simp only [weight_eq,kinetic_eq,occupation_eq,grand_eq,scale_eq] at hx
  unfold Reduction
  dsimp only
  rw [funext he, ← sub_add_eq_sub_sub _ (redBoundary C * ((q:ℝ)/R) * cubeWeight D J g S)]
  exact le_trans (sub_le_sub (sub_le_sub (sub_le_sub le_rfl hvol) hboundary) le_rfl) hx

end WeakExchange.Exterior
