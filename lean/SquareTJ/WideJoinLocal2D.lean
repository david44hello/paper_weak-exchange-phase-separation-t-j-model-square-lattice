-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideJoinLocalDraw2D
public import SquareTJ.Prop61FrameDefs
import Mathlib

/-!
# The local joining statement (`SquareTJ.WideJoinLocal2D`)

`local_join_of_cells` proves `Prop61Frame.LocalJoin2D c₀` from the prices of the active cells
`CellPrices2D`. The other ingredients are proved: the hot trial state, its energy close to the first
surface, the strip of the second surface and the geometry of both surfaces of every draw.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Wide.Local

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.HotCubes
open WeakExchange.CellSurface WeakExchange.Geometry
open WeakExchange.JointHotCut (Output areaCost wallCost)
open WeakExchange.CrudeApply.Strip (nearConst nearConst_nn)
open SquareTJ SquareTJ.Statements2D SquareTJ.WideJoin2D SquareTJ.WideCells2D SquareTJ.WideFull2D
open SquareTJ.WideStrip2D SquareTJ.Wide.Hot SquareTJ.Prop61Frame
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open Filter Topology

local instance instDecidableEqSitesWideJoinLocal2D {d : Dim} {L : ℕ} :
    DecidableEq (Sites d L) := inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

/-! ### Charges of the surface cubes -/

/-- Hot and cold prices against the capped charge, cube by cube. -/
lemma sum_hotCharge {α : Type} [DecidableEq α] {X H : Finset α} (hH : H ⊆ X) (Q B V : α → ℝ)
    {s w a c b aC N tA sh tH : ℝ} (hw : 0 < w) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hhot : ∀ z ∈ H, s < Q z + B z) (hcold : ∀ z ∈ X \ H, ¬ s < Q z + B z)
    (hQ : ∀ z, 0 ≤ Q z) (hV : ∀ z, 0 ≤ V z)
    (ha : aC + tH ≤ a) (hN : N ≤ c) (hA : tA ≤ c) (hsh : sh ≤ c) :
    aC * s * (H.card : ℝ) + N * (∑ z ∈ X \ H, Q z) +
        ((∑ z ∈ H, (tH * s + sh * V z)) + ∑ z ∈ X \ H, (tA / w * s + sh * V z + b * B z)) ≤
      ∑ z ∈ X, hotCharge s w a c b (Q z) (B z) (V z) := by
  have hcard : aC * s * (H.card : ℝ) = ∑ _z ∈ H, aC * s := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hcard, Finset.mul_sum, add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  conv_rhs => rw [← Finset.sum_sdiff hH, add_comm]
  refine add_le_add (Finset.sum_le_sum fun z hz => ?_) (Finset.sum_le_sum fun z hz => ?_)
  · rw [hotCharge, ite_eq_left (hhot z hz)]
    have h1 := mul_le_mul_of_nonneg_right ha hs
    have h2 := mul_le_mul_of_nonneg_right hsh (hV z)
    have h3 := mul_nonneg (div_nonneg hc hw.le) hs
    linarith only [h1, h2, h3]
  · rw [hotCharge, ite_eq_right (hcold z hz)]
    have h1 := mul_le_mul_of_nonneg_right hN (hQ z)
    have h2 := mul_le_mul_of_nonneg_right hsh (hV z)
    have h3 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hA hw.le) hs
    linarith only [h1, h2, h3]

/-- Cold prices against the uncapped charge. -/
lemma sum_coldCharge {α : Type} (X : Finset α) (Q B V : α → ℝ) {s w c b tA sh : ℝ}
    (hw : 0 < w) (hs : 0 ≤ s) (hQ : ∀ z, 0 ≤ Q z) (hV : ∀ z, 0 ≤ V z)
    (hc : 1 ≤ c) (hA : tA ≤ c) (hsh : sh ≤ c) :
    ∑ z ∈ X, (Q z + (tA / w * s + sh * V z + b * B z)) ≤
      ∑ z ∈ X, coldCharge s w c b (Q z) (B z) (V z) := by
  refine Finset.sum_le_sum fun z _ => ?_
  have h1 := mul_le_mul_of_nonneg_right hc (hQ z)
  have h2 := mul_le_mul_of_nonneg_right hsh (hV z)
  have h3 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hA hw.le) hs
  unfold coldCharge
  linarith only [h1, h2, h3]

open scoped Classical in
lemma mem_hotCubes_iff {L : ℕ} [NeZero L] (q : ℕ) (R : ℝ) (O : Region .d2 L)
    (Q B : Sites .d2 L → ℝ) (z : Sites .d2 L) :
    z ∈ hotCubes .d2 q R O Q B ↔
      z ∈ surfaceCubes .d2 q O ∧ (q : ℝ) / R < R ^ 2 * Q z + B z := by
  unfold hotCubes
  rw [Finset.mem_filter, isHotCube]
  simp [Dim.toNat]

/-! ### Lengths -/

/-- The small cells are longer than `w²` and much shorter than `R / w`. -/
lemma small_lengths {w : ℝ} (hw : 24 ≤ w) :
    ∀ᶠ R : ℝ in atTop, w ^ 2 ≤ (smallCellSide2D R : ℝ) ∧
      (2 * (smallCellSide2D R : ℝ) + 6) * w ≤ R := by
  have hw' : 0 < w := by linarith
  filter_upwards [eventually_ge_atTop (0 : ℝ), Exterior.root_grows.eventually_ge_atTop (w ^ 2)]
    with R hr ht
  let t := Exterior.root R
  have ht1 : 1 ≤ t := by unfold t; nlinarith
  have h1 : 1 ≤ t ^ 9 := one_le_pow₀ ht1
  obtain ⟨hlo, hhi⟩ := Exterior.ceil_bounds ht1 9
  change (smallCellSide2D R : ℝ) ≤ 2 * t ^ 9 at hhi
  have ht9 : t ≤ t ^ 9 := by simpa using Exterior.power_drop ht1 (by decide : 1 ≤ 9)
  refine ⟨ht.trans (ht9.trans hlo), ?_⟩
  have ht10 : 10 * w ≤ t := by unfold t; nlinarith
  calc
    _ ≤ 10 * t ^ 9 * w := mul_le_mul_of_nonneg_right (by linarith only [hhi, h1]) hw'.le
    _ = t ^ 9 * (10 * w) := by ring
    _ ≤ t ^ 9 * t := mul_le_mul_of_nonneg_left ht10 (by linarith)
    _ = t ^ 10 := by ring
    _ ≤ t ^ 20 := Exterior.power_drop ht1 (by decide)
    _ = R := Exterior.root_pow hr

/-! ### The statement -/

set_option maxHeartbeats 1600000 in
/-- **The local joining statement** from the prices of the active cells. -/
theorem local_join_of_cells {c₀ : ℝ} (h0 : 0 < c₀) (h1 : c₀ ≤ 1 / 100) (hcell : CellPrices2D) :
    LocalJoin2D c₀ := by
  intro ς hς hς4
  let M := kappaConst .d2 + 1
  let tA := FullCharge.totalAreaFactor .d2 24
  let sh := FullKeepMany.shellFactor .d2 24
  let tH := ForcedFull.totalHotFactor .d2 24
  let N := 2 * nearConst .d2
  let a := max 0 (areaCost .d2 M + tH)
  let c := max 1 (max N (max tA sh))
  have hcN : N ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hcA : tA ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hcS : sh ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨a, c, 24, le_max_left _ _, le_max_left _ _, le_rfl, ?_⟩
  intro w hw
  have hw0 : 0 < w := by linarith
  have hζ0 : 0 < c₀ / w := div_pos h0 hw0
  have hζw : c₀ / w * w ≤ 1 / 100 := by rw [div_mul_cancel₀ _ hw0.ne']; exact h1
  have hζ1 : c₀ / w ≤ 1 / 100 := (div_le_self h0.le (by linarith)).trans h1
  obtain ⟨θ, b, δ, R₀, hθ, hb, hδ, hR₀, hρ, hprice⟩ :=
    hcell hw hς (by linarith : ς < 1) hζ0 hζw
  refine ⟨θ, b, min δ 1, hθ, hρ, hb, lt_min hδ one_pos, ?_⟩
  intro S _
  obtain ⟨R₁, _, hjoin⟩ := draw_join M
  filter_upwards [eventually_ge_atTop (max (max R₀ R₁) (max 3 (1 / (c₀ / w)))), small_lengths hw]
    with R hR hlen
  intro l ζ q kc hq2 hqlo _ hklo hkhi hkq
  filter_upwards [eventually_gt_atTop (2 * q)] with L h2q
  intro _ _ hd K _ _ p _ hp T hTlo hThi S_O hS_O μ hμ f g hf hg t P P' _ O I J hI hJ
  obtain ⟨⟨hR0, hR1⟩, hR3, hRζ⟩ := (show (R₀ ≤ R ∧ R₁ ≤ R) ∧ 3 ≤ R ∧ 1 / (c₀ / w) ≤ R by
    simpa only [max_le_iff] using hR)
  obtain ⟨hwl, hlw⟩ := hlen
  have hr : 0 < R := by linarith
  have hμ1 : |μ - kappaConst .d2| ≤ δ := hμ.trans (min_le_left _ _)
  have hμM : μ ≤ M := by
    have := (abs_le.mp (hμ.trans (min_le_right _ _))).2
    change μ ≤ kappaConst .d2 + 1
    linarith
  have hqR : 1000 * w * R ≤ (q : ℝ) := (le_div_iff₀ hr).mp hqlo
  have hwRge : 24 * R ≤ w * R := mul_le_mul_of_nonneg_right hw hr.le
  have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg _
  have hlR : (l : ℝ) ≤ R := by
    have h2 : (2 * (l : ℝ) + 6) * 1 ≤ (2 * (l : ℝ) + 6) * w :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : (2 * (l : ℝ) + 6) * w ≤ R := hlw
    linarith only [h2, h3, hl0]
  have h2qR : 2 * (q : ℝ) < L := by exact_mod_cast h2q
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hq0 : 0 < q := by omega
  have h8 : 8 * l ≤ q := by
    exact_mod_cast (show (8 : ℝ) * l ≤ q by linarith only [hlR, hqR, hwRge, hr])
  have hl2L : 2 * l + 2 ≤ L := by
    exact_mod_cast (show 2 * (l : ℝ) + 2 ≤ L by linarith only [hlR, hqR, hwRge, hR3, h2qR])
  have h2l : 2 * l ≤ L := by omega
  have hlT : l ≤ T := by
    exact_mod_cast (show (l : ℝ) ≤ T by linarith only [hlR, hTlo, hwRge, hr])
  have h16 : 16 * T ≤ q := by
    exact_mod_cast (show (16 : ℝ) * T ≤ q by linarith only [hThi, hqR, hwRge, hr])
  have hcol1 : 10 * w * R + 6 * (l : ℝ) ≤ q := by linarith only [hlR, hqR, hwRge, hr]
  have hcol2 : 10 * w * R + 3 * ((T + 2 * l : ℕ) : ℝ) ≤ q := by
    push_cast
    linarith only [hlR, hqR, hwRge, hr, hThi]
  have hRL : R ≤ (L : ℝ) := by linarith only [hqR, hwRge, hr, h2qR]
  have hwR64 : 64 ≤ w * R := by linarith only [hwRge, hR3]
  have hwRL : w * R ≤ 32 * L := by linarith only [hqR, hwRge, hr, h2qR]
  have hgap : 8 * w * R + 4 * R + 4 * l ≤ T + (3 : ℝ) := by
    linarith only [hTlo, hwRge, hlR, hr]
  have hz5 : 1 ≤ 5 * ζ * R := by
    have h2 : 1 ≤ R * (c₀ / w) := (div_le_iff₀ hζ0).mp hRζ
    change 1 ≤ 5 * (c₀ / w) * R
    linarith only [h2]
  have hz4 : 4 * ζ + 1 / R ≤ 1 := by
    have h2 : 1 / R ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hR3
    change 4 * (c₀ / w) + 1 / R ≤ 1
    linarith only [h2, hζ1]
  obtain ⟨A, hμ0, hside⟩ := hprice hR0 le_rfl hμ1 h2q hd (by linarith only [hqR, hwRge, hr])
    hwl hlw (hkq.trans hd) hklo hkhi
  have hg1 : GoodSurface R w q O I := first_surface hp hq0 hd h8 hcol1 hS_O t P
  have hg2 : GoodSurface R w q O J := second_surface hp hq0 hd hlT h16 hcol2 hS_O t P'
  have hcI := snappedBoundary_cells hp h2l O (shiftSite t) P
  have hcJ := snappedBoundary_cells hp h2l (outerSet T O) (shiftSite t) P'
  have hokI : DrawOK p l P I f := ⟨hp, h2l, hI, hcI, hf⟩
  have hokJ : DrawOK p l P' J g := ⟨hp, h2l, hJ, hcJ, hg⟩
  let E := exteriorBoxesOfPartDraw hp h2l P hI hcI
  let E' := exteriorBoxesOfPartDraw hp h2l P' hJ hcJ
  let s := E.noRead 1 ((realWaveSectorLift_nsq f).trans hf)
  let r := E'.noRead 1 ((realWaveSectorLift_nsq g).trans hg)
  let Q := fun z => crudeQ2D ς ζ R kc P I (cube q z) f
  let B := cubeB (readMeasure I 1 ∅ ↥E.family) s.mass K θ q I s.pair
  let V := cubeV (readMeasure I 1 ∅ ↥E.family) s.mass K θ q I s.pair
  let H := hotCubes .d2 q R O Q B
  have hHX : H ⊆ surfaceCubes .d2 q O := hotCubes_subset_surfaceCubes q R O Q B
  obtain ⟨hint, hFm⟩ := (hside E s K O hg1.1 hg1.2.1 hg1.2.2).2 H hHX
  have hwide : Wide R (2 * w) I J := draw_wide hp O (shiftSite t) P P' hI hJ hr
    (by linarith only [hgap, hr])
  have hdeep : deepSites R w ζ J ⊆ layer I J := by
    rw [layer_comm I J]
    exact deep_layer hw0 hwide.symm
  have hGm := (hside E' r K O hg2.1 hg2.2.1 hg2.2.2).1 I J hdeep Finset.inter_subset_right
  obtain ⟨Ξ, hn, hE⟩ := hjoin hR1 hμM hμ0 A hζ1 (by linarith) hz4 hz5 hp h2l
    (by linarith only [hqR, hwRge, hr]) h8 hd h2q hcol1 hRL hwR64 hwRL hgap S_O hS_O K f g hf hg
    t P P' hI hJ hg2.2.2 hint hFm hGm
  refine ⟨_, inferInstance, Ξ, hn, hE.trans ?_⟩
  have hs0 : (0 : ℝ) ≤ (q : ℝ) / R := by positivity
  have hpow : ((q : ℝ) / R) ^ (Dim.d2.toNat - 1) = (q : ℝ) / R := by simp [Dim.toNat]
  have hQn : ∀ z, 0 ≤ R ^ 2 * Q z := fun z =>
    mul_nonneg (sq_nonneg R) (crudeQ2D_nonneg ς ζ R kc P I (cube q z) f)
  have hVn : ∀ z, 0 ≤ V z := fun z =>
    cubeV_nonneg _ (fun _ => nsqSide_nonneg _) hw0.le K θ q I s.pair z
  have hdB : ∀ z, drawBad p l q K θ P I f z = B z := fun z => by
    unfold drawBad
    rw [dite_eq_left hokI]
    rfl
  have hdV : ∀ z, drawEmpty p l q K θ P I f z = V z := fun z => by
    unfold drawEmpty
    rw [dite_eq_left hokI]
    rfl
  have hcold : coldCubes .d2 q R O Q B = surfaceCubes .d2 q O \ H := by
    ext z
    simp only [coldCubes, H, hotCubes, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hfirst : areaCost .d2 M * ((q : ℝ) / R) * (H.card : ℝ) +
        R ^ 2 * (2 * nearConst .d2 * ∑ z ∈ coldCubes .d2 q R O Q B, Q z) +
        ((∑ z ∈ H, hotAreaPrice s K q θ z) +
          ∑ z ∈ surfaceCubes .d2 q O \ H, coldPrice s K q θ b z) ≤
      firstCharge p l q kc K ς ζ θ a c b P O I f := by
    have h := sum_hotCharge (aC := areaCost .d2 M) (N := N) (tA := tA) (sh := sh) (tH := tH)
      (a := a) (c := c) (b := b) (w := w) (s := (q : ℝ) / R) hHX (fun z => R ^ 2 * Q z) B V hw0 hs0
      (zero_le_one.trans (le_max_left _ _))
      (fun z hz => ((mem_hotCubes_iff q R O Q B z).mp hz).2)
      (fun z hz hh => by
        obtain ⟨hzX, hzH⟩ := Finset.mem_sdiff.mp hz
        exact hzH ((mem_hotCubes_iff q R O Q B z).mpr ⟨hzX, hh⟩))
      hQn hVn (le_max_right _ _) hcN hcA hcS
    unfold firstCharge
    simp only [hdB, hdV]
    refine le_trans (le_of_eq ?_) h
    rw [hcold, Finset.mul_sum (s := surfaceCubes .d2 q O \ H) (f := fun z => R ^ 2 * Q z)]
    simp only [hotAreaPrice, coldPrice, hpow, Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
      (Finset.sum_congr rfl fun z _ => ?_)) rfl
    change R ^ 2 * (2 * nearConst .d2 * Q z) = 2 * nearConst .d2 * (R ^ 2 * Q z)
    ring
  let B' := cubeB (readMeasure J 1 ∅ ↥E'.family) r.mass K θ q J r.pair
  let V' := cubeV (readMeasure J 1 ∅ ↥E'.family) r.mass K θ q J r.pair
  have hQn' : ∀ z, 0 ≤ R ^ 2 * crudeQ2D ς ζ R kc P' J (cube q z) g := fun z =>
    mul_nonneg (sq_nonneg R) (crudeQ2D_nonneg ς ζ R kc P' J (cube q z) g)
  have hVn' : ∀ z, 0 ≤ V' z := fun z =>
    cubeV_nonneg _ (fun _ => nsqSide_nonneg _) hw0.le K θ q J r.pair z
  have hdB' : ∀ z, drawBad p l q K θ P' J g z = B' z := fun z => by
    unfold drawBad
    rw [dite_eq_left hokJ]
    rfl
  have hdV' : ∀ z, drawEmpty p l q K θ P' J g z = V' z := fun z => by
    unfold drawEmpty
    rw [dite_eq_left hokJ]
    rfl
  have hsecond : (∑ z ∈ surfaceCubes .d2 q O, (R ^ 2 * crudeQ2D ς ζ R kc P' J (cube q z) g +
        coldPrice r K q θ b z)) ≤ secondCharge p l q kc K ς ζ θ c b P' O J g := by
    have h := sum_coldCharge (tA := tA) (sh := sh) (c := c) (b := b) (w := w) (s := (q : ℝ) / R)
      (surfaceCubes .d2 q O) (fun z => R ^ 2 * crudeQ2D ς ζ R kc P' J (cube q z) g) B' V' hw0 hs0
      hQn' hVn' (le_max_left _ _) hcA hcS
    unfold secondCharge
    simp only [hdB', hdV']
    refine le_trans (le_of_eq ?_) h
    simp only [coldPrice, hpow]
    rfl
  unfold GlueAverage.jointPrice
  change _ ≤ surfaceEnergy .d2 R μ I f + surfaceEnergy .d2 R μ J g +
    firstCharge p l q kc K ς ζ θ a c b P O I f + secondCharge p l q kc K ς ζ θ c b P' O J g +
    bulkError R μ I J + wallCost R I J
  linarith only [hfirst, hsecond]

end SquareTJ.Wide.Local
