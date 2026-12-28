-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradReindex
public import SquareTJ.CrudeGradRowMain
public import SquareTJ.CrudeGradFar
public import WeakExchange.FlexJitter
import Mathlib

/-!
# Lemma 5.2 from the energies of one label (`CrudeGradEnergy`)

`EnergyBound` says that the energies of the labels near `Z` (free bonds, weak bonds, jumps, marked
sites and the amplitudes with one more flipped spin) are bounded in the mean over the labels by the
price of Lemma 5.2. It contains no distance `x + s` any more. `longBound_of_energy` proves
Lemma 5.2 from it: the labels of all cells, the good and the bad pairs are done here.

The function `g` can differ from the amplitude `β`, because in [III] it is changed near isolated
flipped spins. The function `N` is free, since the jump is defined with it.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open MeasureTheory
open WeakExchange CellSurface
open SquareTJ.Statements2D SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Body (allMeasure ampl IsHoleFamily)
open HubbardDoping.Spin (Label dirVec)
open HubbardPlane (T2 sq2 ee)
open SquareTJ.Large31.Ln (Dat stp bk)
open scoped BigOperators ComplexConjugate

variable {L : ℕ} [NeZero L] {p l : ℕ} [NeZero p]

/-- The mesh and the shift of one draw. -/
@[instance_reducible] def drawMesh (hp : CellParams L p l) (P : PartDraw .d2 L p l) : Flex.Mesh :=
  Flex.jitterMesh (d := 2) (valid hp) P

def drawShift (hp : CellParams L p l) (P : PartDraw .d2 L p l) : T2 L :=
  Flex.jitterV (d := 2) (valid hp) P

/-- The number of the cell of a site. -/
def drawCell (hp : CellParams L p l) (P : PartDraw .d2 L p l) : Sites .d2 L → T2 L :=
  @Flex.cellIdx (drawMesh hp P) 2 L l (drawShift hp P)

/-- The site that is the number of a cell. -/
def drawNum (p L : ℕ) : CellIndex .d2 p → T2 L := Flex.padCellIdx (d := 2) (m := p) L

omit [NeZero p] in
lemma pad_injective (hp : CellParams L p l) : Function.Injective (drawNum p L) :=
  Flex.padCellIdx_injective (d := 2) (valid hp)

lemma drawCell_eq (hp : CellParams L p l) (h2l : 2 * l ≤ L) (P : PartDraw .d2 L p l) :
    drawNum p L ∘ partCellOf P = drawCell hp P :=
  (Flex.jitter_cellIdx_eq_comp (d := 2) (valid hp) P (partCellOf P) fun x =>
    (mem_cell_iff' P _ x).mpr (mem_partCell_partCellOf hp h2l P x)).symm

/-- The amplitude of the background `Y` for the labels of all cells. -/
def drawAmp (hp : CellParams L p l) (P : PartDraw .d2 L p l) (f : Wave .d2 L) (Y : Region .d2 L)
    (ω : T2 L → Label (T2 L)) (x : T2 L) : ℂ :=
  ampl (drawCell hp P) (insert x Y) ω (CrudeApply.sector (waveToComplex f) Y x)

/-- The data of one label and one direction. -/
def drawDat (hp : CellParams L p l) (P : PartDraw .d2 L p l) (b : ℕ) (κ : ℝ) (a : Fin 2)
    (Y : Region .d2 L) (ω : T2 L → Label (T2 L)) (g : T2 L → ℂ) (N : T2 L → T2 L → ℂ) : Dat L :=
  ⟨l, b, κ, drawShift hp P, Y, ω, a, g, N⟩

/-- All energies of one label on the set `U`, for the distance `s`. -/
def rowE [Flex.Mesh] (d : Dat L) (s : ℕ) (U : Region .d2 L) : ℝ :=
  rowE1 d U + 1 / d.l * rowE2 d U + 1 / s * rowEm d U + 1 / (s * d.l) * rowEh d U

/-- The sites with a missing bond are marked, or the function vanishes there. -/
def MarkOk [Flex.Mesh] (d : Dat L) : Prop :=
  ∀ x, d.Dr x → (d.g x = 0 ∨ Large31.Marked d.b d.κ d.l d.v d.Y d.ω x) ∧
    (d.g (x + ee d.a) = 0 ∨ Large31.Marked d.b d.κ d.l d.v d.Y d.ω (x + ee d.a))

/-- The energies of one label, and the distance of `g` from the amplitude. -/
def labelCost (hp : CellParams L p l) (P : PartDraw .d2 L p l) (f : Wave .d2 L) (b : ℕ) (κ : ℝ)
    (a : Fin 2) (Y : Region .d2 L) (g : T2 L → ℂ) (N : T2 L → T2 L → ℂ) (s : ℕ) (U : Region .d2 L)
    (ω : T2 L → Label (T2 L)) : ℝ :=
  @rowE L (drawMesh hp P) (drawDat hp P b κ a Y ω g N) s U +
    1 / (s : ℝ) ^ 2 * ∑ x ∈ U, ‖drawAmp hp P f Y ω x - g x‖ ^ 2

/-- **The energies of the labels**, for one draw, one state and the sites near `Z`. This is what
remains of Lemma 5.2 and (h:eq:before): Steps 1 and 2, and the bounds of `T`, `w`, `W`, `r`. -/
def EnergyBound : Prop :=
  ∃ C₃ C δ : ℝ, 12 ≤ C₃ ∧ 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧ ∃ b l₀ : ℕ, 1 ≤ b ∧ 5 ≤ l₀ ∧
    ∀ (l s p L : ℕ) [NeZero L] [NeZero p], l₀ ≤ l → C₃ * l ≤ s → C₃ * s ≤ L →
    ∀ (hp : CellParams L p l) (P : PartDraw .d2 L p l) (I : Region .d2 L), CellAdapted P I →
    ∀ Z : Region .d2 L, (∀ z ∈ Z, C₃ * s ≤ (Whitney.torusDist I z : ℝ)) →
    ∀ (f : Wave .d2 L) (a : Fin 2),
    ∃ (κ : ℝ) (g : Region .d2 L → (T2 L → Label (T2 L)) → T2 L → ℂ)
      (N : Region .d2 L → (T2 L → Label (T2 L)) → T2 L → T2 L → ℂ), 0 ≤ κ ∧ κ ≤ δ ∧
      (∀ Y, ∀ᵐ ω ∂allMeasure (T2 L) (T2 L),
        @MarkOk L (drawMesh hp P) (drawDat hp P b κ a Y ω (g Y ω) (N Y ω))) ∧
      (∀ Y, Integrable (fun ω => labelCost hp P f b κ a Y (g Y ω) (N Y ω) s
        (thicken .d2 (6 * s) Z) ω) (allMeasure (T2 L) (T2 L))) ∧
      ∑ Y : Region .d2 L, ∫ ω, labelCost hp P f b κ a Y (g Y ω) (N Y ω) s
        (thicken .d2 (6 * s) Z) ω ∂allMeasure (T2 L) (T2 L) ≤
        C * longPrice P s (thicken .d2 (C₃ * s / 2) Z) f

/-! ### Elementary facts -/

lemma vec_three {u v : Fin 2 → ℂ} (hu : ∑ j, ‖u j‖ ^ 2 = 1) (hv : ∑ j, ‖v j‖ ^ 2 = 1)
    (β' β g' g : ℂ) :
    ∑ j, ‖conj (u j) * β' - conj (v j) * β‖ ^ 2 ≤
      3 * ∑ j, ‖conj (u j) * g' - conj (v j) * g‖ ^ 2 + 3 * ‖β' - g'‖ ^ 2 + 3 * ‖β - g‖ ^ 2 := by
  have h (j : Fin 2) : ‖conj (u j) * β' - conj (v j) * β‖ ^ 2 ≤
      3 * ‖conj (u j) * g' - conj (v j) * g‖ ^ 2 + 3 * (‖u j‖ ^ 2 * ‖β' - g'‖ ^ 2) +
        3 * (‖v j‖ ^ 2 * ‖β - g‖ ^ 2) := by
    have e : conj (u j) * β' - conj (v j) * β = (conj (u j) * g' - conj (v j) * g) +
        conj (u j) * (β' - g') - conj (v j) * (β - g) := by ring
    have h1 : ‖conj (u j) * β' - conj (v j) * β‖ ≤ ‖conj (u j) * g' - conj (v j) * g‖ +
        ‖u j‖ * ‖β' - g'‖ + ‖v j‖ * ‖β - g‖ := by
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
      · rw [norm_mul, RCLike.norm_conj]
      · rw [norm_mul, RCLike.norm_conj]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [← mul_pow, ← mul_pow]
    nlinarith [sq_nonneg (‖conj (u j) * g' - conj (v j) * g‖ - ‖u j‖ * ‖β' - g'‖),
      sq_nonneg (‖conj (u j) * g' - conj (v j) * g‖ - ‖v j‖ * ‖β - g‖),
      sq_nonneg (‖u j‖ * ‖β' - g'‖ - ‖v j‖ * ‖β - g‖)]
  refine (Finset.sum_le_sum fun j _ => h j).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hu, hv, one_mul]

lemma axis_dist (a : Fin 2) (n : ℕ) (x : T2 L) :
    torusMaxDist (d := 2) (x + Pi.single a (n : ZMod L)) x ≤ n := by
  have h := NearSurface.torusMaxDist_single_le (d := .d2) (L := L) a n
  have h2 := dist_shift (L := L) x (Pi.single a (n : ZMod L))
  exact (CellSurface.torusMaxDist_comm' (d := .d2) _ _).le.trans (h2.le.trans h)

lemma axis_dist_back (a : Fin 2) (n : ℕ) (x : T2 L) :
    torusMaxDist (d := 2) (x - Pi.single a (n : ZMod L)) x ≤ n := by
  have h := axis_dist a n (x - Pi.single a (n : ZMod L))
  rw [sub_add_cancel] at h
  exact (CellSurface.torusMaxDist_comm' (d := .d2) _ _).le.trans h

/-- The windows of the points of `Z` lie near `Z`. -/
lemma wins_near [Flex.Mesh] (a : Fin 2) (Z : Region .d2 L) {s l : ℕ} (hls : 12 * l ≤ s) :
    Wins a Z (thicken .d2 (6 * s) Z) (2 * s + 4 * l) (4 * s + 8 * l + 1) := by
  intro x hx i hi
  set r := 2 * s + 4 * l
  have hr : r ≤ 6 * s := by omega
  refine mem_thicken_iff.mpr ⟨x, hx, ?_⟩
  have hd : torusMaxDist (d := 2) (stp a (bk a x r) i) x ≤ r := by
    rcases le_total i r with h | h
    · rw [Large31.Ln.stp_bk_le a x h]
      exact (axis_dist_back a (r - i) x).trans (by omega)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Large31.Ln.stp_bk_add]
      exact (axis_dist a j x).trans (by omega)
  exact_mod_cast hd.trans hr

lemma rowE_nonneg [Flex.Mesh] (d : Dat L) (s : ℕ) (U : Finset (T2 L)) : 0 ≤ rowE d s U := by
  have h1 : 0 ≤ rowE1 d U := by unfold rowE1; positivity
  have h2 : 0 ≤ rowE2 d U := by unfold rowE2; positivity
  have h3 : 0 ≤ rowEm d U := Finset.sum_nonneg fun _ _ => d.mrk_nonneg _
  have h4 : 0 ≤ rowEh d U := Finset.sum_nonneg fun x _ => by positivity
  unfold rowE
  positivity

lemma label_arith {δ s S₁ S₂ S₃ E F : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 < s) (hE : 0 ≤ E)
    (hF : 0 ≤ F) (h1 : S₁ ≤ 6000000 / δ ^ 2 * s ^ 2 * E) (h2 : S₂ ≤ F) (h3 : S₃ ≤ F) :
    3 * S₁ + 3 * S₂ + 3 * S₃ ≤ 18000006 / δ ^ 2 * s ^ 2 * (E + 1 / s ^ 2 * F) := by
  have hδ2 : 1 ≤ 1 / δ ^ 2 := (one_le_div (by positivity)).mpr (pow_le_one₀ hδ.le hδ1)
  have f1 : F ≤ 1 / δ ^ 2 * F := le_mul_of_one_le_left hF hδ2
  have f2 : 18000006 / δ ^ 2 * s ^ 2 * (E + 1 / s ^ 2 * F) =
      18000006 * (1 / δ ^ 2 * (s ^ 2 * E)) + 18000006 * (1 / δ ^ 2 * F) := by
    field_simp
  have f3 : 6000000 / δ ^ 2 * s ^ 2 * E = 6000000 * (1 / δ ^ 2 * (s ^ 2 * E)) := by ring
  rw [f3] at h1
  rw [f2]
  have f4 : 0 ≤ 1 / δ ^ 2 * (s ^ 2 * E) := by positivity
  linarith

/-- One label: all pairs at the distance `s`. -/
theorem label_pairs (hp : CellParams L p l) (h2l : 2 * l ≤ L) (hl : 5 ≤ l)
    (P : PartDraw .d2 L p l) (f : Wave .d2 L) {b : ℕ} (hb : 1 ≤ b) {κ δ : ℝ} (hκ : 0 ≤ κ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hκδ : κ ≤ δ) (a : Fin 2) (Y : Region .d2 L)
    (ω : T2 L → Label (T2 L)) (g : T2 L → ℂ) (N : T2 L → T2 L → ℂ)
    (hmark : @MarkOk L (drawMesh hp P) (drawDat hp P b κ a Y ω g N)) {s : ℕ} (hs : 12 * l ≤ s)
    (Z : Region .d2 L) :
    ∑ z ∈ Z, ∑ j : Fin 2,
        ‖fullVec (drawCell hp P) Y (CrudeApply.sector (waveToComplex f) Y) (z + axis a s) j ω -
          fullVec (drawCell hp P) Y (CrudeApply.sector (waveToComplex f) Y) z j ω‖ ^ 2 ≤
      18000006 / δ ^ 2 * (s : ℝ) ^ 2 *
        labelCost hp P f b κ a Y g N s (thicken .d2 (6 * s) Z) ω := by
  letI : Flex.Mesh := drawMesh hp P
  set d : Dat L := drawDat hp P b κ a Y ω g N with hd
  set U : Region .d2 L := thicken .d2 (6 * s) Z with hU
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hrow := long_row (d := d) hl h2l hb hκ hδ hδ1 hκδ hmark (s := s) (by
    change l ≤ s; omega) (Z := Z) (Z' := U) (wins_near a Z hs)
  have hrow' : ∑ z ∈ Z, sq2 (d.Fg (stp a z s) - d.Fg z) ≤
      6000000 / δ ^ 2 * (s : ℝ) ^ 2 * rowE d s U := hrow
  let er (x : T2 L) : ℝ := ‖drawAmp hp P f Y ω x - g x‖ ^ 2
  have her (x : T2 L) : 0 ≤ er x := sq_nonneg _
  have hunit (x : T2 L) : ∑ j : Fin 2, ‖dirVec (ω (drawCell hp P x)).1 j‖ ^ 2 = 1 :=
    Wall.dirVec_norm_sq_sum _
  have hpt : ∀ z ∈ Z, ∑ j : Fin 2,
      ‖fullVec (drawCell hp P) Y (CrudeApply.sector (waveToComplex f) Y) (z + axis a s) j ω -
        fullVec (drawCell hp P) Y (CrudeApply.sector (waveToComplex f) Y) z j ω‖ ^ 2 ≤
      3 * sq2 (d.Fg (stp a z s) - d.Fg z) + 3 * er (stp a z s) + 3 * er z := fun z _ =>
    vec_three (hunit (stp a z s)) (hunit z) (drawAmp hp P f Y ω (stp a z s))
      (drawAmp hp P f Y ω z) (g (stp a z s)) (g z)
  have hZU : ∀ z ∈ Z, stp a z s ∈ U := fun z hz => by
    refine mem_thicken_iff.mpr ⟨z, hz, ?_⟩
    have h := axis_dist a s z
    have h' : (torusMaxDist (d := 2) (stp a z s) z : ℝ) ≤ s := by exact_mod_cast h
    have h6 : (s : ℝ) ≤ 6 * s := by linarith
    exact h'.trans h6
  have hZU0 : Z ⊆ U := Crude.self_subset_thicken (by positivity) Z
  have e1 : ∑ z ∈ Z, er (stp a z s) ≤ ∑ x ∈ U, er x := loc_shift a hZU her
  have e2 : ∑ z ∈ Z, er z ≤ ∑ x ∈ U, er x :=
    Finset.sum_le_sum_of_subset_of_nonneg hZU0 fun x _ _ => her x
  have hE : 0 ≤ ∑ x ∈ U, er x := Finset.sum_nonneg fun x _ => her x
  have hsplit : ∑ z ∈ Z, (3 * sq2 (d.Fg (stp a z s) - d.Fg z) + 3 * er (stp a z s) + 3 * er z) =
      3 * ∑ z ∈ Z, sq2 (d.Fg (stp a z s) - d.Fg z) + 3 * ∑ z ∈ Z, er (stp a z s) +
        3 * ∑ z ∈ Z, er z := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
  exact ((Finset.sum_le_sum hpt).trans hsplit.le).trans
    (label_arith hδ hδ1 hs0 (rowE_nonneg d s U) hE hrow' e1 e2)

/-- **Lemma 5.2 from the energies of the labels.** -/
theorem longBound_of_energy (h : EnergyBound) : LongBound := by
  obtain ⟨C₃, C, δ, hC₃, hC, hδ, hδ1, b, l₀, hb, hl₀, h⟩ := h
  refine ⟨C₃, 18000006 / δ ^ 2 * C, by linarith, by positivity, l₀, ?_⟩
  intro l s p L _ _ hl hls hsL hp P I hI Z hZ f a
  obtain ⟨κ, g, N, hκ, hκδ, hmark, hint, hsum⟩ := h l s p L hl hls hsL hp P I hI Z hZ f a
  have hl5 : 5 ≤ l := hl₀.trans hl
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have h12 : 12 * l ≤ s := by
    have : ((12 * l : ℕ) : ℝ) ≤ s := by push_cast; nlinarith
    exact_mod_cast this
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have h2l : 2 * l ≤ L := by
    have : ((12 * s : ℕ) : ℝ) ≤ L := by push_cast; nlinarith
    have : 12 * s ≤ L := by exact_mod_cast this
    omega
  have hE := mem_ext_iff hp h2l hI
  have hout {x : Sites .d2 L} (hx : (0 : ℝ) < Whitney.torusDist I x) :
      partCellOf P x ∈ partExtCells P I := by
    refine (hE x).mp (Finset.mem_compl.mpr fun hxI => ?_)
    rw [Whitney.torusDist_eq_zero_of_mem hxI] at hx
    norm_num at hx
  have hz0 (z : Sites .d2 L) (hz : z ∈ Z) : partCellOf P z ∈ partExtCells P I :=
    hout (lt_of_lt_of_le (by positivity) (hZ z hz))
  have hz1 (z : Sites .d2 L) (hz : z ∈ Z) : partCellOf P (z + axis a s) ∈ partExtCells P I := by
    refine hout ?_
    have h1 := hZ z hz
    have h2 := torusDist_near I z (z + axis a s)
    have h3 : (torusMaxDist z (z + axis a s) : ℝ) ≤ s := by
      have h4 : torusMaxDist z (z + axis a s) ≤ s :=
        (CellSurface.torusMaxDist_comm' (d := .d2) _ _).le.trans (axis_dist a s z)
      exact_mod_cast h4
    nlinarith
  let V (Y : Region .d2 L) (x : Sites .d2 L) (j : Fin 2) (ω : T2 L → Label (T2 L)) : ℂ :=
    fullVec (drawCell hp P) Y (CrudeApply.sector (waveToComplex f) Y) x j ω
  have hdiff (z : Sites .d2 L) (hz : z ∈ Z) : diffAt P I f (z + axis a s) z =
      ∑ Y : Region .d2 L, ∫ ω, ∑ j : Fin 2, ‖V Y (z + axis a s) j ω - V Y z j ω‖ ^ 2
        ∂allMeasure (T2 L) (T2 L) := by
    have h := diffAt_eq_numbered P I f (ψ := drawNum p L) (pad_injective hp) (hz1 z hz) (hz0 z hz)
    rw [drawCell_eq hp h2l P] at h
    exact h
  have hintV (Y : Region .d2 L) (z : Sites .d2 L) :
      Integrable (fun ω => ∑ j : Fin 2, ‖V Y (z + axis a s) j ω - V Y z j ω‖ ^ 2)
        (allMeasure (T2 L) (T2 L)) :=
    integrable_finsetSum _ fun j _ => integrable_vecDiff (drawCell hp P)
      (CrudeApply.sector_valid (waveToComplex f) Y) (z + axis a s) z j
  rw [Finset.sum_congr rfl hdiff, Finset.sum_comm]
  have hone (Y : Region .d2 L) :
      ∑ z ∈ Z, ∫ ω, ∑ j : Fin 2, ‖V Y (z + axis a s) j ω - V Y z j ω‖ ^ 2
        ∂allMeasure (T2 L) (T2 L) ≤
      18000006 / δ ^ 2 * (s : ℝ) ^ 2 * ∫ ω, labelCost hp P f b κ a Y (g Y ω) (N Y ω) s
        (thicken .d2 (6 * s) Z) ω ∂allMeasure (T2 L) (T2 L) := by
    rw [← integral_finsetSum _ fun z _ => hintV Y z, ← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum _ fun z _ => hintV Y z)
      ((hint Y).const_mul _) ?_
    filter_upwards [hmark Y] with ω hω
    exact label_pairs hp h2l hl5 P f hb hκ hδ hδ1 hκδ a Y ω (g Y ω) (N Y ω) hω h12 Z
  refine (Finset.sum_le_sum fun Y _ => hone Y).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_of_eq ?_)
  ring

end SquareTJ.CrudeGrad
