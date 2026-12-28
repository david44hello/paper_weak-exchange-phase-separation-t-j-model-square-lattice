-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31MeanLabel
import all HubbardDoping.Body.Bonds
import HubbardDoping.Spin.Angle
import WeakExchange.TextureSpin
import WeakExchange.TextureMatrix
import WeakExchange.SpinWallsBase
import WeakExchange.CellBudgetCells
import WeakExchange.AngleMeanSmallScale
import Mathlib

/-!
# Bad walls: one position of the hole (`SquareTJ.Large31MeanSite`)

`bad_site` bounds the weight of the labels for which `x` is a bad place, for fixed background holes `Y`, if no other
hole is within `5 l` of `x`: by the singlets in the box of radius `5 l` and by `n / (κ⁴ l⁴)`. The angle between two
cells is estimated by its second moment (`HubbardDoping.Spin.large_angle`), as in the paper.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31.Mean

open MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators

variable {L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The box of radius `r` around `x`. -/
def boxAt (r : ℕ) (x : Sites .d2 L) : Region .d2 L := Finset.univ.filter fun z => torusMaxDist x z ≤ r

lemma mem_boxAt {r : ℕ} {x z : Sites .d2 L} : z ∈ boxAt r x ↔ torusMaxDist x z ≤ r := by
  simp [boxAt]

lemma card_boxAt_le (r : ℕ) (x : Sites .d2 L) : (boxAt r x).card ≤ (2 * r + 1) ^ 2 :=
  WeakExchange.AngleMean.card_ball_le_intCube (d := .d2) Finset.univ x r

/-- The cells that meet the box of radius `2 l + 1`. -/
def nearCells (l : ℕ) (cell : Sites .d2 L → ι) (x : Sites .d2 L) : Finset ι :=
  (boxAt (2 * l + 1) x).image cell

lemma near_dist {l : ℕ} (hl : 1 ≤ l) {cell : Sites .d2 L → ι} (hc : CellShape l cell) {x z : Sites .d2 L} {I : ι}
    (hI : I ∈ nearCells l cell x) (hz : cell z = I) : torusMaxDist x z ≤ 5 * l := by
  obtain ⟨u, hu, hu'⟩ := Finset.mem_image.mp hI
  have h1 := mem_boxAt.mp hu
  have h2 := hc.diam u z (hz.trans hu'.symm)
  have h3 := torusMaxDist_triangle x u z
  omega

lemma card_nearCells_le {l : ℕ} (hl : 1 ≤ l) {cell : Sites .d2 L → ι} (hc : CellShape l cell) (x : Sites .d2 L) :
    (nearCells l cell x).card ≤ 121 := by
  classical
  have h1 : (nearCells l cell x).card * l ^ 2 ≤ (boxAt (5 * l) x).card := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    calc ∑ _I ∈ nearCells l cell x, l ^ 2
        ≤ ∑ I ∈ nearCells l cell x, (Finset.univ.filter fun z => cell z = I).card := by
          refine Finset.sum_le_sum fun I hI => ?_
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hI
          have := hc.card_ge u
          convert this
      _ = ((nearCells l cell x).biUnion fun I => Finset.univ.filter fun z => cell z = I).card := by
          refine (Finset.card_biUnion fun I _ I' _ hne => ?_).symm
          refine Finset.disjoint_left.mpr fun z h h' => hne ?_
          exact (Finset.mem_filter.mp h).2.symm.trans (Finset.mem_filter.mp h').2
      _ ≤ _ := by
          refine Finset.card_le_card fun z hz => ?_
          obtain ⟨I, hI, hz'⟩ := Finset.mem_biUnion.mp hz
          exact mem_boxAt.mpr (near_dist hl hc hI (Finset.mem_filter.mp hz').2)
  have h2 := h1.trans (card_boxAt_le (5 * l) x)
  have h3 : (2 * (5 * l) + 1) ^ 2 ≤ 121 * l ^ 2 := by nlinarith
  have h4 : 0 < l ^ 2 := by positivity
  exact Nat.le_of_mul_le_mul_right (h2.trans h3) h4

/-- A cell near `x` has at least `l² - 1` spins if `x` is the only hole within `5 l`. -/
lemma card_cellSites_ge {l : ℕ} (hl : 1 ≤ l) {cell : Sites .d2 L → ι} (hc : CellShape l cell) {x : Sites .d2 L}
    {Y : Finset (Sites .d2 L)} (hY : ∀ z ∈ Y, ¬torusMaxDist x z ≤ 5 * l) {I : ι} (hI : I ∈ nearCells l cell x) :
    l ^ 2 - 1 ≤ (cellSites cell (insert x Y) I).card := by
  classical
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hI
  have h1 : l ^ 2 ≤ (Finset.univ.filter fun z => cell z = cell u).card := by
    have := hc.card_ge u
    convert this
  have h2 : ((Finset.univ.filter fun z => cell z = cell u).erase x) ⊆ cellSites cell (insert x Y) (cell u) := by
    intro z hz
    obtain ⟨hzx, hz⟩ := Finset.mem_erase.mp hz
    have hz' := (Finset.mem_filter.mp hz).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz', fun h => ?_⟩
    rcases Finset.mem_insert.mp h with h | h
    · exact hzx h
    · exact hY z h (near_dist hl hc hI hz')
  have h3 := Finset.pred_card_le_card_erase (s := Finset.univ.filter fun z => cell z = cell u) (a := x)
  have h4 := Finset.card_le_card h2
  omega

lemma cellSites_subset {l : ℕ} (hl : 1 ≤ l) {cell : Sites .d2 L → ι} (hc : CellShape l cell) {x : Sites .d2 L}
    {X : Finset (Sites .d2 L)} {I : ι} (hI : I ∈ nearCells l cell x) :
    cellSites cell X I ⊆ boxAt (5 * l) x \ X := by
  intro z hz
  obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_sdiff.mpr ⟨mem_boxAt.mpr (near_dist hl hc hI h1), h2⟩

lemma card_cellSites_le {l : ℕ} (hl : 3 ≤ l) {cell : Sites .d2 L → ι} (hc : CellShape l cell) {x : Sites .d2 L}
    {X : Finset (Sites .d2 L)} {I : ι} (hI : I ∈ nearCells l cell x) :
    (cellSites cell X I).card ≤ 22 * (l ^ 2 - 1) := by
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hI
  have h1 : cellSites cell X (cell u) ⊆ boxAt (2 * l) u := fun z hz =>
    mem_boxAt.mpr (hc.diam u z (Finset.mem_filter.mp hz).2.1)
  have h2 := (Finset.card_le_card h1).trans (card_boxAt_le (2 * l) u)
  have h3 : 22 * (l ^ 2 - 1) = 22 * l ^ 2 - 22 := by omega
  have h4 : (2 * (2 * l) + 1) ^ 2 + 22 ≤ 22 * l ^ 2 := by nlinarith
  omega

/-- A bad place has a cell with many flipped sites or two cells with different directions. -/
lemma bad_cases {l : ℕ} (hl : 1 ≤ l) {t κ : ℝ} {cell : Sites .d2 L → ι} (hc : CellShape l cell)
    {x : Sites .d2 L} {Y : Finset (Sites .d2 L)} (hY : ∀ z ∈ Y, ¬torusMaxDist x z ≤ 5 * l)
    {ω : ι → Label (Sites .d2 L)} (hbad : BadAt l t κ cell Y ω x) :
    (∃ I ∈ nearCells l cell x, t < ((ω I).2.card : ℝ)) ∨
      (∃ I ∈ nearCells l cell x, ((l ^ 2 - 1 : ℕ) : ℝ) / 4 < ((ω I).2.card : ℝ)) ∨
      ∃ I ∈ nearCells l cell x, ∃ I' ∈ nearCells l cell x, I ≠ I' ∧
        (4 * (ω I).2.card ≤ (cellSites cell (insert x Y) I).card ∧
          4 * (ω I').2.card ≤ (cellSites cell (insert x Y) I').card ∧
          κ ^ 2 < angle (dirVec (ω I).1) (dirVec (ω I').1)) := by
  obtain ⟨z, z', h1, h2, h3⟩ := hbad
  have hz : cell z ∈ nearCells l cell x := Finset.mem_image_of_mem _ (mem_boxAt.mpr (by omega))
  have hz' : cell z' ∈ nearCells l cell x :=
    Finset.mem_image_of_mem _ (mem_boxAt.mpr ((torusMaxDist_triangle x z z').trans (by omega)))
  by_contra hcon
  push Not at hcon
  obtain ⟨hf, hq, hd⟩ := hcon
  have hquarter : ∀ I ∈ nearCells l cell x, 4 * (ω I).2.card ≤ (cellSites cell (insert x Y) I).card := by
    intro I hI
    refine le_trans ?_ (card_cellSites_ge hl hc hY hI)
    have h := hq I hI
    have h' : 4 * ((ω I).2.card : ℝ) ≤ ((l ^ 2 - 1 : ℕ) : ℝ) := by linarith
    exact_mod_cast h'
  refine h3 ⟨fun u hu => ⟨fun h => hY u hu (near_dist hl hc hz h), fun h => hY u hu (near_dist hl hc hz' h)⟩,
    hf _ hz, hf _ hz', ?_⟩
  by_cases hne : cell z = cell z'
  · rw [← hne]
    have hunit : ∑ i : Fin 2, ‖dirVec (ω (cell z)).1 i‖ ^ 2 = 1 := WeakExchange.Wall.dirVec_norm_sq_sum (ω (cell z)).1
    have h4 := norm_blochDir_sub_sq_eq_four_mul_angle hunit hunit
    rw [sub_self, norm_zero] at h4
    nlinarith [sq_nonneg κ]
  · exact hd _ hz _ hz' hne (hquarter _ hz) (hquarter _ hz')

open Classical in
/-- The weight of the labels for which two cells have different directions (second moment). -/
lemma angle_weight : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (ι : Type) [Fintype ι] [DecidableEq ι]
    (cell : Sites .d2 L → ι) (X : Finset (Sites .d2 L)) (Ψ : Cfg (Sites .d2 L) → ℂ), Dummy X Ψ →
    ∀ (I I' : ι), I ≠ I' → ∀ (m : ℕ) (κ : ℝ), 4 ≤ m →
    m ≤ (cellSites cell X I).card → m ≤ (cellSites cell X I').card →
    (cellSites cell X I).card ≤ 22 * m → (cellSites cell X I').card ≤ 22 * m → 0 < κ → κ ≤ 1 →
    Integrable (fun ω : ι → Label (Sites .d2 L) =>
      if 4 * (ω I).2.card ≤ (cellSites cell X I).card ∧ 4 * (ω I').2.card ≤ (cellSites cell X I').card ∧
        κ ^ 2 < angle (dirVec (ω I).1) (dirVec (ω I').1) then ‖ampl cell X ω Ψ‖ ^ 2 else 0)
      (allMeasure (Sites .d2 L) ι) ∧
    ∫ ω, (if 4 * (ω I).2.card ≤ (cellSites cell X I).card ∧ 4 * (ω I').2.card ≤ (cellSites cell X I').card ∧
        κ ^ 2 < angle (dirVec (ω I).1) (dirVec (ω I').1) then ‖ampl cell X ω Ψ‖ ^ 2 else 0)
      ∂allMeasure (Sites .d2 L) ι ≤
      C / κ ^ 4 * (HubbardDoping.Spin.pairSum (cellSites cell X I ∪ cellSites cell X I') Ψ / (m : ℝ) ^ 2 +
        sqn Ψ / (m : ℝ) ^ 2) := by
  obtain ⟨C, hC, hang⟩ := large_angle 22
  refine ⟨C, hC, ?_⟩
  intro L _ ι _ _ cell X Ψ hΨ I I' hne m κ hm h1 h2 h3 h4 hκ hκ1
  have hdisj : Disjoint (cellSites cell X I) (cellSites cell X I') :=
    Finset.disjoint_left.mpr fun z hz hz' =>
      hne ((Finset.mem_filter.mp hz).2.1.symm.trans (Finset.mem_filter.mp hz').2.1)
  have hE := hang (Sites .d2 L) (cellSites cell X I) (cellSites cell X I') m κ Ψ hdisj hm h1 h2 h3 h4 hκ hκ1
  have h := HubbardDoping.Body.angle_integral cell X Ψ hΨ I I' hne κ _ (by
    unfold HubbardDoping.Body.angleCond
    convert hE)
  unfold HubbardDoping.Body.angleCond at h
  convert h

open Classical in
/-- The weight of the bad labels for one position of the hole. -/
theorem bad_site : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (ι : Type) [Fintype ι] [DecidableEq ι] (l : ℕ), 3 ≤ l →
    ∀ (t κ : ℝ), 0 < t → 0 < κ → κ ≤ 1 → ∀ (cell : Sites .d2 L → ι), CellShape l cell →
    ∀ (x : Sites .d2 L) (Y : Finset (Sites .d2 L)), (∀ z ∈ Y, ¬torusMaxDist x z ≤ 5 * l) →
    ∀ (Ψ : Cfg (Sites .d2 L) → ℂ), Dummy (insert x Y) Ψ →
    (∫ ω, (if BadAt l t κ cell Y ω x then ‖ampl cell (insert x Y) ω Ψ‖ ^ 2 else 0) ∂allMeasure (Sites .d2 L) ι) ≤
      C * ((1 / (t * (l : ℝ) ^ 2) + 1 / (κ ^ 4 * (l : ℝ) ^ 4)) *
        HubbardDoping.Spin.pairSum (boxAt (5 * l) x \ insert x Y) Ψ + sqn Ψ / (κ ^ 4 * (l : ℝ) ^ 4)) := by
  obtain ⟨C₀, hC₀, hangle⟩ := angle_weight
  refine ⟨30000 * (1 + C₀), by positivity, ?_⟩
  intro L _ ι _ _ l hl t κ ht hκ hκ1 cell hc x Y hY Ψ hΨ
  set X := insert x Y with hX
  set S := nearCells l cell x with hS
  set B := boxAt (5 * l) x \ X with hB
  set A := HubbardDoping.Spin.pairSum B Ψ with hA
  set m := l ^ 2 - 1 with hm
  have hl1 : 1 ≤ l := by omega
  have hl0 : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hm4 : 4 ≤ m := by have : 9 ≤ l ^ 2 := by nlinarith
                         omega
  have hmR : (m : ℝ) = (l : ℝ) ^ 2 - 1 := by
    rw [hm, Nat.cast_sub (by nlinarith)]; push_cast; ring
  have hml : 3 / 4 * (l : ℝ) ^ 2 ≤ (m : ℝ) := by rw [hmR]; nlinarith
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hpair0 : ∀ D : Finset (Sites .d2 L), 0 ≤ HubbardDoping.Spin.pairSum D Ψ := fun D =>
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun _ _ => by positivity
  have hA0 : 0 ≤ A := hpair0 B
  have hN0 : 0 ≤ sqn Ψ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hge : ∀ I ∈ S, m ≤ (cellSites cell X I).card := fun I hI => card_cellSites_ge hl1 hc hY hI
  have hlem : ∀ I ∈ S, (cellSites cell X I).card ≤ 22 * m := fun I hI => card_cellSites_le hl hc hI
  let F1 : ℝ → ι → (ι → Label (Sites .d2 L)) → ℝ := fun r I ω =>
    if r < ((ω I).2.card : ℝ) then ‖ampl cell X ω Ψ‖ ^ 2 else 0
  let F2 : ι → ι → (ι → Label (Sites .d2 L)) → ℝ := fun I I' ω => if I = I' then 0 else
    if 4 * (ω I).2.card ≤ (cellSites cell X I).card ∧ 4 * (ω I').2.card ≤ (cellSites cell X I').card ∧
        κ ^ 2 < angle (dirVec (ω I).1) (dirVec (ω I').1) then ‖ampl cell X ω Ψ‖ ^ 2 else 0
  have hF1 : ∀ r : ℝ, 0 < r → ∀ I ∈ S, Integrable (F1 r I) (allMeasure (Sites .d2 L) ι) ∧
      ∫ ω, F1 r I ω ∂allMeasure (Sites .d2 L) ι ≤ 2 / (r * m) * A := by
    intro r hr I hI
    obtain ⟨h1, h2⟩ := flip_weight cell X Ψ hΨ I hr hm0 (by exact_mod_cast hge I hI)
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (pairSum_mono (cellSites_subset hl1 hc hI) Ψ) (by positivity))⟩
  have hF2 : ∀ I ∈ S, ∀ I' ∈ S, Integrable (F2 I I') (allMeasure (Sites .d2 L) ι) ∧
      ∫ ω, F2 I I' ω ∂allMeasure (Sites .d2 L) ι ≤ C₀ / κ ^ 4 * (A / (m : ℝ) ^ 2 + sqn Ψ / (m : ℝ) ^ 2) := by
    intro I hI I' hI'
    by_cases hne : I = I'
    · have h0 : F2 I I' = fun _ => 0 := by funext ω; simp only [F2, ite_eq_left hne]
      rw [h0]
      exact ⟨integrable_zero _ _ _, by rw [integral_zero]; positivity⟩
    · have h0 : F2 I I' = fun ω => if 4 * (ω I).2.card ≤ (cellSites cell X I).card ∧
          4 * (ω I').2.card ≤ (cellSites cell X I').card ∧
          κ ^ 2 < angle (dirVec (ω I).1) (dirVec (ω I').1) then ‖ampl cell X ω Ψ‖ ^ 2 else 0 := by
        funext ω; simp only [F2, ite_eq_right hne]
      obtain ⟨h1, h2⟩ := hangle L ι cell X Ψ hΨ I I' hne m κ hm4 (hge I hI) (hge I' hI') (hlem I hI) (hlem I' hI') hκ hκ1
      rw [h0]
      refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity))⟩
      exact div_le_div_of_nonneg_right (pairSum_mono (Finset.union_subset (cellSites_subset hl1 hc hI)
        (cellSites_subset hl1 hc hI')) Ψ) (by positivity)
  have hq0 : (0 : ℝ) < (m : ℝ) / 4 := by positivity
  let G1 : (ι → Label (Sites .d2 L)) → ℝ := fun ω => ∑ I ∈ S, F1 t I ω
  let G2 : (ι → Label (Sites .d2 L)) → ℝ := fun ω => ∑ I ∈ S, F1 ((m : ℝ) / 4) I ω
  let G3 : (ι → Label (Sites .d2 L)) → ℝ := fun ω => ∑ I ∈ S, ∑ I' ∈ S, F2 I I' ω
  have hG1 : Integrable G1 (allMeasure (Sites .d2 L) ι) := integrable_finsetSum _ fun I hI => (hF1 t ht I hI).1
  have hG2 : Integrable G2 (allMeasure (Sites .d2 L) ι) := integrable_finsetSum _ fun I hI => (hF1 _ hq0 I hI).1
  have hG3 : Integrable G3 (allMeasure (Sites .d2 L) ι) :=
    integrable_finsetSum _ fun I hI => integrable_finsetSum _ fun I' hI' => (hF2 I hI I' hI').1
  have hF10 : ∀ r I ω, 0 ≤ F1 r I ω := fun r I ω => by dsimp only [F1]; split_ifs <;> positivity
  have hF20 : ∀ I I' ω, 0 ≤ F2 I I' ω := fun I I' ω => by dsimp only [F2]; split_ifs <;> positivity
  have hle : ∀ ω, (if BadAt l t κ cell Y ω x then ‖ampl cell X ω Ψ‖ ^ 2 else 0) ≤ G1 ω + G2 ω + G3 ω := by
    intro ω
    have hs1 : 0 ≤ G1 ω := Finset.sum_nonneg fun I _ => hF10 _ I ω
    have hs2 : 0 ≤ G2 ω := Finset.sum_nonneg fun I _ => hF10 _ I ω
    have hs3 : 0 ≤ G3 ω := Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => hF20 I I' ω
    split_ifs with hbad
    · rcases bad_cases hl1 hc hY hbad with ⟨I, hI, hf⟩ | ⟨I, hI, hf⟩ | ⟨I, hI, I', hI', hne, hd⟩
      · have h1 : F1 t I ω = ‖ampl cell X ω Ψ‖ ^ 2 := ite_eq_left hf
        have h2 : F1 t I ω ≤ G1 ω := Finset.single_le_sum (f := fun I => F1 t I ω) (fun I _ => hF10 _ I ω) hI
        linarith
      · have h1 : F1 ((m : ℝ) / 4) I ω = ‖ampl cell X ω Ψ‖ ^ 2 := ite_eq_left hf
        have h2 : F1 ((m : ℝ) / 4) I ω ≤ G2 ω :=
          Finset.single_le_sum (f := fun I => F1 ((m : ℝ) / 4) I ω) (fun I _ => hF10 _ I ω) hI
        linarith
      · have h1 : F2 I I' ω = ‖ampl cell X ω Ψ‖ ^ 2 := (ite_eq_right hne).trans (ite_eq_left hd)
        have h2 : F2 I I' ω ≤ ∑ I' ∈ S, F2 I I' ω :=
          Finset.single_le_sum (f := fun I' => F2 I I' ω) (fun I' _ => hF20 I I' ω) hI'
        have h3 : ∑ I' ∈ S, F2 I I' ω ≤ G3 ω := Finset.single_le_sum (f := fun I => ∑ I' ∈ S, F2 I I' ω)
          (fun I _ => Finset.sum_nonneg fun I' _ => hF20 I I' ω) hI
        linarith
    · linarith
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => by
    split_ifs <;> positivity) ((hG1.add hG2).add hG3) (Filter.Eventually.of_forall hle)).trans ?_
  have hcard : (S.card : ℝ) ≤ 121 := by exact_mod_cast card_nearCells_le hl1 hc x
  have hc0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hI1 : ∀ r : ℝ, 0 < r → ∫ ω, (∑ I ∈ S, F1 r I ω) ∂allMeasure (Sites .d2 L) ι ≤ 121 * (2 / (r * m) * A) := by
    intro r hr
    rw [integral_finsetSum _ fun I hI => (hF1 r hr I hI).1]
    refine (Finset.sum_le_sum fun I hI => (hF1 r hr I hI).2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  set v := C₀ / κ ^ 4 * (A / (m : ℝ) ^ 2 + sqn Ψ / (m : ℝ) ^ 2) with hv
  have hv0 : 0 ≤ v := by positivity
  have hI3 : ∫ ω, G3 ω ∂allMeasure (Sites .d2 L) ι ≤ 121 * (121 * v) := by
    dsimp only [G3]
    rw [integral_finsetSum _ fun I hI => integrable_finsetSum _ fun I' hI' => (hF2 I hI I' hI').1]
    refine (Finset.sum_le_sum fun I hI => (?_ : _ ≤ 121 * v)).trans ?_
    · rw [integral_finsetSum _ fun I' hI' => (hF2 I hI I' hI').1]
      refine (Finset.sum_le_sum fun I' hI' => (hF2 I hI I' hI').2).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard hv0
    · rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hsplit : ∫ ω, (G1 ω + G2 ω + G3 ω) ∂allMeasure (Sites .d2 L) ι =
      ∫ ω, G1 ω ∂allMeasure (Sites .d2 L) ι + ∫ ω, G2 ω ∂allMeasure (Sites .d2 L) ι +
        ∫ ω, G3 ω ∂allMeasure (Sites .d2 L) ι := by
    have h1 := integral_add (hG1.add hG2) hG3
    have h2 := integral_add hG1 hG2
    simp only [Pi.add_apply] at h1 h2
    rw [h1, h2]
  set a1 := 1 / (t * (l : ℝ) ^ 2) * A with ha1
  set a2 := 1 / (κ ^ 4 * (l : ℝ) ^ 4) * A with ha2
  set a3 := sqn Ψ / (κ ^ 4 * (l : ℝ) ^ 4) with ha3
  have ha10 : 0 ≤ a1 := by positivity
  have ha20 : 0 ≤ a2 := by positivity
  have ha30 : 0 ≤ a3 := by positivity
  have hm2 : 9 / 16 * (l : ℝ) ^ 4 ≤ (m : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hml 2
    nlinarith
  have hκ4 : κ ^ 4 ≤ 1 := pow_le_one₀ hκ.le hκ1
  have hinv : 1 / (m : ℝ) ^ 2 ≤ 16 / 9 / (l : ℝ) ^ 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have e1 : 2 / (t * m) * A ≤ 8 / 3 * a1 := by
    rw [ha1, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hA0
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hml ht.le
    linarith
  have e2 : 2 / ((m : ℝ) / 4 * m) * A ≤ 128 / 9 * a2 := by
    rw [ha2, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hA0
    have h1 : 2 / ((m : ℝ) / 4 * m) = 8 * (1 / (m : ℝ) ^ 2) := by field_simp; ring
    have h2 : 1 / (l : ℝ) ^ 4 ≤ 1 / (κ ^ 4 * (l : ℝ) ^ 4) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have := mul_le_mul_of_nonneg_right hκ4 (by positivity : (0 : ℝ) ≤ (l : ℝ) ^ 4)
      linarith
    have h3 : 16 / 9 / (l : ℝ) ^ 4 = 16 / 9 * (1 / (l : ℝ) ^ 4) := by ring
    rw [h1]
    linarith
  have e3 : v ≤ C₀ * (16 / 9 * (a2 + a3)) := by
    have h1 : v = C₀ * (1 / κ ^ 4 * (A + sqn Ψ) * (1 / (m : ℝ) ^ 2)) := by rw [hv]; ring
    have h2 : 16 / 9 * (a2 + a3) = 1 / κ ^ 4 * (A + sqn Ψ) * (16 / 9 / (l : ℝ) ^ 4) := by
      rw [ha2, ha3]; field_simp
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by positivity)) hC₀.le
  have hfin : 30000 * (1 + C₀) * ((1 / (t * (l : ℝ) ^ 2) + 1 / (κ ^ 4 * (l : ℝ) ^ 4)) * A + a3) =
      30000 * (1 + C₀) * (a1 + a2 + a3) := by rw [ha1, ha2]; ring
  rw [hfin]
  refine (le_of_eq hsplit).trans ((add_le_add (add_le_add (hI1 t ht) (hI1 _ hq0)) hI3).trans ?_)
  have p1 : 0 ≤ C₀ * a1 := by positivity
  have p2 : 0 ≤ C₀ * a2 := by positivity
  have p3 : 0 ≤ C₀ * a3 := by positivity
  nlinarith

end SquareTJ.Large31.Mean
