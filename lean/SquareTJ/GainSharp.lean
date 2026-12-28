-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainRare
import all HubbardDoping.Body.Bonds
import Mathlib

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


open scoped Classical

set_option maxHeartbeats 600000 in
/-- The large-angle tail improves the contribution of the mass from
the inverse second power of l to the inverse fourth power. -/
theorem sharp_site : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (ι : Type) [Fintype ι] [DecidableEq ι] (l : ℕ) (κ : ℝ)
      (cell : Sites .d2 L → ι) (x : Sites .d2 L) (Y : Region .d2 L)
      (Ψ : Cfg (Sites .d2 L) → ℂ), 3 ≤ l → 0 < κ → κ ≤ 1/4 → CellShape l cell →
      (∀ z ∈ Y, ¬torusMaxDist x z ≤ 5*l) → Dummy (insert x Y) Ψ →
      (∫ ω, (if BadAt l (κ^2 * (l:ℝ)^2) κ cell Y ω x then ‖ampl cell (insert x Y) ω Ψ‖^2 else 0)
       ∂allMeasure (Sites .d2 L) ι) ≤ C / (κ^4 * (l:ℝ)^4) *
         (HubbardDoping.Spin.pairSum (boxAt (5*l) x \ insert x Y) Ψ + sqn Ψ) := by
  obtain ⟨C,hC,hr⟩ := rare_bound
  refine ⟨121*3 + 121*121*C,by positivity,?_⟩
  intro L _ ι _ _ l κ cell x Y Ψ hl hκ hκ1 hc hY hΨ
  let t := κ^2 * (l:ℝ)^2
  have ht : 0 < t := by unfold t; positivity
  set X := insert x Y with hX
  set S := nearCells l cell x with hS
  set B := boxAt (5 * l) x \ X with hB
  set A := HubbardDoping.Spin.pairSum B Ψ with hA
  have hl1 : 1 ≤ l := by omega
  have hl0 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (show 2 ≤ l by omega)
  have hm1 : 1 ≤ l ^ 2 - 1 := by have : 4 ≤ l ^ 2 := by nlinarith
                                 omega
  have hmR : ((l ^ 2 - 1 : ℕ) : ℝ) = (l : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  have hml : 3 / 4 * (l : ℝ) ^ 2 ≤ ((l ^ 2 - 1 : ℕ) : ℝ) := by rw [hmR]; nlinarith
  have hm0 : (0 : ℝ) < ((l ^ 2 - 1 : ℕ) : ℝ) := by exact_mod_cast hm1
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
    Finset.sum_nonneg fun _ _ => by positivity
  have hN0 : 0 ≤ sqn Ψ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let F1 : ι → (ι → Label (Sites .d2 L)) → ℝ := fun I ω =>
    if t < ((ω I).2.card : ℝ) then ‖ampl cell X ω Ψ‖ ^ 2 else 0
  let F2 : ι → ι → (ι → Label (Sites .d2 L)) → ℝ := fun I J ω =>
    if rare κ cell X I J ω then ‖ampl cell X ω Ψ‖^2 else 0
  have hF1 : ∀ I ∈ S, Integrable (F1 I) (allMeasure (Sites .d2 L) ι) ∧
      ∫ ω, F1 I ω ∂allMeasure (Sites .d2 L) ι ≤ 8 / 3 / (t * (l : ℝ) ^ 2) * A := by
    intro I hI
    obtain ⟨h1, h2⟩ := flip_weight cell X Ψ hΨ I ht hm0
      (by exact_mod_cast card_cellSites_ge hl1 hc hY hI)
    refine ⟨h1, h2.trans ?_⟩
    refine mul_le_mul ?_ (pairSum_mono (cellSites_subset hl1 hc hI) Ψ)
      (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
        Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hml ht.le
    linarith
  have hF2 (I : ι) (hi : I ∈ S) (J : ι) (hj : J ∈ S) :
      Integrable (F2 I J) (allMeasure (Sites .d2 L) ι) ∧
      ∫ ω, F2 I J ω ∂allMeasure (Sites .d2 L) ι ≤ C / (κ^4 * (l:ℝ)^4) * (A + sqn Ψ) :=
    hr L ι l κ cell x Y Ψ hl hκ hκ1 hc hY hΨ I hi J hj
  let G : (ι → Label (Sites .d2 L)) → ℝ := fun ω =>
    ∑ I ∈ S, F1 I ω + ∑ I ∈ S, ∑ J ∈ S, F2 I J ω
  have hGint : Integrable G (allMeasure (Sites .d2 L) ι) :=
    (integrable_finsetSum _ fun I hI => (hF1 I hI).1).add
      (integrable_finsetSum _ fun I hI => integrable_finsetSum _ fun J hJ => (hF2 I hI J hJ).1)
  have hF10 : ∀ I ω, 0 ≤ F1 I ω := fun I ω => by dsimp only [F1]; split_ifs <;> positivity
  have hF20 : ∀ I J ω, 0 ≤ F2 I J ω := fun I J ω => by dsimp only [F2]; split_ifs <;> positivity
  have hle : ∀ ω, (if BadAt l t κ cell Y ω x then ‖ampl cell X ω Ψ‖ ^ 2 else 0) ≤ G ω := by
    intro ω
    have hs1 : 0 ≤ ∑ I ∈ S, F1 I ω := Finset.sum_nonneg fun I _ => hF10 I ω
    have hs2 : 0 ≤ ∑ I ∈ S, ∑ J ∈ S, F2 I J ω :=
      Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun J _ => hF20 I J ω
    unfold G
    split_ifs with hbad
    case neg => exact add_nonneg hs1 hs2
    by_cases hbig : ∃ I ∈ S, t < ((ω I).2.card : ℝ)
    · obtain ⟨I,hI,hi⟩ := hbig
      have he : ‖ampl cell X ω Ψ‖^2 = F1 I ω := (ite_eq_left hi).symm
      rw [he]
      exact le_add_of_le_of_nonneg (Finset.single_le_sum (fun J _ => hF10 J ω) hI) hs2
    push Not at hbig
    rcases bad_cases hl1 hc hY hbad with ⟨i,hi,ht'⟩ | ⟨i,hi,hm'⟩ | ⟨I,hI,J,hJ,hne,h1,h2,hang⟩
    · exact absurd ht' (not_lt.mpr (hbig i hi))
    · have ht_le : t ≤ ((l ^ 2 - 1 : ℕ) : ℝ) / 4 := by
        have h1 : κ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hκ.le hκ1 2
        have h2 : κ ^ 2 * (l : ℝ) ^ 2 ≤ (l : ℝ) ^ 2 / 16 := by nlinarith
        linarith
      exact absurd (lt_of_le_of_lt ht_le hm') (not_lt.mpr (hbig i hi))
    have hrare : rare κ cell X I J ω :=
      ⟨hne, h1, h2, by nlinarith⟩
    have he : ‖ampl cell X ω Ψ‖^2 = F2 I J ω := (ite_eq_left hrare).symm
    rw [he]
    refine le_add_of_nonneg_of_le hs1 ?_
    exact (Finset.single_le_sum (fun j _ => hF20 I j ω) hJ).trans
      (Finset.single_le_sum (f := fun i => ∑ j ∈ S, F2 i j ω)
        (fun i _ => Finset.sum_nonneg fun j _ => hF20 i j ω) hI)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => by
    split_ifs <;> positivity) hGint (Filter.Eventually.of_forall hle)).trans ?_
  have hcard : (S.card : ℝ) ≤ 121 := by exact_mod_cast card_nearCells_le hl1 hc x
  set r := 1 / (κ^4 * (l:ℝ)^4) * (A + sqn Ψ) with hrdef
  have hr0 : 0 ≤ r := by positivity
  have h1 : 8 / 3 / (t * (l:ℝ)^2) * A ≤ 3*r := by
    have hu : 8/3 * κ^2 ≤ (3:ℝ) := by nlinarith
    rw [hrdef]; unfold t
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hu hA0]
  have h2 : C / (κ^4 * (l:ℝ)^4) * (A+sqn Ψ) = C*r := by rw [hrdef]; ring
  unfold G
  rw [integral_add (integrable_finsetSum _ fun I hI => (hF1 I hI).1)
    (integrable_finsetSum _ fun I hI => integrable_finsetSum _ fun J hJ => (hF2 I hI J hJ).1),
    integral_finsetSum _ fun I hI => (hF1 I hI).1,
    integral_finsetSum _ fun I hI => integrable_finsetSum _ fun J hJ => (hF2 I hI J hJ).1]
  have ht1 := Finset.sum_le_sum fun I hi => (hF1 I hi).2.trans h1
  have ht2 := Finset.sum_le_sum fun I hi => (integral_finsetSum _ fun J hJ =>
    (hF2 I hi J hJ).1).le.trans (Finset.sum_le_sum fun J hj => (hF2 I hi J hj).2.trans_eq h2)
  refine (add_le_add ht1 ht2).trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  calc _ ≤ 121 * (3*r) + 121 * (121 * (C*r)) := by gcongr
    _ = _ := by rw [hrdef]; ring

end SquareTJ.Large31.Mean
