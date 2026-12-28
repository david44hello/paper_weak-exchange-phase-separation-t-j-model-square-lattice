-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.WallPrices
public import WeakExchange.Crude
import Mathlib

/-! # Spin-wall estimates summed over a finite purification -/

@[expose] public section
noncomputable section
namespace WeakExchange.Wall
open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface Crude

variable {d : Dim} {L : ℕ} [NeZero L] {ι κ H : Type} [Fintype κ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : H →ₗᵢ[ℝ] EuclideanSpace ℂ κ) (ψ : TJConf (Sites d L) → H)

def component (r : κ) (η : TJConf (Sites d L)) : ℂ := J (ψ η) r

omit [NeZero L] in
lemma sum_component_norm (η : TJConf (Sites d L)) :
    ∑ r, ‖component J ψ r η‖ ^ 2 = ‖ψ η‖ ^ 2 := by
  unfold component
  rw [← EuclideanSpace.norm_sq_eq, LinearIsometry.norm_map]

lemma sum_component_site (x : Sites d L) :
    ∑ r, Exclusion.siteWt (component J ψ r) x = Exclusion.siteWt ψ x := by
  unfold Exclusion.siteWt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  split_ifs <;> simp [*,sum_component_norm]

lemma sum_component_close (b : ℕ) (x : Sites d L) :
    ∑ r, closeHoleWt d b x (component J ψ r) = closeHoleWt d b x ψ := by
  unfold closeHoleWt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases h : η x = none ∧ ∃ z ∈ holes η, z ≠ x ∧ torusMaxDist x z ≤ b <;>
    simp [h,sum_component_norm]

lemma sum_component_bond (s : SignRule (Sites d L)) (x y : Sites d L) :
    ∑ r, ordCost s x y (component J ψ r) = ordCost s x y ψ := by
  unfold ordCost
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases hx : η x = none
  · by_cases hy : η y = none
    · simp [hx,hy,sum_component_norm]
    · simp only [hx,hy,↓reduceIte,← Finset.mul_sum,component]
      rw [← J.norm_map (ψ (swapAt x y η) - holeSign s x y η • ψ η), EuclideanSpace.norm_sq_eq]
      simp [map_sub,map_smul]
  · simp [hx]

lemma sum_component_pair (x y z : Sites d L) :
    ∑ r, singletIn y z (fun η => η x = none) (component J ψ r) =
      singletIn y z (fun η => η x = none) ψ := by
  unfold singletIn
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases h : η x = none ∧ η y ≠ none ∧ η z ≠ none
  · simp only [ite_eq_left h,← Finset.sum_div,component]
    rw [← J.norm_map (ψ (swapAt y z η) - ψ η), EuclideanSpace.norm_sq_eq]
    simp [map_sub]
  · simp [h]

lemma sum_component_sigma (l : ℕ) (x : Sites d L) :
    ∑ r, sigmaAt d l x (component J ψ r) = sigmaAt d l x ψ := by
  have ha (U V : Region d L) :
      ∑ r, ∑ y ∈ U, ∑ z ∈ V, singletIn y z (fun η => η x = none) (component J ψ r) =
        ∑ y ∈ U, ∑ z ∈ V, singletIn y z (fun η => η x = none) ψ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => sum_component_pair J ψ x y z
  simp only [sigmaAt,Finset.sum_add_distrib,← Finset.mul_sum,ha,sum_component_close]

variable [Fintype ι] [DecidableEq ι]

/-- The four estimates use constants independent of the auxiliary dimension.
For a given draw use its partition and take ψ to be the corresponding read state. -/
theorem ensemble_prices (d : Dim) :
    ∃ Cm Cw Ce : ℝ, 0 < Cm ∧ 0 < Cw ∧ 0 < Ce ∧
      ∀ {L : ℕ} [NeZero L] {ι κ H : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
        [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        (J : H →ₗᵢ[ℝ] EuclideanSpace ℂ κ) (ψ : TJConf (Sites d L) → H)
        {l : ℕ} (cell : Sites d L → ι) (A : Finset ι),
        5 ≤ l → IsCellPartition d l cell A →
        (∀ x, ∑ r, markPrice cell A (component J ψ r) x ≤ Cm * sigmaAt d l x ψ) ∧
        (∀ x y (hx : cell x ∈ A) (hy : cell y ∈ A), cell x = cell y → x ≠ y →
          ∑ r, exteriorPrice cell A (component J ψ r) x y hx hy ≤
            ordCost (stdSign _) x y ψ + ordCost (stdSign _) y x ψ) ∧
        (∀ x y (hx : cell x ∈ A) (hy : cell y ∈ A), cell x ≠ cell y →
          (torusGraph d.toNat L).Adj x y →
          ∑ r, exteriorPrice cell A (component J ψ r) x y hx hy ≤ Cw *
            (ordCost (stdSign _) x y ψ + ordCost (stdSign _) y x ψ +
              Exclusion.siteWt ψ x / (l:ℝ)^d.toNat + sigmaAt d l x ψ + sigmaAt d l y ψ)) ∧
        (∀ x y (hy : cell y ∈ A), cell x ∉ A → (torusGraph d.toNat L).Adj x y →
          ∑ r, surfacePrice cell A (component J ψ r) x y hy ≤ Ce *
            (ordCost (stdSign _) x y ψ + ordCost (stdSign _) y x ψ +
              Exclusion.siteWt ψ x / (l:ℝ)^d.toNat + Exclusion.siteWt ψ y / (l:ℝ)^d.toNat +
              sigmaAt d l x ψ + sigmaAt d l y ψ)) := by
  obtain ⟨Cm,hm,hm'⟩ := markPrice_le d
  obtain ⟨Cw,hw,hw'⟩ := exteriorPrice_le d
  obtain ⟨Ce,he,he'⟩ := surfacePrice_le d
  refine ⟨Cm,Cw,max 2 Ce + 1,hm,hw,by positivity,?_⟩
  intro L _ ι κ H _ _ _ _ _ J ψ l cell A hl ha
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    refine (Finset.sum_le_sum fun r _ => hm' cell A hl ha (component J ψ r) x).trans_eq ?_
    rw [← Finset.mul_sum,sum_component_sigma]
  · intro x y hx hy hc hxy
    refine (Finset.sum_le_sum fun r _ =>
      freePrice_le cell A (component J ψ r) x y hx hy hc hxy).trans_eq ?_
    rw [Finset.sum_add_distrib,sum_component_bond,sum_component_bond]
  · intro x y hx hy hc hadj
    refine (Finset.sum_le_sum fun r _ =>
      hw' cell A hl ha (component J ψ r) x y hx hy hc hadj).trans_eq ?_
    simp only [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_div,
      sum_component_site,sum_component_bond,sum_component_sigma]
  · intro x y hy hx hadj
    refine edge_bound_of_lemma_8_5 he.le (by omega : 1 ≤ l) hadj ψ ?_
    refine (Finset.sum_le_sum fun r _ =>
      he' cell A hl ha (component J ψ r) x y hy hx hadj).trans ?_
    simp only [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_div,
      sum_component_site,sum_component_bond,sum_component_sigma]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by split <;> positivity)

end WeakExchange.Wall
