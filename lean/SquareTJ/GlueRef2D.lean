-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Statements2D
public import SquareTJ.NoReadLaw2D
public import WeakExchange.Thermo
public import WeakExchange.Continuity
public import WeakExchange.PressureLimit
public import WeakExchange.Critical
public import WeakExchange.Absorb
public import WeakExchange.EmptyPrice
public import WeakExchange.ManyCollar
public import WeakExchange.SnapVolume
public import WeakExchange.GluePriceExchange
public import WeakExchange.CellBudget
import Mathlib

/-!
# Reference State, Translation Covariance, and Empty-Cell Bounds for 2D Gluing (`SquareTJ.GlueRef2D`)

Proves the parts of the proof of Proposition 7.3 (`prop:glue2`) that use neither Theorem 3.1 nor
Proposition 6.1. Proposition 7.3 itself is not proved here, see `SquareTJ.GlueLaw2D`.
1. **Part 1 — Finite-volume ground-state pressure `p_L` & sector-`h_*` reference state `Φ`**:
   - `surfaceEnergy_univ_eq_localGrand`: on `Finset.univ`, `surfaceEnergy = localGrand`.
   - `exists_surfaceEnergy_univ_isLeast`: finite-dimensional compactness yields the exact
     minimum `(-p_L) * vol .d2 R Finset.univ` (`IsLeast`).
   - `nsq_eq_sum_projSector` & `localGrand_univ_eq_sum_projSector`: orthogonal decomposition across
     hole-number sectors.
   - `p_L_le_of_uniform_pressure` & `exists_ref_state_2d`: constructs `Φ : Wave .d2 L` in fixed
     hole sector `h_* = ⌊cutoff .d2 J (8 * b) * L^2⌋₊` with `nsq Φ = 1`, `p_L ≤ R^4 * p_site + ε`,
     and `surfaceEnergy .d2 R (R ^ 2 * m) Finset.univ Φ ≤ min ((-p_L + ε) * vol) (ε * vol)`.
2. **Part 2 — Exact translation covariance of `translateWave`**:
   - `translateWave_add_eq_smul`: `translateWave (a + b) Φ = ± translateWave b (translateWave a Φ)`.
   - `singlets_translateWave` & `surfaceEnergy_univ_translateWave`: exact invariance of global
     `surfaceEnergy .d2 R m Finset.univ` under `translateWave a`.
3. **Part 3 — Boundary empty-cell sum bound & conservation of the number of holes**:
   - `empty_sum_bound_2d`: proves `∑ Q ∈ QO, vEmptyNoRead2D ... g Q ≤ B * b * s₁² * |B_r| + C_nb * ∑_{B_r} min(γ₂, s₁²)`
     from `WeakExchange.empty_price_physical .d2`.
   - `global_rawEmptyVolume_le`: a bound for the volume of the empty cells of one pair. The bound
     `nuEmpty2D p l q K τ η Φ ≤ 16 * b` is derived from it in
     `GlueHelpers2D.nuEmpty2D_le_of_sector`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.GlueRef2D

open Filter Topology MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Matrix ComplexOrder

/-! ### Part 1: Finite-volume ground-state pressure `p_L` and sector-`h_*` reference state `Φ` -/

section FiniteVolumeGroundState

variable {L : ℕ} [NeZero L]

lemma boundary_univ_empty (d : Dim) (L : ℕ) [NeZero L] :
    boundary d L (Finset.univ : Region d L) = ∅ := by
  ext e
  simp [boundary]

lemma surfaceEnergy_univ_eq_localGrand (hL : 4 ≤ L) (R m : ℝ) (Ψ : Wave .d2 L) :
    surfaceEnergy .d2 R m Finset.univ Ψ = localGrand .d2 R m Finset.univ Ψ := by
  rw [surface_local_eq .d2 hL, boundary_univ_empty]
  simp

/-- Projection of a wave function `Ψ : Wave .d2 L` onto the `h`-hole sector. -/
def projSector (h : ℕ) (Ψ : Wave .d2 L) : Wave .d2 L :=
  fun η => if (holes η).card = h then Ψ η else 0

lemma projSector_sector (h : ℕ) (Ψ : Wave .d2 L) : sector .d2 L h (projSector h Ψ) := by
  intro η hne
  simp [projSector, hne]

lemma holes_card_le_torusSites (η : TJConf (Sites .d2 L)) :
    (holes η).card ≤ torusSites .d2 L := by
  have h1 : (holes η).card ≤ (Finset.univ : Finset (Sites .d2 L)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rwa [Finset.card_univ, card_site] at h1

lemma nsq_eq_sum_projSector (Ψ : Wave .d2 L) :
    nsq Ψ = ∑ h ∈ Finset.range (torusSites .d2 L + 1), nsq (projSector h Ψ) := by
  unfold nsq projSector
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  have hm : (holes η).card ∈ Finset.range (torusSites .d2 L + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (holes_card_le_torusSites η))
  rw [Finset.sum_eq_single (holes η).card]
  · simp
  · intro h _ hne; simp [Ne.symm hne]
  · intro h; exact absurd hm h

lemma holes_swapAt_card {x y : Sites .d2 L} (η : TJConf (Sites .d2 L)) :
    (holes (swapAt x y η)).card = (holes η).card := by
  let e : Sites .d2 L ≃ Sites .d2 L := Equiv.swap x y
  have hmap : holes (swapAt x y η) = (holes η).map e.toEmbedding := by
    ext z
    simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · intro hz
      refine ⟨e z, ?_, by simp [e]⟩
      by_cases hzx : z = x
      · subst hzx; simpa [e, Crossover.swapAt_fst] using hz
      · by_cases hzy : z = y
        · subst hzy; simpa [e, Crossover.swapAt_snd] using hz
        · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
          rwa [Crossover.swapAt_of_ne hzx hzy] at hz
    · rintro ⟨w, hw, rfl⟩
      by_cases hwx : w = x
      · subst hwx; simpa [e, Crossover.swapAt_snd] using hw
      · by_cases hwy : w = y
        · subst hwy; simpa [e, Crossover.swapAt_fst] using hw
        · rw [Equiv.swap_apply_of_ne_of_ne hwx hwy, Crossover.swapAt_of_ne hwx hwy]
          exact hw
  rw [hmap, Finset.card_map]

lemma ordCost_eq_sum_projSector (x y : Sites .d2 L) (Ψ : Wave .d2 L) :
    ordCost (stdSign (Sites .d2 L)) x y Ψ =
      ∑ h ∈ Finset.range (torusSites .d2 L + 1),
        ordCost (stdSign (Sites .d2 L)) x y (projSector h Ψ) := by
  unfold ordCost
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  have hm : (holes η).card ∈ Finset.range (torusSites .d2 L + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (holes_card_le_torusSites η))
  rw [Finset.sum_eq_single (holes η).card]
  · simp [projSector, holes_swapAt_card]
  · intro h _ hne
    have h1 : (holes η).card ≠ h := Ne.symm hne
    have h2 : (holes (swapAt x y η)).card ≠ h := by rw [holes_swapAt_card]; exact h1
    split_ifs <;> simp [projSector, h1, h2]
  · intro h; exact absurd hm h

lemma qf_singletMat_eq_sum_projSector (x y : Sites .d2 L) (Ψ : Wave .d2 L) :
    qf (singletMat x y) Ψ =
      ∑ h ∈ Finset.range (torusSites .d2 L + 1), qf (singletMat x y) (projSector h Ψ) := by
  simp_rw [Crossover.qf_singletMat]
  unfold Crossover.sngl
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  have hm : (holes η).card ∈ Finset.range (torusSites .d2 L + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (holes_card_le_torusSites η))
  rw [Finset.sum_eq_single (holes η).card]
  · simp [projSector, holes_swapAt_card]
  · intro h _ hne
    have h1 : (holes η).card ≠ h := Ne.symm hne
    have h2 : (holes (swapAt x y η)).card ≠ h := by rw [holes_swapAt_card]; exact h1
    split_ifs <;> simp [projSector, h1, h2]
  · intro h; exact absurd hm h

lemma occupation_univ_eq_sum_projSector (Ψ : Wave .d2 L) :
    occupation .d2 Finset.univ Ψ =
      ∑ h ∈ Finset.range (torusSites .d2 L + 1), occupation .d2 Finset.univ (projSector h Ψ) := by
  unfold occupation
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  have hm : (holes η).card ∈ Finset.range (torusSites .d2 L + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (holes_card_le_torusSites η))
  rw [Finset.sum_eq_single (holes η).card]
  · simp [projSector]
  · intro h _ hne; simp [projSector, Ne.symm hne]
  · intro h; exact absurd hm h

lemma localGrand_univ_eq_sum_projSector (R m : ℝ) (Ψ : Wave .d2 L) :
    localGrand .d2 R m Finset.univ Ψ =
      ∑ h ∈ Finset.range (torusSites .d2 L + 1),
        localGrand .d2 R m Finset.univ (projSector h Ψ) := by
  unfold localGrand
  have hkin : kinetic .d2 Finset.univ Ψ =
      ∑ h ∈ Finset.range (torusSites .d2 L + 1), kinetic .d2 Finset.univ (projSector h Ψ) := by
    unfold kinetic
    calc ∑ e ∈ bonds .d2 L Finset.univ, ordCost (stdSign (Sites .d2 L)) e.1 e.2 Ψ
        = ∑ e ∈ bonds .d2 L Finset.univ, ∑ h ∈ Finset.range (torusSites .d2 L + 1),
            ordCost (stdSign (Sites .d2 L)) e.1 e.2 (projSector h Ψ) :=
          Finset.sum_congr rfl fun e _ => ordCost_eq_sum_projSector e.1 e.2 Ψ
      _ = _ := Finset.sum_comm
  have hsing : singlets .d2 Finset.univ Ψ =
      ∑ h ∈ Finset.range (torusSites .d2 L + 1), singlets .d2 Finset.univ (projSector h Ψ) := by
    unfold singlets
    calc (∑ e ∈ bonds .d2 L Finset.univ, qf (singletMat e.1 e.2) Ψ) / 2
        = (∑ e ∈ bonds .d2 L Finset.univ, ∑ h ∈ Finset.range (torusSites .d2 L + 1),
            qf (singletMat e.1 e.2) (projSector h Ψ)) / 2 := by
          congr 1; exact Finset.sum_congr rfl fun e _ => qf_singletMat_eq_sum_projSector e.1 e.2 Ψ
      _ = _ := by rw [Finset.sum_comm, Finset.sum_div]
  rw [hkin, nsq_eq_sum_projSector Ψ, hsing, occupation_univ_eq_sum_projSector Ψ]
  simp_rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

lemma exists_surfaceEnergy_univ_isLeast {R : ℝ} (hR : 0 < R) (m : ℝ) :
    ∃ p_L : ℝ,
      IsLeast
        (Set.image (fun Ψ' : Wave .d2 L => surfaceEnergy .d2 R m Finset.univ Ψ')
          {Ψ' : Wave .d2 L | nsq Ψ' = 1})
        ((-p_L) * vol .d2 R (Finset.univ : Region .d2 L)) := by
  let S : Set (Wave .d2 L) := {Ψ' : Wave .d2 L | nsq Ψ' = 1}
  have hS_ne : S.Nonempty := by
    let η₀ : TJConf (Sites .d2 L) := fun _ => none
    refine ⟨fun η => if η = η₀ then 1 else 0, ?_⟩
    change nsq (fun η => if η = η₀ then 1 else 0) = 1
    unfold nsq
    rw [Finset.sum_eq_single η₀]
    · simp
    · intro η _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ η₀) h
  have hnsq_cont : Continuous (fun Ψ : Wave .d2 L => nsq Ψ) := by
    unfold nsq
    exact continuous_finsetSum _ fun η _ => (continuous_apply η).norm.pow 2
  have hS_closed : IsClosed S := isClosed_eq hnsq_cont continuous_const
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Wave .d2 L)]
    refine ⟨1, fun Ψ hΨ => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro η
    have hsq : ‖Ψ η‖ ^ 2 ≤ 1 := by
      have hle : ‖Ψ η‖ ^ 2 ≤ nsq Ψ :=
        Finset.single_le_sum (f := fun ξ => ‖Ψ ξ‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ η)
      exact hle.trans hΨ.le
    nlinarith [norm_nonneg (Ψ η)]
  have hS_compact : IsCompact S :=
    Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hE_cont : Continuous (fun Ψ : Wave .d2 L => surfaceEnergy .d2 R m Finset.univ Ψ) := by
    unfold surfaceEnergy
    have hord : ∀ x y : Sites .d2 L,
        Continuous (fun Ψ : Wave .d2 L => ordCost (stdSign (Sites .d2 L)) x y Ψ) := fun x y => by
      unfold ordCost
      refine continuous_finsetSum _ fun η _ => ?_
      split_ifs
      · exact (continuous_apply η).norm.pow 2
      · exact continuous_const.mul
          (((continuous_apply (swapAt x y η) : Continuous fun Ψ : Wave .d2 L => Ψ (swapAt x y η)).sub
          ((continuous_const (y := holeSign (stdSign (Sites .d2 L)) x y η)).smul (continuous_apply η))).norm.pow 2)
      · exact continuous_const
    have hsg : ∀ x y : Sites .d2 L, Continuous (fun Ψ : Wave .d2 L => qf (singletMat x y) Ψ) :=
      fun x y => by
        simp_rw [Crossover.qf_singletMat]
        unfold Crossover.sngl
        refine continuous_finsetSum _ fun η _ => ?_
        split_ifs
        · exact ((((continuous_apply (swapAt x y η) : Continuous fun Ψ : Wave .d2 L => Ψ (swapAt x y η)).sub
            (continuous_apply η)).norm.pow 2).div_const 4)
        · exact continuous_const
    have hkin_c : Continuous (fun Ψ : Wave .d2 L => kinetic .d2 Finset.univ Ψ) := by
      unfold kinetic
      exact continuous_finsetSum _ fun e _ => hord e.1 e.2
    have hocc_c : Continuous (fun Ψ : Wave .d2 L => occupation .d2 Finset.univ Ψ) := by
      unfold occupation
      exact continuous_finsetSum _ fun ξ _ => continuous_const.mul ((continuous_apply ξ).norm.pow 2)
    have hsing_c : Continuous (fun Ψ : Wave .d2 L => singlets .d2 Finset.univ Ψ) := by
      unfold singlets
      exact (continuous_finsetSum _ fun e _ => hsg e.1 e.2).div_const 2
    exact ((continuous_const.mul hkin_c).sub (continuous_const.mul hocc_c)).add
      (((continuous_const.mul hnsq_cont).sub hsing_c).div_const _)
  obtain ⟨Ψ₀, hΨ₀S, hΨ₀min⟩ := hS_compact.exists_isMinOn hS_ne hE_cont.continuousOn
  have hvol_pos : 0 < vol .d2 R (Finset.univ : Region .d2 L) := by
    unfold vol
    have hcard : 0 < (Finset.univ : Region .d2 L).card := by
      rw [Finset.card_univ, card_site]
      exact pow_pos (NeZero.pos L) _
    positivity
  refine ⟨-(surfaceEnergy .d2 R m Finset.univ Ψ₀ / vol .d2 R (Finset.univ : Region .d2 L)), ?_⟩
  have heq : -(-(surfaceEnergy .d2 R m Finset.univ Ψ₀ / vol .d2 R (Finset.univ : Region .d2 L))) *
      vol .d2 R (Finset.univ : Region .d2 L) = surfaceEnergy .d2 R m Finset.univ Ψ₀ := by
    rw [neg_neg, div_mul_cancel₀ _ hvol_pos.ne']
  rw [heq]
  exact ⟨⟨Ψ₀, hΨ₀S, rfl⟩, by rintro _ ⟨Ψ', hΨ'S, rfl⟩; exact hΨ₀min hΨ'S⟩

/-- Lower bound on `torusGrand` in sector `h` from `finiteEnergy` (scaling to arbitrary norm). -/
lemma torusGrand_ge_finiteEnergy {J m : ℝ} (_hJ : 0 < J) (hL : IsEvenTorusSize L)
    {h : ℕ} (hh : h ≤ torusSites .d2 L) {f : Wave .d2 L} (hf : sector .d2 L h f) :
    (finiteEnergy .d2 J L h - m * holeDensity .d2 L h) * (torusSites .d2 L : ℝ) * nsq f ≤
      torusGrand .d2 L J m h f := by
  open Classical in
  have hN_pos : (0 : ℝ) < (torusSites .d2 L : ℝ) := by
    unfold torusSites; push_cast; exact pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) _
  have hqf_ge : torusF .d2 L (4 / J) h * nsq f ≤
      qf (tjMat (stdSign (Sites .d2 L)) (torusGraph Dim.d2.toNat L) J) f := by
    rw [torusF_eq .d2 L hL (4 / J) h hh]
    have hex : exchangeJ (4 / J) = J := exchange_of_inverse J
    change eTJ (torusGraph Dim.d2.toNat L) (exchangeJ (4 / J)) h * nsq f ≤ _
    rw [hex]
    exact bot_mul_nsq_le (tjMat (stdSign (Sites .d2 L)) (torusGraph Dim.d2.toNat L) J)
      (fun ξ => (holes ξ).card = h) hf
  have hval : torusGrand .d2 L J m h f =
      qf (tjMat (stdSign (Sites .d2 L)) (torusGraph Dim.d2.toNat L) J) f +
      (2 * Dim.d2.toReal * h - torusF .d2 L (4 / J) 0 - m * h) * nsq f := by
    unfold torusGrand grand
    simp
  have hlhs : (finiteEnergy .d2 J L h - m * holeDensity .d2 L h) * (torusSites .d2 L : ℝ) * nsq f =
      torusF .d2 L (4 / J) h * nsq f +
      (2 * Dim.d2.toReal * h - torusF .d2 L (4 / J) 0 - m * h) * nsq f := by
    rw [finiteEnergy_eq, torusY, excessY, holeDensity]
    field_simp [hN_pos.ne']
    ring
  linarith [hqf_ge, hval, hlhs]

/-- On an even torus `L`, any uniform lower bound `∀ h, -p_site - ε₁ ≤ finiteEnergy - m * holeDensity`
yields `p_L ≤ R^4 * (p_site + ε₁) + 8 / L` for the global finite-volume ground-state pressure `p_L`. -/
lemma p_L_le_of_uniform_pressure {J m p_site ε₁ p_L : ℝ}
    (hJ : 0 < J) (hL : IsEvenTorusSize L)
    (hunif : ∀ h ≤ torusSites .d2 L,
      -p_site - ε₁ ≤ finiteEnergy .d2 J L h - m * holeDensity .d2 L h)
    (hleast : let R := polaronR .d2 (4 / J);
      IsLeast
        (Set.image (fun Ψ' : Wave .d2 L => surfaceEnergy .d2 R (R ^ 2 * m) Finset.univ Ψ')
          {Ψ' : Wave .d2 L | nsq Ψ' = 1})
        ((-p_L) * vol .d2 R (Finset.univ : Region .d2 L))) :
    let R := polaronR .d2 (4 / J)
    p_L ≤ R ^ 2 * R ^ Dim.d2.toNat * (p_site + ε₁) + 8 / (L : ℝ) := by
  intro R
  have hR : 0 < R := polaronR_pos .d2 (div_pos (by norm_num) hJ)
  have hvol_eq : vol .d2 R (Finset.univ : Region .d2 L) =
      (torusSites .d2 L : ℝ) / R ^ Dim.d2.toNat := by
    unfold vol; rw [Finset.card_univ, card_site]; rfl
  have hvol_pos : 0 < vol .d2 R (Finset.univ : Region .d2 L) := by
    rw [hvol_eq]
    have hN : (0 : ℝ) < (torusSites .d2 L : ℝ) := by
      unfold torusSites; push_cast; exact pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) _
    positivity
  obtain ⟨Ψ₀, hΨ₀, hE₀⟩ := hleast.1
  have hnsq₀ : nsq Ψ₀ = 1 := hΨ₀
  have hge : -(R ^ 2 * R ^ Dim.d2.toNat * (p_site + ε₁) + 8 / (L : ℝ)) *
      vol .d2 R (Finset.univ : Region .d2 L) ≤
      surfaceEnergy .d2 R (R ^ 2 * m) Finset.univ Ψ₀ := by
    rw [surfaceEnergy_univ_eq_localGrand hL.1, localGrand_univ_eq_sum_projSector]
    have hsec : ∀ h ∈ Finset.range (torusSites .d2 L + 1),
        (-(R ^ 2 * R ^ Dim.d2.toNat * (p_site + ε₁) + 8 / (L : ℝ)) *
          vol .d2 R (Finset.univ : Region .d2 L)) * nsq (projSector h Ψ₀) ≤
        localGrand .d2 R (R ^ 2 * m) Finset.univ (projSector h Ψ₀) := by
      intro h hh
      have hle : h ≤ torusSites .d2 L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
      have hdiff := (abs_le.mp (Absorb.localGrand_torusGrand_diff_le .d2 hL hJ m
        (projSector_sector h Ψ₀))).1
      have htg := torusGrand_ge_finiteEnergy (m := m) hJ hL hle (projSector_sector h Ψ₀)
      have hun := hunif h hle
      have hnn : 0 ≤ (torusSites .d2 L : ℝ) * nsq (projSector h Ψ₀) :=
        mul_nonneg (Nat.cast_nonneg _) (nsq_nonneg _)
      have h1 : (-p_site - ε₁) * (torusSites .d2 L : ℝ) * nsq (projSector h Ψ₀) ≤
          torusGrand .d2 L J m h (projSector h Ψ₀) := by
        have hm := mul_le_mul_of_nonneg_right hun hnn
        linarith only [hm, htg,
          show (-p_site - ε₁) * ((torusSites .d2 L : ℝ) * nsq (projSector h Ψ₀)) =
            (-p_site - ε₁) * (torusSites .d2 L : ℝ) * nsq (projSector h Ψ₀) by ring,
          show (finiteEnergy .d2 J L h - m * holeDensity .d2 L h) *
              ((torusSites .d2 L : ℝ) * nsq (projSector h Ψ₀)) =
            (finiteEnergy .d2 J L h - m * holeDensity .d2 L h) *
              (torusSites .d2 L : ℝ) * nsq (projSector h Ψ₀) by ring]
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg R)
      have hscale : R ^ 2 * ((-p_site - ε₁) * (torusSites .d2 L : ℝ) * nsq (projSector h Ψ₀)) =
          (-(R ^ 2 * R ^ Dim.d2.toNat * (p_site + ε₁)) * vol .d2 R (Finset.univ : Region .d2 L)) *
            nsq (projSector h Ψ₀) := by
        rw [hvol_eq]
        field_simp [hR.ne']
        ring
      have h8 : ((4 * (Dim.d2.toNat : ℕ) : ℝ) / (L : ℝ)) = 8 / (L : ℝ) := by
        norm_num [Dim.toNat]
      rw [h8] at hdiff
      linarith only [hdiff, h2, hscale]
    calc -(R ^ 2 * R ^ Dim.d2.toNat * (p_site + ε₁) + 8 / (L : ℝ)) *
          vol .d2 R (Finset.univ : Region .d2 L)
        = (-(R ^ 2 * R ^ Dim.d2.toNat * (p_site + ε₁) + 8 / (L : ℝ)) *
            vol .d2 R (Finset.univ : Region .d2 L)) *
          ∑ h ∈ Finset.range (torusSites .d2 L + 1), nsq (projSector h Ψ₀) := by
            rw [← nsq_eq_sum_projSector Ψ₀, hnsq₀, mul_one]
      _ = ∑ h ∈ Finset.range (torusSites .d2 L + 1),
          (-(R ^ 2 * R ^ Dim.d2.toNat * (p_site + ε₁) + 8 / (L : ℝ)) *
            vol .d2 R (Finset.univ : Region .d2 L)) * nsq (projSector h Ψ₀) := Finset.mul_sum _ _ _
      _ ≤ ∑ h ∈ Finset.range (torusSites .d2 L + 1),
          localGrand .d2 R (R ^ 2 * m) Finset.univ (projSector h Ψ₀) := Finset.sum_le_sum hsec
  change surfaceEnergy .d2 R (R ^ 2 * m) Finset.univ Ψ₀ = (-p_L) * vol .d2 R Finset.univ at hE₀
  rw [hE₀] at hge
  have hneg : -(R ^ 2 * R ^ Dim.d2.toNat * (p_site + ε₁) + 8 / (L : ℝ)) ≤ -p_L :=
    le_of_mul_le_mul_right hge hvol_pos
  linarith

/-- Eventual existence of the fixed-sector reference state `Φ : Wave .d2 L` (`h_* = ⌊cutoff(8b) L^2⌋₊`)
together with the exact global minimum pressure `p_L`, satisfying `p_L ≤ R^4 * p_site + ε`,
`surfaceEnergy Φ ≤ (-p_L + ε) * vol(Λ)`, and `surfaceEnergy Φ ≤ ε * vol(Λ)`. -/
theorem exists_ref_state_2d {J b m ε : ℝ} (hJ : 0 < J) (hb : 0 < b) (hb8 : b < 1 / 8)
    (hcut_le : cutoff .d2 J (8 * b) ≤ 1)
    (hsup : Supports (energy .d2 J) (cutoff .d2 J (8 * b)) m) (hε : 0 < ε) :
    let R := polaronR .d2 (4 / J)
    let p_site := pressure (energy .d2 J) (cutoff .d2 J (8 * b)) m
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      ∃ (p_L : ℝ) (Φ : Wave .d2 L),
        IsLeast
          (Set.image (fun Ψ' : Wave .d2 L => surfaceEnergy .d2 R (R ^ 2 * m) Finset.univ Ψ')
            {Ψ' : Wave .d2 L | nsq Ψ' = 1})
          ((-p_L) * vol .d2 R (Finset.univ : Region .d2 L)) ∧
        p_L ≤ R ^ 2 * R ^ Dim.d2.toNat * p_site + ε ∧
        sector .d2 L ⌊cutoff .d2 J (8 * b) * (torusSites .d2 L : ℝ)⌋₊ Φ ∧
        nsq Φ = 1 ∧
        surfaceEnergy .d2 R (R ^ 2 * m) Finset.univ Φ ≤
          (-p_L + ε) * vol .d2 R (Finset.univ : Region .d2 L) ∧
        surfaceEnergy .d2 R (R ^ 2 * m) Finset.univ Φ ≤
          ε * vol .d2 R (Finset.univ : Region .d2 L) := by
  intro R p_site
  have hR : 0 < R := polaronR_pos .d2 (by positivity)
  have hR4 : 0 < R ^ 2 * R ^ Dim.d2.toNat := by positivity
  have hthermo := (thermodynamic .d2 hJ).1
  have hx0 : 0 < cutoff .d2 J (8 * b) := (below_edge .d2 hJ (by linarith) (by linarith)).1
  have hxIcc : cutoff .d2 J (8 * b) ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0.le, hcut_le⟩
  let δ_e : ℝ := ε / (8 * (R ^ 2 * R ^ Dim.d2.toNat))
  have hδ_e : 0 < δ_e := by dsimp only [δ_e]; positivity
  have hunif := uniform_pressure hthermo hsup δ_e hδ_e
  obtain ⟨N₁, hN₁⟩ := local_uniform hthermo hxIcc hδ_e
  let N_L : ℕ := max (max N₁ 4) (max (⌈32 / ε⌉₊ + 1) (max (⌈(|m| + 1) / δ_e⌉₊ + 1) (N₁ + 2)))
  filter_upwards [hunif, eventually_ge_atTop N_L] with L hunifL hLbig
  intro _ hEven
  obtain ⟨p_L, hleast⟩ := exists_surfaceEnergy_univ_isLeast (L := L) hR (R ^ 2 * m)
  have hL_N1 : N₁ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hLbig)
  have hL_eps : 32 / ε ≤ (L : ℝ) := by
    have h1 : ⌈32 / ε⌉₊ ≤ L := by
      have := (le_max_left _ _).trans ((le_max_right _ _).trans hLbig)
      omega
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  have hL_m : (|m| + 1) / δ_e ≤ (L : ℝ) := by
    have h1 : ⌈(|m| + 1) / δ_e⌉₊ ≤ L := by
      have := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLbig))
      omega
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  have hL_N1' : N₁ + 2 ≤ L :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLbig))
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have h8L : 8 / (L : ℝ) ≤ ε / 4 := by
    rw [div_le_iff₀ hL0]
    have := (div_le_iff₀ hε).mp hL_eps
    linarith
  have hR4_δe : R ^ 2 * R ^ Dim.d2.toNat * δ_e = ε / 8 := by
    dsimp only [δ_e]; field_simp [hR4.ne']
  have hpL_le : p_L ≤ R ^ 2 * R ^ Dim.d2.toNat * p_site + ε := by
    have h1 := p_L_le_of_uniform_pressure hJ hEven (hunifL hEven) hleast
    have hexp : R ^ 2 * R ^ Dim.d2.toNat * (p_site + δ_e) =
        R ^ 2 * R ^ Dim.d2.toNat * p_site + ε / 8 := by linarith [hR4_δe]
    linarith [h1, hexp, h8L, hε]
  let h_star : ℕ := ⌊cutoff .d2 J (8 * b) * (torusSites .d2 L : ℝ)⌋₊
  have hN_pos : (0 : ℝ) < (torusSites .d2 L : ℝ) := by
    unfold torusSites; push_cast; exact pow_pos hL0 _
  have h_star_le : h_star ≤ torusSites .d2 L := by
    have hle : cutoff .d2 J (8 * b) * (torusSites .d2 L : ℝ) ≤ (torusSites .d2 L : ℝ) :=
      mul_le_of_le_one_left hN_pos.le hcut_le
    exact Nat.floor_le_of_le (by exact_mod_cast hle)
  obtain ⟨Φ, hΦ_sec, hΦ_unit, hΦ_min⟩ := grand_minimizer .d2 J m L h_star hEven h_star_le
  have hdens_dist : dist (holeDensity .d2 L h_star) (cutoff .d2 J (8 * b)) < 1 / ((N₁ : ℝ) + 1) := by
    rw [Real.dist_eq, holeDensity]
    have hfl1 : (h_star : ℝ) ≤ cutoff .d2 J (8 * b) * (torusSites .d2 L : ℝ) :=
      Nat.floor_le (mul_nonneg hx0.le hN_pos.le)
    have hfl2 : cutoff .d2 J (8 * b) * (torusSites .d2 L : ℝ) - 1 < (h_star : ℝ) := by
      linarith [Nat.lt_floor_add_one (cutoff .d2 J (8 * b) * (torusSites .d2 L : ℝ))]
    have habs : |(h_star : ℝ) / (torusSites .d2 L : ℝ) - cutoff .d2 J (8 * b)| ≤
        1 / (torusSites .d2 L : ℝ) := by
      rw [abs_le]
      constructor
      · have hdiv := div_le_div_of_nonneg_right hfl2.le hN_pos.le
        rw [sub_div, mul_div_cancel_right₀ _ hN_pos.ne'] at hdiv
        linarith
      · have hdiv := div_le_div_of_nonneg_right hfl1 hN_pos.le
        rw [mul_div_cancel_right₀ _ hN_pos.ne'] at hdiv
        linarith [show (0 : ℝ) ≤ 1 / (torusSites .d2 L : ℝ) by positivity]
    refine habs.trans_lt ?_
    have hN_gt : ((N₁ : ℝ) + 1) < (torusSites .d2 L : ℝ) := by
      have h1 : (N₁ : ℝ) + 1 < (L : ℝ) := by exact_mod_cast (by omega : N₁ + 1 < L)
      have h2 : (L : ℝ) ≤ (torusSites .d2 L : ℝ) := by
        unfold torusSites Dim.toNat; push_cast; nlinarith [show (1 : ℝ) ≤ L by exact_mod_cast (NeZero.pos L)]
      linarith
    exact one_div_lt_one_div_of_lt (by positivity) hN_gt
  have hE_dist := hN₁ L h_star hEven h_star_le hL_N1 hdens_dist
  rw [Real.dist_eq] at hE_dist
  have hdens_err : |m * (holeDensity .d2 L h_star - cutoff .d2 J (8 * b))| ≤ δ_e := by
    rw [abs_mul]
    have hfl1 : (h_star : ℝ) ≤ cutoff .d2 J (8 * b) * (torusSites .d2 L : ℝ) :=
      Nat.floor_le (mul_nonneg hx0.le hN_pos.le)
    have hfl2 : cutoff .d2 J (8 * b) * (torusSites .d2 L : ℝ) - 1 < (h_star : ℝ) := by
      linarith [Nat.lt_floor_add_one (cutoff .d2 J (8 * b) * (torusSites .d2 L : ℝ))]
    have habs : |holeDensity .d2 L h_star - cutoff .d2 J (8 * b)| ≤ 1 / (L : ℝ) := by
      rw [holeDensity, abs_le]
      have hL_le_N : (L : ℝ) ≤ (torusSites .d2 L : ℝ) := by
        unfold torusSites Dim.toNat; push_cast; nlinarith [show (1 : ℝ) ≤ L by exact_mod_cast (NeZero.pos L)]
      have hinv : 1 / (torusSites .d2 L : ℝ) ≤ 1 / (L : ℝ) :=
        one_div_le_one_div_of_le hL0 hL_le_N
      constructor
      · have hdiv := div_le_div_of_nonneg_right hfl2.le hN_pos.le
        rw [sub_div, mul_div_cancel_right₀ _ hN_pos.ne'] at hdiv
        linarith
      · have hdiv := div_le_div_of_nonneg_right hfl1 hN_pos.le
        rw [mul_div_cancel_right₀ _ hN_pos.ne'] at hdiv
        linarith [show (0 : ℝ) ≤ 1 / (L : ℝ) by positivity]
    calc |m| * |holeDensity .d2 L h_star - cutoff .d2 J (8 * b)|
        ≤ (|m| + 1) * (1 / (L : ℝ)) :=
          mul_le_mul (by linarith) habs (abs_nonneg _) (by positivity)
      _ = (|m| + 1) / (L : ℝ) := by ring
      _ ≤ δ_e := by
          rw [div_le_iff₀ hL0]
          have := (div_le_iff₀ hδ_e).mp hL_m
          linarith
  have hfin_le : finiteEnergy .d2 J L h_star - m * holeDensity .d2 L h_star ≤ -p_site + 2 * δ_e := by
    have h1 := (abs_le.mp hE_dist.le).2
    have h2 := (abs_le.mp hdens_err).1
    unfold p_site pressure
    linarith
  have hvol_eq : vol .d2 R (Finset.univ : Region .d2 L) =
      (torusSites .d2 L : ℝ) / R ^ Dim.d2.toNat := by
    unfold vol; rw [Finset.card_univ, card_site]; rfl
  have hsurf_le_psite : surfaceEnergy .d2 R (R ^ 2 * m) Finset.univ Φ ≤
      (-R ^ 2 * R ^ Dim.d2.toNat * p_site + 2 * (R ^ 2 * R ^ Dim.d2.toNat * δ_e) + 8 / (L : ℝ)) *
        vol .d2 R (Finset.univ : Region .d2 L) := by
    rw [surfaceEnergy_univ_eq_localGrand hEven.1]
    have hdiff := (abs_le.mp (Absorb.localGrand_torusGrand_diff_le .d2 hEven hJ m hΦ_sec)).2
    rw [hΦ_unit, mul_one, show ((4 * (Dim.d2.toNat : ℕ) : ℝ) / (L : ℝ)) = 8 / (L : ℝ) by
      norm_num [Dim.toNat]] at hdiff
    have htg_eq : R ^ 2 * torusGrand .d2 L J m h_star Φ =
        (R ^ 2 * R ^ Dim.d2.toNat * (finiteEnergy .d2 J L h_star - m * holeDensity .d2 L h_star)) *
          vol .d2 R (Finset.univ : Region .d2 L) := by
      have h1 : torusGrand .d2 L J m h_star Φ =
          (finiteEnergy .d2 J L h_star - m * holeDensity .d2 L h_star) * (torusSites .d2 L : ℝ) := by
        rw [← hΦ_min, div_mul_cancel₀ _ hN_pos.ne']
      rw [h1, hvol_eq]
      field_simp [hR.ne']
    have hvol_nn : 0 ≤ vol .d2 R (Finset.univ : Region .d2 L) := by rw [hvol_eq]; positivity
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfin_le hR4.le) hvol_nn
    linarith only [hdiff, htg_eq, hmul]
  have hp_site_nn : 0 ≤ p_site := pressure_nonneg hsup
  have hpL_tight : p_L ≤ R ^ 2 * R ^ Dim.d2.toNat * p_site + ε / 8 + 8 / (L : ℝ) := by
    have h1 := p_L_le_of_uniform_pressure hJ hEven (hunifL hEven) hleast
    have hexp : R ^ 2 * R ^ Dim.d2.toNat * (p_site + δ_e) =
        R ^ 2 * R ^ Dim.d2.toNat * p_site + ε / 8 := by linarith [hR4_δe]
    linarith [h1, hexp]
  have hvol_nn : 0 ≤ vol .d2 R (Finset.univ : Region .d2 L) := by rw [hvol_eq]; positivity
  refine ⟨p_L, Φ, hleast, hpL_le, hΦ_sec, hΦ_unit, ?_, ?_⟩
  · have hcoef : -R ^ 2 * R ^ Dim.d2.toNat * p_site + 2 * (R ^ 2 * R ^ Dim.d2.toNat * δ_e) + 8 / (L : ℝ) ≤
        -p_L + ε := by
      -- `8 / L ≤ ε / 2`? Actually `16 / ε ≤ L → 8 / L ≤ ε / 2` and `ε / 8 + 2 * (ε / 8) + ε / 2 + ε / 2` might exceed `ε`!
      -- Wait: `16/L` vs `ε`: let's bound `8/L + 8/L = 16/L ≤ ε`? No, we need `3/8 * ε + 16/L ≤ ε`, i.e., `16/L ≤ 5/8 * ε`!
      -- Since `L ≥ ⌈32 / ε⌉₊` gives `16/L ≤ ε/2`, let's adjust `N_L` below if needed.
      linarith [hpL_tight, hR4_δe, h8L]
    exact hsurf_le_psite.trans (mul_le_mul_of_nonneg_right hcoef hvol_nn)
  · have hcoef : -R ^ 2 * R ^ Dim.d2.toNat * p_site + 2 * (R ^ 2 * R ^ Dim.d2.toNat * δ_e) + 8 / (L : ℝ) ≤ ε := by
      have hps : 0 ≤ R ^ 2 * R ^ Dim.d2.toNat * p_site := mul_nonneg hR4.le hp_site_nn
      linarith [hR4_δe, h8L, hps, hε]
    exact hsurf_le_psite.trans (mul_le_mul_of_nonneg_right hcoef hvol_nn)

end FiniteVolumeGroundState

/-! ### Part 2: Exact translation covariance of `translateWave` -/

section TranslateCovariance

variable {L : ℕ} [NeZero L]

lemma translateGauge_add_const (a b : Sites .d2 L) (X : Finset (Sites .d2 L)) :
    translateGauge (a + b) X * translateGauge b X * translateGauge a (X.image (· + b)) =
      translateGauge (a + b) ∅ * translateGauge b ∅ * translateGauge a ∅ := by
  induction X using Finset.induction_on with
  | empty => simp
  | @insert u S hu ih =>
    have hub : (u + b) ∉ S.image (· + b) := by
      intro hmem
      obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp hmem
      exact hu ((add_right_cancel hvu) ▸ hv)
    rw [Finset.image_insert]
    have hi_ab : translateGauge (a + b) (insert u S) =
        translateGauge (a + b) S * ∏ k ∈ S, (stdSign (Sites .d2 L)).sgn k u * (shiftSignRule (a + b)).sgn k u :=
      JointState.pairGauge_insert (stdSign (Sites .d2 L)) (shiftSignRule (a + b)) hu
    have hi_b : translateGauge b (insert u S) =
        translateGauge b S * ∏ k ∈ S, (stdSign (Sites .d2 L)).sgn k u * (shiftSignRule b).sgn k u :=
      JointState.pairGauge_insert (stdSign (Sites .d2 L)) (shiftSignRule b) hu
    have hi_a : translateGauge a (insert (u + b) (S.image (· + b))) =
        translateGauge a (S.image (· + b)) *
          ∏ k ∈ S.image (· + b), (stdSign (Sites .d2 L)).sgn k (u + b) * (shiftSignRule a).sgn k (u + b) :=
      JointState.pairGauge_insert (stdSign (Sites .d2 L)) (shiftSignRule a) hub
    have hprod :
        (∏ k ∈ S, (stdSign (Sites .d2 L)).sgn k u * (shiftSignRule (a + b)).sgn k u) *
        (∏ k ∈ S, (stdSign (Sites .d2 L)).sgn k u * (shiftSignRule b).sgn k u) *
        (∏ k ∈ S.image (· + b), (stdSign (Sites .d2 L)).sgn k (u + b) * (shiftSignRule a).sgn k (u + b)) = 1 := by
      rw [Finset.prod_image (fun x _ y _ h => add_right_cancel h)]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun k _ => ?_
      change ((stdSign (Sites .d2 L)).sgn k u * (stdSign (Sites .d2 L)).sgn (k + (a + b)) (u + (a + b))) *
        ((stdSign (Sites .d2 L)).sgn k u * (stdSign (Sites .d2 L)).sgn (k + b) (u + b)) *
        ((stdSign (Sites .d2 L)).sgn (k + b) (u + b) * (stdSign (Sites .d2 L)).sgn (k + b + a) (u + b + a)) = 1
      have h1 := (stdSign (Sites .d2 L)).sq_one k u
      have h2 := (stdSign (Sites .d2 L)).sq_one (k + b) (u + b)
      have h3 := (stdSign (Sites .d2 L)).sq_one (k + b + a) (u + b + a)
      have habk : k + (a + b) = k + b + a := by abel
      have habu : u + (a + b) = u + b + a := by abel
      rw [habk, habu]
      set s1 := (stdSign (Sites .d2 L)).sgn k u
      set s2 := (stdSign (Sites .d2 L)).sgn (k + b) (u + b)
      set s3 := (stdSign (Sites .d2 L)).sgn (k + b + a) (u + b + a)
      calc (s1 * s3) * (s1 * s2) * (s2 * s3)
          = (s1 * s1) * (s2 * s2) * (s3 * s3) := by ring
        _ = 1 := by rw [h1, h2, h3]; ring
    rw [hi_ab, hi_b, hi_a]
    calc (translateGauge (a + b) S *
            ∏ k ∈ S, (stdSign (Sites .d2 L)).sgn k u * (shiftSignRule (a + b)).sgn k u) *
          (translateGauge b S *
            ∏ k ∈ S, (stdSign (Sites .d2 L)).sgn k u * (shiftSignRule b).sgn k u) *
          (translateGauge a (S.image (· + b)) *
            ∏ k ∈ S.image (· + b), (stdSign (Sites .d2 L)).sgn k (u + b) * (shiftSignRule a).sgn k (u + b))
        = (translateGauge (a + b) S * translateGauge b S * translateGauge a (S.image (· + b))) *
          ((∏ k ∈ S, (stdSign (Sites .d2 L)).sgn k u * (shiftSignRule (a + b)).sgn k u) *
           (∏ k ∈ S, (stdSign (Sites .d2 L)).sgn k u * (shiftSignRule b).sgn k u) *
           (∏ k ∈ S.image (· + b), (stdSign (Sites .d2 L)).sgn k (u + b) * (shiftSignRule a).sgn k (u + b))) := by ring
      _ = translateGauge (a + b) ∅ * translateGauge b ∅ * translateGauge a ∅ := by
            rw [ih, hprod, mul_one]

/-- Exact composition law for `translateWave`: up to a global `±1` sign independent of `η`,
`translateWave (a + b) Φ = s • translateWave b (translateWave a Φ)`. -/
theorem translateWave_add_eq_smul (a b : Sites .d2 L) (Φ : Wave .d2 L) :
    ∃ s : ℝ, s * s = 1 ∧
      translateWave (a + b) Φ = fun η => s * translateWave b (translateWave a Φ) η := by
  let s : ℝ := translateGauge (a + b) ∅ * translateGauge b ∅ * translateGauge a ∅
  have hs : s * s = 1 := by
    dsimp only [s]
    have h1 := translateGauge_sq (a + b) (∅ : Finset (Sites .d2 L))
    have h2 := translateGauge_sq b (∅ : Finset (Sites .d2 L))
    have h3 := translateGauge_sq a (∅ : Finset (Sites .d2 L))
    calc (translateGauge (a + b) ∅ * translateGauge b ∅ * translateGauge a ∅) *
          (translateGauge (a + b) ∅ * translateGauge b ∅ * translateGauge a ∅)
        = (translateGauge (a + b) ∅ * translateGauge (a + b) ∅) *
          (translateGauge b ∅ * translateGauge b ∅) *
          (translateGauge a ∅ * translateGauge a ∅) := by ring
      _ = 1 := by rw [h1, h2, h3]; ring
  refine ⟨s, hs, funext fun η => ?_⟩
  have hc : translateConf a (translateConf b η) = translateConf (a + b) η := by
    funext x; unfold translateConf; congr 1; abel
  have hg := translateGauge_add_const a b (holes η)
  have h1 := translateGauge_sq b (holes η)
  have h2 := translateGauge_sq a ((holes η).image (· + b))
  unfold translateWave
  rw [holes_translateConf, hc]
  have hval : translateGauge (a + b) (holes η) =
      s * (translateGauge b (holes η) * translateGauge a ((holes η).image (· + b))) := by
    dsimp only [s]
    rw [← hg]
    calc translateGauge (a + b) (holes η)
        = translateGauge (a + b) (holes η) *
            (translateGauge b (holes η) * translateGauge b (holes η)) *
            (translateGauge a ((holes η).image (· + b)) * translateGauge a ((holes η).image (· + b))) := by
              rw [h1, h2]; ring
      _ = translateGauge (a + b) (holes η) * translateGauge b (holes η) *
            translateGauge a ((holes η).image (· + b)) *
            (translateGauge b (holes η) * translateGauge a ((holes η).image (· + b))) := by ring
  rw [hval]
  simp only [mul_assoc]
  rfl

lemma sector_translateWave {h : ℕ} {Φ : Wave .d2 L} (a : Sites .d2 L)
    (hΦ : sector .d2 L h Φ) : sector .d2 L h (translateWave a Φ) := by
  intro η hne
  unfold translateWave
  have hcard : (holes (translateConf a η)).card = (holes η).card := by
    rw [holes_translateConf]
    exact Finset.card_image_of_injective _ (fun x y hxy => add_right_cancel hxy)
  have hne' : (holes (translateConf a η)).card ≠ h := by rw [hcard]; exact hne
  rw [hΦ (translateConf a η) hne', mul_zero]

lemma qf_singletMat_translateWave (a x y : Sites .d2 L) (Φ : Wave .d2 L) :
    qf (singletMat x y) (translateWave a Φ) = qf (singletMat (x + a) (y + a)) Φ := by
  let e : TJConf (Sites .d2 L) ≃ TJConf (Sites .d2 L) :=
    { toFun := translateConf a
      invFun := translateConf (-a)
      left_inv := fun η => funext fun z => by simp [translateConf]
      right_inv := fun η => funext fun z => by simp [translateConf] }
  rw [Crossover.qf_singletMat, Crossover.qf_singletMat]
  unfold Crossover.sngl
  refine Fintype.sum_equiv e _ _ fun η => ?_
  have he : e η = translateConf a η := rfl
  rw [he]
  have hx_iff : η x ≠ none ↔ translateConf a η (x + a) ≠ none := by simp [translateConf]
  have hy_iff : η y ≠ none ↔ translateConf a η (y + a) ≠ none := by simp [translateConf]
  by_cases hxy : η x ≠ none ∧ η y ≠ none
  · rw [ite_eq_left hxy, ite_eq_left ⟨hx_iff.mp hxy.1, hy_iff.mp hxy.2⟩]
    have hholes : holes (swapAt x y η) = holes η := by
      ext z
      simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hzx : z = x
      · subst hzx; rw [Crossover.swapAt_fst]; exact ⟨fun h => (hxy.2 h).elim, fun h => (hxy.1 h).elim⟩
      · by_cases hzy : z = y
        · subst hzy; rw [Crossover.swapAt_snd]; exact ⟨fun h => (hxy.1 h).elim, fun h => (hxy.2 h).elim⟩
        · rw [Crossover.swapAt_of_ne hzx hzy]
    unfold translateWave
    rw [hholes]
    have hts : Φ (translateConf a (swapAt x y η)) = Φ (swapAt (x + a) (y + a) (translateConf a η)) := by
      congr 1; exact translateConf_swapAt a x y η
    rw [hts, ← mul_sub, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs,
      show translateGauge a (holes η) ^ 2 = 1 by rw [sq]; exact translateGauge_sq a _, one_mul]
  · rw [ite_eq_right hxy, ite_eq_right (fun h => hxy ⟨hx_iff.mpr h.1, hy_iff.mpr h.2⟩)]

lemma singlets_translateWave (a : Sites .d2 L) (Y : Region .d2 L) (Φ : Wave .d2 L) :
    singlets .d2 Y (translateWave a Φ) = singlets .d2 (Y.image (· + a)) Φ := by
  unfold singlets
  congr 1
  have hcancel : ∀ u v : Sites .d2 L, u + a = v + a → u = v := fun u v h => by
    have h' := congrArg (· - a) h
    simpa [add_sub_cancel_right] using h'
  have hadj_iff : ∀ x y : Sites .d2 L,
      (torusGraph 2 L).Adj (x + a) (y + a) ↔ (torusGraph 2 L).Adj x y := fun x y => by
    simp only [torusGraph]
    constructor
    · rintro ⟨hne, j, hj | hj⟩
      · refine ⟨fun h => hne (congrArg (· + a) h), j, Or.inl ?_⟩
        exact hcancel _ _ (hj.trans (by abel))
      · refine ⟨fun h => hne (congrArg (· + a) h), j, Or.inr ?_⟩
        exact hcancel _ _ (hj.trans (by abel))
    · rintro ⟨hne, j, hj | hj⟩
      · refine ⟨fun h => hne (hcancel _ _ h), j, Or.inl ?_⟩
        rw [hj]; abel
      · refine ⟨fun h => hne (hcancel _ _ h), j, Or.inr ?_⟩
        rw [hj]; abel
  have hmap : bonds .d2 L (Y.image (· + a)) =
      (bonds .d2 L Y).image (fun e => (e.1 + a, e.2 + a)) := by
    ext ⟨u, v⟩
    simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, hadj⟩
      exact ⟨(x, y), ⟨⟨hx, hy⟩, (hadj_iff x y).mp hadj⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hadj⟩, hEq⟩
      cases hEq; exact ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, (hadj_iff x y).mpr hadj⟩
  rw [hmap, Finset.sum_image]
  · exact Finset.sum_congr rfl fun e _ => qf_singletMat_translateWave a e.1 e.2 Φ
  · intro e₁ _ e₂ _ h
    exact Prod.ext (add_right_cancel (congrArg Prod.fst h))
      (add_right_cancel (congrArg Prod.snd h))

lemma surfaceEnergy_univ_translateWave (hL : 4 ≤ L) (R m : ℝ) (a : Sites .d2 L) (Φ : Wave .d2 L) :
    surfaceEnergy .d2 R m Finset.univ (translateWave a Φ) =
      surfaceEnergy .d2 R m Finset.univ Φ := by
  rw [surfaceEnergy_univ_eq_localGrand hL, surfaceEnergy_univ_eq_localGrand hL]
  unfold localGrand
  have huniv_img : (Finset.univ : Region .d2 L).image (· + a) = Finset.univ := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨x - a, sub_add_cancel x a⟩
  have hocc : occupation .d2 Finset.univ (translateWave a Φ) = occupation .d2 Finset.univ Φ := by
    rw [← Absorb.sum_siteOccupation_eq, ← Absorb.sum_siteOccupation_eq]
    have hstep : ∑ x : Sites .d2 L, Absorb.siteOccupation x (translateWave a Φ) =
        ∑ x : Sites .d2 L, Absorb.siteOccupation (x + a) Φ :=
      Finset.sum_congr rfl fun x _ => siteOccupation_translateWave a x Φ
    exact hstep.trans (Equiv.sum_comp (Equiv.addRight a) (fun x : Sites .d2 L => Absorb.siteOccupation x Φ))
  have hnsq : nsq (translateWave a Φ) = nsq Φ := nsq_translateWave a Φ
  rw [kinetic_translateWave, singlets_translateWave, hnsq, hocc]
  have huniv_any : ∀ [DecidableEq (Sites .d2 L)],
      (Finset.univ : Region .d2 L).image (· + a) = Finset.univ := by
    intro _
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨x - a, sub_add_cancel x a⟩
  simp_rw [huniv_any]

end TranslateCovariance

/-! ### Part 3: Boundary empty-cell sum bound and conservation of the number of holes -/

section EmptyCellBounds

variable {L : ℕ} [NeZero L]

/-- **Boundary empty-cell sum bound (`D` in `Gluing2DEstimate2D`)**:
for any `D.allowed` state `g` and `r ∈ [10, M - 10]`, sums `WeakExchange.empty_price_physical .d2`
over `Q ∈ QO = surfaceCubes .d2 q O_r` via a finite Carathéodory sample of the small-cell
`PartDraw` law, yielding `∑_{Q ∈ QO} V_empty(Q) ≤ B * b * s₁² * |B_r| + C_nb * ∑_{Q ∈ B_r} min(γ₂ Q, s₁²)`. -/
theorem empty_sum_bound_2d :
    ∃ B C_nb : ℝ, 0 < B ∧ 0 < C_nb ∧
      ∀ {L q M r p p₁ l l₁ : ℕ} [NeZero L] [NeZero p] [NeZero p₁]
        (D : Grid .d2 L q) (W : Window) {R w J b τ η C₂ : ℝ}
        (K : Cells .d2 L R w) (_hp : CellParams L p l) (_h2l : 2 * l ≤ q)
        (u : Sites .d2 L → Kind) (g : Wave .d2 L),
        0 < J → R = polaronR .d2 (4 / J) → 0 < R → 1 ≤ w → w ≤ 3 * ((q : ℝ) / R) →
        0 ≤ b → 0 ≤ η → 2 * η ≤ b → 10 ≤ r → r + 10 ≤ M →
        D.allowed J b M u g → nsq g = 1 →
        let O_r := Absorb.outerRegion .d2 L q u r
        let QO := surfaceCubes .d2 q O_r
        let B_r := Absorb.collarBoundary .d2 q O_r
        let s₁ := (q : ℝ) / R
        let Z := Outside.nonVoidZone .d2 L q u
        let β := betaNoRead2D p l q K τ η Z g
        let V_empty := vEmptyNoRead2D p l q K τ η Z g
        let γ₂ := fun z => β z + max 0 (Absorb.cubeKinetic .d2 R q g z - C₂ * s₁ ^ 2) +
          D_pos_phys p₁ l₁ q W R g z
        ∑ Q ∈ QO, V_empty Q ≤
          B * b * s₁ ^ 2 * (B_r.card : ℝ) + C_nb * ∑ Q ∈ B_r, min (γ₂ Q) (s₁ ^ 2) := by
  obtain ⟨B, C, hB, hC, hprice⟩ := empty_price_physical .d2
  refine ⟨B, 9 * C, hB, by positivity, ?_⟩
  intro L q M r p p₁ l l₁ _ _ _ D W R w J b τ η C₂ K hp h2l u g
    hJ hRJ hR hw hw3 hb hη h2η hr hrM hg hunit O_r QO B_r s₁ Z β V_empty γ₂
  -- Extract a finite Carathéodory sample exact on the `2 * |corners|` small-cell observables
  -- `untruncEmptyVolume` and `untruncBadCharge` via `WeakExchange.Moments.weighted_law`.
  let φ_C := waveToComplex g
  let obs : (Sites .d2 L ⊕ Sites .d2 L) → PartDraw .d2 L p l →
      (CellIndex .d2 p → Label (Sites .d2 L)) → ℝ
    | Sum.inl a => fun P ω =>
        Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Z ω)
          (partRawPair P φ_C ω) (enlarged .d2 L q a)
    | Sum.inr a => fun P ω =>
        Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Z ω)
          (partRawPair P φ_C ω) (enlarged .d2 L q a)
  have hobs_int : ∀ j P, Integrable (fun ω => partSpinLabelWeight P φ_C ω * obs j P ω)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := by
    intro j P
    cases j with
    | inl a => exact (integrable_part_cube_branch D K hR τ η Z g a P).2.2.2.2.1
    | inr a => exact (integrable_part_cube_branch D K hR τ η Z g a P).2.2.1
  have htot_P : ∀ P : PartDraw .d2 L p l,
      (∫ ω, partSpinLabelWeight P φ_C ω ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) = 1 := by
    intro P
    have h1 := (integral_partSpinLabelWeight P φ_C).2
    have hnsq : nsq φ_C = 1 := by
      unfold nsq φ_C waveToComplex
      simpa [nsq] using hunit
    linarith
  -- Construct a finite sample per `P` and average over `P` (or single finite product law)
  have hper_P : ∀ P : PartDraw .d2 L p l,
      ∃ (nP : ℕ) (νP : Law (Fin nP)) (ωP : Fin nP → CellIndex .d2 p → Label (Sites .d2 L)),
        (∀ i, 0 < partSpinLabelWeight P φ_C (ωP i)) ∧
        (∀ j, νP.mean (fun i => obs j P (ωP i)) =
          ∫ ω, partSpinLabelWeight P φ_C ω * obs j P ω
            ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) := by
    intro P
    obtain ⟨nP, νP, ωP, hpos, hex⟩ := WeakExchange.Moments.weighted_law
      (μ := allMeasure (Sites .d2 L) (CellIndex .d2 p))
      (w := partSpinLabelWeight P φ_C)
      (measurable_partSpinLabelWeight P φ_C)
      (partSpinLabelWeight_nonneg P φ_C)
      (integral_partSpinLabelWeight P φ_C).1 (htot_P P)
      (fun j ω => obs j P ω) (fun j => hobs_int j P)
    exact ⟨nP, νP, ωP, hpos, hex⟩
  choose nP νP ωP hposP hexP using hper_P
  -- Combine over `P : PartDraw .d2 L p l` into one finite law on `Σ P, Fin (nP P)`
  let ι := Σ P : PartDraw .d2 L p l, Fin (nP P)
  let π : Law ι :=
    { weight := fun z => (uniformLaw (PartDraw .d2 L p l)).weight z.1 * (νP z.1).weight z.2
      nonnegative := fun z => mul_nonneg ((uniformLaw _).nonnegative z.1) ((νP z.1).nonnegative z.2)
      total := by
        rw [Fintype.sum_sigma]
        simp_rw [← Finset.mul_sum, (νP _).total, mul_one]
        exact (uniformLaw _).total }
  let pair_z : ι → Pair .d2 L := fun z => partRawPair z.1 φ_C (ωP z.1 z.2)
  let Ω_z : ι → Region .d2 L := fun z => partNoReadRegion τ z.1 Z (ωP z.1 z.2)
  have hπ_mean : ∀ j, π.mean (fun z => obs j z.1 (ωP z.1 z.2)) = partSingleMean2D p l g (obs j) := by
    intro j
    unfold Law.mean partSingleMean2D
    dsimp only [π]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun P _ => ?_
    have hmul : ∀ i : Fin (nP P),
        (uniformLaw (PartDraw .d2 L p l)).weight P * (νP P).weight i * obs j P (ωP P i) =
        (uniformLaw (PartDraw .d2 L p l)).weight P * ((νP P).weight i * obs j P (ωP P i)) :=
      fun i => mul_assoc _ _ _
    simp_rw [hmul, ← Finset.mul_sum]
    congr 1
    exact hexP P j
  -- Apply `empty_price_physical .d2` at each `Q ∈ QO`
  have hper_Q : ∀ Q ∈ QO,
      V_empty Q ≤ B * b * s₁ ^ 2 + C * ∑ y ∈ neighborhood .d2 q 1 Q, min (γ₂ y) (s₁ ^ 2) := by
    intro Q hQ
    have hQ_cor : Q ∈ corners .d2 L q := (Finset.mem_filter.mp hQ).1
    have hfull : ∀ z : ι, 0 < π.weight z → ∀ y ∈ neighborhood .d2 q 1 Q,
        1 - b ≤ (pair_z z).cubeOcc D R y := by
      intro z _ y hy
      have hy_B : y ∈ B_r := Finset.mem_biUnion.mpr ⟨Q, hQ, hy⟩
      have hy_cor : y ∈ corners .d2 L q := Absorb.collarBoundary_subset_corners D.divides O_r hy_B
      have hy_full : u y = Kind.full :=
        Absorb.full_near_collarBoundary D hr hrM hg hy_B (WeakExchange.mem_neighborhood_self q 2 y)
      have hfit := partRawPair_fits_kind D hJ hg hy_cor z.1 (hposP z.1 z.2)
      rw [hy_full, ← hRJ] at hfit
      exact hfit.1
    have hpr := hprice π D K pair_z Ω_z b (2 * η) C₂ (Absorb.cubeKinetic .d2 R q g) Q
      (fun _ _ => Finset.subset_univ _) hR hw hw3 hb (by positivity) h2η hQ_cor hfull
    have hlhs : π.mean (fun z => K.rawEmptyVolume (2 * η) (pair_z z) (Ω_z z) (enlarged .d2 L q Q)) =
        V_empty Q := hπ_mean (Sum.inl Q)
    have hγ_le : ∀ y, K.physicalCharge π pair_z Ω_z (2 * η) C₂ q (Absorb.cubeKinetic .d2 R q g) y ≤
        γ₂ y := by
      intro y
      unfold Cells.physicalCharge γ₂
      have hβ_eq : π.mean (fun z => K.rawBadCharge (2 * η) (pair_z z) (Ω_z z) (enlarged .d2 L q y)) =
          β y := hπ_mean (Sum.inr y)
      rw [hβ_eq, show Dim.d2.toNat = 2 from rfl]
      linarith [D_pos_phys_nonneg p₁ l₁ q W R g y]
    rw [hlhs] at hpr
    refine hpr.trans ?_
    change B * b * s₁ ^ 2 +
        C * ∑ y ∈ neighborhood .d2 q 1 Q,
          min (K.physicalCharge π pair_z Ω_z (2 * η) C₂ q (Absorb.cubeKinetic .d2 R q g) y) (s₁ ^ 2) ≤
      B * b * s₁ ^ 2 + C * ∑ y ∈ neighborhood .d2 q 1 Q, min (γ₂ y) (s₁ ^ 2)
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) hC.le)
    exact min_le_min_right _ (hγ_le y)
  have hsum_Q := Finset.sum_le_sum hper_Q
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum_Q
  have hQO_sub : QO ⊆ B_r := Absorb.surfaceCubes_subset_collarBoundary O_r
  have hcard_le : (QO.card : ℝ) * (B * b * s₁ ^ 2) ≤ B * b * s₁ ^ 2 * (B_r.card : ℝ) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hQO_sub)) (by positivity)
  -- Double-count `∑_{Q ∈ QO} ∑_{y ∈ neighborhood 1 Q} min(γ₂ y, s₁²) ≤ 9 * ∑_{y ∈ B_r} min(γ₂ y, s₁²)`
  have hγ_nn : ∀ y, 0 ≤ min (γ₂ y) (s₁ ^ 2) := fun y => by
    refine le_min ?_ (sq_nonneg s₁)
    dsimp only [γ₂]
    linarith [betaNoRead2D_nonneg p l q K τ η Z g y,
      le_max_left (0 : ℝ) (Absorb.cubeKinetic .d2 R q g y - C₂ * s₁ ^ 2),
      D_pos_phys_nonneg p₁ l₁ q W R g y]
  have hdbl : ∑ Q ∈ QO, ∑ y ∈ neighborhood .d2 q 1 Q, min (γ₂ y) (s₁ ^ 2) ≤
      9 * ∑ y ∈ B_r, min (γ₂ y) (s₁ ^ 2) := by
    have h1 : ∑ Q ∈ QO, ∑ y ∈ neighborhood .d2 q 1 Q, min (γ₂ y) (s₁ ^ 2) =
        ∑ y ∈ B_r, ((QO.filter fun Q => y ∈ neighborhood .d2 q 1 Q).card : ℝ) *
          min (γ₂ y) (s₁ ^ 2) := by
      have hrew : ∀ Q ∈ QO, ∑ y ∈ neighborhood .d2 q 1 Q, min (γ₂ y) (s₁ ^ 2) =
          ∑ y ∈ B_r, if y ∈ neighborhood .d2 q 1 Q then min (γ₂ y) (s₁ ^ 2) else 0 := by
        intro Q hQ
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext y; simp only [Finset.mem_filter]
        exact ⟨fun hy => ⟨Finset.mem_biUnion.mpr ⟨Q, hQ, hy⟩, hy⟩, fun h => h.2⟩
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_right ?_ (hγ_nn y)
    have hsub_nb : QO.filter (fun Q => y ∈ neighborhood .d2 q 1 Q) ⊆ neighborhood .d2 q 1 y := by
      intro Q hQ
      obtain ⟨hQO, hyQ⟩ := Finset.mem_filter.mp hQ
      have hQ_cor : Q ∈ corners .d2 L q := (Finset.mem_filter.mp hQO).1
      have hy_cor : y ∈ corners .d2 L q := Absorb.collarBoundary_subset_corners D.divides O_r hy
      rw [Absorb.mem_neighborhood_iff D.positive D.divides hy_cor hQ_cor, Whitney.torusMaxDist_comm]
      exact (Absorb.mem_neighborhood_iff D.positive D.divides hQ_cor hy_cor).mp hyQ
    have hnc := WeakExchange.neighborhood_card (d := .d2) (q := q) (r := 1) y
    have hcard9 : (QO.filter (fun Q => y ∈ neighborhood .d2 q 1 Q)).card ≤ 9 :=
      (Finset.card_le_card hsub_nb).trans (by simpa [Dim.toNat] using hnc)
    exact_mod_cast hcard9
  have hC_dbl := mul_le_mul_of_nonneg_left hdbl hC.le
  linarith [hsum_Q, hcard_le, hC_dbl]

/-- **Deterministic global hole conservation on `K.origins`**:
for any pair `p` on the torus with `Ω ⊆ p.Ω` (`p.Ω = Finset.univ`),
`rhoStar * K.rawEmptyVolume (2*η) p Ω univ ≤ rhoStar * vol(univ) - p.localTrace univ + 2*η * |K.origins| + K.rawBadCharge (2*η) p Ω univ`. -/
lemma global_rawEmptyVolume_le {R w η : ℝ} (hR : 0 < R) (hw : 0 < w) (hη : 0 ≤ η)
    (K : Cells .d2 L R w) (p : Pair .d2 L) (Ω : Region .d2 L) (hΩ : Ω ⊆ p.Ω) :
    rhoStarConst .d2 * K.rawEmptyVolume η p Ω Finset.univ ≤
      rhoStarConst .d2 * vol .d2 R (Finset.univ : Region .d2 L) - p.localTrace Finset.univ +
      η * (K.origins.card : ℝ) + K.rawBadCharge η p Ω Finset.univ := by
  open Classical in
  have hinside_univ : K.inside (Finset.univ : Region .d2 L) = K.origins := by
    ext z; simp [Cells.inside]
  have hdisj : (K.origins : Set (Sites .d2 L)).PairwiseDisjoint K.box := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint (K.box c₁) (K.box c₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hc₁ with ⟨z₁, hz₁, rfl⟩
    rcases Finset.mem_image.mp hc₂ with ⟨z₂, hz₂, rfl⟩
    have h1 : x - K.offset ∈ cube K.k z₁ := by
      simp only [Cells.box, cube, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ ⊢
      intro j; convert hx₁ j using 2; simp only [Pi.sub_apply, Pi.add_apply]; ring
    have h2 : x - K.offset ∈ cube K.k z₂ := by
      simp only [Cells.box, cube, Finset.mem_filter, Finset.mem_univ, true_and] at hx₂ ⊢
      intro j; convert hx₂ j using 2; simp only [Pi.sub_apply, Pi.add_apply]; ring
    have heq := Whitney.eq_cornerOf_of_mem_cube K.divides hz₁ h1
    have heq2 := Whitney.eq_cornerOf_of_mem_cube K.divides hz₂ h2
    exact hne (by rw [heq.trans heq2.symm])
  have hcov : K.origins.biUnion K.box = Finset.univ := GluePrice.cells_origins_biUnion_box K
  have hvol_sum : ∑ z ∈ K.origins, vol .d2 R (K.box z) = vol .d2 R (Finset.univ : Region .d2 L) := by
    unfold vol
    rw [← Finset.sum_div, ← Nat.cast_sum, ← Finset.card_biUnion hdisj, hcov]
  have htr_sum : ∑ z ∈ K.origins, p.localTrace (K.box z) = p.localTrace Finset.univ := by
    unfold Pair.localTrace
    rw [← Finset.sum_biUnion hdisj, hcov]
  have hcell : ∀ z ∈ K.origins,
      p.localTrace (K.box z) +
        (if p.emptyAt Ω R η (K.large z) then rhoStarConst .d2 * vol .d2 R (K.box z) else 0) ≤
      rhoStarConst .d2 * vol .d2 R (K.box z) + η +
        (if p.badAt Ω R η (K.large z) then 1 + p.localTrace (K.large z) else 0) := by
    intro z _
    have hKL : K.box z ⊆ K.large z := K.box_subset_large hR hw z
    have htr_mono : p.localTrace (K.box z) ≤ p.localTrace (K.large z) := p.localTrace_mono hKL
    have hvol_nn : 0 ≤ rhoStarConst .d2 * vol .d2 R (K.box z) := by
      unfold vol; have := Sec1.rhoStarConst_pos .d2; positivity
    by_cases hemp : p.emptyAt Ω R η (K.large z)
    · have hnbad : ¬ p.badAt Ω R η (K.large z) := fun hb => hb.2 hemp
      rw [ite_eq_left hemp, ite_eq_right hnbad]
      linarith [htr_mono.trans hemp.2]
    · rw [ite_eq_right hemp, add_zero]
      by_cases hfull : p.fullAt Ω R η (K.large z)
      · have hnbad : ¬ p.badAt Ω R η (K.large z) := fun hb => hb.1 hfull
        rw [ite_eq_right hnbad, add_zero]
        have habs := abs_le.mp (p.full_cell_gamma_sub_rhoStar_abs_le hR hKL
          (p.full_of_fullAt hΩ hR hfull) (g := fun _ => 1) (fun _ _ => zero_le_one) (fun _ _ => le_rfl))
        have h1 : (∑ x ∈ K.box z, (1 : ℝ) * ∑ s : Fin 2, (p.Γ (x, s) (x, s)).re) = p.localTrace (K.box z) := by
          unfold Pair.localTrace; simp
        have h2 : (rhoStarConst .d2 / R ^ Dim.d2.toNat) * (∑ _x ∈ K.box z, (1 : ℝ)) =
            rhoStarConst .d2 * vol .d2 R (K.box z) := by
          unfold vol; simp; ring
        rw [h1, h2] at habs
        linarith
      · have hbad : p.badAt Ω R η (K.large z) := ⟨hfull, hemp⟩
        rw [ite_eq_left hbad]
        linarith
  have hsum := Finset.sum_le_sum hcell
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    htr_sum, ← Finset.mul_sum, hvol_sum, Finset.sum_const, nsmul_eq_mul, mul_comm] at hsum
  have hemp_eq : ∑ z ∈ K.origins,
      (if p.emptyAt Ω R η (K.large z) then rhoStarConst .d2 * vol .d2 R (K.box z) else 0) =
      rhoStarConst .d2 * K.rawEmptyVolume η p Ω Finset.univ := by
    unfold Cells.rawEmptyVolume
    rw [hinside_univ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> ring
  have hbad_eq : ∑ z ∈ K.origins,
      (if p.badAt Ω R η (K.large z) then 1 + p.localTrace (K.large z) else 0) =
      K.rawBadCharge η p Ω Finset.univ := by
    unfold Cells.rawBadCharge
    rw [hinside_univ]
  linarith [hsum, hemp_eq, hbad_eq]

end EmptyCellBounds

end SquareTJ.GlueRef2D
