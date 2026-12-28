-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Model
public import HubbardCoexistence.Paper.Satisfiable
public import HubbardCoexistence.Phys.TheoremTwo
public import HubbardSurface.CellMeas
import Mathlib

/-!
# Exchange comparison and ground states on finite tori

The exchange term has a minus sign in the Hamiltonian. Its coefficient
can be compared in a minimizer at the smaller exchange, before taking
a thermodynamic limit. The subtracted undoped energy is kept separately.
-/
@[expose] public section
noncomputable section
namespace WeakExchange
open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface HubbardCoexistence.Phys

lemma exchange_of_inverse (J : ℝ) : exchangeJ (4 / J) = J := by
  unfold exchangeJ
  rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ (by norm_num : (4:ℝ) ≠ 0)]

lemma finiteEnergy_eq (d : Dim) (J : ℝ) (L h : ℕ) [NeZero L] :
    finiteEnergy d J L h = torusY d L (4 / J) h / (torusSites d L : ℝ) := by
  simp only [finiteEnergy, dite_eq_right (NeZero.ne L)]

@[simp] lemma finiteEnergy_zero (d : Dim) (J : ℝ) (L : ℕ) :
    finiteEnergy d J L 0 = 0 := by
  by_cases h : L = 0
  · simp [finiteEnergy, h]
  let _ : NeZero L := ⟨h⟩
  simp [finiteEnergy_eq, torusY, excessY]

@[simp] lemma energy_zero (d : Dim) (J : ℝ) : energy d J 0 = 0 := by
  unfold energy
  apply Tendsto.limUnder_eq
  simp

/-- An actual pure or mixed ground state with one hole exists at every positive
exchange on each admissible torus. Setting the pin strength to zero removes it. -/
theorem oneHoleGround (d : Dim) (L : ℕ) [NeZero L] (hL : IsEvenTorusSize L) (J : ℝ) :
    ∃ ρ : State d L, IsTJGround d L (4 / J) 1 ρ := by
  obtain ⟨ρ, hρ⟩ := pinned_ground_state_exists d .tJ L hL (4 / J) 1 0
  exact ⟨ρ, by simpa [IsPinnedGroundState, pinOp, IsTJGround] using hρ⟩

/-- Singlet positivity for all real configuration vectors, without
a restriction on the particle number. -/
lemma exchange_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : TJConf V → ℝ) :
    0 ≤ qf (exchangeMat G) ψ := by
  rw [Compare.qf_exchangeMat]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => ?_)
  split
  · exact Compare.qf_singletMat_nonneg x y ψ
  · exact le_rfl

lemma model_antitone {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℕ) (hh : h ≤ Fintype.card V) :
    Antitone (fun J => eTJ G J h) := by
  intro J K hJK
  have hne : ∃ η : TJConf V, (holes η).card = h := by
    obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
      (n := h) (by simpa using hh)
    refine ⟨fun x => if x ∈ A then none else some 0, ?_⟩
    rw [← hA]; congr 1; ext x; simp [holes]
  obtain ⟨ψ, hψ, h1, he⟩ := exists_minimizer (tjMat (stdSign V) G J) hne
  change eTJ G K h ≤ eTJ G J h
  unfold eTJ
  refine bot_le_of_trial hψ (by rw [h1]; norm_num) ?_
  rw [h1, mul_one, ← he, Compare.qf_tjMat, Compare.qf_tjMat]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right hJK (exchange_nonneg G ψ)) _

/-- For a fixed hole number the original, unshifted ground energy cannot
increase with exchange. This comparison uses the actual projected Hamiltonian. -/
theorem ground_antitone (d : Dim) (L : ℕ) [NeZero L] (hL : IsEvenTorusSize L)
    (h : ℕ) (hh : h ≤ torusSites d L) :
    Antitone (fun J : ℝ => torusF d L (4 / J) h) := by
  intro J K hJK
  change torusF d L (4 / K) h ≤ torusF d L (4 / J) h
  rw [torusF_eq d L hL _ h hh, torusF_eq d L hL _ h hh]
  change eTJ _ (exchangeJ (4 / K)) h ≤ eTJ _ (exchangeJ (4 / J)) h
  rw [exchange_of_inverse, exchange_of_inverse]
  exact model_antitone _ h (by rw [card_site]; exact hh) hJK

/-- The finite-volume comparison in excess-energy units. -/
theorem finite_compare (d : Dim) (L : ℕ) [NeZero L] (hL : IsEvenTorusSize L)
    (h : ℕ) (hh : h ≤ torusSites d L) {J K : ℝ} (hJ : 0 < J) (hJK : J ≤ K) :
    finiteEnergy d K L h ≤ finiteEnergy d J L h +
      (K - J) * (undopedMax (torusGraph d.toNat L) / (torusSites d L : ℝ)) := by
  have hK := hJ.trans_le hJK
  have hle := ground_antitone d L hL h hh hJK
  rw [finiteEnergy_eq, finiteEnergy_eq, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold torusY excessY
  rw [CellMeas.torusF_zero_eq_neg_mul_undopedMax d L (4 / K) (by positivity),
      CellMeas.torusF_zero_eq_neg_mul_undopedMax d L (4 / J) (by positivity),
      exchange_of_inverse, exchange_of_inverse]
  change torusF d L (4 / K) h ≤ torusF d L (4 / J) h at hle
  linarith

end WeakExchange
