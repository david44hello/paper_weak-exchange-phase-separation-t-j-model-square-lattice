-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.MeshCover
public import SquareTJ.CrudeGradLongCellFree
public import SquareTJ.Large31NoiseDefs
import Mathlib

/-!
# `LongMesh` from the energies of one label (`MeshEnergyCover`)

`MeshEnergy` says that `rowE` has an integrable upper bound whose mean over the labels, summed over the
translations of a mesh, has the bound of `LongMesh`. The function is the amplitude, `N` is `nAmp`
and `b = L`, so no site is isolated. The good and the bad pairs are `long_row`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open MeasureTheory
open WeakExchange CellSurface
open SquareTJ.Statements2D SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Body (allMeasure ampl)
open HubbardDoping.Spin (Label dirVec cellVec)
open HubbardPlane (T2 sq2 ee)
open SquareTJ.Large31.Ln (Dat stp bk)
open scoped BigOperators ComplexConjugate

variable {L : ℕ} [NeZero L]

/-- The data of one label of a mesh, for the amplitude with the cut-off. -/
def meshDat [Flex.Mesh] (l : ℕ) (κ : ℝ) (v : T2 L) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L)
    (a : Fin 2) (Y : Region .d2 L) (ω : T2 L → Label (T2 L)) : Dat L :=
  ⟨l, L, κ, v, Y, ω, a, Flex.amplAt l v Y (cutSector χ f Y) ω,
    Large31.nAmp l v Y (cutSector χ f Y) ω⟩

/-- The amplitude is zero at a flipped site. -/
lemma amplAt_zero [Flex.Mesh] {l : ℕ} {v : T2 L} {Y : Region .d2 L} {G : CrudeApply.Sector .d2 L}
    {ω : T2 L → Label (T2 L)} {x : T2 L} (hx : Large31.Flipped l v ω x) :
    Flex.amplAt l v Y G ω x = 0 := by
  unfold Flex.amplAt ampl
  refine Finset.sum_eq_zero fun σ _ => ?_
  have h0 : cellVec (HubbardDoping.Body.cellSites (Flex.cellIdx l v) (insert x Y)
      (Flex.cellIdx l v x)) (ω (Flex.cellIdx l v x)) σ = 0 := by
    unfold cellVec
    rw [ite_eq_right]
    · rfl
    · intro h
      exact (Finset.mem_filter.mp (h.1 hx)).2.2 (Finset.mem_insert_self x Y)
  rw [Finset.prod_eq_zero (Finset.mem_univ (Flex.cellIdx l v x)) h0, map_zero, zero_mul]

/-- With `b = L` every end of a dropped bond is marked, or the amplitude vanishes there. -/
lemma meshDat_mark [Flex.Mesh] {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l < L) (κ : ℝ) (v : T2 L)
    (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) (a : Fin 2) (Y : Region .d2 L)
    (ω : T2 L → Label (T2 L)) : MarkOk (meshDat l κ v χ f a Y ω) := by
  intro x hx
  have hd : Large31.DropB κ l v Y ω a x := hx.1
  refine ⟨?_, ?_⟩
  · by_cases hf : Large31.Flipped l v ω x
    · exact .inl (amplAt_zero hf)
    · exact .inr ⟨hf, a, .inl ⟨hd, fun h => Large31.not_isolated hl hL v Y ω _ h.2⟩⟩
  · by_cases hf : Large31.Flipped l v ω (x + ee a)
    · exact .inl (amplAt_zero hf)
    · refine .inr ⟨hf, a, .inr ⟨?_, fun h => Large31.not_isolated hl hL v Y ω _ h.2⟩⟩
      change Large31.DropB κ l v Y ω a (x + ee a - ee a)
      rwa [add_sub_cancel_right]

/-- **The energies of the labels in the mean over the translations of a mesh.** -/
def MeshEnergy : Prop :=
  ∃ C₃ C δ κ : ℝ, 3 ≤ C₃ ∧ 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < κ ∧ κ ≤ δ ∧ ∃ l₀ : ℕ, 5 ≤ l₀ ∧
    ∀ [Flex.Mesh] (l s L : ℕ) [NeZero L], l₀ ≤ l → C₃ * l ≤ s → C₃ * s ≤ L →
    ∀ χ : Sites .d2 L → ℝ, (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (f : Wave .d2 L) (a : Fin 2),
      Covers (fun v Y ω => rowE (meshDat l κ v χ f a Y ω) s Finset.univ) (C *
          ((1 + (l : ℝ) ^ ((1 : ℝ) / 10) * (l : ℝ) ^ 2 / s) *
              (Large31.kinG (fun Y => cutSector χ f Y) +
              kinetic .d2 (thicken .d2 (C₃ * l) (Finset.univ.filter fun x => χ x ≠ 0)) f) +
            (1 / ((s : ℝ) * (l : ℝ) ^ 3) + 1 / (l : ℝ) ^ 5) *
              Large31.holeG (fun Y => cutSector χ f Y)))

/-- **`LongMesh` from the energies.** -/
theorem longMesh_of_energy (h : MeshEnergy) : LongMesh := by
  obtain ⟨C₃, C, δ, κ, hC₃, hC, hδ, hδ1, hκ, hκδ, l₀, hl₀, h⟩ := h
  refine ⟨C₃, 6000000 / δ ^ 2 * C, by linarith, by positivity, l₀, ?_⟩
  intro _ l s L _ hl hls hsL χ hχ f a
  obtain ⟨H, hdom, hint, hsum⟩ := h l s L hl hls hsL χ hχ f a
  have hl5 : 5 ≤ l := hl₀.trans hl
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have h3l : 3 * l ≤ s := by
    have : ((3 * l : ℕ) : ℝ) ≤ s := by push_cast; nlinarith
    exact_mod_cast this
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have h3s : 3 * s ≤ L := by
    have : ((3 * s : ℕ) : ℝ) ≤ L := by push_cast; nlinarith
    exact_mod_cast this
  have hlab (v : T2 L) (Y : Region .d2 L) (ω : T2 L → Label (T2 L)) :
      ∑ z : Sites .d2 L, ∑ j : Fin 2,
        ‖fullVec (Flex.cellIdx (d := 2) l v) Y (cutSector χ f Y) (z + axis a s) j ω -
          fullVec (Flex.cellIdx (d := 2) l v) Y (cutSector χ f Y) z j ω‖ ^ 2 ≤
      6000000 / δ ^ 2 * (s : ℝ) ^ 2 * rowE (meshDat l κ v χ f a Y ω) s Finset.univ :=
    long_row (d := meshDat l κ v χ f a Y ω) hl5 (by change 2 * l ≤ L; omega)
      (by change 1 ≤ L; omega) hκ.le hδ hδ1 hκδ
      (meshDat_mark (by omega) (by omega) κ v χ f a Y ω) (s := s) (by change l ≤ s; omega)
      (Z := Finset.univ) (Z' := Finset.univ) fun x _ i _ => Finset.mem_univ _
  have hone (v : T2 L) : ∑ z, meshDiff l v χ f (z + axis a s) z ≤
      6000000 / δ ^ 2 * (s : ℝ) ^ 2 * ∑ Y : Region .d2 L,
        ∫ ω, H v Y ω ∂allMeasure (T2 L) (T2 L) := by
    unfold meshDiff
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun Y _ => ?_
    have hi (z : Sites .d2 L) : Integrable (fun ω => ∑ j : Fin 2,
        ‖fullVec (Flex.cellIdx (d := 2) l v) Y (cutSector χ f Y) (z + axis a s) j ω -
          fullVec (Flex.cellIdx (d := 2) l v) Y (cutSector χ f Y) z j ω‖ ^ 2)
        (allMeasure (T2 L) (T2 L)) :=
      integrable_finsetSum _ fun j _ => integrable_vecDiff _ (cutSector_valid χ f Y) _ _ j
    erw [← integral_finsetSum _ fun z _ => hi z, ← integral_const_mul]
    exact integral_mono (integrable_finsetSum _ fun z _ => hi z) ((hint v Y).const_mul _)
      fun ω => (hlab v Y ω).trans (mul_le_mul_of_nonneg_left (hdom v Y ω) (by positivity))
  refine (Finset.sum_le_sum fun v _ => hone v).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_of_eq ?_)
  ring

/-- **Lemma 5.3 from the energies of the labels of a mesh.** -/
theorem longMean_of_energy (h : MeshEnergy) : LongMean := longMean_of_mesh (longMesh_of_energy h)

end SquareTJ.CrudeGrad
