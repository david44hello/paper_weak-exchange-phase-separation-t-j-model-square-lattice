-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainResidualMesh
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbar T2 ee)
open scoped BigOperators ComplexConjugate Classical

open SquareTJ.CrudeGrad (Covers Labels RowFn cutSector)
open HubbardPlane (alpha0)

variable {L : ℕ} [NeZero L]


open Filter Topology

/-- Estimates for the endpoints of regular lines. The two leading energies
have their physical coefficient. The other terms can use any error that is
small compared with the indicated powers of the mesh and window sizes. -/
def EndpointBound : Prop :=
  ∃ A : ℝ, 0 < A ∧
    ∀ c₁ : ℝ, 0 < c₁ →
    ∀ B : ℝ, 0 < B → ∀ δ : ℝ, 0 < δ → δ ≤ 1/4 →
    ∃ b₀ : ℕ, 2 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
    ∀ᶠ R : ℝ in atTop, ∀ (s l q : ℕ),
      R^((1:ℝ)/3+c₁) ≤ l → (l:ℝ) ≤ R^(1-c₁) →
      R^(1-c₁/2) ≤ s → (s:ℝ) ≤ R → R ≤ q →
      ∀ [Mesh] (L : ℕ) [NeZero L], 4000*l ≤ L → s ≤ L →
        ∀ χ : Sites .d2 L → ℝ, (∀ x, χ x ∈ Set.Icc (0:ℝ) 1) →
        (∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ B/q) →
        ∀ φ : Wave .d2 L, ∃ K : ℕ, ∃ θ : ℝ,
        let F := cutSector χ φ
        Residual (bothAt b l K θ (wallK l) F) A (δ/4) l s (totalCost R q χ φ)
          (volumeMean (fun v => internal l v F b δ))

theorem internal_of_endpoints (h : EndpointBound) : InternalBound := by
  obtain ⟨A,ha,h⟩ := h
  obtain ⟨C,hc,hprice⟩ := residual_mesh
  obtain ⟨N,hN,hn⟩ := noise_cover
  refine ⟨priceConstant A C,price_pos ha.le (by linarith),fun c hc0 B hB δ hd hd1 => ?_⟩
  let d := δ/4
  have hd0 : 0 < d := by unfold d; positivity
  obtain ⟨b₀,hb₀,hb⟩ := h c hc0 B hB δ hd hd1
  refine ⟨b₀,hb₀,fun b hbb => ?_⟩
  filter_upwards [hb b hbb, large_sizes hc0 4000 (by norm_num) 5,
    large_sizes hc0 (1/d^4) (by positivity) 5, noise_scales hc0 hd0 N,
    k_small hc0 hd0, eventually_ge_atTop (1:ℝ),
    wall_small hc0 (show 0 < 24*d by positivity) 1 B zero_le_one hB.le (8*b+4)]
    with R he hsz hsz' hratio hκ hR hw
  intro n s l q hdn hl hq hlo hhi hrq W hWn hWs _ hWd L _ _ hs M _ hbl χ hχ hLip φ
  have hsL : s ≤ L :=
    (Nat.le_mul_of_pos_left s (show 0 < 2^(n+3) by positivity)).trans hs.torus_size
  have hsl : (s:ℝ) ≤ L := by exact_mod_cast hsL
  have hsr : (0:ℝ) < s := by exact_mod_cast hs.s₀_pos
  have hlr : (0:ℝ) < l := by exact_mod_cast hl
  obtain ⟨hl5,_,hk,hk1,h4000,_,_⟩ := hsz l s hlo hhi hs.lower
  have hl5' : 5 ≤ l := by exact_mod_cast hl5
  have hL : 4000*l ≤ L := by exact_mod_cast h4000.trans hsl
  have hls : (l:ℝ)/d^4 ≤ s := by
    rw [show (l:ℝ)/d^4 = 1/d^4 * l by ring]
    exact (hsz' l s hlo hhi hs.lower).2.2.2.2.1
  let F := cutSector χ φ
  let T := totalCost R q χ φ
  have hf : ∀ Y, IsHoleFamily Y (F Y) := CrudeGrad.cutSector_valid χ φ
  obtain ⟨K,θ,hres⟩ := @he s l q hlo hhi hs.lower hs.upper hrq M L _ hL hsL χ hχ hLip φ
  have hN' : Covers (amount (bothAt b l K θ (wallK l) F) Bill.noise) (d^3*s*l*T) :=
    (hn L b l K θ (wallK l) F hl5' (by omega) hk.le hk1 hf).weaken
      (fun _ _ _ => le_rfl)
      (noise_small (by linarith) hlr hd0 hsr.le (hratio l s hlo hs.lower) χ φ)
  have hW := wall_small_unscaled hsr hlr
    (@hw M l L _ s q hlo hhi hs.lower hs.upper hsl hrq χ hχ hLip φ)
  refine @hprice M L _ b l K θ δ A T F W ha.le (totalCost_nn ..) (kinetic_le_cost ..)
    (by omega) hbl hf hd hd1 ?_ ?_ ?_ hWd hl5' hk (hκ l hlo) ?_ ?_ (by omega) ?_ ?_ ?_
  · rwa [hWn]
  · rw [hWn]; exact hs.n₀_pos
  · rw [hWs]; exact hs.s₀_pos
  · rw [hWs]; exact hls
  · rw [hWn,hWs]; exact hs.torus_size
  · rw [hWs]; exact hN'
  · rw [hWs]; exact hW
  · rw [hWs]; exact hres

end SquareTJ.Large31
