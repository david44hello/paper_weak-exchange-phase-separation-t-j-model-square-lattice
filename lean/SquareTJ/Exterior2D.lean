-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Model
public import SquareTJ.Main
public import SquareTJ.Leaf2D
public import SquareTJ.OneBody2D
public import SquareTJ.Glue2D
public import SquareTJ.Excess2D
public import SquareTJ.NoRead
public import WeakExchange.ExteriorOne
import Mathlib

/-!
# From the inputs at one radius to the main claims (`SquareTJ.Exterior2D`)

Proved here:
1. `join_radius_2D`: the inputs of Section 7 at one radius give the record
   `RadiusCollarInput2D`.
2. `main_theorems_of_section7`: a `Section7Package2D` gives Proposition 2.1, Theorems 1.1
   and 1.3, and Corollary 1.2.

Hypotheses: `join_radius_2D` assumes the inequalities of Propositions 6.1 and 7.2 at this
radius, the bounds for the reference state and for the empty cells, and the one-body
replacement (`Pair.Replacement`, which `OneBodyLaw .d2` would give).
`main_theorems_of_section7` assumes the whole package.

Missing: this file proves none of Propositions 6.1, 7.2, 7.3 and 7.4.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Exterior2D

open Filter Topology WeakExchange WeakExchange.Absorb WeakExchange.Exterior
open SquareTJ SquareTJ.Leaf2D SquareTJ.OneBody2D SquareTJ.Glue2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators ComplexOrder

/-- **The main claims of the paper from `Section7Package2D`**:
Proposition 2.1 (`prop:leaf2`), Theorems 1.1 and 1.3 (`thm:main`, `thm:space`), Theorem 1.1
alone, and Corollary 1.2 (`cor:limit`). The package `P` is a hypothesis. It contains the
conclusions of Propositions 7.2, 7.3 and 7.4 at every radius, the law of the spin labels and
the budgets of the cubes. -/
theorem main_theorems_of_section7 (P : Section7Package2D) :
    Proposition_2_1 ∧ Theorems_1_1_and_1_3 ∧ Theorem_1_1 ∧ Corollary_1_2 := by
  have hleaf : Proposition_2_1 := prop_2_1_of_section7 P
  have hjoint : Theorems_1_1_and_1_3 := theorems_1_1_and_1_3_of_prop_2_1 hleaf
  have haff : Theorem_1_1 := theorem_1_1_of_prop_2_1 hleaf
  have hcor : Corollary_1_2 := corollary_1_2_of_prop_2_1 hleaf
  exact ⟨hleaf, hjoint, haff, hcor⟩

/-- **Planar fee compatibility**: combines the many-body gluing constants `(a, c)` and
one-body collar constants `(a', c')` (with geometric empty-cell factors `B, C, B', C'`)
into joint Section 8 constants `(C₁, Cw)`. -/
structure Fees2D (B C B' C' a c a' c' C₁ Cw : ℝ) : Prop where
  many : (a + 1) * (1 + 16 + B) ≤ C₁
  one : a' * (1 + B') ≤ C₁
  many_charge : a * C + c ≤ Cw / 2
  one_charge : a' * C' * 3 ^ Dim.d2.toNat + c' ≤ Cw / 2

/-- Pointwise monotonicity of `pairedCharge2D` relative to the capped state charge
`min (γ₂ Q) s₁²` for a unit-norm wave function `f` (`nsq f = 1`). -/
lemma min_gamma2D_le_pairedCharge2D {ι_σ : Type} [Fintype ι_σ] {L q : ℕ} [NeZero L]
    (W : Window) {R w : ℝ} (hR : 0 < R) (K : ι_σ → Cells .d2 L R w)
    (η C₂ : ℝ) (π_σ : Law ι_σ) (p_trunc : ι_σ → Pair .d2 L)
    (β D_pos : Sites .d2 L → ℝ) (f : Wave .d2 L) (hf : nsq f = 1) (Q : Sites .d2 L) :
    let s₁ := (q : ℝ) / R
    min (β Q + max 0 (cubeKinetic .d2 R q f Q - C₂ * s₁ ^ 2) + D_pos Q) (s₁ ^ 2) ≤
      pairedCharge2D W K η C₂ q π_σ p_trunc β D_pos f Q := by
  intro s₁
  unfold pairedCharge2D stateGamma
  simp only [hf, mul_one, Dim.toNat]
  refine le_add_of_nonneg_right ?_
  refine Finset.sum_nonneg fun σ _ => mul_nonneg (π_σ.nonnegative σ) ?_
  refine le_min ?_ (by positivity)
  unfold Cells.charge
  refine add_nonneg ?_ (le_max_left 0 _)
  unfold Cells.badCharge
  refine Finset.sum_nonneg fun a _ => ?_
  split_ifs
  · have htr : 0 ≤ (p_trunc σ).localTrace ((K σ).large a) :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
        (Complex.nonneg_iff.mp ((p_trunc σ).positive.diag_nonneg (i := (x, i)))).1
    linarith
  · exact le_rfl

/-- **The three inputs at one radius**. The hypotheses are:
1. the gluing bound of Proposition 6.1 on `O_r`, with the bounds for the reference state and
   for the empty cells that the proof of Proposition 7.3 uses,
2. the reduction bound of Proposition 7.2 with the gain from `(D_Q)_+` and the cost of `S₃`,
3. the one-body replacement `Pair.Replacement` of `[J]`, Prop. 15.1.
The conclusion is the record `RadiusCollarInput2D` that
`SquareTJ.Leaf2D.prop_2_1_of_section7` needs at this radius. -/
theorem join_radius_2D :
    ∃ B' C' : ℝ, 0 < B' ∧ 0 < C' ∧
    ∀ {ι_σ : Type} [Fintype ι_σ] {L q M r : ℕ} [NeZero L]
      (D : Grid .d2 L q) (W : Window)
      {R w J b m p_site μ η A a c a' c' C₁ C₂ Cw B C_nb C_red1 C_red2 C_red3 c_D
        δ ε_star ξ_glue ξ_red ξ_one ν_empty ν_b ν_D : ℝ}
      (K : Cells .d2 L R w) (u : Sites .d2 L → Kind) (f : Wave .d2 L)
      (β D_pos : Sites .d2 L → ℝ) (π_σ : Law ι_σ) (p_trunc : ι_σ → Pair .d2 L)
      (t_loss : ι_σ → Sites .d2 L → ℝ) (V_empty : Sites .d2 L → ℝ)
      (π_I : Law (Region .d2 L)),
      0 < R → 1 ≤ w → 42 * w * R ≤ (q : ℝ) → 10 ≤ r → 0 ≤ b → 0 ≤ η → η ≤ b →
      0 ≤ a → 0 ≤ c → 0 ≤ a' → 0 ≤ c' → 0 ≤ B → 0 ≤ C_nb →
      0 ≤ C₁ → 0 ≤ Cw → 0 ≤ ε_star → nsq f = 1 →
      (∀ z, 0 ≤ β z) → (∀ z, 0 ≤ D_pos z) →
      Fees2D B C_nb B' C' a c a' c' C₁ Cw →
      let O_r := outerRegion .d2 L q u r
      let QO := surfaceCubes .d2 q O_r
      let B_r := collarBoundary .d2 q O_r
      let s₁ := (q : ℝ) / R
      let Ur := hotCore .d2 L q M R C₂ u f r
      let ψ_r := psiHot q Ur
      let hψ_r : ∀ x, ψ_r x ∈ Set.Icc (0 : ℝ) 1 := fun x => psiHot_mem_Icc q Ur x
      let γ₂ := fun z => β z + max 0 (cubeKinetic .d2 R q f z - C₂ * s₁ ^ 2) + D_pos z
      let g₂ := pairedCharge2D W (fun _ => K) η C₂ q π_σ p_trunc β D_pos f
      SurfaceLaw .d2 R w A q O_r π_I →
      (∀ I, 0 < π_I.weight I → I ⊆ thicken .d2 (2 * (q : ℝ)) O_r) →
      -- Reference-state smallness & empty-cell bound (Proposition 7.3)
      ν_empty ≤ 16 * b → c * ν_b ≤ 1 / (2 * w) → c * ν_D ≤ 1 / (2 * w) →
      (∑ Q ∈ QO, V_empty Q ≤
        B * b * s₁ ^ 2 * (B_r.card : ℝ) + C_nb * ∑ Q ∈ B_r, min (γ₂ Q) (s₁ ^ 2)) →
      -- Proposition 6.1 gluing bound on `O_r`
      (-(R ^ 2 * R ^ Dim.d2.toNat * p_site) * vol .d2 R O_r -
        ξ_glue * vol .d2 R (Finset.univ : Region .d2 L) -
        (a / w + a * ν_empty + c * ν_b + c * ν_D) * s₁ * (QO.card : ℝ) -
        (a / s₁) * (∑ Q ∈ QO, V_empty Q) -
        (c / s₁) * (∑ Q ∈ QO, min (γ₂ Q) (s₁ ^ 2)) ≤
        π_I.mean (fun I => localGrand .d2 R (R ^ 2 * m) I f)) →
      -- Proposition 7.2 reduction bound
      (∃ (S_φ S_ψ : Finset (Sites .d2 L)),
        S_φ ⊆ B_r ∧ S_ψ ⊆ hotZone .d2 L q M R C₂ u f r ∧
        π_I.mean (fun I => π_σ.mean (fun σ =>
            (1 - δ) * (scalePair (p_trunc σ) ψ_r hψ_r).excess W R μ Iᶜ +
            (δ / 4) * (scalePair (p_trunc σ) ψ_r hψ_r).q W R Iᶜ)) +
          weightedKinetic .d2 R (psiTildeHot q Ur) f -
          (R ^ 2 * m) * weightedOccupation (psiTildeHot q Ur) f +
          c_D * ∑ Q ∈ activeExcessCubes L q M R C₂ u f r, D_pos Q -
          C_red1 * δ * s₁ ^ 2 * cubeWeight D J f (active .d2 L q M u) -
          C_red2 * cubeWeight D J f S_φ -
          C_red2 * cubeWeight D J f S_ψ -
          C_red3 * (M : ℝ) ^ 2 * D.payment J u f -
          ξ_red * vol .d2 R (Finset.univ : Region .d2 L) ≤
        π_I.mean (fun I => exteriorGrand .d2 R (R ^ 2 * m) Iᶜ f)) →
      -- Proposition 7.4 one-body replacement inputs (`OneBodyLaw .d2` at threshold `9 * C₂`, matching `K:754`)
      (∀ σ, Pair.Replacement W K μ η a' (9 * C₂) c' ε_star ξ_one q O_r π_I.complRegion
        (scalePair (p_trunc σ) ψ_r hψ_r)) →
      (∀ σ, 0 < π_σ.weight σ → ∀ x ∈ B_r,
        0 ≤ t_loss σ x ∧ 1 - b - t_loss σ x ≤ (scalePair (p_trunc σ) ψ_r hψ_r).cubeOcc D R x) →
      (∀ x ∈ B_r, γ₂ x < s₁ ^ 2 → π_σ.mean (fun σ => t_loss σ x) ≤ b) →
      ∃ p_rep : ι_σ → Region .d2 L → Pair .d2 L,
        RadiusCollarInput2D D W (fun _ => K) J b m p_site μ η A C₁ C₂ Cw
          C_red1 C_red2 C_red3 c_D δ ε_star ξ_glue ξ_red ξ_one M r u f β D_pos
          π_σ p_trunc π_I p_rep := by
  obtain ⟨B', C', hB', hC', hone⟩ := prop_7_4_one_collar_2D
  refine ⟨B', C', hB', hC', ?_⟩
  intro ι_σ _ L q M r _ D W R w J b m p_site μ η A a c a' c' C₁ C₂ Cw B C_nb
    C_red1 C_red2 C_red3 c_D δ ε_star ξ_glue ξ_red ξ_one ν_empty ν_b ν_D
    K u f β D_pos π_σ p_trunc t_loss V_empty π_I
    hR hw h42 hr10 hb hη hηb ha hc ha' hc' hB hCnb hC1 hCw hε hf hβ hD hfees
    O_r QO B_r s₁ Ur ψ_r hψ_r γ₂ g₂ hsurf hloc hνe hνb hνD hVempty hglue61 hred hrep ht_loss ht_mean
  have hs₁_pos : 0 < s₁ := div_pos (Nat.cast_pos.mpr D.positive) hR
  have hw_pos : 0 < w := by linarith
  have hw3 : w ≤ 3 * ((q : ℝ) / R) := by
    have : 42 * w ≤ (q : ℝ) / R := (le_div_iff₀ hR).mpr h42
    linarith
  have hQO_sub : QO ⊆ B_r := by
    intro Q hQ
    exact Finset.mem_biUnion.mpr ⟨Q, hQ, WeakExchange.mem_neighborhood_self q 1 Q⟩
  have hγ₂_nn : ∀ Q ∈ B_r, 0 ≤ γ₂ Q := fun Q _ => by
    dsimp only [γ₂]
    linarith [hβ Q, le_max_left (0 : ℝ) (cubeKinetic .d2 R q f Q - C₂ * s₁ ^ 2), hD Q]
  have hglue73 := prop_7_3_glue2_of_joining2D QO B_r hs₁_pos hw_pos hb ha hc hB hCnb hQO_sub hγ₂_nn
    hνe hνb hνD hVempty hglue61
  -- Upgrade `prop_7_3_glue2_of_joining2D` to `(C₁, Cw/2)` and `g₂`
  have hglue_final :
      -(R ^ 2 * R ^ Dim.d2.toNat * p_site) * vol .d2 R O_r -
        C₁ * (1 / w + b) * s₁ * ((B_r.card : ℝ) * nsq f) -
        (Cw / 2 / s₁) * (∑ Q ∈ B_r, g₂ Q) -
        ξ_glue * vol .d2 R (Finset.univ : Region .d2 L) ≤
      π_I.mean (fun I => localGrand .d2 R (R ^ 2 * m) I f) := by
    rw [hf, mul_one]
    have hsum_g : ∑ Q ∈ B_r, min (γ₂ Q) (s₁ ^ 2) ≤ ∑ Q ∈ B_r, g₂ Q :=
      Finset.sum_le_sum fun Q _ =>
        min_gamma2D_le_pairedCharge2D W hR (fun _ => K) η C₂ π_σ p_trunc β D_pos f hf Q
    have hsum_nn : 0 ≤ ∑ Q ∈ B_r, min (γ₂ Q) (s₁ ^ 2) :=
      Finset.sum_nonneg fun Q hQ => le_min (hγ₂_nn Q hQ) (sq_nonneg s₁)
    have h1 : ((a + 1) * (1 + 16 + B)) * (1 / w + b) * s₁ * (B_r.card : ℝ) ≤
        C₁ * (1 / w + b) * s₁ * (B_r.card : ℝ) := by
      have hnn : 0 ≤ (1 / w + b) * s₁ * (B_r.card : ℝ) := by positivity
      nlinarith [hfees.many, hnn]
    have h2 : ((a * C_nb + c) / s₁) * (∑ Q ∈ B_r, min (γ₂ Q) (s₁ ^ 2)) ≤
        (Cw / 2 / s₁) * (∑ Q ∈ B_r, g₂ Q) := by
      exact mul_le_mul (div_le_div_of_nonneg_right hfees.many_charge hs₁_pos.le) hsum_g hsum_nn
        (by positivity)
    linarith [hglue73, h1, h2]
  -- Apply `prop_7_4_one_collar_2D` to the scaled pairs `P_sc`
  let P_sc := fun σ => scalePair (p_trunc σ) ψ_r hψ_r
  obtain ⟨r_raw, hr_pres, _, hr_ex⟩ :=
    hone π_σ D K W P_sc b μ η a' C₂ c' ε_star ξ_one β D_pos f t_loss O_r π_I.complRegion
      hR hw hw3 hb hη hηb ha' hc' hε hf hβ hD hrep ht_loss ht_mean
  -- On `B_r`, `P_sc σ` has the exact same `charge` (at `9 * C₂`) as `p_trunc σ`
  have hcharge_eq : ∀ Q ∈ B_r,
      pairedCharge2D W (fun _ => K) η C₂ q π_σ P_sc β D_pos f Q = g₂ Q := by
    intro Q hQ
    unfold g₂ pairedCharge2D
    refine congrArg₂ (· + ·) rfl (congrArg₂ (· * ·)
      (congrArg π_σ.mean (funext fun σ => congrArg₂ min ?_ rfl)) rfl)
    classical
    let B_loc := Outside.lossRegion .d2 L q R w Q
    have he_loc : enlarged .d2 L q Q ⊆ B_loc := Crude.self_subset_thicken (by positivity) _
    have hψ_loc : ∀ x ∈ B_loc, psiHot q Ur x = 1 := fun x hx =>
      WeakExchange.Exterior.boundary_kept D hr10 h42 hQ hx
    have hΓ_loc : ∀ x ∈ B_loc, ∀ y ∈ B_loc, ∀ i j : Fin 2,
        (P_sc σ).Γ (x, i) (y, j) = (p_trunc σ).Γ (x, i) (y, j) := fun x hx y hy i j => by
      dsimp only [P_sc]; rw [Absorb.scalePair_Γ]; dsimp only [ψ_r]; simp [hψ_loc x hx, hψ_loc y hy]
    have hΩ_loc : ∀ x ∈ B_loc,
        (x ∈ (P_sc σ).Ω ↔ x ∈ (p_trunc σ).Ω) ∧ (P_sc σ).χ x = (p_trunc σ).χ x := fun _ _ =>
      ⟨Iff.rfl, rfl⟩
    obtain ⟨_, hbad_loc, hq_loc⟩ := Absorb.pair_eq_on_region_invariants hΩ_loc hΓ_loc
    unfold Cells.charge Cells.badCharge
    dsimp only
    refine congrArg₂ (· + ·) ?_ (congrArg (fun z => max 0 (z - 9 * C₂ * ((q : ℝ) / R) ^ Dim.d2.toNat))
      (hq_loc he_loc W R))
    refine Finset.sum_congr rfl fun z hz => ?_
    obtain ⟨htr, hb_eq⟩ := hbad_loc (Outside.cells_large_subset_thicken hw_pos hR K hz) R η
    by_cases h : (p_trunc σ).bad R η (K.large z)
    · rw [ite_eq_left (hb_eq.mpr h), ite_eq_left h, htr]
    · rw [ite_eq_right (mt hb_eq.mp h), ite_eq_right h]
  have hpay_eq :
      collarPayment .d2 s₁ w b (a' * (1 + B')) (a' * C' * 3 ^ Dim.d2.toNat + c') B_r
        (pairedCharge2D W (fun _ => K) η C₂ q π_σ P_sc β D_pos f) =
      collarPayment .d2 s₁ w b (a' * (1 + B')) (a' * C' * 3 ^ Dim.d2.toNat + c') B_r g₂ := by
    unfold collarPayment
    rw [Finset.sum_congr rfl hcharge_eq]
  have hpay_le :
      collarPayment .d2 s₁ w b (a' * (1 + B')) (a' * C' * 3 ^ Dim.d2.toNat + c') B_r g₂ ≤
      C₁ * (1 / w + b) * s₁ * ((B_r.card : ℝ) * nsq f) +
      (Cw / 2 / s₁) * ∑ Q ∈ B_r, g₂ Q := by
    rw [hf, mul_one]
    unfold collarPayment
    simp only [Dim.toNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    have hg_nn : 0 ≤ ∑ Q ∈ B_r, g₂ Q :=
      Finset.sum_nonneg fun Q _ =>
        pairedCharge2D_nonneg W hR D.positive (fun _ => K) η C₂ π_σ p_trunc hβ hD f Q
    have h1 : (a' * (1 + B')) * (1 / w + b) * s₁ * (B_r.card : ℝ) ≤
        C₁ * (1 / w + b) * s₁ * (B_r.card : ℝ) := by
      have hnn : 0 ≤ (1 / w + b) * s₁ * (B_r.card : ℝ) := by positivity
      have hm := mul_le_mul_of_nonneg_right hfees.one hnn
      linarith only [hm,
        show (a' * (1 + B')) * ((1 / w + b) * s₁ * (B_r.card : ℝ)) =
          (a' * (1 + B')) * (1 / w + b) * s₁ * (B_r.card : ℝ) by ring,
        show C₁ * ((1 / w + b) * s₁ * (B_r.card : ℝ)) =
          C₁ * (1 / w + b) * s₁ * (B_r.card : ℝ) by ring]
    have h2 : (a' * C' * 3 ^ 2 + c') / s₁ * ∑ Q ∈ B_r, g₂ Q ≤
        Cw / 2 / s₁ * ∑ Q ∈ B_r, g₂ Q :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by simpa [Dim.toNat] using hfees.one_charge) hs₁_pos.le) hg_nn
    linarith only [h1, h2]
  -- Swap `π_σ` and `π_I.complRegion`, then use `Law.mean_complRegion`
  rw [WeakExchange.Exterior.swap, WeakExchange.Exterior.swap π_σ π_I.complRegion] at hr_ex
  rw [Law.mean_complRegion, Law.mean_complRegion] at hr_ex
  have hpay_rw : collarPayment .d2 ((q : ℝ) / R) w b (a' * (1 + B'))
      (a' * C' * 3 ^ Dim.d2.toNat + c') (neighborCover .d2 q (surfaceCubes .d2 q O_r))
      (pairedCharge2D W (fun _ => K) η C₂ q π_σ P_sc β D_pos f) =
      collarPayment .d2 s₁ w b (a' * (1 + B')) (a' * C' * 3 ^ Dim.d2.toNat + c') B_r g₂ := by
    exact hpay_eq
  rw [hpay_rw] at hr_ex
  refine ⟨fun σ I => r_raw σ Iᶜ, hsurf, hloc, hglue_final, hred, ?_, ?_⟩
  · intro σ _ I hI
    exact (hr_pres σ Iᶜ (by simpa [Law.complRegion] using hI)).1
  · dsimp only [O_r, B_r, s₁, Ur, ψ_r, hψ_r, g₂, P_sc] at hr_ex hpay_le ⊢
    linarith [hr_ex, hpay_le]

end SquareTJ.Exterior2D
