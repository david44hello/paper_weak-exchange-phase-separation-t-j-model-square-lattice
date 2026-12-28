-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SpinWallsBase
import Mathlib

/-!
# Surface-bond spin-label transformation and Lemma 8.5

Formalizes the transformation of partial exterior spin labels `f_ω(X)` when a hole hops across
the boundary between the unlabeled interior region `I` (`cell x ∉ extCells`) and an exterior
cell `D ⊆ E` (`cell y ∈ extCells`), proving Lemma 8.5 (`g:lem:edge`):

* `measurable_partAmpl_apply`: measurability of partial exterior amplitudes `ω ↦ f_ω(X)(τ)`,
* `surface_hop_pythagorean`: exact Pythagorean decomposition of the surface-hop defect
  `ϱ_ω = f_ω(X̂; y)(U_{yx} Ψ) - χ_D ⊗_x f_ω(X̂; x)(Ψ)` into the aligned defect
  `cellVec (insert y A) (ω i₀) - alignVec A y (ω i₀)` and the perpendicular component
  `flippedVec A y (ω i₀)` on `A = D \ (X̂ ∪ {y})`,
* `surface_bond_abstract`: finite-set surface-bond bound on any `V` in terms of `A` and
  `insert y A`, valid whenever `16 ≤ A.card`,
* `lemma_8_5_surface_graph` and `lemma_8_5_surface`: Lemma 8.5 on `(ℤ / Lℤ)^d` for both
  `d = 2` and `d = 3` (`5 ≤ l ≤ L`), with the sharp factor `2` on `‖f(X̂; y) - U_{yx} f(X̂; x)‖²`
  and `C (l^{-d} ‖f(X̂; x)‖² + ⟨f(X̂; x), Σ(x) f(X̂; x)⟩)`,
* `lemma_8_5_surface_holeFamily`: specialization to `IsHoleFamily Y g`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Wall

open Filter Topology MeasureTheory Classical
open HubbardCoexistence HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open scoped BigOperators ComplexConjugate Matrix

private lemma integrable_add_pt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun ω => f ω + g ω) μ :=
  hf.add hg

private lemma integral_add_pt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ ω, (f ω + g ω) ∂μ) = (∫ ω, f ω ∂μ) + (∫ ω, g ω ∂μ) :=
  integral_add hf hg

/-! ## Measurability and swap invariance helpers -/

section SurfaceHelpers

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- Pointwise measurability of the partial exterior label component `ω ↦ f_ω(X)(τ)`. -/
theorem measurable_partAmpl_apply (cell : V → ι) (extCells : Finset ι) (X : Finset V)
    (Ψ : Cfg V → ℂ) (τ : Cfg V) :
    Measurable fun ω : ExtLabel V extCells => partAmpl cell extCells X ω Ψ τ := by
  unfold partAmpl partialInner
  by_cases hτ : ∀ z ∈ extSpinSites cell extCells X, τ z = 0
  · simp only [if_pos hτ]
    refine Finset.measurable_sum _ fun σ _ => ?_
    by_cases hσ : ∀ z, z ∉ extSpinSites cell extCells X → σ z = τ z
    · simp only [if_pos hσ]
      have hprod : Measurable fun ω : ExtLabel V extCells =>
          extProdVec cell extCells X ω σ := by
        unfold extProdVec
        exact Finset.measurable_prod _ fun k _ =>
          (measurable_cellVec_label (cellSites cell X k.1) σ).comp (measurable_pi_apply k)
      exact (Complex.continuous_conj.measurable.comp hprod).mul measurable_const
    · simp only [if_neg hσ]
      exact measurable_const
  · simp only [if_neg hτ]
    exact measurable_const

/-- `sqn (U_{yx} Ψ) = sqn Ψ`. -/
lemma sqn_swapCfg (Ψ : Cfg V → ℂ) (x y : V) :
    sqn (fun σ => Ψ (swapCfg x y σ)) = sqn Ψ := by
  unfold sqn
  exact sum_swapCfg x y (fun σ => ‖Ψ σ‖ ^ 2)

/-- Exchanging two sites `x, y` disjoint from `{p, q}` leaves the singlet expectation
`pairE p q` unchanged. -/
lemma pairE_swapCfg_of_ne {p q x y : V}
    (hxp : x ≠ p) (hxq : x ≠ q) (hyp : y ≠ p) (hyq : y ≠ q) (Ψ : Cfg V → ℂ) :
    pairE p q (fun σ => Ψ (swapCfg x y σ)) = pairE p q Ψ := by
  have hcomm : ∀ σ : Cfg V, swapCfg x y (swapCfg p q σ) = swapCfg p q (swapCfg x y σ) := by
    intro σ
    funext z
    simp only [swapCfg, Function.comp_apply]
    by_cases hzp : z = p
    · subst hzp
      rw [Equiv.swap_apply_of_ne_of_ne hxp.symm hyp.symm, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hxq.symm hyq.symm]
    · by_cases hzq : z = q
      · subst hzq
        rw [Equiv.swap_apply_of_ne_of_ne hxq.symm hyq.symm, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hxp.symm hyp.symm]
      · rw [Equiv.swap_apply_of_ne_of_ne hzp hzq]
        by_cases hzx : z = x
        · subst hzx
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hyp hyq]
        · by_cases hzy : z = y
          · subst hzy
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxp hxq]
          · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy, Equiv.swap_apply_of_ne_of_ne hzp hzq]
  unfold HubbardDoping.Spin.pairE
  simp_rw [hcomm]
  exact sum_swapCfg x y (fun σ => ‖Ψ σ - Ψ (swapCfg p q σ)‖ ^ 2 / 4)

private lemma parseval_surface_pair (z : Dir) (u₀ u₁ w : ℂ) :
    ‖u₀ - dirVec z 0 * w‖ ^ 2 + ‖u₁ - dirVec z 1 * w‖ ^ 2 =
      ‖w - (conj (dirVec z 0) * u₀ + conj (dirVec z 1) * u₁)‖ ^ 2 +
        ‖conj (perp (dirVec z) 0) * u₀ + conj (perp (dirVec z) 1) * u₁‖ ^ 2 := by
  have hz := dirVec_normSq z
  have hu : conj (dirVec z 0) * dirVec z 0 + conj (dirVec z 1) * dirVec z 1 = 1 := by
    have h := dirVec_unit z
    simpa only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def] using h
  have hrot : ∀ d₀ d₁ : ℂ,
      ‖d₀‖ ^ 2 + ‖d₁‖ ^ 2 =
        ‖conj (dirVec z 0) * d₀ + conj (dirVec z 1) * d₁‖ ^ 2 +
          ‖conj (-conj (dirVec z 1)) * d₀ + conj (conj (dirVec z 0)) * d₁‖ ^ 2 := by
    intro d₀ d₁
    generalize dirVec z 0 = a at hz ⊢
    generalize dirVec z 1 = b at hz ⊢
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.neg_re, Complex.neg_im] at hz ⊢
    linear_combination -(d₀.re * d₀.re + d₀.im * d₀.im + (d₁.re * d₁.re + d₁.im * d₁.im)) * hz
  have h1 : conj (dirVec z 0) * (u₀ - dirVec z 0 * w) +
      conj (dirVec z 1) * (u₁ - dirVec z 1 * w) =
      -(w - (conj (dirVec z 0) * u₀ + conj (dirVec z 1) * u₁)) := by
    linear_combination -w * hu
  have h2 : conj (-conj (dirVec z 1)) * (u₀ - dirVec z 0 * w) +
      conj (conj (dirVec z 0)) * (u₁ - dirVec z 1 * w) =
      conj (perp (dirVec z) 0) * u₀ + conj (perp (dirVec z) 1) * u₁ := by
    change conj (-conj (dirVec z 1)) * (u₀ - dirVec z 0 * w) +
        conj (conj (dirVec z 0)) * (u₁ - dirVec z 1 * w) =
      conj (-conj (dirVec z 1)) * u₀ + conj (conj (dirVec z 0)) * u₁
    simp only [map_neg, Complex.conj_conj]
    ring
  rw [hrot (u₀ - dirVec z 0 * w) (u₁ - dirVec z 1 * w), h1, norm_neg, h2]

/-! ## Exact Pythagorean identity for a surface hop -/

private lemma cellSites_surface_ext (cell : V → ι) (Y : Finset V) {x y : V}
    (hxy : cell x ≠ cell y) (hyY : y ∉ Y) :
    cellSites cell (insert x Y) (cell y) =
      insert y (cellSites cell (insert y Y) (cell y)) := by
  ext z
  simp only [cellSites, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
  constructor
  · rintro ⟨hc, hzx, hzY⟩
    by_cases hzy : z = y
    · exact Or.inl hzy
    · exact Or.inr ⟨hc, hzy, hzY⟩
  · rintro (rfl | ⟨hc, hzy, hzY⟩)
    · exact ⟨rfl, fun h => hxy (congrArg cell h.symm), hyY⟩
    · exact ⟨hc, fun h => hxy ((congrArg cell h).symm.trans hc), hzY⟩

private lemma cellSites_surface_other (cell : V → ι) (Y : Finset V) {x y : V} {k : ι}
    (hxk : cell x ≠ k) (hyk : cell y ≠ k) :
    cellSites cell (insert y Y) k = cellSites cell (insert x Y) k := by
  ext z
  simp only [cellSites, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
  constructor
  · rintro ⟨hc, _, hzY⟩
    exact ⟨hc, fun h => hxk (h ▸ hc), hzY⟩
  · rintro ⟨hc, _, hzY⟩
    exact ⟨hc, fun h => hyk (h ▸ hc), hzY⟩

private lemma extSpinSites_surface_insert (cell : V → ι) (extCells : Finset ι)
    (Y : Finset V) {x y : V} (hxI : cell x ∉ extCells) (hyE : cell y ∈ extCells) (hyY : y ∉ Y) :
    extSpinSites cell extCells (insert x Y) =
      insert y (extSpinSites cell extCells (insert y Y)) := by
  ext z
  simp only [mem_extSpinSites_iff, Finset.mem_insert, not_or]
  constructor
  · rintro ⟨hzE, _, hzY⟩
    by_cases hzy : z = y
    · exact Or.inl hzy
    · exact Or.inr ⟨hzE, hzy, hzY⟩
  · rintro (rfl | ⟨hzE, _, hzY⟩)
    · exact ⟨hyE, fun h => hxI (h ▸ hyE), hyY⟩
    · exact ⟨hzE, fun h => hxI (h ▸ hzE), hzY⟩

/-- Exact Pythagorean decomposition of the surface-hop defect
`ϱ_ω = f_ω(X̂; y)(U_{yx} Ψ) - χ_D ⊗_x f_ω(X̂; x)(Ψ)` for `x ∈ I` (`cell x ∉ extCells`) and
`y ∈ D ⊆ E` (`hyE : cell y ∈ extCells`), assuming `Dummy (insert x Y) Ψ`. -/
theorem surface_hop_pythagorean (cell : V → ι) (extCells : Finset ι) (Y : Finset V)
    {x y : V} (hxI : cell x ∉ extCells) (hyE : cell y ∈ extCells) (hyY : y ∉ Y)
    (ω : ExtLabel V extCells) (Ψ : Cfg V → ℂ) (hΨ : Dummy (insert x Y) Ψ) :
    let i₀ : ↥extCells := ⟨cell y, hyE⟩
    let A := cellSites cell (insert y Y) (cell y)
    let S := (Finset.univ : Finset ↥extCells).erase i₀
    sqn (fun τ =>
      partAmpl cell extCells (insert y Y) ω (fun σ => Ψ (swapCfg x y σ)) τ -
        tensorSpinAt x (dirVec (ω i₀).1) (partAmpl cell extCells (insert x Y) ω Ψ) τ) =
      partNorm (extSpinSites cell extCells (insert x Y))
        (fun σ => (cellVec (insert y A) (ω i₀) σ - alignVec A y (ω i₀) σ) *
          ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ +
      partNorm (extSpinSites cell extCells (insert x Y))
        (fun σ => flippedVec A y (ω i₀) σ *
          ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ := by
  intro i₀ A S
  set T_x := extSpinSites cell extCells (insert x Y)
  set T_y := extSpinSites cell extCells (insert y Y)
  set R : Cfg V → ℂ := fun σ => ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ
  have hcell_ne : cell x ≠ cell y := fun h => hxI (h ▸ hyE)
  have hxy : x ≠ y := fun h => hcell_ne (congrArg cell h)
  have hxTx : x ∉ T_x := fun h => hxI (mem_extSpinSites_iff.mp h).1
  have hxTy : x ∉ T_y := fun h => hxI (mem_extSpinSites_iff.mp h).1
  have hyTy : y ∉ T_y := fun h => (mem_extSpinSites_iff.mp h).2 (Finset.mem_insert_self y Y)
  have hTx_eq : T_x = insert y T_y := extSpinSites_surface_insert cell extCells Y hxI hyE hyY
  have hyTx : y ∈ T_x := by rw [hTx_eq]; exact Finset.mem_insert_self y T_y
  have hcell_x : cellSites cell (insert x Y) (cell y) = insert y A :=
    cellSites_surface_ext cell Y hcell_ne hyY
  have hΨx : ∀ σ : Cfg V, σ x ≠ 0 → Ψ σ = 0 :=
    fun σ hne => hΨ σ ⟨x, Finset.mem_insert_self x Y, hne⟩
  have hR_swap : ∀ σ : Cfg V, R (swapCfg x y σ) = R σ := by
    intro σ
    dsimp only [R]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk_ne : k ≠ i₀ := Finset.ne_of_mem_erase hk
    have hkx : cell x ≠ k.1 := fun h => hxI (h ▸ k.2)
    have hky : cell y ≠ k.1 := fun h => hk_ne (Subtype.ext h.symm)
    refine cellVec_congr _ _ _ _ fun z hz => ?_
    have hzc : cell z = k.1 := (Finset.mem_filter.mp hz).2.1
    have hzx : z ≠ x := fun h => hkx (h ▸ hzc)
    have hzy : z ≠ y := fun h => hky (h ▸ hzc)
    simp [swapCfg, Equiv.swap_apply_of_ne_of_ne hzx hzy]
  have hA_swap : ∀ σ : Cfg V, cellVec A (ω i₀) (swapCfg x y σ) = cellVec A (ω i₀) σ := by
    intro σ
    refine cellVec_congr _ _ _ _ fun z hz => ?_
    have hzc : cell z = cell y := (Finset.mem_filter.mp hz).2.1
    have hzx : z ≠ x := fun h => hcell_ne (h ▸ hzc)
    have hzy : z ≠ y := fun h =>
      (Finset.mem_filter.mp hz).2.2 (h ▸ Finset.mem_insert_self y Y)
    simp [swapCfg, Equiv.swap_apply_of_ne_of_ne hzx hzy]
  have hprod_y : ∀ σ : Cfg V,
      extProdVec cell extCells (insert y Y) ω σ = cellVec A (ω i₀) σ * R σ := by
    intro σ
    unfold extProdVec
    rw [← Finset.mul_prod_erase Finset.univ
      (fun k : ↥extCells => cellVec (cellSites cell (insert y Y) k.1) (ω k) σ)
      (Finset.mem_univ i₀)]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk_ne : k ≠ i₀ := Finset.ne_of_mem_erase hk
    rw [cellSites_surface_other cell Y (fun h => hxI (h ▸ k.2))
      (fun h => hk_ne (Subtype.ext h.symm))]
  have hprod_x : ∀ σ : Cfg V,
      extProdVec cell extCells (insert x Y) ω σ = cellVec (insert y A) (ω i₀) σ * R σ := by
    intro σ
    unfold extProdVec
    rw [← Finset.mul_prod_erase Finset.univ
      (fun k : ↥extCells => cellVec (cellSites cell (insert x Y) k.1) (ω k) σ)
      (Finset.mem_univ i₀)]
    rw [show i₀.1 = cell y from rfl, hcell_x]
  -- Split all three configuration sums along site `x`
  let ρ₁ : Cfg V → ℂ := fun σ => (cellVec (insert y A) (ω i₀) σ - alignVec A y (ω i₀) σ) * R σ
  let ρ₂ : Cfg V → ℂ := fun σ => flippedVec A y (ω i₀) σ * R σ
  let δ : Cfg V → ℂ := fun τ =>
    partAmpl cell extCells (insert y Y) ω (fun σ => Ψ (swapCfg x y σ)) τ -
      tensorSpinAt x (dirVec (ω i₀).1) (partAmpl cell extCells (insert x Y) ω Ψ) τ
  change sqn δ = partNorm T_x ρ₁ Ψ + partNorm T_x ρ₂ Ψ
  unfold sqn partNorm
  rw [sum_site_split x (fun τ => ‖δ τ‖ ^ 2),
    sum_site_split x (fun τ => if ∀ z ∈ T_x, τ z = 0 then
      ‖∑ σ : Cfg V, if ∀ z, z ∉ T_x → σ z = τ z then conj (ρ₁ σ) * Ψ σ else 0‖ ^ 2 else 0),
    sum_site_split x (fun τ => if ∀ z ∈ T_x, τ z = 0 then
      ‖∑ σ : Cfg V, if ∀ z, z ∉ T_x → σ z = τ z then conj (ρ₂ σ) * Ψ σ else 0‖ ^ 2 else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases hτx : τ x = 0
  · rw [if_pos hτx, if_pos hτx, if_pos hτx]
    have hup0 : Function.update τ x 0 = τ := by
      funext z
      by_cases hz : z = x
      · subst hz; simp [hτx]
      · simp [hz]
    have hTx_up1 : (∀ z ∈ T_x, Function.update τ x 1 z = 0) ↔ (∀ z ∈ T_x, τ z = 0) := by
      constructor <;> intro h z hz
      · have hzx : z ≠ x := fun e => hxTx (e ▸ hz)
        simpa [Function.update_of_ne hzx] using h z hz
      · have hzx : z ≠ x := fun e => hxTx (e ▸ hz)
        simpa [Function.update_of_ne hzx] using h z hz
    -- At `Function.update τ x 1`, `Ψ` vanishes on every matching `σ` because `σ x = 1 ≠ 0`
    have hvan1 : ∀ ρ : Cfg V → ℂ,
        (if ∀ z ∈ T_x, Function.update τ x 1 z = 0 then
          ‖∑ σ : Cfg V, if ∀ z, z ∉ T_x → σ z = Function.update τ x 1 z then
            conj (ρ σ) * Ψ σ else 0‖ ^ 2 else 0) = 0 := by
      intro ρ
      split_ifs with h1
      · have hs0 : (∑ σ : Cfg V, if ∀ z, z ∉ T_x → σ z = Function.update τ x 1 z then
            conj (ρ σ) * Ψ σ else 0) = 0 := by
          refine Finset.sum_eq_zero fun σ _ => ?_
          split_ifs with hσ
          · have hσx : σ x = 1 := by simpa using hσ x hxTx
            rw [hΨx σ (by rw [hσx]; decide), mul_zero]
          · rfl
        rw [hs0, norm_zero, zero_pow two_ne_zero]
      · rfl
    rw [hup0, hvan1 ρ₁, hvan1 ρ₂, add_zero, add_zero]
    -- Now analyze `τ` according to whether `∀ z ∈ T_x, τ z = 0`
    by_cases hτTx : ∀ z ∈ T_x, τ z = 0
    · rw [if_pos hτTx, if_pos hτTx]
      have hτTy : ∀ z ∈ T_y, τ z = 0 := fun z hz =>
        hτTx z (by rw [hTx_eq]; exact Finset.mem_insert_of_mem hz)
      have hτy : τ y = 0 := hτTx y hyTx
      -- Evaluate `partAmpl ... (insert y Y) ... (Function.update τ x j)` for `j : Fin 2`
      let u : Fin 2 → ℂ := fun j =>
        ∑ σ : Cfg V, if (∀ z, z ∉ T_x → σ z = τ z) ∧ σ y = j then
          conj (cellVec A (ω i₀) σ * R σ) * Ψ σ else 0
      let w : ℂ :=
        ∑ σ : Cfg V, if ∀ z, z ∉ T_x → σ z = τ z then
          conj (cellVec (insert y A) (ω i₀) σ * R σ) * Ψ σ else 0
      have hu_eval : ∀ j : Fin 2,
          partAmpl cell extCells (insert y Y) ω (fun σ => Ψ (swapCfg x y σ))
            (Function.update τ x j) = u j := by
        intro j
        unfold partAmpl partialInner
        have hTy_j : ∀ z ∈ T_y, Function.update τ x j z = 0 := by
          intro z hz
          have hzx : z ≠ x := fun e => hxTy (e ▸ hz)
          rw [Function.update_of_ne hzx]
          exact hτTy z hz
        rw [if_pos hTy_j]
        -- Reindex `σ` by `swapCfg x y`
        rw [← sum_swapCfg x y (fun σ =>
          if ∀ z, z ∉ T_y → σ z = Function.update τ x j z then
            conj (extProdVec cell extCells (insert y Y) ω σ) * Ψ (swapCfg x y σ) else 0)]
        dsimp only [u]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hcond : (∀ z, z ∉ T_y → swapCfg x y σ z = Function.update τ x j z) ↔
            ((∀ z, z ∉ T_x → σ z = τ z) ∧ σ y = j) := by
          constructor
          · intro h
            refine ⟨fun z hzTx => ?_, ?_⟩
            · by_cases hzx : z = x
              · subst hzx
                have hy := h y hyTy
                simpa [swapCfg, Function.update_of_ne hxy.symm, hτy, hτx] using hy
              · have hzy : z ≠ y := fun e => hzTx (e ▸ hyTx)
                have hzTy : z ∉ T_y := fun hm =>
                  hzTx (by rw [hTx_eq]; exact Finset.mem_insert_of_mem hm)
                have hz := h z hzTy
                simpa [swapCfg, Equiv.swap_apply_of_ne_of_ne hzx hzy,
                  Function.update_of_ne hzx] using hz
            · have hx := h x hxTy
              simpa [swapCfg] using hx
          · rintro ⟨hout, hσy⟩ z hzTy
            by_cases hzx : z = x
            · subst hzx; simpa [swapCfg] using hσy
            · by_cases hzy : z = y
              · subst hzy
                have hσx := hout x hxTx
                simpa [swapCfg, Function.update_of_ne hxy.symm, hτx, hτy] using hσx
              · have hzTx : z ∉ T_x := by
                  rw [hTx_eq, Finset.mem_insert, not_or]
                  exact ⟨hzy, hzTy⟩
                have hz := hout z hzTx
                simpa [swapCfg, Equiv.swap_apply_of_ne_of_ne hzx hzy,
                  Function.update_of_ne hzx] using hz
        by_cases hc : (∀ z, z ∉ T_x → σ z = τ z) ∧ σ y = j
        · rw [if_pos (hcond.mpr hc), if_pos hc, swapCfg_swapCfg,
            hprod_y (swapCfg x y σ), hA_swap σ, hR_swap σ]
        · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]
      have hw_eval : ∀ j : Fin 2,
          tensorSpinAt x (dirVec (ω i₀).1) (partAmpl cell extCells (insert x Y) ω Ψ)
            (Function.update τ x j) = dirVec (ω i₀).1 j * w := by
        intro j
        unfold tensorSpinAt
        rw [Function.update_self, Function.update_idem, hup0]
        congr 1
        unfold partAmpl partialInner
        rw [if_pos hτTx]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [hprod_x σ]
      have hδ0 : δ τ = u 0 - dirVec (ω i₀).1 0 * w := by
        dsimp only [δ]
        have h0 := hu_eval 0
        have hw0 := hw_eval 0
        rw [hup0] at h0 hw0
        rw [h0, hw0]
      have hδ1 : δ (Function.update τ x 1) = u 1 - dirVec (ω i₀).1 1 * w := by
        dsimp only [δ]
        rw [hu_eval 1, hw_eval 1]
      rw [hδ0, hδ1, parseval_surface_pair (ω i₀).1 (u 0) (u 1) w]
      -- Match the two rotated terms to `ρ₁` and `ρ₂`
      have h01 : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
      have h01_ne : (0 : Fin 2) ≠ 1 := by decide
      have halign_sum : w - (conj (dirVec (ω i₀).1 0) * u 0 + conj (dirVec (ω i₀).1 1) * u 1) =
          ∑ σ : Cfg V, if ∀ z, z ∉ T_x → σ z = τ z then conj (ρ₁ σ) * Ψ σ else 0 := by
        dsimp only [w, u, ρ₁]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        by_cases hσ : ∀ z, z ∉ T_x → σ z = τ z
        · rcases h01 (σ y) with hy0 | hy1
          · rw [if_pos hσ, if_pos ⟨hσ, hy0⟩, if_neg (fun h => h01_ne (hy0.symm.trans h.2)), if_pos hσ]
            simp only [alignVec, hy0, sub_mul, map_sub, map_mul]; ring
          · rw [if_pos hσ, if_neg (fun h => h01_ne (h.2.symm.trans hy1)), if_pos ⟨hσ, hy1⟩, if_pos hσ]
            simp only [alignVec, hy1, sub_mul, map_sub, map_mul]; ring
        · rw [if_neg hσ, if_neg (fun h => hσ h.1), if_neg (fun h => hσ h.1), if_neg hσ]; ring
      have hflip_sum : conj (perp (dirVec (ω i₀).1) 0) * u 0 +
            conj (perp (dirVec (ω i₀).1) 1) * u 1 =
          ∑ σ : Cfg V, if ∀ z, z ∉ T_x → σ z = τ z then conj (ρ₂ σ) * Ψ σ else 0 := by
        dsimp only [u, ρ₂]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        by_cases hσ : ∀ z, z ∉ T_x → σ z = τ z
        · rcases h01 (σ y) with hy0 | hy1
          · simp [hσ, hy0, h01_ne, flippedVec, map_mul]; ring
          · simp [hσ, hy1, h01_ne.symm, flippedVec, map_mul]; ring
        · simp [hσ]
      rw [halign_sum, hflip_sum]
    · rw [if_neg hτTx, if_neg hτTx, add_zero]
      -- When `¬ (∀ z ∈ T_x, τ z = 0)`, either `∃ z ∈ T_y, τ z ≠ 0` or `τ y ≠ 0`;
      -- in both subcases `δ (Function.update τ x j) = 0` for `j = 0, 1`.
      have hδ_zero : ∀ j : Fin 2, δ (Function.update τ x j) = 0 := by
        intro j
        dsimp only [δ]
        have hwx : tensorSpinAt x (dirVec (ω i₀).1) (partAmpl cell extCells (insert x Y) ω Ψ)
            (Function.update τ x j) = 0 := by
          unfold tensorSpinAt
          rw [Function.update_idem, hup0]
          unfold partAmpl partialInner
          rw [if_neg hτTx, mul_zero]
        have huy : partAmpl cell extCells (insert y Y) ω (fun σ => Ψ (swapCfg x y σ))
            (Function.update τ x j) = 0 := by
          unfold partAmpl partialInner
          by_cases hTy_j : ∀ z ∈ T_y, Function.update τ x j z = 0
          · rw [if_pos hTy_j]
            have hτy_ne : τ y ≠ 0 := by
              intro hy0
              apply hτTx
              intro z hz
              rw [hTx_eq] at hz
              rcases Finset.mem_insert.mp hz with rfl | hzTy
              · exact hy0
              · have hzx : z ≠ x := fun e => hxTy (e ▸ hzTy)
                simpa [Function.update_of_ne hzx] using hTy_j z hzTy
            refine Finset.sum_eq_zero fun σ _ => ?_
            split_ifs with hσ
            · have hσy : σ y = τ y := by
                have := hσ y hyTy
                rwa [Function.update_of_ne hxy.symm] at this
              have hswap_x : swapCfg x y σ x ≠ 0 := by
                simpa [swapCfg, hσy] using hτy_ne
              dsimp only
              rw [hΨx (swapCfg x y σ) hswap_x, mul_zero]
            · rfl
          · rw [if_neg hTy_j]
        rw [huy, hwx, sub_zero]
      have h0 := hδ_zero 0
      rw [hup0] at h0
      rw [h0, hδ_zero 1, norm_zero, zero_pow two_ne_zero, add_zero]
  · simp [hτx]

end SurfaceHelpers

/-! ## Abstract finite-set surface-bond bound -/

section AbstractSurfaceBond

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- Abstract surface-bond estimate on an arbitrary finite site set `V`:
for `x ∈ I` (`cell x ∉ extCells`), `y ∈ E` (`cell y ∈ extCells`), `x, y ∉ Y`, and
`A = cellSites cell (insert y Y) (cell y)` satisfying `16 ≤ A.card`,
`∫ ‖f_ω(X̂; y)(Φ) - χ_D ⊗_x f_ω(X̂; x)(Ψ)‖² dω` is bounded by `2 ‖Φ - U_{yx} Ψ‖²` plus
single-cell spin-flip and alignment errors on `A` and `insert y A`. -/
theorem surface_bond_abstract (cell : V → ι) (extCells : Finset ι) (Y : Finset V)
    {x y : V} (hxI : cell x ∉ extCells) (hyE : cell y ∈ extCells) (hyY : y ∉ Y)
    (Ψ Φ : Cfg V → ℂ) (hΨ : Dummy (insert x Y) Ψ)
    (hA16 : 16 ≤ (cellSites cell (insert y Y) (cell y)).card) :
    let i₀ : ↥extCells := ⟨cell y, hyE⟩
    let A := cellSites cell (insert y Y) (cell y)
    Integrable (fun ω : ExtLabel V extCells =>
      sqn (fun τ =>
        partAmpl cell extCells (insert y Y) ω Φ τ -
          tensorSpinAt x (dirVec (ω i₀).1) (partAmpl cell extCells (insert x Y) ω Ψ) τ))
      (extLabelMeasure V extCells) ∧
    ∫ ω : ExtLabel V extCells,
      sqn (fun τ =>
        partAmpl cell extCells (insert y Y) ω Φ τ -
          tensorSpinAt x (dirVec (ω i₀).1) (partAmpl cell extCells (insert x Y) ω Ψ) τ)
      ∂extLabelMeasure V extCells ≤
      2 * sqn (hopFromTo Ψ Φ x y) +
        604 / (A.card : ℝ) * (∑ q ∈ A, pairE y q Ψ + sqn Ψ) +
        288 / (A.card : ℝ) ^ 2 *
          ∑ p ∈ insert y A, ∑ q ∈ (insert y A).erase p, pairE p q Ψ := by
  intro i₀ A
  have hA16' : 16 ≤ A.card := hA16
  have hcell_ne : cell x ≠ cell y := fun h => hxI (h ▸ hyE)
  have hyA : y ∉ A := fun h =>
    (Finset.mem_filter.mp h).2.2 (Finset.mem_insert_self y Y)
  have hxA : x ∉ A := fun h =>
    hcell_ne (Finset.mem_filter.mp h).2.1
  have hcell_x : cellSites cell (insert x Y) (cell y) = insert y A :=
    cellSites_surface_ext cell Y hcell_ne hyY
  have hcard_ins : (insert y A).card = A.card + 1 := Finset.card_insert_of_notMem hyA
  have hA_pos : (0 : ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
  have hA_ge1 : (1 : ℝ) ≤ A.card := by exact_mod_cast (show 1 ≤ A.card by omega)
  have hA_le_ins : (A.card : ℝ) ≤ (insert y A).card := by
    rw [hcard_ins]; exact_mod_cast Nat.le_succ A.card
  -- Measurability of the target integrand
  let f : ExtLabel V extCells → ℝ := fun ω =>
    sqn (fun τ =>
      partAmpl cell extCells (insert y Y) ω Φ τ -
        tensorSpinAt x (dirVec (ω i₀).1) (partAmpl cell extCells (insert x Y) ω Ψ) τ)
  have hf_meas : Measurable f := by
    dsimp only [f]
    unfold sqn tensorSpinAt
    refine Finset.measurable_sum _ fun τ _ => ?_
    have hm1 := measurable_partAmpl_apply cell extCells (insert y Y) Φ τ
    have hm2 := ((measurable_dirVec_label (τ x)).comp (measurable_pi_apply i₀)).mul
      (measurable_partAmpl_apply cell extCells (insert x Y) Ψ (Function.update τ x 0))
    exact (hm1.sub hm2).norm.pow_const 2
  have hf_nn : ∀ ω, 0 ≤ f ω := fun _ => sqn_nn _
  -- Five integrable majorant pieces
  let ValidY : Label V → Prop := fun p => p.2 ⊆ A ∧ 2 * p.2.card ≤ A.card
  let ManyA : Label V → Prop := fun p => A.card < 8 * p.2.card
  let FewFlipY : Label V → Prop := fun p =>
    y ∈ p.2 ∧ 4 * p.2.card ≤ (insert y A).card
  let GoodA : Label V → Prop := fun p => p.2 ⊆ A ∧ 8 * p.2.card ≤ A.card
  let ManyX : Label V → Prop := fun p => (insert y A).card < 16 * p.2.card
  let ManyAY : Label V → Prop := fun p => A.card < 16 * p.2.card
  have hm_ManyX : MeasurableSet {p : Label V | ManyX p} :=
    measurable_flips_label fun B => (insert y A).card < 16 * B.card
  have hm_ManyAY : MeasurableSet {p : Label V | ManyAY p} :=
    measurable_flips_label fun B => A.card < 16 * B.card
  have hm_FewFlipY : MeasurableSet {p : Label V | FewFlipY p} :=
    measurable_flips_label fun B => y ∈ B ∧ 4 * B.card ≤ (insert y A).card
  have hm_GoodA : MeasurableSet {p : Label V | GoodA p} :=
    measurable_flips_label fun B => B ⊆ A ∧ 8 * B.card ≤ A.card
  -- 1. Hop term: `2 * sqn (partAmpl ... (hopFromTo Ψ Φ x y))`
  obtain ⟨hi_hop, heq_hop⟩ :=
    integral_sqn_partAmpl cell extCells (insert y Y) (hopFromTo Ψ Φ x y)
  -- 2. Many flips on `(insert x Y)` (cell `insert y A`)
  obtain ⟨hi_mx, heq_mx⟩ :=
    integral_partAmpl_one_cell cell extCells (insert x Y) Ψ i₀ ManyX hm_ManyX
  have hb_mx : ∫ ω, (if ManyX (ω i₀) then sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0)
      ∂extLabelMeasure V extCells ≤
      32 / (A.card : ℝ) ^ 2 *
        ∑ p ∈ insert y A, ∑ q ∈ (insert y A).erase p, pairE p q Ψ := by
    rw [heq_mx]
    change ∫ p : Label V, (if ManyX p then
        partNorm (cellSites cell (insert x Y) (cell y))
          (cellVec (cellSites cell (insert x Y) (cell y)) p) Ψ else 0) ∂labelMeasure V ≤ _
    rw [hcell_x]
    refine (many_flips (insert y A) Ψ).trans ?_
    refine mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => spinPairE_nn p q Ψ)
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hA_pos 2)
      (pow_le_pow_left₀ hA_pos.le hA_le_ins 2)
  -- 3. Many flips on `(insert y Y)` for `Ψ ∘ swapCfg x y` (cell `A`)
  obtain ⟨hi_my, heq_my⟩ :=
    integral_partAmpl_one_cell cell extCells (insert y Y)
      (fun σ => Ψ (swapCfg x y σ)) i₀ ManyAY hm_ManyAY
  have hb_my : ∫ ω, (if ManyAY (ω i₀) then
        sqn (partAmpl cell extCells (insert y Y) ω (fun σ => Ψ (swapCfg x y σ))) else 0)
      ∂extLabelMeasure V extCells ≤
      32 / (A.card : ℝ) ^ 2 *
        ∑ p ∈ insert y A, ∑ q ∈ (insert y A).erase p, pairE p q Ψ := by
    rw [heq_my]
    refine (many_flips A (fun σ => Ψ (swapCfg x y σ))).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have heq_A : ∑ p ∈ A, ∑ q ∈ A.erase p, pairE p q (fun σ => Ψ (swapCfg x y σ)) =
        ∑ p ∈ A, ∑ q ∈ A.erase p, pairE p q Ψ := by
      refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
      have hqA : q ∈ A := Finset.mem_of_mem_erase hq
      exact pairE_swapCfg_of_ne
        (by rintro rfl; exact hxA hp) (by rintro rfl; exact hxA hqA)
        (by rintro rfl; exact hyA hp) (by rintro rfl; exact hyA hqA) Ψ
    rw [heq_A]
    have hsub : A ⊆ insert y A := Finset.subset_insert y A
    refine (Finset.sum_le_sum fun p _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase p hsub)
        fun q _ _ => spinPairE_nn p q Ψ).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun p _ _ => Finset.sum_nonneg fun q _ => spinPairE_nn p q Ψ
  -- 4. Flip at `y` on `(insert x Y)` (cell `insert y A`)
  obtain ⟨hi_fy, heq_fy⟩ :=
    integral_partAmpl_one_cell cell extCells (insert x Y) Ψ i₀ FewFlipY hm_FewFlipY
  have hb_fy : ∫ ω, (if FewFlipY (ω i₀) then
        sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0)
      ∂extLabelMeasure V extCells ≤
      4 / (A.card : ℝ) * ∑ q ∈ A, pairE y q Ψ := by
    rw [heq_fy]
    change ∫ p : Label V, (if FewFlipY p then
        partNorm (cellSites cell (insert x Y) (cell y))
          (cellVec (cellSites cell (insert x Y) (cell y)) p) Ψ else 0) ∂labelMeasure V ≤ _
    rw [hcell_x]
    refine (lemma_3_2_flip (insert y A) y (Finset.mem_insert_self y A) Ψ).trans ?_
    rw [Finset.erase_insert hyA]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) hA_pos hA_le_ins)
      (Finset.sum_nonneg fun q _ => spinPairE_nn y q Ψ)
  -- 5. Aligned defect and flipped spin at `y` on `GoodA` via `integral_ext_one_cell`
  let S := (Finset.univ : Finset ↥extCells).erase i₀
  have hT_eq : insert y A ∪ S.biUnion (fun k => cellSites cell (insert x Y) k.1) =
      extSpinSites cell extCells (insert x Y) := by
    rw [← hcell_x, extSpinSites_eq_biUnion]
    ext z
    simp only [S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ,
      and_true, true_and]
    constructor
    · rintro (h0 | ⟨k, _, hk⟩)
      · exact ⟨i₀, h0⟩
      · exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩
      by_cases hki : k = i₀
      · subst hki; exact Or.inl hk
      · exact Or.inr ⟨k, hki, hk⟩
  have hdisj_S : ∀ k : ↥extCells, k ≠ i₀ →
      Disjoint (cellSites cell (insert x Y) k.1) (insert y A) := by
    intro k hk
    rw [← hcell_x]
    exact cellSites_disjoint_of_ne cell (insert x Y) (fun h => hk (Subtype.ext h))
  obtain ⟨M₁, hM₁0, hM₁⟩ := cellVec_bounded (insert y A)
  obtain ⟨M₂, hM₂0, hM₂⟩ := cellVec_bounded A
  have herr_meas : ∀ σ, Measurable fun p : Label V =>
      cellVec (insert y A) p σ - alignVec A y p σ :=
    fun σ => (measurable_cellVec_label (insert y A) σ).sub (measurable_alignVec A y σ)
  have h01_fin : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
  have herr_bd : ∃ M : ℝ, ∀ p σ, ‖cellVec (insert y A) p σ - alignVec A y p σ‖ ≤ M := by
    refine ⟨M₁ + M₂, fun p σ => (norm_sub_le _ _).trans (add_le_add (hM₁ p σ) ?_)⟩
    unfold alignVec
    rw [norm_mul]
    have hd : ‖dirVec p.1 (σ y)‖ ≤ 1 := by
      have hs := dirVec_norm_sq_sum p.1
      rw [Fin.sum_univ_two] at hs
      rcases h01_fin (σ y) with h0 | h1
      · rw [h0]; nlinarith [norm_nonneg (dirVec p.1 0), sq_nonneg ‖dirVec p.1 1‖]
      · rw [h1]; nlinarith [norm_nonneg (dirVec p.1 1), sq_nonneg ‖dirVec p.1 0‖]
    exact (mul_le_of_le_one_right (norm_nonneg _) hd).trans (hM₂ p σ)
  have hfl_bd : ∃ M : ℝ, ∀ p σ, ‖flippedVec A y p σ‖ ≤ M := by
    refine ⟨M₂, fun p σ => ?_⟩
    unfold flippedVec
    rw [norm_mul]
    have hp : ‖perp (dirVec p.1) (σ y)‖ ≤ 1 := by
      have hs := dirVec_norm_sq_sum p.1
      rw [Fin.sum_univ_two] at hs
      rcases h01_fin (σ y) with h0 | h1
      · rw [h0]; change ‖-conj (dirVec p.1 1)‖ ≤ 1
        rw [norm_neg, RCLike.norm_conj]
        nlinarith [norm_nonneg (dirVec p.1 1), sq_nonneg ‖dirVec p.1 0‖]
      · rw [h1]; change ‖conj (dirVec p.1 0)‖ ≤ 1
        rw [RCLike.norm_conj]
        nlinarith [norm_nonneg (dirVec p.1 0), sq_nonneg ‖dirVec p.1 1‖]
    exact (mul_le_of_le_one_right (norm_nonneg _) hp).trans (hM₂ p σ)
  obtain ⟨hi_al, heq_al⟩ := integral_ext_one_cell cell extCells (insert x Y) (insert y A) i₀
    hdisj_S Ψ (fun p σ => cellVec (insert y A) p σ - alignVec A y p σ)
    herr_meas herr_bd GoodA hm_GoodA
  rw [hT_eq] at hi_al heq_al
  have hb_al : ∫ ω, (if GoodA (ω i₀) then
        partNorm (extSpinSites cell extCells (insert x Y))
          (fun σ => (cellVec (insert y A) (ω i₀) σ - alignVec A y (ω i₀) σ) *
            ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ else 0)
      ∂extLabelMeasure V extCells ≤
      100 / (A.card : ℝ) * (∑ q ∈ A, pairE y q Ψ + sqn Ψ) := by
    rw [heq_al]
    obtain ⟨hal_int, hal_le⟩ := align_error A y hyA (by omega) Ψ
    have hm_g : Measurable fun p : Label V =>
        if GoodA p then partNorm (insert y A)
          (fun σ => cellVec (insert y A) p σ - alignVec A y p σ) Ψ else 0 :=
      Measurable.ite hm_GoodA
        (measurable_partNorm_fun (insert y A) _ herr_meas Ψ) measurable_const
    have hpt : ∀ p : Label V,
        (if GoodA p then partNorm (insert y A)
          (fun σ => cellVec (insert y A) p σ - alignVec A y p σ) Ψ else 0) ≤
        (if p.2 ⊆ A ∧ 4 * p.2.card ≤ A.card then partNorm (insert y A)
          (fun σ => cellVec (insert y A) p σ - alignVec A y p σ) Ψ else 0) := by
      intro p
      by_cases hg : GoodA p
      · rw [if_pos hg, if_pos ⟨hg.1, by have := hg.2; omega⟩]
      · rw [if_neg hg]
        split_ifs <;> [exact partNorm_nn _ _ _; exact le_rfl]
    have hg_int : Integrable (fun p : Label V =>
        if GoodA p then partNorm (insert y A)
          (fun σ => cellVec (insert y A) p σ - alignVec A y p σ) Ψ else 0) (labelMeasure V) :=
      hal_int.mono' hm_g.aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (by split_ifs <;> [exact partNorm_nn _ _ _; exact le_rfl])]
        exact hpt p)
    refine (integral_mono hg_int hal_int hpt).trans (hal_le.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_
      (add_nonneg (Finset.sum_nonneg fun q _ => spinPairE_nn y q Ψ) (sqn_nn Ψ))
    rw [pow_two]
    exact div_le_div_of_nonneg_left (by norm_num) hA_pos (le_mul_of_one_le_right hA_pos.le hA_ge1)
  obtain ⟨hi_fl, heq_fl⟩ := integral_ext_one_cell cell extCells (insert x Y) (insert y A) i₀
    hdisj_S Ψ (flippedVec A y) (measurable_flippedVec A y) hfl_bd GoodA hm_GoodA
  rw [hT_eq] at hi_fl heq_fl
  have hb_fl : ∫ ω, (if GoodA (ω i₀) then
        partNorm (extSpinSites cell extCells (insert x Y))
          (fun σ => flippedVec A y (ω i₀) σ *
            ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ else 0)
      ∂extLabelMeasure V extCells ≤
      200 / (A.card : ℝ) * (∑ q ∈ A, pairE y q Ψ + sqn Ψ) := by
    rw [heq_fl]
    exact (flipped_weight A y hyA hA16 Ψ).2
  -- Assemble the integrable majorant `G`
  let G : ExtLabel V extCells → ℝ := fun ω =>
    2 * sqn (partAmpl cell extCells (insert y Y) ω (hopFromTo Ψ Φ x y)) +
    5 * (if ManyX (ω i₀) then sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0) +
    4 * (if ManyAY (ω i₀) then
      sqn (partAmpl cell extCells (insert y Y) ω (fun σ => Ψ (swapCfg x y σ))) else 0) +
    (if FewFlipY (ω i₀) then sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0) +
    2 * (if GoodA (ω i₀) then
      partNorm (extSpinSites cell extCells (insert x Y))
        (fun σ => (cellVec (insert y A) (ω i₀) σ - alignVec A y (ω i₀) σ) *
          ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ else 0) +
    2 * (if GoodA (ω i₀) then
      partNorm (extSpinSites cell extCells (insert x Y))
        (fun σ => flippedVec A y (ω i₀) σ *
          ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ else 0)
  have hG_int : Integrable G (extLabelMeasure V extCells) :=
    (((((hi_hop.const_mul 2).add (hi_mx.const_mul 5)).add (hi_my.const_mul 4)).add hi_fy).add
      (hi_al.const_mul 2)).add (hi_fl.const_mul 2)
  -- Pointwise domination `f ω ≤ G ω`
  have hle_G : ∀ ω : ExtLabel V extCells, f ω ≤ G ω := by
    intro ω
    dsimp only [f, G]
    have h0_hop : 0 ≤ sqn (partAmpl cell extCells (insert y Y) ω (hopFromTo Ψ Φ x y)) := sqn_nn _
    have h0_mx : 0 ≤ if ManyX (ω i₀) then sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0 :=
      by split_ifs <;> [exact sqn_nn _; exact le_rfl]
    have h0_my : 0 ≤ if ManyAY (ω i₀) then
        sqn (partAmpl cell extCells (insert y Y) ω (fun σ => Ψ (swapCfg x y σ))) else 0 :=
      by split_ifs <;> [exact sqn_nn _; exact le_rfl]
    have h0_fy : 0 ≤ if FewFlipY (ω i₀) then
        sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0 :=
      by split_ifs <;> [exact sqn_nn _; exact le_rfl]
    have h0_al : 0 ≤ if GoodA (ω i₀) then
        partNorm (extSpinSites cell extCells (insert x Y))
          (fun σ => (cellVec (insert y A) (ω i₀) σ - alignVec A y (ω i₀) σ) *
            ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ else 0 :=
      by split_ifs <;> [exact partNorm_nn _ _ _; exact le_rfl]
    have h0_fl : 0 ≤ if GoodA (ω i₀) then
        partNorm (extSpinSites cell extCells (insert x Y))
          (fun σ => flippedVec A y (ω i₀) σ *
            ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ else 0 :=
      by split_ifs <;> [exact partNorm_nn _ _ _; exact le_rfl]
    have hdummy_px : ∀ τ : Cfg V, τ x ≠ 0 →
        partAmpl cell extCells (insert x Y) ω Ψ τ = 0 :=
      fun τ hne => dummy_partAmpl hΨ τ
        ⟨x, Finset.mem_union_right _ (Finset.mem_insert_self x Y), hne⟩
    have hsq_tens : sqn (tensorSpinAt x (dirVec (ω i₀).1)
        (partAmpl cell extCells (insert x Y) ω Ψ)) =
        sqn (partAmpl cell extCells (insert x Y) ω Ψ) :=
      sqn_tensorSpinAt x (dirVec (ω i₀).1) (dirVec_norm_sq_sum (ω i₀).1) _ hdummy_px
    by_cases hval : ValidY (ω i₀)
    · -- Valid label at `(insert y Y)`: split into `hopFromTo` + `ϱ_ω`
      have hdecomp : (fun τ =>
          partAmpl cell extCells (insert y Y) ω Φ τ -
            tensorSpinAt x (dirVec (ω i₀).1) (partAmpl cell extCells (insert x Y) ω Ψ) τ) =
        fun τ =>
          partAmpl cell extCells (insert y Y) ω (hopFromTo Ψ Φ x y) τ +
            (partAmpl cell extCells (insert y Y) ω (fun σ => Ψ (swapCfg x y σ)) τ -
              tensorSpinAt x (dirVec (ω i₀).1) (partAmpl cell extCells (insert x Y) ω Ψ) τ) := by
        funext τ
        have hsub := congrFun (partAmpl_sub cell extCells (insert y Y) ω Φ
          (fun σ => Ψ (swapCfg x y σ))) τ
        unfold hopFromTo
        rw [hsub]
        ring
      have h1 := hdecomp ▸ sqn_add_le
        (partAmpl cell extCells (insert y Y) ω (hopFromTo Ψ Φ x y))
        (fun τ => partAmpl cell extCells (insert y Y) ω (fun σ => Ψ (swapCfg x y σ)) τ -
          tensorSpinAt x (dirVec (ω i₀).1) (partAmpl cell extCells (insert x Y) ω Ψ) τ)
      by_cases hmany : ManyA (ω i₀)
      · -- Many flips: `A.card < 8 * |B|` implies both `ManyX` and `ManyAY`
        have hmx : ManyX (ω i₀) := by
          dsimp only [ManyX, ManyA] at hmany ⊢
          rw [hcard_ins]; omega
        have hmy : ManyAY (ω i₀) := by
          dsimp only [ManyAY, ManyA] at hmany ⊢; omega
        have h2 := sqn_sub_le
          (partAmpl cell extCells (insert y Y) ω (fun σ => Ψ (swapCfg x y σ)))
          (tensorSpinAt x (dirVec (ω i₀).1) (partAmpl cell extCells (insert x Y) ω Ψ))
        rw [hsq_tens] at h2
        rw [if_pos hmx] at h0_mx ⊢
        rw [if_pos hmy] at h0_my ⊢
        linarith
      · -- Few flips and `ValidY`: `GoodA` holds, apply `surface_hop_pythagorean`
        have hgood : GoodA (ω i₀) := ⟨hval.1, Nat.le_of_not_lt hmany⟩
        have hpyth := surface_hop_pythagorean cell extCells Y hxI hyE hyY ω Ψ hΨ
        rw [hpyth] at h1
        rw [if_pos hgood, if_pos hgood]
        linarith
    · -- Invalid label at `(insert y Y)`: `f_ω(Ŷ; y)(Φ) = 0`
      have hp0 : partAmpl cell extCells (insert y Y) ω Φ = 0 :=
        partAmpl_eq_zero_of_not_valid Φ i₀ hval
      have hf_eq : sqn (fun τ =>
          partAmpl cell extCells (insert y Y) ω Φ τ -
            tensorSpinAt x (dirVec (ω i₀).1) (partAmpl cell extCells (insert x Y) ω Ψ) τ) =
        sqn (partAmpl cell extCells (insert x Y) ω Ψ) := by
        have hneg : sqn (fun τ =>
            (0 : Cfg V → ℂ) τ -
              tensorSpinAt x (dirVec (ω i₀).1) (partAmpl cell extCells (insert x Y) ω Ψ) τ) =
          sqn (tensorSpinAt x (dirVec (ω i₀).1) (partAmpl cell extCells (insert x Y) ω Ψ)) := by
          simp [sqn]
        rw [hp0, hneg, hsq_tens]
      rw [hf_eq]
      by_cases hsub : (ω i₀).2 ⊆ insert y A
      · by_cases hmany : ManyA (ω i₀)
        · have hmx : ManyX (ω i₀) := by
            dsimp only [ManyX, ManyA] at hmany ⊢
            rw [hcard_ins]; omega
          rw [if_pos hmx] at h0_mx ⊢
          linarith
        · have h8 : 8 * (ω i₀).2.card ≤ A.card := Nat.le_of_not_lt hmany
          have hnotA : ¬ (ω i₀).2 ⊆ A := fun hs => hval ⟨hs, by omega⟩
          have hyB : y ∈ (ω i₀).2 := by
            by_contra hny
            apply hnotA
            intro z hz
            rcases Finset.mem_insert.mp (hsub hz) with rfl | hzA
            · exact absurd hz hny
            · exact hzA
          have hfy : FewFlipY (ω i₀) := ⟨hyB, by rw [hcard_ins]; omega⟩
          rw [if_pos hfy]
          linarith
      · -- Not even a subset of `insert y A`: `f_ω(Ŷ; x)(Ψ) = 0`
        have hnot_x : ¬ ((ω i₀).2 ⊆ cellSites cell (insert x Y) i₀.1 ∧
            2 * (ω i₀).2.card ≤ (cellSites cell (insert x Y) i₀.1).card) := by
          intro h
          have : (ω i₀).2 ⊆ insert y A := by
            have h1 := h.1
            change (ω i₀).2 ⊆ cellSites cell (insert x Y) (cell y) at h1
            rwa [hcell_x] at h1
          exact hsub this
        have hz_px : sqn (partAmpl cell extCells (insert x Y) ω Ψ) = 0 := by
          rw [partAmpl_eq_zero_of_not_valid Ψ i₀ hnot_x]
          simp [sqn]
        linarith
  have hf_int : Integrable f (extLabelMeasure V extCells) :=
    hG_int.mono' hf_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (hf_nn ω)]
        exact hle_G ω)
  refine ⟨hf_int, (integral_mono hf_int hG_int hle_G).trans ?_⟩
  -- Integrate `G` term-by-term
  have hG_eq : ∫ ω, G ω ∂extLabelMeasure V extCells =
      2 * ∫ ω, sqn (partAmpl cell extCells (insert y Y) ω (hopFromTo Ψ Φ x y))
        ∂extLabelMeasure V extCells +
      5 * ∫ ω, (if ManyX (ω i₀) then sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0)
        ∂extLabelMeasure V extCells +
      4 * ∫ ω, (if ManyAY (ω i₀) then
        sqn (partAmpl cell extCells (insert y Y) ω (fun σ => Ψ (swapCfg x y σ))) else 0)
        ∂extLabelMeasure V extCells +
      ∫ ω, (if FewFlipY (ω i₀) then sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0)
        ∂extLabelMeasure V extCells +
      2 * ∫ ω, (if GoodA (ω i₀) then
        partNorm (extSpinSites cell extCells (insert x Y))
          (fun σ => (cellVec (insert y A) (ω i₀) σ - alignVec A y (ω i₀) σ) *
            ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ else 0)
        ∂extLabelMeasure V extCells +
      2 * ∫ ω, (if GoodA (ω i₀) then
        partNorm (extSpinSites cell extCells (insert x Y))
          (fun σ => flippedVec A y (ω i₀) σ *
            ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ else 0)
        ∂extLabelMeasure V extCells := by
    dsimp only [G]
    rw [integral_add_pt (integrable_add_pt (integrable_add_pt (integrable_add_pt (integrable_add_pt
          (hi_hop.const_mul 2) (hi_mx.const_mul 5)) (hi_my.const_mul 4)) hi_fy) (hi_al.const_mul 2))
          (hi_fl.const_mul 2),
      integral_add_pt (integrable_add_pt (integrable_add_pt (integrable_add_pt
          (hi_hop.const_mul 2) (hi_mx.const_mul 5)) (hi_my.const_mul 4)) hi_fy) (hi_al.const_mul 2),
      integral_add_pt (integrable_add_pt (integrable_add_pt
          (hi_hop.const_mul 2) (hi_mx.const_mul 5)) (hi_my.const_mul 4)) hi_fy,
      integral_add_pt (integrable_add_pt (hi_hop.const_mul 2) (hi_mx.const_mul 5))
          (hi_my.const_mul 4),
      integral_add_pt (hi_hop.const_mul 2) (hi_mx.const_mul 5),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul]
  rw [hG_eq, heq_hop]
  have h1 := mul_le_mul_of_nonneg_left hb_mx (by norm_num : (0 : ℝ) ≤ 5)
  have h2 := mul_le_mul_of_nonneg_left hb_my (by norm_num : (0 : ℝ) ≤ 4)
  have h3 := mul_le_mul_of_nonneg_left hb_al (by norm_num : (0 : ℝ) ≤ 2)
  have h4 := mul_le_mul_of_nonneg_left hb_fl (by norm_num : (0 : ℝ) ≤ 2)
  have h5 : ∫ ω, (if FewFlipY (ω i₀) then sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0)
      ∂extLabelMeasure V extCells ≤
      4 / (A.card : ℝ) * (∑ q ∈ A, pairE y q Ψ) + 4 / (A.card : ℝ) * sqn Ψ := by
    have : 0 ≤ 4 / (A.card : ℝ) * sqn Ψ := mul_nonneg (by positivity) (sqn_nn Ψ)
    linarith [hb_fy]
  have hsum_eq :
      2 * sqn (hopFromTo Ψ Φ x y) +
        5 * (32 / (A.card : ℝ) ^ 2 *
          ∑ p ∈ insert y A, ∑ q ∈ (insert y A).erase p, pairE p q Ψ) +
        4 * (32 / (A.card : ℝ) ^ 2 *
          ∑ p ∈ insert y A, ∑ q ∈ (insert y A).erase p, pairE p q Ψ) +
        (4 / (A.card : ℝ) * (∑ q ∈ A, pairE y q Ψ) + 4 / (A.card : ℝ) * sqn Ψ) +
        2 * (100 / (A.card : ℝ) * (∑ q ∈ A, pairE y q Ψ + sqn Ψ)) +
        2 * (200 / (A.card : ℝ) * (∑ q ∈ A, pairE y q Ψ + sqn Ψ)) =
      2 * sqn (hopFromTo Ψ Φ x y) +
        604 / (A.card : ℝ) * (∑ q ∈ A, pairE y q Ψ + sqn Ψ) +
        288 / (A.card : ℝ) ^ 2 *
          ∑ p ∈ insert y A, ∑ q ∈ (insert y A).erase p, pairE p q Ψ := by ring
  linarith

end AbstractSurfaceBond

/-! ## Lemma 8.5 on the torus (`2D` and `3D`) -/

section TorusSurfaceBond

private lemma dim_toNat_ge_two (d : Dim) : 2 ≤ d.toNat := by
  cases d <;> decide

private lemma pow_dim_ge_25 (d : Dim) {l : ℕ} (hl : 5 ≤ l) : 25 ≤ l ^ d.toNat := by
  calc
    25 = 5 ^ 2 := by norm_num
    _ ≤ 5 ^ d.toNat := Nat.pow_le_pow_right (by norm_num) (dim_toNat_ge_two d)
    _ ≤ l ^ d.toNat := Nat.pow_le_pow_left hl d.toNat

/-- Sharper nearest-neighbor form of **Lemma 8.5** (`g:lem:edge`) in dimensions `2` and `3`:
for neighbors `x ∈ I` (`cell x ∉ extCells`) and `y ∈ D ⊆ E` (`hyE : cell y ∈ extCells`) with
`x, y ∉ Y`, `5 ≤ l`, and `Dummy (insert x Y) Ψ`,
`∫ ‖f_ω(X̂; y)(Φ) - χ_D ⊗_x f_ω(X̂; x)(Ψ)‖² dω ≤ 2 ‖Φ - U_{yx} Ψ‖² + C (l^{-d} ‖Ψ‖² + ⟨Ψ, Σ_graph(x) Ψ⟩)`. -/
theorem lemma_8_5_surface_graph (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι]
        (l : ℕ) (cell : Sites d L → ι) (extCells : Finset ι)
        (Y : Finset (Sites d L)) (Ψ Φ : Cfg (Sites d L) → ℂ)
        (x y : Sites d L) (hyE : cell y ∈ extCells),
        5 ≤ l →
        IsCellPartition d l cell extCells →
        cell x ∉ extCells →
        (torusGraph d.toNat L).Adj x y →
        x ∉ Y →
        y ∉ Y →
        Dummy (insert x Y) Ψ →
        Integrable (fun ω : ExtLabel (Sites d L) extCells =>
          sqn (fun τ =>
            partAmpl cell extCells (insert y Y) ω Φ τ -
              tensorSpinAt x (dirVec (ω ⟨cell y, hyE⟩).1)
                (partAmpl cell extCells (insert x Y) ω Ψ) τ))
          (extLabelMeasure (Sites d L) extCells) ∧
        ∫ ω : ExtLabel (Sites d L) extCells,
          sqn (fun τ =>
            partAmpl cell extCells (insert y Y) ω Φ τ -
              tensorSpinAt x (dirVec (ω ⟨cell y, hyE⟩).1)
                (partAmpl cell extCells (insert x Y) ω Ψ) τ)
          ∂extLabelMeasure (Sites d L) extCells ≤
          2 * sqn (hopFromTo Ψ Φ x y) +
            C * (sqn Ψ / (l : ℝ) ^ d.toNat + sigmaGraphForm d l Y x Ψ) := by
  refine ⟨1208, by norm_num, ?_⟩
  intro L _ ι _ _ l cell extCells Y Ψ Φ x y hyE hl hpart hxI hadj hxY hyY hΨ
  let i₀ : ↥extCells := ⟨cell y, hyE⟩
  let A := cellSites cell (insert y Y) (cell y)
  have hl_pos : (0 : ℝ) < (l : ℝ) ^ d.toNat := by
    have : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
    positivity
  by_cases hnear : ∃ z ∈ Y, torusMaxDist x z ≤ 4 * l
  · -- Another hole within distance `4l` of `x`: `sqn Ψ ≤ sigmaGraphForm d l Y x Ψ`
    let f : ExtLabel (Sites d L) extCells → ℝ := fun ω =>
      sqn (fun τ =>
        partAmpl cell extCells (insert y Y) ω Φ τ -
          tensorSpinAt x (dirVec (ω i₀).1) (partAmpl cell extCells (insert x Y) ω Ψ) τ)
    have hf_meas : Measurable f := by
      dsimp only [f]
      unfold sqn tensorSpinAt
      refine Finset.measurable_sum _ fun τ _ => ?_
      have hm1 := measurable_partAmpl_apply cell extCells (insert y Y) Φ τ
      have hm2 := ((measurable_dirVec_label (τ x)).comp (measurable_pi_apply i₀)).mul
        (measurable_partAmpl_apply cell extCells (insert x Y) Ψ (Function.update τ x 0))
      exact (hm1.sub hm2).norm.pow_const 2
    obtain ⟨hi_hop, heq_hop⟩ :=
      integral_sqn_partAmpl cell extCells (insert y Y) (hopFromTo Ψ Φ x y)
    obtain ⟨hi_sw, heq_sw⟩ :=
      integral_sqn_partAmpl cell extCells (insert y Y) (fun σ => Ψ (swapCfg x y σ))
    obtain ⟨hi_px, heq_px⟩ :=
      integral_sqn_partAmpl cell extCells (insert x Y) Ψ
    let G0 : ExtLabel (Sites d L) extCells → ℝ := fun ω =>
      2 * sqn (partAmpl cell extCells (insert y Y) ω (hopFromTo Ψ Φ x y)) +
      4 * sqn (partAmpl cell extCells (insert y Y) ω (fun σ => Ψ (swapCfg x y σ))) +
      5 * sqn (partAmpl cell extCells (insert x Y) ω Ψ)
    have hG0_int : Integrable G0 (extLabelMeasure (Sites d L) extCells) :=
      ((hi_hop.const_mul 2).add (hi_sw.const_mul 4)).add (hi_px.const_mul 5)
    have hle_G0 : ∀ ω, f ω ≤ G0 ω := by
      intro ω
      dsimp only [f, G0]
      have hdummy_px : ∀ τ : Cfg (Sites d L), τ x ≠ 0 →
          partAmpl cell extCells (insert x Y) ω Ψ τ = 0 :=
        fun τ hne => dummy_partAmpl hΨ τ
          ⟨x, Finset.mem_union_right _ (Finset.mem_insert_self x Y), hne⟩
      have hsq_tens : sqn (tensorSpinAt x (dirVec (ω i₀).1)
          (partAmpl cell extCells (insert x Y) ω Ψ)) =
          sqn (partAmpl cell extCells (insert x Y) ω Ψ) :=
        sqn_tensorSpinAt x (dirVec (ω i₀).1) (dirVec_norm_sq_sum (ω i₀).1) _ hdummy_px
      have h0_hop : 0 ≤ sqn (partAmpl cell extCells (insert y Y) ω (hopFromTo Ψ Φ x y)) := sqn_nn _
      have h0_sw : 0 ≤ sqn (partAmpl cell extCells (insert y Y) ω
          (fun σ => Ψ (swapCfg x y σ))) := sqn_nn _
      have h0_px : 0 ≤ sqn (partAmpl cell extCells (insert x Y) ω Ψ) := sqn_nn _
      by_cases hval : (ω i₀).2 ⊆ A ∧ 2 * (ω i₀).2.card ≤ A.card
      · have hdecomp : (fun τ =>
            partAmpl cell extCells (insert y Y) ω Φ τ -
              tensorSpinAt x (dirVec (ω i₀).1) (partAmpl cell extCells (insert x Y) ω Ψ) τ) =
          fun τ =>
            partAmpl cell extCells (insert y Y) ω (hopFromTo Ψ Φ x y) τ +
              (partAmpl cell extCells (insert y Y) ω (fun σ => Ψ (swapCfg x y σ)) τ -
                tensorSpinAt x (dirVec (ω i₀).1) (partAmpl cell extCells (insert x Y) ω Ψ) τ) := by
          funext τ
          have hsub := congrFun (partAmpl_sub cell extCells (insert y Y) ω Φ
            (fun σ => Ψ (swapCfg x y σ))) τ
          unfold hopFromTo; rw [hsub]; ring
        have h1 := hdecomp ▸ sqn_add_le
          (partAmpl cell extCells (insert y Y) ω (hopFromTo Ψ Φ x y))
          (fun τ => partAmpl cell extCells (insert y Y) ω (fun σ => Ψ (swapCfg x y σ)) τ -
            tensorSpinAt x (dirVec (ω i₀).1) (partAmpl cell extCells (insert x Y) ω Ψ) τ)
        have h2 := sqn_sub_le
          (partAmpl cell extCells (insert y Y) ω (fun σ => Ψ (swapCfg x y σ)))
          (tensorSpinAt x (dirVec (ω i₀).1) (partAmpl cell extCells (insert x Y) ω Ψ))
        rw [hsq_tens] at h2
        linarith
      · have hp0 : partAmpl cell extCells (insert y Y) ω Φ = 0 :=
          partAmpl_eq_zero_of_not_valid Φ i₀ hval
        have hneg : sqn (fun τ =>
            (0 : Cfg (Sites d L) → ℂ) τ -
              tensorSpinAt x (dirVec (ω i₀).1) (partAmpl cell extCells (insert x Y) ω Ψ) τ) =
          sqn (tensorSpinAt x (dirVec (ω i₀).1) (partAmpl cell extCells (insert x Y) ω Ψ)) := by
          simp [sqn]
        rw [hp0, hneg, hsq_tens]
        linarith
    have hf_int : Integrable f (extLabelMeasure (Sites d L) extCells) :=
      hG0_int.mono' hf_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_of_nonneg (sqn_nn _)]; exact hle_G0 ω)
    refine ⟨hf_int, (integral_mono hf_int hG0_int hle_G0).trans ?_⟩
    have hG0_val : ∫ ω, G0 ω ∂extLabelMeasure (Sites d L) extCells =
        2 * sqn (hopFromTo Ψ Φ x y) + 9 * sqn Ψ := by
      dsimp only [G0]
      rw [integral_add_pt (integrable_add_pt (hi_hop.const_mul 2) (hi_sw.const_mul 4))
          (hi_px.const_mul 5),
        integral_add_pt (hi_hop.const_mul 2) (hi_sw.const_mul 4),
        integral_const_mul, integral_const_mul, integral_const_mul,
        heq_hop, heq_sw, heq_px, sqn_swapCfg]
      ring
    rw [hG0_val]
    have hsig : sqn Ψ ≤ sigmaGraphForm d l Y x Ψ := by
      unfold sigmaGraphForm
      rw [if_pos hnear]
      have h1 : 0 ≤ (∑ y' : Sites d L,
          if (torusGraph d.toNat L).Adj x y' then sitePairs l Y x y' Ψ else 0) /
            (l : ℝ) ^ d.toNat :=
        div_nonneg (Finset.sum_nonneg fun y' _ => by
          split_ifs <;> [exact sitePairs_nonneg l Y x y' Ψ; exact le_rfl]) hl_pos.le
      have h2 : 0 ≤ nearPairs l Y x Ψ / (l : ℝ) ^ (2 * d.toNat) :=
        div_nonneg (nearPairs_nonneg l Y x Ψ) (by positivity)
      linarith
    have hql : 0 ≤ sqn Ψ / (l : ℝ) ^ d.toNat := div_nonneg (sqn_nn Ψ) hl_pos.le
    have hq0 : 0 ≤ sqn Ψ := sqn_nn Ψ
    linarith
  · -- No hole in `Y` within distance `4l` of `x`: `D \ (Y ∪ {y}) = D.erase y` has `≥ 24` sites
    have hD_near : ∀ z ∈ cellOf cell (cell y), torusMaxDist x z ≤ 4 * l := by
      intro z hz
      have hcz : cell z = cell y := (Finset.mem_filter.mp hz).2
      have hxy1 : torusMaxDist x y ≤ 1 := torusMaxDist_le_one_of_adj hadj
      have hyz : torusMaxDist y z ≤ 2 * l := hpart.diam_le y z hyE hcz.symm
      have htr := torusMaxDist_triangle x y z
      omega
    have hA_eq : A = (cellOf cell (cell y)).erase y := by
      ext z
      simp only [A, cellSites, cellOf, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, Finset.mem_insert, not_or]
      constructor
      · rintro ⟨hc, hzy, hzY⟩
        exact ⟨hzy, hc⟩
      · rintro ⟨hzy, hc⟩
        refine ⟨hc, hzy, fun hzY => hnear ⟨z, hzY, hD_near z ?_⟩⟩
        simp [cellOf, hc]
    have hy_memD : y ∈ cellOf cell (cell y) := by simp [cellOf]
    have hD_lo : l ^ d.toNat ≤ (cellOf cell (cell y)).card := hpart.card_lo y hyE
    have h25 : 25 ≤ l ^ d.toNat := pow_dim_ge_25 d hl
    have hA_card : A.card = (cellOf cell (cell y)).card - 1 := by
      rw [hA_eq, Finset.card_erase_of_mem hy_memD]
    have hA16 : 16 ≤ A.card := by omega
    have h2A_ge : l ^ d.toNat ≤ 2 * A.card := by omega
    have h2A_real : (l : ℝ) ^ d.toNat ≤ 2 * (A.card : ℝ) := by exact_mod_cast h2A_ge
    have hA_pos : (0 : ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
    obtain ⟨hf_int, hf_le⟩ := surface_bond_abstract cell extCells Y hxI hyE hyY Ψ Φ hΨ hA16
    refine ⟨hf_int, hf_le.trans ?_⟩
    -- Compare the three spin terms to `sqn Ψ / l^d` and `sigmaGraphForm d l Y x Ψ`
    have hyA : y ∉ A := by rw [hA_eq]; exact Finset.notMem_erase y _
    have hcell_ne : cell x ≠ cell y := fun h => hxI (h ▸ hyE)
    have hxy : x ≠ y := fun h => hcell_ne (congrArg cell h)
    have hy_not_ins : y ∉ insert x Y := by
      rw [Finset.mem_insert, not_or]; exact ⟨hxy.symm, hyY⟩
    have h_insA_sub : insert y A ⊆ cellOf cell (cell y) := by
      rw [hA_eq, Finset.insert_erase hy_memD]
    have h_insA_valid : ∀ q ∈ insert y A, q ∉ insert x Y ∧ Near (4 * l) x q := by
      intro q hq
      have hqD := h_insA_sub hq
      have hqc : cell q = cell y := (Finset.mem_filter.mp hqD).2
      have hqd : torusMaxDist x q ≤ 4 * l := hD_near q hqD
      refine ⟨?_, (near_iff_torusMaxDist_le (4 * l) x q).mpr hqd⟩
      rw [Finset.mem_insert, not_or]
      exact ⟨fun hqx => hcell_ne (hqx ▸ hqc), fun hqY => hnear ⟨q, hqY, hqd⟩⟩
    have hsite_le : ∑ q ∈ A, pairE y q Ψ ≤
        ∑ y' : Sites d L, if (torusGraph d.toNat L).Adj x y' then sitePairs l Y x y' Ψ else 0 := by
      have h1' : ∑ q ∈ A, pairE y q Ψ ≤ sitePairs l Y x y Ψ := by
        unfold sitePairs
        calc
          ∑ q ∈ A, pairE y q Ψ =
              ∑ q ∈ A, (if y ≠ q ∧ y ∉ insert x Y ∧ q ∉ insert x Y ∧ Near (4 * l) x q then
                pairE y q Ψ else 0) := by
            refine Finset.sum_congr rfl fun q hqA => ?_
            have hqv := h_insA_valid q (Finset.mem_insert_of_mem hqA)
            have hyq : y ≠ q := fun e => hyA (e ▸ hqA)
            rw [if_pos ⟨hyq, hy_not_ins, hqv.1, hqv.2⟩]
          _ ≤ ∑ q : Sites d L,
              (if y ≠ q ∧ y ∉ insert x Y ∧ q ∉ insert x Y ∧ Near (4 * l) x q then
                pairE y q Ψ else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun q _ _ => by
              split_ifs <;> [exact spinPairE_nn y q Ψ; exact le_rfl]
      refine h1'.trans ?_
      have hsingle := Finset.single_le_sum
        (f := fun y' : Sites d L =>
          if (torusGraph d.toNat L).Adj x y' then sitePairs l Y x y' Ψ else 0)
        (fun y' _ => by split_ifs <;> [exact sitePairs_nonneg l Y x y' Ψ; exact le_rfl])
        (Finset.mem_univ y)
      simpa [hadj] using hsingle
    have hnear_le : ∑ p ∈ insert y A, ∑ q ∈ (insert y A).erase p, pairE p q Ψ ≤
        nearPairs l Y x Ψ := by
      unfold nearPairs
      calc
        ∑ p ∈ insert y A, ∑ q ∈ (insert y A).erase p, pairE p q Ψ
          ≤ ∑ p ∈ insert y A, (if Near (4 * l) x p then sitePairs l Y x p Ψ else 0) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpv := h_insA_valid p hp
            rw [if_pos hpv.2]
            unfold sitePairs
            calc
              ∑ q ∈ (insert y A).erase p, pairE p q Ψ =
                  ∑ q ∈ (insert y A).erase p,
                    (if p ≠ q ∧ p ∉ insert x Y ∧ q ∉ insert x Y ∧ Near (4 * l) x q then
                      pairE p q Ψ else 0) := by
                refine Finset.sum_congr rfl fun q hq => ?_
                have hqv := h_insA_valid q (Finset.mem_of_mem_erase hq)
                have hpq : p ≠ q := (Finset.ne_of_mem_erase hq).symm
                rw [if_pos ⟨hpq, hpv.1, hqv.1, hqv.2⟩]
              _ ≤ ∑ q : Sites d L,
                  (if p ≠ q ∧ p ∉ insert x Y ∧ q ∉ insert x Y ∧ Near (4 * l) x q then
                    pairE p q Ψ else 0) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ => by
                  split_ifs <;> [exact spinPairE_nn p q Ψ; exact le_rfl]
        _ ≤ ∑ p : Sites d L, (if Near (4 * l) x p then sitePairs l Y x p Ψ else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => by
            split_ifs <;> [exact sitePairs_nonneg l Y x p Ψ; exact le_rfl]
    have hinv1 : 1 / (A.card : ℝ) ≤ 2 / (l : ℝ) ^ d.toNat := by
      rw [div_le_div_iff₀ hA_pos hl_pos]; linarith
    have hinv2 : 1 / (A.card : ℝ) ^ 2 ≤ 4 / (l : ℝ) ^ (2 * d.toNat) := by
      have hpow2 : (l : ℝ) ^ (2 * d.toNat) = ((l : ℝ) ^ d.toNat) ^ 2 := by
        rw [mul_comm, pow_mul]
      rw [hpow2, div_le_div_iff₀ (pow_pos hA_pos 2) (pow_pos hl_pos 2)]
      nlinarith
    have h604 : 604 / (A.card : ℝ) * (∑ q ∈ A, pairE y q Ψ + sqn Ψ) ≤
        1208 * (sqn Ψ / (l : ℝ) ^ d.toNat +
          (∑ y' : Sites d L, if (torusGraph d.toNat L).Adj x y' then
            sitePairs l Y x y' Ψ else 0) / (l : ℝ) ^ d.toNat) := by
      have hsum_nn : 0 ≤ ∑ q ∈ A, pairE y q Ψ + sqn Ψ :=
        add_nonneg (Finset.sum_nonneg fun q _ => spinPairE_nn y q Ψ) (sqn_nn Ψ)
      have h1 : 604 / (A.card : ℝ) ≤ 1208 / (l : ℝ) ^ d.toNat := by
        calc
          604 / (A.card : ℝ) = 604 * (1 / (A.card : ℝ)) := by ring
          _ ≤ 604 * (2 / (l : ℝ) ^ d.toNat) :=
            mul_le_mul_of_nonneg_left hinv1 (by norm_num)
          _ = 1208 / (l : ℝ) ^ d.toNat := by ring
      calc
        604 / (A.card : ℝ) * (∑ q ∈ A, pairE y q Ψ + sqn Ψ)
          ≤ 1208 / (l : ℝ) ^ d.toNat * (∑ q ∈ A, pairE y q Ψ + sqn Ψ) :=
            mul_le_mul_of_nonneg_right h1 hsum_nn
        _ ≤ 1208 / (l : ℝ) ^ d.toNat *
            ((∑ y' : Sites d L, if (torusGraph d.toNat L).Adj x y' then
              sitePairs l Y x y' Ψ else 0) + sqn Ψ) :=
            mul_le_mul_of_nonneg_left (add_le_add hsite_le le_rfl) (by positivity)
        _ = 1208 * (sqn Ψ / (l : ℝ) ^ d.toNat +
            (∑ y' : Sites d L, if (torusGraph d.toNat L).Adj x y' then
              sitePairs l Y x y' Ψ else 0) / (l : ℝ) ^ d.toNat) := by ring
    have h288 : 288 / (A.card : ℝ) ^ 2 *
        (∑ p ∈ insert y A, ∑ q ∈ (insert y A).erase p, pairE p q Ψ) ≤
        1152 * (nearPairs l Y x Ψ / (l : ℝ) ^ (2 * d.toNat)) := by
      have hp_nn : 0 ≤ ∑ p ∈ insert y A, ∑ q ∈ (insert y A).erase p, pairE p q Ψ :=
        Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => spinPairE_nn p q Ψ
      have h1 : 288 / (A.card : ℝ) ^ 2 ≤ 1152 / (l : ℝ) ^ (2 * d.toNat) := by
        calc
          288 / (A.card : ℝ) ^ 2 = 288 * (1 / (A.card : ℝ) ^ 2) := by ring
          _ ≤ 288 * (4 / (l : ℝ) ^ (2 * d.toNat)) :=
            mul_le_mul_of_nonneg_left hinv2 (by norm_num)
          _ = 1152 / (l : ℝ) ^ (2 * d.toNat) := by ring
      calc
        288 / (A.card : ℝ) ^ 2 *
            (∑ p ∈ insert y A, ∑ q ∈ (insert y A).erase p, pairE p q Ψ)
          ≤ 1152 / (l : ℝ) ^ (2 * d.toNat) *
            (∑ p ∈ insert y A, ∑ q ∈ (insert y A).erase p, pairE p q Ψ) :=
            mul_le_mul_of_nonneg_right h1 hp_nn
        _ ≤ 1152 / (l : ℝ) ^ (2 * d.toNat) * nearPairs l Y x Ψ :=
            mul_le_mul_of_nonneg_left hnear_le (by positivity)
        _ = 1152 * (nearPairs l Y x Ψ / (l : ℝ) ^ (2 * d.toNat)) := by ring
    have hnp_nn : 0 ≤ nearPairs l Y x Ψ / (l : ℝ) ^ (2 * d.toNat) :=
      div_nonneg (nearPairs_nonneg l Y x Ψ) (by positivity)
    unfold sigmaGraphForm
    rw [if_neg hnear, add_zero]
    linarith

/-- **Lemma 8.5 (The surface, `g:lem:edge`)** in dimensions `2` and `3`:
for neighbors `x ∈ I` (`cell x ∉ extCells`) and `y ∈ D ⊆ E` (`hyE : cell y ∈ extCells`) with
`x, y ∉ Y`, `5 ≤ l`, and `Dummy (insert x Y) Ψ`,
`∫ ‖f_ω(X̂; y) - χ_D ⊗_x f_ω(X̂; x)‖² dω ≤ 2 ‖f(X̂; y) - U_{yx} f(X̂; x)‖² + C ⟨f(X̂; x), (l^{-d} + Σ(x)) f(X̂; x)⟩`. -/
theorem lemma_8_5_surface (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι]
        (l : ℕ) (cell : Sites d L → ι) (extCells : Finset ι)
        (Y : Finset (Sites d L)) (Ψ Φ : Cfg (Sites d L) → ℂ)
        (x y : Sites d L) (hyE : cell y ∈ extCells),
        5 ≤ l →
        IsCellPartition d l cell extCells →
        cell x ∉ extCells →
        (torusGraph d.toNat L).Adj x y →
        x ∉ Y →
        y ∉ Y →
        Dummy (insert x Y) Ψ →
        Integrable (fun ω : ExtLabel (Sites d L) extCells =>
          sqn (fun τ =>
            partAmpl cell extCells (insert y Y) ω Φ τ -
              tensorSpinAt x (dirVec (ω ⟨cell y, hyE⟩).1)
                (partAmpl cell extCells (insert x Y) ω Ψ) τ))
          (extLabelMeasure (Sites d L) extCells) ∧
        ∫ ω : ExtLabel (Sites d L) extCells,
          sqn (fun τ =>
            partAmpl cell extCells (insert y Y) ω Φ τ -
              tensorSpinAt x (dirVec (ω ⟨cell y, hyE⟩).1)
                (partAmpl cell extCells (insert x Y) ω Ψ) τ)
          ∂extLabelMeasure (Sites d L) extCells ≤
          2 * sqn (hopFromTo Ψ Φ x y) +
            C * (sqn Ψ / (l : ℝ) ^ d.toNat + sigmaForm d l Y x Ψ) := by
  obtain ⟨C, hC, hest⟩ := lemma_8_5_surface_graph d
  refine ⟨C, hC, ?_⟩
  intro L _ ι _ _ l cell extCells Y Ψ Φ x y hyE hl hpart hxI hadj hxY hyY hΨ
  obtain ⟨hint, hle⟩ := hest l cell extCells Y Ψ Φ x y hyE hl hpart hxI hadj hxY hyY hΨ
  refine ⟨hint, hle.trans ?_⟩
  have hsig := sigmaGraphForm_le_sigmaForm d l Y x Ψ
  linarith [mul_le_mul_of_nonneg_left hsig hC.le]

/-- Specialization of **Lemma 8.5** to a hole family `g : Sites d L → Cfg (Sites d L) → ℂ`
(`IsHoleFamily Y g`, e.g. `g = amp (stdSign _).sgn (holeVec ψ) Y`), removing the `x, y ∉ Y`
hypotheses when `x ∈ Y` (since `g x = 0` and `Φ - U_{yx} 0 = Φ`, giving factor `1 ≤ 2`). -/
theorem lemma_8_5_surface_holeFamily (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι]
        (l : ℕ) (cell : Sites d L → ι) (extCells : Finset ι)
        (Y : Finset (Sites d L)) (g : Sites d L → Cfg (Sites d L) → ℂ)
        (x y : Sites d L) (hyE : cell y ∈ extCells),
        5 ≤ l →
        IsCellPartition d l cell extCells →
        cell x ∉ extCells →
        (torusGraph d.toNat L).Adj x y →
        y ∉ Y →
        IsHoleFamily Y g →
        Integrable (fun ω : ExtLabel (Sites d L) extCells =>
          sqn (fun τ =>
            partAmpl cell extCells (insert y Y) ω (g y) τ -
              tensorSpinAt x (dirVec (ω ⟨cell y, hyE⟩).1)
                (partAmpl cell extCells (insert x Y) ω (g x)) τ))
          (extLabelMeasure (Sites d L) extCells) ∧
        ∫ ω : ExtLabel (Sites d L) extCells,
          sqn (fun τ =>
            partAmpl cell extCells (insert y Y) ω (g y) τ -
              tensorSpinAt x (dirVec (ω ⟨cell y, hyE⟩).1)
                (partAmpl cell extCells (insert x Y) ω (g x)) τ)
          ∂extLabelMeasure (Sites d L) extCells ≤
          2 * sqn (hopFromTo (g x) (g y) x y) +
            C * (sqn (g x) / (l : ℝ) ^ d.toNat + sigmaForm d l Y x (g x)) := by
  obtain ⟨C, hC, hest⟩ := lemma_8_5_surface d
  refine ⟨C, hC, ?_⟩
  intro L _ ι _ _ l cell extCells Y g x y hyE hl hpart hxI hadj hyY hg
  by_cases hxY : x ∈ Y
  · have hgx : g x = 0 := hg.1 x hxY
    have hfun : (fun ω : ExtLabel (Sites d L) extCells =>
        sqn (fun τ =>
          partAmpl cell extCells (insert y Y) ω (g y) τ -
            tensorSpinAt x (dirVec (ω ⟨cell y, hyE⟩).1)
              (partAmpl cell extCells (insert x Y) ω (g x)) τ)) =
      fun ω => sqn (partAmpl cell extCells (insert y Y) ω (g y)) := by
      funext ω
      rw [hgx, partAmpl_zero]
      simp [tensorSpinAt, sqn]
    obtain ⟨hi, heq⟩ := integral_sqn_partAmpl cell extCells (insert y Y) (g y)
    rw [hfun]
    refine ⟨hi, ?_⟩
    rw [heq]
    have hhop : hopFromTo (g x) (g y) x y = g y := by
      funext σ; simp [hopFromTo, hgx]
    rw [hhop]
    have hnn1 : 0 ≤ sqn (g y) := sqn_nn (g y)
    have hnn2 : 0 ≤ C * (sqn (g x) / (l : ℝ) ^ d.toNat + sigmaForm d l Y x (g x)) :=
      mul_nonneg hC.le (add_nonneg (div_nonneg (sqn_nn _) (by positivity))
        (sigmaForm_nonneg d l Y x (g x)))
    linarith
  · exact hest l cell extCells Y (g x) (g y) x y hyE hl hpart hxI hadj hxY hyY (hg.2 x)

end TorusSurfaceBond

end WeakExchange.Wall
