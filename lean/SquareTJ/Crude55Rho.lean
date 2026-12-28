-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Crude55Mean
public import HubbardTexture.Angle.Align
import all WeakExchange.SpinWallsSurface
import Mathlib

/-!
# The hop of the hole out of a cell (`SquareTJ.Crude55Rho`)

With the hole at `x` outside of the cells and with `Φ` the state after the hop to `y`, the amplitude
before the hop is the component of `Φ` on the direction of the cell of `y`, up to an error whose mean
over the labels is of the order `|A|⁻²`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Crude55

open HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory WeakExchange WeakExchange.Wall
open scoped BigOperators Matrix ComplexConjugate

section Swap
variable {V : Type} [Fintype V] [DecidableEq V]

lemma swapCfg_twice (x y : V) (σ : Cfg V) : swapCfg x y (swapCfg x y σ) = σ := by
  funext z
  simp [swapCfg]

lemma sum_swapCfg' {M : Type*} [AddCommMonoid M] (x y : V) (F : Cfg V → M) :
    ∑ τ, F (swapCfg x y τ) = ∑ τ, F τ :=
  Fintype.sum_bijective (swapCfg x y)
    (Function.Involutive.bijective (swapCfg_twice x y)) _ _ fun _ => rfl

/-- The component on a product vector does not change if the two places of a spin are exchanged. -/
lemma partNorm_move {T : Finset V} {x y : V} (hx : x ∉ T) (hy : y ∉ T) (ρ Ψ : Cfg V → ℂ)
    (hρ : ∀ σ, ρ (swapCfg x y σ) = ρ σ) (b : Fin 2 → ℂ) :
    partNorm (insert x T) (fun σ => ρ σ * b (σ x)) (fun σ => Ψ (swapCfg x y σ)) =
      partNorm (insert y T) (fun σ => ρ σ * b (σ y)) Ψ := by
  have hT : ∀ z ∈ T, Equiv.swap x y z = z := fun z hz =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hx (h ▸ hz)) (fun h => hy (h ▸ hz))
  have hsx : Equiv.swap x y x = y := Equiv.swap_apply_left x y
  have hmem : ∀ z, Equiv.swap x y z ∈ insert x T ↔ z ∈ insert y T := by
    intro z
    simp only [Finset.mem_insert]
    by_cases hzx : z = x
    · subst hzx
      rw [Equiv.swap_apply_left]
      constructor
      · rintro (h | h)
        · exact Or.inl h.symm
        · exact absurd h hy
      · rintro (h | h)
        · exact Or.inl h.symm
        · exact absurd h hx
    by_cases hzy : z = y
    · subst hzy
      rw [Equiv.swap_apply_right]
      simp
    · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
      simp [hzx, hzy]
  have hz1 : ∀ τ : Cfg V, (∀ z ∈ insert x T, swapCfg x y τ z = 0) ↔ ∀ z ∈ insert y T, τ z = 0 := by
    intro τ
    constructor
    · intro h z hz
      have h1 := h (Equiv.swap x y z) ((hmem z).mpr hz)
      simpa [swapCfg] using h1
    · intro h z hz
      refine h _ ((hmem _).mp ?_)
      rwa [Equiv.swap_apply_self]
  have hz2 : ∀ σ τ : Cfg V, (∀ z, z ∉ insert x T → swapCfg x y σ z = swapCfg x y τ z) ↔
      ∀ z, z ∉ insert y T → σ z = τ z := by
    intro σ τ
    constructor
    · intro h z hz
      have h1 := h (Equiv.swap x y z) (fun h2 => hz ((hmem z).mp h2))
      simpa [swapCfg] using h1
    · intro h z hz
      refine h _ (fun h2 => hz ?_)
      have h3 := (hmem _).mpr h2
      rwa [Equiv.swap_apply_self] at h3
  unfold partNorm
  rw [← sum_swapCfg' x y]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [if_congr (hz1 τ) rfl rfl]
  split_ifs
  · congr 2
    rw [← sum_swapCfg' x y]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [if_congr (hz2 σ τ) rfl rfl]
    dsimp only
    rw [hρ, swapCfg_twice]
    have h1 : swapCfg x y σ x = σ y := by simp [swapCfg]
    rw [h1]
  · rfl

/-- The error of the amplitude before the hop. -/
def rhoSq (x : V) (χ : Fin 2 → ℂ) (Φ f : Cfg V → ℂ) : ℝ :=
  ∑ τ : Cfg V, if τ x = 0 then ‖comp χ (atSite x Φ τ) - f τ‖ ^ 2 else 0

lemma rhoSq_nonneg (x : V) (χ : Fin 2 → ℂ) (Φ f : Cfg V → ℂ) : 0 ≤ rhoSq x χ Φ f :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

lemma comp_sum_sq (χ v : Fin 2 → ℂ) (h : ip χ χ = 1) :
    nsqv v = ‖comp χ v‖ ^ 2 + ‖comp (perp χ) v‖ ^ 2 := by
  rw [comp_sq χ v h, comp_perp_sq χ v h]
  ring

/-- The two components of `Φ - χ ⊗ f`. -/
lemma sqn_sub_tensor (x : V) {χ : Fin 2 → ℂ} (h : ip χ χ = 1) (Φ f : Cfg V → ℂ) :
    sqn (fun τ => Φ τ - tensorSpinAt x χ f τ) = rhoSq x χ Φ f + oppW x χ Φ := by
  have hu : conj (χ 0) * χ 0 + conj (χ 1) * χ 1 = 1 := by
    have h1 : ip χ χ = conj (χ 0) * χ 0 + conj (χ 1) * χ 1 := by
      simp [ip, dotProduct, Fin.sum_univ_two]
    rw [← h1, h]
  rw [sqn_eq x, oppW_eq]
  unfold rhoSq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split_ifs with hτ
  · have hat : atSite x (fun τ => Φ τ - tensorSpinAt x χ f τ) τ =
        fun j => atSite x Φ τ j - χ j * f τ := by
      funext j
      unfold atSite tensorSpinAt
      dsimp only
      rw [Function.update_self, Function.update_idem]
      have h0 : Function.update τ x 0 = τ := by
        rw [← hτ, Function.update_eq_self]
      rw [h0]
    rw [hat, comp_sum_sq χ _ h]
    congr 3
    · unfold comp
      linear_combination -(f τ) * hu
    · simp only [comp, perp, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg,
        Complex.conj_conj]
      ring
  · simp

lemma rhoSq_le (x : V) {χ : Fin 2 → ℂ} (h : ip χ χ = 1) (Φ f : Cfg V → ℂ) :
    rhoSq x χ Φ f ≤ 2 * sqn Φ + 2 * sqn f := by
  rw [sqn_eq x Φ, sqn_eq x f]
  unfold rhoSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ => ?_
  split_ifs with hτ
  · have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (comp χ (atSite x Φ τ)) (f τ)) 2
    have h2 := comp_sq_le χ (atSite x Φ τ) h
    have h3 : ‖f τ‖ ^ 2 ≤ nsqv (atSite x f τ) := by
      have h0 : atSite x f τ 0 = f τ := by
        unfold atSite
        rw [← hτ, Function.update_eq_self]
      unfold nsqv
      rw [h0]
      linarith [sq_nonneg ‖atSite x f τ 1‖]
    nlinarith [sq_nonneg (‖comp χ (atSite x Φ τ)‖ - ‖f τ‖)]
  · simp

lemma pairE_symm (p q : V) (Ψ : Cfg V → ℂ) :
    HubbardDoping.Spin.pairE p q Ψ = HubbardDoping.Spin.pairE q p Ψ := by
  unfold HubbardDoping.Spin.pairE swapCfg
  rw [Equiv.swap_comm]

lemma pairSum_insert_le (A : Finset V) (y : V) (hy : y ∉ A) (Ψ : Cfg V → ℂ) :
    ∑ p ∈ insert y A, ∑ q ∈ (insert y A).erase p, HubbardDoping.Spin.pairE p q Ψ ≤
      (10 * (A.card : ℝ) + 2) * siteSing A y Ψ := by
  rw [Finset.sum_insert hy, Finset.erase_insert hy]
  have h1 : ∀ p ∈ A, ∑ q ∈ (insert y A).erase p, HubbardDoping.Spin.pairE p q Ψ =
      HubbardDoping.Spin.pairE y p Ψ + ∑ q ∈ A.erase p, HubbardDoping.Spin.pairE p q Ψ := by
    intro p hp
    have hyp : y ≠ p := fun h => hy (h ▸ hp)
    rw [Finset.erase_insert_of_ne hyp, Finset.sum_insert (fun h => hy (Finset.mem_of_mem_erase h)),
      pairE_symm p y]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have h2 := pairSum_le A y hy Ψ
  unfold pairSum at h2
  unfold siteSing at h2 ⊢
  linarith

end Swap

section Rho
variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- The error is the difference between the vectors of the cell with and without the site `y`. -/
lemma rhoSq_eq (cell : V → ι) (ext : Finset ι) (Y : Finset V) {x y : V}
    (hxI : cell x ∉ ext) (hyE : cell y ∈ ext) (hyY : y ∉ Y) (ω : ExtLabel V ext)
    (Ψ : Cfg V → ℂ) (hΨ : Dummy (insert x Y) Ψ) :
    let i₀ : ↥ext := ⟨cell y, hyE⟩
    let A := cellSites cell (insert y Y) (cell y)
    rhoSq x (dirVec (ω i₀).1) (partAmpl cell ext (insert y Y) ω (fun σ => Ψ (swapCfg x y σ)))
        (partAmpl cell ext (insert x Y) ω Ψ) =
      partNorm (extSpinSites cell ext (insert x Y))
        (fun σ => (cellVec (insert y A) (ω i₀) σ - alignVec A y (ω i₀) σ) *
          ∏ k ∈ (Finset.univ : Finset ↥ext).erase i₀,
            cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ := by
  intro i₀ A
  have hpyth := surface_hop_pythagorean cell ext Y hxI hyE hyY ω Ψ hΨ
  dsimp only at hpyth
  rw [sqn_sub_tensor x (dirVec_unit _)] at hpyth
  set T := extSpinSites cell ext (insert y Y) with hTdef
  have hxT : x ∉ T := fun h => hxI (mem_extSpinSites_iff.mp h).1
  have hyT : y ∉ T := fun h => (mem_extSpinSites_iff.mp h).2 (Finset.mem_insert_self y Y)
  have hopp : oppW x (dirVec (ω i₀).1)
      (partAmpl cell ext (insert y Y) ω (fun σ => Ψ (swapCfg x y σ))) =
      partNorm (extSpinSites cell ext (insert x Y))
        (fun σ => flippedVec A y (ω i₀) σ *
          ∏ k ∈ (Finset.univ : Finset ↥ext).erase i₀,
            cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ := by
    unfold oppW partAmpl
    rw [partNorm_extend hxT, partNorm_move hxT hyT,
      extSpinSites_surface_insert cell ext Y hxI hyE hyY]
    · congr 1
      funext σ
      rw [extProd_split cell ext (insert y Y) ω i₀]
      have hprod : ∏ k ∈ (Finset.univ : Finset ↥ext).erase i₀,
            cellVec (cellSites cell (insert y Y) k.1) (ω k) σ =
          ∏ k ∈ (Finset.univ : Finset ↥ext).erase i₀,
            cellVec (cellSites cell (insert x Y) k.1) (ω k) σ := by
        refine Finset.prod_congr rfl fun k hk => ?_
        rw [cellSites_surface_other cell Y (fun h => hxI (h ▸ k.2))
          (fun h => (Finset.ne_of_mem_erase hk) (Subtype.ext h.symm))]
      rw [hprod]
      unfold flippedVec
      ring
    · intro σ
      unfold extProdVec
      refine Finset.prod_congr rfl fun k _ => cellVec_congr _ _ _ _ fun z hz => ?_
      have hzT : z ∈ T := by
        rw [hTdef, extSpinSites_eq_biUnion]
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hz⟩
      unfold swapCfg
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (fun h : z = x => hxT (h ▸ hzT))
        (fun h : z = y => hyT (h ▸ hzT))]
  rw [hopp] at hpyth
  exact add_right_cancel hpyth

/-- **The mean of the error of the hop.** -/
theorem rho_mean (cell : V → ι) (ext : Finset ι) (Y : Finset V) {x y : V}
    (hxI : cell x ∉ ext) (hyE : cell y ∈ ext) (hyY : y ∉ Y) (Ψ : Cfg V → ℂ)
    (hΨ : Dummy (insert x Y) Ψ) (hA16 : 16 ≤ (cellSites cell (insert y Y) (cell y)).card) :
    let i₀ : ↥ext := ⟨cell y, hyE⟩
    let A := cellSites cell (insert y Y) (cell y)
    Integrable (fun ω : ExtLabel V ext => rhoSq x (dirVec (ω i₀).1)
      (partAmpl cell ext (insert y Y) ω (fun σ => Ψ (swapCfg x y σ)))
      (partAmpl cell ext (insert x Y) ω Ψ)) (extLabelMeasure V ext) ∧
    ∫ ω : ExtLabel V ext, rhoSq x (dirVec (ω i₀).1)
      (partAmpl cell ext (insert y Y) ω (fun σ => Ψ (swapCfg x y σ)))
      (partAmpl cell ext (insert x Y) ω Ψ) ∂extLabelMeasure V ext ≤
      100 / (A.card : ℝ) ^ 2 * sqn Ψ + 2000 / (A.card : ℝ) * siteSing A y Ψ := by
  intro i₀ A
  set Ψ' : Cfg V → ℂ := fun σ => Ψ (swapCfg x y σ)
  have hcell_ne : cell x ≠ cell y := fun h => hxI (h ▸ hyE)
  have hyA : y ∉ A := fun h => (Finset.mem_filter.mp h).2.2 (Finset.mem_insert_self y Y)
  have hxA : x ∉ A := fun h => hcell_ne (Finset.mem_filter.mp h).2.1
  have hcell_x : cellSites cell (insert x Y) (cell y) = insert y A :=
    cellSites_surface_ext cell Y hcell_ne hyY
  have hcard_ins : (insert y A).card = A.card + 1 := Finset.card_insert_of_notMem hyA
  have hA16' : 16 ≤ A.card := hA16
  have hA_pos : (0 : ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
  have hA_le_ins : (A.card : ℝ) ≤ (insert y A).card := by
    rw [hcard_ins]; exact_mod_cast Nat.le_succ A.card
  let R : ExtLabel V ext → ℝ := fun ω => rhoSq x (dirVec (ω i₀).1)
    (partAmpl cell ext (insert y Y) ω Ψ') (partAmpl cell ext (insert x Y) ω Ψ)
  have hR_meas : Measurable R := by
    dsimp only [R]
    unfold rhoSq comp atSite
    refine Finset.measurable_sum _ fun τ _ => ?_
    by_cases hτ : τ x = 0
    · simp only [ite_eq_left hτ]
      have hd : ∀ j : Fin 2, Measurable fun ω : ExtLabel V ext => dirVec (ω i₀).1 j := fun j =>
        (measurable_dirVec_label j).comp (measurable_pi_apply i₀)
      have hc : ∀ j : Fin 2, Measurable fun ω : ExtLabel V ext => conj (dirVec (ω i₀).1 j) :=
        fun j => Complex.continuous_conj.measurable.comp (hd j)
      exact ((((hc 0).mul (measurable_partAmpl_apply cell ext (insert y Y) Ψ' _)).add
        ((hc 1).mul (measurable_partAmpl_apply cell ext (insert y Y) Ψ' _))).sub
          (measurable_partAmpl_apply cell ext (insert x Y) Ψ τ)).norm.pow_const 2
    · simp only [ite_eq_right hτ]
      exact measurable_const
  let ManyX : Label V → Prop := fun p => (insert y A).card < 16 * p.2.card
  let ManyA : Label V → Prop := fun p => A.card < 16 * p.2.card
  let FewY : Label V → Prop := fun p => y ∈ p.2 ∧ 4 * p.2.card ≤ (insert y A).card
  let Good : Label V → Prop := fun p => p.2 ⊆ A ∧ 8 * p.2.card ≤ A.card
  have hm_ManyX : MeasurableSet {p : Label V | ManyX p} :=
    measurable_flips_label fun B => (insert y A).card < 16 * B.card
  have hm_ManyA : MeasurableSet {p : Label V | ManyA p} :=
    measurable_flips_label fun B => A.card < 16 * B.card
  have hm_FewY : MeasurableSet {p : Label V | FewY p} :=
    measurable_flips_label fun B => y ∈ B ∧ 4 * B.card ≤ (insert y A).card
  have hm_Good : MeasurableSet {p : Label V | Good p} :=
    measurable_flips_label fun B => B ⊆ A ∧ 8 * B.card ≤ A.card
  set T := siteSing A y Ψ with hTdef
  have hT : 0 ≤ T := siteSing_nonneg A y Ψ
  have hN : 0 ≤ sqn Ψ := sqn_nn Ψ
  have hPP := pairSum_insert_le A y hyA Ψ
  -- many flipped sites before the hop
  obtain ⟨hi_mx, heq_mx⟩ := integral_partAmpl_one_cell cell ext (insert x Y) Ψ i₀ ManyX hm_ManyX
  have hb_mx : ∫ ω, (if ManyX (ω i₀) then sqn (partAmpl cell ext (insert x Y) ω Ψ) else 0)
      ∂extLabelMeasure V ext ≤ 32 / (A.card : ℝ) ^ 2 * ((10 * (A.card : ℝ) + 2) * T) := by
    rw [heq_mx]
    change ∫ p : Label V, (if ManyX p then
        partNorm (cellSites cell (insert x Y) (cell y))
          (cellVec (cellSites cell (insert x Y) (cell y)) p) Ψ else 0) ∂labelMeasure V ≤ _
    rw [hcell_x]
    refine (many_flips (insert y A) Ψ).trans ?_
    refine mul_le_mul ?_ hPP (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
      spinPairE_nn p q Ψ) (by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hA_pos 2)
      (pow_le_pow_left₀ hA_pos.le hA_le_ins 2)
  -- many flipped sites after the hop
  obtain ⟨hi_my, heq_my⟩ := integral_partAmpl_one_cell cell ext (insert y Y) Ψ' i₀ ManyA hm_ManyA
  have hb_my : ∫ ω, (if ManyA (ω i₀) then sqn (partAmpl cell ext (insert y Y) ω Ψ') else 0)
      ∂extLabelMeasure V ext ≤ 32 / (A.card : ℝ) ^ 2 * ((10 * (A.card : ℝ) + 2) * T) := by
    rw [heq_my]
    refine (many_flips A Ψ').trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have heq_A : ∑ p ∈ A, ∑ q ∈ A.erase p, HubbardDoping.Spin.pairE p q Ψ' =
        ∑ p ∈ A, ∑ q ∈ A.erase p, HubbardDoping.Spin.pairE p q Ψ := by
      refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
      have hqA : q ∈ A := Finset.mem_of_mem_erase hq
      exact pairE_swapCfg_of_ne
        (by rintro rfl; exact hxA hp) (by rintro rfl; exact hxA hqA)
        (by rintro rfl; exact hyA hp) (by rintro rfl; exact hyA hqA) Ψ
    rw [heq_A]
    have h1 := pairSum_le A y hyA Ψ
    unfold pairSum at h1
    linarith
  -- a flipped spin at `y`
  obtain ⟨hi_fy, heq_fy⟩ := integral_partAmpl_one_cell cell ext (insert x Y) Ψ i₀ FewY hm_FewY
  have hb_fy : ∫ ω, (if FewY (ω i₀) then sqn (partAmpl cell ext (insert x Y) ω Ψ) else 0)
      ∂extLabelMeasure V ext ≤ 4 / (A.card : ℝ) * T := by
    rw [heq_fy]
    change ∫ p : Label V, (if FewY p then
        partNorm (cellSites cell (insert x Y) (cell y))
          (cellVec (cellSites cell (insert x Y) (cell y)) p) Ψ else 0) ∂labelMeasure V ≤ _
    rw [hcell_x]
    refine (lemma_3_2_flip (insert y A) y (Finset.mem_insert_self y A) Ψ).trans ?_
    rw [Finset.erase_insert hyA]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) hA_pos hA_le_ins) hT
  -- the aligned labels
  let S := (Finset.univ : Finset ↥ext).erase i₀
  have hT_eq : insert y A ∪ S.biUnion (fun k => cellSites cell (insert x Y) k.1) =
      extSpinSites cell ext (insert x Y) := by
    rw [extSites_split cell ext (insert x Y) i₀]
    change _ = cellSites cell (insert x Y) (cell y) ∪ _
    rw [hcell_x]
  have hdisj_S : ∀ k : ↥ext, k ≠ i₀ →
      Disjoint (cellSites cell (insert x Y) k.1) (insert y A) := by
    intro k hk
    rw [← hcell_x]
    exact cellSites_disjoint_of_ne cell (insert x Y) (fun h => hk (Subtype.ext h))
  have herr_meas : ∀ σ, Measurable fun p : Label V =>
      cellVec (insert y A) p σ - alignVec A y p σ :=
    fun σ => (measurable_cellVec_label (insert y A) σ).sub (measurable_alignVec A y σ)
  have herr_bd : ∃ M : ℝ, ∀ p σ, ‖cellVec (insert y A) p σ - alignVec A y p σ‖ ≤ M := by
    obtain ⟨M₁, _, hM₁⟩ := cellVec_bounded (insert y A)
    obtain ⟨M₂, hM₂0, hM₂⟩ := cellVec_bounded A
    refine ⟨M₁ + M₂, fun p σ => (norm_sub_le _ _).trans (add_le_add (hM₁ p σ) ?_)⟩
    unfold alignVec
    rw [norm_mul]
    have h01 : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
    have hd : ‖dirVec p.1 (σ y)‖ ≤ 1 := by
      have hs := dirVec_norm_sq_sum p.1
      rw [Fin.sum_univ_two] at hs
      rcases h01 (σ y) with h0 | h1
      · rw [h0]; nlinarith [norm_nonneg (dirVec p.1 0), sq_nonneg ‖dirVec p.1 1‖]
      · rw [h1]; nlinarith [norm_nonneg (dirVec p.1 1), sq_nonneg ‖dirVec p.1 0‖]
    exact (mul_le_of_le_one_right (norm_nonneg _) hd).trans (hM₂ p σ)
  obtain ⟨hi_al, heq_al⟩ := integral_ext_one_cell cell ext (insert x Y) (insert y A) i₀
    hdisj_S Ψ (fun p σ => cellVec (insert y A) p σ - alignVec A y p σ)
    herr_meas herr_bd Good hm_Good
  rw [hT_eq] at hi_al heq_al
  have hb_al : ∫ ω, (if Good (ω i₀) then
        partNorm (extSpinSites cell ext (insert x Y))
          (fun σ => (cellVec (insert y A) (ω i₀) σ - alignVec A y (ω i₀) σ) *
            ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ else 0)
      ∂extLabelMeasure V ext ≤ 100 / (A.card : ℝ) ^ 2 * (T + sqn Ψ) := by
    rw [heq_al]
    obtain ⟨hal_int, hal_le⟩ := align_error A y hyA (by omega) Ψ
    have hm_g : Measurable fun p : Label V =>
        if Good p then partNorm (insert y A)
          (fun σ => cellVec (insert y A) p σ - alignVec A y p σ) Ψ else 0 :=
      Measurable.ite hm_Good
        (measurable_partNorm_fun (insert y A) _ herr_meas Ψ) measurable_const
    have hpt : ∀ p : Label V,
        (if Good p then partNorm (insert y A)
          (fun σ => cellVec (insert y A) p σ - alignVec A y p σ) Ψ else 0) ≤
        (if p.2 ⊆ A ∧ 4 * p.2.card ≤ A.card then partNorm (insert y A)
          (fun σ => cellVec (insert y A) p σ - alignVec A y p σ) Ψ else 0) := by
      intro p
      by_cases hg : Good p
      · rw [ite_eq_left hg, ite_eq_left ⟨hg.1, by have := hg.2; omega⟩]
      · rw [ite_eq_right hg]
        split_ifs <;> [exact partNorm_nn _ _ _; exact le_rfl]
    have hg_int : Integrable (fun p : Label V =>
        if Good p then partNorm (insert y A)
          (fun σ => cellVec (insert y A) p σ - alignVec A y p σ) Ψ else 0) (labelMeasure V) :=
      hal_int.mono' hm_g.aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (by split_ifs <;> [exact partNorm_nn _ _ _; exact le_rfl])]
        exact hpt p)
    exact (integral_mono hg_int hal_int hpt).trans hal_le
  -- the pointwise bound
  let H : ExtLabel V ext → ℝ := fun ω =>
    (if Good (ω i₀) then
        partNorm (extSpinSites cell ext (insert x Y))
          (fun σ => (cellVec (insert y A) (ω i₀) σ - alignVec A y (ω i₀) σ) *
            ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ else 0) +
      2 * (if ManyX (ω i₀) then sqn (partAmpl cell ext (insert x Y) ω Ψ) else 0) +
      2 * (if ManyA (ω i₀) then sqn (partAmpl cell ext (insert y Y) ω Ψ') else 0) +
      2 * (if FewY (ω i₀) then sqn (partAmpl cell ext (insert x Y) ω Ψ) else 0)
  have hH_int : Integrable H (extLabelMeasure V ext) :=
    ((hi_al.add (hi_mx.const_mul 2)).add (hi_my.const_mul 2)).add (hi_fy.const_mul 2)
  have hle : ∀ ω, R ω ≤ H ω := by
    intro ω
    dsimp only [H]
    have h0_al : 0 ≤ if Good (ω i₀) then
        partNorm (extSpinSites cell ext (insert x Y))
          (fun σ => (cellVec (insert y A) (ω i₀) σ - alignVec A y (ω i₀) σ) *
            ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ else 0 := by
      split_ifs <;> [exact partNorm_nn _ _ _; exact le_rfl]
    have h0_mx : 0 ≤ if ManyX (ω i₀) then sqn (partAmpl cell ext (insert x Y) ω Ψ) else 0 := by
      split_ifs <;> [exact sqn_nn _; exact le_rfl]
    have h0_my : 0 ≤ if ManyA (ω i₀) then sqn (partAmpl cell ext (insert y Y) ω Ψ') else 0 := by
      split_ifs <;> [exact sqn_nn _; exact le_rfl]
    have h0_fy : 0 ≤ if FewY (ω i₀) then sqn (partAmpl cell ext (insert x Y) ω Ψ) else 0 := by
      split_ifs <;> [exact sqn_nn _; exact le_rfl]
    have hcrude : R ω ≤ 2 * sqn (partAmpl cell ext (insert y Y) ω Ψ') +
        2 * sqn (partAmpl cell ext (insert x Y) ω Ψ) := rhoSq_le x (dirVec_unit _) _ _
    by_cases hgood : Good (ω i₀)
    · have h1 : R ω = _ := rhoSq_eq cell ext Y hxI hyE hyY ω Ψ hΨ
      rw [ite_eq_left hgood] at h0_al ⊢
      have h2 : R ω = partNorm (extSpinSites cell ext (insert x Y))
          (fun σ => (cellVec (insert y A) (ω i₀) σ - alignVec A y (ω i₀) σ) *
            ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ := h1
      linarith
    · have hzeroY : ¬ (ω i₀).2 ⊆ A → sqn (partAmpl cell ext (insert y Y) ω Ψ') = 0 := by
        intro hns
        rw [partAmpl_eq_zero_of_not_valid Ψ' i₀ fun h => hns h.1]
        simp [sqn]
      by_cases hmany : A.card < 8 * (ω i₀).2.card
      · have hmx : ManyX (ω i₀) := by
          dsimp only [ManyX]
          rw [hcard_ins]
          omega
        have hma : ManyA (ω i₀) := by
          dsimp only [ManyA]
          omega
        rw [ite_eq_left hmx] at h0_mx ⊢
        rw [ite_eq_left hma] at h0_my ⊢
        linarith
      · have hns : ¬ (ω i₀).2 ⊆ A := fun h => hgood ⟨h, not_lt.mp hmany⟩
        rw [hzeroY hns] at hcrude
        by_cases hyB : y ∈ (ω i₀).2
        · have hfy : FewY (ω i₀) := ⟨hyB, by rw [hcard_ins]; omega⟩
          rw [ite_eq_left hfy] at h0_fy ⊢
          linarith
        · have hzx : sqn (partAmpl cell ext (insert x Y) ω Ψ) = 0 := by
            rw [partAmpl_eq_zero_of_not_valid Ψ i₀ fun h => hns ?_]
            · simp [sqn]
            · intro z hz
              have h1 : z ∈ cellSites cell (insert x Y) (cell y) := h.1 hz
              rw [hcell_x] at h1
              rcases Finset.mem_insert.mp h1 with h2 | h2
              · exact absurd (h2 ▸ hz) hyB
              · exact h2
          rw [hzx] at hcrude
          linarith
  have hR_int : Integrable R (extLabelMeasure V ext) :=
    hH_int.mono' hR_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (rhoSq_nonneg _ _ _ _)]
      exact hle ω)
  refine ⟨hR_int, (integral_mono hR_int hH_int hle).trans ?_⟩
  have hH_eq : ∫ ω, H ω ∂extLabelMeasure V ext = _ :=
    (integral_add ((hi_al.add (hi_mx.const_mul 2)).add (hi_my.const_mul 2))
      (hi_fy.const_mul 2)).trans (congrArg₂ (· + ·)
        ((integral_add (hi_al.add (hi_mx.const_mul 2)) (hi_my.const_mul 2)).trans
          (congrArg₂ (· + ·) ((integral_add hi_al (hi_mx.const_mul 2)).trans
            (congrArg₂ (· + ·) rfl (integral_const_mul _ _))) (integral_const_mul _ _)))
        (integral_const_mul _ _))
  rw [hH_eq]
  have h1 : 32 / (A.card : ℝ) ^ 2 * ((10 * (A.card : ℝ) + 2) * T) ≤ 384 / (A.card : ℝ) * T := by
    have h2 : 10 * (A.card : ℝ) + 2 ≤ 12 * (A.card : ℝ) := by
      have : (1 : ℝ) ≤ A.card := by exact_mod_cast (show 1 ≤ A.card by omega)
      linarith
    calc 32 / (A.card : ℝ) ^ 2 * ((10 * (A.card : ℝ) + 2) * T)
        ≤ 32 / (A.card : ℝ) ^ 2 * ((12 * (A.card : ℝ)) * T) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hT) (by positivity)
      _ = 384 / (A.card : ℝ) * T := by field_simp; ring
  have h3 : 100 / (A.card : ℝ) ^ 2 * (T + sqn Ψ) ≤
      100 / (A.card : ℝ) * T + 100 / (A.card : ℝ) ^ 2 * sqn Ψ := by
    have h4 : 100 / (A.card : ℝ) ^ 2 ≤ 100 / (A.card : ℝ) := by
      have : (1 : ℝ) ≤ A.card := by exact_mod_cast (show 1 ≤ A.card by omega)
      exact div_le_div_of_nonneg_left (by norm_num) hA_pos (by nlinarith)
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right h4 hT) le_rfl
  have h5 : 0 ≤ T / (A.card : ℝ) := by positivity
  have h6 : 2000 / (A.card : ℝ) * T = 100 / (A.card : ℝ) * T + 2 * (384 / (A.card : ℝ) * T) +
      2 * (384 / (A.card : ℝ) * T) + 2 * (4 / (A.card : ℝ) * T) + 356 * (T / (A.card : ℝ)) := by
    ring
  linarith

end Rho

end SquareTJ.Crude55
