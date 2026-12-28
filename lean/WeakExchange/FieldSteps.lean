-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.TraceTails
import Mathlib

/-! # Pointwise control of the magnetization by the oscillation part of the defect -/

@[expose] public section
noncomputable section
namespace WeakExchange.Tails
open HubbardCoexistence HubbardFerro

variable {d : Dim} {R : ℝ} {x y : Lattice d} {Ω : Finset (Lattice d)}
    {χ : Lattice d → Fin 2 → ℂ}

def fieldDiff (Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ)
    (x y : Lattice d) : ℝ :=
  ∑ a, (magField Ω χ x a - magField Ω χ y a) ^ 2

lemma fieldDiff_nonneg (Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ)
    (x y : Lattice d) : 0 ≤ fieldDiff Ω χ x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma field_triangle (Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ)
    (x y z : Lattice d) :
    fieldDiff Ω χ x y ≤ 2 * (fieldDiff Ω χ z x + fieldDiff Ω χ z y) := by
  unfold fieldDiff
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  nlinarith [sq_nonneg (magField Ω χ x a + magField Ω χ y a - 2 * magField Ω χ z a)]

lemma card_shifts_lower (d : Dim) {r : ℝ} (hr : 1 ≤ r) :
    r ^ d.toNat ≤ ((shifts d r).card : ℝ) := by
  unfold shifts
  rw [Fintype.card_piFinset_const, Int.card_Icc]
  have h : ((⌊r⌋₊ : ℤ) + 1 - -(⌊r⌋₊ : ℤ)).toNat = 2 * ⌊r⌋₊ + 1 := by omega
  rw [h]
  push_cast
  refine pow_le_pow_left₀ (by linarith) ?_ _
  linarith [Nat.lt_floor_add_one r,Nat.cast_nonneg (α := ℝ) ⌊r⌋₊]

lemma mem_shifts_iff {z : Lattice d} (hr : 0 ≤ R) :
    z ∈ shifts d R ↔ ∀ i, ((z i).natAbs:ℝ) ≤ R := by
  rw [shifts,Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  rw [Finset.mem_Icc,← Nat.le_floor_iff hr]
  omega

lemma sum_field_near (hR : 0 < R) (Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ)
    (x : Lattice d) {S : Finset (Lattice d)} (hs : ∀ z ∈ S, z-x ∈ shifts d R) :
    ∑ z ∈ S, fieldDiff Ω χ z x ≤ R ^ d.toNat * localOscillation d R Ω χ x := by
  have hi : Set.InjOn (fun z => z - x) (S : Set (Lattice d)) :=
    fun _ _ _ _ h => sub_left_inj.mp h
  have hsub : S.image (fun z => z - x) ⊆ shifts d R := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    exact hs u hu
  unfold localOscillation
  rw [mul_div_cancel₀ _ (by positivity : R ^ d.toNat ≠ 0)]
  change _ ≤ ∑ z ∈ shifts d R, fieldDiff Ω χ (x+z) x
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => fieldDiff_nonneg _ _ _ _))
  rw [Finset.sum_image hi]
  simp

lemma field_step (hR : 2 ≤ R)
    (hd : ∀ i, ((x i-y i).natAbs:ℝ) ≤ R/2)
    (Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ) :
    fieldDiff Ω χ x y ≤ (2:ℝ)^(d.toNat+1) *
      (localOscillation d R Ω χ x + localOscillation d R Ω χ y) := by
  have hr : 0 < R := by linarith
  let S := (shifts d (R/2)).image (fun z => x+z)
  have hc : (R/2)^d.toNat ≤ (S.card:ℝ) := by
    unfold S
    rw [Finset.card_image_of_injective _ (add_right_injective x)]
    exact card_shifts_lower d (by linarith)
  have hnear (u : Lattice d) (hu : ∀ i, ((x i-u i).natAbs:ℝ) ≤ R/2) :
      ∑ z ∈ S, fieldDiff Ω χ z u ≤ R ^ d.toNat * localOscillation d R Ω χ u := by
    refine sum_field_near hr Ω χ u ?_
    intro z hz
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
    refine (mem_shifts_iff hr.le).mpr fun i => ?_
    have ht' := (mem_shifts_iff (by positivity : 0 ≤ R / 2)).mp ht i
    simp only [Pi.add_apply,Pi.sub_apply]
    have h : (x i + t i - u i).natAbs ≤ (x i - u i).natAbs + (t i).natAbs := by omega
    exact (Nat.cast_le.mpr h).trans (by push_cast; linarith [hu i])
  have hs := Finset.sum_le_sum (s := S) fun z _ => field_triangle Ω χ x y z
  rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,Finset.sum_add_distrib] at hs
  have h := (mul_le_mul_of_nonneg_right hc (fieldDiff_nonneg Ω χ x y)).trans
    (hs.trans (mul_le_mul_of_nonneg_left (add_le_add
      (hnear x (by intro i; simp; positivity)) (hnear y hd)) zero_le_two))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (R/2)^d.toNat)
  refine h.trans_eq ?_
  rw [div_pow,pow_succ]
  field_simp

variable {μ w : ℝ} {n s : ℕ} {K : Finset (Lattice d)}
    {Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ}

lemma sum_osc_le_defect (hR : 0 < R) (hΓ : IsAdmissibleGamma Ω χ Γ)
    (K : Finset (Lattice d)) :
    (∑ z ∈ K, localOscillation d R Ω χ z) / R ^ d.toNat ≤
      weightedDefect R μ n s K Ω χ Γ := by
  have hnn := localDefect_nonneg d hR.le μ n s Ω χ hΓ
  have hs := summable_latWeight_mul hR K hnn
    (tsum_localDefect_div_eq_integratedDefect d hR μ n s Ω χ Γ).1
  refine div_le_div_of_nonneg_right (le_trans ?_
    (hs.sum_le_tsum K (fun x _ => mul_nonneg (latWeight_nonneg hR _ _) (hnn x)))) (by positivity)
  refine Finset.sum_le_sum fun z hz => ?_
  rw [latWeight_eq_one_of_mem R hz,one_mul]
  exact localOscillation_le_localDefect d hR.le μ n s Ω χ hΓ z

def closeTo (t : ℝ) (x y : Lattice d) : Prop := ∀ i, ((x i-y i).natAbs:ℝ) ≤ t

lemma closeTo.trans {a b : ℝ} {z : Lattice d} (h : closeTo a x y) (h' : closeTo b y z) :
    closeTo (a+b) x z := by
  intro i
  have ht : (x i-z i).natAbs ≤ (x i-y i).natAbs + (y i-z i).natAbs := by omega
  exact (Nat.cast_le.mpr ht).trans (by push_cast; exact add_le_add (h i) (h' i))

lemma closeTo.symm {a : ℝ} (h : closeTo a x y) : closeTo a y x := by
  intro i
  rw [show (y i-x i).natAbs = (x i-y i).natAbs by omega]
  exact h i

lemma closeTo.mono {a b : ℝ} (h : closeTo a x y) (hab : a ≤ b) : closeTo b x y :=
  fun i => (h i).trans hab

lemma closeTo.dist_le {a : ℝ} (h : closeTo a x y) (hy : y ∈ K) :
    (latSetDist x K:ℝ) ≤ a := by
  have hK : K.Nonempty := ⟨y,hy⟩
  unfold latSetDist
  rw [dite_eq_left hK]
  refine (Nat.cast_le.mpr (Finset.inf'_le _ hy)).trans ?_
  obtain ⟨j,_,he⟩ := Finset.exists_mem_eq_sup Finset.univ (fin_d_nonempty d)
    (fun i => (x i - y i).natAbs)
  rw [he]
  exact h j

theorem nearby_low_osc (hR : 16 ≤ R) (hw : 0 ≤ w) (hΓ : IsAdmissibleGamma Ω χ Γ)
    {k : Lattice d} (hk : k ∈ K) (hx : closeTo (w*R) x k) :
    ∃ z, closeTo (R/16) z x ∧ localOscillation d R Ω χ z ≤
      (16:ℝ)^d.toNat * (1+(w+1))^(4*d.toNat) * weightedDefect R μ n s K Ω χ Γ := by
  have hr : 0 < R := by linarith
  let A := (shifts d (R/16)).image (fun u => x+u)
  have hA : A.Nonempty := ⟨x,Finset.mem_image.mpr ⟨0,
    (mem_shifts_iff (by positivity : 0 ≤ R/16)).mpr (by intro i; simp; positivity),add_zero _⟩⟩
  have ha (z) (hz : z ∈ A) : closeTo (R/16) z x := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    intro i
    simpa using (mem_shifts_iff (by positivity : 0 ≤ R/16)).mp hu i
  have hbound := weightedDefect_compare (n := n) (s := s) (μ := μ) hr
    (show 0 ≤ w+1 by linarith) hA ⟨k,hk⟩ (fun z hz =>
      (((ha z hz).trans hx).mono (by linarith : R/16+w*R ≤ (w+1)*R)).dist_le hk) hΓ
  obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image A (localOscillation d R Ω χ) hA
  refine ⟨z,ha z hz,?_⟩
  have hc : (R/16)^d.toNat ≤ (A.card:ℝ) := by
    unfold A
    rw [Finset.card_image_of_injective _ (add_right_injective x)]
    exact card_shifts_lower d (by linarith)
  have hm := Finset.sum_le_sum hmin
  rw [Finset.sum_const,nsmul_eq_mul] at hm
  have hh := (mul_le_mul_of_nonneg_right hc (localOscillation_nonneg d hr.le Ω χ z)).trans hm
  have ht := (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ R^d.toNat)).trans
    ((sum_osc_le_defect hr hΓ A).trans hbound)
  rw [div_pow] at ht
  field_simp at ht
  linarith only [ht]

lemma weightedDefect_nonneg (hR : 0 < R) (hΓ : IsAdmissibleGamma Ω χ Γ) :
    0 ≤ weightedDefect R μ n s K Ω χ Γ :=
  div_nonneg (tsum_nonneg fun z => mul_nonneg (latWeight_nonneg hR K z)
    (localDefect_nonneg d hR.le μ n s Ω χ hΓ z)) (by positivity)

lemma midpoint_close {t : ℝ} (h : closeTo t x y) :
    ∃ z : Lattice d, closeTo ((t+1)/2) z x ∧ closeTo ((t+1)/2) z y := by
  refine ⟨fun i => (x i+y i)/2,?_,?_⟩
  · intro i
    have ha : 2 * ((x i+y i)/2-x i).natAbs ≤ (x i-y i).natAbs + 1 := by omega
    have hb := Nat.cast_le (α := ℝ) |>.mpr ha
    push_cast at hb
    dsimp only
    linarith [h i]
  · intro i
    have ha : 2 * ((x i+y i)/2-y i).natAbs ≤ (x i-y i).natAbs + 1 := by omega
    have hb := Nat.cast_le (α := ℝ) |>.mpr ha
    push_cast at hb
    dsimp only
    linarith [h i]

/-- Bridge two sites through a low-oscillation point near their midpoint.
The induction enlarges the accessible distance without invoking compactness. -/
theorem field_chain (d : Dim) (m : ℕ) :
    ∀ w : ℝ, 0 ≤ w → ∃ C : ℝ, 0 < C ∧
      ∀ {K Ω : Finset (Lattice d)} {χ : Lattice d → Fin 2 → ℂ}
        {Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ} {R μ : ℝ} {n s : ℕ}
        {x y k : Lattice d}, 16 ≤ R → IsAdmissibleGamma Ω χ Γ → k ∈ K →
        closeTo (w*R) x k → closeTo (w*R) y k →
        closeTo (((m:ℝ)+2)*R/4) x y →
        fieldDiff Ω χ x y ≤ C * (localOscillation d R Ω χ x + localOscillation d R Ω χ y +
          weightedDefect R μ n s K Ω χ Γ) := by
  induction m with
  | zero =>
    intro w _
    refine ⟨(2:ℝ)^(d.toNat+1),by positivity,?_⟩
    intro K Ω χ Γ R μ n s x y k hR hg _ _ _ hd
    have hr : 0 < R := by linarith
    refine (field_step (by linarith : 2 ≤ R) (hd.mono (by norm_num; linarith)) Ω χ).trans ?_
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (weightedDefect_nonneg hr hg)) (by positivity)
  | succ m ih =>
    intro w hw
    let W := w + (m:ℝ) + 3
    have hm := Nat.cast_nonneg (α := ℝ) m
    have hw' : 0 ≤ W := by unfold W; positivity
    obtain ⟨C,hC,h⟩ := ih (W+1) (by linarith)
    let T := (16:ℝ)^d.toNat * (1+(W+1))^(4*d.toNat)
    have hT : 0 ≤ T := by unfold T; positivity
    refine ⟨4*C*(1+T),by positivity,?_⟩
    intro K Ω χ Γ R μ n s x y k hR hg hk hx hy hd
    have hr : 0 < R := by linarith
    obtain ⟨u,hux,huy⟩ := midpoint_close hd
    have hstep : R/16 + ((((m+1:ℕ):ℝ)+2)*R/4+1)/2 ≤ ((m:ℝ)+2)*R/4 := by
      push_cast
      nlinarith [mul_nonneg hm hr.le]
    have hu : closeTo (W*R) u k := by
      apply (hux.trans hx).mono
      unfold W
      push_cast
      nlinarith [mul_nonneg hm hr.le]
    obtain ⟨z,hz,hzo⟩ := nearby_low_osc (μ := μ) (n := n) (s := s) hR hw' hg hk hu
    have hzk : closeTo ((W+1)*R) z k := (hz.trans hu).mono (by linarith)
    have hwle : w * R ≤ (W+1)*R :=
      mul_le_mul_of_nonneg_right (by unfold W; linarith) hr.le
    have h₁ := h (μ := μ) (n := n) (s := s) hR hg hk hzk (hx.mono hwle)
      ((hz.trans hux).mono hstep)
    have h₂ := h (μ := μ) (n := n) (s := s) hR hg hk hzk (hy.mono hwle)
      ((hz.trans huy).mono hstep)
    let D := weightedDefect R μ n s K Ω χ Γ
    let X := localOscillation d R Ω χ x
    let Y := localOscillation d R Ω χ y
    let Z := localOscillation d R Ω χ z
    have hD : 0 ≤ D := weightedDefect_nonneg hr hg
    have hX : 0 ≤ X := localOscillation_nonneg d hr.le _ _ _
    have hY : 0 ≤ Y := localOscillation_nonneg d hr.le _ _ _
    have hZ : Z ≤ T * D := hzo
    refine (field_triangle Ω χ x y z).trans
      ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) zero_le_two).trans ?_)
    change 2 * (C * (Z + X + D) + C * (Z + Y + D)) ≤ 4*C*(1+T)*(X+Y+D)
    linarith only [mul_le_mul_of_nonneg_left hZ hC.le,
      mul_nonneg hC.le (add_nonneg hX hY),
      mul_nonneg (mul_nonneg hC.le hT) (add_nonneg hX hY)]

/-- A common reference spin (or zero) for all sites in a fixed rescaled box.
The chosen reference site can lie just outside the box. -/
theorem field_box (d : Dim) {w V : ℝ} (hw : 0 ≤ w) (hV : 0 ≤ V) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {K A Ω : Finset (Lattice d)} {χ : Lattice d → Fin 2 → ℂ}
        {Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ} {R μ : ℝ} {n s : ℕ}
        {k : Lattice d}, 16 ≤ R → IsAdmissibleGamma Ω χ Γ → k ∈ K →
        A.Nonempty → (A.card:ℝ)/R^d.toNat ≤ V → (∀ x ∈ A, closeTo (w*R) x k) →
        ∃ z : Lattice d, closeTo (R/16) z k ∧
          (∑ x ∈ A, fieldDiff Ω χ x z) / R ^ d.toNat ≤ C * weightedDefect R μ n s K Ω χ Γ := by
  let m := ⌈8*(w+1)⌉₊
  have hm : 8*(w+1) ≤ (m:ℝ) := Nat.le_ceil _
  obtain ⟨C,hC,h⟩ := field_chain d m (w+1) (by linarith)
  let T := (16:ℝ)^d.toNat * (1+((0:ℝ)+1))^(4*d.toNat)
  have hT : 0 ≤ T := by unfold T; positivity
  refine ⟨C*((1+w)^(4*d.toNat) + V*(T+1)), by positivity,?_⟩
  intro K A Ω χ Γ R μ n s k hR hg hk ha hv hx
  let D := weightedDefect R μ n s K Ω χ Γ
  have hr : 0 < R := by linarith
  have hD : 0 ≤ D := weightedDefect_nonneg hr hg
  obtain ⟨z,hz,hzo⟩ := nearby_low_osc (μ := μ) (n := n) (s := s) hR (le_refl 0) hg hk
    (x := k) (by intro i; simp)
  refine ⟨z,hz,?_⟩
  have hsmall : localOscillation d R Ω χ z ≤ T*D := hzo
  have hxy (x) (hmem : x ∈ A) :
      fieldDiff Ω χ x z ≤ C * (localOscillation d R Ω χ x + (T+1)*D) := by
    have h₁ := (hx x hmem).mono (by linarith : w*R ≤ (w+1)*R)
    have h₂ := hz.mono (by nlinarith : R/16 ≤ (w+1)*R)
    have h₃ := ((hx x hmem).trans hz.symm).mono
      (by nlinarith [mul_le_mul_of_nonneg_right hm hr.le] :
        w*R+R/16 ≤ ((m:ℝ)+2)*R/4)
    exact (h (μ := μ) (n := n) (s := s) hR hg hk h₁ h₂ h₃).trans
      (mul_le_mul_of_nonneg_left (by dsimp only [D] at *; linarith) hC.le)
  have ho := (sum_osc_le_defect (μ := μ) (n := n) (s := s) hr hg A).trans
    (weightedDefect_compare hr hw ha ⟨k,hk⟩ (fun x h => (hx x h).dist_le hk) hg)
  have hsum := Finset.sum_le_sum hxy
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  refine (div_le_div_of_nonneg_right hsum (by positivity : 0 ≤ R^d.toNat)).trans ?_
  rw [mul_div_assoc, add_div, mul_div_right_comm (A.card : ℝ)]
  refine (mul_le_mul_of_nonneg_left (add_le_add ho
    (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (T+1)*D))) hC.le).trans_eq ?_
  dsimp only [D]
  ring

/-- Quantitative geometric dichotomy. Either few sites in A are occupied,
or few are missing and the spins are close to one constant direction. -/
theorem geometric_dichotomy {A : Finset (Lattice d)} (hR : 0 < R)
    (hχ : ∀ x, ∑ i, ‖χ x i‖ ^ 2 = 1)
    {z : Lattice d} {e : ℝ} (h : (∑ x ∈ A, fieldDiff Ω χ x z) / R^d.toNat ≤ e) :
    ((A ∩ Ω).card : ℝ) / R ^ d.toNat ≤ e ∨
    ((A \ Ω).card : ℝ) / R ^ d.toNat ≤ e ∧
      ∃ ξ : Fin 2 → ℂ, (∑ i, ‖ξ i‖ ^ 2 = 1) ∧
        (∑ x ∈ A, ∑ a, (blochVec (χ x) a - blochVec ξ a)^2) / R^d.toNat ≤ 4*e := by
  have heq (S : Finset (Lattice d)) : (S.card:ℝ) = ∑ _ ∈ S, (1:ℝ) := by simp
  have hsub (S : Finset (Lattice d)) (hs : S ⊆ A)
      (hv : ∀ x ∈ S, fieldDiff Ω χ x z = 1) :
      (S.card:ℝ) / R ^ d.toNat ≤ e := by
    rw [heq]
    refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) h
    exact (Finset.sum_congr rfl (fun x hx => (hv x hx).symm)).le.trans
      (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => fieldDiff_nonneg _ _ _ _))
  by_cases hz : z ∈ Ω
  · have hn (x : Lattice d) (hx : x ∉ Ω) : fieldDiff Ω χ x z = 1 := by
      simp only [fieldDiff,magField,hx,hz,↓reduceIte,zero_sub,neg_sq]
      exact blochVec_norm_sq_eq_one _ (hχ z)
    refine Or.inr ⟨hsub _ Finset.sdiff_subset (fun x hx => hn x (Finset.mem_sdiff.mp hx).2),
      χ z,hχ z,?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4))
    rw [← mul_div_assoc,Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (by positivity)
    by_cases hx : x ∈ Ω
    · have hd := fieldDiff_nonneg Ω χ x z
      simp only [fieldDiff,magField,hx,hz,↓reduceIte] at hd ⊢
      linarith
    · rw [hn x hx]
      have ha := blochVec_norm_sq_eq_one _ (hχ x)
      have hb := blochVec_norm_sq_eq_one _ (hχ z)
      have hl : ∑ a, (blochVec (χ x) a - blochVec (χ z) a)^2 ≤
          ∑ a, (2*(blochVec (χ x) a)^2 + 2*(blochVec (χ z) a)^2) :=
        Finset.sum_le_sum fun a _ => by nlinarith [sq_nonneg (blochVec (χ x) a + blochVec (χ z) a)]
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,ha,hb] at hl
      linarith
  · refine Or.inl (hsub _ Finset.inter_subset_left ?_)
    intro x hx
    simp only [fieldDiff,magField,(Finset.mem_inter.mp hx).2,hz,↓reduceIte,sub_zero]
    exact blochVec_norm_sq_eq_one _ (hχ x)

end WeakExchange.Tails
