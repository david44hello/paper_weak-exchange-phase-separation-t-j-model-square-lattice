-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.UniformMass
import Mathlib

/-! # The bad-cell lower bound on the lattice, Lemma 4.3(a)

The constants are uniform even in the number of dyadic blocks. Only a
sufficiently fine mesh, a balanced threshold and a sufficiently large R
are required. A can be any nonempty observation set at bounded distance
from a point of K. The spin field is extended by unit vectors off Ω.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Tails
open HubbardCoexistence HubbardFerro HubbardFerro.Holes HubbardSurface Filter

variable {d : Dim} {R μ w η : ℝ} {n s : ℕ}
  {A K Ω : Finset (Lattice d)} {k : Lattice d} {χ : Lattice d → Fin 2 → ℂ}
  {Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ}

def latticeBad (R η : ℝ) (A : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ)
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) : Prop :=
  ¬latticeFull R η A χ Γ ∧ ¬latticeEmpty R η A Γ

lemma mesh_threshold (d : Dim) {u : ℝ} (hu : 0 < u) :
    ∃ R₀ v : ℝ, 0 < R₀ ∧ 0 < v ∧
      ∀ (R μ : ℝ) (n s : ℕ), R₀ ≤ R → 1 ≤ n → 1 ≤ s →
        ((2^n*s : ℕ):ℝ) / R ≤ v → balanced d R μ n s →
        16 ≤ R ∧ 2*kappaConst d < (Real.pi*R)^2 ∧ 0 ≤ R^2*μ ∧
          R^2*μ ≤ kappaConst d + 1/2 ∧ |R^2*μ - kappaConst d| ≤ u := by
  have hk := Sec1.kappaConst_pos d
  obtain ⟨R₁,v,hR₁,hv,he⟩ := Balanced.balanced_rescaled_approx d
    (ζ := min u (1/2)) (by positivity)
  refine ⟨max R₁ (max 16 (2*kappaConst d)),v,by positivity,hv,?_⟩
  intro R μ n s hR hn hs hmesh hb
  obtain ⟨hr,hR',hR''⟩ := (max_le_iff.mp hR).imp_right (fun h => max_le_iff.mp h)
  have hpos : 0 < R := by linarith
  have hμ := Balanced.pos_of_balanced d hpos hb
  have ht := he R μ n s hr hn hs hmesh hb
  have hπ : 1 < Real.pi := by linarith [Real.pi_gt_three]
  have hi : R < Real.pi * R := by nlinarith
  exact ⟨hR',by nlinarith,by positivity,
    by linarith [(abs_lt.mp (lt_min_iff.mp ht).2).2],(lt_min_iff.mp ht).1.le⟩

lemma small_defect_controls {C₁ C₂ F W g D : ℝ}
    (hc₁ : 0 < C₁) (hc₂ : 0 < C₂) (hf : 0 < F) (hw : 0 < W)
    (hg : 0 < g) (hη : 0 < η) (hd : 0 ≤ D)
    (h : D ≤ min 1 (min η g / (1+(5*F + C₁*F + C₂ + W)))) :
    D ≤ 1 ∧ 4*(F*D) ≤ η ∧ C₁*(F*D)+C₂*D ≤ η ∧ 5*(F*D) ≤ g ∧ W*D ≤ g := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h
  have ht := scale_cap (by positivity : 0 ≤ 5*F + C₁*F + C₂ + W) (lt_min hη hg) h₂
  obtain ⟨he,hg'⟩ := le_min_iff.mp ht
  have h₃ := mul_nonneg hf.le hd
  have h₄ := mul_nonneg (mul_nonneg hc₁.le hf.le) hd
  have h₅ := mul_nonneg hc₂.le hd
  have h₆ := mul_nonneg hw.le hd
  exact ⟨h₁,by linarith,by linarith,by linarith,by linarith⟩

lemma gap_with_mass {C₁ C₂ V b D t : ℝ} (hc₁ : 0 ≤ C₁) (hc₂ : 0 ≤ C₂) (hv : 0 ≤ V)
    (hb : 0 < b) (hd : b ≤ D) (ht : t ≤ C₁*V + C₂*D) :
    ((1+C₁*V)/b + C₂)⁻¹ * (1+t) ≤ D := by
  rw [inv_mul_le_iff₀ (by positivity),add_mul]
  have he : 1+C₁*V ≤ (1+C₁*V)/b * D := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hb]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  linarith

/-- **Lemma 4.3(a)** for any fixed rescaled observation radius w. For
the enlarged cube of the paper take w large enough to include the cube.
The constant, radius threshold and mesh tolerance precede n and s. -/
theorem lemma_4_3_a (d : Dim) (hw : 0 ≤ w) (hη : 0 < η) :
    ∃ c R₀ u : ℝ, 0 < c ∧ 0 < R₀ ∧ 0 < u ∧
      ∀ (R μ : ℝ) (n s : ℕ), R₀ ≤ R → 1 ≤ n → 1 ≤ s →
        ((2^n*s : ℕ):ℝ) / R ≤ u → balanced d R μ n s →
      ∀ (A K Ω : Finset (Lattice d)) (k : Lattice d) (χ : Lattice d → Fin 2 → ℂ)
        (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ), k ∈ K → A.Nonempty →
        (∀ x ∈ A, closeTo (w*R) x k) → IsAdmissibleGamma Ω χ Γ →
        (∀ x, ∑ i, ‖χ x i‖ ^ 2 = 1) → latticeBad R η A χ Γ →
        c * (1 + latTrace A Γ) ≤ weightedDefect R μ n s K Ω χ Γ := by
  obtain ⟨C₁,C₂,u,hc₁,hc₂,hu,hm⟩ := uniform_mass d hw
  let V := boxVolume d w
  have hv : 0 ≤ V := boxVolume_nonneg d hw
  obtain ⟨N,g,v,hg,hv',hball⟩ := ball_comparison d (C₁*V+C₂) hv (Sec1.kappaConst_pos d) hη
  obtain ⟨R₀,z,hR₀,hz,hscale⟩ := mesh_threshold d hv'
  have hbig : 0 ≤ w+N := by positivity
  obtain ⟨F,hF,hfield⟩ := field_box d hbig (boxVolume_nonneg d hbig)
  let W := (1+w)^(4*d.toNat)
  have hW : 0 < W := by unfold W; positivity
  let b := min 1 (min η g / (1+(5*F + C₁*F + C₂ + W)))
  have hb : 0 < b := by unfold b; positivity
  refine ⟨((1+C₁*V)/b + C₂)⁻¹,R₀,min u (min v z),by positivity,hR₀,by positivity,?_⟩
  intro R μ n s hR hn hs hmesh hbal A K Ω k χ Γ hk hA ha hg' hχ hbad
  obtain ⟨hmu,hmv,hmz⟩ := (le_min_iff.mp hmesh).imp_right (fun h => le_min_iff.mp h)
  obtain ⟨h₁₆,hπ,hμ,hκ,hnear⟩ := hscale R μ n s hR hn hs hmz hbal
  have hr : 1 ≤ R := by linarith
  have hr' := hR₀.trans_le hR
  have hvol := box_card hr hw ha
  have hocc : ((A ∩ Ω).card:ℝ)/R^d.toNat ≤ V :=
    le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (Finset.card_le_card Finset.inter_subset_left)) (by positivity)) hvol
  have hmass := hm R μ n s hr hn hs hmu hμ hκ A K Ω k χ Γ hk ha hg' hχ
  let D := weightedDefect R μ n s K Ω χ Γ
  have ht : latTrace A Γ ≤ C₁*V + C₂*D :=
    hmass.trans (add_le_add (mul_le_mul_of_nonneg_left hocc hc₁.le) le_rfl)
  apply gap_with_mass hc₁.le hc₂.le hv hb _ ht
  by_contra! h
  have hd : 0 ≤ D := weightedDefect_nonneg hr' hg'
  obtain ⟨hd₁,hd₂,hd₃,hd₄,hd₅⟩ := small_defect_controls hc₁ hc₂ hF hW hg hη hd h.le
  have hfd : 0 ≤ F*D := by positivity
  let B := latBox k ((w+N)*R)
  obtain ⟨hsub,hcol,hbox⟩ := collar_box hr' hw N ha
  obtain ⟨y,_,hy⟩ := hfield (μ := μ) (n := n) (s := s) h₁₆ hg' hk (hA.mono hsub)
    (box_card hr hbig hbox) hbox
  rcases geometric_dichotomy hr' hχ hy with hem|⟨hfill,ξ,hξ,he⟩
  · apply hbad.2
    have he' : ((A ∩ Ω).card:ℝ)/R^d.toNat ≤ F*D := by
      refine le_trans ?_ hem
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
        (Finset.inter_subset_inter hsub (Finset.Subset.refl Ω)))) (by positivity)
    exact ⟨he'.trans (by linarith),hmass.trans ((add_le_add
      (mul_le_mul_of_nonneg_left he' hc₁.le) le_rfl).trans hd₃)⟩
  · apply hbad.1
    have hmiss : ((A \ Ω).card:ℝ)/R^d.toNat ≤ F*D :=
      le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
        (Finset.sdiff_subset_sdiff hsub (Finset.Subset.refl Ω)))) (by positivity)) hfill
    refine ⟨hmiss.trans (by linarith),ξ,hξ,?_,?_⟩
    · refine le_trans ?_ (he.trans hd₂)
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
    · refine hball R μ n s hr hn hs hπ hmv hnear A B Ω χ Γ ξ hvol hcol hg' hχ hξ
        (ht.trans (by nlinarith)) ?_ ?_
      · exact (weightedDefect_compare hr' hw hA ⟨k,hk⟩
          (fun x hx => (ha x hx).dist_le hk) hg').trans hd₅
      · rw [spinError,add_div]
        exact (add_le_add hfill he).trans (by linarith only [hd₄])

end WeakExchange.Tails
