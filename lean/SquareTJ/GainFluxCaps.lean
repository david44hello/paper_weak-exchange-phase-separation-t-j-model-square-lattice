-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainFluxBase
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


set_option maxHeartbeats 800000 in
/-- All the ingredients of the directional flux estimate for the actual
amplitudes. The constants are independent of the wave and of the mesh. -/
theorem flux_covered (b : ℕ) (hb : 2 ≤ b) :
    ∃ M : ℝ, 16 ≤ M ∧ ∃ C : FluxConstants,
    ∀ [Mesh] (L : ℕ) [NeZero L] (l K : ℕ) (κ t : ℝ) (F : Fam L) (a : Fin 2),
    8 ≤ l → 4*b+4 ≤ l → M*l ≤ L → 4*l ≤ 2^K → 2^K ≤ 16*l →
    0 < κ → κ ≤ 1/8 → 0 < t → 1 ≤ 3*κ^2*(l:ℝ)^2 → 1 ≤ κ*(l:ℝ)^2 →
    (∀ Y, IsHoleFamily Y (F Y)) →
    FluxCovered (fluxTermsAt b l K κ t F a)
      (C.caps (4*(b:ℝ)+3) l K κ t (kinG F) (holeG F)) := by
  obtain ⟨Cgap,pgap,hgap⟩ := flipGapSum
  obtain ⟨Cfull,pfull,hfull⟩ := meanMSq_full_sum
  obtain ⟨Cpoint,ppoint,hpoint⟩ := meanMSq_pos_sum
  obtain ⟨Cmean,pmean,hmean⟩ := mean_sum_area
  obtain ⟨Cweight,pweight,hweight⟩ := weight_sum_area
  obtain ⟨Cdip,pdip,hdip⟩ := dip_sum loopG
  obtain ⟨Campl,pampl,hampl⟩ := endAmplMaj_sum
  obtain ⟨Cflip,pflip,hflip⟩ := endFlipMaj_sum
  obtain ⟨Csing,psing,hsing⟩ := singWall_sum b (by omega)
  obtain ⟨Cbond,pbond,hbond⟩ := noiseBondArea_sum
  obtain ⟨Cpair,ppair,hpair⟩ := pairAt_pos_sum
  obtain ⟨Cnoise,pnoise,hnoise⟩ := noiseAt_pos_sum
  obtain ⟨Cshift,pshift,hshift⟩ := broadShift_sum
  obtain ⟨Cbroad,pbroad,hbroad⟩ := broad_mean
  obtain ⟨Cstep,pstep,hstep⟩ := noiseStep_pos_sum b
  let M := max Cgap (max Cfull (max Cpoint (max Cmean (max Cweight (max Cdip (max Campl (max Cflip (max Csing (max Cbond (max Cpair (max Cnoise (max Cshift (max Cbroad (max Cstep (16)))))))))))))))
  refine ⟨M,by unfold M; simp [le_max_iff],⟨Cgap,Cfull,Cpoint,Cmean,Cweight,Cdip,Campl,Cflip,Csing,Cbond,Cpair,Cnoise,Cshift,Cbroad,Cstep⟩,?_⟩
  intro _ L _ l K k t F a hl hb' hL hK hK' hk hk1 ht hd hm hf
  have hl5 : 5 ≤ l := by omega
  have hlr : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  rw [← le_div_iff₀ hlr] at hL
  unfold M at hL
  simp only [max_le_iff] at hL
  obtain ⟨mgap,mfull,mpoint,mmean,mweight,mdip,mampl,mflip,msing,mbond,mpair,mnoise,mshift,mbroad,mstep,m16⟩ := hL
  have ugap := (le_div_iff₀ hlr).mp mgap
  have ufull := (le_div_iff₀ hlr).mp mfull
  have upoint := (le_div_iff₀ hlr).mp mpoint
  have umean := (le_div_iff₀ hlr).mp mmean
  have uweight := (le_div_iff₀ hlr).mp mweight
  have udip := (le_div_iff₀ hlr).mp mdip
  have uampl := (le_div_iff₀ hlr).mp mampl
  have uflip := (le_div_iff₀ hlr).mp mflip
  have boundSing := (le_div_iff₀ hlr).mp msing
  have ubond := (le_div_iff₀ hlr).mp mbond
  have upair := (le_div_iff₀ hlr).mp mpair
  have unoise := (le_div_iff₀ hlr).mp mnoise
  have ushift := (le_div_iff₀ hlr).mp mshift
  have ubroad := (le_div_iff₀ hlr).mp mbroad
  have ustep := (le_div_iff₀ hlr).mp mstep
  have h16 : 16*l ≤ L := by exact_mod_cast (le_div_iff₀ hlr).mp m16
  have hdL : Cdip ≤ L := (le_mul_of_one_le_right pdip.le
    (show (1:ℝ) ≤ l by exact_mod_cast (by omega : 1 ≤ l))).trans udip
  have hk4 : k ≤ 1/4 := by linarith
  have hk' : k ≤ 1 := by linarith
  have eA (T : ℕ → ℕ) := hampl L l K a F (t*l) T hl5 uampl hK hK' (by positivity) hf
  have eF (T : ℕ → ℕ) := hflip L l K a F (t*l+72) T hl5 uflip hK hK' (by positivity) hf
  have ep (T : ℕ → ℕ) := hpair L l F a T hl5 upair hf
  have en (T : ℕ → ℕ) := hnoise L l F a T hl5 unoise hf
  have em (T : ℕ → ℕ) := hpoint L l k F a T hl5 upoint hk hk4 hf
  have hs := hshift L l (2*b+2) k F hl ushift hk hk' hf
  have hv := hbond L l F hl5 ubond hf
  have hg := hgap L l K a F (fun v Y B x => badFlip1B b l v Y a B x) hl5 ugap hK hK' hf
    (fun v Y ω x hx => not_badFlip1_imp_isolated1 (by omega) (by omega) (by omega) v Y a ω x hx)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact covers_of_mean (eA posL).1 (eA posL).2
  · exact covers_of_mean (eA (posR (L := L) l a)).1 (eA (posR (L := L) l a)).2
  · exact covers_of_mean (ep posL).1 (ep posL).2
  · exact covers_of_mean (ep (posR (L := L) l a)).1 (ep (posR (L := L) l a)).2
  · exact broad_cover F hl h16 hk hk' hf (hbroad L l k F hl ubroad hk hk' hf) a
  · exact covers_of_mean hg.1 hg.2
  · exact all_shifts_cover fun v => hfull L l v k F a hl5 ufull hk hk4 hf
  · exact all_shifts_cover fun v => hmean L l v k F a hl5 umean hk hk1 hd hm hf
  · exact self_cover F hf a
  · exact all_shifts_cover fun v => hweight L l v k F hl5 uweight hk hk4 hf
  · exact all_shifts_cover fun v => hdip L l v (fun _ _ => 1) F a hdL hf
  · exact simple_cover (eF (posInL b))
  · exact simple_cover (eF (posInR (L := L) b l a))
  · exact simple_cover (em (posInL b))
  · exact simple_cover (em (posInR (L := L) b l a))
  · exact simple_cover (hsing L l k F a hl5 hb' boundSing hk hk1 hf)
  · refine one_dir_cover (fun i v Y => broadShift k l (2*b+2) v Y (F Y) i) hs.1 ?_ hs.2 a
    intro v Y i ω
    unfold broadShift
    exact Finset.sum_nonneg fun _ _ => by unfold broadE; split_ifs <;> positivity
  · exact free_shift_cover F hl5 (by omega) hf b a
  · exact simple_cover (ep (posPreR (L := L) b l a))
  · exact simple_cover (en (posPreR (L := L) b l a))
  · exact simple_cover (en posL)
  · refine one_dir_cover (fun i v Y => calmNoiseBondSum l v Y (F Y) i) hv.1 ?_ hv.2 a
    intro v Y i ω
    exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  · exact simple_cover (hstep L l F a hl5 (by omega) ustep hf)

end SquareTJ.Large31
