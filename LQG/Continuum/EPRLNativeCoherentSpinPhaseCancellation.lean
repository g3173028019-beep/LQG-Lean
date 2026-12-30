import LQG.Continuum.EPRLNativeCoherentPhaseJet
import LQG.Continuum.EPRLOriginalFixedReferenceLog

namespace LQG.Continuum.EPRLNativeCommonCoherentLift
noncomputable section
open LQG.SpinFoam
open LQG.Continuum.EPRLOriginalMixedProbe
open LQG.Continuum.EPRLOriginalFixedReferenceLog
open Complex Filter
open scoped Topology ComplexConjugate
set_option maxHeartbeats 350000

lemma actualKernel_phase_pair (gamma:ℝ)(d:EndData)(c b:ℂ):
    actualKernel gamma (d.1,(scale c d.2.1,scale b d.2.2))=
      (c*b)*actualKernel gamma d := by
  have hp:antipode (scale b d.2.2)=scale (conj b) (antipode d.2.2):=by
    simp [antipode,scale]
  unfold actualKernel coherentKernel angular
  rw [herm_scale_right,hp,herm_scale_left,conj_conj]
  simp only [pow_one]
  ring

lemma fixed_reference_spin_gradient_value (gamma j:ℝ) (K:ℂ) (d:EndData):
    deriv (fun s=>fixedReferenceLog gamma s K d) j =
      2*Complex.log (actualKernel gamma d/K) := by
  have h:=((hasDerivAt_id' j).const_mul 2).ofReal_comp.mul_const
    (Complex.log (actualKernel gamma d/K))
  simpa [fixedReferenceLog,Complex.real_smul] using h.deriv

/-- The paired opposite coherent phases have zero summed log first
jet; the fixed-reference slit chart is centered at the old kernels.
This remains true even when the two original kernel curves vary. -/
lemma paired_phase_log_jet {c q r:ℝ→ℂ} {dc dq dr:ℂ}
    (hc:HasDerivAt c dc 0) (hq:HasDerivAt q dq 0) (hr:HasDerivAt r dr 0)
    (hc0:c 0=1) (hq0:q 0=1) (hr0:r 0=1)
    (hunit:∀ᶠ t in 𝓝 0,normSq (c t)=1):
    HasDerivAt (fun t=>(Complex.log (c t*q t)-Complex.log (q t))+
      (Complex.log (conj (c t)*r t)-Complex.log (r t))) 0 0 := by
  have hcc : HasDerivAt (fun t=>conj (c t)) (conj dc) 0 :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hc
  have heq:(fun t=>c t*conj (c t))=ᶠ[𝓝 0](fun _ : ℝ=>(1:ℂ)):=by
    filter_upwards [hunit] with t ht
    rw [mul_comm,←Complex.normSq_eq_conj_mul_self,ht,ofReal_one]
  have hprod:=hc.mul hcc
  have hconst : HasDerivAt (fun t=>c t*conj (c t)) 0 0 :=
    (hasDerivAt_const (0:ℝ) (1:ℂ)).congr_of_eventuallyEq heq
  have hzero : dc+conj dc=0 := by
    have hh:=hprod.unique hconst
    simpa [hc0] using hh
  have hqlog : HasDerivAt (fun t=>Complex.log (q t)) dq 0 := by
    have h := hq.clog_real (by rw [hq0];exact one_mem_slitPlane)
    simpa [hq0] using h
  have hrlog : HasDerivAt (fun t=>Complex.log (r t)) dr 0 := by
    have h := hr.clog_real (by rw [hr0];exact one_mem_slitPlane)
    simpa [hr0] using h
  have hcq : HasDerivAt (fun t=>Complex.log (c t*q t)) (dc+dq) 0 := by
    have h:HasDerivAt (fun t=>c t*q t) (dc+dq) 0:=by simpa [hc0,hq0] using hc.fun_mul hq
    have h' := h.clog_real (by rw [hc0,hq0,mul_one];exact one_mem_slitPlane)
    simpa [hc0,hq0] using h'
  have hcr : HasDerivAt (fun t=>Complex.log (conj (c t)*r t)) (conj dc+dr) 0 := by
    have h:HasDerivAt (fun t=>conj (c t)*r t) (conj dc+dr) 0:=by simpa [hc0,hr0] using hcc.fun_mul hr
    have h' := h.clog_real (by rw [hc0,hr0,map_one,mul_one];exact one_mem_slitPlane)
    simpa [hc0,hr0] using h'
  have hs := (hcq.sub hqlog).add (hcr.sub hrlog)
  apply hs.congr_deriv
  linear_combination hzero

/-- The actual independent-spin row of two original fixed-reference
wedges is unaffected in summed first derivative by a common physical
unit phase and its oppositely oriented dual phase. Both independent
spin derivatives are literal; the two references stay at the
unperturbed original coherent base (c 0 = 1). -/
theorem actual_paired_spin_phase_cancellation (gamma:ℝ) {F B:ℝ→EndData}
    {c:ℝ→ℂ} {dc:ℂ} (jF jB:ℝ→ℝ)
    (hF:DifferentiableAt ℝ F 0) (hB:DifferentiableAt ℝ B 0)
    (haF:(F 0).1.1≠(0,0)) (hbF:(F 0).1.2≠(0,0))
    (haB:(B 0).1.1≠(0,0)) (hbB:(B 0).1.2≠(0,0))
    (hKF:actualKernel gamma (F 0)≠0) (hKB:actualKernel gamma (B 0)≠0)
    (hc:HasDerivAt c dc 0) (hc0:c 0=1) (hunit:∀ᶠ t in 𝓝 0,normSq (c t)=1):
    HasDerivAt (fun t=>
      (deriv (fun s=>fixedReferenceLog gamma s (actualKernel gamma (F 0))
          ((F t).1,(scale (c t) (F t).2.1,(F t).2.2))) (jF t)-
        deriv (fun s=>fixedReferenceLog gamma s (actualKernel gamma (F 0)) (F t)) (jF t))+
      (deriv (fun s=>fixedReferenceLog gamma s (actualKernel gamma (B 0))
          ((B t).1,((B t).2.1,scale (conj (c t)) (B t).2.2))) (jB t)-
        deriv (fun s=>fixedReferenceLog gamma s (actualKernel gamma (B 0)) (B t)) (jB t))) 0 0 := by
  let q:ℝ→ℂ:=fun t=>actualKernel gamma (F t)/actualKernel gamma (F 0)
  let r:ℝ→ℂ:=fun t=>actualKernel gamma (B t)/actualKernel gamma (B 0)
  have hq:DifferentiableAt ℝ q 0 :=
    (((actualKernel_smooth gamma (F 0) haF hbF).differentiableAt (by norm_num)).comp 0 hF).div_const _
  have hr:DifferentiableAt ℝ r 0 :=
    (((actualKernel_smooth gamma (B 0) haB hbB).differentiableAt (by norm_num)).comp 0 hB).div_const _
  have hq0:q 0=1:=div_self hKF
  have hr0:r 0=1:=div_self hKB
  have H:= (paired_phase_log_jet hc hq.hasDerivAt hr.hasDerivAt hc0 hq0 hr0 hunit).const_mul (2:ℂ)
  have he : (fun t=>actualKernel gamma ((F t).1,(scale (c t) (F t).2.1,(F t).2.2)))=
      (fun t=>c t*actualKernel gamma (F t)) := by
    funext t
    have h:=actualKernel_phase_pair gamma (F t) (c t) 1
    simpa [scale] using h
  have he' : (fun t=>actualKernel gamma ((B t).1,((B t).2.1,scale (conj (c t)) (B t).2.2)))=
      (fun t=>conj (c t)*actualKernel gamma (B t)) := by
    funext t
    have h:=actualKernel_phase_pair gamma (B t) 1 (conj (c t))
    simpa [scale] using h
  have hS:HasDerivAt (fun t=>2*((Complex.log (c t*q t)-Complex.log (q t))+
      (Complex.log (conj (c t)*r t)-Complex.log (r t)))) 0 0 :=by simpa using H
  simp_rw [fixed_reference_spin_gradient_value]
  refine hS.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
  intro t
  have eF:=congrFun he t
  have eB:=congrFun he' t
  dsimp only
  rw [eF,eB]
  unfold q r
  rw [mul_div_assoc,mul_div_assoc]
  ring

#print axioms fixed_reference_spin_gradient_value
#print axioms paired_phase_log_jet
#print axioms actual_paired_spin_phase_cancellation
end
end LQG.Continuum.EPRLNativeCommonCoherentLift
