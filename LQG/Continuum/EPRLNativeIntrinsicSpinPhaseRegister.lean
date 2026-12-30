import LQG.Continuum.EPRLNativeCoherentSpinPhaseCancellation
import LQG.Continuum.EPRLNativeSpinPhaseSewing

namespace LQG.Continuum.EPRLNativeCommonCoherentLift
noncomputable section
open LQG.SpinFoam
open LQG.Continuum.EPRLOriginalMixedProbe
open LQG.Continuum.EPRLOriginalFixedReferenceLog
open LQG.Continuum.EPRLOriginalSpinAction (dualBack dualBack_physical)
open LQG.Continuum.EPRLOriginalAlignmentTangent (projectAlong alignedUnit)
open LQG.Continuum.EPRLNativeSewnIncidence (PhaseKey phaseKey)
open Complex Filter
open scoped Topology ComplexConjugate
set_option maxHeartbeats 350000

lemma unit_phase_tangent_reverse {c:ℝ→ℂ} {dc:ℂ} (hc:HasDerivAt c dc 0)
    (hc0:c 0=1) (hunit:∀ᶠ t in 𝓝 0,normSq (c t)=1) :
    conj dc= -dc := by
  have hcc : HasDerivAt (fun t=>conj (c t)) (conj dc) 0 :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hc
  have heq:(fun t=>c t*conj (c t))=ᶠ[𝓝 0](fun _ : ℝ=>(1:ℂ)):=by
    filter_upwards [hunit] with t ht
    rw [mul_comm,←Complex.normSq_eq_conj_mul_self,ht,ofReal_one]
  have hprod:=hc.fun_mul hcc
  have hconst : HasDerivAt (fun t=>c t*conj (c t)) 0 0 :=
    (hasDerivAt_const (0:ℝ) (1:ℂ)).congr_of_eventuallyEq heq
  have hzero : dc+conj dc=0 := by simpa [hc0] using hprod.unique hconst
  linear_combination hzero

lemma single_phase_log_jet {c q:ℝ→ℂ} {dc dq:ℂ}
    (hc:HasDerivAt c dc 0) (hq:HasDerivAt q dq 0)
    (hc0:c 0=1) (hq0:q 0=1):
    HasDerivAt (fun t=>Complex.log (c t*q t)-Complex.log (q t)) dc 0 := by
  have hqlog : HasDerivAt (fun t=>Complex.log (q t)) dq 0 := by
    have h := hq.clog_real (by rw [hq0];exact one_mem_slitPlane)
    simpa [hq0] using h
  have hcq : HasDerivAt (fun t=>Complex.log (c t*q t)) (dc+dq) 0 := by
    have h:HasDerivAt (fun t=>c t*q t) (dc+dq) 0:=by simpa [hc0,hq0] using hc.fun_mul hq
    have h' := h.clog_real (by rw [hc0,hq0,mul_one];exact one_mem_slitPlane)
    simpa [hc0,hq0] using h'
  exact (hcq.sub hqlog).congr_deriv (add_sub_cancel_right _ _)

/-- The actual literal original independent-spin derivative acquires
exactly the difference of the TWO oriented interface phase tangents,
not an assumed phase-free per-wedge action. -/
theorem actual_oriented_spin_phase_shift (gamma:ℝ) {F:ℝ→EndData}
    {c d:ℝ→ℂ} {dc dd:ℂ} (j:ℝ→ℝ)
    (hF:DifferentiableAt ℝ F 0)
    (haF:(F 0).1.1≠(0,0)) (hbF:(F 0).1.2≠(0,0))
    (hKF:actualKernel gamma (F 0)≠0)
    (hc:HasDerivAt c dc 0) (hd:HasDerivAt d dd 0)
    (hc0:c 0=1) (hd0:d 0=1) (hdu:∀ᶠ t in 𝓝 0,normSq (d t)=1):
    HasDerivAt (fun t=>
      deriv (fun s=>fixedReferenceLog gamma s (actualKernel gamma (F 0))
          ((F t).1,(scale (c t) (F t).2.1,scale (conj (d t)) (F t).2.2))) (j t)-
        deriv (fun s=>fixedReferenceLog gamma s (actualKernel gamma (F 0)) (F t)) (j t))
      (2*(dc-dd)) 0 := by
  let q:ℝ→ℂ:=fun t=>actualKernel gamma (F t)/actualKernel gamma (F 0)
  have hq:DifferentiableAt ℝ q 0 :=
    (((actualKernel_smooth gamma (F 0) haF hbF).differentiableAt (by norm_num)).comp 0 hF).div_const _
  have hq0:q 0=1:=div_self hKF
  have hdd : conj dd= -dd := unit_phase_tangent_reverse hd hd0 hdu
  have hdbar : HasDerivAt (fun t=>conj (d t)) (conj dd) 0 :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hd
  have hcd:HasDerivAt (fun t=>c t*conj (d t)) (dc-dd) 0:=by
    simpa [hc0,hd0,hdd,sub_eq_add_neg] using hc.fun_mul hdbar
  have hcd0:(fun t=>c t*conj (d t)) 0=1:=by simp [hc0,hd0]
  have H:= (single_phase_log_jet hcd hq.hasDerivAt hcd0 hq0).const_mul (2:ℂ)
  have he (t:ℝ):actualKernel gamma ((F t).1,(scale (c t) (F t).2.1,
      scale (conj (d t)) (F t).2.2))=(c t*conj (d t))*actualKernel gamma (F t) :=
    actualKernel_phase_pair gamma (F t) (c t) (conj (d t))
  simp_rw [fixed_reference_spin_gradient_value]
  refine H.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
  intro t
  dsimp only
  rw [he,mul_div_assoc]
  unfold q
  ring

/-- The actual normalized phase readout is conjugated exactly by the
physical dual coherent orientation, so both directions use one and
the same normalized intrinsic register. -/
theorem actual_reference_phase_dual (a:ℝ→Spinor) (u0:Spinor) (t:ℝ):
    referencePhaseCurve (fun s=>dualBack (a s)) (dualBack u0) t=
      conj (referencePhaseCurve a u0 t) := by
  have hH (u v:Spinor):herm (dualBack u) (dualBack v)=conj (herm u v):=by
    simp [dualBack,herm]
    ring
  have hsz (u:Spinor):sizeSq (dualBack u)=sizeSq u:=by
    rw [←sizeSq_antipode,dualBack_physical]
  have hscale (c:ℂ) (u:Spinor): dualBack (scale c u)=scale (conj c) (dualBack u):=by
    apply Prod.ext <;> simp [dualBack,scale,map_mul] <;> ring
  have hP (u v:Spinor):projectAlong (dualBack u) (dualBack v)=dualBack (projectAlong u v):=by
    unfold projectAlong
    rw [hH,hsz,hscale,map_div₀,Complex.conj_ofReal]
  have hA (u v:Spinor):alignedUnit (dualBack u) (dualBack v)=dualBack (alignedUnit u v):=by
    unfold alignedUnit
    rw [hP,unitRay_opposite_dual]
  unfold referencePhaseCurve
  rw [hA,hH]

/-- The common phase register is extracted from the very same
reference-phase projection used to construct the physical coherent
interface (once per actual intrinsic tetrahedron-face key). -/
def actualIntrinsicPhaseRegister (A:PhaseKey→ℝ→Spinor) (u0:PhaseKey→Spinor)
    (k:PhaseKey):ℂ:=2*deriv (referencePhaseCurve (A k) (u0 k)) 0

/-- A local actual hinge wedge corrected by its two physically
identified common reference phases has EXACTLY the oriented
difference of those native phase-register entries as its literal
spin-gradient first jet. The finite physical incidence cancellation
can now act on this register without assuming a phase-free wedge. -/
theorem actual_intrinsic_register_spin_shift (A:PhaseKey→ℝ→Spinor)
    (u0:PhaseKey→Spinor) (hU:∀ k,sizeSq (u0 k)=1)
    (hA:∀ k,ContDiffAt ℝ 2 (A k) 0)
    (hA0:∀ k,A k 0=u0 k)
    (hAU:∀ k,∀ᶠ t in 𝓝 0,sizeSq (A k t)=1)
    (f:Fin 24) (i:Fin 10) (gamma:ℝ) {F:ℝ→EndData} (j:ℝ→ℝ)
    (hF:DifferentiableAt ℝ F 0)
    (haF:(F 0).1.1≠(0,0)) (hbF:(F 0).1.2≠(0,0))
    (hKF:actualKernel gamma (F 0)≠0):
    let k₁:=phaseKey f i true
    let k₂:=phaseKey f i false
    let c:=referencePhaseCurve (A k₁) (u0 k₁)
    let d:=referencePhaseCurve (A k₂) (u0 k₂)
    HasDerivAt (fun t=>
      deriv (fun s=>fixedReferenceLog gamma s (actualKernel gamma (F 0))
          ((F t).1,(scale (c t) (F t).2.1,scale (conj (d t)) (F t).2.2))) (j t)-
        deriv (fun s=>fixedReferenceLog gamma s (actualKernel gamma (F 0)) (F t)) (j t))
      (actualIntrinsicPhaseRegister A u0 k₁-actualIntrinsicPhaseRegister A u0 k₂) 0 := by
  let k₁:=phaseKey f i true
  let k₂:=phaseKey f i false
  let c:=referencePhaseCurve (A k₁) (u0 k₁)
  let d:=referencePhaseCurve (A k₂) (u0 k₂)
  have hc:=actual_reference_phase_curve (u0 k₁) (hU k₁) (hA k₁) (hA0 k₁) (hAU k₁)
  have hd:=actual_reference_phase_curve (u0 k₂) (hU k₂) (hA k₂) (hA0 k₂) (hAU k₂)
  have hcd:HasDerivAt c (deriv c 0) 0:=(hc.2.1.differentiableAt (by norm_num)).hasDerivAt
  have hdd:HasDerivAt d (deriv d 0) 0:=(hd.2.1.differentiableAt (by norm_num)).hasDerivAt
  have H:=actual_oriented_spin_phase_shift gamma j hF haF hbF hKF hcd hdd hc.1 hd.1
    (hd.2.2.mono (fun t ht=>ht.2))
  apply H.congr_deriv
  unfold actualIntrinsicPhaseRegister c d
  ring

#print axioms actual_reference_phase_dual
#print axioms actual_oriented_spin_phase_shift
#print axioms actual_intrinsic_register_spin_shift
end
end LQG.Continuum.EPRLNativeCommonCoherentLift
