import LQG.Continuum.EPRLOriginalFixedReferenceLog

namespace LQG.Continuum.EPRLGeometricSpinGradient
noncomputable section
open LQG.SpinFoam
open LQG.SpinFoam.GroupHessian (size_smooth)
open LQG.Continuum.EPRLOriginalSpinAction
open LQG.Continuum.EPRLOriginalMixedProbe
open LQG.Continuum.EPRLOriginalFixedReferenceLog
open Complex Filter
open scoped Topology

def alignedEnds (a b:Spinor):EndData:=((a,b),(EPRLOriginalSpinAction.unitRay a,dualBack (EPRLOriginalSpinAction.unitRay b)))
def phaseAngle (a b:Spinor):ℝ:=Real.log (sizeSq b/sizeSq a)

theorem alignedKernel_exact (gamma:ℝ) {a b:Spinor} (ha:a≠(0,0)) (hb:b≠(0,0)):
    actualKernel gamma (alignedEnds a b)=Complex.exp (↑((gamma/2)*phaseAngle a b)*I) := by
  simp [actualKernel,alignedEnds,coherentKernel,phaseAngle,original_aligned_angular ha hb]

/-- Original independent continuous spin derivative with the ACTUAL
fixed geometric reference denominator, for a nearby chosen aligned
coherent chart. The reference subtraction is a constant phase
and its derivative in the metric direction vanishes. -/
theorem aligned_fixed_spin_derivative (gamma:ℝ) {a b:ℝ→Spinor} (j:ℝ→ℝ)
    (ha:ContinuousAt a 0) (hb:ContinuousAt b 0) (hna:a 0≠(0,0)) (hnb:b 0≠(0,0)):
    ∀ᶠ t in 𝓝 0,HasDerivAt (fun s=>fixedReferenceLog gamma s
        (actualKernel gamma (alignedEnds (a 0) (b 0))) (alignedEnds (a t) (b t)))
      (↑(gamma*(phaseAngle (a t) (b t)-phaseAngle (a 0) (b 0)))*I) (j t) := by
  let P:=fun t=>phaseAngle (a t) (b t)
  have hSa:ContinuousAt (fun t=>sizeSq (a t)) 0 := size_smooth.continuous.continuousAt.comp ha
  have hSb:ContinuousAt (fun t=>sizeSq (b t)) 0 := size_smooth.continuous.continuousAt.comp hb
  have hA:=sizeSq_pos hna
  have hB:=sizeSq_pos hnb
  have hP:ContinuousAt P 0:= (hSb.div hSa hA.ne').log (div_pos hB hA).ne'
  let R:=fun t=>((gamma/2)*(P t-P 0))
  have hR:ContinuousAt R 0:=continuousAt_const.mul (hP.sub continuousAt_const)
  have hR0:R 0=0:=by simp [R]
  have hLo:∀ᶠ t in 𝓝 0,-Real.pi<R t:=continuousAt_const.eventually_lt hR (by rw [hR0]; exact neg_lt_zero.mpr Real.pi_pos)
  have hHi:∀ᶠ t in 𝓝 0,R t<Real.pi:=hR.eventually_lt continuousAt_const (by rw [hR0]; exact Real.pi_pos)
  filter_upwards [ha.eventually_ne hna,hb.eventually_ne hnb,hLo,hHi] with t hAt hBt hLt hUt
  have hK:actualKernel gamma (alignedEnds (a t) (b t))/
      actualKernel gamma (alignedEnds (a 0) (b 0))=Complex.exp ((R t:ℂ)*I) := by
    rw [alignedKernel_exact gamma hAt hBt,alignedKernel_exact gamma hna hnb,←Complex.exp_sub]
    congr 1
    simp [R,P]
    push_cast
    ring
  have hLog:Complex.log (actualKernel gamma (alignedEnds (a t) (b t))/
      actualKernel gamma (alignedEnds (a 0) (b 0)))=(R t:ℂ)*I := by
    rw [hK]
    apply Complex.log_exp
    · simpa [Complex.mul_im] using hLt
    · simpa [Complex.mul_im] using hUt.le
  unfold fixedReferenceLog
  rw [hLog]
  have H:=((hasDerivAt_id' (j t)).const_mul 2).ofReal_comp.mul_const ((R t:ℂ)*I)
  convert H using 1
  simp [R,P]
  push_cast
  ring

/-- Therefore the actual independent-spin row of the original fixed
reference action has precisely i gamma times the signed norm-log
first jet of the actual geometric chart. -/
theorem aligned_fixed_spin_gradient_first_jet (gamma:ℝ) {a b:ℝ→Spinor} (j:ℝ→ℝ)
    (ha:ContinuousAt a 0) (hb:ContinuousAt b 0) (hna:a 0≠(0,0)) (hnb:b 0≠(0,0))
    {v:ℝ} (hP:HasDerivAt (fun t=>phaseAngle (a t) (b t)) v 0):
    HasDerivAt (fun t=>deriv (fun s=>fixedReferenceLog gamma s
      (actualKernel gamma (alignedEnds (a 0) (b 0))) (alignedEnds (a t) (b t))) (j t))
      (((gamma*v:ℝ):ℂ)*Complex.I) 0 := by
  have h := aligned_fixed_spin_derivative gamma j ha hb hna hnb
  have he:(fun t=>deriv (fun s=>fixedReferenceLog gamma s
      (actualKernel gamma (alignedEnds (a 0) (b 0))) (alignedEnds (a t) (b t))) (j t))=ᶠ[𝓝 0]
      (fun t=>↑(gamma*(phaseAngle (a t) (b t)-phaseAngle (a 0) (b 0)))*I):=
    h.mono (fun t ht=>ht.deriv)
  have hD:=(((hP.sub_const (phaseAngle (a 0) (b 0))).const_mul gamma).ofReal_comp).mul_const I
  exact hD.congr_of_eventuallyEq he

#print axioms alignedKernel_exact
#print axioms aligned_fixed_spin_derivative
#print axioms aligned_fixed_spin_gradient_first_jet
end
end LQG.Continuum.EPRLGeometricSpinGradient
