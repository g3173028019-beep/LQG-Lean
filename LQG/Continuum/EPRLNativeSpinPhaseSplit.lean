import LQG.Continuum.EPRLGeometricSpinGradient

namespace LQG.Continuum.EPRLGeometricSpinGradient
noncomputable section
open LQG.SpinFoam
open LQG.Continuum.EPRLOriginalMixedProbe
open LQG.Continuum.EPRLOriginalFixedReferenceLog
open Complex
set_option maxHeartbeats 250000

def orientedAngular (D:EndData):ℂ:=angular D.1.1 D.1.2 D.2.1 D.2.2

theorem arbitrary_fixed_spin_slope (gamma:ℝ) (D:EndData) (R:ℂ) (j:ℝ):
    deriv (fun u:ℝ=>fixedReferenceLog gamma u R D) j=2*Complex.log (actualKernel gamma D/R):=by
  unfold fixedReferenceLog
  have H:=((hasDerivAt_id' j).const_mul 2).ofReal_comp.mul_const (Complex.log (actualKernel gamma D/R))
  simpa [Complex.real_smul,mul_comm] using H.deriv

/-- The spin gradient in the actual coherent gauge differs from the
boost contribution by the logarithmic first derivative of its actual
oriented angular factor. In the sewn physical row this term must be
cancelled by the actual shared-normal phase pairing, not discarded. -/
theorem actual_fixed_spin_gradient_split (gamma:ℝ) (D:ℝ→EndData) (j:ℝ→ℝ)
    {v:ℝ} {w:ℂ}
    (hP:HasDerivAt (fun t=>phaseAngle (D t).1.1 (D t).1.2) v 0)
    (hA:HasDerivAt (fun t=>orientedAngular (D t)) w 0)
    (hA0:orientedAngular (D 0)≠0):
    HasDerivAt (fun t=>deriv (fun u=>fixedReferenceLog gamma u (actualKernel gamma (D 0)) (D t)) (j t))
      ((↑(gamma*v):ℂ)*I+2*w/orientedAngular (D 0)) 0:=by
  let P:=fun t=>phaseAngle (D t).1.1 (D t).1.2
  let A:=fun t=>orientedAngular (D t)
  let E:=fun t=>Complex.exp (↑((gamma/2)*P t)*I)
  let K:=fun t=>actualKernel gamma (D t)
  have eq:K=fun t=>E t*A t:=by
    funext t
    simp [K,E,A,P,actualKernel,coherentKernel,phaseAngle,orientedAngular]
  have hE:HasDerivAt E (E 0*(↑((gamma/2)*v)*I)) 0:=by
    have h:=(((hP.const_mul (gamma/2)).ofReal_comp).mul_const I).cexp
    exact h
  have hK:HasDerivAt K (E 0*(↑((gamma/2)*v)*I)*A 0+E 0*w) 0:=by
    rw [eq]
    exact hE.mul hA
  have hEn:E 0≠0:=Complex.exp_ne_zero _
  have hKn:K 0≠0:=by rw [eq];exact mul_ne_zero hEn hA0
  have hS:K 0/K 0∈slitPlane:=by rw [div_self hKn];exact one_mem_slitPlane
  have hL:HasDerivAt (fun t=>Complex.log (K t/K 0))
      ((E 0*(↑((gamma/2)*v)*I)*A 0+E 0*w)/K 0) 0:=
    (hK.div_const (K 0)).clog_real hS |>.congr_deriv (by field_simp [hKn])
  have H:HasDerivAt (fun t=>2*Complex.log (K t/K 0))
      (2*((E 0*(↑((gamma/2)*v)*I)*A 0+E 0*w)/K 0)) 0:=hL.const_mul 2
  have H':HasDerivAt (fun t=>2*Complex.log (K t/K 0))
      ((↑(gamma*v):ℂ)*I+2*w/A 0) 0:=by
    apply H.congr_deriv
    rw [show K 0=E 0*A 0 from congrFun eq 0]
    have hAn:A 0≠0:=hA0
    field_simp [hEn,hAn]
    push_cast
    ring
  have HH:(fun t=>deriv (fun u=>fixedReferenceLog gamma u (actualKernel gamma (D 0)) (D t)) (j t))=(fun t=>2*Complex.log (K t/K 0)):=funext fun t=>arbitrary_fixed_spin_slope gamma (D t) (K 0) (j t)
  rw [HH]
  exact H'

#print axioms actual_fixed_spin_gradient_split
end
end LQG.Continuum.EPRLGeometricSpinGradient
