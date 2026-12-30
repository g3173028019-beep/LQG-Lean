import LQG.Continuum.EPRLNativeFullLocalAction

/-! Original fixed-reference EPRL seam stationarity. The two incident
angular directions are one normalized common physical coherent state,
one with the reversed face orientation. The reference denominators
remain those of the original action, not a moving renormalization. -/
namespace LQG.Continuum.EPRLNativeFixedReferenceSeam
noncomputable section
open LQG.SpinFoam
open LQG.Continuum.EPRLOriginalSpinAction
open LQG.Continuum.EPRLOriginalAlignmentTangent
open LQG.Continuum.EPRLOriginalMixedProbe
open LQG.Continuum.EPRLOriginalFixedReferenceLog
open LQG.Continuum.EPRLNativeFullLocalAction
open LQG.Continuum.EPRLNativeMixedTangents
open Complex Filter
open scoped Topology
set_option maxHeartbeats 400000

/-- Literal original kernel quotient for changing just its two
coherent normals: the actual Lorentzian boost phase cancels exactly. -/
theorem actual_kernel_normal_ratio (gamma:ℝ) (a b xi eta xi' eta':Spinor) :
    actualKernel gamma ((a,b),(xi',eta')) / actualKernel gamma ((a,b),(xi,eta)) =
      angular a b xi' eta' / angular a b xi eta := by
  unfold actualKernel coherentKernel
  simp only [pow_one]
  exact mul_div_mul_left _ _ (Complex.exp_ne_zero _)

lemma original_angular_nonzero_rays {a b xi eta:Spinor}
    (h:angular a b xi eta≠0) : a≠(0,0) ∧ b≠(0,0) := by
  constructor
  · intro ha
    apply h
    rw [ha]
    simp [angular,herm]
  · intro hb
    apply h
    rw [hb]
    simp [angular,herm]

lemma actual_normal_line_deriv (z w:Spinor) (hz:sizeSq z=1) :
    HasDerivAt (normalLine z w) (deriv (normalLine z w) 0) 0 := by
  have hu : DifferentiableAt ℝ EPRLOriginalSpinAction.unitRay (spinLine z w 0) := by
    rw [spinLine_zero]
    exact unitRay_differentiable z (unit_nonzero hz)
  exact (show DifferentiableAt ℝ (normalLine z w) 0 from
    hu.comp 0 (spinLine_first z w).differentiableAt).hasDerivAt

/-- In the actual original two-wedge action the shared unit normal
has zero complex derivative at the matched orientation. Both fixed
references are allowed to differ from the present coherent kernel;
their actual slit-plane conditions suffice. -/
theorem actual_fixed_reference_seam_derivative (gamma j:ℝ) (RF RB alpha beta:ℂ)
    (z w b eta a xi:Spinor) (hz:sizeSq z=1)
    (ha:angular (scale alpha z) b z eta≠0)
    (hb:angular a (scale beta z) xi (dualBack z)≠0)
    (hf:actualKernel gamma ((scale alpha z,b),(z,eta))/RF∈slitPlane)
    (hr:actualKernel gamma ((a,scale beta z),(xi,dualBack z))/RB∈slitPlane) :
    HasDerivAt (fun t=>fixedReferenceLog gamma j RF
        ((scale alpha z,b),(normalLine z w t,eta))+
      fixedReferenceLog gamma j RB ((a,scale beta z),(xi,dualBack (normalLine z w t)))) 0 0 := by
  let DF:EndData:=((scale alpha z,b),(z,eta))
  let DB:EndData:=((a,scale beta z),(xi,dualBack z))
  let F : ℝ→EndData:=fun t=>((scale alpha z,b),(normalLine z w t,eta))
  let B : ℝ→EndData:=fun t=>((a,scale beta z),(xi,dualBack (normalLine z w t)))
  let dz:=deriv (normalLine z w) 0
  let WF:EndData:=((0,0),(dz,0))
  let WB:EndData:=((0,0),(0,dualBack dz))
  have hF0 : F 0=DF := by simp [F,DF,normal_line_zero z w hz]
  have hB0 : B 0=DB := by simp [B,DB,normal_line_zero z w hz]
  have hL : HasDerivAt (normalLine z w) dz 0 := actual_normal_line_deriv z w hz
  have hF : HasDerivAt F WF 0 := by
    exact (hasDerivAt_const (0:ℝ) (scale alpha z,b)).prodMk
      (hL.prodMk (hasDerivAt_const (0:ℝ) eta))
  have hB : HasDerivAt B WB 0 := by
    exact (hasDerivAt_const (0:ℝ) (a,scale beta z)).prodMk
      ((hasDerivAt_const (0:ℝ) xi).prodMk (dualBack_deriv hL))
  have hFR := original_angular_nonzero_rays ha
  have hBR := original_angular_nonzero_rays hb
  have hKF : actualKernel gamma DF≠0 := by
    simp [DF,actualKernel,coherentKernel,ha,Complex.exp_ne_zero]
  have hKB : actualKernel gamma DB≠0 := by
    simp [DB,actualKernel,coherentKernel,hb,Complex.exp_ne_zero]
  have hRF : RF≠0 := by
    intro h
    apply slitPlane_ne_zero hf
    rw [h,div_zero]
  have hRB : RB≠0 := by
    intro h
    apply slitPlane_ne_zero hr
    rw [h,div_zero]
  have hFsl : actualKernel gamma DF/actualKernel gamma DF∈slitPlane := by
    rw [div_self hKF];exact one_mem_slitPlane
  have hBsl : actualKernel gamma DB/actualKernel gamma DB∈slitPlane := by
    rw [div_self hKB];exact one_mem_slitPlane
  have hFfixed:=fixed_reference_probe_derivative gamma j RF DF WF hF0 hF hFR.1 hFR.2 hKF hRF hf
  have hBfixed:=fixed_reference_probe_derivative gamma j RB DB WB hB0 hB hBR.1 hBR.2 hKB hRB hr
  have hFcur:=fixed_reference_probe_derivative gamma j (actualKernel gamma DF) DF WF hF0 hF hFR.1 hFR.2 hKF hKF hFsl
  have hBcur:=fixed_reference_probe_derivative gamma j (actualKernel gamma DB) DB WB hB0 hB hBR.1 hBR.2 hKB hKB hBsl
  have hEq : (fun t=>fixedReferenceLog gamma j (actualKernel gamma DF) (F t)+
      fixedReferenceLog gamma j (actualKernel gamma DB) (B t)) =
      sharedNormalAction j alpha beta z w b eta a xi := by
    funext t
    unfold fixedReferenceLog F B DF DB sharedNormalAction
    rw [actual_kernel_normal_ratio,actual_kernel_normal_ratio]
    simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  have hCur := hFcur.add hBcur
  change HasDerivAt (fun t=>fixedReferenceLog gamma j (actualKernel gamma DF) (F t)+
    fixedReferenceLog gamma j (actualKernel gamma DB) (B t)) _ 0 at hCur
  rw [hEq] at hCur
  have hzero := hCur.unique (original_shared_normal_gradient_zero j alpha beta z w b eta a xi hz ha hb)
  exact (hFfixed.add hBfixed).congr_deriv hzero

#print axioms actual_kernel_normal_ratio
#print axioms actual_fixed_reference_seam_derivative
end
end LQG.Continuum.EPRLNativeFixedReferenceSeam
