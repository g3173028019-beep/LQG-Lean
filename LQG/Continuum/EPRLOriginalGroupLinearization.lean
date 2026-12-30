import LQG.Continuum.EPRLOriginalRealLoss
import LQG.SpinFoam.GenuineStationaryAction

namespace LQG.Continuum.EPRLOriginalGroupLinearization
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open Complex Filter Matrix
open scoped Matrix BigOperators Topology

/-- Actual original normalized group-only generator probe, with the
continuous original geometric doubled-area exponent. The CP1 ray is
held fixed only for this partial derivative. -/
def originalGroupProbe (gamma j:ℝ) (X Y:Frame) (V W:Mat2) (z xi eta:Spinor) : ℝ :=
  let K:=fun t=>coherentKernel 1 (gamma/2) (movingEnd X V (fun _=>z) t)
    (movingEnd Y W (fun _=>z) t) xi eta
  (deriv (fun t=>(2*j) • Complex.log (K t/K 0)) 0).im

theorem aligned_originalGroupProbe (gamma j:ℝ) (X Y:Frame) (V W:Mat2)
    (hv:V.trace=0) (hw:W.trace=0) (z xi eta:Spinor)
    (hz:z≠(0,0)) (hu:sizeSq xi=1) (he:sizeSq eta=1)
    (sat:lorentzRatio X Y z xi eta=1) :
    originalGroupProbe gamma j X Y V W z xi eta =
      2*j*spinPhaseSlope 1 (gamma/2) (-(readBoundary (groupComp X V) xi+readBoundary (groupComp Y W) eta)) := by
  let K:=fun t=>coherentKernel 1 (gamma/2) (movingEnd X V (fun _=>z) t)
    (movingEnd Y W (fun _=>z) t) xi eta
  let D:=-(readBoundary (groupComp X V) xi+readBoundary (groupComp Y W) eta)
  obtain ⟨hl,hr⟩:=(saturated_iff_aligned X Y hz hu he).mp sat
  have hK0:K 0=coherentKernel 1 (gamma/2) (transport X z) (transport Y z) xi eta := by
    simp [K,moving_zero]
  have hk:K 0≠0 := by
    have hm:=coherentKernel_normSq 1 (gamma/2) (transport X z) (transport Y z) xi eta
    rw [←hK0,show wedgeRatio (transport X z) (transport Y z) xi eta=1 from sat,one_pow] at hm
    intro hh
    rw [hh] at hm
    simp at hm
  have ht : tangentGap X Y z (0:Spinor)=0 := by
    simp [tangentGap,covSlope,transport,herm,Prod.zero_eq_mk]
  have hK : HasDerivAt K (K 0*(I*(spinPhaseSlope 1 (gamma/2) D:ℝ))) 0 :=
    native_wedge_first 0 (gamma/2) X Y V W hv hw hu he (hasDerivAt_const 0 z) hz hl hr ht
  have hLog := (hK.div_const (K 0)).clog_real (by rw [div_self hk];exact one_mem_slitPlane)
  have hLog' : HasDerivAt (fun t=>Complex.log (K t/K 0))
      (I*(spinPhaseSlope 1 (gamma/2) D:ℝ)) 0 := by
    apply hLog.congr_deriv
    field_simp [hk]
  have hW := hLog'.const_smul (2*j)
  have hD := hW.deriv
  change deriv (fun t=>(2*j) • Complex.log (K t/K 0)) 0=_ at hD
  change (deriv (fun t=>(2*j) • Complex.log (K t/K 0)) 0).im=_
  rw [hD]
  simp [D,Complex.real_smul,Complex.mul_re,Complex.mul_im]

def bodyRotation (X:Frame) (k:Fin 3):Mat2 :=
  conjugate (adjFrame X)⁻¹ (I • LightlikePort.pauli k)

theorem body_rotation_trace (X:Frame) (k:Fin 3) : (bodyRotation X k).trace=0 := by
  rw [bodyRotation,conjugate_trace]
  fin_cases k <;> simp [trace_fin_two,LightlikePort.pauli]

theorem body_rotation_comp (X:Frame) (k l:Fin 3) :
    groupComp X (bodyRotation X k) l=if k=l then I else 0 := by
  unfold groupComp nodeLie bodyRotation
  rw [show conjugate (adjFrame X) (conjugate (adjFrame X)⁻¹ (I • LightlikePort.pauli k))=
      (I • LightlikePort.pauli k) by simpa using undo_conjugate (adjFrame X)⁻¹ (I • LightlikePort.pauli k)]
  fin_cases k <;> fin_cases l <;> simp [pauliCoeff,LightlikePort.pauli,Matrix.smul_apply,smul_eq_mul,I_sq] <;> ring

theorem body_rotation_read (X:Frame) (k:Fin 3) (xi:Spinor) :
    readBoundary (groupComp X (bodyRotation X k)) xi=I*(boundaryAxis k xi:ℝ) := by
  unfold readBoundary
  simp only [body_rotation_comp,ite_mul,zero_mul,Finset.sum_ite_eq']
  simp

theorem body_zero_read (X:Frame) (xi:Spinor) :
    readBoundary (groupComp X (0:Mat2)) xi=0 := by
  simp [readBoundary,groupComp,nodeLie,conjugate,pauliCoeff,Fin.sum_univ_three]

/-- Actual shared node probe and true continuous spin-weighted coherent
closure. Every face retains its original two oriented endpoints. -/
def nodeProbe (G:Tet→Frame) (a:Tet) (k:Fin 3) (i:Tet):Mat2 :=
  if i=a then bodyRotation (G i) k else 0

def nodeCharge (j:Face→ℝ) (xi eta:Face→Spinor) (a:Tet) (k:Fin 3) : ℝ :=
  ∑ e:Face,j e*(if e.val.1=a then boundaryAxis k (xi e) else if e.val.2=a then boundaryAxis k (eta e) else 0)

def nodeProbeValue (gamma:ℝ) (G:Tet→Frame) (j:Face→ℝ) (z xi eta:Face→Spinor)
    (a:Tet) (k:Fin 3) : ℝ :=
  ∑ e:Face,originalGroupProbe gamma (j e) (G e.val.1) (G e.val.2)
    (nodeProbe G a k e.val.1) (nodeProbe G a k e.val.2) (z e) (xi e) (eta e)

theorem original_node_probe_value (gamma:ℝ) (G:Tet→Frame) (j:Face→ℝ) (z xi eta:Face→Spinor)
    (hz:∀ e,z e≠(0,0)) (hu:∀ e,sizeSq (xi e)=1) (he:∀ e,sizeSq (eta e)=1)
    (sat:∀ e,lorentzRatio (G e.val.1) (G e.val.2) (z e) (xi e) (eta e)=1)
    (a:Tet) (k:Fin 3) :
    nodeProbeValue gamma G j z xi eta a k=(-2)*nodeCharge j xi eta a k := by
  unfold nodeProbeValue nodeCharge
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e hmem
  have htrace (i:Tet) : (nodeProbe G a k i).trace=0 := by
    unfold nodeProbe
    split
    · exact body_rotation_trace _ _
    · simp
  rw [aligned_originalGroupProbe _ _ _ _ _ _ (htrace _) (htrace _) _ _ _ (hz e) (hu e) (he e) (sat e)]
  unfold nodeProbe
  by_cases h1:e.val.1=a
  · have h2:e.val.2≠a := by rw [←h1]; exact e.property.ne'
    simp [h1,h2,body_rotation_read,body_zero_read,spinPhaseSlope,Complex.neg_re,Complex.neg_im,Complex.mul_re,Complex.mul_im]
    ring
  · by_cases h2:e.val.2=a
    · simp [h1,h2,body_rotation_read,body_zero_read,spinPhaseSlope,Complex.neg_re,Complex.neg_im,Complex.mul_re,Complex.mul_im]
      ring
    · simp [h1,h2,body_zero_read,spinPhaseSlope]

/-- The derivative of the actual original normalized group probe along
the aligned curve is exactly the derivative of the actual coherent
tetrahedral continuous-spin closure. No generic abstract closure
derivative is assigned; all five actual common frame probes are used.
The remaining gauge-fixed-to-all-group and full mixed-Hessian transfer
are separate linearized steps. -/
theorem actual_node_closure_linearization (gamma:ℝ)
    (G:ℝ→Tet→Frame) (j:ℝ→Face→ℝ) (z xi eta:ℝ→Face→Spinor)
    (hz:∀ᶠ t in 𝓝 0,∀ e,z t e≠(0,0))
    (hu:∀ᶠ t in 𝓝 0,∀ e,sizeSq (xi t e)=1)
    (he:∀ᶠ t in 𝓝 0,∀ e,sizeSq (eta t e)=1)
    (hsat:∀ᶠ t in 𝓝 0,∀ e,lorentzRatio (G t e.val.1) (G t e.val.2) (z t e) (xi t e) (eta t e)=1)
    (mixed:∀ a k,deriv (fun t=>nodeProbeValue gamma (G t) (j t) (z t) (xi t) (eta t) a k) 0=0) :
    ∀ a k,deriv (fun t=>nodeCharge (j t) (xi t) (eta t) a k) 0=0 := by
  intro a k
  have heq : (fun t=>nodeProbeValue gamma (G t) (j t) (z t) (xi t) (eta t) a k)=ᶠ[𝓝 0]
        (fun t=>(-2)*nodeCharge (j t) (xi t) (eta t) a k) := by
    filter_upwards [hz,hu,he,hsat] with t hZ hU hE hS
    exact original_node_probe_value _ _ _ _ _ _ hZ hU hE hS a k
  have h:=mixed a k
  rw [heq.deriv_eq,deriv_const_mul_field] at h
  linarith

#print axioms aligned_originalGroupProbe
#print axioms actual_node_closure_linearization
end
end LQG.Continuum.EPRLOriginalGroupLinearization
