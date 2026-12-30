import LQG.Continuum.EPRLNativeFullChartBase

namespace LQG.Continuum.EPRLNativeFullChart
noncomputable section
set_option maxHeartbeats 500000
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeVertexHessian
open LQG.Continuum.EPRLNativeSewnIncidence
open LQG.Continuum.EPRLOriginalMixedProbe
open LQG.Continuum.EPRLOriginalFixedReferenceLog
open LQG.Continuum.EPRLBulkGeometricPencil (tr)
open Complex Matrix Finset Module Filter
open scoped BigOperators Topology Matrix

def boundaryBasis : Basis LocalSlot ℝ BoundaryDomain:=Pi.basisFun ℝ LocalSlot
theorem internal_dimension : finrank ℝ LieDomain=44:=by
  have G:finrank ℝ (Fin 4→Triple)=24:=by norm_num [Triple,finrank_pi_fintype,Complex.finrank_real_complex]
  have P:finrank ℝ (Face→ℂ)=20:=by norm_num [finrank_pi_fintype,Complex.finrank_real_complex,face_count]
  change finrank ℝ ((Fin 4→Triple)×(Face→ℂ))=44
  rw [finrank_prod,G,P]
def internalBasis : Basis (Fin 44) ℝ LieDomain:=finBasisOfFinrankEq ℝ LieDomain internal_dimension

def bDirection (i:LocalSlot):FullLocalDomain:=(boundaryBasis i,0)
def uDirection (i:Fin 44):FullLocalDomain:=(0,internalBasis i)

def fullH (S:CriticalConfiguration) (B:NativeBoundaryChart S) (f:Flag) (gamma:ℝ):FullLocalDomain→L[ℝ] FullLocalDomain→L[ℝ] ℂ:=
  hessian (physicalLocalAction S B f gamma)
def fullHbb (S:CriticalConfiguration) (B:NativeBoundaryChart S) (f:Flag) (gamma:ℝ):LocalQ:=
  fun j i=>fullH S B f gamma (bDirection i) (bDirection j)
def fullHbu (S:CriticalConfiguration) (B:NativeBoundaryChart S) (f:Flag) (gamma:ℝ):Matrix LocalSlot (Fin 44) ℂ:=
  fun j i=>fullH S B f gamma (uDirection i) (bDirection j)
def fullHub (S:CriticalConfiguration) (B:NativeBoundaryChart S) (f:Flag) (gamma:ℝ):Matrix (Fin 44) LocalSlot ℂ:=
  fun j i=>fullH S B f gamma (bDirection i) (uDirection j)
def fullHuu (S:CriticalConfiguration) (B:NativeBoundaryChart S) (f:Flag) (gamma:ℝ):Matrix (Fin 44) (Fin 44) ℂ:=
  fun j i=>fullH S B f gamma (uDirection i) (uDirection j)

/-- The old actual 44-variable physical Hessian is the literal
internal block of the full physical spin-and-shape local action. -/
theorem physical_internal_hessian (S:CriticalConfiguration) (B:NativeBoundaryChart S) (f:Flag)
    (gamma:ℝ) (one:∀ e,S.D.twoSpin e=1) (v w:LieDomain):
    fullH S B f gamma (0,v) (0,w)=hessian (weightedAction S (nativeWeight f) (fun _=>gamma/2)) v w := by
  let F:=physicalLocalAction S B f gamma
  let G:=weightedAction S (nativeWeight f) (fun _=>gamma/2)
  have hF:=physicalLocalAction_smooth S B f gamma one
  have hG:=weighted_action_smooth S (nativeWeight f) (fun _=>gamma/2)
  have hEq:(fun t:ℝ=>fun s:ℝ=>F (t • (0,v)+s • (0,w)))=(fun t s=>G (t • v+s • w)) := by
    funext t s
    have hPair:t • ((0:BoundaryDomain),v)+s • (0,w)=(0,t • v+s • w):=Prod.ext (by simp) rfl
    rw [hPair]
    exact physical_internal_restriction S B f gamma one _
  apply Complex.ext
  · have H1:=component_mixed hF (0,v) (0,w) Complex.reCLM
    have H2:=component_mixed hG v w Complex.reCLM
    change deriv (fun t=>Complex.reCLM (deriv (fun s=>F (t • (0,v)+s • (0,w))) 0)) 0=_ at H1
    have hh := congrArg (fun K:ℝ→ℝ→ℂ => deriv (fun t=>Complex.reCLM (deriv (K t) 0)) 0) hEq
    exact H1.symm.trans (hh.trans H2)
  · have H1:=component_mixed hF (0,v) (0,w) Complex.imCLM
    have H2:=component_mixed hG v w Complex.imCLM
    change deriv (fun t=>Complex.imCLM (deriv (fun s=>F (t • (0,v)+s • (0,w))) 0)) 0=_ at H1
    have hh := congrArg (fun K:ℝ→ℝ→ℂ => deriv (fun t=>Complex.imCLM (deriv (K t) 0)) 0) hEq
    exact H1.symm.trans (hh.trans H2)

theorem physical_internal_block (S:CriticalConfiguration) (B:NativeBoundaryChart S) (f:Flag)
    (gamma:ℝ) (one:∀ e,S.D.twoSpin e=1):
    fullHuu S B f gamma=hessMatrix (hessian (weightedAction S (nativeWeight f) (fun _=>gamma/2))) internalBasis := by
  ext i j
  exact physical_internal_hessian S B f gamma one _ _

theorem physical_internal_block_unit (S:CriticalConfiguration) (B:NativeBoundaryChart S) (f:Flag) (hf:f∈nativeFlags)
    (gamma:ℝ) (one:∀ e,S.D.twoSpin e=1) (hframe:S.D.frame=nativeFrame f hf):
    IsUnit (fullHuu S B f gamma) := by
  rw [physical_internal_block S B f gamma one]
  apply hessMatrix_isUnit
  apply weighted_kernel_zero S (nativeWeight f) (fun _=>gamma/2) _
  · have hcov : RapidityCover S.D.frame := by rw [hframe]; exact native_rapidity_cover f hf
    exact invariant_lock _ hcov
  · intro e
    have h := (native_pair_data f hf e.val.1 e.val.2 e.property).1
    have hR:0<(physicalTriGram f e.val.1.val e.val.2.val:ℝ):=by exact_mod_cast h
    unfold nativeWeight physicalArea
    positivity
 
/-- Genuine actual local reduced Hessian. All block entries are
the real Fréchet Hessian of the same original full action; the
internal inverse is justified by the actual physical vertex block. -/
def physicalLocalSchur (S:CriticalConfiguration) (B:NativeBoundaryChart S) (f:Flag) (gamma:ℝ):LocalQ:=
  fullHbb S B f gamma-fullHbu S B f gamma*(fullHuu S B f gamma)⁻¹*fullHub S B f gamma

#print axioms physical_internal_hessian
#print axioms physical_internal_block_unit
end
end LQG.Continuum.EPRLNativeFullChart
