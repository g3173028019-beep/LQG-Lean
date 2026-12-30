import LQG.Continuum.EPRLNativeFullMatrixBridge
import LQG.Continuum.EPRLNativeActualFlagJoin

namespace LQG.Continuum.EPRLNativeFullChart
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeVertexHessian
open LQG.Continuum.EPRLNativeSewnIncidence
open LQG.Continuum.EPRLNativeSchurLossAlgebra
open LQG.Continuum.EPRLNativeFixedAreaInverse
open Complex Finset Matrix Module
open scoped BigOperators Matrix Matrix.Norms.Operator
set_option maxHeartbeats 600000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

theorem actual_flag_mem (f:Fin 24):actualFlag f∈nativeFlags := by
  rw [actual_native_flag_join]
  exact native_flagOf_mem f

/-- The physical 350-coordinate reduced Hessian assembled from the
literal original local actions has the uniform fixed-area inverse,
once the original real Hessian stationary metric reconstruction and
signed geometric derivative are established on those actions. -/
theorem actual_full_global_inverse (gamma:ℝ) (hg:gamma≠0)
    (S:Fin 24→CriticalConfiguration) (B:∀ f,NativeBoundaryChart (S f))
    (one:∀ f e,(S f).D.twoSpin e=1)
    (hframe:∀ f,(S f).D.frame=nativeFrame (actualFlag f) (actual_flag_mem f))
    (hn:∀ f (v:FullLocalDomain),0≤-(fullH (S f) (B f) (actualFlag f) gamma v v).re)
    (realMetric:∀ f (v:FullLocalDomain), (fullH (S f) (B f) (actualFlag f) gamma v v).re=0→
      (∀ p:LieDomain,fullH (S f) (B f) (actualFlag f) gamma v (0,p)=0)→
      ∃ p:Fin 10→ℝ,realVec v.1=nativeLocalMetric concreteNativeShape f (realVec p))
    (geometricRow:∀ q x,restrict (sewnHessian q (fun f=>physicalLocalSchur (S f) (B f) (actualFlag f) gamma)*ᵥnativePhysicalMetric q 0 x)=
      (Complex.I*(gamma:ℂ))•actualSource q x) :
    (∀ q,IsUnit (restrictHessian (sewnHessian q (fun f=>physicalLocalSchur (S f) (B f) (actualFlag f) gamma)))) ∧
      ∃ C:ℝ,0<C ∧ ∀ q,‖(restrictHessian (sewnHessian q (fun f=>physicalLocalSchur (S f) (B f) (actualFlag f) gamma)))⁻¹‖≤C := by
  apply native_full_Schur_uniform_inverse gamma hg
    (fun f=>fullHuu (S f) (B f) (actualFlag f) gamma)
    (fun f=>fullHub (S f) (B f) (actualFlag f) gamma)
    (fun f=>fullHbu (S f) (B f) (actualFlag f) gamma)
    (fun f=>fullHbb (S f) (B f) (actualFlag f) gamma)
  · intro f
    exact physical_internal_block_unit _ _ _ (actual_flag_mem f) _ (one f) (hframe f)
  · intro f
    exact actual_fullBlock_symm _ _ _ _ (one f)
  · intro f z
    change 0≤realLoss (fullBlock (S f) (B f) (actualFlag f) gamma) z
    rw [fullBlock_realLoss]
    exact hn f _
  · intro f z hL hU
    change realLoss (fullBlock (S f) (B f) (actualFlag f) gamma) z=0 at hL
    rw [fullBlock_realLoss,neg_eq_zero] at hL
    exact realMetric f (coordinateDirection z) hL (fullBlock_internal_mixed _ _ _ _ _ hU)
  · exact geometricRow

#print axioms actual_full_global_inverse
end
end LQG.Continuum.EPRLNativeFullChart
