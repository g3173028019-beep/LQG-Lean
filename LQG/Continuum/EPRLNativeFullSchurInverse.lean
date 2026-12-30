import LQG.Continuum.EPRLNativeConcreteReadoutLinear

/-! End-to-end finite native sewn inverse from the actual full local
Hessian blocks, after their original real metric-null reconstruction
and signed gradient have been verified. No reduced metric kernel or
inverse is taken as a premise. -/
namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open EPRLNativeFixedAreaInverse EPRLNativeSchurLossAlgebra Matrix
open scoped Matrix BigOperators Matrix.Norms.Operator

/-- Literal original full local Hessian of 44 gauge-fixed internal
and 35 boundary physical coordinates to the uniform sewn 340-slot
physical fixed-area inverse. The hypotheses describe only its
actual full Hessian stationarity/real loss and geometric source
identities, recovered in the original local chart. -/
theorem native_full_Schur_uniform_inverse (gamma:ℝ) (hg:gamma≠0)
    (A:Fin 24→Matrix (Fin 44) (Fin 44) ℂ) (P:Fin 24→Matrix (Fin 44) LocalSlot ℂ)
    (R:Fin 24→Matrix LocalSlot (Fin 44) ℂ) (D:Fin 24→LocalQ)
    (hA:∀ f,IsUnit (A f))
    (hS:∀ f i j,fromBlocks (A f) (P f) (R f) (D f) i j=fromBlocks (A f) (P f) (R f) (D f) j i)
    (hn:∀ f x,0≤realLoss (fromBlocks (A f) (P f) (R f) (D f)) x)
    (realMetric:∀ f (z:Fin 44⊕LocalSlot→ℝ),realLoss (fromBlocks (A f) (P f) (R f) (D f)) z=0→
      (∀ i:Fin 44,(fromBlocks (A f) (P f) (R f) (D f)*ᵥrealVec z) (.inl i)=0)→
      ∃ p:Fin 10→ℝ,realVec (fun i:LocalSlot=>z (.inr i))=nativeLocalMetric concreteNativeShape f (realVec p))
    (geometricRow:∀ q x,restrict (sewnHessian q (fun f=>schur (A f) (P f) (R f) (D f))*ᵥnativePhysicalMetric q 0 x)=
      (Complex.I*(gamma:ℂ))•actualSource q x) :
    (∀ q,IsUnit (restrictHessian (sewnHessian q (fun f=>schur (A f) (P f) (R f) (D f))))) ∧
      ∃ C:ℝ,0<C ∧ ∀ q,‖(restrictHessian (sewnHessian q (fun f=>schur (A f) (P f) (R f) (D f))))⁻¹‖≤C := by
  apply native_actual_fixed_area_inverse gamma hg (fun f=>schur (A f) (P f) (R f) (D f))
  · intro f
    exact (concrete_local_Schur_kernel f (A f) (P f) (R f) (D f) (hA f) (hS f) (hn f) (realMetric f)).1
  · intro f
    exact (concrete_local_Schur_kernel f (A f) (P f) (R f) (D f) (hA f) (hS f) (hn f) (realMetric f)).2
  · exact geometricRow

#print axioms native_full_Schur_uniform_inverse
end
end LQG.Continuum.EPRLNativeSewnIncidence
