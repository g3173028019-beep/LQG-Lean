import LQG.Continuum.EPRLNativeConcreteSeam

/-! Final physical global fixed-area optical complement with the
actual concrete normalized five-Gram chart. No intrinsic tetrahedron
rank hypothesis, global metric-kernel hypothesis, global spin pin
identity, Laurent rank premise or inverse premise remains. The
local actual original EPRL Schur matrices and the true signed
area-angle derivative are the two remaining physical inputs. -/
namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open EPRLNativeFixedAreaInverse Matrix
open scoped Matrix BigOperators Matrix.Norms.Operator

/-- Actual physical sewn metric coordinate map, using the actual
15 rods, true local Heron area chart and actual intrinsic cofactor
normalized shape coordinates. -/
def nativePhysicalMetric (q:Torus) (p:Selected) (x:Rods) : FullVector :=
  actualSewnMetric q (nativeLocalMetric concreteNativeShape) p x

/-- The original local geometric kernel and the actual assembled
area-angle derivative now imply the uniform all-character inverse
of the literal original 340-slot fixed-area restriction. -/
theorem native_actual_fixed_area_inverse (gamma:ℝ) (hg:gamma≠0)
    (Q:Fin 24→LocalQ)
    (localNonnegative:∀ f u,0≤localLoss (Q f) u)
    (localKernel:∀ f u,localLoss (Q f) u=0→∃ x,u=nativeLocalMetric concreteNativeShape f x)
    (geometricRow:∀ q x,restrict (sewnHessian q Q*ᵥnativePhysicalMetric q 0 x)=
      (Complex.I*(gamma:ℂ))•actualSource q x) :
    (∀ q,IsUnit (restrictHessian (sewnHessian q Q))) ∧
      ∃ C:ℝ,0<C ∧ ∀ q,‖(restrictHessian (sewnHessian q Q))⁻¹‖≤C :=
  native_sewn_uniform_fixedArea_inverse gamma hg Q concreteNativeShape concreteNativeShape_zero
    localNonnegative localKernel actual_concrete_tetra_injective geometricRow

#print axioms native_actual_fixed_area_inverse
end
end LQG.Continuum.EPRLNativeSewnIncidence
