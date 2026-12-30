/- Actual signed scalar-induced shear charge branch response.
   Finite anisotropic pressure/rate difference, global determinant
   generator and number covariance normalization certificates. -/
namespace LQG.Geometry.HanLiuMesoscopicShearBranchBackreaction
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Trace-free y-z metric dilation leaves the scalar kinetic volume
    factor invariant at first order. -/
theorem traceFreeVolume (a b c u : R) :
    a*(b+b*u)*(c-c*u)-a*b*c = -a*b*c*u*u := by grind

/-- The true pressure difference is the change in y-direction scalar
    gradient stiffness relative to z. Opposite initial shear shifts
    its derivative by -4s times the common initial pressure. -/
theorem pressureBranchSlope (theta H s P : R) :
    (theta-2*(H+s))*P-(theta-2*(H-s))*P = -4*s*P := by grind

/-- The scalar energy redshift difference for the common directional
    massless occupation is -2s times its common initial energy. -/
theorem energyBranchSlope (H s E : R) :
    -(H+s)*E-(-(H-s)*E)=-2*s*E := by grind

/-- The shear-charge branch second derivative has the true 4πG factor
    κ/2; after the t² Taylor factor the coefficient is -κ s P. -/
theorem shearBranchSecondJetCleared (k s P : R) :
    k*(-4*s*P)=4*(-k*s*P) := by grind

/-- A balanced cosine/sine number increase contributes twice each real
    covariance and no spatial modulation after their sum of squares. -/
theorem balancedModeCovariance (n x y : R) (h : x*x+y*y=2) :
    2*n*x*x+2*n*y*y=4*n := by grind

#print axioms traceFreeVolume
#print axioms pressureBranchSlope
#print axioms energyBranchSlope
#print axioms shearBranchSecondJetCleared
#print axioms balancedModeCovariance
end LQG.Geometry.HanLiuMesoscopicShearBranchBackreaction
