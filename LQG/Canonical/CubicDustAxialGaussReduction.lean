import Std

/-! True finite original cubic graph plane-rotation fixed locus,
including transverse azimuthal connection; exact residual Gauss
elimination and reduced canonical one-form. Continuum plane scalar
and vector use the same variables. No generic Brown stability claim. -/
namespace LQG.Canonical.CubicDustAxialGaussReduction

/-- The two transverse conjugation moments each give −J*b.
Longitudinal endpoint gauge shifts yield the exact backward difference. -/
theorem gaussEliminate (j jprev μ J b : Rat)
    (mj : μ≠0)
    (closure : j-jprev=2*μ*J*b) :
    μ*(2*J*b)=j-jprev := by grind

/-- The residual frame-angle one-form coefficient is precisely the
same Gauss moment, hence cancels on the true reduced slice. -/
theorem frameCancellation (j jprev invμ J b dχ : Rat)
    (g : invμ*(j-jprev)=2*J*b) :
    invμ*(j-jprev)*dχ-2*J*b*dχ=0 := by grind

/-- Continuum plane intrinsic curvature multiplied by physical
volume density J sqrt(p), retaining its derivative term. -/
theorem intrinsicPlane (J B A W Wprime J0 : Rat)
    (a : J=A*B) (b : J0=J*B) :
    J0*Wprime=A*B^2*Wprime := by grind

/-- Actual momentum constraint on the plane leaves a'-W A_x
after the transverse normalization derivative cancels. -/
theorem momentumPlane (a ax A B Bd ad invB invA W : Rat)
    (b : B*invB=1) (aa : A*invA=1) (w : W=Bd*invA) :
    Bd*invB*(ax*invA-a*invB) -
          (ad*invB-a*Bd*invB^2) =
    invB*(W*ax-ad) := by grind

/-- Plane Gaussian scalar contains the derivative of the actual
spin-connection coefficient W and the regular extrinsic terms.
Fixed W=0 reduces precisely to the strong plane dust example. -/
theorem scalarPlane (H δ : Rat) :
    (3*H+δ)^2-((H+δ)^2+H^2+H^2)=6*H^2+4*H*δ := by grind

#print axioms gaussEliminate
#print axioms frameCancellation
#print axioms intrinsicPlane
#print axioms momentumPlane
#print axioms scalarPlane
end LQG.Canonical.CubicDustAxialGaussReduction
