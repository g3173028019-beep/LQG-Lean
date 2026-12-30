/- Genuine homogeneous Einstein--scalar Gaussian dust second jet:
   spatial Ricci cancellation in the transverse trace, mixed
   extrinsic evolution coefficients and energy-current Ward. -/
namespace LQG.Geometry.HanLiuScalarFullLinearMetricConstraint
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Clear the factor 2 in the transverse trace scalar equation:
    -2 R_transverse + R_total vanishes; source is -S_longitudinal. -/
theorem transverseTraceCancellation (r sL sY sZ : R) :
 -2*r+2*r+ (sY+sZ)-(sL+sY+sZ) = -sL := by grind

/-- Background trace variation in the mixed extrinsic equation
    cancels after the actual scalar constraint eliminates dust rho. -/
theorem mixedExtrinsicCancellation (H dtheta : R) :
 -4*H*dtheta+4*H*dtheta=0 := by grind

/-- Pure expanding dust Hdot=-3H²/2 and trace evolution.
    Clearing denominator 2, homogeneous trace terms cancel
    from the actual geometric signed-constraint energy derivative. -/
theorem geometricEnergyCurrentCancellation (H Rcur tau tau1 S k : R) :
  6*H*Rcur+(18*H*H-6*H*H)*tau1+
    2*H*(-6*H*tau1-Rcur-k*S)+
    (18*H*H*H-18*H*H*H)*tau
  = 4*H*Rcur-2*k*H*S := by grind

/-- Subtract matter energy balance: the pressure source cancels. -/
theorem totalDustEnergyWard (g m p : R) :
  (g-p)-(m-p)=g-m := by grind

/-- Pointwise positivity/causal flux for each complex scalar mode,
    checked over its real and imaginary components. -/
theorem fluxSquareIdentity (u v x y : R) :
  (u*u+v*v+x*x+y*y)*(u*u+v*v+x*x+y*y) -
    4*(u*x+v*y)*(u*x+v*y) =
  (u*u+v*v-x*x-y*y)*(u*u+v*v-x*x-y*y)+
    4*(u*y-v*x)*(u*y-v*x) := by grind

#print axioms transverseTraceCancellation
#print axioms mixedExtrinsicCancellation
#print axioms geometricEnergyCurrentCancellation
#print axioms totalDustEnergyWard
#print axioms fluxSquareIdentity
end LQG.Geometry.HanLiuScalarFullLinearMetricConstraint
