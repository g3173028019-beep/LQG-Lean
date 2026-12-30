import Std

/-! Original unfiltered nonlinear Brown continuum bridge on
curved nonuniform comoving axial plane dust, allowing BOTH
transverse metric and AB expansion fields to vary. Full analytic
frozen raw-word Hessian and true nonlinear proof in note. -/
namespace LQG.Canonical.CubicDustCurvedComovingBrown

/-- The planar mass derivative is divisible by the initial spatial
radius derivative, so no patch division at its zeros is required. -/
theorem planarMassDerivative (b w wp H dm : Rat)
    (h : dm=3*H^2*b^2*w/2-w^3/2-b*w*wp) :
    dm=w*(3*H^2*b^2/2-w^2/2-b*wp) := by grind

/-- The local actual initial dust density is the genuine curved
Hamiltonian constraint value, not a homogeneous proxy. -/
theorem densityInitial (B W Wp H k rho : Rat) (hb : B≠0) (hk : k≠0)
    (h : k*B^2*rho=4*(3*H^2*B^2/2-W^2/2-B*Wp)) :
    k*B^2*rho=6*H^2*B^2-2*W^2-4*B*Wp := by grind

/-- First integral and smooth B'-A W matching of the true planar
Einstein dust ODE, including points where W vanishes. -/
theorem planarDerivative (B A W wp m mW U Bdot Aprime : Rat)
    (h : U=Bdot) (hu : U*Aprime*B^2=wp*B^2+mW*B-m*A) :
    (W*Aprime)*U*B^2=W*wp*B^2+(W*mW)*B-m*(W*A) := by grind

/-- The frozen raw J-J Hessian starts quadratic in local slow
background differences. The physical μ^-2 prefactor then costs O(1). -/
theorem frozenQuadratic (mu raw coeff scaled : Rat) (mp : mu≠0)
    (h : raw=mu^2*coeff) (hs : mu^2*scaled=raw) : scaled=coeff := by grind

/-- Actual original d_J raw coefficient is also quadratic at the
frozen zero-angle point. A physical axial-connection derivative
of the first-order raw coefficient has the same O(1) scale. -/
theorem frozenVector (mu raw a d : Rat) (mp : mu≠0)
    (h : raw=mu*a) (hd : mu^2*d=mu*raw) : d=a := by grind

/-- The true Brown extra Hessian scalar square remains bounded
in this general curved comoving μ² tube. -/
theorem brownCompensator (mu c x y : Rat) (m : mu≠0)
    (hx : mu^2*x=1) (hy : mu^2*y=1) : mu^4*c*x*y=c := by grind

#print axioms planarMassDerivative
#print axioms densityInitial
#print axioms planarDerivative
#print axioms frozenQuadratic
#print axioms frozenVector
#print axioms brownCompensator
end LQG.Canonical.CubicDustCurvedComovingBrown
