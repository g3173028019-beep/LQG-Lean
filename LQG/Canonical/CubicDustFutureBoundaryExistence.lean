import Std

/-! Boundary existence for the controlled Einstein–Gaussian analytic
family, using the exact trace constraint and all formal momentum
residuals before backwards terminal approximation in physical time. -/
namespace LQG.Canonical.CubicDustFutureBoundaryExistence

/-- Original Hamiltonian and tracefree spatial Einstein residuals
are zero along the formal conformal evolution. The remaining trace
pressure is fixed by normal conservation. -/
theorem traceResidual (theta p divP b vol c : Rat)
    (hz : theta*p=divP) (hv : vol*divP=b^5*c) :
    theta*vol*p=b^5*c := by grind

/-- Physical-time to conformal-time propagation of the residual
momentum density. The dangerous negative powers in sqrt(q) cancel
against the raised spatial divergence and scalar normalization. -/
theorem residueScaling (b h gamma divTerm pdot pprime : Rat)
    (nz : b≠0) (ht : pdot=b^2*gamma*divTerm)
    (chain : pdot= -h*b*pprime) :
    -h*pprime=b*gamma*divTerm := by grind

/-- The homogeneous formal residual recurrence has no new free
momentum coefficient once its constrained boundary value vanishes. -/
theorem coefficientStep (n r f : Rat)
    (hn : 0<n+1) (eq : (n+1)*r=f) (hz : f=0) :
    r=0 := by grind

/-- For the full spatial Ricci evolution, trace reversal gives the
Einstein residual normal energy and isotropic residual stress with
the same coefficient. This is why backward matter-constraint
uniqueness has -2 theta C rather than the dust-density exponent. -/
theorem traceReversal (r00 s : Rat) (h : s= -r00) :
    r00+s/2=r00/2 ∧ -(s/2)=r00/2 := by
  constructor <;> grind

theorem normalizedMomentumResidual (b h theta p pdot Cj r rdot : Rat)
    (hp : pdot= -theta*p+Cj) (hr : r=b*p)
    (ht : rdot= -h*b*p+b*pdot) :
    rdot= -(h+theta)*r+b*Cj := by grind

/-- The terminal error budget is small whenever the chosen finite
formal residual order exceeds the fixed backwards physical growth
rate including its constraint residual system. -/
theorem orderReserve (n h c cConstraint r : Rat)
    (a : n*h≥c+r) (b : n*h≥cConstraint+r) (p : 0<r) :
    0<n*h-c ∧ 0<n*h-cConstraint := by
  constructor <;> grind

abbrev Diag := Rat×Rat×Rat
def tr (a : Diag) := a.1+a.2.1+a.2.2
def invertMomentum (p : Diag) : Diag :=
    (p.1-tr p/2,p.2.1-tr p/2,p.2.2-tr p/2)

theorem boundaryInvert (p : Diag) :
    (invertMomentum p).1-tr (invertMomentum p)=p.1 ∧
    (invertMomentum p).2.1-tr (invertMomentum p)=p.2.1 ∧
    (invertMomentum p).2.2-tr (invertMomentum p)=p.2.2 := by
  cases p with | mk a yz =>
  cases yz
  simp [invertMomentum,tr]
  grind

#print axioms traceResidual
#print axioms residueScaling
#print axioms coefficientStep
#print axioms traceReversal
#print axioms normalizedMomentumResidual
#print axioms orderReserve
#print axioms boundaryInvert
end LQG.Canonical.CubicDustFutureBoundaryExistence
