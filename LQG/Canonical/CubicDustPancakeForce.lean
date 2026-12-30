import Std

namespace LQG.Canonical.CubicDustPancakeForce

/-- At the chosen material pinch c2=cos(b/2)^2, h=sin(mesh/2),
k=cos(mesh/2), u=1-cos(mesh), st=sin(axial link), ct=cos(axial link).
The two terms are the independent angle and radius contributions to P'. -/
def rawPinSlope (c2 h k u st ct : Rat) : Rat :=
  c2*h*(2*h*k*st+u*u*ct/8)/16 - c2*k*u*st/16

theorem survivingPinSlope (c2 h k u st ct : Rat) (hu : u=2*h*h) :
    rawPinSlope c2 h k u st ct = c2*h*u*u*ct/128 := by
  rw [hu]
  dsimp [rawPinSlope]
  grind

/-- Central rational coefficient of the physical-hamiltonian raw derivative
with respect to the canonical transverse momentum rho=2r. -/
theorem reciprocalPinCoefficient :
    let beta : Rat := 3/4
    let rr : Rat := 5/4
    let p : Rat := 1/1024;
    -((1+beta*beta)/(beta*beta))*(p/rr)*(p/rr)= -1/589824 := by decide +kernel

/-- Cleared first variation of P(r)^2/r. It is the denominator variation,
not the angular derivative of P, that dominates on the selected sequence. -/
theorem exceptionalVariation (r p pr val dval : Rat)
    (hv : r*val=p*p) (hd : val+r*dval=2*p*pr) :
    r*r*dval = 2*r*p*pr-p*p := by grind

/-- Here the momentum clover is independent of the varied transverse radius.
The factor on the right transfers the Gaussian derivative to the Brown one. -/
theorem nonNullClockDerivative (f h df dh : Rat) (s : 2*h*dh=2*f*df) :
    h*dh=f*df := by grind

end LQG.Canonical.CubicDustPancakeForce
