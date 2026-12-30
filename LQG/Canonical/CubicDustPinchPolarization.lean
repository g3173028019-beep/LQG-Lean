import Std

namespace LQG.Canonical.CubicDustPinchPolarization

/-- Dual numbers in two independent directions q and v, with q^2=v^2=0;
the fourth coefficient is the mixed Hessian without a factorial. -/
structure Jet where
  base : Rat
  dq : Rat
  dv : Rat
  qv : Rat

def constJ (x : Rat) : Jet := ⟨x,0,0,0⟩
def addJ (x y : Jet) : Jet := ⟨x.base+y.base,x.dq+y.dq,x.dv+y.dv,x.qv+y.qv⟩
def prodJ (x y : Jet) : Jet :=
  ⟨x.base*y.base,x.dq*y.base+x.base*y.dq,x.dv*y.base+x.base*y.dv,
   x.qv*y.base+x.dq*y.dv+x.dv*y.dq+x.base*y.qv⟩
def scaleJ (x : Rat) (p : Jet) : Jet := prodJ (constJ x) p
def unitQ (sg : Rat) : Jet := ⟨1,sg,0,0⟩
def shifted (k sg : Rat) : Jet := ⟨k,0,sg,0⟩
def coeff (j g : Rat) (p oth : Jet) : Jet :=
  addJ (scaleJ ((5+3*g)/12) (addJ (constJ (j*j)) (prodJ p p)))
       (scaleJ ((1+g)/2) (prodJ oth oth))

/-- H at order mesh^2 evaluated on the limiting material pinch.
y=e^q(k-v), z=e^(-q)(k+v); only axial/transverse pairs survive. -/
def second (a j k g : Rat) : Jet :=
  let y := prodJ (unitQ 1) (shifted k (-1))
  let z := prodJ (unitQ (-1)) (shifted k 1)
  scaleJ (-(a*g*j)/2)
    (addJ (prodJ (shifted k 1) (coeff j g z y))
          (prodJ (shifted k (-1)) (coeff j g y z)))

theorem actualMixedHessian (a j k g : Rat) :
    (second a j k g).qv = a*g*j*k*k*(5*g+7)/2 := by
  dsimp [second,coeff,shifted,unitQ,scaleJ,prodJ,addJ,constJ]
  grind

/-- Characteristic polynomial of the real boundary shear matrix multiplied
by d^2. d is the inward rate of the shrinking densitized triad. -/
theorem indicial (x d qv vv qq : Rat) :
    (d*x-qv)*(d*x+qv+d)+vv*qq =
    d*d*x*(x+1)+(qq*vv-qv*qv-d*qv) := by grind

theorem oppositeExponent (x c : Rat) (h : x*(x+1)=c) :
    (-1-x)*(-x)=c := by grind

theorem pinExponentConstant (g : Rat) :
    g*((-2/3 : Rat)*(-2/3))*(5*g+7)/2 = 2*g*(5*g+7)/9 := by grind

end LQG.Canonical.CubicDustPinchPolarization
