import Init.Grind

namespace LQG.Continuum.EPRLQuarticBoundaryReadout

/-! Finite certificates for a nonlinear weak-curvature EPRL experiment.
A true displacement of boundary vertex B, versus changing only the linear
part of its six squared distances, has the same first-order data. -/

def coeff : Rat := -143/288
def scaled : Rat := coeff/(1/2)
def exponent (D : Rat) (k : Rat) := D*(scaled*k^2)^2/2

theorem tangentQuadraticMismatch :
  (-8/315:Rat)*(-5005/256)=143/288 ∧ scaled = -143/144 ∧
  scaled*4^2 = -143/9 := by decide +kernel

/-- For a displacement t w, (X+t w)^2 has exact second coefficient w².
These are scalar components before summing with the Lorentz signs. -/
theorem chord (p x v : Rat) :
    (x+p*v)^2 = x^2 + 2*p*x*v + p^2*v^2 := by grind

theorem spacelikeAndNull :
 ((1/16:Rat)^2=1/256) ∧ (-(1/16:Rat)^2+(1/16:Rat)^2=0) := by decide +kernel

def odd7 (x : Rat) := 1-x+x^2/2-x^3/6+x^4/24-x^5/120+x^6/720-x^7/5040
def even8 (x : Rat) := odd7 x+x^8/40320

theorem quarticContrastsFour :
  0<exponent (1143492/1000000000) 4 ∧
  exponent (2586089/1000000000) 4<1 ∧
  86559/100000<odd7 (exponent (1143493/1000000000) 4) ∧
  even8 (exponent (1143492/1000000000) 4)<86560/100000 ∧
  72148/100000<odd7 (exponent (2586089/1000000000) 4) ∧
  even8 (exponent (2586088/1000000000) 4)<72150/100000 := by decide +kernel

end LQG.Continuum.EPRLQuarticBoundaryReadout
