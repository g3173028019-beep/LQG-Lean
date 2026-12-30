import Std

/-! Spin-1/2 material-crown wiring and exact polynomial certificates for
the signed Brown operator on the gauge-invariant tube. No fourth root is
replaced by the expectation of its radicand. -/
namespace LQG.Canonical.CubicDustTubeBrownWilson

/-- Bit order: next x-slice, y rung, z rung. The wire follows exactly
the (+x,y) and (-x,z) invariant singlet pairs at the four-rod sites. -/
private def wire : List Nat := [0,4,5,1,3,7,6,2,0]
private def bonds := List.zipWith (fun a b => (min a b,max a b)) wire wire.tail
theorem eightEdgeCrown :
    bonds=[(0,4),(4,5),(1,5),(1,3),(3,7),(6,7),(2,6),(0,2)] ∧
    bonds.Nodup := by decide
/-- x rods occur once each, y rungs only in the first slice, z only
in the next. Adjacent translated crowns do not duplicate a rung. -/
theorem crownAxes : (bonds.map (fun ab => ab.2-ab.1))=[4,1,4,2,4,1,4,2] := by decide

/-- B=β², a=||Eψ||², c=||Lψ||² and d=Σ||C_a(1)ψ/2||².
This polynomial equals β³ times the signed expectation at Λ=0. -/
def signed (B a c d : Rat) : Rat := a*B*B + c*(1+B)*(1+B)-d*B
theorem curvature (B h a c d : Rat) :
    signed (B+h) a c d-2*signed B a c d+signed (B-h) a c d =
      2*(a+c)*h*h := by unfold signed; grind

/-- Divided differences without inversion: three distinct zeros are
incompatible with positive a+c. The identity is polynomial rather
than a fit to three sampled values of β. -/
theorem rootCertificate (x y z a c d : Rat) :
    (y-z)*signed x a c d + (z-x)*signed y a c d + (x-y)*signed z a c d =
      (a+c)*(x-y)*(x-z)*(y-z) := by unfold signed; grind

/-- Variable λ at fixed β. The leading coefficient k=β⁶||V₁ψ||² is
strictly positive on the actual tube even when the other terms cancel. -/
def atLambda (x k g u : Rat) : Rat := k*x*x+2*g*x+u
theorem lambdaDifference (x y z k g u : Rat) :
    (y-z)*atLambda x k g u+(z-x)*atLambda y k g u+(x-y)*atLambda z k g u =
      k*(x-y)*(x-z)*(y-z) := by unfold atLambda; grind

/-- Polynomial coefficients when β and λ vary and r=Re⟨Lψ,V₁ψ⟩.
Keep the odd cubic/quintic interference terms. -/
theorem fullCoefficients (b l a c d r v : Rat) :
    a*b^4 - d*b^2 + c*(1+b^2)^2 + 2*r*l*b^3*(1+b^2)+v*l^2*b^6 =
    c+(2*c-d)*b^2+2*r*l*b^3+(a+c)*b^4+2*r*l*b^5+v*l^2*b^6 := by grind

/-- Unbiased Wilson quadrature extraction from two opposite
volume-prepared Ramsey phases cancels all diagonal backgrounds. -/
theorem differenceReadout (diagonal imaginary : Rat) :
    ((diagonal+2*imaginary)/2-(diagonal-2*imaginary)/2)/2=imaginary := by grind

end LQG.Canonical.CubicDustTubeBrownWilson
