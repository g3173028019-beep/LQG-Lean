import Std

/-! Algebraic kernels for the finite-frequency reductions of a physical
positive metric pulse and the caustic threshold of its continuum ruler.
Trace norms, Gaussian chaos and the limiting state are analytic. -/
namespace LQG.Canonical.GowdyLengthCaustic

/-- At a generic front the insertion exponent w=st is below the
finite-mass boundary whenever 0<s,t<√2. This is the exact square
certificate, with s=√b_source and t=√b_target. -/
theorem separatedMargin (s t : Rat) :
    2+t^2-2*s*t=(s-t)^2+(2-s^2) := by grind

/-- At a coincident front there are two insertions. Clock ratio x
is √(source/target), with B the original charge noise at preparation. -/
theorem coalescenceMargin (b x : Rat) :
    4*b*x-2-b*x^2= b*(4-(x-2)^2)-2 := by grind

/-- Averaging over the two clock-front images preserves the open angular
shift. Their logarithmic singular coefficients add, not their squares. -/
theorem sameFront (u v w : Rat) (h : u=v) : w*u+w*v=2*w*u := by
  rw [h]
  grind

def returnPolynomial (k : Int) : Int := 648*k-(5*k+9)^2

/-- In the actual B=9/5, s=2π example, k=t/π=m+2.
The twentieth wrapped loss survives; the twenty-first does not. -/
theorem lastCaustic :
    returnPolynomial 22=95 ∧ returnPolynomial 23= -472 := by decide +kernel

/-- Rational cutoff comparison of the concave GMC moment bound.
Positive margin permits choosing the small positive fractional moment. -/
theorem shellExponent (p b w : Rat) :
    2*p+b*(p-p^2)-2*w*p=p*(2+b-2*w-b*p) := by grind

#print axioms separatedMargin
#print axioms coalescenceMargin
end LQG.Canonical.GowdyLengthCaustic
