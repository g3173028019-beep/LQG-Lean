import Std
namespace LQG.Canonical.CubicDustMidpointParity
/-- At a fixed new vertex the positive and negative outgoing flux labels are
the negatives of the old negative and positive labels, respectively. The
centered coframe difference stays fixed while Gauss flips sign. -/
theorem end_pair (p m : Rat) :
    (-m-(-p))/2=(p-m)/2 ∧ -m+(-p)= -(p+m) := by grind
/-- Opposite oriented cubical signs preserve the four-plaquette weight. -/
theorem clover_reflect (pp pm mp mm : Rat) :
    (mm-mp-pm+pp)/4=(pp-pm-mp+mm)/4 := by grind
/-- Double K has two odd insertions; the one-K orientation sign cannot be
removed from a single factor before taking its Lorentzian contraction. -/
theorem double_insert (a b c d z : Rat) :
    ((-a)*(-b)-(-c)*(-d))*z=(a*b-c*d)*z := by grind
/-- Numerator from sin²x = x²-x⁴/3+... and sin²x cos²x = x²-4x⁴/3+...
applied to the original homogeneous double-K coefficient, r=1/β². -/
theorem homogeneous (r x : Rat) :
    (x-x*x/3)-(1+r)*(x-4*x*x/3)= -r*x+(1+4*r/3)*x*x := by grind
/-- Two independently evolved mesh means with a shared even-order error:
Richardson's combination only compares the readings; it is not a new clock. -/
theorem cancel_order_two (s a e f h : Rat) :
    (4*(s+(h/2)^2*a+f)-(s+h^2*a+e))/3=s+(4*f-e)/3 := by grind
end LQG.Canonical.CubicDustMidpointParity
