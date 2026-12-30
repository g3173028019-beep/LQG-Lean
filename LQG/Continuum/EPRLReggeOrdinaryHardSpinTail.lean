import Init.Grind
namespace LQG.Continuum.EPRLReggeOrdinaryHardSpinTail

/-- The true adjacent outer small-face directions are never parallel. -/
theorem projectedDeterminants :
  (1*(1/3)-(1/4)*(-1):Rat)=7/12 ∧
  ((-1)*(2/3)-(1/3)*(-1):Rat)= -1/3 ∧
  ((-1)*(3/4)-(2/3)*1:Rat)= -17/12 ∧
  (1*(1/4)-(3/4)*1:Rat)= -1/2 := by decide +kernel

theorem harmonicPair (a b x t : Rat) (ht : t*(a+b)=a*b) :
    (x+t)*(a+b)=x*(a+b)+a*b := by grind

theorem hardTailSquared (p q r s x : Rat) :
    (x+p)*(x+q)*(x+r)*(x+s) =
      x^4 + (p+q+r+s)*x^3 +
      (p*q+p*r+p*s+q*r+q*s+r*s)*x^2 +
      (p*q*r+p*q*s+p*r*s+q*r*s)*x+p*q*r*s := by grind

theorem maximumOuter : (5/8:Rat)^2=(1+(3/4:Rat)^2)/4 := by decide +kernel

end LQG.Continuum.EPRLReggeOrdinaryHardSpinTail
