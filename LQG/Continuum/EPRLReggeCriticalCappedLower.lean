import Init.Grind
namespace LQG.Continuum.EPRLReggeCriticalCappedLower

/-- For B=P/sqrt(T), a common internal area h=vP consumes v B units. -/
theorem hingeSource (v B : Rat) : (v*B)*B=v*(B^2) := by grind

theorem capRadialDefect (t h a c : Rat) :
  (t*a <= h ∧ t*c <= h) → (t*a+t*c <= h+h) := by grind

theorem logBandMargins (e : Rat) : e+(1-2*e)+e=1 := by grind

/-- The two real light rapidity widths in the large-area chart. -/
theorem splitDet (a b v : Rat) :
  (a+b)*(v+b)-b^2=a*b+v*(a+b) := by grind

theorem fourAreaFactors (a b c d v : Rat) :
  (a*v)*(b*v)*(c*v)*(d*v)=a*b*c*d*v^4 := by grind

end LQG.Continuum.EPRLReggeCriticalCappedLower
