namespace LQG.Geometry.CompleteFaceMetricGap
open Lean.Grind
variable {R:Type} [CommRing R]
def wedge (c x:R) : R := c*c-x*x-x
theorem first_two (c:R) : wedge c (-c)=c ∧ wedge c (1-c)=3*c-2 := by
 dsimp [wedge];constructor <;> grind
theorem endpoint (j:R) : wedge (j*(j+1)) (j*j)=2*j^3 := by dsimp [wedge];grind
theorem bound_slack (m:Nat) :
 (m+4)^3=2*((m+4)*(m+6))+(m^3+10*m^2+28*m+16) ∧
 3*((m+4)*(m+6))=2*((m+4)*(m+6))+8+(m^2+10*m+16) := by
 constructor <;> grind
theorem signed_first_link (x:R) : 2*x*(-1)*1= -2*x := by grind
#print axioms first_two
#print axioms bound_slack
end LQG.Geometry.CompleteFaceMetricGap
