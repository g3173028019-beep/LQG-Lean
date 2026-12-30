namespace LQG.Geometry.QSDScalarArcHaar
open Lean.Grind
variable {R : Type} [CommRing R]
def traceChar (x : R) := 2*x
theorem normalized (x : R) : (1+traceChar x)^2+(1-traceChar x)^2=2+8*x^2 := by dsimp [traceChar]; grind
theorem interference (x : R) : x*((1+traceChar x)^2-(1-traceChar x)^2)=8*x^2 := by dsimp [traceChar]; grind
theorem radial_null (s a b c u v w : R) : s*(a*u+b*v+c*w)+s*(a*(-u)+b*(-v)+c*(-w))=0 := by grind
#print axioms radial_null
end LQG.Geometry.QSDScalarArcHaar
