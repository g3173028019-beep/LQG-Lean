import Std
namespace LQG.Canonical.SharpFluxWilsonUncertainty
open Lean.Grind Std
abbrev V := Int×Int
def touchesX (v:V):Bool:=decide (v.1>0)
def touchesY (v:V):Bool:=decide (v.2>0)
theorem triangle : touchesX (1,1)=true ∧ touchesY (1,1)=true ∧ touchesX (2,0)=true ∧ touchesY (2,0)=false := by decide +kernel
variable {R:Type} [Field R]
theorem matrixDistance (a b c d:R)(h:a^2+b^2+c^2+d^2=1):(a-1)^2+b^2+c^2+d^2=2*(1-a) := by grind
theorem eigenchord (s:R):(2*s^2)^2=2*(1-(1-2*s^4)) := by grind
theorem commTrace (a b:R)(h:a^2+b^2=1):(a^2)^2+(a*b)^2-(b*b)^2+(b*a)^2=1-2*b^4 := by
 calc
  _=(a^2+b^2)^2-2*b^4 := by grind
  _=_ := by rw [h]; grind
#print axioms matrixDistance
#print axioms commTrace
end LQG.Canonical.SharpFluxWilsonUncertainty
