import Std
namespace LQG.SpinFoam.IntertwinerShapeRatio
open Lean.Grind Std
variable {K : Type} [Field K]
def bracket (p q : K×K) : K := p.1*q.2-p.2*q.1
theorem pluecker (a b c d : K×K) : bracket a b*bracket c d-bracket a c*bracket b d+bracket a d*bracket b c=0 := by
  unfold bracket; grind only
theorem equalNodeDegrees (a b c d e f : Int) (h0 : a+b+c=0) (h1 : a+d+e=0) (h2 : b+d+f=0) (h3 : c+e+f=0) : d=c ∧ e=b ∧ f=a ∧ a+b+c=0 := by omega
#print axioms pluecker
#print axioms equalNodeDegrees
end LQG.SpinFoam.IntertwinerShapeRatio
