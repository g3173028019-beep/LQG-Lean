import Lean

/-! True finite angular filter identities and the continuum coherent-kernel
algebra for signed AB twist / shared old-area fluctuation ports. -/
namespace LQG.Geometry.QSDGowdyPhysicalFluctuationKernel
open Lean.Grind

/-- Four real triangle ports per cube (two positive x and two positive y
half-faces). This choice retains the trace-free Gowdy velocity mode and
gives one unit of quadratic variation per cube. -/
theorem polarizationWeights :
    (1/2:Rat)+(1/2)-(1/2)-(1/2)=0 ∧
    (1/2:Rat)^2+(1/2:Rat)^2+(-(1/2:Rat))^2+(-(1/2:Rat))^2=1 := by
  decide +kernel

/-- Cos^(4n)(x/2) beta moments. Here m is E[sin²(x/2)] and p is
E[sin²(x/2)cos²(x/2)]; equations are written without division. -/
theorem angularMoments (n m p : Rat)
    (hm : 2*(2*n+1)*m=1) (hp : 4*(2*n+1)*(2*n+2)*p=4*n+1) :
    (2*n+1)*(1-2*m)=2*n ∧
    (2*n+1)*(2*n+2)*(4*p)=4*n+1 := by
  constructor <;> grind

/-- Exact excess of the finite-filter variance product over the
squared half commutator numerator, with all denominators cleared. -/
theorem finiteUncertainty (n : Rat) :
    n^2*((4*n+1)*(2*n+1)-(2*n+2)*(4*n-1))=3*n^2 := by grind

/-- Weyl-center phases in the complete overlap; bra (a,b), ket (c,d).
The sign is measurable by a three-state interference loop. -/
theorem midpointPhase (a b c d : Rat) :
    (d-b)*(a+c)/2+(a*b-c*d)/2=(a*d-b*c)/2 := by grind

def sympl (a b c d : Rat) := a*d-b*c
def metric2 (a b c d : Rat) := (a-c)^2/4+(b-d)^2

theorem complexWidth (a b c d : Rat) :
    metric2 a b c d/2=(a-c)^2/8+(b-d)^2/2 := by
  simp only [metric2]
  grind

theorem centralCocycle (a b c d e f : Rat) :
    sympl a b c d+sympl (a+c) (b+d) e f =
    sympl c d e f+sympl a b (c+e) (d+f) := by
  simp only [sympl]
  grind

theorem triangleArea (a b c d e f : Rat) :
    sympl a b c d+sympl c d e f+sympl e f a b =
    sympl (c-a) (d-b) (e-a) (f-b) := by
  simp only [sympl]
  grind

theorem rankWavenumber (a : Rat) :
    ((1/2)+a)*((1/2)-a)+(a^2-1/4)=0 := by grind

/-- The scaled conjugate variances have product 1/4 for the same
normalized real test in the limit, not two independent classical noises. -/
theorem minimalPair (q p : Rat) (hq : q=1) (hp : 4*p=1) :
    q*p=1/4 := by grind

end LQG.Geometry.QSDGowdyPhysicalFluctuationKernel
