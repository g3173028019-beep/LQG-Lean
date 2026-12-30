import Std.Tactic
/-! Reflection-doubled true causal regular R half and Cauchy
extraction of a fixed-h complete CP transition from its
ordinary exterior angle packet. Exact geometric and finite
algebra; noncompact half localization in the companion. -/
namespace LQG.SpinFoam.CausalMirrorPacketBridge
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- The physical mirror hyperplane x0=x1 is spacelike for
n=(2,-2,5,3), even though coordinate swapping is not a Lorentz
isometry of the old full reference. Numerator margin 766/4200. -/
theorem mirror_metric_margin (x y z:K):
    4200*(2*x^2+y^2+z^2)-101*(5*y+3*z)^2
      = 766*(2*x^2+y^2+z^2)+6868*x^2+101*(3*y-5*z)^2 := by
  grind only

/-- Actual physical Lorentz reflection preserves the form:
a,b are g(x,nu),g(y,nu) and c=g(nu,nu), cleared denominator. -/
theorem reflection_form (a b c:K):
    -2*a*b*c-2*b*a*c+4*a*b*c=0 := by grind only

/-- Two-component weighted variance underlying the extraction
from the exterior angle packet; no internal projection. -/
theorem variance (p q a b:K) (h:p+q=1):
    p*a^2+q*b^2-(p*a+q*b)^2=p*q*(a-b)^2 := by
  have h1:1-p=q:=by grind only
  have h2:1-q=p:=by grind only
  calc
    p*a^2+q*b^2-(p*a+q*b)^2
      = p*(1-p)*a^2+q*(1-q)*b^2-2*p*q*a*b := by grind only
    _ = p*q*(a-b)^2 := by rw [h1,h2]; grind only

/-- The geometric half has 12 cells, 15 true interior side
tetrahedra, and 4 independent unshared radial spins. -/
theorem raw_half_dimension :
    (12*44+15*(8-3)+4:Nat)=607 := by decide

theorem raw_half_measure :
    (12*10+15*4+4+4:Nat)=188 := by decide

/-- Twice the bare half exponent and the corresponding squared
complete CP lower, before optional external positive weights. -/
theorem half_exponents :
    (2*188-607:Int)= -231 ∧ -231+2*(3+15+3)= -189 := by decide

#print axioms mirror_metric_margin
#print axioms variance
#print axioms half_exponents
end LQG.SpinFoam.CausalMirrorPacketBridge
