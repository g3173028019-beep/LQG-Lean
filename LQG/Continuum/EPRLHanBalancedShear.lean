import Init.Grind
import LQG.Continuum.ReggeEPRLPhysicalEdgeEquation

/-! Curvature readout of three legitimate transverse-spin regulator choices
at the actual Schwarzschild edge-star Regge saddle, including relative signs. -/
namespace LQG.Continuum.EPRLHanBalancedShear

def pReduced : Rat := 11183/648
def pGram : Rat := 4844480/6561
def qReduced : Rat := 19645/5184
def qGram : Rat := 2224768/2187
def pSq := pGram*pReduced^2
def qSq := qGram*qReduced^2
def ratioSq := pSq/qSq

theorem raw_transport_squared_against_physics :
  pSq=9466378019855/43046721 ∧ qSq=6707780240525/459165024 ∧
  0<pReduced ∧ 0<qReduced ∧ pGram>0 ∧ qGram>0 ∧
  ratioSq=60584819327072/4024668144315 ∧
  (387/100:Rat)^2<ratioSq ∧ ratioSq<(389/100:Rat)^2 := by decide +kernel

/-- The native omitted third face has a nonzero area derivative. It
is neither of the two probe coordinates of the unimodular shear. -/
def frozen (t x y z : Rat) : Rat :=
  -(t/2)^2+(16/9:Rat)^2*(x^2+y^2+z^2)
theorem physical_chart_pivot :
  frozen 0 0 0 (-1) + frozen (-1) 3 5 6 - frozen 1 (-3) (-5) (-7) =
    -1024/27 := by decide +kernel

def normAt (s p q : Rat) := (p+s*q)^2+q^2

theorem signed_even_odd_detector (p q : Rat) :
  normAt 1 p q+normAt (-1) p q-2*normAt 0 p q=2*q^2 ∧
  normAt 1 p q-normAt (-1) p q=4*p*q := by
  unfold normAt
  grind

theorem damping_shift (s p q : Rat) :
  normAt s p q-normAt 0 p q=2*s*p*q+s^2*q^2 := by
  unfold normAt
  grind

theorem transformed_fixed_quadratic (s a b : Rat) :
  (a+s*b-s*b)^2+b^2=a^2+b^2 := by grind

#print axioms raw_transport_squared_against_physics
#print axioms physical_chart_pivot
#print axioms signed_even_odd_detector
end LQG.Continuum.EPRLHanBalancedShear
