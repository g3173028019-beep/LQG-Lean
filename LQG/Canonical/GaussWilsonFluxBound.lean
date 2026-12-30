import Std
namespace LQG.Canonical.GaussWilsonFluxBound
open Lean.Grind Std
variable {R:Type} [Field R]
def slope (a b d u v w:R):R:=(1-v)*a+w*b-u*d
theorem twirl (a b d u v w:R):slope a b d u v w+slope a b d u (-v) (-w)+slope a b d (-u) v (-w)+slope a b d (-u) (-v) w=4*a := by unfold slope; grind
theorem varianceBudget (a b c d:R)(h:a^2+b^2+c^2+d^2=1):b^2+c^2+d^2=1-a^2 := by grind
theorem tradeoff (m r:R):4*r*(1-m^2)-3*m^2=4*r-(3+4*r)*m^2 := by grind
#print axioms twirl
#print axioms varianceBudget
end LQG.Canonical.GaussWilsonFluxBound
