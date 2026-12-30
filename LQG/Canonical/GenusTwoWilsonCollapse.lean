import Std
namespace LQG.Canonical.GenusTwoWilsonCollapse
open Lean.Grind Std
variable {R:Type} [Field R]
def up2 (d j:R):R := (j+1)*(d-1-j)
def dn2 (d j:R):R := j*(d-j)
theorem casimir (d j:R):(2*j-(d-1))^2+2*(up2 d j+dn2 d j)=d^2-1 := by unfold up2 dn2; grind
theorem lieRow (d j:R):dn2 d j-up2 d j=2*j-(d-1) := by unfold up2 dn2; grind
theorem twist (m:R):((m+1)^2-1)-(m^2-1)=2*m+1 := by grind
theorem oscillator (c j s:R):2*s*(c*(j+1)-c*j)=2*c*s := by grind
theorem pole (a b c:R)(h:a^2+b^2=1):a^2-(1-b^2)+c=c := by grind
#print axioms casimir
#print axioms lieRow
end LQG.Canonical.GenusTwoWilsonCollapse
