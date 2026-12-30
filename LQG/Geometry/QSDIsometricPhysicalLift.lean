namespace LQG.Geometry.QSDIsometricPhysicalLift
open Lean.Grind
variable {R:Type} [CommRing R]
theorem completion (src dyn spare scale : R) (h : spare=scale-src-dyn) :
 src+dyn+spare=scale := by rw [h];grind
theorem neighbour_success (mv mw pv pw : R) (h : mv*pv=1) (k:mw*pw=1) :
 (mv*mw)*(pv*pw)=1 := by grind
theorem same_onecell (a b:R) : a+b=b+a := by grind
theorem paired_reading (a b:R) : (a-b)^2+(b-a)^2 = 2*(a-b)^2 := by grind
#print axioms completion
#print axioms paired_reading
end LQG.Geometry.QSDIsometricPhysicalLift
