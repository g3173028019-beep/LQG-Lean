import LQG.Canonical.ALPlaquetteCurvatureFlux
namespace LQG.Canonical.WilsonAreaPacking
open Lean.Grind Std LQG.Canonical.ALPlaquetteCurvatureFlux
variable {R:Type} [Field R]
def gy (c s:R):Q R:=⟨c,0,s,0⟩
theorem closedCross (h:Q R)(c s:R): (m (m (gy c s) h) (gy c s)).a=(c^2-s^2)*h.a-2*c*s*h.c := by dsimp [m,gy]; grind
theorem centerFlip (h:Q R): (m (m (gy 0 1) h) (gy 0 1)).a= -h.a := by dsimp [m,gy]; grind
theorem chord (c s:R)(u:c^2+s^2=1): ((c^2-s^2)-1)^2+(2*c*s)^2=4*s^2 := by
 have k:=congrArg (fun z:R=>z^2) u
 calc
  _=(c^2+s^2)^2-2*(c^2-s^2)+1 := by grind
  _=_ := by rw [u]; grind
#print axioms closedCross
#print axioms centerFlip
end LQG.Canonical.WilsonAreaPacking
