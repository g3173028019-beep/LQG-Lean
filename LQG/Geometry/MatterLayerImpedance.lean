import Std
namespace LQG.Geometry.MatterLayerImpedance
open Lean.Grind
variable {R : Type} [CommRing R]
theorem square (u:R): (6+2*u)^2-(u-6)^2=3*u*(12+u):=by grind
theorem decaying_mode (a b r:R)(h:b*(r*r+1)+2*a*r=0): (a+b*r)^2=a^2-b^2:=by
 have hm:=congrArg (fun z:R=>b*z) h
 grind
theorem face_mass (a b c d:R): 8*((a^2+b^2+c^2+d^2)+(a+b+c+d)^2)-5*((a^2+b^2+c^2)+(a+b+c)^2)=4*(2*d+a+b+c)^2+((a-b)^2+(b-c)^2+(c-a)^2):=by grind
#print axioms face_mass
end LQG.Geometry.MatterLayerImpedance
