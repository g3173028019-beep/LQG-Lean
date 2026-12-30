import LQG.Kinematics.WilsonGraphFrame
/-! An embedded real algebraic circle with exactly zero oriented
area in ALL planes. Unlike retracing a path, it remains an actual
independent Haar loop, and can carry a genuine transverse triad
probe in any prescribed normal direction. -/
namespace LQG.Kinematics.NullAreaTriadProbe
open Lean.Grind
open LQG.Kinematics.PetalOrientation
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def curve (x y:R):V R:=⟨x-1,2*x*y,(4*x^2-1)*y⟩
def tangent (x y:R):V R:=⟨-y,2*(x^2-y^2),x*(4*x^2-1)-8*x*y^2⟩
theorem inverse_map (x y:R):
 (curve x y).x+1=x ∧ 2*x*(curve x y).y-(curve x y).z=y:=by
 dsimp [curve];grind
theorem embed (x y p q:R)(h:curve x y=curve p q):x=p ∧ y=q:=by
 have a:=congrArg V.x h
 have b:=congrArg V.y h
 have c:=congrArg V.z h
 dsimp [curve] at *;grind
theorem immersed (x y:R)(unit:x^2+y^2=1):tangent x y≠V.zero:=by
 intro h
 have a:=congrArg V.x h;have b:=congrArg V.y h
 dsimp [V.zero,tangent] at *;grind
def cos2 (x:R):R:=2*x^2-1
def cos3 (x:R):R:=4*x^3-3*x
def cos4 (x:R):R:=8*x^4-8*x^2+1
def sin5 (x y:R):R:=(16*x^4-12*x^2+1)*y
/-- Coordinatewise Γ×Γ' has no zero Fourier coefficient. The three
right-hand sides are the derivatives of explicit periodic primitives
listed in the accompanying note; x=cos t, y=sin t. -/
theorem no_zero_mode (x y:R)(unit:x^2+y^2=1):
 (curve x y).cross (tangent x y)=
 ⟨(sin5 x y-5*y)/2, -2*cos2 x-cos4 x+3*cos3 x,
    cos3 x/2+3*x/2-2*cos2 x⟩:=by
 apply V.ext <;> dsimp [curve,tangent,V.cross,cos2,cos3,cos4,sin5] <;>grind
/-- One cannot have a nonzero normal orthogonal to the whole loop:
these three actual circular parameter values already span space. -/
theorem all_directions (u:V R)
 (p:u.dot (curve (-1:R) 0)=0)(q:u.dot (curve 0 (1:R))=0)
 (r:u.dot (curve (3/5:R) (4/5:R))=0):u=V.zero:=by
 dsimp [curve,V.dot] at *
 apply V.ext <;> dsimp [V.zero] <;>grind
#print axioms embed
#print axioms immersed
#print axioms no_zero_mode
#print axioms all_directions
end LQG.Kinematics.NullAreaTriadProbe
