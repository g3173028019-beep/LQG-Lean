import LQG.Geometry.HaarTangentGeometry
namespace LQG.Geometry.PolyhedralMetricReconstruction
open Lean.Grind LQG.Geometry.HaarTangentGeometry
variable {R:Type} [CommRing R]
theorem opposite (a b c d:V R) (h:plus a b=times (-1) (plus c d)):2*(dot a b-dot c d)=norm c+norm d-norm a-norm b:=by
 have t:=congrArg (fun v:V R=>norm v) h
 simp only [plus,times,norm,dot] at t ⊢;grind
theorem tetra (a b c:R):let x:=4*(b+c);let y:=4*(a+c);let z:=4*(a+b);y+z-x=8*a ∧ z+x-y=8*b ∧ x+y-z=8*c ∧ 2*(x*y+y*z+z*x)-x^2-y^2-z^2=64*(a*b+b*c+c*a):=by grind
def top:V Int:=⟨0,0,6⟩
def sideA:V Int:=⟨0,-3,0⟩
def sideB:V Int:=⟨-4,0,0⟩
theorem measured : plus (plus sideA sideB) (⟨4,3,0⟩:V Int)=⟨0,0,0⟩ ∧ norm (cross top sideA)=324 ∧ norm (cross sideA sideB)=144 ∧ dot top (cross sideA sideB)= -72:=by decide +kernel
theorem no_common_scale (x:R) (h:324*x=9) (v:144*x=1):(27:R)=0:=by
 have t:=congrArg (fun k:R=>4*k) h;have u:=congrArg (fun k:R=>9*k) v;grind
#print axioms opposite
#print axioms measured
#print axioms no_common_scale
end LQG.Geometry.PolyhedralMetricReconstruction
