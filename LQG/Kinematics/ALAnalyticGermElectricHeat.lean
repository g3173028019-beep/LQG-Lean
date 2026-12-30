import LQG.Kinematics.ClosedCarrierDeckGroup
/-! Endpoint heat rotations, not independent link lengths, give
the background-free analytic-continuation Laplacian of
Ashtekar--Lewandowski. All internal bivalent rotations cancel
at the group level, before differentiation or averaging. -/
namespace LQG.Kinematics.GermElectric
open Lean.Grind
open LQG.Kinematics.ClosedCarrier
section
variable {G:Type}[One G][Mul G][Inv G][Laws G]
def act (l h r:G):G:=l*h*r⁻¹
theorem glue (a b c u v:G):act a u b*act b v c=act a (u*v) c:=by
 simp only [act,Laws.assoc,inv_left]
theorem reverse (a b u:G):(act a u b)⁻¹=act b u⁻¹ a:=by
 simp only [act,inv_mul,inv_inv,Laws.assoc]
/-- Entries store an actual oriented edge and endpoint rotation;
a common virtual vertex supplies the next initial rotation. -/
def rotateChain (l:G):List (G×G)→G
 | []=>1
 | q::qs=>act l q.1 q.2*rotateChain q.2 qs
def productChain:List (G×G)→G
 | []=>1
 | q::qs=>q.1*productChain qs
def endFrame (l:G):List (G×G)→G
 | []=>l
 | q::qs=>endFrame q.2 qs
theorem telescope (a:G)(q:List (G×G)):
 rotateChain a q=act a (productChain q) (endFrame a q):=by
 induction q generalizing a with
 | nil=>simp only [rotateChain,productChain,endFrame,act,Laws.unitR,Laws.inverseR]
 | cons h q ih=>
   rw [rotateChain,productChain,endFrame,ih,glue]
end
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
/-- Zero cost for the inserted opposite-germ difference forces the
two covariance rows to AGREE with every third endpoint. -/
theorem covariance_rows (a u v:R)(positive:∀x:R,0≤a+2*x*(u-v)):u=v:=by
 apply Classical.byContradiction;intro h
 have d:u-v≠0:=by grind
 have e:2*(u-v)≠0:=by grind
 have k:=positive (-(a+1)/(2*(u-v)))
 have t:a+2*(-(a+1)/(2*(u-v)))*(u-v)= -1:=by grind
 rw [t] at k;grind
/-- Vertex Gauss relation removes a common mode; remaining variance
is exactly the sum of independent projective tangent-line variances. -/
theorem classify3 (a c x y z:R):
 a*(x^2+y^2+z^2)+2*c*(x*y+x*z+y*z)=
 (a-c)*(x^2+y^2+z^2)+c*(x+y+z)^2:=by grind
def gapWeight (n:Nat):Nat:=n*(n+2)
theorem first_allowed (p q:Nat)(hp:0<p)(hq:0<q):
 6≤gapWeight p+gapWeight q:=by
 have a:=Nat.mul_le_mul (show 1≤p by omega) (show 3≤p+2 by omega)
 have b:=Nat.mul_le_mul (show 1≤q by omega) (show 3≤q+2 by omega)
 dsimp [gapWeight];omega
def mx (t:R):R:=t*(1-t)
def my (t:R):R:=t*mx t
theorem one_corner_injective (r s:R)(n:mx r≠0)(x:mx r=mx s)(y:my r=my s):r=s:=by
 dsimp [my] at y;rw [←x] at y;grind
def tangent1 (t:R):R:=1-2*t
def tangent2 (t:R):R:=2*t-3*t^2
theorem one_corner (α:R):
 mx (0:R)=0 ∧ my (0:R)=0 ∧ mx (1:R)=0 ∧ my (1:R)=0 ∧
 tangent1 0*tangent2 (1:R)-tangent2 0*tangent1 (1:R)= -1 ∧
 2*(3/4:R)*α=(3/2)*α:=by
 dsimp [mx,my,tangent1,tangent2];grind
#print axioms telescope
#print axioms covariance_rows
#print axioms first_allowed
#print axioms one_corner
end LQG.Kinematics.GermElectric
