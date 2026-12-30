import LQG.Kinematics.ALTorusCentralHolonomy
/-! Rank defect of a REAL cubical BF face system. For m loop holonomies,
the six/three/fewer face words are pairwise commutators, not independent
Haar variables. The curvature Hessian on the perpendicular components is
the complete-graph wedge form x_i y_j − x_j y_i. Its minors determine the
physical limiting angular density for T³, and the logarithmic singularity
at a simultaneous central quadruple for T⁴. -/
namespace LQG.Kinematics.CubicalBF
open Lean.Grind
open LQG.Kinematics.PetalOrientation
open LQG.Kinematics.TorusFlat (trace_defect word size)
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
/-- Actual two-edge curvature in coordinates with the first edge along
the z axis; cuts out two transverse magnetic components. -/
theorem pivot_face (g h:Spin R)(hx:g.val.v.x=0)(hy:g.val.v.y=0):
 2-(word g h).tr=4*g.val.v.z^2*(h.val.v.x^2+h.val.v.y^2):=by
 rw [trace_defect];dsimp [size,V.dot,V.cross];grind
/-- Expansion on an entire positive-measure central chart: the third,
quartic term cannot simply be discarded on the t^(1/4) core. -/
theorem all_terms (g h:Spin R):
 2-(word g h).tr=4*((g.val.v.z*h.val.v.x-h.val.v.z*g.val.v.x)^2+
 (g.val.v.z*h.val.v.y-h.val.v.z*g.val.v.y)^2+
 (g.val.v.x*h.val.v.y-g.val.v.y*h.val.v.x)^2):=by
 rw [trace_defect];dsimp [size,V.dot,V.cross];grind
def discr (A B C x y z:R):R:=A*B*x^2+A*C*y^2+B*C*z^2
def a (A C x z:R):R:=A*x^2+C*z^2
def b (C y z:R):R:= -C*y*z
def d (B C x y:R):R:=B*x^2+C*y^2
theorem weighted_form (A B C x y z v w:R):
 A*(x*v)^2+B*(x*w)^2+C*(y*w-z*v)^2=
 a A C x z*v^2+2*b C y z*v*w+d B C x y*w^2:=by
 dsimp [a,b,d];grind
theorem T3_minor (A B C x y z:R):
 a A C x z*d B C x y-(b C y z)^2=x^2*discr A B C x y z:=by dsimp [a,b,d,discr];grind
def det3 (a b c d e f:R):R:=a*d*f+2*b*c*e-a*e*e-d*c*c-f*b*b
def norm4 (x y z w:R):R:=x^2+y^2+z^2+w^2
theorem T4_full_form (x y z w u v l:R):
 (x*u)^2+(x*v)^2+(x*l)^2+(y*v-z*u)^2+(y*l-w*u)^2+(z*l-w*v)^2=
 norm4 x y z w*(u^2+v^2+l^2)-(y*u+z*v+w*l)^2:=by dsimp [norm4];grind
theorem T4_minor (x y z w:R):
 let L:=norm4 x y z w
 det3 (L-y^2) (-y*z) (-y*w) (L-z^2) (-z*w) (L-w^2)=x^2*L^2:=by dsimp [det3,norm4];grind
/-- Three equal heat times in the spatial chart do not make the
normal determinant constant on the flat-connection torus. For one
changed face the sign of the physical Wilson bias is fixed. -/
theorem face_bias (p u v w:R):
 (w-u)*((p*(w+v)+u)-(p*(u+v)+w))=(p-1)*(w-u)^2:=by grind
theorem higher_face_bias (p u v w:R)(hp:1<p)(diff:u≠w)
 (good:0<p*(u+v)+w)(other:0<p*(w+v)+u):
 0<(w-u)*(1/(p*(u+v)+w)-1/(p*(w+v)+u)):=by
 let A:R:=p*(u+v)+w;let B:R:=p*(w+v)+u
 have ha:0<A:=good;have hb:0<B:=other
 have ha':A*(1/A)=1:=by grind
 have hb':B*(1/B)=1:=by grind
 have id:(w-u)*(B-A)=(p-1)*(w-u)^2:=face_bias ..
 have hh:0<(w-u)^2:=by
  by_cases h:0<w-u
  · have e:=OrderedRing.mul_pos h h;grind
  · have e:=OrderedRing.mul_pos (show 0<u-w by grind) (show 0<u-w by grind);grind
 have h':=OrderedRing.mul_pos (show 0<p-1 by grind) hh
 have pAB:=OrderedRing.mul_pos ha hb
 have fraction:(1/A-1/B)*(A*B)=B-A:=calc
  _=(A*(1/A))*B-(B*(1/B))*A:=by grind
  _=B-A:=by rw [ha',hb'];grind
 have certificate:((w-u)*(1/A-1/B))*(A*B)=(p-1)*(w-u)^2:=calc
  _=(w-u)*((1/A-1/B)*(A*B)):=by grind
  _=_:=by rw [fraction];exact id
 change 0<(w-u)*(1/A-1/B)
 apply Classical.byContradiction;intro h
 have non:=OrderedRing.mul_nonneg (show 0≤A*B by grind) (show 0≤ -((w-u)*(1/A-1/B)) by grind)
 grind
#print axioms all_terms
#print axioms T3_minor
#print axioms T4_minor
#print axioms higher_face_bias
end LQG.Kinematics.CubicalBF
