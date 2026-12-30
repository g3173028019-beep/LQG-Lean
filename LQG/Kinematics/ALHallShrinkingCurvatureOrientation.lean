import LQG.Kinematics.WilsonGraphFrame
/-! What survives true common-color Gauss averaging at the
curvature/heat-width crossover of three shrinking smooth Wilson
loops. A midpoint between two SO(3) frames acts by a POSITIVE
oriented-volume factor, not a random handedness choice. -/
namespace LQG.Kinematics.HallCurvatureOrientation
open Lean.Grind
open LQG.Kinematics.PetalOrientation
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def rot (h:Q R)(v:V R):V R:=((h.prod ⟨0,v⟩).prod h.bar).v
def mid (a b:R)(v:V R):V R:=
 ⟨a^2*v.x-a*b*v.y,a*b*v.x+a^2*v.y,v.z⟩
theorem quaternion_midpoint (a b:R)(unit:a^2+b^2=1)(v:V R):
 V.scale (1/2:R) (v.plus (rot ⟨a,⟨0,0,b⟩⟩ v))=mid a b v:=by
 apply V.ext <;> dsimp [mid,rot,Q.prod,Q.bar,V.dot,V.cross,V.plus,V.scale,V.neg] <;>grind
theorem oriented_average (a b:R)(unit:a^2+b^2=1)(x y z:V R):
 V.vol (mid a b x) (mid a b y) (mid a b z)=a^2*V.vol x y z:=by
 have h:=congrArg (fun t:R=>a^2*t) unit
 dsimp [V.vol,V.dot,V.cross,mid];grind
/-- Exact non-Abelian physical Wilson word difference, BEFORE any
shrinking-loop or state limit. -/
theorem ordered_probe (p q r:Q R):
 ((p.prod q).prod r).tr-((p.prod r).prod q).tr= -4*V.vol p.v q.v r.v:=by
 dsimp [Q.prod,Q.tr,V.cross,V.dot,V.plus,V.scale,V.vol];grind
theorem scaled_wilson (p q r:Q R)(x y z:V R)(t:R)
 (a:p.v=V.scale (t/2) x)(b:q.v=V.scale (t/2) y)(c:r.v=V.scale (t/2) z):
 -2*(((p.prod q).prod r).tr-((p.prod r).prod q).tr)=t^3*V.vol x y z:=by
 rw [ordered_probe,a,b,c];dsimp [V.vol,V.dot,V.cross,V.scale];grind
/-- Two independent samples from a tilted color law; the covariance
of comonotone real angle tests is nonnegative pointwise. -/
theorem frame_covariance (x y f g:R)(mon:(0≤x-y ∧ 0≤f-g) ∨ (x≤y ∧ f≤g)):
 0≤(x-y)*(f-g):=by
 rcases mon with h|h
 · exact OrderedRing.mul_nonneg h.1 h.2
 · have k:=OrderedRing.mul_nonneg (show 0≤y-x by grind) (show 0≤g-f by grind);grind
theorem midpoint_weight (a b c d:R)(unit:a^2+b^2+c^2+d^2=1):
 4*a^2=1+(4*a^2-1) ∧ a^2=1-b^2-c^2-d^2:=by grind
#print axioms quaternion_midpoint
#print axioms oriented_average
#print axioms ordered_probe
#print axioms scaled_wilson
end LQG.Kinematics.HallCurvatureOrientation
