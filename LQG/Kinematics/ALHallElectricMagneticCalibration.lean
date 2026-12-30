import LQG.Kinematics.WilsonPetalOrientation
/-! On the contracted real-centered Hall packet the magnetic means of
two residual SU(2) frames and the electric double grasps complement
one another. These exact polarization identities retain handedness
and hold before integrating over frames or matter polarizations. -/
namespace LQG.Kinematics.HallWardGrasps
open Lean.Grind
open LQG.Kinematics.PetalOrientation
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def sep (u v:V R):V R:=V.scale (1/2:R) (u.plus v.neg)
def avg (u v:V R):V R:=V.scale (1/2:R) (u.plus v)
theorem actual_trace_gram (p q:Q R):
 p.tr*q.tr-2*(p.prod q).tr=4*p.v.dot q.v:=by dsimp [Q.tr,Q.prod];grind
theorem pair (p q r s:V R):
 (avg p q).dot (avg r s)+(sep p q).dot (sep r s)=(p.dot r+q.dot s)/2:=by
 dsimp [avg,sep,V.dot,V.plus,V.scale,V.neg];grind
theorem triple (a b c p q r:V R):
 V.vol (avg a p) (avg b q) (avg c r)+
 V.vol (sep a p) (sep b q) (avg c r)+
 V.vol (sep a p) (avg b q) (sep c r)+
 V.vol (avg a p) (sep b q) (sep c r)=
 (V.vol a b c+V.vol p q r)/2:=by
 dsimp [avg,sep,V.vol,V.cross,V.dot,V.plus,V.scale,V.neg];grind
/-- The dimension-three contact is present in BOTH readings when
the two insertions hit the same loop, and cancels with the actual
a² scaling, rather than an ad hoc constant subtraction. -/
theorem one_flux_contact (a m d:R)(h:a≠0):
 (m+3*a)-a^2*(3/a-d/a^2)=m+d:=by grind
#print axioms actual_trace_gram
#print axioms pair
#print axioms triple
#print axioms one_flux_contact
end LQG.Kinematics.HallWardGrasps
