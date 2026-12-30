import LQG.Kinematics.ALTwoLoopFluxHeat
/-! True SU(2) electric calculus on the physically different
Betti-two graph cores. A shared primal theta segment drives
correlated holonomy noise; on a barbell the separating tree path
instead rotates the relative conjugacy frame. Tree-gauge-fixing
does not discard its measured electric Casimir. -/
namespace LQG.Kinematics.RankTwoElectric
open Lean.Grind
open LQG.Kinematics.PetalOrientation
open LQG.Kinematics.HandleFluxHeat
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def gen (v:V R):Q R:=⟨0,V.scale (1/2:R) v⟩
/-- Actual derivative of v↦exp(nt/2)v exp(−nt/2) in the quaternion
carrier. It is the infinitesimal action on the transported far loop. -/
theorem rotor (n:V R)(v:Q R):
 ((gen n).prod v).s-(v.prod (gen n)).s=0 ∧
 ((gen n).prod v).v.plus ((v.prod (gen n)).v.neg)=n.cross v.v:=by
 constructor
 · dsimp [gen,Q.prod,V.dot,V.scale];grind
 · apply V.ext <;>dsimp [gen,Q.prod,V.scale,V.cross,V.neg,V.plus] <;>grind
theorem bridge_readout (u v:Spin R)(n:V R):
 -(u.val.v.dot (n.cross v.val.v))=n.dot (u.val.v.cross v.val.v):=by dsimp [V.dot,V.cross];grind
theorem bridge_casimir (u v:Spin R):
 (u.val.v.cross v.val.v).dot (u.val.v.cross v.val.v)=
 del u.val.s v.val.s (qmix u v).s:=by rw [actual_delta];rfl
/-- Either orientation of the reduced second loop leaves the
commuting deficit unchanged: uv versus uv⁻¹ has z↔2xy−z. -/
theorem exchanged (x y z:R):del x y (2*x*y-z)=del x y z:=by dsimp [del];grind
def shared (x y z:R):R:=(z-x*y)/4
theorem theta_current (a b c x y z:R):
 (a+c)*diagX x*dx x y z+c*shared x y z*dx y x z+a*offXZ x y z*dz x y z=
 -((a+c)*x/2)*del x y z ∧
 c*shared x y z*dx x y z+(b+c)*diagX y*dx y x z+b*offXZ y x z*dz x y z=
 -((b+c)*y/2)*del x y z ∧
 a*offXZ x y z*dx x y z+b*offXZ y x z*dx y x z+((a+b)*(1-z^2)/4)*dz x y z=
 -((a+b)*z/2)*del x y z:=by
 dsimp [diagX,shared,offXZ,dx,dz,del];constructor;·grind
 constructor <;>grind
theorem barbell_current (c x y z:R):
 c*del x y z*dz x y z= -del x y z*(2*c*(z-x*y)):=by dsimp [dz];grind
/-- Upper sheet of a true theta graph, p=sinθ, q=sinφ. For lower
sheet use q↦−q with the corresponding orientation of the normal. -/
theorem theta_sheet (a b c x y p q z zx zy:R)(hp:x^2+p^2=1)(hq:y^2+q^2=1)
 (hz:z=x*y+p*q)(hx:p*zx=p*y-x*q)(hy:q*zy=q*x-y*p):
 p*q*((a+b)*z-(a+c)*x*zx-(b+c)*y*zy)=a*q^2+b*p^2+c*(x*q-y*p)^2:=by grind
theorem barbell_sheet (a b c x y p q z zx zy:R)(hp:x^2+p^2=1)(hq:y^2+q^2=1)
 (hz:z=x*y+p*q)(hx:p*zx=p*y-x*q)(hy:q*zy=q*x-y*p):
 p*q*((a+b)*z+4*c*(z-x*y)-a*x*zx-b*y*zy)=a*q^2+b*p^2+4*c*p^2*q^2:=by grind
/-- All Fourier components of the barbell flat contact. cosA and cosB
are cos(2θ), cos(2φ); their product creates the TWO distinct mixed
Wilson probes invisible to the separate classes. -/
theorem barbell_fourier (a b c p q ca cb:R)(A:ca=1-2*p^2)(B:cb=1-2*q^2):
 2*(a*q^2+b*p^2+4*c*p^2*q^2)=a+b+2*c-(b+2*c)*ca-(a+2*c)*cb+2*c*ca*cb:=by grind
theorem theta_adjoints (a b c du dv dw:R)(tot:a+b+c≠0)
 (u:(a+b+c)*du=a+c)(v:(a+b+c)*dv=b+c)(w:(a+b+c)*dw=a+b):
 du+dv+dw=2 ∧ 1-du=b/(a+b+c) ∧ 1-dv=a/(a+b+c) ∧ 1-dw=c/(a+b+c):=by grind
theorem barbell_adjoints (a b c du dv dw:R)(tot:a+b+2*c≠0)
 (u:(a+b+2*c)*du=a)(v:(a+b+2*c)*dv=b)(w:(a+b+2*c)*(dw-1)=c):
 du+dv+2*(dw-1)=1 ∧ dw-1=c/(a+b+2*c):=by grind
#print axioms rotor
#print axioms bridge_casimir
#print axioms theta_current
#print axioms theta_sheet
#print axioms barbell_sheet
#print axioms barbell_fourier
end LQG.Kinematics.RankTwoElectric
