import LQG.Kinematics.ALTorusCentralHolonomy
/-! Casimir diffusion for two genuine SU(2) cycles. x=tr A/2,
y=tr B/2, z=tr(AB)/2. DEL is the squared commutator curvature.
The rows are actual quaternion flux-gradient contractions, not
independent matrices assumed to have an invariant determinant. -/
namespace LQG.Kinematics.HandleFluxHeat
open Lean.Grind
open LQG.Kinematics.PetalOrientation
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def del (x y z:R):R:=1-x^2-y^2-z^2+2*x*y*z
def qmix (u v:Spin R):Q R:=u.val.prod v.val
theorem actual_delta (u v:Spin R):
 del u.val.s v.val.s (qmix u v).s=LQG.Kinematics.TorusFlat.size u v:=by
 have hu:=u.property;have hv:=v.property
 change u.val.s*u.val.s+u.val.v.dot u.val.v=1 at hu
 change v.val.s*v.val.s+v.val.v.dot v.val.v=1 at hv
 unfold LQG.Kinematics.TorusFlat.size
 rw [V.cross_gram]
 change del u.val.s v.val.s (u.val.s*v.val.s-u.val.v.dot v.val.v)=_
 dsimp [del];grind [V.dot_comm v.val.v u.val.v]
theorem actual_commutator (u v:Spin R):
 (LQG.Kinematics.TorusFlat.word u v).tr=2-4*del u.val.s v.val.s (qmix u v).s:=by
 rw [actual_delta,LQG.Kinematics.TorusFlat.trace_defect]
theorem flux_mixed (u v:Spin R):
 u.val.v.dot (qmix u v).v=v.val.s-u.val.s*(qmix u v).s ∧
 v.val.v.dot (qmix u v).v=u.val.s-v.val.s*(qmix u v).s:=by
 have hu:=u.property;have hv:=v.property
 dsimp [qmix,Q.norm,Q.prod,V.cross,V.dot,V.plus,V.scale] at *
 constructor <;>grind
theorem mix_norm (u v:Spin R):(qmix u v).v.dot (qmix u v).v=1-(qmix u v).s^2:=by
 have h:=Q.norm_prod u.val v.val;rw [u.property,v.property] at h
 change (qmix u v).s*(qmix u v).s+(qmix u v).v.dot (qmix u v).v=1*1 at h
 grind
def diagX (x:R):R:=(1-x^2)/4
def offXZ (x y z:R):R:=(y-x*z)/4
def diagZ (z:R):R:=(1-z^2)/2
def gramDet (x y z:R):R:=
 (diagX x)*(diagX y)*(diagZ z)-(diagX x)*(offXZ y x z)^2-(diagX y)*(offXZ x y z)^2
theorem determinant (x y z:R):64*gramDet x y z=del x y z*(2-x^2-y^2):=by
 dsimp [gramDet,diagX,offXZ,diagZ,del];grind
def dx (x y z:R):R:=2*(y*z-x)
def dz (x y z:R):R:=2*(x*y-z)
theorem normal_current (x y z:R):
 diagX x*dx x y z+offXZ x y z*dz x y z= -(x/2)*del x y z ∧
 diagX y*dx y x z+offXZ y x z*dz x y z= -(y/2)*del x y z ∧
 offXZ x y z*dx x y z+offXZ y x z*dx y x z+diagZ z*dz x y z= -z*del x y z:=by
 dsimp [diagX,offXZ,diagZ,dx,dz,del];constructor;·grind
 constructor <;>grind
/-- The electric generator on DEL is div(Γ∇DEL). In the interior
the logarithmic derivative singularities cancel to a constant drift;
the boundary distribution is not zero. -/
def weighted (x y z:R):R:=(x/2)*dx x y z+(y/2)*dx y x z+z*dz x y z
def energy (x y z:R):R:=
 diagX x*(dx x y z)^2+diagX y*(dx y x z)^2+diagZ z*(dz x y z)^2+
 2*offXZ x y z*dx x y z*dz x y z+2*offXZ y x z*dx y x z*dz x y z
theorem log_drift (x y z:R)(h:del x y z≠0):
 (-2*del x y z-weighted x y z)/(del x y z)-energy x y z/(del x y z)^2= -2:=by
 obtain ⟨a,b,c⟩:=normal_current x y z
 have eq:energy x y z= -del x y z*weighted x y z:=calc
  _=dx x y z*(diagX x*dx x y z+offXZ x y z*dz x y z)+
    dx y x z*(diagX y*dx y x z+offXZ y x z*dz x y z)+
    dz x y z*(offXZ x y z*dx x y z+offXZ y x z*dx y x z+diagZ z*dz x y z):=by
    dsimp [energy];grind
  _=_:=by rw [a,b,c];dsimp [weighted];grind
 rw [eq];grind
/-- On the two commuting sheets z=xy±ab, a=sinθ, b=sinφ,
the flux exiting the Fricke solid times the Jacobian ab is
(a²+b²)/2. Written without square roots, including the limiting edges. -/
theorem sheet_flux (x y a b z zx zy:R)(ha:x^2+a^2=1)(hb:y^2+b^2=1)
 (hz:z=x*y+a*b)(hx:a*zx=a*y-x*b)(hy:b*zy=b*x-y*a):
 2*a*b*(z-(x/2)*zx-(y/2)*zy)=a^2+b^2:=by grind
#print axioms actual_commutator
#print axioms flux_mixed
#print axioms determinant
#print axioms log_drift
#print axioms sheet_flux
end LQG.Kinematics.HandleFluxHeat
