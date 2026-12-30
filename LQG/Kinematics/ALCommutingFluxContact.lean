import LQG.Kinematics.ALTwoLoopFluxHeat
/-! Anisotropic private-edge Casimirs on two actual spatial handles.
The logarithmic pole along their flat commutator has a positive
surface source, not the BF heat-rigging measure. Two distinct
adjoint Wilson readouts recover the two relative flux stiffnesses. -/
namespace LQG.Kinematics.HandleFluxContact
open Lean.Grind
open LQG.Kinematics.HandleFluxHeat
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def nz (a b z:R):R:=(a+b)*(1-z^2)/4
def drift (a b x y z:R):R:=
 (a*x/2)*dx x y z+(b*y/2)*dx y x z+((a+b)*z/2)*dz x y z
def enr (a b x y z:R):R:=
 a*diagX x*(dx x y z)^2+b*diagX y*(dx y x z)^2+
 nz a b z*(dz x y z)^2+
 2*a*offXZ x y z*dx x y z*dz x y z+2*b*offXZ y x z*dx y x z*dz x y z
theorem anisotropic_current (a b x y z:R):
 a*diagX x*dx x y z+a*offXZ x y z*dz x y z= -(a*x/2)*del x y z ∧
 b*diagX y*dx y x z+b*offXZ y x z*dz x y z= -(b*y/2)*del x y z ∧
 a*offXZ x y z*dx x y z+b*offXZ y x z*dx y x z+nz a b z*dz x y z=
 -((a+b)*z/2)*del x y z:=by
 dsimp [diagX,offXZ,nz,dx,dz,del];constructor;·grind
 constructor <;>grind
private theorem cancel (K D W:R)(h:D≠0):
 (-K*D-W)/D-(-D*W)/D^2= -K:=by grind
theorem logarithmic_source (a b x y z:R)(h:del x y z≠0):
 (-(a+b)*del x y z-drift a b x y z)/(del x y z)-
 enr a b x y z/(del x y z)^2= -(a+b):=by
 obtain ⟨A,B,C⟩:=anisotropic_current a b x y z
 have eq:enr a b x y z= -del x y z*drift a b x y z:=calc
  _=dx x y z*(a*diagX x*dx x y z+a*offXZ x y z*dz x y z)+
    dx y x z*(b*diagX y*dx y x z+b*offXZ y x z*dz x y z)+
    dz x y z*(a*offXZ x y z*dx x y z+b*offXZ y x z*dx y x z+nz a b z*dz x y z):=by
    dsimp [enr];grind
  _=_:=by rw [A,B,C];dsimp [drift];grind
 rw [eq];exact cancel (a+b) (del x y z) (drift a b x y z) h
theorem weighted_sheet (a b x y p q z zx zy:R)(hp:x^2+p^2=1)(hq:y^2+q^2=1)
 (hz:z=x*y+p*q)(hx:p*zx=p*y-x*q)(hy:q*zy=q*x-y*p):
 p*q*((a+b)*z-a*x*zx-b*y*zy)=a*q^2+b*p^2:=by grind
/-- Exact torus Fourier decomposition of the positive surface source.
Here x=cosθ, y=cosφ, p=sinθ, q=sinφ. -/
theorem torus_density (a b x y p q:R)(hp:x^2+p^2=1)(hq:y^2+q^2=1):
 2*(a*q^2+b*p^2)=a+b-b*(2*x^2-1)-a*(2*y^2-1):=by grind
theorem adjoint_wilson_contact (a b ex ey:R)(h:a+b≠0)
 (mx:(a+b)*ex=a/2+b/4)(my:(a+b)*ey=b/2+a/4):
 4*ex-1=a/(a+b) ∧ 4*ey-1=b/(a+b):=by constructor <;>grind
#print axioms anisotropic_current
#print axioms logarithmic_source
#print axioms weighted_sheet
#print axioms torus_density
#print axioms adjoint_wilson_contact
end LQG.Kinematics.HandleFluxContact
