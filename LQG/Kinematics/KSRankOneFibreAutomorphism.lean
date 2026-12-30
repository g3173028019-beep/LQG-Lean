import LQG.Kinematics.KSRankOneGaugeDegree
/-! Spatial and internal parts of a finite KS automorphism on a
circle fibration with a nonzero surface electric two-form. The
actual pulled-back 2-form identifies the fibre foliation. The
x-independent reference rotation cancels in the true gauge charge. -/
namespace LQG.Kinematics.KS.OneRank.Winding.Fibre
open Lean.Grind
open LQG.Kinematics.PetalOrientation (Q V)
open Cartan
variable {R:Type}[CommRing R]
/-- yz-component of the cross product of two real spatial
tangents: the pulled back nonvanishing area form on S². -/
def area (a b:V R):R:=a.y*b.z-a.z*b.y
theorem descends (dx dy dz:V R)(inv:R)(base:inv*area dy dz=1)
 (xz:area dx dz=0)(xy:area dx dy=0):dx.y=0 ∧ dx.z=0:=by
 have p:=congrArg (fun u:R=>u*dx.y) base
 have q:=congrArg (fun u:R=>u*dx.z) base
 have p1:=congrArg (fun u:R=>inv*dy.y*u) xz
 have p2:=congrArg (fun u:R=>inv*dz.y*u) xy
 have q1:=congrArg (fun u:R=>inv*dy.z*u) xz
 have q2:=congrArg (fun u:R=>inv*dz.z*u) xy
 dsimp [area] at *;constructor <;> grind
/-- If g=h·k and k is fixed along the fibre, the Maurer--Cartan
current in the old colour is the h current in the transported colour. -/
theorem section_cancel (h dh k:Q R)(old:V R):
 old.dot (omega (h.prod k) (dh.prod k))=
 (k.act old).dot (omega h dh):=by
 dsimp [omega,Q.act,Q.prod,Q.bar,V.dot,V.neg,V.scale,V.plus,V.cross];grind
theorem full_fibre_charge (n dn old:V R)(nn:n.dot n=1)(nt:n.dot dn=0)
 (k:Q R)(maps:k.act old=n)(b c s dc ds:R):
 (V.scale b old).dot (omega ((expQ n c s).prod k) ((gradQ n dn s dc ds).prod k))=
 2*b*(c*ds-s*dc):=by
 rw [V.dot_scale,section_cancel,maps,circle_projection n dn nn nt];grind
#print axioms descends
#print axioms full_fibre_charge
end LQG.Kinematics.KS.OneRank.Winding.Fibre
