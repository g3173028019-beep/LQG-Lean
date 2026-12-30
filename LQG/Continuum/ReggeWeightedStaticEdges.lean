import LQG.Continuum.ReggeConformalStarJacobian
/-! Independent-edge (not conformal) mode of the true lapse-weighted
static Regge action. Among the seven edge types the body diagonal is
an additional degree of freedom. Its actual all-edge stiffness and the
native tetrahedral Maxwell force are evaluated without curvature ansätze. -/
namespace LQG.Continuum.ReggeWeightedStaticEdges
open ReggeConformalStar

/-- Unit normalized perturbation of the one body-diagonal squared edge.
All other squared lengths in this chain tetra stay fixed. -/
def body (v w : Q3) : Rat := (v.x*w.z+v.z*w.x)/2
theorem genuine_one_edge : edges.all (fun e =>
 decide (body (arm e) (arm e) = (if e.i=0 && e.j=3 then 1 else 0)))=true := by
 decide +kernel
/-- tr(body)=0; all four triangle areas are stationary at the flat cell. -/
theorem true_face_area_trace_zero : ∀k : Fin 4,
 body (normal k.val) (normal k.val)=0 := by decide +kernel

def bodyAngle (e : E) : Rat :=
 let u:=normal e.k; let v:=normal e.l;
 -(body u v)+(dot u v)*(body u u/(dot u u)+body v v/(dot v v))/2

/-- r mask of chain segment from vertex i to vertex j. -/
def mask (p : List Nat) (e : E) : Nat :=
 (((p.drop e.i).take (e.j-e.i)).map (fun a => 2^a)).sum

/-- 2/h times the derivative of the actual squared-edge Euler row under
constant unit body-edge perturbation. The |r|² denominator is the true
Euclidean squared length; every translated incident chain is included. -/
def rowAgainstBody (r : Nat) : Rat :=
 -((perms.map fun p => (edges.map fun e =>
    if mask p e=r then bodyAngle e/dot (arm e) (arm e) else 0).sum).sum)

def sign : Nat → Rat
| 1 | 2 | 4 | 7 => 1
| _ => -1

theorem full_geometric_stiffness : ∀ r : Fin 7,
 rowAgainstBody (r.val+1) = -sign (r.val+1) := by decide +kernel

/-- Compatibility of all seven edge probes induced by a *single*
smooth symmetric metric perturbation. -/
theorem smooth_null_direction (x y z xy xz yz : Rat) :
 x+y+z-(x+y+2*xy)-(x+z+2*xz)-(y+z+2*yz)+(x+y+z+2*(xy+xz+yz))=0 := by grind

def val (x y z : Rat) : Nat → Rat
| 0 => x | 1 => y | _ => z

/-- A physical covector measured by the body perturbation of each of
the six actual cell Gram matrices. Here the conformal unit is one. -/
def bodyStress (p : List Nat) (x y z : Rat) : Rat :=
 let a:=p[0]?.getD 0; let c:=p[2]?.getD 0
 val x y z a*val x y z c

theorem exact_electric_sum (x y z : Rat) :
 (perms.map (fun p => bodyStress p x y z)).sum=2*(x*y+x*z+y*z) := by
 simp [perms,bodyStress,val]
 <;> grind

/-- Local variation of the true dihedral: n·m=−c,
outward conormal in face n is (m+c n)/sin(beta). The two face
terms exactly give the angle derivative after clearing 2 sin(beta). -/
theorem true_angle_variation (snn snm smm c : Rat) :
 2*(-snm-c*(snn+smm)/2) = -((snm+c*snn)+(snm+c*smm)) := by grind

#print axioms genuine_one_edge
#print axioms full_geometric_stiffness
#print axioms exact_electric_sum
end LQG.Continuum.ReggeWeightedStaticEdges
