/- A genuine stellar subdivision of one tetrahedron: four children with
   original outer triangles unchanged and six new internal pair faces.
   Two different fat Regge metrics on the same closed complex retain
   different common-face, cell-volume and hinge-Wilson values. -/
namespace LQG.Geometry.QSDStellarPhysicalRefinement

def old : List Nat := [0,1,2,3]
def ids := List.range 4
def child (i:Nat) : List Nat := 4 :: old.filter (fun j=>j != i)
def intersect (a b:List Nat):List Nat := a.filter (fun i=>b.contains i)
def exterior (i:Nat):List Nat := old.filter (fun j=>j != i)
theorem actual_stellar_faces :
 ids.all (fun i=> (child i).length==4 && (intersect (child i) old)==exterior i &&
   ids.all (fun j=>if i==j then true else (intersect (child i) (child j)).length==3 &&
      (intersect (child i) (child j)).contains 4))=true := by decide +kernel

-- Euclidean metric with all edge lengths 1 except the common hinge AB.
-- s=2b², r=8ρ², c=r cosθ, where ρ is the radius of C,D around AB.
def rad (s:Int):Int := 8-s
def cn (s:Int):Int := 4-s
def areaSqNum (s:Int):Int := s*rad s -- over 64
def volumeSqNum (s:Int):Int := s*((rad s)^2-(cn s)^2) -- over 4608
def wilsonNum (s:Int):Int := let r:=rad s; let c:=cn s; r^3+8*c^3-6*c*r^2
def wilsonDen (s:Int):Int := 3*(rad s)^3

theorem distinct_actual_metrics :
 areaSqNum 2=12 ∧ areaSqNum 3=15 ∧
 volumeSqNum 2=64 ∧ volumeSqNum 3=72 ∧
 -- normalized adjoint Wilson: -19/81 and -17/375
 81*wilsonNum 2=(-19)*wilsonDen 2 ∧
 375*wilsonNum 3=(-17)*wilsonDen 3 ∧
 wilsonNum 2*wilsonDen 3 ≠ wilsonNum 3*wilsonDen 2 := by decide +kernel

abbrev V := Int × Int × Int
def sub (u v:V):V := (u.1-v.1,u.2.1-v.2.1,u.2.2-v.2.2)
def add (u v:V):V := (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)
def smul (k:Int) (u:V):V := (k*u.1,k*u.2.1,k*u.2.2)
def det (a b c:V):Int := a.1*(b.2.1*c.2.2-b.2.2*c.2.1)-a.2.1*(b.1*c.2.2-b.2.2*c.1)+a.2.2*(b.1*c.2.1-b.2.1*c.1)
def tet (a b c d:V):Int := det (sub b a) (sub c a) (sub d a)
def center4 (a b c d:V):V := add (add a b) (add c d)
-- Coordinates multiplied by four; each child gets 16 times the original
-- determinant, i.e. 1/4 of the original volume after removing 4³ scaling.
theorem barycentric_volume (a b c d:V) :
   tet (center4 a b c d) (smul 4 b) (smul 4 c) (smul 4 d)=16*tet a b c d ∧
   tet (smul 4 a) (center4 a b c d) (smul 4 c) (smul 4 d)=16*tet a b c d ∧
   tet (smul 4 a) (smul 4 b) (center4 a b c d) (smul 4 d)=16*tet a b c d ∧
   tet (smul 4 a) (smul 4 b) (smul 4 c) (center4 a b c d)=16*tet a b c d := by
  rcases a with ⟨ax,ay,az⟩
  rcases b with ⟨bx,b_y,bz⟩
  rcases c with ⟨cx,cy,cz⟩
  rcases d with ⟨dx,dy,dz⟩
  simp only [tet,det,sub,smul,center4,add]
  grind

#print axioms actual_stellar_faces
#print axioms distinct_actual_metrics
#print axioms barycentric_volume
end LQG.Geometry.QSDStellarPhysicalRefinement
