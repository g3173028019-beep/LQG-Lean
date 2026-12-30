/- Three regular tetrahedra around one genuine simplicial edge.  Local
   Cartesian coordinates are scaled, with weighted metric diag(1,3,6).
   The proper gluing rotation is turn3/3 and its cube is nonidentity.
   The actual dual triangle in the established rigid graph is (0,1,3). -/
namespace LQG.Geometry.QSDReggeTriangleCurvature
abbrev V := Int × Int × Int
def sub (u v:V):V := (u.1-v.1,u.2.1-v.2.1,u.2.2-v.2.2)
def mul (c:Int) (u:V):V := (c*u.1,c*u.2.1,c*u.2.2)
def dot (u v:V):Int := u.1*v.1+3*u.2.1*v.2.1+6*u.2.2*v.2.2
def A:V := (-3,0,0)
def B:V := (3,0,0)
def C:V := (0,3,0)
def D:V := (0,1,2)
def tetra:List V := [A,B,C,D]
def ids:=List.range 4
def v (i:Nat):V := tetra[i]?.getD (0,0,0)
def det (a b c:V):Int:= a.1*(b.2.1*c.2.2-b.2.2*c.2.1)-a.2.1*(b.1*c.2.2-b.2.2*c.1)+a.2.2*(b.1*c.2.1-b.2.1*c.1)
def turn3 (u:V):V := (3*u.1,u.2.1-4*u.2.2,2*u.2.1+u.2.2)
def turn27 (u:V):V := turn3 (turn3 (turn3 u))
def ex:V := (1,0,0)
def ey:V := (0,1,0)
def ez:V := (0,0,1)
def axes:List V := [ex,ey,ez]
theorem regular_nondegenerate :
 ids.all (fun i=>ids.all (fun j=>dot (sub (v i) (v j)) (sub (v i) (v j)) == (if i==j then 0 else 36))) = true ∧
 det (sub B A) (sub C A) (sub D A) ≠ 0 := by decide +kernel
theorem proper_face_gluing :
 turn3 A = mul 3 A ∧ turn3 B = mul 3 B ∧ turn3 C = mul 3 D ∧
 axes.all (fun u=>axes.all (fun v=>dot (turn3 u) (turn3 v)==9*dot u v))=true ∧
 det (turn3 ex) (turn3 ey) (turn3 ez)=27 := by decide +kernel
theorem exact_dihedral_cosine :
 dot C D=9 ∧ dot C C=27 ∧ dot D D=27 := by decide +kernel
theorem exact_curvature_holonomy :
 turn27 ex=(27,0,0) ∧ turn27 ey=(0,-23,-10) ∧ turn27 ez=(0,20,-23) ∧
 (turn27 ex).1+(turn27 ey).2.1+(turn27 ez).2.2= -19 ∧
 turn27 ey≠mul 27 ey := by decide +kernel
-- Abstract three-tetrahedral fan, common primal edge (0,1), outer vertices 2,3,4.
def cells : List (List Nat) := [[0,1,2,3],[0,1,3,4],[0,1,4,2]]
def common (a b:List Nat):List Nat := a.filter (fun i=>b.contains i)
theorem actual_simplicial_fan :
 common cells[0]! cells[1]! == [0,1,3] ∧
 common cells[1]! cells[2]! == [0,1,4] ∧
 common cells[2]! cells[0]! == [0,1,2] ∧
 common (common cells[0]! cells[1]!) cells[2]! == [0,1] := by decide +kernel
#print axioms regular_nondegenerate
#print axioms proper_face_gluing
#print axioms exact_dihedral_cosine
#print axioms exact_curvature_holonomy
#print axioms actual_simplicial_fan
end LQG.Geometry.QSDReggeTriangleCurvature
