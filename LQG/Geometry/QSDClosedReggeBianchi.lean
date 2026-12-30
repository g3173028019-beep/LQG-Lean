/- Boundary of a 4-simplex, five actual regular tetrahedra, complete
   oriented face isometries. Integer matrices are scaled by three.
   Two distinct incident hinge holonomies ix the same tetrahedron have
   nontrivial group commutator, compatible with the tetrahedral Bianchi word. -/
namespace LQG.Geometry.QSDClosedReggeBianchi
abbrev V := Int×Int×Int
abbrev M := List (List Int)
def sub (u v:V):V := (u.1-v.1,u.2.1-v.2.1,u.2.2-v.2.2)
def smul (a:Int) (u:V):V := (a*u.1,a*u.2.1,a*u.2.2)
def dot (u v:V):Int := u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
def cross (u v:V):V := (u.2.1*v.2.2-u.2.2*v.2.1,u.2.2*v.1-u.1*v.2.2,u.1*v.2.1-u.2.1*v.1)
def zero:V := (0,0,0)
def v0:V:=(1,1,1)
def v1:V:=(1,-1,-1)
def v2:V:=(-1,1,-1)
def v3:V:=(-1,-1,1)
-- Even missing index ascending; odd missing index swap first two names.
def pts : List (List V) :=
 [[zero,v0,v1,v2,v3],[v1,zero,v0,v2,v3],[v0,v1,zero,v2,v3],
  [v1,v0,v2,zero,v3],[v0,v1,v2,v3,zero]]
def p (i a:Nat):V := ((pts[i]?.getD [])[a]?).getD zero
def vtx:=List.range 5
def idx:=List.range 3
def ix (m:M) (i j:Nat):Int := ((m[i]?.getD [])[j]?).getD 0
def trans (m:M):M:=idx.map (fun i=>idx.map (fun j=>ix m j i))
def mul (a b:M):M:=idx.map (fun i=>idx.map (fun j=>(idx.map (fun k=>ix a i k*ix b k j)).sum))
def scl (s:Int) (m:M):M:=m.map (fun r=>r.map (fun x=>s*x))
def eye:M := [[1,0,0],[0,1,0],[0,0,1]]
def tr (m:M):Int := (idx.map (fun i=>ix m i i)).sum
def det (m:M):Int := ix m 0 0*(ix m 1 1*ix m 2 2-ix m 1 2*ix m 2 1)-ix m 0 1*(ix m 1 0*ix m 2 2-ix m 1 2*ix m 2 0)+ix m 0 2*(ix m 1 0*ix m 2 1-ix m 1 1*ix m 2 0)
def act (m:M) (u:V):V := (ix m 0 0*u.1+ix m 0 1*u.2.1+ix m 0 2*u.2.2,ix m 1 0*u.1+ix m 1 1*u.2.1+ix m 1 2*u.2.2,ix m 2 0*u.1+ix m 2 1*u.2.1+ix m 2 2*u.2.2)
def upper (i j:Nat):M := match i,j with
 | 0,1 => [[1,2,2],[-2,2,-1],[-2,-1,2]]
 | 0,2 => [[1,-2,-2],[2,2,-1],[2,-1,2]]
 | 0,3 => [[2,1,-2],[1,2,2],[2,-2,1]]
 | 0,4 => [[2,2,-1],[2,-1,2],[1,-2,-2]]
 | 1,2 => [[1,2,2],[-2,2,-1],[-2,-1,2]]
 | 1,3 => [[2,2,-1],[-2,1,-2],[-1,2,2]]
 | 1,4 => [[2,1,-2],[-1,-2,-2],[-2,2,-1]]
 | 2,3 => [[1,2,-2],[2,-2,-1],[-2,-1,-2]]
 | 2,4 => [[1,2,-2],[-2,2,1],[2,1,2]]
 | 3,4 => [[1,-2,2],[-2,-2,-1],[2,-1,-2]]
 | _,_ => scl 3 eye
def r (i j:Nat):M := if i≤j then upper i j else trans (upper j i)
def face (i j:Nat) := vtx.filter (fun a=>a != i && a != j)
def checkPair (i j:Nat):Bool :=
 if i==j then true else
 mul (trans (r i j)) (r i j)==scl 9 eye && det (r i j)==27 &&
 act (r i j) (p j i)==smul (-3) (p i j) &&
 (face i j).all (fun a=>(face i j).all (fun b=>act (r i j) (sub (p j b) (p j a))==smul 3 (sub (p i b) (p i a))))
theorem all_actual_faces_glued : vtx.all (fun i=>vtx.all (fun j=>checkPair i j))=true := by decide +kernel
theorem all_cells_regular : vtx.all (fun i=>(vtx.filter (fun a=>a != i)).all (fun a=>(vtx.filter (fun b=>b != i)).all (fun b=>dot (sub (p i a) (p i b)) (sub (p i a) (p i b)) == (if a==b then 0 else 8))))=true := by decide +kernel
def h (i j k:Nat):M:=mul (mul (r i j) (r j k)) (r k i)
def A:=h 0 1 2
def B:=h 0 1 3
def C:=h 0 2 3
def D:=mul (mul (r 0 1) (h 1 2 3)) (r 1 0)
theorem all_ten_hinges_curved : vtx.all (fun i=>vtx.all (fun j=>vtx.all (fun k=>if i<j && j<k then tr (h i j k)==(-19) else true)))=true := by decide +kernel
theorem adjacent_axes : act A (sub (p 0 4) (p 0 3))=smul 27 (sub (p 0 4) (p 0 3)) ∧
 act B (sub (p 0 4) (p 0 2))=smul 27 (sub (p 0 4) (p 0 2)) ∧
 cross (sub (p 0 4) (p 0 3)) (sub (p 0 4) (p 0 2))≠zero := by decide +kernel
def comm:=mul (mul (mul A B) (trans A)) (trans B)
theorem real_nonabelian_curvature : mul A B≠mul B A ∧ tr comm=(-357552) ∧ comm≠scl 531441 eye := by decide +kernel
-- A,C,B each scale 27; the based face D scales 243.
theorem exact_transported_bianchi : mul (mul A C) (trans B)=scl 81 D ∧ tr D=(-171) := by decide +kernel
#print axioms all_actual_faces_glued
#print axioms all_cells_regular
#print axioms all_ten_hinges_curved
#print axioms adjacent_axes
#print axioms real_nonabelian_curvature
#print axioms exact_transported_bianchi
end LQG.Geometry.QSDClosedReggeBianchi
