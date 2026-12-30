/- An actual nonregular equal-area disphenoid, its neighboring reflection
   across the common triangle, and the fixed-face tangent geometry.
   Reflection is integer-scaled by n·n=49, no floating square roots. -/
namespace LQG.Geometry.QSDPhysicalReggeTwist
abbrev V := Int × Int × Int
def plus (u v:V):V := (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)
def times (a:Int) (u:V):V := (a*u.1,a*u.2.1,a*u.2.2)
def dot (u v:V):Int := u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
def cross (u v:V):V := (u.2.1*v.2.2-u.2.2*v.2.1,u.2.2*v.1-u.1*v.2.2,u.1*v.2.1-u.2.1*v.1)
def fs : List V := [(6,3,2),(6,-3,-2),(-6,3,-2),(-6,-3,2)]
def f (i:Nat):V := fs[i]?.getD (0,0,0)
def ref49 (u:V):V := plus (times 49 u) (times (-2*dot (f 0) u) (f 0))
def g (i:Nat):V := ref49 (f i)
def ids := List.range 4
def tsum (xs:List V):V := xs.foldl plus (0,0,0)
def taf (i:Nat):V := cross (f 0) (f i)
def tbg (i:Nat):V := cross (g 0) (g i)
theorem equal_area_closure :
    tsum fs=(0,0,0) ∧ ids.all (fun i=>dot (f i) (f i)==49)=true ∧
    dot (f 1) (cross (f 2) (f 3))≠0 := by decide +kernel
theorem reflected_face_normal : g 0=times (-49) (f 0) := by decide +kernel
theorem neighbor_area_and_gram :
    tsum (ids.map g)=(0,0,0) ∧
    ids.all (fun i=>ids.all (fun j=>dot (g i) (g j)==49^2*dot (f i) (f j)))=true := by decide +kernel
theorem full_shared_triangle_edges :
    (List.range 3).all (fun i=>tbg (i+1)==times (-(49^2)) (taf (i+1)))=true ∧
    tsum ((List.range 3).map (fun i=>taf (i+1)))=(0,0,0) ∧
    dot (taf 1) (taf 1) > 0 ∧ dot (taf 1) (taf 1)≠dot (taf 2) (taf 2) := by decide +kernel
theorem independent_shared_link_tangent :
    cross (plus (f 2) (f 3)) (f 1)=times (-1) (taf 1) ∧
    dot (cross (plus (f 2) (f 3)) (f 1)) (f 0)=0 := by decide +kernel
-- The sym-traceless quadratic norm, times six, is C(4C−3).
-- For integer spin j≥1, C≥2; multiplying by six clears denominators.
theorem positive_rank_two_norm (C:Nat) (h:C≥2) : C*(4*C-3)>0 := by
  have h1 : 4*C-3 > 0 := by omega
  exact Nat.mul_pos (by omega) h1
#print axioms equal_area_closure
#print axioms reflected_face_normal
#print axioms neighbor_area_and_gram
#print axioms full_shared_triangle_edges
#print axioms independent_shared_link_tangent
#print axioms positive_rank_two_norm
end LQG.Geometry.QSDPhysicalReggeTwist
