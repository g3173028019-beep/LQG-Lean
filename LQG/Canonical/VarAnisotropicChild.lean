import LQG.Canonical.VarMetricReadout
/-! The actual non-isotropic first cone remains a regular (GR) vertex
for each sufficiently small cutoff, not merely in its limiting sketch.
Arbitrary four unit directions forming a positive tetrahedral star are
allowed. No common opening angle is assumed for the parent. -/
namespace LQG.Canonical.VarReadout
open Lean.Grind Std
variable {R:Type}[Field R][LT R][LE R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def plus(u v:V R):V R:=⟨u.x+v.x,u.y+v.y,u.z+v.z⟩
def tail (s:R)(a t:V R):V R:=plus a (mul s t)
def triple(a b c:V R):R:=a.x*(b.y*c.z-b.z*c.y)-a.y*(b.x*c.z-b.z*c.x)+a.z*(b.x*c.y-b.y*c.x)
theorem tri_add₁(a b c d:V R):triple (plus a b) c d=triple a c d+triple b c d:=by unfold plus triple;grind
theorem tri_scale₁(s:R)(a b c:V R):triple (mul s a) b c=s*triple a b c:=by unfold mul triple;grind
theorem repeat_left(a b:V R):triple a a b=0:=by unfold triple;grind
theorem repeat_right(a b:V R):triple a b a=0:=by unfold triple;grind
theorem tri_cycle(a b c:V R):triple a b c=triple b c a:=by unfold triple;grind
theorem tri_tail_axis(s:R)(a b c:V R):triple a (tail s a b) (tail s a c)=s^2*triple a b c:=by
  unfold tail plus mul triple;grind
theorem tri_tail_off(s:R)(a b c d:V R):
  triple (tail s a b) (tail s a c) (tail s a d)=
     s^2*(triple a c d+triple b a d+triple b c a)+s^3*triple b c d:=by
  unfold tail plus mul triple;grind

def balanced(A B C D:R)(a b c d:V R):Prop:=
     plus (mul A a) (plus (mul B b) (plus (mul C c) (mul D d)))=zeroV
private theorem flatten {A B C D:R}{a b c d:V R}(bh:balanced A B C D a b c d)(x y:V R):
   A*triple a x y+B*triple b x y+C*triple c x y+D*triple d x y=0:=by
  have h:=congrArg (fun u:V R=>triple u x y) bh
  simp only [tri_add₁,tri_scale₁] at h
  have z:triple zeroV x y=0:=by unfold zeroV triple;grind
  grind

/-- Exact determinant, including the usually discarded cubic term.
The cone at a uses axis a and generatrices a+s b,a+s c,a+s d. -/
theorem balanced_cone_det (A B C D s:R)(a b c d:V R)(bh:balanced A B C D a b c d):
   A*triple (tail s a b) (tail s a c) (tail s a d)=
       s^2*(A*s-B-C-D)*triple b c d:=by
  have x:=flatten bh c d;have y:=flatten bh d b;have z:=flatten bh b c
  simp only [repeat_left,repeat_right] at x y z
  have xb:=tri_cycle b c d;have yb:=tri_cycle c d b
  have za:=tri_cycle b a d;have zd:=tri_cycle b c a;have ze:=tri_cycle c a b
  rw [tri_tail_off]
  have l: A*(triple a c d+triple b a d+triple b c a)= -(B+C+D)*triple b c d:=by grind
  have t:=congrArg (fun x:R=>s^2*x) l;grind

private theorem nonzeroProd (a b:R)(ap:a≠0)(bp:b≠0):a*b≠0:=by
  intro x;have h:=congrArg (fun t:R=>t*b⁻¹) x;have l:=Field.mul_inv_cancel bp
  have c:=congrArg (fun t:R=>a*t) l;grind
theorem child_GR (A B C D s:R)(a b c d:V R)(bh:balanced A B C D a b c d)
    (hs:0<s)(small:A*s<B+C+D)
    (ab:triple a b c≠0)(ac:triple a b d≠0)(ad:triple a c d≠0)(bc:triple b c d≠0):
   triple a (tail s a b) (tail s a c)≠0 ∧ triple a (tail s a b) (tail s a d)≠0 ∧
   triple a (tail s a c) (tail s a d)≠0 ∧ triple (tail s a b) (tail s a c) (tail s a d)≠0:=by
  have h2:0<s^2:=by have z:=OrderedRing.mul_pos hs hs;grind
  have sq:=Preorder.ne_of_gt h2
  rw [tri_tail_axis,tri_tail_axis,tri_tail_axis]
  refine ⟨nonzeroProd _ _ sq ab,nonzeroProd _ _ sq ac,nonzeroProd _ _ sq ad,?_⟩
  intro bad
  have eq:=balanced_cone_det A B C D s a b c d bh;rw [bad] at eq
  have v:=nonzeroProd _ _ (nonzeroProd _ _ sq (show A*s-B-C-D≠0 by grind)) bc
  grind

/-- At the two measured stars the raw vectors already have a
positive linear dependence. Renormalizing each in ANY positive metric
only multiplies its coefficient by its new positive length. -/
theorem balance_A:balanced (1:R) 1 1 1 (starA .a) (starA .b) (starA .c) (starA .d):=by
  simp only [balanced,plus,mul,starA,zeroV,V.mk.injEq];grind
theorem balance_B:balanced (3:R) 1 1 1 (starB .a) (starB .b) (starB .c) (starB .d):=by
  simp only [balanced,plus,mul,starB,zeroV,V.mk.injEq];grind
#print axioms balanced_cone_det
#print axioms child_GR
end LQG.Canonical.VarReadout
