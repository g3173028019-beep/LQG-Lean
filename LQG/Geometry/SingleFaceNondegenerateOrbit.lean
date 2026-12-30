import Std
namespace LQG.Geometry.SingleFaceNondegenerateOrbit
/-- Coordinates are multiplied by five to retain exact Gram and triple in Z. -/
abbrev V:=Int×Int×Int
def dot (x y:V):Int:=x.1*y.1+x.2.1*y.2.1+x.2.2*y.2.2
def cross (x y:V):V:=(x.2.1*y.2.2-x.2.2*y.2.1,
  x.2.2*y.1-x.1*y.2.2,x.1*y.2.1-x.2.1*y.1)
def a:V:=(20,0,15)
def b:V:=(-20,0,15)
def c:V:=(24,32,0)
def d:V:=(-24,-32,-30)
def wedge (x y:V):Int:=dot x x*dot y y-(dot x y)^2
theorem closed : (a.1+b.1+c.1+d.1,a.2.1+b.2.1+c.2.1+d.2.1,
 a.2.2+b.2.2+c.2.2+d.2.2)=(0,0,0) ∧
 (dot a a,dot b b,dot c c,dot d d)=(625,625,1600,2500) := by decide +kernel
theorem metric_and_volume : dot (cross a b) c = -19200 ∧
 (wedge a b,wedge a c,wedge b c,wedge a d,wedge b d)=
 (360000,769600,769600,697600,1561600) := by decide +kernel
/-- Three actual normalized squared-length units times the physical ratio.
The ratio of a fourth-degree Gram and cubic grasp rescales by five. -/
theorem mismatch : 3*(wedge b d-wedge a d)=27*5*(-dot (cross a b) c) ∧
 dot a d-dot b d<0 := by decide +kernel
/-- The two branches are actual orthogonal qubit-code vectors at each site
after sign(D) projection. At a site a pure cat may be swapped, but
the two-site branch comparisons depend only on *relative* swaps. -/
def lab (a branch:Bool):Bool:=a != branch
theorem relative_swap (a b branch:Bool): (lab a branch != lab b branch)=(a != b) := by
 cases a <;> cases b <;> cases branch <;> rfl
/-- A rank-l compressed Wilson turn acts identically on diagonal branches,
and commutation with the self-adjoint involution makes their off-diagonal
entries identical as well. This identity holds throughout a complete ring. -/
def turn {R:Type} (diag off:R) (a b:Bool):R:=if a=b then diag else off
def cycle {R:Type} [Mul R] [OfNat R 1]:List (R×R×Bool)→Bool→Bool→R
 | [],_,_=>1
 | (u,v,t)::xs,a,b=>turn u v (lab t a) (lab t b) * cycle xs a b
theorem turn_swap {R:Type} (u v:R) (t a b:Bool):turn u v (lab t a) (lab t b)=turn u v a b := by
 cases t <;> cases a <;> cases b <;> rfl
theorem cycle_swap {R:Type} [Mul R] [OfNat R 1] (xs:List (R×R×Bool)) (a b:Bool):
 cycle xs a b=cycle (xs.map (fun z=>(z.1,z.2.1,false))) a b := by
 induction xs with
 | nil=>rfl
 | cons z xs ih=>
   rcases z with ⟨u,v,t⟩
   simp only [List.map_cons,cycle,turn_swap,ih]
#print axioms cycle_swap
#print axioms closed
#print axioms metric_and_volume
#print axioms mismatch
end LQG.Geometry.SingleFaceNondegenerateOrbit
