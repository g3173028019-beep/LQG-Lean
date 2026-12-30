import Std.Tactic
/-! Sharp vertex inequality for a real spatial area and the two
one-sided area readings in a parallel analytic collar. The
unrestricted area is at most half the sum of its collar limits;
equality distinguishes the matched transverse singlet from a
tangential magnetic channel. Doubled spins and squared area avoid
any dependency on a square-root implementation. -/
namespace LQG.Kinematics.CollarArea
open Lean.Grind
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
private theorem squp {x y:R}(x0:0≤x)(y0:0≤y)(h:x*x≤y*y):x≤y:=by
 apply Classical.byContradiction;intro e
 have p:=OrderedRing.mul_pos (show 0<x-y by grind) (show 0<x+y by grind)
 grind
private theorem sqlt {x y:R}(x0:0≤x)(y0:0≤y)(h:x*x<y*y):x<y:=by
 apply Classical.byContradiction;intro e
 have p:=OrderedRing.mul_nonneg (show 0≤x-y by grind) (show 0≤x+y by grind)
 grind
structure Magnitude (n:R) where
 value:R
 pos:0≤value
 cas:value*value=n*(n+2)
theorem mono {a b:R}(A:Magnitude a)(B:Magnitude b)(h:0≤a)(h':a≤b):
 A.value≤B.value:=by
 apply squp A.pos B.pos
 have v:=OrderedRing.mul_nonneg (show 0≤b-a by grind) (show 0≤b+a+2 by grind)
 rw [A.cas,B.cas];grind
theorem magnitude_subadditive {a b:R}(A:Magnitude a)(B:Magnitude b)(F:Magnitude (a+b))
 (a0:0≤a)(b0:0≤b):F.value≤A.value+B.value:=by
 have x:=A.cas;have y:=B.cas;have z:=F.cas;have ax:=A.pos;have by':=B.pos
 have ab0:=OrderedRing.mul_nonneg a0 b0;have AB0:=OrderedRing.mul_nonneg ax by'
 have key:(A.value*B.value)*(A.value*B.value)-(a*b)*(a*b)=2*a*b*(a+b+2):=by
  have xx:=congrArg (fun s:R=>s*(B.value*B.value)) x
  have yy:=congrArg (fun s:R=>a*(a+2)*s) y
  grind
 have p:=OrderedRing.mul_nonneg ab0 (show 0≤a+b+2 by grind)
 have bound:=squp ab0 AB0 (show (a*b)*(a*b)≤(A.value*B.value)*(A.value*B.value) by grind)
 apply squp F.pos (by grind)
 grind
theorem magnitude_strict_subadditive {a b:R}(A:Magnitude a)(B:Magnitude b)(F:Magnitude (a+b))
 (a0:0<a)(b0:0<b):F.value<A.value+B.value:=by
 have x:=A.cas;have y:=B.cas;have z:=F.cas;have ax:=A.pos;have by':=B.pos
 have ab:=OrderedRing.mul_pos a0 b0;have AB0:=OrderedRing.mul_nonneg ax by'
 have hh:=congrArg (fun s:R=>s*(B.value*B.value)) x
 have hj:=congrArg (fun s:R=>a*(a+2)*s) y
 have key:(A.value*B.value)*(A.value*B.value)-(a*b)*(a*b)=2*a*b*(a+b+2):=by grind
 have p:=OrderedRing.mul_pos ab (show 0<a+b+2 by grind)
 have bound:=sqlt (by grind:0≤a*b) AB0 (show (a*b)*(a*b)<(A.value*B.value)*(A.value*B.value) by grind)
 apply sqlt F.pos (by grind)
 grind
def rad (u d t:R):R:=2*u*(u+2)+2*d*(d+2)-t*(t+2)
private theorem sand {u d:R}(U:Magnitude u)(D:Magnitude d)(d0:0≤d)(ud:d≤u):
 d*(u+2)≤U.value*D.value ∧ (0<d→d<u→d*(u+2)<U.value*D.value):=by
 have dx:=D.cas;have ux:=U.cas
 have hh:=congrArg (fun s:R=>s*(D.value*D.value)) ux
 have hj:=congrArg (fun s:R=>u*(u+2)*s) dx
 have key:(U.value*D.value)*(U.value*D.value)-(d*(u+2))*(d*(u+2))=2*(d*(u+2))*(u-d):=by grind
 have db:=OrderedRing.mul_nonneg d0 (show 0≤u+2 by grind)
 have ub:=OrderedRing.mul_nonneg U.pos D.pos
 constructor
 · have h:=OrderedRing.mul_nonneg db (show 0≤u-d by grind)
   apply squp db ub;grind
 · intro d' u'
   have h:=OrderedRing.mul_pos (OrderedRing.mul_pos d' (show 0<u+2 by grind)) (show 0<u-d by grind)
   apply sqlt db ub;grind
/-- Assume u≥d (swap sides otherwise). The difference from
saturation is the sum of a triangle excess and an explicit
nonnegative square-root product defect. -/
theorem contact_bound {u d t a:R}(U:Magnitude u)(D:Magnitude d)(d0:0≤d)(ud:d≤u)
 (tri:u-d≤t)(a0:0≤a)(eq:a*a=rad u d t):a≤U.value+D.value:=by
 have s:=(sand U D d0 ud).1
 have ud':=U.pos;have dd:=D.pos;have ux:=U.cas;have dx:=D.cas
 have k:=OrderedRing.mul_nonneg (show 0≤t-(u-d) by grind) (show 0≤t+(u-d)+2 by grind)
 apply squp a0 (by grind)
 dsimp [rad] at eq;grind
theorem saturated {u d t a:R}(U:Magnitude u)(D:Magnitude d)(d0:0≤d)(ud:d≤u)
 (tri:u-d≤t)(a0:0≤a)(eq:a*a=rad u d t)(hit:a=U.value+D.value):
 t=u-d ∧ (d=0 ∨ d=u):=by
 have s:=(sand U D d0 ud).1;have more:=(sand U D d0 ud).2
 have ux:=U.cas;have dx:=D.cas;rw [hit] at eq;dsimp [rad] at eq
 have id:(t-(u-d))*(t+(u-d)+2) = -(2*(U.value*D.value-d*(u+2))):=by grind
 have z:t=u-d:=by
  apply Classical.byContradiction;intro q
  have inc:=OrderedRing.mul_pos (show 0<t-(u-d) by grind) (show 0<t+(u-d)+2 by grind)
  grind
 refine ⟨z,?_⟩
 by_cases h:d=0
 · exact .inl h
 · right
   apply Classical.byContradiction;intro n
   have st:=more (by grind) (by grind)
   grind
theorem lone_side {u a:R}(U:Magnitude u)(a0:0≤a)(eq:a*a=rad u 0 u):a=U.value:=by
 have h:=U.cas;have p:=U.pos;dsimp [rad] at eq
 have left:=squp a0 p (show a*a≤U.value*U.value by grind)
 have right:=squp p a0 (show U.value*U.value≤a*a by grind)
 grind
theorem matched_singlet {u a:R}(U:Magnitude u)(a0:0≤a)(eq:a*a=rad u u 0):a=U.value+U.value:=by
 have h:=U.cas;have p:=U.pos;dsimp [rad] at eq
 have left:=squp a0 (show 0≤U.value+U.value by grind) (show a*a≤(U.value+U.value)*(U.value+U.value) by grind)
 have right:=squp (show 0≤U.value+U.value by grind) a0 (show (U.value+U.value)*(U.value+U.value)≤a*a by grind)
 grind
#print axioms magnitude_strict_subadditive
#print axioms contact_bound
#print axioms saturated
#print axioms matched_singlet
end LQG.Kinematics.CollarArea
