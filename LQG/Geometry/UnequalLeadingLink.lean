import LQG.Geometry.UnequalBidiagonalGrasps
import LQG.Geometry.FourSpinLabelGap
/-! The top three entries of the true monic cut eigenpolynomials give
the returning crossing coefficient. No Wigner 6j or transform table is
used. This is the squared link, so basis signs are immaterial. -/
namespace LQG.Geometry.UnequalLeadingLink
open Lean.Grind Std
set_option maxRecDepth 8192
open LQG.Geometry.FourFaceVolumeTrace (divide)
open LQG.Geometry.LegendreSchwingerChart (cancel)
def low (c b:Rat):=b*(b+c)
def up (N a b:Rat):=(N-b)*(N-b+a)
def mu (N a e b:Rat):=b*(2*N+a+e+1-b)
def den (c e b:Rat):=2*b+c+e
def coeff (c e b:Rat):= -low c b/den c e b
def coeff2 (c e b:Rat):=low c b*low c (b-1)/(2*den c e b*(den c e b-1))
def topDiag (N a c e b:Rat):=mu N a e b+up N a (b-1)*coeff c e b-up N a b*coeff c e (b+1)
/-- Coefficient of the b−1 cut vector after the b+1 and b monic waves
were subtracted from the true crossing action. -/
def lowerReturn (N a c e b:Rat):=
 coeff c e b*mu N a e (b-1)+coeff2 c e b*up N a (b-2)-
 up N a b*coeff2 c e (b+1)-topDiag N a c e b*coeff c e b

theorem reduced (N a c e b:Rat):
 let d:=den c e b
 2*d*(d-1)*(d+1)*(mu N a e b-mu N a e (b-1))+
 d*(d+1)*low c (b-1)*up N a (b-2)+d*(d-1)*low c (b+1)*up N a b-
 2*(d-1)*(d+1)*up N a (b-1)*low c b=
 2*(b+e)*(b+c+e)*(N+b+c+e+1)*(N+a+b+c+e+1) := by
 simp only [den,up,low,mu];grind

theorem first_two (c e b:Rat) (ds:1<den c e b) :
 den c e b*coeff c e b= -low c b ∧
 (2*den c e b*(den c e b-1))*coeff2 c e b=low c b*low c (b-1) := by
 constructor
 · exact divide _ _ (by grind)
 · have d:=OrderedRing.mul_pos (show 0<2*den c e b by grind) (show 0<den c e b-1 by grind)
   exact divide _ _ (by grind)

theorem next_combination (c e b:Rat) (dp:1<den c e b):
 (2*den c e b*(den c e b+1))*(coeff c e b*coeff c e (b+1)-coeff2 c e (b+1))=
 low c b*low c (b+1) := by
 let d:=den c e b
 have eq:den c e (b+1)=d+2:=by unfold d den;grind
 have P:=first_two c e b dp
 have Q:=first_two c e (b+1) (by rw [eq];change 1<d at dp;grind)
 rw [eq] at Q
 change d*coeff c e b= _ ∧ _ at P
 have nxt:=congrArg (fun v:Rat=>coeff c e (b+1)*v) P.1
 have dp1:d+2≠0:=by change 1<d at dp;grind
 apply cancel _ _ (d+2) dp1
 change _*((2*d*(d+1))*(coeff c e b*coeff c e (b+1)-coeff2 c e (b+1)))=_
 have h:=congrArg (fun x:Rat=>d*x) Q.2
 have y:=congrArg (fun x:Rat=>2*(d+1)*low c b*x) Q.1
 grind

theorem collect (d A B H g r0 r1 r2:Rat):
 2*(d^2*(d-1)*(d+1)*(-A*g+B*r2+H*r0-r1*A^2))=
 (-2*d*(d-1)*(d+1)*g)*(d*A)+(d*(d+1)*r2)*((2*d*(d-1))*B)+
 (d*(d-1)*r0)*((2*d*(d+1))*H)-2*(d-1)*(d+1)*r1*(d*A)^2 := by grind
theorem collect2 (d L M P g r0 r1 r2:Rat):
 (-2*d*(d-1)*(d+1)*g)*(-L)+(d*(d+1)*r2)*(L*M)+
 (d*(d-1)*r0)*(L*P)-2*(d-1)*(d+1)*r1*(-L)^2 =
 L*(2*d*(d-1)*(d+1)*g+d*(d+1)*M*r2+d*(d-1)*P*r0-2*(d-1)*(d+1)*r1*L) := by grind
theorem twice (L a b c d:Rat): L*(2*a*b*c*d)=2*(L*a*b*c*d):=by grind

theorem whole (N a c e b:Rat) (dp:1<den c e b):
 (den c e b)^2*(den c e b-1)*(den c e b+1)*lowerReturn N a c e b =
 low c b*(b+e)*(b+c+e)*(N+b+c+e+1)*(N+a+b+c+e+1) := by
 let d:=den c e b;let L:=low c b;let A:=coeff c e b
 let B:=coeff2 c e b;let Ap:=coeff c e (b+1);let Bp:=coeff2 c e (b+1)
 let r0:=up N a b;let r1:=up N a (b-1);let r2:=up N a (b-2)
 let g:=mu N a e b-mu N a e (b-1)
 have v:lowerReturn N a c e b= -A*g+B*r2+(A*Ap-Bp)*r0-r1*A^2:=by
   unfold lowerReturn topDiag A B Ap Bp r0 r1 r2 g;grind
 have E:=first_two c e b dp
 change d*A= -L ∧ (2*d*(d-1))*B=L*low c (b-1) at E
 have C:=next_combination c e b dp
 change (2*d*(d+1))*(A*Ap-Bp)=L*low c (b+1) at C
 have s:=congrArg (fun x:Rat=>x^2) E.1
 have k:=reduced N a c e b
 change 2*d*(d-1)*(d+1)*g+d*(d+1)*low c (b-1)*r2+d*(d-1)*low c (b+1)*r0-
    2*(d-1)*(d+1)*r1*L=_ at k
 change d^2*(d-1)*(d+1)*lowerReturn N a c e b=L*(b+e)*(b+c+e)*(N+b+c+e+1)*(N+a+b+c+e+1)
 apply cancel _ _ 2 (by decide)
 rw [v,collect,E.1,E.2,C,collect2,k,twice]

/-- Product of the two return amplitudes of i[M01,M02] is the double
Heron factor in envelope coordinates, not just equal/paired faces. -/
theorem physical_bond (N a c e b:Rat) (dp:1<den c e b):
 ((den c e b)^2-1)*((den c e b)^2*up N a (b-1)*lowerReturn N a c e b)=
 (b*(b+c)*(b+e)*(b+c+e))*
 ((N+1-b)*(N+a+1-b)*(N+b+c+e+1)*(N+a+b+c+e+1)) := by
 have t:=whole N a c e b dp
 calc _=up N a (b-1)*((den c e b)^2*(den c e b-1)*(den c e b+1)*lowerReturn N a c e b):=by grind
      _=_:=by rw [t];simp only [low,up];grind
#print axioms whole
#print axioms physical_bond
end LQG.Geometry.UnequalLeadingLink
