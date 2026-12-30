import LQG.Geometry.UnequalRacahCoefficients
/-! Exact double commutator of the general four-spin cut and the crossed
pair grasp. No adjunction, CG recoupling or tridiagonal ansatz is used. -/
namespace LQG.Geometry.UnequalRacahBand
open Lean.Grind Std LQG.Geometry.UnequalRacahCoefficients
variable {R:Type} [CommRing R]
set_option maxRecDepth 8192
def P (d u:R→R) (f:R→R) (j:R):R:=d j*f j+u j*f (j+1)
def M (m t:R→R) (f:R→R) (j:R):R:=m j*f j+t j*f (j-1)
def X (c e:R):=(P (d c e) (u c))
def Y (n a e:R):=(M (m n a e) (t n a))
def C (d u m t:R→R) (f:R→R) (j:R):R:=t j*(d j-d (j-1))*f (j-1)+mid u t j*f j+
 u j*(m (j+1)-m j)*f (j+1)
theorem indices (j:R): j+1-1=j ∧ j-1+1=j:=by constructor <;> grind
theorem comm (d u m t:R→R) (f:R→R) (j:R):
 P d u (M m t f) j-M m t (P d u f) j=C d u m t f j:=by
 simp only [P,M,C,mid,(indices j).1,(indices j).2];grind
theorem shifts (d u m t:R→R) (f:R→R) (j:R):
 P d u (C d u m t f) j-C d u m t (P d u f) j=
 t j*(d j-d (j-1))^2*f (j-1)+
 (u j*t (j+1)*(d (j+1)-d j)-t j*u (j-1)*(d j-d (j-1)))*f j+
 u j*((d j-d (j+1))*(m (j+1)-m j)+(mid u t (j+1)-mid u t j))*f (j+1)+
 u j*u (j+1)*(m (j+1+1)-2*m (j+1)+m j)*f (j+1+1):=by
 simp only [P,C,(indices j).1,(indices j).2];grind
theorem back (d u m t:R→R) (A B:R) (f:R→R) (j:R):
 t j*(8*(d j+d (j-1)))*f (j-1)+
 (8*(2*d j*m j+u j*t (j+1)+t j*u (j-1))-2*(d j)^2+A*d j+B)*f j+
 u j*(8*(m j+m (j+1))-2*(d j+d (j+1))+A)*f (j+1)+
 u j*u (j+1)*(-2)*f (j+1+1)=
 8*(P d u (M m t f) j+M m t (P d u f) j)-2*P d u (P d u f) j+A*P d u f j+B*f j:=by
 simp only [P,M,(indices j).1,(indices j).2];grind
theorem pdiff (d u:R→R) (g h:R→R) (j:R):
 P d u (fun k=>g k-h k) j=P d u g j-P d u h j:=by unfold P;grind
theorem equ (p q r:R):p-2*q+r=(p-q)-(q-r):=by grind
theorem relation (n a c e:R) (f:R→R) (j:R):
 let x:=X c e;let y:=Y n a e
 x (x (y f)) j-2*x (y (x f)) j+y (x (x f)) j =
 8*(x (y f) j+y (x f) j)-2*x (x f) j+ca n a c e*x f j+cb n a c e*f j := by
 let D:=d c e;let U:=u c;let L:=m n a e;let T:=t n a;
 let x:=P D U;let y:=M L T
 have k:=shifts D U L T f j
 have E0:=center n a c e j;have E1:=side n a c e j
 have Em:=behind c e j;have Ep:=ahead n a e j
 change (D j-D (j-1))^2= _ at Em
 change U j*T (j+1)*(D (j+1)-D j)-T j*U (j-1)*(D j-D (j-1))=_ at E0
 change (D j-D (j+1))*(L (j+1)-L j)+(mid U T (j+1)-mid U T j)=_ at E1
 change L (j+1+1)-2*L (j+1)+L j=_ at Ep
 rw [Em,E0,E1,Ep] at k
 have ans: x (C D U L T f) j-C D U L T (x f) j=
   8*(x (y f) j+y (x f) j)-2*x (x f) j+ca n a c e*x f j+cb n a c e*f j:=
    k.trans (back D U L T _ _ _ _)
 have cf:C D U L T f=(fun k=>x (y f) k-y (x f) k):=funext fun k=>(comm D U L T f k).symm
 rw [cf,←comm] at ans
 change P D U _ j-(_-_)=_ at ans
 rw [pdiff] at ans
 change x (x (y f)) j-2*x (y (x f)) j+y (x (x f)) j=_
 exact (equ _ _ _).trans ans
#print axioms relation
end LQG.Geometry.UnequalRacahBand
