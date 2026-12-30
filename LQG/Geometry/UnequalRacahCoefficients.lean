import LQG.Geometry.UnequalBidiagonalGrasps
/-! Independent shifts of the signed pair-grasp commutator in the
general four-spin chart. Polynomial identities include its two endpoints. -/
namespace LQG.Geometry.UnequalRacahCoefficients
open Lean.Grind Std
variable {R:Type} [CommRing R]
set_option maxRecDepth 8192
def d (c e j:R):=(2*j+c+e)*(2*j+c+e+2)
def u (c j:R):= -4*(j+1)*(j+c+1)
def m (n a e j:R):=j*(2*n+a+e+1-j)
def t (n a j:R):=(n-j+1)*(n+a-j+1)
def mid (u t:R→R) (j:R):=u j*t (j+1)-t j*u (j-1)
def ca (n a c e:R):R:=4*(a*c-a*e-2*a*n+c^2+c*e+2*c*n+2*c-2*e*n-2*n^2)
def cb (n a c e:R):R:= -2*(c-e)*(c+e)*(c+e+2*n+2)*(2*a+c+e+2*n+2)
theorem behind (c e j:R):(d c e j-d c e (j-1))^2=8*(d c e j+d c e (j-1)):=by unfold d;grind
theorem ahead (n a e j:R):m n a e (j+1+1)-2*m n a e (j+1)+m n a e j= -2:=by unfold m;grind
theorem side (n a c e j:R):
 (d c e j-d c e (j+1))*(m n a e (j+1)-m n a e j)+
 (mid (u c) (t n a) (j+1)-mid (u c) (t n a) j)=
 8*(m n a e j+m n a e (j+1))-2*(d c e j+d c e (j+1))+ca n a c e:=by
 simp only [d,m,mid,u,t,ca];grind
theorem center (n a c e j:R):
 u c j*t n a (j+1)*(d c e (j+1)-d c e j)-t n a j*u c (j-1)*(d c e j-d c e (j-1))=
 8*(2*d c e j*m n a e j+u c j*t n a (j+1)+t n a j*u c (j-1))-
 2*(d c e j)^2+ca n a c e*d c e j+cb n a c e:=by
 simp only [d,m,u,t,ca,cb];grind
#print axioms center
end LQG.Geometry.UnequalRacahCoefficients
