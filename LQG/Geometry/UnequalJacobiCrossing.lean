import LQG.Geometry.UnequalJacobiWaves
/-! The genuine crossing pair, written in the cut's Jacobi eigenwaves.
Both coefficients and the lost diagonal are fixed directly by the
magnetic contractions; no band assumption is an input. -/
namespace LQG.Geometry.UnequalJacobiCrossing
open Lean.Grind Std LQG.Geometry.UnequalJacobiWaves
open LQG.Geometry.LegendreSchwingerChart (cancel)
set_option maxRecDepth 8192
def R (n a k:Rat):=(n-k)*(n+a-k)
def Y (n a e:Rat) (f:Nat→Rat):Nat→Rat
 | 0=>0 | r+1=>((r:Rat)+1)*(2*n+a+e-(r:Rat))*f (r+1)+R n a (r:Rat)*f r
def D (g k:Rat):=(2*k+g)*(2*k+g+1)*(2*k+g+2)
def U (n a c g k:Rat):= -(2*k+g)*R n a k*(k+c+1)
def V (n a e g k:Rat):= -(2*k+g+2)*(k+e)*(n+k+g+1)*(n+a+k+g+1)
theorem reduced (n a c e k r:Rat):let g:=c+e
 (2*k+g+1)*(-(2*n+a+e-r)*(k-r)*(k+g+r+1)+R n a r*(r+c+1))=
 R n a k*(k+c+1)*(k+g+r+1)-(k+e)*(n+k+g+1)*(n+a+k+g+1)*(k-r) := by
 simp only [R];grind

theorem posdiff (c:Nat) (g k:Rat) (r:Nat):
 den c r*((k+g+1)*(P c g (k+1) (r+1)-P c g k (r+1)))=
 -(2*k+g+2)*((r:Rat)+1)*(k+g+(r:Rat)+1)*P c g k r:=by
 calc _=(k+g+1)*(den c r*P c g (k+1) (r+1))-(k+g+1)*(den c r*P c g k (r+1)):=by grind
      _=_:=by rw [up,step];grind
theorem negdiff (c:Nat) (g k:Rat) (r:Nat):
 den c r*(k*(P c g (k-1) (r+1)-P c g k (r+1)))=
 (2*k+g)*((r:Rat)+1)*(k-(r:Rat))*P c g k r:=by
 calc _=k*(den c r*P c g (k-1) (r+1))-k*(den c r*P c g k (r+1)):=by grind
      _=_:=by rw [dn,step];grind

theorem algebra (n a c e k r H:Rat):let g:=c+e
 D g k*((r+1)*(2*n+a+e-r)*(-(k-r)*(k+g+r+1)*H)+R n a r*((r+1)*(r+c+1))*H)=
 U n a c g k*(-(2*k+g+2)*(r+1)*(k+g+r+1)*H)+V n a e g k*((2*k+g)*(r+1)*(k-r)*H):=by
 let g:=c+e;let d:=2*k+g
 have key:=reduced n a c e k r
 let L:=(2*n+a+e-r)*(k-r)*(k+g+r+1);let T:=R n a r*(r+c+1)
 let I:=R n a k*(k+c+1)*(k+g+r+1);let J:=(k+e)*(n+k+g+1)*(n+a+k+g+1)*(k-r)
 change (d+1)*(- (2*n+a+e-r)*(k-r)*(k+g+r+1)+T)=I-J at key
 have re:(d+1)*(-L+T)=I-J:=by
   change (d+1)*(-((2*n+a+e-r)*(k-r)*(k+g+r+1))+T)=I-J
   rw [←key];grind
 let fact:=d*(d+2)*(r+1)*H
 calc _=fact*((d+1)*(-L+T)):=by dsimp only [D,L,T,fact,d,g];grind
      _=fact*(I-J):=by rw [re]
      _=_:=by dsimp only [U,V,I,J,fact,d,g];grind

/-- At k=0,g=0 the common cleared denominator vanishes; the separate
zero-row theorem avoids making any inference from that identity. -/
theorem crossing (n a e:Rat) (c:Nat) (k:Rat) (r:Nat):
 let g:=(c:Rat)+e
 D g k*Y n a e (P c g k) r=
 U n a c g k*((k+g+1)*(P c g (k+1) r-P c g k r))+
 V n a e g k*(k*(P c g (k-1) r-P c g k r)):=by
 let g:=(c:Rat)+e
 cases r with
 | zero=>simp only [Y,P];grind
 | succ r=>
   apply cancel _ _ (den c r) (by have q:=pos c r;grind)
   change den c r*(D g k*_)=den c r*(U n a c g k*_+V n a e g k*_)
   calc _=D g k*(((r:Rat)+1)*(2*n+a+e-(r:Rat))*(den c r*P c g k (r+1))+
              R n a (r:Rat)*den c r*P c g k r):=by simp only [Y];grind
        _=U n a c g k*(-(2*k+g+2)*((r:Rat)+1)*(k+g+(r:Rat)+1)*P c g k r)+
          V n a e g k*((2*k+g)*((r:Rat)+1)*(k-(r:Rat))*P c g k r):=by
            rw [step];exact algebra n a c e k r (P c g k r)
        _=_:=by rw [←posdiff,←negdiff];grind

/-- Even a zero-area intermediate spin carries the outgoing physical
crossing amplitude. This includes g=c=e=0 without singular division. -/
theorem origin (n a e:Rat) (c:Nat) (r:Nat):
 let g:=(c:Rat)+e
 (g+2)*Y n a e (P c g 0) r=
 -R n a 0*((c:Rat)+1)*(P c g 1 r-P c g 0 r):=by
 let g:=(c:Rat)+e
 cases r with
 | zero=>simp only [Y,P];grind
 | succ r=>
   cases r with
   | zero=>
     have q:=step c g 1 0;have z:=step c g 0 0;have d:=pos c 0
     simp only [den,P,Semiring.natCast_zero] at q z d
     change (g+2)*((0+1)*(2*n+a+e-0)*P c g 0 1+R n a 0*1)= -R n a 0*((c:Rat)+1)*(P c g 1 1-P c g 0 1)
     have ov:=support c 0 g 1 (by decide);simp only [Semiring.natCast_zero] at ov;rw [ov]
     have h:=step c g 1 0;change ((0+1)*(0+(c:Rat)+1))*P c g 1 1= -((1:Rat)-0)*(1+g+0+1)*1 at h
     calc _= -R n a 0*((((0:Rat)+1)*(0+(c:Rat)+1))*P c g 1 1):=by rw [h];grind
          _=_:=by grind
   | succ r=>
     have s:=support c 0 g (r+1) (by omega);have t:=support c 0 g (r+1+1) (by omega)
     have p:=support c 1 g (r+1+1) (by omega)
     simp only [Semiring.natCast_zero,Semiring.natCast_one] at s t p
     change (g+2)*(_*P c g 0 (r+1+1)+_*P c g 0 (r+1))= -R n a 0*((c:Rat)+1)*(P c g 1 (r+1+1)-P c g 0 (r+1+1))
     rw [s,t,p];grind
#print axioms crossing
#print axioms origin
end LQG.Geometry.UnequalJacobiCrossing
