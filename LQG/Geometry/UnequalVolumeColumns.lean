import LQG.Geometry.UnequalJacobiCrossing
import LQG.Geometry.UnequalMeasuredChart
/-! Exact signed three-flux column on the complete any-spin shape chart;
the scalar parts of M01, M02 commute out. This works at k_min=0,
at the last upper edge, and with half-integral physical cut labels. -/
namespace LQG.Geometry.UnequalVolumeColumns
open Lean.Grind Std LQG.Geometry.UnequalJacobiWaves LQG.Geometry.UnequalJacobiCrossing
open LQG.Geometry.LegendreSchwingerChart (cancel)
def K (c:Nat) (g:Rat) (f:Nat→Rat) (r:Nat):Rat:= -(r:Rat)*((r:Rat)+g+1)*f r+den c r*f (r+1)
def eigen (g k:Rat):= -k*(k+g+1)
def sgn (c:Nat) (n a e:Rat) (f:Nat→Rat) (r:Nat):Rat:=
 let g:=(c:Rat)+e
 K c g (Y n a e f) r-Y n a e (K c g f) r
def high (n a c g k:Rat):=R n a k*(k+c+1)*(k+g+1)
def low (n a e g k:Rat):=k*(k+e)*(n+k+g+1)*(n+a+k+g+1)
theorem diag (c:Nat) (g k:Rat):
 K c g (P c g k)=fun r=>eigen g k*P c g k r:=by
 funext r;unfold K eigen;rw [step];grind
theorem klinear (c:Nat) (g U V:Rat) (p q f:Nat→Rat) (r:Nat):
 K c g (fun i=>U*(p i-f i)+V*(q i-f i)) r=
 U*(K c g p r-K c g f r)+V*(K c g q r-K c g f r):=by unfold K;grind
theorem scaled (c:Nat) (g w:Rat) (f:Nat→Rat) (r:Nat):
 w*K c g f r=K c g (fun i=>w*f i) r:=by unfold K;grind
theorem yscaled (n a e w:Rat) (f:Nat→Rat) (r:Nat):
 Y n a e (fun i=>w*f i) r=w*Y n a e f r:=by cases r <;> simp only [Y] <;> grind
theorem elementary (A B x y z P Q F:Rat):
 A*(x*P-y*F)+B*(z*Q-y*F)-y*(A*(P-F)+B*(Q-F))=
 A*(x-y)*P+B*(z-y)*Q:=by grind
/-- Taking the actual commutator cancels the unknown diagonal, not
a fitted zero. P and Q may be any two cut modes. -/
theorem transfer (c:Nat) (n a e b x y w U V:Rat) (P Q F:Nat→Rat)
 (basis:K c ((c:Rat)+e) P=(fun i=>x*P i) ∧ K c ((c:Rat)+e) F=(fun i=>b*F i) ∧ K c ((c:Rat)+e) Q=(fun i=>y*Q i))
 (cross:∀i,w*Y n a e F i=U*(P i-F i)+V*(Q i-F i)) (r:Nat):
 w*sgn c n a e F r=U*(x-b)*P r+V*(y-b)*Q r:=by
 let g:=(c:Rat)+e
 have eq: (fun i=>w*Y n a e F i)=(fun i=>U*(P i-F i)+V*(Q i-F i)):=funext cross
 have a1:=scaled c g w (Y n a e F) r;rw [eq,klinear,basis.1,basis.2.1,basis.2.2] at a1
 have a2:=cross r
 have q:Y n a e (K c g F) r=b*Y n a e F r:=by rw [basis.2.1,yscaled]
 change w*(K c g (Y n a e F) r-Y n a e (K c g F) r)=_
 calc _=w*K c g (Y n a e F) r-b*(w*Y n a e F r):=by rw [q];grind
      _=_:=by rw [a1,a2];exact elementary _ _ _ _ _ _ _ _

theorem algebra (n a c e k P Q:Rat):let g:=c+e;let d:=2*k+g
 (U n a c g k*(k+g+1))*(eigen g (k+1)-eigen g k)*P+
 (V n a e g k*k)*(eigen g (k-1)-eigen g k)*Q=
 (d*(d+2))*(high n a c g k*P-low n a e g k*Q):=by
 have a1:eigen (c+e) (k+1)-eigen (c+e) k= -(2*k+(c+e)+2):=by unfold eigen;grind
 have a2:eigen (c+e) (k-1)-eigen (c+e) k=2*k+(c+e):=by unfold eigen;grind
 simp only [a1,a2,U,V,high,low];grind

theorem nonzero_column (c:Nat) (n a e k:Rat) (pos:0<2*k+((c:Rat)+e)) (r:Nat):
 let g:=(c:Rat)+e
 (2*k+g+1)*sgn c n a e (P c g k) r=
 high n a c g k*P c g (k+1) r-low n a e g k*P c g (k-1) r:=by
 let g:=(c:Rat)+e;let d:=2*k+g
 let A:=U n a c g k*(k+g+1);let B:=V n a e g k*k
 have h (i:Nat):D g k*Y n a e (P c g k) i=
 A*(P c g (k+1) i-P c g k i)+B*(P c g (k-1) i-P c g k i):=by
   change _=(U n a c g k*(k+g+1))*_+(V n a e g k*k)*_
   have t:=crossing n a e c k i
   exact t.trans (by grind)
 have tr:=transfer c n a e (eigen g k) (eigen g (k+1)) (eigen g (k-1)) (D g k) A B
   (P c g (k+1)) (P c g (k-1)) (P c g k)
   ⟨diag _ _ _,diag _ _ _,diag _ _ _⟩ h r
 change 0<d at pos
 apply cancel _ _ (d*(d+2)) (by have v:=OrderedRing.mul_pos pos (show 0<d+2 by grind);grind)
 calc _=D g k*sgn c n a e (P c g k) r:=by unfold D;change (d*(d+2))*((d+1)*_)=d*(d+1)*(d+2)*_;grind
      _=_:=tr.trans (algebra _ _ _ _ _ _ _)

theorem zero_column (c:Nat) (n a e:Rat) (gp:0≤(c:Rat)+e) (r:Nat):
 let g:=(c:Rat)+e
 sgn c n a e (P c g 0) r=R n a 0*((c:Rat)+1)*P c g 1 r:=by
 let g:=(c:Rat)+e;let A:= -R n a 0*((c:Rat)+1)
 have h (i:Nat):(g+2)*Y n a e (P c g 0) i=A*(P c g 1 i-P c g 0 i)+0*(P c g 0 i-P c g 0 i):=by
    have z:=origin n a e c i;change _=A*_ at z;rw [z];grind
 have tr:=transfer c n a e (eigen g 0) (eigen g 1) (eigen g 0) (g+2) A 0
   (P c g 1) (P c g 0) (P c g 0) ⟨diag _ _ _,diag _ _ _,diag _ _ _⟩ h r
 apply cancel _ _ (g+2) (by change 0≤g at gp;grind)
 rw [tr];simp only [eigen,A];grind
#print axioms zero_column
#print axioms nonzero_column
end LQG.Geometry.UnequalVolumeColumns
