import LQG.Geometry.FiniteBendingMotion
/-! Actual cut-Casimir exchange evolution, not the linear-in-j bending
clock. The adjacent sectors shear at different frequencies; only their
parity controls exact synchronized geometric recurrences. -/
namespace LQG.Geometry.CasimirBendingClock
open Std Lean.Grind LQG.Geometry.FiniteBendingMotion LQG.Geometry.CrossCutShapeBand
open LQG.Geometry.CutCasimirTransport LQG.Geometry.MagneticCutTransitions
open LQG.Geometry.CutTransitionElements (scalarLin)
open LQG.Geometry.LabeledPauliEdges (Wf)
variable {R:Type} [CommRing R]
attribute [local instance] Ring.intCast
def E (p:Nat) := p*(p+2)
theorem adj (p:Nat):E (p+2)=E p+4*(p+2) := by unfold E;grind

def motion (p q:Nat) (a z w:R):R:=main p q a+z^(4*(q+2))*up p q a+w^(4*q)*down p q a
theorem row (p q:Nat) (a z w:R) (inv:z*w=1)
 (sp:¬(p=q ∨ p=q+2 ∨ q=p+2)→a=0) :
 z^(E p)*w^(E q)*a=motion p q a z w := by
 by_cases m:p=q
 · subst q;rw [pow_pair z w inv];simp only [motion,main,up,down,ite_true,
    show ¬p=p+2 by omega,ite_false];grind
 · by_cases u:p=q+2
   · subst p
     have e:=pow_pair z w inv (E q)
     simp only [adj,Semiring.pow_add,motion,main,up,down,ite_true,show ¬q+2=q by omega,
      show ¬q=q+2+2 by omega,ite_false];grind
   · by_cases d:q=p+2
     · subst q
       have e:=pow_pair z w inv (E p)
       simp only [adj,Semiring.pow_add,motion,main,up,down,ite_true,show ¬p=p+2 by omega,
        show ¬p=p+2+2 by omega,ite_false];grind
     · rw [sp (by omega)];simp [motion,main,up,down,m,u,d];grind

theorem fourth (z:R) (q:Nat):z^(4*q)=(z^4)^q:=by
 induction q with
 | zero=>simp [Semiring.pow_zero]
 | succ q ih=>rw [show 4*(q+1)=4*q+4 by omega,Semiring.pow_add,ih,Semiring.pow_succ (z^4) q]

/-- With z=exp(i t/(8k)), H=C/(2k), z^4=w^4=e at a recurrence:
e=1 at t=4pi k, e=-1 at t=2pi k; q=2j has fixed cut parity. -/
theorem recurrence (p q:Nat) (a z w e:R) (z4:z^4=e) (w4:w^4=e) (ee:e*e=1) :
 motion p q a z w=main p q a+e^q*(up p q a+down p q a) := by
 rw [motion,fourth _ (q+2),fourth _ q,z4,w4,Semiring.pow_add]
 have e2:e^2=1:=by grind
 rw [e2];grind

variable {A:Type} [DecidableEq A]
/-- This is the time-dependent *genuine* magnetic grasp, with arbitrary
spectators and intertwiners on the two sides of the cut. -/
theorem physical (i h:R) (ii:i*i= -1) (hh:2*h=1) (u v w:List A)
 (hv:v.Nodup) (hw:w.Nodup) (hu:∀a,a∈u→a∈v) (ds:∀b,b∈v→b∉w)
 (p q:Nat) (src tar:R) (F:Wf A R→R) (lf:scalarLin F) (ψ:Wf A R)
 (hs:4*src=(cas4 q:R)) (ht:4*tar=(cas4 p:R))
 (ks:cas (J i h v) ψ=sm src ψ) (kt:∀g,F (cas (J i h v) g)=tar*F g)
 (tf:∀(b:Int)(x:R),b≠0→(b:R)*x=0→x=0) (z t:R) (zt:z*t=1):
 let x:=F (D i h u w ψ)
 z^(E p)*t^(E q)*x=motion p q x z t := by
 apply row _ _ _ _ _ zt
 exact nearest i h ii hh u v w hv hw hu ds F lf ψ src tar p q hs ht ks kt tf
#print axioms physical
#print axioms recurrence
end LQG.Geometry.CasimirBendingClock
