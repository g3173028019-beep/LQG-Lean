import LQG.Geometry.CrossCutShapeBand
/-! Exact kinematical shape motion for the quantum bending generator
B=sqrt(C+1/4)-1/2 (spectrum j). For any crossing dihedral product the
rotated matrix element has only frequencies 0,+1,-1, through every
multiplicity sector. No assumption of tridiagonality for the physical
grasp is made in the application. This is not Hamiltonian-constraint
evolution. -/
namespace LQG.Geometry.FiniteBendingMotion
open Lean.Grind LQG.Geometry.CutCasimirTransport
open LQG.Geometry.MagneticCutTransitions LQG.Geometry.CrossCutShapeBand
open LQG.Geometry.CutTransitionElements (scalarLin)
open LQG.Geometry.LabeledPauliEdges (Wf)
variable {A B R:Type} [CommRing R]
attribute [local instance] Ring.intCast

def main (p q:Nat) (x:R):R:=if p=q then x else 0
def up (p q:Nat) (x:R):R:=if p=q+2 then x else 0
def down (p q:Nat) (x:R):R:=if q=p+2 then x else 0

theorem pow_pair (z w:R) (inv:z*w=1) (n:Nat):z^n*w^n=1 := by
 induction n with
 | zero=>rw [Semiring.pow_zero,Semiring.pow_zero];grind
 | succ n ih=>
   rw [Semiring.pow_succ,Semiring.pow_succ]
   calc _=(z^n*w^n)*(z*w):=by grind
        _=1:= by rw [ih,inv];grind

/-- z=exp(iθ/2), w=exp(-iθ/2), labels p,q twice the spins;
each nonzero transition picks up 1,z²,or w². -/
theorem row (p q:Nat) (x z w:R) (inv:z*w=1)
 (band:¬(p=q ∨ p=q+2 ∨ q=p+2)→x=0):
 z^p*w^q*x=main p q x+z^2*up p q x+w^2*down p q x := by
 by_cases H:p=q
 · subst q;rw [pow_pair z w inv];simp only [main,up,down,ite_true,
     show ¬p=p+2 by omega,ite_false];grind
 · by_cases U:p=q+2
   · subst p
     have e:=pow_pair z w inv q
     simp only [main,up,down,ite_true,show ¬q+2=q by omega,show ¬q=q+2+2 by omega,
       ite_false,Semiring.pow_add];grind
   · by_cases L:q=p+2
     · subst q;have e:=pow_pair z w inv p
       simp only [main,up,down,ite_true,show ¬p=p+2 by omega,show ¬p=p+2+2 by omega,
        ite_false,Semiring.pow_add];grind
     · have x0:=band (by omega)
       simp only [main,up,down,H,U,L,ite_false,x0];grind

/-- The two sums can be arbitrary finite spectral wave packets with
complex bra/ket coefficients already folded into amp. Repeated spin
labels (magnetic and intertwiner multiplicities) are allowed. -/
def read (L:List A) (f:A→R):R:=(L.map f).sum
theorem summation (L:List A) (f g k:A→R) (c d:R):
 read L (fun a=>f a+c*g a+d*k a)=read L f+c*read L g+d*read L k := by
 induction L with
 | nil=>simp [read];grind
 | cons a L ih=>simp only [read,List.map_cons,List.sum_cons] at *;grind

theorem wave (L:List A) (p q:A→Nat) (amp:A→R) (z w:R) (inv:z*w=1)
 (support:∀a∈L,¬(p a=q a ∨ p a=q a+2 ∨ q a=p a+2)→amp a=0):
 read L (fun a=>z^(p a)*w^(q a)*amp a)=read L (fun a=>main (p a) (q a) (amp a))
  +z^2*read L (fun a=>up (p a) (q a) (amp a))+w^2*read L (fun a=>down (p a) (q a) (amp a)) := by
 rw [←summation];unfold read
 apply congrArg List.sum;apply List.map_congr_left;intro a ha
 exact row _ _ _ _ _ inv (support _ ha)

variable [DecidableEq B]
/-- Direct statement for the magnetic grasp. F_a and ψ_a can be
any finite set of spectral bra/ket terms of the physical packet,
with no imposed selection rule. -/
theorem magnetic_motion (i h:R) (ii:i*i= -1) (hh:2*h=1) (u v w:List B)
 (hv:v.Nodup) (hw:w.Nodup) (hu:∀a,a∈u→a∈v) (ds:∀b,b∈v→b∉w)
 (L:List A) (p q:A→Nat) (src tar:A→R)
 (F:A→Wf B R→R) (LF:∀a∈L,scalarLin (F a)) (ψ:A→Wf B R)
 (Hs:∀a∈L,4*src a=(cas4 (q a):R)) (Ht:∀a∈L,4*tar a=(cas4 (p a):R))
 (ket:∀a∈L,cas (J i h v) (ψ a)=sm (src a) (ψ a))
 (bra:∀a∈L,∀f,F a (cas (J i h v) f)=tar a*F a f)
 (tf:∀(b:Int)(x:R),b≠0→(b:R)*x=0→x=0)
 (z t:R) (inv:z*t=1):
 let amp:=fun a=>F a (D i h u w (ψ a))
 read L (fun a=>z^(p a)*t^(q a)*amp a)=read L (fun a=>main (p a) (q a) (amp a))
  +z^2*read L (fun a=>up (p a) (q a) (amp a))+t^2*read L (fun a=>down (p a) (q a) (amp a)) := by
 apply wave L p q _ z t inv
 intro a ha
 exact nearest i h ii hh u v w hv hw hu ds (F a) (LF a ha) (ψ a) (src a) (tar a)
  (p a) (q a) (Hs a ha) (Ht a ha) (ket a ha) (bra a ha) tf

#print axioms wave
#print axioms magnetic_motion
end LQG.Geometry.FiniteBendingMotion
