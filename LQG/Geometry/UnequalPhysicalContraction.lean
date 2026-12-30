import LQG.Geometry.UnequalShapeGram
import LQG.Geometry.PairedSpinorLift
/-! Genuine two-colour Schwinger mixed derivatives on an arbitrary
four-label matching monomial. All six multiplicities are independent
and exterior spinors can coincide; no division by an invariant bracket. -/
namespace LQG.Geometry.UnequalPhysicalContraction
open Std Lean.Grind LQG.Geometry.SchwingerShapeReduction LQG.Geometry.FourSpinorJets
open LQG.Geometry.PairedSpinorLift (powerJet jet_rule)
open LQG.Geometry.EqualSpinShapeTransfer (first second euler1 euler2 eulerSq)
variable {R:Type} [CommRing R]
attribute [local instance] Semiring.natCast
def tailJ (s t:Nat) (z:Leg→Bool→J R) (p:Leg):J R:=
 jm (powerJet s (detJ z p .c)) (powerJet t (detJ z p .d))
def val (s t:Nat) (z:Boundary R) (p:Leg):=
 bracket z p .c^s*bracket z p .d^t
def gradC (s t:Nat) (z:Boundary R) (p:Leg):=first s (bracket z p .c)*(bracket z p .d)^t
def gradD (s t:Nat) (z:Boundary R) (p:Leg):=(bracket z p .c)^s*first t (bracket z p .d)
def dx (s t:Nat) (z:Boundary R) (p:Leg):=gradC s t z p*z .c true+gradD s t z p*z .d true
def dy (s t:Nat) (z:Boundary R) (p:Leg):= -(gradC s t z p*z .c false+gradD s t z p*z .d false)
def detAB (z:Boundary R):=bracket z .a .b
def detCD (z:Boundary R):=bracket z .c .d

theorem tailjet (s t:Nat) (z:Boundary R) (b:Bool):
 tailJ s t (tangent z .ab b) .a=⟨val s t z .a,if b then dy s t z .a else dx s t z .a,0,0⟩ ∧
 tailJ s t (tangent z .ab b) .b=⟨val s t z .b,0,if b then dx s t z .b else dy s t z .b,0⟩ := by
 cases b <;> constructor <;>
  simp [tailJ,val,gradC,gradD,dx,dy,jet_rule,detJ,jm,js,tangent,left,right,bracket,J.mk.injEq] <;>
  repeat (first | apply And.intro | grind)

theorem legEuler (s t:Nat) (z:Boundary R) (p:Leg):
 z p false*dx s t z p+z p true*dy s t z p=((s:R)+(t:R))*val s t z p := by
 have es:=euler1 s (bracket z p .c);have et:=euler1 t (bracket z p .d)
 calc _= (bracket z p .c * first s (bracket z p .c))*(bracket z p .d)^t+
        (bracket z p .c)^s*(bracket z p .d * first t (bracket z p .d)):=by
          unfold dx dy gradC gradD bracket;grind
      _=_:=by rw [es,et];unfold val;grind

theorem exterior (s t u v:Nat) (z:Boundary R):
 dx s t z .a*dy u v z .b-dy s t z .a*dx u v z .b=
 detCD z*(gradC s t z .a*gradD u v z .b-gradD s t z .a*gradC u v z .b):=by
 unfold dx dy detCD bracket;grind

def packet (r s t u v w:Nat) (z:Leg→Bool→J R):J R:=
 jm (jm (powerJet r (detJ z .a .b)) (tailJ s t z .a))
    (jm (tailJ u v z .b) (powerJet w (detJ z .c .d)))
def physical (r s t u v w:Nat) (z:Boundary R):=
 detAB z*((packet r s t u v w (tangent z .ab false)).h-
          (packet r s t u v w (tangent z .ab true)).h)

theorem detjets (z:Boundary R) :
 detJ (tangent z .ab false) .a .b=⟨detAB z,z .b true,z .a false,1⟩ ∧
 detJ (tangent z .ab true) .a .b=⟨detAB z,-z .b false,-z .a true,-1⟩ ∧
 detJ (tangent z .ab false) .c .d=jc (detCD z) ∧
 detJ (tangent z .ab true) .c .d=jc (detCD z) := by
 simp [detJ,tangent,detAB,detCD,bracket,js,jm,jc,left,right,J.mk.injEq];grind

theorem split_actual (r s t u v w:Nat) (z:Boundary R):
 physical r s t u v w z=
 (detCD z)^w*((((r:R)*((r:R)+1))*((detAB z)^r))*(val s t z .a*val u v z .b)
 +(detAB z*first r (detAB z))*(
  (z .a false*dx s t z .a+z .a true*dy s t z .a)*val u v z .b+
  (z .b false*dx u v z .b+z .b true*dy u v z .b)*val s t z .a)
 +(detAB z)^(r+1)*(dx s t z .a*dy u v z .b-dy s t z .a*dx u v z .b)) := by
 obtain ⟨ab,ba,cd,dc⟩:=detjets z
 have a:=euler1 r (detAB z);have b:=eulerSq r (detAB z)
 have core:(2*(detAB z)*first r (detAB z)+(detAB z)^2*second r (detAB z))=
    ((r:R)*((r:R)+1))*(detAB z)^r:=by grind
 have xy:z .a false*z .b true-z .a true*z .b false=detAB z:=rfl
 unfold physical packet
 rw [(tailjet s t z false).1,(tailjet u v z false).2,(tailjet s t z true).1,(tailjet u v z true).2,ab,ba,cd,dc]
 simp only [jet_rule,jm,jc,Semiring.pow_succ]
 grind

theorem monomial (r s t u v w:Nat) (z:Boundary R):
 physical r s t u v w z=
 (detCD z)^w*((r:R)*((r:R)+(s:R)+(t:R)+(u:R)+(v:R)+1)*
  ((detAB z)^r*val s t z .a*val u v z .b)+
  ((detAB z)^(r+1)*detCD z)*(gradC s t z .a*gradD u v z .b-gradD s t z .a*gradC u v z .b)) := by
 rw [split_actual,legEuler,legEuler,exterior,euler1];grind
#print axioms monomial
end LQG.Geometry.UnequalPhysicalContraction
