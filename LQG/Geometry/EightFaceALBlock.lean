import LQG.Geometry.DressedCollectiveGenerator
/-! An actual spin-independent nonzero AL block for an eight-edge
configuration with four co-oriented pairs. Its raw signed orientation
sum, before convention-dependent AL units, has Q²=3 on the
tetrahedral-ray embedding even if *every* edge spin diverges. -/
namespace LQG.Geometry.EightFaceALBlock
open Lean.Grind Std
open LQG.Geometry.SchwingerShapeReduction (Leg)
open LQG.Geometry.CoherentMatchingTensor (bracket)
open LQG.Geometry.ComplexFrameProjection (Frame det act)
open LQG.Geometry.FourRaySpinorDressing
open LQG.Geometry.DressedFourRayGrasps (Axis idF idunit units pauli Pair D bond01 bond02)
variable {R:Type} [CommRing R]
inductive Other | ad | bc | bd
def hit:Other→Leg→Bool
 | .ad,.a|.ad,.d|.bc,.b|.bc,.c|.bd,.b|.bd,.d=>true | _,_=>false
def turn (i:R) (p:Other) (a:Axis) (j:Leg):Frame R:=if hit p j then pauli i a else idF
def sw (i:R) (ii:i*i= -1) (p:Other) (a:Axis):Word R:=
 .shift (turn i p a) (fun j=>by unfold turn;split <;> first | exact units i ii a | exact idunit)
def B (i:R) (ii:i*i= -1) (p:Other):Word R:=
 .lin (-1) (-1) (sw i ii p .x) (.lin 1 1 (sw i ii p .y) (sw i ii p .z))
theorem other (i:R) (ii:i*i= -1) (p q:R) (side:Other):
 baseWord (B i ii side) (state p q)=
 match side with
 | .ad|.bc=>state (-p+2*q) (2*p-q)
 | .bd=>state p (-2*p-3*q):=by
 cases side <;> funext z <;>
  simp only [B,sw,baseWord,state,U,V,transform,turn,hit,Bool.false_eq_true,ite_false,ite_true,pauli,idF,act,bracket] <;> grind

def br (a b:Word R):Word R:=.lin 1 (-1) (.comp a b) (.comp b a)
/-- Commutator of *4*D with *4*D gives 16i times the ordered triple.
The four signs are actual signs of the four coarse tangent minors. -/
def raw (i:R) (ii:i*i= -1) (p q r s:R):Word R:=
 .lin 1 1 (.lin p q (br (D i ii .ab) (D i ii .ac)) (br (D i ii .ab) (B i ii .ad)))
          (.lin r s (br (D i ii .ac) (B i ii .ad)) (br (B i ii .bc) (B i ii .bd)))
theorem effective (i:R) (ii:i*i= -1) (p q r s x y:R):
 baseWord (raw i ii p q r s) (state x y)=
 state ((p-q+r-s)*(4*x+8*y)) ((p-q+r-s)*(-8*x-4*y)):=by
 funext z;simp only [raw,br,baseWord,other,bond01,bond02,state];grind
theorem squared (i:R) (ii:i*i= -1) (m:Leg→Nat) (p q r s x y:R):
 twinWord (.comp (raw i ii p q r s) (raw i ii p q r s)) (lift m (state x y))=
 fun z=>(-48:R)*(p-q+r-s)^2*lift m (state x y) z:=by
 rw [all_words];simp only [baseWord,effective];funext z;unfold lift state;grind

abbrev Ray:=Int×Int×Int
def rays:Leg→Ray
 | .a=>(1,0,0) | .b=>(0,1,0) | .c=>(0,0,1) | .d=>(-1,-1,-1)
def det3 (a b c:Ray):Int:=a.1*(b.2.1*c.2.2-b.2.2*c.2.1)+a.2.1*(b.2.2*c.1-b.1*c.2.2)+
 a.2.2*(b.1*c.2.1-b.2.1*c.1)
theorem orientation:
 det3 (rays .a) (rays .b) (rays .c)=1 ∧ det3 (rays .a) (rays .b) (rays .d)= -1 ∧
 det3 (rays .a) (rays .c) (rays .d)=1 ∧ det3 (rays .b) (rays .c) (rays .d)= -1:=by decide
theorem twin_tetra (i:R) (ii:i*i= -1) (m:Leg→Nat) (x y:R):
 let t:=raw i ii 1 (-1) 1 (-1)
 twinWord (.comp t t) (lift m (state x y))=fun z=>(-768:R)*lift m (state x y) z:=by
 dsimp only;rw [squared];funext z;grind
#print axioms twin_tetra
#print axioms squared
end LQG.Geometry.EightFaceALBlock
