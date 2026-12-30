import LQG.Canonical.VarThirdElectric
/-! Upgrade the selected right-insertion Ward test to the FULL
double-nested commutator on this one matrix element. Crucial: before
bending/rejoining, every actual first-child edge has a genuinely
straight initial interval in the flat h-normal patch. For fixed first
cutoff the inner cutoff may be taken on that interval. This does NOT
supply an invariant global H³ domain. -/
namespace LQG.Canonical.VarReadout.Third
open Lean.Grind Std Reg
variable {R:Type}[Field R][LT R][LE R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def affineAt (z:R):R:=1+z
/-- In (4.70), on a displaced first child the reversed ordering
H(1)H(xy) multiplies the right lapse value xy by the longitudinal
derivative of 1*D_e f. The last derivative is zero on each actual
straight initial segment: not an arbitrary setting of the amplitude
to zero. It is already an exact double finite difference. -/
def second (z h k b:R):R:=
     (affineAt (z+h*b+k*b)-affineAt (z+h*b)-affineAt (z+k*b)+affineAt z)*h⁻¹*k⁻¹
theorem straight(z h k b:R):second z h k b=0:=by unfold second affineAt;grind
def reversedPair (p:V R)(h k:R)(b:Ray→V R):R:=
  p.x*p.y*four (fun j=>second p.z h k (b j).z)
theorem reversed_child (p:V R)(h k:R)(b:Ray→V R):reversedPair p h k b=0:=by
  simp only [reversedPair,four,straight];grind

/-- H(M=xy) on the far right vanishes on the initial state: M(0)=0.
The independent electric operator on the far right also annihilates
it *before* a shift: dM(0)=0. Inactive spectators carry zero lapses.
These are not equalities in an unspecified representation. -/
theorem far_right (b:V R):zeroV.x*zeroV.y=(0:R) ∧
     (zeroV.x*b.y+zeroV.y*b.x)=0:=by unfold zeroV;grind

def middle (W:Ray→R)(P:Ray→V R)(B:Ray→Ray→V R)(h k e:R)(Z:V R)(old:Ray→V R):R:=
  four (fun i=>(W i*reversedPair (P i) h k (B i)-reversedPair Z h k old)*e⁻¹)
theorem middle_zero(W:Ray→R)(P:Ray→V R)(B:Ray→Ray→V R)(h k e:R)(Z:V R)(old:Ray→V R):
    middle W P B h k e Z old=0:=by
    simp only [middle,reversed_child,four];grind

/-- Write A=H(M)H(1)H(1), B=H(1)H(M)H(1), C=H(1)H(1)H(M).
Then [[H(M),H(1)],H(1)] is A-2B+C. The reversed inner order B
and rightmost H(M) term C vanish separately for the chosen test.
For the matching i[O(M,1),H(1)] the rightmost O term vanishes,
and electricChild checks the remaining operator at finite cutoff. -/
theorem exact_nested (e h cas W A B C E Ereverse:R)(ep:0<e)(hp:0<h)(spin:4*cas=3)
    (a:Ray→V R)(b:Ray→Ray→V R)(z:V R)(old:Ray→V R)(scale:R)
    (pair:4*(A-B)=W*four (fun i=>four (fun j=>symbol (a i) (b i j))))
    (middleRead:B=middle (fun _=>W) (fun i=>mul e (a i)) b e h e z old)
    (source:C=(zeroV (R:=R)).x*zeroV.y*scale)
    (electric:e*E=four (fun i=>W*electricChild e h cas (a i) (b i)))
    (reverseSource:Ereverse=(zeroV.x*(b .a .a).y+zeroV.y*(b .a .a).x)*scale):
     16*(A-2*B+C)=E-Ereverse ∧ A-2*B+C=A-B:=by
    have j:=third_ward e h cas W (A-B) E ep hp spin a b pair electric
    rw [middle_zero] at middleRead
    unfold zeroV at source reverseSource;grind
#print axioms reversed_child
#print axioms exact_nested
end LQG.Canonical.VarReadout.Third
