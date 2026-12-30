import LQG.Geometry.PairedSpinorLift
/-! The actual two unequal SU(2) magnetic legs in Bargmann coordinates.
On determinant-power highest waves compute the component of each one-leg
raising operator and the two-site singlet annihilator by explicit jets.
Works at every boundary point; there is no division by a spinor bracket. -/
namespace LQG.Geometry.SchwingerPairHighest
open Lean.Grind Std
open LQG.Geometry.FourSpinorJets
open LQG.Geometry.PairedSpinorLift (powerJet jet_rule)
open LQG.Geometry.EqualSpinShapeTransfer (first second euler1 euler2)
variable {R:Type} [CommRing R]
attribute [local instance] Semiring.natCast
def bracket (x y z w:R):R:=x*w-y*z
def highest (a b r:Nat) (x y z w:R):R:=x^a*z^b*(bracket x y z w)^r
def evaluated (a b r:Nat) (x y z w:J R):J R:=
 jm (jm (powerJet a x) (powerJet b z)) (powerJet r (js (jm x w) (jm y z)))
def left (x:R):J R:=⟨x,1,0,0⟩
def right (x:R):J R:=⟨x,0,1,0⟩

def firstRaise (a b r:Nat) (x y z w:R):R:=
 x*(evaluated a b r (jc x) (left y) (jc z) (jc w)).l
def secondRaise (a b r:Nat) (x y z w:R):R:=
 z*(evaluated a b r (jc x) (jc y) (jc z) (left w)).l

theorem raising (a b r:Nat) (x y z w:R):
 firstRaise a b (r+1) x y z w= -((r:R)+1)*highest (a+1) (b+1) r x y z w ∧
 secondRaise a b (r+1) x y z w=((r:R)+1)*highest (a+1) (b+1) r x y z w := by
 simp only [firstRaise,secondRaise,evaluated,jet_rule,jc,jm,js,left,first,highest,bracket,
   Semiring.pow_succ];constructor <;> grind

theorem highest_weight (a b r:Nat) (x y z w:R):
 firstRaise a b r x y z w + secondRaise a b r x y z w=0 := by
 cases r with
 | zero=>simp only [firstRaise,secondRaise,evaluated,jet_rule,jc,jm,js,left,first];grind
 | succ r=>have h:=raising a b r x y z w;grind

def annihilate (a b r:Nat) (x y z w:R):R:=
 (evaluated a b r (left x) (jc y) (jc z) (right w)).h-
 (evaluated a b r (jc x) (left y) (right z) (jc w)).h

theorem derivative (a b r:Nat) (x y z w:R):
 annihilate a b r x y z w=x^a*z^b*((2+(a:R)+(b:R))*first r (bracket x y z w)
                         +bracket x y z w*second r (bracket x y z w)) := by
 have ax:=euler1 a x;have bz:=euler1 b z
 let D:=bracket x y z w
 have eq:annihilate a b r x y z w=
 x^a*z^b*(2*first r D+D*second r D)+
 ((x*first a x)*z^b+x^a*(z*first b z))*first r D := by
  simp only [annihilate,evaluated,jet_rule,jc,jm,js,left,right,D,bracket];grind
 rw [eq,ax,bz];change _=x^a*z^b*((2+(a:R)+(b:R))*first r D+D*second r D);grind

theorem singlet_removal (a b r:Nat) (x y z w:R):
 annihilate a b (r+1) x y z w=((r:R)+1)*((a:R)+(b:R)+(r:R)+2)*highest a b r x y z w := by
 rw [derivative]
 have e:=euler2 (r+1) (bracket x y z w)
 simp only [first,Semiring.natCast_succ] at e ⊢
 unfold highest;grind
#print axioms raising
#print axioms singlet_removal
end LQG.Geometry.SchwingerPairHighest
