import Lean

/- Finite Clebsch/grasp algebra for the projective reduced triangle shape
   at the true boundary of longitudinal spin support. -/
namespace LQG.SpinFoam.QuantumTriangleFoot
open Lean.Grind

variable {K : Type} [CommRing K]
def cas (x : K) := x*(x+1)
def wedgeSq (A B x : K) := A*B-x*(x+1)

theorem parallelFloor (a d : K) :
  wedgeSq (cas a) (cas d) (a*d)=a*d*(a+d) := by
  unfold wedgeSq cas
  grind only

theorem antiparallelFloor (a b : K) :
  wedgeSq (cas a) (cas b) (-(a*(b+1)))=a*(b+1)*(b-a+1) := by
  unfold wedgeSq cas
  grind only

theorem pairCutDiagonal (a b k : K) :
  a*(a+b+2*k)-(a+k)*(a+k-1)=wedgeSq a b k+(a+b+2*k)-b := by
  unfold wedgeSq
  grind only

theorem smallFaceNumerator (a c d : K) :
  a*d*(a+d)-a*c*(a+c)=a*(d-c)*(a+c+d) := by grind only

theorem largeFaceNumerator (a b c d : K) (h : b=a+c+d) :
  d*(b+1)*(b-d+1)-c*(b+1)*(b-c+1)=(b+1)*(d-c)*(a+1) := by
  subst b
  grind only

theorem firstExcitationOffset (a b : K) :
  (a+1)*(b+1)-a*b=a+b+1 := by grind only

/-- Real matrices X and iY in the two actual recoupling channels. -/
def swap (v : K × K) : K × K := (v.2,v.1)
def skew (v : K × K) : K × K := (v.2,-v.1)
theorem complementary (v : K × K) :
    (swap (skew v)).1+(skew (swap v)).1=0 ∧
    (swap (skew v)).2+(skew (swap v)).2=0 := by
  simp [swap,skew] <;> grind

#print axioms antiparallelFloor
#print axioms pairCutDiagonal
#print axioms complementary
end LQG.SpinFoam.QuantumTriangleFoot
