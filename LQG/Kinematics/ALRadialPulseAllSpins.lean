import Std.Tactic
/-! Exact Clebsch character identity in fundamental-trace
coordinates for any SU₂ closed Wilson loop: the spin-j
character squared equals the sum of the integer-spin channels
0..2j. The weighted variance of their normalized characters
is exactly the unresolved radial magnetic pulse. -/
namespace LQG.Kinematics.RadialPulse
open Lean.Grind
variable {R:Type}[CommRing R]
def chi (x:R):Nat→R | 0=>1 | 1=>x | n+2=>x*chi x (n+1)-chi x n
/-- Multiply two copies of the SU₂ torus transfer matrix.
Even doubled labels appear in the square, odd labels in the
product of neighboring characters. -/
theorem twice (x:R)(n:Nat):
 chi x (n+n+1)=chi x n*(2*chi x (n+1)-x*chi x n) ∧
 chi x (n+n+2)=chi x (n+1)^2-chi x n^2:=by
 induction n with
 | zero=>dsimp [chi];constructor <;>grind
 | succ n ih=>
  obtain ⟨i,j⟩:=ih
  have e:n+1+(n+1)=n+n+2:=by omega
  rw [e]
  change x*chi x (n+n+2)-chi x (n+n+1)=_ ∧ x*(x*chi x (n+n+2)-chi x (n+n+1))-chi x (n+n+2)=_
  rw [i,j];simp only [chi];constructor <;>grind
def channels (x:R):Nat→R | 0=>1 | n+1=>channels x n+chi x (n+n+2)
theorem diagonal_decomposition (x:R)(n:Nat):channels x n=chi x n^2:=by
 induction n with
 | zero=>dsimp [channels,chi];grind
 | succ n ih=>rw [channels,ih,(twice x n).2];grind
structure Channel (R:Type) where
 dimension:R
 response:R
def weight:List (Channel R)→R | []=>0 | q::qs=>q.dimension+weight qs
def moment:List (Channel R)→R | []=>0 | q::qs=>q.dimension*q.response+moment qs
def quadratic:List (Channel R)→R | []=>0 | q::qs=>q.dimension*q.response^2+quadratic qs
def defect (a:R):List (Channel R)→R | []=>0 | q::qs=>q.dimension*(q.response-a)^2+defect a qs
theorem variance (a:R)(qs:List (Channel R)):
 defect a qs=quadratic qs-2*a*moment qs+a*a*weight qs:=by
 induction qs with
 | nil=>dsimp [defect,quadratic,moment,weight];grind
 | cons q qs ih=>dsimp only [defect,quadratic,moment,weight];grind
theorem residual_law (a:R)(qs:List (Channel R))(physical:moment qs=a*weight qs):
 defect a qs=quadratic qs-a*a*weight qs:=by rw [variance,physical];grind
#print axioms twice
#print axioms diagonal_decomposition
#print axioms residual_law
end LQG.Kinematics.RadialPulse
