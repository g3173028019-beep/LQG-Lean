import Std
/-! Equal-angle finite four-puncture Wilson cycles. This file checks
the exact sums used in the noncommutative spectral floor. No numerical
eigensolver is imported; the spectral theorem and the geometric
dictionary remain in the accompanying analysis. -/
namespace LQG.Phenomenology.HorizonEqualAreaSpectralFloor
open Std Lean.Grind
local instance {K:Type} [Semiring K] : Std.Associative (α:=K) (·+·) := ⟨Semiring.add_assoc⟩
local instance {K:Type} [Semiring K] : Std.Commutative (α:=K) (·+·) := ⟨Semiring.add_comm⟩
section Noncommuting
variable {R : Type} [Ring R]
def en (p q r : R) : R := p*p+q*q+r*r
def cross (p q r : R) : R := p*q+q*p+q*r+r*q+r*p+p*r
theorem crossing_sum (p q r : R) :
    (p+q+r)*(p+q+r)=en p q r+cross p q r := by
  dsimp [en,cross]; simp only [Semiring.right_distrib,Semiring.left_distrib]; ac_rfl
/-- Twice the sum of the three symmetrized unshifted neighbour products. -/
theorem curved_products (p q r : R) :
    cross (1+p) (1+q) (1+r) =
    (1+1+1+1+1+1) + ((p+q+r)+(p+q+r)+(p+q+r)+(p+q+r)) +
    cross p q r := by
  dsimp [cross]; simp only [Semiring.right_distrib,Semiring.left_distrib,Semiring.one_mul,Semiring.mul_one]; ac_rfl
end Noncommuting
section Scalar
variable {R : Type} [CommRing R]
/-- y=sec theta, u=2sin(theta)/sqrt(3), H the shape second moment,
S the real shape sum, and T>=0 the dissipative square of the cyclic
lowering operator. Relations written without scalar divisions. -/
theorem floor_identity (u y H S V : R)
    (h : (6-3*u*y)*H=6*V+(2-3*u*y)*S^2-12*u*(1+y)*S+6*u*(9*y-6)) :
    4*(2-3*u*y)*(6-3*u*y)*H =
      24*(2-3*u*y)*V+
      (2*(2-3*u*y)*S-12*u*(1+y))^2+
      4*(2-3*u*y)*(6*u*(9*y-6))-(12*u*(1+y))^2 := by
  have ee := congrArg (fun z => 4*(2-3*u*y)*z) h
  grind
end Scalar
end LQG.Phenomenology.HorizonEqualAreaSpectralFloor
#print axioms LQG.Phenomenology.HorizonEqualAreaSpectralFloor.curved_products
#print axioms LQG.Phenomenology.HorizonEqualAreaSpectralFloor.floor_identity
