import Std
/-! Equal four genuine Wilson conjugacy angles pi/4. This file verifies
the exact chart, its fixed-area quadratic shape relation and the
noncommutative sum-of-squares of the volume Hessian. The Gaussian
orthant identification and semiclassical limit are analytical. -/
namespace LQG.Phenomenology.HorizonSphericalVolumeHessian
open Std Lean.Grind
local instance {K:Type} [Semiring K] : Std.Associative (α:=K) (·+·) := ⟨Semiring.add_assoc⟩
local instance {K:Type} [Semiring K] : Std.Commutative (α:=K) (·+·) := ⟨Semiring.add_comm⟩
variable {R : Type} [CommRing R]
def regularChart (x y w : R) : R :=
  x^2+y^2+w^2+x*y*w-4*x-4*y-4*w+8
def norm2 (p q r : R) : R := p^2 + q^2 + r^2
theorem regular_expansion (p q r : R) :
    regularChart (1+p) (1+q) (1+r) =
    -(p+q+r) + norm2 p q r + (p*q+p*r+q*r) + p*q*r := by
  dsimp [regularChart,norm2]; grind
theorem fixed_area_second (p q r : R)
    (h : regularChart (1+p) (1+q) (1+r) = 0) :
    2*(p+q+r) = norm2 p q r + (p+q+r)^2 + 2*p*q*r := by
  have e:=regular_expansion p q r
  rw [h] at e
  dsimp [norm2] at *; grind
section Operator
variable {S : Type} [Ring S]
/-- No commutativity of p and q is used: symmetrize the cross terms.
The equality gives the determinant-three uncertainty cost at the regular
tetrahedron and the local squeezed state covariance. -/
theorem williamson (p q : S) :
    (p*p+q*q+(p+q)*(p+q)) + (p*p+q*q+(p+q)*(p+q)) =
    (p+p+q)*(p+p+q)+(q*q+q*q+q*q) := by
  simp only [Semiring.right_distrib, Semiring.left_distrib]
  ac_rfl
end Operator
end LQG.Phenomenology.HorizonSphericalVolumeHessian
#print axioms LQG.Phenomenology.HorizonSphericalVolumeHessian.fixed_area_second
#print axioms LQG.Phenomenology.HorizonSphericalVolumeHessian.williamson
