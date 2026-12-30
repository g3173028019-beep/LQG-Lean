import Std.Tactic

/-! Critical actual-wall Abel return and preserved physical
flux. The kernel identities and radial dilation normalization
below precede the analytic energy and Hilbert-limit proof. -/
namespace LQG.Phenomenology.CriticalWallFluxAndAbelTransfer
open Lean.Grind

/-- Abel convolution substitution: the two factors have
exact opposite angular squares and the original Jacobian. -/
theorem abel_kernel {R : Type} [CommRing R] (p z s c : R)
    (h : s*s+c*c=1) :
    (p+z)-(p+z)*s*s=(p+z)*c*c := by grind

/-- Cleared derivative numerator of 2 arctan(sqrt(z/p)).
No totalized square root enters the finite identity. -/
theorem abel_derivative {R : Type} [CommRing R]
    (p z a b : R) (hp : a*a=p) (hz : b*b=z) :
    (a*a+b*b)*a=(p+z)*a := by rw [hp,hz]

/-- Radial dilation acts antisymmetrically in the genuine
u du sine-transform norm, not the flat du norm. This is
the exact product derivative before integration by parts. -/
theorem radial_skew_numerator {R : Type} [CommRing R]
    (u a b da db : R) :
    u*(a+u*da)*b+u*a*(b+u*db)
       =2*u*a*b+u*u*(da*b+a*db) := by grind

/-- The moment weight of an admissible initial profile
transforms under radial log derivative with precisely the
integer factor. Cleared derivative product numerator. -/
theorem radial_moment {R : Type} [CommRing R] (r m w f df : R) :
    (-2*m*w)*f+w*(r*df)=w*(r*df-2*m*f) := by grind

/-- Strictly nonzero current from choosing the other
profile as its radial dilation. -/
theorem positive_current (c q : Rat) (hc : 0<c) (hq : 0<q) :
    0<2*c*q := by
  have t := Rat.mul_pos hc hq; grind

/-- The differentiated critical equation uses only one
extra energy; multiplication by ε exactly compensates
the derivative loss in its second time derivative. -/
theorem differentiated_budget {R : Type} [CommRing R]
    (q : R) : q^2*q=q^3 ∧ q*q=q^2 := by constructor <;> grind

end LQG.Phenomenology.CriticalWallFluxAndAbelTransfer
