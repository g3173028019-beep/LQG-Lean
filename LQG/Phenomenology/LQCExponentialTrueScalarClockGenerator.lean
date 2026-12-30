import Std.Tactic

/-! Exact first-order generator of a single genuine incoming sign.
The full regular reflecting physical states are two-sign solutions.
The formal identities below keep noncommuting products in their
proper order and check the true diagonal and gravitational links. -/
namespace LQG.Phenomenology.ExponentialTrueScalarClockGenerator
open Lean.Grind

/-- No multiplication commutativity is required for the real and
imaginary pieces of (R+iS)^2 or for i(R+iS)'. A commutator in the
second identity would be the wrong scalar-clock metric transport. -/
theorem real_imag_riccati {V : Type} [Ring V]
    (R S Rd Sd A : V)
    (re : R*R-S*S-Sd=A)
    (im : R*S+S*R+Rd=0) :
    R*R=A+S*S+Sd ∧ Rd= -(R*S+S*R) := by
  constructor
  · calc
      _=(R*R-S*S-Sd)+S*S+Sd := by grind
      _=_ := by rw [re]
  · calc
      _= -(R*S+S*R)+(R*S+S*R+Rd) := by grind
      _=_ := by rw [im]; grind

/-- On a true pair of frequencies m,n the Sylvester map is
multiplication by their sum, not by their squared difference. -/
theorem sylvester_entries {F : Type} [CommRing F] (dm dn k : F) :
    dm*k+k*dn=(dm+dn)*k := by grind

/-- The constant Riccati residual includes the scalar rescaling
1/4 at the actual positive-frequency branch. α is the constant
imaginary coefficient; the order-τ imaginary term must cancel. -/
theorem riccati_coefficients (dm dn k l theta : Rat)
    (onshell : (dm+dn)*k=theta+1/4)
    (transport : (dm+dn)*l=2*k) :
    (dm*k+k*dn)-(-1/2:Rat)^2=theta ∧
    dm*l+l*dn+2*(-1/2:Rat)*k-k=0 := by
  constructor <;> grind

/-- True off-diagonal gravitational link in the first generator
correction at neighboring volumes n,n+1, after the 2n+1 cancels. -/
theorem physical_up_link (n d kappa root K : Rat)
    (dnonzero : 0<d) (nnonneg : 0≤n)
    (right : d*(2*n+1)*K= -(kappa*(n+1/2)*root)) :
    (2*d)*K= -(kappa*root) := by
  have nz := Rat.mul_inv_cancel (2*n+1) (by grind)
  calc
    _=(2*(d*(2*n+1)*K))*(2*n+1)⁻¹ := by
      calc
        _=(2*d*K)*((2*n+1)*(2*n+1)⁻¹) := by rw [nz]; grind
        _=_ := by grind
    _=_ := by
      rw [right]
      calc
        _= -(kappa*root)*((2*n+1)*(2*n+1)⁻¹) := by grind
        _=_ := by rw [nz]; grind

/-- The leading squeezing and changing number weight cancel in
the exact pure-sign flux. At late time R≈aτD, Im H≈−a/2. -/
theorem leading_flux (a weight : Rat) :
    a*weight + weight*(-a/2)+(-a/2)*weight=0 := by grind

/-- Exact composition of scalar-clock propagators obtained from
the genuine pure-sign maps rather than from frozen square roots. -/
theorem chronological_compose {X : Type} (E1 E2 E3 I1 I2 : X→X)
    (middle : ∀ y, I2 (E2 y)=y) (x : X) :
    E3 (I2 (E2 (I1 x)))=E3 (I1 x) := by rw [middle]

end LQG.Phenomenology.ExponentialTrueScalarClockGenerator
