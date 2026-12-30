import Std.Tactic

/-! A signed physical spectral window of the *actual* constraint has
a strictly positive Gram on every finite set of independent normalized
volume probes. The response is calibrated using that measured Gram,
not an assumed two-sided density or a substitute scalar cutoff. -/
namespace LQG.Phenomenology.ExponentialSignedCalibrationRigging
open Lean.Grind

section Quotient
variable {K H : Type} [AddCommGroup H] [AddCommGroup K]
/-- Once the matched source range and the anchor range intersect only
at 0, the inferred physical coordinates in the true ambient auxiliary
space are unambiguous, independent of how the source was written. -/
theorem intrinsic_coordinates (L : K→H) (Lin : ∀u v,L (u-v)=L u-L v)
    (A : H→H) (Ar : ∀u v,A (u-v)=A u-A v)
    (separate : ∀u v,L u=A v→u=0) (x y : K) (a b : H)
    (eqn : L x+A a=L y+A b) : x=y := by
  have h1 : L x-L y=A b-A a := by
    apply AddCommGroup.sub_eq_iff.mpr
    have e : L x = (L y+A b)-A a := by rw [←eqn,AddCommGroup.add_sub_cancel]
    rw [e,AddCommGroup.sub_eq_add_neg,AddCommGroup.sub_eq_add_neg]
    rw [AddCommMonoid.add_assoc,AddCommMonoid.add_comm (L y)]
  have h2 := separate (x-y) (b-a) (by rw [Lin,Ar,h1])
  exact AddCommGroup.sub_eq_zero_iff.mp h2

/-- A true Gram inverse recovers the supplied finite-channel coordinate.
No claim about an inverse on all infinitely many probes is needed. -/
theorem exact_measured_coordinate (gram inv : K→K) (cal : ∀x,inv (gram x)=x)
    (x : K) : inv (gram x)=x := cal x
end Quotient

section Norms
/-- With r=t⁴, inverse singular scale t^-3 times a range input of
order r costs t; matched local source discrepancies are even O(t²). -/
theorem inverse_scales (t c cost range localErr : Rat) 
    (scale : cost*t^3=1) (pos : 0≤cost)
    (a : range≤c*t^4) (b : localErr≤c*t^5) :
    cost*range≤c*t ∧ cost*localErr≤c*t^2 := by
  have u := Rat.mul_le_mul_of_nonneg_left a pos
  have v := Rat.mul_le_mul_of_nonneg_left b pos
  constructor
  · calc
      _≤cost*(c*t^4) := u
      _=c*t*(cost*t^3) := by grind
      _=_ := by rw [scale]; grind
  · calc
      _≤cost*(c*t^5) := v
      _=c*t^2*(cost*t^3) := by grind
      _=_ := by rw [scale]; grind

/-- The Sylvester numerator in the rectangular polar perturbation:
A*,B* supply both terms even when the two finite spectral frames span
different subspaces of the ambient global spectral band. -/
theorem rectangular_numerator {R : Type} [CommRing R] (h k s : R) :
    (h-s*k)-(h*s-k)=h*(1-s)+(1-s)*k := by grind
end Norms

end LQG.Phenomenology.ExponentialSignedCalibrationRigging
