import Std

/-! Exact finite algebra for the physical screen polarization of test
Maxwell rays on the improved Bianchi-I LQC background.
The asymptotic-in-anisotropy screen holonomy is analytic in the paired note. -/
namespace LQG.Phenomenology.StandardBianchiPolarizationHolonomy
open Std Lean.Grind

-- Screen orthogonality survives the ordinary metric parallel transport.
theorem screen_constraint_derivative (n1 n2 n3 e1 e2 e3 d1 d2 d3 : Rat)
    (hn:n1*n1+n2*n2+n3*n3=1) :
    (-n1*(e1*d1+e2*d2+e3*d3))*n1+
    (-n2*(e1*d1+e2*d2+e3*d3))*n2+
    (-n3*(e1*d1+e2*d2+e3*d3))*n3+
      e1*d1+e2*d2+e3*d3=0 := by grind

theorem screen_norm_derivative (n1 n2 n3 e1 e2 e3 d1 d2 d3 : Rat)
    (he:n1*e1+n2*e2+n3*e3=0) :
    2*(e1*(-n1*(e1*d1+e2*d2+e3*d3))+
      e2*(-n2*(e1*d1+e2*d2+e3*d3))+
      e3*(-n3*(e1*d1+e2*d2+e3*d3)))=0 := by grind

-- Coefficients obtained by dividing the unnormalized direction e^{-β}n
-- by its scalar product with the fixed reference direction n.
theorem gnomonic_first (r A d mean : Rat) :
    -r*A*d+r*A*mean=A*(-r*(d-mean)) := by grind

theorem gnomonic_second (r A B d mean m2 avg2 : Rat) :
    r*((A*A/2-B)*d*d+B*avg2)+
    r*(A*A*mean*mean-((A*A/2-B)*m2+B*avg2))-
    r*A*A*d*mean =
    (B-A*A/2)*(-r*(d*d-m2))+A*A*mean*(-r*(d-mean)) := by grind

-- Exact oriented coefficient det[n,Ld,Ld²] / (n1 n2 n3).
theorem oriented_offset_vandermonde (a b c m n : Rat) :
    (b-m)*(c*c-n)-(c-m)*(b*b-n)-
      (a-m)*(c*c-n)+(c-m)*(a*a-n)+
      (a-m)*(b*b-n)-(b-m)*(a*a-n) =
      (b-a)*(c-a)*(c-b) := by grind

def det3 (a b c d e f g h i : Rat) : Rat :=
    a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

theorem physical_screen_determinant
    (n1 n2 n3 a b c m m2 : Rat) :
    det3 n1 (-n1*(a-m)) (-n1*(a*a-m2))
      n2 (-n2*(b-m)) (-n2*(b*b-m2))
      n3 (-n3*(c-m)) (-n3*(c*c-m2)) =
    n1*n2*n3*((b-a)*(c-a)*(c-b)) := by
  unfold det3
  have h:=oriented_offset_vandermonde a b c m m2
  grind

-- Difference of the actual quadratic profile and its endpoint chord:
-- B(x)-B(X) = 1/12 [1/(1+x²)-1/(1+X²)].
theorem quantum_profile_gap_numerator (x X : Rat) :
    X*X*(1+x*x)-x*x*(1+X*X)=X*X-x*x := by grind

-- Derivative of 2 F_X³/3 equals 2 F_X² F'_X, matching the
-- area difference from the normalized exponential-direction path alone.
theorem geodesic_chord_cubic_primitive (F Fp : Rat) :
    (2:Rat)/3*(3*F*F*Fp)=2*F*F*Fp := by grind

theorem triaxial_coefficient_nonzero_sample :
    (0-(-1):Rat)*(1-(-1))*(1-0)=2 := by decide +kernel

theorem two_axis_degeneracy (a c : Rat) :
    (a-a)*(c-a)*(c-a)=0 := by grind

end LQG.Phenomenology.StandardBianchiPolarizationHolonomy
#print axioms LQG.Phenomenology.StandardBianchiPolarizationHolonomy.screen_constraint_derivative
#print axioms LQG.Phenomenology.StandardBianchiPolarizationHolonomy.gnomonic_second
#print axioms LQG.Phenomenology.StandardBianchiPolarizationHolonomy.physical_screen_determinant
