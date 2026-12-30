import Std

/-! # Original positive-sector projector at the conventional real γ
The nonlocal two-variable expression incorporates the *entire* original
negative Bessel tower. Rationalization removes the (z,w)-dependent
inverse, leaving the rank-three numerator and two triangular difference
recurrences used in the exact 19/80 certificate. No finite negative
spectral cutoff, complex root sampling, or hidden power approximation. -/
namespace LQG.Phenomenology.TRPhysicalProjectorRadical
open Lean.Grind Std
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- t_z,t_w are the two regular local square roots, t(0)=1.
Rationalization as a formal identity also covers the diagonal z=w. -/
theorem actual_two_variable (c z w T U D:R) (pc:0<c)
    (hz:T*T=(1+z)^2-4*c*z) (hw:U*U=(1+w)^2-4*c*w)
    (source:D*T*U*((1+z)*U+(1+w)*T)^2=4*c^2*(1-z)*(1-w)) :
    4*(z-w)^2*(1-z*w)^2*D*T*U =
      (1-z)*(1-w)*((1+z)*U-(1+w)*T)^2 := by
  let P:=(1+z)*U+(1+w)*T
  let M:=(1+z)*U-(1+w)*T
  let q:=(z-w)*(1-z*w)
  have iden:P*M=4*c*q := by unfold P M q; grind
  have h:D*T*U*P^2=4*c^2*(1-z)*(1-w) := source
  have sq:P^2*M^2=16*c^2*q^2 := by
    calc _ = (P*M)^2 := by grind
         _ = _ := by rw [iden]; grind
  have both:4*c^2*(4*q^2*D*T*U)=4*c^2*((1-z)*(1-w)*M^2) := by
    calc _ = D*T*U*(16*c^2*q^2) := by grind
         _ = D*T*U*(P^2*M^2) := by rw [sq]
         _ = (D*T*U*P^2)*M^2 := by grind
         _ = _ := by rw [h]; grind
  have c2:=OrderedRing.mul_pos pc pc
  have pp:0<4*c^2 := by grind
  have r:4*q^2*D*T*U=(1-z)*(1-w)*M^2 := by
    have l:4*q^2*D*T*U≤(1-z)*(1-w)*M^2 := by
      apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left pp).mp; grind
    have u:(1-z)*(1-w)*M^2≤4*q^2*D*T*U := by
      apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left pp).mp; grind
    grind
  unfold q M at r; grind

/-- Three separated tensor columns replace the original bivariate
inverse radical. This identity uses only nonzero base radicals. -/
theorem separated (z w T U:R) (ht:T≠0) (hu:U≠0) :
    (1-z)*(1-w)*((1+z)*U-(1+w)*T)^2 = T*U *
      (((1-z)*(1+z)^2/T)*((1-w)*U) + ((1-z)*T)*((1-w)*(1+w)^2/U) -
        2*(1-z^2)*(1-w^2)) := by
  have it:=Field.mul_inv_cancel ht; have iu:=Field.mul_inv_cancel hu
  simp only [Field.div_eq_mul_inv]; grind

/-- Once denominators are cleared, the statement checked by the
finite integer certificate is exactly the physical normalized
fraction bound (with no assumption of equality to its finite cutoff). -/
theorem physical_inequality (P B T rho:R) (p:0<P) (t:0<T)
    (signedUpper : (4*6761*6400)*P*T*(4*rho) ≤
                4*6400^2*P*T-B)
    (numeric : 4*6400*(500*6400+6761)*P*T<500*B) : rho< -1/2000 := by
  have pt:=OrderedRing.mul_pos p t
  have d:0<(16*6761*6400)*P*T := by grind
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right d).mp
  grind
end LQG.Phenomenology.TRPhysicalProjectorRadical
#print axioms LQG.Phenomenology.TRPhysicalProjectorRadical.actual_two_variable
#print axioms LQG.Phenomenology.TRPhysicalProjectorRadical.separated
#print axioms LQG.Phenomenology.TRPhysicalProjectorRadical.physical_inequality
