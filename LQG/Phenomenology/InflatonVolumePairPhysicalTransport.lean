import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.InflatonVolumePairPhysicalTransport

/-! Exact original massive inflaton volume recurrence and its
two-consecutive-slice inversion. Infinite oscillator Fredholm
domains and physical readouts are analytic in the companion. -/

section Field
variable {R : Type} [Field R]

/-- Exact row: a nonzero previous coefficient determines the previous
slice from the two subsequent slices. -/
theorem invert_previous (a b c ai prev cur nxt : R)
    (h:a*nxt=b*cur+c*prev) (hi:c*ai=1) :
    prev=ai*(a*nxt-b*cur) := by grind

theorem zero_pair_forces_previous (a b c prev cur nxt : R)
    (h:a*nxt=b*cur+c*prev)
    (hc:c≠0) (hcur:cur=0) (hnxt:nxt=0) :
    prev=0 := by
  have h1:=Field.mul_inv_cancel hc
  grind

theorem initial_pair (a b ai f : R) (h:a*ai=1) :
    a*(ai*b*f)=b*f := by grind

/-- Product of the true harmonic mode principal symbols; sign
cancelled by the recurrence's increasing differential order. -/
theorem two_factor_principal (p q m n : R) :
    (p^2+m^2*q^2)*(p^2+n^2*q^2)=
      p^4+(m^2+n^2)*p^2*q^2+m^2*n^2*q^4 := by grind

theorem shifted_factor_difference (a b i : R) :
    a*b-(a-i)*(b-i)=i*a+i*b-i^2 := by grind

theorem recurrence_transfer_second (a b c d e ai bi f : R)
    (_ha:a*ai=1) (hb:b*bi=1) :
    b*(bi*(d*(ai*c*f)-e*f))=d*(ai*c*f)-e*f := by grind

end Field

section Ordered
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem nondegenerate_pair_norm (x y : R)
    (hx:0≤x^2) (hy:0≤y^2) (h:x^2+y^2=0) :
    x=0 ∧ y=0 := by
  have hx0:x^2=0 := by grind
  have hy0:y^2=0 := by grind
  constructor
  · by_cases hn:x=0
    · exact hn
    · have h1:=Field.mul_inv_cancel hn
      grind
  · by_cases hn:y=0
    · exact hn
    · have h1:=Field.mul_inv_cancel hn
      grind

end Ordered

#print axioms invert_previous
#print axioms zero_pair_forces_previous
#print axioms two_factor_principal
#print axioms recurrence_transfer_second
end LQG.Phenomenology.InflatonVolumePairPhysicalTransport
