import Lean
import Std
import LQG.SpinFoam.PrincipalFluxGeometry

/- The finite algebra in the full-pressure geometry corollary.
All principal operator limits and real SU(2) representations are
proved in the accompanying analytic note. -/
namespace LQG.SpinFoam.FullPressureGeometryAndDepth
open Lean.Grind Std

/-- Four times the exact high pair cross square, for
A=a(a+1), B=b(b+1), S=s(s+1). -/
def cross4 (A B S : Int) : Int :=
  4*A*B-(S-A-B)*(S-A-B)-2*(S-A-B)

theorem high_pair_identity (A B S : Int) :
  cross4 A B S =
    -(A-B)*(A-B)+2*(S+1)*(A+B)-S*S-2*S := by
  unfold cross4
  grind

theorem high_pair_upper (A B S : Int) (hS : 0≤S) :
    cross4 A B S ≤ 2*(S+1)*(A+B) := by
  rw [high_pair_identity]
  have h1 : 0≤(A-B)*(A-B) := by
    by_cases h : 0≤A-B
    · exact Int.mul_nonneg h h
    · have hh : A-B≤0 := by omega
      exact Int.mul_nonneg_of_nonpos_of_nonpos hh hh
  have h2 : 0≤S*S := Int.mul_nonneg hS hS
  rw [Int.neg_mul]
  omega

/-- The off-diagonal coefficient of the low magnetic Jacobi
matrix (squared, in cleared units). In the allowed interior
the two raising and lowering factors are strictly positive. -/
theorem internal_ladder_edge (a b c d : Int)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    0<a*b*c*d := by
  exact Int.mul_pos (Int.mul_pos (Int.mul_pos ha hb) hc) hd

/-- Magnetic basis |m,q-m> has one interval cut by both
admissible individual spins. With doubled weights its endpoint
count is finite without assuming the charge q vanishes. -/
theorem magnetic_interval (j k q x : Int)
    (h1 : -j≤x) (h2 : x≤j) (h3 : -k≤q-x) (h4 : q-x≤k) :
    max (-j) (q-k) ≤ x ∧ x ≤ min j (q+k) := by omega

/-- j=k=1, q=0, the two true nearest-neighbour Jacobi
weights equal one. The cleared characteristic polynomial
of the resulting 3x3 matrix is lambda(lambda²−2). -/
theorem spin_one_characteristic (l : Int) :
    l*(l*l-1)-l=l*(l*l-2) := by grind

/-- A scalar step in the adjacent-depth power estimate:
the positive multiplier defect is at most the previous
defect plus one additional eigenvalue error. -/
theorem positive_step (d t eps : Int)
    (hd : 0≤d) (ht : t≤eps) : d+t≤d+eps := by omega
theorem negative_adjacent (l b e : Int)
    (hb : 0<b) (hl : -b≤l) (he : l≤ -b+e) :
    0≤b+l ∧ b+l≤e := by omega

/-- Separate small-exponent moment conditions permit a
fixed positive fractional moment together with tight windows. -/
theorem tail_budget (p a c lam eta delta : Rat)
    (h1 : p<2*a) (h2 : lam*p<2*eta)
    (h3 : 2*delta+lam*p<lam*(2*c)) :
    p-2*a<0 ∧ lam*p-2*eta<0 ∧
      2*delta+lam*(p-2*c)<0 := by
  grind

#print axioms high_pair_identity
#print axioms high_pair_upper
#print axioms internal_ladder_edge
#print axioms magnetic_interval
#print axioms spin_one_characteristic
#print axioms positive_step
#print axioms negative_adjacent
#print axioms tail_budget
end LQG.SpinFoam.FullPressureGeometryAndDepth
