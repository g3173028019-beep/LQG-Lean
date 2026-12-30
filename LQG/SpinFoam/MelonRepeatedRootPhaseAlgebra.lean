import LQG.SpinFoam.MelonMixedStratumExample

/-! At a repeated determinant-one closed transport every nonzero
eigenvector has eigenvalue exactly +1 or -1 as selected by its
ordinary trace. This is needed to attach the binary resonance
syndrome to the actual boost-twist phase, not just to a matrix
classification. -/
namespace LQG.SpinFoam.ClosedTransport
open Lean.Grind
variable {K : Type} [Field K]

theorem eigenvalue_satisfies_characteristic (M : Mat K) (z : Vec K) (r : K)
    (hz : z≠(0,0)) (h : applyMat M z=smul r z) :
    r^2-tr M*r+det M=0 := by
  have H:=cayley_hamilton M z
  rw [h,transport_linear_scale,h] at H
  have A:=congrArg Prod.fst H
  have B:=congrArg Prod.snd H
  simp only [smul,vsub] at A B
  by_cases p : r^2-tr M*r+det M=0
  · exact p
  · exfalso
    apply hz
    apply Prod.ext
    · have E:(r^2-tr M*r+det M)*z.1=0 := by grind
      exact (Field.of_mul_eq_zero E).resolve_left p
    · have E:(r^2-tr M*r+det M)*z.2=0 := by grind
      exact (Field.of_mul_eq_zero E).resolve_left p

theorem repeated_eigenvalue_unique (M : Mat K) (z : Vec K) (r s : K)
    (hz : z≠(0,0)) (h : applyMat M z=smul r z)
    (ht : tr M=s+s) (hd : det M=s*s) : r=s := by
  have H:=eigenvalue_satisfies_characteristic M z r hz h
  have E:(r-s)*(r-s)=0 := by grind
  rcases Field.of_mul_eq_zero E with E|E <;> grind

theorem positive_trace_eigenvalue (M : Mat K) (z : Vec K) (r : K)
    (hz : z≠(0,0)) (h : applyMat M z=smul r z)
    (ht : tr M=2) (hd : det M=1) : r=1 := by
  exact repeated_eigenvalue_unique M z r 1 hz h (by grind) (by grind)

theorem negative_trace_eigenvalue (M : Mat K) (z : Vec K) (r : K)
    (hz : z≠(0,0)) (h : applyMat M z=smul r z)
    (ht : tr M= -2) (hd : det M=1) : r= -1 := by
  exact repeated_eigenvalue_unique M z r (-1) hz h (by grind) (by grind)

/-- The sign-selected nilpotent parts at the three non-root nodes
give four triangles with phase -1 and three squares with +1.
Prove exact products in the generic field, not an integer sign
deduction alone. -/
theorem mixed_cycle_products :
    (-1:K)*(-1)*(-1)= -1 ∧
    (1:K)*1*(-1)= -1 ∧
    (1:K)*1*(-1)*(-1)=1 := by grind

#print axioms eigenvalue_satisfies_characteristic
#print axioms repeated_eigenvalue_unique
#print axioms positive_trace_eigenvalue
#print axioms negative_trace_eigenvalue
#print axioms mixed_cycle_products
end LQG.SpinFoam.ClosedTransport
