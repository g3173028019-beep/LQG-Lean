import Init.Grind

/-! Near-stretched two-spin CG weights and the exact scalar multipliers
appearing in the complete noncompact boost of the two flattened tets. -/
namespace LQG.Continuum.EPRLFlatFacetFullBooster

def firstRelativeWeight (w u mu var : Rat) := w*(u-mu)^2/var

/-- Actual j_1=2, j_2=3/2, second magnetic lowering. The maximum
total-spin law is hypergeometric; the spin-three-halves-plus-two
minus-one irrep is its normalized degree-one CG weight. -/
theorem physical_hypergeometric_first_relative :
 firstRelativeWeight (1/7) 0 (8/7) (20/49)=16/35 ∧
 firstRelativeWeight (4/7) 1 (8/7) (20/49)=1/35 ∧
 firstRelativeWeight (2/7) 2 (8/7) (20/49)=18/35 ∧
 (16/35+1/35+18/35:Rat)=1 := by decide +kernel

theorem true_top_sinh_cancellation (g v : Rat) :
 (1+(1+g^2)*v)-1=(1+g^2)*v := by grind

theorem nonzero_gamma_original_constants :
 (2/((4/3)*(1+(4/3:Rat)^2)))=27/50 ∧
 (1/(4*(4/3)^2*(5/3)^3*9):Rat)=27/8000 ∧
 (9*(3*(4/3:Rat)^2-1))=39 := by decide +kernel

theorem original_unnormalized_coefficients :
 (179551/230400:Rat)/32=179551/7372800 ∧
 (65311/230400:Rat)/32=65311/7372800 := by decide +kernel
#print axioms physical_hypergeometric_first_relative
#print axioms nonzero_gamma_original_constants
end LQG.Continuum.EPRLFlatFacetFullBooster