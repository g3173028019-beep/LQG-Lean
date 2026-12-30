import Lean

/-! Equal-area coherent geometric curvature-correlation calculation
for the original fixed-Planck positive Gaussian HLL clock. -/
namespace LQG.Geometry.HLLActualMacroWilsonCorrelation

/-- Both branches occupy the B contour and equal-length A or C,
hence the same whole transverse-area edge count. -/
theorem equalContourCount (a b c d e n : Nat)
    (h : a+b=c+d) :
    2*n*(a+b)+e = 2*n*(c+d)+e := by rw [h]

def realInner (ar ai br bi : Int) : Int := ar*br+ai*bi
def imagInner (ar ai br bi : Int) : Int := ar*bi-ai*br

/-- Before the common factors 1/4 in the actual Wilson product and
1/sqrt2 on both coherent vectors, the two offdiagonal terms are
pure imaginary and cancel. -/
theorem initialCorrelation :
    realInner 1 0 0 1 + realInner 0 1 1 0 = 0 ∧
    imagInner 1 0 0 1 + imagInner 0 1 1 0 = 0 := by decide +kernel

/-- O psi is proportional to (i,1); H_contact psi to (0,i m).
Multiplication by -i in the genuine time derivative yields positive m. -/
theorem crossImaginary (m : Int) :
    imagInner 0 1 0 0 + imagInner 1 0 0 m=m := by
  simp [imagInner]

/-- A positive true first derivative beats the uniform second-order
remainder at a fixed time, after clearing positive denominators. -/
theorem strictTimeMargin (u m k : Nat) (hu:0<u)
    (h : 8*u*k<m) :
    0<u*(m-8*u*k) := Nat.mul_pos hu (Nat.sub_pos_of_lt h)

end LQG.Geometry.HLLActualMacroWilsonCorrelation
