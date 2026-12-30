import Init
namespace LQG.Continuum.EPRLReggeWholeAbsScale
/-- Sixteen heavy angular real dimensions and four light longitudinal ones. -/
theorem anisotropicPower : (3*16+4)/2=26 := by decide
/-- Two equal-sign tips; m=min(r_A,r_C), M=max(r_A,r_C). -/
theorem plateauExponent (m M : Int) : -2*M-2*m+4*m = -2*(M-m) := by omega
theorem escapedExponent (m M b : Int) :
    -2*M-2*m+4*b = -2*(M-m)-4*(m-b) := by omega
end LQG.Continuum.EPRLReggeWholeAbsScale
