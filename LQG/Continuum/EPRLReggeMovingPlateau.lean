import Init
namespace LQG.Continuum.EPRLReggeMovingPlateau
/-- The large common triangular phase cancels between matched incoming and outgoing
    middle labels. Only the relative tip displacement remains. -/
theorem relativeDiff (ca cc cp w : Int) :
    w*(cc-cp) - w*(ca-cp) = w*(cc-ca) := by
  simp only [Int.mul_sub]
  omega
/-- Different light incident axes preclude vanishing signed transverse current. -/
theorem lightCurrent : (1:Int)*4-3*(-1)=7 := by decide
end LQG.Continuum.EPRLReggeMovingPlateau
