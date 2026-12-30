import Init.Grind
namespace LQG.Continuum.EPRLReggeFullAreaSource

/-- If a dephased band coefficient is positive up to a relative error,
its real part after the common phase rotation has the same sign. -/
theorem positiveMass (m e : Rat) (hm : 0 < m) (he : 2*e ≤ m) : 0 < m-e := by grind

/-- Integer plateau in the difference of bandwidth N and XN low-pass filters. -/
theorem plateauOrder (n x h : Nat) (hx : 2 ≤ x) (lo : 2*n ≤ h) (hi : h ≤ x*n) :
  n ≤ h ∧ h ≤ 2*(x*n) := by omega

theorem edgeCountPoly (N d : Nat) : N*d^4*d^4=N*d^8 := by grind

end LQG.Continuum.EPRLReggeFullAreaSource
