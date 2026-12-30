import Init.Grind
namespace LQG.Continuum.EPRLReggeSupercriticalOppositeTips

/-- Squared heavy classical spin and its projection onto either actual pole. -/
theorem poleProjection (J t : Rat) :
  (2*J)*(J*(1+t))=J^2*(2+2*t) := by grind

/-- CPMG-free determinant-one inverse of an opposite Gauss tip on (1,z). -/
theorem reversedAction (a b c z v : Rat) :
  (a-a*c*z, -a*b+(v+a*b*c)*z)=
  (a*(1-c*z),-a*b*(1-c*z)+v*z) := by apply Prod.ext <;> grind

theorem transverseEnergy (l m : Rat) :
    l^2-m^2=(l-m)*(l+m) := by grind

theorem upperAdmissibility (T s h : Nat) (hs : h≤T+s) :
    h-s≤T := by omega

end LQG.Continuum.EPRLReggeSupercriticalOppositeTips
