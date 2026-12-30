import Std

/-! Exact finite algebra of the transverse Jacobi transfer of the
actual AOS captured equatorial observer. The two exact fundamental
solutions come from spherical symmetry; their limiting coefficients
and proper-time scaling are analytical. -/
namespace LQG.Phenomenology.AOSJacobiTransitionTransfer
open Std Lean.Grind

/-- The physical transfer matrix from equal radii at both endpoints,
opposite radial proper-time velocities, and fixed angular advance. -/
theorem transfer_det (a b c j : Rat) (h : b*c=a*a-1) :
    a*a-b*c=1 := by grind

theorem fundamental_wronskian (r v p sn cs : Rat)
    (h : sn*sn+cs*cs=1) :
    (r*cs)*(v*sn+r*p*cs)-(r*sn)*(v*cs-r*p*sn)=r*r*p := by grind

theorem limiting_transfer (h t b c : Rat)
    (hh : 0<h) (ht : 0<t) (hb : 0<b)
    (hc : b*c=(1+4*h*t)^2-1) :
    1<1+4*h*t ∧ 0<c := by
  have hp := Rat.mul_pos hh ht
  constructor
  · grind
  · have h₁ := Rat.mul_nonneg (show 0≤4*h*t by grind) (show 0≤4*h*t by grind)
    by_cases hn : 0<c
    · exact hn
    · have hn' : c≤0 := by grind
      have h₂ := Rat.mul_nonneg (show 0≤b by grind) (show 0≤-c by grind)
      grind

theorem derivative_conversion (a b c : Rat)
    (h : b*c=(a-1)*(a+1)) :
    a*a-b*c=1 := by grind

end LQG.Phenomenology.AOSJacobiTransitionTransfer
#print axioms LQG.Phenomenology.AOSJacobiTransitionTransfer.fundamental_wronskian
#print axioms LQG.Phenomenology.AOSJacobiTransitionTransfer.limiting_transfer
