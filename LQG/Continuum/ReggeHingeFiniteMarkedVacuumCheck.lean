import Init
namespace LQG.Continuum.ReggeHingeFiniteMarkedVacuumCheck

theorem actualBoundaryScale :
  -4*(1/512:Rat)*(2*(1/64)+1/512) = -17/65536 := by decide +kernel

theorem contractionMapsIn :
  (1/10^38:Rat) + (1/10^12)*(1/10^20) < 1/10^20 := by decide +kernel

theorem separatedRod :
  (-1737/10^9:Rat) < -1736/10^9 ∧ (-1736/10^9:Rat)<0 := by decide +kernel

theorem separatedHeight :
  (0:Rat)<1030/10^12 ∧ (1030/10^12:Rat)<1032/10^12 := by decide +kernel

end LQG.Continuum.ReggeHingeFiniteMarkedVacuumCheck
