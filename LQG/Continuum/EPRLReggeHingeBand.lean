import Init
namespace LQG.Continuum.EPRLReggeHingeBand
theorem rmsExponent : 2*71-2-1 = 139 := by decide
theorem coherentExponent : 71-1-1=69 := by decide
theorem numberQuarterBand (n : Nat) :
  ((4*n)*3)/4-((4*n)/4)+1=2*n+1 := by omega
end LQG.Continuum.EPRLReggeHingeBand
