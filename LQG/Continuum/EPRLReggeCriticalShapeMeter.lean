import Init
namespace LQG.Continuum.EPRLReggeCriticalShapeMeter
/-- Closing C-face direction opening in units d²; areas 1/4 and 1/2, shared length²=25/16. -/
theorem openingScale : 144*25=225*16 := by decide
theorem orderedOpening : 745375*1806336 < 14575*115605504 := by decide
theorem orderedOccupancy : 745375*10584 < 14575*677376 := by decide
theorem referenceAngular : (25:Nat)=4^2+3^2 := by decide
end LQG.Continuum.EPRLReggeCriticalShapeMeter
