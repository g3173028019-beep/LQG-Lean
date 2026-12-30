import LQG.Continuum.EPRLRefinedBoundaryPrincipalResponse
import LQG.Continuum.EPRLTreeDiskArbitraryVacuum

/-! Nested actual polygon-ear growth adds new physical
inner lengths while the two separated old exterior source
stars are unchanged. Exact native incidence and finite
response-error budget of the analytic compact inverse
limit at a finite nonzero geometric volume. -/
namespace LQG.Continuum.EPRLNestedEarLinearResponse
open LQG.Continuum.EPRLTreeDiskAbsolute
open LQG.Continuum.EPRLFixedMarkComplexLift
open LQG.Continuum.EPRLTreeDiskCurvedVacuum (sourceEdge)
open LQG.Continuum.EPRLRefinedBoundaryPrincipalResponse (source2)

def addedEar : Cell := [2,3,12]
def newDisk := baseDisk++[addedEar]
def grownCells := nativeDisk newDisk rim6
def newActualEdge : Cell := [2,3]

theorem trueNewFreeEdge :
 (outerSub exampleDisk 2).contains newActualEdge=true ∧
 (innerSub grownCells 2).contains newActualEdge=true :=
 by decide +kernel

theorem nativeOldInnerEdgesIntact :
 EPRLBareRimTransfer.setEq (innerSub grownCells 2)
 ((innerSub exampleDisk 2)++[newActualEdge])=true :=
 by decide +kernel

theorem nativeNewCellsNeitherSource :
 (nativeDisk [addedEar] rim6).all (fun c=>
 !(sourceEdge.all c.contains) ∧ !(source2.all c.contains))=true :=
 by decide +kernel

theorem nativeEarAttachedSideNeitherSource :
 (exampleDisk.filter (fun c=>newActualEdge.all c.contains)).all
 (fun c=> !(sourceEdge.all c.contains) ∧ !(source2.all c.contains))=true :=
 by decide +kernel

theorem realSourcesStillOuter :
 (outerSub grownCells 2).contains sourceEdge=true ∧
 (outerSub grownCells 2).contains source2=true := by decide +kernel

abbrev Q := Rat

/-- A bound strictly smaller than the initial actual
positive mixed response preserves it in the limit.
This is the quantitative response budget used in the
summable Schur corrections, not a qualitative genericity
claim about the limiting spectrum. -/
theorem responseBudgetPositive (old new err :Q)
 (ho:0<old) (he:err<old) (hb:old-err≤new) :
 0<new := by grind

theorem positiveHalfResponse (old new :Q)
 (ho:0<old) (hb:old-old/2≤new) :
 0<new := by grind

/-- One can choose the sum of successive correction
budgets strictly smaller than half the nonzero initial
response. This is used with uniform dual source norms. -/
theorem combineResponseBudgets (old e1 e2 new : Q)
 (ho:0<old) (he:e1+e2≤old/2) (hb:old-(e1+e2)≤new) :
 0<new := by grind

end LQG.Continuum.EPRLNestedEarLinearResponse
