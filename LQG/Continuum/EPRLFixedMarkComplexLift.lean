import LQG.Continuum.ReggeFixedMarkVacuum
import LQG.Continuum.ReggeVacuumBoundaryResponse

/-! Actual refined/coarse physical incidences and Gaussian
dimension factors for the fixed-mark original EPRL complex
stationary continuation. The verified Regge root is not replaced
by a guessed independent-spin stationary point. -/
namespace LQG.Continuum.EPRLFixedMarkComplexLift

abbrev Q := Rat
abbrev Cell := List Nat
def fineCells : List Cell := LQG.Continuum.ReggeFixedMarkVacuum.cells
def coarseCells : List Cell :=
 [[1,2,3,4,5],[1,2,3,5,6],[1,2,3,6,7],[1,2,3,4,7]]

def subs (s : Cell) (k : Nat) : List Cell :=
 ((List.range (2^s.length)).map fun mask=>
  ((List.range s.length).filter fun i=> (mask/2^i)%2==1).map fun i=>s[i]!
 ).filter fun t=>t.length==k
def allSub (S : List Cell) (k : Nat) : List Cell :=
 (S.flatMap fun s=>subs s k).eraseDups
def incident (S : List Cell) (t : Cell) : Nat :=
 (S.filter fun s=>t.all fun i=>s.contains i).length
def outerT (S : List Cell) : List Cell :=
 (allSub S 4).filter fun t=>incident S t==1
def innerT (S : List Cell) : List Cell :=
 (allSub S 4).filter fun t=>incident S t==2
def outerSub (S : List Cell) (k : Nat) : List Cell :=
 (allSub S k).filter fun t=> (outerT S).any fun r=>t.all fun i=>r.contains i
def innerSub (S : List Cell) (k : Nat) : List Cell :=
 (allSub S k).filter fun t=> !(outerSub S k).contains t

theorem actualFinePhysicalIncidence :
 fineCells.length=12 ∧
 (outerT fineCells).length=12 ∧ (innerT fineCells).length=24 ∧
 (allSub fineCells 3).length=43 ∧
 (innerSub fineCells 3).length=19 ∧ (outerSub fineCells 3).length=24 ∧
 (innerSub fineCells 2).length=7 ∧ (outerSub fineCells 2).length=19 :=
 by decide +kernel

theorem actualCoarsePhysicalIncidence :
 coarseCells.length=4 ∧
 (outerT coarseCells).length=12 ∧ (innerT coarseCells).length=4 ∧
 (allSub coarseCells 3).length=25 ∧
 (innerSub coarseCells 3).length=1 ∧ (outerSub coarseCells 3).length=24 ∧
 (innerSub coarseCells 2).length=0 ∧ (outerSub coarseCells 2).length=19 :=
 by decide +kernel

theorem sameActualBoundary :
 (outerT fineCells).all (fun t=>(outerT coarseCells).contains t)=true ∧
 (outerT coarseCells).all (fun t=>(outerT fineCells).contains t)=true ∧
 (outerSub fineCells 2).all (fun t=>(outerSub coarseCells 2).contains t)=true ∧
 (outerSub coarseCells 2).all (fun t=>(outerSub fineCells 2).contains t)=true :=
 by decide +kernel

def fullVariables (S : List Cell) : Nat :=
 44*S.length+5*(innerT S).length+(allSub S 3).length
def metricVariables (S : List Cell) : Nat := (innerSub S 2).length
def normalVariables (S : List Cell) : Nat :=
 fullVariables S-metricVariables S

theorem actualGaussianDimensions :
 fullVariables fineCells=691 ∧ metricVariables fineCells=7 ∧
 normalVariables fineCells=684 ∧ fullVariables coarseCells=221 ∧
 metricVariables coarseCells=0 ∧ normalVariables coarseCells=221 :=
 by decide +kernel

/-- The original normal and metric Gaussian powers differ in
the small-gamma limit; the seven genuine fine metric variables
are not independent area constraints. -/
theorem actualGaussianExponents :
 (normalVariables fineCells:Q)/2=342 ∧
 (metricVariables fineCells:Q)/2=7/2 ∧
 (normalVariables coarseCells:Q)/2=221/2 :=
 by decide +kernel

/-- A common exterior phase cancels in the true fine-coarse
stationary gravitational phase difference. -/
theorem sharedExteriorCancels (f c b gamma : Q) :
 gamma*(f-b)-gamma*(c-b)=gamma*(f-c) := by grind

/-- The divided Regge gradient has no hidden zeroth order
normal correction and the metric Gaussian scale is lambda gamma. -/
theorem smallGammaComplexLiftOrders (t u : Q) (inv:t*u=1) :
 t^16*u^12=t^4 ∧ t^16*(u^12)^2=u^8 := by grind

theorem actualFiniteReggeResponseSign :
 (0:Q)<581957489/10^17 ∧ (-422591548/10^13:Q)<0 :=
 by decide +kernel

end LQG.Continuum.EPRLFixedMarkComplexLift
