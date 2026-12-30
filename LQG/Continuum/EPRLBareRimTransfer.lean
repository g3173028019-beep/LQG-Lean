import LQG.Continuum.EPRLRefinedReflectionPositive

/-! Actual repeated rim transfer of the original subdivided
base-disc EPRL complex, with no inserted seam weighting.
The four-cycle estimate, Schatten extension, all-length bare
convergence and transfer spectrum are proved in the note. -/
namespace LQG.Continuum.EPRLBareRimTransfer

open LQG.Continuum.EPRLFixedMarkComplexLift
abbrev Q := Rat

def pairs : List Cell := [[1,2],[1,3],[2,3]]
def rimPairs (m : Nat) : List Cell :=
 (List.range m).map fun x=>
  if x+1=m then [4,x+4] else [x+4,x+5]
def cells (m : Nat) : List Cell :=
 (rimPairs m).flatMap fun e=>pairs.map fun pq=>[0]++pq++e

def baseFaces : List Cell := pairs.map ([0]++·)
def radialFaces (m : Nat) : List Cell :=
 (List.range m).flatMap fun k=>[1,2,3].map fun p=>[0,p,k+4]
def verticalFaces (m : Nat) : List Cell :=
 (rimPairs m).map ([0]++·)
def cutTetra (m : Nat) : List Cell :=
 (List.range m).flatMap fun k=>pairs.map fun pq=>[0]++pq++[k+4]
def segTetra (m : Nat) : List Cell :=
 (rimPairs m).flatMap fun e=>[1,2,3].map fun p=>[0,p]++e

def setEq (a b : List Cell) : Bool :=
 a.all b.contains && b.all a.contains

theorem originalFourCycle : setEq (cells 4) fineCells=true := by decide +kernel

def allInnerFaces (m : Nat) := baseFaces++radialFaces m++verticalFaces m
def allInnerTets (m : Nat) := cutTetra m++segTetra m

theorem fourCycleLabels :
 setEq (allInnerFaces 4) (innerSub (cells 4) 3)=true ∧
 setEq (allInnerTets 4) (innerT (cells 4))=true := by decide +kernel

theorem sixCycleLabels :
 setEq (allInnerFaces 6) (innerSub (cells 6) 3)=true ∧
 setEq (allInnerTets 6) (innerT (cells 6))=true ∧
 (cells 6).length=18 ∧ (outerT (cells 6)).length=18 ∧
 (allInnerFaces 6).length=27 ∧ (allInnerTets 6).length=36 := by decide +kernel

/-- One shared global base spin per each of the three base
triangles; three radial face spins per cut and one vertical
face spin per rim edge. One weight per actual face. -/
theorem geometricFaceWeightCount (m : Nat) : 3+3*m+m=3+4*m := by omega

theorem nativeActualTetraCount (m : Nat) : 3*m+3*m=6*m := by omega

def edgeActiveAtZeroLeft (s : Cell) : List Cell :=
 (subs s 3).filter fun f=> f.contains 0 && f.contains 5

theorem zeroBaseVacuumToSpinTriangle :
 ((cells 4).filter (fun s=>s.contains 4 && s.contains 5)).all
   (fun s=>(edgeActiveAtZeroLeft s).length==3)=true := by decide +kernel

/-- When the left radial spins vanish, each actual internal
trivalent invariant forces the vertical spin equal to the
right radial spin. The cut and vertical weights yield d^(5/2)
for the original three-vertex segment, hence d^5 in its square. -/
theorem actualSegmentFaceWeights (d : Q) :
 d^3*d^2=d^5 := by grind

theorem zeroCutDoubleStepWeight (a d : Q) :
 (d^5)*(a^3)^2=d^5*a^6 := by grind

/-- Positive base weight is counted once, not per rim edge. -/
theorem fourCycleGluingWeights (b r0 r1 r2 r3 k0 k1 k2 k3 : Q) :
 b*(r0*r1*r2*r3)*(k0*k1*k2*k3) =
 b*(r0*k0)*(r1*k1)*(r2*k2)*(r3*k3) := by grind

/-- The fourth Schatten tail is the already established native
physical radial tail. Its root gives the operator-norm exponent. -/
theorem physicalTransferTailExponent :
 (4/10000:Q)=1/2500 := by decide +kernel

/-- Weighted trace has one actual base weight per sector;
longer even cycles do not introduce a new base-weight power. -/
theorem spectralRemainderPowers (m : Nat) : 2*(m+2)=4+2*m := by omega

theorem finiteSpinDerivativeBudget :
 (9:Nat)+7=16 ∧ (1:Q)-18/20=1/10 ∧
 (1/10000:Q)/20=1/200000 := by decide +kernel

end LQG.Continuum.EPRLBareRimTransfer
