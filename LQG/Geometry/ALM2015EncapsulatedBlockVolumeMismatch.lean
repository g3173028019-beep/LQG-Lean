import Lean
import LQG.Geometry.ALM2015PhysicalBlockShapeBound
/- Actual high-cycle encapsulation: low route factor, four
   boundary punctures and incompatible coarse-volume spectrum.
   All finite graph and Casimir quantities refer to the same
   original 10→18 rigid graph and physical point sector. -/
namespace LQG.Geometry.ALM2015EncapsulatedBlockVolumeMismatch
open LQG.Geometry.ALM2015PhysicalRefinementWilson (nbr pathEdges)
open LQG.Geometry.ALM2015HighSpinPerfectTransferTower (isHigh)
open LQG.Geometry.ALM2015PhysicalBlockShapeBound (whole highCut lowCut)

def expanded : List Nat := 0::whole
theorem actualFourLowBoundary :
    lowCut expanded=[(0,4),(0,5),(0,8),(13,2)] := by decide
theorem noHighBoundary : highCut expanded=[] := by decide

def lowPath : List Nat := [0,10,16,13,2]
def lowCycle : List Nat := [11,12,15,14,17,11]
def lowPairs (p : List Nat) : List (Nat×Nat) := p.zip p.tail
def lowEdges (p : List Nat) : Bool :=
  (lowPairs p).all fun (u,v) => (nbr u).contains v && !(isHigh u v)

theorem actualLowPath : lowEdges lowPath=true := by decide
theorem actualLowCycle : lowEdges lowCycle=true := by decide
theorem exactlyBareAtEachAddedVertex :
    whole.all (fun v =>
      ((nbr v).filter fun u => !(isHigh v u)).length==2)=true := by decide
theorem allAddedCovered :
    (List.range 8).all (fun i =>
      (lowPath.contains (10+i) != lowCycle.contains (10+i)))=true := by decide

/-- Four fundamental root AL volume fourth power is 3 nu^4;
    the least positive high-spin top grouped volume, j=1,
    has fourth power 8 nu^4. Thus a single genuinely
    nonzero inserted volume already exceeds the coarse cap. -/
def oldVol4 : Nat := 3
def newVol4 (j : Nat) : Nat := 4*j*(j+1)
theorem newMinimumStrict (j : Nat) (hj : 0<j) :
    oldVol4<newVol4 j := by
  have h1 : 4*1*(1+1)≤4*j*(j+1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 4 hj) (by omega)
  unfold oldVol4 newVol4
  omega

/-- A positive inserted event implies a total-volume reading
    strictly above the coarse operator's maximum. -/
theorem totalExceedsOnEvent (coarseCap old new : Rat)
    (ho : 0≤old) (hn : coarseCap<new) :
    coarseCap<old+new := by grind

/-- Total ordinary four-old-edge flux closure on a one-loop
    target: the two old edges paired to loop ends have
    independent maximally mixed spin-half marginals; the
    other two form a singlet. Four times closure Casimir
    is 4*(3/2)=6. Root has closure zero. -/
def closure4 (pairDot4 : List Int) : Int :=
  4*3 + 2*pairDot4.foldl (·+·) 0

theorem rootClosure :
    closure4 [-3,0,0,0,0,-3]=0 := by decide
theorem oneLoopClosure (i : Nat) (hi : i<6) :
    closure4 ((List.range 6).map fun j=> if i=j then -3 else 0)=6 := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases h with h|h|h|h|h|h <;> subst i <;> decide

/-- On a root+one-loop state Fz, the graph-preserving closure
    squared expectation is (3/2)*||z||² / ||Fz||²:
    a bounded root norm cannot drive it to zero uniformly.
    The denominator-free normalization bound is checked here. -/
theorem closureDefectPositive (loop root bound : Rat)
    (hl : 0<loop) (hr : 0≤root)
    (hbound : root≤bound*loop) :
    0<(3/2)*loop ∧ loop+root≤(1+bound)*loop := by
  constructor
  · exact Rat.mul_pos (by grind) hl
  · grind

#print axioms actualFourLowBoundary
#print axioms noHighBoundary
#print axioms actualLowCycle
#print axioms newMinimumStrict
#print axioms oneLoopClosure
#print axioms closureDefectPositive
end LQG.Geometry.ALM2015EncapsulatedBlockVolumeMismatch
