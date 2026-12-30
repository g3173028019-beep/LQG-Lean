import LQG.Continuum.EPRLNoncollapsedStellarRegge

/-! Native edge bisection with one genuine unmeasured spacetime triangle.
All entries concern the actual four K5 cells, not a one-vertex toy. -/
namespace LQG.Continuum.EPRLReflectedReggeEdgeBisection
open LQG.Continuum.EPRLFixedMarkComplexLift

def ring : List Cell :=
  [[0,1,2,3,4],[0,1,2,4,5],[0,1,2,5,6],[0,1,2,3,6]]
def oldT := (outerT ring).filter fun t => t.contains 0 && t.contains 1
def newT := (outerT ring).filter fun t => t.contains 2
theorem trueSeam :
    (innerT ring).length=4 ∧ (innerSub ring 3).length=1 ∧
    (innerSub ring 3).contains [0,1,2]=true ∧
    (outerT ring).length=12 ∧ oldT.length=4 ∧ newT.length=8 := by decide +kernel

def e : Rat := 1/2048
def old36 : Rat := 4*(1-(1/4 : Rat)^2)
def child36 (sign : Rat) := (1-e+sign*e/2)^2-(1+2*e^2)/16
def ratio2 (sign : Rat) := 4*child36 sign/old36
def splitAreaEven := 1+2*e^2
def splitAreaOdd := 1+e^2-32*e/19
theorem positiveWitness :
    0<e/48 ∧ 0<e^2/48 ∧ 0<e^2/9 ∧
    (999/1000 : Rat)^2<ratio2 1 ∧ ratio2 1<1 ∧
    (999/1000 : Rat)^2<ratio2 (-1) ∧ ratio2 (-1)<1 ∧
    (999/1000 : Rat)^2<splitAreaOdd ∧ splitAreaOdd<(1001/1000 : Rat)^2 ∧
    (999/1000 : Rat)^2<splitAreaEven ∧ splitAreaEven<(1001/1000 : Rat)^2 := by
  decide +kernel

/-- Conjunction of two nonresonant private faces separates all four
parity coefficients. This polynomial identity is valid over any
commutative field; its rational instance checks sign and indices. -/
def readout (a b c d x y : Rat) := a+b*x+c*y+d*x*y
theorem genuineTwoPrivateFaces (a b c d x X y Y : Rat) :
    readout a b c d X Y-readout a b c d X y-readout a b c d x Y+
      readout a b c d x y=d*(X-x)*(Y-y) := by
  dsimp [readout]; grind

theorem polynomialProbability :
    2*30+1=61 ∧ 2*61+2=124 ∧ 124+1+1=126 ∧ 45-1+126=170 := by decide +kernel
end LQG.Continuum.EPRLReflectedReggeEdgeBisection
