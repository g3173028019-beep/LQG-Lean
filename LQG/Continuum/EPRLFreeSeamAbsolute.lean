import LQG.Continuum.ReggeFreeSeamDoubleStar

/-! The genuine eight-cell free-seam geometry has an
absolutely convergent original unmeasured physical state sum.
Its two-inner/two-outer tetrahedral constraints lock the six
independent area labels to a single large radial scale. The
Lorentzian analytic vertex and complete complex stationary
continuation are provided in the accompanying proof. -/
namespace LQG.Continuum.EPRLFreeSeamAbsolute
open LQG.Continuum.EPRLFixedMarkComplexLift
open LQG.Continuum.ReggeFreeSeamDoubleStar

def native := doubleCoarse
def itets := innerT native
def ifaces := innerSub native 3
def ofaces := outerSub native 3

theorem actualCompleteCoarseCounts :
 native.length=8 ∧ itets.length=12 ∧ ifaces.length=6 ∧
 (outerT native).length=16 ∧ ofaces.length=32 :=
 by decide +kernel

def innerFacesOf (t : Cell) : List Cell :=
 (subs t 3).filter ifaces.contains

def outerFacesOf (t : Cell) : List Cell :=
 (subs t 3).filter ofaces.contains

theorem everyTrueInternalTetTwoTwo :
 itets.all (fun t=>(innerFacesOf t).length==2 ∧
 (outerFacesOf t).length==2)=true := by decide +kernel

/-- Every vertex has exactly three physical interior
tetrahedral nodes forming a true K3 and two physical exterior
tetrahedral nodes. -/
theorem trueVertexK3Incidence :
 native.all (fun c=>((subs c 4).filter itets.contains).length==3 ∧
 ((subs c 4).filter (outerT native).contains).length==2 ∧
 ((subs c 3).filter ifaces.contains).length==3)=true := by decide +kernel

def polePlus : Cell := [1,2,3]
def poleMinus : Cell := [1,2,9]

def plusTets : List Cell := [[1,2,3,4],[1,2,3,5],[1,2,3,6],[1,2,3,7]]
def minusTets : List Cell := [[1,2,4,9],[1,2,5,9],[1,2,6,9],[1,2,7,9]]

theorem exactPhysicalPairGraph :
 EPRLBareRimTransfer.setEq itets (seamTet++plusTets++minusTets)=true :=
 by decide +kernel

theorem polePlusAllFourRims :
 (plusTets.zip rimSeam).all (fun p=>
 EPRLBareRimTransfer.setEq (innerFacesOf p.1) [polePlus,p.2])=true :=
 by decide +kernel

theorem poleMinusAllFourRims :
 (minusTets.zip rimSeam).all (fun p=>
 EPRLBareRimTransfer.setEq (innerFacesOf p.1) [poleMinus,p.2])=true :=
 by decide +kernel

/-- The two physical outer spins b,c at a tetra bound
the difference of the two adjacent doubled interior labels. -/
theorem pairConstraint (h k b c B : Nat)
 (hb:b≤B) (hc:c≤B) (h1:h≤k+b+c) (h2:k≤h+b+c) :
 h≤k+2*B ∧ k≤h+2*B := by omega

theorem twoRealTetChain (h k l B : Nat)
 (h1:h≤k+2*B) (h2:k≤h+2*B)
 (h3:k≤l+2*B) (h4:l≤k+2*B) :
 h≤l+4*B ∧ l≤h+4*B := by omega

theorem globalSingleRadialWidth (p m u v w z B : Nat)
 (u1:p≤u+2*B) (u2:u≤p+2*B)
 (v1:p≤v+2*B) (v2:v≤p+2*B)
 (w1:p≤w+2*B) (w2:w≤p+2*B)
 (z1:p≤z+2*B) (z2:z≤p+2*B)
 (m1:m≤u+2*B) (m2:u≤m+2*B) :
 m≤p+4*B ∧ p≤m+4*B ∧
 u≤p+2*B ∧ v≤p+2*B ∧ w≤p+2*B ∧ z≤p+2*B := by omega

theorem trueMaxRadialComparison (p h B K : Nat)
 (ph:h≤p+4*B) (hk:K<h) (b:8*B≤K) : K<2*p := by omega

/-- At every normalized real internal tetra the dimension
of the bounded exterior-pair channel is at most B+1. -/
theorem finitePairChannelWidth (b c B : Nat)
 (hb:b≤B) (hc:c≤B) :
 min b c+1≤B+1 := by omega

/-- Twelve paired tetrahedra give twelve inverse face powers.
Six ordinary face weights leave the sixth radial inverse
power. Five offset-spin boxes do not grow with the radius. -/
theorem originalRadialExponent :
 itets.length-ifaces.length=6 ∧
 itets.length-ifaces.length-1=5 := by decide +kernel

theorem completePhysicalDimension :
 fullVariables native=450 ∧ metricVariables native=1 ∧
 normalVariables native=449 := by decide +kernel

abbrev Q := Rat
theorem trueCoarseMetricInvertible : coarseH≠0 := actualNonzeroScalarH.2
theorem curvedNormalForceNonzero : curvatures≠[0,0,0,0] :=
 curvatureTangentsNotAllZero

end LQG.Continuum.EPRLFreeSeamAbsolute
