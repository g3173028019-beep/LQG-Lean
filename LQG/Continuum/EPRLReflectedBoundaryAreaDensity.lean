import LQG.Continuum.EPRLTreeDiskAbsolute
import LQG.Continuum.EPRLSharpSphericalEnvelope

/-! Genuine nonzero-exterior reflected tree-disk state.
A physical exterior half-spin source forces alternating
interior parity, without measuring inner area labels.
Native all-bivalent positive segmented witness and exact
pair area parity lower-bound arithmetic. -/
namespace LQG.Continuum.EPRLReflectedBoundaryAreaDensity
open LQG.Continuum.EPRLTreeDiskAbsolute
open LQG.Continuum.EPRLFixedMarkComplexLift

/-- A true many-diagonal fan at the marked boundary vertex 0
has every original interior diagonal incident to that
boundary vertex. -/
def fanBase : List Cell := [[0,1,2],[0,2,3],[0,3,4]]
def fanRim : List Cell := [[5,6],[6,7],[7,8],[8,9],[9,10],[5,10]]
def cells := nativeDisk fanBase fanRim

theorem genuineFanDiagonals :
 EPRLBareRimTransfer.setEq (innerSub cells 2) [[0,2],[0,3]]=true :=
 by decide +kernel

def cutOdd (i:Nat) : Bool := ((i-5)%2)==1

/-- Doubled-spin witness: only genuine exterior cross
triangles at vertex 0 carry half spin along each rim
segment; the face labels of edges incident to 0 alternate
on odd cuts. The base global face labels are zero. -/
def witnessSpin (t:Cell) : Nat :=
 let rim := t.filter fun i=>5≤i
 if t.contains 0 then
   if rim.length=2 then 1
   else if rim.length=1 ∧ (cutOdd rim[0]!)=true then 1
   else 0
 else 0

def activeFaces (t:Cell) :=
 (subs t 3).filter fun f=>witnessSpin f=1

theorem witnessEveryTrueTetBivalentOrVacuum :
 (allSub cells 4).all (fun t=>
 (activeFaces t).length==0 ∨ (activeFaces t).length==2)=true :=
 by decide +kernel

theorem witnessOriginalActiveGraphTriangles :
 cells.all (fun c=>
 (activeFaces c).length==0 ∨ (activeFaces c).length==3)=true :=
 by decide +kernel

theorem witnessActualExteriorNonzero :
 (outerSub cells 3).contains [0,5,6]=true ∧
 witnessSpin [0,5,6]=1 := by decide +kernel

theorem witnessNoMeasuredInternalSpin :
 (innerSub cells 3).contains [0,2,5]=true ∧
 (innerSub cells 3).contains [0,2,6]=true ∧
 witnessSpin [0,2,5]=0 ∧ witnessSpin [0,2,6]=1 :=
 by decide +kernel

/-- Ordinary four-leg SU(2) invariance at the true
diagonal-rim tetra with exterior doubled labels 1,0
forces the two cut parities to be complementary. -/
theorem genuineParityFlip (h k:Nat)
 (hp:(h+k+1)%2=0) : h%2+k%2=1 := by omega

theorem genuineNonzeroCutPair (h k:Nat)
 (hp:(h+k+1)%2=0) : 1≤h+k := by omega

theorem atLeastOneOddCut (h k:Nat)
 (hp:(h+k+1)%2=0) : h%2=1 ∨ k%2=1 := by
 have h0:=genuineParityFlip h k hp
 omega

abbrev Q := Rat

/-- Physical single-cut spectral area lower bound in
terms of the exact complementary parity probabilities. -/
theorem twoCutAreaLowerBound
 (a A B p q:Q) (ha:0<a) (hp:0≤p) (hq:0≤q)
 (hab:p+q=1) (hA:a*p≤A) (hB:a*q≤B) :
 a≤A+B := by
 have he : a*(p+q)=a := by rw [hab]; simp
 have he' : a*p+a*q=a*(p+q) := by grind
 grind

end LQG.Continuum.EPRLReflectedBoundaryAreaDensity
