import LQG.SpinFoam.MatchedSpinOneDecoration

/- Actual intersecting seam stars yielding two reflected
nondegenerate-shape four-valent tetra tags. -/
namespace LQG.SpinFoam.MatchedLocalVolumeGeometry
open LQG.SpinFoam.GrowingMatchedEquatorReturn
open LQG.SpinFoam.PointwiseMirrorFullTransfer
open LQG.SpinFoam.MatchedSpinOneDecoration
open Lean.Grind Std

def starX := allEdges.filter (fun e => e.1==4 && rank e.2==2)
def starZ := allEdges.filter (fun e => e.2==7 && rank e.1==2)
def unionStars := starX ++ starZ
def zeroJoint := unmatched.filter (fun e => !unionStars.contains e)
def remaining (vs : List Nat) := vs.filter (fun x => x != 4 && x != 7)
def overlaps := allFaces.filter (fun t => hasV t 4 && hasV t 7)
def singles := allFaces.filter (fun t => hasV t 4 != hasV t 7)
def unaffected := allFaces.filter (fun t => !hasV t 4 && !hasV t 7)

set_option maxHeartbeats 1800000 in
theorem actualVolumeRouting :
    starX=[(4,5),(4,6),(4,12)] ∧ starZ=[(3,7),(5,7),(6,7)] ∧
    (unionStars.map permEdge).all (fun e => unionStars.contains e)=true ∧
    overlaps=[(4,5,7),(4,6,7)] ∧
    singles.length=8 ∧ unaffected.length=14 ∧
    seamE.contains (4,7)=true ∧ matched.contains (4,7)=true ∧
    swap01 4=4 ∧ swap01 7=7 ∧
    reachOn zeroJoint [3]=remaining nodes ∧
    reachOn (zeroJoint.filter (fun e => rEdges.contains e))
       (remaining seamV)=remaining rVerts ∧
    reachOn (zeroJoint.filter (fun e => sEdges.contains e))
       (remaining seamV)=remaining sVerts := by decide +kernel

/-- Distinct macro low legs make the four-label signed resonance
strictly impossible, uniformly by their actual ratio margins. -/
def sgn (s : Bool) (a : Int) : Int := if s then a else -a

theorem fourSpinSignedGap (a l z d : Int)
    (hl : 0 ≤ l) (_hd : 0 < d) (h1 : d ≤ z-l)
    (h2 : d ≤ 2*a-l-z) (s1 s2 s3 s4 : Bool) :
    let t := sgn s1 a+sgn s2 a+sgn s3 l+sgn s4 z
    t ≤ -d ∨ d ≤ t := by
  cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;>
    simp [sgn] <;> omega

/-- Four times the squared triple flux of the explicit right-angle
low-leg closed shape, using a,a,l,z as lengths. -/
def tripleSq4 (a l z : Int) := (4*a*a-l*l-z*z)*l*l*z*z

theorem strictClosedTriple (a l z : Int) (hl : 0 < l) (hz : 0 < z)
    (h : l*l+z*z < 4*a*a) : 0 < tripleSq4 a l z := by
  unfold tripleSq4
  exact Int.mul_pos (Int.mul_pos
    (Int.mul_pos (Int.mul_pos (by omega) hl) hl) hz) hz

theorem productionPowers :
    14*5+8*10+2*13=176 ∧ 176=2*88 ∧
    88=17+71 ∧ 71=30+41 := by decide

#print axioms actualVolumeRouting
#print axioms fourSpinSignedGap
#print axioms strictClosedTriple
end LQG.SpinFoam.MatchedLocalVolumeGeometry
