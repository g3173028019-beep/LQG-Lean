import LQG.SpinFoam.PointwiseMirrorFullTransfer

/- Exact actual matching-edge split across the pointwise fixed seam.
   Positive radial affinity and full-spectrum comparison are analytical. -/
namespace LQG.SpinFoam.MatchedHalfAffinity
open LQG.SpinFoam.GrowingMatchedEquatorReturn
open LQG.SpinFoam.PointwiseMirrorFullTransfer
open Lean.Grind

def rMatched := matched.filter (fun e => rEdges.contains e && !seamE.contains e)
def sMatched := matched.filter (fun e => sEdges.contains e && !seamE.contains e)

set_option maxHeartbeats 1000000 in
theorem exactMatchedHalfSplit :
    rMatched.length=5 ∧ sMatched.length=5 ∧ seamMatched.length=2 ∧
    rMatched.all (fun e => sMatched.contains (permEdge e))=true ∧
    sMatched.all (fun e => rMatched.contains (permEdge e))=true ∧
    matched.all (fun e => rMatched.contains e || sMatched.contains e ||
                          seamMatched.contains e)=true := by decide +kernel

theorem radialFactorIdentity {R : Type} [CommRing R]
    (c a b : R) :
    (c*a*b)^2=(c*a^2)*(c*b^2) := by grind only

theorem squaredRootAffinityCleared {R : Type} [CommRing R] (u v : R) :
    (u-v)^2=u^2+v^2-2*u*v := by grind only

#print axioms exactMatchedHalfSplit
#print axioms radialFactorIdentity
end LQG.SpinFoam.MatchedHalfAffinity
