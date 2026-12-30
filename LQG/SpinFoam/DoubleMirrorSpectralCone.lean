import LQG.SpinFoam.PointwiseMirrorFullTransfer

/- Two different pointwise seams of the genuine 24-cell link. -/
namespace LQG.SpinFoam.DoubleMirrorSpectralCone
open LQG.SpinFoam.GrowingMatchedEquatorReturn
open LQG.SpinFoam.PointwiseMirrorFullTransfer

def swap23 (x : Nat) : Nat :=
  x-4*bitN x 2-8*bitN x 3+8*bitN x 2+4*bitN x 3
def left23 (x : Nat) : Bool := bitN x 2==1 && bitN x 3==0
def r2Faces := allFaces.filter (fun t =>
  left23 t.1 || left23 t.2.1 || left23 t.2.2)
def s2Faces := allFaces.filter (fun t => !r2Faces.contains t)
def r2Edges := allEdges.filter (fun e => r2Faces.any (containsEdge e))
def s2Edges := allEdges.filter (fun e => s2Faces.any (containsEdge e))
def seam2 := r2Edges.filter (fun e => s2Edges.contains e)
def seam2V := nodes.filter (fun x => seam2.any (fun e => e.1==x || e.2==x))
def move23 (e : Nat × Nat) := (swap23 e.1,swap23 e.2)

set_option maxHeartbeats 1000000 in
theorem twoRealMirrors :
    r2Faces.length=12 ∧ s2Faces.length=12 ∧
    seam2=[(1,3),(1,13),(2,3),(2,14),(12,13),(12,14)] ∧
    seam2V=[1,2,3,12,13,14] ∧
    (seamV.filter (fun x => seam2V.contains x))=[3,12] ∧
    (seamE.filter (fun e => seam2.contains e)).isEmpty=true ∧
    seamE.all (fun e => seamE.contains (move23 e) && !(move23 e==e))=true ∧
    seam2.all (fun e => seam2.contains (permEdge e) && !(permEdge e==e))=true ∧
    nodes.all (fun x => swap23 (swap01 x)==swap01 (swap23 x))=true := by decide +kernel

#print axioms twoRealMirrors
end LQG.SpinFoam.DoubleMirrorSpectralCone
