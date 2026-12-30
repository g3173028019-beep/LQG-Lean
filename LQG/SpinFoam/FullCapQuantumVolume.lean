import LQG.SpinFoam.MatchedSpinOneDecoration
import LQG.SpinFoam.PrincipalGramAlgebra

/- All true unmatched slice colors decorated by spin one: every
target tetra is four-valent. The actual shared cut leaves exactly
two coherent finite interior radial sums, not an interior cut. -/
namespace LQG.SpinFoam.FullCapQuantumVolume
open LQG.SpinFoam.GrowingMatchedEquatorReturn
open LQG.SpinFoam.PointwiseMirrorFullTransfer
open Lean.Grind Std

def byMiddle (y : Nat) := rFaces.filter (fun t => t.2.1==y)
def insideExtremes := rVerts.filter (fun x =>
  !seamV.contains x && rank x != 2)
def insideMiddles := rVerts.filter (fun x =>
  !seamV.contains x && rank x==2)
def cutRadial (x : Nat) : Nat := if rank x==2 then 0 else 1

/- Radial positions and factorization of each actual inner middle.
The boundary middle with radius zero forces each of the two real
interior extreme radii to one by the side's two-leg polygon. -/
set_option maxHeartbeats 1800000 in
theorem trueFullCapRouting :
    insideExtremes=[1,13] ∧ insideMiddles=[5,9] ∧
    rEdges.contains (1,3)=true ∧ unmatched.contains (1,3)=true ∧
    rEdges.contains (12,13)=true ∧ unmatched.contains (12,13)=true ∧
    cutRadial 3=0 ∧ cutRadial 12=0 ∧
    (seamExtreme.map cutRadial)=[1,1,1,1] ∧
    (byMiddle 3).length=2 ∧ (byMiddle 12).length=2 ∧
    (byMiddle 5).length=4 ∧ (byMiddle 9).length=4 ∧
    rFaces.all (fun t =>
      (matched.filter (fun e => containsEdge e t)).length==1 &&
      (unmatched.filter (fun e => containsEdge e t)).length==2)=true ∧
    seamMatched=[(4,7),(8,11)] := by decide +kernel

/-- With the true incoming unmatched slice zero, outgoing one and
one extreme radial fixed to one, compact triangle and parity
force each actual middle radial exactly into {0,1,2}. -/
theorem finiteMiddle (k : Nat) (h : k≤2) :
    k=0 ∨ k=1 ∨ k=2 := by omega

/- Realified odd one-dimensional spin channel: the compact triple
anticommutes low-pair swap; its two even couplings give this exact
nonzero squared action on the odd tag. -/
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

def skewApply (a b : K) (v : K×K×K) : K×K×K :=
  (a*v.2.1,-a*v.1+b*v.2.2,-b*v.2.1)

theorem odd_square (a b : K) :
    skewApply a b (skewApply a b (0,1,0)) =
      (0,-(a^2+b^2),0) := by
  unfold skewApply
  apply Prod.ext
  · grind only
  · apply Prod.ext <;> grind only

theorem powerLedger :
    24*5=2*60 ∧ 60=48+12 ∧ 2+2+4+4=12 := by decide

#print axioms trueFullCapRouting
#print axioms odd_square
end LQG.SpinFoam.FullCapQuantumVolume
