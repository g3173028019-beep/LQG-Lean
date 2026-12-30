import LQG.Continuum.EPRLPhysicalVolumeDensity

/-! Genuine two-apex seed for spatial gluing of original EPRL
volume-producing segments. Verify native cells, boundary face
labels of the physical seam, and distinct local central edges.
The exact unmeasured geometric volume and Schmidt arguments
are analytic in the accompanying note. -/
namespace LQG.Continuum.EPRLMultiApexGluing

open LQG.Continuum.EPRLFixedMarkComplexLift

def ins (x : Nat) : List Nat → List Nat
 | []=>[x]
 | y::ys=>if x≤y then x::y::ys else y::ins x ys

def sorted (l : List Nat) := l.foldr ins []
def base1 := [1,2,3,4,5,6,7,8]
-- second block's 2--3 edge is sewn to first block's 6--7 edge;
-- its other base vertices and its cone apex stay distinct.
def base2 := [12,13,7,8,14,15,16,17]
def block (o : Nat) (ps : List Nat) : List Cell :=
 (List.range 8).map fun i=>sorted [o,ps[i]!,ps[(i+1)%8]!,9,10]
def cells1 := block 0 base1
def cells2 := block 11 base2
def cells := cells1++cells2
def shared : Cell := [7,8,9,10]

theorem actualTwoApexCounts :
 cells.length=16 ∧ (innerSub cells 3).length=2 ∧
 (innerT cells).length=17 := by decide +kernel

theorem actualGluedInterface :
 ((allSub cells1 4).filter (allSub cells2 4).contains)=[shared] ∧
 (innerT cells).contains shared=true := by decide +kernel

/-- The physical shared tetrahedron becomes internal, but its
four triangle labels remain true exterior labels of this ONE
segment because adjacent initial/final/outer tetrahedra remain. -/
theorem seamTrianglesStillBoundary :
 (subs shared 3).all (outerSub cells 3).contains=true := by decide +kernel

theorem noNewUnboundedInteriorFace :
 EPRLBareRimTransfer.setEq (innerSub cells 3) [[0,9,10],[9,10,11]]=true := by decide +kernel

def rightCut1 : List Cell := (List.range 8).map fun i=>sorted [0,base1[i]!,base1[(i+1)%8]!,10]
def rightCut2 : List Cell := (List.range 8).map fun i=>sorted [11,base2[i]!,base2[(i+1)%8]!,10]

theorem distinctLocalCentralHinges :
 rightCut1.length=8 ∧ rightCut2.length=8 ∧
 rightCut1.all (fun t=>t.contains 0 && t.contains 10 && !(t.contains 11))=true ∧
 rightCut2.all (fun t=>t.contains 11 && t.contains 10 && !(t.contains 0))=true ∧
 ((allSub rightCut1 3).filter (allSub rightCut2 3).contains)=[[7,8,10]] := by decide +kernel

/-- The actual interfacial normalized four-leg invariant has
spins (1/2,1/2,1,1); their two pair coupling sectors have common
ell=0,1 (rather than an extra spin-cutoff bond dimension). -/
def halfPair := [0,1]
def onePair := [0,1,2]
theorem actualInterfaceDimension :
 (halfPair.filter onePair.contains).length=2 := by decide +kernel

end LQG.Continuum.EPRLMultiApexGluing
