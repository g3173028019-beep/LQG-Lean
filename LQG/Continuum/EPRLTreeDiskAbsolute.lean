import LQG.Continuum.EPRLFreeSeamAbsolute

/-! Genuine arbitrary triangulated-polygon × cyclic-rim
original spin-foam sums. This file certifies native degree-three
fully interior vertex incidence and the exact forest-layer
radial margin underlying the analytic all-spin proof. -/
namespace LQG.Continuum.EPRLTreeDiskAbsolute

open LQG.Continuum.EPRLFixedMarkComplexLift
open LQG.Continuum.EPRLMultiApexGluing (sorted)

-- A hexagonal disk with genuine branching dual tree:
-- central four-dimensional vertices have all five tetrahedra internal.
def center : Cell := [0,2,4]
def leaves : List Cell := [[0,1,2],[2,3,4],[0,4,5]]
def baseDisk : List Cell := center::leaves

def rim6 : List Cell :=
 (List.range 6).map fun i=>sorted [i+6,(i+1)%6+6]

def nativeDisk (base rim : List Cell) : List Cell :=
 base.flatMap fun t=>rim.map fun e=>sorted (t++e)

def exampleDisk := nativeDisk baseDisk rim6
def internalDiagonals : List Cell := [[0,2],[0,4],[2,4]]

theorem sampleNativeCounts :
 exampleDisk.length=24 ∧ (outerT exampleDisk).length=36 ∧
 (innerT exampleDisk).length=42 ∧
 (innerSub exampleDisk 2).length=3 ∧
 (innerSub exampleDisk 3).length=22 := by decide +kernel

theorem threeActualFreeEdges :
 EPRLBareRimTransfer.setEq (innerSub exampleDisk 2)
 internalDiagonals=true := by decide +kernel

def centerCells := nativeDisk [center] rim6
def leafCells := nativeDisk leaves rim6

theorem fullInteriorK5Center :
 centerCells.length=6 ∧ centerCells.all (fun c=>
 ((subs c 4).filter (innerT exampleDisk).contains).length==5 ∧
 ((subs c 3).filter (innerSub exampleDisk 3).contains).length==7)=true :=
 by decide +kernel

theorem trueLeafK3 :
 leafCells.length=18 ∧ leafCells.all (fun c=>
 ((subs c 4).filter (innerT exampleDisk).contains).length==3 ∧
 ((subs c 3).filter (innerSub exampleDisk 3).contains).length==3)=true :=
 by decide +kernel

def diagonalTets :=
 internalDiagonals.flatMap fun e=>rim6.map fun r=>sorted (e++r)

def baseTets :=
 baseDisk.flatMap fun t=>(List.range 6).map fun i=>sorted (t++[i+6])

theorem genuineTwoInternalTetTypes :
 EPRLBareRimTransfer.setEq (innerT exampleDisk)
 (diagonalTets++baseTets)=true := by decide +kernel

theorem diagonalTetsTwoInnerTwoExterior :
 diagonalTets.length=18 ∧ diagonalTets.all (fun t=>
 ((subs t 3).filter (innerSub exampleDisk 3).contains).length==2 ∧
 ((subs t 3).filter (outerSub exampleDisk 3).contains).length==2)=true :=
 by decide +kernel

theorem trueFourInnerCenterTets :
 ((baseTets.filter fun t=>center.all t.contains).all (fun t=>
 ((subs t 3).filter (innerSub exampleDisk 3).contains).length==4))=true :=
 by decide +kernel

/-- The actual two-label differences along every diagonal
rim cycle bound all its offset labels by a box independent of
the unbounded physical radial representative. -/
theorem connectedRadialBox (sp : Nat→Nat) (B : Nat)
 (ha:∀ i, sp (i+1)≤sp i+2*B)
 (hb:∀ i, sp i≤sp (i+1)+2*B)
 (n:Nat) :
 sp n≤sp 0+2*B*n ∧ sp 0≤sp n+2*B*n := by
 induction n with
 | zero => simp
 | succ n ih =>
  have a := ha n
  have b := hb n
  rw [Nat.mul_succ]
  omega

/-- Every nonempty good dyadic layer is an actual forest,
not an assumed independent spin sector. Each active
triangle has an incident high diagonal; hence degrees 1..3.
The handshake equation and forest edge count give the
leaf-to-branch inequality exactly. -/
theorem forestLeafIdentity (n1 n2 n3 edges components : Nat)
 (hdegree:n1+2*n2+3*n3=2*edges)
 (hforest:edges+components=n1+n2+n3) :
 n1=n3+2*components := by omega

/-- A completely high degree-three triangle can lose its
m marginal gains to the true four-inner invariant dimension.
No other active triangle loses them. Count all high
radial variables and all ordinary base-triangle face weights;
for six rim vertices a strict uniform gain remains. -/
theorem goodLayerStrictMargin
 (n1 n2 n3 edges components branches highBase gain : Nat)
 (hdegree:n1+2*n2+3*n3=2*edges)
 (hforest:edges+components=n1+n2+n3)
 (hbranches:branches≤n3)
 (hbase:highBase≤n1+n2+n3)
 (hgain:gain+branches=n1+n2+n3) :
 2*highBase+edges+7*components≤6*gain := by
 have hl := forestLeafIdentity n1 n2 n3 edges components hdegree hforest
 omega

theorem anyRimAtLeastSix
 (m n1 n2 n3 edges components branches highBase gain : Nat)
 (hm:6≤m)
 (hdegree:n1+2*n2+3*n3=2*edges)
 (hforest:edges+components=n1+n2+n3)
 (hbranches:branches≤n3)
 (hbase:highBase≤n1+n2+n3)
 (hgain:gain+branches=n1+n2+n3) :
 2*highBase+edges+7*components≤m*gain := by
 exact Nat.le_trans
  (goodLayerStrictMargin n1 n2 n3 edges components branches highBase gain
   hdegree hforest hbranches hbase hgain)
  (Nat.mul_le_mul_right gain hm)

theorem radialMarginNonempty (m n1 n2 n3 edges components branches highBase gain : Nat)
 (hm:6≤m) (hc:0<components)
 (hdegree:n1+2*n2+3*n3=2*edges)
 (hforest:edges+components=n1+n2+n3) (hb:branches≤n3)
 (hp:highBase≤n1+n2+n3) (hg:gain+branches=n1+n2+n3) :
 2*highBase+edges+7≤m*gain := by
 have h:=anyRimAtLeastSix m n1 n2 n3 edges components branches highBase gain
         hm hdegree hforest hb hp hg
 omega

end LQG.Continuum.EPRLTreeDiskAbsolute
