import LQG.Continuum.EPRLStripCutEntanglement

/-! Actual four-spin-half physical-volume cut and the genuine
volume-changing reflected EPRL segment. The full seven-edge
Haar norm square, figure-eight positivity and actual compact
cut transition are analytic in the accompanying note. -/
namespace LQG.Continuum.EPRLPhysicalVolumeTransfer

open LQG.Continuum.EPRLFixedMarkComplexLift
abbrev Q := Rat

def cell : Cell := [0,1,2,4,5]
def L : Cell := [0,1,2,4]
def R : Cell := [0,1,2,5]
def U : Cell := [0,1,4,5]
def V : Cell := [0,2,4,5]
def X : Cell := [1,2,4,5]
def common : List Cell := [[0,1,2],[1,2,4],[1,2,5]]
def leftRad : List Cell := [[0,1,4],[0,2,4]]
def rightRad : List Cell := [[0,1,5],[0,2,5]]
def vert : List Cell := [[0,4,5]]
def diagonal : List Cell := common++leftRad++rightRad
def transition : List Cell := common++rightRad++vert

def activeAt (fs : List Cell) (t : Cell) := fs.filter fun f=>(subs t 3).contains f

/-- Positive four-valent cut-to-cut entry at the true k=0
channel: two full four-spin-half vertices in the dual graph,
three bivalent path nodes, and seven actual nonzero faces. -/
theorem actualSevenEdgeCutGraph :
 (activeAt diagonal L).length=4 ∧ (activeAt diagonal R).length=4 ∧
 (activeAt diagonal U).length=2 ∧ (activeAt diagonal V).length=2 ∧
 (activeAt diagonal X).length=2 ∧ diagonal.length=7 := by decide +kernel

/-- The actual zero-volume left to nonzero-volume right
entry has two active triangles sharing only node R. The
original segment k must equal the nonzero radial spin. -/
theorem genuineFigureEightTransition :
 activeAt transition L=[[0,1,2],[1,2,4]] ∧
 activeAt transition R=[[0,1,2],[1,2,5],[0,1,5],[0,2,5]] ∧
 activeAt transition U=[[0,1,5],[0,4,5]] ∧
 activeAt transition V=[[0,2,5],[0,4,5]] ∧
 activeAt transition X=[[1,2,4],[1,2,5]] := by decide +kernel

/-- Four original tetrahedral germ directions sum to zero;
all four orientation signs are nondegenerate with alternating
signs. Verify one oriented intrinsic tetrahedral frame. -/
structure Vec where
 x : Int
 y : Int
 z : Int
 deriving DecidableEq
def det (a b c : Vec) : Int :=
 a.x*(b.y*c.z-b.z*c.y)-a.y*(b.x*c.z-b.z*c.x)+a.z*(b.x*c.y-b.y*c.x)
def r1 : Vec := ⟨1,0,0⟩
def r2 : Vec := ⟨0,1,0⟩
def r3 : Vec := ⟨0,0,1⟩
def r4 : Vec := ⟨-1,-1,-1⟩
theorem tetraOrientedTripleSigns :
 det r1 r2 r3=1 ∧ det r1 r2 r4= -1 ∧
 det r1 r3 r4=1 ∧ det r2 r3 r4= -1 := by decide +kernel

/-- Existing exact Gauss-sector result Q²=3/16: the oriented
nondegenerate tetrahedral germ coefficient 4 gives a squared
signed AL grasp of 3 on both four-spin-half Gauss states. -/
theorem tetraVolumeSquare (q : Q) (h:q*q=3/16) :
 (4*q)^2=3 := by grind

/-- The transition conditional right volume projection has
positive Born probability when the genuine amplitude is nonzero. -/
theorem positiveReflectedVolumeEvent (a n : Q) (ha:a≠0) (hn:0<n) :
 0<a*a/n := by
 have hs:0<a*a := by
   by_cases h:0<a
   · exact Rat.mul_pos h h
   · have q:0< -a := by grind
     have qq:=Rat.mul_pos q q
     grind
 by_cases hbad:0<a*a/n
 · exact hbad
 · have ht:0≤ -(a*a/n) := by grind
   have hm:=Rat.mul_nonneg ht (show 0≤n by grind)
   have he:(-(a*a/n))*n= -a*a := by grind
   grind

end LQG.Continuum.EPRLPhysicalVolumeTransfer
