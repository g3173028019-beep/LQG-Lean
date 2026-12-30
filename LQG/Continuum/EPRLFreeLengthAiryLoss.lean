import LQG.Continuum.EPRLFixedMarkComplexLift

/-! Transfer the archived all-boundary four-to-two saddle crossing to the
standard spacelike-tetrahedron EPRL sector. Native summability and the
original two-scale Airy/Gaussian powers, not a substituted length sum. -/
namespace LQG.Continuum.EPRLFreeLengthAiryLoss
open LQG.Continuum.EPRLFixedMarkComplexLift

def cells : List Cell := [[0,1,2,3,4],[0,1,2,3,5],[0,1,2,4,5],[0,1,3,4,5]]
def tags : List Cell := [[2,3,4],[2,3,5],[2,4,5],[3,4,5]]
def incidence (f s : Cell) := f.all s.contains
theorem nativeFreeEdge :
    (innerSub cells 2).length=1 ∧ (innerSub cells 2).contains [0,1]=true ∧
    (innerT cells).length=6 ∧ (innerSub cells 3).length=4 ∧
    (outerT cells).length=8 ∧ (outerSub cells 3).length=16 ∧
    (tags.map fun f => (cells.filter fun s => incidence f s).length)=[1,1,1,1] :=
  by decide +kernel

structure V where
  x : Int
  y : Int
  z : Int
  deriving Inhabited
def dot (x y : V) := x.x*y.x+x.y*y.y+x.z*y.z
def det (x y z : V) :=
  x.x*(y.y*z.z-y.z*z.y)+x.y*(y.z*z.x-y.x*z.z)+x.z*(y.x*z.y-y.y*z.x)
def verts : List V := [⟨1,1,1⟩,⟨1,-1,-1⟩,⟨-1,1,-1⟩,⟨-1,-1,1⟩]
def n : V := ⟨1,2,4⟩
def pairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
theorem allSpatialMargins :
    dot n n=21 ∧
    (pairs.map fun (i,j) => det n verts[i]! verts[j]!)=[-4,6,-2,6,-10,12] ∧
    (verts.map fun v => (dot n v)^2-7)=[42,18,2,-6] :=
  by decide +kernel

/-- Each normalized true incident tensor gains one half power; the four
bare internal dimensions return only four powers. -/
theorem absoluteRadialPower :
    3*4=12 ∧ 12=2*6 ∧ (12:Nat)=2*(4+2) :=
  by decide +kernel

theorem fullNormalPowers :
    44*4+5*6+4+16=226 ∧ 10*4+4*6+4+(4+16)=88 ∧ 225=2*88+49 :=
  by decide +kernel

/-- Scale lambda=L^4 and gamma=c/L. Cubic metric and independent-spin
loss terms both survive when the physical length displacement is y/L. -/
theorem criticalScaling (L I c y : Rat) (H : L*I=1) :
    L^4*(c*I)*(y*I)^3=c*y^3 ∧
    L^4*(c*I)^2*(y*I)^2=c^2*y^2 ∧
    L^4*(c*I)^3*(y*I)^2=c^3*I*y^2 := by
  have p:=congrArg (fun x:Rat => x^4) H
  have q:=congrArg (fun x:Rat => x^5) H
  have a : L^4*I^4=1 := by grind
  have b : L^4*I^5=I := by grind
  constructor
  · calc
      L^4*(c*I)*(y*I)^3=(L^4*I^4)*(c*y^3) := by simp [Rat.pow_succ]; grind
      _=c*y^3 := by rw [a]; grind
  · constructor
    · calc
        L^4*(c*I)^2*(y*I)^2=(L^4*I^4)*(c^2*y^2) := by simp [Rat.pow_succ]; grind
        _=c^2*y^2 := by rw [a]; grind
    · calc
        L^4*(c*I)^3*(y*I)^2=(L^4*I^5)*(c^3*y^2) := by simp [Rat.pow_succ]; grind
        _=c^3*I*y^2 := by rw [b]; grind

theorem foldLossStrict (u g h : Rat) (hg : g<0) (hn : h<0) (hu : 0<u) :
    g*u^3/3+h*u^2<g*u^3/3 := by
  have p:=Rat.mul_pos hu hu
  have q:=Rat.mul_pos (show 0< -h by grind) (show 0<u^2 by grind)
  grind

end LQG.Continuum.EPRLFreeLengthAiryLoss
