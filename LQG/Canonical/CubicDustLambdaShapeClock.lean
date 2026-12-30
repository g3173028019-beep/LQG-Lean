import Std

namespace LQG.Canonical.CubicDustLambdaShapeClock

structure Vec where
  x : Rat
  y : Rat
  z : Rat
  deriving DecidableEq

def add (a b : Vec) : Vec := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def minus (a b : Vec) : Vec := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
def sm (c : Rat) (a : Vec) : Vec := ⟨c*a.x,c*a.y,c*a.z⟩
def dot (a b : Vec) : Rat := a.x*b.x+a.y*b.y+a.z*b.z
def cross (a b : Vec) : Vec :=
  ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩
def nilV : Vec := ⟨0,0,0⟩

/-- Closure of all six endpoint momenta is preserved by the actual
signed volume flow: it is not imposed again during the variation. -/
theorem gaussFlow (x y z : Vec) :
    add (add (cross (cross y z) x) (cross (cross z x) y))
       (cross (cross x y) z)=nilV := by
  simp only [add,cross,nilV,Vec.mk.injEq]
  grind

theorem casimirFlow (g p : Vec) : dot p (cross g p)=0 := by
  simp only [dot,cross]
  grind

/-- Actual difference and total flux velocities when both ends are
expressed in outgoing leg orientation. -/
theorem legPairFlow (g a b : Vec) :
    minus (cross g a) (sm (-1) (cross g b))=cross g (add a b) ∧
    add (cross g a) (sm (-1) (cross g b))=cross g (minus a b) := by
  simp only [add,minus,sm,cross,Vec.mk.injEq]
  grind

/-- In a straight-link launch L=0 the signed difference starts
at rest, but its second-order shape change need not vanish. -/
theorem symmetricAcceleration (p g : Vec) :
    2*dot p (cross g (cross g p)) =
      2*((dot g p)^2-dot p p*dot g g) := by
  simp only [dot,cross]
  grind

def u : Vec := ⟨1,0,0⟩
def v : Vec := ⟨0,1,0⟩
def w : Vec := ⟨1,0,1⟩
def px := sm 2 u
def py := sm 2 v
def pz := sm 2 w
def gx := cross py pz
def gy := cross pz px

theorem actualShearedCube :
    dot px gx=8 ∧ dot u v=0 ∧
    dot (cross gx u) v + dot u (cross gy v) = -4 ∧
    2*dot px (cross gx (cross gx px)) = -128 ∧
    2*dot py (cross gy (cross gy py)) = 0 := by decide +kernel

end LQG.Canonical.CubicDustLambdaShapeClock
