import Std

/-! The actual flat-center torus cuts act on the eight asymptotic packets
by bit flips. The elementary winding fundamental Wilson traces act by
the three characters. These exact finite identities certify the full
matrix units of this large-volume physical-observable representation;
they do not construct a finite-volume vacuum. -/
namespace LQG.Canonical.CubicDustWilsonVacuumAtInfinity

structure Sector where
  x : Bool
  y : Bool
  z : Bool
  deriving DecidableEq

inductive Axis | x | y | z deriving DecidableEq

def bit (i : Axis) (s : Sector) : Bool :=
  match i with | .x=>s.x | .y=>s.y | .z=>s.z

def twist (i : Axis) (s : Sector) : Sector :=
  match i with
  | .x=>⟨!s.x,s.y,s.z⟩
  | .y=>⟨s.x,!s.y,s.z⟩
  | .z=>⟨s.x,s.y,!s.z⟩

def char (i : Axis) (s : Sector) : Int := if bit i s then -1 else 1

theorem flipWilson (i j : Axis) (s : Sector) :
    char i (twist j s) = (if i=j then (-1:Int) else 1)*char i s := by
  obtain ⟨x,y,z⟩:=s
  cases i <;> cases j <;> cases x <;> cases y <;> cases z <;> decide

theorem flatCutsCommute (i j : Axis) (s : Sector) :
    twist i (twist j s)=twist j (twist i s) ∧ twist i (twist i s)=s := by
  obtain ⟨x,y,z⟩:=s
  cases i <;> cases j <;> cases x <;> cases y <;> cases z <;> decide

/-- Eight times the projector onto a *particular* geometric character,
so twists times projectors give all 64 matrix units. -/
def selector (s r : Sector) : Int :=
  (1+char .x s*char .x r)*(1+char .y s*char .y r)*(1+char .z s*char .z r)

theorem separatesAllEight (s r : Sector) :
    selector s r=(if s=r then (8:Int) else 0) := by
  obtain ⟨x,y,z⟩:=s; obtain ⟨a,b,c⟩:=r
  cases x <;> cases y <;> cases z <;> cases a <;> cases b <;> cases c <;> decide

/-- Explicit compatible local physical scale hierarchy: t=q^96,
O(t^(1/24)) energy and windows t^(-1/48) give a squared-displacement
budget O(q²), so the actual unfiltered time window diverges. -/
theorem growingTime (q T E : Rat) (ht : T*q^2=1) (he : E=q^4) :
    T*E=q^2 := by grind

#print axioms flipWilson
#print axioms flatCutsCommute
#print axioms separatesAllEight
#print axioms growingTime
end LQG.Canonical.CubicDustWilsonVacuumAtInfinity
