import Std

namespace LQG.Canonical.CubicDustChiralFloquetDoublet

/-- At sixth roots the cosines and sin(theta)/sqrt(3) are rational. -/
def c (n : Nat) : Rat :=
  match n % 6 with
  | 0 => 1
  | 1 => 1/2
  | 2 => -1/2
  | 3 => -1
  | 4 => -1/2
  | _ => 1/2
def y (n : Nat) : Rat :=
  match n % 6 with
  | 1 | 2 => 1/2
  | 4 | 5 => -1/2
  | _ => 0

def avg (f : Nat → Rat) : Rat := (f 0+f 1+f 2+f 3+f 4+f 5)/6
/-- Three partials of the original nested clover pair after dividing
out sqrt(3); derivative is taken BEFORE specializing angles. -/
def nested0 (n : Nat) : Rat :=
  -3*y (n+2)*y (n+4)*y n*(c (n+2)+c (n+4)+2*c n)/4
def nested1 (n : Nat) : Rat :=
  c (n+2)*y (n+4)*(c (n+2)+c n)*(c (n+4)+c n)/4
    -3*y (n+2)^2*y (n+4)*(c (n+4)+c n)/4
def nested2 (n : Nat) : Rat :=
  y (n+2)*c (n+4)*(c (n+2)+c n)*(c (n+4)+c n)/4
    -3*y (n+2)*y (n+4)^2*(c (n+2)+c n)/4
def eu1 (n : Nat) : Rat := -c (n+2)*y (n+4)
def eu2 (n : Nat) : Rat := -y (n+2)*c (n+4)

set_option maxRecDepth 12000 in
theorem resolvedAverages :
    avg nested0=0 ∧ avg nested1=0 ∧ avg nested2=0 ∧
    avg eu1= -1/4 ∧ avg eu2=1/4 := by
  decide +kernel

/-- The unit antisymmetric spatial generator is cross((1,1,1),q)/sqrt3:
the square on the traceless shape plane is minus identity. -/
theorem crossSquare (x y z : Rat) (h : x+y+z=0) :
    (y-x)-(x-z) = -3*x ∧ (z-y)-(y-x) = -3*y ∧
    (x-z)-(z-y) = -3*z := by
  constructor
  · grind
  · constructor <;> grind

/-- Shared proper-frequency leading part cancels between the two
counterrotating modes, not between the two different marked chiralities. -/
theorem orderOneGap (w g d : Rat) :
    (w+d*g)-(w-d*g)=2*d*g := by grind

end LQG.Canonical.CubicDustChiralFloquetDoublet
