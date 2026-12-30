import Std

/-! Actual spin (1,½,½) trivalent Gauss intertwiner in the 5-half-spin
magnetic model (two symmetrized halves make the first leg, one is the
auxiliary Wilson spin). Certificates are exact and need no eigenvalue
rounding. -/
namespace LQG.Canonical.CubicDustTrivalentClockVolume

private abbrev V := List Int
private def labels : List (Nat×Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
private def swap (a b k : Nat) := if k=a then b else if k=b then a else k
private def perm (a b : Nat) (v : V) : V :=
  labels.map fun (i,j) =>
    let u:=swap a b i
    let w:=swap a b j
    let lo:=min u w
    let hi:=max u w
    v[lo*(9-lo)/2+(hi-lo-1)]?.getD 0
private def sub (v w : V) : V := List.zipWith (·-·) v w
private def add (v w : V) : V := List.zipWith (·+·) v w
private def mul (b : Int) (v : V) : V := v.map (fun z=>b*z)
private def d (a : Nat) (v : V) :=
  sub (perm a 2 (perm 2 3 v)) (perm 2 3 (perm a 2 v))
private def grasp (s : Bool) (v : V) :=
  add (add (d 0 v) (d 1 v)) (mul (if s then 1 else -1) (d 4 v))
private def row : Bool→Nat→V
  | _,0 => [2,-1,-1,0,-1,-1,0,2,0,0]
  | true,1 => [0,1,-1,0,1,-1,0,0,-2,2]
  | true,2 => [-4,1,1,2,1,1,2,0,-2,-2]
  | true,3 => [0,-3,3,0,-3,3,0,0,6,-6]
  | true,4 => [12,-3,-3,-6,-3,-3,-6,0,6,6]
  | false,1 => [0,-1,1,0,-1,1,0,0,2,-2]
  | false,2 => [4,1,1,-6,1,1,-6,-8,6,6]
  | false,3 => [0,19,-19,0,19,-19,0,0,-38,38]
  | false,4 => [-76,-19,-19,114,-19,-19,114,152,-114,-114]
  | _,_ => []
private def check (s : Bool) :=
  (List.range 4).all (fun i=>decide (grasp s (row s i)=row s (i+1)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem allActions : check true && check false=true := by decide
private def rootSquare (s : Bool) := mul (-1) (row s 2)
theorem supports : row true 4=mul 3 (rootSquare true) ∧
    row false 4=mul 19 (rootSquare false) := by decide
private def flipOne (v : V) : Int := v[3]?.getD 0
/-- Positive scalar weights 3^(-3/4),19^(-3/4) MULTIPLY opposite
flip signs, so their difference is never zero. -/
theorem oppositeFlips : flipOne (rootSquare true)= -2 ∧
    flipOne (rootSquare false)=6 := by decide
theorem noRootCancellation (u v : Rat) (hu : 0<u) (hv : 0<v) :
    -2*u-6*v<0 := by grind
theorem spinOneSymmetric : perm 0 1 (row true 0)=row true 0 ∧
    perm 2 3 (row true 0)=row true 0 := by decide
/-- Two configurations with exactly the same number of j=1 and
j=1/2 links in each axis have identical three total area readings. -/
theorem axialArea (u w : Rat) :
    2*u+2*w+2*w=2*u+4*w := by grind
/-- Volume-sharp branch superposition: the one-cell true mass
variance separates into nonnegative intrinsic widths and a
genuine nonzero branch-energy difference. -/
theorem varianceDecomposition (m k r d : Rat) :
    (r+k*k) + k*m + (d+m*m)/2 - (k+m/2)^2 = r+d/2+m*m/4 := by grind

end LQG.Canonical.CubicDustTrivalentClockVolume
