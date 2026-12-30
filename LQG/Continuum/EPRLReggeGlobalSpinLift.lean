import Init
namespace LQG.Continuum.EPRLReggeGlobalSpinLift
/-- Half-integer labels are encoded by their doubled natural numbers. -/
def nearestDiv (a b : Nat) : Nat := (2*a+b)/(2*b)
def x2 (n u : Nat) := nearestDiv (2*n^3*u) 24
def y2 (n u : Nat) (cross : Bool) :=
  if cross then 2*n^3-x2 n u else x2 n u
/-- T,T,X,Y at the two tetrahedra without the degenerating AC edge. -/
def cycle (n u : Nat) (cross : Bool) : Bool :=
  let t := n^3
  let x := x2 n u
  let y := y2 n u cross
  let chargeZero := if cross then x+y==2*t else x==y
  chargeZero && ((2*t+x+y)%2==0) && (2*max t (max x y)<2*t+x+y)
def allFour (n : Nat) : Bool :=
  cycle n 7 true && cycle n 4 false && cycle n 17 true && cycle n 6 false
theorem even_rare : allFour 64 = true := by decide
theorem odd_half_labels : allFour 63 = true := by decide
theorem half_integer_T : (63^3 : Nat) % 2 = 1 := by decide
theorem first_global_balanced : (x2 64 7, y2 64 7 true) = (152917,371371) := by decide
end LQG.Continuum.EPRLReggeGlobalSpinLift
