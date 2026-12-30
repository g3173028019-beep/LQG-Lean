import Lean
namespace LQG.SpinFoam.NondegeneratePrismRefinement
open Lean.Grind

/-- Local counts are ordered by the six staircase shuffles XXYY, XYXY, XYYX,
YXXY, YXYX, YYXX. A side is labeled by the omitted base vertex. -/
def neighbors : Nat → List Nat
 | 0 => [1] | 1 => [0,2,3] | 2 => [1,4] | 3 => [1,4] | 4 => [2,3,5] | _ => [4]
def sides : Nat → List Nat
 | 0 => [0,1] | 1 => [0] | 2 => [0,2] | 3 => [1] | 4 => [2] | _ => [1,2]
def peel (side : Nat) (remaining : List Nat) :=
 remaining.filter fun k => decide (3 ≤
    ((neighbors k).filter (fun i => remaining.contains i)).length+
    ((sides k).filter (fun i => i != side)).length)
def finish (side : Nat) :=
 let U:=List.range 6
 peel side (peel side (peel side (peel side (peel side U))))
theorem oneSideSuffices : ([0,1,2] : List Nat).map finish = [[],[],[]] := by decide
theorem stripCounts (k : Int) : (3*k+3)-(5*k+1)+(2*k-1)=1 := by omega
theorem support (p a b c B : Int) (h : p≤a+b+c) (ha : a≤B) (hb : b≤B) (hc : c≤B) : p≤3*B := by omega

variable {R : Type} [CommRing R]
theorem firstSplitMargin (k r : R) : 101*(5*k-3*(k-r))^2-39*(k^2+(k-r)^2)
 =326*k^2+1290*k*r+870*r^2 := by grind only
theorem secondSplitMargin (k r : R) : 101*(5*k-2*(k-r))^2-39*(k^2+(k-r)^2)
 =831*k^2+1290*k*r+365*r^2 := by grind only
theorem hingeGram : 30*((2851:Int)*3379-23^2)=19*3900^2 := by decide
theorem rapidityMargins :
 (190*((12120:Int)^2-6520*16620)=3*49400^2) ∧
 (11873:Nat)^2>6520*16620 ∧ 59^2*(6520:Nat)*16620>50^2*12120^2 ∧
 (26:Nat)^2*190>200^2*3 := by decide
theorem parityResidual (a b c : Bool) :
 (let f := fun t : Bool => if t then (1:Int) else -1
  f a+f b+f c = -3 ∨ f a+f b+f c = -1 ∨ f a+f b+f c = 1 ∨ f a+f b+f c = 3) := by
 cases a <;> cases b <;> cases c <;> decide

#print axioms oneSideSuffices
#print axioms firstSplitMargin
#print axioms rapidityMargins
end LQG.SpinFoam.NondegeneratePrismRefinement
