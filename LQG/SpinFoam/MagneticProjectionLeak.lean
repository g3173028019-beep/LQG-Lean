import Std
namespace LQG.SpinFoam.MagneticProjectionLeak
abbrev V := Int × Int × Int
def raise (v : V) : Int × Int := (v.1+v.2.1,v.2.1+v.2.2)
def lower (v : V) : Int × Int := (v.2.1+v.2.2,v.1+v.2.1)
def sing : V := (1,-1,1)
def zSquared (v : V) : V := (v.1,0,v.2.2)
def dot (v w : V) : Int := v.1*w.1+v.2.1*w.2.1+v.2.2*w.2.2
theorem exactSinglet : raise sing=(0,0) ∧ lower sing=(0,0) := by decide
theorem notInvariantAfterSquare : raise (zSquared sing) ≠ (0,0) := by decide
theorem wrongFourthMoment : dot sing sing * dot sing (zSquared (zSquared sing)) = 6 ∧ (dot sing (zSquared sing))^2 = 4 := by decide
theorem polarAlternatives (n k u v : Nat) (h : u+v=k) (hn : k≤n) (hu : 4*u≤3*k) (hv : 4*v≤3*k) :
  k≤2*(u+v) ∧ k≤2*((n-u)+v) ∧ k≤2*(u+(n-v)) ∧ k≤2*((n-u)+(n-v)) := by omega
theorem hypergeomTailRatio (n k u : Nat) (hn : k≤n) (hu : u≤k) (h : 2*k≤3*u) :
    2*((k-u)*(n-u)) ≤ (u+1)*(n-(k-u)+1) := by
  have A : 2*(k-u)≤u+1 := by omega
  have B : n-u≤n-(k-u)+1 := by omega
  calc
    _ = (2*(k-u))*(n-u) := (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul A B
#print axioms exactSinglet
#print axioms wrongFourthMoment
end LQG.SpinFoam.MagneticProjectionLeak
