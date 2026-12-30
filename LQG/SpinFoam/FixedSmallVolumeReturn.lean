import Lean
import Std

/- Exact compact m-sums for the actual spin-a high-pair rank
0/1/2 tensors in the fixed-small-leg booster asymptotic. -/
namespace LQG.SpinFoam.FixedSmallVolumeReturn
open Lean.Grind Std

def sum2 : Nat → Int
  | 0 => 0
  | n+1 => sum2 n + (Int.ofNat (n+1))^2
def sum4 : Nat → Int
  | 0 => 0
  | n+1 => sum4 n + (Int.ofNat (n+1))^4

theorem sum2_exact (a : Nat) :
    6*sum2 a = (a:Int)*((a:Int)+1)*(2*(a:Int)+1) := by
  induction a with
  | zero => decide
  | succ a ih =>
      simp only [sum2]
      grind
theorem sum4_exact (a : Nat) :
    30*sum4 a = (a:Int)*((a:Int)+1)*(2*(a:Int)+1)*
      (3*(a:Int)*((a:Int)+1)-1) := by
  induction a with
  | zero => decide
  | succ a ih =>
      simp only [sum4]
      grind

/-- Exact trace norm square of 3J_z²-a(a+1) Id. Trace m² and m⁴
over m=-a,...,a, with the actual integer high spin a. -/
theorem quadrupole_trace (a : Nat) (A d : Int)
    (hA : A=(a:Int)*((a:Int)+1)) (hd : d=2*(a:Int)+1) :
    5*(18*sum4 a-12*A*sum2 a+d*A*A)=d*A*(4*A-3) := by
  have h2 := sum2_exact a
  have h4 := sum4_exact a
  have h2' := congrArg (fun x : Int => 2*A*x) h2
  have h4' := congrArg (fun x : Int => 3*x) h4
  grind

theorem squaredVolumeFloor (a : Nat) :
    2*a*a ≤ 2*a*(a+1) := by
  grind

#print axioms quadrupole_trace
#print axioms squaredVolumeFloor
end LQG.SpinFoam.FixedSmallVolumeReturn
