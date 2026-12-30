import Std.Tactic

/-! Arbitrary-count charge covariance bound and the exact angular
derivative multiplicities behind the critical Schwarzschild puncture limit. -/
namespace LQG.Kinematics.KS.HorizonChargeScreening
open Lean.Grind

/-- From P'_(n+2)-P'_n=(2n+3)P_(n+1). Since |P_j|≤1,
this weight is a uniform bound for |P'_n| on the real interval. -/
def angularWeight : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => (2*n+3) + angularWeight n

theorem angular_weight_exact (n : Nat) :
    2*angularWeight n=n*(n+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | k+2 =>
      have h := ih k (by omega)
      change 2*((2*k+3)+angularWeight k)=(k+2)*(k+2+1)
      calc
        _ = (4*k+6)+2*angularWeight k := by omega
        _ = (k+2)*(k+2+1) := by rw [h]; grind

/-- Arguments are nonnegative squared charge labels in units e². -/
def sumWeight : List Nat → Nat
  | [] => 0
  | w::xs => w+sumWeight xs
def selfWeight : List Nat → Nat
  | [] => 0
  | w::xs => w*w+selfWeight xs
def covPairs : List Nat → Nat
  | [] => 0
  | w::xs => w*sumWeight xs+covPairs xs

theorem covariance_identity (xs : List Nat) :
    sumWeight xs*sumWeight xs=selfWeight xs+2*covPairs xs := by
  induction xs with
  | nil => decide
  | cons w ws ih =>
    simp only [sumWeight, selfWeight, covPairs]
    grind

theorem arbitrary_puncture_bound (xs : List Nat) :
    4*covPairs xs ≤ 2*(sumWeight xs*sumWeight xs) := by
  rw [covariance_identity]
  omega

theorem inverse_laplacian_sum_num (n : Nat) :
    (n+1)*(n+1) = n*n + (2*n+1) := by grind

end LQG.Kinematics.KS.HorizonChargeScreening
