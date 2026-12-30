import Lean

/-! Exact constants and path-sign arithmetic for the original ALM
positive square-root scalar-field clock at a regular quantum star. -/
namespace LQG.Geometry.ALMScalarClockPositiveSpectral
open Lean.Grind

/-- Numerator of binom(1/2,n) over positive 2^n n!. -/
def num : Nat → Int
  | 0 => 1
  | n+1 => (1-2*(n:Int))*num n
def oddProd : Nat → Int
  | 0 => 1
  | n+1 => (2*(n:Int)+1)*oddProd n

theorem positiveOdd (n : Nat) : 0<oddProd n := by
  induction n with
  | zero => decide +kernel
  | succ n h =>
    change 0<(2*(n:Int)+1)*oddProd n
    exact Int.mul_pos (by omega) h

theorem fixedParitySign (n : Nat) : num (n+1)=(-1:Int)^n*oddProd n := by
  induction n with
  | zero => decide +kernel
  | succ n h =>
    change (1-2*((n+1:Nat):Int))*num (n+1) =
      (-1:Int)^(n+1)*((2*(n:Int)+1)*oddProd n)
    rw [h,Semiring.pow_succ]
    have hc : ((n+1:Nat):Int)=(n:Int)+1 := by omega
    rw [hc]
    grind

theorem initialCoefficients :
    [num 1,num 2,num 3,num 4,num 5,num 6]=[1,-1,3,-15,105,-945] := by
  decide +kernel

/-- s multiplies the real dust square-root-volume sandwich; a^2=2s
is the separately normalized scalar-clock coefficient of I.14. -/
theorem localClockPrefactor (a s nu h : Rat) (ha : a^2=2*s) :
    a^2*h*nu=2*nu*s*h := by grind

/-- Away from a zero energy, the clock-velocity linearization error
is a *square* of the true spectral root displacement. -/
theorem spectralClockTangent (p q : Rat) :
    2*q*(p-q)-(p^2-q^2)=-(p-q)^2 := by grind

theorem elementaryRootJacobian (y a e : Rat) (h : y^2=a^2*e) :
    (2*y)^2 = 4*a^2*e := by grind

/-- Distinct root growth rates before and after taking the original
node square root. -/
theorem originalPowers (q u : Rat) :
    q^3*q*u=q^4*u ∧ (q^2)^2=q^4 := by
  constructor <;> grind

end LQG.Geometry.ALMScalarClockPositiveSpectral
