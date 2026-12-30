import Std.Tactic

/-! A gauge-singlet matter instrument for exponentiated gravitational
surface flux, its true arbitrary pulse word, and its SU(2)-character
bands on a previously vacuum tangent loop. -/
namespace LQG.Kinematics.KS.TetheredSingletReturn
open Lean.Grind

def swapAlong {X : Type} (u ui : X → X) (x : X × X) : X × X :=
  (u x.2,ui x.1)
def it {X : Type} (f : X → X) (x : X) : Nat → X
  | 0 => x
  | n+1 => f (it f x n)
def rounds {X : Type} (p pi q qi : X → X) (x : X × X) : Nat → X × X
  | 0 => x
  | n+1 => swapAlong p pi (swapAlong q qi (rounds p pi q qi x n))

/-- Tensor-factor transport of each spinor round a different framed
copy of the same underlying loop. Applies to every decomposable state. -/
theorem all_rounds {X : Type} (p pi q qi : X → X) (x : X × X) (n : Nat) :
    rounds p pi q qi x n =
      (it (fun y => p (qi y)) x.1 n,it (fun y => pi (q y)) x.2 n) := by
  induction n with
  | zero => cases x; rfl
  | succ n ih => simp only [rounds,swapAlong,ih,it]

variable {R : Type} [CommRing R]

/-- Integer-spin character at eigenvalues x,y=x⁻¹. -/
def chi (x y : R) : Nat → R
  | 0 => 1
  | n+1 => chi x y n+(x^(n+1))^2+(y^(n+1))^2

theorem power_pair (x y : R) (h : x*y=1) (n : Nat) : x^n*y^n=1 := by
  induction n with
  | zero => simp [Semiring.pow_zero]; grind
  | succ n ih =>
    rw [Semiring.pow_succ,Semiring.pow_succ]
    calc
      _=(x^n*y^n)*(x*y) := by grind
      _=1 := by rw [ih,h]; grind

/-- Four times the two-local-singlet return amplitude after n+1 rounds,
with an exact top-band coefficient independent of pulse number. -/
theorem return_character (x y : R) (h : x*y=1) (n : Nat) :
    (x^(n+1)+y^(n+1))^2+chi x y n = 2+chi x y (n+1) := by
  have hp := power_pair x y h (n+1)
  calc
    _=(x^(n+1))^2+(y^(n+1))^2+2*(x^(n+1)*y^(n+1))+chi x y n := by grind
    _=_ := by rw [hp]; simp only [chi]; grind

theorem single_return_probability :
    ((1:Rat)/4)^2+((1:Rat)/4)^2=1/8 := by decide +kernel
theorem higher_return_probability :
    ((2:Rat)/4)^2+((1:Rat)/4)^2+((-1:Rat)/4)^2=3/8 := by decide +kernel

/-- Conditional electric energy in the postselected n-th band mixture
(c=1): one sixth in each of spins n−1 and n. -/
theorem weighted_two_casimirs (n : Int) :
    (n-1)*n+n*(n+1)=2*n^2 := by grind only

end LQG.Kinematics.KS.TetheredSingletReturn
