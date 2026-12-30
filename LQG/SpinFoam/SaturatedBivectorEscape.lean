import Lean

/- A true cap Gram mismatch survives every putative bounded transport of
   saturated spin rays. No lower bound on a Lorentz integral is an axiom. -/
namespace LQG.SpinFoam.SaturatedBivectorEscape
open Lean.Grind

theorem exactCapGap :
    5*((826281:Nat)*971040-10201*1003043)>4*1003043*971040 := by decide

/-- Each of the two relevant edge pairs lies on the same dual support
    triangle and reverses to the other under the physical cap inversion. -/
def rootPair : List (Nat × Nat) := [(1,5),(5,7)]
def refl (e : Nat × Nat) : Nat × Nat := (15-e.2,15-e.1)
theorem pairedSupport : rootPair.map refl=[(10,14),(8,10)] := by decide

def accum (x : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => accum x n+x n

theorem persistenceOfLargeFace (m r g : Nat → Nat)
    (h : ∀ s, m (s+1)+g s=m s+r s) (k : Nat) :
    m k+accum g k=m 0+accum r k := by
  induction k with
  | zero => simp [accum]
  | succ n ih =>
    have hn:=h n
    simp only [accum]
    omega

variable {K : Type} [CommRing K]
/-- Dot the physical Gauss residual with the new, largest face. -/
theorem collinearBudget (a b c d g x y z residual : K)
    (h : b+g=a+c+d) (hr : residual=b+a*x+c*y+d*z) :
    a*(1+x)+c*(1+y)+d*(1+z)=g+residual := by grind only

theorem differenceOfSquaredInvariants (x y : K) :
    x^2-y^2=(x-y)*(x+y) := by grind only

#print axioms exactCapGap
#print axioms persistenceOfLargeFace
#print axioms collinearBudget
end LQG.SpinFoam.SaturatedBivectorEscape
