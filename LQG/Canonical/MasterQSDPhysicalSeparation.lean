import Std
namespace LQG.Canonical.MasterQSDPhysicalSeparation
open Lean.Grind Std
variable {R : Type} [Field R]
def w : List (R×R) → R | [] => 0 | p::xs => p.1+w xs
def m : List (R×R) → R | [] => 0 | p::xs => p.1*p.2+m xs
def s : List (R×R) → R | [] => 0 | p::xs => p.1*p.2^2+s xs
def spread (a : R) : List (R×R) → R | [] => 0 | p::xs => p.1*(p.2-a)^2+spread a xs
def pairs : List (R×R) → R | [] => 0 | p::xs => p.1*spread p.2 xs+pairs xs
theorem expand (a : R) (xs : List (R×R)) : spread a xs=s xs-2*a*m xs+a^2*w xs := by
 induction xs with
 | nil => dsimp [spread,s,m,w]; grind
 | cons p xs ih => simp only [spread,s,m,w]; rw [ih]; grind
theorem gram (xs : List (R×R)) : w xs*s xs-(m xs)^2=pairs xs := by
 induction xs with
 | nil => dsimp [w,s,m,pairs]; grind
 | cons p xs ih => simp only [w,s,m,pairs]; rw [←ih,expand]; grind
def n2 (a b : R) := a^2+b^2
theorem phase (a b u v c d : R) (h : c^2+d^2=1) :
 n2 (a+c*u-d*v) (b+d*u+c*v)=n2 a b+n2 u v+2*(c*(a*u+b*v)+d*(b*u-a*v)) := by
 have h' := congrArg (fun t : R => t*(u^2+v^2)) h
 unfold n2; grind
theorem milne (gamma k : R) : (6*k^2+gamma^2*6*k^2) + (-(1+gamma^2)*6*k^2) = 0 := by grind
def ricTT (a b c : R) := a+b+c-a^2-b^2-c^2
def ricSpace (z a b c : R) := z*(a+b+c)-z
theorem kasner (a b c : R) (h : a+b+c=1) (h2 : a^2+b^2+c^2=1) :
 ricTT a b c=0 ∧ (∀ z : R, ricSpace z a b c=0) ∧ a^2+b^2+c^2-(a+b+c)^2=0 := by
 unfold ricTT ricSpace; constructor; · grind
 constructor; · intro z; rw [h]; grind
 rw [h,h2]; grind
theorem exponents : ((-2 : Int)+3+6=7) ∧ ((-2 : Int)^2+3^2+6^2=7^2) := by decide +kernel
theorem volumeKasner (a r : R) : (a^2*r^9)*(a^2*r^4)*(a^2*r)=(a^3*r^7)^2 := by grind
#print axioms gram
#print axioms phase
#print axioms kasner
#print axioms volumeKasner
end LQG.Canonical.MasterQSDPhysicalSeparation
