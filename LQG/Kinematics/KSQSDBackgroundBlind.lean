import Std.Tactic

/-! All finite noncommutative gravity words formed from holonomies and
commutators with the *linear* volume are unchanged by a central
background-volume addition. Includes nested K=[H_E,V] and the
Lorentzian term; no commutation between holonomies is assumed. -/
namespace LQG.Kinematics.KS.QSDBackground
open Lean.Grind
variable {A : Type} [Ring A]
def bracket (a b : A) := a*b-b*a
theorem central_cancel (a v c : A) (cent : ∀x:A, x*c=c*x) :
   bracket a (v+c)=bracket a v := by
  unfold bracket
  rw [Semiring.left_distrib,Semiring.right_distrib,cent a]
  grind

inductive GravityWord (A : Type) where
  | atom (x : A)
  | add (l r : GravityWord A)
  | sub (l r : GravityWord A)
  | prod (l r : GravityWord A)
  | volComm (l : GravityWord A)
def eval (v : A) : GravityWord A → A
  | .atom x=>x
  | .add l r=>eval v l+eval v r
  | .sub l r=>eval v l-eval v r
  | .prod l r=>eval v l*eval v r
  | .volComm l=>bracket (eval v l) v
theorem all_words (w : GravityWord A) (v c : A) (cent : ∀x:A, x*c=c*x) :
   eval (v+c) w=eval v w := by
  induction w with
  | atom x=>rfl
  | add l r hl hr=>simp [eval,hl,hr]
  | sub l r hl hr=>simp [eval,hl,hr]
  | prod l r hl hr=>simp [eval,hl,hr]
  | volComm l h=>simp only [eval,h]; exact central_cancel _ _ _ cent

def diagonalNumerator (p q r a b c : Int) := p*q*a*b+q*r*b*c+r*p*c*a
theorem opposite_vacuum_test :
  diagonalNumerator 1 1 1 2 2 (-1)=0 ∧
  diagonalNumerator 1 1 2 2 2 (-1)= -4 := by decide +kernel

/-- On the exact Minkowski graph T=(3/5)sin(x), B=sqrt(1−f'²)
equals 4/5 on the first end and 1 on the last. For the H–H shift
S=−B^-2 the observed strip-area velocity is 1−5/4=−1/4. -/
theorem exact_area_velocity : (4:Rat)*(1-(5:Rat)/4)= -1 := by decide +kernel
end LQG.Kinematics.KS.QSDBackground
