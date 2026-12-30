import Lean

/-! The symplectic positivity obstruction to a zero complex Jacobi block.
This uses all three material positions and momenta, not the determinant of
a guessed one-dimensional focusing model. -/
namespace LQG.Geometry.HLLActualVacuumComplexJacobiTransport

structure V where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

def zero : V := ⟨0,0,0⟩
def neg (u : V) : V := ⟨-u.x,-u.y,-u.z⟩
def dot (u v : V) := u.x*v.x+u.y*v.y+u.z*v.z
abbrev Phase := V × V

def sympl (a b : Phase) := dot a.1 b.2-dot a.2 b.1

theorem actualInitialPositivePair (x y : V) :
    sympl (x,neg y) (y,x) = dot x x+dot y y := by
  cases x; cases y; simp [sympl,dot,neg]; grind

/-- If Y(x+iy)=0 then both positions of F(x,-y),F(y,x) vanish. Exact
symplectic preservation would then kill their strictly positive pairing. -/
theorem noComplexFocus (F : Phase→Phase) (hF : ∀ a b, sympl (F a) (F b)=sympl a b)
    (x y : V) (hp : dot x x+dot y y>0) :
    ¬ ((F (x,neg y)).1=zero ∧ (F (y,x)).1=zero) := by
  intro h
  have H := hF (x,neg y) (y,x)
  rw [actualInitialPositivePair] at H
  unfold sympl at H
  rw [h.1,h.2] at H
  simp [dot,zero] at H hp; omega

/-- Fraction-free imaginary part of the one-dimensional Riccati chart. -/
theorem jacobiImagNumerator (a b c d p q : Int) :
    d*q*(a+b*p)-(c+d*p)*(b*q)=q*(a*d-b*c) := by grind

theorem nonZeroRealPair (a b c d p q : Int) (hw : a*d-b*c=1) (hq : q≠0) :
    ¬(a+b*p=0 ∧ b*q=0) := by grind

theorem harmonicFocalBlock : (-1:Int)*(-1)-0*0=1 ∧ (-1:Int)^2+0^2=1 := by decide

end LQG.Geometry.HLLActualVacuumComplexJacobiTransport
