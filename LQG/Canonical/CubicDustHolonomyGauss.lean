import Std
namespace LQG.Canonical.CubicDustHolonomyGauss
/-- On a transported component, a covariant gradient is a difference of
successive endpoint potentials in the same initial fiber. -/
def lifted (start : Rat) : List (Rat × Rat) → Rat
  | [] => 0
  | (v,z) :: xs => (v+z-start)+lifted z xs
def raw : List (Rat × Rat) → Rat
  | [] => 0
  | (v,_) :: xs => v+raw xs
def endpoint (start : Rat) : List (Rat × Rat) → Rat
  | [] => start
  | (_,z)::xs => endpoint z xs
theorem path (xs : List (Rat × Rat)) (s : Rat) :
    lifted s xs=raw xs+endpoint s xs-s := by
  induction xs generalizing s with
  | nil => simp [lifted,raw,endpoint] <;> grind
  | cons x xs ih => rcases x with ⟨a,b⟩; simp only [lifted,raw,endpoint]; rw [ih]; grind
/-- Exact leading transported-face volume error on an equal-trace
Kasner wave (y'+z'=0, (y+z) x'=−(yz)'). -/
theorem genuine_wave_defect (y z u k : Rat)
    (h : (y+z)*k = -(z-y)*u) :
    (y+z)*k-2*y*u+2*z*u = (z-y)*u := by rw [h];grind
theorem nonzero_example :
    ((3/2+1/2)*(1/2)-2*(3/2)+2*(1/2) : Rat) = -1 := by decide +kernel
end LQG.Canonical.CubicDustHolonomyGauss
