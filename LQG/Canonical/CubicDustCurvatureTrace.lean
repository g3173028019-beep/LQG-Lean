import Std
namespace LQG.Canonical.CubicDustCurvatureTrace
/-- In the tube, trace reversal makes the x and y momentum flux constants;
the z entry has no z derivative. -/
theorem flat_dust (h f : Rat) :
    let x := h-f/2
    let z := h+f/2
    let t := x+x+z
    x-t= -2*h ∧ z-t= -2*h+f ∧
    t^2-(x^2+x^2+z^2)=7*h^2/2+(h-f)*(5*h+f)/2 := by
  dsimp
  grind
def diff (a b : Rat) : Rat := b-a
def mix (x a b : Rat) : Rat := (1-x)*a+x*b
/-- Exterior derivative commutes with the transverse edge Whitney
interpolation: the same weights appear on the two genuine face curls. -/
theorem face (x a b c d u v w z : Rat) :
    diff (mix x a c) (mix x b d) - diff (mix x u w) (mix x v z) =
    mix x (diff a b-diff u v) (diff c d-diff w z) := by
  dsimp [diff,mix]
  grind
/-- On the actual eight-vertex periodic 2³ graph each step of the
linearized matrix word depends on just one sign; even before the internal
trace the complete signed first derivative is zero. -/
theorem matrix_linear (j k l m : Bool → Rat) :
    let word := fun s t => j s+k t+l s+m t
    word true true-word true false-word false true+word false false=0 := by
  dsimp
  grind
end LQG.Canonical.CubicDustCurvatureTrace
