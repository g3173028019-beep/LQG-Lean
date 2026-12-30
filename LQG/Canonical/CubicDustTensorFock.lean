import Std
namespace LQG.Canonical.CubicDustTensorFock
abbrev Wave := Rat × Rat
def norm2 (u : Wave) := u.1^2+u.2^2
def geometricA (z : Rat) : Wave := (1-3*z^2/2,-2*z)
def geometricB (z : Rat) : Wave := (3*z^2/2,-z)
def scaledA (z : Rat) : Wave := (1-z^2/2,-z)
def scaledB (z : Rat) : Wave := (z^2/2,0)
theorem geometric_canonical (z : Rat) :
    norm2 (geometricA z)-norm2 (geometricB z)=1 := by unfold norm2 geometricA geometricB; grind
theorem scaled_canonical (z : Rat) :
    norm2 (scaledA z)-norm2 (scaledB z)=1 := by unfold norm2 scaledA scaledB; grind
theorem two_clock_geometric (z : Rat) :
    norm2 (geometricB z)-4*norm2 (geometricB (z/2))=27*z^4/16 := by unfold norm2 geometricB; grind
theorem two_clock_scaled (z : Rat) : norm2 (scaledB z)=16*norm2 (scaledB (z/2)) := by unfold norm2 scaledB; grind
theorem adiabatic_real (d z : Rat) (h : d^2=1-2*z^2) :
    (d+1)*(d-1+z^2)=z^2*(d-1) := by grind
theorem separated (outAB inAB u : Rat) (hi : inAB≤2*u) (ho : 3*outAB≥8*u) :
    3*(outAB-inAB)≥2*u := by grind
end LQG.Canonical.CubicDustTensorFock
