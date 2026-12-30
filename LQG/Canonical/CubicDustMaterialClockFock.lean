import Std

namespace LQG.Canonical.CubicDustMaterialClockFock

structure Triple where
  a : Rat
  b : Rat
  c : Rat

/-- First component of h_ij k^j - (k_i/2) tr h for the
material-direction metric variation h_ij=k_i v_j+k_j v_i. -/
theorem rulerInverse (k v : Triple) :
    (2*k.a*v.a)*k.a + (k.a*v.b+k.b*v.a)*k.b +
      (k.a*v.c+k.c*v.a)*k.c-k.a*(k.a*v.a+k.b*v.b+k.c*v.c) =
        (k.a*k.a+k.b*k.b+k.c*k.c)*v.a := by grind

/-- Determinant in the pure single-mode Gaussian vacuum overlap, with
arbitrary position-momentum correlation v, not just a diagonal state. -/
theorem squeezedOverlap (u v w g : Rat) :
    (2*u+2*g*v+g*g*w)*(2*w)-(2*v+g*w)*(2*v+g*w)
      = 4*(u*w-v*v)+g*g*w*w := by grind

theorem sharpProjective : (3:Rat)+(2-2*(13/4))*(2/3) = 0 := by decide +kernel
theorem sharpEnergy : (3:Rat)+(2-2*4)/2 = 0 := by decide +kernel
theorem endpointLog : (3:Rat)/2*(2/3) = 1 := by decide +kernel

end LQG.Canonical.CubicDustMaterialClockFock
