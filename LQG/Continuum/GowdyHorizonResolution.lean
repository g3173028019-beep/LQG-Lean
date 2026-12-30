import Init.Grind
/-! Finite response algebra for the physical polarized gravitational wave.
The actual Bessel coefficients, existence of the vacuum developments,
sharp logarithmic energy cost and curvature asymptotic are analytical. -/
namespace LQG.Continuum.GowdyHorizonResolution
open Std Lean.Grind
variable {R : Type} [CommRing R]

/-- Entries (Cauchy energy coordinate, velocity-response coefficient).
The kinetic and spatial coordinates are two independent entries per mode. -/
def norm2 : List (R × R) → R
| [] => 0
| p :: ps => p.1 ^ 2 + norm2 ps
def response : List (R × R) → R
| [] => 0
| p :: ps => p.1 * p.2 + response ps
def gain2 : List (R × R) → R
| [] => 0
| p :: ps => p.2 ^ 2 + gain2 ps
def residual (t : R) : List (R × R) → R
| [] => 0
| p :: ps => (p.1 - t * p.2) ^ 2 + residual t ps

/-- Exact orthogonal projection identity at any finite instrument cutoff. -/
theorem exact_projection (t : R) (ps : List (R × R)) :
    residual t ps = norm2 ps - 2*t*response ps + t^2*gain2 ps := by
  induction ps with
  | nil => simp [residual,norm2,response,gain2] <;> grind
  | cons p ps ih =>
    simp only [residual,norm2,response,gain2]
    rw [ih]
    grind

/-- Normalized Kasner numerators of the *vacuum* exact development. -/
def s (v : R) : R := v^2-1
def x (v : R) : R := 2*(1+v)
def y (v : R) : R := 2*(1-v)
def d (v : R) : R := v^2+3
theorem kasner_sum (v : R) : s v+x v+y v=d v := by
  unfold s x y d; grind
theorem kasner_square (v : R) : (s v)^2+(x v)^2+(y v)^2=(d v)^2 := by
  unfold s x y d; grind
theorem curvature_numerator (v : R) :
    -16 * s v * x v * y v = 64 * (v^2-1)^2 := by
  unfold s x y; grind
theorem broken_horizon : (64*(0^2-1)^2/(0^2+3)^3:Rat)=64/27 := by decide +kernel
theorem milne_horizon : (64*(1^2-1)^2/(1^2+3)^3:Rat)=0 := by decide +kernel
#print axioms exact_projection
#print axioms curvature_numerator
end LQG.Continuum.GowdyHorizonResolution
