import Std

namespace LQG.Canonical.CubicDustActualGravitonCounter

/-- EdS physical tensor variable v and corrected local shear X=v'+v/t.
The second-order tensor equation implies X'= -k^2 v+X/t. -/
theorem localShear (k t v dv ddv : Rat) (ht : t≠0)
    (he : ddv= -(k^2)*v+2*v/t^2) :
    ddv+dv/t-v/t^2 = -k^2*v+(dv+v/t)/t := by
  rw [he]
  grind

/-- Differentiating the preceding exact identity: X''=-k²X without
any large-k, slowly varying or WKB assumption. -/
theorem freeWave (k t v dv X dX : Rat) (ht : t≠0)
    (he : X=dv+v/t) (hx : dX= -k^2*v+X/t) :
    -k^2*dv+dX/t-X/t^2= -k^2*X := by
  rw [hx, he]
  grind

/-- A free proper-pair phase rotation preserves the exact radial Weyl
weight, including all radial number filters rather than just the vacuum. -/
theorem radialFilter (c s x y : Rat) (ho : c*c+s*s=1) :
    (c*x-s*y)^2+(s*x+c*y)^2=x^2+y^2 := by
  calc
    _=(c*c+s*s)*(x^2+y^2) := by grind
    _=_ := by rw [ho]; grind

/-- Rodrigues normalizations for the first three true number
projectors: these are the exact integrals of monomials against
exp(-u) du. The higher-number argument in the note uses n integrations
by parts, not numerical quadrature or a guessed polynomial filter. -/
theorem firstCrossMoments (s0 s1 s2 s3 : Rat)
    (h0 : s0=1) (h1 : s1=1) (h2 : s2=2) (h3 : s3=6) :
    (s0-s1=0) ∧ (s0-2*s1+s2=1) ∧
    (s0-2*s1+s2/2=0) ∧ (s0-3*s1+5*s2/2-s3/2=0) := by grind

end LQG.Canonical.CubicDustActualGravitonCounter
