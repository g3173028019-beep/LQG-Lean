import Std

namespace LQG.Canonical.CubicDustNullTorus

/-- Wronskian of the independent cosine/sine amplitudes at fixed wave number. -/
def waveFlux (t p b pd bd : Rat) : Rat := t * (pd*b - bd*p)

/-- The unforced polarized wave equations imply the weighted flux is conserved.
This is the exact differential-polynomial identity at a jet; periodic integration
and ODE existence are performed in the companion derivation. -/
theorem waveFluxJet (t k p b pd bd pdd bdd : Rat)
    (hp : t*pdd = -pd - t*k*k*p) (hb : t*bdd = -bd - t*k*k*b) :
    (pd*b-bd*p) + t*(pdd*b + pd*bd - bdd*p - bd*pd) = 0 := by
  calc
    _ = pd*b - bd*p + (t*pdd)*b - (t*bdd)*p := by grind
    _ = 0 := by rw [hp,hb]; grind

/-- Null dust supplies the negative sign in the periodic longitudinal
Einstein equation. The factor 1/4 includes the real-mode spatial average. -/
def periodSlope (t k p b pd bd κ fmean : Rat) : Rat :=
  k*waveFlux t p b pd bd/4 - κ*fmean

theorem standingCannotBalance (t k p pd κ fmean : Rat)
    (hn : κ*fmean ≠ 0) : periodSlope t k p 0 pd 0 κ fmean ≠ 0 := by
  dsimp [periodSlope,waveFlux]
  grind

theorem initialBalance (t k δ η κ fmean : Rat)
    (h : t*k*δ*η = 4*κ*fmean) :
    periodSlope t k 0 η δ 0 κ fmean = 0 := by
  dsimp [periodSlope,waveFlux]
  grind

/-- In an orthonormal longitudinal frame, multiply the rank-one dust tensor
by its common positive factor. Its trace defect is the rest mass squared,
not a curvature defect or a residual angular stress. -/
theorem properTrace (f v e : Rat) (h : v*v+e*e=1) :
    -f+f*v*v = -f*e*e := by
  calc
    _ = f*(v*v-1) := by grind
    _ = -f*e*e := by grind

/-- The unnormalized covariant timelike stress has the correct nonzero
flux row, and its 2x2 determinant vanishes before the null limit. -/
theorem rankOne (f v : Rat) :
    f*(f*v*v)-(-f*v)*(-f*v)=0 := by grind

/-- For common vacuum jets, two right-moving stress profiles have the same
momentum period exactly when their means agree (nonzero gravitational coupling). -/
theorem samePeriodIff (t k p b pd bd κ a c : Rat) (hκ : κ ≠ 0) :
    periodSlope t k p b pd bd κ a = periodSlope t k p b pd bd κ c ↔ a = c := by
  dsimp [periodSlope]
  constructor
  · intro h
    grind
  · rintro rfl
    rfl

/-- Cleared-denominator mass shell of the actual ADM data:
-E = geometric scalar, v E = longitudinal orthonormal momentum.
The comparison uses a positive future speed and nonzero density. -/
theorem initialBrownRest (energy v eps : Rat) (h : v*v+eps*eps=1) :
    (-energy)*(-energy) - (v*energy)*(v*energy) =
      (eps*energy)*(eps*energy) := by
  calc
    _ = energy*energy*(1-v*v) := by grind
    _ = energy*energy*(eps*eps) := by rw [show 1-v*v=eps*eps by grind]
    _ = _ := by grind

end LQG.Canonical.CubicDustNullTorus
