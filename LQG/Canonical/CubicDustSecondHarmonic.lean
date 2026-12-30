import Std

namespace LQG.Canonical.CubicDustSecondHarmonic

/-- Relative density 1/(1-z) gives the spatially doubled mode at z²:
the remainder identity is exact, not a formal power-series premise. -/
theorem restDensityJet (z : Rat) (h : 1-z≠0) :
    1/(1-z) - (1+z+z^2) = z^3/(1-z) := by grind

/-- The coefficient of the Einstein–de Sitter growth operator acting
on t^(-2), in units t^(-4). -/
theorem inducedSource : (6:Rat)-8/3-2/3=8/3 := by decide +kernel

/-- In dimensionless proper time y=t/t0, subtract the two homogeneous
solutions so the doubled density AND its time derivative vanish initially. -/
theorem cleanLaunch :
    (1+(3:Rat)/5-8/5=0) ∧ (-2+(3:Rat)/5*(2/3)+8/5=0) := by decide +kernel

/-- At times (1,8,27)t0 the filter removes arbitrary initial order-ε²
growing/decaying contamination yet keeps the genuinely forced doubling. -/
theorem filter (C g d : Rat) :
    837*(C/27^2+9*g+d/27)-1936*(C/8^2+4*g+d/8)+211*(C+g+d) =
      (19645/108)*C := by grind

/-- The normalization is for twice the cosine Fourier coefficient; the
elementary identity cos²x=(1+cos2x)/2 contributes the final half. -/
theorem finalAmplitude (v : Rat) :
    (19645/108:Rat)*(v^2/2)=(19645/216)*v^2 := by grind

end LQG.Canonical.CubicDustSecondHarmonic
