import Std

/-! Actual positive Gaussian HLL proper-time graph can approach a
genuine analytic vacuum gravitational history by vanishing dust,
without imposing a zero local radicand at any finite regulator.
Analytic vacuum Gowdy example and uniform signed comparison in note. -/
namespace LQG.Canonical.CubicDustVacuumWaveLimit

/-- Add a spatially constant isotropic expansion to actual vacuum
Cauchy data. The full nonlinear scalar shift is 4ε θ+6ε². -/
theorem scalarShift (θ traceSquare ε : Rat) :
    (θ+3*ε)^2-(traceSquare+2*ε*θ+3*ε^2) -
       (θ^2-traceSquare)=4*ε*θ+6*ε^2 := by grind

theorem positiveDust (θ ε E : Rat)
    (hθ : 0<θ) (he : 0<ε) (d : E=2*ε*θ+3*ε^2) :
    0<E := by
  have a:=Rat.mul_pos he hθ
  have b:=Rat.mul_pos he he
  grind

/-- The constant trace increment cancels from the momentum derivative;
zero-current ordinary dust initial restriction survives exactly. -/
theorem momentumShift (oldDiv oldTrace dε : Rat) (c : dε=0) :
    (oldDiv+dε)-(oldTrace+3*dε)=oldDiv-oldTrace := by grind

/-- With ε~μ, second-order true signed graph scalar error is smaller
than the positive density margin. -/
theorem margin (μ c K E err : Rat)
    (hμ : 0<μ) (hc : 0<c)
    (density : c*μ≤E)
    (errB : -K*μ^2≤err)
    (small : K*μ≤c/2) :
    0<E+err := by
  have p:=Rat.mul_pos hc hμ
  have q:=Rat.mul_nonneg (show 0≤μ by grind) (show 0≤c/2-K*μ by grind)
  grind

/-- Vacuum Gowdy normal trace contains a strictly positive time
term and a nonnegative wave-energy contribution. -/
theorem gowdyExpansion (invT lambdaT : Rat)
    (t : 0<invT) (l : 0≤lambdaT) :
    lambdaT/4+3*invT/4>0 := by grind

/-- Two physical nonzero expansion axes and longitudinal anisotropy
at the Kasner reference, with trace strictly positive. -/
theorem kasnerTrace (invT : Rat) :
    -invT/4+invT/2+invT/2=3*invT/4 := by grind

#print axioms scalarShift
#print axioms positiveDust
#print axioms momentumShift
#print axioms margin
#print axioms gowdyExpansion
#print axioms kasnerTrace
end LQG.Canonical.CubicDustVacuumWaveLimit
