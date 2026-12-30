import Std

namespace LQG.Canonical.CubicDustBrownQuantumTransit

/-- The transport phase F=(V(x)-V(x-au))/a has F_u=v(x-au) and
F_x=(v(x)-v(x-au))/a. The sign of the physical kick is −F_x. -/
theorem movingPhase (a Fx source incoming : Rat)
    (slope : a*Fx=source-incoming) : incoming+a*Fx=source := by grind

/-- When the square-root term is removed by its fast phase, the remaining
order-one normal Hessian term has coefficient g_eta_eta*Fx²/2.
Mixed and third-order regular terms have extra powers of k=hbar^(1/4). -/
theorem shiftedSquare (q k Fx : Rat) :
    (q-k*Fx)*(q-k*Fx) = q*q-2*k*q*Fx+k*k*Fx*Fx := by grind

/-- With x=R/sqrt(hbar), η=k²D_x. A packet supported on a positive
interval has left that entire interval of signs once its RIGHT endpoint
transported at the actual normal speed a is negative. -/
theorem wholeSupportCrosses (x right a u : Rat)
    (hx : x ≤ right) (done : right+a*u<0) : x+a*u<0 := by grind

/-- Approximate extremal effect readings give a lower bound arbitrarily
close to one on the change of a bounded positive sign meter. -/
theorem effectContrast (init out eps : Rat) (h₀ : init ≤ eps)
    (h₁ : 1-eps ≤ out) : 1-2*eps ≤ out-init := by grind

/-- Low/high spectral split after the local Dirac-wave comparison: a
low-band fraction d and an inverse cutoff 1/M control the residual in
units of sqrt(hbar); M can be sent to infinity AFTER hbar goes to zero. -/
theorem tailBudget (e d hi target : Rat) (h₁ : e ≤ d+hi)
    (h₂ : d ≤ target/2) (h₃ : hi ≤ target/2) : e ≤ target := by grind

end LQG.Canonical.CubicDustBrownQuantumTransit
