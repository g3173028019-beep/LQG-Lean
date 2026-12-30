import Std

namespace LQG.Canonical.CubicDustLambdaPhaseRevival

def angular8 (B x : Rat) : Rat :=
  2*(1-x)*((1+B)*(1+x)-2*B)

/-- x=cos(2 theta). This is eight beta-squared times the original
Euclidean-plus-Lorentzian isotropic mass, not one holonomy harmonic. -/
theorem doubledAngles (B x : Rat) :
    angular8 B x = 1-3*B+4*B*x-(1+B)*(2*x^2-1) := by
  unfold angular8
  grind

def osc32 (B u v : Rat) : Rat := 8*B*u-(1+B)*v

/-- At half a volume-induced angle period, sin(2 theta) reverses
and sin(4 theta) returns; the fourth harmonic drops out exactly. -/
theorem halfReturn (B u v : Rat) :
    osc32 B (-u) v-osc32 B u v = -16*B*u := by
  unfold osc32
  grind

/-- Fourier readout on the four distinct angular packets at the half
return, written without complex arithmetic. Two intermediate modes
have opposite real amplitudes and equal probabilities. -/
def fourPort (c s : Rat) : Rat × Rat × Rat × Rat :=
  (1+c,s,1-c,-s)

theorem fourProbabilities (c s : Rat) (h : c^2+s^2=1) :
    let p := fourPort c s
    p.1^2+p.2.1^2+p.2.2.1^2+p.2.2.2^2=4 := by
  simp only [fourPort]
  grind

theorem returnPorts :
    (fourPort (-1) 0).1=0 ∧ (fourPort (-1) 0).2.2.1=2 ∧
    (fourPort 1 0).1=2 ∧ (fourPort 1 0).2.2.1=0 := by decide +kernel

/-- The dimensionless contrast is independent of the starting area:
cleared product of the curvature amplitude and the volume frequency. -/
theorem areaCancels (N k beta lam x h freq amp : Rat)
    (hf : 2*freq=beta*lam*x) (hp : 2*k*h*freq*amp=6*N*x) :
    (k*h*beta*lam*amp-6*N)*x=0 := by
  calc
    _ = k*h*amp*(beta*lam*x)-6*N*x := by grind
    _ = k*h*amp*(2*freq)-6*N*x := by rw [← hf]
    _ = 0 := by grind

end LQG.Canonical.CubicDustLambdaPhaseRevival
