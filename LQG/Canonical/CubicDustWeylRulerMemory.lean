import Std

namespace LQG.Canonical.CubicDustWeylRulerMemory

/-- The signed rod is log(l1/sqrt(l2 l3)); D=H1-(H2+H3)/2.
The usual diagonal shear in the class-A Wainwright convention has
SigmaPlus=-D/(3 H), not D/H or its negative without the 3. -/
theorem shearNormalization (h1 h2 h3 : Rat) :
    ((h2+h3)/2-(h1+h2+h3)/3) = -(h1-(h2+h3)/2)/3 := by grind

/-- n is N_plus, o is the ordinary positive-density Hubble fraction,
q is the measured k²A²/(kappa M V) times D/H. The exact identity
(2/3) n² D/H=q o cosh²(2P) fixes the physical mass normalization.
m denotes kappa M; v,h,mi are inverse volume, inverse H, inverse m. -/
theorem massAndRod (k area v h m mi c d : Rat) (hinv : mi*m=1) :
    (2/3)*(k*area*v*h*c/2)^2*d =
    (k^2*area^2*mi*v*d)*(m*v*h^2/6)*c^2 := by
  calc
    _=(k^2*area^2*v^2*h^2*d*c^2/6)*1 := by grind
    _=(k^2*area^2*v^2*h^2*d*c^2/6)*(mi*m) := by rw [hinv]
    _=_ := by grind

/-- If r~CR exp(-tau/2) and s+ ~ -2CR² exp(-tau), the
clock-normalized nonoscillatory longitudinal rate determines the
combined squared norm of both fast Weyl polarizations. -/
theorem envelopeCombination (n cr : Rat) :
    -2*n^2*(-2*cr^2)=(2*n*cr)^2 := by grind

/-- When the volume is multiplied by eight, one inverse-mean-length
tail halves. Thus twice the 8V-vs-V drift reads the local rate to
leading order. -/
theorem eightVolumeDrift (linf b z : Rat) :
    2*((linf-b*z/2)-(linf-b*z))=b*z := by grind

/-- Positive wave energy in the helical optical time: the exact
nonlinear oscillator has P''=-2B'P'-dU/dP. -/
theorem actionBalance (p b force acc : Rat) (wave : acc = -2*b*p-force) :
    p*acc+force*p = -2*b*p^2 := by rw [wave]; grind

end LQG.Canonical.CubicDustWeylRulerMemory
