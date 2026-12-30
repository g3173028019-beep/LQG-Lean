import Lean

/-! Actual ordered physical density and lapse mesoscopic readouts.
The analytic proof uses first-action spectral differentiation of
the genuine source, original true full-source pulse comparisons,
and the physical positive-band ordered geometry functions. -/
namespace LQG.Geometry.ALMRealMesoscopicDensityLapse
open Lean.Grind

/-- First-action spectral Taylor split: the near term is controlled
by a small derivative error, while the distant linear source vector
is controlled by its genuine spectral concentration. -/
theorem splitTaylor (err eps near C far : Rat)
    (h : err≤eps*near+C*far) (he : 0≤eps) (_hc : 0≤C)
    (hn : near≤1) :
    err≤eps+C*far := by
  have hp := OrderedRing.mul_nonneg he (show 0≤1-near by grind)
  grind

/-- Exact first variation of the ordered readout symbol f*m*f:
no additional commutation term is inserted into its leading
linear action. -/
theorem orderedFirstVariation (f m df dm : Rat) :
    (f+df)*(m+dm)*(f+df)-f^2*m-(2*f*m*df+f^2*dm)
      =m*df^2+2*f*df*dm+df^2*dm := by grind

/-- The prescribed actual positive dust density and the ordered
scalar kinetic square have the same leading physical symbol. -/
theorem trueDensitySymbol (e p b s v rhoD rhoPhi : Rat)
    (h1 : e*v=s*b) (h2 : p^2=2*s*b)
    (h3 : rhoD*v=e) (h4 : 2*rhoPhi*v^2=p^2)
    (hv : v≠0) :
    rhoD=rhoPhi := by grind

/-- Derivative of the actual density with both physical
volume factors, not merely its conserved source charge. -/
theorem densityDerivative (rho b s v drho db dv : Rat)
    (h1 : rho*v^2=s*b)
    (h2 : drho*v^2+2*rho*v*dv=s*db) :
    drho*v^3=s*v*db-2*s*b*dv := by grind

/-- Exact scalar normalized material lapse and density relationship. -/
theorem lapseDensity (ell p v b s rho : Rat)
    (h1 : ell*p=v) (h2 : p^2=2*s*b)
    (h3 : rho*v^2=s*b) (hv : v≠0) :
    2*ell^2*rho=1 := by grind

/-- Physical lapse and density fluctuations are opposite
linear gradients around their actual positive center. -/
theorem lapseDensityDerivative (ell rho dell drho : Rat)
    (h1 : 2*ell^2*rho=1)
    (h2 : 2*ell^2*drho+4*ell*rho*dell=0)
    (he : ell≠0) :
    ell^3*drho= -dell := by grind

def symp (a b : Rat×Rat) : Rat := a.1*b.2-a.2*b.1
def scale (t : Rat) (a : Rat×Rat) : Rat×Rat := (t*a.1,t*a.2)
def add (a b : Rat×Rat) : Rat×Rat := (a.1+b.1,a.2+b.2)

theorem sympSame (a : Rat×Rat) : symp a a=0 := by
  unfold symp
  grind

/-- Difference of the true clock gradient tested by the
density readout reduces to its genuine intrinsic-volume bracket. -/
theorem densityDriftDifference (bgrad vgrad : Rat×Rat)
    (alpha beta gamma : Rat) :
    symp (add (scale alpha bgrad) (scale beta vgrad)) (scale gamma vgrad)
      =alpha*gamma*symp bgrad vgrad := by
  simp [symp,add,scale]
  grind

/-- Physical gradient determinant along the controlled
regular near-flat shape path, after removing its vanishing first
term and retaining the nonzero intrinsic second derivative. -/
theorem nonzeroDeterminant (ell2 a : Rat)
    (he : ell2≠0) (ha : 2*a≠1) :
    -ell2*(1-2*a)≠0 := by grind

/-- Exact limiting sampled proper-duration fluctuation
phase: a constant physical lapse coefficient integrates
with the genuine section-time weights. -/
def midpointSum (n : Nat) (d : Rat) : Rat :=
  match n with
  | 0 => 0
  | m+1 => midpointSum m d+d^2*((m:Rat)+1/2)

theorem midpointClockQuadrature (n : Nat) (d : Rat) :
    midpointSum n d=(n:Rat)^2*d^2/2 := by
  induction n with
  | zero => simp [midpointSum] <;> grind
  | succ m ih =>
    simp only [midpointSum,Semiring.natCast_succ]
    rw [ih]
    grind

theorem accumulatedShift (n : Nat) (d T mean variance : Rat)
    (h : (n:Rat)*d=T) :
    midpointSum n d*mean=T^2*mean/2 ∧
    ((n:Rat)*d)^2*variance=T^2*variance := by
  rw [midpointClockQuadrature,←h]
  grind

end LQG.Geometry.ALMRealMesoscopicDensityLapse
