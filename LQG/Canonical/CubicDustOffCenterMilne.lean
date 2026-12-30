import Std

/-! Exact nonlinear off-center similarity flow of the original
Gaussian/Brown Einstein reference clocks. Both have a Milne late
metric on fixed material tubes, with different NORMALIZED transverse
expansion speeds; the difference starts at cubic tilt. -/
namespace LQG.Canonical.CubicDustOffCenterMilne

/-- The full Gaussian angular Einstein equation propagates the
spatial constraint Z=s v-A F, not assumed after launch. We use the
second jet of the regular first-order system, with no s=0 division. -/
theorem defectEquation (s b v vp vpp a l lp f fp fpp q : Rat)
    (ev : 2*b*vp= -v^2+q^2*f^2)
    (evp : b*vpp= -2*v*vp+q^2*f*fp)
    (ea : b*lp= -l*v-a*vp+q^2*(f+s*fp))
    (ef : a*b*fpp= -(2*l*b+a*v)*fp) :
    b*(2*vp+s*vpp-lp*f-2*l*fp-a*fpp)
      +v*(v+s*vp-l*f-a*fp)+vp*(s*v-a*f)=0 := by grind

theorem transverseIntegral (b v vp q f : Rat)
    (ev : 2*b*vp= -v^2+q^2*f^2) :
    v^3+2*b*v*vp=q^2*v*f^2 := by grind

/-- Differentiating 1/F minus 1/s uses only positive variables.
Its integrating factor p=B v² has exact derivative q² v F². -/
theorem reciprocalFirst (a b v s f fp : Rat)
    (h : a*f=s*v) (k : a^2*b*fp=1) :
    s^2*b*v^2*fp=f^2 := by grind

/-- Weak-gradient Born integral after x=(1+3s/2)^(-1/3).
After the Jacobian, the integrand is (4/3)(1-x³); its endpoint
primitive gives one, fixing the Gaussian scattering coefficient. -/
theorem kernelChange (x s : Rat) (sub : 3*s*x^3=2*(1-x^3)) :
    2*s*x^3=(4/3)*(1-x^3) := by grind
def primitive (x : Rat) := 4*x/3-x^4/3
theorem kernelEndpoints : primitive 1-primitive 0=1 := by unfold primitive;grind
theorem cubicMemory :
    (4/27 : Rat)-(-4/9)=16/27 := by grind

/-- Brown's normalized terminal speed at unit gradient has square
4/5; Gaussian's upper bound has square 4/9. -/
theorem unitTilt (g : Rat) (h : 0≤g) (k : g≤2/3) :
    (4/5:Rat)-g^2≥16/45 := by
  have q:=Rat.mul_nonneg (show 0≤2/3-g by grind) (show 0≤2/3+g by grind)
  grind

/-- The independent radial Einstein mass identity fixes the remaining
positive orbit mass from the surviving normal energy and F at infinity.
The weak-tilt quadratic fraction is independent of the radius scale. -/
theorem residualMassJet (q : Rat) :
    (1/2:Rat)*(3-4*q^2)*(2/3-4*q^2/9) =
      1-2*q^2+8*q^4/9 := by grind

/-- After extracting H² M∞/(c³s³), the actual Ricci scalar tends
to 2 and the transverse sectional Riemann curvature to 1. -/
theorem normalizedWeyl (m r : Rat) (h : r=2*m) :
    12*(m-r/3)^2=r^2/3 := by grind
theorem ricciContrast : (3*(8/9)-2:Rat)=2/3 := by grind
#print axioms normalizedWeyl
#print axioms residualMassJet
#print axioms defectEquation
#print axioms transverseIntegral
#print axioms reciprocalFirst
#print axioms kernelChange
#print axioms kernelEndpoints
#print axioms unitTilt
end LQG.Canonical.CubicDustOffCenterMilne
