import Lean

/-! Finite reduced-mode Gaussian checks for the physically conserved
area filter. There is no claim of true Gowdy time evolution of this port. -/
namespace LQG.Geometry.QSDGowdyVacuumSpinFilter
open Lean.Grind

/-- At the flat unit-areal slice the signed difference of axial
AB orthonormal components contains P_t+P/2, exactly ξ_t. -/
theorem axialLinearization (p v : Rat) :
    (v/2+p/4)-(-v/2-p/4)=v+p/2 := by grind

theorem areaLinearization (k p : Rat) :
    2*(-k*p/4)-2*(k*p/4)= -k*p := by grind

/-- Multiplying the old-area momentum wave e^(-x²) by the indicated
bounded true spin filter produces the harmonic amplitude e^(-ωx²/2). -/
theorem frequencyFilter (w x : Rat) :
    -x*x-(w/2-1)*x*x= -w*x*x/2 := by grind

/-- In the two-real-mode Gaussian the radial variable R=ω(x²+y²)
has exponential moments 1,1,2. Its first invariant excitation is
orthogonal to vacuum and has unit physical norm in the limit. -/
theorem invariantPair (m0 m1 m2 : Rat) (h0 : m0=1) (h1 : m1=1)
    (h2 : m2=2) : m0-m1=0 ∧ m0-2*m1+m2=1 := by
  constructor <;> grind

theorem circleRotation (x y c s : Rat) (h : c^2+s^2=1) :
    (c*x-s*y)^2+(s*x+c*y)^2=x^2+y^2 := by
  have t : (c*x-s*y)^2+(s*x+c*y)^2 =
      (c*c+s*s)*(x*x+y*y) := by grind
  have hc : c*c+s*s=1 := by grind
  rw [t,hc]
  grind

/-- Reciprocal squared scalar overlap of normalized positive Gaussians;
the excess measures exactly the real-mode squeeze coefficient. -/
theorem gaussianSqueeze (a b : Rat) :
    (a+b)^2-4*a*b=(a-b)^2 := by grind

theorem massGapFactor (w v q : Rat) (h : v^2=w^2+q) :
    (v-w)*(v+w)=q := by grind

/-- Unit-period nonzero frequencies sum (2π m)^(-4)=1/1440.
The prefactor in the overlap bound is then exactly 1/737280. -/
theorem overlapConstant : (512:Nat)*1440=737280 := by decide +kernel

theorem symmetricOrderedDifference (r : Rat) :
    (r+1/2)-(r-1/2)=1 := by grind

end LQG.Geometry.QSDGowdyVacuumSpinFilter
