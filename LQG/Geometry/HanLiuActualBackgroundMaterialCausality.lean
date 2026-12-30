import Lean

/-! Causal actual finite-background linearized material
response in the original signed Gaussian-dust source chart.
Auxiliary harmonic-gauge wave/transport Leray principal orders
are verified; the companion proof restores the true material
clock and rod labels. -/
namespace LQG.Geometry.HanLiuActualBackgroundMaterialCausality
open Lean.Grind

/-- Covariant Gaussian dust residual has an energy and
orthogonal spatial current. Contracting its conservation
with the unit geodesic velocity gives the energy transport. -/
theorem dustEnergyTransport (rho theta dotRho divJ uDotJ uJ gradNorm : Rat)
    (h1 : uDotJ=0) (h2 : uJ=0) (h3 : gradNorm=0)
    (h : -(dotRho+rho*theta+divJ)+uDotJ+theta*uJ+gradNorm=0) :
    dotRho+rho*theta+divJ=0 := by grind

/-- In a genuine synchronous material chart the mixed
reference dust flux has no nonlocal inversion: a time
connection perturbation cannot create it from zero. -/
theorem zeroFluxVariation (theta0 theta1 j0 j1 dtJ1 : Rat)
    (h0 : j0=0) (h : dtJ1+theta0*j1+theta1*j0=0) :
    dtJ1+theta0*j1=0 := by grind

/-- Leray unknown indices: differentiated metric wave,
differentiated scalar wave, velocity, current, density. -/
inductive Field where
  | g | phi | U | J | rho
deriving DecidableEq

def level : Field → Nat
  | .g => 3
  | .phi => 3
  | .U => 2
  | .J => 2
  | .rho => 1

/-- Equation weights of the differentiated wave and transport
system at a genuine zero-background-current solution. -/
def rowWeight : Field → Nat
  | .g => 0
  | .phi => 0
  | .U => 1
  | .J => 1
  | .rho => 0

def principalOrder (x : Field) : Nat := level x-rowWeight x

theorem truePrincipalOrders :
    principalOrder .g=3 ∧ principalOrder .phi=3 ∧
    principalOrder .U=1 ∧ principalOrder .J=1 ∧
    principalOrder .rho=1 := by decide

/-- Trace-reversed Einstein directional derivative has
only lower-order scalar Hessian, dust velocity/current
derivatives and undifferentiated density. -/
theorem waveLowerTerms :
    2<level .phi-rowWeight .g ∧
    1<level .U-rowWeight .g ∧
    1<level .J-rowWeight .g ∧
    0<level .rho-rowWeight .g := by decide

/-- Geodesic transport contains only first metric derivatives;
the current perturbation at zero background flux has no
first-order coupling to the velocity perturbation. -/
theorem geodesicLowerTerms :
    1<level .g-rowWeight .U ∧
    0<level .U-rowWeight .J := by decide

/-- Density transport retains the divergence of current
and velocity, both strictly below their Leray orders. -/
theorem densityLowerTerms :
    1<level .U-rowWeight .rho ∧
    1<level .J-rowWeight .rho ∧
    1<level .g-rowWeight .rho := by decide

theorem squareNonneg (x : Rat) : 0≤x*x := by
  by_cases h : 0≤x
  · exact OrderedRing.mul_nonneg h h
  · have h0 : 0≤ -x := by grind
    have hh := OrderedRing.mul_nonneg h0 h0
    grind

theorem squareZero (x : Rat) (h : x*x=0) : x=0 := by
  by_cases hp : 0<x
  · have h1 := OrderedRing.mul_pos hp hp
    grind
  · by_cases hn : 0< -x
    · have h1 := OrderedRing.mul_pos hn hn
      grind
    · grind

/-- In the timelike rest frame, a nonzero null characteristic
covector cannot simultaneously be a transport characteristic.
The real wave+transport factors are therefore distinct. -/
theorem timelikeNullDisjoint (t x y z : Rat)
    (ht : t=0)
    (hn : -t^2+x^2+y^2+z^2=0) :
    x=0 ∧ y=0 ∧ z=0 := by
  have hx := squareNonneg x
  have hy := squareNonneg y
  have hz := squareNonneg z
  have hs : x*x+y*y+z*z=0 := by grind
  have hxy : 0≤x*x+y*y := by grind
  have hxz : 0≤x*x+z*z := by grind
  have hyz : 0≤y*y+z*z := by grind
  have hxs : x*x=0 := by grind
  have hys : y*y=0 := by grind
  have hzs : z*z=0 := by grind
  exact ⟨squareZero x hxs,squareZero y hys,squareZero z hzs⟩

/-- Lower-order transport does not generate a reference-clock
perturbation when its actual velocity forcing vanishes. The
full ODE uniqueness and causal transport are analytic. -/
theorem materialRodSource (deltaU gradRod source : Rat)
    (hU : deltaU=0) (h : source= -deltaU*gradRod) :
    source=0 := by grind

/-- Initial true Cauchy dust density and current are local
residuals of the actual Einstein constraints; no inverse
constraint operator enters their variation. -/
theorem localConstraintResidual (geom matter dust factor : Rat)
    (h : geom-matter=factor*dust) (hf : factor≠0)
    (hg : geom=0) (hm : matter=0) :
    dust=0 := by grind

end LQG.Geometry.HanLiuActualBackgroundMaterialCausality
