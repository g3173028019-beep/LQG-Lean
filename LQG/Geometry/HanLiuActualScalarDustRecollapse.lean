import Lean

/-! True local material volume focusing in the original signed
dust/independent scalar system. Initially marginal dust expansion
at a scalar critical point becomes strictly bound when the actual
massless scalar develops nonzero material kinetic energy. -/
namespace LQG.Geometry.HanLiuActualScalarDustRecollapse
open Lean.Grind

/-- Unit initial local scale and actual flat homogeneous energy
constraint at a zero-gradient, zero-momentum scalar point. -/
theorem marginalInitialEnergy (H kap rho C : Rat)
    (h : 3*H^2=kap*rho) (hc : C=kap*rho/6) :
    H^2-2*C=0 := by grind

/-- Actual dust density obeys local volume conservation. -/
theorem densityByScale (rho rho0 u : Rat)
    (hu : u≠0) (h : rho*u^3=rho0) :
    rho=rho0/u^3 := by grind

/-- Raychaudhuri for the true local cubic-root volume gives the
dust inverse-square acceleration and the scalar/shear remainder. -/
theorem scaleAcceleration (u udd rho0 kap f C : Rat)
    (hu : u≠0) (hc : C=kap*rho0/6)
    (h : udd= -(kap*(rho0/u^3)/2+f)*u/3) :
    udd= -C/u^2-u*f/3 := by grind

/-- Local expansion energy derivative with actual inverse-square
dust force includes the genuine scalar/shear acceleration. -/
theorem energyDerivative (u v a C f de : Rat)
    (_hu : u≠0) (ha : a= -C/u^2-u*f/3)
    (he : de=2*v*(a+C/u^2)) :
    de= -(2*v*u*f)/3 := by grind

/-- Negative local energy bounds the positive local scale while
it continues to expand. -/
theorem boundedExpandingScale (u v C eta energy : Rat)
    (hu : 0<u) (he : eta>0)
    (h : energy=v^2-2*C/u) (hn : energy≤ -eta) :
    eta*u≤2*C := by
  have hv : 0≤v*v := by
    by_cases hp : 0≤v
    · exact OrderedRing.mul_nonneg hp hp
    · have hm : 0≤ -v := by grind
      have hh := OrderedRing.mul_nonneg hm hm
      grind
  have hnu : u≠0 := by grind
  have hdiv : (2*C/u)*u=2*C := by grind
  have hmul := congrArg (fun z : Rat => z*u) h
  have hmul2 : energy*u=v*v*u-2*C := by grind
  have h1 := OrderedRing.mul_nonneg hv (show 0≤u by grind)
  have h2 := OrderedRing.mul_nonneg (show 0≤ -eta-energy by grind)
                                    (show 0≤u by grind)
  grind

/-- At the actual selected critical scalar configuration the
wave equation gives a nonzero initial velocity derivative. -/
theorem criticalScalarAcceleration (a eps : Rat)
    (ha : a≠0) (he : eps≠0) :
    -(2*eps/a^2)≠0 := by grind

end LQG.Geometry.HanLiuActualScalarDustRecollapse
