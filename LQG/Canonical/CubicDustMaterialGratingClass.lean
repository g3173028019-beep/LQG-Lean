import Std

namespace LQG.Canonical.CubicDustMaterialGratingClass

/-- K=x⁵(f²+g²)+4x⁴fg. The free EdS tensor equation is
xg'=-4g-xf. Its positive energy primitive is local, not a fit to rates. -/
theorem energyPrimitive (x f g dg : Rat) (wave : x*dg = -4*g-x*f) :
    5*x^4*(f^2+g^2)+x^5*(2*f*g+2*g*dg)+16*x^3*f*g+
      4*x^4*(g^2+f*dg) = x^4*(f^2+g^2) := by
  calc
    _ = 5*x^4*(f^2+g^2)+2*x^5*f*g+2*x^4*g*(x*dg)+
          16*x^3*f*g+4*x^4*g^2+4*x^3*f*(x*dg) := by grind
    _ = _ := by rw [wave]; grind

/-- The 2k orbit area and the squared tensor seed enter the true
curvature together; bstar is the conserved transverse-curvature seed. -/
theorem curvatureSeed (b f : Rat) :
    16*b+f^2=16*(b+f^2/8)-f^2 := by grind

/-- Growth comes only from the conserved curvature, with coefficient
2 bstar/5. The remaining no-growth integral is the tensor primitive. -/
theorem densityFirstIntegral (x delta ddelta e bstar : Rat)
    (constraint : x*ddelta+3*delta = x^2*(16*bstar-e)/8) :
    3*x^2*delta+x^3*ddelta-
      5*x^4*(2*bstar/5) = -(x^4*e)/8 := by
  calc
    _=x^2*(x*ddelta+3*delta)-5*x^4*(2*bstar/5) := by grind
    _=_ := by rw [constraint]; grind

theorem strainLaunchGrowth (f : Rat) : 2*(f^2/8)/5=f^2/20 := by grind

/-- After the transverse cubic ruler term is removed, substitute
the scalar trace acceleration and trace velocity from the constraints.
l is the positive launch constant R⁵v²/4 divided by x⁴. -/
theorem freeThirdSource (x f g l : Rat) :
    (3/4)*f^3-((f^2-3*g^2)/4)*f/4-
      (-(x*(f^2+g^2))/4-3*f*g/2+l)*g
    = (11*f^3+27*f*g^2)/16 + x*g*(f^2+g^2)/4-l*g := by grind

end LQG.Canonical.CubicDustMaterialGratingClass
