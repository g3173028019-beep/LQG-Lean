import Std
namespace LQG.Canonical.CubicDustClockDefect
/-- Physical branch with mass h and magnitude u: the difference
between Gaussian and Brown positive densities is controlled by |d|². -/
theorem energy_split (u h d2 : Rat) (timelike : h*h=u*u-d2) :
    (u-h)*(u+h)=d2 := by grind
/-- Two independently framed momenta. Here x,y are their Euclidean
squares and z their scalar product: xy−z² is the cross-product square. -/
theorem timelike_gram (u v x y z : Rat) :
    (u*v-z)^2-(u^2-x)*(v^2-y) =
    (v^2*x+u^2*y-2*u*v*z)-(x*y-z^2) := by grind
/-- Generic quadratic covariance polarization of one Lorentz cross term.
After any averaging the centered linear terms vanish, not the final term. -/
theorem covariance (x y a b : Rat) :
    (x+a)*(y+b)-x*y-a*y-x*b=a*b := by grind
end LQG.Canonical.CubicDustClockDefect
