import Lean

/-! The actual inverse-volume dust order on an original fixed-beta
four-ray high-spin chart. The paired note proves true finite-clock
cutoff control and stationary normalized geometry by graph tails. -/
namespace LQG.Geometry.ALMDustFixedProperTimeSemiclassicalRoot
open Lean.Grind

/-- Ordered three-factor telescoping: valid componentwise and used
with the corresponding ordered noncommuting source product in text. -/
theorem inverseRootTelescoping (w b v x c y : Rat) :
    w*b*v-x*c*y =
      w*b*(v-y)+w*(b-c)*y+(w-x)*c*y := by grind

/-- Scaling identity for a genuine volume unit nu times k^(3/2)
written using the positive variable r=sqrt(k). Inverse-root factors
and normalized source produce a dust frequency scale r, not k. -/
theorem dustScale (r w b t : Rat) (h : t^2*r^3=1) :
    (r^4*b)*(t*w)^2 = r*w^2*b := by
  calc
    _ = (t^2*r^3)*(r*w^2*b) := by grind
    _ = _ := by rw [h];grind

/-- Uniform old-spin magnetic commutators divide the physical
sqrt(k) generator by k, leaving inverse sqrt(k). -/
theorem staticRate (r a : Rat) (hr : r≠0) (h : a*r^2=r) :
    a*r=1 := by
  have h1 : r*(a*r-1)=0 := by grind
  grind

/-- Nondegenerate eigenvalue gap bounds all physical inverse-volume
powers used in the residual without asserting commutation of them
with the actual graph-changing source. -/
theorem gapRootBound (g v z : Rat)
    (_hg : 0<g) (hv : g≤v) (_hz : 0≤z) (h : v*z^2=1) :
    g*z^2≤1 := by
  have h1 := OrderedRing.sq_nonneg (a:=z)
  have h2 := OrderedRing.mul_nonneg h1 (show 0≤v-g by grind)
  grind

/-- Relative old/total ray cubic telescoping, used on a fixed
positive source chart before removing the depth cutoff. -/
theorem cubicPerturb (a b c da db dc : Rat) :
    (a+da)*(b+db)*(c+dc)-a*b*c =
      da*(b+db)*(c+dc)+a*db*(c+dc)+a*b*dc := by grind

/-- For a graph-nearest-degree Dyson series the tail beyond R is
controlled by the ratio of successive factorial-denominated terms.
This elementary lemma isolates the uniform geometric-tail ratio. -/
theorem factorialRatio (u n x : Rat) (h : 0≤u)
    (hn : 2*u≤n) (hx : 0≤x) : 2*u*x≤n*x := by
  have h1 := OrderedRing.mul_nonneg hx (show 0≤n-2*u by grind)
  grind

/-- Add the true inverse-root and high-depth boundary residuals
before the application of the full self-adjoint dust Duhamel formula. -/
theorem totalResidual (a b c e f g : Rat)
    (ha : 0≤a ∧ a≤e) (hb : 0≤b ∧ b≤f) (hc : 0≤c ∧ c≤g) :
    a+b+c≤e+f+g := by grind

/-- Positive conserved dust-energy normalized density readout:
bounded inverse-volume concentration and energy-band tests can be
combined by genuine ordered norm telescoping. -/
theorem orderedDensity (p v a b : Rat) :
    a^2*b^2-p^2*v^2 =
    (a-p)*(a+p)*b^2+p^2*(b-v)*(b+v) := by grind

end LQG.Geometry.ALMDustFixedProperTimeSemiclassicalRoot
