import Std.Tactic

/-! Finite identities for the one-sided threshold spectral measure of
the shallow canonical source and its actual asymptotic scalar-volume
reading. The adjoint domains, wave-operator limit and weak rigging
calculation are separated in the accompanying analysis. -/
namespace LQG.Phenomenology.NegativeExponentialSoftRigging
open Lean.Grind

section Algebra
variable {R : Type} [CommRing R]

/-- Use K=ck and energy radius r=√E; h,s are cosh,sinh of the
rapidity. This parameterization has *positive* energy in the wedge. -/
theorem timelike_energy (r h s : R) (hyp : h^2-s^2=1) :
    (-r*h)^2-(-r*s)^2=r^2 := by grind

/-- det ∂(ck,p)/∂(r,θ)=−r in the displayed negatively oriented
coordinates. Its absolute value is the Jacobian in the density. -/
theorem rapidity_jacobian (r h s : R) (hyp : h^2-s^2=1) :
    (-s)*(-r*s)-(-r*h)*(-h)= -r := by grind

/-- Since dE=2r dr, the rapidity interval has finite, nonzero
density even as its unscaled momentum coordinates reach the apex. -/
theorem energy_jacobian_factor (r dr dθ : R) :
    2*(r*dr*dθ)=(2*r*dr)*dθ := by grind

/-- Actual ratio of the two free asymptotic velocities for log volume
and scalar field. No division at r=0 is being performed. -/
theorem prelimit_slope (c r s h k p : R)
    (hk : c*k= -r*s) (hp : p= -r*h) :
    (-2*c^2*k)*h = (-(2*p))*(c*s) := by grind

/-- Wall coordinate x+aφ; its rate has sign c sinhθ−a coshθ,
with the same factor r as the volume reading. -/
theorem velocity_window (c a r s h k p : R)
    (hk : c*k= -r*s) (hp : p= -r*h) :
    -2*c^2*k+2*a*p = 2*r*(c*s-a*h) := by grind

/-- The rational derivative of c tanhθ expressed without division,
using dh=s and ds=h. It never vanishes in the finite wedge. -/
theorem slope_jacobian (c s h : R) (hyp : h^2-s^2=1) :
    (c*h)*h - (c*s)*s=c := by grind

/-- Reparameterization identity underlying dθ/dr_slope at finite r.
Here t is the dimensionless slope r_slope/c, not constraint time. -/
theorem reciprocal_jacobian (s h t : R)
    (hyp : h^2-s^2=1) (hs : t*h=s) :
    (1-t^2)*h^2=1 := by grind

/-- Half-rapidity formula for the median of a uniform rapidity
distribution: if q is its half-rapidity tangent, then t=2q/(1+q²). -/
theorem median_relation (s h shalf hhalf t q : R)
    (hs : s=2*shalf*hhalf)
    (hh : h=hhalf^2+shalf^2)
    (hu : t*h=s) (hq : q*hhalf=shalf) :
    hhalf^2 * (t*(1+q^2)-2*q) = 0 := by grind
end Algebra

section Ordered
variable {R : Type} [CommRing R] [LE R] [LT R]
  [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

/-- A strictly timelike velocity inside the shallow escape cone
enforces p²>(ck)²; the cone contains no nonzero null ray. -/
theorem shallow_positive_energy_from_speeds (K P : R)
    (hK : 0<K) (hP : K<P) : 0<P^2-K^2 := by
  have hd : 0<P-K := by grind
  have hs : 0<P+K := by grind
  have hp := OrderedRing.mul_pos hd hs
  grind

/-- A shrinking energy radius encodes uniformly shrinking momenta
on a fixed compact rapidity interval (two-sided bound). -/
theorem bounded_radii (r h M : R) (hr : 0≤r) (hh : 0≤h)
    (hM : h≤M) : 0≤r*h ∧ r*h≤r*M := by
  have h1 := OrderedRing.mul_nonneg hr hh
  have h2 := OrderedRing.mul_nonneg hr (show 0≤M-h by grind)
  grind
end Ordered
end LQG.Phenomenology.NegativeExponentialSoftRigging
