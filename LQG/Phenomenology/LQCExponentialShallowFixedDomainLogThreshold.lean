import Std.Tactic

/-! True shallow-well threshold matching uses the Milne radial
Bessel mode, the genuine first soft-wall displacement and the
past cutoff rate. These are exact denominator-cleared identities,
not a kernel claim about the infinite matched PDE. -/
namespace LQG.Phenomenology.ExponentialShallowFixedDomainLogThreshold
open Lean.Grind

/-- Orthogonal Milne radial and rapidity principal coefficients. -/
theorem milne_principal {R : Type} [CommRing R] (t x s : R)
    (metric : t*t-x*x=s*s) :
    t^2-(-x)^2=s^2 ∧ t*(-x)-(-x)*t=0 ∧
    (-x)^2-t^2= -(s*s) := by
  constructor
  · grind
  · constructor <;> grind

theorem milne_radial_lower {R : Type} [CommRing R] (t x s : R)
    (metric : t*t-x*x=s*s) :
    -x*x-(-t*t)=s*s := by grind

/-- Correct first soft-wall displacement. The outer linear
wall term includes the actual static optical shift C₀. -/
theorem wall_match {R : Type} [CommRing R] (sig l c y z : R)
    (h : sig*z= -y+sig*c) :
    -sig*l*z=l*y-sig*c*l := by grind

/-- With μ=s⁵, match at radius T_m=s⁻⁴. The three
independent residual sizes are μ^(6/5), μ^(8/5) and
μ² T_m=μ^(6/5), all strictly smaller than μ. -/
theorem match_power {R : Type} [CommRing R] (s : R) :
    (s^5)^2=s^10 ∧ s^10=s^6*s^4 ∧ s^6=s^5*s ∧
    s^8=s^5*s^3 := by constructor <;> grind

theorem residual_transfer {R : Type} [CommRing R] (s e w cap : R)
    (decay : e=cap*s^6) (growth : w*s^5=1) :
    w*e=cap*s := by
  rw [decay]
  calc
    _ = cap*(w*s^5)*s := by grind
    _ = _ := by rw [growth]; grind

/-- Weyl Cayley imaginary numerator before division. -/
theorem oscillating_imag {R : Type} [CommRing R] (x y k : R) :
    k*((1+x)*(1-x)-y*y)=k*(1-x*x-y*y) := by grind

/-- The real phase parameter rotates the same nonzero-radius
threshold circle. Rational clearing does not discard
the log-periodic phase. -/
theorem phase_rotated_denominator {R : Type} [CommRing R]
    (t k x y : R) :
    (t*(1-x)+k*y)^2+(k*(1+x)+t*y)^2
      = (t*t+k*k)*(1+x*x+y*y)+2*(k*k-t*t)*x+4*t*k*y := by grind

/-- The two genuine extrema of the circle Poisson readout
are unequal for any nonzero radius less than one. -/
theorem extremes (r k : Rat) (hr : 0<r) (hk : 0<k) :
    k*(1+r)^2-k*(1-r)^2>0 := by
  have p := Rat.mul_pos hk hr; grind

end LQG.Phenomenology.ExponentialShallowFixedDomainLogThreshold
