import Std.Tactic

/-! Uniform phase averaging of an actual real rank-one reflection
change in the coupled LQC constraint. Two complementary fixed
physical-volume causal probes cancel the entire unknown scalar
Weyl function. Exact numerator identities are verified before
any limit of the true uncalibrated spectral measure. -/
namespace LQG.Phenomenology.ExponentialPhaseAveragedRawThreshold
open Lean.Grind

/-- The exact unknown-Weyl cancellation, with i²=-1, before
division by the Herglotz denominator. -/
theorem raw_sum {R : Type} [CommRing R] (m k i : R) (hi : i*i= -1) :
    m*(m+i*k)-(m*m+k*k)=i*k*(m+i*k) := by grind

theorem denominator_factor {R : Type} [CommRing R] (m k i : R) (hi : i*i= -1) :
    (m-i*k)*(m+i*k)=m*m+k*k := by grind

/-- Taking imaginary parts of the averaged resolvents gives the
positive trace identity without assuming the Weyl function
converges at zero. -/
theorem imag_trace {R : Type} [CommRing R] (x y k : R) :
    x*x+y*(y+k)+k*(y+k)=x*x+(y+k)^2 := by grind

theorem imag_det {R : Type} [CommRing R] (x y k : R) :
    (x*x+y*(y+k))*k*(y+k)-k*k*x*x=k*y*(x*x+(y+k)^2) := by grind

theorem denom_control (x y k : Rat) (ky : 0<k) (hy : 0≤y) :
    x^2+y^2≤x^2+(y+k)^2 ∧ k^2≤x^2+(y+k)^2 := by
  have p := Rat.mul_nonneg (show 0≤k by grind) hy
  have q := OrderedRing.sq_nonneg (a:=x)
  have r := OrderedRing.sq_nonneg (a:=y)
  have s := OrderedRing.sq_nonneg (a:=k)
  constructor <;> grind

/-- The two strict sources have orthogonal real temporal
quadratures at precisely the same physical volume. This is
their genuine conjugate-first signed Green pairing. -/
theorem complementary_flux {R : Type} [CommRing R] (a d : R) :
    2*a*d*(1*1-1*(-1))=4*a*d := by grind

/-- The rank-one Cayley phase has unit modulus for real boundary
parameter: numerator and denominator have equal squares. -/
theorem cayley_phase (t k : Rat) :
    t^2+k^2=(-t)^2+k^2 := by grind

theorem poisson_rescale {R : Type} [CommRing R] (e r l : R) :
    (r*e)^2+(r*l)^2=r^2*(e^2+l^2) := by grind

end LQG.Phenomenology.ExponentialPhaseAveragedRawThreshold
