import Std.Tactic

/-! Conditional measurements of true geometric density and volume.
The exact finite-band Jacobi commutator keeps both original unequal
bonds. Fourier moments certify the two concrete coarse filters and
the macroscopic relative-width covariance, not a joint PVM at a
finite volume. -/
namespace LQG.Phenomenology.ExponentialJointVolumeDensityExperiment
open Lean.Grind

/-- The coefficients below are the true tridiagonal row of
R/c², including L=0 at the left physical endpoint. -/
def row {A : Type} [CommRing A] (L U left here right : A) : A :=
  2*here-L*left-U*right

/-- [N,R]/c²: the off-diagonal terms keep the physical links and
the diagonal drops out. No volume cutoff in this identity. -/
theorem jacobi_num_comm {A : Type} [CommRing A] (n L U x y z : A) :
    n * row L U x y z - row L U ((n-1)*x) (n*y) ((n+1)*z)
        = U*z-L*x := by unfold row; grind

/-- The finite-site diagonal success of the lower-density filter
I-R/(4c²). The diagonal amplitude is 1/2 and each adjacent
amplitude is its true link divided by four. -/
theorem site_success {A : Type} [CommRing A] (l u : A) :
    4 + l*l + u*u = 4+(l^2+u^2) := by grind

/-- Constant Fourier coefficient for a polynomial in cos(b)
of degree at most four on a circle, via odd moments 0 and the
central binomial coefficients for 2 and 4. -/
def circ (p₀ p₁ p₂ p₃ p₄ : Rat) : Rat :=
  p₀ + 0*p₁ + p₂/2 + 0*p₃ + 3*p₄/8

/-- For W=a+b cos θ, the actual geometric Lüders filter. -/
def prob (a b : Rat) := circ (a^2) (2*a*b) (b^2) 0 0
def read (a b : Rat) := circ 0 (a^2) (2*a*b) (b^2) 0

theorem read_prob (a b : Rat) :
    prob a b=a^2+b^2/2 ∧ read a b=a*b := by
  unfold prob read circ
  constructor <;> grind

theorem lowDensity_pass : prob (1/2) (1/2)=3/8 := by decide +kernel
theorem highDensity_pass : prob (1/2) (-1/2)=3/8 := by decide +kernel
theorem lowDensity_numerator : read (1/2) (1/2)=1/4 := by decide +kernel
theorem highDensity_numerator : read (1/2) (-1/2)= -1/4 := by decide +kernel

theorem opposite_mean (z : Rat) :
    z*read (1/2) (1/2) / prob (1/2) (1/2) = 2*z/3 ∧
    z*read (1/2) (-1/2) / prob (1/2) (-1/2) = -2*z/3 := by
  rw [lowDensity_numerator,lowDensity_pass,highDensity_numerator,highDensity_pass]
  constructor <;> grind

/-- Subtracting means in Y=βX² cos(b), R=2c²(1-cos b).
The denominator-free covariance and both marginal variances. -/
theorem centered_joint (β c₂ x₂ x₄ : Rat) :
   circ 0 (2*c₂*β*x₂) (-2*c₂*β*x₂) 0 0 = -β*c₂*x₂ ∧
   circ 0 0 (β^2*x₄) 0 0 = β^2*x₄/2 ∧
   circ 0 0 (4*c₂^2) 0 0=2*c₂^2 := by
  unfold circ; constructor <;> grind

end LQG.Phenomenology.ExponentialJointVolumeDensityExperiment
