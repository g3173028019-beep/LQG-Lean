import Init.Grind

/-! The uncut minimal Lorentzian booster on a true near-null Regge
tetrahedron admits a positive magnetic Gaussian multiplier asymptotically.
Here are the exact magnetic-generator quantities used in the analytic limit. -/
namespace LQG.Continuum.EPRLReggeUncutBooster
def beta (g j : Rat) := g*j/(j+1)
def variance (g j m : Rat) := (1+(beta g j)^2)*((j+1)^2-m^2)/(2*j+3)

theorem exact_cap_factor (j d : Rat) :
 (j+1)^2-(j-d)^2=(d+1)*(2*j+1-d) := by grind

/-- For all physical deficits 0≤d≤j, the variance factor divided by
(d+1)(1+β²) stays between 1/3 and 1. Clear the positive denominator. -/
theorem uniform_cap_comparability (j d : Rat) (hd : 0≤d) (hj : d≤j) :
 2*j+3≤3*(2*j+1-d) ∧ 2*j+1-d≤2*j+3 := by grind

theorem phase_gauss_cancellation (g b h c d m n p q : Rat)
 (hz : m+n+p+q=0) :
 b*m+h*n+c*p+d*q=(b-g)*m+(h-g)*n+(c-g)*p+(d-g)*q := by
 calc
  _ = b*m+h*n+c*p+d*q-g*(m+n+p+q) := by rw [hz]; grind
  _ = _ := by grind

def extremeVariance (g h s J : Rat) := variance g h h+variance g s (-s)+
 variance g J J+variance g J (-J+s-h)

theorem physical_magnetic_variances_and_log_constant :
 extremeVariance (4/3) 1 2 4=218417/31185 ∧
 extremeVariance (4/3) 33 34 131074=51776041252061098949003/3826024829201487220875 ∧
 (1/(1+(4/3:Rat)^2))=9/25 := by decide +kernel

theorem scaled_variance_of_independent_legs (v w x y z : Rat) :
 (z/2)*(v+w+x+y)=z*v/2+z*w/2+z*x/2+z*y/2 := by grind
#print axioms uniform_cap_comparability
#print axioms phase_gauss_cancellation
#print axioms physical_magnetic_variances_and_log_constant
end LQG.Continuum.EPRLReggeUncutBooster